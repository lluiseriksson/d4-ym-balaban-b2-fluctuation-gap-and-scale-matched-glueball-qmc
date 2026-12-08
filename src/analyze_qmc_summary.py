#!/usr/bin/env python3
"""
Scale-Matched Isotropy & 0++ Scalar Glueball Mass-Gap Analysis for Cycle #13 (ARR-2026-7F4W67VFQW9MS81Q).

Reads artifacts/cycle13_qmc_results.json and computes:
  1. Exact WLS linear interpolation of pure-K3 R_iso(2,2) and R_iso(3,3) at the exact
     physical string tensions chi22_orth and chi33_orth of w* = 2/3 at Scale A (beta=1.25)
     and Scale B (beta=1.50), with propagated uncertainties and z-scores.
  2. Exact dimensionless 0++ scalar glueball ratio m_{0++} / sqrt(sigma) in consistent
     Euclidean Z^4 coordinate units (time-slice spacing a_t = 1, orthogonal plaquette
     area A_orth = ||e_i|| ||e_j|| = 2 a_t^2 => a_t^2 sigma = chi_orth / 2;
     60-deg rhombus area A_60 = sqrt(3) a_t^2 => a_t^2 sigma = chi_60 / sqrt(3)).

Writes artifacts/qmc_analysis_summary.json.
"""
from __future__ import annotations

import json
import math
import os
import numpy as np

TARGET_R = math.sqrt(3.0) / 2.0


def wls_interp_at_x0(xs, ys, y_errs, x0, x0_err):
    """
    Weighted least-squares linear fit y(x) = a + b * (x - x0) on bracketing points (xs, ys, y_errs).
    Returns interpolated value y(x0), propagated total SE (combining WLS covariance + slope*x0_err),
    slope b, bracket bounds, and whether x0 lies strictly inside [min(xs), max(xs)].
    """
    xs = np.asarray(xs, dtype=np.float64)
    ys = np.asarray(ys, dtype=np.float64)
    ye = np.asarray(y_errs, dtype=np.float64)
    dx = xs - x0
    w = 1.0 / np.maximum(ye ** 2, 1e-18)
    # Design matrix [1, dx]
    S00 = float(np.sum(w))
    S01 = float(np.sum(w * dx))
    S11 = float(np.sum(w * dx * dx))
    det = S00 * S11 - S01 * S01
    if det <= 1e-24:
        return None
    rhs0 = float(np.sum(w * ys))
    rhs1 = float(np.sum(w * dx * ys))
    a = (S11 * rhs0 - S01 * rhs1) / det
    b = (-S01 * rhs0 + S00 * rhs1) / det
    var_a = S11 / det
    var_b = S00 / det
    # Total variance including x0 uncertainty: var_a + b^2 * x0_err^2
    se_fit = math.sqrt(max(0.0, var_a))
    se_tot = math.sqrt(max(0.0, var_a + (b * x0_err) ** 2))
    # Reduced chi2 if len(xs) > 2
    resid = ys - (a + b * dx)
    chi2 = float(np.sum(w * resid * resid))
    dof = max(1, len(xs) - 2)
    return {
        "y_matched": float(a),
        "se_fit": float(se_fit),
        "se_total": float(se_tot),
        "slope": float(b),
        "slope_se": float(math.sqrt(max(0.0, var_b))),
        "chi2_dof": float(chi2 / dof),
        "x_min": float(np.min(xs)),
        "x_max": float(np.max(xs)),
        "strictly_bracketed": bool(np.min(xs) <= x0 <= np.max(xs)),
    }


def main():
    with open("artifacts/cycle13_qmc_results.json", "r", encoding="utf-8") as f:
        data = json.load(f)
    by_tag = {c["tag"]: c for c in data["chains"]}

    scale_matches = {}
    for scale_name, magic_tag, pure_tags in [
        ("Scale_A", "L8_magic_b1.25_smA", ["L8_pureK3_b1.21_smA", "L8_pureK3_b1.225_smA", "L8_pureK3_b1.24_smA"]),
        ("Scale_B", "L8_magic_b1.50_smB", ["L8_pureK3_b1.44_smB", "L8_pureK3_b1.465_smB", "L8_pureK3_b1.49_smB"]),
    ]:
        cm = by_tag[magic_tag]
        cps = [by_tag[t] for t in pure_tags]
        scale_matches[scale_name] = {}
        for lv in ("0", "2", "4"):
            scale_matches[scale_name][f"APE_{lv}"] = {}
            for chi_key, r_key in [("chi22_orth", "R_iso_22"), ("chi33_orth", "R_iso_33"), ("chi33_orth", "R_iso_33_disj")]:
                xm = cm["ape"][lv][chi_key]["mean"]
                xme = cm["ape"][lv][chi_key]["se"]
                ym = cm["ape"][lv][r_key]["mean"]
                yme = cm["ape"][lv][r_key]["se"]
                if any(v is None or math.isnan(v) for v in (xm, xme, ym, yme)):
                    continue
                xs, ys, yes = [], [], []
                for cp in cps:
                    xv = cp["ape"][lv][chi_key]["mean"]
                    yv = cp["ape"][lv][r_key]["mean"]
                    yve = cp["ape"][lv][r_key]["se"]
                    if xv is not None and yv is not None and yve is not None and not any(math.isnan(z) for z in (xv, yv, yve)):
                        xs.append(xv); ys.append(yv); yes.append(yve)
                if len(xs) < 2:
                    continue
                fit = wls_interp_at_x0(xs, ys, yes, xm, xme)
                if fit is None:
                    continue
                dev_m = ym - TARGET_R
                dev_p = fit["y_matched"] - TARGET_R
                diff_r = ym - fit["y_matched"]
                se_diff = math.sqrt(yme * yme + fit["se_total"] ** 2)
                z_diff = diff_r / se_diff if se_diff > 0 else 0.0
                # Reduction in |R - sqrt(3)/2|
                abs_dev_m = abs(dev_m)
                abs_dev_p = abs(dev_p)
                red_pct = 100.0 * (1.0 - abs_dev_m / abs_dev_p) if abs_dev_p > 1e-12 else 0.0
                scale_matches[scale_name][f"APE_{lv}"][r_key] = {
                    "match_var": chi_key,
                    "magic_chi": xm,
                    "magic_chi_se": xme,
                    "magic_R": ym,
                    "magic_R_se": yme,
                    "magic_dev_from_target": dev_m,
                    "magic_z_from_target": dev_m / yme if yme > 0 else 0.0,
                    "pure_matched_R": fit["y_matched"],
                    "pure_matched_R_se": fit["se_total"],
                    "pure_dev_from_target": dev_p,
                    "pure_z_from_target": dev_p / fit["se_total"] if fit["se_total"] > 0 else 0.0,
                    "diff_magic_minus_pure": diff_r,
                    "se_diff": se_diff,
                    "z_diff": z_diff,
                    "abs_error_reduction_pct": red_pct,
                    "fit_details": fit,
                }

    # Glueball 0++ ratio m_{0++} / sqrt(sigma) across all chains
    glueball_table = []
    for c in data["chains"]:
        c22_4 = c["ape"]["4"]["chi22_orth"]
        c33_4 = c["ape"]["4"]["chi33_orth"]
        sig22 = c22_4["mean"] / 2.0 if (c22_4["mean"] is not None and c22_4["mean"] > 0) else None
        sig22_se = c22_4["se"] / 2.0 if (c22_4["se"] is not None) else None
        sig33 = c33_4["mean"] / 2.0 if (c33_4["mean"] is not None and c33_4["mean"] > 0) else None
        sig33_se = c33_4["se"] / 2.0 if (c33_4["se"] is not None) else None

        row = {
            "tag": c["tag"],
            "suite": c["suite"],
            "w_k3": c["w_k3"],
            "beta": c["beta"],
            "P_K3": c["P_K3"],
            "chi22_orth_ape4": c22_4,
            "chi33_orth_ape4": c33_4,
            "sigma22": {"mean": sig22, "se": sig22_se},
            "sigma33": {"mean": sig33, "se": sig33_se},
            "sqrt_sigma22": math.sqrt(sig22) if sig22 else None,
            "sqrt_sigma33": math.sqrt(sig33) if sig33 else None,
            "gevp_ratios": {},
        }
        for gname in ("gevp_all_8op", "gevp_k3_4op", "gevp_sq_4op", "single_k3_lv6", "single_k3_lv8"):
            g = c["glueball_0pp"][gname]
            g_out = {"corr": g["corr"], "m_eff": g["m_eff"], "m_over_sqrt_sigma22": {}, "m_over_sqrt_sigma33": {}}
            for tk in ("t0_1", "t1_2"):
                mv = g["m_eff"][tk]["mean"]
                me = g["m_eff"][tk]["se"]
                if mv is not None and me is not None and sig22 and sig22 > 0:
                    s = math.sqrt(sig22)
                    r = mv / s
                    # Propagate relative errors in quadrature (conservative, ignoring positive covariance)
                    re = r * math.sqrt((me / mv) ** 2 + (0.5 * sig22_se / sig22) ** 2) if mv > 0 else None
                    g_out["m_over_sqrt_sigma22"][tk] = {"mean": r, "se": re}
                if mv is not None and me is not None and sig33 and sig33 > 0:
                    s3 = math.sqrt(sig33)
                    r3 = mv / s3
                    re3 = r3 * math.sqrt((me / mv) ** 2 + (0.5 * sig33_se / sig33) ** 2) if mv > 0 else None
                    g_out["m_over_sqrt_sigma33"][tk] = {"mean": r3, "se": re3}
            row["gevp_ratios"][gname] = g_out
        glueball_table.append(row)

    out = {
        "target_sqrt3_over_2": TARGET_R,
        "scale_matched_isotropy": scale_matches,
        "glueball_0pp_table": glueball_table,
    }
    os.makedirs("artifacts", exist_ok=True)
    with open("artifacts/qmc_analysis_summary.json", "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print("=== SCALE-MATCHED ISOTROPY SUMMARY (APE=4) ===")
    for sc in ("Scale_A", "Scale_B"):
        for rk in ("R_iso_22", "R_iso_33", "R_iso_33_disj"):
            d = scale_matches[sc]["APE_4"].get(rk)
            if not d:
                continue
            print(f"{sc} {rk:14s} (chi={d['magic_chi']:.4f}, bracketed={d['fit_details']['strictly_bracketed']}): "
                  f"w*=2/3: {d['magic_R']:.5f}({d['magic_R_se']:.5f}) [dev={d['magic_dev_from_target']:+.5f}, z={d['magic_z_from_target']:+.2f}] | "
                  f"pureK3_matched: {d['pure_matched_R']:.5f}({d['pure_matched_R_se']:.5f}) [dev={d['pure_dev_from_target']:+.5f}, z={d['pure_z_from_target']:+.2f}] | "
                  f"err_red={d['abs_error_reduction_pct']:+.1f}%, z_diff={d['z_diff']:+.2f}")

    print("\n=== 0++ GLUEBALL VARIATIONAL GEVP SUMMARY (gevp_all_8op) ===")
    for row in glueball_table:
        g = row["gevp_ratios"]["gevp_all_8op"]
        m01 = g["m_eff"]["t0_1"]
        m12 = g["m_eff"]["t1_2"]
        r01_22 = g["m_over_sqrt_sigma22"].get("t0_1", {})
        r12_22 = g["m_over_sqrt_sigma22"].get("t1_2", {})
        r01_33 = g["m_over_sqrt_sigma33"].get("t0_1", {})
        s_m01 = f"{m01['mean']:.3f}({m01['se']:.3f})" if m01["mean"] is not None else "N/A"
        s_m12 = f"{m12['mean']:.3f}({m12['se']:.3f})" if m12["mean"] is not None else "N/A"
        s_r01 = f"{r01_22['mean']:.2f}({r01_22['se']:.2f})" if r01_22.get("mean") is not None else "N/A"
        s_r12 = f"{r12_22['mean']:.2f}({r12_22['se']:.2f})" if r12_22.get("mean") is not None else "N/A"
        s_r33 = f"{r01_33['mean']:.2f}({r01_33['se']:.2f})" if r01_33.get("mean") is not None else "N/A"
        print(f"{row['tag']:24s} sig22={row['sigma22']['mean']:.4f} m01={s_m01:14s} m12={s_m12:14s} "
              f"m01/s22={s_r01:12s} m12/s22={s_r12:12s} m01/s33={s_r33:12s}")


if __name__ == "__main__":
    main()
