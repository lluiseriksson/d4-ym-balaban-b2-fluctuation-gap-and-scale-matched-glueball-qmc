#!/usr/bin/env python3
"""
Generate 4 publication-grade vector PDF figures (+ 200 DPI PNG previews for visual audit)
for Cycle #13 (ARR-2026-7F4W67VFQW9MS81Q).

Reads:
  - artifacts/auxiliary_numerical_summary.json
  - artifacts/cycle13_qmc_results.json
  - artifacts/qmc_analysis_summary.json

Writes to paper/figures/ and artifacts/fig_previews/.
"""
from __future__ import annotations

import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.8,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.6,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.06,
})

# Colorblind-safe Okabe-Ito palette
C_BLUE = "#0072B2"
C_ORANGE = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_GREY = "#555555"
C_GOLD = "#E69F00"

TARGET_R = math.sqrt(3.0) / 2.0


def save_fig(fig, stem):
    os.makedirs("paper/figures", exist_ok=True)
    os.makedirs("artifacts/fig_previews", exist_ok=True)
    fig.savefig(f"paper/figures/{stem}.pdf", format="pdf")
    fig.savefig(f"artifacts/fig_previews/{stem}.png", dpi=180)
    plt.close(fig)
    print(f"SAVED paper/figures/{stem}.pdf")


def make_fig1(aux):
    curve = aux["curve_data"]
    al = np.array([r["alpha"] for r in curve])
    d4_p0 = np.array([r["d4_p0_norm"] for r in curve])
    d4_gmin = np.array([r["d4_gmin_norm"] for r in curve])
    d4_eqv = np.array([r["d4_gmin_eq_vsite"] for r in curve])
    z4_gmin = np.array([r["z4_gmin"] for r in curve])
    alpha_perf = aux["alpha_perf"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1), gridspec_kw={"width_ratios": [1.35, 1.0]})

    # Panel (a): Gap vs alpha
    ax1.plot(al, d4_eqv, color=C_BLUE, lw=2.0, label=r"$D_4$ global min (equal $V_{\mathrm{site}}=1$, $\times\sqrt{2}$)")
    ax1.plot(al, d4_gmin, color=C_GREEN, lw=2.0, label=r"$D_4$ global min on $\mathrm{BZ}_{2D_4}$ (equal $a$)")
    ax1.plot(al, d4_p0, color=C_GREEN, lw=1.1, ls="--", alpha=0.8, label=r"$D_4$ analytic $p\to 0$ branch")
    ax1.plot(al, z4_gmin, color=C_ORANGE, lw=1.9, ls="-.", label=r"$\mathbb{Z}^4$ Wilson global min on $\mathrm{BZ}_{2\mathbb{Z}^4}$")
    ax1.axhline(2.0, color=C_GREY, lw=1.1, ls=":", label=r"$\mathbb{Z}^4$ face-center ceiling ($2.00$)")
    ax1.axvline(alpha_perf, color=C_PURPLE, lw=1.0, ls="--", alpha=0.85)
    ax1.axvline(1.0, color=C_GOLD, lw=1.0, ls=":", alpha=0.9)

    # Mark key points cleanly
    r_a1 = [r for r in aux["key_alpha_scan"] if abs(r["alpha"] - 1.0) < 1e-12][0]
    r_ap = [r for r in aux["key_alpha_scan"] if abs(r["alpha"] - alpha_perf) < 1e-12][0]
    ax1.scatter([alpha_perf, 1.0], [r_ap["d4_global_min_norm"], r_a1["d4_global_min_norm"]],
                color=C_GREEN, s=36, zorder=5, edgecolor="black", linewidth=0.6)
    ax1.scatter([alpha_perf, 1.0], [r_ap["d4_global_min_eq_vsite"], r_a1["d4_global_min_eq_vsite"]],
                color=C_BLUE, s=36, zorder=5, edgecolor="black", linewidth=0.6)

    ax1.annotate(r"$\alpha_{\mathrm{perf}}^* \approx 0.843$", xy=(alpha_perf, 0.12),
                 xytext=(alpha_perf - 0.36, 0.22), fontsize=8.3, color=C_PURPLE,
                 arrowprops=dict(arrowstyle="->", color=C_PURPLE, lw=0.8))
    ax1.annotate(r"$\alpha=1$: $2.40$ ($3.39$ eq.-$V$)", xy=(1.0, 2.40),
                 xytext=(0.76, 0.92), fontsize=8.0, color="#00664B",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.85),
                 arrowprops=dict(arrowstyle="->", color=C_GREEN, lw=0.8))

    ax1.set_xlim(0.0, 1.55)
    ax1.set_ylim(0.0, 4.30)
    ax1.set_xlabel(r"Block-averaging staple weight $\alpha$")
    ax1.set_ylabel(r"Continuum-normalized gap $\widehat{\lambda}_{\mathrm{fluct}}$")
    ax1.set_title(r"(a) Global $b=2$ Balaban Fluctuation-Field Gap")
    ax1.grid(True, alpha=0.25, lw=0.6)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): Grouped bar comparison at alpha = 0, alpha_perf*, 1.0
    r_a0 = [r for r in aux["key_alpha_scan"] if abs(r["alpha"] - 0.0) < 1e-12][0]
    labels = [r"Straight" + "\n" + r"($\alpha=0$)",
              r"$O(a^2)$-Perfect" + "\n" + r"($\alpha_{\mathrm{perf}}^*$)",
              r"$K_3$-Diamond" + "\n" + r"($\alpha=1$)"]
    z4_vals = [r_a0["z4_global_min"], r_ap["z4_global_min"], r_a1["z4_global_min"]]
    d4_eqa = [r_a0["d4_global_min_norm"], r_ap["d4_global_min_norm"], r_a1["d4_global_min_norm"]]
    d4_eqv_b = [r_a0["d4_global_min_eq_vsite"], r_ap["d4_global_min_eq_vsite"], r_a1["d4_global_min_eq_vsite"]]

    x = np.arange(3)
    w = 0.25
    b1 = ax2.bar(x - w, z4_vals, width=w, color=C_ORANGE, edgecolor="black", lw=0.6, label=r"$\mathbb{Z}^4$ Wilson")
    b2 = ax2.bar(x, d4_eqa, width=w, color=C_GREEN, edgecolor="black", lw=0.6, label=r"$D_4$ (equal $a$)")
    b3 = ax2.bar(x + w, d4_eqv_b, width=w, color=C_BLUE, edgecolor="black", lw=0.6, label=r"$D_4$ (equal $V_{\mathrm{site}}$)")
    ax2.axhline(2.0, color=C_GREY, lw=1.1, ls=":")

    for bars in (b1, b2, b3):
        for bar in bars:
            h = bar.get_height()
            ax2.text(bar.get_x() + bar.get_width() / 2.0, h + 0.06, f"{h:.2f}",
                     ha="center", va="bottom", fontsize=7.6)

    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_ylim(0.0, 3.95)
    ax2.set_ylabel(r"Global minimum $\widehat{\lambda}_{\mathrm{fluct}}$")
    ax2.set_title(r"(b) Head-to-Head $D_4$ vs $\mathbb{Z}^4$ Benchmark")
    ax2.grid(True, axis="y", alpha=0.25, lw=0.6)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout()
    save_fig(fig, "fig1_balaban_b2_fluctuation_gap_d4_vs_z4")


def make_fig2(aux):
    curve = aux["curve_data"]
    al = np.array([r["alpha"] for r in curve])
    c4 = np.array([r["d4_c4"] for r in curve])
    alpha_perf = aux["alpha_perf"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.0))

    # Panel (a): c_{4,p}(alpha) parabola & unique zero
    ax1.plot(al, c4, color=C_BLUE, lw=2.1, label=r"$c_{4,p}(\alpha) = -\frac{12\alpha^2 - 54\alpha + 37}{36}$")
    ax1.axhline(0.0, color=C_GREY, lw=1.0, ls="--")
    ax1.scatter([0.0, alpha_perf, 1.0], [-37.0 / 36.0, 0.0, 5.0 / 36.0],
                color=[C_ORANGE, C_PURPLE, C_GREEN], s=48, zorder=5, edgecolor="black", lw=0.7)
    ax1.annotate(r"$\alpha=0$: $-37/36$", xy=(0.0, -37.0 / 36.0), xytext=(0.14, -1.04),
                 fontsize=8.3, color=C_ORANGE, arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=0.8))
    ax1.annotate(r"$\alpha_{\mathrm{perf}}^* = \frac{27-\sqrt{285}}{12} \approx 0.8432$" + "\n" + r"$c_{4,p}(\alpha_{\mathrm{perf}}^*) = 0$",
                 xy=(alpha_perf, 0.0), xytext=(0.18, 0.20),
                 fontsize=8.3, color=C_PURPLE, arrowprops=dict(arrowstyle="->", color=C_PURPLE, lw=0.8))
    ax1.annotate(r"$\alpha=1$: $+5/36$", xy=(1.0, 5.0 / 36.0), xytext=(1.02, -0.35),
                 fontsize=8.3, color=C_GREEN, arrowprops=dict(arrowstyle="->", color=C_GREEN, lw=0.8))

    ax1.set_xlim(-0.04, 1.45)
    ax1.set_ylim(-1.18, 0.58)
    ax1.set_xlabel(r"Block-averaging weight $\alpha$")
    ax1.set_ylabel(r"Tree-level $O(a^2 p^4)$ coefficient $c_{4,p}(\alpha)$")
    ax1.set_title(r"(a) Exact $b=2$ $D_4$ Coarse-Action $O(a^2 p^4)$ Artifact")
    ax1.grid(True, alpha=0.25, lw=0.6)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): log-log convergence of max relative dispersion error & Z4 polarization anisotropy
    rg = aux["rg_scaling"]
    ks = np.array([r["k_norm"] for r in rg["D4"]["alpha_0"]["points"]])
    d4_0 = np.array([r["max_rel_dev"] for r in rg["D4"]["alpha_0"]["points"]])
    d4_1 = np.array([r["max_rel_dev"] for r in rg["D4"]["alpha_1"]["points"]])
    d4_p = np.array([r["max_rel_dev"] for r in rg["D4"]["alpha_perf"]["points"]])
    d4_aniso = np.array([r["max_pol_aniso"] for r in rg["D4"]["alpha_perf"]["points"]])
    z4_aniso_0 = np.array([r["max_pol_aniso"] for r in rg["Z4"]["alpha_0"]["points"]])
    z4_aniso_1 = np.array([r["max_pol_aniso"] for r in rg["Z4"]["alpha_1"]["points"]])

    ax2.loglog(ks, d4_0, "o-", color=C_ORANGE, lw=1.6, ms=5, label=r"$D_4$ ($\alpha=0$): $|c_4|\|k\|^2$ (isotropic)")
    ax2.loglog(ks, d4_1, "s-", color=C_GREEN, lw=1.6, ms=5, label=r"$D_4$ ($\alpha=1$): $|c_4|\|k\|^2$ (isotropic)")
    ax2.loglog(ks, z4_aniso_0, "^--", color=C_GOLD, lw=1.4, ms=5, label=r"$\mathbb{Z}^4$ ($\alpha=0$) pol. splitting $\propto \|k\|^2$")
    ax2.loglog(ks, z4_aniso_1, "v--", color=C_GREY, lw=1.3, ms=4.5, label=r"$\mathbb{Z}^4$ ($\alpha=1$) pol. splitting $\propto \|k\|^2$")
    ax2.loglog(ks, d4_p, "D-", color=C_BLUE, lw=2.1, ms=5.5, label=r"$D_4$ ($\alpha_{\mathrm{perf}}^*$): $O(\|k\|^4)$ perfect!")
    ax2.loglog(ks, d4_aniso, "x:", color=C_PURPLE, lw=1.4, ms=5, label=r"$D_4$ ($\alpha_{\mathrm{perf}}^*$) pol. splitting $\propto \|k\|^4$")

    # Reference slope lines
    k_ref = np.array([0.024, 0.14])
    ax2.loglog(k_ref, 0.0080 * (k_ref ** 4), color=C_BLUE, ls=":", lw=0.95, alpha=0.7)
    ax2.text(0.022, 6.5e-8, r"slope $= 4.00$ ($O(a^4 k^6)$)", fontsize=7.9, color=C_BLUE)

    ax2.set_xlabel(r"Coarse momentum norm $\|k\|$")
    ax2.set_ylabel(r"Max relative deviation / pol. splitting")
    ax2.set_title(r"(b) 4D Random-Direction $H_{\mathrm{eff}}^{(b=2)}(k;\alpha)$ Scaling")
    ax2.xaxis.set_minor_formatter(plt.NullFormatter())
    ax2.set_xticks([0.02, 0.04, 0.08, 0.16, 0.32])
    ax2.set_xticklabels([r"$0.02$", r"$0.04$", r"$0.08$", r"$0.16$", r"$0.32$"])
    ax2.grid(True, which="both", alpha=0.22, lw=0.5)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.0)

    fig.tight_layout()
    save_fig(fig, "fig2_perfect_rg_c4_alpha_and_isotropy")


def make_fig3(qmc, ana):
    by_tag = {c["tag"]: c for c in qmc["chains"]}
    fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.1))

    configs = [
        ("Scale_A", "L8_magic_b1.25_smA",
         ["L8_pureK3_b1.21_smA", "L8_pureK3_b1.225_smA", "L8_pureK3_b1.24_smA"],
         r"(a) Scale A ($\beta_{w^*}=1.25$, $\chi_{22}\approx 0.28$)"),
        ("Scale_B", "L8_magic_b1.50_smB",
         ["L8_pureK3_b1.44_smB", "L8_pureK3_b1.465_smB", "L8_pureK3_b1.49_smB"],
         r"(b) Scale B ($\beta_{w^*}=1.50$, $\chi_{22}\approx 0.12$)"),
    ]

    for ax, (sc, mtag, ptags, title) in zip(axes, configs):
        cm = by_tag[mtag]
        cps = [by_tag[t] for t in ptags]
        d22 = ana["scale_matched_isotropy"][sc]["APE_4"].get("R_iso_22")
        d33 = ana["scale_matched_isotropy"][sc]["APE_4"].get("R_iso_33")

        # Plot pure K3 R_iso(2,2) vs chi22_orth (APE=4)
        px = np.array([c["ape"]["4"]["chi22_orth"]["mean"] for c in cps])
        pxe = np.array([c["ape"]["4"]["chi22_orth"]["se"] for c in cps])
        py = np.array([c["ape"]["4"]["R_iso_22"]["mean"] for c in cps])
        pye = np.array([c["ape"]["4"]["R_iso_22"]["se"] for c in cps])

        ax.errorbar(px, py, xerr=pxe, yerr=pye, fmt="o-", color=C_ORANGE, lw=1.4, ms=6, capsize=3,
                    label=r"Pure $K_3$ ($w=1$) $R_{\mathrm{iso}}(2,2)$")

        # Plot WLS interpolated matched point
        if d22:
            mx = d22["magic_chi"]; mxe = d22["magic_chi_se"]
            my = d22["magic_R"]; mye = d22["magic_R_se"]
            py_m = d22["pure_matched_R"]; py_me = d22["pure_matched_R_se"]
            ax.errorbar([mx], [py_m], yerr=[py_me], fmt="s", color=C_GOLD, ms=6.5, capsize=3,
                        markeredgecolor="black", markeredgewidth=0.7, zorder=6,
                        label=r"Pure $K_3$ matched at $\chi_{22}(w^*)$")
            ax.errorbar([mx], [my], xerr=[mxe], yerr=[mye], fmt="D", color=C_BLUE, ms=7.2, capsize=3,
                        markeredgecolor="black", markeredgewidth=0.7, zorder=7,
                        label=r"Magic $w^*=2/3$ $R_{\mathrm{iso}}(2,2)$")

        # Also plot R_iso(3,3) at APE=4 if clean
        if d33 and d33["magic_R_se"] < 0.06:
            px3 = np.array([c["ape"]["4"]["chi33_orth"]["mean"] for c in cps if c["ape"]["4"]["R_iso_33"]["mean"] is not None])
            py3 = np.array([c["ape"]["4"]["R_iso_33"]["mean"] for c in cps if c["ape"]["4"]["R_iso_33"]["mean"] is not None])
            py3e = np.array([c["ape"]["4"]["R_iso_33"]["se"] for c in cps if c["ape"]["4"]["R_iso_33"]["mean"] is not None])
            if len(px3) >= 2:
                ax.errorbar(px3, py3, yerr=py3e, fmt="^--", color=C_PURPLE, lw=1.1, ms=5, capsize=2.5, alpha=0.85,
                            label=r"Pure $K_3$ $R_{\mathrm{iso}}(3,3)$")
            ax.errorbar([d33["magic_chi"]], [d33["magic_R"]], xerr=[d33["magic_chi_se"]], yerr=[d33["magic_R_se"]],
                        fmt="*", color=C_GREEN, ms=10, capsize=3, markeredgecolor="black", markeredgewidth=0.6, zorder=8,
                        label=r"Magic $w^*=2/3$ $R_{\mathrm{iso}}(3,3)$")

        ax.axhline(TARGET_R, color=C_GREY, lw=1.2, ls="--", label=r"$\mathrm{SO}(4)$ target $\sqrt{3}/2 \approx 0.8660$")
        ax.set_xlabel(r"Physical orthogonal Creutz string tension $\chi_{\mathrm{orth}}$ (APE $=4$)")
        ax.set_ylabel(r"Rotational isotropy ratio $R_{\mathrm{iso}} = \chi_{60^\circ}/\chi_{\mathrm{orth}}$")
        ax.set_title(title)
        ax.grid(True, alpha=0.25, lw=0.6)
        ax.legend(loc="best", frameon=True, framealpha=0.90, fontsize=7.4)

    fig.tight_layout()
    save_fig(fig, "fig3_scale_matched_l8_isotropy")


def make_fig4(qmc, ana):
    by_tag = {c["tag"]: c for c in qmc["chains"]}
    ana_by_tag = {r["tag"]: r for r in ana["glueball_0pp_table"]}

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.1))

    # Panel (a): Normalized GEVP principal correlators C(t)/C(0) in confining window
    gb_chains = [
        ("L8_magic_b1.20_gb", r"$w^*=2/3,\ \beta=1.20$", C_BLUE, "o"),
        ("L8_magic_b1.25_smA", r"$w^*=2/3,\ \beta=1.25$", C_GREEN, "s"),
        ("L8_magic_b1.30_gb", r"$w^*=2/3,\ \beta=1.30$", C_ORANGE, "D"),
        ("L8_pureK3_b1.225_smA", r"Pure $K_3,\ \beta=1.225$", C_PURPLE, "^"),
    ]
    ts = np.array([0, 1, 2, 3, 4], dtype=np.float64)
    t_dense = np.linspace(0.0, 4.0, 100)
    offsets = [-0.07, -0.02, 0.03, 0.08]

    for (tag, lbl, col, mk), dx in zip(gb_chains, offsets):
        g = by_tag[tag]["glueball_0pp"]["gevp_all_8op"]
        ys, ylo, yhi, t_ok = [], [], [], []
        for dt in range(5):
            v = g["corr"][str(dt)]["mean"]
            e = g["corr"][str(dt)]["se"]
            if v is not None and v > 0:
                t_ok.append(dt + dx)
                ys.append(v)
                ylo.append(min(e, 0.9 * v))
                yhi.append(e)
        ax1.errorbar(t_ok, ys, yerr=[ylo, yhi], fmt=mk, color=col, ms=5.5, capsize=2.8, label=lbl, zorder=5)
        # Overlay cosh curve from t0->1 effective mass
        m01 = g["m_eff"]["t0_1"]["mean"]
        if m01 is not None and m01 > 0:
            c_fit = np.cosh(m01 * (t_dense - 4.0)) / np.cosh(m01 * 4.0)
            ax1.plot(t_dense, c_fit, color=col, lw=1.1, alpha=0.65, ls="--")

    ax1.set_yscale("log")
    ax1.set_xlim(-0.3, 4.3)
    ax1.set_ylim(2e-4, 1.6)
    ax1.set_xticks([0, 1, 2, 3, 4])
    ax1.set_xlabel(r"Euclidean time separation $\Delta t$ (lattice slices, $L=8$)")
    ax1.set_ylabel(r"Normalized $0^{++}$ GEVP correlator $C_0(\Delta t)/C_0(0)$")
    ax1.set_title(r"(a) 3D FCC $K_3$-APE $0^{++}$ Variational Correlators")
    ax1.grid(True, which="both", alpha=0.22, lw=0.5)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.8)

    # Panel (b): Dimensionless ratio m_{0++} / sqrt(sigma) across confining chains vs continuum benchmark
    plot_tags = [
        ("L8_magic_b1.20_gb", r"$w^*$, $\beta=1.20$"),
        ("L8_magic_b1.25_smA", r"$w^*$, $\beta=1.25$"),
        ("L8_magic_b1.30_gb", r"$w^*$, $\beta=1.30$"),
        ("L8_pureK3_b1.21_smA", r"$K_3$, $\beta=1.21$"),
        ("L8_pureK3_b1.225_smA", r"$K_3$, $\beta=1.225$"),
        ("L8_pureK3_b1.24_smA", r"$K_3$, $\beta=1.24$"),
    ]
    ax2.axhspan(3.40, 3.70, color=C_SKY, alpha=0.25, label="4D $\\mathrm{SU}(3)$ continuum band (3.40\u20133.70)")
    ax2.axhline(3.55, color=C_BLUE, lw=1.0, ls=":", alpha=0.7)

    xs_idx = np.arange(len(plot_tags))
    r01_vals, r01_errs = [], []
    r12_x, r12_vals, r12_errs = [], [], []
    for i, (tag, _) in enumerate(plot_tags):
        row = ana_by_tag[tag]["gevp_ratios"]["gevp_all_8op"]
        d01 = row["m_over_sqrt_sigma22"].get("t0_1", {})
        d12 = row["m_over_sqrt_sigma22"].get("t1_2", {})
        r01_vals.append(d01.get("mean", float("nan")))
        r01_errs.append(d01.get("se", 0.0))
        if d12.get("mean") is not None and d12.get("se") is not None and d12["se"] < 2.5:
            r12_x.append(i + 0.16)
            r12_vals.append(d12["mean"])
            r12_errs.append(d12["se"])

    ax2.errorbar(xs_idx - 0.12, r01_vals, yerr=r01_errs, fmt="o", color=C_BLUE, ms=6.2, capsize=3,
                 label=r"$m_{\mathrm{eff}}(0\to 1)/\sqrt{\sigma_{22}}$ (8-op GEVP)")
    if r12_x:
        ax2.errorbar(r12_x, r12_vals, yerr=r12_errs, fmt="s", color=C_ORANGE, ms=5.8, capsize=3,
                     label=r"$m_{\mathrm{eff}}(1\to 2)/\sqrt{\sigma_{22}}$ (8-op GEVP)")

    ax2.set_xticks(xs_idx)
    ax2.set_xticklabels([lbl for _, lbl in plot_tags], rotation=22, ha="right", fontsize=8.0)
    ax2.set_ylabel(r"Dimensionless ratio $m_{0^{++}} / \sqrt{\sigma}$")
    ax2.set_title(r"(b) $0^{++}$ Glueball Mass-Gap Ratio vs Continuum $\mathrm{SU}(3)$")
    ax2.set_ylim(1.25, 6.85)
    ax2.grid(True, axis="y", alpha=0.25, lw=0.6)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.6)

    fig.tight_layout()
    save_fig(fig, "fig4_d4_0pp_glueball_gevp")


def main():
    with open("artifacts/auxiliary_numerical_summary.json", "r", encoding="utf-8") as f:
        aux = json.load(f)
    make_fig1(aux)
    make_fig2(aux)
    if os.path.exists("artifacts/cycle13_qmc_results.json") and os.path.exists("artifacts/qmc_analysis_summary.json"):
        with open("artifacts/cycle13_qmc_results.json", "r", encoding="utf-8") as f:
            qmc = json.load(f)
        with open("artifacts/qmc_analysis_summary.json", "r", encoding="utf-8") as f:
            ana = json.load(f)
        make_fig3(qmc, ana)
        make_fig4(qmc, ana)
    print("ALL REQUESTED FIGURES GENERATED.")


if __name__ == "__main__":
    main()
