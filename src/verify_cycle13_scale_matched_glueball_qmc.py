#!/usr/bin/env python3
"""
Cycle #13 (ARR-2026-7F4W67VFQW9MS81Q) 4D SU(3) Wrap-Free L=8 Scale-Matched Continuum-Scaling
& 0++ Scalar Glueball Variational GEVP QMC Campaign on the 4D D_4 Lattice.

Features:
  - Exact vectorized conflict-free Cabibbo-Marinari (1 HB + 1 OR) SU(3) updates on L=8 D_4 torus
    (2,048 sites, 24,576 links, 0/18 self-wrapping 3x3 orthogonal planes).
  - Exact W(F_4)-symmetric 4D D_4 K_3-staple APE smearing (alpha=0.5, n_APE in {0, 2, 4})
    for wrap-free Creutz ratios chi_{22}, chi_{33} and rotational isotropy R_iso(2,2), R_iso(3,3).
  - Exact 3D spatial-only FCC (A_3) K_3-staple APE smearing (alpha_3D=0.5, n_3D in {2, 4, 6, 8})
    applied independently on every time slice x_mu = t across ALL 4 Euclidean time axes mu in {0,1,2,3}
    (zero time-slice mixing => strictly transfer-matrix positive semidefinite!), extracting an
    8-operator (4 smearing levels x {spatial K_3, spatial square}) 0++ scalar glueball variational
    GEVP correlator C_{ab}(t), effective mass a*m_{0++}, and continuum ratio m_{0++}/sqrt(sigma).
  - Exact leave-one-out blocked jackknife (n_blocks=10) for ALL observables (linear, Creutz,
    ratios, and GEVP masses).
  - 10 wrap-free L=8 chains (n_therm=160, n_meas=200, meas_stride=4 -> 50 independent samples,
    10 jackknife blocks of 5):
      * Scale A (chi22 ~ 0.28): magic b=1.25 vs pureK3 b in {1.21, 1.225, 1.24}
      * Scale B (chi22 ~ 0.117): magic b=1.50 vs pureK3 b in {1.44, 1.465, 1.49}
      * Glueball confining window: magic b=1.20 and b=1.30
"""
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

POS_ROOTS = [
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
]
ALL_ROOTS = POS_ROOTS + [tuple(-x for x in r) for r in POS_ROOTS]
ROOT_MAP = {r: (i, 1) for i, r in enumerate(POS_ROOTS)}
for _i, _r in enumerate(POS_ROOTS):
    ROOT_MAP[tuple(-x for x in _r)] = (_i, -1)


def add4(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def sub4(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def dot4(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def build_d4_torus(L):
    sites = []
    site_idx = {}
    for x0 in range(L):
        for x1 in range(L):
            for x2 in range(L):
                for x3 in range(L):
                    if (x0 + x1 + x2 + x3) % 2 == 0:
                        site_idx[(x0, x1, x2, x3)] = len(sites)
                        sites.append((x0, x1, x2, x3))
    N = len(sites)
    n_links = 12 * N

    def wrap(x):
        return (x[0] % L, x[1] % L, x[2] % L, x[3] % L)

    def link_id(x, r):
        idx, sgn = ROOT_MAP[r]
        if sgn == 1:
            return site_idx[wrap(x)] * 12 + idx
        else:
            return n_links + site_idx[wrap(add4(x, r))] * 12 + idx

    # K3 triangles and Ptet 4-cycles per site
    def canon_poly(verts):
        mn = min(verts)
        return tuple(sorted(sub4(v, mn) for v in verts))

    root_set = set(ALL_ROOTS)
    k3_rel = []
    seen_k3 = set()
    for a in ALL_ROOTS:
        for b in ALL_ROOTS:
            if sub4(b, a) in root_set:
                key = canon_poly([(0, 0, 0, 0), a, b])
                if key not in seen_k3:
                    seen_k3.add(key)
                    k3_rel.append(key)
    assert len(k3_rel) == 32, f"got {len(k3_rel)} k3"

    k4_rel = []
    seen_k4 = set()
    for i, a in enumerate(ALL_ROOTS):
        for j in range(i + 1, len(ALL_ROOTS)):
            b = ALL_ROOTS[j]
            if sub4(b, a) not in root_set:
                continue
            for k in range(j + 1, len(ALL_ROOTS)):
                c = ALL_ROOTS[k]
                if sub4(c, a) in root_set and sub4(c, b) in root_set:
                    key = canon_poly([(0, 0, 0, 0), a, b, c])
                    if key not in seen_k4:
                        seen_k4.add(key)
                        k4_rel.append(key)
    assert len(k4_rel) == 24, f"got {len(k4_rel)} k4"

    ptet_rel = []
    for v0, v1, v2, v3 in k4_rel:
        ptet_rel.append((v0, v1, v2, v3))
        ptet_rel.append((v0, v1, v3, v2))
        ptet_rel.append((v0, v2, v1, v3))
    assert len(ptet_rel) == 72

    # 4D K3 staples (8 per link) & Ptet staples (24 per link)
    k3_staples = [[] for _ in range(12)]
    pt_staples = [[] for _ in range(12)]
    for d in range(12):
        ed = POS_ROOTS[d]
        for r1 in ALL_ROOTS:
            r2 = sub4(ed, r1)
            if r2 in root_set:
                k3_staples[d].append(((ed, sub4(r1, ed)), (r1, sub4((0, 0, 0, 0), r1))))
        assert len(k3_staples[d]) == 8

        seen_ps = set()
        for q in ptet_rel:
            for s in range(4):
                u = q[s]
                v = q[(s + 1) % 4]
                diff = sub4(v, u)
                if diff == ed:
                    w2 = sub4(q[(s + 2) % 4], u)
                    w3 = sub4(q[(s + 3) % 4], u)
                    key = (w2, w3)
                    if key not in seen_ps:
                        seen_ps.add(key)
                        pt_staples[d].append(((ed, sub4(w2, ed)), (w2, sub4(w3, w2)), (w3, sub4((0, 0, 0, 0), w3))))
                elif diff == tuple(-x for x in ed):
                    w2 = sub4(q[(s + 3) % 4], v)
                    w3 = sub4(q[(s + 2) % 4], v)
                    key = (w2, w3)
                    if key not in seen_ps:
                        seen_ps.add(key)
                        pt_staples[d].append(((ed, sub4(w2, ed)), (w2, sub4(w3, w2)), (w3, sub4((0, 0, 0, 0), w3))))
        assert len(pt_staples[d]) == 24

    # Color classes for conflict-free vectorized updates: (dir d, 2^4 site parity)
    color_batches = []
    for d in range(12):
        by_par = {}
        for s_i, x in enumerate(sites):
            par = (x[0] & 1, x[1] & 1, x[2] & 1, x[3] & 1)
            by_par.setdefault(par, []).append(s_i)
        for par, slist in sorted(by_par.items()):
            s_arr = np.array(slist, dtype=np.int32)
            lids = s_arr * 12 + d
            k3_idx = np.empty((len(slist), 8, 2), dtype=np.int32)
            pt_idx = np.empty((len(slist), 24, 3), dtype=np.int32)
            for m, s_i in enumerate(slist):
                x = sites[s_i]
                for k, ((o1, r1), (o2, r2)) in enumerate(k3_staples[d]):
                    k3_idx[m, k, 0] = link_id(add4(x, o1), r1)
                    k3_idx[m, k, 1] = link_id(add4(x, o2), r2)
                for k, ((o1, r1), (o2, r2), (o3, r3)) in enumerate(pt_staples[d]):
                    pt_idx[m, k, 0] = link_id(add4(x, o1), r1)
                    pt_idx[m, k, 1] = link_id(add4(x, o2), r2)
                    pt_idx[m, k, 2] = link_id(add4(x, o3), r3)
            color_batches.append((lids, k3_idx, pt_idx))

    # Full-lattice 4D K3-staple table for 4D APE smearing
    all_k3_staples = np.empty((n_links, 8, 2), dtype=np.int32)
    for s_i, x in enumerate(sites):
        for d in range(12):
            lid = s_i * 12 + d
            for k, ((o1, r1), (o2, r2)) in enumerate(k3_staples[d]):
                all_k3_staples[lid, k, 0] = link_id(add4(x, o1), r1)
                all_k3_staples[lid, k, 1] = link_id(add4(x, o2), r2)

    # Full-lattice K3 and Ptet plaquette indices
    k3_plaq_idx = np.empty((N * 32, 3), dtype=np.int32)
    pt_plaq_idx = np.empty((N * 72, 4), dtype=np.int32)
    c3 = c4 = 0
    for s_i, x in enumerate(sites):
        for v0, v1, v2 in k3_rel:
            k3_plaq_idx[c3, 0] = link_id(add4(x, v0), sub4(v1, v0))
            k3_plaq_idx[c3, 1] = link_id(add4(x, v1), sub4(v2, v1))
            k3_plaq_idx[c3, 2] = link_id(add4(x, v2), sub4(v0, v2))
            c3 += 1
        for v0, v1, v2, v3 in ptet_rel:
            pt_plaq_idx[c4, 0] = link_id(add4(x, v0), sub4(v1, v0))
            pt_plaq_idx[c4, 1] = link_id(add4(x, v1), sub4(v2, v1))
            pt_plaq_idx[c4, 2] = link_id(add4(x, v2), sub4(v3, v2))
            pt_plaq_idx[c4, 3] = link_id(add4(x, v3), sub4(v0, v3))
            c4 += 1

    # Planar Wilson loops: orth (18 = 6 cp + 12 disj) and 60-deg (48)
    planes = {"orth": [], "disj": [], "cp": [], "60": []}
    for i in range(12):
        for j in range(i + 1, 12):
            ri, rj = POS_ROOTS[i], POS_ROOTS[j]
            dp = dot4(ri, rj)
            if dp == 0:
                planes["orth"].append((ri, rj))
                if any(abs(ri[k]) == 1 and abs(rj[k]) == 1 for k in range(4)):
                    planes["cp"].append((ri, rj))
                else:
                    planes["disj"].append((ri, rj))
            elif dp == 1:
                planes["60"].append((ri, rj))
            elif dp == -1:
                planes["60"].append((ri, tuple(-x for x in rj)))
    assert len(planes["orth"]) == 18 and len(planes["cp"]) == 6 and len(planes["disj"]) == 12 and len(planes["60"]) == 48

    def build_rect_indices(plane_list, R, T):
        perim = 2 * (R + T)
        arr = np.empty((N * len(plane_list), perim), dtype=np.int32)
        row = 0
        for x in sites:
            for r1, r2 in plane_list:
                nr1 = tuple(-v for v in r1)
                nr2 = tuple(-v for v in r2)
                cur = x
                k = 0
                for _ in range(R):
                    arr[row, k] = link_id(cur, r1); cur = add4(cur, r1); k += 1
                for _ in range(T):
                    arr[row, k] = link_id(cur, r2); cur = add4(cur, r2); k += 1
                for _ in range(R):
                    arr[row, k] = link_id(cur, nr1); cur = add4(cur, nr1); k += 1
                for _ in range(T):
                    arr[row, k] = link_id(cur, nr2); cur = add4(cur, nr2); k += 1
                row += 1
        return arr

    wilson_idx = {}
    for fam in ("orth", "disj", "cp", "60"):
        for (R, T) in [(1, 1), (1, 2), (2, 2), (2, 3), (3, 3)]:
            wilson_idx[f"{fam}_{R}x{T}"] = build_rect_indices(planes[fam], R, T)

    # =========================================================================
    # 3D SPATIAL-ONLY FCC (A_3) GEOMETRY FOR 0++ GLUEBALL VARIATIONAL GEVP
    # For each Euclidean time axis mu in {0, 1, 2, 3}:
    #   - 6 purely spatial positive roots (e_{j,mu} == 0)
    #   - 4 purely spatial K3 staples per spatial link (zero time-slice mixing!)
    #   - 8 purely spatial K3 triangles per site per time slice t in {0..L-1}
    #   - 3 purely spatial planar squares per site per time slice t in {0..L-1}
    # =========================================================================
    spatial_axes = []
    for mu in range(4):
        sp_dirs = [d for d in range(12) if POS_ROOTS[d][mu] == 0]
        assert len(sp_dirs) == 6
        sp_all_roots = [r for r in ALL_ROOTS if r[mu] == 0]
        sp_root_set = set(sp_all_roots)
        assert len(sp_all_roots) == 12

        # Spatial K3 staples (4 per spatial link)
        sp_k3_st = {}
        for d in sp_dirs:
            ed = POS_ROOTS[d]
            sts = []
            for r1 in sp_all_roots:
                r2 = sub4(ed, r1)
                if r2 in sp_root_set:
                    sts.append(((ed, sub4(r1, ed)), (r1, sub4((0, 0, 0, 0), r1))))
            assert len(sts) == 4
            sp_k3_st[d] = sts

        # Spatial link IDs & 4-staple table (6*N links)
        sp_lids = np.empty(6 * N, dtype=np.int32)
        sp_staples = np.empty((6 * N, 4, 2), dtype=np.int32)
        idx_c = 0
        for s_i, x in enumerate(sites):
            for d in sp_dirs:
                sp_lids[idx_c] = s_i * 12 + d
                for k, ((o1, r1), (o2, r2)) in enumerate(sp_k3_st[d]):
                    sp_staples[idx_c, k, 0] = link_id(add4(x, o1), r1)
                    sp_staples[idx_c, k, 1] = link_id(add4(x, o2), r2)
                idx_c += 1

        # Spatial K3 triangles per site (8) & spatial planar squares per site (3)
        sp_k3_rel = [t for t in k3_rel if t[0][mu] == 0 and t[1][mu] == 0 and t[2][mu] == 0]
        assert len(sp_k3_rel) == 8, f"got {len(sp_k3_rel)} sp_k3"
        sp_sq_rel = []
        for ii in range(len(sp_dirs)):
            for jj in range(ii + 1, len(sp_dirs)):
                ra = POS_ROOTS[sp_dirs[ii]]
                rb = POS_ROOTS[sp_dirs[jj]]
                if dot4(ra, rb) == 0:
                    sp_sq_rel.append((ra, rb))
        assert len(sp_sq_rel) == 3

        # Group spatial K3 and square plaquettes by time slice t = x[mu] in 0..L-1
        sites_per_slice = N // L
        k3_by_t = np.empty((L, sites_per_slice * 8, 3), dtype=np.int32)
        sq_by_t = np.empty((L, sites_per_slice * 3, 4), dtype=np.int32)
        cnt_k3 = [0] * L
        cnt_sq = [0] * L
        for x in sites:
            t = x[mu]
            for v0, v1, v2 in sp_k3_rel:
                c = cnt_k3[t]
                k3_by_t[t, c, 0] = link_id(add4(x, v0), sub4(v1, v0))
                k3_by_t[t, c, 1] = link_id(add4(x, v1), sub4(v2, v1))
                k3_by_t[t, c, 2] = link_id(add4(x, v2), sub4(v0, v2))
                cnt_k3[t] += 1
            for ra, rb in sp_sq_rel:
                nra = tuple(-v for v in ra)
                nrb = tuple(-v for v in rb)
                c = cnt_sq[t]
                sq_by_t[t, c, 0] = link_id(x, ra)
                sq_by_t[t, c, 1] = link_id(add4(x, ra), rb)
                sq_by_t[t, c, 2] = link_id(add4(add4(x, ra), rb), nra)
                sq_by_t[t, c, 3] = link_id(add4(x, rb), nrb)
                cnt_sq[t] += 1
        spatial_axes.append({
            "mu": mu,
            "sp_lids": sp_lids,
            "sp_staples": sp_staples,
            "k3_by_t": k3_by_t,
            "sq_by_t": sq_by_t,
        })

    return {
        "L": L, "N": N, "n_links": n_links, "sites": sites, "site_idx": site_idx,
        "color_batches": color_batches, "all_k3_staples": all_k3_staples,
        "k3_plaq_idx": k3_plaq_idx, "pt_plaq_idx": pt_plaq_idx,
        "wilson_idx": wilson_idx, "spatial_axes": spatial_axes,
    }


def haar_su3(rng, n):
    z = rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3))
    q, r = np.linalg.qr(z)
    d = np.diagonal(r, axis1=1, axis2=2)
    ph = d / np.abs(d)
    q = q * ph[:, None, :]
    det = np.linalg.det(q)
    q = q / (det[:, None, None] ** (1.0 / 3.0))
    return q


def reunitarize_su3(U):
    c0 = U[:, :, 0]
    c0 = c0 / np.linalg.norm(c0, axis=1, keepdims=True)
    c1 = U[:, :, 1]
    c1 = c1 - np.sum(np.conj(c0) * c1, axis=1, keepdims=True) * c0
    c1 = c1 / np.linalg.norm(c1, axis=1, keepdims=True)
    c2 = np.conj(np.cross(c0, c1))
    return np.stack([c0, c1, c2], axis=2)


def kp_su2_batch(rng, a_vals):
    n = len(a_vals)
    a0 = np.empty(n, dtype=np.float64)
    small = a_vals < 1e-10
    if np.any(small):
        a0[small] = rng.uniform(-1.0, 1.0, size=int(np.sum(small)))
    rem = np.where(~small)[0]
    while len(rem) > 0:
        a = a_vals[rem]
        r1 = np.clip(rng.random(len(rem)), 1e-15, 1.0)
        r2 = np.clip(rng.random(len(rem)), 1e-15, 1.0)
        r3 = rng.random(len(rem))
        r4 = rng.random(len(rem))
        lam2 = -(np.log(r1) + (np.cos(2.0 * math.pi * r3) ** 2) * np.log(r2)) / (2.0 * a)
        ok = (lam2 <= 1.0) & (r4 * r4 <= 1.0 - lam2)
        if np.any(ok):
            a0[rem[ok]] = 1.0 - 2.0 * lam2[ok]
        rem = rem[~ok]
    rad = np.sqrt(np.maximum(0.0, 1.0 - a0 * a0))
    v = rng.normal(size=(n, 3))
    v = v / np.linalg.norm(v, axis=1, keepdims=True)
    return a0, rad * v[:, 0], rad * v[:, 1], rad * v[:, 2]


def su2_from_q(x0, x1, x2, x3):
    m = np.empty((len(x0), 2, 2), dtype=np.complex128)
    m[:, 0, 0] = x0 + 1j * x3
    m[:, 0, 1] = x2 + 1j * x1
    m[:, 1, 0] = -x2 + 1j * x1
    m[:, 1, 1] = x0 - 1j * x3
    return m


def extract_su2_block(W, i, j):
    w00 = W[:, i, i]; w01 = W[:, i, j]; w10 = W[:, j, i]; w11 = W[:, j, j]
    a0 = 0.5 * (w00.real + w11.real)
    a1 = 0.5 * (w01.imag + w10.imag)
    a2 = 0.5 * (w01.real - w10.real)
    a3 = 0.5 * (w00.imag - w11.imag)
    k = np.sqrt(a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3)
    return a0, a1, a2, a3, k


def left_mul_subgroup(U, R2, i, j):
    u_i = U[:, i, :].copy()
    u_j = U[:, j, :].copy()
    U[:, i, :] = R2[:, 0, 0:1] * u_i + R2[:, 0, 1:2] * u_j
    U[:, j, :] = R2[:, 1, 0:1] * u_i + R2[:, 1, 1:2] * u_j


def compute_batch_staple(U_both, k3_idx, pt_idx, c_k3, c_pt):
    m = k3_idx.shape[0]
    S = np.zeros((m, 3, 3), dtype=np.complex128)
    if c_k3 != 0.0:
        A = U_both[k3_idx[:, :, 0]]
        B = U_both[k3_idx[:, :, 1]]
        S += c_k3 * np.sum(A @ B, axis=1)
    if c_pt != 0.0:
        A = U_both[pt_idx[:, :, 0]]
        B = U_both[pt_idx[:, :, 1]]
        C = U_both[pt_idx[:, :, 2]]
        S += c_pt * np.sum((A @ B) @ C, axis=1)
    return S


def cm_hb_sweep(rng, U, U_both, lat, beta, w_k3):
    n_links = lat["n_links"]
    c_k3 = 3.0 * w_k3
    c_pt = 1.0 - w_k3
    pref = (2.0 / 3.0) * beta
    for lids, k3_idx, pt_idx in lat["color_batches"]:
        S = compute_batch_staple(U_both, k3_idx, pt_idx, c_k3, c_pt)
        u_sub = U[lids].copy()
        for (i, j) in ((0, 1), (0, 2), (1, 2)):
            W = u_sub @ S
            a0, a1, a2, a3, k = extract_su2_block(W, i, j)
            x0, x1, x2, x3 = kp_su2_batch(rng, pref * k)
            inv_k = np.where(k > 1e-12, 1.0 / np.where(k > 1e-12, k, 1.0), 0.0)
            v0 = np.where(k > 1e-12, a0 * inv_k, 1.0)
            v1 = np.where(k > 1e-12, -a1 * inv_k, 0.0)
            v2 = np.where(k > 1e-12, -a2 * inv_k, 0.0)
            v3 = np.where(k > 1e-12, -a3 * inv_k, 0.0)
            r0 = x0 * v0 - x1 * v1 - x2 * v2 - x3 * v3
            r1 = x0 * v1 + x1 * v0 + x2 * v3 - x3 * v2
            r2 = x0 * v2 - x1 * v3 + x2 * v0 + x3 * v1
            r3 = x0 * v3 + x1 * v2 - x2 * v1 + x3 * v0
            left_mul_subgroup(u_sub, su2_from_q(r0, r1, r2, r3), i, j)
        u_sub = reunitarize_su3(u_sub)
        U[lids] = u_sub
        U_both[lids] = u_sub
        U_both[n_links + lids] = np.conj(np.swapaxes(u_sub, 1, 2))


def cm_or_sweep(U, U_both, lat, w_k3):
    n_links = lat["n_links"]
    c_k3 = 3.0 * w_k3
    c_pt = 1.0 - w_k3
    for lids, k3_idx, pt_idx in lat["color_batches"]:
        S = compute_batch_staple(U_both, k3_idx, pt_idx, c_k3, c_pt)
        u_sub = U[lids].copy()
        for (i, j) in ((0, 1), (0, 2), (1, 2)):
            W = u_sub @ S
            a0, a1, a2, a3, k = extract_su2_block(W, i, j)
            good = k > 1e-12
            inv_k = np.where(good, 1.0 / np.where(good, k, 1.0), 0.0)
            v0 = np.where(good, a0 * inv_k, 1.0)
            v1 = np.where(good, -a1 * inv_k, 0.0)
            v2 = np.where(good, -a2 * inv_k, 0.0)
            v3 = np.where(good, -a3 * inv_k, 0.0)
            r0 = v0 * v0 - v1 * v1 - v2 * v2 - v3 * v3
            r1 = 2.0 * v0 * v1
            r2 = 2.0 * v0 * v2
            r3 = 2.0 * v0 * v3
            left_mul_subgroup(u_sub, su2_from_q(r0, r1, r2, r3), i, j)
        u_sub = reunitarize_su3(u_sub)
        U[lids] = u_sub
        U_both[lids] = u_sub
        U_both[n_links + lids] = np.conj(np.swapaxes(u_sub, 1, 2))


def polar_project_su3(W, U_init=None, n_iter=0):
    """Exact closed-form gauge-covariant SU(3) polar projection: V = U_svd V_svd^dag exp(-i arg(det)/3)."""
    u_svd, _, vh_svd = np.linalg.svd(W)
    V = u_svd @ vh_svd
    det = np.linalg.det(V)
    return V * np.exp(-1j * np.angle(det) / 3.0)[:, None, None]


def ape_smear_step_4d(U, lat, alpha=0.5):
    n_links = lat["n_links"]
    U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
    U_both[:n_links] = U
    U_both[n_links:] = np.conj(np.swapaxes(U, 1, 2))
    st = lat["all_k3_staples"]
    S_sum = np.sum(U_both[st[:, :, 0]] @ U_both[st[:, :, 1]], axis=1)
    W = (1.0 - alpha) * U + (alpha / 8.0) * np.conj(np.swapaxes(S_sum, 1, 2))
    return polar_project_su3(W, U_init=U, n_iter=12)


def ape_smear_step_3d(U_full, sp_axis, n_links, alpha=0.5):
    """Purely 3D spatial-only FCC K3-staple APE smearing on time slices x_mu = t (zero time mixing)."""
    U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
    U_both[:n_links] = U_full
    U_both[n_links:] = np.conj(np.swapaxes(U_full, 1, 2))
    lids = sp_axis["sp_lids"]
    st = sp_axis["sp_staples"]
    S_sum = np.sum(U_both[st[:, :, 0]] @ U_both[st[:, :, 1]], axis=1)
    W = (1.0 - alpha) * U_full[lids] + (alpha / 4.0) * np.conj(np.swapaxes(S_sum, 1, 2))
    U_new = U_full.copy()
    U_new[lids] = polar_project_su3(W, U_init=U_full[lids], n_iter=20)
    return U_new


def measure_plaquettes(U_both, lat):
    idx3 = lat["k3_plaq_idx"]
    P3 = (U_both[idx3[:, 0]] @ U_both[idx3[:, 1]]) @ U_both[idx3[:, 2]]
    pk3 = float(np.mean(np.real(np.trace(P3, axis1=1, axis2=2))) / 3.0)
    idx4 = lat["pt_plaq_idx"]
    P4 = ((U_both[idx4[:, 0]] @ U_both[idx4[:, 1]]) @ U_both[idx4[:, 2]]) @ U_both[idx4[:, 3]]
    ppt = float(np.mean(np.real(np.trace(P4, axis1=1, axis2=2))) / 3.0)
    return pk3, ppt


def measure_wilson_all(U, lat):
    n_links = lat["n_links"]
    U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
    U_both[:n_links] = U
    U_both[n_links:] = np.conj(np.swapaxes(U, 1, 2))
    out = {}
    for key, idx in lat["wilson_idx"].items():
        P = U_both[idx[:, 0]].copy()
        for k in range(1, idx.shape[1]):
            P = P @ U_both[idx[:, k]]
        out[key] = float(np.mean(np.real(np.trace(P, axis1=1, axis2=2))) / 3.0)
    return out


def measure_0pp_slices_all_axes(U, lat, sp_levels=(2, 4, 6, 8), alpha_3d=0.5):
    """
    Measure zero-momentum 0++ scalar spatial operators O_a(t) on each time slice t=0..L-1
    for ALL 4 Euclidean time axes mu in {0, 1, 2, 3}.
    Returns array of shape (4, n_ops, L) where n_ops = 2 * len(sp_levels):
      [K3(lv2), sq(lv2), K3(lv4), sq(lv4), K3(lv6), sq(lv6), K3(lv8), sq(lv8)].
    """
    L = lat["L"]
    n_links = lat["n_links"]
    max_lv = max(sp_levels)
    lv_set = set(sp_levels)
    n_ops = 2 * len(sp_levels)
    ops_all = np.empty((4, n_ops, L), dtype=np.float64)

    for mu in range(4):
        sp_axis = lat["spatial_axes"][mu]
        k3_by_t = sp_axis["k3_by_t"]  # (L, M3, 3)
        sq_by_t = sp_axis["sq_by_t"]  # (L, M4, 4)
        U_cur = U.copy()
        op_slot = 0
        for step in range(1, max_lv + 1):
            U_cur = ape_smear_step_3d(U_cur, sp_axis, n_links, alpha=alpha_3d)
            if step in lv_set:
                U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
                U_both[:n_links] = U_cur
                U_both[n_links:] = np.conj(np.swapaxes(U_cur, 1, 2))
                for t in range(L):
                    i3 = k3_by_t[t]
                    P3 = (U_both[i3[:, 0]] @ U_both[i3[:, 1]]) @ U_both[i3[:, 2]]
                    ops_all[mu, op_slot, t] = float(np.mean(np.real(np.trace(P3, axis1=1, axis2=2))) / 3.0)
                    i4 = sq_by_t[t]
                    P4 = ((U_both[i4[:, 0]] @ U_both[i4[:, 1]]) @ U_both[i4[:, 2]]) @ U_both[i4[:, 3]]
                    ops_all[mu, op_slot + 1, t] = float(np.mean(np.real(np.trace(P4, axis1=1, axis2=2))) / 3.0)
                op_slot += 2
    return ops_all


def verify_preflight():
    """Verify 4D APE gauge invariance, 3D spatial-only APE gauge invariance, zero time-slice mixing, & HB sign."""
    lat4 = build_d4_torus(4)
    rng = np.random.default_rng(131313)
    U = haar_su3(rng, lat4["n_links"])
    g = haar_su3(rng, lat4["N"])
    Ug = np.empty_like(U)
    for s_i, x in enumerate(lat4["sites"]):
        for d in range(12):
            ed = POS_ROOTS[d]
            y = ((x[0] + ed[0]) % 4, (x[1] + ed[1]) % 4, (x[2] + ed[2]) % 4, (x[3] + ed[3]) % 4)
            y_i = lat4["site_idx"][y]
            lid = s_i * 12 + d
            Ug[lid] = g[s_i] @ U[lid] @ np.conj(g[y_i].T)

    # 1. 4D APE gauge invariance
    U1, Ug1 = U.copy(), Ug.copy()
    max_4d_err = 0.0
    for _ in range(3):
        U1 = ape_smear_step_4d(U1, lat4, alpha=0.5)
        Ug1 = ape_smear_step_4d(Ug1, lat4, alpha=0.5)
        w1 = measure_wilson_all(U1, lat4)
        w2 = measure_wilson_all(Ug1, lat4)
        max_4d_err = max(max_4d_err, max(abs(w1[k] - w2[k]) for k in w1))
    assert max_4d_err < 1e-12, f"4D APE gauge err {max_4d_err}"

    # 2. 3D spatial-only APE gauge invariance & ZERO time-slice mixing!
    ops_a = measure_0pp_slices_all_axes(U, lat4, sp_levels=(2, 4))
    ops_b = measure_0pp_slices_all_axes(Ug, lat4, sp_levels=(2, 4))
    max_3d_gauge_err = float(np.max(np.abs(ops_a - ops_b)))
    assert max_3d_gauge_err < 1e-12, f"3D APE gauge err {max_3d_gauge_err}"

    # Perturb ONLY slice x_0 = 0 spatial links -> slices x_0 = 1, 2, 3 MUST be bit-for-bit identical!
    U_pert = U.copy()
    for s_i, x in enumerate(lat4["sites"]):
        if x[0] == 0:
            for d in range(12):
                U_pert[s_i * 12 + d] = haar_su3(rng, 1)[0]
    ops_p = measure_0pp_slices_all_axes(U_pert, lat4, sp_levels=(2, 4))
    max_cross_slice = float(np.max(np.abs(ops_a[0, :, 1:] - ops_p[0, :, 1:])))
    assert max_cross_slice == 0.0, f"3D APE time-slice leak {max_cross_slice}"

    # 3. Positive-beta heatbath sign sanity check
    U_hb = haar_su3(rng, lat4["n_links"])
    U_both = np.empty((2 * lat4["n_links"], 3, 3), dtype=np.complex128)
    U_both[:lat4["n_links"]] = U_hb
    U_both[lat4["n_links"]:] = np.conj(np.swapaxes(U_hb, 1, 2))
    for _ in range(15):
        cm_hb_sweep(rng, U_hb, U_both, lat4, 2.0, 2.0 / 3.0)
        cm_or_sweep(U_hb, U_both, lat4, 2.0 / 3.0)
    pk3, ppt = measure_plaquettes(U_both, lat4)
    assert pk3 > 0.55 and ppt > 0.45, f"HB sign failed: pk3={pk3}, ppt={ppt}"
    print(f"PREFLIGHT PASS: 4D_APE_err={max_4d_err:.2e}, 3D_APE_err={max_3d_gauge_err:.2e}, "
          f"cross_slice_leak={max_cross_slice:.1e}, HB_L4_b2.0 P_K3={pk3:.4f} P_pt={ppt:.4f}", flush=True)


def madras_sokal_tau_int(series):
    x = np.asarray(series, dtype=np.float64)
    n = len(x)
    if n < 8:
        return 0.5
    xm = x - np.mean(x)
    var = float(np.dot(xm, xm) / n)
    if var < 1e-16:
        return 0.5
    tau = 0.5
    for lag in range(1, n // 2):
        rho = float(np.dot(xm[:-lag], xm[lag:]) / (n * var))
        if rho <= 0.0:
            break
        tau += rho
        if lag >= 6.0 * tau:
            break
    return float(tau)


def jackknife_blocked(arr, n_blocks=10):
    """Exact leave-one-out blocked jackknife on n_blocks blocks (matches std(blocks,ddof=1)/sqrt(nb))."""
    arr = np.asarray(arr, dtype=np.float64)
    n = len(arr)
    bs = max(1, n // n_blocks)
    nb = n // bs
    if nb < 2:
        return float(np.mean(arr)), float(np.std(arr, ddof=1) / math.sqrt(max(1, n)))
    blocks = np.array([np.mean(arr[i * bs:(i + 1) * bs]) for i in range(nb)])
    mean = float(np.mean(blocks))
    jks = np.array([(np.sum(blocks) - blocks[i]) / (nb - 1) for i in range(nb)])
    jk_mean = float(np.mean(jks))
    se = float(math.sqrt((nb - 1) / nb * np.sum((jks - jk_mean) ** 2)))
    return mean, se


def jackknife_creutz(w_rr, w_r1r1, w_rr1, n_blocks=10):
    w_rr = np.asarray(w_rr, dtype=np.float64)
    w_r1r1 = np.asarray(w_r1r1, dtype=np.float64)
    w_rr1 = np.asarray(w_rr1, dtype=np.float64)
    n = len(w_rr)
    bs = max(1, n // n_blocks)
    nb = n // bs
    b_rr = np.array([np.mean(w_rr[i * bs:(i + 1) * bs]) for i in range(nb)])
    b_11 = np.array([np.mean(w_r1r1[i * bs:(i + 1) * bs]) for i in range(nb)])
    b_r1 = np.array([np.mean(w_rr1[i * bs:(i + 1) * bs]) for i in range(nb)])

    def chi_fn(a, b, c):
        if a <= 0 or b <= 0 or c <= 0:
            return float("nan")
        return -math.log((a * b) / (c * c))

    full = chi_fn(float(np.mean(b_rr)), float(np.mean(b_11)), float(np.mean(b_r1)))
    jks = np.array([chi_fn((np.sum(b_rr) - b_rr[i]) / (nb - 1),
                           (np.sum(b_11) - b_11[i]) / (nb - 1),
                           (np.sum(b_r1) - b_r1[i]) / (nb - 1)) for i in range(nb)], dtype=np.float64)
    if np.any(np.isnan(jks)) or math.isnan(full):
        return None, None
    jk_mean = float(np.mean(jks))
    se = float(math.sqrt((nb - 1) / nb * np.sum((jks - jk_mean) ** 2)))
    return full, se


def jackknife_ratio_creutz(o_rr, o_11, o_r1, a_rr, a_11, a_r1, n_blocks=10):
    arrs = [np.asarray(x, dtype=np.float64) for x in (o_rr, o_11, o_r1, a_rr, a_11, a_r1)]
    n = len(arrs[0])
    bs = max(1, n // n_blocks)
    nb = n // bs
    bs_arrs = [np.array([np.mean(x[i * bs:(i + 1) * bs]) for i in range(nb)]) for x in arrs]

    def r_fn(vals):
        o1, o2, o3, a1, a2, a3 = vals
        if min(o1, o2, o3, a1, a2, a3) <= 0:
            return float("nan")
        co = -math.log((o1 * o2) / (o3 * o3))
        ca = -math.log((a1 * a2) / (a3 * a3))
        if abs(co) < 1e-12:
            return float("nan")
        return ca / co

    full = r_fn([float(np.mean(b)) for b in bs_arrs])
    jks = np.array([r_fn([(np.sum(b) - b[i]) / (nb - 1) for b in bs_arrs]) for i in range(nb)], dtype=np.float64)
    if np.any(np.isnan(jks)) or math.isnan(full):
        return None, None
    jk_mean = float(np.mean(jks))
    se = float(math.sqrt((nb - 1) / nb * np.sum((jks - jk_mean) ** 2)))
    return full, se


def solve_cosh_mass(ratio, t, L):
    """Solve cosh(m*(L/2 - (t+1))) / cosh(m*(L/2 - t)) = ratio for m > 0 by bisection."""
    if not (0.0 < ratio < 1.0):
        return float("nan")
    h = L / 2.0
    if t + 1 > h:
        return float("nan")
    lo, hi = 1e-6, 12.0
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        val = math.cosh(mid * (h - (t + 1))) / math.cosh(mid * (h - t))
        if val > ratio:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def analyze_glueball_gevp(ops_samples, L, n_blocks=10):
    """
    ops_samples: shape (n_samp, 4, n_ops, L) — 4 axes x 8 operators x L time slices.
    Computes connected symmetric correlator matrix C(dt) averaged over all 4 axes & all source slices t0,
    using exact leave-one-out jackknife for:
      - diagonal single-operator correlators & effective masses
      - 4x4 K3-only GEVP (smearing levels 2,4,6,8) and full 8x8 GEVP (K3 + sq)
      - principal correlator lambda_0(dt) and cosh-solved effective mass a*m_{0++}(dt -> dt+1)
    """
    ops = np.asarray(ops_samples, dtype=np.float64)
    n_samp, n_axes, n_ops, _ = ops.shape
    bs = max(1, n_samp // n_blocks)
    nb = n_samp // bs
    n_use = nb * bs
    ops = ops[:n_use]

    def build_corr_from_subset(sub_ops):
        # sub_ops: (M, 4, n_ops, L). Subtract vacuum expectation value per (axis, op) across subset & t!
        vev = np.mean(sub_ops, axis=(0, 3), keepdims=True)
        d = sub_ops - vev  # (M, 4, n_ops, L)
        # Connected correlator C[dt, a, b] averaged over M, 4 axes, and L source slices t0
        max_dt = L // 2
        C = np.zeros((max_dt + 1, n_ops, n_ops), dtype=np.float64)
        for dt in range(max_dt + 1):
            d_shift = np.roll(d, -dt, axis=3)
            # mean over sample, axis, t0
            c_raw = np.einsum("mait,majt->ij", d, d_shift) / (d.shape[0] * n_axes * L)
            C[dt] = 0.5 * (c_raw + c_raw.T)
        return C

    def gevp_principal(C, op_idxs, t0=0):
        # Submatrix on op_idxs
        Cs = C[:, op_idxs, :][:, :, op_idxs]
        # Whiten C(t0) with small Tikhonov / eigenvalue floor for numerical stability
        ev0, U0 = np.linalg.eigh(Cs[t0])
        keep = ev0 > 1e-12 * max(float(np.max(ev0)), 1e-16)
        if np.sum(keep) == 0:
            return np.full(Cs.shape[0], float("nan"))
        W = U0[:, keep] / np.sqrt(ev0[keep])[None, :]
        # Solve GEVP at t_ref = 1 to fix variational eigenvector v_0, then project C(dt) onto v_0!
        # (Fixed-eigenvector variational projection prevents excited-state swap noise at large dt!)
        M1 = W.T @ Cs[1] @ W
        M1 = 0.5 * (M1 + M1.T)
        ev1, V1 = np.linalg.eigh(M1)
        v_opt = W @ V1[:, -1]  # ground-state variational vector (largest eig at dt=1)
        # Normalize so C_proj(0) = 1
        c0 = float(v_opt @ Cs[0] @ v_opt)
        if c0 <= 0:
            return np.full(Cs.shape[0], float("nan"))
        proj = np.array([float(v_opt @ Cs[dt] @ v_opt) / c0 for dt in range(Cs.shape[0])], dtype=np.float64)
        return proj

    C_full = build_corr_from_subset(ops)
    # Build nb leave-one-out jackknife correlators
    C_jks = []
    for b in range(nb):
        mask = np.ones(n_use, dtype=bool)
        mask[b * bs:(b + 1) * bs] = False
        C_jks.append(build_corr_from_subset(ops[mask]))

    out = {}
    for name, idxs in [
        ("gevp_k3_4op", [0, 2, 4, 6]),
        ("gevp_sq_4op", [1, 3, 5, 7]),
        ("gevp_all_8op", [0, 1, 2, 3, 4, 5, 6, 7]),
        ("single_k3_lv6", [4]),
        ("single_k3_lv8", [6]),
    ]:
        p_full = gevp_principal(C_full, idxs)
        p_jks = np.array([gevp_principal(Cj, idxs) for Cj in C_jks])  # (nb, max_dt+1)
        # Correlator C(dt) with jackknife SE
        corr_dt = {}
        for dt in range(len(p_full)):
            if np.any(np.isnan(p_jks[:, dt])) or math.isnan(p_full[dt]):
                corr_dt[str(dt)] = {"mean": None, "se": None}
            else:
                jm = float(np.mean(p_jks[:, dt]))
                se = float(math.sqrt((nb - 1) / nb * np.sum((p_jks[:, dt] - jm) ** 2)))
                corr_dt[str(dt)] = {"mean": float(p_full[dt]), "se": se}
        # Effective masses m_eff(0->1) and m_eff(1->2) via cosh inversion
        meff = {}
        for dt in (0, 1, 2):
            m_f = solve_cosh_mass(p_full[dt + 1] / p_full[dt], dt, L) if (p_full[dt] > 0 and p_full[dt + 1] > 0) else float("nan")
            m_j = np.array([
                solve_cosh_mass(p_jks[b, dt + 1] / p_jks[b, dt], dt, L)
                if (p_jks[b, dt] > 0 and p_jks[b, dt + 1] > 0) else float("nan")
                for b in range(nb)
            ])
            if math.isnan(m_f) or np.any(np.isnan(m_j)):
                meff[f"t{dt}_{dt+1}"] = {"mean": None, "se": None}
            else:
                jm = float(np.mean(m_j))
                se = float(math.sqrt((nb - 1) / nb * np.sum((m_j - jm) ** 2)))
                meff[f"t{dt}_{dt+1}"] = {"mean": float(m_f), "se": se}
        out[name] = {"corr": corr_dt, "m_eff": meff}
    return out


_LAT_CACHE = {}


def _run_chain(job):
    t0 = time.time()
    L = job["L"]
    if L not in _LAT_CACHE:
        _LAT_CACHE[L] = build_d4_torus(L)
    lat = _LAT_CACHE[L]
    n_links = lat["n_links"]
    rng = np.random.default_rng(job["seed"])
    U = haar_su3(rng, n_links) if job["start"] == "hot" else np.broadcast_to(np.eye(3, dtype=np.complex128), (n_links, 3, 3)).copy()
    U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
    U_both[:n_links] = U
    U_both[n_links:] = np.conj(np.swapaxes(U, 1, 2))

    beta = job["beta"]
    w_k3 = job["w_k3"]
    n_therm = job["n_therm"]
    n_meas = job["n_meas"]
    stride = job["meas_stride"]
    n_or = job["n_or"]
    ape_levels = (0, 2, 4)

    def one_sweep():
        cm_hb_sweep(rng, U, U_both, lat, beta, w_k3)
        for _ in range(n_or):
            cm_or_sweep(U, U_both, lat, w_k3)

    therm_trace = []
    for sw in range(1, n_therm + 1):
        one_sweep()
        if sw % 40 == 0 or sw == n_therm:
            pk3, ppt = measure_plaquettes(U_both, lat)
            therm_trace.append({"sweep": sw, "P_K3": pk3, "P_ptet": ppt})

    pk3_ts, ppt_ts = [], []
    w_ts = {lv: {} for lv in ape_levels}
    glue_ops_ts = []

    for sw in range(1, n_meas + 1):
        one_sweep()
        pk3, ppt = measure_plaquettes(U_both, lat)
        pk3_ts.append(pk3)
        ppt_ts.append(ppt)
        if sw % stride == 0:
            # 1. 4D APE-smeared Wilson loops
            m0 = measure_wilson_all(U, lat)
            for k, val in m0.items():
                w_ts[0].setdefault(k, []).append(val)
            U_cur = U.copy()
            for step in range(1, 5):
                U_cur = ape_smear_step_4d(U_cur, lat, alpha=0.5)
                if step in (2, 4):
                    m = measure_wilson_all(U_cur, lat)
                    for k, val in m.items():
                        w_ts[step].setdefault(k, []).append(val)
            # 2. 3D spatial-only FCC APE-smeared 0++ glueball slice operators (all 4 axes!)
            glue_ops_ts.append(measure_0pp_slices_all_axes(U, lat, sp_levels=(2, 4, 6, 8), alpha_3d=0.5))

    UUd = U @ np.conj(np.swapaxes(U, 1, 2))
    max_u_err = float(np.max(np.abs(UUd - np.eye(3))))
    max_det_err = float(np.max(np.abs(np.linalg.det(U) - 1.0)))

    pk3_m, pk3_se = jackknife_blocked(pk3_ts)
    ppt_m, ppt_se = jackknife_blocked(ppt_ts)
    tau_pk3 = madras_sokal_tau_int(pk3_ts)
    tau_ppt = madras_sokal_tau_int(ppt_ts)

    ape_summary = {}
    for lv in ape_levels:
        d = w_ts[lv]
        s = {}
        for k, vals in d.items():
            m, se = jackknife_blocked(vals)
            s[k] = {"mean": m, "se": se, "snr": (m / se if se > 0 else 0.0)}
        for fam in ("orth", "disj", "cp", "60"):
            c2, c2e = jackknife_creutz(d[f"{fam}_2x2"], d[f"{fam}_1x1"], d[f"{fam}_1x2"])
            c3, c3e = jackknife_creutz(d[f"{fam}_3x3"], d[f"{fam}_2x2"], d[f"{fam}_2x3"])
            s[f"chi22_{fam}"] = {"mean": c2, "se": c2e}
            s[f"chi33_{fam}"] = {"mean": c3, "se": c3e}
        r2, r2e = jackknife_ratio_creutz(d["orth_2x2"], d["orth_1x1"], d["orth_1x2"],
                                         d["60_2x2"], d["60_1x1"], d["60_1x2"])
        r3, r3e = jackknife_ratio_creutz(d["orth_3x3"], d["orth_2x2"], d["orth_2x3"],
                                         d["60_3x3"], d["60_2x2"], d["60_2x3"])
        r3d, r3de = jackknife_ratio_creutz(d["disj_3x3"], d["disj_2x2"], d["disj_2x3"],
                                           d["60_3x3"], d["60_2x2"], d["60_2x3"])
        s["R_iso_22"] = {"mean": r2, "se": r2e}
        s["R_iso_33"] = {"mean": r3, "se": r3e}
        s["R_iso_33_disj"] = {"mean": r3d, "se": r3de}
        ape_summary[str(lv)] = s

    glue_summary = analyze_glueball_gevp(glue_ops_ts, L, n_blocks=10)
    wall = time.time() - t0
    res = {
        "tag": job["tag"], "suite": job["suite"], "L": L, "w_k3": w_k3, "beta": beta,
        "start": job["start"], "n_therm": n_therm, "n_meas": n_meas, "meas_stride": stride,
        "n_samples": len(w_ts[0]["orth_1x1"]), "n_or": n_or, "seed": job["seed"],
        "wall_s": wall, "max_unitarity_err": max_u_err, "max_det_err": max_det_err,
        "P_K3": {"mean": pk3_m, "se": pk3_se, "tau_int": tau_pk3},
        "P_ptet": {"mean": ppt_m, "se": ppt_se, "tau_int": tau_ppt},
        "therm_trace": therm_trace,
        "ape": ape_summary,
        "glueball_0pp": glue_summary,
    }
    os.makedirs("artifacts/chains", exist_ok=True)
    with open(f"artifacts/chains/{job['tag']}.json", "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)
    c22 = ape_summary["4"]["chi22_orth"]["mean"]
    r24 = ape_summary["4"]["R_iso_22"]["mean"]
    m01 = glue_summary["gevp_all_8op"]["m_eff"]["t0_1"]["mean"]
    m12 = glue_summary["gevp_all_8op"]["m_eff"]["t1_2"]["mean"]
    print(f"DONE {job['tag']:24s} ({wall:5.1f}s) P_K3={pk3_m:.5f}({pk3_se:.5f}) "
          f"chi22={c22 if c22 else -1:.4f} R22(4)={r24 if r24 else -1:.4f} "
          f"m0++(01)={m01 if m01 else -1:.3f} m0++(12)={m12 if m12 else -1:.3f}", flush=True)
    return res


def main():
    verify_preflight()
    # 10 wrap-free L=8 chains:
    # Scale A (chi22 ~ 0.265): magic b=1.25 vs pureK3 b in {1.21, 1.225, 1.24}
    # Scale B (chi22 ~ 0.117): magic b=1.50 vs pureK3 b in {1.44, 1.465, 1.49}
    # Confining 0++ glueball window: magic b=1.20 and b=1.30
    specs = [
        ("L8_magic_b1.20_gb",   "glueball_window", 2.0 / 3.0, 1.20,  13001),
        ("L8_magic_b1.25_smA",  "scale_match_A",   2.0 / 3.0, 1.25,  13002),
        ("L8_magic_b1.30_gb",   "glueball_window", 2.0 / 3.0, 1.30,  13003),
        ("L8_magic_b1.50_smB",  "scale_match_B",   2.0 / 3.0, 1.50,  13004),
        ("L8_pureK3_b1.21_smA", "scale_match_A",   1.0,       1.21,  13011),
        ("L8_pureK3_b1.225_smA","scale_match_A",   1.0,       1.225, 13012),
        ("L8_pureK3_b1.24_smA", "scale_match_A",   1.0,       1.24,  13013),
        ("L8_pureK3_b1.44_smB", "scale_match_B",   1.0,       1.44,  13021),
        ("L8_pureK3_b1.465_smB","scale_match_B",   1.0,       1.465, 13022),
        ("L8_pureK3_b1.49_smB", "scale_match_B",   1.0,       1.49,  13023),
    ]
    jobs = [{
        "tag": tag, "suite": suite, "L": 8, "w_k3": w, "beta": b, "start": "hot",
        "n_therm": 160, "n_meas": 200, "meas_stride": 4, "n_or": 1, "seed": seed,
    } for tag, suite, w, b, seed in specs]

    t_all = time.time()
    cached = {}
    todo = []
    for j in jobs:
        cp = f"artifacts/chains/{j['tag']}.json"
        if os.path.exists(cp):
            with open(cp, "r", encoding="utf-8") as f:
                cached[j["tag"]] = json.load(f)
            print(f"CACHED {j['tag']}", flush=True)
        else:
            todo.append(j)

    n_workers = min(10, max(1, len(todo)))
    print(f"Launching {len(todo)} L=8 chains ({len(cached)} cached) on {n_workers} workers...", flush=True)
    if todo:
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for r in ex.map(_run_chain, todo):
                cached[r["tag"]] = r
    results = [cached[j["tag"]] for j in jobs]
    wall_tot = time.time() - t_all
    out = {
        "record_id": "ARR-2026-7F4W67VFQW9MS81Q",
        "n_chains": len(results),
        "total_wall_s": wall_tot,
        "total_chain_cpu_s": sum(r["wall_s"] for r in results),
        "max_unitarity_err": max(r["max_unitarity_err"] for r in results),
        "max_det_err": max(r["max_det_err"] for r in results),
        "target_so4_area_ratio_sqrt3_over_2": math.sqrt(3.0) / 2.0,
        "chains": results,
    }
    os.makedirs("artifacts", exist_ok=True)
    with open("artifacts/cycle13_qmc_results.json", "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"ALL {len(results)} CHAINS COMPLETED in {wall_tot:.1f}s (CPU sum {out['total_chain_cpu_s']:.1f}s)!", flush=True)


if __name__ == "__main__":
    main()
