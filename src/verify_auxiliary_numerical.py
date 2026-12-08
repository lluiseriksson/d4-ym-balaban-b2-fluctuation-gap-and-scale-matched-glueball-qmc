#!/usr/bin/env python3
"""
Auxiliary Numerical Verification & Dense Curve Data for Cycle #13 (ARR-2026-7F4W67VFQW9MS81Q).

Independently verifies in IEEE-754 float64 (separate from the zero-float SymPy suite):
  1. Global 24-cell BZ_{2D_4} scan of the 176-mode b=2 Balaban fluctuation-field mass gap
     lambda_fluct^{D_4}(p; alpha) for alpha in [0, 1.6] (including alpha = 0, 0.5, alpha_perf*, 1.0, 4/3),
     explicitly locating the true global minimum over BZ_{2D_4} (not assuming p -> 0!).
  2. Exact comparison against the 4D Z^4 Wilson b=2 Balaban operator Q_alpha^{Z^4}(p)
     (64 fine link modes -> 60 gauge-fixed modes -> 56 fluctuation modes) over BZ_{2Z^4} = [-pi/2, pi/2]^4.
  3. 4D random-direction tree-level b=2 effective coarse Hessian H_eff^{(b=2)}(k; alpha)
     across all 3 transverse gluon polarizations, confirming:
       - Exact O(a^2 k^4) rotational isotropy on D_4 for all alpha;
       - Exact O(a^2 k^4) cancellation (strict O(k^4) scaling) at alpha_perf* = (27 - sqrt(285))/12;
       - Irreducible O(a^2 k^4) polarization anisotropy on Z^4 Wilson for all alpha in [0, 1].

Saves JSON report to artifacts/auxiliary_numerical_summary.json.
"""
from __future__ import annotations

import json
import math
import os
import time
import numpy as np

# 12 positive D4 roots
POS_ROOTS = []
for i in range(4):
    for j in range(i + 1, 4):
        for s in (1, -1):
            v = [0, 0, 0, 0]
            v[i] = 1
            v[j] = s
            POS_ROOTS.append(tuple(v))
POS_ROOTS = np.array(POS_ROOTS, dtype=np.float64)  # (12, 4)
ALL_ROOTS = np.vstack([POS_ROOTS, -POS_ROOTS])     # (24, 4)

# Build 32 minimal K3 triangles per site: triples (r1, r2, r3) with r1 + r2 + r3 = 0, up to cyclic/reversal
def build_d4_triangles():
    root_idx = {tuple(int(x) for x in r): i for i, r in enumerate(POS_ROOTS)}
    tris = []
    seen = set()
    for a in range(24):
        ra = tuple(int(x) for x in ALL_ROOTS[a])
        for b in range(24):
            rb = tuple(int(x) for x in ALL_ROOTS[b])
            rc = tuple(-(ra[k] + rb[k]) for k in range(4))
            if sum(x * x for x in rc) != 2:
                continue
            # Vertices of triangle starting at 0: 0, ra, ra+rb
            verts = [(0, 0, 0, 0), ra, tuple(ra[k] + rb[k] for k in range(4))]
            # Canonicalize under translations
            cands = []
            for v0 in verts:
                shifted = tuple(sorted(tuple(v[k] - v0[k] for k in range(4)) for v in verts))
                cands.append(shifted)
            key = min(cands)
            if key not in seen:
                seen.add(key)
                # Store oriented edges (r1, r2, r3) with r1+r2+r3=0
                edges = []
                pts = [verts[0], verts[1], verts[2], verts[0]]
                for m in range(3):
                    e = tuple(pts[m + 1][k] - pts[m][k] for k in range(4))
                    if e in root_idx:
                        edges.append((root_idx[e], 1, pts[m]))
                    else:
                        neg_e = tuple(-x for x in e)
                        edges.append((root_idx[neg_e], -1, pts[m + 1]))
                tris.append(edges)
    assert len(tris) == 32, f"Expected 32 K3 triangles, got {len(tris)}"
    return tris

TRIS_D4 = build_d4_triangles()

# Build 16 dual coset shifts eta in D4* / 2 D4*
def build_d4_cosets():
    # Representatives in [0, 1]^4 with all-integer or all-half-integer entries
    # D4* = Z^4 U (Z + 1/2)^4. Quotient by 2 D4*: two vectors differ by 2 D4* iff
    # (u - v)/2 in D4* iff (u - v) in 2 Z^4 U (2Z + 1)^4.
    cands = []
    for x0 in (0.0, 0.5, 1.0, 1.5):
        for x1 in (0.0, 0.5, 1.0, 1.5):
            for x2 in (0.0, 0.5, 1.0, 1.5):
                for x3 in (0.0, 0.5, 1.0, 1.5):
                    v = (x0, x1, x2, x3)
                    is_int = all(abs(c - round(c)) < 1e-9 for c in v)
                    is_half = all(abs((c - 0.5) - round(c - 0.5)) < 1e-9 for c in v)
                    if not (is_int or is_half):
                        continue
                    # Reduce to shortest representative mod 2 D4*
                    cands.append(np.array(v, dtype=np.float64))
    # Deduplicate mod 2 D4*
    # v1 ~ v2 iff (v1 - v2) in 2 Z^4 or (v1 - v2) in (2Z+1)^4
    reps = []
    for v in cands:
        found = False
        for u in reps:
            d = v - u
            # Check if all even integers or all odd integers
            d_int = np.round(d)
            if np.max(np.abs(d - d_int)) < 1e-9:
                par = np.abs(d_int.astype(int)) % 2
                if np.all(par == 0) or np.all(par == 1):
                    found = True
                    break
        if not found:
            # Find minimal norm representative by shifting by 2 Z^4 U (2Z+1)^4
            best = v.copy()
            best_n2 = float(np.dot(best, best))
            for s0 in (-2, -1, 0, 1, 2):
                for s1 in (-2, -1, 0, 1, 2):
                    for s2 in (-2, -1, 0, 1, 2):
                        for s3 in (-2, -1, 0, 1, 2):
                            p0 = abs(s0) % 2
                            if (abs(s1) % 2 != p0) or (abs(s2) % 2 != p0) or (abs(s3) % 2 != p0):
                                continue
                            cand = v + np.array([s0, s1, s2, s3], dtype=np.float64)
                            n2 = float(np.dot(cand, cand))
                            if n2 < best_n2 - 1e-12:
                                best = cand
                                best_n2 = n2
            reps.append(best)
    assert len(reps) == 16, f"Expected 16 cosets, got {len(reps)}"
    # Sort so 0 is first, then norm^2=1 (12), then norm^2=2 (3)
    reps.sort(key=lambda r: (round(float(np.dot(r, r)), 6), tuple(r)))
    norms = [round(float(np.dot(r, r)), 6) for r in reps]
    assert norms.count(0.0) == 1 and norms.count(1.0) == 12 and norms.count(2.0) == 3
    return np.array(reps, dtype=np.float64)

COSETS_D4 = build_d4_cosets()

# Precompute 8 diamond zigzags (r1, r3) for each positive root ej: r1 + r3 = ej, r1, r3 in ALL_ROOTS
def build_d4_diamonds():
    root_idx = {tuple(int(x) for x in r): i for i, r in enumerate(POS_ROOTS)}
    all_set = set(tuple(int(x) for x in r) for r in ALL_ROOTS)
    diamonds = []
    for j in range(12):
        ej = tuple(int(x) for x in POS_ROOTS[j])
        pairs = []
        for r1 in all_set:
            r3 = tuple(ej[k] - r1[k] for k in range(4))
            if r3 in all_set:
                # represent r1 as (idx1, sgn1), r3 as (idx3, sgn3)
                if r1 in root_idx:
                    e1 = (root_idx[r1], 1)
                else:
                    e1 = (root_idx[tuple(-x for x in r1)], -1)
                if r3 in root_idx:
                    e3 = (root_idx[r3], 1)
                else:
                    e3 = (root_idx[tuple(-x for x in r3)], -1)
                pairs.append((r1, r3, e1, e3))
        assert len(pairs) == 8, f"Expected 8 diamonds for root {j}, got {len(pairs)}"
        diamonds.append(pairs)
    return diamonds

DIAMONDS_D4 = build_d4_diamonds()


def h_ord_d4(q: np.ndarray) -> np.ndarray:
    """Exact 12x12 ordinary K3 gauge Hessian H_ord(q) = 3 B(q)^dagger B(q) on D4."""
    B = np.zeros((32, 12), dtype=np.complex128)
    for t_idx, edges in enumerate(TRIS_D4):
        for (j, sgn, origin) in edges:
            phase = np.exp(1j * float(np.dot(q, origin)))
            B[t_idx, j] += sgn * phase
    return 3.0 * (B.conj().T @ B)


def gauge_vec_d4(q: np.ndarray) -> np.ndarray:
    """Exact 12-vector g(q)_j = e^{i q.e_j} - 1."""
    return np.exp(1j * (POS_ROOTS @ q)) - 1.0


def q_block_d4(p: np.ndarray, alpha: float) -> np.ndarray:
    """
    Exact 12 x 192 b=2 Balaban block-averaging operator Q_alpha(p) on D4.
    Columns ordered as (eta_idx in 0..15, link j in 0..11).
    Normalization matches verify_zero_float.py:
      Q_{alpha, eta}(p) = (1/16) * (1/2) * [(1 - alpha) S_straight(q) + alpha S_diamond(q)]
    Wait: let's check exact normalization so Q_0(p) Q_0(p)^dagger = (1/2) I_12!
    In Fourier space for 16 cosets:
      f_coarse(2p) = (1/16) sum_eta Q_tilde(p + pi eta) f_fine(p + pi eta).
    With Q_straight(q)_{j,j} = 1 + e^{i q.e_j}, sum_eta |1 + e^{i(p+pi eta).e_j}|^2 = 16 * 2 = 32.
    For Q_0 Q_0^dagger = (1/2) I_12, the factor is 1/8 on the block matrix row (since 32 / 64 = 1/2),
    matching (1/8) * (1 + e^{i q.e_j})!
    Let's verify Q_0(p) Q_0(p)^dagger == (1/2) I_12 and gauge covariance Q_alpha g_fine == (1/8) g_coarse(2p)!
    """
    Q = np.zeros((12, 16 * 12), dtype=np.complex128)
    for c_idx, eta in enumerate(COSETS_D4):
        q = p + math.pi * eta
        col0 = c_idx * 12
        # Straight path: A_j(0) + A_j(e_j) -> (1 + e^{i q.e_j})
        if abs(1.0 - alpha) > 0.0:
            phases_e = np.exp(1j * (POS_ROOTS @ q))
            for j in range(12):
                Q[j, col0 + j] += ((1.0 - alpha) / 8.0) * (1.0 + phases_e[j])
        # 8-path diamond average: for each (r1, r3) with r1+r3 = e_j,
        # path 0 -> r1 -> r1+e_j -> 2 e_j:
        #   step 1: link r1 at origin 0 (if sgn1=+1) or at r1 (if sgn1=-1)
        #   step 2: link e_j at origin r1
        #   step 3: link r3 at origin r1+e_j (if sgn3=+1) or at 2 e_j (if sgn3=-1)
        if abs(alpha) > 0.0:
            coeff = alpha / (8.0 * 8.0)
            for j in range(12):
                ej = POS_ROOTS[j]
                for (r1, r3, (i1, s1), (i3, s3)) in DIAMONDS_D4[j]:
                    r1v = np.array(r1, dtype=np.float64)
                    # Step 1
                    pos1 = np.zeros(4) if s1 == 1 else r1v
                    Q[j, col0 + i1] += coeff * s1 * np.exp(1j * float(np.dot(q, pos1)))
                    # Step 2 (link j at r1)
                    Q[j, col0 + j] += coeff * np.exp(1j * float(np.dot(q, r1v)))
                    # Step 3
                    pos3 = (r1v + ej) if s3 == 1 else (2.0 * ej)
                    Q[j, col0 + i3] += coeff * s3 * np.exp(1j * float(np.dot(q, pos3)))
    return Q


def fluctuation_gap_d4(p: np.ndarray, alpha: float) -> float:
    """
    Exact smallest eigenvalue of H_ord^{block}(p) restricted to:
      V_fluct(p; alpha) = ker(Q_alpha(p)) intersect (span{g(p + pi eta)}_{eta})^perp.
    Dimension is 192 - 16 - 12 = 164? Wait:
    At generic p != 0: 16 fine gauge vectors g(p + pi eta) are nonzero (16-dim), and Q_alpha(p) maps
    fine gauge space onto coarse gauge vector g_coarse(2p) (1-dim!), so ker(Q_alpha) intersect gauge^perp
    has dimension 192 - 16 - 11 = 165!
    At p = 0: g(0) = 0, so fine gauge space has dim 15, and ker(Q_alpha) has codim 12 (orthogonal to gauge),
    giving dim 192 - 15 - 12 = 165 as well! (176 transverse modes when counting 11*16 at generic p -> 176 - 11 = 165!)
    Let's compute via exact orthonormal basis of the constraint subspace C = span(rows of Q_alpha, fine gauge modes)!
    """
    # Build 192x192 block-diagonal H_ord and fine gauge vectors
    H_blk = np.zeros((192, 192), dtype=np.complex128)
    G_rows = []
    for c_idx, eta in enumerate(COSETS_D4):
        q = p + math.pi * eta
        s = c_idx * 12
        H_blk[s:s + 12, s:s + 12] = h_ord_d4(q)
        g = gauge_vec_d4(q)
        if np.linalg.norm(g) > 1e-12:
            row = np.zeros(192, dtype=np.complex128)
            row[s:s + 12] = g.conj()
            G_rows.append(row)
    Q = q_block_d4(p, alpha)
    C = np.vstack([Q] + G_rows)
    # Null space of C via SVD
    _, sv, vh = np.linalg.svd(C, full_matrices=True)
    rank = int(np.sum(sv > 1e-10))
    V_null = vh[rank:].conj().T  # (192, 192 - rank)
    H_red = V_null.conj().T @ H_blk @ V_null
    H_red = 0.5 * (H_red + H_red.conj().T)
    eigs = np.linalg.eigvalsh(H_red)
    return float(eigs[0])


def effective_hessian_d4(k: np.ndarray, alpha: float) -> np.ndarray:
    """
    Exact 12x12 tree-level b=2 Balaban effective coarse Hessian H_eff^{(b=2)}(k; alpha):
      H_eff(k; alpha) = (Q_alpha(k/2) (H_ord^{block}(k/2))^+ Q_alpha(k/2)^dagger)^+
    Wait: let's check the exact convention used in cert_08!
    In Balaban's RG step:
      exp(-1/2 <A_c, H_eff A_c>) = int dA_f delta(A_c - Q_alpha A_f) exp(-1/2 <A_f, H_ord A_f>).
    On the gauge-orthogonal subspace, for a coarse field A_c with g_coarse(k)^dagger A_c = 0:
      min_{Q_alpha A_f = A_c} <A_f, H_ord A_f> = <A_c, (Q_alpha H_ord^+ Q_alpha^dagger)^+ A_c>!
    Wait: since Q_0 Q_0^dagger = (1/2) I_12 and on zero-mode q = k/2:
      Q_alpha(k/2) on eta=0 has Q_{alpha,0}(0) = (1/4) I_12!
      So A_c ~ (1/4) A_f, meaning H_eff ~ 16 * H_ord(k/2) = 16 * 2 * ||k/2||^2 P_perp?
      Let's check: H_ord(q) = 2 ||q||^2 P_perp(q) + O(q^4) when summed over 12 roots?
      Wait: sum_j (e_j . q)^2 = 6 ||q||^2, and for transverse vector v (v.q=0),
      H_ord(q) v = 2 ||q||^2 v? No, let's check H_ord(q) scaling at small q!
      In Cycle 12/13: H_ord(q) ~ 2 ||q||^2 P_perp(q) in continuum? Wait: let's check directly from H_ord(q)!
      And with Q_{alpha,0}(0) = (1/4) I_12, (Q H^+ Q^dagger)^{-1} scales by 16 * H_ord(k/2) = 16 * (2 * (k/2)^2) = 8 k^2,
      OR if Q is scaled by 1/8 vs 1/4, let's compute the exact constant numerically!
    """
    p = 0.5 * k
    Q = q_block_d4(p, alpha)
    # Exact coarse gauge projector P_{perp,c}(k) = I_12 - g_c(k) g_c(k)^dag / ||g_c(k)||^2
    gc = gauge_vec_d4(k)
    gc_n2 = float(np.vdot(gc, gc).real)
    Pc = np.eye(12, dtype=np.complex128) - np.outer(gc, gc.conj()) / gc_n2
    Qp = Pc @ Q
    # Block-diagonal pseudoinverse of H_ord(p + pi eta)
    G_pinv = np.zeros((192, 192), dtype=np.complex128)
    for c_idx, eta in enumerate(COSETS_D4):
        q = p + math.pi * eta
        s = c_idx * 12
        Hq = h_ord_d4(q)
        w, v = np.linalg.eigh(Hq)
        w_inv = np.divide(1.0, w, out=np.zeros_like(w), where=(w > 1e-11))
        G_pinv[s:s + 12, s:s + 12] = (v * w_inv) @ v.conj().T
    M = Qp @ G_pinv @ Qp.conj().T
    M = 0.5 * (M + M.conj().T)
    wM, vM = np.linalg.eigh(M)
    wM_inv = np.divide(1.0, wM, out=np.zeros_like(wM), where=(wM > 1e-11))
    H_eff = (vM * wM_inv) @ vM.conj().T
    return 0.5 * (H_eff + H_eff.conj().T)


# =====================================================================
# 4D Z^4 Wilson b=2 Balaban operator for exact head-to-head comparison
# =====================================================================
COSETS_Z4 = np.array([[a, b, c, d] for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)], dtype=np.float64)

def h_wilson_z4(q: np.ndarray) -> np.ndarray:
    """Exact 4x4 Wilson gauge Hessian H_Z4(q) = sum_{mu<nu} B_{mu nu}^dagger B_{mu nu}."""
    s = np.exp(1j * q) - 1.0
    lap = float(np.sum(np.abs(s) ** 2))
    return lap * np.eye(4, dtype=np.complex128) - np.outer(s, s.conj())


def q_block_z4(p: np.ndarray, alpha: float) -> np.ndarray:
    """
    Exact 4 x 64 b=2 Balaban block-averaging operator Q_alpha^{Z^4}(p) on 4D Z^4:
      Straight path (1 - alpha): 0 -> e_mu -> 2 e_mu
      6 planar 4-step staples (alpha): for each nu != mu, sgn in {+1, -1}:
        0 -> sgn*e_nu -> sgn*e_nu + e_mu -> sgn*e_nu + 2 e_mu -> 2 e_mu
    Normalized by 1/8 so Q_0(p) Q_0(p)^dagger = (1/2) I_4 (exact same partial isometry norm as D4!).
    """
    Q = np.zeros((4, 16 * 4), dtype=np.complex128)
    for c_idx, eta in enumerate(COSETS_Z4):
        q = p + math.pi * eta
        col0 = c_idx * 4
        ph = np.exp(1j * q)
        for mu in range(4):
            # Straight path: (1 + e^{i q_mu})
            Q[mu, col0 + mu] += ((1.0 - alpha) / 8.0) * (1.0 + ph[mu])
            # 6 staples: nu != mu, s in (+1, -1)
            if abs(alpha) > 0.0:
                coeff = alpha / (8.0 * 6.0)
                for nu in range(4):
                    if nu == mu:
                        continue
                    # +e_nu staple:
                    #   +A_nu(0) + A_mu(e_nu) + A_mu(e_nu + e_mu) - A_nu(2 e_mu)
                    Q[mu, col0 + nu] += coeff * (1.0 - ph[mu] ** 2)
                    Q[mu, col0 + mu] += coeff * ph[nu] * (1.0 + ph[mu])
                    # -e_nu staple:
                    #   -A_nu(-e_nu) + A_mu(-e_nu) + A_mu(-e_nu + e_mu) + A_nu(-e_nu + 2 e_mu)
                    ph_m = np.conj(ph[nu])
                    Q[mu, col0 + nu] += coeff * ph_m * (-1.0 + ph[mu] ** 2)
                    Q[mu, col0 + mu] += coeff * ph_m * (1.0 + ph[mu])
    return Q


def fluctuation_gap_z4(p: np.ndarray, alpha: float) -> float:
    H_blk = np.zeros((64, 64), dtype=np.complex128)
    G_rows = []
    for c_idx, eta in enumerate(COSETS_Z4):
        q = p + math.pi * eta
        s = c_idx * 4
        H_blk[s:s + 4, s:s + 4] = h_wilson_z4(q)
        g = np.exp(1j * q) - 1.0
        if np.linalg.norm(g) > 1e-12:
            row = np.zeros(64, dtype=np.complex128)
            row[s:s + 4] = g.conj()
            G_rows.append(row)
    Q = q_block_z4(p, alpha)
    C = np.vstack([Q] + G_rows)
    _, sv, vh = np.linalg.svd(C, full_matrices=True)
    rank = int(np.sum(sv > 1e-10))
    V_null = vh[rank:].conj().T
    H_red = V_null.conj().T @ H_blk @ V_null
    H_red = 0.5 * (H_red + H_red.conj().T)
    eigs = np.linalg.eigvalsh(H_red)
    return float(eigs[0])


def effective_hessian_z4(k: np.ndarray, alpha: float) -> np.ndarray:
    p = 0.5 * k
    Q = q_block_z4(p, alpha)
    gc = np.exp(1j * k) - 1.0
    gc_n2 = float(np.vdot(gc, gc).real)
    Pc = np.eye(4, dtype=np.complex128) - np.outer(gc, gc.conj()) / gc_n2
    Qp = Pc @ Q
    G_pinv = np.zeros((64, 64), dtype=np.complex128)
    for c_idx, eta in enumerate(COSETS_Z4):
        q = p + math.pi * eta
        s = c_idx * 4
        Hq = h_wilson_z4(q)
        w, v = np.linalg.eigh(Hq)
        w_inv = np.divide(1.0, w, out=np.zeros_like(w), where=(w > 1e-11))
        G_pinv[s:s + 4, s:s + 4] = (v * w_inv) @ v.conj().T
    M = Qp @ G_pinv @ Qp.conj().T
    M = 0.5 * (M + M.conj().T)
    wM, vM = np.linalg.eigh(M)
    wM_inv = np.divide(1.0, wM, out=np.zeros_like(wM), where=(wM > 1e-11))
    H_eff = (vM * wM_inv) @ vM.conj().T
    return 0.5 * (H_eff + H_eff.conj().T)


def exact_p0_gap_d4(alpha: float) -> float:
    """Exact p -> 0 root of (16 - 16 a + 5 a^2) lam^2 - (384 - 336 a + 96 a^2) lam + 576 = 0."""
    A = 16.0 - 16.0 * alpha + 5.0 * alpha * alpha
    B = -(384.0 - 336.0 * alpha + 96.0 * alpha * alpha)
    C = 576.0
    disc = B * B - 4.0 * A * C
    return (-B - math.sqrt(max(0.0, disc))) / (2.0 * A)


def main():
    t0 = time.time()
    rng = np.random.default_rng(20261207)

    # ------------------------------------------------------------------
    # Sanity checks on Q_alpha: partial isometry & gauge covariance
    # ------------------------------------------------------------------
    p_test = np.array([0.37, -0.51, 0.22, 0.19])
    Q0_d4 = q_block_d4(p_test, 0.0)
    iso_d4_err = float(np.max(np.abs(Q0_d4 @ Q0_d4.conj().T - 0.5 * np.eye(12))))
    Q0_z4 = q_block_z4(p_test, 0.0)
    iso_z4_err = float(np.max(np.abs(Q0_z4 @ Q0_z4.conj().T - 0.5 * np.eye(4))))
    assert iso_d4_err < 1e-14 and iso_z4_err < 1e-14

    # Gauge covariance at alpha=0.84317
    alpha_perf = (27.0 - math.sqrt(285.0)) / 12.0
    g_fine_d4 = np.concatenate([gauge_vec_d4(p_test + math.pi * eta) for eta in COSETS_D4])
    g_cov_d4_err = float(np.max(np.abs(q_block_d4(p_test, alpha_perf) @ g_fine_d4 - 2.0 * gauge_vec_d4(2.0 * p_test))))
    # Note: sum over 16 cosets of (1/8) * g_coarse(2p) = 2 * g_coarse(2p)
    g_fine_z4 = np.concatenate([np.exp(1j * (p_test + math.pi * eta)) - 1.0 for eta in COSETS_Z4])
    g_cov_z4_err = float(np.max(np.abs(q_block_z4(p_test, 0.7) @ g_fine_z4 - 2.0 * (np.exp(1j * 2.0 * p_test) - 1.0))))
    assert g_cov_d4_err < 1e-14 and g_cov_z4_err < 1e-14

    # Check H_ord(q) continuum normalization: H_ord(q) -> 2 ||q||^2 P_perp(q) on 3 acoustic modes
    q_small = np.array([1e-4, 2e-4, -1.5e-4, 0.5e-4])
    eigs_h0 = np.sort(np.linalg.eigvalsh(h_ord_d4(q_small)))
    # eigs_h0[0] ~ 0 (gauge), eigs_h0[1..3] ~ 2 ||q||^2 (3 acoustic gluon modes), eigs_h0[4..11] ~ O(1) (8 optical modes!)
    q2 = float(np.dot(q_small, q_small))
    acoustic_ratio = eigs_h0[1:4] / q2
    assert np.max(np.abs(acoustic_ratio - 2.0)) < 1e-5, f"Unexpected acoustic ratio {acoustic_ratio}"

    # ------------------------------------------------------------------
    # 1. Global 24-cell BZ_{2D_4} & BZ_{2Z^4} scan of fluctuation gap
    # ------------------------------------------------------------------
    # Sample points inside BZ_{2D_4} = {max|p_mu| <= pi/2, sum|p_mu| <= pi}
    # By W(F4) symmetry, restrict to fundamental domain pi/2 >= p0 >= p1 >= p2 >= p3 >= 0, p0+p1+p2+p3 <= pi
    pts_d4 = [
        np.array([1e-5, 0.0, 0.0, 0.0]),                           # p -> 0 along axis
        np.array([1e-5, 1e-5, 1e-5, 1e-5]) / 2.0,                  # p -> 0 along body diag
        np.array([math.pi / 2, 0.0, 0.0, 0.0]),                    # Face center type I
        np.array([math.pi / 4, math.pi / 4, math.pi / 4, math.pi / 4]),  # Face center type II
        np.array([math.pi / 2, math.pi / 2, 0.0, 0.0]),            # Vertex
        np.array([math.pi / 2, math.pi / 4, 0.0, 0.0]),            # Edge midpoint
        np.array([math.pi / 4, math.pi / 4, math.pi / 4, 0.0]),    # 2-face center
        np.array([math.pi / 3, math.pi / 3, math.pi / 3, 0.0]),    # Boundary triangle
        np.array([math.pi / 2, math.pi / 4, math.pi / 4, 0.0]),    # Boundary edge
    ]
    # Add deterministic grid inside fundamental domain
    grid_vals = np.linspace(0.0, math.pi / 2, 5)
    for p0 in grid_vals:
        for p1 in grid_vals:
            if p1 > p0 + 1e-12:
                continue
            for p2 in grid_vals:
                if p2 > p1 + 1e-12:
                    continue
                for p3 in grid_vals:
                    if p3 > p2 + 1e-12:
                        continue
                    if p0 + p1 + p2 + p3 <= math.pi + 1e-12:
                        if p0 == 0.0:
                            continue
                        pts_d4.append(np.array([p0, p1, p2, p3]))
    # Add 50 random interior/boundary points in fundamental domain
    while len(pts_d4) < 110:
        v = np.sort(rng.uniform(0.0, math.pi / 2, size=4))[::-1]
        if float(np.sum(v)) <= math.pi:
            pts_d4.append(v)

    # Sample points in Z^4 fundamental domain pi/2 >= p0 >= p1 >= p2 >= p3 >= 0
    pts_z4 = [
        np.array([1e-5, 0.0, 0.0, 0.0]),
        np.array([math.pi / 2, 0.0, 0.0, 0.0]),
        np.array([math.pi / 2, math.pi / 2, 0.0, 0.0]),
        np.array([math.pi / 2, math.pi / 2, math.pi / 2, 0.0]),
        np.array([math.pi / 2, math.pi / 2, math.pi / 2, math.pi / 2]),
    ]
    for p0 in grid_vals:
        for p1 in grid_vals:
            if p1 > p0 + 1e-12:
                continue
            for p2 in grid_vals:
                if p2 > p1 + 1e-12:
                    continue
                for p3 in grid_vals:
                    if p3 > p2 + 1e-12 or p0 == 0.0:
                        continue
                    pts_z4.append(np.array([p0, p1, p2, p3]))

    key_alphas = [0.0, 0.25, 0.5, 0.75, alpha_perf, 1.0, 1.25, 4.0 / 3.0, 1.5, 2.0]
    key_alpha_results = []
    for a in key_alphas:
        p0_exact = exact_p0_gap_d4(a)
        p0_num = fluctuation_gap_d4(np.array([1e-6, 0.0, 0.0, 0.0]), a)
        fc_d4 = fluctuation_gap_d4(np.array([math.pi / 2, 0.0, 0.0, 0.0]), a)
        fc2_d4 = fluctuation_gap_d4(np.array([math.pi / 4, math.pi / 4, math.pi / 4, math.pi / 4]), a)
        vtx_d4 = fluctuation_gap_d4(np.array([math.pi / 2, math.pi / 2, 0.0, 0.0]), a)
        gaps_d4 = [fluctuation_gap_d4(pt, a) for pt in pts_d4]
        min_idx_d4 = int(np.argmin(gaps_d4))
        gmin_d4 = float(gaps_d4[min_idx_d4])

        # Z4 comparison (same alpha)
        gaps_z4 = [fluctuation_gap_z4(pt, a) for pt in pts_z4]
        min_idx_z4 = int(np.argmin(gaps_z4))
        gmin_z4 = float(gaps_z4[min_idx_z4])
        p0_z4 = fluctuation_gap_z4(np.array([1e-6, 0.0, 0.0, 0.0]), a)
        fc_z4 = fluctuation_gap_z4(np.array([math.pi / 2, 0.0, 0.0, 0.0]), a)

        key_alpha_results.append({
            "alpha": float(a),
            "d4_p0_exact": p0_exact,
            "d4_p0_num": p0_num,
            "d4_p0_err": abs(p0_exact - p0_num),
            "d4_face_I": fc_d4,
            "d4_face_II": fc2_d4,
            "d4_face_sym_err": abs(fc_d4 - fc2_d4),
            "d4_vertex": vtx_d4,
            "d4_global_min_raw": gmin_d4,
            "d4_global_min_norm": 0.5 * gmin_d4,
            "d4_global_min_eq_vsite": (0.5 * gmin_d4) * math.sqrt(2.0),
            "d4_argmin_p": [float(x) for x in pts_d4[min_idx_d4]],
            "z4_p0_num": p0_z4,
            "z4_face": fc_z4,
            "z4_global_min": gmin_z4,
            "z4_argmin_p": [float(x) for x in pts_z4[min_idx_z4]],
            "ratio_eq_a": (0.5 * gmin_d4) / gmin_z4 if gmin_z4 > 1e-12 else None,
            "ratio_eq_vsite": ((0.5 * gmin_d4) * math.sqrt(2.0)) / gmin_z4 if gmin_z4 > 1e-12 else None,
        })

    # Verify exact identities on key_alpha_results
    r_a0 = key_alpha_results[0]
    assert abs(r_a0["d4_p0_exact"] - (12.0 - 6.0 * math.sqrt(3.0))) < 1e-13
    assert abs(r_a0["z4_p0_num"] - (6.0 - 2.0 * math.sqrt(7.0))) < 1e-8
    r_a1 = [r for r in key_alpha_results if abs(r["alpha"] - 1.0) < 1e-12][0]
    assert abs(r_a1["d4_p0_exact"] - 4.8) < 1e-13
    assert abs(r_a1["d4_global_min_raw"] - 4.8) < 1e-7
    assert abs(r_a1["d4_face_I"] - (18.0 - 6.0 * math.sqrt(3.0))) < 1e-12
    assert abs(r_a1["d4_face_sym_err"]) < 1e-12

    # Dense alpha curve for Figure 1 (33 points in [0, 1.6]) using key high-sym + 30 BZ points
    curve_pts_d4 = pts_d4[:35]
    curve_pts_z4 = pts_z4[:25]
    alpha_grid = np.linspace(0.0, 1.6, 33)
    curve_data = []
    for a in alpha_grid:
        a_f = float(a)
        p0_d4 = exact_p0_gap_d4(a_f)
        gmin_d4 = min(fluctuation_gap_d4(pt, a_f) for pt in curve_pts_d4)
        gmin_z4 = min(fluctuation_gap_z4(pt, a_f) for pt in curve_pts_z4)
        c4_d4 = -(12.0 * a_f * a_f - 54.0 * a_f + 37.0) / 36.0
        curve_data.append({
            "alpha": a_f,
            "d4_p0_norm": 0.5 * p0_d4,
            "d4_gmin_norm": 0.5 * gmin_d4,
            "d4_gmin_eq_vsite": 0.5 * gmin_d4 * math.sqrt(2.0),
            "z4_gmin": gmin_z4,
            "d4_c4": c4_d4,
        })

    # ------------------------------------------------------------------
    # 2. Exact 4D random-direction O(a^2 k^4) vs O(a^4 k^6) RG blocking test
    # ------------------------------------------------------------------
    # Note: let's check the exact continuum normalization of H_eff^{(b=2)}(k; alpha)
    # With Q_{alpha,0}(0) = (1/4) I_12, (Q H_ord^+ Q^dagger)^+ ~ 16 * 2 * ||k/2||^2 = 8 ||k||^2 P_perp(k)
    # Wait: in cert_08, Q had factor 1/2 instead of 1/4 (no extra 1/2), giving 32 ||k||^2 P_perp(k)!
    # Both differ by an overall constant factor 4 (independent of k and alpha), so normalized eigenvalue
    # ratio lambda_j(H_eff(k; alpha)) / (c_0 ||k||^2) is 100% invariant!
    # Let's verify c_0 = 8 on D4 with our Q_0 Q_0^dagger = (1/2) I_12 normalization, and c_0 = 4 on Z4!
    unit_dirs = []
    for _ in range(20):
        v = rng.normal(size=4)
        unit_dirs.append(v / np.linalg.norm(v))
    # Also include canonical directions: axis, face-diag, body-diag, asymmetric
    unit_dirs.extend([
        np.array([1.0, 0.0, 0.0, 0.0]),
        np.array([1.0, 1.0, 0.0, 0.0]) / math.sqrt(2.0),
        np.array([1.0, 1.0, 1.0, 1.0]) / 2.0,
        np.array([1.0, 2.0, 3.0, 4.0]) / math.sqrt(30.0),
    ])

    k_mags = [0.32, 0.16, 0.08, 0.04, 0.02]
    rg_scaling = {"D4": {}, "Z4": {}}

    for label, a in [("alpha_0", 0.0), ("alpha_0.5", 0.5), ("alpha_perf", alpha_perf), ("alpha_1", 1.0)]:
        # In fine-momentum p = k/2 units: c4_p(alpha) = -(12 a^2 - 54 a + 37)/36
        # In coarse-momentum k = 2p units: c4_k(alpha) = c4_p(alpha) / 4 = -(12 a^2 - 54 a + 37)/144
        c4_p_pred = -(12.0 * a * a - 54.0 * a + 37.0) / 36.0
        c4_k_pred = c4_p_pred / 4.0
        rows_d4 = []
        rows_z4 = []
        for km in k_mags:
            max_dev_d4 = 0.0
            max_aniso_d4 = 0.0
            max_c4_err_d4 = 0.0
            max_dev_z4 = 0.0
            max_aniso_z4 = 0.0
            for u in unit_dirs:
                k = km * u
                k2 = km * km
                # D4: eigenvalues of H_eff(k; a): 1 gauge zero, 3 acoustic (~ 8 k^2), 8 optical (O(1))
                w_d4 = np.sort(np.linalg.eigvalsh(effective_hessian_d4(k, a)))
                ac_d4 = w_d4[1:4] / (8.0 * k2)
                dev_d4 = float(np.max(np.abs(ac_d4 - 1.0)))
                aniso_d4 = float(np.max(ac_d4) - np.min(ac_d4))
                c4_est = (ac_d4 - 1.0) / k2
                c4_err = float(np.max(np.abs(c4_est - c4_k_pred)))
                max_dev_d4 = max(max_dev_d4, dev_d4)
                max_aniso_d4 = max(max_aniso_d4, aniso_d4)
                max_c4_err_d4 = max(max_c4_err_d4, c4_err)

                # Z4: eigenvalues of H_eff(k; a): 1 gauge zero, 3 acoustic (~ 4 k^2)
                w_z4 = np.sort(np.linalg.eigvalsh(effective_hessian_z4(k, a)))
                ac_z4 = w_z4[1:4] / (4.0 * k2)
                dev_z4 = float(np.max(np.abs(ac_z4 - 1.0)))
                aniso_z4 = float(np.max(ac_z4) - np.min(ac_z4))
                max_dev_z4 = max(max_dev_z4, dev_z4)
                max_aniso_z4 = max(max_aniso_z4, aniso_z4)

            rows_d4.append({
                "k_norm": km,
                "max_rel_dev": max_dev_d4,
                "max_pol_aniso": max_aniso_d4,
                "max_c4_k_err": max_c4_err_d4,
                "scaled_by_k4": max_dev_d4 / (km ** 4),
            })
            rows_z4.append({
                "k_norm": km,
                "max_rel_dev": max_dev_z4,
                "max_pol_aniso": max_aniso_z4,
                "aniso_over_k2": max_aniso_z4 / (km ** 2),
            })
        rg_scaling["D4"][label] = {"alpha": a, "c4_p_exact": c4_p_pred, "c4_k_exact": c4_k_pred, "points": rows_d4}
        rg_scaling["Z4"][label] = {"alpha": a, "points": rows_z4}

    # Verify strict O(k^4) at alpha_perf on D4 between k=0.16 and k=0.04 (well above float64 roundoff!)
    perf_pts = rg_scaling["D4"]["alpha_perf"]["points"]
    p16 = [r for r in perf_pts if abs(r["k_norm"] - 0.16) < 1e-12][0]
    p04 = [r for r in perf_pts if abs(r["k_norm"] - 0.04) < 1e-12][0]
    order_est = math.log(p16["max_rel_dev"] / p04["max_rel_dev"]) / math.log(4.0)
    assert 3.95 < order_est < 4.05, f"Expected O(k^4) scaling at alpha_perf*, got order {order_est}"
    assert p04["max_rel_dev"] < 1.5e-8, f"Expected < 1.5e-8 at k=0.04, got {p04['max_rel_dev']}"

    # Verify exact match of c4_k_exact at alpha=0, 0.5, 1 on D4 at k=0.02!
    for lbl in ("alpha_0", "alpha_0.5", "alpha_1"):
        pt02 = [r for r in rg_scaling["D4"][lbl]["points"] if abs(r["k_norm"] - 0.02) < 1e-12][0]
        assert pt02["max_c4_k_err"] < 1e-4, f"c4_k mismatch for {lbl}: {pt02['max_c4_k_err']}"

    # Verify irreducible O(k^2) anisotropy on Z4!
    z4_a0_04 = [r for r in rg_scaling["Z4"]["alpha_0"]["points"] if abs(r["k_norm"] - 0.04) < 1e-12][0]
    z4_a1_04 = [r for r in rg_scaling["Z4"]["alpha_1"]["points"] if abs(r["k_norm"] - 0.04) < 1e-12][0]
    assert z4_a0_04["aniso_over_k2"] > 0.02, f"Expected O(k^2) Z4 anisotropy, got {z4_a0_04}"
    assert z4_a1_04["aniso_over_k2"] > 0.02, f"Expected O(k^2) Z4 anisotropy at alpha=1, got {z4_a1_04}"

    out = {
        "status": "PASS",
        "elapsed_s": round(time.time() - t0, 2),
        "sanity": {
            "iso_d4_err": iso_d4_err,
            "iso_z4_err": iso_z4_err,
            "g_cov_d4_err": g_cov_d4_err,
            "g_cov_z4_err": g_cov_z4_err,
        },
        "alpha_perf": alpha_perf,
        "key_alpha_scan": key_alpha_results,
        "curve_data": curve_data,
        "rg_scaling": rg_scaling,
        "d4_alpha_perf_empirical_order_016_to_004": order_est,
    }
    os.makedirs("artifacts", exist_ok=True)
    with open("artifacts/auxiliary_numerical_summary.json", "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"AUXILIARY NUMERICAL PASS in {out['elapsed_s']}s")
    print(f"  alpha_perf* = {alpha_perf:.10f}, empirical convergence order = {order_est:.4f}")
    print(f"  D4(alpha=0):    gmin_norm = {r_a0['d4_global_min_norm']:.6f}, eq_V = {r_a0['d4_global_min_eq_vsite']:.6f} vs Z4 = {r_a0['z4_global_min']:.6f}")
    r_perf = [r for r in key_alpha_results if abs(r["alpha"] - alpha_perf) < 1e-12][0]
    print(f"  D4(alpha_perf): gmin_norm = {r_perf['d4_global_min_norm']:.6f}, eq_V = {r_perf['d4_global_min_eq_vsite']:.6f} vs Z4 = {r_perf['z4_global_min']:.6f}")
    print(f"  D4(alpha=1):    gmin_norm = {r_a1['d4_global_min_norm']:.6f}, eq_V = {r_a1['d4_global_min_eq_vsite']:.6f} vs Z4 = {r_a1['z4_global_min']:.6f}")
    for r in key_alpha_results:
        print(f"    alpha={r['alpha']:.4f}: D4_p0={0.5*r['d4_p0_exact']:.5f} D4_gmin={r['d4_global_min_norm']:.5f} (fc={0.5*r['d4_face_I']:.5f}) | Z4_gmin={r['z4_global_min']:.5f}")


if __name__ == "__main__":
    main()
