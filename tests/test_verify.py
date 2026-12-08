#!/usr/bin/env python3
"""
Comprehensive pytest regression suite for Cycle #13 (ARR-2026-7F4W67VFQW9MS81Q).
Covers:
  1. Exact zero-float SymPy 10/10 certificates + AST zero-float hygiene audit.
  2. Standalone Lean 4.36.0 file hygiene (zero imports, zero sorry/admit/axiom/native_decide)
     and verified axiom audit output.
  3. Auxiliary numerical verification (global 24-cell BZ scan, alpha_perf* O(k^4) scaling,
     Z^4 irreducible O(k^2) anisotropy).
  4. Exact leave-one-out jackknife_blocked regression (<1e-14 vs analytical block SE)
     to guarantee no 9x jackknife error bug.
  5. Exact 3D spatial-only FCC A_3 APE smearing gauge covariance and exact zero cross-slice leak.
  6. 10-chain L=8 QMC & 0++ glueball GEVP results + scale-matched analysis consistency.
"""
from __future__ import annotations

import ast
import json
import math
import os
import re
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import verify_cycle13_scale_matched_glueball_qmc as qmc  # noqa: E402


def test_01_zero_float_ast_hygiene():
    path = os.path.join(ROOT, "src", "verify_zero_float.py")
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Float literal {node.value!r} found at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            pytest.fail(f"Forbidden float() call at line {node.lineno}")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            for m in mods:
                assert not m.startswith(("numpy", "scipy", "math")), f"Forbidden import {m}"


def test_02_zero_float_summary_pass():
    path = os.path.join(ROOT, "artifacts", "zero_float_summary.json")
    assert os.path.exists(path), "Missing artifacts/zero_float_summary.json"
    with open(path, "r", encoding="utf-8") as f:
        s = json.load(f)
    for i in range(1, 11):
        assert s[f"cert_{i:02d}"]["status"] == "PASS"
    assert s["cert_08"]["c4_alpha"] == "-(12*alpha^2 - 54*alpha + 37)/36"
    assert s["cert_08"]["alpha_perf_radical"] == "(27 - sqrt(285))/12"
    assert s["cert_08"]["wf4_quartic_isotropic_dim"] == 1
    assert s["cert_10"]["float_literals"] == 0 and s["cert_10"]["float_calls"] == 0


def test_03_lean_file_hygiene():
    lean_path = os.path.join(ROOT, "lean", "D4BalabanB2FluctuationGapAndPerfectRG.lean")
    assert os.path.exists(lean_path), "Missing Lean file"
    with open(lean_path, "r", encoding="utf-8") as f:
        raw = f.read()
    # Strip block comments /- ... -/ and line comments -- ... before scanning code tokens
    code = re.sub(r"/-.*?-/", "", raw, flags=re.DOTALL)
    code = re.sub(r"--[^\n]*", "", code)
    assert not re.search(r"^\s*import\s+", code, flags=re.MULTILINE), "Unexpected import in standalone Lean file"
    for bad in (r"\bsorry\b", r"\badmit\b", r"^\s*axiom\s+", r"\bnative_decide\b", r"\bunsafe\b", r"implemented_by"):
        assert not re.search(bad, code, flags=re.MULTILINE), f"Forbidden token matching {bad} in Lean code"
    for i in range(1, 11):
        assert re.search(rf"\btheorem\s+thm{i:02d}\w*", code), f"Missing thm{i:02d}"


def test_04_lean_axioms_audit_clean():
    audit_path = os.path.join(ROOT, "artifacts", "lean_axioms_audit.txt")
    assert os.path.exists(audit_path), "Missing artifacts/lean_axioms_audit.txt"
    with open(audit_path, "r", encoding="utf-8") as f:
        txt = f.read()
    assert "sorryAx" not in txt
    assert "Lean.ofReduceBool" not in txt
    assert "Lean.trustCompiler" not in txt
    assert "error:" not in txt.lower()
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    found_thms = 0
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", txt, flags=re.DOTALL):
        found_thms += 1
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        assert axs.issubset(allowed), f"Disallowed axioms {axs} for {m.group(1)}"
    found_thms += len(re.findall(r"does not depend on any axioms", txt))
    assert found_thms >= 10, f"Expected >= 10 audited theorems, found {found_thms}"


def test_05_auxiliary_numerical_pass():
    path = os.path.join(ROOT, "artifacts", "auxiliary_numerical_summary.json")
    assert os.path.exists(path), "Missing artifacts/auxiliary_numerical_summary.json"
    with open(path, "r", encoding="utf-8") as f:
        s = json.load(f)
    assert s["status"] == "PASS"
    assert s["sanity"]["iso_d4_err"] < 1e-14
    assert s["sanity"]["g_cov_d4_err"] < 1e-14
    assert 3.95 < s["d4_alpha_perf_empirical_order_016_to_004"] < 4.05
    # Verify exact alpha=1 global minimum 4.8 (norm 2.40) and face center 18 - 6 sqrt(3)
    r1 = [r for r in s["key_alpha_scan"] if abs(r["alpha"] - 1.0) < 1e-12][0]
    assert abs(r1["d4_global_min_norm"] - 2.4) < 1e-6
    assert abs(r1["d4_face_I"] - (18.0 - 6.0 * math.sqrt(3.0))) < 1e-10
    assert r1["d4_face_sym_err"] < 1e-12


def test_06_jackknife_blocked_exact_leave_one_out():
    """Exact regression test preventing the 9x block-mean vs leave-one-out SE bug."""
    rng = np.random.default_rng(42)
    x = rng.normal(loc=2.5, scale=0.7, size=50)
    nb = 10
    m, se = qmc.jackknife_blocked(x, n_blocks=nb)
    # Analytical block-mean SE: std(block_means, ddof=1) / sqrt(nb)
    bmeans = x.reshape(nb, 5).mean(axis=1)
    expected_m = float(np.mean(bmeans))
    expected_se = float(np.std(bmeans, ddof=1) / math.sqrt(nb))
    assert abs(m - expected_m) < 1e-14
    assert abs(se - expected_se) < 1e-14


def test_07_3d_spatial_ape_gauge_invariance_and_zero_time_leak():
    lat = qmc.build_d4_torus(4)
    rng = np.random.default_rng(1337)
    U = qmc.haar_su3(rng, lat["n_links"])
    g = qmc.haar_su3(rng, lat["N"])
    Ug = np.empty_like(U)
    for s_i, x in enumerate(lat["sites"]):
        for d in range(12):
            ed = qmc.POS_ROOTS[d]
            y = ((x[0] + ed[0]) % 4, (x[1] + ed[1]) % 4, (x[2] + ed[2]) % 4, (x[3] + ed[3]) % 4)
            y_i = lat["site_idx"][y]
            lid = s_i * 12 + d
            Ug[lid] = g[s_i] @ U[lid] @ np.conj(g[y_i].T)
    ops_a = qmc.measure_0pp_slices_all_axes(U, lat, sp_levels=(2, 4))
    ops_b = qmc.measure_0pp_slices_all_axes(Ug, lat, sp_levels=(2, 4))
    assert float(np.max(np.abs(ops_a - ops_b))) < 1e-12
    # Zero cross-slice leak: perturb slice x_0=0 links -> slices x_0=1,2,3 MUST be bit-for-bit identical!
    U2 = U.copy()
    for s_i, x in enumerate(lat["sites"]):
        if x[0] == 0:
            for d in range(12):
                U2[s_i * 12 + d] = qmc.haar_su3(rng, 1)[0]
    ops_p = qmc.measure_0pp_slices_all_axes(U2, lat, sp_levels=(2, 4))
    assert float(np.max(np.abs(ops_a[0, :, 1:] - ops_p[0, :, 1:]))) == 0.0


def test_08_cosh_effective_mass_exact_inversion():
    L = 8
    for m_true in (0.4, 1.1, 1.8, 2.7):
        for dt in (0, 1, 2):
            ratio = math.cosh(m_true * (dt + 1 - L / 2)) / math.cosh(m_true * (dt - L / 2))
            m_rec = qmc.solve_cosh_mass(ratio, dt, L)
            assert abs(m_rec - m_true) < 1e-9


def test_09_qmc_results_and_analysis_consistency():
    qmc_path = os.path.join(ROOT, "artifacts", "cycle13_qmc_results.json")
    ana_path = os.path.join(ROOT, "artifacts", "qmc_analysis_summary.json")
    if not (os.path.exists(qmc_path) and os.path.exists(ana_path)):
        pytest.skip("QMC run still in progress")
    with open(qmc_path, "r", encoding="utf-8") as f:
        res = json.load(f)
    with open(ana_path, "r", encoding="utf-8") as f:
        ana = json.load(f)
    assert res["n_chains"] == 10
    assert res["max_unitarity_err"] < 1e-13
    assert res["max_det_err"] < 1e-13
    assert len(ana["glueball_0pp_table"]) == 10
    for sc in ("Scale_A", "Scale_B"):
        assert "APE_4" in ana["scale_matched_isotropy"][sc]
        assert "R_iso_22" in ana["scale_matched_isotropy"][sc]["APE_4"]
