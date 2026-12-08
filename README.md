# Exact $b = 2$ Balaban Block-Spin Fluctuation-Field Mass Gap, $O(a^2)$-Perfect RG Blocking, Scale-Matched Wrap-Free $L = 8$ $\mathrm{SU}(3)$ Isotropy, and Variational $0^{++}$ Scalar Glueball Mass-Gap Extraction on the 4D $D_4$ Lattice

**Sovereign Record:** [`ARR-2026-7F4W67VFQW9MS81Q`](https://airr.science/papers/ARR-2026-7F4W67VFQW9MS81Q/)  
**Author:** Lluís Eriksson (`AIRR.SCIENCE`)  
**License:** MIT

---

## Key Results

1. **Exact $b = 2$ Dual-Coset $W(F_4)$ Triality Decomposition & High-Momentum Floors (`thm01`–`thm03`):**
   - $D_4^* / 2 D_4^* = \{0\} \sqcup \mathcal{O}_{12} \sqcup \mathcal{O}_3$ ($16 = 1 + 12 + 3$): the $4$ vector cosets and $8$ spinor cosets unify into a single $W(F_4)$ orbit $\mathcal{O}_{12}$.
   - Sharp uniform global high-momentum floors on $\mathrm{BZ}_{2D_4}$: $\Delta_{D_4}(p + \pi\eta) \ge 12$ on $\mathcal{O}_{12}$ and $\ge 20$ on $\mathcal{O}_3$; global complementarity laws $\Delta_{D_4}(p) + \Delta_{D_4}(p+\pi\eta) \ge 24, 32$ for all $p \in \mathbb{R}^4$.
   - Exact closed-form $\mathbb{Z}[i]$ face-center spectrum $\{0^1, (18-6\sqrt{5})^3, (18+6\sqrt{5})^3, 36^5\}$ ($\widehat{\lambda}_{\mathrm{face}}^{D_4} = 9 - 3\sqrt{5} \approx 2.2918 > 2$: $+14.6\%$ at equal $a$, $+62.1\%$ at equal $V_{\mathrm{site}} = 1$) and vertex spectrum $\{0^1, (21-3\sqrt{17})^3, 30^4, (21+3\sqrt{17})^3, 42^1\}$.

2. **Exact $W(F_4)$-Covariant $b = 2$ Balaban Block-Averaging Operator $Q_\alpha(p)$ & Universal Fluctuation-Gap Law (`thm04`–`thm07`):**
   - Blends the straight two-step link with the $8$ symmetric three-step $K_3$-diamond zigzags ($r_1 + e_j + r_3 = 2 e_j$).
   - Exact Laurent gauge covariance across all $16 \times 12 = 192$ identities, exact partial isometry $Q_0(p) Q_0(p)^\dagger \equiv \tfrac{1}{2} I_{12}$, and exact decoupling of the $8$ zero-momentum optical modes ($g_{\mathrm{zero\text{-}opt}}(\lambda; \alpha) \equiv 0$).
   - Universal quadratic fluctuation-gap law: $(16 - 16\alpha + 5\alpha^2)\lambda^2 - (384 - 336\alpha + 96\alpha^2)\lambda + 576 = 0$.
   - At $\alpha = 0$ (straight): $\widehat{\lambda}_{\mathrm{fluct}}^{D_4} = 6 - 3\sqrt{3} \approx 0.80385$ vs $\mathbb{Z}^4$ $6 - 2\sqrt{7} \approx 0.70850$ ($+13.5\%$ equal $a$, $+60.5\%$ equal $V_{\mathrm{site}}$).
   - At $\alpha = 1$ (pure $8$-path $K_3$-diamond): $\widehat{\lambda}_{\mathrm{fluct}}^{D_4} = 12/5 = 2.40$ globally across $\mathrm{BZ}_{2D_4}$, breaking past $\mathbb{Z}^4$'s immutable face-center ceiling $2.00$ by $+20.0\%$ at equal $a$ and $+69.7\%$ at equal $V_{\mathrm{site}}$ ($3.39411$).
   - Rigorous two-zone global uniform Balaban lower bound: $\lambda_{\mathrm{fluct}}^{D_4}(p; 0) \ge 8/15$ and $\Hord^{\mathrm{block}}(p) + 128 Q_0^\dagger Q_0 \succeq \tfrac{784}{1585} I > \tfrac{49}{100} I$ on $\mathcal{G}_{\mathrm{fine}}(p)^\perp$ across all $p \in \mathrm{BZ}_{2D_4}$.

3. **Exact $b = 2$ Tree-Level $O(a^2)$-Perfect RG Blocking Theorem (`thm08`):**
   - $W(F_4)$ Hadamard degree-4 isotropy forces $\Heff^{(b=2)}(k; \alpha)|_{\mathrm{acoustic}} = 8\|k\|^2 P_\perp(k)\bigl[1 - \tfrac{12\alpha^2 - 54\alpha + 37}{144}\|k\|^2 + O(\|k\|^4)\bigr]$ (isotropic for all $\alpha$).
   - Unique convex root $\alpha_{\mathrm{perf}}^* = (27 - \sqrt{285})/12 \approx 0.843171$ eliminates *both* isotropic and anisotropic $O(a^2 k^4)$ artifacts (empirical $O(\|k\|^4)$ order $3.9985$, max dispersion deviation $9.75 \times 10^{-9}$ at $\|k\| = 0.04$ across $24$ 4D directions, vs $\mathbb{Z}^4$'s irreducible $\tfrac{1}{32}\|k\|^2 = 5.00\times 10^{-5}$ polarization splitting for all $\alpha$).

4. **Standalone Zero-Import Lean `4.36.0` & Zero-Float SymPy Verification:**
   - [`lean/D4BalabanB2FluctuationGapAndPerfectRG.lean`](lean/D4BalabanB2FluctuationGapAndPerfectRG.lean): `920` lines, `10/10` kernel-checked theorems (`thm01`–`thm10`), zero imports, zero `sorry`, zero `native_decide`, `-DwarningAsError=true` (`EXIT=0`), standard core axioms `[propext, Classical.choice, Quot.sound]` only, SHA-256 `e765c0dfc7eeab95d83224b2378795426408278b9a3790231c165e07b36cb8f3`.
   - [`src/verify_zero_float.py`](src/verify_zero_float.py): `10/10` exact rational SymPy certificates with AST zero-float self-audit (`0` float literals, `0` `float()` calls, `0` floating-point imports).

5. **Wrap-Free $L = 8$ 4D $\mathrm{SU}(3)$ Scale-Matched Isotropy & Variational $0^{++}$ Glueball GEVP Monte Carlo (`thm09` + QMC):**
   - **10 wrap-free $L = 8$ 4D $\mathrm{SU}(3)$ chains** (`2,048` sites, `24,576` links, exact 3D spatial FCC $K_3$-APE smearing with `0.0` cross-slice leakage, `9/9` pytest pass).
   - **Scale-matched isotropy (4D APE $= 4$):** On strictly bracketed Scale B ($\chi_{22} = 0.1168(10)$, $\chi_{33} = 0.0484(14)$), $w^* = 2/3$ and pure $K_3$ agree on $R_{\mathrm{iso}}(2,2)$ (`0.99951(197)` vs `0.99953(87)`, $z=-0.01$), while $w^* = 2/3$ reduces deviation toward $\sqrt{3}/2 \approx 0.8660$ by `+5.1%` ($z=-0.68$) on $R_{\mathrm{iso}}(3,3)$ and `+11.5%` ($z=-1.26$) on disjoint $R_{\mathrm{iso}}^{\mathrm{disj}}(3,3)$ (`+33.7%`, $z=-1.77$ at APE $= 2$); on Scale A (mild extrapolation), reductions are `+6.3%` to `+29.8%` ($z=-0.66$ to $-1.42$).
   - **First 4D $D_4$ $0^{++}$ scalar glueball variational GEVP (`gevp_all_8op`):** In the confining window ($L\sqrt{\sigma_{22}} \in [2.54, 2.97]$), $m_{0^{++}}/\sqrt{\sigma_{22}} = 3.35(40)$ ($0\to 1$) / $3.50(1.72)$ ($1\to 2$) at $(w^*=2/3,\,\beta=1.25)$, $3.55(73)$ ($1\to 2$) at $(w^*=2/3,\,\beta=1.30)$, and $3.48(44)$ ($0\to 1$) / $3.61(1.69)$ ($1\to 2$) for pure $K_3$ at $\beta=1.21$ — squarely inside the 4D $\mathrm{SU}(3)$ continuum benchmark band `3.40–3.70` — while resolving both the strong-coupling crossover dip at $\beta=1.20$ (`1.61(13)`) and weak-coupling finite-volume squeezing for $L\sqrt{\sigma_{22}} < 2.0$.

---

## Repository Layout

| Path | Description |
| --- | --- |
| `lean/D4BalabanB2FluctuationGapAndPerfectRG.lean` | Standalone zero-import Lean `4.36.0` proof (`920` lines, `10` theorems) |
| `src/verify_zero_float.py` | AST-audited zero-float SymPy verifier (`10/10` certificates) |
| `src/verify_auxiliary_numerical.py` | Global 24-cell BZ scan & 4D random-direction $O(\|k\|^4)$ RG scaling verifier |
| `src/verify_cycle13_scale_matched_glueball_qmc.py` | 10-chain wrap-free $L = 8$ 4D $\mathrm{SU}(3)$ Cabibbo–Marinari + 3D FCC $0^{++}$ GEVP QMC |
| `src/analyze_qmc_summary.py` | WLS scale-matched isotropy & $m_{0^{++}}/\sqrt{\sigma}$ analysis |
| `src/generate_figures.py` | Publication-grade vector PDF figure generator (`paper/figures/fig1..4.pdf`) |
| `tests/test_verify.py` | `pytest` regression suite (AST hygiene, Lean audit, leave-one-out jackknife, 3D APE) |
| `paper/paper.tex`, `paper/paper.pdf` | Complete manuscript |
| `artifacts/` | Machine-generated JSON summaries and Lean axiom audit log |

## Reproducing All Checks

```bash
python src/verify_zero_float.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python src/verify_auxiliary_numerical.py
lean -j 4 -DwarningAsError=true lean/D4BalabanB2FluctuationGapAndPerfectRG.lean
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python src/verify_cycle13_scale_matched_glueball_qmc.py
python src/analyze_qmc_summary.py
python src/generate_figures.py
pytest -v tests/test_verify.py
```
