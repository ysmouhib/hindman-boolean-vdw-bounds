# Hindman, Boolean-Algebra Ramsey & Quadratic-Form van der Waerden Bounds

[![CI](https://github.com/ysmouhib/hindman-boolean-vdw-bounds/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ysmouhib/hindman-boolean-vdw-bounds/actions/workflows/ci.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean-toolchain)
[![Verifier](https://img.shields.io/badge/verifier-Python%203.11%2B%20stdlib%20zero--float-brightgreen.svg)](verify_all.py)
[![Manifest](https://img.shields.io/badge/manifest-36%20SHA--256%20files-007ec6.svg)](manifest.json)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25538920-007ec6.svg)](https://doi.org/10.5281/zenodo.25538920)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Author:** Younes Mouhib (Independent Researcher · `ysmouhib@gmail.com`)  
**Companion Archives:** [`ysmouhib/graham-rothschild-ramsey-bridge`](https://github.com/ysmouhib/graham-rothschild-ramsey-bridge) ([`10.5281/zenodo.25449358`](https://doi.org/10.5281/zenodo.25449358)) · [`ysmouhib/poly-vdw-upper-bounds`](https://github.com/ysmouhib/poly-vdw-upper-bounds) ([`10.5281/zenodo.25449355`](https://doi.org/10.5281/zenodo.25449355)) · [`ysmouhib/kelley-meka-exterior-vdw`](https://github.com/ysmouhib/kelley-meka-exterior-vdw) ([`10.5281/zenodo.25538918`](https://doi.org/10.5281/zenodo.25538918))

Self-contained, zero-float, kernel-verified formalization (`4` `Init`-only Lean `4.35.0` modules, `19,510` lines, `112` public / `311` source theorems, **`1,384` `.thmInfo` declarations** audited via `Lean.collectAxioms` with `0` forbidden axioms) paired with `12` standalone 2WL-DRUP proofs and `17` zero-float Python verification gates spanning exact finitary Hindman/Gowers thresholds, Boolean-algebra Ramsey & Graham–Rothschild bounds, non-abelian Heisenberg discrepancy escapes, and binary quadratic-form van der Waerden certificates.

![Hindman Boolean-Algebra and Quadratic-Form vdW Overview](illustrations/00_overview.svg)

---

## At-a-Glance Headline Results

| Mathematical Pillar | Certified Exact Value / Upper Bound / Barrier | Prior / Companion Baseline | Verification Tier | Pointer |
| :--- | :--- | :--- | :--- | :--- |
| **Exact 3-Color Finitary Hindman** | **$\mathrm{FIN}_1(2, 3) = \mathrm{FIN}_1^<(2, 3) = \mathrm{FU}(2, 3) = 14$** ($= S(3) + 1 < 16 = R(3,3,3)-1$) | Greenwood–Gleason upper `16`, Schur lower `14` | **Tier 1** (LB & structural thms) + **Tier 3** (5 DRUPs + exhaustive `429,464` $N=14$ refutation) | `Round4Breakthroughs2026.lean` + Gate 9 |
| **Exact Finitary Gowers Thresholds** | **$\mathrm{FIN}_1^<(2, 2) = 5$** (`89` DRUP) & **$\mathrm{FIN}_{2,\mathrm{sym}}^<(2, 2) = 13$** (`6,687` DRUP $\implies \mathrm{FIN}_2^<(2, 2) \ge 13$) | First standalone 2WL-DRUP determinations | **Tier 3** (2WL-DRUP) | `verify_all_cross_theory_2026.py` Gate 7 |
| **Exact 2D Boolean-Algebra Ramsey** | **$`\mathrm{HJ}_2(2, 2) = \mathrm{GR}(2, 2, 0, 2) = R_{\mathsf{Alg}}(2) = 7`$** (`131`-leaf constructive BDT, `0` `Classical.choice`) + 2-block rank-projection barrier | `graham-rothschild-ramsey-bridge` (`489`); 2-chain methods blocked at `N=7` | **Tier 1** (100% pure Lean 4) + **Tier 3** (`408` DRUP) | `VdwHjDirectBreakthroughs2026.lean` (`HJ2_2_2_exact_eq_7`) |
| **2D & 3D Graham–Rothschild & $R_{\mathsf{Alg}}(3)$** | **$\mathrm{GR}(2, 2, 0, r) \le 18, 31, 47, 66, 111, 166$** (`r = 3,4,5,6,8,10`); **$R_{\mathsf{Alg}}(3) = \mathrm{GR}(2, 3, 0, 2) \le 47$** (narrowing to `[20, 47]`) + 3-block **$N = 36$** (`24 × 9 × 6`) barrier | Johnston–Lu–Milans `21`/`137`; Axenovich–Walzer `20`/`66`; `gr_ramsey_bridge` `29.4T` | **Tier 1** (100% pure Lean 4) + **Tier 3** (`DHJ_2(2, 1/r)` SCD profile) | `CrossTheoryBreakthroughs2026.lean` & `Round4Breakthroughs2026.lean` |
| **Heisenberg $`H_3(\mathbb{F}_2)`$ & $`[4]^3`$ Strict `3-vs-1`** | Step-2 nilpotent bent phase avoids scales $`k \equiv 1, 2 \pmod 4`$ in $`[4]^n`$ ($`\forall n`$); explicit `[4]^3` witness makes all `61` lines strictly `3-vs-1` ($`\mathrm{HJ}_{\mathrm{bal}}(4,2) \ge 4`$) | Abelian $`\mathbb{F}_2`$ forced monochromatic at scale `2`; $`\mathrm{HJ}_{\mathrm{bal,sym}}(4,2)=2`$ | **Tier 1** (100% pure Lean 4) + **Tier 3** | `heisenberg_H3F2_avoids_scales_1_and_2_all_n`, `cube4_dim3_all_lines_strictly_3vs1` |
| **Dinkelbach `(3, 3)` Quadratic-Form vdW** | **$W_{\{a^2+3b^2\}}(3, 3) \le 3{,}052{,}563$** (`K=67,152`) & **$W_{\{a^2+b^2\}}(3, 3) \le 107{,}471{,}310$** (`K=609,000`) + Lean `N=13` Eisenstein Potts drift `-2/86` | First explicit finite 3-color bounds (`2.42×` & `41.2M` sharper than Phase-2) | **Tier 1** (`N=13` drift) + **Tier 3** (Kronecker SOS) | `FurtherBreakthroughs2026.lean` + Gate 1 |
| **Zero-Fourier `(4, 2)` Quadratic-Form Trilogy** | **$W_{\{a^2+b^2\}}(4, 2) \le 85{,}091$**, **$W_{\{a^2+2b^2\}}(4, 2) \le 111{,}627$**, **$W_{\{a^2+3b^2\}}(4, 2) \le 302{,}410$** | `poly-vdw-upper-bounds` (`107,905`, `270,497`; 1st zero-Fourier Eisenstein proof) | **Tier 1** (100% pure Lean 4) + **Tier 3** | `VdwHjDirectBreakthroughs2026.lean` + Gate 3 |
| **Exact `(3, 2)` & Gallai Rainbow Gap** | **$W_{\{a^2+b^2\}}(3, 2) = 21 < 22 = N_{\mathrm{rain}}$** (`N=21` Lean witness); **$W_{\{a^2+3b^2\}}(3, 2) = N_{\mathrm{rain}} = 17$**; 3-color LBs `181`, `87` | First standalone 2WL-DRUP proofs of the `{a^2+b^2}` Gallai separation | **Tier 1** (`N=21` witness) + **Tier 3** (4 DRUPs) | `sum2sq_gallai_gap_N21_witness` + Gate 2 |
| **All-Oblique All-Order `(5, 2)` Fiber Seal** | Complete **`1,770`-feature** (`|S| <= 6`, all oblique shifts) impossibility on the `6 × 5` polynomial fiber for **$W_{\{a^2+b^2\}}(5, 2)$** (`>= +1/4,877`) | Upgrades `410`-feature fixed-slice (`|S| <= 3`) barrier to the entire cone | **Tier 1** (100% pure Lean 4) + **Tier 3** | `five_ap_2d_fiber_all_oblique_order6_barrier_6x5` |

> [!NOTE]
> **Notation & Scope Box:**
> - **Classical Equivalences:** For finite unions on $`[N]`$, the unordered and ordered 2-subset finitary Hindman numbers coincide at $`r = 3`$: $`\mathrm{FIN}_1(2, r) = \mathrm{GR}(1, 2, 1, r) = \mathrm{FU}(2, r)`$ and $`\mathrm{FIN}_1(2, 3) = \mathrm{FIN}_1^<(2, 3) = 14 = S(3) + 1 < 16 = R(3, 3, 3) - 1`$. Likewise, 2-alphabet $`m`$-parameter Graham–Rothschild numbers coincide with Boolean-algebra Ramsey numbers: $`\mathrm{GR}(2, m, 0, r) = R_r(\mathcal{B}_m) = R_{\mathsf{Alg}}(m)`$ (for $`r = 2`$).
> - **Polynomial Fiber Family for `(5, 2)`:** The `6 × 5` 2D fiber $v(i, j) = u + i d + j m^2 d$ embeds steps $\{1, 2\}$ and $\{1, m^2, m^2 + 1\}$, which are sums of two squares (`a^2 + b^2`, not single squares `n^2`); thus `five_ap_2d_fiber_all_oblique_order6_barrier_6x5` specifically governs $W_{\{a^2 + b^2\}}(5, 2)$ on the `6 × 5` fiber.
> - **Auxiliary Parameter Check & Historical Milestones:** `CrossTheoryBreakthroughs2026.lean` retains an auxiliary zero-float rational Taylor check (`kim_liu_cor4_5_exact_integer_cert`) for Kim & Liu (`arXiv:2612.22375`); this check is superseded by the complete end-to-end `SimpleGraph`/`EdgeColoring` Lean 4 formalization in [`ysmouhib/kim-liu-ramsey-lean4`](https://github.com/ysmouhib/kim-liu-ramsey-lean4) and the multicolor simultaneous-overlap bounds in [`ysmouhib/multicolor-overlap-ramsey-bounds`](https://github.com/ysmouhib/multicolor-overlap-ramsey-bounds). Earlier-round intermediate bounds (`GR_2_2_0_2_le_8`, `410`-feature barrier, `[14, 16]` sandwich) are cataloged in [`docs/MILESTONES.md`](docs/MILESTONES.md).

---

## 60-Second Quickstart

```bash
git clone --depth 1 https://github.com/ysmouhib/hindman-boolean-vdw-bounds.git
cd hindman-boolean-vdw-bounds

# 1. Fast AST, LF/SHA-256 manifest, Lean static lint, & live 1-byte tamper-rejection tests (~1s)
python3 -m unittest discover -s tests -v

# 2. Pure-kernel Lean 4.35.0 sequential build & dynamic Lean.collectAxioms audit (zero Mathlib)
python3 audit_lean_axioms.py

# 3. Full standalone zero-float replay across all 17 gates & 12 2WL-DRUP proofs (~16 min)
python3 verify_all.py
```

---

## 5-Tier Verification Architecture

| Tier | Standard | Scope in This Repository |
| :--- | :--- | :--- |
| **Tier 1** | **Pure Lean `4.35.0` Kernel (`Init`-only)** | `4` independent modules (`19,510` lines, `112` public / `311` source theorems, **`1,384` `.thmInfo` decls**: `436` `[]`, `948` standard, `0 sorryAx`, `0 native_decide`, `0` custom axioms). Sequentially compiled in `audit_lean_axioms.py` so `FurtherBreakthroughs2026.lean` stays well within standard 7–8 GB CI runner memory. |
| **Tier 2** | Lean `native_decide` | **Unused (`0` declarations).** |
| **Tier 3** | **Zero-Float Exact Python `int`/`Fraction` + 2WL-DRUP** | Two AST-self-audited pure-stdlib verifiers (`verify_all_cross_theory_2026.py` `8/8` gates + `verify_vdw_hj_breakthroughs_2026.py` `9/9` gates; `0` floats, `0` `/`, `0` external deps) auditing `36` LF-clean SHA-256 manifest files (`33.0 MB`), `12` `.cnf`/`.drup` proofs (independent CNF reconstruction before 2WL-DRUP replay), `1,975,412` symmetry-reduced Potts colorings, Kronecker big-int Fejér–Riesz SOS certificates, and exhaustive 1-hole refutation of all `429,464` rev+$`S_3`$-canonical $`N = 14`$ matrices. |
| **Tier 4 / 5** | Solver-Assisted / Float-Only | **None (`0` solver-only claims, `0` floating-point artifacts).** |

See [`docs/BLUEPRINT.md`](docs/BLUEPRINT.md) for the complete dependency graph and claim-to-artifact ledger.

---

## Detailed Summary of Core Results

### 1. Exact Finitary Hindman Number $\mathrm{FIN}_1(2, 3) = \mathrm{FIN}_1^<(2, 3) = 14$

The classical Greenwood–Gleason theorem ($R(3, 3, 3) = 17$) and Schur's number ($S(3) = 13$) trap $\mathrm{FIN}_1(2, 3) = \mathrm{FU}(2, 3)$ and its ordered variant $\mathrm{FIN}_1^<(2, 3)$ inside `[14, 16]`. We collapse the interval cleanly to **exact value `14`**:
- **Pure-Kernel Lean 4 Structural Reductions (`Round4Breakthroughs2026.lean`):** Proves the **All-Gap Contiguous-Deletion Degree Bound** (`all_gap_boundary_merge_deg_le_5`: $L_p(c) + R_q(c) \le 5$ for all $0 \le p \le q \le N$, forcing monotone left degrees $L_0 \le \dots \le L_{15}$ on $K_{16}$ in `k16_boundary_merge_monotone_left_deg`), the universal 9-edge **Split-Star Obstruction Theorem** (`split_star_obstruction_fin1_ord`), and exact $K_5$ / $K_4$ 2-color neighborhood reductions (`k5_triangle_free_2col_is_c5`, `k4_triangle_free_2col_trichotomy`).
- **First-Principles 2WL-DRUP Exhaustions & Refutation:** Independently certifies all triangle-free 3-colorings of $`K_{16}`$ (`k16_exhaustion_C5x3.cnf/.drup`: `600` solutions $`\to`$ Clebsch & Twisted Kalbfleisch–Stanton) and $`K_{15}`$ (`k15_exhaustion_{C4_col0,P4_selfdual,C4_col1}.cnf/.drup`: `600` solutions $`\to`$ `K15_Rep_1` & `K15_Rep_2`), refutes all `1,024` rev+$`S_3`$-canonical $`N = 15`$ matrices in a single `2,749`-variable `62,209`-line 2WL-DRUP proof (`fin1_ord_n15_k16_rep1_1024.cnf/.drup`), and exhaustively refutes all `429,464` rev+$`S_3`$-canonical (`858,928` $`S_3`$-canonical) $`N = 14`$ matrices across the `469` 0/1-hole subsets of `[14]`.

### 2. Boolean-Algebra Ramsey $\mathrm{GR}(2, m, 0, r) = R_r(\mathcal{B}_m)$ & Uniform Density $\mathrm{DHJ}_2(2, 1/r)$

| Parameter | Prior Published / Companion UB | **This Repository (Pure Lean 4)** | Exact / Current Interval | Mechanism |
| :--- | :---: | :---: | :---: | :--- |
| $\mathrm{GR}(2, 2, 0, 2) = R_{\mathsf{Alg}}(2)$ | `489` (`gr_ramsey_bridge`) | **`= 7` (exact)** | **`= 7`** | 3-block `(3,2,2)` 131-leaf BDT + `{0,1}^6` witness |
| $\mathrm{GR}(2, 2, 0, 3)$ | `21` (JLM) / `20` (AW) | **`<= 18`** | **`[14, 18]`** | Asymmetric `(12, 6)` chain-product Zarankiewicz |
| $\mathrm{GR}(2, 2, 0, 4..10)$ | `272k .. 485M` (`gr_ramsey_bridge`) | **`31, 47, 66, 111, 166`** (`r=4,5,6,8,10`) | Tightest explicit | Asymmetric chain-product Zarankiewicz |
| $\mathrm{GR}(2, 3, 0, 2) = R_{\mathsf{Alg}}(3)$ | `137` (JLM) / `66` (AW) / `29.4T` | **`<= 47`** + 3-block barrier **`N = 36`** | **`[20, 47]`** | Asymmetric `(31, 10, 6)` split + `24×9×6` `K_{2,2,2}`-free lift |
| $\mathrm{DHJ}_2(2, 1/r)$ (`r = 2..6`) | `102 .. 58,936` (`gr_ramsey_bridge`) | **`38, 189, 552, 1427, 3624`** (Tier 3) | Explicit SCD bounds | Exact symmetric-chain decomposition convex profile |

### 3. Quadratic-Form van der Waerden Bounds & `(5, 2)` 2D Fiber Impossibility

- **Dinkelbach `(3, 3)` Binary Quadratic-Form Trilogy Completion:** Certifies $W_{\{a^2 + 3b^2\}}(3, 3) \le 3{,}052{,}563$ (`K_Eisenstein_N18`: `479,040` symmetry-reduced colorings, `W_ker = 4,005`, `B = 240`, $\beta = 8/267$, degree $K = 67{,}152$, $\kappa \le 29{,}379$, $\ell_1$-dominance margin $+656{,}325{,}726{,}756{,}516$) and $W_{\{a^2 + b^2\}}(3, 3) \le 107{,}471{,}310$ (`K_Sum2Sq_V18_L21`: `1,204,344` symmetry-reduced colorings, `W_ker = 3,506`, `B = 122`, $\beta = 61/3{,}506$, degree $K = 609{,}000$, $\kappa \le 290{,}000$, margin $+59{,}117{,}752{,}835{,}759$).
- **All-Oblique All-Order `(5, 2)` 2D Fiber Seal (`Round4Breakthroughs2026.lean`):** Certifies via an explicit `427`-coloring positive-integer Farkas dual ($\sum p_s = 4{,}877$, $\min_k \langle p, F_k \rangle = 1$) that across all **`1,770` observables** of slice order $|S| \in \{1, \dots, 6\}$ (up to 12-point correlations) and all oblique horizontal shifts on the `6 × 5` fiber $v(i, j) = u + i d + j m^2 d$ for $W_{\{a^2 + b^2\}}(5, 2)$, every nonnegative kernel evaluates to $\ge +1/4{,}877 > 0$ on some 5-AP-free fiber coloring.

---

## Scholarly Attribution & License

- **Graham–Rothschild, Hindman & Boolean-Algebra Ramsey Theory:** Builds on Schur (1916), Greenwood & Gleason (1955), Graham & Rothschild (1971), Hindman (1974), Gowers (1992), Gunderson, Rödl, & Sidorenko (1999), Johnston, Lu, & Milans (2015, `arXiv:1307.3312`), and Axenovich & Walzer (2017, `arXiv:1512.05565`).
- **Polynomial van der Waerden & Higher-Order Uniformity:** Builds on Kelley & Meka (2023, `arXiv:2302.05537`), Leng & Milićević (`arXiv:2612.23392`), and our companion archives [`poly-vdw-upper-bounds`](https://github.com/ysmouhib/poly-vdw-upper-bounds) and [`kelley-meka-exterior-vdw`](https://github.com/ysmouhib/kelley-meka-exterior-vdw).
- **License & Citation:** Released under the [MIT License](LICENSE). Zenodo Concept DOI: [`10.5281/zenodo.25538920`](https://doi.org/10.5281/zenodo.25538920) (`v1.0.0` DOI: [`10.5281/zenodo.25538921`](https://doi.org/10.5281/zenodo.25538921)). Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json).
