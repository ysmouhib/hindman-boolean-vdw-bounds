# Formal Blueprint & Claim-to-Artifact Map (`hindman-boolean-vdw-bounds`)

This blueprint maps every verified theorem, exact threshold, and barrier certificate in `hindman-boolean-vdw-bounds` to its Lean 4 module, 2WL-DRUP proof, JSON certificate, standalone verifier gate, and provenance tier.

## 1. Module & Verifier Dependency Architecture

```mermaid
flowchart TD
  CT["CrossTheoryBreakthroughs2026.lean (1,607 lines)<br/>51 public thms: GR(2,m,0,r) &le; 18..166 &amp; 47, H_3(F_2), KM -1/39"]
  VD["VdwHjDirectBreakthroughs2026.lean (4,664 lines)<br/>39 public thms: Exact HJ_2(2,2)=7, [4]^3 3v1, (4,2) 0-Fourier"]
  FB["FurtherBreakthroughs2026.lean (10,143 lines)<br/>11 public thms: FIN_1 [14,16] sandwich, Eisenstein N13 Potts, 410-feat"]
  R4["Round4Breakthroughs2026.lean (3,096 lines)<br/>11 public thms: All-gap deg&le;5, Split-Star, 3-block N=36, 1,770-feat"]
  LA["audit_lean_axioms.py<br/>Sequential lake build + Lean.collectAxioms (1,384 .thmInfo, 0 bad)"]
  V1["verify_all_cross_theory_2026.py (Gates 1–8)<br/>CERT_CROSS_THEORY + 2 DRUPs (FIN_1^&lt;, FIN_{2,sym}^&lt;)"]
  V2["verify_vdw_hj_breakthroughs_2026.py (Gates 1–9)<br/>CERT_VDW_HJ_DIRECT + 10 DRUPs + Dinkelbach SOS + 429,464 K_15 refutation"]
  MF["manifest.json (36 LF-clean SHA-256 files) + tests/test_verifier.py"]

  CT --> LA
  VD --> LA
  FB --> LA
  R4 --> LA
  V1 --> MF
  V2 --> MF
```

## 2. Claim-to-Artifact Ledger

| Mathematical Claim | Exact Formal Statement / Convention | Lean 4 Declaration(s) | Companion DRUP / JSON / Verifier Gate | Tier |
| :--- | :--- | :--- | :--- | :--- |
| **Exact $\mathrm{FIN}_1(2,3) = \mathrm{FIN}_1^<(2,3) = \mathrm{FU}(2,3) = 14$** | Every 3-coloring of $\mathcal{P}^+([14])$ contains disjoint $A, B$ with $\max A < \min B$ and $A, B, A \cup B$ monochromatic; $S(3)=13$ lifts to an avoiding 3-coloring on $[13]$ | `fin1_2_3_lower_bound_14`, `all_gap_boundary_merge_deg_le_5`, `k16_boundary_merge_monotone_left_deg`, `split_star_obstruction_fin1_ord`, `k5_triangle_free_2col_is_c5`, `k4_triangle_free_2col_trichotomy`, `greenwood_gleason_K16_deg_eq_5`, `greenwood_gleason_K15_deg_5_5_4` (`FurtherBreakthroughs2026.lean`, `Round4Breakthroughs2026.lean`) | `k16_exhaustion_C5x3.cnf/.drup`, `k15_exhaustion_{C4_col0,P4_selfdual,C4_col1}.cnf/.drup`, `fin1_ord_n15_k16_rep1_1024.cnf/.drup`, plus Gate 9 exhaustive 0/1-hole refutation of all `429,464` canonical $N=14$ matrices | **Tier 1** (lower bound & structural theorems) + **Tier 3** (upper bound) |
| **Exact $`\mathrm{FIN}_1^<(2,2) = 5`$ & $`\mathrm{FIN}_{2,\mathrm{sym}}^<(2,2) = 13`$** | Ordered finitary Gowers thresholds (`FIN_2^<(2,2) >= 13`) | — | `fin1_ordered_m2_r2_eq_5.cnf/.drup` (`89` lines), `fin2_sym_ordered_m2_r2_eq_13.cnf/.drup` (`6,687` lines) (`verify_all_cross_theory_2026.py` Gate 7) | **Tier 3** |
| **Exact $`\mathrm{HJ}_2(2,2) = \mathrm{GR}(2,2,0,2) = R_{\mathsf{Alg}}(2) = 7`$** | 131-leaf constructive BDT over interleaved `[0..3] × [0..2] × [0..2]` + 64-bit `{0,1}^6` witness (`0` `Classical.choice`); 2-block rank-projection barrier | `block_separated_rank_coloring_avoids_pw2`, `HJ2_2_2_le_7`, `not_HJ2_2_2_le_6`, `HJ2_2_2_exact_eq_7` (`VdwHjDirectBreakthroughs2026.lean`) | `hj2_2_2_multiblock_3_2_2_eq_7.cnf/.drup` (`408` lines) + Gate 4–5 | **Tier 1** (100% pure Lean) + **Tier 3** |
| **2D & 3D Boolean-Algebra Ramsey $\mathrm{GR}(2,m,0,r) = R_r(\mathcal{B}_m)$** | `GR(2,2,0,r) <= 18, 31, 47, 66, 111, 166` (`r=3,4,5,6,8,10`) & `R_Alg(3) = GR(2,3,0,2) <= 47` (`32 × 11 × 7`); 3-block barrier at `N = 36` (`24 × 9 × 6`) | `GR_2_2_0_{3,4,5,6,8,10}_le_*`, `GR_2_3_0_2_le_47` (`CrossTheoryBreakthroughs2026.lean`); `block3_separated_rank_coloring_avoids_pw3`, `not_3block_23_8_5_forces_pw3_N36` (`Round4Breakthroughs2026.lean`) | `CERT_CROSS_THEORY_BREAKTHROUGHS_2026.json` (plus `DHJ_2(2, 1/r)` SCD profile & `12×7` 3-color sharpness witness) | **Tier 1** (GR bounds & 3-block barrier) + **Tier 3** (DHJ profile) |
| **Heisenberg $H_3(\mathbb{F}_2)$ & $[4]^3$ Strict `3-vs-1`** | Bent phase on $H_3(\mathbb{F}_2)$ avoids scales $k \equiv 1, 2 \pmod 4$ in $[4]^n$ ($\forall n$); explicit 64-bit coloring of $[4]^3$ makes all `61` lines strictly `3-vs-1` | `abelian_F2_monochromatic_at_scale_2`, `heisenberg_H3F2_avoids_scales_1_and_2_all_n` (`CrossTheoryBreakthroughs2026.lean`); `cube4_dim3_all_lines_strictly_3vs1` (`VdwHjDirectBreakthroughs2026.lean`) | Gate 5 (`v1`) & Gate 4–5 (`v2`) | **Tier 1** + **Tier 3** |
| **Dinkelbach `(3,3)` Quadratic-Form vdW Upper Bounds** | $W_{\{a^2+3b^2\}}(3,3) \le 3{,}052{,}563$ (`K=67,152` SOS) & $W_{\{a^2+b^2\}}(3,3) \le 107{,}471{,}310$ (`K=609,000` SOS); pure-kernel `N=13` Eisenstein Potts drift `-2/86` | `eisenstein_steps_1_3_4_are_a2_3b2`, `a2_3b2_3_3_potts_kernel_N13_neg` (`FurtherBreakthroughs2026.lean`) | `CERT_VDW_HJ_DIRECT_BREAKTHROUGHS_2026.json` Gate 1 (`1,975,412` symmetry-reduced colorings + Kronecker big-int SOS) | **Tier 1** (N=13 drift) + **Tier 3** (finite upper bounds) |
| **Zero-Fourier `(4,2)` Binary Quadratic-Form Trilogy** | $W_{\{a^2+b^2\}}(4,2) \le 85{,}091$, $W_{\{a^2+2b^2\}}(4,2) \le 111{,}627$, $W_{\{a^2+3b^2\}}(4,2) \le 302{,}410$ | `sum2sq_4_2_upper_bound_85091`, `a2_2b2_4_2_upper_bound_111627`, `a2_3b2_4_2_upper_bound_302410` (`VdwHjDirectBreakthroughs2026.lean`) | Gate 3 (`v2`) | **Tier 1** (100% pure Lean) + **Tier 3** |
| **Exact Quadratic-Form `(3,2)` & Gallai Rainbow Thresholds** | $W_{\{a^2+b^2\}}(3,2) = 21 < 22 = N_{\mathrm{rain}}$, $W_{\{a^2+3b^2\}}(3,2) = N_{\mathrm{rain}} = 17$; 3-color LBs `181`, `87` | `sum2sq_gallai_gap_N21_witness` (`VdwHjDirectBreakthroughs2026.lean`) | 4 `.cnf`/`.drup` pairs (`W_sum2sq_3_2_eq_21`, `W_a2_3b2_3_2_eq_17`, `Rainbow_sum2sq_3_3_eq_22`, `Rainbow_a2_3b2_3_3_eq_17`) | **Tier 1** (`N=21` witness) + **Tier 3** |
| **1,770-Feature All-Oblique All-Order `(5,2)` Fiber Seal** | Every nonnegative kernel over all `1,770` slice-order $\lvert S \rvert \le 6$ oblique observables on the `6 × 5` polynomial fiber for $W_{\{a^2+b^2\}}(5,2)$ evaluates to $\ge +1/4{,}877$ on some 5-AP-free coloring | `five_ap_2d_fiber_all_oblique_order6_barrier_6x5` (`Round4Breakthroughs2026.lean`) | `CERT_VDW_HJ_DIRECT_BREAKTHROUGHS_2026.json` Gate 9 (`427`-coloring Farkas dual, $\sum p_s = 4{,}877$) | **Tier 1** (100% pure Lean) + **Tier 3** |
| **Auxiliary Parameter Check (Superseded)** | Exact rational Taylor check of Kim & Liu (`arXiv:2612.22375`) Cor. 4.5 ($3.628^k$) & Thm. 1.1 ($3.546^k$) | `kim_liu_cor4_5_exact_integer_cert` (`CrossTheoryBreakthroughs2026.lean`) | Gate 8 (`v1`) — superseded by full end-to-end `SimpleGraph` Lean formalization in [`ysmouhib/kim-liu-ramsey-lean4`](https://github.com/ysmouhib/kim-liu-ramsey-lean4) | **Tier 1** (rational check only) + **Tier 3** |

## 3. Historical Milestones & Superseded Rounds

Intermediate bounds preserved in the Lean modules for backward-compatible reproducibility (e.g., `GR_2_2_0_2_le_8`, the Round-3 `410`-feature fixed-slice `(5,2)` barrier, and the Round-3 `[14, 16]` finitary Hindman sandwich) are documented separately in [`docs/MILESTONES.md`](docs/MILESTONES.md).
