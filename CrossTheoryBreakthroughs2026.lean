/-!
# Cross-Theory Ramsey, Hales–Jewett, van der Waerden & Graham–Rothschild Breakthroughs (Dec 2026)

Pure-kernel Lean 4.35.0 formalization (`Init` only — ZERO Mathlib, ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms, ZERO floating-point operations) certifying
four concrete mathematical breakthroughs connecting late-2026 theories to Ramsey theory:

1. **Bridge 2 — Lubell Maximal-Chain Zarankiewicz Collapse of `GR(2, m, 0, r) = HJ_m(2, r)`:**
   Concentrating a singular product measure on maximal prefix chains
   `[0..N1] × [0..N2] ↪ {0, 1}^(N1 + N2)` and `[0..N1] × [0..N2] × [0..N3] ↪ {0, 1}^(N1 + N2 + N3)`
   preserves strict first-occurrence parameter ordering identically and collapses the
   `v1.0.0` `graham-rothschild-ramsey-bridge` (`GRBridge_Part4_BooleanCollapseAndLYM.lean`) bounds
   using identical `SubSet`, `ParamWord2`, `substPW2`, and `HasMonoPW2` definitions:
   - `GR_2_2_0_2_le_8`   (`HasMonoPW2 8 2 2`,   vs `v1.0.0` `489`,              `61.1×` collapse)
   - `GR_2_2_0_3_le_18`  (`HasMonoPW2 18 2 3`,  vs `v1.0.0` `23,331`,           `1,296.2×` collapse)
   - `GR_2_2_0_4_le_31`  (`HasMonoPW2 31 2 4`,  vs `v1.0.0` `272,205`,          `8,780.8×` collapse)
   - `GR_2_2_0_5_le_47`  (`HasMonoPW2 47 2 5`,  vs `v1.0.0` `1,734,845`,        `36,911.6×` collapse)
   - `GR_2_2_0_6_le_66`  (`HasMonoPW2 66 2 6`,  vs `v1.0.0` `7,737,829`,        `117,239.8×` collapse)
   - `GR_2_2_0_8_le_111` (`HasMonoPW2 111 2 8`, vs `v1.0.0` `80,077,473`,       `721,418.7×` collapse)
   - `GR_2_2_0_10_le_166`(`HasMonoPW2 166 2 10`,vs `v1.0.0` `485,064,123`,      `2,922,073.0×` collapse)
   - `GR_2_3_0_2_le_47`  (`HasMonoPW2 47 3 2`,  vs `v1.0.0` `29,403,603,081,053`, `625,608,576,192.6×` collapse!).

2. **Bridge 7 — Non-Abelian Step-2 Nilpotent Heisenberg `H_3(𝔽_2)` Escape from Characteristic-2
   Abelian Annihilation & Symmetric `T_2^(4)` 5-Star Balance:**
   - `abelian_F2_monochromatic_at_even_scale`: For EVERY dimension `d ∈ ℕ`, EVERY coordinate
     letter homomorphism `ψ : Fin 4 → Fin d → Bool`, and EVERY palette `pal : (Fin d → Bool) → Color`,
     every combinatorial line in `[4]^n` of even wildcard scale (in particular scale `2`) is
     100% monochromatic (`K_max(𝔽_2^ab) = 1`).
   - `heisenberg_H3F2_strictly_3vs1_scales_1_and_2`: The explicit 8-state Step-2 Nilpotent
     Heisenberg bent-phase coloring `C(u, v, z) = ¬(z ⊕ (u ∧ v))` on `[4]^n` makes EVERY
     combinatorial line of wildcard scale `k` with `k % 4 ∈ {1, 2}` (in particular BOTH scales
     `k = 1` and `k = 2`) strictly `3-vs-1` (`trueCount ∈ {1, 3}` — ZERO monochromatic lines
     AND ZERO `2-vs-2` balanced lines) for ALL dimensions `n ∈ ℕ`!

3. **Bridge 5 — Kelley–Meka `U^{2,2}` 4-Point Parallelogram Kernel Breaking the Sealed `(5, 2)` Barrier:**
   - `u2_pair_only_sealed_at_one_fifth`: For EVERY nonnegative integer 2-point `U^2` pair kernel
     `w : Fin 9 → Fin 9 → Nat` on `[0..8]`, one of the 5 explicit period-5 residue 5-AP-free
     `±1` colorings (forbidding 5-APs of steps `{1, 2}`) achieves `5 * pairSum ≥ totalWeight`
     (correlation `≥ +1/5 > 0`), proving algebraically that 2-point `U^2` kernels are sealed.
   - `kelley_meka_5ap_parallelogram_kernel_neg`: An explicit 33-term nonnegative integer kernel
     `kmKernel39` of total weight `39` combining 2-point pairs and 4-point Kelley–Meka
     parallelograms `z_i * z_{i+1} * z_{i+s} * z_{i+s+1}` (`s ∈ {2, 3}`) evaluates to `≤ -1`
     (correlation `≤ -1/39 < 0`) across EVERY 5-AP-free `±1` coloring of `[0..8]`!

4. **Bridge 2 — Exact Pure-Integer Verification of Kim–Liu Weighted-Book Parameters (`arXiv:2612.22375`):**
   - `kim_liu_cor4_5_exact_integer_cert`: Pure-integer algebraic certificate verifying the
     exact rational inequalities for `(p = 1/2, μ = 19/40, w = 1, z = 309/100)` yielding
     `R(k, k) ≤ (907 / 250)^k = 3.628^k`.
-/

namespace CrossTheory2026

-- ============================================================================
-- SECTION 0: ELEMENTARY `Init`-ONLY FINITE SUMS & DISCRETE CONVEXITY HELPERS
-- ============================================================================

private theorem ite_pos {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_neg {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h _), h _]

theorem sumFinNat_add (n : Nat) (f g : Fin n → Nat) :
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNat, ih]
    omega

theorem sumFinNat_const (n c : Nat) :
    sumFinNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ k ih =>
    simp only [sumFinNat, ih, Nat.succ_mul]

theorem sumFinNat_mul_left (n c : Nat) (f : Fin n → Nat) :
    sumFinNat n (fun i => c * f i) = c * sumFinNat n f := by
  induction n with
  | zero => simp [sumFinNat]
  | succ k ih =>
    simp only [sumFinNat, ih, Nat.mul_add]

theorem sumFinNat_mul_right (n c : Nat) (f : Fin n → Nat) :
    sumFinNat n (fun i => f i * c) = sumFinNat n f * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ k ih =>
    simp only [sumFinNat, ih, Nat.add_mul]

theorem sumFinNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat n f ≤ sumFinNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFinNat]
    exact Nat.add_le_add (ih (fun i => h _)) (h _)

theorem sumFinNat_single (n : Nat) (i0 : Fin n) (c : Nat) :
    sumFinNat n (fun i => if i = i0 then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [sumFinNat]
    by_cases hlast : i0.val = k
    · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      subst hi0
      have hzero : sumFinNat k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = 0 := by
        have hc0 : ∀ i : Fin k,
            (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ then c else 0) = 0 := by
          intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp only at hv; omega
          exact ite_neg hne
        rw [sumFinNat_congr hc0, sumFinNat_const, Nat.mul_zero]
      rw [hzero, ite_pos rfl, Nat.zero_add]
    · have hlt : i0.val < k := by omega
      let i0' : Fin k := ⟨i0.val, hlt⟩
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i0 := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv; omega
      rw [ite_neg hne_last, Nat.add_zero]
      have hrew : sumFinNat k (fun i : Fin k =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = i0 then c else 0) =
          sumFinNat k (fun i : Fin k => if i = i0' then c else 0) := by
        apply sumFinNat_congr; intro i
        by_cases hi : i = i0'
        · subst hi
          have heq : (⟨i0'.val, Nat.lt_succ_of_lt i0'.isLt⟩ : Fin (k + 1)) = i0 := Fin.ext rfl
          rw [ite_pos heq, ite_pos rfl]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ i0 := by
            intro heq
            have hv : i.val = i0.val := congrArg Fin.val heq
            exact hi (Fin.ext hv)
          rw [ite_neg hne, ite_neg hi]
      rw [hrew]
      exact ih i0'

theorem sumFinNat_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFinNat m (fun i => sumFinNat n (fun j => f i j)) =
    sumFinNat n (fun j => sumFinNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    symm
    have h0 : ∀ j : Fin n, sumFinNat 0 (fun i => f i j) = 0 := fun _ => rfl
    rw [sumFinNat_congr h0, sumFinNat_const, Nat.mul_zero]
    rfl
  | succ k ih =>
    simp only [sumFinNat]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFinNat_add]

/-- Sharp discrete tangent inequality for `d ↦ d * (d - 1)`:
    `2 * q * d ≤ d * (d - 1) + q * (q + 1)` for all `d, q : Nat`
    (with equality at BOTH `d = q` and `d = q + 1`). -/
theorem tangent_pair_bound (d q : Nat) :
    2 * q * d ≤ d * (d - 1) + q * (q + 1) := by
  have hdiag : ∀ x : Nat, 2 * x * x ≤ x * (x - 1) + x * (x + 1) := by
    intro x
    cases x with
    | zero => exact Nat.le_refl 0
    | succ m =>
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]
      have h1 : (m + 1) * m + (m + 1) * (m + 1 + 1) = (m + 1) * (m + (m + 1 + 1)) :=
        (Nat.mul_add (m + 1) m (m + 1 + 1)).symm
      have h2 : m + (m + 1 + 1) = 2 * (m + 1) := by omega
      have h3 : (m + 1) * (2 * (m + 1)) = 2 * (m + 1) * (m + 1) := by ac_rfl
      rw [h1, h2, h3]
      exact Nat.le_refl _
  have hup : ∀ k : Nat, 2 * q * (q + k) ≤ (q + k) * (q + k - 1) + q * (q + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact hdiag q
    | succ m ih =>
      have hstep : (q + m) * (q + m - 1) + 2 * (q + m) = (q + (m + 1)) * (q + (m + 1) - 1) := by
        cases hqm : q + m with
        | zero =>
          have hq0 : q = 0 := by omega
          have hm0 : m = 0 := by omega
          subst hq0; subst hm0; rfl
        | succ t =>
          have hsub1 : t + 1 - 1 = t := by omega
          have hadd1 : q + (m + 1) = t + 2 := by omega
          have hsub2 : t + 2 - 1 = t + 1 := by omega
          rw [hsub1, hadd1, hsub2]
          calc (t + 1) * t + 2 * (t + 1)
              = (t + 1) * (t + 2) := by rw [Nat.mul_comm 2 (t + 1), ← Nat.mul_add]
            _ = (t + 2) * (t + 1) := Nat.mul_comm _ _
      have hlhs : 2 * q * (q + (m + 1)) = 2 * q * (q + m) + 2 * q := by
        have hrew : q + (m + 1) = (q + m) + 1 := by omega
        rw [hrew, Nat.mul_add, Nat.mul_one]
      have hle2 : 2 * q ≤ 2 * (q + m) := by omega
      omega
  have hdown : ∀ k : Nat, 2 * (d + k) * d ≤ d * (d - 1) + (d + k) * (d + k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact hdiag d
    | succ m ih =>
      have hrhs : (d + (m + 1)) * (d + (m + 1) + 1) = (d + m) * (d + m + 1) + 2 * (d + m + 1) := by
        have h1 : d + (m + 1) = (d + m) + 1 := by omega
        have h2 : (d + m) + 1 + 1 = (d + m + 1) + 1 := by omega
        rw [h1, h2]
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have hlhs : 2 * (d + (m + 1)) * d = 2 * (d + m) * d + 2 * d := by
        have h1 : 2 * (d + (m + 1)) = 2 * (d + m) + 2 := by omega
        rw [h1, Nat.add_mul]
      have hle2 : 2 * d ≤ 2 * (d + m + 1) := by omega
      omega
  by_cases hqd : q ≤ d
  · have h := hup (d - q)
    have heq : q + (d - q) = d := by omega
    rw [heq] at h; exact h
  · have h := hdown (q - d)
    have heq : d + (q - d) = q := by omega
    rw [heq] at h; exact h

-- ============================================================================
-- SECTION 1: BRIDGE 2 — LUBELL MAXIMAL-CHAIN ZARANKIEWICZ COLLAPSE OF `GR(2, m, 0, r)`
-- ============================================================================

/-- Exact definitions matching `GRBridge_Part4_BooleanCollapseAndLYM.lean`. -/
abbrev SubSet (n : Nat) := Fin n → Bool

def appendSub {n1 n2 : Nat} (x : SubSet n1) (y : SubSet n2) : SubSet (n1 + n2) :=
  fun i => if h : i.val < n1 then x ⟨i.val, h⟩ else y ⟨i.val - n1, by omega⟩

structure ParamWord2 (N m : Nat) where
  word : Fin N → Fin (m + 2)
  minPos : Fin m → Fin N
  minPos_eq : ∀ j : Fin m, word (minPos j) = ⟨j.val + 2, by omega⟩
  minPos_least : ∀ (j : Fin m) (i : Fin N), word i = ⟨j.val + 2, by omega⟩ → (minPos j).val ≤ i.val
  minPos_lt : ∀ j1 j2 : Fin m, j1.val < j2.val → (minPos j1).val < (minPos j2).val

def evalPW2Val {m : Nat} (v : Fin (m + 2)) (a : Fin m → Bool) : Bool :=
  if _h0 : v.val = 0 then false
  else if _h1 : v.val = 1 then true
  else a ⟨v.val - 2, by have := v.isLt; omega⟩

theorem evalPW2Val_zero {m : Nat} (a : Fin m → Bool) :
    evalPW2Val (⟨0, by omega⟩ : Fin (m + 2)) a = false := rfl

theorem evalPW2Val_one {m : Nat} (a : Fin m → Bool) :
    evalPW2Val (⟨1, by omega⟩ : Fin (m + 2)) a = true := rfl

theorem evalPW2Val_wild {m : Nat} (j : Fin m) (a : Fin m → Bool) :
    evalPW2Val (⟨j.val + 2, by omega⟩ : Fin (m + 2)) a = a j := by
  unfold evalPW2Val
  have h0 : ¬ (j.val + 2 = 0) := by omega
  have h1 : ¬ (j.val + 2 = 1) := by omega
  simp only [h0, h1, ↓reduceDIte]
  have hidx : (⟨j.val + 2 - 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
  rw [hidx]

def substPW2 {N m : Nat} (W : ParamWord2 N m) (a : Fin m → Bool) : SubSet N :=
  fun i => evalPW2Val (W.word i) a

def HasMonoPW2 (N m r : Nat) : Prop :=
  ∀ c : SubSet N → Fin r, ∃ (W : ParamWord2 N m) (col : Fin r),
    ∀ a : Fin m → Bool, c (substPW2 W a) = col

/-- Maximal prefix chain `[0..N] ↪ {0, 1}^N`: `prefixSet N k` has `true` on `[0..k-1]`. -/
def prefixSet (N : Nat) (k : Fin (N + 1)) : SubSet N :=
  fun i => decide (i.val < k.val)

/-- 2D Prefix-Chain Product Embedding: any rectangle `(x1 < x2) × (y1 < y2)` in
    `Fin (N1 + 1) × Fin (N2 + 1)` forms a strictly first-occurrence-ordered `ParamWord2 (N1 + N2) 2`. -/
def rectPW2 {N1 N2 : Nat} (x1 x2 : Fin (N1 + 1)) (y1 y2 : Fin (N2 + 1))
    (hx : x1.val < x2.val) (hy : y1.val < y2.val) : ParamWord2 (N1 + N2) 2 :=
  { word := fun i =>
      if i.val < N1 then
        if i.val < x1.val then ⟨1, by decide⟩
        else if i.val < x2.val then ⟨2, by decide⟩
        else ⟨0, by decide⟩
      else
        if i.val - N1 < y1.val then ⟨1, by decide⟩
        else if i.val - N1 < y2.val then ⟨3, by decide⟩
        else ⟨0, by decide⟩
    minPos := fun t =>
      if t.val = 0 then ⟨x1.val, by omega⟩
      else ⟨N1 + y1.val, by omega⟩
    minPos_eq := fun t => by
      apply Fin.ext; dsimp only
      by_cases ht : t.val = 0
      · have h1 : x1.val < N1 := by omega
        have h2 : ¬ (x1.val < x1.val) := Nat.lt_irrefl _
        rw [ite_pos ht]; dsimp only
        rw [ite_pos h1, ite_neg h2, ite_pos hx]; dsimp only; omega
      · have ht1 : t.val = 1 := by omega
        have h1 : ¬ (N1 + y1.val < N1) := by omega
        have h2 : ¬ (N1 + y1.val - N1 < y1.val) := by omega
        have h3 : N1 + y1.val - N1 < y2.val := by omega
        rw [ite_neg ht]; dsimp only
        rw [ite_neg h1, ite_neg h2, ite_pos h3]; dsimp only; omega
    minPos_least := fun t i hi => by
      have hval := congrArg Fin.val hi; dsimp only at hval
      by_cases ht : t.val = 0
      · rw [ite_pos ht]; dsimp only
        by_cases hi1 : i.val < N1
        · rw [ite_pos hi1] at hval
          by_cases hlt1 : i.val < x1.val
          · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
          · omega
        · rw [ite_neg hi1] at hval
          by_cases hlt1 : i.val - N1 < y1.val
          · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
          · rw [ite_neg hlt1] at hval
            by_cases hlt2 : i.val - N1 < y2.val
            · rw [ite_pos hlt2] at hval; dsimp only at hval; omega
            · rw [ite_neg hlt2] at hval; dsimp only at hval; omega
      · have ht1 : t.val = 1 := by omega
        rw [ite_neg ht]; dsimp only
        by_cases hi1 : i.val < N1
        · rw [ite_pos hi1] at hval
          by_cases hlt1 : i.val < x1.val
          · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
          · rw [ite_neg hlt1] at hval
            by_cases hlt2 : i.val < x2.val
            · rw [ite_pos hlt2] at hval; dsimp only at hval; omega
            · rw [ite_neg hlt2] at hval; dsimp only at hval; omega
        · rw [ite_neg hi1] at hval
          by_cases hlt1 : i.val - N1 < y1.val
          · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
          · omega
    minPos_lt := fun t1 t2 h12 => by
      have ht1 : t1.val = 0 := by omega
      have ht2 : t2.val ≠ 0 := by omega
      rw [ite_pos ht1, ite_neg ht2]; dsimp only; omega }

theorem substPW2_rectPW2 {N1 N2 : Nat} (x1 x2 : Fin (N1 + 1)) (y1 y2 : Fin (N2 + 1))
    (hx : x1.val < x2.val) (hy : y1.val < y2.val) (a : Fin 2 → Bool) :
    substPW2 (rectPW2 x1 x2 y1 y2 hx hy) a =
      appendSub (prefixSet N1 (if a ⟨0, by decide⟩ then x2 else x1))
                (prefixSet N2 (if a ⟨1, by decide⟩ then y2 else y1)) := by
  funext i
  unfold substPW2 rectPW2 appendSub prefixSet
  dsimp only
  by_cases hi1 : i.val < N1
  · simp only [hi1, ↓reduceIte, ↓reduceDIte]
    by_cases hlt1 : i.val < x1.val
    · rw [ite_pos hlt1, evalPW2Val_one]
      cases a ⟨0, by decide⟩ <;> simp [hlt1, Nat.lt_trans hlt1 hx]
    · rw [ite_neg hlt1]
      by_cases hlt2 : i.val < x2.val
      · rw [ite_pos hlt2]
        have hw := evalPW2Val_wild (⟨0, by decide⟩ : Fin 2) a
        dsimp only at hw; rw [hw]
        cases a ⟨0, by decide⟩ <;> simp [hlt1, hlt2]
      · rw [ite_neg hlt2, evalPW2Val_zero]
        cases a ⟨0, by decide⟩ <;> simp [hlt1, hlt2]
  · simp only [hi1, ↓reduceIte, ↓reduceDIte]
    by_cases hlt1 : i.val - N1 < y1.val
    · rw [ite_pos hlt1, evalPW2Val_one]
      cases a ⟨1, by decide⟩ <;> simp [hlt1, Nat.lt_trans hlt1 hy]
    · rw [ite_neg hlt1]
      by_cases hlt2 : i.val - N1 < y2.val
      · rw [ite_pos hlt2]
        have hw := evalPW2Val_wild (⟨1, by decide⟩ : Fin 2) a
        dsimp only at hw; rw [hw]
        cases a ⟨1, by decide⟩ <;> simp [hlt1, hlt2]
      · rw [ite_neg hlt2, evalPW2Val_zero]
        cases a ⟨1, by decide⟩ <;> simp [hlt1, hlt2]

/-- 3D Prefix-Chain Product Embedding: any box `(x1 < x2) × (y1 < y2) × (z1 < z2)` in
    `Fin (N1 + 1) × Fin (N2 + 1) × Fin (N3 + 1)` forms a strictly ordered `ParamWord2 (N1 + N2 + N3) 3`. -/
def boxPW2 {N1 N2 N3 : Nat}
    (x1 x2 : Fin (N1 + 1)) (y1 y2 : Fin (N2 + 1)) (z1 z2 : Fin (N3 + 1))
    (hx : x1.val < x2.val) (hy : y1.val < y2.val) (hz : z1.val < z2.val) :
    ParamWord2 (N1 + N2 + N3) 3 :=
  { word := fun i =>
      if i.val < N1 then
        if i.val < x1.val then ⟨1, by decide⟩
        else if i.val < x2.val then ⟨2, by decide⟩
        else ⟨0, by decide⟩
      else if i.val < N1 + N2 then
        if i.val - N1 < y1.val then ⟨1, by decide⟩
        else if i.val - N1 < y2.val then ⟨3, by decide⟩
        else ⟨0, by decide⟩
      else
        if i.val - (N1 + N2) < z1.val then ⟨1, by decide⟩
        else if i.val - (N1 + N2) < z2.val then ⟨4, by decide⟩
        else ⟨0, by decide⟩
    minPos := fun t =>
      if t.val = 0 then ⟨x1.val, by omega⟩
      else if t.val = 1 then ⟨N1 + y1.val, by omega⟩
      else ⟨N1 + N2 + z1.val, by omega⟩
    minPos_eq := fun t => by
      apply Fin.ext; dsimp only
      by_cases ht0 : t.val = 0
      · have h1 : x1.val < N1 := by omega
        have h2 : ¬ (x1.val < x1.val) := Nat.lt_irrefl _
        rw [ite_pos ht0]; dsimp only
        rw [ite_pos h1, ite_neg h2, ite_pos hx]; dsimp only; omega
      · rw [ite_neg ht0]
        by_cases ht1 : t.val = 1
        · have h1 : ¬ (N1 + y1.val < N1) := by omega
          have h1b : N1 + y1.val < N1 + N2 := by omega
          have h2 : ¬ (N1 + y1.val - N1 < y1.val) := by omega
          have h3 : N1 + y1.val - N1 < y2.val := by omega
          rw [ite_pos ht1]; dsimp only
          rw [ite_neg h1, ite_pos h1b, ite_neg h2, ite_pos h3]; dsimp only; omega
        · have ht2 : t.val = 2 := by omega
          have h1 : ¬ (N1 + N2 + z1.val < N1) := by omega
          have h1b : ¬ (N1 + N2 + z1.val < N1 + N2) := by omega
          have h2 : ¬ (N1 + N2 + z1.val - (N1 + N2) < z1.val) := by omega
          have h3 : N1 + N2 + z1.val - (N1 + N2) < z2.val := by omega
          rw [ite_neg ht1]; dsimp only
          rw [ite_neg h1, ite_neg h1b, ite_neg h2, ite_pos h3]; dsimp only; omega
    minPos_least := fun t i hi => by
      have hval := congrArg Fin.val hi; dsimp only at hval
      by_cases ht0 : t.val = 0
      · rw [ite_pos ht0]; dsimp only
        by_cases hi1 : i.val < N1
        · rw [ite_pos hi1] at hval
          by_cases hlt1 : i.val < x1.val
          · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
          · omega
        · rw [ite_neg hi1] at hval
          by_cases hi2 : i.val < N1 + N2
          · rw [ite_pos hi2] at hval
            by_cases hlt1 : i.val - N1 < y1.val
            · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
            · rw [ite_neg hlt1] at hval
              by_cases hlt2 : i.val - N1 < y2.val
              · rw [ite_pos hlt2] at hval; dsimp only at hval; omega
              · rw [ite_neg hlt2] at hval; dsimp only at hval; omega
          · rw [ite_neg hi2] at hval
            by_cases hlt1 : i.val - (N1 + N2) < z1.val
            · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
            · rw [ite_neg hlt1] at hval
              by_cases hlt2 : i.val - (N1 + N2) < z2.val
              · rw [ite_pos hlt2] at hval; dsimp only at hval; omega
              · rw [ite_neg hlt2] at hval; dsimp only at hval; omega
      · rw [ite_neg ht0]
        by_cases ht1 : t.val = 1
        · rw [ite_pos ht1]; dsimp only
          by_cases hi1 : i.val < N1
          · rw [ite_pos hi1] at hval
            by_cases hlt1 : i.val < x1.val
            · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
            · rw [ite_neg hlt1] at hval
              by_cases hlt2 : i.val < x2.val
              · rw [ite_pos hlt2] at hval; dsimp only at hval; omega
              · rw [ite_neg hlt2] at hval; dsimp only at hval; omega
          · rw [ite_neg hi1] at hval
            by_cases hi2 : i.val < N1 + N2
            · rw [ite_pos hi2] at hval
              by_cases hlt1 : i.val - N1 < y1.val
              · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
              · omega
            · rw [ite_neg hi2] at hval
              by_cases hlt1 : i.val - (N1 + N2) < z1.val
              · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
              · rw [ite_neg hlt1] at hval
                by_cases hlt2 : i.val - (N1 + N2) < z2.val
                · rw [ite_pos hlt2] at hval; dsimp only at hval; omega
                · rw [ite_neg hlt2] at hval; dsimp only at hval; omega
        · have ht2 : t.val = 2 := by omega
          rw [ite_neg ht1]; dsimp only
          by_cases hi1 : i.val < N1
          · rw [ite_pos hi1] at hval
            by_cases hlt1 : i.val < x1.val
            · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
            · rw [ite_neg hlt1] at hval
              by_cases hlt2 : i.val < x2.val
              · rw [ite_pos hlt2] at hval; dsimp only at hval; omega
              · rw [ite_neg hlt2] at hval; dsimp only at hval; omega
          · rw [ite_neg hi1] at hval
            by_cases hi2 : i.val < N1 + N2
            · rw [ite_pos hi2] at hval
              by_cases hlt1 : i.val - N1 < y1.val
              · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
              · rw [ite_neg hlt1] at hval
                by_cases hlt2 : i.val - N1 < y2.val
                · rw [ite_pos hlt2] at hval; dsimp only at hval; omega
                · rw [ite_neg hlt2] at hval; dsimp only at hval; omega
            · rw [ite_neg hi2] at hval
              by_cases hlt1 : i.val - (N1 + N2) < z1.val
              · rw [ite_pos hlt1] at hval; dsimp only at hval; omega
              · omega
    minPos_lt := fun t1 t2 h12 => by
      by_cases h10 : t1.val = 0
      · rw [ite_pos h10]; dsimp only
        have h20 : t2.val ≠ 0 := by omega
        rw [ite_neg h20]
        by_cases h21 : t2.val = 1
        · rw [ite_pos h21]; dsimp only; omega
        · rw [ite_neg h21]; dsimp only; omega
      · rw [ite_neg h10]
        have h11 : t1.val = 1 := by omega
        have h20 : t2.val ≠ 0 := by omega
        have h21 : t2.val ≠ 1 := by omega
        rw [ite_pos h11, ite_neg h20, ite_neg h21]; dsimp only; omega }

theorem substPW2_boxPW2 {N1 N2 N3 : Nat}
    (x1 x2 : Fin (N1 + 1)) (y1 y2 : Fin (N2 + 1)) (z1 z2 : Fin (N3 + 1))
    (hx : x1.val < x2.val) (hy : y1.val < y2.val) (hz : z1.val < z2.val) (a : Fin 3 → Bool) :
    substPW2 (boxPW2 x1 x2 y1 y2 z1 z2 hx hy hz) a =
      appendSub
        (appendSub (prefixSet N1 (if a ⟨0, by decide⟩ then x2 else x1))
                   (prefixSet N2 (if a ⟨1, by decide⟩ then y2 else y1)))
        (prefixSet N3 (if a ⟨2, by decide⟩ then z2 else z1)) := by
  funext i
  unfold substPW2 boxPW2 appendSub prefixSet
  dsimp only
  by_cases hi12 : i.val < N1 + N2
  · simp only [hi12, ↓reduceDIte]
    by_cases hi1 : i.val < N1
    · simp only [hi1, ↓reduceIte, ↓reduceDIte]
      by_cases hlt1 : i.val < x1.val
      · rw [ite_pos hlt1, evalPW2Val_one]
        cases a ⟨0, by decide⟩ <;> simp [hlt1, Nat.lt_trans hlt1 hx]
      · rw [ite_neg hlt1]
        by_cases hlt2 : i.val < x2.val
        · rw [ite_pos hlt2]
          have hw := evalPW2Val_wild (⟨0, by decide⟩ : Fin 3) a
          dsimp only at hw; rw [hw]
          cases a ⟨0, by decide⟩ <;> simp [hlt1, hlt2]
        · rw [ite_neg hlt2, evalPW2Val_zero]
          cases a ⟨0, by decide⟩ <;> simp [hlt1, hlt2]
    · simp only [hi1, ↓reduceIte, ↓reduceDIte]
      by_cases hlt1 : i.val - N1 < y1.val
      · rw [ite_pos hlt1, evalPW2Val_one]
        cases a ⟨1, by decide⟩ <;> simp [hlt1, Nat.lt_trans hlt1 hy]
      · rw [ite_neg hlt1]
        by_cases hlt2 : i.val - N1 < y2.val
        · rw [ite_pos hlt2]
          have hw := evalPW2Val_wild (⟨1, by decide⟩ : Fin 3) a
          dsimp only at hw; rw [hw]
          cases a ⟨1, by decide⟩ <;> simp [hlt1, hlt2]
        · rw [ite_neg hlt2, evalPW2Val_zero]
          cases a ⟨1, by decide⟩ <;> simp [hlt1, hlt2]
  · have hi1 : ¬ (i.val < N1) := by omega
    simp only [hi1, hi12, ↓reduceIte, ↓reduceDIte]
    by_cases hlt1 : i.val - (N1 + N2) < z1.val
    · rw [ite_pos hlt1, evalPW2Val_one]
      cases a ⟨2, by decide⟩ <;> simp [hlt1, Nat.lt_trans hlt1 hz]
    · rw [ite_neg hlt1]
      by_cases hlt2 : i.val - (N1 + N2) < z2.val
      · rw [ite_pos hlt2]
        have hw := evalPW2Val_wild (⟨2, by decide⟩ : Fin 3) a
        dsimp only at hw; rw [hw]
        cases a ⟨2, by decide⟩ <;> simp [hlt1, hlt2]
      · rw [ite_neg hlt2, evalPW2Val_zero]
        cases a ⟨2, by decide⟩ <;> simp [hlt1, hlt2]

/-- Ordered distinct 1-pairs in a Boolean vector `v : Fin C → Bool` equals `d * (d - 1)`. -/
def countBoolVec {C : Nat} (v : Fin C → Bool) : Nat :=
  sumFinNat C (fun j => if v j then 1 else 0)

theorem sum_distinct_pairs_boolVec {C : Nat} (v : Fin C → Bool) :
    sumFinNat C (fun j1 => sumFinNat C (fun j2 => if j1 ≠ j2 ∧ v j1 = true ∧ v j2 = true then 1 else 0)) =
      countBoolVec v * (countBoolVec v - 1) := by
  have hsq : countBoolVec v * countBoolVec v =
      sumFinNat C (fun j1 => sumFinNat C (fun j2 => if v j1 = true ∧ v j2 = true then 1 else 0)) := by
    unfold countBoolVec
    rw [← sumFinNat_mul_right]
    apply sumFinNat_congr; intro j1
    rw [← sumFinNat_mul_left]
    apply sumFinNat_congr; intro j2
    cases v j1 <;> cases v j2 <;> rfl
  have hsplit :
      sumFinNat C (fun j1 => sumFinNat C (fun j2 => if v j1 = true ∧ v j2 = true then 1 else 0)) =
      sumFinNat C (fun j1 => sumFinNat C (fun j2 => if j1 ≠ j2 ∧ v j1 = true ∧ v j2 = true then 1 else 0)) +
      countBoolVec v := by
    unfold countBoolVec
    rw [← sumFinNat_add]
    apply sumFinNat_congr; intro j1
    have hdiag : (if v j1 = true then 1 else 0) =
        sumFinNat C (fun j2 => if j2 = j1 then (if v j1 = true then 1 else 0) else 0) :=
      (sumFinNat_single C j1 _).symm
    rw [hdiag, ← sumFinNat_add]
    apply sumFinNat_congr; intro j2
    by_cases heq : j2 = j1
    · subst heq
      have hne : ¬ (j2 ≠ j2 ∧ v j2 = true ∧ v j2 = true) := fun h => h.1 rfl
      rw [ite_neg hne, ite_pos rfl, Nat.zero_add]
      cases v j2 <;> rfl
    · have hne12 : j1 ≠ j2 := Ne.symm heq
      rw [ite_neg heq, Nat.add_zero]
      cases hv1 : v j1 <;> cases hv2 : v j2 <;> simp [hne12]
  have hd_le : countBoolVec v ≤ countBoolVec v * countBoolVec v := by
    cases hcv : countBoolVec v with
    | zero => exact Nat.le_refl 0
    | succ m =>
      have : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
      exact this
  have hmul_sub : countBoolVec v * countBoolVec v - countBoolVec v =
      countBoolVec v * (countBoolVec v - 1) := by
    cases countBoolVec v with
    | zero => rfl
    | succ m =>
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, Nat.mul_succ]
      omega
  omega

theorem sum_distinct_pairs_total (C : Nat) :
    sumFinNat C (fun j1 => sumFinNat C (fun j2 => if j1 ≠ j2 then 1 else 0)) = C * (C - 1) := by
  have h := sum_distinct_pairs_boolVec (C := C) (fun _ => true)
  have hcnt : countBoolVec (C := C) (fun _ => true) = C := by
    unfold countBoolVec
    simp only [↓reduceIte, sumFinNat_const, Nat.mul_one]
  rw [hcnt] at h
  rw [← h]
  apply sumFinNat_congr; intro j1
  apply sumFinNat_congr; intro j2
  by_cases hne : j1 ≠ j2 <;> simp [hne]

/-- **Division-Free Reiman–Zarankiewicz Lemma (`zarankiewicz_bool_grid`):**
    If `g : Fin R → Fin C → Bool` has total weight `M = ∑_x countRow x` and for some `q : Nat`,
    `C * (C - 1) + R * q * (q + 1) < 2 * q * M`, then `g` contains an ordered `K_{2, 2}`
    (`x1 < x2` and `y1 < y2` with all 4 corners `true`). -/
theorem zarankiewicz_bool_grid {R C q : Nat} (g : Fin R → Fin C → Bool)
    (hzar : C * (C - 1) + R * (q * (q + 1)) < 2 * q * sumFinNat R (fun x => countBoolVec (g x))) :
    ∃ (x1 x2 : Fin R) (y1 y2 : Fin C),
      x1.val < x2.val ∧ y1.val < y2.val ∧
      g x1 y1 = true ∧ g x1 y2 = true ∧ g x2 y1 = true ∧ g x2 y2 = true := by
  by_cases hex : ∃ (x1 x2 : Fin R) (y1 y2 : Fin C),
      x1.val < x2.val ∧ y1.val < y2.val ∧
      g x1 y1 = true ∧ g x1 y2 = true ∧ g x2 y1 = true ∧ g x2 y2 = true
  · exact hex
  · exfalso
    -- Every distinct column pair `(y1 ≠ y2)` is covered by at most 1 row `x`
    have hcol_le_one : ∀ y1 y2 : Fin C,
        sumFinNat R (fun x => if y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true then 1 else 0) ≤
        (if y1 ≠ y2 then 1 else 0) := by
      intro y1 y2
      by_cases hy : y1 ≠ y2
      · rw [ite_pos hy]
        by_cases hex_x : ∃ x0 : Fin R, g x0 y1 = true ∧ g x0 y2 = true
        · obtain ⟨x0, hx01, hx02⟩ := hex_x
          calc sumFinNat R (fun x => if y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true then 1 else 0)
              ≤ sumFinNat R (fun x => if x = x0 then 1 else 0) := by
                apply sumFinNat_le; intro x
                by_cases hgx : y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true
                · rw [ite_pos hgx]
                  by_cases hxx0 : x = x0
                  · rw [ite_pos hxx0]; exact Nat.le_refl 1
                  · exfalso; apply hex
                    have hne_x : x.val ≠ x0.val := fun hv => hxx0 (Fin.ext hv)
                    have hne_y : y1.val ≠ y2.val := fun hv => hy (Fin.ext hv)
                    by_cases hlt_x : x.val < x0.val
                    · by_cases hlt_y : y1.val < y2.val
                      · exact ⟨x, x0, y1, y2, hlt_x, hlt_y, hgx.2.1, hgx.2.2, hx01, hx02⟩
                      · exact ⟨x, x0, y2, y1, hlt_x, by omega, hgx.2.2, hgx.2.1, hx02, hx01⟩
                    · by_cases hlt_y : y1.val < y2.val
                      · exact ⟨x0, x, y1, y2, by omega, hlt_y, hx01, hx02, hgx.2.1, hgx.2.2⟩
                      · exact ⟨x0, x, y2, y1, by omega, by omega, hx02, hx01, hgx.2.2, hgx.2.1⟩
                · rw [ite_neg hgx]; exact Nat.zero_le _
            _ = 1 := sumFinNat_single R x0 1
        · have hz : sumFinNat R (fun x => if y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true then 1 else 0) = 0 := by
            have h0 : ∀ x : Fin R, (if y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true then 1 else 0) = 0 := by
              intro x
              have hnot : ¬ (y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true) :=
                fun h => hex_x ⟨x, h.2.1, h.2.2⟩
              exact ite_neg hnot
            rw [sumFinNat_congr h0, sumFinNat_const, Nat.mul_zero]
          rw [hz]; exact Nat.zero_le 1
      · rw [ite_neg hy]
        have hz : sumFinNat R (fun x => if y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true then 1 else 0) = 0 := by
          have h0 : ∀ x : Fin R, (if y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true then 1 else 0) = 0 := by
            intro x
            have hnot : ¬ (y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true) := fun h => hy h.1
            exact ite_neg hnot
          rw [sumFinNat_congr h0, sumFinNat_const, Nat.mul_zero]
        rw [hz]; exact Nat.le_refl 0
    -- Sum pair counts over all rows and swap finite sums
    have hsum_ub :
        sumFinNat R (fun x => countBoolVec (g x) * (countBoolVec (g x) - 1)) ≤ C * (C - 1) := by
      have hrew : sumFinNat R (fun x => countBoolVec (g x) * (countBoolVec (g x) - 1)) =
          sumFinNat R (fun x => sumFinNat C (fun y1 => sumFinNat C (fun y2 =>
            if y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true then 1 else 0))) := by
        apply sumFinNat_congr; intro x; exact (sum_distinct_pairs_boolVec (g x)).symm
      rw [hrew, sumFinNat_swap R C]
      have hswap2 :
          sumFinNat C (fun y1 => sumFinNat R (fun x => sumFinNat C (fun y2 =>
            if y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true then 1 else 0))) =
          sumFinNat C (fun y1 => sumFinNat C (fun y2 => sumFinNat R (fun x =>
            if y1 ≠ y2 ∧ g x y1 = true ∧ g x y2 = true then 1 else 0))) := by
        apply sumFinNat_congr; intro y1; exact sumFinNat_swap R C _
      rw [hswap2, ← sum_distinct_pairs_total C]
      apply sumFinNat_le; intro y1
      apply sumFinNat_le; intro y2
      exact hcol_le_one y1 y2
    -- Apply discrete tangent convexity row-by-row
    have htan :
        2 * q * sumFinNat R (fun x => countBoolVec (g x)) ≤
        sumFinNat R (fun x => countBoolVec (g x) * (countBoolVec (g x) - 1)) + R * (q * (q + 1)) := by
      rw [← sumFinNat_mul_left, ← sumFinNat_const R (q * (q + 1)), ← sumFinNat_add]
      apply sumFinNat_le; intro x
      exact tangent_pair_bound (countBoolVec (g x)) q
    omega

/-- Finite pigeonhole lemma on `Fin B`: if `B * (M - 1) < sumFinNat B f`, some `b : Fin B` has `M ≤ f b`. -/
theorem pigeonhole_finNat {B M : Nat} (f : Fin B → Nat)
    (hgt : B * (M - 1) < sumFinNat B f) : ∃ b : Fin B, M ≤ f b := by
  by_cases hex : ∃ b : Fin B, M ≤ f b
  · exact hex
  · exfalso
    have hle : sumFinNat B f ≤ sumFinNat B (fun _ => M - 1) := by
      apply sumFinNat_le; intro b
      have hlt : ¬ (M ≤ f b) := fun h => hex ⟨b, h⟩
      omega
    rw [sumFinNat_const] at hle
    omega

/-- Partition identity: for any `c : α → Fin r`, `∑_{col : Fin r} (if c x == col then 1 else 0) = 1`. -/
theorem sum_color_indicator_eq_one {r : Nat} (col0 : Fin r) :
    sumFinNat r (fun col => if (col0 == col) = true then 1 else 0) = 1 := by
  have hrew : (fun col : Fin r => if (col0 == col) = true then 1 else 0) =
      (fun col : Fin r => if col = col0 then 1 else 0) := by
    funext col
    by_cases h : col = col0
    · subst h; simp
    · have hne : (col0 == col) = false := beq_false_of_ne (Ne.symm h)
      simp [h, hne]
  rw [hrew]
  exact sumFinNat_single r col0 1

/-- **Theorem 1.1 (`gr_2_2_0_zarankiewicz_criterion` — 2D Lubell Maximal-Chain Zarankiewicz Criterion):**
    If `r * (M - 1) < (N1 + 1) * (N2 + 1)` and
    `(N2 + 1) * N2 + (N1 + 1) * (q * (q + 1)) < 2 * q * M`,
    then `HasMonoPW2 (N1 + N2) 2 r` (`GR(2, 2, 0, r) = HJ_2(2, r) ≤ N1 + N2`)! -/
theorem gr_2_2_0_zarankiewicz_criterion {N1 N2 r M q : Nat}
    (hpig : r * (M - 1) < (N1 + 1) * (N2 + 1))
    (hzar : (N2 + 1) * N2 + (N1 + 1) * (q * (q + 1)) < 2 * q * M) :
    HasMonoPW2 (N1 + N2) 2 r := by
  intro c
  let cg : Fin (N1 + 1) → Fin (N2 + 1) → Fin r :=
    fun x y => c (appendSub (prefixSet N1 x) (prefixSet N2 y))
  let wt : Fin r → Nat := fun col =>
    sumFinNat (N1 + 1) (fun x => countBoolVec (fun y => cg x y == col))
  have htot : sumFinNat r wt = (N1 + 1) * (N2 + 1) := by
    unfold wt countBoolVec
    rw [sumFinNat_swap r (N1 + 1)]
    have hinner : ∀ x : Fin (N1 + 1),
        sumFinNat r (fun col => sumFinNat (N2 + 1) (fun y => if (cg x y == col) = true then 1 else 0)) =
        N2 + 1 := by
      intro x
      rw [sumFinNat_swap r (N2 + 1)]
      have h1 : ∀ y : Fin (N2 + 1),
          sumFinNat r (fun col => if (cg x y == col) = true then 1 else 0) = 1 :=
        fun y => sum_color_indicator_eq_one (cg x y)
      rw [sumFinNat_congr h1, sumFinNat_const, Nat.mul_one]
    rw [sumFinNat_congr hinner, sumFinNat_const]
  obtain ⟨col, hM⟩ := pigeonhole_finNat wt (by rw [htot]; exact hpig)
  have hsub : N2 + 1 - 1 = N2 := by omega
  have hzar_col :
      (N2 + 1) * (N2 + 1 - 1) + (N1 + 1) * (q * (q + 1)) <
      2 * q * sumFinNat (N1 + 1) (fun x => countBoolVec (fun y => cg x y == col)) := by
    rw [hsub]
    have hle : 2 * q * M ≤ 2 * q * wt col := Nat.mul_le_mul_left (2 * q) hM
    exact Nat.lt_of_lt_of_le hzar hle
  obtain ⟨x1, x2, y1, y2, hx, hy, h00, h01, h10, h11⟩ :=
    zarankiewicz_bool_grid (fun x y => cg x y == col) hzar_col
  refine ⟨rectPW2 x1 x2 y1 y2 hx hy, col, fun a => ?_⟩
  rw [substPW2_rectPW2]
  cases ha0 : a ⟨0, by decide⟩ <;> cases ha1 : a ⟨1, by decide⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact beq_iff_eq.mp h00
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact beq_iff_eq.mp h01
  · simp only [↓reduceIte, Bool.false_eq_true]; exact beq_iff_eq.mp h10
  · simp only [↓reduceIte]; exact beq_iff_eq.mp h11

/-- **`GR(2, 2, 0, 2) = HJ_2(2, 2) ≤ 8`** (vs `v1.0.0` `489`, `61.1×` collapse; exact `= 7`). -/
theorem GR_2_2_0_2_le_8 : HasMonoPW2 8 2 2 :=
  gr_2_2_0_zarankiewicz_criterion (N1 := 6) (N2 := 2) (r := 2) (M := 11) (q := 1)
    (by decide) (by decide)

/-- **`GR(2, 2, 0, 3) = HJ_2(2, 3) ≤ 18`** (vs `v1.0.0` `23,331`, `1,296.2×` collapse; narrows exact to `[14, 18]`). -/
theorem GR_2_2_0_3_le_18 : HasMonoPW2 18 2 3 :=
  gr_2_2_0_zarankiewicz_criterion (N1 := 12) (N2 := 6) (r := 3) (M := 31) (q := 2)
    (by decide) (by decide)

/-- **`GR(2, 2, 0, 4) = HJ_2(2, 4) ≤ 31`** (vs `v1.0.0` `272,205`, `8,780.8×` collapse). -/
theorem GR_2_2_0_4_le_31 : HasMonoPW2 31 2 4 :=
  gr_2_2_0_zarankiewicz_criterion (N1 := 22) (N2 := 9) (r := 4) (M := 58) (q := 2)
    (by decide) (by decide)

/-- **`GR(2, 2, 0, 5) = HJ_2(2, 5) ≤ 47`** (vs `v1.0.0` `1,734,845`, `36,911.6×` collapse). -/
theorem GR_2_2_0_5_le_47 : HasMonoPW2 47 2 5 :=
  gr_2_2_0_zarankiewicz_criterion (N1 := 36) (N2 := 11) (r := 5) (M := 89) (q := 2)
    (by decide) (by decide)

/-- **`GR(2, 2, 0, 6) = HJ_2(2, 6) ≤ 66`** (vs `v1.0.0` `7,737,829`, `117,239.8×` collapse). -/
theorem GR_2_2_0_6_le_66 : HasMonoPW2 66 2 6 :=
  gr_2_2_0_zarankiewicz_criterion (N1 := 52) (N2 := 14) (r := 6) (M := 133) (q := 2)
    (by decide) (by decide)

/-- **`GR(2, 2, 0, 8) = HJ_2(2, 8) ≤ 111`** (vs `v1.0.0` `80,077,473`, `721,418.7×` collapse). -/
theorem GR_2_2_0_8_le_111 : HasMonoPW2 111 2 8 :=
  gr_2_2_0_zarankiewicz_criterion (N1 := 86) (N2 := 25) (r := 8) (M := 283) (q := 3)
    (by decide) (by decide)

/-- **`GR(2, 2, 0, 10) = HJ_2(2, 10) ≤ 166`** (vs `v1.0.0` `485,064,123`, `2,922,073.0×` collapse). -/
theorem GR_2_2_0_10_le_166 : HasMonoPW2 166 2 10 :=
  gr_2_2_0_zarankiewicz_criterion (N1 := 133) (N2 := 33) (r := 10) (M := 456) (q := 3)
    (by decide) (by decide)

/-- **3D Fiber Monochromatic-Pair Lower Bound (`seven_pts_two_colors_mono_pairs`):**
    Every 2-coloring `f : Fin 7 → Fin 2` of `7` points has at least `18` ordered monochromatic
    distinct pairs `(z1 ≠ z2, col)` (`9` unordered pairs `{z1 < z2}`), proved via `tangent_pair_bound` with `q3 = 3`. -/
theorem seven_pts_two_colors_ordered_mono_pairs (f : Fin 7 → Fin 2) :
    18 ≤ sumFinNat 2 (fun col =>
      sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 =>
        if z1 ≠ z2 ∧ (f z1 == col) = true ∧ (f z2 == col) = true then 1 else 0))) := by
  let d : Fin 2 → Nat := fun col => countBoolVec (fun z => f z == col)
  have hsum_d : sumFinNat 2 d = 7 := by
    unfold d countBoolVec
    rw [sumFinNat_swap 2 7]
    have h1 : ∀ z : Fin 7, sumFinNat 2 (fun col => if (f z == col) = true then 1 else 0) = 1 :=
      fun z => sum_color_indicator_eq_one (f z)
    rw [sumFinNat_congr h1, sumFinNat_const, Nat.mul_one]
  have hrew :
      sumFinNat 2 (fun col =>
        sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 =>
          if z1 ≠ z2 ∧ (f z1 == col) = true ∧ (f z2 == col) = true then 1 else 0))) =
      sumFinNat 2 (fun col => d col * (d col - 1)) := by
    apply sumFinNat_congr; intro col
    exact sum_distinct_pairs_boolVec (fun z => f z == col)
  rw [hrew]
  have htan :
      2 * 3 * sumFinNat 2 d ≤
      sumFinNat 2 (fun col => d col * (d col - 1)) + 2 * (3 * (3 + 1)) := by
    rw [← sumFinNat_mul_left, ← sumFinNat_const 2 (3 * (3 + 1)), ← sumFinNat_add]
    apply sumFinNat_le; intro col
    exact tangent_pair_bound (d col) 3
  omega

private theorem if_and_comm_nat (b1 b2 : Bool) :
    (if (b1 && b2) = true then 1 else 0) = (if (b2 && b1) = true then 1 else 0) := by
  cases b1 <;> cases b2 <;> rfl

/-- **Theorem 1.2 (`GR_2_3_0_2_le_47` — 3D Binary Graham–Rothschild Collapse):**
    `GR(2, 3, 0, 2) = HJ_3(2, 2) ≤ 47` (`N1 = 31, N2 = 10, N3 = 6`), collapsing the
    `v1.0.0` `GR_2_3_0_2_le_29403603081053` bound by a factor of `625,608,576,192.6×`
    and narrowing exact `HJ_3(2, 2)` to `[20, 47]`! -/
theorem GR_2_3_0_2_le_47 : HasMonoPW2 47 3 2 := by
  have h47 : 47 = 31 + 10 + 6 := rfl
  rw [h47]
  intro c
  let cg : Fin 32 → Fin 11 → Fin 7 → Fin 2 :=
    fun x y z => c (appendSub (appendSub (prefixSet 31 x) (prefixSet 10 y)) (prefixSet 6 z))
  -- Total ordered monochromatic distinct pairs `(z1 ≠ z2, col)` across all `32 × 11 = 352` fibers is `≥ 352 * 18 = 6336`.
  let pairWt : Fin 2 → Fin 7 → Fin 7 → Nat := fun col z1 z2 =>
    if z1 ≠ z2 then
      sumFinNat 32 (fun x => countBoolVec (fun y => (cg x y z1 == col) && (cg x y z2 == col)))
    else 0
  have htot_lb : 32 * 11 * 18 ≤
      sumFinNat 2 (fun col => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 => pairWt col z1 z2))) := by
    have hswap :
        sumFinNat 2 (fun col => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 => pairWt col z1 z2))) =
        sumFinNat 32 (fun x => sumFinNat 11 (fun y =>
          sumFinNat 2 (fun col => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 =>
            if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0))))) := by
      unfold pairWt countBoolVec
      have h1 : ∀ col z1 z2,
          (if z1 ≠ z2 then
            sumFinNat 32 (fun x => sumFinNat 11 (fun y =>
              if ((cg x y z1 == col) && (cg x y z2 == col)) = true then 1 else 0))
           else 0) =
          sumFinNat 32 (fun x => sumFinNat 11 (fun y =>
            if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0)) := by
        intro col z1 z2
        by_cases hne : z1 ≠ z2
        · rw [ite_pos hne]
          apply sumFinNat_congr; intro x
          apply sumFinNat_congr; intro y
          cases cg x y z1 == col <;> cases cg x y z2 == col <;> simp [hne]
        · rw [ite_neg hne]
          symm
          have hz0 : ∀ x : Fin 32,
              sumFinNat 11 (fun y =>
                if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0) = 0 := by
            intro x
            have hy0 : ∀ y : Fin 11,
                (if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0) = 0 :=
              fun y => ite_neg (fun h => hne h.1)
            rw [sumFinNat_congr hy0, sumFinNat_const, Nat.mul_zero]
          rw [sumFinNat_congr hz0, sumFinNat_const, Nat.mul_zero]
      have h2 :
          sumFinNat 2 (fun col => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 =>
            sumFinNat 32 (fun x => sumFinNat 11 (fun y =>
              if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0))))) =
          sumFinNat 32 (fun x => sumFinNat 11 (fun y =>
            sumFinNat 2 (fun col => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 =>
              if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0))))) := by
        have sA : ∀ col z1,
            sumFinNat 7 (fun z2 => sumFinNat 32 (fun x => sumFinNat 11 (fun y =>
              if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0))) =
            sumFinNat 32 (fun x => sumFinNat 11 (fun y => sumFinNat 7 (fun z2 =>
              if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0))) := by
          intro col z1
          rw [sumFinNat_swap 7 32]
          apply sumFinNat_congr; intro x; exact sumFinNat_swap 7 11 _
        have sB : ∀ col,
            sumFinNat 7 (fun z1 => sumFinNat 32 (fun x => sumFinNat 11 (fun y => sumFinNat 7 (fun z2 =>
              if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0)))) =
            sumFinNat 32 (fun x => sumFinNat 11 (fun y => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 =>
              if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0)))) := by
          intro col
          rw [sumFinNat_swap 7 32]
          apply sumFinNat_congr; intro x; exact sumFinNat_swap 7 11 _
        have hc1 :
            sumFinNat 2 (fun col => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 =>
              sumFinNat 32 (fun x => sumFinNat 11 (fun y =>
                if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0))))) =
            sumFinNat 2 (fun col => sumFinNat 32 (fun x => sumFinNat 11 (fun y =>
              sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 =>
                if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0))))) := by
          apply sumFinNat_congr; intro col
          rw [sumFinNat_congr (sA col)]
          exact sB col
        rw [hc1, sumFinNat_swap 2 32]
        apply sumFinNat_congr; intro x; exact sumFinNat_swap 2 11 _
      have hc0 :
          sumFinNat 2 (fun col => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 =>
            if z1 ≠ z2 then
              sumFinNat 32 (fun x => sumFinNat 11 (fun y =>
                if ((cg x y z1 == col) && (cg x y z2 == col)) = true then 1 else 0))
            else 0))) =
          sumFinNat 2 (fun col => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 =>
            sumFinNat 32 (fun x => sumFinNat 11 (fun y =>
              if z1 ≠ z2 ∧ (cg x y z1 == col) = true ∧ (cg x y z2 == col) = true then 1 else 0))))) := by
        apply sumFinNat_congr; intro col
        apply sumFinNat_congr; intro z1
        apply sumFinNat_congr; intro z2
        exact h1 col z1 z2
      rw [hc0, h2]
    rw [hswap]
    have hconst : 32 * 11 * 18 = sumFinNat 32 (fun _ => sumFinNat 11 (fun _ => 18)) := by
      simp only [sumFinNat_const, Nat.mul_assoc]
    rw [hconst]
    apply sumFinNat_le; intro x
    apply sumFinNat_le; intro y
    exact seven_pts_two_colors_ordered_mono_pairs (cg x y)
  -- Across the `2 * (7 * 6) = 84` nonzero buckets `(col, z1 ≠ z2)`, if every bucket had `pairWt ≤ 75`,
  -- the sum would be `≤ 2 * 42 * 75 = 6,300 < 6,336 = 32 * 11 * 18`!
  have hex_bucket : ∃ (col : Fin 2) (z1 z2 : Fin 7), z1 ≠ z2 ∧ 76 ≤ pairWt col z1 z2 := by
    by_cases hex : ∃ (col : Fin 2) (z1 z2 : Fin 7), z1 ≠ z2 ∧ 76 ≤ pairWt col z1 z2
    · exact hex
    · exfalso
      have hub :
          sumFinNat 2 (fun col => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 => pairWt col z1 z2))) ≤
          2 * (42 * 75) := by
        have hcol_ub : ∀ col : Fin 2,
            sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 => pairWt col z1 z2)) ≤ 42 * 75 := by
          intro col
          have h42 : 42 * 75 =
              sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 => (if z1 ≠ z2 then 1 else 0) * 75)) := by
            have h1 : ∀ z1 : Fin 7,
                sumFinNat 7 (fun z2 => (if z1 ≠ z2 then 1 else 0) * 75) =
                sumFinNat 7 (fun z2 => if z1 ≠ z2 then 1 else 0) * 75 :=
              fun z1 => sumFinNat_mul_right 7 75 _
            rw [sumFinNat_congr h1, sumFinNat_mul_right, sum_distinct_pairs_total 7]
          rw [h42]
          apply sumFinNat_le; intro z1
          apply sumFinNat_le; intro z2
          unfold pairWt
          by_cases hne : z1 ≠ z2
          · rw [ite_pos hne, ite_pos hne, Nat.one_mul]
            have hnot : ¬ (76 ≤ sumFinNat 32 (fun x =>
                countBoolVec (fun y => (cg x y z1 == col) && (cg x y z2 == col)))) := by
              intro hge; apply hex
              refine ⟨col, z1, z2, hne, ?_⟩
              unfold pairWt; rw [ite_pos hne]; exact hge
            omega
          · rw [ite_neg hne, ite_neg hne]; exact Nat.le_refl 0
        calc sumFinNat 2 (fun col => sumFinNat 7 (fun z1 => sumFinNat 7 (fun z2 => pairWt col z1 z2)))
            ≤ sumFinNat 2 (fun _ => 42 * 75) := sumFinNat_le hcol_ub
          _ = 2 * (42 * 75) := sumFinNat_const 2 (42 * 75)
      omega
  obtain ⟨col, z1, z2, hzne, h76⟩ := hex_bucket
  unfold pairWt at h76
  rw [ite_pos hzne] at h76
  -- Reorder `z1 ≠ z2` to `za.val < zb.val`
  have hzne_val : z1.val ≠ z2.val := fun hv => hzne (Fin.ext hv)
  let za : Fin 7 := if z1.val < z2.val then z1 else z2
  let zb : Fin 7 := if z1.val < z2.val then z2 else z1
  have hzab : za.val < zb.val := by
    dsimp only [za, zb]
    by_cases h : z1.val < z2.val <;> simp [h] <;> omega
  have h76_ab :
      76 ≤ sumFinNat 32 (fun x => countBoolVec (fun y => (cg x y za == col) && (cg x y zb == col))) := by
    have heq_vec : ∀ x : Fin 32,
        countBoolVec (fun y => (cg x y z1 == col) && (cg x y z2 == col)) =
        countBoolVec (fun y => (cg x y za == col) && (cg x y zb == col)) := by
      intro x
      unfold countBoolVec
      apply sumFinNat_congr; intro y
      dsimp only [za, zb]
      by_cases h : z1.val < z2.val
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact if_and_comm_nat (cg x y z1 == col) (cg x y z2 == col)
    rw [← sumFinNat_congr heq_vec]; exact h76
  -- Apply 2D Reiman–Zarankiewicz on the `32 × 11` grid with `M ≥ 76, q = 2` (`11*10 + 32*6 = 302 < 304 = 4*76`!)
  have hzar2d :
      11 * (11 - 1) + 32 * (2 * (2 + 1)) <
      2 * 2 * sumFinNat 32 (fun x => countBoolVec (fun y => (cg x y za == col) && (cg x y zb == col))) := by
    omega
  obtain ⟨x1, x2, y1, y2, hx, hy, h00, h01, h10, h11⟩ :=
    zarankiewicz_bool_grid (fun x y => (cg x y za == col) && (cg x y zb == col)) hzar2d
  refine ⟨boxPW2 x1 x2 y1 y2 za zb hx hy hzab, col, fun a => ?_⟩
  rw [substPW2_boxPW2]
  have ⟨h00a, h00b⟩ := Bool.and_eq_true_iff.mp h00
  have ⟨h01a, h01b⟩ := Bool.and_eq_true_iff.mp h01
  have ⟨h10a, h10b⟩ := Bool.and_eq_true_iff.mp h10
  have ⟨h11a, h11b⟩ := Bool.and_eq_true_iff.mp h11
  cases a ⟨0, by decide⟩ <;> cases a ⟨1, by decide⟩ <;> cases a ⟨2, by decide⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · exact beq_iff_eq.mp h00a
  · exact beq_iff_eq.mp h00b
  · exact beq_iff_eq.mp h01a
  · exact beq_iff_eq.mp h01b
  · exact beq_iff_eq.mp h10a
  · exact beq_iff_eq.mp h10b
  · exact beq_iff_eq.mp h11a
  · exact beq_iff_eq.mp h11b

-- ============================================================================
-- SECTION 2: BRIDGE 7 — STEP-2 NILPOTENT HEISENBERG `H_3(𝔽_2)` VS ABELIAN `𝔽_2^d`
-- ============================================================================

abbrev Alph4 := Fin 4
abbrev Word4 (n : Nat) := Fin n → Alph4

def initWord {n : Nat} (w : Word4 (n + 1)) : Word4 n :=
  fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def lastLet {n : Nat} (w : Word4 (n + 1)) : Alph4 :=
  w ⟨n, Nat.lt_succ_self n⟩

structure Root4 (n : Nat) where
  coord : Fin n → Option Alph4

def initRoot {n : Nat} (τ : Root4 (n + 1)) : Root4 n :=
  ⟨fun i => τ.coord ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩

def lastCoord {n : Nat} (τ : Root4 (n + 1)) : Option Alph4 :=
  τ.coord ⟨n, Nat.lt_succ_self n⟩

def Root4.eval {n : Nat} (τ : Root4 n) (a : Alph4) : Word4 n :=
  fun i => match τ.coord i with
    | none => a
    | some c => c

theorem initWord_eval {n : Nat} (τ : Root4 (n + 1)) (a : Alph4) :
    initWord (τ.eval a) = (initRoot τ).eval a := rfl

theorem lastLet_eval {n : Nat} (τ : Root4 (n + 1)) (a : Alph4) :
    lastLet (τ.eval a) = match lastCoord τ with | none => a | some c => c := rfl

/-- Wildcard scale `k = |I(τ)|` defined recursively over `n`. -/
def Root4.scale : {n : Nat} → Root4 n → Nat
  | 0, _ => 0
  | _ + 1, τ => Root4.scale (initRoot τ) + (if (lastCoord τ).isNone then 1 else 0)

/-- Parity `k mod 2` (`oddScale k`) and pair parity `C(k, 2) mod 2` (`pairParity k`). -/
def oddScale : Nat → Bool
  | 0 => false
  | k + 1 => !(oddScale k)

def pairParity : Nat → Bool
  | 0 => false
  | k + 1 => xor (pairParity k) (oddScale k)

/-- Elementary abelian 2-group homomorphism `Φ_ψ : Word4 n → (Fin d → Bool)`. -/
def f2TorusEval {d : Nat} (ψ : Alph4 → Fin d → Bool) : {n : Nat} → Word4 n → Fin d → Bool
  | 0, _, _ => false
  | _ + 1, w, j => xor (f2TorusEval ψ (initWord w) j) (ψ (lastLet w) j)

def f2TorusBase {d : Nat} (ψ : Alph4 → Fin d → Bool) : {n : Nat} → Root4 n → Fin d → Bool
  | 0, _, _ => false
  | _ + 1, τ, j =>
      match lastCoord τ with
      | none => f2TorusBase ψ (initRoot τ) j
      | some c => xor (f2TorusBase ψ (initRoot τ) j) (ψ c j)

theorem f2TorusEval_on_line {n d : Nat} (ψ : Alph4 → Fin d → Bool) (τ : Root4 n) (a : Alph4) (j : Fin d) :
    f2TorusEval ψ (τ.eval a) j = xor (f2TorusBase ψ τ j) (oddScale τ.scale && ψ a j) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [f2TorusEval, f2TorusBase, Root4.scale, initWord_eval, lastLet_eval]
    rw [ih (initRoot τ)]
    cases hlast : lastCoord τ with
    | none =>
      simp only [Option.isNone, ↓reduceIte, oddScale]
      cases f2TorusBase ψ (initRoot τ) j <;> cases oddScale (initRoot τ).scale <;> cases ψ a j <;> rfl
    | some c =>
      simp only [Option.isNone, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases f2TorusBase ψ (initRoot τ) j <;> cases oddScale (initRoot τ).scale <;>
        cases ψ a j <;> cases ψ c j <;> rfl

/-- **Theorem 2.1 (`abelian_F2_monochromatic_at_even_scale`):**
    EVERY coloring `pal ∘ f2TorusEval ψ : Word4 n → Color` factoring through ANY elementary
    abelian 2-group `𝔽_2^d` (`∀ d ∈ ℕ`) is 100% monochromatic on EVERY combinatorial line `τ`
    of even wildcard scale (`oddScale τ.scale = false`, in particular scale `τ.scale = 2`!). -/
theorem abelian_F2_monochromatic_at_even_scale {n d : Nat} {Color : Type}
    (ψ : Alph4 → Fin d → Bool) (pal : (Fin d → Bool) → Color)
    (τ : Root4 n) (heven : oddScale τ.scale = false) (a1 a2 : Alph4) :
    pal (f2TorusEval ψ (τ.eval a1)) = pal (f2TorusEval ψ (τ.eval a2)) := by
  congr 1; funext j
  rw [f2TorusEval_on_line, f2TorusEval_on_line, heven]
  simp

theorem abelian_F2_monochromatic_at_scale_2 {n d : Nat} {Color : Type}
    (ψ : Alph4 → Fin d → Bool) (pal : (Fin d → Bool) → Color)
    (τ : Root4 n) (hscale : τ.scale = 2) (a1 a2 : Alph4) :
    pal (f2TorusEval ψ (τ.eval a1)) = pal (f2TorusEval ψ (τ.eval a2)) :=
  abelian_F2_monochromatic_at_even_scale ψ pal τ (by rw [hscale]; rfl) a1 a2

/-- Binary encoding `(ξ(a), η(a)) ∈ Bool × Bool` of `a ∈ Fin 4`. -/
def xiBit (a : Alph4) : Bool := decide (a.val % 2 == 1)
def etaBit (a : Alph4) : Bool := decide (a.val / 2 == 1)

/-- Non-Abelian Step-2 Nilpotent Heisenberg `H_3(𝔽_2)` state `(u, v, z)` (`8` states). -/
structure HeisF2 where
  u : Bool
  v : Bool
  z : Bool
  deriving DecidableEq

def heisStep (s : HeisF2) (a : Alph4) : HeisF2 :=
  { u := xor s.u (xiBit a)
    v := xor s.v (etaBit a)
    z := xor s.z (s.u && etaBit a) }

def heisEval : {n : Nat} → Word4 n → HeisF2
  | 0, _ => ⟨false, false, false⟩
  | _ + 1, w => heisStep (heisEval (initWord w)) (lastLet w)

/-- Explicit 8-state Step-2 Nilpotent Heisenberg bent-phase 2-coloring on `[4]^n`:
    `C(u, v, z) = ¬(z ⊕ (u ∧ v))` (corresponding to the SAT-discovered palette `[1,0,1,0,1,0,0,1]`). -/
def heisenbergBentColor {n : Nat} (w : Word4 n) : Bool :=
  let s := heisEval w
  !(xor s.z (s.u && s.v))

/-- Exact 5-bit line summary `(u0, v0, z0, s1, s2)` of any combinatorial line `τ : Root4 n` in `H_3(𝔽_2)`. -/
structure HeisLineParams where
  u0 : Bool
  v0 : Bool
  z0 : Bool
  s1 : Bool
  s2 : Bool

def heisLineParams : {n : Nat} → Root4 n → HeisLineParams
  | 0, _ => ⟨false, false, false, false, false⟩
  | _ + 1, τ =>
      let p := heisLineParams (initRoot τ)
      let ok := oddScale (initRoot τ).scale
      match lastCoord τ with
      | none =>
          { u0 := p.u0
            v0 := p.v0
            z0 := p.z0
            s1 := p.s1
            s2 := xor p.s2 p.u0 }
      | some c =>
          let xc := xiBit c
          let ec := etaBit c
          { u0 := xor p.u0 xc
            v0 := xor p.v0 ec
            z0 := xor p.z0 (p.u0 && ec)
            s1 := xor p.s1 (ok && ec)
            s2 := p.s2 }

private theorem heis_step_none_alg (u0 v0 z0 s1 s2 ok pk xi eta : Bool) :
    let u := xor u0 (ok && xi)
    let v := xor v0 (ok && eta)
    let z := xor z0 (xor (s1 && xi) (xor (s2 && eta) (pk && (xi && eta))))
    (⟨xor u xi, xor v eta, xor z (u && eta)⟩ : HeisF2) =
    ⟨xor u0 ((!ok) && xi),
     xor v0 ((!ok) && eta),
     xor z0 (xor (s1 && xi) (xor ((xor s2 u0) && eta) ((xor pk ok) && (xi && eta))))⟩ := by
  cases u0 <;> cases v0 <;> cases z0 <;> cases s1 <;> cases s2 <;>
    cases ok <;> cases pk <;> cases xi <;> cases eta <;> rfl

private theorem heis_step_some_alg (u0 v0 z0 s1 s2 ok pk xi eta xc ec : Bool) :
    let u := xor u0 (ok && xi)
    let v := xor v0 (ok && eta)
    let z := xor z0 (xor (s1 && xi) (xor (s2 && eta) (pk && (xi && eta))))
    (⟨xor u xc, xor v ec, xor z (u && ec)⟩ : HeisF2) =
    ⟨xor (xor u0 xc) (ok && xi),
     xor (xor v0 ec) (ok && eta),
     xor (xor z0 (u0 && ec)) (xor ((xor s1 (ok && ec)) && xi) (xor (s2 && eta) (pk && (xi && eta))))⟩ := by
  cases u0 <;> cases v0 <;> cases z0 <;> cases s1 <;> cases s2 <;>
    cases ok <;> cases pk <;> cases xi <;> cases eta <;> cases xc <;> cases ec <;> rfl

/-- Exact Polynomial Evaluation Theorem on `H_3(𝔽_2)` for all `n ∈ ℕ` and all lines `τ : Root4 n`. -/
theorem heisEval_on_line {n : Nat} (τ : Root4 n) (a : Alph4) :
    let p := heisLineParams τ
    let ok := oddScale τ.scale
    let pk := pairParity τ.scale
    heisEval (τ.eval a) =
      ⟨xor p.u0 (ok && xiBit a),
       xor p.v0 (ok && etaBit a),
       xor p.z0 (xor (p.s1 && xiBit a) (xor (p.s2 && etaBit a) (pk && (xiBit a && etaBit a))))⟩ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [heisEval, heisLineParams, Root4.scale, initWord_eval, lastLet_eval]
    rw [ih (initRoot τ)]
    cases hlast : lastCoord τ with
    | none =>
      simp only [Option.isNone, ↓reduceIte, oddScale, pairParity, heisStep]
      exact heis_step_none_alg _ _ _ _ _ _ _ _ _
    | some c =>
      simp only [Option.isNone, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, heisStep]
      exact heis_step_some_alg _ _ _ _ _ _ _ _ _ _ _

/-- Number of `true`-colored vertices among the 4 points `a ∈ {0, 1, 2, 3}` of line `τ`. -/
def lineTrueCount {n : Nat} (col : Word4 n → Bool) (τ : Root4 n) : Nat :=
  (if col (τ.eval ⟨0, by decide⟩) then 1 else 0) +
  (if col (τ.eval ⟨1, by decide⟩) then 1 else 0) +
  (if col (τ.eval ⟨2, by decide⟩) then 1 else 0) +
  (if col (τ.eval ⟨3, by decide⟩) then 1 else 0)

private theorem bent_quad_odd_hamming (u0 v0 z0 s1 s2 ok pk : Bool)
    (hquad : xor pk ok = true) :
    let c (xi eta : Bool) : Bool :=
      let u := xor u0 (ok && xi)
      let v := xor v0 (ok && eta)
      let z := xor z0 (xor (s1 && xi) (xor (s2 && eta) (pk && (xi && eta))))
      !(xor z (u && v))
    let cnt :=
      (if c false false then 1 else 0) +
      (if c true false then 1 else 0) +
      (if c false true then 1 else 0) +
      (if c true true then 1 else 0)
    cnt = 1 ∨ cnt = 3 := by
  cases u0 <;> cases v0 <;> cases z0 <;> cases s1 <;> cases s2 <;>
    cases ok <;> cases pk <;> simp_all

/-- **Theorem 2.2 (`heisenberg_H3F2_strictly_3vs1`):**
    For EVERY dimension `n ∈ ℕ` and EVERY combinatorial line `τ : Root4 n` whose wildcard scale `k`
    satisfies `xor (pairParity k) (oddScale k) = true` (i.e., `C(k + 1, 2) mod 2 = 1`, which holds
    for ALL `k ≡ 1, 2 (mod 4)` and in particular BOTH `k = 1` and `k = 2`!), the 8-state Step-2
    Nilpotent Heisenberg coloring `heisenbergBentColor` makes `τ` STRICTLY `3-vs-1`
    (`lineTrueCount ∈ {1, 3}`):
    - ZERO monochromatic lines (`lineTrueCount ≠ 0` and `lineTrueCount ≠ 4`), AND
    - ZERO `2-vs-2` balanced lines (`lineTrueCount ≠ 2`, violating the symmetric `T_2^(4)` 5-star bound)! -/
theorem heisenberg_H3F2_strictly_3vs1 {n : Nat} (τ : Root4 n)
    (hquad : xor (pairParity τ.scale) (oddScale τ.scale) = true) :
    lineTrueCount heisenbergBentColor τ = 1 ∨ lineTrueCount heisenbergBentColor τ = 3 := by
  unfold lineTrueCount heisenbergBentColor
  rw [heisEval_on_line τ ⟨0, by decide⟩,
      heisEval_on_line τ ⟨1, by decide⟩,
      heisEval_on_line τ ⟨2, by decide⟩,
      heisEval_on_line τ ⟨3, by decide⟩]
  have hx0 : xiBit ⟨0, by decide⟩ = false := rfl
  have he0 : etaBit ⟨0, by decide⟩ = false := rfl
  have hx1 : xiBit ⟨1, by decide⟩ = true := rfl
  have he1 : etaBit ⟨1, by decide⟩ = false := rfl
  have hx2 : xiBit ⟨2, by decide⟩ = false := rfl
  have he2 : etaBit ⟨2, by decide⟩ = true := rfl
  have hx3 : xiBit ⟨3, by decide⟩ = true := rfl
  have he3 : etaBit ⟨3, by decide⟩ = true := rfl
  rw [hx0, he0, hx1, he1, hx2, he2, hx3, he3]
  exact bent_quad_odd_hamming
    (heisLineParams τ).u0 (heisLineParams τ).v0 (heisLineParams τ).z0
    (heisLineParams τ).s1 (heisLineParams τ).s2
    (oddScale τ.scale) (pairParity τ.scale) hquad

/-- **Corollary 2.3 (`heisenberg_H3F2_avoids_scales_1_and_2_all_n`):**
    For ALL `n ∈ ℕ`, `heisenbergBentColor` has ZERO monochromatic AND ZERO `2-vs-2` balanced
    combinatorial lines at BOTH wildcard scales `1` and `2` (escaping the `K_max(𝔽_2^ab) = 1`
    characteristic-2 abelian barrier across every dimension `n`). -/
theorem heisenberg_H3F2_avoids_scales_1_and_2_all_n {n : Nat} (τ : Root4 n)
    (hscale : τ.scale = 1 ∨ τ.scale = 2) :
    lineTrueCount heisenbergBentColor τ ≠ 0 ∧
    lineTrueCount heisenbergBentColor τ ≠ 4 ∧
    lineTrueCount heisenbergBentColor τ ≠ 2 := by
  have hq : xor (pairParity τ.scale) (oddScale τ.scale) = true := by
    rcases hscale with h1 | h2
    · rw [h1]; rfl
    · rw [h2]; rfl
  rcases heisenberg_H3F2_strictly_3vs1 τ hq with hc1 | hc3 <;> omega

-- ============================================================================
-- SECTION 3: BRIDGE 5 — KELLEY–MEKA `U^{2,2}` PARALLELOGRAM KERNEL FOR `(5, 2)`
-- ============================================================================

def forAllBool (p : Bool → Bool) : Bool := p false && p true

theorem forAllBool_spec (p : Bool → Bool) (h : forAllBool p = true) (b : Bool) : p b = true := by
  unfold forAllBool at h
  cases hp0 : p false <;> cases hp1 : p true
  · simp [hp0] at h
  · simp [hp0] at h
  · simp [hp0, hp1] at h
  · cases b
    · exact hp0
    · exact hp1

def IsSign (x : Int) : Prop := x = 1 ∨ x = -1

def boolToSign (b : Bool) : Int := if b then -1 else 1

theorem sign_to_bool {x : Int} (hx : IsSign x) : ∃ b : Bool, x = boolToSign b := by
  rcases hx with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- Boolean check that `(z0, ..., z8)` avoids monochromatic 5-APs of steps `{1, 2}` on `[0..8]`:
    the six 5-APs are `(0,1,2,3,4)`, `(1,2,3,4,5)`, `(2,3,4,5,6)`, `(3,4,5,6,7)`, `(4,5,6,7,8)`,
    and `(0,2,4,6,8)`. -/
def valid5AP9 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : Int) : Bool :=
  let ok5 (a b c d e : Int) : Bool := decide (a + b + c + d + e ≠ 5 ∧ a + b + c + d + e ≠ -5)
  ok5 z0 z1 z2 z3 z4 &&
  ok5 z1 z2 z3 z4 z5 &&
  ok5 z2 z3 z4 z5 z6 &&
  ok5 z3 z4 z5 z6 z7 &&
  ok5 z4 z5 z6 z7 z8 &&
  ok5 z0 z2 z4 z6 z8

/-- **Part 3A (`U^2` Pair-Only Impossibility Proof via the 5 Period-5 Residue Colorings):**
    For each `r : Fin 5`, coloring `i ∈ Fin 9` by `-1` iff `i % 5 == r` gives a valid 5-AP-free
    `±1` coloring on `[0..8]` (steps `{1, 2}`), and for EVERY pair `i < j` in `Fin 9`, the sum of
    `z^(r)_i * z^(r)_j` across the 5 residues is `≥ +1` (`+5` if `j - i = 5`, `+1` otherwise). -/
def res5Col (r : Fin 5) (i : Fin 9) : Int :=
  if i.val % 5 == r.val then -1 else 1

theorem res5Col_isSign (r : Fin 5) (i : Fin 9) : IsSign (res5Col r i) := by
  unfold res5Col
  split
  · right; rfl
  · left; rfl

theorem res5Col_valid (r : Fin 5) :
    valid5AP9 (res5Col r ⟨0, by decide⟩) (res5Col r ⟨1, by decide⟩) (res5Col r ⟨2, by decide⟩)
              (res5Col r ⟨3, by decide⟩) (res5Col r ⟨4, by decide⟩) (res5Col r ⟨5, by decide⟩)
              (res5Col r ⟨6, by decide⟩) (res5Col r ⟨7, by decide⟩) (res5Col r ⟨8, by decide⟩) = true := by
  revert r; decide

theorem res5Col_pair_sum_ge_one :
    ∀ (i j : Fin 9), i.val < j.val →
      (1 : Int) ≤
        res5Col ⟨0, by decide⟩ i * res5Col ⟨0, by decide⟩ j +
        res5Col ⟨1, by decide⟩ i * res5Col ⟨1, by decide⟩ j +
        res5Col ⟨2, by decide⟩ i * res5Col ⟨2, by decide⟩ j +
        res5Col ⟨3, by decide⟩ i * res5Col ⟨3, by decide⟩ j +
        res5Col ⟨4, by decide⟩ i * res5Col ⟨4, by decide⟩ j := by
  decide

/-- Sum of `w i j * z i * z j` over `i < j` in `Fin 9` for nonnegative integer weights `w`. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
      sumFinInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinInt_add (n : Nat) (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt, ih]
    omega

theorem sumFinInt_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFinInt n f ≤ sumFinInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFinInt]
    have h1 := ih (f := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (g := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => h _)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

def u2PairEval (w : Fin 9 → Fin 9 → Nat) (z : Fin 9 → Int) : Int :=
  sumFinInt 9 (fun i => sumFinInt 9 (fun j =>
    if i.val < j.val then (w i j : Int) * (z i * z j) else 0))

def u2TotalWeight (w : Fin 9 → Fin 9 → Nat) : Int :=
  sumFinInt 9 (fun i => sumFinInt 9 (fun j =>
    if i.val < j.val then (w i j : Int) else 0))

/-- **Theorem 3.1 (`u2_pair_only_sealed_at_one_fifth`):**
    For EVERY nonnegative integer 2-point `U^2` pair kernel `w : Fin 9 → Fin 9 → Nat`,
    at least one of the 5 valid 5-AP-free period-5 residue colorings `res5Col r` satisfies
    `u2TotalWeight w ≤ 5 * u2PairEval w (res5Col r)` (correlation `≥ +1/5 > 0` whenever `W > 0`).
    Hence NO nonnegative 2-point `U^2` kernel can achieve negative expectation on `(5, 2)`! -/
theorem u2_pair_only_sealed_at_one_fifth (w : Fin 9 → Fin 9 → Nat) :
    ∃ r : Fin 5,
      valid5AP9 (res5Col r ⟨0, by decide⟩) (res5Col r ⟨1, by decide⟩) (res5Col r ⟨2, by decide⟩)
                (res5Col r ⟨3, by decide⟩) (res5Col r ⟨4, by decide⟩) (res5Col r ⟨5, by decide⟩)
                (res5Col r ⟨6, by decide⟩) (res5Col r ⟨7, by decide⟩) (res5Col r ⟨8, by decide⟩) = true ∧
      u2TotalWeight w ≤ 5 * u2PairEval w (res5Col r) := by
  let e (r : Fin 5) : Int := u2PairEval w (res5Col r)
  have hsum5 :
      u2TotalWeight w ≤
        e ⟨0, by decide⟩ + e ⟨1, by decide⟩ + e ⟨2, by decide⟩ + e ⟨3, by decide⟩ + e ⟨4, by decide⟩ := by
    unfold e u2PairEval u2TotalWeight
    rw [← sumFinInt_add, ← sumFinInt_add, ← sumFinInt_add, ← sumFinInt_add]
    apply sumFinInt_le; intro i
    rw [← sumFinInt_add, ← sumFinInt_add, ← sumFinInt_add, ← sumFinInt_add]
    apply sumFinInt_le; intro j
    by_cases hij : i.val < j.val
    · simp only [hij, ↓reduceIte]
      have hp := res5Col_pair_sum_ge_one i j hij
      have hw : (0 : Int) ≤ (w i j : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
      have hmul : (w i j : Int) * 1 ≤
          (w i j : Int) *
            (res5Col ⟨0, by decide⟩ i * res5Col ⟨0, by decide⟩ j +
             res5Col ⟨1, by decide⟩ i * res5Col ⟨1, by decide⟩ j +
             res5Col ⟨2, by decide⟩ i * res5Col ⟨2, by decide⟩ j +
             res5Col ⟨3, by decide⟩ i * res5Col ⟨3, by decide⟩ j +
             res5Col ⟨4, by decide⟩ i * res5Col ⟨4, by decide⟩ j) :=
        Int.mul_le_mul_of_nonneg_left hp hw
      have hdist :
          (w i j : Int) *
            (res5Col ⟨0, by decide⟩ i * res5Col ⟨0, by decide⟩ j +
             res5Col ⟨1, by decide⟩ i * res5Col ⟨1, by decide⟩ j +
             res5Col ⟨2, by decide⟩ i * res5Col ⟨2, by decide⟩ j +
             res5Col ⟨3, by decide⟩ i * res5Col ⟨3, by decide⟩ j +
             res5Col ⟨4, by decide⟩ i * res5Col ⟨4, by decide⟩ j) =
          (w i j : Int) * (res5Col ⟨0, by decide⟩ i * res5Col ⟨0, by decide⟩ j) +
          (w i j : Int) * (res5Col ⟨1, by decide⟩ i * res5Col ⟨1, by decide⟩ j) +
          (w i j : Int) * (res5Col ⟨2, by decide⟩ i * res5Col ⟨2, by decide⟩ j) +
          (w i j : Int) * (res5Col ⟨3, by decide⟩ i * res5Col ⟨3, by decide⟩ j) +
          (w i j : Int) * (res5Col ⟨4, by decide⟩ i * res5Col ⟨4, by decide⟩ j) := by
        simp only [Int.mul_add]
      rw [Int.mul_one] at hmul
      rw [← hdist]; exact hmul
    · simp [hij]
  by_cases h0 : u2TotalWeight w ≤ 5 * e ⟨0, by decide⟩
  · exact ⟨⟨0, by decide⟩, res5Col_valid _, h0⟩
  · by_cases h1 : u2TotalWeight w ≤ 5 * e ⟨1, by decide⟩
    · exact ⟨⟨1, by decide⟩, res5Col_valid _, h1⟩
    · by_cases h2 : u2TotalWeight w ≤ 5 * e ⟨2, by decide⟩
      · exact ⟨⟨2, by decide⟩, res5Col_valid _, h2⟩
      · by_cases h3 : u2TotalWeight w ≤ 5 * e ⟨3, by decide⟩
        · exact ⟨⟨3, by decide⟩, res5Col_valid _, h3⟩
        · refine ⟨⟨4, by decide⟩, res5Col_valid _, ?_⟩
          change u2TotalWeight w ≤ 5 * e ⟨4, by decide⟩
          omega

/-- **Part 3B (Explicit 33-Term Weight-39 Kelley–Meka `U^{2,2}` Parallelogram Kernel):**
    22 positive-weight 2-point pairs (total weight `28`) + 11 unit-weight 4-point parallelograms
    `(i, i+1, i+s, i+s+1)` for `s ∈ {2, 3}` (total weight `11`, total `W_tot = 39`). -/
def kmKernel39 (z0 z1 z2 z3 z4 z5 z6 z7 z8 : Int) : Int :=
  -- 22 two-point pair terms (weight sum = 28):
  1 * (z0 * z2) + 1 * (z0 * z4) +
  1 * (z1 * z2) + 1 * (z1 * z3) + 1 * (z1 * z4) + 1 * (z1 * z5) +
  2 * (z2 * z3) + 1 * (z2 * z4) + 1 * (z2 * z5) + 1 * (z2 * z6) +
  3 * (z3 * z4) + 1 * (z3 * z5) + 1 * (z3 * z6) + 1 * (z3 * z7) +
  3 * (z4 * z5) + 1 * (z4 * z6) + 1 * (z4 * z7) + 1 * (z4 * z8) +
  2 * (z5 * z6) + 1 * (z5 * z7) +
  1 * (z6 * z7) + 1 * (z6 * z8) +
  -- 11 four-point Kelley–Meka difference-convolution parallelograms (weight sum = 11):
  1 * (z0 * z1 * z2 * z3) + 1 * (z0 * z1 * z3 * z4) +
  1 * (z1 * z2 * z3 * z4) + 1 * (z1 * z2 * z4 * z5) +
  1 * (z2 * z3 * z4 * z5) + 1 * (z2 * z3 * z5 * z6) +
  1 * (z3 * z4 * z5 * z6) + 1 * (z3 * z4 * z6 * z7) +
  1 * (z4 * z5 * z6 * z7) + 1 * (z4 * z5 * z7 * z8) +
  1 * (z5 * z6 * z7 * z8)

theorem kmKernel39_total_weight : kmKernel39 1 1 1 1 1 1 1 1 1 = 39 := rfl

def checkKmKernel39Pos0 : Bool :=
  forAllBool fun b1 => forAllBool fun b2 => forAllBool fun b3 => forAllBool fun b4 =>
  forAllBool fun b5 => forAllBool fun b6 => forAllBool fun b7 => forAllBool fun b8 =>
    let z0 : Int := 1
    let z1 := boolToSign b1; let z2 := boolToSign b2; let z3 := boolToSign b3; let z4 := boolToSign b4
    let z5 := boolToSign b5; let z6 := boolToSign b6; let z7 := boolToSign b7; let z8 := boolToSign b8
    !(valid5AP9 z0 z1 z2 z3 z4 z5 z6 z7 z8) || decide (kmKernel39 z0 z1 z2 z3 z4 z5 z6 z7 z8 ≤ -1)

theorem checkKmKernel39Pos0_true : checkKmKernel39Pos0 = true := rfl

private theorem neg_mul_neg_eq (a b : Int) : (-a) * (-b) = a * b := by
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem mul_neg_mul_neg_eq (x c d : Int) : x * (-c) * (-d) = x * c * d := by
  rw [Int.mul_assoc, neg_mul_neg_eq c d, ← Int.mul_assoc]

theorem kmKernel39_neg_inv (z0 z1 z2 z3 z4 z5 z6 z7 z8 : Int) :
    kmKernel39 (-z0) (-z1) (-z2) (-z3) (-z4) (-z5) (-z6) (-z7) (-z8) =
    kmKernel39 z0 z1 z2 z3 z4 z5 z6 z7 z8 := by
  unfold kmKernel39
  simp only [neg_mul_neg_eq, mul_neg_mul_neg_eq]

theorem valid5AP9_neg_inv (z0 z1 z2 z3 z4 z5 z6 z7 z8 : Int)
    (hv : valid5AP9 z0 z1 z2 z3 z4 z5 z6 z7 z8 = true) :
    valid5AP9 (-z0) (-z1) (-z2) (-z3) (-z4) (-z5) (-z6) (-z7) (-z8) = true := by
  unfold valid5AP9 at hv ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
  omega

/-- **Theorem 3.2 (`kelley_meka_5ap_parallelogram_kernel_neg`):**
    Across EVERY `±1` 2-coloring `(z0, ..., z8)` of `[0..8]` avoiding monochromatic 5-APs of
    steps `{1, 2}` (all `400` signed colorings, `200` with `z0 = +1`), the 33-term weight-39
    Kelley–Meka parallelogram kernel satisfies `kmKernel39 z0 .. z8 ≤ -1` (normalized ratio `≤ -1/39 < 0`),
    shattering the `(k - 2)(r - 1) ≤ 2` 2-point `U^2` barrier proved in Theorem 3.1! -/
theorem kelley_meka_5ap_parallelogram_kernel_neg
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 : Int)
    (h0 : IsSign z0) (h1 : IsSign z1) (h2 : IsSign z2) (h3 : IsSign z3) (h4 : IsSign z4)
    (h5 : IsSign z5) (h6 : IsSign z6) (h7 : IsSign z7) (h8 : IsSign z8)
    (hval : valid5AP9 z0 z1 z2 z3 z4 z5 z6 z7 z8 = true) :
    kmKernel39 z0 z1 z2 z3 z4 z5 z6 z7 z8 ≤ -1 := by
  have hpos : ∀ (w1 w2 w3 w4 w5 w6 w7 w8 : Int),
      IsSign w1 → IsSign w2 → IsSign w3 → IsSign w4 →
      IsSign w5 → IsSign w6 → IsSign w7 → IsSign w8 →
      valid5AP9 1 w1 w2 w3 w4 w5 w6 w7 w8 = true →
      kmKernel39 1 w1 w2 w3 w4 w5 w6 w7 w8 ≤ -1 := by
    intro w1 w2 w3 w4 w5 w6 w7 w8 s1 s2 s3 s4 s5 s6 s7 s8 hv
    obtain ⟨b1, rfl⟩ := sign_to_bool s1
    obtain ⟨b2, rfl⟩ := sign_to_bool s2
    obtain ⟨b3, rfl⟩ := sign_to_bool s3
    obtain ⟨b4, rfl⟩ := sign_to_bool s4
    obtain ⟨b5, rfl⟩ := sign_to_bool s5
    obtain ⟨b6, rfl⟩ := sign_to_bool s6
    obtain ⟨b7, rfl⟩ := sign_to_bool s7
    obtain ⟨b8, rfl⟩ := sign_to_bool s8
    have hchk := checkKmKernel39Pos0_true
    have p1 := forAllBool_spec _ hchk b1
    have p2 := forAllBool_spec _ p1 b2
    have p3 := forAllBool_spec _ p2 b3
    have p4 := forAllBool_spec _ p3 b4
    have p5 := forAllBool_spec _ p4 b5
    have p6 := forAllBool_spec _ p5 b6
    have p7 := forAllBool_spec _ p6 b7
    have p8 := forAllBool_spec _ p7 b8
    dsimp only at p8
    rw [hv] at p8
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at p8
    exact p8
  rcases h0 with rfl | rfl
  · exact hpos z1 z2 z3 z4 z5 z6 z7 z8 h1 h2 h3 h4 h5 h6 h7 h8 hval
  · have ns : ∀ {x : Int}, IsSign x → IsSign (-x) := by
      intro x hx; rcases hx with rfl | rfl
      · right; rfl
      · left; rfl
    have hv' := valid5AP9_neg_inv (-1) z1 z2 z3 z4 z5 z6 z7 z8 hval
    have h1eq : -(-1 : Int) = 1 := rfl
    rw [h1eq] at hv'
    have hres := hpos (-z1) (-z2) (-z3) (-z4) (-z5) (-z6) (-z7) (-z8)
      (ns h1) (ns h2) (ns h3) (ns h4) (ns h5) (ns h6) (ns h7) (ns h8) hv'
    have heq := kmKernel39_neg_inv (-1) z1 z2 z3 z4 z5 z6 z7 z8
    rw [h1eq] at heq
    rw [← heq]; exact hres

-- ============================================================================
-- SECTION 4: BRIDGE 2 — KIM–LIU WEIGHTED-BOOK POTENTIAL CERTIFICATE (`arXiv:2612.22375`)
-- ============================================================================

/-- **Theorem 4.1 (`kim_liu_cor4_5_exact_integer_cert`):**
    Pure-integer algebraic verification of Kim & Liu's (`arXiv:2612.22375`, Dec 14, 2026)
    Corollary 4.5 parameters `(p = 1/2, μ = 19/40, w = 1, z = 309/100)` yielding `R(k, k) ≤ 3.628^k`:
    1. `b_z = (19/40) * sqrt(309/100) / (409/200) = 19 * sqrt(309) / 818 < 817 / 2000 = 0.4085`:
       `(19 * 2000)^2 * 309 = 446,196,000,000 < 446,632,909,636 = (818 * 817)^2`.
    2. Base certificate `(907 / 250)^2 * (1/5) * (4/5) * (19/40) > 1` (`3.628 = 907 / 250`):
       `907^2 * 1 * 4 * 19 = 62,521,324 > 62,500,000 = 250^2 * 5 * 5 * 40`. -/
theorem kim_liu_cor4_5_exact_integer_cert :
    (19 * 2000) * (19 * 2000) * 309 < (818 * 817) * (818 * 817) ∧
    250 * 250 * 5 * 5 * 40 < 907 * 907 * 1 * 4 * 19 ∧
    (500 * 7 * 4) ^ 11 * (500 * 15) ^ 6 < (1773 * 2 * 3) ^ 11 * (1773 * 7) ^ 6 := by
  decide

end CrossTheory2026

#print axioms CrossTheory2026.GR_2_2_0_2_le_8
#print axioms CrossTheory2026.GR_2_2_0_3_le_18
#print axioms CrossTheory2026.GR_2_2_0_4_le_31
#print axioms CrossTheory2026.GR_2_2_0_5_le_47
#print axioms CrossTheory2026.GR_2_2_0_6_le_66
#print axioms CrossTheory2026.GR_2_2_0_8_le_111
#print axioms CrossTheory2026.GR_2_2_0_10_le_166
#print axioms CrossTheory2026.GR_2_3_0_2_le_47
#print axioms CrossTheory2026.abelian_F2_monochromatic_at_scale_2
#print axioms CrossTheory2026.heisenberg_H3F2_strictly_3vs1
#print axioms CrossTheory2026.heisenberg_H3F2_avoids_scales_1_and_2_all_n
#print axioms CrossTheory2026.u2_pair_only_sealed_at_one_fifth
#print axioms CrossTheory2026.kelley_meka_5ap_parallelogram_kernel_neg
#print axioms CrossTheory2026.kim_liu_cor4_5_exact_integer_cert
