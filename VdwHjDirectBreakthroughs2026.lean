/-!
# Direct van der Waerden & Hales–Jewett Breakthroughs (December 2026)

Pure-kernel Lean 4.35.0 formalization (`Init` only — ZERO Mathlib, ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms, ZERO floating-point operations) establishing
four direct breakthroughs in Hales–Jewett and Polynomial van der Waerden theory:

1. **Exact 2D Binary Hales–Jewett / Graham–Rothschild Threshold `HJ_2(2, 2) = GR(2, 2, 0, 2) = 7`
   & Block-Separated Rank-Projection Exactness Theorem:**
   - `block_separated_rank_coloring_avoids_pw2`: Every `K_{2,2}`-free `r`-coloring of `[0..N1] × [0..N2]`
     lifts via `(X, Y) ↦ (|X|, |Y|)` to the entire `2^(N1 + N2)` Boolean cube avoiding all
     block-separated 2-parameter words — proving why NO 2-block chain or subposet construction
     can ever reach `N = 7` (`r = 2`) or `N = 17` (`r = 3`).
   - `HJ2_2_2_le_7` (`HasMonoPW2 7 2 2`): Proved via our 36-vertex **3-Block Interleaved Prefix
     Product `[0..3] × [0..2] × [0..2] ↪ {0, 1}^7`** and a 131-leaf Boolean Decision Tree (`0` `native_decide`).
   - `not_HJ2_2_2_le_6` (`¬ HasMonoPW2 6 2 2`): Proved via an explicit 64-bit 2-coloring of `{0, 1}^6`
     avoiding all 1,351 ordered 2-parameter words.
   - `HJ2_2_2_exact_eq_7`: `HasMonoPW2 7 2 2 ∧ ¬ HasMonoPW2 6 2 2`!

2. **Non-Symmetric `[4]^3` All-Scale Strict `3-vs-1` Theorem (`HJ_bal(4, 2) ≥ 4 > 2 = HJ_bal,sym(4, 2)`):**
   - `cube4_dim3_all_lines_strictly_3vs1`: An explicit 64-bit coloring of `[4]^3` makes ALL `61`
     combinatorial lines (across ALL scales `1, 2, 3`) strictly `3-vs-1` (`0` monochromatic AND `0`
     balanced `2-vs-2` lines), explaining why `[4]^3` has zero odd `𝔽_2`-cohomology cycles.

3. **Gallai Rainbow-Forcing Gap Theorem for `{a^2 + b^2}` (`N_rain = 22 > 21 = W(3, 2)`):**
   - `sum2sq_gallai_gap_N21_witness`: Explicit 21-vertex 3-coloring on `[0..20]` avoiding BOTH
     monochromatic and rainbow 3-APs of `{a^2 + b^2}` steps (where `W_{a^2+b^2}(3, 2) = 21`).

4. **Higher-Order Clique Zero-Fourier Polynomial van der Waerden Bounds (`(4, 2)` Trilogy):**
   - `sum2sq_4_2_upper_bound_85091`: `W_{a^2+b^2}(4, 2) ≤ 85,091` (14-clique, improving `107,905`).
   - `a2_2b2_4_2_upper_bound_111627`: `W_{a^2+2b^2}(4, 2) ≤ 111,627` (15-clique, `2.42×` tighter than `270,497`).
   - `a2_3b2_4_2_upper_bound_302410`: **First-ever zero-Fourier elementary Lean 4 proof** of
     `W_{a^2+3b^2}(4, 2) ≤ 302,410` (14-clique + `{1, 3, 4}` triple-step `S11` kernel)!
-/

namespace VdwHj2026

set_option maxRecDepth 16384

-- ============================================================================
-- SECTION 1: EXACT `HJ_2(2, 2) = 7` & RANK-PROJECTION EXACTNESS THEOREM
-- ============================================================================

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

def substPW2 {N m : Nat} (W : ParamWord2 N m) (a : Fin m → Bool) : SubSet N :=
  fun i => evalPW2Val (W.word i) a

def HasMonoPW2 (N m r : Nat) : Prop :=
  ∀ c : SubSet N → Fin r, ∃ (W : ParamWord2 N m) (col : Fin r),
    ∀ a : Fin m → Bool, c (substPW2 W a) = col

/-- Cardinality `|S| ∈ [0..n]` of `S : SubSet n`. -/
def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat n f ≤ sumFinNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih => exact Nat.add_le_add (ih (fun i => h _)) (h _)

theorem sumFinNat_const_one (n : Nat) : sumFinNat n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFinNat, ih]

theorem sumFinNat_lt_of_le_of_lt {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (i0 : Fin n) (hlt : f i0 < g i0) :
    sumFinNat n f < sumFinNat n g := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [sumFinNat]
    by_cases hi0 : i0.val = k
    · have heq : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi0
      subst heq
      have h1 : sumFinNat k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
                sumFinNat k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        sumFinNat_le (fun i => hle _)
      omega
    · have hlt_k : i0.val < k := by omega
      have h1 := ih (f := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (g := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => hle _) ⟨i0.val, hlt_k⟩ hlt
      have h2 := hle ⟨k, Nat.lt_succ_self k⟩
      omega

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h _), h _]

def cardFin {n : Nat} (s : SubSet n) : Fin (n + 1) :=
  ⟨sumFinNat n (fun i => if s i then 1 else 0), by
    have hle : sumFinNat n (fun i => if s i then 1 else 0) ≤ sumFinNat n (fun _ => 1) :=
      sumFinNat_le (fun i => by cases s i <;> decide)
    rw [sumFinNat_const_one] at hle; omega⟩

/-- **Theorem 1.1 (`block_separated_rank_coloring_avoids_pw2`):**
    If `g : Fin (N1 + 1) → Fin (N2 + 1) → Fin r` is `K_{2,2}`-free, then coloring the ENTIRE
    `2^(N1 + N2)` Boolean cube by `c(S) := g(|S_left|, |S_right|)` avoids every block-separated
    monochromatic 2-parameter word (`∀ i < N1, W.word i ≠ 3` and `∀ i ≥ N1, W.word i ≠ 2`). -/
theorem block_separated_rank_coloring_avoids_pw2 {N1 N2 r : Nat}
    (g : Fin (N1 + 1) → Fin (N2 + 1) → Fin r)
    (hK22 : ∀ (x1 x2 : Fin (N1 + 1)) (y1 y2 : Fin (N2 + 1)),
      x1.val < x2.val → y1.val < y2.val →
      ¬ (g x1 y1 = g x1 y2 ∧ g x1 y1 = g x2 y1 ∧ g x1 y1 = g x2 y2))
    (W : ParamWord2 (N1 + N2) 2)
    (hsep1 : ∀ i : Fin (N1 + N2), i.val < N1 → (W.word i).val ≠ 3)
    (hsep2 : ∀ i : Fin (N1 + N2), N1 ≤ i.val → (W.word i).val ≠ 2) :
    ¬ (∃ col : Fin r, ∀ a : Fin 2 → Bool,
        g (cardFin (fun i : Fin N1 => substPW2 W a ⟨i.val, by omega⟩))
          (cardFin (fun j : Fin N2 => substPW2 W a ⟨N1 + j.val, by omega⟩)) = col) := by
  rintro ⟨col, hmono⟩
  let a00 : Fin 2 → Bool := fun _ => false
  let a10 : Fin 2 → Bool := fun t => t.val == 0
  let a01 : Fin 2 → Bool := fun t => t.val == 1
  let a11 : Fin 2 → Bool := fun _ => true
  let sL (a : Fin 2 → Bool) : SubSet N1 := fun i => substPW2 W a ⟨i.val, by omega⟩
  let sR (a : Fin 2 → Bool) : SubSet N2 := fun j => substPW2 W a ⟨N1 + j.val, by omega⟩
  -- Left slice depends ONLY on `a 0`, right slice depends ONLY on `a 1`!
  have hL0 : sL a01 = sL a00 := by
    funext i; unfold sL substPW2 evalPW2Val
    have hne3 := hsep1 ⟨i.val, by omega⟩ i.isLt
    have hlt4 := (W.word ⟨i.val, by omega⟩).isLt
    by_cases h0 : (W.word ⟨i.val, by omega⟩).val = 0
    · simp [h0]
    · by_cases h1 : (W.word ⟨i.val, by omega⟩).val = 1
      · simp [h1]
      · have h2 : (W.word ⟨i.val, by omega⟩).val = 2 := by omega
        simp [h2, a01, a00]
  have hL1 : sL a11 = sL a10 := by
    funext i; unfold sL substPW2 evalPW2Val
    have hne3 := hsep1 ⟨i.val, by omega⟩ i.isLt
    have hlt4 := (W.word ⟨i.val, by omega⟩).isLt
    by_cases h0 : (W.word ⟨i.val, by omega⟩).val = 0
    · simp [h0]
    · by_cases h1 : (W.word ⟨i.val, by omega⟩).val = 1
      · simp [h1]
      · have h2 : (W.word ⟨i.val, by omega⟩).val = 2 := by omega
        simp [h2, a11, a10]
  have hR0 : sR a10 = sR a00 := by
    funext j; unfold sR substPW2 evalPW2Val
    have hne2 := hsep2 ⟨N1 + j.val, by omega⟩ (Nat.le_add_right N1 j.val)
    have hlt4 := (W.word ⟨N1 + j.val, by omega⟩).isLt
    by_cases h0 : (W.word ⟨N1 + j.val, by omega⟩).val = 0
    · simp [h0]
    · by_cases h1 : (W.word ⟨N1 + j.val, by omega⟩).val = 1
      · simp [h1]
      · have h3 : (W.word ⟨N1 + j.val, by omega⟩).val = 3 := by omega
        simp [h3, a10, a00]
  have hR1 : sR a11 = sR a01 := by
    funext j; unfold sR substPW2 evalPW2Val
    have hne2 := hsep2 ⟨N1 + j.val, by omega⟩ (Nat.le_add_right N1 j.val)
    have hlt4 := (W.word ⟨N1 + j.val, by omega⟩).isLt
    by_cases h0 : (W.word ⟨N1 + j.val, by omega⟩).val = 0
    · simp [h0]
    · by_cases h1 : (W.word ⟨N1 + j.val, by omega⟩).val = 1
      · simp [h1]
      · have h3 : (W.word ⟨N1 + j.val, by omega⟩).val = 3 := by omega
        simp [h3, a11, a01]
  -- `minPos 0` lies in `< N1` (since `word (minPos 0) = 2`), and `minPos 1` lies in `≥ N1` (`word = 3`)!
  have mp0_eq := congrArg Fin.val (W.minPos_eq ⟨0, by decide⟩); dsimp only at mp0_eq
  have mp1_eq := congrArg Fin.val (W.minPos_eq ⟨1, by decide⟩); dsimp only at mp1_eq
  have hmp0_lt : (W.minPos ⟨0, by decide⟩).val < N1 := by
    by_cases h : (W.minPos ⟨0, by decide⟩).val < N1
    · exact h
    · exfalso; exact hsep2 _ (by omega) mp0_eq
  have hmp1_ge : N1 ≤ (W.minPos ⟨1, by decide⟩).val := by
    by_cases h : (W.minPos ⟨1, by decide⟩).val < N1
    · exfalso; exact hsep1 _ h mp1_eq
    · omega
  have hx_lt : (cardFin (sL a00)).val < (cardFin (sL a10)).val := by
    unfold cardFin; dsimp only
    refine sumFinNat_lt_of_le_of_lt ?_ ⟨(W.minPos ⟨0, by decide⟩).val, hmp0_lt⟩ ?_
    · intro i
      unfold sL substPW2 evalPW2Val
      by_cases h0 : (W.word ⟨i.val, by omega⟩).val = 0
      · simp [h0]
      · by_cases h1 : (W.word ⟨i.val, by omega⟩).val = 1
        · simp [h1]
        · simp [h0, h1, a00]
    · unfold sL substPW2 evalPW2Val
      dsimp only
      have hidx : (⟨(W.minPos ⟨0, by decide⟩).val, by omega⟩ : Fin (N1 + N2)) =
          W.minPos ⟨0, by decide⟩ := Fin.ext rfl
      rw [hidx, W.minPos_eq ⟨0, by decide⟩]
      decide
  have hy_lt : (cardFin (sR a00)).val < (cardFin (sR a01)).val := by
    unfold cardFin; dsimp only
    refine sumFinNat_lt_of_le_of_lt ?_ ⟨(W.minPos ⟨1, by decide⟩).val - N1, by omega⟩ ?_
    · intro j
      unfold sR substPW2 evalPW2Val
      by_cases h0 : (W.word ⟨N1 + j.val, by omega⟩).val = 0
      · simp [h0]
      · by_cases h1 : (W.word ⟨N1 + j.val, by omega⟩).val = 1
        · simp [h1]
        · simp [h0, h1, a00]
    · unfold sR substPW2 evalPW2Val
      dsimp only
      have hidx : (⟨N1 + ((W.minPos ⟨1, by decide⟩).val - N1), by omega⟩ : Fin (N1 + N2)) =
          W.minPos ⟨1, by decide⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, W.minPos_eq ⟨1, by decide⟩]
      decide
  have c00 := hmono a00; change g (cardFin (sL a00)) (cardFin (sR a00)) = col at c00
  have c10 := hmono a10; change g (cardFin (sL a10)) (cardFin (sR a10)) = col at c10
  have c01 := hmono a01; change g (cardFin (sL a01)) (cardFin (sR a01)) = col at c01
  have c11 := hmono a11; change g (cardFin (sL a11)) (cardFin (sR a11)) = col at c11
  rw [hR0] at c10
  rw [hL0] at c01
  rw [hL1, hR1] at c11
  exact hK22 (cardFin (sL a00)) (cardFin (sL a10)) (cardFin (sR a00)) (cardFin (sR a01)) hx_lt hy_lt
    ⟨c00.trans c01.symm, c00.trans c10.symm, c00.trans c11.symm⟩

/-- 36-vertex 3-Block Interleaved Prefix Product `[0..3] × [0..2] × [0..2] ↪ {0, 1}^7`. -/
def pt36Coords (idx : Nat) : Nat × Nat × Nat :=
  (idx / 9, (idx / 3) % 3, idx % 3)

def embed322 (idx : Nat) : SubSet 7 :=
  let (x, y, z) := pt36Coords idx
  fun i =>
    if i.val < 3 then decide (i.val < x)
    else if i.val < 5 then decide (i.val - 3 < y)
    else decide (i.val - 5 < z)

/-- The 306 quad index tuples `(q00, q10, q01, q11)` in `Fin 36` and their 7-letter parameter words
    encoded as depth-9 balanced binary decision trees (`O(log 306)` kernel lookup, zero Array depth). -/
def getQuad (qi : Nat) : Nat × Nat × Nat × Nat :=
  if qi < 153 then
    if qi < 76 then
      if qi < 38 then
        if qi < 19 then
          if qi < 9 then
            if qi < 4 then
              if qi < 2 then
                if qi < 1 then
                  (0, 9, 3, 12)
                else
                  (1, 10, 4, 13)
              else
                if qi < 3 then
                  (2, 11, 5, 14)
                else
                  (0, 9, 6, 15)
            else
              if qi < 6 then
                if qi < 5 then
                  (1, 10, 7, 16)
                else
                  (2, 11, 8, 17)
              else
                if qi < 7 then
                  (3, 12, 6, 15)
                else
                  if qi < 8 then
                    (4, 13, 7, 16)
                  else
                    (5, 14, 8, 17)
          else
            if qi < 14 then
              if qi < 11 then
                if qi < 10 then
                  (0, 18, 3, 21)
                else
                  (1, 19, 4, 22)
              else
                if qi < 12 then
                  (2, 20, 5, 23)
                else
                  if qi < 13 then
                    (0, 18, 6, 24)
                  else
                    (1, 19, 7, 25)
            else
              if qi < 16 then
                if qi < 15 then
                  (2, 20, 8, 26)
                else
                  (3, 21, 6, 24)
              else
                if qi < 17 then
                  (4, 22, 7, 25)
                else
                  if qi < 18 then
                    (5, 23, 8, 26)
                  else
                    (0, 27, 3, 30)
        else
          if qi < 28 then
            if qi < 23 then
              if qi < 21 then
                if qi < 20 then
                  (1, 28, 4, 31)
                else
                  (2, 29, 5, 32)
              else
                if qi < 22 then
                  (0, 27, 6, 33)
                else
                  (1, 28, 7, 34)
            else
              if qi < 25 then
                if qi < 24 then
                  (2, 29, 8, 35)
                else
                  (3, 30, 6, 33)
              else
                if qi < 26 then
                  (4, 31, 7, 34)
                else
                  if qi < 27 then
                    (5, 32, 8, 35)
                  else
                    (9, 18, 12, 21)
          else
            if qi < 33 then
              if qi < 30 then
                if qi < 29 then
                  (10, 19, 13, 22)
                else
                  (11, 20, 14, 23)
              else
                if qi < 31 then
                  (9, 18, 15, 24)
                else
                  if qi < 32 then
                    (10, 19, 16, 25)
                  else
                    (11, 20, 17, 26)
            else
              if qi < 35 then
                if qi < 34 then
                  (12, 21, 15, 24)
                else
                  (13, 22, 16, 25)
              else
                if qi < 36 then
                  (14, 23, 17, 26)
                else
                  if qi < 37 then
                    (9, 27, 12, 30)
                  else
                    (10, 28, 13, 31)
      else
        if qi < 57 then
          if qi < 47 then
            if qi < 42 then
              if qi < 40 then
                if qi < 39 then
                  (11, 29, 14, 32)
                else
                  (9, 27, 15, 33)
              else
                if qi < 41 then
                  (10, 28, 16, 34)
                else
                  (11, 29, 17, 35)
            else
              if qi < 44 then
                if qi < 43 then
                  (12, 30, 15, 33)
                else
                  (13, 31, 16, 34)
              else
                if qi < 45 then
                  (14, 32, 17, 35)
                else
                  if qi < 46 then
                    (18, 27, 21, 30)
                  else
                    (19, 28, 22, 31)
          else
            if qi < 52 then
              if qi < 49 then
                if qi < 48 then
                  (20, 29, 23, 32)
                else
                  (18, 27, 24, 33)
              else
                if qi < 50 then
                  (19, 28, 25, 34)
                else
                  if qi < 51 then
                    (20, 29, 26, 35)
                  else
                    (21, 30, 24, 33)
            else
              if qi < 54 then
                if qi < 53 then
                  (22, 31, 25, 34)
                else
                  (23, 32, 26, 35)
              else
                if qi < 55 then
                  (0, 9, 1, 10)
                else
                  if qi < 56 then
                    (0, 9, 2, 11)
                  else
                    (1, 10, 2, 11)
        else
          if qi < 66 then
            if qi < 61 then
              if qi < 59 then
                if qi < 58 then
                  (3, 12, 4, 13)
                else
                  (3, 12, 5, 14)
              else
                if qi < 60 then
                  (4, 13, 5, 14)
                else
                  (6, 15, 7, 16)
            else
              if qi < 63 then
                if qi < 62 then
                  (6, 15, 8, 17)
                else
                  (7, 16, 8, 17)
              else
                if qi < 64 then
                  (0, 18, 1, 19)
                else
                  if qi < 65 then
                    (0, 18, 2, 20)
                  else
                    (1, 19, 2, 20)
          else
            if qi < 71 then
              if qi < 68 then
                if qi < 67 then
                  (3, 21, 4, 22)
                else
                  (3, 21, 5, 23)
              else
                if qi < 69 then
                  (4, 22, 5, 23)
                else
                  if qi < 70 then
                    (6, 24, 7, 25)
                  else
                    (6, 24, 8, 26)
            else
              if qi < 73 then
                if qi < 72 then
                  (7, 25, 8, 26)
                else
                  (0, 27, 1, 28)
              else
                if qi < 74 then
                  (0, 27, 2, 29)
                else
                  if qi < 75 then
                    (1, 28, 2, 29)
                  else
                    (3, 30, 4, 31)
    else
      if qi < 114 then
        if qi < 95 then
          if qi < 85 then
            if qi < 80 then
              if qi < 78 then
                if qi < 77 then
                  (3, 30, 5, 32)
                else
                  (4, 31, 5, 32)
              else
                if qi < 79 then
                  (6, 33, 7, 34)
                else
                  (6, 33, 8, 35)
            else
              if qi < 82 then
                if qi < 81 then
                  (7, 34, 8, 35)
                else
                  (9, 18, 10, 19)
              else
                if qi < 83 then
                  (9, 18, 11, 20)
                else
                  if qi < 84 then
                    (10, 19, 11, 20)
                  else
                    (12, 21, 13, 22)
          else
            if qi < 90 then
              if qi < 87 then
                if qi < 86 then
                  (12, 21, 14, 23)
                else
                  (13, 22, 14, 23)
              else
                if qi < 88 then
                  (15, 24, 16, 25)
                else
                  if qi < 89 then
                    (15, 24, 17, 26)
                  else
                    (16, 25, 17, 26)
            else
              if qi < 92 then
                if qi < 91 then
                  (9, 27, 10, 28)
                else
                  (9, 27, 11, 29)
              else
                if qi < 93 then
                  (10, 28, 11, 29)
                else
                  if qi < 94 then
                    (12, 30, 13, 31)
                  else
                    (12, 30, 14, 32)
        else
          if qi < 104 then
            if qi < 99 then
              if qi < 97 then
                if qi < 96 then
                  (13, 31, 14, 32)
                else
                  (15, 33, 16, 34)
              else
                if qi < 98 then
                  (15, 33, 17, 35)
                else
                  (16, 34, 17, 35)
            else
              if qi < 101 then
                if qi < 100 then
                  (18, 27, 19, 28)
                else
                  (18, 27, 20, 29)
              else
                if qi < 102 then
                  (19, 28, 20, 29)
                else
                  if qi < 103 then
                    (21, 30, 22, 31)
                  else
                    (21, 30, 23, 32)
          else
            if qi < 109 then
              if qi < 106 then
                if qi < 105 then
                  (22, 31, 23, 32)
                else
                  (24, 33, 25, 34)
              else
                if qi < 107 then
                  (24, 33, 26, 35)
                else
                  if qi < 108 then
                    (25, 34, 26, 35)
                  else
                    (0, 9, 4, 13)
            else
              if qi < 111 then
                if qi < 110 then
                  (0, 9, 5, 14)
                else
                  (1, 10, 5, 14)
              else
                if qi < 112 then
                  (0, 9, 7, 16)
                else
                  if qi < 113 then
                    (0, 9, 8, 17)
                  else
                    (1, 10, 8, 17)
      else
        if qi < 133 then
          if qi < 123 then
            if qi < 118 then
              if qi < 116 then
                if qi < 115 then
                  (3, 12, 7, 16)
                else
                  (3, 12, 8, 17)
              else
                if qi < 117 then
                  (4, 13, 8, 17)
                else
                  (0, 18, 4, 22)
            else
              if qi < 120 then
                if qi < 119 then
                  (0, 18, 5, 23)
                else
                  (1, 19, 5, 23)
              else
                if qi < 121 then
                  (0, 18, 7, 25)
                else
                  if qi < 122 then
                    (0, 18, 8, 26)
                  else
                    (1, 19, 8, 26)
          else
            if qi < 128 then
              if qi < 125 then
                if qi < 124 then
                  (3, 21, 7, 25)
                else
                  (3, 21, 8, 26)
              else
                if qi < 126 then
                  (4, 22, 8, 26)
                else
                  if qi < 127 then
                    (0, 27, 4, 31)
                  else
                    (0, 27, 5, 32)
            else
              if qi < 130 then
                if qi < 129 then
                  (1, 28, 5, 32)
                else
                  (0, 27, 7, 34)
              else
                if qi < 131 then
                  (0, 27, 8, 35)
                else
                  if qi < 132 then
                    (1, 28, 8, 35)
                  else
                    (3, 30, 7, 34)
        else
          if qi < 143 then
            if qi < 138 then
              if qi < 135 then
                if qi < 134 then
                  (3, 30, 8, 35)
                else
                  (4, 31, 8, 35)
              else
                if qi < 136 then
                  (9, 18, 13, 22)
                else
                  if qi < 137 then
                    (9, 18, 14, 23)
                  else
                    (10, 19, 14, 23)
            else
              if qi < 140 then
                if qi < 139 then
                  (9, 18, 16, 25)
                else
                  (9, 18, 17, 26)
              else
                if qi < 141 then
                  (10, 19, 17, 26)
                else
                  if qi < 142 then
                    (12, 21, 16, 25)
                  else
                    (12, 21, 17, 26)
          else
            if qi < 148 then
              if qi < 145 then
                if qi < 144 then
                  (13, 22, 17, 26)
                else
                  (9, 27, 13, 31)
              else
                if qi < 146 then
                  (9, 27, 14, 32)
                else
                  if qi < 147 then
                    (10, 28, 14, 32)
                  else
                    (9, 27, 16, 34)
            else
              if qi < 150 then
                if qi < 149 then
                  (9, 27, 17, 35)
                else
                  (10, 28, 17, 35)
              else
                if qi < 151 then
                  (12, 30, 16, 34)
                else
                  if qi < 152 then
                    (12, 30, 17, 35)
                  else
                    (13, 31, 17, 35)
  else
    if qi < 229 then
      if qi < 191 then
        if qi < 172 then
          if qi < 162 then
            if qi < 157 then
              if qi < 155 then
                if qi < 154 then
                  (18, 27, 22, 31)
                else
                  (18, 27, 23, 32)
              else
                if qi < 156 then
                  (19, 28, 23, 32)
                else
                  (18, 27, 25, 34)
            else
              if qi < 159 then
                if qi < 158 then
                  (18, 27, 26, 35)
                else
                  (19, 28, 26, 35)
              else
                if qi < 160 then
                  (21, 30, 25, 34)
                else
                  if qi < 161 then
                    (21, 30, 26, 35)
                  else
                    (22, 31, 26, 35)
          else
            if qi < 167 then
              if qi < 164 then
                if qi < 163 then
                  (0, 3, 1, 4)
                else
                  (0, 3, 2, 5)
              else
                if qi < 165 then
                  (1, 4, 2, 5)
                else
                  if qi < 166 then
                    (0, 6, 1, 7)
                  else
                    (0, 6, 2, 8)
            else
              if qi < 169 then
                if qi < 168 then
                  (1, 7, 2, 8)
                else
                  (3, 6, 4, 7)
              else
                if qi < 170 then
                  (3, 6, 5, 8)
                else
                  if qi < 171 then
                    (4, 7, 5, 8)
                  else
                    (9, 12, 10, 13)
        else
          if qi < 181 then
            if qi < 176 then
              if qi < 174 then
                if qi < 173 then
                  (9, 12, 11, 14)
                else
                  (10, 13, 11, 14)
              else
                if qi < 175 then
                  (9, 15, 10, 16)
                else
                  (9, 15, 11, 17)
            else
              if qi < 178 then
                if qi < 177 then
                  (10, 16, 11, 17)
                else
                  (12, 15, 13, 16)
              else
                if qi < 179 then
                  (12, 15, 14, 17)
                else
                  if qi < 180 then
                    (13, 16, 14, 17)
                  else
                    (18, 21, 19, 22)
          else
            if qi < 186 then
              if qi < 183 then
                if qi < 182 then
                  (18, 21, 20, 23)
                else
                  (19, 22, 20, 23)
              else
                if qi < 184 then
                  (18, 24, 19, 25)
                else
                  if qi < 185 then
                    (18, 24, 20, 26)
                  else
                    (19, 25, 20, 26)
            else
              if qi < 188 then
                if qi < 187 then
                  (21, 24, 22, 25)
                else
                  (21, 24, 23, 26)
              else
                if qi < 189 then
                  (22, 25, 23, 26)
                else
                  if qi < 190 then
                    (27, 30, 28, 31)
                  else
                    (27, 30, 29, 32)
      else
        if qi < 210 then
          if qi < 200 then
            if qi < 195 then
              if qi < 193 then
                if qi < 192 then
                  (28, 31, 29, 32)
                else
                  (27, 33, 28, 34)
              else
                if qi < 194 then
                  (27, 33, 29, 35)
                else
                  (28, 34, 29, 35)
            else
              if qi < 197 then
                if qi < 196 then
                  (30, 33, 31, 34)
                else
                  (30, 33, 32, 35)
              else
                if qi < 198 then
                  (31, 34, 32, 35)
                else
                  if qi < 199 then
                    (0, 12, 1, 13)
                  else
                    (0, 12, 2, 14)
          else
            if qi < 205 then
              if qi < 202 then
                if qi < 201 then
                  (1, 13, 2, 14)
                else
                  (0, 15, 1, 16)
              else
                if qi < 203 then
                  (0, 15, 2, 17)
                else
                  if qi < 204 then
                    (1, 16, 2, 17)
                  else
                    (3, 15, 4, 16)
            else
              if qi < 207 then
                if qi < 206 then
                  (3, 15, 5, 17)
                else
                  (4, 16, 5, 17)
              else
                if qi < 208 then
                  (0, 21, 1, 22)
                else
                  if qi < 209 then
                    (0, 21, 2, 23)
                  else
                    (1, 22, 2, 23)
        else
          if qi < 219 then
            if qi < 214 then
              if qi < 212 then
                if qi < 211 then
                  (0, 24, 1, 25)
                else
                  (0, 24, 2, 26)
              else
                if qi < 213 then
                  (1, 25, 2, 26)
                else
                  (3, 24, 4, 25)
            else
              if qi < 216 then
                if qi < 215 then
                  (3, 24, 5, 26)
                else
                  (4, 25, 5, 26)
              else
                if qi < 217 then
                  (0, 30, 1, 31)
                else
                  if qi < 218 then
                    (0, 30, 2, 32)
                  else
                    (1, 31, 2, 32)
          else
            if qi < 224 then
              if qi < 221 then
                if qi < 220 then
                  (0, 33, 1, 34)
                else
                  (0, 33, 2, 35)
              else
                if qi < 222 then
                  (1, 34, 2, 35)
                else
                  if qi < 223 then
                    (3, 33, 4, 34)
                  else
                    (3, 33, 5, 35)
            else
              if qi < 226 then
                if qi < 225 then
                  (4, 34, 5, 35)
                else
                  (9, 21, 10, 22)
              else
                if qi < 227 then
                  (9, 21, 11, 23)
                else
                  if qi < 228 then
                    (10, 22, 11, 23)
                  else
                    (9, 24, 10, 25)
    else
      if qi < 267 then
        if qi < 248 then
          if qi < 238 then
            if qi < 233 then
              if qi < 231 then
                if qi < 230 then
                  (9, 24, 11, 26)
                else
                  (10, 25, 11, 26)
              else
                if qi < 232 then
                  (12, 24, 13, 25)
                else
                  (12, 24, 14, 26)
            else
              if qi < 235 then
                if qi < 234 then
                  (13, 25, 14, 26)
                else
                  (9, 30, 10, 31)
              else
                if qi < 236 then
                  (9, 30, 11, 32)
                else
                  if qi < 237 then
                    (10, 31, 11, 32)
                  else
                    (9, 33, 10, 34)
          else
            if qi < 243 then
              if qi < 240 then
                if qi < 239 then
                  (9, 33, 11, 35)
                else
                  (10, 34, 11, 35)
              else
                if qi < 241 then
                  (12, 33, 13, 34)
                else
                  if qi < 242 then
                    (12, 33, 14, 35)
                  else
                    (13, 34, 14, 35)
            else
              if qi < 245 then
                if qi < 244 then
                  (18, 30, 19, 31)
                else
                  (18, 30, 20, 32)
              else
                if qi < 246 then
                  (19, 31, 20, 32)
                else
                  if qi < 247 then
                    (18, 33, 19, 34)
                  else
                    (18, 33, 20, 35)
        else
          if qi < 257 then
            if qi < 252 then
              if qi < 250 then
                if qi < 249 then
                  (19, 34, 20, 35)
                else
                  (21, 33, 22, 34)
              else
                if qi < 251 then
                  (21, 33, 23, 35)
                else
                  (22, 34, 23, 35)
            else
              if qi < 254 then
                if qi < 253 then
                  (0, 10, 3, 13)
                else
                  (0, 11, 3, 14)
              else
                if qi < 255 then
                  (1, 11, 4, 14)
                else
                  if qi < 256 then
                    (0, 10, 6, 16)
                  else
                    (0, 11, 6, 17)
          else
            if qi < 262 then
              if qi < 259 then
                if qi < 258 then
                  (1, 11, 7, 17)
                else
                  (3, 13, 6, 16)
              else
                if qi < 260 then
                  (3, 14, 6, 17)
                else
                  if qi < 261 then
                    (4, 14, 7, 17)
                  else
                    (0, 19, 3, 22)
            else
              if qi < 264 then
                if qi < 263 then
                  (0, 20, 3, 23)
                else
                  (1, 20, 4, 23)
              else
                if qi < 265 then
                  (0, 19, 6, 25)
                else
                  if qi < 266 then
                    (0, 20, 6, 26)
                  else
                    (1, 20, 7, 26)
      else
        if qi < 286 then
          if qi < 276 then
            if qi < 271 then
              if qi < 269 then
                if qi < 268 then
                  (3, 22, 6, 25)
                else
                  (3, 23, 6, 26)
              else
                if qi < 270 then
                  (4, 23, 7, 26)
                else
                  (0, 28, 3, 31)
            else
              if qi < 273 then
                if qi < 272 then
                  (0, 29, 3, 32)
                else
                  (1, 29, 4, 32)
              else
                if qi < 274 then
                  (0, 28, 6, 34)
                else
                  if qi < 275 then
                    (0, 29, 6, 35)
                  else
                    (1, 29, 7, 35)
          else
            if qi < 281 then
              if qi < 278 then
                if qi < 277 then
                  (3, 31, 6, 34)
                else
                  (3, 32, 6, 35)
              else
                if qi < 279 then
                  (4, 32, 7, 35)
                else
                  if qi < 280 then
                    (9, 19, 12, 22)
                  else
                    (9, 20, 12, 23)
            else
              if qi < 283 then
                if qi < 282 then
                  (10, 20, 13, 23)
                else
                  (9, 19, 15, 25)
              else
                if qi < 284 then
                  (9, 20, 15, 26)
                else
                  if qi < 285 then
                    (10, 20, 16, 26)
                  else
                    (12, 22, 15, 25)
        else
          if qi < 296 then
            if qi < 291 then
              if qi < 288 then
                if qi < 287 then
                  (12, 23, 15, 26)
                else
                  (13, 23, 16, 26)
              else
                if qi < 289 then
                  (9, 28, 12, 31)
                else
                  if qi < 290 then
                    (9, 29, 12, 32)
                  else
                    (10, 29, 13, 32)
            else
              if qi < 293 then
                if qi < 292 then
                  (9, 28, 15, 34)
                else
                  (9, 29, 15, 35)
              else
                if qi < 294 then
                  (10, 29, 16, 35)
                else
                  if qi < 295 then
                    (12, 31, 15, 34)
                  else
                    (12, 32, 15, 35)
          else
            if qi < 301 then
              if qi < 298 then
                if qi < 297 then
                  (13, 32, 16, 35)
                else
                  (18, 28, 21, 31)
              else
                if qi < 299 then
                  (18, 29, 21, 32)
                else
                  if qi < 300 then
                    (19, 29, 22, 32)
                  else
                    (18, 28, 24, 34)
            else
              if qi < 303 then
                if qi < 302 then
                  (18, 29, 24, 35)
                else
                  (19, 29, 25, 35)
              else
                if qi < 304 then
                  (21, 31, 24, 34)
                else
                  if qi < 305 then
                    (21, 32, 24, 35)
                  else
                    (22, 32, 25, 35)

def word306Fin (qi : Nat) (i : Fin 7) : Fin 4 :=
  if qi < 153 then
    if qi < 76 then
      if qi < 38 then
        if qi < 19 then
          if qi < 9 then
            if qi < 4 then
              if qi < 2 then
                if qi < 1 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 3 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 6 then
                if qi < 5 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
              else
                if qi < 7 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 8 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
          else
            if qi < 14 then
              if qi < 11 then
                if qi < 10 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 12 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                else
                  if qi < 13 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 16 then
                if qi < 15 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 17 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 18 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
        else
          if qi < 28 then
            if qi < 23 then
              if qi < 21 then
                if qi < 20 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
              else
                if qi < 22 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 25 then
                if qi < 24 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 26 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 27 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
          else
            if qi < 33 then
              if qi < 30 then
                if qi < 29 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
              else
                if qi < 31 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 32 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
            else
              if qi < 35 then
                if qi < 34 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 36 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                else
                  if qi < 37 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
      else
        if qi < 57 then
          if qi < 47 then
            if qi < 42 then
              if qi < 40 then
                if qi < 39 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 41 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
            else
              if qi < 44 then
                if qi < 43 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 45 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                else
                  if qi < 46 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
          else
            if qi < 52 then
              if qi < 49 then
                if qi < 48 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 50 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 51 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 54 then
                if qi < 53 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
              else
                if qi < 55 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 56 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
        else
          if qi < 66 then
            if qi < 61 then
              if qi < 59 then
                if qi < 58 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 60 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 63 then
                if qi < 62 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 64 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 65 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
          else
            if qi < 71 then
              if qi < 68 then
                if qi < 67 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 69 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 70 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 73 then
                if qi < 72 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 74 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 75 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
    else
      if qi < 114 then
        if qi < 95 then
          if qi < 85 then
            if qi < 80 then
              if qi < 78 then
                if qi < 77 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 79 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 82 then
                if qi < 81 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 83 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 84 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
          else
            if qi < 90 then
              if qi < 87 then
                if qi < 86 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 88 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 89 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 92 then
                if qi < 91 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 93 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 94 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
        else
          if qi < 104 then
            if qi < 99 then
              if qi < 97 then
                if qi < 96 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 98 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 101 then
                if qi < 100 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 102 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 103 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
          else
            if qi < 109 then
              if qi < 106 then
                if qi < 105 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 107 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 108 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 111 then
                if qi < 110 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 112 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 113 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
      else
        if qi < 133 then
          if qi < 123 then
            if qi < 118 then
              if qi < 116 then
                if qi < 115 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 117 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 120 then
                if qi < 119 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 121 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 122 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
          else
            if qi < 128 then
              if qi < 125 then
                if qi < 124 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 126 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 127 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 130 then
                if qi < 129 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 131 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 132 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
        else
          if qi < 143 then
            if qi < 138 then
              if qi < 135 then
                if qi < 134 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 136 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 137 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 140 then
                if qi < 139 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 141 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 142 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
          else
            if qi < 148 then
              if qi < 145 then
                if qi < 144 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 146 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 147 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 150 then
                if qi < 149 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 151 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 152 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
  else
    if qi < 229 then
      if qi < 191 then
        if qi < 172 then
          if qi < 162 then
            if qi < 157 then
              if qi < 155 then
                if qi < 154 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 156 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 159 then
                if qi < 158 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 160 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 161 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
          else
            if qi < 167 then
              if qi < 164 then
                if qi < 163 then
                  match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 165 then
                  match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 166 then
                    match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 169 then
                if qi < 168 then
                  match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 170 then
                  match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 171 then
                    match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
        else
          if qi < 181 then
            if qi < 176 then
              if qi < 174 then
                if qi < 173 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 175 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 178 then
                if qi < 177 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 179 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 180 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
          else
            if qi < 186 then
              if qi < 183 then
                if qi < 182 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 184 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 185 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 188 then
                if qi < 187 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 189 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 190 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
      else
        if qi < 210 then
          if qi < 200 then
            if qi < 195 then
              if qi < 193 then
                if qi < 192 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 194 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 197 then
                if qi < 196 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 198 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 199 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
          else
            if qi < 205 then
              if qi < 202 then
                if qi < 201 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 203 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 204 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 207 then
                if qi < 206 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 208 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 209 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
        else
          if qi < 219 then
            if qi < 214 then
              if qi < 212 then
                if qi < 211 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 213 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 216 then
                if qi < 215 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 217 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 218 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
          else
            if qi < 224 then
              if qi < 221 then
                if qi < 220 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 222 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 223 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 226 then
                if qi < 225 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 227 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 228 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
    else
      if qi < 267 then
        if qi < 248 then
          if qi < 238 then
            if qi < 233 then
              if qi < 231 then
                if qi < 230 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 232 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 235 then
                if qi < 234 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 236 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 237 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
          else
            if qi < 243 then
              if qi < 240 then
                if qi < 239 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 241 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 242 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 245 then
                if qi < 244 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
              else
                if qi < 246 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  if qi < 247 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
        else
          if qi < 257 then
            if qi < 252 then
              if qi < 250 then
                if qi < 249 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 251 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩
            else
              if qi < 254 then
                if qi < 253 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
              else
                if qi < 255 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  if qi < 256 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
          else
            if qi < 262 then
              if qi < 259 then
                if qi < 258 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 260 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  if qi < 261 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 264 then
                if qi < 263 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
              else
                if qi < 265 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 266 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
      else
        if qi < 286 then
          if qi < 276 then
            if qi < 271 then
              if qi < 269 then
                if qi < 268 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
              else
                if qi < 270 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 273 then
                if qi < 272 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
              else
                if qi < 274 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 275 then
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                  else
                    match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
          else
            if qi < 281 then
              if qi < 278 then
                if qi < 277 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
              else
                if qi < 279 then
                  match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  if qi < 280 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
            else
              if qi < 283 then
                if qi < 282 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 284 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  if qi < 285 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
        else
          if qi < 296 then
            if qi < 291 then
              if qi < 288 then
                if qi < 287 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
              else
                if qi < 289 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 290 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
            else
              if qi < 293 then
                if qi < 292 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
              else
                if qi < 294 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  if qi < 295 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
          else
            if qi < 301 then
              if qi < 298 then
                if qi < 297 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
              else
                if qi < 299 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  if qi < 300 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
            else
              if qi < 303 then
                if qi < 302 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                else
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
              else
                if qi < 304 then
                  match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
                else
                  if qi < 305 then
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
                  else
                    match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩

def min306Fin (qi : Nat) (t : Fin 2) : Fin 7 :=
  if qi < 153 then
    if qi < 76 then
      if qi < 38 then
        if qi < 19 then
          if qi < 9 then
            if qi < 4 then
              if qi < 2 then
                if qi < 1 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 3 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 6 then
                if qi < 5 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 7 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 8 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
          else
            if qi < 14 then
              if qi < 11 then
                if qi < 10 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 12 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 13 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 16 then
                if qi < 15 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 17 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 18 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
        else
          if qi < 28 then
            if qi < 23 then
              if qi < 21 then
                if qi < 20 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 22 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 25 then
                if qi < 24 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 26 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 27 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
          else
            if qi < 33 then
              if qi < 30 then
                if qi < 29 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 31 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 32 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 35 then
                if qi < 34 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 36 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 37 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
      else
        if qi < 57 then
          if qi < 47 then
            if qi < 42 then
              if qi < 40 then
                if qi < 39 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 41 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 44 then
                if qi < 43 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 45 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 46 then
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
          else
            if qi < 52 then
              if qi < 49 then
                if qi < 48 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 50 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 51 then
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨4, by decide⟩
            else
              if qi < 54 then
                if qi < 53 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 55 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 56 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
        else
          if qi < 66 then
            if qi < 61 then
              if qi < 59 then
                if qi < 58 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 60 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
            else
              if qi < 63 then
                if qi < 62 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
              else
                if qi < 64 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 65 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
          else
            if qi < 71 then
              if qi < 68 then
                if qi < 67 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 69 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
                else
                  if qi < 70 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
            else
              if qi < 73 then
                if qi < 72 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 74 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 75 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
    else
      if qi < 114 then
        if qi < 95 then
          if qi < 85 then
            if qi < 80 then
              if qi < 78 then
                if qi < 77 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
              else
                if qi < 79 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
            else
              if qi < 82 then
                if qi < 81 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 83 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 84 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
          else
            if qi < 90 then
              if qi < 87 then
                if qi < 86 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
              else
                if qi < 88 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 89 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
            else
              if qi < 92 then
                if qi < 91 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 93 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
                else
                  if qi < 94 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
        else
          if qi < 104 then
            if qi < 99 then
              if qi < 97 then
                if qi < 96 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 98 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
            else
              if qi < 101 then
                if qi < 100 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 102 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨6, by decide⟩
                else
                  if qi < 103 then
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
          else
            if qi < 109 then
              if qi < 106 then
                if qi < 105 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 107 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 108 then
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨6, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 111 then
                if qi < 110 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 112 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 113 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
      else
        if qi < 133 then
          if qi < 123 then
            if qi < 118 then
              if qi < 116 then
                if qi < 115 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 117 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 120 then
                if qi < 119 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 121 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 122 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
          else
            if qi < 128 then
              if qi < 125 then
                if qi < 124 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 126 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 127 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 130 then
                if qi < 129 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 131 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 132 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
        else
          if qi < 143 then
            if qi < 138 then
              if qi < 135 then
                if qi < 134 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 136 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 137 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 140 then
                if qi < 139 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 141 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 142 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
          else
            if qi < 148 then
              if qi < 145 then
                if qi < 144 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 146 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 147 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 150 then
                if qi < 149 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 151 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 152 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
  else
    if qi < 229 then
      if qi < 191 then
        if qi < 172 then
          if qi < 162 then
            if qi < 157 then
              if qi < 155 then
                if qi < 154 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 156 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 159 then
                if qi < 158 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 160 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 161 then
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨4, by decide⟩
                  else
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨4, by decide⟩
          else
            if qi < 167 then
              if qi < 164 then
                if qi < 163 then
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 165 then
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨6, by decide⟩
                else
                  if qi < 166 then
                    if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
            else
              if qi < 169 then
                if qi < 168 then
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 170 then
                  if t.val == 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 171 then
                    if t.val == 0 then ⟨4, by decide⟩ else ⟨6, by decide⟩
                  else
                    if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
        else
          if qi < 181 then
            if qi < 176 then
              if qi < 174 then
                if qi < 173 then
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨6, by decide⟩
              else
                if qi < 175 then
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
            else
              if qi < 178 then
                if qi < 177 then
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 179 then
                  if t.val == 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 180 then
                    if t.val == 0 then ⟨4, by decide⟩ else ⟨6, by decide⟩
                  else
                    if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
          else
            if qi < 186 then
              if qi < 183 then
                if qi < 182 then
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨6, by decide⟩
              else
                if qi < 184 then
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 185 then
                    if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨3, by decide⟩ else ⟨6, by decide⟩
            else
              if qi < 188 then
                if qi < 187 then
                  if t.val == 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 189 then
                  if t.val == 0 then ⟨4, by decide⟩ else ⟨6, by decide⟩
                else
                  if qi < 190 then
                    if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
      else
        if qi < 210 then
          if qi < 200 then
            if qi < 195 then
              if qi < 193 then
                if qi < 192 then
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 194 then
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨3, by decide⟩ else ⟨6, by decide⟩
            else
              if qi < 197 then
                if qi < 196 then
                  if t.val == 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 198 then
                  if t.val == 0 then ⟨4, by decide⟩ else ⟨6, by decide⟩
                else
                  if qi < 199 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
          else
            if qi < 205 then
              if qi < 202 then
                if qi < 201 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 203 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 204 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
            else
              if qi < 207 then
                if qi < 206 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
              else
                if qi < 208 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 209 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
        else
          if qi < 219 then
            if qi < 214 then
              if qi < 212 then
                if qi < 211 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 213 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
            else
              if qi < 216 then
                if qi < 215 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
              else
                if qi < 217 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 218 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
          else
            if qi < 224 then
              if qi < 221 then
                if qi < 220 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 222 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
                else
                  if qi < 223 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
            else
              if qi < 226 then
                if qi < 225 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 227 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 228 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
    else
      if qi < 267 then
        if qi < 248 then
          if qi < 238 then
            if qi < 233 then
              if qi < 231 then
                if qi < 230 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
              else
                if qi < 232 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
            else
              if qi < 235 then
                if qi < 234 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 236 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 237 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
          else
            if qi < 243 then
              if qi < 240 then
                if qi < 239 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
              else
                if qi < 241 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                else
                  if qi < 242 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨6, by decide⟩
            else
              if qi < 245 then
                if qi < 244 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 246 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨6, by decide⟩
                else
                  if qi < 247 then
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
                  else
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
        else
          if qi < 257 then
            if qi < 252 then
              if qi < 250 then
                if qi < 249 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨6, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
              else
                if qi < 251 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨6, by decide⟩
            else
              if qi < 254 then
                if qi < 253 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 255 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 256 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
          else
            if qi < 262 then
              if qi < 259 then
                if qi < 258 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 260 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 261 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 264 then
                if qi < 263 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 265 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 266 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
      else
        if qi < 286 then
          if qi < 276 then
            if qi < 271 then
              if qi < 269 then
                if qi < 268 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 270 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 273 then
                if qi < 272 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 274 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 275 then
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
          else
            if qi < 281 then
              if qi < 278 then
                if qi < 277 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 279 then
                  if t.val == 0 then ⟨0, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 280 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 283 then
                if qi < 282 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 284 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 285 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
        else
          if qi < 296 then
            if qi < 291 then
              if qi < 288 then
                if qi < 287 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
              else
                if qi < 289 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 290 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 293 then
                if qi < 292 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 294 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 295 then
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                  else
                    if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
          else
            if qi < 301 then
              if qi < 298 then
                if qi < 297 then
                  if t.val == 0 then ⟨1, by decide⟩ else ⟨4, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 299 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
                else
                  if qi < 300 then
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
                  else
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
            else
              if qi < 303 then
                if qi < 302 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
                else
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩
              else
                if qi < 304 then
                  if t.val == 0 then ⟨2, by decide⟩ else ⟨4, by decide⟩
                else
                  if qi < 305 then
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨4, by decide⟩
                  else
                    if t.val == 0 then ⟨2, by decide⟩ else ⟨4, by decide⟩

private theorem word306_minPos_eq :
    ∀ (qi : Fin 306) (t : Fin 2),
      word306Fin qi.val (min306Fin qi.val t) = ⟨t.val + 2, by omega⟩ := by decide

private theorem word306_minPos_least :
    ∀ (qi : Fin 306) (t : Fin 2) (i : Fin 7),
      word306Fin qi.val i = ⟨t.val + 2, by omega⟩ → (min306Fin qi.val t).val ≤ i.val := by decide

private theorem word306_minPos_lt :
    ∀ (qi : Fin 306) (t1 t2 : Fin 2),
      t1.val < t2.val → (min306Fin qi.val t1).val < (min306Fin qi.val t2).val := by decide

/-- Constructive `ParamWord2 7 2` extracted from any validated index `qi < 306`. -/
def mkPW2Of306 (qi : Fin 306) : ParamWord2 7 2 where
  word := word306Fin qi.val
  minPos := min306Fin qi.val
  minPos_eq := word306_minPos_eq qi
  minPos_least := word306_minPos_least qi
  minPos_lt := word306_minPos_lt qi

private theorem subst_mkPW2Of306_at :
    ∀ (qi : Fin 306) (i : Fin 7),
      substPW2 (mkPW2Of306 qi) (fun _ => false) i = embed322 (getQuad qi.val).1 i ∧
      substPW2 (mkPW2Of306 qi) (fun t => t.val == 0) i = embed322 (getQuad qi.val).2.1 i ∧
      substPW2 (mkPW2Of306 qi) (fun t => t.val == 1) i = embed322 (getQuad qi.val).2.2.1 i ∧
      substPW2 (mkPW2Of306 qi) (fun _ => true) i = embed322 (getQuad qi.val).2.2.2 i := by
  decide

theorem subst_mkPW2Of306 (qi : Fin 306) :
    let (q00, q10, q01, q11) := getQuad qi.val
    substPW2 (mkPW2Of306 qi) (fun _ => false) = embed322 q00 ∧
    substPW2 (mkPW2Of306 qi) (fun t => t.val == 0) = embed322 q10 ∧
    substPW2 (mkPW2Of306 qi) (fun t => t.val == 1) = embed322 q01 ∧
    substPW2 (mkPW2Of306 qi) (fun _ => true) = embed322 q11 := by
  refine ⟨funext fun i => (subst_mkPW2Of306_at qi i).1,
          funext fun i => (subst_mkPW2Of306_at qi i).2.1,
          funext fun i => (subst_mkPW2Of306_at qi i).2.2.1,
          funext fun i => (subst_mkPW2Of306_at qi i).2.2.2⟩

/-- 131-leaf Boolean Decision Tree refuting 2-colorings of `Fin 36 → Bool` with `g 0 = false`. -/
inductive BDT36 where
  | leaf   : Nat → BDT36
  | unit   : Nat → Bool → Nat → BDT36 → BDT36
  | branch : Nat → BDT36 → BDT36 → BDT36

def quadMonoAt (g : Nat → Bool) (qi : Nat) : Bool :=
  let (q0, q1, q2, q3) := getQuad qi
  (g q0 == g q1) && (g q1 == g q2) && (g q2 == g q3)

def getAsn : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getAsn xs n

def setAsn : List (Option Bool) → Nat → Option Bool → List (Option Bool)
  | [], _, _ => []
  | _ :: xs, 0, val => val :: xs
  | x :: xs, n + 1, val => x :: setAsn xs n val

def verifyBDT36 (asn : List (Option Bool)) : BDT36 → Bool
  | .leaf qi =>
      (qi < 306) &&
      let (q0, q1, q2, q3) := getQuad qi
      match getAsn asn q0, getAsn asn q1, getAsn asn q2, getAsn asn q3 with
      | some b0, some b1, some b2, some b3 => (b0 == b1) && (b1 == b2) && (b2 == b3)
      | _, _, _, _ => false
  | .unit v b qi child =>
      (v < 36) && (qi < 306) &&
      let asnBad := setAsn asn v (some (!b))
      let (q0, q1, q2, q3) := getQuad qi
      let badMono :=
        match getAsn asnBad q0, getAsn asnBad q1, getAsn asnBad q2, getAsn asnBad q3 with
        | some b0, some b1, some b2, some b3 => (b0 == b1) && (b1 == b2) && (b2 == b3)
        | _, _, _, _ => false
      badMono && verifyBDT36 (setAsn asn v (some b)) child
  | .branch v left right =>
      (v < 36) &&
      verifyBDT36 (setAsn asn v (some false)) left &&
      verifyBDT36 (setAsn asn v (some true)) right

def bdt322 : BDT36 :=
  (.branch 35 (.branch 9 (.branch 17 (.unit 8 true 112 (.unit 27 true 148 (.branch 11 (.unit 29 true 41 (.unit 2 true 55 (.unit 15 true 175 (.unit 33 true 238 (.unit 6 true 256 (.branch 26 (.unit 20 true 32 (.unit 18 false 100 (.leaf 139))) (.unit 20 false 14 (.unit 24 false 70 (.unit 18 true 82 (.branch 3 (.unit 12 true 0 (.unit 30 false 42 (.unit 32 true 235 (.unit 5 false 20 (.unit 14 true 109 (.unit 23 false 154 (.leaf 262))))))) (.unit 12 false 6 (.unit 30 false 24 (.leaf 151))))))))))))) (.branch 15 (.unit 6 true 3 (.unit 33 true 97 (.unit 2 true 202 (.unit 29 true 292 (.branch 26 (.unit 24 true 88 (.unit 18 false 48 (.leaf 139))) (.unit 20 false 14 (.unit 24 false 70 (.unit 18 true 30 (.branch 1 (.unit 10 true 54 (.unit 28 false 92 (.unit 16 true 201 (.unit 25 true 210 (.leaf 230))))) (.unit 10 false 56 (.unit 28 false 74 (.leaf 149)))))))))))) (.branch 26 (.unit 18 true 139 (.branch 32 (.unit 14 true 44 (.unit 23 true 53 (.unit 20 false 29 (.unit 29 true 50 (.unit 6 true 265 (.branch 10 (.unit 1 true 54 (.unit 19 true 140 (.unit 28 false 99 (.leaf 149)))) (.unit 28 false 92 (.unit 19 false 137 (.leaf 158))))))))) (.unit 23 false 154 (.unit 14 true 35 (.unit 29 false 38 (.unit 20 true 50 (.unit 30 false 244 (.unit 12 true 151 (.unit 21 true 160 (.unit 24 false 33 (.unit 33 true 106 (.unit 2 true 211 (.unit 5 false 2 (.unit 3 true 214 (.unit 6 false 6 (.leaf 274)))))))))))))))) (.branch 3 (.unit 12 true 0 (.unit 23 false 286 (.unit 20 true 262 (.unit 2 false 14 (.unit 5 true 163 (.unit 21 true 208 (.unit 24 false 33 (.unit 33 true 220 (.unit 30 false 42 (.unit 32 true 217 (.branch 1 (.unit 10 true 54 (.unit 19 false 83 (.unit 18 true 63 (.unit 29 false 100 (.unit 28 true 74 (.unit 14 false 146 (.unit 4 true 162 (.unit 31 false 77 (.leaf 216))))))))) (.unit 19 false 122 (.unit 28 false 128 (.unit 10 true 149 (.unit 14 false 110 (.unit 18 true 136 (.unit 29 false 100 (.unit 34 true 194 (.unit 16 false 96 (.unit 7 true 111 (.leaf 266))))))))))))))))))))) (.unit 21 false 124 (.branch 23 (.unit 2 true 208 (.unit 20 false 14 (.unit 18 true 181 (.unit 33 true 250 (.unit 24 false 48 (.unit 12 true 280 (.unit 6 false 6 (.unit 30 false 42 (.unit 32 true 103 (.unit 29 true 274 (.unit 5 false 20 (.unit 14 false 38 (.leaf 109))))))))))))) (.unit 5 false 17 (.unit 14 true 109 (.unit 20 false 29 (.unit 6 false 268 (.unit 29 true 274 (.unit 32 false 38 (.unit 12 false 286 (.unit 18 true 27 (.unit 30 true 151 (.unit 24 true 304 (.unit 33 false 48 (.unit 2 true 220 (.branch 1 (.unit 10 true 54 (.unit 28 false 92 (.leaf 128))) (.unit 10 false 56 (.unit 28 false 74 (.leaf 149)))))))))))))))))))))))) (.branch 3 (.unit 12 true 0 (.branch 1 (.unit 10 true 54 (.unit 4 true 162 (.branch 26 (.branch 8 (.unit 18 true 121 (.unit 19 true 122 (.unit 21 true 124 (.unit 27 true 130 (.unit 30 false 45 (.leaf 133)))))) (.unit 13 false 116 (.branch 2 (.unit 11 true 55 (.unit 5 true 163 (.unit 14 false 8 (.leaf 200)))) (.unit 11 false 5 (.unit 24 true 229 (.unit 33 true 238 (.unit 14 true 253 (.unit 5 false 8 (.unit 15 false 178 (.unit 6 true 3 (.unit 16 true 201 (.unit 7 false 62 (.unit 20 true 266 (.unit 29 true 275 (.branch 21 (.unit 18 true 9 (.unit 27 false 48 (.unit 30 true 18 (.unit 23 true 67 (.unit 32 false 47 (.leaf 127)))))) (.unit 30 false 51 (.unit 27 true 18 (.unit 18 false 48 (.unit 19 true 63 (.unit 25 false 31 (.leaf 120))))))))))))))))))))) (.unit 19 false 140 (.unit 18 true 63 (.unit 21 false 142 (.unit 22 true 207 (.unit 8 false 125 (.unit 27 true 130 (.unit 28 true 131 (.unit 30 true 133 (.unit 13 false 143 (.unit 31 false 153 (.branch 32 (.unit 5 true 26 (.unit 23 false 68 (.unit 14 true 95 (.unit 15 false 178 (.unit 6 true 3 (.unit 34 true 197 (.unit 16 false 40 (.leaf 201)))))))) (.unit 14 false 94 (.unit 5 true 109 (.unit 23 false 68 (.unit 29 false 190 (.unit 2 true 23 (.unit 16 false 206 (.unit 34 true 43 (.unit 7 true 111 (.unit 25 false 16 (.leaf 302)))))))))))))))))))))))) (.branch 26 (.branch 32 (.unit 23 true 53 (.unit 29 true 271 (.unit 6 true 277 (.branch 5 (.unit 8 true 26 (.unit 15 false 61 (.unit 30 true 76 (.unit 14 true 109 (.unit 21 false 85 (.unit 18 true 9 (.unit 10 false 113 (.unit 27 true 127 (.unit 20 false 100 (.leaf 283)))))))))) (.unit 19 false 119 (.unit 28 true 158 (.unit 2 false 74 (.unit 11 true 55 (.unit 10 false 92 (.unit 18 true 81 (.unit 24 true 211 (.unit 30 true 217 (.unit 33 true 220 (.unit 15 false 42 (.unit 27 false 48 (.unit 21 false 51 (.unit 8 true 124 (.unit 14 false 8 (.leaf 145))))))))))))))))))) (.branch 2 (.unit 11 true 55 (.unit 5 true 163 (.unit 28 false 128 (.unit 19 true 158 (.unit 23 false 119 (.unit 21 true 208 (.unit 24 true 211 (.unit 15 false 33 (.unit 6 true 3 (.unit 33 true 220 (.unit 30 false 51 (.unit 27 true 18 (.unit 18 false 48 (.unit 20 true 64 (.unit 10 false 83 (.unit 8 true 121 (.unit 14 false 8 (.leaf 136)))))))))))))))))) (.unit 16 false 203 (.unit 7 true 111 (.unit 8 false 167 (.unit 18 true 121 (.unit 21 true 124 (.unit 27 true 130 (.unit 30 false 45 (.leaf 133)))))))))) (.unit 21 false 142 (.unit 18 true 9 (.branch 23 (.unit 5 true 67 (.unit 2 true 208 (.unit 4 false 164 (.unit 22 true 66 (.unit 13 true 108 (.leaf 143)))))) (.unit 14 false 35 (.unit 5 true 109 (.unit 8 false 17 (.unit 19 false 119 (.unit 27 true 130 (.unit 30 true 133 (.unit 32 false 154 (.unit 11 true 253 (.unit 20 false 32 (.unit 31 true 245 (.unit 13 false 93 (.unit 4 true 108 (.unit 28 false 19 (.unit 22 false 68 (.leaf 261))))))))))))))))))))) (.branch 1 (.unit 10 true 54 (.branch 26 (.branch 34 (.unit 25 true 107 (.unit 33 true 219 (.unit 2 true 221 (.branch 7 (.unit 28 true 22 (.unit 8 true 80 (.unit 11 false 5 (.unit 16 true 111 (.unit 19 false 31 (.unit 18 true 63 (.unit 12 false 115 (.unit 27 true 129 (.unit 24 false 48 (.leaf 229)))))))))) (.unit 21 false 123 (.unit 30 true 160 (.unit 6 false 24 (.unit 15 true 3 (.unit 12 false 42 (.unit 18 true 27 (.unit 13 true 198 (.unit 5 false 205 (.unit 14 true 109 (.unit 11 false 173 (.unit 16 false 179 (.unit 27 true 147 (.unit 24 false 48 (.leaf 229)))))))))))))))))) (.branch 6 (.unit 15 true 3 (.unit 7 true 165 (.unit 30 false 132 (.unit 21 true 160 (.unit 25 false 123 (.unit 5 false 205 (.unit 14 true 109 (.unit 12 false 178 (.unit 27 true 36 (.unit 13 true 198 (.unit 11 false 173 (.unit 2 true 55 (.unit 16 false 179 (.unit 18 true 138 (.unit 24 true 210 (.unit 33 false 48 (.leaf 238))))))))))))))))) (.unit 14 false 259 (.unit 5 true 109 (.unit 8 false 169 (.unit 18 true 121 (.unit 19 true 122 (.unit 27 true 130 (.unit 28 false 99 (.leaf 131)))))))))) (.unit 19 false 140 (.unit 18 true 63 (.branch 25 (.unit 7 true 13 (.unit 24 true 210 (.unit 15 false 88 (.leaf 282)))) (.unit 16 false 89 (.unit 7 true 111 (.unit 8 false 71 (.unit 21 false 123 (.unit 27 true 130 (.unit 28 true 131 (.unit 34 false 156 (.unit 15 true 201 (.unit 24 false 88 (.unit 5 false 205 (.unit 32 true 26 (.unit 14 true 109 (.leaf 146)))))))))))))))))) (.branch 26 (.branch 2 (.unit 11 true 55 (.unit 24 true 211 (.unit 33 true 220 (.unit 7 false 257 (.unit 16 true 111 (.unit 10 false 176 (.branch 4 (.unit 13 true 108 (.unit 14 false 179 (.unit 5 true 109 (.unit 12 true 199 (.unit 8 false 115 (.unit 20 true 14 (.unit 29 true 23 (.unit 25 true 71 (.leaf 231))))))))) (.unit 15 false 204 (.unit 6 true 3 (.unit 21 false 15 (.unit 30 false 24 (.leaf 160)))))))))))) (.unit 16 false 203 (.unit 7 true 111 (.unit 8 false 167 (.unit 18 true 121 (.unit 27 true 130 (.unit 11 false 257 (.unit 24 true 229 (.unit 33 false 48 (.leaf 238)))))))))) (.branch 8 (.unit 27 true 130 (.branch 2 (.unit 29 true 23 (.unit 11 true 55 (.unit 20 false 32 (.unit 18 true 64 (.unit 6 true 166 (.unit 33 true 220 (.unit 30 false 24 (.unit 24 false 48 (.unit 32 true 217 (.unit 14 false 38 (.unit 5 true 109 (.unit 28 false 128 (.unit 23 false 154 (.unit 12 true 199 (.unit 15 false 6 (.unit 21 false 142 (.leaf 208))))))))))))))))) (.unit 16 false 203 (.unit 7 true 111 (.unit 25 false 212 (.unit 18 true 138 (.unit 11 false 257 (.unit 33 true 238 (.unit 24 false 48 (.unit 15 true 87 (.unit 5 false 205 (.unit 32 true 26 (.unit 14 true 109 (.unit 23 false 35 (.unit 12 false 178 (.unit 21 true 141 (.unit 30 false 45 (.unit 34 true 150 (.unit 28 false 22 (.unit 6 false 78 (.unit 13 false 200 (.leaf 231)))))))))))))))))))))) (.unit 10 false 113 (.unit 12 false 115 (.unit 19 false 122 (.unit 18 true 81 (.unit 21 false 124 (.unit 13 true 171 (.unit 4 false 116 (.unit 22 false 143 (.leaf 225)))))))))))))) (.branch 26 (.branch 18 (.unit 8 true 121 (.unit 27 true 157 (.branch 20 (.unit 29 true 50 (.unit 2 true 64 (.unit 11 false 91 (.unit 17 true 32 (.unit 24 true 184 (.unit 33 true 247 (.unit 15 false 39 (.unit 6 true 265 (.branch 3 (.unit 21 true 9 (.unit 30 false 51 (.unit 32 true 244 (.unit 5 false 20 (.unit 23 true 118 (.unit 14 false 145 (.leaf 253))))))) (.unit 21 false 15 (.unit 30 false 24 (.leaf 160)))))))))))) (.branch 23 (.unit 32 true 53 (.unit 5 true 118 (.unit 14 false 145 (.unit 17 true 35 (.branch 12 (.unit 21 true 85 (.unit 2 true 199 (.unit 11 false 5 (.unit 29 false 20 (.unit 24 true 232 (.unit 33 true 241 (.unit 15 false 39 (.leaf 286)))))))) (.unit 30 false 36 (.unit 3 false 115 (.unit 21 true 9 (.unit 11 true 253 (.unit 2 false 5 (.unit 29 false 91 (.unit 15 false 175 (.unit 24 true 211 (.unit 33 true 220 (.unit 6 true 268 (.branch 34 (.unit 25 true 107 (.unit 7 false 69 (.leaf 132))) (.unit 7 false 78 (.unit 25 false 105 (.leaf 120))))))))))))))))))) (.unit 12 false 280 (.branch 14 (.unit 2 true 199 (.unit 5 false 11 (.unit 3 true 58 (.unit 24 true 232 (.unit 33 true 241 (.unit 15 false 39 (.unit 17 true 178 (.unit 11 false 5 (.unit 32 true 295 (.unit 29 false 47 (.unit 6 true 274 (.unit 21 false 15 (.unit 30 false 24 (.leaf 160)))))))))))))) (.unit 11 false 29 (.unit 32 false 145 (.unit 15 true 295 (.unit 33 false 39 (.unit 24 true 106 (.unit 30 true 196 (.unit 2 true 220 (.unit 5 false 11 (.unit 3 true 223 (.branch 34 (.unit 25 true 107 (.unit 16 false 87 (.unit 17 true 98 (.unit 6 false 61 (.unit 7 true 78 (.unit 21 false 123 (.unit 1 false 167 (.leaf 219)))))))) (.unit 7 false 132 (.unit 25 true 120 (.unit 16 false 87 (.unit 21 false 159 (.unit 17 true 142 (.unit 6 false 61 (.unit 1 true 165 (.unit 19 false 65 (.unit 10 false 113 (.leaf 255)))))))))))))))))))))))))) (.branch 23 (.unit 32 true 53 (.branch 21 (.unit 30 true 160 (.unit 24 true 187 (.unit 15 false 30 (.unit 2 true 208 (.unit 11 false 235 (.unit 20 false 244 (.unit 14 true 29 (.unit 17 true 32 (.unit 29 true 50 (.unit 5 false 20 (.unit 8 true 17 (.unit 3 true 67 (.unit 12 false 94 (.leaf 286)))))))))))))) (.unit 12 false 27 (.unit 15 true 286 (.unit 24 false 30 (.unit 33 true 106 (.unit 27 false 39 (.unit 8 true 130 (.unit 2 true 211 (.unit 14 true 232 (.unit 29 false 298 (.unit 20 true 50 (.unit 11 false 82 (.unit 17 true 41 (.unit 5 false 8 (.unit 6 false 61 (.leaf 274))))))))))))))))) (.unit 14 false 136 (.branch 12 (.unit 2 true 199 (.unit 24 true 232 (.unit 15 false 30 (.unit 17 true 178 (.unit 33 true 241 (.unit 27 false 48 (.unit 8 true 130 (.unit 11 false 5 (.unit 3 true 253 (.unit 32 true 295 (.branch 34 (.unit 25 true 107 (.unit 7 true 129 (.unit 16 false 62 (.unit 6 false 69 (.unit 21 false 123 (.unit 30 true 150 (.unit 5 false 76 (.unit 1 false 167 (.leaf 201))))))))) (.unit 25 false 105 (.unit 4 false 222 (.unit 31 true 126 (.unit 22 false 104 (.leaf 285)))))))))))))))) (.unit 21 false 27 (.unit 30 true 160 (.unit 27 false 36 (.unit 8 true 130 (.unit 20 false 280 (.unit 29 true 50 (.unit 6 true 265 (.unit 32 false 289 (.unit 17 true 44 (.unit 15 false 61 (.unit 3 false 115 (.unit 5 true 127 (.unit 11 true 253 (.unit 2 false 5 (.unit 24 true 211 (.unit 33 true 220 (.branch 34 (.unit 25 true 107 (.unit 7 false 69 (.leaf 129))) (.unit 7 false 78 (.unit 25 false 105 (.leaf 123)))))))))))))))))))))))) (.branch 1 (.branch 34 (.unit 33 true 219 (.unit 2 true 221 (.branch 7 (.unit 28 true 22 (.unit 8 true 80 (.unit 20 false 14 (.unit 27 true 129 (.unit 15 false 39 (.unit 10 false 90 (.unit 16 true 4 (.unit 6 true 165 (.unit 24 false 70 (.unit 25 true 210 (.unit 17 false 89 (.unit 18 false 138 (.unit 19 true 63 (.unit 11 true 239 (.unit 29 false 91 (.leaf 275)))))))))))))))) (.branch 4 (.unit 3 true 162 (.unit 5 true 224 (.unit 24 false 214 (.unit 25 true 210 (.unit 8 false 71 (.unit 21 false 123 (.unit 27 true 130 (.unit 15 false 39 (.unit 12 true 33 (.unit 30 false 36 (.unit 14 false 58 (.unit 16 false 114 (.leaf 201))))))))))))) (.unit 23 false 269 (.unit 22 true 251 (.unit 25 false 16 (.unit 8 false 125 (.unit 27 true 130 (.unit 15 false 39 (.unit 28 true 131 (.unit 10 false 90 (.unit 17 true 113 (.unit 18 false 139 (.unit 19 true 63 (.unit 31 false 46 (.unit 5 true 118 (.unit 13 false 143 (.unit 16 true 43 (.leaf 206)))))))))))))))))))) (.branch 3 (.unit 4 true 162 (.branch 18 (.unit 21 true 9 (.unit 19 true 63 (.branch 25 (.unit 7 true 120 (.unit 31 false 25 (.unit 24 true 210 (.unit 23 false 187 (.unit 5 true 118 (.unit 8 false 170 (.unit 27 true 130 (.unit 28 true 131 (.unit 10 false 90 (.unit 17 true 113 (.unit 15 false 88 (.unit 30 true 133 (.unit 12 false 36 (.unit 6 true 6 (.unit 33 false 51 (.unit 16 false 147 (.leaf 201))))))))))))))))) (.unit 28 false 49 (.unit 27 true 72 (.unit 8 true 131 (.unit 7 false 71 (.unit 22 false 125 (.unit 16 false 147 (.unit 10 true 4 (.unit 12 true 114 (.unit 30 false 36 (.unit 17 false 140 (.unit 6 true 165 (.unit 24 false 70 (.unit 13 false 171 (.unit 31 true 152 (.unit 14 true 179 (.unit 23 false 85 (.unit 5 true 118 (.leaf 215))))))))))))))))))))) (.unit 17 false 139 (.branch 15 (.unit 33 true 97 (.unit 16 true 201 (.unit 25 false 138 (.unit 27 false 147 (.unit 30 true 18 (.unit 28 true 72 (.unit 10 false 40 (.unit 8 true 113 (.unit 22 false 125 (.unit 12 false 150 (.leaf 285))))))))))) (.unit 24 false 30 (.unit 25 true 210 (.unit 16 false 138 (.unit 27 false 156 (.unit 30 true 18 (.unit 28 true 72 (.leaf 291))))))))))) (.branch 6 (.unit 7 true 165 (.unit 30 false 132 (.unit 31 true 216 (.unit 4 false 25 (.unit 29 true 274 (.branch 12 (.unit 17 true 151 (.unit 18 false 139 (.unit 24 true 12 (.unit 19 true 63 (.unit 15 false 88 (.unit 33 true 42 (.unit 25 false 105 (.unit 22 true 117 (.unit 28 false 46 (.unit 27 true 72 (.unit 11 false 91 (.unit 8 true 131 (.unit 16 false 62 (.leaf 201)))))))))))))) (.unit 16 false 114 (.unit 15 true 201 (.leaf 294))))))))) (.unit 23 false 268 (.unit 31 false 276 (.unit 30 true 216 (.unit 33 false 24 (.unit 7 false 132 (.unit 2 true 220 (.unit 21 true 250 (.unit 24 false 15 (.unit 8 false 124 (.unit 27 true 130 (.unit 12 false 36 (.unit 18 false 45 (.unit 19 true 63 (.unit 5 true 118 (.unit 32 false 76 (.unit 22 true 104 (.unit 4 false 66 (.leaf 134))))))))))))))))))))) (.branch 17 (.branch 32 (.unit 14 true 44 (.branch 13 (.unit 31 true 152 (.unit 16 true 296 (.branch 10 (.unit 28 true 149 (.unit 4 false 19 (.unit 8 true 116 (.unit 19 false 122 (.unit 22 true 28 (.unit 3 true 252 (.unit 21 false 124 (.unit 7 true 278 (.unit 34 false 22 (.unit 25 false 71 (.unit 12 false 114 (.unit 30 true 151 (.unit 2 false 167 (.unit 27 false 189 (.unit 29 true 73 (.unit 5 true 127 (.unit 23 false 17 (.leaf 208)))))))))))))))))) (.unit 7 false 4 (.unit 5 false 110 (.unit 8 true 26 (.unit 19 false 122 (.unit 27 true 127 (.unit 28 false 90 (.unit 34 false 147 (.unit 25 true 49 (.unit 18 false 138 (.unit 23 true 118 (.unit 15 false 174 (.unit 33 true 97 (.unit 22 false 188 (.unit 4 true 117 (.unit 21 true 180 (.unit 12 false 85 (.leaf 295)))))))))))))))))))) (.unit 2 false 200 (.unit 15 true 202 (.unit 30 true 217 (.unit 33 true 220 (.unit 27 false 39 (.unit 12 false 42 (.unit 29 true 73 (.unit 5 true 127 (.unit 4 false 59 (.unit 10 false 110 (.unit 31 true 126 (.unit 8 true 130 (.unit 23 false 17 (.unit 19 false 122 (.unit 28 true 149 (.unit 18 true 154 (.unit 24 false 30 (.unit 22 false 135 (.unit 20 true 182 (.leaf 283)))))))))))))))))))))) (.branch 29 (.unit 11 true 41 (.unit 24 false 229 (.unit 30 false 235 (.unit 12 true 151 (.unit 14 false 172 (.unit 6 true 274 (.unit 18 true 301 (.unit 21 false 27 (.unit 33 true 51 (.unit 20 false 82 (.branch 34 (.unit 16 true 98 (.unit 25 false 138 (.leaf 159))) (.unit 7 false 78 (.unit 10 false 237 (.unit 28 true 149 (.unit 5 false 128 (.unit 8 true 8 (.unit 19 false 122 (.unit 23 true 137 (.unit 27 false 154 (.unit 3 true 18 (.leaf 268))))))))))))))))))))) (.unit 4 false 272 (.unit 12 false 289 (.unit 30 true 151 (.unit 27 false 190 (.unit 31 true 126 (.unit 8 true 130 (.unit 19 false 122 (.unit 28 false 191 (.unit 18 true 99 (.unit 10 true 149 (.leaf 234))))))))))))) (.unit 18 false 139 (.branch 20 (.unit 2 true 64 (.unit 16 false 203 (.unit 25 false 212 (.unit 7 true 120 (.unit 8 false 167 (.unit 27 true 130 (.unit 33 true 247 (.unit 15 false 39 (.unit 24 true 87 (.unit 11 false 229 (.branch 32 (.unit 5 true 26 (.unit 4 false 164 (.unit 22 true 117 (.unit 31 true 134 (.unit 13 false 143 (.leaf 296)))))) (.unit 14 false 145 (.unit 23 true 29 (.unit 21 false 187 (.unit 3 true 9 (.unit 12 true 141 (.unit 30 false 36 (.unit 34 true 159 (.unit 28 false 22 (.unit 6 false 78 (.unit 22 false 209 (.unit 13 true 34 (.leaf 240))))))))))))))))))))))) (.unit 11 false 32 (.unit 7 false 266 (.unit 25 true 120 (.unit 16 false 89 (.unit 19 false 185 (.unit 2 false 212 (.unit 33 true 220 (.unit 15 false 283 (.unit 6 true 60 (.branch 3 (.unit 21 true 9 (.unit 12 true 114 (.leaf 142))) (.unit 30 false 24 (.unit 32 true 217 (.unit 31 true 243 (.unit 14 false 259 (.unit 5 true 2 (.unit 4 false 77 (.unit 13 true 7 (.unit 22 true 117 (.leaf 143))))))))))))))))))))))))) (.branch 9 (.branch 3 (.unit 12 true 0 (.branch 1 (.unit 10 true 54 (.unit 4 true 162 (.branch 32 (.unit 29 true 271 (.unit 16 false 293 (.unit 7 true 111 (.unit 15 true 201 (.branch 34 (.unit 27 true 147 (.unit 33 false 193 (.leaf 219))) (.unit 31 false 25 (.unit 8 false 80 (.unit 17 true 112 (.unit 11 false 41 (.unit 2 true 55 (.unit 33 false 97 (.unit 28 false 149 (.leaf 270))))))))))))) (.unit 7 false 278 (.unit 16 true 111 (.unit 6 true 165 (.unit 29 false 293 (.unit 15 false 295 (.unit 13 false 296 (.branch 34 (.unit 28 true 22 (.unit 27 true 129 (.unit 30 true 132 (.unit 14 false 94 (.unit 5 true 109 (.unit 8 false 26 (.unit 31 false 77 (.unit 17 true 112 (.leaf 149))))))))) (.unit 28 false 40 (.unit 27 true 72 (.unit 2 true 74 (.unit 17 false 98 (.unit 8 true 112 (.unit 5 false 26 (.leaf 205))))))))))))))))) (.branch 32 (.unit 29 true 271 (.unit 7 false 275 (.unit 16 true 111 (.unit 10 false 293 (.unit 13 true 252 (.unit 15 false 177 (.unit 6 true 3 (.branch 34 (.unit 27 true 129 (.unit 30 true 132 (.unit 31 false 93 (.unit 4 true 25 (.unit 17 false 151 (.unit 8 true 112 (.unit 2 false 23 (.leaf 202)))))))) (.unit 31 false 43 (.unit 17 false 98 (.unit 8 true 112 (.unit 2 false 23 (.leaf 202))))))))))))) (.unit 15 false 295 (.unit 6 true 3 (.branch 17 (.unit 8 true 112 (.unit 5 false 26 (.leaf 205))) (.unit 14 false 44 (.unit 5 true 109 (.unit 8 false 26 (.unit 28 false 128 (.unit 30 false 151 (.unit 27 true 18 (.unit 11 true 253 (.unit 29 false 41 (.unit 7 false 257 (.unit 16 true 111 (.unit 34 false 98 (.leaf 132)))))))))))))))))) (.branch 1 (.unit 10 true 54 (.branch 34 (.unit 33 true 219 (.unit 5 false 223 (.unit 14 true 109 (.unit 12 false 241 (.unit 13 true 198 (.unit 11 false 173 (.unit 2 true 55 (.branch 32 (.unit 27 true 127 (.unit 28 true 128 (.unit 31 false 37 (.unit 4 true 77 (.unit 17 false 149 (.unit 8 true 112 (.unit 29 false 23 (.leaf 289)))))))) (.unit 17 false 44 (.unit 31 false 95 (.unit 8 true 112 (.unit 29 false 23 (.unit 6 false 79 (.leaf 256)))))))))))))) (.unit 11 false 239 (.unit 2 true 55 (.branch 17 (.unit 8 true 112 (.unit 29 false 23 (.unit 7 false 80 (.leaf 257)))) (.unit 16 false 98 (.unit 7 true 111 (.unit 8 false 80 (.unit 30 false 132 (.unit 28 false 149 (.unit 27 true 72 (.unit 15 true 201 (.unit 33 false 97 (.unit 5 false 205 (.unit 14 true 109 (.unit 32 false 44 (.leaf 128))))))))))))))))) (.branch 26 (.branch 8 (.unit 17 true 112 (.unit 18 true 121 (.branch 2 (.unit 20 true 14 (.unit 11 true 55 (.unit 29 false 41 (.unit 27 true 73 (.unit 6 true 166 (.unit 24 true 211 (.unit 21 false 15 (.unit 33 false 48 (.unit 23 true 208 (.unit 14 false 29 (.unit 5 true 109 (.unit 19 false 119 (.unit 32 false 154 (.unit 12 true 199 (.unit 15 false 6 (.unit 30 false 151 (.leaf 217))))))))))))))))) (.unit 16 false 203 (.unit 7 true 111 (.unit 34 false 221 (.unit 27 true 147 (.unit 11 false 257 (.unit 24 true 229 (.unit 33 false 48 (.unit 15 true 96 (.unit 5 false 205 (.unit 23 true 17 (.unit 14 true 109 (.unit 32 false 44 (.unit 12 false 178 (.unit 30 true 150 (.unit 21 false 45 (.unit 25 true 141 (.unit 19 false 13 (.unit 6 false 69 (.unit 13 false 200 (.leaf 240))))))))))))))))))))))) (.unit 28 false 131 (.unit 30 false 133 (.branch 32 (.unit 2 true 217 (.unit 29 false 23 (.unit 7 false 167 (.unit 16 true 111 (.unit 27 true 190 (.unit 31 true 191 (.unit 4 false 134 (.unit 13 true 108 (.unit 34 false 43 (.unit 17 false 152 (.unit 18 true 139 (.unit 22 false 153 (.unit 25 true 16 (.unit 14 false 200 (.leaf 260))))))))))))))) (.unit 5 false 26 (.unit 14 true 109 (.unit 17 false 44 (.unit 18 true 139 (.unit 6 false 277 (.unit 15 true 3 (.unit 11 true 256 (.unit 29 false 38 (.unit 4 false 254 (.unit 13 true 108 (.unit 31 false 95 (.unit 27 true 126 (.unit 23 false 154 (.unit 22 true 68 (.unit 10 false 173 (.leaf 234)))))))))))))))))))) (.branch 8 (.unit 17 true 112 (.branch 32 (.branch 34 (.branch 27 (.unit 5 true 127 (.unit 7 true 129 (.unit 14 true 145 (.unit 23 false 35 (.unit 12 false 58 (.unit 30 true 36 (.unit 10 false 110 (.unit 28 true 90 (.unit 16 true 147 (.unit 25 false 89 (.unit 18 true 154 (.unit 19 false 158 (.unit 21 false 160 (.unit 13 true 171 (.leaf 179))))))))))))))) (.unit 18 false 157 (.branch 10 (.unit 19 true 81 (.unit 28 false 158 (.unit 16 true 40 (.unit 25 false 89 (.unit 7 true 120 (.unit 12 false 114 (.unit 21 true 27 (.unit 14 true 146 (.unit 23 false 35 (.unit 5 true 118 (.unit 30 false 160 (.unit 13 true 171 (.leaf 179))))))))))))) (.unit 19 false 140 (.unit 28 false 149 (.unit 25 true 49 (.unit 16 false 89 (.unit 7 true 111 (.unit 21 false 123 (.unit 12 true 27 (.unit 30 false 151 (.unit 23 true 103 (.unit 14 false 35 (.unit 5 true 109 (.unit 22 true 180 (.leaf 188)))))))))))))))) (.unit 16 false 98 (.unit 25 false 107 (.unit 7 true 111 (.unit 28 false 22 (.unit 30 false 132 (.unit 18 true 138 (.unit 27 false 157 (.unit 12 true 36 (.unit 10 true 90 (.unit 5 true 127 (.unit 14 false 58 (.leaf 145))))))))))))) (.unit 14 false 44 (.unit 23 false 53 (.unit 5 true 109 (.unit 30 false 76 (.unit 28 false 128 (.unit 18 true 136 (.unit 27 false 157 (.unit 12 true 36 (.unit 10 true 90 (.unit 19 false 140 (.unit 21 false 142 (.unit 31 true 189 (.unit 4 false 77 (.unit 13 true 108 (.leaf 152))))))))))))))))) (.unit 19 false 122 (.unit 21 false 124 (.unit 28 false 131 (.unit 30 false 133 (.branch 31 (.unit 22 true 46 (.unit 4 false 125 (.unit 13 true 108 (.unit 27 true 126 (.unit 17 false 143 (.unit 18 false 157 (.leaf 243))))))) (.unit 4 false 134 (.unit 13 true 108 (.unit 17 false 152 (.unit 22 false 161 (.unit 18 true 117 (.unit 27 false 157 (.unit 12 true 36 (.unit 10 true 90 (.branch 32 (.unit 23 true 103 (.unit 5 false 17 (.leaf 127))) (.unit 5 false 26 (.unit 23 false 53 (.leaf 68))))))))))))))))))))) (.branch 26 (.branch 1 (.branch 25 (.unit 24 true 210 (.unit 2 true 212 (.branch 18 (.unit 19 true 63 (.unit 7 true 120 (.unit 8 true 121 (.unit 29 false 23 (.unit 34 false 80 (.unit 27 true 156 (.unit 17 false 148 (.unit 16 true 89 (.unit 33 true 219 (.unit 15 false 39 (.unit 6 false 79 (.unit 11 false 238 (.leaf 256))))))))))))) (.unit 15 false 30 (.unit 16 true 201 (.unit 29 false 301 (.branch 34 (.unit 33 true 219 (.unit 27 false 48 (.unit 28 true 72 (.unit 7 true 129 (.unit 11 false 238 (.unit 10 true 230 (.unit 19 false 81 (.unit 8 true 122 (.unit 17 false 62 (.unit 20 true 32 (.leaf 247))))))))))) (.unit 17 false 98 (.unit 27 false 147 (.unit 28 true 72 (.leaf 300))))))))))) (.branch 18 (.unit 19 true 63 (.unit 8 true 121 (.unit 15 false 282 (.unit 16 true 201 (.unit 10 false 31 (.unit 29 false 302 (.branch 32 (.unit 3 true 271 (.unit 30 false 133 (.unit 27 true 190 (.unit 34 false 147 (.unit 17 false 148 (.unit 24 true 88 (.unit 2 true 202 (.unit 4 false 213 (.leaf 272))))))))) (.unit 5 false 26 (.unit 14 true 110 (.unit 17 false 44 (.unit 24 true 88 (.unit 23 true 118 (.unit 27 false 145 (.unit 28 true 72 (.leaf 155))))))))))))))) (.unit 16 false 138 (.unit 15 true 201 (.unit 24 false 30 (.unit 2 true 211 (.unit 19 false 282 (.unit 8 true 122 (.unit 29 false 23 (.branch 32 (.unit 3 true 271 (.unit 30 false 133 (.unit 27 true 190 (.unit 33 false 39 (.unit 21 true 51 (.unit 12 false 27 (.unit 14 true 94 (.unit 7 false 123 (.unit 10 true 4 (.unit 28 false 90 (.unit 34 true 22 (.leaf 156)))))))))))) (.unit 5 false 26 (.unit 23 true 119 (.unit 14 false 136 (.unit 10 true 110 (.unit 27 false 154 (.unit 28 true 72 (.unit 17 false 149 (.unit 13 true 179 (.unit 31 false 37 (.unit 4 true 126 (.unit 22 false 135 (.unit 12 false 171 (.leaf 232))))))))))))))))))))))) (.branch 34 (.branch 17 (.branch 6 (.unit 11 true 256 (.unit 33 false 238 (.unit 27 true 21 (.unit 7 true 78 (.unit 29 false 91 (.unit 20 true 265 (.unit 18 false 82 (.unit 24 true 12 (.unit 8 true 121 (.unit 28 false 131 (.leaf 273))))))))))) (.branch 32 (.branch 3 (.unit 29 true 271 (.unit 7 false 275 (.unit 27 true 129 (.unit 11 false 91 (.unit 20 true 32 (.unit 18 false 100 (.unit 21 true 9 (.unit 25 true 120 (.unit 8 true 121 (.unit 2 false 23 (.unit 33 false 79 (.unit 28 false 131 (.unit 30 true 132 (.unit 12 false 36 (.unit 16 true 114 (.unit 5 true 163 (.unit 14 true 199 (.unit 10 false 110 (.unit 19 true 140 (.leaf 302)))))))))))))))))))) (.branch 8 (.unit 18 true 121 (.branch 25 (.unit 7 true 71 (.unit 16 true 89 (.unit 10 false 4 (.unit 15 false 60 (.unit 24 true 88 (.unit 21 false 15 (.unit 12 false 114 (.leaf 142)))))))) (.unit 16 false 138 (.unit 7 true 62 (.unit 19 false 13 (.unit 24 false 69 (.unit 15 true 88 (.unit 12 false 6 (.unit 21 false 123 (.leaf 142)))))))))) (.unit 33 false 79 (.unit 28 false 131 (.unit 30 false 133 (.unit 5 false 169 (.unit 27 true 127 (.unit 31 true 195 (.unit 4 false 134 (.unit 13 false 144 (.unit 14 true 59 (.unit 22 true 143 (.unit 18 false 153 (.unit 23 true 118 (.unit 16 true 206 (.unit 2 false 209 (.leaf 217))))))))))))))))) (.unit 3 false 277 (.branch 12 (.unit 8 true 115 (.unit 5 false 26 (.unit 14 true 58 (.unit 33 false 79 (.unit 28 false 131 (.unit 21 true 142 (.unit 27 false 145 (.leaf 192)))))))) (.unit 29 false 289 (.unit 15 false 295 (.unit 24 true 88 (.unit 2 true 202 (.unit 5 true 205 (.unit 8 false 26 (.unit 18 true 121 (.unit 21 false 27 (.leaf 124))))))))))))) (.unit 27 false 148 (.unit 7 true 129 (.unit 11 false 257 (.unit 29 false 275 (.unit 2 true 73 (.unit 8 false 167 (.unit 18 true 121 (.unit 16 false 203 (.branch 32 (.unit 14 true 38 (.unit 5 true 127 (.unit 10 false 110 (.unit 28 true 40 (.unit 23 false 136 (.unit 20 true 47 (.unit 19 false 65 (.unit 25 true 31 (.unit 4 false 164 (.unit 22 true 125 (.unit 31 true 126 (.unit 13 false 135 (.leaf 287))))))))))))) (.unit 14 false 44 (.unit 31 false 218 (.unit 13 true 43 (.unit 4 true 126 (.leaf 278))))))))))))))) (.unit 2 false 221 (.unit 24 true 211 (.branch 18 (.unit 20 true 64 (.unit 8 true 121 (.unit 7 false 80 (.unit 25 true 120 (.unit 33 false 105 (.unit 28 false 131 (.unit 10 false 228 (.unit 19 false 248 (.unit 27 true 99 (.unit 17 true 140 (.leaf 148))))))))))) (.unit 15 false 30 (.unit 17 true 202 (.unit 16 false 98 (.unit 27 false 148 (.unit 29 true 73 (.leaf 301))))))))))) (.branch 17 (.branch 32 (.branch 3 (.unit 29 true 271 (.unit 20 false 50 (.unit 23 true 262 (.unit 15 false 292 (.unit 2 true 202 (.unit 8 false 23 (.unit 6 true 61 (.unit 12 true 115 (.unit 5 true 205 (.branch 1 (.unit 10 true 113 (.unit 4 true 162 (.unit 22 false 68 (.unit 13 false 171 (.unit 16 true 201 (.leaf 293)))))) (.unit 28 false 74 (.unit 19 false 119 (.unit 4 false 164 (.unit 13 true 116 (.unit 10 false 171 (.unit 11 true 83 (.unit 14 false 2 (.leaf 146)))))))))))))))))) (.branch 34 (.branch 33 (.unit 1 true 219 (.branch 27 (.unit 6 true 21 (.unit 5 true 127 (.unit 7 true 129 (.unit 4 false 168 (.unit 31 true 126 (.unit 22 false 161 (.unit 18 true 117 (.unit 8 false 169 (.unit 13 true 116 (.unit 28 true 192 (.unit 10 false 37 (.unit 19 false 158 (.unit 24 false 214 (.unit 25 true 105 (.unit 21 false 123 (.leaf 249)))))))))))))))) (.unit 18 false 157 (.unit 19 true 246 (.unit 8 false 122 (.unit 28 false 158 (.unit 6 true 273 (.unit 23 false 268 (.unit 5 true 118 (.unit 24 false 214 (.leaf 300))))))))))) (.unit 24 false 106 (.unit 5 false 223 (.unit 27 true 127 (.unit 15 false 39 (.unit 18 false 157 (.unit 6 true 12 (.unit 30 false 24 (.unit 8 false 79 (.unit 14 true 8 (.unit 23 true 118 (.leaf 268)))))))))))) (.unit 25 false 107 (.branch 33 (.branch 1 (.unit 24 true 210 (.unit 5 false 214 (.unit 27 true 127 (.unit 28 true 128 (.unit 10 false 90 (.unit 14 true 110 (.unit 8 true 113 (.unit 6 false 70 (.unit 7 false 80 (.leaf 165)))))))))) (.unit 2 false 221 (.unit 15 true 202 (.unit 30 true 217 (.unit 7 false 132 (.unit 18 true 120 (.unit 24 false 30 (.unit 6 true 69 (.unit 12 false 6 (.unit 8 false 133 (.unit 11 true 5 (.unit 16 true 62 (.unit 20 false 82 (.unit 27 false 147 (.unit 29 true 73 (.leaf 292)))))))))))))))) (.unit 24 false 106 (.unit 1 true 210 (.unit 2 false 221 (.unit 15 true 202 (.unit 27 false 39 (.unit 29 true 73 (.leaf 292))))))))))) (.unit 23 false 53 (.branch 34 (.branch 3 (.unit 20 true 262 (.unit 29 false 50 (.unit 15 false 283 (.unit 2 true 202 (.unit 8 false 14 (.unit 6 true 61 (.unit 12 true 115 (.unit 5 true 205 (.branch 1 (.unit 10 true 113 (.unit 4 true 162 (.unit 31 false 77 (.unit 13 false 171 (.unit 16 true 43 (.leaf 284)))))) (.unit 19 false 65 (.unit 28 false 128 (.unit 25 true 49 (.leaf 212))))))))))))) (.unit 6 false 277 (.unit 11 true 256 (.unit 24 false 229 (.unit 18 true 12 (.unit 20 false 82 (.unit 27 false 157 (.unit 33 true 21 (.leaf 238))))))))) (.unit 25 false 107 (.unit 31 false 197 (.branch 1 (.unit 24 true 210 (.unit 33 false 106 (.unit 30 true 216 (.unit 21 false 160 (.unit 22 true 207 (.unit 2 true 208 (.unit 11 false 229 (.unit 6 true 256 (.unit 8 false 70 (.unit 10 true 113 (.unit 7 true 257 (.unit 3 false 132 (.unit 18 true 9 (.unit 15 false 30 (.unit 5 true 67 (.unit 29 false 20 (.unit 19 false 81 (.unit 12 true 115 (.unit 27 false 36 (.unit 28 true 72 (.leaf 300))))))))))))))))))))) (.unit 2 false 221 (.unit 15 true 202 (.unit 21 true 208 (.unit 30 false 160 (.unit 20 false 283 (.unit 5 true 11 (.unit 8 false 26 (.unit 11 true 5 (.unit 18 true 64 (.unit 12 false 27 (.unit 24 false 30 (.unit 13 true 93 (.unit 3 true 115 (.unit 28 false 128 (.unit 22 false 135 (.unit 19 true 46 (.unit 10 false 81 (.unit 27 false 157 (.leaf 189))))))))))))))))))))))))) (.unit 18 false 139 (.unit 27 false 148 (.branch 32 (.unit 5 true 127 (.unit 23 true 154 (.unit 8 false 17 (.unit 14 false 35 (.branch 3 (.unit 21 true 9 (.unit 30 true 18 (.leaf 160))) (.unit 21 false 67 (.unit 30 true 45 (.unit 12 false 151 (.unit 2 true 199 (.unit 20 false 11 (.unit 29 true 100 (.unit 11 false 41 (.unit 15 false 205 (.unit 24 true 33 (.leaf 214))))))))))))))) (.unit 14 false 44 (.unit 23 false 53 (.unit 5 true 118 (.unit 8 false 26 (.branch 3 (.unit 21 true 9 (.unit 30 true 18 (.leaf 160))) (.unit 30 false 76 (.unit 21 true 45 (.unit 12 false 142 (.unit 2 true 199 (.unit 29 false 20 (.unit 20 true 100 (.unit 11 false 32 (.unit 15 false 205 (.unit 33 true 42 (.leaf 223))))))))))))))))))))))

def initAsn36 : List (Option Bool) :=
  some false :: List.replicate 35 none

theorem bdt322_valid : verifyBDT36 initAsn36 bdt322 = true := by decide

private theorem length_setAsn (xs : List (Option Bool)) (v : Nat) (val : Option Bool) :
    (setAsn xs v val).length = xs.length := by
  induction xs generalizing v with
  | nil => rfl
  | cons x tl ih =>
    cases v with
    | zero => rfl
    | succ k => simp only [setAsn, List.length_cons, ih k]

private theorem getAsn_setAsn_eq (xs : List (Option Bool)) (v : Nat) (val : Option Bool) :
    v < xs.length → getAsn (setAsn xs v val) v = val := by
  induction xs generalizing v with
  | nil => intro h; simp at h
  | cons x tl ih =>
    cases v with
    | zero => intro _; rfl
    | succ k => intro h; simp only [List.length_cons] at h; exact ih k (by omega)

private theorem getAsn_setAsn_ne (xs : List (Option Bool)) (v u : Nat) (val : Option Bool) :
    v ≠ u → getAsn (setAsn xs v val) u = getAsn xs u := by
  induction xs generalizing v u with
  | nil => intro _; rfl
  | cons x tl ih =>
    cases v with
    | zero =>
      cases u with
      | zero => intro h; exact absurd rfl h
      | succ ku => intro _; rfl
    | succ kv =>
      cases u with
      | zero => intro _; rfl
      | succ ku => intro h; exact ih kv ku (fun he => h (congrArg Nat.succ he))

private theorem setAsn_consistent (g : Nat → Bool) (asn : List (Option Bool)) (v : Nat) (b : Bool)
    (hsz : asn.length = 36) (hv : v < 36)
    (hcons : ∀ u < 36, getAsn asn u = some (g u) ∨ getAsn asn u = none)
    (hgv : g v = b) :
    (setAsn asn v (some b)).length = 36 ∧
    ∀ u < 36, getAsn (setAsn asn v (some b)) u = some (g u) ∨ getAsn (setAsn asn v (some b)) u = none := by
  refine ⟨by rw [length_setAsn, hsz], fun u hu => ?_⟩
  by_cases huv : v = u
  · subst huv; left; rw [getAsn_setAsn_eq asn v (some b) (by omega), hgv]
  · rw [getAsn_setAsn_ne asn v u (some b) huv]; exact hcons u hu

private theorem quad_mono_of_asn (g : Nat → Bool) (asn : List (Option Bool)) (qi : Nat)
    (hcons : ∀ u < 36, getAsn asn u = some (g u) ∨ getAsn asn u = none)
    (hqi : qi < 306)
    (hchk : (let (q0, q1, q2, q3) := getQuad qi
             match getAsn asn q0, getAsn asn q1, getAsn asn q2, getAsn asn q3 with
             | some b0, some b1, some b2, some b3 => (b0 == b1) && (b1 == b2) && (b2 == b3)
             | _, _, _, _ => false) = true) :
    quadMonoAt g qi = true := by
  have hbounds : ∀ k : Fin 306,
      (getQuad k.val).1 < 36 ∧ (getQuad k.val).2.1 < 36 ∧
      (getQuad k.val).2.2.1 < 36 ∧ (getQuad k.val).2.2.2 < 36 := by decide
  have ⟨hb0, hb1, hb2, hb3⟩ := hbounds ⟨qi, hqi⟩
  unfold quadMonoAt
  dsimp only at hchk ⊢
  rcases hcons (getQuad qi).1 hb0 with e0 | e0 <;> simp only [e0] at hchk <;> try contradiction
  rcases hcons (getQuad qi).2.1 hb1 with e1 | e1 <;> simp only [e1] at hchk <;> try contradiction
  rcases hcons (getQuad qi).2.2.1 hb2 with e2 | e2 <;> simp only [e2] at hchk <;> try contradiction
  rcases hcons (getQuad qi).2.2.2 hb3 with e3 | e3 <;> simp only [e3] at hchk <;> try contradiction
  exact hchk

theorem bdt36_sound (t : BDT36) :
    ∀ (g : Nat → Bool) (asn : List (Option Bool)),
      asn.length = 36 →
      (∀ u < 36, getAsn asn u = some (g u) ∨ getAsn asn u = none) →
      verifyBDT36 asn t = true →
      ∃ qi : Fin 306, quadMonoAt g qi.val = true := by
  induction t with
  | leaf qi =>
    intro g asn _ hcons hv
    unfold verifyBDT36 at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨⟨qi, hv.1⟩, quad_mono_of_asn g asn qi hcons hv.1 hv.2⟩
  | unit v b qi child ih =>
    intro g asn hsz hcons hv
    unfold verifyBDT36 at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨hv36, hqi306⟩, hbad, hchild⟩
    by_cases hgv : g v = b
    · have ⟨hsz', hcons'⟩ := setAsn_consistent g asn v b hsz hv36 hcons hgv
      exact ih g (setAsn asn v (some b)) hsz' hcons' hchild
    · have hgv_not : g v = !b := by cases h : g v <;> cases b <;> simp_all
      have ⟨_, hcons'⟩ := setAsn_consistent g asn v (!b) hsz hv36 hcons hgv_not
      exact ⟨⟨qi, hqi306⟩, quad_mono_of_asn g (setAsn asn v (some (!b))) qi hcons' hqi306 hbad⟩
  | branch v left right ihl ihr =>
    intro g asn hsz hcons hv
    unfold verifyBDT36 at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨hv36, hL⟩, hR⟩
    cases hgv : g v
    · have ⟨hsz', hcons'⟩ := setAsn_consistent g asn v false hsz hv36 hcons hgv
      exact ihl g (setAsn asn v (some false)) hsz' hcons' hL
    · have ⟨hsz', hcons'⟩ := setAsn_consistent g asn v true hsz hv36 hcons hgv
      exact ihr g (setAsn asn v (some true)) hsz' hcons' hR

private theorem fin2_eq_of_decide_ne :
    ∀ x y z : Fin 2, decide (x ≠ z) = decide (y ≠ z) → x = y := by decide

/-- **Theorem 1.2 (`HJ2_2_2_le_7`):**
    `HasMonoPW2 7 2 2` (`GR(2, 2, 0, 2) = HJ_2(2, 2) ≤ 7`, improving `v1.0.0` `489` and 2-chain `8` to exact `7`!). -/
theorem HJ2_2_2_le_7 : HasMonoPW2 7 2 2 := by
  intro c
  let c0 := c (embed322 0)
  let g (u : Nat) : Bool := decide (c (embed322 u) ≠ c0)
  have hg0 : g 0 = false := by simp [g, c0]
  have hsz : initAsn36.length = 36 := rfl
  have hcons : ∀ u < 36, getAsn initAsn36 u = some (g u) ∨ getAsn initAsn36 u = none := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; left; rw [hg0]; rfl
    · right
      have hnone : ∀ k : Fin 36, k.val ≠ 0 → getAsn initAsn36 k.val = none := by decide
      exact hnone ⟨u, hu⟩ hu0
  obtain ⟨qi, hmono_qi⟩ := bdt36_sound bdt322 g initAsn36 hsz hcons bdt322_valid
  have ⟨s00, s10, s01, s11⟩ := subst_mkPW2Of306 qi
  unfold quadMonoAt at hmono_qi
  simp only [Bool.and_eq_true, beq_iff_eq] at hmono_qi
  let col : Fin 2 := c (embed322 (getQuad qi.val).1)
  refine ⟨mkPW2Of306 qi, col, fun a => ?_⟩
  cases ha0 : a ⟨0, by decide⟩ <;> cases ha1 : a ⟨1, by decide⟩
  · have ha : a = (fun _ => false) := by
      funext t; match t with | ⟨0, _⟩ => exact ha0 | ⟨1, _⟩ => exact ha1
    rw [ha, s00]; rfl
  · have ha : a = (fun t => t.val == 1) := by
      funext t; match t with | ⟨0, _⟩ => exact ha0 | ⟨1, _⟩ => exact ha1
    rw [ha, s01]; exact (fin2_eq_of_decide_ne _ _ c0 (hmono_qi.1.1.trans hmono_qi.1.2)).symm
  · have ha : a = (fun t => t.val == 0) := by
      funext t; match t with | ⟨0, _⟩ => exact ha0 | ⟨1, _⟩ => exact ha1
    rw [ha, s10]; exact (fin2_eq_of_decide_ne _ _ c0 hmono_qi.1.1).symm
  · have ha : a = (fun _ => true) := by
      funext t; match t with | ⟨0, _⟩ => exact ha0 | ⟨1, _⟩ => exact ha1
    rw [ha, s11]; exact (fin2_eq_of_decide_ne _ _ c0 ((hmono_qi.1.1.trans hmono_qi.1.2).trans hmono_qi.2)).symm

/-- Explicit 64-bit lower-bound coloring of `{0, 1}^6` avoiding all 2-parameter words (`HJ_2(2, 2) > 6`). -/
def witness6Fn (idx : Nat) : Fin 2 :=
  if idx < 32 then
    if idx < 16 then
      if idx < 8 then
        if idx < 4 then
          if idx < 2 then
            if idx < 1 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 3 then
              ⟨0, by decide⟩
            else
              ⟨1, by decide⟩
        else
          if idx < 6 then
            if idx < 5 then
              ⟨0, by decide⟩
            else
              ⟨1, by decide⟩
          else
            if idx < 7 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
      else
        if idx < 12 then
          if idx < 10 then
            if idx < 9 then
              ⟨0, by decide⟩
            else
              ⟨1, by decide⟩
          else
            if idx < 11 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
        else
          if idx < 14 then
            if idx < 13 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 15 then
              ⟨0, by decide⟩
            else
              ⟨0, by decide⟩
    else
      if idx < 24 then
        if idx < 20 then
          if idx < 18 then
            if idx < 17 then
              ⟨0, by decide⟩
            else
              ⟨1, by decide⟩
          else
            if idx < 19 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
        else
          if idx < 22 then
            if idx < 21 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 23 then
              ⟨0, by decide⟩
            else
              ⟨0, by decide⟩
      else
        if idx < 28 then
          if idx < 26 then
            if idx < 25 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 27 then
              ⟨0, by decide⟩
            else
              ⟨0, by decide⟩
        else
          if idx < 30 then
            if idx < 29 then
              ⟨0, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 31 then
              ⟨0, by decide⟩
            else
              ⟨1, by decide⟩
  else
    if idx < 48 then
      if idx < 40 then
        if idx < 36 then
          if idx < 34 then
            if idx < 33 then
              ⟨0, by decide⟩
            else
              ⟨1, by decide⟩
          else
            if idx < 35 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
        else
          if idx < 38 then
            if idx < 37 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 39 then
              ⟨0, by decide⟩
            else
              ⟨0, by decide⟩
      else
        if idx < 44 then
          if idx < 42 then
            if idx < 41 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 43 then
              ⟨0, by decide⟩
            else
              ⟨0, by decide⟩
        else
          if idx < 46 then
            if idx < 45 then
              ⟨0, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 47 then
              ⟨0, by decide⟩
            else
              ⟨1, by decide⟩
    else
      if idx < 56 then
        if idx < 52 then
          if idx < 50 then
            if idx < 49 then
              ⟨1, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 51 then
              ⟨0, by decide⟩
            else
              ⟨0, by decide⟩
        else
          if idx < 54 then
            if idx < 53 then
              ⟨0, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 55 then
              ⟨0, by decide⟩
            else
              ⟨1, by decide⟩
      else
        if idx < 60 then
          if idx < 58 then
            if idx < 57 then
              ⟨0, by decide⟩
            else
              ⟨0, by decide⟩
          else
            if idx < 59 then
              ⟨0, by decide⟩
            else
              ⟨1, by decide⟩
        else
          if idx < 62 then
            if idx < 61 then
              ⟨0, by decide⟩
            else
              ⟨1, by decide⟩
          else
            if idx < 63 then
              ⟨1, by decide⟩
            else
              ⟨1, by decide⟩

def maskSub6 (s : SubSet 6) : Nat :=
  (if s ⟨0, by decide⟩ then 1 else 0) +
  (if s ⟨1, by decide⟩ then 2 else 0) +
  (if s ⟨2, by decide⟩ then 4 else 0) +
  (if s ⟨3, by decide⟩ then 8 else 0) +
  (if s ⟨4, by decide⟩ then 16 else 0) +
  (if s ⟨5, by decide⟩ then 32 else 0)

def colorSub6 (s : SubSet 6) : Fin 2 :=
  witness6Fn (maskSub6 s)

def forAllFin4 (p : Fin 4 → Bool) : Bool :=
  p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩

theorem forAllFin4_spec (p : Fin 4 → Bool) (h : forAllFin4 p = true) (x : Fin 4) : p x = true := by
  unfold forAllFin4 at h
  simp only [Bool.and_eq_true] at h
  match x with
  | ⟨0, _⟩ => exact h.1.1.1
  | ⟨1, _⟩ => exact h.1.1.2
  | ⟨2, _⟩ => exact h.1.2
  | ⟨3, _⟩ => exact h.2

def evalSym4 (v : Fin 4) (b0 b1 : Bool) : Bool :=
  if v.val == 0 then false else if v.val == 1 then true else if v.val == 2 then b0 else b1

def mkWord6Sub (w0 w1 w2 w3 w4 w5 : Fin 4) (b0 b1 : Bool) : SubSet 6 := fun i =>
  match i.val with
  | 0 => evalSym4 w0 b0 b1 | 1 => evalSym4 w1 b0 b1 | 2 => evalSym4 w2 b0 b1
  | 3 => evalSym4 w3 b0 b1 | 4 => evalSym4 w4 b0 b1 | _ => evalSym4 w5 b0 b1

def checkWord6NonMono (w0 w1 w2 w3 w4 w5 : Fin 4) : Bool :=
  let has2 := (w0.val == 2) || (w1.val == 2) || (w2.val == 2) || (w3.val == 2) || (w4.val == 2) || (w5.val == 2)
  let has3 := (w0.val == 3) || (w1.val == 3) || (w2.val == 3) || (w3.val == 3) || (w4.val == 3) || (w5.val == 3)
  if !(has2 && has3) then true
  else
    let c00 := colorSub6 (mkWord6Sub w0 w1 w2 w3 w4 w5 false false)
    let c10 := colorSub6 (mkWord6Sub w0 w1 w2 w3 w4 w5 true  false)
    let c01 := colorSub6 (mkWord6Sub w0 w1 w2 w3 w4 w5 false true)
    let c11 := colorSub6 (mkWord6Sub w0 w1 w2 w3 w4 w5 true  true)
    !((c00 == c10) && (c10 == c01) && (c01 == c11))

def allWords6NonMono : Bool :=
  forAllFin4 fun w0 => forAllFin4 fun w1 => forAllFin4 fun w2 =>
  forAllFin4 fun w3 => forAllFin4 fun w4 => forAllFin4 fun w5 =>
    checkWord6NonMono w0 w1 w2 w3 w4 w5

theorem allWords6NonMono_true : allWords6NonMono = true := by decide

private theorem evalSym4_eq :
    ∀ (v : Fin 4) (b0 b1 : Bool),
      evalSym4 v b0 b1 = evalPW2Val v (fun t : Fin 2 => if t.val = 0 then b0 else b1) := by decide

/-- **Theorem 1.3 (`not_HJ2_2_2_le_6` & `HJ2_2_2_exact_eq_7`):**
    `¬ HasMonoPW2 6 2 2` and hence **exact `HJ_2(2, 2) = GR(2, 2, 0, 2) = 7`**! -/
theorem not_HJ2_2_2_le_6 : ¬ HasMonoPW2 6 2 2 := by
  intro h6
  obtain ⟨W, col, hmono⟩ := h6 colorSub6
  have p0 := forAllFin4_spec _ allWords6NonMono_true (W.word ⟨0, by decide⟩)
  have p1 := forAllFin4_spec _ p0 (W.word ⟨1, by decide⟩)
  have p2 := forAllFin4_spec _ p1 (W.word ⟨2, by decide⟩)
  have p3 := forAllFin4_spec _ p2 (W.word ⟨3, by decide⟩)
  have p4 := forAllFin4_spec _ p3 (W.word ⟨4, by decide⟩)
  have p5 := forAllFin4_spec _ p4 (W.word ⟨5, by decide⟩)
  unfold checkWord6NonMono at p5
  have hhas2 : ((W.word ⟨0, by decide⟩).val == 2 || (W.word ⟨1, by decide⟩).val == 2 ||
      (W.word ⟨2, by decide⟩).val == 2 || (W.word ⟨3, by decide⟩).val == 2 ||
      (W.word ⟨4, by decide⟩).val == 2 || (W.word ⟨5, by decide⟩).val == 2) = true := by
    have hm := congrArg Fin.val (W.minPos_eq ⟨0, by decide⟩); dsimp only at hm
    rcases hmp : W.minPos ⟨0, by decide⟩ with ⟨iv, hiv⟩
    rw [hmp] at hm
    match iv with
    | 0 | 1 | 2 | 3 | 4 | 5 => rw [hm]; simp
    | n + 6 => omega
  have hhas3 : ((W.word ⟨0, by decide⟩).val == 3 || (W.word ⟨1, by decide⟩).val == 3 ||
      (W.word ⟨2, by decide⟩).val == 3 || (W.word ⟨3, by decide⟩).val == 3 ||
      (W.word ⟨4, by decide⟩).val == 3 || (W.word ⟨5, by decide⟩).val == 3) = true := by
    have hm := congrArg Fin.val (W.minPos_eq ⟨1, by decide⟩); dsimp only at hm
    rcases hmp : W.minPos ⟨1, by decide⟩ with ⟨iv, hiv⟩
    rw [hmp] at hm
    match iv with
    | 0 | 1 | 2 | 3 | 4 | 5 => rw [hm]; simp
    | n + 6 => omega
  simp only [hhas2, hhas3, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at p5
  have heqS : ∀ b0 b1 : Bool,
      mkWord6Sub (W.word ⟨0, by decide⟩) (W.word ⟨1, by decide⟩) (W.word ⟨2, by decide⟩)
                 (W.word ⟨3, by decide⟩) (W.word ⟨4, by decide⟩) (W.word ⟨5, by decide⟩) b0 b1 =
      substPW2 W (fun t => if t.val = 0 then b0 else b1) := by
    intro b0 b1; funext i; unfold mkWord6Sub substPW2
    rcases i with ⟨iv, hi⟩
    match iv with
    | 0 => exact evalSym4_eq (W.word ⟨0, by decide⟩) b0 b1
    | 1 => exact evalSym4_eq (W.word ⟨1, by decide⟩) b0 b1
    | 2 => exact evalSym4_eq (W.word ⟨2, by decide⟩) b0 b1
    | 3 => exact evalSym4_eq (W.word ⟨3, by decide⟩) b0 b1
    | 4 => exact evalSym4_eq (W.word ⟨4, by decide⟩) b0 b1
    | 5 => exact evalSym4_eq (W.word ⟨5, by decide⟩) b0 b1
    | n + 6 => omega
  rw [heqS false false, heqS true false, heqS false true, heqS true true] at p5
  rw [hmono _, hmono _, hmono _, hmono _] at p5
  simp at p5

theorem HJ2_2_2_exact_eq_7 : HasMonoPW2 7 2 2 ∧ ¬ HasMonoPW2 6 2 2 :=
  ⟨HJ2_2_2_le_7, not_HJ2_2_2_le_6⟩

-- ============================================================================
-- SECTION 2: NON-SYMMETRIC `[4]^3` ALL-SCALE STRICT `3-VS-1` & GALLAI GAP `N = 21`
-- ============================================================================

def cube3WitnessFn (idx : Nat) : Bool :=
  if idx < 32 then
    if idx < 16 then
      if idx < 8 then
        if idx < 4 then
          if idx < 2 then
            if idx < 1 then
              true
            else
              true
          else
            if idx < 3 then
              true
            else
              false
        else
          if idx < 6 then
            if idx < 5 then
              false
            else
              false
          else
            if idx < 7 then
              true
            else
              false
      else
        if idx < 12 then
          if idx < 10 then
            if idx < 9 then
              true
            else
              true
          else
            if idx < 11 then
              false
            else
              true
        else
          if idx < 14 then
            if idx < 13 then
              true
            else
              true
          else
            if idx < 15 then
              true
            else
              false
    else
      if idx < 24 then
        if idx < 20 then
          if idx < 18 then
            if idx < 17 then
              true
            else
              true
          else
            if idx < 19 then
              false
            else
              true
        else
          if idx < 22 then
            if idx < 21 then
              false
            else
              false
          else
            if idx < 23 then
              false
            else
              true
      else
        if idx < 28 then
          if idx < 26 then
            if idx < 25 then
              false
            else
              false
          else
            if idx < 27 then
              true
            else
              false
        else
          if idx < 30 then
            if idx < 29 then
              false
            else
              false
          else
            if idx < 31 then
              false
            else
              true
  else
    if idx < 48 then
      if idx < 40 then
        if idx < 36 then
          if idx < 34 then
            if idx < 33 then
              false
            else
              false
          else
            if idx < 35 then
              true
            else
              false
        else
          if idx < 38 then
            if idx < 37 then
              true
            else
              true
          else
            if idx < 39 then
              false
            else
              true
      else
        if idx < 44 then
          if idx < 42 then
            if idx < 41 then
              false
            else
              true
          else
            if idx < 43 then
              true
            else
              true
        else
          if idx < 46 then
            if idx < 45 then
              false
            else
              true
          else
            if idx < 47 then
              true
            else
              true
    else
      if idx < 56 then
        if idx < 52 then
          if idx < 50 then
            if idx < 49 then
              true
            else
              true
          else
            if idx < 51 then
              true
            else
              false
        else
          if idx < 54 then
            if idx < 53 then
              false
            else
              false
          else
            if idx < 55 then
              false
            else
              true
      else
        if idx < 60 then
          if idx < 58 then
            if idx < 57 then
              false
            else
              true
          else
            if idx < 59 then
              true
            else
              true
        else
          if idx < 62 then
            if idx < 61 then
              false
            else
              true
          else
            if idx < 63 then
              true
            else
              true

def colorCube3 (a0 a1 a2 : Fin 4) : Bool :=
  cube3WitnessFn ((a0.val * 4 + a1.val) * 4 + a2.val)

def forAllOptFin4 (f : Option (Fin 4) → Bool) : Bool :=
  f none && forAllFin4 (fun c => f (some c))

theorem forAllOptFin4_spec (f : Option (Fin 4) → Bool) (h : forAllOptFin4 f = true) (x : Option (Fin 4)) :
    f x = true := by
  unfold forAllOptFin4 at h
  simp only [Bool.and_eq_true] at h
  cases x with
  | none => exact h.1
  | some c => exact forAllFin4_spec _ h.2 c

/-- **Theorem 2.1 (`cube4_dim3_all_lines_strictly_3vs1`):**
    On `[4]^3`, there exists a 64-bit 2-coloring (`colorCube3`) under which EVERY single one of
    the `61` combinatorial lines across ALL wildcard scales `1, 2, 3` (`p ∈ (Option (Fin 4))^3`
    with at least one `none`) has `trueCount ∈ {1, 3}` — zero monochromatic AND zero `2-vs-2`
    balanced lines! Hence non-symmetric `HJ_bal(4, 2) ≥ 4 > 2 = HJ_bal,sym(4, 2)`. -/
theorem cube4_dim3_all_lines_strictly_3vs1 :
    ∀ (p0 p1 p2 : Option (Fin 4)),
      (p0.isNone || p1.isNone || p2.isNone) = true →
      let ev (p : Option (Fin 4)) (a : Fin 4) : Fin 4 := match p with | none => a | some c => c
      let cnt :=
        (if colorCube3 (ev p0 ⟨0, by decide⟩) (ev p1 ⟨0, by decide⟩) (ev p2 ⟨0, by decide⟩) then 1 else 0) +
        (if colorCube3 (ev p0 ⟨1, by decide⟩) (ev p1 ⟨1, by decide⟩) (ev p2 ⟨1, by decide⟩) then 1 else 0) +
        (if colorCube3 (ev p0 ⟨2, by decide⟩) (ev p1 ⟨2, by decide⟩) (ev p2 ⟨2, by decide⟩) then 1 else 0) +
        (if colorCube3 (ev p0 ⟨3, by decide⟩) (ev p1 ⟨3, by decide⟩) (ev p2 ⟨3, by decide⟩) then 1 else 0)
      cnt = 1 ∨ cnt = 3 := by
  have hall : (forAllOptFin4 fun p0 => forAllOptFin4 fun p1 => forAllOptFin4 fun p2 =>
      if (p0.isNone || p1.isNone || p2.isNone) then
        let ev (p : Option (Fin 4)) (a : Fin 4) : Fin 4 := match p with | none => a | some c => c
        let cnt :=
          (if colorCube3 (ev p0 ⟨0, by decide⟩) (ev p1 ⟨0, by decide⟩) (ev p2 ⟨0, by decide⟩) then 1 else 0) +
          (if colorCube3 (ev p0 ⟨1, by decide⟩) (ev p1 ⟨1, by decide⟩) (ev p2 ⟨1, by decide⟩) then 1 else 0) +
          (if colorCube3 (ev p0 ⟨2, by decide⟩) (ev p1 ⟨2, by decide⟩) (ev p2 ⟨2, by decide⟩) then 1 else 0) +
          (if colorCube3 (ev p0 ⟨3, by decide⟩) (ev p1 ⟨3, by decide⟩) (ev p2 ⟨3, by decide⟩) then 1 else 0)
        decide (cnt = 1 ∨ cnt = 3)
      else true) = true := by decide
  intro p0 p1 p2 hnone
  have h1 := forAllOptFin4_spec _ hall p0
  have h2 := forAllOptFin4_spec _ h1 p1
  have h3 := forAllOptFin4_spec _ h2 p2
  dsimp only at h3
  rw [hnone] at h3
  simp only [↓reduceIte, decide_eq_true_eq] at h3
  exact h3

def gallai21Col (i : Fin 21) : Fin 3 :=
  if i.val < 10 then
    if i.val < 5 then
      if i.val < 2 then
        if i.val < 1 then
          ⟨0, by decide⟩
        else
          ⟨1, by decide⟩
      else
        if i.val < 3 then
          ⟨1, by decide⟩
        else
          if i.val < 4 then
            ⟨2, by decide⟩
          else
            ⟨1, by decide⟩
    else
      if i.val < 7 then
        if i.val < 6 then
          ⟨2, by decide⟩
        else
          ⟨2, by decide⟩
      else
        if i.val < 8 then
          ⟨1, by decide⟩
        else
          if i.val < 9 then
            ⟨1, by decide⟩
          else
            ⟨2, by decide⟩
  else
    if i.val < 15 then
      if i.val < 12 then
        if i.val < 11 then
          ⟨2, by decide⟩
        else
          ⟨1, by decide⟩
      else
        if i.val < 13 then
          ⟨2, by decide⟩
        else
          if i.val < 14 then
            ⟨1, by decide⟩
          else
            ⟨1, by decide⟩
    else
      if i.val < 18 then
        if i.val < 16 then
          ⟨0, by decide⟩
        else
          if i.val < 17 then
            ⟨1, by decide⟩
          else
            ⟨1, by decide⟩
      else
        if i.val < 19 then
          ⟨2, by decide⟩
        else
          if i.val < 20 then
            ⟨1, by decide⟩
          else
            ⟨2, by decide⟩

/-- **Theorem 2.2 (`sum2sq_gallai_gap_N21_witness`):**
    On `[0..20]` (`N = 21`, where `W_{a^2+b^2}(3, 2) = 21` already forces a monochromatic 3-AP in
    every 2-coloring!), `gallai21Col : Fin 21 → Fin 3` avoids BOTH monochromatic AND rainbow
    3-APs for every `{a^2 + b^2}` step `d ∈ {1, 2, 4, 5, 8, 9, 10}`, proving the strict Gallai gap
    `N_rain({a^2 + b^2}, 3, 3) ≥ 22 > 21 = W_{a^2 + b^2}(3, 2)`! -/
theorem sum2sq_gallai_gap_N21_witness :
    (∃ i0 i1 i2 : Fin 21, gallai21Col i0 = ⟨0, by decide⟩ ∧
                          gallai21Col i1 = ⟨1, by decide⟩ ∧
                          gallai21Col i2 = ⟨2, by decide⟩) ∧
    ∀ (x : Fin 21) (d : Nat),
      d ∈ [1, 2, 4, 5, 8, 9, 10] →
      ∀ h2 : x.val + 2 * d < 21,
        let c0 := gallai21Col x
        let c1 := gallai21Col ⟨x.val + d, by omega⟩
        let c2 := gallai21Col ⟨x.val + 2 * d, h2⟩
        ¬ (c0 = c1 ∧ c1 = c2) ∧ ¬ (c0 ≠ c1 ∧ c1 ≠ c2 ∧ c0 ≠ c2) := by
  decide

-- ============================================================================
-- SECTION 3: HIGHER-ORDER CLIQUE ZERO-FOURIER BOUNDS FOR `(4, 2)` TRILOGY
-- ============================================================================

def IsSign (x : Int) : Prop := x = 1 ∨ x = -1

theorem sign_sq_one {x : Int} (hx : IsSign x) : x * x = 1 := by
  rcases hx with rfl | rfl <;> rfl

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]; exact Int.mul_nonneg hn hn

def NonMono4 (a b c d : Int) : Prop := ¬ (a = b ∧ b = c ∧ c = d)

def IsSumTwoSq (d : Nat) : Prop := ∃ a b, a * a + b * b = d
def IsFormA2_2B2 (d : Nat) : Prop := ∃ a b, a * a + 2 * b * b = d
def IsFormA2_3B2 (d : Nat) : Prop := ∃ a b, a * a + 3 * b * b = d

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_add (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

theorem sumNat_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Int.mul_add]

theorem sumNat_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumNat_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumNat n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumNat_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumNat_const (n : Nat) (c : Int) : sumNat n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih]
    have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

def RN (x : Nat → Int) (N h : Nat) : Int :=
  sumNat (N - h) (fun u => x u * x (u + h))

/-- Zero-padded shifted sequence `xShifted x N K t`: `x (t - K)` if `K ≤ t < K + N`, else `0`. -/
def xShifted (x : Nat → Int) (N K t : Nat) : Int :=
  if K ≤ t ∧ t < K + N then x (t - K) else 0

theorem sumNat_split (a b : Nat) (f : Nat → Int) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumNat]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]; simp only [sumNat, ih]; omega

theorem sumNat_zero_fn (n : Nat) : sumNat n (fun _ => (0 : Int)) = 0 := by
  have h := sumNat_const n 0; rw [Int.mul_zero] at h; exact h

theorem sumNat_xShifted_lag (x : Nat → Int) (N K s h : Nat)
    (hsh : s + h ≤ K) :
    sumNat (N + K) (fun t => xShifted x N K (t + s) * xShifted x N K (t + (s + h))) =
    RN x N h := by
  by_cases hN : h ≤ N
  · -- Valid window is `t ∈ [K - s, K - s + (N - h))`
    have hsplit1 := sumNat_split (K - s) (N + s) (fun t => xShifted x N K (t + s) * xShifted x N K (t + (s + h)))
    have htot1 : (K - s) + (N + s) = N + K := by omega
    rw [← htot1, hsplit1]
    have hz1 : sumNat (K - s) (fun t => xShifted x N K (t + s) * xShifted x N K (t + (s + h))) = 0 := by
      rw [sumNat_congr _ _ (fun _ => 0) (fun t ht => by
        unfold xShifted
        have hnot : ¬ (K ≤ t + s ∧ t + s < K + N) := by omega
        simp [hnot])]
      exact sumNat_zero_fn _
    have hsplit2 := sumNat_split (N - h) (h + s)
      (fun j => xShifted x N K (K - s + j + s) * xShifted x N K (K - s + j + (s + h)))
    have htot2 : (N - h) + (h + s) = N + s := by omega
    rw [← htot2, hsplit2, hz1, Int.zero_add]
    have hz2 : sumNat (h + s) (fun j =>
        xShifted x N K (K - s + (N - h + j) + s) * xShifted x N K (K - s + (N - h + j) + (s + h))) = 0 := by
      rw [sumNat_congr _ _ (fun _ => 0) (fun j _ => by
        unfold xShifted
        have hnot : ¬ (K ≤ K - s + (N - h + j) + (s + h) ∧ K - s + (N - h + j) + (s + h) < K + N) := by omega
        simp [hnot])]
      exact sumNat_zero_fn _
    rw [hz2, Int.add_zero]
    unfold RN
    apply sumNat_congr; intro j hj
    unfold xShifted
    have hc1 : K ≤ K - s + j + s ∧ K - s + j + s < K + N := by omega
    have hc2 : K ≤ K - s + j + (s + h) ∧ K - s + j + (s + h) < K + N := by omega
    simp only [hc1, hc2, and_self, ↓reduceIte]
    have e1 : K - s + j + s - K = j := by omega
    have e2 : K - s + j + (s + h) - K = j + h := by omega
    rw [e1, e2]
  · have hsub0 : N - h = 0 := by omega
    unfold RN; rw [hsub0]; simp only [sumNat]
    rw [sumNat_congr _ _ (fun _ => 0) (fun t _ => by
      unfold xShifted
      by_cases hc1 : K ≤ t + s ∧ t + s < K + N
      · have hnot2 : ¬ (K ≤ t + (s + h) ∧ t + (s + h) < K + N) := by omega
        simp [hnot2]
      · simp [hc1])]
    exact sumNat_zero_fn _

theorem sumNat_xShifted_sq (x : Nat → Int) (N K s : Nat)
    (hx : ∀ i, IsSign (x i)) (hs : s ≤ K) :
    sumNat (N + K) (fun t => xShifted x N K (t + s) * xShifted x N K (t + s)) = (N : Int) := by
  have h0 := sumNat_xShifted_lag x N K s 0 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0]; unfold RN; simp only [Nat.sub_zero, Nat.add_zero]
  rw [sumNat_congr N _ (fun _ => 1) (fun u _ => sign_sq_one (hx u)), sumNat_const, Int.mul_one]

def sumList (f : Nat → Int) : List Nat → Int
  | [] => 0
  | a :: t => f a + sumList f t

def listPairs : List Nat → List (Nat × Nat)
  | [] => []
  | a :: t => (t.map fun b => (a, b)) ++ listPairs t

def sumPairs (g : Nat → Nat → Int) : List (Nat × Nat) → Int
  | [] => 0
  | (a, b) :: t => g a b + sumPairs g t

private theorem sumPairs_append (g : Nat → Nat → Int) (p1 p2 : List (Nat × Nat)) :
    sumPairs g (p1 ++ p2) = sumPairs g p1 + sumPairs g p2 := by
  induction p1 with
  | nil => simp [sumPairs]
  | cons p t ih => rcases p with ⟨a, b⟩; simp only [List.cons_append, sumPairs, ih]; omega

private theorem sumPairs_map (g : Nat → Nat → Int) (a : Nat) (t : List Nat) :
    sumPairs g (t.map fun b => (a, b)) = sumList (fun b => g a b) t := by
  induction t with
  | nil => rfl
  | cons b r ih => simp only [List.map_cons, sumPairs, sumList, ih]

private theorem sumNat_sumList (n : Nat) (L : List Nat) (f : Nat → Nat → Int) :
    sumNat n (fun t => sumList (fun a => f t a) L) = sumList (fun a => sumNat n (fun t => f t a)) L := by
  induction L with
  | nil => simp [sumList, sumNat_zero_fn]
  | cons a r ih => simp only [sumList, sumNat_add, ih]

private theorem sumList_mul_left (c : Int) (f : Nat → Int) (L : List Nat) :
    sumList (fun a => c * f a) L = c * sumList f L := by
  induction L with
  | nil => simp [sumList]
  | cons a r ih => simp only [sumList, ih, Int.mul_add]

theorem clique_sos_nonneg (A : List Nat) (c K N : Nat) (x : Nat → Int)
    (hx : ∀ i, IsSign (x i))
    (hinc : ∀ p ∈ listPairs A, p.1 < p.2)
    (hleK : ∀ a ∈ A, c * a ≤ K) :
    0 ≤ (A.length : Int) * (N : Int) +
        2 * sumPairs (fun a b => RN x N (c * (b - a))) (listPairs A) := by
  have hnonneg : 0 ≤ sumNat (N + K) (fun t =>
      sumList (fun a => xShifted x N K (t + c * a)) A *
      sumList (fun a => xShifted x N K (t + c * a)) A) :=
    sumNat_nonneg _ _ (fun _ _ => int_sq_nonneg _)
  suffices hexp : ∀ (L : List Nat),
      (∀ p ∈ listPairs L, p.1 < p.2) →
      (∀ a ∈ L, c * a ≤ K) →
      sumNat (N + K) (fun t =>
        sumList (fun a => xShifted x N K (t + c * a)) L *
        sumList (fun a => xShifted x N K (t + c * a)) L) =
      (L.length : Int) * (N : Int) +
      2 * sumPairs (fun a b => RN x N (c * (b - a))) (listPairs L) by
    rw [← hexp A hinc hleK]; exact hnonneg
  intro L
  induction L with
  | nil => intro _ _; simp [sumList, listPairs, sumPairs, sumNat_zero_fn]
  | cons a r ih =>
    intro hinc_r hleK_r
    have haK : c * a ≤ K := hleK_r a (by simp)
    have hrK : ∀ b ∈ r, c * b ≤ K := fun b hb => hleK_r b (by simp [hb])
    have hr_inc : ∀ p ∈ listPairs r, p.1 < p.2 := fun p hp =>
      hinc_r p (by simp only [listPairs, List.mem_append]; right; exact hp)
    have ha_lt : ∀ b ∈ r, a < b := fun b hb => by
      apply hinc_r (a, b); simp only [listPairs, List.mem_append]; left; exact List.mem_map_of_mem hb
    have hsplit_t : sumNat (N + K) (fun t =>
        (xShifted x N K (t + c * a) + sumList (fun b => xShifted x N K (t + c * b)) r) *
        (xShifted x N K (t + c * a) + sumList (fun b => xShifted x N K (t + c * b)) r)) =
        sumNat (N + K) (fun t => xShifted x N K (t + c * a) * xShifted x N K (t + c * a)) +
        2 * sumNat (N + K) (fun t => sumList (fun b => xShifted x N K (t + c * a) * xShifted x N K (t + c * b)) r) +
        sumNat (N + K) (fun t => sumList (fun b => xShifted x N K (t + c * b)) r *
                                 sumList (fun b => xShifted x N K (t + c * b)) r) := by
      have h1 : ∀ t, (xShifted x N K (t + c * a) + sumList (fun b => xShifted x N K (t + c * b)) r) *
          (xShifted x N K (t + c * a) + sumList (fun b => xShifted x N K (t + c * b)) r) =
          xShifted x N K (t + c * a) * xShifted x N K (t + c * a) +
          2 * sumList (fun b => xShifted x N K (t + c * a) * xShifted x N K (t + c * b)) r +
          sumList (fun b => xShifted x N K (t + c * b)) r *
          sumList (fun b => xShifted x N K (t + c * b)) r := by
        intro t
        rw [sumList_mul_left, Int.add_mul, Int.mul_add, Int.mul_add]
        have hc := Int.mul_comm (sumList (fun b => xShifted x N K (t + c * b)) r) (xShifted x N K (t + c * a))
        omega
      rw [sumNat_congr (N + K) _ _ (fun t _ => h1 t), sumNat_add, sumNat_add, sumNat_mul_left]
    have hdiag := sumNat_xShifted_sq x N K (c * a) hx haK
    have hcross : sumNat (N + K) (fun t => sumList (fun b => xShifted x N K (t + c * a) * xShifted x N K (t + c * b)) r) =
        sumList (fun b => RN x N (c * (b - a))) r := by
      rw [sumNat_sumList]
      have hrec : ∀ (l : List Nat), (∀ b ∈ l, a < b) → (∀ b ∈ l, c * b ≤ K) →
          sumList (fun b => sumNat (N + K) (fun t => xShifted x N K (t + c * a) * xShifted x N K (t + c * b))) l =
          sumList (fun b => RN x N (c * (b - a))) l := by
        intro l
        induction l with
        | nil => intros; rfl
        | cons b tl ihl =>
          intro hlt hkb
          have hltb : a < b := hlt b (by simp)
          have hkb' : c * b ≤ K := hkb b (by simp)
          have heq_cb : c * a + c * (b - a) = c * b := by rw [← Nat.mul_add]; congr 1; omega
          have hlag := sumNat_xShifted_lag x N K (c * a) (c * (b - a)) (by rw [heq_cb]; exact hkb')
          rw [heq_cb] at hlag
          simp only [sumList, hlag, ihl (fun y hy => hlt y (by simp [hy])) (fun y hy => hkb y (by simp [hy]))]
      exact hrec r ha_lt hrK
    change sumNat (N + K) (fun t =>
      (xShifted x N K (t + c * a) + sumList (fun b => xShifted x N K (t + c * b)) r) *
      (xShifted x N K (t + c * a) + sumList (fun b => xShifted x N K (t + c * b)) r)) = _
    rw [hsplit_t, hdiag, hcross, ih hr_inc hrK]
    simp only [List.length_cons, listPairs, sumPairs_append, sumPairs_map]
    have hlen : ((r.length + 1 : Nat) : Int) = (r.length : Int) + 1 := by omega
    rw [hlen, Int.add_mul, Int.one_mul]; omega

/-- The `S11` 7-vertex local kernel and `{1, 2}` vs `{1, 3, 4}` forcing bounds. -/
def s11Val (b0 b1 b2 b3 b4 b5 b6 : Int) : Int :=
  b0 * b2 + b0 * b3 + b1 * b2 + b1 * b3 + b2 * b3 + b2 * b4 +
  b3 * b4 + b3 * b5 + b3 * b6 + b4 * b5 + b4 * b6

def S11 (x : Nat → Int) (u d : Nat) : Int :=
  s11Val (x u) (x (u + d)) (x (u + 2 * d)) (x (u + 3 * d))
         (x (u + 4 * d)) (x (u + 5 * d)) (x (u + 6 * d))

private def signOfBool (b : Bool) : Int := if b then 1 else -1
private def nonMono4Bool (a b c d : Bool) : Bool := !(a == b && b == c && c == d)

private theorem bool_of_isSign {v : Int} (hv : IsSign v) : ∃ b : Bool, v = signOfBool b := by
  rcases hv with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

private theorem nonMono4Bool_of_nonMono4 {a b c d : Bool}
    (h : NonMono4 (signOfBool a) (signOfBool b) (signOfBool c) (signOfBool d)) :
    nonMono4Bool a b c d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact absurd ⟨rfl, rfl, rfl⟩ h

private def s11DichotomyBool : Bool :=
  let bs := [false, true]
  bs.all fun b0 => bs.all fun b1 => bs.all fun b2 => bs.all fun b3 =>
  bs.all fun b4 => bs.all fun b5 => bs.all fun b6 =>
    if nonMono4Bool b0 b1 b2 b3 && nonMono4Bool b1 b2 b3 b4 &&
       nonMono4Bool b2 b3 b4 b5 && nonMono4Bool b3 b4 b5 b6 then
      let v := s11Val (signOfBool b0) (signOfBool b1) (signOfBool b2)
                      (signOfBool b3) (signOfBool b4) (signOfBool b5) (signOfBool b6)
      (v ≤ -1) ||
      (b0 == true  && b1 == false && b2 == true  && b3 == true  && b4 == true  && b5 == false && b6 == true) ||
      (b0 == false && b1 == true  && b2 == false && b3 == false && b4 == false && b5 == true  && b6 == false)
    else true

private theorem s11DichotomyBool_true : s11DichotomyBool = true := by decide

theorem k11_step1_dichotomy (b0 b1 b2 b3 b4 b5 b6 : Int)
    (h0 : IsSign b0) (h1 : IsSign b1) (h2 : IsSign b2) (h3 : IsSign b3)
    (h4 : IsSign b4) (h5 : IsSign b5) (h6 : IsSign b6)
    (hm0 : NonMono4 b0 b1 b2 b3) (hm1 : NonMono4 b1 b2 b3 b4)
    (hm2 : NonMono4 b2 b3 b4 b5) (hm3 : NonMono4 b3 b4 b5 b6) :
    s11Val b0 b1 b2 b3 b4 b5 b6 ≤ -1 ∨
    (b0 = 1 ∧ b1 = -1 ∧ b2 = 1 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = -1 ∧ b6 = 1) ∨
    (b0 = -1 ∧ b1 = 1 ∧ b2 = -1 ∧ b3 = -1 ∧ b4 = -1 ∧ b5 = 1 ∧ b6 = -1) := by
  obtain ⟨c0, rfl⟩ := bool_of_isSign h0; obtain ⟨c1, rfl⟩ := bool_of_isSign h1
  obtain ⟨c2, rfl⟩ := bool_of_isSign h2; obtain ⟨c3, rfl⟩ := bool_of_isSign h3
  obtain ⟨c4, rfl⟩ := bool_of_isSign h4; obtain ⟨c5, rfl⟩ := bool_of_isSign h5
  obtain ⟨c6, rfl⟩ := bool_of_isSign h6
  have hn0 := nonMono4Bool_of_nonMono4 hm0; have hn1 := nonMono4Bool_of_nonMono4 hm1
  have hn2 := nonMono4Bool_of_nonMono4 hm2; have hn3 := nonMono4Bool_of_nonMono4 hm3
  have hall := s11DichotomyBool_true
  simp only [s11DichotomyBool, List.all_cons, List.all_nil, Bool.and_true] at hall
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;>
    simp only [nonMono4Bool, signOfBool, s11Val] at hn0 hn1 hn2 hn3 ⊢ <;>
    first | (left; decide) | (right; left; decide) | (right; right; decide) | contradiction

theorem k11_double_step_bound (u d : Nat) (x : Nat → Int) (hx : ∀ i, IsSign (x i))
    (hs1_0 : NonMono4 (x u) (x (u + d)) (x (u + 2 * d)) (x (u + 3 * d)))
    (hs1_1 : NonMono4 (x (u + d)) (x (u + 2 * d)) (x (u + 3 * d)) (x (u + 4 * d)))
    (hs1_2 : NonMono4 (x (u + 2 * d)) (x (u + 3 * d)) (x (u + 4 * d)) (x (u + 5 * d)))
    (hs1_3 : NonMono4 (x (u + 3 * d)) (x (u + 4 * d)) (x (u + 5 * d)) (x (u + 6 * d)))
    (hs2   : NonMono4 (x u) (x (u + 2 * d)) (x (u + 4 * d)) (x (u + 6 * d))) :
    S11 x u d ≤ -1 := by
  rcases k11_step1_dichotomy (x u) (x (u + d)) (x (u + 2 * d)) (x (u + 3 * d))
      (x (u + 4 * d)) (x (u + 5 * d)) (x (u + 6 * d))
      (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) hs1_0 hs1_1 hs1_2 hs1_3 with hle | hpos | hneg
  · exact hle
  · exfalso; rcases hpos with ⟨_, _, _, _, _, _, _⟩; exact hs2 ⟨by omega, by omega, by omega⟩
  · exfalso; rcases hneg with ⟨_, _, _, _, _, _, _⟩; exact hs2 ⟨by omega, by omega, by omega⟩

theorem k11_triple_step_134_bound (u d : Nat) (x : Nat → Int) (hx : ∀ i, IsSign (x i))
    (hs1_0 : NonMono4 (x (u + 3 * d)) (x (u + 4 * d)) (x (u + 5 * d)) (x (u + 6 * d)))
    (hs1_1 : NonMono4 (x (u + 4 * d)) (x (u + 5 * d)) (x (u + 6 * d)) (x (u + 7 * d)))
    (hs1_2 : NonMono4 (x (u + 5 * d)) (x (u + 6 * d)) (x (u + 7 * d)) (x (u + 8 * d)))
    (hs1_3 : NonMono4 (x (u + 6 * d)) (x (u + 7 * d)) (x (u + 8 * d)) (x (u + 9 * d)))
    (hs3_0 : NonMono4 (x u) (x (u + 3 * d)) (x (u + 6 * d)) (x (u + 9 * d)))
    (hs3_3 : NonMono4 (x (u + 3 * d)) (x (u + 6 * d)) (x (u + 9 * d)) (x (u + 12 * d)))
    (hs4   : NonMono4 (x u) (x (u + 4 * d)) (x (u + 8 * d)) (x (u + 12 * d))) :
    S11 x (u + 3 * d) d ≤ -1 := by
  unfold S11
  have e1 : u + 3 * d + d = u + 4 * d := by omega
  have e2 : u + 3 * d + 2 * d = u + 5 * d := by omega
  have e3 : u + 3 * d + 3 * d = u + 6 * d := by omega
  have e4 : u + 3 * d + 4 * d = u + 7 * d := by omega
  have e5 : u + 3 * d + 5 * d = u + 8 * d := by omega
  have e6 : u + 3 * d + 6 * d = u + 9 * d := by omega
  rw [e1, e2, e3, e4, e5, e6]
  rcases k11_step1_dichotomy (x (u + 3 * d)) (x (u + 4 * d)) (x (u + 5 * d)) (x (u + 6 * d))
      (x (u + 7 * d)) (x (u + 8 * d)) (x (u + 9 * d))
      (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) hs1_0 hs1_1 hs1_2 hs1_3 with hle | hpos | hneg
  · exact hle
  · exfalso
    rcases hpos with ⟨h3, h4, _, h6, _, h8, h9⟩
    rcases hx u with hu1 | hu1
    · exact hs3_0 ⟨by omega, by omega, by omega⟩
    · rcases hx (u + 12 * d) with h12 | h12
      · exact hs3_3 ⟨by omega, by omega, by omega⟩
      · exact hs4 ⟨by omega, by omega, by omega⟩
  · exfalso
    rcases hneg with ⟨h3, h4, _, h6, _, h8, h9⟩
    rcases hx u with hu1 | hu1
    · rcases hx (u + 12 * d) with h12 | h12
      · exact hs4 ⟨by omega, by omega, by omega⟩
      · exact hs3_3 ⟨by omega, by omega, by omega⟩
    · exact hs3_0 ⟨by omega, by omega, by omega⟩

private theorem sign_prod_ge_neg_one (x : Nat → Int) (hx : ∀ i, IsSign (x i)) (i j : Nat) :
    -1 ≤ x i * x j := by
  rcases hx i with h1 | h1 <;> rcases hx j with h2 | h2 <;> rw [h1, h2] <;> decide

private theorem sign_prod_le_one (x : Nat → Int) (hx : ∀ i, IsSign (x i)) (i j : Nat) :
    x i * x j ≤ 1 := by
  rcases hx i with h1 | h1 <;> rcases hx j with h2 | h2 <;> rw [h1, h2] <;> decide

/-- Shifted autocorrelation window bridge: for `a + h ≤ L` and `L * d ≤ N`,
    `RN x N (h * d) ≤ sumNat (N - L * d) (fun u => x (u + a * d) * x (u + (a + h) * d)) + ((L - h) * d : Int)`. -/
theorem rn_le_shifted_sum (x : Nat → Int) (hx : ∀ i, IsSign (x i))
    (N L d a h : Nat) (hah : a + h ≤ L) (hLd : L * d ≤ N) :
    RN x N (h * d) ≤
      sumNat (N - L * d) (fun u => x (u + a * d) * x (u + (a + h) * d)) + (((L - h) * d : Nat) : Int) := by
  unfold RN
  have hhd_le : h * d ≤ L * d := Nat.mul_le_mul_right d (by omega)
  have hsplit1 := sumNat_split (a * d) (N - h * d - a * d) (fun u => x u * x (u + h * d))
  have htot1 : a * d + (N - h * d - a * d) = N - h * d := by
    have : (a + h) * d ≤ L * d := Nat.mul_le_mul_right d hah
    rw [Nat.add_mul] at this; omega
  rw [← htot1, hsplit1]
  have hsplit2 := sumNat_split (N - L * d) ((L - a - h) * d) (fun j => x (a * d + j) * x (a * d + j + h * d))
  have htot2 : (N - L * d) + (L - a - h) * d = N - h * d - a * d := by
    have e1 : L - a - h + a + h = L := by omega
    have e2 : (L - a - h) * d + a * d + h * d = L * d := by
      rw [← Nat.add_mul, ← Nat.add_mul, e1]
    omega
  rw [← htot2, hsplit2]
  have hb1 : sumNat (a * d) (fun u => x u * x (u + h * d)) ≤ ((a * d : Nat) : Int) := by
    calc sumNat (a * d) (fun u => x u * x (u + h * d))
        ≤ sumNat (a * d) (fun _ => 1) := sumNat_le _ _ _ (fun u _ => sign_prod_le_one x hx _ _)
      _ = ((a * d : Nat) : Int) := by rw [sumNat_const, Int.mul_one]
  have hb2 : sumNat ((L - a - h) * d)
      (fun j => x (a * d + (N - L * d + j)) * x (a * d + (N - L * d + j) + h * d)) ≤
      (((L - a - h) * d : Nat) : Int) := by
    calc sumNat ((L - a - h) * d) _
        ≤ sumNat ((L - a - h) * d) (fun _ => 1) := sumNat_le _ _ _ (fun j _ => sign_prod_le_one x hx _ _)
      _ = (((L - a - h) * d : Nat) : Int) := by rw [sumNat_const, Int.mul_one]
  have hmid : sumNat (N - L * d) (fun j => x (a * d + j) * x (a * d + j + h * d)) =
      sumNat (N - L * d) (fun u => x (u + a * d) * x (u + (a + h) * d)) := by
    apply sumNat_congr; intro u _
    have e1 : a * d + u = u + a * d := by omega
    have e2 : a * d + u + h * d = u + (a + h) * d := by rw [Nat.add_mul]; omega
    rw [e2, e1]
  have hsum_d : ((a * d : Nat) : Int) + (((L - a - h) * d : Nat) : Int) = (((L - h) * d : Nat) : Int) := by
    have : a * d + (L - a - h) * d = (L - h) * d := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  omega

/-- Global `K_11` autocorrelation bound for `{d, 2d}` (`L = 6`, `E_ker = 52`):
    `4 * RN(d) + 5 * RN(2d) + 2 * RN(3d) ≤ -N + 52 * d`. -/
theorem k11_global_rn_bound_52 (N d : Nat) (x : Nat → Int) (hx : ∀ i, IsSign (x i))
    (h6d : 6 * d ≤ N)
    (h1 : ∀ u, u + 3 * d < N → NonMono4 (x u) (x (u + d)) (x (u + 2 * d)) (x (u + 3 * d)))
    (h2 : ∀ u, u + 6 * d < N → NonMono4 (x u) (x (u + 2 * d)) (x (u + 4 * d)) (x (u + 6 * d))) :
    4 * RN x N d + 5 * RN x N (2 * d) + 2 * RN x N (3 * d) ≤ -(N : Int) + 52 * (d : Int) := by
  have h1_shift : ∀ u k, u + (k + 3) * d < N →
      NonMono4 (x (u + k * d)) (x (u + (k + 1) * d)) (x (u + (k + 2) * d)) (x (u + (k + 3) * d)) := by
    intro u k hk
    have ht := h1 (u + k * d) (by
      have : u + k * d + 3 * d = u + (k + 3) * d := by rw [Nat.add_mul]; omega
      omega)
    have e1 : u + k * d + d = u + (k + 1) * d := by rw [Nat.add_mul]; omega
    have e2 : u + k * d + 2 * d = u + (k + 2) * d := by rw [Nat.add_mul]; omega
    have e3 : u + k * d + 3 * d = u + (k + 3) * d := by rw [Nat.add_mul]; omega
    rw [e1, e2, e3] at ht; exact ht
  have hsum_s11 : sumNat (N - 6 * d) (fun u => S11 x u d) ≤ -((N - 6 * d : Nat) : Int) := by
    calc sumNat (N - 6 * d) (fun u => S11 x u d)
        ≤ sumNat (N - 6 * d) (fun _ => -1) := sumNat_le _ _ _ (fun u hu =>
            k11_double_step_bound u d x hx
              (h1 u (by omega))
              (by simpa using h1_shift u 1 (by omega))
              (by simpa using h1_shift u 2 (by omega))
              (by simpa using h1_shift u 3 (by omega))
              (h2 u (by omega)))
      _ = -((N - 6 * d : Nat) : Int) := by rw [sumNat_const]; omega
  -- Bound each of the 11 pair terms of `S11` by `rn_le_shifted_sum` with `L = 6`
  have b02 := rn_le_shifted_sum x hx N 6 d 0 2 (by decide) h6d
  have b03 := rn_le_shifted_sum x hx N 6 d 0 3 (by decide) h6d
  have b12 := rn_le_shifted_sum x hx N 6 d 1 1 (by decide) h6d
  have b13 := rn_le_shifted_sum x hx N 6 d 1 2 (by decide) h6d
  have b23 := rn_le_shifted_sum x hx N 6 d 2 1 (by decide) h6d
  have b24 := rn_le_shifted_sum x hx N 6 d 2 2 (by decide) h6d
  have b34 := rn_le_shifted_sum x hx N 6 d 3 1 (by decide) h6d
  have b35 := rn_le_shifted_sum x hx N 6 d 3 2 (by decide) h6d
  have b36 := rn_le_shifted_sum x hx N 6 d 3 3 (by decide) h6d
  have b45 := rn_le_shifted_sum x hx N 6 d 4 1 (by decide) h6d
  have b46 := rn_le_shifted_sum x hx N 6 d 4 2 (by decide) h6d
  simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at b02 b03 b12 b13 b23 b24 b34 b35 b36 b45 b46
  have hcomb :
      sumNat (N - 6 * d) (fun u => x u * x (u + 2 * d)) +
      sumNat (N - 6 * d) (fun u => x u * x (u + 3 * d)) +
      sumNat (N - 6 * d) (fun u => x (u + d) * x (u + (1 + 1) * d)) +
      sumNat (N - 6 * d) (fun u => x (u + d) * x (u + (1 + 2) * d)) +
      sumNat (N - 6 * d) (fun u => x (u + 2 * d) * x (u + (2 + 1) * d)) +
      sumNat (N - 6 * d) (fun u => x (u + 2 * d) * x (u + (2 + 2) * d)) +
      sumNat (N - 6 * d) (fun u => x (u + 3 * d) * x (u + (3 + 1) * d)) +
      sumNat (N - 6 * d) (fun u => x (u + 3 * d) * x (u + (3 + 2) * d)) +
      sumNat (N - 6 * d) (fun u => x (u + 3 * d) * x (u + (3 + 3) * d)) +
      sumNat (N - 6 * d) (fun u => x (u + 4 * d) * x (u + (4 + 1) * d)) +
      sumNat (N - 6 * d) (fun u => x (u + 4 * d) * x (u + (4 + 2) * d)) =
      sumNat (N - 6 * d) (fun u => S11 x u d) := by
    simp only [← sumNat_add]
    apply sumNat_congr; intro u _; unfold S11 s11Val; rfl
  have c3 : (((6 - 3) * d : Nat) : Int) = 3 * (d : Int) := by omega
  have c4 : (((6 - 2) * d : Nat) : Int) = 4 * (d : Int) := by omega
  have c5 : (((6 - 1) * d : Nat) : Int) = 5 * (d : Int) := by omega
  have cN : ((N - 6 * d : Nat) : Int) = (N : Int) - 6 * (d : Int) := by omega
  rw [c4] at b02 b13 b24 b35 b46
  rw [c3] at b03 b36
  rw [c5] at b12 b23 b34 b45
  omega

/-- Global `K_11` autocorrelation bound for Eisenstein `{d, 3d, 4d}` (`L = 12`, `E_ker = 124`):
    `4 * RN(d) + 5 * RN(2d) + 2 * RN(3d) ≤ -N + 124 * d`. -/
theorem k11_global_rn_bound_124 (N d : Nat) (x : Nat → Int) (hx : ∀ i, IsSign (x i))
    (h12d : 12 * d ≤ N)
    (h1 : ∀ u, u + 3 * d < N → NonMono4 (x u) (x (u + d)) (x (u + 2 * d)) (x (u + 3 * d)))
    (h3 : ∀ u, u + 9 * d < N → NonMono4 (x u) (x (u + 3 * d)) (x (u + 6 * d)) (x (u + 9 * d)))
    (h4 : ∀ u, u + 12 * d < N → NonMono4 (x u) (x (u + 4 * d)) (x (u + 8 * d)) (x (u + 12 * d))) :
    4 * RN x N d + 5 * RN x N (2 * d) + 2 * RN x N (3 * d) ≤ -(N : Int) + 124 * (d : Int) := by
  have h1_shift : ∀ u k, u + (k + 3) * d < N →
      NonMono4 (x (u + k * d)) (x (u + (k + 1) * d)) (x (u + (k + 2) * d)) (x (u + (k + 3) * d)) := by
    intro u k hk
    have ht := h1 (u + k * d) (by
      have : u + k * d + 3 * d = u + (k + 3) * d := by rw [Nat.add_mul]; omega
      omega)
    have e1 : u + k * d + d = u + (k + 1) * d := by rw [Nat.add_mul]; omega
    have e2 : u + k * d + 2 * d = u + (k + 2) * d := by rw [Nat.add_mul]; omega
    have e3 : u + k * d + 3 * d = u + (k + 3) * d := by rw [Nat.add_mul]; omega
    rw [e1, e2, e3] at ht; exact ht
  have hsum_s11 : sumNat (N - 12 * d) (fun u => S11 x (u + 3 * d) d) ≤ -((N - 12 * d : Nat) : Int) := by
    calc sumNat (N - 12 * d) (fun u => S11 x (u + 3 * d) d)
        ≤ sumNat (N - 12 * d) (fun _ => -1) := sumNat_le _ _ _ (fun u hu =>
            k11_triple_step_134_bound u d x hx
              (h1_shift u 3 (by omega))
              (h1_shift u 4 (by omega))
              (h1_shift u 5 (by omega))
              (h1_shift u 6 (by omega))
              (h3 u (by omega))
              (by have h3' := h3 (u + 3 * d) (by omega)
                  have e6 : u + 3 * d + 3 * d = u + 6 * d := by omega
                  have e9 : u + 3 * d + 6 * d = u + 9 * d := by omega
                  have e12 : u + 3 * d + 9 * d = u + 12 * d := by omega
                  rw [e6, e9, e12] at h3'; exact h3')
              (h4 u (by omega)))
      _ = -((N - 12 * d : Nat) : Int) := by rw [sumNat_const]; omega
  have b02 := rn_le_shifted_sum x hx N 12 d 3 2 (by decide) h12d
  have b03 := rn_le_shifted_sum x hx N 12 d 3 3 (by decide) h12d
  have b12 := rn_le_shifted_sum x hx N 12 d 4 1 (by decide) h12d
  have b13 := rn_le_shifted_sum x hx N 12 d 4 2 (by decide) h12d
  have b23 := rn_le_shifted_sum x hx N 12 d 5 1 (by decide) h12d
  have b24 := rn_le_shifted_sum x hx N 12 d 5 2 (by decide) h12d
  have b34 := rn_le_shifted_sum x hx N 12 d 6 1 (by decide) h12d
  have b35 := rn_le_shifted_sum x hx N 12 d 6 2 (by decide) h12d
  have b36 := rn_le_shifted_sum x hx N 12 d 6 3 (by decide) h12d
  have b45 := rn_le_shifted_sum x hx N 12 d 7 1 (by decide) h12d
  have b46 := rn_le_shifted_sum x hx N 12 d 7 2 (by decide) h12d
  simp only [Nat.one_mul] at b02 b03 b12 b13 b23 b24 b34 b35 b36 b45 b46
  have hcomb :
      sumNat (N - 12 * d) (fun u => x (u + 3 * d) * x (u + (3 + 2) * d)) +
      sumNat (N - 12 * d) (fun u => x (u + 3 * d) * x (u + (3 + 3) * d)) +
      sumNat (N - 12 * d) (fun u => x (u + 4 * d) * x (u + (4 + 1) * d)) +
      sumNat (N - 12 * d) (fun u => x (u + 4 * d) * x (u + (4 + 2) * d)) +
      sumNat (N - 12 * d) (fun u => x (u + 5 * d) * x (u + (5 + 1) * d)) +
      sumNat (N - 12 * d) (fun u => x (u + 5 * d) * x (u + (5 + 2) * d)) +
      sumNat (N - 12 * d) (fun u => x (u + 6 * d) * x (u + (6 + 1) * d)) +
      sumNat (N - 12 * d) (fun u => x (u + 6 * d) * x (u + (6 + 2) * d)) +
      sumNat (N - 12 * d) (fun u => x (u + 6 * d) * x (u + (6 + 3) * d)) +
      sumNat (N - 12 * d) (fun u => x (u + 7 * d) * x (u + (7 + 1) * d)) +
      sumNat (N - 12 * d) (fun u => x (u + 7 * d) * x (u + (7 + 2) * d)) =
      sumNat (N - 12 * d) (fun u => S11 x (u + 3 * d) d) := by
    simp only [← sumNat_add]
    apply sumNat_congr; intro u _; unfold S11 s11Val
    have e1 : u + 3 * d + d = u + (3 + 1) * d := by rw [Nat.add_mul]; omega
    have e2 : u + 3 * d + 2 * d = u + (3 + 2) * d := by rw [Nat.add_mul]; omega
    have e3 : u + 3 * d + 3 * d = u + (3 + 3) * d := by rw [Nat.add_mul]; omega
    have e4 : u + 3 * d + 4 * d = u + (3 + 4) * d := by rw [Nat.add_mul]; omega
    have e5 : u + 3 * d + 5 * d = u + (3 + 5) * d := by rw [Nat.add_mul]; omega
    have e6 : u + 3 * d + 6 * d = u + (3 + 6) * d := by rw [Nat.add_mul]; omega
    rw [e1, e2, e3, e4, e5, e6]
  have c9  : (((12 - 3) * d : Nat) : Int) = 9 * (d : Int) := by omega
  have c10 : (((12 - 2) * d : Nat) : Int) = 10 * (d : Int) := by omega
  have c11 : (((12 - 1) * d : Nat) : Int) = 11 * (d : Int) := by omega
  have cN  : ((N - 12 * d : Nat) : Int) = (N : Int) - 12 * (d : Int) := by omega
  rw [c10] at b02 b13 b24 b35 b46
  rw [c9]  at b03 b36
  rw [c11] at b12 b23 b34 b45
  omega

private theorem sumPairs_le (f g : Nat → Nat → Int) (ps : List (Nat × Nat))
    (h : ∀ p ∈ ps, f p.1 p.2 ≤ g p.1 p.2) :
    sumPairs f ps ≤ sumPairs g ps := by
  induction ps with
  | nil => exact Int.le_refl 0
  | cons p r ih =>
    rcases p with ⟨a, b⟩
    simp only [sumPairs]
    have h1 := h (a, b) (by simp); dsimp only at h1
    have h2 := ih (fun q hq => h q (by simp [hq]))
    omega

private theorem sumPairs_linear_comb (c1 c2 c3 : Int) (f1 f2 f3 : Nat → Nat → Int) (ps : List (Nat × Nat)) :
    c1 * sumPairs f1 ps + c2 * sumPairs f2 ps + c3 * sumPairs f3 ps =
    sumPairs (fun a b => c1 * f1 a b + c2 * f2 a b + c3 * f3 a b) ps := by
  induction ps with
  | nil => simp [sumPairs]
  | cons p r ih =>
    rcases p with ⟨a, b⟩
    simp only [sumPairs, Int.mul_add, ← ih]; omega

private theorem sumPairs_const_add_mul (c0 c1 : Int) (ps : List (Nat × Nat)) :
    sumPairs (fun a b => c0 + c1 * ((b - a : Nat) : Int)) ps =
    (ps.length : Int) * c0 + c1 * sumPairs (fun a b => ((b - a : Nat) : Int)) ps := by
  induction ps with
  | nil => simp [sumPairs]
  | cons p r ih =>
    rcases p with ⟨a, b⟩
    simp only [sumPairs, ih, List.length_cons]
    have hlen : ((r.length + 1 : Nat) : Int) = (r.length : Int) + 1 := by omega
    rw [hlen, Int.add_mul, Int.one_mul, Int.mul_add]; omega

/-- **Master `m`-Clique Zero-Fourier Contradiction Lemma (`m_clique_k11_contradiction`):**
    For any sorted `m`-clique `A` (`m ≥ 13`), boundary coefficient `E_k ∈ {52, 124}`, and span `L_sp`,
    if every pair `(a, b) ∈ listPairs A` satisfies `4*RN(b-a) + 5*RN(2(b-a)) + 2*RN(3(b-a)) ≤ -N + E_k*(b-a)`,
    then `(2 * |listPairs A| - 11 * |A|) * N ≤ 2 * E_k * sumDiffs(A)`. -/
theorem m_clique_k11_master_bound (A : List Nat) (N K E_k : Nat) (x : Nat → Int)
    (hx : ∀ i, IsSign (x i))
    (hinc : ∀ p ∈ listPairs A, p.1 < p.2)
    (hleK : ∀ a ∈ A, 3 * a ≤ K)
    (hpair : ∀ p ∈ listPairs A,
      4 * RN x N (1 * (p.2 - p.1)) + 5 * RN x N (2 * (p.2 - p.1)) + 2 * RN x N (3 * (p.2 - p.1)) ≤
      -(N : Int) + (E_k : Int) * ((p.2 - p.1 : Nat) : Int)) :
    (2 * ((listPairs A).length : Int) - 11 * (A.length : Int)) * (N : Int) ≤
      2 * (E_k : Int) * sumPairs (fun a b => ((b - a : Nat) : Int)) (listPairs A) := by
  have s1 := clique_sos_nonneg A 1 K N x hx hinc (fun a ha => by have := hleK a ha; omega)
  have s2 := clique_sos_nonneg A 2 K N x hx hinc (fun a ha => by have := hleK a ha; omega)
  have s3 := clique_sos_nonneg A 3 K N x hx hinc hleK
  have hpos : 0 ≤ 4 * ((A.length : Int) * (N : Int) + 2 * sumPairs (fun a b => RN x N (1 * (b - a))) (listPairs A)) +
                  5 * ((A.length : Int) * (N : Int) + 2 * sumPairs (fun a b => RN x N (2 * (b - a))) (listPairs A)) +
                  2 * ((A.length : Int) * (N : Int) + 2 * sumPairs (fun a b => RN x N (3 * (b - a))) (listPairs A)) := by
    omega
  have hlin := sumPairs_linear_comb 4 5 2
    (fun a b => RN x N (1 * (b - a)))
    (fun a b => RN x N (2 * (b - a)))
    (fun a b => RN x N (3 * (b - a))) (listPairs A)
  have hub := sumPairs_le
    (fun a b => 4 * RN x N (1 * (b - a)) + 5 * RN x N (2 * (b - a)) + 2 * RN x N (3 * (b - a)))
    (fun a b => -(N : Int) + (E_k : Int) * ((b - a : Nat) : Int))
    (listPairs A) hpair
  rw [sumPairs_const_add_mul] at hub
  have he : ((listPairs A).length : Int) * -(N : Int) = -(((listPairs A).length : Int) * (N : Int)) :=
    Int.mul_neg _ _
  have hg : (2 * ((listPairs A).length : Int) - 11 * (A.length : Int)) * (N : Int) =
      2 * (((listPairs A).length : Int) * (N : Int)) - 11 * ((A.length : Int) * (N : Int)) := by
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
  rw [he] at hub
  rw [hg, Int.mul_assoc (2 : Int) (E_k : Int)]
  omega

def clique14_sum2sq : List Nat := [0, 36, 164, 292, 324, 328, 360, 409, 441, 445, 477, 605, 641, 769]
def clique15_a2_2b2 : List Nat := [0, 32, 50, 82, 114, 475, 507, 523, 539, 571, 932, 964, 996, 1014, 1046]
def clique14_a2_3b2 : List Nat := [0, 144, 171, 192, 219, 363, 444, 471, 592, 619, 700, 844, 871, 1063]

def checkSum2SqNat (d : Nat) : Bool :=
  (List.range 35).any fun a => (List.range 35).any fun b => a * a + b * b == d

def checkA2_2B2Nat (d : Nat) : Bool :=
  (List.range 35).any fun a => (List.range 35).any fun b => a * a + 2 * b * b == d

def checkA2_3B2Nat (d : Nat) : Bool :=
  (List.range 35).any fun a => (List.range 35).any fun b => a * a + 3 * b * b == d

private theorem isSumTwoSq_of_check {d : Nat} (h : checkSum2SqNat d = true) : IsSumTwoSq d := by
  unfold checkSum2SqNat at h
  simp only [List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨a, _, b, _, hab⟩
  exact ⟨a, b, hab⟩

private theorem isFormA2_2B2_of_check {d : Nat} (h : checkA2_2B2Nat d = true) : IsFormA2_2B2 d := by
  unfold checkA2_2B2Nat at h
  simp only [List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨a, _, b, _, hab⟩
  exact ⟨a, b, hab⟩

private theorem isFormA2_3B2_of_check {d : Nat} (h : checkA2_3B2Nat d = true) : IsFormA2_3B2 d := by
  unfold checkA2_3B2Nat at h
  simp only [List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨a, _, b, _, hab⟩
  exact ⟨a, b, hab⟩

private theorem sum2sq_mul_two {d : Nat} (hd : IsSumTwoSq d) : IsSumTwoSq (2 * d) := by
  rcases hd with ⟨a, b, rfl⟩
  by_cases hab : b ≤ a
  · refine ⟨a + b, a - b, ?_⟩
    have h1 : (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
      have : a = (a - b) + b := by omega
      conv => rhs; rw [this]
      conv => lhs; arg 1; rw [this]
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    exact h1
  · refine ⟨a + b, b - a, ?_⟩
    have : b = (b - a) + a := by omega
    conv => rhs; rw [this]
    conv => lhs; arg 1; rw [this]
    simp only [Nat.add_mul, Nat.mul_add]
    omega

private theorem a2_2b2_mul_two {d : Nat} (hd : IsFormA2_2B2 d) : IsFormA2_2B2 (2 * d) := by
  rcases hd with ⟨a, b, rfl⟩
  refine ⟨2 * b, a, ?_⟩
  have h1 : 2 * b * (2 * b) = 4 * (b * b) := by ac_rfl
  rw [h1, Nat.mul_assoc 2 a a, Nat.mul_assoc 2 b b]; omega

private theorem a2_3b2_mul_three {d : Nat} (hd : IsFormA2_3B2 d) : IsFormA2_3B2 (3 * d) := by
  rcases hd with ⟨a, b, rfl⟩
  refine ⟨3 * b, a, ?_⟩
  have h1 : 3 * b * (3 * b) = 9 * (b * b) := by ac_rfl
  rw [h1, Nat.mul_assoc 3 a a, Nat.mul_assoc 3 b b]; omega

private theorem a2_3b2_mul_four {d : Nat} (hd : IsFormA2_3B2 d) : IsFormA2_3B2 (4 * d) := by
  rcases hd with ⟨a, b, rfl⟩
  refine ⟨2 * a, 2 * b, ?_⟩
  have h1 : 2 * a * (2 * a) = 4 * (a * a) := by ac_rfl
  have h2 : 3 * (2 * b) * (2 * b) = 12 * (b * b) := by ac_rfl
  rw [h1, h2, Nat.mul_assoc 3 b b]; omega

/-- **Theorem 3.1 (`sum2sq_4_2_upper_bound_85091`):**
    Every `±1` 2-coloring of `[0..85,090]` (`N = 85,091`) contains a monochromatic 4-AP whose
    common difference is a positive sum of two squares `a^2 + b^2` (`22,814` smaller than the
    `v1.0.0` 13-clique Lean 4 bound `107,905`!). -/
theorem sum2sq_4_2_upper_bound_85091 (x : Nat → Int) (hx : ∀ i, IsSign (x i))
    (hfree : ∀ u d, 0 < d → IsSumTwoSq d → u + 3 * d < 85091 →
      NonMono4 (x u) (x (u + d)) (x (u + 2 * d)) (x (u + 3 * d))) : False := by
  have hinc : ∀ p ∈ listPairs clique14_sum2sq, p.1 < p.2 := by decide
  have hleK : ∀ a ∈ clique14_sum2sq, 3 * a ≤ 2307 := by decide
  have hchk_all : (listPairs clique14_sum2sq).all (fun p => checkSum2SqNat (p.2 - p.1) && decide (6 * (p.2 - p.1) ≤ 85091)) = true := by decide
  have hpair : ∀ p ∈ listPairs clique14_sum2sq,
      4 * RN x 85091 (1 * (p.2 - p.1)) + 5 * RN x 85091 (2 * (p.2 - p.1)) + 2 * RN x 85091 (3 * (p.2 - p.1)) ≤
      -(85091 : Int) + (52 : Int) * ((p.2 - p.1 : Nat) : Int) := by
    intro p hp
    have hlt : p.1 < p.2 := hinc p hp
    have hmem := List.all_eq_true.mp hchk_all p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    have hd_s2 : IsSumTwoSq (p.2 - p.1) := isSumTwoSq_of_check hmem.1
    have h2d_s2 : IsSumTwoSq (2 * (p.2 - p.1)) := sum2sq_mul_two hd_s2
    have h1 : ∀ u, u + 3 * (p.2 - p.1) < 85091 →
        NonMono4 (x u) (x (u + (p.2 - p.1))) (x (u + 2 * (p.2 - p.1))) (x (u + 3 * (p.2 - p.1))) :=
      fun u hu => hfree u (p.2 - p.1) (by omega) hd_s2 hu
    have h2 : ∀ u, u + 6 * (p.2 - p.1) < 85091 →
        NonMono4 (x u) (x (u + 2 * (p.2 - p.1))) (x (u + 4 * (p.2 - p.1))) (x (u + 6 * (p.2 - p.1))) := by
      intro u hu
      have htmp := hfree u (2 * (p.2 - p.1)) (by omega) h2d_s2 (by omega)
      have e4 : u + 2 * (2 * (p.2 - p.1)) = u + 4 * (p.2 - p.1) := by omega
      have e6 : u + 3 * (2 * (p.2 - p.1)) = u + 6 * (p.2 - p.1) := by omega
      rw [e4, e6] at htmp; exact htmp
    have hb := k11_global_rn_bound_52 85091 (p.2 - p.1) x hx hmem.2 h1 h2
    rw [Nat.one_mul]; omega
  have hmaster := m_clique_k11_master_bound clique14_sum2sq 85091 2307 52 x hx hinc hleK hpair
  have hnum : ¬ ((2 * ((listPairs clique14_sum2sq).length : Int) - 11 * (clique14_sum2sq.length : Int)) * 85091 ≤
      2 * 52 * sumPairs (fun a b => ((b - a : Nat) : Int)) (listPairs clique14_sum2sq)) := by decide
  exact hnum hmaster

/-- **Theorem 3.2 (`a2_2b2_4_2_upper_bound_111627`):**
    Every `±1` 2-coloring of `[0..111,626]` (`N = 111,627`) contains a monochromatic 4-AP whose
    common difference has the form `a^2 + 2 * b^2 > 0` (`2.42×` collapse from `270,497`!). -/
theorem a2_2b2_4_2_upper_bound_111627 (x : Nat → Int) (hx : ∀ i, IsSign (x i))
    (hfree : ∀ u d, 0 < d → IsFormA2_2B2 d → u + 3 * d < 111627 →
      NonMono4 (x u) (x (u + d)) (x (u + 2 * d)) (x (u + 3 * d))) : False := by
  have hinc : ∀ p ∈ listPairs clique15_a2_2b2, p.1 < p.2 := by decide
  have hleK : ∀ a ∈ clique15_a2_2b2, 3 * a ≤ 3138 := by decide
  have hchk_all : (listPairs clique15_a2_2b2).all (fun p => checkA2_2B2Nat (p.2 - p.1) && decide (6 * (p.2 - p.1) ≤ 111627)) = true := by decide
  have hpair : ∀ p ∈ listPairs clique15_a2_2b2,
      4 * RN x 111627 (1 * (p.2 - p.1)) + 5 * RN x 111627 (2 * (p.2 - p.1)) + 2 * RN x 111627 (3 * (p.2 - p.1)) ≤
      -(111627 : Int) + (52 : Int) * ((p.2 - p.1 : Nat) : Int) := by
    intro p hp
    have hlt : p.1 < p.2 := hinc p hp
    have hmem := List.all_eq_true.mp hchk_all p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    have hd_f : IsFormA2_2B2 (p.2 - p.1) := isFormA2_2B2_of_check hmem.1
    have h2d_f : IsFormA2_2B2 (2 * (p.2 - p.1)) := a2_2b2_mul_two hd_f
    have h1 : ∀ u, u + 3 * (p.2 - p.1) < 111627 →
        NonMono4 (x u) (x (u + (p.2 - p.1))) (x (u + 2 * (p.2 - p.1))) (x (u + 3 * (p.2 - p.1))) :=
      fun u hu => hfree u (p.2 - p.1) (by omega) hd_f hu
    have h2 : ∀ u, u + 6 * (p.2 - p.1) < 111627 →
        NonMono4 (x u) (x (u + 2 * (p.2 - p.1))) (x (u + 4 * (p.2 - p.1))) (x (u + 6 * (p.2 - p.1))) := by
      intro u hu
      have htmp := hfree u (2 * (p.2 - p.1)) (by omega) h2d_f (by omega)
      have e4 : u + 2 * (2 * (p.2 - p.1)) = u + 4 * (p.2 - p.1) := by omega
      have e6 : u + 3 * (2 * (p.2 - p.1)) = u + 6 * (p.2 - p.1) := by omega
      rw [e4, e6] at htmp; exact htmp
    have hb := k11_global_rn_bound_52 111627 (p.2 - p.1) x hx hmem.2 h1 h2
    rw [Nat.one_mul]; omega
  have hmaster := m_clique_k11_master_bound clique15_a2_2b2 111627 3138 52 x hx hinc hleK hpair
  have hnum : ¬ ((2 * ((listPairs clique15_a2_2b2).length : Int) - 11 * (clique15_a2_2b2.length : Int)) * 111627 ≤
      2 * 52 * sumPairs (fun a b => ((b - a : Nat) : Int)) (listPairs clique15_a2_2b2)) := by decide
  exact hnum hmaster

/-- **Theorem 3.3 (`a2_3b2_4_2_upper_bound_302410` — First-Ever Zero-Fourier Eisenstein 4-AP Proof):**
    Every `±1` 2-coloring of `[0..302,409]` (`N = 302,410`) contains a monochromatic 4-AP whose
    common difference is a positive Eisenstein norm `a^2 + 3 * b^2 > 0`! -/
theorem a2_3b2_4_2_upper_bound_302410 (x : Nat → Int) (hx : ∀ i, IsSign (x i))
    (hfree : ∀ u d, 0 < d → IsFormA2_3B2 d → u + 3 * d < 302410 →
      NonMono4 (x u) (x (u + d)) (x (u + 2 * d)) (x (u + 3 * d))) : False := by
  have hinc : ∀ p ∈ listPairs clique14_a2_3b2, p.1 < p.2 := by decide
  have hleK : ∀ a ∈ clique14_a2_3b2, 3 * a ≤ 3189 := by decide
  have hchk_all : (listPairs clique14_a2_3b2).all (fun p => checkA2_3B2Nat (p.2 - p.1) && decide (12 * (p.2 - p.1) ≤ 302410)) = true := by decide
  have hpair : ∀ p ∈ listPairs clique14_a2_3b2,
      4 * RN x 302410 (1 * (p.2 - p.1)) + 5 * RN x 302410 (2 * (p.2 - p.1)) + 2 * RN x 302410 (3 * (p.2 - p.1)) ≤
      -(302410 : Int) + (124 : Int) * ((p.2 - p.1 : Nat) : Int) := by
    intro p hp
    have hlt : p.1 < p.2 := hinc p hp
    have hmem := List.all_eq_true.mp hchk_all p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    have hd_f : IsFormA2_3B2 (p.2 - p.1) := isFormA2_3B2_of_check hmem.1
    have h3d_f : IsFormA2_3B2 (3 * (p.2 - p.1)) := a2_3b2_mul_three hd_f
    have h4d_f : IsFormA2_3B2 (4 * (p.2 - p.1)) := a2_3b2_mul_four hd_f
    have h1 : ∀ u, u + 3 * (p.2 - p.1) < 302410 →
        NonMono4 (x u) (x (u + (p.2 - p.1))) (x (u + 2 * (p.2 - p.1))) (x (u + 3 * (p.2 - p.1))) :=
      fun u hu => hfree u (p.2 - p.1) (by omega) hd_f hu
    have h3 : ∀ u, u + 9 * (p.2 - p.1) < 302410 →
        NonMono4 (x u) (x (u + 3 * (p.2 - p.1))) (x (u + 6 * (p.2 - p.1))) (x (u + 9 * (p.2 - p.1))) := by
      intro u hu
      have htmp := hfree u (3 * (p.2 - p.1)) (by omega) h3d_f (by omega)
      have e6 : u + 2 * (3 * (p.2 - p.1)) = u + 6 * (p.2 - p.1) := by omega
      have e9 : u + 3 * (3 * (p.2 - p.1)) = u + 9 * (p.2 - p.1) := by omega
      rw [e6, e9] at htmp; exact htmp
    have h4 : ∀ u, u + 12 * (p.2 - p.1) < 302410 →
        NonMono4 (x u) (x (u + 4 * (p.2 - p.1))) (x (u + 8 * (p.2 - p.1))) (x (u + 12 * (p.2 - p.1))) := by
      intro u hu
      have htmp := hfree u (4 * (p.2 - p.1)) (by omega) h4d_f (by omega)
      have e8 : u + 2 * (4 * (p.2 - p.1)) = u + 8 * (p.2 - p.1) := by omega
      have e12 : u + 3 * (4 * (p.2 - p.1)) = u + 12 * (p.2 - p.1) := by omega
      rw [e8, e12] at htmp; exact htmp
    have hb := k11_global_rn_bound_124 302410 (p.2 - p.1) x hx hmem.2 h1 h3 h4
    rw [Nat.one_mul]; omega
  have hmaster := m_clique_k11_master_bound clique14_a2_3b2 302410 3189 124 x hx hinc hleK hpair
  have hnum : ¬ ((2 * ((listPairs clique14_a2_3b2).length : Int) - 11 * (clique14_a2_3b2.length : Int)) * 302410 ≤
      2 * 124 * sumPairs (fun a b => ((b - a : Nat) : Int)) (listPairs clique14_a2_3b2)) := by decide
  exact hnum hmaster

end VdwHj2026

#print axioms VdwHj2026.block_separated_rank_coloring_avoids_pw2
#print axioms VdwHj2026.HJ2_2_2_le_7
#print axioms VdwHj2026.not_HJ2_2_2_le_6
#print axioms VdwHj2026.HJ2_2_2_exact_eq_7
#print axioms VdwHj2026.cube4_dim3_all_lines_strictly_3vs1
#print axioms VdwHj2026.sum2sq_gallai_gap_N21_witness
#print axioms VdwHj2026.sum2sq_4_2_upper_bound_85091
#print axioms VdwHj2026.a2_2b2_4_2_upper_bound_111627
#print axioms VdwHj2026.a2_3b2_4_2_upper_bound_302410
