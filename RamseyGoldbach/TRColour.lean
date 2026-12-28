/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRCore

@[expose] public section

/-!
# Lemma TR: the colour parts of a colouring of the primes

For `col : PrimeColouring 3`, `fcol j = lamG · 1[col = j]` on `ZMod (W M')`. We check the hypotheses
of `tr_fixed` that concern `f` alone, and bound `∑_j f_j ⋆ f_j (N) ≤ log² N · r_mono(N)`.
-/

namespace RamseyGoldbach.TR

open Finset Real RamseyGoldbach.Fourier

variable {W M' : ℕ} [NeZero W] [NeZero M']

/-- The colour parts. -/
noncomputable def fcol (L X : ℕ) (col : PrimeColouring 3) (j : Fin 3) (x : ZMod (W * M')) : ℝ :=
  if col x.val = j then lamG (W := W) (M' := M') L X x else 0

/-- The colour parts as lifts of functions on `ℕ`. -/
noncomputable def Fcol (L X : ℕ) (col : PrimeColouring 3) (j : Fin 3) (n : ℕ) : ℝ :=
  if n ≤ X ∧ col n = j then LambdaL L n else 0

theorem fcol_eq_liftG (L X : ℕ) (col : PrimeColouring 3) (j : Fin 3) :
    fcol (W := W) (M' := M') L X col j = liftG (Fcol L X col j) := by
  funext x
  unfold fcol liftG Fcol lamG
  by_cases h1 : col x.val = j <;> by_cases h2 : x.val ≤ X <;> simp [h1, h2]

theorem LambdaL_le_log (L n : ℕ) : LambdaL L n ≤ Real.log n := by
  unfold LambdaL; split_ifs
  · exact le_rfl
  · exact Real.log_natCast_nonneg n

theorem LambdaL_ne_zero {L n : ℕ} (h : LambdaL L n ≠ 0) : n.Prime := by
  unfold LambdaL at h; split_ifs at h with h'
  · exact h'.1
  · exact absurd rfl h

theorem Fcol_supp (L X : ℕ) (col : PrimeColouring 3) (j : Fin 3) (n : ℕ) (h : Fcol L X col j n ≠ 0) :
    n.Prime ∧ n ≤ X := by
  unfold Fcol at h; split_ifs at h with h'
  · exact ⟨LambdaL_ne_zero h, h'.1⟩
  · exact absurd rfl h

theorem Fcol_abs_le (L X : ℕ) (col : PrimeColouring 3) (j : Fin 3) (n : ℕ) :
    |Fcol L X col j n| ≤ Real.log n := by
  unfold Fcol; split_ifs
  · rw [abs_of_nonneg (LambdaL_nonneg L n)]; exact LambdaL_le_log L n
  · simp [Real.log_natCast_nonneg]

theorem colourParts_fcol (L X : ℕ) (col : PrimeColouring 3) :
    ColourParts W M' L X (fcol (W := W) (M' := M') L X col) where
  nonneg j x := by unfold fcol; split_ifs; exacts [lamG_nonneg L X x, le_rfl]
  le j x := by unfold fcol; split_ifs; exacts [le_rfl, lamG_nonneg L X x]
  sum x := by unfold fcol; rw [Fintype.sum_ite_eq]

theorem fcol_supp (L X : ℕ) (col : PrimeColouring 3) (j : Fin 3) (x : ZMod (W * M'))
    (h : fcol (W := W) (M' := M') L X col j x ≠ 0) : x.val ≤ X := by
  unfold fcol lamG at h; split_ifs at h with h1 h2
  · exact h2
  · exact absurd rfl h
  · exact absurd rfl h

/-- Sums over `ZMod N` of functions of `x.val` supported on `[0, X]`, `X < N`. -/
theorem sum_val_eq {N X : ℕ} [NeZero N] (hXN : X < N) (F : ℕ → ℝ) (hF : ∀ n, F n ≠ 0 → n ≤ X) :
    ∑ x : ZMod N, F x.val = ∑ n ∈ range (X + 1), F n := by
  have h1 : ∑ x : ZMod N, F x.val = ∑ n ∈ range N, F n := by
    refine sum_nbij' (fun x => x.val) (fun n => (n : ZMod N)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_range.mpr (ZMod.val_lt x)
    · intro n _; exact mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro n hn; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]
    · intro x _; rfl
  rw [h1]
  symm
  refine sum_subset (fun n hn => mem_range.mpr (by have := mem_range.mp hn; omega)) ?_
  intro n _ hn
  by_contra h
  have := hF n h
  exact hn (mem_range.mpr (by omega))

theorem sum_lamG_le {L X : ℕ} (hXN : X < W * M') :
    ∑ x, lamG (W := W) (M' := M') L X x ≤ 2 * X := by
  have e : ∀ x : ZMod (W * M'), lamG (W := W) (M' := M') L X x =
      (fun n => if n ≤ X then LambdaL L n else 0) x.val := fun x => rfl
  rw [sum_congr rfl fun x _ => e x]
  rw [sum_val_eq hXN (fun n => if n ≤ X then LambdaL L n else 0)
    (fun n h => by by_contra h'; simp [h'] at h)]
  have := sum_norm_le_of_restr (X := X) (f := fun n => ((if n ≤ X then LambdaL L n else 0 : ℝ) : ℂ))
    (fun n h => by
      by_cases h' : n ≤ X
      · simp only [h', ite_true, ne_eq, Complex.ofReal_eq_zero] at h
        exact ⟨LambdaL_ne_zero h, h'⟩
      · simp [h'] at h)
    (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg (LambdaL_nonneg L n)]; exact LambdaL_le_log L n
      · simp [Real.log_natCast_nonneg])
  refine le_trans (sum_le_sum fun n _ => ?_) this
  rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _

theorem sum_abs_fcol_le {L X : ℕ} (hXN : X < W * M') (col : PrimeColouring 3) (j : Fin 3) :
    ∑ x, |fcol (W := W) (M' := M') L X col j x| ≤ 2 * X := by
  refine le_trans (sum_le_sum fun x _ => ?_) (sum_lamG_le (L := L) hXN)
  rw [abs_of_nonneg ((colourParts_fcol L X col).nonneg j x)]
  exact (colourParts_fcol L X col).le j x

theorem fcol_ne_zero {L X : ℕ} {col : PrimeColouring 3} {j : Fin 3} {x : ZMod (W * M')}
    (h : fcol (W := W) (M' := M') L X col j x ≠ 0) : col x.val = j ∧ x.val ≤ X ∧ x.val.Prime := by
  unfold fcol lamG at h; split_ifs at h with h1 h2
  · exact ⟨h1, h2, LambdaL_ne_zero h⟩
  · exact absurd rfl h
  · exact absurd rfl h

theorem lamG_le_log (L X : ℕ) (y : ZMod (W * M')) : lamG (W := W) (M' := M') L X y ≤ Real.log y.val := by
  unfold lamG; split_ifs
  · exact LambdaL_le_log L _
  · exact Real.log_natCast_nonneg _

open Classical in
/-- `∑_j f_j ⋆ f_j(N) ≤ log² N · r_mono(N)` when nothing wraps around. -/
theorem sum_rconv_fcol_le {L X N : ℕ} (h2X : 2 * X < W * M') (hN : N < W * M') (col : PrimeColouring 3) :
    ∑ j, rconv (fcol (W := W) (M' := M') L X col j) (N : ZMod (W * M')) ≤
      Real.log N ^ 2 * rMono col N := by
  set z : ZMod (W * M') := (N : ZMod (W * M'))
  set S := (range (N + 1)).filter fun p => p.Prime ∧ (N - p).Prime ∧ col p = col (N - p)
  have hf := colourParts_fcol (W := W) (M' := M') L X col
  have hz : z.val = N := ZMod.val_natCast_of_lt hN
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hx : ∀ x : ZMod (W * M'), ∑ j, fcol L X col j x * fcol L X col j (z - x) ≤
      Real.log N ^ 2 * (if x.val ∈ S then 1 else 0) := by
    intro x
    -- the sum of the two values
    have hab : ∀ j, fcol (W := W) (M' := M') L X col j x ≠ 0 →
        fcol (W := W) (M' := M') L X col j (z - x) ≠ 0 → x.val ≤ N ∧ (z - x).val = N - x.val ∧
          x.val ∈ S := by
      intro j h1 h2
      obtain ⟨c1, a1, p1⟩ := fcol_ne_zero h1
      obtain ⟨c2, a2, p2⟩ := fcol_ne_zero h2
      have hsum : (z - x).val + x.val = N := by
        have := ZMod.val_add (z - x) x
        rw [sub_add_cancel, hz, Nat.mod_eq_of_lt (by omega)] at this
        omega
      refine ⟨by omega, by omega, mem_filter.mpr ⟨mem_range.mpr (by omega), p1, ?_, ?_⟩⟩
      · rw [show N - x.val = (z - x).val by omega]; exact p2
      · rw [show N - x.val = (z - x).val by omega, c1, c2]
    by_cases hS : x.val ∈ S
    · rw [ite_eq_left hS, mul_one]
      have hxN : x.val ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hS).1)
      calc ∑ j, fcol L X col j x * fcol L X col j (z - x)
          ≤ ∑ j, fcol L X col j x * lamG (W := W) (M' := M') L X (z - x) :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf.le j _) (hf.nonneg j x)
        _ = lamG (W := W) (M' := M') L X x * lamG (W := W) (M' := M') L X (z - x) := by
            rw [← sum_mul, hf.sum]
        _ ≤ Real.log N * Real.log N := by
            obtain ⟨hp1, hp2, _⟩ := (mem_filter.mp hS).2
            have hzx : (z - x).val = N - x.val := by
              have e : z - x = ((N - x.val : ℕ) : ZMod (W * M')) := by
                rw [Nat.cast_sub hxN, ZMod.natCast_zmod_val]
              rw [e, ZMod.val_natCast_of_lt (by omega)]
            apply mul_le_mul
            · refine (lamG_le_log L X x).trans (Real.log_le_log (by exact_mod_cast hp1.pos) ?_)
              exact_mod_cast hxN
            · refine (lamG_le_log L X (z - x)).trans ?_
              rw [hzx]
              exact Real.log_le_log (by exact_mod_cast hp2.pos) (by exact_mod_cast Nat.sub_le N x.val)
            · exact lamG_nonneg L X _
            · exact hlogN
        _ = Real.log N ^ 2 := by ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hS), mul_zero]
      refine le_of_eq (sum_eq_zero fun j _ => ?_)
      by_contra hne
      have h1 : fcol (W := W) (M' := M') L X col j x ≠ 0 := left_ne_zero_of_mul hne
      have h2 : fcol (W := W) (M' := M') L X col j (z - x) ≠ 0 := right_ne_zero_of_mul hne
      exact hS (hab j h1 h2).2.2
  unfold rconv
  rw [sum_comm]
  calc ∑ x, ∑ j, fcol L X col j x * fcol L X col j (z - x)
      ≤ ∑ x : ZMod (W * M'), Real.log N ^ 2 * (if x.val ∈ S then 1 else 0) := sum_le_sum fun x _ => hx x
    _ = Real.log N ^ 2 * #(univ.filter fun x : ZMod (W * M') => x.val ∈ S) := by
        rw [← mul_sum, sum_boole]
    _ ≤ Real.log N ^ 2 * rMono col N := by
        gcongr
        unfold rMono
        exact card_le_card_of_injOn (fun x => x.val) (fun x hx => (mem_filter.mp hx).2)
          (fun x _ y _ h => ZMod.val_injective _ h)

end RamseyGoldbach.TR
