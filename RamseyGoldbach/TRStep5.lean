/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRStep6

@[expose] public section

/-!
# Lemma TR, Step 5: most base points have few bad units

`bad_sum_le`: `∑_{P₀ < R} #{u ∈ U : u not good at P₀} ≤ (3Q/(ε'ϖ²)) ∑_j ∑_x e_j(x)²` (if `R + Q ≤ Nn`).
`card_badP_le`: hence at most `3Q ∑ ‖e‖² / (ε' ϖ² ε₀ φ)` base points have more than `ε₀ φ` bad units.
-/

namespace RamseyGoldbach.TR

open Finset Real

variable {Q Nn : ℕ} [NeZero Q] [NeZero Nn]

theorem sum_shift_le (F : ZMod Nn → ℝ) (hF : ∀ x, 0 ≤ F x) {R : ℕ} (hR : R + Q ≤ Nn) (c : ℤ) :
    ∑ p ∈ range (R + Q), F (((p : ℤ) + c : ℤ) : ZMod Nn) ≤ ∑ x, F x := by
  have hinj : Set.InjOn (fun p : ℕ => ((((p : ℤ) + c : ℤ)) : ZMod Nn)) ↑(range (R + Q)) := by
    intro a ha b hb h
    have ha' := mem_range.mp ha; have hb' := mem_range.mp hb
    simp only at h
    have h2 : ((a : ℤ) : ZMod Nn) = ((b : ℤ) : ZMod Nn) := by
      have := congrArg (· - (c : ZMod Nn)) h; simpa using this
    push_cast at h2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    exact h2
  rw [← sum_image (f := F) hinj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hF x

/-- The nine pattern sums of `u` at `P₀`. -/
noncomputable def patTotal (Nn Q P₀ : ℕ) (e : Fin 3 → ZMod Nn → ℝ) (B : Finset ℤ) (u : ZMod Q) : ℝ :=
  ∑ j, (∑ t ∈ B, e j (ptG Nn Q P₀ u t) ^ 2 + ∑ t ∈ B, e j (ptG Nn Q P₀ u (-0 - t)) ^ 2 +
    ∑ t ∈ B, e j (ptG Nn Q P₀ u (-1 - t)) ^ 2)

theorem patTotal_nonneg (P₀ : ℕ) (e : Fin 3 → ZMod Nn → ℝ) (B : Finset ℤ) (u : ZMod Q) :
    0 ≤ patTotal Nn Q P₀ e B u := by
  unfold patTotal; positivity

theorem one_le_of_not_good {P₀ : ℕ} {e : Fin 3 → ZMod Nn → ℝ} {B : Finset ℤ} {ε' ϖ : ℝ}
    (hc : 0 < ε' * ϖ ^ 2 * B.card) {u : ZMod Q} (hu : ¬ GoodAt Nn Q P₀ e B ε' ϖ u) :
    1 ≤ patTotal Nn Q P₀ e B u / (ε' * ϖ ^ 2 * B.card) := by
  rw [le_div_iff₀ hc, one_mul]
  unfold GoodAt at hu
  push Not at hu
  obtain ⟨j, hj⟩ := hu
  have hle : ∀ j, ∑ t ∈ B, e j (ptG Nn Q P₀ u t) ^ 2 + ∑ t ∈ B, e j (ptG Nn Q P₀ u (-0 - t)) ^ 2 +
      ∑ t ∈ B, e j (ptG Nn Q P₀ u (-1 - t)) ^ 2 ≤ patTotal Nn Q P₀ e B u := fun j =>
    single_le_sum (f := fun j => ∑ t ∈ B, e j (ptG Nn Q P₀ u t) ^ 2 +
      ∑ t ∈ B, e j (ptG Nn Q P₀ u (-0 - t)) ^ 2 + ∑ t ∈ B, e j (ptG Nn Q P₀ u (-1 - t)) ^ 2)
      (fun j _ => by positivity) (mem_univ j)
  have h0 := hle j
  have p1 : 0 ≤ ∑ t ∈ B, e j (ptG Nn Q P₀ u t) ^ 2 := by positivity
  have p2 : 0 ≤ ∑ t ∈ B, e j (ptG Nn Q P₀ u (-0 - t)) ^ 2 := by positivity
  have p3 : 0 ≤ ∑ t ∈ B, e j (ptG Nn Q P₀ u (-1 - t)) ^ 2 := by positivity
  by_cases h1 : ∑ t ∈ B, e j (ptG Nn Q P₀ u t) ^ 2 ≤ ε' * ϖ ^ 2 * B.card
  · obtain ⟨k, hk, hk2⟩ := hj h1
    rcases hk with rfl | rfl
    · linarith
    · linarith
  · linarith

open Classical in
/-- **Step 5.** -/
theorem bad_sum_le (e : Fin 3 → ZMod Nn → ℝ) (B : Finset ℤ) {ε' ϖ : ℝ} (hε' : 0 < ε') (hϖ : 0 < ϖ)
    {R : ℕ} (hR : R + Q ≤ Nn) (U : Finset (ZMod Q)) :
    ∑ P₀ ∈ range R, (#(U.filter fun u => ¬ GoodAt Nn Q P₀ e B ε' ϖ u) : ℝ) ≤
      3 * Q / (ε' * ϖ ^ 2) * ∑ j, ∑ x, e j x ^ 2 := by
  classical
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · have : ∀ P₀ u, GoodAt Nn Q P₀ e B ε' ϖ u := by
      intro P₀ u j; subst hBe; simp
    have h0 : ∀ P₀, U.filter (fun u => ¬ GoodAt Nn Q P₀ e B ε' ϖ u) = ∅ := fun P₀ =>
      filter_eq_empty_iff.mpr (fun u _ h => h (this P₀ u))
    simp only [h0, card_empty, Nat.cast_zero, sum_const_zero]
    positivity
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  have hc : 0 < ε' * ϖ ^ 2 * B.card := by positivity
  have h1 : ∀ P₀, (#(U.filter fun u => ¬ GoodAt Nn Q P₀ e B ε' ϖ u) : ℝ) ≤
      ∑ u : ZMod Q, patTotal Nn Q P₀ e B u / (ε' * ϖ ^ 2 * B.card) := by
    intro P₀
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine le_trans (sum_le_sum fun u hu => one_le_of_not_good hc (mem_filter.mp hu).2) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ =>
      div_nonneg (patTotal_nonneg _ _ _ _) hc.le
  refine (sum_le_sum fun P₀ _ => h1 P₀).trans ?_
  simp_rw [← sum_div]
  rw [div_le_iff₀ hc]
  -- each of the `3 |B|` shifted sums is at most `Q ‖e_j‖²`
  have hshift : ∀ j (c : ℤ), ∑ P₀ ∈ range R, ∑ u : ZMod Q, e j (ptG Nn Q P₀ u c) ^ 2 ≤
      Q * ∑ x, e j x ^ 2 := by
    intro j c
    have := sum_pu_le (Q := Q) (fun p => e j (((p : ℤ) + Q * c : ℤ) : ZMod Nn) ^ 2)
      (fun p => sq_nonneg _) R
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact sum_shift_le (fun x => e j x ^ 2) (fun x => sq_nonneg _) hR _
  have swapJ : ∀ X : ℕ → ZMod Q → Fin 3 → ℝ,
      ∑ P₀ ∈ range R, ∑ u, ∑ j, X P₀ u j = ∑ j, ∑ P₀ ∈ range R, ∑ u, X P₀ u j := by
    intro X
    conv_lhs => arg 2; ext P₀; rw [Finset.sum_comm]
    exact Finset.sum_comm
  have swapT : ∀ Y : ℕ → ZMod Q → ℤ → ℝ,
      ∑ P₀ ∈ range R, ∑ u, ∑ t ∈ B, Y P₀ u t = ∑ t ∈ B, ∑ P₀ ∈ range R, ∑ u, Y P₀ u t := by
    intro Y
    conv_lhs => arg 2; ext P₀; rw [Finset.sum_comm]
    exact Finset.sum_comm
  have hA : ∀ j (c : ℤ → ℤ), ∑ P₀ ∈ range R, ∑ u, ∑ t ∈ B, e j (ptG Nn Q P₀ u (c t)) ^ 2 ≤
      B.card * (Q * ∑ x, e j x ^ 2) := by
    intro j c
    rw [swapT (fun P₀ u t => e j (ptG Nn Q P₀ u (c t)) ^ 2)]
    calc ∑ t ∈ B, ∑ P₀ ∈ range R, ∑ u, e j (ptG Nn Q P₀ u (c t)) ^ 2
        ≤ ∑ t ∈ B, (Q * ∑ x, e j x ^ 2) := sum_le_sum fun t _ => hshift j (c t)
      _ = B.card * (Q * ∑ x, e j x ^ 2) := by rw [sum_const, nsmul_eq_mul]
  unfold patTotal
  rw [swapJ (fun P₀ u j => ∑ t ∈ B, e j (ptG Nn Q P₀ u t) ^ 2 +
    ∑ t ∈ B, e j (ptG Nn Q P₀ u (-0 - t)) ^ 2 + ∑ t ∈ B, e j (ptG Nn Q P₀ u (-1 - t)) ^ 2)]
  calc ∑ j : Fin 3, ∑ P₀ ∈ range R, ∑ u, (∑ t ∈ B, e j (ptG Nn Q P₀ u t) ^ 2 +
        ∑ t ∈ B, e j (ptG Nn Q P₀ u (-0 - t)) ^ 2 + ∑ t ∈ B, e j (ptG Nn Q P₀ u (-1 - t)) ^ 2)
      ≤ ∑ j : Fin 3, 3 * (B.card * (Q * ∑ x, e j x ^ 2)) := sum_le_sum fun j _ => by
        have h1 := hA j (fun t => t); have h2 := hA j (fun t => -0 - t)
        have h3 := hA j (fun t => -1 - t)
        simp only [sum_add_distrib]
        linarith
    _ = 3 * Q / (ε' * ϖ ^ 2) * (∑ j, ∑ x, e j x ^ 2) * (ε' * ϖ ^ 2 * B.card) := by
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        field_simp

open Classical in
/-- **Step 5, conclusion**: few base points with many bad units. -/
theorem card_badP_le (e : Fin 3 → ZMod Nn → ℝ) (B : Finset ℤ) {ε' ϖ ε₀ φ : ℝ} (hε' : 0 < ε')
    (hϖ : 0 < ϖ) (hε₀ : 0 < ε₀) (hφ : 0 < φ) {R : ℕ} (hR : R + Q ≤ Nn) (U : Finset (ZMod Q)) :
    (#((range R).filter fun P₀ => ε₀ * φ < #(U.filter fun u => ¬ GoodAt Nn Q P₀ e B ε' ϖ u)) : ℝ) ≤
      3 * Q / (ε' * ϖ ^ 2 * ε₀ * φ) * ∑ j, ∑ x, e j x ^ 2 := by
  classical
  have h := bad_sum_le e B hε' hϖ hR U
  have hpos : 0 < ε₀ * φ := mul_pos hε₀ hφ
  have h2 : (#((range R).filter fun P₀ => ε₀ * φ < #(U.filter fun u => ¬ GoodAt Nn Q P₀ e B ε' ϖ u)) : ℝ) *
      (ε₀ * φ) ≤ ∑ P₀ ∈ range R, (#(U.filter fun u => ¬ GoodAt Nn Q P₀ e B ε' ϖ u) : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
      (fun P₀ => ε₀ * φ < (#(U.filter fun u => ¬ GoodAt Nn Q P₀ e B ε' ϖ u) : ℝ)) (range R))
      fun _ _ _ => Nat.cast_nonneg _)
    exact sum_le_sum fun P₀ hP => by rw [Nat.cast_one, one_mul]; exact (mem_filter.mp hP).2.le
  have h3 := h2.trans h
  rw [← le_div_iff₀ hpos] at h3
  refine h3.trans (le_of_eq ?_)
  field_simp

end RamseyGoldbach.TR
