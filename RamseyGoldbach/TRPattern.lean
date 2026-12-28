/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRBox

@[expose] public section

/-!
# Lemma TR, Step 6: the pattern sum

`pattern_sum`: if `G = s + e`, `b ≤ s ≤ 2ϖ` on two families of points `y t`, `y' t` (`t ∈ B`) and the
errors are small in mean square there (`∑ e² ≤ ε ϖ² |B|`), then
`∑_{t∈B} G(y t) G(y' t) ≥ |B| (b² - 4√ε ϖ² - ε ϖ²)`.
-/

namespace RamseyGoldbach.TR

open Finset Real

theorem abs_sum_mul_le_sqrt {ι : Type*} (B : Finset ι) (a c : ι → ℝ) :
    |∑ t ∈ B, a t * c t| ≤ √(∑ t ∈ B, a t ^ 2) * √(∑ t ∈ B, c t ^ 2) := by
  rw [← sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  refine abs_le_sqrt ?_
  exact sum_mul_sq_le_sq_mul_sq B a c

theorem pattern_sum {ι : Type*} (B : Finset ι) (s e s' e' : ι → ℝ) {b ϖ ε : ℝ}
    (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hs : ∀ t ∈ B, b ≤ s t) (hs' : ∀ t ∈ B, b ≤ s' t)
    (hs2 : ∀ t ∈ B, s t ≤ 2 * ϖ) (hs2' : ∀ t ∈ B, s' t ≤ 2 * ϖ)
    (he : ∑ t ∈ B, e t ^ 2 ≤ ε * ϖ ^ 2 * B.card) (he' : ∑ t ∈ B, e' t ^ 2 ≤ ε * ϖ ^ 2 * B.card) :
    B.card * (b ^ 2 - 4 * √ε * ϖ ^ 2 - ε * ϖ ^ 2) ≤ ∑ t ∈ B, (s t + e t) * (s' t + e' t) := by
  have hexp : ∑ t ∈ B, (s t + e t) * (s' t + e' t) =
      ∑ t ∈ B, s t * s' t + ∑ t ∈ B, s t * e' t + ∑ t ∈ B, e t * s' t + ∑ t ∈ B, e t * e' t := by
    simp only [← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring
  rw [hexp]
  have hn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have h1 : B.card * b ^ 2 ≤ ∑ t ∈ B, s t * s' t := by
    calc (B.card : ℝ) * b ^ 2 = ∑ t ∈ B, b * b := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun t ht => mul_le_mul (hs t ht) (hs' t ht) hb (hb.trans (hs t ht))
  have hS : ∑ t ∈ B, s t ^ 2 ≤ 4 * ϖ ^ 2 * B.card := by
    calc ∑ t ∈ B, s t ^ 2 ≤ ∑ t ∈ B, (2 * ϖ) ^ 2 :=
          sum_le_sum fun t ht => pow_le_pow_left₀ (hb.trans (hs t ht)) (hs2 t ht) 2
      _ = 4 * ϖ ^ 2 * B.card := by rw [sum_const, nsmul_eq_mul]; ring
  have hS' : ∑ t ∈ B, s' t ^ 2 ≤ 4 * ϖ ^ 2 * B.card := by
    calc ∑ t ∈ B, s' t ^ 2 ≤ ∑ t ∈ B, (2 * ϖ) ^ 2 :=
          sum_le_sum fun t ht => pow_le_pow_left₀ (hb.trans (hs' t ht)) (hs2' t ht) 2
      _ = 4 * ϖ ^ 2 * B.card := by rw [sum_const, nsmul_eq_mul]; ring
  have cs := fun (a c : ι → ℝ) => abs_sum_mul_le_sqrt B a c
  have hsq : √(4 * ϖ ^ 2 * B.card) * √(ε * ϖ ^ 2 * B.card) = 2 * √ε * ϖ ^ 2 * B.card := by
    rw [← sqrt_mul (by positivity), show 4 * ϖ ^ 2 * B.card * (ε * ϖ ^ 2 * B.card) =
      (2 * ϖ ^ 2 * B.card) ^ 2 * ε by ring, sqrt_mul (by positivity), sqrt_sq (by positivity)]; ring
  have hsq2 : √(ε * ϖ ^ 2 * B.card) * √(ε * ϖ ^ 2 * B.card) = ε * ϖ ^ 2 * B.card :=
    mul_self_sqrt (by positivity)
  have h2 : |∑ t ∈ B, s t * e' t| ≤ 2 * √ε * ϖ ^ 2 * B.card :=
    (cs s e').trans (hsq ▸ mul_le_mul (sqrt_le_sqrt hS) (sqrt_le_sqrt he') (sqrt_nonneg _) (sqrt_nonneg _))
  have h3 : |∑ t ∈ B, e t * s' t| ≤ 2 * √ε * ϖ ^ 2 * B.card := by
    have := (cs s' e).trans (hsq ▸ mul_le_mul (sqrt_le_sqrt hS') (sqrt_le_sqrt he) (sqrt_nonneg _) (sqrt_nonneg _))
    rwa [show ∑ t ∈ B, s' t * e t = ∑ t ∈ B, e t * s' t from sum_congr rfl fun _ _ => mul_comm _ _] at this
  have h4 : |∑ t ∈ B, e t * e' t| ≤ ε * ϖ ^ 2 * B.card :=
    (cs e e').trans (hsq2 ▸ mul_le_mul (sqrt_le_sqrt he) (sqrt_le_sqrt he') (sqrt_nonneg _) (sqrt_nonneg _))
  have := neg_abs_le (∑ t ∈ B, s t * e' t)
  have := neg_abs_le (∑ t ∈ B, e t * s' t)
  have := neg_abs_le (∑ t ∈ B, e t * e' t)
  nlinarith

end RamseyGoldbach.TR
