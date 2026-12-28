module

public import Mathlib

@[expose] public section

/-!
# Lemma R-pop: the reflection inequality

`NOTE_THETA3_v1_1` §3.2, Lemma R-pop, in unnormalised form on any finite additive commutative group `G`.
For `0 ≤ a ≤ ν` and weights `c, d` with values in `[0, 1]` (in the note `c = 1_C`, `d = 1_D`, `D = G \ C`):

`Q ≤ (∑ν)² B + (∑a)(∑ν) B + (∑a)² B + (∑a)² T`,

where `Q = ∑_{x,y₁,y₂,y₃} a(x)ν(y₁)ν(y₂)ν(y₃) c(x+y₁) c(y₁+y₂) c(y₂+y₃) d(x+y₃)`,
`B = ∑_{x,y} a(x)(ν - a)(y) c(x+y)` and `T = ∑_{x,y} a(x)a(y) d(x+y)`.

Dividing by `|G|⁴` (with `∑ν = |G|`, `∑a = m|G|`) gives the note's
`Q ≤ (1 + m + m²) β_C + m² 𝔼(1_D · a⋆a) ≤ (1 + m + m²) β_C + m² τ`.
The proof is the note's: split `ν ν ν` telescopically and keep one indicator in each piece.
-/

namespace RamseyGoldbach

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem trip_le_one {u v w : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1) (hv0 : 0 ≤ v) (hv : v ≤ 1) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : u * (v * w) ≤ 1 := by
  have h1 : v * w ≤ 1 := by nlinarith
  have h2 : 0 ≤ v * w := mul_nonneg hv0 hw0
  nlinarith

theorem reflection_ineq (a ν c d : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hav : ∀ x, a x ≤ ν x)
    (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1) :
    ∑ x, ∑ y₁, ∑ y₂, ∑ y₃,
        a x * ν y₁ * ν y₂ * ν y₃ * c (x + y₁) * c (y₁ + y₂) * c (y₂ + y₃) * d (x + y₃) ≤
      (∑ y, ν y) ^ 2 * (∑ x, ∑ y, a x * (ν y - a y) * c (x + y)) +
      (∑ x, a x) * (∑ y, ν y) * (∑ x, ∑ y, a x * (ν y - a y) * c (x + y)) +
      (∑ x, a x) ^ 2 * (∑ x, ∑ y, a x * (ν y - a y) * c (x + y)) +
      (∑ x, a x) ^ 2 * (∑ x, ∑ y, a x * a y * d (x + y)) := by
  have hν : ∀ x, 0 ≤ ν x := fun x => (ha x).trans (hav x)
  have hb : ∀ x, 0 ≤ ν x - a x := fun x => sub_nonneg.mpr (hav x)
  -- pointwise bound
  have point : ∀ x y₁ y₂ y₃,
      a x * ν y₁ * ν y₂ * ν y₃ * c (x + y₁) * c (y₁ + y₂) * c (y₂ + y₃) * d (x + y₃) ≤
        (a x * (ν y₁ - a y₁) * c (x + y₁)) * ν y₂ * ν y₃ +
        a x * ((a y₁ * (ν y₂ - a y₂) * c (y₁ + y₂)) * ν y₃) +
        a x * (a y₁ * (a y₂ * (ν y₃ - a y₃) * c (y₂ + y₃))) +
        a y₁ * a y₂ * (a x * a y₃ * d (x + y₃)) := by
    intro x y₁ y₂ y₃
    have e : ν y₁ * ν y₂ * ν y₃ = (ν y₁ - a y₁) * ν y₂ * ν y₃ + a y₁ * (ν y₂ - a y₂) * ν y₃ +
        a y₁ * a y₂ * (ν y₃ - a y₃) + a y₁ * a y₂ * a y₃ := by ring
    set P := c (x + y₁) * c (y₁ + y₂) * c (y₂ + y₃) * d (x + y₃)
    have hL : a x * ν y₁ * ν y₂ * ν y₃ * c (x + y₁) * c (y₁ + y₂) * c (y₂ + y₃) * d (x + y₃) =
        a x * (ν y₁ * ν y₂ * ν y₃) * P := by simp only [P]; ring
    rw [hL, e]
    have h1 : P ≤ c (x + y₁) := by
      simp only [P]
      have := trip_le_one (hc0 (y₁ + y₂)) (hc1 _) (hc0 (y₂ + y₃)) (hc1 _) (hd0 (x + y₃)) (hd1 _)
      calc _ = c (x + y₁) * (c (y₁ + y₂) * (c (y₂ + y₃) * d (x + y₃))) := by ring
        _ ≤ c (x + y₁) * 1 := mul_le_mul_of_nonneg_left this (hc0 _)
        _ = _ := mul_one _
    have h2 : P ≤ c (y₁ + y₂) := by
      simp only [P]
      have := trip_le_one (hc0 (x + y₁)) (hc1 _) (hc0 (y₂ + y₃)) (hc1 _) (hd0 (x + y₃)) (hd1 _)
      calc _ = c (y₁ + y₂) * (c (x + y₁) * (c (y₂ + y₃) * d (x + y₃))) := by ring
        _ ≤ c (y₁ + y₂) * 1 := mul_le_mul_of_nonneg_left this (hc0 _)
        _ = _ := mul_one _
    have h3 : P ≤ c (y₂ + y₃) := by
      simp only [P]
      have := trip_le_one (hc0 (x + y₁)) (hc1 _) (hc0 (y₁ + y₂)) (hc1 _) (hd0 (x + y₃)) (hd1 _)
      calc _ = c (y₂ + y₃) * (c (x + y₁) * (c (y₁ + y₂) * d (x + y₃))) := by ring
        _ ≤ c (y₂ + y₃) * 1 := mul_le_mul_of_nonneg_left this (hc0 _)
        _ = _ := mul_one _
    have h4 : P ≤ d (x + y₃) := by
      simp only [P]
      have := trip_le_one (hc0 (x + y₁)) (hc1 _) (hc0 (y₁ + y₂)) (hc1 _) (hc0 (y₂ + y₃)) (hc1 _)
      calc _ = d (x + y₃) * (c (x + y₁) * (c (y₁ + y₂) * c (y₂ + y₃))) := by ring
        _ ≤ d (x + y₃) * 1 := mul_le_mul_of_nonneg_left this (hd0 _)
        _ = _ := mul_one _
    have k1 : 0 ≤ a x * ((ν y₁ - a y₁) * ν y₂ * ν y₃) := by
      have := hb y₁; have := hν y₂; have := hν y₃; have := ha x; positivity
    have k2 : 0 ≤ a x * (a y₁ * (ν y₂ - a y₂) * ν y₃) := by
      have := hb y₂; have := ha y₁; have := hν y₃; have := ha x; positivity
    have k3 : 0 ≤ a x * (a y₁ * a y₂ * (ν y₃ - a y₃)) := by
      have := hb y₃; have := ha y₁; have := ha y₂; have := ha x; positivity
    have k4 : 0 ≤ a x * (a y₁ * a y₂ * a y₃) := by
      have := ha y₃; have := ha y₁; have := ha y₂; have := ha x; positivity
    have := mul_le_mul_of_nonneg_left h1 k1
    have := mul_le_mul_of_nonneg_left h2 k2
    have := mul_le_mul_of_nonneg_left h3 k3
    have := mul_le_mul_of_nonneg_left h4 k4
    nlinarith
  refine (sum_le_sum fun x _ => sum_le_sum fun y₁ _ => sum_le_sum fun y₂ _ =>
    sum_le_sum fun y₃ _ => point x y₁ y₂ y₃).trans (le_of_eq ?_)
  simp only [sum_add_distrib]
  simp only [← mul_sum, ← sum_mul]
  ring

end RamseyGoldbach
