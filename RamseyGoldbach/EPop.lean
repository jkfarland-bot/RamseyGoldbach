module

public import RamseyGoldbach.SparseF2

@[expose] public section

/-!
# Lemma E-pop: the popular sumset of a dense subweight is large

`NOTE_THETA3_v1_1` §3.2. For `0 ≤ d ≤ ν` with `m = 𝔼d` and `τ ≥ 0`, let
`C = C_τ = {z : d⋆d(z) ≥ τ}` and `μ = μ(C)`. Then
`m² ≤ mμ + τ + (2η)^{1/4}`, so `μ ≥ m - τ/m - (2η)^{1/4}/m`.

(The note states it for `d = 1_A ν`, `A ⊆ U`; the Lean statement allows any `0 ≤ d ≤ ν`, and its
error term is `((1+η)η)^{1/4}`, which is `≤ (2η)^{1/4}` when `η ≤ 1`.)
-/

namespace RamseyGoldbach.Sparse

open Finset

variable {N : ℕ} [NeZero N]

/-- `𝔼(f ⋆ g) = 𝔼f · 𝔼g`. -/
theorem mean_nconv (f g : ZMod N → ℝ) : mean (nconv f g) = mean f * mean g := by
  unfold mean nconv
  rw [← mul_sum, sum_comm]
  have : ∀ x : ZMod N, ∑ z, f x * g (z - x) = f x * ∑ z, g z := by
    intro x; rw [← mul_sum]; congr 1
    exact Equiv.sum_comp (Equiv.subRight x) g
  simp_rw [this, ← sum_mul]
  ring

/-- `N⁻¹ ∑_{z ∈ S} f z ≤ (𝔼 f²)^{1/2}` for any `S`. -/
theorem mean_restrict_le_sqrt (S : Finset (ZMod N)) (f : ZMod N → ℝ) :
    (N : ℝ)⁻¹ * ∑ z ∈ S, f z ≤ Real.sqrt (mean (fun z => f z ^ 2)) := by
  apply Real.le_sqrt_of_sq_le
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have hS : (S.card : ℝ) ≤ N := by
    have := card_le_univ S; rw [ZMod.card] at this; exact_mod_cast this
  have hsub : ∑ z ∈ S, f z ^ 2 ≤ ∑ z, f z ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)
  unfold mean
  rw [mul_pow]
  calc ((N : ℝ)⁻¹) ^ 2 * (∑ z ∈ S, f z) ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 * (N * ∑ z, f z ^ 2) := by
        refine mul_le_mul_of_nonneg_left (cs.trans ?_) (by positivity)
        exact mul_le_mul hS hsub (sum_nonneg fun _ _ => sq_nonneg _) hN.le
    _ = (N : ℝ)⁻¹ * ∑ z, f z ^ 2 := by field_simp

/-- **Lemma E-pop.** For `0 ≤ d ≤ ν`, `τ ≥ 0`, `C = {z : τ ≤ d⋆d(z)}`:
`(𝔼d)² ≤ 𝔼d · μ(C) + τ + ((1+η)η)^{1/4}`. -/
theorem epop {d : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ d x) (h1 : ∀ x, d x ≤ nu N x) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    mean d ^ 2 ≤ mean d * ((#{z : ZMod N | τ ≤ nconv d d z} : ℝ) / N) + τ +
      Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set C := ({z : ZMod N | τ ≤ nconv d d z} : Finset (ZMod N))
  set m := mean d
  -- `m² = 𝔼 d⋆d`, split over `C` and its complement
  have e1 : m ^ 2 = (N : ℝ)⁻¹ * ∑ z, nconv d d z := by
    rw [sq]; exact (mean_nconv d d).symm
  have split : ∑ z, nconv d d z ≤ ∑ z ∈ C, nconv d d z + τ * N := by
    rw [← sum_filter_add_sum_filter_not univ (fun z => τ ≤ nconv d d z)]
    refine add_le_add le_rfl ?_
    calc ∑ z ∈ univ.filter (fun z => ¬ τ ≤ nconv d d z), nconv d d z
        ≤ ∑ z ∈ univ.filter (fun z => ¬ τ ≤ nconv d d z), τ :=
          sum_le_sum fun z hz => (not_le.mp (mem_filter.mp hz).2).le
      _ ≤ τ * N := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ hτ
          have := card_le_univ (univ.filter (fun z => ¬ τ ≤ nconv d d z))
          rw [ZMod.card] at this; exact_mod_cast this
  -- `d⋆d ≤ d⋆ν` pointwise
  have dd_le : ∀ z, nconv d d z ≤ nconv d (nu N) z := by
    intro z; unfold nconv
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 _) (h0 _))
      (by positivity)
  -- `∑_C d⋆ν = ∑_C (d⋆ν - m) + m |C|`
  have e2 : ∑ z ∈ C, nconv d (nu N) z = ∑ z ∈ C, (nconv d (nu N) z - m) + m * C.card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have cs := mean_restrict_le_sqrt C (fun z => nconv d (nu N) z - m)
  have f2 := Real.sqrt_le_sqrt (mean_sq_nconv_sub_le h0 h1)
  have key : (N : ℝ)⁻¹ * ∑ z ∈ C, nconv d d z ≤
      (N : ℝ)⁻¹ * ∑ z ∈ C, (nconv d (nu N) z - m) + m * ((C.card : ℝ) / N) := by
    calc (N : ℝ)⁻¹ * ∑ z ∈ C, nconv d d z ≤ (N : ℝ)⁻¹ * ∑ z ∈ C, nconv d (nu N) z :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => dd_le z) (by positivity)
      _ = _ := by rw [e2]; field_simp
  have hτN : (N : ℝ)⁻¹ * (τ * N) = τ := by field_simp
  calc m ^ 2 = (N : ℝ)⁻¹ * ∑ z, nconv d d z := e1
    _ ≤ (N : ℝ)⁻¹ * (∑ z ∈ C, nconv d d z + τ * N) :=
        mul_le_mul_of_nonneg_left split (by positivity)
    _ = (N : ℝ)⁻¹ * ∑ z ∈ C, nconv d d z + τ := by rw [mul_add, hτN]
    _ ≤ _ := by linarith

/-- **Lemma E-pop, divided form.** If moreover `m = 𝔼d > 0`, then
`μ(C) ≥ m - τ/m - ((1+η)η)^{1/4}/m`. -/
theorem epop_div {d : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ d x) (h1 : ∀ x, d x ≤ nu N x) {τ : ℝ}
    (hτ : 0 ≤ τ) (hm : 0 < mean d) :
    mean d - τ / mean d - Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) / mean d ≤
      (#{z : ZMod N | τ ≤ nconv d d z} : ℝ) / N := by
  have h := epop h0 h1 hτ
  set μ := (#{z : ZMod N | τ ≤ nconv d d z} : ℝ) / N
  set e := Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1)))
  have : mean d - τ / mean d - e / mean d = (mean d ^ 2 - τ - e) / mean d := by
    field_simp
  rw [this, div_le_iff₀ hm]
  linarith

end RamseyGoldbach.Sparse
