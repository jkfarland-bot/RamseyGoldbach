module

public import RamseyGoldbach.TheoremW

@[expose] public section

/-!
# Fibre bounds for Proposition 3.6 / Theorem T

`NOTE_THETA3_v1_1` §3.4, Steps 1–4, on one sparse fibre `G = ZMod N`.

* `measure_nconv_lt_half_le`: `μ{ν⋆ν < 1/2} ≤ 4η` (Chebyshev, (F1)).
* `step4a`: if `0 ≤ a ≤ ν` and `𝔼a > 23/24` then `μ{a⋆a ≥ K₀} ≥ 1 - e₆`,
  `e₆ = 4η + 64 ((1+η)η)^{1/2}` (Step 4(a)).
* `mean_restrict_nconv_nu_le`: `𝔼 1_C ν⋆ν ≤ μ(C) + η^{1/2}` (Step 1).
-/

namespace RamseyGoldbach.Sparse

open Finset

variable {N : ℕ} [NeZero N]

theorem measure_nconv_lt_half_le :
    (#{z : ZMod N | nconv (nu N) (nu N) z < 1 / 2} : ℝ) / N ≤ 4 * (energyRatio N - 1) := by
  classical
  rw [← mean_sq_sub_one]
  unfold mean
  have h1 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [div_eq_inv_mul, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h1.le)
  rw [card_filter, mul_sum]
  push_cast
  apply sum_le_sum
  intro z _
  split_ifs with h
  · nlinarith
  · positivity

theorem nconv_comm (f g : ZMod N → ℝ) (z : ZMod N) : nconv f g z = nconv g f z := by
  unfold nconv
  congr 1
  exact Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun x => by simp [mul_comm])

theorem nconv_sub_sub (f d : ZMod N → ℝ) (z : ZMod N) :
    nconv (fun x => f x - d x) (fun x => f x - d x) z =
      nconv f f z - nconv f d z - nconv d f z + nconv d d z := by
  unfold nconv
  rw [← mul_sub, ← mul_sub, ← mul_add, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1; refine sum_congr rfl fun x _ => ?_; ring

theorem nconv_nonneg {f g : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (z : ZMod N) :
    0 ≤ nconv f g z := by
  unfold nconv
  have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  exact mul_nonneg this (sum_nonneg fun x _ => mul_nonneg (hf x) (hg _))

/-- **Step 4(a).** An almost full fibre has almost every sum popular. -/
theorem step4a {a : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x)
    (hm : 23 / 24 < mean a) :
    1 - (4 * (energyRatio N - 1) + 64 * Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤
      (#{z : ZMod N | cW ≤ nconv a a z} : ℝ) / N := by
  classical
  set d : ZMod N → ℝ := fun x => nu N x - a x with hd
  have d0 : ∀ x, 0 ≤ d x := fun x => by simp only [hd]; linarith [h1 x]
  have d1 : ∀ x, d x ≤ nu N x := fun x => by simp only [hd]; linarith [h0 x]
  have hmd : mean d = 1 - mean a := by
    have : mean d = mean (nu N) - mean a := by
      unfold mean; rw [← mul_sub, ← sum_sub_distrib]
    rw [this, mean_nu]
  have ha : a = fun x => nu N x - d x := by funext x; simp [hd]
  -- pointwise: a⋆a ≥ ν⋆ν - 2 d⋆ν
  have key : ∀ z, nconv (nu N) (nu N) z - 2 * nconv d (nu N) z ≤ nconv a a z := fun z => by
    rw [ha, nconv_sub_sub, nconv_comm (nu N) d]
    have := nconv_nonneg d0 d0 z
    linarith
  have hsub : univ.filter (fun z => ¬ cW ≤ nconv a a z) ⊆
      univ.filter (fun z => nconv (nu N) (nu N) z < 1 / 2) ∪
        univ.filter (fun z => mean d + 1 / 8 < nconv d (nu N) z) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_union, not_le] at hz ⊢
    by_contra hc
    push Not at hc
    have := key z
    have hcW : cW ≤ 1 / 6 := by unfold cW; norm_num
    linarith [hc.1, hc.2]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcount := (card_le_card hsub).trans (card_union_le _ _)
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (ZMod N)))
    (fun z => cW ≤ nconv a a z)
  rw [card_univ, ZMod.card] at hsplit
  have e1 := measure_nconv_lt_half_le (N := N)
  have e2 := measure_nconv_gt_le d0 d1 (s := 1 / 8) (by norm_num)
  have hcR : ((univ.filter (fun z => ¬ cW ≤ nconv a a z)).card : ℝ) ≤
      (univ.filter (fun z => nconv (nu N) (nu N) z < 1 / 2)).card +
        (univ.filter (fun z => mean d + 1 / 8 < nconv d (nu N) z)).card := by
    exact_mod_cast hcount
  have hsR : ((univ.filter (fun z => cW ≤ nconv a a z)).card : ℝ) +
      (univ.filter (fun z => ¬ cW ≤ nconv a a z)).card = N := by exact_mod_cast hsplit
  rw [show ((1 : ℝ) / 8) ^ 2 = 1 / 64 by norm_num, div_div_eq_mul_div, div_one] at e2
  rw [div_le_iff₀ hN] at e1 e2
  rw [le_div_iff₀ hN]
  nlinarith

/-- **Step 1, (F1).** `𝔼 1_C ν⋆ν ≤ μ(C) + η^{1/2}`. -/
theorem mean_restrict_nconv_nu_le (C : Finset (ZMod N)) :
    (N : ℝ)⁻¹ * ∑ z ∈ C, nconv (nu N) (nu N) z ≤
      (C.card : ℝ) / N + Real.sqrt (energyRatio N - 1) := by
  have h := mean_restrict_le_sqrt C (fun z => nconv (nu N) (nu N) z - 1)
  rw [mean_sq_sub_one] at h
  have e : ∑ z ∈ C, nconv (nu N) (nu N) z = ∑ z ∈ C, (nconv (nu N) (nu N) z - 1) + C.card := by
    rw [sum_sub_distrib, sum_const, nsmul_one]; ring
  rw [e, mul_add, div_eq_inv_mul]
  linarith

end RamseyGoldbach.Sparse
