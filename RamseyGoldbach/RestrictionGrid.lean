/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.Statements

@[expose] public section

/-!
# (R) on a grid

The restriction hypothesis `RestrictionR` bounds the integral `∫₀¹ |f̂|³`. The transfer runs on
`ZMod N'`, where it needs the grid sum `∑_{k < N'} |f̂(k/N')|³`. Since `f̂` is `4πX²`-Lipschitz
(Chebyshev: `∑_{p ≤ X} log p ≤ 2X`), the grid sum is at most `4N' ∫₀¹ |f̂|³ + 4(4πX²)³/N'²`, which is
`O(N' X²)` once `N' ≥ X²`.
-/

namespace RamseyGoldbach

open Finset Real MeasureTheory

/-- `f̂(α) = ∑_{n ≤ X} f(n) e(nα)`. -/
noncomputable def expSum (X : ℕ) (f : ℕ → ℂ) (α : ℝ) : ℂ := ∑ n ∈ range (X + 1), f n * eAdd (n * α)

theorem eAdd_add (a b : ℝ) : eAdd (a + b) = eAdd a * eAdd b := by
  unfold eAdd; rw [← Complex.exp_add]; push_cast; ring_nf

theorem norm_eAdd (a : ℝ) : ‖eAdd a‖ = 1 := by
  unfold eAdd
  rw [show 2 * (π : ℂ) * Complex.I * (a : ℂ) = ((2 * π * a : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_eAdd_sub_le (a b : ℝ) : ‖eAdd a - eAdd b‖ ≤ 2 * π * |a - b| := by
  have h : eAdd a - eAdd b = eAdd b * (eAdd (a - b) - 1) := by
    rw [mul_sub, ← eAdd_add, mul_one]; ring_nf
  rw [h, norm_mul, norm_eAdd, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * (a - b))
  unfold eAdd
  rw [show 2 * (π : ℂ) * Complex.I * ((a - b : ℝ) : ℂ) = Complex.I * ((2 * π * (a - b) : ℝ) : ℂ) by
    push_cast; ring]
  refine this.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

theorem continuous_eAdd : Continuous eAdd := by
  unfold eAdd; fun_prop

theorem continuous_expSum (X : ℕ) (f : ℕ → ℂ) : Continuous (expSum X f) := by
  unfold expSum eAdd; fun_prop

/-- Chebyshev: `∑_{p ≤ X} log p ≤ 2X`. -/
theorem sum_log_primes_le (X : ℕ) :
    ∑ n ∈ range (X + 1) with n.Prime, Real.log n ≤ 2 * X := by
  have h1 : ∑ n ∈ range (X + 1) with n.Prime, Real.log n = Real.log (primorial X) := by
    unfold primorial
    push_cast
    rw [Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [h1]
  have h2 : (primorial X : ℝ) ≤ 4 ^ X := by exact_mod_cast primorial_le_four_pow X
  have h3 : Real.log (primorial X) ≤ X * Real.log 4 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast primorial_pos X) h2
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  nlinarith

theorem sum_norm_le_of_restr {X : ℕ} {f : ℕ → ℂ} (hsupp : ∀ n, f n ≠ 0 → n.Prime ∧ n ≤ X)
    (hlog : ∀ n, ‖f n‖ ≤ Real.log n) : ∑ n ∈ range (X + 1), ‖f n‖ ≤ 2 * X := by
  refine le_trans ?_ (sum_log_primes_le X)
  rw [sum_filter]
  refine sum_le_sum fun n _ => ?_
  by_cases h : f n = 0
  · rw [h, norm_zero]; split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · rfl
  · rw [ite_eq_left (hsupp n h).1]; exact hlog n

theorem expSum_lipschitz {X : ℕ} {f : ℕ → ℂ} (hsupp : ∀ n, f n ≠ 0 → n.Prime ∧ n ≤ X)
    (hlog : ∀ n, ‖f n‖ ≤ Real.log n) (a b : ℝ) :
    ‖expSum X f a - expSum X f b‖ ≤ 4 * π * X ^ 2 * |a - b| := by
  unfold expSum
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ n ∈ range (X + 1), ‖f n * eAdd (n * a) - f n * eAdd (n * b)‖ ≤
      ‖f n‖ * (2 * π * X * |a - b|) := by
    intro n hn
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_eAdd_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have : (n : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hn)
    have h1 := mul_le_mul_of_nonneg_right this (abs_nonneg (a - b))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  refine (sum_le_sum h).trans ?_
  rw [← sum_mul]
  have := sum_norm_le_of_restr hsupp hlog
  have : 0 ≤ 2 * π * X * |a - b| := by have := pi_pos; positivity
  nlinarith

theorem cube_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * a ^ 3 + 4 * b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

/-- Grid sum against the integral, for a Lipschitz function. -/
theorem grid_sum_le {g : ℝ → ℂ} (hg : Continuous g) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ a b, ‖g a - g b‖ ≤ Λ * |a - b|) (N' : ℕ) (hN : 0 < N') :
    ∑ k ∈ range N', ‖g (k / N')‖ ^ 3 ≤
      4 * N' * (∫ α in (0 : ℝ)..1, ‖g α‖ ^ 3) + 4 * Λ ^ 3 / (N' : ℝ) ^ 2 := by
  have hN' : (0 : ℝ) < N' := by exact_mod_cast hN
  have hcont : Continuous fun α => ‖g α‖ ^ 3 := (continuous_norm.comp hg).pow 3
  set a : ℕ → ℝ := fun k => (k : ℝ) / N' with ha
  set c : ℝ := 4 * (Λ / N') ^ 3 / N' with hc
  have hcell : ∀ k : ℕ, ‖g (a k)‖ ^ 3 / N' ≤ 4 * (∫ α in a k..a (k + 1), ‖g α‖ ^ 3) + c := by
    intro k
    have hak : a (k + 1) = a k + 1 / N' := by simp only [ha]; push_cast; field_simp
    set lo := a k
    set hi := a (k + 1)
    have hle : lo ≤ hi := by rw [hak]; have : 0 < 1 / (N' : ℝ) := by positivity
                             linarith
    have hlen : hi - lo = 1 / N' := by rw [hak]; ring
    have h1 : ∫ α in lo..hi, ‖g lo‖ ^ 3 = ‖g lo‖ ^ 3 / N' := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]; ring
    have hi1 : IntervalIntegrable (fun α => 4 * ‖g α‖ ^ 3) volume lo hi :=
      (continuous_const.mul hcont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun _ : ℝ => 4 * (Λ / N') ^ 3) volume lo hi :=
      continuous_const.intervalIntegrable _ _
    have h2 : ∫ α in lo..hi, (4 * ‖g α‖ ^ 3 + 4 * (Λ / N') ^ 3) =
        4 * (∫ α in lo..hi, ‖g α‖ ^ 3) + c := by
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, hlen, smul_eq_mul, hc]; ring
    rw [← h1, ← h2]
    refine intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _)
      (hi1.add hi2) ?_
    intro y hy
    have hd : |lo - y| ≤ 1 / N' := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
    have h3 : ‖g lo‖ ≤ ‖g y‖ + Λ / N' := by
      have h5 := hlip lo y
      have h4 : Λ * |lo - y| ≤ Λ / N' := by
        calc Λ * |lo - y| ≤ Λ * (1 / N') := mul_le_mul_of_nonneg_left hd hΛ
          _ = Λ / N' := by ring
      have := norm_sub_norm_le (g lo) (g y)
      linarith
    calc ‖g lo‖ ^ 3 ≤ (‖g y‖ + Λ / N') ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h3 3
      _ ≤ 4 * ‖g y‖ ^ 3 + 4 * (Λ / N') ^ 3 := cube_add_le (norm_nonneg _) (by positivity)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun α => ‖g α‖ ^ 3) (a := a) (n := N') (fun k _ => hcont.intervalIntegrable _ _)
  have ha0 : a 0 = 0 := by simp [ha]
  have haN : a N' = 1 := by simp only [ha]; exact div_self hN'.ne'
  rw [ha0, haN] at hadj
  have hsum : ∑ k ∈ range N', ‖g (a k)‖ ^ 3 / N' ≤ ∑ k ∈ range N', (4 * (∫ α in a k..a (k + 1), ‖g α‖ ^ 3) + c) :=
    sum_le_sum fun k _ => hcell k
  have hrhs : ∑ k ∈ range N', (4 * (∫ α in a k..a (k + 1), ‖g α‖ ^ 3) + c) =
      4 * (∫ α in (0 : ℝ)..1, ‖g α‖ ^ 3) + N' * c := by
    rw [sum_add_distrib, ← mul_sum, hadj, sum_const, card_range, nsmul_eq_mul]
  rw [hrhs, ← sum_div, div_le_iff₀ hN'] at hsum
  calc ∑ k ∈ range N', ‖g (k / N')‖ ^ 3 = ∑ k ∈ range N', ‖g (a k)‖ ^ 3 := rfl
    _ ≤ (4 * (∫ α in (0 : ℝ)..1, ‖g α‖ ^ 3) + N' * c) * N' := hsum
    _ = 4 * N' * (∫ α in (0 : ℝ)..1, ‖g α‖ ^ 3) + 4 * Λ ^ 3 / (N' : ℝ) ^ 2 := by
        have hN0 : (N' : ℝ) ≠ 0 := hN'.ne'
        rw [hc]; field_simp

/-- **(R) on a grid**: `∑_{k < N'} |f̂(k/N')|³ ≤ C N' X²` for `N' ≥ X²`. -/
theorem restriction_grid (hR : RestrictionR) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X N' : ℕ, 0 < N' → X ^ 2 ≤ N' → ∀ f : ℕ → ℂ,
      (∀ n, f n ≠ 0 → n.Prime ∧ n ≤ X) → (∀ n, ‖f n‖ ≤ Real.log n) →
      ∑ k ∈ range N', ‖expSum X f (k / N')‖ ^ 3 ≤ C * N' * X ^ 2 := by
  obtain ⟨C₃, hC₃⟩ := hR
  refine ⟨4 * max C₃ 0 + 16384, by positivity, fun X N' hN hXN f hsupp hlog => ?_⟩
  have hN' : (0 : ℝ) < N' := by exact_mod_cast hN
  have hXN' : (X : ℝ) ^ 2 ≤ N' := by exact_mod_cast hXN
  have hg := grid_sum_le (continuous_expSum X f) (by positivity : (0 : ℝ) ≤ 4 * π * X ^ 2)
    (expSum_lipschitz hsupp hlog) N' hN
  have hint := hC₃ X f hsupp hlog
  have hint' : ∫ α in (0 : ℝ)..1, ‖expSum X f α‖ ^ 3 ≤ max C₃ 0 * X ^ 2 := by
    refine (le_trans (le_of_eq ?_) hint).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rfl
  have hpi : π ≤ 4 := by linarith [pi_lt_d2]
  have h1 : 4 * (4 * π * (X : ℝ) ^ 2) ^ 3 / (N' : ℝ) ^ 2 ≤ 16384 * N' * X ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : (4 * π * (X : ℝ) ^ 2) ^ 3 ≤ 4096 * (X : ℝ) ^ 6 := by
      have : 4 * π * (X : ℝ) ^ 2 ≤ 16 * X ^ 2 := by nlinarith [sq_nonneg (X : ℝ)]
      calc (4 * π * (X : ℝ) ^ 2) ^ 3 ≤ (16 * (X : ℝ) ^ 2) ^ 3 :=
            pow_le_pow_left₀ (by positivity) this 3
        _ = 4096 * (X : ℝ) ^ 6 := by ring
    have h3 : (X : ℝ) ^ 6 ≤ (N' : ℝ) ^ 3 * X ^ 2 := by
      have hN1 : (1 : ℝ) ≤ N' := by exact_mod_cast hN
      have : (X : ℝ) ^ 4 ≤ (N' : ℝ) ^ 3 := by
        calc (X : ℝ) ^ 4 = ((X : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ (N' : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hXN' 2
          _ ≤ (N' : ℝ) ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
      nlinarith [sq_nonneg (X : ℝ)]
    nlinarith
  calc _ ≤ 4 * (N' : ℝ) * (∫ α in (0 : ℝ)..1, ‖expSum X f α‖ ^ 3) +
        4 * (4 * π * (X : ℝ) ^ 2) ^ 3 / (N' : ℝ) ^ 2 := hg
    _ ≤ 4 * (N' : ℝ) * (max C₃ 0 * X ^ 2) + 16384 * N' * X ^ 2 := by
        have := mul_le_mul_of_nonneg_left hint' (by positivity : (0 : ℝ) ≤ 4 * N')
        linarith
    _ = (4 * max C₃ 0 + 16384) * N' * X ^ 2 := by ring

end RamseyGoldbach
