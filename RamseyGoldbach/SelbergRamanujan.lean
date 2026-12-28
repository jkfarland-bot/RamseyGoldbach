/-
Ramanujan sums as exponential sums: `c_q(n) = ∑_{a < q, (a, q) = 1} e(an/q)`, and with it Green–Tao's form
(3.3) of the Fourier expansion, `β_R(n) = ∑_{q ≤ R²} w(q) ∑_{a ∈ (ℤ/q)^*} e(an/q)`.
-/
module

public import RamseyGoldbach.SelbergLarge
public import RamseyGoldbach.Ramanujan
public import RamseyGoldbach.SelbergFourier

@[expose] public section

namespace RamseyGoldbach

open Finset Real ArithmeticFunction

/-- `ramC` in the divisor form of `ft_unitInd`. -/
theorem ramC_eq_ft (q n : ℕ) [NeZero q] :
    ((ramC q n : ℝ) : ℂ) = Fourier.ft Fourier.unitInd (-(n : ZMod q)) := by
  rw [Fourier.ft_unitInd, ramC, ← Nat.sum_div_divisors q]
  push_cast
  rw [sum_filter]
  have hq0 : q ≠ 0 := NeZero.ne q
  refine sum_congr rfl fun d hd => ?_
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  obtain ⟨e, he⟩ := hdq
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at he; exact absurd he hq0
    · exact h
  have hqd : q / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
  have hqe : q / e = d := by rw [he, Nat.mul_div_cancel _ he0]
  rw [hqd, hqe]
  have hiff : ((e : ZMod q) * -(n : ZMod q) = 0) ↔ d ∣ n := by
    rw [mul_neg, neg_eq_zero, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, he, Nat.mul_comm e n]
    exact Nat.mul_dvd_mul_iff_right he0
  by_cases h : d ∣ n
  · rw [ite_cond_eq_true _ _ (eq_true h), ite_cond_eq_true _ _ (eq_true (hiff.mpr h))]
  · rw [ite_cond_eq_false _ _ (eq_false h), ite_cond_eq_false _ _ (eq_false fun h' => h (hiff.mp h')), mul_zero]

theorem ch_natCast_mul (q a n : ℕ) [NeZero q] :
    Fourier.ch (-((a : ZMod q) * -(n : ZMod q))) = eAdd ((a : ℝ) * n / q) := by
  rw [mul_neg, neg_neg, ← Nat.cast_mul, Fourier.ch, show ((a * n : ℕ) : ZMod q) = (((a * n : ℕ) : ℤ) : ZMod q) by
    push_cast; rfl, ZMod.stdAddChar_coe, eAdd]
  congr 1; push_cast; ring

/-- **Ramanujan sums as exponential sums**: `c_q(n) = ∑_{a < q, (a, q) = 1} e(an/q)`. -/
theorem ramC_eq_sum_eAdd {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ((ramC q n : ℝ) : ℂ) = ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), eAdd ((a : ℝ) * n / q) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [ramC_eq_ft, Fourier.ft, sum_filter]
  refine sum_nbij' (fun x => x.val) (fun a => (a : ZMod q)) (fun x _ => mem_range.mpr (ZMod.val_lt x))
    (fun _ _ => mem_univ _) (fun x _ => ZMod.natCast_zmod_val x)
    (fun a ha => ZMod.val_cast_of_lt (mem_range.mp ha)) fun x _ => ?_
  have hiff := Fourier.isUnit_iff_coprime_val x
  by_cases h : IsUnit x
  · rw [Fourier.unitInd, ite_cond_eq_true _ _ (eq_true h), ite_cond_eq_true _ _ (eq_true (hiff.mp h)), one_mul,
      ← ch_natCast_mul q x.val n, ZMod.natCast_zmod_val]
  · rw [Fourier.unitInd, ite_cond_eq_false _ _ (eq_false h),
      ite_cond_eq_false _ _ (eq_false fun h' => h (hiff.mpr h')), zero_mul]

/-- **Green–Tao (3.3)**: `β_R(n) = ∑_{q ≤ R²} w(q) ∑_{a < q, (a, q) = 1} e(an/q)` for `n ≥ 1`. -/
theorem selBeta_expand_exp (R : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ((selBeta R n : ℝ) : ℂ) = ∑ q ∈ Icc 1 (R ^ 2), (selW R q : ℂ) *
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), eAdd ((a : ℝ) * n / q) := by
  rw [selBeta_expand R hn]
  push_cast
  refine sum_congr rfl fun q hq => ?_
  rw [← ramC_eq_sum_eAdd (by have := (mem_Icc.mp hq).1; omega)]

end RamseyGoldbach
