module

public import RamseyGoldbach.Statements
public import Mathlib.NumberTheory.Primorial

@[expose] public section

/-!
# A lower bound for `Π(L₁)`

`Π(L) = ∏_{3 ≤ l ≤ L prime} (1 − 2/l)`. We prove `Π(L₁) ≥ 5·10⁻⁹` by Chebyshev's elementary
argument: the primes in `(n, 2n]` divide `C(2n, n) ≤ 4ⁿ`, so for `n = 2^k` there are at most
`2^{k+1}/k` of them. With `1 − 2/l ≥ exp(−2/(l−2))` this gives
`Π(L₁) ≥ exp(−(2 + 8/3 + (32/7)∑_{k=3}^{53} 1/k)) ≥ exp(−19)` for `L₁ = 10¹⁶ < 2⁵⁴`.
(The true value is about `6.1·10⁻⁴`.)
-/

namespace RamseyGoldbach

open Finset

/-- The primes in `(n, 2n]`. -/
def blk (n : ℕ) : Finset ℕ := (Ioc n (2 * n)).filter Nat.Prime

theorem prod_blk_dvd (n : ℕ) : ∏ p ∈ blk n, p ∣ Nat.centralBinom n := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  refine prod_primes_dvd _ (fun _ hk => (mem_filter.1 hk).2.prime) fun p hp => ?_
  rw [blk, mem_filter, mem_Ioc] at hp
  exact hp.2.dvd_choose_add hp.1.1 hp.1.1 (by omega)

/-- **Chebyshev's block bound.** `k · #(primes in (2^k, 2^{k+1}]) ≤ 2^{k+1}`. -/
theorem card_blk_le (k : ℕ) : k * (blk (2 ^ k)).card ≤ 2 ^ (k + 1) := by
  have h1 : (2 ^ k) ^ (blk (2 ^ k)).card ≤ ∏ p ∈ blk (2 ^ k), p := by
    rw [← prod_const]
    exact prod_le_prod fun p hp => by
      rw [blk, mem_filter, mem_Ioc] at hp; omega
  have h2 := Nat.le_of_dvd (Nat.centralBinom_pos _) (prod_blk_dvd (2 ^ k))
  have h3 := Nat.centralBinom_le_four_pow (2 ^ k)
  have h4 : 2 ^ (k * (blk (2 ^ k)).card) ≤ 2 ^ (2 ^ (k + 1)) := by
    calc 2 ^ (k * (blk (2 ^ k)).card) = (2 ^ k) ^ (blk (2 ^ k)).card := by rw [pow_mul]
      _ ≤ 4 ^ 2 ^ k := h1.trans (h2.trans h3)
      _ = 2 ^ (2 ^ (k + 1)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ, mul_comm]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4

theorem one_sub_ge_exp {l : ℝ} (hl : 3 ≤ l) : Real.exp (-(2 / (l - 2))) ≤ 1 - 2 / l := by
  have h := Real.add_one_le_exp (2 / (l - 2))
  have hpos : 0 < l - 2 := by linarith
  have e : 1 - 2 / l = ((2 / (l - 2)) + 1)⁻¹ := by field_simp; ring
  rw [e, Real.exp_neg]
  exact inv_anti₀ (by positivity) h

/-- The sum over one block. -/
theorem sum_blk_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ blk (2 ^ k), 2 / ((p : ℝ) - 2) ≤ (blk (2 ^ k)).card * (2 / (2 ^ k - 1)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  rw [blk, mem_filter, mem_Ioc] at hp
  have h2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have : (2 : ℝ) ^ k + 1 ≤ p := by exact_mod_cast hp.1.1
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem blk_one : blk (2 ^ 1) = {3} := by decide

theorem block_bound (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ blk (2 ^ k), 2 / ((p : ℝ) - 2) ≤
      if k = 1 then 2 else if k = 2 then 8 / 3 else 32 / 7 * (1 / (k : ℝ)) := by
  have hs := sum_blk_le k hk
  have hc := card_blk_le k
  have hc' : (k : ℝ) * (blk (2 ^ k)).card ≤ 2 ^ (k + 1) := by exact_mod_cast hc
  split_ifs with h1 h2
  · subst h1; rw [blk_one] at hs ⊢; norm_num
  · subst h2
    have hc4 : (blk 4).card ≤ 4 := by norm_num at hc; omega
    have : ((blk (2 ^ 2)).card : ℝ) ≤ 4 := by exact_mod_cast hc4
    calc _ ≤ _ := hs
      _ ≤ 4 * (2 / (2 ^ 2 - 1)) := mul_le_mul_of_nonneg_right this (by norm_num)
      _ = 8 / 3 := by norm_num
  · have hk3 : 3 ≤ k := by omega
    have h8 : (8 : ℝ) ≤ 2 ^ k := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk3
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hcard : ((blk (2 ^ k)).card : ℝ) ≤ 2 * 2 ^ k / k := by
      rw [le_div_iff₀ hkpos, mul_comm]; rw [pow_succ] at hc'; linarith
    have hne : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
    calc _ ≤ _ := hs
      _ ≤ (2 * 2 ^ k / k) * (2 / (2 ^ k - 1)) :=
          mul_le_mul_of_nonneg_right hcard (div_nonneg (by norm_num) (by linarith))
      _ = (4 * 2 ^ k / (2 ^ k - 1)) * (1 / (k : ℝ)) := by field_simp; ring
      _ ≤ 32 / 7 * (1 / (k : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ (by linarith)]; linarith

theorem harmonic_tail : ∑ k ∈ Icc (3 : ℕ) 53, (1 : ℝ) / (k : ℝ) ≤ 31 / 10 := by
  have e : Icc (3 : ℕ) 53 = Ico 3 54 := by ext; simp; omega
  rw [e, sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]

theorem log_mem {L p : ℕ} (hL : L < 2 ^ 54) (hp3 : 3 ≤ p) (hpL : p ≤ L) :
    Nat.log 2 (p - 1) ∈ (Icc 1 53 : Finset ℕ) := by
  rw [mem_Icc]
  constructor
  · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  · have h1 : p - 1 < 2 ^ 54 := lt_of_le_of_lt (by omega) hL
    have := Nat.log_lt_of_lt_pow (by omega) h1
    omega

theorem mem_blk_log {p : ℕ} (hp3 : 3 ≤ p) (hpr : p.Prime) : p ∈ blk (2 ^ Nat.log 2 (p - 1)) := by
  rw [blk, mem_filter, mem_Ioc]
  have a := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega)
  have b := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
  refine ⟨⟨by omega, ?_⟩, hpr⟩
  rw [pow_succ] at b; omega

theorem block_total :
    ∑ k ∈ (Icc 1 53 : Finset ℕ),
      (if k = 1 then (2 : ℝ) else if k = 2 then 8 / 3 else 32 / 7 * (1 / (k : ℝ))) ≤ 19 := by
  have e : (Icc 1 53 : Finset ℕ) = {1, 2} ∪ Icc 3 53 := by ext; simp; omega
  rw [e, sum_union (by rw [disjoint_left]; intro a ha hb; simp at ha hb; omega)]
  have h3 : ∑ k ∈ (Icc 3 53 : Finset ℕ),
      (if k = 1 then (2 : ℝ) else if k = 2 then 8 / 3 else 32 / 7 * (1 / (k : ℝ))) =
      32 / 7 * ∑ k ∈ (Icc 3 53 : Finset ℕ), (1 : ℝ) / (k : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h3]
  have := harmonic_tail
  norm_num at this ⊢
  linarith

theorem sum_primes_le_of {L : ℕ} (hL : L < 2 ^ 54) :
    ∑ l ∈ (Icc 3 L).filter Nat.Prime, 2 / ((l : ℝ) - 2) ≤ 19 := by
  set S := (Icc 3 L).filter Nat.Prime
  have hmaps : ∀ p ∈ S, Nat.log 2 (p - 1) ∈ (Icc 1 53 : Finset ℕ) := fun p hp => by
    rw [mem_filter, mem_Icc] at hp
    exact log_mem hL hp.1.1 hp.1.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ k ∈ (Icc 1 53 : Finset ℕ), ∑ p ∈ blk (2 ^ k), 2 / ((p : ℝ) - 2) := by
        refine sum_le_sum fun k hk => sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          rw [mem_filter] at hp
          obtain ⟨hpS, rfl⟩ := hp
          rw [mem_filter, mem_Icc] at hpS
          exact mem_blk_log hpS.1.1 hpS.2
        · intro p hp _
          rw [blk, mem_filter, mem_Ioc] at hp
          rw [mem_Icc] at hk
          have : (2 : ℕ) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1
          have : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
          exact div_nonneg (by norm_num) (by linarith)
    _ ≤ ∑ k ∈ (Icc 1 53 : Finset ℕ),
          (if k = 1 then 2 else if k = 2 then 8 / 3 else 32 / 7 * (1 / (k : ℝ))) :=
        sum_le_sum fun k hk => block_bound k (mem_Icc.mp hk).1
    _ ≤ 19 := block_total

theorem sum_primes_le : ∑ l ∈ (Icc 3 L1).filter Nat.Prime, 2 / ((l : ℝ) - 2) ≤ 19 :=
  sum_primes_le_of (by norm_num [L1])

/-- **`Π(L₁) ≥ 5 · 10⁻⁹`** (`L₁ = 10¹⁶`). -/
theorem PiL_L1_ge : 1 / (2 * 10 ^ 8) ≤ PiL L1 := by
  have hprod : Real.exp (-(∑ l ∈ (Icc 3 L1).filter Nat.Prime, 2 / ((l : ℝ) - 2))) ≤ PiL L1 := by
    unfold PiL
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) fun l hl => ?_
    rw [mem_filter, mem_Icc] at hl
    exact one_sub_ge_exp (by exact_mod_cast hl.1.1)
  have hs := sum_primes_le
  have he : Real.exp (-19) ≤ Real.exp (-(∑ l ∈ (Icc 3 L1).filter Nat.Prime, 2 / ((l : ℝ) - 2))) :=
    Real.exp_le_exp.mpr (by linarith)
  have h21 : 1 / (2 * 10 ^ 8) ≤ Real.exp (-19) := by
    rw [Real.exp_neg, show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    rw [one_div]
    apply inv_anti₀ (by positivity)
    calc Real.exp 1 ^ 19 ≤ 2.7182818286 ^ 19 := pow_le_pow_left₀ h0.le h1.le 19
      _ ≤ 2 * 10 ^ 8 := by norm_num
  linarith

end RamseyGoldbach
