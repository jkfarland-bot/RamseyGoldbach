/-
The divisor bound `τ(n) ≪_δ n^δ`, by multiplicativity: prime powers `p^k` with `p^δ ≥ 2` contribute at most
`(p^k)^δ`, and each of the finitely many smaller primes at most a constant factor.
-/
module

public import Mathlib

@[expose] public section

namespace RamseyGoldbach

open Finset Real

/-- `k + 1 ≤ M · 2^{kδ}` with `M = 1 + 1/(δ log 2)`. -/
theorem succ_le_M_two_rpow {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ((k : ℝ) + 1) ≤ (1 + 1 / (δ * Real.log 2)) * (2 : ℝ) ^ ((k : ℝ) * δ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdl : 0 < δ * Real.log 2 := mul_pos hδ hl
  have h1 : 1 + (k : ℝ) * δ * Real.log 2 ≤ (2 : ℝ) ^ ((k : ℝ) * δ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp ((k : ℝ) * δ * Real.log 2)
    rw [show Real.log 2 * ((k : ℝ) * δ) = (k : ℝ) * δ * Real.log 2 by ring]
    linarith
  have hM : 0 ≤ 1 + 1 / (δ * Real.log 2) := by positivity
  calc ((k : ℝ) + 1) ≤ (1 + 1 / (δ * Real.log 2)) * (1 + (k : ℝ) * δ * Real.log 2) := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have e : (1 + 1 / (δ * Real.log 2)) * (1 + (k : ℝ) * δ * Real.log 2) =
            1 + k * (δ * Real.log 2) + 1 / (δ * Real.log 2) + k := by
          field_simp; ring
        rw [e]
        have : 0 ≤ (k : ℝ) * (δ * Real.log 2) := by positivity
        have : 0 ≤ 1 / (δ * Real.log 2) := by positivity
        linarith
    _ ≤ (1 + 1 / (δ * Real.log 2)) * (2 : ℝ) ^ ((k : ℝ) * δ) := mul_le_mul_of_nonneg_left h1 hM

/-- **Divisor bound**: for every `δ > 0` there is `C` with `τ(n) ≤ C n^δ` for all `n`. -/
theorem card_divisors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  set M := 1 + 1 / (δ * Real.log 2) with hMdef
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 1 / (δ * Real.log 2) := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    linarith
  set P₀ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ with hP₀
  set S : ℕ → Finset ℕ := fun n => (range P₀).filter (fun p => p.Prime ∧ p ∣ n) with hS
  have claim : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ M ^ (S n).card * (n : ℝ) ^ δ := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      rw [Nat.divisors_prime_pow hp, card_map, card_range]
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hp0 : (0 : ℝ) ≤ p := by positivity
      have hpow : ((p ^ k : ℕ) : ℝ) ^ δ = ((p : ℝ) ^ δ) ^ (k : ℝ) := by
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, ← Real.rpow_mul hp0, mul_comm]
      by_cases hsmall : p < P₀
      · have hmem : p ∈ S (p ^ k) := by
          simp only [hS, mem_filter, mem_range]
          exact ⟨hsmall, hp, dvd_pow_self p hk.ne'⟩
        have hc : 1 ≤ (S (p ^ k)).card := card_pos.mpr ⟨p, hmem⟩
        have hMc : M ≤ M ^ (S (p ^ k)).card := by
          calc M = M ^ 1 := (pow_one M).symm
            _ ≤ M ^ (S (p ^ k)).card := pow_le_pow_right₀ hM1 hc
        have h2 : (2 : ℝ) ^ ((k : ℝ) * δ) ≤ ((p ^ k : ℕ) : ℝ) ^ δ := by
          rw [hpow, ← Real.rpow_mul hp0, mul_comm δ, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
            Real.rpow_mul hp0]
          apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          apply Real.rpow_le_rpow (by norm_num) _ (by positivity)
          exact_mod_cast hp.two_le
        push_cast
        calc ((k : ℝ) + 1) ≤ M * (2 : ℝ) ^ ((k : ℝ) * δ) := succ_le_M_two_rpow hδ k
          _ ≤ M ^ (S (p ^ k)).card * ((p ^ k : ℕ) : ℝ) ^ δ :=
              mul_le_mul hMc h2 (by positivity) (by positivity)
          _ = M ^ (S (p ^ k)).card * ((p : ℝ) ^ k) ^ δ := by push_cast; rfl
      · push Not at hsmall
        have hpδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
          have h1 : (2 : ℝ) ^ (1 / δ) ≤ p := by
            calc (2 : ℝ) ^ (1 / δ) ≤ P₀ := Nat.le_ceil _
              _ ≤ p := by exact_mod_cast hsmall
          calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
                rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
            _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ.le
        have hk2 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
          have := Nat.lt_two_pow_self (n := k)
          have : k + 1 ≤ 2 ^ k := this
          exact_mod_cast this
        have h3 : (2 : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ) ^ δ := by
          rw [hpow, Real.rpow_natCast]
          exact pow_le_pow_left₀ (by norm_num) hpδ k
        have hMc : 1 ≤ M ^ (S (p ^ k)).card := one_le_pow₀ hM1
        push_cast
        calc ((k : ℝ) + 1) ≤ 1 * ((p ^ k : ℕ) : ℝ) ^ δ := by rw [one_mul]; exact hk2.trans h3
          _ ≤ M ^ (S (p ^ k)).card * ((p ^ k : ℕ) : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_right hMc (by positivity)
          _ = M ^ (S (p ^ k)).card * ((p : ℝ) ^ k) ^ δ := by push_cast; rfl
    | zero => simp; positivity
    | one => simp; exact one_le_pow₀ hM1
    | coprime a b ha hb hab iha ihb =>
      have hunion : S (a * b) = S a ∪ S b := by
        ext p
        simp only [hS, mem_filter, mem_range, mem_union]
        constructor
        · rintro ⟨h1, h2, h3⟩
          rcases (Nat.Prime.dvd_mul h2).mp h3 with h | h
          · exact Or.inl ⟨h1, h2, h⟩
          · exact Or.inr ⟨h1, h2, h⟩
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨h1, h2, dvd_mul_of_dvd_left h3 b⟩
          · exact ⟨h1, h2, dvd_mul_of_dvd_right h3 a⟩
      have hdisj : Disjoint (S a) (S b) := by
        rw [disjoint_left]
        intro p hpa hpb
        simp only [hS, mem_filter] at hpa hpb
        have := Nat.eq_one_of_dvd_coprimes hab hpa.2.2 hpb.2.2
        exact hpa.2.1.one_lt.ne' this
      rw [Nat.Coprime.card_divisors_mul hab, hunion, card_union_of_disjoint hdisj, pow_add]
      push_cast
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      calc (a.divisors.card : ℝ) * b.divisors.card
          ≤ (M ^ (S a).card * (a : ℝ) ^ δ) * (M ^ (S b).card * (b : ℝ) ^ δ) :=
            mul_le_mul iha ihb (Nat.cast_nonneg _) (by positivity)
        _ = M ^ (S a).card * M ^ (S b).card * ((a : ℝ) ^ δ * (b : ℝ) ^ δ) := by ring
  refine ⟨M ^ P₀, by positivity, fun n => (claim n).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_right₀ hM1
  calc (S n).card ≤ (range P₀).card := card_le_card (filter_subset _ _)
    _ = P₀ := card_range _

/-- **Totient lower bound**: for every `δ > 0` there is `c > 0` with `φ(n) ≥ c n^{1−δ}` for all `n ≥ 1`. -/
theorem totient_ge_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (1 - δ) ≤ (Nat.totient n : ℝ) := by
  set P₀ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ with hP₀
  set S : ℕ → Finset ℕ := fun n => (range P₀).filter (fun p => p.Prime ∧ p ∣ n) with hS
  have claim : ∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) ^ (S n).card * (n : ℝ) ^ (1 - δ) ≤ (Nat.totient n : ℝ) := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      intro _
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hp0 : (0 : ℝ) < p := by linarith
      rw [Nat.totient_prime_pow hp hk]
      push_cast
      have hpk : ((p : ℝ) ^ k) ^ (1 - δ) = (p : ℝ) ^ k * ((p : ℝ) ^ (-δ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast ((p : ℝ) ^ (-δ)),
          ← Real.rpow_mul hp0.le]
        rw [← Real.rpow_add hp0]
        congr 1; ring
      have hφ : (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) = (p : ℝ) ^ k * (1 - 1 / p) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ]; field_simp
      rw [Nat.cast_sub hp.one_le, Nat.cast_one, hpk, hφ]
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / p := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        rw [le_sub_comm, one_div_le (by linarith) (by norm_num)]; linarith
      have hpδ1 : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)
      have hpδ0 : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg hp0.le _
      by_cases hsmall : p < P₀
      · -- factor `(1/2)^{|S|} ≤ 1/2`
        have hmem : p ∈ S (p ^ k) := by
          simp only [hS, mem_filter, mem_range]
          exact ⟨hsmall, hp, dvd_pow_self p hk.ne'⟩
        have hc : 1 ≤ (S (p ^ k)).card := card_pos.mpr ⟨p, hmem⟩
        have h2 : (1 / 2 : ℝ) ^ (S (p ^ k)).card ≤ 1 / 2 := by
          calc (1 / 2 : ℝ) ^ (S (p ^ k)).card ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
            _ = 1 / 2 := pow_one _
        have h3 : ((p : ℝ) ^ (-δ)) ^ k ≤ 1 := pow_le_one₀ hpδ0 hpδ1
        calc (1 / 2 : ℝ) ^ (S (p ^ k)).card * ((p : ℝ) ^ k * ((p : ℝ) ^ (-δ)) ^ k)
            ≤ (1 / 2) * ((p : ℝ) ^ k * 1) := by gcongr
          _ ≤ (p : ℝ) ^ k * (1 - 1 / p) := by nlinarith [pow_pos hp0 k]
      · push Not at hsmall
        have hpδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
          have h1 : (2 : ℝ) ^ (1 / δ) ≤ p := by
            calc (2 : ℝ) ^ (1 / δ) ≤ P₀ := Nat.le_ceil _
              _ ≤ p := by exact_mod_cast hsmall
          calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
                rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
            _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ.le
        have hneg : (p : ℝ) ^ (-δ) ≤ 1 / 2 := by
          rw [Real.rpow_neg hp0.le, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) hpδ
        have h3 : ((p : ℝ) ^ (-δ)) ^ k ≤ 1 / 2 := by
          calc ((p : ℝ) ^ (-δ)) ^ k ≤ (p : ℝ) ^ (-δ) := pow_le_of_le_one hpδ0 hpδ1 hk.ne'
            _ ≤ 1 / 2 := hneg
        have h2 : (1 / 2 : ℝ) ^ (S (p ^ k)).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc (1 / 2 : ℝ) ^ (S (p ^ k)).card * ((p : ℝ) ^ k * ((p : ℝ) ^ (-δ)) ^ k)
            ≤ 1 * ((p : ℝ) ^ k * (1 / 2)) := by gcongr
          _ ≤ (p : ℝ) ^ k * (1 - 1 / p) := by nlinarith [pow_pos hp0 k]
    | zero => intro h; omega
    | one => intro _; simp; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    | coprime a b ha hb hab iha ihb =>
      intro _
      have hunion : S (a * b) = S a ∪ S b := by
        ext p
        simp only [hS, mem_filter, mem_range, mem_union]
        constructor
        · rintro ⟨h1, h2, h3⟩
          rcases (Nat.Prime.dvd_mul h2).mp h3 with h | h
          · exact Or.inl ⟨h1, h2, h⟩
          · exact Or.inr ⟨h1, h2, h⟩
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨h1, h2, dvd_mul_of_dvd_left h3 b⟩
          · exact ⟨h1, h2, dvd_mul_of_dvd_right h3 a⟩
      have hdisj : Disjoint (S a) (S b) := by
        rw [disjoint_left]
        intro p hpa hpb
        simp only [hS, mem_filter] at hpa hpb
        have := Nat.eq_one_of_dvd_coprimes hab hpa.2.2 hpb.2.2
        exact hpa.2.1.one_lt.ne' this
      rw [Nat.totient_mul hab, hunion, card_union_of_disjoint hdisj, pow_add]
      push_cast
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have ia := iha (by omega)
      have ib := ihb (by omega)
      calc (1 / 2 : ℝ) ^ (S a).card * (1 / 2) ^ (S b).card * ((a : ℝ) ^ (1 - δ) * (b : ℝ) ^ (1 - δ))
          = ((1 / 2 : ℝ) ^ (S a).card * (a : ℝ) ^ (1 - δ)) * ((1 / 2) ^ (S b).card * (b : ℝ) ^ (1 - δ)) := by ring
        _ ≤ (Nat.totient a : ℝ) * Nat.totient b := mul_le_mul ia ib (by positivity) (Nat.cast_nonneg _)
  refine ⟨(1 / 2 : ℝ) ^ P₀, by positivity, fun n hn => le_trans ?_ (claim n hn)⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  calc (S n).card ≤ (range P₀).card := card_le_card (filter_subset _ _)
    _ = P₀ := card_range _

end RamseyGoldbach
