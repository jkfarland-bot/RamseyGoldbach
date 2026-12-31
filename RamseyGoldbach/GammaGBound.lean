module

public import RamseyGoldbach.GammaSBound
public import RamseyGoldbach.GammaGLocal

@[expose] public section

/-!
# A certified numerical lower bound for `gammaG`

`gammaG = (49/50) min (Π(L₂)/32) (σ(L₂) cG) − 6·10⁻⁶` with `L₂ = 2²³`, `cG = 1/360`.
Primes up to `2¹⁷`: the exact sieved products of `GammaSBound.lean` (`PP_one_ge`, `PP_two_ge`).
Primes in `(2¹⁷, 2²³]`: Chebyshev's dyadic blocks `k = 17, …, 22` (`block_one`, `block_two`),
`∑_{k=17}^{22} 1/k ≤ 0.310086`. Result: `σ(L₂) ≥ 0.025616`, `Π(L₂) ≥ 0.001732`,
`G₀ ≥ 5.41·10⁻⁵`, **`gammaG ≥ 4.7·10⁻⁵`** (`gammaG_ge`).
-/

namespace RamseyGoldbach

open Finset Sparse

/-- Dyadic decomposition of a sum over the primes in `(2^k₀, L]`, `L ≤ 2²³`. -/
theorem tail_sum_le23 {L k₀ : ℕ} (hL : L ≤ 2 ^ 23) (hk₀ : 1 ≤ k₀) {a c : ℝ} (ha0 : 0 ≤ a)
    (ha2 : a ≤ 2)
    (hblock : ∀ k, k₀ ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ))) :
    ∑ l ∈ (Ioc (2 ^ k₀) L).filter Nat.Prime, a / ((l : ℝ) - a) ≤
      c * ∑ k ∈ (Icc k₀ 22 : Finset ℕ), 1 / (k : ℝ) := by
  have h2k : 2 ≤ 2 ^ k₀ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀
  set S := (Ioc (2 ^ k₀) L).filter Nat.Prime
  have hmaps : ∀ p ∈ S, Nat.log 2 (p - 1) ∈ (Icc k₀ 22 : Finset ℕ) := fun p hp => by
    rw [mem_filter, mem_Ioc] at hp
    rw [mem_Icc]
    constructor
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    · have h1 : p - 1 < 2 ^ 23 := lt_of_lt_of_le (by omega) hL
      have := Nat.log_lt_of_lt_pow (by omega) h1
      omega
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  calc _ ≤ ∑ k ∈ (Icc k₀ 22 : Finset ℕ), ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) := by
        refine sum_le_sum fun k hk => sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          rw [mem_filter] at hp
          obtain ⟨hpS, rfl⟩ := hp
          rw [mem_filter, mem_Ioc] at hpS
          exact mem_blk_log (by omega) hpS.2
        · intro p hp _
          rw [blk, mem_filter, mem_Ioc] at hp
          rw [mem_Icc] at hk
          have : (2 : ℕ) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
          exact div_nonneg ha0 (by linarith)
    _ ≤ ∑ k ∈ (Icc k₀ 22 : Finset ℕ), c * (1 / (k : ℝ)) :=
        sum_le_sum fun k hk => hblock k (mem_Icc.mp hk).1

theorem harmonic_17_22 : ∑ k ∈ Icc (17 : ℕ) 22, (1 : ℝ) / (k : ℝ) ≤ 155043 / 500000 := by
  have e : Icc (17 : ℕ) 22 = Ico 17 23 := by ext; simp; omega
  rw [e, sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]

/-- The tail product: `∏_{2¹⁷ < l ≤ L₂ prime} (1 − a/l) ≥ exp(−c·H)`. -/
theorem tail_prod_ge2 {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hblock : ∀ k : ℕ, 17 ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ)))
    (hc : 0 ≤ c) :
    Real.exp (-(c * (155043 / 500000))) ≤
      ∏ l ∈ (Ioc (2 ^ 17) L2).filter Nat.Prime, (1 - a / (l : ℝ)) := by
  have hs := tail_sum_le23 (L := L2) (k₀ := 17) (by norm_num [L2]) (by norm_num) ha0 ha2 hblock
  have hh := mul_le_mul_of_nonneg_left harmonic_17_22 hc
  calc Real.exp (-(c * (155043 / 500000)))
      ≤ Real.exp (-(∑ l ∈ (Ioc (2 ^ 17) L2).filter Nat.Prime, a / ((l : ℝ) - a))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
        rw [← sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) fun l hl => ?_
        rw [mem_filter, mem_Ioc] at hl
        have h17 : 131073 ≤ l := by have := hl.1.1; norm_num at this; omega
        have h17' : (131073 : ℝ) ≤ l := by exact_mod_cast h17
        exact one_sub_ge_exp_gen ha0 (by linarith)

theorem pow_cert_one2 : (2151 : ℝ) / 4000 ≤ ((255844957 : ℝ) / 256000000) ^ 1024 := by
  have h0 : ((255844957 : ℝ) / 256000000) ≤ ((255844957 : ℝ) / 256000000) ^ 1 := by rw [pow_one]
  have h1 : ((199757818671667 : ℝ) / 200000000000000) ≤ ((255844957 : ℝ) / 256000000) ^ 2 :=
    sq_step (n := 1) (a := ((255844957 : ℝ) / 256000000)) (by norm_num) h0 (by norm_num)
  have h2 : ((249394913252891 : ℝ) / 250000000000000) ≤ ((255844957 : ℝ) / 256000000) ^ 4 :=
    sq_step (n := 2) (a := ((199757818671667 : ℝ) / 200000000000000)) (by norm_num) h1 (by norm_num)
  have h3 : ((62197822756417 : ℝ) / 62500000000000) ≤ ((255844957 : ℝ) / 256000000) ^ 8 :=
    sq_step (n := 4) (a := ((249394913252891 : ℝ) / 250000000000000)) (by norm_num) h2 (by norm_num)
  have h4 : ((495176851921749 : ℝ) / 500000000000000) ≤ ((255844957 : ℝ) / 256000000) ^ 16 :=
    sq_step (n := 8) (a := ((62197822756417 : ℝ) / 62500000000000)) (by norm_num) h3 (by norm_num)
  have h5 : ((490400229358267 : ℝ) / 500000000000000) ≤ ((255844957 : ℝ) / 256000000) ^ 32 :=
    sq_step (n := 16) (a := ((495176851921749 : ℝ) / 500000000000000)) (by norm_num) h4 (by norm_num)
  have h6 : ((961969539818563 : ℝ) / 1000000000000000) ≤ ((255844957 : ℝ) / 256000000) ^ 64 :=
    sq_step (n := 32) (a := ((490400229358267 : ℝ) / 500000000000000)) (by norm_num) h5 (by norm_num)
  have h7 : ((925385395538737 : ℝ) / 1000000000000000) ≤ ((255844957 : ℝ) / 256000000) ^ 128 :=
    sq_step (n := 64) (a := ((961969539818563 : ℝ) / 1000000000000000)) (by norm_num) h6 (by norm_num)
  have h8 : ((26760566571137 : ℝ) / 31250000000000) ≤ ((255844957 : ℝ) / 256000000) ^ 256 :=
    sq_step (n := 128) (a := ((925385395538737 : ℝ) / 1000000000000000)) (by norm_num) h7 (by norm_num)
  have h9 : ((733314993365253 : ℝ) / 1000000000000000) ≤ ((255844957 : ℝ) / 256000000) ^ 512 :=
    sq_step (n := 256) (a := ((26760566571137 : ℝ) / 31250000000000)) (by norm_num) h8 (by norm_num)
  have h10 : ((537750879494281 : ℝ) / 1000000000000000) ≤ ((255844957 : ℝ) / 256000000) ^ 1024 :=
    sq_step (n := 512) (a := ((733314993365253 : ℝ) / 1000000000000000)) (by norm_num) h9 (by norm_num)
  exact le_trans (by norm_num) h10
theorem pow_cert_two2 : (5781 : ℝ) / 20000 ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 1024 := by
  have h0 : ((5113798124957 : ℝ) / 5120000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 1 := by rw [pow_one]
  have h1 : ((249394714954507 : ℝ) / 250000000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 2 :=
    sq_step (n := 1) (a := ((5113798124957 : ℝ) / 5120000000000)) (by norm_num) h0 (by norm_num)
  have h2 : ((248790895388959 : ℝ) / 250000000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 4 :=
    sq_step (n := 2) (a := ((249394714954507 : ℝ) / 250000000000000)) (by norm_num) h1 (by norm_num)
  have h3 : ((990350554055039 : ℝ) / 1000000000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 8 :=
    sq_step (n := 4) (a := ((248790895388959 : ℝ) / 250000000000000)) (by norm_num) h2 (by norm_num)
  have h4 : ((490397109958561 : ℝ) / 500000000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 16 :=
    sq_step (n := 8) (a := ((990350554055039 : ℝ) / 1000000000000000)) (by norm_num) h3 (by norm_num)
  have h5 : ((192391460364567 : ℝ) / 200000000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 32 :=
    sq_step (n := 16) (a := ((490397109958561 : ℝ) / 500000000000000)) (by norm_num) h4 (by norm_num)
  have h6 : ((231340462632567 : ℝ) / 250000000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 64 :=
    sq_step (n := 32) (a := ((192391460364567 : ℝ) / 200000000000000)) (by norm_num) h5 (by norm_num)
  have h7 : ((428147277208401 : ℝ) / 500000000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 128 :=
    sq_step (n := 64) (a := ((231340462632567 : ℝ) / 250000000000000)) (by norm_num) h6 (by norm_num)
  have h8 : ((733240363923869 : ℝ) / 1000000000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 256 :=
    sq_step (n := 128) (a := ((428147277208401 : ℝ) / 500000000000000)) (by norm_num) h7 (by norm_num)
  have h9 : ((537641431287207 : ℝ) / 1000000000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 512 :=
    sq_step (n := 256) (a := ((733240363923869 : ℝ) / 1000000000000000)) (by norm_num) h8 (by norm_num)
  have h10 : ((72264577159139 : ℝ) / 250000000000000) ≤ ((5113798124957 : ℝ) / 5120000000000) ^ 1024 :=
    sq_step (n := 512) (a := ((537641431287207 : ℝ) / 1000000000000000)) (by norm_num) h9 (by norm_num)
  exact le_trans (by norm_num) h10

/-- **`σ(L₂) ≥ 0.025616`** (`L₂ = 2²³`). -/
theorem SigL_L2_ge : (1601 : ℝ) / 62500 ≤ SigL L2 := by
  obtain ⟨hU, hD⟩ := primes_split L2 (by norm_num [L2])
  unfold SigL
  rw [hU, prod_union hD]
  have h1 : (952739 : ℝ) / 10000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 1 / (l : ℝ)) := PP_one_ge
  have h2 := tail_prod_ge2 (a := 1) (c := 2) (by norm_num) (by norm_num)
    (fun k hk => block_one k (by omega)) (by norm_num)
  have h3 := exp_neg_ge_pow (x := 2 * (155043 / 500000)) 1024 (by norm_num) (by norm_num)
  have h4 : (2151 : ℝ) / 4000 ≤ (1 - 2 * (155043 / 500000) / ((1024 : ℕ) : ℝ)) ^ 1024 := by
    rw [show (1 - 2 * (155043 / 500000) / ((1024 : ℕ) : ℝ)) = (255844957 : ℝ) / 256000000 by norm_num]
    exact pow_cert_one2
  have h5 : (2151 : ℝ) / 4000 ≤
      ∏ l ∈ (Ioc (2 ^ 17) L2).filter Nat.Prime, (1 - 1 / (l : ℝ)) := h4.trans (h3.trans h2)
  have h6 := mul_le_mul h1 h5 (by norm_num) (le_trans (by norm_num) h1)
  calc (1601 : ℝ) / 62500 ≤ 1 / 2 * (952739 / 10000000 * (2151 / 4000)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)

/-- **`Π(L₂) ≥ 0.001732`** (`L₂ = 2²³`). -/
theorem PiL_L2_ge : (433 : ℝ) / 250000 ≤ PiL L2 := by
  obtain ⟨hU, hD⟩ := primes_split L2 (by norm_num [L2])
  unfold PiL
  rw [hU, prod_union hD]
  have h1 : (599237 : ℝ) / 100000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 2 / (l : ℝ)) := PP_two_ge
  have h2 := tail_prod_ge2 (a := 2) (c := 40001 / 10000) (by norm_num) (by norm_num)
    block_two (by norm_num)
  have h3 := exp_neg_ge_pow (x := 40001 / 10000 * (155043 / 500000)) 1024 (by norm_num)
    (by norm_num)
  have h4 : (5781 : ℝ) / 20000 ≤
      (1 - 40001 / 10000 * (155043 / 500000) / ((1024 : ℕ) : ℝ)) ^ 1024 := by
    rw [show (1 - 40001 / 10000 * (155043 / 500000) / ((1024 : ℕ) : ℝ)) = (5113798124957 : ℝ) / 5120000000000 by norm_num]
    exact pow_cert_two2
  have h5 : (5781 : ℝ) / 20000 ≤
      ∏ l ∈ (Ioc (2 ^ 17) L2).filter Nat.Prime, (1 - 2 / (l : ℝ)) := h4.trans (h3.trans h2)
  have h6 := mul_le_mul h1 h5 (by norm_num) (le_trans (by norm_num) h1)
  calc (433 : ℝ) / 250000 ≤ 599237 / 100000000 * (5781 / 20000) := by norm_num
    _ ≤ _ := h6

/-- **`G₀ ≥ 5.41·10⁻⁵`** (`= Π(L₂)/32` bound). -/
theorem G0G_ge : (433 : ℝ) / 8000000 ≤ G0G := by
  have h1 := SigL_L2_ge
  have h2 := PiL_L2_ge
  unfold G0G cG
  rw [le_min_iff]
  constructor <;> norm_num <;> linarith

/-- **The certified size of the gain: `gammaG ≥ 4.7·10⁻⁵`.** -/
theorem gammaG_ge : (47 : ℝ) / 1000000 ≤ gammaG := by
  have := G0G_ge
  unfold gammaG
  linarith

theorem gammaG_pos : 0 < gammaG := lt_of_lt_of_le (by norm_num) gammaG_ge

end RamseyGoldbach
