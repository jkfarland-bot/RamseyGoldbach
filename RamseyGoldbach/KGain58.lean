module

public import RamseyGoldbach.KGainGen
public import RamseyGoldbach.TheoremWG5
public import RamseyGoldbach.TheoremWG6
public import RamseyGoldbach.TheoremWG7
public import RamseyGoldbach.TheoremWG8

@[expose] public section

/-!
# Five to eight colours: `θ_k > 1/k` given Green–Ruzsa (30 Dec 2026)

`mainTheoremK_GKgen` (`KGainGen.lean`) at the smooth/rough level `L = 2³⁶` with the fibre theorems
`theoremWG5` … `theoremWG8` (threshold `1/400000`, gains `1/700`, `1/1200`, `1/2000`, `1/4000`).
`G_k = min (Π(L)/16, σ(L) c_k, 10⁻⁴)`, share `1/k + (49/50) G_k − 2·10⁻⁹`.
Certified `σ(2³⁶) ≥ 0.010281`, `Π(2³⁶) ≥ 0.0002784` (Chebyshev blocks `17, …, 35`).

* `mainTheoremK5_GR : MainTheoremK 5 (1/5 + 1437·10⁻⁸)`;
* `mainTheoremK6_GR : MainTheoremK 6 (1/6 + 839·10⁻⁸)`;
* `mainTheoremK7_GR : MainTheoremK 7 (1/7 + 503·10⁻⁸)`;
* `mainTheoremK8_GR : MainTheoremK 8 (1/8 + 251·10⁻⁸)`.
-/

namespace RamseyGoldbach

open Finset Sparse Box

/-- `L = 2³⁶`. -/
def L36 : ℕ := 68719476736

/-! ## Numerics at `L = 2³⁶` -/

/-- Dyadic decomposition of a sum over the primes in `(2^k₀, L]`, `L ≤ 2³⁶`. -/
theorem tail_sum_le36 {L k₀ : ℕ} (hL : L ≤ 2 ^ 36) (hk₀ : 1 ≤ k₀) {a c : ℝ} (ha0 : 0 ≤ a)
    (ha2 : a ≤ 2)
    (hblock : ∀ k, k₀ ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ))) :
    ∑ l ∈ (Ioc (2 ^ k₀) L).filter Nat.Prime, a / ((l : ℝ) - a) ≤
      c * ∑ k ∈ (Icc k₀ 35 : Finset ℕ), 1 / (k : ℝ) := by
  have h2k : 2 ≤ 2 ^ k₀ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀
  set S := (Ioc (2 ^ k₀) L).filter Nat.Prime
  have hmaps : ∀ p ∈ S, Nat.log 2 (p - 1) ∈ (Icc k₀ 35 : Finset ℕ) := fun p hp => by
    rw [mem_filter, mem_Ioc] at hp
    rw [mem_Icc]
    constructor
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    · have h1 : p - 1 < 2 ^ 36 := lt_of_lt_of_le (by omega) hL
      have := Nat.log_lt_of_lt_pow (by omega) h1
      omega
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  calc _ ≤ ∑ k ∈ (Icc k₀ 35 : Finset ℕ), ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) := by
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
    _ ≤ ∑ k ∈ (Icc k₀ 35 : Finset ℕ), c * (1 / (k : ℝ)) :=
        sum_le_sum fun k hk => hblock k (mem_Icc.mp hk).1

theorem harmonic_17_35 : ∑ k ∈ Icc (17 : ℕ) 35, (1 : ℝ) / (k : ℝ) ≤ 383027 / 500000 := by
  have e : Icc (17 : ℕ) 35 = Ico 17 36 := by ext; simp; omega
  rw [e, sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]

/-- The tail product: `∏_{2¹⁷ < l ≤ L₃₆ prime} (1 − a/l) ≥ exp(−c·H)`. -/
theorem tail_prod_ge36 {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hblock : ∀ k : ℕ, 17 ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ)))
    (hc : 0 ≤ c) :
    Real.exp (-(c * (383027 / 500000))) ≤
      ∏ l ∈ (Ioc (2 ^ 17) L36).filter Nat.Prime, (1 - a / (l : ℝ)) := by
  have hs := tail_sum_le36 (L := L36) (k₀ := 17) (by norm_num [L36]) (by norm_num) ha0 ha2 hblock
  have hh := mul_le_mul_of_nonneg_left harmonic_17_35 hc
  calc Real.exp (-(c * (383027 / 500000)))
      ≤ Real.exp (-(∑ l ∈ (Ioc (2 ^ 17) L36).filter Nat.Prime, a / ((l : ℝ) - a))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
        rw [← sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) fun l hl => ?_
        rw [mem_filter, mem_Ioc] at hl
        have h17 : 131073 ≤ l := by have := hl.1.1; norm_num at this; omega
        have h17' : (131073 : ℝ) ≤ l := by exact_mod_cast h17
        exact one_sub_ge_exp_gen ha0 (by linarith)

theorem pow_cert_one36 : (21583 : ℝ) / 100000 ≤ ((255616973 : ℝ) / 256000000) ^ 1024 := by
  have h0 : ((255616973 : ℝ) / 256000000) ≤ ((255616973 : ℝ) / 256000000) ^ 1 := by rw [pow_one]
  have h1 : ((498504920087301 : ℝ) / 500000000000000) ≤ ((255616973 : ℝ) / 256000000) ^ 2 :=
    sq_step (n := 1) (a := ((255616973 : ℝ) / 256000000)) (by norm_num) h0 (by norm_num)
  have h2 : ((198805724280997 : ℝ) / 200000000000000) ≤ ((255616973 : ℝ) / 256000000) ^ 4 :=
    sq_step (n := 2) (a := ((498504920087301 : ℝ) / 500000000000000)) (by norm_num) h1 (by norm_num)
  have h3 : ((197618580034459 : ℝ) / 200000000000000) ≤ ((255616973 : ℝ) / 256000000) ^ 8 :=
    sq_step (n := 4) (a := ((198805724280997 : ℝ) / 200000000000000)) (by norm_num) h2 (by norm_num)
  have h4 : ((61020473710681 : ℝ) / 62500000000000) ≤ ((255616973 : ℝ) / 256000000) ^ 16 :=
    sq_step (n := 8) (a := ((197618580034459 : ℝ) / 200000000000000)) (by norm_num) h3 (by norm_num)
  have h5 : ((953215542240233 : ℝ) / 1000000000000000) ≤ ((255616973 : ℝ) / 256000000) ^ 32 :=
    sq_step (n := 16) (a := ((61020473710681 : ℝ) / 62500000000000)) (by norm_num) h4 (by norm_num)
  have h6 : ((908619869968341 : ℝ) / 1000000000000000) ≤ ((255616973 : ℝ) / 256000000) ^ 64 :=
    sq_step (n := 32) (a := ((953215542240233 : ℝ) / 1000000000000000)) (by norm_num) h5 (by norm_num)
  have h7 : ((206397517025321 : ℝ) / 250000000000000) ≤ ((255616973 : ℝ) / 256000000) ^ 128 :=
    sq_step (n := 64) (a := ((908619869968341 : ℝ) / 1000000000000000)) (by norm_num) h6 (by norm_num)
  have h8 : ((340799480273741 : ℝ) / 500000000000000) ≤ ((255616973 : ℝ) / 256000000) ^ 256 :=
    sq_step (n := 128) (a := ((206397517025321 : ℝ) / 250000000000000)) (by norm_num) h7 (by norm_num)
  have h9 : ((464577143019407 : ℝ) / 1000000000000000) ≤ ((255616973 : ℝ) / 256000000) ^ 512 :=
    sq_step (n := 256) (a := ((340799480273741 : ℝ) / 500000000000000)) (by norm_num) h8 (by norm_num)
  have h10 : ((107915960908037 : ℝ) / 500000000000000) ≤ ((255616973 : ℝ) / 256000000) ^ 1024 :=
    sq_step (n := 512) (a := ((464577143019407 : ℝ) / 1000000000000000)) (by norm_num) h9 (by norm_num)
  exact le_trans (by norm_num) h10

theorem pow_cert_two36 : (4647 : ℝ) / 100000 ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 1024 := by
  have h0 : ((5104678536973 : ℝ) / 5120000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 1 := by rw [pow_one]
  have h1 : ((497012004200607 : ℝ) / 500000000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 2 :=
    sq_step (n := 1) (a := ((5104678536973 : ℝ) / 5120000000000)) (by norm_num) h0 (by norm_num)
  have h2 : ((15438808269969 : ℝ) / 15625000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 4 :=
    sq_step (n := 2) (a := ((497012004200607 : ℝ) / 500000000000000)) (by norm_num) h1 (by norm_num)
  have h3 : ((976309456063951 : ℝ) / 1000000000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 8 :=
    sq_step (n := 4) (a := ((15438808269969 : ℝ) / 15625000000000)) (by norm_num) h2 (by norm_num)
  have h4 : ((953180153999887 : ℝ) / 1000000000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 16 :=
    sq_step (n := 8) (a := ((976309456063951 : ℝ) / 1000000000000000)) (by norm_num) h3 (by norm_num)
  have h5 : ((56784525373703 : ℝ) / 62500000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 32 :=
    sq_step (n := 16) (a := ((953180153999887 : ℝ) / 1000000000000000)) (by norm_num) h4 (by norm_num)
  have h6 : ((20636686860267 : ℝ) / 25000000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 64 :=
    sq_step (n := 32) (a := ((56784525373703 : ℝ) / 62500000000000)) (by norm_num) h5 (by norm_num)
  have h7 : ((340698275654973 : ℝ) / 500000000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 128 :=
    sq_step (n := 64) (a := ((20636686860267 : ℝ) / 25000000000000)) (by norm_num) h6 (by norm_num)
  have h8 : ((464301260137087 : ℝ) / 1000000000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 256 :=
    sq_step (n := 128) (a := ((340698275654973 : ℝ) / 500000000000000)) (by norm_num) h7 (by norm_num)
  have h9 : ((107787830082443 : ℝ) / 500000000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 512 :=
    sq_step (n := 256) (a := ((464301260137087 : ℝ) / 1000000000000000)) (by norm_num) h8 (by norm_num)
  have h10 : ((23236432627763 : ℝ) / 500000000000000) ≤ ((5104678536973 : ℝ) / 5120000000000) ^ 1024 :=
    sq_step (n := 512) (a := ((107787830082443 : ℝ) / 500000000000000)) (by norm_num) h9 (by norm_num)
  exact le_trans (by norm_num) h10

/-- **`σ(2³⁶) ≥ 0.010281`**. -/
theorem SigL_L36_ge : (10281 : ℝ) / 1000000 ≤ SigL L36 := by
  obtain ⟨hU, hD⟩ := primes_split L36 (by norm_num [L36])
  unfold SigL
  rw [hU, prod_union hD]
  have h1 : (952739 : ℝ) / 10000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 1 / (l : ℝ)) := PP_one_ge
  have h2 := tail_prod_ge36 (a := 1) (c := 2) (by norm_num) (by norm_num)
    (fun k hk => block_one k (by omega)) (by norm_num)
  have h3 := exp_neg_ge_pow (x := 2 * (383027 / 500000)) 1024 (by norm_num) (by norm_num)
  have h4 : (21583 : ℝ) / 100000 ≤ (1 - 2 * (383027 / 500000) / ((1024 : ℕ) : ℝ)) ^ 1024 := by
    rw [show (1 - 2 * (383027 / 500000) / ((1024 : ℕ) : ℝ)) = (255616973 : ℝ) / 256000000 by
      norm_num]
    exact pow_cert_one36
  have h5 : (21583 : ℝ) / 100000 ≤
      ∏ l ∈ (Ioc (2 ^ 17) L36).filter Nat.Prime, (1 - 1 / (l : ℝ)) := h4.trans (h3.trans h2)
  have h6 := mul_le_mul h1 h5 (by norm_num) (le_trans (by norm_num) h1)
  calc (10281 : ℝ) / 1000000 ≤ 1 / 2 * (952739 / 10000000 * (21583 / 100000)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)

/-- **`Π(2³⁶) ≥ 0.0002784`**. -/
theorem PiL_L36_ge : (87 : ℝ) / 312500 ≤ PiL L36 := by
  obtain ⟨hU, hD⟩ := primes_split L36 (by norm_num [L36])
  unfold PiL
  rw [hU, prod_union hD]
  have h1 : (599237 : ℝ) / 100000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 2 / (l : ℝ)) := PP_two_ge
  have h2 := tail_prod_ge36 (a := 2) (c := 40001 / 10000) (by norm_num) (by norm_num)
    block_two (by norm_num)
  have h3 := exp_neg_ge_pow (x := 40001 / 10000 * (383027 / 500000)) 1024 (by norm_num)
    (by norm_num)
  have h4 : (4647 : ℝ) / 100000 ≤
      (1 - 40001 / 10000 * (383027 / 500000) / ((1024 : ℕ) : ℝ)) ^ 1024 := by
    rw [show (1 - 40001 / 10000 * (383027 / 500000) / ((1024 : ℕ) : ℝ)) =
      (5104678536973 : ℝ) / 5120000000000 by norm_num]
    exact pow_cert_two36
  have h5 : (4647 : ℝ) / 100000 ≤
      ∏ l ∈ (Ioc (2 ^ 17) L36).filter Nat.Prime, (1 - 2 / (l : ℝ)) := h4.trans (h3.trans h2)
  have h6 := mul_le_mul h1 h5 (by norm_num) (le_trans (by norm_num) h1)
  calc (87 : ℝ) / 312500 ≤ 599237 / 100000000 * (4647 / 100000) := by norm_num
    _ ≤ _ := h6


/-! ## 5 colours -/

/-- `G_5`. -/
noncomputable def G5c : ℝ := min (min (PiL L36 / 16) (SigL L36 * cG5)) (1 / 10000)

theorem G5c_ge : (10281 : ℝ) / 700000000 ≤ G5c := by
  have h1 := SigL_L36_ge
  have h2 := PiL_L36_ge
  unfold G5c cG5
  rw [le_min_iff, le_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- **`θ_5 ≥ 1/5 + (49/50) G_5 − 2·10⁻⁹`, given Green–Ruzsa.** -/
theorem mainTheoremK5_gamma (hGR : GreenRuzsa61) :
    MainTheoremK 5 (1 / ((5 : ℕ) : ℝ) + (G5c * 49 / 50 - 2 / 10 ^ 9)) := by
  have hG := G5c_ge
  have hGc : G5c ≤ 1 / 10000 := min_le_right _ _
  refine mainTheoremK_GKgen (nc := 5) (L := L36) (tf := tF5) (cF := cG5) (mlo := 999 / 5000)
    (by norm_num) (by norm_num [L36]) (by unfold tF5 cW; norm_num) (by norm_num)
    (by unfold cG5; norm_num) (by unfold cG5; norm_num) (by linarith) (min_le_left _ _)
    (by unfold tF5; linarith)
    (fun N _ hP a h0 h1 hm1 hm2 => theoremWG5_L hGR hP a h0 h1 hm1 hm2)
    (fun N _ hP => by
      have := small_err5x hP
      have := er_sub_one_le5x hP
      linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith)

/-- **`θ_5 ≥ 1/5 + 1437·10⁻⁸`, given Green–Ruzsa Prop. 6.1** (`GreenRuzsa61`, a hypothesis). -/
theorem mainTheoremK5_GR (hGR : GreenRuzsa61) : MainTheoremK 5 (1 / 5 + 1437 / 10 ^ 8) :=
  mainTheoremK_mono (mainTheoremK5_gamma hGR) (by have := G5c_ge; push_cast; linarith)


/-! ## 6 colours -/

/-- `G_6`. -/
noncomputable def G6c : ℝ := min (min (PiL L36 / 16) (SigL L36 * cG6)) (1 / 10000)

theorem G6c_ge : (3427 : ℝ) / 400000000 ≤ G6c := by
  have h1 := SigL_L36_ge
  have h2 := PiL_L36_ge
  unfold G6c cG6
  rw [le_min_iff, le_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- **`θ_6 ≥ 1/6 + (49/50) G_6 − 2·10⁻⁹`, given Green–Ruzsa.** -/
theorem mainTheoremK6_gamma (hGR : GreenRuzsa61) :
    MainTheoremK 6 (1 / ((6 : ℕ) : ℝ) + (G6c * 49 / 50 - 2 / 10 ^ 9)) := by
  have hG := G6c_ge
  have hGc : G6c ≤ 1 / 10000 := min_le_right _ _
  refine mainTheoremK_GKgen (nc := 6) (L := L36) (tf := tF6) (cF := cG6) (mlo := 333 / 2000)
    (by norm_num) (by norm_num [L36]) (by unfold tF6 cW; norm_num) (by norm_num)
    (by unfold cG6; norm_num) (by unfold cG6; norm_num) (by linarith) (min_le_left _ _)
    (by unfold tF6; linarith)
    (fun N _ hP a h0 h1 hm1 hm2 => theoremWG6_L hGR hP a h0 h1 hm1 hm2)
    (fun N _ hP => by
      have := small_err6x hP
      have := er_sub_one_le6x hP
      linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith)

/-- **`θ_6 ≥ 1/6 + 839·10⁻⁸`, given Green–Ruzsa Prop. 6.1** (`GreenRuzsa61`, a hypothesis). -/
theorem mainTheoremK6_GR (hGR : GreenRuzsa61) : MainTheoremK 6 (1 / 6 + 839 / 10 ^ 8) :=
  mainTheoremK_mono (mainTheoremK6_gamma hGR) (by have := G6c_ge; push_cast; linarith)


/-! ## 7 colours -/

/-- `G_7`. -/
noncomputable def G7c : ℝ := min (min (PiL L36 / 16) (SigL L36 * cG7)) (1 / 10000)

theorem G7c_ge : (10281 : ℝ) / 2000000000 ≤ G7c := by
  have h1 := SigL_L36_ge
  have h2 := PiL_L36_ge
  unfold G7c cG7
  rw [le_min_iff, le_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- **`θ_7 ≥ 1/7 + (49/50) G_7 − 2·10⁻⁹`, given Green–Ruzsa.** -/
theorem mainTheoremK7_gamma (hGR : GreenRuzsa61) :
    MainTheoremK 7 (1 / ((7 : ℕ) : ℝ) + (G7c * 49 / 50 - 2 / 10 ^ 9)) := by
  have hG := G7c_ge
  have hGc : G7c ≤ 1 / 10000 := min_le_right _ _
  refine mainTheoremK_GKgen (nc := 7) (L := L36) (tf := tF7) (cF := cG7) (mlo := 999 / 7000)
    (by norm_num) (by norm_num [L36]) (by unfold tF7 cW; norm_num) (by norm_num)
    (by unfold cG7; norm_num) (by unfold cG7; norm_num) (by linarith) (min_le_left _ _)
    (by unfold tF7; linarith)
    (fun N _ hP a h0 h1 hm1 hm2 => theoremWG7_L hGR hP a h0 h1 hm1 hm2)
    (fun N _ hP => by
      have := small_err7x hP
      have := er_sub_one_le7x hP
      linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith)

/-- **`θ_7 ≥ 1/7 + 503·10⁻⁸`, given Green–Ruzsa Prop. 6.1** (`GreenRuzsa61`, a hypothesis). -/
theorem mainTheoremK7_GR (hGR : GreenRuzsa61) : MainTheoremK 7 (1 / 7 + 503 / 10 ^ 8) :=
  mainTheoremK_mono (mainTheoremK7_gamma hGR) (by have := G7c_ge; push_cast; linarith)


/-! ## 8 colours -/

/-- `G_8`. -/
noncomputable def G8c : ℝ := min (min (PiL L36 / 16) (SigL L36 * cG8)) (1 / 10000)

theorem G8c_ge : (10281 : ℝ) / 4000000000 ≤ G8c := by
  have h1 := SigL_L36_ge
  have h2 := PiL_L36_ge
  unfold G8c cG8
  rw [le_min_iff, le_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- **`θ_8 ≥ 1/8 + (49/50) G_8 − 2·10⁻⁹`, given Green–Ruzsa.** -/
theorem mainTheoremK8_gamma (hGR : GreenRuzsa61) :
    MainTheoremK 8 (1 / ((8 : ℕ) : ℝ) + (G8c * 49 / 50 - 2 / 10 ^ 9)) := by
  have hG := G8c_ge
  have hGc : G8c ≤ 1 / 10000 := min_le_right _ _
  refine mainTheoremK_GKgen (nc := 8) (L := L36) (tf := tF8) (cF := cG8) (mlo := 999 / 8000)
    (by norm_num) (by norm_num [L36]) (by unfold tF8 cW; norm_num) (by norm_num)
    (by unfold cG8; norm_num) (by unfold cG8; norm_num) (by linarith) (min_le_left _ _)
    (by unfold tF8; linarith)
    (fun N _ hP a h0 h1 hm1 hm2 => theoremWG8_L hGR hP a h0 h1 hm1 hm2)
    (fun N _ hP => by
      have := small_err8x hP
      have := er_sub_one_le8x hP
      linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith)

/-- **`θ_8 ≥ 1/8 + 251·10⁻⁸`, given Green–Ruzsa Prop. 6.1** (`GreenRuzsa61`, a hypothesis). -/
theorem mainTheoremK8_GR (hGR : GreenRuzsa61) : MainTheoremK 8 (1 / 8 + 251 / 10 ^ 8) :=
  mainTheoremK_mono (mainTheoremK8_gamma hGR) (by have := G8c_ge; push_cast; linarith)

end RamseyGoldbach
