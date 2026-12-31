module

public import RamseyGoldbach.KGainGen
public import RamseyGoldbach.TheoremWG9
public import RamseyGoldbach.TheoremWG10
public import RamseyGoldbach.TheoremWG11
public import RamseyGoldbach.TheoremWG12

@[expose] public section

/-!
# Nine to twelve colours: `θ_k > 1/k` given Green–Ruzsa (30 Dec 2026)

`mainTheoremK_GKgen` (`KGainGen.lean`) at the smooth/rough level `L = 2⁴⁰` with the fibre theorems
`theoremWG9` … `theoremWG12` (threshold `1/4000000`, gains `1/4000`, `1/6000`, `1/8000`, `1/12000`).
`G_k = min (Π(L)/16, σ(L) c_k, 10⁻⁵)`, share `1/k + (49/50) G_k − 2·10⁻¹⁰`.
Certified `σ(2⁴⁰) ≥ 0.008301`, `Π(2⁴⁰) ≥ 0.0001813` (Chebyshev blocks `17, …, 39`).

* `mainTheoremK9_GR : MainTheoremK 9 (1/9 + 203·10⁻⁸)`;
* `mainTheoremK10_GR : MainTheoremK 10 (1/10 + 135·10⁻⁸)`;
* `mainTheoremK11_GR : MainTheoremK 11 (1/11 + 101·10⁻⁸)`;
* `mainTheoremK12_GR : MainTheoremK 12 (1/12 + 67·10⁻⁸)`.
-/

namespace RamseyGoldbach

open Finset Sparse Box

/-- `L = 2⁴⁰`. -/
def L40 : ℕ := 1099511627776

/-! ## Numerics at `L = 2⁴⁰` -/

/-- Dyadic decomposition of a sum over the primes in `(2^k₀, L]`, `L ≤ 2⁴⁰`. -/
theorem tail_sum_le40 {L k₀ : ℕ} (hL : L ≤ 2 ^ 40) (hk₀ : 1 ≤ k₀) {a c : ℝ} (ha0 : 0 ≤ a)
    (ha2 : a ≤ 2)
    (hblock : ∀ k, k₀ ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ))) :
    ∑ l ∈ (Ioc (2 ^ k₀) L).filter Nat.Prime, a / ((l : ℝ) - a) ≤
      c * ∑ k ∈ (Icc k₀ 39 : Finset ℕ), 1 / (k : ℝ) := by
  have h2k : 2 ≤ 2 ^ k₀ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀
  set S := (Ioc (2 ^ k₀) L).filter Nat.Prime
  have hmaps : ∀ p ∈ S, Nat.log 2 (p - 1) ∈ (Icc k₀ 39 : Finset ℕ) := fun p hp => by
    rw [mem_filter, mem_Ioc] at hp
    rw [mem_Icc]
    constructor
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    · have h1 : p - 1 < 2 ^ 40 := lt_of_lt_of_le (by omega) hL
      have := Nat.log_lt_of_lt_pow (by omega) h1
      omega
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  calc _ ≤ ∑ k ∈ (Icc k₀ 39 : Finset ℕ), ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) := by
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
    _ ≤ ∑ k ∈ (Icc k₀ 39 : Finset ℕ), c * (1 / (k : ℝ)) :=
        sum_le_sum fun k hk => hblock k (mem_Icc.mp hk).1

theorem harmonic_17_39 : ∑ k ∈ Icc (17 : ℕ) 39, (1 : ℝ) / (k : ℝ) ≤ 54551 / 62500 := by
  have e : Icc (17 : ℕ) 39 = Ico 17 40 := by ext; simp; omega
  rw [e, sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]

/-- The tail product: `∏_{2¹⁷ < l ≤ L₄₀ prime} (1 − a/l) ≥ exp(−c·H)`. -/
theorem tail_prod_ge40 {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hblock : ∀ k : ℕ, 17 ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ)))
    (hc : 0 ≤ c) :
    Real.exp (-(c * (54551 / 62500))) ≤
      ∏ l ∈ (Ioc (2 ^ 17) L40).filter Nat.Prime, (1 - a / (l : ℝ)) := by
  have hs := tail_sum_le40 (L := L40) (k₀ := 17) (by norm_num [L40]) (by norm_num) ha0 ha2 hblock
  have hh := mul_le_mul_of_nonneg_left harmonic_17_39 hc
  calc Real.exp (-(c * (54551 / 62500)))
      ≤ Real.exp (-(∑ l ∈ (Ioc (2 ^ 17) L40).filter Nat.Prime, a / ((l : ℝ) - a))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
        rw [← sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) fun l hl => ?_
        rw [mem_filter, mem_Ioc] at hl
        have h17 : 131073 ≤ l := by have := hl.1.1; norm_num at this; omega
        have h17' : (131073 : ℝ) ≤ l := by exact_mod_cast h17
        exact one_sub_ge_exp_gen ha0 (by linarith)

theorem pow_cert_one40 : (17427 : ℝ) / 100000 ≤ ((31945449 : ℝ) / 32000000) ^ 1024 := by
  have h0 : ((31945449 : ℝ) / 32000000) ≤ ((31945449 : ℝ) / 32000000) ^ 1 := by rw [pow_one]
  have h1 : ((1946471618293 : ℝ) / 1953125000000) ≤ ((31945449 : ℝ) / 32000000) ^ 2 :=
    sq_step (n := 1) (a := ((31945449 : ℝ) / 32000000)) (by norm_num) h0 (by norm_num)
  have h2 : ((496599270794221 : ℝ) / 500000000000000) ≤ ((31945449 : ℝ) / 32000000) ^ 4 :=
    sq_step (n := 2) (a := ((1946471618293 : ℝ) / 1953125000000)) (by norm_num) h1 (by norm_num)
  have h3 : ((30826354469169 : ℝ) / 31250000000000) ≤ ((31945449 : ℝ) / 32000000) ^ 8 :=
    sq_step (n := 4) (a := ((496599270794221 : ℝ) / 500000000000000)) (by norm_num) h2 (by norm_num)
  have h4 : ((243267617243867 : ℝ) / 250000000000000) ≤ ((31945449 : ℝ) / 32000000) ^ 16 :=
    sq_step (n := 8) (a := ((30826354469169 : ℝ) / 31250000000000)) (by norm_num) h3 (by norm_num)
  have h5 : ((946866137592137 : ℝ) / 1000000000000000) ≤ ((31945449 : ℝ) / 32000000) ^ 32 :=
    sq_step (n := 16) (a := ((243267617243867 : ℝ) / 250000000000000)) (by norm_num) h4 (by norm_num)
  have h6 : ((896555482518651 : ℝ) / 1000000000000000) ≤ ((31945449 : ℝ) / 32000000) ^ 64 :=
    sq_step (n := 32) (a := ((946866137592137 : ℝ) / 1000000000000000)) (by norm_num) h5 (by norm_num)
  have h7 : ((803811733234251 : ℝ) / 1000000000000000) ≤ ((31945449 : ℝ) / 32000000) ^ 128 :=
    sq_step (n := 64) (a := ((896555482518651 : ℝ) / 1000000000000000)) (by norm_num) h6 (by norm_num)
  have h8 : ((12922266049701 : ℝ) / 20000000000000) ≤ ((31945449 : ℝ) / 32000000) ^ 256 :=
    sq_step (n := 128) (a := ((803811733234251 : ℝ) / 1000000000000000)) (by norm_num) h7 (by norm_num)
  have h9 : ((417462399648137 : ℝ) / 1000000000000000) ≤ ((31945449 : ℝ) / 32000000) ^ 512 :=
    sq_step (n := 256) (a := ((12922266049701 : ℝ) / 20000000000000)) (by norm_num) h8 (by norm_num)
  have h10 : ((8713742755999 : ℝ) / 50000000000000) ≤ ((31945449 : ℝ) / 32000000) ^ 1024 :=
    sq_step (n := 512) (a := ((417462399648137 : ℝ) / 1000000000000000)) (by norm_num) h9 (by norm_num)
  exact le_trans (by norm_num) h10

theorem pow_cert_two40 : (3027 : ℝ) / 100000 ≤ ((637817905449 : ℝ) / 640000000000) ^ 1024 := by
  have h0 : ((637817905449 : ℝ) / 640000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 1 := by rw [pow_one]
  have h1 : ((993192579373411 : ℝ) / 1000000000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 2 :=
    sq_step (n := 1) (a := ((637817905449 : ℝ) / 640000000000)) (by norm_num) h0 (by norm_num)
  have h2 : ((986431499722409 : ℝ) / 1000000000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 4 :=
    sq_step (n := 2) (a := ((993192579373411 : ℝ) / 1000000000000000)) (by norm_num) h1 (by norm_num)
  have h3 : ((4865235518223 : ℝ) / 5000000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 8 :=
    sq_step (n := 4) (a := ((986431499722409 : ℝ) / 1000000000000000)) (by norm_num) h2 (by norm_num)
  have h4 : ((118352583238893 : ℝ) / 125000000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 16 :=
    sq_step (n := 8) (a := ((4865235518223 : ℝ) / 5000000000000)) (by norm_num) h3 (by norm_num)
  have h5 : ((448234686698211 : ℝ) / 500000000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 32 :=
    sq_step (n := 16) (a := ((118352583238893 : ℝ) / 125000000000000)) (by norm_num) h4 (by norm_num)
  have h6 : ((803657337437773 : ℝ) / 1000000000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 64 :=
    sq_step (n := 32) (a := ((448234686698211 : ℝ) / 500000000000000)) (by norm_num) h5 (by norm_num)
  have h7 : ((64586511601757 : ℝ) / 100000000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 128 :=
    sq_step (n := 64) (a := ((803657337437773 : ℝ) / 1000000000000000)) (by norm_num) h6 (by norm_num)
  have h8 : ((417141748088389 : ℝ) / 1000000000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 256 :=
    sq_step (n := 128) (a := ((64586511601757 : ℝ) / 100000000000000)) (by norm_num) h7 (by norm_num)
  have h9 : ((43501809499559 : ℝ) / 250000000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 512 :=
    sq_step (n := 256) (a := ((417141748088389 : ℝ) / 1000000000000000)) (by norm_num) h8 (by norm_num)
  have h10 : ((15139259437887 : ℝ) / 500000000000000) ≤ ((637817905449 : ℝ) / 640000000000) ^ 1024 :=
    sq_step (n := 512) (a := ((43501809499559 : ℝ) / 250000000000000)) (by norm_num) h9 (by norm_num)
  exact le_trans (by norm_num) h10

/-- **`σ(2⁴⁰) ≥ 0.008301`**. -/
theorem SigL_L40_ge : (8301 : ℝ) / 1000000 ≤ SigL L40 := by
  obtain ⟨hU, hD⟩ := primes_split L40 (by norm_num [L40])
  unfold SigL
  rw [hU, prod_union hD]
  have h1 : (952739 : ℝ) / 10000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 1 / (l : ℝ)) := PP_one_ge
  have h2 := tail_prod_ge40 (a := 1) (c := 2) (by norm_num) (by norm_num)
    (fun k hk => block_one k (by omega)) (by norm_num)
  have h3 := exp_neg_ge_pow (x := 2 * (54551 / 62500)) 1024 (by norm_num) (by norm_num)
  have h4 : (17427 : ℝ) / 100000 ≤ (1 - 2 * (54551 / 62500) / ((1024 : ℕ) : ℝ)) ^ 1024 := by
    rw [show (1 - 2 * (54551 / 62500) / ((1024 : ℕ) : ℝ)) = (31945449 : ℝ) / 32000000 by
      norm_num]
    exact pow_cert_one40
  have h5 : (17427 : ℝ) / 100000 ≤
      ∏ l ∈ (Ioc (2 ^ 17) L40).filter Nat.Prime, (1 - 1 / (l : ℝ)) := h4.trans (h3.trans h2)
  have h6 := mul_le_mul h1 h5 (by norm_num) (le_trans (by norm_num) h1)
  calc (8301 : ℝ) / 1000000 ≤ 1 / 2 * (952739 / 10000000 * (17427 / 100000)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)

/-- **`Π(2⁴⁰) ≥ 0.0001813`**. -/
theorem PiL_L40_ge : (1813 : ℝ) / 10000000 ≤ PiL L40 := by
  obtain ⟨hU, hD⟩ := primes_split L40 (by norm_num [L40])
  unfold PiL
  rw [hU, prod_union hD]
  have h1 : (599237 : ℝ) / 100000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 2 / (l : ℝ)) := PP_two_ge
  have h2 := tail_prod_ge40 (a := 2) (c := 40001 / 10000) (by norm_num) (by norm_num)
    block_two (by norm_num)
  have h3 := exp_neg_ge_pow (x := 40001 / 10000 * (54551 / 62500)) 1024 (by norm_num)
    (by norm_num)
  have h4 : (3027 : ℝ) / 100000 ≤
      (1 - 40001 / 10000 * (54551 / 62500) / ((1024 : ℕ) : ℝ)) ^ 1024 := by
    rw [show (1 - 40001 / 10000 * (54551 / 62500) / ((1024 : ℕ) : ℝ)) =
      (637817905449 : ℝ) / 640000000000 by norm_num]
    exact pow_cert_two40
  have h5 : (3027 : ℝ) / 100000 ≤
      ∏ l ∈ (Ioc (2 ^ 17) L40).filter Nat.Prime, (1 - 2 / (l : ℝ)) := h4.trans (h3.trans h2)
  have h6 := mul_le_mul h1 h5 (by norm_num) (le_trans (by norm_num) h1)
  calc (1813 : ℝ) / 10000000 ≤ 599237 / 100000000 * (3027 / 100000) := by norm_num
    _ ≤ _ := h6


/-! ## 9 colours -/

/-- `G_9`. -/
noncomputable def G9c : ℝ := min (min (PiL L40 / 16) (SigL L40 * cG9)) (1 / 100000)

theorem G9c_ge : (8301 : ℝ) / 4000000000 ≤ G9c := by
  have h1 := SigL_L40_ge
  have h2 := PiL_L40_ge
  unfold G9c cG9
  rw [le_min_iff, le_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- **`θ_9 ≥ 1/9 + (49/50) G_9 − 2·10⁻¹⁰`, given Green–Ruzsa.** -/
theorem mainTheoremK9_gamma (hGR : GreenRuzsa61) :
    MainTheoremK 9 (1 / ((9 : ℕ) : ℝ) + (G9c * 49 / 50 - 2 / 10 ^ 10)) := by
  have hG := G9c_ge
  have hGc : G9c ≤ 1 / 100000 := min_le_right _ _
  refine mainTheoremK_GKgen (nc := 9) (L := L40) (tf := tF9) (cF := cG9) (mlo := 111 / 1000)
    (by norm_num) (by norm_num [L40]) (by unfold tF9 cW; norm_num) (by norm_num)
    (by unfold cG9; norm_num) (by unfold cG9; norm_num) (by linarith) (min_le_left _ _)
    (by unfold tF9; linarith)
    (fun N _ hP a h0 h1 hm1 hm2 => theoremWG9_L hGR hP a h0 h1 hm1 hm2)
    (fun N _ hP => by
      have := small_err9x hP
      have := er_sub_one_le9x hP
      linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith)

/-- **`θ_9 ≥ 1/9 + 203·10⁻⁸`, given Green–Ruzsa Prop. 6.1** (`GreenRuzsa61`, a hypothesis). -/
theorem mainTheoremK9_GR (hGR : GreenRuzsa61) : MainTheoremK 9 (1 / 9 + 203 / 10 ^ 8) :=
  mainTheoremK_mono (mainTheoremK9_gamma hGR) (by have := G9c_ge; push_cast; linarith)


/-! ## 10 colours -/

/-- `G_10`. -/
noncomputable def G10c : ℝ := min (min (PiL L40 / 16) (SigL L40 * cG10)) (1 / 100000)

theorem G10c_ge : (2767 : ℝ) / 2000000000 ≤ G10c := by
  have h1 := SigL_L40_ge
  have h2 := PiL_L40_ge
  unfold G10c cG10
  rw [le_min_iff, le_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- **`θ_10 ≥ 1/10 + (49/50) G_10 − 2·10⁻¹⁰`, given Green–Ruzsa.** -/
theorem mainTheoremK10_gamma (hGR : GreenRuzsa61) :
    MainTheoremK 10 (1 / ((10 : ℕ) : ℝ) + (G10c * 49 / 50 - 2 / 10 ^ 10)) := by
  have hG := G10c_ge
  have hGc : G10c ≤ 1 / 100000 := min_le_right _ _
  refine mainTheoremK_GKgen (nc := 10) (L := L40) (tf := tF10) (cF := cG10) (mlo := 999 / 10000)
    (by norm_num) (by norm_num [L40]) (by unfold tF10 cW; norm_num) (by norm_num)
    (by unfold cG10; norm_num) (by unfold cG10; norm_num) (by linarith) (min_le_left _ _)
    (by unfold tF10; linarith)
    (fun N _ hP a h0 h1 hm1 hm2 => theoremWG10_L hGR hP a h0 h1 hm1 hm2)
    (fun N _ hP => by
      have := small_err10x hP
      have := er_sub_one_le10x hP
      linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith)

/-- **`θ_10 ≥ 1/10 + 135·10⁻⁸`, given Green–Ruzsa Prop. 6.1** (`GreenRuzsa61`, a hypothesis). -/
theorem mainTheoremK10_GR (hGR : GreenRuzsa61) : MainTheoremK 10 (1 / 10 + 135 / 10 ^ 8) :=
  mainTheoremK_mono (mainTheoremK10_gamma hGR) (by have := G10c_ge; push_cast; linarith)


/-! ## 11 colours -/

/-- `G_11`. -/
noncomputable def G11c : ℝ := min (min (PiL L40 / 16) (SigL L40 * cG11)) (1 / 100000)

theorem G11c_ge : (8301 : ℝ) / 8000000000 ≤ G11c := by
  have h1 := SigL_L40_ge
  have h2 := PiL_L40_ge
  unfold G11c cG11
  rw [le_min_iff, le_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- **`θ_11 ≥ 1/11 + (49/50) G_11 − 2·10⁻¹⁰`, given Green–Ruzsa.** -/
theorem mainTheoremK11_gamma (hGR : GreenRuzsa61) :
    MainTheoremK 11 (1 / ((11 : ℕ) : ℝ) + (G11c * 49 / 50 - 2 / 10 ^ 10)) := by
  have hG := G11c_ge
  have hGc : G11c ≤ 1 / 100000 := min_le_right _ _
  refine mainTheoremK_GKgen (nc := 11) (L := L40) (tf := tF11) (cF := cG11) (mlo := 999 / 11000)
    (by norm_num) (by norm_num [L40]) (by unfold tF11 cW; norm_num) (by norm_num)
    (by unfold cG11; norm_num) (by unfold cG11; norm_num) (by linarith) (min_le_left _ _)
    (by unfold tF11; linarith)
    (fun N _ hP a h0 h1 hm1 hm2 => theoremWG11_L hGR hP a h0 h1 hm1 hm2)
    (fun N _ hP => by
      have := small_err11x hP
      have := er_sub_one_le11x hP
      linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith)

/-- **`θ_11 ≥ 1/11 + 101·10⁻⁸`, given Green–Ruzsa Prop. 6.1** (`GreenRuzsa61`, a hypothesis). -/
theorem mainTheoremK11_GR (hGR : GreenRuzsa61) : MainTheoremK 11 (1 / 11 + 101 / 10 ^ 8) :=
  mainTheoremK_mono (mainTheoremK11_gamma hGR) (by have := G11c_ge; push_cast; linarith)


/-! ## 12 colours -/

/-- `G_12`. -/
noncomputable def G12c : ℝ := min (min (PiL L40 / 16) (SigL L40 * cG12)) (1 / 100000)

theorem G12c_ge : (2767 : ℝ) / 4000000000 ≤ G12c := by
  have h1 := SigL_L40_ge
  have h2 := PiL_L40_ge
  unfold G12c cG12
  rw [le_min_iff, le_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- **`θ_12 ≥ 1/12 + (49/50) G_12 − 2·10⁻¹⁰`, given Green–Ruzsa.** -/
theorem mainTheoremK12_gamma (hGR : GreenRuzsa61) :
    MainTheoremK 12 (1 / ((12 : ℕ) : ℝ) + (G12c * 49 / 50 - 2 / 10 ^ 10)) := by
  have hG := G12c_ge
  have hGc : G12c ≤ 1 / 100000 := min_le_right _ _
  refine mainTheoremK_GKgen (nc := 12) (L := L40) (tf := tF12) (cF := cG12) (mlo := 333 / 4000)
    (by norm_num) (by norm_num [L40]) (by unfold tF12 cW; norm_num) (by norm_num)
    (by unfold cG12; norm_num) (by unfold cG12; norm_num) (by linarith) (min_le_left _ _)
    (by unfold tF12; linarith)
    (fun N _ hP a h0 h1 hm1 hm2 => theoremWG12_L hGR hP a h0 h1 hm1 hm2)
    (fun N _ hP => by
      have := small_err12x hP
      have := er_sub_one_le12x hP
      linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith)

/-- **`θ_12 ≥ 1/12 + 67·10⁻⁸`, given Green–Ruzsa Prop. 6.1** (`GreenRuzsa61`, a hypothesis). -/
theorem mainTheoremK12_GR (hGR : GreenRuzsa61) : MainTheoremK 12 (1 / 12 + 67 / 10 ^ 8) :=
  mainTheoremK_mono (mainTheoremK12_gamma hGR) (by have := G12c_ge; push_cast; linarith)

end RamseyGoldbach
