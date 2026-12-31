module

public import RamseyGoldbach.KGainGen
public import RamseyGoldbach.GammaGBound

@[expose] public section

/-!
# `θ_k > 1/k` for every `k ≥ 4`, given Green–Ruzsa (30 Dec 2026)

* `theoremWGgen`: Theorem W with Green–Ruzsa in a single piece, for any lower density `lo ≤ 1/4`:
  gain `lo³/27648` once `4τ + 3e + V^{1/2} ≤ lo⁴/4608` and `1/L ≤ lo/12`;
* `small_gen`: the error terms at a level `L` with `s3Bound L ≤ δ⁸`;
* `PiL_pow_ge`, `SigL_pow_ge`: `Π(16^j) ≥ 0.005·e^{−j}`, `σ(16^j) ≥ 0.04·e^{−j/2}` (`j ≥ 5`);
* **`thetaK_gt_GR (hGR) (k) (hk : 4 ≤ k) : ∃ γ > 0, MainTheoremK k (1/k + γ)`**.
-/

namespace RamseyGoldbach.Sparse

open Finset RamseyGoldbach RamseyGoldbach.Box

/-- **Theorem W with Green–Ruzsa, one piece, any density.** -/
theorem theoremWGgen (hGR : GreenRuzsa61) {N : ℕ} [NeZero N] {L : ℕ} (hL1 : 1 ≤ L)
    (hP : ∀ p ∈ N.primeFactors, L < p)
    {a : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x)
    {lo c τ e0 v0 : ℝ} (hlo : 0 < lo) (hlo1 : lo ≤ 1 / 4) (hm1 : lo ≤ mean a)
    (hm2 : mean a ≤ 23 / 24) (hτ : 0 ≤ τ) (hc0 : 0 ≤ c) (hc : c ≤ lo ^ 3 / 27648)
    (hLlo : 1 / (L : ℝ) ≤ lo / 12)
    (he : Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ e0)
    (hv : Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ v0)
    (hsmall : 4 * τ + 3 * e0 + v0 ≤ lo ^ 4 / 4608) :
    mean a + c ≤ (#{z : ZMod N | τ ≤ nconv a a z} : ℝ) / N := by
  classical
  have W := chain_bound_pop h0 h1 hτ
  have Ep := epop h0 h1 hτ
  set C := ({z : ZMod N | τ ≤ nconv a a z} : Finset (ZMod N)) with hCdef
  set μ := (C.card : ℝ) / N
  set m := mean a
  set e := Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1)))
  set v := Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2)
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  by_contra hcon
  push Not at hcon
  have hm0 : 0 < m := lt_of_lt_of_le hlo hm1
  have hlo4 : lo ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ hlo.le hm1 4
  have hlo3 : lo ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hlo.le hm1 3
  have hm1' : m ≤ 1 := by linarith
  have hlo2 : lo ^ 4 ≤ lo ^ 2 := by
    have : lo ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg lo]
  have hlm2 : lo ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hlo.le hm1 2
  -- `μ ≥ m/2`
  have hτe : τ + e ≤ m ^ 2 / 2 := by nlinarith
  have hμm : m / 2 ≤ μ := by
    have : m ^ 2 / 2 ≤ m * μ := by linarith
    nlinarith
  have hc48 : c ≤ 1 / 48 := by
    have : lo ^ 3 ≤ 1 / 64 := by
      have := pow_le_pow_left₀ hlo.le hlo1 3; norm_num at this; linarith
    linarith
  have hμ1 : μ < 1 - 1 / 48 := by linarith
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN2 : 2 ≤ N := by
    by_contra h2
    have hN1 : N = 1 := by have := NeZero.ne N; omega
    have hc1 : C.card ≤ 1 := by
      have := card_le_univ C; rw [ZMod.card] at this; omega
    have hμ1' : μ = (C.card : ℝ) := by simp only [μ, hN1, Nat.cast_one, div_one]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h | h
    · rw [h] at hμ1'; norm_num at hμ1'; linarith
    · rw [h] at hμ1'; norm_num at hμ1'; linarith
  have hf : ∀ z, popInd a τ z = if z ∈ C then 1 else 0 := fun z => by
    simp only [popInd, C, mem_filter, mem_univ, true_and]
  set θ := μ / 3
  have hL6 : 1 / (L : ℝ) ≤ μ / 6 := by linarith
  have hP := chainP_ge hGR hL1 hP hN2 C (popInd a τ) hf (θ := θ) (by simp only [θ]; linarith)
    (by simp only [θ]; linarith)
  set P := mean3 (chainW (popInd a τ) (fun z => 1 - popInd a τ z))
  -- `P ≥ μ³/288`
  have hμ0 : 0 < μ := by linarith
  have hθ1 : μ / 6 ≤ θ - 1 / L := by simp only [θ]; linarith
  have hmin : μ / 48 ≤ min (1 - μ) (μ - 1 / L - θ) := by
    refine le_min (by linarith) ?_
    simp only [θ]; linarith
  have hP288 : μ ^ 3 / 288 ≤ P := by
    have h1' : μ * (μ / 6) * (μ / 48) ≤ μ * (θ - 1 / L) * min (1 - μ) (μ - 1 / L - θ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hθ1 hμ0.le) hmin (by positivity)
      exact mul_nonneg hμ0.le (by linarith)
    have : μ * (μ / 6) * (μ / 48) = μ ^ 3 / 288 := by ring
    linarith
  have hμ3 : m ^ 3 / 8 ≤ μ ^ 3 := by
    have := pow_le_pow_left₀ (by linarith) hμm 3
    nlinarith
  have hLHS : m ^ 4 / 2304 ≤ m * P := by
    have : m ^ 3 / 2304 ≤ P := by linarith
    nlinarith
  -- the right side
  have hmc : m * μ - m ^ 2 ≤ m * c := by nlinarith
  have hk : 1 + m + m ^ 2 ≤ 3 := by nlinarith
  have hR1 : (1 + m + m ^ 2) * (m * μ - m ^ 2 + τ + e) ≤ 3 * (m * c + τ + e) := by
    rcases le_or_gt 0 (m * μ - m ^ 2 + τ + e) with hpos | hneg
    · calc _ ≤ 3 * (m * μ - m ^ 2 + τ + e) := mul_le_mul_of_nonneg_right hk hpos
        _ ≤ _ := by linarith
    · have : (1 + m + m ^ 2) * (m * μ - m ^ 2 + τ + e) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      have : 0 ≤ 3 * (m * c + τ + e) := by positivity
      linarith
  have hR2 : m ^ 2 * τ ≤ τ := by nlinarith
  have h3mc : 3 * (m * c) ≤ m ^ 4 / 9216 := by
    have : 3 * (m * c) ≤ 3 * (m * (lo ^ 3 / 27648)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hm0.le) (by norm_num)
    have : m * lo ^ 3 ≤ m * m ^ 3 := mul_le_mul_of_nonneg_left hlo3 hm0.le
    have e1 : 3 * (m * (lo ^ 3 / 27648)) = m * lo ^ 3 / 9216 := by ring
    have e2 : m * m ^ 3 = m ^ 4 := by ring
    linarith
  have hW' : m * P ≤ 3 * (m * c) + 4 * τ + 3 * e + v := by
    have : m * P ≤ (1 + m + m ^ 2) * (m * μ - m ^ 2 + τ + e) + m ^ 2 * τ + v := W
    linarith
  have hm4 : 0 < m ^ 4 := by positivity
  linarith

/-! ## Error terms at a general level -/

theorem s3Bound_le_inv_sq {L : ℕ} (hL : 1 ≤ L) : s3Bound L ≤ 4 / (L : ℝ) ^ 2 := by
  unfold s3Bound
  set k : ℕ := (L + 1) / 2 with hk
  have hk1 : 1 ≤ k := by omega
  have hk2 : L ≤ 2 * k := by omega
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2r : (L : ℝ) ≤ 2 * k := by exact_mod_cast hk2
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h3 : 1 / (k : ℝ) ^ 3 ≤ 1 / (k : ℝ) ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hsq : (L : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  have h4 : 1 / (k : ℝ) ^ 2 ≤ 4 / (L : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h5 : 1 / (2 * (k : ℝ) ^ 2) = (1 / 2) * (1 / (k : ℝ) ^ 2) := by ring
  rw [h5]
  have h0 : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem s3_small_gen {L : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hs : s3Bound L ≤ δ ^ 8) :
    s3Bound L ≤ 1 / 256 := by
  have : δ ^ 8 ≤ (1 / 2) ^ 8 := pow_le_pow_left₀ hδ0 hδ1 8
  norm_num at this; linarith

section smallGen

variable {N : ℕ} [NeZero N] {L : ℕ} (hL : 2 ≤ L) (hP : ∀ p ∈ N.primeFactors, L < p)
  {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hs : s3Bound L ≤ δ ^ 8)
include hL hP hδ0 hδ1 hs

theorem er_sub_one_gen : energyRatio N - 1 ≤ 2 * δ ^ 8 := by
  have h := energyRatio_le_exp_s3Bound (L := L) hL (NeZero.ne N) hP
  have hs0 : 0 ≤ s3Bound L := by unfold s3Bound; positivity
  have h256 := s3_small_gen hδ0 hδ1 hs
  have := exp_le_one_add_two_mul hs0 (by linarith)
  linarith

theorem er_mul_gen : energyRatio N * (energyRatio N - 1) ≤ 4 * δ ^ 8 := by
  have h1 := er_sub_one_gen hL hP hδ0 hδ1 hs
  have h0 := energyRatio_ge_one (N := N)
  have hd : δ ^ 8 ≤ 1 / 256 := by
    have : δ ^ 8 ≤ (1 / 2) ^ 8 := pow_le_pow_left₀ hδ0 hδ1 8
    norm_num at this; linarith
  have hd0 : 0 ≤ δ ^ 8 := by positivity
  nlinarith

theorem small_he_gen :
    Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 2 * δ ^ 2 := by
  apply sqrt_le_of_le_sq (by positivity)
  apply sqrt_le_of_le_sq (by positivity)
  have := er_mul_gen hL hP hδ0 hδ1 hs
  have hd0 : 0 ≤ δ ^ 8 := by positivity
  have e : ((2 * δ ^ 2) ^ 2) ^ 2 = 16 * δ ^ 8 := by ring
  rw [e]; linarith

theorem small_hv_gen (a : ZMod N → ℝ) (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x) :
    Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 5 * δ ^ 2 := by
  have hV := lemmaV_explicit (L := L) hL hP h0 h1
  have hs0 : 0 ≤ s3Bound L := by unfold s3Bound; positivity
  have h256 := s3_small_gen hδ0 hδ1 hs
  have hm0 : 0 ≤ mean a := by
    unfold mean; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => h0 x)
  have hm1 : mean a ≤ 1 := by
    have : mean a ≤ mean (nu N) := by
      unfold mean
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h1 x) (by positivity)
    rwa [mean_nu] at this
  have e4 := exp_le_one_add_two_mul (x := 4 * s3Bound L) (by positivity) (by linarith)
  have e1 := exp_le_one_add_two_mul hs0 (by linarith)
  have e26 := exp_le_one_add_two_mul (x := 26 * s3Bound L) (by positivity) (by linarith)
  have hd4 : δ ^ 8 ≤ δ ^ 4 := by
    have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0 (by linarith)
    have e : δ ^ 8 = δ ^ 4 * δ ^ 4 := by ring
    rw [e]; exact mul_le_of_le_one_right (by positivity) this
  have hsq : Real.sqrt (Real.exp (s3Bound L) * (Real.exp (26 * s3Bound L) - 1)) ≤
      11 * δ ^ 4 := by
    apply sqrt_le_of_le_sq (by positivity)
    have : 0 ≤ Real.exp (26 * s3Bound L) - 1 := by
      have := Real.add_one_le_exp (26 * s3Bound L); nlinarith
    calc _ ≤ (1 + 2 * s3Bound L) * (2 * (26 * s3Bound L)) := by
          apply mul_le_mul e1 (by linarith) this (by positivity)
      _ ≤ 2 * (52 * δ ^ 8) := by
          apply mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ ≤ (11 * δ ^ 4) ^ 2 := by
          have e : (11 * δ ^ 4) ^ 2 = 121 * δ ^ 8 := by ring
          rw [e]; have : 0 ≤ δ ^ 8 := by positivity
          linarith
  have hfirst : mean a ^ 2 * (Real.exp (4 * s3Bound L) - 1) ≤ 8 * δ ^ 8 := by
    have h2 : mean a ^ 2 ≤ 1 := by nlinarith
    have h3 : 0 ≤ Real.exp (4 * s3Bound L) - 1 := by
      have := Real.add_one_le_exp (4 * s3Bound L); nlinarith
    have h4 : Real.exp (4 * s3Bound L) - 1 ≤ 8 * δ ^ 8 := by linarith
    calc _ ≤ 1 * (8 * δ ^ 8) := mul_le_mul h2 h4 h3 (by norm_num)
      _ = _ := by ring
  apply sqrt_le_of_le_sq (by positivity)
  have e : (5 * δ ^ 2) ^ 2 = 25 * δ ^ 4 := by ring
  rw [e]
  linarith

theorem small_err_gen :
    Real.sqrt (energyRatio N - 1) + (energyRatio N - 1) + e6 N ≤ 140 * δ ^ 4 := by
  have h1 := er_sub_one_gen hL hP hδ0 hδ1 hs
  have h2 := er_mul_gen hL hP hδ0 hδ1 hs
  have h0 := energyRatio_ge_one (N := N)
  have hd4 : δ ^ 8 ≤ δ ^ 4 := by
    have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0 (by linarith)
    have e : δ ^ 8 = δ ^ 4 * δ ^ 4 := by ring
    rw [e]; exact mul_le_of_le_one_right (by positivity) this
  have hq : (2 * δ ^ 4) ^ 2 = 4 * δ ^ 8 := by ring
  have s1 : Real.sqrt (energyRatio N - 1) ≤ 2 * δ ^ 4 :=
    sqrt_le_of_le_sq (by positivity) (by rw [hq]; linarith [pow_nonneg hδ0 8])
  have s2 : Real.sqrt (energyRatio N * (energyRatio N - 1)) ≤ 2 * δ ^ 4 :=
    sqrt_le_of_le_sq (by positivity) (by rw [hq]; linarith)
  unfold e6
  linarith

end smallGen

/-- **Theorem W with Green–Ruzsa at a general level.** -/
theorem theoremWG_lev (hGR : GreenRuzsa61) {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) (hs : s3Bound L ≤ δ ^ 8) {lo c τ : ℝ} (hlo : 0 < lo) (hlo1 : lo ≤ 1 / 4)
    (hτ : 0 ≤ τ) (hc0 : 0 ≤ c) (hc : c ≤ lo ^ 3 / 27648) (hLlo : 1 / (L : ℝ) ≤ lo / 12)
    (hsmall : 4 * τ + 11 * δ ^ 2 ≤ lo ^ 4 / 4608) :
    ∀ (N : ℕ) [NeZero N], (∀ p ∈ N.primeFactors, L < p) → ∀ a : ZMod N → ℝ,
      (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) → lo ≤ mean a → mean a ≤ 23 / 24 →
      mean a + c ≤ (#{z : ZMod N | τ ≤ nconv a a z} : ℝ) / N := by
  intro N _ hP a h0 h1 hm1 hm2
  exact theoremWGgen hGR (by omega) hP h0 h1 hlo hlo1 hm1 hm2 hτ hc0 hc hLlo
    (small_he_gen hL hP hδ0 hδ1 hs) (small_hv_gen hL hP hδ0 hδ1 hs a h0 h1) (by linarith)

end RamseyGoldbach.Sparse

namespace RamseyGoldbach

open Finset Sparse

/-! ## `Π` and `σ` at `L = 16^j` -/

/-- Dyadic decomposition of a sum over the primes in `(2^k₀, L]`, `L ≤ 2^K`. -/
theorem tail_sum_lePow {L k₀ K : ℕ} (hK : 1 ≤ K) (hL : L ≤ 2 ^ K) (hk₀ : 1 ≤ k₀) {a c : ℝ}
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hblock : ∀ k, k₀ ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ))) :
    ∑ l ∈ (Ioc (2 ^ k₀) L).filter Nat.Prime, a / ((l : ℝ) - a) ≤
      c * ∑ k ∈ (Icc k₀ (K - 1) : Finset ℕ), 1 / (k : ℝ) := by
  have h2k : 2 ≤ 2 ^ k₀ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀
  set S := (Ioc (2 ^ k₀) L).filter Nat.Prime
  have hmaps : ∀ p ∈ S, Nat.log 2 (p - 1) ∈ (Icc k₀ (K - 1) : Finset ℕ) := fun p hp => by
    rw [mem_filter, mem_Ioc] at hp
    rw [mem_Icc]
    constructor
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    · have h1 : p - 1 < 2 ^ K := lt_of_lt_of_le (by omega) hL
      have := Nat.log_lt_of_lt_pow (by omega) h1
      omega
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  calc _ ≤ ∑ k ∈ (Icc k₀ (K - 1) : Finset ℕ), ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) := by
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
    _ ≤ ∑ k ∈ (Icc k₀ (K - 1) : Finset ℕ), c * (1 / (k : ℝ)) :=
        sum_le_sum fun k hk => hblock k (mem_Icc.mp hk).1

theorem harmonic_crude (K : ℕ) : ∑ k ∈ Icc (17 : ℕ) (K - 1), (1 : ℝ) / (k : ℝ) ≤ K / 17 := by
  have h1 : ∀ k ∈ Icc (17 : ℕ) (K - 1), (1 : ℝ) / (k : ℝ) ≤ 1 / 17 := fun k hk => by
    rw [mem_Icc] at hk
    have : (17 : ℝ) ≤ k := by exact_mod_cast hk.1
    exact one_div_le_one_div_of_le (by norm_num) this
  have h2 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc] at h2
  have h3 : ((K - 1 + 1 - 17 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : K - 1 + 1 - 17 ≤ K)
  have : ((K - 1 + 1 - 17 : ℕ) : ℝ) * (1 / 17) ≤ K / 17 := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right h3 (by norm_num)
  linarith

/-- The tail product at `L = 2^K`: `∏_{2¹⁷ < l ≤ 2^K prime} (1 − a/l) ≥ exp(−c K/17)`. -/
theorem tail_prod_gePow {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hblock : ∀ k : ℕ, 17 ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ)))
    (hc : 0 ≤ c) {K : ℕ} (hK : 1 ≤ K) :
    Real.exp (-(c * (K / 17))) ≤
      ∏ l ∈ (Ioc (2 ^ 17) (2 ^ K)).filter Nat.Prime, (1 - a / (l : ℝ)) := by
  have hs := tail_sum_lePow (L := 2 ^ K) (k₀ := 17) hK le_rfl (by norm_num) ha0 ha2 hblock
  have hh := mul_le_mul_of_nonneg_left (harmonic_crude K) hc
  calc Real.exp (-(c * (K / 17)))
      ≤ Real.exp (-(∑ l ∈ (Ioc (2 ^ 17) (2 ^ K)).filter Nat.Prime, a / ((l : ℝ) - a))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
        rw [← sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) fun l hl => ?_
        rw [mem_filter, mem_Ioc] at hl
        have h17 : 131073 ≤ l := by have := hl.1.1; norm_num at this; omega
        have h17' : (131073 : ℝ) ≤ l := by exact_mod_cast h17
        exact one_sub_ge_exp_gen ha0 (by linarith)

theorem sixteen_pow (j : ℕ) : (16 : ℕ) ^ j = 2 ^ (4 * j) := by
  rw [pow_mul]; norm_num

/-- `Π(16^j) ≥ 0.005·e^{−j}` for `j ≥ 5`. -/
theorem PiL_pow_ge {j : ℕ} (hj : 5 ≤ j) : 5 / 1000 * Real.exp (-(j : ℝ)) ≤ PiL (16 ^ j) := by
  have hK : 2 ^ 17 ≤ 2 ^ (4 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [sixteen_pow]
  obtain ⟨hU, hD⟩ := primes_split (2 ^ (4 * j)) hK
  unfold PiL
  rw [hU, prod_union hD]
  have h1 : (599237 : ℝ) / 100000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 2 / (l : ℝ)) := PP_two_ge
  have h2 := tail_prod_gePow (a := 2) (c := 40001 / 10000) (by norm_num) (by norm_num)
    block_two (by norm_num) (K := 4 * j) (by omega)
  have h3 : Real.exp (-(j : ℝ)) ≤ Real.exp (-(40001 / 10000 * (((4 * j : ℕ) : ℝ) / 17))) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  have h5 := h3.trans h2
  have hE := Real.exp_pos (-(j : ℝ))
  calc 5 / 1000 * Real.exp (-(j : ℝ)) ≤ 599237 / 100000000 * Real.exp (-(j : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hE.le
    _ ≤ _ := mul_le_mul h1 h5 hE.le (le_trans (by norm_num) h1)

/-- `σ(16^j) ≥ 0.04·e^{−j/2}` for `j ≥ 5`. -/
theorem SigL_pow_ge {j : ℕ} (hj : 5 ≤ j) : 4 / 100 * Real.exp (-(j : ℝ) / 2) ≤ SigL (16 ^ j) := by
  have hK : 2 ^ 17 ≤ 2 ^ (4 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [sixteen_pow]
  obtain ⟨hU, hD⟩ := primes_split (2 ^ (4 * j)) hK
  unfold SigL
  rw [hU, prod_union hD]
  have h1 : (952739 : ℝ) / 10000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 1 / (l : ℝ)) := PP_one_ge
  have h2 := tail_prod_gePow (a := 1) (c := 2) (by norm_num) (by norm_num)
    (fun k hk => block_one k (by omega)) (by norm_num) (K := 4 * j) (by omega)
  have h3 : Real.exp (-(j : ℝ) / 2) ≤ Real.exp (-(2 * (((4 * j : ℕ) : ℝ) / 17))) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  have h5 := h3.trans h2
  have hE := Real.exp_pos (-(j : ℝ) / 2)
  have h6 := mul_le_mul h1 h5 hE.le (le_trans (by norm_num) h1)
  calc 4 / 100 * Real.exp (-(j : ℝ) / 2) ≤ 1 / 2 * (952739 / 10000000 * Real.exp (-(j : ℝ) / 2)) := by
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)

theorem exp_neg_half_ge (j : ℕ) : (1 / 2 : ℝ) ^ j ≤ Real.exp (-(j : ℝ) / 2) := by
  have h : Real.exp (-(j : ℝ) / 2) = Real.exp (-1 / 2) ^ j := by
    rw [← Real.exp_nsmul, nsmul_eq_mul]; ring_nf
  rw [h]
  apply pow_le_pow_left₀ (by norm_num)
  have := Real.add_one_le_exp (-1 / 2 : ℝ)
  linarith

theorem exp_neg_ge (j : ℕ) : (1 / 4 : ℝ) ^ j ≤ Real.exp (-(j : ℝ)) := by
  have h : Real.exp (-(j : ℝ)) = Real.exp (-(j : ℝ) / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; ring_nf
  rw [h, show (1 / 4 : ℝ) ^ j = ((1 / 2 : ℝ) ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  exact pow_le_pow_left₀ (by positivity) (exp_neg_half_ge j) 2

set_option maxHeartbeats 2000000 in
/-- **`θ_k > 1/k` for every `k ≥ 4`, given Green–Ruzsa Prop. 6.1.** -/
theorem thetaK_gt_GR (hGR : GreenRuzsa61) (k : ℕ) (hk : 4 ≤ k) :
    ∃ γ : ℝ, 0 < γ ∧ MainTheoremK k (1 / k + γ) := by
  have : NeZero k := ⟨by omega⟩
  have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk
  set lo : ℝ := 999 / (1000 * k) with hlodef
  have hlo : 0 < lo := by positivity
  have hlo1 : lo ≤ 1 / 4 := by
    rw [hlodef, div_le_iff₀ (by positivity)]; nlinarith
  have hlok : lo * k ≤ 999 / 1000 := by
    rw [hlodef]; field_simp; linarith
  set c : ℝ := lo ^ 3 / 27648 with hcdef
  set τ : ℝ := lo ^ 4 / 36864 with hτdef
  have hc0 : 0 < c := by positivity
  have hτ0 : 0 < τ := by positivity
  have hlo4 : lo ^ 4 ≤ 1 := by
    have := pow_le_pow_left₀ hlo.le hlo1 4; norm_num at this; linarith
  set M : ℝ := 405504 / lo ^ 4 + 12 / lo + 8000000 + 60000 / c + 50 / τ with hMdef
  have hM1 : 0 ≤ 405504 / lo ^ 4 := by positivity
  have hM2 : 0 ≤ 12 / lo := by positivity
  have hM4 : 0 ≤ 60000 / c := by positivity
  have hM5 : 0 ≤ 50 / τ := by positivity
  set j : ℕ := ⌈M⌉₊ + 5 with hjdef
  set t : ℝ := (2 : ℝ) ^ j with htdef
  have hj5 : 5 ≤ j := by omega
  have htj : (j : ℝ) ≤ t := by
    have : j < 2 ^ j := Nat.lt_two_pow_self
    rw [htdef]; exact_mod_cast this.le
  have hMt : M ≤ t := by
    have : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have : (⌈M⌉₊ : ℝ) ≤ j := by rw [hjdef]; push_cast; linarith
    linarith
  have ht0 : 0 < t := by positivity
  have ht1 : 1 ≤ t := by linarith
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have ht3 : t ≤ t ^ 3 := by nlinarith
  have ht4 : t ≤ t ^ 4 := by nlinarith
  -- the level
  set L : ℕ := 16 ^ j with hLdef
  have hLt : ((L : ℕ) : ℝ) = t ^ 4 := by
    rw [hLdef, htdef]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hL2 : 2 < L := by
    have : 16 ≤ 16 ^ j := Nat.le_self_pow (by omega) 16
    omega
  set δ : ℝ := 2 / t with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_iff₀ ht0]; linarith
  have hs : s3Bound L ≤ δ ^ 8 := by
    have h := s3Bound_le_inv_sq (L := L) (by omega)
    rw [hLt] at h
    have e : δ ^ 8 = 256 / (t ^ 4) ^ 2 := by rw [hδdef]; field_simp; ring
    rw [e]
    have : 4 / (t ^ 4) ^ 2 ≤ 256 / (t ^ 4) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hLlo : 1 / (L : ℝ) ≤ lo / 12 := by
    rw [hLt, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 12 / lo ≤ t ^ 4 := by linarith
    rw [div_le_iff₀ hlo] at this; linarith
  have hsmall : 4 * τ + 11 * δ ^ 2 ≤ lo ^ 4 / 4608 := by
    have h1 : 405504 / lo ^ 4 ≤ t ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have e : δ ^ 2 = 4 / t ^ 2 := by rw [hδdef]; field_simp; ring
    rw [e, hτdef]
    have : 11 * (4 / t ^ 2) ≤ lo ^ 4 / 9216 := by
      rw [show 11 * (4 / t ^ 2) = 44 / t ^ 2 by ring, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hWG := Sparse.theoremWG_lev hGR (L := L) (by omega) hδ0 hδ1 hs hlo hlo1 hτ0.le hc0.le le_rfl
    hLlo hsmall
  have herr : ∀ (N : ℕ) [NeZero N], (∀ p ∈ N.primeFactors, L < p) →
      Real.sqrt (energyRatio N - 1) + (energyRatio N - 1) + Box.e6 N ≤ 140 * δ ^ 4 :=
    fun N _ hP => Sparse.small_err_gen (by omega) hP hδ0 hδ1 hs
  -- the gain
  set G : ℝ := min (min (PiL L / 16) (SigL L * c)) (50 * τ) with hGdef
  have hPi : 5 / 1000 / t ^ 2 ≤ PiL L := by
    have h := PiL_pow_ge hj5
    have h4 := exp_neg_ge j
    have e : (1 / 4 : ℝ) ^ j = 1 / t ^ 2 := by
      rw [htdef, ← pow_mul, mul_comm, pow_mul, one_div_pow]; norm_num
    rw [e] at h4
    calc 5 / 1000 / t ^ 2 = 5 / 1000 * (1 / t ^ 2) := by ring
      _ ≤ 5 / 1000 * Real.exp (-(j : ℝ)) := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ ≤ _ := h
  have hSig : 4 / 100 / t ≤ SigL L := by
    have h := SigL_pow_ge hj5
    have h2 := exp_neg_half_ge j
    have e : (1 / 2 : ℝ) ^ j = 1 / t := by rw [htdef, one_div_pow]
    rw [e] at h2
    calc 4 / 100 / t = 4 / 100 * (1 / t) := by ring
      _ ≤ 4 / 100 * Real.exp (-(j : ℝ) / 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ _ := h
  have hd4 : 140 * δ ^ 4 = 2240 / t ^ 4 := by rw [hδdef]; field_simp; ring
  have hA : 2240 / t ^ 4 < 49 / 50 * (5 / 1000 / t ^ 2 / 16) := by
    have h1 : 8000000 ≤ t ^ 2 := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have e : 49 / 50 * (5 / 1000 / t ^ 2 / 16) * t ^ 4 = 49 / 160000 * t ^ 2 := by
      field_simp; ring
    rw [e]; linarith
  have hB : 2240 / t ^ 4 < 49 / 50 * (4 / 100 / t * c) := by
    have h1 : 60000 / c ≤ t ^ 3 := by linarith
    rw [div_le_iff₀ hc0] at h1
    rw [div_lt_iff₀ (by positivity)]
    have e : 49 / 50 * (4 / 100 / t * c) * t ^ 4 = 49 / 1250 * (t ^ 3 * c) := by
      field_simp; ring
    rw [e]; linarith
  have hC : 2240 / t ^ 4 < 49 / 50 * (50 * τ) := by
    have h1 : 50 / τ ≤ t ^ 4 := by linarith
    rw [div_le_iff₀ hτ0] at h1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hGpos : 2240 / t ^ 4 < 49 / 50 * G := by
    rw [hGdef]
    rcases min_cases (min (PiL L / 16) (SigL L * c)) (50 * τ) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · rcases min_cases (PiL L / 16) (SigL L * c) with ⟨hm', -⟩ | ⟨hm', -⟩ <;> rw [hm']
      · have : 5 / 1000 / t ^ 2 / 16 ≤ PiL L / 16 := div_le_div_of_nonneg_right hPi (by norm_num)
        linarith
      · have : 4 / 100 / t * c ≤ SigL L * c := mul_le_mul_of_nonneg_right hSig hc0.le
        linarith
    · exact hC
  have hG0 : 0 < G := by
    have : 0 < 2240 / t ^ 4 := by positivity
    linarith
  have hGτ : G ≤ 50 * τ := min_le_right _ _
  have hτsmall : τ ≤ 1 / 36864 := by rw [hτdef]; exact div_le_div_of_nonneg_right hlo4 (by norm_num)
  have hγ : 0 < G * 49 / 50 - 140 * δ ^ 4 := by rw [hd4]; linarith
  refine ⟨G * 49 / 50 - 140 * δ ^ 4, hγ, ?_⟩
  have hk1 : 1 / (k : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hkr
  exact mainTheoremK_GKgen (nc := k) (L := L) (tf := τ) (cF := c) (mlo := lo) (G := G)
    (η0 := 140 * δ ^ 4) hk hL2 (by unfold cW; linarith) hlok hc0.le
    (by rw [hcdef]; have := pow_le_one₀ hlo.le (by linarith : lo ≤ 1) (n := 3); linarith)
    hG0 (min_le_left _ _) (by linarith) hWG herr
    (by have : 0 < 1 / (k : ℝ) := by positivity
        linarith) (by have := pow_nonneg hδ0 4; linarith) (by linarith)

/-- `MainTheoremK k θ` gives the union form at `θ` (as `thetaK_ge`). -/
theorem lowerEvenDensity_of_mainTheoremK {k : ℕ} {θ : ℝ} (hM : MainTheoremK k θ)
    (col : PrimeColouring k) : LowerEvenDensityGe (monoSums col) θ := by
  intro ε hε
  set δ' := min (ε / 2) (3 / 100) with hδ'
  have hδ'pos : 0 < δ' := lt_min (by linarith) (by norm_num)
  obtain ⟨c, hc, Z₀, hZ₀⟩ := hM δ' hδ'pos (min_le_right _ _)
  refine ⟨max Z₀ (Nat.ceil (8 / ε)), fun Z hZ => ?_⟩
  have h1 := hZ₀ col Z (le_of_max_le_left hZ)
  have h2 := evenCount_monoSums_geK col c hc Z
  have hZε : 8 / ε ≤ (Z : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hZ)
  have hεZ : 8 ≤ ε * Z := by rw [div_le_iff₀ hε] at hZε; linarith
  have hd : δ' ≤ ε / 2 := min_le_left _ _
  have hZ0 : (0 : ℝ) ≤ Z := by positivity
  nlinarith

/-- **Union form: for every `k ≥ 4` there is `γ > 0` such that every `k`-colouring of the primes has
`⋃ᵢ (Cᵢ + Cᵢ)` of lower even density `≥ 1/k + γ`**, given Green–Ruzsa Prop. 6.1. -/
theorem thetaK_gt_union_GR (hGR : GreenRuzsa61) (k : ℕ) (hk : 4 ≤ k) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ col : PrimeColouring k, LowerEvenDensityGe (monoSums col) (1 / k + γ) := by
  obtain ⟨γ, hγ, hM⟩ := thetaK_gt_GR hGR k hk
  exact ⟨γ, hγ, fun col => lowerEvenDensity_of_mainTheoremK hM col⟩

end RamseyGoldbach
