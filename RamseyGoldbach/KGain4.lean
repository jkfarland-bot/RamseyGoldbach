module

public import RamseyGoldbach.GammaGBound
public import RamseyGoldbach.KGainLocal
public import RamseyGoldbach.TheoremWG4

@[expose] public section

/-!
# Four colours: Proposition 3.6 with a gain over `1/4`, given Green–Ruzsa (30 Dec 2026)

* `prop36GK4 (hGR : GreenRuzsa61)`: Prop 3.6 for 4-colourings with share `1/4 + gammaK4`,
  `gammaK4 = (49/50) min (Π(L₄)/16) (σ(L₄)/500) − 3·10⁻⁷`, `L₄ = 2²⁸`
  (`rcoreGK` with the fibre theorem `theoremWG4_L4`, smooth/rough split at `L₄`);
* `hcore_GK4`: the prime-free core at `Q = W_L k₀` (copy of `TR.hcore_K`);
* `SigL_L4_ge`, `PiL_L4_ge`, `gammaK4_ge`: certified `σ(L₄) ≥ 0.017143`, `Π(L₄) ≥ 0.0007752`,
  **`gammaK4 ≥ 3.33·10⁻⁵`** (exact sieved products to `2¹⁷`, Chebyshev blocks `k = 17, …, 27`).
-/

namespace RamseyGoldbach

open Finset Box Sparse

/-! ## The constants -/

/-- `G₄ = min (Π(L₄)/16) (σ(L₄) cG4)`. -/
noncomputable def G0K4 : ℝ := min (PiL L4 / 16) (SigL L4 * cG4)

/-- `γ₄ = (49/50) G₄ − 3·10⁻⁷`. -/
noncomputable def gammaK4 : ℝ := G0K4 * 49 / 50 - 3 / 10000000

noncomputable def eps0K4 : ℝ := G0K4 / 200200

noncomputable def KpK4 : ℝ := G0K4 / 100

theorem G0K4_nonneg : 0 ≤ G0K4 := by
  unfold G0K4 cG4
  have := PiL_nonneg L4
  have := SigL_nonneg' L4
  refine le_min (by positivity) (by positivity)

theorem G0K4_le : G0K4 ≤ 1 / 1000 := by
  unfold G0K4 cG4
  refine le_trans (min_le_right _ _) ?_
  have := SigL_le_half' L4
  nlinarith

theorem gainK4_arith {G m t s d e : ℝ} (_hG : 0 ≤ G) (hm : G ≤ m)
    (ht : t ≤ G / 100) (hse : s + e ≤ 2 / 10 ^ 7) (hd : d ≤ 7 / 10 ^ 18) :
    1 / 4 + (G * 49 / 50 - 3 / 10000000) ≤ 1 / 4 + m - 2002 * (G / 200200) - t - s - d - e := by
  nlinarith

end RamseyGoldbach

namespace RamseyGoldbach.KCol

open Finset Box Sparse

/-- **Proposition 3.6 for four colours with a gain** (`T^{pop-rob}`, share `1/4 + gammaK4`), given
Green–Ruzsa. `Q = W·Q₂`, `4 ∣ W ≤ D`, the primes of `W` at most `L₄`, those of `Q₂` above `L₄`. -/
theorem prop36GK4 (hGR : GreenRuzsa61) :
    ∀ Q W Q₂ D : ℕ, ∀ _ : NeZero Q, W * Q₂ = Q → W.Coprime Q₂ → 4 ∣ W → W ≤ D →
    (∀ p ∈ W.primeFactors, p ≤ L4) → (∀ p ∈ Q₂.primeFactors, L4 < p) →
    ∀ (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin 4), (∀ u ∈ Γ, IsUnit u) →
      (1 - eps0K4) * (Nat.totient Q : ℝ) ≤ Γ.card →
      (1 / 4 + gammaK4) * ((evenClasses Q).card : ℝ) ≤
        (#{c ∈ evenClasses Q | KpK4 / D * rQ c ≤ TR.monoCountK Γ g c} : ℕ) := by
  classical
  intro Q W Q₂ D _ hWQ hcop h4 hWD hWp hQp Γ g hΓ hcard
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have hQ0 : Q₂ ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have : NeZero W := ⟨hW0⟩
  have : NeZero Q₂ := ⟨hQ0⟩
  have h2Q : ¬ 2 ∣ Q₂ := fun h => by
    have := hQp 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hQ0⟩)
    norm_num [L4] at this
  have hc2 : Nat.Coprime 2 Q₂ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2Q
  have h2M : 2 ∣ Q := hWQ ▸ dvd_mul_of_dvd_left (dvd_trans (by norm_num) h4) Q₂
  obtain ⟨S, hk, hpp⟩ := lemmaM W h4
  have hppL : PiL L4 ≤ S.pp := hpp ▸ PiL_le_ppL hWp
  have hP0 := PiL_nonneg L4
  have e : ZMod Q ≃+* ZMod W × ZMod Q₂ :=
    (ZMod.ringEquivCongr hWQ.symm).trans (ZMod.chineseRemainder hcop)
  have hD : (0 : ℝ) < D := by
    have : 4 ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) h4
    exact_mod_cast (show 0 < D by omega)
  have hWDr : (W : ℝ) ≤ D := by exact_mod_cast hWD
  have hG0 := G0K4_nonneg
  have hG1 := G0K4_le
  have hσ := SigL_le_sigmaL h4 hWp
  have hK0 : 0 ≤ KpK4 := by unfold KpK4; linarith
  set τ := KpK4 / D with hτdef
  have hτ : 0 ≤ τ := by positivity
  have hτW : τ * Fintype.card (ZMod W) ≤ KpK4 := by
    rw [ZMod.card, hτdef, div_mul_eq_mul_div, div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left hWDr hK0
  have h2τ : 2 * τ * Fintype.card (ZMod W) ≤ tF4 := by
    have : KpK4 ≤ 1 / 100000 := by unfold KpK4; linarith
    unfold tF4; linarith
  have hε0 : 0 ≤ eps0K4 := by unfold eps0K4; linarith
  have hβ := sum_betaF_leK e Γ hΓ hcop hWQ hcard
  have hcore := rcoreGK S (colOfK e g) (delOfK e Γ) (nc := 4) (by norm_num)
    (tf := tF4) (cF := cG4) (mlo := 999 / 4000) (by unfold tF4 cW; norm_num) (by norm_num)
    (by unfold cG4; norm_num) (by unfold cG4; norm_num) hk (le_trans hP0 hppL)
    (fun a h0 h1 hm1 hm2 => theoremWG4_L4 hGR hQp a h0 h1 hm1 hm2) hτ h2τ hε0 hβ
  have herr := small_err4 hQp (N := Q₂)
  have hδ := er_sub_one_le4 hQp (N := Q₂)
  have hE : ∀ c : ZMod Q, c ∈ evenClasses Q ↔ (e c).1 ∈ evensF (ZMod W) := fun c => by
    have : c ∈ evenClasses Q ↔ Even c.val := by simp [evenClasses]
    rw [this, even_val_iff h2M, mem_evensF_map e, evensF_prod, mem_product, evensF_odd' hc2]
    simp
  have hcardE : ((evenClasses Q).card : ℝ) = (evensF (ZMod W)).card * Q₂ := by
    have : evenClasses Q = evensF (ZMod Q) := by
      ext c; rw [← even_val_iff h2M]; simp [evenClasses]
    rw [this, card_evensF_map e, evensF_prod, card_product, evensF_odd' hc2, card_univ,
      ZMod.card]
    push_cast; ring
  have hφ : (0 : ℝ) < (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 := by
    have := totient_pos' (N := Q₂)
    have : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero hQ0
    positivity
  have hpop : ∀ c : ZMod Q, (e c).2 ∈ popSetK (colOfK e g) (delOfK e Γ) τ (e c).1 →
      τ * rQ c ≤ TR.monoCountK Γ g c := fun c hc => by
    simp only [popSetK, mem_filter, mem_univ, true_and] at hc
    rw [sigmaF_eqK e Γ hΓ g c, nconv_nu] at hc
    rw [rQ_eqK e c]
    have : (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 * (τ * (rRK (e c).1 *
        unitPairs (ZMod Q₂) (e c).2)) ≤ (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 * TR.monoCountK Γ g c := by
      linarith
    exact le_of_mul_le_mul_left this hφ
  have hcov : ∑ c ∈ evensF (ZMod W),
      ((popSetK (colOfK e g) (delOfK e Γ) τ c).card : ℝ) ≤
      (#{c ∈ evenClasses Q | τ * rQ c ≤ TR.monoCountK Γ g c} : ℕ) := by
    have hsum : ∑ c ∈ evensF (ZMod W), (popSetK (colOfK e g) (delOfK e Γ) τ c).card =
        ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q₂))).filter
          (fun p => p.2 ∈ popSetK (colOfK e g) (delOfK e Γ) τ p.1)).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun c _ => ?_
      rw [show popSetK (colOfK e g) (delOfK e Γ) τ c =
        univ.filter (fun y => y ∈ popSetK (colOfK e g) (delOfK e Γ) τ c) by ext; simp,
        card_filter]
    have hle : ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q₂))).filter
        (fun p => p.2 ∈ popSetK (colOfK e g) (delOfK e Γ) τ p.1)).card ≤
        #{c ∈ evenClasses Q | τ * rQ c ≤ TR.monoCountK Γ g c} := by
      refine card_le_card_of_injOn (fun p => e.symm p) ?_ ?_
      · intro p hp
        simp only [coe_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq] at hp
        simp only [coe_filter, Set.mem_ofPred_eq]
        have he' : e (e.symm p) = p := RingEquiv.apply_symm_apply e p
        refine ⟨(hE _).mpr (by rw [he']; exact hp.1), hpop _ (by rw [he']; exact hp.2)⟩
      · intro p _ q _ h
        exact e.symm.injective h
    rw [← Nat.cast_sum, hsum]
    exact_mod_cast hle
  have hK : (0 : ℝ) < (evensF (ZMod W)).card := by
    exact_mod_cast card_pos.mpr ⟨2 * 1, (mem_evensF _).mpr ⟨1, rfl⟩⟩
  have hQr : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero hQ0
  rw [hcardE]
  have hsumdiv : ((evensF (ZMod W)).card : ℝ)⁻¹ * ∑ c ∈ evensF (ZMod W),
      ((popSetK (colOfK e g) (delOfK e Γ) τ c).card : ℝ) / Q₂ =
      (∑ c ∈ evensF (ZMod W), ((popSetK (colOfK e g) (delOfK e Γ) τ c).card : ℝ)) /
        ((evensF (ZMod W)).card * Q₂) := by
    rw [← sum_div]; field_simp
  rw [hsumdiv, le_div_iff₀ (by positivity)] at hcore
  have hgain : 1 / 4 + gammaK4 ≤ 1 / ((4 : ℕ) : ℝ) + min (S.pp / 16)
      (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cG4) - 2002 * eps0K4 -
      τ * Fintype.card (ZMod W) - Real.sqrt (energyRatio Q₂ - 1) -
        (energyRatio Q₂ - 1) - e6 Q₂ := by
    unfold gammaK4 eps0K4
    have hm : G0K4 ≤ min (S.pp / 16) (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cG4) := by
      unfold G0K4
      refine min_le_min (by linarith) ?_
      exact mul_le_mul_of_nonneg_right hσ (by unfold cG4; norm_num)
    have hτW' : τ * Fintype.card (ZMod W) ≤ G0K4 / 100 := by unfold KpK4 at hτW; exact hτW
    have := gainK4_arith hG0 hm hτW' herr hδ
    have e4 : (1 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
    rw [e4]
    linarith
  calc _ ≤ (1 / ((4 : ℕ) : ℝ) + min (S.pp / 16)
        (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cG4) - 2002 * eps0K4 -
        τ * Fintype.card (ZMod W) -
        Real.sqrt (energyRatio Q₂ - 1) - (energyRatio Q₂ - 1) - e6 Q₂) *
        ((evensF (ZMod W)).card * Q₂) :=
        mul_le_mul_of_nonneg_right hgain (by positivity)
    _ ≤ _ := hcore
    _ ≤ _ := hcov

end RamseyGoldbach.KCol

namespace RamseyGoldbach

open Finset Sparse

/-! ## Numerics at `L₄ = 2²⁸` -/

/-- Dyadic decomposition of a sum over the primes in `(2^k₀, L]`, `L ≤ 2²⁸`. -/
theorem tail_sum_le28 {L k₀ : ℕ} (hL : L ≤ 2 ^ 28) (hk₀ : 1 ≤ k₀) {a c : ℝ} (ha0 : 0 ≤ a)
    (ha2 : a ≤ 2)
    (hblock : ∀ k, k₀ ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ))) :
    ∑ l ∈ (Ioc (2 ^ k₀) L).filter Nat.Prime, a / ((l : ℝ) - a) ≤
      c * ∑ k ∈ (Icc k₀ 27 : Finset ℕ), 1 / (k : ℝ) := by
  have h2k : 2 ≤ 2 ^ k₀ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k₀ := Nat.pow_le_pow_right (by norm_num) hk₀
  set S := (Ioc (2 ^ k₀) L).filter Nat.Prime
  have hmaps : ∀ p ∈ S, Nat.log 2 (p - 1) ∈ (Icc k₀ 27 : Finset ℕ) := fun p hp => by
    rw [mem_filter, mem_Ioc] at hp
    rw [mem_Icc]
    constructor
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    · have h1 : p - 1 < 2 ^ 28 := lt_of_lt_of_le (by omega) hL
      have := Nat.log_lt_of_lt_pow (by omega) h1
      omega
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  calc _ ≤ ∑ k ∈ (Icc k₀ 27 : Finset ℕ), ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) := by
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
    _ ≤ ∑ k ∈ (Icc k₀ 27 : Finset ℕ), c * (1 / (k : ℝ)) :=
        sum_le_sum fun k hk => hblock k (mem_Icc.mp hk).1

theorem harmonic_17_27 : ∑ k ∈ Icc (17 : ℕ) 27, (1 : ℝ) / (k : ℝ) ≤ 510729 / 1000000 := by
  have e : Icc (17 : ℕ) 27 = Ico 17 28 := by ext; simp; omega
  rw [e, sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]

/-- The tail product: `∏_{2¹⁷ < l ≤ L₄ prime} (1 − a/l) ≥ exp(−c·H)`. -/
theorem tail_prod_ge4 {a c : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hblock : ∀ k : ℕ, 17 ≤ k → ∑ p ∈ blk (2 ^ k), a / ((p : ℝ) - a) ≤ c * (1 / (k : ℝ)))
    (hc : 0 ≤ c) :
    Real.exp (-(c * (510729 / 1000000))) ≤
      ∏ l ∈ (Ioc (2 ^ 17) L4).filter Nat.Prime, (1 - a / (l : ℝ)) := by
  have hs := tail_sum_le28 (L := L4) (k₀ := 17) (by norm_num [L4]) (by norm_num) ha0 ha2 hblock
  have hh := mul_le_mul_of_nonneg_left harmonic_17_27 hc
  calc Real.exp (-(c * (510729 / 1000000)))
      ≤ Real.exp (-(∑ l ∈ (Ioc (2 ^ 17) L4).filter Nat.Prime, a / ((l : ℝ) - a))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
        rw [← sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) fun l hl => ?_
        rw [mem_filter, mem_Ioc] at hl
        have h17 : 131073 ≤ l := by have := hl.1.1; norm_num at this; omega
        have h17' : (131073 : ℝ) ≤ l := by exact_mod_cast h17
        exact one_sub_ge_exp_gen ha0 (by linarith)

theorem pow_cert_one4 : (8997 : ℝ) / 25000 ≤ ((511489271 : ℝ) / 512000000) ^ 1024 := by
  have h0 : ((511489271 : ℝ) / 512000000) ≤ ((511489271 : ℝ) / 512000000) ^ 1 := by rw [pow_one]
  have h1 : ((249501489971267 : ℝ) / 250000000000000) ≤ ((511489271 : ℝ) / 512000000) ^ 2 :=
    sq_step (n := 1) (a := ((511489271 : ℝ) / 512000000)) (by norm_num) h0 (by norm_num)
  have h2 : ((199203179193223 : ℝ) / 200000000000000) ≤ ((511489271 : ℝ) / 512000000) ^ 4 :=
    sq_step (n := 2) (a := ((249501489971267 : ℝ) / 250000000000000)) (by norm_num) h1 (by norm_num)
  have h3 : ((496023832508591 : ℝ) / 500000000000000) ≤ ((511489271 : ℝ) / 512000000) ^ 8 :=
    sq_step (n := 4) (a := ((199203179193223 : ℝ) / 200000000000000)) (by norm_num) h2 (by norm_num)
  have h4 : ((492079284833021 : ℝ) / 500000000000000) ≤ ((511489271 : ℝ) / 512000000) ^ 16 :=
    sq_step (n := 8) (a := ((496023832508591 : ℝ) / 500000000000000)) (by norm_num) h3 (by norm_num)
  have h5 : ((968568090247109 : ℝ) / 1000000000000000) ≤ ((511489271 : ℝ) / 512000000) ^ 32 :=
    sq_step (n := 16) (a := ((492079284833021 : ℝ) / 500000000000000)) (by norm_num) h4 (by norm_num)
  have h6 : ((938124145444931 : ℝ) / 1000000000000000) ≤ ((511489271 : ℝ) / 512000000) ^ 64 :=
    sq_step (n := 32) (a := ((968568090247109 : ℝ) / 1000000000000000)) (by norm_num) h5 (by norm_num)
  have h7 : ((440038456133391 : ℝ) / 500000000000000) ≤ ((511489271 : ℝ) / 512000000) ^ 128 :=
    sq_step (n := 64) (a := ((938124145444931 : ℝ) / 1000000000000000)) (by norm_num) h6 (by norm_num)
  have h8 : ((774535371505033 : ℝ) / 1000000000000000) ≤ ((511489271 : ℝ) / 512000000) ^ 256 :=
    sq_step (n := 128) (a := ((440038456133391 : ℝ) / 500000000000000)) (by norm_num) h7 (by norm_num)
  have h9 : ((599905041712439 : ℝ) / 1000000000000000) ≤ ((511489271 : ℝ) / 512000000) ^ 512 :=
    sq_step (n := 256) (a := ((774535371505033 : ℝ) / 1000000000000000)) (by norm_num) h8 (by norm_num)
  have h10 : ((359886059072003 : ℝ) / 1000000000000000) ≤ ((511489271 : ℝ) / 512000000) ^ 1024 :=
    sq_step (n := 512) (a := ((599905041712439 : ℝ) / 1000000000000000)) (by norm_num) h9 (by norm_num)
  exact le_trans (by norm_num) h10

theorem pow_cert_two4 : (12937 : ℝ) / 100000 ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 1024 := by
  have h0 : ((10219570329271 : ℝ) / 10240000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 1 := by rw [pow_one]
  have h1 : ((996013810300027 : ℝ) / 1000000000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 2 :=
    sq_step (n := 1) (a := ((10219570329271 : ℝ) / 10240000000000)) (by norm_num) h0 (by norm_num)
  have h2 : ((496021755154189 : ℝ) / 500000000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 4 :=
    sq_step (n := 2) (a := ((996013810300027 : ℝ) / 1000000000000000)) (by norm_num) h1 (by norm_num)
  have h3 : ((123018790793121 : ℝ) / 125000000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 8 :=
    sq_step (n := 4) (a := ((496021755154189 : ℝ) / 500000000000000)) (by norm_num) h2 (by norm_num)
  have h4 : ((968551864844907 : ℝ) / 1000000000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 16 :=
    sq_step (n := 8) (a := ((123018790793121 : ℝ) / 125000000000000)) (by norm_num) h3 (by norm_num)
  have h5 : ((469046357447273 : ℝ) / 500000000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 32 :=
    sq_step (n := 16) (a := ((968551864844907 : ℝ) / 1000000000000000)) (by norm_num) h4 (by norm_num)
  have h6 : ((880017941738219 : ℝ) / 1000000000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 64 :=
    sq_step (n := 32) (a := ((469046357447273 : ℝ) / 500000000000000)) (by norm_num) h5 (by norm_num)
  have h7 : ((774431577781171 : ℝ) / 1000000000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 128 :=
    sq_step (n := 64) (a := ((880017941738219 : ℝ) / 1000000000000000)) (by norm_num) h6 (by norm_num)
  have h8 : ((599744268664633 : ℝ) / 1000000000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 256 :=
    sq_step (n := 128) (a := ((774431577781171 : ℝ) / 1000000000000000)) (by norm_num) h7 (by norm_num)
  have h9 : ((14387727511843 : ℝ) / 40000000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 512 :=
    sq_step (n := 256) (a := ((599744268664633 : ℝ) / 1000000000000000)) (by norm_num) h8 (by norm_num)
  have h10 : ((64689594673451 : ℝ) / 500000000000000) ≤ ((10219570329271 : ℝ) / 10240000000000) ^ 1024 :=
    sq_step (n := 512) (a := ((14387727511843 : ℝ) / 40000000000000)) (by norm_num) h9 (by norm_num)
  exact le_trans (by norm_num) h10

/-- **`σ(L₄) ≥ 0.017143`** (`L₄ = 2²⁸`). -/
theorem SigL_L4_ge : (17143 : ℝ) / 1000000 ≤ SigL L4 := by
  obtain ⟨hU, hD⟩ := primes_split L4 (by norm_num [L4])
  unfold SigL
  rw [hU, prod_union hD]
  have h1 : (952739 : ℝ) / 10000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 1 / (l : ℝ)) := PP_one_ge
  have h2 := tail_prod_ge4 (a := 1) (c := 2) (by norm_num) (by norm_num)
    (fun k hk => block_one k (by omega)) (by norm_num)
  have h3 := exp_neg_ge_pow (x := 2 * (510729 / 1000000)) 1024 (by norm_num) (by norm_num)
  have h4 : (8997 : ℝ) / 25000 ≤ (1 - 2 * (510729 / 1000000) / ((1024 : ℕ) : ℝ)) ^ 1024 := by
    rw [show (1 - 2 * (510729 / 1000000) / ((1024 : ℕ) : ℝ)) = (511489271 : ℝ) / 512000000 by
      norm_num]
    exact pow_cert_one4
  have h5 : (8997 : ℝ) / 25000 ≤
      ∏ l ∈ (Ioc (2 ^ 17) L4).filter Nat.Prime, (1 - 1 / (l : ℝ)) := h4.trans (h3.trans h2)
  have h6 := mul_le_mul h1 h5 (by norm_num) (le_trans (by norm_num) h1)
  calc (17143 : ℝ) / 1000000 ≤ 1 / 2 * (952739 / 10000000 * (8997 / 25000)) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)

/-- **`Π(L₄) ≥ 0.0007752`** (`L₄ = 2²⁸`). -/
theorem PiL_L4_ge : (969 : ℝ) / 1250000 ≤ PiL L4 := by
  obtain ⟨hU, hD⟩ := primes_split L4 (by norm_num [L4])
  unfold PiL
  rw [hU, prod_union hD]
  have h1 : (599237 : ℝ) / 100000000 ≤
      ∏ l ∈ (Icc 3 (2 * 65535 + 2)).filter Nat.Prime, (1 - 2 / (l : ℝ)) := PP_two_ge
  have h2 := tail_prod_ge4 (a := 2) (c := 40001 / 10000) (by norm_num) (by norm_num)
    block_two (by norm_num)
  have h3 := exp_neg_ge_pow (x := 40001 / 10000 * (510729 / 1000000)) 1024 (by norm_num)
    (by norm_num)
  have h4 : (12937 : ℝ) / 100000 ≤
      (1 - 40001 / 10000 * (510729 / 1000000) / ((1024 : ℕ) : ℝ)) ^ 1024 := by
    rw [show (1 - 40001 / 10000 * (510729 / 1000000) / ((1024 : ℕ) : ℝ)) =
      (10219570329271 : ℝ) / 10240000000000 by norm_num]
    exact pow_cert_two4
  have h5 : (12937 : ℝ) / 100000 ≤
      ∏ l ∈ (Ioc (2 ^ 17) L4).filter Nat.Prime, (1 - 2 / (l : ℝ)) := h4.trans (h3.trans h2)
  have h6 := mul_le_mul h1 h5 (by norm_num) (le_trans (by norm_num) h1)
  calc (969 : ℝ) / 1250000 ≤ 599237 / 100000000 * (12937 / 100000) := by norm_num
    _ ≤ _ := h6

/-- **`G₄ ≥ 3.4286·10⁻⁵`** (`= σ(L₄)/500` bound). -/
theorem G0K4_ge : (17143 : ℝ) / 500000000 ≤ G0K4 := by
  have h1 := SigL_L4_ge
  have h2 := PiL_L4_ge
  unfold G0K4 cG4
  rw [le_min_iff]
  constructor <;> norm_num <;> linarith

/-- **The certified size of the four-colour gain: `gammaK4 ≥ 3.33·10⁻⁵`.** -/
theorem gammaK4_ge : (333 : ℝ) / 10000000 ≤ gammaK4 := by
  have := G0K4_ge
  unfold gammaK4
  linarith

theorem gammaK4_pos : 0 < gammaK4 := lt_of_lt_of_le (by norm_num) gammaK4_ge

theorem G0K4_pos : 0 < G0K4 := lt_of_lt_of_le (by norm_num) G0K4_ge

end RamseyGoldbach
