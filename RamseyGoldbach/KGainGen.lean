module

public import RamseyGoldbach.KGainMain

@[expose] public section

/-!
# A gain over `1/nc` for `nc ≥ 4` colours, generic form (30 Dec 2026)

* `KCol.prop36GKgen`: Proposition 3.6 for `nc ≥ 4` colours from an abstract fibre theorem
  (`hWG`) and error bound (`herr`) at a smooth/rough level `L`: share `1/nc + (49/50) G − η₀`;
* `hcore_GKgen`: the prime-free core at `Q = W_{L'} k₀`;
* `mainTheoremK_GKgen`: `MainTheoremK nc (1/nc + (49/50) G − η₀)` (transference `TR.targetGK_uniform`).

Instantiated for `nc = 5, …, 8` in `KGain58.lean`.
-/

namespace RamseyGoldbach.KCol

variable {nc : ℕ} [NeZero nc]

open Finset Box Sparse

/-- **Proposition 3.6 for `nc ≥ 4` colours with a gain, generic form.** Given a fibre theorem
`hWG` (gain `cF` at threshold `tf` for fibre densities in `[mlo, 23/24]`, all moduli with prime
factors above `L`) and an error bound `herr`, the share is `1/nc + (49/50) G − η₀` for any
`G ≤ min (Π(L)/16) (σ(L) cF)` with `G/50 ≤ tf`. -/
theorem prop36GKgen (hnc : 4 ≤ nc) {L : ℕ} (hL : 2 < L) {tf cF mlo G η0 : ℝ}
    (htf : tf ≤ cW) (hmlo : mlo * nc ≤ 999 / 1000) (hcF0 : 0 ≤ cF) (hcF1 : cF ≤ 1)
    (hG0 : 0 ≤ G) (hGm : G ≤ min (PiL L / 16) (SigL L * cF)) (hGt : G / 50 ≤ tf)
    (hWG : ∀ (N : ℕ) [NeZero N], (∀ p ∈ N.primeFactors, L < p) → ∀ a : ZMod N → ℝ,
      (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) → mlo ≤ mean a → mean a ≤ 23 / 24 →
      mean a + cF ≤ (#{z : ZMod N | tf ≤ nconv a a z} : ℝ) / N)
    (herr : ∀ (N : ℕ) [NeZero N], (∀ p ∈ N.primeFactors, L < p) →
      Real.sqrt (energyRatio N - 1) + (energyRatio N - 1) + e6 N ≤ η0) :
    ∀ Q W Q₂ D : ℕ, ∀ _ : NeZero Q, W * Q₂ = Q → W.Coprime Q₂ → 4 ∣ W → W ≤ D →
    (∀ p ∈ W.primeFactors, p ≤ L) → (∀ p ∈ Q₂.primeFactors, L < p) →
    ∀ (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin nc), (∀ u ∈ Γ, IsUnit u) →
      (1 - G / 200200) * (Nat.totient Q : ℝ) ≤ Γ.card →
      (1 / (nc : ℝ) + (G * 49 / 50 - η0)) * ((evenClasses Q).card : ℝ) ≤
        (#{c ∈ evenClasses Q | G / 100 / D * rQ c ≤ TR.monoCountK Γ g c} : ℕ) := by
  classical
  intro Q W Q₂ D _ hWQ hcop h4 hWD hWp hQp Γ g hΓ hcard
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have hQ0 : Q₂ ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have : NeZero W := ⟨hW0⟩
  have : NeZero Q₂ := ⟨hQ0⟩
  have h2Q : ¬ 2 ∣ Q₂ := fun h => by
    have := hQp 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hQ0⟩)
    omega
  have hc2 : Nat.Coprime 2 Q₂ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2Q
  have h2M : 2 ∣ Q := hWQ ▸ dvd_mul_of_dvd_left (dvd_trans (by norm_num) h4) Q₂
  obtain ⟨S, hk, hpp⟩ := lemmaM W h4
  have hppL : PiL L ≤ S.pp := hpp ▸ PiL_le_ppL hWp
  have hP0 := PiL_nonneg L
  have e : ZMod Q ≃+* ZMod W × ZMod Q₂ :=
    (ZMod.ringEquivCongr hWQ.symm).trans (ZMod.chineseRemainder hcop)
  have hD : (0 : ℝ) < D := by
    have : 4 ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) h4
    exact_mod_cast (show 0 < D by omega)
  have hWDr : (W : ℝ) ≤ D := by exact_mod_cast hWD
  have hσ := SigL_le_sigmaL h4 hWp
  have hK0 : 0 ≤ G / 100 := by linarith
  set τ := G / 100 / D with hτdef
  have hτ : 0 ≤ τ := by positivity
  have hτW : τ * Fintype.card (ZMod W) ≤ G / 100 := by
    rw [ZMod.card, hτdef, div_mul_eq_mul_div, div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left hWDr hK0
  have h2τ : 2 * τ * Fintype.card (ZMod W) ≤ tf := by linarith
  have hε0 : 0 ≤ G / 200200 := by linarith
  have hβ := sum_betaF_leK e Γ hΓ hcop hWQ hcard
  have hcore := rcoreGK S (colOfK e g) (delOfK e Γ) hnc htf hmlo hcF0 hcF1 hk (le_trans hP0 hppL)
    (hWG Q₂ hQp) hτ h2τ hε0 hβ
  have herr' := herr Q₂ hQp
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
  have hgain : 1 / (nc : ℝ) + (G * 49 / 50 - η0) ≤ 1 / (nc : ℝ) + min (S.pp / 16)
      (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cF) - 2002 * (G / 200200) -
      τ * Fintype.card (ZMod W) - Real.sqrt (energyRatio Q₂ - 1) -
        (energyRatio Q₂ - 1) - e6 Q₂ := by
    have hm : G ≤ min (S.pp / 16) (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cF) := by
      refine hGm.trans (min_le_min (by linarith) ?_)
      exact mul_le_mul_of_nonneg_right hσ hcF0
    linarith
  calc _ ≤ (1 / (nc : ℝ) + min (S.pp / 16)
        (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cF) - 2002 * (G / 200200) -
        τ * Fintype.card (ZMod W) -
        Real.sqrt (energyRatio Q₂ - 1) - (energyRatio Q₂ - 1) - e6 Q₂) *
        ((evensF (ZMod W)).card * Q₂) :=
        mul_le_mul_of_nonneg_right hgain (by positivity)
    _ ≤ _ := hcore
    _ ≤ _ := hcov

end RamseyGoldbach.KCol

namespace RamseyGoldbach

open Finset Sparse TR Box

variable {nc : ℕ} [NeZero nc]

/-- **The prime-free core, generic form.** -/
theorem hcore_GKgen (hnc : 4 ≤ nc) {L : ℕ} (hL : 2 < L) {tf cF mlo G η0 : ℝ}
    (htf : tf ≤ cW) (hmlo : mlo * nc ≤ 999 / 1000) (hcF0 : 0 ≤ cF) (hcF1 : cF ≤ 1)
    (hG0 : 0 ≤ G) (hGm : G ≤ min (PiL L / 16) (SigL L * cF)) (hGt : G / 50 ≤ tf)
    (hWG : ∀ (N : ℕ) [NeZero N], (∀ p ∈ N.primeFactors, L < p) → ∀ a : ZMod N → ℝ,
      (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) → mlo ≤ mean a → mean a ≤ 23 / 24 →
      mean a + cF ≤ (#{z : ZMod N | tf ≤ nconv a a z} : ℝ) / N)
    (herr : ∀ (N : ℕ) [NeZero N], (∀ p ∈ N.primeFactors, L < p) →
      Real.sqrt (energyRatio N - 1) + (energyRatio N - 1) + e6 N ≤ η0)
    {L' : ℕ} (hL' : L ≤ L') (K : ℕ) :
    ∀ k₀ : ℕ, 1 ≤ k₀ → k₀ ≤ K → ∀ _ : NeZero (WL L' * k₀),
      ∀ (Γ : Finset (ZMod (WL L' * k₀))) (g : ZMod (WL L' * k₀) → Fin nc), (∀ u ∈ Γ, IsUnit u) →
      (1 - G / 200200) * (Nat.totient (WL L' * k₀) : ℝ) ≤ Γ.card →
      (1 / (nc : ℝ) + (G * 49 / 50 - η0)) * ((evenClasses (WL L' * k₀)).card : ℝ) ≤
        (#{c ∈ evenClasses (WL L' * k₀) | G / 100 / ((WL L * K : ℕ) : ℝ) * rQ c ≤
          TR.monoCountK Γ g c} : ℕ) := by
  intro k₀ hk1 hkK _ Γ g hΓ hcard
  have hL2 : 2 ≤ L := by omega
  obtain ⟨s, r, hsr, hs, hr⟩ := smooth_rough k₀ L (by omega)
  set R := ∏ l ∈ (Ioc L L').filter Nat.Prime, l
  have hsplit := WL_split hL2 hL'
  have hs0 : s ≠ 0 := by rintro rfl; simp at hsr; omega
  have hr0 : r ≠ 0 := by rintro rfl; simp at hsr; omega
  have hQ : WL L * s * (R * r) = WL L' * k₀ := by rw [hsplit, hsr]; ring
  have hsmooth : ∀ q, q.Prime → q ∣ WL L * s → q ≤ L := by
    intro q hq h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact prime_dvd_WL hL2 hq h
    · exact hs q hq h
  have hrough : ∀ q, q.Prime → q ∣ R * r → L < q := by
    intro q hq h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact prime_dvd_rough hq h
    · exact hr q hq h
  have hcop : Nat.Coprime (WL L * s) (R * r) := by
    refine Nat.coprime_of_dvd fun q hq h1 h2 => ?_
    have := hsmooth q hq h1; have := hrough q hq h2; omega
  have hsk : s ≤ k₀ := Nat.le_of_dvd (by omega) ⟨r, hsr⟩
  exact KCol.prop36GKgen hnc hL htf hmlo hcF0 hcF1 hG0 hGm hGt hWG herr
    (WL L' * k₀) (WL L * s) (R * r) (WL L * K) inferInstance hQ hcop
    (dvd_mul_of_dvd_left (four_dvd_WL L) s) (Nat.mul_le_mul_left _ (hsk.trans hkK))
    (fun p hp => hsmooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    (fun p hp => hrough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    Γ g hΓ hcard

/-- **`θ_nc ≥ 1/nc + (49/50) G − η₀`, generic form** (Main Theorem form). -/
theorem mainTheoremK_GKgen (hnc : 4 ≤ nc) {L : ℕ} (hL : 2 < L) {tf cF mlo G η0 : ℝ}
    (htf : tf ≤ cW) (hmlo : mlo * nc ≤ 999 / 1000) (hcF0 : 0 ≤ cF) (hcF1 : cF ≤ 1)
    (hG0 : 0 < G) (hGm : G ≤ min (PiL L / 16) (SigL L * cF)) (hGt : G / 50 ≤ tf)
    (hWG : ∀ (N : ℕ) [NeZero N], (∀ p ∈ N.primeFactors, L < p) → ∀ a : ZMod N → ℝ,
      (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) → mlo ≤ mean a → mean a ≤ 23 / 24 →
      mean a + cF ≤ (#{z : ZMod N | tf ≤ nconv a a z} : ℝ) / N)
    (herr : ∀ (N : ℕ) [NeZero N], (∀ p ∈ N.primeFactors, L < p) →
      Real.sqrt (energyRatio N - 1) + (energyRatio N - 1) + e6 N ≤ η0)
    (hθ0 : 0 ≤ 1 / (nc : ℝ) + (G * 49 / 50 - η0)) (hθ1 : 1 / (nc : ℝ) + (G * 49 / 50 - η0) ≤ 1)
    (hG1 : G ≤ 1) :
    MainTheoremK nc (1 / (nc : ℝ) + (G * 49 / 50 - η0)) := by
  intro δ' h0 h1
  obtain ⟨L', hL3, c, hc, B, hB⟩ := TR.targetGK_uniform (nc := nc) restrictionR L
    (ε := G / 200200) (Kp := G / 100) (θ := 1 / (nc : ℝ) + (G * 49 / 50 - η0))
    (by positivity) (by linarith) (by positivity) hθ0 hθ1
    (fun L' hL' K => hcore_GKgen hnc hL htf hmlo hcF0 hcF1 hG0.le hGm hGt hWG herr hL' K) δ' h0 h1
  obtain ⟨XP, hXP⟩ := lemmaP L' hL3
  exact ⟨c, hc, 2 * (B + XP) + 2 + ⌈30 / δ'⌉₊, fun col Z hZ => hB XP hXP col Z hZ⟩

end RamseyGoldbach
