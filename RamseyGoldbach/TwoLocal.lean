/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.Prop36

@[expose] public section

/-!
# Two colours: the robust popular local theorem at share 1/2 (seat A1, 28 Dec 2026)

A colouring `g : ZMod Q → Fin 3` that does not use the colour `2` on `Γ` is a 2-colouring of `Γ`.
For such colourings the box mixture (Lemma M) and Cauchy–Schwarz over the two used colours give a
share `1/2 − ε − K − √(exp(s3Bound L₁) − 1)` of popular even classes, with no Kneser input.
-/

namespace RamseyGoldbach.Two

open Finset Box Sparse

/-- Cauchy–Schwarz for two numbers (third entry zero). -/
theorem two_sq (s : Fin 3 → ℝ) (h : s 2 = 0) : (∑ j, s j) ^ 2 / 2 ≤ ∑ j, s j ^ 2 := by
  simp only [Fin.sum_univ_three, h]
  nlinarith [sq_nonneg (s 0 - s 1)]

/-- The box bound for two colours: `|B|⁻² ∑_j (∑_{u∈B} α_j u)² ≥ 1/2 − |B|⁻¹ ∑_{u∈B} β u`. -/
theorem box_bound2 {X : Type*} (α : Fin 3 → X → ℝ) (h2 : ∀ x, α 2 x = 0)
    (S : Finset X) (hS : S.Nonempty) :
    1 / 2 - ((S.card : ℝ)⁻¹ * ∑ u ∈ S, (1 - ∑ j, α j u)) ≤
      ((S.card : ℝ) ^ 2)⁻¹ * ∑ j, (∑ u ∈ S, α j u) ^ 2 := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  set T := ∑ j, ∑ u ∈ S, α j u with hT
  have hTe : ∑ u ∈ S, (1 - ∑ j, α j u) = S.card - T := by
    rw [sum_sub_distrib, sum_const, nsmul_one, hT, sum_comm]
  rw [hTe]
  have base : T ^ 2 / 2 ≤ ∑ j, (∑ u ∈ S, α j u) ^ 2 := by
    have := two_sq (fun j => ∑ u ∈ S, α j u) (sum_eq_zero fun u _ => h2 u)
    rwa [← hT] at this
  have e : (1 : ℝ) / 2 - (S.card : ℝ)⁻¹ * (S.card - T) =
      ((S.card : ℝ) ^ 2)⁻¹ * ((2 * T - S.card) * S.card / 2) := by
    field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [sq_nonneg (T - S.card)]

/-- **Step 4 for two colours.** -/
theorem mono_bound2 {X Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Ω]
    (w : Ω → ℝ) (B : Ω → Finset X) (U : Finset X) (hU : U.Nonempty)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hB : ∀ ω, (B ω).Nonempty)
    (hBU : ∀ ω, B ω ⊆ U) (hmarg : ∀ x ∈ U, margin w B x = 1 / U.card)
    (α : Fin 3 → X → ℝ) (h2 : ∀ x, α 2 x = 0) :
    1 / 2 - ((U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, α j x)) ≤
      ∑ x, ∑ y, rho w B x y * ∑ j, α j x * α j y := by
  classical
  rw [sum_rho_mul]
  have hbox : ∀ ω, ∑ u ∈ B ω, ∑ v ∈ B ω, ∑ j, α j u * α j v =
      ∑ j, (∑ u ∈ B ω, α j u) ^ 2 := fun ω => by
    simp only [sq, sum_mul_sum]
    calc ∑ u ∈ B ω, ∑ v ∈ B ω, ∑ j, α j u * α j v =
          ∑ u ∈ B ω, ∑ j, ∑ v ∈ B ω, α j u * α j v := sum_congr rfl fun u _ => sum_comm
      _ = _ := sum_comm
  simp_rw [hbox]
  have key : ∀ ω, w ω * (1 / 2 - (((B ω).card : ℝ)⁻¹ * ∑ u ∈ B ω, (1 - ∑ j, α j u))) ≤
      w ω / ((B ω).card : ℝ) ^ 2 * ∑ j, (∑ u ∈ B ω, α j u) ^ 2 := fun ω => by
    have := mul_le_mul_of_nonneg_left (box_bound2 α h2 (B ω) (hB ω)) (hw0 ω)
    calc _ ≤ _ := this
      _ = _ := by ring
  refine le_trans ?_ (sum_le_sum fun ω _ => key ω)
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have tβ : ∑ ω, w ω * (((B ω).card : ℝ)⁻¹ * ∑ u ∈ B ω, (1 - ∑ j, α j u)) =
      (U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, α j x) := by
    have e1 : ∀ ω, w ω * (((B ω).card : ℝ)⁻¹ * ∑ u ∈ B ω, (1 - ∑ j, α j u)) =
        ∑ x ∈ U, (1 - ∑ j, α j x) * (w ω * (if x ∈ B ω then 1 else 0) / ((B ω).card : ℝ)) :=
      fun ω => by
        rw [mul_sum, mul_sum, ← sum_subset (hBU ω)]
        · refine sum_congr rfl fun x hx => ?_
          simp [hx]; ring
        · intro x _ hx; simp [hx]
    simp_rw [e1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_sum]
    have := hmarg x hx
    unfold margin at this
    rw [this]; ring
  have t1 : ∑ ω, w ω * (1 / 2 : ℝ) = 1 / 2 := by rw [← sum_mul, hw1, one_mul]
  apply le_of_eq
  rw [← tβ]
  conv_lhs => rw [← t1]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by ring

section core

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

/-- **The local theorem at box level, two colours.** If the colour `2` is not used, the popular
share of `E × ZMod N` is at least `1/2 − ε₀ − τ|R| − η^{1/2}`. -/
theorem rcore2 (S : BoxSys R) (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop)
    (h2 : ∀ b x, rfib col del 2 b x = 0)
    {τ ε₀ : ℝ} (hτ : 0 ≤ τ)
    (hβ : ∑ x ∈ unitsF R, betaF del x ≤ ε₀ * (unitsF R).card) :
    1 / 2 - ε₀ - τ * Fintype.card R - Real.sqrt (energyRatio N - 1) ≤
      ((evensF R).card : ℝ)⁻¹ * ∑ c ∈ evensF R, ((popSet col del τ c).card : ℝ) / N := by
  classical
  set K := ((evensF R).card : ℝ)
  set U := unitsF R
  set r := (Fintype.card R : ℝ)
  set η := Real.sqrt (energyRatio N - 1)
  have hK : 0 < K := by
    have : 0 < (evensF R).card := card_pos.mpr ⟨2 * 1, (mem_evensF R).mpr ⟨1, rfl⟩⟩
    show (0 : ℝ) < ((evensF R).card : ℝ); exact_mod_cast this
  have hUne : U.Nonempty := ⟨1, (mem_unitsF R).mpr isUnit_one⟩
  have hu : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hUne
  have h1 : ∑ c ∈ evensF R, (rPc S col del c - η - τ * rR c) ≤
      ∑ c ∈ evensF R, ((popSet col del τ c).card : ℝ) / N :=
    sum_le_sum fun c hc => rstep1 S col del hτ hc
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum] at h1
  have hP : ∑ c ∈ evensF R, rPc S col del c = K *
      ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) * mean (rfib col del j y) := by
    unfold rPc
    rw [← mul_sum, S.sum_E_shift (fun x y => ∑ j, mean (rfib col del j x) * mean (rfib col del j y))]
  rw [hP] at h1
  have hτsum : τ * ∑ c ∈ evensF R, rR c ≤ K * (τ * r) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (rR_le c) hτ
  rw [sum_const, nsmul_eq_mul] at h1
  have hmean2 : ∀ x, mean (rfib col del 2 x) = 0 := fun x => by
    unfold mean; simp [h2]
  have hmono := mono_bound2 S.w S.B U hUne S.w_nonneg S.w_sum S.B_ne
    (fun ω x hx => (mem_unitsF R).mpr (S.B_unit ω x hx))
    (fun x hx => S.marg x ((mem_unitsF R).mp hx))
    (fun j x => mean (rfib col del j x)) hmean2
  have hβU : (U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, mean (rfib col del j x)) ≤ ε₀ := by
    rw [sum_congr rfl fun x hx => by rw [sum_mean_rfib_unit col del ((mem_unitsF R).mp hx)]]
    simp only [sub_sub_cancel]
    rw [inv_mul_le_iff₀ hu]; linarith
  set P := ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) * mean (rfib col del j y)
  have hmain : K * (1 / 2 - ε₀ - τ * r - η) ≤
      ∑ c ∈ evensF R, ((popSet col del τ c).card : ℝ) / N := by
    have hPl : 1 / 2 - ε₀ ≤ P := by linarith
    have : K * (1 / 2 - ε₀) ≤ K * P := mul_le_mul_of_nonneg_left hPl hK.le
    nlinarith
  rw [le_inv_mul_iff₀ hK]
  linarith

end core

section prop

/-- **The robust popular local theorem for two colours** (third colour unused on `Γ`).
`Q = W·Q₂`, `4 ∣ W ≤ D`, the primes of `Q₂` above `L₁`. At least a share
`1/2 − ε − K − √(exp(s3Bound L₁) − 1)` of the even classes have at least `(K/D) r_Q(c)`
monochromatic ordered pairs in `Γ`. -/
theorem prop36_two (L₁ : ℕ) (hL : 2 ≤ L₁) {ε Kp : ℝ} (hK0 : 0 ≤ Kp) :
    ∀ Q W Q₂ D : ℕ, ∀ _ : NeZero Q, W * Q₂ = Q → W.Coprime Q₂ → 4 ∣ W → W ≤ D →
    (∀ p ∈ Q₂.primeFactors, L₁ < p) →
    ∀ (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin 3), (∀ u ∈ Γ, IsUnit u) → (∀ u ∈ Γ, g u ≠ 2) →
      (1 - ε) * (Nat.totient Q : ℝ) ≤ Γ.card →
      (1 / 2 - ε - Kp - Real.sqrt (Real.exp (s3Bound L₁) - 1)) * ((evenClasses Q).card : ℝ) ≤
        (#{c ∈ evenClasses Q | Kp / D * rQ c ≤ monoCount Γ g c} : ℕ) := by
  classical
  intro Q W Q₂ D _ hWQ hcop h4 hWD hQp Γ g hΓ hg2 hcard
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have hQ0 : Q₂ ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have : NeZero W := ⟨hW0⟩
  have : NeZero Q₂ := ⟨hQ0⟩
  have h2Q : ¬ 2 ∣ Q₂ := fun h => by
    have := hQp 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hQ0⟩); omega
  have hc2 : Nat.Coprime 2 Q₂ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2Q
  have h2M : 2 ∣ Q := hWQ ▸ dvd_mul_of_dvd_left (dvd_trans (by norm_num) h4) Q₂
  obtain ⟨S, -, -⟩ := lemmaM W h4
  have e : ZMod Q ≃+* ZMod W × ZMod Q₂ :=
    (ZMod.ringEquivCongr hWQ.symm).trans (ZMod.chineseRemainder hcop)
  have hD : (0 : ℝ) < D := by
    have : 4 ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) h4
    exact_mod_cast (show 0 < D by omega)
  have hWDr : (W : ℝ) ≤ D := by exact_mod_cast hWD
  set τ := Kp / D with hτdef
  have hτ : 0 ≤ τ := by positivity
  have hτW : τ * Fintype.card (ZMod W) ≤ Kp := by
    rw [ZMod.card, hτdef, div_mul_eq_mul_div, div_le_iff₀ hD]
    exact mul_le_mul_of_nonneg_left hWDr hK0
  have hβ := sum_betaF_le e Γ hΓ hcop hWQ hcard
  have hfib2 : ∀ b x, rfib (colOf e g) (delOf e Γ) 2 b x = 0 := fun b x => by
    by_cases h : e.symm (b, x) ∈ Γ
    · rw [rfib_of_mem e Γ hΓ g h]; simp [hg2 _ h]
    · exact rfib_of_not_mem e Γ g h 2
  have hcore := rcore2 S (colOf e g) (delOf e Γ) hfib2 hτ hβ
  have hη : Real.sqrt (energyRatio Q₂ - 1) ≤ Real.sqrt (Real.exp (s3Bound L₁) - 1) :=
    Real.sqrt_le_sqrt (by linarith [energyRatio_le_exp_s3Bound hL hQ0 hQp])
  -- even classes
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
  have hpop : ∀ c : ZMod Q, (e c).2 ∈ popSet (colOf e g) (delOf e Γ) τ (e c).1 →
      τ * rQ c ≤ monoCount Γ g c := fun c hc => by
    simp only [popSet, mem_filter, mem_univ, true_and] at hc
    rw [sigmaF_eq e Γ hΓ g c, nconv_nu] at hc
    rw [rQ_eq e c]
    have : (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 * (τ * (rR (e c).1 *
        unitPairs (ZMod Q₂) (e c).2)) ≤ (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 * monoCount Γ g c := by
      linarith
    exact le_of_mul_le_mul_left this hφ
  have hcov : ∑ c ∈ evensF (ZMod W),
      ((popSet (colOf e g) (delOf e Γ) τ c).card : ℝ) ≤
      (#{c ∈ evenClasses Q | τ * rQ c ≤ monoCount Γ g c} : ℕ) := by
    have hsum : ∑ c ∈ evensF (ZMod W), (popSet (colOf e g) (delOf e Γ) τ c).card =
        ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q₂))).filter
          (fun p => p.2 ∈ popSet (colOf e g) (delOf e Γ) τ p.1)).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun c _ => ?_
      rw [show popSet (colOf e g) (delOf e Γ) τ c =
        univ.filter (fun y => y ∈ popSet (colOf e g) (delOf e Γ) τ c) by ext; simp,
        card_filter]
    have hle : ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q₂))).filter
        (fun p => p.2 ∈ popSet (colOf e g) (delOf e Γ) τ p.1)).card ≤
        #{c ∈ evenClasses Q | τ * rQ c ≤ monoCount Γ g c} := by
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
      ((popSet (colOf e g) (delOf e Γ) τ c).card : ℝ) / Q₂ =
      (∑ c ∈ evensF (ZMod W), ((popSet (colOf e g) (delOf e Γ) τ c).card : ℝ)) /
        ((evensF (ZMod W)).card * Q₂) := by
    rw [← sum_div]; field_simp
  rw [hsumdiv, le_div_iff₀ (by positivity)] at hcore
  calc _ ≤ (1 / 2 - ε - τ * Fintype.card (ZMod W) - Real.sqrt (energyRatio Q₂ - 1)) *
        ((evensF (ZMod W)).card * Q₂) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := hcore
    _ ≤ _ := hcov

end prop

end RamseyGoldbach.Two
