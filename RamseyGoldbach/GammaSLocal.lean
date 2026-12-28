module

public import RamseyGoldbach.Prop36
public import RamseyGoldbach.PiBound

@[expose] public section

/-!
# A larger three-colour gain `gammaS` (28 Dec 2026)

Seat B2, Claim 1: in Prop 3.6 keep `σ = φ(W)/W` instead of bounding it below by `Π'/2`.
`rcoreS`: box-level statement with bracket `min (pp/32) (σ c')`.
`prop36S`: Proposition 3.6 with `gammaS = (9/10) min (Π(L₁)/32) (σ(L₁) c')`, `σ(L) = ∏_{p ≤ L} (1 - 1/p)`.
-/


namespace RamseyGoldbach.Box

open Finset Sparse

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

section core

variable (S : BoxSys R) (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop)

/-- **Proposition 3.6 at box level, keeping `σ = |U|/|R|`.** -/
theorem rcoreS (hk : S.k₀ = 2) (hpp : 0 ≤ S.pp) (hN6 : N.Coprime 6)
    (he : Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 1 / 1000000)
    (hv : ∀ a : ZMod N → ℝ, (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) →
      Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 5 / 1000000)
    {τ ε₀ : ℝ} (hτ : 0 ≤ τ) (h2τ : 2 * τ * Fintype.card R ≤ cW) (hε₀ : 0 ≤ ε₀)
    (hβ : ∑ x ∈ unitsF R, betaF del x ≤ ε₀ * (unitsF R).card) :
    1 / 3 + min (S.pp / 32) (((unitsF R).card : ℝ) / Fintype.card R * cW) - 2001 * ε₀ - τ * Fintype.card R - Real.sqrt (energyRatio N - 1) -
        (energyRatio N - 1) - e6 N ≤
      ((evensF R).card : ℝ)⁻¹ * ∑ c ∈ evensF R, ((popSet col del τ c).card : ℝ) / N := by
  classical
  set K := ((evensF R).card : ℝ)
  set U := unitsF R
  set r := (Fintype.card R : ℝ)
  set η := Real.sqrt (energyRatio N - 1)
  set δ := energyRatio N - 1
  have hK : 0 < K := by
    have : 0 < (evensF R).card := card_pos.mpr ⟨2 * 1, (mem_evensF R).mpr ⟨1, rfl⟩⟩
    show (0 : ℝ) < ((evensF R).card : ℝ); exact_mod_cast this
  have hr : 0 < r := by
    show (0 : ℝ) < (Fintype.card R : ℝ); exact_mod_cast Fintype.card_pos
  have hUne : U.Nonempty := ⟨1, (mem_unitsF R).mpr isUnit_one⟩
  have hu : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hUne
  have hδ0 : 0 ≤ δ := by have := energyRatio_ge_one (N := N); simp only [δ]; linarith
  set f : R → ℝ := fun x => ((tSet col del x).card : ℝ) / N - rSx col del x
  -- sum of Steps 1–2
  have h12 : ∑ c ∈ evensF R, (rPc S col del c - η - τ * rR c + K / r *
      ∑ x ∈ U.filter (fun x => x + x = c), f x) ≤
      ∑ c ∈ evensF R, ((popSet col del τ c).card : ℝ) / N :=
    sum_le_sum fun c hc => rstep12 S col del hτ h2τ hc
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h12
  have hfib : ∑ c ∈ evensF R, ∑ x ∈ U.filter (fun x => x + x = c), f x = ∑ x ∈ U, f x :=
    sum_fiberwise_of_maps_to (fun x _ => (mem_evensF R).mpr ⟨x, two_mul x⟩) f
  rw [hfib] at h12
  have hP : ∑ c ∈ evensF R, rPc S col del c = K *
      ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) * mean (rfib col del j y) := by
    unfold rPc
    rw [← mul_sum, S.sum_E_shift (fun x y => ∑ j, mean (rfib col del j x) * mean (rfib col del j y))]
  rw [hP] at h12
  have hτsum : τ * ∑ c ∈ evensF R, rR c ≤ K * (τ * r) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (rR_le c) hτ
  rw [sum_const, nsmul_eq_mul] at h12
  -- Step 4(b)
  have hmono := mono_bound S.w S.B U hUne S.w_nonneg S.w_sum S.B_ne
    (fun ω x hx => (mem_unitsF R).mpr (S.B_unit ω x hx))
    (fun x hx => S.marg x ((mem_unitsF R).mp hx)) S.Ω₀
    (fun ω hω => by rw [S.card₀ ω hω, hk]) S.pp
    (fun x hx => by have := S.ev x ((mem_unitsF R).mp hx); rw [hk] at this; exact_mod_cast this)
    (fun j x => mean (rfib col del j x)) (fun j x => mean_rfib_nonneg col del j x)
    (fun x => sum_mean_rfib_le col del x)
  have hβU : (U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, mean (rfib col del j x)) ≤ ε₀ := by
    rw [sum_congr rfl fun x hx => by rw [sum_mean_rfib_unit col del ((mem_unitsF R).mp hx)]]
    simp only [sub_sub_cancel]
    rw [inv_mul_le_iff₀ hu]; linarith
  set H := U.filter (fun x => ∃ j, 23 / 24 < mean (rfib col del j x))
  set Bd := (U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfib col del j x))).filter
    (fun x => ¬ betaF del x ≤ 1 / 1000)
  set G := (U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfib col del j x))).filter
    (fun x => betaF del x ≤ 1 / 1000)
  -- the bad fibres are few
  have hBd : (Bd.card : ℝ) ≤ 1000 * (ε₀ * U.card) := by
    have : (Bd.card : ℝ) * (1 / 1000) ≤ ∑ x ∈ Bd, betaF del x := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => (not_le.mp (mem_filter.mp hx).2).le
    have h2 : ∑ x ∈ Bd, betaF del x ≤ ∑ x ∈ U, betaF del x :=
      sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
        fun x _ _ => betaF_nonneg del x
    linarith
  -- the fibre sum
  have hcW : cW = 1 / 4000 := rfl
  have he6 := e6_nonneg (N := N)
  have hf : ∑ x ∈ U, f x ≥ ((U.card : ℝ) - H.card) * cW - Bd.card * (1 + cW) -
      H.card * e6 N - U.card * δ := by
    have hpt : ∀ x ∈ U, (if ∃ j, 23 / 24 < mean (rfib col del j x) then -e6 N
        else if betaF del x ≤ 1 / 1000 then cW else -1) - δ ≤ f x := fun x hx =>
      rfibre_bound col del hN6 he hv ((mem_unitsF R).mp hx)
    have hs := sum_le_sum hpt
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul,
      sum_ite, sum_const, nsmul_eq_mul, sum_ite, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul] at hs
    have hcard := card_filter_add_card_filter_not
      (s := U) (fun x => ∃ j, 23 / 24 < mean (rfib col del j x))
    have hcard2 := card_filter_add_card_filter_not
      (s := U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfib col del j x)))
      (fun x => betaF del x ≤ 1 / 1000)
    have e1 : ((U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfib col del j x))).card : ℝ) =
        U.card - H.card := by rw [← hcard]; push_cast; ring
    have e2 : (G.card : ℝ) = U.card - H.card - Bd.card := by
      rw [← e1, ← hcard2]; push_cast; ring
    rw [e2] at hs
    have : (-1 : ℝ) = cW - (1 + cW) := by ring
    nlinarith
  -- numerics
  have hUr : (U.card : ℝ) ≤ r := by
    show (U.card : ℝ) ≤ (Fintype.card R : ℝ); exact_mod_cast card_le_univ U
  have hHU : (H.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hH0 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  set h := (H.card : ℝ) / U.card
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 := by rw [div_le_one hu]; exact hHU
  have hfr : (U.card - H.card) * cW / r = U.card / r * cW * (1 - h) := by
    simp only [h]; field_simp
  have hBr : Bd.card * (1 + cW) / r ≤ 2000 * ε₀ := by
    rw [div_le_iff₀ hr]
    have : (1 + cW) ≤ 2 := by rw [hcW]; norm_num
    have hB0 : (0 : ℝ) ≤ Bd.card := Nat.cast_nonneg _
    calc Bd.card * (1 + cW) ≤ (1000 * (ε₀ * U.card)) * 2 :=
          mul_le_mul hBd this (by rw [hcW]; norm_num) (by positivity)
      _ ≤ 2000 * ε₀ * r := by nlinarith
  have hHr : H.card * e6 N / r ≤ e6 N := by rw [div_le_iff₀ hr]; nlinarith
  have hUδ : U.card * δ / r ≤ δ := by rw [div_le_iff₀ hr]; nlinarith
  have hgain : min (S.pp / 32) ((U.card : ℝ) / r * cW) ≤
      S.pp / 32 * h + U.card / r * cW * (1 - h) := by
    have h1 : min (S.pp / 32) ((U.card : ℝ) / r * cW) * h ≤ S.pp / 32 * h :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hh0
    have h2 : min (S.pp / 32) ((U.card : ℝ) / r * cW) * (1 - h) ≤ U.card / r * cW * (1 - h) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    linarith
  have hfdiv : (∑ x ∈ U, f x) / r ≥ ((U.card : ℝ) - H.card) * cW / r - Bd.card * (1 + cW) / r -
      H.card * e6 N / r - U.card * δ / r := by
    rw [ge_iff_le, ← sub_div, ← sub_div, ← sub_div]; exact div_le_div_of_nonneg_right hf hr.le
  have hmain : K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) *
      mean (rfib col del j y) - K * η - τ * ∑ c ∈ evensF R, rR c + K / r * ∑ x ∈ U, f x) ≥
      (∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) * mean (rfib col del j y)) - η -
        τ * r + (∑ x ∈ U, f x) / r := by
    have : K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) *
        mean (rfib col del j y) - K * η - τ * ∑ c ∈ evensF R, rR c + K / r * ∑ x ∈ U, f x) =
        (∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) * mean (rfib col del j y)) - η -
          K⁻¹ * (τ * ∑ c ∈ evensF R, rR c) + (∑ x ∈ U, f x) / r := by
      field_simp
    rw [this]
    have : K⁻¹ * (τ * ∑ c ∈ evensF R, rR c) ≤ τ * r := by
      rw [inv_mul_le_iff₀ hK]; exact hτsum
    linarith
  have hfin : 1 / 3 + min (S.pp / 32) ((U.card : ℝ) / r * cW) - 2001 * ε₀ - τ * r - η - δ - e6 N ≤
      K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) *
        mean (rfib col del j y) - K * η - τ * ∑ c ∈ evensF R, rR c + K / r * ∑ x ∈ U, f x) := by
    have hm' : 1 / 3 - 2 / 3 * ε₀ + S.pp / 32 * h ≤
        ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) * mean (rfib col del j y) := by
      have : 2 / 3 * ((U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, mean (rfib col del j x))) ≤
          2 / 3 * ε₀ := by linarith
      linarith
    linarith
  calc _ ≤ _ := hfin
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hK.le)
      linarith

end core

end RamseyGoldbach.Box

namespace RamseyGoldbach

open Finset Box Sparse

attribute [local irreducible] PiL L1

/-- `σ(L) = (1/2) ∏_{3 ≤ l ≤ L, l prime} (1 - 1/l) = ∏_{p ≤ L} (1 - 1/p)`. -/
noncomputable def SigL (L : ℕ) : ℝ := 1 / 2 * ∏ l ∈ (Finset.Icc 3 L).filter Nat.Prime, (1 - 1 / (l : ℝ))

/-- `G₀ = min (Π(L₁)/32) (σ(L₁) c')`. -/
noncomputable def G0 : ℝ := min (PiL L1 / 32) (SigL L1 * cPrime)

/-- `γ_S = (9/10) G₀`. -/
noncomputable def gammaS : ℝ := G0 * 9 / 10

noncomputable def eps0S : ℝ := G0 / 80040

noncomputable def KpopS : ℝ := G0 / 10

noncomputable def tauDS (D : ℕ) : ℝ := KpopS / (2 * D)

theorem sig_fac {l : ℕ} (hl : l ∈ (Icc 3 L1).filter Nat.Prime) :
    1 - 2 / (l : ℝ) ≤ 1 - 1 / (l : ℝ) ∧ 0 ≤ 1 - 2 / (l : ℝ) ∧ 1 - 1 / (l : ℝ) ≤ 1 := by
  simp only [mem_filter, mem_Icc] at hl
  have h3 : (3 : ℝ) ≤ l := by exact_mod_cast hl.1.1
  have h0 : (0 : ℝ) < l := by linarith
  have h1 : 1 / (l : ℝ) ≤ 2 / (l : ℝ) := by gcongr; norm_num
  have h2 : 2 / (l : ℝ) ≤ 1 := by rw [div_le_one h0]; linarith
  have h4 : 0 ≤ 1 / (l : ℝ) := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

theorem SigL_le_half : SigL L1 ≤ 1 / 2 := by
  unfold SigL
  have : ∏ l ∈ (Icc 3 L1).filter Nat.Prime, (1 - 1 / (l : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun l hl => by have := sig_fac hl; linarith) (fun l hl => (sig_fac hl).2.2)
  linarith

/-- `σ(L₁) ≥ Π(L₁)/2` (termwise). -/
theorem half_PiL_le_SigL : PiL L1 / 2 ≤ SigL L1 := by
  unfold SigL PiL
  have : ∏ l ∈ (Icc 3 L1).filter Nat.Prime, (1 - 2 / (l : ℝ)) ≤
      ∏ l ∈ (Icc 3 L1).filter Nat.Prime, (1 - 1 / (l : ℝ)) :=
    Finset.prod_le_prod₀ (fun l hl => (sig_fac hl).2.1) (fun l hl => (sig_fac hl).1)
  linarith

/-- `σ(L₁) ≤ φ(W)/W` when `4 ∣ W` and the primes of `W` are at most `L₁`. -/
theorem SigL_le_sigma {W : ℕ} [NeZero W] (h4 : 4 ∣ W) (hW : ∀ p ∈ W.primeFactors, p ≤ L1) :
    SigL L1 ≤ ((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) := by
  have hW0 : W ≠ 0 := NeZero.ne W
  have hWr : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero hW0
  have h2 : 2 ∈ W.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by norm_num) h4, hW0⟩
  have htot : ((Nat.totient W : ℕ) : ℝ) = W * ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) := by
    have := Nat.totient_eq_mul_prod_factors W
    have h' : ((Nat.totient W : ℚ) : ℝ) = ((W * ∏ p ∈ W.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [this]
    push_cast at h'
    rw [h']
    congr 1
    exact prod_congr rfl fun p _ => by rw [one_div]
  have hσeq : ((Nat.totient W : ℕ) : ℝ) / W = ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [htot]; field_simp
  rw [card_unitsF_zmod, ZMod.card, hσeq, ← mul_prod_erase _ _ h2]
  unfold SigL
  have hsub : W.primeFactors.erase 2 ⊆ (Icc 3 L1).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp2, hpW⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpW
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by have := hpr.two_le; omega, hW p hpW⟩, hpr⟩
  rw [← prod_sdiff hsub]
  have hA : 0 ≤ ∏ l ∈ W.primeFactors.erase 2, (1 - 1 / (l : ℝ)) :=
    prod_nonneg fun l hl => by have := sig_fac (hsub hl); linarith
  have hB : ∏ l ∈ (Icc 3 L1).filter Nat.Prime \ W.primeFactors.erase 2, (1 - 1 / (l : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun l hl => by have := sig_fac (sdiff_subset hl); linarith)
      (fun l hl => (sig_fac (sdiff_subset hl)).2.2)
  have h12 : (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [h12]
  have := mul_le_mul_of_nonneg_right hB hA
  linarith

theorem G0_ge : 1 / (16 * 10 ^ 11) ≤ G0 := by
  unfold G0 cPrime
  have h1 := PiL_L1_ge
  have h2 := half_PiL_le_SigL
  refine le_min ?_ ?_
  · linarith
  · nlinarith

theorem G0_le : G0 ≤ 1 / 8000 := by
  unfold G0 cPrime
  refine le_trans (min_le_right _ _) ?_
  have := SigL_le_half
  nlinarith

theorem gammaS_pos : 0 < gammaS := by
  unfold gammaS; have := G0_ge
  have : (0 : ℝ) < 1 / (16 * 10 ^ 11) := by norm_num
  linarith

/-- `σ(L₁) ≥ Π(L₁)` (the factor at `l = 3` is `2/3` against `1/3`). -/
theorem PiL_le_SigL : PiL L1 ≤ SigL L1 := by
  unfold SigL PiL
  have h3 : 3 ∈ (Icc 3 L1).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by norm_num [L1]⟩, Nat.prime_three⟩
  rw [← mul_prod_erase _ _ h3, ← mul_prod_erase _ _ h3]
  have hle : ∏ l ∈ ((Icc 3 L1).filter Nat.Prime).erase 3, (1 - 2 / (l : ℝ)) ≤
      ∏ l ∈ ((Icc 3 L1).filter Nat.Prime).erase 3, (1 - 1 / (l : ℝ)) :=
    Finset.prod_le_prod₀ (fun l hl => (sig_fac (erase_subset _ _ hl)).2.1)
      (fun l hl => (sig_fac (erase_subset _ _ hl)).1)
  have hA : 0 ≤ ∏ l ∈ ((Icc 3 L1).filter Nat.Prime).erase 3, (1 - 2 / (l : ℝ)) :=
    prod_nonneg fun l hl => (sig_fac (erase_subset _ _ hl)).2.1
  have e1 : (1 - 2 / ((3 : ℕ) : ℝ)) = 1 / 3 := by norm_num
  have e2 : (1 - 1 / ((3 : ℕ) : ℝ)) = 2 / 3 := by norm_num
  rw [e1, e2]
  linarith

/-- `γ_S ≥ 2 γ_R`: the proved improvement (numerically `γ_S ≈ 50 γ_R`). -/
theorem two_gammaR_le_gammaS : 2 * gammaR ≤ gammaS := by
  unfold gammaS gammaR G0
  have hc' : cPrime = 1 / 4000 := by unfold cPrime; norm_num
  rw [hc']
  have h1 := PiL_le_SigL
  have h0 := PiL_nonneg L1
  have : PiL L1 * (1 / 4000) ≤ min (PiL L1 / 32) (SigL L1 * (1 / 4000)) :=
    le_min (by linarith) (by linarith)
  linarith

theorem gammaR_lt_gammaS : gammaR < gammaS := by
  have h := two_gammaR_le_gammaS
  have h1 := PiL_L1_ge
  have : 0 < gammaR := by
    unfold gammaR cPrime
    have : (0 : ℝ) < PiL L1 := lt_of_lt_of_le (by norm_num) h1
    positivity
  linarith

/-- **Proposition 3.6 with `gammaS`.** -/
def Prop36S : Prop :=
  ∀ Q W Q₂ D : ℕ, ∀ _ : NeZero Q, W * Q₂ = Q → W.Coprime Q₂ → 4 ∣ W → W ≤ D →
    (∀ p ∈ W.primeFactors, p ≤ L1) → (∀ p ∈ Q₂.primeFactors, L1 < p) →
    ∀ (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin 3), (∀ u ∈ Γ, IsUnit u) →
      (1 - eps0S) * (Nat.totient Q : ℝ) ≤ Γ.card →
      (1 / 3 + gammaS) * ((evenClasses Q).card : ℝ) ≤
        (#{c ∈ evenClasses Q | tauDS D * rQ c ≤ monoCount Γ g c} : ℕ)

theorem gainS_arith {G m t s d e : ℝ} (hG : 1 / (16 * 10 ^ 11) ≤ G) (hm : G ≤ m)
    (ht : t ≤ G / 10 / 2) (hse : s + e ≤ 1 / 10 ^ 14) (hd : d ≤ 6 / 10 ^ 33) :
    1 / 3 + G * 9 / 10 ≤ 1 / 3 + m - 2001 * (G / 80040) - t - s - d - e := by
  nlinarith

/-- **Proposition 3.6** (`T^{pop-rob}`), proved. -/
theorem prop36S : Prop36S := by
  classical
  intro Q W Q₂ D _ hWQ hcop h4 hWD hWp hQp Γ g hΓ hcard
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have hQ0 : Q₂ ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have : NeZero W := ⟨hW0⟩
  have : NeZero Q₂ := ⟨hQ0⟩
  have hL1 : (3 : ℕ) ≤ L1 := by norm_num [L1]
  have h2Q : ¬ 2 ∣ Q₂ := fun h => by
    have := hQp 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hQ0⟩); omega
  have h3Q : ¬ 3 ∣ Q₂ := fun h => by
    have := hQp 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, hQ0⟩); omega
  have hc2 : Nat.Coprime 2 Q₂ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2Q
  have hc3 : Nat.Coprime 3 Q₂ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3Q
  have hQ6 : Q₂.Coprime 6 :=
    (Nat.coprime_mul_iff_left.mpr ⟨hc2, hc3⟩ : Nat.Coprime (2 * 3) Q₂).symm
  have h2M : 2 ∣ Q := hWQ ▸ dvd_mul_of_dvd_left (dvd_trans (by norm_num) h4) Q₂
  obtain ⟨S, hk, hpp⟩ := lemmaM W h4
  have hppL : PiL L1 ≤ S.pp := hpp ▸ PiL_le_pp hWp
  have hP0 := PiL_nonneg L1
  have hP1 := PiL_le_one L1
  have hPlo := PiL_L1_ge
  have e : ZMod Q ≃+* ZMod W × ZMod Q₂ :=
    (ZMod.ringEquivCongr hWQ.symm).trans (ZMod.chineseRemainder hcop)
  -- constants
  have hcP : cW = cPrime := by unfold cW cPrime; norm_num
  have hc' : cPrime = 1 / 4000 := by unfold cPrime; norm_num
  have hD : (0 : ℝ) < D := by
    have : 4 ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) h4
    exact_mod_cast (show 0 < D by omega)
  have hWDr : (W : ℝ) ≤ D := by exact_mod_cast hWD
  have hG0 := G0_ge
  have hG1 := G0_le
  have hσ := SigL_le_sigma h4 hWp
  have hK0 : 0 ≤ KpopS := by unfold KpopS; linarith
  have hτ : 0 ≤ tauDS D := by unfold tauDS; positivity
  have hτW : tauDS D * Fintype.card (ZMod W) ≤ KpopS / 2 := by
    rw [ZMod.card]; unfold tauDS; exact tau_mul_le hK0 hD hWDr
  have h2τ : 2 * tauDS D * Fintype.card (ZMod W) ≤ cW := by
    have : KpopS ≤ cW := by
      unfold KpopS; rw [hcP, hc']; linarith
    linarith
  have hε0 : 0 ≤ eps0S := by unfold eps0S; linarith
  have hβ := sum_betaF_le e Γ hΓ hcop hWQ hcard
  have hcore := rcoreS S (colOf e g) (delOf e Γ) hk (le_trans hP0 hppL) hQ6 (small_he hQp)
    (small_hv hQp) hτ h2τ hε0 hβ
  have herr := small_err hQp (N := Q₂)
  have hδ := er_sub_one_le hQp (N := Q₂)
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
  -- popular pairs give popular classes
  have hφ : (0 : ℝ) < (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 := by
    have := totient_pos' (N := Q₂)
    have : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero hQ0
    positivity
  have hpop : ∀ c : ZMod Q, (e c).2 ∈ popSet (colOf e g) (delOf e Γ) (tauDS D) (e c).1 →
      tauDS D * rQ c ≤ monoCount Γ g c := fun c hc => by
    simp only [popSet, mem_filter, mem_univ, true_and] at hc
    rw [sigmaF_eq e Γ hΓ g c, nconv_nu] at hc
    rw [rQ_eq e c]
    have : (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 * (tauDS D * (rR (e c).1 *
        unitPairs (ZMod Q₂) (e c).2)) ≤ (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 * monoCount Γ g c := by
      linarith
    exact le_of_mul_le_mul_left this hφ
  have hcov : ∑ c ∈ evensF (ZMod W),
      ((popSet (colOf e g) (delOf e Γ) (tauDS D) c).card : ℝ) ≤
      (#{c ∈ evenClasses Q | tauDS D * rQ c ≤ monoCount Γ g c} : ℕ) := by
    have hsum : ∑ c ∈ evensF (ZMod W), (popSet (colOf e g) (delOf e Γ) (tauDS D) c).card =
        ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q₂))).filter
          (fun p => p.2 ∈ popSet (colOf e g) (delOf e Γ) (tauDS D) p.1)).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun c _ => ?_
      rw [show popSet (colOf e g) (delOf e Γ) (tauDS D) c =
        univ.filter (fun y => y ∈ popSet (colOf e g) (delOf e Γ) (tauDS D) c) by ext; simp,
        card_filter]
    have hle : ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q₂))).filter
        (fun p => p.2 ∈ popSet (colOf e g) (delOf e Γ) (tauDS D) p.1)).card ≤
        #{c ∈ evenClasses Q | tauDS D * rQ c ≤ monoCount Γ g c} := by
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
  -- conclude
  have hK : (0 : ℝ) < (evensF (ZMod W)).card := by
    exact_mod_cast card_pos.mpr ⟨2 * 1, (mem_evensF _).mpr ⟨1, rfl⟩⟩
  have hQr : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero hQ0
  rw [hcardE]
  have hsumdiv : ((evensF (ZMod W)).card : ℝ)⁻¹ * ∑ c ∈ evensF (ZMod W),
      ((popSet (colOf e g) (delOf e Γ) (tauDS D) c).card : ℝ) / Q₂ =
      (∑ c ∈ evensF (ZMod W), ((popSet (colOf e g) (delOf e Γ) (tauDS D) c).card : ℝ)) /
        ((evensF (ZMod W)).card * Q₂) := by
    rw [← sum_div]; field_simp
  rw [hsumdiv, le_div_iff₀ (by positivity)] at hcore
  have hgain : 1 / 3 + gammaS ≤ 1 / 3 + min (S.pp / 32)
      (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cW) - 2001 * eps0S -
      tauDS D * Fintype.card (ZMod W) - Real.sqrt (energyRatio Q₂ - 1) -
        (energyRatio Q₂ - 1) - e6 Q₂ := by
    unfold gammaS eps0S
    unfold KpopS at hτW
    have hm : G0 ≤ min (S.pp / 32) (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cW) := by
      unfold G0
      rw [hcP]
      refine min_le_min (by linarith) ?_
      rw [hc']; exact mul_le_mul_of_nonneg_right hσ (by norm_num)
    exact gainS_arith hG0 hm hτW herr hδ
  calc _ ≤ (1 / 3 + min (S.pp / 32)
        (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cW) - 2001 * eps0S - tauDS D * Fintype.card (ZMod W) -
        Real.sqrt (energyRatio Q₂ - 1) - (energyRatio Q₂ - 1) - e6 Q₂) *
        ((evensF (ZMod W)).card * Q₂) :=
        mul_le_mul_of_nonneg_right hgain (by positivity)
    _ ≤ _ := hcore
    _ ≤ _ := hcov

end RamseyGoldbach
