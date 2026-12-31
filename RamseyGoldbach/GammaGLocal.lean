module

public import RamseyGoldbach.GammaSLocal
public import RamseyGoldbach.TheoremT
public import RamseyGoldbach.TheoremWG

@[expose] public section

/-!
# A larger three-colour gain from Green–Ruzsa: `gammaG` (30 Dec 2026)

Prop 3.6 as in `GammaSLocal.lean` (seat B2's Claim 1: keep `σ = φ(W)/W`), with Theorem W replaced
by `theoremWG` (`TheoremWG.lean`, gain `cG = 1/360` instead of `c' = 1/4000`, Green–Ruzsa
Prop. 6.1 as the named hypothesis `GreenRuzsa61`) and the smooth/rough split at `L₂ = 2²³`
instead of `L₁ = 10¹⁶`.

* `rfibre_boundG`, `rcoreG`: the box-level statement, with an abstract fibre theorem
  (gain `cG` for fibres of density in `[0.333, 23/24]` at threshold `c'`).
* `prop36G (hGR : GreenRuzsa61) : Prop36G`: Proposition 3.6 with
  `gammaG = (49/50) min (Π(L₂)/32) (σ(L₂) cG) − 6·10⁻⁶` (the last term covers `η^{1/2} + η + e₆` at `L₂`).
-/

namespace RamseyGoldbach.Box

open Finset Sparse

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

section fibreG

variable (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop)

/-- **Steps 3–4(a), robust, with an abstract fibre theorem (gain `cG`).** -/
theorem rfibre_boundG (hWG : ∀ a : ZMod N → ℝ, (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) → 333 / 1000 ≤ mean a →
      mean a ≤ 23 / 24 → mean a + cG ≤ (#{z : ZMod N | cW ≤ nconv a a z} : ℝ) / N)
    {x : R} (hx : IsUnit x) :
    (if ∃ j, 23 / 24 < mean (rfib col del j x) then -e6 N
      else if betaF del x ≤ 1 / 1000 then cG else -1) - (energyRatio N - 1) ≤
      ((tSet col del x).card : ℝ) / N - rSx col del x := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ (fun j => mean (rfib col del j x)) univ_nonempty
  set α := fun j => mean (rfib col del j x)
  have hα0 : ∀ j, 0 ≤ α j := fun j => mean_rfib_nonneg col del j x
  have hsum : ∑ j, α j = 1 - betaF del x := sum_mean_rfib_unit col del hx
  have hsum1 : ∑ j, α j ≤ 1 := sum_mean_rfib_le col del x
  set m := α j₀
  have hm0 : 0 ≤ m := hα0 j₀
  have hS : rSx col del x ≤ m := by
    unfold rSx
    calc ∑ j, mean (rfib col del j x) ^ 2 ≤ ∑ j, m * α j :=
          sum_le_sum fun j _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hj₀ j (mem_univ _)) (hα0 j)
      _ = m * ∑ j, α j := by rw [mul_sum]
      _ ≤ m := by nlinarith
  have hm1 : m ≤ 1 := (single_le_sum (fun j _ => hα0 j) (mem_univ j₀)).trans hsum1
  have hm3 : ∑ j, α j ≤ 3 * m := by
    have : ∑ j, α j ≤ ∑ _j : Fin 3, m := sum_le_sum fun j _ => hj₀ j (mem_univ _)
    simp at this; linarith
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsub : ((#{z : ZMod N | cW ≤ nconv (rfib col del j₀ x) (rfib col del j₀ x) z} : ℕ) : ℝ) -
      (#{z : ZMod N | 2 < nconv (nu N) (nu N) z} : ℕ) ≤ (tSet col del x).card := by
    have : #{z : ZMod N | cW ≤ nconv (rfib col del j₀ x) (rfib col del j₀ x) z} ≤
        (tSet col del x).card + #{z : ZMod N | 2 < nconv (nu N) (nu N) z} := by
      refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and] at hz
      simp only [mem_union, tSet, mem_filter, mem_univ, true_and]
      by_cases h2 : nconv (nu N) (nu N) z ≤ 2
      · exact Or.inl ⟨⟨j₀, hz⟩, h2⟩
      · exact Or.inr (not_le.mp h2)
    have := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at this; linarith
  have hdiv : ((#{z : ZMod N | cW ≤ nconv (rfib col del j₀ x) (rfib col del j₀ x) z} : ℕ) : ℝ) / N -
      (energyRatio N - 1) ≤ ((tSet col del x).card : ℝ) / N := by
    have h2 := measure_nconv_gt_two_le (N := N)
    have : ((#{z : ZMod N | cW ≤ nconv (rfib col del j₀ x) (rfib col del j₀ x) z} : ℕ) : ℝ) / N -
        (#{z : ZMod N | 2 < nconv (nu N) (nu N) z} : ℕ) / N ≤ ((tSet col del x).card : ℝ) / N := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right hsub hN.le
    linarith
  have htN : (0 : ℝ) ≤ ((tSet col del x).card : ℝ) / N := by positivity
  have hcnt0 : (0 : ℝ) ≤ ((#{z : ZMod N | cW ≤ nconv (rfib col del j₀ x) (rfib col del j₀ x) z} : ℕ) : ℝ) / N := by
    positivity
  split_ifs with hbig hβ
  · obtain ⟨j, hj⟩ := hbig
    have hm : 23 / 24 < mean (rfib col del j₀ x) := lt_of_lt_of_le hj (hj₀ j (mem_univ _))
    have := step4a (fun y => rfib_nonneg col del j₀ x y) (fun y => rfib_le col del j₀ x y) hm
    unfold e6; linarith
  · push Not at hbig
    have hm333 : 333 / 1000 ≤ mean (rfib col del j₀ x) := by
      show 333 / 1000 ≤ m; linarith
    have := hWG _ (fun y => rfib_nonneg col del j₀ x y) (fun y => rfib_le col del j₀ x y)
      hm333 (hbig j₀)
    linarith
  · linarith


end fibreG

section coreG

variable (S : BoxSys R) (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop)

/-- **Proposition 3.6 at box level, keeping `σ = |U|/|R|`, fibre gain `cG`.** -/
theorem rcoreG (hk : S.k₀ = 2) (hpp : 0 ≤ S.pp) (hWG : ∀ a : ZMod N → ℝ, (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) → 333 / 1000 ≤ mean a →
      mean a ≤ 23 / 24 → mean a + cG ≤ (#{z : ZMod N | cW ≤ nconv a a z} : ℝ) / N)
    {τ ε₀ : ℝ} (hτ : 0 ≤ τ) (h2τ : 2 * τ * Fintype.card R ≤ cW) (hε₀ : 0 ≤ ε₀)
    (hβ : ∑ x ∈ unitsF R, betaF del x ≤ ε₀ * (unitsF R).card) :
    1 / 3 + min (S.pp / 32) (((unitsF R).card : ℝ) / Fintype.card R * cG) - 2001 * ε₀ - τ * Fintype.card R - Real.sqrt (energyRatio N - 1) -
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
  have hcW : cG = 1 / 360 := rfl
  have he6 := e6_nonneg (N := N)
  have hf : ∑ x ∈ U, f x ≥ ((U.card : ℝ) - H.card) * cG - Bd.card * (1 + cG) -
      H.card * e6 N - U.card * δ := by
    have hpt : ∀ x ∈ U, (if ∃ j, 23 / 24 < mean (rfib col del j x) then -e6 N
        else if betaF del x ≤ 1 / 1000 then cG else -1) - δ ≤ f x := fun x hx =>
      rfibre_boundG col del hWG ((mem_unitsF R).mp hx)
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
    have : (-1 : ℝ) = cG - (1 + cG) := by ring
    nlinarith
  -- numerics
  have hUr : (U.card : ℝ) ≤ r := by
    show (U.card : ℝ) ≤ (Fintype.card R : ℝ); exact_mod_cast card_le_univ U
  have hHU : (H.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hH0 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  set h := (H.card : ℝ) / U.card
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 := by rw [div_le_one hu]; exact hHU
  have hfr : (U.card - H.card) * cG / r = U.card / r * cG * (1 - h) := by
    simp only [h]; field_simp
  have hBr : Bd.card * (1 + cG) / r ≤ 2000 * ε₀ := by
    rw [div_le_iff₀ hr]
    have : (1 + cG) ≤ 2 := by rw [hcW]; norm_num
    have hB0 : (0 : ℝ) ≤ Bd.card := Nat.cast_nonneg _
    calc Bd.card * (1 + cG) ≤ (1000 * (ε₀ * U.card)) * 2 :=
          mul_le_mul hBd this (by rw [hcW]; norm_num) (by positivity)
      _ ≤ 2000 * ε₀ * r := by nlinarith
  have hHr : H.card * e6 N / r ≤ e6 N := by rw [div_le_iff₀ hr]; nlinarith
  have hUδ : U.card * δ / r ≤ δ := by rw [div_le_iff₀ hr]; nlinarith
  have hgain : min (S.pp / 32) ((U.card : ℝ) / r * cG) ≤
      S.pp / 32 * h + U.card / r * cG * (1 - h) := by
    have h1 : min (S.pp / 32) ((U.card : ℝ) / r * cG) * h ≤ S.pp / 32 * h :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hh0
    have h2 : min (S.pp / 32) ((U.card : ℝ) / r * cG) * (1 - h) ≤ U.card / r * cG * (1 - h) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    linarith
  have hfdiv : (∑ x ∈ U, f x) / r ≥ ((U.card : ℝ) - H.card) * cG / r - Bd.card * (1 + cG) / r -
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
  have hfin : 1 / 3 + min (S.pp / 32) ((U.card : ℝ) / r * cG) - 2001 * ε₀ - τ * r - η - δ - e6 N ≤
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

end coreG

end RamseyGoldbach.Box

namespace RamseyGoldbach

open Finset Box Sparse

theorem L2_ge : 2 ≤ L2 := by norm_num [L2]

/-! ## Generic forms of the `σ`, `Π` comparisons -/

theorem sig_facL {L l : ℕ} (hl : l ∈ (Icc 3 L).filter Nat.Prime) :
    1 - 2 / (l : ℝ) ≤ 1 - 1 / (l : ℝ) ∧ 0 ≤ 1 - 2 / (l : ℝ) ∧ 1 - 1 / (l : ℝ) ≤ 1 := by
  simp only [mem_filter, mem_Icc] at hl
  have h3 : (3 : ℝ) ≤ l := by exact_mod_cast hl.1.1
  have h0 : (0 : ℝ) < l := by linarith
  have h1 : 1 / (l : ℝ) ≤ 2 / (l : ℝ) := by gcongr; norm_num
  have h2 : 2 / (l : ℝ) ≤ 1 := by rw [div_le_one h0]; linarith
  have h4 : 0 ≤ 1 / (l : ℝ) := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

theorem SigL_le_half' (L : ℕ) : SigL L ≤ 1 / 2 := by
  unfold SigL
  have : ∏ l ∈ (Icc 3 L).filter Nat.Prime, (1 - 1 / (l : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun l hl => by have := sig_facL hl; linarith) (fun l hl => (sig_facL hl).2.2)
  linarith

theorem SigL_nonneg' (L : ℕ) : 0 ≤ SigL L := by
  unfold SigL
  have : 0 ≤ ∏ l ∈ (Icc 3 L).filter Nat.Prime, (1 - 1 / (l : ℝ)) :=
    prod_nonneg fun l hl => by have := sig_facL hl; linarith
  linarith

/-- `σ(L) ≤ φ(W)/W` when `4 ∣ W` and the primes of `W` are at most `L`. -/
theorem SigL_le_sigmaL {L W : ℕ} [NeZero W] (h4 : 4 ∣ W) (hW : ∀ p ∈ W.primeFactors, p ≤ L) :
    SigL L ≤ ((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) := by
  have hW0 : W ≠ 0 := NeZero.ne W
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
  have hsub : W.primeFactors.erase 2 ⊆ (Icc 3 L).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp2, hpW⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpW
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by have := hpr.two_le; omega, hW p hpW⟩, hpr⟩
  rw [← prod_sdiff hsub]
  have hA : 0 ≤ ∏ l ∈ W.primeFactors.erase 2, (1 - 1 / (l : ℝ)) :=
    prod_nonneg fun l hl => by have := sig_facL (hsub hl); linarith
  have hB : ∏ l ∈ (Icc 3 L).filter Nat.Prime \ W.primeFactors.erase 2, (1 - 1 / (l : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun l hl => by have := sig_facL (sdiff_subset hl); linarith)
      (fun l hl => (sig_facL (sdiff_subset hl)).2.2)
  have h12 : (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [h12]
  have := mul_le_mul_of_nonneg_right hB hA
  linarith

theorem PiL_le_ppL {L W : ℕ} (hW : ∀ p ∈ W.primeFactors, p ≤ L) :
    PiL L ≤ ∏ l ∈ W.primeFactors.erase 2, (1 - 2 / (l : ℝ)) := by
  unfold PiL
  have hsub : W.primeFactors.erase 2 ⊆ (Icc 3 L).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp2, hpW⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpW
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by have := hpr.two_le; omega, hW p hpW⟩, hpr⟩
  rw [← prod_sdiff hsub]
  have hA : 0 ≤ ∏ l ∈ W.primeFactors.erase 2, (1 - 2 / (l : ℝ)) :=
    prod_nonneg fun l hl => (sig_facL (hsub hl)).2.1
  have hB : ∏ l ∈ (Icc 3 L).filter Nat.Prime \ W.primeFactors.erase 2, (1 - 2 / (l : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun l hl => (sig_facL (sdiff_subset hl)).2.1)
      (fun l hl => by have := sig_facL (sdiff_subset hl); linarith)
  nlinarith

/-! ## The error terms at `L₂ = 2²³` -/

theorem s3Bound_L2 : s3Bound L2 ≤ 36 / 10 ^ 16 := by
  norm_num [s3Bound, L2]

section smallG

variable {N : ℕ} [NeZero N] (hP : ∀ p ∈ N.primeFactors, L2 < p)
include hP

theorem er_sub_one_le2 : energyRatio N - 1 ≤ 72 / 10 ^ 16 := by
  have h := energyRatio_le_exp_s3Bound (L := L2) (by norm_num [L2]) (NeZero.ne N) hP
  have hs := s3Bound_L2
  have hs0 : 0 ≤ s3Bound L2 := by unfold s3Bound; positivity
  have := exp_le_one_add_two_mul hs0 (by linarith)
  linarith

theorem er_mul_le2 : energyRatio N * (energyRatio N - 1) ≤ 73 / 10 ^ 16 := by
  have h1 := er_sub_one_le2 hP
  have h0 := energyRatio_ge_one (N := N)
  nlinarith

theorem small_he2 :
    Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 3 / 10000 := by
  apply sqrt_le_of_le_sq (by norm_num)
  apply sqrt_le_of_le_sq (by norm_num)
  have := er_mul_le2 hP
  linarith

theorem small_hv2 (a : ZMod N → ℝ) (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x) :
    Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 83 / 100000 := by
  have hV := lemmaV_explicit (L := L2) (by norm_num [L2]) hP h0 h1
  have hs := s3Bound_L2
  have hs0 : 0 ≤ s3Bound L2 := by unfold s3Bound; positivity
  have hm0 : 0 ≤ mean a := by
    unfold mean; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => h0 x)
  have hm1 : mean a ≤ 1 := by
    have : mean a ≤ mean (nu N) := by
      unfold mean
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h1 x) (by positivity)
    rwa [mean_nu] at this
  have e4 := exp_le_one_add_two_mul (x := 4 * s3Bound L2) (by positivity) (by linarith)
  have e1 := exp_le_one_add_two_mul hs0 (by linarith)
  have e26 := exp_le_one_add_two_mul (x := 26 * s3Bound L2) (by positivity) (by linarith)
  have hsq : Real.sqrt (Real.exp (s3Bound L2) * (Real.exp (26 * s3Bound L2) - 1)) ≤
      44 / 10 ^ 8 := by
    apply sqrt_le_of_le_sq (by norm_num)
    have : 0 ≤ Real.exp (26 * s3Bound L2) - 1 := by
      have := Real.add_one_le_exp (26 * s3Bound L2); nlinarith
    calc _ ≤ (1 + 2 * s3Bound L2) * (2 * (26 * s3Bound L2)) := by
          apply mul_le_mul e1 (by linarith) this (by positivity)
      _ ≤ _ := by nlinarith
  have hfirst : mean a ^ 2 * (Real.exp (4 * s3Bound L2) - 1) ≤ 1 / 10 ^ 13 := by
    have : mean a ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ Real.exp (4 * s3Bound L2) - 1 := by
      have := Real.add_one_le_exp (4 * s3Bound L2); nlinarith
    nlinarith
  apply sqrt_le_of_le_sq (by norm_num)
  linarith

theorem small_err2 :
    Real.sqrt (energyRatio N - 1) + e6 N ≤ 59 / 10 ^ 7 := by
  have h1 := er_sub_one_le2 hP
  have h2 := er_mul_le2 hP
  have h0 := energyRatio_ge_one (N := N)
  have s1 : Real.sqrt (energyRatio N - 1) ≤ 9 / 10 ^ 8 :=
    sqrt_le_of_le_sq (by norm_num) (by linarith)
  have s2 : Real.sqrt (energyRatio N * (energyRatio N - 1)) ≤ 86 / 10 ^ 9 :=
    sqrt_le_of_le_sq (by norm_num) (by linarith)
  unfold e6
  linarith

end smallG

/-- **Theorem W with Green–Ruzsa at level `L₂`**, the error hypotheses discharged. -/
theorem theoremWG_L2 (hGR : GreenRuzsa61) {N : ℕ} [NeZero N] (hP : ∀ p ∈ N.primeFactors, L2 < p)
    (a : ZMod N → ℝ) (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x)
    (hm1 : 333 / 1000 ≤ mean a) (hm2 : mean a ≤ 23 / 24) :
    mean a + cG ≤ (#{z : ZMod N | cW ≤ nconv a a z} : ℝ) / N :=
  theoremWG hGR hP h0 h1 hm1 hm2 (small_he2 hP) (small_hv2 hP a h0 h1)

/-! ## The constants -/

/-- `G₀ = min (Π(L₂)/32) (σ(L₂) cG)`. -/
noncomputable def G0G : ℝ := min (PiL L2 / 32) (SigL L2 * cG)

/-- `γ_G = (49/50) G₀ − 6·10⁻⁶`. -/
noncomputable def gammaG : ℝ := G0G * 49 / 50 - 6 / 1000000

noncomputable def eps0G : ℝ := G0G / 200100

noncomputable def KpopG : ℝ := G0G / 50

noncomputable def tauDG (D : ℕ) : ℝ := KpopG / (2 * D)

theorem G0G_nonneg : 0 ≤ G0G := by
  unfold G0G cG
  have := PiL_nonneg L2
  have := SigL_nonneg' L2
  refine le_min (by positivity) (by positivity)

theorem G0G_le : G0G ≤ 1 / 720 := by
  unfold G0G cG
  refine le_trans (min_le_right _ _) ?_
  have := SigL_le_half' L2
  nlinarith

/-- **Proposition 3.6 with `gammaG`.** -/
def Prop36G : Prop :=
  ∀ Q W Q₂ D : ℕ, ∀ _ : NeZero Q, W * Q₂ = Q → W.Coprime Q₂ → 4 ∣ W → W ≤ D →
    (∀ p ∈ W.primeFactors, p ≤ L2) → (∀ p ∈ Q₂.primeFactors, L2 < p) →
    ∀ (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin 3), (∀ u ∈ Γ, IsUnit u) →
      (1 - eps0G) * (Nat.totient Q : ℝ) ≤ Γ.card →
      (1 / 3 + gammaG) * ((evenClasses Q).card : ℝ) ≤
        (#{c ∈ evenClasses Q | tauDG D * rQ c ≤ monoCount Γ g c} : ℕ)

theorem gainG_arith {G m t s d e : ℝ} (hG : 0 ≤ G) (hm : G ≤ m)
    (ht : t ≤ G / 50 / 2) (hse : s + e ≤ 59 / 10 ^ 7) (hd : d ≤ 72 / 10 ^ 16) :
    1 / 3 + (G * 49 / 50 - 6 / 1000000) ≤ 1 / 3 + m - 2001 * (G / 200100) - t - s - d - e := by
  nlinarith

/-- **Proposition 3.6** (`T^{pop-rob}`) with `gammaG`, given Green–Ruzsa. -/
theorem prop36G (hGR : GreenRuzsa61) : Prop36G := by
  classical
  intro Q W Q₂ D _ hWQ hcop h4 hWD hWp hQp Γ g hΓ hcard
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have hQ0 : Q₂ ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne Q hWQ.symm
  have : NeZero W := ⟨hW0⟩
  have : NeZero Q₂ := ⟨hQ0⟩
  have hL2 : (3 : ℕ) ≤ L2 := by norm_num [L2]
  have h2Q : ¬ 2 ∣ Q₂ := fun h => by
    have := hQp 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hQ0⟩); omega
  have hc2 : Nat.Coprime 2 Q₂ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2Q
  have h2M : 2 ∣ Q := hWQ ▸ dvd_mul_of_dvd_left (dvd_trans (by norm_num) h4) Q₂
  obtain ⟨S, hk, hpp⟩ := lemmaM W h4
  have hppL : PiL L2 ≤ S.pp := hpp ▸ PiL_le_ppL hWp
  have hP0 := PiL_nonneg L2
  have e : ZMod Q ≃+* ZMod W × ZMod Q₂ :=
    (ZMod.ringEquivCongr hWQ.symm).trans (ZMod.chineseRemainder hcop)
  have hD : (0 : ℝ) < D := by
    have : 4 ≤ W := Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) h4
    exact_mod_cast (show 0 < D by omega)
  have hWDr : (W : ℝ) ≤ D := by exact_mod_cast hWD
  have hG0 := G0G_nonneg
  have hG1 := G0G_le
  have hσ := SigL_le_sigmaL h4 hWp
  have hK0 : 0 ≤ KpopG := by unfold KpopG; linarith
  have hτ : 0 ≤ tauDG D := by unfold tauDG; positivity
  have hτW : tauDG D * Fintype.card (ZMod W) ≤ KpopG / 2 := by
    rw [ZMod.card]; unfold tauDG; exact tau_mul_le hK0 hD hWDr
  have h2τ : 2 * tauDG D * Fintype.card (ZMod W) ≤ cW := by
    have : KpopG ≤ cW := by
      unfold KpopG cW; linarith
    linarith
  have hε0 : 0 ≤ eps0G := by unfold eps0G; linarith
  have hβ := sum_betaF_le e Γ hΓ hcop hWQ hcard
  have hcore := rcoreG S (colOf e g) (delOf e Γ) hk (le_trans hP0 hppL)
    (fun a h0 h1 hm1 hm2 => theoremWG_L2 hGR hQp a h0 h1 hm1 hm2) hτ h2τ hε0 hβ
  have herr := small_err2 hQp (N := Q₂)
  have hδ := er_sub_one_le2 hQp (N := Q₂)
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
  have hpop : ∀ c : ZMod Q, (e c).2 ∈ popSet (colOf e g) (delOf e Γ) (tauDG D) (e c).1 →
      tauDG D * rQ c ≤ monoCount Γ g c := fun c hc => by
    simp only [popSet, mem_filter, mem_univ, true_and] at hc
    rw [sigmaF_eq e Γ hΓ g c, nconv_nu] at hc
    rw [rQ_eq e c]
    have : (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 * (tauDG D * (rR (e c).1 *
        unitPairs (ZMod Q₂) (e c).2)) ≤ (Q₂ : ℝ) / (Nat.totient Q₂ : ℝ) ^ 2 * monoCount Γ g c := by
      linarith
    exact le_of_mul_le_mul_left this hφ
  have hcov : ∑ c ∈ evensF (ZMod W),
      ((popSet (colOf e g) (delOf e Γ) (tauDG D) c).card : ℝ) ≤
      (#{c ∈ evenClasses Q | tauDG D * rQ c ≤ monoCount Γ g c} : ℕ) := by
    have hsum : ∑ c ∈ evensF (ZMod W), (popSet (colOf e g) (delOf e Γ) (tauDG D) c).card =
        ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q₂))).filter
          (fun p => p.2 ∈ popSet (colOf e g) (delOf e Γ) (tauDG D) p.1)).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun c _ => ?_
      rw [show popSet (colOf e g) (delOf e Γ) (tauDG D) c =
        univ.filter (fun y => y ∈ popSet (colOf e g) (delOf e Γ) (tauDG D) c) by ext; simp,
        card_filter]
    have hle : ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q₂))).filter
        (fun p => p.2 ∈ popSet (colOf e g) (delOf e Γ) (tauDG D) p.1)).card ≤
        #{c ∈ evenClasses Q | tauDG D * rQ c ≤ monoCount Γ g c} := by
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
      ((popSet (colOf e g) (delOf e Γ) (tauDG D) c).card : ℝ) / Q₂ =
      (∑ c ∈ evensF (ZMod W), ((popSet (colOf e g) (delOf e Γ) (tauDG D) c).card : ℝ)) /
        ((evensF (ZMod W)).card * Q₂) := by
    rw [← sum_div]; field_simp
  rw [hsumdiv, le_div_iff₀ (by positivity)] at hcore
  have hgain : 1 / 3 + gammaG ≤ 1 / 3 + min (S.pp / 32)
      (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cG) - 2001 * eps0G -
      tauDG D * Fintype.card (ZMod W) - Real.sqrt (energyRatio Q₂ - 1) -
        (energyRatio Q₂ - 1) - e6 Q₂ := by
    unfold gammaG eps0G
    unfold KpopG at hτW
    have hm : G0G ≤ min (S.pp / 32) (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cG) := by
      unfold G0G
      refine min_le_min (by linarith) ?_
      exact mul_le_mul_of_nonneg_right hσ (by unfold cG; norm_num)
    exact gainG_arith hG0 hm hτW herr hδ
  calc _ ≤ (1 / 3 + min (S.pp / 32)
        (((unitsF (ZMod W)).card : ℝ) / Fintype.card (ZMod W) * cG) - 2001 * eps0G - tauDG D * Fintype.card (ZMod W) -
        Real.sqrt (energyRatio Q₂ - 1) - (energyRatio Q₂ - 1) - e6 Q₂) *
        ((evensF (ZMod W)).card * Q₂) :=
        mul_le_mul_of_nonneg_right hgain (by positivity)
    _ ≤ _ := hcore
    _ ≤ _ := hcov

end RamseyGoldbach
