/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.LemmaPSW

@[expose] public section

/-!
# Lemma P on the major arcs, from the errors in progressions

For `ξ = a/q + η` with `(a, q) = 1`, split `m` by its class `s` mod `q`. On the class `s` the weight
`ϖ⁻¹Λ(Wm + b)` is compared with its mean `ϖ⁻¹κ_s` (`kappaRes`); the difference is controlled by the error
`E` in the prime number theorem for the progression `Ws + b` mod `Wq` (`abs_partial_res_le`, then Abel
summation). What is left is the model sum `∑_s e(sa/q)(ϖ⁻¹κ_s − 1) ∑_{m ≡ s} e(mη)`, whose main part is
`(1/q)(ϖ⁻¹ (Wq/φ(Wq)) G(a, q) − ∑_s e(sa/q)) ∑_m e(mη)`:
* for `q = 1` it vanishes exactly,
* for `q ≥ 2` sharing a prime with `W` it vanishes (`G = 0`, `gaussW_eq_zero`),
* for `q ≥ 2` coprime to `W` it is at most `n/φ(q) ≤ n/L` (`|G| ≤ 1`), as every prime factor of `q` exceeds `L`.
-/

namespace RamseyGoldbach

open Finset Real ArithmeticFunction

/-- `∑_{s < q} e(sa/q) = 0` for `q ≥ 2` and `(a, q) = 1`. -/
theorem sum_eAdd_frac_eq_zero {q a : ℕ} (hq : 2 ≤ q) (ha : Nat.Coprime a q) :
    ∑ s ∈ range q, eAdd ((s : ℝ) * a / q) = 0 := by
  have hq0 : 0 < q := by omega
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  set F : ℕ → ℂ := fun s => eAdd ((s : ℝ) * a / q) with hF
  have hper : ∀ n, F (n + q) = F n := by
    intro n
    simp only [hF]
    refine eAdd_eq_of_sub_eq_int (a : ℤ) ?_
    push_cast; field_simp; ring
  have hshift := sum_range_shift_of_periodic hper 1
  have hz : ∀ s, F (s + 1) = F s * eAdd ((a : ℝ) / q) := by
    intro s; simp only [hF]; rw [← eAdd_add]; congr 1; push_cast; ring
  simp only [hz] at hshift
  rw [← sum_mul] at hshift
  have hne : eAdd ((a : ℝ) / q) ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := exists_int_of_eAdd_eq_one h
    have h1 : (a : ℝ) = q * k := by field_simp at hk; linarith
    have h2 : (q : ℤ) ∣ a := ⟨k, by exact_mod_cast h1⟩
    have h3 : q ∣ a := by exact_mod_cast h2
    have : q ∣ Nat.gcd a q := Nat.dvd_gcd h3 dvd_rfl
    rw [ha] at this
    have := Nat.le_of_dvd one_pos this
    omega
  have : (∑ s ∈ range q, F s) * (eAdd ((a : ℝ) / q) - 1) = 0 := by
    rw [mul_sub, mul_one, hshift, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hne

/-- `φ(q) ≥ L` if `q ≥ 2` is coprime to `W` and every prime `≤ L` divides `W`. -/
theorem le_totient_of_coprime {W L q : ℕ} (hq : 2 ≤ q) (hWq : Nat.Coprime W q)
    (hWL : ∀ p, p.Prime → p ≤ L → p ∣ W) : L ≤ q.totient := by
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p ∣ q := Nat.minFac_dvd q
  have hpL : L < p := by
    by_contra h
    push Not at h
    have hpW := hWL p hp h
    have : p ∣ Nat.gcd W q := Nat.dvd_gcd hpW hpq
    rw [hWq] at this
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one this)
  have h1 : p.totient ∣ q.totient := Nat.totient_dvd_of_dvd hpq
  have h2 : p.totient ≤ q.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) h1
  rw [Nat.totient_prime hp] at h2
  omega

/-- The main term of the model: `‖(1/q)(ϖ⁻¹ ∑_s e(sa/q) κ_s − ∑_s e(sa/q)) ∑_m e(mη)‖ ≤ n/L`. -/
theorem norm_model_main_le {W b q a L n : ℕ} (hW : 0 < W) (hL : 0 < L) (hq : 0 < q) (ha : Nat.Coprime a q)
    (hWL : ∀ p, p.Prime → p ≤ L → p ∣ W) (η : ℝ) :
    ‖((1 : ℂ) / q) * (∑ s ∈ range q, eAdd ((s : ℝ) * a / q) *
        (((((W : ℝ) / W.totient)⁻¹ * kappaRes W b q s - 1 : ℝ)) : ℂ)) *
        ∑ m ∈ range n, eAdd (m * η)‖ ≤ (n : ℝ) / L := by
  have hφW : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hnL : (0 : ℝ) ≤ (n : ℝ) / L := by positivity
  have hsumκ : ∑ s ∈ range q, eAdd ((s : ℝ) * a / q) *
        (((((W : ℝ) / W.totient)⁻¹ * kappaRes W b q s - 1 : ℝ)) : ℂ) =
      ((((W : ℝ) / W.totient)⁻¹ * (((W * q : ℕ) : ℝ) / (W * q).totient) : ℝ) : ℂ) * gaussW W b q a -
        ∑ s ∈ range q, eAdd ((s : ℝ) * a / q) := by
    unfold gaussW
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold kappaRes
    split_ifs <;> push_cast <;> ring
  rw [hsumκ]
  have hnorm : ‖∑ m ∈ range n, eAdd (m * η)‖ ≤ n := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_eAdd]
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · -- `q = 1`: exact cancellation
    have hq1' : q = 1 := by omega
    subst hq1'
    have hG : gaussW W b 1 a = 1 := by unfold gaussW; simpa using eAdd_int 0
    rw [hG]
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, zero_div, mul_one]
    rw [show eAdd 0 = 1 by simpa using eAdd_int 0]
    have : ((W : ℝ) / W.totient)⁻¹ * ((W : ℝ) / W.totient) = 1 := inv_mul_cancel₀ (by positivity)
    simp only [this]
    simpa using hnL
  · rw [sum_eAdd_frac_eq_zero hq2 ha, sub_zero]
    by_cases hWq : Nat.Coprime W q
    · have hφ := Nat.totient_mul hWq
      have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
      have hLq : (L : ℝ) ≤ q.totient := by exact_mod_cast le_totient_of_coprime hq2 hWq hWL
      have hG := norm_gaussW_le_one (b := b) hq hWq ha
      have hcoef : ((W : ℝ) / W.totient)⁻¹ * (((W * q : ℕ) : ℝ) / (W * q).totient) = q / q.totient := by
        rw [hφ]; push_cast; field_simp
      rw [hcoef, norm_mul, norm_mul, norm_mul]
      have h1 : ‖((1 : ℂ) / q)‖ = 1 / q := by
        rw [norm_div, norm_one, Complex.norm_natCast]
      have h2 : ‖(((q : ℝ) / q.totient : ℝ) : ℂ)‖ = q / q.totient := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [h1, h2]
      calc 1 / (q : ℝ) * ((q : ℝ) / q.totient * ‖gaussW W b q a‖) * ‖∑ m ∈ range n, eAdd (m * η)‖
          ≤ 1 / (q : ℝ) * ((q : ℝ) / q.totient * 1) * n := by gcongr
        _ = n / q.totient := by field_simp
        _ ≤ n / L := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hL) hLq
    · obtain ⟨p, hp, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hWq
      have hpa : ¬ p ∣ a := by
        intro hpa
        have : p ∣ Nat.gcd a q := Nat.dvd_gcd hpa hpd.2
        rw [ha] at this
        exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one this)
      rw [gaussW_eq_zero hq hp hpd.2 hpd.1 hpa]
      simpa using hnL

/-- **Lemma P on a major arc, with the progression errors as input.** If `ψ(x; Wq, Ws + b)` is within `E` of
`x/φ(Wq)` for all reduced classes `s < q` and all `x ≤ X`, then for `ξ = a/q + η`,
`‖∑_{m<n} (ϖ⁻¹Λ(Wm + b) − 1) e(mξ)‖ ≤ n/L + q(1 + 2π|η|n)(E + 3Wq + log X + 1)`. -/
theorem norm_major_le {W b q a L n : ℕ} {X E η : ℝ} (hW : 0 < W) (hb1 : 1 ≤ b) (hbW : b < W)
    (hbcop : Nat.Coprime b W) (hL : 0 < L) (hWL : ∀ p, p.Prime → p ≤ L → p ∣ W) (hq : 0 < q)
    (ha : Nat.Coprime a q) (hX : 1 ≤ X) (hnX : ((W * n + b - W : ℕ) : ℝ) ≤ X) (hE0 : 0 ≤ E)
    (hE : ∀ s < q, ∀ x : ℝ, 0 ≤ x → x ≤ X → Nat.Coprime (W * s + b) q →
      |psiRes (W * q) ((W * s + b : ℕ) : ZMod (W * q)) x - x / (W * q).totient| ≤ E) :
    ‖∑ m ∈ range n, ((((W : ℝ) / W.totient)⁻¹ * vonMangoldt (W * m + b) - 1 : ℝ) : ℂ) *
        eAdd (m * ((a : ℝ) / q + η))‖ ≤
      (n : ℝ) / L + q * (1 + 2 * π * |η| * n) * (E + 3 * (W * q) + Real.log X + 1) := by
  set ϖi : ℝ := ((W : ℝ) / W.totient)⁻¹ with hϖi
  have hφW : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  have hφWle : (W.totient : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hϖ0 : 0 ≤ ϖi := by positivity
  have hϖ1 : ϖi ≤ 1 := by
    rw [hϖi, inv_div]; exact div_le_one_of_le₀ hφWle hWr.le
  have hWq : 0 < W * q := Nat.mul_pos hW hq
  set κ' : ℕ → ℝ := fun s => ϖi * kappaRes W b q s - 1 with hκ'
  set T : ℝ := 1 + 2 * π * |η| * n with hT
  have hT0 : 0 ≤ 2 * π * |η| * n := by positivity
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX
  rw [sum_mul_eAdd_split hq]
  -- split each inner sum
  set A : ℂ := ∑ s ∈ range q, eAdd ((s : ℝ) * a / q) * ((ϖi : ℂ) *
      ∑ m ∈ (range n).filter (fun m => m % q = s),
        ((vonMangoldt (W * m + b) - kappaRes W b q s : ℝ) : ℂ) * eAdd (m * η)) with hA
  set B : ℂ := ∑ s ∈ range q, eAdd ((s : ℝ) * a / q) * (κ' s : ℂ) *
      ∑ m ∈ (range n).filter (fun m => m % q = s), eAdd (m * η) with hB
  set Mn : ℂ := ((1 : ℂ) / q) * (∑ s ∈ range q, eAdd ((s : ℝ) * a / q) * (κ' s : ℂ)) *
      ∑ m ∈ range n, eAdd (m * η) with hMn
  have hsplit : ∑ s ∈ range q, eAdd ((s : ℝ) * a / q) *
      ∑ m ∈ (range n).filter (fun m => m % q = s),
        (((W : ℝ) / W.totient)⁻¹ * vonMangoldt (W * m + b) - 1 : ℝ) * eAdd (m * η) = A + B := by
    rw [hA, hB, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_assoc (eAdd _), ← mul_add]
    congr 1
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [hκ', hϖi]; push_cast; ring
  rw [hsplit]
  -- the progression part
  have hAle : ‖A‖ ≤ q * T * (E + 2 * (W * q) + Real.log X) := by
    rw [hA]
    refine (norm_sum_le _ _).trans ?_
    have hone : ∀ s ∈ range q, ‖eAdd ((s : ℝ) * a / q) * ((ϖi : ℂ) *
        ∑ m ∈ (range n).filter (fun m => m % q = s),
          ((vonMangoldt (W * m + b) - kappaRes W b q s : ℝ) : ℂ) * eAdd (m * η))‖ ≤
        T * (E + 2 * (W * q) + Real.log X) := by
      intro s hs
      have hs' : s < q := mem_range.mp hs
      rw [norm_mul, norm_eAdd, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hϖ0]
      set d : ℕ → ℂ := fun m => if m % q = s then ((vonMangoldt (W * m + b) - kappaRes W b q s : ℝ) : ℂ) else 0
      have hd : ∑ m ∈ (range n).filter (fun m => m % q = s),
          ((vonMangoldt (W * m + b) - kappaRes W b q s : ℝ) : ℂ) * eAdd (m * η) =
          ∑ m ∈ range n, d m * eAdd (m * η) := by
        rw [sum_filter]; refine sum_congr rfl fun m _ => ?_
        simp only [d]; split_ifs <;> simp
      rw [hd]
      have hpart : ∀ k ≤ n, ‖∑ m ∈ range k, d m‖ ≤ E + 2 * (W * q) + Real.log X := by
        intro k hk
        have : ∑ m ∈ range k, d m = ((∑ m ∈ (range k).filter (fun m => m % q = s),
            (vonMangoldt (W * m + b) - kappaRes W b q s) : ℝ) : ℂ) := by
          rw [sum_filter, Complex.ofReal_sum]
          refine sum_congr rfl fun m _ => ?_
          simp only [d]; split_ifs <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs]
        exact abs_partial_res_le hW hb1 hbW hbcop hq hs' hX hnX hE0 (hE s hs') k hk
      have := norm_sum_mul_eAdd_le_of_partial (η := η) hpart
      have hE' : 0 ≤ E + 2 * (W * q) + Real.log X := by positivity
      calc ϖi * ‖∑ m ∈ range n, d m * eAdd (m * η)‖ ≤ 1 * (T * (E + 2 * (W * q) + Real.log X)) := by
            gcongr
        _ = _ := one_mul _
    refine (sum_le_sum hone).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]; ring_nf; rfl
  -- the model part
  have hBle : ‖B - Mn‖ ≤ q * (W * q + 1) * T := by
    have h := norm_model_sub_le hq κ' n a η
    refine h.trans ?_
    gcongr
    have : ∀ s ∈ range q, |κ' s| ≤ W * q + 1 := by
      intro s _
      have h1 := kappaRes_nonneg W b q s
      have h2 := kappaRes_le (b := b) (s := s) hWq
      push_cast at h2
      simp only [hκ']
      rw [abs_le]; constructor
      · nlinarith
      · nlinarith
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have hMle : ‖Mn‖ ≤ (n : ℝ) / L := by
    rw [hMn]; exact norm_model_main_le hW hL hq ha hWL η
  calc ‖A + B‖ = ‖A + (B - Mn) + Mn‖ := by ring_nf
    _ ≤ ‖A‖ + ‖B - Mn‖ + ‖Mn‖ := norm_add₃_le
    _ ≤ q * T * (E + 2 * (W * q) + Real.log X) + q * (W * q + 1) * T + n / L := by gcongr
    _ = _ := by ring

end RamseyGoldbach
