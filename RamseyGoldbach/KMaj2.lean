/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRIter
public import RamseyGoldbach.TRMaj2
public import RamseyGoldbach.KIter

@[expose] public section

/-!
# Lemma TR, Step 1 in the form used by the iteration

For the colour parts `f_j ≤ Λ'` with `∑_j f_j = Λ'` on `[0, X]`, and a level kernel `β`
with `β(0) B ≤ δ ≤ 1`:
* `sm_f_leK`: `sm β f_j ≤ 2ϖ`;
* `sum_sm_f_geK`: on a coprime fibre away from the ends, `∑_j sm β f_j ≥ ϖ(1 - 48T/(Vμ) - δ)`.
-/

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

variable {W M' : ℕ} [NeZero W] [NeZero M']

theorem sm_monoK {β : ZMod M' → ℝ} (hβ : ∀ t, 0 ≤ β t) {f g : ZMod (W * M') → ℝ}
    (hfg : ∀ x, f x ≤ g x) (x : ZMod (W * M')) : sm β f x ≤ sm β g x :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hfg _) (hβ t)

theorem exp_neg_le_invK {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 1 / x := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [add_one_le_exp x])

variable {L X : ℕ} {S : Finset (ZMod M')} {A T : ℝ} {d n : ℕ}

/-- The colour parts of `Λ'`. -/
structure ColourPartsK (W M' L X : ℕ) [NeZero W] [NeZero M'] (f : Fin nc → ZMod (W * M') → ℝ) : Prop where
  nonneg : ∀ j x, 0 ≤ f j x
  le : ∀ j x, f j x ≤ lamG (W := W) (M' := M') L X x
  sum : ∀ x, ∑ j, f j x = lamG (W := W) (M' := M') L X x

theorem sm_f_leK {f : Fin nc → ZMod (W * M') → ℝ} (hf : ColourPartsK W M' L X f)
    (hWL : ∀ p, p.Prime → p ∣ W → p ≤ L) (hW2 : 2 ≤ W) (hWX : W ≤ X) (hXM : X < W * M')
    (hT1 : 1 ≤ T) (hTM : 2 * T ≤ M') (hA : 0 ≤ A) (hn : 0 < n) (hd : S.card ≤ d)
    {B δ : ℝ} (hB : 0 ≤ B) (hP : FibreUniform W L X B) (hδ : δ ≤ 1)
    (hBδ : B / (muL d A n * T) ≤ δ) (j : Fin nc) (x : ZMod (W * M')) :
    sm (betaK S A T) (f j) x ≤ 2 * varpi W := by
  have hT : 0 < T := by linarith
  have h1 := sm_monoK (fun t => (betaK_pos S A T t).le) (hf.le j) x
  have h2 := sm_lamG_le (S := S) (A := A) (T := T) L X hWL hW2 hWX hXM hB hP x
  have h3 : betaK S A T 0 * B ≤ δ := by
    have := betaK_zero_le_mu hT1 hTM hA hn hd (S := S)
    calc betaK S A T 0 * B ≤ 1 / (muL d A n * T) * B := mul_le_mul_of_nonneg_right this hB
      _ = B / (muL d A n * T) := by ring
      _ ≤ δ := hBδ
  have hϖ := varpi_pos (W := W) (by omega)
  nlinarith

theorem sum_sm_f_geK {f : Fin nc → ZMod (W * M') → ℝ} (hf : ColourPartsK W M' L X f)
    (hW2 : 2 ≤ W) (hWX : W ≤ X) (hXM : X < W * M')
    (hT1 : 1 ≤ T) (hTM : 2 * T ≤ M') (hA : 0 ≤ A) (hn : 0 < n) (hd : S.card ≤ d)
    {B δ : ℝ} (hB : 0 ≤ B) (hP : FibreUniform W L X B)
    (hBδ : B / (muL d A n * T) ≤ δ) (x : ZMod (W * M')) (hcop : Nat.Coprime (x.val % W) W)
    (V : ℕ) (hV0 : 0 < V) (hV1 : V ≤ x.val / W) (hV2 : x.val / W + V ≤ (X - x.val % W) / W) :
    varpi W * (1 - 48 * T / (V * muL d A n) - δ) ≤ ∑ j, sm (betaK S A T) (f j) x := by
  have hT : 0 < T := by linarith
  have hμ := muL_pos d A hn
  rw [← sm_sum]
  have e : (fun y => ∑ j, f j y) = lamG (W := W) (M' := M') L X := funext hf.sum
  rw [e]
  refine le_trans ?_ (sm_lamG_ge (S := S) L X hW2 hWX hXM hP x hcop V hV1 hV2)
  have hϖ := varpi_pos (W := W) (by omega)
  refine mul_le_mul_of_nonneg_left ?_ hϖ.le
  have htail := sum_tail_le_mu hT1 hTM hA hn hd (S := S) (V : ℝ)
  have hV : (0 : ℝ) < V := by exact_mod_cast hV0
  have hexp : exp (-(V : ℝ) / (4 * T)) ≤ 4 * T / V := by
    have := exp_neg_le_invK (x := (V : ℝ) / (4 * T)) (by positivity)
    rw [neg_div]; refine this.trans (le_of_eq ?_); field_simp
  have h12 : 12 * exp (-(V : ℝ) / (4 * T)) / muL d A n ≤ 48 * T / (V * muL d A n) := by
    rw [div_le_div_iff₀ hμ (by positivity)]
    have := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 12)
    calc 12 * exp (-(V : ℝ) / (4 * T)) * (V * muL d A n) ≤ 12 * (4 * T / V) * (V * muL d A n) := by
          gcongr
      _ = 48 * T * muL d A n := by field_simp; ring
  have h3 : betaK S A T 0 * B ≤ δ := by
    have := betaK_zero_le_mu hT1 hTM hA hn hd (S := S)
    calc betaK S A T 0 * B ≤ 1 / (muL d A n * T) * B := mul_le_mul_of_nonneg_right this hB
      _ = B / (muL d A n * T) := by ring
      _ ≤ δ := hBδ
  linarith

end RamseyGoldbach.TR

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel

variable {M' : ℕ} [NeZero M']

/-- The defect bound of Step 3 in level form. -/
theorem Zbound_muK {S S' : Finset (ZMod M')} {A A' T T' ρ : ℝ} {d d' n' : ℕ}
    (hT : 0 < T) (hA : 0 ≤ A) (hT'1 : 1 ≤ T') (hT'M : 2 * T' ≤ M') (hA' : 0 ≤ A') (hn' : 0 < n')
    (hd : S.card ≤ d) (hd' : S'.card ≤ d') (h2 : 2 * T' ≤ T) (hS : S ⊆ S') (hρ : 0 ≤ ρ) :
    Zdef S S' A A' T T' ≤
      exp (π * A * d * ρ) * (480 * T' / (T * muL d' A' n' ^ 2)) + (exp (π * A * d * ρ) - 1) +
        exp (π * A * d / 2) * (72 * exp (-A' * ρ ^ 2) / muL d' A' n' ^ 2) := by
  have hT' : 0 < T' := by linarith
  have hZ := Zbound hT hA hT' hA' h2 hS hρ
  have hμ := muL_pos d' A' hn'
  have hZw := Zw_ge_mu hT'1 hT'M hA' hn' hd'
  have hZw0 := Zw_pos S' A' T'
  have hdR : (S.card : ℝ) ≤ d := by exact_mod_cast hd
  have hc : exp (π * A * S.card * ρ) ≤ exp (π * A * d * ρ) := by
    apply exp_le_exp.mpr; have : 0 ≤ π * A := by positivity
    have := mul_le_mul_of_nonneg_left hdR this
    nlinarith
  have hc2 : exp (π * A * S.card / 2) ≤ exp (π * A * d / 2) := by
    apply exp_le_exp.mpr; have : 0 ≤ π * A := by positivity
    have := mul_le_mul_of_nonneg_left hdR this
    linarith
  have hsq : (muL d' A' n' * T') ^ 2 ≤ Zw S' A' T' ^ 2 := pow_le_pow_left₀ (by positivity) hZw 2
  have t1 : 2 * (4 * T' * (2 + 8 * T') / T) * (2 + 4 * T') / Zw S' A' T' ^ 2 ≤
      480 * T' / (T * muL d' A' n' ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : 2 * (4 * T' * (2 + 8 * T') / T) * (2 + 4 * T') * (T * muL d' A' n' ^ 2) =
        8 * T' * (2 + 8 * T') * (2 + 4 * T') * muL d' A' n' ^ 2 := by field_simp; ring
    rw [e1]
    have h3 : (2 + 8 * T') * (2 + 4 * T') ≤ 60 * T' ^ 2 := by nlinarith
    have h4 : 480 * T' * Zw S' A' T' ^ 2 ≥ 480 * T' * (muL d' A' n' * T') ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 * T' * muL d' A' n' ^ 2)]
  have t3 : 2 * exp (-A' * ρ ^ 2) * (2 + 4 * T') ^ 2 / Zw S' A' T' ^ 2 ≤
      72 * exp (-A' * ρ ^ 2) / muL d' A' n' ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (2 + 4 * T') ^ 2 ≤ 36 * T' ^ 2 := by nlinarith
    have he := exp_pos (-A' * ρ ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 72 * exp (-A' * ρ ^ 2)),
      mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * exp (-A' * ρ ^ 2) * muL d' A' n' ^ 2)]
  have p1 : 0 ≤ 2 * (4 * T' * (2 + 8 * T') / T) * (2 + 4 * T') / Zw S' A' T' ^ 2 := by positivity
  have p3 : 0 ≤ 2 * exp (-A' * ρ ^ 2) * (2 + 4 * T') ^ 2 / Zw S' A' T' ^ 2 := by positivity
  refine hZ.trans ?_
  gcongr

end RamseyGoldbach.TR
