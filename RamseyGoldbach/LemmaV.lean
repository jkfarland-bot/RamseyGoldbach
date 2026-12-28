module

public import RamseyGoldbach.EPop

@[expose] public section

/-!
# Lemma V, structural part: three sieve weights cost nothing on average

`NOTE_THETA3_v1_1` §3.1. On `G = ZMod N` let `0 ≤ a ≤ ν`, `m = 𝔼a`, and
`𝒮(c₁,t,c₄) = 𝔼ₓ a(x) ν(c₁-x) ν(x+t) ν(c₄-x)`. With `g(s) = 𝔼ᵤ ν(u)ν(u+s)` and `w = g³`:

* `𝔼 𝒮 = m`;
* `𝔼 𝒮² = 𝔼_{x,x'} a(x) a(x') w(x-x')`;
* `Var 𝒮 ≤ m² (𝔼w - 1) + ((1+η) · Var w)^{1/2}`.

This is the note's `Var 𝒮 ≤ m² A_V + B_V` with `A_V ≥ ŵ(0) - 1 = 𝔼w - 1` and
`B_V = ((1+η) Σ)^{1/2}`, `Σ = ∑_{χ≠0} ŵ(χ)² = Var w`. The note's Fourier step
(Cauchy–Schwarz against `∑|â|⁴ ≤ 1+η`) is done in physical space, as for (F2).
The explicit evaluation of `𝔼w` and `Var w` by local factors is a separate step.
-/

namespace RamseyGoldbach.Sparse

open Finset

variable {N : ℕ} [NeZero N]

/-- `g(s) = 𝔼ᵤ ν(u) ν(u+s)`. -/
noncomputable def gnu (N : ℕ) [NeZero N] (s : ZMod N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ y, nu N y * nu N (y + s)

/-- `𝒮(c₁,t,c₄) = 𝔼ₓ a(x) ν(c₁-x) ν(x+t) ν(c₄-x)`. -/
noncomputable def triS (a : ZMod N → ℝ) (c₁ t c₄ : ZMod N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ x, a x * nu N (c₁ - x) * nu N (x + t) * nu N (c₄ - x)

/-- Mean over `G³`. -/
noncomputable def mean3 (F : ZMod N → ZMod N → ZMod N → ℝ) : ℝ :=
  ((N : ℝ) ^ 3)⁻¹ * ∑ c₁, ∑ t, ∑ c₄, F c₁ t c₄

theorem sum_comm3 {α : Type*} [Fintype α] (f : α → α → α → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [sum_comm]; exact sum_congr rfl fun j _ => sum_comm

theorem bracket₁ (x x' : ZMod N) :
    ∑ c, nu N (c - x) * nu N (c - x') = N * gnu N (x - x') := by
  unfold gnu
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul, ← Equiv.sum_comp (Equiv.addRight x)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight]
  congr 2 <;> ring

theorem bracket₂ (x x' : ZMod N) :
    ∑ t, nu N (x + t) * nu N (x' + t) = N * gnu N (x - x') := by
  unfold gnu
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul, ← Equiv.sum_comp (Equiv.subRight x')]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.subRight_apply]
  rw [mul_comm]; congr 2 <;> ring

theorem sum_nu_sub (x : ZMod N) : ∑ c, nu N (c - x) = N := by
  rw [← sum_nu (N := N)]; exact Equiv.sum_comp (Equiv.subRight x) (nu N)

theorem sum_nu_add (x : ZMod N) : ∑ t, nu N (x + t) = N := by
  rw [← sum_nu (N := N)]; exact Equiv.sum_comp (Equiv.addLeft x) (nu N)

/-- `𝔼 𝒮 = m`. -/
theorem mean3_triS (a : ZMod N → ℝ) : mean3 (triS a) = mean a := by
  unfold mean3 triS mean
  simp_rw [← mul_sum]
  have : ∑ c₁, ∑ t, ∑ c₄, ∑ x, a x * nu N (c₁ - x) * nu N (x + t) * nu N (c₄ - x) =
      (N : ℝ) ^ 3 * ∑ x, a x := by
    calc ∑ c₁, ∑ t, ∑ c₄, ∑ x, a x * nu N (c₁ - x) * nu N (x + t) * nu N (c₄ - x)
        = ∑ c₁, ∑ t, ∑ x, a x * nu N (c₁ - x) * nu N (x + t) * N :=
          sum_congr rfl fun c₁ _ => sum_congr rfl fun t _ => by
            rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [← mul_sum, sum_nu_sub]
      _ = ∑ c₁, ∑ x, a x * nu N (c₁ - x) * N * N :=
          sum_congr rfl fun c₁ _ => by
            rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
            rw [← sum_mul, ← mul_sum, sum_nu_add]
      _ = ∑ x, a x * N * N * N := by
            rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
            rw [← sum_mul, ← sum_mul, ← mul_sum, sum_nu_sub]
      _ = (N : ℝ) ^ 3 * ∑ x, a x := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [this]
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

theorem sum3_sq (a : ZMod N → ℝ) :
    ∑ c₁, ∑ t, ∑ c₄, (∑ x, a x * nu N (c₁ - x) * nu N (x + t) * nu N (c₄ - x)) ^ 2 =
      ∑ x, ∑ x', a x * a x' * ((N : ℝ) * gnu N (x - x')) ^ 3 := by
  set F : ZMod N → ZMod N → ZMod N → ZMod N → ℝ :=
    fun c₁ t c₄ x => a x * nu N (c₁ - x) * nu N (x + t) * nu N (c₄ - x)
  calc ∑ c₁, ∑ t, ∑ c₄, (∑ x, F c₁ t c₄ x) ^ 2
      = ∑ c₁, ∑ t, ∑ c₄, ∑ x, ∑ x', F c₁ t c₄ x * F c₁ t c₄ x' := by
        simp_rw [sq, sum_mul_sum]
    _ = ∑ c₁, ∑ t, ∑ x, ∑ x', ∑ c₄, F c₁ t c₄ x * F c₁ t c₄ x' :=
        sum_congr rfl fun c₁ _ => sum_congr rfl fun t _ => sum_comm3 _
    _ = ∑ c₁, ∑ x, ∑ x', ∑ t, ∑ c₄, F c₁ t c₄ x * F c₁ t c₄ x' :=
        sum_congr rfl fun c₁ _ => sum_comm3 (fun t x x' => ∑ c₄, F c₁ t c₄ x * F c₁ t c₄ x')
    _ = ∑ x, ∑ x', ∑ c₁, ∑ t, ∑ c₄, F c₁ t c₄ x * F c₁ t c₄ x' :=
        sum_comm3 (fun c₁ x x' => ∑ t, ∑ c₄, F c₁ t c₄ x * F c₁ t c₄ x')
    _ = ∑ x, ∑ x', a x * a x' * ((N : ℝ) * gnu N (x - x')) ^ 3 := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
        have e : ∀ c₁ t c₄, F c₁ t c₄ x * F c₁ t c₄ x' =
            (a x * a x') * (nu N (c₁ - x) * nu N (c₁ - x')) * (nu N (x + t) * nu N (x' + t)) *
              (nu N (c₄ - x) * nu N (c₄ - x')) := by intros; simp only [F]; ring
        simp_rw [e, ← mul_sum, ← sum_mul, ← mul_sum]
        rw [bracket₁, bracket₂, ← sum_mul, ← mul_sum, bracket₁]
        ring

/-- `𝔼 𝒮² = 𝔼_{x,x'} a(x) a(x') g(x-x')³`. -/
theorem mean3_triS_sq (a : ZMod N → ℝ) :
    mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∑ x', a x * a x' * gnu N (x - x') ^ 3 := by
  unfold mean3 triS
  simp_rw [mul_pow, ← mul_sum, sum3_sq, mul_pow, ← mul_assoc]
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have : ∀ x x' : ZMod N, a x * a x' * (N : ℝ) ^ 3 * gnu N (x - x') ^ 3 =
      (N : ℝ) ^ 3 * (a x * a x' * gnu N (x - x') ^ 3) := fun _ _ => by ring
  simp_rw [this, ← mul_sum]
  field_simp

/-- `∑_z (d ⋆ d̃)(z)² ≤ N³ (1+η)` (unnormalised) for `0 ≤ d ≤ ν`. -/
theorem sum_sq_sconv_refl_le {d : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ d x) (h1 : ∀ x, d x ≤ nu N x) :
    ∑ z, sconv d (fun x => d (-x)) z ^ 2 ≤ (N : ℝ) ^ 3 * energyRatio N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e := mean_nconv_nu_sq (N := N)
  unfold mean at e
  simp_rw [nconv_eq, mul_pow] at e
  rw [← mul_sum] at e
  calc ∑ z, sconv d (fun x => d (-x)) z ^ 2 ≤ ∑ z, sconv (nu N) (nu N) z ^ 2 :=
        sum_le_sum fun z _ => by
          have := sconv_refl_bounds h0 h1 z
          exact pow_le_pow_left₀ this.1 this.2 2
    _ = (N : ℝ) ^ 3 * energyRatio N := by rw [← e]; field_simp

/-- `∑_{x,x'} a(x) a(x') f(x-x') = ∑_s (a ⋆ ã)(s) f(s)`. -/
theorem sum_pair (a f : ZMod N → ℝ) :
    ∑ x, ∑ x', a x * a x' * f (x - x') = ∑ s, sconv a (fun y => a (-y)) s * f s := by
  unfold sconv
  simp_rw [sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun s x => a x * a (-(s - x)) * f s)]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.subLeft x)]
  refine sum_congr rfl fun s _ => ?_
  simp only [Equiv.subLeft_apply, neg_sub, sub_sub_cancel]

/-- **Lemma V (structural form).** For `0 ≤ a ≤ ν`, `m = 𝔼a`, `w = g³`:
`Var 𝒮 = 𝔼𝒮² - m² ≤ m² (𝔼w - 1) + ((1+η) · Var w)^{1/2}`. -/
theorem lemmaV {a : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x) :
    mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2 ≤
      mean a ^ 2 * (mean (fun s => gnu N s ^ 3) - 1) +
        Real.sqrt (energyRatio N *
          (mean (fun s => (gnu N s ^ 3) ^ 2) - mean (fun s => gnu N s ^ 3) ^ 2)) := by
  set w : ZMod N → ℝ := fun s => gnu N s ^ 3
  set W := mean w
  set A : ZMod N → ℝ := sconv a (fun y => a (-y))
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN' : (N : ℝ) ≠ 0 := hN.ne'
  rw [mean3_triS_sq]
  have e1 : ∑ x, ∑ x', a x * a x' * gnu N (x - x') ^ 3 = ∑ s, A s * w s := sum_pair a w
  have e2 : ∑ s, A s = (∑ x, a x) ^ 2 := by
    have := sum_pair a (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [← this, sq, sum_mul_sum]
  have e3 : ∑ s, A s * w s = ∑ s, A s * (w s - W) + W * (∑ x, a x) ^ 2 := by
    rw [← e2, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
  have hm : mean a ^ 2 = ((N : ℝ) ^ 2)⁻¹ * (∑ x, a x) ^ 2 := by
    unfold mean; rw [mul_pow, inv_pow]
  -- the fluctuation term
  have hA := sum_sq_sconv_refl_le h0 h1
  have hW2 : ∑ s, (w s - W) ^ 2 = (N : ℝ) * (mean (fun s => w s ^ 2) - W ^ 2) := by
    have hWdef : W = (N : ℝ)⁻¹ * ∑ s, w s := rfl
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul]
    unfold mean; rw [hWdef]; field_simp; ring
  have fluct : ((N : ℝ) ^ 2)⁻¹ * ∑ s, A s * (w s - W) ≤
      Real.sqrt (energyRatio N * (mean (fun s => w s ^ 2) - W ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    have cs := sum_mul_sq_le_sq_mul_sq univ A (fun s => w s - W)
    have hV0 : 0 ≤ ∑ s, (w s - W) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow]
    calc (((N : ℝ) ^ 2)⁻¹) ^ 2 * (∑ s, A s * (w s - W)) ^ 2
        ≤ (((N : ℝ) ^ 2)⁻¹) ^ 2 * ((N ^ 3 * energyRatio N) * ∑ s, (w s - W) ^ 2) :=
          mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_right hA hV0)) (by positivity)
      _ = energyRatio N * (mean (fun s => w s ^ 2) - W ^ 2) := by rw [hW2]; field_simp
  rw [e1, e3, mul_add, hm]
  have : ((N : ℝ) ^ 2)⁻¹ * (W * (∑ x, a x) ^ 2) - ((N : ℝ) ^ 2)⁻¹ * (∑ x, a x) ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * (∑ x, a x) ^ 2 * (W - 1) := by ring
  linarith

/-- `Var 𝒮 = 𝔼(𝒮 - m)² = 𝔼𝒮² - m²`. -/
theorem mean3_triS_sub_sq (a : ZMod N → ℝ) :
    mean3 (fun c₁ t c₄ => (triS a c₁ t c₄ - mean a) ^ 2) =
      mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2 := by
  have h := mean3_triS a
  unfold mean3 at *
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  have e : ∑ c₁, ∑ t, ∑ c₄, triS a c₁ t c₄ = (N : ℝ) ^ 3 * mean a := by
    rw [← h]; field_simp
  rw [e]; field_simp; ring

end RamseyGoldbach.Sparse
