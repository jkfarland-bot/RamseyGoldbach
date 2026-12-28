module

public import RamseyGoldbach.Moments
public import RamseyGoldbach.Reflection

@[expose] public section

/-!
# Theorem W, steps (a)–(b): the reflection chain in the sparse group

`NOTE_THETA3_v1_1` §3.2, proof of Theorem W. For weights `c, d : G → [0,1]` put
`I(c₁,t,c₄) = c(c₁) c(c₁+t) c(c₄+t) d(c₄)` and `P = 𝔼 I` over `G³`. Then:

* (change of variables) `Q := 𝔼_{x,y₁,y₂,y₃} a(x)ν(y₁)ν(y₂)ν(y₃) c(x+y₁)c(y₁+y₂)c(y₂+y₃)d(x+y₃)
  = 𝔼_{c₁,t,c₄} 𝒮(c₁,t,c₄) I(c₁,t,c₄)`;
* (Lemma V step) `Q ≥ m P - (Var 𝒮)^{1/2}`;
* (Lemma R-pop, normalised) `Q ≤ (1+m+m²) β + m² T`, with
  `β = 𝔼_{x,y} a(x)(ν-a)(y) c(x+y)` and `T = 𝔼_{x,y} a(x)a(y) d(x+y)`.

Hence `m P ≤ (1+m+m²) β + m² T + (Var 𝒮)^{1/2}`. With `c = 1_C`, `d = 1_D`, `P` is the note's
`Pr(c₁, c₂, c₃ ∈ C, c₁ - c₂ + c₃ ∉ C)` (`c₂ = c₁ + t`, `c₃ = c₄ + t`).
-/

namespace RamseyGoldbach.Sparse

open Finset

variable {N : ℕ} [NeZero N]

/-- The indicator-type weight of the reflection chain. -/
def chainW (c d : ZMod N → ℝ) (c₁ t c₄ : ZMod N) : ℝ := c c₁ * c (c₁ + t) * c (c₄ + t) * d c₄

/-- Change of variables `y₁ = c₁ - x`, `y₂ = x + t`, `y₃ = c₄ - x`. -/
theorem quad_change (a c d : ZMod N → ℝ) :
    ∑ x, ∑ y₁, ∑ y₂, ∑ y₃, a x * nu N y₁ * nu N y₂ * nu N y₃ * c (x + y₁) * c (y₁ + y₂) *
        c (y₂ + y₃) * d (x + y₃) =
      ∑ c₁, ∑ t, ∑ c₄, (∑ x, a x * nu N (c₁ - x) * nu N (x + t) * nu N (c₄ - x)) *
        chainW c d c₁ t c₄ := by
  symm
  simp_rw [sum_mul]
  calc ∑ c₁, ∑ t, ∑ c₄, ∑ x, a x * nu N (c₁ - x) * nu N (x + t) * nu N (c₄ - x) *
          chainW c d c₁ t c₄
      = ∑ c₁, ∑ t, ∑ x, ∑ c₄, a x * nu N (c₁ - x) * nu N (x + t) * nu N (c₄ - x) *
          chainW c d c₁ t c₄ :=
        sum_congr rfl fun c₁ _ => sum_congr rfl fun t _ => sum_comm
    _ = ∑ c₁, ∑ x, ∑ t, ∑ c₄, a x * nu N (c₁ - x) * nu N (x + t) * nu N (c₄ - x) *
          chainW c d c₁ t c₄ := sum_congr rfl fun c₁ _ => sum_comm
    _ = ∑ x, ∑ c₁, ∑ t, ∑ c₄, a x * nu N (c₁ - x) * nu N (x + t) * nu N (c₄ - x) *
          chainW c d c₁ t c₄ := sum_comm
    _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp (Equiv.addLeft x)]
        refine sum_congr rfl fun y₁ _ => ?_
        rw [← Equiv.sum_comp (Equiv.subRight x)]
        refine sum_congr rfl fun y₂ _ => ?_
        rw [← Equiv.sum_comp (Equiv.addLeft x)]
        refine sum_congr rfl fun y₃ _ => ?_
        simp only [Equiv.subRight_apply, Equiv.coe_addLeft, chainW]
        rw [show x + y₁ - x = y₁ by ring, show x + (y₂ - x) = y₂ by ring,
          show x + y₃ - x = y₃ by ring, show x + y₁ + (y₂ - x) = y₁ + y₂ by ring,
          show x + y₃ + (y₂ - x) = y₂ + y₃ by ring]
        ring

/-- Normalised `Q`. -/
noncomputable def qChain (a c d : ZMod N → ℝ) : ℝ :=
  ((N : ℝ) ^ 4)⁻¹ * ∑ x, ∑ y₁, ∑ y₂, ∑ y₃, a x * nu N y₁ * nu N y₂ * nu N y₃ * c (x + y₁) *
    c (y₁ + y₂) * c (y₂ + y₃) * d (x + y₃)

theorem qChain_eq (a c d : ZMod N → ℝ) :
    qChain a c d = mean3 (fun c₁ t c₄ => triS a c₁ t c₄ * chainW c d c₁ t c₄) := by
  unfold qChain mean3 triS
  rw [quad_change]
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp_rw [mul_assoc ((N : ℝ)⁻¹), ← mul_sum]
  field_simp

/-- Cauchy–Schwarz on `G³`. -/
theorem sum3_mul_sq_le (F H : ZMod N → ZMod N → ZMod N → ℝ) :
    (∑ c₁, ∑ t, ∑ c₄, F c₁ t c₄ * H c₁ t c₄) ^ 2 ≤
      (∑ c₁, ∑ t, ∑ c₄, F c₁ t c₄ ^ 2) * (∑ c₁, ∑ t, ∑ c₄, H c₁ t c₄ ^ 2) := by
  have flat : ∀ K : ZMod N → ZMod N → ZMod N → ℝ,
      ∑ c₁, ∑ t, ∑ c₄, K c₁ t c₄ = ∑ q : ZMod N × ZMod N × ZMod N, K q.1 q.2.1 q.2.2 := by
    intro K
    calc ∑ c₁, ∑ t, ∑ c₄, K c₁ t c₄ = ∑ c₁, ∑ p : ZMod N × ZMod N, K c₁ p.1 p.2 :=
          sum_congr rfl fun c₁ _ => (Fintype.sum_prod_type' (fun t c₄ => K c₁ t c₄)).symm
      _ = _ := (Fintype.sum_prod_type' (fun c₁ (p : ZMod N × ZMod N) => K c₁ p.1 p.2)).symm
  rw [flat, flat, flat]
  exact sum_mul_sq_le_sq_mul_sq univ (fun q : ZMod N × ZMod N × ZMod N => F q.1 q.2.1 q.2.2)
    (fun q : ZMod N × ZMod N × ZMod N => H q.1 q.2.1 q.2.2)

/-- `𝔼(S·I) ≥ m 𝔼I - (𝔼(S-m)²)^{1/2}` for `0 ≤ I ≤ 1` and any `m`. -/
theorem mean3_mul_ge (S I : ZMod N → ZMod N → ZMod N → ℝ) (m : ℝ)
    (hI0 : ∀ c₁ t c₄, 0 ≤ I c₁ t c₄) (hI1 : ∀ c₁ t c₄, I c₁ t c₄ ≤ 1) :
    m * mean3 I - Real.sqrt (mean3 (fun c₁ t c₄ => (S c₁ t c₄ - m) ^ 2)) ≤
      mean3 (fun c₁ t c₄ => S c₁ t c₄ * I c₁ t c₄) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set κ := ((N : ℝ) ^ 3)⁻¹
  have hκ : 0 < κ := by positivity
  have split : mean3 (fun c₁ t c₄ => S c₁ t c₄ * I c₁ t c₄) =
      m * mean3 I + mean3 (fun c₁ t c₄ => (S c₁ t c₄ - m) * I c₁ t c₄) := by
    have e : ∀ c₁ t c₄, S c₁ t c₄ * I c₁ t c₄ = m * I c₁ t c₄ + (S c₁ t c₄ - m) * I c₁ t c₄ :=
      fun _ _ _ => by ring
    unfold mean3
    simp_rw [e, sum_add_distrib, ← mul_sum]
    ring
  rw [split]
  set X := mean3 (fun c₁ t c₄ => (S c₁ t c₄ - m) * I c₁ t c₄)
  set A := mean3 (fun c₁ t c₄ => (S c₁ t c₄ - m) ^ 2)
  have hI2 : mean3 (fun c₁ t c₄ => I c₁ t c₄ ^ 2) ≤ 1 := by
    unfold mean3
    have : ∑ c₁ : ZMod N, ∑ t : ZMod N, ∑ c₄ : ZMod N, I c₁ t c₄ ^ 2 ≤
        ∑ c₁ : ZMod N, ∑ t : ZMod N, ∑ c₄ : ZMod N, (1 : ℝ) :=
      sum_le_sum fun c₁ _ => sum_le_sum fun t _ => sum_le_sum fun c₄ _ => by
        nlinarith [hI0 c₁ t c₄, hI1 c₁ t c₄]
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at this
    calc κ * _ ≤ κ * ((N : ℝ) * (N * N)) := mul_le_mul_of_nonneg_left this hκ.le
      _ = 1 := by simp only [κ]; field_simp
  have hA0 : 0 ≤ A := by
    unfold A mean3
    exact mul_nonneg hκ.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sq_nonneg _)
  have cs : X ^ 2 ≤ A * mean3 (fun c₁ t c₄ => I c₁ t c₄ ^ 2) := by
    unfold X A mean3
    have := sum3_mul_sq_le (fun c₁ t c₄ => S c₁ t c₄ - m) I
    rw [mul_pow]
    calc κ ^ 2 * _ ≤ κ ^ 2 * (_ * _) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hX : X ^ 2 ≤ A := cs.trans (by nlinarith)
  have : -Real.sqrt A ≤ X := by
    have := Real.abs_le_sqrt hX
    linarith [neg_abs_le X]
  linarith

/-- Lemma R-pop, normalised: `Q ≤ (1+m+m²) β + m² T`. -/
theorem qChain_le {a c d : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x)
    (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1) :
    qChain a c d ≤
      (1 + mean a + mean a ^ 2) *
          (((N : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y, a x * (nu N y - a y) * c (x + y)) +
        mean a ^ 2 * (((N : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y, a x * a y * d (x + y)) := by
  have h := reflection_ineq a (nu N) c d h0 h1 hc0 hc1 hd0 hd1
  rw [sum_nu] at h
  unfold qChain mean
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set B := ∑ x, ∑ y, a x * (nu N y - a y) * c (x + y)
  set T := ∑ x, ∑ y, a x * a y * d (x + y)
  set Sa := ∑ x, a x
  calc ((N : ℝ) ^ 4)⁻¹ * _ ≤ ((N : ℝ) ^ 4)⁻¹ * ((N : ℝ) ^ 2 * B + Sa * N * B + Sa ^ 2 * B +
        Sa ^ 2 * T) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- **Steps (a)–(b) of Theorem W.** For `0 ≤ a ≤ ν` and `c, d : G → [0,1]`, with
`P = 𝔼 I`, `β`, `T` as above: `m P ≤ (1+m+m²) β + m² T + (Var 𝒮)^{1/2}`. -/
theorem chain_bound {a c d : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x)
    (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1) :
    mean a * mean3 (chainW c d) ≤
      (1 + mean a + mean a ^ 2) *
          (((N : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y, a x * (nu N y - a y) * c (x + y)) +
        mean a ^ 2 * (((N : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y, a x * a y * d (x + y)) +
        Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) := by
  have hI0 : ∀ c₁ t c₄, 0 ≤ chainW c d c₁ t c₄ := fun _ _ _ => by
    unfold chainW
    exact mul_nonneg (mul_nonneg (mul_nonneg (hc0 _) (hc0 _)) (hc0 _)) (hd0 _)
  have hI1 : ∀ c₁ t c₄, chainW c d c₁ t c₄ ≤ 1 := fun c₁ t c₄ => by
    unfold chainW
    have a1 : c c₁ * c (c₁ + t) ≤ 1 := by nlinarith [hc0 c₁, hc1 c₁, hc0 (c₁ + t), hc1 (c₁ + t)]
    have a1' : 0 ≤ c c₁ * c (c₁ + t) := mul_nonneg (hc0 _) (hc0 _)
    have a2 : c c₁ * c (c₁ + t) * c (c₄ + t) ≤ 1 := by nlinarith [hc0 (c₄ + t), hc1 (c₄ + t)]
    have a2' : 0 ≤ c c₁ * c (c₁ + t) * c (c₄ + t) := mul_nonneg a1' (hc0 _)
    nlinarith [hd0 c₄, hd1 c₄]
  have ge := mean3_mul_ge (triS a) (chainW c d) (mean a) hI0 hI1
  rw [mean3_triS_sub_sq] at ge
  rw [← qChain_eq] at ge
  have le := qChain_le h0 h1 hc0 hc1 hd0 hd1
  linarith

/-- `∑_{x,y} a(x) f(y) c(x+y) = ∑_z c(z) (a ⋆ f)(z)` (unnormalised). -/
theorem sum_pair_conv (a f c : ZMod N → ℝ) :
    ∑ x, ∑ y, a x * f y * c (x + y) = ∑ z, c z * sconv a f z := by
  unfold sconv
  symm
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  ring

/-- The popular set `C_τ = {z : τ ≤ a⋆a(z)}` as a `0/1` weight. -/
noncomputable def popInd (a : ZMod N → ℝ) (τ : ℝ) (z : ZMod N) : ℝ :=
  open Classical in if τ ≤ nconv a a z then 1 else 0

/-- **Theorem W, steps (a)–(b), for the popular set.** For `0 ≤ a ≤ ν`, `τ ≥ 0`,
`C = C_τ(a)`, `D = G \ C`, `μ = μ(C)`, `P = Pr(c₁, c₁+t, c₄+t ∈ C, c₄ ∉ C)`:
`m P ≤ (1+m+m²)(mμ - m² + τ + e) + m²τ + (Var 𝒮)^{1/2}`, `e = ((1+η)η)^{1/4}`. -/
theorem chain_bound_pop {a : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    mean a * mean3 (chainW (popInd a τ) (fun z => 1 - popInd a τ z)) ≤
      (1 + mean a + mean a ^ 2) *
          (mean a * ((#{z : ZMod N | τ ≤ nconv a a z} : ℝ) / N) - mean a ^ 2 + τ +
            Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1)))) +
        mean a ^ 2 * τ +
        Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) := by
  classical
  set c := popInd a τ
  set C := ({z : ZMod N | τ ≤ nconv a a z} : Finset (ZMod N))
  set m := mean a
  set e := Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1)))
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hc0 : ∀ z, 0 ≤ c z := fun z => by simp only [c, popInd]; split_ifs <;> norm_num
  have hc1 : ∀ z, c z ≤ 1 := fun z => by simp only [c, popInd]; split_ifs <;> norm_num
  have hcC : ∀ z, c z = if z ∈ C then 1 else 0 := fun z => by
    simp only [c, popInd, C, mem_filter, mem_univ, true_and]
  have main := chain_bound h0 h1 hc0 hc1 (d := fun z => 1 - c z)
    (fun z => by linarith [hc1 z]) (fun z => by linarith [hc0 z])
  -- `β ≤ mμ - m² + τ + e`
  have hβ : ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y, a x * (nu N y - a y) * c (x + y) ≤
      m * ((C.card : ℝ) / N) - m ^ 2 + τ + e := by
    rw [sum_pair_conv]
    have e1 : ∀ z, c z * sconv a (fun y => nu N y - a y) z =
        N * (c z * nconv a (nu N) z) - N * (c z * nconv a a z) := by
      intro z
      have hs : sconv a (fun y => nu N y - a y) z = sconv a (nu N) z - sconv a a z := by
        unfold sconv; rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
      rw [hs, nconv_eq, nconv_eq]
      have h1 : (N : ℝ) ≠ 0 := hN.ne'
      field_simp
    simp_rw [e1, sum_sub_distrib, ← mul_sum]
    -- the `a⋆ν` part over `C`
    have hCnu : (N : ℝ)⁻¹ * ∑ z, c z * nconv a (nu N) z ≤ m * ((C.card : ℝ) / N) + e := by
      have r : ∑ z, c z * nconv a (nu N) z = ∑ z ∈ C, nconv a (nu N) z := by
        simp_rw [hcC, ite_mul, one_mul, zero_mul]; rw [sum_ite_mem, univ_inter]
      rw [r]
      have e2 : ∑ z ∈ C, nconv a (nu N) z = ∑ z ∈ C, (nconv a (nu N) z - m) + m * C.card := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
      have cs := mean_restrict_le_sqrt C (fun z => nconv a (nu N) z - m)
      have f2 := Real.sqrt_le_sqrt (mean_sq_nconv_sub_le h0 h1)
      rw [e2, mul_add]
      have : (N : ℝ)⁻¹ * (m * C.card) = m * ((C.card : ℝ) / N) := by field_simp
      linarith
    -- the `a⋆a` part over `C` is at least `m² - τ`
    have hCaa : m ^ 2 - τ ≤ (N : ℝ)⁻¹ * ∑ z, c z * nconv a a z := by
      have tot : (N : ℝ)⁻¹ * ∑ z, nconv a a z = m ^ 2 := by
        rw [sq]; exact mean_nconv a a
      have split : ∑ z, nconv a a z = ∑ z, c z * nconv a a z + ∑ z, (1 - c z) * nconv a a z := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by ring
      have hD : ∑ z, (1 - c z) * nconv a a z ≤ τ * N := by
        calc ∑ z, (1 - c z) * nconv a a z ≤ ∑ _z : ZMod N, τ := sum_le_sum fun z _ => by
              simp only [c, popInd]; split_ifs with h
              · simp; exact hτ
              · simp; linarith [not_le.mp h]
          _ = τ * N := by simp [mul_comm]
      have : (N : ℝ)⁻¹ * (τ * N) = τ := by field_simp
      have h2 := mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hN.le)
      rw [split, mul_add] at tot
      linarith
    have : ((N : ℝ) ^ 2)⁻¹ * (N * ∑ z, c z * nconv a (nu N) z - N * ∑ z, c z * nconv a a z) =
        (N : ℝ)⁻¹ * ∑ z, c z * nconv a (nu N) z - (N : ℝ)⁻¹ * ∑ z, c z * nconv a a z := by
      field_simp
    rw [this]; linarith
  -- `T ≤ τ`
  have hT : ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∑ y, a x * a y * (1 - c (x + y)) ≤ τ := by
    have hp := sum_pair_conv a a (fun z => 1 - c z)
    rw [hp]
    have e1 : ∀ z, (1 - c z) * sconv a a z = N * ((1 - c z) * nconv a a z) := by
      intro z; simp only [nconv_eq]; field_simp
    simp_rw [e1, ← mul_sum]
    have hD : ∑ z, (1 - c z) * nconv a a z ≤ τ * N := by
      calc ∑ z, (1 - c z) * nconv a a z ≤ ∑ _z : ZMod N, τ := sum_le_sum fun z _ => by
            simp only [c, popInd]; split_ifs with h
            · simp; exact hτ
            · simp; linarith [not_le.mp h]
        _ = τ * N := by simp [mul_comm]
    calc ((N : ℝ) ^ 2)⁻¹ * (N * ∑ z, (1 - c z) * nconv a a z)
        ≤ ((N : ℝ) ^ 2)⁻¹ * (N * (τ * N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hN.le) (by positivity)
      _ = τ := by field_simp
  have hm0 : 0 ≤ m := by
    unfold m mean; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => h0 x)
  have k1 : 0 ≤ 1 + m + m ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hβ k1
  have := mul_le_mul_of_nonneg_left hT (sq_nonneg m)
  linarith

end RamseyGoldbach.Sparse
