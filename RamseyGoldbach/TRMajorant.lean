/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRSetup
public import RamseyGoldbach.RestrictionGrid

@[expose] public section

/-!
# Lemma TR, Step 1: the majorant

`∑_j s_j = sm β Λ'`, and on the fibre `n ≡ b (mod W)` this is `ϖ (1_dom ⋆ β + error)`, where the
error is bounded through `β̂ ≥ 0`, `∑ β̂ = M' β(0)` and the Fourier uniformity of `Λ'` in the class
`b` (Lemma P).
-/

namespace RamseyGoldbach.TR

open Finset Real Kernel RamseyGoldbach.Fourier

set_option linter.unusedSectionVars false

/-! ## Fourier inversion and a convolution bound on `ZMod N` -/

section inversion

variable {N : ℕ} [NeZero N]

theorem ft_inversion (f : ZMod N → ℂ) (x : ZMod N) :
    (N : ℂ) * f x = ∑ k, ft f k * ch (x * k) := by
  unfold ft
  simp_rw [sum_mul]
  rw [sum_comm]
  have : ∀ y : ZMod N, ∑ k, f y * ch (-(y * k)) * ch (x * k) = f y * (if x - y = 0 then (N : ℂ) else 0) := by
    intro y
    rw [← Fourier.orth, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← ch_add]; congr 2; ring
  simp_rw [this, sub_eq_zero, mul_ite, mul_zero]
  rw [sum_ite_eq]; simp [mul_comm]

/-- `|∑_t β(t) g(m - t)| ≤ β(0) · sup |ĝ|` for a kernel of Lemma K. -/
theorem norm_conv_betaK_le {S : Finset (ZMod N)} {A T : ℝ} (g : ZMod N → ℂ) {B : ℝ}
    (hB : ∀ ξ, ‖ft g ξ‖ ≤ B) (m : ZMod N) :
    ‖∑ t, (betaK S A T t : ℂ) * g (m - t)‖ ≤ betaK S A T 0 * B := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 := ft_inversion (conv (fun t => (betaK S A T t : ℂ)) g) m
  simp_rw [ft_conv, ft_betaK] at h1
  have h2 : ‖(N : ℂ) * conv (fun t => (betaK S A T t : ℂ)) g m‖ ≤ ∑ k, hatK S A T k * B := by
    rw [h1]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, norm_ch, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hatK_nonneg S A T k)]
    exact mul_le_mul_of_nonneg_left (hB k) (hatK_nonneg S A T k)
  rw [← sum_mul, sum_hatK, norm_mul, Complex.norm_natCast] at h2
  unfold conv at h2
  have : (N : ℝ) * ‖∑ t, (betaK S A T t : ℂ) * g (m - t)‖ ≤ N * (betaK S A T 0 * B) := by
    linarith
  exact le_of_mul_le_mul_left this hN

end inversion

/-! ## The fibres of `ZMod (W M')` -/

section fibre

variable {W M' : ℕ} [NeZero W] [NeZero M']

theorem val_add_iota {b : ℕ} (hb : b < W) (m : ZMod M') :
    ((b : ZMod (W * M')) + iota m).val = b + W * m.val := by
  have h : (b : ZMod (W * M')) + iota m = ((b + W * m.val : ℕ) : ZMod (W * M')) := by
    unfold iota; push_cast; ring
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := ZMod.val_lt m
  calc b + W * m.val < W + W * m.val := by omega
    _ = W * (m.val + 1) := by ring
    _ ≤ W * M' := Nat.mul_le_mul_left _ this

/-- Every `n` is `b + W m` with `b = n.val % W`, `m = n.val / W`. -/
theorem eq_add_iota (n : ZMod (W * M')) :
    n = ((n.val % W : ℕ) : ZMod (W * M')) + iota ((n.val / W : ℕ) : ZMod M') := by
  rw [iota_natCast, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem val_div_lt (n : ZMod (W * M')) : n.val / W < M' := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne W))]
  calc n.val < W * M' := ZMod.val_lt n
    _ = M' * W := Nat.mul_comm _ _

end fibre

/-! ## The majorant -/

section majorant

variable {W M' : ℕ} [NeZero W] [NeZero M'] (L X : ℕ)

/-- `Λ'(n) 1_{n ≤ X}` on `ZMod (W M')`. -/
noncomputable def lamG (n : ZMod (W * M')) : ℝ := if n.val ≤ X then LambdaL L n.val else 0

theorem LambdaL_nonneg (n : ℕ) : 0 ≤ LambdaL L n := by
  unfold LambdaL; split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)
  · rfl

theorem lamG_nonneg (n : ZMod (W * M')) : 0 ≤ lamG (W := W) (M' := M') L X n := by
  unfold lamG; split_ifs
  · exact LambdaL_nonneg L _
  · rfl

/-- `Λ'` vanishes on classes not coprime to `W` when all primes of `W` are `≤ L`. -/
theorem LambdaL_eq_zero_of_not_coprime (hWL : ∀ p, p.Prime → p ∣ W → p ≤ L) {b : ℕ}
    (hb : ¬ Nat.Coprime b W) (m : ℕ) : LambdaL L (W * m + b) = 0 := by
  unfold LambdaL
  rw [ite_eq_right]
  rintro ⟨hq, hL⟩
  obtain ⟨p, hp, hpb, hpW⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
  have hpq : p ∣ W * m + b := dvd_add (dvd_mul_of_dvd_left hpW m) hpb
  have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  have := hWL p hp hpW
  omega

/-- `ϖ = W/φ(W)`. -/
noncomputable def varpi (W : ℕ) : ℝ := (W : ℝ) / Nat.totient W

theorem varpi_pos (hW : 0 < W) : 0 < varpi W := by
  unfold varpi; have := Nat.totient_pos.mpr hW; positivity

/-- The Lemma P error on the fibre `b`: `g_b(m) = (ϖ⁻¹ Λ'(Wm + b) - 1) 1_{m ≤ M_b}`. -/
noncomputable def gb (b : ℕ) (m : ZMod M') : ℝ :=
  if m.val ≤ (X - b) / W then (varpi W)⁻¹ * LambdaL L (W * m.val + b) - 1 else 0

/-- The indicator of the domain `m ≤ M_b`. -/
noncomputable def domInd (b : ℕ) (m : ZMod M') : ℝ := if m.val ≤ (X - b) / W then 1 else 0

theorem lamG_fibre (hWX : W ≤ X) {b : ℕ} (hb : b < W) (hW : 0 < W) (m : ZMod M') :
    lamG (W := W) (M' := M') L X ((b : ZMod (W * M')) + iota m) =
      varpi W * (domInd (W := W) X b m + gb (W := W) L X b m) := by
  have hϖ := (varpi_pos hW).ne'
  unfold lamG domInd gb
  rw [val_add_iota hb]
  have hiff : b + W * m.val ≤ X ↔ m.val ≤ (X - b) / W := by
    rw [Nat.le_div_iff_mul_le hW]; constructor <;> intro h <;> nlinarith [Nat.sub_add_cancel (show b ≤ X by omega)]
  by_cases h : m.val ≤ (X - b) / W
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, ite_eq_left h]
    rw [show b + W * m.val = W * m.val + b by ring]
    field_simp; ring
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, ite_eq_right h]; ring

theorem ft_gb (hXM : X < W * M') (hW : 0 < W) (b : ℕ) (ξ : ZMod M') :
    ft (fun m => (gb (W := W) L X b m : ℂ)) ξ =
      ∑ m ∈ range ((X - b) / W + 1),
        (((varpi W)⁻¹ * LambdaL L (W * m + b) - 1 : ℝ) : ℂ) * eAdd (m * (-(ξ.val : ℝ) / M')) := by
  classical
  have hMb : (X - b) / W < M' := by
    rw [Nat.div_lt_iff_lt_mul hW]
    calc X - b ≤ X := Nat.sub_le _ _
      _ < W * M' := hXM
      _ = M' * W := Nat.mul_comm _ _
  unfold ft gb
  have h1 : ∑ m : ZMod M', ((if m.val ≤ (X - b) / W then (varpi W)⁻¹ * LambdaL L (W * m.val + b) - 1 else 0 : ℝ) : ℂ) *
      ch (-(m * ξ)) = ∑ m ∈ univ.filter (fun m : ZMod M' => m.val ≤ (X - b) / W),
        (((varpi W)⁻¹ * LambdaL L (W * m.val + b) - 1 : ℝ) : ℂ) * ch (-(m * ξ)) := by
    rw [sum_filter]; exact sum_congr rfl fun m _ => by split_ifs <;> simp
  rw [h1]
  refine sum_nbij' (fun m => m.val) (fun m => (m : ZMod M')) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [mem_filter, mem_univ, true_and] at hm; simp only [mem_range]; omega
  · intro m hm; simp only [mem_range] at hm; simp only [mem_filter, mem_univ, true_and]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
  · intro m _; exact ZMod.natCast_zmod_val m
  · intro m hm; simp only [mem_range] at hm
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · intro m _
    congr 1
    have : -(m * ξ) = (((-(m.val * ξ.val : ℕ) : ℤ)) : ZMod M') := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [this]
    change ZMod.stdAddChar _ = _
    rw [ZMod.stdAddChar_coe]
    unfold eAdd
    have hM : (M' : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M'
    congr 1; push_cast; field_simp

theorem sm_lamG_fibre (hWX : W ≤ X) {b : ℕ} (hb : b < W) (hW : 0 < W) (m : ZMod M')
    (β : ZMod M' → ℝ) :
    sm β (lamG L X) ((b : ZMod (W * M')) + iota m) =
      varpi W * (∑ t, β t * domInd (W := W) X b (m - t) + ∑ t, β t * gb (W := W) L X b (m - t)) := by
  unfold sm
  rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [show (b : ZMod (W * M')) + iota m - iota t = (b : ZMod (W * M')) + iota (W := W) (m - t) by
    rw [iota_sub]; ring, lamG_fibre L X hWX hb hW]
  ring

variable {S : Finset (ZMod M')} {A T : ℝ}

/-- The Lemma P hypothesis on the fibres, with bound `B`. -/
def FibreUniform (W L X : ℕ) (B : ℝ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → b < W → Nat.Coprime b W → ∀ ξ : ℝ,
    ‖∑ m ∈ range ((X - b) / W + 1), (((varpi W)⁻¹ * LambdaL L (W * m + b) - 1 : ℝ) : ℂ) * eAdd (m * ξ)‖ ≤ B

theorem gb_conv_le (hXM : X < W * M') (hW : 0 < W) {B : ℝ} {b : ℕ} (hb1 : 1 ≤ b) (hb : b < W)
    (hcop : Nat.Coprime b W) (hP : FibreUniform W L X B) (m : ZMod M') :
    |∑ t, betaK S A T t * gb (W := W) L X b (m - t)| ≤ betaK S A T 0 * B := by
  have h := norm_conv_betaK_le (S := S) (A := A) (T := T) (fun m => (gb (W := W) L X b m : ℂ))
    (B := B) (fun ξ => by rw [ft_gb L X hXM hW]; exact hP b hb1 hb hcop _) m
  rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; exact h

/-- **Step 1, upper bound**: `sm β Λ' ≤ ϖ (1 + β(0) B)`. -/
theorem sm_lamG_le (hWL : ∀ p, p.Prime → p ∣ W → p ≤ L) (hW2 : 2 ≤ W) (hWX : W ≤ X)
    (hXM : X < W * M') {B : ℝ} (hB : 0 ≤ B) (hP : FibreUniform W L X B)
    (n : ZMod (W * M')) :
    sm (betaK S A T) (lamG L X) n ≤ varpi W * (1 + betaK S A T 0 * B) := by
  have hW : 0 < W := by omega
  have hϖ := varpi_pos hW
  set b := n.val % W with hbdef
  have hb : b < W := Nat.mod_lt _ hW
  rw [eq_add_iota n, sm_lamG_fibre L X hWX hb hW]
  by_cases hcop : Nat.Coprime b W
  · have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h, Nat.coprime_zero_left] at hcop; omega
      · exact h
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hϖ.le
    · calc ∑ t, betaK S A T t * domInd (W := W) X b (_ - t) ≤ ∑ t, betaK S A T t * 1 :=
            sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (by unfold domInd; split_ifs <;> norm_num)
              (betaK_pos S A T t).le
        _ = 1 := by simp [sum_betaK]
    · exact (le_abs_self _).trans (gb_conv_le L X hXM hW hb1 hb hcop hP _)
  · have h0 : ∀ m : ZMod M', lamG (W := W) (M' := M') L X ((b : ZMod (W * M')) + iota m) = 0 := by
      intro m
      unfold lamG; rw [val_add_iota hb]
      split_ifs
      · rw [show b + W * m.val = W * m.val + b by ring]
        exact LambdaL_eq_zero_of_not_coprime L hWL hcop _
      · rfl
    rw [← sm_lamG_fibre L X hWX hb hW]
    unfold sm
    simp_rw [show ∀ t, (b : ZMod (W * M')) + iota (W := W) (((n.val / W : ℕ) : ZMod M')) - iota t =
      (b : ZMod (W * M')) + iota (W := W) (((n.val / W : ℕ) : ZMod M') - t) by
        intro t; rw [iota_sub]; ring, h0, mul_zero, sum_const_zero]
    have := betaK_pos S A T 0
    positivity

/-- **Step 1, lower bound** on a fibre coprime to `W`, at distance `≥ V` from the ends of the domain. -/
theorem sm_lamG_ge (hW2 : 2 ≤ W) (hWX : W ≤ X) (hXM : X < W * M')
    {B : ℝ} (hP : FibreUniform W L X B) (n : ZMod (W * M')) (hcop : Nat.Coprime (n.val % W) W)
    (V : ℕ) (hV1 : V ≤ n.val / W) (hV2 : n.val / W + V ≤ (X - n.val % W) / W) :
    varpi W * (1 - ∑ t ∈ univ.filter (fun t : ZMod M' => (V : ℝ) < absZ t), betaK S A T t -
      betaK S A T 0 * B) ≤ sm (betaK S A T) (lamG L X) n := by
  have hW : 0 < W := by omega
  have hϖ := varpi_pos hW
  set b := n.val % W with hbdef
  set q := n.val / W with hqdef
  have hb : b < W := Nat.mod_lt _ hW
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, Nat.coprime_zero_left] at hcop; omega
    · exact h
  have hqM : q < M' := val_div_lt n
  rw [eq_add_iota n, sm_lamG_fibre L X hWX hb hW]
  refine mul_le_mul_of_nonneg_left ?_ hϖ.le
  have hconv := gb_conv_le (S := S) (A := A) (T := T) L X hXM hW hb1 hb hcop hP ((q : ℕ) : ZMod M')
  have hdom : 1 - ∑ t ∈ univ.filter (fun t : ZMod M' => (V : ℝ) < absZ t), betaK S A T t ≤
      ∑ t, betaK S A T t * domInd (W := W) X b ((q : ZMod M') - t) := by
    classical
    rw [← sum_betaK S A T, ← sum_filter_add_sum_filter_not univ (fun t : ZMod M' => (V : ℝ) < absZ t),
      add_sub_cancel_left]
    calc ∑ t ∈ univ.filter (fun t : ZMod M' => ¬ (V : ℝ) < absZ t), betaK S A T t
        = ∑ t ∈ univ.filter (fun t : ZMod M' => ¬ (V : ℝ) < absZ t),
            betaK S A T t * domInd (W := W) X b ((q : ZMod M') - t) := by
          refine sum_congr rfl fun t ht => ?_
          have ht' : absZ t ≤ V := by
            have := (mem_filter.mp ht).2; push Not at this; exact_mod_cast this
          have hval : ((q : ZMod M') - t).val ≤ (X - b) / W := by
            have hz : ((q : ZMod M') - t) = (((q : ℤ) - t.valMinAbs : ℤ) : ZMod M') := by
              simp [ZMod.coe_valMinAbs]
            have habs : t.valMinAbs.natAbs ≤ V := ht'
            have h' : |t.valMinAbs| ≤ (V : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast habs
            obtain ⟨hv1, hv2⟩ := abs_le.mp h'
            set Mb := (X - b) / W with hMb
            have hV2' : (q : ℤ) + V ≤ Mb := by exact_mod_cast hV2
            have hV1' : (V : ℤ) ≤ q := by exact_mod_cast hV1
            have hMbM : (Mb : ℤ) < M' := by
              have : Mb < M' := by
                rw [hMb, Nat.div_lt_iff_lt_mul hW]
                calc X - b ≤ X := Nat.sub_le _ _
                  _ < W * M' := hXM
                  _ = M' * W := Nat.mul_comm _ _
              exact_mod_cast this
            have h0 : 0 ≤ (q : ℤ) - t.valMinAbs := by linarith
            have h1 : (q : ℤ) - t.valMinAbs ≤ Mb := by linarith
            rw [hz, ← Int.toNat_of_nonneg h0]
            push_cast
            have h2 : ((q : ℤ) - t.valMinAbs).toNat ≤ Mb := by omega
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            exact h2
          unfold domInd; rw [ite_eq_left hval, mul_one]
      _ ≤ ∑ t, betaK S A T t * domInd (W := W) X b ((q : ZMod M') - t) := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => ?_
          exact mul_nonneg (betaK_pos S A T t).le (by unfold domInd; split_ifs <;> norm_num)
  have := neg_abs_le (∑ t, betaK S A T t * gb (W := W) L X b ((q : ZMod M') - t))
  linarith

end majorant

end RamseyGoldbach.TR
