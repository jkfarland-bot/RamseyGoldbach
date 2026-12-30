module

public import RamseyGoldbach.TRSpectrum

@[expose] public section

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real Kernel RamseyGoldbach.Fourier

set_option linter.unusedSectionVars false

section grid

variable {N : ℕ} [NeZero N]

/-! ## The large spectrum of three functions -/

variable {X : ℕ} (f : Fin nc → ZMod N → ℝ)

/-- `Spec_κ = {ξ : |f̂_j(ξ)| ≥ κX for some j}`. -/
noncomputable def specSetK (κ : ℝ) : Finset (ZMod N) := by
  classical exact univ.filter fun ξ => ∃ j, κ * X ≤ ‖ft (fun x => (f j x : ℂ)) ξ‖

theorem mem_specSetK {κ : ℝ} {ξ : ZMod N} :
    ξ ∈ specSetK (X := X) f κ ↔ ∃ j, κ * X ≤ ‖ft (fun x => (f j x : ℂ)) ξ‖ := by
  classical unfold specSetK; simp

theorem norm_ft_le_sumK (F : ZMod N → ℝ) (ξ : ZMod N) :
    ‖ft (fun x => (F x : ℂ)) ξ‖ ≤ ∑ x, |F x| := by
  unfold ft
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [norm_mul, norm_ch, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **Step 2**: the net of the large spectrum has at most `192 π C / κ⁴` points. -/
theorem net_card_leK (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    {C : ℝ} (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ 3 * C / nc * N * X ^ 2)
    (hX : 1 ≤ X) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {Net : Finset (ZMod N)} (hNet : Net ⊆ specSetK (X := X) f κ)
    (hsep : ∀ a ∈ Net, ∀ b ∈ Net, a ≠ b → 2 * ⌊κ * N / (8 * π * X)⌋₊ < absZ (a - b)) :
    (Net.card : ℝ) ≤ 192 * π * C / κ ^ 4 := by
  set r := ⌊κ * N / (8 * π * X)⌋₊ with hr
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hr1 : κ * N / (8 * π * X) ≤ r + 1 := (Nat.lt_floor_add_one _).le
  have hr2 : (r : ℝ) ≤ κ * N / (8 * π * X) := Nat.floor_le (by positivity)
  have hrN : r ≤ N / 2 := by
    have : (r : ℝ) ≤ N / 2 := by
      refine hr2.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h8 : (2 : ℝ) ≤ 8 * π * X := by nlinarith [pi_gt_three]
      calc κ * N * 2 ≤ 1 * N * 2 := by gcongr
        _ = N * 2 := by ring
        _ ≤ N * (8 * π * X) := mul_le_mul_of_nonneg_left h8 hNr.le
    have h2 : (r : ℝ) * 2 ≤ N := by linarith
    have : r * 2 ≤ N := by exact_mod_cast h2
    omega
  have hball : ∀ a ∈ Net, ∀ ξ ∈ ball a r, (κ * X / 2) ^ 3 ≤
      ∑ j, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 := by
    intro a ha ξ hξ
    obtain ⟨j, hj⟩ := (mem_specSetK f).mp (hNet ha)
    have hlip := norm_ft_sub_le (hsupp j) ξ a
    have hd : (absZ (ξ - a) : ℝ) ≤ r := by exact_mod_cast mem_ball.mp hξ
    have h1 : 2 * π * X * (absZ (ξ - a) / N) * ∑ x, |f j x| ≤ κ * X / 2 := by
      have h3 : 2 * π * X * ((absZ (ξ - a) : ℝ) / N) ≤ 2 * π * X * (κ / (8 * π * X)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ hNr]
        calc (absZ (ξ - a) : ℝ) ≤ r := hd
          _ ≤ κ * N / (8 * π * X) := hr2
          _ = κ / (8 * π * X) * N := by ring
      have h4 : 2 * π * X * (κ / (8 * π * X)) = κ / 4 := by field_simp; ring
      have h5 := hsum j
      have h6 : 0 ≤ 2 * π * X * ((absZ (ξ - a) : ℝ) / N) := by positivity
      calc 2 * π * X * (absZ (ξ - a) / N) * ∑ x, |f j x| ≤ κ / 4 * (2 * X) := by
            rw [← h4]; exact mul_le_mul h3 h5 (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = κ * X / 2 := by ring
    have h7 : κ * X / 2 ≤ ‖ft (fun x => (f j x : ℂ)) ξ‖ := by
      have := norm_sub_norm_le (ft (fun x => (f j x : ℂ)) a) (ft (fun x => (f j x : ℂ)) ξ)
      rw [norm_sub_rev] at this
      linarith
    calc (κ * X / 2) ^ 3 ≤ ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 := pow_le_pow_left₀ (by positivity) h7 3
      _ ≤ ∑ j, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 :=
          single_le_sum (f := fun j => ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3) (fun _ _ => by positivity)
            (mem_univ j)
  have hcount := card_mul_le_sum hsep hrN (fun ξ => ∑ j, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3)
    (fun ξ => by positivity) (by positivity) hball
  rw [sum_comm] at hcount
  have hR3 : ∑ j : Fin nc, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ 3 * (C * N * X ^ 2) := by
    calc _ ≤ ∑ j : Fin nc, 3 * C / nc * N * X ^ 2 := sum_le_sum fun j _ => hR j
      _ = 3 * (C * N * X ^ 2) := by
          have : (nc : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne nc
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hfin := hcount.trans hR3
  -- `|Net| (r+1) (κX/2)³ ≤ 3 C N X²` and `r + 1 ≥ κN/(8πX)`
  have hpos : 0 < κ * N / (8 * π * X) * (κ * X / 2) ^ 3 := by positivity
  have h8 : (Net.card : ℝ) * (κ * N / (8 * π * X) * (κ * X / 2) ^ 3) ≤ 3 * (C * N * X ^ 2) := by
    refine le_trans ?_ hfin
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr1
      (by positivity : (0 : ℝ) ≤ (κ * X / 2) ^ 3)) (Nat.cast_nonneg (α := ℝ) Net.card)
    linarith
  rw [← le_div_iff₀ hpos] at h8
  refine h8.trans (le_of_eq ?_)
  field_simp
  ring

end grid

end RamseyGoldbach.TR
