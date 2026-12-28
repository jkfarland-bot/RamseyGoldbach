/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRMajorant

@[expose] public section

/-!
# Lemma TR, Step 2: the large spectrum

* `ft_liftG`: on `ZMod N`, the Fourier transform of a function on `[0, X]` is the exponential sum
  at a grid point, so (R) on a grid (`restriction_grid`) bounds `∑_ξ |f̂(ξ)|³`
  (`sum_norm_ft_cube_le`).
* `norm_ft_sub_le`: `f̂` is Lipschitz in the frequency.
* `exists_net`: a maximal `2r`-separated subset of the large spectrum covers it at distance `2r`.
* `net_card_le`: with `r = ⌊κN/(8πX)⌋` the `r`-balls are disjoint, `|f̂_j| ≥ κX/2` on each, and (R)
  gives `|Net| ≤ 192 π C / κ⁴`, independently of `X`, `W`, `N`.
-/

namespace RamseyGoldbach.TR

open Finset Real Kernel RamseyGoldbach.Fourier

set_option linter.unusedSectionVars false

section grid

variable {N : ℕ} [NeZero N]

/-- A function on `ℕ` seen on `ZMod N` through `x ↦ x.val`. -/
noncomputable def liftG (F : ℕ → ℝ) (x : ZMod N) : ℝ := F x.val

theorem ch_natCast_mul (n : ℕ) (ξ : ZMod N) : ch ((n : ZMod N) * ξ) = eAdd (n * (ξ.val / N)) := by
  have h : (n : ZMod N) * ξ = (((n * ξ.val : ℕ) : ℤ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h]
  change ZMod.stdAddChar _ = _
  rw [ZMod.stdAddChar_coe]
  unfold eAdd
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  congr 1; push_cast; field_simp

theorem ft_liftG {X : ℕ} (hXN : X < N) {F : ℕ → ℝ} (hF : ∀ n, F n ≠ 0 → n ≤ X) (ξ : ZMod N) :
    ft (fun x => (liftG F x : ℂ)) ξ = expSum X (fun n => (F n : ℂ)) ((-ξ).val / N) := by
  unfold ft liftG expSum
  have h1 : ∑ x : ZMod N, (F x.val : ℂ) * ch (-(x * ξ)) =
      ∑ n ∈ range N, (F n : ℂ) * ch ((n : ZMod N) * (-ξ)) := by
    refine sum_nbij' (fun x => x.val) (fun n => (n : ZMod N)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_range.mpr (ZMod.val_lt x)
    · intro n _; exact mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro n hn; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]
    · intro x _; rw [ZMod.natCast_zmod_val, mul_neg]
  rw [h1]
  have h2 : ∑ n ∈ range N, (F n : ℂ) * ch ((n : ZMod N) * (-ξ)) =
      ∑ n ∈ range (X + 1), (F n : ℂ) * ch ((n : ZMod N) * (-ξ)) := by
    symm
    refine sum_subset (fun n hn => mem_range.mpr (by have := mem_range.mp hn; omega)) ?_
    intro n _ hn
    have : F n = 0 := by
      by_contra h; exact hn (mem_range.mpr (Nat.lt_succ_of_le (hF n h)))
    rw [this]; simp
  rw [h2]
  exact sum_congr rfl fun n _ => by rw [ch_natCast_mul]

/-- **(R) on `ZMod N`.** -/
theorem sum_norm_ft_cube_le {C : ℝ}
    (hC : ∀ X N' : ℕ, 0 < N' → X ^ 2 ≤ N' → ∀ f : ℕ → ℂ,
      (∀ n, f n ≠ 0 → n.Prime ∧ n ≤ X) → (∀ n, ‖f n‖ ≤ Real.log n) →
      ∑ k ∈ range N', ‖expSum X f (k / N')‖ ^ 3 ≤ C * N' * X ^ 2)
    {X : ℕ} (hXN : X ^ 2 ≤ N) (hX : 2 ≤ X) {F : ℕ → ℝ} (hF : ∀ n, F n ≠ 0 → n.Prime ∧ n ≤ X)
    (hFlog : ∀ n, |F n| ≤ Real.log n) :
    ∑ ξ : ZMod N, ‖ft (fun x => (liftG F x : ℂ)) ξ‖ ^ 3 ≤ C * N * X ^ 2 := by
  have hXN' : X < N := by
    have : X < X ^ 2 := by nlinarith
    omega
  simp_rw [ft_liftG hXN' (fun n h => (hF n h).2)]
  have h1 : ∑ ξ : ZMod N, ‖expSum X (fun n => (F n : ℂ)) ((-ξ).val / N)‖ ^ 3 =
      ∑ k ∈ range N, ‖expSum X (fun n => (F n : ℂ)) (k / N)‖ ^ 3 := by
    refine sum_nbij' (fun ξ => (-ξ).val) (fun k => -(k : ZMod N)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_range.mpr (ZMod.val_lt _)
    · intro n _; exact mem_univ _
    · intro x _; simp [ZMod.natCast_zmod_val]
    · intro n hn; rw [neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]
    · intro x _; rfl
  rw [h1]
  exact hC X N (Nat.pos_of_ne_zero (NeZero.ne N)) hXN _ (fun n h => hF n (by exact_mod_cast h))
    (fun n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hFlog n)

/-- `|e(a/N) - e(b/N)| ≤ 2π ‖(a - b)/N‖`. -/
theorem norm_ch_sub_le (a b : ZMod N) : ‖ch a - ch b‖ ≤ 2 * π * nrm (a - b) := by
  have h : ch a - ch b = ch b * (ch (a - b) - 1) := by
    rw [mul_sub, ← ch_add, mul_one]; ring_nf
  rw [h, norm_mul, norm_ch, one_mul]
  have hx : ch (a - b) = Complex.exp (Complex.I * ((2 * π * (a - b).valMinAbs / N : ℝ) : ℂ)) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs (a - b)]
    change ZMod.stdAddChar _ = _
    rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  rw [hx]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [nrm_eq_abs, Real.norm_eq_abs]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [show 2 * π * ((a - b).valMinAbs : ℝ) / N = (2 * π) * ((a - b).valMinAbs / N) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_div, abs_of_pos hN]

theorem absZ_le_val (x : ZMod N) : absZ x ≤ x.val :=
  (absZ_le_of_cast x ((x.val : ℕ) : ℤ) (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])).trans
    (le_of_eq (Int.natAbs_natCast _))

/-- Lipschitz bound for `f̂` in the frequency. -/
theorem norm_ft_sub_le {X : ℕ} {F : ZMod N → ℝ} (hF : ∀ x, F x ≠ 0 → x.val ≤ X) (ξ ξ' : ZMod N) :
    ‖ft (fun x => (F x : ℂ)) ξ - ft (fun x => (F x : ℂ)) ξ'‖ ≤
      2 * π * X * (absZ (ξ - ξ') / N) * ∑ x, |F x| := by
  unfold ft
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (2 * π * X * _)]
  by_cases hx : F x = 0
  · rw [hx]; simp
  refine mul_le_mul_of_nonneg_left ((norm_ch_sub_le _ _).trans ?_) (abs_nonneg _)
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [show -(x * ξ) - -(x * ξ') = x * -(ξ - ξ') by ring]
  unfold nrm
  have h1 : absZ (x * -(ξ - ξ')) ≤ X * absZ (ξ - ξ') := by
    refine (absZ_mul_le _ _).trans ?_
    rw [absZ_neg]
    exact Nat.mul_le_mul_right _ ((absZ_le_val x).trans (hF x hx))
  have h2 : (absZ (x * -(ξ - ξ')) : ℝ) ≤ X * absZ (ξ - ξ') := by exact_mod_cast h1
  rw [show 2 * π * X * ((absZ (ξ - ξ') : ℝ) / N) = 2 * π * ((X * absZ (ξ - ξ') : ℝ) / N) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hN.le) (by positivity)

/-! ## Separated nets -/

/-- `B(a, r) = {ξ : |ξ - a| ≤ r}`. -/
noncomputable def ball (a : ZMod N) (r : ℕ) : Finset (ZMod N) := by
  classical exact univ.filter fun ξ => absZ (ξ - a) ≤ r

theorem mem_ball {a ξ : ZMod N} {r : ℕ} : ξ ∈ ball a r ↔ absZ (ξ - a) ≤ r := by
  classical unfold ball; simp

theorem card_ball_ge (a : ZMod N) {r : ℕ} (hr : r ≤ N / 2) : r + 1 ≤ (ball a r).card := by
  classical
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have : ((range (r + 1)).image fun k : ℕ => a + (k : ZMod N)) ⊆ ball a r := by
    intro ξ hξ
    simp only [mem_image, mem_range] at hξ
    obtain ⟨k, hk, rfl⟩ := hξ
    rw [mem_ball, add_sub_cancel_left, absZ_natCast (by omega)]; omega
  refine le_trans ?_ (card_le_card this)
  rw [card_image_of_injOn, card_range]
  intro k hk l hl h
  simp only [coe_range, Set.mem_Iio] at hk hl
  have h' : (k : ZMod N) = l := add_left_cancel h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact h'

/-- A maximal `2r`-separated subset of `Sp`: it covers `Sp` at distance `2r`. -/
theorem exists_net (Sp : Finset (ZMod N)) (r : ℕ) :
    ∃ Net ⊆ Sp, (∀ a ∈ Net, ∀ b ∈ Net, a ≠ b → 2 * r < absZ (a - b)) ∧
      ∀ α ∈ Sp, ∃ a ∈ Net, absZ (α - a) ≤ 2 * r := by
  classical
  set F := Sp.powerset.filter fun T => ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 * r < absZ (a - b)
  have hF : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨Net, hNet, hmax⟩ := exists_max_image F card hF
  simp only [F, mem_filter, mem_powerset] at hNet
  refine ⟨Net, hNet.1, hNet.2, fun α hα => ?_⟩
  by_contra hc
  push Not at hc
  have hαN : α ∉ Net := fun h => by have := hc α h; simp [absZ_zero] at this
  have hins : insert α Net ∈ F := by
    simp only [F, mem_filter, mem_powerset]
    refine ⟨insert_subset hα hNet.1, fun a ha b hb hab => ?_⟩
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hc b hb
    · rw [← absZ_neg, neg_sub]; exact hc a ha
    · exact hNet.2 a ha b hb hab
  have := hmax _ hins
  rw [card_insert_of_notMem hαN] at this
  omega

theorem disjoint_balls {Net : Finset (ZMod N)} {r : ℕ}
    (hsep : ∀ a ∈ Net, ∀ b ∈ Net, a ≠ b → 2 * r < absZ (a - b)) :
    (Net : Set (ZMod N)).PairwiseDisjoint fun a => ball a r := by
  intro a ha b hb hab
  rw [Function.onFun, Finset.disjoint_left]
  intro ξ h1 h2
  rw [mem_ball] at h1 h2
  have := hsep a ha b hb hab
  have h3 := absZ_sub_le (ξ - b) (ξ - a)
  rw [show ξ - b - (ξ - a) = a - b by ring] at h3
  omega

/-- Counting with disjoint balls. -/
theorem card_mul_le_sum {Net : Finset (ZMod N)} {r : ℕ}
    (hsep : ∀ a ∈ Net, ∀ b ∈ Net, a ≠ b → 2 * r < absZ (a - b)) (hr : r ≤ N / 2)
    (F : ZMod N → ℝ) (hF : ∀ ξ, 0 ≤ F ξ) {c : ℝ} (hc : 0 ≤ c)
    (hball : ∀ a ∈ Net, ∀ ξ ∈ ball a r, c ≤ F ξ) :
    (Net.card : ℝ) * (r + 1) * c ≤ ∑ ξ, F ξ := by
  classical
  calc (Net.card : ℝ) * (r + 1) * c = ∑ a ∈ Net, ((r : ℝ) + 1) * c := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a ∈ Net, ∑ ξ ∈ ball a r, F ξ := by
        refine sum_le_sum fun a ha => ?_
        calc ((r : ℝ) + 1) * c ≤ (ball a r).card * c := by
              refine mul_le_mul_of_nonneg_right ?_ hc
              exact_mod_cast card_ball_ge a hr
          _ = ∑ ξ ∈ ball a r, c := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ ξ ∈ ball a r, F ξ := sum_le_sum fun ξ hξ => hball a ha ξ hξ
    _ = ∑ ξ ∈ Net.biUnion (fun a => ball a r), F ξ := (sum_biUnion (disjoint_balls hsep)).symm
    _ ≤ ∑ ξ, F ξ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ξ _ _ => hF ξ

/-! ## The large spectrum of three functions -/

variable {X : ℕ} (f : Fin 3 → ZMod N → ℝ)

/-- `Spec_κ = {ξ : |f̂_j(ξ)| ≥ κX for some j}`. -/
noncomputable def specSet (κ : ℝ) : Finset (ZMod N) := by
  classical exact univ.filter fun ξ => ∃ j, κ * X ≤ ‖ft (fun x => (f j x : ℂ)) ξ‖

theorem mem_specSet {κ : ℝ} {ξ : ZMod N} :
    ξ ∈ specSet (X := X) f κ ↔ ∃ j, κ * X ≤ ‖ft (fun x => (f j x : ℂ)) ξ‖ := by
  classical unfold specSet; simp

theorem norm_ft_le_sum (F : ZMod N → ℝ) (ξ : ZMod N) :
    ‖ft (fun x => (F x : ℂ)) ξ‖ ≤ ∑ x, |F x| := by
  unfold ft
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [norm_mul, norm_ch, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **Step 2**: the net of the large spectrum has at most `192 π C / κ⁴` points. -/
theorem net_card_le (hsupp : ∀ j x, f j x ≠ 0 → x.val ≤ X) (hsum : ∀ j, ∑ x, |f j x| ≤ 2 * X)
    {C : ℝ} (hR : ∀ j, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ C * N * X ^ 2)
    (hX : 1 ≤ X) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {Net : Finset (ZMod N)} (hNet : Net ⊆ specSet (X := X) f κ)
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
    obtain ⟨j, hj⟩ := (mem_specSet f).mp (hNet ha)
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
  have hR3 : ∑ j : Fin 3, ∑ ξ, ‖ft (fun x => (f j x : ℂ)) ξ‖ ^ 3 ≤ 3 * (C * N * X ^ 2) := by
    calc _ ≤ ∑ j : Fin 3, C * N * X ^ 2 := sum_le_sum fun j _ => hR j
      _ = 3 * (C * N * X ^ 2) := by simp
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
