/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.SelbergGT

@[expose] public section

/-!
# Green–Tao's dyadic step (4.2) ⇒ (4.1)

For a weight `β ≥ 0` on `[1, N]` write `T f(n) = ∑_{b < N} f(b) e(bn/N)` and
`Q(f) = N⁻¹ ∑_{n ≤ N} |T f(n)|² β(n)`. Green–Tao reduce (4.1) to its case `f = 1_B`-like:
(4.2) `Q(f) ≪ |supp f|^{1+ε}` when `|f| ≤ 1`. We do this at `q = 3/2` with `ε = 1/6`: split `f` into the dyadic
level sets `B_j = {2^{−j−1} < |f|/M ≤ 2^{−j}}`, `M = ‖f‖_{3/2}`, so `|B_j| ≤ 2^{3(j+1)/2}`, and sum
`√Q` (a seminorm) over `j` with the geometric factor `2^{−j/8}`.
-/

namespace RamseyGoldbach

open Finset Real

/-- `T f(n) = ∑_{b < N} f(b) e(bn/N)`. -/
noncomputable def trN (N : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := ∑ b ∈ range N, f b * eAdd ((b : ℝ) * n / N)

/-- `Q(f) = N⁻¹ ∑_{n ≤ N} |T f(n)|² β(n)`. -/
noncomputable def qfN (N : ℕ) (β : ℕ → ℝ) (f : ℕ → ℂ) : ℝ :=
  (1 / N) * ∑ n ∈ Icc 1 N, ‖trN N f n‖ ^ 2 * β n

theorem trN_add (N : ℕ) (f g : ℕ → ℂ) (n : ℕ) : trN N (f + g) n = trN N f n + trN N g n := by
  unfold trN; rw [← sum_add_distrib]; exact sum_congr rfl fun b _ => by simp only [Pi.add_apply]; ring

theorem trN_smul (N : ℕ) (c : ℂ) (f : ℕ → ℂ) (n : ℕ) : trN N (fun b => c * f b) n = c * trN N f n := by
  unfold trN; rw [mul_sum]; exact sum_congr rfl fun b _ => by ring

theorem trN_congr {N : ℕ} {f g : ℕ → ℂ} (h : ∀ b < N, f b = g b) (n : ℕ) : trN N f n = trN N g n := by
  unfold trN; exact sum_congr rfl fun b hb => by rw [h b (mem_range.mp hb)]

theorem qfN_nonneg {N : ℕ} {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) (f : ℕ → ℂ) : 0 ≤ qfN N β f :=
  mul_nonneg (by positivity) (sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (hβ n))

theorem qfN_smul {N : ℕ} (β : ℕ → ℝ) (c : ℂ) (f : ℕ → ℂ) :
    qfN N β (fun b => c * f b) = ‖c‖ ^ 2 * qfN N β f := by
  unfold qfN
  simp only [trN_smul, norm_mul, mul_pow]
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun n _ => by ring

/-- `√Q` is subadditive (weighted Minkowski). -/
theorem sqrt_qfN_add_le {N : ℕ} {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) (f g : ℕ → ℂ) :
    Real.sqrt (qfN N β (f + g)) ≤ Real.sqrt (qfN N β f) + Real.sqrt (qfN N β g) := by
  set A := qfN N β f with hA
  set B := qfN N β g with hB
  have hA0 : 0 ≤ A := qfN_nonneg hβ f
  have hB0 : 0 ≤ B := qfN_nonneg hβ g
  rw [Real.sqrt_le_left (by positivity)]
  set x : ℕ → ℝ := fun n => ‖trN N f n‖ * Real.sqrt (β n / N) with hx
  set y : ℕ → ℝ := fun n => ‖trN N g n‖ * Real.sqrt (β n / N) with hy
  have hNβ : ∀ n, Real.sqrt (β n / N) ^ 2 = β n / N := fun n => Real.sq_sqrt (div_nonneg (hβ n) (Nat.cast_nonneg _))
  have hAx : A = ∑ n ∈ Icc 1 N, x n ^ 2 := by
    rw [hA, qfN, mul_sum]; exact sum_congr rfl fun n _ => by rw [hx]; simp only; rw [mul_pow, hNβ]; ring
  have hBy : B = ∑ n ∈ Icc 1 N, y n ^ 2 := by
    rw [hB, qfN, mul_sum]; exact sum_congr rfl fun n _ => by rw [hy]; simp only; rw [mul_pow, hNβ]; ring
  have hcs := sum_mul_sq_le_sq_mul_sq (Icc 1 N) x y
  have hxy0 : 0 ≤ ∑ n ∈ Icc 1 N, x n * y n := sum_nonneg fun n _ => by positivity
  have hcs' : ∑ n ∈ Icc 1 N, x n * y n ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA0, hAx, hBy]
    exact Real.le_sqrt_of_sq_le hcs
  have hq : qfN N β (f + g) ≤ ∑ n ∈ Icc 1 N, (x n + y n) ^ 2 := by
    rw [qfN, mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [trN_add]
    have h1 : ‖trN N f n + trN N g n‖ ≤ ‖trN N f n‖ + ‖trN N g n‖ := norm_add_le _ _
    have hβn : 0 ≤ β n / N := div_nonneg (hβ n) (Nat.cast_nonneg _)
    calc 1 / (N : ℝ) * (‖trN N f n + trN N g n‖ ^ 2 * β n) = ‖trN N f n + trN N g n‖ ^ 2 * (β n / N) := by ring
      _ ≤ (‖trN N f n‖ + ‖trN N g n‖) ^ 2 * (β n / N) := by gcongr
      _ = (x n + y n) ^ 2 := by rw [hx, hy]; simp only; rw [← add_mul, mul_pow, hNβ]
  calc qfN N β (f + g) ≤ ∑ n ∈ Icc 1 N, (x n + y n) ^ 2 := hq
    _ = A + B + 2 * ∑ n ∈ Icc 1 N, x n * y n := by
        rw [hAx, hBy, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun n _ => by ring
    _ ≤ A + B + 2 * (Real.sqrt A * Real.sqrt B) := by gcongr
    _ = (Real.sqrt A + Real.sqrt B) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]; ring

theorem sqrt_qfN_sum_le {N : ℕ} {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) {ι : Type*} (s : Finset ι)
    (F : ι → ℕ → ℂ) :
    Real.sqrt (qfN N β (fun b => ∑ j ∈ s, F j b)) ≤ ∑ j ∈ s, Real.sqrt (qfN N β (F j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have : qfN N β (fun _ => (0 : ℂ)) = 0 := by
      have := qfN_smul (N := N) β 0 (fun _ => (0 : ℂ)); simp only [zero_mul, norm_zero] at this; simpa using this
    rw [this, Real.sqrt_zero]
  | insert j s hj ih =>
    rw [sum_insert hj]
    have : (fun b => ∑ i ∈ insert j s, F i b) = F j + fun b => ∑ i ∈ s, F i b := by
      funext b; rw [sum_insert hj]; rfl
    rw [this]
    have h2 := sqrt_qfN_add_le (N := N) hβ (F j) (fun b => ∑ i ∈ s, F i b)
    linarith

/-- `t = 2^{1/8}`. -/
theorem t8_facts : 1 < (2 : ℝ) ^ ((1 : ℝ) / 8) ∧ ((2 : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = 2 := by
  refine ⟨Real.one_lt_rpow (by norm_num) (by norm_num), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Card bound for a dyadic level set: if `∑_{b<N} r_b^{3/2} ≤ 1` and `r_b > (1/t)^{8(j+1)}` on `S`,
then `|S| ≤ t^{12(j+1)}`. -/
theorem card_level_le {N : ℕ} (r : ℕ → ℝ) (hr : ∀ b, 0 ≤ r b) (hsum : ∑ b ∈ range N, r b ^ ((3 : ℝ) / 2) ≤ 1)
    (S : Finset ℕ) (hS : S ⊆ range N) (j : ℕ) (hlev : ∀ b ∈ S, (1 / 2 : ℝ) ^ (j + 1) < r b) :
    (S.card : ℝ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 8)) ^ (12 * (j + 1)) := by
  obtain ⟨ht1, ht8⟩ := t8_facts
  set t := (2 : ℝ) ^ ((1 : ℝ) / 8) with ht
  have ht0 : 0 < t := by linarith
  have hhalf : (1 / 2 : ℝ) = (1 / t) ^ 8 := by rw [div_pow, one_pow, ht8]
  have hlow : ∀ b ∈ S, (1 / t) ^ (12 * (j + 1)) < r b ^ ((3 : ℝ) / 2) := by
    intro b hb
    have h1 := hlev b hb
    have h2 : ((1 / 2 : ℝ) ^ (j + 1)) ^ ((3 : ℝ) / 2) < r b ^ ((3 : ℝ) / 2) :=
      Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
    have h3 : ((1 / 2 : ℝ) ^ (j + 1)) ^ ((3 : ℝ) / 2) = (1 / t) ^ (12 * (j + 1)) := by
      rw [hhalf, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      congr 1; push_cast; ring
    rwa [h3] at h2
  have hsumS : ∑ b ∈ S, r b ^ ((3 : ℝ) / 2) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hS fun b _ _ => Real.rpow_nonneg (hr b) _).trans hsum
  have hcardle : (S.card : ℝ) * (1 / t) ^ (12 * (j + 1)) ≤ 1 := by
    calc (S.card : ℝ) * (1 / t) ^ (12 * (j + 1)) = ∑ b ∈ S, (1 / t) ^ (12 * (j + 1)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ S, r b ^ ((3 : ℝ) / 2) := sum_le_sum fun b hb => (hlow b hb).le
      _ ≤ 1 := hsumS
  have hpos : 0 < (1 / t) ^ (12 * (j + 1)) := by positivity
  rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)] at hcardle
  exact hcardle

theorem qfN_congr {N : ℕ} (β : ℕ → ℝ) {f g : ℕ → ℂ} (h : ∀ b < N, f b = g b) : qfN N β f = qfN N β g := by
  unfold qfN; simp only [trN_congr h]

/-- **Green–Tao's dyadic step (4.2) ⇒ (4.1)** at `q = 3/2`, `ε = 1/6`, for any weight `β ≥ 0`. -/
theorem dyadic_step {N : ℕ} {β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n) {C : ℝ} (hC0 : 0 ≤ C)
    (h42 : ∀ g : ℕ → ℂ, (∀ b, ‖g b‖ ≤ 1) →
      qfN N β g ≤ C * (((range N).filter (fun b => g b ≠ 0)).card : ℝ) ^ ((7 : ℝ) / 6))
    (f : ℕ → ℂ) :
    qfN N β f ≤ C * (((2 : ℝ) ^ ((1 : ℝ) / 8)) ^ 7 / (1 - 1 / (2 : ℝ) ^ ((1 : ℝ) / 8))) ^ 2 *
      (∑ b ∈ range N, ‖f b‖ ^ ((3 : ℝ) / 2)) ^ ((4 : ℝ) / 3) := by
  obtain ⟨ht1, ht8⟩ := t8_facts
  set t := (2 : ℝ) ^ ((1 : ℝ) / 8) with ht
  have ht0 : 0 < t := by linarith
  have hit : 1 / t < 1 := by rw [div_lt_one ht0]; exact ht1
  have hit0 : 0 < 1 / t := by positivity
  set K := t ^ 7 / (1 - 1 / t) with hK
  have hK0 : 0 ≤ K := div_nonneg (by positivity) (by linarith)
  set P := ∑ b ∈ range N, ‖f b‖ ^ ((3 : ℝ) / 2) with hPdef
  have hP0 : 0 ≤ P := sum_nonneg fun b _ => Real.rpow_nonneg (norm_nonneg _) _
  rcases eq_or_lt_of_le hP0 with hP | hP
  · -- `f = 0` on `[0, N)`
    have hz : ∀ b < N, f b = 0 := by
      intro b hb
      have h1 := (sum_eq_zero_iff_of_nonneg (fun b _ => Real.rpow_nonneg (norm_nonneg (f b)) ((3 : ℝ) / 2))).mp
        hP.symm b (mem_range.mpr hb)
      rw [Real.rpow_eq_zero (norm_nonneg _) (by norm_num)] at h1
      exact norm_eq_zero.mp h1
    have hq : qfN N β f = 0 := by
      rw [qfN_congr β (g := fun b => (0 : ℂ) * f b) (fun b hb => by rw [hz b hb, zero_mul]), qfN_smul,
        norm_zero]; ring
    rw [hq]; exact mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (Real.rpow_nonneg hP0 _)
  · set M := P ^ ((2 : ℝ) / 3) with hM
    have hM0 : 0 < M := Real.rpow_pos_of_pos hP _
    have hM32 : M ^ ((3 : ℝ) / 2) = P := by
      rw [hM, ← Real.rpow_mul hP0]; norm_num
    have hM2 : M ^ 2 = P ^ ((4 : ℝ) / 3) := by
      rw [hM, ← Real.rpow_natCast, ← Real.rpow_mul hP0]; norm_num
    set r : ℕ → ℝ := fun b => ‖f b‖ / M with hr
    have hr0 : ∀ b, 0 ≤ r b := fun b => div_nonneg (norm_nonneg _) hM0.le
    have hrsum : ∑ b ∈ range N, r b ^ ((3 : ℝ) / 2) = 1 := by
      simp only [hr]
      rw [show (1 : ℝ) = P / M ^ ((3 : ℝ) / 2) by rw [hM32, div_self hP.ne'], hPdef, sum_div]
      exact sum_congr rfl fun b _ => Real.div_rpow (norm_nonneg _) hM0.le _
    have hrle : ∀ b < N, r b ≤ 1 := by
      intro b hb
      by_contra h
      push Not at h
      have h1 : 1 < r b ^ ((3 : ℝ) / 2) := Real.one_lt_rpow h (by norm_num)
      have h2 : r b ^ ((3 : ℝ) / 2) ≤ ∑ b ∈ range N, r b ^ ((3 : ℝ) / 2) :=
        single_le_sum (fun b _ => Real.rpow_nonneg (hr0 b) _) (mem_range.mpr hb)
      linarith
    set supp := (range N).filter (fun b => f b ≠ 0) with hsupp
    have hJex : ∀ b ∈ supp, ∃ J : ℕ, (1 / 2 : ℝ) ^ J < r b := by
      intro b hb
      have hfb := (mem_filter.mp hb).2
      have : 0 < r b := div_pos (norm_pos_iff.mpr hfb) hM0
      exact exists_pow_lt_of_lt_one this (by norm_num)
    choose! Jf hJf using hJex
    set J := ∑ b ∈ supp, Jf b with hJ
    have hJb : ∀ b ∈ supp, (1 / 2 : ℝ) ^ J < r b := fun b hb =>
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (single_le_sum (fun _ _ => Nat.zero_le _) hb)) (hJf b hb)
    -- the dyadic pieces
    set g : ℕ → ℕ → ℂ := fun j b => if b < N ∧ (1 / 2 : ℝ) ^ (j + 1) < r b ∧ r b ≤ (1 / 2 : ℝ) ^ j
      then (((2 : ℝ) ^ j / M : ℝ) : ℂ) * f b else 0 with hg
    have hg1 : ∀ j b, ‖g j b‖ ≤ 1 := by
      intro j b
      simp only [hg]
      split_ifs with hc
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : (2 : ℝ) ^ j / M * ‖f b‖ = 2 ^ j * r b := by simp only [hr]; ring
        rw [this]
        calc (2 : ℝ) ^ j * r b ≤ 2 ^ j * (1 / 2) ^ j := by gcongr; exact hc.2.2
          _ = 1 := by rw [← mul_pow]; norm_num
      · simp
    have hgcard : ∀ j, (((range N).filter (fun b => g j b ≠ 0)).card : ℝ) ≤ t ^ (12 * (j + 1)) := by
      intro j
      refine card_level_le r hr0 hrsum.le _ (filter_subset _ _) j fun b hb => ?_
      have := (mem_filter.mp hb).2
      simp only [hg] at this
      split_ifs at this with hc
      · exact hc.2.1
      · exact absurd rfl this
    have hdec : ∀ b < N, f b = ∑ j ∈ range J, (((M / 2 ^ j : ℝ)) : ℂ) * g j b := by
      intro b hb
      by_cases hfb : f b = 0
      · rw [hfb]; refine (sum_eq_zero fun j _ => ?_).symm
        simp only [hg, hfb, mul_zero, ite_self]
      · have hbs : b ∈ supp := mem_filter.mpr ⟨mem_range.mpr hb, hfb⟩
        have hrb := hJb b hbs
        have hrb1 := hrle b hb
        have hex : ∃ j, (1 / 2 : ℝ) ^ (j + 1) < r b := by
          rcases Nat.eq_zero_or_pos J with h0 | hpos
          · rw [h0, pow_zero] at hrb; linarith
          · exact ⟨J - 1, by rwa [Nat.sub_add_cancel hpos]⟩
        classical
        set j0 := Nat.find hex with hj0
        have hj0spec : (1 / 2 : ℝ) ^ (j0 + 1) < r b := Nat.find_spec hex
        have hj0up : r b ≤ (1 / 2 : ℝ) ^ j0 := by
          rcases Nat.eq_zero_or_pos j0 with h0 | hpos
          · rw [h0, pow_zero]; exact hrb1
          · have := Nat.find_min hex (show j0 - 1 < j0 by omega)
            push Not at this
            rwa [Nat.sub_add_cancel hpos] at this
        have hj0J : j0 < J := by
          by_contra h
          push Not at h
          have : (1 / 2 : ℝ) ^ j0 ≤ (1 / 2) ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
          have h2 : (1 / 2 : ℝ) ^ (j0 + 1) < (1 / 2) ^ j0 := pow_lt_pow_right_of_lt_one₀ (by norm_num)
            (by norm_num) (by omega)
          linarith
        rw [sum_eq_single_of_mem j0 (mem_range.mpr hj0J)]
        · simp only [hg]
          rw [if_pos ⟨hb, hj0spec, hj0up⟩, ← mul_assoc, ← Complex.ofReal_mul]
          have : M / 2 ^ j0 * (2 ^ j0 / M) = 1 := by field_simp
          rw [this, Complex.ofReal_one, one_mul]
        · intro j _ hne
          simp only [hg]
          rw [if_neg, mul_zero]
          rintro ⟨-, h1, h2⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.find_min hex hlt h1
          · have : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ (j0 + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
            linarith
    -- assemble
    have hq : qfN N β f = qfN N β (fun b => ∑ j ∈ range J, (((M / 2 ^ j : ℝ)) : ℂ) * g j b) :=
      qfN_congr β hdec
    have hterm : ∀ j ∈ range J, Real.sqrt (qfN N β (fun b => (((M / 2 ^ j : ℝ)) : ℂ) * g j b)) ≤
        M * Real.sqrt C * t ^ 7 * (1 / t) ^ j := by
      intro j _
      rw [qfN_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
      have h1 := h42 (g j) (hg1 j)
      have h2 : (((range N).filter (fun b => g j b ≠ 0)).card : ℝ) ^ ((7 : ℝ) / 6) ≤ t ^ (14 * (j + 1)) := by
        calc (((range N).filter (fun b => g j b ≠ 0)).card : ℝ) ^ ((7 : ℝ) / 6)
            ≤ (t ^ (12 * (j + 1))) ^ ((7 : ℝ) / 6) := Real.rpow_le_rpow (Nat.cast_nonneg _) (hgcard j) (by norm_num)
          _ = t ^ (14 * (j + 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast]
            congr 1; push_cast; ring
      have h3 : Real.sqrt (qfN N β (g j)) ≤ Real.sqrt C * t ^ (7 * (j + 1)) := by
        calc Real.sqrt (qfN N β (g j)) ≤ Real.sqrt (C * t ^ (14 * (j + 1))) :=
              Real.sqrt_le_sqrt (h1.trans (by gcongr))
          _ = Real.sqrt C * t ^ (7 * (j + 1)) := by
              rw [Real.sqrt_mul hC0, show 14 * (j + 1) = 7 * (j + 1) * 2 by ring, pow_mul,
                Real.sqrt_sq (by positivity)]
      have h2j : (2 : ℝ) ^ j = t ^ (8 * j) := by rw [pow_mul, ht8]
      calc M / 2 ^ j * Real.sqrt (qfN N β (g j)) ≤ M / 2 ^ j * (Real.sqrt C * t ^ (7 * (j + 1))) := by gcongr
        _ = M * Real.sqrt C * t ^ 7 * (1 / t) ^ j := by
            rw [h2j, show 8 * j = j + 7 * j by ring, show 7 * (j + 1) = 7 + 7 * j by ring, pow_add, pow_add,
              one_div_pow]
            field_simp
    have hsq : Real.sqrt (qfN N β f) ≤ M * Real.sqrt C * K := by
      rw [hq]
      refine (sqrt_qfN_sum_le hβ (range J) (fun j b => (((M / 2 ^ j : ℝ)) : ℂ) * g j b)).trans ?_
      refine (sum_le_sum hterm).trans ?_
      rw [← mul_sum, hK]
      have hgeom : ∑ j ∈ range J, (1 / t) ^ j ≤ 1 / (1 - 1 / t) := by
        rw [range_eq_Ico]
        calc ∑ j ∈ Ico 0 J, (1 / t) ^ j ≤ (1 / t) ^ 0 / (1 - 1 / t) := geom_sum_Ico_le_of_lt_one hit0.le hit
          _ = 1 / (1 - 1 / t) := by rw [pow_zero]
      calc M * Real.sqrt C * t ^ 7 * ∑ j ∈ range J, (1 / t) ^ j
          ≤ M * Real.sqrt C * t ^ 7 * (1 / (1 - 1 / t)) := by gcongr
        _ = M * Real.sqrt C * (t ^ 7 / (1 - 1 / t)) := by ring
    have hq0 := qfN_nonneg hβ (N := N) f
    have := (Real.sqrt_le_left (by positivity)).mp hsq
    calc qfN N β f ≤ (M * Real.sqrt C * K) ^ 2 := this
      _ = C * K ^ 2 * M ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hC0]; ring
      _ = C * K ^ 2 * P ^ ((4 : ℝ) / 3) := by rw [hM2]

/-- **Green–Tao (4.2)**, set version, at `ε = 1/6`, for the Selberg weight at `R = ⌊N^{1/20}⌋`:
for `‖f‖ ≤ 1` the restriction quadratic form is at most `C · |supp f|^{7/6}`. -/
def GTProp42set : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ f : ℕ → ℂ, (∀ b, ‖f b‖ ≤ 1) →
    qfN N (selBeta ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊) f ≤
      C * (((range N).filter (fun b => f b ≠ 0)).card : ℝ) ^ ((7 : ℝ) / 6)

/-- Green–Tao's dyadic decomposition: (4.2) ⇒ (4.1). -/
theorem gtProp41_of_42set (h : GTProp42set) : GTProp41 := by
  obtain ⟨C, N₀, hC⟩ := h
  set C' := max C 0
  refine ⟨C' * (((2 : ℝ) ^ ((1 : ℝ) / 8)) ^ 7 / (1 - 1 / (2 : ℝ) ^ ((1 : ℝ) / 8))) ^ 2, max N₀ 1, fun N hN f => ?_⟩
  have hR := (rpow20_facts (le_of_max_le_right hN)).1
  have := dyadic_step (N := N) (fun n => selBeta_nonneg hR n) (le_max_right C 0)
    (fun g hg => (hC N (le_of_max_le_left hN) g hg).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))) f
  exact this

/-- The theorem from Green–Tao's set estimate (4.2) and the minor-arc part of Lemma P. -/
theorem targetR_of_GT42set_minor (hGT : GTProp42set) (hmin : LemmaPMinor) : MainTheorem gammaR :=
  targetR_of_GT41_minor (gtProp41_of_42set hGT) hmin

end RamseyGoldbach
