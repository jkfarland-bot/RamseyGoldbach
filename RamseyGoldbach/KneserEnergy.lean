module

public import RamseyGoldbach.WReflection
public import RamseyGoldbach.Fourier

@[expose] public section

/-!
# Theorem W, steps (c)–(d): a set with almost full additive energy

`NOTE_THETA3_v1_1` §3.2, proof of Theorem W, steps (c)–(d). For `f : ZMod N → [0,1]` with mean `μ`
put `P = 𝔼_{c₁,t,c₄} f(c₁) f(c₁+t) f(c₄+t) (1 - f(c₄))` (for `f = 1_C` this is
`Pr(c₁, c₂, c₃ ∈ C, c₁ - c₂ + c₃ ∉ C)`).

**Theorem (`kneser_three`).** If `gcd(N, 6) = 1` then
`P ≥ μ(1-μ) (μ² - ((24μ+1)/28)²)`.

The right side is positive exactly when `1/4 < μ < 1`. Proof: (c) the additive energy
`𝔼 f(c₁)f(c₁+t)f(c₄+t)f(c₄) = μ³ - P` is at most `μ⁴ + M² μ(1-μ)`, where `M = max_{k≠0} |f̂(k)|/N`;
(d) if `|f̂(k)| = MN` then `|f̂(sk)| ≥ N(μ - s²(μ - M))` for `s = 2, 3`, because
`1 - Re z^s ≤ s²(1 - Re z)` for `|z| = 1`; since `0, k, 2k, 3k` are distinct (`gcd(N,6) = 1`),
Parseval gives `μ² + M² + (μ-4(μ-M))₊² + (μ-9(μ-M))₊² ≤ μ`, hence `M ≤ (24μ+1)/28`.

This replaces the note's step (d) (an arc-measure argument that needs the order of the character
to exceed `L`): only characters of order `2` and `3` have to be excluded.
-/

namespace RamseyGoldbach.Sparse

open Finset

variable {N : ℕ} [NeZero N]

theorem mean3_chain_one (f : ZMod N → ℝ) :
    mean3 (chainW f (fun _ => 1)) = mean f ^ 3 := by
  unfold mean3 chainW mean
  have : ∑ c₁ : ZMod N, ∑ t : ZMod N, ∑ c₄ : ZMod N, f c₁ * f (c₁ + t) * f (c₄ + t) * 1 =
      (∑ x, f x) ^ 3 := by
    simp only [mul_one]
    have h1 : ∀ t : ZMod N, ∑ c₄, f (c₄ + t) = ∑ x, f x := fun t =>
      Equiv.sum_comp (Equiv.addRight t) f
    have h2 : ∀ c₁ : ZMod N, ∑ t, f (c₁ + t) = ∑ x, f x := fun c₁ =>
      Equiv.sum_comp (Equiv.addLeft c₁) f
    calc ∑ c₁ : ZMod N, ∑ t : ZMod N, ∑ c₄ : ZMod N, f c₁ * f (c₁ + t) * f (c₄ + t)
        = ∑ c₁ : ZMod N, ∑ t : ZMod N, f c₁ * f (c₁ + t) * ∑ x, f x :=
          sum_congr rfl fun c₁ _ => sum_congr rfl fun t _ => by rw [← h1 t, mul_sum]
      _ = ∑ c₁ : ZMod N, f c₁ * (∑ x, f x) * ∑ x, f x :=
          sum_congr rfl fun c₁ _ => by rw [← sum_mul, ← mul_sum, h2]
      _ = (∑ x, f x) ^ 3 := by rw [← sum_mul, ← sum_mul]; ring
  rw [this, mul_pow, inv_pow]

theorem mean3_chain_sub (f : ZMod N → ℝ) :
    mean3 (chainW f (fun z => 1 - f z)) =
      mean3 (chainW f (fun _ => 1)) - mean3 (chainW f f) := by
  unfold mean3 chainW
  rw [← mul_sub]
  congr 1
  simp_rw [← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The additive energy as a chain sum. -/
theorem chain_energy (f : ZMod N → ℝ) :
    ∑ c₁, ∑ t, ∑ c₄, chainW f f c₁ t c₄ = ∑ z, sconv f f z ^ 2 := by
  unfold sconv chainW
  simp_rw [sq, sum_mul_sum]
  -- right side: `∑_z ∑_x ∑_y f x f(z-x) f y f(z-y)`; move `z` inside
  rw [sum_comm3 (fun z x y => f x * f (z - x) * (f y * f (z - y)))]
  symm
  refine sum_congr rfl fun c₁ _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft c₁)]
  refine sum_congr rfl fun t _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft (c₁ + t))]
  refine sum_congr rfl fun c₄ _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [show c₁ + t + c₄ - c₁ = c₄ + t by ring, show c₁ + t + c₄ - (c₁ + t) = c₄ by ring]
  ring

open RamseyGoldbach.Fourier ComplexConjugate

/-- `1 - s²(1 - Re z) ≤ Re z^s` for `|z| = 1`, `s = 2`. -/
theorem re_sq_ge {z : ℂ} (hz : ‖z‖ = 1) : 1 - 4 * (1 - z.re) ≤ (z ^ 2).re := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z; rw [hz, Complex.normSq_apply] at this; nlinarith
  have hr : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  rw [sq, Complex.mul_re]; nlinarith

/-- `1 - s²(1 - Re z) ≤ Re z^s` for `|z| = 1`, `s = 3`. -/
theorem re_cube_ge {z : ℂ} (hz : ‖z‖ = 1) : 1 - 9 * (1 - z.re) ≤ (z ^ 3).re := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z; rw [hz, Complex.normSq_apply] at this; nlinarith
  have hr : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have hr' : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
  have e : (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
    rw [pow_succ, sq, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
  rw [e]
  have : z.im ^ 2 = 1 - z.re ^ 2 := by linarith
  rw [this]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (z.re + 1)), sq_nonneg (z.re - 1)]

/-- The complexification of a real weight. -/
noncomputable def cplx (f : ZMod N → ℝ) : ZMod N → ℂ := fun x => (f x : ℂ)

theorem conv_cplx (f : ZMod N → ℝ) (z : ZMod N) :
    conv (cplx f) (cplx f) z = ((sconv f f z : ℝ) : ℂ) := by
  simp [conv, sconv, cplx]

theorem ft_cplx_zero (f : ZMod N → ℝ) : ft (cplx f) 0 = ((∑ x, f x : ℝ) : ℂ) := by
  simp [ft, cplx]

theorem sum_norm_ft_sq_le {f : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∑ k, ‖ft (cplx f) k‖ ^ 2 ≤ (N : ℝ) * ∑ x, f x := by
  rw [sum_normSq_ft]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  simp only [cplx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [h0 x, h1 x]

theorem sum_norm_ft_four (f : ZMod N → ℝ) :
    ∑ k, ‖ft (cplx f) k‖ ^ 4 = (N : ℝ) * ∑ z, sconv f f z ^ 2 := by
  rw [← energy_eq]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [conv_cplx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem ch_two (x k : ZMod N) : ch (-(x * (2 * k))) = ch (-(x * k)) ^ 2 := by
  rw [show -(x * (2 * k)) = -(x * k) + -(x * k) by ring, ch_add, sq]

theorem ch_three (x k : ZMod N) : ch (-(x * (3 * k))) = ch (-(x * k)) ^ 3 := by
  rw [show -(x * (3 * k)) = -(x * k) + -(x * k) + -(x * k) by ring, ch_add, ch_add]; ring

/-- A unit `w` with `Re(w y) = |y|`. -/
theorem exists_phase (y : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ (w * y).re = ‖y‖ := by
  by_cases hy : y = 0
  · exact ⟨1, by simp, by simp [hy]⟩
  · have hn : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
    refine ⟨conj y / ‖y‖, ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hy)]
    · rw [div_mul_eq_mul_div, mul_comm (conj y), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rw [sq, mul_div_assoc, div_self hn, mul_one]
      simp

/-- **Step (d).** For `f ≥ 0` and `s = 2, 3`: `|f̂(sk)| ≥ A - s²(A - |f̂(k)|)`, `A = ∑ f`. -/
theorem ft_multiple_ge {f : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ f x) (k : ZMod N) :
    ∑ x, f x - 4 * (∑ x, f x - ‖ft (cplx f) k‖) ≤ ‖ft (cplx f) (2 * k)‖ ∧
      ∑ x, f x - 9 * (∑ x, f x - ‖ft (cplx f) k‖) ≤ ‖ft (cplx f) (3 * k)‖ := by
  obtain ⟨w, hw, hwy⟩ := exists_phase (ft (cplx f) k)
  have hz : ∀ x, ‖w * ch (-(x * k))‖ = 1 := fun x => by rw [norm_mul, hw, norm_ch, one_mul]
  have base : ∑ x, f x * (w * ch (-(x * k))).re = ‖ft (cplx f) k‖ := by
    rw [← hwy]
    simp only [ft, cplx, mul_sum, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have bound : ∀ (s : ℕ) (c : ℝ) (y : ℂ),
      (∀ x, 1 - c * (1 - (w * ch (-(x * k))).re) ≤ ((w * ch (-(x * k))) ^ s).re) →
      (w ^ s * y).re = ∑ x, f x * ((w * ch (-(x * k))) ^ s).re →
      ∑ x, f x - c * (∑ x, f x - ‖ft (cplx f) k‖) ≤ ‖y‖ := by
    intro s c y hpt hre
    have h1 : ∑ x, f x * (1 - c * (1 - (w * ch (-(x * k))).re)) ≤
        ∑ x, f x * ((w * ch (-(x * k))) ^ s).re :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (h0 x)
    have h2 : ∑ x, f x * (1 - c * (1 - (w * ch (-(x * k))).re)) =
        ∑ x, f x - c * (∑ x, f x - ∑ x, f x * (w * ch (-(x * k))).re) := by
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    have h3 : (w ^ s * y).re ≤ ‖y‖ := by
      calc (w ^ s * y).re ≤ ‖w ^ s * y‖ := Complex.re_le_norm _
        _ = ‖y‖ := by rw [norm_mul, norm_pow, hw, one_pow, one_mul]
    rw [base] at h2
    linarith
  constructor
  · refine bound 2 4 _ (fun x => re_sq_ge (hz x)) ?_
    simp only [ft, cplx, mul_sum, Complex.re_sum, ch_two]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_pow, show w ^ 2 * (↑(f x) * ch (-(x * k)) ^ 2) = ↑(f x) * (w ^ 2 * ch (-(x * k)) ^ 2)
      by ring, Complex.re_ofReal_mul]
  · refine bound 3 9 _ (fun x => re_cube_ge (hz x)) ?_
    simp only [ft, cplx, mul_sum, Complex.re_sum, ch_three]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_pow, show w ^ 3 * (↑(f x) * ch (-(x * k)) ^ 3) = ↑(f x) * (w ^ 3 * ch (-(x * k)) ^ 3)
      by ring, Complex.re_ofReal_mul]

theorem distinct_multiples (hN6 : N.Coprime 6) {k : ZMod N} (hk : k ≠ 0) :
    (2 : ZMod N) * k ≠ 0 ∧ (3 : ZMod N) * k ≠ 0 ∧ (2 : ZMod N) * k ≠ k ∧ (3 : ZMod N) * k ≠ k ∧
      (3 : ZMod N) * k ≠ 2 * k := by
  have u2 : IsUnit (2 : ZMod N) := by
    have := (ZMod.isUnit_iff_coprime 2 N).mpr (hN6.coprime_dvd_right (by norm_num)).symm
    simpa using this
  have u3 : IsUnit (3 : ZMod N) := by
    have := (ZMod.isUnit_iff_coprime 3 N).mpr (hN6.coprime_dvd_right (by norm_num)).symm
    simpa using this
  have h2 : (2 : ZMod N) * k ≠ 0 := fun h => hk ((IsUnit.mul_right_eq_zero u2).mp h)
  have h3 : (3 : ZMod N) * k ≠ 0 := fun h => hk ((IsUnit.mul_right_eq_zero u3).mp h)
  refine ⟨h2, h3, fun h => hk ?_, fun h => h2 ?_, fun h => hk ?_⟩
  · linear_combination h
  · linear_combination h
  · linear_combination h

/-- **Steps (c)–(d) of Theorem W.** If `gcd(N, 6) = 1` and `0 ≤ f ≤ 1` has mean `μ`, then
`P = 𝔼 f(c₁)f(c₁+t)f(c₄+t)(1-f(c₄)) ≥ μ(1-μ)(μ² - ((24μ+1)/28)²)`. -/
theorem kneser_three (hN6 : N.Coprime 6) {f : ZMod N → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) :
    mean f * (1 - mean f) * (mean f ^ 2 - ((24 * mean f + 1) / 28) ^ 2) ≤
      mean3 (chainW f (fun z => 1 - f z)) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set A := ∑ x, f x with hA
  set μ := mean f
  have hμA : A = N * μ := by simp only [μ, mean, A]; field_simp
  have hA0 : 0 ≤ A := sum_nonneg fun x _ => h0 x
  have hμ0 : 0 ≤ μ := by rw [hμA] at hA0; exact nonneg_of_mul_nonneg_right (by linarith) hN
  have hμ1 : μ ≤ 1 := by
    have : A ≤ N := by
      calc A ≤ ∑ _x : ZMod N, (1 : ℝ) := sum_le_sum fun x _ => h1 x
        _ = N := by simp
    rw [hμA] at this; nlinarith
  set Y : ZMod N → ℝ := fun k => ‖ft (cplx f) k‖
  have hY0 : Y 0 = A := by
    simp only [Y, ft_cplx_zero, Complex.norm_real, Real.norm_eq_abs]; exact abs_of_nonneg hA0
  have hYnn : ∀ k, 0 ≤ Y k := fun k => norm_nonneg _
  have hpars : ∑ k, Y k ^ 2 ≤ N * A := sum_norm_ft_sq_le h0 h1
  set E := mean3 (chainW f f)
  have hE : ∑ k, Y k ^ 4 = (N : ℝ) ^ 4 * E := by
    simp only [Y]; rw [sum_norm_ft_four, ← chain_energy]
    simp only [E, mean3]; field_simp
  have hP : mean3 (chainW f (fun z => 1 - f z)) = μ ^ 3 - E := by
    rw [mean3_chain_sub, mean3_chain_one]
  set B := (24 * μ + 1) / 28
  -- the key frequency
  obtain ⟨X, hX0, hXE, hXB⟩ : ∃ X : ℝ, 0 ≤ X ∧ E ≤ μ ^ 4 + X ^ 2 * (μ - μ ^ 2) ∧
      (4 * μ ≤ 1 ∨ X ≤ B) := by
    by_cases hne : (univ.erase (0 : ZMod N)).Nonempty
    · obtain ⟨k, hkmem, hkmax⟩ := exists_max_image (univ.erase (0 : ZMod N)) Y hne
      have hk : k ≠ 0 := ne_of_mem_erase hkmem
      refine ⟨Y k / N, div_nonneg (hYnn k) hN.le, ?_, ?_⟩
      · -- energy bound
        have s4 : ∑ k', Y k' ^ 4 = Y 0 ^ 4 + ∑ k' ∈ univ.erase 0, Y k' ^ 4 :=
          (add_sum_erase _ _ (mem_univ 0)).symm
        have s2 : ∑ k', Y k' ^ 2 = Y 0 ^ 2 + ∑ k' ∈ univ.erase 0, Y k' ^ 2 :=
          (add_sum_erase _ _ (mem_univ 0)).symm
        have b4 : ∑ k' ∈ univ.erase 0, Y k' ^ 4 ≤ Y k ^ 2 * ∑ k' ∈ univ.erase 0, Y k' ^ 2 := by
          rw [mul_sum]
          refine sum_le_sum fun k' hk' => ?_
          have := hkmax k' hk'
          have hk'0 := hYnn k'
          nlinarith [mul_le_mul this this hk'0 (hYnn k)]
        have b2 : ∑ k' ∈ univ.erase 0, Y k' ^ 2 ≤ N * A - A ^ 2 := by
          rw [hY0] at s2; linarith
        have b3 : Y k ^ 2 * ∑ k' ∈ univ.erase 0, Y k' ^ 2 ≤ Y k ^ 2 * (N * A - A ^ 2) :=
          mul_le_mul_of_nonneg_left b2 (sq_nonneg _)
        have hmain : (N : ℝ) ^ 4 * E ≤ A ^ 4 + Y k ^ 2 * (N * A - A ^ 2) := by
          rw [← hE, s4, hY0]; linarith
        rw [hμA] at hmain
        have hN4 : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
        rw [div_pow]
        have : (N : ℝ) ^ 4 * E ≤ (N : ℝ) ^ 4 * (μ ^ 4 + Y k ^ 2 / (N : ℝ) ^ 2 * (μ - μ ^ 2)) := by
          have e : (N : ℝ) ^ 4 * (μ ^ 4 + Y k ^ 2 / (N : ℝ) ^ 2 * (μ - μ ^ 2)) =
              (N * μ) ^ 4 + Y k ^ 2 * (N * (N * μ) - (N * μ) ^ 2) := by field_simp
          rw [e]; exact hmain
        exact le_of_mul_le_mul_left this hN4
      · -- the three-frequency bound
        obtain ⟨d2, d3, d21, d31, d32⟩ := distinct_multiples hN6 hk
        obtain ⟨g2, g3⟩ := ft_multiple_ge h0 k
        have hsub : ({0, k, 2 * k, 3 * k} : Finset (ZMod N)) ⊆ univ := subset_univ _
        have hS : ∑ k' ∈ ({0, k, 2 * k, 3 * k} : Finset (ZMod N)), Y k' ^ 2 =
            Y 0 ^ 2 + Y k ^ 2 + Y (2 * k) ^ 2 + Y (3 * k) ^ 2 := by
          rw [sum_insert, sum_insert, Finset.sum_pair (Ne.symm d32)]
          · ring
          · simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm d21, Ne.symm d31⟩
          · simp only [mem_insert, mem_singleton, not_or]
            exact ⟨Ne.symm hk, Ne.symm d2, Ne.symm d3⟩
        have h4 : Y 0 ^ 2 + Y k ^ 2 + Y (2 * k) ^ 2 + Y (3 * k) ^ 2 ≤ N * A := by
          rw [← hS]
          exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans hpars
        rw [hY0] at h4
        change A - 4 * (A - Y k) ≤ Y (2 * k) at g2
        change A - 9 * (A - Y k) ≤ Y (3 * k) at g3
        by_cases hq : 4 * μ ≤ 1
        · exact Or.inl hq
        right
        by_contra hXB
        push Not at hXB
        set X := Y k / N
        have hYk : Y k = N * X := by simp only [X]; field_simp
        rw [hμA, hYk] at g2 g3
        rw [hμA, hYk] at h4
        have hδ : μ - X < (4 * μ - 1) / 28 := by simp only [B] at hXB; linarith
        have p2 : 0 < μ - 4 * (μ - X) := by nlinarith
        have p3 : 0 < μ - 9 * (μ - X) := by nlinarith
        have y2 : N * (μ - 4 * (μ - X)) ≤ Y (2 * k) := by linarith
        have y3 : N * (μ - 9 * (μ - X)) ≤ Y (3 * k) := by linarith
        have q2 := pow_le_pow_left₀ (by positivity) y2 2
        have q3 := pow_le_pow_left₀ (by positivity) y3 2
        have key : (N : ℝ) ^ 2 * (μ ^ 2 + X ^ 2 + (μ - 4 * (μ - X)) ^ 2 + (μ - 9 * (μ - X)) ^ 2) ≤
            (N : ℝ) ^ 2 * μ := by nlinarith
        have key' := le_of_mul_le_mul_left key (by positivity)
        have hμpos : 0 < μ := by linarith
        nlinarith [sq_nonneg (μ - X)]
    · refine ⟨0, le_rfl, ?_, Or.inr (by simp only [B]; positivity)⟩
      rw [not_nonempty_iff_eq_empty] at hne
      have s4 : ∑ k', Y k' ^ 4 = Y 0 ^ 4 := by
        rw [← add_sum_erase _ _ (mem_univ 0), hne, sum_empty, add_zero]
      rw [hE, hY0, hμA] at s4
      have hN4 : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
      have : (N : ℝ) ^ 4 * E = (N : ℝ) ^ 4 * μ ^ 4 := by rw [s4]; ring
      have := mul_left_cancel₀ hN4.ne' this
      simp [this]
  -- conclusion
  rw [hP]
  have hPE : μ * (1 - μ) * (μ ^ 2 - X ^ 2) ≤ μ ^ 3 - E := by nlinarith
  have hm : 0 ≤ μ * (1 - μ) := mul_nonneg hμ0 (by linarith)
  rcases hXB with hq | hq
  · have hB : μ ≤ B := by simp only [B]; linarith
    have : μ ^ 2 - B ^ 2 ≤ 0 := by nlinarith
    have hP0 : 0 ≤ μ ^ 3 - E := by
      rw [← hP]; unfold mean3 chainW
      refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => ?_)
      exact mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _)) (sub_nonneg.mpr (h1 _))
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm this]
  · have : X ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hX0 hq 2
    nlinarith [mul_le_mul_of_nonneg_left (show μ ^ 2 - B ^ 2 ≤ μ ^ 2 - X ^ 2 by linarith) hm]

end RamseyGoldbach.Sparse
