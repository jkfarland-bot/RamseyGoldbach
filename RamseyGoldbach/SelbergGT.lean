/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import RamseyGoldbach.SelbergMean
import RamseyGoldbach.LemmaPMajor

/-!
# `RestrictionSel` from Green–Tao's Proposition 4.2, verbatim

Green–Tao (2006, Proposition 4.2, (4.8)) state, for `R ≪ N^{1/10}`, any complex `a_n` and `p > 2`,
`‖E_{n≤N} a_n β_R(n) e(nθ)‖_{L^p(𝕋)} ≪_p N^{−1/p} (E_{n≤N} |a_n|² β_R(n))^{1/2}`.
`GTProp42` is this at `p = 3`, `R = ⌊N^{1/20}⌋` (their choice in the proof of their Theorem 1.1), multiplied
out: `∫₀¹ |∑_{n≤N} a_n β_R(n) e(nθ)|³ ≤ C N² (E|a_n|²β_R(n))^{3/2}`.

`restrictionSel_of_GT : GTProp42 → RestrictionSel` takes `a_n = f(n)/β_R(n)` (so `|a_n| ≤ 1`) and uses the
mean bound `∑_{n≤N} β_R(n) ≤ N + R³ ≤ 2N` proved in `SelbergMean.lean`. We also record their crude
bound (3.2) in the form `β_R(n) ≤ R τ(n)²` (`selBeta_le`).
-/

namespace RamseyGoldbach

open Finset Real MeasureTheory

/-- **Green–Tao, Proposition 4.2, (4.8)** at `p = 3`, `R = ⌊N^{1/20}⌋`, `F(n) = n`. -/
def GTProp42 : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ → ℂ,
    ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ Icc 1 N,
        a n * (selBeta ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ n : ℂ) * eAdd (n * θ)‖ ^ 3 ≤
      C * (N : ℝ) ^ 2 *
        Real.sqrt ((1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * selBeta ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ n) ^ 3

/-- **`RestrictionSel` follows from Green–Tao's Proposition 4.2.** -/
theorem restrictionSel_of_GT (h : GTProp42) : RestrictionSel := by
  obtain ⟨C, N₀, hC⟩ := h
  refine ⟨3 * max C 0, max N₀ 1, fun N hN f hsupp hf => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hR1, -, hR3, -⟩ := rpow20_facts hN1
  set R := ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ with hRdef
  set a : ℕ → ℂ := fun n => if selBeta R n = 0 then 0 else f n / (selBeta R n : ℂ) with ha
  have hab : ∀ n, a n * (selBeta R n : ℂ) = f n := by
    intro n
    simp only [ha]
    split_ifs with h0
    · have : ‖f n‖ ≤ 0 := h0 ▸ hf n
      rw [zero_mul, norm_le_zero_iff.mp this]
    · exact div_mul_cancel₀ _ (by exact_mod_cast h0)
  have ha1 : ∀ n, ‖a n‖ ≤ 1 := by
    intro n
    simp only [ha]
    split_ifs with h0
    · simp
    · have hb := selBeta_nonneg hR1 n
      have hpos : 0 < selBeta R n := lt_of_le_of_ne hb (Ne.symm h0)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb, div_le_one hpos]
      exact hf n
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hmean : (1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * selBeta R n ≤ 2 := by
    have h1 : ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * selBeta R n ≤ ∑ n ∈ Icc 1 N, selBeta R n := by
      refine sum_le_sum fun n _ => ?_
      have hb := selBeta_nonneg hR1 n
      have : ‖a n‖ ^ 2 ≤ 1 := by
        have := ha1 n; nlinarith [norm_nonneg (a n)]
      nlinarith
    have h2 : ∑ n ∈ Icc 1 N, selBeta R n ≤ N + (R : ℝ) ^ 3 := by
      have := sum_selBeta_le hR1 N
      have hI : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
      rwa [← hI] at this
    rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
    linarith
  have hsqrt : Real.sqrt ((1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * selBeta R n) ^ 3 ≤ 3 := by
    have hs : Real.sqrt ((1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * selBeta R n) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt hmean
    have h2 : Real.sqrt 2 ^ 3 ≤ 3 := by
      have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2 : Real.sqrt 2 ≤ 1.5 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    calc _ ≤ Real.sqrt 2 ^ 3 := by gcongr
      _ ≤ 3 := h2
  have hexp : ∀ α, expSum N f α = ∑ n ∈ Icc 1 N, a n * (selBeta R n : ℂ) * eAdd (n * α) := by
    intro α
    unfold expSum
    simp_rw [hab]
    symm
    refine sum_subset (fun n hn => mem_range.mpr (by have := (mem_Icc.mp hn).2; omega)) fun n hn hn' => ?_
    have hn0 : n = 0 := by
      by_contra h
      exact hn' (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h, by have := mem_range.mp hn; omega⟩)
    have : f n = 0 := by
      by_contra hne
      have := (hsupp n hne).1
      omega
    rw [this, zero_mul]
  have hint := hC N ((le_max_left _ _).trans hN) a
  rw [← hRdef] at hint
  simp_rw [← hexp] at hint
  calc ∫ α in (0 : ℝ)..1, ‖expSum N f α‖ ^ 3
      ≤ C * (N : ℝ) ^ 2 * Real.sqrt ((1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * selBeta R n) ^ 3 := hint
    _ ≤ max C 0 * (N : ℝ) ^ 2 * Real.sqrt ((1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * selBeta R n) ^ 3 := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (N : ℝ) ^ 2 * 3 := by
        gcongr
    _ = 3 * max C 0 * (N : ℝ) ^ 2 := by ring

/-- Green–Tao's crude bound (3.2) for `F(n) = n`: `β_R(n) ≤ R τ(n)²`. -/
theorem selBeta_le {R : ℕ} (hR : 1 ≤ R) (n : ℕ) : selBeta R n ≤ R * (n.divisors.card : ℝ) ^ 2 := by
  unfold selBeta
  have hG := selG_le R
  have hG1 := selG_one_le hR
  have hs : |∑ d ∈ n.divisors.filter (· ≤ R), selLam R d| ≤ n.divisors.card := by
    calc |∑ d ∈ n.divisors.filter (· ≤ R), selLam R d|
        ≤ ∑ d ∈ n.divisors.filter (· ≤ R), |selLam R d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ n.divisors.filter (· ≤ R), (1 : ℝ) := sum_le_sum fun d _ => abs_selLam_le_one hR d
      _ = ((n.divisors.filter (· ≤ R)).card : ℝ) := by simp
      _ ≤ n.divisors.card := by exact_mod_cast card_filter_le _ _
  have hsq : (∑ d ∈ n.divisors.filter (· ≤ R), selLam R d) ^ 2 ≤ (n.divisors.card : ℝ) ^ 2 := by
    rw [← sq_abs]; gcongr
  calc selG R * (∑ d ∈ n.divisors.filter (· ≤ R), selLam R d) ^ 2
      ≤ R * (n.divisors.card : ℝ) ^ 2 := by
        gcongr
/-- **What is left of the whole theorem, in published form**: Green–Tao's Proposition 4.2 (proved in their
paper without `L`-functions) and the minor-arc part of Lemma P. -/
theorem targetR_of_GT_minor (hGT : GTProp42) (hmin : LemmaPMinor) : MainTheorem gammaR :=
  targetR_of_Sel_minor (restrictionSel_of_GT hGT) hmin

end RamseyGoldbach
