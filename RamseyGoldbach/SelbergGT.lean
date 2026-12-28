/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.SelbergMean
public import RamseyGoldbach.LemmaPMajor

@[expose] public section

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

/-- **Green–Tao, Proposition 4.2, (4.7)** at `p = 3`, `R = ⌊N^{1/20}⌋`, `F(n) = n`: the discrete extension estimate
`∑_{b ∈ ℤ_N} |E_{n≤N} a_n β_R(n) e_N(−bn)|³ ≪ (E_{n≤N} |a_n|² β_R(n))^{3/2}`. -/
def GTProp47 : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ → ℂ,
    ∑ b ∈ range N, ‖(1 / (N : ℂ)) * ∑ n ∈ Icc 1 N,
        a n * (selBeta ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ n : ℂ) * eAdd (-((b : ℝ) * n) / N)‖ ^ 3 ≤
      C * Real.sqrt ((1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * selBeta ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ n) ^ 3

/-- **(4.7) implies (4.8)** (Green–Tao's own deduction): apply (4.7) to `a_n e(nθ)` and integrate in `θ`. -/
theorem gtProp42_of_47 (h : GTProp47) : GTProp42 := by
  obtain ⟨C, N₀, hC⟩ := h
  refine ⟨C, max N₀ 1, fun N hN a => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  set R := ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ with hRdef
  set E := Real.sqrt ((1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * selBeta R n) ^ 3 with hE
  set F : ℝ → ℂ := fun θ => ∑ n ∈ Icc 1 N, a n * (selBeta R n : ℂ) * eAdd (n * θ) with hF
  have hFc : Continuous F := by simp only [hF]; unfold eAdd; fun_prop
  have hGc : Continuous fun θ => ‖F θ‖ ^ 3 := hFc.norm.pow 3
  have hFper : ∀ θ, F (θ + 1) = F θ := by
    intro θ
    simp only [hF]
    refine sum_congr rfl fun n _ => ?_
    have hn : eAdd (n : ℝ) = 1 := by have := eAdd_int (n : ℤ); simpa using this
    rw [mul_add, mul_one, eAdd_add, hn, mul_one]
  have hper : Function.Periodic (fun θ => ‖F θ‖ ^ 3) 1 := fun θ => by
    simp only [hFper θ]
  -- pointwise bound from (4.7)
  have hpt : ∀ θ : ℝ, ∑ b ∈ range N, ‖F (θ - b / N)‖ ^ 3 ≤ (N : ℝ) ^ 3 * (C * E) := by
    intro θ
    have h1 := hC N ((le_max_left _ _).trans hN) (fun n => a n * eAdd (n * θ))
    rw [← hRdef] at h1
    have hnorm : ∀ n, ‖a n * eAdd (n * θ)‖ = ‖a n‖ := fun n => by rw [norm_mul, norm_eAdd, mul_one]
    simp only [hnorm] at h1
    have hterm : ∀ b ∈ range N, ‖(1 / (N : ℂ)) * ∑ n ∈ Icc 1 N,
        a n * eAdd (n * θ) * (selBeta R n : ℂ) * eAdd (-((b : ℝ) * n) / N)‖ ^ 3 =
        ‖F (θ - b / N)‖ ^ 3 / (N : ℝ) ^ 3 := by
      intro b _
      have hsum : ∑ n ∈ Icc 1 N, a n * eAdd (n * θ) * (selBeta R n : ℂ) * eAdd (-((b : ℝ) * n) / N) =
          F (θ - b / N) := by
        simp only [hF]
        refine sum_congr rfl fun n _ => ?_
        have he : eAdd ((n : ℝ) * (θ - b / N)) = eAdd (n * θ) * eAdd (-((b : ℝ) * n) / N) := by
          rw [← eAdd_add]; congr 1; ring
        rw [he]; ring
      rw [hsum, norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast, div_pow, one_pow,
        one_div_mul_eq_div]
    rw [sum_congr rfl hterm, ← sum_div, div_le_iff₀ (by positivity)] at h1
    linarith
  -- integrate
  have hshift : ∀ c : ℝ, ∫ θ in (0 : ℝ)..1, ‖F (θ - c)‖ ^ 3 = ∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 3 := by
    intro c
    rw [intervalIntegral.integral_comp_sub_right (fun θ => ‖F θ‖ ^ 3) c, zero_sub,
      show (1 : ℝ) - c = -c + 1 by ring, hper.intervalIntegral_add_eq (-c) 0, zero_add]
  have hint : ∫ θ in (0 : ℝ)..1, ∑ b ∈ range N, ‖F (θ - b / N)‖ ^ 3 ≤
      ∫ θ in (0 : ℝ)..1, (N : ℝ) ^ 3 * (C * E) :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_finsetSum _ fun b _ => hGc.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 1)
      intervalIntegrable_const (fun θ _ => hpt θ)
  have hci : ∀ b : ℕ, Continuous fun θ => ‖F (θ - b / N)‖ ^ 3 := fun b =>
    hGc.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_finsetSum (f := fun (b : ℕ) (θ : ℝ) => ‖F (θ - b / N)‖ ^ 3)
    (fun b _ => (hci b).intervalIntegrable 0 1)] at hint
  simp only [hshift, sum_const, card_range, nsmul_eq_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, one_mul] at hint
  have : (N : ℝ) * ∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 3 ≤ (N : ℝ) * ((N : ℝ) ^ 2 * (C * E)) := by
    calc _ ≤ (N : ℝ) ^ 3 * (C * E) := hint
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_left this hNr
  calc ∫ θ in (0 : ℝ)..1, ‖F θ‖ ^ 3 ≤ (N : ℝ) ^ 2 * (C * E) := h2
    _ = C * (N : ℝ) ^ 2 * E := by ring

/-- The whole theorem from the discrete form (4.7) of Green–Tao's Proposition 4.2 and the minor arcs. -/
theorem targetR_of_GT47_minor (hGT : GTProp47) (hmin : LemmaPMinor) : MainTheorem gammaR :=
  targetR_of_GT_minor (gtProp42_of_47 hGT) hmin

theorem conj_eAdd (x : ℝ) : (starRingEnd ℂ) (eAdd x) = eAdd (-x) := by
  unfold eAdd
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

/-- **Green–Tao, Proposition 4.1, (4.1)** at `q = 3/2`, `R = ⌊N^{1/20}⌋`, `F(n) = n`: the restriction estimate
`E_{n≤N} |∑_{b ∈ ℤ_N} f(b) e_N(bn)|² β_R(n) ≪ (∑_b |f(b)|^{3/2})^{4/3}`. -/
def GTProp41 : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ f : ℕ → ℂ,
    (1 / N) * ∑ n ∈ Icc 1 N, ‖∑ b ∈ range N, f b * eAdd ((b : ℝ) * n / N)‖ ^ 2 *
        selBeta ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ n ≤
      C * (∑ b ∈ range N, ‖f b‖ ^ ((3 : ℝ) / 2)) ^ ((4 : ℝ) / 3)

/-- The duality computation behind (4.1) ⇒ (4.7), for any nonnegative weight `β`. -/
theorem duality_core {N : ℕ} (hN : 0 < N) (β : ℕ → ℝ) (hβ : ∀ n, 0 ≤ β n) {C : ℝ} (hC0 : 0 ≤ C)
    (h41 : ∀ f : ℕ → ℂ, (1 / N) * ∑ n ∈ Icc 1 N, ‖∑ b ∈ range N, f b * eAdd ((b : ℝ) * n / N)‖ ^ 2 * β n ≤
      C * (∑ b ∈ range N, ‖f b‖ ^ ((3 : ℝ) / 2)) ^ ((4 : ℝ) / 3))
    (a : ℕ → ℂ) :
    ∑ b ∈ range N, ‖(1 / (N : ℂ)) * ∑ n ∈ Icc 1 N, a n * (β n : ℂ) * eAdd (-((b : ℝ) * n) / N)‖ ^ 3 ≤
      Real.sqrt C ^ 3 * Real.sqrt ((1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * β n) ^ 3 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set g : ℕ → ℂ := fun b => (1 / (N : ℂ)) * ∑ n ∈ Icc 1 N, a n * (β n : ℂ) * eAdd (-((b : ℝ) * n) / N)
    with hg
  set S : ℝ := ∑ b ∈ range N, ‖g b‖ ^ 3 with hS
  set E : ℝ := (1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * β n with hE
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (hβ n))
  set f : ℕ → ℂ := fun b => (starRingEnd ℂ) (g b) * (‖g b‖ : ℂ) with hf
  set h : ℕ → ℂ := fun n => ∑ b ∈ range N, f b * eAdd (-((b : ℝ) * n) / N) with hh
  have hfg : ∀ b, f b * g b = ((‖g b‖ ^ 3 : ℝ) : ℂ) := by
    intro b
    simp only [hf]
    rw [mul_comm ((starRingEnd ℂ) (g b)), mul_assoc, Complex.conj_mul']
    push_cast; ring
  have hnf : ∀ b, ‖f b‖ = ‖g b‖ ^ 2 := by
    intro b; simp only [hf]
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]; ring
  have h1 : ((S : ℝ) : ℂ) = (1 / (N : ℂ)) * ∑ n ∈ Icc 1 N, a n * (β n : ℂ) * h n := by
    have e : ((S : ℝ) : ℂ) = ∑ b ∈ range N, f b * g b := by
      rw [hS, Complex.ofReal_sum]; exact (sum_congr rfl fun b _ => hfg b).symm
    rw [e]
    simp only [hg, hh]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun b _ => ?_
    ring
  have h2 : S ≤ (1 / N) * ∑ n ∈ Icc 1 N, ‖a n‖ * β n * ‖h n‖ := by
    have hn := congrArg (‖·‖) h1
    simp only [Complex.norm_real, Real.norm_of_nonneg hS0] at hn
    rw [hn, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ n)]
  set H : ℝ := (1 / N) * ∑ n ∈ Icc 1 N, ‖h n‖ ^ 2 * β n with hH
  have hH0 : 0 ≤ H := mul_nonneg (by positivity) (sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (hβ n))
  have h3 : S ^ 2 ≤ E * H := by
    have hsq : ∀ n : ℕ, Real.sqrt (β n) ^ 2 = β n := fun n => Real.sq_sqrt (hβ n)
    have hcs := sum_mul_sq_le_sq_mul_sq (Icc 1 N) (fun n : ℕ => ‖a n‖ * Real.sqrt (β n))
      (fun n : ℕ => ‖h n‖ * Real.sqrt (β n))
    have e1 : ∑ n ∈ Icc 1 N, ‖a n‖ * Real.sqrt (β n) * (‖h n‖ * Real.sqrt (β n)) =
        ∑ n ∈ Icc 1 N, ‖a n‖ * β n * ‖h n‖ :=
      sum_congr rfl fun n _ => by
        rw [show ‖a n‖ * Real.sqrt (β n) * (‖h n‖ * Real.sqrt (β n)) =
          ‖a n‖ * Real.sqrt (β n) ^ 2 * ‖h n‖ by ring, hsq n]
    have e2 : ∑ n ∈ Icc 1 N, (‖a n‖ * Real.sqrt (β n)) ^ 2 = ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * β n :=
      sum_congr rfl fun n _ => by rw [mul_pow, hsq n]
    have e3 : ∑ n ∈ Icc 1 N, (‖h n‖ * Real.sqrt (β n)) ^ 2 = ∑ n ∈ Icc 1 N, ‖h n‖ ^ 2 * β n :=
      sum_congr rfl fun n _ => by rw [mul_pow, hsq n]
    rw [e1, e2, e3] at hcs
    calc S ^ 2 ≤ ((1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, ‖a n‖ * β n * ‖h n‖) ^ 2 := by gcongr
      _ = (1 / (N : ℝ)) ^ 2 * (∑ n ∈ Icc 1 N, ‖a n‖ * β n * ‖h n‖) ^ 2 := by ring
      _ ≤ (1 / (N : ℝ)) ^ 2 * ((∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 * β n) * ∑ n ∈ Icc 1 N, ‖h n‖ ^ 2 * β n) := by
          gcongr
      _ = E * H := by rw [hE, hH]; ring
  have h4 : H ≤ C * S ^ ((4 : ℝ) / 3) := by
    have hc := h41 (fun b => (starRingEnd ℂ) (f b))
    have hconj : ∀ n : ℕ, ‖∑ b ∈ range N, (starRingEnd ℂ) (f b) * eAdd ((b : ℝ) * n / N)‖ = ‖h n‖ := by
      intro n
      rw [← Complex.norm_conj, map_sum]
      simp only [hh, map_mul, Complex.conj_conj, conj_eAdd]
      congr 2
      funext b
      congr 2; ring
    have hpow : ∑ b ∈ range N, ‖(starRingEnd ℂ) (f b)‖ ^ ((3 : ℝ) / 2) = S := by
      rw [hS]
      refine sum_congr rfl fun b _ => ?_
      rw [Complex.norm_conj, hnf, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast]
      norm_num
    simp only [hconj, hpow] at hc
    exact hc
  set u : ℝ := S ^ ((1 : ℝ) / 3) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hS0 _
  have hu3 : u ^ 3 = S := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hS0]; norm_num
  have hu4 : S ^ ((4 : ℝ) / 3) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hS0]; norm_num
  rw [hu4] at h4
  have h5 : u ^ 2 ≤ C * E := by
    rcases eq_or_lt_of_le hu0 with h0 | hpos
    · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · have h6 : u ^ 6 ≤ C * E * u ^ 4 := by
        calc u ^ 6 = S ^ 2 := by rw [← hu3]; ring
          _ ≤ E * H := h3
          _ ≤ E * (C * u ^ 4) := by gcongr
          _ = C * E * u ^ 4 := by ring
      have hu4p : 0 < u ^ 4 := by positivity
      nlinarith
  have h6 : u ≤ Real.sqrt (C * E) := Real.le_sqrt_of_sq_le h5
  calc ∑ b ∈ range N, ‖(1 / (N : ℂ)) * ∑ n ∈ Icc 1 N, a n * (β n : ℂ) * eAdd (-((b : ℝ) * n) / N)‖ ^ 3
      = S := rfl
    _ = u ^ 3 := hu3.symm
    _ ≤ Real.sqrt (C * E) ^ 3 := by gcongr
    _ = Real.sqrt C ^ 3 * Real.sqrt E ^ 3 := by rw [Real.sqrt_mul hC0, mul_pow]

/-- **(4.1) implies (4.7)** by duality (Green–Tao's "duality principle for operator norms", done by hand). -/
theorem gtProp47_of_41 (h : GTProp41) : GTProp47 := by
  obtain ⟨C, N₀, hC⟩ := h
  refine ⟨Real.sqrt (max C 0) ^ 3, max N₀ 1, fun N hN a => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hR1, -, -, -⟩ := rpow20_facts hN1
  refine duality_core hN1 (selBeta ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊) (selBeta_nonneg hR1) (le_max_right C 0)
    (fun f => (hC N ((le_max_left _ _).trans hN) f).trans ?_) a
  gcongr
  exact le_max_left _ _

/-- The whole theorem from Green–Tao's Proposition 4.1 (at `q = 3/2`) and the minor arcs. -/
theorem targetR_of_GT41_minor (hGT : GTProp41) (hmin : LemmaPMinor) : MainTheorem gammaR :=
  targetR_of_GT47_minor (gtProp47_of_41 hGT) hmin

end RamseyGoldbach
