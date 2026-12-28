/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.RestrictionGY

@[expose] public section

/-!
# (R) from the restriction estimate for the Selberg sieve majorant

Green and Tao (*Restriction theory of the Selberg sieve, with applications*, J. Théor. Nombres Bordeaux 18
(2006), arXiv:math/0405581, Proposition 4.2 with `F(n) = n`) prove, with no input about `L`-functions, that the
Selberg sieve majorant
`β_R(n) = G(R) (∑_{d ∣ n, d ≤ R} λ_d)²`, `G(R) = ∑_{m ≤ R} μ²(m)/φ(m)`,
`λ_d = d μ(d)/(φ(d) G(R)) · ∑_{q ≤ R/d, (q,d) = 1} μ²(q)/φ(q)`
(their (7.11), (8.2)) satisfies `‖∑_{n ≤ N} a_n β_R(n) e(nθ)‖_{L^p} ≪_p N^{1−1/p} (E|a_n|² β_R(n))^{1/2}` for `p > 2`
and `R ≪ N^{1/10}`; with `|a_n| ≤ 1` and `E β_R = O(1)` (their Lemma 4.1) this is `RestrictionSel` below, at
`p = 3`, `R = ⌊N^{1/20}⌋` (their choice).

This file proves `restrictionR_of_Sel : RestrictionSel → RestrictionR`. On a prime `p > R`, `λ_1 = 1` is the only
term, so `β_R(p) = G(R)`, and `G(R) ≥ (1/2) log(R + 1)` (`selG_ge`, via `n = b² a` with `a` squarefree), so
`log p ≤ 80 β_R(p)`. Green–Tao remark (§8) that the corresponding estimate for the Goldston–Yıldırım majorant of
`RestrictionGY.lean` is not proved in their paper; the Selberg form is the one to use.
-/

namespace RamseyGoldbach

open Finset Real MeasureTheory

/-- `G(R) = ∑_{m ≤ R} μ²(m)/φ(m)`. -/
noncomputable def selG (R : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 R, ((ArithmeticFunction.moebius m : ℝ)) ^ 2 / (Nat.totient m : ℝ)

/-- The Selberg weights `λ_d` (Green–Tao (8.2)). -/
noncomputable def selLam (R d : ℕ) : ℝ :=
  (d * (ArithmeticFunction.moebius d : ℝ)) / ((Nat.totient d : ℝ) * selG R) *
    ∑ q ∈ (Icc 1 (R / d)).filter (fun q => Nat.Coprime q d),
      ((ArithmeticFunction.moebius q : ℝ)) ^ 2 / (Nat.totient q : ℝ)

/-- The Selberg sieve majorant `β_R(n) = G(R) (∑_{d ∣ n, d ≤ R} λ_d)²` (Green–Tao (7.11)). -/
noncomputable def selBeta (R n : ℕ) : ℝ :=
  selG R * (∑ d ∈ n.divisors.filter (· ≤ R), selLam R d) ^ 2

/-- **Restriction for the Selberg majorant** at exponent 3, `R = ⌊N^{1/20}⌋` (Green–Tao 2006, Proposition 4.2). -/
def RestrictionSel : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ f : ℕ → ℂ, (∀ n, f n ≠ 0 → 1 ≤ n ∧ n ≤ N) →
    (∀ n, ‖f n‖ ≤ selBeta ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ n) →
    ∫ α in (0 : ℝ)..1, ‖expSum N f α‖ ^ 3 ≤ C * (N : ℝ) ^ 2

theorem selG_one_le {R : ℕ} (hR : 1 ≤ R) : 1 ≤ selG R := by
  unfold selG
  have h1 : (1 : ℕ) ∈ Icc 1 R := mem_Icc.mpr ⟨le_rfl, hR⟩
  rw [← add_sum_erase _ _ h1]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow, Nat.totient_one, Nat.cast_one,
    div_one, le_add_iff_nonneg_right]
  exact sum_nonneg fun m _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem selLam_one {R : ℕ} (hR : 1 ≤ R) : selLam R 1 = 1 := by
  unfold selLam
  have hG := selG_one_le hR
  simp only [Nat.cast_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one, Nat.totient_one,
    one_mul, Nat.div_one, Nat.coprime_one_right_eq_true, filter_true_of_mem fun _ _ => trivial]
  rw [show (∑ q ∈ Icc 1 R, ((ArithmeticFunction.moebius q : ℝ)) ^ 2 / (Nat.totient q : ℝ)) = selG R from rfl]
  field_simp

/-- On a prime `p > R`, `β_R(p) = G(R)`. -/
theorem selBeta_prime {R p : ℕ} (hR : 1 ≤ R) (hp : p.Prime) (hRp : R < p) : selBeta R p = selG R := by
  unfold selBeta
  have hf : p.divisors.filter (· ≤ R) = {1} := by
    rw [hp.divisors]
    ext d
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact h
      · omega
    · rintro rfl; exact ⟨Or.inl rfl, hR⟩
  rw [hf, sum_singleton, selLam_one hR, one_pow, mul_one]

theorem selBeta_nonneg {R : ℕ} (hR : 1 ≤ R) (n : ℕ) : 0 ≤ selBeta R n :=
  mul_nonneg (le_trans zero_le_one (selG_one_le hR)) (sq_nonneg _)

/-- `G(R) ≥ (1/2) log(R + 1)`: write `n = b² a` with `a` squarefree. -/
theorem selG_ge (R : ℕ) : Real.log (R + 1) ≤ 2 * selG R := by
  have hH : Real.log (R + 1) ≤ ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ := by
    have := log_add_one_le_harmonic R
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    exact this
  refine hH.trans ?_
  have hdec : ∀ n ∈ Icc 1 R, ∃ ab : ℕ × ℕ, 0 < ab.1 ∧ 0 < ab.2 ∧ ab.2 ^ 2 * ab.1 = n ∧ Squarefree ab.1 :=
    fun n hn => by
      obtain ⟨a, b, ha, hb, h, hs⟩ := Nat.sq_mul_squarefree_of_pos (mem_Icc.mp hn).1
      exact ⟨(a, b), ha, hb, h, hs⟩
  choose! g hg using hdec
  set A := (Icc 1 R).filter Squarefree with hA
  set B := Ioo 0 (R + 1) with hB
  have hinj : Set.InjOn g (Icc 1 R) := by
    intro n hn n' hn' h
    have e1 := (hg n hn).2.2.1
    have e2 := (hg n' hn').2.2.1
    rw [← e1, ← e2, h]
  have hsub : (Icc 1 R).image g ⊆ A ×ˢ B := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hb, he, hs⟩ := hg n hn
    have hnR := (mem_Icc.mp hn).2
    have h1 : (g n).1 ≤ n :=
      calc (g n).1 ≤ (g n).2 ^ 2 * (g n).1 := Nat.le_mul_of_pos_left _ (by positivity)
        _ = n := he
    have h2 : (g n).2 ≤ n :=
      calc (g n).2 ≤ (g n).2 ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ (g n).2 ^ 2 * (g n).1 := Nat.le_mul_of_pos_right _ ha
        _ = n := he
    simp only [mem_product, hA, hB, mem_filter, mem_Icc, mem_Ioo]
    exact ⟨⟨⟨ha, by omega⟩, hs⟩, hb, by omega⟩
  have hterm : ∀ n ∈ Icc 1 R, (n : ℝ)⁻¹ = ((g n).1 : ℝ)⁻¹ * (((g n).2 : ℝ) ^ 2)⁻¹ := by
    intro n hn
    have he := (hg n hn).2.2.1
    have : (n : ℝ) = ((g n).2 : ℝ) ^ 2 * (g n).1 := by exact_mod_cast he.symm
    rw [this, mul_inv]; ring
  calc ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ = ∑ n ∈ Icc 1 R, ((g n).1 : ℝ)⁻¹ * (((g n).2 : ℝ) ^ 2)⁻¹ := sum_congr rfl hterm
    _ = ∑ x ∈ (Icc 1 R).image g, (x.1 : ℝ)⁻¹ * ((x.2 : ℝ) ^ 2)⁻¹ :=
        (sum_image (f := fun x : ℕ × ℕ => ((x.1 : ℝ))⁻¹ * (((x.2 : ℝ)) ^ 2)⁻¹) hinj).symm
    _ ≤ ∑ x ∈ A ×ˢ B, (x.1 : ℝ)⁻¹ * ((x.2 : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by positivity
    _ = (∑ a ∈ A, (a : ℝ)⁻¹) * ∑ b ∈ B, ((b : ℝ) ^ 2)⁻¹ := by rw [sum_product, sum_mul_sum]
    _ ≤ selG R * 2 := by
        gcongr
        · exact sum_nonneg fun a _ => by positivity
        · unfold selG
          refine (sum_le_sum fun a ha => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
              div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          obtain ⟨ha1, hsq⟩ := mem_filter.mp ha
          have hμ : ((ArithmeticFunction.moebius a : ℝ)) ^ 2 = 1 := by
            exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
          rw [hμ, one_div]
          have hapos : (0 : ℝ) < Nat.totient a := by
            exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp ha1).1
          exact inv_anti₀ hapos (by exact_mod_cast Nat.totient_le a)
        · simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (R + 1)
    _ = 2 * selG R := by ring

/-- Facts about `R = ⌊N^{1/20}⌋` for `N ≥ 1`. -/
theorem rpow20_facts {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ ∧ ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ ≤ N ∧
      ((⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ : ℕ) : ℝ) ^ 3 ≤ N ∧ Real.log N ≤ 20 * Real.log (⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ + 1) := by
  set x : ℝ := (N : ℝ) ^ ((1 : ℝ) / 20) with hx
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx1 : 1 ≤ x := Real.one_le_rpow hN0 (by norm_num)
  have hx20 : x ^ 20 = N := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set R := ⌊x⌋₊ with hR
  have hRx : (R : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hxR : x < R + 1 := Nat.lt_floor_add_one x
  refine ⟨Nat.le_floor (by simpa using hx1), ?_, ?_, ?_⟩
  · have : (R : ℝ) ≤ N := by
      calc (R : ℝ) ≤ x := hRx
        _ ≤ x ^ 20 := le_self_pow₀ hx1 (by norm_num)
        _ = N := hx20
    exact_mod_cast this
  · calc (R : ℝ) ^ 3 ≤ x ^ 3 := by gcongr
      _ ≤ x ^ 20 := pow_le_pow_right₀ hx1 (by norm_num)
      _ = N := hx20
  · have hlt : (N : ℝ) < ((R : ℝ) + 1) ^ 20 := by
      rw [← hx20]; exact pow_lt_pow_left₀ hxR (by positivity) (by norm_num)
    have := Real.log_le_log (by positivity) hlt.le
    rwa [Real.log_pow, Nat.cast_ofNat] at this

/-- **(R) follows from the Selberg-majorant restriction estimate.** -/
theorem restrictionR_of_Sel (h : RestrictionSel) : RestrictionR := by
  obtain ⟨C, N₀, hC⟩ := h
  set N₁ := max N₀ 1 with hN₁
  refine ⟨max (32 + 4 * 40 ^ 3 * C) (8 * (N₁ : ℝ)), fun X f hsupp hlog => ?_⟩
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have htot : ∀ α, ‖expSum X f α‖ ≤ 2 * X := fun α =>
    (norm_expSum_le X f α).trans (sum_norm_le_of_restr hsupp hlog)
  have hcont : Continuous fun α => ‖expSum X f α‖ ^ 3 := (continuous_expSum X f).norm.pow 3
  rcases lt_or_ge X N₁ with hX | hX
  · refine (integral_le_of_le hcont (K := 8 * N₁ * (X : ℝ) ^ 2) fun α => ?_).trans ?_
    · have h1 := htot α
      have hXN : (X : ℝ) ≤ N₁ := by exact_mod_cast hX.le
      calc ‖expSum X f α‖ ^ 3 ≤ (2 * (X : ℝ)) ^ 3 := by gcongr
        _ = 8 * (X : ℝ) * (X : ℝ) ^ 2 := by ring
        _ ≤ 8 * N₁ * (X : ℝ) ^ 2 := by gcongr
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · have hXN0 : N₀ ≤ X := (le_max_left _ _).trans hX
    have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
    obtain ⟨hR1, hRX, hR3X, hlogX⟩ := rpow20_facts hX1
    set R := ⌊(X : ℝ) ^ ((1 : ℝ) / 20)⌋₊ with hRdef
    have hGR := selG_ge R
    set g : ℕ → ℂ := fun n => if n ≤ R then f n else 0 with hg
    set k : ℕ → ℂ := fun n => if n ≤ R then 0 else f n / 40 with hk
    have hsplit : ∀ α, expSum X f α = expSum X g α + 40 * expSum X k α := by
      intro α
      rw [← expSum_smul, ← expSum_add]
      congr 1; funext n
      simp only [hg, hk]
      split_ifs <;> ring
    have hgsupp : ∀ n, g n ≠ 0 → n.Prime ∧ n ≤ R := by
      intro n hn
      simp only [hg] at hn
      split_ifs at hn with h1
      · exact ⟨(hsupp n hn).1, h1⟩
      · exact absurd rfl hn
    have hglog : ∀ n, ‖g n‖ ≤ Real.log n := by
      intro n; simp only [hg]; split_ifs
      · exact hlog n
      · simpa using Real.log_natCast_nonneg n
    have hgsum : ∑ n ∈ range (X + 1), ‖g n‖ = ∑ n ∈ range (R + 1), ‖g n‖ := by
      symm
      refine sum_subset (range_subset_range.mpr (by omega)) fun n hn hn' => ?_
      have : ¬ n ≤ R := fun h => hn' (mem_range.mpr (by omega))
      simp [hg, this]
    have hgle : ∀ α, ‖expSum X g α‖ ≤ 2 * R := fun α =>
      (norm_expSum_le X g α).trans (hgsum ▸ sum_norm_le_of_restr hgsupp hglog)
    have hksupp : ∀ n, k n ≠ 0 → 1 ≤ n ∧ n ≤ X := by
      intro n hn
      simp only [hk] at hn
      split_ifs at hn
      · exact absurd rfl hn
      · have hf : f n ≠ 0 := fun h0 => hn (by rw [h0, zero_div])
        exact ⟨(hsupp n hf).1.one_le, (hsupp n hf).2⟩
    have hknu : ∀ n, ‖k n‖ ≤ selBeta R n := by
      intro n
      simp only [hk]
      split_ifs with h1
      · simpa using selBeta_nonneg hR1 n
      · by_cases hf : f n = 0
        · simpa [hf] using selBeta_nonneg hR1 n
        · obtain ⟨hp, hnX⟩ := hsupp n hf
          rw [selBeta_prime hR1 hp (by omega), norm_div, Complex.norm_ofNat]
          have h2 : Real.log n ≤ Real.log X :=
            Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hnX)
          have h4 := hlog n
          rw [div_le_iff₀ (by norm_num)]
          linarith
    have hkint := hC X hXN0 k hksupp hknu
    have hpt : ∀ α, ‖expSum X f α‖ ^ 3 ≤ 4 * (2 * R) ^ 3 + 4 * (40 ^ 3 * ‖expSum X k α‖ ^ 3) := by
      intro α
      rw [hsplit α]
      have h1 : ‖expSum X g α + 40 * expSum X k α‖ ≤ ‖expSum X g α‖ + 40 * ‖expSum X k α‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_ofNat]
      calc ‖expSum X g α + 40 * expSum X k α‖ ^ 3 ≤ (‖expSum X g α‖ + 40 * ‖expSum X k α‖) ^ 3 := by gcongr
        _ ≤ 4 * ‖expSum X g α‖ ^ 3 + 4 * (40 * ‖expSum X k α‖) ^ 3 :=
            cube_add_le (norm_nonneg _) (by positivity)
        _ ≤ 4 * (2 * R) ^ 3 + 4 * (40 ^ 3 * ‖expSum X k α‖ ^ 3) := by
            have := hgle α
            gcongr
            · exact le_of_eq (by ring)
    have hck : Continuous fun α => ‖expSum X k α‖ ^ 3 := (continuous_expSum X k).norm.pow 3
    have hint : ∫ α in (0 : ℝ)..1, ‖expSum X f α‖ ^ 3 ≤
        ∫ α in (0 : ℝ)..1, (4 * (2 * (R : ℝ)) ^ 3 + 4 * (40 ^ 3 * ‖expSum X k α‖ ^ 3)) :=
      intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 1)
        ((continuous_const.add (continuous_const.mul (continuous_const.mul hck))).intervalIntegrable 0 1)
        (fun α _ => hpt α)
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hck.intervalIntegrable 0 1).const_mul _ |>.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint
    simp only [sub_zero, smul_eq_mul, one_mul] at hint
    have hR3 : (R : ℝ) ^ 3 ≤ (X : ℝ) ^ 2 := by
      have hRr : (R : ℝ) ≤ X := by exact_mod_cast hRX
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
      nlinarith
    calc ∫ α in (0 : ℝ)..1, ‖expSum X f α‖ ^ 3
        ≤ 4 * (2 * (R : ℝ)) ^ 3 + 4 * (40 ^ 3 * ∫ α in (0 : ℝ)..1, ‖expSum X k α‖ ^ 3) := hint
      _ ≤ 32 * (X : ℝ) ^ 2 + 4 * (40 ^ 3 * (C * (X : ℝ) ^ 2)) := by nlinarith
      _ = (32 + 4 * 40 ^ 3 * C) * (X : ℝ) ^ 2 := by ring
      _ ≤ max (32 + 4 * 40 ^ 3 * C) (8 * (N₁ : ℝ)) * (X : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- The improved target from the Selberg-majorant restriction estimate and the minor-arc part of Lemma P is in
`LemmaPMajor.lean` (`targetR_of_Sel_minor`). -/
theorem targetR_of_Sel (hS : RestrictionSel) (hLP : LemmaP) : MainTheorem gammaR :=
  TR.targetR (restrictionR_of_Sel hS) hLP

end RamseyGoldbach
