/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRMain

@[expose] public section

/-!
# (R) from a restriction estimate for a sieve majorant

The hypothesis `RestrictionR` (restriction for the primes at exponent 3) is the harder-looking of the two
analytic inputs, but its standard proof needs no `L`-functions: one proves the restriction estimate for a
smooth majorant of the primes, built from truncated divisor sums, and the primes inherit it by domination
(Green, *Roth's theorem in the primes*, Ann. Math. 2005, §4–6; Green–Tao, *Restriction theory of the Selberg
sieve, with applications*, J. Théor. Nombres Bordeaux 2006).

**Caution.** Green–Tao (2006, §8) prove the restriction estimate for the *Selberg* majorant and remark that
the corresponding Fourier information for the Goldston–Yıldırım majorant used here is not established in their
paper. So `RestrictionGY` is not a statement from the literature; use `RestrictionSel` (`RestrictionSel.lean`),
which is Green–Tao's Proposition 4.2. This file is kept because the reduction pattern is the same.

This file does the first step: it states the majorant estimate `RestrictionGY` for the Goldston–Yıldırım
majorant
`ν_R(n) = (∑_{d ∣ n, d ≤ R} μ(d) log(R/d))² / log R`, at level `R = ⌊X^{1/4}⌋`,
and proves `restrictionR_of_GY : RestrictionGY → RestrictionR`.

The point of the reduction: `ν_R` is a finite combination of indicator functions of arithmetic progressions,
so its Fourier transform is explicit (Ramanujan-type sums), and `RestrictionGY` can be proved by Bourgain's
large-spectrum argument with no input about the primes. That proof is not formalized yet.

On primes `p > R` the only divisor `≤ R` is `1`, so `ν_R(p) = log R` (`gyNu_prime`), and `log p ≤ log X ≤ 8 log R`.
Primes `p ≤ R` contribute at most `2R ≤ 2X^{1/4}` to `f̂`, which is negligible.
-/

namespace RamseyGoldbach

open Finset Real MeasureTheory

/-- The Goldston–Yıldırım majorant of the primes at level `R`. -/
noncomputable def gyNu (R n : ℕ) : ℝ :=
  (∑ d ∈ n.divisors.filter (· ≤ R), (ArithmeticFunction.moebius d : ℝ) * Real.log ((R : ℝ) / d)) ^ 2 /
    Real.log R

/-- **Restriction for the majorant** at exponent 3: functions on `[1, X]` bounded by `ν_R`, `R = ⌊X^{1/4}⌋`, have
`∫₀¹ |f̂|³ ≤ C X²`. (Green 2005 and Green–Tao 2006 prove such estimates for every exponent `> 2`; the exact form
here has not been checked line by line against those papers.) -/
def RestrictionGY : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, 16 ≤ X → ∀ f : ℕ → ℂ, (∀ n, f n ≠ 0 → 1 ≤ n ∧ n ≤ X) →
    (∀ n, ‖f n‖ ≤ gyNu (Nat.sqrt (Nat.sqrt X)) n) →
    ∫ α in (0 : ℝ)..1, ‖expSum X f α‖ ^ 3 ≤ C * (X : ℝ) ^ 2

theorem gyNu_nonneg (R n : ℕ) : 0 ≤ gyNu R n :=
  div_nonneg (sq_nonneg _) (Real.log_natCast_nonneg R)

theorem sq_div_self' (x : ℝ) : x ^ 2 / x = x := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · field_simp

/-- On a prime `p > R`, `ν_R(p) = log R`. -/
theorem gyNu_prime {R p : ℕ} (hR : 1 ≤ R) (hp : p.Prime) (hRp : R < p) : gyNu R p = Real.log R := by
  unfold gyNu
  have hf : p.divisors.filter (· ≤ R) = {1} := by
    rw [hp.divisors]
    ext d
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact h
      · omega
    · rintro rfl; exact ⟨Or.inl rfl, by omega⟩
  rw [hf, sum_singleton]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one, div_one]
  exact sq_div_self' _

/-- `|f̂| ≤ ∑ |f|`. -/
theorem norm_expSum_le (X : ℕ) (f : ℕ → ℂ) (α : ℝ) : ‖expSum X f α‖ ≤ ∑ n ∈ range (X + 1), ‖f n‖ := by
  unfold expSum
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun n _ => ?_
  rw [norm_mul, norm_eAdd, mul_one]

theorem expSum_add (X : ℕ) (f g : ℕ → ℂ) (α : ℝ) :
    expSum X (fun n => f n + g n) α = expSum X f α + expSum X g α := by
  unfold expSum; rw [← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring

theorem expSum_smul (X : ℕ) (c : ℂ) (f : ℕ → ℂ) (α : ℝ) :
    expSum X (fun n => c * f n) α = c * expSum X f α := by
  unfold expSum; rw [mul_sum]; exact sum_congr rfl fun n _ => by ring

/-- `∫₀¹ g ≤ K` for continuous `g ≤ K`. -/
theorem integral_le_of_le {g : ℝ → ℝ} (hg : Continuous g) {K : ℝ} (h : ∀ α, g α ≤ K) :
    ∫ α in (0 : ℝ)..1, g α ≤ K := by
  have := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hg.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) (fun α _ => h α)
  simpa using this

/-- `log X ≤ 8 log R` for `R = ⌊X^{1/4}⌋`, `X ≥ 16`. -/
theorem log_le_eight_log_R {X : ℕ} (hX : 16 ≤ X) :
    Real.log X ≤ 8 * Real.log (Nat.sqrt (Nat.sqrt X)) := by
  set R := Nat.sqrt (Nat.sqrt X) with hRdef
  have hR2 : 2 ≤ R := by
    rw [hRdef, Nat.le_sqrt, Nat.le_sqrt]; omega
  have hlt : X < (2 * R) ^ 4 := by
    have h1 := Nat.lt_succ_sqrt' X
    have h2 := Nat.lt_succ_sqrt' (Nat.sqrt X)
    have h3 : Nat.sqrt X < (R + 1) ^ 2 := h2
    have h4 : Nat.sqrt X + 1 ≤ (R + 1) ^ 2 := h3
    have h5 : X < (R + 1) ^ 2 * (R + 1) ^ 2 := by nlinarith
    have h6 : R + 1 ≤ 2 * R := by omega
    calc X < (R + 1) ^ 2 * (R + 1) ^ 2 := h5
      _ ≤ (2 * R) ^ 2 * (2 * R) ^ 2 := by gcongr
      _ = (2 * R) ^ 4 := by ring
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlog : Real.log X ≤ 4 * Real.log (2 * R) := by
    have e : Real.log ((2 * (R : ℝ)) ^ 4) = 4 * Real.log (2 * R) := by
      rw [Real.log_pow]; norm_num
    rw [← e]
    exact Real.log_le_log hXpos (by exact_mod_cast hlt.le)
  rw [Real.log_mul (by norm_num) hRpos.ne'] at hlog
  have h2R : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) (by exact_mod_cast hR2)
  linarith

/-- **(R) follows from the majorant estimate.** -/
theorem restrictionR_of_GY (h : RestrictionGY) : RestrictionR := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max (32 + 2048 * C) 128, fun X f hsupp hlog => ?_⟩
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have htot : ∀ α, ‖expSum X f α‖ ≤ 2 * X := fun α =>
    (norm_expSum_le X f α).trans (sum_norm_le_of_restr hsupp hlog)
  have hcont : Continuous fun α => ‖expSum X f α‖ ^ 3 := (continuous_expSum X f).norm.pow 3
  rcases lt_or_ge X 16 with hX | hX
  · -- small `X`: the trivial bound
    refine (integral_le_of_le hcont (K := 128 * (X : ℝ) ^ 2) fun α => ?_).trans ?_
    · have h1 := htot α
      have hX16 : (X : ℝ) ≤ 16 := by exact_mod_cast hX.le
      calc ‖expSum X f α‖ ^ 3 ≤ (2 * (X : ℝ)) ^ 3 := by gcongr
        _ = 8 * (X : ℝ) * (X : ℝ) ^ 2 := by ring
        _ ≤ 8 * 16 * (X : ℝ) ^ 2 := by gcongr
        _ = 128 * (X : ℝ) ^ 2 := by ring
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · set R := Nat.sqrt (Nat.sqrt X) with hRdef
    have hR4 : R ^ 4 ≤ X := by
      have h1 := Nat.sqrt_le' X
      have h2 := Nat.sqrt_le' (Nat.sqrt X)
      calc R ^ 4 = (R ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt X) ^ 2 := by gcongr
        _ ≤ X := h1
    have hRX : R ≤ X := le_trans (Nat.le_self_pow (by norm_num) R) hR4
    have hR2 : 2 ≤ R := by rw [hRdef, Nat.le_sqrt, Nat.le_sqrt]; omega
    -- split `f` at `R`
    set g : ℕ → ℂ := fun n => if n ≤ R then f n else 0 with hg
    set k : ℕ → ℂ := fun n => if n ≤ R then 0 else f n / 8 with hk
    have hsplit : ∀ α, expSum X f α = expSum X g α + 8 * expSum X k α := by
      intro α
      rw [← expSum_smul, ← expSum_add]
      congr 1; funext n
      simp only [hg, hk]
      split_ifs <;> ring
    -- the small primes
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
    -- the large primes are dominated by `ν_R`
    have hksupp : ∀ n, k n ≠ 0 → 1 ≤ n ∧ n ≤ X := by
      intro n hn
      simp only [hk] at hn
      split_ifs at hn
      · exact absurd rfl hn
      · have hf : f n ≠ 0 := fun h0 => hn (by rw [h0, zero_div])
        exact ⟨(hsupp n hf).1.one_le, (hsupp n hf).2⟩
    have hknu : ∀ n, ‖k n‖ ≤ gyNu R n := by
      intro n
      simp only [hk]
      split_ifs with h1
      · simpa using gyNu_nonneg R n
      · by_cases hf : f n = 0
        · simpa [hf] using gyNu_nonneg R n
        · obtain ⟨hp, hnX⟩ := hsupp n hf
          rw [gyNu_prime (by omega) hp (by omega), norm_div, Complex.norm_ofNat]
          have h2 : Real.log n ≤ Real.log X :=
            Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hnX)
          have h3 := log_le_eight_log_R hX
          have h4 := hlog n
          rw [div_le_iff₀ (by norm_num)]
          linarith
    have hkint := hC X hX k hksupp hknu
    -- combine
    have hpt : ∀ α, ‖expSum X f α‖ ^ 3 ≤ 4 * (2 * R) ^ 3 + 4 * (8 ^ 3 * ‖expSum X k α‖ ^ 3) := by
      intro α
      rw [hsplit α]
      have h1 : ‖expSum X g α + 8 * expSum X k α‖ ≤ ‖expSum X g α‖ + 8 * ‖expSum X k α‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_ofNat]
      calc ‖expSum X g α + 8 * expSum X k α‖ ^ 3 ≤ (‖expSum X g α‖ + 8 * ‖expSum X k α‖) ^ 3 := by gcongr
        _ ≤ 4 * ‖expSum X g α‖ ^ 3 + 4 * (8 * ‖expSum X k α‖) ^ 3 :=
            cube_add_le (norm_nonneg _) (by positivity)
        _ ≤ 4 * (2 * R) ^ 3 + 4 * (8 ^ 3 * ‖expSum X k α‖ ^ 3) := by
            have := hgle α
            gcongr
            · exact le_of_eq (by ring)
    have hck : Continuous fun α => ‖expSum X k α‖ ^ 3 := (continuous_expSum X k).norm.pow 3
    have hint : ∫ α in (0 : ℝ)..1, ‖expSum X f α‖ ^ 3 ≤
        ∫ α in (0 : ℝ)..1, (4 * (2 * (R : ℝ)) ^ 3 + 4 * (8 ^ 3 * ‖expSum X k α‖ ^ 3)) :=
      intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 1)
        ((continuous_const.add (continuous_const.mul (continuous_const.mul hck))).intervalIntegrable 0 1)
        (fun α _ => hpt α)
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hck.intervalIntegrable 0 1).const_mul _ |>.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint
    have hR3 : (R : ℝ) ^ 3 ≤ (X : ℝ) ^ 2 := by
      have : R ^ 3 ≤ X ^ 2 := by
        calc R ^ 3 ≤ R ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
          _ ≤ X := hR4
          _ ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
      exact_mod_cast this
    simp only [sub_zero, smul_eq_mul, one_mul] at hint
    calc ∫ α in (0 : ℝ)..1, ‖expSum X f α‖ ^ 3
        ≤ 4 * (2 * (R : ℝ)) ^ 3 + 4 * (8 ^ 3 * ∫ α in (0 : ℝ)..1, ‖expSum X k α‖ ^ 3) := hint
      _ ≤ 32 * (X : ℝ) ^ 2 + 4 * (8 ^ 3 * (C * (X : ℝ) ^ 2)) := by nlinarith
      _ = (32 + 2048 * C) * (X : ℝ) ^ 2 := by ring
      _ ≤ max (32 + 2048 * C) 128 * (X : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- The improved target with (R) replaced by the majorant estimate. -/
theorem targetR_of_GY (hGY : RestrictionGY) (hLP : LemmaP) : MainTheorem gammaR :=
  TR.targetR (restrictionR_of_GY hGY) hLP

end RamseyGoldbach
