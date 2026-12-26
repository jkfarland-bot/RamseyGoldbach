/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import RamseyGoldbach.TRMain
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Lemma P at frequency zero

Lemma P (`Statements.lean`) bounds `∑_{m ≤ M} (λ_b(m) − 1) e(mξ)` for every frequency `ξ`. At `ξ = 0` it says
that the primes are equidistributed among the reduced classes modulo the fixed modulus `W = W_L`, which is the
prime number theorem in arithmetic progressions for a fixed modulus. Mathlib now has that theorem
(`Chebyshev.tendsto_sum_log_prime_modEq_div_atTop`, via Wiener–Ikehara), so this case is proved here,
with any `ε` in place of `2/L`:

* `sum_LambdaL_eq`: `∑_{m ≤ M} Λ'(Wm + b) = ∑_{p ≤ X, p ≡ b (W)} log p` (primes `≤ L` divide `W`, so none is
  `≡ b`);
* `lemmaP_zero`: for every `ε > 0` there is `X_P` with `|∑_{m ≤ M} (λ_b(m) − 1)| ≤ ε X/W` for all `X ≥ X_P` and all
  reduced `b ∈ [1, W]`;
* `lemmaP_at_zero`: the body of `LemmaP` at `ξ = 0`, exactly as stated there.

This is the bounded-denominator part of Lemma P at its simplest point; see `docs/ANALYTIC_INPUTS.md` for the
rest.
-/

namespace RamseyGoldbach

open Finset Real Filter Topology

/-- A reduced class `b` mod `W_L` contains no prime `≤ L`. -/
theorem lt_of_prime_modEq {L b n : ℕ} (hcop : Nat.Coprime b (WL L)) (hn : n.Prime) (hmod : n ≡ b [MOD WL L]) :
    L < n := by
  by_contra hle
  push Not at hle
  have hdvd : n ∣ WL L := TR.prime_dvd_WL_of_le hn hle
  have hnb : n ∣ b := by
    have h1 : n % WL L % n = 0 := by rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_self]
    rw [hmod, Nat.mod_mod_of_dvd _ hdvd] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  have h := Nat.dvd_gcd hnb hdvd
  rw [hcop] at h
  exact hn.one_lt.ne' (Nat.dvd_one.mp h)

/-- Reindexing: the sum over `m ≤ (X − b)/W` of `Λ'(Wm + b)` is the sum of `log p` over primes `p ≤ X`, `p ≡ b`. -/
theorem sum_LambdaL_eq {L X b : ℕ} (hb1 : 1 ≤ b) (hbW : b < WL L) (hbX : b ≤ X) (hcop : Nat.Coprime b (WL L)) :
    ∑ m ∈ range ((X - b) / WL L + 1), LambdaL L (WL L * m + b) =
      ∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ b [MOD WL L], Real.log p := by
  set W := WL L with hW
  have hW0 : 0 < W := TR.WL_pos L
  have hbmod : b % W = b := Nat.mod_eq_of_lt hbW
  have hS : (Ioc 0 X).filter (fun p => p.Prime ∧ p ≡ b [MOD W]) =
      ((Ioc 0 X).filter (fun p => p ≡ b [MOD W])).filter (fun p => p.Prime) := by
    ext n; simp only [mem_filter]; tauto
  rw [hS, sum_filter]
  refine sum_nbij' (fun m => W * m + b) (fun n => n / W) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_range, Nat.lt_succ_iff] at hm
    have h1 : W * m ≤ X - b := (Nat.le_div_iff_mul_le hW0).mp hm |>.trans_eq' (mul_comm _ _)
    simp only [mem_filter, mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    unfold Nat.ModEq
    rw [Nat.mul_add_mod]
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨hn0, hnX⟩, hmod⟩ := hn
    have h1 : n % W = b := by rw [hmod, hbmod]
    have h2 := Nat.div_add_mod n W
    rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hW0]
    rw [h1] at h2
    have : n / W * W = W * (n / W) := mul_comm _ _
    omega
  · intro m _
    rw [Nat.mul_add_div hW0, Nat.div_eq_of_lt hbW, add_zero]
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    have h1 : n % W = b := by rw [hn.2, hbmod]
    have h2 := Nat.div_add_mod n W
    rw [h1] at h2
    exact h2
  · intro m _
    unfold LambdaL
    have hmod : W * m + b ≡ b [MOD W] := by unfold Nat.ModEq; rw [Nat.mul_add_mod]
    by_cases hp : (W * m + b).Prime
    · rw [ite_eq_left ⟨hp, lt_of_prime_modEq hcop hp hmod⟩, ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp h.1), ite_eq_right hp]

/-- The number of terms: `|X/W − (M + 1)| ≤ 1` for `M = ⌊(X − b)/W⌋`, `b ≤ W ≤ X`. -/
theorem abs_count_sub_le {X b W : ℕ} (hW0 : 0 < W) (hbW : b ≤ W) (hbX : b ≤ X) :
    |((X - b) / W + 1 : ℕ) - (X : ℝ) / W| ≤ 1 := by
  have h1 : (X - b) / W * W ≤ X - b := Nat.div_mul_le_self _ _
  have h2 : X - b < (X - b) / W * W + W := Nat.lt_div_mul_add hW0
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have h1r : (((X - b) / W : ℕ) : ℝ) * W ≤ (X : ℝ) - b := by
    have := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast [Nat.cast_sub hbX] at this; linarith
  have h2r : (X : ℝ) - b < (((X - b) / W : ℕ) : ℝ) * W + W := by
    have := (Nat.cast_lt (α := ℝ)).mpr h2
    push_cast [Nat.cast_sub hbX] at this; linarith
  have hbr : (b : ℝ) ≤ W := by exact_mod_cast hbW
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  set q : ℝ := (((X - b) / W : ℕ) : ℝ) with hq
  have hA : (X : ℝ) / W ≤ q + 2 := by rw [div_le_iff₀ hWr]; nlinarith
  have hB : q ≤ (X : ℝ) / W := by rw [le_div_iff₀ hWr]; nlinarith
  rw [abs_le]
  push_cast
  constructor <;> linarith

/-- **Lemma P at `ξ = 0`**, with any `ε`: the primes are equidistributed in the reduced classes mod `W_L`. -/
theorem lemmaP_zero (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ XP : ℕ, ∀ X : ℕ, XP ≤ X → ∀ b : ℕ, 1 ≤ b → b ≤ WL L → Nat.Coprime b (WL L) →
      |∑ m ∈ range ((X - b) / WL L + 1),
          (((WL L : ℝ) / Nat.totient (WL L))⁻¹ * LambdaL L (WL L * m + b) - 1)| ≤ ε * ((X : ℝ) / WL L) := by
  set W := WL L with hWdef
  have hW0 : 0 < W := TR.WL_pos L
  have hW4 : 4 ≤ W := Nat.le_of_dvd hW0 (TR.four_dvd_WL L)
  have : NeZero W := ⟨hW0.ne'⟩
  set φ : ℝ := ((Nat.totient W : ℕ) : ℝ) with hφdef
  have hφ : 0 < φ := by rw [hφdef]; exact_mod_cast Nat.totient_pos.mpr hW0
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  set s := (range (W + 1)).filter (fun b => Nat.Coprime b W) with hs
  set θb : ℕ → ℝ → ℝ := fun b x => ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ b [MOD W], Real.log p with hθb
  set η : ℝ := ε / (2 * φ) with hη
  have hη0 : 0 < η := by positivity
  have hev : ∀ᶠ x : ℝ in atTop, ∀ b ∈ s, dist (θb b x / x) φ⁻¹ < η := by
    rw [Filter.eventually_all_finset]
    intro b hb
    exact Metric.tendsto_nhds.mp
      (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := W) (mem_filter.mp hb).2) η hη0
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨max (max ⌈x0⌉₊ W) ⌈2 * W / ε⌉₊, fun X hX b hb1 hbW hcop => ?_⟩
  have hX1 : x0 ≤ X := (Nat.le_ceil x0).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hX))
  have hXW : W ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 * W / ε ≤ X := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hX)
  have hbW' : b < W := by
    rcases lt_or_eq_of_le hbW with h | h
    · exact h
    · exfalso
      rw [h, Nat.coprime_self] at hcop
      omega
  have hbX : b ≤ X := hbW.trans hXW
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hbs : b ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), hcop⟩
  have hd := hx0 X hX1 b hbs
  rw [Real.dist_eq] at hd
  have hθ : θb b X = ∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ b [MOD W], Real.log p := by
    simp only [hθb, Nat.floor_natCast]
  -- rewrite the sum
  rw [sum_sub_distrib, ← mul_sum, sum_LambdaL_eq hb1 hbW' hbX hcop, ← hθ, sum_const, card_range,
    nsmul_eq_mul, mul_one]
  have hcnt := abs_count_sub_le (X := X) hW0 hbW hbX
  -- the main term
  have hmain : |(W / φ)⁻¹ * θb b X - X / W| ≤ ε * (X / W) / 2 := by
    have e1 : (W / φ)⁻¹ * θb b X - X / W = (φ / W) * X * (θb b X / X - φ⁻¹) := by
      field_simp
    rw [e1, abs_mul, abs_of_pos (by positivity)]
    calc φ / W * X * |θb b X / X - φ⁻¹| ≤ φ / W * X * η := by gcongr
      _ = ε * (X / W) / 2 := by rw [hη]; field_simp
  have hone : 1 ≤ ε * (X / W) / 2 := by
    rw [div_le_iff₀ hε] at hX2
    rw [le_div_iff₀ (by norm_num), mul_div_assoc', le_div_iff₀ hWr]
    linarith
  calc |(W / φ)⁻¹ * θb b X - (((X - b) / W + 1 : ℕ) : ℝ)|
      = |((W / φ)⁻¹ * θb b X - X / W) - ((((X - b) / W + 1 : ℕ) : ℝ) - X / W)| := by ring_nf
    _ ≤ |(W / φ)⁻¹ * θb b X - X / W| + |(((X - b) / W + 1 : ℕ) : ℝ) - X / W| := abs_sub _ _
    _ ≤ ε * (X / W) / 2 + ε * (X / W) / 2 := add_le_add hmain (hcnt.trans hone)
    _ = ε * (X / W) := by ring

/-- The body of `LemmaP` at the frequency `ξ = 0`, as stated there. -/
theorem lemmaP_at_zero (L : ℕ) (hL : 3 ≤ L) :
    ∃ XP : ℕ, ∀ X : ℕ, XP ≤ X → ∀ b : ℕ, 1 ≤ b → b ≤ WL L → Nat.Coprime b (WL L) →
      ‖∑ m ∈ range ((X - b) / WL L + 1),
          (((WL L : ℝ) / (Nat.totient (WL L)))⁻¹ * LambdaL L (WL L * m + b) - 1 : ℝ) * eAdd (m * 0)‖ ≤
        (2 / L) * ((X : ℝ) / WL L) := by
  obtain ⟨XP, hXP⟩ := lemmaP_zero L (ε := 2 / L) (div_pos two_pos (by exact_mod_cast (by omega : 0 < L)))
  refine ⟨XP, fun X hX b hb1 hbW hcop => ?_⟩
  have h0 : eAdd 0 = 1 := by simp [eAdd]
  simp only [mul_zero, h0, mul_one]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact hXP X hX b hb1 hbW hcop

end RamseyGoldbach
