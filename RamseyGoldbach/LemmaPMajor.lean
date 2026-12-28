/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.LemmaPZero
public import RamseyGoldbach.RestrictionSel

@[expose] public section

/-!
# Lemma P on the major arcs with `L`-smooth denominators

For a denominator `q` all of whose prime factors are `≤ L` (so they divide `W = W_L`), Lemma P holds on the
whole arc `|ξ − a/q| ≤ D/Y`, `Y = X/W`, with any `ε`. Split `m = q m' + r`: the class `r` is a progression of
modulus `qW` whose residue `Wr + b` is again reduced, `φ(qW)/(qW) = φ(W)/W`, and `e(m a/q)` is constant on it.
So each class is the case `ξ' = qβ` of `lemmaP_near_zero` at modulus `qW`, and the `q` classes add up to
`ε X/W`. This needs only the prime number theorem in progressions for the fixed modulus `qW`.

The arcs with a denominator having a prime factor `> L` are not covered; for those, the main term is about
`Y/L`, and bounding the rest needs Vinogradov's estimate and Siegel–Walfisz (`docs/ANALYTIC_INPUTS.md`).
-/

namespace RamseyGoldbach

open Finset Real

/-- `φ(qW) = q φ(W)` when every prime factor of `q` divides `W`. -/
theorem totient_mul_of_primes_dvd (q : ℕ) :
    ∀ W : ℕ, (∀ p, p.Prime → p ∣ q → p ∣ W) → Nat.totient (q * W) = q * Nat.totient W := by
  induction q using Nat.recOnMul with
  | zero => intro W _; simp
  | one => intro W _; simp
  | prime p hp => intro W h; exact Nat.totient_mul_of_dvd (h p hp dvd_rfl)
  | mul a b iha ihb =>
    intro W h
    have ha : ∀ p, p.Prime → p ∣ a → p ∣ b * W := fun p hp hpa =>
      Dvd.dvd.mul_left (h p hp (Dvd.dvd.mul_right hpa b)) b
    have hb : ∀ p, p.Prime → p ∣ b → p ∣ W := fun p hp hpb => h p hp (Dvd.dvd.mul_left hpb a)
    rw [mul_assoc, iha (b * W) ha, ihb W hb, mul_assoc]

theorem eAdd_int (k : ℤ) : eAdd k = 1 := by
  unfold eAdd
  rw [show (2 * (π : ℂ) * Complex.I * (k : ℝ)) = k * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- **Lemma P on a major arc** `|ξ − a/q| ≤ D/Y` whose denominator `q` has all prime factors `≤ L`. -/
theorem lemmaP_major (L : ℕ) (_hL : 3 ≤ L) {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D) {q : ℕ} (hq : 1 ≤ q)
    (hqL : ∀ p, p.Prime → p ∣ q → p ≤ L) :
    ∃ XP : ℕ, ∀ X : ℕ, XP ≤ X → ∀ b : ℕ, 1 ≤ b → b ≤ WL L → Nat.Coprime b (WL L) →
      ∀ (a : ℤ) (β : ℝ), |β| * ((X : ℝ) / WL L) ≤ D →
      ‖∑ m ∈ range ((X - b) / WL L + 1),
          (((WL L : ℝ) / (Nat.totient (WL L)))⁻¹ * LambdaL L (WL L * m + b) - 1 : ℝ) *
            eAdd (m * ((a : ℝ) / q + β))‖ ≤ ε * ((X : ℝ) / WL L) := by
  set W := WL L with hWdef
  have hW0 : 0 < W := TR.WL_pos L
  have hW4 : 4 ≤ W := Nat.le_of_dvd hW0 (TR.four_dvd_WL L)
  have hWL : ∀ p, p.Prime → p ≤ L → p ∣ W := fun p hp hpL => TR.prime_dvd_WL_of_le hp hpL
  set Q := q * W with hQdef
  have hQ2 : 2 ≤ Q := by rw [hQdef]; nlinarith
  have hQL : ∀ p, p.Prime → p ≤ L → p ∣ Q := fun p hp hpL => Dvd.dvd.mul_left (hWL p hp hpL) q
  have hqW : ∀ p, p.Prime → p ∣ q → p ∣ W := fun p hp hpq => hWL p hp (hqL p hp hpq)
  have hφQ : Nat.totient Q = q * Nat.totient W := totient_mul_of_primes_dvd q W hqW
  have hratio : ((Q : ℝ) / (Nat.totient Q))⁻¹ = ((W : ℝ) / (Nat.totient W))⁻¹ := by
    rw [hφQ, hQdef]; push_cast
    have : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    field_simp
  obtain ⟨X1, hX1⟩ := lemmaP_near_zero L hQ2 hQL (ε := ε) (D := D) hε hD
  refine ⟨max X1 Q, fun X hX b hb1 hbW hcop a β hβ => ?_⟩
  have hXQ : Q ≤ X := (le_max_right _ _).trans hX
  have hX1X : X1 ≤ X := (le_max_left _ _).trans hX
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hqr : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set ξ : ℝ := (a : ℝ) / q + β with hξ
  set c : ℝ := ((W : ℝ) / (Nat.totient W))⁻¹ with hc
  set f : ℕ → ℂ := fun m => ((c * LambdaL L (W * m + b) - 1 : ℝ) : ℂ) * eAdd (m * ξ) with hf
  set M := (X - b) / W with hM
  -- split by `m mod q`
  have hsplit : ∑ m ∈ range (M + 1), f m =
      ∑ r ∈ range q, ∑ m ∈ (range (M + 1)).filter (fun m => m % q = r), f m :=
    (sum_fiberwise_of_maps_to (fun m _ => mem_range.mpr (Nat.mod_lt m (by omega))) f).symm
  -- each class
  have hclass : ∀ r ∈ range q, ‖∑ m ∈ (range (M + 1)).filter (fun m => m % q = r), f m‖ ≤ ε * ((X : ℝ) / Q) := by
    intro r hr
    rw [mem_range] at hr
    set b' := W * r + b with hb'
    have hb'1 : 1 ≤ b' := by omega
    have hb'Q : b' ≤ Q := by
      rw [hb', hQdef]
      have : W * r + b ≤ W * (q - 1) + W := by
        have := Nat.mul_le_mul_left W (show r ≤ q - 1 by omega); omega
      have h2 : W * (q - 1) + W = q * W := by
        rw [Nat.mul_sub, mul_one, mul_comm]; have : W ≤ q * W := Nat.le_mul_of_pos_left W (by omega); omega
      omega
    have hb'X : b' ≤ X := hb'Q.trans hXQ
    have hcop' : Nat.Coprime b' Q := by
      apply Nat.coprime_of_dvd
      intro k hk hkb hkQ
      have hkW : k ∣ W := by
        rcases (Nat.Prime.dvd_mul hk).mp hkQ with h | h
        · exact hqW k hk h
        · exact h
      have hkb0 : k ∣ b := by
        have : k ∣ W * r := Dvd.dvd.mul_right hkW r
        exact (Nat.dvd_add_right this).mp hkb
      have := Nat.dvd_gcd hkb0 hkW
      rw [hcop] at this
      exact hk.one_lt.ne' (Nat.dvd_one.mp this)
    have hnz := hX1 X hX1X b' hb'1 hb'Q hcop' (q * β) (by
      rw [abs_mul, abs_of_pos hqr, hQdef]; push_cast
      calc q * |β| * (X / (q * W)) = |β| * (X / W) := by field_simp
        _ ≤ D := hβ)
    rw [hratio] at hnz
    -- reindex the class by `m = q m' + r`
    have hre : ∑ m ∈ (range (M + 1)).filter (fun m => m % q = r), f m =
        eAdd (r * ξ) * ∑ m' ∈ range ((X - b') / Q + 1),
          ((c * LambdaL L (Q * m' + b') - 1 : ℝ) : ℂ) * eAdd (m' * (q * β)) := by
      rw [mul_sum]
      symm
      refine sum_nbij' (fun m' => q * m' + r) (fun m => m / q) ?_ ?_ ?_ ?_ ?_
      · intro m' hm'
        rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)] at hm'
        rw [mem_filter, mem_range, Nat.lt_succ_iff, hM, Nat.le_div_iff_mul_le hW0]
        refine ⟨?_, by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr⟩
        have : (q * m' + r) * W + b = m' * Q + b' := by rw [hQdef, hb']; ring
        omega
      · intro m hm
        rw [mem_filter, mem_range, Nat.lt_succ_iff, hM, Nat.le_div_iff_mul_le hW0] at hm
        obtain ⟨hmM, hmr⟩ := hm
        rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
        have h1 := Nat.div_add_mod m q
        rw [hmr] at h1
        have : m * W + b = m / q * Q + b' := by
          rw [hQdef, hb']; nth_rewrite 1 [← h1]; ring
        omega
      · intro m' _
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
      · intro m hm
        rw [mem_filter] at hm
        have h1 := Nat.div_add_mod m q
        rw [hm.2] at h1
        exact h1
      · intro m' _
        simp only [hf]
        have e1 : W * (q * m' + r) + b = Q * m' + b' := by rw [hQdef, hb']; ring
        rw [e1]
        have e2 : eAdd (((q * m' + r : ℕ) : ℝ) * ξ) = eAdd (r * ξ) * eAdd (m' * (q * β)) := by
          rw [← eAdd_add]
          have : ((q * m' + r : ℕ) : ℝ) * ξ = ((m' * a : ℤ) : ℝ) + (r * ξ + m' * (q * β)) := by
            rw [hξ]; push_cast; field_simp; ring
          rw [this, eAdd_add, eAdd_int, one_mul]
        rw [e2]; ring
    rw [hre, norm_mul, norm_eAdd, one_mul]
    exact hnz
  rw [hsplit]
  calc ‖∑ r ∈ range q, ∑ m ∈ (range (M + 1)).filter (fun m => m % q = r), f m‖
      ≤ ∑ r ∈ range q, ‖∑ m ∈ (range (M + 1)).filter (fun m => m % q = r), f m‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ range q, ε * ((X : ℝ) / Q) := sum_le_sum hclass
    _ = ε * ((X : ℝ) / W) := by
        rw [sum_const, card_range, nsmul_eq_mul, hQdef]; push_cast; field_simp

/-! ## Lemma P from its minor-arc part -/

/-- **The minor-arc part of Lemma P**: off the major arcs `|ξ − a/q| ≤ D/Y` with `L`-smooth `q ≤ Q₀`, the sum is at
most `(2/L) Y`. This is what Vinogradov's estimate and Siegel–Walfisz give (for `ξ` near `a/q` with a prime factor
`p > L` of `q`, the main term is about `Y/(p − 1) < Y/L`). Not proved here. -/
def LemmaPMinor : Prop :=
  ∀ L : ℕ, 3 ≤ L → ∃ Q₀ : ℕ, ∃ D : ℝ, ∃ XP : ℕ, ∀ X : ℕ, XP ≤ X → ∀ b : ℕ, 1 ≤ b → b ≤ WL L →
    Nat.Coprime b (WL L) → ∀ ξ : ℝ,
      (∀ q : ℕ, 1 ≤ q → q ≤ Q₀ → (∀ p, p.Prime → p ∣ q → p ≤ L) → ∀ a : ℤ,
        D < |ξ - (a : ℝ) / q| * ((X : ℝ) / WL L)) →
      ‖∑ m ∈ range ((X - b) / WL L + 1),
          (((WL L : ℝ) / (Nat.totient (WL L)))⁻¹ * LambdaL L (WL L * m + b) - 1 : ℝ) * eAdd (m * ξ)‖ ≤
        (2 / L) * ((X : ℝ) / WL L)

/-- **Lemma P follows from its minor-arc part**: the major arcs are `lemmaP_major`. -/
theorem lemmaP_of_minor (h : LemmaPMinor) : LemmaP := by
  intro L hL
  obtain ⟨Q₀, D, XP₀, hmin⟩ := h L hL
  set D' := max D 0 with hD'
  have hε : (0 : ℝ) < 2 / L := div_pos two_pos (by exact_mod_cast (by omega : 0 < L))
  set s := (Finset.Icc 1 Q₀).filter (fun q => ∀ p ∈ q.primeFactors, p ≤ L) with hs
  have hmaj : ∀ q ∈ s, ∃ XP : ℕ, ∀ X : ℕ, XP ≤ X → ∀ b : ℕ, 1 ≤ b → b ≤ WL L → Nat.Coprime b (WL L) →
      ∀ (a : ℤ) (β : ℝ), |β| * ((X : ℝ) / WL L) ≤ D' →
      ‖∑ m ∈ range ((X - b) / WL L + 1),
          (((WL L : ℝ) / (Nat.totient (WL L)))⁻¹ * LambdaL L (WL L * m + b) - 1 : ℝ) *
            eAdd (m * ((a : ℝ) / q + β))‖ ≤ (2 / L) * ((X : ℝ) / WL L) := by
    intro q hq
    rw [hs, mem_filter, mem_Icc] at hq
    exact lemmaP_major L hL hε (le_max_right _ _) hq.1.1
      (fun p hp hpq => hq.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩))
  choose! XPq hXPq using hmaj
  refine ⟨max XP₀ (s.sup XPq), fun X hX b hb1 hbW hcop ξ => ?_⟩
  have hX0 : XP₀ ≤ X := (le_max_left _ _).trans hX
  by_cases hfar : ∀ q : ℕ, 1 ≤ q → q ≤ Q₀ → (∀ p, p.Prime → p ∣ q → p ≤ L) → ∀ a : ℤ,
      D < |ξ - (a : ℝ) / q| * ((X : ℝ) / WL L)
  · exact hmin X hX0 b hb1 hbW hcop ξ hfar
  · push Not at hfar
    obtain ⟨q, hq1, hqQ, hqL, a, hclose⟩ := hfar
    have hqs : q ∈ s := by
      rw [hs, mem_filter, mem_Icc]
      exact ⟨⟨hq1, hqQ⟩, fun p hp => hqL p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
    have hXq : XPq q ≤ X := (Finset.le_sup hqs).trans ((le_max_right _ _).trans hX)
    have := hXPq q hqs X hXq b hb1 hbW hcop a (ξ - a / q) (hclose.trans (le_max_left _ _))
    rwa [show (a : ℝ) / q + (ξ - a / q) = ξ by ring] at this

/-- The improved target from the majorant restriction estimate and the minor-arc part of Lemma P. -/
theorem targetR_of_GY_minor (hGY : RestrictionGY) (hmin : LemmaPMinor) : MainTheorem gammaR :=
  targetR_of_GY hGY (lemmaP_of_minor hmin)

/-- **What is left of the whole theorem**: the Selberg-majorant restriction estimate (Green–Tao 2006,
Proposition 4.2) and the minor-arc part of Lemma P. -/
theorem targetR_of_Sel_minor (hS : RestrictionSel) (hmin : LemmaPMinor) : MainTheorem gammaR :=
  targetR_of_Sel hS (lemmaP_of_minor hmin)

end RamseyGoldbach
