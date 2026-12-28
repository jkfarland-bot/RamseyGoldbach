/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRMain
public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section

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
* `lemmaP_at_zero`: the body of `LemmaP` at `ξ = 0`, exactly as stated there;
* `lemmaP_near_zero`: by partial summation, the same bound `ε X/W` for every `|ξ| ≤ D/(X/W)`, any fixed `D`.

This is the bounded-denominator part of Lemma P at its simplest point; see `docs/ANALYTIC_INPUTS.md` for the
rest.
-/

namespace RamseyGoldbach

open Finset Real Filter Topology

/-- A reduced class `b` mod `W_L` contains no prime `≤ L`. -/
theorem lt_of_prime_modEq {L Q b n : ℕ} (hQL : ∀ p, p.Prime → p ≤ L → p ∣ Q) (hcop : Nat.Coprime b (Q)) (hn : n.Prime) (hmod : n ≡ b [MOD Q]) :
    L < n := by
  by_contra hle
  push Not at hle
  have hdvd : n ∣ Q := hQL n hn hle
  have hnb : n ∣ b := by
    have h1 : n % Q % n = 0 := by rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_self]
    rw [hmod, Nat.mod_mod_of_dvd _ hdvd] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  have h := Nat.dvd_gcd hnb hdvd
  rw [hcop] at h
  exact hn.one_lt.ne' (Nat.dvd_one.mp h)

/-- Reindexing: the sum over `m ≤ (X − b)/W` of `Λ'(Wm + b)` is the sum of `log p` over primes `p ≤ X`, `p ≡ b`. -/
theorem sum_LambdaL_eq {L Q X b : ℕ} (hQ0 : 0 < Q) (hQL : ∀ p, p.Prime → p ≤ L → p ∣ Q) (hb1 : 1 ≤ b) (hbW : b < Q) (hbX : b ≤ X) (hcop : Nat.Coprime b (Q)) :
    ∑ m ∈ range ((X - b) / Q + 1), LambdaL L (Q * m + b) =
      ∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ b [MOD Q], Real.log p := by
  set W := Q with hW
  have hW0 : 0 < W := hQ0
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
    · rw [ite_eq_left ⟨hp, lt_of_prime_modEq hQL hcop hp hmod⟩, ite_eq_left hp]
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
theorem lemmaP_zero (L : ℕ) {Q : ℕ} (hQ2 : 2 ≤ Q) (hQL : ∀ p, p.Prime → p ≤ L → p ∣ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ XP : ℕ, ∀ X : ℕ, XP ≤ X → ∀ b : ℕ, 1 ≤ b → b ≤ Q → Nat.Coprime b (Q) →
      |∑ m ∈ range ((X - b) / Q + 1),
          (((Q : ℝ) / Nat.totient (Q))⁻¹ * LambdaL L (Q * m + b) - 1)| ≤ ε * ((X : ℝ) / Q) := by
  set W := Q with hWdef
  have hW0 : 0 < W := by omega
  have hW4 : 2 ≤ W := hQ2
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
  rw [sum_sub_distrib, ← mul_sum, sum_LambdaL_eq hW0 hQL hb1 hbW' hbX hcop, ← hθ, sum_const, card_range,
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
  obtain ⟨XP, hXP⟩ := lemmaP_zero L (Q := WL L)
    (le_trans (by norm_num) (Nat.le_of_dvd (TR.WL_pos L) (TR.four_dvd_WL L)))
    (fun p hp hpL => TR.prime_dvd_WL_of_le hp hpL) (ε := 2 / L) (div_pos two_pos (by exact_mod_cast (by omega : 0 < L)))
  refine ⟨XP, fun X hX b hb1 hbW hcop => ?_⟩
  have h0 : eAdd 0 = 1 := by simp [eAdd]
  simp only [mul_zero, h0, mul_one]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact hXP X hX b hb1 hbW hcop

/-! ## Small frequencies, by partial summation -/

/-- Summation by parts. -/
theorem sum_mul_eAdd_eq (a : ℕ → ℂ) (ξ : ℝ) (n : ℕ) :
    ∑ m ∈ range n, a m * eAdd (m * ξ) =
      (∑ m ∈ range n, a m) * eAdd (n * ξ) -
        ∑ m ∈ range n, (∑ j ∈ range (m + 1), a j) * (eAdd ((m + 1 : ℕ) * ξ) - eAdd (m * ξ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun m => (∑ j ∈ range (m + 1), a j) * _), sum_range_succ a n]
    ring

/-- **Partial summation bound.** If every partial sum `∑_{m<k} a_m`, `k ≤ n`, has norm `≤ B`, then
`‖∑_{m<n} a_m e(mξ)‖ ≤ B (1 + 2π|ξ| n)`. -/
theorem norm_sum_mul_eAdd_le (a : ℕ → ℂ) (ξ : ℝ) (n : ℕ) {B : ℝ}
    (hB : ∀ k ≤ n, ‖∑ m ∈ range k, a m‖ ≤ B) :
    ‖∑ m ∈ range n, a m * eAdd (m * ξ)‖ ≤ B * (1 + 2 * π * |ξ| * n) := by
  rw [sum_mul_eAdd_eq]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have h1 : ‖(∑ m ∈ range n, a m) * eAdd (n * ξ)‖ ≤ B := by
    rw [norm_mul, norm_eAdd, mul_one]; exact hB n le_rfl
  have h2 : ‖∑ m ∈ range n, (∑ j ∈ range (m + 1), a j) * (eAdd ((m + 1 : ℕ) * ξ) - eAdd (m * ξ))‖ ≤
      n * (B * (2 * π * |ξ|)) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ range n, ‖(∑ j ∈ range (m + 1), a j) * (eAdd ((m + 1 : ℕ) * ξ) - eAdd (m * ξ))‖ ≤
        B * (2 * π * |ξ|) := by
      intro m hm
      rw [norm_mul]
      have hd := norm_eAdd_sub_le ((m + 1 : ℕ) * ξ) (m * ξ)
      have : |((m + 1 : ℕ) : ℝ) * ξ - m * ξ| = |ξ| := by push_cast; ring_nf
      rw [this] at hd
      exact mul_le_mul (hB _ (by simp at hm; omega)) hd (norm_nonneg _) hB0
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  calc _ ≤ ‖(∑ m ∈ range n, a m) * eAdd (n * ξ)‖ +
        ‖∑ m ∈ range n, (∑ j ∈ range (m + 1), a j) * (eAdd ((m + 1 : ℕ) * ξ) - eAdd (m * ξ))‖ := norm_sub_le _ _
    _ ≤ B + n * (B * (2 * π * |ξ|)) := add_le_add h1 h2
    _ = B * (1 + 2 * π * |ξ| * n) := by ring

theorem LambdaL_nonneg (L n : ℕ) : 0 ≤ LambdaL L n := by
  unfold LambdaL; split_ifs
  · exact Real.log_natCast_nonneg n
  · exact le_rfl

theorem LambdaL_le (L n : ℕ) : LambdaL L n ≤ n := by
  unfold LambdaL; split_ifs
  · exact (Real.log_le_sub_one_of_pos (by exact_mod_cast (‹n.Prime ∧ L < n›).1.pos)).trans (by linarith)
  · exact Nat.cast_nonneg n

/-- **Lemma P near `ξ = 0`**: for `|ξ| ≤ D/Y`, `Y = X/W`, the bound `ε Y` holds once `X` is large. -/
theorem lemmaP_near_zero (L : ℕ) {Q : ℕ} (hQ2 : 2 ≤ Q) (hQL : ∀ p, p.Prime → p ≤ L → p ∣ Q) {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D) :
    ∃ XP : ℕ, ∀ X : ℕ, XP ≤ X → ∀ b : ℕ, 1 ≤ b → b ≤ Q → Nat.Coprime b (Q) →
      ∀ ξ : ℝ, |ξ| * ((X : ℝ) / Q) ≤ D →
      ‖∑ m ∈ range ((X - b) / Q + 1),
          (((Q : ℝ) / (Nat.totient (Q)))⁻¹ * LambdaL L (Q * m + b) - 1 : ℝ) * eAdd (m * ξ)‖ ≤
        ε * ((X : ℝ) / Q) := by
  set W := Q with hWdef
  have hW0 : 0 < W := by omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  set φ : ℝ := ((Nat.totient W : ℕ) : ℝ) with hφdef
  have hφ : 0 < φ := by rw [hφdef]; exact_mod_cast Nat.totient_pos.mpr hW0
  have hφW : φ ≤ W := by rw [hφdef]; exact_mod_cast Nat.totient_le W
  set c : ℝ := ((W : ℝ) / φ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, inv_le_one₀ (by positivity), le_div_iff₀ hφ]; linarith
  set F : ℝ := 1 + 2 * π * (2 * D + 1) with hF
  have hF1 : 1 ≤ F := by have := Real.pi_pos; nlinarith
  obtain ⟨X1, hX1⟩ := lemmaP_zero L hQ2 hQL (ε := ε / (2 * F)) (by positivity)
  set K : ℝ := (X1 : ℝ) * ((X1 : ℝ) + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (max X1 W) (⌈2 * F * K * W / ε⌉₊ + 1), fun X hX b hb1 hbW hcop ξ hξ => ?_⟩
  have hXW : W ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXbig : 2 * F * K * W / ε < X := by
    have := Nat.le_ceil (2 * F * K * W / ε)
    have h2 : ((⌈2 * F * K * W / ε⌉₊ + 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast (le_max_right _ _).trans hX
    push_cast at h2; linarith
  have hbX : b ≤ X := hbW.trans hXW
  set Y : ℝ := (X : ℝ) / W with hY
  have hY0 : 0 < Y := by positivity
  set a : ℕ → ℂ := fun m => ((c * LambdaL L (W * m + b) - 1 : ℝ) : ℂ) with ha
  set n := (X - b) / W + 1 with hn
  -- every partial sum is small
  have hpart : ∀ k ≤ n, ‖∑ m ∈ range k, a m‖ ≤ ε / (2 * F) * Y + K := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [range_zero, sum_empty, norm_zero]; positivity
    set X' := W * (k - 1) + b with hX'
    have hX'X : X' ≤ X := by
      have h1 : k - 1 ≤ (X - b) / W := by omega
      have h2 : W * ((X - b) / W) ≤ X - b := Nat.mul_div_le _ _
      have h3 : W * (k - 1) ≤ W * ((X - b) / W) := Nat.mul_le_mul_left _ h1
      omega
    have hkX' : (X' - b) / W + 1 = k := by
      rw [hX', Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hW0]; omega
    have hsum : ∑ m ∈ range k, a m = ((∑ m ∈ range k, (c * LambdaL L (W * m + b) - 1) : ℝ) : ℂ) := by
      rw [ha]; push_cast; rfl
    rw [hsum, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt X1 X' with h | h
    · have := hX1 X' h b hb1 hbW hcop
      rw [hkX'] at this
      refine this.trans ?_
      have : (X' : ℝ) / W ≤ Y := div_le_div_of_nonneg_right (by exact_mod_cast hX'X) hWr.le
      have : 0 ≤ ε / (2 * F) := (by positivity)
      nlinarith
    · -- small `X'`: trivial bound
      have hk1 : k ≤ X1 := by
        have : W * (k - 1) + b < X1 := h
        have : k - 1 ≤ W * (k - 1) := Nat.le_mul_of_pos_left _ hW0
        omega
      have hterm : ∀ m ∈ range k, |c * LambdaL L (W * m + b) - 1| ≤ (X1 : ℝ) + 1 := by
        intro m hm
        have hm' : W * m + b ≤ X' := by
          have : m ≤ k - 1 := by simp at hm; omega
          have := Nat.mul_le_mul_left W this; omega
        have h0 := LambdaL_nonneg L (W * m + b)
        have h1 := LambdaL_le L (W * m + b)
        have h2 : ((W * m + b : ℕ) : ℝ) ≤ X1 := by exact_mod_cast (hm'.trans h.le)
        rw [abs_le]; constructor <;> nlinarith
      calc |∑ m ∈ range k, (c * LambdaL L (W * m + b) - 1)| ≤ ∑ m ∈ range k, |c * LambdaL L (W * m + b) - 1| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ range k, ((X1 : ℝ) + 1) := sum_le_sum hterm
        _ = k * ((X1 : ℝ) + 1) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ K := by rw [hK]; gcongr
        _ ≤ ε / (2 * F) * Y + K := by have : 0 ≤ ε / (2 * F) := (by positivity); nlinarith
  have hmain := norm_sum_mul_eAdd_le a ξ n hpart
  have hnY : (n : ℝ) ≤ Y + 1 := by
    have h1 : (X - b) / W * W ≤ X - b := Nat.div_mul_le_self _ _
    have h1r : (((X - b) / W : ℕ) : ℝ) * W ≤ X := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast [Nat.cast_sub hbX] at this
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      linarith
    rw [hn]; push_cast
    have : (((X - b) / W : ℕ) : ℝ) ≤ Y := by rw [hY, le_div_iff₀ hWr]; exact h1r
    linarith
  have hY1 : 1 ≤ Y := by rw [hY, le_div_iff₀ hWr]; simpa using (show (W : ℝ) ≤ X by exact_mod_cast hXW)
  have hξn : 2 * π * |ξ| * n ≤ 2 * π * (2 * D) := by
    have : |ξ| * n ≤ 2 * D := by
      calc |ξ| * n ≤ |ξ| * (Y + 1) := by gcongr
        _ ≤ |ξ| * (2 * Y) := by gcongr; linarith
        _ = 2 * (|ξ| * Y) := by ring
        _ ≤ 2 * D := by linarith
    have := Real.pi_pos
    nlinarith
  have hfac : 1 + 2 * π * |ξ| * n ≤ F := by rw [hF]; have := Real.pi_pos; nlinarith
  have hKY : K * F ≤ ε * Y / 2 := by
    have h1 : 2 * F * K * W < X * ε := (div_lt_iff₀ hε).mp hXbig
    have e : ε * Y / 2 = ε * X / (2 * W) := by rw [hY]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  have hsumEq : ∑ m ∈ range n, ((c * LambdaL L (W * m + b) - 1 : ℝ) : ℂ) * eAdd (m * ξ) =
      ∑ m ∈ range n, a m * eAdd (m * ξ) := rfl
  rw [hsumEq]
  calc ‖∑ m ∈ range n, a m * eAdd (m * ξ)‖ ≤ (ε / (2 * F) * Y + K) * (1 + 2 * π * |ξ| * n) := hmain
    _ ≤ (ε / (2 * F) * Y + K) * F := by gcongr
    _ = ε * Y / 2 + K * F := by field_simp
    _ ≤ ε * Y := by linarith

end RamseyGoldbach
