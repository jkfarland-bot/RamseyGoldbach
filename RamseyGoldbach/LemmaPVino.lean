/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import RamseyGoldbach.LemmaPMajorSW

/-!
# Lemma P off the major arcs, from Vinogradov's estimate

The sum over the progression `Wm + b` is recovered from the full sum `S_X(α) = ∑_{k ≤ X} Λ(k) e(kα)` by the
additive characters mod `W`: `∑_{m<n} Λ(Wm + b) e(mξ) = W⁻¹ ∑_{j<W} e(−b(ξ + j)/W) S_X((ξ + j)/W)`.
Each `α_j = (ξ + j)/W` has a Dirichlet approximation `c/q` with `q ≤ X/K`; if every such `q` exceeds `K`,
Vinogradov's estimate (`VinoBound`, proved in Tau Ceti as `TauCeti.norm_primeExpSum_le`) bounds every
`S_X(α_j)` by `C X K^{-1/2} log⁴ X`. If some `q ≤ K`, then `ξ` lies on a major arc of denominator `≤ K`.
-/

namespace RamseyGoldbach

open Finset Real ArithmeticFunction

/-- **Vinogradov's estimate** for `S_N(α) = ∑_{1 ≤ n ≤ N} Λ(n) e(nα)`, word for word Tau Ceti's
`TauCeti.norm_primeExpSum_le` (there with an explicit constant `896`). -/
def VinoBound : Prop :=
  ∃ C : ℝ, ∀ (N : ℕ) (α : ℝ) (c : ℤ) (q : ℕ), 1 ≤ q → Int.gcd c q = 1 → |α - c / q| ≤ 1 / (q : ℝ) ^ 2 →
    ‖∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * eAdd (n * α)‖ ≤
      C * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4

/-- `∑_{j<W} e(jt/W) = W·1[W ∣ t]`. -/
theorem sum_eAdd_int_div {W : ℕ} (hW : 0 < W) (t : ℤ) :
    ∑ j ∈ range W, eAdd ((j : ℝ) * t / W) = if (W : ℤ) ∣ t then (W : ℂ) else 0 := by
  have hWr : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  split_ifs with h
  · obtain ⟨u, rfl⟩ := h
    have h1 : ∀ j ∈ range W, eAdd ((j : ℝ) * ((W * u : ℤ) : ℝ) / W) = 1 := by
      intro j _
      have : (j : ℝ) * ((W * u : ℤ) : ℝ) / W = ((j * u : ℤ) : ℝ) := by push_cast; field_simp
      rw [this]; exact eAdd_int _
    rw [sum_congr rfl h1, sum_const, card_range]; simp
  · set F : ℕ → ℂ := fun j => eAdd ((j : ℝ) * t / W) with hF
    have hper : ∀ n, F (n + W) = F n := by
      intro n; simp only [hF]
      refine eAdd_eq_of_sub_eq_int t ?_
      push_cast; field_simp; ring
    have hshift := sum_range_shift_of_periodic hper 1
    have hz : ∀ s, F (s + 1) = F s * eAdd ((t : ℝ) / W) := by
      intro s; simp only [hF]; rw [← eAdd_add]; congr 1; push_cast; ring
    simp only [hz] at hshift
    rw [← sum_mul] at hshift
    have hne : eAdd ((t : ℝ) / W) ≠ 1 := by
      intro he
      obtain ⟨k, hk⟩ := exists_int_of_eAdd_eq_one he
      apply h
      refine ⟨k, ?_⟩
      have : (t : ℝ) = W * k := by field_simp at hk; linarith
      exact_mod_cast this
    have : (∑ s ∈ range W, F s) * (eAdd ((t : ℝ) / W) - 1) = 0 := by
      rw [mul_sub, mul_one, hshift, sub_self]
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd (sub_eq_zero.mp h') hne

/-- **The progression from the full sum.** -/
theorem sum_prog_eq_chars {W b X : ℕ} (hW : 0 < W) (hb1 : 1 ≤ b) (hbW : b < W) (hbX : b ≤ X) (ξ : ℝ) :
    ∑ m ∈ range ((X - b) / W + 1), (vonMangoldt (W * m + b) : ℂ) * eAdd (m * ξ) =
      (1 / (W : ℂ)) * ∑ j ∈ range W, eAdd (-(b : ℝ) * (ξ + j) / W) *
        ∑ k ∈ Icc 1 X, (vonMangoldt k : ℂ) * eAdd (k * ((ξ + j) / W)) := by
  have hWr : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have key : ∀ k : ℕ, ∑ j ∈ range W, eAdd (-(b : ℝ) * (ξ + j) / W) *
      ((vonMangoldt k : ℂ) * eAdd (k * ((ξ + j) / W))) =
      (vonMangoldt k : ℂ) * eAdd (((k : ℝ) - b) * ξ / W) *
        (if (W : ℤ) ∣ ((k : ℤ) - b) then (W : ℂ) else 0) := by
    intro k
    rw [← sum_eAdd_int_div hW, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show eAdd (-(b : ℝ) * (ξ + j) / W) * ((vonMangoldt k : ℂ) * eAdd (k * ((ξ + j) / W))) =
      (vonMangoldt k : ℂ) * (eAdd (-(b : ℝ) * (ξ + j) / W) * eAdd (k * ((ξ + j) / W))) by ring]
    rw [mul_assoc, ← eAdd_add, ← eAdd_add]
    congr 2
    push_cast; ring
  have hrhs : ∑ j ∈ range W, eAdd (-(b : ℝ) * (ξ + j) / W) *
      ∑ k ∈ Icc 1 X, (vonMangoldt k : ℂ) * eAdd (k * ((ξ + j) / W)) =
      ∑ k ∈ Icc 1 X, ∑ j ∈ range W, eAdd (-(b : ℝ) * (ξ + j) / W) *
        ((vonMangoldt k : ℂ) * eAdd (k * ((ξ + j) / W))) := by
    simp_rw [mul_sum]; exact sum_comm
  rw [hrhs, sum_congr rfl (fun k _ => key k), mul_sum]
  have hite : ∀ k ∈ Icc 1 X, (1 / (W : ℂ)) * ((vonMangoldt k : ℂ) * eAdd (((k : ℝ) - b) * ξ / W) *
      (if (W : ℤ) ∣ ((k : ℤ) - b) then (W : ℂ) else 0)) =
      if k % W = b then (vonMangoldt k : ℂ) * eAdd (((k : ℝ) - b) * ξ / W) else 0 := by
    intro k _
    have hiff : (W : ℤ) ∣ ((k : ℤ) - b) ↔ k % W = b := by
      rw [← Nat.modEq_iff_dvd, Nat.ModEq, Nat.mod_eq_of_lt hbW, eq_comm]
    by_cases h : k % W = b
    · rw [if_pos (hiff.mpr h), if_pos h]; field_simp
    · rw [if_neg (mt hiff.mp h), if_neg h]; simp
  rw [sum_congr rfl hite, ← sum_filter]
  refine sum_nbij' (fun m => W * m + b) (fun k => k / W) (fun m hm => ?_) (fun k hk => ?_)
    (fun m _ => ?_) (fun k hk => ?_) (fun m _ => ?_)
  · have hm' : m ≤ (X - b) / W := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have : W * m ≤ X - b := (Nat.mul_le_mul_left W hm').trans (Nat.mul_div_le (X - b) W)
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbW]
  · obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
    obtain ⟨hk1, hkX⟩ := mem_Icc.mp hk1
    have hdm := Nat.div_add_mod k W
    rw [hk2] at hdm
    have : W * (k / W) ≤ X - b := by omega
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hW).mpr (by linarith [mul_comm W (k / W)])))
  · show (W * m + b) / W = m
    rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hbW, add_zero]
  · obtain ⟨_, hk2⟩ := mem_filter.mp hk
    show W * (k / W) + b = k
    have hdm := Nat.div_add_mod k W
    rw [hk2] at hdm; exact hdm
  · congr 1
    congr 1
    push_cast; field_simp; ring

end RamseyGoldbach
