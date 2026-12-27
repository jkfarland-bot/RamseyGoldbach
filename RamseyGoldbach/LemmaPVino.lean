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

/-! ## `Λ'` against `Λ` -/

/-- On a reduced class mod `W` (all primes `≤ L` dividing `W`), `Λ'` and `Λ` differ only at prime powers that
are not primes. -/
theorem abs_LambdaL_sub_le {L W b k : ℕ} (hWL : ∀ p, p.Prime → p ≤ L → p ∣ W) (hcop : Nat.Coprime b W)
    (hmod : k ≡ b [MOD W]) : |LambdaL L k - vonMangoldt k| ≤ if k.Prime then 0 else vonMangoldt k := by
  unfold LambdaL
  by_cases hk : k.Prime
  · have hLk := lt_of_prime_modEq hWL hcop hk hmod
    rw [if_pos ⟨hk, hLk⟩, if_pos hk, vonMangoldt_apply_prime hk, sub_self, abs_zero]
  · rw [if_neg (fun h => hk h.1), if_neg hk, zero_sub, abs_neg, abs_of_nonneg vonMangoldt_nonneg]

/-- `∑_{m<n} |Λ'(Wm + b) − Λ(Wm + b)| ≤ ψ(X) − θ(X) ≤ 2√X log X`. -/
theorem sum_abs_LambdaL_sub_le {L W b X : ℕ} (hW : 0 < W) (hb1 : 1 ≤ b) (hbW : b < W)
    (hcop : Nat.Coprime b W) (hWL : ∀ p, p.Prime → p ≤ L → p ∣ W) (hbX : b ≤ X) :
    ∑ m ∈ range ((X - b) / W + 1), |LambdaL L (W * m + b) - vonMangoldt (W * m + b)| ≤
      2 * √(X : ℝ) * Real.log X := by
  classical
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le hX1)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  have hinj : Set.InjOn (fun m => W * m + b) (range ((X - b) / W + 1) : Set ℕ) := by
    intro x _ y _ h
    have : W * x = W * y := by simp only at h; omega
    exact Nat.eq_of_mul_eq_mul_left hW this
  calc ∑ m ∈ range ((X - b) / W + 1), |LambdaL L (W * m + b) - vonMangoldt (W * m + b)|
      ≤ ∑ m ∈ range ((X - b) / W + 1), (if (W * m + b).Prime then 0 else vonMangoldt (W * m + b)) := by
        refine sum_le_sum fun m _ => abs_LambdaL_sub_le hWL hcop ?_
        show (W * m + b) % W = b % W
        rw [Nat.mul_add_mod]
    _ = ∑ k ∈ (range ((X - b) / W + 1)).image (fun m => W * m + b),
          (if k.Prime then 0 else vonMangoldt k) :=
        (sum_image (f := fun k => if k.Prime then 0 else vonMangoldt k) hinj).symm
    _ ≤ ∑ k ∈ Ioc 0 X, (if k.Prime then 0 else vonMangoldt k) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_
        · intro k hk
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
          have hm' : m ≤ (X - b) / W := Nat.lt_succ_iff.mp (mem_range.mp hm)
          have : W * m ≤ X - b := (Nat.mul_le_mul_left W hm').trans (Nat.mul_div_le (X - b) W)
          exact mem_Ioc.mpr ⟨by omega, by omega⟩
        · split_ifs
          · exact le_rfl
          · exact vonMangoldt_nonneg
    _ = ∑ k ∈ Ioc 0 X with ¬k.Prime, vonMangoldt k := by
        rw [sum_filter]; refine sum_congr rfl fun k _ => ?_
        split_ifs <;> rfl

/-! ## The minor arcs -/

/-- **The progression sum on the minor arcs.** If every `α_j = (ξ + j)/W` has an approximation `c/q`,
`(c, q) = 1`, `|α_j − c/q| ≤ q⁻²` with `K < q ≤ X/K`, then `‖∑_{m<n} Λ(Wm + b) e(mξ)‖ ≤
C(2X/√K + X^{4/5}) log⁴ X` (`C ≥ 0` the constant of Vinogradov's estimate). -/
theorem norm_prog_le_of_minor {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (N : ℕ) (α : ℝ) (c : ℤ) (q : ℕ), 1 ≤ q → Int.gcd c q = 1 → |α - c / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * eAdd (n * α)‖ ≤
        C * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4)
    {W b X : ℕ} {K ξ : ℝ} (hW : 0 < W) (hb1 : 1 ≤ b) (hbW : b < W) (hbX : b ≤ X) (hK : 0 < K)
    (hmin : ∀ j < W, ∃ (c : ℤ) (q : ℕ), K < q ∧ (q : ℝ) ≤ X / K ∧ Int.gcd c q = 1 ∧
      |(ξ + j) / W - c / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ m ∈ range ((X - b) / W + 1), (vonMangoldt (W * m + b) : ℂ) * eAdd (m * ξ)‖ ≤
      C * (2 * ((X : ℝ) / √K) + (X : ℝ) ^ (4 / 5 : ℝ)) * Real.log X ^ 4 := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  set R := C * (2 * ((X : ℝ) / √K) + (X : ℝ) ^ (4 / 5 : ℝ)) * Real.log X ^ 4 with hR
  have hone : ∀ j < W, ‖∑ k ∈ Icc 1 X, (vonMangoldt k : ℂ) * eAdd (k * ((ξ + j) / W))‖ ≤ R := by
    intro j hj
    obtain ⟨c, q, hKq, hqX, hcq, happ⟩ := hmin j hj
    have hq0 : (0 : ℝ) < q := hK.trans hKq
    have hq1 : 1 ≤ q := by exact_mod_cast (show (0:ℝ) < q from hq0)
    refine (hC X _ c q hq1 hcq happ).trans ?_
    rw [hR]
    have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    have h1 : (X : ℝ) / √q ≤ X / √K :=
      div_le_div_of_nonneg_left hX0 (Real.sqrt_pos.mpr hK) (Real.sqrt_le_sqrt hKq.le)
    have h2 : √((X : ℝ) * q) ≤ X / √K := by
      have hsK : 0 < √K := Real.sqrt_pos.mpr hK
      rw [le_div_iff₀ hsK, ← Real.sqrt_mul (by positivity)]
      calc √((X : ℝ) * q * K) ≤ √((X : ℝ) * X) := by
            apply Real.sqrt_le_sqrt
            have : (q : ℝ) * K ≤ X := by rwa [le_div_iff₀ hK] at hqX
            nlinarith
        _ = X := Real.sqrt_mul_self hX0
    have hl : 0 ≤ Real.log X ^ 4 := by positivity
    have hsum : (X : ℝ) / √q + (X : ℝ) ^ (4 / 5 : ℝ) + √((X : ℝ) * q) ≤
        2 * ((X : ℝ) / √K) + (X : ℝ) ^ (4 / 5 : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC0) hl
  rw [sum_prog_eq_chars hW hb1 hbW hbX, norm_mul]
  have hR0 : 0 ≤ R := by
    have : 0 ≤ (‖∑ k ∈ Icc 1 X, (vonMangoldt k : ℂ) * eAdd (k * ((ξ + 0) / W))‖) := norm_nonneg _
    exact this.trans (hone 0 hW)
  calc ‖(1 / (W : ℂ))‖ * ‖∑ j ∈ range W, eAdd (-(b : ℝ) * (ξ + j) / W) *
        ∑ k ∈ Icc 1 X, (vonMangoldt k : ℂ) * eAdd (k * ((ξ + j) / W))‖
      ≤ (1 / W) * ∑ j ∈ range W, R := by
        rw [norm_div, norm_one, Complex.norm_natCast]
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
        rw [norm_mul, norm_eAdd, one_mul]
        exact hone j (mem_range.mp hj)
    _ = R := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

end RamseyGoldbach
