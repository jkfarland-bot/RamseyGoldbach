/-
Toward `GTSmallQ`: the grouping of frequencies, Parseval for a set, and the Hölder step.
-/
import RamseyGoldbach.SelbergCount
import RamseyGoldbach.DivisorMoments

namespace RamseyGoldbach

open Finset Real

/-- `H_B(t) = |∑_{b∈B} e(tb/N)|²`. -/
noncomputable def specB (B : Finset ℕ) (N t : ℕ) : ℝ := ‖∑ b ∈ B, eAdd ((t : ℝ) * b / N)‖ ^ 2

theorem specB_nonneg (B : Finset ℕ) (N t : ℕ) : 0 ≤ specB B N t := sq_nonneg _

theorem specB_le (B : Finset ℕ) (N t : ℕ) : specB B N t ≤ (B.card : ℝ) ^ 2 := by
  unfold specB
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc ‖∑ b ∈ B, eAdd ((t : ℝ) * b / N)‖ ≤ ∑ b ∈ B, ‖eAdd ((t : ℝ) * b / N)‖ := norm_sum_le _ _
    _ = B.card := by simp [norm_eAdd]

theorem specB_zero (B : Finset ℕ) (N : ℕ) : specB B N 0 = (B.card : ℝ) ^ 2 := by
  unfold specB
  simp [eAdd]

/-- The spectrum at `j − j'` depends only on `|j − j'|`. -/
theorem spec_absdiff (B : Finset ℕ) (N j j' : ℕ) :
    ‖∑ b ∈ B, eAdd (((j : ℝ) - j') * b / N)‖ ^ 2 = specB B N (Int.natAbs ((j : ℤ) - j')) := by
  unfold specB
  rcases le_total j' j with h | h
  · have hn : Int.natAbs ((j : ℤ) - j') = j - j' := by omega
    rw [hn, Nat.cast_sub h]
  · have hn : Int.natAbs ((j : ℤ) - j') = j' - j := by omega
    rw [hn, Nat.cast_sub h, ← Complex.norm_conj, map_sum]
    congr 2
    refine sum_congr rfl fun b _ => ?_
    rw [conj_eAdd]; congr 1; ring

/-- Each `t` is `|j − j'|` for at most `2N` pairs. -/
theorem sum_absdiff_le (N : ℕ) (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t) :
    ∑ j ∈ range N, ∑ j' ∈ range N, F (Int.natAbs ((j : ℤ) - j')) ≤ 2 * N * ∑ t ∈ range N, F t := by
  classical
  have hrow : ∀ j ∈ range N, ∑ j' ∈ range N, F (Int.natAbs ((j : ℤ) - j')) ≤ 2 * ∑ t ∈ range N, F t := by
    intro j hj
    rw [sum_comp]
    have himg : (range N).image (fun j' : ℕ => Int.natAbs ((j : ℤ) - j')) ⊆ range N := by
      intro t ht
      obtain ⟨j', hj', rfl⟩ := mem_image.mp ht
      have := mem_range.mp hj; have := mem_range.mp hj'
      exact mem_range.mpr (by omega)
    calc ∑ t ∈ (range N).image (fun j' : ℕ => Int.natAbs ((j : ℤ) - j')),
          ((range N).filter (fun j' : ℕ => Int.natAbs ((j : ℤ) - j') = t)).card • F t
        ≤ ∑ t ∈ (range N).image (fun j' : ℕ => Int.natAbs ((j : ℤ) - j')), 2 * F t := by
          refine sum_le_sum fun t _ => ?_
          rw [nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (hF t)
          have hsub : (range N).filter (fun j' : ℕ => Int.natAbs ((j : ℤ) - j') = t) ⊆ ({j - t, j + t} : Finset ℕ) := by
            intro j' hj'
            have := (mem_filter.mp hj').2
            simp only [mem_insert, mem_singleton]
            omega
          have := (card_le_card hsub).trans (card_insert_le _ _)
          simp only [card_singleton] at this
          exact_mod_cast this
      _ ≤ ∑ t ∈ range N, 2 * F t :=
          sum_le_sum_of_subset_of_nonneg himg fun t _ _ => by have := hF t; positivity
      _ = 2 * ∑ t ∈ range N, F t := by rw [mul_sum]
  calc _ ≤ ∑ j ∈ range N, 2 * ∑ t ∈ range N, F t := sum_le_sum hrow
    _ = 2 * N * ∑ t ∈ range N, F t := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Parseval for a set: `∑_{t ∈ [1, N]} H_B(t) = N |B|` for `B ⊆ [0, N)`. -/
theorem sum_specB {N : ℕ} (hN : 0 < N) {B : Finset ℕ} (hB : B ⊆ range N) :
    ∑ t ∈ Icc 1 N, specB B N t = N * B.card := by
  classical
  have h := sum_norm_trN_sq hN (fun b => if b ∈ B then (1 : ℂ) else 0)
  have htr : ∀ t, trN N (fun b => if b ∈ B then (1 : ℂ) else 0) t = ∑ b ∈ B, eAdd ((t : ℝ) * b / N) := by
    intro t
    unfold trN
    rw [show ∑ b ∈ range N, (if b ∈ B then (1 : ℂ) else 0) * eAdd ((b : ℝ) * t / N) =
        ∑ b ∈ range N, if b ∈ B then eAdd ((b : ℝ) * t / N) else 0 from
      sum_congr rfl fun b _ => by split_ifs <;> simp]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hB]
    refine sum_congr rfl fun b _ => ?_
    congr 1; ring
  simp only [htr] at h
  unfold specB
  rw [h]
  congr 1
  rw [show ∑ b ∈ range N, ‖(if b ∈ B then (1 : ℂ) else 0)‖ ^ 2 = ∑ b ∈ range N, if b ∈ B then (1 : ℝ) else 0 from
    sum_congr rfl fun b _ => by split_ifs <;> simp]
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hB]

/-- Power moment of the spectrum: `∑_{t ∈ [1, N]} H_B(t)^p ≤ |B|^{2(p-1)} · N |B|` for `p ≥ 1`. -/
theorem sum_specB_rpow_le {N : ℕ} (hN : 0 < N) {B : Finset ℕ} (hB : B ⊆ range N) {p : ℝ} (hp : 1 ≤ p) :
    ∑ t ∈ Icc 1 N, specB B N t ^ p ≤ ((B.card : ℝ) ^ 2) ^ (p - 1) * (N * B.card) := by
  rw [← sum_specB hN hB, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have h0 := specB_nonneg B N t
  have hle := specB_le B N t
  calc specB B N t ^ p = specB B N t ^ (p - 1) * specB B N t := by
        rw [← rpow_add_one' h0 (by linarith)]; congr 1; ring
    _ ≤ ((B.card : ℝ) ^ 2) ^ (p - 1) * specB B N t :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow h0 hle (by linarith)) h0

/-- Hölder step: the spectrum against any nonnegative weight `W`, with conjugate exponents `p, q`. -/
theorem holder_specB {N : ℕ} (hN : 0 < N) {B : Finset ℕ} (hB : B ⊆ range N) (W : ℕ → ℝ)
    (hW : ∀ t, 0 ≤ W t) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∑ t ∈ Icc 1 N, specB B N t * W t ≤
      (((B.card : ℝ) ^ 2) ^ (p - 1) * (N * B.card)) ^ (1 / p) * (∑ t ∈ Icc 1 N, W t ^ q) ^ (1 / q) := by
  have hp : 1 < p := hpq.lt
  refine (inner_le_Lp_mul_Lq_of_nonneg (Icc 1 N) hpq (fun t _ => specB_nonneg B N t)
    (fun t _ => hW t)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by
    apply rpow_nonneg; exact sum_nonneg fun t _ => rpow_nonneg (hW t) _)
  apply rpow_le_rpow (sum_nonneg fun t _ => rpow_nonneg (specB_nonneg B N t) _)
    (sum_specB_rpow_le hN hB hp.le) (by have := hpq.pos; positivity)

end RamseyGoldbach
