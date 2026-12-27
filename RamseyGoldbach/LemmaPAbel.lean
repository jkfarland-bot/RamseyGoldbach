/-
Abel summation against `e(mη)`, the tool for passing from counting functions to exponential sums.
-/
import RamseyGoldbach.LemmaPArith
import RamseyGoldbach.RestrictionGrid

namespace RamseyGoldbach

open Finset Real

/-- **Abel summation.** If every partial sum `∑_{m<k} c_m`, `k ≤ n`, has norm `≤ E`, then
`‖∑_{m<n} c_m e(mη)‖ ≤ (1 + 2π|η| n) E`. -/
theorem norm_sum_mul_eAdd_le_of_partial {c : ℕ → ℂ} {n : ℕ} {E η : ℝ}
    (hE : ∀ k ≤ n, ‖∑ m ∈ range k, c m‖ ≤ E) :
    ‖∑ m ∈ range n, c m * eAdd (m * η)‖ ≤ (1 + 2 * π * |η| * n) * E := by
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 (Nat.zero_le _))
  have hbp := sum_range_by_parts (fun m => eAdd (m * η)) c n
  simp only [smul_eq_mul] at hbp
  rw [show ∑ m ∈ range n, c m * eAdd (m * η) = ∑ m ∈ range n, eAdd (m * η) * c m from
    sum_congr rfl fun m _ => mul_comm _ _, hbp]
  have hstep : ∀ i : ℕ, ‖eAdd (((i + 1 : ℕ) : ℝ) * η) - eAdd ((i : ℝ) * η)‖ ≤ 2 * π * |η| := by
    intro i
    refine (norm_eAdd_sub_le _ _).trans (le_of_eq ?_)
    push_cast; congr 1; rw [show ((i : ℝ) + 1) * η - i * η = η by ring]
  calc ‖eAdd (((n - 1 : ℕ) : ℝ) * η) * ∑ i ∈ range n, c i -
        ∑ i ∈ range (n - 1), (eAdd (((i + 1 : ℕ) : ℝ) * η) - eAdd ((i : ℝ) * η)) * ∑ j ∈ range (i + 1), c j‖
      ≤ ‖eAdd (((n - 1 : ℕ) : ℝ) * η) * ∑ i ∈ range n, c i‖ +
        ∑ i ∈ range (n - 1), ‖(eAdd (((i + 1 : ℕ) : ℝ) * η) - eAdd ((i : ℝ) * η)) *
          ∑ j ∈ range (i + 1), c j‖ := (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ E + ∑ i ∈ range (n - 1), 2 * π * |η| * E := by
        apply add_le_add
        · rw [norm_mul, norm_eAdd, one_mul]; exact hE n le_rfl
        · refine sum_le_sum fun i hi => ?_
          rw [norm_mul]
          have hi' : i + 1 ≤ n := by have := mem_range.mp hi; omega
          exact mul_le_mul (hstep i) (hE _ hi') (norm_nonneg _) (by positivity)
    _ ≤ (1 + 2 * π * |η| * n) * E := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        have h2 : 0 ≤ 2 * π * |η| * E := by positivity
        nlinarith

/-- `e(m a/q) = e((m mod q) a/q)`. -/
theorem eAdd_mod_mul_div {q : ℕ} (hq : 0 < q) (m a : ℕ) :
    eAdd ((m : ℝ) * a / q) = eAdd (((m % q : ℕ) : ℝ) * a / q) := by
  refine eAdd_eq_of_sub_eq_int (((m / q : ℕ) : ℤ) * a) ?_
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := Nat.mod_add_div m q
  have h' : ((m % q : ℕ) : ℝ) + q * ((m / q : ℕ) : ℝ) = m := by exact_mod_cast h
  generalize m / q = k at h' ⊢
  generalize m % q = r at h' ⊢
  rw [← h']
  push_cast
  field_simp
  ring

/-- **Splitting by residues mod `q`**: `∑_{m<n} c_m e(m(a/q + η)) = ∑_{s<q} e(sa/q) ∑_{m<n, m ≡ s} c_m e(mη)`. -/
theorem sum_mul_eAdd_split {q : ℕ} (hq : 0 < q) (c : ℕ → ℂ) (n a : ℕ) (η : ℝ) :
    ∑ m ∈ range n, c m * eAdd (m * ((a : ℝ) / q + η)) =
      ∑ s ∈ range q, eAdd ((s : ℝ) * a / q) *
        ∑ m ∈ (range n).filter (fun m => m % q = s), c m * eAdd (m * η) := by
  have hsplit : ∀ m : ℕ, eAdd ((m : ℝ) * ((a : ℝ) / q + η)) = eAdd (((m % q : ℕ) : ℝ) * a / q) * eAdd ((m : ℝ) * η) := by
    intro m
    rw [← eAdd_mod_mul_div hq, ← eAdd_add]; congr 1; ring
  simp only [hsplit, mul_sum]
  have hfib : ∀ s ∈ range q, ∑ m ∈ (range n).filter (fun m => m % q = s),
      eAdd ((s : ℝ) * a / q) * (c m * eAdd ((m : ℝ) * η)) =
      ∑ m ∈ (range n).filter (fun m => m % q = s),
      c m * (eAdd (((m % q : ℕ) : ℝ) * a / q) * eAdd ((m : ℝ) * η)) := by
    intro s _
    refine sum_congr rfl fun m hm => ?_
    rw [(mem_filter.mp hm).2]; ring
  rw [sum_congr rfl hfib]
  exact (sum_fiberwise_of_maps_to (fun m _ => mem_range.mpr (Nat.mod_lt m hq)) _).symm

end RamseyGoldbach
