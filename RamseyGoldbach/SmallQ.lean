/-
Toward `GTSmallQ`: the grouping of frequencies, Parseval for a set, and the Hölder step.
-/
module

public import RamseyGoldbach.SelbergCount
public import RamseyGoldbach.DivisorMoments

@[expose] public section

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

open Classical in
/-- Step (i) summed over `q` with weights and grouped by `t = |j − j'|`. -/
theorem count_sum_t {N : ℕ} (hN : 0 < N) (B S : Finset ℕ) (hS : ∀ q ∈ S, 0 < q) (w : ℕ → ℝ)
    (hw : ∀ q, 0 ≤ w q) :
    ∑ b ∈ B, ∑ b' ∈ B, ∑ q ∈ S, w q * ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) ≤
    (8 / (N : ℝ)) * ∑ t ∈ range N, specB B N t * ∑ q ∈ S, w q * |ramC q t| := by
  set F : ℕ → ℝ := fun t => specB B N t * ∑ q ∈ S, w q * |ramC q t| with hF
  have hF0 : ∀ t, 0 ≤ F t := fun t =>
    mul_nonneg (specB_nonneg B N t) (sum_nonneg fun q _ => mul_nonneg (hw q) (abs_nonneg _))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc _ = ∑ q ∈ S, w q * ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) := by
        simp only [mul_sum]
        conv_lhs => arg 2; ext b; rw [sum_comm]
        conv_lhs => rw [sum_comm]
    _ ≤ ∑ q ∈ S, w q * ((4 / (N : ℝ) ^ 2) * ∑ j ∈ range N, ∑ j' ∈ range N,
          ‖∑ b ∈ B, eAdd (((j : ℝ) - j') * b / N)‖ ^ 2 * |ramC q (Int.natAbs ((j : ℤ) - j'))|) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (count_le_fourier hN (hS q hq) B) (hw q)
    _ = (4 / (N : ℝ) ^ 2) * ∑ j ∈ range N, ∑ j' ∈ range N, F (Int.natAbs ((j : ℤ) - j')) := by
        simp only [hF, spec_absdiff, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j' _ => ?_
        refine sum_congr rfl fun q _ => ?_
        ring
    _ ≤ (4 / (N : ℝ) ^ 2) * (2 * N * ∑ t ∈ range N, F t) :=
        mul_le_mul_of_nonneg_left (sum_absdiff_le N F hF0) (by positivity)
    _ = (8 / (N : ℝ)) * ∑ t ∈ range N, F t := by field_simp; ring

/-- Step (ii) with the weight of `GTSmallQ`: `∑_{q ≤ X} q^{1/12−1}|c_q(t)| ≤ C X^{1/10} d_X(t)`. -/
theorem qsum_ramC_le : ∃ C : ℝ, 0 < C ∧ ∀ X t : ℕ,
    ∑ q ∈ Icc 1 X, (q : ℝ) ^ ((1 : ℝ) / 12 - 1) * |ramC q t| ≤ C * (X : ℝ) ^ ((1 : ℝ) / 10) * dX X t := by
  obtain ⟨C0, hC0, hdiv⟩ := card_divisors_le_rpow (δ := (1 : ℝ) / 60) (by norm_num)
  refine ⟨C0 / (1 / 10), by positivity, fun X t => ?_⟩
  calc ∑ q ∈ Icc 1 X, (q : ℝ) ^ ((1 : ℝ) / 12 - 1) * |ramC q t|
      ≤ ∑ q ∈ Icc 1 X, C0 * ((q : ℝ) ^ ((1 : ℝ) / 10 - 1) * Nat.gcd q t) := by
        refine sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
        have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
        have hw : (0 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 12 - 1) := rpow_nonneg hqr.le _
        calc (q : ℝ) ^ ((1 : ℝ) / 12 - 1) * |ramC q t|
            ≤ (q : ℝ) ^ ((1 : ℝ) / 12 - 1) * ((C0 * (q : ℝ) ^ ((1 : ℝ) / 60)) * Nat.gcd q t) := by
              apply mul_le_mul_of_nonneg_left _ hw
              exact (abs_ramC_le hq1 t).trans
                (mul_le_mul_of_nonneg_right (hdiv q) (by positivity))
          _ = C0 * (((q : ℝ) ^ ((1 : ℝ) / 12 - 1) * (q : ℝ) ^ ((1 : ℝ) / 60)) * Nat.gcd q t) := by ring
          _ = C0 * ((q : ℝ) ^ ((1 : ℝ) / 10 - 1) * Nat.gcd q t) := by
              rw [← rpow_add hqr]; norm_num
    _ = C0 * ∑ q ∈ Icc 1 X, (q : ℝ) ^ ((1 : ℝ) / 10 - 1) * Nat.gcd q t := by rw [mul_sum]
    _ ≤ C0 * ((X : ℝ) ^ ((1 : ℝ) / 10) / (1 / 10) * dX X t) :=
        mul_le_mul_of_nonneg_left (sum_gcd_rpow_le (by norm_num) (by norm_num) X t) hC0.le
    _ = C0 / (1 / 10) * (X : ℝ) ^ ((1 : ℝ) / 10) * dX X t := by ring

theorem dX_zero (X : ℕ) : dX X 0 = X := by
  unfold dX
  rw [filter_true_of_mem (fun q _ => dvd_zero q)]
  simp

theorem holderConj_25 : Real.HolderConjugate (25 / 24) 25 :=
  (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num)

/-- Hölder with `p = 25/24`, `q = 25`, and the moments of `d_X` at `X = |B|`. -/
theorem spec_dX_le : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ B : Finset ℕ, B ⊆ range N → 1 ≤ B.card →
    ∑ t ∈ Icc 1 N, specB B N t * dX B.card t ≤
      C * N * (B.card : ℝ) ^ ((26 : ℝ) / 25 + 1 / 100) := by
  obtain ⟨C1, hC1, hmom⟩ := dX_moment_le 25 (η := (1 : ℝ) / 4) (by norm_num)
  refine ⟨C1 ^ ((1 : ℝ) / 25), by positivity, fun N hN B hB hB1 => ?_⟩
  set X : ℝ := (B.card : ℝ) with hXdef
  have hX0 : 0 < X := by rw [hXdef]; exact_mod_cast hB1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hIcc : Icc 1 N = Ioc 0 N := by ext t; simp only [mem_Icc, mem_Ioc]; omega
  have hm : ∑ t ∈ Icc 1 N, ((dX B.card t : ℕ) : ℝ) ^ (25 : ℝ) ≤ C1 * N * X ^ ((1 : ℝ) / 4) := by
    rw [hIcc]
    simp only [show ((25 : ℝ)) = ((25 : ℕ) : ℝ) by norm_num, rpow_natCast]
    exact hmom B.card N hB1
  have hH := holder_specB hN hB (fun t => (dX B.card t : ℝ)) (fun t => by positivity) holderConj_25
  have hS0 : 0 ≤ ∑ t ∈ Icc 1 N, ((dX B.card t : ℕ) : ℝ) ^ (25 : ℝ) :=
    sum_nonneg fun t _ => by positivity
  refine hH.trans ?_
  rw [← hXdef]
  calc ((X ^ 2) ^ ((25 : ℝ) / 24 - 1) * (N * X)) ^ (1 / ((25 : ℝ) / 24)) *
        (∑ t ∈ Icc 1 N, ((dX B.card t : ℕ) : ℝ) ^ (25 : ℝ)) ^ (1 / (25 : ℝ))
      ≤ ((X ^ 2) ^ ((25 : ℝ) / 24 - 1) * (N * X)) ^ (1 / ((25 : ℝ) / 24)) *
        (C1 * N * X ^ ((1 : ℝ) / 4)) ^ (1 / (25 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (rpow_le_rpow hS0 hm (by norm_num)) (by positivity)
    _ = C1 ^ ((1 : ℝ) / 25) * N * X ^ ((26 : ℝ) / 25 + 1 / 100) := by
        have e1 : (X ^ 2) ^ ((25 : ℝ) / 24 - 1) = X ^ ((1 : ℝ) / 12) := by
          rw [← rpow_natCast, ← rpow_mul hX0.le]; norm_num
        rw [e1, show (1 : ℝ) / ((25 : ℝ) / 24) = 24 / 25 by norm_num,
          mul_rpow (by positivity) (by positivity), mul_rpow hN0.le hX0.le,
          mul_rpow (by positivity) (by positivity), mul_rpow hC1.le hN0.le,
          ← rpow_mul hX0.le, ← rpow_mul hX0.le]
        rw [show (1 : ℝ) / 12 * (24 / 25) = 2 / 25 by norm_num,
          show (1 : ℝ) / 4 * (1 / 25) = 1 / 100 by norm_num]
        have hNN : (N : ℝ) ^ ((24 : ℝ) / 25) * (N : ℝ) ^ ((1 : ℝ) / 25) = N := by
          rw [← rpow_add hN0]; norm_num
        have hXX : X ^ ((2 : ℝ) / 25) * X ^ ((24 : ℝ) / 25) * X ^ ((1 : ℝ) / 100) =
            X ^ ((26 : ℝ) / 25 + 1 / 100) := by
          rw [← rpow_add hX0, ← rpow_add hX0]; norm_num
        calc _ = C1 ^ ((1 : ℝ) / 25) * ((N : ℝ) ^ ((24 : ℝ) / 25) * (N : ℝ) ^ ((1 : ℝ) / 25)) *
              (X ^ ((2 : ℝ) / 25) * X ^ ((24 : ℝ) / 25) * X ^ ((1 : ℝ) / 100)) := by ring
          _ = _ := by rw [hNN, hXX]

open Classical in
/-- The small-`q` count for sets with `|B|² ≤ N`, any range `R` of moduli. -/
theorem smallQ_core : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ B : Finset ℕ, B ⊆ range N →
    (B.card : ℝ) ^ 2 ≤ N → ∀ R : ℕ,
    ∑ b ∈ B, ∑ b' ∈ B, ∑ q ∈ (Icc 1 R).filter (fun q : ℕ => (q : ℝ) < B.card),
      (q : ℝ) ^ ((1 : ℝ) / 12 - 1) * ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) ≤
      C * (B.card : ℝ) ^ ((7 : ℝ) / 6) := by
  obtain ⟨C0, hC0, hq⟩ := qsum_ramC_le
  obtain ⟨C2, hC2, hsp⟩ := spec_dX_le
  refine ⟨8 * C0 * (1 + C2), by positivity, fun N hN B hB hBN R => ?_⟩
  rcases Nat.eq_zero_or_pos B.card with h0 | hB1
  · rw [card_eq_zero.mp h0]; simp only [sum_empty]; positivity
  set X : ℝ := (B.card : ℝ) with hXdef
  have hX1 : 1 ≤ X := by rw [hXdef]; exact_mod_cast hB1
  have hX0 : 0 < X := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set S := (Icc 1 R).filter (fun q : ℕ => (q : ℝ) < B.card) with hSdef
  have hS : ∀ q ∈ S, 0 < q := fun q hq => (mem_Icc.mp (mem_filter.mp hq).1).1
  have hSsub : S ⊆ Icc 1 B.card := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    have : q < B.card := by exact_mod_cast h2
    exact mem_Icc.mpr ⟨(mem_Icc.mp h1).1, this.le⟩
  have hw : ∀ q : ℕ, (0 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 12 - 1) := fun q => rpow_nonneg (Nat.cast_nonneg _) _
  have hinner : ∀ t, ∑ q ∈ S, (q : ℝ) ^ ((1 : ℝ) / 12 - 1) * |ramC q t| ≤
      C0 * X ^ ((1 : ℝ) / 10) * dX B.card t := fun t =>
    (sum_le_sum_of_subset_of_nonneg hSsub fun q _ _ => mul_nonneg (hw q) (abs_nonneg _)).trans (hq _ t)
  have hsplit : ∑ t ∈ range N, specB B N t * dX B.card t ≤
      specB B N 0 * dX B.card 0 + ∑ t ∈ Icc 1 N, specB B N t * dX B.card t := by
    have hsub : range N ⊆ insert 0 (Icc 1 N) := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with h | h
      · simp [h]
      · exact mem_insert_of_mem (mem_Icc.mpr ⟨h, (mem_range.mp ht).le⟩)
    refine (sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
      mul_nonneg (specB_nonneg B N t) (Nat.cast_nonneg _)).trans ?_
    rw [sum_insert (by simp)]
  have h0 : specB B N 0 * dX B.card 0 = X ^ 2 * X := by rw [specB_zero, dX_zero]
  have hT : ∑ t ∈ range N, specB B N t * dX B.card t ≤ X ^ 2 * X + C2 * N * X ^ ((26 : ℝ) / 25 + 1 / 100) := by
    rw [← h0]; exact hsplit.trans (add_le_add_right (hsp N hN B hB hB1) _)
  have hA : X ^ ((1 : ℝ) / 10) * (X ^ 2 * X) / N ≤ X ^ ((7 : ℝ) / 6) := by
    rw [div_le_iff₀ hN0]
    calc X ^ ((1 : ℝ) / 10) * (X ^ 2 * X) = X ^ ((1 : ℝ) / 10) * X * X ^ 2 := by ring
      _ ≤ X ^ ((1 : ℝ) / 10) * X * N := mul_le_mul_of_nonneg_left hBN (by positivity)
      _ ≤ X ^ ((7 : ℝ) / 6) * N := by
        apply mul_le_mul_of_nonneg_right _ hN0.le
        rw [← rpow_add_one hX0.ne']
        exact rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hB' : X ^ ((1 : ℝ) / 10) * X ^ ((26 : ℝ) / 25 + 1 / 100) ≤ X ^ ((7 : ℝ) / 6) := by
    rw [← rpow_add hX0]; exact rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  calc _ ≤ (8 / (N : ℝ)) * ∑ t ∈ range N, specB B N t * ∑ q ∈ S, (q : ℝ) ^ ((1 : ℝ) / 12 - 1) * |ramC q t| :=
        count_sum_t hN B S hS _ hw
    _ ≤ (8 / (N : ℝ)) * ∑ t ∈ range N, specB B N t * (C0 * X ^ ((1 : ℝ) / 10) * dX B.card t) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hinner t) (specB_nonneg B N t)
    _ = (8 / (N : ℝ)) * (C0 * X ^ ((1 : ℝ) / 10)) * ∑ t ∈ range N, specB B N t * dX B.card t := by
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun t _ => ?_; ring
    _ ≤ (8 / (N : ℝ)) * (C0 * X ^ ((1 : ℝ) / 10)) * (X ^ 2 * X + C2 * N * X ^ ((26 : ℝ) / 25 + 1 / 100)) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = 8 * C0 * (X ^ ((1 : ℝ) / 10) * (X ^ 2 * X) / N +
          C2 * (X ^ ((1 : ℝ) / 10) * X ^ ((26 : ℝ) / 25 + 1 / 100))) := by
        field_simp
    _ ≤ 8 * C0 * (X ^ ((7 : ℝ) / 6) + C2 * X ^ ((7 : ℝ) / 6)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add hA (mul_le_mul_of_nonneg_left hB' hC2.le)
    _ = 8 * C0 * (1 + C2) * X ^ ((7 : ℝ) / 6) := by ring

/-- The size condition of `GTSmallQ` forces `|B|² ≤ N` once `N` is large. -/
theorem smallQ_size : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ x : ℝ, 0 ≤ x →
    x ≤ ((⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ : ℝ) * (tauMax N : ℝ) ^ 2) ^ 6 → x ^ 2 ≤ N := by
  obtain ⟨C, hC0, hτ⟩ := tauMax_le_rpow (δ := (1 : ℝ) / 240) (by norm_num)
  refine ⟨⌈C ^ 80⌉₊ + 1, fun N hN x hx0 hx => ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNC : C ^ 80 ≤ (N : ℝ) := by
    have h1 : C ^ 80 ≤ (⌈C ^ 80⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈C ^ 80⌉₊ : ℝ) ≤ N := by exact_mod_cast (Nat.le_add_right _ 1).trans hN
    linarith
  have hfl : (⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) :=
    Nat.floor_le (rpow_nonneg hNr.le _)
  have htau2 : (tauMax N : ℝ) ^ 2 ≤ C ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 120) := by
    calc (tauMax N : ℝ) ^ 2 ≤ (C * (N : ℝ) ^ ((1 : ℝ) / 240)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ N) 2
      _ = C ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 120) := by
          rw [mul_pow, ← rpow_natCast ((N : ℝ) ^ _), ← rpow_mul hNr.le]; norm_num
  have hbase : (⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ : ℝ) * (tauMax N : ℝ) ^ 2 ≤ C ^ 2 * (N : ℝ) ^ ((7 : ℝ) / 120) := by
    calc _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) * (C ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 120)) :=
          mul_le_mul hfl htau2 (by positivity) (by positivity)
      _ = C ^ 2 * ((N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 120)) := by ring
      _ = C ^ 2 * (N : ℝ) ^ ((7 : ℝ) / 120) := by rw [← rpow_add hNr]; norm_num
  have hx2 : x ^ 2 ≤ C ^ 24 * (N : ℝ) ^ ((7 : ℝ) / 10) := by
    calc x ^ 2 ≤ ((C ^ 2 * (N : ℝ) ^ ((7 : ℝ) / 120)) ^ 6) ^ 2 := by
          apply pow_le_pow_left₀ hx0
          exact hx.trans (pow_le_pow_left₀ (by positivity) hbase 6)
      _ = C ^ 24 * ((N : ℝ) ^ ((7 : ℝ) / 120)) ^ (12 : ℕ) := by ring
      _ = C ^ 24 * (N : ℝ) ^ ((7 : ℝ) / 10) := by
          rw [← rpow_natCast ((N : ℝ) ^ _), ← rpow_mul hNr.le]; norm_num
  have hC24 : C ^ 24 ≤ (N : ℝ) ^ ((3 : ℝ) / 10) := by
    calc C ^ 24 = (C ^ 80) ^ ((3 : ℝ) / 10) := by
          rw [← rpow_natCast C 80, ← rpow_mul hC0.le, ← rpow_natCast C 24]; norm_num
      _ ≤ (N : ℝ) ^ ((3 : ℝ) / 10) := rpow_le_rpow (by positivity) hNC (by norm_num)
  calc x ^ 2 ≤ C ^ 24 * (N : ℝ) ^ ((7 : ℝ) / 10) := hx2
    _ ≤ (N : ℝ) ^ ((3 : ℝ) / 10) * (N : ℝ) ^ ((7 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right hC24 (by positivity)
    _ = N := by rw [← rpow_add hNr]; norm_num

/-- **`GTSmallQ` holds.** Green–Tao's small-`q` count (4.5)–(4.6), by the elementary route. -/
theorem gtSmallQ : GTSmallQ := by
  obtain ⟨C, hC0, hcore⟩ := smallQ_core
  obtain ⟨N₀, hsize⟩ := smallQ_size
  refine ⟨C, max N₀ 1, fun N hN B hB hcard => ?_⟩
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hN)
  exact hcore N hN0 B hB (hsize N (le_of_max_le_left hN) _ (Nat.cast_nonneg _) hcard) _

/-- **The main theorem with the improved constant rests on Lemma P's minor arcs alone.** -/
theorem targetR_of_minor (hmin : LemmaPMinor) : MainTheorem gammaR :=
  targetR_of_smallQ_minor gtSmallQ hmin

/-- Green–Tao (4.2), small-set form, proved. -/
theorem gtProp42small : GTProp42small := gtProp42small_of_smallQ gtSmallQ

/-- Green–Tao Proposition 4.2 (4.8) at `p = 3`, `R = ⌊N^{1/20}⌋`, proved. -/
theorem gtProp42 : GTProp42 :=
  gtProp42_of_47 (gtProp47_of_41 (gtProp41_of_42set (gtProp42set_of_small gtProp42small)))

/-- The Selberg-majorant restriction estimate, proved. -/
theorem restrictionSel : RestrictionSel := restrictionSel_of_GT gtProp42

/-- **(R), the restriction estimate for primes, proved** (no hypotheses). -/
theorem restrictionR : RestrictionR := restrictionR_of_Sel restrictionSel

/-- The main theorem with `γ_R` now rests on Lemma P alone. -/
theorem targetR_of_lemmaP (hLP : LemmaP) : MainTheorem gammaR := targetR_of_Sel restrictionSel hLP

end RamseyGoldbach
