/-
Green–Tao (4.2), the large-set case: Parseval on `[1, N]` and the pointwise bound `β_R(n) ≤ R τ(n)²`
reduce (4.2) to sets `B` with `|B| ≤ (R · max_{n ≤ N} τ(n)²)⁶`, as at the start of their proof of (4.2).
-/
module

public import RamseyGoldbach.SelbergDyadic

@[expose] public section

namespace RamseyGoldbach

open Finset Real

theorem eAdd_natmul (n : ℕ) (x : ℝ) : eAdd (n * x) = eAdd x ^ n := by
  induction n with
  | zero => simp [eAdd]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, eAdd_add, ih, pow_succ]

/-- Orthogonality on `[1, N]`. -/
theorem sum_eAdd_Icc {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∑ n ∈ Icc 1 N, eAdd ((k : ℝ) * n / N) = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set z := eAdd ((k : ℝ) / N) with hzdef
  have hz : ∀ n ∈ Icc 1 N, eAdd ((k : ℝ) * n / N) = z ^ n := fun n _ => by
    rw [hzdef, ← eAdd_natmul]; congr 1; ring
  rw [sum_congr rfl hz]
  have hzN : z ^ N = 1 := by
    rw [hzdef, ← eAdd_natmul, show (N : ℝ) * ((k : ℝ) / N) = ((k : ℤ) : ℝ) by field_simp]
    exact eAdd_int k
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have h1 : z = 1 := by
      rw [hzdef, show (((N : ℤ) * m : ℤ) : ℝ) / N = ((m : ℤ) : ℝ) by push_cast; field_simp]
      exact eAdd_int m
    rw [h1]; simp
  · have hz1 : z ≠ 1 := by
      intro h
      apply hd
      rw [hzdef, eAdd] at h
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
      refine ⟨m, ?_⟩
      have h2 : (2 * (π : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
      have h3 : (((k : ℝ) / N : ℝ) : ℂ) = m := by
        apply mul_left_cancel₀ h2; rw [hm]; ring
      have h4 : ((k : ℝ) : ℂ) = (N : ℂ) * m := by
        rw [← h3]; push_cast; field_simp
      exact_mod_cast h4
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp_rw [pow_add, pow_one]
    rw [← mul_sum, geom_sum_eq hz1, hzN, sub_self, zero_div, mul_zero]

theorem int_dvd_sub_iff {N b b' : ℕ} (hb : b < N) (hb' : b' < N) :
    (N : ℤ) ∣ ((b : ℤ) - b') ↔ b = b' := by
  constructor
  · intro h
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
  · rintro rfl; simp

/-- **Parseval** on `[1, N]`: `∑_{n ≤ N} |∑_{b < N} f(b) e(bn/N)|² = N ∑_{b < N} |f(b)|²`. -/
theorem sum_norm_trN_sq {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, ‖trN N f n‖ ^ 2 = N * ∑ b ∈ range N, ‖f b‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hT : ∀ n ∈ Icc 1 N, ((‖trN N f n‖ ^ 2 : ℝ) : ℂ) = ∑ b ∈ range N, ∑ b' ∈ range N,
      f b * (starRingEnd ℂ) (f b') * eAdd ((((b : ℤ) - b' : ℤ) : ℝ) * n / N) := by
    intro n _
    rw [Complex.ofReal_pow, ← Complex.mul_conj', trN, map_sum, sum_mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
    rw [map_mul, conj_eAdd, mul_mul_mul_comm, ← eAdd_add]
    congr 2; push_cast; ring
  rw [Complex.ofReal_sum, sum_congr rfl hT, sum_comm]
  have hin : ∀ b ∈ range N, ∑ n ∈ Icc 1 N, ∑ b' ∈ range N,
      f b * (starRingEnd ℂ) (f b') * eAdd ((((b : ℤ) - b' : ℤ) : ℝ) * n / N) =
      f b * (starRingEnd ℂ) (f b) * N := by
    intro b hb
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_eq_single_of_mem b hb]
    · rw [sum_eAdd_Icc hN, ite_eq_left (by simp)]
    · intro b' hb' hne
      rw [sum_eAdd_Icc hN, ite_eq_right, mul_zero]
      rw [int_dvd_sub_iff (mem_range.mp hb) (mem_range.mp hb')]
      exact fun h => hne h.symm
  rw [sum_congr rfl hin]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Complex.mul_conj']; ring

/-- With `β ≤ L` on `[1, N]`: `Q(f) ≤ L ∑_{b<N} |f(b)|²`. -/
theorem qfN_le_of_le {N : ℕ} (hN : 0 < N) {β : ℕ → ℝ} {L : ℝ} (hL : ∀ n ∈ Icc 1 N, β n ≤ L) (f : ℕ → ℂ) :
    qfN N β f ≤ L * ∑ b ∈ range N, ‖f b‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold qfN
  calc (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, ‖trN N f n‖ ^ 2 * β n
      ≤ (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, ‖trN N f n‖ ^ 2 * L := by
        gcongr with n hn; exact hL n hn
    _ = L * ∑ b ∈ range N, ‖f b‖ ^ 2 := by
        rw [← sum_mul, sum_norm_trN_sq hN]; field_simp

theorem sum_sq_le_card {N : ℕ} {f : ℕ → ℂ} (hf : ∀ b, ‖f b‖ ≤ 1) :
    ∑ b ∈ range N, ‖f b‖ ^ 2 ≤ (((range N).filter (fun b => f b ≠ 0)).card : ℝ) := by
  rw [← sum_filter_ne_zero]
  calc ∑ b ∈ (range N).filter (fun b => ‖f b‖ ^ 2 ≠ 0), ‖f b‖ ^ 2
      ≤ ∑ b ∈ (range N).filter (fun b => ‖f b‖ ^ 2 ≠ 0), (1 : ℝ) :=
        sum_le_sum fun b _ => by
          have := hf b; have h0 := norm_nonneg (f b); nlinarith
    _ = (((range N).filter (fun b => f b ≠ 0)).card : ℝ) := by
        rw [sum_const, nsmul_one]; congr 2
        ext b; simp

/-- `T_N = max_{n ≤ N} τ(n)`. -/
noncomputable def tauMax (N : ℕ) : ℕ := (Icc 1 N).sup fun n => n.divisors.card

/-- **Green–Tao (4.2) for small sets**: (4.2) at `ε = 1/6`, only for `f` whose support has size at most
`(R T_N²)⁶`, where `R = ⌊N^{1/20}⌋` and `T_N = max_{n ≤ N} τ(n)`. -/
def GTProp42small : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ f : ℕ → ℂ, (∀ b, ‖f b‖ ≤ 1) →
    (((range N).filter (fun b => f b ≠ 0)).card : ℝ) ≤
      ((⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ : ℝ) * (tauMax N : ℝ) ^ 2) ^ 6 →
    qfN N (selBeta ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊) f ≤
      C * (((range N).filter (fun b => f b ≠ 0)).card : ℝ) ^ ((7 : ℝ) / 6)

/-- The large-set case (Parseval): `GTProp42small → GTProp42set`. -/
theorem gtProp42set_of_small (h : GTProp42small) : GTProp42set := by
  obtain ⟨C, N₀, hC⟩ := h
  refine ⟨max C 1, max N₀ 1, fun N hN f hf => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  set R := ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊
  set s := (((range N).filter (fun b => f b ≠ 0)).card : ℝ) with hs
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hs7 : 0 ≤ s ^ ((7 : ℝ) / 6) := Real.rpow_nonneg hs0 _
  by_cases hsmall : s ≤ ((R : ℝ) * (tauMax N : ℝ) ^ 2) ^ 6
  · exact (hC N (le_of_max_le_left hN) f hf hsmall).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hs7)
  · push Not at hsmall
    set L := (R : ℝ) * (tauMax N : ℝ) ^ 2 with hLdef
    have hR := (rpow20_facts hN1).1
    have hL : ∀ n ∈ Icc 1 N, selBeta R n ≤ L := by
      intro n hn
      refine (selBeta_le hR n).trans ?_
      rw [hLdef]
      gcongr
      exact_mod_cast le_sup (f := fun n => n.divisors.card) hn
    have hL0 : 0 ≤ L := by positivity
    have hLs : L ≤ s ^ ((1 : ℝ) / 6) := by
      have h1 : (L ^ 6) ^ ((1 : ℝ) / 6) = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) hsmall.le (by norm_num)
    have hs76 : s ^ ((7 : ℝ) / 6) = s ^ ((1 : ℝ) / 6) * s := by
      rw [show (7 : ℝ) / 6 = 1 / 6 + 1 by norm_num, Real.rpow_add' hs0 (by norm_num), Real.rpow_one]
    calc qfN N (selBeta R) f ≤ L * ∑ b ∈ range N, ‖f b‖ ^ 2 := qfN_le_of_le (by omega) hL f
      _ ≤ s ^ ((1 : ℝ) / 6) * s := mul_le_mul hLs (sum_sq_le_card hf)
          (sum_nonneg fun _ _ => sq_nonneg _) (Real.rpow_nonneg hs0 _)
      _ = 1 * s ^ ((7 : ℝ) / 6) := by rw [hs76, one_mul]
      _ ≤ max C 1 * s ^ ((7 : ℝ) / 6) := mul_le_mul_of_nonneg_right (le_max_right _ _) hs7

/-- The theorem from Green–Tao's (4.2) for small sets and the minor-arc part of Lemma P. -/
theorem targetR_of_GT42small_minor (hGT : GTProp42small) (hmin : LemmaPMinor) : MainTheorem gammaR :=
  targetR_of_GT42set_minor (gtProp42set_of_small hGT) hmin

end RamseyGoldbach
