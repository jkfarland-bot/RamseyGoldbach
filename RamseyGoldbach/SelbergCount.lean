/-
Assembly: Green–Tao's (4.2) for small sets follows from the small-`q` count (4.5), a purely combinatorial
statement about fractions near the differences `(b − b')/N`, `b, b' ∈ B`.
-/
module

public import RamseyGoldbach.SelbergCutoff

@[expose] public section

namespace RamseyGoldbach

open Finset Real

open Classical in
/-- **Green–Tao (4.5)**, the small-`q` count, at weight `q^{−11/12}` and exponent `7/6`, for the sets of
`GTProp42small`: for `B ⊆ [0, N)` with `|B| ≤ (R T_N²)⁶`, `R = ⌊N^{1/20}⌋`,
`∑_{b, b' ∈ B} ∑_{q ≤ R², q < |B|} q^{−11/12} #{a ∈ (ℤ/q)^* : ‖(b − b')/N + a/q‖ ≤ 1/(6N)} ≤ C |B|^{7/6}`. -/
def GTSmallQ : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ B : Finset ℕ, B ⊆ range N →
    (B.card : ℝ) ≤ ((⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ : ℝ) * (tauMax N : ℝ) ^ 2) ^ 6 →
    ∑ b ∈ B, ∑ b' ∈ B, ∑ q ∈ (Icc 1 (⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ ^ 2)).filter (fun q : ℕ => (q : ℝ) < B.card),
      (q : ℝ) ^ ((1 : ℝ) / 12 - 1) * ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) ≤
      C * (B.card : ℝ) ^ ((7 : ℝ) / 6)

/-- `2R⁴ < N` for `R = ⌊N^{1/20}⌋`, `N ≥ 3`. -/
theorem two_R4_lt {N : ℕ} (hN : 3 ≤ N) : 2 * ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ ^ 4 < N := by
  set R := ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊
  have h20 : R ^ 20 ≤ N := by
    have h1 : (R : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := Nat.floor_le (by positivity)
    have h2 : (R : ℝ) ^ 20 ≤ ((N : ℝ) ^ ((1 : ℝ) / 20)) ^ 20 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 20
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 20)), ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
    norm_num at h2
    exact_mod_cast h2
  by_contra h
  push Not at h
  have h5 : N ^ 5 ≤ (2 * R ^ 4) ^ 5 := Nat.pow_le_pow_left h 5
  have h6 : (2 * R ^ 4) ^ 5 = 32 * R ^ 20 := by ring
  rw [h6] at h5
  have : N ^ 5 ≤ 32 * N := h5.trans (by omega)
  have h81 : 81 * N ≤ N ^ 5 := by
    have : 3 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
    calc 81 * N = 3 ^ 4 * N := by norm_num
      _ ≤ N ^ 4 * N := Nat.mul_le_mul_right _ this
      _ = N ^ 5 := by ring
  omega

open Classical in
/-- **(4.5) ⇒ (4.2) for small sets**: cutoff (`qfN_le_count`), large `q` (`large_q_part`), small `q`
(`GTSmallQ`). -/
theorem gtProp42small_of_smallQ (h : GTSmallQ) : GTProp42small := by
  obtain ⟨C, N₀, hC⟩ := h
  obtain ⟨Cw, hCw0, hCw⟩ := abs_selW_le_rpow (δ := 1 / 12) (by norm_num)
  set C' := max C 0
  refine ⟨24 * (Cw * C' + Cw), max N₀ 3, fun N hN f hf hsmall => ?_⟩
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  have hN0 : 0 < N := by omega
  set R := ⌊(N : ℝ) ^ ((1 : ℝ) / 20)⌋₊ with hRdef
  have hR : 1 ≤ R := (rpow20_facts (by omega)).1
  set B := (range N).filter (fun b => f b ≠ 0) with hB
  set s := (B.card : ℝ) with hs
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  -- cutoff with `K = (R²)!`
  have hcut := qfN_le_count (K := (R ^ 2).factorial) hN0 hR (Nat.factorial_pos _)
    (fun q hq => Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2) f
  set ind : ℕ → ℕ → ℕ → ℝ := fun b b' q => ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) with hind
  have hind0 : ∀ b b' q, 0 ≤ ind b b' q := fun b b' q => sum_nonneg fun a _ => by split_ifs <;> norm_num
  have hw0 : ∀ q, 0 ≤ |selW R q| := fun q => abs_nonneg _
  have hfz : ∀ b ∈ range N, b ∉ B → ‖f b‖ = 0 := by
    intro b hb hnot
    have : f b = 0 := by
      by_contra hne; exact hnot (mem_filter.mpr ⟨hb, hne⟩)
    rw [this, norm_zero]
  rcases eq_or_lt_of_le hs0 with hs00 | hspos
  · -- `B = ∅`: `f = 0` on `[0, N)`
    have hB0 : B = ∅ := by
      rw [← card_eq_zero]
      have : (B.card : ℝ) = 0 := by rw [← hs]; exact hs00.symm
      exact_mod_cast this
    have hcount : ∀ b ∈ range N, ‖f b‖ = 0 := fun b hb => hfz b hb (by rw [hB0]; simp)
    refine hcut.trans ?_
    rw [← hs00, Real.zero_rpow (by norm_num), mul_zero]
    apply le_of_eq
    rw [mul_eq_zero]; right
    exact sum_eq_zero fun b hb => sum_eq_zero fun b' _ => by rw [hcount b hb, zero_mul, zero_mul]
  -- split the `q`-sum at `|B|`
  have hsplit : ∀ b b', ∑ q ∈ Icc 1 (R ^ 2), |selW R q| * ind b b' q =
      ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => (q : ℝ) < s), |selW R q| * ind b b' q +
      ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => s ≤ (q : ℝ)), |selW R q| * ind b b' q := by
    intro b b'
    rw [← sum_filter_add_sum_filter_not (Icc 1 (R ^ 2)) (fun q : ℕ => (q : ℝ) < s)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext q; simp only [mem_filter, not_lt]
  -- large `q`
  have hlarge := large_q_part (two_R4_lt hN3) f (X := s) (C := Cw) (δ := 1 / 12)
    (by have : (1 : ℝ) ≤ s := by
          have : 1 ≤ B.card := Nat.one_le_iff_ne_zero.mpr (by
            intro h0; rw [hs, h0, Nat.cast_zero] at hspos; exact lt_irrefl _ hspos)
          rw [hs]; exact_mod_cast this
        exact this) (by norm_num) hCw0.le (fun q hq => hCw R q hR hq)
  have hs1 : (1 : ℝ) ≤ s := by
    have : 1 ≤ B.card := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [hs, h0, Nat.cast_zero] at hspos; exact lt_irrefl _ hspos)
    rw [hs]; exact_mod_cast this
  have hsumf : (∑ b ∈ range N, ‖f b‖) ≤ s := by
    rw [← sum_filter_add_sum_filter_not (range N) (fun b => f b ≠ 0)]
    have h2 : ∑ b ∈ (range N).filter (fun b => ¬ f b ≠ 0), ‖f b‖ = 0 :=
      sum_eq_zero fun b hb => by
        have := (mem_filter.mp hb).2; push Not at this; rw [this, norm_zero]
    rw [h2, add_zero]
    calc ∑ b ∈ B, ‖f b‖ ≤ ∑ b ∈ B, (1 : ℝ) := sum_le_sum fun b _ => hf b
      _ = s := by rw [sum_const, nsmul_one]
  have hlarge' : ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ *
      ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => s ≤ (q : ℝ)), |selW R q| * ind b b' q ≤
      Cw * s ^ ((7 : ℝ) / 6) := by
    refine hlarge.trans ?_
    have h1 : (∑ b ∈ range N, ‖f b‖) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hsumf 2
    have h2 : s ^ ((1 : ℝ) / 12 - 1) * s ^ 2 ≤ s ^ ((7 : ℝ) / 6) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hspos]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
    calc Cw * s ^ ((1 : ℝ) / 12 - 1) * (∑ b ∈ range N, ‖f b‖) ^ 2
        ≤ Cw * s ^ ((1 : ℝ) / 12 - 1) * s ^ 2 := by gcongr
      _ ≤ Cw * s ^ ((7 : ℝ) / 6) := by rw [mul_assoc]; gcongr
  -- small `q`
  have hsmallq : ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ *
      ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => (q : ℝ) < s), |selW R q| * ind b b' q ≤
      Cw * (C' * s ^ ((7 : ℝ) / 6)) := by
    have hrestrict : ∀ g : ℕ → ℕ → ℝ, ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ * g b b' =
        ∑ b ∈ B, ∑ b' ∈ B, ‖f b‖ * ‖f b'‖ * g b b' := by
      intro g
      rw [← sum_subset (filter_subset _ _) (fun b hb hnot => by
        exact sum_eq_zero fun b' _ => by rw [hfz b hb hnot, zero_mul, zero_mul])]
      refine sum_congr rfl fun b _ => ?_
      exact (sum_subset (filter_subset _ _) (fun b' hb' hnot => by
        rw [hfz b' hb' hnot, mul_zero, zero_mul])).symm
    rw [hrestrict]
    have hbound := hC N (le_of_max_le_left hN) B (filter_subset _ _) hsmall
    calc ∑ b ∈ B, ∑ b' ∈ B, ‖f b‖ * ‖f b'‖ *
          ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => (q : ℝ) < s), |selW R q| * ind b b' q
        ≤ ∑ b ∈ B, ∑ b' ∈ B, Cw * ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => (q : ℝ) < s),
            (q : ℝ) ^ ((1 : ℝ) / 12 - 1) * ind b b' q := by
          refine sum_le_sum fun b _ => sum_le_sum fun b' _ => ?_
          have hff : ‖f b‖ * ‖f b'‖ ≤ 1 := by
            have := hf b; have := hf b'
            nlinarith [norm_nonneg (f b), norm_nonneg (f b')]
          rw [mul_sum, mul_sum]
          refine sum_le_sum fun q hq => ?_
          have hq1 := (mem_Icc.mp (mem_filter.mp hq).1).1
          have hwq := hCw R q hR hq1
          have hX : 0 ≤ |selW R q| * ind b b' q := mul_nonneg (hw0 q) (hind0 b b' q)
          calc ‖f b‖ * ‖f b'‖ * (|selW R q| * ind b b' q) ≤ 1 * (|selW R q| * ind b b' q) :=
                mul_le_mul_of_nonneg_right hff hX
            _ ≤ Cw * ((q : ℝ) ^ ((1 : ℝ) / 12 - 1) * ind b b' q) := by
                rw [one_mul, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right hwq (hind0 b b' q)
      _ = Cw * ∑ b ∈ B, ∑ b' ∈ B, ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => (q : ℝ) < s),
            (q : ℝ) ^ ((1 : ℝ) / 12 - 1) * ind b b' q := by
          rw [mul_sum]; refine sum_congr rfl fun b _ => ?_; rw [mul_sum]
      _ ≤ Cw * (C' * s ^ ((7 : ℝ) / 6)) := by
          gcongr
          exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs0 _))
  -- assemble
  refine hcut.trans ?_
  have hsum : ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ * ∑ q ∈ Icc 1 (R ^ 2), |selW R q| * ind b b' q ≤
      Cw * (C' * s ^ ((7 : ℝ) / 6)) + Cw * s ^ ((7 : ℝ) / 6) := by
    calc _ = ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ *
            ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => (q : ℝ) < s), |selW R q| * ind b b' q +
          ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ *
            ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => s ≤ (q : ℝ)), |selW R q| * ind b b' q := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun b _ => ?_
          rw [← sum_add_distrib]; refine sum_congr rfl fun b' _ => ?_
          rw [hsplit, mul_add]
      _ ≤ _ := add_le_add hsmallq hlarge'
  calc 24 * ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ * ∑ q ∈ Icc 1 (R ^ 2), |selW R q| * ind b b' q
      ≤ 24 * (Cw * (C' * s ^ ((7 : ℝ) / 6)) + Cw * s ^ ((7 : ℝ) / 6)) := by gcongr
    _ = 24 * (Cw * C' + Cw) * s ^ ((7 : ℝ) / 6) := by ring

/-- **The theorem from the small-`q` count (4.5) and the minor-arc part of Lemma P.** -/
theorem targetR_of_smallQ_minor (hq : GTSmallQ) (hmin : LemmaPMinor) : MainTheorem gammaR :=
  targetR_of_GT42small_minor (gtProp42small_of_smallQ hq) hmin

/-- `|c_q(n)| ≤ τ(q) · gcd(q, n)` for `q ≥ 1` (step (ii) of the route to `GTSmallQ`). -/
theorem abs_ramC_le {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    |ramC q n| ≤ (q.divisors.card : ℝ) * Nat.gcd q n := by
  unfold ramC
  have hg : 1 ≤ Nat.gcd q n := Nat.gcd_pos_of_pos_left n hq
  calc |∑ e ∈ q.divisors.filter (· ∣ n), (ArithmeticFunction.moebius (q / e) : ℝ) * e|
      ≤ ∑ e ∈ q.divisors.filter (· ∣ n), |(ArithmeticFunction.moebius (q / e) : ℝ) * e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ q.divisors.filter (· ∣ n), (Nat.gcd q n : ℝ) := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨he1, hen⟩ := mem_filter.mp he
        have heq : e ∣ q := Nat.dvd_of_mem_divisors he1
        rw [abs_mul, Nat.abs_cast]
        have hmu : |(ArithmeticFunction.moebius (q / e) : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := q / e)
          exact_mod_cast this
        have hle : (e : ℝ) ≤ Nat.gcd q n := by
          exact_mod_cast Nat.le_of_dvd hg (Nat.dvd_gcd heq hen)
        calc |(ArithmeticFunction.moebius (q / e) : ℝ)| * e ≤ 1 * e :=
              mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
          _ ≤ Nat.gcd q n := by rw [one_mul]; exact hle
    _ ≤ (q.divisors.card : ℝ) * Nat.gcd q n := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact filter_subset _ _

theorem fej_int_shift (K : ℕ) (x : ℝ) (m : ℤ) : fej K (x - m) = fej K x := by
  have h : ∀ j : ℕ, eAdd ((j : ℝ) * (x - m)) = eAdd ((j : ℝ) * x) := fun j => by
    rw [show (j : ℝ) * (x - m) = j * x + ((-(j * m) : ℤ) : ℝ) by push_cast; ring, eAdd_add, eAdd_int, mul_one]
  simp only [fej, h]

open Classical in
/-- `1[‖θ‖ ≤ 1/(6N)] ≤ (4/N) F_N(θ)`. -/
theorem ind_le_fej {N : ℕ} (hN : 0 < N) (θ : ℝ) :
    (if ∃ m : ℤ, |θ - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) ≤ (4 / N) * fej N θ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    rw [← fej_int_shift N θ m]
    have := fej_ge (K := N) (x := θ - m) (by
      calc (N : ℝ) * |θ - m| ≤ N * (1 / (6 * N)) := mul_le_mul_of_nonneg_left hm hN0.le
        _ = 1 / 6 := by field_simp)
    rw [div_mul_eq_mul_div, le_div_iff₀ hN0]; linarith
  · exact mul_nonneg (by positivity) (fej_nonneg _ _)

/-- `∑_{a ∈ (ℤ/q)^*} e((j − j') a / q) = c_q(|j − j'|)`. -/
theorem sum_cop_eAdd {q : ℕ} (hq : 0 < q) (j j' : ℕ) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), eAdd (((j : ℝ) - j') * a / q) =
      ((ramC q (Int.natAbs ((j : ℤ) - j')) : ℝ) : ℂ) := by
  rcases le_total j' j with h | h
  · have hn : Int.natAbs ((j : ℤ) - j') = j - j' := by omega
    rw [hn, ramC_eq_sum_eAdd hq]
    refine sum_congr rfl fun a _ => ?_
    congr 1; rw [Nat.cast_sub h]; ring
  · have hn : Int.natAbs ((j : ℤ) - j') = j' - j := by omega
    rw [hn]
    have hreal : (starRingEnd ℂ) ((ramC q (j' - j) : ℝ) : ℂ) = ((ramC q (j' - j) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [← hreal, ramC_eq_sum_eAdd hq, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [conj_eAdd]; congr 1; rw [Nat.cast_sub h]; ring

/-- `∑_{b, b' ∈ B} e(d (b − b')/N) = |∑_{b ∈ B} e(d b / N)|²`. -/
theorem sum_pairs_eAdd (B : Finset ℕ) (N : ℕ) (d : ℝ) :
    ∑ b ∈ B, ∑ b' ∈ B, eAdd (d * ((b : ℝ) - b') / N) =
      ((‖∑ b ∈ B, eAdd (d * b / N)‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  rw [conj_eAdd, ← eAdd_add]; congr 1; ring

theorem sum_swap5 {M : Type*} [AddCommMonoid M] (B A J : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → M) :
    ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ A, ∑ j ∈ J, ∑ j' ∈ J, F b b' a j j' =
      ∑ j ∈ J, ∑ j' ∈ J, ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ A, F b b' a j j' := by
  calc _ = ∑ b ∈ B, ∑ b' ∈ B, ∑ j ∈ J, ∑ j' ∈ J, ∑ a ∈ A, F b b' a j j' :=
        sum_congr rfl fun b _ => sum_congr rfl fun b' _ =>
          sum_comm.trans (sum_congr rfl fun j _ => sum_comm)
    _ = ∑ b ∈ B, ∑ j ∈ J, ∑ j' ∈ J, ∑ b' ∈ B, ∑ a ∈ A, F b b' a j j' :=
        sum_congr rfl fun b _ => sum_comm.trans (sum_congr rfl fun j _ => sum_comm)
    _ = _ := sum_comm.trans (sum_congr rfl fun j _ => sum_comm)

/-- The Fejér identity behind step (i). -/
theorem sum_fej_eq {N q : ℕ} (hq : 0 < q) (B : Finset ℕ) :
    ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      fej N (((b : ℝ) - b') / N + a / q) =
      (1 / (N : ℝ)) * ∑ j ∈ range N, ∑ j' ∈ range N,
        ‖∑ b ∈ B, eAdd (((j : ℝ) - j') * b / N)‖ ^ 2 * ramC q (Int.natAbs ((j : ℤ) - j')) := by
  apply Complex.ofReal_injective
  set A := (range q).filter (fun a => Nat.Coprime a q)
  calc ((∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ A, fej N (((b : ℝ) - b') / N + a / q) : ℝ) : ℂ)
      = ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ A, (1 / (N : ℂ)) * ∑ j ∈ range N, ∑ j' ∈ range N,
          eAdd (((j : ℝ) - j') * ((b : ℝ) - b') / N) * eAdd (((j : ℝ) - j') * a / q) := by
        push_cast
        refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => sum_congr rfl fun a _ => ?_
        rw [fej_expand]
        congr 1
        refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
        rw [← eAdd_add]; congr 1; ring
    _ = (1 / (N : ℂ)) * ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ A, ∑ j ∈ range N, ∑ j' ∈ range N,
          eAdd (((j : ℝ) - j') * ((b : ℝ) - b') / N) * eAdd (((j : ℝ) - j') * a / q) := by
        simp only [mul_sum]
    _ = (1 / (N : ℂ)) * ∑ j ∈ range N, ∑ j' ∈ range N, ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ A,
          eAdd (((j : ℝ) - j') * ((b : ℝ) - b') / N) * eAdd (((j : ℝ) - j') * a / q) := by
        rw [sum_swap5]
    _ = (1 / (N : ℂ)) * ∑ j ∈ range N, ∑ j' ∈ range N,
          (∑ b ∈ B, ∑ b' ∈ B, eAdd (((j : ℝ) - j') * ((b : ℝ) - b') / N)) *
            (∑ a ∈ A, eAdd (((j : ℝ) - j') * a / q)) := by
        congr 1
        refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun b' _ => ?_
        rw [mul_sum]
    _ = (1 / (N : ℂ)) * ∑ j ∈ range N, ∑ j' ∈ range N,
          ((‖∑ b ∈ B, eAdd (((j : ℝ) - j') * b / N)‖ ^ 2 : ℝ) : ℂ) *
            ((ramC q (Int.natAbs ((j : ℤ) - j')) : ℝ) : ℂ) := by
        congr 1
        refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
        rw [sum_pairs_eAdd, sum_cop_eAdd hq]
    _ = _ := by push_cast; rfl

open Classical in
/-- **Step (i)**: the count for one `q` is at most `(4/N²) ∑_{j, j' < N} |Σ_B(j − j')|² |c_q(|j − j'|)|`. -/
theorem count_le_fourier {N q : ℕ} (hN : 0 < N) (hq : 0 < q) (B : Finset ℕ) :
    ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) ≤
    (4 / (N : ℝ) ^ 2) * ∑ j ∈ range N, ∑ j' ∈ range N,
      ‖∑ b ∈ B, eAdd (((j : ℝ) - j') * b / N)‖ ^ 2 * |ramC q (Int.natAbs ((j : ℤ) - j'))| := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc _ ≤ ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (4 / N) * fej N (((b : ℝ) - b') / N + a / q) :=
        sum_le_sum fun b _ => sum_le_sum fun b' _ => sum_le_sum fun a _ => ind_le_fej hN _
    _ = (4 / N) * ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        fej N (((b : ℝ) - b') / N + a / q) := by simp only [mul_sum]
    _ = (4 / N) * ((1 / (N : ℝ)) * ∑ j ∈ range N, ∑ j' ∈ range N,
        ‖∑ b ∈ B, eAdd (((j : ℝ) - j') * b / N)‖ ^ 2 * ramC q (Int.natAbs ((j : ℤ) - j'))) := by
        rw [sum_fej_eq hq]
    _ ≤ (4 / N) * ((1 / (N : ℝ)) * ∑ j ∈ range N, ∑ j' ∈ range N,
        ‖∑ b ∈ B, eAdd (((j : ℝ) - j') * b / N)‖ ^ 2 * |ramC q (Int.natAbs ((j : ℤ) - j'))|) := by
        gcongr with j _ j' _
        exact le_abs_self _
    _ = _ := by field_simp

end RamseyGoldbach
