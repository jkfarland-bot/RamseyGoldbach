/-
A discrete replacement for Green–Tao's smooth cutoff and Poisson summation in the proof of (4.2).

`β_R` is periodic with period `R!` on `n ≥ 1`, and `|T|²` is `N`-periodic, so the whole sum lives on `ℤ/L` with
`L = N · R! · K'`; a Fejér kernel `F_K(n/L) = K⁻¹|∑_{j<K} e(jn/L)|²` is a nonnegative majorant of `1_{[1,N]}` up
to a constant, with frequencies `|j| < K` only. Here: the periodicity and the two properties of the kernel.
-/
module

public import RamseyGoldbach.SelbergFractions
public import RamseyGoldbach.DivisorBound
public import RamseyGoldbach.SelbergCoeff

@[expose] public section

namespace RamseyGoldbach

open Finset Real

/-- `β_R` is `R!`-periodic on `n ≥ 1`. -/
theorem selBeta_periodic (R : ℕ) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    selBeta R (n + k * R.factorial) = selBeta R n := by
  unfold selBeta
  suffices hs : (n + k * R.factorial).divisors.filter (· ≤ R) = n.divisors.filter (· ≤ R) by rw [hs]
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hdR⟩
    refine ⟨⟨?_, hn⟩, hdR⟩
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
    have : d ∣ k * R.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.pos_of_ne_zero hd0) hdR) _
    exact (Nat.dvd_add_left this).mp hd
  · rintro ⟨⟨hd, -⟩, hdR⟩
    refine ⟨⟨?_, by omega⟩, hdR⟩
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
    exact dvd_add hd (dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.pos_of_ne_zero hd0) hdR) _)

/-- The Fejér kernel `F_K(x) = K⁻¹ |∑_{j<K} e(jx)|²`. -/
noncomputable def fej (K : ℕ) (x : ℝ) : ℝ := ‖∑ j ∈ range K, eAdd (j * x)‖ ^ 2 / K

theorem fej_nonneg (K : ℕ) (x : ℝ) : 0 ≤ fej K x := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Frequencies of the Fejér kernel: `F_K(x) = K⁻¹ ∑_{j, j' < K} e((j − j')x)`. -/
theorem fej_expand (K : ℕ) (x : ℝ) :
    ((fej K x : ℝ) : ℂ) = (1 / (K : ℂ)) * ∑ j ∈ range K, ∑ j' ∈ range K, eAdd (((j : ℝ) - j') * x) := by
  rw [fej, Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, div_eq_mul_inv,
    mul_comm, one_div]
  push_cast
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
  rw [conj_eAdd, ← eAdd_add]; congr 1; ring

theorem re_eAdd (y : ℝ) : (eAdd y).re = Real.cos (2 * π * y) := by
  rw [eAdd, show (2 * (π : ℂ) * Complex.I * y) = ((2 * π * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Lower bound: `F_K(x) ≥ K/4` when `K|x| ≤ 1/6`. -/
theorem fej_ge {K : ℕ} {x : ℝ} (hx : (K : ℝ) * |x| ≤ 1 / 6) : (K : ℝ) / 4 ≤ fej K x := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp [fej]
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hre : (K : ℝ) / 2 ≤ (∑ j ∈ range K, eAdd (j * x)).re := by
    rw [Complex.re_sum]
    calc (K : ℝ) / 2 = ∑ j ∈ range K, (1 / 2 : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ range K, (eAdd (j * x)).re := by
        refine sum_le_sum fun j hj => ?_
        rw [re_eAdd, ← Real.cos_abs]
        have hj' : (j : ℝ) ≤ K := by have := mem_range.mp hj; exact_mod_cast this.le
        have h1 : |2 * π * (j * x)| ≤ π / 3 := by
          rw [show 2 * π * (j * x) = (2 * π * j) * x by ring, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * j)]
          have : (j : ℝ) * |x| ≤ 1 / 6 := le_trans (mul_le_mul_of_nonneg_right hj' (abs_nonneg x)) hx
          nlinarith [Real.pi_pos]
        calc (1 / 2 : ℝ) = Real.cos (π / 3) := Real.cos_pi_div_three.symm
          _ ≤ Real.cos |2 * π * (j * x)| :=
            Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1
  have hnorm : (K : ℝ) / 2 ≤ ‖∑ j ∈ range K, eAdd (j * x)‖ := hre.trans (Complex.re_le_norm _)
  rw [fej, le_div_iff₀ hK0]
  nlinarith

theorem normsq_trN (N : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    ((‖trN N f n‖ ^ 2 : ℝ) : ℂ) = ∑ b ∈ range N, ∑ b' ∈ range N,
      f b * (starRingEnd ℂ) (f b') * eAdd (((b : ℝ) - b') * n / N) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', trN, map_sum, sum_mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  rw [map_mul, conj_eAdd, mul_mul_mul_comm, ← eAdd_add]
  congr 2; ring

/-- The phase: with `L = 6NK` and `q ∣ K`, the three exponentials combine to `e(kn/L)`, `k ∈ ℤ`. -/
theorem phase_eq {N K q : ℕ} (hN : 0 < N) (hK : 0 < K) (hq : 0 < q) (hqK : q ∣ K) (b b' a j j' n : ℕ) :
    eAdd (((b : ℝ) - b') * n / N) * eAdd ((a : ℝ) * n / q) * eAdd (((j : ℝ) - j') * n / (6 * N * K : ℕ)) =
      eAdd ((((b : ℤ) - b') * (6 * K) + a * (6 * N * ((K / q : ℕ) : ℤ)) + ((j : ℤ) - j') : ℤ) * n / (6 * N * K : ℕ)) := by
  rw [← eAdd_add, ← eAdd_add]
  congr 1
  obtain ⟨c, rfl⟩ := hqK
  rw [Nat.mul_div_cancel_left _ hq]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc0 : (c : ℝ) ≠ 0 := by
    have : c ≠ 0 := by rintro rfl; simp at hK
    exact_mod_cast this
  push_cast
  field_simp

open Classical in
/-- Counting the Fejér frequencies: for a fixed integer `k₀ = L θ₀`, at most `K` pairs `(j, j') ∈ [0, K)²`
make `k₀ + j − j'` divisible by `L ≥ 2K`, and only if `θ₀` is within `K/L` of an integer. -/
theorem count_pairs {K L : ℕ} (hKL : 2 * K ≤ L) (k₀ : ℤ) (θ₀ : ℝ) (hθ : θ₀ = k₀ / L) :
    ∑ j ∈ range K, ∑ j' ∈ range K, (if (L : ℤ) ∣ k₀ + ((j : ℤ) - j') then (1 : ℝ) else 0) ≤
      K * (if ∃ m : ℤ, |θ₀ - m| ≤ K / L then 1 else 0) := by
  split_ifs with hex
  · rw [mul_one]
    calc ∑ j ∈ range K, ∑ j' ∈ range K, (if (L : ℤ) ∣ k₀ + ((j : ℤ) - j') then (1 : ℝ) else 0)
        ≤ ∑ j ∈ range K, (1 : ℝ) := by
          refine sum_le_sum fun j hj => ?_
          rw [← sum_filter, sum_const, nsmul_one]
          have : ((range K).filter (fun j' : ℕ => (L : ℤ) ∣ k₀ + ((j : ℤ) - (j' : ℤ)))).card ≤ 1 := by
            rw [card_le_one]
            intro x hx y hy
            rw [mem_filter, mem_range] at hx hy
            have hd : (L : ℤ) ∣ (y : ℤ) - x := by
              have := dvd_sub hx.2 hy.2
              have e : k₀ + ((j : ℤ) - x) - (k₀ + ((j : ℤ) - y)) = (y : ℤ) - x := by ring
              rwa [e] at this
            have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
            omega
          exact_mod_cast this
      _ = K := by rw [sum_const, card_range, nsmul_one]
  · rw [mul_zero]
    refine le_of_eq (sum_eq_zero fun j hj => sum_eq_zero fun j' hj' => ?_)
    rw [ite_eq_right_iff]
    rintro ⟨m, hm⟩
    exfalso
    apply hex
    refine ⟨m, ?_⟩
    have hL0 : (0 : ℝ) < L := by
      have : 0 < L := by have := mem_range.mp hj; omega
      exact_mod_cast this
    have hjj : |((j : ℝ) - j')| ≤ K := by
      have := mem_range.mp hj; have := mem_range.mp hj'
      rw [abs_le]; constructor
      · have : (j' : ℝ) < K := by exact_mod_cast ‹j' < K›
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      · have : (j : ℝ) < K := by exact_mod_cast ‹j < K›
        linarith [(Nat.cast_nonneg j' : (0 : ℝ) ≤ j')]
    have e : θ₀ - ((m : ℤ) : ℝ) = -(((j : ℝ) - j') / L) := by
      have h2 : ((k₀ + ((j : ℤ) - j') : ℤ) : ℝ) = (L : ℝ) * (m : ℝ) := by rw [hm]; push_cast; ring
      rw [hθ]; push_cast at h2 ⊢
      field_simp
      linarith
    rw [e, abs_neg, abs_div, abs_of_pos hL0]
    exact div_le_div_of_nonneg_right hjj hL0.le

open Classical in
/-- **Discrete form of Green–Tao's reduction to (4.4).** With a Fejér cutoff at scale `L = 6NK` (`q ∣ K` for all
`q ≤ R²`) in place of their smooth cutoff and Poisson summation:
`Q(f) ≤ 24 ∑_{b, b' < N} |f(b)||f(b')| ∑_{q ≤ R²} |w(q)| #{a ∈ (ℤ/q)^* : ‖(b − b')/N + a/q‖ ≤ 1/(6N)}`. -/
theorem qfN_le_count {N R K : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hK : 0 < K) (hKq : ∀ q ∈ Icc 1 (R ^ 2), q ∣ K)
    (f : ℕ → ℂ) :
    qfN N (selBeta R) f ≤ 24 * ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ *
      ∑ q ∈ Icc 1 (R ^ 2), |selW R q| * ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) := by
  set L := 6 * N * K with hLdef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hLpos : 0 < L := by positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hLr : (L : ℝ) = 6 * N * K := by rw [hLdef]; push_cast; ring
  set T : ℕ → ℝ := fun n => ‖trN N f n‖ ^ 2 * selBeta R n * fej K (n / L) with hTdef
  have hT0 : ∀ n, 0 ≤ T n := fun n =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (selBeta_nonneg hR n)) (fej_nonneg _ _)
  -- Step A: the Fejér majorant
  have hA : qfN N (selBeta R) f ≤ (4 / (N * K)) * ∑ n ∈ Icc 1 L, T n := by
    unfold qfN
    have hsub : Icc 1 N ⊆ Icc 1 L := Icc_subset_Icc_right (by rw [hLdef]; nlinarith)
    calc (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, ‖trN N f n‖ ^ 2 * selBeta R n
        ≤ (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, (4 / K) * T n := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => ?_) (by positivity)
          have hn1 := mem_Icc.mp hn
          have hfej : (K : ℝ) / 4 ≤ fej K (n / L) := by
            apply fej_ge
            rw [abs_of_nonneg (by positivity), hLr]
            have : (n : ℝ) ≤ N := by exact_mod_cast hn1.2
            rw [show (K : ℝ) * (n / (6 * N * K)) = n / (6 * N) by field_simp]
            rw [div_le_iff₀ (by positivity)]; linarith
          have hX : 0 ≤ ‖trN N f n‖ ^ 2 * selBeta R n := mul_nonneg (sq_nonneg _) (selBeta_nonneg hR n)
          show ‖trN N f n‖ ^ 2 * selBeta R n ≤ 4 / K * (‖trN N f n‖ ^ 2 * selBeta R n * fej K (n / L))
          have : 1 ≤ (4 / K) * fej K (n / L) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hK0]; linarith
          nlinarith
      _ ≤ (1 / (N : ℝ)) * ∑ n ∈ Icc 1 L, (4 / K) * T n := by
          gcongr
          exact fun n _ _ => mul_nonneg (by positivity) (hT0 n)
      _ = (4 / (N * K)) * ∑ n ∈ Icc 1 L, T n := by rw [← mul_sum]; field_simp
  -- Step B: expansion
  set kk : ℕ → ℕ → ℕ → ℕ → ℤ := fun b b' q a => ((b : ℤ) - b') * (6 * K) + a * (6 * N * ((K / q : ℕ) : ℤ))
    with hkk
  set cc : ℕ → ℕ → ℕ → ℂ := fun b b' q => f b * (starRingEnd ℂ) (f b') * (selW R q : ℂ) * (1 / (K : ℂ))
    with hcc
  have hexp : ∀ n ∈ Icc 1 L, ((T n : ℝ) : ℂ) = ∑ b ∈ range N, ∑ b' ∈ range N, ∑ q ∈ Icc 1 (R ^ 2),
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ∑ j ∈ range K, ∑ j' ∈ range K,
        cc b b' q * eAdd (((kk b b' q a + ((j : ℤ) - j') : ℤ) : ℝ) * n / L) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    show ((‖trN N f n‖ ^ 2 * selBeta R n * fej K (n / L) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_mul, normsq_trN, selBeta_expand_exp R hn0, fej_expand]
    rw [sum_mul, sum_mul]; refine sum_congr rfl fun b _ => ?_
    rw [sum_mul, sum_mul]; refine sum_congr rfl fun b' _ => ?_
    rw [mul_sum, sum_mul]; refine sum_congr rfl fun q hq => ?_
    rw [mul_sum, mul_sum, sum_mul]; refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun j' _ => ?_
    have hq1 := (mem_Icc.mp hq).1
    have hph := phase_eq hN hK hq1 (hKq q hq) b b' a j j' n
    have hcast : ((n : ℝ) / L) = (n : ℝ) / ((6 * N * K : ℕ) : ℝ) := rfl
    rw [hcast, show ((j : ℝ) - j') * ((n : ℝ) / ((6 * N * K : ℕ) : ℝ)) =
      ((j : ℝ) - j') * n / ((6 * N * K : ℕ) : ℝ) by ring]
    simp only [hcc, hkk]
    rw [show (L : ℝ) = ((6 * N * K : ℕ) : ℝ) from rfl, ← hph]
    ring
  -- Step C: the sum over `n`, then norms
  have hsumn : ∀ b b' q a j j', ∑ n ∈ Icc 1 L, cc b b' q * eAdd (((kk b b' q a + ((j : ℤ) - j') : ℤ) : ℝ) * n / L) =
      cc b b' q * (if (L : ℤ) ∣ kk b b' q a + ((j : ℤ) - j') then (L : ℂ) else 0) := by
    intro b b' q a j j'
    rw [← mul_sum, sum_eAdd_Icc hLpos]
  have hS : ((∑ n ∈ Icc 1 L, T n : ℝ) : ℂ) = ∑ b ∈ range N, ∑ b' ∈ range N, ∑ q ∈ Icc 1 (R ^ 2),
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ∑ j ∈ range K, ∑ j' ∈ range K,
        cc b b' q * (if (L : ℤ) ∣ kk b b' q a + ((j : ℤ) - j') then (L : ℂ) else 0) := by
    rw [Complex.ofReal_sum, sum_congr rfl hexp]
    rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun b' _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j' _ => ?_
    exact hsumn b b' q a j j'
  have hSnn : 0 ≤ ∑ n ∈ Icc 1 L, T n := sum_nonneg fun n _ => hT0 n
  have hnorm_cc : ∀ b b' q, ‖cc b b' q‖ = ‖f b‖ * ‖f b'‖ * |selW R q| * (1 / K) := by
    intro b b' q
    simp only [hcc, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_one,
      Complex.norm_natCast]
  have hB : ∑ n ∈ Icc 1 L, T n ≤ ∑ b ∈ range N, ∑ b' ∈ range N, ∑ q ∈ Icc 1 (R ^ 2),
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ‖f b‖ * ‖f b'‖ * |selW R q| * (L / K) *
          ∑ j ∈ range K, ∑ j' ∈ range K, (if (L : ℤ) ∣ kk b b' q a + ((j : ℤ) - j') then (1 : ℝ) else 0) := by
    rw [← Real.norm_of_nonneg hSnn, ← Complex.norm_real, hS]
    refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun b' _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j' _ => ?_)
    rw [norm_mul, hnorm_cc]
    split_ifs with h
    · rw [Complex.norm_natCast]; apply le_of_eq; field_simp
    · simp
  -- Step D: count the Fejér frequencies
  have hD : ∀ b ∈ range N, ∀ b' ∈ range N, ∀ q ∈ Icc 1 (R ^ 2), ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ∑ j ∈ range K, ∑ j' ∈ range K, (if (L : ℤ) ∣ kk b b' q a + ((j : ℤ) - j') then (1 : ℝ) else 0) ≤
        K * (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) := by
    intro b _ b' _ q hq a _
    have hq1 := (mem_Icc.mp hq).1
    have hθ : ((b : ℝ) - b') / N + a / q = (kk b b' q a : ℝ) / L := by
      obtain ⟨c, hc⟩ := hKq q hq
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hKc : (K / q : ℕ) = c := by rw [hc, Nat.mul_div_cancel_left _ (by omega)]
      simp only [hkk]
      rw [hKc, hLr]
      have hKr : (K : ℝ) = q * c := by rw [hc]; push_cast; ring
      push_cast
      rw [hKr]
      have hc0 : (c : ℝ) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hKr; linarith
      field_simp
    have hKL : (K : ℝ) / L = 1 / (6 * N) := by rw [hLr]; field_simp
    have := count_pairs (K := K) (L := L) (by rw [hLdef]; nlinarith) (kk b b' q a)
      (((b : ℝ) - b') / N + a / q) hθ
    rwa [hKL] at this
  -- assemble
  calc qfN N (selBeta R) f ≤ (4 / (N * K)) * ∑ n ∈ Icc 1 L, T n := hA
    _ ≤ (4 / (N * K)) * ∑ b ∈ range N, ∑ b' ∈ range N, ∑ q ∈ Icc 1 (R ^ 2),
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ‖f b‖ * ‖f b'‖ * |selW R q| * (L / K) *
            (K * (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0)) := by
        gcongr (4 / (N * K)) * ?_
        refine hB.trans (sum_le_sum fun b hb => sum_le_sum fun b' hb' => sum_le_sum fun q hq =>
          sum_le_sum fun a ha => ?_)
        exact mul_le_mul_of_nonneg_left (hD b hb b' hb' q hq a ha) (by positivity)
    _ = 24 * ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ *
        ∑ q ∈ Icc 1 (R ^ 2), |selW R q| * ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) := by
        simp only [mul_sum]
        refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => sum_congr rfl fun q _ =>
          sum_congr rfl fun a _ => ?_
        rw [hLr]; field_simp; ring

/-- `max_{n ≤ N} τ(n) ≪_δ N^δ`; so the range of `GTProp42small` is `|B| ≪_δ N^{3/10 + δ}`. -/
theorem tauMax_le_rpow {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (tauMax N : ℝ) ≤ C * (N : ℝ) ^ δ := by
  obtain ⟨C, hC0, hC⟩ := card_divisors_le_rpow hδ
  refine ⟨C, hC0, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp [tauMax, Real.zero_rpow hδ.ne']
  · obtain ⟨n, hn, hnmax⟩ := Finset.exists_mem_eq_sup (Icc 1 N) ⟨1, by simp; omega⟩
      (fun n => n.divisors.card)
    rw [tauMax, hnmax]
    refine (hC n).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp hn).2) hδ.le

/-- **Green–Tao (3.4)**: `|w(q)| ≪_δ q^{δ−1}`, uniformly in `R ≥ 1`. -/
theorem abs_selW_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R q : ℕ, 1 ≤ R → 1 ≤ q → |selW R q| ≤ C * (q : ℝ) ^ (δ - 1) := by
  obtain ⟨C₁, hC₁, hτ⟩ := card_divisors_le_rpow (δ := δ / 4) (by positivity)
  obtain ⟨c, hc, hφ⟩ := totient_ge_rpow (δ := δ / 4) (by positivity)
  refine ⟨C₁ ^ 3 / c, by positivity, fun R q hR hq => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hsq : Squarefree q
  · refine (abs_selW_le hR hsq).trans ?_
    have hφpos : 0 < c * (q : ℝ) ^ (1 - δ / 4) := by positivity
    have h1 : ((q.divisors.card : ℝ)) ^ 3 ≤ (C₁ * (q : ℝ) ^ (δ / 4)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ q) 3
    calc ((q.divisors.card : ℝ)) ^ 3 / Nat.totient q ≤ (C₁ * (q : ℝ) ^ (δ / 4)) ^ 3 / (c * (q : ℝ) ^ (1 - δ / 4)) :=
          div_le_div₀ (by positivity) h1 hφpos (hφ q hq)
      _ = C₁ ^ 3 / c * (q : ℝ) ^ (δ - 1) := by
          rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (δ / 4)), ← Real.rpow_mul hq0.le]
          rw [show (δ - 1) = (δ / 4 * ((3 : ℕ) : ℝ)) - (1 - δ / 4) by push_cast; ring, Real.rpow_sub hq0]
          field_simp
          rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; congr 1; push_cast; ring
  · rw [selW_eq_zero_of_not_squarefree R hsq, abs_zero]; positivity

open Classical in
/-- Each pair `(b, b')` meets at most one fraction: `∑_{q ≤ R²} ∑_{a ∈ (ℤ/q)^*} 1[‖(b − b')/N + a/q‖ ≤ 1/(6N)] ≤ 1`
when `N > 2R⁴`. -/
theorem sum_near_le_one {N R : ℕ} (hN : 2 * R ^ 4 < N) (b b' : ℕ) :
    ∑ q ∈ Icc 1 (R ^ 2), ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  set θ : ℝ := -(((b : ℝ) - b') / N)
  have hcard := card_near_fractions_le_one hN θ
  have hsum : ∑ q ∈ Icc 1 (R ^ 2), ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) ≤
      (((Icc 1 (R ^ 2)).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q ∧
        ∃ m : ℤ, |θ - a / q - m| ≤ 1 / N))).card : ℝ) := by
    rw [card_sigma]
    push_cast
    refine sum_le_sum fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_one, filter_filter]
    refine Nat.cast_le.mpr (card_le_card fun a ha => ?_)
    simp only [mem_filter] at ha ⊢
    obtain ⟨ha1, ha2, m, hm⟩ := ha
    refine ⟨ha1, ha2, -m, ?_⟩
    have e : θ - a / q - ((-m : ℤ) : ℝ) = -(((b : ℝ) - b') / N + a / q - m) := by
      simp only [θ]; push_cast; ring
    rw [e, abs_neg]
    refine hm.trans ?_
    rw [div_le_div_iff₀ (by positivity) hN0]; nlinarith
  exact hsum.trans (by exact_mod_cast hcard)

open Classical in
/-- **The large-`q` part of (4.4)**: the terms with `q ≥ X` contribute at most `C X^{δ−1} (∑_b |f(b)|)²`. -/
theorem large_q_part {N R : ℕ} (hN : 2 * R ^ 4 < N) (f : ℕ → ℂ) {X C δ : ℝ} (hX : 1 ≤ X) (hδ : δ ≤ 1)
    (hC : 0 ≤ C) (hw : ∀ q : ℕ, 1 ≤ q → |selW R q| ≤ C * (q : ℝ) ^ (δ - 1)) :
    ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ *
      ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => X ≤ (q : ℝ)), |selW R q| *
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) ≤
      C * X ^ (δ - 1) * (∑ b ∈ range N, ‖f b‖) ^ 2 := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hper : ∀ b b' : ℕ, ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => X ≤ (q : ℝ)), |selW R q| *
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) ≤ C * X ^ (δ - 1) := by
    intro b b'
    have hind : ∀ q, 0 ≤ ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) :=
      fun q => sum_nonneg fun a _ => by split_ifs <;> norm_num
    calc _ ≤ ∑ q ∈ (Icc 1 (R ^ 2)).filter (fun q : ℕ => X ≤ (q : ℝ)), C * X ^ (δ - 1) *
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) := by
          refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ (hind q)
          simp only [mem_filter, mem_Icc] at hq
          refine (hw q hq.1.1).trans (mul_le_mul_of_nonneg_left ?_ hC)
          exact Real.rpow_le_rpow_of_nonpos hX0 hq.2 (by linarith)
      _ ≤ ∑ q ∈ Icc 1 (R ^ 2), C * X ^ (δ - 1) *
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            (if ∃ m : ℤ, |((b : ℝ) - b') / N + a / q - m| ≤ 1 / (6 * N) then (1 : ℝ) else 0) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
            mul_nonneg (by positivity) (hind q)
      _ ≤ C * X ^ (δ - 1) * 1 := by rw [← mul_sum]; gcongr; exact sum_near_le_one hN b b'
      _ = C * X ^ (δ - 1) := mul_one _
  calc _ ≤ ∑ b ∈ range N, ∑ b' ∈ range N, ‖f b‖ * ‖f b'‖ * (C * X ^ (δ - 1)) :=
        sum_le_sum fun b _ => sum_le_sum fun b' _ =>
          mul_le_mul_of_nonneg_left (hper b b') (by positivity)
    _ = C * X ^ (δ - 1) * (∑ b ∈ range N, ‖f b‖) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b' _ => ?_
        ring

end RamseyGoldbach
