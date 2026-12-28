/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.LemmaPVino
public import RamseyGoldbach.TRMain
public import RamseyGoldbach.TypeI
public import RamseyGoldbach.SmallQ

@[expose] public section

/-!
# Lemma P from Siegel–Walfisz and Vinogradov

With `K = (log X)¹⁰`: if `ξ` is within `WK/X` of a rational of denominator `≤ K`, the major-arc bound
(`norm_major_le`, fed by Siegel–Walfisz at modulus `Wq ≤ (log X)¹¹`) applies; otherwise every
`α_j = (ξ + j)/W` has a Dirichlet approximation of denominator in `(K, X/K]`, and Vinogradov's estimate
applies (`norm_prog_le_of_minor`). Both leave `o(X)` beside the main term `X/(WL)`.
-/

namespace RamseyGoldbach

open Finset Real ArithmeticFunction Filter Asymptotics

/-! ## Eventual inequalities -/

theorem ev_pow_log_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ X in atTop, Real.log X ^ k ≤ ε * X := by
  have := (isLittleO_pow_log_id_atTop (n := k)).bound hε
  filter_upwards [this, eventually_ge_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 0]
    with X h hX hl
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl k), id, abs_of_nonneg hX] at h

theorem ev_sqrt_log_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ X in atTop, √X * Real.log X ≤ ε * X := by
  have := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound hε
  filter_upwards [this, eventually_ge_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 0]
    with X h hX hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at h
  calc √X * Real.log X ≤ √X * (ε * √X) := by gcongr
    _ = ε * X := by rw [mul_left_comm, Real.mul_self_sqrt hX]

theorem ev_rpow_log_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, X ^ (4 / 5 : ℝ) * Real.log X ^ 4 ≤ ε * X := by
  have := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (s := 1 / 5) (by norm_num)).bound hε
  filter_upwards [this, eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 0]
    with X h hX hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl _),
    abs_of_nonneg (Real.rpow_nonneg hX.le _)] at h
  have h4 : Real.log X ^ (4 : ℝ) = Real.log X ^ (4 : ℕ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4] at h
  calc X ^ (4 / 5 : ℝ) * Real.log X ^ 4 ≤ X ^ (4 / 5 : ℝ) * (ε * X ^ (1 / 5 : ℝ)) := by gcongr
    _ = ε * (X ^ (4 / 5 : ℝ) * X ^ (1 / 5 : ℝ)) := by ring
    _ = ε * X := by rw [← Real.rpow_add hX]; norm_num

/-! ## The sum with `Λ` -/

/-- `∑_{m<n} (ϖ⁻¹Λ(Wm + b) − 1) e(mξ)`. -/
noncomputable def sLam (W b n : ℕ) (ξ : ℝ) : ℂ :=
  ∑ m ∈ range n, ((((W : ℝ) / W.totient)⁻¹ * vonMangoldt (W * m + b) - 1 : ℝ) : ℂ) * eAdd (m * ξ)

/-- A rational `ρ` is `a/q + k` with `q = den ρ`, `a < q` coprime to `q`, `k ∈ ℤ`. -/
theorem rat_reduce (ρ : ℚ) : ∃ a : ℕ, Nat.Coprime a ρ.den ∧ ∃ k : ℤ, (ρ : ℝ) - a / ρ.den = k := by
  set q := ρ.den
  have hq : (0 : ℤ) < q := by exact_mod_cast ρ.den_pos
  have hmod0 : 0 ≤ ρ.num % q := Int.emod_nonneg _ hq.ne'
  refine ⟨(ρ.num % q).toNat, ?_, ρ.num / q, ?_⟩
  · have h1 : Int.gcd (ρ.num % q) q = 1 := by rw [Int.gcd_emod]; exact ρ.reduced
    have h2 : ((ρ.num % q).toNat : ℤ) = ρ.num % q := Int.toNat_of_nonneg hmod0
    rw [← h2] at h1
    exact_mod_cast h1
  · have h2 : (((ρ.num % q).toNat : ℕ) : ℝ) = ((ρ.num % q : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hmod0]
    rw [h2, Rat.cast_def]
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast ρ.den_pos.ne'
    have hdm : ((ρ.num % q : ℤ) : ℝ) = ρ.num - q * (ρ.num / q : ℤ) := by
      rw [Int.emod_def]; push_cast; ring
    rw [hdm]; field_simp; ring

/-- `‖∑ (ϖ⁻¹Λ' − 1)e − ∑ (ϖ⁻¹Λ − 1)e‖ ≤ 2√X log X`. -/
theorem norm_sumL_sub_sLam_le {L W b X : ℕ} (hW : 0 < W) (hb1 : 1 ≤ b) (hbW : b < W)
    (hcop : Nat.Coprime b W) (hWL : ∀ p, p.Prime → p ≤ L → p ∣ W) (hbX : b ≤ X) (ξ : ℝ) :
    ‖∑ m ∈ range ((X - b) / W + 1),
        (((W : ℝ) / (Nat.totient W))⁻¹ * LambdaL L (W * m + b) - 1 : ℝ) * eAdd (m * ξ) -
      sLam W b ((X - b) / W + 1) ξ‖ ≤ 2 * √(X : ℝ) * Real.log X := by
  have hφ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  have hϖ0 : 0 ≤ ((W : ℝ) / W.totient)⁻¹ := by positivity
  have hϖ1 : ((W : ℝ) / W.totient)⁻¹ ≤ 1 := by
    rw [inv_div]; exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le W) (by positivity)
  unfold sLam
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_abs_LambdaL_sub_le hW hb1 hbW hcop hWL hbX)
  refine sum_le_sum fun m _ => ?_
  rw [← sub_mul, norm_mul, norm_eAdd, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  rw [show ((W : ℝ) / W.totient)⁻¹ * LambdaL L (W * m + b) - 1 -
      (((W : ℝ) / W.totient)⁻¹ * vonMangoldt (W * m + b) - 1) =
      ((W : ℝ) / W.totient)⁻¹ * (LambdaL L (W * m + b) - vonMangoldt (W * m + b)) by ring,
    abs_mul, abs_of_nonneg hϖ0]
  exact mul_le_of_le_one_left (abs_nonneg _) hϖ1

/-! ## The two cases -/

/-- **Major case.** -/
theorem norm_sLam_major {W b X L : ℕ} {K E ξ : ℝ} (hW : 0 < W) (hb1 : 1 ≤ b) (hbW : b < W)
    (hbcop : Nat.Coprime b W) (hL : 0 < L) (hWL : ∀ p, p.Prime → p ≤ L → p ∣ W) (hWX : W ≤ X)
    (hK1 : 1 ≤ K) (hE0 : 0 ≤ E)
    (hE : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ K → ∀ s < q, ∀ x : ℝ, 0 ≤ x → x ≤ X → Nat.Coprime (W * s + b) q →
      |psiRes (W * q) ((W * s + b : ℕ) : ZMod (W * q)) x - x / (W * q).totient| ≤ E)
    (ρ : ℚ) (hden : (ρ.den : ℝ) ≤ K) (hclose : |ξ - ρ| ≤ W * K / X) :
    ‖sLam W b ((X - b) / W + 1) ξ‖ ≤
      X / (W * L) + 1 / L + 14 * K ^ 2 * (E + 3 * W * K + Real.log X + 1) := by
  obtain ⟨a, hacop, k, hk⟩ := rat_reduce ρ
  set q := ρ.den with hqdef
  set n := (X - b) / W + 1 with hn
  have hq1 : 1 ≤ q := ρ.den_pos
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hXr : (W : ℝ) ≤ X := by exact_mod_cast hWX
  have hX0 : (0 : ℝ) < X := hWr.trans_le hXr
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  set η := ξ - ρ with hη
  have hper : sLam W b n ξ = ∑ m ∈ range n,
      ((((W : ℝ) / W.totient)⁻¹ * vonMangoldt (W * m + b) - 1 : ℝ) : ℂ) * eAdd (m * ((a : ℝ) / q + η)) := by
    unfold sLam
    refine sum_congr rfl fun m _ => ?_
    congr 1
    refine eAdd_eq_of_sub_eq_int (m * k) ?_
    push_cast
    rw [← hk, hη]; ring
  rw [hper]
  have hnX : ((W * n + b - W : ℕ) : ℝ) ≤ X := by
    have : W * n + b - W ≤ X := by
      have h1 : W * ((X - b) / W) ≤ X - b := Nat.mul_div_le (X - b) W
      rw [hn, mul_add, mul_one]; omega
    exact_mod_cast this
  have hmaj := norm_major_le (η := η) hW hb1 hbW hbcop hL hWL (q := q) (by omega) hacop hX1 hnX hE0
    (fun s hs => hE q hq1 hden s hs)
  refine hmaj.trans ?_
  -- bounds on the pieces
  have hnle : (n : ℝ) ≤ X / W + 1 := by
    rw [hn]; push_cast
    have : (((X - b) / W : ℕ) : ℝ) ≤ ((X - b : ℕ) : ℝ) / W := Nat.cast_div_le
    have h2 : ((X - b : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.sub_le X b
    have h3 : ((X - b : ℕ) : ℝ) / W ≤ X / W := div_le_div_of_nonneg_right h2 hWr.le
    linarith
  have hn2 : (n : ℝ) ≤ 2 * (X / W) := by
    have : 1 ≤ (X : ℝ) / W := by rw [le_div_iff₀ hWr]; linarith
    linarith
  have hηn : |η| * n ≤ 2 * K := by
    calc |η| * n ≤ (W * K / X) * (2 * (X / W)) := by gcongr
      _ = 2 * K := by field_simp
  have hT : 1 + 2 * π * |η| * n ≤ 14 * K := by
    have hπ := Real.pi_lt_d2
    have : 2 * π * |η| * n = 2 * π * (|η| * n) := by ring
    rw [this]
    have h0 : 0 ≤ |η| * n := by positivity
    nlinarith [Real.pi_pos]
  have hqK : (q : ℝ) ≤ K := hden
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hT0 : 0 ≤ 1 + 2 * π * |η| * n := by positivity
  have hpiece : (q : ℝ) * (1 + 2 * π * |η| * n) * (E + 3 * (W * q) + Real.log X + 1) ≤
      14 * K ^ 2 * (E + 3 * W * K + Real.log X + 1) := by
    have h1 : E + 3 * (W * (q : ℝ)) + Real.log X + 1 ≤ E + 3 * W * K + Real.log X + 1 := by
      nlinarith
    calc (q : ℝ) * (1 + 2 * π * |η| * n) * (E + 3 * (W * q) + Real.log X + 1)
        ≤ K * (14 * K) * (E + 3 * W * K + Real.log X + 1) := by gcongr
      _ = _ := by ring
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hnL : (n : ℝ) / L ≤ X / (W * L) + 1 / L := by
    calc (n : ℝ) / L ≤ (X / W + 1) / L := div_le_div_of_nonneg_right hnle hLr.le
      _ = X / (W * L) + 1 / L := by field_simp
  linarith

/-- **Minor case.** If no rational of denominator `≤ K` is within `WK/X` of `ξ`, then
`‖sLam‖ ≤ C(2X/√K + X^{4/5}) log⁴ X + X/(2WK)`. -/
theorem norm_sLam_minor {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (N : ℕ) (α : ℝ) (c : ℤ) (q : ℕ), 1 ≤ q → Int.gcd c q = 1 → |α - c / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * eAdd (n * α)‖ ≤
        C * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4)
    {W b X : ℕ} {K ξ : ℝ} (hW : 0 < W) (hb1 : 1 ≤ b) (hbW : b < W) (hbX : b ≤ X)
    (hK1 : 1 ≤ K) (hKX : K ^ 2 ≤ X)
    (hfar : ∀ ρ : ℚ, (ρ.den : ℝ) ≤ K → W * K / X < |ξ - ρ|) :
    ‖sLam W b ((X - b) / W + 1) ξ‖ ≤
      C * (2 * ((X : ℝ) / √K) + (X : ℝ) ^ (4 / 5 : ℝ)) * Real.log X ^ 4 + X / (2 * W * K) := by
  set n := (X - b) / W + 1 with hn
  have hK0 : 0 < K := by linarith
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hX0 : (0 : ℝ) < X := by nlinarith
  have hφ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  set ϖi : ℝ := ((W : ℝ) / W.totient)⁻¹ with hϖi
  have hϖ0 : 0 ≤ ϖi := by positivity
  have hϖ1 : ϖi ≤ 1 := by
    rw [hϖi, inv_div]; exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le W) (by positivity)
  have hdec : sLam W b n ξ = (ϖi : ℂ) * ∑ m ∈ range n, (vonMangoldt (W * m + b) : ℂ) * eAdd (m * ξ) -
      ∑ m ∈ range n, eAdd (m * ξ) := by
    unfold sLam
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]; ring
  -- Dirichlet approximations of the `α_j`
  have hXK : K ≤ (X : ℝ) / K := by rw [le_div_iff₀ hK0]; nlinarith
  set nD := ⌊(X : ℝ) / K⌋₊ with hnD
  have hnD0 : 0 < nD := Nat.floor_pos.mpr (hK1.trans hXK)
  have hmin : ∀ j < W, ∃ (c : ℤ) (q : ℕ), K < q ∧ (q : ℝ) ≤ X / K ∧ Int.gcd c q = 1 ∧
      |(ξ + j) / W - c / q| ≤ 1 / (q : ℝ) ^ 2 := by
    intro j _
    obtain ⟨ρ, hρ1, hρ2⟩ := Real.exists_rat_abs_sub_le_and_den_le ((ξ + j) / W) hnD0
    have hden0 : (0 : ℝ) < ρ.den := by exact_mod_cast ρ.den_pos
    have hnD1 : (X : ℝ) / K < nD + 1 := Nat.lt_floor_add_one _
    have hKq : K < ρ.den := by
      by_contra hle
      push Not at hle
      set ρ' : ℚ := (W : ℚ) * ρ - j
      have hdv : ρ'.den ∣ ρ.den := by
        have h1 := Rat.sub_den_dvd ((W : ℚ) * ρ) (j : ℚ)
        have h2 := Rat.mul_den_dvd (W : ℚ) ρ
        simp only [Rat.den_natCast, one_mul, mul_one] at h1 h2
        exact h1.trans h2
      have hden' : (ρ'.den : ℝ) ≤ K :=
        le_trans (by exact_mod_cast Nat.le_of_dvd ρ.den_pos hdv) hle
      have hcl : |ξ - ρ'| ≤ W * K / X := by
        have heq : ξ - (ρ' : ℝ) = W * ((ξ + j) / W - ρ) := by
          simp only [ρ']; push_cast; field_simp; ring
        rw [heq, abs_mul, abs_of_pos hWr]
        have hnDr : (0 : ℝ) < nD + 1 := by positivity
        calc (W : ℝ) * |(ξ + j) / W - ρ| ≤ W * (1 / ((nD + 1) * ρ.den)) := by gcongr
          _ ≤ W * (1 / (nD + 1)) := by
              gcongr
              have : (1 : ℝ) ≤ ρ.den := by exact_mod_cast ρ.den_pos
              nlinarith
          _ ≤ W * K / X := by
              have h1 : 1 / ((nD : ℝ) + 1) ≤ K / X := by
                rw [div_le_div_iff₀ hnDr hX0, one_mul]
                rw [div_lt_iff₀ hK0] at hnD1
                linarith
              calc (W : ℝ) * (1 / (nD + 1)) ≤ W * (K / X) := by gcongr
                _ = W * K / X := by ring
      exact absurd (hfar ρ' hden') (not_lt.mpr hcl)
    refine ⟨ρ.num, ρ.den, hKq, ?_, ?_, ?_⟩
    · exact le_trans (by exact_mod_cast hρ2) (Nat.floor_le (by positivity))
    · exact ρ.reduced
    · rw [← Rat.cast_def]
      refine hρ1.trans ?_
      have : (ρ.den : ℝ) ≤ nD + 1 := by
        have : (ρ.den : ℝ) ≤ nD := by exact_mod_cast hρ2
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, sq]
      exact mul_le_mul_of_nonneg_right this hden0.le
  have hT := norm_prog_le_of_minor hC0 hC hW hb1 hbW hbX hK0 hmin
  -- the geometric sum
  have hround := hfar ((round ξ : ℤ) : ℚ) (by rw [Rat.den_intCast]; simpa using hK1)
  rw [Rat.cast_intCast] at hround
  have hpos : 0 < |ξ - round ξ| := lt_of_le_of_lt (by positivity) hround
  have hG : ‖∑ m ∈ range n, eAdd (m * ξ)‖ ≤ X / (2 * W * K) := by
    refine (norm_geom_eAdd_le_dist ξ n hpos).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : W * K < |ξ - round ξ| * X := by rwa [div_lt_iff₀ hX0] at hround
    nlinarith
  rw [hdec]
  have hTn : 0 ≤ ‖∑ m ∈ range n, (vonMangoldt (W * m + b) : ℂ) * eAdd (m * ξ)‖ := norm_nonneg _
  calc ‖(ϖi : ℂ) * ∑ m ∈ range n, (vonMangoldt (W * m + b) : ℂ) * eAdd (m * ξ) -
        ∑ m ∈ range n, eAdd (m * ξ)‖
      ≤ ‖(ϖi : ℂ) * ∑ m ∈ range n, (vonMangoldt (W * m + b) : ℂ) * eAdd (m * ξ)‖ +
        ‖∑ m ∈ range n, eAdd (m * ξ)‖ := norm_sub_le _ _
    _ ≤ 1 * ‖∑ m ∈ range n, (vonMangoldt (W * m + b) : ℂ) * eAdd (m * ξ)‖ + X / (2 * W * K) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hϖ0]
        gcongr
    _ ≤ _ := by rw [one_mul]; linarith

/-! ## The error terms are eventually small -/

theorem ev_major_ineq {W L : ℕ} (hW : 0 < W) (hL : 0 < L) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ X : ℝ in atTop, X / (W * L) + 1 / L +
      14 * (Real.log X ^ 10) ^ 2 * (D * X / Real.log X ^ 22 + 3 * W * Real.log X ^ 10 + Real.log X + 1) +
      2 * √X * Real.log X ≤ (2 / L) * (X / W) := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set ε : ℝ := 1 / (4 * W * L) with hε
  have hε0 : 0 < ε := by positivity
  filter_upwards [eventually_ge_atTop (4 * (W : ℝ)),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (14 * D / ε)),
    ev_pow_log_le 30 (ε := ε / (14 * (3 * W + 2))) (by positivity),
    ev_sqrt_log_le (ε := ε / 2) (by positivity)] with X hX4 hlog h30 hsq
  have hl1 : 1 ≤ Real.log X := (le_max_left _ _).trans hlog
  have hlD : 14 * D / ε ≤ Real.log X := (le_max_right _ _).trans hlog
  set l := Real.log X with hl
  have hl0 : 0 < l := by linarith
  have hX0 : 0 < X := by linarith
  have hεX : ε * X = X / (4 * W * L) := by rw [hε]; field_simp
  have t1 : 1 / (L : ℝ) ≤ ε * X := by
    rw [hεX, div_le_div_iff₀ hLr (by positivity)]; nlinarith
  have t2 : 14 * (l ^ 10) ^ 2 * (D * X / l ^ 22) ≤ ε * X := by
    have e : 14 * (l ^ 10) ^ 2 * (D * X / l ^ 22) = 14 * D * X / l ^ 2 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : 14 * D ≤ ε * l := by rw [div_le_iff₀ hε0] at hlD; linarith
    have h2 : ε * l ≤ ε * l ^ 2 := by nlinarith
    nlinarith
  have t3 : 14 * (l ^ 10) ^ 2 * (3 * W * l ^ 10 + l + 1) ≤ ε * X := by
    have hp1 : l ≤ l ^ 30 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 30 := pow_le_pow_right₀ hl1 (by norm_num)
    have hp20 : l ^ 20 ≤ l ^ 30 := pow_le_pow_right₀ hl1 (by norm_num)
    have hp21 : l ^ 21 ≤ l ^ 30 := pow_le_pow_right₀ hl1 (by norm_num)
    have e : (l ^ 10) ^ 2 * (3 * W * l ^ 10 + l + 1) = 3 * W * l ^ 30 + l ^ 21 + l ^ 20 := by ring
    calc 14 * (l ^ 10) ^ 2 * (3 * W * l ^ 10 + l + 1) = 14 * (3 * W * l ^ 30 + l ^ 21 + l ^ 20) := by
          rw [mul_assoc, e]
      _ ≤ 14 * (3 * W + 2) * l ^ 30 := by nlinarith
      _ ≤ 14 * (3 * W + 2) * (ε / (14 * (3 * W + 2)) * X) := by gcongr
      _ = ε * X := by field_simp
  have t4 : 2 * √X * l ≤ ε * X := by nlinarith
  have hsum : X / (W * L) + 4 * (ε * X) = (2 / L) * (X / W) := by rw [hεX]; field_simp; ring
  nlinarith

theorem ev_minor_ineq {W L : ℕ} (hW : 0 < W) (hL : 0 < L) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop, C * (2 * (X / √(Real.log X ^ 10)) + X ^ (4 / 5 : ℝ)) * Real.log X ^ 4 +
      X / (2 * W * Real.log X ^ 10) + 2 * √X * Real.log X ≤ (2 / L) * (X / W) := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set ε : ℝ := 1 / (4 * W * L) with hε
  have hε0 : 0 < ε := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (max (2 * C / ε) (2 * L))),
    ev_rpow_log_le (ε := ε / (C + 1)) (by positivity),
    ev_sqrt_log_le (ε := ε / 2) (by positivity)] with X hX0 hlog h45 hsq
  have hl1 : 1 ≤ Real.log X := (le_max_left _ _).trans hlog
  have hlC : 2 * C / ε ≤ Real.log X := (le_max_left _ _).trans ((le_max_right _ _).trans hlog)
  have hlL : 2 * (L : ℝ) ≤ Real.log X := (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
  set l := Real.log X with hl
  have hl0 : 0 < l := by linarith
  have hεX : ε * X = X / (4 * W * L) := by rw [hε]; field_simp
  have hsqrt : √(l ^ 10) = l ^ 5 := by
    rw [show l ^ 10 = (l ^ 5) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  rw [hsqrt]
  have m1 : C * (2 * (X / l ^ 5)) * l ^ 4 ≤ ε * X := by
    have e : C * (2 * (X / l ^ 5)) * l ^ 4 = 2 * C * X / l := by field_simp
    rw [e, div_le_iff₀ hl0]
    have h1 : 2 * C ≤ ε * l := by rw [div_le_iff₀ hε0] at hlC; linarith
    nlinarith
  have m2 : C * X ^ (4 / 5 : ℝ) * l ^ 4 ≤ ε * X := by
    calc C * X ^ (4 / 5 : ℝ) * l ^ 4 = C * (X ^ (4 / 5 : ℝ) * l ^ 4) := by ring
      _ ≤ C * (ε / (C + 1) * X) := by gcongr
      _ = ε * X * (C / (C + 1)) := by ring
      _ ≤ ε * X * 1 := by
          gcongr
          rw [div_le_one (by linarith)]; linarith
      _ = ε * X := mul_one _
  have m3 : X / (2 * W * l ^ 10) ≤ ε * X := by
    rw [hεX]
    apply div_le_div_of_nonneg_left hX0.le (by positivity)
    have : l ≤ l ^ 10 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 10 := pow_le_pow_right₀ hl1 (by norm_num)
    nlinarith
  have m4 : 2 * √X * l ≤ ε * X := by nlinarith
  have hsum : 4 * (ε * X) ≤ (2 / L) * (X / W) := by
    rw [hεX]
    have e1 : (2 / (L : ℝ)) * (X / W) = 2 * (X / (W * L)) := by ring
    have e2 : 4 * (X / (4 * W * L)) = X / (W * L) := by ring
    rw [e1, e2]
    have : 0 ≤ X / (W * L) := by positivity
    linarith
  have hsplit : C * (2 * (X / l ^ 5) + X ^ (4 / 5 : ℝ)) * l ^ 4 =
      C * (2 * (X / l ^ 5)) * l ^ 4 + C * X ^ (4 / 5 : ℝ) * l ^ 4 := by ring
  rw [hsplit]
  linarith

/-! ## Lemma P -/

/-- **Lemma P from Siegel–Walfisz and Vinogradov.** -/
theorem lemmaP_of_SW_vino (hSW : SWBound) (hV : VinoBound) : LemmaP := by
  intro L hL
  set W := WL L with hWdef
  have hW0 : 0 < W := TR.WL_pos L
  have hW4 : 4 ≤ W := Nat.le_of_dvd hW0 (TR.four_dvd_WL L)
  have hWL : ∀ p, p.Prime → p ≤ L → p ∣ W := fun p hp hpL => TR.prime_dvd_WL_of_le hp hpL
  have hL0 : 0 < L := by omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  -- Vinogradov with a nonnegative constant
  obtain ⟨C₀, hC₀⟩ := hV
  set C := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ (N : ℕ) (α : ℝ) (c : ℤ) (q : ℕ), 1 ≤ q → Int.gcd c q = 1 → |α - c / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * eAdd (n * α)‖ ≤
        C * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 := by
    intro N α c q hq hc hα
    refine (hC₀ N α c q hq hc hα).trans ?_
    have hbr : 0 ≤ (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q) := by positivity
    have hl : 0 ≤ Real.log N ^ 4 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hbr) hl
  -- Siegel–Walfisz at every scale
  obtain ⟨Cs, Xs, hsw⟩ := SWBound.uniform hSW 22 11 (by norm_num)
  set Cs' := max Cs 0 with hCs'
  have hCs0 : 0 ≤ Cs' := le_max_right _ _
  -- all conditions on `X`
  have hev : ∀ᶠ X : ℝ in atTop, Xs ≤ X ∧ (W : ℝ) ≤ Real.log X ∧ (W : ℝ) ≤ X ∧
      Real.log X ^ 20 ≤ 1 * X ∧
      X / (W * L) + 1 / L +
        14 * (Real.log X ^ 10) ^ 2 * (Cs' * X / Real.log X ^ 22 + 3 * W * Real.log X ^ 10 + Real.log X + 1) +
        2 * √X * Real.log X ≤ (2 / L) * (X / W) ∧
      C * (2 * (X / √(Real.log X ^ 10)) + X ^ (4 / 5 : ℝ)) * Real.log X ^ 4 +
        X / (2 * W * Real.log X ^ 10) + 2 * √X * Real.log X ≤ (2 / L) * (X / W) :=
    (eventually_ge_atTop Xs).and ((Real.tendsto_log_atTop.eventually_ge_atTop (W : ℝ)).and
      ((eventually_ge_atTop (W : ℝ)).and ((ev_pow_log_le 20 one_pos).and
        ((ev_major_ineq hW0 hL0 hCs0).and (ev_minor_ineq hW0 hL0 hC0)))))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max ⌈X₀⌉₊ W, fun X hX b hb1 hbW hcop ξ => ?_⟩
  have hXr : X₀ ≤ (X : ℝ) := (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_left _ _).trans hX)
  obtain ⟨hXs, hlogW, hWX, h20, hmaj, hmin⟩ := hX₀ X hXr
  have hbW' : b < W := by
    rcases lt_or_eq_of_le hbW with h | h
    · exact h
    · exfalso; rw [h, Nat.coprime_self] at hcop; omega
  have hbX : b ≤ X := by
    have : W ≤ X := (le_max_right _ _).trans hX
    omega
  set l := Real.log (X : ℝ) with hl
  have hl1 : 1 ≤ l := by have : (4 : ℝ) ≤ W := by exact_mod_cast hW4
                         linarith
  set K := l ^ 10 with hK
  have hK1 : 1 ≤ K := one_le_pow₀ hl1
  have hKX : K ^ 2 ≤ X := by
    have e : K ^ 2 = l ^ 20 := by rw [hK]; ring
    rw [e]; linarith
  have hdiff := norm_sumL_sub_sLam_le (L := L) hW0 hb1 hbW' hcop hWL hbX ξ
  set S' := ∑ m ∈ range ((X - b) / W + 1),
    (((W : ℝ) / (Nat.totient W))⁻¹ * LambdaL L (W * m + b) - 1 : ℝ) * eAdd (m * ξ)
  have htri : ‖S'‖ ≤ ‖sLam W b ((X - b) / W + 1) ξ‖ + 2 * √(X : ℝ) * l := by
    have := norm_sub_norm_le S' (sLam W b ((X - b) / W + 1) ξ)
    linarith
  by_cases hP : ∃ ρ : ℚ, (ρ.den : ℝ) ≤ K ∧ |ξ - ρ| ≤ W * K / X
  · obtain ⟨ρ, hden, hclose⟩ := hP
    have hE : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ K → ∀ s < q, ∀ x : ℝ, 0 ≤ x → x ≤ X →
        Nat.Coprime (W * s + b) q →
        |psiRes (W * q) ((W * s + b : ℕ) : ZMod (W * q)) x - x / (W * q).totient| ≤ Cs' * X / l ^ 22 := by
      intro q hq hqK s _ x hx0 hxX hcq
      have hWq1 : 1 ≤ W * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hW0.ne' (by omega))
      have hWqB : ((W * q : ℕ) : ℝ) ≤ l ^ 11 := by
        push_cast
        calc (W : ℝ) * q ≤ l * K := by gcongr
          _ = l ^ 11 := by rw [hK]; ring
      have hunit : IsUnit ((W * s + b : ℕ) : ZMod (W * q)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact Nat.Coprime.mul_right ((Nat.coprime_mul_left_add_left b W s).mpr hcop) hcq
      refine (hsw X hXs (W * q) hWq1 hWqB _ hunit x hx0 hxX).trans ?_
      have : 0 ≤ (X : ℝ) / l ^ 22 := by positivity
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
    have hE0 : 0 ≤ Cs' * X / l ^ 22 := by positivity
    have hm := norm_sLam_major hW0 hb1 hbW' hcop hL0 hWL ((le_max_right _ _).trans hX) hK1 hE0 hE ρ hden hclose
    calc ‖S'‖ ≤ ‖sLam W b ((X - b) / W + 1) ξ‖ + 2 * √(X : ℝ) * l := htri
      _ ≤ X / (W * L) + 1 / L + 14 * K ^ 2 * (Cs' * X / l ^ 22 + 3 * W * K + l + 1) +
          2 * √(X : ℝ) * l := by gcongr
      _ ≤ (2 / L) * (X / W) := hmaj
  · push Not at hP
    have hfar : ∀ ρ : ℚ, (ρ.den : ℝ) ≤ K → W * K / X < |ξ - ρ| := hP
    have hm := norm_sLam_minor hC0 hC hW0 hb1 hbW' hbX hK1 hKX hfar
    calc ‖S'‖ ≤ ‖sLam W b ((X - b) / W + 1) ξ‖ + 2 * √(X : ℝ) * l := htri
      _ ≤ C * (2 * ((X : ℝ) / √K) + (X : ℝ) ^ (4 / 5 : ℝ)) * l ^ 4 + X / (2 * W * K) +
          2 * √(X : ℝ) * l := by gcongr
      _ ≤ (2 / L) * (X / W) := hmin

/-- **The main theorem from Siegel–Walfisz and Vinogradov** (both proved in Tau Ceti up to the
Siegel–Walfisz statement itself): every 3-colouring of the primes has `θ ≥ 1/3 + γ_R`. -/
theorem targetR_of_SW_vino (hSW : SWBound) (hV : VinoBound) : MainTheorem gammaR :=
  targetR_of_lemmaP (lemmaP_of_SW_vino hSW hV)

end RamseyGoldbach
