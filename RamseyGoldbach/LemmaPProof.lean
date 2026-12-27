/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import RamseyGoldbach.LemmaPVino
import RamseyGoldbach.TRMain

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

end RamseyGoldbach
