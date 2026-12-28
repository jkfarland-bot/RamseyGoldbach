/-
Vaughan's identity, the first step toward Vinogradov's minor-arc bound (Lemma P's minor arcs).
-/
module

public import Mathlib

@[expose] public section

namespace RamseyGoldbach

open ArithmeticFunction

/-- `f` truncated to `n ≤ U`. -/
def truncLe (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

/-- `f` truncated to `n > U`. -/
def truncGt (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then 0 else f n, by simp⟩

theorem truncLe_add_truncGt (f : ArithmeticFunction ℝ) (U : ℕ) : truncLe f U + truncGt f U = f := by
  ext n
  rw [add_apply]
  show (if n ≤ U then f n else 0) + (if n ≤ U then 0 else f n) = f n
  split_ifs <;> simp

/-- **Vaughan's identity**, as an identity of arithmetic functions: with `M = μ_{≤U}`, `M' = μ_{>U}`,
`A = Λ_{≤V}`, `F = Λ_{>V}`: `F = M * log − M * A * ζ + M' * F * ζ`. -/
theorem vaughan (U V : ℕ) :
    truncGt vonMangoldt V = truncLe (moebius : ArithmeticFunction ℝ) U * ArithmeticFunction.log
      - truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V * (zeta : ArithmeticFunction ℝ)
      + truncGt (moebius : ArithmeticFunction ℝ) U * truncGt vonMangoldt V * (zeta : ArithmeticFunction ℝ) := by
  have hL : (ArithmeticFunction.log : ArithmeticFunction ℝ) = (truncLe vonMangoldt V + truncGt vonMangoldt V) * (zeta : ArithmeticFunction ℝ) := by
    rw [truncLe_add_truncGt, vonMangoldt_mul_zeta]
  have hμ : (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = 1 := coe_moebius_mul_coe_zeta
  have hM := truncLe_add_truncGt (moebius : ArithmeticFunction ℝ) U
  rw [hL]
  calc truncGt vonMangoldt V = truncGt vonMangoldt V * ((moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) := by
        rw [hμ, mul_one]
    _ = truncGt vonMangoldt V * ((truncLe (moebius : ArithmeticFunction ℝ) U + truncGt (moebius : ArithmeticFunction ℝ) U) *
          (zeta : ArithmeticFunction ℝ)) := by rw [hM]
    _ = _ := by ring

/-- Vaughan's identity pointwise: for `n > V`, `Λ(n) = (M * log)(n) − (M * A * ζ)(n) + (M' * F * ζ)(n)`. -/
theorem vaughan_apply (U V n : ℕ) (hn : V < n) :
    vonMangoldt n = (truncLe (moebius : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n
      - (truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V * (zeta : ArithmeticFunction ℝ)) n
      + (truncGt (moebius : ArithmeticFunction ℝ) U * truncGt vonMangoldt V * (zeta : ArithmeticFunction ℝ)) n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan U V)
  simp only [add_apply, sub_apply] at h
  rw [← h]
  simp [truncGt, Nat.not_le.mpr hn]

end RamseyGoldbach
