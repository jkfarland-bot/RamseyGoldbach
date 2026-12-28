/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.TRPar

@[expose] public section

/-!
# Lemma TR: the constants exist

`exists_TRPar`: for every `δ ∈ (0, 1/100]`, `C ≥ 0`, `ε₀ > 0` and positive `τ_f`, there is a
`TRPar` with these four entries. The levels are built one after another, every choice explicit
(the pair `(A, n_B)` is `(AAn, nAn)`, see `An_spec`).
-/

namespace RamseyGoldbach.TR

open Finset Real Kernel

/-- The explicit box size: `n = ⌈e⁴ k! / (c^k ε)⌉ + 1` with `k = 2d + 1`, `c = ρ²/((d+1)π²)`. -/
noncomputable def nAn (d : ℕ) (ρ ε : ℝ) : ℕ :=
  ⌈exp 4 * (2 * d + 1).factorial / ((1 / ((d + 1) * π ^ 2) * ρ ^ 2) ^ (2 * d + 1) * ε)⌉₊ + 1

/-- The explicit Gaussian parameter `A = n² / ((d+1)π²)`. -/
noncomputable def AAn (d : ℕ) (ρ ε : ℝ) : ℝ := 1 / ((d + 1) * π ^ 2) * (nAn d ρ ε : ℝ) ^ 2

/-- A large Gaussian parameter `A` with a box size `n` keeping `μ` of size `e^{-2} n^{-d}`,
given explicitly. -/
theorem An_spec (d : ℕ) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    0 ≤ AAn d ρ ε ∧ 0 < nAn d ρ ε ∧ exp (-AAn d ρ ε * ρ ^ 2) / muL d (AAn d ρ ε) (nAn d ρ ε) ^ 2 ≤ ε := by
  unfold AAn
  set t : ℝ := 1 / ((d + 1) * π ^ 2) with ht
  have hπ : 0 < π := pi_pos
  have ht0 : 0 < t := by positivity
  set c : ℝ := t * ρ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set k := 2 * d + 1
  set n : ℕ := nAn d ρ ε with hn
  replace hn : n = ⌈exp 4 * k.factorial / (c ^ k * ε)⌉₊ + 1 := rfl
  have hn1 : 1 ≤ n := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hnbig : exp 4 * k.factorial / (c ^ k * ε) < n := by
    have := Nat.le_ceil (exp 4 * k.factorial / (c ^ k * ε))
    have h2 : ((⌈exp 4 * k.factorial / (c ^ k * ε)⌉₊ : ℕ) : ℝ) + 1 = n := by rw [hn]; push_cast; ring
    linarith
  refine ⟨by positivity, by omega, ?_⟩
  -- `μ ≥ e^{-2}/n^d`
  have hexp : t * n ^ 2 * d * π ^ 2 / (n : ℝ) ^ 2 ≤ 1 := by
    rw [ht]; field_simp; nlinarith
  have hμ : exp (-2) / (n : ℝ) ^ d ≤ muL d (t * n ^ 2) n := by
    unfold muL
    gcongr
    linarith
  have hμ0 : 0 < exp (-2) / (n : ℝ) ^ d := by positivity
  have hμ2 : (exp (-2) / (n : ℝ) ^ d) ^ 2 ≤ muL d (t * n ^ 2) n ^ 2 := by gcongr
  -- `e^{-Aρ²} ≤ e^{-cn} ≤ k!/(cn)^k`
  have he1 : exp (-(t * n ^ 2) * ρ ^ 2) ≤ exp (-(c * n)) := by
    gcongr
    have : (n : ℝ) ≤ n ^ 2 := by nlinarith
    rw [hc]; nlinarith [mul_pos ht0 (sq_pos_of_pos hρ)]
  have he2 : exp (-(c * n)) ≤ k.factorial / (c * n) ^ k := by
    have h := Real.pow_div_factorial_le_exp (c * n) (le_of_lt (mul_pos hc0 hn0)) k
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hf] at h
    linarith
  calc exp (-(t * n ^ 2) * ρ ^ 2) / muL d (t * n ^ 2) n ^ 2
      ≤ (k.factorial / (c * n) ^ k) / (exp (-2) / (n : ℝ) ^ d) ^ 2 := by
        gcongr; exact he1.trans he2
    _ = exp 4 * k.factorial / (c ^ k * n) := by
        have e4 : (exp (-2)) ^ 2 = exp (-4) := by rw [← exp_natCast_mul]; norm_num
        rw [div_pow, e4, mul_pow]
        have : (n : ℝ) ^ k = n ^ d * n ^ d * n := by
          rw [show k = d + d + 1 by omega, pow_succ, pow_add]
        rw [this, exp_neg]
        field_simp
    _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hnbig
        nlinarith [pow_pos hc0 k]

/-- `An_spec` as an existence statement. -/
theorem exists_A_n (d : ℕ) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ n : ℕ, 0 < n ∧ exp (-A * ρ ^ 2) / muL d A n ^ 2 ≤ ε :=
  ⟨_, (An_spec d hρ hε).1, _, (An_spec d hρ hε).2.1, (An_spec d hρ hε).2.2⟩

section build

variable (δ C ε₀ : ℝ) (τf : ℕ → ℝ)

/-- `ζ = δ ε_G ε₀ / 48`. -/
noncomputable def ζc : ℝ := δ * εG * ε₀ / 48

/-- The number of levels. -/
noncomputable def Ic : ℕ := ⌈24 / (δ * εG * ε₀)⌉₊ + 1

/-- `n_D` at a level. -/
noncomputable def nDf (A : ℝ) (d : ℕ) : ℕ := ⌈4 * π * A * d / εS⌉₊ + 1

/-- `h` at a level. -/
noncomputable def hf (A : ℝ) (d : ℕ) (τ : ℝ) : ℝ := εS * τ / (4 * ((nDf A d ^ d : ℕ) : ℝ))

/-- `κ` at a level. -/
noncomputable def κf (A : ℝ) (d : ℕ) (τ : ℝ) : ℝ :=
  min 1 (δ * (τf (nDf A d ^ d) * hf A d τ / (96 * ((nDf A d ^ d : ℕ) : ℝ))) ^ 2 / (24 * C + 1))

/-- The free data of a level. -/
structure LD where
  d : ℕ
  A : ℝ
  nB : ℕ
  ρ : ℝ
  τ : ℝ

/-- The first level. -/
noncomputable def ld0 : LD := ⟨0, 0, 1, 0, min 1 (δ ^ 2 * muL 0 0 1 / 96)⟩

/-- `ρ` of the next level. -/
noncomputable def ρnext (l : LD) : ℝ :=
  min (κf δ C τf l.A l.d l.τ / (24 * π)) (log (1 + ζc δ ε₀ / 3) / (π * l.A * l.d + 1))

/-- The target for `e^{-Aρ²}/μ²` at the next level. -/
noncomputable def εE (l : LD) : ℝ :=
  min (κf δ C τf l.A l.d l.τ / 1728) (ζc δ ε₀ / (216 * exp (π * l.A * l.d / 2)))

/-- `d` of the next level. -/
noncomputable def dnext (l : LD) : ℕ := l.d + ⌊192 * π * C / κf δ C τf l.A l.d l.τ ^ 4⌋₊

/-- `(A, n_B)` of the next level. -/
noncomputable def Annext (l : LD) : ℝ × ℕ :=
  (AAn (dnext δ C τf l) (ρnext δ C ε₀ τf l) (εE δ C ε₀ τf l),
    nAn (dnext δ C τf l) (ρnext δ C ε₀ τf l) (εE δ C ε₀ τf l))

/-- The next level. -/
noncomputable def ldnext (l : LD) : LD :=
  let μ' := muL (dnext δ C τf l) (Annext δ C ε₀ τf l).1 (Annext δ C ε₀ τf l).2
  ⟨dnext δ C τf l, (Annext δ C ε₀ τf l).1, (Annext δ C ε₀ τf l).2, ρnext δ C ε₀ τf l,
    min (min (l.τ / 2) (μ' / 144)) (min (ζc δ ε₀ * l.τ * μ' ^ 2 / 2880) (min 1 (δ ^ 2 * μ' / 96)))⟩

/-- All levels. -/
noncomputable def ldseq : ℕ → LD
  | 0 => ld0 δ
  | i + 1 => ldnext δ C ε₀ τf (ldseq i)

variable {δ C ε₀ τf}

theorem nDf_pos (A : ℝ) (d : ℕ) : 0 < nDf A d := Nat.succ_pos _

theorem hf_pos (A : ℝ) (d : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < hf A d τ := by
  unfold hf εS
  have : (0 : ℝ) < ((nDf A d ^ d : ℕ) : ℝ) := by exact_mod_cast pow_pos (nDf_pos A d) d
  positivity

theorem κf_pos (hδ : 0 < δ) (hC : 0 ≤ C) (hτf : ∀ K, 0 < τf K) (A : ℝ) (d : ℕ) {τ : ℝ}
    (hτ : 0 < τ) : 0 < κf δ C τf A d τ := by
  unfold κf
  have := hf_pos A d hτ
  have := hτf (nDf A d ^ d)
  have : (0 : ℝ) < ((nDf A d ^ d : ℕ) : ℝ) := by exact_mod_cast pow_pos (nDf_pos A d) d
  exact lt_min one_pos (by positivity)

theorem κf_le_one (A : ℝ) (d : ℕ) (τ : ℝ) : κf δ C τf A d τ ≤ 1 := min_le_left _ _

theorem ζc_pos (hδ : 0 < δ) (hε₀ : 0 < ε₀) : 0 < ζc δ ε₀ := by unfold ζc εG; positivity

/-- The level invariants. -/
theorem ldseq_good (hδ : 0 < δ) (hC : 0 ≤ C) (hε₀ : 0 < ε₀) (hτf : ∀ K, 0 < τf K) (i : ℕ) :
    0 ≤ (ldseq δ C ε₀ τf i).A ∧ 0 < (ldseq δ C ε₀ τf i).nB ∧ 0 ≤ (ldseq δ C ε₀ τf i).ρ ∧
    0 < (ldseq δ C ε₀ τf i).τ ∧ (ldseq δ C ε₀ τf i).τ ≤ 1 ∧
    (ldseq δ C ε₀ τf i).τ ≤ δ ^ 2 * muL (ldseq δ C ε₀ τf i).d (ldseq δ C ε₀ τf i).A
      (ldseq δ C ε₀ τf i).nB / 96 := by
  induction i with
  | zero =>
    have hμ := muL_pos 0 0 (n := 1) one_pos
    refine ⟨le_rfl, one_pos, le_rfl, lt_min one_pos (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  | succ i ih =>
    obtain ⟨hA, hn, hρ, hτ, hτ1, _⟩ := ih
    set l := ldseq δ C ε₀ τf i
    have hκ := κf_pos hδ hC hτf l.A l.d hτ
    have hζ := ζc_pos hδ hε₀
    have hρ' : 0 < ρnext δ C ε₀ τf l := by
      unfold ρnext
      have : 0 < log (1 + ζc δ ε₀ / 3) := log_pos (by linarith)
      have : 0 < π * l.A * l.d + 1 := by have := pi_pos; positivity
      exact lt_min (by have := pi_pos; positivity) (by positivity)
    have hε' : 0 < εE δ C ε₀ τf l := by unfold εE; exact lt_min (by positivity) (by positivity)
    have hspec : 0 ≤ (Annext δ C ε₀ τf l).1 ∧ 0 < (Annext δ C ε₀ τf l).2 ∧
        exp (-(Annext δ C ε₀ τf l).1 * ρnext δ C ε₀ τf l ^ 2) /
          muL (dnext δ C τf l) (Annext δ C ε₀ τf l).1 (Annext δ C ε₀ τf l).2 ^ 2 ≤ εE δ C ε₀ τf l :=
      An_spec (dnext δ C τf l) hρ' hε'
    have hμ := muL_pos (dnext δ C τf l) (Annext δ C ε₀ τf l).1 hspec.2.1
    refine ⟨hspec.1, hspec.2.1, hρ'.le, ?_, ?_, ?_⟩
    · show 0 < min (min (l.τ / 2) _) (min _ (min 1 _))
      exact lt_min (lt_min (by positivity) (div_pos hμ (by norm_num)))
        (lt_min (div_pos (mul_pos (mul_pos hζ hτ) (pow_pos hμ 2)) (by norm_num))
          (lt_min one_pos (div_pos (mul_pos (pow_pos hδ 2) hμ) (by norm_num))))
    · show min (min (l.τ / 2) _) (min _ (min 1 _)) ≤ 1
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · show min (min (l.τ / 2) _) (min _ (min 1 _)) ≤ _
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem Annext_spec (hδ : 0 < δ) (hC : 0 ≤ C) (hε₀ : 0 < ε₀) (hτf : ∀ K, 0 < τf K) (l : LD)
    (hA : 0 ≤ l.A) (hτ : 0 < l.τ) :
    0 < ρnext δ C ε₀ τf l ∧ 0 ≤ (Annext δ C ε₀ τf l).1 ∧ 0 < (Annext δ C ε₀ τf l).2 ∧
      exp (-(Annext δ C ε₀ τf l).1 * ρnext δ C ε₀ τf l ^ 2) /
        muL (dnext δ C τf l) (Annext δ C ε₀ τf l).1 (Annext δ C ε₀ τf l).2 ^ 2 ≤ εE δ C ε₀ τf l := by
  have hκ := κf_pos hδ hC hτf l.A l.d hτ
  have hζ := ζc_pos hδ hε₀
  have hρ' : 0 < ρnext δ C ε₀ τf l := by
    unfold ρnext
    have : 0 < log (1 + ζc δ ε₀ / 3) := log_pos (by linarith)
    have : 0 < π * l.A * l.d + 1 := by have := pi_pos; positivity
    exact lt_min (by have := pi_pos; positivity) (by positivity)
  have hε' : 0 < εE δ C ε₀ τf l := by unfold εE; exact lt_min (by positivity) (by positivity)
  have hspec : 0 ≤ (Annext δ C ε₀ τf l).1 ∧ 0 < (Annext δ C ε₀ τf l).2 ∧
      exp (-(Annext δ C ε₀ τf l).1 * ρnext δ C ε₀ τf l ^ 2) /
        muL (dnext δ C τf l) (Annext δ C ε₀ τf l).1 (Annext δ C ε₀ τf l).2 ^ 2 ≤ εE δ C ε₀ τf l :=
    An_spec (dnext δ C τf l) hρ' hε'
  exact ⟨hρ', hspec⟩

/-- The inequalities linking a level to the next (`hZ`, `hU`). -/
theorem ldseq_step (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hC : 0 ≤ C) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hτf : ∀ K, 0 < τf K) (i : ℕ) :
    let l := ldseq δ C ε₀ τf i
    let l' := ldseq δ C ε₀ τf (i + 1)
    let μ' := muL l'.d l'.A l'.nB
    (exp (π * l.A * l.d * l'.ρ) * (480 * l'.τ / (l.τ * μ' ^ 2)) + (exp (π * l.A * l.d * l'.ρ) - 1) +
      exp (π * l.A * l.d / 2) * (72 * exp (-l'.A * l'.ρ ^ 2) / μ' ^ 2) ≤ ζc δ ε₀) ∧
    2 * (4 * π * l'.ρ + 4 * (72 * exp (-l'.A * l'.ρ ^ 2) / μ' ^ 2) +
      24 * κf δ C τf l.A l.d l.τ * l'.τ / μ') ≤ κf δ C τf l.A l.d l.τ := by
  intro l l' μ'
  obtain ⟨hA, hn, hρ, hτ, hτ1, _⟩ := ldseq_good hδ hC hε₀ hτf i
  obtain ⟨hρ', hA', hn', hE⟩ := Annext_spec hδ hC hε₀ hτf l hA hτ
  have hκ := κf_pos hδ hC hτf l.A l.d hτ
  have hζ := ζc_pos hδ hε₀
  have hπ := pi_pos
  have hμ : 0 < μ' := muL_pos _ _ hn'
  set κ := κf δ C τf l.A l.d l.τ
  set ζ := ζc δ ε₀
  have hρ'def : l'.ρ = ρnext δ C ε₀ τf l := rfl
  have hA'def : l'.A = (Annext δ C ε₀ τf l).1 := rfl
  have hτ'def : l'.τ = min (min (l.τ / 2) (μ' / 144)) (min (ζ * l.τ * μ' ^ 2 / 2880)
    (min 1 (δ ^ 2 * μ' / 96))) := rfl
  set E := exp (-l'.A * l'.ρ ^ 2) / μ' ^ 2
  have hE1 : E ≤ κ / 1728 := hE.trans (min_le_left _ _)
  have hE2 : E ≤ ζ / (216 * exp (π * l.A * l.d / 2)) := hE.trans (min_le_right _ _)
  have hτ'1 : l'.τ ≤ μ' / 144 := by rw [hτ'def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hτ'2 : l'.τ ≤ ζ * l.τ * μ' ^ 2 / 2880 := by
    rw [hτ'def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : l'.ρ ≤ κ / (24 * π) := by rw [hρ'def]; exact min_le_left _ _
  have hρ2 : l'.ρ ≤ log (1 + ζ / 3) / (π * l.A * l.d + 1) := by rw [hρ'def]; exact min_le_right _ _
  have hζ3 : ζ ≤ 3 := by
    show ζc δ ε₀ ≤ 3
    unfold ζc εG
    have : δ * (1 / 10 ^ 6) * ε₀ ≤ (1 / 100) * (1 / 10 ^ 6) * 1 := by gcongr
    linarith
  have hx : exp (π * l.A * l.d * l'.ρ) ≤ 1 + ζ / 3 := by
    have h0 : 0 < π * l.A * l.d + 1 := by positivity
    have h1 : π * l.A * l.d * l'.ρ ≤ log (1 + ζ / 3) := by
      rw [le_div_iff₀ h0] at hρ2
      have : π * l.A * l.d * l'.ρ ≤ l'.ρ * (π * l.A * l.d + 1) := by have := hρ'.le; nlinarith
      linarith
    calc exp (π * l.A * l.d * l'.ρ) ≤ exp (log (1 + ζ / 3)) := exp_le_exp.mpr h1
      _ = 1 + ζ / 3 := exp_log (by linarith)
  have hx0 := exp_pos (π * l.A * l.d * l'.ρ)
  have he0 := exp_pos (π * l.A * l.d / 2)
  have hτ'0 : 0 ≤ l'.τ := (ldseq_good hδ hC hε₀ hτf (i + 1)).2.2.2.1.le
  refine ⟨?_, ?_⟩
  · have t1 : 480 * l'.τ / (l.τ * μ' ^ 2) ≤ ζ / 6 := by
      rw [div_le_iff₀ (by positivity)]
      have : ζ * l.τ * μ' ^ 2 / 2880 * 480 = ζ / 6 * (l.τ * μ' ^ 2) := by ring
      nlinarith
    have t1' : exp (π * l.A * l.d * l'.ρ) * (480 * l'.τ / (l.τ * μ' ^ 2)) ≤ 2 * (ζ / 6) := by
      have : 0 ≤ 480 * l'.τ / (l.τ * μ' ^ 2) := by positivity
      calc exp (π * l.A * l.d * l'.ρ) * (480 * l'.τ / (l.τ * μ' ^ 2))
          ≤ 2 * (480 * l'.τ / (l.τ * μ' ^ 2)) := by gcongr; linarith
        _ ≤ 2 * (ζ / 6) := by gcongr
    have t3 : exp (π * l.A * l.d / 2) * (72 * exp (-l'.A * l'.ρ ^ 2) / μ' ^ 2) ≤ ζ / 3 := by
      have e72 : 72 * exp (-l'.A * l'.ρ ^ 2) / μ' ^ 2 = 72 * E := mul_div_assoc _ _ _
      rw [e72]
      calc exp (π * l.A * l.d / 2) * (72 * E) ≤ exp (π * l.A * l.d / 2) *
            (72 * (ζ / (216 * exp (π * l.A * l.d / 2)))) := by gcongr
        _ = ζ / 3 := by field_simp; ring
    linarith
  · have u1 : 4 * π * l'.ρ ≤ κ / 6 := by
      rw [le_div_iff₀ (by positivity)] at hρ1; nlinarith
    have u2 : 4 * (72 * exp (-l'.A * l'.ρ ^ 2) / μ' ^ 2) ≤ κ / 6 := by
      rw [mul_div_assoc]; linarith
    have u3 : 24 * κ * l'.τ / μ' ≤ κ / 6 := by
      rw [div_le_iff₀ hμ]
      rw [le_div_iff₀ (by norm_num)] at hτ'1
      nlinarith
    linarith

set_option maxHeartbeats 1000000 in
/-- **The constants of Lemma TR exist.** -/
theorem exists_TRPar (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hC : 0 ≤ C) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hτf : ∀ K, 0 < τf K) : ∃ p : TRPar, p.δ = δ ∧ p.C = C ∧ p.ε₀ = ε₀ ∧ p.τf = τf := by
  set L := ldseq δ C ε₀ τf
  have hg := ldseq_good hδ hC hε₀ hτf
  have hst := ldseq_step hδ hδ1 hC hε₀ hε₀1 hτf
  have hζ := ζc_pos hδ hε₀
  refine ⟨{
    δ := δ, ε₀ := ε₀, C := C, ζ := ζc δ ε₀, τf := τf, I := Ic δ ε₀
    d := fun i => (L i).d, nB := fun i => (L i).nB, nD := fun i => nDf (L i).A (L i).d
    A := fun i => (L i).A, τ := fun i => (L i).τ, ρ := fun i => (L i).ρ
    h := fun i => hf (L i).A (L i).d (L i).τ, κ := fun i => κf δ C τf (L i).A (L i).d (L i).τ
    hδ0 := hδ, hδ1 := hδ1, hε₀ := hε₀, hC := hC, hτf := hτf
    hI := Nat.succ_pos _, hζ := hζ.le, hd0 := rfl, hd := fun i => rfl
    hnB := fun i => (hg i).2.1, hnD := fun i => nDf_pos _ _, hA := fun i => (hg i).1
    hτ0 := fun i => (hg i).2.2.2.1, hτ1 := fun i => (hg i).2.2.2.2.1
    hτ2 := fun i => ?_, hρ := fun i => (hg i).2.2.1, hh := fun i => hf_pos _ _ (hg i).2.2.2.1
    hκ0 := fun i => κf_pos hδ hC hτf _ _ (hg i).2.2.2.1, hκ1 := fun i => κf_le_one _ _ _
    htail := fun i _ => ?_, hZ := fun i _ => (hst i).1, hpig := ?_, hU := fun i _ => (hst i).2
    hst1 := fun i _ => ?_, hst2 := fun i _ => ?_, hTR2 := fun i _ => ?_ }, rfl, rfl, rfl, rfl⟩
  · have h : (L (i + 1)).τ ≤ (L i).τ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    show 2 * (L (i + 1)).τ ≤ (L i).τ
    linarith
  · have hμ := muL_pos (L i).d (L i).A (hg i).2.1
    show 96 * (L i).τ / (δ * muL (L i).d (L i).A (L i).nB) ≤ δ
    rw [div_le_iff₀ (mul_pos hδ hμ)]
    have := (hg i).2.2.2.2.2
    nlinarith
  · show 4 / (Ic δ ε₀ : ℝ) + 8 * ζc δ ε₀ ≤ δ * εG * ε₀ / 3
    have hG : 0 < δ * εG * ε₀ := by unfold εG; positivity
    have hI : 24 / (δ * εG * ε₀) ≤ (Ic δ ε₀ : ℝ) := by
      unfold Ic; push_cast; linarith [Nat.le_ceil (24 / (δ * εG * ε₀))]
    have hI0 : 0 < 24 / (δ * εG * ε₀) := by positivity
    have : 4 / (Ic δ ε₀ : ℝ) ≤ δ * εG * ε₀ / 6 := by
      calc 4 / (Ic δ ε₀ : ℝ) ≤ 4 / (24 / (δ * εG * ε₀)) := by gcongr
        _ = δ * εG * ε₀ / 6 := by field_simp; ring
    unfold ζc; linarith
  · show 4 * ((nDf (L i).A (L i).d ^ (L i).d : ℕ) : ℝ) * hf (L i).A (L i).d (L i).τ / (L i).τ ≤ εS
    have hτ := (hg i).2.2.2.1
    have : (0 : ℝ) < ((nDf (L i).A (L i).d ^ (L i).d : ℕ) : ℝ) := by
      exact_mod_cast pow_pos (nDf_pos _ _) _
    unfold hf
    apply le_of_eq
    field_simp
    exact mul_div_cancel_right₀ _ hτ.ne'
  · show 4 * π * (L i).A * (L i).d / (nDf (L i).A (L i).d : ℕ) ≤ εS
    have hn : (0 : ℝ) < (nDf (L i).A (L i).d : ℕ) := by exact_mod_cast nDf_pos _ _
    rw [div_le_iff₀ hn]
    have h1 : 4 * π * (L i).A * (L i).d / εS ≤ (nDf (L i).A (L i).d : ℕ) := by
      unfold nDf; push_cast; linarith [Nat.le_ceil (4 * π * (L i).A * (L i).d / εS)]
    have hS : (0 : ℝ) < εS := by unfold εS; norm_num
    rw [div_le_iff₀ hS] at h1
    linarith
  · show 24 * κf δ C τf (L i).A (L i).d (L i).τ * C ≤ δ * (τf (nDf (L i).A (L i).d ^ (L i).d) *
      hf (L i).A (L i).d (L i).τ / (96 * ((nDf (L i).A (L i).d ^ (L i).d : ℕ) : ℝ))) ^ 2
    have hκ := κf_pos hδ hC hτf (L i).A (L i).d (hg i).2.2.2.1
    have h1 : κf δ C τf (L i).A (L i).d (L i).τ ≤ δ * (τf (nDf (L i).A (L i).d ^ (L i).d) *
        hf (L i).A (L i).d (L i).τ / (96 * ((nDf (L i).A (L i).d ^ (L i).d : ℕ) : ℝ))) ^ 2 /
        (24 * C + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith

end build

end RamseyGoldbach.TR
