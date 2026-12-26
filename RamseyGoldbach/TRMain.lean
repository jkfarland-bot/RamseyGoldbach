/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import RamseyGoldbach.TRColour

/-!
# The formalization target: `(R) → Lemma P → MainTheorem γ`

`target : Target`. The two analytic inputs enter only as hypotheses: `RestrictionR` gives the cube
bound for the colour parts (`restriction_grid`, `sum_norm_ft_cube_le`); `LemmaP` gives
`FibreUniform` at `W = W_L`. The prime-free core is `prop36` (through `hcore_of_prop36`), the
transfer is `tr_fixed`, and the constants are `exists_TRPar`.
-/

namespace RamseyGoldbach.TR

open Finset Real Fourier

/- `PiL L1` and `L1` are closed terms that Lean must never try to evaluate (a product over the
primes up to `1.86 · 10²³`); some defeq checks on strict inequalities otherwise attempt it. -/
attribute [local irreducible] PiL L1

theorem two_le_WL (L : ℕ) : 2 ≤ WL L := by
  have h4 := four_dvd_WL L
  have := Nat.le_of_dvd (WL_pos L) h4
  omega

theorem prime_dvd_WL_of_le {L q : ℕ} (hq : q.Prime) (hqL : q ≤ L) : q ∣ WL L := by
  unfold WL
  rcases lt_or_ge q 3 with h | h
  · have : q = 2 := by have := hq.two_le; omega
    subst this
    exact dvd_mul_of_dvd_left (by norm_num) _
  · exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h, hqL⟩, hq⟩)) _

theorem WL_ge {L : ℕ} (hL : 4 ≤ L) : L ≤ WL L := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (L / 2) (by omega)
  have hpL : p ≤ L := by omega
  have hp3 : 3 ≤ p := by omega
  have hdvd : p ∣ ∏ l ∈ (Icc 3 L).filter Nat.Prime, l :=
    dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3, hpL⟩, hp⟩)
  have hle := Nat.le_of_dvd (prod_pos fun l hl => (mem_filter.mp hl).2.pos) hdvd
  unfold WL
  omega

theorem eps0_pos : 0 < eps0 := by
  unfold eps0 cPrime; have := PiL_L1_ge; positivity

theorem eps0_le_one : eps0 ≤ 1 := by
  unfold eps0 cPrime; have := PiL_le_one L1; have := PiL_nonneg L1; nlinarith

theorem tauD_pos (D : ℕ) (hD : 0 < D) : 0 < tauD D := by
  unfold tauD Kpop cPrime; have := PiL_L1_ge
  have : (0 : ℝ) < D := by exact_mod_cast hD
  positivity

theorem gammaR_nonneg : 0 ≤ gammaR := by
  unfold gammaR cPrime; have := PiL_nonneg L1; positivity

theorem gammaR_le : gammaR ≤ 1 / 6 := by
  unfold gammaR cPrime; have := PiL_le_one L1; have := PiL_nonneg L1; nlinarith

/-- From `cstar X ≤ Σ_j f_j ⋆ f_j(N)` to the counting function of the Main Theorem. -/
theorem rMono_ge_of_rconv {W M' L X N : ℕ} [NeZero W] [NeZero M'] (h2X : 2 * X < W * M')
    (hN : N < 2 * X) (col : PrimeColouring 3) {c cs : ℝ} (hc : 0 ≤ c) (hcs : c ≤ cs / 2)
    (h : cs * X ≤ ∑ j, rconv (fcol (W := W) (M' := M') L X col j) (N : ZMod (W * M'))) :
    c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ) := by
  have hS := sum_rconv_fcol_le (L := L) (h2X := h2X) (N := N) (by omega) col
  rcases eq_or_ne (Real.log (N : ℝ)) 0 with h0 | h0
  · rw [h0]; simp
  · have hl : 0 < Real.log (N : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hl]
    have hN' : (N : ℝ) ≤ 2 * X := by exact_mod_cast hN.le
    have hcs0 : 0 ≤ cs := by linarith
    calc c * (N : ℝ) ≤ cs / 2 * (2 * X) := mul_le_mul hcs hN' (Nat.cast_nonneg _) (by linarith)
      _ = cs * X := by ring
      _ ≤ _ := h.trans hS
      _ = (rMono col N : ℝ) * Real.log (N : ℝ) ^ 2 := by ring

/-- `τ_f(K) = τ(W_{L₁} (K + 1))`, the core constant at cofactor bound `K`. -/
noncomputable def tauf (K : ℕ) : ℝ := tauD (WL L1 * (K + 1))

theorem tauf_pos (K : ℕ) : 0 < tauf K :=
  tauD_pos (WL L1 * (K + 1)) (Nat.mul_pos (WL_pos L1) (by omega : 0 < K + 1))

/-- Lemma P at one level `L`, with threshold `XP`. -/
def LemmaPAt (L XP : ℕ) : Prop :=
  ∀ X : ℕ, XP ≤ X → ∀ b : ℕ, 1 ≤ b → b ≤ WL L → Nat.Coprime b (WL L) →
    ∀ ξ : ℝ,
      ‖∑ m ∈ range ((X - b) / WL L + 1),
          (((WL L : ℝ) / (Nat.totient (WL L)))⁻¹ * LambdaL L (WL L * m + b) - 1 : ℝ) * eAdd (m * ξ)‖ ≤
        (2 / L) * ((X : ℝ) / WL L)

set_option maxHeartbeats 4000000 in
/-- **The threshold depends on Lemma P only through one number.** Given `(R)` and `δ'`, there are
a level `L`, a constant `c > 0` and a number `B`, given by explicit formulas in `δ'` and the
restriction constant, such that whenever Lemma P holds at level `L` beyond `XP`, every
`Z ≥ 2(B + XP) + 2 + ⌈3/δ'⌉` satisfies the count of the Main Theorem with `γ = gammaR`. -/
theorem targetR_uniform (hR : RestrictionR) (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 3 / 100) :
    ∃ L : ℕ, 3 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ XP : ℕ, LemmaPAt L XP →
      ∀ col : PrimeColouring 3, ∀ Z : ℕ, 2 * (B + XP) + 2 + ⌈3 / δ'⌉₊ ≤ Z →
        (1 / 3 + gammaR - δ') * ((Z : ℝ) / 2) ≤
          (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧
            c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ) := by
  obtain ⟨C, hC0, hCg⟩ := restriction_grid hR
  have hδ0 : 0 < δ' / 10 := by positivity
  have hδ1 : δ' / 10 ≤ 1 / 100 := by linarith
  obtain ⟨p, hpδ, hpC, hpε, hpτ⟩ := exists_TRPar hδ0 hδ1 hC0 eps0_pos eps0_le_one tauf_pos
  have hδ := p.hδ0
  have hδ1' := p.hδ1
  -- the level `L` and `W = W_L`
  set g : ℕ → ℕ := fun i => p.Q0 i + ⌈2 / (p.δ * p.μ i * p.τ i)⌉₊
  set R := ⌈4 / δ'⌉₊ + 4 + (range (p.I + 1)).sup g with hRdef
  set L := L1 + R with hLdef
  have hRL : R ≤ L := Nat.le_add_left _ _
  have hgL : ∀ i ≤ p.I, g i ≤ L := fun i hi =>
    ((le_sup (f := g) (mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (by rw [hRdef]; exact Nat.le_add_left _ _)).trans hRL
  have hL1 : L1 ≤ L := Nat.le_add_right _ _
  have hL4 : 4 ≤ L := le_trans (by rw [hRdef]; omega) hRL
  have hLQ : ∀ i ≤ p.I, p.Q0 i ≤ L := fun i hi => le_trans (Nat.le_add_right _ _) (hgL i hi)
  have hLμ : ∀ i ≤ p.I, 2 / (p.δ * p.μ i * p.τ i) ≤ (L : ℝ) := fun i hi => by
    have := hgL i hi
    have h1 : 2 / (p.δ * p.μ i * p.τ i) ≤ (⌈2 / (p.δ * p.μ i * p.τ i)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / (p.δ * p.μ i * p.τ i)⌉₊ : ℝ) ≤ L := by
      exact_mod_cast (le_trans (Nat.le_add_left _ _) this)
    linarith
  set W := WL L with hWdef
  haveI : NeZero W := ⟨(WL_pos L).ne'⟩
  have hW2 : 2 ≤ W := two_le_WL L
  have hWL : (L : ℝ) ≤ W := by exact_mod_cast WL_ge hL4
  have hWδ : 4 / δ' ≤ (W : ℝ) := by
    have h1 : 4 / δ' ≤ (⌈4 / δ'⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / δ'⌉₊ : ℝ) ≤ L := by
      exact_mod_cast (le_trans (by rw [hRdef]; omega) hRL)
    linarith
  have hWr : (0 : ℝ) < W := by exact_mod_cast (WL_pos L)
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from lt_of_lt_of_le (by norm_num) hL4)
  refine ⟨L, by omega, ?_⟩
  -- the scale threshold
  set xr : ℕ → ℝ := fun i => (W : ℝ) / p.τ i + (W : ℝ) / p.h i +
    (W : ℝ) * (2 * (p.Q0 i : ℝ) + 6) / p.δ + (W : ℝ) * (p.Q0 i : ℝ) / (2 * p.δ) +
    (p.Q0 i : ℝ) * (2 * p.h i + 1) with hxr
  set x1 : ℕ → ℕ := fun i => ⌈xr i⌉₊ + p.Q0 i with hx1def
  -- the constant
  have hI0 : (range p.I).Nonempty := ⟨0, mem_range.mpr p.hI⟩
  set c := (range p.I).inf' hI0 p.cstar / 2 with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]
    have : 0 < (range p.I).inf' hI0 p.cstar := (lt_inf'_iff hI0).mpr fun i _ => p.cstar_pos i
    positivity
  set B := (range (p.I + 1)).sup x1 + W + 10 with hB
  refine ⟨c, hcpos, B, fun XP hXP col Z hZ => ?_⟩
  set X₁ := B + XP with hX₁
  have hx1 : ∀ i ≤ p.I, x1 i + 10 ≤ X₁ := fun i hi => by
    have h : x1 i ≤ (range (p.I + 1)).sup x1 := le_sup (f := x1) (mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [hX₁, hB]; omega
  set X := Z / 2 with hXdef
  have hXX1 : X₁ ≤ X := by omega
  have hX10 : 10 ≤ X := by omega
  have hWX : W ≤ X := by rw [hX₁, hB] at hXX1; omega
  have hXPX : XP ≤ X := by rw [hX₁] at hXX1; omega
  have hXr : (10 : ℝ) ≤ X := by exact_mod_cast hX10
  have hWXr : (W : ℝ) ≤ X := by exact_mod_cast hWX
  haveI : NeZero (X ^ 2) := ⟨by positivity⟩
  have hXsq : X < X ^ 2 := by nlinarith
  have hWX2 : X ^ 2 ≤ W * X ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hXM : X < W * X ^ 2 := lt_of_lt_of_le hXsq hWX2
  have h2X : 2 * X < W * X ^ 2 := by nlinarith
  have hYX : (X : ℝ) / W ≤ X := div_le_self (by positivity) (by exact_mod_cast (WL_pos L))
  have hY0 : (0 : ℝ) < X / W := by positivity
  -- per-level consequences of `X ≥ X₁`
  have hxi : ∀ i ≤ p.I, xr i ≤ X ∧ p.Q0 i + 10 ≤ X := by
    intro i hi
    have h1 := hx1 i hi
    have h2 := Nat.le_ceil (xr i)
    have h3 : ⌈xr i⌉₊ ≤ x1 i := Nat.le_add_right _ _
    have h4 : (⌈xr i⌉₊ : ℝ) ≤ X := by exact_mod_cast (h3.trans (by omega))
    refine ⟨h2.trans h4, ?_⟩
    have : p.Q0 i ≤ x1 i := Nat.le_add_left _ _
    omega
  have hterms : ∀ i ≤ p.I, (W : ℝ) / p.τ i ≤ X ∧ (W : ℝ) / p.h i ≤ X ∧
      (W : ℝ) * (2 * (p.Q0 i : ℝ) + 6) / p.δ ≤ X ∧ (W : ℝ) * (p.Q0 i : ℝ) / (2 * p.δ) ≤ X ∧
      (p.Q0 i : ℝ) * (2 * p.h i + 1) ≤ X := by
    intro i hi
    have h : xr i ≤ X := (hxi i hi).1
    simp only [hxr] at h
    have a1 : 0 ≤ (W : ℝ) / p.τ i := by have := p.hτ0 i; positivity
    have a2 : 0 ≤ (W : ℝ) / p.h i := by have := p.hh i; positivity
    have a3 : 0 ≤ (W : ℝ) * (2 * (p.Q0 i : ℝ) + 6) / p.δ := by positivity
    have a4 : 0 ≤ (W : ℝ) * (p.Q0 i : ℝ) / (2 * p.δ) := by positivity
    have a5 : 0 ≤ (p.Q0 i : ℝ) * (2 * p.h i + 1) := by have := p.hh i; positivity
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  set B : ℝ := 2 / L * ((X : ℝ) / W) with hBdef
  have hlev : ∀ i ≤ p.I, LevelOK p W (X ^ 2) L X B i := by
    intro i hi
    have hτ := p.hτ0 i
    have hμ := p.μ_pos i
    obtain ⟨t1, -, -, -, -⟩ := hterms i hi
    refine ⟨?_, ?_, ?_⟩
    · show 1 ≤ p.τ i * ((X : ℝ) / W)
      rw [div_le_iff₀ hτ] at t1
      rw [mul_div_assoc', le_div_iff₀ hWr]; linarith
    · show 2 * (p.τ i * ((X : ℝ) / W)) ≤ ((X ^ 2 : ℕ) : ℝ)
      have := p.hτ1 i
      push_cast
      have : p.τ i * ((X : ℝ) / W) ≤ X := by
        calc p.τ i * ((X : ℝ) / W) ≤ 1 * X := mul_le_mul this hYX hY0.le zero_le_one
          _ = X := one_mul _
      nlinarith
    · show B / (p.μ i * (p.τ i * ((X : ℝ) / W))) ≤ p.δ
      have h1 := hLμ i hi
      have e : B / (p.μ i * (p.τ i * ((X : ℝ) / W))) = 2 / (L * (p.μ i * p.τ i)) := by
        rw [hBdef]; field_simp
      rw [e, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h1
      nlinarith
  -- apply the fixed-scale Lemma TR
  obtain ⟨i, hiI, hcount⟩ := tr_fixed p (W := W) (M' := X ^ 2) (L := L) (X := X)
    (f := fcol (W := W) (M' := X ^ 2) L X col) (colourParts_fcol L X col)
    (fun q hq h => prime_dvd_WL (le_trans (by norm_num) hL4) hq h) hW2 (dvd_trans (by norm_num) (four_dvd_WL L))
    hWX hXM h2X.le (B := B) (by positivity)
    (fun b hb1 hbW hcop ξ => hXP X hXPX b hb1 hbW.le hcop ξ)
    (fcol_supp L X col) (sum_abs_fcol_le hXM col)
    (fun j => by
      rw [fcol_eq_liftG, hpC]
      exact sum_norm_ft_cube_le hCg hWX2 (by omega) (Fcol_supp L X col j) (Fcol_abs_le L X col j))
    (by omega) (sum_lamG_le hXM) hlev
    (fun i hi => by
      obtain ⟨-, t2, -, -, -⟩ := hterms i hi
      have hh := p.hh i
      rw [div_le_iff₀ hh] at t2
      rw [mul_div_assoc', le_div_iff₀ hWr]; linarith)
    (fun i hi q hq hqQ => prime_dvd_WL_of_le hq (hqQ.trans (hLQ i hi)))
    (fun i hi => by
      obtain ⟨-, -, -, -, t5⟩ := hterms i hi
      have hh := p.hh i
      have hfl : (⌊p.h i * ((X : ℝ) / W)⌋₊ : ℝ) ≤ p.h i * X := by
        refine (Nat.floor_le (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_left hYX hh.le
      have : ((p.Q0 i * (2 * ⌊p.h i * ((X : ℝ) / W)⌋₊ + 1) : ℕ) : ℝ) ≤ ((X ^ 2 : ℕ) : ℝ) := by
        push_cast
        have hQ0 : (0 : ℝ) ≤ p.Q0 i := Nat.cast_nonneg _
        calc (p.Q0 i : ℝ) * (2 * ⌊p.h i * ((X : ℝ) / W)⌋₊ + 1) ≤ p.Q0 i * (2 * (p.h i * X) + X) := by
              gcongr; linarith
          _ = (p.Q0 i * (2 * p.h i + 1)) * X := by ring
          _ ≤ X * X := by gcongr
          _ = (X : ℝ) ^ 2 := by ring
      exact_mod_cast this)
    (fun i hi => by
      obtain ⟨-, -, t3, -, -⟩ := hterms i hi
      rw [div_le_iff₀ hδ] at t3
      rw [mul_div_assoc', le_div_iff₀ hWr]; linarith)
    (fun i hi => by
      have h := (hxi i hi).2
      have : W * p.Q0 i ≤ W * X := Nat.mul_le_mul_left _ (by omega)
      have : W * X + X < W * X ^ 2 := by nlinarith
      omega)
    (fun i hi => by
      obtain ⟨-, -, -, t4, -⟩ := hterms i hi
      rw [div_le_iff₀ (by positivity)] at t4
      push_cast; linarith)
    (by
      have h1 : X / W ≤ X := Nat.div_le_self _ _
      have h2 : ⌈p.δ * ((X : ℝ) / W) / 2⌉₊ ≤ X := by
        refine Nat.ceil_le.mpr ?_
        have : p.δ * ((X : ℝ) / W) / 2 ≤ X / W := by nlinarith
        linarith
      nlinarith)
    (θ := 1 / 3 + gammaR) (by have := gammaR_nonneg; positivity)
    (fun i hi k₀ hk1 hkQ inst Γ g' hΓ hcard => by
      rw [hpτ]
      have := hcore_of_prop36 hL1 (p.Q0 i + 1) k₀ hk1 (by omega) inst Γ g' hΓ (hpε ▸ hcard)
      exact this)
  -- the count
  set F := (range (2 * X)).filter fun N : ℕ => Even N ∧
    p.cstar i * X ≤ ∑ j, rconv (fcol (W := W) (M' := X ^ 2) L X col j) (N : ZMod (W * X ^ 2))
  have hFT : F.card ≤ #((range (Z + 1)).filter (fun N : ℕ => Even N ∧
      c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) := by
    refine card_le_card fun N hN => ?_
    obtain ⟨hN1, hN2, hN3⟩ := mem_filter.mp hN
    have hN1' := mem_range.mp hN1
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), hN2, ?_⟩
    have hci : c ≤ p.cstar i / 2 := by
      rw [hcdef]; gcongr; exact inf'_le _ (mem_range.mpr hiI)
    exact rMono_ge_of_rconv h2X hN1' col hcpos.le hci hN3
  have hFr : (F.card : ℝ) ≤ (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧
      c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ) := by exact_mod_cast hFT
  refine le_trans ?_ (hcount.trans hFr)
  -- arithmetic
  have hθ0 : 1 / 3 ≤ 1 / 3 + gammaR := by have := gammaR_nonneg; linarith
  have hθ1 : 1 / 3 + gammaR ≤ 1 / 2 := by have := gammaR_le; linarith
  set θ := 1 / 3 + gammaR
  have hZX : (Z : ℝ) ≤ 2 * X + 1 := by
    have : Z ≤ 2 * X + 1 := by omega
    exact_mod_cast this
  have hXZ : 2 * (X : ℝ) ≤ Z := by
    have : 2 * X ≤ Z := by omega
    exact_mod_cast this
  have hZδ : 3 / δ' ≤ (Z : ℝ) := by
    have h1 : 3 / δ' ≤ (⌈3 / δ'⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈3 / δ'⌉₊ : ℝ) ≤ Z := by exact_mod_cast (show ⌈3 / δ'⌉₊ ≤ Z by omega)
    linarith
  rw [hpδ]
  set e := 2 / (W : ℝ)
  have he0 : 0 ≤ e := by positivity
  have he : e ≤ δ' / 2 := by
    show 2 / (W : ℝ) ≤ δ' / 2
    rw [div_le_iff₀ hWr]
    rw [div_le_iff₀ hδ'0] at hWδ
    nlinarith
  set A := (1 - 3 * (δ' / 10)) * X - 1 with hAdef
  have hA0 : 0 ≤ A := by
    have : (97 / 100 : ℝ) * X ≤ (1 - 3 * (δ' / 10)) * X := by gcongr; linarith
    rw [hAdef]; linarith
  have hAX : A ≤ X := by
    have : 0 ≤ 3 * (δ' / 10) * X := by positivity
    rw [hAdef]; nlinarith
  have h1 : θ * A * e ≤ (1 / 2) * X * (δ' / 2) := by
    have : θ * A ≤ (1 / 2) * X := mul_le_mul hθ1 hAX hA0 (by norm_num)
    exact mul_le_mul this he he0 (by positivity)
  have h2 : θ * A ≥ θ * X - (3 / 2) * (δ' / 10) * X - 1 / 2 := by
    have : θ * (3 * (δ' / 10) * X) ≤ (1 / 2) * (3 * (δ' / 10) * X) :=
      mul_le_mul_of_nonneg_right hθ1 (by positivity)
    have e1 : θ * A = θ * X - θ * (3 * (δ' / 10) * X) - θ := by rw [hAdef]; ring
    linarith
  have h3 : θ * X ≥ θ * (Z / 2) - 1 / 4 := by
    have : θ * ((Z : ℝ) / 2) ≤ θ * (X + 1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h4 : δ' * X ≤ δ' * (Z / 2) := mul_le_mul_of_nonneg_left (by linarith) hδ'0.le
  have h5 : 3 / 4 ≤ δ' / 4 * Z := by
    rw [div_le_iff₀ hδ'0] at hZδ; nlinarith
  have e2 : θ * A * (1 - e) = θ * A - θ * A * e := by ring
  rw [e2]
  have e3 : (θ - δ') * ((Z : ℝ) / 2) = θ * (Z / 2) - δ' * (Z / 2) := by ring
  rw [e3]
  linarith

/-- **The improved target**: `(R)` and Lemma P imply the Main Theorem with `γ = gammaR`. -/
theorem targetR : TargetR := by
  intro hR hLP δ' h0 h1
  obtain ⟨L, hL3, c, hc, B, hB⟩ := targetR_uniform hR δ' h0 h1
  obtain ⟨XP, hXP⟩ := hLP L hL3
  exact ⟨c, hc, 2 * (B + XP) + 2 + ⌈3 / δ'⌉₊, fun col Z hZ => hB XP hXP col Z hZ⟩

/-- `MainTheorem` is antitone in `γ`. -/
theorem mainTheorem_mono {γ γ' : ℝ} (h : γ ≤ γ') (hM : MainTheorem γ') : MainTheorem γ := by
  intro δ' h0 h1
  obtain ⟨c, hc, Z₀, hZ⟩ := hM δ' h0 h1
  refine ⟨c, hc, Z₀, fun col Z hZ0 => le_trans ?_ (hZ col Z hZ0)⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **The formalization target**: `(R)` and Lemma P imply the Main Theorem with `γ = gammaNote`. -/
theorem target : Target := fun hR hLP => mainTheorem_mono gammaNote_le_gammaR (targetR hR hLP)

end RamseyGoldbach.TR
