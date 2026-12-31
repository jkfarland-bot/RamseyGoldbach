module

public import RamseyGoldbach.KMain
public import RamseyGoldbach.KGain4

@[expose] public section

/-!
# `θ₄ > 1/4` given Green–Ruzsa (30 Dec 2026)

* `TR.targetGK_uniform`: `targetK_uniform` with the prime-free core as a hypothesis;
* `hcore_GK4 (hGR)`: the core for four colours from `KCol.prop36GK4`, smooth/rough split at `L₄ = 2²⁸`;
* **`mainTheoremK4_GR (hGR : GreenRuzsa61) : MainTheoremK 4 (1 / 4 + 333 / 10000000)`**.
-/

namespace RamseyGoldbach.TR

variable {nc : ℕ} [NeZero nc]

open Finset Real RamseyGoldbach.Fourier RamseyGoldbach.Two

set_option maxHeartbeats 4000000 in
/-- Copy of `targetK_uniform` with the prime-free core as a hypothesis `hcoreH` (instead of the
share `1/nc − 2ε − K − η^{1/2}` of `KCol.prop36_K`). -/
theorem targetGK_uniform (hR : RestrictionR) (L₁ : ℕ) {ε Kp θ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hKp : 0 < Kp) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hcoreH : ∀ L : ℕ, L₁ ≤ L → ∀ K k₀ : ℕ, 1 ≤ k₀ → k₀ ≤ K → ∀ _ : NeZero (WL L * k₀),
      ∀ (Γ : Finset (ZMod (WL L * k₀))) (g : ZMod (WL L * k₀) → Fin nc), (∀ u ∈ Γ, IsUnit u) →
      (1 - ε) * (Nat.totient (WL L * k₀) : ℝ) ≤ Γ.card →
      θ * ((evenClasses (WL L * k₀)).card : ℝ) ≤
        (#{c ∈ evenClasses (WL L * k₀) | Kp / ((WL L₁ * K : ℕ) : ℝ) * rQ c ≤ monoCountK Γ g c} : ℕ))
    (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 3 / 100) :
    ∃ L : ℕ, 3 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ XP : ℕ, LemmaPAt L XP →
      ∀ col : PrimeColouring nc, ∀ Z : ℕ, 2 * (B + XP) + 2 + ⌈30 / δ'⌉₊ ≤ Z →
        (θ - δ') * ((Z : ℝ) / 2) ≤
          (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧
            c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ) := by
  obtain ⟨C, hC0, hCg⟩ := restriction_grid hR
  have hδ0 : 0 < δ' / 10 := by positivity
  have hδ1 : δ' / 10 ≤ 1 / 100 := by linarith
  obtain ⟨p, hpδ, hpC, hpε, hpτ⟩ := exists_TRPar (C := nc * C / 3) (ε₀ := ε / (nc : ℝ) ^ 4) hδ0 hδ1 (by positivity)
    (by have : (0 : ℝ) < nc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne nc)
        positivity)
    (by have : (1 : ℝ) ≤ nc := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne nc)
        have : (1 : ℝ) ≤ (nc : ℝ) ^ 4 := one_le_pow₀ this
        rw [div_le_one (by positivity)]; linarith)
    (taufK_pos (nc := nc) hKp L₁)
  have hδ := p.hδ0
  have hδ1' := p.hδ1
  -- the level `L` and `W = W_L`
  set g : ℕ → ℕ := fun i => p.Q0 i + ⌈2 / (p.δ * p.μ i * p.τ i)⌉₊
  set R := ⌈4 / δ'⌉₊ + 4 + (range (p.I + 1)).sup g with hRdef
  set L := L₁ + R with hLdef
  have hRL : R ≤ L := Nat.le_add_left _ _
  have hgL : ∀ i ≤ p.I, g i ≤ L := fun i hi =>
    ((le_sup (f := g) (mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (by rw [hRdef]; exact Nat.le_add_left _ _)).trans hRL
  have hL1 : L₁ ≤ L := Nat.le_add_right _ _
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
  have hlev : ∀ i ≤ p.I, LevelOKK p W (X ^ 2) L X B i := by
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
  obtain ⟨i, hiI, hcount⟩ := tr_fixedK p (W := W) (M' := X ^ 2) (L := L) (X := X)
    (f := fcolK (W := W) (M' := X ^ 2) L X col) (colourParts_fcolK L X col)
    (fun q hq h => prime_dvd_WL (le_trans (by norm_num) hL4) hq h) hW2 (dvd_trans (by norm_num) (four_dvd_WL L))
    hWX hXM h2X.le (B := B) (by positivity)
    (fun b hb1 hbW hcop ξ => hXP X hXPX b hb1 hbW.le hcop ξ)
    (fcol_suppK L X col) (sum_abs_fcol_leK hXM col)
    (fun j => by
      rw [fcol_eq_liftGK, hpC]
      have : (0 : ℝ) < nc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne nc)
      rw [show 3 * ((nc : ℝ) * C / 3) / nc = C by field_simp]
      exact sum_norm_ft_cube_le hCg hWX2 (by omega) (Fcol_suppK L X col j) (Fcol_abs_leK L X col j))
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
    (θ := θ) hθ0
    (fun i hi k₀ hk1 hkQ inst Γ g' hΓ hcard => by
      rw [hpτ, taufK_spec]
      have hn4 : (nc : ℝ) ^ 4 * p.ε₀ = ε := by
        have : (0 : ℝ) < nc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne nc)
        rw [hpε]; field_simp
      have := hcoreH L hL1 (p.Q0 i + 1) k₀ hk1 (by omega) inst Γ g' hΓ
        (hn4 ▸ hcard)
      exact this)
  -- the count
  set F := (range (2 * X)).filter fun N : ℕ => Even N ∧
    p.cstar i * X ≤ ∑ j, rconv (fcolK (W := W) (M' := X ^ 2) L X col j) (N : ZMod (W * X ^ 2))
  have hFT : F.card ≤ #((range (Z + 1)).filter (fun N : ℕ => Even N ∧
      c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) := by
    refine card_le_card fun N hN => ?_
    obtain ⟨hN1, hN2, hN3⟩ := mem_filter.mp hN
    have hN1' := mem_range.mp hN1
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), hN2, ?_⟩
    have hci : c ≤ p.cstar i / 2 := by
      rw [hcdef]; gcongr; exact inf'_le _ (mem_range.mpr hiI)
    exact rMono_ge_of_rconvK h2X hN1' col hcpos.le hci hN3
  have hFr : (F.card : ℝ) ≤ (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧
      c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ) := by exact_mod_cast hFT
  refine le_trans ?_ (hcount.trans hFr)
  -- arithmetic
  have hZX : (Z : ℝ) ≤ 2 * X + 1 := by
    have : Z ≤ 2 * X + 1 := by omega
    exact_mod_cast this
  have hXZ : 2 * (X : ℝ) ≤ Z := by
    have : 2 * X ≤ Z := by omega
    exact_mod_cast this
  have hZδ : 30 / δ' ≤ (Z : ℝ) := by
    have h1 : 30 / δ' ≤ (⌈30 / δ'⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈30 / δ'⌉₊ : ℝ) ≤ Z := by exact_mod_cast (show ⌈30 / δ'⌉₊ ≤ Z by omega)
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
  have h1 : θ * A * e ≤ X * (δ' / 2) := by
    have : θ * A ≤ 1 * X := mul_le_mul hθ1 hAX hA0 (by norm_num)
    have := mul_le_mul this he he0 (by positivity)
    linarith
  have h2 : θ * A ≥ θ * X - 3 * (δ' / 10) * X - 1 := by
    have : θ * (3 * (δ' / 10) * X) ≤ 1 * (3 * (δ' / 10) * X) :=
      mul_le_mul_of_nonneg_right hθ1 (by positivity)
    have e1 : θ * A = θ * X - θ * (3 * (δ' / 10) * X) - θ := by rw [hAdef]; ring
    linarith
  have h3 : θ * X ≥ θ * (Z / 2) - 1 / 2 := by
    have : θ * ((Z : ℝ) / 2) ≤ θ * (X + 1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h4 : δ' * X ≤ δ' * (Z / 2) := mul_le_mul_of_nonneg_left (by linarith) hδ'0.le
  have h5 : 3 / 2 ≤ δ' / 20 * Z := by
    rw [div_le_iff₀ hδ'0] at hZδ; nlinarith
  have e2 : θ * A * (1 - e) = θ * A - θ * A * e := by ring
  rw [e2]
  have e3 : (θ - δ') * ((Z : ℝ) / 2) = θ * (Z / 2) - δ' * (Z / 2) := by ring
  rw [e3]
  linarith


end RamseyGoldbach.TR

namespace RamseyGoldbach

open Finset Sparse TR

/-- **The prime-free core at `Q = W_L k₀` for four colours, given Green–Ruzsa** (share
`1/4 + gammaK4`, threshold `KpK4 / (W_{L₄} K)`). -/
theorem hcore_GK4 (hGR : GreenRuzsa61) {L : ℕ} (hL : L4 ≤ L) (K : ℕ) :
    ∀ k₀ : ℕ, 1 ≤ k₀ → k₀ ≤ K → ∀ _ : NeZero (WL L * k₀),
      ∀ (Γ : Finset (ZMod (WL L * k₀))) (g : ZMod (WL L * k₀) → Fin 4), (∀ u ∈ Γ, IsUnit u) →
      (1 - eps0K4) * (Nat.totient (WL L * k₀) : ℝ) ≤ Γ.card →
      (1 / 4 + gammaK4) * ((evenClasses (WL L * k₀)).card : ℝ) ≤
        (#{c ∈ evenClasses (WL L * k₀) | KpK4 / ((WL L4 * K : ℕ) : ℝ) * rQ c ≤
          TR.monoCountK Γ g c} : ℕ) := by
  intro k₀ hk1 hkK _ Γ g hΓ hcard
  have hL4 : 2 ≤ L4 := by norm_num [L4]
  obtain ⟨s, r, hsr, hs, hr⟩ := smooth_rough k₀ L4 (by omega)
  set R := ∏ l ∈ (Ioc L4 L).filter Nat.Prime, l
  have hsplit := WL_split hL4 hL
  have hs0 : s ≠ 0 := by rintro rfl; simp at hsr; omega
  have hr0 : r ≠ 0 := by rintro rfl; simp at hsr; omega
  have hQ : WL L4 * s * (R * r) = WL L * k₀ := by rw [hsplit, hsr]; ring
  have hsmooth : ∀ q, q.Prime → q ∣ WL L4 * s → q ≤ L4 := by
    intro q hq h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact prime_dvd_WL hL4 hq h
    · exact hs q hq h
  have hrough : ∀ q, q.Prime → q ∣ R * r → L4 < q := by
    intro q hq h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact prime_dvd_rough hq h
    · exact hr q hq h
  have hcop : Nat.Coprime (WL L4 * s) (R * r) := by
    refine Nat.coprime_of_dvd fun q hq h1 h2 => ?_
    have := hsmooth q hq h1; have := hrough q hq h2; omega
  have hsk : s ≤ k₀ := Nat.le_of_dvd (by omega) ⟨r, hsr⟩
  exact KCol.prop36GK4 hGR (WL L * k₀) (WL L4 * s) (R * r) (WL L4 * K) inferInstance hQ hcop
    (dvd_mul_of_dvd_left (four_dvd_WL L4) s) (Nat.mul_le_mul_left _ (hsk.trans hkK))
    (fun p hp => hsmooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    (fun p hp => hrough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    Γ g hΓ hcard

/-- **`θ₄ ≥ 1/4 + gammaK4`, Main Theorem form, given Green–Ruzsa Prop. 6.1.** -/
theorem mainTheoremK4_gammaK4 (hGR : GreenRuzsa61) : MainTheoremK 4 (1 / 4 + gammaK4) := by
  intro δ' h0 h1
  have hG := gammaK4_pos
  have hG1 : gammaK4 ≤ 1 / 1000 := by
    have := G0K4_le; have := G0K4_nonneg; unfold gammaK4; linarith
  have hε : 0 < eps0K4 := by have := G0K4_pos; unfold eps0K4; positivity
  have hε1 : eps0K4 ≤ 1 := by have := G0K4_le; unfold eps0K4; linarith
  have hKp : 0 < KpK4 := by have := G0K4_pos; unfold KpK4; positivity
  obtain ⟨L, hL3, c, hc, B, hB⟩ := TR.targetGK_uniform (nc := 4) restrictionR L4 (ε := eps0K4)
    (Kp := KpK4) (θ := 1 / 4 + gammaK4) hε hε1 hKp (by linarith) (by linarith)
    (fun L hL K => hcore_GK4 hGR hL K) δ' h0 h1
  obtain ⟨XP, hXP⟩ := lemmaP L hL3
  exact ⟨c, hc, 2 * (B + XP) + 2 + ⌈30 / δ'⌉₊, fun col Z hZ => hB XP hXP col Z hZ⟩

/-- `MainTheoremK k` is monotone in the constant. -/
theorem mainTheoremK_mono {k : ℕ} {θ θ' : ℝ} (h : MainTheoremK k θ) (hθ : θ' ≤ θ) :
    MainTheoremK k θ' := by
  intro δ' h0 h1
  obtain ⟨c, hc, Z₀, hZ⟩ := h δ' h0 h1
  refine ⟨c, hc, Z₀, fun col Z hZ₀ => le_trans ?_ (hZ col Z hZ₀)⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **`θ₄ ≥ 1/4 + 3.33·10⁻⁵`, given Green–Ruzsa Prop. 6.1** (`GreenRuzsa61`, a hypothesis). -/
theorem mainTheoremK4_GR (hGR : GreenRuzsa61) : MainTheoremK 4 (1 / 4 + 333 / 10000000) :=
  mainTheoremK_mono (mainTheoremK4_gammaK4 hGR) (by linarith [gammaK4_ge])

end RamseyGoldbach
