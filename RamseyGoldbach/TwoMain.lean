/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.SiegelWalfisz
public import RamseyGoldbach.KColours
public import RamseyGoldbach.TwoTR

@[expose] public section

/-!
# `θ₂ = 1/2`: every 2-colouring of the primes (seat A1, 28 Dec 2026)

* `mainTheoremTwo : MainTheoremTwo`: for every `δ' ∈ (0, 3/100]` there are `c > 0` and `Z₀` such that for every
  2-colouring of the primes and every `Z ≥ Z₀`, at least `(1/2 − δ')·Z/2` even `N ≤ Z` have
  `r_mono(N) ≥ c N / log² N`.
* `theta2_ge_half`: the union of the two monochromatic sumsets has lower even density `≥ 1/2`.
  With `theta2_le_half` (`KColours.lean`) this is `θ₂ = 1/2`.

Route: a 2-colouring is a 3-colouring that does not use the third colour (`liftCol`); the transference
`tr_fixed_two` then needs the local theorem only for colourings avoiding that colour (`prop36_two`), where the
box mixture gives the share `1/2 − ε − K − η^{1/2}` with free parameters.
-/

namespace RamseyGoldbach.TR

open Finset Real RamseyGoldbach.Fourier RamseyGoldbach.Two

/-- `τ_f(K) = K_p / (W_{L₁}(K + 1))`. -/
noncomputable def tauf2 (Kp : ℝ) (L₁ K : ℕ) : ℝ := Kp / ((WL L₁ * (K + 1) : ℕ) : ℝ)

theorem tauf2_pos {Kp : ℝ} (hKp : 0 < Kp) (L₁ K : ℕ) : 0 < tauf2 Kp L₁ K := by
  unfold tauf2
  have : (0 : ℝ) < ((WL L₁ * (K + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (WL_pos L₁) (by omega : 0 < K + 1)
  positivity

theorem fcol_two_zero {W M' : ℕ} [NeZero W] [NeZero M'] (L X : ℕ) {col : PrimeColouring 3}
    (hcol : ∀ n, col n ≠ 2) (x : ZMod (W * M')) : fcol (W := W) (M' := M') L X col 2 x = 0 := by
  unfold fcol; simp [hcol]

/-- **The prime-free core at `Q = W_L k₀`, two colours.** -/
theorem hcore_two {L₁ L : ℕ} (hL₁ : 2 ≤ L₁) (hL : L₁ ≤ L) {ε Kp θ : ℝ} (hKp : 0 ≤ Kp)
    (hθ : θ ≤ 1 / 2 - ε - Kp - Real.sqrt (Real.exp (s3Bound L₁) - 1)) (K : ℕ) :
    ∀ k₀ : ℕ, 1 ≤ k₀ → k₀ ≤ K → ∀ _ : NeZero (WL L * k₀),
      ∀ (Γ : Finset (ZMod (WL L * k₀))) (g : ZMod (WL L * k₀) → Fin 3), (∀ u ∈ Γ, IsUnit u) →
      (∀ u ∈ Γ, g u ≠ 2) →
      (1 - ε) * (Nat.totient (WL L * k₀) : ℝ) ≤ Γ.card →
      θ * ((evenClasses (WL L * k₀)).card : ℝ) ≤
        (#{c ∈ evenClasses (WL L * k₀) | Kp / ((WL L₁ * K : ℕ) : ℝ) * rQ c ≤ monoCount Γ g c} : ℕ) := by
  intro k₀ hk1 hkK _ Γ g hΓ hg2 hcard
  obtain ⟨s, r, hsr, hs, hr⟩ := smooth_rough k₀ L₁ (by omega)
  set R := ∏ l ∈ (Ioc L₁ L).filter Nat.Prime, l
  have hsplit := WL_split hL₁ hL
  have hs0 : s ≠ 0 := by rintro rfl; simp at hsr; omega
  have hr0 : r ≠ 0 := by rintro rfl; simp at hsr; omega
  have hQ : WL L₁ * s * (R * r) = WL L * k₀ := by rw [hsplit, hsr]; ring
  have hsmooth : ∀ q, q.Prime → q ∣ WL L₁ * s → q ≤ L₁ := by
    intro q hq h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact prime_dvd_WL hL₁ hq h
    · exact hs q hq h
  have hrough : ∀ q, q.Prime → q ∣ R * r → L₁ < q := by
    intro q hq h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact prime_dvd_rough hq h
    · exact hr q hq h
  have hcop : Nat.Coprime (WL L₁ * s) (R * r) := by
    refine Nat.coprime_of_dvd fun q hq h1 h2 => ?_
    have := hsmooth q hq h1; have := hrough q hq h2; omega
  have hsk : s ≤ k₀ := Nat.le_of_dvd (by omega) ⟨r, hsr⟩
  have h := prop36_two L₁ hL₁ (ε := ε) hKp (WL L * k₀) (WL L₁ * s) (R * r) (WL L₁ * K) inferInstance hQ hcop
    (dvd_mul_of_dvd_left (four_dvd_WL L₁) s) (Nat.mul_le_mul_left _ (hsk.trans hkK))
    (fun p hp => hrough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    Γ g hΓ hg2 hcard
  exact le_trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)) h

set_option maxHeartbeats 4000000 in
/-- The two-colour count at a fixed level, uniformly in Lemma P's threshold (copy of
`targetR_uniform` with the constants as parameters). -/
theorem targetTwo_uniform (hR : RestrictionR) (L₁ : ℕ) (hL₁ : 2 ≤ L₁) {ε Kp θ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hKp : 0 < Kp) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (hθ : θ ≤ 1 / 2 - ε - Kp - Real.sqrt (Real.exp (s3Bound L₁) - 1))
    (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 3 / 100) :
    ∃ L : ℕ, 3 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ XP : ℕ, LemmaPAt L XP →
      ∀ col : PrimeColouring 3, (∀ n, col n ≠ 2) → ∀ Z : ℕ, 2 * (B + XP) + 2 + ⌈3 / δ'⌉₊ ≤ Z →
        (θ - δ') * ((Z : ℝ) / 2) ≤
          (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧
            c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ) := by
  obtain ⟨C, hC0, hCg⟩ := restriction_grid hR
  have hδ0 : 0 < δ' / 10 := by positivity
  have hδ1 : δ' / 10 ≤ 1 / 100 := by linarith
  obtain ⟨p, hpδ, hpC, hpε, hpτ⟩ := exists_TRPar hδ0 hδ1 hC0 hε0 hε1 (tauf2_pos hKp L₁)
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
  refine ⟨c, hcpos, B, fun XP hXP col hcol Z hZ => ?_⟩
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
  obtain ⟨i, hiI, hcount⟩ := tr_fixed_two p (W := W) (M' := X ^ 2) (L := L) (X := X)
    (f := fcol (W := W) (M' := X ^ 2) L X col) (colourParts_fcol L X col) (fcol_two_zero L X hcol)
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
    (θ := θ) hθ0
    (fun i hi k₀ hk1 hkQ inst Γ g' hΓ hg2 hcard => by
      rw [hpτ]
      have := hcore_two hL₁ hL1 hKp.le hθ (p.Q0 i + 1) k₀ hk1 (by omega) inst Γ g' hΓ hg2
        (hpε ▸ hcard)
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

end RamseyGoldbach.TR

namespace RamseyGoldbach

open Finset Real

/-- The sparse error `η^{1/2}` tends to `0` with `L₁`. -/
theorem exists_L1 {η : ℝ} (hη : 0 < η) :
    ∃ L₁ : ℕ, 2 ≤ L₁ ∧ Real.sqrt (Real.exp (s3Bound L₁) - 1) ≤ η := by
  set n := ⌈1 / η ^ 2⌉₊ + 1 with hn
  refine ⟨2 * n, by omega, ?_⟩
  have hk : (2 * n + 1) / 2 = n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnη : 1 / η ^ 2 ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (1 / η ^ 2)
    have h2 : ((⌈1 / η ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (show ⌈1 / η ^ 2⌉₊ ≤ n by omega)
    linarith
  have hs0 : 0 ≤ s3Bound (2 * n) := by unfold s3Bound; positivity
  have hs : s3Bound (2 * n) ≤ 1 / (4 * n) := by
    unfold s3Bound; rw [hk]
    have h3 : 1 / (n : ℝ) ^ 3 ≤ 1 / n := by
      apply one_div_le_one_div_of_le hn0
      have := mul_nonneg (mul_nonneg hn0.le (by linarith : (0 : ℝ) ≤ n - 1)) (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
      nlinarith
    have h2 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / n := by
      apply one_div_le_one_div_of_le hn0
      nlinarith
    have e : (1 : ℝ) / (4 * n) = 1 / 8 * (1 / n + 1 / n) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (add_le_add h3 h2) (by norm_num)
  have hquarter : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hexp := exp_le_one_add_two_mul hs0 (by linarith)
  have hinv : 1 / (n : ℝ) ≤ η ^ 2 := by
    rw [div_le_iff₀ hn0]
    rw [div_le_iff₀ (by positivity)] at hnη
    nlinarith
  have e2 : (1 : ℝ) / (4 * n) = 1 / 4 * (1 / n) := by field_simp
  apply sqrt_le_of_le_sq hη.le
  nlinarith

theorem liftCol_ne_two (col : PrimeColouring 2) (n : ℕ) :
    liftCol (by norm_num : 2 ≤ 3) col n ≠ 2 := by
  intro h
  have h1 := (col n).isLt
  have h2 := congrArg Fin.val h
  simp [liftCol] at h2
  omega

theorem rMono_liftCol {m k : ℕ} (h : m ≤ k) (col : PrimeColouring m) (N : ℕ) :
    rMono (liftCol h col) N = rMono col N := by
  simp only [rMono, liftCol, (Fin.castLE_injective h).eq_iff]

/-- The two-colour count for 3-colourings that do not use the third colour. -/
theorem mainTwo_lifted : ∀ δ' : ℝ, 0 < δ' → δ' ≤ 3 / 100 → ∃ c : ℝ, 0 < c ∧ ∃ Z₀ : ℕ,
    ∀ col : PrimeColouring 3, (∀ n, col n ≠ 2) → ∀ Z : ℕ, Z₀ ≤ Z →
    (1 / 2 - δ') * ((Z : ℝ) / 2) ≤
      (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧
        c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ) := by
  intro δ' h0 h1
  obtain ⟨L₁, hL₁, hη⟩ := exists_L1 (η := δ' / 4) (by positivity)
  obtain ⟨L, hL3, c, hc, B, hB⟩ := TR.targetTwo_uniform restrictionR L₁ hL₁ (ε := δ' / 8) (Kp := δ' / 8)
    (θ := 1 / 2 - δ' / 2) (by positivity) (by linarith) (by positivity) (by linarith) (by linarith)
    (by linarith) (δ' / 2) (by positivity) (by linarith)
  obtain ⟨XP, hXP⟩ := lemmaP L hL3
  refine ⟨c, hc, 2 * (B + XP) + 2 + ⌈3 / (δ' / 2)⌉₊, fun col hcol Z hZ => ?_⟩
  have := hB XP hXP col hcol Z hZ
  have e : (1 / 2 - δ' / 2 - δ' / 2 : ℝ) = 1 / 2 - δ' := by ring
  rwa [e] at this

/-- **Main Theorem for two colours**: for every `δ' ∈ (0, 3/100]` there are `c > 0` and `Z₀` such that for every
2-colouring of the primes and every `Z ≥ Z₀`, at least `(1/2 − δ') · Z/2` even `N ≤ Z` have
`r_mono(N) ≥ c N / log² N`. -/
def MainTheoremTwo : Prop :=
  ∀ δ' : ℝ, 0 < δ' → δ' ≤ 3 / 100 → ∃ c : ℝ, 0 < c ∧ ∃ Z₀ : ℕ, ∀ col : PrimeColouring 2, ∀ Z : ℕ, Z₀ ≤ Z →
    (1 / 2 - δ') * ((Z : ℝ) / 2) ≤
      (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧ c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ)

theorem mainTheoremTwo : MainTheoremTwo := by
  intro δ' h0 h1
  obtain ⟨c, hc, Z₀, hZ⟩ := mainTwo_lifted δ' h0 h1
  refine ⟨c, hc, Z₀, fun col Z hZ0 => ?_⟩
  have := hZ (liftCol (by norm_num : 2 ≤ 3) col) (liftCol_ne_two col) Z hZ0
  simpa only [rMono_liftCol] using this

/-- **`θ₂ ≥ 1/2`**: for every 2-colouring of the primes, `(C₁ + C₁) ∪ (C₂ + C₂)` has lower density at least
`1/2` among the even numbers. -/
theorem theta2_ge_half (col : PrimeColouring 2) : LowerEvenDensityGe (monoSums col) (1 / 2) := by
  intro ε hε
  set δ' := min (ε / 2) (3 / 100) with hδ'
  have hδ'pos : 0 < δ' := lt_min (by linarith) (by norm_num)
  obtain ⟨c, hc, Z₀, hZ₀⟩ := mainTwo_lifted δ' hδ'pos (min_le_right _ _)
  refine ⟨max Z₀ (Nat.ceil (8 / ε)), fun Z hZ => ?_⟩
  have h1 := hZ₀ (liftCol (by norm_num : 2 ≤ 3) col) (liftCol_ne_two col) Z (le_of_max_le_left hZ)
  have h2 := evenCount_monoSums_ge (liftCol (by norm_num : 2 ≤ 3) col) c hc Z
  rw [monoSums_liftCol] at h2
  have hZε : 8 / ε ≤ (Z : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hZ)
  have hεZ : 8 ≤ ε * Z := by rw [div_le_iff₀ hε] at hZε; linarith
  have hd : δ' ≤ ε / 2 := min_le_left _ _
  have hZ0 : (0 : ℝ) ≤ Z := by positivity
  nlinarith

/-- **`θ₂ = 1/2`**: the constant `1/2` holds for every 2-colouring and no larger constant does. -/
theorem theta2_eq_half :
    (∀ col : PrimeColouring 2, LowerEvenDensityGe (monoSums col) (1 / 2)) ∧
    (∀ δ : ℝ, 1 / 2 < δ → ∃ col : PrimeColouring 2, ¬ LowerEvenDensityGe (monoSums col) δ) :=
  ⟨theta2_ge_half, fun _ hδ => ⟨col2, theta2_le_half hδ⟩⟩

end RamseyGoldbach
