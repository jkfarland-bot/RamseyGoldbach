/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.UnitPairsLower
public import RamseyGoldbach.TwoMain

@[expose] public section

/-!
# The residue theorem for two colours: `m₂(M) = 1/2` for every `M` with `4 ∣ M` (seat A1, 28 Dec 2026)

`theoremT_two`: every 2-colouring of the units mod `M` covers at least half of the even classes.
Derived from `prop36_two` with `Q₂ = 1`, `Γ` all units, and the free parameters sent to `0`.
-/

namespace RamseyGoldbach

open Finset Box Sparse RamseyGoldbach.Two

theorem theoremT_two (M : ℕ) (hM : 0 < M) (h4 : 4 ∣ M) (g : (ZMod M)ˣ → Fin 2) :
    haveI : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hM⟩
    (1 / 2 : ℝ) * ((evenClasses M).card : ℝ) ≤ coverCount g := by
  classical
  haveI : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hM⟩
  have h2M : 2 ∣ M := dvd_trans (by norm_num) h4
  set g' : ZMod M → Fin 3 := fun x =>
    if h : IsUnit x then Fin.castLE (by norm_num : 2 ≤ 3) (g h.unit) else 0 with hg'
  set Γ := unitsF (ZMod M) with hΓdef
  have hΓ : ∀ u ∈ Γ, IsUnit u := fun u hu => (mem_unitsF _).mp hu
  have hg2 : ∀ u ∈ Γ, g' u ≠ 2 := by
    intro u hu h
    have hu' := hΓ u hu
    simp only [hg', dif_pos hu'] at h
    have h1 := (g hu'.unit).isLt
    have h2 := congrArg Fin.val h
    simp at h2
    omega
  have hcard : (1 - (0 : ℝ)) * (Nat.totient M : ℝ) ≤ Γ.card := by
    rw [hΓdef, card_unitsF_zmod]; simp
  -- popular classes are covered
  have hsub : ∀ Kp : ℝ, 0 < Kp →
      #{c ∈ evenClasses M | Kp / (M : ℝ) * rQ c ≤ monoCount Γ g' c} ≤ coverCount g := by
    intro Kp hKp
    unfold coverCount
    refine card_le_card fun c hc => ?_
    obtain ⟨hcE, hpop⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨hcE, ?_⟩
    -- `rQ c > 0`
    have hev : Even c.val := by simpa [evenClasses] using hcE
    obtain ⟨y, rfl⟩ := (mem_evensF _).mp ((even_val_iff h2M c).mp hev)
    have hup := unitPairs_even_ge (Q := M) y
    have hφ : (0 : ℝ) < Nat.totient M := by exact_mod_cast Nat.totient_pos.mpr hM
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hJ : 0 < unitPairs (ZMod M) (2 * y) := by
      by_contra h0
      have : unitPairs (ZMod M) (2 * y) = 0 := by omega
      rw [this] at hup
      have : 0 < (Nat.totient M : ℝ) ^ 2 / 2 := by positivity
      simp at hup
      linarith
    obtain ⟨x, hx⟩ := card_pos.mp hJ
    have hx' := (mem_filter.mp hx).2
    have hrQ : 0 < rQ (2 * y : ZMod M) := by
      unfold rQ
      refine card_pos.mpr ⟨(x, 2 * y - x), mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_unitsF _).mpr hx'.1, (mem_unitsF _).mpr hx'.2⟩, by ring⟩⟩
    have hmono : 0 < monoCount Γ g' (2 * y) := by
      have h1 : (0 : ℝ) < Kp / (M : ℝ) * rQ (2 * y : ZMod M) := by
        have : (0 : ℝ) < rQ (2 * y : ZMod M) := by exact_mod_cast hrQ
        positivity
      have : (0 : ℝ) < monoCount Γ g' (2 * y) := lt_of_lt_of_le h1 hpop
      exact_mod_cast this
    obtain ⟨p, hp⟩ := card_pos.mp hmono
    obtain ⟨hpΓ, hsum, hcol⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hpΓ
    have u1 := hΓ _ h1
    have u2 := hΓ _ h2
    refine ⟨u1.unit, u2.unit, by simpa using hsum, ?_⟩
    simp only [hg', dif_pos u1, dif_pos u2] at hcol
    exact Fin.castLE_injective _ hcol
  -- let the parameters tend to `0`
  have hE0 : (0 : ℝ) ≤ (evenClasses M).card := Nat.cast_nonneg _
  have key : ∀ η : ℝ, 0 < η → (1 / 2 - η) * ((evenClasses M).card : ℝ) ≤ coverCount g := by
    intro η hη
    obtain ⟨L₁, hL₁, hL⟩ := exists_L1 (η := η / 2) (by positivity)
    have h := prop36_two L₁ hL₁ (ε := 0) (Kp := η / 2) (by positivity) M M 1 M inferInstance
      (mul_one M) (Nat.coprime_one_right M) h4 le_rfl (by simp) Γ g' hΓ hg2 hcard
    have h3 : (#{c ∈ evenClasses M | η / 2 / (M : ℝ) * rQ c ≤ monoCount Γ g' c} : ℝ) ≤ coverCount g := by
      exact_mod_cast hsub (η / 2) (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hE0) (h.trans h3)
    linarith
  by_contra hlt
  push_neg at hlt
  set E := ((evenClasses M).card : ℝ)
  have hpos : 0 < 1 / 2 * E - coverCount g := by linarith
  have hEpos : 0 < E := by
    by_contra h0
    have : E = 0 := le_antisymm (not_lt.mp h0) hE0
    rw [this] at hpos
    have : (0 : ℝ) ≤ coverCount g := Nat.cast_nonneg _
    linarith
  have := key ((1 / 2 * E - coverCount g) / (2 * E)) (by positivity)
  have e : (1 / 2 - (1 / 2 * E - coverCount g) / (2 * E)) * E =
      1 / 2 * E - (1 / 2 * E - coverCount g) / 2 := by field_simp
  rw [e] at this
  linarith

/-- `m₂(4) = 1/2` is attained: the bound `1/2` cannot be improved (colouring `χ₋₄` at `M = 4`). -/
theorem theoremT_two_sharp : ∃ g : (ZMod 4)ˣ → Fin 2,
    ((coverCount g : ℕ) : ℝ) = (1 / 2 : ℝ) * ((evenClasses 4).card : ℝ) := by
  refine ⟨fun u => if (u : ZMod 4) = 1 then 0 else 1, ?_⟩
  have h1 : (evenClasses 4).card = 2 := by decide
  have h2 : coverCount (M := 4) (fun u : (ZMod 4)ˣ => if (u : ZMod 4) = 1 then (0 : Fin 2) else 1) = 1 := by
    decide
  rw [h1, h2]; norm_num

end RamseyGoldbach
