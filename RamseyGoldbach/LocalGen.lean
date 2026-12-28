module

public import RamseyGoldbach.BoxSys

@[expose] public section

namespace RamseyGoldbach.Box

open Finset

set_option linter.unusedSectionVars false

section generic

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

theorem card_unitsF_eq [Fintype Rˣ] : (unitsF R).card = Fintype.card Rˣ := by
  have : unitsF R = (univ : Finset Rˣ).map ⟨Units.val, Units.val_injective⟩ := by
    ext x; simp [mem_unitsF, IsUnit]
  rw [this, card_map, card_univ]

/-- Point boxes `{t}`, `t` a uniform unit. -/
theorem rho_point (x y : R) :
    rho (fun _ : unitsF R => (1 : ℝ) / (unitsF R).card) (fun t => {t.1}) x y =
      if x = y ∧ IsUnit x then (1 : ℝ) / (unitsF R).card else 0 := by
  unfold rho
  simp only [mem_singleton, card_singleton, Nat.cast_one, one_pow, div_one]
  rw [Finset.sum_coe_sort (unitsF R) (fun t => 1 / ((unitsF R).card : ℝ) *
    ((if x = t then 1 else 0) * (if y = t then 1 else 0)))]
  by_cases hxy : x = y
  · subst hxy
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_unitsF, true_and, ite_true]
  · have : ∀ t, ((if x = t then (1 : ℝ) else 0) * (if y = t then 1 else 0)) = 0 := fun t => by
      split_ifs with h1 h2 <;> simp_all
    simp [this, hxy]

theorem margin_point (x : R) :
    margin (fun _ : unitsF R => (1 : ℝ) / (unitsF R).card) (fun t => {t.1}) x =
      if IsUnit x then (1 : ℝ) / (unitsF R).card else 0 := by
  unfold margin
  simp only [mem_singleton, card_singleton, Nat.cast_one, div_one]
  rw [Finset.sum_coe_sort (unitsF R) (fun t => 1 / ((unitsF R).card : ℝ) *
    (if x = t then 1 else 0))]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_unitsF]

variable (I : Finset R) (hI1 : ∀ t, IsUnit t → ∀ c ∈ I, IsUnit (c - t))
  (hI2 : ∀ t, IsUnit t → ∀ c ∈ I, c - t ≠ t)

include hI1 in
theorem isUnit_sub_iff {x c : R} (hc : c ∈ I) : IsUnit (c - x) ↔ IsUnit x := by
  constructor
  · intro h; have := hI1 _ h c hc; simpa using this
  · intro h; exact hI1 x h c hc

include hI1 hI2 in
/-- Pair boxes `{t, c - t}`, `t` a uniform unit, `c` uniform on `I`. -/
theorem rho_pair (x y : R) :
    rho (fun _ : unitsF R × I => (1 : ℝ) / ((unitsF R).card * I.card))
        (fun ω => {ω.1.1, ω.2.1 - ω.1.1}) x y =
      ((if x = y ∧ IsUnit x then 2 * (I.card : ℝ) else 0) +
          (if IsUnit x ∧ x + y ∈ I then 1 else 0) + (if IsUnit y ∧ x + y ∈ I then 1 else 0)) /
        (4 * (unitsF R).card * I.card) := by
  set k : ℝ := 1 / (4 * (unitsF R).card * I.card)
  set ind : R → R → ℝ := fun a b => if a = b then 1 else 0
  have step : ∀ t ∈ unitsF R, ∀ c ∈ I, (1 : ℝ) / (((unitsF R).card : ℝ) * I.card) *
      ((if x ∈ ({t, c - t} : Finset R) then 1 else 0) *
        (if y ∈ ({t, c - t} : Finset R) then 1 else 0)) /
        (({t, c - t} : Finset R).card : ℝ) ^ 2 =
      k * (ind x t * ind y t + ind x t * ind y (c - t) + ind x (c - t) * ind y t +
        ind x (c - t) * ind y (c - t)) := fun t ht c hc => by
    have hu := (mem_unitsF R).mp ht
    have hne := hI2 t hu c hc
    rw [Finset.card_pair (Ne.symm hne)]
    have e : ∀ z : R, (if z ∈ ({t, c - t} : Finset R) then (1 : ℝ) else 0) =
        ind z t + ind z (c - t) := fun z => by
      simp only [ind]
      by_cases h1 : z = t
      · subst h1; simp [Ne.symm hne]
      · by_cases h2 : z = c - t <;> simp [h1, h2, hne]
    rw [e x, e y]
    simp only [k]
    push_cast
    ring
  unfold rho
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_coe_sort (unitsF R) (fun t => ∑ c : I, 1 / (((unitsF R).card : ℝ) * I.card) *
    ((if x ∈ ({t, c.1 - t} : Finset R) then 1 else 0) *
      (if y ∈ ({t, c.1 - t} : Finset R) then 1 else 0)) /
      (({t, c.1 - t} : Finset R).card : ℝ) ^ 2)]
  have inner : ∀ t ∈ unitsF R, ∑ c : I, 1 / (((unitsF R).card : ℝ) * I.card) *
      ((if x ∈ ({t, c.1 - t} : Finset R) then 1 else 0) *
        (if y ∈ ({t, c.1 - t} : Finset R) then 1 else 0)) /
        (({t, c.1 - t} : Finset R).card : ℝ) ^ 2 =
      ∑ c ∈ I, k * (ind x t * ind y t + ind x t * ind y (c - t) + ind x (c - t) * ind y t +
        ind x (c - t) * ind y (c - t)) := fun t ht => by
    rw [Finset.sum_coe_sort I (fun c => 1 / (((unitsF R).card : ℝ) * I.card) *
      ((if x ∈ ({t, c - t} : Finset R) then 1 else 0) *
        (if y ∈ ({t, c - t} : Finset R) then 1 else 0)) /
        (({t, c - t} : Finset R).card : ℝ) ^ 2)]
    exact sum_congr rfl fun c hc => step t ht c hc
  rw [sum_congr rfl inner]
  simp_rw [← mul_sum]
  simp_rw [sum_add_distrib]
  -- the four sums
  have A1 : ∑ t ∈ unitsF R, ∑ c ∈ I, ind x t * ind y t =
      if x = y ∧ IsUnit x then (I.card : ℝ) else 0 := by
    by_cases hxy : x = y
    · subst hxy
      simp only [ind, mul_ite, mul_one, mul_zero, sum_const, nsmul_eq_mul, true_and]
      rw [sum_ite_eq]
      simp [mem_unitsF]
    · have : ∀ t, ind x t * ind y t = 0 := fun t => by
        simp only [ind]; split_ifs with h1 h2 <;> simp_all
      simp [this, hxy]
  have A2 : ∑ t ∈ unitsF R, ∑ c ∈ I, ind x t * ind y (c - t) =
      if IsUnit x ∧ x + y ∈ I then 1 else 0 := by
    simp only [ind, ite_mul, one_mul, zero_mul, eq_sub_iff_add_eq]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_unitsF]
    by_cases hx : IsUnit x
    · simp only [hx, ite_true, true_and]; rw [add_comm y x, sum_ite_eq]
    · simp [hx]
  have A3 : ∑ t ∈ unitsF R, ∑ c ∈ I, ind x (c - t) * ind y t =
      if IsUnit y ∧ x + y ∈ I then 1 else 0 := by
    simp only [ind, mul_ite, mul_one, mul_zero, eq_sub_iff_add_eq]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_unitsF]
    by_cases hy : IsUnit y
    · simp only [hy, ite_true, true_and]; rw [sum_ite_eq]
    · simp [hy]
  have A4 : ∑ t ∈ unitsF R, ∑ c ∈ I, ind x (c - t) * ind y (c - t) =
      if x = y ∧ IsUnit x then (I.card : ℝ) else 0 := by
    by_cases hxy : x = y
    · subst hxy
      have e1 : ∀ t c, ind x (c - t) * ind x (c - t) = if t = c - x then 1 else 0 := fun t c => by
        simp only [ind]
        by_cases h : x = c - t
        · have h' : t = c - x := by rw [h]; ring
          rw [ite_eq_left h, ite_eq_left h', mul_one]
        · have h' : ¬ t = c - x := fun h' => h (by rw [h']; ring)
          rw [ite_eq_right h, ite_eq_right h', mul_zero]
      simp only [e1]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_unitsF, true_and]
      by_cases hx : IsUnit x
      · simp only [hx, ite_true]
        rw [sum_congr rfl fun c hc => ite_eq_left ((isUnit_sub_iff I hI1 hc).mpr hx), sum_const,
          nsmul_one]
      · simp only [hx, ite_false]
        exact sum_eq_zero fun c hc => ite_eq_right (fun h => hx ((isUnit_sub_iff I hI1 hc).mp h))
    · have : ∀ t c, ind x (c - t) * ind y (c - t) = 0 := fun t c => by
        simp only [ind]; split_ifs with h1 h2 <;> simp_all
      simp [this, hxy]
  rw [A1, A2, A3, A4]
  simp only [k]
  split_ifs <;> ring

include hI1 hI2 in
theorem margin_pair (hI : I.Nonempty) (x : R) :
    margin (fun _ : unitsF R × I => (1 : ℝ) / ((unitsF R).card * I.card))
        (fun ω => {ω.1.1, ω.2.1 - ω.1.1}) x =
      if IsUnit x then (1 : ℝ) / (unitsF R).card else 0 := by
  unfold margin
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_coe_sort (unitsF R) (fun t => ∑ c : I, 1 / (((unitsF R).card : ℝ) * I.card) *
    (if x ∈ ({t, c.1 - t} : Finset R) then 1 else 0) / (({t, c.1 - t} : Finset R).card : ℝ))]
  have inner : ∀ t ∈ unitsF R, ∑ c : I, 1 / (((unitsF R).card : ℝ) * I.card) *
      (if x ∈ ({t, c.1 - t} : Finset R) then 1 else 0) / (({t, c.1 - t} : Finset R).card : ℝ) =
      ∑ c ∈ I, (1 / (2 * (unitsF R).card * I.card) : ℝ) *
        ((if x = t then 1 else 0) + (if t = c - x then 1 else 0)) := fun t ht => by
    rw [Finset.sum_coe_sort I (fun c => 1 / (((unitsF R).card : ℝ) * I.card) *
      (if x ∈ ({t, c - t} : Finset R) then 1 else 0) / (({t, c - t} : Finset R).card : ℝ))]
    refine sum_congr rfl fun c hc => ?_
    have hu := (mem_unitsF R).mp ht
    have hne := hI2 t hu c hc
    rw [Finset.card_pair (Ne.symm hne)]
    have e2 : (x = c - t) ↔ (t = c - x) := by
      constructor <;> intro h <;> rw [h] <;> ring
    have h12 : ∀ z : R, (if z ∈ ({t, c - t} : Finset R) then (1 : ℝ) else 0) =
        (if z = t then 1 else 0) + (if z = c - t then 1 else 0) := fun z => by
      by_cases h1 : z = t
      · subst h1; simp [Ne.symm hne]
      · by_cases h2 : z = c - t <;> simp [h1, h2, hne]
    have h3 : (if x = c - t then (1 : ℝ) else 0) = if t = c - x then 1 else 0 := by
      by_cases h : x = c - t
      · rw [ite_eq_left h, ite_eq_left (e2.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (e2.mpr h'))]
    rw [h12, h3]
    push_cast; ring
  rw [sum_congr rfl inner]
  have S1 : ∑ t ∈ unitsF R, ∑ c ∈ I, (if x = t then (1 : ℝ) else 0) =
      if IsUnit x then (I.card : ℝ) else 0 := by
    simp only [sum_const, nsmul_eq_mul]
    rw [← mul_sum, sum_ite_eq]
    by_cases hx : IsUnit x <;> simp [hx, mem_unitsF]
  have S2 : ∑ t ∈ unitsF R, ∑ c ∈ I, (if t = c - x then (1 : ℝ) else 0) =
      if IsUnit x then (I.card : ℝ) else 0 := by
    rw [sum_comm]
    simp only [sum_ite_eq', mem_unitsF]
    by_cases hx : IsUnit x
    · rw [sum_congr rfl fun c hc => ite_eq_left ((isUnit_sub_iff I hI1 hc).mpr hx)]
      simp [hx]
    · rw [sum_congr rfl fun c hc => ite_eq_right (fun h => hx ((isUnit_sub_iff I hI1 hc).mp h))]
      simp [hx]
  simp_rw [mul_add, sum_add_distrib, ← mul_sum]
  rw [S1, S2]
  have hIc : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  by_cases hx : IsUnit x
  · have hUc : (0 : ℝ) < (unitsF R).card := by
      exact_mod_cast card_pos.mpr ⟨x, (mem_unitsF R).mpr hx⟩
    simp only [hx, ite_true]
    field_simp; ring
  · simp [hx]

end generic

section mix

variable {R : Type*} [DecidableEq R] {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]

theorem rho_mix (θ : ℝ) (w₁ : Ω₁ → ℝ) (B₁ : Ω₁ → Finset R) (w₂ : Ω₂ → ℝ)
    (B₂ : Ω₂ → Finset R) (x y : R) :
    rho (Sum.elim (fun a => (1 - θ) * w₁ a) (fun b => θ * w₂ b)) (Sum.elim B₁ B₂) x y =
      (1 - θ) * rho w₁ B₁ x y + θ * rho w₂ B₂ x y := by
  unfold rho
  rw [Fintype.sum_sum_type, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun a _ => ?_
  · by_cases hx : x ∈ B₁ a <;> by_cases hy : y ∈ B₁ a <;> simp [hx, hy] <;> ring
  · by_cases hx : x ∈ B₂ a <;> by_cases hy : y ∈ B₂ a <;> simp [hx, hy] <;> ring

theorem margin_mix (θ : ℝ) (w₁ : Ω₁ → ℝ) (B₁ : Ω₁ → Finset R) (w₂ : Ω₂ → ℝ)
    (B₂ : Ω₂ → Finset R) (x : R) :
    margin (Sum.elim (fun a => (1 - θ) * w₁ a) (fun b => θ * w₂ b)) (Sum.elim B₁ B₂) x =
      (1 - θ) * margin w₁ B₁ x + θ * margin w₂ B₂ x := by
  unfold margin
  rw [Fintype.sum_sum_type, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun a _ => ?_
  · by_cases hx : x ∈ B₁ a <;> simp [hx] <;> ring
  · by_cases hx : x ∈ B₂ a <;> simp [hx] <;> ring

end mix

end RamseyGoldbach.Box
