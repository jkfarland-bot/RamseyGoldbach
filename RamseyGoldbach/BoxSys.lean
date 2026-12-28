module

public import RamseyGoldbach.BoxMixture

@[expose] public section

/-!
# Box systems on finite rings, products and transport

The properties (M1)–(M4) of Lemma M (`NOTE_THETA3_v1_1` §3.3), stated for a box mixture on
a finite commutative ring `R` with units `U` and doubles `E = 2R`:

* `marg` (M2): one point of `ρ` is uniform on `U`;
* `sumE` (M1): for `c ∈ E`, `∑_x ρ(x, c - x) = 1/|E|`;
* `offdiag`, `diag` (M3): a pair summing into `2U` is diagonal, and `ρ(b,b) = 1/|R|`;
* `card₀`, `ev` (M4): an event `Ω₀` of boxes of size `k₀` on which each point is uniform
  on `U`, with total weight `pp`.

`BoxSys.prod` builds the system on `R₁ × R₂` from systems on the factors (the boxes are
products, the weights multiply), and `BoxSys.transport` moves a system along a ring
isomorphism. Together with the Chinese remainder theorem these reduce Lemma M to prime powers.
-/

namespace RamseyGoldbach.Box

open Finset

set_option linter.unusedSectionVars false

section defs

variable (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]

/-- The units of `R`, as a finset. -/
noncomputable def unitsF : Finset R := @Finset.filter R (fun x => IsUnit x) (Classical.decPred _) univ

/-- The doubles `E = 2R`. -/
def evensF : Finset R := univ.image (fun r => 2 * r)

theorem mem_unitsF {x : R} : x ∈ unitsF R ↔ IsUnit x := by
  unfold unitsF; simp

theorem mem_evensF {x : R} : x ∈ evensF R ↔ ∃ r, 2 * r = x := by
  unfold evensF; simp

end defs

/-- A box system with the properties (M1)–(M4) of Lemma M. -/
structure BoxSys (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] where
  Ω : Type
  [fΩ : Fintype Ω]
  w : Ω → ℝ
  B : Ω → Finset R
  Ω₀ : Finset Ω
  k₀ : ℕ
  pp : ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  w_sum : ∑ ω, w ω = 1
  B_ne : ∀ ω, (B ω).Nonempty
  B_unit : ∀ ω, ∀ x ∈ B ω, IsUnit x
  marg : ∀ x, IsUnit x → margin w B x = 1 / (unitsF R).card
  sumE : ∀ c ∈ evensF R, ∑ x, rho w B x (c - x) = 1 / (evensF R).card
  offdiag : ∀ x y b, IsUnit b → x + y = 2 * b → x ≠ y → rho w B x y = 0
  diag : ∀ b, IsUnit b → rho w B b b = 1 / Fintype.card R
  card₀ : ∀ ω ∈ Ω₀, (B ω).card = k₀
  ev : ∀ x, IsUnit x → ∑ ω ∈ Ω₀, w ω * (if x ∈ B ω then 1 else 0) / k₀ = pp / (unitsF R).card

attribute [instance] BoxSys.fΩ

/-! ## Products -/

section prod

variable {R₁ R₂ : Type*} [CommRing R₁] [Fintype R₁] [DecidableEq R₁]
  [CommRing R₂] [Fintype R₂] [DecidableEq R₂]
variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]

theorem rho_prod (w₁ : Ω₁ → ℝ) (B₁ : Ω₁ → Finset R₁) (w₂ : Ω₂ → ℝ) (B₂ : Ω₂ → Finset R₂)
    (x y : R₁ × R₂) :
    rho (fun ω : Ω₁ × Ω₂ => w₁ ω.1 * w₂ ω.2) (fun ω => B₁ ω.1 ×ˢ B₂ ω.2) x y =
      rho w₁ B₁ x.1 y.1 * rho w₂ B₂ x.2 y.2 := by
  unfold rho
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [card_product]
  simp only [mem_product, Nat.cast_mul]
  split_ifs <;> simp_all <;> ring

theorem margin_prod (w₁ : Ω₁ → ℝ) (B₁ : Ω₁ → Finset R₁) (w₂ : Ω₂ → ℝ) (B₂ : Ω₂ → Finset R₂)
    (x : R₁ × R₂) :
    margin (fun ω : Ω₁ × Ω₂ => w₁ ω.1 * w₂ ω.2) (fun ω => B₁ ω.1 ×ˢ B₂ ω.2) x =
      margin w₁ B₁ x.1 * margin w₂ B₂ x.2 := by
  unfold margin
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [card_product]
  simp only [mem_product, Nat.cast_mul]
  split_ifs <;> simp_all <;> ring

theorem unitsF_prod : unitsF (R₁ × R₂) = unitsF R₁ ×ˢ unitsF R₂ := by
  ext x; simp [mem_unitsF, Prod.isUnit_iff]

theorem evensF_prod : evensF (R₁ × R₂) = evensF R₁ ×ˢ evensF R₂ := by
  ext x
  simp only [mem_evensF, mem_product]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨⟨r.1, rfl⟩, ⟨r.2, rfl⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩; exact ⟨(r, s), Prod.ext hr hs⟩

/-- The product of two box systems. -/
noncomputable def BoxSys.prod (S₁ : BoxSys R₁) (S₂ : BoxSys R₂) : BoxSys (R₁ × R₂) where
  Ω := S₁.Ω × S₂.Ω
  w ω := S₁.w ω.1 * S₂.w ω.2
  B ω := S₁.B ω.1 ×ˢ S₂.B ω.2
  Ω₀ := S₁.Ω₀ ×ˢ S₂.Ω₀
  k₀ := S₁.k₀ * S₂.k₀
  pp := S₁.pp * S₂.pp
  w_nonneg ω := mul_nonneg (S₁.w_nonneg _) (S₂.w_nonneg _)
  w_sum := by rw [Fintype.sum_prod_type, ← sum_mul_sum, S₁.w_sum, S₂.w_sum, one_mul]
  B_ne ω := (S₁.B_ne _).product (S₂.B_ne _)
  B_unit ω x hx := by
    rw [mem_product] at hx
    exact Prod.isUnit_iff.mpr ⟨S₁.B_unit _ _ hx.1, S₂.B_unit _ _ hx.2⟩
  marg x hx := by
    rw [margin_prod, S₁.marg _ (Prod.isUnit_iff.mp hx).1, S₂.marg _ (Prod.isUnit_iff.mp hx).2,
      unitsF_prod, card_product, Nat.cast_mul]
    field_simp
  sumE c hc := by
    rw [evensF_prod, mem_product] at hc
    simp_rw [rho_prod]
    rw [Fintype.sum_prod_type]
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [← sum_mul_sum, S₁.sumE _ hc.1, S₂.sumE _ hc.2, evensF_prod, card_product, Nat.cast_mul]
    field_simp
  offdiag x y b hb hxy hne := by
    rw [rho_prod]
    have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.fst_ofNat,
      Prod.snd_ofNat] at h1 h2
    by_cases e1 : x.1 = y.1
    · have e2 : x.2 ≠ y.2 := fun e2 => hne (Prod.ext e1 e2)
      rw [S₂.offdiag _ _ _ (Prod.isUnit_iff.mp hb).2 h2 e2, mul_zero]
    · rw [S₁.offdiag _ _ _ (Prod.isUnit_iff.mp hb).1 h1 e1, zero_mul]
  diag b hb := by
    rw [rho_prod, S₁.diag _ (Prod.isUnit_iff.mp hb).1, S₂.diag _ (Prod.isUnit_iff.mp hb).2,
      Fintype.card_prod, Nat.cast_mul]
    field_simp
  card₀ ω hω := by
    rw [mem_product] at hω
    rw [card_product, S₁.card₀ _ hω.1, S₂.card₀ _ hω.2]
  ev x hx := by
    have e : ∀ ω : S₁.Ω × S₂.Ω, S₁.w ω.1 * S₂.w ω.2 *
        (if x ∈ S₁.B ω.1 ×ˢ S₂.B ω.2 then 1 else 0) / ((S₁.k₀ * S₂.k₀ : ℕ) : ℝ) =
        (S₁.w ω.1 * (if x.1 ∈ S₁.B ω.1 then 1 else 0) / S₁.k₀) *
          (S₂.w ω.2 * (if x.2 ∈ S₂.B ω.2 then 1 else 0) / S₂.k₀) := fun ω => by
      simp only [mem_product, Nat.cast_mul]
      split_ifs <;> simp_all <;> ring
    rw [sum_congr rfl fun ω _ => e ω, sum_product]
    refine (sum_mul_sum S₁.Ω₀ S₂.Ω₀
      (fun a => S₁.w a * (if x.1 ∈ S₁.B a then 1 else 0) / S₁.k₀)
      (fun b => S₂.w b * (if x.2 ∈ S₂.B b then 1 else 0) / S₂.k₀)).symm.trans ?_
    rw [S₁.ev _ (Prod.isUnit_iff.mp hx).1, S₂.ev _ (Prod.isUnit_iff.mp hx).2, unitsF_prod,
      card_product, Nat.cast_mul]
    field_simp

end prod

/-! ## Transport along a ring isomorphism -/

section transport

variable {R R' : Type*} [CommRing R] [Fintype R] [DecidableEq R]
  [CommRing R'] [Fintype R'] [DecidableEq R']
variable {Ω : Type*} [Fintype Ω]

theorem rho_map (e : R ≃+* R') (w : Ω → ℝ) (B' : Ω → Finset R') (x y : R) :
    rho w (fun ω => (B' ω).map e.symm.toEquiv.toEmbedding) x y = rho w B' (e x) (e y) := by
  unfold rho
  refine sum_congr rfl fun ω _ => ?_
  have hm : ∀ z : R, z ∈ (B' ω).map e.symm.toEquiv.toEmbedding ↔ e z ∈ B' ω := fun z => by
    rw [mem_map_equiv]; simp
  simp only [hm, card_map]

theorem margin_map (e : R ≃+* R') (w : Ω → ℝ) (B' : Ω → Finset R') (x : R) :
    margin w (fun ω => (B' ω).map e.symm.toEquiv.toEmbedding) x = margin w B' (e x) := by
  unfold margin
  refine sum_congr rfl fun ω _ => ?_
  have hm : ∀ z : R, z ∈ (B' ω).map e.symm.toEquiv.toEmbedding ↔ e z ∈ B' ω := fun z => by
    rw [mem_map_equiv]; simp
  simp only [hm, card_map]

theorem card_unitsF_map (e : R ≃+* R') : (unitsF R).card = (unitsF R').card := by
  apply card_bij (fun x _ => e x)
  · intro x hx; rw [mem_unitsF] at *; exact (MulEquiv.isUnit_map e).mpr hx
  · intro a _ b _ h; exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [mem_unitsF] at *
    exact (MulEquiv.isUnit_map e.symm).mpr hy

theorem mem_evensF_map (e : R ≃+* R') (c : R) : c ∈ evensF R ↔ e c ∈ evensF R' := by
  simp only [mem_evensF]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨e r, by rw [map_mul, map_ofNat]⟩
  · rintro ⟨r, hr⟩
    exact ⟨e.symm r, e.injective (by rw [map_mul, map_ofNat, e.apply_symm_apply, hr])⟩

theorem card_evensF_map (e : R ≃+* R') : (evensF R).card = (evensF R').card := by
  apply card_bij (fun x _ => e x)
  · intro x hx; exact (mem_evensF_map e x).mp hx
  · intro a _ b _ h; exact e.injective h
  · intro y hy
    exact ⟨e.symm y, (mem_evensF_map e _).mpr (by simpa using hy), by simp⟩

/-- Moving a box system along a ring isomorphism `e : R ≃+* R'`. -/
noncomputable def BoxSys.transport (e : R ≃+* R') (S : BoxSys R') : BoxSys R where
  Ω := S.Ω
  w := S.w
  B ω := (S.B ω).map e.symm.toEquiv.toEmbedding
  Ω₀ := S.Ω₀
  k₀ := S.k₀
  pp := S.pp
  w_nonneg := S.w_nonneg
  w_sum := S.w_sum
  B_ne ω := (S.B_ne ω).map
  B_unit ω x hx := by
    rw [mem_map_equiv] at hx
    have := S.B_unit ω _ hx
    simpa using (MulEquiv.isUnit_map e.symm).mpr this
  marg x hx := by
    rw [margin_map, S.marg _ ((MulEquiv.isUnit_map e).mpr hx), card_unitsF_map e]
  sumE c hc := by
    simp_rw [rho_map, map_sub]
    rw [card_evensF_map e, ← S.sumE _ ((mem_evensF_map e c).mp hc)]
    exact Fintype.sum_equiv e.toEquiv _ _ (fun x => rfl)
  offdiag x y b hb hxy hne := by
    rw [rho_map]
    exact S.offdiag _ _ (e b) ((MulEquiv.isUnit_map e).mpr hb)
      (by rw [← map_add, hxy, map_mul, map_ofNat]) (fun h => hne (e.injective h))
  diag b hb := by
    rw [rho_map, S.diag _ ((MulEquiv.isUnit_map e).mpr hb),
      Fintype.card_congr e.toEquiv]
  card₀ ω hω := by rw [card_map]; exact S.card₀ ω hω
  ev x hx := by
    have hm : ∀ ω, x ∈ (S.B ω).map e.symm.toEquiv.toEmbedding ↔ e x ∈ S.B ω := fun ω => by
      rw [mem_map_equiv]; simp
    simp only [hm]
    rw [S.ev _ ((MulEquiv.isUnit_map e).mpr hx), card_unitsF_map e]

end transport

end RamseyGoldbach.Box
