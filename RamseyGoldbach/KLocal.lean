module

public import RamseyGoldbach.Prop36
public import RamseyGoldbach.KStep6

@[expose] public section

/-!
# The local box machinery for `nc` colours (copied from `RobustAssembly.lean`, `Prop36.lean`)

Mechanical copies with `Fin 3` replaced by `Fin nc`; every copied name carries the suffix `K`.
-/

namespace RamseyGoldbach.Box

open Finset Sparse

set_option linter.unusedSectionVars false

variable {nc : ℕ} [NeZero nc]

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

section defs

open Classical in
/-- The fibre of colour `j` over the unit `b`, with deleted points removed. -/
noncomputable def rfibK (col : R → ZMod N → Fin nc) (del : R → ZMod N → Prop) (j : Fin nc) (b : R)
    (x : ZMod N) : ℝ :=
  if IsUnit b ∧ ¬ del b x ∧ col b x = j then nu N x else 0

open Classical in
/-- The deleted share of the fibre over `b`. -/
noncomputable def betaFK (del : R → ZMod N → Prop) (b : R) : ℝ :=
  mean (fun x => if del b x then nu N x else 0)

/-- `Σ(c, z)`. -/
noncomputable def sigmaFK (col : R → ZMod N → Fin nc) (del : R → ZMod N → Prop) (c : R)
    (z : ZMod N) : ℝ :=
  ∑ j, ∑ b, nconv (rfibK col del j b) (rfibK col del j (c - b)) z

open Classical in
/-- `r_R(c)`, the number of unit pairs of `R` summing to `c`. -/
noncomputable def rRK (c : R) : ℝ := (univ.filter fun b : R => IsUnit b ∧ IsUnit (c - b)).card

open Classical in
/-- The popular sums of a class. -/
noncomputable def popSetK (col : R → ZMod N → Fin nc) (del : R → ZMod N → Prop) (τ : ℝ) (c : R) :
    Finset (ZMod N) :=
  univ.filter fun z => τ * rRK c * nconv (nu N) (nu N) z ≤ sigmaFK col del c z

/-- The mono mass of a class. -/
noncomputable def rPcK (S : BoxSys R) (col : R → ZMod N → Fin nc) (del : R → ZMod N → Prop)
    (c : R) : ℝ :=
  ((evensF R).card : ℝ) * ∑ b, rho S.w S.B b (c - b) *
    ∑ j, mean (rfibK col del j b) * mean (rfibK col del j (c - b))

end defs

section basics

variable (col : R → ZMod N → Fin nc) (del : R → ZMod N → Prop)

theorem rfib_nonnegK (j : Fin nc) (b : R) (x : ZMod N) : 0 ≤ rfibK col del j b x := by
  classical
  unfold rfibK; split_ifs
  · exact nu_nonneg x
  · exact le_refl 0

theorem rfib_leK (j : Fin nc) (b : R) (x : ZMod N) : rfibK col del j b x ≤ nu N x := by
  classical
  unfold rfibK; split_ifs
  · exact le_refl _
  · exact nu_nonneg x

theorem sum_rfib_leK (b : R) (x : ZMod N) : ∑ j, rfibK col del j b x ≤ nu N x := by
  classical
  unfold rfibK
  rw [Finset.sum_eq_single (col b x) (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  have h := nu_nonneg (N := N) x
  by_cases h1 : IsUnit b <;> by_cases h2 : del b x <;> simp [h1, h2, h]

theorem sum_rfib_unitK {b : R} (hb : IsUnit b) (x : ZMod N) :
    ∑ j, rfibK col del j b x = nu N x - (by classical exact if del b x then nu N x else 0) := by
  classical
  unfold rfibK
  rw [Finset.sum_eq_single (col b x) (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  by_cases h2 : del b x <;> simp [hb, h2]

theorem mean_rfib_nonnegK (j : Fin nc) (b : R) : 0 ≤ mean (rfibK col del j b) := by
  unfold mean; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => rfib_nonnegK col del j b x)

theorem sum_mean_rfib_leK (b : R) : ∑ j, mean (rfibK col del j b) ≤ 1 := by
  unfold mean
  rw [← mul_sum, sum_comm]
  have h := mean_nu (N := N); unfold mean at h
  rw [← h]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_rfib_leK col del b x) (by positivity)

theorem sum_mean_rfib_unitK {b : R} (hb : IsUnit b) :
    ∑ j, mean (rfibK col del j b) = 1 - betaFK del b := by
  classical
  unfold mean betaFK mean
  rw [← mul_sum, sum_comm]
  simp_rw [sum_rfib_unitK col del hb]
  have h := mean_nu (N := N); unfold mean at h
  rw [sum_sub_distrib, mul_sub, h]

theorem betaF_nonnegK (b : R) : 0 ≤ betaFK del b := by
  classical
  unfold betaFK mean
  exact mul_nonneg (by positivity) (sum_nonneg fun x _ => by split_ifs <;> simp [nu_nonneg])

theorem sum_nconv_rfib_leK (b b' : R) (z : ZMod N) :
    ∑ j, nconv (rfibK col del j b) (rfibK col del j b') z ≤ nconv (nu N) (nu N) z := by
  classical
  unfold nconv
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  -- at most one colour contributes
  have h0 := nu_nonneg (N := N) x
  have h1 := nu_nonneg (N := N) (z - x)
  have key : ∀ j, rfibK col del j b x * rfibK col del j b' (z - x) ≤
      (if col b x = j then nu N x else 0) * nu N (z - x) := fun j => by
    unfold rfibK
    split_ifs <;> simp_all <;> nlinarith
  calc _ ≤ ∑ j, (if col b x = j then nu N x else 0) * nu N (z - x) := sum_le_sum fun j _ => key j
    _ = nu N x * nu N (z - x) := by
        rw [← sum_mul, sum_ite_eq]; simp

theorem rR_leK (c : R) : rRK c ≤ Fintype.card R := by
  classical
  unfold rRK; exact_mod_cast card_le_univ _

theorem rR_nonnegK (c : R) : 0 ≤ rRK c := by unfold rRK; positivity

end basics

section stepone

variable (S : BoxSys R) (col : R → ZMod N → Fin nc) (del : R → ZMod N → Prop)

/-- **Step 1 (robust).** `μ(Pop_c) ≥ P_c − η^{1/2} − τ r_R(c)`. -/
theorem rstep1K {τ : ℝ} (hτ : 0 ≤ τ) {c : R} (hc : c ∈ evensF R) :
    rPcK S col del c - Real.sqrt (energyRatio N - 1) - τ * rRK c ≤
      ((popSetK col del τ c).card : ℝ) / N := by
  classical
  set K := ((evensF R).card : ℝ)
  have hK : 0 < K := by
    have : 0 < (evensF R).card := card_pos.mpr ⟨c, hc⟩
    show (0 : ℝ) < ((evensF R).card : ℝ); exact_mod_cast this
  set I : ZMod N → ℝ := fun z => K * ∑ b, rho S.w S.B b (c - b) *
    ∑ j, nconv (rfibK col del j b) (rfibK col del j (c - b)) z
  have hmean : mean I = rPcK S col del c := by
    unfold mean rPcK
    simp only [I, ← mean_nconv]
    unfold mean
    simp only [mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    exact sum_congr rfl fun z _ => by ring
  have hterm : ∀ z b, 0 ≤ ∑ j, nconv (rfibK col del j b) (rfibK col del j (c - b)) z :=
    fun z b => sum_nonneg fun j _ => nconv_nonneg (rfib_nonnegK col del j b)
      (rfib_nonnegK col del j (c - b)) z
  have hI1 : ∀ z, I z ≤ sigmaFK col del c z := fun z => by
    simp only [I, sigmaFK]
    rw [mul_sum, sum_comm]
    refine sum_le_sum fun b _ => ?_
    rw [← mul_assoc]
    calc K * rho S.w S.B b (c - b) * ∑ j, nconv (rfibK col del j b) (rfibK col del j (c - b)) z
        ≤ 1 * ∑ j, nconv (rfibK col del j b) (rfibK col del j (c - b)) z :=
          mul_le_mul_of_nonneg_right (S.rho_le_inv hc b) (hterm z b)
      _ = _ := one_mul _
  have hI2 : ∀ z, I z ≤ nconv (nu N) (nu N) z := fun z => by
    calc I z ≤ K * ∑ b, rho S.w S.B b (c - b) * nconv (nu N) (nu N) z :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            (sum_nconv_rfib_leK col del b (c - b) z) (S.rho_nonneg' _ _)) hK.le
      _ = nconv (nu N) (nu N) z := by
          rw [← sum_mul, S.sumE c hc]
          show K * (1 / K * _) = _
          field_simp
  have hnn : ∀ z, 0 ≤ nconv (nu N) (nu N) z := fun z => nconv_nonneg nu_nonneg nu_nonneg z
  have hpt : ∀ z, I z ≤ (if z ∈ popSetK col del τ c then nconv (nu N) (nu N) z else 0) +
      τ * rRK c * nconv (nu N) (nu N) z := fun z => by
    have h3 : 0 ≤ τ * rRK c * nconv (nu N) (nu N) z :=
      mul_nonneg (mul_nonneg hτ (rR_nonnegK c)) (hnn z)
    by_cases hz : z ∈ popSetK col del τ c
    · rw [ite_eq_left hz]; linarith [hI2 z]
    · rw [ite_eq_right hz, zero_add]
      simp only [popSetK, mem_filter, mem_univ, true_and, not_le] at hz
      linarith [hI1 z]
  have h1 : mean I ≤ (N : ℝ)⁻¹ * ∑ z ∈ popSetK col del τ c, nconv (nu N) (nu N) z +
      τ * rRK c := by
    have hm : mean (fun z => τ * rRK c * nconv (nu N) (nu N) z) = τ * rRK c := by
      unfold mean; rw [← mul_sum]
      have := mean_nconv_nu (N := N); unfold mean at this
      rw [mul_left_comm, this, mul_one]
    have hs : ∑ z, (if z ∈ popSetK col del τ c then nconv (nu N) (nu N) z else 0) =
        ∑ z ∈ popSetK col del τ c, nconv (nu N) (nu N) z := by
      rw [← sum_filter]; congr 1; ext; simp
    calc mean I ≤ mean (fun z => (if z ∈ popSetK col del τ c then nconv (nu N) (nu N) z else 0) +
          τ * rRK c * nconv (nu N) (nu N) z) := by
          unfold mean
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hpt z) (by positivity)
      _ = _ := by
          unfold mean at hm ⊢; rw [sum_add_distrib, mul_add, hs, hm]
  have e : univ.filter (fun z => z ∈ popSetK col del τ c) = popSetK col del τ c := by ext; simp
  have h2 := mean_restrict_nconv_nu_le (N := N) (popSetK col del τ c)
  linarith

end stepone

end RamseyGoldbach.Box

namespace RamseyGoldbach

open Finset Box Sparse

set_option linter.unusedSectionVars false

variable {nc : ℕ} [NeZero nc]

section split

variable {Q W N : ℕ} [NeZero Q] [NeZero W] [NeZero N] (e : ZMod Q ≃+* ZMod W × ZMod N)

theorem sum_splitK (F : ZMod W × ZMod N → ℝ) : ∑ b, ∑ x, F (b, x) = ∑ u, F (e u) := by
  rw [← Fintype.sum_prod_type]
  exact (Fintype.sum_equiv e.toEquiv (fun u => F (e u)) F (fun u => rfl)).symm

theorem isUnit_symm_iffK (p : ZMod W × ZMod N) :
    IsUnit (e.symm p) ↔ IsUnit p.1 ∧ IsUnit p.2 := by
  rw [← Prod.isUnit_iff]; exact MulEquiv.isUnit_map e.symm.toMulEquiv

theorem symm_subK (c : ZMod Q) (b : ZMod W) (x : ZMod N) :
    e.symm ((e c).1 - b, (e c).2 - x) = c - e.symm (b, x) := by
  have : ((e c).1 - b, (e c).2 - x) = e c - (b, x) := rfl
  rw [this, map_sub, RingEquiv.symm_apply_apply]

theorem card_eq_sum_booleK {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ) = ∑ a, if P a then (1 : ℝ) else 0 := by
  rw [sum_boole]

open Classical in
theorem monoCount_eqK (Γ : Finset (ZMod Q)) (g : ZMod Q → Fin nc) (c : ZMod Q) :
    TR.monoCountK Γ g c = (univ.filter fun u => u ∈ Γ ∧ c - u ∈ Γ ∧ g u = g (c - u)).card := by
  unfold TR.monoCountK
  refine card_bij' (fun p _ => p.1) (fun u _ => (u, c - u)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    simp only [mem_filter, mem_univ, true_and]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    have : c - p.1 = p.2 := by rw [← h3]; ring
    rw [this]; exact ⟨h1, h2, h4⟩
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    simp only [mem_filter, mem_product]
    exact ⟨⟨hu.1, hu.2.1⟩, by ring, hu.2.2⟩
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    ext
    · rfl
    · show c - p.1 = p.2; rw [← hp.2.1]; ring
  · intro u _; rfl

open Classical in
theorem rQ_eqK (c : ZMod Q) :
    (rQ c : ℝ) = rRK (e c).1 * unitPairs (ZMod N) (e c).2 := by
  have h1 : rQ c = (univ.filter fun u : ZMod Q => IsUnit u ∧ IsUnit (c - u)).card := by
    unfold rQ
    refine card_bij' (fun p _ => p.1) (fun u _ => (u, c - u)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_unitsF] at hp
      simp only [mem_filter, mem_univ, true_and]
      have : c - p.1 = p.2 := by rw [← hp.2]; ring
      rw [this]; exact hp.1
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      simp only [mem_filter, mem_product, mem_unitsF]
      exact ⟨hu, by ring⟩
    · intro p hp
      simp only [mem_filter, mem_product] at hp
      ext
      · rfl
      · show c - p.1 = p.2; rw [← hp.2]; ring
    · intro u _; rfl
  rw [h1, card_eq_sum_booleK]
  unfold rRK unitPairs
  rw [card_eq_sum_booleK, card_eq_sum_booleK, sum_mul_sum,
    sum_splitK e (fun p => (if IsUnit p.1 ∧ IsUnit ((e c).1 - p.1) then (1 : ℝ) else 0) *
      (if IsUnit p.2 ∧ IsUnit ((e c).2 - p.2) then (1 : ℝ) else 0))]
  refine sum_congr rfl fun u _ => ?_
  have hu := isUnit_symm_iffK e (e u)
  have hcu := isUnit_symm_iffK e ((e c).1 - (e u).1, (e c).2 - (e u).2)
  rw [RingEquiv.symm_apply_apply] at hu
  rw [symm_subK, RingEquiv.symm_apply_apply] at hcu
  simp only at hcu
  by_cases hA : IsUnit u ∧ IsUnit (c - u)
  · have a1 := hu.mp hA.1; have a2 := hcu.mp hA.2
    rw [ite_eq_left hA, ite_eq_left ⟨a1.1, a2.1⟩, ite_eq_left ⟨a1.2, a2.2⟩, one_mul]
  · rw [ite_eq_right hA]
    by_cases h1 : IsUnit (e u).1 ∧ IsUnit ((e c).1 - (e u).1)
    · by_cases h2 : IsUnit (e u).2 ∧ IsUnit ((e c).2 - (e u).2)
      · exact absurd ⟨hu.mpr ⟨h1.1, h2.1⟩, hcu.mpr ⟨h1.2, h2.2⟩⟩ hA
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

end split

section sigma

variable {Q W N : ℕ} [NeZero Q] [NeZero W] [NeZero N] (e : ZMod Q ≃+* ZMod W × ZMod N)
  (Γ : Finset (ZMod Q)) (hΓ : ∀ u ∈ Γ, IsUnit u) (g : ZMod Q → Fin nc)

/-- The colouring of `ZMod W × ZMod N` induced by `g`. -/
def colOfK (b : ZMod W) (x : ZMod N) : Fin nc := g (e.symm (b, x))

/-- The deletion predicate induced by `Γ`. -/
def delOfK (b : ZMod W) (x : ZMod N) : Prop := e.symm (b, x) ∉ Γ

theorem nu_of_unitK {x : ZMod N} (hx : IsUnit x) : nu N x = (N : ℝ) / Nat.totient N := by
  unfold nu; simp [hx]

include hΓ in
theorem rfib_of_memK {b : ZMod W} {x : ZMod N} (h : e.symm (b, x) ∈ Γ) (j : Fin nc) :
    rfibK (colOfK e g) (delOfK e Γ) j b x =
      if g (e.symm (b, x)) = j then (N : ℝ) / Nat.totient N else 0 := by
  classical
  have hu := (isUnit_symm_iffK e (b, x)).mp (hΓ _ h)
  unfold rfibK colOfK delOfK
  simp only [hu.1, h, not_true_eq_false, not_false_eq_true, true_and]
  split_ifs <;> simp [nu_of_unitK hu.2]

theorem rfib_of_not_memK {b : ZMod W} {x : ZMod N} (h : e.symm (b, x) ∉ Γ) (j : Fin nc) :
    rfibK (colOfK e g) (delOfK e Γ) j b x = 0 := by
  classical
  unfold rfibK delOfK; simp [h]

include hΓ in
theorem sum_rfib_pairK (c : ZMod Q) (b : ZMod W) (x : ZMod N) :
    ∑ j, rfibK (colOfK e g) (delOfK e Γ) j b x *
        rfibK (colOfK e g) (delOfK e Γ) j ((e c).1 - b) ((e c).2 - x) =
      ((N : ℝ) / Nat.totient N) ^ 2 *
        (if e.symm (b, x) ∈ Γ ∧ c - e.symm (b, x) ∈ Γ ∧
          g (e.symm (b, x)) = g (c - e.symm (b, x)) then 1 else 0) := by
  classical
  have hs := symm_subK e c b x
  by_cases h1 : e.symm (b, x) ∈ Γ
  · by_cases h2 : c - e.symm (b, x) ∈ Γ
    · have h2' : e.symm ((e c).1 - b, (e c).2 - x) ∈ Γ := by rw [hs]; exact h2
      simp only [rfib_of_memK e Γ hΓ g h1, rfib_of_memK e Γ hΓ g h2', hs]
      rw [Finset.sum_eq_single (g (e.symm (b, x))) (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      by_cases h3 : g (e.symm (b, x)) = g (c - e.symm (b, x))
      · simp [h1, h2, h3, sq]
      · simp [h1, h2, h3, Ne.symm h3]
    · have h2' : e.symm ((e c).1 - b, (e c).2 - x) ∉ Γ := by rw [hs]; exact h2
      simp only [rfib_of_not_memK e Γ g h2', mul_zero, sum_const_zero]
      simp [h2]
  · simp only [rfib_of_not_memK e Γ g h1, zero_mul, sum_const_zero]
    simp [h1]

include hΓ in
/-- `Σ(c, z) = (N/φ(N)²)·#(monochromatic pairs of Γ summing to the class)`. -/
theorem sigmaF_eqK (c : ZMod Q) :
    sigmaFK (colOfK e g) (delOfK e Γ) (e c).1 (e c).2 =
      (N : ℝ) / (Nat.totient N : ℝ) ^ 2 * TR.monoCountK Γ g c := by
  classical
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set F := fun j b x => rfibK (colOfK e g) (delOfK e Γ) j b x *
    rfibK (colOfK e g) (delOfK e Γ) j ((e c).1 - b) ((e c).2 - x)
  have h1 : sigmaFK (colOfK e g) (delOfK e Γ) (e c).1 (e c).2 =
      (N : ℝ)⁻¹ * ∑ b, ∑ x, ∑ j, F j b x := by
    unfold sigmaFK nconv
    simp only [F, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
  rw [h1]
  simp only [F, sum_rfib_pairK e Γ hΓ g c]
  rw [sum_splitK e (fun p => ((N : ℝ) / Nat.totient N) ^ 2 *
    (if e.symm p ∈ Γ ∧ c - e.symm p ∈ Γ ∧ g (e.symm p) = g (c - e.symm p) then 1 else 0))]
  simp only [RingEquiv.symm_apply_apply]
  rw [← mul_sum, ← card_eq_sum_booleK, ← monoCount_eqK]
  field_simp

end sigma

section beta

variable {Q W N : ℕ} [NeZero Q] [NeZero W] [NeZero N] (e : ZMod Q ≃+* ZMod W × ZMod N)
  (Γ : Finset (ZMod Q)) (hΓ : ∀ u ∈ Γ, IsUnit u)

theorem card_unitsF_zmodK (n : ℕ) [NeZero n] : ((unitsF (ZMod n)).card : ℝ) = Nat.totient n := by
  rw [card_unitsF_eq, ZMod.card_units_eq_totient]

include hΓ in
theorem sum_betaF_leK (hWN : W.Coprime N) (hQ : W * N = Q) {ε : ℝ}
    (hcard : (1 - ε) * (Nat.totient Q : ℝ) ≤ Γ.card) :
    ∑ b ∈ unitsF (ZMod W), betaFK (delOfK e Γ) b ≤ ε * (unitsF (ZMod W)).card := by
  classical
  have hφN : (0 : ℝ) < Nat.totient N := totient_pos'
  -- each `β_b` counts deleted units
  have hb : ∀ b, betaFK (delOfK e Γ) b = (Nat.totient N : ℝ)⁻¹ *
      ∑ x, (if IsUnit x ∧ e.symm (b, x) ∉ Γ then (1 : ℝ) else 0) := fun b => by
    unfold betaFK mean delOfK
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : IsUnit x
    · by_cases hm : e.symm (b, x) ∈ Γ
      · simp [hm]
      · simp only [hm, not_false_eq_true, ite_true, hx, and_self, nu_of_unitK hx]
        have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
        field_simp
    · unfold nu; simp [hx]
  have hsum : ∑ b ∈ unitsF (ZMod W), ∑ x, (if IsUnit x ∧ e.symm (b, x) ∉ Γ then (1 : ℝ) else 0) =
      ∑ u, (if IsUnit u ∧ u ∉ Γ then (1 : ℝ) else 0) := by
    have h1 : ∑ b ∈ unitsF (ZMod W), ∑ x, (if IsUnit x ∧ e.symm (b, x) ∉ Γ then (1 : ℝ) else 0) =
        ∑ b, ∑ x, (if IsUnit b ∧ IsUnit x ∧ e.symm (b, x) ∉ Γ then (1 : ℝ) else 0) := by
      unfold unitsF
      rw [sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : IsUnit b
      · rw [ite_eq_left hb]; simp [hb]
      · rw [ite_eq_right hb]; simp [hb]
    rw [h1, sum_splitK e (fun p => if IsUnit p.1 ∧ IsUnit p.2 ∧ e.symm p ∉ Γ then (1 : ℝ) else 0)]
    refine sum_congr rfl fun u _ => ?_
    have hu := isUnit_symm_iffK e (e u)
    rw [RingEquiv.symm_apply_apply] at hu
    simp only [RingEquiv.symm_apply_apply]
    by_cases h : IsUnit u
    · have := hu.mp h; simp [h, this.1, this.2]
    · have : ¬ (IsUnit (e u).1 ∧ IsUnit (e u).2) := fun h' => h (hu.mpr h')
      by_cases h1 : IsUnit (e u).1
      · have h2 : ¬ IsUnit (e u).2 := fun h2 => this ⟨h1, h2⟩
        simp [h, h2]
      · simp [h, h1]
  -- the deleted units of `Q`
  have hdel : ∑ u, (if IsUnit u ∧ u ∉ Γ then (1 : ℝ) else 0) = Nat.totient Q - Γ.card := by
    have hsub : Γ ⊆ unitsF (ZMod Q) := fun u hu => (mem_unitsF _).mpr (hΓ u hu)
    rw [← card_eq_sum_booleK]
    have : univ.filter (fun u => IsUnit u ∧ u ∉ Γ) = unitsF (ZMod Q) \ Γ := by
      ext u; simp [mem_unitsF]
    rw [this, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), card_unitsF_zmodK]
  have hφ : (Nat.totient Q : ℝ) = Nat.totient W * Nat.totient N := by
    rw [← hQ, Nat.totient_mul hWN]; push_cast; ring
  rw [sum_congr rfl fun b _ => hb b, ← mul_sum, hsum, hdel, card_unitsF_zmodK]
  rw [inv_mul_le_iff₀ hφN]
  rw [hφ] at hcard
  nlinarith

end beta

end RamseyGoldbach
