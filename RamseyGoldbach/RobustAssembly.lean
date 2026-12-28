module

public import RamseyGoldbach.Assembly

@[expose] public section

/-!
# Robust fibre assembly (Proposition 3.6 with deleted units and a popularity threshold)

`NOTE_THETA3_v1_1` §3.4. A colouring `col` of `R × ZMod N` and a deletion predicate `del`:
the units `(b, x)` with `del b x` are removed (`Γ` is the complement). For `c ∈ R`, `z` is
*popular* if the weighted count `Σ(c,z) = ∑_j ∑_b a_j^b ⋆ a_j^{c-b}(z)` of monochromatic pairs in
`Γ` is at least `τ r_R(c) ν⋆ν(z)`, where `r_R(c)` counts the unit pairs of `R` summing to `c`.

Deviation from the note: the fill step of Step 3 is not used. Theorem W holds for fibre densities
`m ≥ 0.333` (`theoremW`), so only fibres with more than `0.1%` deleted units are lost, and their
share is at most `1000 ε₀`. This removes the error `e₅`, which in the note forces the Dusart-level
bound `Π(L₁) ≥ 2.8976·10⁻⁴`.
-/

namespace RamseyGoldbach.Box

open Finset Sparse

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

section defs

open Classical in
/-- The fibre of colour `j` over the unit `b`, with deleted points removed. -/
noncomputable def rfib (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop) (j : Fin 3) (b : R)
    (x : ZMod N) : ℝ :=
  if IsUnit b ∧ ¬ del b x ∧ col b x = j then nu N x else 0

open Classical in
/-- The deleted share of the fibre over `b`. -/
noncomputable def betaF (del : R → ZMod N → Prop) (b : R) : ℝ :=
  mean (fun x => if del b x then nu N x else 0)

/-- `Σ(c, z)`. -/
noncomputable def sigmaF (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop) (c : R)
    (z : ZMod N) : ℝ :=
  ∑ j, ∑ b, nconv (rfib col del j b) (rfib col del j (c - b)) z

open Classical in
/-- `r_R(c)`, the number of unit pairs of `R` summing to `c`. -/
noncomputable def rR (c : R) : ℝ := (univ.filter fun b : R => IsUnit b ∧ IsUnit (c - b)).card

open Classical in
/-- The popular sums of a class. -/
noncomputable def popSet (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop) (τ : ℝ) (c : R) :
    Finset (ZMod N) :=
  univ.filter fun z => τ * rR c * nconv (nu N) (nu N) z ≤ sigmaF col del c z

/-- The mono mass of a class. -/
noncomputable def rPc (S : BoxSys R) (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop)
    (c : R) : ℝ :=
  ((evensF R).card : ℝ) * ∑ b, rho S.w S.B b (c - b) *
    ∑ j, mean (rfib col del j b) * mean (rfib col del j (c - b))

end defs

section basics

variable (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop)

theorem rfib_nonneg (j : Fin 3) (b : R) (x : ZMod N) : 0 ≤ rfib col del j b x := by
  classical
  unfold rfib; split_ifs
  · exact nu_nonneg x
  · exact le_refl 0

theorem rfib_le (j : Fin 3) (b : R) (x : ZMod N) : rfib col del j b x ≤ nu N x := by
  classical
  unfold rfib; split_ifs
  · exact le_refl _
  · exact nu_nonneg x

theorem sum_rfib_le (b : R) (x : ZMod N) : ∑ j, rfib col del j b x ≤ nu N x := by
  classical
  unfold rfib
  rw [Fin.sum_univ_three]
  have h := nu_nonneg (N := N) x
  generalize col b x = t
  fin_cases t <;> by_cases h1 : IsUnit b <;> by_cases h2 : del b x <;> simp [h1, h2, h]

theorem sum_rfib_unit {b : R} (hb : IsUnit b) (x : ZMod N) :
    ∑ j, rfib col del j b x = nu N x - (by classical exact if del b x then nu N x else 0) := by
  classical
  unfold rfib
  rw [Fin.sum_univ_three]
  generalize col b x = t
  fin_cases t <;> by_cases h2 : del b x <;> simp [hb, h2]

theorem mean_rfib_nonneg (j : Fin 3) (b : R) : 0 ≤ mean (rfib col del j b) := by
  unfold mean; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => rfib_nonneg col del j b x)

theorem sum_mean_rfib_le (b : R) : ∑ j, mean (rfib col del j b) ≤ 1 := by
  unfold mean
  rw [← mul_sum, sum_comm]
  have h := mean_nu (N := N); unfold mean at h
  rw [← h]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_rfib_le col del b x) (by positivity)

theorem sum_mean_rfib_unit {b : R} (hb : IsUnit b) :
    ∑ j, mean (rfib col del j b) = 1 - betaF del b := by
  classical
  unfold mean betaF mean
  rw [← mul_sum, sum_comm]
  simp_rw [sum_rfib_unit col del hb]
  have h := mean_nu (N := N); unfold mean at h
  rw [sum_sub_distrib, mul_sub, h]

theorem betaF_nonneg (b : R) : 0 ≤ betaF del b := by
  classical
  unfold betaF mean
  exact mul_nonneg (by positivity) (sum_nonneg fun x _ => by split_ifs <;> simp [nu_nonneg])

theorem sum_nconv_rfib_le (b b' : R) (z : ZMod N) :
    ∑ j, nconv (rfib col del j b) (rfib col del j b') z ≤ nconv (nu N) (nu N) z := by
  classical
  unfold nconv
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  -- at most one colour contributes
  have h0 := nu_nonneg (N := N) x
  have h1 := nu_nonneg (N := N) (z - x)
  have key : ∀ j, rfib col del j b x * rfib col del j b' (z - x) ≤
      (if col b x = j then nu N x else 0) * nu N (z - x) := fun j => by
    unfold rfib
    split_ifs <;> simp_all <;> nlinarith
  calc _ ≤ ∑ j, (if col b x = j then nu N x else 0) * nu N (z - x) := sum_le_sum fun j _ => key j
    _ = nu N x * nu N (z - x) := by
        rw [← sum_mul, sum_ite_eq]; simp

theorem rR_le (c : R) : rR c ≤ Fintype.card R := by
  classical
  unfold rR; exact_mod_cast card_le_univ _

theorem rR_nonneg (c : R) : 0 ≤ rR c := by unfold rR; positivity

end basics

section stepone

variable (S : BoxSys R) (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop)

theorem BoxSys.rho_le_inv (S : BoxSys R) {c : R} (hc : c ∈ evensF R) (b : R) :
    ((evensF R).card : ℝ) * rho S.w S.B b (c - b) ≤ 1 := by
  have hK : (0 : ℝ) < (evensF R).card := by exact_mod_cast card_pos.mpr ⟨c, hc⟩
  have h := single_le_sum (f := fun b => rho S.w S.B b (c - b))
    (fun b _ => S.rho_nonneg' _ _) (mem_univ b)
  rw [S.sumE c hc] at h
  calc _ ≤ ((evensF R).card : ℝ) * (1 / (evensF R).card) := mul_le_mul_of_nonneg_left h hK.le
    _ = 1 := by field_simp

/-- **Step 1 (robust).** `μ(Pop_c) ≥ P_c − η^{1/2} − τ r_R(c)`. -/
theorem rstep1 {τ : ℝ} (hτ : 0 ≤ τ) {c : R} (hc : c ∈ evensF R) :
    rPc S col del c - Real.sqrt (energyRatio N - 1) - τ * rR c ≤
      ((popSet col del τ c).card : ℝ) / N := by
  classical
  set K := ((evensF R).card : ℝ)
  have hK : 0 < K := by
    have : 0 < (evensF R).card := card_pos.mpr ⟨c, hc⟩
    show (0 : ℝ) < ((evensF R).card : ℝ); exact_mod_cast this
  set I : ZMod N → ℝ := fun z => K * ∑ b, rho S.w S.B b (c - b) *
    ∑ j, nconv (rfib col del j b) (rfib col del j (c - b)) z
  have hmean : mean I = rPc S col del c := by
    unfold mean rPc
    simp only [I, ← mean_nconv]
    unfold mean
    simp only [mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    exact sum_congr rfl fun z _ => by ring
  have hterm : ∀ z b, 0 ≤ ∑ j, nconv (rfib col del j b) (rfib col del j (c - b)) z :=
    fun z b => sum_nonneg fun j _ => nconv_nonneg (rfib_nonneg col del j b)
      (rfib_nonneg col del j (c - b)) z
  have hI1 : ∀ z, I z ≤ sigmaF col del c z := fun z => by
    simp only [I, sigmaF]
    rw [mul_sum, sum_comm]
    refine sum_le_sum fun b _ => ?_
    rw [← mul_assoc]
    calc K * rho S.w S.B b (c - b) * ∑ j, nconv (rfib col del j b) (rfib col del j (c - b)) z
        ≤ 1 * ∑ j, nconv (rfib col del j b) (rfib col del j (c - b)) z :=
          mul_le_mul_of_nonneg_right (S.rho_le_inv hc b) (hterm z b)
      _ = _ := one_mul _
  have hI2 : ∀ z, I z ≤ nconv (nu N) (nu N) z := fun z => by
    calc I z ≤ K * ∑ b, rho S.w S.B b (c - b) * nconv (nu N) (nu N) z :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            (sum_nconv_rfib_le col del b (c - b) z) (S.rho_nonneg' _ _)) hK.le
      _ = nconv (nu N) (nu N) z := by
          rw [← sum_mul, S.sumE c hc]
          show K * (1 / K * _) = _
          field_simp
  have hnn : ∀ z, 0 ≤ nconv (nu N) (nu N) z := fun z => nconv_nonneg nu_nonneg nu_nonneg z
  have hpt : ∀ z, I z ≤ (if z ∈ popSet col del τ c then nconv (nu N) (nu N) z else 0) +
      τ * rR c * nconv (nu N) (nu N) z := fun z => by
    have h3 : 0 ≤ τ * rR c * nconv (nu N) (nu N) z :=
      mul_nonneg (mul_nonneg hτ (rR_nonneg c)) (hnn z)
    by_cases hz : z ∈ popSet col del τ c
    · rw [ite_eq_left hz]; linarith [hI2 z]
    · rw [ite_eq_right hz, zero_add]
      simp only [popSet, mem_filter, mem_univ, true_and, not_le] at hz
      linarith [hI1 z]
  have h1 : mean I ≤ (N : ℝ)⁻¹ * ∑ z ∈ popSet col del τ c, nconv (nu N) (nu N) z +
      τ * rR c := by
    have hm : mean (fun z => τ * rR c * nconv (nu N) (nu N) z) = τ * rR c := by
      unfold mean; rw [← mul_sum]
      have := mean_nconv_nu (N := N); unfold mean at this
      rw [mul_left_comm, this, mul_one]
    have hs : ∑ z, (if z ∈ popSet col del τ c then nconv (nu N) (nu N) z else 0) =
        ∑ z ∈ popSet col del τ c, nconv (nu N) (nu N) z := by
      rw [← sum_filter]; congr 1; ext; simp
    calc mean I ≤ mean (fun z => (if z ∈ popSet col del τ c then nconv (nu N) (nu N) z else 0) +
          τ * rR c * nconv (nu N) (nu N) z) := by
          unfold mean
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hpt z) (by positivity)
      _ = _ := by
          unfold mean at hm ⊢; rw [sum_add_distrib, mul_add, hs, hm]
  have e : univ.filter (fun z => z ∈ popSet col del τ c) = popSet col del τ c := by ext; simp
  have h2 := mean_restrict_nconv_nu_le (N := N) (popSet col del τ c)
  linarith

end stepone

section steptwo

variable (S : BoxSys R) (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop)

open Classical in
/-- `C_{K₀}` of the fibres over `x`, minus `{ν⋆ν > 2}` (Step 2). -/
noncomputable def tSet (x : R) : Finset (ZMod N) :=
  univ.filter fun z => (∃ j, cW ≤ nconv (rfib col del j x) (rfib col del j x) z) ∧
    nconv (nu N) (nu N) z ≤ 2

/-- `S_x = ∑_j α_j(x)²`. -/
noncomputable def rSx (x : R) : ℝ := ∑ j, mean (rfib col del j x) ^ 2

theorem tSet_sub {τ : ℝ} (hτ : 0 ≤ τ) (h2τ : 2 * τ * Fintype.card R ≤ cW) (x : R) :
    tSet col del x ⊆ popSet col del τ (x + x) := by
  classical
  intro z hz
  simp only [tSet, mem_filter, mem_univ, true_and] at hz
  obtain ⟨⟨j, hj⟩, h2⟩ := hz
  simp only [popSet, mem_filter, mem_univ, true_and]
  have hnn := nconv_nonneg (nu_nonneg (N := N)) nu_nonneg z
  have hr := rR_le (x + x)
  have hr0 := rR_nonneg (x + x)
  have h1 : τ * rR (x + x) * nconv (nu N) (nu N) z ≤ cW := by
    calc _ ≤ τ * Fintype.card R * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hr hτ) h2 hnn (by positivity)
      _ ≤ cW := by linarith
  refine h1.trans (hj.trans ?_)
  unfold sigmaF
  have hb : nconv (rfib col del j x) (rfib col del j x) z ≤
      ∑ b, nconv (rfib col del j b) (rfib col del j (x + x - b)) z := by
    have := single_le_sum (f := fun b => nconv (rfib col del j b) (rfib col del j (x + x - b)) z)
      (fun b _ => nconv_nonneg (rfib_nonneg col del j b) (rfib_nonneg col del j _) z) (mem_univ x)
    simpa only [add_sub_cancel_right] using this
  refine hb.trans (single_le_sum (f := fun j => ∑ b, nconv (rfib col del j b)
    (rfib col del j (x + x - b)) z) (fun j _ => sum_nonneg fun b _ => nconv_nonneg
      (rfib_nonneg col del j b) (rfib_nonneg col del j _) z) (mem_univ j))

/-- **Steps 1–2 for one class (robust).** -/
theorem rstep12 {τ : ℝ} (hτ : 0 ≤ τ) (h2τ : 2 * τ * Fintype.card R ≤ cW) {c : R}
    (hc : c ∈ evensF R) :
    rPc S col del c - Real.sqrt (energyRatio N - 1) - τ * rR c +
        ((evensF R).card : ℝ) / Fintype.card R *
          ∑ x ∈ (unitsF R).filter (fun x => x + x = c),
            (((tSet col del x).card : ℝ) / N - rSx col del x) ≤
      ((popSet col del τ c).card : ℝ) / N := by
  classical
  have h1 := rstep1 S col del hτ hc
  have hη := Real.sqrt_nonneg (energyRatio N - 1)
  have hτr : 0 ≤ τ * rR c := mul_nonneg hτ (rR_nonneg c)
  by_cases hne : ((unitsF R).filter (fun x => x + x = c)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨hx₀u, hx₀c⟩ := mem_filter.mp hx₀
    have hx₀u' := (mem_unitsF R).mp hx₀u
    have hc2 : c = 2 * x₀ := by rw [← hx₀c]; ring
    set F := (unitsF R).filter (fun x => x + x = c)
    set K := ((evensF R).card : ℝ)
    have hK : 0 < K := by
      have : 0 < (evensF R).card := card_pos.mpr ⟨c, hc⟩
      show (0 : ℝ) < ((evensF R).card : ℝ)
      exact_mod_cast this
    have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
    have hF := S.sum_rho_diag hx₀u' hc2 (fun _ _ => 1)
    simp only [mul_one] at hF
    rw [S.sumE c hc, sum_const, nsmul_eq_mul] at hF
    have hP := S.sum_rho_diag hx₀u' hc2
      (fun x y => ∑ j, mean (rfib col del j x) * mean (rfib col del j y))
    have hPc : rPc S col del c = K / Fintype.card R * ∑ x ∈ F, rSx col del x := by
      unfold rPc; rw [hP, ← sum_div, mul_div_assoc', div_mul_eq_mul_div]
      congr 2
      refine sum_congr rfl fun x _ => ?_
      unfold rSx; simp only [sq]
    have hT : ∀ x ∈ F, ((tSet col del x).card : ℝ) / N ≤
        ((popSet col del τ c).card : ℝ) / N := by
      intro x hx
      obtain ⟨_, hxc⟩ := mem_filter.mp hx
      have := card_le_card (tSet_sub col del hτ h2τ x)
      rw [hxc] at this
      gcongr
    have hsum : ∑ x ∈ F, ((tSet col del x).card : ℝ) / N ≤
        F.card * (((popSet col del τ c).card : ℝ) / N) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hT
    have hFc : (F.card : ℝ) = Fintype.card R / K := by
      field_simp at hF; exact hF.symm
    rw [sum_sub_distrib, hPc]
    have : K / Fintype.card R * ∑ x ∈ F, ((tSet col del x).card : ℝ) / N ≤
        ((popSet col del τ c).card : ℝ) / N := by
      calc _ ≤ K / Fintype.card R * (F.card * (((popSet col del τ c).card : ℝ) / N)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by rw [hFc]; field_simp
    nlinarith
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, mul_zero, add_zero]
    exact h1

end steptwo

section fibre

variable (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop)

/-- **Steps 3–4(a), robust: the fibre bound.** -/
theorem rfibre_bound (hN6 : N.Coprime 6)
    (he : Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 1 / 1000000)
    (hv : ∀ a : ZMod N → ℝ, (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) →
      Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 5 / 1000000)
    {x : R} (hx : IsUnit x) :
    (if ∃ j, 23 / 24 < mean (rfib col del j x) then -e6 N
      else if betaF del x ≤ 1 / 1000 then cW else -1) - (energyRatio N - 1) ≤
      ((tSet col del x).card : ℝ) / N - rSx col del x := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ (fun j => mean (rfib col del j x)) univ_nonempty
  set α := fun j => mean (rfib col del j x)
  have hα0 : ∀ j, 0 ≤ α j := fun j => mean_rfib_nonneg col del j x
  have hsum : ∑ j, α j = 1 - betaF del x := sum_mean_rfib_unit col del hx
  have hsum1 : ∑ j, α j ≤ 1 := sum_mean_rfib_le col del x
  set m := α j₀
  have hm0 : 0 ≤ m := hα0 j₀
  have hS : rSx col del x ≤ m := by
    unfold rSx
    calc ∑ j, mean (rfib col del j x) ^ 2 ≤ ∑ j, m * α j :=
          sum_le_sum fun j _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hj₀ j (mem_univ _)) (hα0 j)
      _ = m * ∑ j, α j := by rw [mul_sum]
      _ ≤ m := by nlinarith
  have hm1 : m ≤ 1 := (single_le_sum (fun j _ => hα0 j) (mem_univ j₀)).trans hsum1
  have hm3 : ∑ j, α j ≤ 3 * m := by
    have : ∑ j, α j ≤ ∑ _j : Fin 3, m := sum_le_sum fun j _ => hj₀ j (mem_univ _)
    simp at this; linarith
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsub : ((#{z : ZMod N | cW ≤ nconv (rfib col del j₀ x) (rfib col del j₀ x) z} : ℕ) : ℝ) -
      (#{z : ZMod N | 2 < nconv (nu N) (nu N) z} : ℕ) ≤ (tSet col del x).card := by
    have : #{z : ZMod N | cW ≤ nconv (rfib col del j₀ x) (rfib col del j₀ x) z} ≤
        (tSet col del x).card + #{z : ZMod N | 2 < nconv (nu N) (nu N) z} := by
      refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_univ, true_and] at hz
      simp only [mem_union, tSet, mem_filter, mem_univ, true_and]
      by_cases h2 : nconv (nu N) (nu N) z ≤ 2
      · exact Or.inl ⟨⟨j₀, hz⟩, h2⟩
      · exact Or.inr (not_le.mp h2)
    have := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at this; linarith
  have hdiv : ((#{z : ZMod N | cW ≤ nconv (rfib col del j₀ x) (rfib col del j₀ x) z} : ℕ) : ℝ) / N -
      (energyRatio N - 1) ≤ ((tSet col del x).card : ℝ) / N := by
    have h2 := measure_nconv_gt_two_le (N := N)
    have : ((#{z : ZMod N | cW ≤ nconv (rfib col del j₀ x) (rfib col del j₀ x) z} : ℕ) : ℝ) / N -
        (#{z : ZMod N | 2 < nconv (nu N) (nu N) z} : ℕ) / N ≤ ((tSet col del x).card : ℝ) / N := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right hsub hN.le
    linarith
  have htN : (0 : ℝ) ≤ ((tSet col del x).card : ℝ) / N := by positivity
  have hcnt0 : (0 : ℝ) ≤ ((#{z : ZMod N | cW ≤ nconv (rfib col del j₀ x) (rfib col del j₀ x) z} : ℕ) : ℝ) / N := by
    positivity
  split_ifs with hbig hβ
  · obtain ⟨j, hj⟩ := hbig
    have hm : 23 / 24 < mean (rfib col del j₀ x) := lt_of_lt_of_le hj (hj₀ j (mem_univ _))
    have := step4a (fun y => rfib_nonneg col del j₀ x y) (fun y => rfib_le col del j₀ x y) hm
    unfold e6; linarith
  · push Not at hbig
    have hm333 : 333 / 1000 ≤ mean (rfib col del j₀ x) := by
      show 333 / 1000 ≤ m; linarith
    have := theoremW hN6 (fun y => rfib_nonneg col del j₀ x y) (fun y => rfib_le col del j₀ x y)
      hm333 (hbig j₀) he (hv _ (fun y => rfib_nonneg col del j₀ x y) (fun y => rfib_le col del j₀ x y))
    linarith
  · linarith

end fibre

section core

variable (S : BoxSys R) (col : R → ZMod N → Fin 3) (del : R → ZMod N → Prop)

theorem BoxSys.sum_E_shift (G : R → R → ℝ) :
    ∑ c ∈ evensF R, ∑ b, rho S.w S.B b (c - b) * G b (c - b) =
      ∑ x, ∑ y, rho S.w S.B x y * G x y := by
  rw [← S.sum_shift]
  refine sum_subset (subset_univ _) fun c _ hc => ?_
  exact sum_eq_zero fun b _ => by rw [S.rho_off hc b, zero_mul]

/-- **Proposition 3.6 at box level (robust).** Deleted units of average share `≤ ε₀`, threshold
`τ` with `2τ|R| ≤ c'`: the popular share of `E × ZMod N` is at least
`1/3 + pp·c'/2 − 2001 ε₀ − τ|R| − η^{1/2} − η − e₆`. -/
theorem rcore (hk : S.k₀ = 2) (hpp : 0 ≤ S.pp) (hN6 : N.Coprime 6)
    (he : Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 1 / 1000000)
    (hv : ∀ a : ZMod N → ℝ, (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) →
      Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 5 / 1000000)
    {τ ε₀ : ℝ} (hτ : 0 ≤ τ) (h2τ : 2 * τ * Fintype.card R ≤ cW) (hε₀ : 0 ≤ ε₀)
    (hβ : ∑ x ∈ unitsF R, betaF del x ≤ ε₀ * (unitsF R).card) :
    1 / 3 + S.pp * cW / 2 - 2001 * ε₀ - τ * Fintype.card R - Real.sqrt (energyRatio N - 1) -
        (energyRatio N - 1) - e6 N ≤
      ((evensF R).card : ℝ)⁻¹ * ∑ c ∈ evensF R, ((popSet col del τ c).card : ℝ) / N := by
  classical
  set K := ((evensF R).card : ℝ)
  set U := unitsF R
  set r := (Fintype.card R : ℝ)
  set η := Real.sqrt (energyRatio N - 1)
  set δ := energyRatio N - 1
  have hK : 0 < K := by
    have : 0 < (evensF R).card := card_pos.mpr ⟨2 * 1, (mem_evensF R).mpr ⟨1, rfl⟩⟩
    show (0 : ℝ) < ((evensF R).card : ℝ); exact_mod_cast this
  have hr : 0 < r := by
    show (0 : ℝ) < (Fintype.card R : ℝ); exact_mod_cast Fintype.card_pos
  have hUne : U.Nonempty := ⟨1, (mem_unitsF R).mpr isUnit_one⟩
  have hu : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hUne
  have hδ0 : 0 ≤ δ := by have := energyRatio_ge_one (N := N); simp only [δ]; linarith
  set f : R → ℝ := fun x => ((tSet col del x).card : ℝ) / N - rSx col del x
  -- sum of Steps 1–2
  have h12 : ∑ c ∈ evensF R, (rPc S col del c - η - τ * rR c + K / r *
      ∑ x ∈ U.filter (fun x => x + x = c), f x) ≤
      ∑ c ∈ evensF R, ((popSet col del τ c).card : ℝ) / N :=
    sum_le_sum fun c hc => rstep12 S col del hτ h2τ hc
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h12
  have hfib : ∑ c ∈ evensF R, ∑ x ∈ U.filter (fun x => x + x = c), f x = ∑ x ∈ U, f x :=
    sum_fiberwise_of_maps_to (fun x _ => (mem_evensF R).mpr ⟨x, two_mul x⟩) f
  rw [hfib] at h12
  have hP : ∑ c ∈ evensF R, rPc S col del c = K *
      ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) * mean (rfib col del j y) := by
    unfold rPc
    rw [← mul_sum, S.sum_E_shift (fun x y => ∑ j, mean (rfib col del j x) * mean (rfib col del j y))]
  rw [hP] at h12
  have hτsum : τ * ∑ c ∈ evensF R, rR c ≤ K * (τ * r) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (rR_le c) hτ
  rw [sum_const, nsmul_eq_mul] at h12
  -- Step 4(b)
  have hmono := mono_bound S.w S.B U hUne S.w_nonneg S.w_sum S.B_ne
    (fun ω x hx => (mem_unitsF R).mpr (S.B_unit ω x hx))
    (fun x hx => S.marg x ((mem_unitsF R).mp hx)) S.Ω₀
    (fun ω hω => by rw [S.card₀ ω hω, hk]) S.pp
    (fun x hx => by have := S.ev x ((mem_unitsF R).mp hx); rw [hk] at this; exact_mod_cast this)
    (fun j x => mean (rfib col del j x)) (fun j x => mean_rfib_nonneg col del j x)
    (fun x => sum_mean_rfib_le col del x)
  have hβU : (U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, mean (rfib col del j x)) ≤ ε₀ := by
    rw [sum_congr rfl fun x hx => by rw [sum_mean_rfib_unit col del ((mem_unitsF R).mp hx)]]
    simp only [sub_sub_cancel]
    rw [inv_mul_le_iff₀ hu]; linarith
  set H := U.filter (fun x => ∃ j, 23 / 24 < mean (rfib col del j x))
  set Bd := (U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfib col del j x))).filter
    (fun x => ¬ betaF del x ≤ 1 / 1000)
  set G := (U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfib col del j x))).filter
    (fun x => betaF del x ≤ 1 / 1000)
  -- the bad fibres are few
  have hBd : (Bd.card : ℝ) ≤ 1000 * (ε₀ * U.card) := by
    have : (Bd.card : ℝ) * (1 / 1000) ≤ ∑ x ∈ Bd, betaF del x := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => (not_le.mp (mem_filter.mp hx).2).le
    have h2 : ∑ x ∈ Bd, betaF del x ≤ ∑ x ∈ U, betaF del x :=
      sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
        fun x _ _ => betaF_nonneg del x
    linarith
  -- the fibre sum
  have hcW : cW = 1 / 4000 := rfl
  have he6 := e6_nonneg (N := N)
  have hf : ∑ x ∈ U, f x ≥ ((U.card : ℝ) - H.card) * cW - Bd.card * (1 + cW) -
      H.card * e6 N - U.card * δ := by
    have hpt : ∀ x ∈ U, (if ∃ j, 23 / 24 < mean (rfib col del j x) then -e6 N
        else if betaF del x ≤ 1 / 1000 then cW else -1) - δ ≤ f x := fun x hx =>
      rfibre_bound col del hN6 he hv ((mem_unitsF R).mp hx)
    have hs := sum_le_sum hpt
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul,
      sum_ite, sum_const, nsmul_eq_mul, sum_ite, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul] at hs
    have hcard := card_filter_add_card_filter_not
      (s := U) (fun x => ∃ j, 23 / 24 < mean (rfib col del j x))
    have hcard2 := card_filter_add_card_filter_not
      (s := U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfib col del j x)))
      (fun x => betaF del x ≤ 1 / 1000)
    have e1 : ((U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (rfib col del j x))).card : ℝ) =
        U.card - H.card := by rw [← hcard]; push_cast; ring
    have e2 : (G.card : ℝ) = U.card - H.card - Bd.card := by
      rw [← e1, ← hcard2]; push_cast; ring
    rw [e2] at hs
    have : (-1 : ℝ) = cW - (1 + cW) := by ring
    nlinarith
  -- numerics
  have hpp2 : S.pp / 2 ≤ U.card / r := by
    have := S.pp_div_le (by rw [hk]; norm_num); rw [hk, Nat.cast_ofNat] at this; exact this
  have hUr : (U.card : ℝ) ≤ r := by
    show (U.card : ℝ) ≤ (Fintype.card R : ℝ); exact_mod_cast card_le_univ U
  have hHU : (H.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hH0 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  set h := (H.card : ℝ) / U.card
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 := by rw [div_le_one hu]; exact hHU
  have hfr : (U.card - H.card) * cW / r ≥ S.pp / 2 * (1 - h) * cW := by
    have : (U.card - H.card) * cW / r = U.card / r * (1 - h) * cW := by
      simp only [h]; field_simp
    rw [this]
    have : 0 ≤ (1 - h) * cW := mul_nonneg (by linarith) (by rw [hcW]; norm_num)
    nlinarith
  have hBr : Bd.card * (1 + cW) / r ≤ 2000 * ε₀ := by
    rw [div_le_iff₀ hr]
    have : (1 + cW) ≤ 2 := by rw [hcW]; norm_num
    have hB0 : (0 : ℝ) ≤ Bd.card := Nat.cast_nonneg _
    calc Bd.card * (1 + cW) ≤ (1000 * (ε₀ * U.card)) * 2 :=
          mul_le_mul hBd this (by rw [hcW]; norm_num) (by positivity)
      _ ≤ 2000 * ε₀ * r := by nlinarith
  have hHr : H.card * e6 N / r ≤ e6 N := by rw [div_le_iff₀ hr]; nlinarith
  have hUδ : U.card * δ / r ≤ δ := by rw [div_le_iff₀ hr]; nlinarith
  have hgain : S.pp * cW / 2 ≤ S.pp / 32 * h + S.pp / 2 * (1 - h) * cW := by
    rw [hcW]; nlinarith
  have hfdiv : (∑ x ∈ U, f x) / r ≥ ((U.card : ℝ) - H.card) * cW / r - Bd.card * (1 + cW) / r -
      H.card * e6 N / r - U.card * δ / r := by
    rw [ge_iff_le, ← sub_div, ← sub_div, ← sub_div]; exact div_le_div_of_nonneg_right hf hr.le
  have hmain : K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) *
      mean (rfib col del j y) - K * η - τ * ∑ c ∈ evensF R, rR c + K / r * ∑ x ∈ U, f x) ≥
      (∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) * mean (rfib col del j y)) - η -
        τ * r + (∑ x ∈ U, f x) / r := by
    have : K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) *
        mean (rfib col del j y) - K * η - τ * ∑ c ∈ evensF R, rR c + K / r * ∑ x ∈ U, f x) =
        (∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) * mean (rfib col del j y)) - η -
          K⁻¹ * (τ * ∑ c ∈ evensF R, rR c) + (∑ x ∈ U, f x) / r := by
      field_simp
    rw [this]
    have : K⁻¹ * (τ * ∑ c ∈ evensF R, rR c) ≤ τ * r := by
      rw [inv_mul_le_iff₀ hK]; exact hτsum
    linarith
  have hfin : 1 / 3 + S.pp * cW / 2 - 2001 * ε₀ - τ * r - η - δ - e6 N ≤
      K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) *
        mean (rfib col del j y) - K * η - τ * ∑ c ∈ evensF R, rR c + K / r * ∑ x ∈ U, f x) := by
    have hm' : 1 / 3 - 2 / 3 * ε₀ + S.pp / 32 * h ≤
        ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (rfib col del j x) * mean (rfib col del j y) := by
      have : 2 / 3 * ((U.card : ℝ)⁻¹ * ∑ x ∈ U, (1 - ∑ j, mean (rfib col del j x))) ≤
          2 / 3 * ε₀ := by linarith
      linarith
    linarith
  calc _ ≤ _ := hfin
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hK.le)
      linarith

end core

end RamseyGoldbach.Box
