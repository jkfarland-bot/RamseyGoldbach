module

public import RamseyGoldbach.LemmaM
public import RamseyGoldbach.FibreBounds

@[expose] public section

/-!
# Fibre assembly (Proposition 3.6 with `Γ = U`)

`NOTE_THETA3_v1_1` §3.4. On `ZMod W × ZMod N`, a colouring `col b x ∈ Fin 3` of the pairs of
units, and a box system `S` on `ZMod W` (Lemma M). For a class `c` of `ZMod W` let `Cov c` be
the set of `z` with a monochromatic pair `(b, x) + (b', x') = (c, z)` of units.
-/

namespace RamseyGoldbach.Box

open Finset Sparse

set_option linter.unusedSectionVars false

section ring

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

theorem rho_nonneg {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (B : Ω → Finset R)
    (x y : R) : 0 ≤ rho w B x y := by
  unfold rho
  exact sum_nonneg fun ω _ => div_nonneg (mul_nonneg (hw ω) (by split_ifs <;> norm_num))
    (by positivity)

theorem BoxSys.units_of_rho_ne_zero (S : BoxSys R) {x y : R} (h : rho S.w S.B x y ≠ 0) :
    IsUnit x ∧ IsUnit y := by
  unfold rho at h
  obtain ⟨ω, _, hω⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hx : x ∈ S.B ω
  · by_cases hy : y ∈ S.B ω
    · exact ⟨S.B_unit ω x hx, S.B_unit ω y hy⟩
    · simp [hy] at hω
  · simp [hx] at hω

theorem BoxSys.rho_nonneg' (S : BoxSys R) (x y : R) : 0 ≤ rho S.w S.B x y :=
  rho_nonneg S.w_nonneg S.B x y

/-- On a doubled unit class, `ρ` lives on the diagonal. -/
theorem BoxSys.sum_rho_diag (S : BoxSys R) {c b₀ : R} (hb₀ : IsUnit b₀) (hc : c = 2 * b₀)
    (F : R → R → ℝ) :
    ∑ x, rho S.w S.B x (c - x) * F x (c - x) =
      ∑ x ∈ (unitsF R).filter (fun x => x + x = c), F x x / Fintype.card R := by
  rw [sum_filter, ← sum_subset (subset_univ (unitsF R))]
  · refine sum_congr rfl fun x hx => ?_
    have hxu := (mem_unitsF R).mp hx
    by_cases hxx : x + x = c
    · have : c - x = x := by rw [← hxx]; ring
      rw [ite_eq_left hxx, this, S.diag x hxu]; ring
    · rw [ite_eq_right hxx, S.offdiag x (c - x) b₀ hb₀ (by rw [add_sub_cancel, hc])
        (fun h => hxx ((eq_sub_iff_add_eq).mp h)), zero_mul]
  · intro x _ hx
    have hxu : ¬ IsUnit x := fun h => hx ((mem_unitsF R).mpr h)
    have : rho S.w S.B x (c - x) = 0 := by
      by_contra h; exact hxu (S.units_of_rho_ne_zero h).1
    rw [this, zero_mul]

/-- The weight of the diagonal of `ρ` is `|U|/|R| ≥ pp/k₀`. -/
theorem BoxSys.pp_div_le (S : BoxSys R) (hk : 0 < S.k₀) :
    S.pp / S.k₀ ≤ ((unitsF R).card : ℝ) / Fintype.card R := by
  have hU : ∑ x, rho S.w S.B x x = ((unitsF R).card : ℝ) / Fintype.card R := by
    rw [← sum_subset (subset_univ (unitsF R))]
    · rw [sum_congr rfl fun x hx => S.diag x ((mem_unitsF R).mp hx), sum_const, nsmul_eq_mul]
      ring
    · intro x _ hx
      by_contra h
      exact hx ((mem_unitsF R).mpr (S.units_of_rho_ne_zero h).1)
  rw [← hU]
  -- weight of the event
  have hev : ∑ ω ∈ S.Ω₀, S.w ω = S.pp := by
    obtain ⟨u, hu⟩ : (unitsF R).Nonempty := ⟨1, (mem_unitsF R).mpr isUnit_one⟩
    have hsum : ∑ x ∈ unitsF R, ∑ ω ∈ S.Ω₀, S.w ω * (if x ∈ S.B ω then 1 else 0) / S.k₀ =
        S.pp := by
      rw [sum_congr rfl fun x hx => S.ev x ((mem_unitsF R).mp hx), sum_const, nsmul_eq_mul]
      have : (0 : ℝ) < (unitsF R).card := by exact_mod_cast card_pos.mpr ⟨u, hu⟩
      field_simp
    rw [← hsum, sum_comm]
    refine sum_congr rfl fun ω hω => ?_
    rw [← sum_div, ← mul_sum, sum_boole]
    have hsub : (unitsF R).filter (fun x => x ∈ S.B ω) = S.B ω := by
      ext x; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_unitsF R).mpr (S.B_unit ω x h), h⟩⟩
    rw [hsub, S.card₀ ω hω]
    have : (0 : ℝ) < S.k₀ := by exact_mod_cast hk
    field_simp
  -- the diagonal dominates the event part
  have hk' : (0 : ℝ) < S.k₀ := by exact_mod_cast hk
  have step : ∀ x, ∑ ω ∈ S.Ω₀, S.w ω * (if x ∈ S.B ω then 1 else 0) / (S.k₀ : ℝ) ^ 2 ≤
      rho S.w S.B x x := fun x => by
    unfold rho
    calc ∑ ω ∈ S.Ω₀, S.w ω * (if x ∈ S.B ω then 1 else 0) / (S.k₀ : ℝ) ^ 2
        ≤ ∑ ω ∈ S.Ω₀, S.w ω * ((if x ∈ S.B ω then 1 else 0) * (if x ∈ S.B ω then 1 else 0)) /
            ((S.B ω).card : ℝ) ^ 2 := sum_le_sum fun ω hω => by
          rw [S.card₀ ω hω]; by_cases hx : x ∈ S.B ω <;> simp [hx]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ =>
          div_nonneg (mul_nonneg (S.w_nonneg ω) (by split_ifs <;> norm_num)) (by positivity))
  calc S.pp / S.k₀ = ∑ x, ∑ ω ∈ S.Ω₀, S.w ω * (if x ∈ S.B ω then 1 else 0) / (S.k₀ : ℝ) ^ 2 := by
        rw [sum_comm, ← hev, sum_div]
        refine sum_congr rfl fun ω hω => ?_
        rw [← sum_div, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter, S.card₀ ω hω]
        field_simp
    _ ≤ _ := sum_le_sum fun x _ => step x

end ring


/-! ## Colourings of `R × ZMod N` -/

section colouring

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

/-- The fibre of colour `j` over `b`, weighted by `ν`. -/
noncomputable def fib (col : R → ZMod N → Fin 3) (j : Fin 3) (b : R) (x : ZMod N) : ℝ :=
  if col b x = j then nu N x else 0

/-- `(c, z)` is the sum of a monochromatic pair of units. -/
def CovR (col : R → ZMod N → Fin 3) (c : R) (z : ZMod N) : Prop :=
  ∃ b x, IsUnit b ∧ IsUnit (c - b) ∧ IsUnit x ∧ IsUnit (z - x) ∧ col b x = col (c - b) (z - x)

theorem fib_nonneg (col : R → ZMod N → Fin 3) (j : Fin 3) (b : R) (x : ZMod N) :
    0 ≤ fib col j b x := by
  unfold fib; split_ifs
  · exact nu_nonneg x
  · exact le_refl 0

theorem fib_le (col : R → ZMod N → Fin 3) (j : Fin 3) (b : R) (x : ZMod N) :
    fib col j b x ≤ nu N x := by
  unfold fib; split_ifs
  · exact le_refl _
  · exact nu_nonneg x

theorem sum_fib (col : R → ZMod N → Fin 3) (b : R) (x : ZMod N) :
    ∑ j, fib col j b x = nu N x := by
  unfold fib
  rw [Fin.sum_univ_three]
  rcases Fin.exists_fin_succ.mp ⟨col b x, rfl⟩ with h | h <;>
  · generalize col b x = t at *
    fin_cases t <;> simp

theorem sum_mean_fib (col : R → ZMod N → Fin 3) (b : R) :
    ∑ j, mean (fib col j b) = 1 := by
  unfold mean
  rw [← mul_sum, sum_comm]
  simp_rw [sum_fib]
  have := mean_nu (N := N); unfold mean at this; exact this

theorem nu_ne_zero_unit {x : ZMod N} (h : nu N x ≠ 0) : IsUnit x := by
  unfold nu at h; by_contra hx; simp [hx] at h

theorem sum_nconv_fib_le (col : R → ZMod N → Fin 3) (b b' : R) (z : ZMod N) :
    ∑ j, nconv (fib col j b) (fib col j b') z ≤ nconv (nu N) (nu N) z := by
  unfold nconv
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  unfold fib
  have h0 := nu_nonneg (N := N) x
  have h1 := nu_nonneg (N := N) (z - x)
  rw [Fin.sum_univ_three]
  generalize col b x = t
  generalize col b' (z - x) = t'
  fin_cases t <;> fin_cases t' <;> simp <;> nlinarith

theorem nconv_fib_eq_zero (col : R → ZMod N → Fin 3) {c b : R} (hb : IsUnit b)
    (hb' : IsUnit (c - b)) {z : ZMod N} (hz : ¬ CovR col c z) (j : Fin 3) :
    nconv (fib col j b) (fib col j (c - b)) z = 0 := by
  unfold nconv
  rw [sum_eq_zero, mul_zero]
  intro x _
  by_contra h
  rcases mul_ne_zero_iff.mp h with ⟨h1, h2⟩
  unfold fib at h1 h2
  split_ifs at h1 h2 with e1 e2
  · exact hz ⟨b, x, hb, hb', nu_ne_zero_unit h1, nu_ne_zero_unit h2, e1.trans e2.symm⟩
  all_goals exact absurd rfl ‹(0 : ℝ) ≠ 0›

end colouring

section stepone

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

/-- The mono mass `P_c` of a class. -/
noncomputable def Pc (S : BoxSys R) (col : R → ZMod N → Fin 3) (c : R) : ℝ :=
  ((evensF R).card : ℝ) * ∑ b, rho S.w S.B b (c - b) *
    ∑ j, mean (fib col j b) * mean (fib col j (c - b))

open Classical in
/-- The covered set of a class. -/
noncomputable def covSet (col : R → ZMod N → Fin 3) (c : R) : Finset (ZMod N) :=
  univ.filter fun z => CovR col c z

/-- **Step 1.** `μ(Cov_c) ≥ P_c - η^{1/2}`. -/
theorem step1 (S : BoxSys R) (col : R → ZMod N → Fin 3) {c : R} (hc : c ∈ evensF R) :
    Pc S col c - Real.sqrt (energyRatio N - 1) ≤ ((covSet col c).card : ℝ) / N := by
  classical
  set K := ((evensF R).card : ℝ)
  have hK : 0 < K := by
    have : 0 < (evensF R).card := card_pos.mpr ⟨c, hc⟩
    show (0 : ℝ) < ((evensF R).card : ℝ)
    exact_mod_cast this
  set I : ZMod N → ℝ := fun z => K * ∑ b, rho S.w S.B b (c - b) *
    ∑ j, nconv (fib col j b) (fib col j (c - b)) z
  have hmean : mean I = Pc S col c := by
    unfold mean Pc
    simp only [I, ← mean_nconv]
    unfold mean
    simp only [mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    exact sum_congr rfl fun z _ => by ring
  have hpt : ∀ z, I z ≤ if z ∈ covSet col c then nconv (nu N) (nu N) z else 0 := fun z => by
    by_cases hz : CovR col c z
    · have : z ∈ covSet col c := by simp [covSet, hz]
      rw [ite_eq_left this]
      calc I z ≤ K * ∑ b, rho S.w S.B b (c - b) * nconv (nu N) (nu N) z :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
              (sum_nconv_fib_le col b (c - b) z) (S.rho_nonneg' _ _)) hK.le
        _ = nconv (nu N) (nu N) z := by
            rw [← sum_mul, S.sumE c hc]
            show K * (1 / K * _) = _
            field_simp
    · have : z ∉ covSet col c := by simp [covSet, hz]
      rw [ite_eq_right this]
      apply le_of_eq
      simp only [I]
      rw [sum_eq_zero, mul_zero]
      intro b _
      by_cases hr : rho S.w S.B b (c - b) = 0
      · rw [hr, zero_mul]
      · obtain ⟨hb, hb'⟩ := S.units_of_rho_ne_zero hr
        rw [sum_eq_zero fun j _ => nconv_fib_eq_zero col hb hb' hz j, mul_zero]
  have h1 : mean I ≤ (N : ℝ)⁻¹ * ∑ z ∈ covSet col c, nconv (nu N) (nu N) z := by
    unfold mean
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ covSet col c)]
    have e : univ.filter (fun z => z ∈ covSet col c) = covSet col c := by ext; simp
    rw [e]
    calc ∑ z ∈ covSet col c, I z + ∑ z ∈ univ.filter (fun z => z ∉ covSet col c), I z
        ≤ ∑ z ∈ covSet col c, nconv (nu N) (nu N) z + 0 := by
          gcongr with z hz z hz
          · have := hpt z; rwa [ite_eq_left hz] at this
          · refine sum_nonpos fun z hz => ?_
            have := hpt z; rwa [ite_eq_right (mem_filter.mp hz).2] at this
      _ = _ := add_zero _
  have h2 := mean_restrict_nconv_nu_le (N := N) (covSet col c)
  linarith

end stepone

section steptwo

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

open Classical in
/-- Sums covered by a monochromatic pair inside the fibre over `x` (Step 2). -/
noncomputable def diagSet (col : R → ZMod N → Fin 3) (x : R) : Finset (ZMod N) :=
  univ.filter fun z => ∃ j, 0 < nconv (fib col j x) (fib col j x) z

/-- `S_x = ∑_j α_j(x)²`. -/
noncomputable def Sx (col : R → ZMod N → Fin 3) (x : R) : ℝ := ∑ j, mean (fib col j x) ^ 2

theorem diagSet_sub (col : R → ZMod N → Fin 3) {x : R} (hx : IsUnit x) :
    diagSet col x ⊆ covSet col (x + x) := by
  classical
  intro z hz
  simp only [diagSet, mem_filter, mem_univ, true_and] at hz
  obtain ⟨j, hj⟩ := hz
  unfold nconv at hj
  have hs : ∑ y, fib col j x y * fib col j x (z - y) ≠ 0 := by
    intro h; rw [h, mul_zero] at hj; exact lt_irrefl 0 hj
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hs
  rcases mul_ne_zero_iff.mp hy with ⟨h1, h2⟩
  unfold fib at h1 h2
  split_ifs at h1 h2 with e1 e2
  · simp only [covSet, mem_filter, mem_univ, true_and]
    refine ⟨x, y, hx, by rwa [add_sub_cancel_right], nu_ne_zero_unit h1, nu_ne_zero_unit h2, ?_⟩
    rw [add_sub_cancel_right, e1, e2]
  all_goals exact absurd rfl ‹(0 : ℝ) ≠ 0›

/-- **Steps 1–2 for one class.** -/
theorem step12 (S : BoxSys R) (col : R → ZMod N → Fin 3) {c : R} (hc : c ∈ evensF R) :
    Pc S col c - Real.sqrt (energyRatio N - 1) +
        ((evensF R).card : ℝ) / Fintype.card R *
          ∑ x ∈ (unitsF R).filter (fun x => x + x = c),
            (((diagSet col x).card : ℝ) / N - Sx col x) ≤
      ((covSet col c).card : ℝ) / N := by
  classical
  have h1 := step1 S col hc
  have hη := Real.sqrt_nonneg (energyRatio N - 1)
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
    -- `|F| / |R| = 1/K`
    have hF := S.sum_rho_diag hx₀u' hc2 (fun _ _ => 1)
    simp only [mul_one] at hF
    rw [S.sumE c hc, sum_const, nsmul_eq_mul] at hF
    -- `P_c = K ∑_F S_x / |R|`
    have hP := S.sum_rho_diag hx₀u' hc2
      (fun x y => ∑ j, mean (fib col j x) * mean (fib col j y))
    have hPc : Pc S col c = K / Fintype.card R * ∑ x ∈ F, Sx col x := by
      unfold Pc; rw [hP, ← sum_div, mul_div_assoc', div_mul_eq_mul_div]
      congr 2
      refine sum_congr rfl fun x _ => ?_
      unfold Sx; simp only [sq]
    -- `T_x ≤ μ(Cov_c)` on `F`
    have hT : ∀ x ∈ F, ((diagSet col x).card : ℝ) / N ≤ ((covSet col c).card : ℝ) / N := by
      intro x hx
      obtain ⟨hxu, hxc⟩ := mem_filter.mp hx
      have := card_le_card (diagSet_sub col ((mem_unitsF R).mp hxu))
      rw [hxc] at this
      gcongr
    have hsum : ∑ x ∈ F, ((diagSet col x).card : ℝ) / N ≤
        F.card * (((covSet col c).card : ℝ) / N) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hT
    have hFc : (F.card : ℝ) = Fintype.card R / K := by
      field_simp at hF; exact hF.symm
    rw [sum_sub_distrib, hPc]
    have : K / Fintype.card R * ∑ x ∈ F, ((diagSet col x).card : ℝ) / N ≤
        ((covSet col c).card : ℝ) / N := by
      calc _ ≤ K / Fintype.card R * (F.card * (((covSet col c).card : ℝ) / N)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by rw [hFc]; field_simp
    nlinarith
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, mul_zero, add_zero]
    exact h1

end steptwo

section assembly

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

theorem BoxSys.sum_rho_total (S : BoxSys R) : ∑ x, ∑ y, rho S.w S.B x y = 1 := by
  have h := sum_rho_mul S.w S.B (fun _ _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  refine (sum_congr rfl fun ω _ => ?_).trans S.w_sum
  have hc : ((S.B ω).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (S.B_ne ω)).ne'
  simp only [sum_const, nsmul_eq_mul, mul_one]
  field_simp

theorem BoxSys.sum_shift (S : BoxSys R) (G : R → R → ℝ) :
    ∑ c, ∑ b, rho S.w S.B b (c - b) * G b (c - b) = ∑ x, ∑ y, rho S.w S.B x y * G x y := by
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  exact Equiv.sum_comp (Equiv.subRight b) (fun y => rho S.w S.B b y * G b y)

/-- The pair law lives on pairs summing into `E`. -/
theorem BoxSys.rho_off (S : BoxSys R) {c : R} (hc : c ∉ evensF R) (b : R) :
    rho S.w S.B b (c - b) = 0 := by
  have htot := S.sum_shift (fun _ _ => 1)
  simp only [mul_one] at htot
  rw [S.sum_rho_total, ← sum_filter_add_sum_filter_not univ (fun c => c ∈ evensF R)] at htot
  have hE : univ.filter (fun c => c ∈ evensF R) = evensF R := by ext; simp
  rw [hE, sum_congr rfl fun c hc => S.sumE c hc, sum_const, nsmul_eq_mul] at htot
  have hK : ((evensF R).card : ℝ) ≠ 0 := by
    have : (evensF R).Nonempty := ⟨2 * 1, (mem_evensF R).mpr ⟨1, rfl⟩⟩
    exact_mod_cast (card_pos.mpr this).ne'
  rw [mul_one_div_cancel hK] at htot
  have h0 : ∑ c ∈ univ.filter (fun c => c ∉ evensF R), ∑ b, rho S.w S.B b (c - b) = 0 := by
    linarith
  rw [sum_eq_zero_iff_of_nonneg (fun c _ => sum_nonneg fun b _ => S.rho_nonneg' _ _)] at h0
  have h1 := h0 c (by simp [hc])
  rw [sum_eq_zero_iff_of_nonneg (fun b _ => S.rho_nonneg' _ _)] at h1
  exact h1 b (mem_univ _)

theorem sum_Pc (S : BoxSys R) (col : R → ZMod N → Fin 3) :
    ∑ c ∈ evensF R, Pc S col c = ((evensF R).card : ℝ) *
      ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (fib col j x) * mean (fib col j y) := by
  unfold Pc
  rw [← mul_sum, ← S.sum_shift]
  congr 1
  refine sum_subset (subset_univ _) fun c _ hc => ?_
  exact sum_eq_zero fun b _ => by rw [S.rho_off hc b, zero_mul]

theorem energyRatio_ge_one : 1 ≤ energyRatio N := by
  have h := mean_sq_sub_one (N := N)
  have : 0 ≤ mean (fun z => (nconv (nu N) (nu N) z - 1) ^ 2) := by
    unfold mean; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- The error of Step 4(a). -/
noncomputable def e6 (N : ℕ) : ℝ :=
  4 * (energyRatio N - 1) + 64 * Real.sqrt (energyRatio N * (energyRatio N - 1))

theorem e6_nonneg : 0 ≤ e6 N := by
  have := energyRatio_ge_one (N := N)
  unfold e6; have := Real.sqrt_nonneg (energyRatio N * (energyRatio N - 1)); nlinarith

/-- **Steps 3–4(a): the fibre bound.** -/
theorem fibre_bound (col : R → ZMod N → Fin 3) (hN6 : N.Coprime 6)
    (he : Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 1 / 1000000)
    (hv : ∀ a : ZMod N → ℝ, (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) →
      Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 5 / 1000000)
    (x : R) :
    (if ∃ j, 23 / 24 < mean (fib col j x) then -e6 N else cW) ≤
      ((diagSet col x).card : ℝ) / N - Sx col x := by
  classical
  obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ (fun j => mean (fib col j x)) univ_nonempty
  set α := fun j => mean (fib col j x)
  have hα0 : ∀ j, 0 ≤ α j := fun j => by
    simp only [α]; unfold mean
    exact mul_nonneg (by positivity) (sum_nonneg fun y _ => fib_nonneg col j x y)
  have hsum : ∑ j, α j = 1 := sum_mean_fib col x
  set m := α j₀
  have hS : Sx col x ≤ m := by
    unfold Sx
    calc ∑ j, mean (fib col j x) ^ 2 ≤ ∑ j, m * α j :=
          sum_le_sum fun j _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hj₀ j (mem_univ _)) (hα0 j)
      _ = m := by rw [← mul_sum, hsum, mul_one]
  have hm1 : m ≤ 1 := by
    rw [← hsum]; exact single_le_sum (fun j _ => hα0 j) (mem_univ j₀)
  have hm3 : 1 / 3 ≤ m := by
    have : ∑ j, α j ≤ ∑ _j : Fin 3, m := sum_le_sum fun j _ => hj₀ j (mem_univ _)
    simp at this; linarith
  have hcW : (0 : ℝ) < cW := by unfold cW; norm_num
  have hsub : ((#{z : ZMod N | cW ≤ nconv (fib col j₀ x) (fib col j₀ x) z} : ℕ) : ℝ) ≤
      (diagSet col x).card := by
    exact_mod_cast card_le_card fun z hz => by
      simp only [diagSet, mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨j₀, lt_of_lt_of_le hcW hz⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hdiv : ((#{z : ZMod N | cW ≤ nconv (fib col j₀ x) (fib col j₀ x) z} : ℕ) : ℝ) / N ≤
      ((diagSet col x).card : ℝ) / N := div_le_div_of_nonneg_right hsub hN.le
  split_ifs with hbig
  · obtain ⟨j, hj⟩ := hbig
    have hm : 23 / 24 < mean (fib col j₀ x) := lt_of_lt_of_le hj (hj₀ j (mem_univ _))
    have := step4a (fun y => fib_nonneg col j₀ x y) (fun y => fib_le col j₀ x y) hm
    unfold e6; linarith
  · push Not at hbig
    have := theoremW hN6 (fun y => fib_nonneg col j₀ x y) (fun y => fib_le col j₀ x y)
      (le_trans (by norm_num) hm3)
      (hbig j₀) he (hv _ (fun y => fib_nonneg col j₀ x y) (fun y => fib_le col j₀ x y))
    linarith

end assembly

section core

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

/-- **Proposition 3.6 with `Γ = U` (box level).** For a box system with `k₀ = 2` on `R` and a
3-colouring of the units of `R × ZMod N`, `gcd(N, 6) = 1`, with the smallness hypotheses of
Theorem W, the covered share of `E × ZMod N` is at least `1/3 + pp·c'/2 - η^{1/2} - e₆`. -/
theorem core (S : BoxSys R) (hk : S.k₀ = 2) (hpp : 0 ≤ S.pp) (col : R → ZMod N → Fin 3)
    (hN6 : N.Coprime 6)
    (he : Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 1 / 1000000)
    (hv : ∀ a : ZMod N → ℝ, (∀ x, 0 ≤ a x) → (∀ x, a x ≤ nu N x) →
      Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 5 / 1000000) :
    1 / 3 + S.pp * cW / 2 - Real.sqrt (energyRatio N - 1) - e6 N ≤
      ((evensF R).card : ℝ)⁻¹ * ∑ c ∈ evensF R, ((covSet col c).card : ℝ) / N := by
  classical
  set K := ((evensF R).card : ℝ)
  set U := unitsF R
  set r := (Fintype.card R : ℝ)
  set η := Real.sqrt (energyRatio N - 1)
  have hK : 0 < K := by
    have : 0 < (evensF R).card := card_pos.mpr ⟨2 * 1, (mem_evensF R).mpr ⟨1, rfl⟩⟩
    show (0 : ℝ) < ((evensF R).card : ℝ)
    exact_mod_cast this
  have hr : 0 < r := by
    show (0 : ℝ) < (Fintype.card R : ℝ); exact_mod_cast Fintype.card_pos
  have hUne : U.Nonempty := ⟨1, (mem_unitsF R).mpr isUnit_one⟩
  have hu : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hUne
  set α : Fin 3 → R → ℝ := fun j x => mean (fib col j x)
  set f : R → ℝ := fun x => ((diagSet col x).card : ℝ) / N - Sx col x
  -- sum of Steps 1–2 over the classes
  have h12 : ∑ c ∈ evensF R, (Pc S col c - η + K / r *
      ∑ x ∈ U.filter (fun x => x + x = c), f x) ≤
      ∑ c ∈ evensF R, ((covSet col c).card : ℝ) / N :=
    sum_le_sum fun c hc => step12 S col hc
  rw [sum_add_distrib, sum_sub_distrib, sum_Pc, ← mul_sum, sum_const, nsmul_eq_mul] at h12
  have hfib : ∑ c ∈ evensF R, ∑ x ∈ U.filter (fun x => x + x = c), f x = ∑ x ∈ U, f x :=
    sum_fiberwise_of_maps_to (fun x _ => (mem_evensF R).mpr ⟨x, two_mul x⟩) f
  rw [hfib] at h12
  -- Step 4(b): the box average
  have hmono := mono_bound S.w S.B U hUne S.w_nonneg S.w_sum S.B_ne
    (fun ω x hx => (mem_unitsF R).mpr (S.B_unit ω x hx))
    (fun x hx => S.marg x ((mem_unitsF R).mp hx)) S.Ω₀
    (fun ω hω => by rw [S.card₀ ω hω, hk]) S.pp
    (fun x hx => by have := S.ev x ((mem_unitsF R).mp hx); rw [hk] at this; exact_mod_cast this)
    α (fun j x => by
      simp only [α]; unfold mean
      exact mul_nonneg (by positivity) (sum_nonneg fun y _ => fib_nonneg col j x y))
    (fun x => (sum_mean_fib col x).le)
  simp only [α, sum_mean_fib, sub_self, sum_const_zero, mul_zero, sub_zero] at hmono
  set H := U.filter (fun x => ∃ j, 23 / 24 < mean (fib col j x))
  -- the fibre sum
  have hf : ∑ x ∈ U, f x ≥ ((U.card : ℝ) - H.card) * cW - H.card * e6 N := by
    rw [← sum_filter_add_sum_filter_not U (fun x => ∃ j, 23 / 24 < mean (fib col j x))]
    have h1 : ∑ x ∈ H, f x ≥ ∑ x ∈ H, -e6 N := sum_le_sum fun x hx => by
      have := fibre_bound col hN6 he hv x
      rwa [ite_eq_left (mem_filter.mp hx).2] at this
    have h2 : ∑ x ∈ U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (fib col j x)), f x ≥
        ∑ x ∈ U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (fib col j x)), cW :=
      sum_le_sum fun x hx => by
        have := fibre_bound col hN6 he hv x
        rwa [ite_eq_right (mem_filter.mp hx).2] at this
    rw [sum_const, nsmul_eq_mul] at h1 h2
    have hcard := card_filter_add_card_filter_not
      (s := U) (fun x => ∃ j, 23 / 24 < mean (fib col j x))
    have : ((U.filter (fun x => ¬ ∃ j, 23 / 24 < mean (fib col j x))).card : ℝ) =
        U.card - H.card := by
      rw [← hcard]; push_cast; ring
    rw [this] at h2
    linarith
  -- numerics
  have hpp2 : S.pp / 2 ≤ U.card / r := by
    have := S.pp_div_le (by rw [hk]; norm_num); rw [hk, Nat.cast_ofNat] at this; exact this
  have hUr : (U.card : ℝ) ≤ r := by
    show (U.card : ℝ) ≤ (Fintype.card R : ℝ); exact_mod_cast card_le_univ U
  have hHU : (H.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hH0 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  have he6 := e6_nonneg (N := N)
  have hcW : cW = 1 / 4000 := rfl
  set h := (H.card : ℝ) / U.card
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 := by rw [div_le_one hu]; exact hHU
  -- (1/r) ∑ f ≥ (pp/2)(1-h)cW - e6
  have hfr : (U.card - H.card) * cW / r ≥ S.pp / 2 * (1 - h) * cW := by
    have : (U.card - H.card) * cW / r = U.card / r * (1 - h) * cW := by
      simp only [h]; field_simp
    rw [this]
    have : 0 ≤ (1 - h) * cW := mul_nonneg (by linarith) (by rw [hcW]; norm_num)
    nlinarith
  have hHr : H.card * e6 N / r ≤ e6 N := by
    rw [div_le_iff₀ hr]; nlinarith
  have hgain : S.pp * cW / 2 ≤ S.pp / 32 * h + S.pp / 2 * (1 - h) * cW := by
    rw [hcW]; nlinarith
  -- combine
  have hmain : K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (fib col j x) *
      mean (fib col j y) - K * η + K / r * ∑ x ∈ U, f x) =
      (∑ x, ∑ y, rho S.w S.B x y * ∑ j, mean (fib col j x) * mean (fib col j y)) - η +
        (∑ x ∈ U, f x) / r := by
    field_simp
  have hfin : 1 / 3 + S.pp * cW / 2 - η - e6 N ≤ K⁻¹ * (K * ∑ x, ∑ y, rho S.w S.B x y *
      ∑ j, mean (fib col j x) * mean (fib col j y) - K * η + K / r * ∑ x ∈ U, f x) := by
    rw [hmain]
    have : (∑ x ∈ U, f x) / r ≥ ((U.card : ℝ) - H.card) * cW / r - H.card * e6 N / r := by
      rw [ge_iff_le, ← sub_div]; exact div_le_div_of_nonneg_right hf hr.le
    linarith
  calc _ ≤ _ := hfin
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hK.le)
      linarith

end core

end RamseyGoldbach.Box
