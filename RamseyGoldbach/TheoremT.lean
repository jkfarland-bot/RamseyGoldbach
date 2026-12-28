module

public import RamseyGoldbach.Assembly
public import RamseyGoldbach.Statements
public import RamseyGoldbach.PiBound

@[expose] public section

/-!
# Theorem T (`NOTE_THETA3_v1_1` §3.5)

`theoremT_of_PiL`: if `Π(L₁) ≥ 5·10⁻⁹`, then every 3-colouring of the units mod `M`, `4 ∣ M`,
covers at least `(1/3 + γ)|E_M|` even classes, `γ = (9/20)Π(L₁)c'` (`TheoremT gammaR`).

The proof splits `M = W·Q` into its `L₁`-smooth part `W` (with `4 ∣ W`) and a cofactor `Q`
whose prime factors exceed `L₁`, takes the box system of Lemma M on `ZMod W`, and applies the
box-level assembly `Box.core` on `ZMod W × ZMod Q` through the Chinese remainder theorem.
The smallness hypotheses of Theorem W and the errors `η^{1/2}`, `e₆` are bounded by
`s3Bound L₁ ≤ 3·10⁻³³`. The lower bound `Π(L₁) ≥ 5·10⁻⁹` is `PiL_L1_ge` (`PiBound.lean`, Chebyshev's argument);
`theoremT : TheoremT gammaR` is unconditional, and `theoremT_note : TheoremT gammaNote` follows.
-/

namespace RamseyGoldbach

open Finset Box Sparse

/-! ## Numerics -/

theorem exp_le_one_add_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h := Real.add_one_le_exp (-x)
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hx := Real.exp_pos x
  have hpos : 0 < 1 - x := by linarith
  have h2 : Real.exp x * (1 - x) ≤ 1 := by nlinarith
  have h3 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith

theorem s3Bound_L1 : s3Bound L1 ≤ 3 / 10 ^ 33 := by
  norm_num [s3Bound, L1]

theorem sqrt_le_of_le_sq {x b : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : Real.sqrt x ≤ b := by
  rw [show b = Real.sqrt (b ^ 2) from (Real.sqrt_sq hb).symm]
  exact Real.sqrt_le_sqrt h

section small

variable {N : ℕ} [NeZero N] (hP : ∀ p ∈ N.primeFactors, L1 < p)
include hP

theorem er_sub_one_le : energyRatio N - 1 ≤ 6 / 10 ^ 33 := by
  have h := energyRatio_le_exp_s3Bound (L := L1) (by norm_num [L1]) (NeZero.ne N) hP
  have hs := s3Bound_L1
  have hs0 : 0 ≤ s3Bound L1 := by unfold s3Bound; positivity
  have := exp_le_one_add_two_mul hs0 (by linarith)
  linarith

theorem er_mul_le : energyRatio N * (energyRatio N - 1) ≤ 1 / 10 ^ 32 := by
  have h1 := er_sub_one_le hP
  have h0 := energyRatio_ge_one (N := N)
  nlinarith

theorem small_he :
    Real.sqrt (Real.sqrt (energyRatio N * (energyRatio N - 1))) ≤ 1 / 1000000 := by
  apply sqrt_le_of_le_sq (by norm_num)
  apply sqrt_le_of_le_sq (by norm_num)
  have := er_mul_le hP
  linarith

theorem small_hv (a : ZMod N → ℝ) (h0 : ∀ x, 0 ≤ a x) (h1 : ∀ x, a x ≤ nu N x) :
    Real.sqrt (mean3 (fun c₁ t c₄ => triS a c₁ t c₄ ^ 2) - mean a ^ 2) ≤ 5 / 1000000 := by
  have hV := lemmaV_explicit (L := L1) (by norm_num [L1]) hP h0 h1
  have hs := s3Bound_L1
  have hs0 : 0 ≤ s3Bound L1 := by unfold s3Bound; positivity
  have hm0 : 0 ≤ mean a := by
    unfold mean; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => h0 x)
  have hm1 : mean a ≤ 1 := by
    have : mean a ≤ mean (nu N) := by
      unfold mean
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h1 x) (by positivity)
    rwa [mean_nu] at this
  have e4 := exp_le_one_add_two_mul (x := 4 * s3Bound L1) (by positivity) (by linarith)
  have e1 := exp_le_one_add_two_mul hs0 (by linarith)
  have e26 := exp_le_one_add_two_mul (x := 26 * s3Bound L1) (by positivity) (by linarith)
  have hsq : Real.sqrt (Real.exp (s3Bound L1) * (Real.exp (26 * s3Bound L1) - 1)) ≤
      1 / 10 ^ 15 := by
    apply sqrt_le_of_le_sq (by norm_num)
    have : 0 ≤ Real.exp (26 * s3Bound L1) - 1 := by
      have := Real.add_one_le_exp (26 * s3Bound L1); nlinarith
    calc _ ≤ (1 + 2 * s3Bound L1) * (2 * (26 * s3Bound L1)) := by
          apply mul_le_mul e1 (by linarith) this (by positivity)
      _ ≤ _ := by nlinarith
  have hfirst : mean a ^ 2 * (Real.exp (4 * s3Bound L1) - 1) ≤ 1 / 10 ^ 20 := by
    have : mean a ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ Real.exp (4 * s3Bound L1) - 1 := by
      have := Real.add_one_le_exp (4 * s3Bound L1); nlinarith
    nlinarith
  apply sqrt_le_of_le_sq (by norm_num)
  linarith

theorem small_err :
    Real.sqrt (energyRatio N - 1) + e6 N ≤ 1 / 10 ^ 14 := by
  have h1 := er_sub_one_le hP
  have h2 := er_mul_le hP
  have h0 := energyRatio_ge_one (N := N)
  have s1 : Real.sqrt (energyRatio N - 1) ≤ 1 / 10 ^ 16 :=
    sqrt_le_of_le_sq (by norm_num) (by linarith)
  have s2 : Real.sqrt (energyRatio N * (energyRatio N - 1)) ≤ 1 / 10 ^ 16 :=
    sqrt_le_of_le_sq (by norm_num) (by linarith)
  unfold e6
  linarith

end small

/-! ## The product over the odd primes of `W` -/

theorem PiL_le_pp {W : ℕ} (hW : ∀ p ∈ W.primeFactors, p ≤ L1) :
    PiL L1 ≤ ∏ l ∈ W.primeFactors.erase 2, (1 - 2 / (l : ℝ)) := by
  unfold PiL
  have hsub : W.primeFactors.erase 2 ⊆ (Icc 3 L1).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp2, hpW⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpW
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by have := hpr.two_le; omega, hW p hpW⟩, hpr⟩
  have hfac : ∀ l ∈ (Icc 3 L1).filter Nat.Prime, 0 ≤ 1 - 2 / (l : ℝ) ∧ 1 - 2 / (l : ℝ) ≤ 1 := by
    intro l hl
    simp only [mem_filter, mem_Icc] at hl
    have : (3 : ℝ) ≤ l := by exact_mod_cast hl.1.1
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have : 0 ≤ 2 / (l : ℝ) := by positivity
      linarith
  rw [← prod_sdiff hsub]
  have hA : 0 ≤ ∏ l ∈ W.primeFactors.erase 2, (1 - 2 / (l : ℝ)) :=
    prod_nonneg fun l hl => (hfac l (hsub hl)).1
  have hB : ∏ l ∈ (Icc 3 L1).filter Nat.Prime \ W.primeFactors.erase 2, (1 - 2 / (l : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun l hl => (hfac l (sdiff_subset hl)).1) (fun l hl => (hfac l (sdiff_subset hl)).2)
  nlinarith

/-! ## Smooth part -/

theorem smooth_split {M : ℕ} (hM : M ≠ 0) (L : ℕ) :
    ∃ W Q : ℕ, W * Q = M ∧ W.Coprime Q ∧ (∀ p ∈ W.primeFactors, p ≤ L) ∧
      (∀ p ∈ Q.primeFactors, L < p) := by
  set P := M.primeFactors
  set f : ℕ → ℕ := fun p => p ^ M.factorization p
  refine ⟨∏ p ∈ P.filter (· ≤ L), f p, ∏ p ∈ P.filter (fun p => ¬ p ≤ L), f p, ?_, ?_, ?_, ?_⟩
  · rw [prod_filter_mul_prod_filter_not]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hM]
    rfl
  · apply Nat.Coprime.prod_left; intro p hp
    apply Nat.Coprime.prod_right; intro q hq
    obtain ⟨hpP, hpL⟩ := mem_filter.mp hp
    obtain ⟨hqP, hqL⟩ := mem_filter.mp hq
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpP)
      (Nat.prime_of_mem_primeFactors hqP)).mpr (by rintro rfl; exact hqL hpL)
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hdvd
    obtain ⟨hqP, hqL⟩ := mem_filter.mp hq
    have := (Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors hqP)).mp
      (hpr.dvd_of_dvd_pow hpq)
    rw [this]; exact hqL
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hdvd
    obtain ⟨hqP, hqL⟩ := mem_filter.mp hq
    have := (Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors hqP)).mp
      (hpr.dvd_of_dvd_pow hpq)
    rw [this]; omega

/-! ## Even classes -/

theorem even_val_iff {M : ℕ} [NeZero M] (h2 : 2 ∣ M) (c : ZMod M) :
    Even c.val ↔ c ∈ evensF (ZMod M) := by
  rw [mem_evensF]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : ZMod M), ?_⟩
    rw [← two_mul] at hk
    have : ((c.val : ℕ) : ZMod M) = c := ZMod.natCast_zmod_val c
    rw [← this, hk]; push_cast; ring
  · rintro ⟨r, rfl⟩
    have e : (2 * r : ZMod M) = ((2 * r.val : ℕ) : ZMod M) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [e, ZMod.val_natCast, Nat.even_iff, Nat.mod_mod_of_dvd _ h2]
    omega

theorem evensF_odd' {Q : ℕ} [NeZero Q] (hQ : Nat.Coprime 2 Q) : evensF (ZMod Q) = univ := by
  ext c
  simp only [mem_evensF, mem_univ, iff_true]
  set u := ZMod.unitOfCoprime 2 hQ
  refine ⟨↑u⁻¹ * c, ?_⟩
  have : ((u : ZMod Q)) = 2 := by simp [u]
  rw [← this, ← mul_assoc, Units.mul_inv, one_mul]

/-! ## Theorem T -/

/-- **Theorem T from the box-level assembly.** For `M = W·Q` with `4 ∣ W`, the primes of `W`
at most `L₁` and those of `Q` above `L₁`, every 3-colouring of the units mod `M` covers at
least `(1/3 + Π(L₁)c'/2 - 10⁻²¹)|E_M|` even classes. -/
theorem theoremT_split {M W Q : ℕ} [NeZero M] (hWQ : W * Q = M) (hcop : W.Coprime Q)
    (h4 : 4 ∣ W) (hWp : ∀ p ∈ W.primeFactors, p ≤ L1) (hQp : ∀ p ∈ Q.primeFactors, L1 < p)
    (g : (ZMod M)ˣ → Fin 3) :
    (1 / 3 + PiL L1 * cPrime / 2 - 1 / 10 ^ 14) * ((evenClasses M).card : ℝ) ≤ coverCount g := by
  classical
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne M hWQ.symm
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne M hWQ.symm
  have : NeZero W := ⟨hW0⟩
  have : NeZero Q := ⟨hQ0⟩
  -- `Q` is prime to 6
  have hL1 : (3 : ℕ) ≤ L1 := by norm_num [L1]
  have h2Q : ¬ 2 ∣ Q := fun h => by
    have := hQp 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hQ0⟩); omega
  have h3Q : ¬ 3 ∣ Q := fun h => by
    have := hQp 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, hQ0⟩); omega
  have hc2 : Nat.Coprime 2 Q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2Q
  have hc3 : Nat.Coprime 3 Q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3Q
  have hQ6 : Q.Coprime 6 := (Nat.coprime_mul_iff_left.mpr ⟨hc2, hc3⟩ : Nat.Coprime (2 * 3) Q).symm
  have h2M : 2 ∣ M := hWQ ▸ dvd_mul_of_dvd_left (dvd_trans (by norm_num) h4) Q
  -- the box system and the CRT
  obtain ⟨S, hk, hpp⟩ := lemmaM W h4
  have hppL : PiL L1 ≤ S.pp := hpp ▸ PiL_le_pp hWp
  have hPiL0 : 0 ≤ PiL L1 := by
    unfold PiL
    refine prod_nonneg fun l hl => ?_
    simp only [mem_filter, mem_Icc] at hl
    have : (3 : ℝ) ≤ l := by exact_mod_cast hl.1.1
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have e : ZMod M ≃+* ZMod W × ZMod Q :=
    (ZMod.ringEquivCongr hWQ.symm).trans (ZMod.chineseRemainder hcop)
  obtain ⟨col, hcol⟩ : ∃ col : ZMod W → ZMod Q → Fin 3,
      ∀ b x (h : IsUnit (e.symm (b, x))), col b x = g h.unit :=
    ⟨fun b x => if h : IsUnit (e.symm (b, x)) then g h.unit else 0,
      fun b x h => by simp only [dite_eq_left h]⟩
  have hcore := core S hk (le_trans hPiL0 hppL) col hQ6 (small_he hQp) (small_hv hQp)
  have herr := small_err hQp (N := Q)
  -- the even classes
  have hE : ∀ c : ZMod M, c ∈ evenClasses M ↔ (e c).1 ∈ evensF (ZMod W) := fun c => by
    have : c ∈ evenClasses M ↔ Even c.val := by simp [evenClasses]
    rw [this, even_val_iff h2M, mem_evensF_map e, evensF_prod, mem_product, evensF_odd' hc2]
    simp
  have hcardE : ((evenClasses M).card : ℝ) = (evensF (ZMod W)).card * Q := by
    have : evenClasses M = evensF (ZMod M) := by
      ext c; rw [← even_val_iff h2M]; simp [evenClasses]
    rw [this, card_evensF_map e, evensF_prod, card_product, evensF_odd' hc2, card_univ,
      ZMod.card]
    push_cast; ring
  -- covered pairs give covered classes
  have hcov : ∑ c ∈ evensF (ZMod W), ((covSet col c).card : ℝ) ≤ coverCount g := by
    have hsum : ∑ c ∈ evensF (ZMod W), (covSet col c).card =
        ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q))).filter
          (fun p => CovR col p.1 p.2)).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun c _ => ?_
      rw [covSet, card_filter]
    have hle : ((evensF (ZMod W) ×ˢ (univ : Finset (ZMod Q))).filter
        (fun p => CovR col p.1 p.2)).card ≤ coverCount g := by
      unfold coverCount
      refine card_le_card_of_injOn (fun p => e.symm p) ?_ ?_
      · intro p hp
        simp only [coe_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq] at hp
        obtain ⟨hp1, b, x, hb, hb', hx, hx', hcol'⟩ := hp
        simp only [coe_filter, Set.mem_ofPred_eq]
        refine ⟨(hE _).mpr (by simpa using hp1), ?_⟩
        have hu : IsUnit (e.symm (b, x)) := (Prod.isUnit_iff.mpr ⟨hb, hx⟩).map e.symm
        have hv : IsUnit (e.symm (p.1 - b, p.2 - x)) :=
          (Prod.isUnit_iff.mpr ⟨hb', hx'⟩).map e.symm
        refine ⟨hu.unit, hv.unit, ?_, ?_⟩
        · simp only [IsUnit.unit_spec]
          rw [← map_add, Prod.mk_add_mk, add_sub_cancel, add_sub_cancel]
        · rw [← hcol b x hu, ← hcol _ _ hv, hcol']
      · intro p _ q _ h
        exact e.symm.injective h
    rw [← Nat.cast_sum, hsum]
    exact_mod_cast hle
  -- conclude
  have hK : (0 : ℝ) < (evensF (ZMod W)).card := by
    exact_mod_cast card_pos.mpr ⟨2 * 1, (mem_evensF _).mpr ⟨1, rfl⟩⟩
  have hQr : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ0
  have hcW : cW = cPrime := by unfold cW cPrime; norm_num
  rw [hcardE]
  have hsumdiv : ((evensF (ZMod W)).card : ℝ)⁻¹ * ∑ c ∈ evensF (ZMod W),
      ((covSet col c).card : ℝ) / Q =
      (∑ c ∈ evensF (ZMod W), ((covSet col c).card : ℝ)) / ((evensF (ZMod W)).card * Q) := by
    rw [← sum_div]; field_simp
  rw [hsumdiv, le_div_iff₀ (by positivity)] at hcore
  have hgain : 1 / 3 + PiL L1 * cPrime / 2 - 1 / 10 ^ 14 ≤
      1 / 3 + S.pp * cW / 2 - Real.sqrt (energyRatio Q - 1) - e6 Q := by
    rw [hcW]
    have : PiL L1 * cPrime ≤ S.pp * cPrime :=
      mul_le_mul_of_nonneg_right hppL (by unfold cPrime; norm_num)
    linarith
  calc _ ≤ (1 / 3 + S.pp * cW / 2 - Real.sqrt (energyRatio Q - 1) - e6 Q) *
        ((evensF (ZMod W)).card * Q) :=
        mul_le_mul_of_nonneg_right hgain (by positivity)
    _ ≤ _ := hcore
    _ ≤ _ := hcov

/-- **Theorem T**, given the numerical bound `Π(L₁) ≥ 10⁻¹⁴`. -/
theorem theoremT_of_PiL (h : 1 / (2 * 10 ^ 8) ≤ PiL L1) : TheoremT gammaR := by
  intro M hM h4 g
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hM⟩
  obtain ⟨W, Q, hWQ, hcop, hWp, hQp⟩ := smooth_split (NeZero.ne M) L1
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hWQ; exact NeZero.ne M hWQ.symm
  have h2Q : ¬ 2 ∣ Q := fun h2 => by
    have := hQp 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hQ0⟩)
    norm_num [L1] at this
  have h4W : 4 ∣ W := by
    have hc : Nat.Coprime 4 Q :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2Q)
    exact hc.dvd_of_dvd_mul_right (hWQ ▸ h4)
  have T := theoremT_split hWQ hcop h4W hWp hQp g
  have hE0 : (0 : ℝ) ≤ (evenClasses M).card := Nat.cast_nonneg _
  have hγ : 1 / 3 + gammaR ≤ 1 / 3 + PiL L1 * cPrime / 2 - 1 / 10 ^ 14 := by
    unfold gammaR cPrime
    norm_num at h ⊢
    linarith
  exact (mul_le_mul_of_nonneg_right hγ hE0).trans T

section anti

attribute [local irreducible] PiL L1

/-- **Theorem T** (`NOTE_THETA3_v1_1` §3.5), unconditionally, with the Lean gain:
`inf_{4∣M} m₃(M) ≥ 1/3 + (9/20)Π(L₁)c'`. -/
theorem theoremT : TheoremT gammaR := theoremT_of_PiL PiL_L1_ge

/-- `Π` is antitone in `L`. -/
theorem PiL_anti {L L' : ℕ} (h : L ≤ L') : PiL L' ≤ PiL L := by
  unfold PiL
  have hsub : (Icc 3 L).filter Nat.Prime ⊆ (Icc 3 L').filter Nat.Prime := by
    intro l hl; simp only [mem_filter, mem_Icc] at hl ⊢; exact ⟨⟨hl.1.1, hl.1.2.trans h⟩, hl.2⟩
  rw [← prod_sdiff hsub]
  have hfac : ∀ l ∈ (Icc 3 L').filter Nat.Prime, 0 ≤ 1 - 2 / (l : ℝ) ∧ 1 - 2 / (l : ℝ) ≤ 1 := by
    intro l hl
    simp only [mem_filter, mem_Icc] at hl
    have : (3 : ℝ) ≤ l := by exact_mod_cast hl.1.1
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have : 0 ≤ 2 / (l : ℝ) := by positivity
      linarith
  have hA : ∏ l ∈ (Icc 3 L').filter Nat.Prime \ (Icc 3 L).filter Nat.Prime, (1 - 2 / (l : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun l hl => (hfac l (sdiff_subset hl)).1) (fun l hl => (hfac l (sdiff_subset hl)).2)
  have hB : 0 ≤ ∏ l ∈ (Icc 3 L).filter Nat.Prime, (1 - 2 / (l : ℝ)) :=
    prod_nonneg fun l hl => (hfac l (hsub hl)).1
  nlinarith

/-- The note's gain is at most the Lean gain. -/
theorem gammaNote_le_gammaR : gammaNote ≤ gammaR := by
  have h1 : PiL 186000000000000000000000 ≤ PiL L1 := PiL_anti (by unfold L1; norm_num)
  have h0 : 0 ≤ PiL 186000000000000000000000 := by
    have := PiL_anti (L := 0) (L' := 186000000000000000000000) (by norm_num)
    unfold PiL at this ⊢
    exact prod_nonneg fun l hl => by
      simp only [mem_filter, mem_Icc] at hl
      have : (3 : ℝ) ≤ l := by exact_mod_cast hl.1.1
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
  unfold gammaNote gammaR cPrime
  nlinarith

/-- Theorem T with the note's gain. -/
theorem theoremT_note : TheoremT gammaNote := by
  intro M hM h4 g
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hM⟩
  have T := theoremT M hM h4 g
  have hE0 : (0 : ℝ) ≤ (evenClasses M).card := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right (by linarith [gammaNote_le_gammaR]) hE0).trans T

end anti

end RamseyGoldbach
