module

public import RamseyGoldbach.TheoremW

@[expose] public section

/-!
# Green–Ruzsa, Prop. 6.1 (named hypothesis) and a dense lower bound for `P`

**The hypothesis `GreenRuzsa61`.** B. Green and I. Z. Ruzsa, *Sum-free sets in abelian groups*,
Israel J. Math. 147 (2005), 157–188, Proposition 6.1 (Kneser–Pollard type theorem; also quoted as
Theorem D in D. Grynkiewicz, arXiv:0803.2601). For a finite abelian group `G`, finite nonempty
`A, B ⊆ G`, `D` the size of the largest proper subgroup of `G`, and `1 ≤ t ≤ min(|A|, |B|)`:
`∑_{i=1}^{t} |A +_i B| ≥ t · min(|G|, |A| + |B| − D − t)`,
where `A +_i B` is the set of `z` with at least `i` representations `z = a + b`, `(a, b) ∈ A × B`.
It is a published theorem that is not yet in Lean; it is an explicit hypothesis here, never an axiom.

**Consequence (`chainP_ge`).** For `G = ZMod N` whose prime factors all exceed `L`, a set `C` of
density `μ`, and `1/L ≤ θ ≤ μ`, the reflection quantity of Theorem W,
`P = Pr(c₁, c₁+t, c₄+t ∈ C, c₄ ∉ C)`, satisfies
`P ≥ μ (θ − 1/L) min(1 − μ, μ − 1/L − θ)`
(at `θ ≈ μ/2` about `μ³/4`; the Fourier bound `kneser_three` gives `μ(1-μ)(μ² - ((24μ+1)/28)²)`,
which vanishes at `μ = 1/4`). Proof: for each `y ∈ C`, the pairs `(c₁, c₃) ∈ C²` with
`c₁ + c₃ ∉ C + y` number at least `∑_z min(r(z), T) − T|C|` (`r` the representation function of
`C + C`), and `∑_z min(r(z), T) = ∑_{i ≤ T} |C +_i C|` is bounded below by Green–Ruzsa with
`T = ⌊θN⌋`; the largest proper subgroup of `ZMod N` has at most `N/(L+1)` elements.
-/

namespace RamseyGoldbach

open Finset

/-- The size of the largest proper subgroup of `G` (`0` if `G` is trivial). -/
noncomputable def maxProperCard (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {n : ℕ | ∃ H : AddSubgroup G, H ≠ ⊤ ∧ Nat.card H = n}

/-- The number of representations `z = a + b` with `(a, b) ∈ A × B`. -/
def repCount {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (z : G) : ℕ :=
  #{p ∈ A ×ˢ B | p.1 + p.2 = z}

/-- **Green–Ruzsa, Prop. 6.1** (named hypothesis; see the module docstring). For every finite
abelian group `G`, finite `A, B ⊆ G` and `1 ≤ t ≤ min(|A|, |B|)`:
`∑_{i=1}^{t} |A +_i B| ≥ t · min(|G|, |A| + |B| − D − t)`, `D` the largest proper subgroup size. -/
def GreenRuzsa61 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A B : Finset G) (t : ℕ),
    1 ≤ t → t ≤ A.card → t ≤ B.card →
      (t : ℤ) * min (Fintype.card G : ℤ) ((A.card : ℤ) + B.card - maxProperCard G - t) ≤
        ∑ i ∈ Icc 1 t, (#{z | i ≤ repCount A B z} : ℤ)

/-- `∑_z min(r z, T) = ∑_{i=1}^{T} #{z : i ≤ r z}`. -/
theorem sum_min_eq_sum_levels {G : Type*} [Fintype G] (r : G → ℕ) (T : ℕ) :
    ∑ z, min (r z) T = ∑ i ∈ Icc 1 T, #{z | i ≤ r z} := by
  classical
  have h1 : ∀ z, min (r z) T = ∑ i ∈ Icc 1 T, if i ≤ r z then 1 else 0 := by
    intro z
    rw [← card_filter]
    have : (Icc 1 T).filter (· ≤ r z) = Icc 1 (min (r z) T) := by
      ext i; simp only [mem_filter, mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [card_filter]

/-- In `ZMod N` with every prime factor `> L`, a proper subgroup has at most `N/(L+1)` elements. -/
theorem card_proper_le {N L : ℕ} [NeZero N] (hP : ∀ p ∈ N.primeFactors, L < p)
    (H : AddSubgroup (ZMod N)) (hH : H ≠ ⊤) : (L + 1) * Nat.card H ≤ N := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hdvd : Nat.card H ∣ N := by
    have := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_zmod] at this
  obtain ⟨k, hk⟩ := hdvd
  have hne : Nat.card H ≠ N := by
    intro h
    apply hH
    rw [← AddSubgroup.card_eq_iff_eq_top, Nat.card_zmod]; exact h
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hN0 hk
  have hk1 : k ≠ 1 := by rintro rfl; simp at hk; exact hne hk.symm
  have hp := Nat.exists_prime_and_dvd hk1
  obtain ⟨p, hp, hpk⟩ := hp
  have hpN : p ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hk ▸ dvd_mul_of_dvd_right hpk _, hN0⟩
  have hLp := hP p hpN
  have hpk' : p ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hpk
  calc (L + 1) * Nat.card H ≤ k * Nat.card H := Nat.mul_le_mul_right _ (by omega)
    _ = N := by rw [mul_comm]; exact hk.symm

theorem maxProperCard_le {N L : ℕ} [NeZero N] (hP : ∀ p ∈ N.primeFactors, L < p) :
    (L + 1) * maxProperCard (ZMod N) ≤ N := by
  have h : maxProperCard (ZMod N) ≤ N / (L + 1) := by
    apply csSup_le'
    rintro n ⟨H, hH, rfl⟩
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact card_proper_le hP H hH
  calc (L + 1) * maxProperCard (ZMod N) ≤ (L + 1) * (N / (L + 1)) := Nat.mul_le_mul_left _ h
    _ ≤ N := Nat.mul_div_le N (L + 1)

section chain

variable {N : ℕ} [NeZero N]

open Sparse

/-- The triple sum of the reflection chain, regrouped by the middle point. -/
theorem sum_chainW_eq (f : ZMod N → ℝ) :
    ∑ c₁, ∑ t, ∑ c₄, chainW f (fun z => 1 - f z) c₁ t c₄ =
      ∑ y, f y * ∑ z, (1 - f (z - y)) * sconv f f z := by
  unfold chainW
  have step : ∀ c₁ : ZMod N, ∑ t, ∑ c₄, f c₁ * f (c₁ + t) * f (c₄ + t) * (1 - f c₄) =
      ∑ y, ∑ w, f c₁ * f y * f w * (1 - f (c₁ + w - y)) := by
    intro c₁
    rw [← Equiv.sum_comp (Equiv.subRight c₁)]
    refine sum_congr rfl fun y _ => ?_
    rw [← Equiv.sum_comp (Equiv.subRight (y - c₁))]
    refine sum_congr rfl fun w _ => ?_
    simp only [Equiv.subRight_apply]
    rw [show c₁ + (y - c₁) = y by ring, show w - (y - c₁) + (y - c₁) = w by ring,
      show c₁ + w - y = w - (y - c₁) by ring]
  simp_rw [step]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have := sum_pair_conv f f (fun z => 1 - f (z - y))
  beta_reduce at this
  rw [← this, mul_sum]
  refine sum_congr rfl fun c₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => by ring

/-- For an indicator, `sconv` is the representation count. -/
theorem sconv_ind (C : Finset (ZMod N)) (f : ZMod N → ℝ) (hf : ∀ z, f z = if z ∈ C then 1 else 0)
    (z : ZMod N) : sconv f f z = (repCount C C z : ℝ) := by
  classical
  unfold sconv repCount
  have e1 : ∑ x, f x * f (z - x) = ((C.filter fun x => z - x ∈ C).card : ℝ) := by
    simp_rw [hf, ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, sum_boole, Nat.cast_inj]
  rw [e1, Nat.cast_inj]
  refine card_nbij' (fun x => (x, z - x)) (fun p => p.1) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hx ⊢
    exact ⟨⟨hx.1, hx.2⟩, by ring⟩
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hp ⊢
    refine ⟨hp.1.1, ?_⟩
    rw [← hp.2, add_sub_cancel_left]; exact hp.1.2
  · intro x _; rfl
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hp
    ext
    · rfl
    · simp only; rw [← hp.2, add_sub_cancel_left]

/-- **The Green–Ruzsa lower bound for `P`.** -/
theorem chainP_ge (hGR : GreenRuzsa61) {L : ℕ} (hL : 1 ≤ L) (hP : ∀ p ∈ N.primeFactors, L < p)
    (hN2 : 2 ≤ N) (C : Finset (ZMod N)) (f : ZMod N → ℝ)
    (hf : ∀ z, f z = if z ∈ C then 1 else 0) {θ : ℝ} (hθ1 : 1 / (L : ℝ) ≤ θ)
    (hθμ : θ ≤ (C.card : ℝ) / N) :
    (C.card : ℝ) / N * (θ - 1 / L) * min (1 - (C.card : ℝ) / N) ((C.card : ℝ) / N - 1 / L - θ) ≤
      mean3 (chainW f (fun z => 1 - f z)) := by
  classical
  set k := C.card
  set μ := (k : ℝ) / N
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hf0 : ∀ z, 0 ≤ f z := fun z => by rw [hf]; split_ifs <;> norm_num
  have hf1 : ∀ z, f z ≤ 1 := fun z => by rw [hf]; split_ifs <;> norm_num
  have hP0 : 0 ≤ mean3 (chainW f (fun z => 1 - f z)) := by
    unfold mean3 chainW
    refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (hf0 _) (hf0 _)) (hf0 _))
      (sub_nonneg.mpr (hf1 _))
  set X := min (1 - μ) (μ - 1 / L - θ)
  by_cases hX : X < 0
  · have : μ * (θ - 1 / L) * X ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by positivity) (by linarith)) hX.le
    linarith
  push Not at hX
  -- `N > L`
  have hNL : L < N := by
    have hN1 : N ≠ 1 := by omega
    obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd hN1
    have := hP p (Nat.mem_primeFactors.mpr ⟨hp, hpN, NeZero.ne N⟩)
    have := Nat.le_of_dvd (by omega) hpN
    omega
  have hNLr : (L : ℝ) + 1 ≤ N := by exact_mod_cast hNL
  -- `T = ⌊θN⌋`
  set T := ⌊θ * N⌋₊
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ1
  have hTle : (T : ℝ) ≤ θ * N := Nat.floor_le (by positivity)
  have hTgt : θ * N - 1 < T := by have := Nat.lt_floor_add_one (θ * N); linarith
  have hT1 : 1 ≤ T := by
    rw [Nat.one_le_floor_iff]
    calc (1 : ℝ) ≤ 1 / L * N := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]; linarith
      _ ≤ θ * N := mul_le_mul_of_nonneg_right hθ1 hNr.le
  have hTk : T ≤ k := by
    have : (T : ℝ) ≤ k := by
      calc (T : ℝ) ≤ θ * N := hTle
        _ ≤ μ * N := mul_le_mul_of_nonneg_right hθμ hNr.le
        _ = k := by simp only [μ]; field_simp
    exact_mod_cast this
  -- Green–Ruzsa
  have hgr := hGR (ZMod N) C C T hT1 hTk hTk
  have hlev := sum_min_eq_sum_levels (repCount C C) T
  have hgr' : (T : ℝ) * min (N : ℝ) (2 * k - maxProperCard (ZMod N) - T) ≤
      ∑ z, (min (repCount C C z) T : ℝ) := by
    have h1 : ((∑ z, min (repCount C C z) T : ℕ) : ℤ) =
        ∑ i ∈ Icc 1 T, (#{z | i ≤ repCount C C z} : ℤ) := by
      rw [hlev]; push_cast; rfl
    rw [← h1, ZMod.card] at hgr
    have h2 : ((T : ℤ) * min (N : ℤ) ((k : ℤ) + k - maxProperCard (ZMod N) - T) : ℝ) ≤
        ((∑ z, min (repCount C C z) T : ℕ) : ℤ) := by exact_mod_cast hgr
    push_cast at h2
    rw [show (2 : ℝ) * k = k + k by ring]
    exact h2
  -- the count for one `y`
  set M := ∑ z, (min (repCount C C z) T : ℝ)
  have hy : ∀ y, M - T * k ≤ ∑ z, (1 - f (z - y)) * sconv f f z := by
    intro y
    have hfsum : ∑ z, f (z - y) = k := by
      have e := Equiv.sum_comp (Equiv.subRight y) f
      simp only [Equiv.subRight_apply] at e
      rw [e]
      simp_rw [hf]; rw [sum_ite_mem, univ_inter, sum_const, nsmul_one]
    have hpt : ∀ z, (min (repCount C C z) T : ℝ) - T * f (z - y) ≤
        (1 - f (z - y)) * sconv f f z := by
      intro z
      rw [sconv_ind C f hf]
      have hm1 : (min (repCount C C z) T : ℝ) ≤ repCount C C z := by exact_mod_cast min_le_left _ _
      have hm2 : (min (repCount C C z) T : ℝ) ≤ T := by exact_mod_cast min_le_right _ _
      rcases (by rw [hf]; split_ifs <;> simp : f (z - y) = 0 ∨ f (z - y) = 1) with h | h
      · rw [h]; linarith
      · rw [h]; have : (0 : ℝ) ≤ min (repCount C C z) T := by positivity
        linarith
    have := sum_le_sum fun z (_ : z ∈ univ) => hpt z
    rw [sum_sub_distrib, ← mul_sum, hfsum] at this
    exact this
  have hsumf : ∑ y, f y = k := by simp_rw [hf]; rw [sum_ite_mem, univ_inter, sum_const, nsmul_one]
  have htot : (k : ℝ) * (M - T * k) ≤ ∑ y, f y * ∑ z, (1 - f (z - y)) * sconv f f z := by
    calc (k : ℝ) * (M - T * k) = ∑ y, f y * (M - T * k) := by rw [← sum_mul, hsumf]
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hy y) (hf0 y)
  rw [← sum_chainW_eq] at htot
  have hmean : mean3 (chainW f (fun z => 1 - f z)) =
      ((N : ℝ) ^ 3)⁻¹ * ∑ c₁, ∑ t, ∑ c₄, chainW f (fun z => 1 - f z) c₁ t c₄ := rfl
  -- normalise
  set D := (maxProperCard (ZMod N) : ℝ)
  have hD : (L + 1 : ℝ) * D ≤ N := by
    have h := maxProperCard_le hP (L := L)
    have h' : ((L + 1 : ℕ) : ℝ) * D ≤ N := by simp only [D]; exact_mod_cast h
    push_cast at h'; exact h'
  have hD0 : 0 ≤ D := by positivity
  have hDN : D / N ≤ 1 / L := by
    rw [div_le_div_iff₀ hNr (by linarith)]; nlinarith
  set s := (T : ℝ) / N
  have hs1 : s ≤ θ := by simp only [s]; rw [div_le_iff₀ hNr]; linarith
  have hs2 : θ - 1 / L ≤ s := by
    simp only [s]
    have : 1 / (N : ℝ) ≤ 1 / L := one_div_le_one_div_of_le (by linarith) (by linarith)
    have : θ - 1 / N ≤ (T : ℝ) / N := by
      have e : θ - 1 / N = (θ * N - 1) / N := by field_simp
      rw [e]; exact div_le_div_of_nonneg_right hTgt.le hNr.le
    linarith
  have hmin : min (N : ℝ) (2 * k - D - T) = N * min 1 (2 * μ - D / N - s) := by
    rw [mul_min_of_nonneg _ _ hNr.le]
    congr 1
    · ring
    · simp only [μ, s]; field_simp
  have hk : (k : ℝ) = N * μ := by simp only [μ]; field_simp
  have hT : (T : ℝ) = N * s := by simp only [s]; field_simp
  -- `N³ P ≥ k (T N min(1, 2μ - d - s) - T k)`
  have hN3 : (N : ℝ) ^ 3 * (μ * s * (min 1 (2 * μ - D / N - s) - μ)) ≤
      ∑ c₁, ∑ t, ∑ c₄, chainW f (fun z => 1 - f z) c₁ t c₄ := by
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have := mul_le_mul_of_nonneg_left hgr' hk0
    rw [hmin, hk, hT] at this
    rw [hk, hT] at htot
    nlinarith
  have hPs : μ * s * (min 1 (2 * μ - D / N - s) - μ) ≤ mean3 (chainW f (fun z => 1 - f z)) := by
    rw [hmean, le_inv_mul_iff₀ (by positivity)]; exact hN3
  -- compare with the stated bound
  have hmin2 : X ≤ min 1 (2 * μ - D / N - s) - μ := by
    have : min 1 (2 * μ - D / N - s) - μ = min (1 - μ) (μ - D / N - s) := by
      rw [← min_sub_sub_right]; ring_nf
    rw [this]
    exact min_le_min le_rfl (by linarith)
  have hμ0 : 0 ≤ μ := by positivity
  have hs0 : 0 ≤ θ - 1 / L := by linarith
  calc μ * (θ - 1 / L) * X ≤ μ * s * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hμ0) hX
    _ ≤ μ * s * (min 1 (2 * μ - D / N - s) - μ) :=
        mul_le_mul_of_nonneg_left hmin2 (mul_nonneg hμ0 (by linarith))
    _ ≤ _ := hPs

end chain

end RamseyGoldbach
