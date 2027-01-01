/-
Copyright (c) 2027. Released under Apache 2.0 license.
AI disclosure: written by Claude (Anthropic), Lean seat L2, round lean1 (1 Jan 2027).
-/
module

public import RamseyGoldbach.CliqueTwoPrimes

@[expose] public section

/-!
# Theorem B for `M = 4 p^e r^f` (two odd primes `p < r`, all `e, f ≥ 1`)

Source: `p1/P3/RESULT.md` §2.2 (Lemma 2) and §2.3b (PL5 for a prime power), refereed in `p1/VP/REPORT.md` §1.

`theoremB_prime_pow`: for `M = 4 p^e r^f` with `p < r` odd primes and `e, f ≥ 1`, every `4`-colouring of `U_M`
misses at most `(M/4)(1 + 1/p)` even classes, `#D(g) · 4p ≤ M (p + 1)`.

Proof: a direct version of P3 §2.3b. Write `R = r^f`, `R' = R/r`, `ZMod M ≅ (ZMod 4 × ZMod R) × ZMod p^e`, and for
the fibre over `x` put `A_x = {a : (2, a) ∈ N_x}`, `B_x = {b : (0, b) ∈ N_x}`. Over a unit `x`, `A_x ⊆ rℤ/R`.
If some unit fibre has `|N_x| = R + m > R` (take `m` maximal) and `c ∈ A_x`, then with `j = R - |B_x| ≤ R' - m`,
the `K₅` `(1,u,s), (1,c-u,s), (3,v,s), (3,c-v,s), (1,w,t)` and P3's counting (`|P(w)| ≥ 2α - R - R'`, at most `4j`
bad partners, the residue-pair argument) give, for every fibre over `y ≡ 0 mod p`,
`|N_y| ≤ max(R + 2R', R + R' + 4j) ≤ 2R - (p-1)m`; summing gives the bound.
Residue form only; nothing about `θ₄`. `8 ∣ M` and three odd primes are NOT covered.
-/

namespace RamseyGoldbach

open Finset

set_option linter.unusedSectionVars false

section Local

variable {R r : ℕ} [NeZero R] (hrR : r ∣ R)

/-- `P(w) = {u : ρ u ≠ 0, u + w ∈ X, c - u + w ∈ X}`. -/
noncomputable def pset (c w : ZMod R) (X : Finset (ZMod R)) : Finset (ZMod R) :=
  {u | ZMod.castHom hrR (ZMod r) u ≠ 0 ∧ u + w ∈ X ∧ c - u + w ∈ X}

/-- `|P(w)| ≥ 2|X| - R - R'`. -/
theorem card_pset_ge (hfib : ∀ w : ZMod R,
      #({a : ZMod R | ZMod.castHom hrR (ZMod r) a = ZMod.castHom hrR (ZMod r) w} : Finset _) = R / r)
    (c w : ZMod R) (X : Finset (ZMod R)) : 2 * #X ≤ #(pset hrR c w X) + R + R / r := by
  set ρ := ZMod.castHom hrR (ZMod r)
  set Y := X ∩ X.image (fun y => c + w + w - y) with hY
  have hI : #(X.image (fun y => c + w + w - y)) = #X := card_image_of_injective _ sub_right_injective
  have h1 := card_union_add_card_inter X (X.image (fun y => c + w + w - y))
  rw [← hY] at h1
  have h2 : #(X ∪ X.image (fun y => c + w + w - y)) ≤ R := (card_le_univ _).trans (by rw [ZMod.card])
  have h3 : #(Y.filter (fun y => ¬ ρ (y - w) ≠ 0)) ≤ R / r := by
    rw [← hfib w]
    refine card_le_card fun y hy => ?_
    obtain ⟨-, hy⟩ := mem_filter.mp hy
    simp only [ne_eq, not_not, map_sub, sub_eq_zero] at hy
    simp only [mem_filter, mem_univ, true_and]; exact hy
  have h4 := card_filter_add_card_filter_not (s := Y) (fun y => ρ (y - w) ≠ 0)
  have h5 : #(Y.filter (fun y => ρ (y - w) ≠ 0)) ≤ #(pset hrR c w X) := by
    rw [← card_image_of_injective _ (sub_left_injective (b := w))]
    refine card_le_card fun u hu => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨hyY, hyw⟩ := mem_filter.mp hy
    obtain ⟨hyX, hyI⟩ := mem_inter.mp hyY
    obtain ⟨y', hy', hyy'⟩ := mem_image.mp hyI
    simp only [pset, mem_filter, mem_univ, true_and]
    refine ⟨hyw, by rwa [sub_add_cancel], ?_⟩
    rw [show c - (y - w) + w = y' by rw [← hyy']; ring]; exact hy'
  omega

/-- At most `4 |E|` elements `v` have one of the four "cross sums" in `E`. -/
theorem card_bad_le (E : Finset (ZMod R)) (f₁ f₂ f₃ f₄ : ZMod R → ZMod R) (h₁ : Function.Injective f₁)
    (h₂ : Function.Injective f₂) (h₃ : Function.Injective f₃) (h₄ : Function.Injective f₄) :
    #({v | f₁ v ∈ E ∨ f₂ v ∈ E ∨ f₃ v ∈ E ∨ f₄ v ∈ E} : Finset (ZMod R)) ≤ 4 * #E := by
  have key : ∀ f : ZMod R → ZMod R, Function.Injective f → #({v | f v ∈ E} : Finset (ZMod R)) ≤ #E :=
    fun f hf => card_le_card_of_injOn f (fun v hv => by simpa using hv) (fun a _ b _ h => hf h)
  simp only [filter_or]
  have := key f₁ h₁; have := key f₂ h₂; have := key f₃ h₃; have := key f₄ h₄
  have u1 := card_union_le ({v | f₁ v ∈ E} : Finset (ZMod R))
    (({v | f₂ v ∈ E} : Finset (ZMod R)) ∪ (({v | f₃ v ∈ E} : Finset (ZMod R)) ∪ ({v | f₄ v ∈ E} : Finset (ZMod R))))
  have u2 := card_union_le ({v | f₂ v ∈ E} : Finset (ZMod R))
    (({v | f₃ v ∈ E} : Finset (ZMod R)) ∪ ({v | f₄ v ∈ E} : Finset (ZMod R)))
  have u3 := card_union_le ({v | f₃ v ∈ E} : Finset (ZMod R)) ({v | f₄ v ∈ E} : Finset (ZMod R))
  omega

/-- Residue-pair argument: if `P(w) = ∅` for every `w` with `ρ w ≠ 0` (and `ρ c = 0`, `R` odd), the residues of `X`
lie in one pair `{ρ₀, -ρ₀}`, so `|X| ≤ 2R'`. -/
theorem card_le_of_pset_empty (hRodd : R % 2 = 1) (hfib : ∀ w : ZMod R,
      #({a : ZMod R | ZMod.castHom hrR (ZMod r) a = ZMod.castHom hrR (ZMod r) w} : Finset _) = R / r)
    (c : ZMod R) (hc : ZMod.castHom hrR (ZMod r) c = 0) (X : Finset (ZMod R))
    (hP : ∀ w, ZMod.castHom hrR (ZMod r) w ≠ 0 → ∀ u, u ∉ pset hrR c w X) : #X ≤ 2 * (R / r) := by
  set ρ := ZMod.castHom hrR (ZMod r)
  rcases X.eq_empty_or_nonempty with rfl | ⟨b0, hb0⟩
  · simp
  obtain ⟨h2, hh2⟩ := exists_half_odd hRodd (1 : ZMod R)
  have hsub : X ⊆ ({a | ρ a = ρ b0} : Finset (ZMod R)) ∪ ({a | ρ a = ρ (-b0)} : Finset (ZMod R)) := by
    intro b hb
    by_contra hno
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, map_neg] at hno
    obtain ⟨hn1, hn2⟩ := hno
    set w := (b + b0 - c) * h2
    set u := (b - b0 + c) * h2
    have hw2 : w + w = b + b0 - c := by simp only [w]; linear_combination (b + b0 - c) * hh2
    have hu2 : u + u = b - b0 + c := by simp only [u]; linear_combination (b - b0 + c) * hh2
    have hw : ρ w ≠ 0 := by
      intro h0
      have := congrArg ρ hw2
      rw [map_add, h0, map_sub, map_add, hc] at this
      apply hn2; linear_combination -this
    have hu : ρ u ≠ 0 := by
      intro h0
      have := congrArg ρ hu2
      rw [map_add, h0, map_add, map_sub, hc] at this
      apply hn1; linear_combination -this
    apply hP w hw u
    simp only [pset, mem_filter, mem_univ, true_and]
    refine ⟨hu, ?_, ?_⟩
    · rw [show u + w = b by simp only [u, w]; linear_combination b * hh2]; exact hb
    · rw [show c - u + w = b0 by simp only [u, w]; linear_combination (b0 - c) * hh2]; exact hb0
  have := (card_le_card hsub).trans (card_union_le _ _)
  rw [hfib b0, hfib (-b0)] at this
  omega

/-- **PL5 core for a prime power** (P3 §2.3b, cases (i)/(ii)). Let `ρ c = 0`, `Bp ⊆ ZMod R` (missing `j = R - |Bp|`
classes), and suppose no `u, v, w` with nonzero residues have `u + w, c - u + w ∈ A₀`, `v + w, c - v + w ∈ B₀` and
the four cross sums `u + v, u + (c - v), c - u + v, c - u + (c - v) ∈ Bp`. Then
`|A₀| + |B₀| ≤ R + 2R'` or `|A₀| + |B₀| ≤ R + R' + 4j`. -/
theorem card_AB_le_pow (hRodd : R % 2 = 1) (hfib : ∀ w : ZMod R,
      #({a : ZMod R | ZMod.castHom hrR (ZMod r) a = ZMod.castHom hrR (ZMod r) w} : Finset _) = R / r)
    (c : ZMod R) (hc : ZMod.castHom hrR (ZMod r) c = 0) (Bp A0 B0 : Finset (ZMod R))
    (hK : ∀ u v w : ZMod R, ZMod.castHom hrR (ZMod r) u ≠ 0 → ZMod.castHom hrR (ZMod r) v ≠ 0 →
      ZMod.castHom hrR (ZMod r) w ≠ 0 → u + w ∈ A0 → c - u + w ∈ A0 → v + w ∈ B0 → c - v + w ∈ B0 →
      u + v ∈ Bp → u + (c - v) ∈ Bp → c - u + v ∈ Bp → c - u + (c - v) ∈ Bp → False) :
    #A0 + #B0 ≤ R + 2 * (R / r) ∨ #A0 + #B0 ≤ R + R / r + 4 * (R - #Bp) := by
  set ρ := ZMod.castHom hrR (ZMod r)
  set E := Bpᶜ
  have hE : #E = R - #Bp := by rw [card_compl, ZMod.card]
  have inBp : ∀ x, x ∉ E → x ∈ Bp := fun x hx => by simpa [E] using hx
  have hA : #A0 ≤ R := (card_le_univ _).trans (by rw [ZMod.card])
  have hB : #B0 ≤ R := (card_le_univ _).trans (by rw [ZMod.card])
  have key1 : ∀ w, ρ w ≠ 0 → ∀ u ∈ pset hrR c w A0, #(pset hrR c w B0) ≤ 4 * #E := by
    intro w hw u hu
    by_contra hlt
    push Not at hlt
    have hbad := card_bad_le E (fun v => u + v) (fun v => u + (c - v)) (fun v => c - u + v)
      (fun v => c - u + (c - v)) (add_right_injective u)
      (fun a b h => by simp only at h; linear_combination -h) (add_right_injective _)
      (fun a b h => by simp only at h; linear_combination -h)
    obtain ⟨v, hv, hvbad⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hlt)
    simp only [mem_filter, mem_univ, true_and, not_or] at hvbad
    simp only [pset, mem_filter, mem_univ, true_and] at hu hv
    exact hK u v w hu.1 hv.1 hw hu.2.1 hu.2.2 hv.2.1 hv.2.2 (inBp _ hvbad.1) (inBp _ hvbad.2.1)
      (inBp _ hvbad.2.2.1) (inBp _ hvbad.2.2.2)
  have key2 : ∀ w, ρ w ≠ 0 → ∀ v ∈ pset hrR c w B0, #(pset hrR c w A0) ≤ 4 * #E := by
    intro w hw v hv
    by_contra hlt
    push Not at hlt
    have hbad := card_bad_le E (fun u => u + v) (fun u => u + (c - v)) (fun u => c - u + v)
      (fun u => c - u + (c - v)) (add_left_injective v) (add_left_injective _)
      (fun a b h => by simp only at h; linear_combination -h)
      (fun a b h => by simp only at h; linear_combination -h)
    obtain ⟨u, hu, hubad⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hlt)
    simp only [mem_filter, mem_univ, true_and, not_or] at hubad
    simp only [pset, mem_filter, mem_univ, true_and] at hu hv
    exact hK u v w hu.1 hv.1 hw hu.2.1 hu.2.2 hv.2.1 hv.2.2 (inBp _ hubad.1) (inBp _ hubad.2.1)
      (inBp _ hubad.2.2.1) (inBp _ hubad.2.2.2)
  by_cases h1 : R + R / r + 4 * #E + 1 ≤ 2 * #A0
  · have hP : ∀ w, ρ w ≠ 0 → ∀ v, v ∉ pset hrR c w B0 := by
      intro w hw v hv
      have := key2 w hw v hv
      have := card_pset_ge hrR hfib c w A0
      omega
    have := card_le_of_pset_empty hrR hRodd hfib c hc B0 hP
    left; omega
  · by_cases h2 : R + R / r + 4 * #E + 1 ≤ 2 * #B0
    · have hP : ∀ w, ρ w ≠ 0 → ∀ u, u ∉ pset hrR c w A0 := by
        intro w hw u hu
        have := key1 w hw u hu
        have := card_pset_ge hrR hfib c w B0
        omega
      have := card_le_of_pset_empty hrR hRodd hfib c hc A0 hP
      left; omega
    · right; omega

end Local

section Fibres

variable {R P p r : ℕ} [NeZero R] [NeZero P] [NeZero (4 * R)] [NeZero (4 * R * P)]

theorem crtR_fst (hc2 : Nat.Coprime 4 R) (c : ZMod (4 * R)) :
    (ZMod.chineseRemainder hc2 c).1 = mod4 (dvd_mul_right 4 R) c := by
  rw [crt_fst, mod4_eq]

theorem crtR_eta (hc2 : Nat.Coprime 4 R) (c : ZMod (4 * R)) :
    c = (ZMod.chineseRemainder hc2).symm (mod4 (dvd_mul_right 4 R) c, (ZMod.chineseRemainder hc2 c).2) := by
  rw [← crtR_fst hc2 c]; simp

theorem mod4_crtR (hc2 : Nat.Coprime 4 R) (ε : ZMod 4) (a : ZMod R) :
    mod4 (dvd_mul_right 4 R) ((ZMod.chineseRemainder hc2).symm (ε, a)) = ε := by
  rw [← crtR_fst hc2]; simp

theorem isUnit_crtR (hc2 : Nat.Coprime 4 R) (hrR : r ∣ R)
    (hunitR : ∀ a : ZMod R, ZMod.castHom hrR (ZMod r) a ≠ 0 → IsUnit a) (ε : ZMod 4) (a : ZMod R)
    (hε : ε = 1 ∨ ε = 3) (ha : ZMod.castHom hrR (ZMod r) a ≠ 0) :
    IsUnit ((ZMod.chineseRemainder hc2).symm (ε, a)) :=
  (show IsUnit ((ε, a) : ZMod 4 × ZMod R) from
    Prod.isUnit_iff.mpr ⟨isUnit_mod4_odd ε hε, hunitR a ha⟩).map _

/-- The `(2 mod 4)`-slice of a fibre. -/
noncomputable def sliceA (hc2 : Nat.Coprime 4 R) (hcop : (4 * R).Coprime P) {k : ℕ}
    (g : ResColouring k (4 * R * P)) (x : ZMod P) : Finset (ZMod R) :=
  {a | (ZMod.chineseRemainder hc2).symm (2, a) ∈ fib hcop (missedSet g) x}

/-- The `(0 mod 4)`-slice of a fibre. -/
noncomputable def sliceB (hc2 : Nat.Coprime 4 R) (hcop : (4 * R).Coprime P) {k : ℕ}
    (g : ResColouring k (4 * R * P)) (x : ZMod P) : Finset (ZMod R) :=
  {b | (ZMod.chineseRemainder hc2).symm (0, b) ∈ fib hcop (missedSet g) x}

theorem card_fib_slices (hc2 : Nat.Coprime 4 R) (hcop : (4 * R).Coprime P) {k : ℕ}
    (g : ResColouring k (4 * R * P)) (x : ZMod P) :
    #(fib hcop (missedSet g) x) = #(sliceA hc2 hcop g x) + #(sliceB hc2 hcop g x) := by
  set e2 := ZMod.chineseRemainder hc2
  have hinj : ∀ ε : ZMod 4, Function.Injective (fun a : ZMod R => e2.symm (ε, a)) :=
    fun ε a b h => by simpa using h
  have hset : fib hcop (missedSet g) x = (sliceA hc2 hcop g x).image (fun a => e2.symm (2, a)) ∪
      (sliceB hc2 hcop g x).image (fun b => e2.symm (0, b)) := by
    ext c
    constructor
    · intro hc
      have hη := crtR_eta hc2 c
      rcases fib_even (dvd_mul_right 4 R) hcop g x c hc with h | h
      · rw [h] at hη
        refine mem_union_right _ (mem_image.mpr ⟨(e2 c).2, ?_, hη.symm⟩)
        simp only [sliceB, mem_filter, mem_univ, true_and]; rw [← hη]; exact hc
      · rw [h] at hη
        refine mem_union_left _ (mem_image.mpr ⟨(e2 c).2, ?_, hη.symm⟩)
        simp only [sliceA, mem_filter, mem_univ, true_and]; rw [← hη]; exact hc
    · intro hc
      rcases mem_union.mp hc with h | h
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
        exact (mem_filter.mp ha).2
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hb).2
  rw [hset, card_union_of_disjoint, card_image_of_injective _ (hinj 2), card_image_of_injective _ (hinj 0)]
  rw [disjoint_left]
  intro c h1 h2
  obtain ⟨a, -, rfl⟩ := mem_image.mp h1
  obtain ⟨b, -, hb⟩ := mem_image.mp h2
  have := congrArg (mod4 (dvd_mul_right 4 R)) hb
  rw [mod4_crtR, mod4_crtR] at this
  exact absurd this (by decide)

/-- Over a unit `x`, the `(2 mod 4)`-slice lies in `rℤ/R`. -/
theorem sliceA_unit (hc2 : Nat.Coprime 4 R) (hrR : r ∣ R)
    (hunitR : ∀ a : ZMod R, ZMod.castHom hrR (ZMod r) a ≠ 0 → IsUnit a) (hRodd : R % 2 = 1)
    (hcop : (4 * R).Coprime P) (hpP : p ∣ P)
    (hunitP : ∀ x : ZMod P, ZMod.castHom hpP (ZMod p) x ≠ 0 → IsUnit x) (hPodd : P % 2 = 1)
    {k : ℕ} (g : ResColouring k (4 * R * P)) (x : ZMod P) (hx : ZMod.castHom hpP (ZMod p) x ≠ 0)
    (a : ZMod R) (ha : a ∈ sliceA hc2 hcop g x) : ZMod.castHom hrR (ZMod r) a = 0 := by
  by_contra hne
  obtain ⟨h2, hh2⟩ := exists_half_odd hRodd (1 : ZMod R)
  have hah : ZMod.castHom hrR (ZMod r) (a * h2) ≠ 0 := by
    intro h0; apply hne
    have : a = a * h2 + a * h2 := by linear_combination -a * hh2
    rw [this, map_add, h0, add_zero]
  have hu := isUnit_crtR hc2 hrR hunitR 1 (a * h2) (Or.inl rfl) hah
  obtain ⟨s, hs, hsu, -⟩ := half_unit hpP hunitP hPodd x hx
  have := two_unit_not_missed g (crtUnit hcop hu hsu)
  rw [crtUnit_coe, crt_symm_add, crt_symm_add, hs,
    show (1 : ZMod 4) + 1 = 2 by decide, show a * h2 + a * h2 = a by linear_combination a * hh2] at this
  exact this (mem_filter.mp (mem_filter.mp ha).2).2

/-- The `K₅` of P3 §2.3b in CRT coordinates: `(1,u,s), (1,c-u,s), (3,v,s), (3,c-v,s), (1,w,t)`. -/
theorem noK5_pow (hc2 : Nat.Coprime 4 R) (hrR : r ∣ R)
    (hunitR : ∀ a : ZMod R, ZMod.castHom hrR (ZMod r) a ≠ 0 → IsUnit a)
    (hcop : (4 * R).Coprime P) (g : ResColouring 4 (4 * R * P))
    (s t : ZMod P) (hs : IsUnit s) (ht : IsUnit t) (c u v w : ZMod R) (hc : ZMod.castHom hrR (ZMod r) c = 0)
    (hu : ZMod.castHom hrR (ZMod r) u ≠ 0) (hv : ZMod.castHom hrR (ZMod r) v ≠ 0)
    (hw : ZMod.castHom hrR (ZMod r) w ≠ 0)
    (hAp : c ∈ sliceA hc2 hcop g (s + s))
    (hb1 : u + v ∈ sliceB hc2 hcop g (s + s)) (hb2 : u + (c - v) ∈ sliceB hc2 hcop g (s + s))
    (hb3 : c - u + v ∈ sliceB hc2 hcop g (s + s)) (hb4 : c - u + (c - v) ∈ sliceB hc2 hcop g (s + s))
    (h1 : u + w ∈ sliceA hc2 hcop g (s + t)) (h2 : c - u + w ∈ sliceA hc2 hcop g (s + t))
    (h3 : v + w ∈ sliceB hc2 hcop g (s + t)) (h4 : c - v + w ∈ sliceB hc2 hcop g (s + t)) : False := by
  simp only [sliceA, sliceB, fib, mem_filter, mem_univ, true_and] at hAp hb1 hb2 hb3 hb4 h1 h2 h3 h4
  have hAp1 := hAp; have hAp2 := hAp
  rw [show c = u + (c - u) by ring] at hAp1
  rw [show c = v + (c - v) by ring] at hAp2
  have e11 : (1 : ZMod 4) + 1 = 2 := by decide
  have e13 : (1 : ZMod 4) + 3 = 0 := by decide
  have e31 : (3 : ZMod 4) + 1 = 0 := by decide
  have e33 : (3 : ZMod 4) + 3 = 2 := by decide
  have o1 : (1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3 := Or.inl rfl
  have o3 : (3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3 := Or.inr rfl
  have hcu : ZMod.castHom hrR (ZMod r) (c - u) ≠ 0 := by rw [map_sub, hc, zero_sub, neg_ne_zero]; exact hu
  have hcv : ZMod.castHom hrR (ZMod r) (c - v) ≠ 0 := by rw [map_sub, hc, zero_sub, neg_ne_zero]; exact hv
  set W : Fin 5 → (ZMod (4 * R * P))ˣ := ![
    crtUnit hcop (isUnit_crtR hc2 hrR hunitR 1 u o1 hu) hs,
    crtUnit hcop (isUnit_crtR hc2 hrR hunitR 1 (c - u) o1 hcu) hs,
    crtUnit hcop (isUnit_crtR hc2 hrR hunitR 3 v o3 hv) hs,
    crtUnit hcop (isUnit_crtR hc2 hrR hunitR 3 (c - v) o3 hcv) hs,
    crtUnit hcop (isUnit_crtR hc2 hrR hunitR 1 w o1 hw) ht] with hW
  refine missed_no_clique' g W ?_
  have key : ∀ i j : Fin 5, i < j → ((W i : ZMod (4 * R * P)) + W j) ∈ missedSet g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [hW, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, crtUnit_coe,
          crt_symm_add, e11, e13, e31, e33]
         assumption)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [add_comm]; exact key j i h

end Fibres

/-- Arithmetic of the prime-power case: `α + (p-1) m ≤ 2R` (`R = r R'`). -/
theorem arith_pow (R' r p a b m α : ℕ) (hp : 3 ≤ p) (hpr : p + 2 ≤ r) (ha : a ≤ R') (hb : b ≤ r * R')
    (hab : a + b = r * R' + m) (hα : α ≤ r * R' + 2 * R' ∨ α ≤ r * R' + R' + 4 * (r * R' - b)) :
    α + (p - 1) * m ≤ 2 * (r * R') := by
  obtain ⟨p1, rfl⟩ : ∃ p1, p = p1 + 3 := ⟨p - 3, by omega⟩
  obtain ⟨r1, rfl⟩ : ∃ r1, r = p1 + 5 + r1 := ⟨r - p1 - 5, by omega⟩
  have hm : m ≤ R' := by nlinarith
  have hj : r1 * R' + (p1 + 5) * R' - b + m = a := by
    have : (p1 + 5 + r1) * R' = (p1 + 5) * R' + r1 * R' := by ring
    omega
  simp only [show p1 + 3 - 1 = p1 + 2 by omega]
  rcases hα with h | h
  · nlinarith
  · have h4 : 4 * ((p1 + 5 + r1) * R' - b) + 4 * m ≤ 4 * R' := by omega
    have hpm : p1 * m ≤ p1 * R' := Nat.mul_le_mul_left _ hm
    have hr1 : 0 ≤ r1 * R' := Nat.zero_le _
    nlinarith

section Aggregate

variable {R P p r : ℕ} [NeZero R] [NeZero P] [NeZero (4 * R)] [NeZero (4 * R * P)]

/-- **Theorem B, CRT form, `A = 4R`** (`R` odd, e.g. `r^f`). Hypotheses: `r ∣ R`, classes mod `R` with nonzero
residue mod `r` are units, every residue class mod `r` has `R/r` lifts; `P` odd, coprime to `4R`, `p ∣ P`, classes
mod `P` prime to `p` are units, `P/p` classes are `≡ 0 mod p`; `3 ≤ p`, `p + 2 ≤ r`. Then every `4`-colouring of the
units mod `4 R P` misses at most `R P (1 + 1/p)` even classes. -/
theorem theoremB_pow_crt (hc2 : Nat.Coprime 4 R) (hrR : r ∣ R)
    (hunitR : ∀ a : ZMod R, ZMod.castHom hrR (ZMod r) a ≠ 0 → IsUnit a) (hRodd : R % 2 = 1)
    (hfib : ∀ w : ZMod R,
      #({a : ZMod R | ZMod.castHom hrR (ZMod r) a = ZMod.castHom hrR (ZMod r) w} : Finset _) = R / r)
    (hcop : (4 * R).Coprime P) (hpP : p ∣ P)
    (hunitP : ∀ x : ZMod P, ZMod.castHom hpP (ZMod p) x ≠ 0 → IsUnit x) (hPodd : P % 2 = 1)
    (hp3 : 3 ≤ p) (hpr : p + 2 ≤ r)
    (hZ : #({x : ZMod P | ZMod.castHom hpP (ZMod p) x = 0} : Finset _) * p = P)
    (g : ResColouring 4 (4 * R * P)) : #(missedSet g) * p ≤ R * P * (p + 1) := by
  set ψ := ZMod.castHom hpP (ZMod p)
  set ρ := ZMod.castHom hrR (ZMod r)
  set F := fib hcop (missedSet g)
  set SA := sliceA hc2 hcop g
  set SB := sliceB hc2 hcop g
  have hR : R = r * (R / r) := (Nat.mul_div_cancel' hrR).symm
  have hS : ∀ x, #(F x) = #(SA x) + #(SB x) := card_fib_slices hc2 hcop g
  have hSAle : ∀ x, #(SA x) ≤ R := fun x => (card_le_univ _).trans (by rw [ZMod.card])
  have hSBle : ∀ x, #(SB x) ≤ R := fun x => (card_le_univ _).trans (by rw [ZMod.card])
  have hSAunit : ∀ x, ψ x ≠ 0 → #(SA x) ≤ R / r := by
    intro x hx
    rw [← hfib 0]
    refine card_le_card fun a ha => ?_
    simp only [mem_filter, mem_univ, true_and, map_zero]
    exact sliceA_unit hc2 hrR hunitR hRodd hcop hpP hunitP hPodd g x hx a ha
  have hsum := card_eq_sum_fib hcop (missedSet g)
  set Z : Finset (ZMod P) := {x | ψ x = 0}
  set Zc : Finset (ZMod P) := {x | ¬ ψ x = 0}
  have hZZc : #Z + #Zc = P := by
    rw [card_filter_add_card_filter_not, card_univ, ZMod.card]
  have hsplit : #(missedSet g) = ∑ x ∈ Zc, #(F x) + ∑ x ∈ Z, #(F x) := by
    rw [hsum, add_comm]; exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hZ' : #Z * p = P := hZ
  have hZc : #Zc = #Z * (p - 1) := by
    rw [Nat.mul_sub_one]; omega
  by_cases hcase : ∀ x ∈ Zc, #(F x) ≤ R
  · have hS1 : ∑ x ∈ Zc, #(F x) ≤ #Zc * R :=
      (sum_le_card_nsmul _ _ _ hcase).trans_eq (smul_eq_mul _ _)
    have hS2 : ∑ x ∈ Z, #(F x) ≤ #Z * (2 * R) :=
      (sum_le_card_nsmul _ _ _ fun x _ => by rw [hS]; have := hSAle x; have := hSBle x; omega).trans_eq
        (smul_eq_mul _ _)
    calc #(missedSet g) * p ≤ (#Zc * R + #Z * (2 * R)) * p := by
          rw [hsplit]; exact Nat.mul_le_mul_right _ (add_le_add hS1 hS2)
      _ = R * ((#Z + #Zc) * p) + R * (#Z * p) := by ring
      _ = R * P * (p + 1) := by rw [hZZc, hZ']; ring
  · push Not at hcase
    obtain ⟨x0, hx0, hbig⟩ := hcase
    obtain ⟨xs, hxs, hmax⟩ := exists_max_image Zc (fun x => #(F x)) ⟨x0, hx0⟩
    have hxsψ : ψ xs ≠ 0 := (mem_filter.mp hxs).2
    have hbig' : R < #(F xs) := hbig.trans_le (hmax x0 hx0)
    set m := #(F xs) - R with hm
    have hSAxs := hSAunit xs hxsψ
    have hSxs := hS xs
    obtain ⟨c, hc⟩ : (SA xs).Nonempty := by
      rw [← card_pos]; have := hSBle xs; omega
    have hρc : ρ c = 0 := sliceA_unit hc2 hrR hunitR hRodd hcop hpP hunitP hPodd g xs hxsψ c hc
    obtain ⟨s, hs, hsu, hs0⟩ := half_unit hpP hunitP hPodd xs hxsψ
    have hZbound : ∀ y ∈ Z, #(F y) + (p - 1) * m ≤ 2 * R := by
      intro y hy
      have hy0 : ψ y = 0 := (mem_filter.mp hy).2
      have ht0 : ψ (y - s) ≠ 0 := by rw [map_sub, hy0, zero_sub, neg_ne_zero]; exact hs0
      have hst : s + (y - s) = y := by ring
      have hAB := card_AB_le_pow hrR hRodd hfib c hρc (SB xs) (SA y) (SB y) (by
        intro u v w hu hv hw h1 h2 h3 h4 hb1 hb2 hb3 hb4
        exact noK5_pow hc2 hrR hunitR hcop g s (y - s) hsu (hunitP _ ht0) c u v w hρc hu hv hw
          (by rw [hs]; exact hc) (by rw [hs]; exact hb1) (by rw [hs]; exact hb2) (by rw [hs]; exact hb3)
          (by rw [hs]; exact hb4) (by rw [hst]; exact h1) (by rw [hst]; exact h2) (by rw [hst]; exact h3)
          (by rw [hst]; exact h4))
      rw [hS y]
      have hb := hSBle xs
      have := arith_pow (R / r) r p #(SA xs) #(SB xs) m (#(SA y) + #(SB y)) hp3 hpr hSAxs
        (by rw [← hR]; exact hb) (by rw [← hR]; omega) (by rw [← hR]; exact hAB)
      rwa [← hR] at this
    have hS1 : ∑ x ∈ Zc, #(F x) ≤ #Zc * (R + m) :=
      (sum_le_card_nsmul _ _ _ fun x hx => (hmax x hx).trans (by omega)).trans_eq (smul_eq_mul _ _)
    have hS2 : ∑ x ∈ Z, #(F x) + #Z * ((p - 1) * m) ≤ #Z * (2 * R) := by
      have := (sum_le_card_nsmul _ _ _ hZbound).trans_eq (smul_eq_mul _ _)
      rwa [sum_add_distrib, sum_const, smul_eq_mul] at this
    have key : #(missedSet g) ≤ #Zc * R + #Z * (2 * R) := by
      have e : #Zc * (R + m) = #Zc * R + #Z * ((p - 1) * m) := by rw [hZc]; ring
      rw [hsplit]; omega
    calc #(missedSet g) * p ≤ (#Zc * R + #Z * (2 * R)) * p := Nat.mul_le_mul_right _ key
      _ = R * ((#Z + #Zc) * p) + R * (#Z * p) := by ring
      _ = R * P * (p + 1) := by rw [hZZc, hZ']; ring

end Aggregate

end RamseyGoldbach

namespace RamseyGoldbach

open Finset

/-- Residue-class facts for `ZMod (q^n)` (`q` prime, `n ≥ 1`). -/
theorem primePow_facts {q n : ℕ} (hq : q.Prime) (hn : 1 ≤ n) :
    ∃ hqQ : q ∣ q ^ n, ∃ _ : NeZero (q ^ n),
      (∀ x : ZMod (q ^ n), ZMod.castHom hqQ (ZMod q) x ≠ 0 → IsUnit x) ∧
      (∀ w : ZMod (q ^ n), #({a : ZMod (q ^ n) | ZMod.castHom hqQ (ZMod q) a = ZMod.castHom hqQ (ZMod q) w} :
        Finset _) = q ^ n / q) ∧
      #({x : ZMod (q ^ n) | ZMod.castHom hqQ (ZMod q) x = 0} : Finset _) * q = q ^ n := by
  have hqQ : q ∣ q ^ n := dvd_pow_self q (by omega)
  have hNZ : NeZero (q ^ n) := ⟨pow_ne_zero _ hq.ne_zero⟩
  refine ⟨hqQ, hNZ, ?_, ?_, ?_⟩
  · intro x hx
    have hψ : ZMod.castHom hqQ (ZMod q) x = 0 ↔ q ∣ x.val := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    rw [ne_eq, hψ] at hx
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((hq.coprime_iff_not_dvd).mpr hx)))
  · intro w
    simp_rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff']
    rw [card_filter_val (fun n => n % q = w.val % q)]
    exact card_range_modEq (q ^ n) q w.val hq.pos hqQ
  · have hψ : ∀ x : ZMod (q ^ n), ZMod.castHom hqQ (ZMod q) x = 0 ↔ q ∣ x.val := by
      intro x; rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    simp_rw [hψ]
    rw [card_filter_val (fun n => q ∣ n)]
    have := card_range_modEq (q ^ n) q 0 hq.pos hqQ
    simp_rw [Nat.modEq_zero_iff_dvd] at this
    rw [this, Nat.div_mul_cancel hqQ]

/-- **Theorem B for `M = 4 p^e r^f`** (P3 §2.2 + §2.3b): `p < r` odd primes, `e, f ≥ 1`. Every `4`-colouring of the
units mod `M` misses at most `(M/4)(1 + 1/p)` even classes, `#D(g) · 4p ≤ M (p + 1)`. -/
theorem theoremB_prime_pow {M p e r f : ℕ} [NeZero M] (hM : M = 4 * p ^ e * r ^ f) (hp : p.Prime)
    (hr : r.Prime) (hp2 : p ≠ 2) (hpr : p < r) (he : 1 ≤ e) (hf : 1 ≤ f) (g : ResColouring 4 M) :
    #(missedSet g) * (4 * p) ≤ M * (p + 1) := by
  have hM' : M = 4 * r ^ f * p ^ e := by rw [hM]; ring
  subst hM'
  obtain ⟨hpP, _, hunitP, -, hZ⟩ := primePow_facts hp he
  obtain ⟨hrR, _, hunitR, hfib, -⟩ := primePow_facts hr hf
  have : NeZero (4 * r ^ f) := ⟨Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne_zero)⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr2 : r ≠ 2 := by omega
  have hc4 : ∀ q : ℕ, q.Prime → q ≠ 2 → Nat.Coprime 4 q := fun q hq hq2 => by
    have := Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2))
    simpa using this
  have hc2 : Nat.Coprime 4 (r ^ f) := Nat.Coprime.pow_right _ (hc4 r hr hr2)
  have hRodd : r ^ f % 2 = 1 := Nat.odd_iff.mp ((hr.odd_of_ne_two hr2).pow)
  have hPodd : p ^ e % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two hp2).pow)
  have hcop : (4 * r ^ f).Coprime (p ^ e) := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact Nat.Coprime.pow_right _ (hc4 p hp hp2)
    · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hp).mpr (by omega))
  have hpr2 : p + 2 ≤ r := by
    rcases Nat.lt_or_ge (p + 2) (r + 1) with h | h
    · omega
    · exfalso
      have hr' : r = p + 1 := by omega
      have h1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      have h2 := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
      omega
  have := theoremB_pow_crt hc2 hrR hunitR hRodd hfib hcop hpP hunitP hPodd hp3 hpr2 hZ g
  calc #(missedSet g) * (4 * p) = 4 * (#(missedSet g) * p) := by ring
    _ ≤ 4 * (r ^ f * p ^ e * (p + 1)) := Nat.mul_le_mul_left _ this
    _ = 4 * r ^ f * p ^ e * (p + 1) := by ring

/-- **Covered share for `M = 4 p^e r^f`**: every `4`-colouring covers at least `(1 - 1/p)/2` of the `M/2` even
classes, `M (p - 1) ≤ coverCount g · 4p` (in particular at least a third, as `p ≥ 3`). -/
theorem coverCount_theoremB_prime_pow {M p e r f : ℕ} [NeZero M] (hM : M = 4 * p ^ e * r ^ f) (hp : p.Prime)
    (hr : r.Prime) (hp2 : p ≠ 2) (hpr : p < r) (he : 1 ≤ e) (hf : 1 ≤ f) (g : ResColouring 4 M) :
    M * (p - 1) ≤ coverCount g * (4 * p) := by
  have hB := theoremB_prime_pow hM hp hr hp2 hpr he hf g
  have hsum := coverCount_add_missed g
  have h2 : 2 ∣ M := ⟨2 * p ^ e * r ^ f, by rw [hM]; ring⟩
  rw [card_evenClasses_eq h2] at hsum
  obtain ⟨q, rfl⟩ := h2
  have : (2 * q) / 2 = q := by omega
  rw [this] at hsum
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

end RamseyGoldbach
