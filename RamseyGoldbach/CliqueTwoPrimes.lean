/-
Copyright (c) 2027. Released under Apache 2.0 license.
AI disclosure: written by Claude (Anthropic), Lean seat L2, round lean1 (1 Jan 2027).
-/
module

public import RamseyGoldbach.CliqueK4

@[expose] public section

/-!
# Theorem B for `M = 4 p^e r` (two odd primes `p < r`, the larger one to the first power)

Source: `p1/P3/RESULT.md` §2.2 (Lemma 2) and §2.3 (PL5 for a prime, C5), refereed in `p1/VP/REPORT.md` §1.

`theoremB_two_primes`: for `M = 4 p^e r` with `p < r` odd primes and `e ≥ 1`, every `4`-colouring `g` of `U_M`
misses at most `(M/4)(1 + 1/p)` even classes, `#D(g) · 4p ≤ M (p + 1)`; `coverCount_theoremB_two_primes`: the
covered share is at least `(1 - 1/p)/2`.

Only the two properties of Lemma 1 are used (`N = D(g)` avoids `2 U_M` and is `K₅`-free). Proof (a direct
version of P3's Lemma 2 + C5, no triple system): write `ZMod M ≅ ZMod (4r) × ZMod p^e ≅ (ZMod 4 × ZMod r) × ZMod p^e`
and `N_x ⊆ ZMod (4r)` for the fibre over `x ∈ ZMod p^e`.
* a fibre over a unit `x` avoids the classes `(2, a)` with `a ≠ 0`, so has `≤ r + 1` elements, with equality only
  if it is `{(0, b)} ∪ {(2, 0)}` ("full");
* (C5 core) if the fibre over `2s` is full and `t` is a unit, the fibre over `s + t` has `≤ r + 2` elements: the
  units `(1, ±u, s), (3, ±v, s), (1, w, t)` would form a `K₅`, and a counting argument in `ZMod r`
  (`card_AB_le`) bounds `|A₀| + |B₀| ≤ r + 2`;
* if no unit fibre is full the bound is `(P - P/p) r + (P/p) 2r`; if the fibre over `2s₀` is full, every fibre over
  `y ≡ 0 mod p` is `s₀ + (y - s₀)`, so `≤ r + 2`, and the bound is `(P - P/p)(r + 1) + (P/p)(r + 2)`, which is
  `≤ r P (1 + 1/p)` as `p + 1 ≤ r`.

The case `r^f`, `f ≥ 2` (P3 §2.3b) is in `CliquePrimePow.lean`; `8 ∣ M` is NOT covered. Residue form only;
nothing about `θ₄`.
-/

namespace RamseyGoldbach

open Finset

section Field

variable {r : ℕ} [Fact r.Prime]

/-- If `2|X| ≥ r + 2` then for every `w` some `u ≠ 0` has `u + w, -u + w ∈ X`. -/
theorem exists_pair_of_large (X : Finset (ZMod r)) (w : ZMod r) (h : r + 2 ≤ 2 * #X) :
    ∃ u : ZMod r, u ≠ 0 ∧ u + w ∈ X ∧ -u + w ∈ X := by
  set Y := X.image (fun a => w + w - a)
  have hY : #Y = #X := card_image_of_injective _ (sub_right_injective)
  have h1 := card_union_add_card_inter X Y
  have h2 : #(X ∪ Y) ≤ r := (card_le_univ _).trans (by rw [ZMod.card])
  obtain ⟨a, ha, haw⟩ := exists_mem_ne (show 1 < #(X ∩ Y) by omega) w
  obtain ⟨haX, haY⟩ := mem_inter.mp ha
  obtain ⟨a', ha', rfl⟩ := mem_image.mp haY
  refine ⟨w + w - a' - w, sub_ne_zero.mpr haw, by rwa [sub_add_cancel], ?_⟩
  rw [show -(w + w - a' - w) + w = a' by ring]; exact ha'

/-- Three elements of `X` (`r` odd) give `w, u ≠ 0` with `u + w, -u + w ∈ X`. -/
theorem exists_pair_of_three (hr : r % 2 = 1) (X : Finset (ZMod r)) (h : 3 ≤ #X) :
    ∃ w u : ZMod r, w ≠ 0 ∧ u ≠ 0 ∧ u + w ∈ X ∧ -u + w ∈ X := by
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  obtain ⟨h2, hh2⟩ := exists_half_odd hr (1 : ZMod r)
  have key : ∀ b b' : ZMod r, b ∈ X → b' ∈ X → b ≠ b' → b + b' ≠ 0 →
      ∃ w u : ZMod r, w ≠ 0 ∧ u ≠ 0 ∧ u + w ∈ X ∧ -u + w ∈ X := by
    intro b b' hb hb' hne hsum
    refine ⟨(b + b') * h2, (b - b') * h2, ?_, ?_, ?_, ?_⟩
    · intro h0; apply hsum; linear_combination -(b + b') * hh2 + 2 * h0
    · intro h0; apply hne; rw [← sub_eq_zero]; linear_combination -(b - b') * hh2 + 2 * h0
    · rw [show (b - b') * h2 + (b + b') * h2 = b by linear_combination b * hh2]; exact hb
    · rw [show -((b - b') * h2) + (b + b') * h2 = b' by linear_combination b' * hh2]; exact hb'
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp (by omega : 2 < #X)
  by_cases h1 : a + b = 0
  · by_cases h2' : a + c = 0
    · exact absurd (by linear_combination h1 - h2' : b = c) hbc
    · exact key a c ha hc hac h2'
  · exact key a b ha hb hab h1

/-- **Counting core of C5.** If no `u, v, w ≠ 0` have `u + w, -u + w ∈ A₀` and `v + w, -v + w ∈ B₀`, then
`|A₀| + |B₀| ≤ r + 2` (`r` odd). -/
theorem card_AB_le (hr : r % 2 = 1) (A0 B0 : Finset (ZMod r))
    (hK : ∀ u v w : ZMod r, u ≠ 0 → v ≠ 0 → w ≠ 0 → u + w ∈ A0 → -u + w ∈ A0 → v + w ∈ B0 →
      -v + w ∈ B0 → False) : #A0 + #B0 ≤ r + 2 := by
  have hA : #A0 ≤ r := (card_le_univ _).trans (by rw [ZMod.card])
  have hB : #B0 ≤ r := (card_le_univ _).trans (by rw [ZMod.card])
  by_cases h1 : r + 2 ≤ 2 * #A0
  · by_cases h3 : 3 ≤ #B0
    · obtain ⟨w, v, hw, hv, hv1, hv2⟩ := exists_pair_of_three hr B0 h3
      obtain ⟨u, hu, hu1, hu2⟩ := exists_pair_of_large A0 w h1
      exact (hK u v w hu hv hw hu1 hu2 hv1 hv2).elim
    · omega
  · by_cases h2 : r + 2 ≤ 2 * #B0
    · by_cases h3 : 3 ≤ #A0
      · obtain ⟨w, u, hw, hu, hu1, hu2⟩ := exists_pair_of_three hr A0 h3
        obtain ⟨v, hv, hv1, hv2⟩ := exists_pair_of_large B0 w h2
        exact (hK u v w hu hv hw hu1 hu2 hv1 hv2).elim
      · omega
    · omega

end Field

set_option linter.unusedSectionVars false

section TwoPrimes

variable {r P p : ℕ} [Fact r.Prime] [NeZero r] [NeZero P] [NeZero (4 * r)] [NeZero (4 * r * P)]

theorem isUnit_mod4_odd (ε : ZMod 4) (h : ε = 1 ∨ ε = 3) : IsUnit ε := by
  rcases h with rfl | rfl
  · exact isUnit_one
  · exact ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

theorem isUnit_crt4 (hc2 : Nat.Coprime 4 r) (ε : ZMod 4) (a : ZMod r) (hε : ε = 1 ∨ ε = 3) (ha : a ≠ 0) :
    IsUnit ((ZMod.chineseRemainder hc2).symm (ε, a)) :=
  (show IsUnit ((ε, a) : ZMod 4 × ZMod r) from
    Prod.isUnit_iff.mpr ⟨isUnit_mod4_odd ε hε, Ne.isUnit ha⟩).map _

theorem crt4_fst (hc2 : Nat.Coprime 4 r) (c : ZMod (4 * r)) :
    (ZMod.chineseRemainder hc2 c).1 = mod4 (dvd_mul_right 4 r) c := by
  rw [crt_fst, mod4_eq]

theorem crt4_eta (hc2 : Nat.Coprime 4 r) (c : ZMod (4 * r)) :
    c = (ZMod.chineseRemainder hc2).symm (mod4 (dvd_mul_right 4 r) c, (ZMod.chineseRemainder hc2 c).2) := by
  rw [← crt4_fst hc2 c]; simp

/-- A fibre over a unit lies in `{(0, b)} ∪ {(2, 0)}`. -/
theorem fib_subset_nf (hc2 : Nat.Coprime 4 r) (hr : r % 2 = 1) (hcop : (4 * r).Coprime P) (hpP : p ∣ P)
    (hunitP : ∀ x : ZMod P, ZMod.castHom hpP (ZMod p) x ≠ 0 → IsUnit x) (hPodd : P % 2 = 1)
    {k : ℕ} (g : ResColouring k (4 * r * P)) (x : ZMod P) (hx : ZMod.castHom hpP (ZMod p) x ≠ 0) :
    fib hcop (missedSet g) x ⊆
      ({c : ZMod (4 * r) | mod4 (dvd_mul_right 4 r) c = 0} : Finset _) ∪
        {(ZMod.chineseRemainder hc2).symm (2, 0)} := by
  intro c hc
  rcases fib_even (dvd_mul_right 4 r) hcop g x c hc with h | h
  · simp [h]
  · by_cases ha : (ZMod.chineseRemainder hc2 c).2 = 0
    · have := crt4_eta hc2 c
      rw [h, ha] at this
      simp [this]
    · exfalso
      obtain ⟨h2, hh2⟩ := exists_half_odd hr (1 : ZMod r)
      set a := (ZMod.chineseRemainder hc2 c).2
      have hah : a * h2 ≠ 0 := by
        intro h0; apply ha; linear_combination -a * hh2 + 2 * h0
      have hu := isUnit_crt4 hc2 1 (a * h2) (Or.inl rfl) hah
      obtain ⟨s, hs, hsu, -⟩ := half_unit hpP hunitP hPodd x hx
      have := two_unit_not_missed g (crtUnit hcop hu hsu)
      rw [crtUnit_coe, crt_symm_add, crt_symm_add, hs,
        show (1 : ZMod 4) + 1 = 2 by decide, show a * h2 + a * h2 = a by linear_combination a * hh2,
        ← h, ← crt4_eta hc2 c] at this
      exact this (mem_filter.mp hc).2

theorem card_nf_le (hc2 : Nat.Coprime 4 r) :
    #(({c : ZMod (4 * r) | mod4 (dvd_mul_right 4 r) c = 0} : Finset _) ∪
        {(ZMod.chineseRemainder hc2).symm (2, 0)}) ≤ r + 1 := by
  refine (card_union_le _ _).trans ?_
  rw [card_mod4_zero, card_singleton, Nat.mul_div_cancel_left r (by norm_num)]

/-- The `K₅` of C5 in CRT coordinates: `(1, ±u, s), (3, ±v, s), (1, w, t)`. -/
theorem noK5_fib (hc2 : Nat.Coprime 4 r) (hcop : (4 * r).Coprime P) (g : ResColouring 4 (4 * r * P))
    (s t : ZMod P) (hs : IsUnit s) (ht : IsUnit t) (u v w : ZMod r) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hfull0 : ∀ b, (ZMod.chineseRemainder hc2).symm (0, b) ∈ fib hcop (missedSet g) (s + s))
    (hfull2 : (ZMod.chineseRemainder hc2).symm (2, 0) ∈ fib hcop (missedSet g) (s + s))
    (h1 : (ZMod.chineseRemainder hc2).symm (2, u + w) ∈ fib hcop (missedSet g) (s + t))
    (h2 : (ZMod.chineseRemainder hc2).symm (2, -u + w) ∈ fib hcop (missedSet g) (s + t))
    (h3 : (ZMod.chineseRemainder hc2).symm (0, v + w) ∈ fib hcop (missedSet g) (s + t))
    (h4 : (ZMod.chineseRemainder hc2).symm (0, -v + w) ∈ fib hcop (missedSet g) (s + t)) : False := by
  simp only [fib, mem_filter, mem_univ, true_and] at hfull0 hfull2 h1 h2 h3 h4
  have e11 : (1 : ZMod 4) + 1 = 2 := by decide
  have e13 : (1 : ZMod 4) + 3 = 0 := by decide
  have e31 : (3 : ZMod 4) + 1 = 0 := by decide
  have e33 : (3 : ZMod 4) + 3 = 2 := by decide
  have o1 : (1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3 := Or.inl rfl
  have o3 : (3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3 := Or.inr rfl
  set W : Fin 5 → (ZMod (4 * r * P))ˣ := ![
    crtUnit hcop (isUnit_crt4 hc2 1 u o1 hu) hs,
    crtUnit hcop (isUnit_crt4 hc2 1 (-u) o1 (neg_ne_zero.mpr hu)) hs,
    crtUnit hcop (isUnit_crt4 hc2 3 v o3 hv) hs,
    crtUnit hcop (isUnit_crt4 hc2 3 (-v) o3 (neg_ne_zero.mpr hv)) hs,
    crtUnit hcop (isUnit_crt4 hc2 1 w o1 hw) ht] with hW
  refine missed_no_clique' g W ?_
  have key : ∀ i j : Fin 5, i < j → ((W i : ZMod (4 * r * P)) + W j) ∈ missedSet g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [hW, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, crtUnit_coe,
          crt_symm_add, e11, e13, e31, e33, add_neg_cancel]
         first | assumption | exact hfull0 _)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [add_comm]; exact key j i h

/-- **C5 core.** If the fibre over a unit `x` has `≥ r + 1` elements, every fibre over a `y ≡ 0 mod p` has
`≤ r + 2` elements. -/
theorem card_fib_zero_le (hc2 : Nat.Coprime 4 r) (hr : r % 2 = 1) (hcop : (4 * r).Coprime P) (hpP : p ∣ P)
    (hunitP : ∀ x : ZMod P, ZMod.castHom hpP (ZMod p) x ≠ 0 → IsUnit x) (hPodd : P % 2 = 1)
    (g : ResColouring 4 (4 * r * P)) (x : ZMod P) (hx : ZMod.castHom hpP (ZMod p) x ≠ 0)
    (hfull : r + 1 ≤ #(fib hcop (missedSet g) x)) (y : ZMod P) (hy : ZMod.castHom hpP (ZMod p) y = 0) :
    #(fib hcop (missedSet g) y) ≤ r + 2 := by
  set e2 := ZMod.chineseRemainder hc2
  have hsub := fib_subset_nf hc2 hr hcop hpP hunitP hPodd g x hx
  have heq := eq_of_subset_of_card_le hsub ((card_nf_le hc2).trans hfull)
  have hfull0 : ∀ b, e2.symm (0, b) ∈ fib hcop (missedSet g) x := by
    intro b; rw [heq]
    have : mod4 (dvd_mul_right 4 r) (e2.symm (0, b)) = 0 := by rw [← crt4_fst hc2]; simp [e2]
    simp [this]
  have hfull2 : e2.symm (2, 0) ∈ fib hcop (missedSet g) x := by rw [heq]; simp [e2]
  obtain ⟨s, hs, hsu, hs0⟩ := half_unit hpP hunitP hPodd x hx
  have ht0 : ZMod.castHom hpP (ZMod p) (y - s) ≠ 0 := by
    rw [map_sub, hy, zero_sub, neg_ne_zero]; exact hs0
  have hst : s + (y - s) = y := by ring
  set A0 : Finset (ZMod r) := {a | e2.symm (2, a) ∈ fib hcop (missedSet g) y}
  set B0 : Finset (ZMod r) := {b | e2.symm (0, b) ∈ fib hcop (missedSet g) y}
  have hK : ∀ u v w : ZMod r, u ≠ 0 → v ≠ 0 → w ≠ 0 → u + w ∈ A0 → -u + w ∈ A0 → v + w ∈ B0 →
      -v + w ∈ B0 → False := by
    intro u v w hu hv hw h1 h2 h3 h4
    simp only [A0, B0, mem_filter, mem_univ, true_and] at h1 h2 h3 h4
    exact noK5_fib hc2 hcop g s (y - s) hsu (hunitP _ ht0) u v w hu hv hw (by rw [hs]; exact hfull0)
      (by rw [hs]; exact hfull2) (by rw [hst]; exact h1) (by rw [hst]; exact h2) (by rw [hst]; exact h3)
      (by rw [hst]; exact h4)
  have hAB := card_AB_le hr A0 B0 hK
  have hcover : fib hcop (missedSet g) y ⊆ A0.image (fun a => e2.symm (2, a)) ∪
      B0.image (fun b => e2.symm (0, b)) := by
    intro c hc
    have hη := crt4_eta hc2 c
    rcases fib_even (dvd_mul_right 4 r) hcop g y c hc with h | h
    · rw [h] at hη
      refine mem_union_right _ (mem_image.mpr ⟨(e2 c).2, ?_, hη.symm⟩)
      simp only [B0, mem_filter, mem_univ, true_and]; rw [← hη]; exact hc
    · rw [h] at hη
      refine mem_union_left _ (mem_image.mpr ⟨(e2 c).2, ?_, hη.symm⟩)
      simp only [A0, mem_filter, mem_univ, true_and]; rw [← hη]; exact hc
  have := (card_le_card hcover).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
  omega

/-- **Theorem B, CRT form, `A = 4r`.** For `r` an odd prime, `P` odd and coprime to `4r`, `p ∣ P` with every class
mod `P` not `≡ 0 mod p` a unit and exactly `P/p` classes `≡ 0 mod p`, and `p + 1 ≤ r`: every `4`-colouring of the
units mod `4 r P` misses at most `r P (1 + 1/p)` even classes. -/
theorem theoremB_two_crt (hc2 : Nat.Coprime 4 r) (hr : r % 2 = 1) (hcop : (4 * r).Coprime P) (hpP : p ∣ P)
    (hunitP : ∀ x : ZMod P, ZMod.castHom hpP (ZMod p) x ≠ 0 → IsUnit x) (hPodd : P % 2 = 1)
    (hpr : p + 1 ≤ r) (hZ : #({x : ZMod P | ZMod.castHom hpP (ZMod p) x = 0} : Finset _) * p = P)
    (g : ResColouring 4 (4 * r * P)) : #(missedSet g) * p ≤ r * P * (p + 1) := by
  set ψ := ZMod.castHom hpP (ZMod p)
  set F := fib hcop (missedSet g)
  have hsum := card_eq_sum_fib hcop (missedSet g)
  have hU : ∀ x, ψ x ≠ 0 → #(F x) ≤ r + 1 := fun x hx =>
    (card_le_card (fib_subset_nf hc2 hr hcop hpP hunitP hPodd g x hx)).trans (card_nf_le hc2)
  have hE : ∀ x, #(F x) ≤ 2 * r := fun x => by
    have := card_fib_le_half (dvd_mul_right 4 r) hcop g x
    rwa [Nat.mul_div_cancel_left r (by norm_num)] at this
  set Z : Finset (ZMod P) := {x | ψ x = 0}
  set Zc : Finset (ZMod P) := {x | ¬ ψ x = 0}
  have hZZc : #Z + #Zc = P := by
    rw [card_filter_add_card_filter_not, card_univ, ZMod.card]
  have hsplit : #(missedSet g) = ∑ x ∈ Zc, #(F x) + ∑ x ∈ Z, #(F x) := by
    rw [hsum, add_comm]; exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hZ' : #Z * p = P := hZ
  by_cases hcase : ∀ x, ψ x ≠ 0 → #(F x) ≤ r
  · have hS1 : ∑ x ∈ Zc, #(F x) ≤ #Zc * r := by
      exact (sum_le_card_nsmul _ _ _ fun x hx => hcase x (by simpa [Zc] using hx)).trans_eq (smul_eq_mul _ _)
    have hS2 : ∑ x ∈ Z, #(F x) ≤ #Z * (2 * r) := by
      exact (sum_le_card_nsmul _ _ _ fun x _ => hE x).trans_eq (smul_eq_mul _ _)
    have h6 : (#Zc + 2 * #Z) * r * p = r * P * (p + 1) := by
      have : #Zc = P - #Z := by omega
      rw [show #Zc + 2 * #Z = P + #Z by omega]
      calc (P + #Z) * r * p = r * (P * p) + r * (#Z * p) := by ring
        _ = r * P * (p + 1) := by rw [hZ']; ring
    calc #(missedSet g) * p ≤ (#Zc * r + #Z * (2 * r)) * p := by
          rw [hsplit]; exact Nat.mul_le_mul_right _ (add_le_add hS1 hS2)
      _ = (#Zc + 2 * #Z) * r * p := by ring
      _ = r * P * (p + 1) := h6
  · push Not at hcase
    obtain ⟨x0, hx0, hbig⟩ := hcase
    have hS1 : ∑ x ∈ Zc, #(F x) ≤ #Zc * (r + 1) := by
      exact (sum_le_card_nsmul _ _ _ fun x hx => hU x (by simpa [Zc] using hx)).trans_eq (smul_eq_mul _ _)
    have hS2 : ∑ x ∈ Z, #(F x) ≤ #Z * (r + 2) := by
      exact (sum_le_card_nsmul _ _ _ fun y hy => card_fib_zero_le hc2 hr hcop hpP hunitP hPodd g x0 hx0 hbig y
        (mem_filter.mp hy).2).trans_eq (smul_eq_mul _ _)
    have h7 : (#Zc * (r + 1) + #Z * (r + 2)) * p ≤ r * P * (p + 1) := by
      have e1 : #Zc * (r + 1) + #Z * (r + 2) = P * (r + 1) + #Z := by
        calc _ = (#Z + #Zc) * (r + 1) + #Z := by ring
          _ = P * (r + 1) + #Z := by rw [hZZc]
      rw [e1]
      calc (P * (r + 1) + #Z) * p = P * (r * p) + P * p + #Z * p := by ring
        _ = P * (r * p) + P * (p + 1) := by rw [hZ']; ring
        _ ≤ P * (r * p) + P * r := Nat.add_le_add_left (Nat.mul_le_mul_left _ hpr) _
        _ = r * P * (p + 1) := by ring
    calc #(missedSet g) * p ≤ (#Zc * (r + 1) + #Z * (r + 2)) * p := by
          rw [hsplit]; exact Nat.mul_le_mul_right _ (add_le_add hS1 hS2)
      _ ≤ r * P * (p + 1) := h7

end TwoPrimes

/-- **Theorem B for `M = 4 p^e r`** (P3 §2.2–2.3, C5): `p < r` odd primes, `e ≥ 1`. Every `4`-colouring of the
units mod `M` misses at most `(M/4)(1 + 1/p)` even classes, `#D(g) · 4p ≤ M (p + 1)`. -/
theorem theoremB_two_primes {M p e r : ℕ} [NeZero M] (hM : M = 4 * p ^ e * r) (hp : p.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hpr : p < r) (he : 1 ≤ e) (g : ResColouring 4 M) :
    #(missedSet g) * (4 * p) ≤ M * (p + 1) := by
  have hM' : M = 4 * r * p ^ e := by rw [hM]; ring
  subst hM'
  have : Fact r.Prime := ⟨hr⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (4 * r) := ⟨Nat.mul_ne_zero (by norm_num) hr.ne_zero⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr2 : r ≠ 2 := by omega
  have hc2 : Nat.Coprime 4 r := by
    have := Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2))
    simpa using this
  have hrodd : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  have hcop : (4 * r).Coprime (p ^ e) := by
    refine Nat.Coprime.mul_left ?_ ?_
    · have := Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
      exact Nat.Coprime.pow_right _ (by simpa using this)
    · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr (by omega))
  have hpP : p ∣ p ^ e := dvd_pow_self p (by omega)
  have hψ : ∀ x : ZMod (p ^ e), ZMod.castHom hpP (ZMod p) x = 0 ↔ p ∣ x.val := by
    intro x
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  have hunitP : ∀ x : ZMod (p ^ e), ZMod.castHom hpP (ZMod p) x ≠ 0 → IsUnit x := by
    intro x hx
    rw [ne_eq, hψ] at hx
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hx)))
  have hPodd : p ^ e % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two hp2).pow)
  have hZ : #({x : ZMod (p ^ e) | ZMod.castHom hpP (ZMod p) x = 0} : Finset _) * p = p ^ e := by
    simp_rw [hψ]
    rw [card_filter_val (fun n => p ∣ n)]
    have := card_range_modEq (p ^ e) p 0 hp.pos hpP
    simp_rw [Nat.modEq_zero_iff_dvd] at this
    rw [this, Nat.div_mul_cancel hpP]
  have := theoremB_two_crt hc2 hrodd hcop hpP hunitP hPodd (by omega) hZ g
  calc #(missedSet g) * (4 * p) = 4 * (#(missedSet g) * p) := by ring
    _ ≤ 4 * (r * p ^ e * (p + 1)) := Nat.mul_le_mul_left _ this
    _ = 4 * r * p ^ e * (p + 1) := by ring

/-- **Covered share for `M = 4 p^e r`**: every `4`-colouring covers at least `(1 - 1/p)/2` of the `M/2` even
classes, `M (p - 1) ≤ coverCount g · 4p`. -/
theorem coverCount_theoremB_two_primes {M p e r : ℕ} [NeZero M] (hM : M = 4 * p ^ e * r) (hp : p.Prime)
    (hr : r.Prime) (hp2 : p ≠ 2) (hpr : p < r) (he : 1 ≤ e) (g : ResColouring 4 M) :
    M * (p - 1) ≤ coverCount g * (4 * p) := by
  have hB := theoremB_two_primes hM hp hr hp2 hpr he g
  have hsum := coverCount_add_missed g
  have h2 : 2 ∣ M := ⟨2 * p ^ e * r, by rw [hM]; ring⟩
  rw [card_evenClasses_eq h2] at hsum
  obtain ⟨q, rfl⟩ := h2
  have : (2 * q) / 2 = q := by omega
  rw [this] at hsum
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

end RamseyGoldbach
