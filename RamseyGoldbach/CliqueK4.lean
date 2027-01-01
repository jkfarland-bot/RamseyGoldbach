/-
Copyright (c) 2027. Released under Apache 2.0 license.
AI disclosure: written by Claude (Anthropic), Lean seat L2, round lean1 (1 Jan 2027).
-/
module

public import RamseyGoldbach.CliqueRelax

@[expose] public section

/-!
# Three colours, one odd prime: `m₃(2^a p^e) = 1/2` in residue form

Source: `p1/P3/RESULT.md` §2.4 (Claim K4-a with Lemma 2'), refereed in `p1/VP/REPORT.md` §1.

`K4_one_prime`: for `M = 2^a p^e` (`p` an odd prime, `a ≥ 2`, `e ≥ 1`) every `3`-colouring `g` of `U_M` misses at
most `M/4` even classes, `#D(g) · 4 ≤ M`; equivalently (`coverCount_K4_one_prime`) it covers at least half of the
`M/2` even classes, `M ≤ 4 · coverCount g`.

Only two properties of the missed set `N = D(g)` are used: it avoids `2 U_M`, and it is `K₄`-free
(`missed_no_clique'` with `k = 3`). The proof below is a streamlined version of P3's K4-a + triple reduction:
write `ZMod M ≅ ZMod 2^a × ZMod p^e` and `N_x ⊆ ZMod 2^a` for the fibre over `x ∈ ZMod p^e`.
* every fibre lies in the even classes (`≤ 2^(a-1)` elements); a fibre over a unit `x` lies in `4ℤ` (`≤ 2^(a-2)`),
  since `(c, x)` with `c ≡ 2 mod 4` is `2·unit`;
* (K4-a core, `core_K4`) if `s, t` are units mod `p^e` and `|N_{2s}| + |N_{2t}| > 2^(a-2)`, then
  `|N_{s+t}| ≤ 2^(a-2)` (otherwise a `K₄` `(g₁,s), (g₂,s), (d₁,t), (d₂,t)` exists, found by three pigeonholes);
* if no fibre exceeds `2^(a-2)` we are done; if `|N_{y₀}| > 2^(a-2)` (`p ∣ y₀`), then for every unit `x`,
  `|N_x| + |N_{2y₀ - x}| ≤ 2^(a-2)`, and summing gives `2|N| ≤ (P - P/p) h + 4 (P/p) h ≤ 2 P h` (`p ≥ 3`).

Residue form only; nothing here is a statement about `θ₃`.
-/

namespace RamseyGoldbach

open Finset

section TwoAdic

variable {A : ℕ} [NeZero A]

/-- The class mod `4` of a class mod `A` (`4 ∣ A`). -/
def mod4 (hA : 4 ∣ A) : ZMod A →+* ZMod 4 := ZMod.castHom hA (ZMod 4)

theorem mod4_eq (hA : 4 ∣ A) (c : ZMod A) : mod4 hA c = ((c.val : ℕ) : ZMod 4) := by
  rw [mod4, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem mod4_eq_iff (hA : 4 ∣ A) (c : ZMod A) (r : ℕ) :
    mod4 hA c = ((r : ℕ) : ZMod 4) ↔ c.val % 4 = r % 4 := by
  rw [mod4_eq, ZMod.natCast_eq_natCast_iff']

theorem card_mod4 (hA : 4 ∣ A) (r : ℕ) : #{c : ZMod A | mod4 hA c = ((r : ℕ) : ZMod 4)} = A / 4 := by
  simp_rw [mod4_eq_iff]
  rw [card_filter_val (fun n => n % 4 = r % 4)]
  exact card_range_modEq A 4 r (by norm_num) hA

theorem card_mod4_zero (hA : 4 ∣ A) : #{c : ZMod A | mod4 hA c = 0} = A / 4 := by
  simpa using card_mod4 hA 0

theorem card_mod4_two (hA : 4 ∣ A) : #{c : ZMod A | mod4 hA c = 2} = A / 4 := by
  simpa using card_mod4 hA 2

/-- A class `≡ 2 mod 4` is `g + g`. -/
theorem exists_half_mod4 (hA : 4 ∣ A) (m : ZMod A) (hm : mod4 hA m = 2) : ∃ g : ZMod A, g + g = m := by
  have h := (mod4_eq_iff hA m 2).mp (by simpa using hm)
  refine ⟨((m.val / 2 : ℕ) : ZMod A), ?_⟩
  rw [← Nat.cast_add, show m.val / 2 + m.val / 2 = m.val by omega, ZMod.natCast_zmod_val]

/-- For `A = 2^a`, an odd class is a unit. -/
theorem isUnit_of_mod4 {a : ℕ} (hA2 : A = 2 ^ a) (hA : 4 ∣ A) (c : ZMod A)
    (hc : mod4 hA c = 1 ∨ mod4 hA c = 3) : IsUnit c := by
  have hodd : c.val % 2 = 1 := by
    rcases hc with h | h
    · have := (mod4_eq_iff hA c 1).mp (by simpa using h); omega
    · have := (mod4_eq_iff hA c 3).mp (by simpa using h); omega
  rw [← ZMod.natCast_zmod_val c, ZMod.isUnit_iff_coprime]
  subst hA2
  exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))

/-- Pigeonhole: two subsets of `S` with total size `> #S` meet. -/
theorem inter_nonempty_of_card {α : Type*} [DecidableEq α] (X Y S : Finset α) (hX : X ⊆ S) (hY : Y ⊆ S)
    (h : #S < #X + #Y) : (X ∩ Y).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have h1 := card_union_add_card_inter X Y
  rw [hne, card_empty, add_zero] at h1
  have := card_le_card (union_subset hX hY)
  omega

/-- **K4-a core** (`P3` §2.4). Let `N₊, N₋ ⊆ 4ℤ/A` and `N₀ ⊆ 2ℤ/A`. If no four units `g₁, g₂, d₁, d₂` have
`g₁ + g₂ ∈ N₊`, `d₁ + d₂ ∈ N₋` and all four cross sums `gᵢ + dⱼ ∈ N₀`, then `|N₊| + |N₋| ≤ A/4` or `|N₀| ≤ A/4`. -/
theorem core_K4 (hA : 4 ∣ A) (hunit : ∀ c : ZMod A, mod4 hA c = 1 ∨ mod4 hA c = 3 → IsUnit c)
    (Np Nm N0 : Finset (ZMod A))
    (hNp : ∀ c ∈ Np, mod4 hA c = 0) (hNm : ∀ c ∈ Nm, mod4 hA c = 0)
    (hN0 : ∀ c ∈ N0, mod4 hA c = 0 ∨ mod4 hA c = 2)
    (hK : ∀ g1 g2 d1 d2 : ZMod A, IsUnit g1 → IsUnit g2 → IsUnit d1 → IsUnit d2 →
      g1 + g2 ∈ Np → d1 + d2 ∈ Nm → g1 + d1 ∈ N0 → g1 + d2 ∈ N0 → g2 + d1 ∈ N0 → g2 + d2 ∈ N0 → False) :
    #Np + #Nm ≤ A / 4 ∨ #N0 ≤ A / 4 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  set φ := mod4 hA
  set H : Finset (ZMod A) := {c | φ c = 0} with hH
  set H2 : Finset (ZMod A) := {c | φ c = 2} with hH2
  have cH : #H = A / 4 := card_mod4_zero hA
  have cH2 : #H2 = A / 4 := card_mod4_two hA
  set C := N0.filter (fun c => φ c = 0) with hC
  set D := N0.filter (fun c => ¬ φ c = 0) with hD
  have hCD : #C + #D = #N0 := card_filter_add_card_filter_not _
  have hDm : ∀ d ∈ D, φ d = 2 := by
    intro d hd
    obtain ⟨hd0, hd1⟩ := mem_filter.mp hd
    exact (hN0 d hd0).resolve_left hd1
  have hCm : ∀ c ∈ C, φ c = 0 := fun c hc => (mem_filter.mp hc).2
  have hCne : C.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : D ⊆ H2 := fun d hd => by simpa [hH2] using hDm d hd
    have := card_le_card this
    rw [hne, card_empty] at hCD
    omega
  have hDne : D.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : C ⊆ H := fun c hc => by simpa [hH] using hCm c hc
    have := card_le_card this
    rw [hne, card_empty] at hCD
    omega
  obtain ⟨c0, hc0⟩ := hCne
  obtain ⟨d0, hd0⟩ := hDne
  -- first pigeonhole: `T = c0 + c1 = d0 + d1`
  have hX : C.image (c0 + ·) ⊆ H := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    simp [hH, map_add, hCm c0 hc0, hCm c hc]
  have hY : D.image (d0 + ·) ⊆ H := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    have : (2 : ZMod 4) + 2 = 0 := by decide
    simp [hH, map_add, hDm d0 hd0, hDm d hd, this]
  have hXY := inter_nonempty_of_card _ _ H hX hY (by
    rw [card_image_of_injective _ (add_right_injective c0), card_image_of_injective _ (add_right_injective d0)]
    omega)
  obtain ⟨T, hT⟩ := hXY
  obtain ⟨hT1, hT2⟩ := mem_inter.mp hT
  obtain ⟨c1, hc1, hc1T⟩ := mem_image.mp hT1
  obtain ⟨d1, hd1, hd1T⟩ := mem_image.mp hT2
  have hφT : φ T = 0 := by rw [← hc1T, map_add, hCm c0 hc0, hCm c1 hc1, add_zero]
  -- second pigeonhole: `σ + τ = T`
  have hY' : Nm.image (T - ·) ⊆ H := by
    intro x hx
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hx
    simp [hH, map_sub, hφT, hNm τ hτ]
  have hNpH : Np ⊆ H := fun c hc => by simpa [hH] using hNp c hc
  obtain ⟨σ, hσ⟩ := inter_nonempty_of_card _ _ H hNpH hY' (by
    rw [card_image_of_injective _ (sub_right_injective)]; omega)
  obtain ⟨hσp, hσ2⟩ := mem_inter.mp hσ
  obtain ⟨τ, hτ, hτσ⟩ := mem_image.mp hσ2
  -- the four vertices
  have hm : φ (c0 + d0 - τ) = 2 := by
    rw [map_sub, map_add, hCm c0 hc0, hDm d0 hd0, hNm τ hτ]; decide
  obtain ⟨g1, hg1⟩ := exists_half_mod4 hA _ hm
  have hv : φ g1 = 1 ∨ φ g1 = 3 := by
    have h := hm
    rw [← hg1, map_add] at h
    generalize φ g1 = v at h ⊢
    revert v; decide
  have hφ1 : φ (c0 - g1) = 1 ∨ φ (c0 - g1) = 3 := by
    rw [map_sub, hCm c0 hc0]; rcases hv with h | h <;> rw [h] <;> decide
  have hφ2 : φ (d0 - g1) = 1 ∨ φ (d0 - g1) = 3 := by
    rw [map_sub, hDm d0 hd0]; rcases hv with h | h <;> rw [h] <;> decide
  have hφ3 : φ (σ - g1) = 1 ∨ φ (σ - g1) = 3 := by
    rw [map_sub, hNp σ hσp]; rcases hv with h | h <;> rw [h] <;> decide
  refine hK g1 (σ - g1) (c0 - g1) (d0 - g1) (hunit _ hv) (hunit _ hφ3) (hunit _ hφ1) (hunit _ hφ2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [show g1 + (σ - g1) = σ by ring]; exact hσp
  · rw [show c0 - g1 + (d0 - g1) = τ by linear_combination -hg1]; exact hτ
  · rw [show g1 + (c0 - g1) = c0 by ring]; exact (mem_filter.mp hc0).1
  · rw [show g1 + (d0 - g1) = d0 by ring]; exact (mem_filter.mp hd0).1
  · rw [show σ - g1 + (c0 - g1) = d1 by linear_combination -hg1 - hτσ - hd1T]; exact (mem_filter.mp hd1).1
  · rw [show σ - g1 + (d0 - g1) = c1 by linear_combination -hg1 - hτσ - hc1T]; exact (mem_filter.mp hc1).1

end TwoAdic

set_option linter.unusedSectionVars false

section Product

variable {A P p : ℕ} [NeZero A] [NeZero P] [NeZero (A * P)]

theorem crt_fst (hcop : A.Coprime P) (z : ZMod (A * P)) :
    (ZMod.chineseRemainder hcop z).1 = (z.val : ZMod A) := by
  change (ZMod.castHom (show A.lcm P ∣ A * P by simp [Nat.lcm_dvd_iff]) (ZMod A × ZMod P) z).1 = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, Prod.fst_natCast]

/-- The unit of `ZMod (A * P)` with CRT coordinates `(c, x)`. -/
noncomputable def crtUnit (hcop : A.Coprime P) {c : ZMod A} {x : ZMod P} (hc : IsUnit c) (hx : IsUnit x) :
    (ZMod (A * P))ˣ :=
  ((show IsUnit ((c, x) : ZMod A × ZMod P) from Prod.isUnit_iff.mpr ⟨hc, hx⟩).map
    (ZMod.chineseRemainder hcop).symm).unit

theorem crtUnit_coe (hcop : A.Coprime P) {c : ZMod A} {x : ZMod P} (hc : IsUnit c) (hx : IsUnit x) :
    ((crtUnit hcop hc hx : (ZMod (A * P))ˣ) : ZMod (A * P)) = (ZMod.chineseRemainder hcop).symm (c, x) := by
  simp [crtUnit]

theorem crt_symm_add (hcop : A.Coprime P) (c c' : ZMod A) (x x' : ZMod P) :
    (ZMod.chineseRemainder hcop).symm (c, x) + (ZMod.chineseRemainder hcop).symm (c', x') =
      (ZMod.chineseRemainder hcop).symm (c + c', x + x') := by
  rw [← map_add]; rfl

/-- The fibre of a set of classes mod `A * P` over `x ∈ ZMod P`, as a set of classes mod `A`. -/
noncomputable def fib (hcop : A.Coprime P) (N : Finset (ZMod (A * P))) (x : ZMod P) : Finset (ZMod A) :=
  {c | (ZMod.chineseRemainder hcop).symm (c, x) ∈ N}

theorem card_eq_sum_fib (hcop : A.Coprime P) (N : Finset (ZMod (A * P))) :
    #N = ∑ x : ZMod P, #(fib hcop N x) := by
  classical
  set e := ZMod.chineseRemainder hcop
  have h1 : #N = #({w : ZMod A × ZMod P | e.symm w ∈ N} : Finset _) := by
    refine card_bij (fun z _ => e z) (fun z hz => ?_) (fun z _ z' _ h => e.injective h) (fun w hw => ?_)
    · simpa using hz
    · exact ⟨e.symm w, by simpa using hw, by simp⟩
  rw [h1, card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fib, card_filter]

/-- Halving in `ZMod P`, `P` odd. -/
theorem exists_half_odd (hP : P % 2 = 1) (x : ZMod P) : ∃ s : ZMod P, s + s = x := by
  refine ⟨((x.val * ((P + 1) / 2) : ℕ) : ZMod P), ?_⟩
  rw [← Nat.cast_add, show x.val * ((P + 1) / 2) + x.val * ((P + 1) / 2) = x.val + x.val * P by
    have : (P + 1) / 2 + (P + 1) / 2 = P + 1 := by omega
    rw [← Nat.mul_add, this, Nat.mul_add, Nat.mul_one, Nat.add_comm]]
  simp

/-- Every fibre of the missed set lies in the even classes mod `A`. -/
theorem fib_even (hA4 : 4 ∣ A) (hcop : A.Coprime P) {k : ℕ} (g : ResColouring k (A * P)) (x : ZMod P) (c : ZMod A)
    (hc : c ∈ fib hcop (missedSet g) x) : mod4 hA4 c = 0 ∨ mod4 hA4 c = 2 := by
  set z := (ZMod.chineseRemainder hcop).symm (c, x)
  have hz : z ∈ missedSet g := (mem_filter.mp hc).2
  have hev : Even z.val := by
    have := (mem_filter.mp hz).1; simpa [evenClasses] using this
  have hcz : c = (z.val : ZMod A) := by
    rw [← crt_fst hcop z]; simp [z]
  obtain ⟨m, hm⟩ := hev
  rw [hcz, map_natCast, hm, Nat.cast_add]
  generalize ((m : ℕ) : ZMod 4) = v
  revert v; decide

theorem half_unit (hpP : p ∣ P)
    (hunitP : ∀ x : ZMod P, ZMod.castHom hpP (ZMod p) x ≠ 0 → IsUnit x) (hPodd : P % 2 = 1) (x : ZMod P) (hx : ZMod.castHom hpP (ZMod p) x ≠ 0) :
    ∃ s : ZMod P, s + s = x ∧ IsUnit s ∧ ZMod.castHom hpP (ZMod p) s ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_half_odd hPodd x
  have hs0 : ZMod.castHom hpP (ZMod p) s ≠ 0 := by
    intro h0; apply hx; rw [← hs, map_add, h0, add_zero]
  exact ⟨s, hs, hunitP s hs0, hs0⟩

/-- A fibre over a unit lies in `4ℤ/A`. -/
theorem fib_unit (hA4 : 4 ∣ A) (hunitA : ∀ c : ZMod A, mod4 hA4 c = 1 ∨ mod4 hA4 c = 3 → IsUnit c)
    (hcop : A.Coprime P) (hpP : p ∣ P)
    (hunitP : ∀ x : ZMod P, ZMod.castHom hpP (ZMod p) x ≠ 0 → IsUnit x) (hPodd : P % 2 = 1) {k : ℕ} (g : ResColouring k (A * P)) (x : ZMod P) (hx : ZMod.castHom hpP (ZMod p) x ≠ 0)
    (c : ZMod A) (hc : c ∈ fib hcop (missedSet g) x) : mod4 hA4 c = 0 := by
  rcases fib_even hA4 hcop g x c hc with h | h
  · exact h
  · exfalso
    obtain ⟨g0, hg0⟩ := exists_half_mod4 hA4 c h
    have hv : mod4 hA4 g0 = 1 ∨ mod4 hA4 g0 = 3 := by
      have h' := h
      rw [← hg0, map_add] at h'
      generalize mod4 hA4 g0 = v at h' ⊢
      revert v; decide
    obtain ⟨s, hs, hsu, -⟩ := half_unit hpP hunitP hPodd x hx
    have := two_unit_not_missed g (crtUnit hcop (hunitA g0 hv) hsu)
    rw [crtUnit_coe, crt_symm_add, hg0, hs] at this
    exact this (mem_filter.mp hc).2

theorem card_fib_le_quarter (hA4 : 4 ∣ A) (hunitA : ∀ c : ZMod A, mod4 hA4 c = 1 ∨ mod4 hA4 c = 3 → IsUnit c)
    (hcop : A.Coprime P) (hpP : p ∣ P)
    (hunitP : ∀ x : ZMod P, ZMod.castHom hpP (ZMod p) x ≠ 0 → IsUnit x) (hPodd : P % 2 = 1) {k : ℕ} (g : ResColouring k (A * P)) (x : ZMod P)
    (hx : ZMod.castHom hpP (ZMod p) x ≠ 0) : #(fib hcop (missedSet g) x) ≤ A / 4 := by
  rw [← card_mod4_zero hA4]
  exact card_le_card fun c hc => by simpa using fib_unit hA4 hunitA hcop hpP hunitP hPodd g x hx c hc

theorem card_fib_le_half (hA4 : 4 ∣ A) (hcop : A.Coprime P) {k : ℕ} (g : ResColouring k (A * P)) (x : ZMod P) :
    #(fib hcop (missedSet g) x) ≤ 2 * (A / 4) := by
  have hsub : fib hcop (missedSet g) x ⊆
      ({c : ZMod A | mod4 hA4 c = 0} : Finset _) ∪ ({c : ZMod A | mod4 hA4 c = 2} : Finset _) := by
    intro c hc
    rcases fib_even hA4 hcop g x c hc with h | h <;> simp [h]
  have := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_mod4_zero, card_mod4_two] at this
  omega

/-- The `K₄` from Lemma 1 (`k = 3`) in CRT coordinates. -/
theorem noK4_fib (hcop : A.Coprime P) (g : ResColouring 3 (A * P)) (s t : ZMod P) (hs : IsUnit s) (ht : IsUnit t) :
    ∀ g1 g2 d1 d2 : ZMod A, IsUnit g1 → IsUnit g2 → IsUnit d1 → IsUnit d2 →
      g1 + g2 ∈ fib hcop (missedSet g) (s + s) → d1 + d2 ∈ fib hcop (missedSet g) (t + t) →
      g1 + d1 ∈ fib hcop (missedSet g) (s + t) → g1 + d2 ∈ fib hcop (missedSet g) (s + t) →
      g2 + d1 ∈ fib hcop (missedSet g) (s + t) → g2 + d2 ∈ fib hcop (missedSet g) (s + t) → False := by
  intro g1 g2 d1 d2 hg1 hg2 hd1 hd2 h12 h34 h13 h14 h23 h24
  simp only [fib, mem_filter, mem_univ, true_and] at h12 h34 h13 h14 h23 h24
  refine missed_no_clique' g ![crtUnit hcop hg1 hs, crtUnit hcop hg2 hs, crtUnit hcop hd1 ht,
    crtUnit hcop hd2 ht] ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
    simp [crtUnit_coe, crt_symm_add] <;>
    first
    | assumption
    | (rwa [add_comm g2 g1, add_comm s s])
    | (rwa [add_comm d2 d1])
    | (rwa [add_comm d1 g1, add_comm t s])
    | (rwa [add_comm d2 g1, add_comm t s])
    | (rwa [add_comm d1 g2, add_comm t s])
    | (rwa [add_comm d2 g2, add_comm t s])

/-- **Three colours, general CRT form.** Let `4 ∣ A` with every odd class mod `A` a unit, `P` odd, coprime to `A`,
`p ≥ 3` with `p ∣ P`, every class mod `P` not `≡ 0 mod p` a unit, and exactly `P/p` classes mod `P` divisible
by `p`. Then every `3`-colouring of the units mod `A P` misses at most `A P / 4` even classes. -/
theorem K4_crt (hA4 : 4 ∣ A) (hunitA : ∀ c : ZMod A, mod4 hA4 c = 1 ∨ mod4 hA4 c = 3 → IsUnit c)
    (hcop : A.Coprime P) (hpP : p ∣ P)
    (hunitP : ∀ x : ZMod P, ZMod.castHom hpP (ZMod p) x ≠ 0 → IsUnit x) (hPodd : P % 2 = 1)
    (hp3 : 3 ≤ p) (hZ : #({x : ZMod P | ZMod.castHom hpP (ZMod p) x = 0} : Finset _) * p = P)
    (g : ResColouring 3 (A * P)) : #(missedSet g) * 4 ≤ A * P := by
  set ψ := ZMod.castHom hpP (ZMod p)
  set F := fib hcop (missedSet g)
  set h := A / 4 with hh
  have hA : A = 4 * h := by omega
  have hsum := card_eq_sum_fib hcop (missedSet g)
  have hU : ∀ x, ψ x ≠ 0 → #(F x) ≤ h := fun x hx =>
    card_fib_le_quarter hA4 hunitA hcop hpP hunitP hPodd g x hx
  have hE : ∀ x, #(F x) ≤ 2 * h := fun x => card_fib_le_half hA4 hcop g x
  by_cases hcase : ∀ y, ψ y = 0 → #(F y) ≤ h
  · -- no fibre exceeds `h`
    have : #(missedSet g) ≤ ∑ _x : ZMod P, h := by
      rw [hsum]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : ψ x = 0
      · exact hcase x hx
      · exact hU x hx
    rw [sum_const, card_univ, ZMod.card, smul_eq_mul] at this
    have hAP : A * P = 4 * (h * P) := by rw [hA]; ring
    nlinarith
  · push Not at hcase
    obtain ⟨y0, hy0, hy0big⟩ := hcase
    -- pairing `x ↔ 2 y0 - x` on the units
    have hpair : ∀ x, ψ x ≠ 0 → #(F x) + #(F (y0 + y0 - x)) ≤ h := by
      intro x hx
      obtain ⟨s, hs, hsu, hs0⟩ := half_unit hpP hunitP hPodd x hx
      have ht0 : ψ (y0 - s) ≠ 0 := by
        rw [map_sub, hy0, zero_sub, neg_ne_zero]; exact hs0
      have hcore := core_K4 hA4 hunitA (F (s + s)) (F ((y0 - s) + (y0 - s))) (F (s + (y0 - s)))
        (fun c hc => fib_unit hA4 hunitA hcop hpP hunitP hPodd g _ (by rw [hs]; exact hx) c hc)
        (fun c hc => fib_unit hA4 hunitA hcop hpP hunitP hPodd g _
          (by rw [show y0 - s + (y0 - s) = y0 + y0 - x by rw [← hs]; ring, map_sub, map_add, hy0,
            zero_add, zero_sub, neg_ne_zero]; exact hx) c hc)
        (fun c hc => fib_even hA4 hcop g _ c hc)
        (noK4_fib hcop g s (y0 - s) hsu (hunitP _ ht0))
      rw [hs, show s + (y0 - s) = y0 by ring, show y0 - s + (y0 - s) = y0 + y0 - x by
        rw [← hs]; ring] at hcore
      omega
    set Z : Finset (ZMod P) := {x | ψ x = 0}
    set Zc : Finset (ZMod P) := {x | ¬ ψ x = 0}
    have hZZc : #Z + #Zc = P := by
      rw [card_filter_add_card_filter_not, card_univ, ZMod.card]
    have hsplit : #(missedSet g) = ∑ x ∈ Zc, #(F x) + ∑ x ∈ Z, #(F x) := by
      rw [hsum, add_comm]; exact (sum_filter_add_sum_filter_not _ _ _).symm
    have hS2 : ∑ x ∈ Z, #(F x) ≤ #Z * (2 * h) := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun x _ => hE x
    have hrefl : ∑ x ∈ Zc, #(F (y0 + y0 - x)) = ∑ x ∈ Zc, #(F x) := by
      refine sum_nbij' (fun x => y0 + y0 - x) (fun x => y0 + y0 - x) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Zc, mem_filter, mem_univ, true_and, ] at hx ⊢
        rw [map_sub, map_add, hy0, zero_add, zero_sub, neg_eq_zero]; exact hx
      · intro x hx
        simp only [Zc, mem_filter, mem_univ, true_and, ] at hx ⊢
        rw [map_sub, map_add, hy0, zero_add, zero_sub, neg_eq_zero]; exact hx
      · intro x _; ring
      · intro x _; ring
      · intro x _; rfl
    have hS1 : 2 * ∑ x ∈ Zc, #(F x) ≤ #Zc * h := by
      have : ∑ x ∈ Zc, (#(F x) + #(F (y0 + y0 - x))) ≤ ∑ _x ∈ Zc, h :=
        sum_le_sum fun x hx => hpair x (by simpa [Zc] using hx)
      rw [sum_add_distrib, hrefl, sum_const, smul_eq_mul] at this
      omega
    have hZ' : #Z * p = P := hZ
    have hAP : A * P = 4 * (h * P) := by rw [hA]; ring
    have h3 : 3 * #Z ≤ P := by
      have := Nat.mul_le_mul_left #Z hp3
      linarith
    have h4 : 3 * #Z * h ≤ P * h := Nat.mul_le_mul_right _ h3
    have h5 : (#Z + #Zc) * h = P * h := by rw [hZZc]
    nlinarith

/-- **`m₃(2^a p^e) = 1/2` in residue form** (P3 §2.4, K4-a with Lemma 2'). For `M = 2^a p^e` with `p` an odd prime,
`a ≥ 2`, `e ≥ 1`, every `3`-colouring of the units mod `M` misses at most `M/4` even classes. -/
theorem K4_one_prime {a e p M : ℕ} [NeZero M] (hM : M = 2 ^ a * p ^ e) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 2 ≤ a) (he : 1 ≤ e) (g : ResColouring 3 M) : #(missedSet g) * 4 ≤ M := by
  subst hM
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hA4 : 4 ∣ 2 ^ a := by have h := pow_dvd_pow 2 ha; norm_num at h; exact h
  have hcop : (2 ^ a).Coprime (p ^ e) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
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
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hZ : #({x : ZMod (p ^ e) | ZMod.castHom hpP (ZMod p) x = 0} : Finset _) * p = p ^ e := by
    simp_rw [hψ]
    rw [card_filter_val (fun n => p ∣ n)]
    have := card_range_modEq (p ^ e) p 0 hp.pos hpP
    simp_rw [Nat.modEq_zero_iff_dvd] at this
    rw [this, Nat.div_mul_cancel hpP]
  exact K4_crt hA4 (isUnit_of_mod4 rfl hA4) hcop hpP hunitP hPodd hp3 hZ g

/-- **Covered share, three colours, `M = 2^a p^e`**: every `3`-colouring covers at least half of the `M/2` even
classes, `M ≤ 4 · coverCount g`. -/
theorem coverCount_K4_one_prime {a e p M : ℕ} [NeZero M] (hM : M = 2 ^ a * p ^ e) (hp : p.Prime)
    (hp2 : p ≠ 2) (ha : 2 ≤ a) (he : 1 ≤ e) (g : ResColouring 3 M) : M ≤ 4 * coverCount g := by
  have hB := K4_one_prime hM hp hp2 ha he g
  have hsum := coverCount_add_missed g
  have h2 : 2 ∣ M := by
    rw [hM]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  rw [card_evenClasses_eq h2] at hsum
  omega

end Product

end RamseyGoldbach
