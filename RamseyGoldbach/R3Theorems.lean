module

public import RamseyGoldbach.R3Smooth
public import RamseyGoldbach.TheoremT

@[expose] public section

/-!
# `R3` on the moduli `2^a · N'` with `N'/φ(N') ≤ 3/2` (`p1/P2/RESULT.md`, Theorems 1 and 2)

AI disclosure: written by Claude (Anthropic).

`R3(M)`: every 3-colouring `g : ResColouring 3 M` of the units mod `M` leaves at most `M/4` even classes
uncovered, i.e. `4 · |missedSet g| ≤ M` (equivalently: it covers at least half of the `M/2` even classes).

* `r3_two_pow_mul` (Theorem 2 of `P2`): `R3(2^a N')` for all `a ≥ 2` and odd `N'` with `2N' ≤ 3φ(N')`.
* `r3_three_mul_two_pow` (Theorem 1): `R3(3 · 2^a)` for all `a ≥ 2`.
* `r3_two_pow`: `R3(2^a)` for all `a ≥ 2`.
* `r3_two_pow_mul_three_pow` (Corollary): `R3(2^a 3^b)` for all `a ≥ 2`, `b ≥ 0`.

The Chinese remainder theorem `ZMod (2^a N') ≃+* ZMod 2^a × ZMod N'` turns `g` into `G(x, v)` and the covered
even classes `c` into the pairs `((e c).1, (e c).2)` with `(e c).1 ∈ Hit G (e c).2`; `fibre_bound`
(`R3Smooth.lean`) does the rest.
-/

namespace RamseyGoldbach.R3

open Finset

section transfer

variable {a N : ℕ} [NeZero N] (hcop : Nat.Coprime (2 ^ a) N)

/-- The colouring `G(x, v) = g(e⁻¹(x, v))` of pairs (units only matter). -/
noncomputable def pairCol (g : ResColouring 3 (2 ^ a * N)) : ZMod (2 ^ a) → ZMod N → Fin 3 :=
  fun x v => if h : IsUnit ((ZMod.chineseRemainder hcop).symm (x, v)) then g h.unit else 0

theorem pairCol_apply (g : ResColouring 3 (2 ^ a * N)) (x : (ZMod (2 ^ a * N))ˣ) :
    pairCol hcop g (ZMod.chineseRemainder hcop x).1 (ZMod.chineseRemainder hcop x).2 = g x := by
  have h : IsUnit ((ZMod.chineseRemainder hcop).symm
      ((ZMod.chineseRemainder hcop x).1, (ZMod.chineseRemainder hcop x).2)) := by
    simp
  simp only [pairCol, h, ↓reduceDIte]
  congr 1
  ext
  simp

theorem isCovered_iff_hit (g : ResColouring 3 (2 ^ a * N)) (c : ZMod (2 ^ a * N)) :
    IsCovered g c ↔
      (ZMod.chineseRemainder hcop c).1 ∈ Hit (pairCol hcop g) (ZMod.chineseRemainder hcop c).2 := by
  classical
  constructor
  · rintro ⟨x, y, hxy, hg⟩
    have hx : IsUnit ((ZMod.chineseRemainder hcop) x) := x.isUnit.map (ZMod.chineseRemainder hcop)
    have hy : IsUnit ((ZMod.chineseRemainder hcop) y) := y.isUnit.map (ZMod.chineseRemainder hcop)
    rw [Prod.isUnit_iff] at hx hy
    have hc : (ZMod.chineseRemainder hcop) c = (ZMod.chineseRemainder hcop) x + (ZMod.chineseRemainder hcop) y := by rw [← hxy, map_add]
    simp only [Hit, mem_filter, mem_univ, true_and]
    refine ⟨((ZMod.chineseRemainder hcop) x).2, ((ZMod.chineseRemainder hcop) y).2, hx.2, hy.2, by rw [hc]; rfl, ?_⟩
    refine mem_Xs.mpr ⟨((ZMod.chineseRemainder hcop) x).1, ((ZMod.chineseRemainder hcop) y).1, hx.1, hy.1, by rw [hc]; rfl, ?_⟩
    rw [pairCol_apply, pairCol_apply, hg]
  · intro h
    simp only [Hit, mem_filter, mem_univ, true_and] at h
    obtain ⟨v, w, hv, hw, hvw, hs⟩ := h
    obtain ⟨x, y, hx, hy, hxy, hG⟩ := mem_Xs.mp hs
    have hX : IsUnit ((ZMod.chineseRemainder hcop).symm (x, v)) := by
      rw [← isUnit_map_iff (ZMod.chineseRemainder hcop), RingEquiv.apply_symm_apply, Prod.isUnit_iff]; exact ⟨hx, hv⟩
    have hY : IsUnit ((ZMod.chineseRemainder hcop).symm (y, w)) := by
      rw [← isUnit_map_iff (ZMod.chineseRemainder hcop), RingEquiv.apply_symm_apply, Prod.isUnit_iff]; exact ⟨hy, hw⟩
    refine ⟨hX.unit, hY.unit, ?_, ?_⟩
    · simp only [IsUnit.unit_spec]
      apply (ZMod.chineseRemainder hcop).injective
      rw [map_add, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, Prod.mk_add_mk, hxy, hvw]
    · simpa only [pairCol, hX, hY, ↓reduceDIte] using hG

end transfer

/-- **Theorem 2** (`p1/P2/RESULT.md` §2): for `a ≥ 2` and odd `N` with `N/φ(N) ≤ 3/2` (stated as
`2N ≤ 3φ(N)`), every 3-colouring of the units mod `M = 2^a N` leaves at most `M/4` even classes uncovered. -/
theorem r3_two_pow_mul (a N : ℕ) (ha : 2 ≤ a) (hN : Odd N) (hφ : 2 * N ≤ 3 * Nat.totient N)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ a * N) (g : ResColouring 3 M) : 4 * #(missedSet g) ≤ M := by
  classical
  subst hM
  have : NeZero N := ⟨by rintro rfl; exact absurd hN (by decide)⟩
  have hcop : Nat.Coprime (2 ^ a) N := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hN)
  have hc2 : Nat.Coprime 2 N := Nat.coprime_two_left.mpr hN
  set e := ZMod.chineseRemainder hcop with he
  have h2M : 2 ∣ 2 ^ a * N := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) N
  have hE : ∀ c : ZMod (2 ^ a * N), c ∈ evenClasses (2 ^ a * N) ↔ (e c).1 ∈ Box.evensF (ZMod (2 ^ a)) :=
    fun c => by
      have : c ∈ evenClasses (2 ^ a * N) ↔ Even c.val := by simp [evenClasses]
      rw [this, even_val_iff h2M, Box.mem_evensF_map e, Box.evensF_prod, mem_product, evensF_odd' hc2]
      simp
  have hcardE : #(evenClasses (2 ^ a * N)) = 2 ^ (a - 1) * N := by
    have : evenClasses (2 ^ a * N) = Box.evensF (ZMod (2 ^ a * N)) := by
      ext c; rw [← even_val_iff h2M]; simp [evenClasses]
    rw [this, Box.card_evensF_map e, Box.evensF_prod, card_product, evensF_odd' hc2, card_univ,
      ZMod.card, Box.card_evensF_two a ha]
  -- covered classes are even
  have hcovE : ∀ c, IsCovered g c → c ∈ evenClasses (2 ^ a * N) := fun c hc => by
    rw [isCovered_iff_hit hcop] at hc
    simp only [Hit, mem_filter, mem_univ, true_and] at hc
    obtain ⟨v, w, -, -, -, hs⟩ := hc
    rw [hE, Box.mem_evensF_two a ha]
    exact not_isUnit_of_mem_Xs ha hs
  have hcov : coverCount g = ∑ t : ZMod N, #(Hit (pairCol hcop g) t) := by
    have h1 : coverCount g = #(univ.filter (fun c : ZMod (2 ^ a * N) => IsCovered g c)) := by
      unfold coverCount
      congr 1
      ext c
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hcovE c h, h⟩⟩
    have h2 : #(univ.filter (fun c : ZMod (2 ^ a * N) => IsCovered g c)) =
        #(univ.filter (fun p : ZMod (2 ^ a) × ZMod N => p.1 ∈ Hit (pairCol hcop g) p.2)) := by
      refine card_nbij' e e.symm ?_ ?_ ?_ ?_
      · intro c hc
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
        exact (isCovered_iff_hit hcop g c).mp hc
      · intro p hp
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
        rw [isCovered_iff_hit hcop, RingEquiv.apply_symm_apply]; exact hp
      · intro c _; simp
      · intro p _; simp
    have h3 : #(univ.filter (fun p : ZMod (2 ^ a) × ZMod N => p.1 ∈ Hit (pairCol hcop g) p.2)) =
        ∑ t : ZMod N, #(Hit (pairCol hcop g) t) := by
      rw [card_filter, ← univ_product_univ, sum_product_right]
      refine sum_congr rfl fun t _ => ?_
      rw [← card_filter]
      congr 1; ext; simp
    rw [h1, h2, h3]
  have hfib := fibre_bound ha hN hφ (pairCol hcop g)
  have hsum := coverCount_add_missed g
  rw [hcov, hcardE] at hsum
  have h1 : 2 ^ (a - 1) * N = 2 * (2 ^ (a - 2) * N) := by
    rw [show a - 1 = a - 2 + 1 by omega, pow_succ]; ring
  have h2 : 2 ^ a * N = 4 * (2 ^ (a - 2) * N) := by
    conv_lhs => rw [show a = a - 2 + 2 by omega]
    rw [pow_add]; ring
  rw [h1] at hsum
  omega

/-- Half-cover form of Theorem 2: `|E_M| ≤ 2 · coverCount g`. -/
theorem coverCount_two_pow_mul (a N : ℕ) (ha : 2 ≤ a) (hN : Odd N) (hφ : 2 * N ≤ 3 * Nat.totient N)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ a * N) (g : ResColouring 3 M) :
    #(evenClasses M) ≤ 2 * coverCount g := by
  have h := r3_two_pow_mul a N ha hN hφ M hM g
  have hsum := coverCount_add_missed g
  have hE : #(evenClasses M) * 2 = M := by
    have : #(evenClasses M) = #((univ : Finset (ZMod M)).filter (fun c => Even c.val)) := rfl
    have h2M : 2 ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) N
    have hev : evenClasses M = Box.evensF (ZMod M) := by
      ext c; rw [← even_val_iff h2M]; simp [evenClasses]
    subst hM
    have : NeZero N := ⟨by rintro rfl; exact absurd hN (by decide)⟩
    have hcop : Nat.Coprime (2 ^ a) N := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hN)
    rw [hev, Box.card_evensF_map (ZMod.chineseRemainder hcop), Box.evensF_prod, card_product,
      evensF_odd' (Nat.coprime_two_left.mpr hN), card_univ, ZMod.card, Box.card_evensF_two a ha]
    conv_rhs => rw [show a = a - 1 + 1 by omega]
    rw [pow_succ]; ring
  omega

/-- **Theorem 1** (`p1/P2/RESULT.md` §1): `R3(3 · 2^a)` for every `a ≥ 2`. -/
theorem r3_three_mul_two_pow (a : ℕ) (ha : 2 ≤ a) (g : ResColouring 3 (3 * 2 ^ a)) :
    4 * #(missedSet g) ≤ 3 * 2 ^ a :=
  r3_two_pow_mul a 3 ha (by decide) (by rw [Nat.totient_prime Nat.prime_three]) _ (by ring) g

/-- `R3(2^a)` for every `a ≥ 2`. -/
theorem r3_two_pow (a : ℕ) (ha : 2 ≤ a) (g : ResColouring 3 (2 ^ a)) :
    4 * #(missedSet g) ≤ 2 ^ a :=
  r3_two_pow_mul a 1 ha (by decide) (by simp) _ (by ring) g

/-- **Corollary** (`p1/P2/RESULT.md`): `R3(2^a · 3^b)` for all `a ≥ 2`, `b ≥ 0`. -/
theorem r3_two_pow_mul_three_pow (a b : ℕ) (ha : 2 ≤ a) (g : ResColouring 3 (2 ^ a * 3 ^ b)) :
    4 * #(missedSet g) ≤ 2 ^ a * 3 ^ b := by
  refine r3_two_pow_mul a (3 ^ b) ha (Odd.pow (by decide)) ?_ _ rfl g
  rcases b with _ | b
  · norm_num
  · rw [Nat.totient_prime_pow Nat.prime_three b.succ_pos, pow_succ]
    rw [show b + 1 - 1 = b by omega]
    omega

end RamseyGoldbach.R3
