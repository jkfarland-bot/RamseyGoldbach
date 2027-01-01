module

public import RamseyGoldbach.OddResidue

@[expose] public section

/-!
# Theorem A for every odd modulus, conditional on Lemma S

AI disclosure: written by Claude (Anthropic).

`att/A2/RESULT.md` Claim 3 proves `g(q, 2) = 1 - 1/p_min(q)` for every odd `q > 1` by induction on the
number of prime factors, splitting `Z/q = Z/p^e × Z/Q` at `p = p_min(q)` (CRT) and using the
Katona-type Lemma S (Claim 2) for the fibres over the non-units mod `p^e`. This file formalises that
induction with **Lemma S as an explicit hypothesis** (`LemmaS`, stated exactly as A2 Claim 2:
for odd `Q > 1`, `z ∈ Z/Q` and `X ⊆ Z/Q` with `(a, b, z) ∉ B(Q)` for all `a, b ∈ X`, `a = b` allowed,
`|X| (p_min(Q) - 1) ≤ 2Q`). Lemma S itself is proved in `LemmaSProof.lean` (`lemmaS`), which
gives the unconditional `oddHit_two`.

* `card_triFree_le`: under `LemmaS`, every `M ⊆ Z/q` (odd `q > 1`) with no `A, B, C ∈ M` such that
  `A+B-C, A-B+C, -A+B+C` are all units has `|M| · p_min(q) ≤ q` (A2 Claim 3, triangle-only relaxation).
* `oddHit_two_of_lemmaS`: under `LemmaS`, `g(q, 2) = 1 - 1/p_min(q)` for every odd `q > 1`.
-/

namespace RamseyGoldbach

open Finset

/-- `(a, b, z) ∉ B(Q)`: the three numbers `a + b - z`, `a - b + z`, `-a + b + z` are not all units. -/
def PairRel {Q : ℕ} (z a b : ZMod Q) : Prop :=
  ¬ (IsUnit (a + b - z) ∧ IsUnit (a - b + z) ∧ IsUnit (-a + b + z))

/-- `M^3 ∩ B(q) = ∅`: no `A, B, C ∈ M` (repetitions allowed) with `A+B-C, A-B+C, -A+B+C` all units. -/
def TriFree {q : ℕ} (T : Finset (ZMod q)) : Prop := ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, PairRel C A B

/-- **Lemma S** of `att/A2` (Claim 2), as a proposition: for odd `Q > 1`, `z ∈ Z/Q` and `X ⊆ Z/Q` such
that `(a, b, z) ∉ B(Q)` for all `a, b ∈ X` (`a = b` allowed), `|X| ≤ 2Q/(p_min(Q) - 1)`. -/
def LemmaS : Prop := ∀ (Q : ℕ) [NeZero Q], Odd Q → 1 < Q → ∀ (z : ZMod Q) (X : Finset (ZMod Q)),
    (∀ a ∈ X, ∀ b ∈ X, PairRel z a b) → X.card * (Q.minFac - 1) ≤ 2 * Q

/-- The missed set of a `2`-colouring is `TriFree` (`missed_triangle`). -/
theorem triFree_missed {q : ℕ} [NeZero q] (hq : Odd q) (f : ResColouring 2 q) :
    TriFree (univ.filter fun c : ZMod q => ¬ IsCovered f c) := by
  intro A hA B hB C hC h
  simp only [mem_filter, mem_univ, true_and] at hA hB hC
  exact missed_triangle hq f hA hB hC h.1 h.2.1 h.2.2

theorem not_isUnit_of_triFree {q : ℕ} {T : Finset (ZMod q)} (hT : TriFree T) {A : ZMod q}
    (hA : A ∈ T) : ¬ IsUnit A := by
  intro h
  apply hT A hA A hA A hA
  simp [h]

/-- Units mod `p^e` are the classes prime to `p`. -/
theorem isUnit_primePow_iff {p e : ℕ} (hp : p.Prime) (he : 0 < e) [NeZero (p ^ e)] (x : ZMod (p ^ e)) :
    IsUnit x ↔ x.val % p ≠ 0 := by
  constructor
  · intro hu
    have := unit_val_mod_ne_zero hp (dvd_pow_self p he.ne') hu.unit
    simpa using this
  · intro h
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    have h1 : ¬ p ∣ x.val := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr h1).symm.pow_right e

theorem arith_step (p l0 N Q Su Sn Xc : ℕ) (hp1 : 1 ≤ p) (hl : p + 2 ≤ l0) (h1 : Su * l0 ≤ (p - 1) * N * Q)
    (h2 : Sn ≤ N * Xc) (h3 : Xc * (l0 - 1) ≤ 2 * Q) : Su + Sn ≤ N * Q := by
  obtain ⟨m, rfl⟩ : ∃ m, l0 = m + 1 := ⟨l0 - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h3
  have hm : 2 ≤ m := by omega
  have hpm : p - 1 ≤ m - 2 := by omega
  have h1' : Su * (m + 1) ≤ (m - 2) * N * Q :=
    h1.trans (Nat.mul_le_mul_right Q (Nat.mul_le_mul_right N hpm))
  have h2' : Sn * m ≤ 2 * (N * Q) := by
    calc Sn * m ≤ N * Xc * m := Nat.mul_le_mul_right m h2
      _ = N * (Xc * m) := by ring
      _ ≤ N * (2 * Q) := Nat.mul_le_mul_left N h3
      _ = 2 * (N * Q) := by ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at h1'
  -- `(Su + Sn) · (k+2)(k+3) ≤ k(k+2) NQ + 2(k+3) NQ ≤ (k+2)(k+3) NQ`
  by_contra hcon
  push Not at hcon
  have : (N * Q + 1) * ((k + 2) * (k + 3)) ≤ (Su + Sn) * ((k + 2) * (k + 3)) :=
    Nat.mul_le_mul_right _ hcon
  nlinarith

/-- **The induction step** of A2 Claim 3: `q = p^e Q` with `p` prime, `p + 2 ≤ p_min(Q)`, `Q` odd,
`gcd(p^e, Q) = 1`; the bound for `Q` and Lemma S give the bound for `q`. -/
theorem triFree_step {p e Q : ℕ} (hp : p.Prime) (he : 0 < e) (hQ1 : 1 < Q) (hQodd : Odd Q)
    (hcop : Nat.Coprime (p ^ e) Q) [NeZero Q] [NeZero (p ^ e)] [NeZero (p ^ e * Q)]
    (hpl : p + 2 ≤ Q.minFac)
    (IH : ∀ T : Finset (ZMod Q), TriFree T → T.card * Q.minFac ≤ Q) (LS : LemmaS)
    (T : Finset (ZMod (p ^ e * Q))) (hT : TriFree T) : T.card * p ≤ p ^ e * Q := by
  set E := ZMod.chineseRemainder hcop
  have hunit : ∀ (x : ZMod (p ^ e)) (b : ZMod Q), IsUnit (E.symm (x, b)) ↔ IsUnit x ∧ IsUnit b := by
    intro x b
    constructor
    · intro h
      have := h.map E
      rw [RingEquiv.apply_symm_apply] at this
      exact Prod.isUnit_iff.mp this
    · intro h
      exact (Prod.isUnit_iff.mpr h).map E.symm
  have hcomb : ∀ (x1 x2 x3 : ZMod (p ^ e)) (a b c : ZMod Q),
      E.symm (x1, a) + E.symm (x2, b) - E.symm (x3, c) = E.symm (x1 + x2 - x3, a + b - c) ∧
      E.symm (x1, a) - E.symm (x2, b) + E.symm (x3, c) = E.symm (x1 - x2 + x3, a - b + c) ∧
      -E.symm (x1, a) + E.symm (x2, b) + E.symm (x3, c) = E.symm (-x1 + x2 + x3, -a + b + c) := by
    intro x1 x2 x3 a b c
    refine ⟨?_, ?_, ?_⟩
    · rw [← map_add, ← map_sub]; rfl
    · rw [← map_sub, ← map_add]; rfl
    · rw [← map_neg, ← map_add, ← map_add]; rfl
  -- the fibres
  set fib : ZMod (p ^ e) → Finset (ZMod Q) := fun x => univ.filter (fun b => E.symm (x, b) ∈ T)
  have hsum : T.card = ∑ x : ZMod (p ^ e), (fib x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c => (E c).1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine Finset.card_bij (fun c _ => (E c).2) ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter] at hc
      simp only [fib, mem_filter, mem_univ, true_and]
      have : ((E c).1, (E c).2) = E c := rfl
      rw [← hc.2, this, RingEquiv.symm_apply_apply]
      exact hc.1
    · intro c1 h1 c2 h2 h
      simp only [mem_filter] at h1 h2
      apply E.injective
      exact Prod.ext (h1.2.trans h2.2.symm) h
    · intro b hb
      simp only [fib, mem_filter, mem_univ, true_and] at hb
      refine ⟨E.symm (x, b), ?_, ?_⟩
      · simp [hb]
      · simp
  -- unit fibres are `TriFree` in `Z/Q`
  have hunitFib : ∀ x : ZMod (p ^ e), IsUnit x → (fib x).card * Q.minFac ≤ Q := by
    intro x hx
    apply IH
    intro a ha b hb c hc h
    simp only [fib, mem_filter, mem_univ, true_and] at ha hb hc
    apply hT _ ha _ hb _ hc
    obtain ⟨e1, e2, e3⟩ := hcomb x x x a b c
    rw [e1, e2, e3, hunit, hunit, hunit]
    refine ⟨⟨by simpa using hx, h.1⟩, ⟨by simpa using hx, h.2.1⟩, ⟨by simpa using hx, h.2.2⟩⟩
  -- counting units / non-units mod `(p ^ e)`
  have hpP : p ∣ (p ^ e) := dvd_pow_self p he.ne'
  have hnon : #{x : ZMod (p ^ e) | ¬ IsUnit x} = (p ^ e) / p := by
    rw [← card_val_mod_eq_zero hp.pos hpP]
    congr 1
    exact Finset.filter_congr (fun x _ => by rw [isUnit_primePow_iff hp he]; simp)
  have hun : #{x : ZMod (p ^ e) | IsUnit x} = (p ^ e) - (p ^ e) / p := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod (p ^ e)))) (fun x => IsUnit x)
    rw [card_univ, ZMod.card, hnon] at this
    omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (ZMod (p ^ e))) (fun x => IsUnit x)
    (fun x => (fib x).card)
  obtain ⟨N, hN⟩ : ∃ N, (p ^ e) = p * N := ⟨p ^ (e - 1), by rw [← pow_succ']; congr 1; omega⟩
  have hPN : (p ^ e) / p = N := by rw [hN, Nat.mul_div_cancel_left _ hp.pos]
  have hPsub : (p ^ e) - (p ^ e) / p = (p - 1) * N := by rw [hPN, hN, Nat.sub_one_mul]
  set Su := ∑ x ∈ univ.filter (fun x : ZMod (p ^ e) => IsUnit x), (fib x).card
  set Sn := ∑ x ∈ univ.filter (fun x : ZMod (p ^ e) => ¬ IsUnit x), (fib x).card
  have hSu : Su * Q.minFac ≤ (p - 1) * N * Q := by
    calc Su * Q.minFac = ∑ x ∈ univ.filter (fun x : ZMod (p ^ e) => IsUnit x), (fib x).card * Q.minFac :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ x ∈ univ.filter (fun x : ZMod (p ^ e) => IsUnit x), Q :=
          Finset.sum_le_sum (fun x hx => hunitFib x (by simpa using hx))
      _ = (p - 1) * N * Q := by rw [sum_const, smul_eq_mul, hun, hPsub]
  have hgoal : Su + Sn ≤ N * Q := by
    by_cases hC : ∃ x0 : ZMod (p ^ e), IsUnit x0 ∧ (fib x0).Nonempty
    · obtain ⟨x0, hx0, z, hz⟩ := hC
      simp only [fib, mem_filter, mem_univ, true_and] at hz
      set X := (univ.filter (fun x : ZMod (p ^ e) => ¬ IsUnit x)).biUnion fib
      have hX : ∀ a ∈ X, ∀ b ∈ X, PairRel z a b := by
        intro a ha b hb h
        simp only [X, mem_biUnion, mem_filter, mem_univ, true_and, fib] at ha hb
        obtain ⟨x, hx, ha⟩ := ha
        obtain ⟨x', hx', hb⟩ := hb
        apply hT _ ha _ hb _ hz
        obtain ⟨e1, e2, e3⟩ := hcomb x x' x0 a b z
        rw [e1, e2, e3, hunit, hunit, hunit]
        rw [isUnit_primePow_iff hp he] at hx hx' hx0
        rw [isUnit_primePow_iff hp he, isUnit_primePow_iff hp he, isUnit_primePow_iff hp he]
        simp only [ne_eq, not_not, ← redMod_eq_zero_iff hpP] at hx hx' hx0 ⊢
        refine ⟨⟨?_, h.1⟩, ⟨?_, h.2.1⟩, ⟨?_, h.2.2⟩⟩ <;>
          simp only [map_add, map_sub, map_neg, hx, hx', zero_add, zero_sub, neg_eq_zero, sub_zero,
            neg_zero] <;> exact hx0
      have hLS := LS Q hQodd hQ1 z X hX
      have hSn : Sn ≤ N * X.card := by
        calc Sn ≤ ∑ x ∈ univ.filter (fun x : ZMod (p ^ e) => ¬ IsUnit x), X.card :=
              Finset.sum_le_sum (fun x hx => card_le_card (Finset.subset_biUnion_of_mem fib hx))
          _ = N * X.card := by rw [sum_const, smul_eq_mul, hnon, hPN]
      exact arith_step p Q.minFac N Q Su Sn X.card hp.one_le hpl hSu hSn hLS
    · push Not at hC
      have hSu0 : Su = 0 := by
        refine Finset.sum_eq_zero (fun x hx => ?_)
        simp only [mem_filter, mem_univ, true_and] at hx
        exact Finset.card_eq_zero.mpr (hC x hx)
      have hSn : Sn ≤ N * Q := by
        calc Sn ≤ ∑ x ∈ univ.filter (fun x : ZMod (p ^ e) => ¬ IsUnit x), Q :=
              Finset.sum_le_sum (fun x _ => (card_le_univ _).trans (ZMod.card Q).le)
          _ = N * Q := by rw [sum_const, smul_eq_mul, hnon, hPN]
      omega
  rw [hsum, ← hsplit]
  calc (Su + Sn) * p ≤ N * Q * p := Nat.mul_le_mul_right p hgoal
    _ = (p ^ e) * Q := by rw [hN]; ring

/-- **A2 Claim 3 from Lemma S**: for every odd `q > 1`, every `TriFree` set `M ⊆ Z/q` has
`|M| · p_min(q) ≤ q`. -/
theorem card_triFree_le (LS : LemmaS) : ∀ (q : ℕ) [NeZero q], Odd q → 1 < q →
    ∀ T : Finset (ZMod q), TriFree T → T.card * q.minFac ≤ q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q IH =>
  intro _ hq hq1 T hT
  have hq0 : q ≠ 0 := by omega
  obtain ⟨p, hpdef⟩ : ∃ p, q.minFac = p := ⟨_, rfl⟩
  have hp : p.Prime := hpdef ▸ Nat.minFac_prime hq1.ne'
  have hpq : p ∣ q := hpdef ▸ Nat.minFac_dvd q
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr hpq)
  obtain ⟨e, hedef⟩ : ∃ e, q.factorization p = e := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, q / p ^ e = Q := ⟨_, rfl⟩
  have hqeq : p ^ e * Q = q := by
    have := Nat.ordProj_mul_ordCompl_eq_self q p
    rw [hedef, hQdef] at this
    exact this
  have he : 0 < e := hedef ▸ hp.factorization_pos_of_dvd hq0 hpq
  have hcopQ : Nat.Coprime p Q := by
    have := Nat.coprime_ordCompl hp hq0
    rw [hedef, hQdef] at this
    exact this
  have hcop : Nat.Coprime (p ^ e) Q := hcopQ.pow_left e
  rw [hpdef]
  by_cases hQ : Q = 1
  · -- prime power: a `TriFree` set has no units, so it lies in `{c ≡ 0 mod p}`
    subst hQ
    have hsub : T ⊆ univ.filter (fun c : ZMod q => c.val % p = 0) := by
      intro A hA
      simp only [mem_filter, mem_univ, true_and]
      by_contra hne
      apply not_isUnit_of_triFree hT hA
      rw [← ZMod.natCast_zmod_val A, ZMod.isUnit_iff_coprime]
      have h1 : ¬ p ∣ A.val := fun hd => hne (Nat.mod_eq_zero_of_dvd hd)
      have h' : Nat.Coprime A.val (p ^ e * 1) := by
        rw [mul_one]; exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr h1).symm.pow_right e
      rwa [hqeq] at h'
    have hc := (card_le_card hsub).trans (card_val_mod_eq_zero hp.pos hpq).le
    calc T.card * p ≤ q / p * p := Nat.mul_le_mul_right p hc
      _ ≤ q := Nat.div_mul_le_self q p
  · have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hqeq; omega
    have hQ1 : 1 < Q := by omega
    have hQdvd : Q ∣ q := ⟨p ^ e, by rw [← hqeq, mul_comm]⟩
    have hQodd : Odd Q := Odd.of_dvd_nat hq hQdvd
    have hQlt : Q < q := by
      rw [← hqeq]
      have : 1 < p ^ e := Nat.one_lt_pow he.ne' hp.one_lt
      nlinarith
    have : NeZero Q := ⟨hQ0⟩
    have IHQ := IH Q hQlt hQodd hQ1
    -- `p + 2 ≤ p_min(Q)`
    have hl0 : Q.minFac.Prime := Nat.minFac_prime hQ1.ne'
    have hl0q : Q.minFac ∣ q := (Nat.minFac_dvd Q).trans hQdvd
    have hple : p ≤ Q.minFac := hpdef ▸ Nat.minFac_le_of_dvd hl0.two_le hl0q
    have hpne : p ≠ Q.minFac := by
      intro h
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcopQ (h ▸ Nat.minFac_dvd Q)
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hl0odd : Q.minFac % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hq hl0q)
    have hpl : p + 2 ≤ Q.minFac := by omega
    have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    subst hqeq
    exact triFree_step hp he hQ1 hQodd hcop hpl IHQ LS T hT

/-- **Theorem A for every odd `q > 1`, conditional on Lemma S**: `LemmaS → g(q, 2) = 1 - 1/p_min(q)`. -/
theorem oddHit_two_of_lemmaS (LS : LemmaS) {q : ℕ} [NeZero q] (hq : Odd q) (hq1 : 1 < q) :
    oddHit q 2 = 1 - 1 / (q.minFac : ℚ) := by
  refine le_antisymm (oddHit_two_le hq hq1) ?_
  have hp : q.minFac.Prime := Nat.minFac_prime hq1.ne'
  have hlow : ∀ f : ResColouring 2 q, q - q / q.minFac ≤ hitCount f := by
    intro f
    have h := card_triFree_le LS q hq hq1 _ (triFree_missed hq f)
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod q)))
      (fun c : ZMod q => IsCovered f c)
    rw [card_univ, ZMod.card] at hsplit
    have hle : #(univ.filter fun c : ZMod q => ¬ IsCovered f c) ≤ q / q.minFac :=
      (Nat.le_div_iff_mul_le hp.pos).mpr h
    unfold hitCount
    omega
  refine le_trans (le_of_eq ?_) (le_oddHit_of (by norm_num) hlow)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd q
  have hdiv : q / q.minFac = m := Nat.div_eq_of_eq_mul_left hp.pos (hm.trans (mul_comm _ _))
  have hmq : m ≤ q := by rw [hm]; exact Nat.le_mul_of_pos_left m hp.pos
  rw [hdiv, Nat.cast_sub hmq]
  have hq' : (q : ℚ) = q.minFac * m := by exact_mod_cast hm
  have hppos : (0 : ℚ) < q.minFac := by exact_mod_cast hp.pos
  have hm0 : (0 : ℚ) < m := by
    have : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm; omega
      · exact h
    exact_mod_cast this
  rw [hq']
  field_simp

end RamseyGoldbach
