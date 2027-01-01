module

public import RamseyGoldbach.OddResidueGeneral

@[expose] public section

/-!
# Lemma S (Katona-type) and Theorem A for every odd modulus

AI disclosure: written by Claude (Anthropic).

Proof of `att/A2` Claim 2 (Lemma S) by the Katona averaging argument, with explicit deterministic
families in place of A2's random ones. A *Katona family* of width `s` for `(Q, z)` is a nonempty finite
family of rows `R ι : Fin s → Z/Q` such that any two positions `i ≠ k` of a row satisfy
`(R ι i, R ι k, z) ∈ B(Q)` (all three of `a+b-z, a-b+z, -a+b+z` are units), and every class `x` occurs
in every column equally often (`|I|/Q` times). If `X` has the Lemma S pair property, each row meets `X`
in at most one position, so averaging gives `s |X| ≤ Q` (`katona_bound`).

Families multiply under CRT (`kfam_mul`); for a prime `l` and `2 ≤ s ≤ (l-1)/2` there is a family for
every `z` (`kfam_prime`: rows `(μ_i v)` and `(…, 0, …)` if `z = 0`; constant rows, rows
`(…, h, …)` and the constant rows `h ± 2h` if `z = 2h ≠ 0`). With `s = (p_min(Q) - 1)/2` this gives
Lemma S on the radical of `Q`, and then on `Q` (`lemmaS`). Together with `OddResidueGeneral.lean`:
`oddHit_two`, **Theorem A for every odd `q > 1`**.
-/

namespace RamseyGoldbach

open Finset

/-- `a ~ b` w.r.t. `z`: `(a, b, z) ∈ B(Q)`. -/
def BRel {Q : ℕ} (z a b : ZMod Q) : Prop :=
  IsUnit (a + b - z) ∧ IsUnit (a - b + z) ∧ IsUnit (-a + b + z)

/-- A Katona family of width `s` for `(Q, z)`. -/
def KFam (Q s : ℕ) (z : ZMod Q) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (R : I → Fin s → ZMod Q), 0 < Fintype.card I ∧
    (∀ ι (i k : Fin s), i ≠ k → BRel z (R ι i) (R ι k)) ∧
    (∀ (i : Fin s) (x : ZMod Q), (∑ ι, if R ι i = x then 1 else 0) * Q = Fintype.card I)

/-- **Katona averaging.** -/
theorem katona_bound {Q s : ℕ} [NeZero Q] {z : ZMod Q} (hF : KFam Q s z) (X : Finset (ZMod Q))
    (hX : ∀ a ∈ X, ∀ b ∈ X, PairRel z a b) : X.card * s ≤ Q := by
  obtain ⟨I, _, R, hpos, hcl, hun⟩ := hF
  -- each row meets `X` at most once
  have hrow : ∀ ι, (∑ i : Fin s, if R ι i ∈ X then 1 else 0) ≤ 1 := by
    intro ι
    rw [← Finset.card_filter]
    refine Finset.card_le_one.mpr (fun i hi k hk => ?_)
    simp only [mem_filter, mem_univ, true_and] at hi hk
    by_contra hne
    exact hX _ hi _ hk (hcl ι i k hne)
  have htot : (∑ ι, ∑ i : Fin s, if R ι i ∈ X then 1 else 0) ≤ Fintype.card I := by
    calc _ ≤ ∑ _ι : I, 1 := Finset.sum_le_sum (fun ι _ => hrow ι)
      _ = Fintype.card I := by simp
  have hswap : (∑ ι, ∑ i : Fin s, if R ι i ∈ X then 1 else 0) =
      ∑ i : Fin s, ∑ x ∈ X, ∑ ι, if R ι i = x then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    rw [Finset.sum_ite_eq]
  -- multiply by `Q`
  have hQ : (∑ i : Fin s, ∑ x ∈ X, ∑ ι, if R ι i = x then 1 else 0) * Q = s * X.card * Fintype.card I := by
    rw [Finset.sum_mul]
    have : ∀ i : Fin s, (∑ x ∈ X, ∑ ι, if R ι i = x then 1 else 0) * Q = X.card * Fintype.card I := by
      intro i
      rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun x _ => hun i x)]
      simp
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp [mul_assoc]
  have hcard : 0 < Fintype.card I := hpos
  rw [hswap] at htot
  have : s * X.card * Fintype.card I ≤ Q * Fintype.card I := by
    rw [← hQ, mul_comm Q]; exact Nat.mul_le_mul_right Q htot
  have := Nat.le_of_mul_le_mul_right this hcard
  linarith [mul_comm s X.card]

/-- Katona families multiply under CRT. -/
theorem kfam_mul {m n s : ℕ} (h : Nat.Coprime m n) (z : ZMod (m * n))
    (h1 : KFam m s (ZMod.chineseRemainder h z).1) (h2 : KFam n s (ZMod.chineseRemainder h z).2) :
    KFam (m * n) s z := by
  obtain ⟨I1, _, R1, hp1, hc1, hu1⟩ := h1
  obtain ⟨I2, _, R2, hp2, hc2, hu2⟩ := h2
  set E := ZMod.chineseRemainder h
  have hunit : ∀ (x : ZMod m) (b : ZMod n), IsUnit (E.symm (x, b)) ↔ IsUnit x ∧ IsUnit b := by
    intro x b
    constructor
    · intro hu
      have := hu.map E
      rw [RingEquiv.apply_symm_apply] at this
      exact Prod.isUnit_iff.mp this
    · intro hu
      exact (Prod.isUnit_iff.mpr hu).map E.symm
  have hz : z = E.symm ((E z).1, (E z).2) := by simp
  refine ⟨I1 × I2, inferInstance, fun ι i => E.symm (R1 ι.1 i, R2 ι.2 i),
    by rw [Fintype.card_prod]; exact Nat.mul_pos hp1 hp2, ?_, ?_⟩
  · intro ι i k hik
    obtain ⟨a1, a2, a3⟩ := hc1 ι.1 i k hik
    obtain ⟨b1, b2, b3⟩ := hc2 ι.2 i k hik
    refine ⟨?_, ?_, ?_⟩
    · rw [hz, ← map_add, ← map_sub]; exact (hunit _ _).mpr ⟨a1, b1⟩
    · rw [hz, ← map_sub, ← map_add]; exact (hunit _ _).mpr ⟨a2, b2⟩
    · rw [hz, ← map_neg, ← map_add, ← map_add]; exact (hunit _ _).mpr ⟨a3, b3⟩
  · intro i x
    have hsplit : (∑ ι : I1 × I2, if E.symm (R1 ι.1 i, R2 ι.2 i) = x then 1 else 0) =
        (∑ ι1, if R1 ι1 i = (E x).1 then 1 else 0) * (∑ ι2, if R2 ι2 i = (E x).2 then 1 else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ι1 _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ι2 _ => ?_)
      have : E.symm (R1 ι1 i, R2 ι2 i) = x ↔ R1 ι1 i = (E x).1 ∧ R2 ι2 i = (E x).2 := by
        rw [RingEquiv.symm_apply_eq, Prod.ext_iff]
      simp only [this]
      by_cases ha : R1 ι1 i = (E x).1 <;> by_cases hb : R2 ι2 i = (E x).2 <;> simp [ha, hb]
    rw [hsplit, Fintype.card_prod, ← hu1 i (E x).1, ← hu2 i (E x).2]
    ring

section Local

variable {l : ℕ} [hl : Fact l.Prime]

theorem sum_units_ite_eq (y : ZMod l) :
    (∑ v : (ZMod l)ˣ, if (v : ZMod l) = y then 1 else 0) = if y = 0 then 0 else 1 := by
  by_cases hy : y = 0
  · rw [if_pos hy]
    refine Finset.sum_eq_zero (fun v _ => ?_)
    rw [if_neg]; rw [hy]; exact v.ne_zero
  · rw [if_neg hy, Finset.sum_eq_single (Units.mk0 y hy)]
    · simp
    · intro v _ hv
      rw [if_neg]; intro h; exact hv (Units.ext (by simp [h]))
    · simp

theorem sum_subtype_ite_eq (P : ZMod l → Prop) [DecidablePred P] (y : ZMod l) :
    (∑ u : {u : ZMod l // P u}, if (u : ZMod l) = y then 1 else 0) = if P y then 1 else 0 := by
  by_cases hy : P y
  · rw [if_pos hy, Finset.sum_eq_single ⟨y, hy⟩]
    · simp
    · intro u _ hu
      rw [if_neg]; intro h; exact hu (Subtype.ext h)
    · simp
  · rw [if_neg hy]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [if_neg]; intro h; exact hy (h ▸ u.2)

theorem natCast_ne_zero_of_lt {a : ℕ} (h0 : 0 < a) (hl' : a < l) : (a : ZMod l) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega)

theorem two_ne_zero_zmod (hl2 : l ≠ 2) : (2 : ZMod l) ≠ 0 := by
  have := natCast_ne_zero_of_lt (l := l) (a := 2) (by norm_num)
    (lt_of_le_of_ne hl.out.two_le (Ne.symm hl2))
  simpa using this

/-- The local family at `z = 0`: rows `(μ_i v)` (`μ_i = i + 1`), `l - s` copies, and the rows
`(…, 0 at j, …)`. -/
theorem kfam_prime_zero {s : ℕ} (hs1 : 1 ≤ s) (hs : 2 * s + 1 ≤ l) : KFam l s 0 := by
  have hl2 : l ≠ 2 := by have := hl.out.two_le; omega
  set μ : Fin s → ZMod l := fun i => ((i : ℕ) + 1 : ℕ)
  have hμ0 : ∀ i, μ i ≠ 0 := fun i => by
    simp only [μ]; exact natCast_ne_zero_of_lt (by omega) (by have := i.2; omega)
  have hμadd : ∀ i k, μ i + μ k ≠ 0 := by
    intro i k
    have : μ i + μ k = (((i : ℕ) + 1 + ((k : ℕ) + 1) : ℕ) : ZMod l) := by simp [μ]
    rw [this]; exact natCast_ne_zero_of_lt (by omega) (by have := i.2; have := k.2; omega)
  have hμsub : ∀ i k, i ≠ k → μ i - μ k ≠ 0 := by
    intro i k hik h
    apply hik
    have h' : μ i = μ k := sub_eq_zero.mp h
    have := congrArg ZMod.val h'
    simp only [μ] at this
    rw [ZMod.val_natCast_of_lt (by have := i.2; omega), ZMod.val_natCast_of_lt (by have := k.2; omega)] at this
    exact Fin.ext (by omega)
  let R : (Fin (l - s) × (ZMod l)ˣ) ⊕ (Fin s × (ZMod l)ˣ) → Fin s → ZMod l := fun ι i =>
    match ι with
    | .inl (_, v) => μ i * v
    | .inr (j, u) => if i = j then 0 else μ i * u
  refine ⟨_, inferInstance, R, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card_units]
    exact Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _
  · intro ι i k hik
    simp only [BRel, sub_zero, add_zero, isUnit_iff_ne_zero]
    rcases ι with ⟨_, v⟩ | ⟨j, u⟩
    · simp only [R]
      refine ⟨?_, ?_, ?_⟩
      · rw [← add_mul]; exact mul_ne_zero (hμadd i k) v.ne_zero
      · rw [← sub_mul]; exact mul_ne_zero (hμsub i k hik) v.ne_zero
      · rw [neg_add_eq_sub, ← sub_mul]; exact mul_ne_zero (hμsub k i (Ne.symm hik)) v.ne_zero
    · simp only [R]
      by_cases hi : i = j
      · subst hi
        rw [if_pos rfl, if_neg (Ne.symm hik)]
        refine ⟨?_, ?_, ?_⟩
        · rw [zero_add]; exact mul_ne_zero (hμ0 k) u.ne_zero
        · rw [zero_sub, neg_ne_zero]; exact mul_ne_zero (hμ0 k) u.ne_zero
        · rw [neg_zero, zero_add]; exact mul_ne_zero (hμ0 k) u.ne_zero
      · rw [if_neg hi]
        by_cases hk : k = j
        · subst hk
          rw [if_pos rfl]
          refine ⟨?_, ?_, ?_⟩
          · rw [add_zero]; exact mul_ne_zero (hμ0 i) u.ne_zero
          · rw [sub_zero]; exact mul_ne_zero (hμ0 i) u.ne_zero
          · rw [add_zero, neg_ne_zero]; exact mul_ne_zero (hμ0 i) u.ne_zero
        · rw [if_neg hk]
          refine ⟨?_, ?_, ?_⟩
          · rw [← add_mul]; exact mul_ne_zero (hμadd i k) u.ne_zero
          · rw [← sub_mul]; exact mul_ne_zero (hμsub i k hik) u.ne_zero
          · rw [neg_add_eq_sub, ← sub_mul]; exact mul_ne_zero (hμsub k i (Ne.symm hik)) u.ne_zero
  · intro i x
    have hmul : ∀ v : (ZMod l)ˣ, (μ i * v = x ↔ (v : ZMod l) = x * (μ i)⁻¹) := by
      intro v
      constructor
      · intro h; rw [← h]; field_simp [hμ0 i]
      · intro h; rw [h]; field_simp [hμ0 i]
    have hx0 : (x * (μ i)⁻¹ = 0) ↔ x = 0 := by
      simp [hμ0 i]
    have hA : (∑ v : (ZMod l)ˣ, if μ i * v = x then 1 else 0) = if x = 0 then 0 else 1 := by
      simp only [hmul]; rw [sum_units_ite_eq, if_congr hx0 rfl rfl]
    rw [Fintype.sum_sum_type]
    simp only [R, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hA]
    have hB : ∀ j : Fin s, (∑ u : (ZMod l)ˣ, if (if i = j then 0 else μ i * u) = x then 1 else 0) =
        if i = j then (if x = 0 then l - 1 else 0) else (if x = 0 then 0 else 1) := by
      intro j
      by_cases hij : i = j
      · simp only [if_pos hij]
        by_cases hx : x = 0
        · simp [hx, eq_comm, ZMod.card_units, Nat.totient_prime hl.out]
        · simp [hx, Ne.symm hx]
      · simp only [if_neg hij]; exact hA
    rw [Finset.sum_congr rfl (fun j _ => hB j)]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hc1 : (univ.filter (fun j : Fin s => i = j)).card = 1 := by
      rw [Finset.card_eq_one]; exact ⟨i, by ext j; simp [eq_comm]⟩
    have hc2 : (univ.filter (fun j : Fin s => ¬ i = j)).card = s - 1 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin s))) (fun j => i = j)
      rw [card_univ, Fintype.card_fin, hc1] at this
      omega
    rw [hc1, hc2]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card_units]
    have hsl : s ≤ l := by omega
    by_cases hx : x = 0
    · simp only [hx, if_true]
      have : l - s + s = l := by omega
      nlinarith [Nat.sub_add_cancel hsl]
    · simp only [hx, if_false]
      have h1 : 1 ≤ l := by omega
      zify [hsl, h1, hs1, show s ≤ l - 1 by omega]
      ring

/-- The local family at `z = w ≠ 0` (`h = w/2`): `l - s - 2` copies of the constant rows `h + v`
(`v ≠ 0`), the rows `(h + u, …, h at j, …, h + u)` (`u ∉ {0, ±w}`), and `s - 1` copies of the constant
rows `h ± w`. -/
theorem kfam_prime_ne {s : ℕ} (hs2 : 2 ≤ s) (hs : 2 * s + 1 ≤ l) (w : ZMod l) (hw : w ≠ 0) :
    KFam l s w := by
  have hs1 : 1 ≤ s := by omega
  have hl3 : 3 ≤ l := by omega
  have hl2 : l ≠ 2 := by omega
  have h2 : (2 : ZMod l) ≠ 0 := two_ne_zero_zmod hl2
  set h : ZMod l := w * 2⁻¹ with hhdef
  have hh : h + h = w := by rw [hhdef]; field_simp; ring
  have hwneg : w ≠ -w := by
    intro hc
    have : (2 : ZMod l) * w = 0 := by linear_combination hc
    exact (mul_ne_zero h2 hw) this
  have hnegw : -w ≠ 0 := neg_ne_zero.mpr hw
  -- the relation in shifted coordinates
  have rel : ∀ α β : ZMod l, α + β ≠ 0 → α - β + w ≠ 0 → -α + β + w ≠ 0 → BRel w (h + α) (h + β) := by
    intro α β h1 h2' h3
    refine ⟨?_, ?_, ?_⟩ <;> rw [isUnit_iff_ne_zero]
    · have : h + α + (h + β) - w = α + β := by linear_combination hh
      rw [this]; exact h1
    · have : h + α - (h + β) + w = α - β + w := by ring
      rw [this]; exact h2'
    · have : -(h + α) + (h + β) + w = -α + β + w := by ring
      rw [this]; exact h3
  have relc : ∀ c : ZMod l, c ≠ 0 → BRel w (h + c) (h + c) := by
    intro c hc
    refine rel c c ?_ (by simp [hw]) (by simp [hw])
    have : c + c = 2 * c := by ring
    rw [this]; exact mul_ne_zero h2 hc
  set P : ZMod l → Prop := fun u => u ≠ 0 ∧ u ≠ w ∧ u ≠ -w
  have rel0u : ∀ u : ZMod l, P u → BRel w (h + 0) (h + u) := by
    intro u hu
    refine rel 0 u (by simpa using hu.1) ?_ ?_
    · intro hc; apply hu.2.1; linear_combination -hc
    · intro hc; apply hu.2.2; linear_combination hc
  have relu0 : ∀ u : ZMod l, P u → BRel w (h + u) (h + 0) := by
    intro u hu
    refine rel u 0 (by simpa using hu.1) ?_ ?_
    · intro hc; apply hu.2.2; linear_combination hc
    · intro hc; apply hu.2.1; linear_combination -hc
  let R : (Fin (l - s - 2) × (ZMod l)ˣ) ⊕ ((Fin s × {u : ZMod l // P u}) ⊕ (Fin (s - 1) × Bool)) →
      Fin s → ZMod l := fun ι i =>
    match ι with
    | .inl (_, v) => h + v
    | .inr (.inl (j, u)) => if i = j then h else h + u
    | .inr (.inr (_, b)) => h + (if b then w else -w)
  -- the number of admissible `u`
  have hcardP : Fintype.card {u : ZMod l // P u} = l - 3 := by
    rw [Fintype.card_subtype]
    have hset : (univ.filter P) = univ \ ({0, w, -w} : Finset (ZMod l)) := by
      ext u; simp only [P, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
      tauto
    have h3 : ({0, w, -w} : Finset (ZMod l)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simpa using hwneg
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hw, Ne.symm hnegw⟩
    rw [hset, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, h3]
  refine ⟨_, inferInstance, R, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card_units]
    exact Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _
  · intro ι i k hik
    rcases ι with ⟨_, v⟩ | ⟨j, u⟩ | ⟨_, b⟩
    · exact relc v v.ne_zero
    · simp only [R]
      by_cases hi : i = j
      · subst hi
        rw [if_pos rfl, if_neg (Ne.symm hik)]
        simpa using rel0u u u.2
      · rw [if_neg hi]
        by_cases hk : k = j
        · subst hk
          rw [if_pos rfl]
          simpa using relu0 u u.2
        · rw [if_neg hk]; exact relc u u.2.1
    · simp only [R]
      cases b
      · exact relc _ hnegw
      · exact relc _ hw
  · intro i x
    set α := x - h with hα
    have hxh : ∀ c : ZMod l, (h + c = x ↔ c = α) := by
      intro c; rw [hα]; constructor
      · intro hc; rw [← hc]; ring
      · intro hc; rw [hc]; ring
    have hA : (∑ v : (ZMod l)ˣ, if h + (v : ZMod l) = x then 1 else 0) = if α = 0 then 0 else 1 := by
      simp only [hxh]; exact sum_units_ite_eq α
    have hB : ∀ j : Fin s, (∑ u : {u : ZMod l // P u},
        if (if i = j then h else h + (u : ZMod l)) = x then 1 else 0) =
        if i = j then (if α = 0 then l - 3 else 0) else (if P α then 1 else 0) := by
      intro j
      by_cases hij : i = j
      · simp only [if_pos hij]
        have : (h = x) ↔ α = 0 := by rw [hα]; constructor <;> intro hc
                                     · rw [← hc]; ring
                                     · linear_combination -hc
        by_cases h0 : α = 0
        · simp [this.mpr h0, h0, hcardP]
        · simp [show ¬ h = x from fun hc => h0 (this.mp hc), h0]
      · simp only [if_neg hij, hxh]; exact sum_subtype_ite_eq P α
    have hC : (∑ b : Bool, if h + (if b then w else -w) = x then 1 else 0) =
        (if α = w then 1 else 0) + (if α = -w then 1 else 0) := by
      rw [Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false, hxh]
      by_cases h1 : α = w <;> by_cases h2' : α = -w <;> simp [h1, h2', eq_comm] <;>
        exact ⟨fun hc => h1 hc.symm, fun hc => h2' hc.symm⟩
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [R, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hA, hC]
    rw [Finset.sum_congr rfl (fun j _ => hB j)]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hc1 : (univ.filter (fun j : Fin s => i = j)).card = 1 := by
      rw [Finset.card_eq_one]; exact ⟨i, by ext j; simp [eq_comm]⟩
    have hc2 : (univ.filter (fun j : Fin s => ¬ i = j)).card = s - 1 := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin s))) (fun j => i = j)
      rw [card_univ, Fintype.card_fin, hc1] at this
      omega
    rw [hc1, hc2]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card_units,
      Nat.totient_prime hl.out, hcardP, Fintype.card_bool]
    have hls : s + 2 ≤ l := by omega
    have key : (l - s - 2) * (l - 1) + (s * (l - 3) + (s - 1) * 2) = (l - 3) * l := by
      zify [hls, show 3 ≤ l by omega, show 1 ≤ l by omega, hs1, show 2 ≤ l - s by omega,
        show s ≤ l by omega]
      ring
    rw [key]
    by_cases h0 : α = 0
    · have h1 : ¬ α = w := by rw [h0]; exact Ne.symm hw
      have h2' : ¬ α = -w := by rw [h0]; exact Ne.symm hnegw
      have hP : ¬ P α := fun hp => hp.1 h0
      rw [if_pos h0, if_pos h0, if_neg h1, if_neg h2', if_neg hP]
      simp only [mul_zero, mul_one, zero_add, add_zero, one_mul]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : α = w
      · have h2' : ¬ α = -w := by rw [h1]; exact hwneg
        have hP : ¬ P α := fun hp => hp.2.1 h1
        rw [if_pos h1, if_neg h2', if_neg hP]
        simp only [mul_zero, mul_one, zero_add, add_zero, one_mul]
        congr 1; omega
      · by_cases h2' : α = -w
        · have hP : ¬ P α := fun hp => hp.2.2 h2'
          rw [if_neg h1, if_pos h2', if_neg hP]
          simp only [mul_zero, mul_one, zero_add, add_zero, one_mul]
          congr 1; omega
        · have hP : P α := ⟨h0, h1, h2'⟩
          rw [if_neg h1, if_neg h2', if_pos hP]
          simp only [mul_zero, mul_one, zero_add, add_zero, one_mul]
          congr 1; omega

/-- A Katona family of width `s` at every prime `l ≥ 2s + 1`, for every `z`. -/
theorem kfam_prime {s : ℕ} (hs2 : 2 ≤ s) (hs : 2 * s + 1 ≤ l) (z : ZMod l) : KFam l s z := by
  by_cases hz : z = 0
  · subst hz; exact kfam_prime_zero (by omega) hs
  · exact kfam_prime_ne hs2 hs z hz

end Local

/-- Katona families on `Z/P` for `P` a product of distinct primes `≥ 2s + 1`. -/
theorem kfam_prod {s : ℕ} (hs2 : 2 ≤ s) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 2 * s + 1 ≤ p) :
    ∀ P : ℕ, P = ∏ p ∈ S, p → ∀ z : ZMod P, KFam P s z := by
  induction S using Finset.induction_on with
  | empty =>
    intro P hP z
    simp only [Finset.prod_empty] at hP
    subst hP
    refine ⟨Unit, inferInstance, fun _ _ => 0, by simp, ?_, ?_⟩
    · intro _ _ _ _
      exact ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩
    · intro i x
      have : (0 : ZMod 1) = x := Subsingleton.elim _ _
      simp [this]
  | insert l S hlS IH =>
    intro P hP z
    have hl := hS l (mem_insert_self l S)
    have IH' := IH (fun p hp => hS p (mem_insert_of_mem hp))
    rw [Finset.prod_insert hlS] at hP
    have hcop : Nat.Coprime l (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right (fun p hpS => ?_)
      have hp := hS p (mem_insert_of_mem hpS)
      exact (Nat.coprime_primes hl.1 hp.1).mpr (fun h => hlS (h ▸ hpS))
    subst hP
    have : Fact l.Prime := ⟨hl.1⟩
    exact kfam_mul hcop z (kfam_prime hs2 hl.2 _) (IH' _ rfl _)

/-- Reduction mod the radical preserves and reflects units. -/
theorem isUnit_of_redMod_rad {Q : ℕ} [NeZero Q] (c : ZMod Q)
    (h : IsUnit (redMod (∏ p ∈ Q.primeFactors, p) (Nat.prod_primeFactors_dvd Q) c)) : IsUnit c := by
  set rad := ∏ p ∈ Q.primeFactors, p
  have hrad0 : rad ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have : NeZero rad := ⟨hrad0⟩
  rw [redMod, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.isUnit_iff_coprime] at h
  rw [← ZMod.natCast_zmod_val c, ZMod.isUnit_iff_coprime]
  refine Nat.coprime_of_dvd (fun k hk hkc hkQ => ?_)
  have hkmem : k ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkQ, NeZero.ne Q⟩
  have hkrad : k ∣ rad := Finset.dvd_prod_of_mem _ hkmem
  have := Nat.dvd_gcd hkc hkrad
  rw [h] at this
  exact hk.one_lt.ne' (Nat.dvd_one.mp this)

/-- **Lemma S** (`att/A2` Claim 2). -/
theorem lemmaS : LemmaS := by
  intro Q _ hQ hQ1 z X hX
  have hl0 : Q.minFac.Prime := Nat.minFac_prime hQ1.ne'
  have hl0odd : Q.minFac % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hQ (Nat.minFac_dvd Q))
  by_cases h3 : Q.minFac = 3
  · rw [h3]
    have : X.card ≤ Q := (card_le_univ X).trans (ZMod.card Q).le
    omega
  have hl5 : 5 ≤ Q.minFac := by have := hl0.two_le; omega
  set s := (Q.minFac - 1) / 2 with hsdef
  have hs2 : 2 ≤ s := by omega
  have hsl : Q.minFac - 1 = 2 * s := by omega
  set rad := ∏ p ∈ Q.primeFactors, p with hraddef
  have hraddvd : rad ∣ Q := Nat.prod_primeFactors_dvd Q
  have hrad0 : rad ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have : NeZero rad := ⟨hrad0⟩
  have hS : ∀ p ∈ Q.primeFactors, p.Prime ∧ 2 * s + 1 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp, ?_⟩
    have := Nat.minFac_le_of_dvd hpp.two_le (Nat.dvd_of_mem_primeFactors hp)
    omega
  set π := redMod rad hraddvd
  have hF := kfam_prod hs2 Q.primeFactors hS rad rfl (π z)
  -- the image of `X` has the pair property mod `rad`
  have hXπ : ∀ a ∈ X.image π, ∀ b ∈ X.image π, PairRel (π z) a b := by
    intro a' ha' b' hb' hrel
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    apply hX a ha b hb
    obtain ⟨u1, u2, u3⟩ := hrel
    refine ⟨isUnit_of_redMod_rad _ ?_, isUnit_of_redMod_rad _ ?_, isUnit_of_redMod_rad _ ?_⟩
    · simpa only [map_add, map_sub] using u1
    · simpa only [map_add, map_sub] using u2
    · simpa only [map_add, map_neg] using u3
  have hK := katona_bound hF (X.image π) hXπ
  have hfib : X.card ≤ (Q / rad) * (X.image π).card := by
    refine Finset.card_le_mul_card_image X (Q / rad) (fun y _ => ?_)
    refine le_trans (card_le_card ?_) (card_redMod_fibre_le hraddvd (Nat.pos_of_ne_zero hrad0) y)
    intro c hc
    simp only [mem_filter] at hc
    simp only [mem_filter, mem_univ, true_and]
    exact hc.2
  have hQr : Q / rad * rad = Q := Nat.div_mul_cancel hraddvd
  rw [hsl]
  calc X.card * (2 * s) ≤ (Q / rad) * (X.image π).card * (2 * s) := Nat.mul_le_mul_right _ hfib
    _ = 2 * ((Q / rad) * ((X.image π).card * s)) := by ring
    _ ≤ 2 * ((Q / rad) * rad) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hK)
    _ = 2 * Q := by rw [hQr]

/-- **Theorem A** (`att/A2` Claim 3): for every odd `q > 1`, `g(q, 2) = 1 - 1/p_min(q)`. -/
theorem oddHit_two {q : ℕ} [NeZero q] (hq : Odd q) (hq1 : 1 < q) :
    oddHit q 2 = 1 - 1 / (q.minFac : ℚ) :=
  oddHit_two_of_lemmaS lemmaS hq hq1

end RamseyGoldbach
