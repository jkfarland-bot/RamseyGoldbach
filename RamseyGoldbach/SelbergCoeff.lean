/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
module

public import RamseyGoldbach.SelbergFourier

@[expose] public section

/-!
# The Fourier coefficients of the Selberg majorant are small

Green–Tao (2006, Proposition 7.1, (7.12)) bound the coefficients `w(q)` of `SelbergFourier.lean` by
`|w(q)| ≤ 3^{ω(q)}/φ(q)` for squarefree `q`. We prove the slightly weaker `|w(q)| ≤ τ(q)³/φ(q)`
(`abs_selW_le`), which is still `≪_ε q^{ε−1}`, the form (3.4) used in their restriction argument.

Route (our own arrangement of the Ramaré–Ruzsa computation):
1. for squarefree `q`, `1_{q ∣ l} = ∑_{e ∣ q, (e,l)=1} μ(e)`, so `w(q) = G ∑_{e ∣ q} μ(e) Z(e)` with
   `Z(e) = ∑_{(d₁d₂, e)=1} λλ/[d₁,d₂]`;
2. `Z(e) = ∑_k φ(k) Y(k,e)²` (the `gcd = ∑ φ` diagonalisation, `sum_lcm_eq`), and
   `Y(k,e) = μ(k)/(φ(k)G) ∑_{f ∣ e, kf ≤ R} μ²(f)/φ(f)` for `(k,e) = 1` (from `selY_eq`);
3. the sum over `e` collapses to pairs `f₁, f₂` with `[f₁,f₂] = q/(q,k)`, each of weight `≤ 1/φ(q/(q,k))`.
-/

namespace RamseyGoldbach

open Finset ArithmeticFunction

/-- The `gcd = ∑_{k ∣ gcd} φ(k)` diagonalisation of a quadratic form with the lcm kernel. -/
theorem sum_lcm_eq (R : ℕ) (c : ℕ → ℝ) :
    ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, c a * c b / (Nat.lcm a b : ℝ) =
      ∑ k ∈ Icc 1 R, (Nat.totient k : ℝ) * (∑ a ∈ Icc 1 R, if k ∣ a then c a / a else 0) ^ 2 := by
  have hexp : ∀ a ∈ Icc 1 R, ∀ b ∈ Icc 1 R, c a * c b / (Nat.lcm a b : ℝ) =
      ∑ k ∈ Icc 1 R, (Nat.totient k : ℝ) *
        ((if k ∣ a then c a / a else 0) * (if k ∣ b then c b / b else 0)) := by
    intro a ha b hb
    have ha1 := (mem_Icc.mp ha).1
    have hb1 := (mem_Icc.mp hb).1
    have hgcd : (Nat.gcd a b : ℝ) = ∑ k ∈ Icc 1 R, if k ∣ a ∧ k ∣ b then (Nat.totient k : ℝ) else 0 := by
      rw [← sum_filter]
      have hset : (Icc 1 R).filter (fun k => k ∣ a ∧ k ∣ b) = (Nat.gcd a b).divisors := by
        ext k
        simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨-, h⟩; exact ⟨h, (Nat.gcd_pos_of_pos_left b (by omega)).ne'⟩
        · rintro ⟨h, -⟩
          have := Nat.le_of_dvd (by omega) h.1
          exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), by have := (mem_Icc.mp ha).2; omega⟩, h⟩
      rw [hset, ← Nat.cast_sum, Nat.sum_totient]
    have hl : (Nat.lcm a b : ℝ) = a * b / Nat.gcd a b := by
      have h := Nat.gcd_mul_lcm a b
      have hg : (Nat.gcd a b : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left b (by omega)).ne'
      rw [eq_div_iff hg, mul_comm]; exact_mod_cast h
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    have hg0 : (Nat.gcd a b : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left b (by omega)).ne'
    have : c a * c b / (Nat.lcm a b : ℝ) = c a / a * (c b / b) * Nat.gcd a b := by
      rw [hl]; field_simp
    rw [this, hgcd, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hka : k ∣ a <;> by_cases hkb : k ∣ b <;> simp [hka, hkb]; ring
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => hexp a ha b hb]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]

/-- For squarefree `q`, the divisors of `q` coprime to `l` are the divisors of `q/(q,l)`. -/
theorem divisors_filter_coprime {q l : ℕ} (hq : Squarefree q) :
    q.divisors.filter (fun e => Nat.Coprime e l) = (q / Nat.gcd q l).divisors := by
  have hq0 := hq.ne_zero
  have hg0 : Nat.gcd q l ≠ 0 := Nat.gcd_ne_zero_left hq0
  have hgq : Nat.gcd q l ∣ q := Nat.gcd_dvd_left q l
  have hcop : Nat.Coprime (q / Nat.gcd q l) (Nat.gcd q l) :=
    Nat.coprime_of_squarefree_mul (by rwa [Nat.div_mul_cancel hgq])
  have hq'0 : q / Nat.gcd q l ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hgq) (Nat.pos_of_ne_zero hg0)).ne'
  ext e
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨heq, -⟩, hel⟩
    refine ⟨?_, hq'0⟩
    have hcg : Nat.Coprime e (Nat.gcd q l) := Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right q l) hel
    exact hcg.dvd_of_dvd_mul_right (by rwa [Nat.div_mul_cancel hgq])
  · rintro ⟨he, -⟩
    refine ⟨⟨he.trans (Nat.div_dvd_of_dvd hgq), hq0⟩, ?_⟩
    have hcg : Nat.Coprime e (Nat.gcd q l) := Nat.Coprime.coprime_dvd_left he hcop
    have h1 : Nat.gcd e l ∣ Nat.gcd q l :=
      Nat.gcd_dvd_gcd_of_dvd_left l (he.trans (Nat.div_dvd_of_dvd hgq))
    have h2 : Nat.gcd e l ∣ Nat.gcd e (Nat.gcd q l) := Nat.dvd_gcd (Nat.gcd_dvd_left e l) h1
    rw [hcg] at h2
    exact Nat.eq_one_of_dvd_one h2

/-- For squarefree `q`: `∑_{e ∣ q, (e,l)=1} μ(e) = 1_{q ∣ l}`. -/
theorem sum_moebius_coprime {q l : ℕ} (hq : Squarefree q) :
    ∑ e ∈ q.divisors, (if Nat.Coprime e l then (moebius e : ℝ) else 0) = if q ∣ l then 1 else 0 := by
  rw [← sum_filter, divisors_filter_coprime hq]
  have hq0 := hq.ne_zero
  have hgq : Nat.gcd q l ∣ q := Nat.gcd_dvd_left q l
  by_cases h : q ∣ l
  · rw [ite_eq_left h, Nat.gcd_eq_left h, Nat.div_self (Nat.pos_of_ne_zero hq0)]; simp
  · rw [ite_eq_right h, sum_divisors_moebius_eq_zero]
    intro h1
    apply h
    have : Nat.gcd q l = q := by
      have := Nat.div_mul_cancel hgq; rw [h1, one_mul] at this; exact this
    rw [← this]; exact Nat.gcd_dvd_right q l

theorem coprime_lcm_iff {e a b : ℕ} : Nat.Coprime e (Nat.lcm a b) ↔ Nat.Coprime e a ∧ Nat.Coprime e b :=
  ⟨fun h => ⟨h.coprime_dvd_right (Nat.dvd_lcm_left a b), h.coprime_dvd_right (Nat.dvd_lcm_right a b)⟩,
    fun h => (Nat.Coprime.mul_right h.1 h.2).coprime_dvd_right (Nat.lcm_dvd_mul a b)⟩

/-- `λ_a` restricted to `(a, e) = 1`. -/
noncomputable def selLamC (R e a : ℕ) : ℝ := if Nat.Coprime e a then selLam R a else 0

/-- `Y(k, e) = ∑_{k ∣ a ≤ R, (a,e)=1} λ_a / a`. -/
noncomputable def selYC (R k e : ℕ) : ℝ := ∑ a ∈ Icc 1 R, if k ∣ a then selLamC R e a / a else 0

/-- Step 1: for squarefree `q`, `w(q) = G ∑_{e ∣ q} μ(e) ∑_k φ(k) Y(k,e)²`. -/
theorem selW_eq_sum_e (R : ℕ) {q : ℕ} (hq : Squarefree q) :
    selW R q = selG R * ∑ e ∈ q.divisors, (moebius e : ℝ) *
      ∑ k ∈ Icc 1 R, (Nat.totient k : ℝ) * selYC R k e ^ 2 := by
  unfold selW
  congr 1
  have h1 : ∀ a ∈ Icc 1 R, ∀ b ∈ Icc 1 R,
      (if q ∣ Nat.lcm a b then selLam R a * selLam R b / (Nat.lcm a b : ℝ) else 0) =
      ∑ e ∈ q.divisors, (moebius e : ℝ) * (selLamC R e a * selLamC R e b / (Nat.lcm a b : ℝ)) := by
    intro a _ b _
    have := sum_moebius_coprime (l := Nat.lcm a b) hq
    rw [show (if q ∣ Nat.lcm a b then selLam R a * selLam R b / (Nat.lcm a b : ℝ) else 0) =
      (if q ∣ Nat.lcm a b then (1 : ℝ) else 0) * (selLam R a * selLam R b / (Nat.lcm a b : ℝ)) by
        split_ifs <;> simp, ← this, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    unfold selLamC
    rw [ite_mul, zero_mul]
    simp only [coprime_lcm_iff]
    by_cases ha : Nat.Coprime e a
    · by_cases hb : Nat.Coprime e b
      · rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb]
      · rw [ite_eq_right (fun h => hb h.2), ite_eq_right hb]; simp
    · rw [ite_eq_right (fun h => ha h.1), ite_eq_right ha]; simp
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => h1 a ha b hb]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  unfold selYC
  rw [← sum_lcm_eq R (selLamC R e), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]

/-- `∑_{f ∣ e, f ∣ a} μ(f) = 1_{(e,a)=1}`. -/
theorem sum_moebius_dvd_both {e : ℕ} (he : e ≠ 0) (a : ℕ) :
    ∑ f ∈ e.divisors, (if f ∣ a then (moebius f : ℝ) else 0) = if Nat.Coprime e a then 1 else 0 := by
  rw [← sum_filter]
  have hset : e.divisors.filter (· ∣ a) = (Nat.gcd e a).divisors := by
    ext f
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left he⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨h1, he⟩, h2⟩⟩
  rw [hset]
  by_cases h : Nat.Coprime e a
  · rw [ite_eq_left h, show Nat.gcd e a = 1 from h]; simp
  · rw [ite_eq_right h, sum_divisors_moebius_eq_zero h]

theorem selY_eq_zero_of_lt {R m : ℕ} (hm : R < m) : selY R m = 0 := by
  unfold selY
  rw [filter_false_of_mem, sum_empty]
  intro a ha hma
  have := mem_Icc.mp ha
  have := Nat.le_of_dvd (by omega) hma
  omega

/-- Step 2: `Y(k,e) = μ(k)/(φ(k)G) ∑_{f ∣ e, kf ≤ R} μ²(f)/φ(f)` for `(k,e) = 1`. -/
theorem selYC_eq {R k e : ℕ} (hR : 1 ≤ R) (he : Squarefree e) (hk : k ∈ Icc 1 R) (hke : Nat.Coprime k e) :
    selYC R k e = (moebius k : ℝ) / (Nat.totient k * selG R) *
      ∑ f ∈ e.divisors, if k * f ≤ R then ((moebius f : ℝ)) ^ 2 / Nat.totient f else 0 := by
  have he0 := he.ne_zero
  have hk1 := (mem_Icc.mp hk).1
  have hG := selG_one_le hR
  have h1 : selYC R k e = ∑ f ∈ e.divisors, (moebius f : ℝ) * selY R (k * f) := by
    unfold selYC selLamC selY
    have hpt : ∀ a ∈ Icc 1 R, (if k ∣ a then (if Nat.Coprime e a then selLam R a else 0) / a else 0) =
        ∑ f ∈ e.divisors, (moebius f : ℝ) * (if k * f ∣ a then selLam R a / a else 0) := by
      intro a _
      have hs := sum_moebius_dvd_both he0 a
      have hc : ∀ f ∈ e.divisors, (k ∣ a ∧ f ∣ a ↔ k * f ∣ a) := by
        intro f hf
        have hkf : Nat.Coprime k f := hke.coprime_dvd_right (Nat.dvd_of_mem_divisors hf)
        exact ⟨fun h => hkf.mul_dvd_of_dvd_of_dvd h.1 h.2,
          fun h => ⟨(dvd_mul_right k f).trans h, (dvd_mul_left f k).trans h⟩⟩
      by_cases hka : k ∣ a
      · rw [ite_eq_left hka]
        have : (if Nat.Coprime e a then selLam R a else 0) / a =
            (∑ f ∈ e.divisors, (if f ∣ a then (moebius f : ℝ) else 0)) * (selLam R a / a) := by
          rw [hs]; split_ifs <;> simp
        rw [this, sum_mul]
        refine sum_congr rfl fun f hf => ?_
        by_cases hfa : f ∣ a
        · rw [ite_eq_left hfa, ite_eq_left ((hc f hf).mp ⟨hka, hfa⟩)]
        · rw [ite_eq_right hfa, ite_eq_right (fun h => hfa ((hc f hf).mpr h).2)]; simp
      · rw [ite_eq_right hka]
        refine (sum_eq_zero fun f hf => ?_).symm
        rw [ite_eq_right (fun h => hka ((hc f hf).mpr h).1), mul_zero]
    rw [sum_congr rfl hpt, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [← mul_sum, sum_filter]
  rw [h1, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  have hkf : Nat.Coprime k f := hke.coprime_dvd_right (Nat.dvd_of_mem_divisors hf)
  have hf1 : 0 < f := Nat.pos_of_mem_divisors hf
  split_ifs with hle
  · rw [selY_eq hR (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hf1.ne'), hle⟩),
      isMultiplicative_moebius.map_mul_of_coprime hkf, Nat.totient_mul hkf]
    have hφk : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk1
    have hφf : (0 : ℝ) < Nat.totient f := by exact_mod_cast Nat.totient_pos.mpr hf1
    have hG0 : selG R ≠ 0 := by linarith
    push_cast
    field_simp
  · rw [selY_eq_zero_of_lt (by omega), mul_zero, mul_zero]

theorem selYC_eq_zero {R k e : ℕ} (hke : ¬ Nat.Coprime k e) : selYC R k e = 0 := by
  unfold selYC selLamC
  refine sum_eq_zero fun a _ => ?_
  split_ifs with h1 h2
  · exact absurd (Nat.Coprime.coprime_dvd_left h1 h2.symm) hke
  · simp
  · rfl

/-- `S(k,e) = ∑_{f ∣ e, kf ≤ R} μ²(f)/φ(f)`. -/
noncomputable def selS2 (R k e : ℕ) : ℝ :=
  ∑ f ∈ e.divisors, if k * f ≤ R then ((moebius f : ℝ)) ^ 2 / Nat.totient f else 0

/-- `E(k) = ∑_{e ∣ q, (k,e)=1} μ(e) S(k,e)²`. -/
noncomputable def selE (R q k : ℕ) : ℝ :=
  ∑ e ∈ q.divisors, if Nat.Coprime k e then (moebius e : ℝ) * selS2 R k e ^ 2 else 0

/-- Step 3: `w(q) = (1/G) ∑_{k ≤ R} μ²(k)/φ(k) · E(k)` for squarefree `q`. -/
theorem selW_eq_sum_k {R q : ℕ} (hR : 1 ≤ R) (hq : Squarefree q) :
    selW R q = 1 / selG R * ∑ k ∈ Icc 1 R, ((moebius k : ℝ)) ^ 2 / Nat.totient k * selE R q k := by
  have hG := selG_one_le hR
  have hG0 : selG R ≠ 0 := by linarith
  rw [selW_eq_sum_e R hq]
  have hpt : ∀ e ∈ q.divisors, ∀ k ∈ Icc 1 R, (moebius e : ℝ) * ((Nat.totient k : ℝ) * selYC R k e ^ 2) =
      1 / selG R ^ 2 * (((moebius k : ℝ)) ^ 2 / Nat.totient k *
        (if Nat.Coprime k e then (moebius e : ℝ) * selS2 R k e ^ 2 else 0)) := by
    intro e he k hk
    have hesq : Squarefree e := hq.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
    have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hk).1
    split_ifs with hke
    · rw [selYC_eq hR hesq hk hke, ← selS2]
      field_simp
    · rw [selYC_eq_zero hke]; simp
  rw [sum_congr rfl fun e he => (mul_sum _ _ _).trans (sum_congr rfl fun k hk => hpt e he k hk)]
  rw [sum_comm]
  simp_rw [← mul_sum]
  unfold selE
  rw [← mul_assoc, show selG R * (1 / selG R ^ 2) = 1 / selG R by field_simp]

theorem totient_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : Nat.totient a ≤ Nat.totient b :=
  Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb)) (Nat.totient_dvd_of_dvd h)

/-- For squarefree `[a, b]`: `φ([a,b]) ≤ φ(a) φ(b)`. -/
theorem totient_lcm_le {a b : ℕ} (hb : b ≠ 0) (hl : Squarefree (Nat.lcm a b)) :
    Nat.totient (Nat.lcm a b) ≤ Nat.totient a * Nat.totient b := by
  have hg : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have hlcm : Nat.lcm a b = a * (b / Nat.gcd a b) := by
    rw [Nat.lcm, Nat.mul_div_assoc a hg]
  rw [hlcm] at hl ⊢
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hl)]
  exact Nat.mul_le_mul_left _ (totient_le_of_dvd hb (Nat.div_dvd_of_dvd hg))

/-- Step 4: `|E(k)| ≤ τ(q)²/φ(q/(q,k))` for squarefree `q`. -/
theorem abs_selE_le {R q k : ℕ} (hq : Squarefree q) :
    |selE R q k| ≤ (q.divisors.card : ℝ) ^ 2 / Nat.totient (q / Nat.gcd q k) := by
  set q' := q / Nat.gcd q k with hq'
  have hq0 := hq.ne_zero
  have hgq : Nat.gcd q k ∣ q := Nat.gcd_dvd_left q k
  have hq'd : q' ∣ q := Nat.div_dvd_of_dvd hgq
  have hq'0 : q' ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hq'd))
  have hq'sq : Squarefree q' := hq.squarefree_of_dvd hq'd
  have hφ' : (0 : ℝ) < Nat.totient q' := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq'0)
  set t : ℕ → ℝ := fun f => if k * f ≤ R then ((moebius f : ℝ)) ^ 2 / Nat.totient f else 0 with ht
  -- reduce to divisors of q'
  have h1 : selE R q k = ∑ e ∈ q'.divisors, (moebius e : ℝ) * selS2 R k e ^ 2 := by
    unfold selE
    rw [← sum_filter, ← divisors_filter_coprime hq]
    exact sum_congr (filter_congr fun e _ => Nat.coprime_comm) fun _ _ => rfl
  have hS : ∀ e ∈ q'.divisors, selS2 R k e = ∑ f ∈ q'.divisors, if f ∣ e then t f else 0 := by
    intro e he
    rw [← sum_filter]
    unfold selS2
    congr 1
    ext f
    simp only [mem_filter, Nat.mem_divisors]
    have hed := Nat.dvd_of_mem_divisors he
    have he0 : e ≠ 0 := fun h => hq'0 (Nat.eq_zero_of_zero_dvd (h ▸ hed))
    exact ⟨fun ⟨h1, _⟩ => ⟨⟨h1.trans hed, hq'0⟩, h1⟩, fun ⟨_, h2⟩ => ⟨h2, he0⟩⟩
  have h2 : selE R q k = ∑ f₁ ∈ q'.divisors, ∑ f₂ ∈ q'.divisors, t f₁ * t f₂ *
      ∑ e ∈ q'.divisors, (if Nat.lcm f₁ f₂ ∣ e then (moebius e : ℝ) else 0) := by
    have h2a : selE R q k = ∑ e ∈ q'.divisors, ∑ f₁ ∈ q'.divisors, ∑ f₂ ∈ q'.divisors,
        (moebius e : ℝ) * ((if f₁ ∣ e then t f₁ else 0) * (if f₂ ∣ e then t f₂ else 0)) := by
      rw [h1]
      refine sum_congr rfl fun e he => ?_
      rw [hS e he, sq, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ => mul_sum _ _ _
    rw [h2a, sum_comm, sum_congr rfl fun f₁ _ => sum_comm]
    refine sum_congr rfl fun f₁ _ => sum_congr rfl fun f₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h₁ : f₁ ∣ e <;> by_cases h₂ : f₂ ∣ e <;>
      simp [h₁, h₂, Nat.lcm_dvd_iff] <;> ring
  have hM : ∀ f₁ ∈ q'.divisors, ∀ f₂ ∈ q'.divisors,
      ∑ e ∈ q'.divisors, (if Nat.lcm f₁ f₂ ∣ e then (moebius e : ℝ) else 0) =
        if Nat.lcm f₁ f₂ = q' then (moebius q' : ℝ) else 0 := by
    intro f₁ hf₁ f₂ hf₂
    have hl : Nat.lcm f₁ f₂ ∣ q' := Nat.lcm_dvd (Nat.dvd_of_mem_divisors hf₁) (Nat.dvd_of_mem_divisors hf₂)
    rw [← sum_filter]
    split_ifs with heq
    · have : q'.divisors.filter (Nat.lcm f₁ f₂ ∣ ·) = {q'} := by
        ext e
        simp only [mem_filter, Nat.mem_divisors, mem_singleton]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => Nat.dvd_antisymm h1 (heq ▸ h2),
          fun h => ⟨⟨h ▸ dvd_rfl, hq'0⟩, h ▸ hl⟩⟩
      rw [this, sum_singleton]
    · exact sum_moebius_multiples hq'sq hl (Ne.symm heq)
  rw [h2, sum_congr rfl fun f₁ hf₁ => sum_congr rfl fun f₂ hf₂ => by rw [hM f₁ hf₁ f₂ hf₂]]
  have hpt : ∀ f₁ ∈ q'.divisors, ∀ f₂ ∈ q'.divisors,
      |t f₁ * t f₂ * (if Nat.lcm f₁ f₂ = q' then (moebius q' : ℝ) else 0)| ≤ 1 / Nat.totient q' := by
    intro f₁ hf₁ f₂ hf₂
    split_ifs with heq
    · have hf₁0 : 0 < f₁ := Nat.pos_of_mem_divisors hf₁
      have hf₂0 : 0 < f₂ := Nat.pos_of_mem_divisors hf₂
      have hφ1 : (0 : ℝ) < Nat.totient f₁ := by exact_mod_cast Nat.totient_pos.mpr hf₁0
      have hφ2 : (0 : ℝ) < Nat.totient f₂ := by exact_mod_cast Nat.totient_pos.mpr hf₂0
      have hμ : ∀ m : ℕ, |(moebius m : ℝ)| ≤ 1 := fun m => by exact_mod_cast abs_moebius_le_one
      have ht' : ∀ f : ℕ, 0 < f → |t f| ≤ 1 / Nat.totient f := by
        intro f hf
        have hφ : (0 : ℝ) < Nat.totient f := by exact_mod_cast Nat.totient_pos.mpr hf
        simp only [ht]
        split_ifs
        · rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hφ.le)]
          exact div_le_div_of_nonneg_right ((sq_le_one_iff_abs_le_one _).mpr (hμ f)) hφ.le
        · simp only [abs_zero]; positivity
      have hlcm : (Nat.totient q' : ℝ) ≤ Nat.totient f₁ * Nat.totient f₂ := by
        have := totient_lcm_le hf₂0.ne' (heq ▸ hq'sq)
        rw [heq] at this
        exact_mod_cast this
      rw [abs_mul, abs_mul]
      calc |t f₁| * |t f₂| * |(moebius q' : ℝ)| ≤ 1 / Nat.totient f₁ * (1 / Nat.totient f₂) * 1 := by
            gcongr
            · exact ht' f₁ hf₁0
            · exact ht' f₂ hf₂0
            · exact hμ q'
        _ = 1 / (Nat.totient f₁ * Nat.totient f₂) := by ring
        _ ≤ 1 / Nat.totient q' := by gcongr
    · simp only [mul_zero, abs_zero]; positivity
  have hcard : (q'.divisors.card : ℝ) ≤ q.divisors.card := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hq0 hq'd)
  calc |∑ f₁ ∈ q'.divisors, ∑ f₂ ∈ q'.divisors, t f₁ * t f₂ *
        (if Nat.lcm f₁ f₂ = q' then (moebius q' : ℝ) else 0)|
      ≤ ∑ f₁ ∈ q'.divisors, ∑ f₂ ∈ q'.divisors, (1 : ℝ) / Nat.totient q' :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f₁ hf₁ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f₂ hf₂ => hpt f₁ hf₁ f₂ hf₂))
    _ = (q'.divisors.card : ℝ) ^ 2 / Nat.totient q' := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (q.divisors.card : ℝ) ^ 2 / Nat.totient q' := by gcongr

theorem totient_eq_div_gcd_mul {q k : ℕ} (hq : Squarefree q) :
    Nat.totient q = Nat.totient (q / Nat.gcd q k) * Nat.totient (Nat.gcd q k) := by
  have hgq : Nat.gcd q k ∣ q := Nat.gcd_dvd_left q k
  have hcop : Nat.Coprime (q / Nat.gcd q k) (Nat.gcd q k) :=
    Nat.coprime_of_squarefree_mul (by rwa [Nat.div_mul_cancel hgq])
  rw [← Nat.totient_mul hcop, Nat.div_mul_cancel hgq]

/-- `∑_{k ≤ R} μ²(k) φ((q,k))/φ(k) ≤ τ(q) G(R)`. -/
theorem sum_totient_gcd_le (R : ℕ) {q : ℕ} (hq : Squarefree q) :
    ∑ k ∈ Icc 1 R, ((moebius k : ℝ)) ^ 2 / Nat.totient k * Nat.totient (Nat.gcd q k) ≤
      q.divisors.card * selG R := by
  have hq0 := hq.ne_zero
  set H : ℕ → ℝ := fun m => ((moebius m : ℝ)) ^ 2 / Nat.totient m with hH
  have hmaps : ∀ k ∈ Icc 1 R, Nat.gcd q k ∈ q.divisors := fun k _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q k, hq0⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ g ∈ q.divisors, ∑ k ∈ (Icc 1 R).filter (fun k => Nat.gcd q k = g),
      ((moebius k : ℝ)) ^ 2 / Nat.totient k * Nat.totient (Nat.gcd q k) ≤ selG R := by
    intro g hg
    have hg0 : 0 < g := Nat.pos_of_mem_divisors hg
    set S := (Icc 1 R).filter (fun k => Nat.gcd q k = g) with hSdef
    have hpt : ∀ k ∈ S, ((moebius k : ℝ)) ^ 2 / Nat.totient k * Nat.totient (Nat.gcd q k) ≤ H (k / g) := by
      intro k hk
      simp only [hSdef, mem_filter, mem_Icc] at hk
      obtain ⟨⟨hk1, -⟩, hgk⟩ := hk
      have hgdk : g ∣ k := hgk ▸ Nat.gcd_dvd_right q k
      have hkg0 : 0 < k / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgdk) hg0
      have hHnn : 0 ≤ H (k / g) := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      by_cases hks : Squarefree k
      · have hcop : Nat.Coprime g (k / g) :=
          Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' hgdk])
        have hφk : Nat.totient k = Nat.totient g * Nat.totient (k / g) := by
          rw [← Nat.totient_mul hcop, Nat.mul_div_cancel' hgdk]
        have hφg : (0 : ℝ) < Nat.totient g := by exact_mod_cast Nat.totient_pos.mpr hg0
        have hφkg : (0 : ℝ) < Nat.totient (k / g) := by exact_mod_cast Nat.totient_pos.mpr hkg0
        have hμ1 : ((moebius k : ℝ)) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hks
        have hμ2 : ((moebius (k / g) : ℝ)) ^ 2 = 1 := by
          exact_mod_cast moebius_sq_eq_one_of_squarefree (hks.squarefree_of_dvd (Nat.div_dvd_of_dvd hgdk))
        simp only [hH, hμ1, hμ2, hgk, hφk, Nat.cast_mul]
        field_simp
        rfl
      · rw [moebius_eq_zero_of_not_squarefree hks]; simpa using hHnn
    refine (sum_le_sum hpt).trans ?_
    have hinj : Set.InjOn (fun k => k / g) ↑S := by
      intro k hk k' hk' heq
      simp only [hSdef, coe_filter, Set.mem_ofPred_eq, mem_Icc] at hk hk'
      have h1 : g ∣ k := hk.2 ▸ Nat.gcd_dvd_right q k
      have h2 : g ∣ k' := hk'.2 ▸ Nat.gcd_dvd_right q k'
      simp only at heq
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    rw [← sum_image (f := H) (g := fun k => k / g) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    intro m hm
    simp only [mem_image, hSdef, mem_filter, mem_Icc] at hm
    obtain ⟨k, ⟨⟨hk1, hkR⟩, hgk⟩, rfl⟩ := hm
    have hgdk : g ∣ k := hgk ▸ Nat.gcd_dvd_right q k
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hgdk) hg0, (Nat.div_le_self k g).trans hkR⟩
  calc ∑ g ∈ q.divisors, ∑ k ∈ (Icc 1 R).filter (fun k => Nat.gcd q k = g),
        ((moebius k : ℝ)) ^ 2 / Nat.totient k * Nat.totient (Nat.gcd q k)
      ≤ ∑ g ∈ q.divisors, selG R := sum_le_sum hfib
    _ = q.divisors.card * selG R := by rw [sum_const, nsmul_eq_mul]

/-- **The Fourier coefficients of the Selberg majorant** (Green–Tao, (7.12) and (3.4), in the form
`|w(q)| ≤ τ(q)³/φ(q)`): for squarefree `q`. With `selW_eq_zero_of_not_squarefree` this bounds every `w(q)`. -/
theorem abs_selW_le {R q : ℕ} (hR : 1 ≤ R) (hq : Squarefree q) :
    |selW R q| ≤ (q.divisors.card : ℝ) ^ 3 / Nat.totient q := by
  have hG := selG_one_le hR
  have hq0 := hq.ne_zero
  have hφq : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
  rw [selW_eq_sum_k hR hq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / selG R)]
  have hpt : ∀ k ∈ Icc 1 R, |((moebius k : ℝ)) ^ 2 / Nat.totient k * selE R q k| ≤
      (q.divisors.card : ℝ) ^ 2 / Nat.totient q *
        (((moebius k : ℝ)) ^ 2 / Nat.totient k * Nat.totient (Nat.gcd q k)) := by
    intro k hk
    have hφk : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hk).1
    have hgq : Nat.gcd q k ∣ q := Nat.gcd_dvd_left q k
    have hg0 : 0 < Nat.gcd q k := Nat.gcd_pos_of_pos_left k (Nat.pos_of_ne_zero hq0)
    have hφg : (0 : ℝ) < Nat.totient (Nat.gcd q k) := by exact_mod_cast Nat.totient_pos.mpr hg0
    have hq'0 : 0 < q / Nat.gcd q k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hgq) hg0
    have hφq' : (0 : ℝ) < Nat.totient (q / Nat.gcd q k) := by exact_mod_cast Nat.totient_pos.mpr hq'0
    have hE := abs_selE_le (R := R) (k := k) hq
    have hφ : (Nat.totient q : ℝ) = Nat.totient (q / Nat.gcd q k) * Nat.totient (Nat.gcd q k) := by
      exact_mod_cast totient_eq_div_gcd_mul (k := k) hq
    rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hφk.le)]
    calc ((moebius k : ℝ)) ^ 2 / Nat.totient k * |selE R q k|
        ≤ ((moebius k : ℝ)) ^ 2 / Nat.totient k *
          ((q.divisors.card : ℝ) ^ 2 / Nat.totient (q / Nat.gcd q k)) := by gcongr
      _ = (q.divisors.card : ℝ) ^ 2 / Nat.totient q *
          (((moebius k : ℝ)) ^ 2 / Nat.totient k * Nat.totient (Nat.gcd q k)) := by
          rw [hφ]; field_simp
  calc 1 / selG R * |∑ k ∈ Icc 1 R, ((moebius k : ℝ)) ^ 2 / Nat.totient k * selE R q k|
      ≤ 1 / selG R * ∑ k ∈ Icc 1 R, (q.divisors.card : ℝ) ^ 2 / Nat.totient q *
          (((moebius k : ℝ)) ^ 2 / Nat.totient k * Nat.totient (Nat.gcd q k)) := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hpt)
    _ = 1 / selG R * ((q.divisors.card : ℝ) ^ 2 / Nat.totient q *
          ∑ k ∈ Icc 1 R, ((moebius k : ℝ)) ^ 2 / Nat.totient k * Nat.totient (Nat.gcd q k)) := by
        rw [← mul_sum]
    _ ≤ 1 / selG R * ((q.divisors.card : ℝ) ^ 2 / Nat.totient q * (q.divisors.card * selG R)) := by
        gcongr
        exact sum_totient_gcd_le R hq
    _ = (q.divisors.card : ℝ) ^ 3 / Nat.totient q := by
        have hG0 : selG R ≠ 0 := by linarith
        field_simp

end RamseyGoldbach
