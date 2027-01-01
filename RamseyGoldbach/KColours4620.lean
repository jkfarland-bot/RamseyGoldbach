module

public import RamseyGoldbach.KColoursR10

@[expose] public section

/-!
# Solver colourings mod `4620`: `θ_k ≤ 87/385` (`k ≥ 20`) and `θ_k ≤ 83/385` (`k ≥ 28`)

AI disclosure: written by Claude (Anthropic).

`lb/LC/RESULT.md` Claim 3 (refereed in `lb/VL/REPORT.md` §6): explicit `10`- and `14`-colourings `F` of
the units mod `1155 = 3·5·7·11` (solver output, `lb/LC/code/col1155j10.json`, `col1155j14.json`) with
`|H(F)| = 522` resp. `498`, where `H(F)` is the set of classes mod `1155` that are a sum of two units of
the same colour. Lifted by `p ↦ (p mod 4, F(p mod 1155))` (LC Claim 1(b)) this gives a `20`- resp.
`28`-colouring of the primes whose monochromatic sums of two odd primes are `≡ 2 mod 4` and lie in
`H(F)` mod `1155`, apart from sums of two primes among `3, 5, 7, 11` (which get extra colours chosen so
that `s + p` stays in `H(F)`). Share `522/2310 = 87/385` and `498/2310 = 83/385`.

The colourings are stored as hexadecimal numbers (one hex digit per residue) and `H(F)` as a bit mask,
so the exhaustive pair check (`res_f10`, `res_f14`, about `484²` pairs each) is a kernel computation on
`Nat` literals by `decide +kernel`, with no `native_decide`.
-/

namespace RamseyGoldbach

open Finset

/-- A residue mod `1155` that a prime can have: `3`, `5`, `7`, `11`, or prime to `1155`. -/
abbrev OK1155 (a : ℕ) : Prop := a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 11 ∨ Nat.gcd a 1155 = 1

theorem prime_dvd_1155 {p : ℕ} (hp : p.Prime) (h : p ∣ 1155) : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  have e : (1155 : ℕ) = 3 * (5 * (7 * 11)) := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)))

theorem ok1155_of_prime {p : ℕ} (hp : p.Prime) : OK1155 (p % 1155) := by
  by_cases h : p ∣ 1155
  · rcases prime_dvd_1155 hp h with rfl | rfl | rfl | rfl <;> decide
  · right; right; right; right
    have hc : Nat.Coprime p 1155 := (Nat.Prime.coprime_iff_not_dvd hp).mpr h
    rw [← Nat.gcd_rec 1155 p, Nat.gcd_comm]
    exact hc

theorem prime_of_mod1155_small {p : ℕ} (hp : p.Prime)
    (h : p % 1155 = 3 ∨ p % 1155 = 5 ∨ p % 1155 = 7 ∨ p % 1155 = 11) : p ≤ 11 := by
  have key : ∀ r : ℕ, r.Prime → r ∣ 1155 → p % 1155 = r → p ≤ 11 := by
    intro r hr hr1 hpr
    have hrp : r ∣ p := by
      have : p % 1155 % r = 0 := by rw [hpr, Nat.mod_self]
      rw [Nat.mod_mod_of_dvd _ hr1] at this
      exact Nat.dvd_of_mod_eq_zero this
    have := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    subst this
    rcases prime_dvd_1155 hr hr1 with rfl | rfl | rfl | rfl <;> norm_num
  rcases h with h | h | h | h
  · exact key 3 (by norm_num) (by norm_num) h
  · exact key 5 (by norm_num) (by norm_num) h
  · exact key 7 (by norm_num) (by norm_num) h
  · exact key 11 (by norm_num) (by norm_num) h

/-- The residue check mod `1155` for a colouring `p ↦ j · [p ≡ 3 mod 4] + f (p mod 1155)` gives the
inclusion of its monochromatic sums into `s` mod `4620`, up to odd numbers and numbers `≤ 22`. -/
theorem monoSums_subset_of_1155 {k : ℕ} (col : PrimeColouring k) (j : ℕ) (f : ℕ → ℕ) (inH : ℕ → Prop)
    (s : Finset ℕ) (hcol : ∀ p, (col p : ℕ) = j * (p % 4 / 3) + f (p % 1155)) (hf : ∀ a, f a < j)
    (hres : ∀ a ∈ (Finset.range 1155).filter OK1155, ∀ b ∈ (Finset.range 1155).filter OK1155,
      f a = f b → inH ((a + b) % 1155) ∨
        ((a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 11) ∧ (b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 11)))
    (hs : ∀ n, n ∈ s ↔ n < 4620 ∧ n % 4 = 2 ∧ inH (n % 1155)) :
    monoSums col ⊆ {N | N % (2 * 2310) ∈ s} ∪ {N | N % 2 = 1} ∪ ↑(Finset.range 23) := by
  rintro N ⟨p, q, hp, hq, rfl, hc⟩
  have hv : j * (p % 4 / 3) + f (p % 1155) = j * (q % 4 / 3) + f (q % 1155) := by
    rw [← hcol, ← hcol, hc]
  simp only [Set.mem_union, Set.mem_ofPred_eq, coe_range, Set.mem_Iio]
  rcases hp.eq_two_or_odd with rfl | hpo
  · rcases hq.eq_two_or_odd with rfl | hqo
    · right; norm_num
    · left; right; omega
  rcases hq.eq_two_or_odd with rfl | hqo
  · left; right; omega
  have hfp := hf (p % 1155)
  have hfq := hf (q % 1155)
  have h4 : p % 4 / 3 = q % 4 / 3 ∧ f (p % 1155) = f (q % 1155) := by
    have h1 : p % 4 / 3 ≤ 1 := by omega
    have h2 : q % 4 / 3 ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with e1 | e1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with e2 | e2 <;>
      rw [e1, e2] at hv <;> omega
  have key := hres _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ok1155_of_prime hp⟩) _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ok1155_of_prime hq⟩) h4.2
  rcases key with h | ⟨h1, h2⟩
  · left; left
    rw [hs]
    refine ⟨Nat.mod_lt _ (by norm_num), ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (by norm_num)]
      have := h4.1
      clear hc hv h hcol hres hs hf hfp hfq
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases hp4 with e | e <;> rcases hq4 with e' | e' <;> rw [e, e'] at this <;>
        norm_num at this <;> omega
    · rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.add_mod]; exact h
  · right
    have := prime_of_mod1155_small hp h1
    have := prime_of_mod1155_small hq h2
    omega

theorem evenCount_res4620_le (s : Finset ℕ) (Z : ℕ) :
    evenCount ({N | N % (2 * 2310) ∈ s} ∪ {N | N % 2 = 1} ∪ ↑(Finset.range 23)) Z ≤
      s.card * (Z / (2 * 2310)) + (s.card + 23) := by
  calc evenCount ({N | N % (2 * 2310) ∈ s} ∪ {N | N % 2 = 1} ∪ ↑(Finset.range 23)) Z
      ≤ evenCount {N | N % (2 * 2310) ∈ s} Z + evenCount {N | N % 2 = 1} Z +
          evenCount ↑(Finset.range 23) Z :=
        (evenCount_union_le _ _ _).trans (by gcongr; exact evenCount_union_le _ _ _)
    _ ≤ s.card * (Z / (2 * 2310) + 1) + 0 + 23 := by
        gcongr
        · exact evenCount_mod_mem_le 2310 s Z
        · exact (evenCount_odd Z).le
        · exact (evenCount_finite_le (Finset.finite_toSet _) Z).trans (by simp)
    _ = s.card * (Z / (2 * 2310)) + (s.card + 23) := by ring

/-! ## 20 colours: `θ_k ≤ 87/385` -/

/-- The 10-colouring `F` of `U_1155` of `lb/LC/code/col1155j10.json` (hex digit `a` of this number, from the
right, is `F(a)`; non-units get `0`, except the primes `3, 5, 7, 11`, coloured `4, 5, 7, 1`). -/
def fm10 : ℕ := 0x690500080000100600100080020080390100670020500620000380000500300500670040180300500370040000040100300020100690500080040100020100680020080340100600020580620000380000500300500670000180300500070040500090100300020100640500080040100600100680020080300100670020080620000380000500300500670040180000500370040500040100300020100640000080040100600100680000080390100070020580600000380000500320500670040180300500370040500000100300020000640500080040100600100680020080040100670020580620000300000500320000670040180300500370000500090100000020100690500080040100620100680020080390100670020580600000380000000320500670040180300500370040500040100300020100640500000040100620000680020080390100670000580600000080000500300500670040100300500370040500090100300020100600500080040000620100680020080390100670020580020000380000500320500600040180300000370040500090100300000100690500080040100600100680020000340100670020580600000380000500300500670040080300500370040500090100300020100040500080040100620100600020080340000670020580600000380000500300500070040180300500370040500040100300020100690500080040100600100680020080340100670020580600000380000500020500670040180300500300040500040100370524100

/-- The hit set `H(F) ⊆ Z/1155` of the 10-colouring (bit `n` is `[n ∈ H(F)]`), `|H(F)| = 522`. -/
def hm10 : ℕ := 0x6894d325a65b0c36996932ca45b44a6992d32d861b4cb4996522da2534c96996c30da65a4cb2916c129a64b4cb6186d32d265948b6894d325a65b0c36196932ca45b44a6992d32d861b4cb4996522da2530c96996c30da65a4cb2916d129a64b4cb6186d32d065948b6894d325a65b0c36996932ca45b44a6992c32d861b4cb4996522da2534c96996c30da65a4cb2116

/-- The colour `F(a) < 10` of a residue `a` mod `1155`. -/
def f10 (a : ℕ) : ℕ := (fm10 >>> (4 * a)) % 16 % 10

/-- `n ∈ H(F)`. -/
def inH10 (n : ℕ) : Prop := (hm10 >>> n) % 2 = 1

instance : DecidablePred inH10 := fun n => by unfold inH10; infer_instance

/-- The lifted colouring: `p ↦ (p mod 4, F(p mod 1155))`, 20 colours. -/
def col20 : PrimeColouring 20 := fun p =>
  ⟨10 * (p % 4 / 3) + f10 (p % 1155), by
    have : f10 (p % 1155) < 10 := Nat.mod_lt _ (by norm_num)
    have : p % 4 / 3 ≤ 1 := by omega
    omega⟩

set_option maxRecDepth 100000 in
/-- The exact check: two residues mod `1155` that a prime can have and that get the same `F`-colour
sum into `H(F)`, unless both are among `3, 5, 7, 11`. -/
theorem res_f10 : ∀ a ∈ (Finset.range 1155).filter OK1155, ∀ b ∈ (Finset.range 1155).filter OK1155,
    f10 a = f10 b → inH10 ((a + b) % 1155) ∨
      ((a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 11) ∧ (b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 11)) := by
  decide +kernel

/-- The even classes mod `4620` that are `2 mod 4` and in `H(F)` mod `1155`. -/
def res462010 : Finset ℕ := (Finset.range 4620).filter (fun n => n % 4 = 2 ∧ inH10 (n % 1155))

theorem card_res462010 : res462010.card = 522 := by decide +kernel

theorem monoSums_col20_subset :
    monoSums col20 ⊆ {N | N % (2 * 2310) ∈ res462010} ∪ {N | N % 2 = 1} ∪ ↑(Finset.range 23) :=
  monoSums_subset_of_1155 col20 10 f10 inH10 res462010 (fun _ => rfl)
    (fun _ => Nat.mod_lt _ (by norm_num)) res_f10
    (fun n => by simp only [res462010, Finset.mem_filter, Finset.mem_range])

theorem evenCount_monoSums_col20_le (Z : ℕ) :
    evenCount (monoSums col20) Z ≤ 522 * (Z / (2 * 2310)) + 545 := by
  have := (evenCount_mono monoSums_col20_subset Z).trans (evenCount_res4620_le res462010 Z)
  rwa [card_res462010] at this

/-- **`θ_k ≤ 87/385` for every `k ≥ 20`** (the 10-colouring of `U_1155` of `lb/LC`, lifted
by `p mod 4`). -/
theorem thetaK_le_eightyseven_over_385 {k : ℕ} (hk : 20 ≤ k) {δ : ℝ} (hδ : 87 / 385 < δ) :
    ¬ LowerEvenDensityGe (monoSums (liftCol hk col20)) δ := by
  rw [monoSums_liftCol]
  exact not_lowerEvenDensityGe_of_count_le_mul 2310 522 545 (by norm_num) evenCount_monoSums_col20_le
    (by norm_num at hδ ⊢; linarith)

/-! ## 28 colours: `θ_k ≤ 83/385` -/

/-- The 14-colouring `F` of `U_1155` of `lb/LC/code/col1155j14.json` (hex digit `a` of this number, from the
right, is `F(a)`; non-units get `0`, except the primes `3, 5, 7, 11`, coloured `6, 6, 2, 3`). -/
def fm14 : ℕ := 0xd405000c0000800d907000a00200a0140300d20020b00b900007a0000500890500d000408a0800600300040000040700300020100b406000a00408000903006c00200a01407006000205a0b900003a00005001905006000008a0100600020040b00040300300020800b405000a0040100b90300dc00200a0800700d000200a0d900003c00005008906006200408a0000500700040500040700700020100b400000a0040100d903006c00000a0140700020020ba0d900003a0000b008905006200401a0800500300040b00000700300020000d406000c0040100b907006a00200a00403006000205a0d90000700000500890000d200401a0100500700000b00040700000020800d405000a0040800b903006a00200a0840300d00020ba0b000003c0000000190600d000401a0800600720040b00040300700020100d40600000040100b90000da00200a0140300600000ba0d900000a0000b00190500d20040800800500720040500040300300020800b006000c0040000d90700dc00200a0840700620020ba00900007c00005001906006000401a0800000320040500040300700000800d406000a0040800d90300da00200008403006200205a0b900003c0000b00800600d000400a01006003000405000407007000208000405000c0040100d907006000200a0840000d200205a0d900007c0000b001906000200408a0100500320040b00040300700020100b405000c0040800b00700dc00200a0140700d000205a0b900007a0000b000905006000401a0100600700040500040300320626100

/-- The hit set `H(F) ⊆ Z/1155` of the 14-colouring (bit `n` is `[n ∈ H(F)]`), `|H(F)| = 498`. -/
def hm14 : ℕ := 0x6884d325a6530c36996932ca45b44a2992d22d861b4c349965229a2534c94996c30da6584cb2916d129a60b4cb6184d32d265848b6894d324a65b0836996930ca45b44a6992d32d061b4cb4996522da0534c96986c30da6524cb29169129a64b4cb2186d22d26594836894d321a65b0c34996932ca45944a6912d32d861b4cb4994522da2524c96996c30ca65a48b2916

/-- The colour `F(a) < 14` of a residue `a` mod `1155`. -/
def f14 (a : ℕ) : ℕ := (fm14 >>> (4 * a)) % 16 % 14

/-- `n ∈ H(F)`. -/
def inH14 (n : ℕ) : Prop := (hm14 >>> n) % 2 = 1

instance : DecidablePred inH14 := fun n => by unfold inH14; infer_instance

/-- The lifted colouring: `p ↦ (p mod 4, F(p mod 1155))`, 28 colours. -/
def col28 : PrimeColouring 28 := fun p =>
  ⟨14 * (p % 4 / 3) + f14 (p % 1155), by
    have : f14 (p % 1155) < 14 := Nat.mod_lt _ (by norm_num)
    have : p % 4 / 3 ≤ 1 := by omega
    omega⟩

set_option maxRecDepth 100000 in
/-- The exact check: two residues mod `1155` that a prime can have and that get the same `F`-colour
sum into `H(F)`, unless both are among `3, 5, 7, 11`. -/
theorem res_f14 : ∀ a ∈ (Finset.range 1155).filter OK1155, ∀ b ∈ (Finset.range 1155).filter OK1155,
    f14 a = f14 b → inH14 ((a + b) % 1155) ∨
      ((a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 11) ∧ (b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 11)) := by
  decide +kernel

/-- The even classes mod `4620` that are `2 mod 4` and in `H(F)` mod `1155`. -/
def res462014 : Finset ℕ := (Finset.range 4620).filter (fun n => n % 4 = 2 ∧ inH14 (n % 1155))

theorem card_res462014 : res462014.card = 498 := by decide +kernel

theorem monoSums_col28_subset :
    monoSums col28 ⊆ {N | N % (2 * 2310) ∈ res462014} ∪ {N | N % 2 = 1} ∪ ↑(Finset.range 23) :=
  monoSums_subset_of_1155 col28 14 f14 inH14 res462014 (fun _ => rfl)
    (fun _ => Nat.mod_lt _ (by norm_num)) res_f14
    (fun n => by simp only [res462014, Finset.mem_filter, Finset.mem_range])

theorem evenCount_monoSums_col28_le (Z : ℕ) :
    evenCount (monoSums col28) Z ≤ 498 * (Z / (2 * 2310)) + 521 := by
  have := (evenCount_mono monoSums_col28_subset Z).trans (evenCount_res4620_le res462014 Z)
  rwa [card_res462014] at this

/-- **`θ_k ≤ 83/385` for every `k ≥ 28`** (the 14-colouring of `U_1155` of `lb/LC`, lifted
by `p mod 4`). -/
theorem thetaK_le_eightythree_over_385 {k : ℕ} (hk : 28 ≤ k) {δ : ℝ} (hδ : 83 / 385 < δ) :
    ¬ LowerEvenDensityGe (monoSums (liftCol hk col28)) δ := by
  rw [monoSums_liftCol]
  exact not_lowerEvenDensityGe_of_count_le_mul 2310 498 521 (by norm_num) evenCount_monoSums_col28_le
    (by norm_num at hδ ⊢; linarith)

end RamseyGoldbach
