module

public import RamseyGoldbach.TRMain
public import RamseyGoldbach.SingleClass

@[expose] public section

/-!
# What survives of the single-class form

`SingleClass.lean` shows that the single-class form fails: for the colouring by `p mod 3`, no single class
`Cᵢ + Cᵢ` has lower density above `1/3`. What the union theorem does give for one class is an *upper*-density
statement, by pigeonhole over the three classes:

* `exists_class_upper`: if `⋃ (Cᵢ + Cᵢ)` has lower even density `≥ δ`, then some single class `Cᵢ + Cᵢ` has
  upper even density `≥ δ/3`;
* `exists_class_upper_of_target`: under (R) and Lemma P, for every 3-colouring of the primes some class `Cᵢ + Cᵢ`
  has upper even density `≥ (1/3 + γ_R)/3 = 1/9 + γ_R/3`.

The class may depend on the colouring. Two limits: the class that is large at scale `Z` may change with `Z`,
so this gives no *lower* density for a fixed class (whether some class always has lower even density
`≥ 1/9 + γ/3` is not shown here); and no class need exceed `1/3` (`single_class_false`).
-/

namespace RamseyGoldbach

open Finset

/-- `S` has upper density at least `δ` among the even numbers. -/
def UpperEvenDensityGe (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ Z₀ : ℕ, ∃ Z ≥ Z₀, (δ - ε) * ((Z : ℝ) / 2) ≤ evenCount S Z

theorem monoSums_eq_union3 (col : PrimeColouring 3) :
    monoSums col = classSums col 0 ∪ classSums col 1 ∪ classSums col 2 := by
  rw [monoSums_eq_iUnion]
  ext N
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp_all
  · rintro ((h | h) | h) <;> exact ⟨_, h⟩

/-- **Pigeonhole.** A lower even density `δ` for the union gives one class of upper even density `≥ δ/3`. -/
theorem exists_class_upper (col : PrimeColouring 3) {δ : ℝ} (h : LowerEvenDensityGe (monoSums col) δ) :
    ∃ i : Fin 3, UpperEvenDensityGe (classSums col i) (δ / 3) := by
  by_contra hne
  simp only [UpperEvenDensityGe] at hne
  push Not at hne
  choose ε hε Z₀ hZ using hne
  set e := min (ε 0) (min (ε 1) (ε 2)) with he
  have he0 : 0 < e := lt_min (hε 0) (lt_min (hε 1) (hε 2))
  have he1 : e ≤ ε 0 := min_le_left _ _
  have he2 : e ≤ ε 1 := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ ε 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Z₁, hZ₁⟩ := h (3 * e) (by positivity)
  set Z := max Z₁ (max (Z₀ 0) (max (Z₀ 1) (Z₀ 2)))
  have h0 := hZ 0 Z (le_trans (le_max_left _ _) (le_max_right _ _))
  have h1 := hZ 1 Z (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have h2 := hZ 2 Z (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have hlow := hZ₁ Z (le_max_left _ _)
  have hunion : (evenCount (monoSums col) Z : ℝ) ≤
      evenCount (classSums col 0) Z + evenCount (classSums col 1) Z + evenCount (classSums col 2) Z := by
    rw [monoSums_eq_union3]
    exact_mod_cast (evenCount_union_le _ _ _).trans (by gcongr; exact evenCount_union_le _ _ _)
  have hZ2 : (0 : ℝ) ≤ (Z : ℝ) / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he1 hZ2, mul_le_mul_of_nonneg_right he2 hZ2,
    mul_le_mul_of_nonneg_right he3 hZ2]

/-- **Corollary 2 (single class, upper density).** If the union form holds with gain `γ`, then for every
3-colouring of the primes some class `Cᵢ + Cᵢ` has upper even density at least `(1/3 + γ)/3`. -/
theorem exists_class_upper_of_unionForm {γ : ℝ} (h : UnionForm γ) (col : PrimeColouring 3) :
    ∃ i : Fin 3, UpperEvenDensityGe (classSums col i) ((1 / 3 + γ) / 3) :=
  exists_class_upper col (h col)

/-- Under (R) and Lemma P: for every 3-colouring of the primes some class `Cᵢ + Cᵢ` has upper even density at
least `1/9 + γ_R/3`. -/
theorem exists_class_upper_of_target (hR : RestrictionR) (hLP : LemmaP) (col : PrimeColouring 3) :
    ∃ i : Fin 3, UpperEvenDensityGe (classSums col i) ((1 / 3 + gammaR) / 3) :=
  exists_class_upper_of_unionForm (unionForm_of_mainTheorem (TR.targetR hR hLP)) col

end RamseyGoldbach
