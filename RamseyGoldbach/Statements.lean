module

public import RamseyGoldbach.Ceiling
public import RamseyGoldbach.SmallModuli

@[expose] public section

/-!
# The statements: Main Theorem, union form, Theorem T and the two analytic inputs

This file states (as `Prop`s, with no proof claimed) the theorems the project is formalizing, from
`NOTE_THETA3_v1_1` (v17 run, 25 Dec 2026), and proves the links between the statements and two sanity bounds
that show the statements are not vacuous:

* `MainTheorem γ` (note §1): a positive share `1/3 + γ - δ'` of the even `N ≤ Z` have `≫ N / log² N` monochromatic
  representations, uniformly in the 3-colouring;
* `UnionForm γ` (Corollary 1): the union `⋃ (Cᵢ + Cᵢ)` has lower density `≥ 1/3 + γ` among the even numbers;
* `TheoremT c` (note §3.5): every 3-colouring of the units mod `M`, `4 ∣ M`, covers at least `(1/3 + c)` of the even
  classes. This statement is prime-free.
* `RestrictionR` and `LemmaP` (note §4.2): the two prime inputs, a restriction estimate for the primes
  (Bourgain; Green, Thm 2.1; Green–Tao, Prop 4.2) and Fourier uniformity of `Λ` in classes mod a fixed `W`
  (Siegel–Walfisz + Vinogradov). They are stated here as `Prop`s; both are now proved in the project
  (`restrictionR` in `SmallQ.lean`, `lemmaP` in `SiegelWalfisz.lean`), so the main theorem
  `targetR_unconditional` has no hypotheses.

Proved here: `MainTheorem γ → UnionForm γ`; `UnionForm γ → γ ≤ 1/6` (from the ceiling); `TheoremT c → c ≤ 1/6`
(from `m₃(12) = 1/2`).
-/

namespace RamseyGoldbach

open Finset Real

/-! ## Statements about the primes -/

/-- **Main Theorem** (`NOTE_THETA3_v1_1` §1) with gain `γ`: for every `δ' ∈ (0, 3/100]` there are `c > 0` and `Z₀`
such that for every 3-colouring of the primes and every `Z ≥ Z₀`, at least `(1/3 + γ - δ') · Z/2` even `N ≤ Z` have
`r_mono(N) ≥ c N / log² N`. -/
def MainTheorem (γ : ℝ) : Prop :=
  ∀ δ' : ℝ, 0 < δ' → δ' ≤ 3 / 100 → ∃ c : ℝ, 0 < c ∧ ∃ Z₀ : ℕ, ∀ col : PrimeColouring 3, ∀ Z : ℕ, Z₀ ≤ Z →
    (1 / 3 + γ - δ') * ((Z : ℝ) / 2) ≤
      (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧ c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ)

/-- **Union form** (Corollary 1): for every 3-colouring of the primes, `⋃ (Cᵢ + Cᵢ)` has lower density at least
`1/3 + γ` among the even numbers. -/
def UnionForm (γ : ℝ) : Prop :=
  ∀ col : PrimeColouring 3, LowerEvenDensityGe (monoSums col) (1 / 3 + γ)

/-- The headline `θ₃ > 1/3`. -/
def ThetaThreeAboveThird : Prop := ∃ γ > 0, UnionForm γ

/-! ## The prime-free core -/

/-- **Theorem T** with gain `c`: for every `M` with `4 ∣ M`, every 3-colouring of `(ZMod M)ˣ` covers at least
`(1/3 + c) · |E_M|` even classes. (`inf_M m₃(M) ≥ 1/3 + c`.) -/
def TheoremT (c : ℝ) : Prop :=
  ∀ M : ℕ, ∀ hM : 0 < M, 4 ∣ M → ∀ g : (ZMod M)ˣ → Fin 3,
    haveI : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hM⟩
    (1 / 3 + c) * ((evenClasses M).card : ℝ) ≤ coverCount g

/-! ## The constants of the note -/

/-- `Π(L) = ∏_{3 ≤ l ≤ L, l prime} (1 - 2/l)`. -/
noncomputable def PiL (L : ℕ) : ℝ := ∏ l ∈ (Finset.Icc 3 L).filter Nat.Prime, (1 - 2 / (l : ℝ))

/-- `γ = Π(1.86·10²³) · 1.5·10⁻⁶ / 4`, the gain of `NOTE_THETA3_v1_1` (certified there as `≥ 1.086599 · 10⁻¹⁰`;
not checked in Lean). The formalization now proves the larger gain `gammaR` (`gammaNote_le_gammaR`). -/
noncomputable def gammaNote : ℝ := PiL 186000000000000000000000 * 1.5e-6 / 4

/-- `c' = 2.5 · 10⁻⁴`, the gain of the weak sparse Kneser theorem (Theorem W) as proved in Lean.
(The note used `1.5 · 10⁻⁶`; the Lean proof of Theorem W checks the gain piecewise in `μ`.) -/
noncomputable def cPrime : ℝ := 2.5e-4

/-- `L₁ = 10¹⁶`: the primes `≤ L₁` go into `W`, the primes `> L₁` are "large". (The note used
`1.86 · 10²³`, forced by its fill step, which the Lean proof does not use.) -/
def L1 : ℕ := 10000000000000000

/-- `γ_R = (9/20) Π(L₁) c'`, the gain proved in Lean (about `6.9 · 10⁻⁸`, see `docs/GAIN.md`). -/
noncomputable def gammaR : ℝ := PiL L1 * cPrime * 9 / 20

/-! ## The two analytic inputs -/

/-- `e(x) = exp(2πix)`. -/
noncomputable def eAdd (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

/-- **(R) Restriction for the primes** (`p = 3`): there is `C₃` such that for every `X` and every `f` supported on
the primes in `[1, X]` with `|f| ≤ log`, `∫₀¹ |f̂(α)|³ dα ≤ C₃ X²`. -/
def RestrictionR : Prop :=
  ∃ C₃ : ℝ, ∀ X : ℕ, ∀ f : ℕ → ℂ, (∀ n, f n ≠ 0 → n.Prime ∧ n ≤ X) → (∀ n, ‖f n‖ ≤ Real.log n) →
    ∫ α in (0 : ℝ)..1, ‖∑ n ∈ range (X + 1), f n * eAdd (n * α)‖ ^ 3 ≤ C₃ * (X : ℝ) ^ 2

/-- `W_L = 4 ∏_{3 ≤ l ≤ L, l prime} l`. -/
def WL (L : ℕ) : ℕ := 4 * ∏ l ∈ (Finset.Icc 3 L).filter Nat.Prime, l

/-- `Λ'(n) = log n` if `n` is a prime `> L`, else `0`. -/
noncomputable def LambdaL (L n : ℕ) : ℝ := if n.Prime ∧ L < n then Real.log n else 0

/-- **Lemma P** (Fourier uniformity of `Λ` in classes mod a fixed `W`): for every `L ≥ 3` there is `X_P` such that for
`X ≥ X_P` and every `b ∈ [1, W]` coprime to `W = W_L`, with `ϖ = W/φ(W)`, `λ_b(m) = ϖ⁻¹ Λ'(Wm + b)` for
`0 ≤ m ≤ M = ⌊(X - b)/W⌋` and `Y = X/W`,
`sup_ξ |∑_{m ≤ M} (λ_b(m) - 1) e(mξ)| ≤ (2/L) Y`.

Audit note: the restriction `L ≥ 3` matters. At `L = 0` Lean reads `2/L` as `0`, which would make the hypothesis
false and the target vacuous. The note only uses large `L` (`L ≥ L₁`). -/
def LemmaP : Prop :=
  ∀ L : ℕ, 3 ≤ L → ∃ XP : ℕ, ∀ X : ℕ, XP ≤ X → ∀ b : ℕ, 1 ≤ b → b ≤ WL L → Nat.Coprime b (WL L) →
    ∀ ξ : ℝ,
      ‖∑ m ∈ range ((X - b) / WL L + 1),
          (((WL L : ℝ) / (Nat.totient (WL L)))⁻¹ * LambdaL L (WL L * m + b) - 1 : ℝ) * eAdd (m * ξ)‖ ≤
        (2 / L) * ((X : ℝ) / WL L)

/-- **The formalization target.** The two analytic inputs imply the Main Theorem with the gain of the note. -/
def Target : Prop := RestrictionR → LemmaP → MainTheorem gammaNote

/-- **The improved target**: the same with the larger gain `gammaR`. -/
def TargetR : Prop := RestrictionR → LemmaP → MainTheorem gammaR

/-! ## Links and sanity bounds -/

theorem evenCount_monoSums_ge (col : PrimeColouring 3) (c : ℝ) (hc : 0 < c) (Z : ℕ) :
    (#((range (Z + 1)).filter (fun N : ℕ => Even N ∧ c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) : ℝ) ≤
      evenCount (monoSums col) Z + 2 := by
  classical
  have key : #((range (Z + 1)).filter (fun N : ℕ => Even N ∧ c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) ≤
      #{N ∈ range (Z + 1) | Even N ∧ N ∈ monoSums col} + #({0, 1} : Finset ℕ) := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro N hN
    simp only [mem_filter, mem_range] at hN
    simp only [mem_union, mem_filter, mem_range, mem_insert, mem_singleton]
    by_cases h01 : N = 0 ∨ N = 1
    · right; exact h01
    · left
      refine ⟨hN.1, hN.2.1, ?_⟩
      rw [mem_monoSums_iff_rMono_pos]
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      have hlog : 0 < Real.log N := Real.log_pos (by linarith)
      have : 0 < c * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by positivity
      have h3 := hN.2.2
      exact_mod_cast (show (0 : ℝ) < rMono col N by linarith)
  have : #((range (Z + 1)).filter (fun N : ℕ => Even N ∧ c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (rMono col N : ℝ))) ≤ evenCount (monoSums col) Z + 2 := by
    unfold evenCount; simpa using key
  exact_mod_cast this

/-- The Main Theorem implies its union form. -/
theorem unionForm_of_mainTheorem {γ : ℝ} (h : MainTheorem γ) : UnionForm γ := by
  intro col ε hε
  set δ' := min (ε / 2) (3 / 100) with hδ'
  have hδ'pos : 0 < δ' := lt_min (by linarith) (by norm_num)
  obtain ⟨c, hc, Z₀, hZ₀⟩ := h δ' hδ'pos (min_le_right _ _)
  refine ⟨max Z₀ (Nat.ceil (8 / ε)), fun Z hZ => ?_⟩
  have h1 := hZ₀ col Z (le_of_max_le_left hZ)
  have h2 := evenCount_monoSums_ge col c hc Z
  have hZε : 8 / ε ≤ (Z : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hZ)
  have hεZ : 8 ≤ ε * Z := by rw [div_le_iff₀ hε] at hZε; linarith
  have hd : δ' ≤ ε / 2 := min_le_left _ _
  have hZ0 : (0 : ℝ) ≤ Z := by positivity
  nlinarith

/-- No union form can have gain above `1/6` (the ceiling `θ₃ ≤ 1/2`). -/
theorem le_sixth_of_unionForm {γ : ℝ} (h : UnionForm γ) : γ ≤ 1 / 6 := by
  by_contra hγ
  exact theta3_le_half (δ := 1 / 3 + γ) (by push Not at hγ; linarith) (h colMod4)

/-- No Theorem T can have gain above `1/6` (`m₃(12) = 1/2`). -/
theorem le_sixth_of_theoremT {c : ℝ} (h : TheoremT c) : c ≤ 1 / 6 := by
  have := h 12 (by norm_num) (by norm_num) (resColMod4 12)
  simp only [card_evenClasses_12, coverCount_resColMod4_12] at this
  push_cast at this
  linarith

end RamseyGoldbach
