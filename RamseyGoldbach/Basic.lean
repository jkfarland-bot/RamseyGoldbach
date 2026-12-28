module

public import Mathlib

@[expose] public section

/-!
# Ramsey–Goldbach: basic definitions

A *`k`-colouring of the primes* is any map `ℕ → Fin k`; only its values on primes matter.
For a colouring `col`:

* `monoSums col` is the union `⋃ᵢ (Cᵢ + Cᵢ)`: the numbers `N = p + q` with `p, q` prime of the same colour;
* `classSums col i` is the single sumset `Cᵢ + Cᵢ`;
* `rMono col N` counts ordered pairs `(p, q)` of primes with `p + q = N` and `col p = col q`;
* `evenCount S Z` counts the even `N ≤ Z` lying in `S`.

These follow §1 of `NOTE_THETA3_v1_1` (v17 run, 25 Dec 2026).
-/

namespace RamseyGoldbach

open Finset

/-- A `k`-colouring of the primes (values at non-primes are ignored). -/
abbrev PrimeColouring (k : ℕ) := ℕ → Fin k

variable {k : ℕ}

/-- The union of the monochromatic sumsets, `⋃ᵢ (Cᵢ + Cᵢ)`. -/
def monoSums (col : PrimeColouring k) : Set ℕ :=
  {N | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧ col p = col q}

/-- The sumset `Cᵢ + Cᵢ` of one colour class. -/
def classSums (col : PrimeColouring k) (i : Fin k) : Set ℕ :=
  {N | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧ col p = i ∧ col q = i}

theorem monoSums_eq_iUnion (col : PrimeColouring k) : monoSums col = ⋃ i, classSums col i := by
  ext N
  simp only [monoSums, classSums, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨p, q, hp, hq, h, hc⟩; exact ⟨col p, p, q, hp, hq, h, rfl, hc.symm⟩
  · rintro ⟨i, p, q, hp, hq, h, h1, h2⟩; exact ⟨p, q, hp, hq, h, h1.trans h2.symm⟩

/-- Number of ordered pairs of primes `(p, N - p)` of the same colour. -/
def rMono (col : PrimeColouring k) (N : ℕ) : ℕ :=
  #{p ∈ range (N + 1) | p.Prime ∧ (N - p).Prime ∧ col p = col (N - p)}

theorem mem_monoSums_iff_rMono_pos (col : PrimeColouring k) (N : ℕ) :
    N ∈ monoSums col ↔ 0 < rMono col N := by
  rw [rMono, Finset.card_pos]
  constructor
  · rintro ⟨p, q, hp, hq, rfl, hc⟩
    exact ⟨p, by simp [hp, hc, hq]⟩
  · rintro ⟨p, hp⟩
    simp only [mem_filter, mem_range] at hp
    exact ⟨p, N - p, hp.2.1, hp.2.2.1, by omega, hp.2.2.2⟩

/-- The number of even `N ≤ Z` that lie in `S`. -/
noncomputable def evenCount (S : Set ℕ) (Z : ℕ) : ℕ :=
  open Classical in #{N ∈ range (Z + 1) | Even N ∧ N ∈ S}

/-- `S` has lower density at least `δ` *among the even numbers*. -/
def LowerEvenDensityGe (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ ε > 0, ∃ Z₀ : ℕ, ∀ Z ≥ Z₀, (δ - ε) * ((Z : ℝ) / 2) ≤ evenCount S Z

/-- `S` has upper density at most `δ` among the even numbers. -/
def UpperEvenDensityLe (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ ε > 0, ∃ Z₀ : ℕ, ∀ Z ≥ Z₀, (evenCount S Z : ℝ) ≤ (δ + ε) * ((Z : ℝ) / 2)

theorem evenCount_mono {S T : Set ℕ} (h : S ⊆ T) (Z : ℕ) : evenCount S Z ≤ evenCount T Z := by
  classical
  unfold evenCount
  apply card_le_card
  intro N; simp only [mem_filter]; exact fun ⟨a, b, c⟩ => ⟨a, b, h c⟩

theorem evenCount_union_le (S T : Set ℕ) (Z : ℕ) :
    evenCount (S ∪ T) Z ≤ evenCount S Z + evenCount T Z := by
  classical
  unfold evenCount
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro N; simp only [mem_filter, mem_union, Set.mem_union]; tauto

theorem evenCount_finite_le {S : Set ℕ} (hS : S.Finite) (Z : ℕ) : evenCount S Z ≤ hS.toFinset.card := by
  classical
  unfold evenCount
  apply card_le_card
  intro N; simp

/-- The even `N ≤ Z` in one residue class `r` modulo `2m` number at most `Z / (2m) + 1`. -/
theorem evenCount_mod_le (m r : ℕ) (Z : ℕ) :
    evenCount {N | N % (2 * m) = r} Z ≤ Z / (2 * m) + 1 := by
  classical
  unfold evenCount
  refine (card_le_card (t := (range (Z / (2 * m) + 1)).image (fun j => 2 * m * j + r)) ?_).trans
    (card_image_le.trans (by simp))
  intro N hN
  simp only [mem_filter, mem_range, Set.mem_ofPred_eq] at hN
  simp only [mem_image, mem_range]
  refine ⟨N / (2 * m), ?_, ?_⟩
  · have : N / (2 * m) ≤ Z / (2 * m) := Nat.div_le_div_right (by omega)
    omega
  · have := Nat.div_add_mod N (2 * m); rw [hN.2.2] at this; linarith

end RamseyGoldbach

namespace RamseyGoldbach

/-- If `S` has at most `Z / (2m) + b` even elements up to `Z`, its lower density among the even numbers is at
most `1/m`: no lower bound `δ > 1/m` holds. -/
theorem not_lowerEvenDensityGe_of_count_le {S : Set ℕ} (m b : ℕ) (hm : 0 < m)
    (h : ∀ Z, evenCount S Z ≤ Z / (2 * m) + b) {δ : ℝ} (hδ : 1 / m < δ) : ¬ LowerEvenDensityGe S δ := by
  intro hS
  set ε := (δ - 1 / m) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨Z₀, hZ₀⟩ := hS ε hεpos
  set Z := max Z₀ (Nat.ceil ((2 * b + 2) / ε)) with hZ
  have h1 := hZ₀ Z (le_max_left _ _)
  have h2 : (evenCount S Z : ℝ) ≤ (Z : ℝ) / (2 * m) + b := by
    have := h Z
    have hd : ((Z / (2 * m) : ℕ) : ℝ) ≤ (Z : ℝ) / (2 * m) := by
      have := Nat.cast_div_le (α := ℝ) (m := Z) (n := 2 * m)
      push_cast at this; exact this
    calc (evenCount S Z : ℝ) ≤ ((Z / (2 * m) + b : ℕ) : ℝ) := by exact_mod_cast this
      _ = ((Z / (2 * m) : ℕ) : ℝ) + b := by push_cast; ring
      _ ≤ _ := by linarith
  have hZbig : (2 * b + 2) / ε ≤ (Z : ℝ) := by
    have h3 : Nat.ceil ((2 * b + 2) / ε) ≤ Z := le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h3)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have key : (δ - ε) * ((Z : ℝ) / 2) = (Z : ℝ) / (2 * m) + ε * ((Z : ℝ) / 2) := by
    rw [hε]; field_simp; ring
  have hεZ : (2 * b + 2 : ℝ) ≤ ε * Z := by
    rw [div_le_iff₀ hεpos] at hZbig; linarith
  nlinarith

end RamseyGoldbach
