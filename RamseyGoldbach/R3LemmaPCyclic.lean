module

public import RamseyGoldbach.R3LemmaP

@[expose] public section

/-!
# Lemma P in the cyclic form of `p1/P2/RESULT.md` §1

AI disclosure: written by Claude (Anthropic).

`P2` states Lemma P for maps `α β : Z/n → [3]`, `n = 2^(a-1)`, with `X(α,β) = {y + y' : α y = β y'}` (every
position allowed) and `H(α) = X(α,α)`: `|H(α)| + |H(β)| + |X(α,β)| ≥ 3n/2` (`lemmaP_cyclic`, stated as
`3n ≤ 2(...)`). It follows from `lemmaP` (on `ZMod 2^a`) through the 2-adic coordinates `φ(y) = 1 + 2y`
(a bijection from `Z/n` onto the units mod `2^a`) and `ψ(s) = 2 + 2s` (injective), with `φ y + φ y' = ψ (y + y')`.
-/

namespace RamseyGoldbach.R3

open Finset

variable {a : ℕ} (ha : 2 ≤ a)

/-- `X(α, β)` on `Z/2^(a-1)`: all sums `y + y'` with `α y = β y'`. -/
noncomputable def Xc (α β : ZMod (2 ^ (a - 1)) → Fin 3) : Finset (ZMod (2 ^ (a - 1))) := by
  classical
  exact univ.filter (fun s => ∃ y y' : ZMod (2 ^ (a - 1)), y + y' = s ∧ α y = β y')

theorem mem_Xc {α β : ZMod (2 ^ (a - 1)) → Fin 3} {s : ZMod (2 ^ (a - 1))} :
    s ∈ Xc α β ↔ ∃ y y' : ZMod (2 ^ (a - 1)), y + y' = s ∧ α y = β y' := by
  classical
  simp [Xc]

/-- The 2-adic coordinate `y ↦ 1 + 2y`. -/
noncomputable def phi2 (y : ZMod (2 ^ (a - 1))) : ZMod (2 ^ a) := ((1 + 2 * y.val : ℕ) : ZMod (2 ^ a))

/-- `s ↦ 2 + 2s`. -/
noncomputable def psi2 (s : ZMod (2 ^ (a - 1))) : ZMod (2 ^ a) := ((2 + 2 * s.val : ℕ) : ZMod (2 ^ a))

/-- Inverse coordinate `x ↦ ⌊x/2⌋`. -/
noncomputable def yOf (x : ZMod (2 ^ a)) : ZMod (2 ^ (a - 1)) := ((x.val / 2 : ℕ) : ZMod (2 ^ (a - 1)))

include ha in
theorem two_pow_eq : 2 ^ a = 2 * 2 ^ (a - 1) := by
  conv_lhs => rw [show a = a - 1 + 1 by omega]
  rw [pow_succ]; ring

include ha in
theorem yOf_phi2 (y : ZMod (2 ^ (a - 1))) : yOf (phi2 y) = y := by
  have hy := ZMod.val_lt y
  have h := two_pow_eq ha
  unfold yOf phi2
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), show (1 + 2 * y.val) / 2 = y.val by omega,
    ZMod.natCast_zmod_val]

include ha in
theorem isUnit_iff_odd (x : ZMod (2 ^ a)) : IsUnit x ↔ x.val % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Box.isUnit_iff_castP 2 a (by omega), Box.castP, ZMod.castHom_apply, ZMod.cast_eq_val,
    Ne, ZMod.natCast_eq_zero_iff]
  omega

include ha in
theorem phi2_isUnit (y : ZMod (2 ^ (a - 1))) : IsUnit (phi2 y) := by
  have hy := ZMod.val_lt y
  have h := two_pow_eq ha
  have hv : (phi2 y).val = 1 + 2 * y.val := by
    rw [phi2, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  rw [isUnit_iff_odd ha, hv]
  omega

include ha in
theorem phi2_yOf {x : ZMod (2 ^ a)} (hx : IsUnit x) : phi2 (yOf x) = x := by
  have hx' := (isUnit_iff_odd ha x).mp hx
  have hlt := ZMod.val_lt x
  have h := two_pow_eq ha
  unfold phi2 yOf
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), show 1 + 2 * (x.val / 2) = x.val by omega,
    ZMod.natCast_zmod_val]

include ha in
theorem phi2_add (y y' : ZMod (2 ^ (a - 1))) : phi2 y + phi2 y' = psi2 (y + y') := by
  have h := two_pow_eq ha
  unfold phi2 psi2
  rw [ZMod.val_add, ← Nat.cast_add]
  rw [ZMod.natCast_eq_natCast_iff']
  rw [show 1 + 2 * y.val + (1 + 2 * y'.val) = 2 + 2 * (y.val + y'.val) by ring, h,
    Nat.add_mod, Nat.mul_mod_mul_left, Nat.add_mod (2 : ℕ) (2 * ((y.val + y'.val) % 2 ^ (a - 1))),
    Nat.mul_mod_mul_left, Nat.mod_mod]

include ha in
theorem psi2_injective : Function.Injective (psi2 (a := a)) := by
  intro s s' hs
  have h := two_pow_eq ha
  have h1 := ZMod.val_lt s
  have h2 := ZMod.val_lt s'
  unfold psi2 at hs
  rw [ZMod.natCast_eq_natCast_iff', h, Nat.add_mod, Nat.mul_mod_mul_left,
    Nat.add_mod (2 : ℕ) (2 * s'.val), Nat.mul_mod_mul_left, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2] at hs
  apply ZMod.val_injective
  have hp : 2 ≤ 2 ^ (a - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.mod_eq_of_lt (show 2 < 2 * 2 ^ (a - 1) by omega)] at hs
  -- `(2 + 2u) mod 2n = (2 + 2v) mod 2n` with `u, v < n`
  have key : ∀ u v : ℕ, u < 2 ^ (a - 1) → v < 2 ^ (a - 1) →
      (2 + 2 * u) % (2 * 2 ^ (a - 1)) = (2 + 2 * v) % (2 * 2 ^ (a - 1)) → u = v := by
    intro u v hu hv huv
    rcases Nat.lt_or_ge (2 + 2 * u) (2 * 2 ^ (a - 1)) with h3 | h3 <;>
      rcases Nat.lt_or_ge (2 + 2 * v) (2 * 2 ^ (a - 1)) with h4 | h4
    · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at huv; omega
    · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at huv; omega
    · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h4] at huv; omega
    · omega
  exact key _ _ h1 h2 hs

include ha in
theorem Xs_eq_image (γ δ : ZMod (2 ^ (a - 1)) → Fin 3) :
    Xs (fun x => γ (yOf x)) (fun x => δ (yOf x)) = (Xc γ δ).image psi2 := by
  ext x
  rw [mem_Xs, mem_image]
  constructor
  · rintro ⟨x1, x2, h1, h2, rfl, h⟩
    refine ⟨yOf x1 + yOf x2, mem_Xc.mpr ⟨yOf x1, yOf x2, rfl, h⟩, ?_⟩
    rw [← phi2_add ha, phi2_yOf ha h1, phi2_yOf ha h2]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨y, y', rfl, h⟩ := mem_Xc.mp hs
    refine ⟨phi2 y, phi2 y', phi2_isUnit ha y, phi2_isUnit ha y', phi2_add ha y y', ?_⟩
    simp only [yOf_phi2 ha, h]

include ha in
/-- **Lemma P, cyclic form** (as stated in `p1/P2/RESULT.md` §1): for `n = 2^(a-1)`, `a ≥ 2`, and all
`α β : Z/n → Fin 3`, `|H(α)| + |H(β)| + |X(α,β)| ≥ 3n/2` (written `3n ≤ 2(...)`), where
`X(α,β) = {y + y' : α y = β y'}` and `H(α) = X(α,α)`. -/
theorem lemmaP_cyclic (α β : ZMod (2 ^ (a - 1)) → Fin 3) :
    3 * 2 ^ (a - 1) ≤ 2 * (#(Xc α α) + #(Xc β β) + #(Xc α β)) := by
  have h := lemmaP ha (fun x => α (yOf x)) (fun x => β (yOf x))
  rw [Xs_eq_image ha, Xs_eq_image ha, Xs_eq_image ha, card_image_of_injective _ (psi2_injective ha),
    card_image_of_injective _ (psi2_injective ha), card_image_of_injective _ (psi2_injective ha)] at h
  have : 2 ^ (a - 1) = 2 * 2 ^ (a - 2) := by
    conv_lhs => rw [show a - 1 = a - 2 + 1 by omega]
    rw [pow_succ]; ring
  omega

end RamseyGoldbach.R3
