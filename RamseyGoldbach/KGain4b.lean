module

public import RamseyGoldbach.KGainGen
public import RamseyGoldbach.TheoremWG4b

@[expose] public section

/-!
# Four colours, sharper constant: `θ₄ ≥ 1/4 + 3.7·10⁻⁵` given Green–Ruzsa (30 Dec 2026)

`mainTheoremK_GKgen` at `L₄ = 2²⁸` with `theoremWG4b` (threshold `1/400000`, gain `1/450`):
`G = min (Π(L₄)/16, σ(L₄)/450, 10⁻⁴)`, share `1/4 + (49/50) G − 3·10⁻⁷`. Improves `mainTheoremK4_GR`
(`KGainMain.lean`, `1/4 + 3.33·10⁻⁵`).
-/

namespace RamseyGoldbach

open Finset Sparse Box

/-- `G` for four colours at threshold `1/400000`. -/
noncomputable def G4b : ℝ := min (min (PiL L4 / 16) (SigL L4 * cG4b)) (1 / 10000)

theorem G4b_ge : (17143 : ℝ) / 450000000 ≤ G4b := by
  have h1 := SigL_L4_ge
  have h2 := PiL_L4_ge
  unfold G4b cG4b
  rw [le_min_iff, le_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num⟩

/-- **`θ₄ ≥ 1/4 + (49/50) G4b − 3·10⁻⁷`, given Green–Ruzsa.** -/
theorem mainTheoremK4b_gamma (hGR : GreenRuzsa61) :
    MainTheoremK 4 (1 / ((4 : ℕ) : ℝ) + (G4b * 49 / 50 - 3 / 10 ^ 7)) := by
  have hG := G4b_ge
  have hGc : G4b ≤ 1 / 10000 := min_le_right _ _
  refine mainTheoremK_GKgen (nc := 4) (L := L4) (tf := tF4b) (cF := cG4b) (mlo := 999 / 4000)
    (by norm_num) (by norm_num [L4]) (by unfold tF4b cW; norm_num) (by norm_num)
    (by unfold cG4b; norm_num) (by unfold cG4b; norm_num) (by linarith) (min_le_left _ _)
    (by unfold tF4b; linarith)
    (fun N _ hP a h0 h1 hm1 hm2 => theoremWG4b_L hGR hP a h0 h1 hm1 hm2)
    (fun N _ hP => by
      have := small_err4bx hP
      have := er_sub_one_le4bx hP
      linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith)

/-- **`θ₄ ≥ 1/4 + 3.7·10⁻⁵`, given Green–Ruzsa Prop. 6.1** (`GreenRuzsa61`, a hypothesis). -/
theorem mainTheoremK4_GR' (hGR : GreenRuzsa61) : MainTheoremK 4 (1 / 4 + 370 / 10 ^ 7) :=
  mainTheoremK_mono (mainTheoremK4b_gamma hGR) (by have := G4b_ge; push_cast; linarith)

end RamseyGoldbach
