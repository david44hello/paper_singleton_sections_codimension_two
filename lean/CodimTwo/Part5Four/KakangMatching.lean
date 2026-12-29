-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.AnnularMatching
public import CodimTwo.Kakeya.AnnulusGain

/-!
# Part V Proposition `kakang:matching`: Mass Matching from 3D Kakeya Maximal Estimate

Formalizes Proposition `kakang:matching` (`singleton_sections_codimension_two_v3.tex`
lines 8358–8433) in 5 lines by plugging `lemma_kakang_annulus` (`ω = 0.0003`) into the
shared annular matching engine `CodimTwo.AnnularMatching.annular_matching_of_decay`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace CodimTwo.Part5Four

open KPlane SingletonRect CodimTwo CodimTwo.Kakeya CodimTwo.AnnularMatching

/-- **Proposition `kakang:matching` (Part V):**
Given `KakeyaMaximal3D`, `3.498 ≤ s < 3.5`, and any `fam : SingletonFamily 4 s K`,
at `jointLaw`-almost every `(A, x)`:
`J ≥ 2 * s` and `R ≥ min (J / 2) 4`. -/
theorem prop_kakang_matching (hKM : KakeyaMaximal3D)
    {s : ℝ} (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    {K : Set (Z 4 2)} (fam : SingletonFamily 4 s K) :
    ∀ᵐ p ∂(@jointLaw 4 2 fam.σ fam.hSFin),
      let J : EReal := lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2)
      let R : EReal :=
        lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
          massF fam.σ j p.1 p.2)
      ((2 * s : ℝ) : EReal) ≤ J ∧ min (J / 2) (4 : EReal) ≤ R :=
  annular_matching_of_decay (by linarith) (by linarith) (by norm_num)
    (fun hR hb hMs hCb hMt ↦ lemma_kakang_annulus hKM hR hb hMs hCb hMt hs_lo hs_hi) fam

end CodimTwo.Part5Four
