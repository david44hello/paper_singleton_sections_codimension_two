-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep9b_Prop21Final

/-!
# Proposition 2.1: Comparing two masses by projection through three dimensions

Lean formalization of Section 2 of the companion singleton-rectangle paper (`refine:matching`), given verbatim
Guth–Wang–Zahl Theorem 1.1 (`GWZShadingEstimate`, arXiv:2601.14411v1, pp. 1–2).
Proved with complete in `SingletonRect.MatchStep9b_Prop21Final`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace SingletonRect

open KPlane

/-- **Proposition 2.1** (`refine:matching`, the companion singleton-rectangle paper §2).
Given `k ≥ 2` (so `n = k + 2 ≥ 4`), `3 < s < 4`, a `SingletonFamily k s K`, and the verbatim
3D Kakeya set estimate for dense shadings (`GWZShadingEstimate`), at `jointLaw`-almost every
sample `(A, x)` the lower dyadic local exponents satisfy:
1. `J := lowerDyadicExp (fun j ↦ massQ σ j x * massP σ j A x) ≥ 2 * s`, and
2. `lowerDyadicExp (fun j ↦ massQ σ j x * massP σ j A x / massF σ j A x) ≥ min (J / 2) 4`. -/
theorem prop_2_1_matching {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    {K : Set (Z k 2)} (fam : SingletonFamily k s K)
    (hGWZ : GWZShadingEstimate) :
    ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      let J : EReal := lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2)
      let R : EReal :=
        lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
          massF fam.σ j p.1 p.2)
      ((2 * s : ℝ) : EReal) ≤ J ∧ min (J / 2) (4 : EReal) ≤ R :=
  MatchHelpers.prop_2_1_matching_proved hk hs3 hs4 fam hGWZ

end SingletonRect
