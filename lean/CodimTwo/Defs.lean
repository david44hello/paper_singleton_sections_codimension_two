-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Defs
public import SingletonRect.Defs

/-!
# Core definitions for this paper (version 3)

Shared real-object definitions for *In Codimension Two, the Singleton Section Set of Every Compact
Set Has Dimension at Most 3.49 for Almost Every k-Plane, However Large k Is*:
- Re-exports `KPlane.E`, `KPlane.singletonSection`, `KPlane.Gr`, `KPlane.grassmannian` from the
  earlier paper (`GoelPacking`, `KPlaneVisibility`) and `SingletonRect.GWZShadingEstimate`
  (verbatim Guth–Wang–Zahl 2026 Theorem 1.1, arXiv:2601.14411v1) from `SingletonRect`.
- Defines the 3D Kakeya maximal estimate (`KakeyaMaximal3D`, verbatim OpenAI 2026 preprint
  Theorem 1.1 `[kakeya]`) as a typed `Prop` hypothesis (zero custom axioms).
- Defines the 2-dimensional area measure `areaOnPlane` on a 2-plane `E ∈ G(6, 2)` for
  Theorem 1.3 (`kak:density`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CodimTwo

open KPlane SingletonRect

/-! ### 3D Kakeya maximal estimate (`[kakeya, Theorem 1.1]`) -/

/-- Open radius-`δ` tube of unit length centered at `a ∈ ℝ³` in direction `ω ∈ ℝ³` (`‖ω‖ = 1`):
`⋃ t ∈ [-1/2, 1/2], B(a + t • ω, δ)`. -/
def kakeyaTube3D (δ : ℝ) (ω a : E 3) : Set (E 3) :=
  ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (a + t • ω) δ

/-- The 3D Kakeya maximal function at radius `δ > 0`:
`f^*_δ(ω) = sup_{a ∈ ℝ³} |T_δ(ω, a)|⁻¹ ∫_{T_δ(ω, a)} |f|`. -/
def kakeyaMaximal3D (δ : ℝ) (f : E 3 → ℂ) (ω : E 3) : ℝ≥0∞ :=
  ⨆ a : E 3, (∫⁻ x in kakeyaTube3D δ ω a, ‖f x‖ₑ) / volume (kakeyaTube3D δ ω a)

/-- Standard 2-dimensional surface measure on the unit sphere `S² ⊂ ℝ³`, defined via 2-dimensional
Hausdorff measure restricted to `Metric.sphere 0 1`. -/
def sphereMeasure3D : Measure (E 3) :=
  (Measure.hausdorffMeasure (2 : ℝ)).restrict (Metric.sphere (0 : E 3) 1)

/-- **3D Kakeya maximal estimate (`[kakeya, Theorem 1.1]`, OpenAI 2026 preprint):**
For every `ε > 0`, there exists `C > 0` such that for all `0 < δ ≤ 1` and every `f ∈ L³(ℝ³)`,
`‖f^*_δ‖_{L³(S²)} ≤ C δ^(-ε) ‖f‖_{L³(ℝ³)}`. Stated as a typed `Prop` hypothesis with zero custom
axioms. -/
def KakeyaMaximal3D : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : E 3 → ℂ, MemLp f 3 volume →
      eLpNorm (kakeyaMaximal3D δ f) 3 sphereMeasure3D ≤
        ENNReal.ofReal (C * δ ^ (-ε)) * eLpNorm f 3 volume

/-! ### Two-dimensional area measure on a 2-plane in `ℝ⁶` (`Theorem 1.3`) -/

/-- Two-dimensional area measure on a 2-dimensional linear subspace `P ∈ G(6, 2)` of `ℝ⁶`,
defined as 2-dimensional Hausdorff measure restricted to `P`. -/
def areaOnPlane (P : Gr 6 2) : Measure (E 6) :=
  (Measure.hausdorffMeasure (2 : ℝ)).restrict (P.1 : Set (E 6))

/-- The orthogonal projection `Π_P : ℝ⁶ → ℝ⁶` onto a 2-plane `P ∈ G(6, 2)`. -/
def orthoProj (P : Gr 6 2) : E 6 →L[ℝ] E 6 :=
  P.1.starProjection

end CodimTwo
