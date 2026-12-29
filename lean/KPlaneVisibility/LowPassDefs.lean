-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Chart

/-!
# Low passes and mollifiers on the output space

Objects of Section 6. The Fourier cutoff is one on the unit ball and zero outside the ball of radius `√2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-- A smooth cutoff: `1` for `‖ξ‖ ≤ 1` and `0` for `‖ξ‖ ≥ √2`. -/
noncomputable def cutoff (ξ : E m) : ℝ := Real.smoothTransition (2 - ‖ξ‖ ^ 2)

/-- The low pass of a measure at frequency `1/t`. -/
noncomputable def lowPass (t : ℝ) (α : Measure (E m)) (p : E m) : ℝ :=
  (2 * Real.pi) ^ (-(m : ℝ)) *
    ∫ ξ : E m, cutoff (t • ξ) * (charFun α ξ * Complex.exp (-(inner ℝ p ξ : ℝ) * Complex.I)).re

/-- A nonnegative smooth mollifier with integral one, supported in the ball of radius `√2 r`. -/
noncomputable def bump (r : ℝ) (y : E m) : ℝ :=
  r ^ (-(m : ℝ)) * cutoff (r⁻¹ • y) / ∫ ξ : E m, cutoff ξ

/-- The mollification of a function. -/
noncomputable def moll (r : ℝ) (f : E m → ℝ) (p : E m) : ℝ := ∫ y, bump r (p - y) * f y

/-- The mollification of a measure. -/
noncomputable def mollM (r : ℝ) (α : Measure (E m)) (p : E m) : ℝ := ∫ x, bump r (p - x) ∂α

end KPlane
