-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.HypDensity
public import KPlaneVisibility.Angular
public import KPlaneVisibility.HypPolar
public import KPlaneVisibility.Transverse

/-!
# Hyperplanes in the output space

Objects of Section 5. A rotation `Q` of `ℝ^{j+1}` stands for the unit vector `e = Qᵀ e₀` and the hyperplane `e^⊥` with coordinates.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

end KPlane
