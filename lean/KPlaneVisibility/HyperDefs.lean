-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Multiplier
public import KPlaneVisibility.LowPassDefs
public import KPlaneVisibility.Grassmannian

/-!
# Hyperplanes in the output space

Objects of Section 5. A rotation `Q` of `ℝ^{j+1}` stands for the unit vector `e = Qᵀ e₀` and the hyperplane `e^⊥` with coordinates.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-- The rotation of a vector. -/
noncomputable def rot (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (y : E (j + 1)) : E (j + 1) :=
  Matrix.toEuclideanLin (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) y

/-- The coordinates of a vector after the first one. -/
noncomputable def tailE (y : E (j + 1)) : E j := WithLp.toLp 2 fun i ↦ y i.succ

/-- The matrix with first row `B` and other rows `w`. -/
def stack (B : E k) (w : Mat k j) : Mat k (j + 1) := Matrix.of (Fin.cons (fun i ↦ B i) w)

/-- The matrix after a rotation of the output space. -/
def rotMat (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (A : Mat k (j + 1)) : Mat k (j + 1) :=
  (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) * A

/-- The Haar probability measure of the orthogonal group. -/
noncomputable def haarO (n : ℕ) : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin n) ℝ))

/-- The Gaussian average at scale `r` of the image of `ρ` in the hyperplane, at the point `b`. -/
noncomputable def hypDensity (c r : ℝ) (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) (b : E j) : ℝ :=
  r ^ (-(j : ℝ)) * ∫ z, Real.exp (-c * ‖b - (tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1)‖ ^ 2
    / r ^ 2) ∂ρ

/-- The part of the smoothed projected source with a large first frequency. -/
noncomputable def Ftr (M : ℕ) (lam r : ℝ) (ρ : Measure (Z k (j + 1))) (A : Mat k (j + 1))
    (y : E (j + 1)) : ℂ :=
  ∫ ξ : E (j + 1), charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
    ((gM M (r ^ 2 * ‖ξ‖ ^ 2 / 2) * (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2)) : ℝ) : ℂ)

end KPlane
