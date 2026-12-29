-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Defs

/-!
# Graph coordinates, dyadic cells and Gaussian energies

We write `n = k + m` and `ℝⁿ = ℝᵏ × ℝᵐ`. An `m × k` matrix `A` stands for the plane
`V_A = {(u, A u)}`, and `P_A (u, v) = v - A u` has kernel `V_A`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KPlane

/-- `ℝᵏ × ℝᵐ` with the maximum of the two Euclidean norms. -/
abbrev Z (k m : ℕ) : Type := E k × E m

/-- Real `m × k` matrices. -/
abbrev Mat (k m : ℕ) : Type := Matrix (Fin m) (Fin k) ℝ

/-- Lebesgue measure on matrices, as a product over the entries. -/
noncomputable instance instMeasureSpaceMat (k m : ℕ) : MeasureSpace (Mat k m) where
  volume := (volume : Measure (Fin m → Fin k → ℝ))

instance instSigmaFiniteMat (k m : ℕ) : SigmaFinite (volume : Measure (Mat k m)) :=
  inferInstanceAs (SigmaFinite (volume : Measure (Fin m → Fin k → ℝ)))

instance instBorelSpaceMat (k m : ℕ) : BorelSpace (Mat k m) :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

variable {k m : ℕ}

/-- `P_A (u, v) = v - A u`. -/
noncomputable def PA (A : Mat k m) (z : Z k m) : E m := z.2 - Matrix.toEuclideanLin A z.1

/-- The singleton section set in graph coordinates. -/
def sing (A : Mat k m) (K : Set (Z k m)) : Set (Z k m) :=
  {z | z ∈ K ∧ ∀ w ∈ K, PA A w = PA A z → w = z}

/-- Matrices with all entries in `[-b, b]`. -/
def box (k m : ℕ) (b : ℝ) : Set (Mat k m) := {A | ∀ i j, |A i j| ≤ b}

/-- The index of the half-open dyadic cube of side `2⁻ʲ` that contains `z`. -/
noncomputable def cell (j : ℕ) (z : Z k m) : (Fin k → ℤ) × (Fin m → ℤ) :=
  (fun i ↦ ⌊(2 : ℝ) ^ j * z.1 i⌋, fun i ↦ ⌊(2 : ℝ) ^ j * z.2 i⌋)

/-- The half-open dyadic cube with index `q` at level `j`. -/
def cube (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) : Set (Z k m) := {z | cell j z = q}

/-- `K` meets at most `C 2^{jD}` dyadic cubes of side `2⁻ʲ`, for every `j`. -/
def BoxCount (K : Set (Z k m)) (D : ℝ) : Prop :=
  ∃ C : ℝ, ∀ j : ℕ, (cell j '' K).Finite ∧ ((cell j '' K).ncard : ℝ) ≤ C * (2 : ℝ) ^ (j * D)

/-- Ball exponent `d`: `μ(B(x,r)) ≤ C r^d` for all centers and radii. -/
def Frost {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) (d C : ℝ) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ d)

/-- The Gaussian pairing `∬ exp(-|x-y|²/(2t²)) dβ(y) dα(x)` of two measures on `ℝᵐ`. -/
noncomputable def gE (t : ℝ) (α β : Measure (E m)) : ℝ :=
  ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β ∂α

/-- The normalized Gaussian pairing at scale `t`. -/
noncomputable def J (t : ℝ) (α β : Measure (E m)) : ℝ := t ^ (-(m : ℝ)) * gE t α β

/-- The Gaussian pair energy of a measure on `ℝᵏ × ℝᵐ` at scale `t`. -/
noncomputable def gZ (c t : ℝ) (μ : Measure (Z k m)) : ℝ :=
  ∫ z, ∫ w, Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2) ∂μ ∂μ

/-- Weighted Fourier energy of `α` near frequency `1/t`, with a zero of order `4M` at the origin. -/
noncomputable def SE (M : ℕ) (t : ℝ) (α : Measure (E m)) : ℝ :=
  ∫ ξ : E m, ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
    Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)

/-- Finite differences over dyadic scales. `dop M` kills the sequences `i ↦ 4^{-ji}`, `j < M`. -/
noncomputable def dop : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, a => a
  | j + 1, a => fun i ↦ dop j a (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j a i

end KPlane
