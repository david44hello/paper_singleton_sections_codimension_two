-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# The objects of the paper

Euclidean space, the singleton section set `S_V(K)`, packing dimension, and the Grassmannian
`G(n,k)` with its rotation-invariant probability measure. Hausdorff dimension is Mathlib's `dimH`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KPlane

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The singleton section set `S_V(K) = {x ∈ K : (x + V) ∩ K = {x}}`. -/
def singletonSection {n : ℕ} (K : Set (E n)) (V : Submodule ℝ (E n)) : Set (E n) :=
  {x | x ∈ K ∧ ((fun v ↦ x + v) '' (V : Set (E n))) ∩ K = {x}}

/-- A finite packing of `A` at scale `δ`: pairwise disjoint closed balls with centers in `A` and radii
in `(0, δ]`. -/
def IsPacking {n N : ℕ} (A : Set (E n)) (δ : ℝ) (x : Fin N → E n) (r : Fin N → ℝ) : Prop :=
  (∀ i, x i ∈ A ∧ 0 < r i ∧ r i ≤ δ) ∧
    ∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) (r i)) (Metric.closedBall (x j) (r j))

/-- The packing premeasure `P₀ˢ(A)`: the limit, as `δ → 0`, of the supremum of `∑ (2 rᵢ)ˢ` over all
finite packings of `A` at scale `δ`. The supremum is monotone in `δ`, so the limit is an infimum. -/
def packingPre {n : ℕ} (s : ℝ) (A : Set (E n)) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ), ⨆ (N : ℕ) (x : Fin N → E n) (r : Fin N → ℝ) (_ : IsPacking A δ x r),
    ∑ i, ENNReal.ofReal (2 * r i) ^ s

/-- The `s`-dimensional packing measure of `A`: the infimum of `∑ P₀ˢ(Bᵢ)` over all countable covers
of `A`. -/
def packingMeasure {n : ℕ} (s : ℝ) (A : Set (E n)) : ℝ≥0∞ :=
  ⨅ (B : ℕ → Set (E n)) (_ : A ⊆ ⋃ i, B i), ∑' i, packingPre s (B i)

/-- The packing dimension `dim_P A`: the infimum of all `s ≥ 0` for which the `s`-dimensional packing
measure of `A` is zero. -/
def packingDim {n : ℕ} (A : Set (E n)) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : packingMeasure (s : ℝ) A = 0), (s : ℝ≥0∞)

/-- The Grassmannian `G(n,k)`: all `k`-dimensional linear subspaces of `ℝⁿ`. -/
def Gr (n k : ℕ) : Type := {V : Submodule ℝ (E n) // Module.finrank ℝ V = k}

/-- The Borel structure of `G(n,k)`, given by the orthogonal projections onto the subspaces. -/
instance instMeasurableSpaceGr (n k : ℕ) : MeasurableSpace (Gr n k) :=
  MeasurableSpace.comap (fun V : Gr n k ↦ V.1.starProjection) (borel (E n →L[ℝ] E n))

/-- The coordinate subspace spanned by the first `k` basis vectors. -/
def stdSubspace (n k : ℕ) (hk : k ≤ n) : Gr n k :=
  ⟨Submodule.span ℝ (range fun i : Fin k ↦ (EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ) : E n)),
    (congrArg (fun f : Fin k → E n ↦ Module.finrank ℝ (Submodule.span ℝ (range f)))
      (funext fun i ↦ (EuclideanSpace.basisFun_apply (Fin n) ℝ (Fin.castLE hk i)).symm)).trans
      ((finrank_span_eq_card ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent.comp
        (Fin.castLE hk) (Fin.castLE_injective hk))).trans (Fintype.card_fin k))⟩

/-- The action of the orthogonal group on `G(n,k)`. An orthogonal matrix is injective, so the image has
the same dimension. -/
def rotate {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) (V : Gr n k) : Gr n k :=
  ⟨V.1.map (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ)),
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ ((WithLp.toLp_injective 2).comp
      ((Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := Q))).comp
        (WithLp.ofLp_injective 2))) V.1)).symm.trans V.2⟩

/-- The orthogonal group is compact. -/
instance instCompactSpaceOrthogonal (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (inferInstance : CompactSpace (unitary (Matrix (Fin n) (Fin n) ℝ)))

/-- The rotation-invariant probability measure on `G(n,k)`: the image of the Haar probability
measure of the orthogonal group under `Q ↦ Q V₀`, where `V₀` is the coordinate subspace. The library
proves that it is a probability measure (`instIsProbabilityMeasureGrassmannian`) and that rotations
preserve it (`map_rotate_grassmannian`). -/
def grassmannian (n k : ℕ) (hk : k ≤ n) : Measure (Gr n k) :=
  (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.orthogonalGroup (Fin n) ℝ))).map fun Q ↦ rotate Q (stdSubspace n k hk)

end KPlane
