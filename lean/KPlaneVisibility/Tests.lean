-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.SourceAE

/-!
# Families of tests and the exclusion of a local dimension

The objects of Section 4. All matrices have entries in `[-1, 1]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-- The points whose dyadic cube at level `j` has mass at least `2^{-jp}`. -/
def heavy (μ : Measure (Z k m)) (j : ℕ) (p : ℝ) : Set (Z k m) :=
  {z | (2 : ℝ) ^ (-(j : ℝ) * p) ≤ μ.real (cube j (cell j z))}

/-- A measurable family of test measures on the singleton sections of `K`, with ball exponent `s`. -/
structure TestFamily (K : Set (Z k m)) (s : ℝ) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)) :
    Prop where
  mass_le : ∀ A, σ A univ ≤ 1
  frost : ∀ A, Frost (σ A) s 1
  carrier : ∀ A, ∃ F, IsCompact F ∧ F ⊆ sing A K ∧ σ A Fᶜ = 0
  chart : ∀ A, A ∉ box k m 1 → σ A = 0

/-- The average of a family of tests over the matrices. -/
noncomputable def avg (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)) : Measure (Z k m) :=
  (volume.restrict (box k m 1)).bind σ

/-- The local dimension `d` is excluded: for some `δ > 0` and all `s ≥ m + k/2 - δ`, no nonzero average of
tests with ball exponent `s` has ball exponent `d - δ` and cubes of mass at least `2^{-j(d+δ)}` infinitely
often almost everywhere. -/
def Excl (k m : ℕ) (d : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (K : Set (Z k m)), IsCompact K →
    ∀ (s C : ℝ) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)),
      (m : ℝ) + k / 2 - δ ≤ s → TestFamily K s σ → avg σ ≠ 0 → Frost (avg σ) (d - δ) C →
        ¬ ∀ᵐ z ∂avg σ, ∃ᶠ j : ℕ in atTop, z ∈ heavy (avg σ) j (d + δ)

/-- One good matrix `A` with a source `μ` of ball exponent `d` and a test `σ` on the singleton
section, for which all small cubes have mass at least `2^{-j(k+m+ε)}` and infinitely many have
mass at least `2^{-jp}`. -/
structure OneMatrix (K : Set (Z k m)) (μ σ : Measure (Z k m)) (A : Mat k m) (s d p ε C : ℝ)
    (j₀ : ℕ) : Prop where
  compact : IsCompact K
  finite_source : IsFiniteMeasure μ
  source_carrier : μ Kᶜ = 0
  source_frost : Frost μ d C
  source_good : GoodSource (k + m) μ d A
  finite_test : IsFiniteMeasure σ
  test_ne_zero : σ ≠ 0
  test_carrier : ∃ F, IsCompact F ∧ F ⊆ sing A K ∧ σ Fᶜ = 0
  test_frost : Frost σ s 1
  dim_le : d ≤ k + m
  all_scales : ∀ j : ℕ, j₀ ≤ j → ∀ q, σ (cube j q) ≠ 0 →
    (2 : ℝ) ^ (-(j : ℝ) * (k + m + ε)) ≤ μ.real (cube j q)
  often : ∀ᵐ z ∂σ, ∃ᶠ j : ℕ in atTop, z ∈ heavy μ j p

end KPlane
