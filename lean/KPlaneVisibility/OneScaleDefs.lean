-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LineDefs

/-!
# The counting data at one scale

The output of Section 8.2, at scales `h` and `r = h²`, with all losses of the form `h^{-ε}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-- The data for the count of Section 8.3 at one scale `h`. `X` are the centers of the spatial cubes
of side about `h²`, `f x` is the mass of the test in the cube as a function of the matrix, `S x w` the
slopes available at `x` over the direction `(1, w)`, and `G` the good triples. -/
structure OneScale (l m : ℕ) (R ε h : ℝ) (X : Finset (Z (l + 1) m))
    (f : Z (l + 1) m → Mat (l + 1) m → ℝ) (S : Z (l + 1) m → E l → Finset (E m))
    (G : Z (l + 1) m → Set (Mat (l + 1) m × E l)) : Prop where
  h_pos : 0 < h
  h_lt : h < 1
  bounded : ∀ x ∈ X, ‖x‖ ≤ R
  separated : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → R⁻¹ * h ^ 2 ≤ ‖x - y‖
  meas : ∀ x, Measurable (f x)
  nonneg : ∀ x A, 0 ≤ f x A
  chart : ∀ x A, A ∉ box (l + 1) m 1 → f x A = 0
  mass : ∀ A, ∑ x ∈ X, f x A ≤ 1
  cube_le : ∀ x ∈ X, ∀ A, f x A ≤ h ^ (2 * (m : ℝ) + (l + 1) - ε)
  ball_le : ∀ x ∈ X, ∀ A, ∀ ρ : ℝ, h ^ 2 ≤ ρ → ρ ≤ 1 →
    (∑ y ∈ X with ‖x - y‖ ≤ ρ, f y A) ≤ h ^ (-ε) * ρ ^ ((m : ℝ) + (l + 1) / 2)
  base_le : ∀ x ∈ X, ∀ A, (∑ y ∈ X with ‖PA A (y - x)‖ ≤ R * h ^ 2, f y A) ≤ h ^ (2 * (m : ℝ) - ε)
  slopes_meas : ∀ x ∈ X, MeasurableSet {q : E l × E m | ∃ c ∈ S x q.1, ‖q.2 - c‖ ≤ h}
  slopes_card : ∀ x ∈ X, ∀ w, ((S x w).card : ℝ) ≤ h ^ (1 - (m : ℝ) - ε)
  slopes_sep : ∀ x ∈ X, ∀ w, ∀ c ∈ S x w, ∀ c' ∈ S x w, c ≠ c' → R⁻¹ * h ≤ ‖c - c'‖
  slopes_heavy : ∀ x ∈ X, ∀ w ∈ wbox l, ∀ c ∈ S x w,
    h ^ (2 * ((l : ℝ) + 1 + m) + m - 1 + ε) ≤ ∫ B in {B | ‖slope B w - c‖ ≤ R * h}, f x B
  good_meas : ∀ x ∈ X, MeasurableSet (G x)
  good_dir : ∀ x ∈ X, ∀ q ∈ G x, q.2 ∈ wbox l ∧ ∃ c ∈ S x q.2, ‖slope q.1 q.2 - c‖ ≤ h
  good_line : ∀ x ∈ X, ∀ q ∈ G x, h ^ ((l : ℝ) + 2 * m + ε) ≤
    ∑ y ∈ X with ‖quot q.2 (slope q.1 q.2) (y - x)‖ ≤ R * h ^ 2, f y q.1
  good_mass : h ^ ε ≤ ∑ x ∈ X, ∫ q in G x, f x q.1 ∂(volume.prod (volume.restrict (wbox l)))

end KPlane
