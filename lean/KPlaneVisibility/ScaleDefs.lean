-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs

/-!
# The data of the two counts at one scale

The output of the selection in Section 9.4 at one scale `h`, with all losses of the form `h^{±ε}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-- The integral of a function of matrices over the matrices with slope `v` over `(1, w)`. -/
noncomputable def fib1 (g : Mat 3 2 → ℝ) (w v : E 2) : ℝ := ∫ B : Mat 2 2, g (joinA w v B)

/-- The integral over the matrices with slopes `v` over `(1, w)` and `v'` over `(0, 1, q)`. -/
noncomputable def fib2 (g : Mat 3 2 → ℝ) (w v : E 2) (q : E 1) (v' : E 2) : ℝ :=
  ∫ c : Mat 1 2, g (joinA w v (joinA q v' c))

/-- What both counts share: `X` are the centers of the spatial cubes of side about `h`, and `f x A` is
the mass of the test of `A` in the cube of `x`. -/
structure CubeScale (ε R h : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ) : Prop where
  h_pos : 0 < h
  h_lt : h < 1
  bounded : ∀ x ∈ X, ‖x‖ ≤ R
  separated : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → R⁻¹ * h ≤ ‖x - y‖
  meas : ∀ x, Measurable (f x)
  nonneg : ∀ x A, 0 ≤ f x A
  chart : ∀ x A, A ∉ box 3 2 1 → f x A = 0
  mass : ∀ A, ∑ x ∈ X, f x A ≤ 1
  ball_le : ∀ x ∈ X, ∀ A, ∀ ρ : ℝ, h ≤ ρ → ρ ≤ 1 →
    (∑ y ∈ X with ‖x - y‖ ≤ ρ, f y A) ≤ h ^ (-ε) * ρ ^ (3.492 : ℝ)

/-- The data for the count with two lines. `G x` are the matrices and directions selected at `x`. -/
structure LineScale (a D C l c₂ ε η R h : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
    (G : Z 3 2 → Set (Mat 3 2 × E 2)) : Prop extends CubeScale ε R h X f where
  good_meas : ∀ x ∈ X, MeasurableSet (G x)
  good_dir : ∀ x ∈ X, ∀ p ∈ G x, p.2 ∈ wbox 2
  good_cube : ∀ x ∈ X, ∀ p ∈ G x, h ^ (D + ε) ≤ ∫ A, f x A ∧ ∫ A, f x A ≤ h ^ (D - ε)
  good_fib : ∀ x ∈ X, ∀ p ∈ G x, h ^ (C + ε) ≤ fib1 (f x) p.2 (slope p.1 p.2)
  good_base : ∀ x ∈ X, ∀ p ∈ G x, (∑ y ∈ X with ‖quot p.2 (slope p.1 p.2) (y - x)‖ ≤ R * h,
    fib1 (f y) p.2 (slope p.1 p.2)) ≤ h ^ (a - ε)
  good_tube : ∀ x ∈ X, ∀ p ∈ G x, h ^ (3.492 - l + ε) ≤
    ∑ y ∈ X with ‖quot p.2 (slope p.1 p.2) (y - x)‖ ≤ R * h, f y p.1
  good_mass : ENNReal.ofReal (h ^ η) ≤ ∑ x ∈ X, ∫⁻ A, ∫⁻ w,
    {p : Mat 3 2 × E 2 | p ∈ G x}.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w)
  exc : ∑ x ∈ X, ∫⁻ A, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1,
    {p : Mat 3 2 × E 2 × E 1 | h ^ (c₂ - ε) <
      fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
      (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q) ≤ ENNReal.ofReal (h ^ (10 * η))

/-- The data for the count with two planes through a common line. -/
structure PlaneScale (b a C l c₁ ε η R h : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
    (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)) : Prop extends CubeScale ε R h X f where
  base_le : ∀ x ∈ X, ∀ A, (∑ y ∈ X with ‖PA A (y - x)‖ ≤ R * h, f y A) ≤ h ^ (b - ε)
  good_meas : ∀ x ∈ X, MeasurableSet (G x)
  good_dir : ∀ x ∈ X, ∀ p ∈ G x, p.2.1 ∈ wbox 2 ∧ p.2.2 ∈ wbox 1
  good_line : ∀ x ∈ X, ∀ p ∈ G x, fib1 (f x) p.2.1 (slope p.1 p.2.1) ≤ h ^ (c₁ - ε)
  good_fib : ∀ x ∈ X, ∀ p ∈ G x, h ^ (C + ε) ≤
    fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)
  good_base : ∀ x ∈ X, ∀ p ∈ G x,
    (∑ y ∈ X with ‖quot p.2.2 (slope (tailC p.1) p.2.2) (quot p.2.1 (slope p.1 p.2.1) (y - x))‖ ≤ R * h,
      fib2 (f y) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)) ≤ h ^ (a - ε)
  good_tube : ∀ x ∈ X, ∀ p ∈ G x, h ^ (3.492 - l + ε) ≤
    ∑ y ∈ X with ‖quot p.2.2 (slope (tailC p.1) p.2.2) (quot p.2.1 (slope p.1 p.2.1) (y - x))‖ ≤ R * h,
      f y p.1
  good_tube_le : ∀ x ∈ X, ∀ p ∈ G x,
    (∑ y ∈ X with ‖quot p.2.2 (slope (tailC p.1) p.2.2) (quot p.2.1 (slope p.1 p.2.1) (y - x))‖ ≤ R * h,
      f y p.1) ≤ h ^ (3.492 - l - ε)
  good_mass : ENNReal.ofReal (h ^ η) ≤ ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ q,
    {p : Mat 3 2 × E 2 × E 1 | p ∈ G x}.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q)

/-- The conditions on a pair of centers and its first direction in the count with lines. -/
def AdmL (a D C ε R h ρ : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ) (x y : Z 3 2)
    (w v : E 2) : Prop :=
  w ∈ wbox 2 ∧ ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ ∧ ‖quot w v (y - x)‖ ≤ 4 * h ∧
    h ^ (C + ε) ≤ fib1 (f x) w v ∧ h ^ (C + ε) ≤ fib1 (f y) w v ∧
    (∑ y' ∈ X with ‖quot w v (y' - x)‖ ≤ R * h, fib1 (f y') w v) ≤ h ^ (a - ε) ∧
    (h ^ (D + ε) ≤ ∫ A, f x A ∧ ∫ A, f x A ≤ h ^ (D - ε)) ∧
    (h ^ (D + ε) ≤ ∫ A, f y A ∧ ∫ A, f y A ≤ h ^ (D - ε))

/-- Aligned pairs, tested by the slope of a new matrix over a second direction. -/
noncomputable def freshL (a D C ε R h ρ : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ) : ℝ≥0∞ :=
  ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w, ∫⁻ v, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
    (fun _ ↦ ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) *
      volume {w' : E 2 | w' ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}) (w, v)

/-- The conditions on a pair of centers and its first plane in the count with planes. -/
def AdmP (a C c₁ ε R h ρ τ : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ) (x y : Z 3 2)
    (w v : E 2) (q : E 1) (v' : E 2) : Prop :=
  ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ ∧ τ * ρ ≤ |(y - x).1 1 - (y - x).1 0 * w 0| ∧
    ‖quot q v' (quot w v (y - x))‖ ≤ 4 * h ∧
    h ^ (C + ε) ≤ fib2 (f x) w v q v' ∧ h ^ (C + ε) ≤ fib2 (f y) w v q v' ∧
    (∑ y' ∈ X with ‖quot q v' (quot w v (y' - x))‖ ≤ R * h, fib2 (f y') w v q v') ≤ h ^ (a - ε) ∧
    fib1 (f x) w v ≤ h ^ (c₁ - ε) ∧ fib1 (f y) w v ≤ h ^ (c₁ - ε)

/-- Aligned pairs, tested by the slope of a new matrix over a second plane through the same line. -/
noncomputable def freshP (a C c₁ ε R h ρ τ : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ) :
    ℝ≥0∞ :=
  ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) *
    volume {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w (slope B w) q v'} *
    volume {q' : E 1 | q' ∈ wbox 1 ∧
      h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q' (slope (tailC B) q')}

end KPlane
