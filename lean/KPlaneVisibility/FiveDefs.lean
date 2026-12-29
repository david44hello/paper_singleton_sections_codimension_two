-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LineDefs
public import KPlaneVisibility.Transfer
public import KPlaneVisibility.UpperBase

/-!
# Fibrations by lines and planes, and polynomial exceptions

Objects of Section 9.3 for three-planes in five-dimensional space. A `Fib j l Θ` describes the matrices `A` that are
fixed on a horizontal `j`-plane: `θ` holds the plane and the values of `A` on it, `B` the free columns.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k l m j : ℕ}

/-- A sequence of masses that is polynomially small in the scale `2⁻ⁱ`. -/
def PolyExc (P : ℕ → ℝ≥0∞) : Prop :=
  ∃ κ C : ℝ, 0 < κ ∧ ∀ i : ℕ, P i ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(i : ℝ) * κ))

/-- The mass of the dyadic cube at level `i` that contains `z`. -/
noncomputable def cm (i : ℕ) (μ : Measure (Z k m)) (z : Z k m) : ℝ := μ.real (cube i (cell i z))

/-- The columns of a matrix after the first one. -/
def tailC (A : Mat (l + 1) m) : Mat l m := Matrix.of fun i c ↦ A i c.succ

/-- The data of a fibration: directions with values `θ`, the matrix with free columns `B`, the
quotient by the `j`-plane over `θ`, and this quotient as a projection `PA (mat θ)`. -/
structure Fib (j l : ℕ) (Θ : Type) [MeasurableSpace Θ] where
  /-- the measure on the directions and values -/
  dir : Measure Θ
  /-- the directions in the chart -/
  good : Set Θ
  /-- the matrix with given values on the `j`-plane and free columns `B` -/
  join : Θ → Mat l 2 → Mat 3 2
  /-- the quotient by the `j`-plane -/
  quo : Θ → Z 3 2 → Z l 2
  /-- the `j`-plane in `ℝ⁵` as the graph of a matrix -/
  mat : Θ → Mat j (l + 2)
  /-- the coordinates regrouped -/
  reg : Z 3 2 → Z j (l + 2)

/-- The properties of a fibration. -/
structure IsFib {Θ : Type} [MeasurableSpace Θ] (F : Fib j l Θ) : Prop where
  dims : j + l = 3 ∧ 1 ≤ j ∧ 1 ≤ l
  sfin : SFinite F.dir
  good_meas : MeasurableSet F.good
  dir_good : F.dir F.goodᶜ = 0
  join_meas : Measurable fun p : Θ × Mat l 2 ↦ F.join p.1 p.2
  join_cont : ∀ θ, Continuous (F.join θ)
  quo_meas : Measurable fun p : Θ × Z 3 2 ↦ F.quo p.1 p.2
  mat_meas : Measurable F.mat
  PA_quo : ∀ θ B z, PA B (F.quo θ z) = PA (F.join θ B) z
  PA_mat : ∀ θ z, PA (F.mat θ) (F.reg z) = glue l 2 (F.quo θ z)
  reg_equiv : ∃ e : Z 3 2 ≃L[ℝ] Z j (l + 2), ⇑e = F.reg
  reg_norm : ∀ z, ‖F.reg z‖ ≤ 3 * ‖z‖ ∧ ‖z‖ ≤ 3 * ‖F.reg z‖
  reg_cell : ∀ i z z', cell i (F.reg z) = cell i (F.reg z') ↔ cell i z = cell i z'
  disint : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≤ 8 ∧ ∀ f : Mat 3 2 → ℝ≥0∞, Measurable f →
    ∫⁻ θ, (∫⁻ B : Mat l 2, f (F.join θ B)) ∂F.dir = c * ∫⁻ A, f A
  mat_le : ∀ f : Mat j (l + 2) → ℝ≥0∞, Measurable f →
    ∫⁻ θ, f (F.mat θ) ∂F.dir ≤ 8 * ∫⁻ M, f M
  bounded : ∀ θ ∈ F.good, ∀ B, F.join θ B ∈ box 3 2 1 → F.mat θ ∈ box j (l + 2) 4 ∧ B ∈ box l 2 1

section

variable {Θ : Type} [MeasurableSpace Θ] (F : Fib j l Θ)
  (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))

/-- The tests on the planes that contain the `j`-plane over `θ`, integrated over the free columns. -/
noncomputable def Fib.fib (θ : Θ) : Measure (Z 3 2) :=
  (volume : Measure (Mat l 2)).bind fun B ↦ σ (F.join θ B)

/-- Its image in the quotient. -/
noncomputable def Fib.out (θ : Θ) : Measure (Z l 2) := (F.fib σ θ).map (F.quo θ)

/-- The image of a single test in the quotient. -/
noncomputable def Fib.psi (θ : Θ) (B : Mat l 2) : Measure (Z l 2) :=
  (σ (F.join θ B)).map (F.quo θ)

/-- The mass of an event under the joint measure of the matrix, the point and the direction. -/
noncomputable def Fib.prob (Ev : Θ → Mat l 2 → Z 3 2 → Prop) : ℝ≥0∞ :=
  ∫⁻ θ, (∫⁻ B : Mat l 2, σ (F.join θ B) {z | Ev θ B z}) ∂F.dir

/-- Every exponent below `a` bounds the masses in the quotient, up to polynomial exceptions. -/
def Fib.Low (a : ℝ) : Prop := ∀ p : ℝ, p < a →
  PolyExc fun i ↦ F.prob σ fun θ _ z ↦ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)

/-- No exponent above `a` does so: at arbitrarily small scales the exceptional mass is larger than
any given power of the scale. -/
def Fib.Often (a : ℝ) : Prop := ∀ p : ℝ, a < p → ∀ η : ℝ, 0 < η → ∃ᶠ i : ℕ in atTop,
  ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * η)) ≤
    F.prob σ fun θ _ z ↦ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)

end

/-- A family of tests for `n = 5`, `k = 3` with uniform ball exponents: `d` for the average and `b`
for the projected tests. The tests sit on a compact part of the singleton relation. -/
structure FiveData (K : Set (Z 3 2)) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (d b C : ℝ) : Prop where
  compact : IsCompact K
  test : TestFamily K 3.492 σ
  ne : avg σ ≠ 0
  source : Frost (avg σ) d C
  base : ∀ A, Frost ((σ A).map (PA A)) b C
  rel : ∃ Γ : Set (Mat 3 2 × Z 3 2), IsCompact Γ ∧ (∀ p ∈ Γ, p.2 ∈ sing p.1 K) ∧
    ∀ A, σ A {z | (A, z) ∉ Γ} = 0

/-- Lines over the directions `(1, w)`, `w ∈ [-1,1]²`, with slope `v`. -/
noncomputable def lineFib : Fib 1 2 (E 2 × E 2) where
  dir := (volume.restrict (wbox 2)).prod volume
  good := {θ | θ.1 ∈ wbox 2}
  join θ B := joinA θ.1 θ.2 B
  quo θ z := quot θ.1 θ.2 z
  mat θ := Matrix.of fun i _ ↦ Fin.append (fun c : Fin 2 ↦ θ.1 c) (fun c : Fin 2 ↦ θ.2 c) i
  reg z := (WithLp.toLp 2 fun _ ↦ z.1 0,
    WithLp.toLp 2 (Fin.append (fun c : Fin 2 ↦ z.1 c.succ) (fun c : Fin 2 ↦ z.2 c)))

/-- Planes spanned by `(1, w)` and `(0, 1, q)`, `w ∈ [-1,1]²`, `q ∈ [-1,1]`, with slopes `v` and `v'`.
The plane is `x₂ = p₀ x₀ + q x₁` with `p₀ = w₁ - q w₀`. -/
noncomputable def flagFib : Fib 2 1 ((E 2 × E 2) × (E 1 × E 2)) where
  dir := ((volume.restrict (wbox 2)).prod volume).prod ((volume.restrict (wbox 1)).prod volume)
  good := {θ | θ.1.1 ∈ wbox 2 ∧ θ.2.1 ∈ wbox 1}
  join θ c := joinA θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 c)
  quo θ z := quot θ.2.1 θ.2.2 (quot θ.1.1 θ.1.2 z)
  mat θ := Matrix.of fun i c ↦ Fin.append
    (fun _ : Fin 1 ↦ if c = 0 then θ.1.1 1 - θ.2.1 0 * θ.1.1 0 else θ.2.1 0)
    (fun e : Fin 2 ↦ if c = 0 then θ.1.2 e - θ.1.1 0 * θ.2.2 e else θ.2.2 e) i
  reg z := (WithLp.toLp 2 fun c : Fin 2 ↦ z.1 c.castSucc,
    WithLp.toLp 2 (Fin.append (fun _ : Fin 1 ↦ z.1 2) (fun c : Fin 2 ↦ z.2 c)))

end KPlane
