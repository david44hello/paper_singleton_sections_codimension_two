-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.Defs
public import KPlaneVisibility.HyperDefs
public import KPlaneVisibility.Transfer

/-!
# Shared definitions for Part V centered scalar slab bounds and transverse source estimates

Provides the shared geometric definitions (`unitDir2`, `slabDot`, `edge4`, `vol4`) and
dyadic transverse-band Fourier field (`chiBand`, `bandSymbol`, `transverseField`) used by
`CenteredSlab`, `FourVolume`, `TransverseSource`, and `CenteredScalar`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace CodimTwo.Kakeya

open KPlane CodimTwo

/-- Unit vector `(cos φ, sin φ)` in `ℝ²`. -/
def unitDir2 (φ : ℝ) : E 2 :=
  WithLp.toLp 2 ![Real.cos φ, Real.sin φ]

/-- The slab inner product `N_{(φ, w)} · z = ⟨unitDir2 φ, z.2⟩ - ⟨w, z.1⟩`. -/
def slabDot (φ : ℝ) (w : E 4) (z : Z 4 2) : ℝ :=
  inner ℝ (unitDir2 φ) z.2 - inner ℝ w z.1

/-- Four edge vectors from `x` to a 4-tuple `q` in `E 6 = ℝ⁶`. -/
def edge4 (x : Z 4 2) (q : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) : Fin 4 → E 6 :=
  ![glue 4 2 (q.1.1 - x), glue 4 2 (q.1.2 - x),
    glue 4 2 (q.2.1 - x), glue 4 2 (q.2.2 - x)]

/-- Four-dimensional Gram volume of the four edges from `x` to `q` in `ℝ⁶`. -/
def vol4 (x : Z 4 2) (q : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 4 =>
    inner ℝ (edge4 x q i) (edge4 x q j)))

/-- Smooth 1D low-pass bump `f(u) = smoothTransition(2 - u²)`, equal to `1` for `|u| ≤ 1`
and `0` for `|u| ≥ √2`. -/
def bump1D (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u ^ 2)

/-- Smooth 1D dyadic band symbol `chiBand(u) = bump1D(u) - bump1D(2 u)`, supported in
`1/2 ≤ |u| ≤ √2` and telescoping cleanly: `∑_{k < N} chiBand (2^k u) = bump1D u - bump1D (2^N u)`. -/
def chiBand (u : ℝ) : ℝ :=
  bump1D u - bump1D (2 * u)

lemma bump1D_nonneg (u : ℝ) : 0 ≤ bump1D u :=
  Real.smoothTransition.nonneg _

lemma bump1D_le_one (u : ℝ) : bump1D u ≤ 1 :=
  Real.smoothTransition.le_one _

lemma bump1D_eq_one_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) : bump1D u = 1 := by
  unfold bump1D
  apply Real.smoothTransition.one_of_one_le
  have hsq : u ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u]
  linarith

lemma bump1D_eq_zero_of_sqrt_two_le_abs {u : ℝ} (hu : Real.sqrt 2 ≤ |u|) : bump1D u = 0 := by
  unfold bump1D
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 2 ≤ u ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg 2) hu
    rw [Real.mul_self_sqrt (by norm_num), ← sq, sq_abs] at this
    exact this
  linarith

lemma chiBand_eq_zero_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) : chiBand u = 0 := by
  unfold chiBand
  rw [bump1D_eq_one_of_abs_le_one (by linarith),
    bump1D_eq_one_of_abs_le_one (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith),
    sub_self]

lemma chiBand_eq_zero_of_sqrt_two_le_abs {u : ℝ} (hu : Real.sqrt 2 ≤ |u|) : chiBand u = 0 := by
  unfold chiBand
  have h2 : Real.sqrt 2 ≤ |2 * u| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.sqrt_nonneg 2]
  rw [bump1D_eq_zero_of_sqrt_two_le_abs hu, bump1D_eq_zero_of_sqrt_two_le_abs h2, sub_self]

lemma sum_chiBand (N : ℕ) (u : ℝ) :
    ∑ k ∈ Finset.range N, chiBand ((2 : ℝ) ^ k * u) = bump1D u - bump1D ((2 : ℝ) ^ N * u) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold chiBand
    have h2 : 2 * ((2 : ℝ) ^ N * u) = (2 : ℝ) ^ (N + 1) * u := by
      rw [pow_succ]; ring
    rw [h2]; ring

/-- Transverse frequency band symbol at scale `t`, transverse relative width `b_band`, and frame `Q`. -/
def bandSymbol (b_band t : ℝ) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (ξ : E 2) : ℝ :=
  psiDyadic (t • ξ) * chiBand (t * (rot (j := 1) Q ξ 0) / b_band)

/-- The transverse-band Fourier field of `ρ` at scale `t`, relative transverse band `b_band`,
frame `Q`, matrix `A`, and output `y`. -/
def transverseField (b_band t : ℝ) (ρ : Measure (Z 4 2))
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (y : E 2) : ℝ :=
  (2 * Real.pi) ^ (-(2 : ℝ)) *
    ∫ ξ : E 2, bandSymbol b_band t Q ξ *
      (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re

end CodimTwo.Kakeya
