-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Defs
public import KPlaneVisibility.LowPass

/-!
# Part V shared definitions: dyadic annular fields on `ℝ⁶ = ℝ⁴ × ℝ²`

Uses the exact telescoping dyadic resolution built from `KPlane.cutoff`:
`psiDyadic ξ = cutoff ξ - cutoff (2 • ξ)`, supported in `1/2 ≤ ‖ξ‖ ≤ √2`, so that
`lowPass (2⁻¹ ^ N) α y = lowPass 1 α y + ∑ j ∈ Finset.range N, annularField (2⁻¹ ^ (j + 1)) ...`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace CodimTwo.Kakeya

open KPlane CodimTwo

/-- Smooth radial annular symbol `ψ(ξ) = cutoff(ξ) - cutoff(2 ξ)` on `ℝ²`,
supported in `1/2 ≤ ‖ξ‖ ≤ √2` and telescoping cleanly with `KPlane.cutoff`. -/
def psiDyadic (ξ : E 2) : ℝ :=
  cutoff ξ - cutoff ((2 : ℝ) • ξ)

/-- The annular Fourier field `F_t(A, y)` of a spatial measure `ρ` on `Z 4 2 = ℝ⁴ × ℝ²`
evaluated at matrix `A : Mat 4 2` and output point `y : E 2`. -/
def annularField (t : ℝ) (ρ : Measure (Z 4 2)) (A : Mat 4 2) (y : E 2) : ℝ :=
  (2 * Real.pi) ^ (-(2 : ℝ)) *
    ∫ ξ : E 2, psiDyadic (t • ξ) *
      (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re

/-- Uniform ball-growth condition `ρ(B(x, r)) ≤ C r^s` for `0 < r ≤ 1` on `Z 4 2`. -/
def HasBallBound (ρ : Measure (Z 4 2)) (s C : ℝ) : Prop :=
  ∀ (x : Z 4 2) (r : ℝ), 0 < r → r ≤ 1 →
    ρ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)

/-- `psiDyadic` vanishes for `‖ξ‖ ≤ 1/2`. -/
lemma psiDyadic_eq_zero_of_norm_le_half {ξ : E 2} (hξ : ‖ξ‖ ≤ 1 / 2) :
    psiDyadic ξ = 0 := by
  have h1 : ‖ξ‖ ≤ 1 := hξ.trans (by norm_num)
  have h2 : ‖(2 : ℝ) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hc1 : cutoff ξ = 1 := by
    unfold cutoff
    exact Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg ξ])
  have hc2 : cutoff ((2 : ℝ) • ξ) = 1 := by
    unfold cutoff
    exact Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg ((2 : ℝ) • ξ)])
  simp [psiDyadic, hc1, hc2]

/-- `psiDyadic` vanishes for `‖ξ‖ ≥ √2`. -/
lemma psiDyadic_eq_zero_of_sqrt_two_le_norm {ξ : E 2} (hξ : Real.sqrt 2 ≤ ‖ξ‖) :
    psiDyadic ξ = 0 := by
  have hsq : 2 ≤ ‖ξ‖ ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg 2) hξ
    rw [Real.mul_self_sqrt (by norm_num), ← sq] at this
    exact this
  have hsq2 : 2 ≤ ‖(2 : ℝ) • ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith
  have hc1 : cutoff ξ = 0 := by
    unfold cutoff
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hc2 : cutoff ((2 : ℝ) • ξ) = 0 := by
    unfold cutoff
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [psiDyadic, hc1, hc2]

/-- Exact telescoping identity:
`cutoff ξ + ∑ j ∈ Finset.range N, psiDyadic ((2⁻¹)^(j+1) • ξ) = cutoff ((2⁻¹)^N • ξ)`. -/
lemma cutoff_add_sum_psiDyadic (N : ℕ) (ξ : E 2) :
    cutoff ξ + ∑ j ∈ Finset.range N, psiDyadic (((2 : ℝ)⁻¹ ^ (j + 1)) • ξ) =
      cutoff (((2 : ℝ)⁻¹ ^ N) • ξ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    unfold psiDyadic
    have h2 : (2 : ℝ) • (((2 : ℝ)⁻¹ ^ (N + 1)) • ξ) = ((2 : ℝ)⁻¹ ^ N) • ξ := by
      rw [smul_smul, pow_succ']
      congr 1
      ring
    rw [h2]
    ring

end CodimTwo.Kakeya
