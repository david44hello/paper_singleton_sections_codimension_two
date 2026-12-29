-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.RectStep4_GaussContradiction

/-!
# Proposition 3.1: A rectangle before choosing the auxiliary line

Self-contained Lean formalization of Section 3 of the companion singleton-rectangle paper (`refine:rectangle`).
In five dimensions (`k = 3`, `m = 2`), for almost every sample `(A, x)` under `dΓ = dA dσ_A(x)`
and every `ε > 0`, there exist arbitrarily small dyadic `r = 2⁻ʲ` and some dyadic `R = 2⁻ⁱ` with
`r ≤ R ≤ 1` such that `F_{r,R}(A, x) > r^{1+ε} R²`.

Zero external preprints or custom axioms are used.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace SingletonRect

open KPlane

/-- **Proposition 3.1** (`refine:rectangle`, the companion singleton-rectangle paper §3).
In five dimensions (`k = 3, m = 2`), for a measurable family `F` of Frostman measures of exponent
`3 < s < 4` on a compact set `K ⊆ ℝ⁵` supported a.e. on singleton sections, at `jointLaw`-almost
every `(A, x)` and for every `ε > 0` and every `N : ℕ`, there exist `j ≥ N` and `i ≤ j` such that
with `r = 2⁻ʲ` and `R = 2⁻ⁱ`, `rectMass F.σ A x r R > ENNReal.ofReal (r ^ (1 + ε) * R ^ 2)`. -/
theorem prop_3_1_rectangle {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4) {K : Set (Z 3 2)}
    (fam : SingletonFamily 3 s K) :
    ∀ᵐ p ∂(@jointLaw 3 2 fam.σ fam.hSFin),
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∃ i : ℕ, i ≤ j ∧
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2) <
          rectMass fam.σ p.1 p.2 ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i) := by
  by_contra hfail
  obtain ⟨bad⟩ := RectHelpers.exists_rectBadFamily_of_not_prop31 fam hfail
  exact RectHelpers.rectBadFamily_false hs3 hs4 bad

end SingletonRect
