-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Packing

/-!
# Theorem 1.2

The packing dimension estimate as printed.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-- **Theorem 1.2.** For all integers `1 ≤ k < n` and every compact `K ⊆ ℝⁿ`,
`dim_H S_V(K) ≤ (n - k + dim_P K) / 2` for almost every `V ∈ G(n,k)`. -/
theorem theorem_1_2 {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {K : Set (E n)} (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian n k hkn.le,
      dimH (singletonSection K V.1) ≤ (((n - k : ℕ) : ℝ≥0∞) + packingDim K) / 2 := by
  rw [packingDim_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have h := chart_transfer k m K _ (packing_chart hk (by omega) hK)
  simpa using h

end KPlane
