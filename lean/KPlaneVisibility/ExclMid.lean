-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.MidContradiction
public import KPlaneVisibility.Choose

/-!
# The intermediate range is excluded

Theorem 6.1.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-- **Theorem 6.1.** Every exponent strictly between `m + k/2` and `m + k` is excluded. -/
theorem excl_mid (hk : 1 ≤ k) (hm : 1 ≤ m) {d : ℝ} (h1 : (m : ℝ) + k / 2 < d) (h2 : d < m + k) :
    Excl k m d := by
  obtain ⟨c, κ, hc, hc2, hκ, hscales⟩ := mid_scales hk hm h1 h2
  obtain ⟨δ₁, hδ₁, hno⟩ := mid_contradiction (m := m) hm (j := d - m - k / 2) (by linarith) hc hc2 hκ
  obtain ⟨δ, hδ, hδ4, hmain⟩ := hscales δ₁ hδ₁
  refine excl_of_core hk hm h1.le ⟨δ, hδ, hδ4, ?_⟩
  intro K μ σ A s C j₀ hs hone
  have := hone.finite_source
  obtain ⟨R, C₀, hR, hfreq⟩ := hmain K μ σ A s C j₀ hs hone
  exact hno (μ.map (PA A)) R C₀ hR hfreq

end KPlane
