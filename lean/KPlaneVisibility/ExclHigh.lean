-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.UpperScale
public import KPlaneVisibility.UpperBase
public import KPlaneVisibility.Counting

/-!
# The upper end of the range is excluded (Theorem 8.1)

The assembly of Section 8.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-- **Theorem 8.1.** The exponent `n = m + k` is excluded for `k ≥ 3`. -/
theorem excl_high {k : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) : Excl k m ((m : ℝ) + k) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hl : 2 ≤ l := by omega
  obtain ⟨ε, hε, hcount⟩ := counting (l := l) (m := m) hl hm
  obtain ⟨δ, hδ, hδ1, hscale⟩ := upper_scale (l := l) (m := m) hl hm hε
  refine ⟨δ, hδ, by linarith, ?_⟩
  intro K hK s C σ hs hσ h0 hμ _
  obtain ⟨σ', C', hsub, hσ', h0', hbase⟩ :=
    upper_base (k := l + 1) (by omega) hm hδ hδ1 hK hs hσ h0 hμ
  have hμ' : Frost (avg σ') ((m : ℝ) + (l + 1 : ℕ) - δ) C := by
    intro x r hr
    refine le_trans ?_ (hμ x r hr)
    unfold avg
    rw [Measure.bind_apply Metric.isClosed_closedBall.measurableSet σ'.measurable.aemeasurable,
      Measure.bind_apply Metric.isClosed_closedBall.measurableSet σ.measurable.aemeasurable]
    exact lintegral_mono fun A ↦ hsub A _
  obtain ⟨R, hR, hex⟩ := hscale K hK s C C' σ' (by push_cast at hs; exact hs) hσ' h0'
    (by convert hμ' using 1; push_cast; ring) hbase
  obtain ⟨h₀, hh₀, hno⟩ := hcount R hR
  obtain ⟨h, X, f, S, G, hlt, hdata⟩ := hex h₀ hh₀
  exact hno h X f S G hlt hdata

end KPlane
