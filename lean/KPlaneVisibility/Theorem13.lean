-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Theorem12
public import KPlaneVisibility.StrictBox
public import KPlaneVisibility.LowEasy
public import KPlaneVisibility.ExclLowHard
public import KPlaneVisibility.ExclMid
public import KPlaneVisibility.ExclHigh
public import KPlaneVisibility.PermTransfer
public import KPlaneVisibility.FiveFinal

/-!
# Theorem 1.3

The uniform gain over `n - k/2` for `k ≥ 3`, and the explicit gain `1/125` for three-planes in
five-dimensional space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-- **Theorem 1.3, first part.** For all integers `3 ≤ k < n` there is `ε > 0`, depending only on `n`
and `k`, such that for every compact `K ⊆ ℝⁿ`, `dim_H S_V(K) ≤ n - k/2 - ε` for almost every
`V ∈ G(n,k)`. -/
theorem theorem_1_3 {n k : ℕ} (hk : 3 ≤ k) (hkn : k < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set (E n), IsCompact K →
      ∀ᵐ V ∂grassmannian n k hkn.le,
        dimH (singletonSection K V.1) ≤ ENNReal.ofReal ((n : ℝ) - k / 2 - ε) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have hm : 1 ≤ m := by omega
  have hall : ∀ d : ℝ, (m : ℝ) + k / 2 ≤ d → d ≤ m + k → Excl k m d := by
    intro d h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · rcases Nat.lt_or_ge (2 * m) k with h | h
      · exact excl_low_easy hm h
      · exact excl_low_hard hk (by omega) h
    rcases h2.eq_or_lt with rfl | h2
    · exact excl_high hk hm
    · exact excl_mid (by omega) hm h1 h2
  obtain ⟨ε, hε, hbox⟩ := strict_box (by omega) hm hall
  refine ⟨ε, hε, fun K hK ↦ perm_transfer k m K _ fun π ↦ ?_⟩
  have hK' : IsCompact (glue k m ⁻¹' (permE π '' K)) := by
    have h := (hK.image (permE π).continuous).image (glue k m).symm.continuous
    rwa [(glue k m).symm.image_eq_preimage_symm] at h
  have h := hbox _ hK'
  have hval : (m : ℝ) + k / 2 - ε = ((k + m : ℕ) : ℝ) - k / 2 - ε := by push_cast; ring
  rwa [hval] at h

/-- **Theorem 1.3, second part.** For three-planes in `ℝ⁵` one may take `ε = 1/125`: for every compact
`K ⊆ ℝ⁵`, `dim_H S_V(K) ≤ 5 - 3/2 - 1/125 = 3.492` for almost every `V ∈ G(5,3)`. -/
theorem theorem_1_3_five (K : Set (E 5)) (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian 5 3 (Nat.le_add_right 3 2),
      dimH (singletonSection K V.1) ≤ ENNReal.ofReal ((5 : ℝ) - 3 / 2 - 1 / 125) := by
  have h := perm_transfer 3 2 K (ENNReal.ofReal 3.492) fun π ↦ five_box (by
    have h := (hK.image (permE π).continuous).image (glue 3 2).symm.continuous
    rwa [(glue 3 2).symm.image_eq_preimage_symm] at h)
  have hval : (5 : ℝ) - 3 / 2 - 1 / 125 = 3.492 := by norm_num
  rw [hval]
  exact h

end KPlane
