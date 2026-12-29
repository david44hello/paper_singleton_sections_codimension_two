-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Theorem12
public import KPlaneVisibility.Theorem13
public import KPlaneVisibility.Corollaries
public import SingletonRect.FlagReduction

/-!
# Theorem 1.2 (`thm:uniform`): Uniform codimension-`m` saving `2m - ε_m`

Complete unconditional proof of Theorem 1.2 (Part II of this paper (version 3)):
For every integer `m ≥ 2`, there exists `ε_m > 0` depending only on `m` such that for every `k ≥ 1`
and every compact `K ⊆ ℝ^{k+m}`, `dim_H S_V(K) ≤ 2m - ε_m` for almost every `V ∈ G(k+m, k)`.

Uses:
- `SingletonRect.flag_reduction_lemma` (Part II, Lemma `flag`)
- `KPlane.theorem_1_3` and `KPlane.general_bound` (from `KPlaneVisibility`, earlier paper
  `GoelPacking` Theorems 1.2 & 1.3).

Zero external preprints and zero custom axioms.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CodimTwo

open KPlane SingletonRect

/-- **Theorem 1.2 (`thm:uniform`, Part II).**
For each integer `m ≥ 2` there exists `ε_m > 0`, depending only on `m`, such that for every
`k ≥ 1` and every compact set `K ⊆ ℝ^{k+m}`,
`dim_H S_V(K) ≤ 2m - ε_m` for almost every `V ∈ G(k+m, k)`. -/
theorem theorem_1_2 {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k : ℕ} (_hk : 1 ≤ k) (K : Set (E (k + m))), IsCompact K →
      ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m),
        dimH (singletonSection K V.1) ≤ ENNReal.ofReal (2 * (m : ℝ) - ε) := by
  let j : ℕ := 2 * m
  have hj3 : 3 ≤ j := by omega
  have hjm : j < j + m := by omega
  obtain ⟨ε₀, hε₀_pos, hthm13⟩ := KPlane.theorem_1_3 (n := j + m) (k := j) hj3 hjm
  refine ⟨min ε₀ (1 / 2 : ℝ), lt_min hε₀_pos (by norm_num), ?_⟩
  intro k hk K hK
  set ε : ℝ := min ε₀ (1 / 2 : ℝ)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  by_cases hkj : j ≤ k
  · -- `k ≥ 2m`: transfer the `j = 2m` bound via Lemma `flag` (`flag_reduction_lemma`).
    have hb0 : 0 ≤ 2 * (m : ℝ) - ε := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hbj : 2 * (m : ℝ) - ε < (j : ℝ) := by
      have hj_cast : (j : ℝ) = 2 * (m : ℝ) := by simp [j]
      linarith
    refine flag_reduction_lemma (m := m) (j := j) (by omega) (by omega) hb0 hbj ?_ hkj K hK
    intro F hF
    filter_upwards [hthm13 F hF] with U hU
    refine hU.trans (ENNReal.ofReal_le_ofReal ?_)
    have hj_cast : (j : ℝ) = 2 * (m : ℝ) := by simp [j]
    have hjm_cast : ((j + m : ℕ) : ℝ) = 2 * (m : ℝ) + (m : ℝ) := by
      push_cast [j]; ring
    rw [hjm_cast, hj_cast]
    linarith
  · -- `1 ≤ k < 2m`: use `KPlane.general_bound` (`m + k / 2 ≤ 2m - 1/2 ≤ 2m - ε`).
    have hk_lt_jm : k < k + m := by omega
    filter_upwards [KPlane.general_bound hk hk_lt_jm hK] with V hV
    refine hV.trans (ENNReal.ofReal_le_ofReal ?_)
    have hk_le : (k : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      have hnat : k + 1 ≤ 2 * m := by omega
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast
      linarith
    have hkm_cast : ((k + m : ℕ) : ℝ) = (k : ℝ) + (m : ℝ) := by push_cast; ring
    rw [hkm_cast]
    linarith

end CodimTwo
