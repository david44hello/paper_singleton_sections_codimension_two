-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Theorem13
public import PaperLib.MeasureTheory.Geometric.AhlforsRegular

/-!
# Consequences of the main theorems

The `k`-plane visibility conjecture for compact sets of packing dimension at most `n - k + 2`, the
general bound `n - k/2`, and the minimum of the bounds of Theorems 1.2 and 1.3.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-- A compact subset of `ℝⁿ` has packing dimension at most `n`. -/
theorem packingDim_le_of_isCompact {n : ℕ} {K : Set (E n)} (hK : IsCompact K) :
    packingDim K ≤ n := by
  rw [packingDim_eq]
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E n)
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set e : E n := WithLp.toLp 2 fun _ ↦ R with he
  have hf : LipschitzWith (Real.toNNReal (2 * R)) (fun x : E n ↦ (2 * R) • x - e) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_sub_right, dist_smul₀, Real.norm_of_nonneg (by positivity),
      Real.coe_toNNReal _ (by positivity)]
  have hsub : K ⊆ (fun x : E n ↦ (2 * R) • x - e) ''
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
    intro y hy
    refine ⟨(2 * R)⁻¹ • (y + e), fun i ↦ ?_, ?_⟩
    · have h0 : ‖y‖ ≤ R := by
        have h := hR₀ hy
        rw [mem_closedBall_zero_iff] at h
        exact h.trans (le_max_left _ _)
      have h1 : |y i| ≤ R := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le y i).trans h0
      have h2 : ((2 * R)⁻¹ • (y + e)) i = (y i + R) / (2 * R) := by
        rw [PiLp.smul_apply, PiLp.add_apply, he, smul_eq_mul]
        change (2 * R)⁻¹ * (y i + R) = _
        ring
      rw [h2]
      have h3 := abs_le.mp h1
      constructor
      · exact div_nonneg (by linarith) (by positivity)
      · rw [div_le_one (by positivity)]
        linarith
    · change (2 * R) • ((2 * R)⁻¹ • (y + e)) - e = y
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, add_sub_cancel_right]
  calc Metric.packingDim K ≤ _ := Metric.packingDim_mono hsub
    _ ≤ _ := hf.packingDim_image_le _
    _ = n := packingDim_euclideanUnitCube n

/-- The `k`-plane visibility conjecture holds for every compact set of packing dimension at most
`n - k + 2`: for `1 ≤ k < n`, almost every singleton section set has Hausdorff dimension at most
`n - k + 1`. -/
theorem conjecture_of_packingDim_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {K : Set (E n)}
    (hK : IsCompact K) (hP : packingDim K ≤ ((n - k + 2 : ℕ) : ℝ≥0∞)) :
    ∀ᵐ V ∂grassmannian n k hkn.le,
      dimH (singletonSection K V.1) ≤ ((n - k + 1 : ℕ) : ℝ≥0∞) := by
  filter_upwards [theorem_1_2 hk hkn hK] with V hV
  refine hV.trans ?_
  calc (((n - k : ℕ) : ℝ≥0∞) + packingDim K) / 2
      ≤ (((n - k : ℕ) : ℝ≥0∞) + ((n - k + 2 : ℕ) : ℝ≥0∞)) / 2 := by gcongr
    _ = ((n - k + 1 : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_add, show n - k + (n - k + 2) = (n - k + 1) * 2 by ring, Nat.cast_mul,
          Nat.cast_ofNat]
        exact ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top

/-- The conjecture for `k = 2`: for `2 < n` and every compact set, almost every singleton section set
has Hausdorff dimension at most `n - 1`. -/
theorem conjecture_two {n : ℕ} (hn : 2 < n) {K : Set (E n)} (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian n 2 hn.le,
      dimH (singletonSection K V.1) ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
  have h := conjecture_of_packingDim_le (by norm_num) hn hK
    (by rw [Nat.sub_add_cancel hn.le]; exact packingDim_le_of_isCompact hK)
  rwa [show n - 2 + 1 = n - 1 by omega] at h

/-- The general bound: for `1 ≤ k < n` and every compact set, almost every singleton section set has
Hausdorff dimension at most `n - k/2`. -/
theorem general_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {K : Set (E n)} (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian n k hkn.le,
      dimH (singletonSection K V.1) ≤ ENNReal.ofReal ((n : ℝ) - k / 2) := by
  filter_upwards [theorem_1_2 hk hkn hK] with V hV
  refine hV.trans ?_
  have hP := packingDim_le_of_isCompact hK
  calc (((n - k : ℕ) : ℝ≥0∞) + packingDim K) / 2
      ≤ (((n - k : ℕ) : ℝ≥0∞) + (n : ℝ≥0∞)) / 2 := by gcongr
    _ = ENNReal.ofReal ((n : ℝ) - k / 2) := by
        have h : (n : ℝ) - k / 2 = (((n - k : ℕ) : ℝ) + n) / 2 := by
          rw [Nat.cast_sub hkn.le]
          ring
        rw [h, ENNReal.ofReal_div_of_pos two_pos,
          ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

/-- Theorems 1.2 and 1.3 together: for `3 ≤ k < n` there is `ε > 0`, depending only on `n` and `k`,
such that for every compact set the smaller one of the two bounds holds for almost every plane. -/
theorem combined_bound {n k : ℕ} (hk : 3 ≤ k) (hkn : k < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set (E n), IsCompact K →
      ∀ᵐ V ∂grassmannian n k hkn.le,
        dimH (singletonSection K V.1) ≤
          min (ENNReal.ofReal ((n : ℝ) - k / 2 - ε)) ((((n - k : ℕ) : ℝ≥0∞) + packingDim K) / 2) := by
  obtain ⟨ε, hε, h⟩ := theorem_1_3 hk hkn
  refine ⟨ε, hε, fun K hK ↦ ?_⟩
  filter_upwards [h K hK, theorem_1_2 (by omega) hkn hK] with V h1 h2
  exact le_min h1 h2

/-- The two bounds together for three-planes in `ℝ⁵`: the minimum of `3.492` and
`1 + dim_P K / 2`. -/
theorem combined_bound_five (K : Set (E 5)) (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian 5 3 (Nat.le_add_right 3 2),
      dimH (singletonSection K V.1) ≤ min (ENNReal.ofReal 3.492) (1 + packingDim K / 2) := by
  have h2 := theorem_1_2 (k := 3) (n := 5) (by norm_num) (by norm_num) hK
  filter_upwards [theorem_1_3_five K hK, h2] with V h1 h2
  refine le_min (h1.trans_eq (by norm_num)) (h2.trans_eq ?_)
  rw [ENNReal.add_div]
  congr 1
  rw [show 5 - 3 = 2 by norm_num, Nat.cast_ofNat]
  exact ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top

end KPlane
