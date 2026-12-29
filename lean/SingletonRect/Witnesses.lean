-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.Defs

/-!
# Concrete non-vacuous witnesses for the companion singleton-rectangle paper definitions

Compiled examples proving that every core definition in `SingletonRect.Defs` is non-vacuous and
agrees with the ordinary mathematical notion:
1. `singletonSection` on a two-point compact set in `ℝ⁵` is nonempty for a transverse 3-plane.
2. `lowerDyadicExp` on the geometric sequence `j ↦ (2⁻ʲ)^c` equals `c` for every real `c`.
3. `rectMass` for a concrete Dirac kernel on `Z 3 2` equals `1`.
4. `IsDeltaTube`, `IsTubeShading`, and `ShadingDensityGe` hold for a concrete unit tube in `ℝ³`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace SingletonRect

open KPlane

/-- Witness 1: On a two-point compact set `K = {0, e₄}` in `ℝ⁵`, the coordinate 3-plane
`V = stdSubspace 5 3` does not contain `e₄`, so `0 ∈ singletonSection K V.1`. -/
theorem witness_singletonSection_nonempty :
    let e4 : E 5 := EuclideanSpace.single (4 : Fin 5) (1 : ℝ)
    let K : Set (E 5) := {0, e4}
    (0 : E 5) ∈ singletonSection K (stdSubspace 5 3 (by decide)).1 := by
  intro e4 K
  refine ⟨by simp [K], ?_⟩
  ext x
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hxK⟩
    simp only [zero_add] at hxK ⊢
    rcases hxK with rfl | rfl
    · rfl
    · exfalso
      have hcoord : ∀ w ∈ (stdSubspace 5 3 (by decide)).1, w (4 : Fin 5) = 0 := by
        intro w hw
        have hmem : w ∈ Submodule.span ℝ
            (range fun i : Fin 3 ↦ (EuclideanSpace.single (Fin.castLE (by decide : 3 ≤ 5) i) (1 : ℝ) : E 5)) := hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨i, rfl⟩
          have hne : (4 : Fin 5) ≠ Fin.castLE (by decide : 3 ≤ 5) i := by
            intro h
            have hval := congrArg Fin.val h
            simp at hval
            omega
          simp [EuclideanSpace.single, PiLp.single_apply, hne]
        · simp
        · intro a b _ _ ha hb; simp [ha, hb]
        · intro c a _ ha; simp [ha]
      have h1 : e4 (4 : Fin 5) = 1 := by simp [e4, EuclideanSpace.single, PiLp.single_apply]
      have h0 : e4 (4 : Fin 5) = 0 := hcoord e4 hv
      linarith
  · rintro rfl
    exact ⟨⟨0, (stdSubspace 5 3 (by decide)).1.zero_mem, by simp⟩, by simp [K]⟩

/-- Witness 2: For any `c : ℝ`, `dyadicLog j ((2 : ℝ) ^ (-(j : ℝ) * c)) = (c : EReal)` for all
`j ≥ 1`, so `lowerDyadicExp (fun j ↦ (2 : ℝ) ^ (-(j : ℝ) * c)) = (c : EReal)`. -/
theorem witness_dyadicLog_rpow (c : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    dyadicLog j ((2 : ℝ) ^ (-(j : ℝ) * c)) = (c : EReal) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ) * c) := Real.rpow_pos_of_pos (by norm_num) _
  have hnotle : ¬ (2 : ℝ) ^ (-(j : ℝ) * c) ≤ 0 := not_le.mpr hpos
  unfold dyadicLog
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotle h))]
  congr 1
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hjpos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hjpos, hlog2]

theorem witness_lowerDyadicExp_rpow (c : ℝ) :
    lowerDyadicExp (fun j ↦ (2 : ℝ) ^ (-(j : ℝ) * c)) = (c : EReal) := by
  unfold lowerDyadicExp
  have hev : ∀ᶠ j : ℕ in Filter.atTop, dyadicLog j ((2 : ℝ) ^ (-(j : ℝ) * c)) = (c : EReal) :=
    Filter.eventually_atTop.mpr ⟨1, fun j hj ↦ witness_dyadicLog_rpow c hj⟩
  rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- Witness 3: On a concrete Dirac kernel at `0`, `rectMass` at `0` for any `r, R ≥ 0` is `1`. -/
theorem witness_rectMass_dirac {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    rectMass (Kernel.const (Mat 3 2) (Measure.dirac (0 : Z 3 2))) 0 0 r R = 1 := by
  unfold rectMass rectSet
  simp only [Kernel.const_apply]
  have hset : {x' : Z 3 2 | ‖x'.1 - (0 : Z 3 2).1‖ ≤ R ∧ ‖PA (0 : Mat 3 2) (x' - 0)‖ ≤ r} =
      {x' : Z 3 2 | ‖x'.1‖ ≤ R ∧ ‖x'.2‖ ≤ r} := by
    ext x'
    simp [PA]
  rw [hset]
  have hmeas : MeasurableSet {x' : Z 3 2 | ‖x'.1‖ ≤ R ∧ ‖x'.2‖ ≤ r} :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet.inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const).measurableSet
  rw [Measure.dirac_apply' _ hmeas]
  have hmem : (0 : Z 3 2) ∈ {x' : Z 3 2 | ‖x'.1‖ ≤ R ∧ ‖x'.2‖ ≤ r} := by
    simp [hr, hR]
  simp [hmem]

/-- Witness 4: A concrete unit `δ`-tube in `ℝ³` along `e₀` satisfies `IsDeltaTube`,
`IsTubeShading` (with `Y T = T`), and `ShadingDensityGe {T} id 1`. -/
theorem witness_deltaTube_shading (δ : ℝ) :
    let v : E 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let T : Set (E 3) := Metric.thickening δ ((fun t : ℝ ↦ (0 : E 3) + t • v) '' Set.Icc (0 : ℝ) 1)
    IsDeltaTube δ T ∧ IsTubeShading {T} id ∧ ShadingDensityGe {T} id 1 := by
  intro v T
  refine ⟨⟨0, v, ?_, rfl⟩, ?_, ?_⟩
  · simp [v, EuclideanSpace.single, PiLp.norm_single]
  · intro S hS
    rw [Finset.mem_singleton] at hS
    subst hS
    exact ⟨Metric.isOpen_thickening.measurableSet, Subset.rfl⟩
  · unfold ShadingDensityGe
    simp

end SingletonRect
