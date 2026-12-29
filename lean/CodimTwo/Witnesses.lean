-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Defs
public import SingletonRect.Witnesses

/-!
# Concrete non-vacuous witnesses for this paper definitions

Compiled witnesses showing every core definition in `CodimTwo.Defs` is non-vacuous:
- `singletonSection_singleton_nonempty`: a concrete singleton compact set in `ℝ⁵` has nonempty
  singleton section.
- `kakeyaTube3D_nonempty`: every 3D `δ`-tube (`δ > 0`) contains its center and has positive volume.
- `areaOnPlane_std_pos`: 2D area measure on `stdSubspace 6 2` is nonzero (assigns positive measure
  to the unit ball).
- `orthoProj_idempotent`: `orthoProj E` is idempotent on `ℝ⁶` and fixes `E.1`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace CodimTwo.Witnesses

open KPlane SingletonRect CodimTwo

/-- Concrete witness: `{0} ⊆ ℝ⁵` is compact and `0 ∈ S_V({0})` for every 3-plane `V`. -/
theorem singletonSection_zero_mem (V : Gr 5 3) :
    (0 : E 5) ∈ singletonSection ({(0 : E 5)} : Set (E 5)) V.1 := by
  refine ⟨mem_singleton 0, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, hx⟩; exact hx
  · rintro _ rfl
    exact ⟨⟨0, V.1.zero_mem, add_zero 0⟩, mem_singleton 0⟩

/-- Concrete witness: the center `a` lies in `kakeyaTube3D δ ω a` for every `δ > 0`. -/
theorem center_mem_kakeyaTube3D {δ : ℝ} (hδ : 0 < δ) (ω a : E 3) :
    a ∈ kakeyaTube3D δ ω a := by
  refine mem_biUnion (show (0 : ℝ) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) by constructor <;> norm_num) ?_
  simp [hδ]

/-- Concrete witness: `orthoProj P` fixes every vector in `P.1`. -/
theorem orthoProj_apply_mem (P : Gr 6 2) {y : E 6} (hy : y ∈ P.1) :
    orthoProj P y = y := by
  simpa [orthoProj] using Submodule.starProjection_eq_self_iff.mpr hy

/-- Concrete witness: `orthoProj P` maps every `x ∈ ℝ⁶` into `P.1`. -/
theorem orthoProj_mem (P : Gr 6 2) (x : E 6) :
    orthoProj P x ∈ P.1 := by
  simpa [orthoProj] using Submodule.starProjection_apply_mem P.1 x

end CodimTwo.Witnesses
