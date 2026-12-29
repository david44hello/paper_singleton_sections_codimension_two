-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.SlabDefs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Matrix FourierTransform

namespace CodimTwo.Kakeya

open KPlane CodimTwo

/-!
# Part V Section 15.2: Localized transverse-band source square estimate `(kakang:source)`

Proves `kakang_transverse_source`, combining:
1. Localized transverse bin bound `(kakang:bin)` via smooth 2D band kernel decomposition,
   1D FTC Sobolev in the scalar coordinate, 4-column change of variables, and 5D Gaussian decay;
2. Full-source trace estimate (`Using the total source`) via 4-column 6D Gaussian energy and
   angular 1D Sobolev;
3. Bin-preserving low/high frequency estimate (`Keeping the bin`, `(kakang:alt)`) via
   `HasRescaledUnion277` (low frequencies) and 6D sheared Gaussian + `HasRescaledSlab398`
   (high frequencies);
4. Optimization and dyadic summation in `τ`.
-/

/-! ### Section 1: Public predicates, coordinates, and `O(2)` Haar parameterization -/

/-- Rescaled slab-excess tail bound at exponent `3.98` on `Z 4 2`. -/
def HasRescaledSlab398 (B K s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (x₀ : Z 4 2) (l : ℝ), 0 < l →
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall x₀ l)ᶜ = 0 →
        Frost σ s K →
        ∀ L h : ℝ, 1 ≤ L → 0 < h →
          ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
            ∫⁻ w in Metric.closedBall (0 : E 4) B,
              σ {x : Z 4 2 | ENNReal.ofReal (L * l ^ (s - 1) * h) <
                σ {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} ∂volume ∂volume ≤
          ENNReal.ofReal (C * (σ univ).toReal * L ^ (-(3.98 : ℝ)))

/-- Rescaled union-over-angles slab-excess bound at exponent `2.77` on `Z 4 2`. -/
def HasRescaledUnion277 (b K s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (x₀ : Z 4 2) (l : ℝ), 0 < l →
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall x₀ l)ᶜ = 0 →
        Frost σ s K →
        ∀ L h : ℝ, 1 ≤ L → 0 < h →
          ∫⁻ A in box 4 2 b,
            σ {x : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (L * l ^ (s - 1) * h) <
                σ {y : Z 4 2 | |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h}} ∂volume ≤
          ENNReal.ofReal (C * (σ univ).toReal * L ^ (-(2.77 : ℝ)))

/-- The bottom row of `rotMat Q A`, viewed as a `1 × 4` matrix. -/
def tailRow (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) : Mat 4 1 :=
  Matrix.of fun (i : Fin 1) (j : Fin 4) => rotMat (j := 1) Q A i.succ j

/-- The `2 × 4` matrix obtained by rotating `stack B w` back by `Q⁻¹`. -/
def backMat41 (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B : E 4) : Mat 4 2 :=
  rotMat (j := 1) Q⁻¹ (stack B w)

/-! #### Internal coordinate helpers -/

lemma ts_meas_comp_prodMk {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W]
    {g : Y × Z → W} {f₁ : X → Y} {f₂ : X → Z}
    (hg : Measurable g) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun x => g (f₁ x, f₂ x)) :=
  hg.comp (hf₁.prodMk hf₂)

lemma ts_cont_comp_prodMk {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]
    {g : Y × Z → W} {f₁ : X → Y} {f₂ : X → Z}
    (hg : Continuous g) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (fun x => g (f₁ x, f₂ x)) :=
  hg.comp (hf₁.prodMk hf₂)

/-- The single row of `w : Mat 4 1` viewed as a vector in `E 4`. -/
def wRow (w : Mat 4 1) : E 4 :=
  WithLp.toLp 2 (fun j : Fin 4 => w 0 j)

/-- Conversion of a vector in `E 4` back to a `1 × 4` matrix. -/
def rowMat (v : E 4) : Mat 4 1 :=
  Matrix.of fun (_ : Fin 1) (j : Fin 4) => v j

lemma wRow_rowMat (v : E 4) : wRow (rowMat v) = v := by
  ext j; rfl

lemma rowMat_wRow (w : Mat 4 1) : rowMat (wRow w) = w := by
  ext i j; fin_cases i; rfl

lemma continuous_wRow : Continuous wRow := by
  unfold wRow
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp ?_
  exact continuous_pi fun j => (continuous_apply j).comp (continuous_apply (0 : Fin 1))

lemma continuous_rowMat : Continuous rowMat := by
  unfold rowMat
  exact continuous_pi fun _ => continuous_pi fun j =>
    (continuous_apply j).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous

/-- Volume-preserving equivalence `Mat 4 1 ≃ᵐ E 4` via `wRow`. -/
lemma measurePreserving_wRow :
    MeasurePreserving wRow (volume : Measure (Mat 4 1)) (volume : Measure (E 4)) := by
  exact (PiLp.volume_preserving_toLp (Fin 4)).comp
    (volume_preserving_funUnique (Fin 1) (Fin 4 → ℝ))

/-- Scalar hyperplane projection `(rot Q z.2) 1 - ⟨wRow w, z.1⟩`. -/
def slabProj (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (z : Z 4 2) : ℝ :=
  (rot (j := 1) Q z.2) 1 - inner ℝ (wRow w) z.1

lemma toEuclideanLin_coord {k m : ℕ} (A : Mat k m) (u : E k) (i : Fin m) :
    (Matrix.toEuclideanLin A u) i = ∑ j : Fin k, A i j * u j := rfl

lemma continuous_rot_pair :
    Continuous (fun p : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 => rot (j := 1) p.1 p.2) := by
  have hval : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => (Q : Matrix (Fin 2) (Fin 2) ℝ)) :=
    continuous_subtypeVal
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  have hcoord : (fun p : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 =>
      (rot (j := 1) p.1 p.2) i) =
      fun p => ∑ l : Fin 2, (p.1 : Matrix (Fin 2) (Fin 2) ℝ) i l * p.2 l := by
    ext p; exact toEuclideanLin_coord (p.1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 i
  change Continuous (fun p : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 => (rot (j := 1) p.1 p.2) i)
  rw [hcoord]
  simp_rw [Fin.sum_univ_two]
  have hterm : ∀ l : Fin 2, Continuous (fun p : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 =>
      (p.1 : Matrix (Fin 2) (Fin 2) ℝ) i l * p.2 l) := fun l =>
    (((continuous_apply l).comp ((continuous_apply i).comp hval)).comp continuous_fst).mul
      (((continuous_apply l).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp continuous_snd)
  exact (hterm 0).add (hterm 1)

lemma continuous_slabProj :
    Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2 =>
      slabProj p.1.1 p.1.2 p.2) := by
  unfold slabProj
  have h1 : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2 =>
      (rot (j := 1) p.1.1 p.2.2) 1) :=
    ((continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
      (continuous_rot_pair.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))
  have h2 : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2 =>
      inner ℝ (wRow p.1.2) p.2.1) :=
    (continuous_wRow.comp (continuous_snd.comp continuous_fst)).inner
      (continuous_fst.comp continuous_snd)
  exact h1.sub h2

lemma orth_mul_inv_coe (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    (Q : Matrix (Fin 2) (Fin 2) ℝ) * ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel Q)

lemma rot_mul_cancel (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (v : E 2) :
    rot (j := 1) Q (rot (j := 1) Q⁻¹ v) = v := by
  have hmul := orth_mul_inv_coe Q
  ext i
  change ((Q : Matrix (Fin 2) (Fin 2) ℝ).mulVec
    (((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).mulVec v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

lemma rot_inv_mul_cancel (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (v : E 2) :
    rot (j := 1) Q⁻¹ (rot (j := 1) Q v) = v := by
  simpa using rot_mul_cancel Q⁻¹ v

lemma norm_rot (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (v : E 2) :
    ‖rot (j := 1) Q v‖ = ‖v‖ := by
  have hU : (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (Q : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    (Unitary.mem_iff.mp Q.2).1
  have hsq : ‖rot (j := 1) Q v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hdot : ∀ u : E 2, ∑ i : Fin 2, u i ^ 2 = dotProduct u.ofLp u.ofLp := by
      intro u; simp [dotProduct, sq]
    rw [hdot, hdot]
    change dotProduct ((Q : Matrix (Fin 2) (Fin 2) ℝ).mulVec v.ofLp)
        ((Q : Matrix (Fin 2) (Fin 2) ℝ).mulVec v.ofLp) = dotProduct v.ofLp v.ofLp
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]
  nlinarith [norm_nonneg (rot (j := 1) Q v), norm_nonneg v]

lemma inner_rot (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (u v : E 2) :
    inner ℝ (rot (j := 1) Q u) (rot (j := 1) Q v) = inner ℝ u v := by
  have h1 := norm_rot Q (u + v)
  have h2 := norm_rot Q u
  have h3 := norm_rot Q v
  have hadd : rot (j := 1) Q (u + v) = rot (j := 1) Q u + rot (j := 1) Q v := by
    simp [rot, map_add]
  rw [hadd] at h1
  have hsq : ‖rot (j := 1) Q u + rot (j := 1) Q v‖ ^ 2 = ‖u + v‖ ^ 2 := by rw [h1]
  rw [norm_add_sq_real, norm_add_sq_real, h2, h3] at hsq
  linarith

lemma inner_rot_inv_right (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (u v : E 2) :
    inner ℝ u (rot (j := 1) Q⁻¹ v) = inner ℝ (rot (j := 1) Q u) v := by
  rw [← inner_rot Q, rot_mul_cancel]

lemma rot_PA_backMat41 (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B : E 4)
    (z : Z 4 2) :
    rot (j := 1) Q (PA (backMat41 Q w B) z) =
      WithLp.toLp 2 ![(rot (j := 1) Q z.2) 0 - inner ℝ B z.1, slabProj Q w z] := by
  have hmul := orth_mul_inv_coe Q
  have hPA : rot (j := 1) Q (PA (backMat41 Q w B) z) =
      rot (j := 1) Q z.2 - Matrix.toEuclideanLin (stack B w) z.1 := by
    unfold PA backMat41 rot rotMat
    rw [map_sub]
    congr 1
    ext i
    change ((Q : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      ((((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        stack B w).mulVec z.1.ofLp)) i = ((stack B w).mulVec z.1.ofLp) i
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  rw [hPA]
  ext i
  fin_cases i
  · change (rot (j := 1) Q z.2) 0 - (Matrix.toEuclideanLin (stack B w) z.1) 0 =
        (rot (j := 1) Q z.2) 0 - inner ℝ B z.1
    congr 1
    rw [toEuclideanLin_coord, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [stack, dotProduct, star_trivial, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · change (rot (j := 1) Q z.2) 1 - (Matrix.toEuclideanLin (stack B w) z.1) 1 = slabProj Q w z
    unfold slabProj
    congr 1
    rw [toEuclideanLin_coord, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [stack, wRow, dotProduct, star_trivial, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma slabProj_tailRow (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (z : Z 4 2) :
    slabProj Q (tailRow Q A) z = (rot (j := 1) Q (PA A z)) 1 := by
  unfold slabProj tailRow wRow PA rot rotMat
  have hlin : (Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ)
      (z.2 - Matrix.toEuclideanLin A z.1)) 1 =
      (Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ) z.2) 1 -
      (Matrix.toEuclideanLin ((Q : Matrix (Fin 2) (Fin 2) ℝ) * A) z.1) 1 := by
    rw [map_sub]
    change (Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ) z.2) 1 -
        ((Q : Matrix (Fin 2) (Fin 2) ℝ).mulVec (A.mulVec z.1.ofLp)) 1 =
      (Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ) z.2) 1 -
        (((Q : Matrix (Fin 2) (Fin 2) ℝ) * A).mulVec z.1.ofLp) 1
    rw [Matrix.mulVec_mulVec]
  rw [hlin]
  congr 1
  rw [toEuclideanLin_coord, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

lemma norm_wRow_le_of_mem_box {b : ℝ} (hb : 0 ≤ b) {w : Mat 4 1}
    (hw : w ∈ box 4 1 (2 * b)) : ‖wRow w‖ ≤ 4 * b := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  have hsum : ∑ j : Fin 4, ‖(wRow w) j‖ ^ 2 ≤ ∑ _j : Fin 4, (2 * b) ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hj : |w 0 j| ≤ 2 * b := hw 0 j
    change (w 0 j) ^ 2 ≤ (2 * b) ^ 2
    nlinarith [abs_nonneg (w 0 j), sq_abs (w 0 j)]
  calc ∑ j : Fin 4, ‖(wRow w) j‖ ^ 2 ≤ ∑ _j : Fin 4, (2 * b) ^ 2 := hsum
    _ = 4 * (2 * b) ^ 2 := by simp
    _ = (4 * b) ^ 2 := by ring

lemma tailRow_mem_box (Q : Matrix.orthogonalGroup (Fin 2) ℝ) {b : ℝ} (_hb : 0 ≤ b)
    {A : Mat 4 2} (hA : A ∈ box 4 2 b) : tailRow Q A ∈ box 4 1 (2 * b) := by
  intro i j
  fin_cases i
  have hQ : (Q : Matrix (Fin 2) (Fin 2) ℝ) * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 :=
    (Unitary.mem_iff.mp Q.2).2
  have hrow1 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 = 1 := by
    have h11 := congrFun (congrFun hQ 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h11
  have hval : tailRow Q A 0 j =
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * A 0 j + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * A 1 j := by
    simp [tailRow, rotMat, Matrix.mul_apply, Fin.sum_univ_two]
  change |tailRow Q A 0 j| ≤ 2 * b
  rw [hval]
  have hq0 : |(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
    nlinarith [sq_nonneg ((Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1)]
  have hq1 : |(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
    nlinarith [sq_nonneg ((Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
  have ha0 : |A 0 j| ≤ b := hA 0 j
  have ha1 : |A 1 j| ≤ b := hA 1 j
  calc |(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * A 0 j + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * A 1 j|
      ≤ |(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * A 0 j| + |(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * A 1 j| :=
        abs_add_le _ _
    _ = |(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0| * |A 0 j| +
          |(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1| * |A 1 j| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * b + 1 * b := by gcongr
    _ = 2 * b := by ring

/-! #### Explicit polar parameterization of `O(2)` and `haarO 2` -/

/-- Standard `2 × 2` orthogonal matrices `R(φ)` (`ε = false`) and `R(φ) · diag(1, -1)` (`ε = true`). -/
def rot2LMat (ε : Bool) (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ε then Matrix.of ![![Real.cos φ, Real.sin φ], ![Real.sin φ, -Real.cos φ]]
  else Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]]

lemma rot2LMat_mem_O2 (ε : Bool) (φ : ℝ) :
    rot2LMat ε φ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  cases ε <;> fin_cases i <;> fin_cases j <;> simp [rot2LMat]
  all_goals nlinarith [Real.sin_sq_add_cos_sq φ]

def rot2L (ε : Bool) (φ : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨rot2LMat ε φ, rot2LMat_mem_O2 ε φ⟩

/-- Swap matrix `![![0, 1], ![1, 0]] ∈ O(2)`. -/
def swapO2Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

def swapO2 : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨swapO2Mat, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [swapO2Mat]⟩

/-- Orthogonal matrix `rot2 ε φ = swapO2 * (rot2L ε φ)⁻¹`, whose row `1` is `unitDir2 φ`. -/
def rot2 (ε : Bool) (φ : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  swapO2 * (rot2L ε φ)⁻¹

lemma continuous_rot2L :
    Continuous (fun p : Bool × ℝ => rot2L p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous (fun φ : ℝ => rot2LMat true φ i j) := by
    fin_cases i <;> fin_cases j <;> simp [rot2LMat] <;> fun_prop
  have h0 : Continuous (fun φ : ℝ => rot2LMat false φ i j) := by
    fin_cases i <;> fin_cases j <;> simp [rot2LMat] <;> fun_prop
  rw [continuous_iff_continuousAt]
  intro ⟨b, φ⟩
  have hopen : IsOpen ({b} ×ˢ (univ : Set ℝ)) := (isOpen_discrete _).prod isOpen_univ
  have hmem : (b, φ) ∈ {b} ×ˢ (univ : Set ℝ) := ⟨rfl, trivial⟩
  cases b
  · exact (h0.comp continuous_snd).continuousAt.congr
      (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp => by
        have : p.1 = false := hp.1
        simp [this])
  · exact (h1.comp continuous_snd).continuousAt.congr
      (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp => by
        have : p.1 = true := hp.1
        simp [this])

lemma continuous_rot2 : Continuous (fun p : Bool × ℝ => rot2 p.1 p.2) :=
  continuous_const.mul continuous_rot2L.inv

lemma rot2_row1 (ε : Bool) (φ : ℝ) :
    (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = Real.cos φ ∧
    (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = Real.sin φ := by
  have hinv : (((rot2L ε φ)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (rot2LMat ε φ)ᵀ := rfl
  constructor
  · change (swapO2Mat * (((rot2L ε φ)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = Real.cos φ
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]
    cases ε <;> simp [swapO2Mat, rot2LMat]
  · change (swapO2Mat * (((rot2L ε φ)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 = Real.sin φ
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]
    cases ε <;> simp [swapO2Mat, rot2LMat]

lemma rot_rot2_one (ε : Bool) (φ : ℝ) (v : E 2) :
    (rot (j := 1) (rot2 ε φ) v) 1 = inner ℝ (unitDir2 φ) v := by
  obtain ⟨h0, h1⟩ := rot2_row1 ε φ
  rw [rot, toEuclideanLin_coord, Fin.sum_univ_two, h0, h1,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [unitDir2, dotProduct, Fin.sum_univ_two]
  ring

lemma slabProj_rot2 (ε : Bool) (φ : ℝ) (w : Mat 4 1) (z : Z 4 2) :
    slabProj (rot2 ε φ) w z = slabDot φ (wRow w) z := by
  unfold slabProj slabDot
  rw [rot_rot2_one]

private lemma rot2L_mul_left_rot (θ : ℝ) (ε : Bool) (φ : ℝ) :
    rot2L false θ * rot2L ε φ = rot2L ε (θ + φ) := by
  apply Subtype.ext
  ext i j
  change (rot2LMat false θ * rot2LMat ε φ) i j = rot2LMat ε (θ + φ) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  cases ε <;> fin_cases i <;> fin_cases j <;>
    simp [rot2LMat, Real.cos_add, Real.sin_add] <;> ring

private def diagReflO2 : Matrix.orthogonalGroup (Fin 2) ℝ :=
  rot2L true 0

private lemma rot2L_mul_left_refl (ε : Bool) (φ : ℝ) :
    diagReflO2 * rot2L ε φ = rot2L (!ε) (-φ) := by
  apply Subtype.ext
  ext i j
  change (rot2LMat true 0 * rot2LMat ε φ) i j = rot2LMat (!ε) (-φ) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  cases ε <;> fin_cases i <;> fin_cases j <;> simp [rot2LMat]

private lemma rot2L_surj (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    ∃ (ε : Bool) (φ : ℝ), rot2L ε φ = Q := by
  have hQ : (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (Q : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    (Unitary.mem_iff.mp Q.2).1
  have h00 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hQ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
  have h11 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hQ 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
  have h01 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by
    have h := congrFun (congrFun hQ 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  -- Write col 0 as (cos φ, sin φ) via complex arg
  set z : ℂ := ⟨(Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0) = 1
    have : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
      nlinarith [h00]
    rw [this, Real.sqrt_one]
  set φ : ℝ := z.arg
  have hcos : Real.cos φ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
    have h := Complex.cos_arg (show z ≠ 0 by intro hz; rw [hz, norm_zero] at hznorm; norm_num at hznorm)
    rw [hznorm, div_one] at h; exact h
  have hsin : Real.sin φ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
    have h := Complex.sin_arg z
    rw [hznorm, div_one] at h; exact h
  -- Second column is orthogonal unit vector: either (-sin φ, cos φ) or (sin φ, -cos φ)
  set c := (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set d := (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet_sq : (Real.cos φ * d - Real.sin φ * c) ^ 2 = 1 := by
    have h1 : Real.cos φ * c + Real.sin φ * d = 0 := by rw [hcos, hsin]; exact h01
    have h2 : c ^ 2 + d ^ 2 = 1 := h11
    nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.cos φ * c + Real.sin φ * d)]
  have hdet : Real.cos φ * d - Real.sin φ * c = 1 ∨ Real.cos φ * d - Real.sin φ * c = -1 :=
    sq_eq_one_iff.mp hdet_sq
  rcases hdet with hpos | hneg
  · refine ⟨false, φ, Subtype.ext ?_⟩
    have h1 : Real.cos φ * c + Real.sin φ * d = 0 := by rw [hcos, hsin]; exact h01
    have hc : c = -Real.sin φ := by
      have ha : Real.cos φ * (Real.cos φ * c + Real.sin φ * d) = 0 := by rw [h1, mul_zero]
      have hb : Real.sin φ * (Real.cos φ * d - Real.sin φ * c) = Real.sin φ := by rw [hpos, mul_one]
      have hsc := Real.sin_sq_add_cos_sq φ
      nlinarith
    have hd : d = Real.cos φ := by
      have ha : Real.sin φ * (Real.cos φ * c + Real.sin φ * d) = 0 := by rw [h1, mul_zero]
      have hb : Real.cos φ * (Real.cos φ * d - Real.sin φ * c) = Real.cos φ := by rw [hpos, mul_one]
      have hsc := Real.sin_sq_add_cos_sq φ
      nlinarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot2L, rot2LMat, hcos, hsin, hc, hd, c, d]
  · refine ⟨true, φ, Subtype.ext ?_⟩
    have h1 : Real.cos φ * c + Real.sin φ * d = 0 := by rw [hcos, hsin]; exact h01
    have hc : c = Real.sin φ := by
      have ha : Real.cos φ * (Real.cos φ * c + Real.sin φ * d) = 0 := by rw [h1, mul_zero]
      have hb : Real.sin φ * (Real.cos φ * d - Real.sin φ * c) = -Real.sin φ := by rw [hneg]; ring
      have hsc := Real.sin_sq_add_cos_sq φ
      nlinarith
    have hd : d = -Real.cos φ := by
      have ha : Real.sin φ * (Real.cos φ * c + Real.sin φ * d) = 0 := by rw [h1, mul_zero]
      have hb : Real.cos φ * (Real.cos φ * d - Real.sin φ * c) = -Real.cos φ := by rw [hneg]; ring
      have hsc := Real.sin_sq_add_cos_sq φ
      nlinarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot2L, rot2LMat, hcos, hsin, hc, hd, c, d]

lemma rot2_surj (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    ∃ (ε : Bool) (φ : ℝ), φ ∈ Set.Ico 0 (2 * Real.pi) ∧ rot2 ε φ = Q := by
  obtain ⟨ε, φ₀, hφ₀⟩ := rot2L_surj (Q⁻¹ * swapO2)
  have hT : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊φ₀ / (2 * Real.pi)⌋
  set φ : ℝ := φ₀ - k * (2 * Real.pi)
  have hmem : φ ∈ Set.Ico 0 (2 * Real.pi) := by
    constructor
    · have hk : (k : ℝ) ≤ φ₀ / (2 * Real.pi) := Int.floor_le _
      have := mul_le_mul_of_nonneg_right hk hT.le
      rw [div_mul_cancel₀ _ hT.ne'] at this
      linarith
    · have hk : φ₀ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have := mul_lt_mul_of_pos_right hk hT
      rw [div_mul_cancel₀ _ hT.ne'] at this
      linarith
  have hper : rot2L ε φ = rot2L ε φ₀ := by
    apply Subtype.ext
    have hcos : Real.cos φ = Real.cos φ₀ := by
      have : φ₀ = φ + k * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi]
    have hsin : Real.sin φ = Real.sin φ₀ := by
      have : φ₀ = φ + k * (2 * Real.pi) := by ring
      rw [this, Real.sin_add_int_mul_two_pi]
    ext i j; cases ε <;> fin_cases i <;> fin_cases j <;> simp [rot2L, rot2LMat, hcos, hsin]
  refine ⟨ε, φ, hmem, ?_⟩
  have hsw : swapO2 * swapO2 = 1 := by
    apply Subtype.ext; ext i j
    change (swapO2Mat * swapO2Mat) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [swapO2Mat]
  have hsw_inv : swapO2⁻¹ = swapO2 := inv_eq_of_mul_eq_one_right hsw
  calc rot2 ε φ = swapO2 * (rot2L ε φ)⁻¹ := rfl
    _ = swapO2 * (Q⁻¹ * swapO2)⁻¹ := by rw [hper, hφ₀]
    _ = swapO2 * (swapO2⁻¹ * Q) := by rw [mul_inv_rev, inv_inv]
    _ = (swapO2 * swapO2) * Q := by rw [hsw_inv, mul_assoc]
    _ = Q := by rw [hsw, one_mul]

/-- The uniform measure on `Bool × [0, 2π)` normalized to a probability measure. -/
def unifAngle : Measure (Bool × ℝ) :=
  (Measure.count : Measure Bool).prod
    (ENNReal.ofReal (4 * Real.pi)⁻¹ • (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))))

private lemma unifAngle_univ : unifAngle univ = 1 := by
  unfold unifAngle
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  have hcount : (Measure.count : Measure Bool) univ = 2 := by
    rw [Measure.count_univ]; norm_num
  have hvol : (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  rw [hcount, smul_apply, hvol, smul_eq_mul, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have h1 : (2 : ℝ) * ((4 * Real.pi)⁻¹ * (2 * Real.pi)) = 1 := by field_simp; ring
  rw [h1, ENNReal.ofReal_one]

/-- Periodic translation invariance of `volume.restrict (Ico 0 (2π))` for `2π`-periodic functions. -/
private lemma lintegral_Ico_two_pi_add (θ : ℝ) (f : ℝ → ℝ≥0∞) (_hf : Measurable f)
    (hper : ∀ φ, f (φ + 2 * Real.pi) = f φ) :
    ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (θ + φ) ∂volume =
      ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f φ ∂volume := by
  have hT : 0 < 2 * Real.pi := by positivity
  have hper_z : ∀ (k : ℤ) (φ : ℝ), f (φ + k * (2 * Real.pi)) = f φ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro φ; simp
    | succ n ih =>
      intro φ
      have h1 : φ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (φ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, hper, ih]
    | pred n ih =>
      intro φ
      have h1 : (φ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          φ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hper, h1, ih]
  set k : ℤ := ⌊θ / (2 * Real.pi)⌋
  set θ₀ : ℝ := θ - k * (2 * Real.pi)
  have hθ₀_nn : 0 ≤ θ₀ := by
    have hk := Int.floor_le (θ / (2 * Real.pi))
    have := mul_le_mul_of_nonneg_right hk hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
  have hθ₀_lt : θ₀ < 2 * Real.pi := by
    have hk := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have := mul_lt_mul_of_pos_right hk hT
    rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
  have hshift : ∀ φ, f (θ + φ) = f (θ₀ + φ) := fun φ => by
    have : θ + φ = (θ₀ + φ) + k * (2 * Real.pi) := by ring
    rw [this, hper_z]
  simp_rw [hshift]
  set c : ℝ := 2 * Real.pi - θ₀
  have hc_nn : 0 ≤ c := by linarith
  have hc_le : c ≤ 2 * Real.pi := by linarith
  have hunion : Set.Ico 0 (2 * Real.pi) = Set.Ico 0 c ∪ Set.Ico c (2 * Real.pi) :=
    (Set.Ico_union_Ico_eq_Ico hc_nn hc_le).symm
  have hdisj : Disjoint (Set.Ico 0 c) (Set.Ico c (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
  rw [hunion, lintegral_union measurableSet_Ico hdisj]
  have h1 : ∫⁻ φ in Set.Ico 0 c, f (θ₀ + φ) ∂volume = ∫⁻ u in Set.Ico θ₀ (2 * Real.pi), f u ∂volume := by
    have := lintegral_add_left_eq_self (μ := volume) (fun u => (Set.Ico θ₀ (2 * Real.pi)).indicator f u) θ₀
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico, ← this]
    refine lintegral_congr fun φ => ?_
    by_cases hφ : φ ∈ Set.Ico 0 c
    · have hmem : θ₀ + φ ∈ Set.Ico θ₀ (2 * Real.pi) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      rw [Set.indicator_of_mem hφ, Set.indicator_of_mem hmem]
    · have hmem : θ₀ + φ ∉ Set.Ico θ₀ (2 * Real.pi) := fun h => hφ ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem hmem]
  have h2 : ∫⁻ φ in Set.Ico c (2 * Real.pi), f (θ₀ + φ) ∂volume = ∫⁻ u in Set.Ico 0 θ₀, f u ∂volume := by
    have h2' : ∀ φ, f (θ₀ + φ) = f (-c + φ) := fun φ => by
      have : θ₀ + φ = (-c + φ) + 2 * Real.pi := by simp [c]; ring
      rw [this, hper]
    simp_rw [h2']
    have := lintegral_add_left_eq_self (μ := volume) (fun u => (Set.Ico 0 θ₀).indicator f u) (-c)
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico, ← this]
    refine lintegral_congr fun φ => ?_
    by_cases hφ : φ ∈ Set.Ico c (2 * Real.pi)
    · have hmem : -c + φ ∈ Set.Ico 0 θ₀ := ⟨by linarith [hφ.1], by simp [c]; linarith [hφ.2]⟩
      rw [Set.indicator_of_mem hφ, Set.indicator_of_mem hmem]
    · have hmem : -c + φ ∉ Set.Ico 0 θ₀ := fun h => hφ ⟨by linarith [h.1], by simp [c] at h; linarith [h.2]⟩
      rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem hmem]
  have hdisj2 : Disjoint (Set.Ico 0 θ₀) (Set.Ico θ₀ (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
  rw [h1, h2, add_comm, ← lintegral_union measurableSet_Ico hdisj2,
    Set.Ico_union_Ico_eq_Ico hθ₀_nn hθ₀_lt.le, hunion]

/-- Reflection invariance of `volume.restrict (Ico 0 (2π))` for `2π`-periodic functions. -/
private lemma lintegral_Ico_two_pi_neg (f : ℝ → ℝ≥0∞) (_hf : Measurable f)
    (hper : ∀ φ, f (φ + 2 * Real.pi) = f φ) :
    ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (-φ) ∂volume =
      ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f φ ∂volume := by
  have hshift : ∀ φ, f (-φ) = f (2 * Real.pi - φ) := fun φ => by
    have : 2 * Real.pi - φ = (-φ) + 2 * Real.pi := by ring
    rw [this, hper]
  simp_rw [hshift]
  have hsub := lintegral_sub_left_eq_self (μ := volume) (fun u => (Set.Ioc 0 (2 * Real.pi)).indicator f u) (2 * Real.pi)
  have hIoc_eq : ∫⁻ u in Set.Ioc 0 (2 * Real.pi), f u ∂volume =
      ∫⁻ u in Set.Ico 0 (2 * Real.pi), f u ∂volume := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  rw [← hIoc_eq, ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ioc, ← hsub]
  refine lintegral_congr fun φ => ?_
  by_cases hφ : φ ∈ Set.Ico 0 (2 * Real.pi)
  · have hmem : 2 * Real.pi - φ ∈ Set.Ioc 0 (2 * Real.pi) := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    rw [Set.indicator_of_mem hφ, Set.indicator_of_mem hmem]
  · have hmem : 2 * Real.pi - φ ∉ Set.Ioc 0 (2 * Real.pi) := fun h =>
      hφ ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem hmem]

/-- `haarO 2` is the pushforward of `unifAngle` under `rot2L`. -/
private lemma map_rot2L_unifAngle_eq_haarO :
    unifAngle.map (fun p : Bool × ℝ => rot2L p.1 p.2) = haarO 2 := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    (⟨rfl⟩ : Topology.IsInducing
      (Subtype.val : Matrix.orthogonalGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).secondCountableTopology
  set ν : Measure (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    unifAngle.map (fun p : Bool × ℝ => rot2L p.1 p.2)
  have hmeas : Measurable (fun p : Bool × ℝ => rot2L p.1 p.2) := continuous_rot2L.measurable
  have : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, unifAngle_univ]⟩
  have h_rot_inv : ∀ θ : ℝ, ν.map (rot2L false θ * ·) = ν := fun θ => by
    ext s hs
    have hcontL : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => rot2L false θ * Q) :=
      continuous_const.mul continuous_id
    rw [Measure.map_apply hcontL.measurable hs]
    dsimp only [ν]
    rw [Measure.map_apply hmeas (hcontL.measurable hs), Measure.map_apply hmeas hs]
    have hlin : ∀ t : Set (Bool × ℝ), MeasurableSet t →
        unifAngle t = ENNReal.ofReal (4 * Real.pi)⁻¹ *
          ((∫⁻ φ in Set.Ico 0 (2 * Real.pi), t.indicator 1 (false, φ) ∂volume) +
           (∫⁻ φ in Set.Ico 0 (2 * Real.pi), t.indicator 1 (true, φ) ∂volume)) := by
      intro t ht
      rw [← lintegral_indicator_one ht]
      unfold unifAngle
      rw [lintegral_prod _ (measurable_one.indicator ht).aemeasurable]
      rw [lintegral_count]
      simp only [tsum_bool, lintegral_smul_measure, smul_eq_mul]
      rw [← mul_add, add_comm]
    have hs1 : MeasurableSet ((fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' ((rot2L false θ * ·) ⁻¹' s)) :=
      hmeas (hcontL.measurable hs)
    have hs2 : MeasurableSet ((fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' s) := hmeas hs
    rw [hlin _ hs1, hlin _ hs2]
    congr 1
    have heq_branch : ∀ ε : Bool,
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi),
          ((fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' ((rot2L false θ * ·) ⁻¹' s)).indicator 1 (ε, φ) ∂volume =
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi),
          ((fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' s).indicator 1 (ε, φ) ∂volume := by
      intro ε
      let f : ℝ → ℝ≥0∞ := fun φ => s.indicator 1 (rot2L ε φ)
      have hf_meas : Measurable f :=
        (measurable_one.indicator hs).comp (continuous_rot2L.measurable.comp (measurable_const.prodMk measurable_id))
      have hf_per : ∀ φ, f (φ + 2 * Real.pi) = f φ := fun φ => by
        dsimp only [f]
        have hper : rot2L ε (φ + 2 * Real.pi) = rot2L ε φ := by
          apply Subtype.ext; ext i j; cases ε <;> fin_cases i <;> fin_cases j <;>
            simp [rot2L, rot2LMat, Real.cos_add_two_pi, Real.sin_add_two_pi]
        rw [hper]
      have hL : ∀ φ, ((fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' ((rot2L false θ * ·) ⁻¹' s)).indicator 1 (ε, φ) =
          f (θ + φ) := fun φ => by
        dsimp only [f]
        rw [← rot2L_mul_left_rot θ ε φ]
        by_cases h : rot2L false θ * rot2L ε φ ∈ s
        · rw [Set.indicator_of_mem (show (ε, φ) ∈ _ from h), Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem (show (ε, φ) ∉ _ from h), Set.indicator_of_notMem h]
      have hR : ∀ φ, ((fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' s).indicator 1 (ε, φ) = f φ := fun φ => by
        dsimp only [f]
        by_cases h : rot2L ε φ ∈ s
        · rw [Set.indicator_of_mem (show (ε, φ) ∈ _ from h), Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem (show (ε, φ) ∉ _ from h), Set.indicator_of_notMem h]
      simp_rw [hL, hR]
      exact lintegral_Ico_two_pi_add θ f hf_meas hf_per
    rw [heq_branch false, heq_branch true]
  have h_refl_inv : ν.map (diagReflO2 * ·) = ν := by
    ext s hs
    have hcontL : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => diagReflO2 * Q) :=
      continuous_const.mul continuous_id
    rw [Measure.map_apply hcontL.measurable hs]
    dsimp only [ν]
    rw [Measure.map_apply hmeas (hcontL.measurable hs), Measure.map_apply hmeas hs]
    have hlin : ∀ t : Set (Bool × ℝ), MeasurableSet t →
        unifAngle t = ENNReal.ofReal (4 * Real.pi)⁻¹ *
          ((∫⁻ φ in Set.Ico 0 (2 * Real.pi), t.indicator 1 (false, φ) ∂volume) +
           (∫⁻ φ in Set.Ico 0 (2 * Real.pi), t.indicator 1 (true, φ) ∂volume)) := by
      intro t ht
      rw [← lintegral_indicator_one ht]
      unfold unifAngle
      rw [lintegral_prod _ (measurable_one.indicator ht).aemeasurable, lintegral_count]
      simp only [tsum_bool, lintegral_smul_measure, smul_eq_mul]
      rw [← mul_add, add_comm]
    rw [hlin _ (hmeas (hcontL.measurable hs)), hlin _ (hmeas hs)]
    congr 1
    have hswap : ∀ ε : Bool,
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi),
          ((fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' ((diagReflO2 * ·) ⁻¹' s)).indicator 1 (ε, φ) ∂volume =
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi),
          ((fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' s).indicator 1 (!ε, φ) ∂volume := by
      intro ε
      let f : ℝ → ℝ≥0∞ := fun φ => s.indicator 1 (rot2L (!ε) φ)
      have hf_meas : Measurable f :=
        (measurable_one.indicator hs).comp (continuous_rot2L.measurable.comp (measurable_const.prodMk measurable_id))
      have hf_per : ∀ φ, f (φ + 2 * Real.pi) = f φ := fun φ => by
        dsimp only [f]
        have hper : rot2L (!ε) (φ + 2 * Real.pi) = rot2L (!ε) φ := by
          apply Subtype.ext; ext i j; cases ε <;> fin_cases i <;> fin_cases j <;>
            simp [rot2L, rot2LMat, Real.cos_add_two_pi, Real.sin_add_two_pi]
        rw [hper]
      have hL : ∀ φ, ((fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' ((diagReflO2 * ·) ⁻¹' s)).indicator 1 (ε, φ) =
          f (-φ) := fun φ => by
        dsimp only [f]
        rw [← rot2L_mul_left_refl ε φ]
        by_cases h : diagReflO2 * rot2L ε φ ∈ s
        · rw [Set.indicator_of_mem (show (ε, φ) ∈ _ from h), Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem (show (ε, φ) ∉ _ from h), Set.indicator_of_notMem h]
      have hR : ∀ φ, ((fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' s).indicator 1 (!ε, φ) = f φ := fun φ => by
        dsimp only [f]
        by_cases h : rot2L (!ε) φ ∈ s
        · rw [Set.indicator_of_mem (show (!ε, φ) ∈ _ from h), Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem (show (!ε, φ) ∉ _ from h), Set.indicator_of_notMem h]
      simp_rw [hL, hR]
      exact lintegral_Ico_two_pi_neg f hf_meas hf_per
    rw [hswap false, hswap true]
    simp [add_comm]
  have : Measure.IsMulLeftInvariant ν := ⟨fun g => by
    obtain ⟨δ, θ, rfl⟩ := rot2L_surj g
    cases δ
    · exact h_rot_inv θ
    · have hdecomp : rot2L true θ = rot2L false θ * diagReflO2 := by
        simpa [diagReflO2] using (rot2L_mul_left_rot θ true 0).symm
      rw [hdecomp]
      have hcomp : (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => (rot2L false θ * diagReflO2) * Q) =
          (fun Q => rot2L false θ * Q) ∘ (fun Q => diagReflO2 * Q) := by
        funext Q; simp [mul_assoc]
      have hm1 : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => rot2L false θ * Q) :=
        (continuous_const.mul continuous_id).measurable
      have hm2 : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => diagReflO2 * Q) :=
        (continuous_const.mul continuous_id).measurable
      rw [hcomp, ← Measure.map_map hm1 hm2, h_refl_inv, h_rot_inv θ]⟩
  have : Measure.IsOpenPosMeasure ν := ⟨fun U hU hne => by
    dsimp only [ν]
    rw [Measure.map_apply hmeas hU.measurableSet]
    rcases hne with ⟨Q, hQ⟩
    obtain ⟨ε, φ₀, hφ₀⟩ := rot2L_surj Q
    have hT : 0 < 2 * Real.pi := by positivity
    set k : ℤ := ⌊φ₀ / (2 * Real.pi)⌋
    set φ : ℝ := φ₀ - k * (2 * Real.pi)
    have hper : rot2L ε φ = rot2L ε φ₀ := by
      apply Subtype.ext
      have hcos : Real.cos φ = Real.cos φ₀ := by
        have : φ₀ = φ + k * (2 * Real.pi) := by ring
        rw [this, Real.cos_add_int_mul_two_pi]
      have hsin : Real.sin φ = Real.sin φ₀ := by
        have : φ₀ = φ + k * (2 * Real.pi) := by ring
        rw [this, Real.sin_add_int_mul_two_pi]
      ext i j; cases ε <;> fin_cases i <;> fin_cases j <;> simp [rot2L, rot2LMat, hcos, hsin]
    have hopen_pre : IsOpen ((fun t : ℝ => rot2L ε t) ⁻¹' U) :=
      hU.preimage (continuous_rot2L.comp (continuous_const.prodMk continuous_id))
    have hφ_in : φ ∈ (fun t : ℝ => rot2L ε t) ⁻¹' U := by
      show rot2L ε φ ∈ U; rw [hper, hφ₀]; exact hQ
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pre φ hφ_in
    have hφ_nn : 0 ≤ φ := by
      have hk := Int.floor_le (φ₀ / (2 * Real.pi))
      have := mul_le_mul_of_nonneg_right hk hT.le
      rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
    have hφ_lt : φ < 2 * Real.pi := by
      have hk := Int.lt_floor_add_one (φ₀ / (2 * Real.pi))
      have := mul_lt_mul_of_pos_right hk hT
      rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
    set δ : ℝ := min (r / 2) ((2 * Real.pi - φ) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hsub : ({ε} : Set Bool) ×ˢ Set.Ioo φ (φ + δ) ⊆
        (fun p : Bool × ℝ => rot2L p.1 p.2) ⁻¹' U := by
      rintro ⟨b, t⟩ ⟨hb, ht1, ht2⟩
      rw [Set.mem_singleton_iff] at hb; subst hb
      exact hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (r / 2) ((2 * Real.pi - φ) / 2)])
    have hpos : 0 < unifAngle (({ε} : Set Bool) ×ˢ Set.Ioo φ (φ + δ)) := by
      unfold unifAngle
      rw [Measure.prod_prod, Measure.count_singleton ε, smul_apply, smul_eq_mul, one_mul]
      have hIoo_sub : Set.Ioo φ (φ + δ) ⊆ Set.Ico 0 (2 * Real.pi) := fun t ⟨ht1, ht2⟩ =>
        ⟨by linarith, by linarith [min_le_right (r / 2) ((2 * Real.pi - φ) / 2)]⟩
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
      have h1 : ENNReal.ofReal (4 * Real.pi)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have h2 : ENNReal.ofReal (φ + δ - φ) ≠ 0 := by
        rw [add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      exact pos_iff_ne_zero.mpr (mul_ne_zero h1 h2)
    exact (hpos.trans_le (measure_mono hsub)).ne'⟩
  have : Measure.IsHaarMeasure ν := {}
  have huniq := Measure.haarMeasure_unique (μ := ν)
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ))
  have htop : ν (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top]; exact measure_univ
  rw [htop, one_smul] at huniq
  exact huniq

private lemma haarO_two_map_inv :
    (haarO 2).map (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q⁻¹) = haarO 2 := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    (⟨rfl⟩ : Topology.IsInducing
      (Subtype.val : Matrix.orthogonalGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).secondCountableTopology
  have : Measure.IsHaarMeasure (haarO 2) := Measure.isHaarMeasure_haarMeasure _
  have : IsProbabilityMeasure (haarO 2) := ⟨by
    unfold haarO
    rw [← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin 2) ℝ)]
    exact Measure.haarMeasure_self⟩
  have hright : ∀ R : Matrix.orthogonalGroup (Fin 2) ℝ, (haarO 2).map (· * R) = haarO 2 := fun R => by
    set μ := (haarO 2).map (· * R)
    have hcontR : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q * R) :=
      continuous_id.mul continuous_const
    have : IsProbabilityMeasure μ := ⟨by
      dsimp only [μ]
      rw [Measure.map_apply hcontR.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : Measure.IsMulLeftInvariant μ := ⟨fun g => by
      have hcontg : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => g * Q) :=
        continuous_const.mul continuous_id
      dsimp only [μ]
      rw [Measure.map_map hcontg.measurable hcontR.measurable]
      have hcomp : ((fun Q => g * Q) ∘ (fun Q => Q * R)) = ((fun Q => Q * R) ∘ (fun Q => g * Q)) := by
        funext Q; simp [mul_assoc]
      rw [hcomp, ← Measure.map_map hcontR.measurable hcontg.measurable,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
    have : Measure.IsOpenPosMeasure μ := ⟨fun U hU hne => by
      dsimp only [μ]
      rw [Measure.map_apply hcontR.measurable hU.measurableSet]
      rcases hne with ⟨x, hx⟩
      refine Measure.IsOpenPosMeasure.open_pos _ (hU.preimage hcontR) ⟨x * R⁻¹, ?_⟩
      simpa using hx⟩
    have : Measure.IsHaarMeasure μ := {}
    have huniq := Measure.haarMeasure_unique (μ := μ)
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ))
    have htop : μ (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ)) = 1 := by
      rw [TopologicalSpace.PositiveCompacts.coe_top]; exact measure_univ
    rw [htop, one_smul] at huniq
    exact huniq
  set ν := (haarO 2).map (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q⁻¹)
  have : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant ν := ⟨fun g => by
    have hcontg : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => g * Q) :=
      continuous_const.mul continuous_id
    dsimp only [ν]
    rw [Measure.map_map hcontg.measurable continuous_inv.measurable]
    have hcomp : ((fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => g * Q) ∘ (fun Q => Q⁻¹)) =
        (fun Q => Q⁻¹) ∘ (fun Q => Q * g⁻¹) := by
      funext Q; simp [mul_inv_rev]
    have hm1 : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q⁻¹) := continuous_inv.measurable
    have hm2 : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q * g⁻¹) :=
      (continuous_id.mul continuous_const).measurable
    rw [hcomp, ← Measure.map_map hm1 hm2, hright g⁻¹]⟩
  have : Measure.IsOpenPosMeasure ν := ⟨fun U hU hne => by
    dsimp only [ν]
    rw [Measure.map_apply continuous_inv.measurable hU.measurableSet]
    rcases hne with ⟨x, hx⟩
    refine Measure.IsOpenPosMeasure.open_pos _ (hU.preimage continuous_inv) ⟨x⁻¹, ?_⟩
    simpa using hx⟩
  have : Measure.IsHaarMeasure ν := {}
  have huniq := Measure.haarMeasure_unique (μ := ν)
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ))
  have htop : ν (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top]; exact measure_univ
  rw [htop, one_smul] at huniq
  exact huniq

/-- `haarO 2` is the pushforward of `unifAngle` under `rot2`. -/
lemma map_rot2_unifAngle_eq_haarO :
    unifAngle.map (fun p : Bool × ℝ => rot2 p.1 p.2) = haarO 2 := by
  have hcomp : (fun p : Bool × ℝ => rot2 p.1 p.2) =
      (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => swapO2 * Q) ∘
        ((fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q⁻¹) ∘
          (fun p : Bool × ℝ => rot2L p.1 p.2)) := rfl
  have hinv_meas : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q⁻¹) :=
    continuous_inv.measurable
  have hmul_meas : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => swapO2 * Q) :=
    (continuous_const.mul continuous_id).measurable
  rw [hcomp, ← Measure.map_map hmul_meas (hinv_meas.comp continuous_rot2L.measurable),
    ← Measure.map_map hinv_meas continuous_rot2L.measurable, map_rot2L_unifAngle_eq_haarO,
    haarO_two_map_inv]
  have : Measure.IsHaarMeasure (haarO 2) := Measure.isHaarMeasure_haarMeasure _
  exact Measure.IsMulLeftInvariant.map_mul_left_eq_self swapO2

/-- Integration over `haarO 2` via polar coordinates `(ε, φ) ∈ Bool × [0, 2π)`. -/
lemma lintegral_haarO_two (f : Matrix.orthogonalGroup (Fin 2) ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ Q, f Q ∂haarO 2 =
      ENNReal.ofReal (4 * Real.pi)⁻¹ *
        ((∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (rot2 false φ) ∂volume) +
         (∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (rot2 true φ) ∂volume)) := by
  rw [← map_rot2_unifAngle_eq_haarO, lintegral_map hf continuous_rot2.measurable]
  unfold unifAngle
  rw [lintegral_prod (fun p : Bool × ℝ => f (rot2 p.1 p.2)) (hf.comp continuous_rot2.measurable).aemeasurable,
    lintegral_count]
  simp only [tsum_bool, lintegral_smul_measure, smul_eq_mul]
  rw [← mul_add, add_comm]

/-! ### Section 2: Smooth 2D band kernel, uniform decay, and 1D Fourier inversion -/

/-- Rescaled 2D band symbol `Ψ_{b_band}(v₀, v₁) = psiDyadic(b_band · v₀, v₁) · chiBand(v₀)`. -/
private def bandPsi (b_band v₀ v₁ : ℝ) : ℝ :=
  psiDyadic (WithLp.toLp 2 ![b_band * v₀, v₁]) * chiBand v₀

/-- Smooth 1D `v₁`-weighted symbol `v₁ · bandPsi b_band v₀ v₁` (for the `∂_u` derivative). -/
private def bandPsiDeriv (b_band v₀ v₁ : ℝ) : ℝ :=
  v₁ * bandPsi b_band v₀ v₁

/-- Smooth auxiliary cutoff equal to `1` on `1/2 ≤ |v| ≤ √2` and supported on `1/4 ≤ |v| ≤ 2`. -/
private def chiWide (v : ℝ) : ℝ :=
  bump1D (v / Real.sqrt 2) - bump1D (4 * v)

private lemma chiWide_eq_one_of_mem_chiBand {v : ℝ} (h1 : 1 / 2 ≤ |v|) (h2 : |v| ≤ Real.sqrt 2) :
    chiWide v = 1 := by
  unfold chiWide
  have ha : |v / Real.sqrt 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr h2
  have hb : Real.sqrt 2 ≤ |4 * v| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsq : Real.sqrt 2 ≤ 2 := by
      have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
    linarith
  rw [bump1D_eq_one_of_abs_le_one ha, bump1D_eq_zero_of_sqrt_two_le_abs hb, sub_zero]

private lemma chiWide_mul_chiBand (v : ℝ) : chiWide v * chiBand v = chiBand v := by
  by_cases h1 : |v| ≤ 1 / 2
  · rw [chiBand_eq_zero_of_abs_le_half h1, mul_zero]
  · by_cases h2 : Real.sqrt 2 ≤ |v|
    · rw [chiBand_eq_zero_of_sqrt_two_le_abs h2, mul_zero]
    · push Not at h1 h2
      rw [chiWide_eq_one_of_mem_chiBand h1.le h2.le, one_mul]

private lemma chiWide_eq_zero_of_abs_le_quarter {v : ℝ} (hv : |v| ≤ 1 / 4) : chiWide v = 0 := by
  unfold chiWide
  have h1 : |v / Real.sqrt 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_one (by positivity)).mpr (by linarith)
  have h2 : |4 * v| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  rw [bump1D_eq_one_of_abs_le_one h1, bump1D_eq_one_of_abs_le_one h2, sub_self]

private lemma chiWide_eq_zero_of_two_le_abs {v : ℝ} (hv : 2 ≤ |v|) : chiWide v = 0 := by
  unfold chiWide
  have h1 : Real.sqrt 2 ≤ |v / Real.sqrt 2| := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
      le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]
    exact hv
  have h2 : Real.sqrt 2 ≤ |4 * v| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsq : Real.sqrt 2 ≤ 2 := by
      have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
    linarith
  rw [bump1D_eq_zero_of_sqrt_two_le_abs h1, bump1D_eq_zero_of_sqrt_two_le_abs h2, sub_self]

private lemma abs_chiWide_le_one (v : ℝ) : |chiWide v| ≤ 1 := by
  unfold chiWide
  have h1 := bump1D_nonneg (v / Real.sqrt 2)
  have h2 := bump1D_le_one (v / Real.sqrt 2)
  have h3 := bump1D_nonneg (4 * v)
  have h4 := bump1D_le_one (4 * v)
  rw [abs_le]; constructor <;> linarith

private lemma continuous_chiWide : Continuous chiWide := by
  unfold chiWide bump1D
  exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp (by fun_prop)).sub
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp (by fun_prop))

private lemma bandPsi_eq_zero_of_v0_ge {b_band v₀ v₁ : ℝ} (hv₀ : Real.sqrt 2 ≤ |v₀|) :
    bandPsi b_band v₀ v₁ = 0 := by
  simp [bandPsi, chiBand_eq_zero_of_sqrt_two_le_abs hv₀]

private lemma bandPsi_eq_zero_of_v1_ge {b_band v₀ v₁ : ℝ} (hv₁ : Real.sqrt 2 ≤ |v₁|) :
    bandPsi b_band v₀ v₁ = 0 := by
  have hnorm : Real.sqrt 2 ≤ ‖(WithLp.toLp 2 ![b_band * v₀, v₁] : E 2)‖ := by
    refine hv₁.trans ?_
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, sq_abs]
    positivity
  simp [bandPsi, psiDyadic_eq_zero_of_sqrt_two_le_norm hnorm]

private lemma contDiff_bandPsi_joint :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => bandPsi p.1 p.2.1 p.2.2) := by
  have hpsi : ∀ c : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ =>
      Real.smoothTransition (2 - ((c * p.1 * p.2.1) ^ 2 + (c * p.2.2) ^ 2))) := fun c =>
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hchi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => chiBand p.2.1) :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have heq : (fun p : ℝ × ℝ × ℝ => bandPsi p.1 p.2.1 p.2.2) =
      fun p => (Real.smoothTransition (2 - ((1 * p.1 * p.2.1) ^ 2 + (1 * p.2.2) ^ 2)) -
        Real.smoothTransition (2 - ((2 * p.1 * p.2.1) ^ 2 + (2 * p.2.2) ^ 2))) * chiBand p.2.1 := by
    ext ⟨b, v₀, v₁⟩
    unfold bandPsi psiDyadic cutoff
    have hn1 : ‖(WithLp.toLp 2 ![b * v₀, v₁] : E 2)‖ ^ 2 = (1 * b * v₀) ^ 2 + (1 * v₁) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq_abs]
    have hn2 : ‖(2 : ℝ) • (WithLp.toLp 2 ![b * v₀, v₁] : E 2)‖ ^ 2 =
        (2 * b * v₀) ^ 2 + (2 * v₁) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, sq_abs]; ring
    rw [hn1, hn2]
  rw [heq]
  exact ((hpsi 1).sub (hpsi 2)).mul hchi

private lemma contDiff_bandPsiDeriv_joint :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => bandPsiDeriv p.1 p.2.1 p.2.2) :=
  (contDiff_snd.comp contDiff_snd).mul contDiff_bandPsi_joint

/-- 1D integration by parts on `[-2, 2]` for a `C^n` function supported in `(-2, 2)`. -/
private lemma integral_Icc_mul_cexp_ibp :
    ∀ (n : ℕ) (g : ℝ → ℝ), ContDiff ℝ (n : ℕ∞) g →
      (∀ x, Real.sqrt 2 ≤ |x| → g x = 0) →
      ∀ (s : ℝ),
        (((s : ℂ) * Complex.I) ^ n) *
          ∫ x in Set.Icc (-2 : ℝ) 2, (g x : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) =
        (-1 : ℂ) ^ n *
          ∫ x in Set.Icc (-2 : ℝ) 2,
            ((iteratedDeriv n g x : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) := by
  intro n
  induction n with
  | zero =>
    intro g _ _ s
    simp
  | succ n ih =>
    intro g hg hsupp s
    have hsqrt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hg_zero_bdry : ∀ x, |x| ≥ 2 → g x = 0 := fun x hx =>
      hsupp x (le_trans hsqrt.le hx)
    have hderiv_supp : ∀ x, Real.sqrt 2 ≤ |x| → deriv g x = 0 := by
      intro x hx
      by_cases hgt : Real.sqrt 2 < |x|
      · have hopen : IsOpen {y : ℝ | Real.sqrt 2 < |y|} :=
          isOpen_lt continuous_const continuous_abs
        have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hgt) fun y hy => hsupp y (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
      · have heq : |x| = Real.sqrt 2 := le_antisymm (not_lt.mp hgt) hx
        have hcont_d : Continuous (deriv g) := hg.continuous_deriv (by norm_cast; omega)
        have hzero_on : ∀ y, Real.sqrt 2 < |y| → deriv g y = 0 := by
          intro y hy
          have hopen : IsOpen {z : ℝ | Real.sqrt 2 < |z|} :=
            isOpen_lt continuous_const continuous_abs
          have hev : g =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => hsupp z (le_of_lt hz)
          rw [hev.deriv_eq, deriv_const]
        by_cases hxpos : 0 ≤ x
        · have hxval : x = Real.sqrt 2 := by rwa [abs_of_nonneg hxpos] at heq
          have htend : Tendsto (fun m : ℕ => x + ((m : ℝ) + 1)⁻¹) atTop (𝓝 x) := by
            have h0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.add h0
          have hval0 : ∀ m : ℕ, deriv g (x + ((m : ℝ) + 1)⁻¹) = 0 := fun m =>
            hzero_on _ (by
              have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
              rw [abs_of_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])]
              linarith)
          have hlim : Tendsto (fun m : ℕ => deriv g (x + ((m : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
            have hfn : (fun m : ℕ => deriv g (x + ((m : ℝ) + 1)⁻¹)) = fun _ => 0 := funext hval0
            rw [hfn]; exact tendsto_const_nhds
          exact tendsto_nhds_unique ((hcont_d.tendsto x).comp htend) hlim
        · push Not at hxpos
          have hxval : x = -Real.sqrt 2 := by
            rw [abs_of_neg hxpos] at heq; linarith
          have htend : Tendsto (fun m : ℕ => x - ((m : ℝ) + 1)⁻¹) atTop (𝓝 x) := by
            have h0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub h0
          have hval0 : ∀ m : ℕ, deriv g (x - ((m : ℝ) + 1)⁻¹) = 0 := fun m =>
            hzero_on _ (by
              have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
              rw [abs_of_neg (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])]
              linarith)
          have hlim : Tendsto (fun m : ℕ => deriv g (x - ((m : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
            have hfn : (fun m : ℕ => deriv g (x - ((m : ℝ) + 1)⁻¹)) = fun _ => 0 := funext hval0
            rw [hfn]; exact tendsto_const_nhds
          exact tendsto_nhds_unique ((hcont_d.tendsto x).comp htend) hlim
    have hdg_cd : ContDiff ℝ (n : ℕ∞) (deriv g) :=
      contDiffOn_univ.mp (hg.contDiffOn.deriv_of_isOpen isOpen_univ
        (by norm_cast : ((n : ℕ∞) : WithTop ℕ∞) + 1 ≤ (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)))
    -- Step 1: Single integration by parts on [-2, 2]
    have hibp1 : ((s : ℂ) * Complex.I) *
        ∫ x in Set.Icc (-2 : ℝ) 2, (g x : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) =
        -(∫ x in Set.Icc (-2 : ℝ) 2,
          ((deriv g x : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)) := by
      have hIcc_eq : ∀ f : ℝ → ℂ, ∫ x in Set.Icc (-2 : ℝ) 2, f x = ∫ x in (-2 : ℝ)..2, f x := fun f => by
        rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
          Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      rw [hIcc_eq, hIcc_eq, ← intervalIntegral.integral_const_mul]
      let u : ℝ → ℂ := fun x => (g x : ℂ)
      let v : ℝ → ℂ := fun x => Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)
      have hu : ∀ x ∈ Set.uIcc (-2 : ℝ) 2, HasDerivAt u ((deriv g x : ℝ) : ℂ) x := fun x _ => by
        have hdiff : DifferentiableAt ℝ g x :=
          (hg.differentiable (by norm_cast)) x
        exact hdiff.hasDerivAt.ofReal_comp
      have hv : ∀ x ∈ Set.uIcc (-2 : ℝ) 2, HasDerivAt v (((s : ℂ) * Complex.I) * v x) x := fun x _ => by
        have h1 : HasDerivAt (fun y : ℝ => ((s * y : ℝ) : ℂ) * Complex.I) ((s : ℂ) * Complex.I) x := by
          have := (((hasDerivAt_id x).const_mul s).ofReal_comp).mul_const Complex.I
          simpa [mul_one] using this
        have h2 := h1.cexp
        simpa [v, mul_comm] using h2
      have hu'_int : IntervalIntegrable (fun x => ((deriv g x : ℝ) : ℂ)) volume (-2) 2 :=
        (Complex.continuous_ofReal.comp (hg.continuous_deriv (by norm_cast; omega))).intervalIntegrable _ _
      have hv'_int : IntervalIntegrable (fun x => ((s : ℂ) * Complex.I) * v x) volume (-2) 2 :=
        (continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))).intervalIntegrable _ _
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
      have hbdry : u 2 * v 2 - u (-2) * v (-2) = 0 := by
        simp [u, hg_zero_bdry 2 (by norm_num), hg_zero_bdry (-2) (by norm_num)]
      rw [hbdry] at hparts
      have hlhs : ∫ x in (-2 : ℝ)..2, ((s : ℂ) * Complex.I) * (u x * v x) =
          ∫ x in (-2 : ℝ)..2, u x * (((s : ℂ) * Complex.I) * v x) :=
        intervalIntegral.integral_congr fun x _ => by ring
      rw [hlhs, hparts, zero_sub]
    -- Step 2: Apply induction hypothesis to deriv g
    have hstep := ih (deriv g) hdg_cd hderiv_supp s
    have hiter : ∀ x, iteratedDeriv n (deriv g) x = iteratedDeriv (n + 1) g x := fun x =>
      (iteratedDeriv_succ' (f := g) (n := n)).symm ▸ rfl
    simp_rw [hiter] at hstep
    calc (((s : ℂ) * Complex.I) ^ (n + 1)) *
            ∫ x in Set.Icc (-2 : ℝ) 2, (g x : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)
        = (((s : ℂ) * Complex.I) ^ n) * (((s : ℂ) * Complex.I) *
            ∫ x in Set.Icc (-2 : ℝ) 2, (g x : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)) := by
          rw [pow_succ']; ring
      _ = (((s : ℂ) * Complex.I) ^ n) * (-(∫ x in Set.Icc (-2 : ℝ) 2,
            ((deriv g x : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I))) := by
          rw [hibp1]
      _ = -((((s : ℂ) * Complex.I) ^ n) *
            ∫ x in Set.Icc (-2 : ℝ) 2,
              ((deriv g x : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)) := by ring
      _ = -((-1 : ℂ) ^ n *
            ∫ x in Set.Icc (-2 : ℝ) 2,
              ((iteratedDeriv (n + 1) g x : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)) := by
          rw [hstep]
      _ = (-1 : ℂ) ^ (n + 1) *
            ∫ x in Set.Icc (-2 : ℝ) 2,
              ((iteratedDeriv (n + 1) g x : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) := by
          rw [pow_succ']; ring

/-- Uniform bound on `|s|^n * ‖∫_{-2}^2 g(x) e^{i s x} dx‖` from `‖iteratedDeriv n g‖_∞`. -/
private lemma norm_integral_Icc_mul_cexp_le {n : ℕ} {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiff ℝ (n : ℕ∞) g) (hsupp : ∀ x, Real.sqrt 2 ≤ |x| → g x = 0)
    (hM : ∀ x ∈ Set.Icc (-2 : ℝ) 2, |iteratedDeriv n g x| ≤ M) (_hM_nn : 0 ≤ M) (s : ℝ) :
    |s| ^ n * ‖∫ x in Set.Icc (-2 : ℝ) 2, (g x : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)‖ ≤
      4 * M := by
  have h1 := congrArg norm (integral_Icc_mul_cexp_ibp n g hg hsupp s)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    norm_neg, norm_one, one_pow, one_mul] at h1
  rw [h1]
  have hvol : volume.real (Set.Icc (-2 : ℝ) 2) = 4 := by
    rw [Measure.real, Real.volume_Icc]; norm_num
  calc ‖∫ x in Set.Icc (-2 : ℝ) 2,
          ((iteratedDeriv n g x : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)‖
      ≤ ∫ x in Set.Icc (-2 : ℝ) 2,
          ‖((iteratedDeriv n g x : ℝ) : ℂ) * Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _x in Set.Icc (-2 : ℝ) 2, M := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc fun x hx => ?_
        · exact ((Complex.continuous_ofReal.comp (hg.continuous_iteratedDeriv n le_rfl)).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id)).mul continuous_const))).norm.integrableOn_Icc
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hM x hx
    _ = 4 * M := by
        rw [setIntegral_const, smul_eq_mul, hvol]

/-- For a jointly smooth function `F(b, v₀, v₁)`, the mixed partial derivative
`∂_{v₀}^a ∂_{v₁}^d F(b, v₀, v₁)` is continuous on `ℝ × ℝ × ℝ`. -/
private lemma continuous_mixed_iteratedDeriv (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) (a d : ℕ) :
    Continuous (fun p : ℝ × ℝ × ℝ =>
      iteratedDeriv a (fun v₀ => iteratedDeriv d (fun v₁ => F p.1 v₀ v₁) p.2.2) p.2.1) := by
  -- Express iteratedDeriv in v₁ and v₀ via continuous directional Fréchet derivatives
  have hstep1 : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ =>
      iteratedDeriv k (fun v₁ => F p.1 p.2.1 v₁) p.2.2) := by
    intro k
    induction k with
    | zero => simpa using hF
    | succ k ih =>
      have hderiv_eq : (fun p : ℝ × ℝ × ℝ =>
          iteratedDeriv (k + 1) (fun v₁ => F p.1 p.2.1 v₁) p.2.2) =
          fun p => fderiv ℝ (fun q : ℝ × ℝ × ℝ =>
            iteratedDeriv k (fun v₁ => F q.1 q.2.1 v₁) q.2.2) p (0, 0, 1) := by
        ext ⟨b, v₀, v₁⟩
        rw [iteratedDeriv_succ]
        let G : ℝ × ℝ × ℝ → ℝ := fun q => iteratedDeriv k (fun v₁ => F q.1 q.2.1 v₁) q.2.2
        have hG : DifferentiableAt ℝ G (b, v₀, v₁) := ih.differentiable (by simp) _
        have hline : HasDerivAt (fun t : ℝ => (b, v₀, t)) (0, 0, 1) v₁ :=
          (hasDerivAt_const v₁ b).prodMk ((hasDerivAt_const v₁ v₀).prodMk (hasDerivAt_id v₁))
        exact (hG.hasFDerivAt.comp_hasDerivAt v₁ hline).deriv
      rw [hderiv_eq]
      exact (ih.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
  have hstep2 : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ =>
      iteratedDeriv k (fun v₀ => iteratedDeriv d (fun v₁ => F p.1 v₀ v₁) p.2.2) p.2.1) := by
    intro k
    induction k with
    | zero => simpa using hstep1 d
    | succ k ih =>
      have hderiv_eq : (fun p : ℝ × ℝ × ℝ =>
          iteratedDeriv (k + 1) (fun v₀ => iteratedDeriv d (fun v₁ => F p.1 v₀ v₁) p.2.2) p.2.1) =
          fun p => fderiv ℝ (fun q : ℝ × ℝ × ℝ =>
            iteratedDeriv k (fun v₀ => iteratedDeriv d (fun v₁ => F q.1 v₀ v₁) q.2.2) q.2.1) p (0, 1, 0) := by
        ext ⟨b, v₀, v₁⟩
        rw [iteratedDeriv_succ]
        let G : ℝ × ℝ × ℝ → ℝ := fun q =>
          iteratedDeriv k (fun v₀ => iteratedDeriv d (fun v₁ => F q.1 v₀ v₁) q.2.2) q.2.1
        have hG : DifferentiableAt ℝ G (b, v₀, v₁) := ih.differentiable (by simp) _
        have hline : HasDerivAt (fun t : ℝ => (b, t, v₁)) (0, 1, 0) v₀ :=
          (hasDerivAt_const v₀ b).prodMk ((hasDerivAt_id v₀).prodMk (hasDerivAt_const v₀ v₁))
        exact (hG.hasFDerivAt.comp_hasDerivAt v₀ hline).deriv
      rw [hderiv_eq]
      exact (ih.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
  exact (hstep2 a).continuous

/-- Partial Fourier transform in `v₀`: `c_F(b, s, v₁) = (2π)⁻¹ ∫_{-2}^2 F(b, w, v₁) e^{-i s w} dw`. -/
private def bandCoeff (F : ℝ → ℝ → ℝ → ℝ) (b s v₁ : ℝ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℂ) *
    ∫ w in Set.Icc (-2 : ℝ) 2, (F b w v₁ : ℂ) * Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)

/-- Full 2D band kernel `K_F(b, s, r) = ∫_{-2}^2 c_F(b, s, v₁) e^{i r v₁} dv₁`. -/
private def bandKernel (F : ℝ → ℝ → ℝ → ℝ) (b s r : ℝ) : ℂ :=
  ∫ v₁ in Set.Icc (-2 : ℝ) 2, bandCoeff F b s v₁ * Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)

/-- Uniform rapid decay `(1 + s^2)⁻¹ * (1 + r^2)^(-2)` of `bandKernel` for `b ∈ [0, 2]`. -/
private lemma exists_bandKernel_decay (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hsupp0 : ∀ b v₀ v₁, Real.sqrt 2 ≤ |v₀| → F b v₀ v₁ = 0)
    (hsupp1 : ∀ b v₀ v₁, Real.sqrt 2 ≤ |v₁| → F b v₀ v₁ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Set.Icc (0 : ℝ) 2, ∀ s r : ℝ,
      ‖bandKernel F b s r‖ ≤ C * (1 + s ^ 2)⁻¹ * (1 + r ^ 2) ^ (-2 : ℤ) := by
  -- Uniform bounds on mixed derivatives ∂_{v₀}^a ∂_{v₁}^d F for a ∈ {0, 2}, d ∈ {0, 4}
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 2 ×ˢ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hbd : ∀ a d : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ b ∈ Set.Icc (0 : ℝ) 2, ∀ v₀ ∈ Set.Icc (-2 : ℝ) 2,
      ∀ v₁ ∈ Set.Icc (-2 : ℝ) 2,
        |iteratedDeriv a (fun w => iteratedDeriv d (fun u => F b w u) v₁) v₀| ≤ M := by
    intro a d
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (continuous_mixed_iteratedDeriv F hF a d).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun b hb v₀ hv₀ v₁ hv₁ =>
      (hM (b, v₀, v₁) ⟨hb, hv₀, hv₁⟩).trans (le_max_left _ _)⟩
  obtain ⟨M00, hM00_nn, hM00⟩ := hbd 0 0
  obtain ⟨M20, hM20_nn, hM20⟩ := hbd 2 0
  obtain ⟨M04, hM04_nn, hM04⟩ := hbd 0 4
  obtain ⟨M24, hM24_nn, hM24⟩ := hbd 2 4
  set M : ℝ := max (max M00 M20) (max M04 M24) + 1
  have hM_pos : 0 < M := by positivity
  -- Helper: for any a ∈ {0, 2}, d ∈ {0, 4}, |s|^a * |r|^d * ‖bandKernel F b s r‖ ≤ 16 * (2π)⁻¹ * M
  have hmonom : ∀ (a d : ℕ), (∀ b ∈ Set.Icc (0 : ℝ) 2, ∀ v₀ ∈ Set.Icc (-2 : ℝ) 2,
      ∀ v₁ ∈ Set.Icc (-2 : ℝ) 2,
        |iteratedDeriv a (fun w => iteratedDeriv d (fun u => F b w u) v₁) v₀| ≤ M) →
      ∀ b ∈ Set.Icc (0 : ℝ) 2, ∀ s r : ℝ,
        |s| ^ a * |r| ^ d * ‖bandKernel F b s r‖ ≤ 16 * (2 * Real.pi)⁻¹ * M := by
    intro a d hMad b hb s r
    -- Swap integral order in bandKernel and apply IBP in v₁ (order d), then IBP in w (order a)
    have hK_eq : bandKernel F b s r =
        ((2 * Real.pi)⁻¹ : ℂ) *
          ∫ w in Set.Icc (-2 : ℝ) 2,
            (∫ v₁ in Set.Icc (-2 : ℝ) 2,
              (F b w v₁ : ℂ) * Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I) := by
      unfold bandKernel bandCoeff
      have hswap : ∫ v₁ in Set.Icc (-2 : ℝ) 2,
          ((2 * Real.pi)⁻¹ : ℂ) *
            (∫ w in Set.Icc (-2 : ℝ) 2,
              (F b w v₁ : ℂ) * Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.pi)⁻¹ : ℂ) *
            ∫ v₁ in Set.Icc (-2 : ℝ) 2,
              ∫ w in Set.Icc (-2 : ℝ) 2,
                (F b w v₁ : ℂ) * Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun v₁ _ => ?_
        rw [mul_assoc, ← integral_mul_const]
      rw [hswap]
      congr 1
      have hint_prod : Integrable (fun p : ℝ × ℝ =>
          (F b p.2 p.1 : ℂ) * Complex.exp (((-s * p.2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((r * p.1 : ℝ) : ℂ) * Complex.I))
          ((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod (volume.restrict (Set.Icc (-2 : ℝ) 2))) := by
        have hcont : Continuous (fun p : ℝ × ℝ =>
            (F b p.2 p.1 : ℂ) * Complex.exp (((-s * p.2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((r * p.1 : ℝ) : ℂ) * Complex.I)) := by
          have hFc : Continuous (fun p : ℝ × ℝ => F b p.2 p.1) :=
            hF.continuous.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
          exact ((Complex.continuous_ofReal.comp hFc).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_snd)).mul continuous_const))).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_fst)).mul continuous_const))
        rw [Measure.prod_restrict]
        exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [integral_integral_swap hint_prod]
      refine setIntegral_congr_fun measurableSet_Icc fun w _ => ?_
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Icc fun v₁ _ => by ring
    -- Apply IBP in v₁ of order d
    have hibp_v1 : ∀ w, (((r : ℂ) * Complex.I) ^ d) *
        ∫ v₁ in Set.Icc (-2 : ℝ) 2, (F b w v₁ : ℂ) * Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I) =
        (-1 : ℂ) ^ d * ∫ v₁ in Set.Icc (-2 : ℝ) 2,
          ((iteratedDeriv d (fun u => F b w u) v₁ : ℝ) : ℂ) *
            Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I) := fun w => by
      have hcd : ContDiff ℝ (d : ℕ∞) (fun u => F b w u) :=
        (hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).of_le (by norm_cast; exact le_top)
      exact integral_Icc_mul_cexp_ibp d _ hcd (fun u hu => hsupp1 b w u hu) r
    -- Multiply bandKernel by ((r * I)^d * ((-s) * I)^a), swap, apply IBP in w of order a
    have hmul_eq : (((-s : ℂ) * Complex.I) ^ a) * (((r : ℂ) * Complex.I) ^ d) * bandKernel F b s r =
        ((2 * Real.pi)⁻¹ : ℂ) * (-1 : ℂ) ^ d * (-1 : ℂ) ^ a *
          ∫ v₁ in Set.Icc (-2 : ℝ) 2,
            (∫ w in Set.Icc (-2 : ℝ) 2,
              ((iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w : ℝ) : ℂ) *
                Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I) := by
      rw [hK_eq]
      have h1 : (((r : ℂ) * Complex.I) ^ d) *
          ∫ w in Set.Icc (-2 : ℝ) 2,
            (∫ v₁ in Set.Icc (-2 : ℝ) 2,
              (F b w v₁ : ℂ) * Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I) =
          (-1 : ℂ) ^ d *
            ∫ v₁ in Set.Icc (-2 : ℝ) 2,
              (∫ w in Set.Icc (-2 : ℝ) 2,
                ((iteratedDeriv d (fun u => F b w u) v₁ : ℝ) : ℂ) *
                  Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I) := by
        rw [← integral_const_mul]
        have hpt : ∀ w, (((r : ℂ) * Complex.I) ^ d) *
            ((∫ v₁ in Set.Icc (-2 : ℝ) 2,
              (F b w v₁ : ℂ) * Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) =
            (-1 : ℂ) ^ d *
              ∫ v₁ in Set.Icc (-2 : ℝ) 2,
                ((iteratedDeriv d (fun u => F b w u) v₁ : ℝ) : ℂ) *
                  Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I) := fun w => by
          rw [← mul_assoc, hibp_v1 w, mul_assoc, ← integral_mul_const]
        simp_rw [hpt]
        rw [integral_const_mul]
        congr 1
        have hcont_d : Continuous (fun p : ℝ × ℝ =>
            ((iteratedDeriv d (fun u => F b p.1 u) p.2 : ℝ) : ℂ) *
              Complex.exp (((r * p.2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-s * p.1 : ℝ) : ℂ) * Complex.I)) := by
          have hc : Continuous (fun p : ℝ × ℝ => iteratedDeriv d (fun u => F b p.1 u) p.2) := by
            have h0 := (continuous_mixed_iteratedDeriv F hF 0 d).comp
              ((continuous_const (y := b)).prodMk (continuous_fst.prodMk continuous_snd))
            simpa [Function.comp_def] using h0
          exact ((Complex.continuous_ofReal.comp hc).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_snd)).mul continuous_const))).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_fst)).mul continuous_const))
        have hint_d : Integrable (fun p : ℝ × ℝ =>
            ((iteratedDeriv d (fun u => F b p.1 u) p.2 : ℝ) : ℂ) *
              Complex.exp (((r * p.2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-s * p.1 : ℝ) : ℂ) * Complex.I))
            ((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod (volume.restrict (Set.Icc (-2 : ℝ) 2))) := by
          rw [Measure.prod_restrict]
          exact hcont_d.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        rw [integral_integral_swap hint_d]
        refine setIntegral_congr_fun measurableSet_Icc fun v₁ _ => ?_
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Icc fun w _ => by ring
      have h2 : (((-s : ℂ) * Complex.I) ^ a) *
          ∫ v₁ in Set.Icc (-2 : ℝ) 2,
            (∫ w in Set.Icc (-2 : ℝ) 2,
              ((iteratedDeriv d (fun u => F b w u) v₁ : ℝ) : ℂ) *
                Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I) =
          (-1 : ℂ) ^ a *
            ∫ v₁ in Set.Icc (-2 : ℝ) 2,
              (∫ w in Set.Icc (-2 : ℝ) 2,
                ((iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w : ℝ) : ℂ) *
                  Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I) := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun v₁ _ => ?_
        rw [← mul_assoc]
        -- IBP in w of order a
        have hcd_w : ContDiff ℝ (a : ℕ∞) (fun w => iteratedDeriv d (fun u => F b w u) v₁) := by
          -- iteratedDeriv d in v₁ is smooth in w
          have hstep : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ =>
              iteratedDeriv k (fun u => F p.1 p.2.1 u) p.2.2) := by
            intro k
            induction k with
            | zero => simpa using hF
            | succ k ih =>
              have hderiv_eq : (fun p : ℝ × ℝ × ℝ =>
                  iteratedDeriv (k + 1) (fun u => F p.1 p.2.1 u) p.2.2) =
                  fun p => fderiv ℝ (fun q : ℝ × ℝ × ℝ =>
                    iteratedDeriv k (fun u => F q.1 q.2.1 u) q.2.2) p (0, 0, 1) := by
                ext ⟨b', v₀', v₁'⟩
                rw [iteratedDeriv_succ]
                let G : ℝ × ℝ × ℝ → ℝ := fun q => iteratedDeriv k (fun u => F q.1 q.2.1 u) q.2.2
                have hG : DifferentiableAt ℝ G (b', v₀', v₁') := ih.differentiable (by simp) _
                have hline : HasDerivAt (fun t : ℝ => (b', v₀', t)) (0, 0, 1) v₁' :=
                  (hasDerivAt_const v₁' b').prodMk ((hasDerivAt_const v₁' v₀').prodMk (hasDerivAt_id v₁'))
                exact (hG.hasFDerivAt.comp_hasDerivAt v₁' hline).deriv
              rw [hderiv_eq]
              exact (ih.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
          exact ((hstep d).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).of_le
            (by norm_cast; exact le_top)
        have hsupp_w : ∀ w, Real.sqrt 2 ≤ |w| → iteratedDeriv d (fun u => F b w u) v₁ = 0 := by
          intro w hw
          have hzero : (fun u => F b w u) = 0 := funext fun u => hsupp0 b w u hw
          rw [hzero, iteratedDeriv_const_zero]
        have hibp_w := integral_Icc_mul_cexp_ibp a _ hcd_w hsupp_w (-s)
        simp only [Complex.ofReal_neg] at hibp_w
        rw [hibp_w, mul_assoc]
      calc (((-s : ℂ) * Complex.I) ^ a) * (((r : ℂ) * Complex.I) ^ d) *
            (((2 * Real.pi)⁻¹ : ℂ) *
              ∫ w in Set.Icc (-2 : ℝ) 2,
                (∫ v₁ in Set.Icc (-2 : ℝ) 2,
                  (F b w v₁ : ℂ) * Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)) *
                Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I))
          = ((2 * Real.pi)⁻¹ : ℂ) * (((-s : ℂ) * Complex.I) ^ a *
              (((r : ℂ) * Complex.I) ^ d *
                ∫ w in Set.Icc (-2 : ℝ) 2,
                  (∫ v₁ in Set.Icc (-2 : ℝ) 2,
                    (F b w v₁ : ℂ) * Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)) *
                  Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I))) := by ring
        _ = ((2 * Real.pi)⁻¹ : ℂ) * (-1 : ℂ) ^ d *
              (((-s : ℂ) * Complex.I) ^ a *
                ∫ v₁ in Set.Icc (-2 : ℝ) 2,
                  (∫ w in Set.Icc (-2 : ℝ) 2,
                    ((iteratedDeriv d (fun u => F b w u) v₁ : ℝ) : ℂ) *
                      Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) *
                  Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)) := by rw [h1]; ring
        _ = _ := by rw [h2]; ring
    have hnorm := congrArg norm hmul_eq
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, norm_one, one_pow, norm_inv] at hnorm
    have hnorm' : |s| ^ a * |r| ^ d * ‖bandKernel F b s r‖ =
        (2 * Real.pi)⁻¹ * ‖∫ v₁ in Set.Icc (-2 : ℝ) 2,
          (∫ w in Set.Icc (-2 : ℝ) 2,
            ((iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w : ℝ) : ℂ) *
              Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)‖ := by
      simpa [mul_assoc] using hnorm
    rw [hnorm']
    have hvol : volume.real (Set.Icc (-2 : ℝ) 2) = 4 := by
      rw [Measure.real, Real.volume_Icc]; norm_num
    have hinner : ∀ v₁ ∈ Set.Icc (-2 : ℝ) 2,
        ‖(∫ w in Set.Icc (-2 : ℝ) 2,
            ((iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w : ℝ) : ℂ) *
              Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)‖ ≤ 4 * M := fun v₁ hv₁ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖∫ w in Set.Icc (-2 : ℝ) 2,
              ((iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w : ℝ) : ℂ) *
                Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)‖
          ≤ ∫ w in Set.Icc (-2 : ℝ) 2,
              ‖((iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w : ℝ) : ℂ) *
                Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _w in Set.Icc (-2 : ℝ) 2, M := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc fun w hw => ?_
            · have hc : Continuous (fun w : ℝ =>
                  iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w) :=
                (continuous_mixed_iteratedDeriv F hF a d).comp
                  ((continuous_const (y := b)).prodMk (continuous_id.prodMk (continuous_const (y := v₁))))
              exact ((Complex.continuous_ofReal.comp hc).mul
                (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                  (continuous_const.mul continuous_id)).mul continuous_const))).norm.integrableOn_Icc
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hMad b hb w hw v₁ hv₁
        _ = 4 * M := by rw [setIntegral_const, smul_eq_mul, hvol]
    have houter : ‖∫ v₁ in Set.Icc (-2 : ℝ) 2,
          (∫ w in Set.Icc (-2 : ℝ) 2,
            ((iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w : ℝ) : ℂ) *
              Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)‖ ≤ 16 * M := by
      calc _ ≤ ∫ v₁ in Set.Icc (-2 : ℝ) 2,
            ‖(∫ w in Set.Icc (-2 : ℝ) 2,
              ((iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w : ℝ) : ℂ) *
                Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _v₁ in Set.Icc (-2 : ℝ) 2, (4 * M) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc hinner
            have hcont_inner : Continuous (fun v₁ : ℝ =>
                ∫ w in Set.Icc (-2 : ℝ) 2,
                  ((iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w : ℝ) : ℂ) *
                    Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)) := by
              refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrableOn_const (by simp)) ?_
              · intro v₁
                have hc : Continuous (fun w : ℝ =>
                    iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w) :=
                  (continuous_mixed_iteratedDeriv F hF a d).comp
                    ((continuous_const (y := b)).prodMk (continuous_id.prodMk (continuous_const (y := v₁))))
                exact ((Complex.continuous_ofReal.comp hc).mul
                  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                    (continuous_const.mul continuous_id)).mul continuous_const))).aestronglyMeasurable
              · intro v₁
                filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
                by_cases hv₁ : v₁ ∈ Set.Icc (-2 : ℝ) 2
                · exact hMad b hb w hw v₁ hv₁
                · have hgt : Real.sqrt 2 < |v₁| := by
                    have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
                    rw [Set.mem_Icc] at hv₁; push Not at hv₁
                    by_cases hlt : v₁ < -2
                    · rw [abs_of_neg (by linarith)]; linarith
                    · push Not at hlt; rw [abs_of_pos (by linarith [hv₁ hlt])]; linarith [hv₁ hlt]
                  have hzero : ∀ w', iteratedDeriv d (fun u => F b w' u) v₁ = 0 := fun w' => by
                    have hopen : IsOpen {u : ℝ | Real.sqrt 2 < |u|} := isOpen_lt continuous_const continuous_abs
                    have hev : (fun u => F b w' u) =ᶠ[𝓝 v₁] fun _ => (0 : ℝ) :=
                      Filter.eventually_of_mem (hopen.mem_nhds hgt) fun u hu => hsupp1 b w' u hu.le
                    rw [hev.iteratedDeriv_eq d, show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl,
                      iteratedDeriv_const_zero]
                  have hfn : (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) = 0 := funext hzero
                  rw [hfn, iteratedDeriv_const_zero, abs_zero]
                  exact hM_pos.le
              · filter_upwards with w
                have hc : Continuous (fun v₁ : ℝ =>
                    iteratedDeriv a (fun w' => iteratedDeriv d (fun u => F b w' u) v₁) w) :=
                  (continuous_mixed_iteratedDeriv F hF a d).comp
                    ((continuous_const (y := b)).prodMk ((continuous_const (y := w)).prodMk continuous_id))
                exact (Complex.continuous_ofReal.comp hc).mul continuous_const
            exact (hcont_inner.mul (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
                continuous_const))).norm.integrableOn_Icc
        _ = 16 * M := by rw [setIntegral_const, smul_eq_mul, hvol]; ring
    calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (16 * M) :=
          mul_le_mul_of_nonneg_left houter (by positivity)
      _ = 16 * (2 * Real.pi)⁻¹ * M := by ring
  -- Combine (a, d) ∈ {(0, 0), (2, 0), (0, 4), (2, 4)} using (1 + s^2)(1 + r^2)^2 ≤ 2(1 + s^2)(1 + r^4)
  refine ⟨128 * (2 * Real.pi)⁻¹ * M, by positivity, fun b hb s r => ?_⟩
  have h00 := hmonom 0 0 (fun b hb v₀ hv₀ v₁ hv₁ =>
    (hM00 b hb v₀ hv₀ v₁ hv₁).trans (by dsimp only [M]; linarith [le_max_left M00 M20, le_max_left (max M00 M20) (max M04 M24)])) b hb s r
  have h20 := hmonom 2 0 (fun b hb v₀ hv₀ v₁ hv₁ =>
    (hM20 b hb v₀ hv₀ v₁ hv₁).trans (by dsimp only [M]; linarith [le_max_right M00 M20, le_max_left (max M00 M20) (max M04 M24)])) b hb s r
  have h04 := hmonom 0 4 (fun b hb v₀ hv₀ v₁ hv₁ =>
    (hM04 b hb v₀ hv₀ v₁ hv₁).trans (by dsimp only [M]; linarith [le_max_left M04 M24, le_max_right (max M00 M20) (max M04 M24)])) b hb s r
  have h24 := hmonom 2 4 (fun b hb v₀ hv₀ v₁ hv₁ =>
    (hM24 b hb v₀ hv₀ v₁ hv₁).trans (by dsimp only [M]; linarith [le_max_right M04 M24, le_max_right (max M00 M20) (max M04 M24)])) b hb s r
  have hpoly : (1 + s ^ 2) * (1 + r ^ 2) ^ 2 ≤ 2 * (1 + s ^ 2 + r ^ 4 + s ^ 2 * r ^ 4) := by
    nlinarith [sq_nonneg (1 - r ^ 2), sq_nonneg (s * (1 - r ^ 2))]
  have hsum : (1 + s ^ 2 + r ^ 4 + s ^ 2 * r ^ 4) * ‖bandKernel F b s r‖ ≤
      64 * (2 * Real.pi)⁻¹ * M := by
    have ha2 : |s| ^ 2 = s ^ 2 := sq_abs s
    have hd4 : |r| ^ 4 = r ^ 4 := by
      have : |r| ^ 4 = (|r| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    simp only [pow_zero, one_mul, mul_one, ha2, hd4] at h00 h20 h04 h24
    linarith
  have hpos1 : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hpos2 : (0 : ℝ) < (1 + r ^ 2) ^ 2 := by positivity
  have hprod : (1 + s ^ 2) * (1 + r ^ 2) ^ 2 * ‖bandKernel F b s r‖ ≤
      128 * (2 * Real.pi)⁻¹ * M := by
    calc (1 + s ^ 2) * (1 + r ^ 2) ^ 2 * ‖bandKernel F b s r‖
        ≤ 2 * (1 + s ^ 2 + r ^ 4 + s ^ 2 * r ^ 4) * ‖bandKernel F b s r‖ :=
          mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      _ = 2 * ((1 + s ^ 2 + r ^ 4 + s ^ 2 * r ^ 4) * ‖bandKernel F b s r‖) := by ring
      _ ≤ 2 * (64 * (2 * Real.pi)⁻¹ * M) := by linarith
      _ = 128 * (2 * Real.pi)⁻¹ * M := by ring
  rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
    show 128 * (2 * Real.pi)⁻¹ * M * (1 + s ^ 2)⁻¹ * ((1 + r ^ 2) ^ 2)⁻¹ =
      (128 * (2 * Real.pi)⁻¹ * M) / ((1 + s ^ 2) * (1 + r ^ 2) ^ 2) by field_simp]
  exact (le_div_iff₀ (mul_pos hpos1 hpos2)).mpr (by linarith)

/-- 1D Fourier inversion for `F(b, v₀, v₁)` in `v₀`:
`(F b v₀ v₁ : ℂ) = ∫ s : ℝ, bandCoeff F b s v₁ * exp(i s v₀)`. -/
private lemma band_fourier_inversion (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hsupp0 : ∀ b v₀ v₁, Real.sqrt 2 ≤ |v₀| → F b v₀ v₁ = 0)
    (b v₀ v₁ : ℝ) :
    (F b v₀ v₁ : ℂ) =
      ∫ s : ℝ, bandCoeff F b s v₁ * Complex.exp (((s * v₀ : ℝ) : ℂ) * Complex.I) := by
  let g : ℝ → ℂ := fun w => (F b w v₁ : ℂ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp
      (hF.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
  have hg_hcs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_
    intro w hw
    by_contra hnot
    have habs : Real.sqrt 2 ≤ |w| := by
      have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [Set.mem_Icc] at hnot; push Not at hnot
      by_cases hlt : -2 ≤ w
      · rw [abs_of_pos (by linarith [hnot hlt])]; linarith [hnot hlt]
      · push Not at hlt; rw [abs_of_neg (by linarith)]; linarith
    exact hw (by simp [g, hsupp0 b w v₁ habs])
  let gS : SchwartzMap ℝ ℂ := hg_hcs.toSchwartzMap hg_cd
  let gHat : SchwartzMap ℝ ℂ := SchwartzMap.fourierTransformCLM ℂ gS
  have hhat_eq : 𝓕 g = (gHat : ℝ → ℂ) := by
    ext u
    change 𝓕 (gS : ℝ → ℂ) u = (SchwartzMap.fourierTransformCLM ℂ gS) u
    rw [SchwartzMap.fourierTransformCLM_apply]; rfl
  have hinv := congrFun (hg_cd.continuous.fourierInv_fourier_eq gS.integrable
    (by rw [hhat_eq]; exact gHat.integrable)) v₀
  rw [hhat_eq] at hinv
  have h1 : g v₀ = ∫ u : ℝ, Complex.exp (((2 * Real.pi * u * v₀ : ℝ) : ℂ) * Complex.I) * gHat u := by
    rw [← hinv, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; congr 1; ring
  -- Change variable s = 2π u (so u = (2π)⁻¹ s, du = (2π)⁻¹ ds)
  have hhat_val : ∀ u : ℝ, gHat u = (2 * Real.pi : ℂ) * bandCoeff F b (2 * Real.pi * u) v₁ := by
    intro u
    have hEq : gHat u = 𝓕 g u := by rw [hhat_eq]
    rw [hEq, Real.fourier_eq]
    unfold bandCoeff
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
    have hsupp_eq : ∫ w : ℝ, Real.fourierChar (-(inner ℝ w u : ℝ)) • g w =
        ∫ w in Set.Icc (-2 : ℝ) 2, Real.fourierChar (-(inner ℝ w u : ℝ)) • g w := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-2 : ℝ) 2)
        (f := fun w : ℝ => Real.fourierChar (-(inner ℝ w u : ℝ)) • g w) fun w hw => ?_
      have habs : Real.sqrt 2 ≤ |w| := by
        have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        rw [Set.mem_Icc] at hw; push Not at hw
        by_cases hlt : -2 ≤ w
        · rw [abs_of_pos (by linarith [hw hlt])]; linarith [hw hlt]
        · push Not at hlt; rw [abs_of_neg (by linarith)]; linarith
      simp [g, hsupp0 b w v₁ habs]
    rw [hsupp_eq]
    refine setIntegral_congr_fun measurableSet_Icc fun w _ => ?_
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; congr 1; ring
  change g v₀ = _
  rw [h1]
  have hsubst := Measure.integral_comp_mul_left
    (fun s : ℝ => bandCoeff F b s v₁ * Complex.exp (((s * v₀ : ℝ) : ℂ) * Complex.I))
    (2 * Real.pi)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr hpi_pos)] at hsubst
  have h2 : ∫ u : ℝ, Complex.exp (((2 * Real.pi * u * v₀ : ℝ) : ℂ) * Complex.I) * gHat u =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ u : ℝ,
        bandCoeff F b (2 * Real.pi * u) v₁ * Complex.exp (((2 * Real.pi * u * v₀ : ℝ) : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [hhat_val u]; push_cast; ring
  rw [h2, hsubst]
  have hinv_c : ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpi_pos.ne', Complex.ofReal_one]
  rw [show ((2 * Real.pi)⁻¹ : ℝ) • ∫ s : ℝ, bandCoeff F b s v₁ * Complex.exp (((s * v₀ : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, bandCoeff F b s v₁ * Complex.exp (((s * v₀ : ℝ) : ℂ) * Complex.I) from
    Complex.real_smul ..]
  rw [← mul_assoc, hinv_c, one_mul]

/-! ### Section 3: Gaussian identities, scaling, Frostman decay, and 1D Laplace–Cauchy (`projSup`) -/

lemma integrable_exp_neg_mul_norm_sq {n : ℕ} {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : E n => Real.exp (-α * ‖x‖ ^ 2)) volume := by
  have hpi : Integrable (fun f : Fin n → ℝ => ∏ i : Fin n, Real.exp (-α * f i ^ 2)) volume :=
    Integrable.fintype_prod (f := fun _ : Fin n => fun t : ℝ => Real.exp (-α * t ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hα)
  have hmp := PiLp.volume_preserving_ofLp (Fin n)
  have hcomp := (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding).mpr hpi
  refine hcomp.congr (ae_of_all _ fun x => ?_)
  dsimp only [Function.comp_def]
  rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma integral_cexp_inner_mul_exp_neg_sq {n : ℕ} {α : ℝ} (hα : 0 < α) (v : E n) :
    ∫ η : E n, Complex.exp (((inner ℝ v η : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-α * ‖η‖ ^ 2) : ℝ) : ℂ) =
    (((Real.pi / α) ^ ((n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * α)) : ℝ) : ℂ) := by
  set t : ℝ := √(2 * α)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
  have hJ := J_eq_fourier (Measure.dirac v) (Measure.dirac (0 : E n)) ht
  have hcf_v : ∀ ξ : E n,
      charFun (Measure.dirac v) ξ = Complex.exp (((inner ℝ v ξ : ℝ) : ℂ) * Complex.I) := fun ξ => by
    rw [charFun_apply, integral_dirac]
  have hcf_0 : ∀ ξ : E n, charFun (Measure.dirac (0 : E n)) ξ = 1 := fun ξ => by
    rw [charFun_apply, integral_dirac]; simp
  have hLHS : J t (Measure.dirac v) (Measure.dirac (0 : E n)) =
      (2 * α) ^ (-(n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * α)) := by
    simp only [J, gE, integral_dirac, sub_zero]
    rw [ht2]
    have ht_pow : t ^ (-(n : ℝ)) = (2 * α) ^ (-(n : ℝ) / 2) := by
      simp only [t, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * α)]
      congr 1; ring
    rw [ht_pow, show 2 * (2 * α) = 4 * α by ring]
  have hRHS : ∫ ξ : E n, charFun (Measure.dirac v) ξ *
      (starRingEnd ℂ) (charFun (Measure.dirac (0 : E n)) ξ) *
      (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) =
      ∫ η : E n, Complex.exp (((inner ℝ v η : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-α * ‖η‖ ^ 2) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    beta_reduce
    rw [hcf_v ξ, hcf_0 ξ, map_one, mul_one, ht2]
    have hexp : -(2 * α * ‖ξ‖ ^ 2) / 2 = -α * ‖ξ‖ ^ 2 := by ring
    rw [hexp]
  rw [hLHS, hRHS] at hJ
  have hinv : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_div,
      add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  have hmul := congrArg (fun z : ℂ => (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * z) hJ
  rw [← mul_assoc, hinv, one_mul] at hmul
  rw [← hmul, ← Complex.ofReal_mul]
  congr 1
  have hfac : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * α) ^ (-(n : ℝ) / 2) =
      (Real.pi / α) ^ ((n : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  rw [← mul_assoc, hfac]

/-- Complex-weighted Gaussian Parseval bound on `E n`: for a bounded measurable weight `w : X → ℂ`
and measurable map `f : X → E n`, integrating `‖∫ w(z) e^{i ⟨f z, ξ⟩} dλ‖² exp(-α ‖ξ‖²)` over `E n`
equals `(π / α)^{n/2} ∬ w(z) conj(w(z')) exp(-‖f z - f z'‖² / (4 α))` and is bounded by taking norms. -/
lemma integral_norm_weighted_exp_sq_mul_gauss {X : Type*} [MeasurableSpace X]
    {n : ℕ} (μ : Measure X) [IsFiniteMeasure μ]
    {w : X → ℂ} {f : X → E n} {M : ℝ} (hM : 0 ≤ M)
    (hw_meas : Measurable w) (hf_meas : Measurable f) (hw_bd : ∀ x, ‖w x‖ ≤ M)
    {α : ℝ} (hα : 0 < α) :
    ∫ ξ : E n,
        ‖∫ x, w x * Complex.exp (((inner ℝ (f x) ξ : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
          Real.exp (-α * ‖ξ‖ ^ 2) ≤
      (Real.pi / α) ^ ((n : ℝ) / 2) *
        ∫ x, ∫ y, ‖w x‖ * ‖w y‖ * Real.exp (-‖f x - f y‖ ^ 2 / (4 * α)) ∂μ ∂μ := by
  have hint_g : Integrable (fun ξ : E n => Real.exp (-α * ‖ξ‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq hα
  have hsq_eq : ∀ ξ : E n,
      ((‖∫ x, w x * Complex.exp (((inner ℝ (f x) ξ : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
          Real.exp (-α * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      ∫ p : X × X,
        (w p.1 * starRingEnd ℂ (w p.2)) *
          Complex.exp (((inner ℝ (f p.1 - f p.2) ξ : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-α * ‖ξ‖ ^ 2) : ℝ) : ℂ) ∂(μ.prod μ) := by
    intro ξ
    let g : X → ℂ := fun x => w x * Complex.exp (((inner ℝ (f x) ξ : ℝ) : ℂ) * Complex.I)
    have hg_int : Integrable g μ := by
      refine (integrable_const M).mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (hw_meas.mul (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp hf_meas)).mul
            measurable_const))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hw_bd x
    have hnorm_sq : ((‖∫ x, g x ∂μ‖ ^ 2 : ℝ) : ℂ) =
        (∫ x, g x ∂μ) * starRingEnd ℂ (∫ y, g y ∂μ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnorm_sq, ← integral_conj, ← integral_mul_const]
    have hprod_g : ∫ x, (g x * ∫ y, starRingEnd ℂ (g y) ∂μ) ∂μ =
        ∫ p : X × X, g p.1 * starRingEnd ℂ (g p.2) ∂(μ.prod μ) := by
      have hg_conj : Integrable (fun y => starRingEnd ℂ (g y)) μ :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp hg_int
      rw [integral_prod _ (hg_int.mul_prod hg_conj)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← integral_const_mul]
    rw [hprod_g, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [g]
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      inner_sub_left]
    have hexp : Complex.exp (((inner ℝ (f p.1) ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((inner ℝ (f p.2) ξ : ℝ) : ℂ) * -Complex.I) =
        Complex.exp ((((inner ℝ (f p.1) ξ - inner ℝ (f p.2) ξ : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc w p.1 * Complex.exp (((inner ℝ (f p.1) ξ : ℝ) : ℂ) * Complex.I) *
          (starRingEnd ℂ (w p.2) * Complex.exp (((inner ℝ (f p.2) ξ : ℝ) : ℂ) * -Complex.I)) *
          ((Real.exp (-α * ‖ξ‖ ^ 2) : ℝ) : ℂ)
        = (w p.1 * starRingEnd ℂ (w p.2)) *
          (Complex.exp (((inner ℝ (f p.1) ξ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((inner ℝ (f p.2) ξ : ℝ) : ℂ) * -Complex.I)) *
          ((Real.exp (-α * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by ring
      _ = _ := by rw [hexp]
  have hint_joint : Integrable (fun q : E n × (X × X) =>
      (w q.2.1 * starRingEnd ℂ (w q.2.2)) *
        Complex.exp (((inner ℝ (f q.2.1 - f q.2.2) q.1 : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-α * ‖q.1‖ ^ 2) : ℝ) : ℂ))
      (volume.prod (μ.prod μ)) := by
    have hdom : Integrable (fun q : E n × (X × X) =>
        (M * M) * Real.exp (-α * ‖q.1‖ ^ 2)) (volume.prod (μ.prod μ)) :=
      ((hint_g.const_mul (M * M)).comp_fst (μ := volume) (ν := μ.prod μ))
    refine hdom.mono' ?_ (ae_of_all _ fun q => ?_)
    · have hm1 : Measurable (fun q : E n × (X × X) => w q.2.1 * starRingEnd ℂ (w q.2.2)) :=
        (hw_meas.comp (measurable_fst.comp measurable_snd)).mul
          (Complex.continuous_conj.measurable.comp (hw_meas.comp (measurable_snd.comp measurable_snd)))
      have hm2 : Measurable (fun q : E n × (X × X) =>
          Complex.exp (((inner ℝ (f q.2.1 - f q.2.2) q.1 : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (continuous_inner.measurable.comp
              (((hf_meas.comp (measurable_fst.comp measurable_snd)).sub
                (hf_meas.comp (measurable_snd.comp measurable_snd))).prodMk measurable_fst))).mul
            measurable_const)
      have hm3 : Measurable (fun q : E n × (X × X) => ((Real.exp (-α * ‖q.1‖ ^ 2) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable.comp measurable_fst)
      exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw_bd _) (hw_bd _) (norm_nonneg _) hM) (Real.exp_pos _).le
  have hC_eq : ((∫ ξ : E n,
      ‖∫ x, w x * Complex.exp (((inner ℝ (f x) ξ : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
        Real.exp (-α * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      (((Real.pi / α) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        ∫ p : X × X,
          (w p.1 * starRingEnd ℂ (w p.2)) *
            ((Real.exp (-‖f p.1 - f p.2‖ ^ 2 / (4 * α)) : ℝ) : ℂ) ∂(μ.prod μ) := by
    have hofR : ((∫ ξ : E n,
        ‖∫ x, w x * Complex.exp (((inner ℝ (f x) ξ : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
          Real.exp (-α * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
        ∫ ξ : E n, ((‖∫ x, w x * Complex.exp (((inner ℝ (f x) ξ : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
          Real.exp (-α * ‖ξ‖ ^ 2) : ℝ) : ℂ) :=
      (integral_ofReal (f := fun ξ : E n =>
        ‖∫ x, w x * Complex.exp (((inner ℝ (f x) ξ : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
          Real.exp (-α * ‖ξ‖ ^ 2))).symm
    rw [hofR]
    simp_rw [hsq_eq]
    rw [integral_integral_swap hint_joint, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hpull : ∫ ξ : E n,
        (w p.1 * starRingEnd ℂ (w p.2)) *
          Complex.exp (((inner ℝ (f p.1 - f p.2) ξ : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-α * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
        (w p.1 * starRingEnd ℂ (w p.2)) *
          ∫ ξ : E n,
            Complex.exp (((inner ℝ (f p.1 - f p.2) ξ : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-α * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => by ring)
    dsimp only
    rw [hpull, integral_cexp_inner_mul_exp_neg_sq hα (f p.1 - f p.2), Complex.ofReal_mul]
    ring
  have hRe := congrArg Complex.re hC_eq
  rw [Complex.ofReal_re] at hRe
  rw [hRe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hprod_rhs : ∫ x, ∫ y, ‖w x‖ * ‖w y‖ * Real.exp (-‖f x - f y‖ ^ 2 / (4 * α)) ∂μ ∂μ =
      ∫ p : X × X, ‖w p.1‖ * ‖w p.2‖ * Real.exp (-‖f p.1 - f p.2‖ ^ 2 / (4 * α)) ∂(μ.prod μ) := by
    refine (integral_prod (fun p : X × X =>
      ‖w p.1‖ * ‖w p.2‖ * Real.exp (-‖f p.1 - f p.2‖ ^ 2 / (4 * α))) ?_).symm
    refine (integrable_const (M * M)).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (((hw_meas.norm.comp measurable_fst).mul (hw_meas.norm.comp measurable_snd)).mul
        (Real.continuous_exp.measurable.comp
          ((((hf_meas.comp measurable_fst).sub (hf_meas.comp measurable_snd)).norm.pow_const 2).neg.div_const
            (4 * α)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      calc ‖w p.1‖ * ‖w p.2‖ * Real.exp (-‖f p.1 - f p.2‖ ^ 2 / (4 * α))
          ≤ ‖w p.1‖ * ‖w p.2‖ * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by
              exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)
        _ ≤ M * M := by rw [mul_one]; exact mul_le_mul (hw_bd _) (hw_bd _) (norm_nonneg _) hM
  rw [hprod_rhs]
  calc (∫ p : X × X, (w p.1 * starRingEnd ℂ (w p.2)) *
          ((Real.exp (-‖f p.1 - f p.2‖ ^ 2 / (4 * α)) : ℝ) : ℂ) ∂(μ.prod μ)).re
      ≤ ‖∫ p : X × X, (w p.1 * starRingEnd ℂ (w p.2)) *
          ((Real.exp (-‖f p.1 - f p.2‖ ^ 2 / (4 * α)) : ℝ) : ℂ) ∂(μ.prod μ)‖ :=
        Complex.re_le_norm _
    _ ≤ ∫ p : X × X, ‖(w p.1 * starRingEnd ℂ (w p.2)) *
          ((Real.exp (-‖f p.1 - f p.2‖ ^ 2 / (4 * α)) : ℝ) : ℂ)‖ ∂(μ.prod μ) :=
        norm_integral_le_integral_norm _
    _ = ∫ p : X × X, ‖w p.1‖ * ‖w p.2‖ * Real.exp (-‖f p.1 - f p.2‖ ^ 2 / (4 * α)) ∂(μ.prod μ) := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only
        rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]

lemma lintegral_comp_smul_E {n : ℕ} {c : ℝ} (hc : c ≠ 0) (f : E n → ℝ≥0∞) :
    ∫⁻ B : E n, f (c • B) = ENNReal.ofReal (|c| ^ (-(n : ℝ))) * ∫⁻ ζ : E n, f ζ := by
  let e : E n ≃ᵐ E n :=
    { toFun := fun B => c • B
      invFun := fun ζ => c⁻¹ • ζ
      left_inv := fun B => inv_smul_smul₀ hc B
      right_inv := fun ζ => smul_inv_smul₀ hc ζ
      measurable_toFun := (continuous_const.smul continuous_id).measurable
      measurable_invFun := (continuous_const.smul continuous_id).measurable }
  have hdim : Module.finrank ℝ (E n) = n := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, Fintype.card_fin]
  have hmap : Measure.map e (volume : Measure (E n)) =
      ENNReal.ofReal (|c| ^ (-(n : ℝ))) • (volume : Measure (E n)) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = (fun x : E n => c • x) ⁻¹' s := rfl
    rw [hpre, Measure.addHaar_preimage_smul _ hc, hdim]
    congr 2
    rw [abs_inv, abs_pow, Real.rpow_neg (abs_nonneg c), Real.rpow_natCast]
  calc ∫⁻ B : E n, f (c • B)
      = ∫⁻ ζ : E n, f ζ ∂(Measure.map e volume) := (lintegral_map_equiv f e).symm
    _ = ∫⁻ ζ : E n, f ζ ∂(ENNReal.ofReal (|c| ^ (-(n : ℝ))) • volume) := by rw [hmap]
    _ = ENNReal.ofReal (|c| ^ (-(n : ℝ))) * ∫⁻ ζ : E n, f ζ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- Summability of `exp(-β n²) * (n + 1)^d` for `β > 0, d ≥ 0`. -/
lemma summable_exp_neg_sq_mul_rpow {β d : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) :
    Summable (fun n : ℕ => Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d) := by
  -- Compare with geometric series (1/2)^n for large n
  have htend : Tendsto (fun n : ℕ => Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d * (2 : ℝ) ^ n)
      atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, 0 ≤ Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d * (2 : ℝ) ^ n :=
      fun _ => by positivity
    -- Bound ((n+1)^d) * 2^n ≤ exp(C * n) while exp(-β n²) beats exp(C n)
    have hle : ∀ n : ℕ, Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d * (2 : ℝ) ^ n ≤
        Real.exp (-β * (n : ℝ) ^ 2 + (d + Real.log 2) * (n : ℝ)) := fun n => by
      have h1 : ((n : ℝ) + 1) ^ d ≤ Real.exp (d * (n : ℝ)) := by
        have hstep : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
        calc ((n : ℝ) + 1) ^ d ≤ (Real.exp (n : ℝ)) ^ d :=
              Real.rpow_le_rpow (by positivity) hstep hd
          _ = Real.exp (d * (n : ℝ)) := by rw [← Real.exp_mul]; ring_nf
      have h2 : (2 : ℝ) ^ n = Real.exp (Real.log 2 * (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h2]
      calc Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d * Real.exp (Real.log 2 * (n : ℝ))
          ≤ Real.exp (-β * (n : ℝ) ^ 2) * Real.exp (d * (n : ℝ)) * Real.exp (Real.log 2 * (n : ℝ)) := by
            gcongr
        _ = Real.exp (-β * (n : ℝ) ^ 2 + (d + Real.log 2) * (n : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    refine squeeze_zero hbound hle ?_
    refine Real.tendsto_exp_atBot.comp ?_
    refine tendsto_atBot_mono' atTop ?_
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (⌈(d + Real.log 2 + 1) / β⌉₊)] with n hn
    have hge : (d + Real.log 2 + 1) / β ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hmul : d + Real.log 2 + 1 ≤ β * (n : ℝ) := by
      have := (div_le_iff₀ hβ).mp hge; linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    change -β * (n : ℝ) ^ 2 + (d + Real.log 2) * (n : ℝ) ≤ -(n : ℝ)
    nlinarith
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => ((2 : ℝ)⁻¹) ^ n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [Real.norm_of_nonneg (by positivity), inv_pow]
  have hle' : Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d * (2 : ℝ) ^ n ≤ 1 := hn.le
  exact ((le_div_iff₀ h2pos).mpr (by linarith)).trans_eq (one_div _)

/-- Frostman Gaussian decay integral bound: for any `Frost μ s K` on a metric space,
`∫ exp(-c dist(x, y)² / r²) dμ(y) ≤ C(s, c) * K * r^s`. -/
lemma lintegral_exp_neg_sq_le_frost {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ) (μ : Measure X), 0 ≤ K → Frost μ s K →
      ∀ (x : X) (r : ℝ), 0 < r →
        ∫⁻ y, ENNReal.ofReal (Real.exp (-c * dist x y ^ 2 / r ^ 2)) ∂μ ≤
          ENNReal.ofReal (C * K * r ^ s) := by
  set S : ℝ := ∑' n : ℕ, Real.exp (-c * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ s
  have hS_sum := summable_exp_neg_sq_mul_rpow hc hs
  have hS_pos : 0 < S := by
    have h0 : 0 < Real.exp (-c * ((0 : ℕ) : ℝ) ^ 2) * (((0 : ℕ) : ℝ) + 1) ^ s := by positivity
    exact h0.trans_le (hS_sum.le_tsum 0 fun _ _ => by positivity)
  refine ⟨S, hS_pos, fun K μ hK hF x r hr => ?_⟩
  let A : ℕ → Set X := fun n => {y | (n : ℝ) * r ≤ dist x y ∧ dist x y < ((n : ℝ) + 1) * r}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n => by
    have hcd : Continuous (fun y : X => dist x y) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ => by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm x y₁, dist_comm x y₂]
        exact abs_dist_sub_le y₁ y₂ x).continuous
    exact (measurableSet_le measurable_const hcd.measurable).inter
      (measurableSet_lt hcd.measurable measurable_const)
  have hcov : (univ : Set X) = ⋃ n : ℕ, A n := by
    ext y; simp only [mem_univ, mem_iUnion, true_iff, A, Set.mem_ofPred_eq]
    refine ⟨⌊dist x y / r⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (div_nonneg (dist_nonneg (x := x) (y := y)) hr.le)
      exact (le_div_iff₀ hr).mp this
    · have := Nat.lt_floor_add_one (dist x y / r)
      exact (div_lt_iff₀ hr).mp this
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (-c * dist x y ^ 2 / r ^ 2)) ∂μ
      = ∫⁻ y in ⋃ n : ℕ, A n, ENNReal.ofReal (Real.exp (-c * dist x y ^ 2 / r ^ 2)) ∂μ := by
        rw [← hcov, Measure.restrict_univ]
    _ ≤ ∑' n : ℕ, ∫⁻ y in A n, ENNReal.ofReal (Real.exp (-c * dist x y ^ 2 / r ^ 2)) ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
          μ (Metric.closedBall x (((n : ℝ) + 1) * r)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hpt : ∀ y ∈ A n,
            ENNReal.ofReal (Real.exp (-c * dist x y ^ 2 / r ^ 2)) ≤
              ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) := fun y hy => by
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hsq : ((n : ℝ) * r) ^ 2 ≤ dist x y ^ 2 :=
            pow_le_pow_left₀ (by positivity) hy.1 2
          have hdiv : (n : ℝ) ^ 2 ≤ dist x y ^ 2 / r ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hr)]; linarith [mul_pow (n : ℝ) r 2]
          have hmul := mul_le_mul_of_nonneg_left hdiv hc.le
          have heq : -c * dist x y ^ 2 / r ^ 2 = -(c * (dist x y ^ 2 / r ^ 2)) := by ring
          rw [heq]; linarith
        have hsub : A n ⊆ Metric.closedBall x (((n : ℝ) + 1) * r) := fun y hy => by
          rw [Metric.mem_closedBall, dist_comm]; exact hy.2.le
        calc ∫⁻ y in A n, ENNReal.ofReal (Real.exp (-c * dist x y ^ 2 / r ^ 2)) ∂μ
            ≤ ∫⁻ _y in A n, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) ∂μ :=
              setLIntegral_mono_ae' (hA_meas n) (ae_of_all _ fun y hy => hpt y hy)
          _ = ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) * μ (A n) := by
              rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
                μ (Metric.closedBall x (((n : ℝ) + 1) * r)) := by
              gcongr
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ s * (K * r ^ s)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hball := hF x (((n : ℝ) + 1) * r) (by positivity)
        calc ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) * μ (Metric.closedBall x (((n : ℝ) + 1) * r))
            ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
                ENNReal.ofReal (K * (((n : ℝ) + 1) * r) ^ s) := by gcongr
          _ = ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2) * (K * (((n : ℝ) + 1) * r) ^ s)) := by
              rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          _ = ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ s * (K * r ^ s)) := by
              congr 1; rw [Real.mul_rpow (by positivity) hr.le]; ring
    _ = ENNReal.ofReal (S * K * r ^ s) := by
        have hsum_scaled : Summable (fun n : ℕ =>
            Real.exp (-c * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ s * (K * r ^ s)) :=
          hS_sum.mul_right (K * r ^ s)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_scaled,
          tsum_mul_right, mul_assoc]

/-- Exact 1D Laplace–Cauchy integral: `∫_ℝ exp(-t |ξ|) cos(a ξ) dξ = 2 t⁻¹ (1 + (a / t)² )⁻¹`. -/
lemma integral_exp_neg_abs_mul_cos {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ ξ : ℝ, Real.exp (-t * |ξ|) * Real.cos (a * ξ) =
      2 * t⁻¹ * (1 + (a / t) ^ 2)⁻¹ := by
  have hden : 0 < t ^ 2 + a ^ 2 := by positivity
  -- Compute ∫_0^∞ exp(-t ξ) cos(a ξ) dξ = t / (t² + a²) via FTC
  let F : ℝ → ℝ := fun ξ =>
    -Real.exp (-t * ξ) * (t * Real.cos (a * ξ) - a * Real.sin (a * ξ)) / (t ^ 2 + a ^ 2)
  have hderiv : ∀ ξ : ℝ, HasDerivAt F (Real.exp (-t * ξ) * Real.cos (a * ξ)) ξ := fun ξ => by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-t * u)) (-t * Real.exp (-t * ξ)) ξ := by
      have := ((hasDerivAt_id ξ).const_mul (-t)).exp
      simpa [mul_comm, mul_one] using this
    have h2 : HasDerivAt (fun u : ℝ => t * Real.cos (a * u) - a * Real.sin (a * u))
        (t * (-Real.sin (a * ξ) * a) - a * (Real.cos (a * ξ) * a)) ξ := by
      have hc : HasDerivAt (fun u : ℝ => t * Real.cos (a * u)) (t * (-Real.sin (a * ξ) * a)) ξ := by
        simpa [mul_one] using (((hasDerivAt_id ξ).const_mul a).cos).const_mul t
      have hs : HasDerivAt (fun u : ℝ => a * Real.sin (a * u)) (a * (Real.cos (a * ξ) * a)) ξ := by
        simpa [mul_one] using (((hasDerivAt_id ξ).const_mul a).sin).const_mul a
      exact hc.sub hs
    have h3 := (h1.neg.mul h2).div_const (t ^ 2 + a ^ 2)
    convert h3 using 1
    dsimp only [Pi.neg_apply, Pi.mul_apply]
    field_simp [hden.ne']
    ring
  have hint_pos : IntegrableOn (fun ξ : ℝ => Real.exp (-t * ξ) * Real.cos (a * ξ)) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun ξ : ℝ => Real.exp (-t * ξ)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hbd : ∀ ξ : ℝ, 0 ≤ ‖F ξ‖ := fun _ => norm_nonneg _
    have hle : ∀ ξ : ℝ, ‖F ξ‖ ≤ Real.exp (-t * ξ) * ((t + |a|) / (t ^ 2 + a ^ 2)) := fun ξ => by
      rw [Real.norm_eq_abs]
      dsimp only [F]
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hden,
        mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hden.le) (Real.exp_pos _).le
      calc |t * Real.cos (a * ξ) - a * Real.sin (a * ξ)|
          ≤ |t * Real.cos (a * ξ)| + |a * Real.sin (a * ξ)| := abs_sub _ _
        _ = t * |Real.cos (a * ξ)| + |a| * |Real.sin (a * ξ)| := by
            rw [abs_mul, abs_mul, abs_of_pos ht]
        _ ≤ t * 1 + |a| * 1 := by
            gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
        _ = t + |a| := by ring
    have h0 : Tendsto (fun ξ : ℝ => Real.exp (-t * ξ) * ((t + |a|) / (t ^ 2 + a ^ 2))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun ξ : ℝ => Real.exp (-t * ξ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa using hexp.mul_const ((t + |a|) / (t ^ 2 + a ^ 2))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero hbd hle h0)
  have hIoi : ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ) * Real.cos (a * ξ) = t / (t ^ 2 + a ^ 2) := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun ξ _ => hderiv ξ) hint_pos hlim
    rw [hftc]
    simp [F]; ring
  have hint_full : Integrable (fun ξ : ℝ => Real.exp (-t * |ξ|) * Real.cos (a * ξ)) volume := by
    have hIic : IntegrableOn (fun ξ : ℝ => Real.exp (-t * |ξ|) * Real.cos (a * ξ)) (Set.Iic 0) volume := by
      have hdom : IntegrableOn (fun ξ : ℝ => Real.exp (t * ξ)) (Set.Iic 0) volume :=
        integrableOn_exp_mul_Iic ht 0
      refine hdom.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Iic fun ξ hξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        show -t * |ξ| = t * ξ by rw [abs_of_nonpos hξ]; ring]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hIoi' : IntegrableOn (fun ξ : ℝ => Real.exp (-t * |ξ|) * Real.cos (a * ξ)) (Set.Ioi 0) volume :=
      hint_pos.congr_fun (fun ξ hξ => by rw [abs_of_pos hξ]) measurableSet_Ioi
    simpa [Set.Iic_union_Ioi] using hIic.union hIoi'
  have hsplit : ∫ ξ : ℝ, Real.exp (-t * |ξ|) * Real.cos (a * ξ) =
      (∫ ξ in Set.Iic (0 : ℝ), Real.exp (-t * |ξ|) * Real.cos (a * ξ)) +
      (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * |ξ|) * Real.cos (a * ξ)) := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1 h2)
      measurableSet_Ioi hint_full.integrableOn hint_full.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hpart1 : ∫ ξ in Set.Iic (0 : ℝ), Real.exp (-t * |ξ|) * Real.cos (a * ξ) =
      ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ) * Real.cos (a * ξ) := by
    have hsub := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun ξ : ℝ => Real.exp (-t * |ξ|) * Real.cos (a * ξ))
    simp only [neg_zero] at hsub
    rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    rw [abs_neg, abs_of_pos hξ, mul_neg, Real.cos_neg]
  have hpart2 : ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * |ξ|) * Real.cos (a * ξ) =
      ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ) * Real.cos (a * ξ) :=
    setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => by rw [abs_of_pos hξ]
  rw [hsplit, hpart1, hpart2, hIoi]
  field_simp [ht.ne', hden.ne']
  ring

/-- Supremum of the Cauchy-smoothed 1D projected mass per unit length at scale `t`. -/
def projSup (t : ℝ) (μ : Measure (Z 4 2))
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) : ℝ≥0∞ :=
  ⨆ u : ℝ, ENNReal.ofReal (t⁻¹ * ∫ z, (1 + ((slabProj Q w z - u) / t) ^ 2)⁻¹ ∂μ)

lemma continuous_slabProj_z (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) :
    Continuous (slabProj Q w) := by
  unfold slabProj
  have h1 : Continuous (fun z : Z 4 2 => (rot (j := 1) Q z.2) 1) :=
    ((continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
      (continuous_rot_pair.comp ((continuous_const (y := Q)).prodMk continuous_snd))
  have h2 : Continuous (fun z : Z 4 2 => inner ℝ (wRow w) z.1) :=
    continuous_const.inner continuous_fst
  exact h1.sub h2

lemma projSup_mono {t : ℝ} (ht : 0 < t) {μ ν : Measure (Z 4 2)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≤ ν)
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) :
    projSup t μ Q w ≤ projSup t ν Q w := by
  refine iSup_le fun u => le_iSup_of_le u (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_ν : Integrable (fun z : Z 4 2 => (1 + ((slabProj Q w z - u) / t) ^ 2)⁻¹) ν := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
    · have hc := continuous_slabProj_z Q w
      exact (Continuous.inv₀ (continuous_const.add (((hc.sub continuous_const).div_const t).pow 2))
        (fun z => (show (0 : ℝ) < 1 + ((slabProj Q w z - u) / t) ^ 2 by positivity).ne')).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((slabProj Q w z - u) / t)])
  exact integral_mono_measure hμν (ae_of_all _ fun _ => by positivity) hint_ν

lemma measurable_projSup {t : ℝ} (ht : 0 < t) (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] :
    Measurable (fun p : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 => projSup t μ p.1 p.2) := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    (⟨rfl⟩ : Topology.IsInducing
      (Subtype.val : Matrix.orthogonalGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).secondCountableTopology
  have : SecondCountableTopology (Mat 4 1) :=
    inferInstanceAs (SecondCountableTopology (Fin 1 → Fin 4 → ℝ))
  have heq_lint : ∀ (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (u : ℝ),
      ENNReal.ofReal (t⁻¹ * ∫ z, (1 + ((slabProj Q w z - u) / t) ^ 2)⁻¹ ∂μ) =
        ENNReal.ofReal t⁻¹ * ∫⁻ z, ENNReal.ofReal ((1 + ((slabProj Q w z - u) / t) ^ 2)⁻¹) ∂μ := by
    intro Q w u
    have hint : Integrable (fun z : Z 4 2 => (1 + ((slabProj Q w z - u) / t) ^ 2)⁻¹) μ := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
      · have hc := continuous_slabProj_z Q w
        exact (Continuous.inv₀ (continuous_const.add (((hc.sub continuous_const).div_const t).pow 2))
          (fun z => (show (0 : ℝ) < 1 + ((slabProj Q w z - u) / t) ^ 2 by positivity).ne')).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((slabProj Q w z - u) / t)])
    rw [ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
  have hcont_u : ∀ (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1),
      Continuous (fun u : ℝ =>
        ENNReal.ofReal (t⁻¹ * ∫ z, (1 + ((slabProj Q w z - u) / t) ^ 2)⁻¹ ∂μ)) := by
    intro Q w
    refine ENNReal.continuous_ofReal.comp (continuous_const.mul ?_)
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro u
      have hc := continuous_slabProj_z Q w
      exact (Continuous.inv₀ (continuous_const.add (((hc.sub continuous_const).div_const t).pow 2))
        (fun z => (show (0 : ℝ) < 1 + ((slabProj Q w z - u) / t) ^ 2 by positivity).ne')).aestronglyMeasurable
    · intro u
      filter_upwards with z
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((slabProj Q w z - u) / t)])
    · filter_upwards with z
      exact Continuous.inv₀ (continuous_const.add
        (((continuous_const.sub continuous_id).div_const t).pow 2))
        (fun u => (show (0 : ℝ) < 1 + ((slabProj Q w z - u) / t) ^ 2 by positivity).ne')
  have heq_rat : (fun p : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 => projSup t μ p.1 p.2) =
      fun p => ⨆ q : ℚ, ENNReal.ofReal t⁻¹ *
        ∫⁻ z, ENNReal.ofReal ((1 + ((slabProj p.1 p.2 z - (q : ℝ)) / t) ^ 2)⁻¹) ∂μ := by
    ext p
    refine le_antisymm ?_ (iSup_le fun q => by
      rw [← heq_lint p.1 p.2 (q : ℝ)]; exact le_iSup_of_le (q : ℝ) le_rfl)
    refine iSup_le fun u => ?_
    let f : ℝ → ℝ≥0∞ := fun v =>
      ENNReal.ofReal (t⁻¹ * ∫ z, (1 + ((slabProj p.1 p.2 z - v) / t) ^ 2)⁻¹ ∂μ)
    have hex : ∀ n : ℕ, ∃ q : ℚ, u - ((n : ℝ) + 1)⁻¹ < (q : ℝ) ∧ (q : ℝ) < u := fun n =>
      exists_rat_btwn (show u - ((n : ℝ) + 1)⁻¹ < u by
        have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith)
    let seq : ℕ → ℚ := fun n => (hex n).choose
    have hseq : Tendsto (fun n : ℕ => (seq n : ℝ)) atTop (𝓝 u) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by
          have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0)
        tendsto_const_nhds
        (fun n => (hex n).choose_spec.1.le)
        (fun n => (hex n).choose_spec.2.le)
    have hlim : Tendsto (fun n => f (seq n : ℝ)) atTop (𝓝 (f u)) :=
      ((hcont_u p.1 p.2).tendsto u).comp hseq
    exact le_of_tendsto hlim (Eventually.of_forall fun n => by
      rw [show f (seq n : ℝ) = ENNReal.ofReal t⁻¹ *
          ∫⁻ z, ENNReal.ofReal ((1 + ((slabProj p.1 p.2 z - (seq n : ℝ)) / t) ^ 2)⁻¹) ∂μ from
        heq_lint p.1 p.2 (seq n : ℝ)]
      exact le_iSup (fun q : ℚ => ENNReal.ofReal t⁻¹ *
        ∫⁻ z, ENNReal.ofReal ((1 + ((slabProj p.1 p.2 z - (q : ℝ)) / t) ^ 2)⁻¹) ∂μ) (seq n))
  rw [heq_rat]
  refine Measurable.iSup fun q => measurable_const.mul ?_
  have hm_joint : Measurable (fun r : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2 =>
      ENNReal.ofReal ((1 + ((slabProj r.1.1 r.1.2 r.2 - (q : ℝ)) / t) ^ 2)⁻¹)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Continuous.inv₀ (continuous_const.add (((continuous_slabProj.sub continuous_const).div_const t).pow 2))
        (fun r => (show (0 : ℝ) < 1 + ((slabProj r.1.1 r.1.2 r.2 - (q : ℝ)) / t) ^ 2 by positivity).ne')).measurable
  exact hm_joint.lintegral_prod_right'

/-- Exact Fourier upper bound for `projSup`:
`projSup t μ Q w ≤ (1 / 2) * ∫⁻ ξ, exp(-t |ξ|) * ‖charFun (μ.map (slabProj Q w)) ξ‖`. -/
lemma projSup_le_fourier {t : ℝ} (ht : 0 < t) (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) :
    projSup t μ Q w ≤
      ENNReal.ofReal (1 / 2) *
        ∫⁻ ξ : ℝ, ENNReal.ofReal (Real.exp (-t * |ξ|) * ‖charFun (μ.map (slabProj Q w)) ξ‖) := by
  have hmeas_sp : Measurable (slabProj Q w) := (continuous_slabProj_z Q w).measurable
  have hcf : ∀ ξ : ℝ, charFun (μ.map (slabProj Q w)) ξ =
      ∫ z, Complex.exp (((slabProj Q w z * ξ : ℝ) : ℂ) * Complex.I) ∂μ := fun ξ => by
    have hc : Continuous (fun x : ℝ => Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
    rw [charFun_apply, integral_map hmeas_sp.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hint_exp : Integrable (fun ξ : ℝ => Real.exp (-t * |ξ|)) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ => Real.exp (-t * |ξ|)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -t) (by linarith) 0).congr_fun
        (fun ξ hξ => by rw [abs_of_pos hξ]) measurableSet_Ioi
    have h2 : IntegrableOn (fun ξ : ℝ => Real.exp (-t * |ξ|)) (Set.Iic 0) volume :=
      (integrableOn_exp_mul_Iic (a := t) ht 0).congr_fun
        (fun ξ hξ => by dsimp only; congr 1; rw [abs_of_nonpos hξ]; ring) measurableSet_Iic
    simpa [Set.Iic_union_Ioi] using h2.union h1
  have hint_rhs : Integrable (fun ξ : ℝ =>
      Real.exp (-t * |ξ|) * ‖charFun (μ.map (slabProj Q w)) ξ‖) volume := by
    refine (hint_exp.mul_const (μ univ).toReal).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · have hc : Continuous (fun ξ : ℝ => charFun (μ.map (slabProj Q w)) ξ) := by
        have : IsFiniteMeasure (μ.map (slabProj Q w)) := Measure.isFiniteMeasure_map μ _
        exact continuous_charFun
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul hc.norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [hcf ξ]
      calc ‖∫ z, Complex.exp (((slabProj Q w z * ξ : ℝ) : ℂ) * Complex.I) ∂μ‖
          ≤ ∫ z, ‖Complex.exp (((slabProj Q w z * ξ : ℝ) : ℂ) * Complex.I)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ = (μ univ).toReal := by
            simp_rw [Complex.norm_exp_ofReal_mul_I]
            simp [Measure.real]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun _ => by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]
  refine iSup_le fun u => ENNReal.ofReal_le_ofReal ?_
  -- Use exact 1D Laplace-Cauchy identity and Fubini
  have hint_prod : Integrable (fun p : ℝ × Z 4 2 =>
      Real.exp (-t * |p.1|) * Real.cos ((slabProj Q w p.2 - u) * p.1)) (volume.prod μ) := by
    refine (hint_exp.comp_fst (ν := μ)).mono' ?_ (ae_of_all _ fun p => ?_)
    · have hsp : Continuous (fun p : ℝ × Z 4 2 => slabProj Q w p.2) :=
        (continuous_slabProj_z Q w).comp continuous_snd
      exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp continuous_fst))).mul
        (Real.continuous_cos.comp ((hsp.sub continuous_const).mul continuous_fst))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hlhs_eq : t⁻¹ * ∫ z, (1 + ((slabProj Q w z - u) / t) ^ 2)⁻¹ ∂μ =
      (1 / 2) * ∫ ξ : ℝ, Real.exp (-t * |ξ|) *
        (charFun (μ.map (slabProj Q w)) ξ * Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)).re := by
    have hpt : ∀ z : Z 4 2,
        t⁻¹ * (1 + ((slabProj Q w z - u) / t) ^ 2)⁻¹ =
          (1 / 2) * ∫ ξ : ℝ, Real.exp (-t * |ξ|) * Real.cos ((slabProj Q w z - u) * ξ) := fun z => by
      rw [integral_exp_neg_abs_mul_cos ht (slabProj Q w z - u)]; ring
    rw [← integral_const_mul]
    simp_rw [hpt, integral_const_mul]
    congr 1
    rw [← integral_integral_swap hint_prod]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [integral_const_mul]
    congr 1
    rw [hcf ξ, ← integral_mul_const]
    have hre : (∫ z, Complex.exp (((slabProj Q w z * ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I) ∂μ).re =
        ∫ z, (Complex.exp (((slabProj Q w z * ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)).re ∂μ := by
      have hint_c : Integrable (fun z : Z 4 2 =>
          Complex.exp (((slabProj Q w z * ξ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)) μ := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
        · have hsp := continuous_slabProj_z Q w
          exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (hsp.mul continuous_const)).mul continuous_const)).mul continuous_const).aestronglyMeasurable
        · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (Complex.reCLM.integral_comp_comm hint_c).symm
    rw [hre]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← Complex.exp_add]
    have harg : (((slabProj Q w z * ξ : ℝ) : ℂ) * Complex.I +
        ((-u * ξ : ℝ) : ℂ) * Complex.I) =
        (((slabProj Q w z - u) * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [hlhs_eq]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae ?_ hint_rhs (ae_of_all _ fun ξ => ?_)) (by norm_num)
  · refine hint_rhs.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · have hc : Continuous (fun ξ : ℝ => charFun (μ.map (slabProj Q w)) ξ) := by
        have : IsFiniteMeasure (μ.map (slabProj Q w)) := Measure.isFiniteMeasure_map μ _
        exact continuous_charFun
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        (Complex.continuous_re.comp (hc.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc |(charFun (μ.map (slabProj Q w)) ξ * Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)).re|
          ≤ ‖charFun (μ.map (slabProj Q w)) ξ * Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖charFun (μ.map (slabProj Q w)) ξ‖ := by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc (charFun (μ.map (slabProj Q w)) ξ * Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)).re
        ≤ ‖charFun (μ.map (slabProj Q w)) ξ * Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)‖ :=
          Complex.re_le_norm _
      _ = ‖charFun (μ.map (slabProj Q w)) ξ‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### Section 4: Spatial cube grid, parameter box partition, and dyadic binning -/

/-- Integer lattice index for half-open spatial cubes in `Z 4 2 = E 4 × E 2`. -/
abbrev CubeIdx := (Fin 4 → ℤ) × (Fin 2 → ℤ)

/-- Half-open cube of side `l` indexed by `c : CubeIdx`. -/
def cubeSet (l : ℝ) (c : CubeIdx) : Set (Z 4 2) :=
  {z | (∀ i : Fin 4, (c.1 i : ℝ) * l ≤ z.1 i ∧ z.1 i < ((c.1 i : ℝ) + 1) * l) ∧
       (∀ j : Fin 2, (c.2 j : ℝ) * l ≤ z.2 j ∧ z.2 j < ((c.2 j : ℝ) + 1) * l)}

/-- Center of `cubeSet l c`. -/
def cubeCenter (l : ℝ) (c : CubeIdx) : Z 4 2 :=
  (WithLp.toLp 2 (fun i : Fin 4 => ((c.1 i : ℝ) + 1 / 2) * l),
   WithLp.toLp 2 (fun j : Fin 2 => ((c.2 j : ℝ) + 1 / 2) * l))

lemma measurableSet_cubeSet (l : ℝ) (c : CubeIdx) : MeasurableSet (cubeSet l c) := by
  unfold cubeSet
  have h1 : MeasurableSet {z : Z 4 2 | ∀ i : Fin 4, (c.1 i : ℝ) * l ≤ z.1 i ∧ z.1 i < ((c.1 i : ℝ) + 1) * l} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    rw [Set.ofPred_and]
    exact (measurableSet_le measurable_const
        (((continuous_apply i).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).measurable.comp measurable_fst)).inter
      (measurableSet_lt
        (((continuous_apply i).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).measurable.comp measurable_fst)
        measurable_const)
  have h2 : MeasurableSet {z : Z 4 2 | ∀ j : Fin 2, (c.2 j : ℝ) * l ≤ z.2 j ∧ z.2 j < ((c.2 j : ℝ) + 1) * l} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    rw [Set.ofPred_and]
    exact (measurableSet_le measurable_const
        (((continuous_apply j).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).measurable.comp measurable_snd)).inter
      (measurableSet_lt
        (((continuous_apply j).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).measurable.comp measurable_snd)
        measurable_const)
  exact h1.inter h2

lemma cubeSet_subset_closedBall {l : ℝ} (hl : 0 < l) (c : CubeIdx) :
    cubeSet l c ⊆ Metric.closedBall (cubeCenter l c) l := by
  intro z hz
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hl.le, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 4, ‖(z.1 - (cubeCenter l c).1) i‖ ^ 2 ≤ ∑ _i : Fin 4, (l / 2) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hi := hz.1 i
      have hdiff : |(z.1 - (cubeCenter l c).1) i| ≤ l / 2 := by
        change |z.1 i - ((c.1 i : ℝ) + 1 / 2) * l| ≤ l / 2
        rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg ((z.1 - (cubeCenter l c).1) i), sq_abs ((z.1 - (cubeCenter l c).1) i)]
    calc _ ≤ ∑ _i : Fin 4, (l / 2) ^ 2 := hsum
      _ = l ^ 2 := by simp; ring
  · rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hl.le, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : Fin 2, ‖(z.2 - (cubeCenter l c).2) j‖ ^ 2 ≤ ∑ _j : Fin 2, (l / 2) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hj := hz.2 j
      have hdiff : |(z.2 - (cubeCenter l c).2) j| ≤ l / 2 := by
        change |z.2 j - ((c.2 j : ℝ) + 1 / 2) * l| ≤ l / 2
        rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg ((z.2 - (cubeCenter l c).2) j), sq_abs ((z.2 - (cubeCenter l c).2) j)]
    calc _ ≤ ∑ _j : Fin 2, (l / 2) ^ 2 := hsum
      _ = l ^ 2 / 2 := by simp; ring
      _ ≤ l ^ 2 := by nlinarith [sq_nonneg l]

lemma cubeSet_disjoint {l : ℝ} (hl : 0 < l) {c₁ c₂ : CubeIdx} (hne : c₁ ≠ c₂) :
    Disjoint (cubeSet l c₁) (cubeSet l c₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  apply hne
  ext i
  · have h1 := hz1.1 i
    have h2 := hz2.1 i
    have hlt1 : (c₁.1 i : ℝ) < (c₂.1 i : ℝ) + 1 := by nlinarith
    have hlt2 : (c₂.1 i : ℝ) < (c₁.1 i : ℝ) + 1 := by nlinarith
    have hi1 : c₁.1 i < c₂.1 i + 1 := by exact_mod_cast hlt1
    have hi2 : c₂.1 i < c₁.1 i + 1 := by exact_mod_cast hlt2
    omega
  · have h1 := hz1.2 i
    have h2 := hz2.2 i
    have hlt1 : (c₁.2 i : ℝ) < (c₂.2 i : ℝ) + 1 := by nlinarith
    have hlt2 : (c₂.2 i : ℝ) < (c₁.2 i : ℝ) + 1 := by nlinarith
    have hi1 : c₁.2 i < c₂.2 i + 1 := by exact_mod_cast hlt1
    have hi2 : c₂.2 i < c₁.2 i + 1 := by exact_mod_cast hlt2
    omega

/-- Finite set of cube indices covering `closedBall (0 : Z 4 2) R` at side `l`. -/
def activeCubes (R l : ℝ) : Finset CubeIdx :=
  let N : ℤ := (⌈R / l⌉₊ : ℤ) + 1
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-N) N) ×ˢ
  (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-N) N)

lemma closedBall_subset_biUnion_activeCubes {R l : ℝ} (_hR : 0 ≤ R) (hl : 0 < l) :
    Metric.closedBall (0 : Z 4 2) R ⊆ ⋃ c ∈ activeCubes R l, cubeSet l c := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hz
  set c : CubeIdx := (fun i => ⌊z.1 i / l⌋, fun j => ⌊z.2 j / l⌋)
  refine Set.mem_biUnion (x := c) ?_ ?_
  · simp only [activeCubes, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    have hcoord_bd : ∀ x : ℝ, |x| ≤ R →
        -((⌈R / l⌉₊ : ℤ) + 1) ≤ ⌊x / l⌋ ∧ ⌊x / l⌋ ≤ (⌈R / l⌉₊ : ℤ) + 1 := fun x hx => by
      have hdiv : |x / l| ≤ R / l := by rw [abs_div, abs_of_pos hl]; exact div_le_div_of_nonneg_right hx hl.le
      have hceil : R / l ≤ (⌈R / l⌉₊ : ℝ) := Nat.le_ceil _
      have h1 : -((⌈R / l⌉₊ : ℝ) + 1) ≤ (⌊x / l⌋ : ℝ) := by
        have := Int.lt_floor_add_one (x / l)
        linarith [(abs_le.mp hdiv).1]
      have h2 : (⌊x / l⌋ : ℝ) ≤ (⌈R / l⌉₊ : ℝ) + 1 := by
        have := Int.floor_le (x / l)
        linarith [(abs_le.mp hdiv).2]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    constructor
    · intro i
      have hi : |z.1 i| ≤ R := (PiLp.norm_apply_le z.1 i).trans hz.1
      exact hcoord_bd (z.1 i) hi
    · intro j
      have hj : |z.2 j| ≤ R := (PiLp.norm_apply_le z.2 j).trans hz.2
      exact hcoord_bd (z.2 j) hj
  · constructor
    · intro i
      have h1 := Int.floor_le (z.1 i / l)
      have h2 := Int.lt_floor_add_one (z.1 i / l)
      exact ⟨(le_div_iff₀ hl).mp h1, (div_lt_iff₀ hl).mp h2⟩
    · intro j
      have h1 := Int.floor_le (z.2 j / l)
      have h2 := Int.lt_floor_add_one (z.2 j / l)
      exact ⟨(le_div_iff₀ hl).mp h1, (div_lt_iff₀ hl).mp h2⟩

/-! #### Parameter box grid on `O(2) × box 4 1 (2 * b)` -/

def nPhi (b_band : ℝ) : ℕ := max 1 ⌈2 * Real.pi / b_band⌉₊
def nW (b b_band : ℝ) : ℕ := max 1 ⌈4 * b / b_band⌉₊

lemma nPhi_pos (b_band : ℝ) : 0 < nPhi b_band := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
lemma nW_pos (b b_band : ℝ) : 0 < nW b b_band := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

def phiStep (b_band : ℝ) : ℝ := 2 * Real.pi / (nPhi b_band : ℝ)
def wStep (b b_band : ℝ) : ℝ := 4 * b / (nW b b_band : ℝ)

lemma phiStep_pos (b_band : ℝ) : 0 < phiStep b_band := by
  unfold phiStep; have := nPhi_pos b_band; positivity

lemma phiStep_le {b_band : ℝ} (hb : 0 < b_band) : phiStep b_band ≤ b_band := by
  unfold phiStep
  have hn : 2 * Real.pi / b_band ≤ (nPhi b_band : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 * Real.pi / b_band⌉₊)
  have hnp : (0 : ℝ) < (nPhi b_band : ℝ) := by exact_mod_cast nPhi_pos b_band
  rw [div_le_iff₀ hnp]
  have := (div_le_iff₀ hb).mp hn
  linarith

lemma phiStep_ge {b_band : ℝ} (hb : 0 < b_band) (hb2 : b_band ≤ 2) :
    b_band / 2 ≤ phiStep b_band := by
  unfold phiStep
  have hge1 : 1 ≤ 2 * Real.pi / b_band := by
    rw [le_div_iff₀ hb]; linarith [Real.pi_gt_three]
  have hceil_le : (⌈2 * Real.pi / b_band⌉₊ : ℝ) ≤ 2 * (2 * Real.pi / b_band) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * Real.pi / b_band by positivity)
    linarith
  have hn_le : (nPhi b_band : ℝ) ≤ 2 * (2 * Real.pi / b_band) := by
    unfold nPhi
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) hceil_le
  have hnp : (0 : ℝ) < (nPhi b_band : ℝ) := by exact_mod_cast nPhi_pos b_band
  rw [div_le_div_iff₀ (by norm_num) hnp]
  have := mul_le_mul_of_nonneg_left hn_le hb.le
  rw [show b_band * (2 * (2 * Real.pi / b_band)) = 4 * Real.pi by field_simp; ring] at this
  linarith

lemma wStep_pos {b : ℝ} (hb : 0 < b) (b_band : ℝ) : 0 < wStep b b_band := by
  unfold wStep; have := nW_pos b b_band; positivity

lemma wStep_le {b b_band : ℝ} (_hb : 0 < b) (hbb : 0 < b_band) :
    wStep b b_band ≤ b_band := by
  unfold wStep
  have hn : 4 * b / b_band ≤ (nW b b_band : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈4 * b / b_band⌉₊)
  have hnp : (0 : ℝ) < (nW b b_band : ℝ) := by exact_mod_cast nW_pos b b_band
  rw [div_le_iff₀ hnp]
  have := (div_le_iff₀ hbb).mp hn
  linarith

lemma wStep_ge {b b_band : ℝ} (hb : 0 < b) (hbb : 0 < b_band) (hbb2 : b_band ≤ 2) :
    min (1 / 2) (2 * b) * b_band ≤ wStep b b_band := by
  unfold wStep
  have hnp : (0 : ℝ) < (nW b b_band : ℝ) := by exact_mod_cast nW_pos b b_band
  by_cases h1 : 1 ≤ 4 * b / b_band
  · have hceil : (⌈4 * b / b_band⌉₊ : ℝ) ≤ 2 * (4 * b / b_band) := by
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * b / b_band by positivity)
      linarith
    have hn_le : (nW b b_band : ℝ) ≤ 2 * (4 * b / b_band) := by
      unfold nW; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) hceil
    have hstep : b_band / 2 ≤ 4 * b / (nW b b_band : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hnp]
      have := mul_le_mul_of_nonneg_left hn_le hbb.le
      rw [show b_band * (2 * (4 * b / b_band)) = 8 * b by field_simp; ring] at this
      linarith
    calc min (1 / 2) (2 * b) * b_band ≤ (1 / 2) * b_band :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hbb.le
      _ = b_band / 2 := by ring
      _ ≤ 4 * b / (nW b b_band : ℝ) := hstep
  · push Not at h1
    have hceil : ⌈4 * b / b_band⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast h1.le)
    have hn1 : nW b b_band = 1 := by unfold nW; omega
    rw [hn1, Nat.cast_one, div_one]
    calc min (1 / 2) (2 * b) * b_band ≤ (2 * b) * b_band :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hbb.le
      _ ≤ (2 * b) * 2 := by nlinarith
      _ = 4 * b := by ring

/-- Explicit measurable inverse of `rot2` from `O(2)` into `Bool × [0, 2π)`. -/
def rot2Inv (Q : Matrix.orthogonalGroup (Fin 2) ℝ) : Bool × ℝ :=
  let c := (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  let s := (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  let a := (⟨c, s⟩ : ℂ).arg
  let φ := if 0 ≤ a then a else a + 2 * Real.pi
  let det := (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * s - (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * c
  -- Note: rot2 false φ has det = -sin² - cos² = -1, rot2 true φ has det = +1
  (0 ≤ det, φ)

lemma measurable_rot2Inv : Measurable rot2Inv := by
  unfold rot2Inv
  have hentry : ∀ i j : Fin 2, Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      (Q : Matrix (Fin 2) (Fin 2) ℝ) i j) := fun i j => by
    have hc : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
        (Q : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)
    exact hc.measurable
  have hdet : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0) :=
    ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hb : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      decide (0 ≤ (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
        (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0)) := by
    intro s _
    have hs_eq : s = ∅ ∨ s = {false} ∨ s = {true} ∨ s = univ := by
      by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
      · right; right; right; ext b; cases b <;> simp [hf, ht]
      · right; left; ext b; cases b <;> simp [hf, ht]
      · right; right; left; ext b; cases b <;> simp [hf, ht]
      · left; ext b; cases b <;> simp [hf, ht]
    rcases hs_eq with rfl | rfl | rfl | rfl
    · simp
    · have : (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
          decide (0 ≤ (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
            (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0)) ⁻¹' {false} =
          {Q : Matrix.orthogonalGroup (Fin 2) ℝ |
            (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
            (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 < 0} := by
        ext Q; simp
      rw [this]; exact measurableSet_lt hdet measurable_const
    · have : (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
          decide (0 ≤ (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
            (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0)) ⁻¹' {true} =
          {Q : Matrix.orthogonalGroup (Fin 2) ℝ |
            0 ≤ (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
            (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0} := by
        ext Q; simp
      rw [this]; exact measurableSet_le measurable_const hdet
    · rw [Set.preimage_univ]; exact MeasurableSet.univ
  have hz_eq : (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      (⟨(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1⟩ : ℂ)) =
      fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => ((Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) +
        ((Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) * Complex.I := by
    funext Q; apply Complex.ext <;> simp
  have hz : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      (⟨(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1⟩ : ℂ)) := by
    rw [hz_eq]
    exact (Complex.continuous_ofReal.measurable.comp (hentry 1 0)).add
      ((Complex.continuous_ofReal.measurable.comp (hentry 1 1)).mul measurable_const)
  have harg : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      (⟨(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1⟩ : ℂ).arg) :=
    Complex.measurable_arg.comp hz
  have hphi : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      if 0 ≤ (⟨(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1⟩ : ℂ).arg
      then (⟨(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1⟩ : ℂ).arg
      else (⟨(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1⟩ : ℂ).arg + 2 * Real.pi) :=
    Measurable.ite (measurableSet_le measurable_const harg) harg (harg.add measurable_const)
  exact hb.prodMk hphi

lemma rot2Inv_rot2 (ε : Bool) {φ : ℝ} (hφ : φ ∈ Set.Ico 0 (2 * Real.pi)) :
    rot2Inv (rot2 ε φ) = (ε, φ) := by
  have hrow1 := rot2_row1 ε φ
  have hinv : (((rot2L ε φ)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (rot2LMat ε φ)ᵀ := rfl
  have h00 : (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = if ε then Real.sin φ else -Real.sin φ := by
    change (swapO2Mat * (((rot2L ε φ)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = _
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]; cases ε <;> simp [swapO2Mat, rot2LMat]
  have h01 : (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = if ε then -Real.cos φ else Real.cos φ := by
    change (swapO2Mat * (((rot2L ε φ)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 = _
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]; cases ε <;> simp [swapO2Mat, rot2LMat]
  have hdet : (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      if ε then 1 else -1 := by
    rw [h00, h01, hrow1.1, hrow1.2]
    cases ε <;> simp <;> nlinarith [Real.sin_sq_add_cos_sq φ]
  have hz : (⟨Real.cos φ, Real.sin φ⟩ : ℂ) = Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
  have harg_eq : (if 0 ≤ (⟨Real.cos φ, Real.sin φ⟩ : ℂ).arg
      then (⟨Real.cos φ, Real.sin φ⟩ : ℂ).arg
      else (⟨Real.cos φ, Real.sin φ⟩ : ℂ).arg + 2 * Real.pi) = φ := by
    rw [hz]
    by_cases hpi : φ ≤ Real.pi
    · have ha : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I).arg = φ :=
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [hφ.1, Real.pi_pos], hpi⟩
      rw [ha, ite_eq_left_iff]; intro h; exact absurd hφ.1 h
    · push Not at hpi
      have ha : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I).arg = φ - 2 * Real.pi := by
        have hcos : Complex.cos (φ : ℂ) = Complex.cos ((φ - 2 * Real.pi : ℝ) : ℂ) := by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, Real.cos_sub_two_pi]
        have hsin : Complex.sin (φ : ℂ) = Complex.sin ((φ - 2 * Real.pi : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.sin_sub_two_pi]
        rw [hcos, hsin]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [hφ.2]⟩
      rw [ha, ite_eq_right_iff.mpr (by intro h; linarith [hφ.2])]; ring
  ext
  · change decide (0 ≤ (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 0) = ε
    rw [hdet]; cases ε <;> simp
  · change (if 0 ≤ (⟨(rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 1⟩ : ℂ).arg
      then (⟨(rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 1⟩ : ℂ).arg
      else (⟨(rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (rot2 ε φ : Matrix (Fin 2) (Fin 2) ℝ) 1 1⟩ : ℂ).arg + 2 * Real.pi) = φ
    rw [hrow1.1, hrow1.2, harg_eq]

lemma rot2_rot2Inv (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    rot2 (rot2Inv Q).1 (rot2Inv Q).2 = Q ∧ (rot2Inv Q).2 ∈ Set.Ico 0 (2 * Real.pi) := by
  obtain ⟨ε, φ, hφ, rfl⟩ := rot2_surj Q
  rw [rot2Inv_rot2 ε hφ]
  exact ⟨rfl, hφ⟩

/-- Finite index type for parameter boxes `Ω` covering `O(2) × box 4 1 (2 * b)`. -/
abbrev OmegaIdx (b b_band : ℝ) :=
  Bool × Fin (nPhi b_band) × (Fin 4 → Fin (nW b b_band))

def omegaPhiSet (b_band : ℝ) (iφ : Fin (nPhi b_band)) : Set ℝ :=
  Set.Ico ((iφ : ℝ) * phiStep b_band) (((iφ : ℝ) + 1) * phiStep b_band)

def omegaPhiCenter {b b_band : ℝ} (ω : OmegaIdx b b_band) : ℝ :=
  (ω.2.1 : ℝ) * phiStep b_band

def omegaWCoordSet (b b_band : ℝ) (k : Fin (nW b b_band)) : Set ℝ :=
  if k.val + 1 = nW b b_band
  then Set.Icc (-2 * b + (k : ℝ) * wStep b b_band) (2 * b)
  else Set.Ico (-2 * b + (k : ℝ) * wStep b b_band) (-2 * b + ((k : ℝ) + 1) * wStep b b_band)

def omegaWSet {b b_band : ℝ} (ω : OmegaIdx b b_band) : Set (Mat 4 1) :=
  {w : Mat 4 1 | ∀ j : Fin 4, w 0 j ∈ omegaWCoordSet b b_band (ω.2.2 j)}

def omegaWCenter {b b_band : ℝ} (ω : OmegaIdx b b_band) : Mat 4 1 :=
  Matrix.of fun (_ : Fin 1) (j : Fin 4) => -2 * b + (ω.2.2 j : ℝ) * wStep b b_band

def omegaQSet {b b_band : ℝ} (ω : OmegaIdx b b_band) :
    Set (Matrix.orthogonalGroup (Fin 2) ℝ) :=
  {Q | (rot2Inv Q).1 = ω.1 ∧ (rot2Inv Q).2 ∈ omegaPhiSet b_band ω.2.1}

lemma measurableSet_omegaQSet {b b_band : ℝ} (ω : OmegaIdx b b_band) :
    MeasurableSet (omegaQSet ω) := by
  have h1 : MeasurableSet {Q : Matrix.orthogonalGroup (Fin 2) ℝ | (rot2Inv Q).1 = ω.1} :=
    (measurable_fst.comp measurable_rot2Inv) (measurableSet_singleton ω.1)
  have h2 : MeasurableSet {Q : Matrix.orthogonalGroup (Fin 2) ℝ | (rot2Inv Q).2 ∈ omegaPhiSet b_band ω.2.1} :=
    (measurable_snd.comp measurable_rot2Inv) measurableSet_Ico
  exact h1.inter h2

lemma measurableSet_omegaWSet {b b_band : ℝ} (ω : OmegaIdx b b_band) :
    MeasurableSet (omegaWSet ω) := by
  unfold omegaWSet
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  have hm : Measurable (fun w : Mat 4 1 => w 0 j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply (0 : Fin 1))
  refine hm ?_
  unfold omegaWCoordSet
  split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]

lemma omegaWCenter_mem_box {b b_band : ℝ} (hb : 0 < b) (ω : OmegaIdx b b_band) :
    omegaWCenter ω ∈ box 4 1 (2 * b) := by
  intro i j; fin_cases i
  change |-2 * b + (ω.2.2 j : ℝ) * wStep b b_band| ≤ 2 * b
  have hws : 0 < wStep b b_band := wStep_pos hb b_band
  have hk_le : (ω.2.2 j : ℝ) ≤ (nW b b_band : ℝ) := by exact_mod_cast (ω.2.2 j).isLt.le
  have hmul : (ω.2.2 j : ℝ) * wStep b b_band ≤ 4 * b := by
    unfold wStep
    have hnp : (0 : ℝ) < (nW b b_band : ℝ) := by exact_mod_cast nW_pos b b_band
    calc (ω.2.2 j : ℝ) * (4 * b / (nW b b_band : ℝ))
        ≤ (nW b b_band : ℝ) * (4 * b / (nW b b_band : ℝ)) := by gcongr
      _ = 4 * b := mul_div_cancel₀ _ hnp.ne'
  rw [abs_le]; constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (ω.2.2 j).val) hws.le]

lemma omegaPhiCenter_mem {b b_band : ℝ} (ω : OmegaIdx b b_band) :
    omegaPhiCenter ω ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  unfold omegaPhiCenter
  have hps : 0 < phiStep b_band := phiStep_pos b_band
  have hnp : (0 : ℝ) < (nPhi b_band : ℝ) := by exact_mod_cast nPhi_pos b_band
  have hk_le : (ω.2.1 : ℝ) ≤ (nPhi b_band : ℝ) := by exact_mod_cast ω.2.1.isLt.le
  constructor
  · positivity
  · unfold phiStep
    calc (ω.2.1 : ℝ) * (2 * Real.pi / (nPhi b_band : ℝ))
        ≤ (nPhi b_band : ℝ) * (2 * Real.pi / (nPhi b_band : ℝ)) := by gcongr
      _ = 2 * Real.pi := mul_div_cancel₀ _ hnp.ne'

lemma omegaWSet_subset_box {b b_band : ℝ} (hb : 0 < b) (ω : OmegaIdx b b_band) :
    omegaWSet ω ⊆ box 4 1 (2 * b) := by
  intro w hw i j; fin_cases i
  have hj := hw j
  unfold omegaWCoordSet at hj
  have hws := wStep_pos hb b_band
  have hnp : (0 : ℝ) < (nW b b_band : ℝ) := by exact_mod_cast nW_pos b b_band
  split_ifs at hj with hlast
  · change |w 0 j| ≤ 2 * b
    rw [abs_le]
    exact ⟨by linarith [hj.1, mul_nonneg (Nat.cast_nonneg (ω.2.2 j).val) hws.le], hj.2⟩
  · have hk1 : ((ω.2.2 j : ℝ) + 1) ≤ (nW b b_band : ℝ) := by
      have : (ω.2.2 j).val + 1 ≤ nW b b_band := (ω.2.2 j).isLt
      exact_mod_cast this
    have htop : -2 * b + ((ω.2.2 j : ℝ) + 1) * wStep b b_band ≤ 2 * b := by
      unfold wStep
      have : ((ω.2.2 j : ℝ) + 1) * (4 * b / (nW b b_band : ℝ)) ≤
          (nW b b_band : ℝ) * (4 * b / (nW b b_band : ℝ)) := by gcongr
      rw [mul_div_cancel₀ _ hnp.ne'] at this; linarith
    change |w 0 j| ≤ 2 * b
    rw [abs_le]
    exact ⟨by linarith [hj.1, mul_nonneg (Nat.cast_nonneg (ω.2.2 j).val) hws.le], by linarith [hj.2]⟩

lemma omega_dist_bounds {b b_band : ℝ} (hb : 0 < b) (hbb : 0 < b_band)
    (ω : OmegaIdx b b_band) {Q : Matrix.orthogonalGroup (Fin 2) ℝ} {w : Mat 4 1}
    (hQ : Q ∈ omegaQSet ω) (hw : w ∈ omegaWSet ω) :
    |(rot2Inv Q).2 - omegaPhiCenter ω| ≤ b_band ∧
    ‖wRow w - wRow (omegaWCenter ω)‖ ≤ 2 * b_band := by
  constructor
  · have h1 := hQ.2.1
    have h2 := hQ.2.2
    have hps : phiStep b_band ≤ b_band := phiStep_le hbb
    rw [abs_of_nonneg (by unfold omegaPhiCenter; linarith)]
    unfold omegaPhiCenter; linarith
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    have hws : wStep b b_band ≤ b_band := wStep_le hb hbb
    have hnp : (0 : ℝ) < (nW b b_band : ℝ) := by exact_mod_cast nW_pos b b_band
    have hsum : ∑ j : Fin 4, ‖(wRow w - wRow (omegaWCenter ω)) j‖ ^ 2 ≤ ∑ _j : Fin 4, b_band ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hj := hw j
      have hdiff : |(wRow w - wRow (omegaWCenter ω)) j| ≤ b_band := by
        change |w 0 j - (-2 * b + (ω.2.2 j : ℝ) * wStep b b_band)| ≤ b_band
        unfold omegaWCoordSet at hj
        split_ifs at hj with hlast
        · have heq : -2 * b + ((ω.2.2 j : ℝ) + 1) * wStep b b_band = 2 * b := by
            unfold wStep
            have hk : (ω.2.2 j : ℝ) + 1 = (nW b b_band : ℝ) := by exact_mod_cast hlast
            rw [hk, mul_div_cancel₀ _ hnp.ne']; ring
          rw [abs_of_nonneg (by linarith [hj.1])]
          linarith [hj.2, heq]
        · rw [abs_of_nonneg (by linarith [hj.1])]
          linarith [hj.2]
      nlinarith [abs_nonneg ((wRow w - wRow (omegaWCenter ω)) j), sq_abs ((wRow w - wRow (omegaWCenter ω)) j)]
    calc _ ≤ ∑ _j : Fin 4, b_band ^ 2 := hsum
      _ = (2 * b_band) ^ 2 := by simp; ring

/-- Partition of `O(2) × box 4 1 (2 * b)` by `omegaQSet ω ×ˢ omegaWSet ω`. -/
lemma lintegral_sum_omega {b b_band : ℝ} (hb : 0 < b)
    (F : Matrix.orthogonalGroup (Fin 2) ℝ → Mat 4 1 → ℝ≥0∞)
    (hF : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 => F u.1 u.2)) :
    ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), F Q w ∂volume ∂haarO 2 =
      ∑ ω : OmegaIdx b b_band, ∫⁻ Q in omegaQSet ω, ∫⁻ w in omegaWSet ω, F Q w ∂volume ∂haarO 2 := by
  -- First partition Q by (ε, iφ), then partition w ∈ box 4 1 (2 * b) by iw
  have hQ_part : ∀ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
      ∃! p : Bool × Fin (nPhi b_band), (rot2Inv Q).1 = p.1 ∧ (rot2Inv Q).2 ∈ omegaPhiSet b_band p.2 := by
    intro Q
    have hmem := (rot2_rot2Inv Q).2
    have hps := phiStep_pos b_band
    have hlt_n : ⌊(rot2Inv Q).2 / phiStep b_band⌋₊ < nPhi b_band := by
      have hdiv : (rot2Inv Q).2 / phiStep b_band < (nPhi b_band : ℝ) := by
        unfold phiStep
        have hnp : (0 : ℝ) < (nPhi b_band : ℝ) := by exact_mod_cast nPhi_pos b_band
        rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [hmem.2]
      exact (Nat.floor_lt (div_nonneg hmem.1 hps.le)).mpr hdiv
    refine ⟨((rot2Inv Q).1, ⟨⌊(rot2Inv Q).2 / phiStep b_band⌋₊, hlt_n⟩), ⟨rfl, ?_, ?_⟩, ?_⟩
    · exact (le_div_iff₀ hps).mp (Nat.floor_le (div_nonneg hmem.1 hps.le))
    · exact (div_lt_iff₀ hps).mp (Nat.lt_floor_add_one _)
    · rintro ⟨ε', iφ'⟩ ⟨hε, hlo, hhi⟩
      ext
      · exact hε.symm
      · change iφ'.val = ⌊(rot2Inv Q).2 / phiStep b_band⌋₊
        have h1 : (iφ'.val : ℝ) ≤ (rot2Inv Q).2 / phiStep b_band := (le_div_iff₀ hps).mpr hlo
        have h2 : (rot2Inv Q).2 / phiStep b_band < (iφ'.val : ℝ) + 1 := (div_lt_iff₀ hps).mpr hhi
        exact ((Nat.floor_eq_iff (div_nonneg hmem.1 hps.le)).mpr ⟨h1, h2⟩).symm
  have hW_coord_part : ∀ x ∈ Set.Icc (-2 * b) (2 * b),
      ∃! k : Fin (nW b b_band), x ∈ omegaWCoordSet b b_band k := by
    intro x hx
    have hws := wStep_pos hb b_band
    have hnp : (0 : ℝ) < (nW b b_band : ℝ) := by exact_mod_cast nW_pos b b_band
    by_cases htop : x = 2 * b
    · subst htop
      let klast : Fin (nW b b_band) := ⟨nW b b_band - 1, Nat.sub_lt (nW_pos b b_band) Nat.one_pos⟩
      have hlast : klast.val + 1 = nW b b_band := Nat.sub_add_cancel (nW_pos b b_band)
      refine ⟨klast, ?_, ?_⟩
      · dsimp only [omegaWCoordSet]
        rw [ite_eq_left_iff.mpr (fun h => absurd hlast h)]
        refine ⟨?_, le_rfl⟩
        have hk_le : (klast.val : ℝ) ≤ (nW b b_band : ℝ) := by exact_mod_cast klast.isLt.le
        unfold wStep
        have : (klast.val : ℝ) * (4 * b / (nW b b_band : ℝ)) ≤
            (nW b b_band : ℝ) * (4 * b / (nW b b_band : ℝ)) := by gcongr
        rw [mul_div_cancel₀ _ hnp.ne'] at this; linarith
      · intro k hk
        unfold omegaWCoordSet at hk
        split_ifs at hk with hkl
        · ext; omega
        · exfalso
          have hk1 : (k.val : ℝ) + 1 ≤ (nW b b_band : ℝ) := by exact_mod_cast k.isLt
          have hle : -2 * b + ((k.val : ℝ) + 1) * wStep b b_band ≤ 2 * b := by
            unfold wStep
            have : ((k.val : ℝ) + 1) * (4 * b / (nW b b_band : ℝ)) ≤
                (nW b b_band : ℝ) * (4 * b / (nW b b_band : ℝ)) := by gcongr
            rw [mul_div_cancel₀ _ hnp.ne'] at this; linarith
          linarith [hk.2]
    · have hlt_top : x < 2 * b := lt_of_le_of_ne hx.2 htop
      have hdiv : (x + 2 * b) / wStep b b_band < (nW b b_band : ℝ) := by
        unfold wStep
        rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * b)]
        nlinarith
      have hlt_n : ⌊(x + 2 * b) / wStep b b_band⌋₊ < nW b b_band :=
        (Nat.floor_lt (div_nonneg (show 0 ≤ x + 2 * b by linarith [hx.1]) hws.le)).mpr hdiv
      let k0 : Fin (nW b b_band) := ⟨⌊(x + 2 * b) / wStep b b_band⌋₊, hlt_n⟩
      have hk0_lo : -2 * b + (k0.val : ℝ) * wStep b b_band ≤ x := by
        have := (le_div_iff₀ hws).mp (Nat.floor_le (div_nonneg (show 0 ≤ x + 2 * b by linarith [hx.1]) hws.le))
        linarith
      have hk0_hi : x < -2 * b + ((k0.val : ℝ) + 1) * wStep b b_band := by
        have := (div_lt_iff₀ hws).mp (Nat.lt_floor_add_one ((x + 2 * b) / wStep b b_band))
        linarith
      refine ⟨k0, ?_, ?_⟩
      · dsimp only [omegaWCoordSet]; split_ifs <;> [exact ⟨hk0_lo, hx.2⟩; exact ⟨hk0_lo, hk0_hi⟩]
      · intro k hk
        unfold omegaWCoordSet at hk
        have hlo : (k.val : ℝ) ≤ (x + 2 * b) / wStep b b_band := by
          rw [le_div_iff₀ hws]
          split_ifs at hk <;> linarith [hk.1]
        have hhi : (x + 2 * b) / wStep b b_band < (k.val : ℝ) + 1 := by
          rw [div_lt_iff₀ hws]
          split_ifs at hk with hkl
          · have hkeq : (k.val : ℝ) + 1 = (nW b b_band : ℝ) := by exact_mod_cast hkl
            unfold wStep; rw [hkeq, mul_div_cancel₀ _ hnp.ne']; linarith
          · linarith [hk.2]
        ext; exact ((Nat.floor_eq_iff (div_nonneg (show 0 ≤ x + 2 * b by linarith [hx.1]) hws.le)).mpr ⟨hlo, hhi⟩).symm
  let Wset : (Fin 4 → Fin (nW b b_band)) → Set (Mat 4 1) :=
    fun iw => omegaWSet (false, ⟨0, nPhi_pos b_band⟩, iw)
  let Qset : Bool × Fin (nPhi b_band) → Set (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    fun p => omegaQSet (b := b) (b_band := b_band) (p.1, p.2, fun _ => ⟨0, nW_pos b b_band⟩)
  have hW_union : box 4 1 (2 * b) = ⋃ iw : Fin 4 → Fin (nW b b_band), Wset iw := by
    ext w
    simp only [mem_iUnion, Wset, omegaWSet, Set.mem_ofPred_eq]
    constructor
    · intro hw
      have hmem : ∀ j : Fin 4, w 0 j ∈ Set.Icc (-2 * b) (2 * b) := fun j =>
        ⟨by linarith [(abs_le.mp (hw 0 j)).1], (abs_le.mp (hw 0 j)).2⟩
      exact ⟨fun j => (hW_coord_part (w 0 j) (hmem j)).choose,
        fun j => (hW_coord_part (w 0 j) (hmem j)).choose_spec.1⟩
    · rintro ⟨iw, hiw⟩
      exact omegaWSet_subset_box hb (false, ⟨0, nPhi_pos b_band⟩, iw) hiw
  have hW_disj : Pairwise (Function.onFun Disjoint Wset) := by
    intro iw₁ iw₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro w hw1 hw2
    apply hne; funext j
    have hmem : w 0 j ∈ Set.Icc (-2 * b) (2 * b) :=
      ⟨by linarith [(abs_le.mp (omegaWSet_subset_box hb (false, ⟨0, nPhi_pos b_band⟩, iw₁) hw1 0 j)).1],
       (abs_le.mp (omegaWSet_subset_box hb (false, ⟨0, nPhi_pos b_band⟩, iw₁) hw1 0 j)).2⟩
    exact (hW_coord_part (w 0 j) hmem).unique (hw1 j) (hw2 j)
  have hQ_union : (univ : Set (Matrix.orthogonalGroup (Fin 2) ℝ)) =
      ⋃ p : Bool × Fin (nPhi b_band), Qset p := by
    ext Q; simp only [mem_univ, mem_iUnion, Qset, omegaQSet, Set.mem_ofPred_eq, true_iff]
    exact ⟨(hQ_part Q).choose, (hQ_part Q).choose_spec.1⟩
  have hQ_disj : Pairwise (Function.onFun Disjoint Qset) := by
    intro p₁ p₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro Q hQ1 hQ2
    exact hne ((hQ_part Q).unique hQ1 hQ2)
  have hW_split : ∀ Q, ∫⁻ w in box 4 1 (2 * b), F Q w ∂volume =
      ∑ iw : Fin 4 → Fin (nW b b_band), ∫⁻ w in Wset iw, F Q w ∂volume := fun Q => by
    rw [hW_union, lintegral_iUnion (fun iw => measurableSet_omegaWSet _) hW_disj, tsum_fintype]
  simp_rw [hW_split]
  conv_lhs => rw [← Measure.restrict_univ (μ := haarO 2), hQ_union,
    lintegral_iUnion (fun p => measurableSet_omegaQSet _) hQ_disj, tsum_fintype]
  have hswap : ∀ p : Bool × Fin (nPhi b_band),
      ∫⁻ Q in Qset p, (∑ iw : Fin 4 → Fin (nW b b_band), ∫⁻ w in Wset iw, F Q w ∂volume) ∂haarO 2 =
      ∑ iw : Fin 4 → Fin (nW b b_band),
        ∫⁻ Q in omegaQSet (b := b) (b_band := b_band) (p.1, p.2, iw),
          ∫⁻ w in omegaWSet (b := b) (b_band := b_band) (p.1, p.2, iw), F Q w ∂volume ∂haarO 2 := fun p => by
    have hfin_sum : ∀ (S : Finset (Fin 4 → Fin (nW b b_band))),
        ∫⁻ Q in Qset p, (∑ iw ∈ S, ∫⁻ w in Wset iw, F Q w ∂volume) ∂haarO 2 =
        ∑ iw ∈ S, ∫⁻ Q in Qset p, ∫⁻ w in Wset iw, F Q w ∂volume ∂haarO 2 := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [lintegral_add_left (hF.lintegral_prod_right'), ih]
    exact hfin_sum Finset.univ
  have hswap_sum : ∑ p : Bool × Fin (nPhi b_band),
      ∫⁻ Q in Qset p, (∑ iw : Fin 4 → Fin (nW b b_band), ∫⁻ w in Wset iw, F Q w ∂volume) ∂haarO 2 =
      ∑ p : Bool × Fin (nPhi b_band), ∑ iw : Fin 4 → Fin (nW b b_band),
        ∫⁻ Q in omegaQSet (b := b) (b_band := b_band) (p.1, p.2, iw),
          ∫⁻ w in omegaWSet (b := b) (b_band := b_band) (p.1, p.2, iw), F Q w ∂volume ∂haarO 2 :=
    Finset.sum_congr rfl fun p _ => hswap p
  rw [hswap_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Fintype.sum_prod_type]

/-! #### Dyadic binning by local slab mass -/

/-- Normalized slab mass inside `cubeSet l c` centered at `x` with slab width `t`. -/
def slabMass (ρ : Measure (Z 4 2)) (s l t : ℝ) (c : CubeIdx) (φ : ℝ) (w : E 4)
    (x : Z 4 2) : ℝ :=
  (ρ (cubeSet l c ∩ {y : Z 4 2 | |slabDot φ w (y - x)| ≤ t})).toReal / l ^ s

lemma measurable_slabMass (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (s l t : ℝ) (c : CubeIdx) (φ : ℝ) (w : E 4) :
    Measurable (slabMass ρ s l t c φ w) := by
  unfold slabMass
  refine (ENNReal.measurable_toReal.comp ?_).div_const (l ^ s)
  have hS : MeasurableSet {p : Z 4 2 × Z 4 2 | p.2 ∈ cubeSet l c ∧ |slabDot φ w (p.2 - p.1)| ≤ t} := by
    have h1 : MeasurableSet {p : Z 4 2 × Z 4 2 | p.2 ∈ cubeSet l c} :=
      measurable_snd (measurableSet_cubeSet l c)
    have hcont : Continuous (fun p : Z 4 2 × Z 4 2 => |slabDot φ w (p.2 - p.1)|) := by
      unfold slabDot
      exact ((continuous_const.inner ((continuous_snd.comp continuous_snd).sub
        (continuous_snd.comp continuous_fst))).sub
        (continuous_const.inner ((continuous_fst.comp continuous_snd).sub
          (continuous_fst.comp continuous_fst)))).abs
    exact h1.inter (measurableSet_le hcont.measurable measurable_const)
  have hsec := Measurable.lintegral_prod_right' (ν := ρ)
    (f := fun p : Z 4 2 × Z 4 2 => ({q : Z 4 2 × Z 4 2 | q.2 ∈ cubeSet l c ∧ |slabDot φ w (q.2 - q.1)| ≤ t}).indicator 1 p)
    (measurable_one.indicator hS)
  have heq : (fun x : Z 4 2 => ρ (cubeSet l c ∩ {y : Z 4 2 | |slabDot φ w (y - x)| ≤ t})) =
      fun x => ∫⁻ y, ({q : Z 4 2 × Z 4 2 | q.2 ∈ cubeSet l c ∧ |slabDot φ w (q.2 - q.1)| ≤ t}).indicator 1 (x, y) ∂ρ := by
    funext x
    have hset : {y : Z 4 2 | (x, y) ∈ {q : Z 4 2 × Z 4 2 | q.2 ∈ cubeSet l c ∧ |slabDot φ w (q.2 - q.1)| ≤ t}} =
        cubeSet l c ∩ {y : Z 4 2 | |slabDot φ w (y - x)| ≤ t} := rfl
    have hmeas_y : MeasurableSet (cubeSet l c ∩ {y : Z 4 2 | |slabDot φ w (y - x)| ≤ t}) := by
      rw [← hset]; exact measurable_prodMk_left hS
    rw [← lintegral_indicator_one hmeas_y]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ cubeSet l c ∩ {y' : Z 4 2 | |slabDot φ w (y' - x)| ≤ t}
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show (x, y) ∈ _ from hy)]; rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show (x, y) ∉ _ from hy)]
  rw [heq]
  exact hsec

/-- Dyadic bin threshold `τ_j = K * 2^(-j)`. -/
def binTau (K : ℝ) (j : ℕ) : ℝ := K * (2 : ℝ) ^ (-(j : ℤ))

lemma binTau_pos {K : ℝ} (hK : 0 < K) (j : ℕ) : 0 < binTau K j := by
  unfold binTau; positivity

/-- Bin `j` subset inside `cubeSet l c`. -/
def binSet (ρ : Measure (Z 4 2)) (s K l t : ℝ) (c : CubeIdx) (φ : ℝ) (w : E 4)
    (j : ℕ) : Set (Z 4 2) :=
  cubeSet l c ∩ {x : Z 4 2 | binTau K j / 2 < slabMass ρ s l t c φ w x ∧
    slabMass ρ s l t c φ w x ≤ binTau K j}

lemma measurableSet_binSet (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (s K l t : ℝ) (c : CubeIdx) (φ : ℝ) (w : E 4) (j : ℕ) :
    MeasurableSet (binSet ρ s K l t c φ w j) := by
  unfold binSet
  have hm := measurable_slabMass ρ s l t c φ w
  exact (measurableSet_cubeSet l c).inter
    ((measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const))

/-- The bin-`j` restricted measure `λ_{Ω, j}` across all active cubes. -/
def binMeasure (ρ : Measure (Z 4 2)) (R s K l t : ℝ) (φ : ℝ) (w : E 4)
    (j : ℕ) : Measure (Z 4 2) :=
  ρ.restrict (⋃ c ∈ activeCubes R l, binSet ρ s K l t c φ w j)

lemma binMeasure_le (ρ : Measure (Z 4 2)) (R s K l t : ℝ) (φ : ℝ) (w : E 4) (j : ℕ) :
    binMeasure ρ R s K l t φ w j ≤ ρ :=
  Measure.restrict_le_self

lemma isFiniteMeasure_binMeasure (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (R s K l t : ℝ) (φ : ℝ) (w : E 4) (j : ℕ) :
    IsFiniteMeasure (binMeasure ρ R s K l t φ w j) :=
  isFiniteMeasure_of_le ρ (binMeasure_le ρ R s K l t φ w j)

lemma measure_slabMass_zero (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    {s l t : ℝ} (hl : 0 < l) (ht : 0 < t) (c : CubeIdx) (φ : ℝ) (w : E 4) :
    ρ (cubeSet l c ∩ {x : Z 4 2 | slabMass ρ s l t c φ w x = 0}) = 0 := by
  set Z0 := cubeSet l c ∩ {x : Z 4 2 | slabMass ρ s l t c φ w x = 0}
  have hcov : Z0 ⊆ ⋃ n : ℤ, Z0 ∩ {x : Z 4 2 | (n : ℝ) * (t / 2) ≤ slabDot φ w x ∧
      slabDot φ w x < ((n : ℝ) + 1) * (t / 2)} := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⌊slabDot φ w x / (t / 2)⌋, hx, ?_, ?_⟩
    · exact (le_div_iff₀ (half_pos ht)).mp (Int.floor_le _)
    · exact (div_lt_iff₀ (half_pos ht)).mp (Int.lt_floor_add_one _)
  refine le_antisymm ?_ zero_le
  calc ρ Z0 ≤ ρ (⋃ n : ℤ, Z0 ∩ {x : Z 4 2 | (n : ℝ) * (t / 2) ≤ slabDot φ w x ∧
          slabDot φ w x < ((n : ℝ) + 1) * (t / 2)}) := measure_mono hcov
    _ ≤ ∑' n : ℤ, ρ (Z0 ∩ {x : Z 4 2 | (n : ℝ) * (t / 2) ≤ slabDot φ w x ∧
          slabDot φ w x < ((n : ℝ) + 1) * (t / 2)}) := measure_iUnion_le _
    _ = 0 := by
        refine ENNReal.tsum_eq_zero.mpr fun n => ?_
        set S_n := Z0 ∩ {x : Z 4 2 | (n : ℝ) * (t / 2) ≤ slabDot φ w x ∧
          slabDot φ w x < ((n : ℝ) + 1) * (t / 2)}
        rcases Set.eq_empty_or_nonempty S_n with hemp | ⟨x₀, hx₀⟩
        · rw [hemp, measure_empty]
        · have hsub : S_n ⊆ cubeSet l c ∩ {y : Z 4 2 | |slabDot φ w (y - x₀)| ≤ t} := by
            intro y hy
            refine ⟨hy.1.1, ?_⟩
            have hlin : slabDot φ w (y - x₀) = slabDot φ w y - slabDot φ w x₀ := by
              unfold slabDot; simp [inner_sub_right]; ring
            change |slabDot φ w (y - x₀)| ≤ t
            rw [hlin, abs_le]
            exact ⟨by linarith [hy.2.1, hx₀.2.2], by linarith [hy.2.2, hx₀.2.1]⟩
          have h0_mass : slabMass ρ s l t c φ w x₀ = 0 := hx₀.1.2
          unfold slabMass at h0_mass
          have hl_pos : (0 : ℝ) < l ^ s := Real.rpow_pos_of_pos hl s
          have htoReal0 : (ρ (cubeSet l c ∩ {y : Z 4 2 | |slabDot φ w (y - x₀)| ≤ t})).toReal = 0 := by
            rwa [div_eq_zero_iff, or_iff_left hl_pos.ne'] at h0_mass
          have hmeas0 : ρ (cubeSet l c ∩ {y : Z 4 2 | |slabDot φ w (y - x₀)| ≤ t}) = 0 :=
            (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top ρ _)
          exact le_antisymm ((measure_mono hsub).trans hmeas0.le) zero_le

/-- Every point of `ρ` falls in a unique dyadic bin `j : ℕ`, so `ρ = Measure.sum (binMeasure ...)`. -/
lemma measure_eq_sum_binMeasure (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    {R s K l t : ℝ} (hR : 0 ≤ R) (hK : 0 < K) (hl : 0 < l) (ht : 0 < t)
    (hsupp : ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) (hF : Frost ρ s K) (φ : ℝ) (w : E 4) :
    ρ = Measure.sum (fun j : ℕ => binMeasure ρ R s K l t φ w j) := by
  let B : ℕ → Set (Z 4 2) := fun j => ⋃ c ∈ activeCubes R l, binSet ρ s K l t c φ w j
  have hB_meas : ∀ j : ℕ, MeasurableSet (B j) := fun j =>
    Finset.measurableSet_biUnion _ fun c _ => measurableSet_binSet ρ s K l t c φ w j
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro j₁ j₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases Set.mem_iUnion₂.mp hx1 with ⟨c₁, _, h1⟩
    rcases Set.mem_iUnion₂.mp hx2 with ⟨c₂, _, h2⟩
    have hc : c₁ = c₂ := by
      by_contra hnc
      exact Set.disjoint_left.mp (cubeSet_disjoint hl hnc) h1.1 h2.1
    subst hc
    have hm1 : binTau K j₁ / 2 < slabMass ρ s l t c₁ φ w x ∧ slabMass ρ s l t c₁ φ w x ≤ binTau K j₁ := h1.2
    have hm2 : binTau K j₂ / 2 < slabMass ρ s l t c₁ φ w x ∧ slabMass ρ s l t c₁ φ w x ≤ binTau K j₂ := h2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : binTau K j₂ ≤ binTau K j₁ / 2 := by
        unfold binTau
        have hstep : (2 : ℝ) ^ (-(j₂ : ℤ)) ≤ (2 : ℝ) ^ (-(j₁ : ℤ)) / 2 := by
          have : (2 : ℝ) ^ (-(j₁ : ℤ)) / 2 = (2 : ℝ) ^ (-(j₁ : ℤ) - 1) := by
            rw [zpow_sub₀ (by norm_num), zpow_one]
          rw [this]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        nlinarith
      linarith [hm1.1, hm2.2]
    · have hle : binTau K j₁ ≤ binTau K j₂ / 2 := by
        unfold binTau
        have hstep : (2 : ℝ) ^ (-(j₁ : ℤ)) ≤ (2 : ℝ) ^ (-(j₂ : ℤ)) / 2 := by
          have : (2 : ℝ) ^ (-(j₂ : ℤ)) / 2 = (2 : ℝ) ^ (-(j₂ : ℤ) - 1) := by
            rw [zpow_sub₀ (by norm_num), zpow_one]
          rw [this]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        nlinarith
      linarith [hm2.1, hm1.2]
  have hcompl0 : ρ (⋃ j : ℕ, B j)ᶜ = 0 := by
    have hsub : (⋃ j : ℕ, B j)ᶜ ⊆ (Metric.closedBall (0 : Z 4 2) R)ᶜ ∪
        ⋃ c ∈ activeCubes R l, cubeSet l c ∩ {x : Z 4 2 | slabMass ρ s l t c φ w x = 0} := by
      intro x hx
      by_cases hball : x ∈ Metric.closedBall (0 : Z 4 2) R
      · right
        have hcov := closedBall_subset_biUnion_activeCubes hR hl hball
        rcases Set.mem_iUnion₂.mp hcov with ⟨c, hc_mem, hx_c⟩
        refine Set.mem_iUnion₂.mpr ⟨c, hc_mem, hx_c, ?_⟩
        by_contra hne0
        have hm_pos : 0 < slabMass ρ s l t c φ w x := by
          have hnn : 0 ≤ slabMass ρ s l t c φ w x := by unfold slabMass; positivity
          exact lt_of_le_of_ne hnn (Ne.symm hne0)
        have hm_le_K : slabMass ρ s l t c φ w x ≤ K := by
          unfold slabMass
          have hhl : 0 < l ^ s := Real.rpow_pos_of_pos hl s
          rw [div_le_iff₀ hhl]
          have h1 : ρ (cubeSet l c ∩ {y | |slabDot φ w (y - x)| ≤ t}) ≤
              ρ (Metric.closedBall (cubeCenter l c) l) :=
            measure_mono (Set.inter_subset_left.trans (cubeSet_subset_closedBall hl c))
          have h2 : ρ (Metric.closedBall (cubeCenter l c) l) ≤ ENNReal.ofReal (K * l ^ s) :=
            hF (cubeCenter l c) l hl
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans h2)
        have hratio_ge : 1 ≤ K / slabMass ρ s l t c φ w x := (one_le_div hm_pos).mpr hm_le_K
        set j : ℕ := ⌊Real.logb 2 (K / slabMass ρ s l t c φ w x)⌋₊
        have hlog_nn : 0 ≤ Real.logb 2 (K / slabMass ρ s l t c φ w x) :=
          Real.logb_nonneg (by norm_num) hratio_ge
        have hj1 : (j : ℝ) ≤ Real.logb 2 (K / slabMass ρ s l t c φ w x) := Nat.floor_le hlog_nn
        have hj2 : Real.logb 2 (K / slabMass ρ s l t c φ w x) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have hpow1 : (2 : ℝ) ^ (j : ℝ) ≤ K / slabMass ρ s l t c φ w x := by
          calc (2 : ℝ) ^ (j : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (K / slabMass ρ s l t c φ w x)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hj1
            _ = K / slabMass ρ s l t c φ w x := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
        have hpow2 : K / slabMass ρ s l t c φ w x < (2 : ℝ) ^ ((j : ℝ) + 1) := by
          calc K / slabMass ρ s l t c φ w x = (2 : ℝ) ^ (Real.logb 2 (K / slabMass ρ s l t c φ w x)) :=
                (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
            _ < (2 : ℝ) ^ ((j : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hj2
        have hx_in : x ∈ binSet ρ s K l t c φ w j := by
          refine ⟨hx_c, ?_, ?_⟩
          · unfold binTau
            have h2p : (2 : ℝ) ^ ((j : ℝ) + 1) = (2 : ℝ) ^ (j : ℤ) * 2 := by
              rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one, zpow_natCast]
            rw [h2p] at hpow2
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j : ℤ) := by positivity
            have hmul : K < (2 : ℝ) ^ (j : ℤ) * 2 * slabMass ρ s l t c φ w x := by
              rwa [div_lt_iff₀ hm_pos] at hpow2
            rw [zpow_neg, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_inv_lt_iff₀ h2pos]
            linarith
          · unfold binTau
            have h2p : (2 : ℝ) ^ (j : ℝ) = (2 : ℝ) ^ (j : ℤ) := by
              rw [Real.rpow_natCast, zpow_natCast]
            rw [h2p] at hpow1
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j : ℤ) := by positivity
            have hmul : slabMass ρ s l t c φ w x * (2 : ℝ) ^ (j : ℤ) ≤ K := by
              rwa [le_div_iff₀ hm_pos, mul_comm] at hpow1
            rw [zpow_neg]
            exact (le_mul_inv_iff₀ h2pos).mpr hmul
        exact hx (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨c, hc_mem, hx_in⟩⟩)
      · left; exact hball
    refine le_antisymm ?_ zero_le
    calc ρ (⋃ j : ℕ, B j)ᶜ
        ≤ ρ ((Metric.closedBall (0 : Z 4 2) R)ᶜ ∪
            ⋃ c ∈ activeCubes R l, cubeSet l c ∩ {x : Z 4 2 | slabMass ρ s l t c φ w x = 0}) :=
          measure_mono hsub
      _ ≤ ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ +
            ρ (⋃ c ∈ activeCubes R l, cubeSet l c ∩ {x : Z 4 2 | slabMass ρ s l t c φ w x = 0}) :=
          measure_union_le _ _
      _ ≤ 0 + ∑ c ∈ activeCubes R l, ρ (cubeSet l c ∩ {x : Z 4 2 | slabMass ρ s l t c φ w x = 0}) := by
          rw [hsupp]; gcongr; exact measure_biUnion_finset_le _ _
      _ = 0 := by simp [measure_slabMass_zero ρ hl ht]
  ext E hE
  rw [Measure.sum_apply _ hE]
  have h1 : ρ E = ρ (E ∩ ⋃ j : ℕ, B j) := by
    have hsplit := measure_inter_add_sdiff E (MeasurableSet.iUnion hB_meas) (μ := ρ)
    have hdiff0 : ρ (E \ ⋃ j : ℕ, B j) = 0 :=
      le_antisymm ((measure_mono (Set.sdiff_subset_compl E _)).trans hcompl0.le) zero_le
    rw [hdiff0, add_zero] at hsplit
    exact hsplit.symm
  rw [h1, Set.inter_iUnion, measure_iUnion (fun i j hij => (hB_disj hij).mono Set.inter_subset_right Set.inter_subset_right)
    (fun j => hE.inter (hB_meas j))]
  refine tsum_congr fun j => ?_
  unfold binMeasure
  rw [Measure.restrict_apply hE]

/-- Upper slab bound inside each `l`-cube for `binMeasure`: for every `(Q, w) ∈ omegaSet ω` and `u : ℝ`,
the `binMeasure` mass in `cubeSet l c ∩ {|slabProj Q w y - u| ≤ t}` is at most `9 * τ_j * l^s`. -/
lemma binMeasure_cube_slab_le (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    {R b s K t b_band : ℝ} (hb : 0 < b) (hbb : 0 < b_band) (ht : 0 < t)
    (ω : OmegaIdx b b_band) {Q : Matrix.orthogonalGroup (Fin 2) ℝ} {w : Mat 4 1}
    (hQ : Q ∈ omegaQSet ω) (hw : w ∈ omegaWSet ω)
    (c : CubeIdx) (j : ℕ) (u : ℝ) :
    let l := t / b_band
    binMeasure ρ R s K l t (omegaPhiCenter ω) (wRow (omegaWCenter ω)) j
      (cubeSet l c ∩ {y : Z 4 2 | |slabProj Q w y - u| ≤ t}) ≤
    ENNReal.ofReal (9 * binTau K j * l ^ s) := by
  intro l
  have hl : 0 < l := div_pos ht hbb
  set φ₀ := omegaPhiCenter ω
  set w₀ := wRow (omegaWCenter ω)
  set φ := (rot2Inv Q).2
  have hQeq : Q = rot2 (rot2Inv Q).1 φ := (rot2_rot2Inv Q).1.symm
  have hsp_eq : ∀ z, slabProj Q w z = slabDot φ (wRow w) z := fun z => by
    rw [hQeq, slabProj_rot2]
  obtain ⟨hφ_dist, hw_dist⟩ := omega_dist_bounds hb hbb ω hQ hw
  have hdiff_center : ∀ y ∈ cubeSet l c,
      |(slabDot φ (wRow w) y - slabDot φ₀ w₀ y) -
        (slabDot φ (wRow w) (cubeCenter l c) - slabDot φ₀ w₀ (cubeCenter l c))| ≤ 3 * t := by
    intro y hy
    have hball := cubeSet_subset_closedBall hl c hy
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hball
    have hnorm1 : ‖y.1 - (cubeCenter l c).1‖ ≤ l := by simpa [dist_eq_norm] using hball.1
    have hnorm2 : ‖y.2 - (cubeCenter l c).2‖ ≤ l := by simpa [dist_eq_norm] using hball.2
    have hdir : ‖unitDir2 φ - unitDir2 φ₀‖ ≤ |φ - φ₀| := by
      have hsq : ‖unitDir2 φ - unitDir2 φ₀‖ ^ 2 =
          (Real.cos φ - Real.cos φ₀) ^ 2 + (Real.sin φ - Real.sin φ₀) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [unitDir2, Fin.sum_univ_two, sq_abs]
      have htrig : (Real.cos φ - Real.cos φ₀) ^ 2 + (Real.sin φ - Real.sin φ₀) ^ 2 =
          4 * Real.sin ((φ - φ₀) / 2) ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq φ
        have h2 := Real.sin_sq_add_cos_sq φ₀
        have h3 := Real.cos_sub φ φ₀
        have h4 := Real.cos_two_mul ((φ - φ₀) / 2)
        have h5 : 2 * ((φ - φ₀) / 2) = φ - φ₀ := by ring
        rw [h5] at h4
        have h6 := Real.sin_sq_add_cos_sq ((φ - φ₀) / 2)
        nlinarith
      have hsin : |Real.sin ((φ - φ₀) / 2)| ≤ |(φ - φ₀) / 2| := Real.abs_sin_le_abs
      rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), hsq, htrig]
      have hsin2 : Real.sin ((φ - φ₀) / 2) ^ 2 ≤ ((φ - φ₀) / 2) ^ 2 := by
        rw [← sq_abs, ← sq_abs ((φ - φ₀) / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      have habs2 : |φ - φ₀| ^ 2 = (φ - φ₀) ^ 2 := sq_abs _
      nlinarith
    have hrew : (slabDot φ (wRow w) y - slabDot φ₀ w₀ y) -
        (slabDot φ (wRow w) (cubeCenter l c) - slabDot φ₀ w₀ (cubeCenter l c)) =
        inner ℝ (unitDir2 φ - unitDir2 φ₀) (y.2 - (cubeCenter l c).2) -
        inner ℝ (wRow w - w₀) (y.1 - (cubeCenter l c).1) := by
      unfold slabDot
      rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_sub_right, inner_sub_right]
      ring
    rw [hrew]
    calc |inner ℝ (unitDir2 φ - unitDir2 φ₀) (y.2 - (cubeCenter l c).2) -
            inner ℝ (wRow w - w₀) (y.1 - (cubeCenter l c).1)|
        ≤ |inner ℝ (unitDir2 φ - unitDir2 φ₀) (y.2 - (cubeCenter l c).2)| +
          |inner ℝ (wRow w - w₀) (y.1 - (cubeCenter l c).1)| := abs_sub _ _
      _ ≤ ‖unitDir2 φ - unitDir2 φ₀‖ * ‖y.2 - (cubeCenter l c).2‖ +
          ‖wRow w - w₀‖ * ‖y.1 - (cubeCenter l c).1‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ b_band * l + (2 * b_band) * l := by
          gcongr; exact hdir.trans hφ_dist
      _ = 3 * t := by simp only [l]; field_simp [hbb.ne']; ring
  set u₀ : ℝ := u + slabDot φ₀ w₀ (cubeCenter l c) - slabDot φ (wRow w) (cubeCenter l c)
  have hsub_u0 : cubeSet l c ∩ {y : Z 4 2 | |slabProj Q w y - u| ≤ t} ⊆
      ⋃ k : Fin 9, cubeSet l c ∩ {y : Z 4 2 | u₀ - 4 * t + (k : ℝ) * t ≤ slabDot φ₀ w₀ y ∧
        slabDot φ₀ w₀ y ≤ u₀ - 4 * t + ((k : ℝ) + 1) * t} := by
    intro y ⟨hy_c, hy_sl⟩
    have hy_sl' : |slabDot φ (wRow w) y - u| ≤ t := by rw [← hsp_eq]; exact hy_sl
    have hd := hdiff_center y hy_c
    have hbd : |slabDot φ₀ w₀ y - u₀| ≤ 4 * t := by
      have h1 : slabDot φ₀ w₀ y - u₀ =
          (slabDot φ (wRow w) y - u) -
          ((slabDot φ (wRow w) y - slabDot φ₀ w₀ y) -
            (slabDot φ (wRow w) (cubeCenter l c) - slabDot φ₀ w₀ (cubeCenter l c))) := by
        simp only [u₀]; ring
      rw [h1]
      exact (abs_sub _ _).trans (by linarith)
    have hlo : 0 ≤ (slabDot φ₀ w₀ y - (u₀ - 4 * t)) / t :=
      div_nonneg (by linarith [(abs_le.mp hbd).1]) ht.le
    set k0 : ℕ := min 8 ⌊(slabDot φ₀ w₀ y - (u₀ - 4 * t)) / t⌋₊
    refine Set.mem_iUnion.mpr ⟨⟨k0, by omega⟩, hy_c, ?_, ?_⟩
    · have hk_le : (k0 : ℝ) ≤ (slabDot φ₀ w₀ y - (u₀ - 4 * t)) / t :=
        (by exact_mod_cast Nat.min_le_right 8 _ : (k0 : ℝ) ≤ _).trans (Nat.floor_le hlo)
      have := (le_div_iff₀ ht).mp hk_le; linarith
    · change slabDot φ₀ w₀ y ≤ u₀ - 4 * t + ((k0 : ℝ) + 1) * t
      by_cases h8 : ⌊(slabDot φ₀ w₀ y - (u₀ - 4 * t)) / t⌋₊ < 8
      · have hk_eq : k0 = ⌊(slabDot φ₀ w₀ y - (u₀ - 4 * t)) / t⌋₊ := Nat.min_eq_right h8.le
        have hlt := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((slabDot φ₀ w₀ y - (u₀ - 4 * t)) / t))
        rw [hk_eq]; linarith
      · push Not at h8
        have hk_eq : k0 = 8 := Nat.min_eq_left h8
        rw [hk_eq]; push_cast; linarith [(abs_le.mp hbd).2]
  set μ_j := binMeasure ρ R s K l t φ₀ w₀ j
  have hpiece : ∀ k : Fin 9,
      μ_j (cubeSet l c ∩ {y : Z 4 2 | u₀ - 4 * t + (k : ℝ) * t ≤ slabDot φ₀ w₀ y ∧
        slabDot φ₀ w₀ y ≤ u₀ - 4 * t + ((k : ℝ) + 1) * t}) ≤
      ENNReal.ofReal (binTau K j * l ^ s) := fun k => by
    set S_k := cubeSet l c ∩ {y : Z 4 2 | u₀ - 4 * t + (k : ℝ) * t ≤ slabDot φ₀ w₀ y ∧
      slabDot φ₀ w₀ y ≤ u₀ - 4 * t + ((k : ℝ) + 1) * t}
    set E_k := S_k ∩ (⋃ c' ∈ activeCubes R l, binSet ρ s K l t c' φ₀ w₀ j)
    have hmeas_Sk : MeasurableSet S_k := by
      have hcont : Continuous (fun y : Z 4 2 => slabDot φ₀ w₀ y) := by
        unfold slabDot
        exact (continuous_const.inner continuous_snd).sub (continuous_const.inner continuous_fst)
      exact (measurableSet_cubeSet l c).inter
        ((measurableSet_le measurable_const hcont.measurable).inter
          (measurableSet_le hcont.measurable measurable_const))
    have hμ_eq : μ_j S_k = ρ E_k := by
      unfold μ_j binMeasure; rw [Measure.restrict_apply hmeas_Sk]
    rw [hμ_eq]
    rcases Set.eq_empty_or_nonempty E_k with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, measure_empty]; exact zero_le
    · rcases Set.mem_iUnion₂.mp hx₀.2 with ⟨c', _, hx₀_bin⟩
      have hc_eq : c' = c := by
        by_contra hne
        exact Set.disjoint_left.mp (cubeSet_disjoint hl hne) hx₀_bin.1 hx₀.1.1
      rw [hc_eq] at hx₀_bin
      have hsub : E_k ⊆ cubeSet l c ∩ {y : Z 4 2 | |slabDot φ₀ w₀ (y - x₀)| ≤ t} := by
        intro y hy
        refine ⟨hy.1.1, ?_⟩
        have hlin : slabDot φ₀ w₀ (y - x₀) = slabDot φ₀ w₀ y - slabDot φ₀ w₀ x₀ := by
          unfold slabDot; simp [inner_sub_right]; ring
        change |slabDot φ₀ w₀ (y - x₀)| ≤ t
        rw [hlin, abs_le]
        exact ⟨by linarith [hy.1.2.1, hx₀.1.2.2], by linarith [hy.1.2.2, hx₀.1.2.1]⟩
      have hm_le : slabMass ρ s l t c φ₀ w₀ x₀ ≤ binTau K j := hx₀_bin.2.2
      unfold slabMass at hm_le
      have hls : 0 < l ^ s := Real.rpow_pos_of_pos hl s
      have htoReal : (ρ (cubeSet l c ∩ {y : Z 4 2 | |slabDot φ₀ w₀ (y - x₀)| ≤ t})).toReal ≤
          binTau K j * l ^ s := (div_le_iff₀ hls).mp hm_le
      calc ρ E_k ≤ ρ (cubeSet l c ∩ {y : Z 4 2 | |slabDot φ₀ w₀ (y - x₀)| ≤ t}) := measure_mono hsub
        _ = ENNReal.ofReal (ρ (cubeSet l c ∩ {y : Z 4 2 | |slabDot φ₀ w₀ (y - x₀)| ≤ t})).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top ρ _)).symm
        _ ≤ ENNReal.ofReal (binTau K j * l ^ s) := ENNReal.ofReal_le_ofReal htoReal
  calc μ_j (cubeSet l c ∩ {y : Z 4 2 | |slabProj Q w y - u| ≤ t})
      ≤ μ_j (⋃ k : Fin 9, cubeSet l c ∩ {y : Z 4 2 | u₀ - 4 * t + (k : ℝ) * t ≤ slabDot φ₀ w₀ y ∧
          slabDot φ₀ w₀ y ≤ u₀ - 4 * t + ((k : ℝ) + 1) * t}) := measure_mono hsub_u0
    _ ≤ ∑' k : Fin 9, μ_j (cubeSet l c ∩ {y : Z 4 2 | u₀ - 4 * t + (k : ℝ) * t ≤ slabDot φ₀ w₀ y ∧
          slabDot φ₀ w₀ y ≤ u₀ - 4 * t + ((k : ℝ) + 1) * t}) := measure_iUnion_le _
    _ = ∑ k : Fin 9, μ_j (cubeSet l c ∩ {y : Z 4 2 | u₀ - 4 * t + (k : ℝ) * t ≤ slabDot φ₀ w₀ y ∧
          slabDot φ₀ w₀ y ≤ u₀ - 4 * t + ((k : ℝ) + 1) * t}) := tsum_fintype _
    _ ≤ ∑ _k : Fin 9, ENNReal.ofReal (binTau K j * l ^ s) := Finset.sum_le_sum fun k _ => hpiece k
    _ = 9 * ENNReal.ofReal (binTau K j * l ^ s) := by simp
    _ = ENNReal.ofReal (9 * binTau K j * l ^ s) := by
        rw [← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]

/-- Persistence of the lower slab mass condition across an entire parameter box `ω`. -/
lemma binSet_lower_persist (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    {b s K t b_band l : ℝ} (hb : 0 < b) (hK : 0 < K) (hbb : 0 < b_band) (ht : 0 < t)
    (ω : OmegaIdx b b_band) {Q : Matrix.orthogonalGroup (Fin 2) ℝ} {w : Mat 4 1}
    (hQ : Q ∈ omegaQSet ω) (hw : w ∈ omegaWSet ω)
    (c : CubeIdx) (j : ℕ) {x : Z 4 2}
    (hx : x ∈ binSet ρ s K l t c (omegaPhiCenter ω) (wRow (omegaWCenter ω)) j)
    (hl_eq : l = t / b_band) :
    ENNReal.ofReal ((binTau K j / 2) * l ^ s) <
      (ρ.restrict (cubeSet l c)) {y : Z 4 2 | |slabDot (rot2Inv Q).2 (wRow w) (y - x)| ≤ 7 * t} := by
  subst hl_eq
  set l := t / b_band
  have hl : 0 < l := div_pos ht hbb
  set φ₀ := omegaPhiCenter ω
  set w₀ := wRow (omegaWCenter ω)
  set φ := (rot2Inv Q).2
  obtain ⟨hφ_dist, hw_dist⟩ := omega_dist_bounds hb hbb ω hQ hw
  have hsub : cubeSet l c ∩ {y : Z 4 2 | |slabDot φ₀ w₀ (y - x)| ≤ t} ⊆
      {y : Z 4 2 | |slabDot φ (wRow w) (y - x)| ≤ 7 * t} ∩ cubeSet l c := by
    intro y ⟨hy_c, hy_sl⟩
    refine ⟨?_, hy_c⟩
    have hbx := cubeSet_subset_closedBall hl c hx.1
    have hby := cubeSet_subset_closedBall hl c hy_c
    have hdist : dist y x ≤ 2 * l := (dist_triangle y (cubeCenter l c) x).trans
      (by linarith [Metric.mem_closedBall.mp hby, Metric.mem_closedBall.mp hbx, dist_comm (cubeCenter l c) x])
    rw [Prod.dist_eq, max_le_iff] at hdist
    have hn1 : ‖y.1 - x.1‖ ≤ 2 * l := by simpa [dist_eq_norm] using hdist.1
    have hn2 : ‖y.2 - x.2‖ ≤ 2 * l := by simpa [dist_eq_norm] using hdist.2
    have hdir : ‖unitDir2 φ - unitDir2 φ₀‖ ≤ |φ - φ₀| := by
      have hsq : ‖unitDir2 φ - unitDir2 φ₀‖ ^ 2 =
          (Real.cos φ - Real.cos φ₀) ^ 2 + (Real.sin φ - Real.sin φ₀) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [unitDir2, Fin.sum_univ_two, sq_abs]
      have htrig : (Real.cos φ - Real.cos φ₀) ^ 2 + (Real.sin φ - Real.sin φ₀) ^ 2 =
          4 * Real.sin ((φ - φ₀) / 2) ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq φ
        have h2 := Real.sin_sq_add_cos_sq φ₀
        have h3 := Real.cos_sub φ φ₀
        have h4 := Real.cos_two_mul ((φ - φ₀) / 2)
        have h5 : 2 * ((φ - φ₀) / 2) = φ - φ₀ := by ring
        rw [h5] at h4
        have h6 := Real.sin_sq_add_cos_sq ((φ - φ₀) / 2)
        nlinarith
      have hsin : |Real.sin ((φ - φ₀) / 2)| ≤ |(φ - φ₀) / 2| := Real.abs_sin_le_abs
      rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), hsq, htrig]
      have hsin2 : Real.sin ((φ - φ₀) / 2) ^ 2 ≤ ((φ - φ₀) / 2) ^ 2 := by
        rw [← sq_abs, ← sq_abs ((φ - φ₀) / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      have habs2 : |φ - φ₀| ^ 2 = (φ - φ₀) ^ 2 := sq_abs _
      nlinarith
    have hdiff : slabDot φ (wRow w) (y - x) - slabDot φ₀ w₀ (y - x) =
        inner ℝ (unitDir2 φ - unitDir2 φ₀) (y.2 - x.2) - inner ℝ (wRow w - w₀) (y.1 - x.1) := by
      unfold slabDot; simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
    have hdelta : |slabDot φ (wRow w) (y - x) - slabDot φ₀ w₀ (y - x)| ≤ 6 * t := by
      rw [hdiff]
      calc _ ≤ |inner ℝ (unitDir2 φ - unitDir2 φ₀) (y.2 - x.2)| +
            |inner ℝ (wRow w - w₀) (y.1 - x.1)| := abs_sub _ _
        _ ≤ ‖unitDir2 φ - unitDir2 φ₀‖ * ‖y.2 - x.2‖ + ‖wRow w - w₀‖ * ‖y.1 - x.1‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ b_band * (2 * l) + (2 * b_band) * (2 * l) := by
            gcongr; exact hdir.trans hφ_dist
        _ = 6 * t := by simp only [l]; field_simp [hbb.ne']; ring
    have htri := abs_add_le (slabDot φ₀ w₀ (y - x)) (slabDot φ (wRow w) (y - x) - slabDot φ₀ w₀ (y - x))
    rw [add_sub_cancel] at htri
    have hy_sl' : |slabDot φ₀ w₀ (y - x)| ≤ t := hy_sl
    change |slabDot φ (wRow w) (y - x)| ≤ 7 * t
    linarith
  have hmeas_rhs : MeasurableSet {y : Z 4 2 | |slabDot φ (wRow w) (y - x)| ≤ 7 * t} := by
    have hc : Continuous (fun y : Z 4 2 => |slabDot φ (wRow w) (y - x)|) := by
      unfold slabDot
      exact ((continuous_const.inner (continuous_snd.sub continuous_const)).sub
        (continuous_const.inner (continuous_fst.sub continuous_const))).abs
    exact measurableSet_le hc.measurable measurable_const
  rw [Measure.restrict_apply hmeas_rhs]
  have hgt : binTau K j / 2 < slabMass ρ s l t c φ₀ w₀ x := hx.2.1
  unfold slabMass at hgt
  have hls : 0 < l ^ s := Real.rpow_pos_of_pos hl s
  have hgt' : (binTau K j / 2) * l ^ s <
      (ρ (cubeSet l c ∩ {y : Z 4 2 | |slabDot φ₀ w₀ (y - x)| ≤ t})).toReal :=
    (lt_div_iff₀ hls).mp hgt
  have htau_pos : 0 < binTau K j := binTau_pos hK j
  have hlt_enn : ENNReal.ofReal ((binTau K j / 2) * l ^ s) <
      ρ (cubeSet l c ∩ {y : Z 4 2 | |slabDot φ₀ w₀ (y - x)| ≤ t}) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ρ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hgt')).mpr hgt'
  exact hlt_enn.trans_le (measure_mono hsub)

/-! ### Section 5: Localized transverse bin estimate `(kakang:bin)` -/

/-- Prepending a scalar coordinate to `E 4` to form `E 5`. -/
private def splitCons5 (τ : ℝ) (v : E 4) : E 5 :=
  WithLp.toLp 2 (Fin.cons τ fun i => v i)

private lemma continuous_splitCons5 : Continuous (fun p : ℝ × E 4 => splitCons5 p.1 p.2) := by
  unfold splitCons5
  refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ ?_ i
  · exact continuous_fst
  · intro j
    exact ((continuous_apply j).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).comp continuous_snd

private lemma inner_splitCons5 (a₁ a₂ : ℝ) (v₁ v₂ : E 4) :
    inner ℝ (splitCons5 a₁ v₁) (splitCons5 a₂ v₂) = a₁ * a₂ + inner ℝ v₁ v₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [splitCons5, dotProduct, star_trivial, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring_nf

private lemma norm_splitCons5_sq (τ : ℝ) (v : E 4) :
    ‖splitCons5 τ v‖ ^ 2 = τ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [splitCons5, Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Measurable equivalence `E 5 ≃ᵐ ℝ × E 4` preserving Lebesgue measure. -/
private def splitEquiv5 : E 5 ≃ᵐ ℝ × E 4 where
  toFun ξ := (ξ 0, WithLp.toLp 2 fun i : Fin 4 => ξ i.succ)
  invFun p := splitCons5 p.1 p.2
  left_inv ξ := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [splitCons5]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp [splitCons5]
    · ext i; simp [splitCons5]
  measurable_toFun :=
    (((continuous_apply (0 : Fin 5)).comp (EuclideanSpace.equiv (Fin 5) ℝ).continuous).prodMk
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
        (continuous_pi fun i => (continuous_apply i.succ).comp
          (EuclideanSpace.equiv (Fin 5) ℝ).continuous))).measurable
  measurable_invFun := continuous_splitCons5.measurable

private lemma volume_preserving_splitEquiv5 :
    MeasurePreserving splitEquiv5 (volume : Measure (E 5))
      ((volume : Measure ℝ).prod (volume : Measure (E 4))) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 5)
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) 0
  have h3 : MeasurePreserving (Prod.map id (WithLp.toLp 2 : (Fin 4 → ℝ) → E 4))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 4 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (E 4))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 4))
  have hcomp := (h3.comp h2).comp h1
  have heq : ((Prod.map id (WithLp.toLp 2 : (Fin 4 → ℝ) → E 4)) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) 0)) ∘
      (WithLp.ofLp : E 5 → Fin 5 → ℝ) = splitEquiv5 := by
    funext ξ
    refine Prod.ext rfl ?_
    ext i; rfl
  rwa [heq] at hcomp

/-- Measure-preserving equivalence `E 2 ≃ᵐ ℝ × ℝ`. -/
private def splitEquiv2 : E 2 ≃ᵐ ℝ × ℝ where
  toFun η := (η 0, η 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv η := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun :=
    (((continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).prodMk
      ((continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous)).measurable
  measurable_invFun := by
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_).measurable
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

private lemma volume_preserving_splitEquiv2 :
    MeasurePreserving splitEquiv2 (volume : Measure (E 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 2)
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have h3 : MeasurePreserving (Prod.map id (fun f : Fin 1 → ℝ => f 0))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 1 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  have hcomp := (h3.comp h2).comp h1
  have heq : ((Prod.map id (fun f : Fin 1 → ℝ => f 0)) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0)) ∘
      (WithLp.ofLp : E 2 → Fin 2 → ℝ) = splitEquiv2 := by
    funext η; ext <;> rfl
  rwa [heq] at hcomp

/-- Orthogonal rotation on `E 2` as a measurable equivalence preserving Lebesgue measure. -/
private def rotEquiv (Q : Matrix.orthogonalGroup (Fin 2) ℝ) : E 2 ≃ᵐ E 2 where
  toFun := rot (j := 1) Q
  invFun := rot (j := 1) Q⁻¹
  left_inv := rot_inv_mul_cancel Q
  right_inv := rot_mul_cancel Q
  measurable_toFun := (continuous_rot_pair.comp ((continuous_const (y := Q)).prodMk continuous_id)).measurable
  measurable_invFun := (continuous_rot_pair.comp ((continuous_const (y := Q⁻¹)).prodMk continuous_id)).measurable

/-- Orthogonal rotation on `E 2` preserves Lebesgue measure. -/
private lemma volume_preserving_rot (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    MeasurePreserving (rotEquiv Q) (volume : Measure (E 2)) (volume : Measure (E 2)) := by
  let L : E 2 ≃ₗᵢ[ℝ] E 2 :=
    { toLinearMap := Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ)
      invFun := rot (j := 1) Q⁻¹
      left_inv := rot_inv_mul_cancel Q
      right_inv := rot_mul_cancel Q
      norm_map' := norm_rot Q }
  exact L.measurePreserving

/-- The 1D transverse slice `H_B(η₀, s, u)` associated to a smooth 2D band symbol `F`. -/
private def HSlice (F : ℝ → ℝ → ℝ → ℝ) (b_band t : ℝ) (μ : Measure (Z 4 2))
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B : E 4)
    (η₀ s u : ℝ) : ℂ :=
  ((chiWide ((t / b_band) * η₀) : ℝ) : ℂ) *
    ∫ z, (((t⁻¹ : ℝ) : ℂ) * bandKernel F b_band s ((slabProj Q w z - u) / t)) *
      Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I) ∂μ

private lemma bandCoeff_bandPsiDeriv (b_band s v₁ : ℝ) :
    bandCoeff bandPsiDeriv b_band s v₁ = (v₁ : ℂ) * bandCoeff bandPsi b_band s v₁ := by
  unfold bandCoeff bandPsiDeriv
  rw [← mul_assoc, mul_comm (v₁ : ℂ), mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun w _ => ?_
  push_cast; ring

/-- Continuity of `bandCoeff F b_band` in `(s, v₁)`. -/
private lemma continuous_bandCoeff (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hsupp1 : ∀ b v₀ v₁, Real.sqrt 2 ≤ |v₁| → F b v₀ v₁ = 0) (b_band : ℝ) :
    Continuous (fun p : ℝ × ℝ => bandCoeff F b_band p.1 p.2) := by
  have hcomp_Icc : IsCompact (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.prod isCompact_Icc
  have hF_c : Continuous (fun p : ℝ × ℝ => F b_band p.1 p.2) :=
    hF.continuous.comp ((continuous_const (y := b_band)).prodMk (continuous_fst.prodMk continuous_snd))
  obtain ⟨M, hM⟩ := hcomp_Icc.exists_bound_of_continuousOn hF_c.continuousOn
  set M₀ : ℝ := max M 0
  unfold bandCoeff
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ => M₀) ?_ ?_ (integrableOn_const (by simp)) ?_
  · intro p
    have hc : Continuous (fun w : ℝ => F b_band w p.2) :=
      hF_c.comp (continuous_id.prodMk (continuous_const (y := p.2)))
    exact ((Complex.continuous_ofReal.comp hc).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const))).aestronglyMeasurable
  · intro p
    filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    by_cases hp2 : p.2 ∈ Set.Icc (-2 : ℝ) 2
    · exact (hM (w, p.2) ⟨hw, hp2⟩).trans (le_max_left _ _)
    · have habs : Real.sqrt 2 ≤ |p.2| := by
        have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        rw [Set.mem_Icc] at hp2; push Not at hp2
        by_cases hlt : -2 ≤ p.2
        · rw [abs_of_pos (by linarith [hp2 hlt])]; linarith [hp2 hlt]
        · push Not at hlt; rw [abs_of_neg (by linarith)]; linarith
      rw [hsupp1 b_band w p.2 habs, abs_zero]
      exact le_max_right _ _
  · filter_upwards with w
    have hc : Continuous (fun p : ℝ × ℝ => F b_band w p.2) :=
      hF_c.comp ((continuous_const (y := w)).prodMk continuous_snd)
    exact (Complex.continuous_ofReal.comp hc).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_fst.neg).mul continuous_const)).mul continuous_const))

private lemma bandKernel_continuous (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hsupp1 : ∀ b v₀ v₁, Real.sqrt 2 ≤ |v₁| → F b v₀ v₁ = 0)
    (b_band : ℝ) :
    Continuous (fun p : ℝ × ℝ => bandKernel F b_band p.1 p.2) := by
  have hcomp_Icc : IsCompact (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.prod isCompact_Icc
  have hF_c : Continuous (fun p : ℝ × ℝ => F b_band p.1 p.2) :=
    hF.continuous.comp ((continuous_const (y := b_band)).prodMk (continuous_fst.prodMk continuous_snd))
  obtain ⟨M, hM⟩ := hcomp_Icc.exists_bound_of_continuousOn hF_c.continuousOn
  set M₀ : ℝ := max M 0
  have hcoeff_cont := continuous_bandCoeff F hF hsupp1 b_band
  unfold bandKernel
  refine continuous_of_dominated (bound := fun _ => (2 * Real.pi)⁻¹ * (4 * M₀)) ?_ ?_
    (integrableOn_const (by simp)) ?_
  · intro p
    exact ((hcoeff_cont.comp ((continuous_const (y := p.1)).prodMk continuous_id)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const))).aestronglyMeasurable
  · intro p
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v₁ hv₁
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    unfold bandCoeff
    rw [norm_mul, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hvol : volume.real (Set.Icc (-2 : ℝ) 2) = 4 := by
      rw [Measure.real, Real.volume_Icc]; norm_num
    calc ‖∫ w in Set.Icc (-2 : ℝ) 2, (F b_band w v₁ : ℂ) * Complex.exp (((-p.1 * w : ℝ) : ℂ) * Complex.I)‖
        ≤ ∫ w in Set.Icc (-2 : ℝ) 2, ‖(F b_band w v₁ : ℂ) * Complex.exp (((-p.1 * w : ℝ) : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _w in Set.Icc (-2 : ℝ) 2, M₀ := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc fun w hw => ?_
          · have hc : Continuous (fun w : ℝ => F b_band w v₁) :=
              hF_c.comp (continuous_id.prodMk (continuous_const (y := v₁)))
            exact ((Complex.continuous_ofReal.comp hc).mul
              (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                (continuous_const.mul continuous_id)).mul continuous_const))).norm.integrableOn_Icc
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact (hM (w, v₁) ⟨hw, hv₁⟩).trans (le_max_left _ _)
      _ = 4 * M₀ := by rw [setIntegral_const, smul_eq_mul, hvol]
  · filter_upwards with v₁
    exact (hcoeff_cont.comp (continuous_fst.prodMk (continuous_const (y := v₁)))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_snd.mul continuous_const)).mul continuous_const))

/-- Continuity of `HSlice` in `(B, η₀, s, u)` for fixed `(Q, w)`. -/
private lemma continuous_HSlice (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hsupp0 : ∀ b v₀ v₁, Real.sqrt 2 ≤ |v₀| → F b v₀ v₁ = 0)
    (hsupp1 : ∀ b v₀ v₁, Real.sqrt 2 ≤ |v₁| → F b v₀ v₁ = 0)
    {b_band t : ℝ} (hbb : 0 < b_band) (hbb2 : b_band ≤ 2) (ht : 0 < t)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) :
    Continuous (fun q : (E 4 × ℝ) × (ℝ × ℝ) =>
      HSlice F b_band t μ Q w q.1.1 q.1.2 q.2.1 q.2.2) := by
  obtain ⟨C_K, hCK_pos, hCK⟩ := exists_bandKernel_decay F hF hsupp0 hsupp1
  have hK_cont := bandKernel_continuous F hF hsupp1 b_band
  unfold HSlice
  refine (Complex.continuous_ofReal.comp (continuous_chiWide.comp
    (continuous_const.mul (continuous_snd.comp continuous_fst)))).mul ?_
  refine continuous_of_dominated (bound := fun _ => t⁻¹ * C_K) ?_ ?_ (integrable_const _) ?_
  · intro q
    have hsp := continuous_slabProj_z Q w
    have hrot0 : Continuous (fun z : Z 4 2 => (rot (j := 1) Q z.2) 0 - inner ℝ q.1.1 z.1) :=
      (((continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
        (continuous_rot_pair.comp ((continuous_const (y := Q)).prodMk continuous_snd))).sub
        (continuous_const.inner continuous_fst)
    exact ((continuous_const.mul (hK_cont.comp ((continuous_const (y := q.2.1)).prodMk
      ((hsp.sub continuous_const).div_const t)))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (hrot0.mul continuous_const)).mul continuous_const))).aestronglyMeasurable
  · intro q
    filter_upwards with z
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
    have hbd := hCK b_band ⟨hbb.le, hbb2⟩ q.2.1 ((slabProj Q w z - q.2.2) / t)
    have hle1 : (1 + q.2.1 ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg q.2.1])
    have hle2 : (1 + ((slabProj Q w z - q.2.2) / t) ^ 2) ^ (-2 : ℤ) ≤ 1 := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((slabProj Q w z - q.2.2) / t)])
    calc ‖bandKernel F b_band q.2.1 ((slabProj Q w z - q.2.2) / t)‖
        ≤ C_K * (1 + q.2.1 ^ 2)⁻¹ * (1 + ((slabProj Q w z - q.2.2) / t) ^ 2) ^ (-2 : ℤ) := hbd
      _ ≤ C_K * 1 * 1 := by gcongr
      _ = C_K := by ring
  · filter_upwards with z
    have h1 : Continuous (fun q : (E 4 × ℝ) × (ℝ × ℝ) =>
        bandKernel F b_band q.2.1 ((slabProj Q w z - q.2.2) / t)) :=
      hK_cont.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_const.sub (continuous_snd.comp continuous_snd)).div_const t))
    have h2 : Continuous (fun q : (E 4 × ℝ) × (ℝ × ℝ) =>
        ((rot (j := 1) Q z.2) 0 - inner ℝ q.1.1 z.1) * q.1.2) :=
      (continuous_const.sub ((continuous_fst.comp continuous_fst).inner continuous_const)).mul
        (continuous_snd.comp continuous_fst)
    exact (continuous_const.mul h1).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h2).mul continuous_const))

/-- Derivative of `r ↦ bandKernel bandPsi b_band s r` is `I * bandKernel bandPsiDeriv b_band s r`. -/
private lemma hasDerivAt_bandKernel (b_band s r₀ : ℝ) :
    HasDerivAt (fun r => bandKernel bandPsi b_band s r)
      (Complex.I * bandKernel bandPsiDeriv b_band s r₀) r₀ := by
  unfold bandKernel
  have hcoeff_cont : Continuous (fun v₁ : ℝ => bandCoeff bandPsi b_band s v₁) :=
    ts_cont_comp_prodMk
      (continuous_bandCoeff bandPsi contDiff_bandPsi_joint
        (fun b v₀ v₁ h => bandPsi_eq_zero_of_v1_ge h) b_band)
      continuous_const continuous_id
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcoeff_cont.continuousOn
  set M₁ : ℝ := max M₀ 0
  have hcoeff_bd : ∀ v₁ ∈ Set.Icc (-2 : ℝ) 2, ‖bandCoeff bandPsi b_band s v₁‖ ≤ M₁ := fun v₁ hv₁ =>
    (hM₀ v₁ hv₁).trans (le_max_left _ _)
  have hF_cont : ∀ r : ℝ, Continuous (fun v₁ : ℝ =>
      bandCoeff bandPsi b_band s v₁ * Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)) := fun r =>
    hcoeff_cont.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
  have hF'_cont : Continuous (fun v₁ : ℝ =>
      bandCoeff bandPsi b_band s v₁ * (((v₁ : ℂ) * Complex.I) *
        Complex.exp (((r₀ * v₁ : ℝ) : ℂ) * Complex.I))) :=
    hcoeff_cont.mul ((Complex.continuous_ofReal.mul continuous_const).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)))
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Icc (-2 : ℝ) 2))
    (F := fun r v₁ => bandCoeff bandPsi b_band s v₁ * Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I))
    (F' := fun r v₁ => bandCoeff bandPsi b_band s v₁ * (((v₁ : ℂ) * Complex.I) *
      Complex.exp (((r * v₁ : ℝ) : ℂ) * Complex.I)))
    (x₀ := r₀) (s := Set.univ) (bound := fun _ => M₁ * 2)
    Filter.univ_mem
    (Eventually.of_forall fun r => (hF_cont r).aestronglyMeasurable)
    ((hF_cont r₀).continuousOn.integrableOn_compact isCompact_Icc)
    hF'_cont.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v₁ hv₁ r _
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
      have habs : |v₁| ≤ 2 := abs_le.mpr hv₁
      exact mul_le_mul (hcoeff_bd v₁ hv₁) habs (abs_nonneg _) (le_max_right _ _))
    (integrableOn_const (by simp))
    (by
      filter_upwards with v₁ r _
      have h1 : HasDerivAt (fun x : ℝ => ((x * v₁ : ℝ) : ℂ) * Complex.I) ((v₁ : ℂ) * Complex.I) r := by
        have := (((hasDerivAt_id r).mul_const v₁).ofReal_comp).mul_const Complex.I
        simpa [one_mul] using this
      have h2 := h1.cexp.const_mul (bandCoeff bandPsi b_band s v₁)
      simpa [mul_comm, mul_assoc] using h2)
  convert hdiff.2 using 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun v₁ _ => ?_
  rw [bandCoeff_bandPsiDeriv]; ring

/-- Derivative of `u ↦ HSlice bandPsi ... u` is `(-i / t) * HSlice bandPsiDeriv ... u`. -/
private lemma hasDerivAt_HSlice {b_band t : ℝ} (hbb : 0 < b_band) (hbb2 : b_band ≤ 2) (ht : 0 < t)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B : E 4) (η₀ s u₀ : ℝ) :
    HasDerivAt (fun u => HSlice bandPsi b_band t μ Q w B η₀ s u)
      ((-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s u₀) u₀ := by
  have hK_deriv : ∀ r₀ : ℝ, HasDerivAt (fun r => bandKernel bandPsi b_band s r)
      (Complex.I * bandKernel bandPsiDeriv b_band s r₀) r₀ := hasDerivAt_bandKernel b_band s
  -- Now differentiate HSlice in u under ∫ ∂μ
  obtain ⟨C_D, hCD_pos, hCD⟩ := exists_bandKernel_decay bandPsiDeriv contDiff_bandPsiDeriv_joint
    (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v0_ge h])
    (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v1_ge h])
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_bandKernel_decay bandPsi contDiff_bandPsi_joint
    (fun b v₀ v₁ h => bandPsi_eq_zero_of_v0_ge h)
    (fun b v₀ v₁ h => bandPsi_eq_zero_of_v1_ge h)
  have hKP_cont := bandKernel_continuous bandPsi contDiff_bandPsi_joint
    (fun b v₀ v₁ h => bandPsi_eq_zero_of_v1_ge h) b_band
  have hKD_cont := bandKernel_continuous bandPsiDeriv contDiff_bandPsiDeriv_joint
    (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v1_ge h]) b_band
  have hsp := continuous_slabProj_z Q w
  have hrot0 : Continuous (fun z : Z 4 2 => (rot (j := 1) Q z.2) 0 - inner ℝ B z.1) :=
    (((continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
      (continuous_rot_pair.comp ((continuous_const (y := Q)).prodMk continuous_snd))).sub
      (continuous_const.inner continuous_fst)
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun u z => (((t⁻¹ : ℝ) : ℂ) * bandKernel bandPsi b_band s ((slabProj Q w z - u) / t)) *
      Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I))
    (F' := fun u z => ((-Complex.I * ((t⁻¹ : ℝ) : ℂ)) *
      (((t⁻¹ : ℝ) : ℂ) * bandKernel bandPsiDeriv b_band s ((slabProj Q w z - u) / t))) *
      Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I))
    (x₀ := u₀) (s := Set.univ) (bound := fun _ => t⁻¹ * t⁻¹ * C_D)
    Filter.univ_mem
    (Eventually.of_forall fun u =>
      ((continuous_const.mul (hKP_cont.comp ((continuous_const (y := s)).prodMk
        ((hsp.sub continuous_const).div_const t)))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (hrot0.mul continuous_const)).mul continuous_const))).aestronglyMeasurable)
    (by
      refine (integrable_const (t⁻¹ * C_P)).mono' ?_ (ae_of_all _ fun z => ?_)
      · exact ((continuous_const.mul (hKP_cont.comp ((continuous_const (y := s)).prodMk
          ((hsp.sub continuous_const).div_const t)))).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (hrot0.mul continuous_const)).mul continuous_const))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
        have hbd := hCP b_band ⟨hbb.le, hbb2⟩ s ((slabProj Q w z - u₀) / t)
        have h1 : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg s])
        have h2 : (1 + ((slabProj Q w z - u₀) / t) ^ 2) ^ (-2 : ℤ) ≤ 1 := by
          rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
          exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((slabProj Q w z - u₀) / t)])
        calc _ ≤ C_P * (1 + s ^ 2)⁻¹ * (1 + ((slabProj Q w z - u₀) / t) ^ 2) ^ (-2 : ℤ) := hbd
          _ ≤ C_P * 1 * 1 := by gcongr
          _ = C_P := by ring)
    ((continuous_const.mul (continuous_const.mul (hKD_cont.comp ((continuous_const (y := s)).prodMk
      ((hsp.sub continuous_const).div_const t))))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (hrot0.mul continuous_const)).mul continuous_const))).aestronglyMeasurable
    (by
      filter_upwards with z u _
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        Complex.norm_exp_ofReal_mul_I, mul_one, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hbd := hCD b_band ⟨hbb.le, hbb2⟩ s ((slabProj Q w z - u) / t)
      have h1 : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg s])
      have h2 : (1 + ((slabProj Q w z - u) / t) ^ 2) ^ (-2 : ℤ) ≤ 1 := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((slabProj Q w z - u) / t)])
      calc _ ≤ C_D * (1 + s ^ 2)⁻¹ * (1 + ((slabProj Q w z - u) / t) ^ 2) ^ (-2 : ℤ) := hbd
        _ ≤ C_D * 1 * 1 := by gcongr
        _ = C_D := by ring)
    (integrable_const _)
    (by
      filter_upwards with z u _
      have hlin : HasDerivAt (fun v : ℝ => (slabProj Q w z - v) / t) (-t⁻¹) u := by
        have := ((hasDerivAt_const u (slabProj Q w z)).sub (hasDerivAt_id u)).div_const t
        simpa [zero_sub, neg_div, one_div] using this
      have hcomp := HasDerivAt.scomp u (hK_deriv ((slabProj Q w z - u) / t)) hlin
      have hmul := (hcomp.const_mul ((t⁻¹ : ℝ) : ℂ)).mul_const
        (Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I))
      have heq_f : (fun y => (((t⁻¹ : ℝ) : ℂ) * bandKernel bandPsi b_band s ((slabProj Q w z - y) / t)) *
          Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I)) =
          (fun y => ((t⁻¹ : ℝ) : ℂ) * ((fun r => bandKernel bandPsi b_band s r) ∘
            fun v => (slabProj Q w z - v) / t) y *
            Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I)) := rfl
      have heq_d : ((-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * (((t⁻¹ : ℝ) : ℂ) *
          bandKernel bandPsiDeriv b_band s ((slabProj Q w z - u) / t))) *
          Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I) =
          ((t⁻¹ : ℝ) : ℂ) * (-t⁻¹ • (Complex.I * bandKernel bandPsiDeriv b_band s ((slabProj Q w z - u) / t))) *
          Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.real_smul, Complex.ofReal_neg]; ring
      rw [heq_f, heq_d]
      exact hmul)
  have hfinal := hint_deriv.2.const_mul ((chiWide ((t / b_band) * η₀) : ℝ) : ℂ)
  have hval : ((chiWide ((t / b_band) * η₀) : ℝ) : ℂ) *
      (∫ a, ((-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * (((t⁻¹ : ℝ) : ℂ) *
          bandKernel bandPsiDeriv b_band s ((slabProj Q w a - u₀) / t))) *
        Complex.exp (((((rot (j := 1) Q a.2) 0 - inner ℝ B a.1) * η₀ : ℝ) : ℂ) * Complex.I) ∂μ) =
      (-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s u₀ := by
    unfold HSlice
    rw [← mul_assoc, mul_comm (-Complex.I * ((t⁻¹ : ℝ) : ℂ)), mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [← hval]
  exact hfinal

/-- Step 1 of `transverseField_eq_HSlice`: rewrite `transverseField` as the real part of the
iterated integral over `[-2/l, 2/l] × [-2/t, 2/t]`. -/
private lemma transverseField_eq_iterated {b_band t : ℝ} (hbb : 0 < b_band)
    (ht : 0 < t) (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B : E 4) (y : E 2) :
    let l := t / b_band
    transverseField b_band t μ Q (backMat41 Q w B) y =
      (2 * Real.pi) ^ (-(2 : ℝ)) *
        (∫ η₀ in Set.Icc (-2 / l) (2 / l), ∫ η₁ in Set.Icc (-2 / t) (2 / t),
          (bandPsi b_band (l * η₀) (t * η₁) : ℂ) *
            ∫ z, Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * η₀ +
              (slabProj Q w z - (rot (j := 1) Q y) 1) * η₁ : ℝ) : ℂ) * Complex.I) ∂μ).re := by
  intro l
  have hl : 0 < l := div_pos ht hbb
  unfold transverseField
  congr 1
  have hrot_inv : ∫ ξ : E 2, bandSymbol b_band t Q ξ *
      (charFun (μ.map (PA (backMat41 Q w B))) ξ *
        Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re =
      ∫ η : E 2, bandPsi b_band (l * η 0) (t * η 1) *
        (charFun (μ.map (PA (backMat41 Q w B))) (rot (j := 1) Q⁻¹ η) *
          Complex.exp (-(inner ℝ (rot (j := 1) Q y) η : ℝ) * Complex.I)).re := by
    have hmp := (volume_preserving_rot Q⁻¹).integral_comp'
      (g := fun ξ : E 2 => bandSymbol b_band t Q ξ *
        (charFun (μ.map (PA (backMat41 Q w B))) ξ *
          Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re)
    rw [← hmp]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    change bandSymbol b_band t Q (rot (j := 1) Q⁻¹ η) *
        (charFun (μ.map (PA (backMat41 Q w B))) (rot (j := 1) Q⁻¹ η) *
          Complex.exp (-(inner ℝ y (rot (j := 1) Q⁻¹ η) : ℝ) * Complex.I)).re = _
    have hsym : bandSymbol b_band t Q (rot (j := 1) Q⁻¹ η) = bandPsi b_band (l * η 0) (t * η 1) := by
      unfold bandSymbol bandPsi psiDyadic cutoff
      have hn1 : ‖t • rot (j := 1) Q⁻¹ η‖ = ‖(WithLp.toLp 2 ![b_band * (l * η 0), t * η 1] : E 2)‖ := by
        rw [norm_smul, norm_rot, Real.norm_of_nonneg ht.le]
        have hbl : b_band * (l * η 0) = t * η 0 := by simp only [l]; field_simp [hbb.ne']
        rw [hbl, ← sq_eq_sq₀ (by positivity) (norm_nonneg _), mul_pow,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hn2 : ‖(2 : ℝ) • (t • rot (j := 1) Q⁻¹ η)‖ =
          ‖(2 : ℝ) • (WithLp.toLp 2 ![b_band * (l * η 0), t * η 1] : E 2)‖ := by
        rw [norm_smul (2 : ℝ) (t • rot (j := 1) Q⁻¹ η), norm_smul (2 : ℝ), hn1]
      have hrot0 : t * (rot (j := 1) Q (rot (j := 1) Q⁻¹ η) 0) / b_band = l * η 0 := by
        rw [rot_mul_cancel]; simp only [l]; field_simp [hbb.ne']
      rw [hn1, hn2, hrot0]
    rw [hsym, inner_rot_inv_right]
  rw [hrot_inv]
  have hcf_rot : ∀ η : E 2,
      charFun (μ.map (PA (backMat41 Q w B))) (rot (j := 1) Q⁻¹ η) *
        Complex.exp (-(inner ℝ (rot (j := 1) Q y) η : ℝ) * Complex.I) =
      ∫ z, Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * η 0 +
        (slabProj Q w z - (rot (j := 1) Q y) 1) * η 1 : ℝ) : ℂ) * Complex.I) ∂μ := fun η => by
    have hPA_cont : Continuous (PA (backMat41 Q w B)) := by
      unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin (backMat41 Q w B)).continuous_of_finiteDimensional.comp continuous_fst)
    have hcexp_cont : Continuous (fun x : E 2 => Complex.exp (((inner ℝ x (rot (j := 1) Q⁻¹ η) : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)
    rw [charFun_apply, integral_map hPA_cont.measurable.aemeasurable hcexp_cont.aestronglyMeasurable,
      ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [inner_rot_inv_right, rot_PA_backMat41, ← Complex.exp_add]
    congr 1
    have h1 : inner ℝ (WithLp.toLp 2 ![(rot (j := 1) Q z.2) 0 - inner ℝ B z.1, slabProj Q w z] : E 2) η =
        ((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η 0 + slabProj Q w z * η 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]; ring
    have h2 : inner ℝ (rot (j := 1) Q y) η = (rot (j := 1) Q y) 0 * η 0 + (rot (j := 1) Q y) 1 * η 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]; ring
    rw [h1, h2]; push_cast; ring
  have hPsi_supp_eq : ∀ η₀ η₁ : ℝ, (η₀ ∉ Set.Icc (-2 / l) (2 / l) ∨ η₁ ∉ Set.Icc (-2 / t) (2 / t)) →
      bandPsi b_band (l * η₀) (t * η₁) = 0 := by
    intro η₀ η₁ hor
    have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rcases hor with h0 | h1
    · refine bandPsi_eq_zero_of_v0_ge ?_
      rw [abs_mul, abs_of_pos hl]
      rw [Set.mem_Icc] at h0; push Not at h0
      have hge : 2 / l < |η₀| := by
        by_cases hlt : -2 / l ≤ η₀
        · rw [abs_of_pos (lt_trans (div_pos (by norm_num) hl) (h0 hlt))]; exact h0 hlt
        · push Not at hlt
          have hnd : -2 / l = -(2 / l) := neg_div l 2
          rw [hnd] at hlt
          rw [abs_of_neg (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hl])]
          linarith
      have := (div_lt_iff₀ hl).mp hge; linarith
    · refine bandPsi_eq_zero_of_v1_ge ?_
      rw [abs_mul, abs_of_pos ht]
      rw [Set.mem_Icc] at h1; push Not at h1
      have hge : 2 / t < |η₁| := by
        by_cases hlt : -2 / t ≤ η₁
        · rw [abs_of_pos (lt_trans (div_pos (by norm_num) ht) (h1 hlt))]; exact h1 hlt
        · push Not at hlt
          have hnd : -2 / t = -(2 / t) := neg_div t 2
          rw [hnd] at hlt
          rw [abs_of_neg (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) ht])]
          linarith
      have := (div_lt_iff₀ ht).mp hge; linarith
  let G : ℝ × ℝ → ℂ := fun p =>
    (bandPsi b_band (l * p.1) (t * p.2) : ℂ) *
      ∫ z, Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * p.1 +
        (slabProj Q w z - (rot (j := 1) Q y) 1) * p.2 : ℝ) : ℂ) * Complex.I) ∂μ
  have hG_cont : Continuous G := by
    have hPsi_c : Continuous (fun p : ℝ × ℝ => bandPsi b_band (l * p.1) (t * p.2)) := by
      have h1 : Continuous (fun p : ℝ × ℝ =>
          Real.smoothTransition (2 - ((b_band * (l * p.1)) ^ 2 + (t * p.2) ^ 2))) :=
        (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp (by fun_prop)
      have h2 : Continuous (fun p : ℝ × ℝ =>
          Real.smoothTransition (2 - ((2 * (b_band * (l * p.1))) ^ 2 + (2 * (t * p.2)) ^ 2))) :=
        (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp (by fun_prop)
      have h3 : Continuous (fun p : ℝ × ℝ => chiBand (l * p.1)) :=
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp (by fun_prop)).sub
          ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp (by fun_prop))
      have heq : (fun p : ℝ × ℝ => bandPsi b_band (l * p.1) (t * p.2)) =
          fun p => (Real.smoothTransition (2 - ((b_band * (l * p.1)) ^ 2 + (t * p.2) ^ 2)) -
            Real.smoothTransition (2 - ((2 * (b_band * (l * p.1))) ^ 2 + (2 * (t * p.2)) ^ 2))) *
            chiBand (l * p.1) := by
        ext p; unfold bandPsi psiDyadic cutoff
        have hn1 : ‖(WithLp.toLp 2 ![b_band * (l * p.1), t * p.2] : E 2)‖ ^ 2 =
            (b_band * (l * p.1)) ^ 2 + (t * p.2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq_abs]
        have hn2 : ‖(2 : ℝ) • (WithLp.toLp 2 ![b_band * (l * p.1), t * p.2] : E 2)‖ ^ 2 =
            (2 * (b_band * (l * p.1))) ^ 2 + (2 * (t * p.2)) ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hn1]; ring
        rw [hn1, hn2]
      rw [heq]; exact (h1.sub h2).mul h3
    have hint_c : Continuous (fun p : ℝ × ℝ =>
        ∫ z, Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * p.1 +
          (slabProj Q w z - (rot (j := 1) Q y) 1) * p.2 : ℝ) : ℂ) * Complex.I) ∂μ) := by
      have hsp := continuous_slabProj_z Q w
      have hrot0 : Continuous (fun z : Z 4 2 => (rot (j := 1) Q z.2) 0 - inner ℝ B z.1) :=
        (((continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
          (ts_cont_comp_prodMk continuous_rot_pair (continuous_const (y := Q)) continuous_snd)).sub
          (continuous_const.inner continuous_fst)
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · intro p
        have harg : Continuous (fun z : Z 4 2 =>
            ((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * p.1 +
            (slabProj Q w z - (rot (j := 1) Q y) 1) * p.2) :=
          ((hrot0.sub continuous_const).mul continuous_const).add
            ((hsp.sub continuous_const).mul continuous_const)
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp harg).mul continuous_const)).aestronglyMeasurable
      · intro p
        filter_upwards with z
        rw [Complex.norm_exp_ofReal_mul_I]
      · filter_upwards with z
        have harg : Continuous (fun p : ℝ × ℝ =>
            ((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * p.1 +
            (slabProj Q w z - (rot (j := 1) Q y) 1) * p.2) :=
          (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp harg).mul continuous_const)
    exact (Complex.continuous_ofReal.comp hPsi_c).mul hint_c
  have hsplit_E2 : ∫ η : E 2, bandPsi b_band (l * η 0) (t * η 1) *
      (charFun (μ.map (PA (backMat41 Q w B))) (rot (j := 1) Q⁻¹ η) *
        Complex.exp (-(inner ℝ (rot (j := 1) Q y) η : ℝ) * Complex.I)).re =
      ∫ p : ℝ × ℝ, (G p).re ∂(volume.prod volume) := by
    have hmp := volume_preserving_splitEquiv2.integral_comp splitEquiv2.measurableEmbedding
      (fun p : ℝ × ℝ => (G p).re)
    rw [← hmp]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    dsimp only [Function.comp_def, splitEquiv2, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, G]
    rw [hcf_rot η, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  rw [hsplit_E2]
  have hG_supp : ∫ p : ℝ × ℝ, (G p).re ∂(volume.prod volume) =
      ∫ p in Set.Icc (-2 / l) (2 / l) ×ˢ Set.Icc (-2 / t) (2 / t), (G p).re ∂(volume.prod volume) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
    have hor : p.1 ∉ Set.Icc (-2 / l) (2 / l) ∨ p.2 ∉ Set.Icc (-2 / t) (2 / t) := by
      by_contra h; push Not at h; exact hp h
    simp [G, hPsi_supp_eq p.1 p.2 hor]
  rw [hG_supp]
  have hG_int : IntegrableOn G (Set.Icc (-2 / l) (2 / l) ×ˢ Set.Icc (-2 / t) (2 / t)) (volume.prod volume) :=
    hG_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [show (∫ p in Set.Icc (-2 / l) (2 / l) ×ˢ Set.Icc (-2 / t) (2 / t), (G p).re ∂(volume.prod volume)) =
      (∫ p in Set.Icc (-2 / l) (2 / l) ×ˢ Set.Icc (-2 / t) (2 / t), G p ∂(volume.prod volume)).re from
    Complex.reCLM.integral_comp_comm hG_int]
  congr 1
  unfold IntegrableOn at hG_int
  rw [← Measure.prod_restrict] at hG_int ⊢
  exact integral_prod G hG_int

/-- Exact representation of `transverseField` in terms of `HSlice bandPsi`. -/
private lemma transverseField_eq_HSlice {b_band t : ℝ} (hbb : 0 < b_band) (_hbb2 : b_band ≤ 2)
    (ht : 0 < t) (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B : E 4) (y : E 2) :
    let l := t / b_band
    transverseField b_band t μ Q (backMat41 Q w B) y =
      (2 * Real.pi) ^ (-(2 : ℝ)) *
        (∫ η₀ in Set.Icc (-2 / l) (2 / l),
          Complex.exp (((-((rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) * Complex.I) *
            ∫ s : ℝ, Complex.exp (((s * l * η₀ : ℝ) : ℂ) * Complex.I) *
              HSlice bandPsi b_band t μ Q w B η₀ s ((rot (j := 1) Q y) 1)).re := by
  intro l
  rw [transverseField_eq_iterated hbb ht μ Q w B y]
  congr 2
  let G : ℝ × ℝ → ℂ := fun p =>
    (bandPsi b_band (l * p.1) (t * p.2) : ℂ) *
      ∫ z, Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * p.1 +
        (slabProj Q w z - (rot (j := 1) Q y) 1) * p.2 : ℝ) : ℂ) * Complex.I) ∂μ
  refine setIntegral_congr_fun measurableSet_Icc fun η₀ _ => ?_
  -- Change variable v₁ = t * η₁ (so η₁ = t⁻¹ * v₁, dη₁ = t⁻¹ dv₁)
  have hsubst_v1 : ∫ η₁ in Set.Icc (-2 / t) (2 / t), G (η₀, η₁) =
      ((t⁻¹ : ℝ) : ℂ) * ∫ v₁ in Set.Icc (-2 : ℝ) 2, G (η₀, t⁻¹ * v₁) := by
    have hIcc : Set.Icc (-2 / t) (2 / t) = (fun v₁ : ℝ => t⁻¹ * v₁) '' Set.Icc (-2 : ℝ) 2 := by
      ext x; simp only [Set.mem_Icc, Set.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨t * x, ⟨?_, ?_⟩, inv_mul_cancel_left₀ ht.ne' x⟩
        · have := mul_le_mul_of_nonneg_left h1 ht.le
          rwa [mul_div_cancel₀ _ ht.ne'] at this
        · have := mul_le_mul_of_nonneg_left h2 ht.le
          rwa [mul_div_cancel₀ _ ht.ne'] at this
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
        constructor
        · rw [show -2 / t = t⁻¹ * (-2) by ring]; exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.le)
        · rw [show 2 / t = t⁻¹ * 2 by ring]; exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht.le)
    have hsub_full := Measure.integral_comp_mul_left
      (fun η₁ : ℝ => (Set.Icc (-2 / t) (2 / t)).indicator (fun x => G (η₀, x)) η₁) t⁻¹
    rw [inv_inv, abs_of_pos ht,
      integral_indicator measurableSet_Icc] at hsub_full
    have hmul_t := congrArg (fun z : ℂ => ((t⁻¹ : ℝ) : ℂ) * z) hsub_full
    have hinv_t : ((t⁻¹ : ℝ) : ℂ) * (t • ∫ η₁ in Set.Icc (-2 / t) (2 / t), G (η₀, η₁)) =
        ∫ η₁ in Set.Icc (-2 / t) (2 / t), G (η₀, η₁) := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
        Complex.ofReal_one, one_mul]
    rw [hinv_t] at hmul_t
    rw [← hmul_t]
    congr 1
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun v₁ => ?_)
    dsimp only
    by_cases hv : v₁ ∈ Set.Icc (-2 : ℝ) 2
    · have hmem : t⁻¹ * v₁ ∈ Set.Icc (-2 / t) (2 / t) := by
        rw [hIcc]; exact ⟨v₁, hv, rfl⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hv]
    · have hnot : t⁻¹ * v₁ ∉ Set.Icc (-2 / t) (2 / t) := by
        rw [hIcc]; rintro ⟨v, hv', heq⟩
        have : v = v₁ := by
          have := congrArg (fun x => t * x) heq
          simpa [mul_inv_cancel_left₀ ht.ne'] using this
        exact hv (this ▸ hv')
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hv]
  rw [hsubst_v1]
  have hPsi_inv : ∀ v₁ : ℝ, (bandPsi b_band (l * η₀) v₁ : ℂ) =
      ((chiWide (l * η₀) : ℝ) : ℂ) *
        ∫ s : ℝ, bandCoeff bandPsi b_band s v₁ * Complex.exp (((s * l * η₀ : ℝ) : ℂ) * Complex.I) := fun v₁ => by
    have hmul_w : bandPsi b_band (l * η₀) v₁ = chiWide (l * η₀) * bandPsi b_band (l * η₀) v₁ := by
      unfold bandPsi
      rw [mul_left_comm (chiWide _), chiWide_mul_chiBand]
    conv_lhs => rw [hmul_w, Complex.ofReal_mul]
    congr 1
    have hinv := band_fourier_inversion bandPsi contDiff_bandPsi_joint
      (fun b v₀ v₁ h => bandPsi_eq_zero_of_v0_ge h) b_band (l * η₀) v₁
    rw [hinv]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [mul_assoc]
  have hcoeff_decay : ∃ C_c : ℝ, 0 < C_c ∧ ∀ s : ℝ, ∀ v₁ ∈ Set.Icc (-2 : ℝ) 2,
      ‖bandCoeff bandPsi b_band s v₁‖ ≤ C_c * (1 + s ^ 2)⁻¹ := by
    have hcomp_Icc : IsCompact (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M0, hM0⟩ := hcomp_Icc.exists_bound_of_continuousOn
      ((continuous_mixed_iteratedDeriv bandPsi contDiff_bandPsi_joint 0 0).comp
        ((continuous_const (y := b_band)).prodMk (continuous_fst.prodMk continuous_snd))).continuousOn
    obtain ⟨M2, hM2⟩ := hcomp_Icc.exists_bound_of_continuousOn
      ((continuous_mixed_iteratedDeriv bandPsi contDiff_bandPsi_joint 2 0).comp
        ((continuous_const (y := b_band)).prodMk (continuous_fst.prodMk continuous_snd))).continuousOn
    set M := max (max M0 M2) 0 + 1
    refine ⟨(2 * Real.pi)⁻¹ * (8 * M), by positivity, fun s v₁ hv₁ => ?_⟩
    have hcd : ContDiff ℝ ((2 : ℕ) : ℕ∞) (fun w => bandPsi b_band w v₁) :=
      (contDiff_bandPsi_joint.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).of_le
        (by norm_cast)
    have h0 := norm_integral_Icc_mul_cexp_le (n := 0) (g := fun w => bandPsi b_band w v₁) (M := M)
      (hcd.of_le (by simp)) (fun w hw => bandPsi_eq_zero_of_v0_ge hw)
      (fun w hw => (hM0 (w, v₁) ⟨hw, hv₁⟩).trans (by dsimp only [M]; linarith [le_max_left M0 M2, le_max_left (max M0 M2) 0]))
      (by positivity) (-s)
    have h2 := norm_integral_Icc_mul_cexp_le (n := 2) (g := fun w => bandPsi b_band w v₁) (M := M)
      hcd (fun w hw => bandPsi_eq_zero_of_v0_ge hw)
      (fun w hw => (hM2 (w, v₁) ⟨hw, hv₁⟩).trans (by dsimp only [M]; linarith [le_max_right M0 M2, le_max_left (max M0 M2) 0]))
      (by positivity) (-s)
    simp only [pow_zero, one_mul, abs_neg, sq_abs] at h0 h2
    have hsum : (1 + s ^ 2) * ‖∫ w in Set.Icc (-2 : ℝ) 2,
        (bandPsi b_band w v₁ : ℂ) * Complex.exp (((-s * w : ℝ) : ℂ) * Complex.I)‖ ≤ 8 * M := by
      linarith
    unfold bandCoeff
    rw [norm_mul, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    rw [show (2 * Real.pi)⁻¹ * (8 * M) * (1 + s ^ 2)⁻¹ = (2 * Real.pi)⁻¹ * ((8 * M) / (1 + s ^ 2)) by ring]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).mpr (by linarith)) (by positivity)
  obtain ⟨C_c, hCc_pos, hCc⟩ := hcoeff_decay
  have : SFinite ((volume : Measure ℝ).prod μ) := Measure.prod.instSFinite
  -- Apply Fubini over (v₁, s, z) ∈ [-2, 2] × ℝ × Z 4 2
  let K3 : ℝ × ℝ × Z 4 2 → ℂ := fun q =>
    bandCoeff bandPsi b_band q.2.1 q.1 *
      Complex.exp (((q.2.1 * l * η₀ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((((rot (j := 1) Q q.2.2.2) 0 - inner ℝ B q.2.2.1 - (rot (j := 1) Q y) 0) * η₀ +
        (slabProj Q w q.2.2 - (rot (j := 1) Q y) 1) * (t⁻¹ * q.1) : ℝ) : ℂ) * Complex.I)
  have hK3_cont : Continuous K3 := by
    have hcoeff_c : Continuous (fun p : ℝ × ℝ => bandCoeff bandPsi b_band p.1 p.2) :=
      continuous_bandCoeff bandPsi contDiff_bandPsi_joint
        (fun b v₀ v₁ h => bandPsi_eq_zero_of_v1_ge h) b_band
    have hsp := continuous_slabProj_z Q w
    have hrot0 : Continuous (fun z : Z 4 2 => (rot (j := 1) Q z.2) 0 - inner ℝ B z.1) :=
      (((continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
        (ts_cont_comp_prodMk continuous_rot_pair (continuous_const (y := Q)) continuous_snd)).sub
        (continuous_const.inner continuous_fst)
    have h1 : Continuous (fun q : ℝ × ℝ × Z 4 2 => bandCoeff bandPsi b_band q.2.1 q.1) :=
      ts_cont_comp_prodMk hcoeff_c (continuous_fst.comp continuous_snd) continuous_fst
    have h2 : Continuous (fun q : ℝ × ℝ × Z 4 2 =>
        Complex.exp (((q.2.1 * l * η₀ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (((continuous_fst.comp continuous_snd).mul continuous_const).mul continuous_const)).mul
        continuous_const)
    have h3 : Continuous (fun q : ℝ × ℝ × Z 4 2 =>
        Complex.exp (((((rot (j := 1) Q q.2.2.2) 0 - inner ℝ B q.2.2.1 - (rot (j := 1) Q y) 0) * η₀ +
          (slabProj Q w q.2.2 - (rot (j := 1) Q y) 1) * (t⁻¹ * q.1) : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((((hrot0.comp (continuous_snd.comp continuous_snd)).sub continuous_const).mul continuous_const).add
          (((hsp.comp (continuous_snd.comp continuous_snd)).sub continuous_const).mul
            (continuous_const.mul continuous_fst)))).mul continuous_const)
    exact (h1.mul h2).mul h3
  have hK3_int : Integrable K3 ((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod (volume.prod μ)) := by
    have hdom_s : Integrable (fun s : ℝ => C_c * (1 + s ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq.const_mul C_c)
    have hdom : Integrable (fun q : ℝ × ℝ × Z 4 2 => C_c * (1 + q.2.1 ^ 2)⁻¹)
        ((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod (volume.prod μ)) :=
      ((hdom_s.comp_fst (ν := μ)).comp_snd (μ := volume.restrict (Set.Icc (-2 : ℝ) 2)))
    refine hdom.mono' hK3_cont.aestronglyMeasurable ?_
    have hae_fst : ∀ᵐ q : ℝ × ℝ × Z 4 2 ∂((volume.restrict (Set.Icc (-2 : ℝ) 2)).prod (volume.prod μ)),
        q.1 ∈ Set.Icc (-2 : ℝ) 2 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae_fst] with q hq
    dsimp only [K3]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one]
    exact hCc q.2.1 q.1 hq
  have hLHS_K3 : ((t⁻¹ : ℝ) : ℂ) * ∫ v₁ in Set.Icc (-2 : ℝ) 2, G (η₀, t⁻¹ * v₁) =
      ((t⁻¹ : ℝ) : ℂ) * ((chiWide (l * η₀) : ℝ) : ℂ) *
        ∫ v₁ in Set.Icc (-2 : ℝ) 2, ∫ p : ℝ × Z 4 2, K3 (v₁, p) ∂(volume.prod μ) := by
    rw [mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun v₁ hv₁ => ?_
    dsimp only [G]
    rw [mul_inv_cancel_left₀ ht.ne', hPsi_inv v₁, mul_assoc]
    congr 1
    rw [← integral_mul_const]
    have hint_sz : Integrable (fun p : ℝ × Z 4 2 => K3 (v₁, p)) (volume.prod μ) := by
      have hdom : Integrable (fun p : ℝ × Z 4 2 => C_c * (1 + p.1 ^ 2)⁻¹) (volume.prod μ) :=
        (integrable_inv_one_add_sq.const_mul C_c).comp_fst (ν := μ)
      refine hdom.mono'
        (ts_cont_comp_prodMk hK3_cont (continuous_const (y := v₁)) continuous_id).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      dsimp only [K3]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        mul_one, mul_one]
      exact hCc p.1 v₁ hv₁
    rw [integral_prod _ hint_sz]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [← integral_const_mul]
  rw [hLHS_K3, integral_integral_swap hK3_int]
  have hK3_swap : Integrable (fun p : (ℝ × Z 4 2) × ℝ => K3 (p.2, p.1))
      ((volume.prod μ).prod (volume.restrict (Set.Icc (-2 : ℝ) 2))) := hK3_int.swap
  have hinner_int : Integrable (fun p : ℝ × Z 4 2 => ∫ v₁ in Set.Icc (-2 : ℝ) 2, K3 (v₁, p))
      (volume.prod μ) := hK3_swap.integral_prod_left
  rw [integral_prod _ hinner_int, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  unfold HSlice
  rw [← mul_assoc, ← mul_assoc]
  have hpull_s : Complex.exp (((-((rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((s * l * η₀ : ℝ) : ℂ) * Complex.I) * ((chiWide (l * η₀) : ℝ) : ℂ) *
      ∫ z, (((t⁻¹ : ℝ) : ℂ) * bandKernel bandPsi b_band s ((slabProj Q w z - (rot (j := 1) Q y) 1) / t)) *
        Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I) ∂μ =
      ((t⁻¹ : ℝ) : ℂ) * ((chiWide (l * η₀) : ℝ) : ℂ) *
        ∫ z, (bandKernel bandPsi b_band s ((slabProj Q w z - (rot (j := 1) Q y) 1) / t) *
          Complex.exp (((s * l * η₀ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) *
            Complex.I)) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hexp : Complex.exp (((-((rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) *
          Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (((-((rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((s * l * η₀ : ℝ) : ℂ) * Complex.I) * ((chiWide (l * η₀) : ℝ) : ℂ) *
          ((((t⁻¹ : ℝ) : ℂ) * bandKernel bandPsi b_band s ((slabProj Q w z - (rot (j := 1) Q y) 1) / t)) *
            Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I))
        = ((t⁻¹ : ℝ) : ℂ) * ((chiWide (l * η₀) : ℝ) : ℂ) *
          (bandKernel bandPsi b_band s ((slabProj Q w z - (rot (j := 1) Q y) 1) / t) *
            Complex.exp (((s * l * η₀ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((-((rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ : ℝ) : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [hexp]
  rw [hpull_s]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  unfold bandKernel
  rw [← integral_mul_const, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Icc fun v₁ _ => ?_
  dsimp only [K3]
  have hexp : Complex.exp (((((slabProj Q w z - (rot (j := 1) Q y) 1) / t) * v₁ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) *
        Complex.I) =
      Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * η₀ +
        (slabProj Q w z - (rot (j := 1) Q y) 1) * (t⁻¹ * v₁) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc bandCoeff bandPsi b_band s v₁ *
        Complex.exp (((s * l * η₀ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * η₀ +
          (slabProj Q w z - (rot (j := 1) Q y) 1) * (t⁻¹ * v₁) : ℝ) : ℂ) * Complex.I)
      = bandCoeff bandPsi b_band s v₁ *
        Complex.exp (((s * l * η₀ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((((slabProj Q w z - (rot (j := 1) Q y) 1) / t) * v₁ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((((rot (j := 1) Q z.2) 0 - inner ℝ B z.1 - (rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) *
            Complex.I)) := by rw [hexp]
    _ = _ := by ring

/-- 1D FTC Sobolev bound on `[k t - t, k t + t]` for `HSlice bandPsi`. -/
private lemma norm_HSlice_le_interval_avg {b_band t : ℝ}
    (hbb : 0 < b_band) (hbb2 : b_band ≤ 2) (ht : 0 < t)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B : E 4) (k : ℤ)
    (η₀ s y₁ : ℝ) (hy₁ : y₁ ∈ Set.Icc ((k : ℝ) * t - t) ((k : ℝ) * t + t)) :
    ‖HSlice bandPsi b_band t μ Q w B η₀ s y₁‖ ≤
      (2 * t)⁻¹ * ∫ u in Set.Icc ((k : ℝ) * t - t) ((k : ℝ) * t + t),
        (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
          2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖) := by
  set a : ℝ := (k : ℝ) * t - t
  set c : ℝ := (k : ℝ) * t + t
  have hca : c - a = 2 * t := by dsimp only [a, c]; ring
  have hf_cont : Continuous (fun u : ℝ => HSlice bandPsi b_band t μ Q w B η₀ s u) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_HSlice hbb hbb2 ht μ Q w B η₀ s u).continuousAt
  have hf'_cont : Continuous (fun u : ℝ =>
      (-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s u) := by
    refine continuous_const.mul ?_
    unfold HSlice
    refine continuous_const.mul ?_
    obtain ⟨C_D, hCD_pos, hCD⟩ := exists_bandKernel_decay bandPsiDeriv contDiff_bandPsiDeriv_joint
      (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v0_ge h])
      (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v1_ge h])
    have hKD_cont := bandKernel_continuous bandPsiDeriv contDiff_bandPsiDeriv_joint
      (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v1_ge h]) b_band
    have hsp := continuous_slabProj_z Q w
    have hrot0 : Continuous (fun z : Z 4 2 => (rot (j := 1) Q z.2) 0 - inner ℝ B z.1) :=
      (((continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
        (ts_cont_comp_prodMk continuous_rot_pair (continuous_const (y := Q)) continuous_snd)).sub
        (continuous_const.inner continuous_fst)
    refine continuous_of_dominated (bound := fun _ => t⁻¹ * C_D) ?_ ?_ (integrable_const _) ?_
    · intro u
      have h1 : Continuous (fun z : Z 4 2 => bandKernel bandPsiDeriv b_band s ((slabProj Q w z - u) / t)) :=
        ts_cont_comp_prodMk hKD_cont (continuous_const (y := s)) ((hsp.sub continuous_const).div_const t)
      exact ((continuous_const.mul h1).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hrot0.mul continuous_const)).mul continuous_const))).aestronglyMeasurable
    · intro u; filter_upwards with z
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.le)
      have hbd := hCD b_band ⟨hbb.le, hbb2⟩ s ((slabProj Q w z - u) / t)
      have h1 : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg s])
      have h2 : (1 + ((slabProj Q w z - u) / t) ^ 2) ^ (-2 : ℤ) ≤ 1 := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((slabProj Q w z - u) / t)])
      calc _ ≤ C_D * (1 + s ^ 2)⁻¹ * (1 + ((slabProj Q w z - u) / t) ^ 2) ^ (-2 : ℤ) := hbd
        _ ≤ C_D * 1 * 1 := by gcongr
        _ = C_D := by ring
    · filter_upwards with z
      have h1 : Continuous (fun u : ℝ => bandKernel bandPsiDeriv b_band s ((slabProj Q w z - u) / t)) :=
        ts_cont_comp_prodMk hKD_cont (continuous_const (y := s)) ((continuous_const.sub continuous_id).div_const t)
      exact (continuous_const.mul h1).mul continuous_const
  have hpt : ∀ u ∈ Set.Icc a c,
      ‖HSlice bandPsi b_band t μ Q w B η₀ s y₁‖ ≤
        ‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
          ∫ v in Set.Icc a c, ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖ := by
    intro u hu
    have hsub : HSlice bandPsi b_band t μ Q w B η₀ s y₁ - HSlice bandPsi b_band t μ Q w B η₀ s u =
        ∫ v in u..y₁, (-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ => hasDerivAt_HSlice hbb hbb2 ht μ Q w B η₀ s v)
        (hf'_cont.intervalIntegrable u y₁)).symm
    have hdiff_le : ‖HSlice bandPsi b_band t μ Q w B η₀ s y₁ - HSlice bandPsi b_band t μ Q w B η₀ s u‖ ≤
        ∫ v in Set.Icc a c, ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖ := by
      rw [hsub]
      rcases le_total u y₁ with huy | hyu
      · calc ‖∫ v in u..y₁, (-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖
            ≤ ∫ v in u..y₁, ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖ :=
              intervalIntegral.norm_integral_le_integral_norm huy
          _ = ∫ v in Set.Ioc u y₁, ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖ :=
              intervalIntegral.integral_of_le huy
          _ ≤ ∫ v in Set.Icc a c, ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖ :=
              setIntegral_mono_set (hf'_cont.norm.continuousOn.integrableOn_compact isCompact_Icc)
                (ae_of_all _ fun _ => norm_nonneg _)
                (Eventually.of_forall fun v hv => ⟨hu.1.trans hv.1.le, hv.2.trans hy₁.2⟩)
      · rw [intervalIntegral.integral_symm, norm_neg]
        calc ‖∫ v in y₁..u, (-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖
            ≤ ∫ v in y₁..u, ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖ :=
              intervalIntegral.norm_integral_le_integral_norm hyu
          _ = ∫ v in Set.Ioc y₁ u, ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖ :=
              intervalIntegral.integral_of_le hyu
          _ ≤ ∫ v in Set.Icc a c, ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖ :=
              setIntegral_mono_set (hf'_cont.norm.continuousOn.integrableOn_compact isCompact_Icc)
                (ae_of_all _ fun _ => norm_nonneg _)
                (Eventually.of_forall fun v hv => ⟨hy₁.1.trans hv.1.le, hv.2.trans hu.2⟩)
    have htri := norm_add_le (HSlice bandPsi b_band t μ Q w B η₀ s u)
      (HSlice bandPsi b_band t μ Q w B η₀ s y₁ - HSlice bandPsi b_band t μ Q w B η₀ s u)
    rw [add_sub_cancel] at htri
    linarith
  have hvol : volume.real (Set.Icc a c) = 2 * t := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), hca]
  have hint1 : IntegrableOn (fun u => ‖HSlice bandPsi b_band t μ Q w B η₀ s u‖) (Set.Icc a c) volume :=
    hf_cont.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn (fun v => ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖)
      (Set.Icc a c) volume :=
    hf'_cont.norm.continuousOn.integrableOn_compact isCompact_Icc
  have havg : (2 * t) * ‖HSlice bandPsi b_band t μ Q w B η₀ s y₁‖ ≤
      ∫ u in Set.Icc a c, (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
        (2 * t) * ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖) := by
    calc (2 * t) * ‖HSlice bandPsi b_band t μ Q w B η₀ s y₁‖
        = ∫ _u in Set.Icc a c, ‖HSlice bandPsi b_band t μ Q w B η₀ s y₁‖ := by
          rw [setIntegral_const, smul_eq_mul, hvol]
      _ ≤ ∫ u in Set.Icc a c, (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
            ∫ v in Set.Icc a c, ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖) :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (hint1.add (integrableOn_const (by simp))) measurableSet_Icc hpt
      _ = (∫ u in Set.Icc a c, ‖HSlice bandPsi b_band t μ Q w B η₀ s u‖) +
          (2 * t) * (∫ v in Set.Icc a c, ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s v‖) := by
          rw [integral_add hint1 (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul, hvol]
      _ = (∫ u in Set.Icc a c, ‖HSlice bandPsi b_band t μ Q w B η₀ s u‖) +
          ∫ u in Set.Icc a c, (2 * t) * ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖ := by
          rw [integral_const_mul]
      _ = _ := (integral_add hint1 (hint2.const_mul _)).symm
  have h2t_f' : ∀ u, (2 * t) * ‖(-Complex.I * ((t⁻¹ : ℝ) : ℂ)) * HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖ =
      2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖ := fun u => by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← mul_assoc]
    congr 1; field_simp [ht.ne']
  simp_rw [h2t_f'] at havg
  have h2t_pos : 0 < 2 * t := by positivity
  exact (le_inv_mul_iff₀ h2t_pos).mpr havg

/-- Pointwise-in-`B` supremum bound for `transverseField` over `|(rot Q y) 1 - k * t| ≤ t`,
using 1D FTC Sobolev in `y₁` and Cauchy–Schwarz in `(η₀, u, s)`. -/
private lemma transverseField_sq_le_HSlice_lintegral {b_band t : ℝ}
    (hbb : 0 < b_band) (hbb2 : b_band ≤ 2) (ht : 0 < t)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B : E 4) (k : ℤ) :
    let l := t / b_band
    ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
      ENNReal.ofReal (transverseField b_band t μ Q (backMat41 Q w B) y ^ 2) ≤
    ENNReal.ofReal ((2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2)) *
      ∫⁻ u in Set.Icc ((k : ℝ) * t - t) ((k : ℝ) * t + t),
        ∫⁻ s : ℝ, ENNReal.ofReal (1 + s ^ 2) *
          ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l),
            ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ ^ 2 +
              ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖ ^ 2) := by
  intro l
  have hl : 0 < l := div_pos ht hbb
  set a : ℝ := (k : ℝ) * t - t
  set c : ℝ := (k : ℝ) * t + t
  have hac : a < c := by dsimp only [a, c]; linarith
  have hca : c - a = 2 * t := by dsimp only [a, c]; ring
  have hH_cont := continuous_HSlice bandPsi contDiff_bandPsi_joint
    (fun b v₀ v₁ h => bandPsi_eq_zero_of_v0_ge h)
    (fun b v₀ v₁ h => bandPsi_eq_zero_of_v1_ge h) hbb hbb2 ht μ Q w
  have hHD_cont := continuous_HSlice bandPsiDeriv contDiff_bandPsiDeriv_joint
    (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v0_ge h])
    (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v1_ge h]) hbb hbb2 ht μ Q w
  have hftc_bound : ∀ η₀ s : ℝ, ∀ y₁ ∈ Set.Icc a c,
      ‖HSlice bandPsi b_band t μ Q w B η₀ s y₁‖ ≤
        (2 * t)⁻¹ * ∫ u in Set.Icc a c,
          (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
            2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖) :=
    fun η₀ s y₁ hy₁ => norm_HSlice_le_interval_avg hbb hbb2 ht μ Q w B k η₀ s y₁ hy₁
  -- Now prove pointwise bound for each y with |(rot Q y) 1 - k * t| ≤ t
  refine iSup_le fun y => iSup_le fun hy => ?_
  have hy₁ : (rot (j := 1) Q y) 1 ∈ Set.Icc a c := by
    have habs : |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t := hy
    rw [abs_le] at habs
    exact ⟨by dsimp only [a]; linarith, by dsimp only [c]; linarith⟩
  rw [transverseField_eq_HSlice hbb hbb2 ht μ Q w B y, mul_pow,
    show ((2 * Real.pi) ^ (-(2 : ℝ))) ^ 2 = (2 * Real.pi) ^ (-(4 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; norm_num,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
  gcongr
  -- Bound |Re(∫ η₀ ∫ s ...)| ≤ ∫⁻ η₀ ∫⁻ s (2t)⁻¹ ∫⁻ u (‖H‖ + 2‖H'‖) and apply Cauchy-Schwarz
  set M_int : ℝ≥0∞ :=
    ∫⁻ u in Set.Icc a c, ∫⁻ s : ℝ, ENNReal.ofReal (1 + s ^ 2) *
      ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l),
        ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ ^ 2 +
          ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖ ^ 2)
  -- Measure space ν_tot := (Icc a c) × ((1+s^2)⁻¹ ds) × (Icc (-2/l) (2/l))
  set μ_s : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (1 + s ^ 2)⁻¹)
  set μ_u : Measure ℝ := volume.restrict (Set.Icc a c)
  set μ_η : Measure ℝ := volume.restrict (Set.Icc (-2 / l) (2 / l))
  set ν_tot : Measure (ℝ × ℝ × ℝ) := μ_u.prod (μ_s.prod μ_η)
  have hμs_univ : μ_s univ = ENNReal.ofReal Real.pi := by
    unfold μ_s
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq (ae_of_all _ fun _ => by positivity),
      integral_univ_inv_one_add_sq]
  have hμu_univ : μ_u univ = ENNReal.ofReal (2 * t) := by
    unfold μ_u; rw [Measure.restrict_apply_univ, Real.volume_Icc, hca]
  have hμη_univ : μ_η univ = ENNReal.ofReal (4 / l) := by
    unfold μ_η
    rw [Measure.restrict_apply_univ, Real.volume_Icc, show 2 / l - -2 / l = 4 / l by ring]
  have hν_univ : ν_tot univ = ENNReal.ofReal (8 * Real.pi * b_band) := by
    unfold ν_tot
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      hμu_univ, hμs_univ, hμη_univ, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [l]; field_simp [hbb.ne', ht.ne']; ring
  -- Define nonnegative measurable function g(u, s, η₀) := (1 + s^2) * (‖H‖ + 2‖H'‖)
  let g : ℝ × ℝ × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((1 + q.2.1 ^ 2) *
      (‖HSlice bandPsi b_band t μ Q w B q.2.2 q.2.1 q.1‖ +
        2 * ‖HSlice bandPsiDeriv b_band t μ Q w B q.2.2 q.2.1 q.1‖))
  have hg_meas : Measurable g := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    have hc1 := (hH_cont.comp ((continuous_const (y := B)).prodMk (continuous_snd.comp continuous_snd) |>.prodMk
      ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).norm
    have hc2 := (hHD_cont.comp ((continuous_const (y := B)).prodMk (continuous_snd.comp continuous_snd) |>.prodMk
      ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).norm
    exact ((continuous_const.add ((continuous_fst.comp continuous_snd).pow 2)).mul
      (hc1.add (continuous_const.mul hc2))).measurable
  -- Step A: Bound ENNReal.ofReal |Re(...)| ≤ ENNReal.ofReal (2*t)⁻¹ * ∫⁻ q, g q ∂ν_tot
  set I_y : ℂ := ∫ η₀ in Set.Icc (-2 / l) (2 / l),
    Complex.exp (((-((rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) * Complex.I) *
      ∫ s : ℝ, Complex.exp (((s * l * η₀ : ℝ) : ℂ) * Complex.I) *
        HSlice bandPsi b_band t μ Q w B η₀ s ((rot (j := 1) Q y) 1)
  have hlin_bd : ENNReal.ofReal |I_y.re| ≤
      ENNReal.ofReal (2 * t)⁻¹ * ∫⁻ q, g q ∂ν_tot := by
    have hofR_eNorm : ∀ z : ℂ, ENNReal.ofReal ‖z‖ = ‖z‖ₑ := fun z =>
      (Real.eNorm_eq_ofReal (norm_nonneg z)).symm.trans (eNorm_norm z)
    calc ENNReal.ofReal |I_y.re|
        ≤ ENNReal.ofReal ‖I_y‖ := ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
      _ = ‖I_y‖ₑ := hofR_eNorm I_y
      _ ≤ ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l),
            ‖Complex.exp (((-((rot (j := 1) Q y) 0) * η₀ : ℝ) : ℂ) * Complex.I) *
              ∫ s : ℝ, Complex.exp (((s * l * η₀ : ℝ) : ℂ) * Complex.I) *
                HSlice bandPsi b_band t μ Q w B η₀ s ((rot (j := 1) Q y) 1)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), ∫⁻ s : ℝ,
            ENNReal.ofReal ‖HSlice bandPsi b_band t μ Q w B η₀ s ((rot (j := 1) Q y) 1)‖ := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun η₀ _ => ?_)
          rw [eNorm_mul, ← hofR_eNorm (Complex.exp _), Complex.norm_exp_ofReal_mul_I,
            ENNReal.ofReal_one, one_mul]
          refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
          rw [eNorm_mul, ← hofR_eNorm (Complex.exp _), Complex.norm_exp_ofReal_mul_I,
            ENNReal.ofReal_one, one_mul, ← hofR_eNorm]
      _ ≤ ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), ∫⁻ s : ℝ,
            ENNReal.ofReal (2 * t)⁻¹ * ∫⁻ u in Set.Icc a c,
              ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
                2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖) := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun η₀ _ => ?_)
          refine lintegral_mono fun s => ?_
          have hftc := hftc_bound η₀ s ((rot (j := 1) Q y) 1) hy₁
          have hint_u : IntegrableOn (fun u => ‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
              2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖) (Set.Icc a c) volume := by
            have hc1 := (hH_cont.comp ((continuous_const (y := (B, η₀))).prodMk
              ((continuous_const (y := s)).prodMk continuous_id))).norm
            have hc2 := (hHD_cont.comp ((continuous_const (y := (B, η₀))).prodMk
              ((continuous_const (y := s)).prodMk continuous_id))).norm
            exact (hc1.add (continuous_const.mul hc2)).continuousOn.integrableOn_compact isCompact_Icc
          calc ENNReal.ofReal ‖HSlice bandPsi b_band t μ Q w B η₀ s ((rot (j := 1) Q y) 1)‖
              ≤ ENNReal.ofReal ((2 * t)⁻¹ * ∫ u in Set.Icc a c,
                  (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
                    2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖)) := ENNReal.ofReal_le_ofReal hftc
            _ = ENNReal.ofReal (2 * t)⁻¹ * ∫⁻ u in Set.Icc a c,
                  ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
                    2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖) := by
                rw [ENNReal.ofReal_mul (by positivity),
                  ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ => by positivity)]
      _ = ENNReal.ofReal (2 * t)⁻¹ * ∫⁻ q, g q ∂ν_tot := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          -- Rewrite ∫⁻ q, g q ∂ν_tot by Tonelli
          have hm1 : Measurable (fun p : ℝ × ℝ × ℝ => g p) := hg_meas
          unfold ν_tot
          rw [lintegral_prod _ hm1.aemeasurable]
          have hswap1 : ∀ u : ℝ, ∫⁻ p : ℝ × ℝ, g (u, p) ∂(μ_s.prod μ_η) =
              ∫⁻ s : ℝ, ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l),
                ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
                  2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖) := fun u => by
            rw [lintegral_prod (fun p : ℝ × ℝ => g (u, p)) (hm1.comp (measurable_const.prodMk measurable_id)).aemeasurable]
            unfold μ_s
            have hμs_meas : Measurable (fun s : ℝ => ENNReal.ofReal (1 + s ^ 2)⁻¹) :=
              (ENNReal.continuous_ofReal.comp
                (Continuous.inv₀ (continuous_const.add (continuous_id.pow 2))
                  (fun s => (show (0 : ℝ) < 1 + s ^ 2 by positivity).ne'))).measurable
            have hmg : Measurable (fun x : ℝ => ∫⁻ y : ℝ, g (u, x, y) ∂μ_η) :=
              (hm1.comp (measurable_const.prodMk measurable_id)).lintegral_prod_right'
            rw [lintegral_withDensity_eq_lintegral_mul _ hμs_meas hmg]
            refine lintegral_congr fun s => ?_
            dsimp only [Pi.mul_apply]
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Icc fun η₀ _ => ?_
            dsimp only [g]
            rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
              inv_mul_cancel₀ (show (1 + s ^ 2 : ℝ) ≠ 0 by positivity), one_mul]
          simp_rw [hswap1]
          have hm_uη : Measurable (fun p : ℝ × ℝ =>
              ∫⁻ s : ℝ, ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B p.2 s p.1‖ +
                2 * ‖HSlice bandPsiDeriv b_band t μ Q w B p.2 s p.1‖)) := by
            have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
                ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B q.1.2 q.2 q.1.1‖ +
                  2 * ‖HSlice bandPsiDeriv b_band t μ Q w B q.1.2 q.2 q.1.1‖)) := by
              refine ENNReal.continuous_ofReal.measurable.comp ?_
              have hc1 := (hH_cont.comp (((continuous_const (y := B)).prodMk (continuous_snd.comp continuous_fst)).prodMk
                (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))).norm
              have hc2 := (hHD_cont.comp (((continuous_const (y := B)).prodMk (continuous_snd.comp continuous_fst)).prodMk
                (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))).norm
              exact hc1.add (continuous_const.mul hc2) |>.measurable
            exact hm3.lintegral_prod_right'
          have hswap_sη : ∀ u : ℝ,
              ∫⁻ s : ℝ, ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l),
                ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
                  2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖) =
              ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), ∫⁻ s : ℝ,
                ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B η₀ s u‖ +
                  2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ s u‖) := fun u => by
            have hm2 : Measurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B p.2 p.1 u‖ +
                  2 * ‖HSlice bandPsiDeriv b_band t μ Q w B p.2 p.1 u‖)) := by
              refine ENNReal.continuous_ofReal.measurable.comp ?_
              have hc1 := (hH_cont.comp (((continuous_const (y := B)).prodMk continuous_snd).prodMk
                (continuous_fst.prodMk (continuous_const (y := u))))).norm
              have hc2 := (hHD_cont.comp (((continuous_const (y := B)).prodMk continuous_snd).prodMk
                (continuous_fst.prodMk (continuous_const (y := u))))).norm
              exact (hc1.add (continuous_const.mul hc2)).measurable
            exact lintegral_lintegral_swap hm2.aemeasurable
          simp_rw [hswap_sη]
          conv_rhs => rw [lintegral_lintegral_swap hm_uη.aemeasurable]
          refine setLIntegral_congr_fun measurableSet_Icc fun η₀ _ => ?_
          have hm_us : Measurable (fun p : ℝ × ℝ =>
              ENNReal.ofReal (‖HSlice bandPsi b_band t μ Q w B η₀ p.2 p.1‖ +
                2 * ‖HSlice bandPsiDeriv b_band t μ Q w B η₀ p.2 p.1‖)) := by
            refine ENNReal.continuous_ofReal.measurable.comp ?_
            have hc1 := (hH_cont.comp (((continuous_const (y := B)).prodMk (continuous_const (y := η₀))).prodMk
              (continuous_snd.prodMk continuous_fst))).norm
            have hc2 := (hHD_cont.comp (((continuous_const (y := B)).prodMk (continuous_const (y := η₀))).prodMk
              (continuous_snd.prodMk continuous_fst))).norm
            exact (hc1.add (continuous_const.mul hc2)).measurable
          exact (lintegral_lintegral_swap hm_us.aemeasurable).symm
  -- Step B: Apply ENNReal Cauchy-Schwarz (∫⁻ g dν)² ≤ ν(univ) * ∫⁻ g² dν
  have hcs : (∫⁻ q, g q ∂ν_tot) ^ 2 ≤ ν_tot univ * ∫⁻ q, g q ^ 2 ∂ν_tot := by
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν_tot
      (Real.HolderConjugate.two_two) (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hg_meas.aemeasurable
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one] at hholder
    have hpow := ENNReal.rpow_le_rpow hholder (show (0 : ℝ) ≤ 2 by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
    have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h12, ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_two] at hpow
    refine hpow.trans_eq ?_
    congr 1
    exact lintegral_congr fun q => ENNReal.rpow_two (g q)
  -- Step C: Evaluate ∫⁻ g² dν_tot ≤ 8 * M_int
  have hg2_le : ∫⁻ q, g q ^ 2 ∂ν_tot ≤ ENNReal.ofReal 8 * M_int := by
    have hg2_pt : ∀ q : ℝ × ℝ × ℝ,
        g q ^ 2 ≤ ENNReal.ofReal 8 * ENNReal.ofReal ((1 + q.2.1 ^ 2) ^ 2 *
          (‖HSlice bandPsi b_band t μ Q w B q.2.2 q.2.1 q.1‖ ^ 2 +
            ‖HSlice bandPsiDeriv b_band t μ Q w B q.2.2 q.2.1 q.1‖ ^ 2)) := fun q => by
      dsimp only [g]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow]
      have hsq : (‖HSlice bandPsi b_band t μ Q w B q.2.2 q.2.1 q.1‖ +
          2 * ‖HSlice bandPsiDeriv b_band t μ Q w B q.2.2 q.2.1 q.1‖) ^ 2 ≤
          8 * (‖HSlice bandPsi b_band t μ Q w B q.2.2 q.2.1 q.1‖ ^ 2 +
            ‖HSlice bandPsiDeriv b_band t μ Q w B q.2.2 q.2.1 q.1‖ ^ 2) := by
        nlinarith [sq_nonneg (‖HSlice bandPsi b_band t μ Q w B q.2.2 q.2.1 q.1‖ -
          ‖HSlice bandPsiDeriv b_band t μ Q w B q.2.2 q.2.1 q.1‖),
          sq_nonneg ‖HSlice bandPsi b_band t μ Q w B q.2.2 q.2.1 q.1‖,
          sq_nonneg ‖HSlice bandPsiDeriv b_band t μ Q w B q.2.2 q.2.1 q.1‖]
      nlinarith [sq_nonneg (1 + q.2.1 ^ 2)]
    calc ∫⁻ q, g q ^ 2 ∂ν_tot
        ≤ ∫⁻ q, ENNReal.ofReal 8 * ENNReal.ofReal ((1 + q.2.1 ^ 2) ^ 2 *
            (‖HSlice bandPsi b_band t μ Q w B q.2.2 q.2.1 q.1‖ ^ 2 +
              ‖HSlice bandPsiDeriv b_band t μ Q w B q.2.2 q.2.1 q.1‖ ^ 2)) ∂ν_tot :=
          lintegral_mono hg2_pt
      _ = ENNReal.ofReal 8 * ∫⁻ q, ENNReal.ofReal ((1 + q.2.1 ^ 2) ^ 2 *
            (‖HSlice bandPsi b_band t μ Q w B q.2.2 q.2.1 q.1‖ ^ 2 +
              ‖HSlice bandPsiDeriv b_band t μ Q w B q.2.2 q.2.1 q.1‖ ^ 2)) ∂ν_tot :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal 8 * M_int := by
          congr 1
          have hm2 : Measurable (fun q : ℝ × ℝ × ℝ => ENNReal.ofReal ((1 + q.2.1 ^ 2) ^ 2 *
              (‖HSlice bandPsi b_band t μ Q w B q.2.2 q.2.1 q.1‖ ^ 2 +
                ‖HSlice bandPsiDeriv b_band t μ Q w B q.2.2 q.2.1 q.1‖ ^ 2))) := by
            refine ENNReal.continuous_ofReal.measurable.comp ?_
            have hc1 := (hH_cont.comp (((continuous_const (y := B)).prodMk (continuous_snd.comp continuous_snd)).prodMk
              ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).norm.pow 2
            have hc2 := (hHD_cont.comp (((continuous_const (y := B)).prodMk (continuous_snd.comp continuous_snd)).prodMk
              ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).norm.pow 2
            exact (((continuous_const.add ((continuous_fst.comp continuous_snd).pow 2)).pow 2).mul
              (hc1.add hc2)).measurable
          unfold ν_tot M_int
          rw [lintegral_prod _ hm2.aemeasurable]
          refine setLIntegral_congr_fun measurableSet_Icc fun u _ => ?_
          dsimp only
          rw [lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal ((1 + p.1 ^ 2) ^ 2 *
              (‖HSlice bandPsi b_band t μ Q w B p.2 p.1 u‖ ^ 2 +
                ‖HSlice bandPsiDeriv b_band t μ Q w B p.2 p.1 u‖ ^ 2)))
            (hm2.comp (measurable_const.prodMk measurable_id)).aemeasurable]
          unfold μ_s
          have hμs_meas : Measurable (fun s : ℝ => ENNReal.ofReal (1 + s ^ 2)⁻¹) :=
            (ENNReal.continuous_ofReal.comp
              (Continuous.inv₀ (continuous_const.add (continuous_id.pow 2))
                (fun s => (show (0 : ℝ) < 1 + s ^ 2 by positivity).ne'))).measurable
          have hmg2 : Measurable (fun x : ℝ => ∫⁻ y : ℝ, ENNReal.ofReal ((1 + (x, y).1 ^ 2) ^ 2 *
              (‖HSlice bandPsi b_band t μ Q w B (x, y).2 (x, y).1 u‖ ^ 2 +
                ‖HSlice bandPsiDeriv b_band t μ Q w B (x, y).2 (x, y).1 u‖ ^ 2)) ∂μ_η) :=
            (hm2.comp (measurable_const.prodMk measurable_id)).lintegral_prod_right'
          rw [lintegral_withDensity_eq_lintegral_mul _ hμs_meas hmg2]
          refine lintegral_congr fun s => ?_
          dsimp only [Pi.mul_apply]
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Icc fun η₀ _ => ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hs_ne : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
          field_simp [hs_ne]
  -- Combine Step A, Step B, Step C
  calc ENNReal.ofReal (I_y.re ^ 2)
      = (ENNReal.ofReal |I_y.re|) ^ 2 := by
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ (ENNReal.ofReal (2 * t)⁻¹ * ∫⁻ q, g q ∂ν_tot) ^ 2 :=
        pow_le_pow_left hlin_bd 2
    _ = (ENNReal.ofReal (2 * t)⁻¹) ^ 2 * (∫⁻ q, g q ∂ν_tot) ^ 2 := mul_pow _ _ 2
    _ ≤ (ENNReal.ofReal (2 * t)⁻¹) ^ 2 * (ν_tot univ * (ENNReal.ofReal 8 * M_int)) := by
        gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left hg2_le zero_le)
    _ = ENNReal.ofReal (16 * Real.pi * b_band / t ^ 2) * M_int := by
        rw [hν_univ, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp [ht.ne']; ring

/-- Inner slice sum for `binMeasure`: for fixed `z`, the 5D Gaussian times 1D Cauchy decay
integrated against `μ_j = binMeasure` is bounded by `C(b) * τ_j * l^s`. -/
private lemma lintegral_binMeasure_gauss_cauchy_le (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    {R b s K t b_band : ℝ} (hb : 0 < b) (hK : 0 < K) (hbb : 0 < b_band) (hbb2 : b_band ≤ 2)
    (ht : 0 < t) (ω : OmegaIdx b b_band) {Q : Matrix.orthogonalGroup (Fin 2) ℝ} {w : Mat 4 1}
    (hQ : Q ∈ omegaQSet ω) (hw : w ∈ omegaWSet ω) (j : ℕ) (z : Z 4 2) :
    let l := t / b_band
    let μ_j := binMeasure ρ R s K l t (omegaPhiCenter ω) (wRow (omegaWCenter ω)) j
    let fQ : Z 4 2 → E 5 := fun x => splitCons5 ((rot (j := 1) Q x.2) 0) x.1
    ∫⁻ z', ENNReal.ofReal (Real.exp (-‖fQ z - fQ z'‖ ^ 2 / l ^ 2) *
        (1 + ((slabProj Q w z' - slabProj Q w z) / t) ^ 2)⁻¹) ∂μ_j ≤
      ENNReal.ofReal ((9 * (2 * (⌈4 + 8 * b⌉₊ + 1 : ℝ) + 3) ^ 6 *
        (∑' m : ℕ, Real.exp (-(m : ℝ) ^ 2) * ((m : ℝ) + 1) ^ (6 : ℝ)) *
        (∑' ks : ℤ, (4 : ℝ) * (1 + (ks : ℝ) ^ 2)⁻¹)) * binTau K j * l ^ s) := by
  intro l μ_j fQ
  have hl : 0 < l := div_pos ht hbb
  set M_b : ℕ := ⌈4 + 8 * b⌉₊ + 1
  have hMb_ge : 4 + 8 * b ≤ (M_b : ℝ) := by
    have := Nat.le_ceil (4 + 8 * b); push_cast [M_b]; linarith
  have hsum_m : Summable (fun m : ℕ => Real.exp (-(m : ℝ) ^ 2) * ((m : ℝ) + 1) ^ (6 : ℝ)) := by
    simpa [neg_one_mul] using summable_exp_neg_sq_mul_rpow (β := 1) (d := 6) zero_lt_one (by norm_num)
  have hsum_ks : Summable (fun ks : ℤ => (4 : ℝ) * (1 + (ks : ℝ) ^ 2)⁻¹) := by
    refine Summable.mul_left 4 ?_
    have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℤ)) := by
        have hbase := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
        refine hbase.congr fun n => ?_
        simp [zpow_neg, Nat.cast_succ]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.mul_left 2)
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
        show 2 * (((n : ℝ) + 1) ^ 2)⁻¹ = 2 / ((n : ℝ) + 1) ^ 2 by ring]
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, ?_⟩
    exact hnat.congr fun n => by simp
  -- Slice decomposition S(m, ks)
  let Sl : ℕ × ℤ → Set (Z 4 2) := fun p =>
    {z' | (p.1 : ℝ) * l ≤ ‖fQ z - fQ z'‖ ∧ ‖fQ z - fQ z'‖ < ((p.1 : ℝ) + 1) * l ∧
      (p.2 : ℝ) * t ≤ slabProj Q w z' - slabProj Q w z ∧
      slabProj Q w z' - slabProj Q w z < ((p.2 : ℝ) + 1) * t}
  have hSl_meas : ∀ p : ℕ × ℤ, MeasurableSet (Sl p) := fun p => by
    have hfQ_cont : Continuous fQ :=
      continuous_splitCons5.comp ((((continuous_apply (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
        (continuous_rot_pair.comp ((continuous_const (y := Q)).prodMk continuous_snd))).prodMk continuous_fst)
    have h1 : Continuous (fun z' : Z 4 2 => ‖fQ z - fQ z'‖) := (continuous_const.sub hfQ_cont).norm
    have h2 : Continuous (fun z' : Z 4 2 => slabProj Q w z' - slabProj Q w z) :=
      (continuous_slabProj_z Q w).sub continuous_const
    dsimp only [Sl]
    simp only [Set.ofPred_and]
    exact (measurableSet_le measurable_const h1.measurable).inter
      ((measurableSet_lt h1.measurable measurable_const).inter
        ((measurableSet_le measurable_const h2.measurable).inter
          (measurableSet_lt h2.measurable measurable_const)))
  have hcov : (univ : Set (Z 4 2)) = ⋃ p : ℕ × ℤ, Sl p := by
    ext z'; simp only [mem_univ, mem_iUnion, true_iff, Sl, Set.mem_ofPred_eq]
    refine ⟨(⌊‖fQ z - fQ z'‖ / l⌋₊, ⌊(slabProj Q w z' - slabProj Q w z) / t⌋), ?_, ?_, ?_, ?_⟩
    · exact (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (norm_nonneg _) hl.le))
    · exact (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
    · exact (le_div_iff₀ ht).mp (Int.floor_le _)
    · exact (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
  -- Measure bound on each slice Sl (m, ks)
  have hSl_meas_bd : ∀ p : ℕ × ℤ,
      μ_j (Sl p) ≤ ENNReal.ofReal (9 * (2 * (M_b : ℝ) + 3) ^ 6 * ((p.1 : ℝ) + 1) ^ (6 : ℝ) * binTau K j * l ^ s) := by
    intro ⟨m, ks⟩
    rcases Set.eq_empty_or_nonempty (Sl (m, ks)) with hemp | ⟨z₀, hz₀⟩
    · rw [hemp, measure_empty]; exact zero_le
    · -- Bound every z' ∈ Sl (m, ks) within coordinate radius (M_b * (m + 1)) * l of z₀
      have hcoord_rad : ∀ z' ∈ Sl (m, ks),
          (∀ i : Fin 4, |z'.1 i - z₀.1 i| ≤ (M_b : ℝ) * ((m : ℝ) + 1) * l) ∧
          (∀ r : Fin 2, |z'.2 r - z₀.2 r| ≤ (M_b : ℝ) * ((m : ℝ) + 1) * l) := by
        intro z' hz'
        have hf_diff : ‖fQ z' - fQ z₀‖ ≤ 2 * ((m : ℝ) + 1) * l := by
          have htri : ‖fQ z' - fQ z₀‖ ≤ ‖fQ z - fQ z'‖ + ‖fQ z - fQ z₀‖ := by
            have := norm_sub_le (fQ z - fQ z₀) (fQ z - fQ z')
            rw [sub_sub_sub_cancel_left] at this
            linarith
          linarith [hz'.2.1, hz₀.2.1]
        have hf_sq : ‖fQ z' - fQ z₀‖ ^ 2 =
            ((rot (j := 1) Q (z'.2 - z₀.2)) 0) ^ 2 + ‖z'.1 - z₀.1‖ ^ 2 := by
          have hsub_f : fQ z' - fQ z₀ =
              splitCons5 ((rot (j := 1) Q (z'.2 - z₀.2)) 0) (z'.1 - z₀.1) := by
            ext idx
            refine Fin.cases ?_ ?_ idx
            · change (rot (j := 1) Q z'.2) 0 - (rot (j := 1) Q z₀.2) 0 = (rot (j := 1) Q (z'.2 - z₀.2)) 0
              simp [rot, map_sub]
            · intro i; rfl
          rw [hsub_f, norm_splitCons5_sq]
        have hn1 : ‖z'.1 - z₀.1‖ ≤ 2 * ((m : ℝ) + 1) * l := by
          rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
          nlinarith [sq_nonneg ((rot (j := 1) Q (z'.2 - z₀.2)) 0),
            pow_le_pow_left₀ (norm_nonneg _) hf_diff 2]
        have hrot0 : |(rot (j := 1) Q (z'.2 - z₀.2)) 0| ≤ 2 * ((m : ℝ) + 1) * l := by
          rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
          nlinarith [sq_nonneg ‖z'.1 - z₀.1‖, pow_le_pow_left₀ (norm_nonneg _) hf_diff 2]
        have hsl_diff : |slabProj Q w z' - slabProj Q w z₀| ≤ t := by
          rw [abs_le]
          exact ⟨by linarith [hz'.2.2.1, hz₀.2.2.2], by linarith [hz'.2.2.2, hz₀.2.2.1]⟩
        have hrot1 : |(rot (j := 1) Q (z'.2 - z₀.2)) 1| ≤ (2 + 8 * b) * ((m : ℝ) + 1) * l := by
          have heq1 : (rot (j := 1) Q (z'.2 - z₀.2)) 1 =
              (slabProj Q w z' - slabProj Q w z₀) + inner ℝ (wRow w) (z'.1 - z₀.1) := by
            unfold slabProj; simp [rot, map_sub, inner_sub_right]; ring
          have hw_bd : ‖wRow w‖ ≤ 4 * b := norm_wRow_le_of_mem_box hb.le (omegaWSet_subset_box hb ω hw)
          have ht_le : t ≤ 2 * l := by
            have : t = b_band * l := by simp only [l]; field_simp [hbb.ne']
            nlinarith
          have h1m : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          rw [heq1]
          calc |(slabProj Q w z' - slabProj Q w z₀) + inner ℝ (wRow w) (z'.1 - z₀.1)|
              ≤ |slabProj Q w z' - slabProj Q w z₀| + |inner ℝ (wRow w) (z'.1 - z₀.1)| := abs_add_le _ _
            _ ≤ t + ‖wRow w‖ * ‖z'.1 - z₀.1‖ := add_le_add hsl_diff (abs_real_inner_le_norm _ _)
            _ ≤ 2 * l + (4 * b) * (2 * ((m : ℝ) + 1) * l) := by gcongr
            _ ≤ 2 * ((m : ℝ) + 1) * l + (4 * b) * (2 * ((m : ℝ) + 1) * l) := by nlinarith
            _ = (2 + 8 * b) * ((m : ℝ) + 1) * l := by ring
        have hn2 : ‖z'.2 - z₀.2‖ ≤ (4 + 8 * b) * ((m : ℝ) + 1) * l := by
          rw [← norm_rot Q (z'.2 - z₀.2), ← sq_le_sq₀ (norm_nonneg _) (by positivity),
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          have ha2 : ((rot (j := 1) Q (z'.2 - z₀.2)) 0) ^ 2 ≤ (2 * ((m : ℝ) + 1) * l) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrot0 2
          have hb2 : ((rot (j := 1) Q (z'.2 - z₀.2)) 1) ^ 2 ≤ ((2 + 8 * b) * ((m : ℝ) + 1) * l) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrot1 2
          nlinarith [sq_nonneg (((m : ℝ) + 1) * l)]
        have hpos_ml : 0 < ((m : ℝ) + 1) * l := by positivity
        constructor
        · intro i
          have hi : |z'.1 i - z₀.1 i| ≤ ‖z'.1 - z₀.1‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z'.1 - z₀.1) i
          exact hi.trans (hn1.trans (by nlinarith [hMb_ge, hpos_ml]))
        · intro r
          have hr : |z'.2 r - z₀.2 r| ≤ ‖z'.2 - z₀.2‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z'.2 - z₀.2) r
          exact hr.trans (hn2.trans (by nlinarith [hMb_ge, hpos_ml]))
      -- Cover Sl (m, ks) by a Finset of cubes of cardinality ≤ (2 * M_b + 3)^6 * (m + 1)^6
      set rad : ℤ := (M_b : ℤ) * ((m : ℤ) + 1) + 1
      let F_cubes : Finset CubeIdx :=
        (Fintype.piFinset fun i : Fin 4 => Finset.Icc (⌊z₀.1 i / l⌋ - rad) (⌊z₀.1 i / l⌋ + rad)) ×ˢ
        (Fintype.piFinset fun r : Fin 2 => Finset.Icc (⌊z₀.2 r / l⌋ - rad) (⌊z₀.2 r / l⌋ + rad))
      have hF_cov : Sl (m, ks) ⊆ ⋃ c ∈ F_cubes,
          cubeSet l c ∩ {z' | |slabProj Q w z' - (slabProj Q w z + ((ks : ℝ) + 1 / 2) * t)| ≤ t} := by
        intro z' hz'
        set c : CubeIdx := (fun i => ⌊z'.1 i / l⌋, fun r => ⌊z'.2 r / l⌋)
        have hcr := hcoord_rad z' hz'
        have hfloor_bd : ∀ (x x₀ : ℝ), |x - x₀| ≤ (M_b : ℝ) * ((m : ℝ) + 1) * l →
            ⌊x₀ / l⌋ - rad ≤ ⌊x / l⌋ ∧ ⌊x / l⌋ ≤ ⌊x₀ / l⌋ + rad := fun x x₀ hdist => by
          have hdiv : |x / l - x₀ / l| ≤ (M_b : ℝ) * ((m : ℝ) + 1) := by
            rw [← sub_div, abs_div, abs_of_pos hl]
            exact (div_le_iff₀ hl).mpr hdist
          have h1 : (⌊x₀ / l⌋ : ℝ) - (rad : ℝ) ≤ (⌊x / l⌋ : ℝ) := by
            have := Int.floor_le (x₀ / l)
            have := Int.lt_floor_add_one (x / l)
            have hrad_r : (rad : ℝ) = (M_b : ℝ) * ((m : ℝ) + 1) + 1 := by push_cast [rad]; ring
            linarith [(abs_le.mp hdiv).1]
          have h2 : (⌊x / l⌋ : ℝ) ≤ (⌊x₀ / l⌋ : ℝ) + (rad : ℝ) := by
            have := Int.floor_le (x / l)
            have := Int.lt_floor_add_one (x₀ / l)
            have hrad_r : (rad : ℝ) = (M_b : ℝ) * ((m : ℝ) + 1) + 1 := by push_cast [rad]; ring
            linarith [(abs_le.mp hdiv).2]
          exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        refine Set.mem_biUnion (x := c) ?_ ⟨?_, ?_⟩
        · simp only [F_cubes, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
          exact ⟨fun i => hfloor_bd (z'.1 i) (z₀.1 i) (hcr.1 i),
            fun r => hfloor_bd (z'.2 r) (z₀.2 r) (hcr.2 r)⟩
        · constructor
          · intro i; exact ⟨(le_div_iff₀ hl).mp (Int.floor_le _), (div_lt_iff₀ hl).mp (Int.lt_floor_add_one _)⟩
          · intro r; exact ⟨(le_div_iff₀ hl).mp (Int.floor_le _), (div_lt_iff₀ hl).mp (Int.lt_floor_add_one _)⟩
        · change |slabProj Q w z' - (slabProj Q w z + ((ks : ℝ) + 1 / 2) * t)| ≤ t
          rw [abs_le]
          exact ⟨by linarith [hz'.2.2.1], by linarith [hz'.2.2.2]⟩
      have hF_card : (F_cubes.card : ℝ) ≤ (2 * (M_b : ℝ) + 3) ^ 6 * ((m : ℝ) + 1) ^ (6 : ℝ) := by
        have hIcc_card : ∀ a : ℤ, ((Finset.Icc (a - rad) (a + rad)).card : ℝ) ≤
            (2 * (M_b : ℝ) + 3) * ((m : ℝ) + 1) := fun a => by
          have hcard : (Finset.Icc (a - rad) (a + rad)).card = (2 * rad + 1).toNat := by
            rw [Int.card_Icc]; congr 1; ring
          have hnn : 0 ≤ 2 * rad + 1 := by dsimp only [rad]; positivity
          rw [hcard]
          have hcast : ((2 * rad + 1).toNat : ℝ) = ((2 * rad + 1 : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          rw [hcast]
          have : ((2 * rad + 1 : ℤ) : ℝ) = 2 * (M_b : ℝ) * ((m : ℝ) + 1) + 3 := by
            push_cast [rad]; ring
          rw [this]
          have h1m : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          nlinarith
        have hcard_eq : F_cubes.card =
            (∏ i : Fin 4, (Finset.Icc (⌊z₀.1 i / l⌋ - rad) (⌊z₀.1 i / l⌋ + rad)).card) *
            (∏ r : Fin 2, (Finset.Icc (⌊z₀.2 r / l⌋ - rad) (⌊z₀.2 r / l⌋ + rad)).card) := by
          simp [F_cubes, Finset.card_product, Fintype.card_piFinset]
        rw [hcard_eq, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
        have hp4 : ∏ i : Fin 4, ((Finset.Icc (⌊z₀.1 i / l⌋ - rad) (⌊z₀.1 i / l⌋ + rad)).card : ℝ) ≤
            ((2 * (M_b : ℝ) + 3) * ((m : ℝ) + 1)) ^ 4 := by
          calc _ ≤ ∏ _i : Fin 4, ((2 * (M_b : ℝ) + 3) * ((m : ℝ) + 1)) := by
                gcongr with i _; exact hIcc_card _
            _ = _ := by simp
        have hp2 : ∏ r : Fin 2, ((Finset.Icc (⌊z₀.2 r / l⌋ - rad) (⌊z₀.2 r / l⌋ + rad)).card : ℝ) ≤
            ((2 * (M_b : ℝ) + 3) * ((m : ℝ) + 1)) ^ 2 := by
          calc _ ≤ ∏ _r : Fin 2, ((2 * (M_b : ℝ) + 3) * ((m : ℝ) + 1)) := by
                gcongr with r _; exact hIcc_card _
            _ = _ := by simp
        have h6 : ((m : ℝ) + 1) ^ (6 : ℝ) = ((m : ℝ) + 1) ^ (6 : ℕ) := Real.rpow_natCast _ 6
        rw [h6]
        calc _ ≤ ((2 * (M_b : ℝ) + 3) * ((m : ℝ) + 1)) ^ 4 *
              ((2 * (M_b : ℝ) + 3) * ((m : ℝ) + 1)) ^ 2 := by gcongr
          _ = (2 * (M_b : ℝ) + 3) ^ 6 * ((m : ℝ) + 1) ^ (6 : ℕ) := by ring
      calc μ_j (Sl (m, ks))
          ≤ μ_j (⋃ c ∈ F_cubes, cubeSet l c ∩
              {z' | |slabProj Q w z' - (slabProj Q w z + ((ks : ℝ) + 1 / 2) * t)| ≤ t}) :=
            measure_mono hF_cov
        _ ≤ ∑ c ∈ F_cubes, μ_j (cubeSet l c ∩
              {z' | |slabProj Q w z' - (slabProj Q w z + ((ks : ℝ) + 1 / 2) * t)| ≤ t}) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _c ∈ F_cubes, ENNReal.ofReal (9 * binTau K j * l ^ s) :=
            Finset.sum_le_sum fun c _ => binMeasure_cube_slab_le ρ hb hbb ht ω hQ hw c j _
        _ = ENNReal.ofReal (F_cubes.card : ℝ) * ENNReal.ofReal (9 * binTau K j * l ^ s) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal ((F_cubes.card : ℝ) * (9 * binTau K j * l ^ s)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((2 * (M_b : ℝ) + 3) ^ 6 * ((m : ℝ) + 1) ^ (6 : ℝ) * (9 * binTau K j * l ^ s)) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hF_card ?_)
            have := binTau_pos hK j; positivity
        _ = ENNReal.ofReal (9 * (2 * (M_b : ℝ) + 3) ^ 6 * ((m : ℝ) + 1) ^ (6 : ℝ) * binTau K j * l ^ s) := by
            congr 1; ring
  -- Now sum over p = (m, ks) ∈ ℕ × ℤ
  have hks_bound : ∀ (ks : ℤ) (r : ℝ), (ks : ℝ) ≤ r → r < (ks : ℝ) + 1 →
      (1 + r ^ 2)⁻¹ ≤ 4 * (1 + (ks : ℝ) ^ 2)⁻¹ := by
    intro ks r h1 h2
    have hpoly : 1 + (ks : ℝ) ^ 2 ≤ 4 * (1 + r ^ 2) := by
      by_cases hpos : 0 ≤ ks
      · have hkr : (0 : ℝ) ≤ (ks : ℝ) := by exact_mod_cast hpos
        nlinarith
      · by_cases hm1 : ks = -1
        · subst hm1; norm_num; nlinarith [sq_nonneg r]
        · have hle2 : (ks : ℝ) ≤ -2 := by exact_mod_cast (show ks ≤ -2 by omega)
          nlinarith
    rw [show 4 * (1 + (ks : ℝ) ^ 2)⁻¹ = 4 / (1 + (ks : ℝ) ^ 2) by ring, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hprod_sum : Summable (fun p : ℕ × ℤ =>
      (Real.exp (-(p.1 : ℝ) ^ 2) * ((p.1 : ℝ) + 1) ^ (6 : ℝ)) *
      ((4 : ℝ) * (1 + (p.2 : ℝ) ^ 2)⁻¹)) :=
    hsum_m.mul_of_nonneg hsum_ks (fun _ => by positivity) (fun _ => by positivity)
  calc ∫⁻ z', ENNReal.ofReal (Real.exp (-‖fQ z - fQ z'‖ ^ 2 / l ^ 2) *
          (1 + ((slabProj Q w z' - slabProj Q w z) / t) ^ 2)⁻¹) ∂μ_j
      = ∫⁻ z' in ⋃ p : ℕ × ℤ, Sl p, ENNReal.ofReal (Real.exp (-‖fQ z - fQ z'‖ ^ 2 / l ^ 2) *
          (1 + ((slabProj Q w z' - slabProj Q w z) / t) ^ 2)⁻¹) ∂μ_j := by
        rw [← hcov, Measure.restrict_univ]
    _ ≤ ∑' p : ℕ × ℤ, ∫⁻ z' in Sl p, ENNReal.ofReal (Real.exp (-‖fQ z - fQ z'‖ ^ 2 / l ^ 2) *
          (1 + ((slabProj Q w z' - slabProj Q w z) / t) ^ 2)⁻¹) ∂μ_j :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' p : ℕ × ℤ, ENNReal.ofReal (Real.exp (-(p.1 : ℝ) ^ 2) * (4 * (1 + (p.2 : ℝ) ^ 2)⁻¹)) *
          μ_j (Sl p) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        calc ∫⁻ z' in Sl p, ENNReal.ofReal (Real.exp (-‖fQ z - fQ z'‖ ^ 2 / l ^ 2) *
              (1 + ((slabProj Q w z' - slabProj Q w z) / t) ^ 2)⁻¹) ∂μ_j
            ≤ ∫⁻ _z' in Sl p, ENNReal.ofReal (Real.exp (-(p.1 : ℝ) ^ 2) * (4 * (1 + (p.2 : ℝ) ^ 2)⁻¹)) ∂μ_j := by
              refine setLIntegral_mono_ae' (hSl_meas p) (ae_of_all _ fun z' hz' => ENNReal.ofReal_le_ofReal ?_)
              refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le
              · refine Real.exp_le_exp.mpr ?_
                have hsq : ((p.1 : ℝ) * l) ^ 2 ≤ ‖fQ z - fQ z'‖ ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hz'.1 2
                have hdiv : (p.1 : ℝ) ^ 2 ≤ ‖fQ z - fQ z'‖ ^ 2 / l ^ 2 := by
                  rw [le_div_iff₀ (sq_pos_of_pos hl)]; linarith [mul_pow (p.1 : ℝ) l 2]
                have hnd : -‖fQ z - fQ z'‖ ^ 2 / l ^ 2 = -(‖fQ z - fQ z'‖ ^ 2 / l ^ 2) := neg_div _ _
                linarith
              · exact hks_bound p.2 ((slabProj Q w z' - slabProj Q w z) / t)
                  ((le_div_iff₀ ht).mpr hz'.2.2.1) ((div_lt_iff₀ ht).mpr hz'.2.2.2)
          _ = ENNReal.ofReal (Real.exp (-(p.1 : ℝ) ^ 2) * (4 * (1 + (p.2 : ℝ) ^ 2)⁻¹)) * μ_j (Sl p) := by
              rw [setLIntegral_const]
    _ ≤ ∑' p : ℕ × ℤ, ENNReal.ofReal ((9 * (2 * (M_b : ℝ) + 3) ^ 6 * binTau K j * l ^ s) *
          ((Real.exp (-(p.1 : ℝ) ^ 2) * ((p.1 : ℝ) + 1) ^ (6 : ℝ)) *
            ((4 : ℝ) * (1 + (p.2 : ℝ) ^ 2)⁻¹))) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        calc _ ≤ ENNReal.ofReal (Real.exp (-(p.1 : ℝ) ^ 2) * (4 * (1 + (p.2 : ℝ) ^ 2)⁻¹)) *
              ENNReal.ofReal (9 * (2 * (M_b : ℝ) + 3) ^ 6 * ((p.1 : ℝ) + 1) ^ (6 : ℝ) * binTau K j * l ^ s) := by
              gcongr; exact hSl_meas_bd p
          _ = ENNReal.ofReal _ := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
    _ = ENNReal.ofReal ((9 * (2 * (⌈4 + 8 * b⌉₊ + 1 : ℝ) + 3) ^ 6 *
          (∑' m : ℕ, Real.exp (-(m : ℝ) ^ 2) * ((m : ℝ) + 1) ^ (6 : ℝ)) *
          (∑' ks : ℤ, (4 : ℝ) * (1 + (ks : ℝ) ^ 2)⁻¹)) * binTau K j * l ^ s) := by
        have htau_pos := binTau_pos hK j
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hprod_sum.mul_left _),
          tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hsum_m.norm hsum_ks.norm]
        congr 1; dsimp only [M_b]; push_cast; ring

set_option maxHeartbeats 400000 in
/-- Integrated 4-column bound on `HSlice F` for a single `(s, u)` slice via 4-column scaling
and 5D Gaussian Parseval (`integral_norm_weighted_exp_sq_mul_gauss`). -/
private lemma lintegral_boxB_HSlice_sq_le (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hsupp0 : ∀ b v₀ v₁, Real.sqrt 2 ≤ |v₀| → F b v₀ v₁ = 0)
    (hsupp1 : ∀ b v₀ v₁, Real.sqrt 2 ≤ |v₁| → F b v₀ v₁ = 0)
    {R b K s : ℝ} (hb : 0 < b) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (t b_band : ℝ), 0 < t → 0 < b_band → b_band ≤ 2 →
        ∀ (ω : OmegaIdx b b_band) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1),
          Q ∈ omegaQSet ω → w ∈ omegaWSet ω →
          ∀ (j : ℕ) (k : ℤ) (s_var u : ℝ),
            u ∈ Set.Icc ((k : ℝ) * t - t) ((k : ℝ) * t + t) →
            let l := t / b_band
            let μ_j := binMeasure ρ R s K l t (omegaPhiCenter ω) (wRow (omegaWCenter ω)) j
            ∫⁻ B in {B : E 4 | ∀ i, |B i| ≤ 2 * b},
              ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l),
                ENNReal.ofReal (‖HSlice F b_band t μ_j Q w B η₀ s_var u‖ ^ 2) ∂volume ∂volume ≤
            ENNReal.ofReal (C * l⁻¹ * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s) *
              projSup t μ_j Q w := by
  obtain ⟨C_K, hCK_pos, hCK⟩ := exists_bandKernel_decay F hF hsupp0 hsupp1
  set M_b : ℕ := ⌈4 + 8 * b⌉₊ + 1
  set S_m : ℝ := ∑' m : ℕ, Real.exp (-(m : ℝ) ^ 2) * ((m : ℝ) + 1) ^ (6 : ℝ)
  set S_ks : ℝ := ∑' ks : ℤ, (4 : ℝ) * (1 + (ks : ℝ) ^ 2)⁻¹
  have hSm_pos : 0 < S_m := by
    have hsum : Summable (fun m : ℕ => Real.exp (-(m : ℝ) ^ 2) * ((m : ℝ) + 1) ^ (6 : ℝ)) := by
      simpa [neg_one_mul] using summable_exp_neg_sq_mul_rpow (β := 1) (d := 6) zero_lt_one (by norm_num)
    have h0 : 0 < Real.exp (-((0 : ℕ) : ℝ) ^ 2) * (((0 : ℕ) : ℝ) + 1) ^ (6 : ℝ) := by positivity
    exact h0.trans_le (hsum.le_tsum 0 fun _ _ => by positivity)
  have hSks_pos : 0 < S_ks := by
    have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℤ)) := by
        have hbase := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
        refine hbase.congr fun n => ?_; simp [zpow_neg, Nat.cast_succ]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h1.mul_left 2)
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
        show 2 * (((n : ℝ) + 1) ^ 2)⁻¹ = 2 / ((n : ℝ) + 1) ^ 2 by ring, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hsum : Summable (fun ks : ℤ => (4 : ℝ) * (1 + (ks : ℝ) ^ 2)⁻¹) :=
      (summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hnat.congr fun n => by simp⟩).mul_left 4
    have h0 : 0 < (4 : ℝ) * (1 + ((0 : ℤ) : ℝ) ^ 2)⁻¹ := by norm_num
    exact h0.trans_le (hsum.le_tsum 0 fun _ _ => by positivity)
  set C_slice : ℝ := 9 * (2 * (M_b : ℝ) + 3) ^ 6 * S_m * S_ks
  set C_gauss : ℝ := 256 * Real.exp 1 * (4 * Real.pi * (1 + 16 * b ^ 2)) ^ ((5 : ℝ) / 2)
  refine ⟨C_gauss * (8 * C_K ^ 2) * C_slice, by positivity, ?_⟩
  intro ρ _ t b_band ht hbb hbb2 ω Q w hQ hw j k s_var u hu l μ_j
  have : IsFiniteMeasure μ_j := isFiniteMeasure_binMeasure ρ R s K l t _ _ j
  have hl : 0 < l := div_pos ht hbb
  have hH_cont := continuous_HSlice F hF hsupp0 hsupp1 hbb hbb2 ht μ_j Q w
  have hK_cont := bandKernel_continuous F hF hsupp1 b_band
  -- Swap ∫_B and ∫_{η₀}
  set boxB : Set (E 4) := {B : E 4 | ∀ i, |B i| ≤ 2 * b}
  have hboxB_meas : MeasurableSet boxB := by
    unfold boxB; rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (((continuous_apply i).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).abs.measurable) measurable_const
  have hm_Bη : Measurable (fun p : E 4 × ℝ =>
      ENNReal.ofReal (‖HSlice F b_band t μ_j Q w p.1 p.2 s_var u‖ ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((hH_cont.comp (continuous_id.prodMk (continuous_const (y := (s_var, u))))).norm.pow 2).measurable
  rw [lintegral_lintegral_swap hm_Bη.aemeasurable]
  -- Define weight wt(z) and map fQ(z) ∈ E 5
  let wt : Z 4 2 → ℂ := fun z =>
    ((t⁻¹ : ℝ) : ℂ) * bandKernel F b_band s_var ((slabProj Q w z - u) / t)
  let fQ : Z 4 2 → E 5 := fun z => splitCons5 ((rot (j := 1) Q z.2) 0) z.1
  set α : ℝ := l ^ 2 / (4 * (1 + 16 * b ^ 2))
  have hα : 0 < α := by positivity
  -- Pointwise-in-η₀ bound via 4-column change ζ = (-η₀) • B
  have hη_le : ∀ η₀ ∈ Set.Icc (-2 / l) (2 / l),
      ∫⁻ B in boxB, ENNReal.ofReal (‖HSlice F b_band t μ_j Q w B η₀ s_var u‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (256 * Real.exp 1 * l ^ 4) *
        ∫⁻ ζ : E 4, ENNReal.ofReal (‖∫ z, wt z *
          Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ζ) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
          Real.exp (-α * ‖splitCons5 η₀ ζ‖ ^ 2)) := by
    intro η₀ hη₀
    by_cases hsmall : |η₀| ≤ 1 / (4 * l)
    · have hchi0 : chiWide (l * η₀) = 0 := by
        apply chiWide_eq_zero_of_abs_le_quarter
        rw [abs_mul, abs_of_pos hl]
        have := mul_le_mul_of_nonneg_left hsmall hl.le
        rw [show l * (1 / (4 * l)) = 1 / 4 by field_simp [hl.ne']] at this
        exact this
      have hzero : ∀ B : E 4, HSlice F b_band t μ_j Q w B η₀ s_var u = 0 := fun B => by
        unfold HSlice; simp [l, hchi0]
      simp [hzero]
    · push Not at hsmall
      have hη₀_ne : -η₀ ≠ 0 := neg_ne_zero.mpr (abs_pos.mp (lt_trans (by positivity) hsmall))
      have hη₀_le2 : |η₀| ≤ 2 / l := abs_le.mpr ⟨by have := neg_div l 2; linarith [hη₀.1], hη₀.2⟩
      have hpt : ∀ B ∈ boxB,
          ENNReal.ofReal (‖HSlice F b_band t μ_j Q w B η₀ s_var u‖ ^ 2) ≤
          ENNReal.ofReal (Real.exp 1) *
            ENNReal.ofReal (‖∫ z, wt z *
              Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ((-η₀) • B)) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
              Real.exp (-α * ‖splitCons5 η₀ ((-η₀) • B)‖ ^ 2)) := by
        intro B hB
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hinner_eq : ∀ z : Z 4 2,
            inner ℝ (fQ z) (splitCons5 η₀ ((-η₀) • B)) = ((rot (j := 1) Q z.2) 0 - inner ℝ B z.1) * η₀ := fun z => by
          dsimp only [fQ]
          rw [inner_splitCons5, inner_smul_right, real_inner_comm z.1 B]; ring
        have hH_eq : ‖HSlice F b_band t μ_j Q w B η₀ s_var u‖ ^ 2 =
            |chiWide (l * η₀)| ^ 2 *
              ‖∫ z, wt z * Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ((-η₀) • B)) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 := by
          unfold HSlice; simp_rw [hinner_eq]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        rw [hH_eq]
        have hchi_le : |chiWide (l * η₀)| ^ 2 ≤ 1 := by
          have := abs_chiWide_le_one (l * η₀)
          nlinarith [abs_nonneg (chiWide (l * η₀))]
        have hB_sq : ‖B‖ ^ 2 ≤ 16 * b ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum : ∑ i : Fin 4, ‖B i‖ ^ 2 ≤ ∑ _i : Fin 4, (2 * b) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs, sq_abs]
            have hi : |B i| ≤ 2 * b := hB i
            nlinarith [abs_nonneg (B i), sq_abs (B i)]
          calc _ ≤ ∑ _i : Fin 4, (2 * b) ^ 2 := hsum
            _ = 16 * b ^ 2 := by simp; ring
        have hsc_le : α * ‖splitCons5 η₀ ((-η₀) • B)‖ ^ 2 ≤ 1 := by
          rw [norm_splitCons5_sq, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
          have hη_sq : η₀ ^ 2 ≤ (2 / l) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hη₀_le2 2
          have hcomb : η₀ ^ 2 + η₀ ^ 2 * ‖B‖ ^ 2 ≤ (4 / l ^ 2) * (1 + 16 * b ^ 2) := by
            have hmul1 : η₀ ^ 2 * (1 + ‖B‖ ^ 2) ≤ (2 / l) ^ 2 * (1 + 16 * b ^ 2) := by gcongr
            have h4 : (2 / l) ^ 2 = 4 / l ^ 2 := by ring
            rw [h4] at hmul1
            linarith
          have hα_mul : α * ((4 / l ^ 2) * (1 + 16 * b ^ 2)) = 1 := by
            simp only [α]; field_simp [hl.ne']
          calc α * (η₀ ^ 2 + η₀ ^ 2 * ‖B‖ ^ 2)
              ≤ α * ((4 / l ^ 2) * (1 + 16 * b ^ 2)) := mul_le_mul_of_nonneg_left hcomb hα.le
            _ = 1 := hα_mul
        have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-α * ‖splitCons5 η₀ ((-η₀) • B)‖ ^ 2) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        nlinarith [sq_nonneg ‖∫ z, wt z *
          Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ((-η₀) • B)) : ℝ) : ℂ) * Complex.I) ∂μ_j‖]
      calc ∫⁻ B in boxB, ENNReal.ofReal (‖HSlice F b_band t μ_j Q w B η₀ s_var u‖ ^ 2) ∂volume
          ≤ ∫⁻ B in boxB, ENNReal.ofReal (Real.exp 1) *
              ENNReal.ofReal (‖∫ z, wt z *
                Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ((-η₀) • B)) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
                Real.exp (-α * ‖splitCons5 η₀ ((-η₀) • B)‖ ^ 2)) ∂volume :=
            setLIntegral_mono_ae' hboxB_meas (ae_of_all _ hpt)
        _ ≤ ENNReal.ofReal (Real.exp 1) *
              ∫⁻ B : E 4, ENNReal.ofReal (‖∫ z, wt z *
                Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ((-η₀) • B)) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
                Real.exp (-α * ‖splitCons5 η₀ ((-η₀) • B)‖ ^ 2)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
        _ = ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (|-η₀| ^ (-(4 : ℝ))) *
              ∫⁻ ζ : E 4, ENNReal.ofReal (‖∫ z, wt z *
                Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ζ) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
                Real.exp (-α * ‖splitCons5 η₀ ζ‖ ^ 2))) := by
            congr 1
            exact lintegral_comp_smul_E (n := 4) hη₀_ne (fun ζ =>
              ENNReal.ofReal (‖∫ z, wt z *
                Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ζ) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
                Real.exp (-α * ‖splitCons5 η₀ ζ‖ ^ 2)))
        _ ≤ ENNReal.ofReal (256 * Real.exp 1 * l ^ 4) *
              ∫⁻ ζ : E 4, ENNReal.ofReal (‖∫ z, wt z *
                Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ζ) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
                Real.exp (-α * ‖splitCons5 η₀ ζ‖ ^ 2)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
            rw [abs_neg]
            have hpow : |η₀| ^ (-(4 : ℝ)) ≤ (1 / (4 * l)) ^ (-(4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hsmall.le (by norm_num)
            have h256 : (1 / (4 * l)) ^ (-(4 : ℝ)) = 256 * l ^ 4 := by
              rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
                show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
              ring
            rw [h256] at hpow
            nlinarith [Real.exp_pos 1]
  -- Integrate over η₀ ∈ [-2/l, 2/l] ⊆ ℝ and fold into E 5 via volume_preserving_splitEquiv5
  have hwt_bd : ∀ z : Z 4 2, ‖wt z‖ ≤ t⁻¹ * C_K * (1 + s_var ^ 2)⁻¹ *
      (1 + ((slabProj Q w z - u) / t) ^ 2) ^ (-2 : ℤ) := fun z => by
    dsimp only [wt]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      have := hCK b_band ⟨hbb.le, hbb2⟩ s_var ((slabProj Q w z - u) / t); linarith) (inv_nonneg.mpr ht.le)
  have hwt_unif : ∀ z : Z 4 2, ‖wt z‖ ≤ t⁻¹ * C_K := fun z => by
    have h1 := hwt_bd z
    have h2 : (1 + s_var ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg s_var])
    have h3 : (1 + ((slabProj Q w z - u) / t) ^ 2) ^ (-2 : ℤ) ≤ 1 := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((slabProj Q w z - u) / t)])
    calc ‖wt z‖ ≤ t⁻¹ * C_K * (1 + s_var ^ 2)⁻¹ * (1 + ((slabProj Q w z - u) / t) ^ 2) ^ (-2 : ℤ) := h1
      _ ≤ t⁻¹ * C_K * 1 * 1 := by gcongr
      _ = t⁻¹ * C_K := by ring
  have hwt_meas : Measurable wt := by
    have hsp := continuous_slabProj_z Q w
    exact (continuous_const.mul (hK_cont.comp ((continuous_const (y := s_var)).prodMk
      ((hsp.sub continuous_const).div_const t)))).measurable
  have hfQ_meas : Measurable fQ :=
    (continuous_splitCons5.comp ((((continuous_apply (0 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
      (continuous_rot_pair.comp ((continuous_const (y := Q)).prodMk continuous_snd))).prodMk continuous_fst)).measurable
  have hF5_cont : Continuous (fun ξ : E 5 =>
      ‖∫ z, wt z * Complex.exp (((inner ℝ (fQ z) ξ : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
        Real.exp (-α * ‖ξ‖ ^ 2)) := by
    have hc1 : Continuous (fun ξ : E 5 =>
        ∫ z, wt z * Complex.exp (((inner ℝ (fQ z) ξ : ℝ) : ℂ) * Complex.I) ∂μ_j) := by
      refine continuous_of_dominated (bound := fun _ => t⁻¹ * C_K) ?_ ?_ (integrable_const _) ?_
      · intro ξ
        exact (hwt_meas.mul (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp hfQ_meas)).mul
            measurable_const))).aestronglyMeasurable
      · intro ξ; filter_upwards with z
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hwt_unif z
      · filter_upwards with z
        exact continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const))
    exact (hc1.norm.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  have hF5_int : Integrable (fun ξ : E 5 =>
      ‖∫ z, wt z * Complex.exp (((inner ℝ (fQ z) ξ : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
        Real.exp (-α * ‖ξ‖ ^ 2)) volume := by
    have hdom : Integrable (fun ξ : E 5 => ((t⁻¹ * C_K * (μ_j univ).toReal) ^ 2) *
        Real.exp (-α * ‖ξ‖ ^ 2)) volume :=
      (integrable_exp_neg_mul_norm_sq hα).const_mul _
    refine hdom.mono' hF5_cont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖∫ z, wt z * Complex.exp (((inner ℝ (fQ z) ξ : ℝ) : ℂ) * Complex.I) ∂μ_j‖
        ≤ ∫ z, ‖wt z * Complex.exp (((inner ℝ (fQ z) ξ : ℝ) : ℂ) * Complex.I)‖ ∂μ_j :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _z, t⁻¹ * C_K ∂μ_j := by
          refine integral_mono_ae ?_ (integrable_const _) (ae_of_all _ fun z => ?_)
          · refine (integrable_const (t⁻¹ * C_K)).mono' ?_ (ae_of_all _ fun z => ?_)
            · exact (hwt_meas.mul (Complex.continuous_exp.measurable.comp
                ((Complex.continuous_ofReal.measurable.comp
                  ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp hfQ_meas)).mul
                  measurable_const))).norm.aestronglyMeasurable
            · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hwt_unif z
          · dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hwt_unif z
      _ = t⁻¹ * C_K * (μ_j univ).toReal := by rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
  have hE5_parseval := integral_norm_weighted_exp_sq_mul_gauss μ_j (by positivity : 0 ≤ t⁻¹ * C_K)
    hwt_meas hfQ_meas hwt_unif hα
  -- Evaluate (π / α)^(5/2) = (4 π (1 + 16 b²))^(5/2) * l^(-5)
  have hpi_alpha : (Real.pi / α) ^ ((5 : ℝ) / 2) =
      (4 * Real.pi * (1 + 16 * b ^ 2)) ^ ((5 : ℝ) / 2) * l ^ (-(5 : ℝ)) := by
    have hrew : Real.pi / α = (4 * Real.pi * (1 + 16 * b ^ 2)) * (l ^ (-2 : ℝ)) := by
      simp only [α, Real.rpow_neg hl.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hl.ne']
    rw [hrew, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hl.le]
    congr 2; norm_num
  -- Bound the double integral in (z, z') by 8 * C_K^2 * t^(-1) * (1+s_var^2)^(-2) * C_slice * τ_j * l^s * projSup
  have hdouble_bd : ENNReal.ofReal (∫ z, ∫ z', ‖wt z‖ * ‖wt z'‖ *
      Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α)) ∂μ_j ∂μ_j) ≤
      ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * C_slice * binTau K j * l ^ s) *
        projSup t μ_j Q w := by
    -- Elementary Cauchy kernel split: (1+r1^2)^(-2) * (1+r2^2)^(-2) ≤ 2 * (1+r1^2)^(-1) * (1+(r1-r2)^2)^(-1)
    -- and (1 + ((a - u)/t)^2)^(-1) ≤ 4 * (1 + ((a - k t)/t)^2)^(-1) for |u - k t| ≤ t
    have hpt2 : ∀ z z' : Z 4 2,
        ENNReal.ofReal (‖wt z‖ * ‖wt z'‖ * Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α))) ≤
        ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ)) *
          ENNReal.ofReal (t⁻¹ * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) *
          ENNReal.ofReal (Real.exp (-‖fQ z - fQ z'‖ ^ 2 / l ^ 2) *
            (1 + ((slabProj Q w z' - slabProj Q w z) / t) ^ 2)⁻¹) := fun z z' => by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set r₁ : ℝ := (slabProj Q w z - u) / t
      set r₂ : ℝ := (slabProj Q w z' - u) / t
      have hr_diff : r₂ - r₁ = (slabProj Q w z' - slabProj Q w z) / t := by
        simp only [r₁, r₂]; ring
      have hsplit : (1 + r₁ ^ 2) ^ (-2 : ℤ) * (1 + r₂ ^ 2) ^ (-2 : ℤ) ≤
          2 * (1 + r₁ ^ 2)⁻¹ * (1 + (r₂ - r₁) ^ 2)⁻¹ := by
        rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, zpow_natCast]
        have hpoly : (1 + r₁ ^ 2) * (1 + (r₂ - r₁) ^ 2) ≤ 2 * ((1 + r₁ ^ 2) ^ 2 * (1 + r₂ ^ 2) ^ 2) := by
          have h1 : 1 + (r₂ - r₁) ^ 2 ≤ 2 * (1 + r₁ ^ 2) * (1 + r₂ ^ 2) := by
            nlinarith [sq_nonneg (r₁ + r₂), sq_nonneg (r₁ * r₂)]
          have h2 : (1 + r₁ ^ 2) * (1 + (r₂ - r₁) ^ 2) ≤ 2 * (1 + r₁ ^ 2) ^ 2 * (1 + r₂ ^ 2) := by
            nlinarith [sq_nonneg r₁]
          have h3 : (1 + r₂ ^ 2) ≤ (1 + r₂ ^ 2) ^ 2 := by nlinarith [sq_nonneg r₂]
          calc (1 + r₁ ^ 2) * (1 + (r₂ - r₁) ^ 2)
              ≤ 2 * (1 + r₁ ^ 2) ^ 2 * (1 + r₂ ^ 2) := h2
            _ ≤ 2 * (1 + r₁ ^ 2) ^ 2 * (1 + r₂ ^ 2) ^ 2 := by gcongr
            _ = 2 * ((1 + r₁ ^ 2) ^ 2 * (1 + r₂ ^ 2) ^ 2) := by ring
        have hlhs : ((1 + r₁ ^ 2) ^ 2)⁻¹ * ((1 + r₂ ^ 2) ^ 2)⁻¹ =
            1 / ((1 + r₁ ^ 2) ^ 2 * (1 + r₂ ^ 2) ^ 2) := by
          field_simp
        have hrhs : 2 * (1 + r₁ ^ 2)⁻¹ * (1 + (r₂ - r₁) ^ 2)⁻¹ =
            2 / ((1 + r₁ ^ 2) * (1 + (r₂ - r₁) ^ 2)) := by
          field_simp
        rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hshift : (1 + r₁ ^ 2)⁻¹ ≤ 4 * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹ := by
        have hu_abs : |(u - (k : ℝ) * t) / t| ≤ 1 := by
          rw [abs_div, abs_of_pos ht, div_le_one ht, abs_le]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        set d := (u - (k : ℝ) * t) / t
        have hrk : (slabProj Q w z - (k : ℝ) * t) / t = r₁ + d := by
          simp only [r₁, d]; ring
        have hpoly : 1 + (r₁ + d) ^ 2 ≤ 4 * (1 + r₁ ^ 2) := by
          have hd2 : d ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg d]
          nlinarith [sq_nonneg (r₁ - d)]
        rw [hrk, show 4 * (1 + (r₁ + d) ^ 2)⁻¹ = 4 / (1 + (r₁ + d) ^ 2) by ring,
          inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hexp_le : Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α)) ≤
          Real.exp (-‖fQ z - fQ z'‖ ^ 2 / l ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have h4a : 4 * α = l ^ 2 / (1 + 16 * b ^ 2) := by simp only [α]; field_simp
        rw [h4a, div_div_eq_mul_div]
        have h1 : (1 : ℝ) ≤ 1 + 16 * b ^ 2 := by nlinarith [sq_nonneg b]
        rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hl)]
        nlinarith [sq_nonneg ‖fQ z - fQ z'‖]
      have hwt_prod : ‖wt z‖ * ‖wt z'‖ ≤
          (t⁻¹ * C_K * (1 + s_var ^ 2)⁻¹) ^ 2 * ((1 + r₁ ^ 2) ^ (-2 : ℤ) * (1 + r₂ ^ 2) ^ (-2 : ℤ)) := by
        have h1 := hwt_bd z
        have h2 := hwt_bd z'
        have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        linarith [show (t⁻¹ * C_K * (1 + s_var ^ 2)⁻¹ * (1 + r₁ ^ 2) ^ (-2 : ℤ)) *
            (t⁻¹ * C_K * (1 + s_var ^ 2)⁻¹ * (1 + r₂ ^ 2) ^ (-2 : ℤ)) =
            (t⁻¹ * C_K * (1 + s_var ^ 2)⁻¹) ^ 2 * ((1 + r₁ ^ 2) ^ (-2 : ℤ) * (1 + r₂ ^ 2) ^ (-2 : ℤ)) by ring]
      have hcomb : ‖wt z‖ * ‖wt z'‖ ≤
          8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) *
          (t⁻¹ * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) *
          (1 + ((slabProj Q w z' - slabProj Q w z) / t) ^ 2)⁻¹ := by
        rw [← hr_diff]
        have hsp_sh : (1 + r₁ ^ 2) ^ (-2 : ℤ) * (1 + r₂ ^ 2) ^ (-2 : ℤ) ≤
            8 * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹ * (1 + (r₂ - r₁) ^ 2)⁻¹ := by
          calc _ ≤ 2 * (1 + r₁ ^ 2)⁻¹ * (1 + (r₂ - r₁) ^ 2)⁻¹ := hsplit
            _ ≤ 2 * (4 * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) * (1 + (r₂ - r₁) ^ 2)⁻¹ := by gcongr
            _ = _ := by ring
        have hzp : ((1 + s_var ^ 2)⁻¹) ^ 2 = (1 + s_var ^ 2) ^ (-2 : ℤ) := by
          rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, inv_pow]
        calc ‖wt z‖ * ‖wt z'‖
            ≤ (t⁻¹ * C_K * (1 + s_var ^ 2)⁻¹) ^ 2 *
                (8 * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹ * (1 + (r₂ - r₁) ^ 2)⁻¹) :=
              hwt_prod.trans (mul_le_mul_of_nonneg_left hsp_sh (by positivity))
          _ = 8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) *
                (t⁻¹ * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) * (1 + (r₂ - r₁) ^ 2)⁻¹ := by
              rw [← hzp]; ring
      calc ‖wt z‖ * ‖wt z'‖ * Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α))
          ≤ (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) *
              (t⁻¹ * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) *
              (1 + ((slabProj Q w z' - slabProj Q w z) / t) ^ 2)⁻¹) *
            Real.exp (-‖fQ z - fQ z'‖ ^ 2 / l ^ 2) :=
            mul_le_mul hcomb hexp_le (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    -- Convert real double integral to lintegral and bound inner z' integral using lintegral_binMeasure_gauss_cauchy_le
    have hinner_int : ∀ z : Z 4 2, Integrable (fun z' => ‖wt z‖ * ‖wt z'‖ *
        Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α))) μ_j := fun z => by
      refine (integrable_const ((t⁻¹ * C_K) ^ 2)).mono' ?_ (ae_of_all _ fun z' => ?_)
      · exact ((measurable_const.mul hwt_meas.norm).mul (Real.continuous_exp.measurable.comp
          ((((measurable_const.sub hfQ_meas).norm.pow_const 2).neg).div_const (4 * α)))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hexp1 : Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        calc ‖wt z‖ * ‖wt z'‖ * Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α))
            ≤ (t⁻¹ * C_K) * (t⁻¹ * C_K) * 1 := by
              exact mul_le_mul (mul_le_mul (hwt_unif z) (hwt_unif z') (norm_nonneg _) (by positivity))
                hexp1 (Real.exp_pos _).le (by positivity)
          _ = (t⁻¹ * C_K) ^ 2 := by ring
    have houter_int : Integrable (fun z => ∫ z', ‖wt z‖ * ‖wt z'‖ *
        Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α)) ∂μ_j) μ_j := by
      have hprod_int : Integrable (fun p : Z 4 2 × Z 4 2 => ‖wt p.1‖ * ‖wt p.2‖ *
          Real.exp (-‖fQ p.1 - fQ p.2‖ ^ 2 / (4 * α))) (μ_j.prod μ_j) := by
        refine (integrable_const ((t⁻¹ * C_K) ^ 2)).mono' ?_ (ae_of_all _ fun p => ?_)
        · exact (((hwt_meas.norm.comp measurable_fst).mul (hwt_meas.norm.comp measurable_snd)).mul
            (Real.continuous_exp.measurable.comp
              ((((hfQ_meas.comp measurable_fst).sub (hfQ_meas.comp measurable_snd)).norm.pow_const 2).neg.div_const
                (4 * α)))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by positivity)]
          have hexp1 : Real.exp (-‖fQ p.1 - fQ p.2‖ ^ 2 / (4 * α)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          calc ‖wt p.1‖ * ‖wt p.2‖ * Real.exp (-‖fQ p.1 - fQ p.2‖ ^ 2 / (4 * α))
              ≤ (t⁻¹ * C_K) * (t⁻¹ * C_K) * 1 :=
                mul_le_mul (mul_le_mul (hwt_unif _) (hwt_unif _) (norm_nonneg _) (by positivity))
                  hexp1 (Real.exp_pos _).le (by positivity)
            _ = (t⁻¹ * C_K) ^ 2 := by ring
      exact hprod_int.integral_prod_left
    rw [ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_of_all _ fun z => integral_nonneg fun z' => by positivity)]
    have hstep_z : ∀ z : Z 4 2,
        ENNReal.ofReal (∫ z', ‖wt z‖ * ‖wt z'‖ * Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α)) ∂μ_j) ≤
        ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * C_slice * binTau K j * l ^ s) *
          ENNReal.ofReal (t⁻¹ * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) := fun z => by
      rw [ofReal_integral_eq_lintegral_ofReal (hinner_int z) (ae_of_all _ fun _ => by positivity)]
      calc ∫⁻ z', ENNReal.ofReal (‖wt z‖ * ‖wt z'‖ * Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α))) ∂μ_j
          ≤ ∫⁻ z', ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ)) *
              ENNReal.ofReal (t⁻¹ * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) *
              ENNReal.ofReal (Real.exp (-‖fQ z - fQ z'‖ ^ 2 / l ^ 2) *
                (1 + ((slabProj Q w z' - slabProj Q w z) / t) ^ 2)⁻¹) ∂μ_j :=
            lintegral_mono (hpt2 z)
        _ = ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ)) *
              ENNReal.ofReal (t⁻¹ * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) *
              ∫⁻ z', ENNReal.ofReal (Real.exp (-‖fQ z - fQ z'‖ ^ 2 / l ^ 2) *
                (1 + ((slabProj Q w z' - slabProj Q w z) / t) ^ 2)⁻¹) ∂μ_j := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        _ ≤ ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ)) *
              ENNReal.ofReal (t⁻¹ * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) *
              ENNReal.ofReal (C_slice * binTau K j * l ^ s) := by
            gcongr
            convert lintegral_binMeasure_gauss_cauchy_le (R := R) (s := s) ρ hb hK hbb hbb2 ht ω hQ hw j z using 2
            dsimp only [C_slice, M_b, S_m, S_ks]; push_cast; ring
        _ = ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * C_slice * binTau K j * l ^ s) *
              ENNReal.ofReal (t⁻¹ * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    have hint_outer_cauchy : Integrable (fun z : Z 4 2 => (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) μ_j := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
      · have hc := continuous_slabProj_z Q w
        exact (Continuous.inv₀ (continuous_const.add (((hc.sub continuous_const).div_const t).pow 2))
          (fun z => (show (0 : ℝ) < 1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2 by positivity).ne')).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((slabProj Q w z - (k : ℝ) * t) / t)])
    calc ∫⁻ z, ENNReal.ofReal (∫ z', ‖wt z‖ * ‖wt z'‖ * Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α)) ∂μ_j) ∂μ_j
        ≤ ∫⁻ z, ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * C_slice * binTau K j * l ^ s) *
            ENNReal.ofReal (t⁻¹ * (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹) ∂μ_j :=
          lintegral_mono hstep_z
      _ = ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * C_slice * binTau K j * l ^ s) *
            ENNReal.ofReal (t⁻¹ * ∫ z, (1 + ((slabProj Q w z - (k : ℝ) * t) / t) ^ 2)⁻¹ ∂μ_j) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          rw [ENNReal.ofReal_mul (by positivity),
            ofReal_integral_eq_lintegral_ofReal hint_outer_cauchy (ae_of_all _ fun _ => by positivity),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z => ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * C_slice * binTau K j * l ^ s) *
            projSup t μ_j Q w := by
          gcongr; exact le_iSup (fun u' : ℝ => ENNReal.ofReal (t⁻¹ * ∫ z, (1 + ((slabProj Q w z - u') / t) ^ 2)⁻¹ ∂μ_j)) ((k : ℝ) * t)
  -- Put everything together
  have hprod_meas : Measurable (fun p : ℝ × E 4 =>
      ENNReal.ofReal (‖∫ z, wt z * Complex.exp (((inner ℝ (fQ z) (splitCons5 p.1 p.2) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
        Real.exp (-α * ‖splitCons5 p.1 p.2‖ ^ 2))) :=
    ENNReal.continuous_ofReal.measurable.comp (hF5_cont.comp continuous_splitCons5).measurable
  calc ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l),
          ∫⁻ B in boxB, ENNReal.ofReal (‖HSlice F b_band t μ_j Q w B η₀ s_var u‖ ^ 2) ∂volume ∂volume
      ≤ ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l),
          ENNReal.ofReal (256 * Real.exp 1 * l ^ 4) *
            ∫⁻ ζ : E 4, ENNReal.ofReal (‖∫ z, wt z *
              Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ζ) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
              Real.exp (-α * ‖splitCons5 η₀ ζ‖ ^ 2)) :=
        setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hη_le)
    _ ≤ ENNReal.ofReal (256 * Real.exp 1 * l ^ 4) *
          ∫⁻ η₀ : ℝ, ∫⁻ ζ : E 4, ENNReal.ofReal (‖∫ z, wt z *
            Complex.exp (((inner ℝ (fQ z) (splitCons5 η₀ ζ) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
            Real.exp (-α * ‖splitCons5 η₀ ζ‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
    _ = ENNReal.ofReal (256 * Real.exp 1 * l ^ 4) *
          ∫⁻ ξ : E 5, ENNReal.ofReal (‖∫ z, wt z *
            Complex.exp (((inner ℝ (fQ z) ξ : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
            Real.exp (-α * ‖ξ‖ ^ 2)) := by
        congr 1
        rw [← lintegral_prod _ hprod_meas.aemeasurable]
        have hmp := volume_preserving_splitEquiv5.lintegral_comp_emb splitEquiv5.measurableEmbedding
          (fun p : ℝ × E 4 => ENNReal.ofReal (‖∫ z, wt z *
            Complex.exp (((inner ℝ (fQ z) (splitCons5 p.1 p.2) : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
            Real.exp (-α * ‖splitCons5 p.1 p.2‖ ^ 2)))
        rw [← hmp]
        refine lintegral_congr fun ξ => ?_
        have hinv : splitCons5 (splitEquiv5 ξ).1 (splitEquiv5 ξ).2 = ξ := splitEquiv5.left_inv ξ
        simp only [hinv]
    _ = ENNReal.ofReal (256 * Real.exp 1 * l ^ 4) *
          ENNReal.ofReal (∫ ξ : E 5, ‖∫ z, wt z *
            Complex.exp (((inner ℝ (fQ z) ξ : ℝ) : ℂ) * Complex.I) ∂μ_j‖ ^ 2 *
            Real.exp (-α * ‖ξ‖ ^ 2)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hF5_int (ae_of_all _ fun _ => by positivity)]
    _ ≤ ENNReal.ofReal (256 * Real.exp 1 * l ^ 4) *
          (ENNReal.ofReal ((Real.pi / α) ^ ((5 : ℝ) / 2)) *
            ENNReal.ofReal (∫ z, ∫ z', ‖wt z‖ * ‖wt z'‖ *
              Real.exp (-‖fQ z - fQ z'‖ ^ 2 / (4 * α)) ∂μ_j ∂μ_j)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hE5_parseval
    _ ≤ ENNReal.ofReal (256 * Real.exp 1 * l ^ 4) *
          (ENNReal.ofReal ((Real.pi / α) ^ ((5 : ℝ) / 2)) *
            (ENNReal.ofReal (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * C_slice * binTau K j * l ^ s) *
              projSup t μ_j Q w)) := by
        gcongr
    _ = ENNReal.ofReal (C_gauss * (8 * C_K ^ 2) * C_slice * l⁻¹ * t⁻¹ *
          (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s) * projSup t μ_j Q w := by
        rw [hpi_alpha, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hl_pow : l ^ (4 : ℕ) * l ^ (-(5 : ℝ)) = l⁻¹ := by
          rw [← Real.rpow_natCast l 4, ← Real.rpow_add hl, show ((4 : ℕ) : ℝ) + -(5 : ℝ) = -1 by norm_num,
            Real.rpow_neg_one]
        dsimp only [C_gauss]
        calc 256 * Real.exp 1 * l ^ 4 * ((4 * Real.pi * (1 + 16 * b ^ 2)) ^ ((5 : ℝ) / 2) * l ^ (-(5 : ℝ))) *
              (8 * C_K ^ 2 * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * C_slice * binTau K j * l ^ s)
            = (256 * Real.exp 1 * (4 * Real.pi * (1 + 16 * b ^ 2)) ^ ((5 : ℝ) / 2)) *
              (8 * C_K ^ 2) * C_slice * (l ^ 4 * l ^ (-(5 : ℝ))) * t⁻¹ *
              (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s := by ring
          _ = _ := by rw [hl_pow]

/-- Main Lemma 1 (`(kakang:bin)`): localized transverse bin estimate for a single `(ω, j, k)`. -/
lemma transverseField_bin_bound {R b K s : ℝ} (hb : 0 < b) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (t b_band : ℝ), 0 < t → 0 < b_band → b_band ≤ 2 →
        ∀ (ω : OmegaIdx b b_band) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1),
          Q ∈ omegaQSet ω → w ∈ omegaWSet ω →
          ∀ (j : ℕ) (k : ℤ),
            let l := t / b_band
            let μ_j := binMeasure ρ R s K l t (omegaPhiCenter ω) (wRow (omegaWCenter ω)) j
            ∫⁻ B in {B : E 4 | ∀ i, |B i| ≤ 2 * b},
              ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
                ENNReal.ofReal (transverseField b_band t μ_j Q (backMat41 Q w B) y ^ 2) ∂volume ≤
            ENNReal.ofReal (C * b_band ^ (2 - s) * t ^ (s - 3) * binTau K j) *
              projSup t μ_j Q w := by
  obtain ⟨C₁, hC1_pos, hB1⟩ := lintegral_boxB_HSlice_sq_le bandPsi contDiff_bandPsi_joint
    (fun b v₀ v₁ h => bandPsi_eq_zero_of_v0_ge h)
    (fun b v₀ v₁ h => bandPsi_eq_zero_of_v1_ge h) (R := R) (s := s) hb hK
  obtain ⟨C₂, hC2_pos, hB2⟩ := lintegral_boxB_HSlice_sq_le bandPsiDeriv contDiff_bandPsiDeriv_joint
    (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v0_ge h])
    (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v1_ge h]) (R := R) (s := s) hb hK
  set C_tot : ℝ := (2 * Real.pi) ^ (-(4 : ℝ)) * (32 * Real.pi ^ 2) * (C₁ + C₂)
  refine ⟨C_tot, by positivity, ?_⟩
  intro ρ _ t b_band ht hbb hbb2 ω Q w hQ hw j k l μ_j
  have : IsFiniteMeasure μ_j := isFiniteMeasure_binMeasure ρ R s K l t _ _ j
  have hl : 0 < l := div_pos ht hbb
  set boxB : Set (E 4) := {B : E 4 | ∀ i, |B i| ≤ 2 * b}
  set a : ℝ := (k : ℝ) * t - t
  set c : ℝ := (k : ℝ) * t + t
  have hca : c - a = 2 * t := by dsimp only [a, c]; ring
  have hH_cont := continuous_HSlice bandPsi contDiff_bandPsi_joint
    (fun b v₀ v₁ h => bandPsi_eq_zero_of_v0_ge h)
    (fun b v₀ v₁ h => bandPsi_eq_zero_of_v1_ge h) hbb hbb2 ht μ_j Q w
  have hHD_cont := continuous_HSlice bandPsiDeriv contDiff_bandPsiDeriv_joint
    (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v0_ge h])
    (fun b v₀ v₁ h => by simp [bandPsiDeriv, bandPsi_eq_zero_of_v1_ge h]) hbb hbb2 ht μ_j Q w
  -- Apply pointwise supremum bound and swap ∫_B inside ∫_u ∫_s
  let φ : E 4 → ℝ → ℝ → ℝ → ℝ≥0∞ := fun B u s_var η₀ =>
    ENNReal.ofReal (‖HSlice bandPsi b_band t μ_j Q w B η₀ s_var u‖ ^ 2 +
      ‖HSlice bandPsiDeriv b_band t μ_j Q w B η₀ s_var u‖ ^ 2)
  have hφ_meas : Measurable (fun q : ((E 4 × ℝ) × ℝ) × ℝ => φ q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    have hc1 := (hH_cont.comp (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd).prodMk
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp (continuous_fst.comp continuous_fst))))).norm.pow 2
    have hc2 := (hHD_cont.comp (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd).prodMk
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp (continuous_fst.comp continuous_fst))))).norm.pow 2
    exact (hc1.add hc2).measurable
  have hm_Bus : Measurable (fun p : (E 4 × ℝ) × ℝ =>
      ENNReal.ofReal (1 + p.2 ^ 2) * ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), φ p.1.1 p.1.2 p.2 η₀) :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((continuous_const.add (continuous_snd.pow 2)).measurable)).mul hφ_meas.lintegral_prod_right'
  have hm_Bu : Measurable (fun p : E 4 × ℝ =>
      ∫⁻ s_var : ℝ, ENNReal.ofReal (1 + s_var ^ 2) *
        ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), φ p.1 p.2 s_var η₀) :=
    hm_Bus.lintegral_prod_right'
  have hinner_su : ∀ (u : ℝ), u ∈ Set.Icc a c → ∀ s_var : ℝ,
      ∫⁻ B in boxB, ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), φ B u s_var η₀ ∂volume ∂volume ≤
      ENNReal.ofReal ((C₁ + C₂) * l⁻¹ * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s) *
        projSup t μ_j Q w := fun u hu s_var => by
    have hsplit_φ : ∀ B η₀, φ B u s_var η₀ =
        ENNReal.ofReal (‖HSlice bandPsi b_band t μ_j Q w B η₀ s_var u‖ ^ 2) +
        ENNReal.ofReal (‖HSlice bandPsiDeriv b_band t μ_j Q w B η₀ s_var u‖ ^ 2) := fun B η₀ =>
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)
    simp_rw [hsplit_φ]
    have hm1 : ∀ B, Measurable (fun η₀ => ENNReal.ofReal (‖HSlice bandPsi b_band t μ_j Q w B η₀ s_var u‖ ^ 2)) :=
      fun B => ENNReal.continuous_ofReal.measurable.comp
        ((hH_cont.comp (((continuous_const (y := B)).prodMk continuous_id).prodMk
          (continuous_const (y := (s_var, u))))).norm.pow 2).measurable
    have hm2 : ∀ B, Measurable (fun η₀ => ENNReal.ofReal (‖HSlice bandPsiDeriv b_band t μ_j Q w B η₀ s_var u‖ ^ 2)) :=
      fun B => ENNReal.continuous_ofReal.measurable.comp
        ((hHD_cont.comp (((continuous_const (y := B)).prodMk continuous_id).prodMk
          (continuous_const (y := (s_var, u))))).norm.pow 2).measurable
    have hadd1 : ∀ B, ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l),
        (ENNReal.ofReal (‖HSlice bandPsi b_band t μ_j Q w B η₀ s_var u‖ ^ 2) +
          ENNReal.ofReal (‖HSlice bandPsiDeriv b_band t μ_j Q w B η₀ s_var u‖ ^ 2)) =
        (∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), ENNReal.ofReal (‖HSlice bandPsi b_band t μ_j Q w B η₀ s_var u‖ ^ 2)) +
        (∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), ENNReal.ofReal (‖HSlice bandPsiDeriv b_band t μ_j Q w B η₀ s_var u‖ ^ 2)) :=
      fun B => lintegral_add_left (hm1 B) _
    simp_rw [hadd1]
    have hmB1 : Measurable (fun B : E 4 =>
        ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), ENNReal.ofReal (‖HSlice bandPsi b_band t μ_j Q w B η₀ s_var u‖ ^ 2)) :=
      (ENNReal.continuous_ofReal.measurable.comp
        ((hH_cont.comp (continuous_id.prodMk (continuous_const (y := (s_var, u))))).norm.pow 2).measurable).lintegral_prod_right'
    rw [lintegral_add_left hmB1]
    have h1 := hB1 ρ t b_band ht hbb hbb2 ω Q w hQ hw j k s_var u hu
    have h2 := hB2 ρ t b_band ht hbb hbb2 ω Q w hQ hw j k s_var u hu
    calc _ ≤ ENNReal.ofReal (C₁ * l⁻¹ * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s) * projSup t μ_j Q w +
            ENNReal.ofReal (C₂ * l⁻¹ * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s) * projSup t μ_j Q w :=
          add_le_add h1 h2
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by have := binTau_pos hK j; positivity)
            (by have := binTau_pos hK j; positivity)]
          congr 2; ring
  have hpi_s : ∫⁻ s_var : ℝ, ENNReal.ofReal (1 + s_var ^ 2) *
      ENNReal.ofReal ((C₁ + C₂) * l⁻¹ * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s) =
      ENNReal.ofReal (Real.pi * (C₁ + C₂) * l⁻¹ * t⁻¹ * binTau K j * l ^ s) := by
    have htau_pos := binTau_pos hK j
    have hsimp : ∀ s_var : ℝ, ENNReal.ofReal (1 + s_var ^ 2) *
        ENNReal.ofReal ((C₁ + C₂) * l⁻¹ * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s) =
        ENNReal.ofReal ((C₁ + C₂) * l⁻¹ * t⁻¹ * binTau K j * l ^ s) * ENNReal.ofReal (1 + s_var ^ 2)⁻¹ := fun s_var => by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
      have hne : (1 + s_var ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    simp_rw [hsimp]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq (ae_of_all _ fun _ => by positivity),
      integral_univ_inv_one_add_sq, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  calc ∫⁻ B in boxB, ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
          ENNReal.ofReal (transverseField b_band t μ_j Q (backMat41 Q w B) y ^ 2) ∂volume
      ≤ ∫⁻ B in boxB, ENNReal.ofReal ((2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2)) *
          ∫⁻ u in Set.Icc a c, ∫⁻ s_var : ℝ, ENNReal.ofReal (1 + s_var ^ 2) *
            ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), φ B u s_var η₀ ∂volume :=
        lintegral_mono fun B => transverseField_sq_le_HSlice_lintegral hbb hbb2 ht μ_j Q w B k
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2)) *
          ∫⁻ u in Set.Icc a c, ∫⁻ B in boxB, ∫⁻ s_var : ℝ, ENNReal.ofReal (1 + s_var ^ 2) *
            ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), φ B u s_var η₀ ∂volume ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hm_Bu.aemeasurable]
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2)) *
          ∫⁻ u in Set.Icc a c, ∫⁻ s_var : ℝ, ENNReal.ofReal (1 + s_var ^ 2) *
            ∫⁻ B in boxB, ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), φ B u s_var η₀ ∂volume ∂volume := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Icc fun u _ => ?_
        have hm_Bs : Measurable (fun p : E 4 × ℝ =>
            ENNReal.ofReal (1 + p.2 ^ 2) * ∫⁻ η₀ in Set.Icc (-2 / l) (2 / l), φ p.1 u p.2 η₀) :=
          hm_Bus.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        rw [lintegral_lintegral_swap hm_Bs.aemeasurable]
        refine lintegral_congr fun s_var => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2)) *
          ∫⁻ u in Set.Icc a c, ∫⁻ s_var : ℝ, ENNReal.ofReal (1 + s_var ^ 2) *
            (ENNReal.ofReal ((C₁ + C₂) * l⁻¹ * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s) *
              projSup t μ_j Q w) := by
        refine mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun u hu => ?_)) zero_le
        refine lintegral_mono fun s_var => mul_le_mul_of_nonneg_left (hinner_su u hu s_var) zero_le
    _ = ENNReal.ofReal (C_tot * b_band ^ (2 - s) * t ^ (s - 3) * binTau K j) * projSup t μ_j Q w := by
        have hproj_ne_top : projSup t μ_j Q w ≠ ⊤ := by
          refine ne_top_of_le_ne_top (b := ENNReal.ofReal (t⁻¹ * (μ_j univ).toReal))
            ENNReal.ofReal_ne_top (iSup_le fun u => ENNReal.ofReal_le_ofReal ?_)
          have hbd : ∫ z, (1 + ((slabProj Q w z - u) / t) ^ 2)⁻¹ ∂μ_j ≤ (μ_j univ).toReal := by
            calc _ ≤ ∫ _z, (1 : ℝ) ∂μ_j := by
                  refine integral_mono_ae ?_ (integrable_const 1) (ae_of_all _ fun z =>
                    inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((slabProj Q w z - u) / t)]))
                  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
                  · have hc := continuous_slabProj_z Q w
                    exact (Continuous.inv₀ (continuous_const.add (((hc.sub continuous_const).div_const t).pow 2))
                      (fun z => (show (0 : ℝ) < 1 + ((slabProj Q w z - u) / t) ^ 2 by positivity).ne')).aestronglyMeasurable
                  · rw [Real.norm_of_nonneg (by positivity)]
                    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((slabProj Q w z - u) / t)])
              _ = (μ_j univ).toReal := by simp [Measure.real]
          exact mul_le_mul_of_nonneg_left hbd (by positivity)
        have hstep1 : ∀ u : ℝ, ∫⁻ s_var : ℝ, ENNReal.ofReal (1 + s_var ^ 2) *
            (ENNReal.ofReal ((C₁ + C₂) * l⁻¹ * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s) *
              projSup t μ_j Q w) =
            ENNReal.ofReal (Real.pi * (C₁ + C₂) * l⁻¹ * t⁻¹ * binTau K j * l ^ s) * projSup t μ_j Q w := fun u => by
          simp_rw [← mul_assoc]
          rw [lintegral_mul_const' _ _ hproj_ne_top, hpi_s]
        have hconst_u : ∫⁻ _u in Set.Icc a c, ∫⁻ s_var : ℝ, ENNReal.ofReal (1 + s_var ^ 2) *
            (ENNReal.ofReal ((C₁ + C₂) * l⁻¹ * t⁻¹ * (1 + s_var ^ 2) ^ (-2 : ℤ) * binTau K j * l ^ s) *
              projSup t μ_j Q w) =
            ∫⁻ _u in Set.Icc a c, ENNReal.ofReal (Real.pi * (C₁ + C₂) * l⁻¹ * t⁻¹ * binTau K j * l ^ s) *
              projSup t μ_j Q w :=
          setLIntegral_congr_fun measurableSet_Icc fun u _ => hstep1 u
        rw [hconst_u, setLIntegral_const, Real.volume_Icc, hca]
        have hrearr : ENNReal.ofReal ((2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2)) *
            (ENNReal.ofReal (Real.pi * (C₁ + C₂) * l⁻¹ * t⁻¹ * binTau K j * l ^ s) * projSup t μ_j Q w *
              ENNReal.ofReal (2 * t)) =
            ENNReal.ofReal (((2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2)) *
              (Real.pi * (C₁ + C₂) * l⁻¹ * t⁻¹ * binTau K j * l ^ s) * (2 * t)) * projSup t μ_j Q w := by
          have htau_pos := binTau_pos hK j
          calc ENNReal.ofReal ((2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2)) *
                (ENNReal.ofReal (Real.pi * (C₁ + C₂) * l⁻¹ * t⁻¹ * binTau K j * l ^ s) * projSup t μ_j Q w *
                  ENNReal.ofReal (2 * t))
              = (ENNReal.ofReal ((2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2)) *
                  ENNReal.ofReal (Real.pi * (C₁ + C₂) * l⁻¹ * t⁻¹ * binTau K j * l ^ s) *
                  ENNReal.ofReal (2 * t)) * projSup t μ_j Q w := by ring
            _ = ENNReal.ofReal (((2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2)) *
                  (Real.pi * (C₁ + C₂) * l⁻¹ * t⁻¹ * binTau K j * l ^ s) * (2 * t)) * projSup t μ_j Q w := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        rw [hrearr]
        congr 2
        have hpow : b_band / t ^ 2 * (l⁻¹ * t⁻¹ * l ^ s) * (2 * t) =
            2 * b_band ^ (2 - s) * t ^ (s - 3) := by
          have hls : l ^ s = t ^ s * b_band ^ (-s) := by
            simp only [l, div_eq_mul_inv, Real.mul_rpow ht.le (inv_nonneg.mpr hbb.le),
              Real.inv_rpow hbb.le, Real.rpow_neg hbb.le]
          have hlinv : l⁻¹ = b_band * t⁻¹ := by simp only [l]; field_simp [hbb.ne', ht.ne']
          have hb_exp : b_band * b_band * b_band ^ (-s) = b_band ^ (2 - s) := by
            rw [← sq, ← Real.rpow_natCast b_band 2, ← Real.rpow_add hbb, Nat.cast_ofNat, sub_eq_add_neg]
          have ht_exp : (t ^ 2)⁻¹ * t⁻¹ * t ^ s = t ^ (s - 3) := by
            have h1 : (t ^ 2)⁻¹ = t ^ (-(2 : ℝ)) := by
              rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have h2 : t⁻¹ = t ^ (-(1 : ℝ)) := (Real.rpow_neg_one t).symm
            rw [h1, h2, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
          rw [hlinv, hls]
          calc b_band / t ^ 2 * (b_band * t⁻¹ * t⁻¹ * (t ^ s * b_band ^ (-s))) * (2 * t)
              = 2 * (b_band * b_band * b_band ^ (-s)) * ((t ^ 2)⁻¹ * t⁻¹ * t ^ s) * (t⁻¹ * t) := by ring
            _ = 2 * b_band ^ (2 - s) * t ^ (s - 3) * 1 := by rw [hb_exp, ht_exp, inv_mul_cancel₀ ht.ne']
            _ = 2 * b_band ^ (2 - s) * t ^ (s - 3) := mul_one _
        dsimp only [C_tot]
        calc (2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi * b_band / t ^ 2) *
              (Real.pi * (C₁ + C₂) * l⁻¹ * t⁻¹ * binTau K j * l ^ s) * (2 * t)
            = (2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi ^ 2) * (C₁ + C₂) *
              (b_band / t ^ 2 * (l⁻¹ * t⁻¹ * l ^ s) * (2 * t)) * binTau K j := by ring
          _ = (2 * Real.pi) ^ (-(4 : ℝ)) * (16 * Real.pi ^ 2) * (C₁ + C₂) *
              (2 * b_band ^ (2 - s) * t ^ (s - 3)) * binTau K j := by rw [hpow]
          _ = _ := by ring

end CodimTwo.Kakeya
