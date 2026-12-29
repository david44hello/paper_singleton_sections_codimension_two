-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.RectStep2_GaussBounds
public import KPlaneVisibility.HypPolar

/-!
# Proposition 3.1 Step 3: Orthogonal Matrix Decomposition, 3D Line-Polar Averaging & L² Energy Decay

1. Orthogonal decomposition `packMat Q c B₀ = BMat Q B₀ + outerMat c (wVec Q)` with
   `MeasurePreserving` from `E 2 × Mat 2 2` to `Mat 3 2` and box bounds `|c i| ≤ 2b`, `B₀ ∈ box 2 2 (2b)`.
2. 3D line-polar inequality derived cleanly from `KPlaneVisibility.HypPolar.hyperplane_polar`:
   `∫⁻ Q, ∫⁻ v in {1/R ≤ |v| < 2/R}, f (v • wVec Q) ≤ C * R^2 * ∫⁻ η in closedBall 0 (2/R), f η`.
3. Definition of the difference Fourier transform
   `deltaHat bad a Q B₀ τ ζ = ∫ c, multD a (τ + ⟨c, ζ⟩) * gFourier bad.σ (packMat Q c B₀) ((τ + ⟨c, ζ⟩) • wVec Q) ζ dc`
   and proof that its joint `L²` energy over `(Q, B₀, τ, ζ)` tends to `0` as `a = 2⁻ⁿ → 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Matrix

namespace SingletonRect.RectHelpers

open KPlane

local instance instSecondCountableMatrix (m n : ℕ) :
    SecondCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin n → ℝ))

local instance instSecondCountableOrthogonalGroup (n : ℕ) :
    SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

local instance instBorelSpaceOrthogonalGroup (n : ℕ) :
    BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Subtype.borelSpace _

/-- Helper: volume of a matrix box `box k m b` equals `ENNReal.ofReal ((2 * b) ^ (k * m))`. -/
lemma volume_box_mat (k m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (volume : Measure (Mat k m)) (box k m b) = ENNReal.ofReal ((2 * b) ^ (k * m)) := by
  change Measure.pi (fun _ : Fin m ↦ (volume : Measure (Fin k → ℝ))) {A | ∀ i j, |A i j| ≤ b} = _
  have hEq : {A : Fin m → Fin k → ℝ | ∀ i j, |A i j| ≤ b} =
      Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin k ↦ Icc (-b) b := by
    ext A
    simp only [mem_setOf_eq, mem_univ_pi, mem_Icc, ← abs_le]
  rw [hEq, Measure.pi_pi]
  have hrow : (volume : Measure (Fin k → ℝ)) (Set.pi Set.univ fun _ : Fin k ↦ Icc (-b) b) =
      ENNReal.ofReal ((2 * b) ^ k) := by
    change Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]
    congr 1; ring
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hrow,
    ← ENNReal.ofReal_pow (by positivity), ← pow_mul]

/-- Helper: `lintegral` over a `Finset` sum. -/
private lemma lintegral_finset_sum_enn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hf_a, ih hf_s]

/-! ### Part 1: Orthogonal matrix decomposition `A = B + c wᵀ` -/

/-- The unit vector `w(Q) = Qᵀ e₀ ∈ E 3` (first row of `Q ∈ O(3)`). -/
def wVec (Q : Matrix.orthogonalGroup (Fin 3) ℝ) : E 3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦ (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 j

/-- Combine column `c : E 2` (column 0) and `B₀ : Mat 2 2` (columns 1, 2) into `Mat 3 2`. -/
def joinCol (c : E 2) (B₀ : Mat 2 2) : Mat 3 2 :=
  Matrix.of fun i j ↦ Fin.cases (c i) (fun j' ↦ B₀ i j') j

/-- Orthogonal matrix coordinates `packMat Q c B₀ = joinCol c B₀ * Q`. -/
def packMat (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (c : E 2) (B₀ : Mat 2 2) : Mat 3 2 :=
  joinCol c B₀ * (Q : Matrix (Fin 3) (Fin 3) ℝ)

/-- The `B` component `BMat Q B₀ = packMat Q 0 B₀` (annihilates `wVec Q`). -/
def BMat (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) : Mat 3 2 :=
  packMat Q 0 B₀

private lemma orth_mul_transpose {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
  Q.2.2

private lemma orth_transpose_mul {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  Q.2.1

private lemma isProbabilityMeasure_haarO (n : ℕ) : IsProbabilityMeasure (haarO n) :=
  ⟨by
    rw [haarO, ← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin n) ℝ)]
    exact Measure.haarMeasure_self⟩

lemma wVec_eq_rot_inv (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
    wVec Q = rot Q⁻¹ (WithLp.toLp 2 (Pi.single (0 : Fin 3) (1 : ℝ))) := by
  ext j
  change (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 j =
    ∑ k : Fin 3, ((Q⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) j k *
      (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) k
  rw [Fin.sum_univ_three]
  simp only [Pi.single_apply, ite_true, Fin.isValue, Fin.reduceEq, ite_false,
    mul_one, mul_zero, add_zero]
  have hinv : ((Q⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    have h1 : ((Q⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 := congr_arg Subtype.val (inv_mul_cancel Q)
    calc ((Q⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
        = ((Q⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * 1 := (mul_one _).symm
      _ = ((Q⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
            ((Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) := by
            rw [orth_mul_transpose Q]
      _ = (((Q⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
            (Q : Matrix (Fin 3) (Fin 3) ℝ)) * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rw [h1, one_mul]
  rw [hinv, Matrix.transpose_apply]

lemma norm_wVec (Q : Matrix.orthogonalGroup (Fin 3) ℝ) : ‖wVec Q‖ = 1 := by
  have hsq : ‖wVec Q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have h00 := congr_fun (congr_fun (orth_mul_transpose Q) 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] at h00
    simpa [wVec, sq] using h00
  nlinarith [norm_nonneg (wVec Q)]

/-- Decomposition identity: `packMat Q c B₀ = BMat Q B₀ + outerMat c (wVec Q)`. -/
theorem packMat_eq_add_outerMat (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (c : E 2) (B₀ : Mat 2 2) :
    packMat Q c B₀ = BMat Q B₀ + outerMat c (wVec Q) := by
  ext i j
  simp only [packMat, BMat, Matrix.add_apply, Matrix.mul_apply, joinCol, outerMat, wVec,
    Matrix.of_apply, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, PiLp.zero_apply, zero_mul, zero_add]
  ring

/-- Uniform box bounds on `(c, B₀)` whenever `packMat Q c B₀ ∈ box 3 2 b`. -/
theorem packMat_mem_box_bounds {b : ℝ} (hb : 0 < b) {Q : Matrix.orthogonalGroup (Fin 3) ℝ}
    {c : E 2} {B₀ : Mat 2 2} (h : packMat Q c B₀ ∈ box 3 2 b) :
    (∀ i : Fin 2, |c i| ≤ 2 * b) ∧ B₀ ∈ box 2 2 (2 * b) := by
  have hQ : (Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
    orth_mul_transpose Q
  have hrow_sq : ∀ i : Fin 2,
      ∑ k : Fin 3, (joinCol c B₀ i k) ^ 2 = ∑ j : Fin 3, (packMat Q c B₀ i j) ^ 2 := by
    intro i
    have hEq : (packMat Q c B₀) * (packMat Q c B₀)ᵀ = (joinCol c B₀) * (joinCol c B₀)ᵀ := by
      calc (packMat Q c B₀) * (packMat Q c B₀)ᵀ
          = (joinCol c B₀ * Q.1) * (Q.1ᵀ * (joinCol c B₀)ᵀ) := by rw [packMat, Matrix.transpose_mul]
        _ = joinCol c B₀ * ((Q.1 * Q.1ᵀ) * (joinCol c B₀)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = joinCol c B₀ * (joinCol c B₀)ᵀ := by rw [hQ, Matrix.one_mul]
    have hii := congr_fun (congr_fun hEq i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hii
    simpa [sq] using hii.symm
  have hrow_le : ∀ i : Fin 2, ∑ k : Fin 3, (joinCol c B₀ i k) ^ 2 ≤ (2 * b) ^ 2 := by
    intro i
    rw [hrow_sq i]
    have hsum : ∑ j : Fin 3, (packMat Q c B₀ i j) ^ 2 ≤ ∑ _j : Fin 3, b ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at hsum
    nlinarith [sq_nonneg b]
  refine ⟨fun i ↦ ?_, fun i j' ↦ ?_⟩
  · have h0 : (c i) ^ 2 ≤ ∑ k : Fin 3, (joinCol c B₀ i k) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [joinCol, Matrix.of_apply, Fin.cases_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq : |c i| ^ 2 ≤ (2 * b) ^ 2 := by rw [sq_abs]; exact h0.trans (hrow_le i)
    nlinarith [abs_nonneg (c i)]
  · have hj : (B₀ i j') ^ 2 ≤ ∑ k : Fin 3, (joinCol c B₀ i k) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [joinCol, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
      have hmem : (B₀ i j') ^ 2 ≤ ∑ k : Fin 2, (B₀ i k) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin 2 ↦ (B₀ i k) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j')
      linarith [sq_nonneg (c i)]
    have hsq : |B₀ i j'| ^ 2 ≤ (2 * b) ^ 2 := by rw [sq_abs]; exact hj.trans (hrow_le i)
    nlinarith [abs_nonneg (B₀ i j')]

/-- `packMat Q` is `MeasurePreserving` from `E 2 × Mat 2 2` to `Mat 3 2`. -/
theorem measurePreserving_packMat (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (fun p : E 2 × Mat 2 2 ↦ packMat Q p.1 p.2)
      ((volume : Measure (E 2)).prod (volume : Measure (Mat 2 2)))
      (volume : Measure (Mat 3 2)) := by
  -- Step 1: `(c, B₀) ↦ joinCol c B₀` is measure-preserving.
  have hjoin : MeasurePreserving (fun p : E 2 × Mat 2 2 ↦ joinCol p.1 p.2)
      ((volume : Measure (E 2)).prod (volume : Measure (Mat 2 2)))
      (volume : Measure (Mat 3 2)) := by
    have h1 : MeasurePreserving (fun p : E 2 × Mat 2 2 ↦
        ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm p.1, p.2))
        ((volume : Measure (E 2)).prod (volume : Measure (Mat 2 2)))
        ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → Fin 2 → ℝ))) :=
      (PiLp.volume_preserving_ofLp (Fin 2)).prod (MeasurePreserving.id _)
    have h2 : MeasurePreserving (fun p : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) ↦
        (MeasurableEquiv.finTwoArrow p.1, MeasurableEquiv.finTwoArrow p.2))
        ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → Fin 2 → ℝ)))
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
          ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → ℝ)))) :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).prod
        (MeasureTheory.volume_preserving_finTwoArrow (Fin 2 → ℝ))
    -- Swap middle coordinates `((a0, a1), (b0, b1)) ↦ ((a0, b0), (a1, b1))`.
    have h3 : MeasurePreserving (fun q : (ℝ × ℝ) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
        ((q.1.1, q.2.1), (q.1.2, q.2.2)))
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
          ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → ℝ))))
        (((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))).prod
          ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))) := by
      have ha1 := MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ)
        (volume : Measure ℝ) ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → ℝ)))
      have ha2 := (MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ)
        (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Fin 2 → ℝ))).symm
      have hc := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Fin 2 → ℝ)))
      have ha3 := MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Fin 2 → ℝ))
        (volume : Measure ℝ) (volume : Measure (Fin 2 → ℝ))
      have ha4 := (MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ)
        (volume : Measure (Fin 2 → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))).symm
      have hmid : MeasurePreserving (fun p : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (p.2.1, (p.1, p.2.2)))
          ((volume : Measure ℝ).prod ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → ℝ))))
          ((volume : Measure (Fin 2 → ℝ)).prod ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))) :=
        ha3.comp ((hc.prod (MeasurePreserving.id _)).comp ha2)
      exact ha4.comp (((MeasurePreserving.id _).prod hmid).comp ha1)
    have h4 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ × (Fin 2 → ℝ))).symm
        (((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))).prod
          ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))))
        (volume : Measure (Fin 2 → ℝ × (Fin 2 → ℝ))) :=
      (MeasureTheory.volume_preserving_finTwoArrow (ℝ × (Fin 2 → ℝ))).symm
    have h5 : MeasurePreserving (fun f : Fin 2 → ℝ × (Fin 2 → ℝ) ↦
        fun i : Fin 2 ↦ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm (f i))
        (volume : Measure (Fin 2 → ℝ × (Fin 2 → ℝ)))
        (volume : Measure (Fin 2 → Fin 3 → ℝ)) :=
      MeasureTheory.measurePreserving_pi _ _ fun _ ↦
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
    have hcomp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
    have hfun : (fun p : E 2 × Mat 2 2 ↦ joinCol p.1 p.2) =
        (fun f : Fin 2 → ℝ × (Fin 2 → ℝ) ↦ fun i : Fin 2 ↦
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm (f i)) ∘
        (MeasurableEquiv.finTwoArrow (α := ℝ × (Fin 2 → ℝ))).symm ∘
        (fun q : (ℝ × ℝ) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) ∘
        (fun p : (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) ↦ (MeasurableEquiv.finTwoArrow p.1, MeasurableEquiv.finTwoArrow p.2)) ∘
        (fun p : E 2 × Mat 2 2 ↦ ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm p.1, p.2)) := by
      funext ⟨c, B₀⟩
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rwa [hfun]
  -- Step 2: `A ↦ A * Q` is measure-preserving (row-wise orthogonal transformation).
  have hmulQ : MeasurePreserving (fun A : Mat 3 2 ↦ A * (Q : Matrix (Fin 3) (Fin 3) ℝ))
      (volume : Measure (Mat 3 2)) (volume : Measure (Mat 3 2)) := by
    have hrow : MeasurePreserving (fun v : Fin 3 → ℝ ↦
        (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec v)
        (volume : Measure (Fin 3 → ℝ)) (volume : Measure (Fin 3 → ℝ)) := by
      let L : E 3 ≃ₗᵢ[ℝ] E 3 := {
        toLinearEquiv :=
          LinearEquiv.ofLinearMap
            (Matrix.toEuclideanLin (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)
            (Matrix.toEuclideanLin (Q : Matrix (Fin 3) (Fin 3) ℝ))
            (by
              ext x i
              change (Matrix.mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
                  (Matrix.mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ) x.ofLp)) i = x i
              rw [Matrix.mulVec_mulVec, orth_transpose_mul Q, Matrix.one_mulVec])
            (by
              ext x i
              change (Matrix.mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ)
                  (Matrix.mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ x.ofLp)) i = x i
              rw [Matrix.mulVec_mulVec, orth_mul_transpose Q, Matrix.one_mulVec])
        norm_map' := by
          intro x
          have hsq : ‖Matrix.toEuclideanLin (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ x‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs]
            have h1 : ∑ a : Fin 3, (Matrix.toEuclideanLin (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ x a) ^ 2 =
                dotProduct (Matrix.mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ x.ofLp)
                  (Matrix.mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ x.ofLp) := by
              simp only [dotProduct, sq]; rfl
            rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
            have hQQ : ((Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
              rw [Matrix.transpose_transpose]; exact orth_mul_transpose Q
            rw [hQQ, Matrix.vecMul_one]
            simp only [dotProduct, sq]
          change ‖Matrix.toEuclideanLin (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ x‖ = ‖x‖
          nlinarith [norm_nonneg (Matrix.toEuclideanLin (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ x), norm_nonneg x]
      }
      have hLmp : MeasurePreserving L volume volume := L.measurePreserving
      have hcomp := (PiLp.volume_preserving_ofLp (Fin 3)).comp
        (hLmp.comp (PiLp.volume_preserving_toLp (Fin 3)))
      exact hcomp
    have hpi := MeasureTheory.measurePreserving_pi _ _ (fun _ : Fin 2 ↦ hrow)
    have hfun : (fun A : Mat 3 2 ↦ A * (Q : Matrix (Fin 3) (Fin 3) ℝ)) =
        fun A : Fin 2 → Fin 3 → ℝ ↦ fun i : Fin 2 ↦ (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.mulVec (A i) := by
      funext A; ext i j
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rwa [hfun]
  exact hmulQ.comp hjoin

/-! ### Part 2: 3D line-polar averaging inequality for `wVec Q` -/

/-- The permutation matrix in `O(3)` swapping coordinate `0` and coordinate `2`. -/
private def swap02 : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then (1 : ℝ) else 0, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Embed `R ∈ O(2)` into `O(3)` as `diag(1, R)`. -/
private def embedO2 (R : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of fun i j : Fin 3 ↦
      Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ (R : Matrix (Fin 2) (Fin 2) ℝ) i' j') j) i, by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hR := orth_mul_transpose R
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Function.swap]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Function.swap, Matrix.one_apply, Ne.symm, Fin.succ_ne_zero]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Function.swap, Matrix.one_apply, Ne.symm, Fin.succ_ne_zero]
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Matrix.transpose_apply,
        Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, Matrix.one_apply, Fin.succ_inj]
      have hij := congr_fun (congr_fun hR i') j'
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij⟩

/-- Algebraic identity: `rot Q⁻¹ (0, rot R⁻¹ (0, t)) = (t 0) • wVec (swap02 * embedO2 R * Q)`. -/
private lemma rot_nested_eq_wVec (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (R : Matrix.orthogonalGroup (Fin 2) ℝ) (t : E 1) :
    rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i : Fin 2 ↦
        rot R⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun j : Fin 1 ↦ t j)) i)) =
      (t 0) • wVec (swap02 * embedO2 R * Q) := by
  have hinv_mat : ∀ {n : ℕ} (M : Matrix.orthogonalGroup (Fin n) ℝ),
      ((M⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        (M : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    intro n M
    have h1 : ((M⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        (M : Matrix (Fin n) (Fin n) ℝ) = 1 := congr_arg Subtype.val (inv_mul_cancel M)
    calc ((M⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        = ((M⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * 1 := (mul_one _).symm
      _ = ((M⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            ((M : Matrix (Fin n) (Fin n) ℝ) * (M : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by rw [orth_mul_transpose M]
      _ = (((M⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            (M : Matrix (Fin n) (Fin n) ℝ)) * (M : Matrix (Fin n) (Fin n) ℝ)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (M : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rw [h1, Matrix.one_mul]
  ext a
  change ∑ b : Fin 3, ((Q⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) a b *
      (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) fun i : Fin 2 ↦
        ∑ c : Fin 2, ((R⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i c *
          (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) fun j : Fin 1 ↦ t j) c) b =
    t 0 * ((swap02 * embedO2 R * Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) 0 a
  rw [hinv_mat Q, hinv_mat R]
  have hLHS : ∑ b : Fin 3, (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ a b *
      (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) fun i : Fin 2 ↦
        ∑ c : Fin 2, (R : Matrix (Fin 2) (Fin 2) ℝ)ᵀ i c *
          (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) fun j : Fin 1 ↦ t j) c) b =
      (Q : Matrix (Fin 3) (Fin 3) ℝ) 1 a * ((R : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * t 0) +
      (Q : Matrix (Fin 3) (Fin 3) ℝ) 2 a * ((R : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * t 0) := by
    rw [Fin.sum_univ_three]
    have h0 : Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) (fun i : Fin 2 ↦
        ∑ c : Fin 2, (R : Matrix (Fin 2) (Fin 2) ℝ)ᵀ i c *
          (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) fun j : Fin 1 ↦ t j) c) 0 = 0 := rfl
    have h1 : Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) (fun i : Fin 2 ↦
        ∑ c : Fin 2, (R : Matrix (Fin 2) (Fin 2) ℝ)ᵀ i c *
          (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) fun j : Fin 1 ↦ t j) c) 1 =
        (R : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * t 0 := by
      change ∑ c : Fin 2, (R : Matrix (Fin 2) (Fin 2) ℝ) c 0 *
        (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) fun j : Fin 1 ↦ t j) c = _
      rw [Fin.sum_univ_two]
      change (R : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * 0 + (R : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * t 0 = _
      ring
    have h2 : Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) (fun i : Fin 2 ↦
        ∑ c : Fin 2, (R : Matrix (Fin 2) (Fin 2) ℝ)ᵀ i c *
          (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) fun j : Fin 1 ↦ t j) c) 2 =
        (R : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * t 0 := by
      change ∑ c : Fin 2, (R : Matrix (Fin 2) (Fin 2) ℝ) c 1 *
        (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) fun j : Fin 1 ↦ t j) c = _
      rw [Fin.sum_univ_two]
      change (R : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * 0 + (R : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * t 0 = _
      ring
    rw [h0, h1, h2]
    simp only [Matrix.transpose_apply, mul_zero, zero_add]
  have hRHS : ((swap02 * embedO2 R * Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) 0 a =
      (R : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (Q : Matrix (Fin 3) (Fin 3) ℝ) 1 a +
      (R : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (Q : Matrix (Fin 3) (Fin 3) ℝ) 2 a := by
    change (((swap02 : Matrix (Fin 3) (Fin 3) ℝ) * (embedO2 R : Matrix (Fin 3) (Fin 3) ℝ)) *
      (Q : Matrix (Fin 3) (Fin 3) ℝ)) 0 a = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hs0 : ((swap02 : Matrix (Fin 3) (Fin 3) ℝ) * (embedO2 R : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      change (0 : ℝ) * 1 + 0 * 0 + 1 * 0 = 0; ring
    have hs1 : ((swap02 : Matrix (Fin 3) (Fin 3) ℝ) * (embedO2 R : Matrix (Fin 3) (Fin 3) ℝ)) 0 1 =
        (R : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      change (0 : ℝ) * 0 + 0 * (R : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + 1 * (R : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _; ring
    have hs2 : ((swap02 : Matrix (Fin 3) (Fin 3) ℝ) * (embedO2 R : Matrix (Fin 3) (Fin 3) ℝ)) 0 2 =
        (R : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      change (0 : ℝ) * 0 + 0 * (R : Matrix (Fin 2) (Fin 2) ℝ) 0 1 + 1 * (R : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _; ring
    rw [hs0, hs1, hs2]; ring
  rw [hLHS, hRHS]
  ring

/-- **3D line-polar identity:**
There exists `C > 0` such that for every measurable `f : E 3 → ℝ≥0∞`,
`∫⁻ Q, ∫⁻ v : ℝ, ENNReal.ofReal (v ^ 2) * f (v • wVec Q) ∂volume ∂haarO 3 ∂haarO 3 = ENNReal.ofReal C * ∫⁻ ξ : E 3, f ξ ∂volume`. -/
theorem line_polar_3d :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E 3 → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ v : ℝ, ENNReal.ofReal (v ^ 2) * f (v • wVec Q) ∂volume ∂haarO 3 =
        ENNReal.ofReal C * ∫⁻ ξ : E 3, f ξ ∂volume := by
  obtain ⟨C2, hC2, hhyp2⟩ := hyperplane_polar (j := 2) (by omega)
  obtain ⟨C1, hC1, hhyp1⟩ := hyperplane_polar (j := 1) (by omega)
  refine ⟨C1 * C2, mul_pos hC1 hC2, fun f hf ↦ ?_⟩
  haveI : IsProbabilityMeasure (haarO 3) := isProbabilityMeasure_haarO 3
  haveI : IsProbabilityMeasure (haarO 2) := isProbabilityMeasure_haarO 2
  haveI : (haarO 3).IsMulLeftInvariant := by unfold haarO; infer_instance
  have hw_cont : Continuous wVec := by
    have hpi : Continuous fun Q : Matrix.orthogonalGroup (Fin 3) ℝ ↦
        fun j : Fin 3 ↦ (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 j := by
      rw [continuous_pi_iff]; intro j
      exact (continuous_apply j).comp ((continuous_apply 0).comp continuous_subtype_val)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi
  -- Identify `E 1` with `ℝ` via `e1 : E 1 ≃ᵐ ℝ`.
  let e1 : E 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he1_mp : MeasurePreserving e1 (volume : Measure (E 1)) (volume : Measure ℝ) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 1))
  -- Apply `hhyp1` inside `hhyp2`.
  have hstep1 : ENNReal.ofReal (C1 * C2) * ∫⁻ ξ : E 3, f ξ ∂volume =
      ∫⁻ Q, ∫⁻ R, ∫⁻ t : E 1,
        ENNReal.ofReal ((t 0) ^ 2) * f ((t 0) • wVec (swap02 * embedO2 R * Q))
        ∂volume ∂haarO 2 ∂haarO 3 := by
    rw [ENNReal.ofReal_mul hC1.le, mul_assoc, ← hhyp2 f hf,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun Q ↦ ?_
    have hQ_meas : Measurable fun η : E 2 ↦
        ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i : Fin 2 ↦ η i))) := by
      have hc : Continuous fun η : E 2 ↦
          rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i : Fin 2 ↦ η i)) := by
        have hpi : Continuous fun η : E 2 ↦ (Fin.cons (0 : ℝ) (fun i : Fin 2 ↦ η i) : Fin 3 → ℝ) := by
          rw [continuous_pi_iff]; intro i
          refine Fin.cases continuous_const (fun i' ↦ ?_) i
          exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i'
        exact (Matrix.toEuclideanLin ((Q⁻¹ : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)).continuous_of_finiteDimensional.comp
          ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi)
      exact (ENNReal.measurable_ofReal.comp continuous_norm.measurable).mul (hf.comp hc.measurable)
    rw [← hhyp1 _ hQ_meas]
    refine lintegral_congr fun R ↦ lintegral_congr fun t ↦ ?_
    rw [rot_nested_eq_wVec Q R t, ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    have hnt : ‖t‖ = |t 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have hrot_n : ‖rot R⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun j : Fin 1 ↦ t j))‖ = |t 0| := by
      have hsq : ‖rot R⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun j : Fin 1 ↦ t j))‖ ^ 2 = (t 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        have h1 : ∑ a : Fin 2, (rot R⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun j : Fin 1 ↦ t j)) a) ^ 2 =
            dotProduct (Matrix.mulVec (R⁻¹).1 (Fin.cons (0 : ℝ) fun j : Fin 1 ↦ t j))
              (Matrix.mulVec (R⁻¹).1 (Fin.cons (0 : ℝ) fun j : Fin 1 ↦ t j)) := by
          simp only [dotProduct, rot, sq]; rfl
        rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
          orth_transpose_mul (R⁻¹), Matrix.vecMul_one]
        simp [dotProduct, Fin.sum_univ_two, sq]
      nlinarith [norm_nonneg (rot R⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun j : Fin 1 ↦ t j))),
        sq_abs (t 0), abs_nonneg (t 0)]
    rw [hnt, hrot_n, ← sq, sq_abs]
  -- Change `t : E 1` to `v : ℝ` via `he1_mp`, then swap `Q` and `R` and use left-invariance of `haarO 3`.
  have hstep2 : ∀ Q R,
      ∫⁻ t : E 1, ENNReal.ofReal ((t 0) ^ 2) * f ((t 0) • wVec (swap02 * embedO2 R * Q)) ∂volume =
      ∫⁻ v : ℝ, ENNReal.ofReal (v ^ 2) * f (v • wVec (swap02 * embedO2 R * Q)) ∂volume := by
    intro Q R
    have hg_meas : Measurable fun v : ℝ ↦
        ENNReal.ofReal (v ^ 2) * f (v • wVec (swap02 * embedO2 R * Q)) :=
      (ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable).mul
        (hf.comp (continuous_id.smul continuous_const).measurable)
    rw [← he1_mp.lintegral_comp hg_meas]
    rfl
  rw [hstep1]
  simp_rw [hstep2]
  have hmeas_QR : Measurable fun p : Matrix.orthogonalGroup (Fin 3) ℝ × Matrix.orthogonalGroup (Fin 2) ℝ ↦
      ∫⁻ v : ℝ, ENNReal.ofReal (v ^ 2) * f (v • wVec (swap02 * embedO2 p.2 * p.1)) ∂volume := by
    have hembed_cont : Continuous embedO2 := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_matrix fun i j ↦ ?_
      refine Fin.cases (Fin.cases continuous_const (fun _ ↦ continuous_const) j)
        (fun i' ↦ Fin.cases continuous_const
          (fun j' ↦ (continuous_apply j').comp ((continuous_apply i').comp continuous_subtype_val)) j) i
    have hprod_cont : Continuous fun q : (Matrix.orthogonalGroup (Fin 3) ℝ × Matrix.orthogonalGroup (Fin 2) ℝ) × ℝ ↦
        q.2 • wVec (swap02 * embedO2 q.1.2 * q.1.1) :=
      continuous_snd.smul (hw_cont.comp
        ((continuous_const.mul (hembed_cont.comp (continuous_snd.comp continuous_fst))).mul
          (continuous_fst.comp continuous_fst)))
    exact ((ENNReal.measurable_ofReal.comp ((continuous_pow 2).comp continuous_snd).measurable).mul
      (hf.comp hprod_cont.measurable)).lintegral_prod_right'
  have hswap := lintegral_lintegral_swap (μ := haarO 3) (ν := haarO 2)
    (f := fun Q R ↦ ∫⁻ v : ℝ, ENNReal.ofReal (v ^ 2) * f (v • wVec (swap02 * embedO2 R * Q)) ∂volume)
    hmeas_QR.aemeasurable
  rw [hswap]
  have hleft : ∀ R : Matrix.orthogonalGroup (Fin 2) ℝ,
      ∫⁻ Q, ∫⁻ v : ℝ, ENNReal.ofReal (v ^ 2) * f (v • wVec (swap02 * embedO2 R * Q)) ∂volume ∂haarO 3 =
      ∫⁻ Q, ∫⁻ v : ℝ, ENNReal.ofReal (v ^ 2) * f (v • wVec Q) ∂volume ∂haarO 3 := by
    intro R
    exact lintegral_mul_left_eq_self
      (fun Q ↦ ∫⁻ v : ℝ, ENNReal.ofReal (v ^ 2) * f (v • wVec Q) ∂volume)
      (swap02 * embedO2 R)
  simp_rw [hleft]
  rw [lintegral_const, measure_univ, mul_one]

/-- Annulus version of the 3D line-polar bound:
`∫⁻ Q, ∫⁻ v in {1/R ≤ |v| ∧ |v| < 2/R}, f (v • wVec Q) ∂volume ∂haarO 3 ≤ C * R^2 * ∫⁻ η in closedBall 0 (2/R), f η`. -/
theorem polar_wVec_annulus_le :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : E 3 → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}, f (v • wVec Q) ∂volume ∂haarO 3 ≤
        ENNReal.ofReal (C * R ^ 2) *
          ∫⁻ η in Metric.closedBall (0 : E 3) (2 / R), f η ∂volume := by
  obtain ⟨C, hC, hpol⟩ := line_polar_3d
  refine ⟨C, hC, fun R hR f hf ↦ ?_⟩
  let g : E 3 → ℝ≥0∞ := (Metric.closedBall (0 : E 3) (2 / R)).indicator f
  have hg_meas : Measurable g := hf.indicator measurableSet_closedBall
  have h1 : ∫⁻ Q, ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}, f (v • wVec Q) ∂volume ∂haarO 3 ≤
      ENNReal.ofReal (R ^ 2) *
        ∫⁻ Q, ∫⁻ v : ℝ, ENNReal.ofReal (v ^ 2) * g (v • wVec Q) ∂volume ∂haarO 3 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun Q ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmeas_A : MeasurableSet {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R} :=
      (isClosed_le continuous_const continuous_abs).measurableSet.inter
        (isOpen_lt continuous_abs continuous_const).measurableSet
    refine (setLIntegral_mono' hmeas_A fun v hv ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have hmem : v • wVec Q ∈ Metric.closedBall (0 : E 3) (2 / R) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_wVec, mul_one]
      exact hv.2.le
    rw [show g (v • wVec Q) = f (v • wVec Q) from indicator_of_mem hmem f,
      ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R)]
    have hge1 : (1 : ℝ) ≤ R ^ 2 * v ^ 2 := by
      have hRv : 1 ≤ R * |v| := (div_le_iff₀' hR).mp hv.1
      have hsq : (1 : ℝ) ^ 2 ≤ (R * |v|) ^ 2 := pow_le_pow_left₀ zero_le_one hRv 2
      rw [mul_pow, sq_abs, one_pow] at hsq
      exact hsq
    calc f (v • wVec Q) = 1 * f (v • wVec Q) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (R ^ 2 * v ^ 2) * f (v • wVec Q) :=
          mul_le_mul_left (ENNReal.one_le_ofReal.mpr hge1) _
  calc ∫⁻ Q, ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}, f (v • wVec Q) ∂volume ∂haarO 3
      ≤ ENNReal.ofReal (R ^ 2) *
          ∫⁻ Q, ∫⁻ v : ℝ, ENNReal.ofReal (v ^ 2) * g (v • wVec Q) ∂volume ∂haarO 3 := h1
    _ = ENNReal.ofReal (R ^ 2) * (ENNReal.ofReal C * ∫⁻ ξ : E 3, g ξ ∂volume) := by
        rw [hpol g hg_meas]
    _ = ENNReal.ofReal (C * R ^ 2) * ∫⁻ η in Metric.closedBall (0 : E 3) (2 / R), f η ∂volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm (R ^ 2) C,
          lintegral_indicator measurableSet_closedBall]

/-! ### Part 3: Difference Fourier transform `Δ̂_a` and `L²` energy decay -/

/-- The translation Fourier multiplier `D_a(v) = (1/(2a)) ∫_{-a}^a exp(i u v) du - 1`. -/
def multD (a v : ℝ) : ℂ :=
  ((1 / (2 * a) : ℝ) : ℂ) *
    (∫ u in (-a)..a, Complex.exp (((u * v : ℝ) : ℂ) * Complex.I)) - 1

/-- The difference Fourier transform at `(Q, B₀, τ, ζ)`:
`Δ̂_a(Q, B₀; τ, ζ) = ∫ c, D_a(τ + ⟨c, ζ⟩) * g_{packMat Q c B₀}((τ + ⟨c, ζ⟩) • wVec Q, ζ) dc`. -/
def deltaHat {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) (a : ℝ)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) (τ : ℝ) (ζ : E 2) : ℂ :=
  ∫ c : E 2, multD a (τ + inner ℝ c ζ) *
    gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ

/-- Continuity of `v ↦ multD a v`. -/
lemma continuous_multD (a : ℝ) : Continuous (multD a) := by
  unfold multD
  refine (continuous_const.mul ?_).sub continuous_const
  rw [continuous_iff_continuousAt]
  intro v₀
  have h1 : ∀ v, (∫ u in (-a)..a, Complex.exp (((u * v : ℝ) : ℂ) * Complex.I)) =
      ∫ u in uIoc (-a) a, (if -a ≤ a then (1 : ℂ) else -1) *
        Complex.exp (((u * v : ℝ) : ℂ) * Complex.I) := by
    intro v
    by_cases ha : -a ≤ a
    · rw [intervalIntegral.integral_of_le ha, uIoc_of_le ha, if_pos ha]
      simp
    · push Not at ha
      rw [intervalIntegral.integral_of_ge ha.le, uIoc_of_ge ha.le, if_neg (not_le.mpr ha)]
      simp [integral_neg]
  simp_rw [h1]
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun _ : ℝ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun v ↦
      (Continuous.aestronglyMeasurable (by fun_prop))
  · exact Filter.Eventually.of_forall fun v ↦ ae_of_all _ fun u ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      split_ifs <;> simp
  · exact integrableOn_const (measure_Ioc_lt_top.ne)
  · exact ae_of_all _ fun u ↦ (Continuous.continuousAt (by fun_prop))

/-- `packMat Q c B₀ ∉ box 3 2 b → gFourier bad.σ (packMat Q c B₀) η ζ = 0`. -/
lemma gFourier_eq_zero_of_not_mem_box {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    {A : Mat 3 2} (hA : A ∉ box 3 2 bad.b) (η : E 3) (ζ : E 2) :
    gFourier bad.σ A η ζ = 0 := by
  unfold gFourier
  rw [bad.hzero A hA]
  simp

/-- Continuous `packMat` in `(Q, c, B₀)`. -/
lemma continuous_packMat :
    Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × E 2) × Mat 2 2 ↦
      packMat p.1.1 p.1.2 p.2 := by
  refine continuous_matrix fun i j ↦ ?_
  have hEq : (fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × E 2) × Mat 2 2 ↦ packMat p.1.1 p.1.2 p.2 i j) =
      fun p ↦ p.1.2 i * (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j +
        p.2 i 0 * (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 j +
        p.2 i 1 * (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 j := by
    ext p
    simp only [packMat, joinCol, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.cases_zero, Fin.cases_succ]
    rfl
  rw [hEq]
  have hQ_val : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × E 2) × Mat 2 2 ↦
      (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    continuous_subtype_val.comp ((continuous_fst : Continuous fun x : Matrix.orthogonalGroup (Fin 3) ℝ × E 2 ↦ x.1).comp continuous_fst)
  have hQ0 : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × E 2) × Mat 2 2 ↦
      (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j :=
    (continuous_apply j).comp ((continuous_apply 0).comp hQ_val)
  have hQ1 : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × E 2) × Mat 2 2 ↦
      (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 j :=
    (continuous_apply j).comp ((continuous_apply 1).comp hQ_val)
  have hQ2 : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × E 2) × Mat 2 2 ↦
      (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 j :=
    (continuous_apply j).comp ((continuous_apply 2).comp hQ_val)
  have hc : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × E 2) × Mat 2 2 ↦ p.1.2 i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp (continuous_snd.comp continuous_fst)
  have hb0 : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × E 2) × Mat 2 2 ↦ p.2 i 0 :=
    (continuous_apply 0).comp ((continuous_apply i).comp continuous_snd)
  have hb1 : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × E 2) × Mat 2 2 ↦ p.2 i 1 :=
    (continuous_apply 1).comp ((continuous_apply i).comp continuous_snd)
  exact ((hc.mul hQ0).add (hb0.mul hQ1)).add (hb1.mul hQ2)

/-- Continuous `wVec`. -/
lemma continuous_wVec : Continuous wVec := by
  have hpi : Continuous fun Q : Matrix.orthogonalGroup (Fin 3) ℝ ↦
      fun j : Fin 3 ↦ (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 j := by
    rw [continuous_pi_iff]; intro j
    exact (continuous_apply j).comp ((continuous_apply 0).comp continuous_subtype_val)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi

/-- Abstract Tonelli + `packMat` measure-preservation swap (keeps `isDefEq` opaque to `gFourier`). -/
private lemma lintegral_packMat_swap_QA (S : Set ℝ) (F : Mat 3 2 → E 3 → ℝ≥0∞)
    (hF : Measurable fun p : Mat 3 2 × E 3 ↦ F p.1 p.2) :
    ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ c : E 2,
      ∫⁻ v in S, F (packMat Q c B₀) (v • wVec Q) ∂volume ∂volume ∂volume ∂haarO 3 =
    ∫⁻ A : Mat 3 2, ∫⁻ Q, ∫⁻ v in S, F A (v • wVec Q) ∂volume ∂haarO 3 ∂volume := by
  haveI : IsProbabilityMeasure (haarO 3) := isProbabilityMeasure_haarO 3
  have hpack_swap : ∀ Q : Matrix.orthogonalGroup (Fin 3) ℝ,
      ∫⁻ B₀ : Mat 2 2, ∫⁻ c : E 2,
        ∫⁻ v in S, F (packMat Q c B₀) (v • wVec Q) ∂volume ∂volume =
      ∫⁻ A : Mat 3 2, ∫⁻ v in S, F A (v • wVec Q) ∂volume ∂volume := by
    intro Q
    have hm_A : Measurable fun A : Mat 3 2 ↦ ∫⁻ v in S, F A (v • wVec Q) ∂volume :=
      (hF.comp (measurable_fst.prodMk (continuous_snd.smul continuous_const).measurable)).lintegral_prod_right'
    have hm_cB : Measurable fun p : E 2 × Mat 2 2 ↦
        ∫⁻ v in S, F (packMat Q p.1 p.2) (v • wVec Q) ∂volume :=
      hm_A.comp (measurePreserving_packMat Q).measurable
    have hm_Bc : Measurable fun p : Mat 2 2 × E 2 ↦
        ∫⁻ v in S, F (packMat Q p.2 p.1) (v • wVec Q) ∂volume :=
      hm_cB.comp measurable_swap
    rw [lintegral_lintegral_swap hm_Bc.aemeasurable, ← lintegral_prod _ hm_cB.aemeasurable]
    exact (measurePreserving_packMat Q).lintegral_comp hm_A
  simp_rw [hpack_swap]
  have hm_QA : Measurable (Function.uncurry fun (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (A : Mat 3 2) ↦
      ∫⁻ v in S, F A (v • wVec Q) ∂volume) :=
    (hF.comp ((measurable_snd.comp measurable_fst).prodMk
      ((continuous_snd.smul (continuous_wVec.comp (continuous_fst.comp continuous_fst))).measurable))).lintegral_prod_right'
  exact lintegral_lintegral_swap hm_QA.aemeasurable

/-- Abstract `τ`-shift + Tonelli over `(τ, ζ ∈ Ak, c)` (keeps `isDefEq` opaque to `gFourier`). -/
private lemma lintegral_shift_Ak_eq (Ak : Set (E 2)) (hAk : MeasurableSet Ak)
    (G : E 2 → ℝ → E 2 → ℝ≥0∞)
    (hG : Measurable fun p : (E 2 × ℝ) × E 2 ↦ G p.1.1 p.1.2 p.2) :
    ∫⁻ τ : ℝ, ∫⁻ ζ in Ak, ∫⁻ c : E 2, G c (τ + inner ℝ c ζ) ζ ∂volume ∂volume ∂volume =
    ∫⁻ c : E 2, ∫⁻ v : ℝ, ∫⁻ ζ in Ak, G c v ζ ∂volume ∂volume ∂volume := by
  have hm_shift : Measurable fun p : (ℝ × E 2) × E 2 ↦ G p.2 (p.1.1 + inner ℝ p.2 p.1.2) p.1.2 :=
    hG.comp ((measurable_snd.prodMk ((measurable_fst.comp measurable_fst).add
      (Continuous.inner continuous_snd (continuous_snd.comp continuous_fst)).measurable)).prodMk
      (measurable_snd.comp measurable_fst))
  calc ∫⁻ τ : ℝ, ∫⁻ ζ in Ak, ∫⁻ c : E 2, G c (τ + inner ℝ c ζ) ζ ∂volume ∂volume ∂volume
      = ∫⁻ ζ in Ak, ∫⁻ τ : ℝ, ∫⁻ c : E 2, G c (τ + inner ℝ c ζ) ζ ∂volume ∂volume ∂volume :=
        lintegral_lintegral_swap hm_shift.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ ζ in Ak, ∫⁻ c : E 2, ∫⁻ τ : ℝ, G c (τ + inner ℝ c ζ) ζ ∂volume ∂volume ∂volume := by
        refine setLIntegral_congr_fun hAk fun ζ _ ↦ ?_
        have hm_τc : Measurable (Function.uncurry fun (τ : ℝ) (c : E 2) ↦ G c (τ + inner ℝ c ζ) ζ) :=
          hm_shift.comp ((measurable_fst.prodMk (measurable_const (a := ζ))).prodMk measurable_snd)
        exact lintegral_lintegral_swap hm_τc.aemeasurable
    _ = ∫⁻ ζ in Ak, ∫⁻ c : E 2, ∫⁻ v : ℝ, G c v ζ ∂volume ∂volume ∂volume := by
        refine setLIntegral_congr_fun hAk fun ζ _ ↦ lintegral_congr fun c ↦ ?_
        exact lintegral_add_right_eq_self (fun v ↦ G c v ζ) (inner ℝ c ζ)
    _ = ∫⁻ c : E 2, ∫⁻ ζ in Ak, ∫⁻ v : ℝ, G c v ζ ∂volume ∂volume ∂volume := by
        rw [lintegral_lintegral_swap]
        exact (hG.comp (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_fst.comp measurable_fst))).lintegral_prod_right'.aemeasurable
    _ = ∫⁻ c : E 2, ∫⁻ v : ℝ, ∫⁻ ζ in Ak, G c v ζ ∂volume ∂volume ∂volume := by
        refine lintegral_congr fun c ↦ ?_
        have hm_ζv : Measurable (Function.uncurry fun (ζ : E 2) (v : ℝ) ↦ G c v ζ) :=
          hG.comp (((measurable_const (a := c)).prodMk measurable_snd).prodMk measurable_fst)
        exact lintegral_lintegral_swap hm_ζv.aemeasurable

/-- Abstract 4D iterated `lintegral` of a `Finset` sum (keeps `isDefEq` opaque to `deltaPiece`). -/
private lemma lintegral_4d_finset_sum {ι : Type*} (s : Finset ι) (Ak : Set (E 2))
    (f : ι → Matrix.orthogonalGroup (Fin 3) ℝ → Mat 2 2 → ℝ → E 2 → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
      f i p.1.1.1 p.1.1.2 p.1.2 p.2) :
    ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ in Ak, ∑ i ∈ s, f i Q B₀ τ ζ ∂volume ∂volume ∂volume ∂haarO 3 =
    ∑ i ∈ s, ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ in Ak, f i Q B₀ τ ζ ∂volume ∂volume ∂volume ∂haarO 3 := by
  have h1 : ∀ Q B₀ τ,
      ∫⁻ ζ in Ak, ∑ i ∈ s, f i Q B₀ τ ζ ∂volume =
      ∑ i ∈ s, ∫⁻ ζ in Ak, f i Q B₀ τ ζ ∂volume := fun Q B₀ τ ↦
    lintegral_finset_sum_enn s (fun i ζ ↦ f i Q B₀ τ ζ) fun i hi ↦
      (hf i hi).comp ((measurable_const (a := ((Q, B₀), τ))).prodMk measurable_id)
  simp_rw [h1]
  have h2 : ∀ Q B₀,
      ∫⁻ τ : ℝ, ∑ i ∈ s, ∫⁻ ζ in Ak, f i Q B₀ τ ζ ∂volume ∂volume =
      ∑ i ∈ s, ∫⁻ τ : ℝ, ∫⁻ ζ in Ak, f i Q B₀ τ ζ ∂volume ∂volume := fun Q B₀ ↦
    lintegral_finset_sum_enn s _ fun i hi ↦
      (hf i hi).lintegral_prod_right'.comp ((measurable_const (a := (Q, B₀))).prodMk measurable_id)
  simp_rw [h2]
  have h3 : ∀ Q,
      ∫⁻ B₀ : Mat 2 2, ∑ i ∈ s, ∫⁻ τ : ℝ, ∫⁻ ζ in Ak, f i Q B₀ τ ζ ∂volume ∂volume ∂volume =
      ∑ i ∈ s, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ in Ak, f i Q B₀ τ ζ ∂volume ∂volume ∂volume := fun Q ↦
    lintegral_finset_sum_enn s _ fun i hi ↦
      (hf i hi).lintegral_prod_right'.lintegral_prod_right'.comp
        ((measurable_const (a := Q)).prodMk measurable_id)
  simp_rw [h3]
  exact lintegral_finset_sum_enn s _ fun i hi ↦
    (hf i hi).lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'

/-- Helper: Cauchy-Schwarz for complex integral over a measurable set `S` of finite measure:
`‖∫ c in S, f c‖² ≤ (volume S).toReal * ∫ c in S, ‖f c‖²` (stated directly in `ENNReal`). -/
private lemma norm_setIntegral_sq_le_volume_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS_meas : MeasurableSet S) (hS_fin : μ S ≠ ⊤)
    {f : α → ℂ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ c ∈ S, ‖f c‖ ≤ M) :
    ENNReal.ofReal (‖∫ c in S, f c ∂μ‖ ^ 2) ≤
      μ S * ∫⁻ c in S, ENNReal.ofReal (‖f c‖ ^ 2) ∂μ := by
  haveI : IsFiniteMeasure (μ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin.lt_top⟩
  have hf_int : IntegrableOn f S μ :=
    (integrableOn_const (hs := hS_fin)).mono' hf_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem hS_meas fun c hc ↦ by simpa [Real.norm_of_nonneg hM] using hf_bd c hc)
  have hf_sq_int : IntegrableOn (fun c ↦ ‖f c‖ ^ 2) S μ :=
    (integrableOn_const (C := M ^ 2) (hs := hS_fin)).mono'
      (hf_meas.norm.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS_meas fun c hc ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf_bd c hc) 2)
  have hnorm_le : ‖∫ c in S, f c ∂μ‖ ≤ ∫ c in S, ‖f c‖ ∂μ := norm_integral_le_integral_norm _
  -- Standard real Cauchy-Schwarz on `μ.restrict S`: `(∫ g)^2 ≤ (μ S).toReal * ∫ g^2`.
  have hcs : (∫ c in S, ‖f c‖ ∂μ) ^ 2 ≤ (μ S).toReal * ∫ c in S, ‖f c‖ ^ 2 ∂μ := by
    have hquad : ∀ r : ℝ, 0 ≤ ((μ S).toReal) * r ^ 2 + (-2 * ∫ c in S, ‖f c‖ ∂μ) * r +
        ∫ c in S, ‖f c‖ ^ 2 ∂μ := by
      intro r
      have h0 : 0 ≤ ∫ c in S, (r - ‖f c‖) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun c ↦ (r - ‖f c‖) ^ 2) = fun c ↦ r ^ 2 + (-2 * r) * ‖f c‖ + ‖f c‖ ^ 2 := by
        ext c; ring
      have i1 : IntegrableOn (fun _ : α ↦ r ^ 2) S μ := integrableOn_const (hs := hS_fin)
      have i2 : IntegrableOn (fun c ↦ (-2 * r) * ‖f c‖) S μ := hf_int.norm.const_mul _
      rw [hexp] at h0
      have hadd1 : ∫ c in S, (r ^ 2 + (-2 * r) * ‖f c‖ + ‖f c‖ ^ 2) ∂μ =
          (∫ c in S, (r ^ 2 + (-2 * r) * ‖f c‖) ∂μ) + (∫ c in S, ‖f c‖ ^ 2 ∂μ) :=
        integral_add (i1.add i2) hf_sq_int
      have hadd2 : ∫ c in S, (r ^ 2 + (-2 * r) * ‖f c‖) ∂μ =
          (∫ _c in S, r ^ 2 ∂μ) + (∫ c in S, (-2 * r) * ‖f c‖ ∂μ) :=
        integral_add i1 i2
      rw [hadd1, hadd2, setIntegral_const, smul_eq_mul, Measure.real, integral_const_mul] at h0
      linarith
    have hd := discrim_le_zero (a := (μ S).toReal) (b := -2 * ∫ c in S, ‖f c‖ ∂μ)
      (c := ∫ c in S, ‖f c‖ ^ 2 ∂μ) (by intro r; simpa [sq] using hquad r)
    unfold discrim at hd
    nlinarith
  have hsq_le : ‖∫ c in S, f c ∂μ‖ ^ 2 ≤ (μ S).toReal * ∫ c in S, ‖f c‖ ^ 2 ∂μ :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  calc ENNReal.ofReal (‖∫ c in S, f c ∂μ‖ ^ 2)
      ≤ ENNReal.ofReal ((μ S).toReal * ∫ c in S, ‖f c‖ ^ 2 ∂μ) :=
        ENNReal.ofReal_le_ofReal hsq_le
    _ = ENNReal.ofReal (μ S).toReal * ENNReal.ofReal (∫ c in S, ‖f c‖ ^ 2 ∂μ) :=
        ENNReal.ofReal_mul ENNReal.toReal_nonneg
    _ = μ S * ∫⁻ c in S, ENNReal.ofReal (‖f c‖ ^ 2) ∂μ := by
        rw [ENNReal.ofReal_toReal hS_fin,
          ofReal_integral_eq_lintegral_ofReal hf_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]

/-- Box volume in `E 2`: `volume {c : E 2 | ∀ i, |c i| ≤ B} = ENNReal.ofReal ((2 * B) ^ 2)`. -/
private lemma volume_box_E2 {B : ℝ} (hB : 0 ≤ B) :
    (volume : Measure (E 2)) {c : E 2 | ∀ i : Fin 2, |c i| ≤ B} = ENNReal.ofReal ((2 * B) ^ 2) := by
  let e : E 2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp : MeasurePreserving e (volume : Measure (E 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hset : {c : E 2 | ∀ i : Fin 2, |c i| ≤ B} = e ⁻¹' (Icc (-B) B ×ˢ Icc (-B) B) := by
    ext c
    simp only [mem_preimage, mem_prod, mem_Icc, e, MeasurableEquiv.trans_apply,
      MeasurableEquiv.finTwoArrow_apply, Fin.forall_fin_two, abs_le]
    rfl
  rw [hset, hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- The `m`-th dyadic bin in `v = τ + ⟨c, ζ⟩` inside `[-2b, 2b]^2`:
`m = 0` is `|v| < 2`; `m ≥ 1` is `2^m ≤ |v| < 2^(m+1)`. -/
private def vBin (b : ℝ) (m : ℕ) (τ : ℝ) (ζ : E 2) : Set (E 2) :=
  if m = 0 then {c : E 2 | (∀ i : Fin 2, |c i| ≤ 2 * b) ∧ |τ + inner ℝ c ζ| < 2}
  else {c : E 2 | (∀ i : Fin 2, |c i| ≤ 2 * b) ∧
    (2 : ℝ) ^ m ≤ |τ + inner ℝ c ζ| ∧ |τ + inner ℝ c ζ| < (2 : ℝ) ^ (m + 1)}

/-- The `m`-th bin piece `I_m(Q, B₀, τ, ζ)` of `deltaHat`. -/
private def deltaPiece {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) (a : ℝ) (m : ℕ)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) (τ : ℝ) (ζ : E 2) : ℂ :=
  ∫ c in vBin bad.b m τ ζ,
    multD a (τ + inner ℝ c ζ) *
      gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ

private lemma measurableSet_vBin (b : ℝ) (m : ℕ) (τ : ℝ) (ζ : E 2) :
    MeasurableSet (vBin b m τ ζ) := by
  have hbox : MeasurableSet {c : E 2 | ∀ i : Fin 2, |c i| ≤ 2 * b} := by
    have hEq : {c : E 2 | ∀ i : Fin 2, |c i| ≤ 2 * b} =
        ⋂ i : Fin 2, {c : E 2 | |c i| ≤ 2 * b} := by ext c; simp
    rw [hEq]
    refine MeasurableSet.iInter fun i ↦ ?_
    exact isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i))
      continuous_const |>.measurableSet
  have hv_cont : Continuous fun c : E 2 ↦ |τ + inner ℝ c ζ| :=
    continuous_abs.comp (continuous_const.add (Continuous.inner continuous_id continuous_const))
  unfold vBin; split_ifs
  · exact hbox.inter (isOpen_lt hv_cont continuous_const).measurableSet
  · exact hbox.inter ((isClosed_le continuous_const hv_cont).measurableSet.inter
      (isOpen_lt hv_cont continuous_const).measurableSet)

/-- `deltaHat` decomposes as a finite sum of `deltaPiece` over `m < M_max(τ, ζ)`. -/
private lemma deltaHat_eq_sum_pieces {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    (a : ℝ) (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) (τ : ℝ) (ζ : E 2) :
    ∃ M : ℕ, (∀ m ≥ M, deltaPiece bad a m Q B₀ τ ζ = 0) ∧
      deltaHat bad a Q B₀ τ ζ = ∑ m ∈ Finset.range M, deltaPiece bad a m Q B₀ τ ζ := by
  -- For `c ∈ [-2b, 2b]^2`, `|τ + ⟨c, ζ⟩| ≤ |τ| + 4 * b * ‖ζ‖`.
  set Bv : ℝ := |τ| + 4 * bad.b * ‖ζ‖ + 2
  obtain ⟨M, hM⟩ := exists_nat_gt Bv
  have h2M : Bv < (2 : ℝ) ^ M := hM.trans_le (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)
  have hbound_v : ∀ c : E 2, (∀ i : Fin 2, |c i| ≤ 2 * bad.b) →
      |τ + inner ℝ c ζ| < (2 : ℝ) ^ M := by
    intro c hc
    have hc_norm : ‖c‖ ≤ 4 * bad.b := by
      have hsq : ‖c‖ ^ 2 = (c 0) ^ 2 + (c 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0 : (c 0) ^ 2 ≤ (2 * bad.b) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
      have h1 : (c 1) ^ 2 ≤ (2 * bad.b) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
      nlinarith [norm_nonneg c, bad.hb]
    have hin : |inner ℝ c ζ| ≤ 4 * bad.b * ‖ζ‖ :=
      (abs_real_inner_le_norm c ζ).trans (mul_le_mul_of_nonneg_right hc_norm (norm_nonneg ζ))
    have htri : |τ + inner ℝ c ζ| ≤ |τ| + |inner ℝ c ζ| := abs_add_le _ _
    linarith [h2M]
  -- Every `m ≥ max M 1` has empty `vBin`.
  set M' := max M 1
  have hempty : ∀ m ≥ M', vBin bad.b m τ ζ = ∅ := by
    intro m hm
    have hm_ne : m ≠ 0 := by omega
    have h2m_ge : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (le_of_max_le_left hm)
    ext c
    simp only [vBin, if_neg hm_ne, mem_empty_iff_false, iff_false]
    rintro ⟨hc, hge, _⟩
    linarith [hbound_v c hc]
  refine ⟨M', fun m hm ↦ by unfold deltaPiece; rw [hempty m hm, setIntegral_empty], ?_⟩
  -- Support of integrand is inside `boxC := {c | ∀ i, |c i| ≤ 2 * b}`.
  let boxC : Set (E 2) := {c : E 2 | ∀ i : Fin 2, |c i| ≤ 2 * bad.b}
  have hbox_meas : MeasurableSet boxC := by
    have hEq : boxC = ⋂ i : Fin 2, {c : E 2 | |c i| ≤ 2 * bad.b} := by ext c; simp [boxC]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i))
        continuous_const |>.measurableSet
  have hsupp_box : ∀ c ∉ boxC,
      multD a (τ + inner ℝ c ζ) *
        gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ = 0 := by
    intro c hc
    have hnot : packMat Q c B₀ ∉ box 3 2 bad.b := by
      intro hin; exact hc (packMat_mem_box_bounds bad.hb hin).1
    rw [gFourier_eq_zero_of_not_mem_box bad hnot, mul_zero]
  have hEq_box : deltaHat bad a Q B₀ τ ζ =
      ∫ c in boxC, multD a (τ + inner ℝ c ζ) *
        gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ := by
    unfold deltaHat
    rw [← integral_indicator hbox_meas]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    by_cases hc : c ∈ boxC
    · rw [indicator_of_mem hc]
    · rw [indicator_of_notMem hc]; dsimp only; exact hsupp_box c hc
  have hpart : boxC = ⋃ m ∈ Finset.range M', vBin bad.b m τ ζ := by
    ext c
    simp only [mem_iUnion, Finset.mem_range]
    constructor
    · intro hc
      by_cases hlt2 : |τ + inner ℝ c ζ| < 2
      · refine ⟨0, by omega, ?_⟩
        simp only [vBin, ite_true]
        exact ⟨hc, hlt2⟩
      · push Not at hlt2
        have hexp : ∃ k : ℕ, |τ + inner ℝ c ζ| < (2 : ℝ) ^ (k + 1) :=
          ⟨M, (hbound_v c hc).trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ M))⟩
        set k := Nat.find hexp with hk_def
        have hk_lt : |τ + inner ℝ c ζ| < (2 : ℝ) ^ (k + 1) := Nat.find_spec hexp
        have hk_ne : k ≠ 0 := by
          intro hz; rw [hz, zero_add, pow_one] at hk_lt; linarith
        have hk_ge : (2 : ℝ) ^ k ≤ |τ + inner ℝ c ζ| := by
          have hprev := Nat.find_min hexp (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) zero_lt_one)
          push Not at hprev
          have h1 : k - 1 + 1 = k := by omega
          rw [← hk_def, h1] at hprev
          exact hprev
        have hk_M : k < M' := by
          by_contra hge; push Not at hge
          have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (le_of_max_le_left hge)
          linarith [hbound_v c hc]
        refine ⟨k, hk_M, ?_⟩
        simp only [vBin, if_neg hk_ne]
        exact ⟨hc, hk_ge, hk_lt⟩
    · rintro ⟨m, _, hm⟩
      unfold vBin at hm; split_ifs at hm <;> exact hm.1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M') : Set ℕ) (fun m ↦ vBin bad.b m τ ζ) := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro c h1 h2
    unfold vBin at h1 h2
    split_ifs at h1 h2 with hm1 hm2
    · exact hne (hm1.trans hm2.symm)
    · have h2m2 : (2 : ℝ) ≤ (2 : ℝ) ^ m₂ := by
        have hm2_pos : 1 ≤ m₂ := Nat.pos_of_ne_zero hm2
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm2_pos
      linarith [h1.2, h2.2.1]
    · have h2m1 : (2 : ℝ) ≤ (2 : ℝ) ^ m₁ := by
        have hm1_pos : 1 ≤ m₁ := Nat.pos_of_ne_zero hm1
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm1_pos
      linarith [h2.2, h1.2.1]
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ := pow_le_pow_right₀ (by norm_num) hlt
        linarith [h1.2.2, h2.2.1]
      · have hle : (2 : ℝ) ^ (m₂ + 1) ≤ (2 : ℝ) ^ m₁ := pow_le_pow_right₀ (by norm_num) hgt
        linarith [h2.2.2, h1.2.1]
  have hint_piece : ∀ m ∈ Finset.range M', IntegrableOn
      (fun c : E 2 ↦ multD a (τ + inner ℝ c ζ) *
        gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ)
      (vBin bad.b m τ ζ) volume := by
    intro m _
    have hfin_bin : (volume : Measure (E 2)) (vBin bad.b m τ ζ) ≠ ⊤ := by
      have hsub : vBin bad.b m τ ζ ⊆ boxC := by
        intro c hc; unfold vBin at hc; split_ifs at hc <;> exact hc.1
      exact ne_top_of_le_ne_top (by rw [volume_box_E2 (by linarith [bad.hb])]; exact ENNReal.ofReal_ne_top)
        (measure_mono hsub)
    -- Bound integrand by `2 * Cmass` (actually `|multD| ≤ 2` when `a > 0`; even for any `a`, continuous on compact `boxC`!).
    have hD_bd : ∃ MD : ℝ, ∀ c ∈ boxC, ‖multD a (τ + inner ℝ c ζ)‖ ≤ MD := by
      have hKbox : IsCompact boxC := by
        have hEq : boxC = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) '' (Set.pi Set.univ fun _ : Fin 2 ↦ Icc (-(2 * bad.b)) (2 * bad.b)) := by
          ext c; simp only [boxC, mem_image, mem_univ_pi, mem_Icc, ← abs_le]
          constructor
          · intro hc; exact ⟨c.ofLp, hc, rfl⟩
          · rintro ⟨v, hv, rfl⟩; exact hv
        rw [hEq]
        exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
      have hcD : Continuous fun c : E 2 ↦ ‖multD a (τ + inner ℝ c ζ)‖ :=
        continuous_norm.comp ((continuous_multD a).comp
          (continuous_const.add (Continuous.inner continuous_id continuous_const)))
      obtain ⟨MD, hMD⟩ := hKbox.exists_bound_of_continuousOn hcD.continuousOn
      exact ⟨MD, fun c hc ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMD c hc⟩
    obtain ⟨MD, hMD⟩ := hD_bd
    have hmeas_f : Measurable fun c : E 2 ↦ multD a (τ + inner ℝ c ζ) *
        gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ := by
      have h1 : Measurable fun c : E 2 ↦ multD a (τ + inner ℝ c ζ) :=
        ((continuous_multD a).comp (continuous_const.add (Continuous.inner continuous_id continuous_const))).measurable
      have h2 : Measurable fun c : E 2 ↦
          ((packMat Q c B₀, (τ + inner ℝ c ζ) • wVec Q), ζ) :=
        (((continuous_packMat.comp ((continuous_const (y := Q)).prodMk continuous_id |>.prodMk (continuous_const (y := B₀)))).prodMk
          (((continuous_const (y := τ)).add (Continuous.inner continuous_id (continuous_const (y := ζ)))).smul
            (continuous_const (y := wVec Q)))).prodMk
            (continuous_const (y := ζ))).measurable
      exact h1.mul ((measurable_gFourier bad).comp h2)
    refine (integrableOn_const (C := max 0 MD * bad.Cmass) (hs := hfin_bin)).mono'
      hmeas_f.aestronglyMeasurable (ae_restrict_of_forall_mem (measurableSet_vBin bad.b m τ ζ) fun c hc ↦ ?_)
    have hcb : c ∈ boxC := by unfold vBin at hc; split_ifs at hc <;> exact hc.1
    rw [norm_mul]
    exact mul_le_mul ((hMD c hcb).trans (le_max_right _ _)) (norm_gFourier_le bad _ _ _)
      (norm_nonneg _) (le_max_left _ _)
  rw [hEq_box, hpart]
  exact MeasureTheory.integral_biUnion_finset (Finset.range M')
    (fun m _ ↦ measurableSet_vBin bad.b m τ ζ) hdisj hint_piece

set_option maxHeartbeats 800000 in
/-- Per-bin `F_low` bound (`m ≥ 1`, `‖ζ‖ < 2^m = 1/R`):
`∫⁻ Q, ∫⁻ B₀, ∫⁻ τ, ∫⁻ ζ in {‖ζ‖ < 2^m}, ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖^2) ≤ C * (min 2 (a * 2^(m+1)))^2 * (2⁻¹ ^ m)^(s - 3)`. -/
private lemma energy_piece_low {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s < 4) {K : Set (Z 3 2)}
    (bad : RectBadFamily s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ m : ℕ, 1 ≤ m →
      ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
        ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
          ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3 ≤
        ENNReal.ofReal (C * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * ((2 : ℝ)⁻¹ ^ m) ^ (s - 3)) := by
  obtain ⟨Cf, hCf, hfrost⟩ := fourier_frost_bound hs0 hs4 bad
  obtain ⟨Cp, hCp, hpol⟩ := polar_wVec_annulus_le
  set VboxM : ℝ := (2 * bad.b) ^ 6
  set C : ℝ := (4 * bad.b) ^ 2 * Cp * Cf * VboxM
  have hC_pos : 0 < C := by have := bad.hb; positivity
  refine ⟨C, hC_pos, fun a ha m hm ↦ ?_⟩
  set R : ℝ := (2 : ℝ)⁻¹ ^ m
  have hR : 0 < R := by positivity
  have hR1 : R ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hRinv : 1 / R = (2 : ℝ) ^ m := by dsimp [R]; rw [one_div, inv_pow, inv_inv]
  have h2Rinv : 2 / R = (2 : ℝ) ^ (m + 1) := by
    dsimp [R]; rw [div_eq_mul_inv, inv_pow, inv_inv, pow_succ, mul_comm]
  have hm_ne : m ≠ 0 := by omega
  -- Step 1: Apply Cauchy-Schwarz in `c ∈ vBin bad.b m τ ζ ⊆ [-2b, 2b]^2` pointwise.
  have hpw : ∀ Q B₀ τ ζ,
      ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ≤
      ENNReal.ofReal ((4 * bad.b) ^ 2) *
        ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
        ∫⁻ c in vBin bad.b m τ ζ,
          ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume := by
    intro Q B₀ τ ζ
    have hvol_le : (volume : Measure (E 2)) (vBin bad.b m τ ζ) ≤ ENNReal.ofReal ((4 * bad.b) ^ 2) := by
      have hsub : vBin bad.b m τ ζ ⊆ {c : E 2 | ∀ i : Fin 2, |c i| ≤ 2 * bad.b} := by
        intro c hc; unfold vBin at hc; rw [if_neg hm_ne] at hc; exact hc.1
      calc (volume : Measure (E 2)) (vBin bad.b m τ ζ)
          ≤ (volume : Measure (E 2)) {c : E 2 | ∀ i : Fin 2, |c i| ≤ 2 * bad.b} := measure_mono hsub
        _ = ENNReal.ofReal ((2 * (2 * bad.b)) ^ 2) := volume_box_E2 (by linarith [bad.hb])
        _ = ENNReal.ofReal ((4 * bad.b) ^ 2) := by congr 1; ring
    have hvol_fin : (volume : Measure (E 2)) (vBin bad.b m τ ζ) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_le
    have hmeas_f : Measurable fun c : E 2 ↦ multD a (τ + inner ℝ c ζ) *
        gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ := by
      have h1 : Measurable fun c : E 2 ↦ multD a (τ + inner ℝ c ζ) :=
        ((continuous_multD a).comp (continuous_const.add (Continuous.inner continuous_id continuous_const))).measurable
      have h2 : Measurable fun c : E 2 ↦
          ((packMat Q c B₀, (τ + inner ℝ c ζ) • wVec Q), ζ) :=
        (((continuous_packMat.comp ((continuous_const (y := Q)).prodMk continuous_id |>.prodMk (continuous_const (y := B₀)))).prodMk
          (((continuous_const (y := τ)).add (Continuous.inner continuous_id (continuous_const (y := ζ)))).smul
            (continuous_const (y := wVec Q)))).prodMk
            (continuous_const (y := ζ))).measurable
      exact h1.mul ((measurable_gFourier bad).comp h2)
    have hbd_f : ∀ c ∈ vBin bad.b m τ ζ,
        ‖multD a (τ + inner ℝ c ζ) * gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ≤
          2 * bad.Cmass := by
      intro c _
      rw [norm_mul]
      exact mul_le_mul ((translation_multiplier_bound ha _).trans (min_le_left _ _))
        (norm_gFourier_le bad _ _ _) (norm_nonneg _) (by norm_num)
    have hcs := norm_setIntegral_sq_le_volume_mul (measurableSet_vBin bad.b m τ ζ) hvol_fin
      hmeas_f (by have := bad.hCmass; positivity) hbd_f
    refine hcs.trans ?_
    calc (volume : Measure (E 2)) (vBin bad.b m τ ζ) *
          ∫⁻ c in vBin bad.b m τ ζ,
            ENNReal.ofReal (‖multD a (τ + inner ℝ c ζ) *
              gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume
        ≤ ENNReal.ofReal ((4 * bad.b) ^ 2) *
          ∫⁻ c in vBin bad.b m τ ζ,
            ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
            ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume := by
          refine mul_le_mul hvol_le (setLIntegral_mono' (measurableSet_vBin bad.b m τ ζ) fun c hc ↦ ?_)
            bot_le bot_le
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [norm_mul, mul_pow]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hv_lt : |τ + inner ℝ c ζ| < (2 : ℝ) ^ (m + 1) := by
            unfold vBin at hc; rw [if_neg hm_ne] at hc; exact hc.2.2
          have hD : ‖multD a (τ + inner ℝ c ζ)‖ ≤ min 2 (a * (2 : ℝ) ^ (m + 1)) :=
            (translation_multiplier_bound ha _).trans
              (min_le_min_left 2 (mul_le_mul_of_nonneg_left hv_lt.le ha.le))
          exact pow_le_pow_left₀ (norm_nonneg _) hD 2
      _ = ENNReal.ofReal ((4 * bad.b) ^ 2) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
          ∫⁻ c in vBin bad.b m τ ζ,
            ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
  -- Step 2: Integrate over `(Q, B₀, τ, ζ)` and swap `τ` with `c` (shift `v = τ + ⟨c, ζ⟩`), then apply `packMat` + `polar_wVec_annulus_le` + `fourier_frost_bound`.
  let G : Matrix.orthogonalGroup (Fin 3) ℝ → Mat 2 2 → E 2 → ℝ → E 2 → ℝ≥0∞ :=
    fun Q B₀ c v ζ ↦
      ({v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}).indicator
        (fun v ↦ ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) (v • wVec Q) ζ‖ ^ 2)) v
  have hmeas_G : Measurable fun p : (((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × E 2) × ℝ) × E 2 ↦
      G p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 := by
    have hset : MeasurableSet {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R} :=
      (isClosed_le continuous_const continuous_abs).measurableSet.inter
        (isOpen_lt continuous_abs continuous_const).measurableSet
    have hg : Measurable fun p : (((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × E 2) × ℝ) × E 2 ↦
        ENNReal.ofReal (‖gFourier bad.σ (packMat p.1.1.1.1 p.1.1.2 p.1.1.1.2) (p.1.2 • wVec p.1.1.1.1) p.2‖ ^ 2) := by
      have harg : Measurable fun p : (((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × E 2) × ℝ) × E 2 ↦
          ((packMat p.1.1.1.1 p.1.1.2 p.1.1.1.2, p.1.2 • wVec p.1.1.1.1), p.2) :=
        ((continuous_packMat.comp (((continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))))).prodMk
          ((continuous_snd.comp continuous_fst).smul
            (continuous_wVec.comp (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))))).prodMk
            continuous_snd |>.measurable
      exact ENNReal.measurable_ofReal.comp (((measurable_gFourier bad).comp harg).norm.pow_const 2)
    have hpre : MeasurableSet {p : (((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × E 2) × ℝ) × E 2 |
        p.1.2 ∈ {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}} :=
      hset.preimage (measurable_snd.comp measurable_fst)
    have hEq : (fun p : (((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × E 2) × ℝ) × E 2 ↦
        G p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) =
        {p | p.1.2 ∈ {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}}.indicator
          (fun p ↦ ENNReal.ofReal (‖gFourier bad.σ (packMat p.1.1.1.1 p.1.1.2 p.1.1.1.2) (p.1.2 • wVec p.1.1.1.1) p.2‖ ^ 2)) := by
      ext p; dsimp [G]
      by_cases h : 1 / R ≤ |p.1.2| ∧ |p.1.2| < 2 / R
      · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p | 1 / R ≤ |p.1.2| ∧ |p.1.2| < 2 / R} from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ {p | 1 / R ≤ |p.1.2| ∧ |p.1.2| < 2 / R} from h)]
    rw [hEq]
    exact hg.indicator hpre
  have hinner_shift : ∀ Q B₀,
      ∫⁻ τ : ℝ, ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
        ∫⁻ c in vBin bad.b m τ ζ,
          ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume ∂volume ∂volume ≤
      ∫⁻ c : E 2, ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R},
        ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / R),
          ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) (v • wVec Q) ζ‖ ^ 2) ∂volume ∂volume ∂volume := by
    intro Q B₀
    have h1 : ∀ τ ζ,
        ∫⁻ c in vBin bad.b m τ ζ,
          ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume ≤
        ∫⁻ c : E 2, G Q B₀ c (τ + inner ℝ c ζ) ζ ∂volume := by
      intro τ ζ
      rw [← lintegral_indicator (measurableSet_vBin bad.b m τ ζ)]
      refine lintegral_mono fun c ↦ ?_
      by_cases hc : c ∈ vBin bad.b m τ ζ
      · rw [indicator_of_mem hc]
        unfold vBin at hc; rw [if_neg hm_ne] at hc
        have hv : τ + inner ℝ c ζ ∈ {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R} := by
          rw [hRinv, h2Rinv]; exact hc.2
        dsimp [G]; rw [indicator_of_mem hv]
      · rw [indicator_of_notMem hc]; exact bot_le
    -- Swap `τ`, `ζ`, `c` using Tonelli and shift `τ ↦ τ + ⟨c, ζ⟩`.
    have hm_shift : Measurable fun p : (ℝ × E 2) × E 2 ↦ G Q B₀ p.2 (p.1.1 + inner ℝ p.2 p.1.2) p.1.2 :=
      hmeas_G.comp (((((measurable_const.prodMk measurable_const).prodMk measurable_snd).prodMk
        ((measurable_fst.comp measurable_fst).add
          (Continuous.inner continuous_snd (continuous_snd.comp continuous_fst)).measurable)).prodMk
        (measurable_snd.comp measurable_fst)))
    calc ∫⁻ τ : ℝ, ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
          ∫⁻ c in vBin bad.b m τ ζ,
            ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume ∂volume ∂volume
        ≤ ∫⁻ τ : ℝ, ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
            ∫⁻ c : E 2, G Q B₀ c (τ + inner ℝ c ζ) ζ ∂volume ∂volume ∂volume :=
          lintegral_mono fun τ ↦ setLIntegral_mono' measurableSet_closedBall fun ζ _ ↦ h1 τ ζ
      _ = ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
            ∫⁻ τ : ℝ, ∫⁻ c : E 2, G Q B₀ c (τ + inner ℝ c ζ) ζ ∂volume ∂volume ∂volume := by
          rw [lintegral_lintegral_swap]
          exact hm_shift.lintegral_prod_right'.aemeasurable
      _ = ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
            ∫⁻ c : E 2, ∫⁻ τ : ℝ, G Q B₀ c (τ + inner ℝ c ζ) ζ ∂volume ∂volume ∂volume := by
          refine setLIntegral_congr_fun measurableSet_closedBall fun ζ _ ↦ ?_
          rw [lintegral_lintegral_swap]
          exact (hm_shift.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
      _ = ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
            ∫⁻ c : E 2, ∫⁻ v : ℝ, G Q B₀ c v ζ ∂volume ∂volume ∂volume := by
          refine setLIntegral_congr_fun measurableSet_closedBall fun ζ _ ↦ lintegral_congr fun c ↦ ?_
          exact lintegral_add_right_eq_self (fun v ↦ G Q B₀ c v ζ) (inner ℝ c ζ)
      _ = ∫⁻ c : E 2, ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
            ∫⁻ v : ℝ, G Q B₀ c v ζ ∂volume ∂volume ∂volume := by
          rw [lintegral_lintegral_swap]
          have hm_cζv : Measurable fun p : (E 2 × E 2) × ℝ ↦ G Q B₀ p.1.2 p.2 p.1.1 :=
            hmeas_G.comp (((((measurable_const.prodMk measurable_const).prodMk
              (measurable_snd.comp measurable_fst)).prodMk measurable_snd).prodMk
              (measurable_fst.comp measurable_fst)))
          exact hm_cζv.lintegral_prod_right'.aemeasurable
      _ = ∫⁻ c : E 2, ∫⁻ v : ℝ, ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
            G Q B₀ c v ζ ∂volume ∂volume ∂volume := by
          refine lintegral_congr fun c ↦ ?_
          rw [lintegral_lintegral_swap]
          exact (hmeas_G.comp (((((measurable_const.prodMk measurable_const).prodMk
            measurable_const).prodMk measurable_snd).prodMk measurable_fst))).aemeasurable
      _ ≤ ∫⁻ c : E 2, ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R},
            ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / R),
              ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) (v • wVec Q) ζ‖ ^ 2) ∂volume ∂volume ∂volume := by
          refine lintegral_mono fun c ↦ ?_
          have hmeas_v : MeasurableSet {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R} :=
            (isClosed_le continuous_const continuous_abs).measurableSet.inter
              (isOpen_lt continuous_abs continuous_const).measurableSet
          rw [← lintegral_indicator hmeas_v]
          refine lintegral_mono fun v ↦ ?_
          by_cases hv : v ∈ {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}
          · rw [indicator_of_mem hv]
            have hball_sub : Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m) ⊆ Metric.closedBall (0 : E 2) (2 / R) := by
              apply Metric.closedBall_subset_closedBall
              rw [h2Rinv, pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
            calc ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m), G Q B₀ c v ζ ∂volume
                = ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
                    ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) (v • wVec Q) ζ‖ ^ 2) ∂volume :=
                  setLIntegral_congr_fun measurableSet_closedBall fun ζ _ ↦ by dsimp [G]; rw [indicator_of_mem hv]
              _ ≤ ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / R),
                    ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) (v • wVec Q) ζ‖ ^ 2) ∂volume :=
                  lintegral_mono_set hball_sub
          · rw [indicator_of_notMem hv]
            have hz : ∀ ζ, G Q B₀ c v ζ = 0 := fun ζ ↦ by dsimp [G]; rw [indicator_of_notMem hv]
            simp_rw [hz, lintegral_zero]; exact bot_le
  -- Now integrate over `Q`, `B₀`, replace `(c, B₀) ↦ A` via `measurePreserving_packMat`, apply `hpol` + `hfrost`.
  let F_A : Mat 3 2 → E 3 → ℝ≥0∞ := fun A η ↦
    ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / R), ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume
  have hmeas_FA : Measurable fun p : Mat 3 2 × E 3 ↦ F_A p.1 p.2 := by
    have hm : Measurable fun q : (Mat 3 2 × E 3) × E 2 ↦
        ENNReal.ofReal (‖gFourier bad.σ q.1.1 q.1.2 q.2‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp ((measurable_gFourier bad).norm.pow_const 2)
    exact hm.lintegral_prod_right'
  have hmain_int :
      ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ c : E 2,
        ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}, F_A (packMat Q c B₀) (v • wVec Q) ∂volume ∂volume ∂volume ∂haarO 3 ≤
      ENNReal.ofReal (Cp * Cf * VboxM * R ^ (s - 3)) := by
    rw [lintegral_packMat_swap_QA {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R} F_A hmeas_FA]
    have hA_bound : ∀ A : Mat 3 2,
        ∫⁻ Q, ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}, F_A A (v • wVec Q) ∂volume ∂haarO 3 ≤
        (box 3 2 bad.b).indicator (fun _ ↦ ENNReal.ofReal (Cp * Cf * R ^ (s - 3))) A := by
      intro A
      by_cases hA : A ∈ box 3 2 bad.b
      · rw [indicator_of_mem hA]
        calc ∫⁻ Q, ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}, F_A A (v • wVec Q) ∂volume ∂haarO 3
            ≤ ENNReal.ofReal (Cp * R ^ 2) *
                ∫⁻ η in Metric.closedBall (0 : E 3) (2 / R), F_A A η ∂volume :=
              hpol R hR (F_A A) (hmeas_FA.comp (measurable_const.prodMk measurable_id))
          _ ≤ ENNReal.ofReal (Cp * R ^ 2) * ENNReal.ofReal (Cf * R ^ (s - 5)) :=
              mul_le_mul_right (hfrost A R hR hR1) _
          _ = ENNReal.ofReal (Cp * Cf * R ^ (s - 3)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hRpow : R ^ 2 * R ^ (s - 5) = R ^ (s - 3) := by
                rw [show R ^ 2 = R ^ (2 : ℝ) from (Real.rpow_two R).symm, ← Real.rpow_add hR]
                congr 1; ring
              calc (Cp * R ^ 2) * (Cf * R ^ (s - 5)) = Cp * Cf * (R ^ 2 * R ^ (s - 5)) := by ring
                _ = Cp * Cf * R ^ (s - 3) := by rw [hRpow]
      · rw [indicator_of_notMem hA]
        have hz : ∀ η, F_A A η = 0 := fun η ↦ by
          dsimp [F_A]
          have : ∀ ζ, gFourier bad.σ A η ζ = 0 := fun ζ ↦ gFourier_eq_zero_of_not_mem_box bad hA η ζ
          simp [this]
        simp_rw [hz, lintegral_zero]; exact bot_le
    have hvol_box32 : (volume : Measure (Mat 3 2)) (box 3 2 bad.b) = ENNReal.ofReal VboxM := by
      simpa [VboxM] using volume_box_mat 3 2 bad.hb.le
    have hmeas_box32 : MeasurableSet (box 3 2 bad.b) := by
      have hEq : box 3 2 bad.b = ⋂ (i : Fin 2) (j : Fin 3), {A : Mat 3 2 | |A i j| ≤ bad.b} := by
        ext A; simp [box]
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        isClosed_le (continuous_abs.comp ((continuous_apply j).comp (continuous_apply i)))
          continuous_const |>.measurableSet
    calc ∫⁻ A : Mat 3 2, ∫⁻ Q,
          ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}, F_A A (v • wVec Q) ∂volume ∂haarO 3 ∂volume
        ≤ ∫⁻ A : Mat 3 2, (box 3 2 bad.b).indicator (fun _ ↦ ENNReal.ofReal (Cp * Cf * R ^ (s - 3))) A ∂volume :=
          lintegral_mono hA_bound
      _ = ENNReal.ofReal (Cp * Cf * R ^ (s - 3)) * (volume : Measure (Mat 3 2)) (box 3 2 bad.b) := by
          rw [lintegral_indicator hmeas_box32, setLIntegral_const]
      _ = ENNReal.ofReal (Cp * Cf * VboxM * R ^ (s - 3)) := by
          rw [hvol_box32, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
        ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
          ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3
      ≤ ENNReal.ofReal ((4 * bad.b) ^ 2) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
          ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ c : E 2,
            ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}, F_A (packMat Q c B₀) (v • wVec Q)
              ∂volume ∂volume ∂volume ∂haarO 3 := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        refine lintegral_mono fun Q ↦ ?_
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        refine lintegral_mono fun B₀ ↦ ?_
        calc ∫⁻ τ : ℝ, ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
              ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume
            ≤ ∫⁻ τ : ℝ, ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
                ENNReal.ofReal ((4 * bad.b) ^ 2) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
                ∫⁻ c in vBin bad.b m τ ζ,
                  ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2)
                    ∂volume ∂volume ∂volume :=
              lintegral_mono fun τ ↦ setLIntegral_mono' measurableSet_closedBall fun ζ _ ↦ hpw Q B₀ τ ζ
          _ = ENNReal.ofReal ((4 * bad.b) ^ 2) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
                ∫⁻ τ : ℝ, ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
                  ∫⁻ c in vBin bad.b m τ ζ,
                    ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2)
                      ∂volume ∂volume ∂volume := by
              simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          _ ≤ ENNReal.ofReal ((4 * bad.b) ^ 2) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
                ∫⁻ c : E 2, ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}, F_A (packMat Q c B₀) (v • wVec Q) ∂volume ∂volume :=
              mul_le_mul_right (hinner_shift Q B₀) _
    _ ≤ ENNReal.ofReal ((4 * bad.b) ^ 2) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
          ENNReal.ofReal (Cp * Cf * VboxM * R ^ (s - 3)) :=
        mul_le_mul_right hmain_int _
    _ = ENNReal.ofReal (C * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * R ^ (s - 3)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [C]; ring

/-- Bounded low-frequency bin `m = 0`, `‖ζ‖ ≤ 1`: `O((min 2 (2 * a))^2)`. -/
private lemma energy_piece_zero_low {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a →
      ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
        ∫⁻ ζ in Metric.closedBall (0 : E 2) 1,
          ENNReal.ofReal (‖deltaPiece bad a 0 Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3 ≤
        ENNReal.ofReal (C * (min 2 (2 * a)) ^ 2) := by
  haveI : IsProbabilityMeasure (haarO 3) := isProbabilityMeasure_haarO 3
  -- On `‖ζ‖ ≤ 1` and `c ∈ [-2b, 2b]^2` and `|τ + ⟨c, ζ⟩| < 2`, we have `|τ| ≤ 2 + 4b`,
  -- and `B₀ ∈ box 2 2 (2b)` else `gFourier = 0`.
  set Vbox2 : ℝ := (4 * bad.b) ^ 4
  set Tmax : ℝ := 2 + 4 * bad.b
  set Vball2 : ℝ := ((volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1)).toReal
  have hVball2_pos : 0 < Vball2 := by
    refine ENNReal.toReal_pos ?_ (measure_closedBall_lt_top.ne)
    exact (Metric.measure_ball_pos volume (0 : E 2) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall) |>.ne'
  set C : ℝ := ((4 * bad.b) ^ 2 * bad.Cmass) ^ 2 * Vbox2 * (2 * Tmax) * Vball2
  have hC_pos : 0 < C := by have := bad.hb; have := bad.hCmass; positivity
  refine ⟨C, hC_pos, fun a ha ↦ ?_⟩
  have hpw : ∀ Q B₀ τ ζ, ζ ∈ Metric.closedBall (0 : E 2) 1 →
      ENNReal.ofReal (‖deltaPiece bad a 0 Q B₀ τ ζ‖ ^ 2) ≤
      (box 2 2 (2 * bad.b)).indicator (fun _ ↦
        (Icc (-Tmax) Tmax).indicator (fun _ ↦
          ENNReal.ofReal (((4 * bad.b) ^ 2 * bad.Cmass) ^ 2 * (min 2 (2 * a)) ^ 2)) τ) B₀ := by
    intro Q B₀ τ ζ hζ
    by_cases hB : B₀ ∈ box 2 2 (2 * bad.b)
    · rw [indicator_of_mem hB]
      by_cases hτ : τ ∈ Icc (-Tmax) Tmax
      · rw [indicator_of_mem hτ]
        have hvol_le : (volume : Measure (E 2)) (vBin bad.b 0 τ ζ) ≤ ENNReal.ofReal ((4 * bad.b) ^ 2) := by
          have hsub : vBin bad.b 0 τ ζ ⊆ {c : E 2 | ∀ i : Fin 2, |c i| ≤ 2 * bad.b} :=
            fun c hc ↦ by unfold vBin at hc; simp only [ite_true] at hc; exact hc.1
          calc (volume : Measure (E 2)) (vBin bad.b 0 τ ζ)
              ≤ (volume : Measure (E 2)) {c : E 2 | ∀ i : Fin 2, |c i| ≤ 2 * bad.b} := measure_mono hsub
            _ = ENNReal.ofReal ((2 * (2 * bad.b)) ^ 2) := volume_box_E2 (by linarith [bad.hb])
            _ = ENNReal.ofReal ((4 * bad.b) ^ 2) := by congr 1; ring
        have hnorm : ‖deltaPiece bad a 0 Q B₀ τ ζ‖ ≤ (4 * bad.b) ^ 2 * bad.Cmass * min 2 (2 * a) := by
          unfold deltaPiece
          have hle := norm_setIntegral_le_of_norm_le_const (C := min 2 (2 * a) * bad.Cmass)
            (hs := (lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top))
            (f := fun c ↦ multD a (τ + inner ℝ c ζ) *
              gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ)
            (fun c hc ↦ by
              unfold vBin at hc; simp only [ite_true] at hc
              rw [norm_mul]
              exact mul_le_mul ((translation_multiplier_bound ha _).trans
                (min_le_min_left 2 (mul_le_mul_of_nonneg_left hc.2.le ha.le |>.trans_eq (mul_comm _ _))))
                (norm_gFourier_le bad _ _ _) (norm_nonneg _) (by positivity))
          have hvol_real : ((volume : Measure (E 2)) (vBin bad.b 0 τ ζ)).toReal ≤ (4 * bad.b) ^ 2 := by
            rw [← ENNReal.toReal_ofReal (sq_nonneg (4 * bad.b))]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
          have hmul : (min 2 (2 * a) * bad.Cmass) * ((volume : Measure (E 2)) (vBin bad.b 0 τ ζ)).toReal ≤
              (4 * bad.b) ^ 2 * bad.Cmass * min 2 (2 * a) := by
            have := mul_le_mul_of_nonneg_left hvol_real (show 0 ≤ min 2 (2 * a) * bad.Cmass by
              have := bad.hCmass; positivity)
            linarith
          exact hle.trans (by simpa [Measure.real, mul_comm] using hmul)
        apply ENNReal.ofReal_le_ofReal
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        linarith [show ((4 * bad.b) ^ 2 * bad.Cmass * min 2 (2 * a)) ^ 2 =
          ((4 * bad.b) ^ 2 * bad.Cmass) ^ 2 * (min 2 (2 * a)) ^ 2 by ring]
      · rw [indicator_of_notMem hτ]
        have hemp : vBin bad.b 0 τ ζ = ∅ := by
          ext c; simp only [vBin, ite_true, mem_empty_iff_false, iff_false]
          rintro ⟨hc, hlt⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hζ
          have hc_norm : ‖c‖ ≤ 4 * bad.b := by
            have hsq : ‖c‖ ^ 2 = (c 0) ^ 2 + (c 1) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
            have h0 : (c 0) ^ 2 ≤ (2 * bad.b) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
            have h1 : (c 1) ^ 2 ≤ (2 * bad.b) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
            nlinarith [norm_nonneg c, bad.hb]
          have hin : |inner ℝ c ζ| ≤ 4 * bad.b := by
            calc |inner ℝ c ζ| ≤ ‖c‖ * ‖ζ‖ := abs_real_inner_le_norm c ζ
              _ ≤ 4 * bad.b * 1 := mul_le_mul hc_norm hζ (norm_nonneg _) (by linarith [bad.hb])
              _ = 4 * bad.b := mul_one _
          have hτ_abs : |τ| ≤ Tmax := by
            have htri : |τ| ≤ |τ + inner ℝ c ζ| + |inner ℝ c ζ| := by
              have : τ = (τ + inner ℝ c ζ) - inner ℝ c ζ := by ring
              conv_lhs => rw [this]
              exact abs_sub _ _
            dsimp [Tmax]; linarith
          exact hτ (abs_le.mp hτ_abs)
        unfold deltaPiece; rw [hemp, setIntegral_empty, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hB]
      have hz : deltaPiece bad a 0 Q B₀ τ ζ = 0 := by
        unfold deltaPiece
        refine setIntegral_eq_zero_of_forall_eq_zero fun c _ ↦ ?_
        have hnot : packMat Q c B₀ ∉ box 3 2 bad.b := fun hin ↦
          hB (packMat_mem_box_bounds bad.hb hin).2
        rw [gFourier_eq_zero_of_not_mem_box bad hnot, mul_zero]
      rw [hz, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  have hvol_box22 : (volume : Measure (Mat 2 2)) (box 2 2 (2 * bad.b)) = ENNReal.ofReal Vbox2 := by
    have h := volume_box_mat 2 2 (show 0 ≤ 2 * bad.b by linarith [bad.hb])
    simpa [Vbox2, show 2 * (2 * bad.b) = 4 * bad.b by ring] using h
  have hmeas_box22 : MeasurableSet (box 2 2 (2 * bad.b)) := by
    have hEq : box 2 2 (2 * bad.b) = ⋂ (i : Fin 2) (j : Fin 2), {B₀ : Mat 2 2 | |B₀ i j| ≤ 2 * bad.b} := by
      ext B₀; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      isClosed_le (continuous_abs.comp ((continuous_apply j).comp (continuous_apply i)))
        continuous_const |>.measurableSet
  calc ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
        ∫⁻ ζ in Metric.closedBall (0 : E 2) 1,
          ENNReal.ofReal (‖deltaPiece bad a 0 Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3
      ≤ ∫⁻ _Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
          ∫⁻ _ζ in Metric.closedBall (0 : E 2) 1,
            (box 2 2 (2 * bad.b)).indicator (fun _ ↦
              (Icc (-Tmax) Tmax).indicator (fun _ ↦
                ENNReal.ofReal (((4 * bad.b) ^ 2 * bad.Cmass) ^ 2 * (min 2 (2 * a)) ^ 2)) τ) B₀
            ∂volume ∂volume ∂volume ∂haarO 3 :=
        lintegral_mono fun Q ↦ lintegral_mono fun B₀ ↦ lintegral_mono fun τ ↦
          setLIntegral_mono' measurableSet_closedBall fun ζ hζ ↦ hpw Q B₀ τ ζ hζ
    _ = ENNReal.ofReal (C * (min 2 (2 * a)) ^ 2) := by
        simp_rw [setLIntegral_const]
        have hconst : ∀ B₀ τ,
            (box 2 2 (2 * bad.b)).indicator (fun _ ↦
              (Icc (-Tmax) Tmax).indicator (fun _ ↦
                ENNReal.ofReal (((4 * bad.b) ^ 2 * bad.Cmass) ^ 2 * (min 2 (2 * a)) ^ 2)) τ) B₀ *
              (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) =
            (box 2 2 (2 * bad.b)).indicator (fun _ ↦
              (Icc (-Tmax) Tmax).indicator (fun _ ↦
                ENNReal.ofReal (((4 * bad.b) ^ 2 * bad.Cmass) ^ 2 * (min 2 (2 * a)) ^ 2) *
                  (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1)) τ) B₀ := by
          intro B₀ τ
          by_cases hB : B₀ ∈ box 2 2 (2 * bad.b)
          · by_cases hτ : τ ∈ Icc (-Tmax) Tmax <;> simp [hB, hτ]
          · simp [hB]
        simp_rw [hconst]
        have hτ_int : ∀ B₀,
            ∫⁻ τ : ℝ, (box 2 2 (2 * bad.b)).indicator (fun _ ↦
              (Icc (-Tmax) Tmax).indicator (fun _ ↦
                ENNReal.ofReal (((4 * bad.b) ^ 2 * bad.Cmass) ^ 2 * (min 2 (2 * a)) ^ 2) *
                  (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1)) τ) B₀ ∂volume =
            (box 2 2 (2 * bad.b)).indicator (fun _ ↦
              ENNReal.ofReal (((4 * bad.b) ^ 2 * bad.Cmass) ^ 2 * (min 2 (2 * a)) ^ 2) *
                (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) *
                (volume : Measure ℝ) (Icc (-Tmax) Tmax)) B₀ := by
          intro B₀
          by_cases hB : B₀ ∈ box 2 2 (2 * bad.b)
          · simp_rw [indicator_of_mem hB, lintegral_indicator measurableSet_Icc, setLIntegral_const]
          · simp_rw [indicator_of_notMem hB, lintegral_zero]
        simp_rw [hτ_int, lintegral_indicator hmeas_box22, setLIntegral_const, lintegral_const,
          measure_univ, mul_one, hvol_box22, Real.volume_Icc,
          show (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) = ENNReal.ofReal Vball2 from
            (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm]
        have hTmax_nn : 0 ≤ Tmax - -Tmax := by dsimp [Tmax]; linarith [bad.hb]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [C]; ring

set_option maxHeartbeats 800000 in
/-- Per-bin `F_high` bound (`0 ≤ m ≤ k`, `2^k ≤ ‖ζ‖ < 2^(k+1)`):
`∫⁻ Q, ∫⁻ B₀, ∫⁻ τ, ∫⁻ ζ in {2^k ≤ ‖ζ‖ < 2^(k+1)}, ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖^2) ≤ C * (min 2 (a * 2^(m+1)))^2 * (2⁻¹ ^ k)^ε`. -/
private lemma energy_piece_high {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ k m : ℕ, m ≤ k →
      ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
        ∫⁻ ζ in {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)},
          ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3 ≤
        ENNReal.ofReal (C * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * ((2 : ℝ)⁻¹ ^ k) ^ bad.ε) := by
  obtain ⟨Cr, hCr, hrect⟩ := fourier_rect_bound bad
  obtain ⟨Cpr, hCpr, hproj⟩ := fourier_proj_bound bad
  obtain ⟨Cp, hCp, hpol⟩ := polar_wVec_annulus_le
  haveI : IsProbabilityMeasure (haarO 3) := isProbabilityMeasure_haarO 3
  set VboxM : ℝ := (2 * bad.b) ^ 6
  set C : ℝ := 32 * bad.b * VboxM * (Cp * Cr + 4 * Cpr)
  have hC_pos : 0 < C := by have := bad.hb; positivity
  refine ⟨C, hC_pos, fun a ha k m hmk ↦ ?_⟩
  set r : ℝ := (2 : ℝ)⁻¹ ^ k
  set R : ℝ := (2 : ℝ)⁻¹ ^ m
  have hr : 0 < r := by positivity
  have hR : 0 < R := by positivity
  have hrR : r ≤ R := pow_le_pow_of_le_one (by positivity) (by norm_num) hmk
  have hR1 : R ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hr1 : r ≤ 1 := hrR.trans hR1
  have hrinv : 1 / r = (2 : ℝ) ^ k := by dsimp [r]; rw [one_div, inv_pow, inv_inv]
  have h2rinv : 2 / r = (2 : ℝ) ^ (k + 1) := by
    dsimp [r]; rw [div_eq_mul_inv, inv_pow, inv_inv, pow_succ, mul_comm]
  have hRinv : 1 / R = (2 : ℝ) ^ m := by dsimp [R]; rw [one_div, inv_pow, inv_inv]
  have h2Rinv : 2 / R = (2 : ℝ) ^ (m + 1) := by
    dsimp [R]; rw [div_eq_mul_inv, inv_pow, inv_inv, pow_succ, mul_comm]
  let Ak : Set (E 2) := {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}
  have hmeas_Ak : MeasurableSet Ak :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  -- Key step: `volume (vBin bad.b m τ ζ) ≤ ofReal (32 * b * r / R)` for `ζ ∈ Ak`!
  have hstrip : ∀ τ ζ, ζ ∈ Ak →
      (volume : Measure (E 2)) (vBin bad.b m τ ζ) ≤ ENNReal.ofReal (32 * bad.b * r / R) := by
    intro τ ζ hζ
    have hsub : vBin bad.b m τ ζ ⊆
        {c : E 2 | (∀ i : Fin 2, |c i| ≤ 2 * bad.b) ∧ |τ + inner ℝ c ζ| ≤ 2 / R} := by
      intro c hc
      unfold vBin at hc; split_ifs at hc with hm0
      · subst hm0
        have h2R : (2 : ℝ) / R = 2 := by dsimp [R]; simp
        rw [h2R]; exact ⟨hc.1, hc.2.le⟩
      · rw [h2Rinv]; exact ⟨hc.1, hc.2.2.le⟩
    have hζ_ge : 1 / r ≤ ‖ζ‖ := by rw [hrinv]; exact hζ.1
    calc (volume : Measure (E 2)) (vBin bad.b m τ ζ)
        ≤ (volume : Measure (E 2)) {c : E 2 | (∀ i : Fin 2, |c i| ≤ 2 * bad.b) ∧ |τ + inner ℝ c ζ| ≤ 2 / R} :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal (16 * (2 * bad.b) * r / R) :=
          frequency_strip_volume_le (by linarith [bad.hb]) hr hR τ hζ_ge
      _ = ENNReal.ofReal (32 * bad.b * r / R) := by congr 1; ring
  -- Pointwise Cauchy-Schwarz in `c ∈ vBin bad.b m τ ζ` for `ζ ∈ Ak`.
  have hpw : ∀ Q B₀ τ ζ, ζ ∈ Ak →
      ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ≤
      ENNReal.ofReal (32 * bad.b * r / R) *
        ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
        ∫⁻ c in vBin bad.b m τ ζ,
          ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume := by
    intro Q B₀ τ ζ hζ
    have hvol_le := hstrip τ ζ hζ
    have hvol_fin : (volume : Measure (E 2)) (vBin bad.b m τ ζ) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_le
    have hmeas_f : Measurable fun c : E 2 ↦ multD a (τ + inner ℝ c ζ) *
        gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ := by
      have h1 : Measurable fun c : E 2 ↦ multD a (τ + inner ℝ c ζ) :=
        ((continuous_multD a).comp (continuous_const.add (Continuous.inner continuous_id continuous_const))).measurable
      have h2 : Measurable fun c : E 2 ↦
          ((packMat Q c B₀, (τ + inner ℝ c ζ) • wVec Q), ζ) :=
        (((continuous_packMat.comp ((continuous_const (y := Q)).prodMk continuous_id |>.prodMk (continuous_const (y := B₀)))).prodMk
          (((continuous_const (y := τ)).add (Continuous.inner continuous_id (continuous_const (y := ζ)))).smul
            (continuous_const (y := wVec Q)))).prodMk
            (continuous_const (y := ζ))).measurable
      exact h1.mul ((measurable_gFourier bad).comp h2)
    have hbd_f : ∀ c ∈ vBin bad.b m τ ζ,
        ‖multD a (τ + inner ℝ c ζ) * gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ≤
          2 * bad.Cmass := by
      intro c _; rw [norm_mul]
      exact mul_le_mul ((translation_multiplier_bound ha _).trans (min_le_left _ _))
        (norm_gFourier_le bad _ _ _) (norm_nonneg _) (by norm_num)
    refine (norm_setIntegral_sq_le_volume_mul (measurableSet_vBin bad.b m τ ζ) hvol_fin
      hmeas_f (by have := bad.hCmass; positivity) hbd_f).trans ?_
    calc (volume : Measure (E 2)) (vBin bad.b m τ ζ) *
          ∫⁻ c in vBin bad.b m τ ζ,
            ENNReal.ofReal (‖multD a (τ + inner ℝ c ζ) *
              gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume
        ≤ ENNReal.ofReal (32 * bad.b * r / R) *
          ∫⁻ c in vBin bad.b m τ ζ,
            ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
            ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume := by
          refine mul_le_mul hvol_le (setLIntegral_mono' (measurableSet_vBin bad.b m τ ζ) fun c hc ↦ ?_)
            bot_le bot_le
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [norm_mul, mul_pow]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hv_lt : |τ + inner ℝ c ζ| < (2 : ℝ) ^ (m + 1) := by
            unfold vBin at hc; split_ifs at hc with hm0
            · subst hm0; simpa using hc.2
            · exact hc.2.2
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((translation_multiplier_bound ha _).trans
              (min_le_min_left 2 (mul_le_mul_of_nonneg_left hv_lt.le ha.le))) 2
      _ = ENNReal.ofReal (32 * bad.b * r / R) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
          ∫⁻ c in vBin bad.b m τ ζ,
            ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
  -- Define `vSet := {v : ℝ | if m = 0 then |v| < 2 else 1/R ≤ |v| ∧ |v| < 2/R}`.
  let vSet : Set ℝ := if m = 0 then {v : ℝ | |v| < 2} else {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}
  have hmeas_vSet : MeasurableSet vSet := by
    unfold vSet; split_ifs
    · exact (isOpen_lt continuous_abs continuous_const).measurableSet
    · exact (isClosed_le continuous_const continuous_abs).measurableSet.inter
        (isOpen_lt continuous_abs continuous_const).measurableSet
  -- Same `τ`-shift + Tonelli + `packMat` reduction as in `energy_piece_low`.
  let F_A : Mat 3 2 → E 3 → ℝ≥0∞ := fun A η ↦
    ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / r), ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume
  have hmeas_FA : Measurable fun p : Mat 3 2 × E 3 ↦ F_A p.1 p.2 :=
    (ENNReal.measurable_ofReal.comp ((measurable_gFourier bad).norm.pow_const 2)).lintegral_prod_right'
  have hshift : ∀ Q B₀,
      ∫⁻ τ : ℝ, ∫⁻ ζ in Ak, ∫⁻ c in vBin bad.b m τ ζ,
        ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume ∂volume ∂volume ≤
      ∫⁻ c : E 2, ∫⁻ v in vSet, F_A (packMat Q c B₀) (v • wVec Q) ∂volume ∂volume := by
    intro Q B₀
    let G : E 2 → ℝ → E 2 → ℝ≥0∞ := fun c v ζ ↦
      vSet.indicator (fun v ↦ ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) (v • wVec Q) ζ‖ ^ 2)) v
    have hmeas_G : Measurable fun p : (E 2 × ℝ) × E 2 ↦ G p.1.1 p.1.2 p.2 := by
      have hg : Measurable fun p : (E 2 × ℝ) × E 2 ↦
          ENNReal.ofReal (‖gFourier bad.σ (packMat Q p.1.1 B₀) (p.1.2 • wVec Q) p.2‖ ^ 2) := by
        have harg : Measurable fun p : (E 2 × ℝ) × E 2 ↦
            ((packMat Q p.1.1 B₀, p.1.2 • wVec Q), p.2) :=
          ((continuous_packMat.comp ((continuous_const.prodMk (continuous_fst.comp continuous_fst)).prodMk
            continuous_const)).prodMk
            ((continuous_snd.comp continuous_fst).smul continuous_const)).prodMk continuous_snd |>.measurable
        exact ENNReal.measurable_ofReal.comp (((measurable_gFourier bad).comp harg).norm.pow_const 2)
      have hpre : MeasurableSet {p : (E 2 × ℝ) × E 2 | p.1.2 ∈ vSet} :=
        hmeas_vSet.preimage (measurable_snd.comp measurable_fst)
      have hEq : (fun p : (E 2 × ℝ) × E 2 ↦ G p.1.1 p.1.2 p.2) =
          {p : (E 2 × ℝ) × E 2 | p.1.2 ∈ vSet}.indicator
            (fun p ↦ ENNReal.ofReal (‖gFourier bad.σ (packMat Q p.1.1 B₀) (p.1.2 • wVec Q) p.2‖ ^ 2)) := by
        ext p; dsimp [G]
        by_cases h : p.1.2 ∈ vSet <;> simp [h]
      rw [hEq]; exact hg.indicator hpre
    have hm_shift : Measurable fun p : (ℝ × E 2) × E 2 ↦ G p.2 (p.1.1 + inner ℝ p.2 p.1.2) p.1.2 :=
      hmeas_G.comp ((measurable_snd.prodMk ((measurable_fst.comp measurable_fst).add
        (Continuous.inner continuous_snd (continuous_snd.comp continuous_fst)).measurable)).prodMk
        (measurable_snd.comp measurable_fst))
    calc ∫⁻ τ : ℝ, ∫⁻ ζ in Ak, ∫⁻ c in vBin bad.b m τ ζ,
          ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2) ∂volume ∂volume ∂volume
        ≤ ∫⁻ τ : ℝ, ∫⁻ ζ in Ak, ∫⁻ c : E 2, G c (τ + inner ℝ c ζ) ζ ∂volume ∂volume ∂volume := by
          refine lintegral_mono fun τ ↦ setLIntegral_mono' hmeas_Ak fun ζ _ ↦ ?_
          rw [← lintegral_indicator (measurableSet_vBin bad.b m τ ζ)]
          refine lintegral_mono fun c ↦ ?_
          by_cases hc : c ∈ vBin bad.b m τ ζ
          · rw [indicator_of_mem hc]
            have hv : τ + inner ℝ c ζ ∈ vSet := by
              unfold vBin at hc; unfold vSet; split_ifs at hc ⊢
              · exact hc.2
              · rw [hRinv, h2Rinv]; exact hc.2
            dsimp [G]; rw [indicator_of_mem hv]
          · rw [indicator_of_notMem hc]; exact bot_le
      _ = ∫⁻ c : E 2, ∫⁻ v : ℝ, ∫⁻ ζ in Ak, G c v ζ ∂volume ∂volume ∂volume :=
          lintegral_shift_Ak_eq Ak hmeas_Ak G hmeas_G
      _ ≤ ∫⁻ c : E 2, ∫⁻ v in vSet, F_A (packMat Q c B₀) (v • wVec Q) ∂volume ∂volume := by
          refine lintegral_mono fun c ↦ ?_
          rw [← lintegral_indicator hmeas_vSet]
          refine lintegral_mono fun v ↦ ?_
          by_cases hv : v ∈ vSet
          · rw [indicator_of_mem hv]
            have hAk_sub : Ak ⊆ Metric.closedBall (0 : E 2) (2 / r) := by
              intro ζ hζ
              rw [Metric.mem_closedBall, dist_zero_right, h2rinv]; exact hζ.2.le
            calc ∫⁻ ζ in Ak, G c v ζ ∂volume
                = ∫⁻ ζ in Ak, ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) (v • wVec Q) ζ‖ ^ 2) ∂volume :=
                  setLIntegral_congr_fun hmeas_Ak fun ζ _ ↦ by dsimp [G]; rw [indicator_of_mem hv]
              _ ≤ ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / r),
                    ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) (v • wVec Q) ζ‖ ^ 2) ∂volume :=
                  lintegral_mono_set hAk_sub
          · rw [indicator_of_notMem hv]
            have hz : ∀ ζ, G c v ζ = 0 := fun ζ ↦ by dsimp [G]; rw [indicator_of_notMem hv]
            simp_rw [hz, lintegral_zero]; exact bot_le
  -- Bound `∫⁻ Q, ∫⁻ B₀, ∫⁻ c, ∫⁻ v in vSet, F_A (packMat Q c B₀) (v • wVec Q)` in both cases `m = 0` and `m ≥ 1`.
  have hmain_int :
      ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ c : E 2,
        ∫⁻ v in vSet, F_A (packMat Q c B₀) (v • wVec Q) ∂volume ∂volume ∂volume ∂haarO 3 ≤
      ENNReal.ofReal (VboxM * (Cp * Cr + 4 * Cpr) * (R * r ^ (bad.ε - 1))) := by
    rw [lintegral_packMat_swap_QA vSet F_A hmeas_FA]
    have hA_bound : ∀ A : Mat 3 2,
        ∫⁻ Q, ∫⁻ v in vSet, F_A A (v • wVec Q) ∂volume ∂haarO 3 ≤
        (box 3 2 bad.b).indicator (fun _ ↦ ENNReal.ofReal ((Cp * Cr + 4 * Cpr) * (R * r ^ (bad.ε - 1)))) A := by
      intro A
      by_cases hA : A ∈ box 3 2 bad.b
      · rw [indicator_of_mem hA]
        by_cases hm0 : m = 0
        · -- `m = 0`: `R = 1`, `vSet = {|v| < 2}`, use `hproj` directly!
          have hR_eq1 : R = 1 := by dsimp [R]; rw [hm0, pow_zero]
          have hvSet_eq : vSet = {v : ℝ | |v| < 2} := by simp [vSet, hm0]
          rw [hvSet_eq, hR_eq1, one_mul]
          have hvol_v : (volume : Measure ℝ) {v : ℝ | |v| < 2} = ENNReal.ofReal 4 := by
            have hEq : {v : ℝ | |v| < 2} = Ioo (-2) 2 := by ext v; simp [abs_lt]
            rw [hEq, Real.volume_Ioo]; congr 1; norm_num
          calc ∫⁻ Q, ∫⁻ v in {v : ℝ | |v| < 2}, F_A A (v • wVec Q) ∂volume ∂haarO 3
              ≤ ∫⁻ _Q, ∫⁻ _v in {v : ℝ | |v| < 2}, ENNReal.ofReal (Cpr * r ^ (bad.ε - 1)) ∂volume ∂haarO 3 :=
                lintegral_mono fun Q ↦ setLIntegral_mono' (isOpen_lt continuous_abs continuous_const).measurableSet
                  fun v _ ↦ hproj A (v • wVec Q) r hr hr1
            _ = ENNReal.ofReal (4 * Cpr * r ^ (bad.ε - 1)) := by
                rw [setLIntegral_const, hvol_v, lintegral_const, measure_univ, mul_one,
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
            _ ≤ ENNReal.ofReal ((Cp * Cr + 4 * Cpr) * r ^ (bad.ε - 1)) := by
                apply ENNReal.ofReal_le_ofReal
                have hpos : 0 ≤ r ^ (bad.ε - 1) := by positivity
                nlinarith [mul_pos hCp hCr]
        · -- `m ≥ 1`: `vSet = {1/R ≤ |v| < 2/R}`, use `hpol` + `hrect`!
          have hvSet_eq : vSet = {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R} := by simp [vSet, hm0]
          rw [hvSet_eq]
          calc ∫⁻ Q, ∫⁻ v in {v : ℝ | 1 / R ≤ |v| ∧ |v| < 2 / R}, F_A A (v • wVec Q) ∂volume ∂haarO 3
              ≤ ENNReal.ofReal (Cp * R ^ 2) *
                  ∫⁻ η in Metric.closedBall (0 : E 3) (2 / R), F_A A η ∂volume :=
                hpol R hR (F_A A) (hmeas_FA.comp (measurable_const.prodMk measurable_id))
            _ ≤ ENNReal.ofReal (Cp * R ^ 2) * ENNReal.ofReal (Cr * r ^ (bad.ε - 1) * R⁻¹) :=
                mul_le_mul_right (hrect A r R hr hrR hR1) _
            _ = ENNReal.ofReal (Cp * Cr * (R * r ^ (bad.ε - 1))) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have hR2 : R ^ 2 * R⁻¹ = R := by field_simp [hR.ne']
                calc (Cp * R ^ 2) * (Cr * r ^ (bad.ε - 1) * R⁻¹)
                    = Cp * Cr * ((R ^ 2 * R⁻¹) * r ^ (bad.ε - 1)) := by ring
                  _ = Cp * Cr * (R * r ^ (bad.ε - 1)) := by rw [hR2]
            _ ≤ ENNReal.ofReal ((Cp * Cr + 4 * Cpr) * (R * r ^ (bad.ε - 1))) := by
                apply ENNReal.ofReal_le_ofReal
                have hpos : 0 ≤ R * r ^ (bad.ε - 1) := by positivity
                nlinarith
      · rw [indicator_of_notMem hA]
        have hz : ∀ η, F_A A η = 0 := fun η ↦ by
          dsimp [F_A]
          have : ∀ ζ, gFourier bad.σ A η ζ = 0 := fun ζ ↦ gFourier_eq_zero_of_not_mem_box bad hA η ζ
          simp [this]
        simp_rw [hz, lintegral_zero]; exact bot_le
    have hvol_box32 : (volume : Measure (Mat 3 2)) (box 3 2 bad.b) = ENNReal.ofReal VboxM := by
      simpa [VboxM] using volume_box_mat 3 2 bad.hb.le
    have hmeas_box32 : MeasurableSet (box 3 2 bad.b) := by
      have hEq : box 3 2 bad.b = ⋂ (i : Fin 2) (j : Fin 3), {A : Mat 3 2 | |A i j| ≤ bad.b} := by
        ext A; simp [box]
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        isClosed_le (continuous_abs.comp ((continuous_apply j).comp (continuous_apply i)))
          continuous_const |>.measurableSet
    calc ∫⁻ A : Mat 3 2, ∫⁻ Q, ∫⁻ v in vSet, F_A A (v • wVec Q) ∂volume ∂haarO 3 ∂volume
        ≤ ∫⁻ A : Mat 3 2, (box 3 2 bad.b).indicator
            (fun _ ↦ ENNReal.ofReal ((Cp * Cr + 4 * Cpr) * (R * r ^ (bad.ε - 1)))) A ∂volume :=
          lintegral_mono hA_bound
      _ = ENNReal.ofReal ((Cp * Cr + 4 * Cpr) * (R * r ^ (bad.ε - 1))) *
            (volume : Measure (Mat 3 2)) (box 3 2 bad.b) := by
          rw [lintegral_indicator hmeas_box32, setLIntegral_const]
      _ = ENNReal.ofReal (VboxM * (Cp * Cr + 4 * Cpr) * (R * r ^ (bad.ε - 1))) := by
          rw [hvol_box32, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ in Ak,
        ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3
      ≤ ENNReal.ofReal (32 * bad.b * r / R) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
          ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ c : E 2,
            ∫⁻ v in vSet, F_A (packMat Q c B₀) (v • wVec Q) ∂volume ∂volume ∂volume ∂haarO 3 := by
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        refine lintegral_mono fun Q ↦ ?_
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        refine lintegral_mono fun B₀ ↦ ?_
        calc ∫⁻ τ : ℝ, ∫⁻ ζ in Ak,
              ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume
            ≤ ∫⁻ τ : ℝ, ∫⁻ ζ in Ak,
                ENNReal.ofReal (32 * bad.b * r / R) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
                ∫⁻ c in vBin bad.b m τ ζ,
                  ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2)
                    ∂volume ∂volume ∂volume :=
              lintegral_mono fun τ ↦ setLIntegral_mono' hmeas_Ak fun ζ hζ ↦ hpw Q B₀ τ ζ hζ
          _ = ENNReal.ofReal (32 * bad.b * r / R) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
                ∫⁻ τ : ℝ, ∫⁻ ζ in Ak,
                  ∫⁻ c in vBin bad.b m τ ζ,
                    ENNReal.ofReal (‖gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ‖ ^ 2)
                      ∂volume ∂volume ∂volume := by
              simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          _ ≤ ENNReal.ofReal (32 * bad.b * r / R) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
                ∫⁻ c : E 2, ∫⁻ v in vSet, F_A (packMat Q c B₀) (v • wVec Q) ∂volume ∂volume :=
              mul_le_mul_right (hshift Q B₀) _
    _ ≤ ENNReal.ofReal (32 * bad.b * r / R) * ENNReal.ofReal ((min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2) *
          ENNReal.ofReal (VboxM * (Cp * Cr + 4 * Cpr) * (R * r ^ (bad.ε - 1))) :=
        mul_le_mul_right hmain_int _
    _ = ENNReal.ofReal (C * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * r ^ bad.ε) := by
        have hb0 : 0 < bad.b := bad.hb
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hcancel : (r / R) * (R * r ^ (bad.ε - 1)) = r ^ bad.ε := by
          have hr1p : r * r ^ (bad.ε - 1) = r ^ bad.ε := by
            calc r * r ^ (bad.ε - 1) = r ^ (1 : ℝ) * r ^ (bad.ε - 1) := by rw [Real.rpow_one]
              _ = r ^ ((1 : ℝ) + (bad.ε - 1)) := (Real.rpow_add hr 1 (bad.ε - 1)).symm
              _ = r ^ bad.ε := by congr 1; ring
          field_simp [hR.ne']
          exact hr1p
        calc (32 * bad.b * r / R) * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 *
              (VboxM * (Cp * Cr + 4 * Cpr) * (R * r ^ (bad.ε - 1)))
            = (32 * bad.b * VboxM * (Cp * Cr + 4 * Cpr)) * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 *
                ((r / R) * (R * r ^ (bad.ε - 1))) := by ring
          _ = C * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * r ^ bad.ε := by rw [hcancel]

set_option maxHeartbeats 1200000 in
/-- **Main Theorem of Step 3 (`L²` energy decay):**
For `3 < s < 4` and any `bad : RectBadFamily s K`, the total joint `L²` Fourier energy of
`deltaHat bad a` tends to `0` along `a = (2 : ℝ)⁻¹ ^ n` as `n → ∞`. -/
theorem deltaHat_L2_tendsto_zero {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4) {K : Set (Z 3 2)}
    (bad : RectBadFamily s K) :
    Tendsto (fun n : ℕ ↦
      ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
        ENNReal.ofReal (‖deltaHat bad ((2 : ℝ)⁻¹ ^ n) Q B₀ τ ζ‖ ^ 2)
        ∂volume ∂volume ∂volume ∂haarO 3) atTop (𝓝 0) := by
  obtain ⟨Clow, hClow, hlow⟩ := energy_piece_low (by linarith) hs4 bad
  obtain ⟨Cz, hCz, hzero⟩ := energy_piece_zero_low bad
  obtain ⟨Chigh, hChigh, hhigh⟩ := energy_piece_high bad
  -- Weights `α_m = ((2⁻¹)^m)^((s - 3)/2)` for the low-frequency Cauchy-Schwarz.
  set γ : ℝ := (s - 3) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  set q : ℝ := (2 : ℝ)⁻¹ ^ γ
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ_pos
  have hα_summ : Summable fun m : ℕ ↦ q ^ m := summable_geometric_of_lt_one hq_pos.le hq_lt1
  set Cα : ℝ := ∑' m : ℕ, q ^ m
  have hCα_pos : 0 < Cα := by
    have h0 : (0 : ℝ) < q ^ 0 := by simp
    exact h0.trans_le (hα_summ.le_tsum 0 (fun m _ ↦ pow_nonneg hq_pos.le m))
  -- Pointwise split of `‖deltaHat‖^2 ≤ 2 * low_sum + 2 * high_sum`!
  have hpw_split : ∀ (a : ℝ) (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) (τ : ℝ) (ζ : E 2),
      ENNReal.ofReal (‖deltaHat bad a Q B₀ τ ζ‖ ^ 2) ≤
      ENNReal.ofReal (2 * Cα) *
        ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
          (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ +
      ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
        (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
          ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ := by
    intro a Q B₀ τ ζ
    obtain ⟨M, hM0, hMsum⟩ := deltaHat_eq_sum_pieces bad a Q B₀ τ ζ
    let S_low : Finset ℕ := (Finset.range M).filter (fun m ↦ ‖ζ‖ ≤ (2 : ℝ) ^ m)
    let S_high : Finset ℕ := (Finset.range M).filter (fun m ↦ ¬ ‖ζ‖ ≤ (2 : ℝ) ^ m)
    have hsplit : deltaHat bad a Q B₀ τ ζ =
        (∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ) + (∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ) := by
      rw [hMsum, ← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun m ↦ ‖ζ‖ ≤ (2 : ℝ) ^ m)]
    have htri : ‖deltaHat bad a Q B₀ τ ζ‖ ^ 2 ≤
        2 * ‖∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 +
        2 * ‖∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 := by
      rw [hsplit]
      have h1 : ‖(∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ) +
          (∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ)‖ ≤
          ‖∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ‖ +
          ‖∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ‖ := norm_add_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ‖ -
        ‖∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ‖)]
    -- Weighted Cauchy-Schwarz on `S_low`: `(∑_{m ∈ S_low} ‖z_m‖)^2 ≤ (∑_{m ∈ S_low} q^m) * (∑_{m ∈ S_low} (q^m)⁻¹ ‖z_m‖^2)`.
    have hlow_cs : ‖∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 ≤
        Cα * ∑ m ∈ S_low, (q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 := by
      have h1 : ‖∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ‖ ≤
          ∑ m ∈ S_low, Real.sqrt (q ^ m) * (Real.sqrt ((q ^ m)⁻¹) * ‖deltaPiece bad a m Q B₀ τ ζ‖) := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← mul_assoc, ← Real.sqrt_mul (pow_nonneg hq_pos.le m),
          mul_inv_cancel₀ (pow_pos hq_pos m).ne', Real.sqrt_one, one_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_low
        (fun m ↦ Real.sqrt (q ^ m))
        (fun m ↦ Real.sqrt ((q ^ m)⁻¹) * ‖deltaPiece bad a m Q B₀ τ ζ‖)
      have hsq1 : (∑ m ∈ S_low, Real.sqrt (q ^ m) ^ 2) ≤ Cα := by
        have hEq : (∑ m ∈ S_low, Real.sqrt (q ^ m) ^ 2) = ∑ m ∈ S_low, q ^ m :=
          Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (pow_nonneg hq_pos.le m)
        rw [hEq]
        exact hα_summ.sum_le_tsum S_low (fun m _ ↦ pow_nonneg hq_pos.le m)
      have hsq2 : (∑ m ∈ S_low, (Real.sqrt ((q ^ m)⁻¹) * ‖deltaPiece bad a m Q B₀ τ ζ‖) ^ 2) =
          ∑ m ∈ S_low, (q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hq_pos.le m))]
      calc ‖∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2
          ≤ (∑ m ∈ S_low, Real.sqrt (q ^ m) * (Real.sqrt ((q ^ m)⁻¹) * ‖deltaPiece bad a m Q B₀ τ ζ‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ m ∈ S_low, Real.sqrt (q ^ m) ^ 2) *
              (∑ m ∈ S_low, (Real.sqrt ((q ^ m)⁻¹) * ‖deltaPiece bad a m Q B₀ τ ζ‖) ^ 2) := hcs
        _ ≤ Cα * ∑ m ∈ S_low, (q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 := by
            rw [hsq2]
            exact mul_le_mul_of_nonneg_right hsq1 (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hlow_enn : ENNReal.ofReal (2 * ‖∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ≤
        ENNReal.ofReal (2 * Cα) *
          ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
            (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ := by
      calc ENNReal.ofReal (2 * ‖∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)
          ≤ ENNReal.ofReal (2 * (Cα * ∑ m ∈ S_low, (q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (2 * Cα) *
              ∑ m ∈ S_low, ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) := by
            rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        _ ≤ ENNReal.ofReal (2 * Cα) *
              ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ := by
            refine mul_le_mul_right ?_ _
            have hEq : ∑ m ∈ S_low, ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) =
                ∑ m ∈ S_low, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                  (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hζm : ζ ∈ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m) := by
                rw [Metric.mem_closedBall, dist_zero_right]
                exact (Finset.mem_filter.mp hm).2
              rw [indicator_of_mem hζm]
            rw [hEq]
            exact ENNReal.sum_le_tsum S_low
    -- High-frequency part: if `‖ζ‖ < 1` then `S_high = ∅`; if `‖ζ‖ ≥ 1` pick unique `k` with `2^k ≤ ‖ζ‖ < 2^(k+1)`.
    have hhigh_enn : ENNReal.ofReal (2 * ‖∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ≤
        ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
          (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
            ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ := by
      by_cases hζ1 : ‖ζ‖ < 1
      · have hemp : S_high = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro m _
          push Not
          exact hζ1.le.trans (one_le_pow₀ (by norm_num))
        rw [hemp, Finset.sum_empty, norm_zero, zero_pow two_ne_zero, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
      · push Not at hζ1
        have hexp : ∃ k : ℕ, ‖ζ‖ < (2 : ℝ) ^ (k + 1) := by
          obtain ⟨k, hk⟩ := exists_nat_gt ‖ζ‖
          have hlt2 : k < 2 ^ (k + 1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
          exact ⟨k, hk.trans_le (by exact_mod_cast hlt2.le)⟩
        set k := Nat.find hexp with hk_def
        have hk_lt : ‖ζ‖ < (2 : ℝ) ^ (k + 1) := Nat.find_spec hexp
        have hk_ge : (2 : ℝ) ^ k ≤ ‖ζ‖ := by
          by_cases hk0 : k = 0
          · rw [hk0, pow_zero]; exact hζ1
          · have hprev := Nat.find_min hexp (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
            push Not at hprev
            have h1 : k - 1 + 1 = k := by omega
            rw [← hk_def, h1] at hprev
            exact hprev
        have hS_sub : S_high ⊆ Finset.range (k + 1) := by
          intro m hm
          rw [Finset.mem_range]
          have hgt : (2 : ℝ) ^ m < ‖ζ‖ := lt_of_not_ge (Finset.mem_filter.mp hm).2
          have hpow_lt : (2 : ℝ) ^ m < (2 : ℝ) ^ (k + 1) := hgt.trans hk_lt
          by_contra hge; push Not at hge
          have : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hge
          linarith
        have hcs_h : ‖∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 ≤
            ((k : ℝ) + 1) * ∑ m ∈ Finset.range (k + 1), ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 := by
          have h1 : ‖∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ‖ ≤
              ∑ m ∈ S_high, (1 : ℝ) * ‖deltaPiece bad a m Q B₀ τ ζ‖ := by
            simpa using norm_sum_le S_high (fun m ↦ deltaPiece bad a m Q B₀ τ ζ)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_high (fun _ ↦ (1 : ℝ))
            (fun m ↦ ‖deltaPiece bad a m Q B₀ τ ζ‖)
          have hcard : (S_high.card : ℝ) ≤ (k : ℝ) + 1 := by
            have := Finset.card_le_card hS_sub
            rw [Finset.card_range] at this
            exact_mod_cast this
          have hsum_le : ∑ m ∈ S_high, ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 ≤
              ∑ m ∈ Finset.range (k + 1), ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ ↦ sq_nonneg _)
          calc ‖∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2
              ≤ (∑ m ∈ S_high, (1 : ℝ) * ‖deltaPiece bad a m Q B₀ τ ζ‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ ≤ (∑ _m ∈ S_high, (1 : ℝ) ^ 2) * (∑ m ∈ S_high, ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) := hcs
            _ = (S_high.card : ℝ) * (∑ m ∈ S_high, ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) := by simp
            _ ≤ ((k : ℝ) + 1) * ∑ m ∈ Finset.range (k + 1), ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 :=
                mul_le_mul hcard hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        refine le_trans ?_ (ENNReal.le_tsum k)
        rw [indicator_of_mem (show ζ ∈ {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)} from ⟨hk_ge, hk_lt⟩)]
        calc ENNReal.ofReal (2 * ‖∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)
            ≤ ENNReal.ofReal (2 * (((k : ℝ) + 1) *
                ∑ m ∈ Finset.range (k + 1), ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) := by
              rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    calc ENNReal.ofReal (‖deltaHat bad a Q B₀ τ ζ‖ ^ 2)
        ≤ ENNReal.ofReal (2 * ‖∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2 +
            2 * ‖∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) := ENNReal.ofReal_le_ofReal htri
      _ = ENNReal.ofReal (2 * ‖∑ m ∈ S_low, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) +
          ENNReal.ofReal (2 * ‖∑ m ∈ S_high, deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ ≤ _ := add_le_add hlow_enn hhigh_enn
  -- Now integrate `hpw_split` over `(Q, B₀, τ, ζ)` to get an explicit real upper bound `U_low n + U_high n → 0`!
  let termLow : ℕ → ℕ → ℝ := fun n m ↦
    if m = 0 then (2 * Cα) * Cz * (min 2 (2 * (2 : ℝ)⁻¹ ^ n)) ^ 2
    else (2 * Cα) * Clow * (min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) ^ 2 * q ^ m
  let termHigh : ℕ → ℕ → ℝ := fun n k ↦
    2 * ((k : ℝ) + 1) * Chigh * ((2 : ℝ)⁻¹ ^ k) ^ bad.ε *
      ∑ m ∈ Finset.range (k + 1), (min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) ^ 2
  -- First show `termLow n` and `termHigh n` are dominated by summable sequences and tend to `0`.
  let domLow : ℕ → ℝ := fun m ↦ (2 * Cα) * (Cz + Clow) * 4 * q ^ m
  have hdomLow_summ : Summable domLow := hα_summ.mul_left _
  have htermLow_le : ∀ n m, 0 ≤ termLow n m ∧ termLow n m ≤ domLow m := by
    intro n m
    dsimp [termLow, domLow]
    split_ifs with hm0
    · subst hm0; simp only [pow_zero, mul_one]
      have hmin : (min 2 (2 * (2 : ℝ)⁻¹ ^ n)) ^ 2 ≤ 4 := by
        have h1 : min 2 (2 * (2 : ℝ)⁻¹ ^ n) ≤ 2 := min_le_left _ _
        have h0 : 0 ≤ min 2 (2 * (2 : ℝ)⁻¹ ^ n) := le_min (by norm_num) (by positivity)
        nlinarith
      refine ⟨by positivity, ?_⟩
      have h1 : 0 ≤ 2 * Cα * Cz := by positivity
      have h2 : 0 ≤ 2 * Cα * Clow * 4 := by positivity
      nlinarith
    · have hmin : (min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) ^ 2 ≤ 4 := by
        have h1 : min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1)) ≤ 2 := min_le_left _ _
        have h0 : 0 ≤ min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1)) := le_min (by norm_num) (by positivity)
        nlinarith
      refine ⟨by positivity, ?_⟩
      have hqm : 0 ≤ q ^ m := pow_nonneg hq_pos.le m
      have h1 : 2 * Cα * Clow * (min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) ^ 2 ≤ 2 * Cα * (Cz + Clow) * 4 := by
        nlinarith [mul_pos hCα_pos hCz, mul_pos hCα_pos hClow]
      exact mul_le_mul_of_nonneg_right h1 hqm
  have htermLow_tendsto : ∀ m, Tendsto (fun n ↦ termLow n m) atTop (𝓝 0) := by
    intro m
    have h2n : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    dsimp [termLow]
    split_ifs with hm0
    · have hmin : Tendsto (fun n : ℕ ↦ min 2 (2 * (2 : ℝ)⁻¹ ^ n)) atTop (𝓝 0) := by
        have hmul : Tendsto (fun n : ℕ ↦ 2 * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
          simpa using h2n.const_mul 2
        simpa [min_eq_right (by norm_num : (0 : ℝ) ≤ 2)] using
          (tendsto_const_nhds (x := (2 : ℝ))).min hmul
      simpa using (hmin.pow 2).const_mul (2 * Cα * Cz)
    · have hmin : Tendsto (fun n : ℕ ↦ min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) atTop (𝓝 0) := by
        have hmul : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
          simpa using h2n.mul_const ((2 : ℝ) ^ (m + 1))
        simpa [min_eq_right (by norm_num : (0 : ℝ) ≤ 2)] using
          (tendsto_const_nhds (x := (2 : ℝ))).min hmul
      simpa using ((hmin.pow 2).const_mul (2 * Cα * Clow)).mul_const (q ^ m)
  have hlow_zero : Tendsto (fun n ↦ ∑' m : ℕ, termLow n m) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence hdomLow_summ htermLow_tendsto
      (Filter.Eventually.of_forall fun n m ↦ by
        rw [Real.norm_of_nonneg (htermLow_le n m).1]; exact (htermLow_le n m).2)
    simpa using h
  -- High-frequency domination: `domHigh k = 8 * Chigh * (k + 1)^2 * ((2⁻¹)^ε)^k`.
  set rε : ℝ := (2 : ℝ)⁻¹ ^ bad.ε
  have hrε_pos : 0 < rε := by positivity
  have hrε_lt1 : rε < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) bad.hε_pos
  let domHigh : ℕ → ℝ := fun k ↦ 8 * Chigh * ((k : ℝ) + 1) ^ 2 * rε ^ k
  have hdomHigh_summ : Summable domHigh := by
    have hpoly : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * rε ^ k := by
      -- Compare `((k + 1)^2)` with `C * (1/√rε)^k` so the ratio is `√rε < 1`.
      set ρ : ℝ := Real.sqrt rε
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hrε_pos
      have hρ_lt1 : ρ < 1 := by
        rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hrε_lt1
      have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * ρ ^ k) atTop (𝓝 0) := by
        have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := ρ) hρ_pos.le hρ_lt1
        have h2 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * ρ ^ (k + 1)) atTop (𝓝 0) :=
          h1.comp (tendsto_add_atTop_nat 1)
        have h3 : Tendsto (fun k : ℕ ↦ ρ⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 2 * ρ ^ (k + 1))) atTop (𝓝 0) := by
          simpa using h2.const_mul ρ⁻¹
        refine h3.congr fun k ↦ ?_
        have hp : ρ ^ (k + 1) = ρ * ρ ^ k := pow_succ' ρ k
        rw [Nat.cast_add, Nat.cast_one, hp]
        field_simp [hρ_pos.ne']
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
      have hbd : ∀ k : ℕ, N ≤ k → ‖((k : ℝ) + 1) ^ 2 * rε ^ k‖ ≤ ρ ^ k := by
        intro k hk
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : ((k : ℝ) + 1) ^ 2 * ρ ^ k < 1 := by
          have := hN k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          exact this
        have hrε_eq : rε ^ k = ρ ^ k * ρ ^ k := by
          rw [← mul_pow, Real.mul_self_sqrt hrε_pos.le]
        rw [hrε_eq, ← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) h1.le
      exact Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hρ_pos.le hρ_lt1)
        (Filter.eventually_atTop.mpr ⟨N, hbd⟩)
    have hEq : domHigh = fun k : ℕ ↦ (8 * Chigh) * (((k : ℝ) + 1) ^ 2 * rε ^ k) := by
      ext k; dsimp [domHigh]; ring
    rw [hEq]
    exact hpoly.mul_left _
  have htermHigh_le : ∀ n k, 0 ≤ termHigh n k ∧ termHigh n k ≤ domHigh k := by
    intro n k
    dsimp [termHigh, domHigh]
    have hpow_eq : ((2 : ℝ)⁻¹ ^ k) ^ bad.ε = rε ^ k := by
      dsimp [rε]
      rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) k, ← Real.rpow_mul (by positivity),
        mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hpow_eq]
    have hsum_le : ∑ m ∈ Finset.range (k + 1), (min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) ^ 2 ≤
        4 * ((k : ℝ) + 1) := by
      calc ∑ m ∈ Finset.range (k + 1), (min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) ^ 2
          ≤ ∑ _m ∈ Finset.range (k + 1), (4 : ℝ) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have h1 : min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1)) ≤ 2 := min_le_left _ _
            have h0 : 0 ≤ min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1)) := le_min (by norm_num) (by positivity)
            nlinarith
        _ = 4 * ((k : ℝ) + 1) := by simp [mul_comm]
    refine ⟨by positivity, ?_⟩
    calc 2 * ((k : ℝ) + 1) * Chigh * rε ^ k *
          ∑ m ∈ Finset.range (k + 1), (min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) ^ 2
        ≤ 2 * ((k : ℝ) + 1) * Chigh * rε ^ k * (4 * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 8 * Chigh * ((k : ℝ) + 1) ^ 2 * rε ^ k := by ring
  have htermHigh_tendsto : ∀ k, Tendsto (fun n ↦ termHigh n k) atTop (𝓝 0) := by
    intro k
    have h2n : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hsum_t : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k + 1),
        (min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) ^ 2) atTop (𝓝 0) := by
      have hterm_t : ∀ m : ℕ, Tendsto (fun n : ℕ ↦ (min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) ^ 2) atTop (𝓝 0) := by
        intro m
        have hmul : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
          simpa using h2n.mul_const ((2 : ℝ) ^ (m + 1))
        have hmin : Tendsto (fun n : ℕ ↦ min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) atTop (𝓝 0) := by
          simpa [min_eq_right (by norm_num : (0 : ℝ) ≤ 2)] using
            (tendsto_const_nhds (x := (2 : ℝ))).min hmul
        simpa using hmin.pow 2
      have hfin : ∀ s : Finset ℕ, Tendsto (fun n ↦ ∑ m ∈ s, (min 2 ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (m + 1))) ^ 2) atTop (𝓝 0) := by
        intro s
        refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
        simp_rw [Finset.sum_insert ha]
        simpa using (hterm_t a).add ih
      exact hfin (Finset.range (k + 1))
    simpa [termHigh] using hsum_t.const_mul (2 * ((k : ℝ) + 1) * Chigh * ((2 : ℝ)⁻¹ ^ k) ^ bad.ε)
  have hhigh_zero : Tendsto (fun n ↦ ∑' k : ℕ, termHigh n k) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence hdomHigh_summ htermHigh_tendsto
      (Filter.Eventually.of_forall fun n k ↦ by
        rw [Real.norm_of_nonneg (htermHigh_le n k).1]; exact (htermHigh_le n k).2)
    simpa using h
  -- Upper-bound the `n`-th energy integral by `ENNReal.ofReal ((∑' m, termLow n m) + (∑' k, termHigh n k))`!
  have hbound_n : ∀ n : ℕ,
      ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
        ENNReal.ofReal (‖deltaHat bad ((2 : ℝ)⁻¹ ^ n) Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3 ≤
      ENNReal.ofReal ((∑' m : ℕ, termLow n m) + (∑' k : ℕ, termHigh n k)) := by
    intro n
    set a : ℝ := (2 : ℝ)⁻¹ ^ n
    have ha : 0 < a := by positivity
    -- Measurability of `deltaPiece bad a m` for Tonelli `lintegral_tsum`.
    have hmeas_piece : ∀ m : ℕ, Measurable fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
        deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2 := by
      intro m
      let Sbin : Set ((((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2) × E 2) :=
        {q | q.2 ∈ vBin bad.b m q.1.1.2 q.1.2}
      have hSbin_meas : MeasurableSet Sbin := by
        have hbox : MeasurableSet {q : ((((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2) × E 2) |
            ∀ i : Fin 2, |q.2 i| ≤ 2 * bad.b} := by
          have hEq : {q : ((((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2) × E 2) |
              ∀ i : Fin 2, |q.2 i| ≤ 2 * bad.b} =
              ⋂ i : Fin 2, {q | |q.2 i| ≤ 2 * bad.b} := by ext q; simp
          rw [hEq]
          exact MeasurableSet.iInter fun i ↦
            isClosed_le (continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_snd))
              continuous_const |>.measurableSet
        have hv_cont : Continuous fun q : ((((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2) × E 2) ↦
            |q.1.1.2 + inner ℝ q.2 q.1.2| :=
          continuous_abs.comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).add
            (Continuous.inner continuous_snd (continuous_snd.comp continuous_fst)))
        dsimp [Sbin, vBin]; split_ifs
        · exact hbox.inter (isOpen_lt hv_cont continuous_const).measurableSet
        · exact hbox.inter ((isClosed_le continuous_const hv_cont).measurableSet.inter
            (isOpen_lt hv_cont continuous_const).measurableSet)
      have hmeas_int : StronglyMeasurable (Function.uncurry fun
          (p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2) (c : E 2) ↦
          Sbin.indicator (fun q ↦ multD a (q.1.1.2 + inner ℝ q.2 q.1.2) *
            gFourier bad.σ (packMat q.1.1.1.1 q.2 q.1.1.1.2)
              ((q.1.1.2 + inner ℝ q.2 q.1.2) • wVec q.1.1.1.1) q.1.2) (p, c)) := by
        have h1 : Measurable fun q : ((((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2) × E 2) ↦
            multD a (q.1.1.2 + inner ℝ q.2 q.1.2) :=
          ((continuous_multD a).comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).add
            (Continuous.inner continuous_snd (continuous_snd.comp continuous_fst)))).measurable
        have h2 : Measurable fun q : ((((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2) × E 2) ↦
            ((packMat q.1.1.1.1 q.2 q.1.1.1.2,
              (q.1.1.2 + inner ℝ q.2 q.1.2) • wVec q.1.1.1.1), q.1.2) :=
          ((continuous_packMat.comp (((continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
            continuous_snd).prodMk
            (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))))).prodMk
            (((continuous_snd.comp (continuous_fst.comp continuous_fst)).add
              (Continuous.inner continuous_snd (continuous_snd.comp continuous_fst))).smul
              (continuous_wVec.comp (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))))).prodMk
            (continuous_snd.comp continuous_fst) |>.measurable
        exact ((h1.mul ((measurable_gFourier bad).comp h2)).indicator hSbin_meas).stronglyMeasurable
      have hEq : (fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
          deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2) =
          fun p ↦ ∫ c : E 2, Sbin.indicator (fun q ↦ multD a (q.1.1.2 + inner ℝ q.2 q.1.2) *
            gFourier bad.σ (packMat q.1.1.1.1 q.2 q.1.1.1.2)
              ((q.1.1.2 + inner ℝ q.2 q.1.2) • wVec q.1.1.1.1) q.1.2) (p, c) ∂volume := by
        ext p; unfold deltaPiece
        rw [← integral_indicator (measurableSet_vBin bad.b m p.1.2 p.2)]
        refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
        dsimp only
        by_cases hc : c ∈ vBin bad.b m p.1.2 p.2
        · rw [indicator_of_mem hc, indicator_of_mem (show (p, c) ∈ Sbin from hc)]
        · rw [indicator_of_notMem hc, indicator_of_notMem (show (p, c) ∉ Sbin from hc)]
      rw [hEq]
      exact hmeas_int.integral_prod_right.measurable
    -- Integrate `hpw_split` term-by-term.
    have hlow_int :
        ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
          ENNReal.ofReal (2 * Cα) *
            ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ
          ∂volume ∂volume ∂volume ∂haarO 3 ≤
        ENNReal.ofReal (∑' m : ℕ, termLow n m) := by
      have hm_low : ∀ m : ℕ, Measurable fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
          (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
            (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2)) p.2 := by
        intro m
        have hg : Measurable fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
            ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2) :=
          ENNReal.measurable_ofReal.comp (measurable_const.mul ((hmeas_piece m).norm.pow_const 2))
        have hEq : (fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
            (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2)) p.2) =
            {p | p.2 ∈ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)}.indicator
              (fun p ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2)) := by
          ext p
          by_cases h : p.2 ∈ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)
          · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p | p.2 ∈ _} from h)]
          · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ {p | p.2 ∈ _} from h)]
        rw [hEq]
        exact hg.indicator (measurableSet_closedBall.preimage measurable_snd)
      -- Pull `2 * Cα` out and swap `∫⁻` with `∑' m`.
      have hswap_low :
          ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
            ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ
            ∂volume ∂volume ∂volume ∂haarO 3 =
          ∑' m : ℕ, ENNReal.ofReal ((q ^ m)⁻¹) *
            ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
              ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
                ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3 := by
        have h1 : ∀ Q B₀ τ,
            ∫⁻ ζ : E 2, ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume =
            ∑' m : ℕ, ∫⁻ ζ : E 2, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume :=
          fun Q B₀ τ ↦ lintegral_tsum fun m ↦
            ((hm_low m).comp ((measurable_const (a := ((Q, B₀), τ))).prodMk measurable_id)).aemeasurable
        have h2 : ∀ Q B₀,
            ∫⁻ τ : ℝ, ∑' m : ℕ, ∫⁻ ζ : E 2, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume =
            ∑' m : ℕ, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume :=
          fun Q B₀ ↦ lintegral_tsum fun m ↦
            ((hm_low m).lintegral_prod_right'.comp ((measurable_const (a := (Q, B₀))).prodMk measurable_id)).aemeasurable
        have h3 : ∀ Q,
            ∫⁻ B₀ : Mat 2 2, ∑' m : ℕ, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume ∂volume =
            ∑' m : ℕ, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume ∂volume :=
          fun Q ↦ lintegral_tsum fun m ↦
            ((hm_low m).lintegral_prod_right'.lintegral_prod_right'.comp ((measurable_const (a := Q)).prodMk measurable_id)).aemeasurable
        simp_rw [h1, h2, h3]
        rw [lintegral_tsum (fun m ↦ (hm_low m).lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'.aemeasurable)]
        congr 1; ext m
        have hfactor : ∀ Q B₀ τ,
            ∫⁻ ζ : E 2, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume =
            ENNReal.ofReal ((q ^ m)⁻¹) *
              ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
                ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume := by
          intro Q B₀ τ
          have hEq : (fun ζ : E 2 ↦ (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
              (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ) =
              (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                (fun ζ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) := by
            ext ζ; by_cases h : ζ ∈ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)
            · rw [indicator_of_mem h, indicator_of_mem h]
            · rw [indicator_of_notMem h, indicator_of_notMem h]
          rw [hEq, lintegral_indicator measurableSet_closedBall, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_closedBall fun ζ _ ↦ ?_
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hq_pos.le m))]
        simp_rw [hfactor, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [hswap_low, ← ENNReal.tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (htermLow_le n m).1)
          (hdomLow_summ.of_nonneg_of_le (fun m ↦ (htermLow_le n m).1) (fun m ↦ (htermLow_le n m).2))]
      refine ENNReal.tsum_le_tsum fun m ↦ ?_
      by_cases hm0 : m = 0
      · subst hm0
        simp only [pow_zero, inv_one, ENNReal.ofReal_one, one_mul, mul_one, termLow, ite_true]
        calc ENNReal.ofReal (2 * Cα) *
              ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
                ∫⁻ ζ in Metric.closedBall (0 : E 2) 1,
                  ENNReal.ofReal (‖deltaPiece bad a 0 Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3
            ≤ ENNReal.ofReal (2 * Cα) * ENNReal.ofReal (Cz * (min 2 (2 * a)) ^ 2) :=
              mul_le_mul_right (hzero a ha) _
          _ = ENNReal.ofReal (2 * Cα * Cz * (min 2 (2 * a)) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        calc ENNReal.ofReal (2 * Cα) * (ENNReal.ofReal ((q ^ m)⁻¹) *
              ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
                ∫⁻ ζ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m),
                  ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3)
            ≤ ENNReal.ofReal (2 * Cα) * (ENNReal.ofReal ((q ^ m)⁻¹) *
                ENNReal.ofReal (Clow * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * ((2 : ℝ)⁻¹ ^ m) ^ (s - 3))) :=
              mul_le_mul_right (mul_le_mul_right (hlow a ha m hm1) _) _
          _ = ENNReal.ofReal (termLow n m) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              dsimp [termLow]; rw [if_neg hm0]
              have hq_sq : ((2 : ℝ)⁻¹ ^ m) ^ (s - 3) = q ^ m * q ^ m := by
                dsimp [q, γ]
                rw [← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
                  show (s - 3) / 2 + (s - 3) / 2 = s - 3 by ring,
                  ← Real.rpow_natCast ((2 : ℝ)⁻¹) m, ← Real.rpow_mul (by positivity),
                  mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
              rw [hq_sq]
              have hq_cancel : (q ^ m)⁻¹ * (Clow * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * (q ^ m * q ^ m)) =
                  Clow * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * q ^ m := by
                have hne := (pow_pos hq_pos m).ne'
                calc (q ^ m)⁻¹ * (Clow * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * (q ^ m * q ^ m))
                    = ((q ^ m)⁻¹ * q ^ m) * (Clow * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * q ^ m) := by ring
                  _ = 1 * (Clow * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * q ^ m) := by rw [inv_mul_cancel₀ hne]
                  _ = _ := one_mul _
              rw [hq_cancel]; dsimp [a]; ring
    have hhigh_int :
        ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
          ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
            (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ
          ∂volume ∂volume ∂volume ∂haarO 3 ≤
        ENNReal.ofReal (∑' k : ℕ, termHigh n k) := by
      have hm_high : ∀ k : ℕ, Measurable fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
          ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
            (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2)) p.2 := by
        intro k
        have hAk_m : MeasurableSet {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)} :=
          (isClosed_le continuous_const continuous_norm).measurableSet.inter
            (isOpen_lt continuous_norm continuous_const).measurableSet
        have hg : Measurable fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
            ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2) :=
          measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
            ENNReal.measurable_ofReal.comp ((hmeas_piece m).norm.pow_const 2))
        have hEq : (fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
            ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
              (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2)) p.2) =
            {p | p.2 ∈ {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}}.indicator
              (fun p ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2)) := by
          ext p
          by_cases h : p.2 ∈ {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}
          · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p | p.2 ∈ _} from h)]
          · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ {p | p.2 ∈ _} from h)]
        rw [hEq]
        exact hg.indicator (hAk_m.preimage measurable_snd)
      have hh1 : ∀ Q B₀ τ,
          ∫⁻ ζ : E 2, ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
            (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume =
          ∑' k : ℕ, ∫⁻ ζ : E 2, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
            (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume :=
        fun Q B₀ τ ↦ lintegral_tsum fun k ↦
          ((hm_high k).comp ((measurable_const (a := ((Q, B₀), τ))).prodMk measurable_id)).aemeasurable
      have hh2 : ∀ Q B₀,
          ∫⁻ τ : ℝ, ∑' k : ℕ, ∫⁻ ζ : E 2, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
            (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume =
          ∑' k : ℕ, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
            (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume :=
        fun Q B₀ ↦ lintegral_tsum fun k ↦
          ((hm_high k).lintegral_prod_right'.comp ((measurable_const (a := (Q, B₀))).prodMk measurable_id)).aemeasurable
      have hh3 : ∀ Q,
          ∫⁻ B₀ : Mat 2 2, ∑' k : ℕ, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
            (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume ∂volume =
          ∑' k : ℕ, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
            (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume ∂volume :=
        fun Q ↦ lintegral_tsum fun k ↦
          ((hm_high k).lintegral_prod_right'.lintegral_prod_right'.comp ((measurable_const (a := Q)).prodMk measurable_id)).aemeasurable
      simp_rw [hh1, hh2, hh3]
      rw [lintegral_tsum (fun k ↦ (hm_high k).lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'.aemeasurable),
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (htermHigh_le n k).1)
          (hdomHigh_summ.of_nonneg_of_le (fun k ↦ (htermHigh_le n k).1) (fun k ↦ (htermHigh_le n k).2))]
      refine ENNReal.tsum_le_tsum fun k ↦ ?_
      have hAk_m : MeasurableSet {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)} :=
        (isClosed_le continuous_const continuous_norm).measurableSet.inter
          (isOpen_lt continuous_norm continuous_const).measurableSet
      have hpull :
          ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
            ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
              (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ
            ∂volume ∂volume ∂volume ∂haarO 3 =
          ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
            ∑ m ∈ Finset.range (k + 1),
              ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
                ∫⁻ ζ in {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)},
                  ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3 := by
        have hstep : ∀ Q B₀ τ,
            ∫⁻ ζ : E 2, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
              (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume =
            ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∫⁻ ζ in {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)},
                ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume := by
          intro Q B₀ τ
          have hEq : (fun ζ : E 2 ↦ ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
              (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ) =
              ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
                (fun ζ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                  ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) := by
            ext ζ; by_cases h : (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)
            · rw [indicator_of_mem h, indicator_of_mem h]
            · rw [indicator_of_notMem h, indicator_of_notMem h]
          rw [hEq, lintegral_indicator hAk_m, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [hstep, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_4d_finset_sum (Finset.range (k + 1))
          {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}
          (fun m Q B₀ τ ζ ↦ ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2))
          (fun m _ ↦ ENNReal.measurable_ofReal.comp ((hmeas_piece m).norm.pow_const 2))
      rw [hpull]
      calc ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
            ∑ m ∈ Finset.range (k + 1),
              ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ,
                ∫⁻ ζ in {ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)},
                  ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3
          ≤ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
              ∑ m ∈ Finset.range (k + 1),
                ENNReal.ofReal (Chigh * (min 2 (a * (2 : ℝ) ^ (m + 1))) ^ 2 * ((2 : ℝ)⁻¹ ^ k) ^ bad.ε) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun m hm ↦ ?_) _
            exact hhigh a ha k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        _ = ENNReal.ofReal (termHigh n k) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [termHigh]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            dsimp [a]; ring
    -- Combine `hlow_int` and `hhigh_int` via `lintegral_add_left'`!
    have hm_low_tot : Measurable fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
        ENNReal.ofReal (2 * Cα) *
          ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
            (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2)) p.2 := by
      refine measurable_const.mul (Measurable.tsum fun m ↦ ?_)
      have hg : Measurable fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
          ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul ((hmeas_piece m).norm.pow_const 2))
      have hEq : (fun p : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
          (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
            (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2)) p.2) =
          {p | p.2 ∈ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)}.indicator
            (fun p ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m p.1.1.1 p.1.1.2 p.1.2 p.2‖ ^ 2)) := by
        ext p
        by_cases h : p.2 ∈ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)
        · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p | p.2 ∈ _} from h)]
        · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ {p | p.2 ∈ _} from h)]
      rw [hEq]; exact hg.indicator (measurableSet_closedBall.preimage measurable_snd)
    calc ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
          ENNReal.ofReal (‖deltaHat bad a Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3
        ≤ ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
            (ENNReal.ofReal (2 * Cα) *
              ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ +
            ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
              (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ)
            ∂volume ∂volume ∂volume ∂haarO 3 :=
          lintegral_mono fun Q ↦ lintegral_mono fun B₀ ↦ lintegral_mono fun τ ↦ lintegral_mono fun ζ ↦
            hpw_split a Q B₀ τ ζ
      _ = (∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
            ENNReal.ofReal (2 * Cα) *
              ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ
            ∂volume ∂volume ∂volume ∂haarO 3) +
          (∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
            ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
              (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ
            ∂volume ∂volume ∂volume ∂haarO 3) := by
          have ha1 : ∀ Q B₀ τ,
              ∫⁻ ζ : E 2,
                (ENNReal.ofReal (2 * Cα) *
                  ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                    (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ +
                ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
                  (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                    ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ) ∂volume =
              (∫⁻ ζ : E 2, ENNReal.ofReal (2 * Cα) *
                  ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                    (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume) +
              (∫⁻ ζ : E 2, ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
                  (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                    ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume) :=
            fun Q B₀ τ ↦ lintegral_add_left
              (hm_low_tot.comp ((measurable_const (a := ((Q, B₀), τ))).prodMk measurable_id)) _
          have ha2 : ∀ Q B₀,
              ∫⁻ τ : ℝ,
                ((∫⁻ ζ : E 2, ENNReal.ofReal (2 * Cα) *
                    ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                      (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume) +
                (∫⁻ ζ : E 2, ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
                    (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                      ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume)) ∂volume =
              (∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ENNReal.ofReal (2 * Cα) *
                  ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                    (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume) +
              (∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
                  (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                    ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume) :=
            fun Q B₀ ↦ lintegral_add_left
              (hm_low_tot.lintegral_prod_right'.comp ((measurable_const (a := (Q, B₀))).prodMk measurable_id)) _
          have ha3 : ∀ Q,
              ∫⁻ B₀ : Mat 2 2,
                ((∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ENNReal.ofReal (2 * Cα) *
                    ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                      (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume) +
                (∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
                    (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                      ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume)) ∂volume =
              (∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ENNReal.ofReal (2 * Cα) *
                  ∑' m : ℕ, (Metric.closedBall (0 : E 2) ((2 : ℝ) ^ m)).indicator
                    (fun _ ↦ ENNReal.ofReal ((q ^ m)⁻¹ * ‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume ∂volume) +
              (∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ∑' k : ℕ, ({ζ : E 2 | (2 : ℝ) ^ k ≤ ‖ζ‖ ∧ ‖ζ‖ < (2 : ℝ) ^ (k + 1)}).indicator
                  (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1)) *
                    ∑ m ∈ Finset.range (k + 1), ENNReal.ofReal (‖deltaPiece bad a m Q B₀ τ ζ‖ ^ 2)) ζ ∂volume ∂volume ∂volume) :=
            fun Q ↦ lintegral_add_left
              (hm_low_tot.lintegral_prod_right'.lintegral_prod_right'.comp ((measurable_const (a := Q)).prodMk measurable_id)) _
          simp_rw [ha1, ha2, ha3]
          exact lintegral_add_left hm_low_tot.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right' _
      _ ≤ ENNReal.ofReal (∑' m : ℕ, termLow n m) + ENNReal.ofReal (∑' k : ℕ, termHigh n k) :=
          add_le_add hlow_int hhigh_int
      _ = ENNReal.ofReal ((∑' m : ℕ, termLow n m) + (∑' k : ℕ, termHigh n k)) :=
          (ENNReal.ofReal_add (tsum_nonneg fun m ↦ (htermLow_le n m).1)
            (tsum_nonneg fun k ↦ (htermHigh_le n k).1)).symm
  -- Conclude by squeeze theorem!
  have hsum_zero : Tendsto (fun n ↦ ENNReal.ofReal ((∑' m : ℕ, termLow n m) + (∑' k : ℕ, termHigh n k)))
      atTop (𝓝 0) := by
    have hadd : Tendsto (fun n ↦ (∑' m : ℕ, termLow n m) + (∑' k : ℕ, termHigh n k)) atTop (𝓝 0) := by
      simpa using hlow_zero.add hhigh_zero
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hadd
    simpa [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
    (fun _ ↦ bot_le) hbound_n

end SingletonRect.RectHelpers
