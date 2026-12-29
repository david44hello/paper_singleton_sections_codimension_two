-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LADefs

/-!
# The annular estimate: large first rotated frequency

The transverse estimate and the list of heavy cubes in the hyperplane.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Function

namespace KPlane

variable {k j m : ℕ}

/-! ### Orthogonal group and linear algebra helpers -/

private lemma coe_inv_oo (Q : OO j) :
    ((Q⁻¹ : OO j) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) =
      star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) := by
  have h1 : (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
      star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp Q.2
  have h2 : ((Q⁻¹ : OO j) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
      (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel Q)
    simpa using this
  calc ((Q⁻¹ : OO j) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)
      = ((Q⁻¹ : OO j) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) * 1 := (Matrix.mul_one _).symm
    _ = ((Q⁻¹ : OO j) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
          ((Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
            star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)) := by rw [h1]
    _ = (((Q⁻¹ : OO j) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
          (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)) *
          star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) := by rw [h2]
    _ = star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) := Matrix.one_mul _

private lemma toEuclideanLin_apply_coord {n l : ℕ} (M : Matrix (Fin n) (Fin l) ℝ) (x : E l)
    (a : Fin n) :
    Matrix.toEuclideanLin M x a = ∑ b : Fin l, M a b * x b := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma rot_eq_orthIso (Q : OO j) (y : E (j + 1)) : rot Q y = orthIso Q y := rfl

private lemma rot_inv_eq_symm (Q : OO j) (y : E (j + 1)) : rot Q⁻¹ y = (orthIso Q).symm y := by
  change Matrix.toEuclideanLin ((Q⁻¹ : OO j) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) y =
    Matrix.toEuclideanLin (star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)) y
  rw [coe_inv_oo]

private lemma rot_one (y : E (j + 1)) : rot (1 : OO j) y = y := by
  ext a
  simp [rot, toEuclideanLin_apply_coord, Matrix.one_apply]

private lemma rot_inv_rot (Q : OO j) (y : E (j + 1)) : rot Q⁻¹ (rot Q y) = y := by
  rw [rot_inv_eq_symm, rot_eq_orthIso, (orthIso Q).symm_apply_apply]

private lemma rot_rot_inv (Q : OO j) (y : E (j + 1)) : rot Q (rot Q⁻¹ y) = y := by
  rw [rot_inv_eq_symm, rot_eq_orthIso, (orthIso Q).apply_symm_apply]

private lemma norm_rot (Q : OO j) (y : E (j + 1)) : ‖rot Q y‖ = ‖y‖ :=
  (orthIso Q).norm_map y

private lemma inner_rot_left (Q : OO j) (x y : E (j + 1)) :
    inner ℝ (rot Q x) y = inner ℝ x (rot Q⁻¹ y) := by
  rw [rot_eq_orthIso, rot_inv_eq_symm]
  calc inner ℝ (orthIso Q x) y
      = inner ℝ (orthIso Q x) (orthIso Q ((orthIso Q).symm y)) := by
          rw [(orthIso Q).apply_symm_apply]
    _ = inner ℝ x ((orthIso Q).symm y) := (orthIso Q).inner_map_map _ _

private lemma inner_rot_right (Q : OO j) (x y : E (j + 1)) :
    inner ℝ x (rot Q y) = inner ℝ (rot Q⁻¹ x) y := by
  rw [real_inner_comm, inner_rot_left, real_inner_comm]

private lemma tailE_sub (x y : E (j + 1)) : tailE (x - y) = tailE x - tailE y := by
  ext i
  rfl

private lemma rotMat_inv_rotMat (Q : OO j) (A : Mat k (j + 1)) :
    rotMat Q⁻¹ (rotMat Q A) = A := by
  unfold rotMat
  rw [← Matrix.mul_assoc]
  have h : ((Q⁻¹ : OO j) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
      (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel Q)
    simpa using this
  rw [h, Matrix.one_mul]

private lemma rotMat_rotMat_inv (Q : OO j) (A : Mat k (j + 1)) :
    rotMat Q (rotMat Q⁻¹ A) = A := by
  unfold rotMat
  rw [← Matrix.mul_assoc]
  have h : (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
      ((Q⁻¹ : OO j) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel Q)
    simpa using this
  rw [h, Matrix.one_mul]

private lemma stack_zero (B : E k) (w : Mat k j) (l : Fin k) : stack B w 0 l = B l := rfl

private lemma stack_succ (B : E k) (w : Mat k j) (i : Fin j) (l : Fin k) :
    stack B w i.succ l = w i l := rfl

private lemma lowRows_stack (B : E k) (w : Mat k j) : lowRows (stack B w) = w := rfl

private lemma cont_PA (A : Mat k m) : Continuous (PA A : Z k m → E m) :=
  la_cont_PA continuous_const continuous_id

private lemma cont_rot (Q : OO j) : Continuous (rot Q) :=
  la_cont_rot continuous_const continuous_id

private lemma cont_rotMat (Q : OO j) : Continuous (rotMat Q : Mat k (j + 1) → Mat k (j + 1)) :=
  la_cont_rotMat continuous_const continuous_id

private instance instLCMat : LocallyCompactSpace (Mat k m) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin k → ℝ))

private instance instHaarMat : (volume : Measure (Mat k m)).IsAddHaarMeasure := by
  have h1 : (volume : Measure (Fin k → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi (Fin k)
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin m ↦ (volume : Measure (Fin k → ℝ)))

private lemma measurable_tsum' {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ ∑' i, f i x) := by
  have h : (fun x ↦ ∑' i, f i x) = fun x ↦ ⨆ s : Finset ι, ∑ i ∈ s, f i x := by
    ext x; exact ENNReal.tsum_eq_iSup_sum
  rw [h]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hf i

private lemma rotMat_backMat (Q : OO j) (w : Mat k j) (B : E k) :
    rotMat Q (backMat Q w B) = stack B w :=
  rotMat_rotMat_inv Q (stack B w)

private lemma lowRows_rotMat_backMat (Q : OO j) (w : Mat k j) (B : E k) :
    lowRows (rotMat Q (backMat Q w B)) = w := by
  rw [rotMat_backMat, lowRows_stack]

/-- Rotate the second component of a point in `Z k (j + 1)`. -/
private noncomputable def rotZ (Q : OO j) (z : Z k (j + 1)) : Z k (j + 1) :=
  (z.1, rot Q z.2)

private lemma continuous_rotZ (Q : OO j) : Continuous (rotZ (k := k) Q) :=
  continuous_fst.prodMk (la_cont_rot continuous_const continuous_snd)

private lemma rotZ_inv_rotZ (Q : OO j) (z : Z k (j + 1)) : rotZ Q⁻¹ (rotZ Q z) = z := by
  ext <;> simp [rotZ, rot_inv_rot]

private lemma rotZ_rotZ_inv (Q : OO j) (z : Z k (j + 1)) : rotZ Q (rotZ Q⁻¹ z) = z := by
  ext <;> simp [rotZ, rot_rot_inv]

private lemma dist_rotZ (Q : OO j) (z w : Z k (j + 1)) :
    dist (rotZ Q z) (rotZ Q w) = dist z w := by
  have h1 : dist (rot Q z.2) (rot Q w.2) = dist z.2 w.2 := (orthIso Q).dist_map z.2 w.2
  rw [Prod.dist_eq, Prod.dist_eq]
  exact congrArg (max (dist z.1 w.1)) h1

private lemma rot_PA (Q : OO j) (A : Mat k (j + 1)) (z : Z k (j + 1)) :
    rot Q (PA A z) = PA (rotMat Q A) (rotZ Q z) := by
  ext a
  simp only [PA, rot, rotMat, rotZ, PiLp.sub_apply, toEuclideanLin_apply_coord, Matrix.mul_apply]
  have h1 : ∑ b : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * (z.2 b - ∑ c : Fin k, A b c * z.1 c) =
      (∑ b : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * z.2 b) -
        ∑ b : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * ∑ c : Fin k, A b c * z.1 c := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [h1]
  congr 1
  calc ∑ b : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * ∑ c : Fin k, A b c * z.1 c
      = ∑ b : Fin (j + 1), ∑ c : Fin k, (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * A b c * z.1 c := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
    _ = ∑ c : Fin k, ∑ b : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * A b c * z.1 c :=
          Finset.sum_comm
    _ = ∑ c : Fin k, (∑ b : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * A b c) * z.1 c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]

/-- The box of vectors in `E k` with coordinates in `[-b, b]`. -/
private def boxE (k : ℕ) (b : ℝ) : Set (E k) := {B | ∀ i, |B i| ≤ b}

private lemma abs_rotMat_le_of_mem_box (Q : OO j) {A : Mat k (j + 1)}
    (hA : A ∈ box k (j + 1) 1) (i : Fin (j + 1)) (l : Fin k) :
    |rotMat Q A i l| ≤ √((j : ℝ) + 1) := by
  have hrow : ∑ c : Fin (j + 1), ((Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i c) ^ 2 = 1 := by
    have hmul : (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
        star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp Q.2
    have hdiag := congrFun (congrFun hmul i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq] at hdiag
    convert hdiag using 1
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hcol : ∑ c : Fin (j + 1), (A c l) ^ 2 ≤ (j : ℝ) + 1 := by
    calc ∑ c : Fin (j + 1), (A c l) ^ 2
        ≤ ∑ _c : Fin (j + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            have hc := hA c l
            nlinarith [abs_le.mp hc]
      _ = (j : ℝ) + 1 := by simp
  have hcs : (rotMat Q A i l) ^ 2 ≤ (j : ℝ) + 1 := by
    rw [rotMat, Matrix.mul_apply]
    calc (∑ c : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i c * A c l) ^ 2
        ≤ (∑ c : Fin (j + 1), ((Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i c) ^ 2) *
            (∑ c : Fin (j + 1), (A c l) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ∑ c : Fin (j + 1), (A c l) ^ 2 := by rw [hrow, one_mul]
      _ ≤ (j : ℝ) + 1 := hcol
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

private lemma backMat_mem_box_imp {Q : OO j} {w : Mat k j} {B : E k}
    (h : backMat Q w B ∈ box k (j + 1) 1) :
    w ∈ box k j √((j : ℝ) + 1) ∧ B ∈ boxE k √((j : ℝ) + 1) := by
  have hst : stack B w = rotMat Q (backMat Q w B) := (rotMat_backMat Q w B).symm
  refine ⟨fun i l ↦ ?_, fun l ↦ ?_⟩
  · have := abs_rotMat_le_of_mem_box Q h i.succ l
    rwa [← hst, stack_succ] at this
  · have := abs_rotMat_le_of_mem_box Q h 0 l
    rwa [← hst, stack_zero] at this

/-! ### Rotation of `Fwt`, `Ftr`, `Frost`, and `hypDensity` -/

private lemma frost_map_rotZ {ρ : Measure (Z k (j + 1))} {d C : ℝ}
    (hF : Frost ρ d C) (Q : OO j) : Frost (ρ.map (rotZ Q)) d C := by
  intro x r hr
  rw [Measure.map_apply (continuous_rotZ Q).measurable Metric.isClosed_closedBall.measurableSet]
  have hpre : rotZ Q ⁻¹' Metric.closedBall x r = Metric.closedBall (rotZ Q⁻¹ x) r := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_closedBall]
    rw [← dist_rotZ Q z (rotZ Q⁻¹ x), rotZ_rotZ_inv]
  rw [hpre]
  exact hF _ _ hr

private lemma supp_map_rotZ {ρ : Measure (Z k (j + 1))} {R : ℝ}
    (hS : ρ (Metric.closedBall 0 R)ᶜ = 0) (Q : OO j) :
    (ρ.map (rotZ Q)) (Metric.closedBall 0 R)ᶜ = 0 := by
  rw [Measure.map_apply (continuous_rotZ Q).measurable
    Metric.isClosed_closedBall.measurableSet.compl]
  have h0 : rotZ (k := k) Q⁻¹ 0 = 0 := by
    ext <;> simp [rotZ, rot]
  have hpre : rotZ (k := k) Q ⁻¹' (Metric.closedBall 0 R)ᶜ = (Metric.closedBall 0 R)ᶜ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall]
    rw [← dist_rotZ Q z 0]
    have h0' : rotZ (k := k) Q 0 = 0 := by
      ext <;> simp [rotZ, rot]
    rw [h0']
  rw [hpre]
  exact hS

private lemma charFun_map_rot (α : Measure (E (j + 1))) (Q : OO j) (ξ : E (j + 1)) :
    charFun (α.map (rot Q)) ξ = charFun α (rot Q⁻¹ ξ) := by
  rw [charFun_apply, charFun_apply,
    integral_map (cont_rot _).measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  congr 1
  ext x
  rw [inner_rot_left]

private lemma Fwt_gtr_eq_Ftr (M : ℕ) (lam r : ℝ) (Q : OO j)
    (ρ : Measure (Z k (j + 1))) (A : Mat k (j + 1)) (y : E (j + 1)) :
    Fwt (ρ.map (PA A)) (gtr M lam r Q) y =
      Ftr M lam r (ρ.map (rotZ Q)) (rotMat Q A) (rot Q y) := by
  have hmap : (ρ.map (rotZ Q)).map (PA (rotMat Q A)) = (ρ.map (PA A)).map (rot Q) := by
    rw [Measure.map_map (cont_PA _).measurable
          (continuous_rotZ Q).measurable,
        Measure.map_map (cont_rot _).measurable
          (cont_PA _).measurable]
    congr 1
    funext z
    exact (rot_PA Q A z).symm
  unfold Ftr Fwt
  rw [hmap]
  have hmp : MeasurePreserving (orthIso Q) volume volume := (orthIso Q).measurePreserving
  refine Eq.trans ?_ (hmp.integral_comp (orthIso Q).toHomeomorph.measurableEmbedding _)
  congr 1
  ext ξ
  change charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
      ((gtr M lam r Q ξ : ℝ) : ℂ) =
    charFun ((ρ.map (PA A)).map (rot Q)) (rot Q ξ) *
      Complex.exp (-(inner ℝ (rot Q y) (rot Q ξ) : ℝ) * Complex.I) *
      ((gM M (r ^ 2 * ‖rot Q ξ‖ ^ 2 / 2) *
        (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * (rot Q ξ) 0) ^ 2)) : ℝ) : ℂ)
  rw [charFun_map_rot, rot_inv_rot, inner_rot_left, rot_inv_rot, norm_rot]
  rfl

private lemma hypDensity_rotZ (c r : ℝ) (Q : OO j) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) (b : E j) :
    hypDensity c r 1 w (ρ.map (rotZ Q)) b = hypDensity c r Q w ρ b := by
  unfold hypDensity
  congr 1
  have hcont : Continuous fun z : Z k (j + 1) ↦
      Real.exp (-c * ‖b - (tailE (rot 1 z.2) - Matrix.toEuclideanLin w z.1)‖ ^ 2 / r ^ 2) := by
    have h1 : Continuous fun z : Z k (j + 1) ↦
        b - (tailE (rot 1 z.2) - Matrix.toEuclideanLin w z.1) :=
      continuous_const.sub
        ((la_cont_tail (la_cont_rot continuous_const continuous_snd)).sub
          (la_cont_lin continuous_const continuous_fst))
    exact Real.continuous_exp.comp
      ((continuous_const.mul (h1.norm.pow 2)).div_const _)
  rw [integral_map (continuous_rotZ Q).measurable.aemeasurable hcont.aestronglyMeasurable]
  congr 1
  ext z
  simp [rotZ, rot_one]

private lemma hypDensity_nonneg {c r : ℝ} (hr : 0 < r) (Q : OO j) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) (b : E j) :
    0 ≤ hypDensity c r Q w ρ b :=
  mul_nonneg (Real.rpow_nonneg hr.le _) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_hypDensity_ker {c : ℝ} (hc : 0 ≤ c) (r : ℝ) (Q : OO j) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (b : E j) :
    Integrable (fun z : Z k (j + 1) ↦
      Real.exp (-c * ‖b - (tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1)‖ ^ 2 / r ^ 2)) ρ := by
  have hcont : Continuous fun z : Z k (j + 1) ↦
      Real.exp (-c * ‖b - (tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1)‖ ^ 2 / r ^ 2) := by
    have h1 : Continuous fun z : Z k (j + 1) ↦
        b - (tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1) :=
      continuous_const.sub
        ((la_cont_tail (la_cont_rot continuous_const continuous_snd)).sub
          (la_cont_lin continuous_const continuous_fst))
    exact Real.continuous_exp.comp
      ((continuous_const.mul (h1.norm.pow 2)).div_const _)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_one_iff.mpr
  have hnum : 0 ≤ c * ‖b - (tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1)‖ ^ 2 := by positivity
  have hden : 0 ≤ r ^ 2 := sq_nonneg r
  rw [neg_mul, neg_div]
  exact neg_nonpos.mpr (div_nonneg hnum hden)

private lemma hypDensity_sum {c : ℝ} (hc : 0 ≤ c) (r : ℝ) (Q : OO j) (w : Mat k j)
    {N : ℕ} (ρ : Fin N → Measure (Z k (j + 1))) (hfin : ∀ i, IsFiniteMeasure (ρ i)) (b : E j) :
    hypDensity c r Q w (∑ i, ρ i) b = ∑ i, hypDensity c r Q w (ρ i) b := by
  unfold hypDensity
  rw [integral_finsetSum_measure (fun i _ ↦
    haveI := hfin i
    integrable_hypDensity_ker hc r Q w (ρ i) b), Finset.mul_sum]

private lemma continuous_hypDensity {c : ℝ} (hc : 0 ≤ c) (r : ℝ) (Q : OO j) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] :
    Continuous (hypDensity c r Q w ρ) := by
  unfold hypDensity
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro b
    exact (integrable_hypDensity_ker hc r Q w ρ b).aestronglyMeasurable
  · intro b
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_one_iff.mpr
    rw [neg_mul, neg_div]
    exact neg_nonpos.mpr (div_nonneg (by positivity) (sq_nonneg r))
  · refine ae_of_all _ fun z ↦ ?_
    exact Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).div_const _)

/-! ### Measure-preserving change of variables `A = backMat Q w B` -/

private lemma measurableSet_box (b : ℝ) : MeasurableSet (box k m b) := by
  have hclosed : IsClosed (box k m b) := by
    have heq : box k m b = ⋂ i : Fin m, ⋂ l : Fin k, {A : Mat k m | |A i l| ≤ b} := by
      ext A; simp [box]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun l ↦
      isClosed_le (((continuous_apply l).comp (continuous_apply i)).abs) continuous_const
  exact hclosed.measurableSet

private lemma measurableSet_boxE (b : ℝ) : MeasurableSet (boxE k b) := by
  have hclosed : IsClosed (boxE k b) := by
    have heq : boxE k b = ⋂ l : Fin k, {B : E k | |B l| ≤ b} := by
      ext B; simp [boxE]
    rw [heq]
    exact isClosed_iInter fun l ↦
      isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) l).abs) continuous_const
  exact hclosed.measurableSet

private lemma isCompact_box (b : ℝ) : IsCompact (box k m b) := by
  have heq : box k m b =
      Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi fun _ : Fin k ↦ Set.Icc (-b) b) := by
    ext A
    exact ⟨fun h i _ l _ ↦ abs_le.mp (h i l), fun h i l ↦ abs_le.mpr (h i trivial l trivial)⟩
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma volume_box_ne_top (b : ℝ) : (volume : Measure (Mat k m)) (box k m b) ≠ ⊤ :=
  (isCompact_box (k := k) (m := m) b).measure_lt_top.ne

private lemma volume_box_pos {b : ℝ} (hb : 0 < b) :
    0 < (volume : Measure (Mat k m)) (box k m b) := by
  let U : Set (Mat k m) :=
    Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-b) b)
  have hopen : IsOpen U :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have h0 : (0 : Mat k m) ∈ U := by
    intro i _ l _
    exact ⟨neg_lt_zero.mpr hb, hb⟩
  have hsub : U ⊆ box k m b := by
    intro A hA i l
    have hmem := hA i (Set.mem_univ _) l (Set.mem_univ _)
    exact abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩
  exact (hopen.measure_pos volume ⟨0, h0⟩).trans_le (measure_mono hsub)

private lemma volume_boxE_ne_top (b : ℝ) : (volume : Measure (E k)) (boxE k b) ≠ ⊤ := by
  have hsub : boxE k b ⊆ Metric.closedBall (0 : E k) (((k : ℝ) + 1) * max b 0) := by
    intro B hB
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖B‖ ^ 2 ≤ (((k : ℝ) + 1) * max b 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ l : Fin k, ‖B l‖ ^ 2
          ≤ ∑ _l : Fin k, (max b 0) ^ 2 := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              rw [Real.norm_eq_abs]
              have hl : |B l| ≤ max b 0 := (hB l).trans (le_max_left b 0)
              nlinarith [abs_nonneg (B l)]
        _ = (k : ℝ) * (max b 0) ^ 2 := by simp
        _ ≤ ((k : ℝ) + 1) ^ 2 * (max b 0) ^ 2 := by
              have hk1 : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hk1 (sq_nonneg _)
        _ = (((k : ℝ) + 1) * max b 0) ^ 2 := by ring
    have hnonneg : 0 ≤ ((k : ℝ) + 1) * max b 0 := by positivity
    nlinarith [norm_nonneg B]
  exact ((isCompact_closedBall (0 : E k) _).measure_lt_top.trans_le' (measure_mono hsub)).ne

private lemma volume_boxE_pos {b : ℝ} (hb : 0 < b) :
    0 < (volume : Measure (E k)) (boxE k b) := by
  have hsub : Metric.ball (0 : E k) b ⊆ boxE k b := by
    intro B hB l
    rw [Metric.mem_ball, dist_zero_right] at hB
    exact (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le B l) hB.le)
  exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hb⟩).trans_le
    (measure_mono hsub)

private lemma volume_map_rotMat (Q : OO j) :
    (volume : Measure (Mat k (j + 1))).map (rotMat Q⁻¹) = volume := by
  let f : Mat k (j + 1) ≃+ Mat k (j + 1) :=
    { toFun := rotMat Q⁻¹
      invFun := rotMat Q
      left_inv := rotMat_rotMat_inv Q
      right_inv := rotMat_inv_rotMat Q
      map_add' := fun A B ↦ Matrix.mul_add _ A B }
  have hf : Continuous f := la_cont_rotMat continuous_const continuous_id
  have hfinv : Continuous f.symm := la_cont_rotMat continuous_const continuous_id
  haveI : ((volume : Measure (Mat k (j + 1))).map f).IsAddHaarMeasure :=
    f.isAddHaarMeasure_map volume hf hfinv
  have heq := Measure.isAddLeftInvariant_eq_smul
    ((volume : Measure (Mat k (j + 1))).map f) (volume : Measure (Mat k (j + 1)))
  generalize Measure.addHaarScalarFactor
    ((volume : Measure (Mat k (j + 1))).map f) (volume : Measure (Mat k (j + 1))) = c at heq
  let BF : Set (Mat k (j + 1)) :=
    {A | ∑ i : Fin (j + 1), ∑ l : Fin k, (A i l) ^ 2 ≤ 1}
  have hBF_closed : IsClosed BF := by
    refine isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun l _ ↦
      (continuous_id.matrix_elem i l).pow 2
  have hBF_sub : BF ⊆ box k (j + 1) 1 := by
    intro A hA i l
    have h1 : (A i l) ^ 2 ≤ ∑ l' : Fin k, (A i l') ^ 2 :=
      Finset.single_le_sum (fun l' _ ↦ sq_nonneg (A i l')) (Finset.mem_univ l)
    have h2 : ∑ l' : Fin k, (A i l') ^ 2 ≤
        ∑ i' : Fin (j + 1), ∑ l' : Fin k, (A i' l') ^ 2 :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun l' _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have h3 : (A i l) ^ 2 ≤ 1 := h1.trans (h2.trans hA)
    exact (sq_le_one_iff_abs_le_one _).mp h3
  have hBF_ne_top : (volume : Measure (Mat k (j + 1))) BF ≠ ⊤ :=
    ((measure_mono hBF_sub).trans_lt (volume_box_ne_top 1).lt_top).ne
  have hBF_pos : 0 < (volume : Measure (Mat k (j + 1))) BF := by
    let δ : ℝ := 1 / ((((j + 1) * k : ℕ) : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := by
      dsimp [δ]
      rw [div_le_one (by positivity)]
      linarith
    have hsubU : box k (j + 1) δ ⊆ BF := by
      intro A hA
      calc ∑ i : Fin (j + 1), ∑ l : Fin k, (A i l) ^ 2
          ≤ ∑ _i : Fin (j + 1), ∑ _l : Fin k, δ := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
              have habs := hA i l
              have hsq : (A i l) ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp habs]
              nlinarith
        _ = (((j + 1) * k : ℕ) : ℝ) * δ := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 := by
              dsimp [δ]
              rw [mul_div_assoc', mul_one, div_le_one (by positivity)]
              linarith
    exact (volume_box_pos hδ_pos).trans_le (measure_mono hsubU)
  have hBF_pre : (f : Mat k (j + 1) → Mat k (j + 1)) ⁻¹' BF = BF := by
    ext A
    simp only [Set.mem_preimage, BF, Set.mem_setOf_eq]
    have hfrob : ∑ i : Fin (j + 1), ∑ l : Fin k, (f A i l) ^ 2 =
        ∑ i : Fin (j + 1), ∑ l : Fin k, (A i l) ^ 2 := by
      refine Finset.sum_comm.trans (Eq.trans ?_ Finset.sum_comm)
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      let v : E (j + 1) := WithLp.toLp 2 fun i ↦ A i l
      have hv : ∀ i : Fin (j + 1), f A i l = rot Q⁻¹ v i := fun i ↦ by
        change rotMat Q⁻¹ A i l = _
        rw [rot, toEuclideanLin_apply_coord, rotMat, Matrix.mul_apply]
      calc ∑ i : Fin (j + 1), (f A i l) ^ 2
          = ∑ i : Fin (j + 1), ‖rot Q⁻¹ v i‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [hv i, Real.norm_eq_abs, sq_abs]
        _ = ‖rot Q⁻¹ v‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
        _ = ‖v‖ ^ 2 := by rw [norm_rot]
        _ = ∑ i : Fin (j + 1), ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
        _ = ∑ i : Fin (j + 1), (A i l) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ by simp [v, Real.norm_eq_abs]
    rw [hfrob]
  have hval : (c : ℝ≥0∞) * (volume : Measure (Mat k (j + 1))) BF =
      (volume : Measure (Mat k (j + 1))) BF := by
    have h1 := congrArg (fun μ : Measure (Mat k (j + 1)) ↦ μ BF) heq
    simp only [Measure.map_apply hf.measurable hBF_closed.measurableSet, hBF_pre] at h1
    exact h1.symm
  have hc1 : (c : ℝ≥0∞) = 1 := by
    have h1 : (c : ℝ≥0∞) * (volume : Measure (Mat k (j + 1))) BF =
        1 * (volume : Measure (Mat k (j + 1))) BF := by simpa using hval
    exact (ENNReal.mul_left_inj hBF_pos.ne' hBF_ne_top).mp h1
  have hc1' : c = 1 := by exact_mod_cast hc1
  change (volume : Measure (Mat k (j + 1))).map f = volume
  rw [heq]
  change c • (volume : Measure (Mat k (j + 1))) = volume
  rw [hc1', one_smul]

private lemma lintegral_backMat_factor :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧ ∀ (Q : OO j) (f : Mat k (j + 1) → ℝ≥0∞), Measurable f →
      ∫⁻ A, f A ∂volume = (c₀ : ℝ≥0∞) * ∫⁻ w, ∫⁻ B, f (backMat Q w B) ∂volume ∂volume := by
  let topRow : Mat k (j + 1) → E k := fun A ↦ WithLp.toLp 2 fun l ↦ A 0 l
  let e : (Mat k j × E k) ≃+ Mat k (j + 1) :=
    { toFun := fun p ↦ stack p.2 p.1
      invFun := fun A ↦ (lowRows A, topRow A)
      left_inv := fun ⟨w, B⟩ ↦ rfl
      right_inv := fun A ↦ by
        ext i l
        exact Fin.cases rfl (fun _ ↦ rfl) i
      map_add' := fun ⟨w₁, B₁⟩ ⟨w₂, B₂⟩ ↦ by
        ext i l
        exact Fin.cases rfl (fun _ ↦ rfl) i }
  have he : Continuous e := la_cont_stack continuous_snd continuous_fst
  have heinv : Continuous e.symm :=
    (la_cont_low continuous_id).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp
        (continuous_pi fun l ↦ (continuous_apply l).comp (continuous_apply 0)))
  let μ₀ : Measure (Mat k j × E k) :=
    (volume : Measure (Mat k j)).prod (volume : Measure (E k))
  haveI : (μ₀.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ₀ he heinv
  let c₀ : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure (Mat k (j + 1))) (μ₀.map e)
  refine ⟨c₀, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, fun Q f hf ↦ ?_⟩
  have hhaar : (volume : Measure (Mat k (j + 1))) = c₀ • (μ₀.map e) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hrot : ∫⁻ A, f A ∂volume = ∫⁻ A, f (rotMat Q⁻¹ A) ∂volume := by
    conv_lhs => rw [← volume_map_rotMat (k := k) Q]
    rw [lintegral_map hf (cont_rotMat _).measurable]
  rw [hrot]
  conv_lhs => rw [hhaar]
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  congr 1
  have hmeas_rot : Measurable fun A : Mat k (j + 1) ↦ f (rotMat Q⁻¹ A) :=
    hf.comp (cont_rotMat _).measurable
  rw [lintegral_map hmeas_rot he.measurable]
  exact lintegral_prod _ (hmeas_rot.comp he.measurable).aemeasurable

/-! ### Cube grid in `E j`, overlap bound, and `hypDensity` cube average -/

private noncomputable def cellJ (r : ℝ) (x : E j) : Fin j → ℤ :=
  fun l ↦ ⌊x l / r⌋

private def cubeJ (r : ℝ) (q : Fin j → ℤ) : Set (E j) :=
  {x | cellJ r x = q}

private noncomputable def centerJ (r : ℝ) (q : Fin j → ℤ) : E j :=
  WithLp.toLp 2 fun l ↦ ((q l : ℝ) + 1 / 2) * r

private lemma measurable_cellJ (r : ℝ) : Measurable (cellJ (j := j) r) :=
  measurable_pi_iff.mpr fun l ↦
    Int.measurable_floor.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin j ↦ ℝ) l).measurable.div_const r)

private lemma measurableSet_cubeJ (r : ℝ) (q : Fin j → ℤ) : MeasurableSet (cubeJ r q) :=
  measurable_cellJ r (measurableSet_singleton q)

private lemma pairwise_disjoint_cubeJ (r : ℝ) : Pairwise (Disjoint on (cubeJ (j := j) r)) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)

private lemma iUnion_cubeJ (r : ℝ) : (⋃ q : Fin j → ℤ, cubeJ r q) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨cellJ r x, rfl⟩

private lemma mem_cubeJ_iff {r : ℝ} (hr : 0 < r) (q : Fin j → ℤ) (x : E j) :
    x ∈ cubeJ r q ↔ ∀ l, (q l : ℝ) * r ≤ x l ∧ x l < ((q l : ℝ) + 1) * r := by
  simp only [cubeJ, Set.mem_setOf_eq, funext_iff, cellJ, Int.floor_eq_iff,
    le_div_iff₀ hr, div_lt_iff₀ hr]

private lemma norm_sub_centerJ_sq_le {r : ℝ} (hr : 0 < r) (q : Fin j → ℤ) {x : E j}
    (hx : x ∈ cubeJ r q) :
    ‖x - centerJ r q‖ ^ 2 ≤ (j : ℝ) * r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ l : Fin j, ‖(x - centerJ r q) l‖ ^ 2
      ≤ ∑ _l : Fin j, r ^ 2 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have ⟨hlo, hhi⟩ := (mem_cubeJ_iff hr q x).mp hx l
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          change (x l - ((q l : ℝ) + 1 / 2) * r) ^ 2 ≤ r ^ 2
          have h1 : -(r / 2) ≤ x l - ((q l : ℝ) + 1 / 2) * r := by linarith
          have h2 : x l - ((q l : ℝ) + 1 / 2) * r ≤ r / 2 := by linarith
          nlinarith
    _ = (j : ℝ) * r ^ 2 := by simp

private lemma norm_sub_centerJ_le {r : ℝ} (hr : 0 < r) (hj : 1 ≤ j) (q : Fin j → ℤ) {x : E j}
    (hx : x ∈ cubeJ r q) :
    ‖x - centerJ r q‖ ≤ (j : ℝ) * r := by
  have hsq := norm_sub_centerJ_sq_le hr q hx
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsq2 : ‖x - centerJ r q‖ ^ 2 ≤ ((j : ℝ) * r) ^ 2 := by nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg (x - centerJ r q), mul_nonneg (show (0 : ℝ) ≤ j by positivity) hr.le]

private lemma norm_sub_le_of_mem_cubeJ {r : ℝ} (hr : 0 < r) (hj : 1 ≤ j) (q : Fin j → ℤ)
    {x y : E j} (hx : x ∈ cubeJ r q) (hy : y ∈ cubeJ r q) :
    ‖x - y‖ ≤ (j : ℝ) * r := by
  have hsq : ‖x - y‖ ^ 2 ≤ (j : ℝ) * r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ l : Fin j, ‖(x - y) l‖ ^ 2
        ≤ ∑ _l : Fin j, r ^ 2 := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have ⟨hx1, hx2⟩ := (mem_cubeJ_iff hr q x).mp hx l
            have ⟨hy1, hy2⟩ := (mem_cubeJ_iff hr q y).mp hy l
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            nlinarith
      _ = (j : ℝ) * r ^ 2 := by simp
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsq2 : ‖x - y‖ ^ 2 ≤ ((j : ℝ) * r) ^ 2 := by nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg (x - y), mul_nonneg (show (0 : ℝ) ≤ j by positivity) hr.le]

open scoped Pointwise in
private lemma volume_cubeJ {r : ℝ} (hr : 0 < r) (q : Fin j → ℤ) :
    volume (cubeJ r q) = ENNReal.ofReal (r ^ j) * volume (cubeJ (j := j) 1 0) := by
  let shift : E j := WithLp.toLp 2 fun l ↦ (q l : ℝ) * r
  have hshift : cubeJ r q = (fun x : E j ↦ -shift + x) ⁻¹' (r • cubeJ (j := j) 1 0) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
      mem_cubeJ_iff hr, mem_cubeJ_iff zero_lt_one]
    constructor <;> intro h l <;> specialize h l
    · simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul,
        PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, shift]
      refine ⟨mul_nonneg (inv_nonneg.mpr hr.le) (by linarith), ?_⟩
      rw [inv_mul_lt_iff₀ hr]
      linarith
    · simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul,
        PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, shift] at h
      have h1 : 0 ≤ -((q l : ℝ) * r) + x l := by
        have := mul_nonneg hr.le h.1
        rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
      have h2 : -((q l : ℝ) * r) + x l < r := by
        have h2' := h.2
        rwa [inv_mul_lt_iff₀ hr, mul_one] at h2'
      exact ⟨by linarith, by linarith⟩
  rw [hshift, measure_preimage_add, Measure.addHaar_smul, abs_of_pos (pow_pos hr _),
    finrank_euclideanSpace_fin]

private lemma volume_cubeJ_unit_pos : 0 < volume (cubeJ (j := j) 1 0) := by
  let c : E j := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hsub : Metric.ball c (1 / 4) ⊆ cubeJ (j := j) 1 0 := by
    intro x hx
    rw [mem_cubeJ_iff zero_lt_one]
    intro l
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hl : |x l - 1 / 2| < 1 / 4 := by
      have := PiLp.norm_apply_le (x - c) l
      rw [PiLp.sub_apply, Real.norm_eq_abs] at this
      exact this.trans_lt hx
    have ⟨h1, h2⟩ := abs_lt.mp hl
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul]
    exact ⟨by linarith, by linarith⟩
  exact (Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self (by norm_num)⟩).trans_le
    (measure_mono hsub)

private lemma volume_cubeJ_unit_ne_top : volume (cubeJ (j := j) 1 0) ≠ ⊤ := by
  have hsub : cubeJ (j := j) 1 0 ⊆ Metric.closedBall (0 : E j) ((j : ℝ) + 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ l : Fin j, ‖x l‖ ^ 2
          ≤ ∑ _l : Fin j, (1 : ℝ) := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have ⟨h1, h2⟩ := (mem_cubeJ_iff zero_lt_one 0 x).mp hx l
              simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul] at h1 h2
              rw [Real.norm_eq_abs, sq_abs]
              nlinarith
        _ = (j : ℝ) := by simp
        _ ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [norm_nonneg x]
  exact ((isCompact_closedBall (0 : E j) _).measure_lt_top.trans_le' (measure_mono hsub)).ne

private lemma tsum_indicator_ball_centerJ_le {r : ℝ} (hr : 0 < r) (u : E j) :
    ∑' q : Fin j → ℤ,
      Set.indicator {x : E j | ‖x - centerJ r q‖ ≤ ((j : ℝ) + 1) * r} 1 u ≤
      (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) := by
  let S : Finset (Fin j → ℤ) :=
    Fintype.piFinset fun l : Fin j ↦
      Finset.Icc (⌊u l / r - 1 / 2⌋ - ((j : ℤ) + 1)) (⌊u l / r - 1 / 2⌋ + ((j : ℤ) + 1))
  have hsupp : ∀ q : Fin j → ℤ, q ∉ S →
      Set.indicator {x : E j | ‖x - centerJ r q‖ ≤ ((j : ℝ) + 1) * r} (1 : E j → ℝ≥0∞) u = 0 := by
    intro q hq
    apply Set.indicator_of_notMem
    intro hu
    apply hq
    rw [Fintype.mem_piFinset]
    intro l
    rw [Finset.mem_Icc]
    have hl : |u l - ((q l : ℝ) + 1 / 2) * r| ≤ ((j : ℝ) + 1) * r := by
      have h1 := PiLp.norm_apply_le (u - centerJ r q) l
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans hu
    have hdiv : |(u l / r - 1 / 2) - (q l : ℝ)| ≤ (j : ℝ) + 1 := by
      have heq : (u l / r - 1 / 2) - (q l : ℝ) = (u l - ((q l : ℝ) + 1 / 2) * r) / r := by
        field_simp [hr.ne']
        ring
      rw [heq, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      exact hl
    have ⟨hlo, hhi⟩ := abs_le.mp hdiv
    set t : ℝ := u l / r - 1 / 2
    have hf1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hf2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    constructor
    · have hcast : ((⌊t⌋ - ((j : ℤ) + 1) : ℤ) : ℝ) ≤ (q l : ℝ) := by
        push_cast; linarith
      exact_mod_cast hcast
    · have hcast : (q l : ℝ) < ((⌊t⌋ + ((j : ℤ) + 1) + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have hlt : q l < ⌊t⌋ + ((j : ℤ) + 1) + 1 := by exact_mod_cast hcast
      omega
  rw [tsum_eq_sum hsupp]
  calc ∑ q ∈ S, Set.indicator {x : E j | ‖x - centerJ r q‖ ≤ ((j : ℝ) + 1) * r}
        (1 : E j → ℝ≥0∞) u
      ≤ ∑ _q ∈ S, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          by_cases h : u ∈ {x : E j | ‖x - centerJ r q‖ ≤ ((j : ℝ) + 1) * r}
          · simp [h]
          · simp [h]
    _ = (S.card : ℝ≥0∞) := by simp
    _ = (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) := by
          congr 1
          rw [Fintype.card_piFinset]
          calc ∏ l : Fin j, (Finset.Icc (⌊u l / r - 1 / 2⌋ - ((j : ℤ) + 1))
                (⌊u l / r - 1 / 2⌋ + ((j : ℤ) + 1))).card
              = ∏ _l : Fin j, (2 * j + 3) := by
                  refine Finset.prod_congr rfl fun l _ ↦ ?_
                  rw [Int.card_Icc]
                  omega
            _ = (2 * j + 3) ^ j := by simp

private lemma hypDensity_cube_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (Q : OO j) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (q : Fin j → ℤ) {b : E j}
    (hb : b ∈ cubeJ r q) :
    hypDensity c r Q w ρ (centerJ r q) ≤
      Real.exp (c * (j : ℝ)) * hypDensity (c / 2) r Q w ρ b := by
  unfold hypDensity
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
  rw [← integral_const_mul]
  refine integral_mono (integrable_hypDensity_ker hc.le r Q w ρ (centerJ r q))
    ((integrable_hypDensity_ker (by positivity) r Q w ρ b).const_mul _) fun z ↦ ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set v : E j := tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1
  have htri : ‖b - v‖ ≤ ‖b - centerJ r q‖ + ‖centerJ r q - v‖ :=
    norm_sub_le_norm_sub_add_norm_sub b (centerJ r q) v
  have hsq : ‖b - v‖ ^ 2 ≤ 2 * ‖b - centerJ r q‖ ^ 2 + 2 * ‖centerJ r q - v‖ ^ 2 := by
    have h1 : 0 ≤ (‖b - centerJ r q‖ - ‖centerJ r q - v‖) ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (b - v), norm_nonneg (b - centerJ r q), norm_nonneg (centerJ r q - v)]
  have hbc : ‖b - centerJ r q‖ ^ 2 ≤ (j : ℝ) * r ^ 2 := norm_sub_centerJ_sq_le hr q hb
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hnum : -c * ‖centerJ r q - v‖ ^ 2 ≤
      c * (j : ℝ) * r ^ 2 + -(c / 2) * ‖b - v‖ ^ 2 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hnum hr2.le
  rw [add_div, mul_div_cancel_right₀ _ hr2.ne'] at hdiv
  exact hdiv

/-! ### AM-GM, `Ftr` continuity, and `M_sup` measurability -/

private lemma ennreal_mul_le_amgm {α : ℝ} (hα : 0 < α) (a b : ℝ≥0∞) :
    a * b ≤ ENNReal.ofReal (α / 2) * a ^ 2 + ENNReal.ofReal (α⁻¹ / 2) * b ^ 2 := by
  by_cases ha : a = ⊤
  · subst ha
    by_cases hb : b = 0
    · simp [hb]
    · have h1 : ENNReal.ofReal (α / 2) ≠ 0 := by positivity
      simp [ENNReal.top_pow (by norm_num : 2 ≠ 0), ENNReal.mul_top h1]
  · by_cases hb : b = ⊤
    · subst hb
      by_cases ha0 : a = 0
      · simp [ha0]
      · have h2 : ENNReal.ofReal (α⁻¹ / 2) ≠ 0 := by positivity
        simp [ENNReal.top_pow (by norm_num : 2 ≠ 0), ENNReal.mul_top h2]
    · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsq : 0 ≤ (Real.sqrt (α / 2) * a.toReal - Real.sqrt (α⁻¹ / 2) * b.toReal) ^ 2 :=
        sq_nonneg _
      have h1 : Real.sqrt (α / 2) ^ 2 = α / 2 := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (α⁻¹ / 2) ^ 2 = α⁻¹ / 2 := Real.sq_sqrt (by positivity)
      have h3 : 2 * (Real.sqrt (α / 2) * Real.sqrt (α⁻¹ / 2)) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : α / 2 * (α⁻¹ / 2) = (1 / 2) ^ 2 := by field_simp; try norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
        ring
      have hexp : (Real.sqrt (α / 2) * a.toReal - Real.sqrt (α⁻¹ / 2) * b.toReal) ^ 2 =
          α / 2 * a.toReal ^ 2 + α⁻¹ / 2 * b.toReal ^ 2 - a.toReal * b.toReal := by
        calc (Real.sqrt (α / 2) * a.toReal - Real.sqrt (α⁻¹ / 2) * b.toReal) ^ 2
            = Real.sqrt (α / 2) ^ 2 * a.toReal ^ 2 + Real.sqrt (α⁻¹ / 2) ^ 2 * b.toReal ^ 2 -
                (2 * (Real.sqrt (α / 2) * Real.sqrt (α⁻¹ / 2))) * (a.toReal * b.toReal) := by ring
          _ = α / 2 * a.toReal ^ 2 + α⁻¹ / 2 * b.toReal ^ 2 - a.toReal * b.toReal := by
              rw [h1, h2, h3, one_mul]
      linarith

private lemma amgm_combine {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Real.sqrt (Y / X) / 2 * X + (Real.sqrt (Y / X))⁻¹ / 2 * Y = Real.sqrt (X * Y) := by
  have h1 : Real.sqrt (Y / X) * X = Real.sqrt (X * Y) := by
    calc Real.sqrt (Y / X) * X = Real.sqrt (Y / X) * Real.sqrt (X ^ 2) := by
          rw [Real.sqrt_sq hX.le]
      _ = Real.sqrt (Y / X * X ^ 2) := (Real.sqrt_mul (div_pos hY hX).le _).symm
      _ = Real.sqrt (X * Y) := by
          congr 1
          field_simp
  have h2 : (Real.sqrt (Y / X))⁻¹ * Y = Real.sqrt (X * Y) := by
    calc (Real.sqrt (Y / X))⁻¹ * Y = Real.sqrt (X / Y) * Real.sqrt (Y ^ 2) := by
          rw [Real.sqrt_sq hY.le, ← Real.sqrt_inv, inv_div]
      _ = Real.sqrt (X / Y * Y ^ 2) := (Real.sqrt_mul (div_pos hX hY).le _).symm
      _ = Real.sqrt (X * Y) := by
          congr 1
          field_simp
  linarith

private lemma sqrt_rpow {r : ℝ} (hr : 0 < r) (x : ℝ) : Real.sqrt (r ^ x) = r ^ (x / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
  congr 1
  ring

private lemma ennreal_tsum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑' a, ∑ i ∈ s, f i a = ∑ i ∈ s, ∑' a, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi, ENNReal.tsum_add, ih]

private lemma lintegral_finsetSum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi, lintegral_add_measure, ih]

private lemma norm_charFun_le {n : ℕ} (ν : Measure (E n)) [IsFiniteMeasure ν] (ξ : E n) :
    ‖charFun ν ξ‖ ≤ (ν univ).toReal := by
  exact MeasureTheory.norm_charFun_le ξ

private lemma continuous_Ftr_B (M : ℕ) (lam : ℝ) {r : ℝ} (hr : 0 < r)
    (μ : Measure (Z k (j + 1))) [IsFiniteMeasure μ] (w : Mat k j) (y : E (j + 1)) :
    Continuous fun B : E k ↦ Ftr M lam r μ (stack B w) y := by
  have hW_eq : (fun ξ : E (j + 1) ↦
      gM M (r ^ 2 * ‖ξ‖ ^ 2 / 2) *
        (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2))) = gtr M lam r 1 := by
    ext ξ; simp [gtr, gfull, slo, rot_one]
  have ⟨hW_int, hW_cont⟩ := la_int_gtr (j := j) M lam hr 1
  rw [← hW_eq] at hW_int hW_cont
  have hchar_cont_B : ∀ ξ : E (j + 1),
      Continuous fun B : E k ↦ charFun (μ.map (PA (stack B w))) ξ := by
    intro ξ
    have hrw : ∀ B : E k, charFun (μ.map (PA (stack B w))) ξ =
        ∫ z, Complex.exp ((inner ℝ (PA (stack B w) z) ξ : ℝ) * Complex.I) ∂μ := fun B ↦ by
      rw [charFun_apply, integral_map (cont_PA _).measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    simp_rw [hrw]
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro B
      have hPA := la_cont_PA (k := k) (m := j + 1)
        (A := fun _ : Z k (j + 1) ↦ stack B w) (z := id) continuous_const continuous_id
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · intro B; exact ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I]
    · exact ae_of_all _ fun z ↦ by
        have hPA := la_cont_PA (k := k) (m := j + 1)
          (A := fun B : E k ↦ stack B w) (z := fun _ ↦ z)
          (la_cont_stack continuous_id continuous_const) continuous_const
        fun_prop
  unfold Ftr
  refine continuous_of_dominated
    (bound := fun ξ ↦ (μ univ).toReal * |gM M (r ^ 2 * ‖ξ‖ ^ 2 / 2) *
      (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2))|)
    ?_ ?_ (hW_int.norm.const_mul _) ?_
  · intro B
    haveI : IsFiniteMeasure (μ.map (PA (stack B w))) := Measure.isFiniteMeasure_map _ _
    exact (la_int_F (μ.map (PA (stack B w))) hW_int hW_cont y).aestronglyMeasurable
  · intro B
    refine ae_of_all _ fun ξ ↦ ?_
    haveI : IsFiniteMeasure (μ.map (PA (stack B w))) := Measure.isFiniteMeasure_map _ _
    have h1 : ‖charFun (μ.map (PA (stack B w))) ξ‖ ≤ (μ univ).toReal := by
      have := norm_charFun_le (μ.map (PA (stack B w))) ξ
      rwa [Measure.map_apply (cont_PA _).measurable
        MeasurableSet.univ] at this
    have h2 : ‖Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)‖ = 1 := la_norm_e _
    rw [norm_mul, norm_mul, h2, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · exact ae_of_all _ fun ξ ↦
      ((hchar_cont_B ξ).mul continuous_const).mul continuous_const

/-- Supremum of `‖Ftr‖ₑ` over the `j r`-neighborhood of the cube center `centerJ r q`. -/
private noncomputable def M_sup (M : ℕ) (lam r : ℝ) (ρ : Measure (Z k (j + 1)))
    (Q : OO j) (w : Mat k j) (q : Fin j → ℤ) (B : E k) : ℝ≥0∞ :=
  ⨆ y ∈ {y : E (j + 1) | ‖tailE y - centerJ r q‖ ≤ (j : ℝ) * r},
    ‖Ftr M lam r (ρ.map (rotZ Q)) (stack B w) y‖ₑ

private lemma measurable_M_sup (M : ℕ) (lam : ℝ) {r : ℝ} (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (Q : OO j) (w : Mat k j) (q : Fin j → ℤ) :
    Measurable (M_sup M lam r ρ Q w q) := by
  haveI : IsFiniteMeasure (ρ.map (rotZ Q)) := Measure.isFiniteMeasure_map _ _
  apply measurable_of_Ioi
  intro c
  have hpre : M_sup M lam r ρ Q w q ⁻¹' Set.Ioi c =
      ⋃ y ∈ {y : E (j + 1) | ‖tailE y - centerJ r q‖ ≤ (j : ℝ) * r},
        {B : E k | c < ‖Ftr M lam r (ρ.map (rotZ Q)) (stack B w) y‖ₑ} := by
    ext B
    simp [M_sup, lt_iSup_iff]
  rw [hpre]
  exact (isOpen_biUnion fun y _ ↦
    isOpen_Ioi.preimage ((continuous_Ftr_B M lam hr (ρ.map (rotZ Q)) w y).enorm)).measurableSet

private lemma iSup_biSup_sq {α : Type*} (s : Set α) (f : α → ℝ≥0∞) :
    (⨆ y ∈ s, f y) ^ 2 = ⨆ y ∈ s, (f y) ^ 2 := by
  apply le_antisymm
  · rw [sq, ENNReal.iSup_mul]
    refine iSup_le fun y ↦ ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun hy ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun y' ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hy' ↦ ?_
    rcases le_total (f y) (f y') with h | h
    · calc f y * f y' ≤ f y' * f y' := mul_le_mul_left h _
        _ = (f y') ^ 2 := (sq _).symm
        _ ≤ ⨆ z ∈ s, (f z) ^ 2 := le_biSup (fun z ↦ (f z) ^ 2) hy'
    · calc f y * f y' ≤ f y * f y := mul_le_mul_right h _
        _ = (f y) ^ 2 := (sq _).symm
        _ ≤ ⨆ z ∈ s, (f z) ^ 2 := le_biSup (fun z ↦ (f z) ^ 2) hy
  · refine iSup₂_le fun y hy ↦ ?_
    exact pow_le_pow_left' (le_biSup f hy) 2

private lemma M_sup_sq_eq (M : ℕ) (lam r : ℝ) (ρ : Measure (Z k (j + 1)))
    (Q : OO j) (w : Mat k j) (q : Fin j → ℤ) (B : E k) :
    (M_sup M lam r ρ Q w q B) ^ 2 =
      ⨆ y ∈ {y : E (j + 1) | ‖tailE y - centerJ r q‖ ≤ (j : ℝ) * r},
        ENNReal.ofReal (‖Ftr M lam r (ρ.map (rotZ Q)) (stack B w) y‖ ^ 2) := by
  rw [M_sup, iSup_biSup_sq]
  congr 1; ext y; congr 1; ext _
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-! ### Enlarged slabs and listed cubes -/

private lemma finKernel {d h C R : ℝ} {N : ℕ} {ρ : Fin N → Measure (Z k (j + 1))}
    {σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))}
    (hD : LAData d h C R ρ σ) (i : Fin N) : ProbabilityTheory.IsFiniteKernel (σ i) :=
  ⟨⟨1, ENNReal.one_lt_top, fun A ↦ (Finset.single_le_sum (f := fun l ↦ σ l A univ)
    (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans (hD.mass A)⟩⟩

/-- The kernel mass of a measurable section is measurable. -/
private lemma measurable_sec {X : Type*} [MeasurableSpace X]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] {A : X → Mat k (j + 1)} (hA : Measurable A)
    {S : Set (X × Z k (j + 1))} (hS : MeasurableSet S) :
    Measurable fun x ↦ σ (A x) {z | (x, z) ∈ S} :=
  ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := σ.comap A hA) hS

private lemma measurable_cell_sec {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (r : ℝ) {Q : X → OO j} {A : X → Mat k (j + 1)}
    (hQ : Continuous Q) (hA : Continuous A) (q : Fin j → ℤ) :
    Measurable fun x ↦ σ (A x) {z | cellJ r (tailE (rot (Q x) (PA (A x) z))) = q} := by
  have hc : Continuous fun u : X × Z k (j + 1) ↦ tailE (rot (Q u.1) (PA (A u.1) u.2)) :=
    la_cont_tail (la_cont_rot (hQ.comp continuous_fst)
      (la_cont_PA (hA.comp continuous_fst) continuous_snd))
  exact measurable_sec σ hA.measurable
    (((measurable_cellJ r).comp hc.measurable) (measurableSet_singleton q))

private noncomputable def slabBig
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (r : ℝ) (Q : OO j) (w : Mat k j) (q : Fin j → ℤ) : ℝ≥0∞ :=
  ∫⁻ B in boxE k √((j : ℝ) + 1),
    σ (backMat Q w B)
      {z | ‖tailE (rot Q (PA (backMat Q w B) z)) - centerJ r q‖ ≤ ((j : ℝ) + 1) * r}

private def listedAll {N : ℕ}
    (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (a r : ℝ) (Q : OO j) (w : Mat k j) : Set (Fin j → ℤ) :=
  {q | ENNReal.ofReal (r ^ a) ≤ ∑ i, slabBig (σ i) r Q w q}

private lemma mem_listedAll_of_denseQ (hj : 1 ≤ j) {a r : ℝ} (hr : 0 < r)
    {N : ℕ} (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (i : Fin N) (Q : OO j) (w : Mat k j) (B : E k) (z : Z k (j + 1)) (q : Fin j → ℤ)
    (hd : Q ∈ denseQ (σ i) a r (backMat Q w B, z))
    (hq : cellJ r (tailE (rot Q (PA (backMat Q w B) z))) = q) :
    q ∈ listedAll σ a r Q w := by
  have h1 : ENNReal.ofReal (r ^ a) ≤
      slab (σ i) r Q w (tailE (rot Q (PA (backMat Q w B) z))) := by
    simpa [denseQ, lowRows_rotMat_backMat] using hd
  have hxc : ‖tailE (rot Q (PA (backMat Q w B) z)) - centerJ r q‖ ≤ (j : ℝ) * r :=
    norm_sub_centerJ_le hr hj q hq
  have h2 : slab (σ i) r Q w (tailE (rot Q (PA (backMat Q w B) z))) ≤
      slabBig (σ i) r Q w q := by
    unfold slab slabBig boxE
    refine lintegral_mono fun B' ↦ measure_mono fun z' hz' ↦ ?_
    simp only [Set.mem_setOf_eq] at hz' ⊢
    calc ‖tailE (rot Q (PA (backMat Q w B') z')) - centerJ r q‖
        ≤ ‖tailE (rot Q (PA (backMat Q w B') z')) - tailE (rot Q (PA (backMat Q w B) z))‖ +
            ‖tailE (rot Q (PA (backMat Q w B) z)) - centerJ r q‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ r + (j : ℝ) * r := add_le_add hz' hxc
      _ = ((j : ℝ) + 1) * r := by ring
  exact h1.trans (h2.trans (Finset.single_le_sum (f := fun l ↦ slabBig (σ l) r Q w q) (fun _ _ ↦ zero_le)
    (Finset.mem_univ i)))

private lemma vol_arith {r a : ℝ} (hr : 0 < r) {V₁ V₂ : ℝ≥0∞} (h1 : V₁ ≠ ⊤) (h2 : V₂ ≠ ⊤)
    (n l : ℕ) :
    ENNReal.ofReal (r ^ (-a)) * (ENNReal.ofReal (r ^ l) * V₁ * ((n : ℝ≥0∞) * V₂)) =
      ENNReal.ofReal (V₁.toReal * (n : ℝ) * V₂.toReal * r ^ ((l : ℝ) - a)) := by
  obtain ⟨v₁, hv1, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ V₁ = ENNReal.ofReal v :=
    ⟨V₁.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h1).symm⟩
  obtain ⟨v₂, hv2, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ V₂ = ENNReal.ofReal v :=
    ⟨V₂.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h2).symm⟩
  rw [ENNReal.toReal_ofReal hv1, ENNReal.toReal_ofReal hv2, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_sub hr, Real.rpow_neg hr.le, Real.rpow_natCast]
  ring

private lemma volume_listed_cubes_le {d h C R a r : ℝ} (hr : 0 < r)
    {N : ℕ} {ρ : Fin N → Measure (Z k (j + 1))}
    {σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))}
    (hD : LAData d h C R ρ σ) (Q : OO j) (w : Mat k j) :
    volume (⋃ q ∈ listedAll σ a r Q w, cubeJ r q) ≤
      ENNReal.ofReal ((volume (cubeJ (j := j) 1 0)).toReal *
        (((2 * j + 3) ^ j : ℕ) : ℝ) *
        (volume (boxE k √((j : ℝ) + 1))).toReal * r ^ ((j : ℝ) - a)) := by
  have hfinK : ∀ i, ProbabilityTheory.IsFiniteKernel (σ i) := finKernel hD
  classical
  set L := listedAll σ a r Q w
  let T : (Fin j → ℤ) → Set (E j) := fun q ↦ if q ∈ L then cubeJ r q else ∅
  have hU : (⋃ q ∈ L, cubeJ r q) = ⋃ q, T q := by
    ext x
    simp only [Set.mem_iUnion, T]
    constructor
    · rintro ⟨q, hq, hx⟩; exact ⟨q, by simpa [hq] using hx⟩
    · rintro ⟨q, hx⟩; by_cases hq : q ∈ L <;> simp [hq] at hx; exact ⟨q, hq, hx⟩
  have hT_meas : ∀ q, MeasurableSet (T q) := fun q ↦ by
    dsimp [T]; split_ifs; exact measurableSet_cubeJ r q; exact MeasurableSet.empty
  have hT_disj : Pairwise (Disjoint on T) := fun q₁ q₂ hne ↦ by
    dsimp [Function.onFun, T]
    split_ifs
    · exact pairwise_disjoint_cubeJ r hne
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have hvolU : volume (⋃ q ∈ L, cubeJ r q) =
      ∑' q : Fin j → ℤ, L.indicator (fun _ ↦ ENNReal.ofReal (r ^ j) *
        volume (cubeJ (j := j) 1 0)) q := by
    rw [hU, measure_iUnion hT_disj hT_meas]
    congr 1; ext q
    by_cases hq : q ∈ L
    · simp [T, hq, volume_cubeJ hr]
    · simp [T, hq]
  have hsum_slab : ∑' q : Fin j → ℤ, ∑ i, slabBig (σ i) r Q w q ≤
      (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) * volume (boxE k √((j : ℝ) + 1)) := by
    rw [ennreal_tsum_finset_sum]
    have hcont_back : Continuous fun B : E k ↦ backMat Q w B :=
      la_cont_rotMat continuous_const (la_cont_stack continuous_id continuous_const)
    have hstep : ∀ i : Fin N, ∑' q : Fin j → ℤ, slabBig (σ i) r Q w q ≤
        (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) *
          ∫⁻ B in boxE k √((j : ℝ) + 1), σ i (backMat Q w B) univ := by
      intro i
      haveI := hfinK i
      have hmeas_q : ∀ q : Fin j → ℤ,
          Measurable fun B : E k ↦ σ i (backMat Q w B)
            {z | ‖tailE (rot Q (PA (backMat Q w B) z)) - centerJ r q‖ ≤ ((j : ℝ) + 1) * r} := by
        intro q
        have h1 : Continuous fun p : E k × Z k (j + 1) ↦
            tailE (rot Q (PA (backMat Q w p.1) p.2)) :=
          la_cont_tail (la_cont_rot continuous_const
            (la_cont_PA (hcont_back.comp continuous_fst) continuous_snd))
        exact measurable_sec (σ i) hcont_back.measurable
          (isClosed_le (h1.sub continuous_const).norm continuous_const).measurableSet
      unfold slabBig
      rw [← lintegral_tsum fun q ↦ (hmeas_q q).aemeasurable]
      rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
      refine lintegral_mono fun B ↦ ?_
      have hmeas_ball : ∀ q : Fin j → ℤ,
          MeasurableSet {z : Z k (j + 1) |
            ‖tailE (rot Q (PA (backMat Q w B) z)) - centerJ r q‖ ≤ ((j : ℝ) + 1) * r} := by
        intro q
        exact (isClosed_le ((la_cont_tail (la_cont_rot continuous_const
          (cont_PA _))).sub continuous_const).norm
          continuous_const).measurableSet
      calc ∑' q : Fin j → ℤ, σ i (backMat Q w B)
            {z | ‖tailE (rot Q (PA (backMat Q w B) z)) - centerJ r q‖ ≤ ((j : ℝ) + 1) * r}
          = ∑' q : Fin j → ℤ, ∫⁻ z,
              {z | ‖tailE (rot Q (PA (backMat Q w B) z)) - centerJ r q‖ ≤ ((j : ℝ) + 1) * r}.indicator
                1 z ∂(σ i (backMat Q w B)) := by
              congr 1; ext q; exact (lintegral_indicator_one (hmeas_ball q)).symm
        _ = ∫⁻ z, ∑' q : Fin j → ℤ,
              {z | ‖tailE (rot Q (PA (backMat Q w B) z)) - centerJ r q‖ ≤ ((j : ℝ) + 1) * r}.indicator
                1 z ∂(σ i (backMat Q w B)) :=
              (lintegral_tsum fun q ↦ (measurable_const.indicator (hmeas_ball q)).aemeasurable).symm
        _ ≤ ∫⁻ _z, (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) ∂(σ i (backMat Q w B)) := by
              refine lintegral_mono fun z ↦ ?_
              exact tsum_indicator_ball_centerJ_le hr (tailE (rot Q (PA (backMat Q w B) z)))
        _ = (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) * σ i (backMat Q w B) univ := lintegral_const _
    calc ∑ i, ∑' q : Fin j → ℤ, slabBig (σ i) r Q w q
        ≤ ∑ i, (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) *
            ∫⁻ B in boxE k √((j : ℝ) + 1), σ i (backMat Q w B) univ :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) *
            ∑ i, ∫⁻ B in boxE k √((j : ℝ) + 1), σ i (backMat Q w B) univ :=
          (Finset.mul_sum _ _ _).symm
      _ = (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) *
            ∫⁻ B in boxE k √((j : ℝ) + 1), ∑ i, σ i (backMat Q w B) univ := by
          congr 1
          exact (lintegral_finsetSum _ fun i _ ↦
            (ProbabilityTheory.Kernel.measurable_coe (σ i) MeasurableSet.univ).comp
              hcont_back.measurable).symm
      _ ≤ (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) * ∫⁻ _B in boxE k √((j : ℝ) + 1), 1 := by
          refine mul_le_mul_right (lintegral_mono fun B ↦ hD.mass (backMat Q w B)) _
      _ = (((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) * volume (boxE k √((j : ℝ) + 1)) := by
          rw [setLIntegral_one]
  have hra_pos : 0 < r ^ a := Real.rpow_pos_of_pos hr a
  have hmul : ENNReal.ofReal (r ^ a) * volume (⋃ q ∈ L, cubeJ r q) ≤
      ENNReal.ofReal (r ^ j) * volume (cubeJ (j := j) 1 0) *
        ((((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) * volume (boxE k √((j : ℝ) + 1))) := by
    rw [hvolU, ← ENNReal.tsum_mul_left]
    calc ∑' q : Fin j → ℤ, ENNReal.ofReal (r ^ a) *
          L.indicator (fun _ ↦ ENNReal.ofReal (r ^ j) * volume (cubeJ (j := j) 1 0)) q
        = ENNReal.ofReal (r ^ j) * volume (cubeJ (j := j) 1 0) *
            ∑' q : Fin j → ℤ, L.indicator (fun _ ↦ ENNReal.ofReal (r ^ a)) q := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext q
            by_cases hq : q ∈ L <;> simp [hq, mul_comm]
      _ ≤ ENNReal.ofReal (r ^ j) * volume (cubeJ (j := j) 1 0) *
            ∑' q : Fin j → ℤ, ∑ i, slabBig (σ i) r Q w q := by
            refine mul_le_mul_right (ENNReal.tsum_le_tsum fun q ↦ ?_) _
            by_cases hq : q ∈ L
            · rw [Set.indicator_of_mem hq]
              exact hq
            · simp [hq]
      _ ≤ ENNReal.ofReal (r ^ j) * volume (cubeJ (j := j) 1 0) *
            ((((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) * volume (boxE k √((j : ℝ) + 1))) :=
          mul_le_mul_right hsum_slab _
  have hinv : ENNReal.ofReal (r ^ (-a)) * ENNReal.ofReal (r ^ a) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc volume (⋃ q ∈ L, cubeJ r q)
      = ENNReal.ofReal (r ^ (-a)) * (ENNReal.ofReal (r ^ a) * volume (⋃ q ∈ L, cubeJ r q)) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (r ^ (-a)) *
          (ENNReal.ofReal (r ^ j) * volume (cubeJ (j := j) 1 0) *
            ((((2 * j + 3) ^ j : ℕ) : ℝ≥0∞) * volume (boxE k √((j : ℝ) + 1)))) :=
        mul_le_mul_right hmul _
    _ = ENNReal.ofReal ((volume (cubeJ (j := j) 1 0)).toReal *
          (((2 * j + 3) ^ j : ℕ) : ℝ) *
          (volume (boxE k √((j : ℝ) + 1))).toReal * r ^ ((j : ℝ) - a)) := by
        exact vol_arith hr volume_cubeJ_unit_ne_top (volume_boxE_ne_top _) _ _

/-! ### First factor (angular estimate) -/

private lemma la_tr_first_factor (hj : 1 ≤ j) {d h C R : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ (j : ℝ) - 1 / 2) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))),
      LAData d h C R ρ σ → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∫⁻ Q, ∫⁻ A in box k (j + 1) 1,
          ∑ i : Fin N, ∑' q : Fin j → ℤ,
            (σ i A {z | cellJ r (tailE (rot Q (PA A z))) = q}) ^ 2
          ∂volume ∂haarO (j + 1) ≤ ENNReal.ofReal (K₁ * r ^ h) := by
  obtain ⟨C_ang, hAng⟩ := angular (j := j) hj (h := h) (C := max C 1) (C₀ := (j : ℝ)) h0 h1
  let V_box : ℝ := (volume (box k (j + 1) 1)).toReal
  have hV_pos : 0 < V_box :=
    ENNReal.toReal_pos (volume_box_pos zero_lt_one).ne' (volume_box_ne_top 1)
  let K₁ : ℝ := V_box * max C_ang 1
  refine ⟨K₁, mul_pos hV_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
    fun N ρ σ hD r hr hr1 ↦ ?_⟩
  have hfinK : ∀ i, ProbabilityTheory.IsFiniteKernel (σ i) := finKernel hD
  -- Measurability of the integrand in (Q, A) for swapping integrals
  have hmeas_QA : Measurable fun p : OO j × Mat k (j + 1) ↦
      ∑ i : Fin N, ∑' q : Fin j → ℤ,
        (σ i p.2 {z | cellJ r (tailE (rot p.1 (PA p.2 z))) = q}) ^ 2 := by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    haveI := hfinK i
    refine measurable_tsum' fun q ↦ ?_
    exact (measurable_cell_sec (σ i) r continuous_fst continuous_snd q).pow_const 2
  rw [lintegral_lintegral_swap hmeas_QA.aemeasurable]
  -- Bound the inner Q-integral for each fixed A
  have hinner : ∀ A : Mat k (j + 1),
      ∫⁻ Q, ∑ i : Fin N, ∑' q : Fin j → ℤ,
        (σ i A {z | cellJ r (tailE (rot Q (PA A z))) = q}) ^ 2 ∂haarO (j + 1) ≤
        ENNReal.ofReal (max C_ang 1 * r ^ h) := by
    intro A
    let νi : Fin N → Measure (E (j + 1)) := fun i ↦ (σ i A).map (PA A)
    let ν : Measure (E (j + 1)) := (∑ i, σ i A).map (PA A)
    have hν_eq : ν = ∑ i, νi i := by
      ext s hs
      rw [Measure.map_apply (cont_PA _).measurable hs,
        Measure.finsetSum_apply, Measure.finsetSum_apply]
      congr 1; ext i
      exact (Measure.map_apply (cont_PA _).measurable hs).symm
    have hν_univ : ν univ ≤ 1 := by
      rw [Measure.map_apply (cont_PA _).measurable MeasurableSet.univ]
      simpa using hD.mass A
    haveI : IsFiniteMeasure ν := ⟨hν_univ.trans_lt ENNReal.one_lt_top⟩
    have hν_frost : Frost ν h (max C 1) := by
      intro x t ht
      refine (hD.frost' A x t ht).trans ?_
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg ht.le h)
    have hν_mass : ν univ ≤ ENNReal.ofReal (max C 1) :=
      hν_univ.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right C 1))
    have hpt : ∀ Q : OO j,
        ∑ i : Fin N, ∑' q : Fin j → ℤ,
          (σ i A {z | cellJ r (tailE (rot Q (PA A z))) = q}) ^ 2 ≤
          ∫⁻ y, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} ∂ν := by
      intro Q
      let T : (Fin j → ℤ) → Set (E (j + 1)) := fun q ↦ {y | cellJ r (tailE (rot Q y)) = q}
      have hT_meas : ∀ q, MeasurableSet (T q) := fun q ↦
        ((measurable_cellJ r).comp
          (la_cont_tail (cont_rot _)).measurable)
          (measurableSet_singleton q)
      have hT_disj : Pairwise (Disjoint on T) := fun q₁ q₂ hne ↦
        Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hT_univ : (⋃ q, T q) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun y ↦ Set.mem_iUnion.mpr ⟨cellJ r (tailE (rot Q y)), rfl⟩
      have hle_i : ∀ i : Fin N,
          ∑' q : Fin j → ℤ, (σ i A {z | cellJ r (tailE (rot Q (PA A z))) = q}) ^ 2 ≤
            ∫⁻ y, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} ∂(νi i) := by
        intro i
        have hsq_eq : ∀ q, σ i A {z | cellJ r (tailE (rot Q (PA A z))) = q} = νi i (T q) :=
          fun q ↦ (Measure.map_apply (cont_PA _).measurable
            (hT_meas q)).symm
        calc ∑' q : Fin j → ℤ, (σ i A {z | cellJ r (tailE (rot Q (PA A z))) = q}) ^ 2
            = ∑' q : Fin j → ℤ, ∫⁻ _y in T q, νi i (T q) ∂(νi i) := by
                congr 1; ext q
                rw [hsq_eq q, setLIntegral_const, sq]
          _ ≤ ∑' q : Fin j → ℤ,
                ∫⁻ y in T q, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} ∂(νi i) := by
                refine ENNReal.tsum_le_tsum fun q ↦ ?_
                refine lintegral_mono_ae (ae_restrict_of_forall_mem (hT_meas q) fun y hy ↦ ?_)
                have hsub : T q ⊆ {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} := by
                  intro y' hy'
                  simp only [Set.mem_setOf_eq]
                  have hlin : tailE (rot Q (y - y')) = tailE (rot Q y) - tailE (rot Q y') := by
                    rw [rot_eq_orthIso, map_sub, tailE_sub]; rfl
                  rw [hlin]
                  exact norm_sub_le_of_mem_cubeJ hr hj q hy hy'
                calc νi i (T q) ≤ ν (T q) := by
                        rw [hν_eq]
                        exact la_le_sum νi i (T q)
                  _ ≤ ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} := measure_mono hsub
          _ = ∫⁻ y in ⋃ q, T q, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} ∂(νi i) :=
                (lintegral_iUnion hT_meas hT_disj _).symm
          _ = ∫⁻ y, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} ∂(νi i) := by
                rw [hT_univ, Measure.restrict_univ]
      calc ∑ i : Fin N, ∑' q : Fin j → ℤ,
            (σ i A {z | cellJ r (tailE (rot Q (PA A z))) = q}) ^ 2
          ≤ ∑ i : Fin N, ∫⁻ y, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} ∂(νi i) :=
            Finset.sum_le_sum fun i _ ↦ hle_i i
        _ = ∫⁻ y, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} ∂ν := by
            rw [hν_eq, lintegral_finsetSum_measure']
    have hmeas_Qy : Measurable fun p : OO j × E (j + 1) ↦
        ν {y' | ‖tailE (rot p.1 (p.2 - y'))‖ ≤ (j : ℝ) * r} := by
      have hc : Continuous fun t : (OO j × E (j + 1)) × E (j + 1) ↦
          tailE (rot t.1.1 (t.1.2 - t.2)) :=
        la_cont_tail (la_cont_rot (continuous_fst.comp continuous_fst)
          ((continuous_snd.comp continuous_fst).sub continuous_snd))
      exact measurable_measure_prodMk_left
        (isClosed_le hc.norm (continuous_const (y := (j : ℝ) * r))).measurableSet
    calc ∫⁻ Q, ∑ i : Fin N, ∑' q : Fin j → ℤ,
          (σ i A {z | cellJ r (tailE (rot Q (PA A z))) = q}) ^ 2 ∂haarO (j + 1)
        ≤ ∫⁻ Q, ∫⁻ y, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} ∂ν ∂haarO (j + 1) :=
          lintegral_mono hpt
      _ = ∫⁻ y, ∫⁻ Q, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ (j : ℝ) * r} ∂haarO (j + 1) ∂ν :=
          lintegral_lintegral_swap hmeas_Qy.aemeasurable
      _ ≤ ∫⁻ _y, ENNReal.ofReal (max C_ang 1 * r ^ h) ∂ν := by
          refine lintegral_mono fun y ↦ ?_
          have hha : haarO (j + 1) Set.univ ≤ ENNReal.ofReal 1 := by
            simp [measure_univ]
          have hA := hAng ν hν_frost hν_mass y r 1 hr hr1 zero_lt_one le_rfl
            Set.univ MeasurableSet.univ hha
          rw [Measure.restrict_univ, Real.one_rpow, mul_one] at hA
          exact hA.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left C_ang 1) (Real.rpow_nonneg hr.le h)))
      _ = ENNReal.ofReal (max C_ang 1 * r ^ h) * ν univ := lintegral_const _
      _ ≤ ENNReal.ofReal (max C_ang 1 * r ^ h) * 1 := mul_le_mul_right hν_univ _
      _ = ENNReal.ofReal (max C_ang 1 * r ^ h) := mul_one _
  calc ∫⁻ A in box k (j + 1) 1, ∫⁻ Q, ∑ i : Fin N, ∑' q : Fin j → ℤ,
        (σ i A {z | cellJ r (tailE (rot Q (PA A z))) = q}) ^ 2 ∂haarO (j + 1) ∂volume
      ≤ ∫⁻ _A in box k (j + 1) 1, ENNReal.ofReal (max C_ang 1 * r ^ h) ∂volume :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (max C_ang 1 * r ^ h) * volume (box k (j + 1) 1) := setLIntegral_const _ _
    _ = ENNReal.ofReal (K₁ * r ^ h) := by
        rw [← ENNReal.ofReal_toReal (volume_box_ne_top (k := k) (m := j + 1) 1),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [K₁, V_box]
        ring

/-! ### Second factor (transverse estimate + `hypDensity_sq`) -/

private lemma la_tr_second_factor (hk : 1 ≤ k) (hj : 1 ≤ j) (M : ℕ)
    {d h C R lam : ℝ} (a : ℝ) (hd : (j : ℝ) + 1 < d) (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))),
      LAData d h C R ρ σ → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∫⁻ Q, ∫⁻ w in box k j √((j : ℝ) + 1), ∫⁻ B in boxE k √((j : ℝ) + 1),
          ∑ i : Fin N, ∑' q : Fin j → ℤ,
            (listedAll σ a r Q w).indicator (fun q ↦ (M_sup M lam r (ρ i) Q w q B) ^ 2) q
          ∂volume ∂volume ∂haarO (j + 1) ≤
            ENNReal.ofReal (K₂ * r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam -
              ((j : ℝ) + a) / 2)) := by
  let b₀ : ℝ := √((j : ℝ) + 1)
  have hb₀ : 0 < b₀ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨C_tr, c, hc, hTr⟩ :=
    transverse (k := k) (j := j) hk hj M (d := d) (C := C) (R := R) (lam := lam) (b₀ := b₀)
      hd hl0 hl1 hb₀
  obtain ⟨C_hd, hHd⟩ :=
    hypDensity_sq (k := k) (j := j) hk hj (d := d) (C := C) (R := R) (c := c / 2) (b₀ := b₀)
      (by linarith) (by linarith) hb₀
  let C_tr' : ℝ := max C_tr 1
  let C_hd' : ℝ := max C_hd 1
  have hCtr_pos : 0 < C_tr' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hChd_pos : 0 < C_hd' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let v_unit : ℝ := (volume (cubeJ (j := j) 1 0)).toReal
  have hv_pos : 0 < v_unit :=
    ENNReal.toReal_pos (volume_cubeJ_unit_pos (j := j)).ne' (volume_cubeJ_unit_ne_top (j := j))
  let v_boxE : ℝ := (volume (boxE k b₀)).toReal
  have hvE_pos : 0 < v_boxE :=
    ENNReal.toReal_pos (volume_boxE_pos hb₀).ne' (volume_boxE_ne_top b₀)
  let V_w : ℝ := (volume (box k j b₀)).toReal
  have hVw_pos : 0 < V_w :=
    ENNReal.toReal_pos (volume_box_pos hb₀).ne' (volume_box_ne_top b₀)
  let K_ov : ℝ := v_unit * (((2 * j + 3) ^ j : ℕ) : ℝ) * v_boxE
  have hKov_pos : 0 < K_ov := by positivity
  let K₂ : ℝ := C_tr' * Real.exp (c * (j : ℝ)) * v_unit⁻¹ * Real.sqrt (V_w * K_ov * C_hd')
  refine ⟨K₂, by positivity, fun N ρ σ hD r hr hr1 ↦ ?_⟩
  let ρ_tot : Measure (Z k (j + 1)) := ∑ i, ρ i
  haveI : IsFiniteMeasure ρ_tot := by
    haveI : ∀ i, IsFiniteMeasure (ρ i) := hD.fin
    infer_instance
  have hρ_supp : ρ_tot (Metric.closedBall 0 R)ᶜ = 0 := by
    dsimp [ρ_tot]
    rw [Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ hD.supp i
  let e_tr : ℝ := d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam
  let β : ℝ := Real.sqrt (C_hd' / (V_w * K_ov * r ^ ((j : ℝ) - a)))
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  -- Step 1: Bound the inner B-integral for fixed Q and w ∈ box k j b₀
  have hB_bound : ∀ (Q : OO j) (w : Mat k j), w ∈ box k j b₀ →
      ∫⁻ B in boxE k b₀,
        ∑ i : Fin N, ∑' q : Fin j → ℤ,
          (listedAll σ a r Q w).indicator (fun q ↦ (M_sup M lam r (ρ i) Q w q B) ^ 2) q
        ∂volume ≤
      ENNReal.ofReal (C_tr' * r ^ e_tr * Real.exp (c * (j : ℝ)) * v_unit⁻¹ * r ^ (-(j : ℝ))) *
        (ENNReal.ofReal (β / 2 * (K_ov * r ^ ((j : ℝ) - a))) +
          ENNReal.ofReal (β⁻¹ / 2) *
            ∫⁻ b : E j, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b ^ 2) ∂volume) := by
    intro Q w hw
    classical
    set L := listedAll σ a r Q w
    -- Swap ∫⁻ B with ∑ i and ∑' q
    have hmeas_Bq : ∀ (i : Fin N) (q : Fin j → ℤ),
        Measurable fun B : E k ↦
          L.indicator (fun q ↦ (M_sup M lam r (ρ i) Q w q B) ^ 2) q := by
      intro i q
      haveI := hD.fin i
      by_cases hq : q ∈ L
      · simp only [Set.indicator_of_mem hq]
        exact (measurable_M_sup M lam hr (ρ i) Q w q).pow_const 2
      · simp only [Set.indicator_of_notMem hq]
        exact measurable_const
    have hswap : ∫⁻ B in boxE k b₀,
        ∑ i : Fin N, ∑' q : Fin j → ℤ,
          L.indicator (fun q ↦ (M_sup M lam r (ρ i) Q w q B) ^ 2) q ∂volume =
        ∑ i : Fin N, ∑' q : Fin j → ℤ,
          ∫⁻ B in boxE k b₀,
            L.indicator (fun q ↦ (M_sup M lam r (ρ i) Q w q B) ^ 2) q ∂volume := by
      rw [lintegral_finsetSum _ fun i _ ↦ measurable_tsum' (hmeas_Bq i)]
      congr 1; ext i
      exact lintegral_tsum fun q ↦ (hmeas_Bq i q).aemeasurable
    rw [hswap]
    -- Apply `transverse` to each (i, q)
    have htr_iq : ∀ (i : Fin N) (q : Fin j → ℤ),
        ∫⁻ B in boxE k b₀,
          L.indicator (fun q ↦ (M_sup M lam r (ρ i) Q w q B) ^ 2) q ∂volume ≤
        L.indicator (fun q ↦ ENNReal.ofReal (C_tr' * r ^ e_tr) *
          ENNReal.ofReal (hypDensity c r Q w (ρ i) (centerJ r q))) q := by
      intro i q
      by_cases hq : q ∈ L
      · simp only [Set.indicator_of_mem hq]
        haveI := hD.fin i
        haveI : IsFiniteMeasure ((ρ i).map (rotZ Q)) := Measure.isFiniteMeasure_map _ _
        have hF_i : Frost (ρ i) d C := fun x t ht ↦
          (la_le_sum ρ i (Metric.closedBall x t)).trans (hD.frost x t ht)
        have htr_res := hTr ((ρ i).map (rotZ Q)) (frost_map_rotZ hF_i Q)
          (supp_map_rotZ (hD.supp i) Q) r hr hr1 w hw (centerJ r q)
        rw [hypDensity_rotZ] at htr_res
        calc ∫⁻ B in boxE k b₀, (M_sup M lam r (ρ i) Q w q B) ^ 2 ∂volume
            = ∫⁻ B in {B : E k | ∀ l, |B l| ≤ b₀},
                (⨆ y ∈ {y : E (j + 1) | ‖tailE y - centerJ r q‖ ≤ (j : ℝ) * r},
                  ENNReal.ofReal (‖Ftr M lam r ((ρ i).map (rotZ Q)) (stack B w) y‖ ^ 2))
                ∂volume := by
                congr 1; ext B; exact M_sup_sq_eq M lam r (ρ i) Q w q B
          _ ≤ ENNReal.ofReal (C_tr * r ^ e_tr * hypDensity c r Q w (ρ i) (centerJ r q)) :=
                htr_res
          _ ≤ ENNReal.ofReal (C_tr' * r ^ e_tr * hypDensity c r Q w (ρ i) (centerJ r q)) := by
                apply ENNReal.ofReal_le_ofReal
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_left C_tr 1) (Real.rpow_nonneg hr.le _))
                  (hypDensity_nonneg hr Q w (ρ i) (centerJ r q))
          _ = ENNReal.ofReal (C_tr' * r ^ e_tr) *
                ENNReal.ofReal (hypDensity c r Q w (ρ i) (centerJ r q)) :=
              ENNReal.ofReal_mul (by positivity)
      · simp [hq]
    -- Sum over i and combine hypDensity (ρ i) into hypDensity ρ_tot
    have hsum_comb :
        ∑ i : Fin N, ∑' q : Fin j → ℤ,
          L.indicator (fun q ↦ ENNReal.ofReal (C_tr' * r ^ e_tr) *
            ENNReal.ofReal (hypDensity c r Q w (ρ i) (centerJ r q))) q =
        ENNReal.ofReal (C_tr' * r ^ e_tr) *
          ∑' q : Fin j → ℤ,
            L.indicator (fun q ↦ ENNReal.ofReal (hypDensity c r Q w ρ_tot (centerJ r q))) q := by
      rw [← ennreal_tsum_finset_sum, ← ENNReal.tsum_mul_left]
      congr 1; ext q
      by_cases hq : q ∈ L
      · simp only [Set.indicator_of_mem hq]
        rw [← Finset.mul_sum, hypDensity_sum hc.le r Q w ρ hD.fin (centerJ r q),
          ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hypDensity_nonneg hr Q w (ρ i) _)]
      · simp [hq]
    -- Cube average for hypDensity ρ_tot
    let T : (Fin j → ℤ) → Set (E j) := fun q ↦ if q ∈ L then cubeJ r q else ∅
    have hT_meas : ∀ q, MeasurableSet (T q) := fun q ↦ by
      dsimp [T]; split_ifs; exact measurableSet_cubeJ r q; exact MeasurableSet.empty
    have hT_disj : Pairwise (Disjoint on T) := fun q₁ q₂ hne ↦ by
      dsimp [Function.onFun, T]
      split_ifs
      · exact pairwise_disjoint_cubeJ r hne
      · exact disjoint_bot_right
      · exact disjoint_bot_left
      · exact disjoint_bot_left
    have hU_eq : (⋃ q, T q) = ⋃ q ∈ L, cubeJ r q := by
      ext x
      simp only [Set.mem_iUnion, T]
      constructor
      · rintro ⟨q, hx⟩; by_cases hq : q ∈ L <;> simp [hq] at hx; exact ⟨q, hq, hx⟩
      · rintro ⟨q, hq, hx⟩; exact ⟨q, by simpa [hq] using hx⟩
    have hcube_avg : ∀ q : Fin j → ℤ,
        L.indicator (fun q ↦ ENNReal.ofReal (hypDensity c r Q w ρ_tot (centerJ r q))) q ≤
        ENNReal.ofReal (Real.exp (c * (j : ℝ)) * v_unit⁻¹ * r ^ (-(j : ℝ))) *
          ∫⁻ b in T q, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume := by
      intro q
      by_cases hq : q ∈ L
      · simp only [Set.indicator_of_mem hq, T, if_pos hq]
        have hvol_q : volume (cubeJ r q) = ENNReal.ofReal (v_unit * r ^ j) := by
          rw [volume_cubeJ hr q, ← ENNReal.ofReal_toReal (volume_cubeJ_unit_ne_top (j := j)),
            ← ENNReal.ofReal_mul (pow_nonneg hr.le _), mul_comm]
        have hinv : ENNReal.ofReal (v_unit⁻¹ * r ^ (-(j : ℝ))) *
            ENNReal.ofReal (v_unit * r ^ j) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          have : v_unit⁻¹ * r ^ (-(j : ℝ)) * (v_unit * r ^ j) = 1 := by
            rw [Real.rpow_neg hr.le, Real.rpow_natCast]
            field_simp [hv_pos.ne', hr.ne']
          rw [this, ENNReal.ofReal_one]
        have hstep1 : ENNReal.ofReal (v_unit * r ^ j) *
            ENNReal.ofReal (hypDensity c r Q w ρ_tot (centerJ r q)) ≤
            ENNReal.ofReal (Real.exp (c * (j : ℝ))) *
              ∫⁻ b in cubeJ r q, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume := by
          calc ENNReal.ofReal (v_unit * r ^ j) *
                ENNReal.ofReal (hypDensity c r Q w ρ_tot (centerJ r q))
              = ∫⁻ _b in cubeJ r q,
                  ENNReal.ofReal (hypDensity c r Q w ρ_tot (centerJ r q)) ∂volume := by
                  rw [setLIntegral_const, hvol_q, mul_comm]
            _ ≤ ∫⁻ b in cubeJ r q,
                  ENNReal.ofReal (Real.exp (c * (j : ℝ)) *
                    hypDensity (c / 2) r Q w ρ_tot b) ∂volume := by
                  refine lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_cubeJ r q)
                    fun b hb ↦ ENNReal.ofReal_le_ofReal (hypDensity_cube_le hc hr Q w ρ_tot q hb))
            _ = ∫⁻ b in cubeJ r q, ENNReal.ofReal (Real.exp (c * (j : ℝ))) *
                  ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume := by
                  congr 1; ext b; exact ENNReal.ofReal_mul (Real.exp_pos _).le
            _ = ENNReal.ofReal (Real.exp (c * (j : ℝ))) *
                  ∫⁻ b in cubeJ r q, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume :=
                  lintegral_const_mul _
                    (ENNReal.continuous_ofReal.comp
                      (continuous_hypDensity (by positivity) r Q w ρ_tot)).measurable
        calc ENNReal.ofReal (hypDensity c r Q w ρ_tot (centerJ r q))
            = ENNReal.ofReal (v_unit⁻¹ * r ^ (-(j : ℝ))) *
                (ENNReal.ofReal (v_unit * r ^ j) *
                  ENNReal.ofReal (hypDensity c r Q w ρ_tot (centerJ r q))) := by
                rw [← mul_assoc, hinv, one_mul]
          _ ≤ ENNReal.ofReal (v_unit⁻¹ * r ^ (-(j : ℝ))) *
                (ENNReal.ofReal (Real.exp (c * (j : ℝ))) *
                  ∫⁻ b in cubeJ r q, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume) :=
              mul_le_mul_right hstep1 _
          _ = ENNReal.ofReal (Real.exp (c * (j : ℝ)) * v_unit⁻¹ * r ^ (-(j : ℝ))) *
                ∫⁻ b in cubeJ r q, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
      · simp [hq, T]
    -- Combine and apply AM-GM in b
    have hamgm_b : ∫⁻ b in ⋃ q ∈ L, cubeJ r q,
        ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume ≤
        ENNReal.ofReal (β / 2 * (K_ov * r ^ ((j : ℝ) - a))) +
          ENNReal.ofReal (β⁻¹ / 2) *
            ∫⁻ b : E j, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b ^ 2) ∂volume := by
      set U := ⋃ q ∈ L, cubeJ r q
      calc ∫⁻ b in U, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume
          = ∫⁻ b in U, (1 : ℝ≥0∞) *
              ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume := by
              simp only [one_mul]
        _ ≤ ∫⁻ b in U, (ENNReal.ofReal (β / 2) * (1 : ℝ≥0∞) ^ 2 +
              ENNReal.ofReal (β⁻¹ / 2) *
                ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ^ 2) ∂volume :=
              lintegral_mono fun b ↦ ennreal_mul_le_amgm hβ_pos 1 _
        _ = (∫⁻ _b in U, ENNReal.ofReal (β / 2) ∂volume) +
              ∫⁻ b in U, ENNReal.ofReal (β⁻¹ / 2) *
                ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ^ 2 ∂volume := by
              simp only [one_pow, mul_one]
              exact lintegral_add_left measurable_const _
        _ = ENNReal.ofReal (β / 2) * volume U +
              ENNReal.ofReal (β⁻¹ / 2) *
                ∫⁻ b in U, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b ^ 2) ∂volume := by
              rw [setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              congr 3; ext b
              exact (ENNReal.ofReal_pow (hypDensity_nonneg hr Q w ρ_tot b) 2).symm
        _ ≤ ENNReal.ofReal (β / 2) * ENNReal.ofReal (K_ov * r ^ ((j : ℝ) - a)) +
              ENNReal.ofReal (β⁻¹ / 2) *
                ∫⁻ b : E j, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b ^ 2) ∂volume := by
              refine add_le_add ?_ (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
              exact mul_le_mul_right (volume_listed_cubes_le hr hD Q w) _
        _ = ENNReal.ofReal (β / 2 * (K_ov * r ^ ((j : ℝ) - a))) +
              ENNReal.ofReal (β⁻¹ / 2) *
                ∫⁻ b : E j, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b ^ 2) ∂volume := by
              rw [← ENNReal.ofReal_mul (by positivity)]
    calc ∑ i : Fin N, ∑' q : Fin j → ℤ,
          ∫⁻ B in boxE k b₀,
            L.indicator (fun q ↦ (M_sup M lam r (ρ i) Q w q B) ^ 2) q ∂volume
        ≤ ∑ i : Fin N, ∑' q : Fin j → ℤ,
            L.indicator (fun q ↦ ENNReal.ofReal (C_tr' * r ^ e_tr) *
              ENNReal.ofReal (hypDensity c r Q w (ρ i) (centerJ r q))) q :=
          Finset.sum_le_sum fun i _ ↦ ENNReal.tsum_le_tsum (htr_iq i)
      _ = ENNReal.ofReal (C_tr' * r ^ e_tr) *
            ∑' q : Fin j → ℤ,
              L.indicator (fun q ↦ ENNReal.ofReal (hypDensity c r Q w ρ_tot (centerJ r q))) q :=
          hsum_comb
      _ ≤ ENNReal.ofReal (C_tr' * r ^ e_tr) *
            ∑' q : Fin j → ℤ,
              ENNReal.ofReal (Real.exp (c * (j : ℝ)) * v_unit⁻¹ * r ^ (-(j : ℝ))) *
                ∫⁻ b in T q, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume :=
          mul_le_mul_right (ENNReal.tsum_le_tsum hcube_avg) _
      _ = ENNReal.ofReal (C_tr' * r ^ e_tr * Real.exp (c * (j : ℝ)) * v_unit⁻¹ * r ^ (-(j : ℝ))) *
            ∫⁻ b in ⋃ q ∈ L, cubeJ r q,
              ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b) ∂volume := by
          rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← lintegral_iUnion hT_meas hT_disj, hU_eq]
          congr 2; ring
      _ ≤ _ := mul_le_mul_right hamgm_b _
  -- Step 2: Integrate over w ∈ box k j b₀ and Q, then apply `hypDensity_sq`
  let P_pref : ℝ := C_tr' * r ^ e_tr * Real.exp (c * (j : ℝ)) * v_unit⁻¹ * r ^ (-(j : ℝ))
  have hP_nonneg : 0 ≤ P_pref := by positivity
  calc ∫⁻ Q, ∫⁻ w in box k j b₀, ∫⁻ B in boxE k b₀,
        ∑ i : Fin N, ∑' q : Fin j → ℤ,
          (listedAll σ a r Q w).indicator (fun q ↦ (M_sup M lam r (ρ i) Q w q B) ^ 2) q
        ∂volume ∂volume ∂haarO (j + 1)
      ≤ ∫⁻ Q, ∫⁻ w in box k j b₀,
          ENNReal.ofReal P_pref *
            (ENNReal.ofReal (β / 2 * (K_ov * r ^ ((j : ℝ) - a))) +
              ENNReal.ofReal (β⁻¹ / 2) *
                ∫⁻ b : E j, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b ^ 2) ∂volume)
          ∂volume ∂haarO (j + 1) := by
        refine lintegral_mono fun Q ↦ ?_
        exact lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_box b₀) (hB_bound Q))
    _ = ENNReal.ofReal P_pref *
          ∫⁻ Q, ∫⁻ w in box k j b₀,
            (ENNReal.ofReal (β / 2 * (K_ov * r ^ ((j : ℝ) - a))) +
              ENNReal.ofReal (β⁻¹ / 2) *
                ∫⁻ b : E j, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b ^ 2) ∂volume)
          ∂volume ∂haarO (j + 1) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal P_pref *
          (ENNReal.ofReal (β / 2 * (K_ov * r ^ ((j : ℝ) - a))) * volume (box k j b₀) +
            ENNReal.ofReal (β⁻¹ / 2) *
              ∫⁻ Q, ∫⁻ w in box k j b₀,
                ∫⁻ b : E j, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b ^ 2) ∂volume
              ∂volume ∂haarO (j + 1)) := by
        congr 1
        have hstep_w : ∀ Q : OO j,
            ∫⁻ w in box k j b₀,
              (ENNReal.ofReal (β / 2 * (K_ov * r ^ ((j : ℝ) - a))) +
                ENNReal.ofReal (β⁻¹ / 2) *
                  ∫⁻ b : E j, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b ^ 2) ∂volume)
              ∂volume =
            ENNReal.ofReal (β / 2 * (K_ov * r ^ ((j : ℝ) - a))) * volume (box k j b₀) +
              ENNReal.ofReal (β⁻¹ / 2) *
                ∫⁻ w in box k j b₀,
                  ∫⁻ b : E j, ENNReal.ofReal (hypDensity (c / 2) r Q w ρ_tot b ^ 2) ∂volume
                ∂volume := fun Q ↦ by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [hstep_w]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal P_pref *
          (ENNReal.ofReal (β / 2 * (K_ov * r ^ ((j : ℝ) - a))) * ENNReal.ofReal V_w +
            ENNReal.ofReal (β⁻¹ / 2) * ENNReal.ofReal C_hd') := by
        refine mul_le_mul_right (add_le_add ?_ ?_) _
        · rw [ENNReal.ofReal_toReal (volume_box_ne_top b₀)]
        · refine mul_le_mul_right ?_ _
          exact (hHd ρ_tot hD.frost hρ_supp r hr hr1).trans
            (ENNReal.ofReal_le_ofReal (le_max_left C_hd 1))
    _ = ENNReal.ofReal (K₂ * r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam -
          ((j : ℝ) + a) / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hP_nonneg]
        congr 1
        have hcomb : β / 2 * (K_ov * r ^ ((j : ℝ) - a)) * V_w + β⁻¹ / 2 * C_hd' =
            Real.sqrt (V_w * K_ov * r ^ ((j : ℝ) - a) * C_hd') := by
          have := amgm_combine (X := V_w * K_ov * r ^ ((j : ℝ) - a)) (Y := C_hd')
            (by positivity) hChd_pos
          dsimp [β]
          linarith
        rw [hcomb]
        have hsqrt : Real.sqrt (V_w * K_ov * r ^ ((j : ℝ) - a) * C_hd') =
            Real.sqrt (V_w * K_ov * C_hd') * r ^ (((j : ℝ) - a) / 2) := by
          have heq : V_w * K_ov * r ^ ((j : ℝ) - a) * C_hd' =
              (V_w * K_ov * C_hd') * r ^ ((j : ℝ) - a) := by ring
          rw [heq, Real.sqrt_mul (by positivity), sqrt_rpow hr]
        rw [hsqrt]
        dsimp [P_pref, K₂, e_tr]
        have hexp : r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam) * r ^ (-(j : ℝ)) *
            r ^ (((j : ℝ) - a) / 2) =
            r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam - ((j : ℝ) + a) / 2) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]
          congr 1; ring
        calc C_tr' * r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam) *
              Real.exp (c * (j : ℝ)) * v_unit⁻¹ * r ^ (-(j : ℝ)) *
              (Real.sqrt (V_w * K_ov * C_hd') * r ^ (((j : ℝ) - a) / 2))
            = (C_tr' * Real.exp (c * (j : ℝ)) * v_unit⁻¹ * Real.sqrt (V_w * K_ov * C_hd')) *
                (r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam) * r ^ (-(j : ℝ)) *
                  r ^ (((j : ℝ) - a) / 2)) := by ring
          _ = _ := by rw [hexp]

/-! ### Main theorem -/

/-- The change of variables, from the box of matrices to the rotated rows. -/
private lemma box_le_rows {c₀ : ℝ≥0} (Q : OO j)
    (hback : ∀ f : Mat k (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ A, f A ∂volume = (c₀ : ℝ≥0∞) * ∫⁻ w, ∫⁻ B, f (backMat Q w B) ∂volume ∂volume)
    {H : Mat k (j + 1) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ A in box k (j + 1) 1, H A ∂volume ≤
      (c₀ : ℝ≥0∞) * ∫⁻ w in box k j √((j : ℝ) + 1), ∫⁻ B in boxE k √((j : ℝ) + 1),
        H (backMat Q w B) ∂volume ∂volume := by
  rw [← lintegral_indicator (measurableSet_box 1),
    hback _ (hH.indicator (measurableSet_box 1)), ← lintegral_indicator (measurableSet_box _)]
  refine mul_le_mul_right (lintegral_mono fun w ↦ ?_) _
  by_cases hw : w ∈ box k j √((j : ℝ) + 1)
  · rw [Set.indicator_of_mem hw, ← lintegral_indicator (measurableSet_boxE _)]
    refine lintegral_mono fun B ↦ ?_
    by_cases hA : backMat Q w B ∈ box k (j + 1) 1
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (backMat_mem_box_imp hA).2]
    · rw [Set.indicator_of_notMem hA]
      exact zero_le
  · rw [Set.indicator_of_notMem hw]
    refine le_of_eq ((lintegral_congr fun B ↦ ?_).trans lintegral_zero)
    exact Set.indicator_of_notMem (fun hA ↦ hw (backMat_mem_box_imp hA).1) _

/-- The change of variables, from the rotated rows to the matrices. -/
private lemma rows_le {c₀ : ℝ≥0} (Q : OO j)
    (hback : ∀ f : Mat k (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ A, f A ∂volume = (c₀ : ℝ≥0∞) * ∫⁻ w, ∫⁻ B, f (backMat Q w B) ∂volume ∂volume)
    {H : Mat k (j + 1) → ℝ≥0∞} (hH : Measurable H)
    (h0 : ∀ A, A ∉ box k (j + 1) 1 → H A = 0) (s : Set (Mat k j)) (t : Set (E k)) :
    (c₀ : ℝ≥0∞) * ∫⁻ w in s, ∫⁻ B in t, H (backMat Q w B) ∂volume ∂volume ≤
      ∫⁻ A in box k (j + 1) 1, H A ∂volume := by
  have h1 : ∫⁻ A in box k (j + 1) 1, H A ∂volume = ∫⁻ A, H A ∂volume := by
    rw [← lintegral_indicator (measurableSet_box 1)]
    refine lintegral_congr fun A ↦ ?_
    by_cases hA : A ∈ box k (j + 1) 1
    · rw [Set.indicator_of_mem hA]
    · rw [Set.indicator_of_notMem hA, h0 A hA]
  rw [h1, hback H hH]
  exact mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
    (lintegral_mono fun w ↦ setLIntegral_le_lintegral _ _)) _

/-- A pointwise bound by two terms, integrated three times. -/
private lemma triple_le {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace W] (μ : Measure X) (ν : Measure Y) (κ : Measure W) [SFinite ν] [SFinite κ]
    {P A B : X → Y → W → ℝ≥0∞} {c₁ c₂ : ℝ≥0∞} (h₁ : c₁ ≠ ⊤) (h₂ : c₂ ≠ ⊤)
    (hA : Measurable fun t : (X × Y) × W ↦ A t.1.1 t.1.2 t.2)
    (hP : ∀ x y w, P x y w ≤ c₁ * A x y w + c₂ * B x y w) :
    ∫⁻ x, ∫⁻ y, ∫⁻ w, P x y w ∂κ ∂ν ∂μ ≤
      c₁ * ∫⁻ x, ∫⁻ y, ∫⁻ w, A x y w ∂κ ∂ν ∂μ + c₂ * ∫⁻ x, ∫⁻ y, ∫⁻ w, B x y w ∂κ ∂ν ∂μ := by
  have m1 : ∀ x y, Measurable fun w ↦ A x y w := fun x y ↦
    hA.comp (measurable_prodMk_left (x := (x, y)))
  have m2 : Measurable fun q : X × Y ↦ ∫⁻ w, A q.1 q.2 w ∂κ := hA.lintegral_prod_right'
  have m3 : ∀ x, Measurable fun y ↦ ∫⁻ w, A x y w ∂κ := fun x ↦
    m2.comp (measurable_prodMk_left (x := x))
  have m4 : Measurable fun x ↦ ∫⁻ y, ∫⁻ w, A x y w ∂κ ∂ν := m2.lintegral_prod_right'
  have e1 : ∀ x y, ∫⁻ w, P x y w ∂κ ≤ c₁ * ∫⁻ w, A x y w ∂κ + c₂ * ∫⁻ w, B x y w ∂κ := by
    intro x y
    refine (lintegral_mono (hP x y)).trans (le_of_eq ?_)
    rw [lintegral_add_left ((m1 x y).const_mul _), lintegral_const_mul' _ _ h₁,
      lintegral_const_mul' _ _ h₂]
  have e2 : ∀ x, ∫⁻ y, ∫⁻ w, P x y w ∂κ ∂ν ≤
      c₁ * ∫⁻ y, ∫⁻ w, A x y w ∂κ ∂ν + c₂ * ∫⁻ y, ∫⁻ w, B x y w ∂κ ∂ν := by
    intro x
    refine (lintegral_mono (e1 x)).trans (le_of_eq ?_)
    rw [lintegral_add_left ((m3 x).const_mul _), lintegral_const_mul' _ _ h₁,
      lintegral_const_mul' _ _ h₂]
  refine (lintegral_mono e2).trans (le_of_eq ?_)
  rw [lintegral_add_left (m4.const_mul _), lintegral_const_mul' _ _ h₁,
    lintegral_const_mul' _ _ h₂]

/-- The integrand on the dense rotations, extended by zero. -/
private noncomputable def fInd (M : ℕ) (lam a r : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (p : Mat k (j + 1) × Z k (j + 1)) (Q : OO j) : ℝ≥0∞ :=
  (denseQ σ a r p).indicator
    (fun Q ↦ ‖Fwt (ρ.map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ) Q

private lemma continuous_gtr' (M : ℕ) (lam r : ℝ) {X : Type*} [TopologicalSpace X] {Q : X → OO j}
    (hQ : Continuous Q) : Continuous fun t : X × E (j + 1) ↦ gtr M lam r (Q t.1) t.2 := by
  have e1 : Continuous fun t : X × E (j + 1) ↦ ((Q t.1, t.2) : OO j × E (j + 1)) :=
    (hQ.comp continuous_fst).prodMk continuous_snd
  have e2 := (la_cont_slo (j := j) lam r).comp e1
  have e3 := (la_cont_gfull (m := j + 1) M r).comp
    (continuous_snd : Continuous fun t : X × E (j + 1) ↦ t.2)
  have e4 := e3.mul ((continuous_const (y := (1 : ℝ))).sub e2)
  exact e4

private lemma measurable_gtr_F (M : ℕ) (lam r : ℝ) (ρ : Measure (Z k (j + 1)))
    [IsFiniteMeasure ρ] :
    Measurable fun q : (Mat k (j + 1) × Z k (j + 1)) × OO j ↦
      ‖Fwt (ρ.map (PA q.1.1)) (gtr M lam r q.2) (PA q.1.1 q.1.2)‖ₑ := by
  have hg : Continuous fun t : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦
      gtr M lam r t.1.2 t.2 :=
    continuous_gtr' M lam r (Q := fun x : (Mat k (j + 1) × Z k (j + 1)) × OO j ↦ x.2)
      continuous_snd
  exact la_meas_F ρ (g := fun t : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦
    gtr M lam r t.1.2 t.2) (continuous_fst.comp continuous_fst)
    (continuous_snd.comp continuous_fst) hg

private lemma measurable_fInd (M : ℕ) (lam a r : ℝ) (ρ : Measure (Z k (j + 1)))
    [IsFiniteMeasure ρ] (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] :
    Measurable fun q : (Mat k (j + 1) × Z k (j + 1)) × OO j ↦ fInd M lam a r ρ σ q.1 q.2 := by
  have h := (measurable_gtr_F M lam r ρ).indicator (la_meas_dense σ a r)
  have e : (fun q : (Mat k (j + 1) × Z k (j + 1)) × OO j ↦ fInd M lam a r ρ σ q.1 q.2) =
      Set.indicator {q : (Mat k (j + 1) × Z k (j + 1)) × OO j | q.2 ∈ denseQ σ a r q.1}
        (fun q ↦ ‖Fwt (ρ.map (PA q.1.1)) (gtr M lam r q.2) (PA q.1.1 q.1.2)‖ₑ) := by
    funext q
    classical
    unfold fInd
    rw [Set.indicator_apply, Set.indicator_apply]
    rfl
  rw [e]
  exact h

private lemma measurable_int_fInd (M : ℕ) (lam a r : ℝ) (ρ : Measure (Z k (j + 1)))
    [IsFiniteMeasure ρ] (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] :
    Measurable fun p : Mat k (j + 1) × OO j ↦ ∫⁻ z, fInd M lam a r ρ σ (p.1, z) p.2 ∂(σ p.1) := by
  have hg : Measurable fun t : (Mat k (j + 1) × OO j) × Z k (j + 1) ↦ ((t.1.1, t.2), t.1.2) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  exact Measurable.lintegral_kernel_prod_right' (κ := σ.comap Prod.fst measurable_fst)
    ((measurable_fInd M lam a r ρ σ).comp hg)

/-- The left side of the estimate for one piece, with the integral over the rotations outside. -/
private lemma piece_eq (M : ℕ) (lam a r : ℝ) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (h0 : ∀ A, A ∉ box k (j + 1) 1 → σ A = 0) :
    ∫⁻ p, ∫⁻ Q in denseQ σ a r p,
        ‖Fwt (ρ.map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1)
        ∂(Measure.compProd volume σ) =
      ∫⁻ Q, ∫⁻ A in box k (j + 1) 1, ∫⁻ z, fInd M lam a r ρ σ (A, z) Q ∂(σ A) ∂volume
        ∂haarO (j + 1) := by
  have hF := measurable_fInd M lam a r ρ σ
  have h1 : ∀ p : Mat k (j + 1) × Z k (j + 1), ∫⁻ Q in denseQ σ a r p,
      ‖Fwt (ρ.map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1) =
      ∫⁻ Q, fInd M lam a r ρ σ p Q ∂haarO (j + 1) := fun p ↦
    (lintegral_indicator (measurable_prodMk_left (la_meas_dense σ a r)) _).symm
  have h2 : ∀ A : Mat k (j + 1), ∫⁻ z, ∫⁻ Q, fInd M lam a r ρ σ (A, z) Q ∂haarO (j + 1) ∂(σ A) =
      ∫⁻ Q, ∫⁻ z, fInd M lam a r ρ σ (A, z) Q ∂(σ A) ∂haarO (j + 1) := fun A ↦
    lintegral_lintegral_swap (hF.comp
      ((measurable_prodMk_left (x := A)).prodMap measurable_id)).aemeasurable
  have h3 : ∫⁻ p, ∫⁻ Q, fInd M lam a r ρ σ p Q ∂haarO (j + 1) ∂(Measure.compProd volume σ) =
      ∫⁻ A, ∫⁻ z, ∫⁻ Q, fInd M lam a r ρ σ (A, z) Q ∂haarO (j + 1) ∂(σ A) ∂volume :=
    Measure.lintegral_compProd hF.lintegral_prod_right'
  rw [lintegral_congr h1, h3, lintegral_congr h2,
    lintegral_lintegral_swap (measurable_int_fInd M lam a r ρ σ).aemeasurable]
  refine lintegral_congr fun Q ↦ ?_
  rw [← lintegral_indicator (measurableSet_box 1)]
  refine lintegral_congr fun A ↦ ?_
  by_cases hA : A ∈ box k (j + 1) 1
  · rw [Set.indicator_of_mem hA]
  · rw [Set.indicator_of_notMem hA, h0 A hA, lintegral_zero_measure]

/-- The mass of the tests in one cube. -/
private noncomputable def aT (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (r : ℝ) (Q : OO j) (A : Mat k (j + 1)) (q : Fin j → ℤ) : ℝ≥0∞ :=
  σ A {z | cellJ r (tailE (rot Q (PA A z))) = q}

/-- The supremum of the source over one listed cube. -/
private noncomputable def bT {N : ℕ} (M : ℕ) (lam a r : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (Q : OO j) (w : Mat k j) (B : E k) (q : Fin j → ℤ) : ℝ≥0∞ :=
  (listedAll σ a r Q w).indicator (fun q ↦ M_sup M lam r ρ Q w q B) q

private lemma bT_sq {N : ℕ} (M : ℕ) (lam a r : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (Q : OO j) (w : Mat k j) (B : E k) (q : Fin j → ℤ) :
    (bT M lam a r ρ σ Q w B q) ^ 2 =
      (listedAll σ a r Q w).indicator (fun q ↦ (M_sup M lam r ρ Q w q B) ^ 2) q := by
  unfold bT
  by_cases hq : q ∈ listedAll σ a r Q w
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, zero_pow two_ne_zero]

/-- The integral over the tests, split into cubes. -/
private lemma int_fInd_le (hj : 1 ≤ j) (M : ℕ) (lam a : ℝ) {r : ℝ} (hr : 0 < r) {N : ℕ}
    (ρ : Measure (Z k (j + 1)))
    (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (i : Fin N) (Q : OO j) (w : Mat k j) (B : E k) :
    ∫⁻ z, fInd M lam a r ρ (σ i) (backMat Q w B, z) Q ∂(σ i (backMat Q w B)) ≤
      ∑' q : Fin j → ℤ, aT (σ i) r Q (backMat Q w B) q * bT M lam a r ρ σ Q w B q := by
  let S : (Fin j → ℤ) → Set (Z k (j + 1)) :=
    fun q ↦ {z | cellJ r (tailE (rot Q (PA (backMat Q w B) z))) = q}
  have hS_meas : ∀ q, MeasurableSet (S q) := fun q ↦
    ((measurable_cellJ r).comp
      (la_cont_tail (la_cont_rot continuous_const (cont_PA _))).measurable)
      (measurableSet_singleton q)
  have hS_disj : Pairwise (Disjoint on S) := fun q₁ q₂ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hS_univ : (⋃ q, S q) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z ↦
      Set.mem_iUnion.mpr ⟨cellJ r (tailE (rot Q (PA (backMat Q w B) z))), rfl⟩
  have hsup : ∀ q, ∀ z ∈ S q,
      fInd M lam a r ρ (σ i) (backMat Q w B, z) Q ≤ bT M lam a r ρ σ Q w B q := by
    intro q z hz
    by_cases hd : Q ∈ denseQ (σ i) a r (backMat Q w B, z)
    · have hqL : q ∈ listedAll σ a r Q w := mem_listedAll_of_denseQ hj hr σ i Q w B z q hd hz
      unfold fInd bT
      rw [Set.indicator_of_mem hd, Set.indicator_of_mem hqL, Fwt_gtr_eq_Ftr, rotMat_backMat]
      have hy : rot Q (PA (backMat Q w B) z) ∈
          {y : E (j + 1) | ‖tailE y - centerJ r q‖ ≤ (j : ℝ) * r} :=
        norm_sub_centerJ_le hr hj q hz
      exact le_biSup (fun y ↦ ‖Ftr M lam r (ρ.map (rotZ Q)) (stack B w) y‖ₑ) hy
    · unfold fInd
      rw [Set.indicator_of_notMem hd]
      exact zero_le
  calc ∫⁻ z, fInd M lam a r ρ (σ i) (backMat Q w B, z) Q ∂(σ i (backMat Q w B))
      = ∫⁻ z in ⋃ q, S q, fInd M lam a r ρ (σ i) (backMat Q w B, z) Q
          ∂(σ i (backMat Q w B)) := by rw [hS_univ, Measure.restrict_univ]
    _ = ∑' q : Fin j → ℤ, ∫⁻ z in S q, fInd M lam a r ρ (σ i) (backMat Q w B, z) Q
          ∂(σ i (backMat Q w B)) := lintegral_iUnion hS_meas hS_disj _
    _ ≤ ∑' q : Fin j → ℤ, aT (σ i) r Q (backMat Q w B) q * bT M lam a r ρ σ Q w B q := by
        refine ENNReal.tsum_le_tsum fun q ↦ ?_
        refine (setLIntegral_mono' (hS_meas q) (hsup q)).trans (le_of_eq ?_)
        rw [setLIntegral_const, mul_comm]
        rfl

/-- The last step, for abstract integrands. -/
private lemma assemble {c₀ : ℝ≥0} {X Y α : ℝ} (hα : 0 < α) (hX : 0 < X) (hY : 0 < Y)
    (hback : ∀ (Q : OO j) (f : Mat k (j + 1) → ℝ≥0∞), Measurable f →
      ∫⁻ A, f A ∂volume = (c₀ : ℝ≥0∞) * ∫⁻ w, ∫⁻ B, f (backMat Q w B) ∂volume ∂volume)
    {H Fa : OO j → Mat k (j + 1) → ℝ≥0∞} {Fb : OO j → Mat k j → E k → ℝ≥0∞}
    (hH : ∀ Q, Measurable (H Q)) (hFa : Measurable fun p : OO j × Mat k (j + 1) ↦ Fa p.1 p.2)
    (hpt : ∀ (Q : OO j) (w : Mat k j) (B : E k), H Q (backMat Q w B) ≤
      ENNReal.ofReal (α / 2) * Fa Q (backMat Q w B) + ENNReal.ofReal (α⁻¹ / 2) * Fb Q w B)
    (hA : (c₀ : ℝ≥0∞) * ∫⁻ Q, ∫⁻ w in box k j √((j : ℝ) + 1),
      ∫⁻ B in boxE k √((j : ℝ) + 1), Fa Q (backMat Q w B) ∂volume ∂volume ∂haarO (j + 1) ≤
      ENNReal.ofReal X)
    (hB : (c₀ : ℝ≥0∞) * ∫⁻ Q, ∫⁻ w in box k j √((j : ℝ) + 1),
      ∫⁻ B in boxE k √((j : ℝ) + 1), Fb Q w B ∂volume ∂volume ∂haarO (j + 1) ≤
      ENNReal.ofReal Y) :
    ∫⁻ Q, ∫⁻ A in box k (j + 1) 1, H Q A ∂volume ∂haarO (j + 1) ≤
      ENNReal.ofReal (α / 2 * X + α⁻¹ / 2 * Y) := by
  have hback_meas : Measurable fun t : (OO j × Mat k j) × E k ↦
      Fa t.1.1 (backMat t.1.1 t.1.2 t.2) := by
    have hc : Continuous fun t : (OO j × Mat k j) × E k ↦ backMat t.1.1 t.1.2 t.2 :=
      la_cont_rotMat (continuous_inv.comp (continuous_fst.comp continuous_fst))
        (la_cont_stack continuous_snd (continuous_snd.comp continuous_fst))
    exact hFa.comp ((measurable_fst.comp measurable_fst).prodMk hc.measurable)
  have htriple := triple_le (haarO (j + 1)) (volume.restrict (box k j √((j : ℝ) + 1)))
    (volume.restrict (boxE k √((j : ℝ) + 1))) (P := fun Q w B ↦ H Q (backMat Q w B))
    (A := fun Q w B ↦ Fa Q (backMat Q w B)) (B := Fb)
    (ENNReal.ofReal_ne_top (r := α / 2)) (ENNReal.ofReal_ne_top (r := α⁻¹ / 2)) hback_meas hpt
  calc ∫⁻ Q, ∫⁻ A in box k (j + 1) 1, H Q A ∂volume ∂haarO (j + 1)
      ≤ ∫⁻ Q, (c₀ : ℝ≥0∞) * ∫⁻ w in box k j √((j : ℝ) + 1), ∫⁻ B in boxE k √((j : ℝ) + 1),
          H Q (backMat Q w B) ∂volume ∂volume ∂haarO (j + 1) :=
        lintegral_mono fun Q ↦ box_le_rows Q (hback Q) (hH Q)
    _ = (c₀ : ℝ≥0∞) * ∫⁻ Q, ∫⁻ w in box k j √((j : ℝ) + 1), ∫⁻ B in boxE k √((j : ℝ) + 1),
          H Q (backMat Q w B) ∂volume ∂volume ∂haarO (j + 1) :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ _ := mul_le_mul_right htriple _
    _ ≤ ENNReal.ofReal (α / 2) * ENNReal.ofReal X +
          ENNReal.ofReal (α⁻¹ / 2) * ENNReal.ofReal Y := by
        rw [mul_add, mul_left_comm, mul_left_comm (c₀ : ℝ≥0∞) (ENNReal.ofReal (α⁻¹ / 2))]
        exact add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hB _)
    _ = ENNReal.ofReal (α / 2 * X + α⁻¹ / 2 * Y) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- (S3), transverse part. Dense rotations, large first rotated frequency. -/
theorem la_tr (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M)
    {d h C R lam : ℝ} (a : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ (j : ℝ) - 1 / 2) (hd : (j : ℝ) + 1 < d)
    (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ C' : ℝ, ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))),
      LAData d h C R ρ σ → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∑ i, ∫⁻ p, ∫⁻ Q in denseQ (σ i) a r p,
          ‖Fwt ((ρ i).map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1)
          ∂(Measure.compProd volume (σ i)) ≤
            ENNReal.ofReal (C' * r ^ ((h + d - ((j : ℝ) + 1) - 1 - k * lam -
              ((j : ℝ) + a) / 2) / 2)) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨c₀, hc₀_pos, hback⟩ := lintegral_backMat_factor (k := k) (j := j)
  obtain ⟨K₁, hK₁_pos, hFirst⟩ := la_tr_first_factor (k := k) (j := j) (d := d) (h := h) (C := C)
    (R := R) hj h0 h1
  obtain ⟨K₂, hK₂_pos, hSecond⟩ := la_tr_second_factor (k := k) (j := j) hk1 hj M (d := d)
    (h := h) (C := C) (R := R) (lam := lam) a hd hl0 hl1
  refine ⟨Real.sqrt (K₁ * ((c₀ : ℝ) * K₂)), fun N ρ σ hD r hr hr1 ↦ ?_⟩
  have hfinK : ∀ i, ProbabilityTheory.IsFiniteKernel (σ i) := finKernel hD
  have hfinM : ∀ i, IsFiniteMeasure (ρ i) := hD.fin
  have hc₀ : (0 : ℝ) < c₀ := NNReal.coe_pos.mpr hc₀_pos
  obtain ⟨e₂, he₂⟩ : ∃ e : ℝ, e = d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam - ((j : ℝ) + a) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = K₁ * r ^ h := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (c₀ : ℝ) * K₂ * r ^ e₂ := ⟨_, rfl⟩
  have hX_pos : 0 < X := by rw [hX]; exact mul_pos hK₁_pos (Real.rpow_pos_of_pos hr h)
  have hY_pos : 0 < Y := by
    rw [hY]; exact mul_pos (mul_pos hc₀ hK₂_pos) (Real.rpow_pos_of_pos hr e₂)
  have hα : 0 < Real.sqrt (Y / X) := Real.sqrt_pos.mpr (div_pos hY_pos hX_pos)
  have hcomb := amgm_combine hX_pos hY_pos
  generalize Real.sqrt (Y / X) = α at hα hcomb
  -- the integrand after the change of variables
  let H : OO j → Mat k (j + 1) → ℝ≥0∞ := fun Q A ↦
    ∑ i, ∫⁻ z, fInd M lam a r (ρ i) (σ i) (A, z) Q ∂(σ i A)
  let Fa : OO j → Mat k (j + 1) → ℝ≥0∞ := fun Q A ↦
    ∑ i, ∑' q : Fin j → ℤ, (aT (σ i) r Q A q) ^ 2
  let Fb : OO j → Mat k j → E k → ℝ≥0∞ := fun Q w B ↦
    ∑ i, ∑' q : Fin j → ℤ, (bT M lam a r (ρ i) σ Q w B q) ^ 2
  have hH_meas : Measurable fun p : Mat k (j + 1) × OO j ↦ H p.2 p.1 :=
    Finset.measurable_sum _ fun i _ ↦ measurable_int_fInd M lam a r (ρ i) (σ i)
  have hH_Q : ∀ Q, Measurable (H Q) := fun Q ↦
    hH_meas.comp (measurable_id.prodMk measurable_const)
  have hFa_meas : Measurable fun p : OO j × Mat k (j + 1) ↦ Fa p.1 p.2 :=
    Finset.measurable_sum _ fun i _ ↦ measurable_tsum' fun q ↦
      (measurable_cell_sec (σ i) r continuous_fst continuous_snd q).pow_const 2
  have hFa_Q : ∀ Q, Measurable (Fa Q) := fun Q ↦ hFa_meas.comp measurable_prodMk_left
  -- Step 1: the left side
  have hLHS : ∑ i, ∫⁻ p, ∫⁻ Q in denseQ (σ i) a r p,
        ‖Fwt ((ρ i).map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1)
        ∂(Measure.compProd volume (σ i)) =
      ∫⁻ Q, ∫⁻ A in box k (j + 1) 1, H Q A ∂volume ∂haarO (j + 1) := by
    rw [Finset.sum_congr rfl fun i _ ↦
      piece_eq M lam a r (ρ i) (σ i) (fun A hA ↦ hD.inBox i A hA)]
    have m1 : ∀ i, Measurable fun p : OO j × Mat k (j + 1) ↦
        ∫⁻ z, fInd M lam a r (ρ i) (σ i) (p.2, z) p.1 ∂(σ i p.2) := fun i ↦
      (measurable_int_fInd M lam a r (ρ i) (σ i)).comp measurable_swap
    rw [← lintegral_finsetSum _ fun i _ ↦ (m1 i).lintegral_prod_right']
    refine lintegral_congr fun Q ↦ ?_
    exact (lintegral_finsetSum _ fun i _ ↦ (m1 i).comp measurable_prodMk_left).symm
  -- Step 2: the pointwise bound
  have hpt : ∀ (Q : OO j) (w : Mat k j) (B : E k), H Q (backMat Q w B) ≤
      ENNReal.ofReal (α / 2) * Fa Q (backMat Q w B) +
        ENNReal.ofReal (α⁻¹ / 2) * Fb Q w B := by
    intro Q w B
    calc H Q (backMat Q w B)
        ≤ ∑ i, ∑' q : Fin j → ℤ,
            aT (σ i) r Q (backMat Q w B) q * bT M lam a r (ρ i) σ Q w B q :=
          Finset.sum_le_sum fun i _ ↦ int_fInd_le hj M lam a hr (ρ i) σ i Q w B
      _ ≤ ∑ i, ∑' q : Fin j → ℤ,
            (ENNReal.ofReal (α / 2) * (aT (σ i) r Q (backMat Q w B) q) ^ 2 +
              ENNReal.ofReal (α⁻¹ / 2) * (bT M lam a r (ρ i) σ Q w B q) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ ENNReal.tsum_le_tsum fun q ↦ ennreal_mul_le_amgm hα _ _
      _ = _ := by
          simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, Finset.sum_add_distrib,
            ← Finset.mul_sum, Fa, Fb]
  -- Step 3: the two factors
  have hA_bound : (c₀ : ℝ≥0∞) * ∫⁻ Q, ∫⁻ w in box k j √((j : ℝ) + 1),
      ∫⁻ B in boxE k √((j : ℝ) + 1), Fa Q (backMat Q w B) ∂volume ∂volume ∂haarO (j + 1) ≤
      ENNReal.ofReal X := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top, hX]
    refine (lintegral_mono fun Q ↦ ?_).trans (hFirst N ρ σ hD r hr hr1)
    refine rows_le Q (hback Q) (hFa_Q Q) (fun A hA ↦ ?_) _ _
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [aT, hD.inBox i A hA]
  have hB_bound : (c₀ : ℝ≥0∞) * ∫⁻ Q, ∫⁻ w in box k j √((j : ℝ) + 1),
      ∫⁻ B in boxE k √((j : ℝ) + 1), Fb Q w B ∂volume ∂volume ∂haarO (j + 1) ≤
      ENNReal.ofReal Y := by
    have e1 : ∀ Q w B, Fb Q w B = ∑ i : Fin N, ∑' q : Fin j → ℤ,
        (listedAll σ a r Q w).indicator (fun q ↦ (M_sup M lam r (ρ i) Q w q B) ^ 2) q :=
      fun Q w B ↦ Finset.sum_congr rfl fun i _ ↦ tsum_congr fun q ↦
        bT_sq M lam a r (ρ i) σ Q w B q
    simp only [e1]
    refine (mul_le_mul_right (hSecond N ρ σ hD r hr hr1) _).trans (le_of_eq ?_)
    rw [← he₂, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg c₀), hY,
      mul_assoc]
  -- Step 4: everything together
  rw [hLHS]
  refine (assemble hα hX_pos hY_pos hback hH_Q hFa_meas hpt hA_bound hB_bound).trans
    (le_of_eq ?_)
  rw [hcomb]
  congr 1
  have hXY : X * Y = (K₁ * ((c₀ : ℝ) * K₂)) * r ^ (h + e₂) := by
    rw [hX, hY, Real.rpow_add hr]; ring
  rw [hXY, Real.sqrt_mul (by positivity), sqrt_rpow hr, he₂]
  congr 2
  ring

end KPlane
