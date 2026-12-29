-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LADefs
public import KPlaneVisibility.HypSup

/-!
# The annular estimate: large first rotated frequency in dimension five

The transverse estimate at one scale and the supremum of the projected density.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-! ### Elementary inequalities -/

private lemma ennreal_mul_left {b c : ℝ≥0∞} (h : b ≤ c) (a : ℝ≥0∞) : a * b ≤ a * c := by
  gcongr

private lemma ennreal_two_mul_le (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ⊤
  · subst ha; simp [sq]
  · by_cases hb : b = ⊤
    · subst hb; simp [sq]
    · lift a to ℝ≥0 using ha
      lift b to ℝ≥0 using hb
      have h : (2 : ℝ≥0) * (a * b) ≤ a ^ 2 + b ^ 2 := by
        rw [← NNReal.coe_le_coe]
        push_cast
        nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
      have h' := ENNReal.coe_le_coe.mpr h
      simpa using h'

private lemma ennreal_mul_le_amgm (x y : ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    2 * (x * y) ≤ ENNReal.ofReal t * x ^ 2 + ENNReal.ofReal t⁻¹ * y ^ 2 := by
  have h := ennreal_two_mul_le (ENNReal.ofReal √t * x) (ENNReal.ofReal (√t)⁻¹ * y)
  have h1 : (ENNReal.ofReal √t * x) * (ENNReal.ofReal (√t)⁻¹ * y) = x * y := by
    have hst : √t * (√t)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
    calc (ENNReal.ofReal √t * x) * (ENNReal.ofReal (√t)⁻¹ * y)
        = (ENNReal.ofReal √t * ENNReal.ofReal (√t)⁻¹) * (x * y) := by ring
      _ = ENNReal.ofReal (√t * (√t)⁻¹) * (x * y) := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg t)]
      _ = x * y := by rw [hst, ENNReal.ofReal_one, one_mul]
  have h2 : (ENNReal.ofReal √t * x) ^ 2 = ENNReal.ofReal t * x ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg t), Real.sq_sqrt ht.le]
  have h3 : (ENNReal.ofReal (√t)⁻¹ * y) ^ 2 = ENNReal.ofReal t⁻¹ * y ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg t)),
      inv_pow, Real.sq_sqrt ht.le]
  simpa only [h1, h2, h3] using h

open scoped Classical in
/-- The indicator of a proposition. -/
private noncomputable def chi (p : Prop) : ℝ≥0∞ := if p then 1 else 0

private lemma chi_true {p : Prop} (h : p) : chi p = 1 := if_pos h

private lemma chi_false {p : Prop} (h : ¬p) : chi p = 0 := if_neg h

/-! ### Rotations and coordinates -/

private lemma rot_eq_orthIso (Q : OO j) (y : E (j + 1)) : rot Q y = orthIso Q y := rfl

private lemma rot_one (y : E (j + 1)) : rot (1 : OO j) y = y := by
  unfold rot
  rw [OneMemClass.coe_one, Matrix.toLpLin_one]
  rfl

private lemma rot_mul (Q R : OO j) (y : E (j + 1)) : rot (Q * R) y = rot Q (rot R y) := by
  have h := Matrix.toLpLin_mul_same (p := 2) (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)
    (R : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)
  exact LinearMap.congr_fun h y

private lemma rot_rot_inv (Q : OO j) (y : E (j + 1)) : rot Q (rot Q⁻¹ y) = y := by
  rw [← rot_mul, mul_inv_cancel, rot_one]

private lemma norm_rot (Q : OO j) (y : E (j + 1)) : ‖rot Q y‖ = ‖y‖ :=
  (orthIso Q).norm_map y

private lemma rot_sub (Q : OO j) (x y : E (j + 1)) : rot Q (x - y) = rot Q x - rot Q y :=
  map_sub (orthIso Q) x y

private lemma inner_rot_rot (Q : OO j) (x y : E (j + 1)) :
    inner ℝ (rot Q x) (rot Q y) = inner ℝ x y :=
  (orthIso Q).inner_map_map x y

private lemma cont_rot (Q : OO j) : Continuous (rot Q) :=
  la_cont_rot continuous_const continuous_id

private lemma cont_PA (A : Mat k m) : Continuous (PA A) :=
  la_cont_PA continuous_const continuous_id

/-- Rotation acting on the second component of `Z k (j + 1)`. -/
private noncomputable def rotZ (Q : OO j) (z : Z k (j + 1)) : Z k (j + 1) := (z.1, rot Q z.2)

private lemma continuous_rotZ (Q : OO j) : Continuous (rotZ (k := k) Q) :=
  continuous_fst.prodMk (la_cont_rot continuous_const continuous_snd)

private lemma dist_rotZ (Q : OO j) (z₁ z₂ : Z k (j + 1)) :
    dist (rotZ Q z₁) (rotZ Q z₂) = dist z₁ z₂ := by
  simp [rotZ, Prod.dist_eq, rot_eq_orthIso, (orthIso Q).dist_map]

private lemma rotZ_rotZ_inv (Q : OO j) (z : Z k (j + 1)) : rotZ Q (rotZ Q⁻¹ z) = z :=
  Prod.ext rfl (rot_rot_inv Q z.2)

private lemma preimage_rotZ_closedBall (Q : OO j) (x : Z k (j + 1)) (r : ℝ) :
    rotZ Q ⁻¹' Metric.closedBall x r = Metric.closedBall (rotZ Q⁻¹ x) r := by
  ext z
  simp only [mem_preimage, Metric.mem_closedBall]
  rw [← dist_rotZ Q z (rotZ Q⁻¹ x), rotZ_rotZ_inv]

private lemma rotZ_zero (Q : OO j) : rotZ (k := k) Q 0 = 0 :=
  Prod.ext rfl (map_zero (orthIso Q))

private lemma PA_rotMat_rotZ (Q : OO j) (A : Mat k (j + 1)) (z : Z k (j + 1)) :
    PA (rotMat Q A) (rotZ Q z) = rot Q (PA A z) := by
  simp only [PA, rotMat, rotZ, rot]
  rw [map_sub, Matrix.toLpLin_mul_same]
  rfl

private lemma coe_mul_coe_inv (Q : OO j) : (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
    ((Q⁻¹ : OO j) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) = 1 :=
  congrArg Subtype.val (mul_inv_cancel Q)

private lemma rotMat_rotMat_inv (Q : OO j) (A : Mat k (j + 1)) :
    rotMat Q (rotMat Q⁻¹ A) = A := by
  unfold rotMat
  rw [← Matrix.mul_assoc, coe_mul_coe_inv, Matrix.one_mul]

private lemma rotMat_backMat (Q : OO j) (w : Mat k j) (B : E k) :
    rotMat Q (backMat Q w B) = stack B w :=
  rotMat_rotMat_inv Q _

private lemma lowRows_rotMat_backMat (Q : OO j) (w : Mat k j) (B : E k) :
    lowRows (rotMat Q (backMat Q w B)) = w := by
  rw [rotMat_backMat]
  rfl

private lemma tailE_sub (x y : E (j + 1)) : tailE (x - y) = tailE x - tailE y := by
  ext i
  rfl

private lemma norm_E1 (η : E 1) : ‖η‖ = |η 0| := by
  have h : ‖η‖ ^ 2 = |η 0| ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  have h2 := congr_arg Real.sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (abs_nonneg _)] at h2

private lemma rotMat_mem_box (Q : OO j) {A : Mat k (j + 1)} (hA : A ∈ box k (j + 1) 1) :
    rotMat Q A ∈ box k (j + 1) √((j : ℝ) + 1) := by
  intro i l
  have hentry : rotMat Q A i l =
      ∑ a : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i a * A a l := by
    simp [rotMat, Matrix.mul_apply]
  rw [hentry]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a : Fin (j + 1) ↦ (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i a)
    (fun a : Fin (j + 1) ↦ A a l)
  have hQ : ∑ a : Fin (j + 1), ((Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i a) ^ 2 = 1 := by
    have hmul : (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
        star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp Q.2
    have hdiag := congr_fun (congr_fun hmul i) i
    simpa [Matrix.mul_apply, sq] using hdiag
  have hA' : ∑ a : Fin (j + 1), (A a l) ^ 2 ≤ (j : ℝ) + 1 := by
    calc ∑ a : Fin (j + 1), (A a l) ^ 2
        ≤ ∑ _a : Fin (j + 1), (1 : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro a _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hA a l) 2
      _ = (j : ℝ) + 1 := by simp
  refine Real.abs_le_sqrt ?_
  calc (∑ a : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i a * A a l) ^ 2
      ≤ 1 * ∑ a : Fin (j + 1), (A a l) ^ 2 := by simpa [hQ] using hcs
    _ ≤ (j : ℝ) + 1 := by simpa using hA'

/-! ### Boxes -/

private def boxB (k : ℕ) (b₀ : ℝ) : Set (E k) := {B : E k | ∀ i, |B i| ≤ b₀}

private lemma measurableSet_box (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) := by
  have h : box k m b = ⋂ i : Fin m, ⋂ l : Fin k, {A : Mat k m | |A i l| ≤ b} := by
    ext A; simp [box]
  rw [h]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦ ?_
  exact isClosed_le ((continuous_apply l).comp (continuous_apply i)).abs continuous_const
    |>.measurableSet

private lemma measurableSet_boxB (k : ℕ) (b : ℝ) : MeasurableSet (boxB k b) := by
  have h : boxB k b = ⋂ i : Fin k, {B : E k | |B i| ≤ b} := by
    ext B; simp [boxB]
  rw [h]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hc : Continuous fun B : E k ↦ B i := (EuclideanSpace.proj i).continuous
  exact (isClosed_le hc.abs continuous_const).measurableSet

private lemma volume_box_lt_top (k m : ℕ) (b : ℝ) :
    (volume : Measure (Mat k m)) (box k m b) < ⊤ := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin k ↦ Set.Icc (-b) b) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h1 : (volume : Measure (Fin m → Fin k → ℝ))
      (Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin k ↦ Set.Icc (-b) b) < ⊤ :=
    hK.measure_lt_top
  refine lt_of_le_of_lt (measure_mono (μ := (volume : Measure (Fin m → Fin k → ℝ))) ?_) h1
  intro A hA i _ l _
  exact abs_le.mp (hA i l)

private lemma volume_boxB_lt_top (k : ℕ) (b : ℝ) :
    (volume : Measure (E k)) (boxB k b) < ⊤ := by
  have hsub : boxB k b ⊆ Metric.closedBall (0 : E k) (√(k : ℝ) * max b 0) := by
    intro B hB
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖B‖ ^ 2 ≤ (√(k : ℝ) * max b 0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin k, ‖B i‖ ^ 2
          ≤ ∑ _i : Fin k, (max b 0) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hB i).trans (le_max_left _ _)) 2
        _ = (k : ℝ) * (max b 0) ^ 2 := by simp
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _))
  exact (measure_mono hsub).trans_lt (isCompact_closedBall _ _).measure_lt_top

/-! ### The change of variables `A = backMat Q w B` -/

/-- The left multiplication by a rotation, on arrays of numbers. -/
private noncomputable def rotPi (Q : OO j) :
    (Fin (j + 1) → Fin k → ℝ) →ₗ[ℝ] (Fin (j + 1) → Fin k → ℝ) where
  toFun A := (rotMat Q (Matrix.of A) : Mat k (j + 1))
  map_add' A B := Matrix.mul_add (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) (Matrix.of A)
    (Matrix.of B)
  map_smul' c A := Matrix.mul_smul (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) c (Matrix.of A)

private lemma det_rotPi_ne_zero (Q : OO j) : LinearMap.det (rotPi (k := k) Q) ≠ 0 := by
  have h : (rotPi (k := k) Q).comp (rotPi Q⁻¹) = LinearMap.id :=
    LinearMap.ext fun A ↦ rotMat_rotMat_inv Q (Matrix.of A)
  have h2 := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_id] at h2
  exact left_ne_zero_of_mul_eq_one h2

private lemma sum_sq_rotPi (Q : OO j) (A : Fin (j + 1) → Fin k → ℝ) :
    ∑ i, ∑ l, (rotPi Q A i l) ^ 2 = ∑ i, ∑ l, (A i l) ^ 2 := by
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i l ↦ (A i l) ^ 2)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : ∀ v : E (j + 1), ∑ i, (v i) ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have h2 : ∀ i, rotPi Q A i l = rot Q (WithLp.toLp 2 fun a ↦ A a l) i := fun i ↦ rfl
  simp only [h2]
  rw [h1, norm_rot, ← h1]

private lemma mp_rotPi (Q : OO j) : MeasurePreserving (rotPi (k := k) Q) volume volume := by
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin (j + 1) → Fin k → ℝ), S = {A | ∑ i, ∑ l, (A i l) ^ 2 < 1} :=
    ⟨_, rfl⟩
  have hopen : IsOpen S := by
    rw [hS]
    refine isOpen_lt ?_ continuous_const
    fun_prop
  have hpos : (volume : Measure (Fin (j + 1) → Fin k → ℝ)) S ≠ 0 := by
    refine (hopen.measure_pos volume ⟨0, ?_⟩).ne'
    rw [hS]
    simp
  have hfin : (volume : Measure (Fin (j + 1) → Fin k → ℝ)) S ≠ ⊤ := by
    refine ((measure_mono ?_).trans_lt
      (isCompact_closedBall (0 : Fin (j + 1) → Fin k → ℝ) 1).measure_lt_top).ne
    intro A hA
    rw [hS] at hA
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro l
    have h1 : (A i l) ^ 2 ≤ ∑ l', (A i l') ^ 2 :=
      Finset.single_le_sum (f := fun l' ↦ (A i l') ^ 2) (fun l' _ ↦ sq_nonneg _)
        (Finset.mem_univ l)
    have h2 : ∑ l', (A i l') ^ 2 ≤ ∑ i', ∑ l', (A i' l') ^ 2 :=
      Finset.single_le_sum (f := fun i' ↦ ∑ l', (A i' l') ^ 2)
        (fun i' _ ↦ Finset.sum_nonneg fun l' _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).1 (h1.trans (h2.trans (le_of_lt hA)))
  have hpre : rotPi (k := k) Q ⁻¹' S = S := by
    ext A
    rw [hS]
    simp only [mem_preimage, mem_setOf_eq, sum_sq_rotPi]
  have hdet := fun s ↦ Measure.addHaar_preimage_linearMap
    (volume : Measure (Fin (j + 1) → Fin k → ℝ)) (det_rotPi_ne_zero (k := k) Q) s
  have hone : ENNReal.ofReal |(LinearMap.det (rotPi (k := k) Q))⁻¹| = 1 := by
    have h1 := hdet S
    rw [hpre] at h1
    exact (ENNReal.mul_left_inj hpos hfin).1 (h1.symm.trans (one_mul _).symm)
  have hm : Measurable (rotPi (k := k) Q) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, hdet, hone, one_mul]

private lemma mp_stack :
    MeasurePreserving (fun p : Mat k j × E k ↦ stack p.2 p.1)
      ((volume : Measure (Mat k j)).prod (volume : Measure (E k)))
      (volume : Measure (Mat k (j + 1))) := by
  have h0 : MeasurePreserving
      (fun q : (Fin k → ℝ) × (Fin j → Fin k → ℝ) ↦ (Fin.cons q.1 q.2 : Fin (j + 1) → Fin k → ℝ))
      volume volume := by
    have h := MeasurePreserving.symm _
      (volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) ↦ (Fin k → ℝ)) 0)
    have e : (fun q : (Fin k → ℝ) × (Fin j → Fin k → ℝ) ↦
        (Fin.cons q.1 q.2 : Fin (j + 1) → Fin k → ℝ)) =
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) ↦ (Fin k → ℝ)) 0).symm := by
      funext q
      exact (Fin.insertNth_zero' q.1 q.2).symm
    rw [e]
    exact h
  have h1 := (PiLp.volume_preserving_ofLp (Fin k)).prod
    (MeasurePreserving.id (volume : Measure (Fin j → Fin k → ℝ)))
  have h2 : MeasurePreserving Prod.swap
      ((volume : Measure (Fin j → Fin k → ℝ)).prod (volume : Measure (E k)))
      ((volume : Measure (E k)).prod (volume : Measure (Fin j → Fin k → ℝ))) :=
    Measure.measurePreserving_swap
  exact h0.comp (h1.comp h2)

private lemma mp_backMat (Q : OO j) :
    MeasurePreserving (fun p : Mat k j × E k ↦ backMat Q p.1 p.2)
      ((volume : Measure (Mat k j)).prod (volume : Measure (E k)))
      (volume : Measure (Mat k (j + 1))) := by
  have h1 : MeasurePreserving (rotMat Q⁻¹ : Mat k (j + 1) → Mat k (j + 1)) volume volume :=
    mp_rotPi Q⁻¹
  exact h1.comp mp_stack

/-- The bound for the entries after a rotation. -/
private noncomputable def bb (j : ℕ) : ℝ := √((j : ℝ) + 1)

private lemma lintegral_backMat (Q : OO j) {F : Mat k (j + 1) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w : Mat k j, ∫⁻ B : E k, F (backMat Q w B) = ∫⁻ A, F A := by
  have h := mp_backMat (k := k) Q
  have hm : Measurable fun p : Mat k j × E k ↦ F (backMat Q p.1 p.2) := hF.comp h.measurable
  rw [← h.lintegral_comp hF, lintegral_prod _ hm.aemeasurable]

private lemma backMat_not_mem (Q : OO j) {w : Mat k j} {B : E k}
    (h : w ∉ box k j (bb j) ∨ B ∉ boxB k (bb j)) : backMat Q w B ∉ box k (j + 1) 1 := by
  intro hin
  have hrot := rotMat_mem_box Q hin
  rw [rotMat_backMat] at hrot
  rcases h with hw | hB
  · exact hw fun a l ↦ hrot a.succ l
  · exact hB fun l ↦ hrot 0 l

/-- A function that vanishes outside the unit box. -/
private lemma lintegral_eq_backMat (Q : OO j) {F : Mat k (j + 1) → ℝ≥0∞} (hF : Measurable F)
    (h0 : ∀ A, A ∉ box k (j + 1) 1 → F A = 0) :
    ∫⁻ A, F A = ∫⁻ w in box k j (bb j), ∫⁻ B in boxB k (bb j), F (backMat Q w B) := by
  rw [← lintegral_backMat Q hF, ← lintegral_indicator (measurableSet_box k j _)]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w ∈ box k j (bb j)
  · rw [Set.indicator_of_mem hw, ← lintegral_indicator (measurableSet_boxB k _)]
    refine lintegral_congr fun B ↦ ?_
    by_cases hB : B ∈ boxB k (bb j)
    · rw [Set.indicator_of_mem hB]
    · rw [Set.indicator_of_notMem hB, h0 _ (backMat_not_mem Q (Or.inr hB))]
  · rw [Set.indicator_of_notMem hw]
    have h1 : ∀ B, F (backMat Q w B) = 0 := fun B ↦ h0 _ (backMat_not_mem Q (Or.inl hw))
    simp [h1]

private lemma cont_backMat {X : Type*} [TopologicalSpace X] {Q : X → OO j} {w : X → Mat k j}
    {B : X → E k} (hQ : Continuous Q) (hw : Continuous w) (hB : Continuous B) :
    Continuous fun x ↦ backMat (Q x) (w x) (B x) :=
  la_cont_rotMat hQ.inv (la_cont_stack hB hw)

/-! ### Basic properties of `hypDensity` -/

private lemma continuous_hypKer (c r : ℝ) (Q : OO j) (w : Mat k j) (b : E j) :
    Continuous fun z : Z k (j + 1) ↦
      Real.exp (-c * ‖b - (tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1)‖ ^ 2 / r ^ 2) := by
  have h1 : Continuous fun z : Z k (j + 1) ↦
      b - (tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1) :=
    continuous_const.sub ((la_cont_tail (la_cont_rot continuous_const continuous_snd)).sub
      (la_cont_lin continuous_const continuous_fst))
  exact Real.continuous_exp.comp
    (((continuous_const.mul (h1.norm.pow 2)).div_const _))

private lemma integrable_hypKer {c r : ℝ} (hc : 0 ≤ c) (Q : OO j) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (b : E j) :
    Integrable (fun z : Z k (j + 1) ↦
      Real.exp (-c * ‖b - (tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1)‖ ^ 2 / r ^ 2)) ρ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (continuous_hypKer c r Q w b).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)) (sq_nonneg _))

private lemma hypDensity_nonneg (c : ℝ) {r : ℝ} (hr : 0 < r) (Q : OO j) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) (b : E j) :
    0 ≤ hypDensity c r Q w ρ b := by
  unfold hypDensity
  exact mul_nonneg (Real.rpow_nonneg hr.le _) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

private lemma hypDensity_map_rotZ (c r : ℝ) (Q : OO j) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) (b : E j) :
    hypDensity c r 1 w (ρ.map (rotZ Q)) b = hypDensity c r Q w ρ b := by
  unfold hypDensity
  congr 1
  rw [integral_map (continuous_rotZ Q).aemeasurable
    (continuous_hypKer c r 1 w b).aestronglyMeasurable]
  congr 1
  ext z
  simp [rotZ, rot_one]

private lemma hypDensity_sum {c r : ℝ} (hc : 0 ≤ c) (Q : OO j) (w : Mat k j)
    {N : ℕ} (ρ : Fin N → Measure (Z k (j + 1))) [∀ i, IsFiniteMeasure (ρ i)] (b : E j) :
    hypDensity c r Q w (∑ i, ρ i) b = ∑ i, hypDensity c r Q w (ρ i) b := by
  unfold hypDensity
  rw [← Finset.mul_sum, integral_finsetSum_measure fun i _ ↦ integrable_hypKer hc Q w (ρ i) b]

/-! ### The transverse part in rotated coordinates -/

private lemma charFun_rot (Q : OO j) (α : Measure (E (j + 1))) (ξ : E (j + 1)) :
    charFun (α.map (rot Q)) (rot Q ξ) = charFun α ξ := by
  have hs : StronglyMeasurable fun y : E (j + 1) ↦
      Complex.exp ((inner ℝ y (rot Q ξ) : ℝ) * Complex.I) :=
    Continuous.stronglyMeasurable (by fun_prop)
  rw [charFun_apply, charFun_apply,
    integral_map (cont_rot Q).measurable.aemeasurable hs.aestronglyMeasurable]
  simp only [inner_rot_rot]

private lemma map_rotZ_stack (Q : OO j) (w : Mat k j) (B : E k) (ρ : Measure (Z k (j + 1))) :
    (ρ.map (rotZ Q)).map (PA (stack B w)) = (ρ.map (PA (backMat Q w B))).map (rot Q) := by
  rw [Measure.map_map (cont_PA _).measurable (continuous_rotZ Q).measurable,
    Measure.map_map (cont_rot Q).measurable (cont_PA _).measurable]
  congr 1
  funext z
  show PA (stack B w) (rotZ Q z) = rot Q (PA (backMat Q w B) z)
  rw [← rotMat_backMat Q w B, PA_rotMat_rotZ]

private lemma Fwt_gtr_eq_Ftr (M : ℕ) (lam r : ℝ) (Q : OO j) (w : Mat k j) (B : E k)
    (ρ : Measure (Z k (j + 1))) (y : E (j + 1)) :
    Fwt (ρ.map (PA (backMat Q w B))) (gtr M lam r Q) y =
      Ftr M lam r (ρ.map (rotZ Q)) (stack B w) (rot Q y) := by
  have hmp : MeasurePreserving (orthIso Q) volume volume := (orthIso Q).measurePreserving
  have hemb : MeasurableEmbedding (orthIso Q) :=
    (orthIso Q).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  unfold Fwt Ftr
  rw [map_rotZ_stack]
  refine Eq.trans ?_ (hmp.integral_comp hemb _)
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [← rot_eq_orthIso]
  rw [charFun_rot, inner_rot_rot, norm_rot]
  rfl

private lemma cont_charFun_stack (μ : Measure (Z k (j + 1))) [IsFiniteMeasure μ] (w : Mat k j)
    (ξ : E (j + 1)) : Continuous fun B : E k ↦ charFun (μ.map (PA (stack B w))) ξ := by
  have h1 : (fun B : E k ↦ charFun (μ.map (PA (stack B w))) ξ) =
      fun B : E k ↦ ∫ v, Complex.exp ((inner ℝ (PA (stack B w) v) ξ : ℝ) * Complex.I) ∂μ := by
    funext B
    have hs : StronglyMeasurable fun y : E (j + 1) ↦ Complex.exp ((inner ℝ y ξ : ℝ) * Complex.I) :=
      Continuous.stronglyMeasurable (by fun_prop)
    rw [charFun_apply, integral_map (cont_PA _).measurable.aemeasurable hs.aestronglyMeasurable]
  rw [h1]
  have h2 : ∀ {X : Type _} [TopologicalSpace X] {f : X → E (j + 1)}, Continuous f →
      Continuous fun x ↦ Complex.exp ((inner ℝ (f x) ξ : ℝ) * Complex.I) := by
    intro X _ f hf
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (hf.inner continuous_const)).mul continuous_const)
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun B ↦ (h2 (cont_PA (stack B w))).aestronglyMeasurable)
    (fun B ↦ ae_of_all _ fun v ↦ ?_) (integrable_const _) (ae_of_all _ fun v ↦ ?_)
  · rw [Complex.norm_exp_ofReal_mul_I]
  · exact h2 (la_cont_PA (la_cont_stack continuous_id continuous_const) continuous_const)

private lemma gtr_one (M : ℕ) (lam r : ℝ) (ξ : E (j + 1)) : gtr M lam r (1 : OO j) ξ =
    gM M (r ^ 2 * ‖ξ‖ ^ 2 / 2) *
      (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2)) := by
  unfold gtr gfull slo
  rw [rot_one]

private lemma cont_Ftr (M : ℕ) (lam : ℝ) {r : ℝ} (hr : 0 < r) (μ : Measure (Z k (j + 1)))
    [IsFiniteMeasure μ] (w : Mat k j) (y : E (j + 1)) :
    Continuous fun B : E k ↦ Ftr M lam r μ (stack B w) y := by
  unfold Ftr
  simp only [← gtr_one]
  obtain ⟨hg, hc⟩ := la_int_gtr M lam hr (1 : OO j)
  have hfin : ∀ B : E k, IsFiniteMeasure (μ.map (PA (stack B w))) := fun B ↦ inferInstance
  have hmass : ∀ B : E k, (μ.map (PA (stack B w))).real univ = μ.real univ := fun B ↦ by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply (cont_PA _).measurable MeasurableSet.univ, preimage_univ]
  refine continuous_of_dominated (bound := fun ξ ↦ μ.real univ * ‖gtr M lam r (1 : OO j) ξ‖)
    (fun B ↦ (la_int_F (μ.map (PA (stack B w))) hg hc y).aestronglyMeasurable)
    (fun B ↦ ae_of_all _ fun ξ ↦ ?_) (hg.norm.const_mul _) (ae_of_all _ fun ξ ↦ ?_)
  · rw [norm_mul, norm_mul, la_norm_e, mul_one, Complex.norm_real, ← hmass B]
    exact mul_le_mul_of_nonneg_right (norm_charFun_le ξ) (norm_nonneg _)
  · exact ((cont_charFun_stack μ w ξ).mul continuous_const).mul continuous_const

/-- The `n`-th grid point of the projected line. -/
private noncomputable def gridPt (r : ℝ) (n : ℤ) : E 1 := WithLp.toLp 2 fun _ ↦ (n : ℝ) * r

/-- The strip around the `n`-th grid point. -/
private def strip (r : ℝ) (n : ℤ) : Set (E (1 + 1)) :=
  {y | ‖tailE y - gridPt r n‖ ≤ ((1 : ℕ) : ℝ) * r}

/-- The supremum over a strip of the squared transverse part. -/
private noncomputable def supF (M : ℕ) (lam r : ℝ) (μ : Measure (Z 3 (1 + 1))) (w : Mat 3 1)
    (n : ℤ) (B : E 3) : ℝ≥0∞ :=
  ⨆ y ∈ strip r n, ENNReal.ofReal (‖Ftr M lam r μ (stack B w) y‖ ^ 2)

private lemma meas_supF (M : ℕ) (lam : ℝ) {r : ℝ} (hr : 0 < r) (μ : Measure (Z 3 (1 + 1)))
    [IsFiniteMeasure μ] (w : Mat 3 1) (n : ℤ) : Measurable (supF M lam r μ w n) := by
  unfold supF
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun y _ ↦ ?_)
  exact (ENNReal.continuous_ofReal.comp ((cont_Ftr M lam hr μ w y).norm.pow 2)).lowerSemicontinuous

/-! ### Kernels -/

/-- The kernels of the tests. -/
private abbrev KK (k j : ℕ) : Type := ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))

private lemma finKer {N : ℕ} {σ : Fin N → KK k j} (hmass : ∀ A, ∑ i, σ i A univ ≤ 1) (i : Fin N) :
    ProbabilityTheory.IsFiniteKernel (σ i) :=
  ⟨⟨1, ENNReal.one_lt_top, fun A ↦ (Finset.single_le_sum (f := fun l ↦ σ l A univ)
    (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans (hmass A)⟩⟩

private lemma meas_ker {X : Type*} [MeasurableSpace X] (σ : KK k j) [ProbabilityTheory.IsFiniteKernel σ]
    {f : X → Mat k (j + 1)} (hf : Measurable f) {T : Set (X × Z k (j + 1))}
    (hT : MeasurableSet T) : Measurable fun x ↦ σ (f x) {z | (x, z) ∈ T} :=
  ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := σ.comap f hf) hT

private lemma meas_lint {X : Type*} [MeasurableSpace X] (σ : KK k j)
    [ProbabilityTheory.IsFiniteKernel σ] {f : X → Mat k (j + 1)} (hf : Measurable f)
    {g : X × Z k (j + 1) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun x ↦ ∫⁻ z, g (x, z) ∂σ (f x) :=
  Measurable.lintegral_kernel_prod_right' (κ := σ.comap f hf) hg

private lemma meas_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X × Y → ℝ≥0∞}
    (hf : Measurable f) (x : X) : Measurable fun y ↦ f (x, y) :=
  hf.comp measurable_prodMk_left

private lemma meas_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X × Y → ℝ≥0∞}
    (hf : Measurable f) (y : Y) : Measurable fun x ↦ f (x, y) :=
  hf.comp measurable_prodMk_right

/-! ### Cells -/

/-- The projected coordinate. -/
private noncomputable def tc (Q : OO 1) (A : Mat 3 (1 + 1)) (z : Z 3 (1 + 1)) : ℝ :=
  tailE (rot Q (PA A z)) 0

private lemma cont_tc {X : Type*} [TopologicalSpace X] {Q : X → OO 1} {A : X → Mat 3 (1 + 1)}
    {z : X → Z 3 (1 + 1)} (hQ : Continuous Q) (hA : Continuous A) (hz : Continuous z) :
    Continuous fun x ↦ tc (Q x) (A x) (z x) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    (la_cont_tail (la_cont_rot hQ (la_cont_PA hA hz)))

private lemma cont_tc_z (Q : OO 1) (A : Mat 3 (1 + 1)) : Continuous (tc Q A) :=
  cont_tc continuous_const continuous_const continuous_id

private def cellI (r : ℝ) (n : ℤ) : Set ℝ := Ico ((n : ℝ) * r) (((n : ℝ) + 1) * r)

private def cellI3 (r : ℝ) (n : ℤ) : Set ℝ := Ico (((n : ℝ) - 1) * r) (((n : ℝ) + 2) * r)

private lemma meas_cell (Q : OO 1) (A : Mat 3 (1 + 1)) (r : ℝ) (n : ℤ) :
    MeasurableSet {z | tc Q A z ∈ cellI r n} :=
  measurableSet_Ico.preimage (cont_tc_z Q A).measurable

private lemma meas_cell3 (Q : OO 1) (A : Mat 3 (1 + 1)) (r : ℝ) (n : ℤ) :
    MeasurableSet {z | tc Q A z ∈ cellI3 r n} :=
  measurableSet_Ico.preimage (cont_tc_z Q A).measurable

private lemma disj_cell {r : ℝ} (hr : 0 < r) (Q : OO 1) (A : Mat 3 (1 + 1)) :
    Pairwise (Function.onFun Disjoint fun n : ℤ ↦ {z | tc Q A z ∈ cellI r n}) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro z hm hn
  simp only [cellI, mem_setOf_eq, mem_Ico] at hm hn
  have h1 : (m : ℝ) < (n : ℝ) + 1 := lt_of_mul_lt_mul_right (hm.1.trans_lt hn.2) hr.le
  have h2 : (n : ℝ) < (m : ℝ) + 1 := lt_of_mul_lt_mul_right (hn.1.trans_lt hm.2) hr.le
  have h1' : m < n + 1 := by exact_mod_cast h1
  have h2' : n < m + 1 := by exact_mod_cast h2
  omega

private lemma tsum_cellI3_le {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∑' n : ℤ, (cellI3 r n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≤ 3 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊x / r⌋ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, s = {m - 1, m, m + 1} := ⟨_, rfl⟩
  have hsupp : ∀ n : ℤ, n ∉ s → (cellI3 r n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := by
    intro n hn
    refine Set.indicator_of_notMem (fun hmem ↦ hn ?_) _
    simp only [cellI3, mem_Ico] at hmem
    have h1 : (n : ℝ) - 1 ≤ x / r := (le_div_iff₀ hr).mpr hmem.1
    have h2 : x / r < (n : ℝ) + 2 := (div_lt_iff₀ hr).mpr hmem.2
    have hm1 : n - 1 ≤ m := by rw [hm]; exact Int.le_floor.mpr (by push_cast; exact h1)
    have hm2 : (m : ℝ) < (n : ℝ) + 2 := by rw [hm]; exact (Int.floor_le (x / r)).trans_lt h2
    have hm2' : m < n + 2 := by exact_mod_cast hm2
    rw [hs]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [tsum_eq_sum hsupp]
  calc ∑ n ∈ s, (cellI3 r n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
      ≤ ∑ _n ∈ s, (1 : ℝ≥0∞) := Finset.sum_le_sum fun n _ ↦ by
        by_cases h : x ∈ cellI3 r n <;> simp [h]
    _ = (s.card : ℝ≥0∞) := by simp
    _ ≤ 3 := by
        have hcard : s.card ≤ 3 := by rw [hs]; exact Finset.card_le_three
        exact_mod_cast hcard

private lemma tsum_cell3_le {r : ℝ} (hr : 0 < r) (σ : KK 3 1) (Q : OO 1) (A : Mat 3 (1 + 1)) :
    ∑' n : ℤ, σ A {z | tc Q A z ∈ cellI3 r n} ≤ 3 * σ A univ := by
  have h1 : ∀ n : ℤ, σ A {z | tc Q A z ∈ cellI3 r n} =
      ∫⁻ z, (cellI3 r n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (tc Q A z) ∂σ A := fun n ↦
    (lintegral_indicator_one (meas_cell3 Q A r n)).symm
  have hm : ∀ n : ℤ, Measurable fun z ↦
      (cellI3 r n).indicator (fun _ ↦ (1 : ℝ≥0∞)) (tc Q A z) := fun n ↦
    (measurable_const.indicator measurableSet_Ico).comp (cont_tc_z Q A).measurable
  simp only [h1]
  rw [← lintegral_tsum fun n ↦ (hm n).aemeasurable]
  exact (lintegral_mono fun z ↦ tsum_cellI3_le hr _).trans_eq (lintegral_const _)

/-! ### Pairs of points with near projections -/

private noncomputable def pairK {N : ℕ} (σ : Fin N → KK 3 1) (r : ℝ) (p : OO 1 × Mat 3 (1 + 1))
    (z : Z 3 (1 + 1)) : ℝ≥0∞ :=
  ∑ l, σ l p.2 {z' | |tc p.1 p.2 z - tc p.1 p.2 z'| ≤ r}

private noncomputable def pairH {N : ℕ} (σ : Fin N → KK 3 1) (r : ℝ) (p : OO 1 × Mat 3 (1 + 1)) :
    ℝ≥0∞ :=
  ∑ i, ∫⁻ z, pairK σ r p z ∂σ i p.2

private lemma meas_pairK {N : ℕ} (σ : Fin N → KK 3 1) [∀ i, ProbabilityTheory.IsFiniteKernel (σ i)]
    (r : ℝ) : Measurable fun q : (OO 1 × Mat 3 (1 + 1)) × Z 3 (1 + 1) ↦ pairK σ r q.1 q.2 := by
  unfold pairK
  refine Finset.measurable_fun_sum _ fun l _ ↦ ?_
  have hQ : Continuous fun y : ((OO 1 × Mat 3 (1 + 1)) × Z 3 (1 + 1)) × Z 3 (1 + 1) ↦ y.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have hA : Continuous fun y : ((OO 1 × Mat 3 (1 + 1)) × Z 3 (1 + 1)) × Z 3 (1 + 1) ↦ y.1.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hT : MeasurableSet {y : ((OO 1 × Mat 3 (1 + 1)) × Z 3 (1 + 1)) × Z 3 (1 + 1) |
      |tc y.1.1.1 y.1.1.2 y.1.2 - tc y.1.1.1 y.1.1.2 y.2| ≤ r} :=
    (isClosed_le ((cont_tc hQ hA (continuous_snd.comp continuous_fst)).sub
      (cont_tc hQ hA continuous_snd)).abs continuous_const).measurableSet
  exact meas_ker (σ l) (measurable_snd.comp measurable_fst) hT

private lemma meas_pairH {N : ℕ} (σ : Fin N → KK 3 1) [∀ i, ProbabilityTheory.IsFiniteKernel (σ i)]
    (r : ℝ) : Measurable (pairH σ r) := by
  unfold pairH
  exact Finset.measurable_fun_sum _ fun i _ ↦
    meas_lint (σ i) (f := fun p : OO 1 × Mat 3 (1 + 1) ↦ p.2) measurable_snd (meas_pairK σ r)

/-- The squares of the masses of the cells count pairs with near projections. -/
private lemma cells_le {N : ℕ} (σ : Fin N → KK 3 1) {r : ℝ} (hr : 0 < r) (Q : OO 1)
    (A : Mat 3 (1 + 1)) :
    ∑ i, ∑' n : ℤ, (σ i A {z | tc Q A z ∈ cellI r n}) ^ 2 ≤ pairH σ r (Q, A) := by
  unfold pairH
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑' n : ℤ, (σ i A {z | tc Q A z ∈ cellI r n}) ^ 2
      = ∑' n : ℤ, ∫⁻ _ in {z | tc Q A z ∈ cellI r n}, σ i A {z | tc Q A z ∈ cellI r n} ∂σ i A :=
        tsum_congr fun n ↦ by rw [setLIntegral_const, sq]
    _ ≤ ∑' n : ℤ, ∫⁻ z in {z | tc Q A z ∈ cellI r n}, pairK σ r (Q, A) z ∂σ i A := by
        refine ENNReal.tsum_le_tsum fun n ↦ setLIntegral_mono' (meas_cell Q A r n) fun z hz ↦ ?_
        refine (measure_mono (fun z' hz' ↦ ?_)).trans
          (Finset.single_le_sum (f := fun l ↦ σ l A {z' | |tc Q A z - tc Q A z'| ≤ r})
            (fun _ _ ↦ bot_le) (Finset.mem_univ i))
        simp only [cellI, mem_setOf_eq, mem_Ico] at hz hz' ⊢
        rw [abs_le]
        constructor <;> linarith [hz.1, hz.2, hz'.1, hz'.2]
    _ = ∫⁻ z in ⋃ n : ℤ, {z | tc Q A z ∈ cellI r n}, pairK σ r (Q, A) z ∂σ i A :=
        (lintegral_iUnion (meas_cell Q A r) (disj_cell hr Q A) _).symm
    _ ≤ ∫⁻ z, pairK σ r (Q, A) z ∂σ i A := setLIntegral_le_lintegral _ _

/-- The mean over the rotations, by `angular`. -/
private lemma pair_angular (C : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (σ : Fin N → KK 3 1) (r : ℝ),
    0 < r → r ≤ 1 → (∀ A, ∑ i, σ i A univ ≤ 1) →
      (∀ A, Frost ((∑ i, σ i A).map (PA A)) (0.492 : ℝ) C) → ∀ A : Mat 3 (1 + 1),
        ∫⁻ Q, pairH σ r (Q, A) ∂haarO (1 + 1) ≤ ENNReal.ofReal (K * r ^ (0.492 : ℝ)) := by
  obtain ⟨K, hK⟩ := angular (j := 1) le_rfl (h := (0.492 : ℝ)) (C := max C 1) (C₀ := 1)
    (by norm_num) (by norm_num)
  refine ⟨max K 0, le_max_right _ _, fun N σ r hr hr1 hmass hfrost A ↦ ?_⟩
  haveI := finKer hmass
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (E (1 + 1)), ν = (∑ i, σ i A).map (PA A) := ⟨_, rfl⟩
  have hsum : (∑ i, σ i A) univ ≤ 1 := by
    rw [Measure.finsetSum_apply]
    exact hmass A
  haveI : IsFiniteMeasure (∑ i, σ i A) := ⟨hsum.trans_lt ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hν1 : ν univ ≤ ENNReal.ofReal (max C 1) := by
    rw [hν, Measure.map_apply (cont_PA A).measurable MeasurableSet.univ, preimage_univ]
    refine hsum.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hν2 : Frost ν (0.492 : ℝ) (max C 1) := by
    intro x t ht
    rw [hν]
    exact (hfrost A x t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg ht.le _)))
  have hpt : ∀ z, ∫⁻ Q, pairK σ r (Q, A) z ∂haarO (1 + 1) ≤
      ENNReal.ofReal (max K 0 * r ^ (0.492 : ℝ)) := by
    intro z
    have h1 : ∀ Q : OO 1, pairK σ r (Q, A) z =
        ν {y' | ‖tailE (rot Q (PA A z - y'))‖ ≤ 1 * r} := by
      intro Q
      have hs : MeasurableSet {y' : E (1 + 1) | ‖tailE (rot Q (PA A z - y'))‖ ≤ 1 * r} :=
        (isClosed_le (la_cont_tail (la_cont_rot continuous_const
          (continuous_const.sub continuous_id))).norm continuous_const).measurableSet
      rw [hν, Measure.map_apply (cont_PA A).measurable hs, Measure.finsetSum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
      ext z'
      simp only [mem_preimage, mem_setOf_eq, one_mul]
      rw [rot_sub, tailE_sub, norm_E1]
      rfl
    have h2 := hK ν hν2 hν1 (PA A z) r 1 hr hr1 zero_lt_one le_rfl univ MeasurableSet.univ
      (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    rw [Measure.restrict_univ, Real.one_rpow, mul_one] at h2
    simp only [h1]
    exact h2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.rpow_nonneg hr.le _)))
  have hm : Measurable fun q : OO 1 × Z 3 (1 + 1) ↦ pairK σ r (q.1, A) q.2 :=
    (meas_pairK σ r).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  calc ∫⁻ Q, pairH σ r (Q, A) ∂haarO (1 + 1)
      = ∑ i, ∫⁻ Q, ∫⁻ z, pairK σ r (Q, A) z ∂σ i A ∂haarO (1 + 1) := by
        have hi : ∀ i, Measurable fun Q ↦ ∫⁻ z, pairK σ r (Q, A) z ∂σ i A := fun i ↦
          hm.lintegral_prod_right'
        unfold pairH
        exact lintegral_finsetSum _ fun i _ ↦ hi i
    _ = ∑ i, ∫⁻ z, ∫⁻ Q, pairK σ r (Q, A) z ∂haarO (1 + 1) ∂σ i A :=
        Finset.sum_congr rfl fun i _ ↦ lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∑ i, ENNReal.ofReal (max K 0 * r ^ (0.492 : ℝ)) * σ i A univ :=
        Finset.sum_le_sum fun i _ ↦ (lintegral_mono hpt).trans_eq (lintegral_const _)
    _ = ENNReal.ofReal (max K 0 * r ^ (0.492 : ℝ)) * ∑ i, σ i A univ := by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (max K 0 * r ^ (0.492 : ℝ)) * 1 := ennreal_mul_left (hmass A) _
    _ = _ := mul_one _

/-! ### Listed cells -/

/-- The cell `n` is listed for the piece `i`: the tests have much mass near it, on average over the
first rotated row. -/
private def listed {N : ℕ} (σ : Fin N → KK 3 1) (a r : ℝ) (Q : OO 1) (w : Mat 3 1) (i : Fin N)
    (n : ℤ) : Prop :=
  ENNReal.ofReal (r ^ a) ≤
    ∫⁻ B in boxB 3 (bb 1), σ i (backMat Q w B) {z | tc Q (backMat Q w B) z ∈ cellI3 r n}

private lemma count_listed {N : ℕ} (σ : Fin N → KK 3 1) (hmass : ∀ A, ∑ i, σ i A univ ≤ 1) {a r : ℝ}
    (hr : 0 < r) (Q : OO 1) (w : Mat 3 1) :
    ∑' n : ℤ, chi (∃ i, listed σ a r Q w i n) ≤
      ENNReal.ofReal (r ^ (-a)) * (3 * volume (boxB 3 (bb 1))) := by
  haveI := finKer hmass
  have hc : Continuous fun B : E 3 ↦ backMat Q w B :=
    cont_backMat continuous_const continuous_const continuous_id
  have hm : ∀ (i : Fin N) (n : ℤ), Measurable fun B : E 3 ↦
      σ i (backMat Q w B) {z | tc Q (backMat Q w B) z ∈ cellI3 r n} := by
    intro i n
    have hT : MeasurableSet {y : E 3 × Z 3 (1 + 1) | tc Q (backMat Q w y.1) y.2 ∈ cellI3 r n} :=
      measurableSet_Ico.preimage
        (cont_tc continuous_const (hc.comp continuous_fst) continuous_snd).measurable
    exact meas_ker (σ i) hc.measurable hT
  have hm1 : ∀ i : Fin N, Measurable fun B : E 3 ↦ 3 * σ i (backMat Q w B) univ := fun i ↦
    ((ProbabilityTheory.Kernel.measurable_coe (σ i) MeasurableSet.univ).comp
      hc.measurable).const_mul _
  have h1 : ∀ n : ℤ, ENNReal.ofReal (r ^ a) * chi (∃ i, listed σ a r Q w i n) ≤
      ∑ i, ∫⁻ B in boxB 3 (bb 1),
        σ i (backMat Q w B) {z | tc Q (backMat Q w B) z ∈ cellI3 r n} := by
    intro n
    by_cases h : ∃ i, listed σ a r Q w i n
    · rw [chi_true h, mul_one]
      obtain ⟨i, hi⟩ := h
      exact hi.trans (Finset.single_le_sum (f := fun l ↦ ∫⁻ B in boxB 3 (bb 1),
        σ l (backMat Q w B) {z | tc Q (backMat Q w B) z ∈ cellI3 r n})
        (fun _ _ ↦ bot_le) (Finset.mem_univ i))
    · rw [chi_false h, mul_zero]
      exact bot_le
  have h2 : ENNReal.ofReal (r ^ a) * ∑' n : ℤ, chi (∃ i, listed σ a r Q w i n) ≤
      3 * volume (boxB 3 (bb 1)) := by
    calc ENNReal.ofReal (r ^ a) * ∑' n : ℤ, chi (∃ i, listed σ a r Q w i n)
        = ∑' n : ℤ, ENNReal.ofReal (r ^ a) * chi (∃ i, listed σ a r Q w i n) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' n : ℤ, ∑ i, ∫⁻ B in boxB 3 (bb 1),
            σ i (backMat Q w B) {z | tc Q (backMat Q w B) z ∈ cellI3 r n} :=
          ENNReal.tsum_le_tsum h1
      _ = ∑ i, ∑' n : ℤ, ∫⁻ B in boxB 3 (bb 1),
            σ i (backMat Q w B) {z | tc Q (backMat Q w B) z ∈ cellI3 r n} :=
          Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable
      _ = ∑ i, ∫⁻ B in boxB 3 (bb 1), ∑' n : ℤ,
            σ i (backMat Q w B) {z | tc Q (backMat Q w B) z ∈ cellI3 r n} :=
          Finset.sum_congr rfl fun i _ ↦ (lintegral_tsum fun n ↦ (hm i n).aemeasurable).symm
      _ ≤ ∑ i, ∫⁻ B in boxB 3 (bb 1), 3 * σ i (backMat Q w B) univ :=
          Finset.sum_le_sum fun i _ ↦ lintegral_mono fun B ↦ tsum_cell3_le hr (σ i) Q _
      _ = ∫⁻ B in boxB 3 (bb 1), ∑ i, 3 * σ i (backMat Q w B) univ :=
          (lintegral_finsetSum _ fun i _ ↦ hm1 i).symm
      _ ≤ ∫⁻ _ in boxB 3 (bb 1), 3 := by
          refine lintegral_mono fun B ↦ ?_
          rw [← Finset.mul_sum]
          exact (ennreal_mul_left (hmass _) 3).trans_eq (mul_one 3)
      _ = 3 * volume (boxB 3 (bb 1)) := setLIntegral_const _ _
  have h3 := ennreal_mul_left h2 (ENNReal.ofReal (r ^ (-a)))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
    neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h3

private lemma listed_hyp {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (ρ : Fin N → Measure (Z 3 (1 + 1)))
    [∀ i, IsFiniteMeasure (ρ i)] (σ : Fin N → KK 3 1) (hmass : ∀ A, ∑ i, σ i A univ ≤ 1) {a r : ℝ}
    (hr : 0 < r) (Q : OO 1) (w : Mat 3 1) :
    ∑ i, ∑' n : ℤ, chi (listed σ a r Q w i n) *
        ENNReal.ofReal (hypDensity c r Q w (ρ i) (gridPt r n)) ≤
      ENNReal.ofReal (r ^ (-a)) * (3 * volume (boxB 3 (bb 1))) *
        ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w (∑ i, ρ i) b) := by
  have h1 : ∀ n : ℤ, ∑ i, chi (listed σ a r Q w i n) *
      ENNReal.ofReal (hypDensity c r Q w (ρ i) (gridPt r n)) ≤
      chi (∃ i, listed σ a r Q w i n) *
        ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w (∑ i, ρ i) b) := by
    intro n
    by_cases h : ∃ i, listed σ a r Q w i n
    · rw [chi_true h, one_mul]
      calc ∑ i, chi (listed σ a r Q w i n) *
            ENNReal.ofReal (hypDensity c r Q w (ρ i) (gridPt r n))
          ≤ ∑ i, ENNReal.ofReal (hypDensity c r Q w (ρ i) (gridPt r n)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases h' : listed σ a r Q w i n
            · rw [chi_true h', one_mul]
            · rw [chi_false h', zero_mul]
              exact bot_le
        _ = ENNReal.ofReal (hypDensity c r Q w (∑ i, ρ i) (gridPt r n)) := by
            rw [hypDensity_sum hc Q w ρ,
              ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hypDensity_nonneg c hr Q w (ρ i) _]
        _ ≤ _ := le_iSup (fun b ↦ ENNReal.ofReal (hypDensity c r Q w (∑ i, ρ i) b)) _
    · have h0 : ∀ i, chi (listed σ a r Q w i n) = 0 := fun i ↦ chi_false fun hi ↦ h ⟨i, hi⟩
      simp [h0]
  calc _ = ∑' n : ℤ, ∑ i, chi (listed σ a r Q w i n) *
          ENNReal.ofReal (hypDensity c r Q w (ρ i) (gridPt r n)) :=
        (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm
    _ ≤ ∑' n : ℤ, chi (∃ i, listed σ a r Q w i n) *
          ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w (∑ i, ρ i) b) :=
        ENNReal.tsum_le_tsum h1
    _ = (∑' n : ℤ, chi (∃ i, listed σ a r Q w i n)) *
          ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w (∑ i, ρ i) b) := ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul' (count_listed σ hmass hr Q w) le_rfl

/-- The sum over the listed cells. -/
private noncomputable def listS {N : ℕ} (M : ℕ) (lam a r : ℝ) (ρ : Fin N → Measure (Z 3 (1 + 1)))
    (σ : Fin N → KK 3 1) (Q : OO 1) (w : Mat 3 1) (B : E 3) : ℝ≥0∞ :=
  ∑ i, ∑' n : ℤ, chi (listed σ a r Q w i n) * supF M lam r ((ρ i).map (rotZ Q)) w n B

/-- The second factor, by `transverse_scale` and `hypDensity_sup`. -/
private lemma second_factor (M : ℕ) (C R : ℝ) {lam : ℝ} (a : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (W : ℝ), 1 ≤ W → ∀ (N : ℕ) (ρ : Fin N → Measure (Z 3 (1 + 1)))
      (σ : Fin N → KK 3 1) (r : ℝ), 0 < r → r ≤ 1 →
      LAScale (3.492 : ℝ) (0.492 : ℝ) 5 W C R r ρ σ → Frost (∑ i, ρ i) (3.492 : ℝ) (C * W) →
        ∫⁻ Q, (∫⁻ w in box 3 1 (bb 1), ∫⁻ B in boxB 3 (bb 1), listS M lam a r ρ σ Q w B)
          ∂haarO (1 + 1) ≤ ENNReal.ofReal (K * W * r ^ (0.492 - 3 * lam - a)) := by
  have hb : 0 < bb 1 := Real.sqrt_pos.2 (by positivity)
  obtain ⟨Ct, c, hc, ht⟩ := transverse_scale (k := 3) (j := 1) (by norm_num) le_rfl M
    (d := 3.492) (D := 5) (C := C) (R := R) hl0 hl1 hb
  obtain ⟨Cs, hCs, hs⟩ := hypDensity_sup (c := c) (C := C) (R := R) hc hb
  obtain ⟨V, hV0, hV⟩ : ∃ V : ℝ, 0 ≤ V ∧ volume (boxB 3 (bb 1)) = ENNReal.ofReal V :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (volume_boxB_lt_top 3 (bb 1)).ne).symm⟩
  have hCt : 0 ≤ max Ct 0 := le_max_right _ _
  refine ⟨max Ct 0 * (3 * V) * Cs, by positivity, fun W hW N ρ σ r hr hr1 hS hF ↦ ?_⟩
  haveI := hS.fin
  have hrp : ∀ e : ℝ, 0 ≤ r ^ e := fun e ↦ Real.rpow_nonneg hr.le e
  haveI : IsFiniteMeasure (∑ i, ρ i) := ⟨hS.total.trans_lt ENNReal.ofReal_lt_top⟩
  have hsupp : (∑ i, ρ i) (Metric.closedBall 0 R)ᶜ = 0 := by
    rw [Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ hS.supp i
  have hone : ∀ (Q : OO 1) (w : Mat 3 1), w ∈ box 3 1 (bb 1) → ∀ (i : Fin N) (n : ℤ),
      ∫⁻ B in boxB 3 (bb 1), supF M lam r ((ρ i).map (rotZ Q)) w n B ≤
        ENNReal.ofReal (max Ct 0 * r ^ (0.492 - 3 * lam)) *
          ENNReal.ofReal (hypDensity c r Q w (ρ i) (gridPt r n)) := by
    intro Q w hw i n
    have h1 : ((ρ i).map (rotZ Q)) (Metric.closedBall 0 R)ᶜ = 0 := by
      rw [Measure.map_apply (continuous_rotZ Q).measurable
        Metric.isClosed_closedBall.measurableSet.compl, preimage_compl,
        preimage_rotZ_closedBall, rotZ_zero]
      exact hS.supp i
    have h2 : ∀ x, ∀ L : ℝ, 1 ≤ L → ((ρ i).map (rotZ Q)) (Metric.closedBall x (L * r)) ≤
        ENNReal.ofReal (C * L ^ (5 : ℝ) * r ^ (3.492 : ℝ)) := by
      intro x L hL
      rw [Measure.map_apply (continuous_rotZ Q).measurable
        Metric.isClosed_closedBall.measurableSet, preimage_rotZ_closedBall]
      exact (la_le_sum ρ i _).trans (hS.ball _ L hL)
    have h3 := ht ((ρ i).map (rotZ Q)) h1 r hr hr1 h2 w hw (gridPt r n)
    refine (le_of_eq rfl).trans (h3.trans ?_)
    rw [hypDensity_map_rotZ, ← ENNReal.ofReal_mul (mul_nonneg hCt (hrp _))]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (hypDensity_nonneg _ hr _ _ _ _))
    have he : (3.492 : ℝ) - (((1 : ℕ) : ℝ) + 1) - 1 - ((3 : ℕ) : ℝ) * lam = 0.492 - 3 * lam := by
      norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_max_left Ct 0) (hrp _)
  have hin : ∀ (Q : OO 1) (w : Mat 3 1), w ∈ box 3 1 (bb 1) →
      ∫⁻ B in boxB 3 (bb 1), listS M lam a r ρ σ Q w B ≤
        ENNReal.ofReal (max Ct 0 * (3 * V) * r ^ (0.492 - 3 * lam - a)) *
          ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w (∑ i, ρ i) b) := by
    intro Q w hw
    have hm : ∀ (i : Fin N) (n : ℤ), Measurable fun B ↦
        chi (listed σ a r Q w i n) * supF M lam r ((ρ i).map (rotZ Q)) w n B := fun i n ↦
      (meas_supF M lam hr ((ρ i).map (rotZ Q)) w n).const_mul _
    calc ∫⁻ B in boxB 3 (bb 1), listS M lam a r ρ σ Q w B
        = ∑ i, ∑' n : ℤ, ∫⁻ B in boxB 3 (bb 1),
            chi (listed σ a r Q w i n) * supF M lam r ((ρ i).map (rotZ Q)) w n B := by
          unfold listS
          rw [lintegral_finsetSum _ fun i _ ↦ Measurable.tsum (hm i)]
          exact Finset.sum_congr rfl fun i _ ↦ lintegral_tsum fun n ↦ (hm i n).aemeasurable
      _ ≤ ∑ i, ∑' n : ℤ, ENNReal.ofReal (max Ct 0 * r ^ (0.492 - 3 * lam)) *
            (chi (listed σ a r Q w i n) *
              ENNReal.ofReal (hypDensity c r Q w (ρ i) (gridPt r n))) := by
          refine Finset.sum_le_sum fun i _ ↦ ENNReal.tsum_le_tsum fun n ↦ ?_
          rw [lintegral_const_mul _ (meas_supF M lam hr ((ρ i).map (rotZ Q)) w n),
            mul_left_comm]
          exact ennreal_mul_left (hone Q w hw i n) _
      _ = ENNReal.ofReal (max Ct 0 * r ^ (0.492 - 3 * lam)) *
            ∑ i, ∑' n : ℤ, chi (listed σ a r Q w i n) *
              ENNReal.ofReal (hypDensity c r Q w (ρ i) (gridPt r n)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (max Ct 0 * r ^ (0.492 - 3 * lam)) *
            (ENNReal.ofReal (r ^ (-a)) * (3 * volume (boxB 3 (bb 1))) *
              ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w (∑ i, ρ i) b)) :=
          ennreal_mul_left (listed_hyp hc.le ρ σ hS.mass hr Q w) _
      _ = _ := by
          rw [← mul_assoc]
          congr 1
          have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
          rw [hV, h3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (hrp _),
            ← ENNReal.ofReal_mul (mul_nonneg hCt (hrp _))]
          congr 1
          rw [sub_eq_add_neg (0.492 - 3 * lam) a, Real.rpow_add hr]
          ring
  calc ∫⁻ Q, (∫⁻ w in box 3 1 (bb 1), ∫⁻ B in boxB 3 (bb 1), listS M lam a r ρ σ Q w B)
          ∂haarO (1 + 1)
      ≤ ∫⁻ Q, (∫⁻ w in box 3 1 (bb 1),
          ENNReal.ofReal (max Ct 0 * (3 * V) * r ^ (0.492 - 3 * lam - a)) *
            ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w (∑ i, ρ i) b)) ∂haarO (1 + 1) :=
        lintegral_mono fun Q ↦ setLIntegral_mono' (measurableSet_box 3 1 _) (hin Q)
    _ = ENNReal.ofReal (max Ct 0 * (3 * V) * r ^ (0.492 - 3 * lam - a)) *
          ∫⁻ Q, (∫⁻ w in box 3 1 (bb 1),
            ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w (∑ i, ρ i) b)) ∂haarO (1 + 1) := by
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (max Ct 0 * (3 * V) * r ^ (0.492 - 3 * lam - a)) *
          ENNReal.ofReal (Cs * W) :=
        ennreal_mul_left (hs W hW (∑ i, ρ i) hF hS.total hsupp r hr hr1) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by have := hrp (0.492 - 3 * lam - a); positivity)]
        congr 1
        ring

/-! ### The integral over the dense pairs -/

/-- The integrand, cut to the dense pairs. -/
private noncomputable def dF (M : ℕ) (lam a r : ℝ) (μ : Measure (Z k (j + 1))) (κ : KK k j) :
    (Mat k (j + 1) × Z k (j + 1)) × OO j → ℝ≥0∞ :=
  {q : (Mat k (j + 1) × Z k (j + 1)) × OO j | q.2 ∈ denseQ κ a r q.1}.indicator
    fun q ↦ ‖Fwt (μ.map (PA q.1.1)) (gtr M lam r q.2) (PA q.1.1 q.1.2)‖ₑ

private lemma cont_gtr (M : ℕ) (lam r : ℝ) :
    Continuous fun q : OO j × E (j + 1) ↦ gtr M lam r q.1 q.2 := by
  have h1 : Continuous fun q : OO j × E (j + 1) ↦ gfull M r q.2 :=
    (la_cont_gfull M r).comp continuous_snd
  have h2 := la_cont_slo (j := j) lam r
  exact h1.mul (continuous_const.sub h2)

private lemma meas_Fgtr (M : ℕ) (lam r : ℝ) (μ : Measure (Z k (j + 1))) [IsFiniteMeasure μ] :
    Measurable fun q : (Mat k (j + 1) × Z k (j + 1)) × OO j ↦
      ‖Fwt (μ.map (PA q.1.1)) (gtr M lam r q.2) (PA q.1.1 q.1.2)‖ₑ := by
  have hA : Continuous fun q : (Mat k (j + 1) × Z k (j + 1)) × OO j ↦ q.1.1 :=
    continuous_fst.comp continuous_fst
  have hz : Continuous fun q : (Mat k (j + 1) × Z k (j + 1)) × OO j ↦ q.1.2 :=
    continuous_snd.comp continuous_fst
  have hp : Continuous fun q : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦
      (q.1.2, q.2) := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hg := (cont_gtr (j := j) M lam r).comp hp
  have h := la_meas_F μ hA hz hg
  exact h

private lemma meas_dF (M : ℕ) (lam a r : ℝ) (μ : Measure (Z k (j + 1))) [IsFiniteMeasure μ]
    (κ : KK k j) [ProbabilityTheory.IsFiniteKernel κ] : Measurable (dF M lam a r μ κ) := by
  have h1 := meas_Fgtr M lam r μ
  have h2 := la_meas_dense κ a r
  exact h1.indicator h2

/-- The integral over the tests for a fixed matrix. -/
private noncomputable def dG (M : ℕ) (lam a r : ℝ) (μ : Measure (Z k (j + 1))) (κ : KK k j)
    (p : OO j × Mat k (j + 1)) : ℝ≥0∞ :=
  ∫⁻ z, dF M lam a r μ κ ((p.2, z), p.1) ∂κ p.2

private lemma meas_dG (M : ℕ) (lam a r : ℝ) (μ : Measure (Z k (j + 1))) [IsFiniteMeasure μ]
    (κ : KK k j) [ProbabilityTheory.IsFiniteKernel κ] : Measurable (dG M lam a r μ κ) := by
  have h : Measurable fun y : (OO j × Mat k (j + 1)) × Z k (j + 1) ↦
      dF M lam a r μ κ ((y.1.2, y.2), y.1.1) :=
    (meas_dF M lam a r μ κ).comp (((measurable_snd.comp measurable_fst).prodMk
      measurable_snd).prodMk (measurable_fst.comp measurable_fst))
  exact meas_lint κ (f := fun p : OO j × Mat k (j + 1) ↦ p.2) measurable_snd h

private lemma lhs_eq (M : ℕ) (lam a r : ℝ) (μ : Measure (Z k (j + 1))) [IsFiniteMeasure μ]
    (κ : KK k j) [ProbabilityTheory.IsFiniteKernel κ] :
    ∫⁻ p, ∫⁻ Q in denseQ κ a r p,
      ‖Fwt (μ.map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1)
      ∂(Measure.compProd volume κ) =
      ∫⁻ Q, (∫⁻ A, dG M lam a r μ κ (Q, A)) ∂haarO (j + 1) := by
  have h1 : ∀ p : Mat k (j + 1) × Z k (j + 1), ∫⁻ Q in denseQ κ a r p,
      ‖Fwt (μ.map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1) =
      ∫⁻ Q, dF M lam a r μ κ (p, Q) ∂haarO (j + 1) := by
    intro p
    have hx : Measurable fun Q : OO j ↦ (p, Q) := measurable_prodMk_left
    have hs : MeasurableSet (denseQ κ a r p) := hx (la_meas_dense κ a r)
    rw [← lintegral_indicator hs]
    rfl
  simp only [h1]
  have hd := meas_dF M lam a r μ κ
  have hsw := lintegral_lintegral_swap (μ := Measure.compProd volume κ) (ν := haarO (j + 1))
    (f := fun p Q ↦ dF M lam a r μ κ (p, Q)) hd.aemeasurable
  refine hsw.trans (lintegral_congr fun Q ↦ ?_)
  exact Measure.lintegral_compProd (meas_right hd Q)

private lemma sq_rpow_half (s : ℝ≥0∞) : (s ^ (1 / 2 : ℝ)) ^ 2 = s := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma le_rpow_half {x s : ℝ≥0∞} (h : x ^ 2 ≤ s) : x ≤ s ^ (1 / 2 : ℝ) := by
  have h1 : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [← h1]
  exact ENNReal.rpow_le_rpow h (by norm_num)

private lemma dense_listed {N : ℕ} (σ : Fin N → KK 3 1) {a r : ℝ} {Q : OO 1} {w : Mat 3 1}
    {B : E 3} {i : Fin N} {z : Z 3 (1 + 1)} {n : ℤ}
    (hd : Q ∈ denseQ (σ i) a r (backMat Q w B, z))
    (hz : tc Q (backMat Q w B) z ∈ cellI r n) : listed σ a r Q w i n := by
  unfold denseQ at hd
  rw [mem_setOf_eq, lowRows_rotMat_backMat] at hd
  refine hd.trans ?_
  unfold slab
  refine lintegral_mono fun B' ↦ measure_mono fun z' hz' ↦ ?_
  rw [mem_setOf_eq, norm_E1] at hz'
  have h1 : |tc Q (backMat Q w B') z' - tc Q (backMat Q w B) z| ≤ r := hz'
  rw [abs_le] at h1
  simp only [cellI, mem_Ico] at hz
  simp only [cellI3, mem_setOf_eq, mem_Ico]
  constructor <;> linarith [h1.1, h1.2, hz.1, hz.2]

/-- The integral over the tests for a fixed matrix is a sum over the listed cells. -/
private lemma dG_le {N : ℕ} (M : ℕ) (lam a : ℝ) {r : ℝ} (hr : 0 < r)
    (μ : Measure (Z 3 (1 + 1))) (σ : Fin N → KK 3 1) (i : Fin N) (Q : OO 1) (w : Mat 3 1) (B : E 3) :
    dG M lam a r μ (σ i) (Q, backMat Q w B) ≤
      ∑' n : ℤ, chi (listed σ a r Q w i n) *
        (supF M lam r (μ.map (rotZ Q)) w n B ^ (1 / 2 : ℝ) *
          σ i (backMat Q w B) {z | tc Q (backMat Q w B) z ∈ cellI r n}) := by
  have hpt : ∀ z, dF M lam a r μ (σ i) ((backMat Q w B, z), Q) ≤
      ∑' n : ℤ, {z | tc Q (backMat Q w B) z ∈ cellI r n}.indicator (fun _ ↦
        chi (listed σ a r Q w i n) * supF M lam r (μ.map (rotZ Q)) w n B ^ (1 / 2 : ℝ)) z := by
    intro z
    unfold dF
    by_cases hd : Q ∈ denseQ (σ i) a r (backMat Q w B, z)
    · rw [Set.indicator_of_mem (by exact hd)]
      obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊tc Q (backMat Q w B) z / r⌋ := ⟨_, rfl⟩
      have hz : tc Q (backMat Q w B) z ∈ cellI r n := by
        rw [hn]
        exact ⟨(le_div_iff₀ hr).mp (Int.floor_le _), (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)⟩
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [Set.indicator_of_mem (by exact hz), chi_true (dense_listed σ hd hz), one_mul]
      refine le_rpow_half ?_
      have hy : rot Q (PA (backMat Q w B) z) ∈ strip r n := by
        show ‖_‖ ≤ _
        rw [norm_E1]
        show |tc Q (backMat Q w B) z - (n : ℝ) * r| ≤ ((1 : ℕ) : ℝ) * r
        simp only [cellI, mem_Ico] at hz
        rw [Nat.cast_one, one_mul, abs_le]
        constructor <;> linarith [hz.1, hz.2]
      show ‖Fwt (μ.map (PA (backMat Q w B))) (gtr M lam r Q) (PA (backMat Q w B) z)‖ₑ ^ 2 ≤ _
      rw [Fwt_gtr_eq_Ftr, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact le_iSup₂ (f := fun y (_ : y ∈ strip r n) ↦
        ENNReal.ofReal (‖Ftr M lam r (μ.map (rotZ Q)) (stack B w) y‖ ^ 2)) _ hy
    · rw [Set.indicator_of_notMem (by exact hd)]
      exact bot_le
  unfold dG
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_tsum fun n ↦ (measurable_const.indicator (meas_cell Q _ r n)).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_indicator_const (meas_cell Q _ r n), mul_assoc]

/-- Cauchy--Schwarz over the pieces and the listed cells. -/
private lemma two_dG_le {N : ℕ} (M : ℕ) (lam a : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (ρ : Fin N → Measure (Z 3 (1 + 1))) (σ : Fin N → KK 3 1) (Q : OO 1) (w : Mat 3 1) (B : E 3) :
    2 * ∑ i, dG M lam a r (ρ i) (σ i) (Q, backMat Q w B) ≤
      ENNReal.ofReal t * pairH σ r (Q, backMat Q w B) +
        ENNReal.ofReal t⁻¹ * listS M lam a r ρ σ Q w B := by
  have h1 : ∀ i, 2 * dG M lam a r (ρ i) (σ i) (Q, backMat Q w B) ≤
      ENNReal.ofReal t * ∑' n : ℤ,
          (σ i (backMat Q w B) {z | tc Q (backMat Q w B) z ∈ cellI r n}) ^ 2 +
        ENNReal.ofReal t⁻¹ * ∑' n : ℤ,
          chi (listed σ a r Q w i n) * supF M lam r ((ρ i).map (rotZ Q)) w n B := by
    intro i
    refine (ennreal_mul_left (dG_le M lam a hr (ρ i) σ i Q w B) 2).trans ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    by_cases h : listed σ a r Q w i n
    · rw [chi_true h, one_mul, one_mul, mul_comm (supF _ _ _ _ _ _ _ ^ (1 / 2 : ℝ))]
      refine (ennreal_mul_le_amgm _ _ ht).trans_eq ?_
      rw [sq_rpow_half]
    · rw [chi_false h, zero_mul, mul_zero]
      exact bot_le
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (ennreal_mul_left (cells_le σ hr Q _) _) le_rfl

/-- Integration of a pointwise bound in the coordinates of one rotation. -/
private lemma rotation_bound {G P : Mat k (j + 1) → ℝ≥0∞} {S : Mat k j → E k → ℝ≥0∞}
    (hG : Measurable G) (hP : Measurable P) (h0 : ∀ A, A ∉ box k (j + 1) 1 → G A = 0) {s : ℝ≥0∞}
    (hs : s ≠ ⊤) (Q : OO j) (h : ∀ w B, G (backMat Q w B) ≤ P (backMat Q w B) + s * S w B) :
    ∫⁻ A, G A ≤ (∫⁻ A in box k (j + 1) 1, P A) +
      s * ∫⁻ w in box k j (bb j), ∫⁻ B in boxB k (bb j), S w B := by
  have hmP : Measurable ((box k (j + 1) 1).indicator P) :=
    hP.indicator (measurableSet_box k (j + 1) 1)
  have hcb : Continuous fun p : Mat k j × E k ↦ backMat Q p.1 p.2 :=
    cont_backMat continuous_const continuous_fst continuous_snd
  have hm2 : Measurable fun p : Mat k j × E k ↦
      (box k (j + 1) 1).indicator P (backMat Q p.1 p.2) := hmP.comp hcb.measurable
  have hm3 : ∀ w, Measurable fun B : E k ↦ (box k (j + 1) 1).indicator P (backMat Q w B) :=
    fun w ↦ meas_left hm2 w
  have hpt : ∀ w B, G (backMat Q w B) ≤
      (box k (j + 1) 1).indicator P (backMat Q w B) + s * S w B := by
    intro w B
    by_cases hA : backMat Q w B ∈ box k (j + 1) 1
    · rw [Set.indicator_of_mem hA]
      exact h w B
    · rw [h0 _ hA]
      exact bot_le
  calc ∫⁻ A, G A
      = ∫⁻ w in box k j (bb j), ∫⁻ B in boxB k (bb j), G (backMat Q w B) :=
        lintegral_eq_backMat Q hG h0
    _ ≤ ∫⁻ w in box k j (bb j), ∫⁻ B in boxB k (bb j),
          ((box k (j + 1) 1).indicator P (backMat Q w B) + s * S w B) :=
        lintegral_mono fun w ↦ lintegral_mono fun B ↦ hpt w B
    _ = ∫⁻ w in box k j (bb j),
          ((∫⁻ B in boxB k (bb j), (box k (j + 1) 1).indicator P (backMat Q w B)) +
            s * ∫⁻ B in boxB k (bb j), S w B) := by
        refine lintegral_congr fun w ↦ ?_
        rw [lintegral_add_left (hm3 w), lintegral_const_mul' _ _ hs]
    _ = (∫⁻ w in box k j (bb j), ∫⁻ B in boxB k (bb j),
          (box k (j + 1) 1).indicator P (backMat Q w B)) +
          s * ∫⁻ w in box k j (bb j), ∫⁻ B in boxB k (bb j), S w B := by
        rw [lintegral_add_left hm2.lintegral_prod_right', lintegral_const_mul' _ _ hs]
    _ = _ := by
        rw [← lintegral_eq_backMat Q hmP fun A hA ↦ Set.indicator_of_notMem hA _,
          lintegral_indicator (measurableSet_box k (j + 1) 1)]

private lemma dG_zero (M : ℕ) (lam a r : ℝ) (μ : Measure (Z k (j + 1))) (κ : KK k j) (Q : OO j)
    {A : Mat k (j + 1)} (h : κ A = 0) : dG M lam a r μ κ (Q, A) = 0 := by
  unfold dG
  show ∫⁻ z, _ ∂κ A = 0
  rw [h, lintegral_zero_measure]

/-- The estimate for one rotation. -/
private lemma one_rotation {N : ℕ} (M : ℕ) (lam a : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (ρ : Fin N → Measure (Z 3 (1 + 1))) [∀ i, IsFiniteMeasure (ρ i)] (σ : Fin N → KK 3 1)
    [∀ i, ProbabilityTheory.IsFiniteKernel (σ i)]
    (h0 : ∀ i A, A ∉ box 3 (1 + 1) 1 → σ i A = 0) (Q : OO 1) :
    2 * ∑ i, ∫⁻ A, dG M lam a r (ρ i) (σ i) (Q, A) ≤
      ENNReal.ofReal t * (∫⁻ A in box 3 (1 + 1) 1, pairH σ r (Q, A)) +
        ENNReal.ofReal t⁻¹ *
          ∫⁻ w in box 3 1 (bb 1), ∫⁻ B in boxB 3 (bb 1), listS M lam a r ρ σ Q w B := by
  have hmG : ∀ i, Measurable fun A ↦ dG M lam a r (ρ i) (σ i) (Q, A) := fun i ↦
    meas_left (meas_dG M lam a r (ρ i) (σ i)) Q
  have hmS : Measurable fun A ↦ ∑ i, dG M lam a r (ρ i) (σ i) (Q, A) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hmG i
  have hmP : Measurable fun A ↦ ENNReal.ofReal t * pairH σ r (Q, A) :=
    (meas_left (meas_pairH σ r) Q).const_mul _
  have key := rotation_bound (hmS.const_mul 2) hmP
    (fun A hA ↦ by
      rw [Finset.sum_eq_zero fun i _ ↦ dG_zero M lam a r (ρ i) (σ i) Q (h0 i A hA), mul_zero])
    (ENNReal.ofReal_ne_top (r := t⁻¹)) Q (fun w B ↦ two_dG_le M lam a hr ht ρ σ Q w B)
  rwa [lintegral_const_mul _ hmS, lintegral_finsetSum _ fun i _ ↦ hmG i,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at key

/-- The first factor, by `angular`. -/
private lemma first_factor (C : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (σ : Fin N → KK 3 1) (r : ℝ),
    0 < r → r ≤ 1 → (∀ A, ∑ i, σ i A univ ≤ 1) →
      (∀ A, Frost ((∑ i, σ i A).map (PA A)) (0.492 : ℝ) C) →
        ∫⁻ Q, (∫⁻ A in box 3 (1 + 1) 1, pairH σ r (Q, A)) ∂haarO (1 + 1) ≤
          ENNReal.ofReal (K * r ^ (0.492 : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := pair_angular C
  obtain ⟨V, hV0, hV⟩ : ∃ V : ℝ, 0 ≤ V ∧
      (volume : Measure (Mat 3 (1 + 1))) (box 3 (1 + 1) 1) = ENNReal.ofReal V :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (volume_box_lt_top 3 (1 + 1) 1).ne).symm⟩
  refine ⟨K * V, by positivity, fun N σ r hr hr1 hmass hfrost ↦ ?_⟩
  haveI := finKer hmass
  have hrp : 0 ≤ r ^ (0.492 : ℝ) := Real.rpow_nonneg hr.le _
  rw [lintegral_lintegral_swap (f := fun Q A ↦ pairH σ r (Q, A)) (meas_pairH σ r).aemeasurable]
  refine (lintegral_mono fun A ↦ hK N σ r hr hr1 hmass hfrost A).trans_eq ?_
  rw [setLIntegral_const, hV, ← ENNReal.ofReal_mul (mul_nonneg hK0 hrp)]
  congr 1
  ring

private lemma combine {r W C₁ C₂ lam a : ℝ} (hr : 0 < r) (hW : 0 < W) :
    √W * r ^ ((-3 * lam - a) / 2) * (C₁ * r ^ (0.492 : ℝ)) +
      (√W * r ^ ((-3 * lam - a) / 2))⁻¹ * (C₂ * W * r ^ (0.492 - 3 * lam - a)) =
      2 * ((C₁ + C₂) / 2 * √W * r ^ ((0.984 - 3 * lam - a) / 2)) := by
  have hs : 0 < √W := Real.sqrt_pos.2 hW
  have h1 : r ^ ((-3 * lam - a) / 2) * r ^ (0.492 : ℝ) = r ^ ((0.984 - 3 * lam - a) / 2) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have h2 : (r ^ ((-3 * lam - a) / 2))⁻¹ * r ^ (0.492 - 3 * lam - a) =
      r ^ ((0.984 - 3 * lam - a) / 2) := by
    rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  have h3 : (√W)⁻¹ * W = √W := by
    rw [inv_mul_eq_iff_eq_mul₀ hs.ne', Real.mul_self_sqrt hW.le]
  calc _ = C₁ * √W * (r ^ ((-3 * lam - a) / 2) * r ^ (0.492 : ℝ)) +
        C₂ * ((√W)⁻¹ * W) * ((r ^ ((-3 * lam - a) / 2))⁻¹ * r ^ (0.492 - 3 * lam - a)) := by
        rw [mul_inv]
        ring
    _ = _ := by
        rw [h1, h2, h3]
        ring

/-- (S3), transverse part, for `k = 3`, `j = 1` and a source of mass `W`. -/
theorem la_tr_five {M : ℕ} (hM : 5 ≤ M) {C R lam : ℝ} (a : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (W : ℝ), 1 ≤ W → ∀ (N : ℕ) (ρ : Fin N → Measure (Z 3 (1 + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat 3 (1 + 1)) (Z 3 (1 + 1))) (r : ℝ), 0 < r → r ≤ 1 →
      LAScale (3.492 : ℝ) (0.492 : ℝ) 5 W C R r ρ σ → Frost (∑ i, ρ i) (3.492 : ℝ) (C * W) →
        ∑ i, ∫⁻ p, ∫⁻ Q in denseQ (σ i) a r p,
          ‖Fwt ((ρ i).map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (1 + 1)
          ∂(Measure.compProd volume (σ i)) ≤
            ENNReal.ofReal (C' * √W * r ^ ((0.984 - 3 * lam - a) / 2)) := by
  obtain ⟨C₁, hC₁, h1⟩ := first_factor C
  obtain ⟨C₂, hC₂, h2⟩ := second_factor M C R a hl0 hl1
  refine ⟨(C₁ + C₂) / 2, by positivity, fun W hW N ρ σ r hr hr1 hS hF ↦ ?_⟩
  have hW0 : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hrp : ∀ e : ℝ, 0 < r ^ e := fun e ↦ Real.rpow_pos_of_pos hr e
  haveI := hS.fin
  haveI := finKer hS.mass
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = √W * r ^ ((-3 * lam - a) / 2) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact mul_pos (Real.sqrt_pos.2 hW0) (hrp _)
  have hmQ : ∀ i, Measurable fun Q ↦ ∫⁻ A, dG M lam a r (ρ i) (σ i) (Q, A) := fun i ↦
    (meas_dG M lam a r (ρ i) (σ i)).lintegral_prod_right'
  have hmP : Measurable fun Q ↦
      ENNReal.ofReal t * ∫⁻ A in box 3 (1 + 1) 1, pairH σ r (Q, A) :=
    ((meas_pairH σ r).lintegral_prod_right').const_mul _
  have key : 2 * ∑ i, ∫⁻ p, ∫⁻ Q in denseQ (σ i) a r p,
      ‖Fwt ((ρ i).map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (1 + 1)
      ∂(Measure.compProd volume (σ i)) ≤
      2 * ENNReal.ofReal ((C₁ + C₂) / 2 * √W * r ^ ((0.984 - 3 * lam - a) / 2)) := by
    simp only [lhs_eq]
    calc 2 * ∑ i, ∫⁻ Q, (∫⁻ A, dG M lam a r (ρ i) (σ i) (Q, A)) ∂haarO (1 + 1)
        = ∫⁻ Q, (2 * ∑ i, ∫⁻ A, dG M lam a r (ρ i) (σ i) (Q, A)) ∂haarO (1 + 1) := by
          rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ ↦ hmQ i),
            lintegral_finsetSum _ fun i _ ↦ hmQ i]
      _ ≤ ∫⁻ Q, (ENNReal.ofReal t * (∫⁻ A in box 3 (1 + 1) 1, pairH σ r (Q, A)) +
            ENNReal.ofReal t⁻¹ *
              ∫⁻ w in box 3 1 (bb 1), ∫⁻ B in boxB 3 (bb 1), listS M lam a r ρ σ Q w B)
            ∂haarO (1 + 1) :=
          lintegral_mono fun Q ↦ one_rotation M lam a hr ht0 ρ σ hS.inBox Q
      _ = ENNReal.ofReal t *
            (∫⁻ Q, (∫⁻ A in box 3 (1 + 1) 1, pairH σ r (Q, A)) ∂haarO (1 + 1)) +
          ENNReal.ofReal t⁻¹ *
            ∫⁻ Q, (∫⁻ w in box 3 1 (bb 1), ∫⁻ B in boxB 3 (bb 1), listS M lam a r ρ σ Q w B)
              ∂haarO (1 + 1) := by
          rw [lintegral_add_left hmP, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal t * ENNReal.ofReal (C₁ * r ^ (0.492 : ℝ)) +
          ENNReal.ofReal t⁻¹ * ENNReal.ofReal (C₂ * W * r ^ (0.492 - 3 * lam - a)) :=
          add_le_add (ennreal_mul_left (h1 N σ r hr hr1 hS.mass hS.frost') _)
            (ennreal_mul_left (h2 W hW N ρ σ r hr hr1 hS hF) _)
      _ = ENNReal.ofReal (2 * ((C₁ + C₂) / 2 * √W * r ^ ((0.984 - 3 * lam - a) / 2))) := by
          have p1 : 0 ≤ C₁ * r ^ (0.492 : ℝ) := mul_nonneg hC₁ (hrp _).le
          have p2 : 0 ≤ C₂ * W * r ^ (0.492 - 3 * lam - a) :=
            mul_nonneg (mul_nonneg hC₂ hW0.le) (hrp _).le
          rw [← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le),
            ← ENNReal.ofReal_add (mul_nonneg ht0.le p1) (mul_nonneg (inv_nonneg.2 ht0.le) p2),
            ht, combine hr hW0]
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          simp
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 key

end KPlane
