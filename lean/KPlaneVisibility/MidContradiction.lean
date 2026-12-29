-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.MidScales
public import KPlaneVisibility.Remez

/-!
# Section 6: interpolation in a cube

A polynomial cannot be small at many separated points and large on average next to them.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-! ### Elementary norm, coordinate, and asymptotic helpers -/

private lemma norm_sq_eq_sum (v : E m) : ‖v‖ ^ 2 = ∑ a : Fin m, (v a) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 1; ext a; rw [Real.norm_eq_abs, sq_abs]

private lemma abs_apply_le_norm (x : E m) (a : Fin m) : |x a| ≤ ‖x‖ := by
  have h1 : (x a) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    exact Finset.single_le_sum (fun b _ ↦ sq_nonneg (x b)) (Finset.mem_univ a)
  nlinarith [sq_abs (x a), abs_nonneg (x a), norm_nonneg x]

private lemma continuous_coord (a : Fin m) : Continuous (fun y : E m ↦ y a) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have hle : |y a - x a| ≤ ‖y - x‖ := by simpa using abs_apply_le_norm (y - x) a
  exact lt_of_le_of_lt hle (by simpa [dist_eq_norm] using hy)

private lemma eventually_mul_rpow_lt {e A B : ℝ} (he : 0 < e) (hB : 0 < B) :
    ∀ᶠ i : ℕ in atTop, A * ((2 : ℝ)⁻¹ ^ i) ^ e < B := by
  have hbase_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ e := Real.rpow_nonneg (by norm_num) e
  have hbase_lt : (2 : ℝ)⁻¹ ^ e < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) he
  have h0 : Tendsto (fun i : ℕ ↦ ((2 : ℝ)⁻¹ ^ e) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt
  have h1 : Tendsto (fun i : ℕ ↦ ((2 : ℝ)⁻¹ ^ i) ^ e) atTop (𝓝 0) := by
    refine h0.congr fun i ↦ ?_
    rw [← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ e) i, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      ← Real.rpow_natCast ((2 : ℝ)⁻¹) i, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      mul_comm]
  have h2 : Tendsto (fun i : ℕ ↦ A * ((2 : ℝ)⁻¹ ^ i) ^ e) atTop (𝓝 0) := by
    simpa [mul_zero] using h1.const_mul A
  exact h2.eventually (Iio_mem_nhds hB)

private lemma rpow_one_sub_le_t0 {c : ℝ} (hc1 : c ≤ 1) (i : ℕ) :
    ((2 : ℝ)⁻¹ ^ i) ^ (1 - c) ≤ (2 : ℝ)⁻¹ ^ ⌊(1 - c) * (i : ℝ)⌋₊ := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.2 hc1
  have hfl : (⌊(1 - c) * (i : ℝ)⌋₊ : ℝ) ≤ (1 - c) * (i : ℝ) :=
    Nat.floor_le (mul_nonneg h1c (Nat.cast_nonneg i))
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) i, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ← Real.rpow_natCast ((2 : ℝ)⁻¹)]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)

/-! ### Cutoff, bump, and mollifier properties -/

private lemma cutoff_nonneg (ξ : E m) : 0 ≤ cutoff ξ :=
  Real.smoothTransition.nonneg _

private lemma cutoff_le_one (ξ : E m) : cutoff ξ ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma cutoff_eq_one {ξ : E m} (hξ : ‖ξ‖ ≤ 1) : cutoff ξ = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg ξ]

private lemma cutoff_eq_zero {ξ : E m} (hξ : Real.sqrt 2 ≤ ‖ξ‖) : cutoff ξ = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h2 : (Real.sqrt 2) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h2
  linarith

private lemma cutoff_continuous (m : ℕ) : Continuous (cutoff (m := m)) := by
  have hst : Continuous Real.smoothTransition :=
    (Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).continuous
  exact hst.comp (continuous_const.sub (continuous_norm.pow 2))

private lemma cutoff_hasCompactSupport (m : ℕ) : HasCompactSupport (cutoff (m := m)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E m) (Real.sqrt 2)) ?_
  intro ξ hξ
  by_contra hnot
  have hlt : Real.sqrt 2 < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
  exact hξ (cutoff_eq_zero hlt.le)

private lemma cutoff_integrable (m : ℕ) : Integrable (cutoff (m := m)) volume :=
  (cutoff_continuous m).integrable_of_hasCompactSupport (cutoff_hasCompactSupport m)

private lemma integral_cutoff_pos (m : ℕ) : 0 < ∫ ξ : E m, cutoff ξ := by
  have hvol_pos : 0 < volume.real (Metric.closedBall (0 : E m) 1) := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ measure_closedBall_lt_top.ne
    have hball : 0 < volume (Metric.ball (0 : E m) 1) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 zero_lt_one)
    exact (lt_of_lt_of_le hball (measure_mono Metric.ball_subset_closedBall)).ne'
  calc 0 < volume.real (Metric.closedBall (0 : E m) 1) := hvol_pos
    _ = ∫ _ in Metric.closedBall (0 : E m) 1, (1 : ℝ) := by
        simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    _ = ∫ ξ in Metric.closedBall (0 : E m) 1, cutoff ξ := by
        refine setIntegral_congr_fun measurableSet_closedBall fun ξ hξ ↦ ?_
        exact (cutoff_eq_one (by simpa [Metric.mem_closedBall, dist_eq_norm] using hξ)).symm
    _ ≤ ∫ ξ : E m, cutoff ξ :=
        setIntegral_le_integral (cutoff_integrable m) (Eventually.of_forall cutoff_nonneg)

private lemma integral_cutoff_smul (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ y : E m, cutoff (r⁻¹ • y) = r ^ (m : ℝ) * ∫ ξ : E m, cutoff ξ := by
  have hdim : Module.finrank ℝ (E m) = m := by
    simpa using Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E m)) (cutoff (m := m)) hr.le,
    hdim, smul_eq_mul, Real.rpow_natCast]

private lemma bump_nonneg (m : ℕ) {r : ℝ} (hr : 0 < r) (y : E m) : 0 ≤ bump r y :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (cutoff_nonneg _)) (integral_cutoff_pos m).le

private lemma bump_le (m : ℕ) {r : ℝ} (hr : 0 < r) (y : E m) :
    bump r y ≤ r ^ (-(m : ℝ)) / ∫ ξ : E m, cutoff ξ := by
  refine div_le_div_of_nonneg_right ?_ (integral_cutoff_pos m).le
  exact mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) (cutoff_le_one _)

private lemma bump_eq_zero (m : ℕ) {r : ℝ} (hr : 0 < r) {y : E m} (hy : Real.sqrt 2 * r ≤ ‖y‖) :
    bump r y = 0 := by
  unfold bump
  have hsmul : Real.sqrt 2 ≤ ‖r⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div]
    exact (le_div_iff₀ hr).2 hy
  rw [cutoff_eq_zero hsmul, mul_zero, zero_div]

private lemma bump_continuous (m : ℕ) {r : ℝ} (hr : 0 < r) : Continuous (bump (m := m) r) := by
  show Continuous (fun y : E m ↦ r ^ (-(m : ℝ)) * cutoff (r⁻¹ • y) / ∫ ξ : E m, cutoff ξ)
  refine Continuous.div_const ?_ _
  refine Continuous.mul continuous_const ?_
  exact (cutoff_continuous m).comp (continuous_const_smul r⁻¹)

private lemma integral_bump_eq_one (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ y : E m, bump r y = 1 := by
  unfold bump
  have hpos : (∫ ξ : E m, cutoff ξ) ≠ 0 := (integral_cutoff_pos m).ne'
  rw [integral_div, integral_const_mul, integral_cutoff_smul m hr, ← mul_assoc,
    ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul, div_self hpos]

private lemma mollM_nonneg (α : Measure (E m)) {r : ℝ} (hr : 0 < r) (p : E m) :
    0 ≤ mollM r α p :=
  integral_nonneg fun _ ↦ bump_nonneg m hr _

private lemma continuous_mollM (α : Measure (E m)) [IsFiniteMeasure α] {r : ℝ} (hr : 0 < r) :
    Continuous (mollM r α) := by
  set B : ℝ := r ^ (-(m : ℝ)) / ∫ ξ : E m, cutoff ξ
  refine continuous_of_dominated (F := fun p x ↦ bump r (p - x)) (bound := fun _ ↦ B) ?_ ?_
    (integrable_const B) ?_
  · intro p
    exact ((bump_continuous m hr).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro p
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (bump_nonneg m hr _)]
    exact bump_le m hr _
  · refine Eventually.of_forall fun x ↦ ?_
    exact (bump_continuous m hr).comp (continuous_id.sub continuous_const)

private lemma continuous_moll_of_continuous {f : E m → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    Continuous (moll r f) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hmem : Metric.closedBall p₀ 1 ∈ 𝓝 p₀ := Metric.closedBall_mem_nhds p₀ zero_lt_one
  refine ContinuousOn.continuousAt ?_ hmem
  rw [continuousOn_iff_continuous_restrict]
  set K : Set (E m) := Metric.closedBall p₀ (1 + Real.sqrt 2 * r)
  obtain ⟨M, hM⟩ := (isCompact_closedBall p₀ (1 + Real.sqrt 2 * r)).exists_bound_of_continuousOn
    hf.continuousOn
  set B : ℝ := r ^ (-(m : ℝ)) / ∫ ξ : E m, cutoff ξ
  have hB_nn : 0 ≤ B := div_nonneg (Real.rpow_nonneg hr.le _) (integral_cutoff_pos m).le
  set bound : E m → ℝ := K.indicator (fun _ ↦ B * max M 0)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    haveI : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact integrable_const (B * max M 0)
  refine continuous_of_dominated
    (F := fun (p : Metric.closedBall p₀ 1) (y : E m) ↦ bump r (p.1 - y) * f y)
    (bound := bound) ?_ ?_ hbound_int ?_
  · intro p
    exact (((bump_continuous m hr).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
  · intro p
    refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ K
    · simp only [bound, indicator_of_mem hy, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (bump_nonneg m hr _)]
      have hfy : |f y| ≤ max M 0 :=
        (by simpa [Real.norm_eq_abs] using hM y hy : |f y| ≤ M).trans (le_max_left _ _)
      exact mul_le_mul (bump_le m hr _) hfy (abs_nonneg _) hB_nn
    · have hfar : Real.sqrt 2 * r ≤ ‖p.1 - y‖ := by
        have hp : ‖p.1 - p₀‖ ≤ 1 := by
          have hp' := p.2
          rw [Metric.mem_closedBall, dist_eq_norm] at hp'
          exact hp'
        have hy' : 1 + Real.sqrt 2 * r < ‖y - p₀‖ := by
          simpa [K, Metric.mem_closedBall, dist_eq_norm, not_le] using hy
        have htri : ‖y - p₀‖ ≤ ‖y - p.1‖ + ‖p.1 - p₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - p.1) (p.1 - p₀)
        rw [norm_sub_rev y p.1] at htri
        linarith
      rw [bump_eq_zero m hr hfar, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hB_nn (le_max_right _ _)) y
  · refine Eventually.of_forall fun y ↦ ?_
    exact ((bump_continuous m hr).comp (continuous_subtype_val.sub continuous_const)).mul continuous_const

private lemma moll_le_of_le_on_closedBall {f : E m → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r)
    (p : E m) {M : ℝ} (hM : ∀ y ∈ Metric.closedBall p (Real.sqrt 2 * r), f y ≤ M) :
    moll r f p ≤ M := by
  have hsupp_f : HasCompactSupport (fun y : E m ↦ bump r (p - y) * f y) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (Real.sqrt 2 * r)) ?_
    intro y hy
    by_contra hnot
    have hfar : Real.sqrt 2 * r ≤ ‖p - y‖ := by
      have : Real.sqrt 2 * r < ‖y - p‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
      rw [norm_sub_rev]; linarith
    exact hy (by simp [bump_eq_zero m hr hfar])
  have hint1 : Integrable (fun y : E m ↦ bump r (p - y) * f y) volume :=
    (((bump_continuous m hr).comp (continuous_const.sub continuous_id)).mul hf).integrable_of_hasCompactSupport hsupp_f
  have hsupp_b : HasCompactSupport (fun y : E m ↦ bump r (p - y)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (Real.sqrt 2 * r)) ?_
    intro y hy
    by_contra hnot
    have hfar : Real.sqrt 2 * r ≤ ‖p - y‖ := by
      have : Real.sqrt 2 * r < ‖y - p‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
      rw [norm_sub_rev]; linarith
    exact hy (bump_eq_zero m hr hfar)
  have hint2 : Integrable (fun y : E m ↦ bump r (p - y) * M) volume :=
    (((bump_continuous m hr).comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport hsupp_b).mul_const M
  calc moll r f p
      = ∫ y, bump r (p - y) * f y := rfl
    _ ≤ ∫ y, bump r (p - y) * M := by
        refine integral_mono hint1 hint2 fun y ↦ ?_
        by_cases hy : y ∈ Metric.closedBall p (Real.sqrt 2 * r)
        · exact mul_le_mul_of_nonneg_left (hM y hy) (bump_nonneg m hr _)
        · have hfar : Real.sqrt 2 * r ≤ ‖p - y‖ := by
            have : Real.sqrt 2 * r < ‖y - p‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
            rw [norm_sub_rev]; linarith
          simp [bump_eq_zero m hr hfar]
    _ = (∫ y, bump r (p - y)) * M := integral_mul_const M _
    _ = (∫ y, bump r y) * M := by rw [MeasureTheory.integral_sub_left_eq_self (bump r) volume p]
    _ = M := by rw [integral_bump_eq_one m hr, one_mul]

private lemma integrable_of_continuous_support {η : Measure (E m)} [IsFiniteMeasure η]
    {R : ℝ} (hη_supp : η (Metric.closedBall 0 R)ᶜ = 0) {f : E m → ℝ} (hf : Continuous f) :
    Integrable f η := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E m) R).exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const M).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_iff.2 hη_supp] with p hp
  exact hM p hp

private lemma markov_real {η : Measure (E m)} [IsFiniteMeasure η] {f : E m → ℝ}
    (hf_int : Integrable f η) (hf_nn : ∀ p, 0 ≤ f p) {t : ℝ}
    (hS : MeasurableSet {p | t < f p}) :
    t * η.real {p | t < f p} ≤ ∫ p, f p ∂η := by
  calc t * η.real {p | t < f p}
      = ∫ _ in {p | t < f p}, t ∂η := by
        simp only [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
    _ ≤ ∫ p in {p | t < f p}, f p ∂η :=
        setIntegral_mono_on (integrable_const t).integrableOn hf_int.integrableOn hS
          (fun _ hp ↦ le_of_lt hp)
    _ ≤ ∫ p, f p ∂η :=
        setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)

private lemma measureReal_biUnion_finset_le {ι : Type*} (η : Measure (E m)) [IsFiniteMeasure η]
    (s : Finset ι) (f : ι → Set (E m)) :
    η.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, η.real (f i) := by
  classical
  have hle : η (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, η (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measure_union_le _ _).trans (add_le_add le_rfl ih)
  simp only [measureReal_def]
  calc (η (⋃ i ∈ s, f i)).toReal
      ≤ (∑ i ∈ s, η (f i)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top η _) hle
    _ = ∑ i ∈ s, (η (f i)).toReal :=
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top η _

/-! ### Grid cells, Cauchy--Schwarz, colouring, and pigeonhole -/

private noncomputable def gridIdx (h : ℝ) (x : E m) : Fin m → ℤ :=
  fun a ↦ ⌊x a / h⌋

private def gridCell (h : ℝ) (q : Fin m → ℤ) : Set (E m) :=
  {x | gridIdx h x = q}

private noncomputable def gridBox (m : ℕ) (R h : ℝ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-(⌊R / h⌋₊ + 1 : ℤ)) (⌊R / h⌋₊ + 1 : ℤ))

private lemma mem_gridCell_iff {h : ℝ} (hh : 0 < h) {q : Fin m → ℤ} {x : E m} :
    x ∈ gridCell h q ↔ ∀ a : Fin m, (q a : ℝ) * h ≤ x a ∧ x a < ((q a : ℝ) + 1) * h := by
  simp only [gridCell, gridIdx, mem_setOf_eq, funext_iff, Int.floor_eq_iff,
    le_div_iff₀ hh, div_lt_iff₀ hh]

private lemma measurableSet_gridCell {h : ℝ} (hh : 0 < h) (q : Fin m → ℤ) :
    MeasurableSet (gridCell h q) := by
  have heq : gridCell h q =
      ⋂ a : Fin m, ({x : E m | (q a : ℝ) * h ≤ x a} ∩ {x : E m | x a < ((q a : ℝ) + 1) * h}) := by
    ext x
    simp [mem_gridCell_iff hh]
  rw [heq]
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.inter ?_ ?_
  · exact (isClosed_le continuous_const (continuous_coord a)).measurableSet
  · exact (isOpen_lt (continuous_coord a) continuous_const).measurableSet

private lemma disjoint_gridCell (h : ℝ) {q₁ q₂ : Fin m → ℤ} (hne : q₁ ≠ q₂) :
    Disjoint (gridCell h q₁) (gridCell h q₂) :=
  Set.disjoint_left.2 fun _ hx1 hx2 ↦ hne (hx1.symm.trans hx2)

private lemma dist_le_of_mem_gridCell (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) {q : Fin m → ℤ}
    {x y : E m} (hx : x ∈ gridCell (r / Real.sqrt (m : ℝ)) q)
    (hy : y ∈ gridCell (r / Real.sqrt (m : ℝ)) q) :
    dist x y ≤ r := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_pos
  set h : ℝ := r / Real.sqrt (m : ℝ)
  have hh : 0 < h := div_pos hr hsqrt_pos
  have hx' := (mem_gridCell_iff hh).1 hx
  have hy' := (mem_gridCell_iff hh).1 hy
  have hsq : ‖x - y‖ ^ 2 ≤ r ^ 2 := by
    rw [norm_sq_eq_sum]
    calc ∑ a : Fin m, ((x - y) a) ^ 2
        ≤ ∑ _a : Fin m, h ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hxa := hx' a
          have hya := hy' a
          have habs : |x a - y a| ≤ h := abs_le.2 ⟨by linarith, by linarith⟩
          have : (x a - y a) ^ 2 ≤ h ^ 2 := by nlinarith [sq_abs (x a - y a), abs_nonneg (x a - y a)]
          simpa using this
      _ = (m : ℝ) * h ^ 2 := by simp
      _ = r ^ 2 := by
          simp only [h, div_pow, Real.sq_sqrt hm_pos.le]
          field_simp [hm_pos.ne']
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

private lemma gridCell_subset_closedBall (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) {q : Fin m → ℤ}
    {p : E m} (hp : p ∈ gridCell (r / Real.sqrt (m : ℝ)) q) :
    gridCell (r / Real.sqrt (m : ℝ)) q ⊆ Metric.closedBall p r :=
  fun _ hx ↦ dist_le_of_mem_gridCell hm hr hx hp

private lemma gridIdx_mem_gridBox {R h : ℝ} (hh : 0 < h) {x : E m}
    (hx : x ∈ Metric.closedBall (0 : E m) R) :
    gridIdx h x ∈ gridBox m R h := by
  rw [gridBox, Fintype.mem_piFinset]
  intro a
  rw [Finset.mem_Icc]
  have hxa : |x a| ≤ R := (abs_apply_le_norm x a).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
  have h1 : x a ≤ R := (abs_le.1 hxa).2
  have h2 : -R ≤ x a := (abs_le.1 hxa).1
  have hfl : R / h < (⌊R / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (R / h)
  constructor
  · refine Int.le_floor.2 ?_
    have hdiv : -R / h ≤ x a / h := div_le_div_of_nonneg_right h2 hh.le
    push_cast
    linarith [show -R / h = -(R / h) by ring]
  · refine le_of_lt (Int.floor_lt.2 ?_)
    have hdiv : x a / h ≤ R / h := div_le_div_of_nonneg_right h1 hh.le
    push_cast
    linarith

private lemma gridBox_card_le (m : ℕ) {R h : ℝ} (hh : 0 < h) (hR : h ≤ R) :
    ((gridBox m R h).card : ℝ) ≤ (5 * R / h) ^ m := by
  rw [gridBox, Fintype.card_piFinset]
  have h1 : 1 ≤ R / h := (one_le_div hh).2 hR
  set K : ℕ := ⌊R / h⌋₊ + 1
  have hcard : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    have : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hK : (⌊R / h⌋₊ : ℝ) ≤ R / h := Nat.floor_le (by linarith)
  have hbound : ((2 * K + 1 : ℕ) : ℝ) ≤ 5 * R / h := by
    have : ((2 * K + 1 : ℕ) : ℝ) = 2 * (⌊R / h⌋₊ : ℝ) + 3 := by simp [K]; ring
    rw [this]
    have : 5 * R / h = 5 * (R / h) := by ring
    linarith
  have hprod : ((∏ _a : Fin m, (Finset.Icc (-(⌊R / h⌋₊ + 1 : ℤ)) (⌊R / h⌋₊ + 1 : ℤ)).card : ℕ) : ℝ) =
      ((2 * K + 1 : ℕ) : ℝ) ^ m := by
    have heq : (-(⌊R / h⌋₊ + 1 : ℤ)) = -(K : ℤ) ∧ (⌊R / h⌋₊ + 1 : ℤ) = (K : ℤ) := by
      simp [K]
    rw [heq.1, heq.2]
    simp [hcard]
  rw [hprod]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbound m

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∀ i : ι, ∑ j ∈ s, (f i - f j) ^ 2 =
      (s.card : ℝ) * f i ^ 2 - (2 * f i) * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
    intro i
    have hsub : ∀ j : ι, (f i - f j) ^ 2 = f i ^ 2 - (2 * f i) * f j + f j ^ 2 := fun j ↦ by ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma exists_fiber_card_ge {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (ht : t.Nonempty) (f : α → β) (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ b ∈ t, (s.card : ℝ) ≤ (t.card : ℝ) * ((s.filter (fun x ↦ f x = b)).card : ℝ) := by
  by_contra h
  push_neg at h
  have hsum : (∑ b ∈ t, (t.card : ℝ) * ((s.filter (fun x ↦ f x = b)).card : ℝ)) <
      ∑ _b ∈ t, (s.card : ℝ) := Finset.sum_lt_sum_of_nonempty ht h
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have hfib : (∑ b ∈ t, ((s.filter (fun x ↦ f x = b)).card : ℝ)) = (s.card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hf).symm
  rw [hfib] at hsum
  exact lt_irrefl _ hsum

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) {μ : Measure (E m)}
    [IsFiniteMeasure μ] {f : ι → E m → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (integrable_const (0 : ℝ) : Integrable (fun _ : E m ↦ (0 : ℝ)) μ)
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) {μ : Measure (E m)}
    [IsFiniteMeasure μ] {f : ι → E m → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_sq_gridCell_le_gE {η : Measure (E m)} [IsFiniteMeasure η]
    (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) (𝒞 : Finset (Fin m → ℤ)) :
    ∑ q ∈ 𝒞, (η.real (gridCell (r / Real.sqrt (m : ℝ)) q)) ^ 2 ≤
      Real.exp (1 / 2) * gE r η η := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  set h : ℝ := r / Real.sqrt (m : ℝ)
  have hh : 0 < h := div_pos hr (Real.sqrt_pos.2 hm_pos)
  set f : E m → E m → ℝ := fun x y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2))
  have hf_nn : ∀ x y, 0 ≤ f x y := fun _ _ ↦ Real.exp_nonneg _
  have hf_le : ∀ x y, f x y ≤ 1 := fun x y ↦ by
    apply Real.exp_le_one_iff.2
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  have hf_int : ∀ x, Integrable (fun y ↦ f x y) η := fun x ↦ by
    have hcont : Continuous (fun y ↦ f x y) :=
      Real.continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x y)]
    exact hf_le x y
  set I : E m → ℝ := fun x ↦ ∫ y, f x y ∂η
  have hI_nn : ∀ x, 0 ≤ I x := fun x ↦ integral_nonneg fun y ↦ hf_nn x y
  have hI_cont : Continuous I := by
    refine continuous_of_dominated (F := f) (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro x
      exact (hf_int x).aestronglyMeasurable
    · intro x
      refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x y)]
      exact hf_le x y
    · refine Eventually.of_forall fun y ↦ ?_
      exact Real.continuous_exp.comp (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const _)
  have hI_int : Integrable I η := by
    refine (integrable_const (η.real univ)).mono' hI_cont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hI_nn x)]
    calc I x = ∫ y, f x y ∂η := rfl
      _ ≤ ∫ _y, (1 : ℝ) ∂η := integral_mono (hf_int x) (integrable_const 1) (hf_le x)
      _ = η.real univ := by simp [measureReal_def]
  have hcell_bound : ∀ q ∈ 𝒞, Real.exp (-1 / 2) * (η.real (gridCell h q)) ^ 2 ≤
      ∫ x in gridCell h q, I x ∂η := by
    intro q _
    have hI_ge : ∀ x ∈ gridCell h q, Real.exp (-1 / 2) * η.real (gridCell h q) ≤ I x := by
      intro x hx
      calc Real.exp (-1 / 2) * η.real (gridCell h q)
          = ∫ _y in gridCell h q, Real.exp (-1 / 2) ∂η := by
            simp only [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
        _ ≤ ∫ y in gridCell h q, f x y ∂η := by
            refine setIntegral_mono_on (integrable_const _).integrableOn (hf_int x).integrableOn
              (measurableSet_gridCell hh q) fun y hy ↦ ?_
            have hdist : ‖x - y‖ ≤ r := by simpa [dist_eq_norm] using dist_le_of_mem_gridCell hm hr hx hy
            have hsq : ‖x - y‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (x - y)]
            refine Real.exp_le_exp.2 ?_
            have hr2 : 0 < 2 * r ^ 2 := by positivity
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hr2]
            linarith
        _ ≤ ∫ y, f x y ∂η :=
            setIntegral_le_integral (hf_int x) (Eventually.of_forall (hf_nn x))
    calc Real.exp (-1 / 2) * (η.real (gridCell h q)) ^ 2
        = ∫ _x in gridCell h q, (Real.exp (-1 / 2) * η.real (gridCell h q)) ∂η := by
          simp only [setIntegral_const, smul_eq_mul, measureReal_def]; ring
      _ ≤ ∫ x in gridCell h q, I x ∂η :=
          setIntegral_mono_on (integrable_const _).integrableOn hI_int.integrableOn
            (measurableSet_gridCell hh q) hI_ge
  have hsum_le : Real.exp (-1 / 2) * ∑ q ∈ 𝒞, (η.real (gridCell h q)) ^ 2 ≤ gE r η η := by
    calc Real.exp (-1 / 2) * ∑ q ∈ 𝒞, (η.real (gridCell h q)) ^ 2
        = ∑ q ∈ 𝒞, Real.exp (-1 / 2) * (η.real (gridCell h q)) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ q ∈ 𝒞, ∫ x in gridCell h q, I x ∂η := Finset.sum_le_sum hcell_bound
      _ = ∑ q ∈ 𝒞, ∫ x, (gridCell h q).indicator I x ∂η :=
          Finset.sum_congr rfl fun q _ ↦ (integral_indicator (measurableSet_gridCell hh q)).symm
      _ = ∫ x, ∑ q ∈ 𝒞, (gridCell h q).indicator I x ∂η :=
          (integral_sum_finset 𝒞 (fun q _ ↦ hI_int.indicator (measurableSet_gridCell hh q))).symm
      _ ≤ ∫ x, I x ∂η := by
          refine integral_mono
            (integrable_sum_finset 𝒞 (fun q _ ↦ hI_int.indicator (measurableSet_gridCell hh q)))
            hI_int fun x ↦ ?_
          by_cases hx : gridIdx h x ∈ 𝒞
          · rw [Finset.sum_eq_single (gridIdx h x)]
            · exact le_of_eq (Set.indicator_of_mem rfl I)
            · intro q _ hqne
              have hxnot : x ∉ gridCell h q := fun hmem ↦ hqne hmem.symm
              simp [Set.indicator, hxnot]
            · intro habs; exact (habs hx).elim
          · rw [Finset.sum_eq_zero]
            · exact hI_nn x
            · intro q hq
              have hxnot : x ∉ gridCell h q := fun hmem ↦ hx (hmem ▸ hq)
              simp [Set.indicator, hxnot]
      _ = gE r η η := rfl
  have hexp : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  calc ∑ q ∈ 𝒞, (η.real (gridCell h q)) ^ 2
      = Real.exp (1 / 2) * (Real.exp (-1 / 2) * ∑ q ∈ 𝒞, (η.real (gridCell h q)) ^ 2) := by
        rw [← mul_assoc, hexp, one_mul]
    _ ≤ Real.exp (1 / 2) * gE r η η :=
        mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le

private lemma separated_points_from_cells (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    (X : Set (E m)) (𝒞 : Finset (Fin m → ℤ))
    (hX : ∀ q ∈ 𝒞, (X ∩ gridCell (r / Real.sqrt (m : ℝ)) q).Nonempty) :
    ∃ P : Finset (E m), (∀ x ∈ P, x ∈ X) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → r ≤ dist x y) ∧
      (𝒞.card : ℝ) ≤ ((⌈Real.sqrt (m : ℝ)⌉₊ + 1 : ℕ) : ℝ) ^ m * (P.card : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_pos
  set h : ℝ := r / Real.sqrt (m : ℝ)
  have hh : 0 < h := div_pos hr hsqrt_pos
  set D : ℕ := ⌈Real.sqrt (m : ℝ)⌉₊ + 1
  have hD_pos : 0 < D := Nat.succ_pos _
  have hD_ne : (D : ℤ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have hD_zpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
  let col : (Fin m → ℤ) → (Fin m → Fin D) := fun q a ↦
    ⟨(q a % (D : ℤ)).toNat, by
      have hnn : 0 ≤ q a % (D : ℤ) := Int.emod_nonneg _ hD_ne
      have hlt : q a % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos _ hD_zpos
      exact (Int.toNat_lt hnn).2 hlt⟩
  have huniv_ne : (Finset.univ : Finset (Fin m → Fin D)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hD_pos⟩, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀⟩ := exists_fiber_card_ge 𝒞 Finset.univ huniv_ne col (fun _ _ ↦ Finset.mem_univ _)
  set 𝒞' : Finset (Fin m → ℤ) := 𝒞.filter (fun q ↦ col q = c₀)
  have hcard_univ : ((Finset.univ : Finset (Fin m → Fin D)).card : ℝ) = (D : ℝ) ^ m := by
    simp [Fintype.card_fun]
  rw [hcard_univ] at hc₀
  have hsep_cell : ∀ q₁ ∈ 𝒞', ∀ q₂ ∈ 𝒞', q₁ ≠ q₂ →
      ∀ x ∈ gridCell h q₁, ∀ y ∈ gridCell h q₂, r ≤ dist x y := by
    intro q₁ hq₁ q₂ hq₂ hne x hx y hy
    have hcol : col q₁ = col q₂ :=
      (Finset.mem_filter.1 hq₁).2.trans (Finset.mem_filter.1 hq₂).2.symm
    obtain ⟨a, ha⟩ : ∃ a : Fin m, q₁ a ≠ q₂ a := by
      by_contra hall
      push_neg at hall
      exact hne (funext hall)
    have hmod : q₁ a % (D : ℤ) = q₂ a % (D : ℤ) := by
      have hval : (q₁ a % (D : ℤ)).toNat = (q₂ a % (D : ℤ)).toNat :=
        congrArg Fin.val (congrFun hcol a)
      have h1 : 0 ≤ q₁ a % (D : ℤ) := Int.emod_nonneg _ hD_ne
      have h2 : 0 ≤ q₂ a % (D : ℤ) := Int.emod_nonneg _ hD_ne
      omega
    have hdvd : (D : ℤ) ∣ (q₁ a - q₂ a) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hmod)
    obtain ⟨t, ht⟩ := hdvd
    have ht_ne : t ≠ 0 := by
      intro ht0; rw [ht0, mul_zero] at ht; exact ha (sub_eq_zero.1 ht)
    have hx' := (mem_gridCell_iff hh).1 hx a
    have hy' := (mem_gridCell_iff hh).1 hy a
    have hD_le : Real.sqrt (m : ℝ) ≤ (D : ℝ) - 1 := by
      have : (D : ℝ) - 1 = (⌈Real.sqrt (m : ℝ)⌉₊ : ℝ) := by simp [D]
      rw [this]
      exact Nat.le_ceil _
    have habs_ge : ((D : ℝ) - 1) * h ≤ |x a - y a| := by
      rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · have htle : t ≤ -1 := by omega
        have hqdiff : (D : ℤ) ≤ q₂ a - q₁ a := by nlinarith
        have hqdiff_r : (D : ℝ) ≤ (q₂ a : ℝ) - (q₁ a : ℝ) := by exact_mod_cast hqdiff
        have hsub : ((D : ℝ) - 1) * h ≤ y a - x a := by nlinarith
        exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      · have htge : 1 ≤ t := by omega
        have hqdiff : (D : ℤ) ≤ q₁ a - q₂ a := by nlinarith
        have hqdiff_r : (D : ℝ) ≤ (q₁ a : ℝ) - (q₂ a : ℝ) := by exact_mod_cast hqdiff
        have hsub : ((D : ℝ) - 1) * h ≤ x a - y a := by nlinarith
        exact hsub.trans (le_abs_self _)
    have hnorm : |x a - y a| ≤ dist x y := by
      rw [dist_eq_norm]
      simpa using abs_apply_le_norm (x - y) a
    have hr_le : r ≤ ((D : ℝ) - 1) * h := by
      calc r = Real.sqrt (m : ℝ) * h := by
            simp only [h]; field_simp [hsqrt_pos.ne']
        _ ≤ ((D : ℝ) - 1) * h := mul_le_mul_of_nonneg_right hD_le hh.le
    exact hr_le.trans (habs_ge.trans hnorm)
  let pick : (Fin m → ℤ) → E m := fun q ↦
    if hq : (X ∩ gridCell h q).Nonempty then hq.choose else 0
  have hpick_mem : ∀ q ∈ 𝒞', pick q ∈ X ∧ pick q ∈ gridCell h q := by
    intro q hq
    have hne : (X ∩ gridCell h q).Nonempty := hX q (Finset.mem_filter.1 hq).1
    simpa [pick, dif_pos hne] using hne.choose_spec
  have hinj : Set.InjOn pick (𝒞' : Set (Fin m → ℤ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    have hd := hsep_cell q₁ hq₁ q₂ hq₂ hne (pick q₁) (hpick_mem q₁ hq₁).2
      (pick q₂) (hpick_mem q₂ hq₂).2
    rw [heq, dist_self] at hd
    linarith
  refine ⟨𝒞'.image pick, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    exact (hpick_mem q hq).1
  · intro x hx y hy hxy
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.1 hy
    have hqne : q₁ ≠ q₂ := fun h ↦ hxy (by rw [h])
    exact hsep_cell q₁ hq₁ q₂ hq₂ hqne _ (hpick_mem q₁ hq₁).2 _ (hpick_mem q₂ hq₂).2
  · rw [Finset.card_image_of_injOn hinj]
    exact hc₀

/-! ### Volume scaling and polynomial continuity/maximum -/

private lemma volume_real_closedBall_eq (m : ℕ) (x : E m) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.closedBall x r) = r ^ m * volume.real (Metric.closedBall (0 : E m) 1) := by
  have hdim : Module.finrank ℝ (E m) = m := by
    simpa using Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  rw [Measure.addHaar_real_closedBall' (volume : Measure (E m)) x hr.le, hdim]

private lemma volume_real_union_balls_eq {P : Finset (E m)} {r l : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → r ≤ dist x y) (x₀ : E m) :
    volume.real (⋃ p ∈ P, Metric.closedBall p (r / 4)) =
      (P.card : ℝ) * (8 : ℝ)⁻¹ ^ m * (r / l) ^ m * volume.real (Metric.closedBall x₀ (2 * l)) := by
  have hdisj : (P : Set (E m)).PairwiseDisjoint (fun p ↦ Metric.closedBall p (r / 4)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Set.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
    have hd := hsep p₁ hp₁ p₂ hp₂ hne
    have h1 : dist p₁ y ≤ r / 4 := by rw [dist_comm]; exact hy₁
    have h2 : dist y p₂ ≤ r / 4 := hy₂
    have htri : dist p₁ p₂ ≤ dist p₁ y + dist y p₂ := dist_triangle p₁ y p₂
    linarith
  have hmeas : volume (⋃ p ∈ P, Metric.closedBall p (r / 4)) =
      ∑ p ∈ P, volume (Metric.closedBall p (r / 4)) :=
    measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_closedBall)
  have hreal : volume.real (⋃ p ∈ P, Metric.closedBall p (r / 4)) =
      ∑ p ∈ P, volume.real (Metric.closedBall p (r / 4)) := by
    rw [measureReal_def, hmeas, ENNReal.toReal_sum (fun _ _ ↦ measure_closedBall_lt_top.ne)]
    rfl
  rw [hreal]
  have hterm : ∀ p ∈ P, volume.real (Metric.closedBall p (r / 4)) =
      (r / 4) ^ m * volume.real (Metric.closedBall (0 : E m) 1) :=
    fun p _ ↦ volume_real_closedBall_eq m p (by positivity)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    volume_real_closedBall_eq m x₀ (by positivity)]
  have hpow : (8 : ℝ)⁻¹ ^ m * (r / l) ^ m * (2 * l) ^ m = (r / 4) ^ m := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp [hl.ne']
    ring
  calc (P.card : ℝ) * ((r / 4) ^ m * volume.real (Metric.closedBall (0 : E m) 1))
      = (P.card : ℝ) * (((8 : ℝ)⁻¹ ^ m * (r / l) ^ m * (2 * l) ^ m) *
          volume.real (Metric.closedBall (0 : E m) 1)) := by rw [hpow]
    _ = (P.card : ℝ) * (8 : ℝ)⁻¹ ^ m * (r / l) ^ m *
          ((2 * l) ^ m * volume.real (Metric.closedBall (0 : E m) 1)) := by ring

private lemma continuous_evalP (P : MvPolynomial (Fin m) ℝ) :
    Continuous (fun y : E m ↦ MvPolynomial.eval (fun a ↦ y a) P) := by
  induction P using MvPolynomial.induction_on
  · simp only [MvPolynomial.eval_C]
    exact continuous_const
  · simp only [MvPolynomial.eval_add]
    exact Continuous.add ‹_› ‹_›
  · simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact Continuous.mul ‹_› (continuous_coord _)

private lemma poly_max_on_ball (P : MvPolynomial (Fin m) ℝ) (x₀ : E m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ y_max ∈ Metric.closedBall x₀ ρ,
      ∀ y ∈ Metric.closedBall x₀ ρ,
        |MvPolynomial.eval (fun a ↦ y a) P| ≤ |MvPolynomial.eval (fun a ↦ y_max a) P| := by
  have hne : (Metric.closedBall x₀ ρ).Nonempty := ⟨x₀, Metric.mem_closedBall_self hρ⟩
  obtain ⟨y_max, hy_mem, hy_max⟩ := (isCompact_closedBall x₀ ρ).exists_isMaxOn hne
    (continuous_evalP P).abs.continuousOn
  exact ⟨y_max, hy_mem, fun y hy ↦ isMaxOn_iff.1 hy_max y hy⟩

/-! ### Step 1 & Step 2: Good set with large mass and pointwise bounds -/

private lemma measure_real_N1_le (hm : 1 ≤ m) {η : Measure (E m)} [IsFiniteMeasure η]
    {R r ε₀ : ℝ} (hR : 1 ≤ R) (hr_pos : 0 < r) (hr_le : r ≤ 1) :
    η.real ({p | η.real (Metric.closedBall p r) < r ^ ((m : ℝ) + ε₀)} ∩ Metric.closedBall 0 R) ≤
      (5 * R * Real.sqrt (m : ℝ)) ^ m * r ^ ε₀ := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hsqrt_ge : 1 ≤ Real.sqrt (m : ℝ) := by
    have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simpa using Real.sqrt_le_sqrt h1m
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_ge
  set h : ℝ := r / Real.sqrt (m : ℝ)
  have hh_pos : 0 < h := div_pos hr_pos hsqrt_pos
  have hh_le_R : h ≤ R := by
    have hh_le_one : h ≤ 1 := (div_le_one hsqrt_pos).2 (hr_le.trans hsqrt_ge)
    exact hh_le_one.trans hR
  set N₁ : Set (E m) := {p | η.real (Metric.closedBall p r) < r ^ ((m : ℝ) + ε₀)}
  set Q_bad : Finset (Fin m → ℤ) :=
    (gridBox m R h).filter (fun q ↦ (N₁ ∩ gridCell h q).Nonempty)
  have hsub : N₁ ∩ Metric.closedBall 0 R ⊆ ⋃ q ∈ Q_bad, gridCell h q := by
    intro p ⟨hp1, hpR⟩
    refine mem_iUnion₂.2 ⟨gridIdx h p, ?_, rfl⟩
    exact Finset.mem_filter.2 ⟨gridIdx_mem_gridBox hh_pos hpR, ⟨p, hp1, rfl⟩⟩
  have hcell_le : ∀ q ∈ Q_bad, η.real (gridCell h q) ≤ r ^ ((m : ℝ) + ε₀) := by
    intro q hq
    obtain ⟨p, hp1, hpcell⟩ := (Finset.mem_filter.1 hq).2
    have hsub_ball : gridCell h q ⊆ Metric.closedBall p r :=
      gridCell_subset_closedBall hm hr_pos hpcell
    have hmono : η.real (gridCell h q) ≤ η.real (Metric.closedBall p r) :=
      ENNReal.toReal_mono (measure_ne_top η _) (measure_mono hsub_ball)
    exact hmono.trans (le_of_lt hp1)
  have hcard_le : (Q_bad.card : ℝ) ≤ (5 * R * Real.sqrt (m : ℝ)) ^ m * (r ^ m)⁻¹ := by
    calc (Q_bad.card : ℝ)
        ≤ ((gridBox m R h).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (5 * R / h) ^ m := gridBox_card_le m hh_pos hh_le_R
      _ = (5 * R * Real.sqrt (m : ℝ)) ^ m * (r ^ m)⁻¹ := by
          have : 5 * R / h = (5 * R * Real.sqrt (m : ℝ)) * r⁻¹ := by
            simp only [h]; field_simp [hr_pos.ne', hsqrt_pos.ne']
          rw [this, mul_pow, inv_pow]
  calc η.real (N₁ ∩ Metric.closedBall 0 R)
      ≤ η.real (⋃ q ∈ Q_bad, gridCell h q) :=
        ENNReal.toReal_mono (measure_ne_top η _) (measure_mono hsub)
    _ ≤ ∑ q ∈ Q_bad, η.real (gridCell h q) := measureReal_biUnion_finset_le η Q_bad (gridCell h)
    _ ≤ ∑ _q ∈ Q_bad, r ^ ((m : ℝ) + ε₀) := Finset.sum_le_sum hcell_le
    _ = (Q_bad.card : ℝ) * r ^ ((m : ℝ) + ε₀) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((5 * R * Real.sqrt (m : ℝ)) ^ m * (r ^ m)⁻¹) * r ^ ((m : ℝ) + ε₀) :=
        mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hr_pos.le _)
    _ = (5 * R * Real.sqrt (m : ℝ)) ^ m * r ^ ε₀ := by
        rw [Real.rpow_add hr_pos, Real.rpow_natCast, mul_assoc, ← mul_assoc (r ^ m)⁻¹,
          inv_mul_cancel₀ (pow_ne_zero m hr_pos.ne'), one_mul]

private lemma good_set_step (hm : 1 ≤ m) (α : Measure (E m)) [IsFiniteMeasure α]
    (η : Measure (E m)) [IsFiniteMeasure η] {R C₁ j κ ε₀ δ₁ r : ℝ}
    (hR : 1 ≤ R) (hC₁_pos : 0 < C₁) (hκ : 0 < κ) (hr_pos : 0 < r) (hr_le_one : r ≤ 1)
    (L : E m → ℝ) (hL_cont : Continuous L)
    (hη_supp : η (Metric.closedBall 0 R)ᶜ = 0)
    (hη_mass : r ^ δ₁ ≤ η.real univ)
    (hη_mollM' : ∀ p, r ^ (j + δ₁ - (m : ℝ)) * η.real (Metric.closedBall p r) ≤
      C₁ * mollM (R * r) α p)
    (hη_L' : ∫ p, |L p| ∂η ≤ C₁ * r ^ (j + κ))
    (hη_diff' : ∫ p, |mollM (R * r) α p - moll (R * r) L p| ∂η ≤ C₁ * r ^ (j + κ))
    (hb1 : (5 * R * Real.sqrt (m : ℝ)) ^ m * r ^ (ε₀ - δ₁) < 1 / 4)
    (hb2 : 2 * C₁ * r ^ (κ / 2 - δ₁) < 1 / 4)
    (hb3 : 2 * C₁ * r ^ (κ / 4 - (δ₁ + ε₀)) < 1) :
    ∃ X : Set (E m), X ⊆ Metric.closedBall 0 R ∧ r ^ δ₁ / 2 ≤ η.real X ∧
      (∀ p ∈ X, |L p| ≤ r ^ (j + κ / 2)) ∧
      (∀ p ∈ X, r ^ (j + κ / 4) ≤ moll (R * r) L p) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hRr_pos : 0 < R * r := mul_pos hR_pos hr_pos
  set G : E m → ℝ := moll (R * r) L
  have hG_cont : Continuous G := continuous_moll_of_continuous hL_cont hRr_pos
  have hmollM_cont : Continuous (mollM (R * r) α) := continuous_mollM α hRr_pos
  set N₁ : Set (E m) := {p | η.real (Metric.closedBall p r) < r ^ ((m : ℝ) + ε₀)}
  set N₂ : Set (E m) := {p | r ^ (j + κ / 2) < |L p|}
  set N₃ : Set (E m) := {p | r ^ (j + κ / 2) < |mollM (R * r) α p - G p|}
  set X : Set (E m) := Metric.closedBall 0 R \ (N₁ ∪ N₂ ∪ N₃)
  have hN₁_mass : η.real (N₁ ∩ Metric.closedBall 0 R) ≤ (5 * R * Real.sqrt (m : ℝ)) ^ m * r ^ ε₀ :=
    measure_real_N1_le hm hR hr_pos hr_le_one
  have hN₂_mass : η.real N₂ ≤ C₁ * r ^ (κ / 2) := by
    have hint : Integrable (fun p ↦ |L p|) η :=
      integrable_of_continuous_support hη_supp hL_cont.abs
    have hmeas : MeasurableSet N₂ := (isOpen_lt continuous_const hL_cont.abs).measurableSet
    have hmk := (markov_real hint (fun _ ↦ abs_nonneg _) hmeas).trans hη_L'
    have hpos : 0 < r ^ (j + κ / 2) := Real.rpow_pos_of_pos hr_pos _
    have hsplit : r ^ (j + κ) = r ^ (j + κ / 2) * r ^ (κ / 2) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    have hmk' : r ^ (j + κ / 2) * η.real N₂ ≤ r ^ (j + κ / 2) * (C₁ * r ^ (κ / 2)) := by
      calc r ^ (j + κ / 2) * η.real N₂
          ≤ C₁ * (r ^ (j + κ / 2) * r ^ (κ / 2)) := by rwa [hsplit] at hmk
        _ = r ^ (j + κ / 2) * (C₁ * r ^ (κ / 2)) := by ring
    exact le_of_mul_le_mul_left hmk' hpos
  have hN₃_mass : η.real N₃ ≤ C₁ * r ^ (κ / 2) := by
    have hcont : Continuous (fun p ↦ |mollM (R * r) α p - G p|) := (hmollM_cont.sub hG_cont).abs
    have hint : Integrable (fun p ↦ |mollM (R * r) α p - G p|) η :=
      integrable_of_continuous_support hη_supp hcont
    have hmeas : MeasurableSet N₃ := (isOpen_lt continuous_const hcont).measurableSet
    have hmk := (markov_real hint (fun _ ↦ abs_nonneg _) hmeas).trans hη_diff'
    have hpos : 0 < r ^ (j + κ / 2) := Real.rpow_pos_of_pos hr_pos _
    have hsplit : r ^ (j + κ) = r ^ (j + κ / 2) * r ^ (κ / 2) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    have hmk' : r ^ (j + κ / 2) * η.real N₃ ≤ r ^ (j + κ / 2) * (C₁ * r ^ (κ / 2)) := by
      calc r ^ (j + κ / 2) * η.real N₃
          ≤ C₁ * (r ^ (j + κ / 2) * r ^ (κ / 2)) := by rwa [hsplit] at hmk
        _ = r ^ (j + κ / 2) * (C₁ * r ^ (κ / 2)) := by ring
    exact le_of_mul_le_mul_left hmk' hpos
  have hX_mass : r ^ δ₁ / 2 ≤ η.real X := by
    have huniv_sub : (univ : Set (E m)) ⊆
        X ∪ (Metric.closedBall 0 R)ᶜ ∪ (N₁ ∩ Metric.closedBall 0 R) ∪ N₂ ∪ N₃ := by
      intro p _
      by_cases hRmem : p ∈ Metric.closedBall 0 R
      · by_cases h1 : p ∈ N₁
        · exact Or.inl (Or.inl (Or.inr ⟨h1, hRmem⟩))
        · by_cases h2 : p ∈ N₂
          · exact Or.inl (Or.inr h2)
          · by_cases h3 : p ∈ N₃
            · exact Or.inr h3
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hRmem, by simp [h1, h2, h3]⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hRmem)))
    have hsub_meas : η univ ≤ η X + η (Metric.closedBall 0 R)ᶜ +
        η (N₁ ∩ Metric.closedBall 0 R) + η N₂ + η N₃ := by
      calc η univ ≤ η (X ∪ (Metric.closedBall 0 R)ᶜ ∪ (N₁ ∩ Metric.closedBall 0 R) ∪ N₂ ∪ N₃) :=
            measure_mono huniv_sub
        _ ≤ η (X ∪ (Metric.closedBall 0 R)ᶜ ∪ (N₁ ∩ Metric.closedBall 0 R) ∪ N₂) + η N₃ :=
            measure_union_le _ _
        _ ≤ η (X ∪ (Metric.closedBall 0 R)ᶜ ∪ (N₁ ∩ Metric.closedBall 0 R)) + η N₂ + η N₃ := by
            gcongr; exact measure_union_le _ _
        _ ≤ η (X ∪ (Metric.closedBall 0 R)ᶜ) + η (N₁ ∩ Metric.closedBall 0 R) + η N₂ + η N₃ := by
            gcongr; exact measure_union_le _ _
        _ ≤ η X + η (Metric.closedBall 0 R)ᶜ + η (N₁ ∩ Metric.closedBall 0 R) + η N₂ + η N₃ := by
            gcongr; exact measure_union_le _ _
    rw [hη_supp, add_zero] at hsub_meas
    have hreal_sub : η.real univ ≤ η.real X + η.real (N₁ ∩ Metric.closedBall 0 R) +
        η.real N₂ + η.real N₃ := by
      simp only [measureReal_def]
      have hne1 : η X + η (N₁ ∩ Metric.closedBall 0 R) ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨measure_ne_top η _, measure_ne_top η _⟩
      have hne2 : η X + η (N₁ ∩ Metric.closedBall 0 R) + η N₂ ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨hne1, measure_ne_top η _⟩
      have hne3 : η X + η (N₁ ∩ Metric.closedBall 0 R) + η N₂ + η N₃ ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨hne2, measure_ne_top η _⟩
      calc (η univ).toReal
          ≤ (η X + η (N₁ ∩ Metric.closedBall 0 R) + η N₂ + η N₃).toReal :=
            ENNReal.toReal_mono hne3 hsub_meas
        _ = (η X).toReal + (η (N₁ ∩ Metric.closedBall 0 R)).toReal +
            (η N₂).toReal + (η N₃).toReal := by
            rw [ENNReal.toReal_add hne2 (measure_ne_top η _),
              ENNReal.toReal_add hne1 (measure_ne_top η _),
              ENNReal.toReal_add (measure_ne_top η _) (measure_ne_top η _)]
    have hterm1 : (5 * R * Real.sqrt (m : ℝ)) ^ m * r ^ ε₀ ≤ r ^ δ₁ / 4 := by
      have hpow : r ^ ε₀ = r ^ (ε₀ - δ₁) * r ^ δ₁ := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      calc (5 * R * Real.sqrt (m : ℝ)) ^ m * r ^ ε₀
          = ((5 * R * Real.sqrt (m : ℝ)) ^ m * r ^ (ε₀ - δ₁)) * r ^ δ₁ := by rw [hpow]; ring
        _ ≤ (1 / 4) * r ^ δ₁ :=
            mul_le_mul_of_nonneg_right hb1.le (Real.rpow_nonneg hr_pos.le _)
        _ = r ^ δ₁ / 4 := by ring
    have hterm2 : 2 * (C₁ * r ^ (κ / 2)) ≤ r ^ δ₁ / 4 := by
      have hpow : r ^ (κ / 2) = r ^ (κ / 2 - δ₁) * r ^ δ₁ := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      calc 2 * (C₁ * r ^ (κ / 2))
          = (2 * C₁ * r ^ (κ / 2 - δ₁)) * r ^ δ₁ := by rw [hpow]; ring
        _ ≤ (1 / 4) * r ^ δ₁ :=
            mul_le_mul_of_nonneg_right hb2.le (Real.rpow_nonneg hr_pos.le _)
        _ = r ^ δ₁ / 4 := by ring
    linarith only [hη_mass, hreal_sub, hN₁_mass, hN₂_mass, hN₃_mass, hterm1, hterm2]
  have hX_L : ∀ p ∈ X, |L p| ≤ r ^ (j + κ / 2) := fun p hp ↦
    not_lt.1 (fun h2 ↦ hp.2 (Or.inl (Or.inr h2)))
  have hX_G : ∀ p ∈ X, r ^ (j + κ / 4) ≤ G p := by
    intro p hp
    have hball : r ^ ((m : ℝ) + ε₀) ≤ η.real (Metric.closedBall p r) :=
      not_lt.1 (fun h1 ↦ hp.2 (Or.inl (Or.inl h1)))
    have hdiff : |mollM (R * r) α p - G p| ≤ r ^ (j + κ / 2) :=
      not_lt.1 (fun h3 ↦ hp.2 (Or.inr h3))
    have hmollM_ge : r ^ (j + δ₁ + ε₀) ≤ C₁ * mollM (R * r) α p := by
      calc r ^ (j + δ₁ + ε₀)
          = r ^ (j + δ₁ - (m : ℝ)) * r ^ ((m : ℝ) + ε₀) := by
            rw [← Real.rpow_add hr_pos]; congr 1; ring
        _ ≤ r ^ (j + δ₁ - (m : ℝ)) * η.real (Metric.closedBall p r) :=
            mul_le_mul_of_nonneg_left hball (Real.rpow_nonneg hr_pos.le _)
        _ ≤ C₁ * mollM (R * r) α p := hη_mollM' p
    have hmollM_ge2 : 2 * r ^ (j + κ / 4) ≤ mollM (R * r) α p := by
      have hpow : r ^ (j + κ / 4) = r ^ (κ / 4 - (δ₁ + ε₀)) * r ^ (j + δ₁ + ε₀) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      have hmul : C₁ * (2 * r ^ (j + κ / 4)) ≤ C₁ * mollM (R * r) α p := by
        calc C₁ * (2 * r ^ (j + κ / 4))
            = (2 * C₁ * r ^ (κ / 4 - (δ₁ + ε₀))) * r ^ (j + δ₁ + ε₀) := by rw [hpow]; ring
          _ ≤ 1 * r ^ (j + δ₁ + ε₀) :=
              mul_le_mul_of_nonneg_right hb3.le (Real.rpow_nonneg hr_pos.le _)
          _ = r ^ (j + δ₁ + ε₀) := one_mul _
          _ ≤ C₁ * mollM (R * r) α p := hmollM_ge
      exact le_of_mul_le_mul_left hmul hC₁_pos
    have hr_le_q : r ^ (j + κ / 2) ≤ r ^ (j + κ / 4) :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one (by linarith only [hκ])
    have hG_sub : mollM (R * r) α p - r ^ (j + κ / 2) ≤ G p := by
      linarith only [(abs_le.1 hdiff).2]
    linarith only [hmollM_ge2, hr_le_q, hG_sub]
  exact ⟨X, Set.diff_subset, hX_mass, hX_L, hX_G⟩

private lemma concentrated_separated_points (hm : 1 ≤ m) (η : Measure (E m)) [IsFiniteMeasure η]
    (X : Set (E m)) {R C₁ δ₁ r l : ℝ}
    (hR : 1 ≤ R) (hC₁_pos : 0 < C₁) (hr_pos : 0 < r) (hl_pos : 0 < l) (hl_le_one : l ≤ 1)
    (hX_sub : X ⊆ Metric.closedBall 0 R)
    (hX_mass : r ^ δ₁ / 2 ≤ η.real X)
    (hη_gE' : gE r η η ≤ C₁ * r ^ ((m : ℝ) - δ₁)) :
    ∃ (P_B : Finset (E m)) (x₀ : E m),
      x₀ ∈ P_B ∧ (∀ p ∈ P_B, p ∈ X) ∧
      (∀ x ∈ P_B, ∀ y ∈ P_B, x ≠ y → r ≤ dist x y) ∧
      (∀ p ∈ P_B, p ∈ Metric.closedBall x₀ l) ∧
      (4 * Real.exp (1 / 2) * C₁ * ((⌈Real.sqrt (m : ℝ)⌉₊ + 1 : ℕ) : ℝ) ^ m)⁻¹ *
        ((5 * R * Real.sqrt (m : ℝ)) ^ m)⁻¹ * r ^ (3 * δ₁) * (l / r) ^ m ≤ (P_B.card : ℝ) := by
  classical
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hsqrt_ge : 1 ≤ Real.sqrt (m : ℝ) := by
    have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simpa using Real.sqrt_le_sqrt h1m
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_ge
  set D : ℕ := ⌈Real.sqrt (m : ℝ)⌉₊ + 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.succ_pos _
  set c_sep : ℝ := (4 * Real.exp (1 / 2) * C₁ * (D : ℝ) ^ m)⁻¹
  have hc_sep_pos : 0 < c_sep := by positivity
  set c_B : ℝ := c_sep * ((5 * R * Real.sqrt (m : ℝ)) ^ m)⁻¹
  have hc_B_pos : 0 < c_B := by positivity
  set h : ℝ := r / Real.sqrt (m : ℝ)
  have hh_pos : 0 < h := div_pos hr_pos hsqrt_pos
  set 𝒞 : Finset (Fin m → ℤ) := (gridBox m R h).filter (fun q ↦ (X ∩ gridCell h q).Nonempty)
  have hX_sub_cells : X ⊆ ⋃ q ∈ 𝒞, gridCell h q := by
    intro p hp
    refine mem_iUnion₂.2 ⟨gridIdx h p, ?_, rfl⟩
    exact Finset.mem_filter.2 ⟨gridIdx_mem_gridBox hh_pos (hX_sub hp), ⟨p, hp, rfl⟩⟩
  have h𝒞_card : (4 * Real.exp (1 / 2) * C₁)⁻¹ * r ^ (3 * δ₁ - (m : ℝ)) ≤ (𝒞.card : ℝ) := by
    have hsum_ge : r ^ δ₁ / 2 ≤ ∑ q ∈ 𝒞, η.real (gridCell h q) := by
      calc r ^ δ₁ / 2 ≤ η.real X := hX_mass
        _ ≤ η.real (⋃ q ∈ 𝒞, gridCell h q) :=
            ENNReal.toReal_mono (measure_ne_top η _) (measure_mono hX_sub_cells)
        _ ≤ ∑ q ∈ 𝒞, η.real (gridCell h q) := measureReal_biUnion_finset_le η 𝒞 (gridCell h)
    have hsq_ge : (r ^ δ₁ / 2) ^ 2 ≤ (𝒞.card : ℝ) * (Real.exp (1 / 2) * (C₁ * r ^ ((m : ℝ) - δ₁))) := by
      calc (r ^ δ₁ / 2) ^ 2
          ≤ (∑ q ∈ 𝒞, η.real (gridCell h q)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsum_ge 2
        _ ≤ (𝒞.card : ℝ) * ∑ q ∈ 𝒞, (η.real (gridCell h q)) ^ 2 :=
            sq_sum_le_card_mul_sum_sq_real 𝒞 _
        _ ≤ (𝒞.card : ℝ) * (Real.exp (1 / 2) * gE r η η) :=
            mul_le_mul_of_nonneg_left (sum_sq_gridCell_le_gE hm hr_pos 𝒞) (Nat.cast_nonneg _)
        _ ≤ (𝒞.card : ℝ) * (Real.exp (1 / 2) * (C₁ * r ^ ((m : ℝ) - δ₁))) := by
            gcongr
    have hden_pos : 0 < 4 * Real.exp (1 / 2) * C₁ * r ^ ((m : ℝ) - δ₁) := by positivity
    have hpow_eq : r ^ (3 * δ₁ - (m : ℝ)) * r ^ ((m : ℝ) - δ₁) = (r ^ δ₁) ^ 2 := by
      rw [← Real.rpow_add hr_pos, sq, ← Real.rpow_add hr_pos]; congr 1; ring
    have hmul : (4 * Real.exp (1 / 2) * C₁)⁻¹ * r ^ (3 * δ₁ - (m : ℝ)) *
        (4 * Real.exp (1 / 2) * C₁ * r ^ ((m : ℝ) - δ₁)) = (r ^ δ₁) ^ 2 := by
      calc (4 * Real.exp (1 / 2) * C₁)⁻¹ * r ^ (3 * δ₁ - (m : ℝ)) *
            (4 * Real.exp (1 / 2) * C₁ * r ^ ((m : ℝ) - δ₁))
          = ((4 * Real.exp (1 / 2) * C₁)⁻¹ * (4 * Real.exp (1 / 2) * C₁)) *
            (r ^ (3 * δ₁ - (m : ℝ)) * r ^ ((m : ℝ) - δ₁)) := by ring
        _ = (r ^ δ₁) ^ 2 := by
            rw [inv_mul_cancel₀ (by positivity), one_mul, hpow_eq]
    have hsq_ge' : (r ^ δ₁) ^ 2 ≤ (𝒞.card : ℝ) * (4 * Real.exp (1 / 2) * C₁ * r ^ ((m : ℝ) - δ₁)) := by
      have h4 : 4 * (r ^ δ₁ / 2) ^ 2 = (r ^ δ₁) ^ 2 := by ring
      calc (r ^ δ₁) ^ 2
          = 4 * (r ^ δ₁ / 2) ^ 2 := h4.symm
        _ ≤ 4 * ((𝒞.card : ℝ) * (Real.exp (1 / 2) * (C₁ * r ^ ((m : ℝ) - δ₁)))) :=
            mul_le_mul_of_nonneg_left hsq_ge (by norm_num)
        _ = (𝒞.card : ℝ) * (4 * Real.exp (1 / 2) * C₁ * r ^ ((m : ℝ) - δ₁)) := by ring
    have hmul_le : ((4 * Real.exp (1 / 2) * C₁)⁻¹ * r ^ (3 * δ₁ - (m : ℝ))) *
        (4 * Real.exp (1 / 2) * C₁ * r ^ ((m : ℝ) - δ₁)) ≤
        (𝒞.card : ℝ) * (4 * Real.exp (1 / 2) * C₁ * r ^ ((m : ℝ) - δ₁)) := by
      rw [hmul]; exact hsq_ge'
    exact le_of_mul_le_mul_right hmul_le hden_pos
  obtain ⟨P_set, hP_X, hP_sep, hP_card⟩ := separated_points_from_cells hm hr_pos X 𝒞
    (fun q hq ↦ (Finset.mem_filter.1 hq).2)
  have hP_card_ge : c_sep * r ^ (3 * δ₁ - (m : ℝ)) ≤ (P_set.card : ℝ) := by
    have hD_pow_pos : (0 : ℝ) < (D : ℝ) ^ m := pow_pos hD_pos m
    have hc_sep_eq : c_sep * (D : ℝ) ^ m = (4 * Real.exp (1 / 2) * C₁)⁻¹ := by
      simp only [c_sep]
      rw [mul_inv_rev, mul_comm ((D : ℝ) ^ m)⁻¹, mul_assoc, inv_mul_cancel₀ hD_pow_pos.ne', mul_one]
    have hmul : c_sep * r ^ (3 * δ₁ - (m : ℝ)) * (D : ℝ) ^ m ≤ (P_set.card : ℝ) * (D : ℝ) ^ m := by
      calc c_sep * r ^ (3 * δ₁ - (m : ℝ)) * (D : ℝ) ^ m
          = (c_sep * (D : ℝ) ^ m) * r ^ (3 * δ₁ - (m : ℝ)) := by ring
        _ = (4 * Real.exp (1 / 2) * C₁)⁻¹ * r ^ (3 * δ₁ - (m : ℝ)) := by rw [hc_sep_eq]
        _ ≤ (𝒞.card : ℝ) := h𝒞_card
        _ ≤ (D : ℝ) ^ m * (P_set.card : ℝ) := hP_card
        _ = (P_set.card : ℝ) * (D : ℝ) ^ m := by ring
    exact le_of_mul_le_mul_right hmul hD_pow_pos
  set h_l : ℝ := l / Real.sqrt (m : ℝ)
  have hh_l_pos : 0 < h_l := div_pos hl_pos hsqrt_pos
  have hh_l_le_R : h_l ≤ R := ((div_le_one hsqrt_pos).2 (hl_le_one.trans hsqrt_ge)).trans hR
  have hbox_ne : (gridBox m R h_l).Nonempty :=
    ⟨gridIdx h_l 0, gridIdx_mem_gridBox hh_l_pos (Metric.mem_closedBall_self hR_pos.le)⟩
  obtain ⟨q₀, _, hq₀_card⟩ := exists_fiber_card_ge P_set (gridBox m R h_l) hbox_ne (gridIdx h_l)
    (fun p hp ↦ gridIdx_mem_gridBox hh_l_pos (hX_sub (hP_X p hp)))
  set P_B : Finset (E m) := P_set.filter (fun p ↦ gridIdx h_l p = q₀)
  have hPB_card_ge : c_B * r ^ (3 * δ₁) * (l / r) ^ m ≤ (P_B.card : ℝ) := by
    have hbox_le : ((gridBox m R h_l).card : ℝ) ≤ (5 * R * Real.sqrt (m : ℝ)) ^ m * (l ^ m)⁻¹ := by
      calc ((gridBox m R h_l).card : ℝ)
          ≤ (5 * R / h_l) ^ m := gridBox_card_le m hh_l_pos hh_l_le_R
        _ = (5 * R * Real.sqrt (m : ℝ)) ^ m * (l ^ m)⁻¹ := by
            have : 5 * R / h_l = (5 * R * Real.sqrt (m : ℝ)) * l⁻¹ := by
              simp only [h_l]; field_simp [hl_pos.ne', hsqrt_pos.ne']
            rw [this, mul_pow, inv_pow]
    have hpow_r : r ^ (3 * δ₁ - (m : ℝ)) = r ^ (3 * δ₁) * (r ^ m)⁻¹ := by
      rw [Real.rpow_sub hr_pos, Real.rpow_natCast, div_eq_mul_inv]
    have hmul : c_sep * (r ^ (3 * δ₁) * (r ^ m)⁻¹) ≤
        ((5 * R * Real.sqrt (m : ℝ)) ^ m * (l ^ m)⁻¹) * (P_B.card : ℝ) := by
      rw [← hpow_r]
      exact hP_card_ge.trans (hq₀_card.trans (mul_le_mul_of_nonneg_right hbox_le (Nat.cast_nonneg _)))
    have hpos_fac : 0 < (5 * R * Real.sqrt (m : ℝ)) ^ m * (l ^ m)⁻¹ := by positivity
    have hmul2 : (c_B * r ^ (3 * δ₁) * (l / r) ^ m) *
        ((5 * R * Real.sqrt (m : ℝ)) ^ m * (l ^ m)⁻¹) ≤
        (P_B.card : ℝ) * ((5 * R * Real.sqrt (m : ℝ)) ^ m * (l ^ m)⁻¹) := by
      have hlhs : (c_B * r ^ (3 * δ₁) * (l / r) ^ m) *
          ((5 * R * Real.sqrt (m : ℝ)) ^ m * (l ^ m)⁻¹) =
          c_sep * (r ^ (3 * δ₁) * (r ^ m)⁻¹) := by
        have h5_ne : (5 * R * Real.sqrt (m : ℝ)) ^ m ≠ 0 := by positivity
        have hl_ne : l ^ m ≠ 0 := by positivity
        rw [div_pow, div_eq_mul_inv (l ^ m)]
        simp only [c_B]
        calc (c_sep * ((5 * R * Real.sqrt (m : ℝ)) ^ m)⁻¹ * r ^ (3 * δ₁) * (l ^ m * (r ^ m)⁻¹)) *
              ((5 * R * Real.sqrt (m : ℝ)) ^ m * (l ^ m)⁻¹)
            = c_sep * (r ^ (3 * δ₁) * (r ^ m)⁻¹) *
                (((5 * R * Real.sqrt (m : ℝ)) ^ m)⁻¹ * (5 * R * Real.sqrt (m : ℝ)) ^ m) *
                (l ^ m * (l ^ m)⁻¹) := by ring
          _ = c_sep * (r ^ (3 * δ₁) * (r ^ m)⁻¹) := by
                rw [inv_mul_cancel₀ h5_ne, mul_inv_cancel₀ hl_ne, mul_one, mul_one]
      rw [hlhs, mul_comm (P_B.card : ℝ)]
      exact hmul
    exact le_of_mul_le_mul_right hmul2 hpos_fac
  have hPB_ne : P_B.Nonempty := by
    have hpos : (0 : ℝ) < (P_B.card : ℝ) := lt_of_lt_of_le (by positivity) hPB_card_ge
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  obtain ⟨x₀, hx₀⟩ := hPB_ne
  have hPB_X : ∀ p ∈ P_B, p ∈ X := fun p hp ↦ hP_X p (Finset.mem_filter.1 hp).1
  have hPB_sep : ∀ x ∈ P_B, ∀ y ∈ P_B, x ≠ y → r ≤ dist x y := fun x hx y hy hne ↦
    hP_sep x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
  have hPB_ball : ∀ p ∈ P_B, p ∈ Metric.closedBall x₀ l := fun p hp ↦
    dist_le_of_mem_gridCell hm hl_pos (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hx₀).2
  exact ⟨P_B, x₀, hx₀, hPB_X, hPB_sep, hPB_ball, hPB_card_ge⟩

private lemma poly_remez_absorption {q : ℕ}
    {C_lip C_rem c_B c_v j c κ δ₁ r l : ℝ}
    (hC_lip_pos : 0 < C_lip) (hC_rem_pos : 0 < C_rem)
    (hc_B_pos : 0 < c_B) (hc_v_eq : c_v = c_B * (8 : ℝ)⁻¹ ^ m)
    (hκ : 0 < κ) (hr_pos : 0 < r) (hr_le_one : r ≤ 1)
    (hl_eq : l = r ^ (1 - c / 2)) (hr_le_l : r ≤ l)
    (P : MvPolynomial (Fin m) ℝ) (hP_deg : P.totalDegree ≤ q)
    (L : E m → ℝ) (x₀ : E m) (P_B : Finset (E m))
    (hPB_sep : ∀ x ∈ P_B, ∀ y ∈ P_B, x ≠ y → r ≤ dist x y)
    (hPB_ball : ∀ p ∈ P_B, p ∈ Metric.closedBall x₀ l)
    (hPB_card : c_B * r ^ (3 * δ₁) * (l / r) ^ m ≤ (P_B.card : ℝ))
    (hPB_L : ∀ p ∈ P_B, |L p| ≤ r ^ (j + κ / 2))
    (hLP_le : ∀ y ∈ Metric.closedBall x₀ (2 * l),
      |L y - MvPolynomial.eval (fun a ↦ y a) P| ≤ r ^ (j + κ))
    (h_lip : ∀ (P : MvPolynomial (Fin m) ℝ), P.totalDegree ≤ q → ∀ (x : E m) (ρ : ℝ), 0 < ρ →
      ∀ b : ℝ, (∀ y ∈ Metric.closedBall x ρ, |MvPolynomial.eval (fun a ↦ y a) P| ≤ b) →
        ∀ y ∈ Metric.closedBall x ρ, ∀ z ∈ Metric.closedBall x ρ,
          |MvPolynomial.eval (fun a ↦ y a) P - MvPolynomial.eval (fun a ↦ z a) P| ≤
            C_lip * b * (‖y - z‖ / ρ))
    (h_remez : ∀ (P : MvPolynomial (Fin m) ℝ), P.totalDegree ≤ q → ∀ (x : E m) (ρ : ℝ), 0 < ρ →
      ∀ (S : Set (E m)), MeasurableSet S → S ⊆ Metric.closedBall x ρ → ∀ v : ℝ, 0 < v →
        v * volume.real (Metric.closedBall x ρ) ≤ volume.real S → ∀ b : ℝ,
          (∀ y ∈ S, |MvPolynomial.eval (fun a ↦ y a) P| ≤ b) →
            ∀ y ∈ Metric.closedBall x ρ, |MvPolynomial.eval (fun a ↦ y a) P| ≤
              C_rem * v ^ (-(q : ℝ)) * b)
    (hb7 : (C_rem * c_v ^ (-(q : ℝ)) * (C_lip / 8)) * r ^ (c / 2 - 3 * (q : ℝ) * δ₁) < 1 / 2)
    (hb8 : (4 * C_rem * c_v ^ (-(q : ℝ))) * r ^ ((κ / 2 - 3 * (q : ℝ) * δ₁) - 3 * κ / 8) < 1) :
    ∀ y ∈ Metric.closedBall x₀ (2 * l),
      |MvPolynomial.eval (fun a ↦ y a) P| ≤ r ^ (j + 3 * κ / 8) := by
  have hl_pos : 0 < l := by rw [hl_eq]; exact Real.rpow_pos_of_pos hr_pos _
  have hc_v_pos : 0 < c_v := by rw [hc_v_eq]; positivity
  set B' : Set (E m) := Metric.closedBall x₀ (2 * l)
  obtain ⟨y_max, hy_max_mem, hy_max⟩ := poly_max_on_ball P x₀ (by positivity : (0 : ℝ) ≤ 2 * l)
  set b₁ : ℝ := |MvPolynomial.eval (fun a ↦ y_max a) P|
  have hb₁_nn : 0 ≤ b₁ := abs_nonneg _
  set S : Set (E m) := ⋃ p ∈ P_B, Metric.closedBall p (r / 4)
  have hS_meas : MeasurableSet S :=
    Finset.measurableSet_biUnion P_B (fun _ _ ↦ measurableSet_closedBall)
  have hS_sub : S ⊆ B' := by
    intro y hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    have hpB : dist p x₀ ≤ l := hPB_ball p hp
    have hyp' : dist y p ≤ r / 4 := hyp
    have htri : dist y x₀ ≤ dist y p + dist p x₀ := dist_triangle y p x₀
    show dist y x₀ ≤ 2 * l
    linarith only [hpB, hyp', htri, hr_le_l, hl_pos]
  set v : ℝ := c_v * r ^ (3 * δ₁) with hv_def
  have hv_pos : 0 < v := by positivity
  have hS_vol : v * volume.real B' ≤ volume.real S := by
    rw [volume_real_union_balls_eq hr_pos hl_pos hPB_sep x₀]
    have hvol_nn : 0 ≤ volume.real B' := measureReal_nonneg
    refine mul_le_mul_of_nonneg_right ?_ hvol_nn
    have hcancel : (l / r) ^ m * (r / l) ^ m = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm l r, div_self (mul_pos hr_pos hl_pos).ne', one_pow]
    calc v = c_B * (8 : ℝ)⁻¹ ^ m * r ^ (3 * δ₁) := by rw [hv_def, hc_v_eq]
      _ = (c_B * r ^ (3 * δ₁) * (l / r) ^ m) * ((8 : ℝ)⁻¹ ^ m * (r / l) ^ m) := by
          calc c_B * (8 : ℝ)⁻¹ ^ m * r ^ (3 * δ₁)
              = c_B * (8 : ℝ)⁻¹ ^ m * r ^ (3 * δ₁) * ((l / r) ^ m * (r / l) ^ m) := by
                rw [hcancel, mul_one]
            _ = (c_B * r ^ (3 * δ₁) * (l / r) ^ m) * ((8 : ℝ)⁻¹ ^ m * (r / l) ^ m) := by ring
      _ ≤ (P_B.card : ℝ) * ((8 : ℝ)⁻¹ ^ m * (r / l) ^ m) :=
          mul_le_mul_of_nonneg_right hPB_card (by positivity)
      _ = (P_B.card : ℝ) * (8 : ℝ)⁻¹ ^ m * (r / l) ^ m := by ring
  set b_S : ℝ := 2 * r ^ (j + κ / 2) + (C_lip / 8) * b₁ * r ^ (c / 2) with hb_S_def
  have hP_on_S : ∀ y ∈ S, |MvPolynomial.eval (fun a ↦ y a) P| ≤ b_S := by
    intro y hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    have hp_B' : p ∈ B' := by
      have hdp : dist p x₀ ≤ l := hPB_ball p hp
      show dist p x₀ ≤ 2 * l; linarith only [hdp, hl_pos]
    have hy_B' : y ∈ B' := hS_sub hy
    have hlip_yp := h_lip P hP_deg x₀ (2 * l) (by positivity) b₁ hy_max y hy_B' p hp_B'
    have hdist_yp : ‖y - p‖ / (2 * l) ≤ (1 / 8) * r ^ (c / 2) := by
      have hnorm : ‖y - p‖ ≤ r / 4 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hyp
      have hdiv : r / l = r ^ (c / 2) := by
        rw [hl_eq, div_eq_iff (Real.rpow_pos_of_pos hr_pos _).ne', ← Real.rpow_add hr_pos]
        have : c / 2 + (1 - c / 2) = 1 := by ring
        rw [this, Real.rpow_one]
      calc ‖y - p‖ / (2 * l) ≤ (r / 4) / (2 * l) :=
            div_le_div_of_nonneg_right hnorm (by positivity)
        _ = (1 / 8) * (r / l) := by ring
        _ = (1 / 8) * r ^ (c / 2) := by rw [hdiv]
    have hdiff_yp : |MvPolynomial.eval (fun a ↦ y a) P - MvPolynomial.eval (fun a ↦ p a) P| ≤
        (C_lip / 8) * b₁ * r ^ (c / 2) := by
      calc |MvPolynomial.eval (fun a ↦ y a) P - MvPolynomial.eval (fun a ↦ p a) P|
          ≤ C_lip * b₁ * (‖y - p‖ / (2 * l)) := hlip_yp
        _ ≤ C_lip * b₁ * ((1 / 8) * r ^ (c / 2)) :=
            mul_le_mul_of_nonneg_left hdist_yp (mul_nonneg hC_lip_pos.le hb₁_nn)
        _ = (C_lip / 8) * b₁ * r ^ (c / 2) := by ring
    have hP_p : |MvPolynomial.eval (fun a ↦ p a) P| ≤ 2 * r ^ (j + κ / 2) := by
      have h1 : |L p| ≤ r ^ (j + κ / 2) := hPB_L p hp
      have h2 : |L p - MvPolynomial.eval (fun a ↦ p a) P| ≤ r ^ (j + κ) := hLP_le p hp_B'
      have h3 : r ^ (j + κ) ≤ r ^ (j + κ / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one (by linarith only [hκ])
      have htri := abs_sub_le (MvPolynomial.eval (fun a ↦ p a) P) (L p) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at htri
      linarith only [h1, h2, h3, htri]
    have htri := abs_sub_le (MvPolynomial.eval (fun a ↦ y a) P) (MvPolynomial.eval (fun a ↦ p a) P) 0
    rw [sub_zero, sub_zero] at htri
    linarith only [hb_S_def, hdiff_yp, hP_p, htri]
  have hrem := h_remez P hP_deg x₀ (2 * l) (by positivity) S hS_meas hS_sub v hv_pos hS_vol b_S
    hP_on_S y_max hy_max_mem
  have hv_pow : v ^ (-(q : ℝ)) = c_v ^ (-(q : ℝ)) * r ^ (-3 * (q : ℝ) * δ₁) := by
    rw [hv_def, Real.mul_rpow hc_v_pos.le (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_mul hr_pos.le,
      show 3 * δ₁ * -(q : ℝ) = -3 * (q : ℝ) * δ₁ by ring]
  have hb₁_le : b₁ ≤ r ^ (j + 3 * κ / 8) := by
    have hrem' : b₁ ≤ (2 * C_rem * c_v ^ (-(q : ℝ))) * r ^ (j + κ / 2 - 3 * (q : ℝ) * δ₁) +
        ((C_rem * c_v ^ (-(q : ℝ)) * (C_lip / 8)) * r ^ (c / 2 - 3 * (q : ℝ) * δ₁)) * b₁ := by
      have hpow1 : r ^ (-3 * (q : ℝ) * δ₁) * r ^ (j + κ / 2) =
          r ^ (j + κ / 2 - 3 * (q : ℝ) * δ₁) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      have hpow2 : r ^ (-3 * (q : ℝ) * δ₁) * r ^ (c / 2) =
          r ^ (c / 2 - 3 * (q : ℝ) * δ₁) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      have hexp : C_rem * v ^ (-(q : ℝ)) * b_S =
          (2 * C_rem * c_v ^ (-(q : ℝ))) * r ^ (j + κ / 2 - 3 * (q : ℝ) * δ₁) +
          ((C_rem * c_v ^ (-(q : ℝ)) * (C_lip / 8)) * r ^ (c / 2 - 3 * (q : ℝ) * δ₁)) * b₁ := by
        rw [hv_pow, hb_S_def]
        calc C_rem * (c_v ^ (-(q : ℝ)) * r ^ (-3 * (q : ℝ) * δ₁)) *
              (2 * r ^ (j + κ / 2) + C_lip / 8 * b₁ * r ^ (c / 2))
            = (2 * C_rem * c_v ^ (-(q : ℝ))) * (r ^ (-3 * (q : ℝ) * δ₁) * r ^ (j + κ / 2)) +
              (C_rem * c_v ^ (-(q : ℝ)) * (C_lip / 8)) *
                (r ^ (-3 * (q : ℝ) * δ₁) * r ^ (c / 2)) * b₁ := by ring
          _ = (2 * C_rem * c_v ^ (-(q : ℝ))) * r ^ (j + κ / 2 - 3 * (q : ℝ) * δ₁) +
              ((C_rem * c_v ^ (-(q : ℝ)) * (C_lip / 8)) *
                r ^ (c / 2 - 3 * (q : ℝ) * δ₁)) * b₁ := by rw [hpow1, hpow2]
      rw [← hexp]
      exact hrem
    have habs : ((C_rem * c_v ^ (-(q : ℝ)) * (C_lip / 8)) * r ^ (c / 2 - 3 * (q : ℝ) * δ₁)) * b₁ ≤
        (1 / 2) * b₁ :=
      mul_le_mul_of_nonneg_right hb7.le hb₁_nn
    have hb₁_mid : b₁ ≤ (4 * C_rem * c_v ^ (-(q : ℝ))) * r ^ (j + κ / 2 - 3 * (q : ℝ) * δ₁) := by
      have hhalf : (1 / 2) * b₁ ≤
          (2 * C_rem * c_v ^ (-(q : ℝ))) * r ^ (j + κ / 2 - 3 * (q : ℝ) * δ₁) := by
        linarith only [hrem', habs]
      calc b₁ = 2 * ((1 / 2) * b₁) := by ring
        _ ≤ 2 * ((2 * C_rem * c_v ^ (-(q : ℝ))) * r ^ (j + κ / 2 - 3 * (q : ℝ) * δ₁)) :=
            mul_le_mul_of_nonneg_left hhalf (by norm_num)
        _ = (4 * C_rem * c_v ^ (-(q : ℝ))) * r ^ (j + κ / 2 - 3 * (q : ℝ) * δ₁) := by ring
    have hpow3 : r ^ (j + κ / 2 - 3 * (q : ℝ) * δ₁) =
        r ^ ((κ / 2 - 3 * (q : ℝ) * δ₁) - 3 * κ / 8) * r ^ (j + 3 * κ / 8) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    rw [hpow3, ← mul_assoc] at hb₁_mid
    calc b₁ ≤ ((4 * C_rem * c_v ^ (-(q : ℝ))) *
            r ^ ((κ / 2 - 3 * (q : ℝ) * δ₁) - 3 * κ / 8)) * r ^ (j + 3 * κ / 8) := hb₁_mid
      _ ≤ 1 * r ^ (j + 3 * κ / 8) :=
          mul_le_mul_of_nonneg_right hb8.le (Real.rpow_nonneg hr_pos.le _)
      _ = r ^ (j + 3 * κ / 8) := one_mul _
  exact fun y hy ↦ (hy_max y hy).trans hb₁_le

/-! ### Main theorem -/

/-- For small losses the scales of `MidScale` cannot occur infinitely often. -/
theorem mid_contradiction (hm : 1 ≤ m) {j c κ : ℝ} (hj : 0 < j) (hc : 0 < c) (hc2 : c < 1 / 2)
    (hκ : 0 < κ) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ (α : Measure (E m)) [IsFiniteMeasure α] (R C₀ : ℝ), 1 ≤ R →
      ¬ ∃ᶠ i : ℕ in atTop, MidScale α j c κ δ₁ R C₀ i := by
  -- Choose polynomial degree q, small exponents ε₀ and δ₁.
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (2 * (j + κ + 1 + (m : ℝ)) / c)
  set q : ℕ := q₀ + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.succ_pos q₀
  have hq_exp : j + κ + 1 < (c / 2) * ((q : ℝ) + 1) - (m : ℝ) := by
    have hq_gt : 2 * (j + κ + 1 + (m : ℝ)) / c < (q : ℝ) + 1 := by
      have : (q₀ : ℝ) < (q : ℝ) + 1 := by simp [q]; linarith
      exact lt_trans hq₀ this
    have hmul : 2 * (j + κ + 1 + (m : ℝ)) < c * ((q : ℝ) + 1) := by
      have := (div_lt_iff₀ hc).1 hq_gt
      linarith
    linarith
  set ε₀ : ℝ := κ / 16 with hε₀_def
  have hε₀_pos : 0 < ε₀ := by positivity
  set δ₁ : ℝ := min (ε₀ / 4) (min (c / (12 * (q : ℝ))) (κ / (32 * (q : ℝ))))
  have hδ₁_pos : 0 < δ₁ := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ₁_le_ε : δ₁ ≤ ε₀ / 4 := min_le_left _ _
  have hδ₁_le_c : δ₁ ≤ c / (12 * (q : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_le_κ : δ₁ ≤ κ / (32 * (q : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  have h3qδ_c : 3 * (q : ℝ) * δ₁ ≤ c / 4 := by
    have := mul_le_mul_of_nonneg_left hδ₁_le_c (by positivity : (0 : ℝ) ≤ 3 * (q : ℝ))
    have heq : 3 * (q : ℝ) * (c / (12 * (q : ℝ))) = c / 4 := by field_simp [hq_pos.ne']; ring
    linarith
  have h3qδ_κ : 3 * (q : ℝ) * δ₁ ≤ 3 * κ / 32 := by
    have := mul_le_mul_of_nonneg_left hδ₁_le_κ (by positivity : (0 : ℝ) ≤ 3 * (q : ℝ))
    have heq : 3 * (q : ℝ) * (κ / (32 * (q : ℝ))) = 3 * κ / 32 := by field_simp [hq_pos.ne']
    linarith
  refine ⟨δ₁, hδ₁_pos, ?_⟩
  intro α hα R C₀ hR hfreq
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_pos
  set C₁ : ℝ := max C₀ 1
  have hC₁_ge : 1 ≤ C₁ := le_max_right C₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge
  have hC₀_le : C₀ ≤ C₁ := le_max_left C₀ 1
  obtain ⟨C_sm, hC_sm_nn, h_smooth⟩ := lowPass_smooth m (q + 1)
  obtain ⟨C_tay, hC_tay_pos, h_taylor⟩ := taylor_poly m q
  obtain ⟨C_lip, hC_lip_pos, h_lip⟩ := poly_lipschitz m q
  obtain ⟨C_rem, hC_rem_pos, h_remez⟩ := poly_remez m q hm
  set D : ℕ := ⌈Real.sqrt (m : ℝ)⌉₊ + 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.succ_pos _
  set c_sep : ℝ := (4 * Real.exp (1 / 2) * C₁ * (D : ℝ) ^ m)⁻¹
  have hc_sep_pos : 0 < c_sep := by positivity
  set c_B : ℝ := c_sep * ((5 * R * Real.sqrt (m : ℝ)) ^ m)⁻¹
  have hc_B_pos : 0 < c_B := by positivity
  set c_v : ℝ := c_B * (8 : ℝ)⁻¹ ^ m
  -- Collect all asymptotic small-r conditions independent of i.
  have hev1 : ∀ᶠ i : ℕ in atTop,
      (5 * R * Real.sqrt (m : ℝ)) ^ m * ((2 : ℝ)⁻¹ ^ i) ^ (ε₀ - δ₁) < 1 / 4 :=
    eventually_mul_rpow_lt (by linarith only [hε₀_pos, hδ₁_le_ε]) (by norm_num)
  have hev2 : ∀ᶠ i : ℕ in atTop,
      2 * C₁ * ((2 : ℝ)⁻¹ ^ i) ^ (κ / 2 - δ₁) < 1 / 4 :=
    eventually_mul_rpow_lt (by linarith only [hκ, hε₀_def, hδ₁_le_ε]) (by norm_num)
  have hev3 : ∀ᶠ i : ℕ in atTop,
      2 * C₁ * ((2 : ℝ)⁻¹ ^ i) ^ (κ / 4 - (δ₁ + ε₀)) < 1 :=
    eventually_mul_rpow_lt (by linarith only [hκ, hε₀_def, hδ₁_le_ε]) zero_lt_one
  have hev5 : ∀ᶠ i : ℕ in atTop,
      (Real.sqrt 2 * R) * ((2 : ℝ)⁻¹ ^ i) ^ (c / 2) < 1 :=
    eventually_mul_rpow_lt (by linarith only [hc]) zero_lt_one
  have hexp6 : 0 < (c / 2) * ((q : ℝ) + 1) - (1 - c) * (m : ℝ) - (j + κ) := by
    have hcm : 0 ≤ c * (m : ℝ) := mul_nonneg hc.le hm_pos.le
    have h1c : (1 - c) * (m : ℝ) = (m : ℝ) - c * (m : ℝ) := by ring
    linarith only [hq_exp, hcm, h1c]
  have hev6 : ∀ᶠ i : ℕ in atTop,
      (C_tay * C_sm * α.real univ * 2 ^ (q + 1)) *
        ((2 : ℝ)⁻¹ ^ i) ^ ((c / 2) * ((q : ℝ) + 1) - (1 - c) * (m : ℝ) - (j + κ)) < 1 :=
    eventually_mul_rpow_lt hexp6 zero_lt_one
  have hev7 : ∀ᶠ i : ℕ in atTop,
      (C_rem * c_v ^ (-(q : ℝ)) * (C_lip / 8)) *
        ((2 : ℝ)⁻¹ ^ i) ^ (c / 2 - 3 * (q : ℝ) * δ₁) < 1 / 2 :=
    eventually_mul_rpow_lt (by linarith only [hc, h3qδ_c]) (by norm_num)
  have hev8 : ∀ᶠ i : ℕ in atTop,
      (4 * C_rem * c_v ^ (-(q : ℝ))) *
        ((2 : ℝ)⁻¹ ^ i) ^ ((κ / 2 - 3 * (q : ℝ) * δ₁) - 3 * κ / 8) < 1 :=
    eventually_mul_rpow_lt (by linarith only [hκ, h3qδ_κ]) zero_lt_one
  have hev9 : ∀ᶠ i : ℕ in atTop,
      1 * ((2 : ℝ)⁻¹ ^ i) ^ (3 * κ / 8 - κ / 4) < 1 / 2 :=
    eventually_mul_rpow_lt (by linarith only [hκ]) (by norm_num)
  have hev10 : ∀ᶠ i : ℕ in atTop,
      1 * ((2 : ℝ)⁻¹ ^ i) ^ (κ - κ / 4) < 1 / 2 :=
    eventually_mul_rpow_lt (by linarith only [hκ]) (by norm_num)
  have hev_all :=
    (((((((hev1.and hev2).and hev3).and hev5).and hev6).and hev7).and hev8).and hev9).and hev10
  obtain ⟨i, hmid, ⟨⟨⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩, hb9⟩, hb10⟩⟩ :=
    (hfreq.and_eventually hev_all).exists
  -- Unpack MidScale at this single large scale i.
  obtain ⟨η, hη_fin, hη_supp, hη_mass, hη_gE, hη_mollM, hη_L, hη_diff⟩ := hmid
  haveI : IsFiniteMeasure η := hη_fin
  set r : ℝ := (2 : ℝ)⁻¹ ^ i
  have hr_pos : 0 < r := by positivity
  have hr_le_one : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set t₀ : ℝ := (2 : ℝ)⁻¹ ^ ⌊(1 - c) * (i : ℝ)⌋₊
  have ht₀_pos : 0 < t₀ := by positivity
  set L : E m → ℝ := lowPass t₀ α
  set G : E m → ℝ := moll (R * r) L
  have hRr_pos : 0 < R * r := mul_pos hR_pos hr_pos
  have hη_gE' : gE r η η ≤ C₁ * r ^ ((m : ℝ) - δ₁) :=
    hη_gE.trans (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg hr_pos.le _))
  have hη_mollM' : ∀ p, r ^ (j + δ₁ - (m : ℝ)) * η.real (Metric.closedBall p r) ≤
      C₁ * mollM (R * r) α p := fun p ↦
    (hη_mollM p).trans (mul_le_mul_of_nonneg_right hC₀_le (mollM_nonneg α hRr_pos p))
  have hη_L' : ∫ p, |L p| ∂η ≤ C₁ * r ^ (j + κ) :=
    hη_L.trans (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg hr_pos.le _))
  have hη_diff' : ∫ p, |mollM (R * r) α p - G p| ∂η ≤ C₁ * r ^ (j + κ) :=
    hη_diff.trans (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg hr_pos.le _))
  obtain ⟨hL_smooth, hL_deriv⟩ := h_smooth α t₀ ht₀_pos
  have hL_cont : Continuous L := hL_smooth.continuous
  -- Steps 1 & 2: Good set X with large mass and pointwise bounds on L and G.
  obtain ⟨X, hX_sub, hX_mass, hX_L, hX_G⟩ := good_set_step hm α η hR hC₁_pos hκ hr_pos hr_le_one
    L hL_cont hη_supp hη_mass hη_mollM' hη_L' hη_diff' hb1 hb2 hb3
  -- Steps 3 & 4: Concentrated r-separated points in a ball of radius l = r^(1 - c/2).
  set l : ℝ := r ^ (1 - c / 2)
  have hl_pos : 0 < l := Real.rpow_pos_of_pos hr_pos _
  have hl_le_one : l ≤ 1 := Real.rpow_le_one hr_pos.le hr_le_one (by linarith only [hc2])
  have hr_le_l : r ≤ l := by
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ (1 - c / 2) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one (by linarith only [hc])
  have hRr_le_l : Real.sqrt 2 * R * r ≤ l := by
    have hpow : r = r ^ (c / 2) * l := by
      simp only [l]
      rw [← Real.rpow_add hr_pos, show c / 2 + (1 - c / 2) = (1 : ℝ) by ring, Real.rpow_one]
    calc Real.sqrt 2 * R * r
        = Real.sqrt 2 * R * (r ^ (c / 2) * l) := congrArg (Real.sqrt 2 * R * ·) hpow
      _ = ((Real.sqrt 2 * R) * r ^ (c / 2)) * l := by ring
      _ ≤ 1 * l := mul_le_mul_of_nonneg_right hb5.le hl_pos.le
      _ = l := one_mul l
  obtain ⟨P_B, x₀, hx₀, hPB_X, hPB_sep, hPB_ball, hPB_card_ge⟩ :=
    concentrated_separated_points hm η X hR hC₁_pos hr_pos hl_pos hl_le_one hX_sub hX_mass hη_gE'
  set B' : Set (E m) := Metric.closedBall x₀ (2 * l)
  -- Step 5: Taylor polynomial P of degree ≤ q approximating L on B'.
  obtain ⟨P, hP_deg, hP_approx⟩ := h_taylor L (C_sm * t₀ ^ (-(m : ℝ) - ((q + 1 : ℕ) : ℝ)) * α.real univ)
    (by simpa using hL_smooth) hL_deriv x₀ (2 * l) (by positivity)
  have hLP_le : ∀ y ∈ B', |L y - MvPolynomial.eval (fun a ↦ y a) P| ≤ r ^ (j + κ) := by
    intro y hy
    have ht₀_ge : r ^ (1 - c) ≤ t₀ := rpow_one_sub_le_t0 (by linarith only [hc2]) i
    have ht₀_pow : t₀ ^ (-(m : ℝ) - ((q + 1 : ℕ) : ℝ)) ≤
        r ^ ((1 - c) * (-(m : ℝ) - ((q + 1 : ℕ) : ℝ))) := by
      have hneg : -(m : ℝ) - ((q + 1 : ℕ) : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ (m : ℝ) + ((q + 1 : ℕ) : ℝ) := by positivity
        linarith only [this]
      calc t₀ ^ (-(m : ℝ) - ((q + 1 : ℕ) : ℝ))
          ≤ (r ^ (1 - c)) ^ (-(m : ℝ) - ((q + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr_pos _) ht₀_ge hneg
        _ = r ^ ((1 - c) * (-(m : ℝ) - ((q + 1 : ℕ) : ℝ))) :=
            (Real.rpow_mul hr_pos.le _ _).symm
    have hl_pow : (2 * l) ^ (q + 1) = 2 ^ (q + 1) * r ^ ((1 - c / 2) * ((q + 1 : ℕ) : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast l (q + 1)]
      dsimp only [l]
      rw [← Real.rpow_mul hr_pos.le]
    have hprod_r : r ^ ((1 - c) * (-(m : ℝ) - ((q + 1 : ℕ) : ℝ))) *
        r ^ ((1 - c / 2) * ((q + 1 : ℕ) : ℝ)) =
        r ^ ((c / 2) * ((q : ℝ) + 1) - (1 - c) * (m : ℝ) - (j + κ)) * r ^ (j + κ) := by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
      congr 1; push_cast; ring
    have hbound : C_tay * (C_sm * t₀ ^ (-(m : ℝ) - ((q + 1 : ℕ) : ℝ)) * α.real univ) *
        (2 * l) ^ (q + 1) ≤ r ^ (j + κ) := by
      have h1 : C_tay * (C_sm * t₀ ^ (-(m : ℝ) - ((q + 1 : ℕ) : ℝ)) * α.real univ) *
          (2 * l) ^ (q + 1) ≤
          C_tay * (C_sm * r ^ ((1 - c) * (-(m : ℝ) - ((q + 1 : ℕ) : ℝ))) * α.real univ) *
          (2 * l) ^ (q + 1) := by
        have hα_nn : 0 ≤ α.real univ := measureReal_nonneg
        gcongr
      calc C_tay * (C_sm * t₀ ^ (-(m : ℝ) - ((q + 1 : ℕ) : ℝ)) * α.real univ) * (2 * l) ^ (q + 1)
          ≤ C_tay * (C_sm * r ^ ((1 - c) * (-(m : ℝ) - ((q + 1 : ℕ) : ℝ))) * α.real univ) *
            (2 ^ (q + 1) * r ^ ((1 - c / 2) * ((q + 1 : ℕ) : ℝ))) := by
            rw [← hl_pow]; exact h1
        _ = (C_tay * C_sm * α.real univ * 2 ^ (q + 1)) *
            (r ^ ((1 - c) * (-(m : ℝ) - ((q + 1 : ℕ) : ℝ))) *
              r ^ ((1 - c / 2) * ((q + 1 : ℕ) : ℝ))) := by ring
        _ = ((C_tay * C_sm * α.real univ * 2 ^ (q + 1)) *
            r ^ ((c / 2) * ((q : ℝ) + 1) - (1 - c) * (m : ℝ) - (j + κ))) * r ^ (j + κ) := by
            rw [hprod_r]; ring
        _ ≤ 1 * r ^ (j + κ) :=
            mul_le_mul_of_nonneg_right hb6.le (Real.rpow_nonneg hr_pos.le _)
        _ = r ^ (j + κ) := one_mul _
    exact (hP_approx y hy).trans hbound
  -- Step 6: Remez + Lipschitz + absorption bound on |P| over B'.
  have hP_bound : ∀ y ∈ B', |MvPolynomial.eval (fun a ↦ y a) P| ≤ r ^ (j + 3 * κ / 8) :=
    poly_remez_absorption hC_lip_pos hC_rem_pos hc_B_pos rfl hκ hr_pos hr_le_one rfl hr_le_l
      P hP_deg L x₀ P_B hPB_sep hPB_ball hPB_card_ge (fun p hp ↦ hX_L p (hPB_X p hp)) hLP_le
      h_lip h_remez hb7 hb8
  -- Step 7: Contradiction at x₀ ∈ X using mollifier monotonicity.
  have hG_upper : G x₀ ≤ r ^ (j + 3 * κ / 8) + r ^ (j + κ) := by
    refine moll_le_of_le_on_closedBall hL_cont hRr_pos x₀ fun y hy ↦ ?_
    have hy_B' : y ∈ B' := by
      have hdy : dist y x₀ ≤ Real.sqrt 2 * (R * r) := hy
      rw [← mul_assoc] at hdy
      show dist y x₀ ≤ 2 * l
      linarith only [hdy, hRr_le_l, hl_pos]
    have htri := abs_sub_le (L y) (MvPolynomial.eval (fun a ↦ y a) P) 0
    rw [sub_zero, sub_zero] at htri
    have h1 : |L y - MvPolynomial.eval (fun a ↦ y a) P| ≤ r ^ (j + κ) := hLP_le y hy_B'
    have h2 : |MvPolynomial.eval (fun a ↦ y a) P| ≤ r ^ (j + 3 * κ / 8) := hP_bound y hy_B'
    linarith only [htri, h1, h2, le_abs_self (L y)]
  have hG_lower : r ^ (j + κ / 4) ≤ G x₀ := hX_G x₀ (hPB_X x₀ hx₀)
  have hlt1 : r ^ (j + 3 * κ / 8) < (1 / 2) * r ^ (j + κ / 4) := by
    have hpow : r ^ (j + 3 * κ / 8) = (1 * r ^ (3 * κ / 8 - κ / 4)) * r ^ (j + κ / 4) := by
      rw [one_mul, ← Real.rpow_add hr_pos]; congr 1; ring
    rw [hpow]
    exact mul_lt_mul_of_pos_right hb9 (Real.rpow_pos_of_pos hr_pos _)
  have hlt2 : r ^ (j + κ) < (1 / 2) * r ^ (j + κ / 4) := by
    have hpow : r ^ (j + κ) = (1 * r ^ (κ - κ / 4)) * r ^ (j + κ / 4) := by
      rw [one_mul, ← Real.rpow_add hr_pos]; congr 1; ring
    rw [hpow]
    exact mul_lt_mul_of_pos_right hb10 (Real.rpow_pos_of_pos hr_pos _)
  linarith only [hG_upper, hG_lower, hlt1, hlt2]

end KPlane
