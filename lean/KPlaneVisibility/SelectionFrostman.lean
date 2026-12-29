-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.SelectionRel
public import PaperLib.MeasureTheory.Geometric.FrostmanLemma

/-!
# Frostman measures on singleton sections

Every matrix with a large singleton section is related to some choice.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-- Explicit continuous linear equivalence between `Z k m = E k × E m` and `E (k + m)`. -/
private noncomputable def eZ (k m : ℕ) : Z k m ≃L[ℝ] E (k + m) :=
  { toFun := fun z =>
      (EuclideanSpace.equiv (Fin (k + m)) ℝ).symm fun i =>
        Sum.elim (EuclideanSpace.equiv (Fin k) ℝ z.1) (EuclideanSpace.equiv (Fin m) ℝ z.2)
          ((@finSumFinEquiv k m).symm i)
    invFun := fun y =>
      ((EuclideanSpace.equiv (Fin k) ℝ).symm fun i =>
          EuclideanSpace.equiv (Fin (k + m)) ℝ y (@finSumFinEquiv k m (Sum.inl i)),
       (EuclideanSpace.equiv (Fin m) ℝ).symm fun j =>
          EuclideanSpace.equiv (Fin (k + m)) ℝ y (@finSumFinEquiv k m (Sum.inr j)))
    map_add' := fun z w => by
      rw [← map_add]
      congr 1
      funext i
      simp only [Pi.add_apply]
      cases (@finSumFinEquiv k m).symm i <;> simp
    map_smul' := fun c z => by
      simp only [RingHom.id_apply, ← map_smul]
      congr 1
      funext i
      simp only [Pi.smul_apply]
      cases (@finSumFinEquiv k m).symm i <;> simp
    left_inv := fun z => by
      refine Prod.ext ?_ ?_
      · apply (EuclideanSpace.equiv (Fin k) ℝ).injective
        funext i
        simp
      · apply (EuclideanSpace.equiv (Fin m) ℝ).injective
        funext j
        simp
    right_inv := fun y => by
      apply (EuclideanSpace.equiv (Fin (k + m)) ℝ).injective
      funext i
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      cases h : (@finSumFinEquiv k m).symm i with
      | inl a =>
        simp only [Sum.elim_inl]
        have h' : @finSumFinEquiv k m (Sum.inl a) = i := by
          rw [← h, Equiv.apply_symm_apply]
        rw [h']
      | inr b =>
        simp only [Sum.elim_inr]
        have h' : @finSumFinEquiv k m (Sum.inr b) = i := by
          rw [← h, Equiv.apply_symm_apply]
        rw [h']
    continuous_toFun := by
      refine (EuclideanSpace.equiv (Fin (k + m)) ℝ).symm.continuous.comp
        (continuous_pi fun i => ?_)
      cases (@finSumFinEquiv k m).symm i with
      | inl a =>
        exact (continuous_apply a).comp
          ((EuclideanSpace.equiv (Fin k) ℝ).continuous.comp continuous_fst)
      | inr b =>
        exact (continuous_apply b).comp
          ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_snd)
    continuous_invFun := by
      refine Continuous.prodMk ?_ ?_
      · exact (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp
          (continuous_pi fun a =>
            (continuous_apply (@finSumFinEquiv k m (Sum.inl a))).comp
              (EuclideanSpace.equiv (Fin (k + m)) ℝ).continuous)
      · exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
          (continuous_pi fun b =>
            (continuous_apply (@finSumFinEquiv k m (Sum.inr b))).comp
              (EuclideanSpace.equiv (Fin (k + m)) ℝ).continuous) }

/-- The equivalence `eZ k m` preserves Hausdorff dimension. -/
private lemma dimH_image_eZ (S : Set (Z k m)) : dimH (eZ k m '' S) = dimH S := by
  let e := eZ k m
  apply le_antisymm
  · exact e.toContinuousLinearMap.lipschitz.dimH_image_le S
  · have h : e.symm '' (e '' S) = S := by
      ext z
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        simpa using hw
      · intro hz
        exact ⟨e z, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
    calc dimH S = dimH (e.symm '' (e '' S)) := by rw [h]
      _ ≤ dimH (e '' S) := e.symm.toContinuousLinearMap.lipschitz.dimH_image_le (e '' S)

/-- If the singleton section has dimension larger than `s`, the relation has a point over `A`. -/
theorem exists_mem_Rel {K : Set (Z k m)} (hK : IsCompact K) {s b : ℝ} (hs : 0 < s) {A : Mat k m}
    (hA : A ∈ box k m b) (hdim : ENNReal.ofReal s < dimH (sing A K)) :
    ∃ y : (ℕ → ℕ) × ProbabilityMeasure K, (A, y) ∈ Rel K s b := by
  let S : Set (Z k m) := sing A K
  have hS_meas : MeasurableSet S := measurableSet_sing hK A
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  let e : Z k m ≃L[ℝ] E (k + m) := eZ k m
  have heS_eq : e '' S = e.symm ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  have heS_meas : MeasurableSet (e '' S) := by
    rw [heS_eq]
    exact hS_meas.preimage e.symm.continuous.measurable
  let s_nn : ℝ≥0 := Real.toNNReal s
  have hs_coe : (s_nn : ℝ) = s := Real.coe_toNNReal s hs.le
  have hdim' : (s_nn : ℝ≥0∞) < dimH (e '' S) := by
    dsimp only [e]
    rw [dimH_image_eZ]
    have hs_enn : (s_nn : ℝ≥0∞) = ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_coe_nnreal, hs_coe]
    rwa [hs_enn]
  have hμH_top : μH[s] (e '' S) = ⊤ := by
    have h := hausdorffMeasure_of_lt_dimH hdim'
    rwa [hs_coe] at h
  have hμH_pos : 0 < μH[s] (e '' S) := by
    rw [hμH_top]
    exact (zero_lt_one : (0 : ℝ≥0∞) < 1).trans_le le_top
  have hfrost : ∃ μ' : Measure (E (k + m)), ∃ C : ℝ≥0∞,
      IsFiniteMeasure μ' ∧ μ' (e '' S)ᶜ = 0 ∧ 0 < μ' (e '' S) ∧
      IsFrostmanMeasure μ' s C ⊤ := by
    have hs_le : (0 : ℝ) ≤ s := hs.le
    have hμH_ne : μH[s] (e '' S) ≠ 0 := hμH_pos.ne'
    apply MeasureTheory.exists_frostmanMeasure_of_measurableSet <;> assumption
  obtain ⟨μ', C, hμ'_fin, _hμ'_supp, hμ'_pos, hfm⟩ := hfrost
  haveI : IsFiniteMeasure μ' := hμ'_fin
  rcases hfm with ⟨_hr₀, hC_ne_top, hball'⟩
  let μ : Measure (Z k m) := μ'.map e.symm
  haveI : IsFiniteMeasure μ := by
    constructor
    rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ, preimage_univ]
    exact measure_lt_top μ' univ
  have hμ_pos : 0 < μ S := by
    rw [Measure.map_apply e.symm.continuous.measurable hS_meas, ← heS_eq]
    exact hμ'_pos
  let L : ℝ := ‖e.toContinuousLinearMap‖ + 1
  have hL : 0 < L := by positivity
  let C₁ : ℝ≥0∞ := C * ENNReal.ofReal (L ^ s)
  have hC₁_ne_top : C₁ ≠ ⊤ := ENNReal.mul_ne_top hC_ne_top ENNReal.ofReal_ne_top
  have hμ_ball : ∀ x : Z k m, ∀ r : ℝ, 0 < r →
      μ (Metric.closedBall x r) ≤ C₁ * ENNReal.ofReal (r ^ s) := by
    intro x r hr
    have hsub : e.symm ⁻¹' Metric.closedBall x r ⊆
        Metric.closedEBall (e x) (ENNReal.ofReal (L * r)) := by
      intro y hy
      have hdist_xy : dist (e.symm y) x ≤ r := hy
      have hdist_y : dist y (e x) ≤ L * r := by
        calc dist y (e x)
            = dist (e (e.symm y)) (e x) := by rw [e.apply_symm_apply]
          _ = ‖e.toContinuousLinearMap (e.symm y - x)‖ := by
              rw [dist_eq_norm, ← map_sub]; rfl
          _ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm y - x‖ :=
              e.toContinuousLinearMap.le_opNorm _
          _ = ‖e.toContinuousLinearMap‖ * dist (e.symm y) x := by
              rw [dist_eq_norm]
          _ ≤ L * r := by
              have hnorm_le : ‖e.toContinuousLinearMap‖ ≤ L := le_add_of_nonneg_right zero_le_one
              exact mul_le_mul hnorm_le hdist_xy dist_nonneg hL.le
      change edist y (e x) ≤ ENNReal.ofReal (L * r)
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hdist_y
    have hpow : (ENNReal.ofReal (L * r)) ^ s = ENNReal.ofReal ((L * r) ^ s) := by
      first
      | exact ENNReal.ofReal_rpow_of_pos (mul_pos hL hr)
      | exact (ENNReal.ofReal_rpow_of_pos (mul_pos hL hr)).symm
    calc μ (Metric.closedBall x r)
        = μ' (e.symm ⁻¹' Metric.closedBall x r) :=
            Measure.map_apply e.symm.continuous.measurable Metric.isClosed_closedBall.measurableSet
      _ ≤ μ' (Metric.closedEBall (e x) (ENNReal.ofReal (L * r))) := measure_mono hsub
      _ ≤ C * (ENNReal.ofReal (L * r)) ^ s := hball' (e x) (ENNReal.ofReal (L * r)) le_top
      _ = C₁ * ENNReal.ofReal (r ^ s) := by
            dsimp only [C₁]
            rw [hpow, Real.mul_rpow hL.le hr.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg hL.le s), ← mul_assoc]
  obtain ⟨F, hFS, hF_comp, hdiff⟩ :=
    hS_meas.exists_isCompact_diff_lt (measure_ne_top μ S) hμ_pos.ne'
  have hμF_pos : 0 < μ F := by
    by_contra h0
    have hF0 : μ F = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hle : μ S ≤ μ F + μ (S \ F) := by
      calc μ S
          ≤ μ (F ∪ (S \ F)) := measure_mono fun x hx => by by_cases h : x ∈ F <;> simp [h, hx]
        _ ≤ μ F + μ (S \ F) := measure_union_le F (S \ F)
    rw [hF0, zero_add] at hle
    exact not_lt.mpr hle hdiff
  have hF_meas : MeasurableSet F := hF_comp.isClosed.measurableSet
  have hμF_ne_zero : μ F ≠ 0 := hμF_pos.ne'
  have hμF_ne_top : μ F ≠ ⊤ := measure_ne_top μ F
  let ν : Measure (Z k m) := (μ F)⁻¹ • μ.restrict F
  haveI : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hμF_ne_zero hμF_ne_top
  have hν_F : ν Fᶜ = 0 := by
    simp [ν, Measure.smul_apply, Measure.restrict_apply hF_meas.compl]
  let C₂ : ℝ≥0∞ := (μ F)⁻¹ * C₁
  have hC₂_ne_top : C₂ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hμF_ne_zero) hC₁_ne_top
  obtain ⟨N, hN⟩ := exists_nat_ge C₂.toReal
  have hC₂_le : C₂ ≤ ENNReal.ofReal (N : ℝ) := by
    rw [← ENNReal.ofReal_toReal hC₂_ne_top]
    exact ENNReal.ofReal_le_ofReal hN
  have hν_ball : ∀ x : Z k m, ∀ r : ℝ, 0 < r →
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal ((N : ℝ) * r ^ s) := by
    intro x r hr
    calc ν (Metric.closedBall x r)
        = (μ F)⁻¹ * (μ.restrict F) (Metric.closedBall x r) := by
            simp [ν, Measure.smul_apply, smul_eq_mul]
      _ ≤ (μ F)⁻¹ * μ (Metric.closedBall x r) := by
            gcongr
            exact Measure.restrict_le_self
      _ ≤ (μ F)⁻¹ * (C₁ * ENNReal.ofReal (r ^ s)) := by
            gcongr
            exact hμ_ball x r hr
      _ = C₂ * ENNReal.ofReal (r ^ s) := by
            dsimp only [C₂]
            rw [← mul_assoc]
      _ ≤ ENNReal.ofReal (N : ℝ) * ENNReal.ofReal (r ^ s) := by
            gcongr
      _ = ENNReal.ofReal ((N : ℝ) * r ^ s) := by
            rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  obtain ⟨q, hq0, hFq⟩ := exists_modulus hK hF_comp A hFS N
  have hFK : F ⊆ K := fun _ hx => (hFS hx).1
  have hν_K : ν Kᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hFK) hν_F
  let νK : Measure K := ν.comap Subtype.val
  have hν_map : νK.map Subtype.val = ν := by
    dsimp only [νK]
    rw [map_comap_subtype_coe hK_meas ν]
    refine Measure.ext fun t ht => ?_
    rw [Measure.restrict_apply ht]
    have hdiff_K : ν (t \ K) = 0 := measure_mono_null (fun _ hx => hx.2) hν_K
    have hunion : t = (t ∩ K) ∪ (t \ K) := (inter_union_diff t K).symm
    conv_rhs => rw [hunion]
    have hdisj : Disjoint (t ∩ K) (t \ K) :=
      disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    rw [measure_union hdisj (ht.diff hK_meas), hdiff_K, add_zero]
  have hνK_prob : IsProbabilityMeasure νK := by
    constructor
    have h1 : (νK.map Subtype.val) univ = νK univ := by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
    rw [← h1, hν_map, measure_univ]
  refine ⟨(q, ⟨νK, hνK_prob⟩), hA, ?_, ?_⟩
  · intro x r hr
    change (νK.map Subtype.val) (Metric.closedBall x r) ≤ ENNReal.ofReal ((q 0 : ℝ) * r ^ s)
    rw [hν_map, hq0]
    exact hν_ball x r hr
  · change (νK.map Subtype.val) (Fq A K q)ᶜ = 0
    rw [hν_map]
    exact measure_mono_null (compl_subset_compl.mpr hFq) hν_F

end KPlane
