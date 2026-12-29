-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.HyperDefs

/-!
# Projected densities on average over hyperplanes

Objects of Section 5. A rotation `Q` of `ℝ^{j+1}` stands for the unit vector `e = Qᵀ e₀` and the hyperplane `e^⊥` with coordinates.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-! ### Basic properties of `haarO`, `rot`, `tailE`, and `Mat` -/

private instance instSecondCountableTopologyMat (a b : ℕ) :
    SecondCountableTopology (Matrix (Fin a) (Fin b) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin a → Fin b → ℝ))

private instance instSecondCountableTopologyOrthogonal (n : ℕ) :
    SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) := by
  let tMat : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstance
  let f : Matrix.orthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := Subtype.val
  have hsc : @SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) tMat :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  obtain ⟨⟨b, hb_count, hb_gen⟩⟩ := hsc
  refine ⟨⟨(fun s : Set (Matrix (Fin n) (Fin n) ℝ) ↦ f ⁻¹' s) '' b, hb_count.image _, ?_⟩⟩
  change TopologicalSpace.induced f tMat = _
  rw [hb_gen]
  ext u
  change (∃ s, TopologicalSpace.GenerateOpen b s ∧ f ⁻¹' s = u) ↔
    TopologicalSpace.GenerateOpen ((fun s : Set (Matrix (Fin n) (Fin n) ℝ) ↦ f ⁻¹' s) '' b) u
  constructor
  · rintro ⟨s, hs, rfl⟩
    induction hs with
    | basic s hs => exact TopologicalSpace.GenerateOpen.basic _ ⟨s, hs, rfl⟩
    | univ =>
      rw [Set.preimage_univ]
      exact TopologicalSpace.GenerateOpen.univ
    | inter s₁ s₂ _ _ ih₁ ih₂ =>
      rw [Set.preimage_inter]
      exact TopologicalSpace.GenerateOpen.inter _ _ ih₁ ih₂
    | sUnion S _ ih =>
      have hpre : f ⁻¹' ⋃₀ S = ⋃₀ ((fun s ↦ f ⁻¹' s) '' S) := by
        ext x; simp
      rw [hpre]
      exact TopologicalSpace.GenerateOpen.sUnion _ fun v hv ↦ by
        rcases hv with ⟨s, hs, rfl⟩
        exact ih s hs
  · intro hu
    induction hu with
    | basic v hv =>
      rcases hv with ⟨s, hs, rfl⟩
      exact ⟨s, TopologicalSpace.GenerateOpen.basic s hs, rfl⟩
    | univ => exact ⟨Set.univ, TopologicalSpace.GenerateOpen.univ, Set.preimage_univ⟩
    | inter v₁ v₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨s₁, hs₁, rfl⟩
      rcases ih₂ with ⟨s₂, hs₂, rfl⟩
      exact ⟨s₁ ∩ s₂, TopologicalSpace.GenerateOpen.inter _ _ hs₁ hs₂, Set.preimage_inter⟩
    | sUnion V _ ih =>
      refine ⟨⋃₀ {s | TopologicalSpace.GenerateOpen b s ∧ f ⁻¹' s ∈ V},
        TopologicalSpace.GenerateOpen.sUnion _ fun s hs ↦ hs.1, ?_⟩
      ext x
      simp only [Set.mem_preimage, Set.mem_sUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨s, ⟨_, hsV⟩, hxs⟩
        exact ⟨f ⁻¹' s, hsV, hxs⟩
      · rintro ⟨v, hvV, hxv⟩
        obtain ⟨s, hs, rfl⟩ := ih v hvV
        exact ⟨s, ⟨hs, hvV⟩, hxv⟩

private instance instIsHaarMeasureHaarO (n : ℕ) : Measure.IsHaarMeasure (haarO n) :=
  Measure.isHaarMeasure_haarMeasure _

private instance instIsProbabilityMeasureHaarO (n : ℕ) : IsProbabilityMeasure (haarO n) :=
  ⟨by
    rw [haarO, ← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin n) ℝ)]
    exact Measure.haarMeasure_self⟩

private theorem haarO_preimage_mul_right (n : ℕ) (R : Matrix.orthogonalGroup (Fin n) ℝ)
    {s : Set (Matrix.orthogonalGroup (Fin n) ℝ)} (hs : MeasurableSet s) :
    haarO n ((· * R) ⁻¹' s) = haarO n s := by
  have hmul_meas : Measurable fun p :
      Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ ↦ p.1 * p.2 :=
    continuous_mul.measurable
  let G := Matrix.orthogonalGroup (Fin n) ℝ
  let μ : Measure G := haarO n
  haveI : Measure.IsMulLeftInvariant μ := inferInstanceAs (Measure.IsMulLeftInvariant (haarO n))
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (haarO n))
  have hml : ∀ g : G, Measurable fun x : G ↦ g * x := fun g ↦
    (continuous_const.mul continuous_id).measurable
  have hmr : ∀ g : G, Measurable fun x : G ↦ x * g := fun g ↦
    (continuous_id.mul continuous_const).measurable
  let ν : Measure G := μ.map Inv.inv
  have hμ_left : ∀ (g : G) (t : Set G), MeasurableSet t → μ ((g * ·) ⁻¹' t) = μ t := by
    intro g t ht
    have hmap : μ.map (g * ·) = μ := Measure.IsMulLeftInvariant.map_mul_left_eq_self g
    have h := congrArg (fun m : Measure G ↦ m t) hmap
    rwa [Measure.map_apply (hml g) ht] at h
  haveI : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hν_right : ∀ (g : G) (t : Set G), MeasurableSet t → ν ((· * g) ⁻¹' t) = ν t := by
    intro g t ht
    rw [Measure.map_apply continuous_inv.measurable (ht.preimage (hmr g)),
      Measure.map_apply continuous_inv.measurable ht]
    have hpre : Inv.inv ⁻¹' ((· * g) ⁻¹' t) = (g⁻¹ * ·) ⁻¹' (Inv.inv ⁻¹' t) := by
      ext x
      simp [Set.mem_preimage, mul_inv_rev]
    rw [hpre]
    exact hμ_left g⁻¹ (Inv.inv ⁻¹' t) (ht.preimage continuous_inv.measurable)
  have hμν : μ = ν := by
    ext t ht
    let f : G × G → ℝ≥0∞ := fun p ↦ t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 * p.2)
    have hf : Measurable f :=
      (measurable_const.indicator ht).comp hmul_meas
    calc μ t
        = ∫⁻ _y, μ t ∂ν := by rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ y, μ ((y * ·) ⁻¹' t) ∂ν :=
          lintegral_congr fun y ↦ (hμ_left y t ht).symm
      _ = ∫⁻ y, ∫⁻ x, f (y, x) ∂μ ∂ν := by
          refine lintegral_congr fun y ↦ ?_
          have hpre : ∀ x : G, f (y, x) = ((y * ·) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
            fun x ↦ by by_cases hx : y * x ∈ t <;> simp [f, hx]
          simp_rw [hpre]
          rw [lintegral_indicator (ht.preimage (hml y)), setLIntegral_const, one_mul]
      _ = ∫⁻ x, ∫⁻ y, f (y, x) ∂ν ∂μ := lintegral_lintegral_swap hf.aemeasurable
      _ = ∫⁻ x, ν ((· * x) ⁻¹' t) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          have hpre : ∀ y : G, f (y, x) = ((· * x) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) y :=
            fun y ↦ by by_cases hy : y * x ∈ t <;> simp [f, hy]
          simp_rw [hpre]
          rw [lintegral_indicator (ht.preimage (hmr x)), setLIntegral_const, one_mul]
      _ = ∫⁻ _x, ν t ∂μ := lintegral_congr fun x ↦ hν_right x t ht
      _ = ν t := by rw [lintegral_const, measure_univ, mul_one]
  change μ ((· * R) ⁻¹' s) = μ s
  rw [hμν]
  exact hν_right R s hs

private theorem volume_preserving_toLp (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (volume : Measure (Fin n → ℝ)) (volume : Measure (E n)) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm

private theorem toEuclideanLin_apply_coord {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (x : E b) (i : Fin a) :
    (Matrix.toEuclideanLin M x) i = ∑ l, M i l * x l := by
  change (WithLp.ofLp (Matrix.toLpLin 2 2 M x)) i = ∑ l, M i l * x l
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem rot_norm (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (y : E (j + 1)) :
    ‖rot Q y‖ = ‖y‖ :=
  (orthIso Q).norm_map y

private theorem rot_mul (Q R : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (y : E (j + 1)) :
    rot (Q * R) y = rot Q (rot R y) := by
  have h := Matrix.toLpLin_mul_same (p := 2) (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)
    (R : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)
  exact LinearMap.congr_fun h y

private theorem rot_sub (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (x y : E (j + 1)) :
    rot Q (x - y) = rot Q x - rot Q y :=
  map_sub _ _ _

private theorem rot_smul (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (a : ℝ) (y : E (j + 1)) :
    rot Q (a • y) = a • rot Q y :=
  map_smul _ _ _

private theorem tailE_sub (x y : E (j + 1)) : tailE (x - y) = tailE x - tailE y := by
  ext i; rfl

private theorem tailE_smul (a : ℝ) (y : E (j + 1)) : tailE (a • y) = a • tailE y := by
  ext i; rfl

private theorem continuous_sum_finset {α ι β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_rot :
    Continuous fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦ rot p.1 p.2 := by
  have h : (fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦ rot p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i ↦ ∑ l, (p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i l *
        p.2 l) := by
    funext p
    ext i
    exact toEuclideanLin_apply_coord _ _ _
  rw [h]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (j + 1) ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ continuous_sum_finset _ fun l _ ↦ Continuous.mul ?_ ?_
  · have hrow : Continuous fun Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦
        (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i :=
      (continuous_apply i).comp continuous_subtype_val
    have hentry : Continuous fun Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦
        (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i l :=
      (continuous_apply l).comp hrow
    exact hentry.comp continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin (j + 1) ↦ ℝ) l).comp continuous_snd

private theorem continuous_tailE : Continuous (tailE : E (j + 1) → E j) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin j ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (j + 1) ↦ ℝ) i.succ)

private theorem continuous_toEuclideanLin_prod :
    Continuous fun p : Mat k j × E k ↦ Matrix.toEuclideanLin p.1 p.2 := by
  have h : (fun p : Mat k j × E k ↦ Matrix.toEuclideanLin p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i ↦ ∑ l, p.1 i l * p.2 l) := by
    funext p
    ext i
    exact toEuclideanLin_apply_coord _ _ _
  rw [h]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin j ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ continuous_sum_finset _ fun l _ ↦ Continuous.mul ?_ ?_
  · have hrow : Continuous fun M : Mat k j ↦ M i := continuous_apply i
    have hentry : Continuous fun M : Mat k j ↦ M i l := (continuous_apply l).comp hrow
    exact hentry.comp continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) l).comp continuous_snd

/-- The linear projection map `T Q w (u, v) = tailE (rot Q v) - w u`. -/
private noncomputable def hypLin (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j)
    (z : Z k (j + 1)) : E j :=
  tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1

private theorem hypLin_sub (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j)
    (z z' : Z k (j + 1)) :
    hypLin Q w (z - z') = hypLin Q w z - hypLin Q w z' := by
  simp only [hypLin, Prod.fst_sub, Prod.snd_sub, rot_sub, tailE_sub, map_sub]
  abel

private theorem continuous_hypLin :
    Continuous fun p : (Matrix.orthogonalGroup (Fin (j + 1)) ℝ × Mat k j) × Z k (j + 1) ↦
      hypLin p.1.1 p.1.2 p.2 := by
  have h1 : Continuous fun p : (Matrix.orthogonalGroup (Fin (j + 1)) ℝ × Mat k j) × Z k (j + 1) ↦
      (p.1.1, p.2.2) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
  have h2 : Continuous fun p : (Matrix.orthogonalGroup (Fin (j + 1)) ℝ × Mat k j) × Z k (j + 1) ↦
      (p.1.2, p.2.1) :=
    (continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  exact (continuous_tailE.comp (continuous_rot.comp h1)).sub
    (continuous_toEuclideanLin_prod.comp h2)

private theorem measurable_E_apply {n : ℕ} (i : Fin n) : Measurable fun x : E n ↦ x i :=
  (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable

private theorem measurable_orth_entry (a b : Fin (j + 1)) :
    Measurable fun Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦
      (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b := by
  have hrow : Continuous fun Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦
      (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a :=
    (continuous_apply a).comp continuous_subtype_val
  have hentry : Continuous fun Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦
      (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b :=
    (continuous_apply b).comp hrow
  exact hentry.measurable

private theorem measurable_mat_entry (l : Fin j) (i : Fin k) :
    Measurable fun w : Mat k j ↦ w l i := by
  have hrow : Continuous fun w : Mat k j ↦ w l := continuous_apply l
  have hentry : Continuous fun w : Mat k j ↦ w l i := (continuous_apply i).comp hrow
  exact hentry.measurable

private theorem norm_sq_hypLin_eq (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j)
    (z : Z k (j + 1)) :
    ‖hypLin Q w z‖ ^ 2 =
      ∑ l : Fin j,
        ((∑ p : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) l.succ p * z.2 p) -
          ∑ i : Fin k, w l i * z.1 i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsub : (hypLin Q w z) l =
      (∑ p : Fin (j + 1), (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) l.succ p * z.2 p) -
        ∑ i : Fin k, w l i * z.1 i := by
    change (tailE (rot Q z.2)) l - (Matrix.toEuclideanLin w z.1) l = _
    rw [toEuclideanLin_apply_coord]
    congr 1
  rw [hsub, Real.norm_eq_abs, sq_abs]

private theorem norm_sq_hypLin_sub_eq (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j)
    (z z' : Z k (j + 1)) :
    ‖hypLin Q w (z - z')‖ ^ 2 =
      ∑ l : Fin j,
        ((∑ p : Fin (j + 1),
            (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) l.succ p * (z.2 p - z'.2 p)) -
          ∑ i : Fin k, w l i * (z.1 i - z'.1 i)) ^ 2 := by
  rw [norm_sq_hypLin_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1

private theorem norm_sq_sub_hypLin_eq (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j)
    (b : E j) (z : Z k (j + 1)) :
    ‖b - hypLin Q w z‖ ^ 2 =
      ∑ l : Fin j,
        (b l - ((∑ p : Fin (j + 1),
            (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) l.succ p * z.2 p) -
          ∑ i : Fin k, w l i * z.1 i)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsub : (b - hypLin Q w z) l =
      b l - ((∑ p : Fin (j + 1),
          (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) l.succ p * z.2 p) -
        ∑ i : Fin k, w l i * z.1 i) := by
    change b l - ((tailE (rot Q z.2)) l - (Matrix.toEuclideanLin w z.1) l) = _
    rw [toEuclideanLin_apply_coord]
    congr 2
  rw [hsub, Real.norm_eq_abs, sq_abs]

private theorem measurable_exp_sub_hypLin (c r : ℝ)
    (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j) :
    Measurable fun p : E j × Z k (j + 1) ↦
      Real.exp (-c * ‖p.1 - hypLin Q w p.2‖ ^ 2 / r ^ 2) := by
  have hnorm : (fun p : E j × Z k (j + 1) ↦ ‖p.1 - hypLin Q w p.2‖ ^ 2) =
      fun p ↦ ∑ l : Fin j,
        (p.1 l - ((∑ q : Fin (j + 1),
            (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) l.succ q * p.2.2 q) -
          ∑ i : Fin k, w l i * p.2.1 i)) ^ 2 := by
    funext p
    exact norm_sq_sub_hypLin_eq Q w p.1 p.2
  have hnorm_meas : Measurable fun p : E j × Z k (j + 1) ↦ ‖p.1 - hypLin Q w p.2‖ ^ 2 := by
    rw [hnorm]
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    refine (Measurable.sub ((measurable_E_apply l).comp measurable_fst)
      (Measurable.sub ?_ ?_)).pow_const 2
    · refine Finset.measurable_sum Finset.univ fun q _ ↦
        measurable_const.mul ((measurable_E_apply q).comp (measurable_snd.comp measurable_snd))
    · refine Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul ((measurable_E_apply i).comp (measurable_fst.comp measurable_snd))
  exact Real.continuous_exp.measurable.comp ((measurable_const.mul hnorm_meas).div_const _)

private theorem measurable_hypLin_exp (c r : ℝ) :
    Measurable fun p :
        ((Matrix.orthogonalGroup (Fin (j + 1)) ℝ × Mat k j) × Z k (j + 1)) × Z k (j + 1) ↦
      ENNReal.ofReal
        (Real.exp (-c * ‖hypLin p.1.1.1 p.1.1.2 (p.1.2 - p.2)‖ ^ 2 / (2 * r ^ 2))) := by
  have hnorm : (fun p :
      ((Matrix.orthogonalGroup (Fin (j + 1)) ℝ × Mat k j) × Z k (j + 1)) × Z k (j + 1) ↦
      ‖hypLin p.1.1.1 p.1.1.2 (p.1.2 - p.2)‖ ^ 2) =
      fun p ↦ ∑ l : Fin j,
        ((∑ q : Fin (j + 1),
            (p.1.1.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) l.succ q *
              (p.1.2.2 q - p.2.2 q)) -
          ∑ i : Fin k, p.1.1.2 l i * (p.1.2.1 i - p.2.1 i)) ^ 2 := by
    funext p
    exact norm_sq_hypLin_sub_eq p.1.1.1 p.1.1.2 p.1.2 p.2
  have hnorm_meas : Measurable fun p :
      ((Matrix.orthogonalGroup (Fin (j + 1)) ℝ × Mat k j) × Z k (j + 1)) × Z k (j + 1) ↦
      ‖hypLin p.1.1.1 p.1.1.2 (p.1.2 - p.2)‖ ^ 2 := by
    rw [hnorm]
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    refine (Measurable.sub ?_ ?_).pow_const 2
    · refine Finset.measurable_sum Finset.univ fun q _ ↦ Measurable.mul ?_ ?_
      · exact (measurable_orth_entry l.succ q).comp
          (measurable_fst.comp (measurable_fst.comp measurable_fst))
      · exact ((measurable_E_apply q).comp
            (measurable_snd.comp (measurable_snd.comp measurable_fst))).sub
          ((measurable_E_apply q).comp (measurable_snd.comp measurable_snd))
    · refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.mul ?_ ?_
      · exact (measurable_mat_entry l i).comp
          (measurable_snd.comp (measurable_fst.comp measurable_fst))
      · exact ((measurable_E_apply i).comp
            (measurable_fst.comp (measurable_snd.comp measurable_fst))).sub
          ((measurable_E_apply i).comp (measurable_fst.comp measurable_snd))
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp ((measurable_const.mul hnorm_meas).div_const _))

private theorem continuous_hypLin_fixed (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j) :
    Continuous (hypLin Q w) := by
  have h1 : Continuous fun z : Z k (j + 1) ↦ (Q, z.2) :=
    continuous_const.prodMk continuous_snd
  have h2 : Continuous fun z : Z k (j + 1) ↦ (w, z.1) :=
    continuous_const.prodMk continuous_fst
  exact (continuous_tailE.comp (continuous_rot.comp h1)).sub
    (continuous_toEuclideanLin_prod.comp h2)

/-! ### Product lintegrals and Euclidean Gaussian integrals -/

private theorem lintegral_pi_prod {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] :
    ∀ {n : ℕ} (s : Set α), MeasurableSet s → ∀ (f : Fin n → α → ℝ≥0∞),
      (∀ l, Measurable (f l)) →
      ∫⁻ x in Set.univ.pi (fun _ : Fin n ↦ s), ∏ l : Fin n, f l (x l)
        ∂(Measure.pi fun _ : Fin n ↦ μ) =
        ∏ l : Fin n, ∫⁻ a in s, f l a ∂μ
  | 0, s, _, f, _ => by
    have huniv : Set.univ.pi (fun _ : Fin 0 ↦ s) = Set.univ := by ext x; simp
    rw [huniv, Measure.restrict_univ]
    simp [Measure.pi_univ]
  | n + 1, s, hs, f, hf => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    have hS : MeasurableSet (Set.univ.pi (fun _ : Fin (n + 1) ↦ s)) :=
      MeasurableSet.univ_pi fun _ ↦ hs
    have hSn : MeasurableSet (Set.univ.pi (fun _ : Fin n ↦ s)) :=
      MeasurableSet.univ_pi fun _ ↦ hs
    rw [← lintegral_indicator hS, ← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hfun : ∀ p : α × (Fin n → α),
        (Set.univ.pi (fun _ : Fin (n + 1) ↦ s)).indicator
          (fun x ↦ ∏ l : Fin (n + 1), f l (x l)) (e.symm p) =
          s.indicator (f 0) p.1 *
            (Set.univ.pi (fun _ : Fin n ↦ s)).indicator
              (fun g ↦ ∏ l : Fin n, f l.succ (g l)) p.2 := by
      rintro ⟨a, g⟩
      have h0 : e.symm (a, g) 0 = a := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hsucc : ∀ l : Fin n, e.symm (a, g) l.succ = g l := fun l ↦ by
        rw [← Fin.succAbove_zero]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) 0 a g l
      have hmem : e.symm (a, g) ∈ Set.univ.pi (fun _ : Fin (n + 1) ↦ s) ↔
          a ∈ s ∧ g ∈ Set.univ.pi (fun _ : Fin n ↦ s) := by
        simp only [Set.mem_univ_pi]
        constructor
        · intro h
          exact ⟨h0 ▸ h 0, fun l ↦ hsucc l ▸ h l.succ⟩
        · rintro ⟨ha, hg⟩ i
          refine Fin.cases ?_ ?_ i
          · simpa [h0] using ha
          · intro l; simpa [hsucc l] using hg l
      by_cases ha : a ∈ s <;> by_cases hg : g ∈ Set.univ.pi (fun _ : Fin n ↦ s)
      · have hmem' : e.symm (a, g) ∈ Set.univ.pi (fun _ : Fin (n + 1) ↦ s) := hmem.mpr ⟨ha, hg⟩
        simp [Set.indicator_of_mem, hmem', ha, hg, Fin.prod_univ_succ, h0, hsucc]
      · have hmem' : e.symm (a, g) ∉ Set.univ.pi (fun _ : Fin (n + 1) ↦ s) := by
          rw [hmem]; exact fun h ↦ hg h.2
        simp [Set.indicator_of_notMem, hmem', hg]
      · have hmem' : e.symm (a, g) ∉ Set.univ.pi (fun _ : Fin (n + 1) ↦ s) := by
          rw [hmem]; exact fun h ↦ ha h.1
        simp [Set.indicator_of_notMem, hmem', ha]
      · have hmem' : e.symm (a, g) ∉ Set.univ.pi (fun _ : Fin (n + 1) ↦ s) := by
          rw [hmem]; exact fun h ↦ ha h.1
        simp [Set.indicator_of_notMem, hmem', ha]
    rw [lintegral_congr hfun]
    have hm1 : Measurable (s.indicator (f 0)) := (hf 0).indicator hs
    have hm2 : Measurable ((Set.univ.pi (fun _ : Fin n ↦ s)).indicator
        (fun g ↦ ∏ l : Fin n, f l.succ (g l))) :=
      (Finset.measurable_prod _ fun l _ ↦ (hf l.succ).comp (measurable_pi_apply l)).indicator hSn
    have hm12 : Measurable fun p : α × (Fin n → α) ↦
        s.indicator (f 0) p.1 *
          (Set.univ.pi (fun _ : Fin n ↦ s)).indicator
            (fun g ↦ ∏ l : Fin n, f l.succ (g l)) p.2 :=
      (hm1.comp measurable_fst).mul (hm2.comp measurable_snd)
    rw [lintegral_prod _ hm12.aemeasurable]
    simp_rw [lintegral_const_mul _ hm2]
    rw [lintegral_mul_const _ hm1, lintegral_indicator hs, lintegral_indicator hSn,
      lintegral_pi_prod μ s hs (fun l ↦ f l.succ) (fun l ↦ hf l.succ)]
    exact (Fin.prod_univ_succ (f := fun l ↦ ∫⁻ a in s, f l a ∂μ)).symm

private theorem lintegral_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-a * x ^ 2)) ∂volume =
      ENNReal.ofReal √(Real.pi / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ha)
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le), integral_gaussian]

private theorem lintegral_exp_neg_mul_sq_E {n : ℕ} {a : ℝ} (ha : 0 < a) (μ₀ : E n) :
    ∫⁻ b : E n, ENNReal.ofReal (Real.exp (-a * ‖b - μ₀‖ ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.pi / a) ^ ((n : ℝ) / 2)) := by
  rw [lintegral_sub_right_eq_self (fun b : E n ↦ ENNReal.ofReal (Real.exp (-a * ‖b‖ ^ 2))) μ₀]
  have he := volume_preserving_toLp n
  rw [← he.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hfun : ∀ x : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (-a * ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x‖ ^ 2)) =
        ∏ l : Fin n, ENNReal.ofReal (Real.exp (-a * (x l) ^ 2)) := fun x ↦ by
    have hnorm : ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) x‖ ^ 2 = ∑ l : Fin n, (x l) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change ‖x l‖ ^ 2 = (x l) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun l _ ↦ (Real.exp_pos _).le]
  simp_rw [hfun]
  have hpi := lintegral_pi_prod (volume : Measure ℝ) Set.univ MeasurableSet.univ
    (fun (_ : Fin n) t ↦ ENNReal.ofReal (Real.exp (-a * t ^ 2)))
    (fun _ ↦ ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2))))
  have huniv : Set.univ.pi (fun _ : Fin n ↦ (Set.univ : Set ℝ)) = Set.univ := by ext x; simp
  rw [huniv, Measure.restrict_univ] at hpi
  change ∫⁻ x : Fin n → ℝ, ∏ l : Fin n, ENNReal.ofReal (Real.exp (-a * (x l) ^ 2))
    ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) = _
  rw [hpi]
  simp_rw [Measure.restrict_univ, lintegral_exp_neg_mul_sq ha, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2
  ring

/-! ### Step 1: Squaring and integrating `hypDensity` over `b` -/

private theorem parallelogram_norm_sq {n : ℕ} (b x y : E n) :
    ‖b - x‖ ^ 2 + ‖b - y‖ ^ 2 =
      2 * ‖b - (2⁻¹ : ℝ) • (x + y)‖ ^ 2 + ‖x - y‖ ^ 2 / 2 := by
  set μ₀ : E n := (2⁻¹ : ℝ) • (x + y)
  set δ : E n := (2⁻¹ : ℝ) • (x - y)
  have h1 : b - x = (b - μ₀) - δ := by
    ext i; simp [μ₀, δ]; ring
  have h2 : b - y = (b - μ₀) + δ := by
    ext i; simp [μ₀, δ]; ring
  rw [h1, h2, norm_sub_sq_real, norm_add_sq_real]
  have hδ : ‖δ‖ ^ 2 = ‖x - y‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹), mul_pow]
    ring
  linarith

private theorem lintegral_exp_pair_E {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (x y : E j) :
    ∫⁻ b : E j, ENNReal.ofReal (Real.exp (-c * ‖b - x‖ ^ 2 / r ^ 2)) *
        ENNReal.ofReal (Real.exp (-c * ‖b - y‖ ^ 2 / r ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.pi / (2 * c / r ^ 2)) ^ ((j : ℝ) / 2)) *
        ENNReal.ofReal (Real.exp (-c * ‖x - y‖ ^ 2 / (2 * r ^ 2))) := by
  have hprod : ∀ b : E j,
      ENNReal.ofReal (Real.exp (-c * ‖b - x‖ ^ 2 / r ^ 2)) *
        ENNReal.ofReal (Real.exp (-c * ‖b - y‖ ^ 2 / r ^ 2)) =
        ENNReal.ofReal (Real.exp (-(2 * c / r ^ 2) * ‖b - (2⁻¹ : ℝ) • (x + y)‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-c * ‖x - y‖ ^ 2 / (2 * r ^ 2))) := fun b ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    have hpar := parallelogram_norm_sq b x y
    have hsum : -c * ‖b - x‖ ^ 2 / r ^ 2 + -c * ‖b - y‖ ^ 2 / r ^ 2 =
        -c * (‖b - x‖ ^ 2 + ‖b - y‖ ^ 2) / r ^ 2 := by ring
    rw [hsum, hpar]
    field_simp [hr.ne'] <;> ring
  simp_rw [hprod]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_exp_neg_mul_sq_E (by positivity : 0 < 2 * c / r ^ 2)]

private theorem lintegral_sq_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ρ : Measure β) [SigmaFinite μ] [SigmaFinite ρ]
    {F : α → β → ℝ≥0∞} (hF : Measurable fun p : α × β ↦ F p.1 p.2) :
    ∫⁻ b, (∫⁻ z, F b z ∂ρ) * (∫⁻ z', F b z' ∂ρ) ∂μ =
      ∫⁻ z, ∫⁻ z', ∫⁻ b, F b z * F b z' ∂μ ∂ρ ∂ρ := by
  have hFb : ∀ b : α, Measurable (F b) := fun b ↦
    hF.comp (measurable_const.prodMk measurable_id)
  have hInt : Measurable fun b : α ↦ ∫⁻ z', F b z' ∂ρ := hF.lintegral_prod_right'
  have hprod : AEMeasurable (Function.uncurry fun b z ↦ F b z * ∫⁻ z', F b z' ∂ρ) (μ.prod ρ) :=
    (hF.mul (hInt.comp measurable_fst)).aemeasurable
  calc ∫⁻ b, (∫⁻ z, F b z ∂ρ) * (∫⁻ z', F b z' ∂ρ) ∂μ
      = ∫⁻ b, ∫⁻ z, F b z * (∫⁻ z', F b z' ∂ρ) ∂ρ ∂μ :=
        lintegral_congr fun b ↦ (lintegral_mul_const _ (hFb b)).symm
    _ = ∫⁻ z, ∫⁻ b, F b z * (∫⁻ z', F b z' ∂ρ) ∂μ ∂ρ :=
        lintegral_lintegral_swap hprod
    _ = ∫⁻ z, ∫⁻ b, ∫⁻ z', F b z * F b z' ∂ρ ∂μ ∂ρ :=
        lintegral_congr fun z ↦ lintegral_congr fun b ↦ (lintegral_const_mul _ (hFb b)).symm
    _ = ∫⁻ z, ∫⁻ z', ∫⁻ b, F b z * F b z' ∂μ ∂ρ ∂ρ := by
        refine lintegral_congr fun z ↦ ?_
        have hm : AEMeasurable (Function.uncurry fun b z' ↦ F b z * F b z') (μ.prod ρ) :=
          ((hF.comp (measurable_fst.prodMk measurable_const)).mul hF).aemeasurable
        exact lintegral_lintegral_swap hm

private theorem hypDensity_const_mul (j : ℕ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (r ^ j)⁻¹ ^ 2 * (Real.pi / (2 * c / r ^ 2)) ^ ((j : ℝ) / 2) =
      (Real.pi / (2 * c)) ^ ((j : ℝ) / 2) * (r ^ j)⁻¹ := by
  have hdiv : Real.pi / (2 * c / r ^ 2) = (Real.pi / (2 * c)) * r ^ 2 := by
    field_simp [hc.ne', hr.ne']
  rw [hdiv, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  have hexp : ((2 : ℕ) : ℝ) * ((j : ℝ) / 2) = (j : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]
  have hrj : r ^ j ≠ 0 := pow_ne_zero j hr.ne'
  field_simp [hrj] <;> ring

private theorem measurable_exp_sub_hypLin_fixed (c r : ℝ)
    (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j) (b : E j) :
    Measurable fun z : Z k (j + 1) ↦
      Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2) := by
  have hnorm : (fun z : Z k (j + 1) ↦ ‖b - hypLin Q w z‖ ^ 2) =
      fun z ↦ ∑ l : Fin j,
        (b l - ((∑ q : Fin (j + 1),
            (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) l.succ q * z.2 q) -
          ∑ i : Fin k, w l i * z.1 i)) ^ 2 := by
    funext z
    exact norm_sq_sub_hypLin_eq Q w b z
  have hnorm_meas : Measurable fun z : Z k (j + 1) ↦ ‖b - hypLin Q w z‖ ^ 2 := by
    rw [hnorm]
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    refine (Measurable.sub measurable_const (Measurable.sub ?_ ?_)).pow_const 2
    · refine Finset.measurable_sum Finset.univ fun q _ ↦
        measurable_const.mul ((measurable_E_apply q).comp measurable_snd)
    · refine Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul ((measurable_E_apply i).comp measurable_fst)
  exact Real.continuous_exp.measurable.comp ((measurable_const.mul hnorm_meas).div_const _)

private theorem ofReal_hypDensity_sq_eq {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (b : E j) :
    ENNReal.ofReal (hypDensity c r Q w ρ b ^ 2) =
      ENNReal.ofReal ((r ^ j)⁻¹ ^ 2) *
        ((∫⁻ z, ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2)) ∂ρ) *
          (∫⁻ z', ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z'‖ ^ 2 / r ^ 2)) ∂ρ)) := by
  have hgb_meas : Measurable fun z : Z k (j + 1) ↦
      Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2) :=
    measurable_exp_sub_hypLin_fixed c r Q w b
  have hg_int : Integrable (fun z : Z k (j + 1) ↦
      Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2)) ρ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      hgb_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_div]
    exact neg_nonpos.mpr (by positivity)
  have hint_nn : 0 ≤ ∫ z, Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2) ∂ρ :=
    integral_nonneg fun z ↦ (Real.exp_pos _).le
  have hrpow : r ^ (-(j : ℝ)) = (r ^ j)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  have hhd : hypDensity c r Q w ρ b =
      (r ^ j)⁻¹ * ∫ z, Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2) ∂ρ := by
    simp only [hypDensity, hypLin, hrpow]
  rw [hhd, mul_pow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hint_nn,
    ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun z ↦ (Real.exp_pos _).le)]
  congr 1
  rw [sq]

private theorem lintegral_hypDensity_sq {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] :
    ∫⁻ b : E j, ENNReal.ofReal (hypDensity c r Q w ρ b ^ 2) ∂volume =
      ENNReal.ofReal ((Real.pi / (2 * c)) ^ ((j : ℝ) / 2) * (r ^ j)⁻¹) *
        ∫⁻ z, ∫⁻ z',
          ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w (z - z')‖ ^ 2 / (2 * r ^ 2))) ∂ρ ∂ρ := by
  have hF_meas : Measurable fun p : E j × Z k (j + 1) ↦
      ENNReal.ofReal (Real.exp (-c * ‖p.1 - hypLin Q w p.2‖ ^ 2 / r ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp_sub_hypLin c r Q w)
  have hinner : ∀ z z' : Z k (j + 1),
      ∫⁻ b : E j,
        ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2)) *
          ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z'‖ ^ 2 / r ^ 2)) ∂volume =
        ENNReal.ofReal ((Real.pi / (2 * c / r ^ 2)) ^ ((j : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w (z - z')‖ ^ 2 / (2 * r ^ 2))) :=
    fun z z' ↦ by
      rw [hypLin_sub]
      exact lintegral_exp_pair_E hc hr (hypLin Q w z) (hypLin Q w z')
  have hinner2 :
      ∫⁻ z, ∫⁻ z', ∫⁻ b : E j,
          ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2)) *
            ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z'‖ ^ 2 / r ^ 2))
          ∂volume ∂ρ ∂ρ =
        ENNReal.ofReal ((Real.pi / (2 * c / r ^ 2)) ^ ((j : ℝ) / 2)) *
          ∫⁻ z, ∫⁻ z',
            ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w (z - z')‖ ^ 2 / (2 * r ^ 2))) ∂ρ ∂ρ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun z' ↦ hinner z z'
  calc ∫⁻ b : E j, ENNReal.ofReal (hypDensity c r Q w ρ b ^ 2) ∂volume
      = ∫⁻ b : E j, ENNReal.ofReal ((r ^ j)⁻¹ ^ 2) *
          ((∫⁻ z, ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2)) ∂ρ) *
            (∫⁻ z', ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z'‖ ^ 2 / r ^ 2)) ∂ρ))
          ∂volume :=
        lintegral_congr (ofReal_hypDensity_sq_eq hc hr Q w ρ)
    _ = ENNReal.ofReal ((r ^ j)⁻¹ ^ 2) *
          ∫⁻ b : E j,
            (∫⁻ z, ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2)) ∂ρ) *
              (∫⁻ z', ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z'‖ ^ 2 / r ^ 2)) ∂ρ)
            ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((r ^ j)⁻¹ ^ 2) *
          ∫⁻ z, ∫⁻ z', ∫⁻ b : E j,
            ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2)) *
              ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z'‖ ^ 2 / r ^ 2))
            ∂volume ∂ρ ∂ρ := by
        congr 1
        exact lintegral_sq_lintegral (volume : Measure (E j)) ρ
          (F := fun b z ↦ ENNReal.ofReal (Real.exp (-c * ‖b - hypLin Q w z‖ ^ 2 / r ^ 2)))
          hF_meas
    _ = ENNReal.ofReal ((r ^ j)⁻¹ ^ 2) *
          (ENNReal.ofReal ((Real.pi / (2 * c / r ^ 2)) ^ ((j : ℝ) / 2)) *
            ∫⁻ z, ∫⁻ z',
              ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w (z - z')‖ ^ 2 / (2 * r ^ 2)))
              ∂ρ ∂ρ) := by
        rw [hinner2]
    _ = ENNReal.ofReal ((Real.pi / (2 * c)) ^ ((j : ℝ) / 2) * (r ^ j)⁻¹) *
          ∫⁻ z, ∫⁻ z',
            ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w (z - z')‖ ^ 2 / (2 * r ^ 2)))
            ∂ρ ∂ρ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hypDensity_const_mul j hc hr]

/-! ### Step 2a: Orthogonal transitivity, volume preservation, and `haar_cap` -/

private theorem exists_rot_eq_of_norm_eq (u v : E (j + 1)) (h : ‖u‖ = ‖v‖) :
    ∃ R : Matrix.orthogonalGroup (Fin (j + 1)) ℝ, rot R u = v := by
  by_cases huv : u = v
  · refine ⟨1, ?_⟩
    subst huv
    change Matrix.toEuclideanLin (1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) u = u
    rw [Matrix.toLpLin_one]
    rfl
  · set a : E (j + 1) := u - v
    have ha_ne : a ≠ 0 := sub_ne_zero.mpr huv
    have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_ne)
    have ha_sq_ne : ‖a‖ ^ 2 ≠ 0 := ha_sq_pos.ne'
    have ha_sum : ∑ l : Fin (j + 1), (a l) ^ 2 = ‖a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    set c : ℝ := 2 / ‖a‖ ^ 2
    let M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
      Matrix.of fun i l ↦ (if i = l then (1 : ℝ) else 0) - c * a i * a l
    have hM_symm : M.conjTranspose = M := by
      ext i l
      simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply]
      by_cases hil : i = l
      · subst hil; simp
      · have hli : l ≠ i := Ne.symm hil
        simp [hil, hli]; ring
    have hM_sq : M * M = 1 := by
      ext i l
      simp only [Matrix.mul_apply, Matrix.one_apply, M, Matrix.of_apply]
      have hterm : ∀ m : Fin (j + 1),
          ((if i = m then (1 : ℝ) else 0) - c * a i * a m) *
            ((if m = l then (1 : ℝ) else 0) - c * a m * a l) =
            (if i = m then (if m = l then (1 : ℝ) else 0) else 0) -
              (if i = m then c * a m * a l else 0) -
              (if m = l then c * a i * a m else 0) +
              (c ^ 2 * a i * a l) * (a m) ^ 2 := fun m ↦ by
        split_ifs <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ha_sum]
      have hc2 : c ^ 2 * a i * a l * ‖a‖ ^ 2 = 2 * (c * a i * a l) := by
        simp only [c]; field_simp [ha_sq_ne]
      linarith
    have hM_mem : M ∈ Matrix.orthogonalGroup (Fin (j + 1)) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hM_symm, hM_sq]
    refine ⟨⟨M, hM_mem⟩, ?_⟩
    have hau : ∑ l : Fin (j + 1), a l * u l = ‖a‖ ^ 2 / 2 := by
      have hu_sum : ∑ l : Fin (j + 1), (u l) ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have hv_sum : ∑ l : Fin (j + 1), (v l) ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have hdiff : ∑ l : Fin (j + 1), (a l) ^ 2 =
          ∑ l : Fin (j + 1), ((u l) ^ 2 - 2 * (u l * v l) + (v l) ^ 2) :=
        Finset.sum_congr rfl fun l _ ↦ by simp only [a]; change (u l - v l) ^ 2 = _; ring
      have h2au : 2 * ∑ l : Fin (j + 1), a l * u l =
          2 * ∑ l : Fin (j + 1), (u l) ^ 2 - 2 * ∑ l : Fin (j + 1), (u l * v l) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [a]; change 2 * ((u l - v l) * u l) = _; ring
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ha_sum, hu_sum, hv_sum, h] at hdiff
      rw [hu_sum, h] at h2au
      linarith
    ext i
    rw [rot, toEuclideanLin_apply_coord]
    dsimp only
    simp only [M, Matrix.of_apply]
    have hterm : ∀ l : Fin (j + 1),
        ((if i = l then (1 : ℝ) else 0) - c * a i * a l) * u l =
          (if i = l then u l else 0) - (c * a i) * (a l * u l) := fun l ↦ by
      split_ifs <;> ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum, hau]
    have hca : c * a i * (‖a‖ ^ 2 / 2) = a i := by
      simp only [c]; field_simp [ha_sq_ne]
    rw [hca]
    change u i - (u i - v i) = v i
    ring

private theorem measurePreserving_orthIso (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) :
    MeasurePreserving (orthIso Q) volume volume := by
  refine ⟨(orthIso Q).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (orthIso Q).continuous.measurable hs]
  let b := (EuclideanSpace.basisFun (Fin (j + 1)) ℝ).toBasis
  let L : E (j + 1) →ₗ[ℝ] E (j + 1) := Matrix.toEuclideanLin (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)
  have hL_eq : L = Matrix.toLin b b (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) := by
    refine b.ext fun l ↦ ?_
    ext i
    rw [Matrix.toLin_self]
    simp only [L, toEuclideanLin_apply_coord, b, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    simp [Pi.single_apply]
  have hdet_eq : L.det = (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).det := by
    rw [hL_eq, LinearMap.det_toLin]
  have hdet_sq : L.det * L.det = 1 := by
    rw [hdet_eq]
    have hQ : (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
        (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).transpose = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp Q.2
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    calc (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).det *
          (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).det
        = (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).det *
            (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).transpose.det := by rw [Matrix.det_transpose]
      _ = ((Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
            (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).transpose).det := by rw [Matrix.det_mul]
      _ = 1 := by rw [hQ, Matrix.det_one]
  have hdet_abs : |L.det| = 1 := by
    have : L.det ^ 2 = 1 := by simpa [sq] using hdet_sq
    rcases sq_eq_one_iff.mp this with h1 | h1 <;> simp [h1]
  have hdet_ne : L.det ≠ 0 := fun h ↦ by simp [h] at hdet_abs
  have hpre := Measure.addHaar_preimage_linearMap (volume : Measure (E (j + 1))) hdet_ne s
  change volume (L ⁻¹' s) = volume s
  simpa [hdet_abs] using hpre

private theorem pow_le_mul_exp (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ j ≤ ((j : ℝ) + 1) ^ j * Real.exp x := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have ha : x / ((j : ℝ) + 1) ≤ Real.exp (x / ((j : ℝ) + 1)) := by
    linarith [Real.add_one_le_exp (x / ((j : ℝ) + 1))]
  have hpow : (x / ((j : ℝ) + 1)) ^ j ≤ Real.exp ((j : ℝ) * (x / ((j : ℝ) + 1))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) ha j
  have hle : (j : ℝ) * (x / ((j : ℝ) + 1)) ≤ x := by
    rw [← mul_div_assoc, div_le_iff₀ hj1]
    nlinarith
  have h1 : (x / ((j : ℝ) + 1)) ^ j ≤ Real.exp x :=
    le_trans hpow (Real.exp_le_exp.mpr hle)
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < ((j : ℝ) + 1) ^ j)] at h1
  linarith

/-- Cap estimate for the Haar measure on the orthogonal group: for a unit vector `e`, the measure of
rotations whose image has tail norm at most `t` is bounded by `C * t^j`. -/
theorem haar_cap (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (e : E (j + 1)), ‖e‖ = 1 → ∀ t : ℝ,
    haarO (j + 1) {Q | ‖tailE (rot Q e)‖ ≤ t} ≤ ENNReal.ofReal (C * t ^ j) := by
  let Zval : ℝ := (2 * Real.pi) ^ (((j + 1 : ℕ) : ℝ) / 2)
  have hZpos : 0 < Zval := by positivity
  let M₀ : ℝ := (1 + (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ j) * (2 * √Real.pi)
  have hM₀pos : 0 < M₀ := by positivity
  let C : ℝ := max ((2 : ℝ) ^ j) ((4 : ℝ) ^ j * M₀ / Zval)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hCpos, fun e he t ↦ ?_⟩
  by_cases ht0 : t < 0
  · have hemp : {Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ | ‖tailE (rot Q e)‖ ≤ t} = ∅ := by
      ext Q; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht0 (norm_nonneg _)
    rw [hemp, measure_empty]
    exact zero_le
  push_neg at ht0
  by_cases ht_half : (1 / 2 : ℝ) ≤ t
  · calc haarO (j + 1) {Q | ‖tailE (rot Q e)‖ ≤ t}
        ≤ haarO (j + 1) Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal 1 := by simp [measure_univ]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ j * t ^ j) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_pow]
        exact one_le_pow₀ (by linarith)
      _ ≤ ENNReal.ofReal (C * t ^ j) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0 j)
  push_neg at ht_half
  let S : E (j + 1) → Set (Matrix.orthogonalGroup (Fin (j + 1)) ℝ) :=
    fun v ↦ {Q | ‖tailE (rot Q v)‖ ≤ t * ‖v‖}
  have hSe : {Q | ‖tailE (rot Q e)‖ ≤ t} = S e := by
    ext Q; simp [S, he]
  rw [hSe]
  have hS_meas : ∀ v : E (j + 1), MeasurableSet (S v) := fun v ↦ by
    have hpair : Continuous fun Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦ (Q, v) :=
      continuous_id.prodMk continuous_const
    exact (isClosed_le (continuous_norm.comp (continuous_tailE.comp (continuous_rot.comp hpair)))
      continuous_const).measurableSet
  have hjoint_meas : MeasurableSet
      {p : E (j + 1) × Matrix.orthogonalGroup (Fin (j + 1)) ℝ |
        ‖tailE (rot p.2 p.1)‖ ≤ t * ‖p.1‖} :=
    (isClosed_le
      (continuous_norm.comp (continuous_tailE.comp
        (continuous_rot.comp (continuous_snd.prodMk continuous_fst))))
      (continuous_const.mul (continuous_norm.comp continuous_fst))).measurableSet
  have hinv : ∀ g : E (j + 1), g ≠ 0 → haarO (j + 1) (S g) = haarO (j + 1) (S e) := fun g hg ↦ by
    have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    set u : E (j + 1) := ‖g‖ • e
    have hun : ‖u‖ = ‖g‖ := by
      simp [u, norm_smul, he, abs_of_pos hgn]
    have hSu : S u = S e := by
      ext Q
      simp only [S, Set.mem_setOf_eq, u, rot_smul, tailE_smul, norm_smul,
        Real.norm_of_nonneg hgn.le, hun, he, mul_one]
      constructor
      · intro h; exact le_of_mul_le_mul_left (by linarith) hgn
      · intro h; nlinarith
    obtain ⟨R, hR⟩ := exists_rot_eq_of_norm_eq u g hun
    have hpre : S g = (· * R) ⁻¹' (S u) := by
      ext Q
      simp only [S, Set.mem_preimage, Set.mem_setOf_eq, ← hR, ← rot_mul, hun]
    rw [hpre, haarO_preimage_mul_right (j + 1) R (hS_meas u), hSu]
  have hZ_eq : ∫⁻ g : E (j + 1), ENNReal.ofReal (Real.exp (-‖g‖ ^ 2 / 2)) ∂volume =
      ENNReal.ofReal Zval := by
    have h := lintegral_exp_neg_mul_sq_E (n := j + 1) (a := 1 / 2) (by norm_num) 0
    have h2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [h2] at h
    convert h using 1
    refine lintegral_congr fun g ↦ ?_
    congr 2; simp; ring
  have hzero : (volume : Measure (E (j + 1))) ({0} : Set (E (j + 1))) = 0 :=
    measure_singleton 0
  have hae : ∀ᵐ g : E (j + 1) ∂volume, haarO (j + 1) (S g) = haarO (j + 1) (S e) := by
    rw [ae_iff]
    refine measure_mono_null (fun g hg ↦ ?_) hzero
    by_contra hne
    exact hg (hinv g hne)
  let jointSet : Set (E (j + 1) × Matrix.orthogonalGroup (Fin (j + 1)) ℝ) :=
    {p | ‖tailE (rot p.2 p.1)‖ ≤ t * ‖p.1‖}
  let G : E (j + 1) × Matrix.orthogonalGroup (Fin (j + 1)) ℝ → ℝ≥0∞ :=
    jointSet.indicator fun p ↦ ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2))
  have hG_meas : Measurable G :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (((continuous_norm.comp continuous_fst).pow 2).neg.div_const 2).measurable)).indicator
      hjoint_meas
  have hLHS : ENNReal.ofReal Zval * haarO (j + 1) (S e) =
      ∫⁻ g : E (j + 1), ∫⁻ Q, G (g, Q) ∂haarO (j + 1) ∂volume := by
    rw [← hZ_eq, ← lintegral_mul_const' _ _ (measure_ne_top (haarO (j + 1)) (S e))]
    refine lintegral_congr_ae (hae.mono fun g hg ↦ ?_)
    rw [← hg]
    have hslice : ∀ Q, G (g, Q) =
        (S g).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-‖g‖ ^ 2 / 2))) Q := fun Q ↦ by
      by_cases hQ : ‖tailE (rot Q g)‖ ≤ t * ‖g‖
      · have h1 : (g, Q) ∈ jointSet := hQ
        have h2 : Q ∈ S g := hQ
        simp only [G, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : (g, Q) ∉ jointSet := hQ
        have h2 : Q ∉ S g := hQ
        simp only [G, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    simp_rw [hslice]
    rw [lintegral_indicator (hS_meas g), setLIntegral_const]
  have hswap : ∫⁻ g : E (j + 1), ∫⁻ Q, G (g, Q) ∂haarO (j + 1) ∂volume =
      ∫⁻ Q, ∫⁻ g : E (j + 1), G (g, Q) ∂volume ∂haarO (j + 1) :=
    lintegral_lintegral_swap hG_meas.aemeasurable
  let cone : Set (E (j + 1)) := {y | ‖tailE y‖ ≤ t * ‖y‖}
  have hcone_meas : MeasurableSet cone :=
    (isClosed_le (continuous_norm.comp continuous_tailE)
      (continuous_const.mul continuous_norm)).measurableSet
  have hrot_const : ∀ Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ,
      ∫⁻ g : E (j + 1), G (g, Q) ∂volume =
        ∫⁻ y : E (j + 1), cone.indicator (fun y ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2))) y
          ∂volume := fun Q ↦ by
    have hmp := measurePreserving_orthIso Q
    have hemb : MeasurableEmbedding (orthIso Q) :=
      (orthIso Q).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    symm
    rw [← hmp.lintegral_comp_emb hemb]
    refine lintegral_congr fun g ↦ ?_
    have hQeq : orthIso Q g = rot Q g := rfl
    have hnorm : ‖rot Q g‖ = ‖g‖ := rot_norm Q g
    by_cases hmem : ‖tailE (rot Q g)‖ ≤ t * ‖g‖
    · have h1 : orthIso Q g ∈ cone := by simpa [cone, hQeq, hnorm] using hmem
      have h2 : (g, Q) ∈ jointSet := hmem
      dsimp only [G]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hQeq, hnorm]
    · have h1 : orthIso Q g ∉ cone := by simpa [cone, hQeq, hnorm] using hmem
      have h2 : (g, Q) ∉ jointSet := hmem
      dsimp only [G]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hcone_eq : ENNReal.ofReal Zval * haarO (j + 1) (S e) =
      ∫⁻ y : E (j + 1), cone.indicator (fun y ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2))) y
        ∂volume := by
    rw [hLHS, hswap]
    simp_rw [hrot_const]
    rw [lintegral_const, measure_univ, mul_one]
  -- Bound the cone integral by splitting `y = (x₀, x')`
  have hcone_le : ∫⁻ y : E (j + 1),
      cone.indicator (fun y ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2))) y ∂volume ≤
        ENNReal.ofReal ((4 : ℝ) ^ j * M₀ * t ^ j) := by
    have he1 := volume_preserving_toLp (j + 1)
    rw [← he1.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin (j + 1) → ℝ)).measurableEmbedding]
    set e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) ↦ ℝ) 0
    have he2 := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) ↦ (volume : Measure ℝ)) 0
    change ∫⁻ x : Fin (j + 1) → ℝ, _ ∂(Measure.pi fun _ : Fin (j + 1) ↦ (volume : Measure ℝ)) ≤ _
    rw [← he2.symm.lintegral_comp_emb e2.symm.measurableEmbedding]
    let f_upper : ℝ × (Fin j → ℝ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (Real.exp (-p.1 ^ 2 / 2)) *
        (Set.univ.pi fun _ : Fin j ↦ Set.Icc (-(2 * t * |p.1|)) (2 * t * |p.1|)).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) p.2
    have hpt : ∀ p : ℝ × (Fin j → ℝ),
        cone.indicator (fun y ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2)))
          (MeasurableEquiv.toLp 2 (Fin (j + 1) → ℝ) (e2.symm p)) ≤ f_upper p := by
      rintro ⟨x₀, x'⟩
      set y : E (j + 1) := MeasurableEquiv.toLp 2 (Fin (j + 1) → ℝ) (e2.symm (x₀, x'))
      by_cases hy : y ∈ cone
      · rw [Set.indicator_of_mem hy]
        have hy0 : y 0 = x₀ := by
          change (e2.symm (x₀, x')) 0 = x₀
          simp [e2, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hysucc : ∀ i : Fin j, y i.succ = x' i := fun i ↦ by
          change (e2.symm (x₀, x')) i.succ = x' i
          rw [← Fin.succAbove_zero]
          exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) 0 x₀ x' i
        have htail_sq : ‖tailE y‖ ^ 2 = ∑ i : Fin j, (x' i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ‖y i.succ‖ ^ 2 = (x' i) ^ 2
          rw [hysucc i, Real.norm_eq_abs, sq_abs]
        have hy_sq : ‖y‖ ^ 2 = x₀ ^ 2 + ∑ i : Fin j, (x' i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
          congr 1
          · rw [hy0, Real.norm_eq_abs, sq_abs]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hysucc i, Real.norm_eq_abs, sq_abs]
        have hsum_nn : 0 ≤ ∑ i : Fin j, (x' i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have hx'_in : x' ∈ Set.univ.pi
            (fun _ : Fin j ↦ Set.Icc (-(2 * t * |x₀|)) (2 * t * |x₀|)) := by
          rw [Set.mem_univ_pi]
          intro i
          have hle_sq : ‖tailE y‖ ^ 2 ≤ (t * ‖y‖) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
              exact hy)
          rw [mul_pow, htail_sq, hy_sq] at hle_sq
          have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
          have hsum_le : ∑ l : Fin j, (x' l) ^ 2 ≤ (2 * t * |x₀|) ^ 2 := by
            have h1 : (3 / 4 : ℝ) * ∑ l : Fin j, (x' l) ^ 2 ≤ t ^ 2 * x₀ ^ 2 := by nlinarith
            have h2 : (2 * t * |x₀|) ^ 2 = 4 * t ^ 2 * x₀ ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs]; ring
            nlinarith
          have hi_sq : (x' i) ^ 2 ≤ (2 * t * |x₀|) ^ 2 :=
            le_trans (Finset.single_le_sum (fun l _ ↦ sq_nonneg (x' l)) (Finset.mem_univ i))
              hsum_le
          have hi_abs : |x' i| ≤ 2 * t * |x₀| := by
            have := sq_le_sq.mp hi_sq
            rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * t * |x₀|)] at this
          exact abs_le.mp hi_abs
        simp only [f_upper, Set.indicator_of_mem hx'_in, mul_one]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        rw [hy_sq]
        linarith
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    have hf_meas : Measurable f_upper := by
      have hm1 : Measurable fun p : ℝ × (Fin j → ℝ) ↦
          ENNReal.ofReal (Real.exp (-p.1 ^ 2 / 2)) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (((continuous_fst.pow 2).neg).div_const 2).measurable)
      have hset : MeasurableSet
          {p : ℝ × (Fin j → ℝ) | ∀ i : Fin j,
            -(2 * t * |p.1|) ≤ p.2 i ∧ p.2 i ≤ 2 * t * |p.1|} := by
        have : {p : ℝ × (Fin j → ℝ) | ∀ i : Fin j,
            -(2 * t * |p.1|) ≤ p.2 i ∧ p.2 i ≤ 2 * t * |p.1|} =
            ⋂ i : Fin j, ({p | -(2 * t * |p.1|) ≤ p.2 i} ∩ {p | p.2 i ≤ 2 * t * |p.1|}) := by
          ext p; simp
        rw [this]
        have hcf : Continuous fun p : ℝ × (Fin j → ℝ) ↦ 2 * t * |p.1| :=
          continuous_const.mul (continuous_abs.comp continuous_fst)
        refine MeasurableSet.iInter fun i ↦ ?_
        have hcg : Continuous fun p : ℝ × (Fin j → ℝ) ↦ p.2 i :=
          (continuous_apply i).comp continuous_snd
        exact (isClosed_le hcf.neg hcg).measurableSet.inter (isClosed_le hcg hcf).measurableSet
      have hfeq : f_upper = fun p ↦ ENNReal.ofReal (Real.exp (-p.1 ^ 2 / 2)) *
          ({p : ℝ × (Fin j → ℝ) | ∀ i : Fin j,
            -(2 * t * |p.1|) ≤ p.2 i ∧ p.2 i ≤ 2 * t * |p.1|}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) p := by
        funext ⟨x₀, x'⟩
        by_cases h : ∀ i : Fin j, -(2 * t * |x₀|) ≤ x' i ∧ x' i ≤ 2 * t * |x₀|
        · have h1 : x' ∈ Set.univ.pi (fun _ : Fin j ↦ Set.Icc (-(2 * t * |x₀|)) (2 * t * |x₀|)) :=
            fun i _ ↦ h i
          have h2 : (x₀, x') ∈ {p : ℝ × (Fin j → ℝ) | ∀ i : Fin j,
              -(2 * t * |p.1|) ≤ p.2 i ∧ p.2 i ≤ 2 * t * |p.1|} := h
          simp only [f_upper, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : x' ∉ Set.univ.pi (fun _ : Fin j ↦ Set.Icc (-(2 * t * |x₀|)) (2 * t * |x₀|)) :=
            fun hm ↦ h fun i ↦ hm i (Set.mem_univ i)
          have h2 : (x₀, x') ∉ {p : ℝ × (Fin j → ℝ) | ∀ i : Fin j,
              -(2 * t * |p.1|) ≤ p.2 i ∧ p.2 i ≤ 2 * t * |p.1|} := h
          simp only [f_upper, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hfeq]
      exact hm1.mul (measurable_const.indicator hset)
    calc ∫⁻ p : ℝ × (Fin j → ℝ),
            cone.indicator (fun y ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / 2)))
              (MeasurableEquiv.toLp 2 (Fin (j + 1) → ℝ) (e2.symm p))
            ∂(volume.prod (Measure.pi fun _ : Fin j ↦ (volume : Measure ℝ)))
        ≤ ∫⁻ p : ℝ × (Fin j → ℝ), f_upper p
            ∂(volume.prod (Measure.pi fun _ : Fin j ↦ (volume : Measure ℝ))) :=
          lintegral_mono hpt
      _ = ∫⁻ x₀ : ℝ, ∫⁻ x' : Fin j → ℝ, f_upper (x₀, x')
            ∂(Measure.pi fun _ : Fin j ↦ (volume : Measure ℝ)) ∂volume :=
          lintegral_prod f_upper hf_meas.aemeasurable
      _ = ∫⁻ x₀ : ℝ, ENNReal.ofReal (Real.exp (-x₀ ^ 2 / 2)) *
            ENNReal.ofReal ((4 * t * |x₀|) ^ j) ∂volume := by
          refine lintegral_congr fun x₀ ↦ ?_
          dsimp only [f_upper]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have hIcc : MeasurableSet (Set.univ.pi
              fun _ : Fin j ↦ Set.Icc (-(2 * t * |x₀|)) (2 * t * |x₀|)) :=
            MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
          rw [lintegral_indicator hIcc, setLIntegral_const, one_mul, Measure.pi_pi]
          simp only [Real.volume_Icc, Finset.prod_const, Finset.card_fin]
          rw [show 2 * t * |x₀| - -(2 * t * |x₀|) = 4 * t * |x₀| by ring,
            ← ENNReal.ofReal_pow (by positivity)]
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ j * M₀ * t ^ j) := by
          have hbound : ∀ x₀ : ℝ,
              ENNReal.ofReal (Real.exp (-x₀ ^ 2 / 2)) * ENNReal.ofReal ((4 * t * |x₀|) ^ j) ≤
                ENNReal.ofReal ((4 : ℝ) ^ j * t ^ j * (1 + (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ j)) *
                  ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * x₀ ^ 2)) := fun x₀ ↦ by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hpow_le : (x₀ ^ 2) ^ j ≤ (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ j *
                Real.exp (x₀ ^ 2 / 4) := by
              have h1 := pow_le_mul_exp j (by positivity : 0 ≤ x₀ ^ 2 / 4)
              rw [div_pow] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ j)
              have h4ne : (4 : ℝ) ^ j ≠ 0 := by positivity
              calc (x₀ ^ 2) ^ j = (4 : ℝ) ^ j * ((x₀ ^ 2) ^ j / (4 : ℝ) ^ j) := by field_simp
                _ ≤ (4 : ℝ) ^ j * (((j : ℝ) + 1) ^ j * Real.exp (x₀ ^ 2 / 4)) := h2
                _ = (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ j * Real.exp (x₀ ^ 2 / 4) := by ring
            have habs_le : |x₀| ^ j ≤ 1 + (x₀ ^ 2) ^ j := by
              by_cases hx : |x₀| ≤ 1
              · exact le_trans (pow_le_one₀ (abs_nonneg _) hx) (le_add_of_nonneg_right (by positivity))
              · push_neg at hx
                have h1 : |x₀| ≤ x₀ ^ 2 := by
                  rw [← sq_abs]
                  nlinarith
                exact le_trans (pow_le_pow_left₀ (abs_nonneg _) h1 j)
                  (le_add_of_nonneg_left zero_le_one)
            have h1_le : (1 : ℝ) ≤ Real.exp (x₀ ^ 2 / 4) := Real.one_le_exp (by positivity)
            have habs_exp : |x₀| ^ j ≤ (1 + (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ j) *
                Real.exp (x₀ ^ 2 / 4) := by linarith
            have hexp_mul : Real.exp (-x₀ ^ 2 / 2) * Real.exp (x₀ ^ 2 / 4) =
                Real.exp (-(1 / 4 : ℝ) * x₀ ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            have h4t : (4 * t * |x₀|) ^ j = (4 : ℝ) ^ j * t ^ j * |x₀| ^ j := by
              rw [mul_pow, mul_pow]
            rw [h4t]
            calc Real.exp (-x₀ ^ 2 / 2) * ((4 : ℝ) ^ j * t ^ j * |x₀| ^ j)
                = (4 : ℝ) ^ j * t ^ j * (Real.exp (-x₀ ^ 2 / 2) * |x₀| ^ j) := by ring
              _ ≤ (4 : ℝ) ^ j * t ^ j * (Real.exp (-x₀ ^ 2 / 2) *
                    ((1 + (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ j) * Real.exp (x₀ ^ 2 / 4))) := by
                  gcongr
              _ = (4 : ℝ) ^ j * t ^ j * (1 + (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ j) *
                    Real.exp (-(1 / 4 : ℝ) * x₀ ^ 2) := by
                  rw [← hexp_mul]; ring
          calc ∫⁻ x₀ : ℝ, ENNReal.ofReal (Real.exp (-x₀ ^ 2 / 2)) *
                  ENNReal.ofReal ((4 * t * |x₀|) ^ j) ∂volume
              ≤ ∫⁻ x₀ : ℝ, ENNReal.ofReal ((4 : ℝ) ^ j * t ^ j *
                    (1 + (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ j)) *
                  ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * x₀ ^ 2)) ∂volume :=
                lintegral_mono hbound
            _ = ENNReal.ofReal ((4 : ℝ) ^ j * t ^ j * (1 + (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ j)) *
                  ENNReal.ofReal √(Real.pi / (1 / 4 : ℝ)) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)]
            _ = ENNReal.ofReal ((4 : ℝ) ^ j * M₀ * t ^ j) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have hsq : √(Real.pi / (1 / 4 : ℝ)) = 2 * √Real.pi := by
                  rw [show Real.pi / (1 / 4 : ℝ) = 2 ^ 2 * Real.pi by ring,
                    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
                rw [hsq]
                simp only [M₀]; ring
  have hfinal : ENNReal.ofReal Zval * haarO (j + 1) (S e) ≤
      ENNReal.ofReal ((4 : ℝ) ^ j * M₀ * t ^ j) := hcone_eq ▸ hcone_le
  have hZne0 : ENNReal.ofReal Zval ≠ 0 := (ENNReal.ofReal_pos.mpr hZpos).ne'
  have hZnet : ENNReal.ofReal Zval ≠ ⊤ := ENNReal.ofReal_ne_top
  calc haarO (j + 1) (S e)
      = (ENNReal.ofReal Zval)⁻¹ * (ENNReal.ofReal Zval * haarO (j + 1) (S e)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hZne0 hZnet, one_mul]
    _ ≤ (ENNReal.ofReal Zval)⁻¹ * ENNReal.ofReal ((4 : ℝ) ^ j * M₀ * t ^ j) := by gcongr
    _ = ENNReal.ofReal (((4 : ℝ) ^ j * M₀ / Zval) * t ^ j) := by
        rw [← ENNReal.ofReal_inv_of_pos hZpos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C * t ^ j) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht0 j)

/-! ### Step 2b: Matrix box bounds and `Φ(ζ)` decay -/

private theorem box_eq_univ_pi (k j : ℕ) (b₀ : ℝ) :
    box k j b₀ =
      Set.univ.pi (fun _ : Fin j ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-b₀) b₀)) := by
  ext w
  constructor
  · intro hw i _ l _
    exact abs_le.mp (hw i l)
  · intro hw i l
    exact abs_le.mpr (hw i (Set.mem_univ i) l (Set.mem_univ l))

private theorem measurableSet_box (k j : ℕ) (b₀ : ℝ) : MeasurableSet (box k j b₀) := by
  rw [box_eq_univ_pi]
  exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private theorem volume_box (k j : ℕ) {b₀ : ℝ} (hb : 0 ≤ b₀) :
    (volume : Measure (Mat k j)) (box k j b₀) = ENNReal.ofReal ((2 * b₀) ^ (j * k)) := by
  rw [box_eq_univ_pi]
  change (Measure.pi fun _ : Fin j ↦ Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin j ↦ Set.univ.pi fun _ : Fin k ↦ Set.Icc (-b₀) b₀) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_fin]
  rw [show b₀ - -b₀ = 2 * b₀ by ring, ← pow_mul, mul_comm k j, ← ENNReal.ofReal_pow (by positivity)]

private theorem lintegral_box_exp_le (hk : 1 ≤ k) {c r b₀ : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hb : 0 < b₀) (y : E j) (u : E k) (hu : u ≠ 0) :
    ∫⁻ w in box k j b₀,
      ENNReal.ofReal (Real.exp (-c * ‖y - Matrix.toEuclideanLin w u‖ ^ 2 / (2 * r ^ 2))) ∂volume ≤
      ENNReal.ofReal (((2 * b₀) ^ (k - 1) * √(2 * Real.pi * k / c)) ^ j * (r / ‖u‖) ^ j) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hk'_sub : k' + 1 - 1 = k' := by omega
    rw [hk'_sub]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (k' + 1) ↦ |u i|) Finset.univ_nonempty
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hsqrt_k_pos : 0 < √((k' + 1 : ℕ) : ℝ) := by positivity
    have hui₀_ge : ‖u‖ / √((k' + 1 : ℕ) : ℝ) ≤ |u i₀| := by
      have hsq : ‖u‖ ^ 2 ≤ ((k' + 1 : ℕ) : ℝ) * |u i₀| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin (k' + 1), ‖u i‖ ^ 2
            = ∑ i : Fin (k' + 1), |u i| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs]
          _ ≤ ∑ _ : Fin (k' + 1), |u i₀| ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                sq_le_sq.mpr (by simpa [abs_abs] using hi₀ i (Finset.mem_univ i))
          _ = ((k' + 1 : ℕ) : ℝ) * |u i₀| ^ 2 := by simp
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg u), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (abs_nonneg _)] at hrt
      exact (div_le_iff₀ hsqrt_k_pos).mpr (by linarith)
    have hui₀_pos : 0 < |u i₀| := lt_of_lt_of_le (by positivity) hui₀_ge
    have hui₀_ne : u i₀ ≠ 0 := abs_pos.mp hui₀_pos
    let rowBox : Set (Fin (k' + 1) → ℝ) := Set.univ.pi fun _ : Fin (k' + 1) ↦ Set.Icc (-b₀) b₀
    have hrowBox : MeasurableSet rowBox := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [box_eq_univ_pi]
    have hfactor : ∀ w : Mat (k' + 1) j,
        ENNReal.ofReal (Real.exp (-c * ‖y - Matrix.toEuclideanLin w u‖ ^ 2 / (2 * r ^ 2))) =
          ∏ l : Fin j, ENNReal.ofReal (Real.exp
            (-c * (y l - ∑ i : Fin (k' + 1), w l i * u i) ^ 2 / (2 * r ^ 2))) := fun w ↦ by
      have hnorm : ‖y - Matrix.toEuclideanLin w u‖ ^ 2 =
          ∑ l : Fin j, (y l - ∑ i : Fin (k' + 1), w l i * u i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        change ‖y l - (Matrix.toEuclideanLin w u) l‖ ^ 2 = _
        rw [Real.norm_eq_abs, sq_abs, toEuclideanLin_apply_coord]
      rw [hnorm, Finset.mul_sum, Finset.sum_div, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun l _ ↦ (Real.exp_pos _).le]
    simp_rw [hfactor]
    have hf_meas : ∀ l : Fin j, Measurable fun row : Fin (k' + 1) → ℝ ↦
        ENNReal.ofReal (Real.exp (-c * (y l - ∑ i : Fin (k' + 1), row i * u i) ^ 2 / (2 * r ^ 2))) :=
      fun l ↦ by
        have hsum_c : Continuous fun row : Fin (k' + 1) → ℝ ↦ ∑ i : Fin (k' + 1), row i * u i :=
          continuous_sum_finset _ fun i _ ↦ (continuous_apply i).mul continuous_const
        have hexp_c : Continuous fun row : Fin (k' + 1) → ℝ ↦
            -c * (y l - ∑ i : Fin (k' + 1), row i * u i) ^ 2 / (2 * r ^ 2) :=
          (continuous_const.mul ((continuous_const.sub hsum_c).pow 2)).div_const _
        exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hexp_c.measurable)
    change ∫⁻ w in Set.univ.pi (fun _ : Fin j ↦ rowBox), _
      ∂(Measure.pi fun _ : Fin j ↦ (volume : Measure (Fin (k' + 1) → ℝ))) ≤ _
    rw [lintegral_pi_prod (volume : Measure (Fin (k' + 1) → ℝ)) rowBox hrowBox _ hf_meas]
    -- Bound each row `l : Fin j`
    have hrow_le : ∀ l : Fin j,
        ∫⁻ row in rowBox, ENNReal.ofReal
            (Real.exp (-c * (y l - ∑ i : Fin (k' + 1), row i * u i) ^ 2 / (2 * r ^ 2))) ∂volume ≤
          ENNReal.ofReal ((2 * b₀) ^ k' * √(2 * Real.pi * ((k' + 1 : ℕ) : ℝ) / c) *
            (r / ‖u‖)) := fun l ↦ by
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ℝ) i₀
      have he := measurePreserving_piFinSuccAbove
        (fun _ : Fin (k' + 1) ↦ (volume : Measure ℝ)) i₀
      let restBox : Set (Fin k' → ℝ) := Set.univ.pi fun _ : Fin k' ↦ Set.Icc (-b₀) b₀
      have hrestBox : MeasurableSet restBox := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      rw [← lintegral_indicator hrowBox]
      change ∫⁻ row : Fin (k' + 1) → ℝ, _
        ∂(Measure.pi fun _ : Fin (k' + 1) ↦ (volume : Measure ℝ)) ≤ _
      rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
      let g_row : ℝ × (Fin k' → ℝ) → ℝ≥0∞ := fun p ↦
        restBox.indicator (fun rest ↦
          ENNReal.ofReal (Real.exp (-(c * (u i₀) ^ 2 / (2 * r ^ 2)) *
            (p.1 - (y l - ∑ i : Fin k', rest i * u (i₀.succAbove i)) / u i₀) ^ 2))) p.2
      have hpt : ∀ p : ℝ × (Fin k' → ℝ),
          rowBox.indicator (fun row ↦ ENNReal.ofReal (Real.exp
            (-c * (y l - ∑ i : Fin (k' + 1), row i * u i) ^ 2 / (2 * r ^ 2)))) (e.symm p) ≤
            g_row p := by
        rintro ⟨t, rest⟩
        by_cases hmem : e.symm (t, rest) ∈ rowBox
        · rw [Set.indicator_of_mem hmem]
          have he_succ : ∀ i : Fin k', e.symm (t, rest) (i₀.succAbove i) = rest i := fun i ↦
            Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i₀ t rest i
          have he_self : e.symm (t, rest) i₀ = t :=
            Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i₀ t rest
          have hrest_mem : rest ∈ restBox := by
            rw [Set.mem_univ_pi]
            intro i
            rw [← he_succ i]
            exact (Set.mem_univ_pi.mp hmem) (i₀.succAbove i)
          simp only [g_row, Set.indicator_of_mem hrest_mem]
          apply le_of_eq
          congr 2
          have hsum : ∑ i : Fin (k' + 1), e.symm (t, rest) i * u i =
              t * u i₀ + ∑ i : Fin k', rest i * u (i₀.succAbove i) := by
            rw [Fin.sum_univ_succAbove _ i₀, he_self]
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [he_succ i]
          rw [hsum]
          field_simp [hui₀_ne, hr.ne']
          ring
        · rw [Set.indicator_of_notMem hmem]
          exact zero_le
      have hg_meas : Measurable g_row := by
        have hsum_c : Continuous fun p : ℝ × (Fin k' → ℝ) ↦
            ∑ i : Fin k', p.2 i * u (i₀.succAbove i) :=
          continuous_sum_finset _ fun i _ ↦
            ((continuous_apply i).comp continuous_snd).mul continuous_const
        have hexp_c : Continuous fun p : ℝ × (Fin k' → ℝ) ↦
            -(c * (u i₀) ^ 2 / (2 * r ^ 2)) *
              (p.1 - (y l - ∑ i : Fin k', p.2 i * u (i₀.succAbove i)) / u i₀) ^ 2 :=
          continuous_const.mul
            ((continuous_fst.sub ((continuous_const.sub hsum_c).div_const _)).pow 2)
        have hm0 : Measurable fun p : ℝ × (Fin k' → ℝ) ↦
            ENNReal.ofReal (Real.exp (-(c * (u i₀) ^ 2 / (2 * r ^ 2)) *
              (p.1 - (y l - ∑ i : Fin k', p.2 i * u (i₀.succAbove i)) / u i₀) ^ 2)) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hexp_c.measurable)
        have hfeq : g_row = (Set.univ ×ˢ restBox).indicator (fun p ↦
            ENNReal.ofReal (Real.exp (-(c * (u i₀) ^ 2 / (2 * r ^ 2)) *
              (p.1 - (y l - ∑ i : Fin k', p.2 i * u (i₀.succAbove i)) / u i₀) ^ 2))) := by
          funext ⟨t, rest⟩
          by_cases hr' : rest ∈ restBox <;> simp [g_row, hr']
        rw [hfeq]
        exact hm0.indicator (MeasurableSet.univ.prod hrestBox)
      calc ∫⁻ p : ℝ × (Fin k' → ℝ), _
              ∂(volume.prod (Measure.pi fun _ : Fin k' ↦ (volume : Measure ℝ)))
          ≤ ∫⁻ p : ℝ × (Fin k' → ℝ), g_row p
              ∂(volume.prod (Measure.pi fun _ : Fin k' ↦ (volume : Measure ℝ))) :=
            lintegral_mono hpt
        _ = ∫⁻ rest : Fin k' → ℝ, ∫⁻ t : ℝ, g_row (t, rest) ∂volume
              ∂(Measure.pi fun _ : Fin k' ↦ (volume : Measure ℝ)) :=
            lintegral_prod_symm g_row hg_meas.aemeasurable
        _ = ∫⁻ rest in restBox, ENNReal.ofReal √(Real.pi / (c * (u i₀) ^ 2 / (2 * r ^ 2)))
              ∂(Measure.pi fun _ : Fin k' ↦ (volume : Measure ℝ)) := by
            rw [← lintegral_indicator hrestBox]
            refine lintegral_congr fun rest ↦ ?_
            by_cases hrest : rest ∈ restBox
            · simp only [g_row, Set.indicator_of_mem hrest]
              have hu_sq_pos : 0 < (u i₀) ^ 2 := sq_pos_of_ne_zero hui₀_ne
              rw [lintegral_sub_right_eq_self
                (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(c * (u i₀) ^ 2 / (2 * r ^ 2)) * t ^ 2))),
                lintegral_exp_neg_mul_sq (by positivity : 0 < c * (u i₀) ^ 2 / (2 * r ^ 2))]
            · simp [g_row, Set.indicator_of_notMem hrest]
        _ = ENNReal.ofReal √(Real.pi / (c * (u i₀) ^ 2 / (2 * r ^ 2))) *
              ENNReal.ofReal ((2 * b₀) ^ k') := by
            rw [setLIntegral_const]
            simp only [restBox, Measure.pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_fin]
            rw [show b₀ - -b₀ = 2 * b₀ by ring, ← ENNReal.ofReal_pow (by positivity)]
        _ ≤ ENNReal.ofReal ((2 * b₀) ^ k' * √(2 * Real.pi * ((k' + 1 : ℕ) : ℝ) / c) *
              (r / ‖u‖)) := by
            rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            have hrt_eq : √(Real.pi / (c * (u i₀) ^ 2 / (2 * r ^ 2))) =
                √(2 * Real.pi / c) * (r / |u i₀|) := by
              have h1 : Real.pi / (c * (u i₀) ^ 2 / (2 * r ^ 2)) =
                  (2 * Real.pi / c) * (r / |u i₀|) ^ 2 := by
                rw [div_pow, sq_abs]; field_simp [hc.ne', hui₀_ne, hr.ne']
              rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
            have hinv_le : r / |u i₀| ≤ √((k' + 1 : ℕ) : ℝ) * (r / ‖u‖) := by
              have h1 : r / |u i₀| ≤ r / (‖u‖ / √((k' + 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_left hr.le (by positivity) hui₀_ge
              have h2 : r / (‖u‖ / √((k' + 1 : ℕ) : ℝ)) = √((k' + 1 : ℕ) : ℝ) * (r / ‖u‖) := by
                field_simp [hu_pos.ne', hsqrt_k_pos.ne']
              linarith
            have hprod_rt : √(2 * Real.pi / c) * √((k' + 1 : ℕ) : ℝ) =
                √(2 * Real.pi * ((k' + 1 : ℕ) : ℝ) / c) := by
              rw [← Real.sqrt_mul (by positivity)]
              congr 1; ring
            rw [hrt_eq]
            calc √(2 * Real.pi / c) * (r / |u i₀|) * (2 * b₀) ^ k'
                ≤ √(2 * Real.pi / c) * (√((k' + 1 : ℕ) : ℝ) * (r / ‖u‖)) * (2 * b₀) ^ k' := by
                  gcongr
              _ = (2 * b₀) ^ k' * (√(2 * Real.pi / c) * √((k' + 1 : ℕ) : ℝ)) * (r / ‖u‖) := by
                  ring
              _ = (2 * b₀) ^ k' * √(2 * Real.pi * ((k' + 1 : ℕ) : ℝ) / c) * (r / ‖u‖) := by
                  rw [hprod_rt]
    calc ∏ l : Fin j, ∫⁻ row in rowBox, ENNReal.ofReal
            (Real.exp (-c * (y l - ∑ i : Fin (k' + 1), row i * u i) ^ 2 / (2 * r ^ 2))) ∂volume
        ≤ ∏ _ : Fin j, ENNReal.ofReal ((2 * b₀) ^ k' *
            √(2 * Real.pi * ((k' + 1 : ℕ) : ℝ) / c) * (r / ‖u‖)) :=
          Finset.prod_le_prod' fun l _ ↦ hrow_le l
      _ = ENNReal.ofReal (((2 * b₀) ^ k' *
            √(2 * Real.pi * ((k' + 1 : ℕ) : ℝ) / c)) ^ j * (r / ‖u‖) ^ j) := by
          rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by positivity), mul_pow]

private theorem norm_toEuclideanLin_le_of_mem_box {b₀ : ℝ} (hb : 0 ≤ b₀) {w : Mat k j}
    (hw : w ∈ box k j b₀) (u : E k) :
    ‖Matrix.toEuclideanLin w u‖ ≤ (j : ℝ) * k * b₀ * ‖u‖ := by
  have hsq : ‖Matrix.toEuclideanLin w u‖ ^ 2 ≤ ((j : ℝ) * k * b₀ * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ l : Fin j, ‖(Matrix.toEuclideanLin w u) l‖ ≤ (k : ℝ) * b₀ * ‖u‖ := fun l ↦ by
      rw [Real.norm_eq_abs, toEuclideanLin_apply_coord]
      calc |∑ i : Fin k, w l i * u i|
          ≤ ∑ i : Fin k, |w l i * u i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin k, |w l i| * |u i| := by simp_rw [abs_mul]
        _ ≤ ∑ _ : Fin k, b₀ * ‖u‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul (hw l i) ?_ (abs_nonneg _) hb
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
        _ = (k : ℝ) * b₀ * ‖u‖ := by simp [mul_assoc]
    calc ∑ l : Fin j, ‖(Matrix.toEuclideanLin w u) l‖ ^ 2
        ≤ ∑ _ : Fin j, ((k : ℝ) * b₀ * ‖u‖) ^ 2 :=
          Finset.sum_le_sum fun l _ ↦
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
              exact hcoord l)
      _ = (j : ℝ) * ((k : ℝ) * b₀ * ‖u‖) ^ 2 := by simp
      _ ≤ (j : ℝ) ^ 2 * ((k : ℝ) * b₀ * ‖u‖) ^ 2 := by
          have hj_le : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
            have hnat : j ≤ j * j := Nat.le_mul_self j
            exact_mod_cast (by simpa [sq] using hnat : j ≤ j ^ 2)
          exact mul_le_mul_of_nonneg_right hj_le (sq_nonneg _)
      _ = ((j : ℝ) * k * b₀ * ‖u‖) ^ 2 := by ring
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1

private theorem lintegral_haarO_exp_tailE_le (j : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ (v : E (j + 1)), v ≠ 0 → ∀ r : ℝ, 0 < r →
      ∫⁻ Q, ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q v)‖ ^ 2 / (8 * r ^ 2))) ∂haarO (j + 1) ≤
        ENNReal.ofReal (C_g * (r / ‖v‖) ^ j) := by
  obtain ⟨C_cap, hC_cap_pos, hcap⟩ := haar_cap j
  let α : ℝ := c / 8
  have hα : 0 < α := by positivity
  let K : ℝ := (2 / α) ^ j * ((j : ℝ) + 1) ^ j * Real.exp (α / 2)
  have hK : 0 < K := by positivity
  let q : ℝ := Real.exp (-α / 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt
  let C_g : ℝ := C_cap * K * (1 - q)⁻¹
  have hCg_pos : 0 < C_g := by positivity
  refine ⟨C_g, hCg_pos, fun v hv r hr ↦ ?_⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : E (j + 1) := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  let S : ℕ → Set (Matrix.orthogonalGroup (Fin (j + 1)) ℝ) :=
    fun n ↦ {Q | (n : ℝ) * r ≤ ‖tailE (rot Q v)‖ ∧ ‖tailE (rot Q v)‖ < ((n : ℝ) + 1) * r}
  have hcover : (Set.univ : Set (Matrix.orthogonalGroup (Fin (j + 1)) ℝ)) ⊆ ⋃ n : ℕ, S n := by
    intro Q _
    rw [Set.mem_iUnion]
    refine ⟨⌊‖tailE (rot Q v)‖ / r⌋₊, ?_, ?_⟩
    · exact (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
    · exact (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦ by
    have hpair : Continuous fun Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦ (Q, v) :=
      continuous_id.prodMk continuous_const
    have hc_fn : Continuous fun Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦
        ‖tailE (rot Q v)‖ :=
      continuous_norm.comp (continuous_tailE.comp (continuous_rot.comp hpair))
    exact (isClosed_le continuous_const hc_fn).measurableSet.inter
      (isOpen_lt hc_fn continuous_const).measurableSet
  calc ∫⁻ Q, ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q v)‖ ^ 2 / (8 * r ^ 2))) ∂haarO (j + 1)
      = ∫⁻ Q in Set.univ, ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q v)‖ ^ 2 / (8 * r ^ 2)))
          ∂haarO (j + 1) := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ Q in ⋃ n : ℕ, S n,
          ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q v)‖ ^ 2 / (8 * r ^ 2))) ∂haarO (j + 1) :=
        lintegral_mono_set hcover
    _ ≤ ∑' n : ℕ, ∫⁻ Q in S n,
          ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q v)‖ ^ 2 / (8 * r ^ 2))) ∂haarO (j + 1) :=
        lintegral_iUnion_le S _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C_cap * K * (r / ‖v‖) ^ j) * (ENNReal.ofReal q) ^ n := by
        refine ENNReal.tsum_le_tsum fun n ↦ ?_
        have hterm_le : ∫⁻ Q in S n,
            ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q v)‖ ^ 2 / (8 * r ^ 2))) ∂haarO (j + 1) ≤
              ENNReal.ofReal (Real.exp (-α * (n : ℝ) ^ 2)) * haarO (j + 1) (S n) := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono' (hS_meas n) fun Q hQ ↦ ?_
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hsq : ((n : ℝ) * r) ^ 2 ≤ ‖tailE (rot Q v)‖ ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
              exact hQ.1)
          have h1 : -c * ‖tailE (rot Q v)‖ ^ 2 / (8 * r ^ 2) ≤
              -c * ((n : ℝ) * r) ^ 2 / (8 * r ^ 2) := by
            have : c * ((n : ℝ) * r) ^ 2 / (8 * r ^ 2) ≤
                c * ‖tailE (rot Q v)‖ ^ 2 / (8 * r ^ 2) := by gcongr
            simp only [neg_mul, neg_div]
            linarith
          have h2 : -c * ((n : ℝ) * r) ^ 2 / (8 * r ^ 2) = -α * (n : ℝ) ^ 2 := by
            simp only [α]; field_simp [hr.ne']
          linarith
        have hmeas_Sn : haarO (j + 1) (S n) ≤
            ENNReal.ofReal (C_cap * (((n : ℝ) + 1) * r / ‖v‖) ^ j) := by
          have hsub : S n ⊆ {Q | ‖tailE (rot Q e)‖ ≤ ((n : ℝ) + 1) * r / ‖v‖} := fun Q hQ ↦ by
            simp only [Set.mem_setOf_eq, e, rot_smul, tailE_smul, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
            rw [inv_mul_eq_div]
            exact div_le_div_of_nonneg_right hQ.2.le hv_pos.le
          exact le_trans (measure_mono hsub) (hcap e he (((n : ℝ) + 1) * r / ‖v‖))
        calc ∫⁻ Q in S n, ENNReal.ofReal
                (Real.exp (-c * ‖tailE (rot Q v)‖ ^ 2 / (8 * r ^ 2))) ∂haarO (j + 1)
            ≤ ENNReal.ofReal (Real.exp (-α * (n : ℝ) ^ 2)) *
                ENNReal.ofReal (C_cap * (((n : ℝ) + 1) * r / ‖v‖) ^ j) :=
              le_trans hterm_le (by gcongr)
          _ = ENNReal.ofReal (Real.exp (-α * (n : ℝ) ^ 2) *
                (C_cap * (((n : ℝ) + 1) * r / ‖v‖) ^ j)) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          _ ≤ ENNReal.ofReal (C_cap * K * (r / ‖v‖) ^ j * q ^ n) := by
              apply ENNReal.ofReal_le_ofReal
              have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
                have hnat : n ≤ n * n := Nat.le_mul_self n
                exact_mod_cast (by simpa [sq] using hnat : n ≤ n ^ 2)
              have hexp_n : Real.exp (-α * (n : ℝ) ^ 2) ≤ Real.exp (-α * (n : ℝ)) :=
                Real.exp_le_exp.mpr (by nlinarith)
              have hpow_le : ((n : ℝ) + 1) ^ j ≤
                  (2 / α) ^ j * ((j : ℝ) + 1) ^ j * Real.exp ((α / 2) * ((n : ℝ) + 1)) := by
                have h1 := pow_le_mul_exp j (by positivity : 0 ≤ (α / 2) * ((n : ℝ) + 1))
                rw [mul_pow] at h1
                have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 / α) ^ j)
                have hinv : (2 / α) ^ j * (α / 2) ^ j = 1 := by
                  rw [← mul_pow, show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'], one_pow]
                calc ((n : ℝ) + 1) ^ j
                    = ((2 / α) ^ j * (α / 2) ^ j) * ((n : ℝ) + 1) ^ j := by rw [hinv, one_mul]
                  _ = (2 / α) ^ j * ((α / 2) ^ j * ((n : ℝ) + 1) ^ j) := by ring
                  _ ≤ (2 / α) ^ j * (((j : ℝ) + 1) ^ j * Real.exp ((α / 2) * ((n : ℝ) + 1))) := h2
                  _ = (2 / α) ^ j * ((j : ℝ) + 1) ^ j * Real.exp ((α / 2) * ((n : ℝ) + 1)) := by
                      ring
              have hmul_exp : Real.exp (-α * (n : ℝ)) * Real.exp ((α / 2) * ((n : ℝ) + 1)) =
                  Real.exp (α / 2) * q ^ n := by
                simp only [q, ← Real.exp_nat_mul, ← Real.exp_add]
                congr 1; ring
              have hdiv_pow : (((n : ℝ) + 1) * r / ‖v‖) ^ j =
                  ((n : ℝ) + 1) ^ j * (r / ‖v‖) ^ j := by
                rw [mul_div_assoc, mul_pow]
              rw [hdiv_pow]
              calc Real.exp (-α * (n : ℝ) ^ 2) * (C_cap * (((n : ℝ) + 1) ^ j * (r / ‖v‖) ^ j))
                  = C_cap * (Real.exp (-α * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ j) * (r / ‖v‖) ^ j := by
                    ring
                _ ≤ C_cap * (Real.exp (-α * (n : ℝ)) * ((2 / α) ^ j * ((j : ℝ) + 1) ^ j *
                      Real.exp ((α / 2) * ((n : ℝ) + 1)))) * (r / ‖v‖) ^ j := by
                    gcongr
                _ = C_cap * ((2 / α) ^ j * ((j : ℝ) + 1) ^ j *
                      (Real.exp (-α * (n : ℝ)) * Real.exp ((α / 2) * ((n : ℝ) + 1)))) *
                      (r / ‖v‖) ^ j := by ring
                _ = C_cap * K * (r / ‖v‖) ^ j * q ^ n := by
                    rw [hmul_exp]; simp only [K]; ring
          _ = ENNReal.ofReal (C_cap * K * (r / ‖v‖) ^ j) * (ENNReal.ofReal q) ^ n := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq_pos.le]
    _ = ENNReal.ofReal (C_cap * K * (r / ‖v‖) ^ j) * (1 - ENNReal.ofReal q)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (C_g * (r / ‖v‖) ^ j) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq_pos.le,
          ← ENNReal.ofReal_inv_of_pos h1mq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [C_g]; ring

private theorem lintegral_haarO_box_exp_le (hk : 1 ≤ k) (hj : 1 ≤ j) {c b₀ : ℝ}
    (hc : 0 < c) (hb : 0 < b₀) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (ζ : Z k (j + 1)), ζ ≠ 0 → ∀ r : ℝ, 0 < r →
      ∫⁻ Q, ∫⁻ w in box k j b₀,
        ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w ζ‖ ^ 2 / (2 * r ^ 2)))
        ∂volume ∂haarO (j + 1) ≤
        ENNReal.ofReal (C₂ * (r / ‖ζ‖) ^ j) := by
  obtain ⟨C_cap, hC_cap, hcap⟩ := haar_cap j
  obtain ⟨C_g, hC_g, hgauss⟩ := lintegral_haarO_exp_tailE_le j hc
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  let K_w : ℝ := ((2 * b₀) ^ (k - 1) * √(2 * Real.pi * k / c)) ^ j
  have hKw : 0 < K_w := by positivity
  let C₁ : ℝ := (j : ℝ) * k * b₀
  have hC₁ : 0 < C₁ := by positivity
  let V_box : ℝ := (2 * b₀) ^ (j * k)
  have hVbox : 0 < V_box := by positivity
  let C₂ : ℝ := max K_w (K_w * C_cap * (2 * C₁) ^ j + V_box * C_g)
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hKw (le_max_left _ _)
  refine ⟨C₂, hC₂, fun ζ hζ r hr ↦ ?_⟩
  have hnorm_def : ‖ζ‖ = max ‖ζ.1‖ ‖ζ.2‖ := rfl
  by_cases hcase : ‖ζ.2‖ ≤ ‖ζ.1‖
  · have hζ_eq : ‖ζ‖ = ‖ζ.1‖ := by rw [hnorm_def, max_eq_left hcase]
    have hζ1_ne : ζ.1 ≠ 0 := by
      intro h0
      have : ‖ζ‖ = 0 := by rw [hζ_eq, h0, norm_zero]
      exact hζ (norm_eq_zero.mp this)
    calc ∫⁻ Q, ∫⁻ w in box k j b₀,
            ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w ζ‖ ^ 2 / (2 * r ^ 2)))
            ∂volume ∂haarO (j + 1)
        ≤ ∫⁻ _Q, ENNReal.ofReal (K_w * (r / ‖ζ.1‖) ^ j) ∂haarO (j + 1) :=
          lintegral_mono fun Q ↦ lintegral_box_exp_le hk hc hr hb (tailE (rot Q ζ.2)) ζ.1 hζ1_ne
      _ = ENNReal.ofReal (K_w * (r / ‖ζ‖) ^ j) := by
          rw [lintegral_const, measure_univ, mul_one, hζ_eq]
      _ ≤ ENNReal.ofReal (C₂ * (r / ‖ζ‖) ^ j) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push_neg at hcase
    have hζ_eq : ‖ζ‖ = ‖ζ.2‖ := by rw [hnorm_def, max_eq_right hcase.le]
    have hζ2_ne : ζ.2 ≠ 0 := by
      intro h0
      have : ‖ζ‖ = 0 := by rw [hζ_eq, h0, norm_zero]
      exact hζ (norm_eq_zero.mp this)
    have hζ2_pos : 0 < ‖ζ.2‖ := norm_pos_iff.mpr hζ2_ne
    let e : E (j + 1) := ‖ζ.2‖⁻¹ • ζ.2
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, abs_of_pos (inv_pos.mpr hζ2_pos), inv_mul_cancel₀ hζ2_pos.ne']
    let A : Set (Matrix.orthogonalGroup (Fin (j + 1)) ℝ) :=
      {Q | ‖tailE (rot Q ζ.2)‖ ≤ 2 * C₁ * ‖ζ.1‖}
    have hA_meas : MeasurableSet A := by
      have hpair : Continuous fun Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦ (Q, ζ.2) :=
        continuous_id.prodMk continuous_const
      exact (isClosed_le (continuous_norm.comp (continuous_tailE.comp (continuous_rot.comp hpair)))
        continuous_const).measurableSet
    let fQ : Matrix.orthogonalGroup (Fin (j + 1)) ℝ → ℝ≥0∞ := fun Q ↦
      ∫⁻ w in box k j b₀,
        ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w ζ‖ ^ 2 / (2 * r ^ 2))) ∂volume
    have hsplit : ∫⁻ Q, fQ Q ∂haarO (j + 1) =
        ∫⁻ Q in A, fQ Q ∂haarO (j + 1) + ∫⁻ Q in Aᶜ, fQ Q ∂haarO (j + 1) :=
      (lintegral_add_compl fQ hA_meas).symm
    change ∫⁻ Q, fQ Q ∂haarO (j + 1) ≤ _
    rw [hsplit]
    have hA_eq : A = {Q | ‖tailE (rot Q e)‖ ≤ 2 * C₁ * ‖ζ.1‖ / ‖ζ.2‖} := by
      ext Q
      simp only [A, Set.mem_setOf_eq, e, rot_smul, tailE_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hζ2_pos.le), inv_mul_eq_div]
      constructor
      · intro h; exact div_le_div_of_nonneg_right h hζ2_pos.le
      · intro h
        have h' := mul_le_mul_of_nonneg_right h hζ2_pos.le
        rwa [div_mul_cancel₀ _ hζ2_pos.ne', div_mul_cancel₀ _ hζ2_pos.ne'] at h'
    have hmeas_A : haarO (j + 1) A ≤
        ENNReal.ofReal (C_cap * (2 * C₁ * ‖ζ.1‖ / ‖ζ.2‖) ^ j) := by
      rw [hA_eq]
      exact hcap e he (2 * C₁ * ‖ζ.1‖ / ‖ζ.2‖)
    -- Part 1: integral over A
    have hpartA : ∫⁻ Q in A, fQ Q ∂haarO (j + 1) ≤
        ENNReal.ofReal (K_w * C_cap * (2 * C₁) ^ j * (r / ‖ζ‖) ^ j) := by
      by_cases hζ1 : ζ.1 = 0
      · have hA0 : haarO (j + 1) A = 0 := by
          have h := hmeas_A
          simp only [hζ1, norm_zero, mul_zero, zero_div, zero_pow (by omega : j ≠ 0),
            mul_zero, ENNReal.ofReal_zero] at h
          exact le_antisymm h zero_le
        rw [setLIntegral_measure_zero A _ hA0]
        exact zero_le
      · have hζ1_pos : 0 < ‖ζ.1‖ := norm_pos_iff.mpr hζ1
        calc ∫⁻ Q in A, fQ Q ∂haarO (j + 1)
            ≤ ∫⁻ _Q in A, ENNReal.ofReal (K_w * (r / ‖ζ.1‖) ^ j) ∂haarO (j + 1) :=
              setLIntegral_mono' hA_meas fun Q _ ↦
                lintegral_box_exp_le hk hc hr hb (tailE (rot Q ζ.2)) ζ.1 hζ1
          _ = ENNReal.ofReal (K_w * (r / ‖ζ.1‖) ^ j) * haarO (j + 1) A :=
              setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (K_w * (r / ‖ζ.1‖) ^ j) *
                ENNReal.ofReal (C_cap * (2 * C₁ * ‖ζ.1‖ / ‖ζ.2‖) ^ j) := by gcongr
          _ = ENNReal.ofReal (K_w * C_cap * (2 * C₁) ^ j * (r / ‖ζ‖) ^ j) := by
              rw [← ENNReal.ofReal_mul (by positivity), hζ_eq]
              congr 1
              simp only [div_pow, mul_pow]
              field_simp [pow_ne_zero j hζ1_pos.ne', pow_ne_zero j hζ2_pos.ne']
    -- Part 2: integral over Aᶜ
    have hpartAc : ∫⁻ Q in Aᶜ, fQ Q ∂haarO (j + 1) ≤
        ENNReal.ofReal (V_box * C_g * (r / ‖ζ‖) ^ j) := by
      have hfQ_le : ∀ Q ∈ Aᶜ, fQ Q ≤
          ENNReal.ofReal V_box *
            ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q ζ.2)‖ ^ 2 / (8 * r ^ 2))) := by
        intro Q hQ
        simp only [A, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hQ
        calc fQ Q
            ≤ ∫⁻ _w in box k j b₀,
                ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q ζ.2)‖ ^ 2 / (8 * r ^ 2))) ∂volume := by
              refine setLIntegral_mono' (measurableSet_box k j b₀) fun w hw ↦ ?_
              apply ENNReal.ofReal_le_ofReal
              apply Real.exp_le_exp.mpr
              have hwu : ‖Matrix.toEuclideanLin w ζ.1‖ ≤ C₁ * ‖ζ.1‖ :=
                norm_toEuclideanLin_le_of_mem_box hb.le hw ζ.1
              have hrev : ‖tailE (rot Q ζ.2)‖ - ‖Matrix.toEuclideanLin w ζ.1‖ ≤ ‖hypLin Q w ζ‖ :=
                norm_sub_norm_le _ _
              have hhalf : ‖tailE (rot Q ζ.2)‖ / 2 ≤ ‖hypLin Q w ζ‖ := by linarith
              have hsq : (‖tailE (rot Q ζ.2)‖ / 2) ^ 2 ≤ ‖hypLin Q w ζ‖ ^ 2 :=
                sq_le_sq.mpr (by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
                  exact hhalf)
              have h1 : c * (‖tailE (rot Q ζ.2)‖ / 2) ^ 2 / (2 * r ^ 2) ≤
                  c * ‖hypLin Q w ζ‖ ^ 2 / (2 * r ^ 2) := by gcongr
              have h2 : c * (‖tailE (rot Q ζ.2)‖ / 2) ^ 2 / (2 * r ^ 2) =
                  c * ‖tailE (rot Q ζ.2)‖ ^ 2 / (8 * r ^ 2) := by
                field_simp [hr.ne']
                ring
              simp only [neg_mul, neg_div]
              linarith
          _ = ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q ζ.2)‖ ^ 2 / (8 * r ^ 2))) *
                ENNReal.ofReal V_box := by
              rw [setLIntegral_const, volume_box k j hb.le]
          _ = ENNReal.ofReal V_box *
                ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q ζ.2)‖ ^ 2 / (8 * r ^ 2))) :=
              mul_comm _ _
      calc ∫⁻ Q in Aᶜ, fQ Q ∂haarO (j + 1)
          ≤ ∫⁻ Q in Aᶜ, ENNReal.ofReal V_box *
              ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q ζ.2)‖ ^ 2 / (8 * r ^ 2)))
              ∂haarO (j + 1) :=
            setLIntegral_mono' hA_meas.compl hfQ_le
        _ ≤ ∫⁻ Q, ENNReal.ofReal V_box *
              ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q ζ.2)‖ ^ 2 / (8 * r ^ 2)))
              ∂haarO (j + 1) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal V_box *
              ∫⁻ Q, ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q ζ.2)‖ ^ 2 / (8 * r ^ 2)))
              ∂haarO (j + 1) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal V_box * ENNReal.ofReal (C_g * (r / ‖ζ.2‖) ^ j) := by
            gcongr; exact hgauss ζ.2 hζ2_ne r hr
        _ = ENNReal.ofReal (V_box * C_g * (r / ‖ζ‖) ^ j) := by
            rw [← ENNReal.ofReal_mul hVbox.le, hζ_eq]; congr 1; ring
    calc ∫⁻ Q in A, fQ Q ∂haarO (j + 1) + ∫⁻ Q in Aᶜ, fQ Q ∂haarO (j + 1)
        ≤ ENNReal.ofReal (K_w * C_cap * (2 * C₁) ^ j * (r / ‖ζ‖) ^ j) +
            ENNReal.ofReal (V_box * C_g * (r / ‖ζ‖) ^ j) :=
          add_le_add hpartA hpartAc
      _ = ENNReal.ofReal ((K_w * C_cap * (2 * C₁) ^ j + V_box * C_g) * (r / ‖ζ‖) ^ j) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C₂ * (r / ‖ζ‖) ^ j) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Step 3: Riesz `j`-energy of a Frostman measure with exponent `d > j` -/

private theorem frost_measure_singleton_eq_zero {d C : ℝ} (hd : 0 < d)
    (ρ : Measure (Z k (j + 1))) (hF : Frost ρ d C) (z : Z k (j + 1)) :
    ρ ({z} : Set (Z k (j + 1))) = 0 := by
  let C0 : ℝ := max C 0
  have hC0 : 0 ≤ C0 := le_max_right C 0
  let q : ℝ := ((2 : ℝ) ^ d)⁻¹
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hd)
  have hle : ∀ n : ℕ, ρ {z} ≤ ENNReal.ofReal (C0 * q ^ n) := fun n ↦ by
    have hsub : ({z} : Set (Z k (j + 1))) ⊆ Metric.closedBall z ((2 : ℝ)⁻¹ ^ n) := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, Metric.mem_closedBall, dist_self]
      positivity
    calc ρ {z}
        ≤ ρ (Metric.closedBall z ((2 : ℝ)⁻¹ ^ n)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ n) ^ d) := hF z ((2 : ℝ)⁻¹ ^ n) (by positivity)
      _ ≤ ENNReal.ofReal (C0 * q ^ n) := by
          apply ENNReal.ofReal_le_ofReal
          have hpow : ((2 : ℝ)⁻¹ ^ n) ^ d = q ^ n := by
            rw [← Real.rpow_natCast (2 : ℝ)⁻¹ n, ← Real.rpow_mul (by positivity), mul_comm,
              Real.rpow_mul (by positivity), Real.rpow_natCast ((2 : ℝ)⁻¹ ^ d) n,
              Real.inv_rpow (by positivity)]
          rw [hpow]
          exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C0 * q ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ C0 * q ^ n) atTop (𝓝 (C0 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul C0
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C0 * q ^ n)) atTop (𝓝 (ENNReal.ofReal (C0 * 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    simpa only [mul_zero, ENNReal.ofReal_zero] using h2
  have h0 : ρ {z} ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle
  exact le_antisymm h0 zero_le

private theorem riesz_energy_le (hj : 1 ≤ j) {d C R : ℝ} (hd : (j : ℝ) < d)
    (ρ : Measure (Z k (j + 1))) (hF : Frost ρ d C) (hsupp : ρ (Metric.closedBall 0 R)ᶜ = 0) :
    ∫⁻ z, ∫⁻ z' in ({z} : Set _)ᶜ, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ ∂ρ ≤
      ENNReal.ofReal ((max C 0 * (max R 1) ^ d) *
        (max C 0 * (max R 1) ^ d +
          (2 : ℝ) ^ j * max C 0 * (1 - (2 : ℝ) ^ j * ((2 : ℝ) ^ d)⁻¹)⁻¹)) := by
  let C0 : ℝ := max C 0
  have hC0 : 0 ≤ C0 := le_max_right C 0
  let R₁ : ℝ := max R 1
  have hR₁ : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hd_pos : 0 < d := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (j : ℝ)) hd
  let q : ℝ := (2 : ℝ) ^ j * ((2 : ℝ) ^ d)⁻¹
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    have h1 : (2 : ℝ) ^ (j : ℝ) < (2 : ℝ) ^ d := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hd
    rw [Real.rpow_natCast] at h1
    have h2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    simpa [q, div_eq_mul_inv] using (div_lt_one h2).mpr h1
  have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt
  have hmass : ρ Set.univ ≤ ENNReal.ofReal (C0 * R₁ ^ d) := by
    have hsub : Metric.closedBall (0 : Z k (j + 1)) R ⊆ Metric.closedBall 0 R₁ :=
      Metric.closedBall_subset_closedBall (le_max_left R 1)
    have hcompl0 : ρ (Metric.closedBall (0 : Z k (j + 1)) R₁)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsub) hsupp
    calc ρ Set.univ
        = ρ (Metric.closedBall 0 R₁) + ρ (Metric.closedBall 0 R₁)ᶜ :=
          (measure_add_measure_compl Metric.isClosed_closedBall.measurableSet).symm
      _ = ρ (Metric.closedBall 0 R₁) := by rw [hcompl0, add_zero]
      _ ≤ ENNReal.ofReal (C * R₁ ^ d) := hF 0 R₁ hR₁
      _ ≤ ENNReal.ofReal (C0 * R₁ ^ d) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  have hinner : ∀ z : Z k (j + 1),
      ∫⁻ z' in ({z} : Set _)ᶜ, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ ≤
        ENNReal.ofReal (C0 * R₁ ^ d + (2 : ℝ) ^ j * C0 * (1 - q)⁻¹) := fun z ↦ by
    let U_out : Set (Z k (j + 1)) := {z' | 1 ≤ ‖z - z'‖}
    let A : ℕ → Set (Z k (j + 1)) :=
      fun i ↦ {z' | (2 : ℝ)⁻¹ ^ (i + 1) ≤ ‖z - z'‖ ∧ ‖z - z'‖ < (2 : ℝ)⁻¹ ^ i}
    have hc_fn : Continuous fun z' : Z k (j + 1) ↦ ‖z - z'‖ :=
      continuous_norm.comp (continuous_const.sub continuous_id)
    have hU_meas : MeasurableSet U_out :=
      (isClosed_le continuous_const hc_fn).measurableSet
    have hA_meas : ∀ i : ℕ, MeasurableSet (A i) := fun i ↦
      (isClosed_le continuous_const hc_fn).measurableSet.inter
        (isOpen_lt hc_fn continuous_const).measurableSet
    have hcover : ({z} : Set (Z k (j + 1)))ᶜ ⊆ U_out ∪ ⋃ i : ℕ, A i := by
      intro z' hz'
      have hne : z - z' ≠ 0 := sub_ne_zero.mpr (Ne.symm (Set.mem_compl_singleton_iff.mp hz'))
      have hpos : 0 < ‖z - z'‖ := norm_pos_iff.mpr hne
      by_cases h1 : 1 ≤ ‖z - z'‖
      · exact Or.inl h1
      · push_neg at h1
        right
        rw [Set.mem_iUnion]
        have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) ≤ ‖z - z'‖ := by
          have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹)
            (by norm_num : (2 : ℝ)⁻¹ < 1)
          obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
          refine ⟨n, le_trans ?_ hn.le⟩
          rw [pow_succ]
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) n]
        classical
        refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
        cases hfind : Nat.find hex with
        | zero => simpa using h1
        | succ m =>
          have hmin := Nat.find_min hex (by omega : m < Nat.find hex)
          exact not_le.mp hmin
    have hout : ∫⁻ z' in U_out, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ ≤
        ENNReal.ofReal (C0 * R₁ ^ d) := by
      calc ∫⁻ z' in U_out, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ
          ≤ ∫⁻ _z' in U_out, (1 : ℝ≥0∞) ∂ρ := by
            refine setLIntegral_mono' hU_meas fun z' hz' ↦ ?_
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            exact inv_le_one_of_one_le₀ (one_le_pow₀ hz')
        _ = ρ U_out := by rw [setLIntegral_const, one_mul]
        _ ≤ ρ Set.univ := measure_mono (Set.subset_univ _)
        _ ≤ ENNReal.ofReal (C0 * R₁ ^ d) := hmass
    have hinn : ∫⁻ z' in ⋃ i : ℕ, A i, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ ≤
        ENNReal.ofReal ((2 : ℝ) ^ j * C0 * (1 - q)⁻¹) := by
      calc ∫⁻ z' in ⋃ i : ℕ, A i, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ
          ≤ ∑' i : ℕ, ∫⁻ z' in A i, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ :=
            lintegral_iUnion_le A _
        _ ≤ ∑' i : ℕ, ENNReal.ofReal ((2 : ℝ) ^ j * C0) * (ENNReal.ofReal q) ^ i := by
            refine ENNReal.tsum_le_tsum fun i ↦ ?_
            have hterm : ∫⁻ z' in A i, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ ≤
                ENNReal.ofReal ((2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ i) * ρ (A i) := by
              rw [← setLIntegral_const]
              refine setLIntegral_mono' (hA_meas i) fun z' hz' ↦ ?_
              apply ENNReal.ofReal_le_ofReal
              have h1 : (((2 : ℝ)⁻¹ ^ (i + 1)) ^ j)⁻¹ = (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ i := by
                rw [inv_pow, inv_pow, inv_inv, pow_succ, mul_pow, pow_right_comm]
                ring
              rw [← h1]
              exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hz'.1 j)
            have hmeas_Ai : ρ (A i) ≤ ENNReal.ofReal (C0 * (((2 : ℝ) ^ d)⁻¹) ^ i) := by
              have hsub : A i ⊆ Metric.closedBall z ((2 : ℝ)⁻¹ ^ i) := fun z' hz' ↦ by
                rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
                exact hz'.2.le
              calc ρ (A i)
                  ≤ ρ (Metric.closedBall z ((2 : ℝ)⁻¹ ^ i)) := measure_mono hsub
                _ ≤ ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ i) ^ d) :=
                    hF z ((2 : ℝ)⁻¹ ^ i) (by positivity)
                _ ≤ ENNReal.ofReal (C0 * (((2 : ℝ) ^ d)⁻¹) ^ i) := by
                    apply ENNReal.ofReal_le_ofReal
                    have hpow : ((2 : ℝ)⁻¹ ^ i) ^ d = (((2 : ℝ) ^ d)⁻¹) ^ i := by
                      rw [← Real.rpow_natCast (2 : ℝ)⁻¹ i, ← Real.rpow_mul (by positivity),
                        mul_comm, Real.rpow_mul (by positivity),
                        Real.rpow_natCast ((2 : ℝ)⁻¹ ^ d) i, Real.inv_rpow (by positivity)]
                    rw [hpow]
                    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
            calc ∫⁻ z' in A i, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ
                ≤ ENNReal.ofReal ((2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ i) *
                    ENNReal.ofReal (C0 * (((2 : ℝ) ^ d)⁻¹) ^ i) :=
                  le_trans hterm (by gcongr)
              _ = ENNReal.ofReal ((2 : ℝ) ^ j * C0 * q ^ i) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  simp only [q, mul_pow]
                  ring
              _ = ENNReal.ofReal ((2 : ℝ) ^ j * C0) * (ENNReal.ofReal q) ^ i := by
                  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq_nn]
        _ = ENNReal.ofReal ((2 : ℝ) ^ j * C0) * (1 - ENNReal.ofReal q)⁻¹ := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        _ = ENNReal.ofReal ((2 : ℝ) ^ j * C0 * (1 - q)⁻¹) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq_nn,
              ← ENNReal.ofReal_inv_of_pos h1mq, ← ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ z' in ({z} : Set _)ᶜ, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ
        ≤ ∫⁻ z' in U_out ∪ ⋃ i : ℕ, A i, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ :=
          lintegral_mono_set hcover
      _ ≤ ∫⁻ z' in U_out, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ +
            ∫⁻ z' in ⋃ i : ℕ, A i, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (C0 * R₁ ^ d) + ENNReal.ofReal ((2 : ℝ) ^ j * C0 * (1 - q)⁻¹) :=
          add_le_add hout hinn
      _ = ENNReal.ofReal (C0 * R₁ ^ d + (2 : ℝ) ^ j * C0 * (1 - q)⁻¹) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  calc ∫⁻ z, ∫⁻ z' in ({z} : Set _)ᶜ, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ ∂ρ
      ≤ ∫⁻ _z, ENNReal.ofReal (C0 * R₁ ^ d + (2 : ℝ) ^ j * C0 * (1 - q)⁻¹) ∂ρ :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (C0 * R₁ ^ d + (2 : ℝ) ^ j * C0 * (1 - q)⁻¹) * ρ Set.univ :=
        lintegral_const _
    _ ≤ ENNReal.ofReal (C0 * R₁ ^ d + (2 : ℝ) ^ j * C0 * (1 - q)⁻¹) *
          ENNReal.ofReal (C0 * R₁ ^ d) := by gcongr
    _ = ENNReal.ofReal ((C0 * R₁ ^ d) * (C0 * R₁ ^ d + (2 : ℝ) ^ j * C0 * (1 - q)⁻¹)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-! ### Main theorem -/

private theorem lintegral_swap_four {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) (σ : Measure δ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] [SigmaFinite σ]
    {K : α → β → γ → δ → ℝ≥0∞}
    (hK : Measurable fun p : ((α × β) × γ) × δ ↦ K p.1.1.1 p.1.1.2 p.1.2 p.2) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, K a b c d ∂σ ∂ρ ∂ν ∂μ =
      ∫⁻ c, ∫⁻ d, ∫⁻ a, ∫⁻ b, K a b c d ∂ν ∂μ ∂σ ∂ρ := by
  have hswap_b : ∀ a : α,
      ∫⁻ b, ∫⁻ c, ∫⁻ d, K a b c d ∂σ ∂ρ ∂ν =
        ∫⁻ c, ∫⁻ d, ∫⁻ b, K a b c d ∂ν ∂σ ∂ρ := fun a ↦ by
    have hm1 : Measurable fun p : (β × γ) × δ ↦ K a p.1.1 p.1.2 p.2 :=
      hK.comp (((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hm1' : AEMeasurable (Function.uncurry fun b c ↦ ∫⁻ d, K a b c d ∂σ) (ν.prod ρ) :=
      hm1.lintegral_prod_right'.aemeasurable
    rw [lintegral_lintegral_swap hm1']
    refine lintegral_congr fun c ↦ ?_
    have hm2 : AEMeasurable (Function.uncurry fun b d ↦ K a b c d) (ν.prod σ) :=
      (hK.comp (((measurable_const.prodMk measurable_fst).prodMk measurable_const).prodMk
        measurable_snd)).aemeasurable
    exact lintegral_lintegral_swap hm2
  have hKb : Measurable fun p : (α × γ) × δ ↦ ∫⁻ b, K p.1.1 b p.1.2 p.2 ∂ν := by
    have hm : Measurable fun p : ((α × γ) × δ) × β ↦ K p.1.1.1 p.2 p.1.1.2 p.1.2 :=
      hK.comp ((((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst))
    exact hm.lintegral_prod_right'
  have hKb' : AEMeasurable (Function.uncurry fun a c ↦ ∫⁻ d, ∫⁻ b, K a b c d ∂ν ∂σ) (μ.prod ρ) :=
    hKb.lintegral_prod_right'.aemeasurable
  rw [lintegral_congr (μ := μ) hswap_b, lintegral_lintegral_swap hKb']
  refine lintegral_congr fun c ↦ ?_
  have hm2 : AEMeasurable (Function.uncurry fun a d ↦ ∫⁻ b, K a b c d ∂ν) (μ.prod σ) :=
    (hKb.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
  exact lintegral_lintegral_swap hm2

private theorem lintegral_hypLin_swap {c r b₀ : ℝ} (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] :
    ∫⁻ Q, ∫⁻ w in box k j b₀, ∫⁻ z, ∫⁻ z',
      ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w (z - z')‖ ^ 2 / (2 * r ^ 2)))
      ∂ρ ∂ρ ∂volume ∂haarO (j + 1) =
    ∫⁻ z, ∫⁻ z', ∫⁻ Q, ∫⁻ w in box k j b₀,
      ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w (z - z')‖ ^ 2 / (2 * r ^ 2)))
      ∂volume ∂haarO (j + 1) ∂ρ ∂ρ :=
  lintegral_swap_four (haarO (j + 1)) ((volume : Measure (Mat k j)).restrict (box k j b₀)) ρ ρ
    (K := fun Q w z z' ↦ ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w (z - z')‖ ^ 2 / (2 * r ^ 2))))
    (measurable_hypLin_exp (k := k) (j := j) c r)

/-- Projected densities of the source are square integrable on average over hyperplanes. -/
theorem hypDensity_sq (hk : 1 ≤ k) (hj : 1 ≤ j) {d C R c b₀ : ℝ} (hd : (j : ℝ) < d) (hc : 0 < c)
    (hb : 0 < b₀) : ∃ C' : ℝ, ∀ (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ],
      Frost ρ d C → ρ (Metric.closedBall 0 R)ᶜ = 0 → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∫⁻ Q, ∫⁻ w in box k j b₀, ∫⁻ b : E j, ENNReal.ofReal (hypDensity c r Q w ρ b ^ 2) ∂volume
          ∂volume ∂haarO (j + 1) ≤ ENNReal.ofReal C' := by
  obtain ⟨C₂, hC₂_pos, hPhi⟩ := lintegral_haarO_box_exp_le (k := k) (j := j) hk hj hc hb
  let C_riesz : ℝ := (max C 0 * (max R 1) ^ d) *
    (max C 0 * (max R 1) ^ d +
      (2 : ℝ) ^ j * max C 0 * (1 - (2 : ℝ) ^ j * ((2 : ℝ) ^ d)⁻¹)⁻¹)
  let C' : ℝ := (Real.pi / (2 * c)) ^ ((j : ℝ) / 2) * C₂ * C_riesz
  refine ⟨C', fun ρ _ hF hsupp r hr _ ↦ ?_⟩
  have hd_pos : 0 < d := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (j : ℝ)) hd
  let K : Matrix.orthogonalGroup (Fin (j + 1)) ℝ → Mat k j → Z k (j + 1) → Z k (j + 1) → ℝ≥0∞ :=
    fun Q w z z' ↦ ENNReal.ofReal (Real.exp (-c * ‖hypLin Q w (z - z')‖ ^ 2 / (2 * r ^ 2)))
  have hstep1 : ∀ Q w, ∫⁻ b : E j, ENNReal.ofReal (hypDensity c r Q w ρ b ^ 2) ∂volume =
      ENNReal.ofReal ((Real.pi / (2 * c)) ^ ((j : ℝ) / 2) * (r ^ j)⁻¹) *
        ∫⁻ z, ∫⁻ z', K Q w z z' ∂ρ ∂ρ := fun Q w ↦ lintegral_hypDensity_sq hc hr Q w ρ
  simp_rw [hstep1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [show (∫⁻ Q, ∫⁻ w in box k j b₀, ∫⁻ z, ∫⁻ z', K Q w z z' ∂ρ ∂ρ ∂volume ∂haarO (j + 1)) =
      ∫⁻ z, ∫⁻ z', ∫⁻ Q, ∫⁻ w in box k j b₀, K Q w z z' ∂volume ∂haarO (j + 1) ∂ρ ∂ρ from
    lintegral_hypLin_swap ρ]
  have hdiag : ∀ z : Z k (j + 1),
      ∫⁻ z', ∫⁻ Q, ∫⁻ w in box k j b₀, K Q w z z' ∂volume ∂haarO (j + 1) ∂ρ ≤
        ENNReal.ofReal (C₂ * r ^ j) *
          ∫⁻ z' in ({z} : Set _)ᶜ, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ := fun z ↦ by
    have h0 := frost_measure_singleton_eq_zero hd_pos ρ hF z
    have hcompl :
        ∫⁻ z', ∫⁻ Q, ∫⁻ w in box k j b₀, K Q w z z' ∂volume ∂haarO (j + 1) ∂ρ =
          ∫⁻ z' in ({z} : Set _)ᶜ,
            ∫⁻ Q, ∫⁻ w in box k j b₀, K Q w z z' ∂volume ∂haarO (j + 1) ∂ρ := by
      rw [← lintegral_add_compl _ (measurableSet_singleton z),
        setLIntegral_measure_zero _ _ h0, zero_add]
    rw [hcompl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_singleton z).compl fun z' hz' ↦ ?_
    have hne : z - z' ≠ 0 := sub_ne_zero.mpr (Ne.symm (Set.mem_compl_singleton_iff.mp hz'))
    calc ∫⁻ Q, ∫⁻ w in box k j b₀, K Q w z z' ∂volume ∂haarO (j + 1)
        ≤ ENNReal.ofReal (C₂ * (r / ‖z - z'‖) ^ j) := hPhi (z - z') hne r hr
      _ = ENNReal.ofReal (C₂ * r ^ j) * ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [div_pow, div_eq_mul_inv]
          ring
  calc ENNReal.ofReal ((Real.pi / (2 * c)) ^ ((j : ℝ) / 2) * (r ^ j)⁻¹) *
          ∫⁻ z, ∫⁻ z', ∫⁻ Q, ∫⁻ w in box k j b₀, K Q w z z' ∂volume ∂haarO (j + 1) ∂ρ ∂ρ
      ≤ ENNReal.ofReal ((Real.pi / (2 * c)) ^ ((j : ℝ) / 2) * (r ^ j)⁻¹) *
          ∫⁻ z, ENNReal.ofReal (C₂ * r ^ j) *
            ∫⁻ z' in ({z} : Set _)ᶜ, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ ∂ρ :=
        mul_le_mul' le_rfl (lintegral_mono hdiag)
    _ = ENNReal.ofReal ((Real.pi / (2 * c)) ^ ((j : ℝ) / 2) * C₂) *
          ∫⁻ z, ∫⁻ z' in ({z} : Set _)ᶜ, ENNReal.ofReal ((‖z - z'‖ ^ j)⁻¹) ∂ρ ∂ρ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hrj : r ^ j ≠ 0 := pow_ne_zero j hr.ne'
        field_simp [hrj] <;> ring
    _ ≤ ENNReal.ofReal ((Real.pi / (2 * c)) ^ ((j : ℝ) / 2) * C₂) *
          ENNReal.ofReal C_riesz :=
        mul_le_mul' le_rfl (riesz_energy_le hj hd ρ hF hsupp)
    _ = ENNReal.ofReal C' := by
        rw [← ENNReal.ofReal_mul (by positivity)]

end KPlane
