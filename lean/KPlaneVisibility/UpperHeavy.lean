-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LineDefs
public import KPlaneVisibility.BoxTheorem

/-!
# Heavy cubes of the conditional averages

Theorem 1.2 for lines bounds the dimension of the set that carries the conditional average.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-- The points of `K` that are unique in their fiber of `quot w v`. -/
private def lineSing (w : E l) (v : E m) (K : Set (Z (l + 1) m)) : Set (Z (l + 1) m) :=
  {z | z ∈ K ∧ ∀ z' ∈ K, quot w v z' = quot w v z → z' = z}

/-- Coordinate reordering `Z (l + 1) m ≃L[ℝ] Z 1 (l + m)` sending `z` to
`((z.1 0), (z.1 1..l, z.2))`. -/
private noncomputable def reorderL (l m : ℕ) : Z (l + 1) m ≃L[ℝ] Z 1 (l + m) :=
  { toFun := fun z =>
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm
          (fun _ => EuclideanSpace.equiv (Fin (l + 1)) ℝ z.1 0),
       (EuclideanSpace.equiv (Fin (l + m)) ℝ).symm fun i =>
          Sum.elim (fun a : Fin l => EuclideanSpace.equiv (Fin (l + 1)) ℝ z.1 a.succ)
            (EuclideanSpace.equiv (Fin m) ℝ z.2) ((@finSumFinEquiv l m).symm i))
    invFun := fun y =>
      ((EuclideanSpace.equiv (Fin (l + 1)) ℝ).symm
          (Fin.cons (EuclideanSpace.equiv (Fin 1) ℝ y.1 0)
            (fun a : Fin l =>
              EuclideanSpace.equiv (Fin (l + m)) ℝ y.2 (@finSumFinEquiv l m (Sum.inl a)))),
       (EuclideanSpace.equiv (Fin m) ℝ).symm fun b =>
          EuclideanSpace.equiv (Fin (l + m)) ℝ y.2 (@finSumFinEquiv l m (Sum.inr b)))
    map_add' := fun z w => by
      refine Prod.ext ?_ ?_
      · apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
        funext _
        simp [Prod.fst_add]
      · apply (EuclideanSpace.equiv (Fin (l + m)) ℝ).injective
        funext i
        dsimp only
        simp only [Prod.snd_add, map_add, ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply]
        cases (@finSumFinEquiv l m).symm i <;> simp [Prod.fst_add, Prod.snd_add]
    map_smul' := fun c z => by
      refine Prod.ext ?_ ?_
      · apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
        funext _
        simp [Prod.smul_fst]
      · apply (EuclideanSpace.equiv (Fin (l + m)) ℝ).injective
        funext i
        dsimp only
        simp only [Prod.smul_snd, RingHom.id_apply, map_smul,
          ContinuousLinearEquiv.apply_symm_apply, Pi.smul_apply]
        cases (@finSumFinEquiv l m).symm i <;> simp [Prod.smul_fst, Prod.smul_snd]
    left_inv := fun z => by
      refine Prod.ext ?_ ?_
      · apply (EuclideanSpace.equiv (Fin (l + 1)) ℝ).injective
        funext i
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        refine Fin.cases ?_ ?_ i
        · simp
        · intro a
          simp
      · apply (EuclideanSpace.equiv (Fin m) ℝ).injective
        funext b
        simp
    right_inv := fun y => by
      refine Prod.ext ?_ ?_
      · apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp
      · apply (EuclideanSpace.equiv (Fin (l + m)) ℝ).injective
        funext i
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        cases h : (@finSumFinEquiv l m).symm i with
        | inl a =>
          simp only [Sum.elim_inl, ContinuousLinearEquiv.apply_symm_apply, Fin.cons_succ]
          have h' : @finSumFinEquiv l m (Sum.inl a) = i := by
            rw [← h, Equiv.apply_symm_apply]
          rw [h']
        | inr b =>
          simp only [Sum.elim_inr, ContinuousLinearEquiv.apply_symm_apply]
          have h' : @finSumFinEquiv l m (Sum.inr b) = i := by
            rw [← h, Equiv.apply_symm_apply]
          rw [h']
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_
      · exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
          (continuous_pi fun _ =>
            (continuous_apply (0 : Fin (l + 1))).comp
              ((EuclideanSpace.equiv (Fin (l + 1)) ℝ).continuous.comp continuous_fst))
      · refine (EuclideanSpace.equiv (Fin (l + m)) ℝ).symm.continuous.comp
          (continuous_pi fun i => ?_)
        cases (@finSumFinEquiv l m).symm i with
        | inl a =>
          exact (continuous_apply a.succ).comp
            ((EuclideanSpace.equiv (Fin (l + 1)) ℝ).continuous.comp continuous_fst)
        | inr b =>
          exact (continuous_apply b).comp
            ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_snd)
    continuous_invFun := by
      refine Continuous.prodMk ?_ ?_
      · refine (EuclideanSpace.equiv (Fin (l + 1)) ℝ).symm.continuous.comp
          (continuous_pi fun i => ?_)
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
          exact (continuous_apply (0 : Fin 1)).comp
            ((EuclideanSpace.equiv (Fin 1) ℝ).continuous.comp continuous_fst)
        · intro a
          simp only [Fin.cons_succ]
          exact (continuous_apply (@finSumFinEquiv l m (Sum.inl a))).comp
            ((EuclideanSpace.equiv (Fin (l + m)) ℝ).continuous.comp continuous_snd)
      · exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
          (continuous_pi fun b =>
            (continuous_apply (@finSumFinEquiv l m (Sum.inr b))).comp
              ((EuclideanSpace.equiv (Fin (l + m)) ℝ).continuous.comp continuous_snd)) }

/-- `reorderL` preserves Hausdorff dimension. -/
private lemma dimH_image_reorderL (S : Set (Z (l + 1) m)) :
    dimH (reorderL l m '' S) = dimH S := by
  refine le_antisymm
    ((reorderL l m : Z (l + 1) m →L[ℝ] Z 1 (l + m)).lipschitz.dimH_image_le S) ?_
  have h := ((reorderL l m).symm : Z 1 (l + m) →L[ℝ] Z (l + 1) m).lipschitz.dimH_image_le
    (reorderL l m '' S)
  have heq : ((reorderL l m).symm : Z 1 (l + m) →L[ℝ] Z (l + 1) m) '' (reorderL l m '' S) = S := by
    ext z
    simp only [Set.mem_image, ContinuousLinearEquiv.coe_coe]
    exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw,
      fun hz => ⟨reorderL l m z, ⟨z, hz, rfl⟩, (reorderL l m).symm_apply_apply z⟩⟩
  rwa [heq] at h

/-- Continuous linear equivalence between `E l × E m` and single-column `(l + m) × 1` arrays. -/
private noncomputable def toMatAux (l m : ℕ) :
    (E l × E m) ≃L[ℝ] (Fin (l + m) → Fin 1 → ℝ) :=
  { toFun := fun p i _ =>
      Sum.elim (EuclideanSpace.equiv (Fin l) ℝ p.1) (EuclideanSpace.equiv (Fin m) ℝ p.2)
        ((@finSumFinEquiv l m).symm i)
    invFun := fun A =>
      ((EuclideanSpace.equiv (Fin l) ℝ).symm fun a => A (@finSumFinEquiv l m (Sum.inl a)) 0,
       (EuclideanSpace.equiv (Fin m) ℝ).symm fun b => A (@finSumFinEquiv l m (Sum.inr b)) 0)
    map_add' := fun p q => by
      funext i c
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]
      cases (@finSumFinEquiv l m).symm i <;> simp
    map_smul' := fun r p => by
      funext i c
      simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul]
      cases (@finSumFinEquiv l m).symm i <;> simp
    left_inv := fun p => by
      refine Prod.ext ?_ ?_
      · apply (EuclideanSpace.equiv (Fin l) ℝ).injective
        funext a
        simp
      · apply (EuclideanSpace.equiv (Fin m) ℝ).injective
        funext b
        simp
    right_inv := fun A => by
      funext i c
      have hc : c = 0 := Subsingleton.elim c 0
      subst hc
      dsimp only
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      cases h : (@finSumFinEquiv l m).symm i with
      | inl a =>
        simp only [Sum.elim_inl]
        have h' : @finSumFinEquiv l m (Sum.inl a) = i := by
          rw [← h, Equiv.apply_symm_apply]
        rw [h']
      | inr b =>
        simp only [Sum.elim_inr]
        have h' : @finSumFinEquiv l m (Sum.inr b) = i := by
          rw [← h, Equiv.apply_symm_apply]
        rw [h']
    continuous_toFun := by
      refine continuous_pi fun i => continuous_pi fun _ => ?_
      cases (@finSumFinEquiv l m).symm i with
      | inl a =>
        exact (continuous_apply a).comp
          ((EuclideanSpace.equiv (Fin l) ℝ).continuous.comp continuous_fst)
      | inr b =>
        exact (continuous_apply b).comp
          ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_snd)
    continuous_invFun := by
      refine Continuous.prodMk ?_ ?_
      · exact (EuclideanSpace.equiv (Fin l) ℝ).symm.continuous.comp
          (continuous_pi fun a =>
            (continuous_apply (0 : Fin 1)).comp
              (continuous_apply (@finSumFinEquiv l m (Sum.inl a))))
      · exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
          (continuous_pi fun b =>
            (continuous_apply (0 : Fin 1)).comp
              (continuous_apply (@finSumFinEquiv l m (Sum.inr b)))) }

/-- View `(w, v) : E l × E m` as a single-column matrix in `Mat 1 (l + m)`. -/
private noncomputable def toMat (p : E l × E m) : Mat 1 (l + m) :=
  Matrix.of (toMatAux l m p)

/-- Left-translation invariance of a product of left-invariant sigma-finite measures. -/
private lemma map_add_left_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace α] [TopologicalSpace β] [Add α] [Add β]
    [ContinuousAdd α] [ContinuousAdd β] [BorelSpace α] [BorelSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] (a : α × β) :
    Measure.map (a + ·) (μ.prod ν) = μ.prod ν := by
  have hval : ∀ s t, MeasurableSet s → MeasurableSet t →
      (Measure.map (a + ·) (μ.prod ν)) (s ×ˢ t) = μ s * ν t := by
    intro s t hs ht
    have hmeas : Measurable (fun p : α × β => a + p) :=
      ((continuous_const_add a.1).measurable.comp measurable_fst).prodMk
        ((continuous_const_add a.2).measurable.comp measurable_snd)
    rw [Measure.map_apply hmeas (hs.prod ht)]
    have hpre : (fun p : α × β => a + p) ⁻¹' (s ×ˢ t) =
        ((fun x => a.1 + x) ⁻¹' s) ×ˢ ((fun y => a.2 + y) ⁻¹' t) := by
      ext ⟨x, y⟩
      simp
    rw [hpre, Measure.prod_prod,
      ← Measure.map_apply (continuous_const_add a.1).measurable hs,
      ← Measure.map_apply (continuous_const_add a.2).measurable ht,
      map_add_left_eq_self, map_add_left_eq_self]
  first | exact Measure.prod_eq hval | exact (Measure.prod_eq hval).symm

/-- Left-translation invariance of a finite product measure. -/
private lemma isAddLeftInvariant_pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, MeasurableSpace (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Add (G i)]
    [∀ i, ContinuousAdd (G i)] [∀ i, BorelSpace (G i)]
    (μ : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsAddLeftInvariant] :
    (Measure.pi μ).IsAddLeftInvariant := by
  refine ⟨fun x => ?_⟩
  have hval : ∀ s : ∀ i, Set (G i), (∀ i, MeasurableSet (s i)) →
      (Measure.map (x + ·) (Measure.pi μ)) (Set.univ.pi s) = ∏ i, μ i (s i) := by
    intro s hs
    have hmeas : Measurable (fun y : ∀ i, G i => x + y) :=
      measurable_pi_lambda fun i =>
        (continuous_const_add (x i)).measurable.comp (measurable_pi_apply i)
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun y : ∀ i, G i => x + y) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => (fun z => x i + z) ⁻¹' s i := by
      ext y
      simp
    rw [hpre, Measure.pi_pi]
    congr 1
    funext i
    rw [← Measure.map_apply (continuous_const_add (x i)).measurable (hs i),
      map_add_left_eq_self]
  first | exact Measure.pi_eq hval | exact (Measure.pi_eq hval).symm

/-- Almost-everywhere properties on `Mat 1 (l + m)` pull back along `toMat`. -/
private lemma ae_comp_toMat (P : Mat 1 (l + m) → Prop) (hP : ∀ᵐ A : Mat 1 (l + m), P A) :
    ∀ᵐ p : E l × E m, P (toMat p) := by
  let e := toMatAux l m
  let μ : Measure (Fin (l + m) → Fin 1 → ℝ) := (volume : Measure (E l × E m)).map e
  haveI : (volume : Measure (E l × E m)).IsAddLeftInvariant :=
    ⟨fun a => map_add_left_prod (volume : Measure (E l)) (volume : Measure (E m)) a⟩
  haveI : (volume : Measure (Fin 1 → ℝ)).IsAddLeftInvariant :=
    isAddLeftInvariant_pi (fun _ : Fin 1 => (volume : Measure ℝ))
  haveI : (volume : Measure (Fin (l + m) → Fin 1 → ℝ)).IsAddLeftInvariant :=
    isAddLeftInvariant_pi (fun _ : Fin (l + m) => (volume : Measure (Fin 1 → ℝ)))
  haveI : Measure.IsOpenPosMeasure (volume : Measure (Fin (l + m) → Fin 1 → ℝ)) := ⟨fun U hU hne => by
    rcases hne with ⟨x, hx⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    let B : Set (Fin (l + m) → Fin 1 → ℝ) :=
      Set.univ.pi fun i => Set.univ.pi fun j => Set.Ioo (x i j - ε / 2) (x i j + ε / 2)
    have hBsub : B ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [dist_pi_lt_iff hε]
      intro j
      have hij := hy i (Set.mem_univ i) j (Set.mem_univ j)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hij.1, hij.2]
    have hBne : (volume : Measure (Fin (l + m) → Fin 1 → ℝ)) B ≠ 0 := by
      change Measure.pi (fun _ : Fin (l + m) =>
        Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ))) B ≠ 0
      rw [Measure.pi_pi, Finset.prod_ne_zero_iff]
      intro i _
      rw [Measure.pi_pi, Finset.prod_ne_zero_iff]
      intro j _
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact fun hU0 => hBne (measure_mono_null hBsub hU0)⟩
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin (l + m) → Fin 1 → ℝ)) := {}
  have hinv : Measure.IsAddLeftInvariant μ := ⟨fun x => by
    rw [Measure.map_map (continuous_const_add x).measurable e.continuous.measurable]
    have hcomp : (fun y => x + y) ∘ ⇑e = ⇑e ∘ (fun p => e.symm x + p) := by
      funext p
      simp [Function.comp_def, map_add]
    rw [hcomp, ← Measure.map_map e.continuous.measurable
      (continuous_const_add (e.symm x)).measurable, map_add_left_eq_self]⟩
  have hfin : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => by
    rw [Measure.map_apply e.continuous.measurable hK.isClosed.measurableSet]
    have hpre : e ⁻¹' K = e.symm '' K := by
      ext p
      exact ⟨fun hp => ⟨e p, hp, e.symm_apply_apply p⟩,
        by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [hpre]
    exact (hK.image e.symm.continuous).measure_lt_top⟩
  have hop : Measure.IsOpenPosMeasure μ := ⟨fun U hU hne => by
    rw [Measure.map_apply e.continuous.measurable hU.measurableSet]
    exact (hU.preimage e.continuous).measure_ne_zero volume
      (let ⟨y, hy⟩ := hne; ⟨e.symm y, by simpa using hy⟩)⟩
  have hhaar : Measure.IsAddHaarMeasure μ := {}
  have hsmul := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure (Fin (l + m) → Fin 1 → ℝ))
  have hP' : (volume : Measure (Fin (l + m) → Fin 1 → ℝ)) {A | ¬ P (Matrix.of A)} = 0 :=
    ae_iff.mp (show ∀ᵐ A ∂(volume : Measure (Fin (l + m) → Fin 1 → ℝ)), P (Matrix.of A) from hP)
  let N := toMeasurable (volume : Measure (Fin (l + m) → Fin 1 → ℝ)) {A | ¬ P (Matrix.of A)}
  have hNzero : (volume : Measure (Fin (l + m) → Fin 1 → ℝ)) N = 0 := by
    dsimp only [N]
    rw [measure_toMeasurable]
    exact hP'
  have hμN : μ N = 0 := by
    rw [hsmul, Measure.smul_apply, hNzero, smul_zero]
  rw [Measure.map_apply e.continuous.measurable (measurableSet_toMeasurable _ _)] at hμN
  have hsub : {p : E l × E m | ¬ P (toMat p)} ⊆ e ⁻¹' N := fun p hp =>
    subset_toMeasurable (volume : Measure (Fin (l + m) → Fin 1 → ℝ)) {A | ¬ P (Matrix.of A)} hp
  exact ae_iff.mpr (measure_mono_null hsub hμN)

/-- Coordinate formula for `Matrix.toEuclideanLin`. -/
private lemma toEuclideanLin_apply_coord {k n : ℕ} (A : Mat k n) (x : E k) (i : Fin n) :
    Matrix.toEuclideanLin A x i = ∑ j : Fin k, A i j * x j := by
  first
  | rfl
  | have h : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equivFun (Matrix.toEuclideanLin A x) =
        A.mulVec ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.equivFun x) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply]
      simp
    simpa [Module.Basis.equivFun_apply, Matrix.mulVec, dotProduct] using congrFun h i

/-- The coordinates of `PA (toMat (w, v)) (reorderL l m z)` are those of `quot w v z`. -/
private lemma PA_toMat_reorderL_coord (w : E l) (v : E m) (z : Z (l + 1) m) (i : Fin (l + m)) :
    PA (toMat (w, v)) (reorderL l m z) i =
      Sum.elim (fun a : Fin l => (quot w v z).1 a) (fun b : Fin m => (quot w v z).2 b)
        ((@finSumFinEquiv l m).symm i) := by
  rw [PA, PiLp.sub_apply, toEuclideanLin_apply_coord, Fin.sum_univ_one]
  simp only [reorderL, toMat, toMatAux, quot, ContinuousLinearEquiv.coe_mk,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change (Sum.elim (fun a : Fin l => z.1 a.succ) (fun b : Fin m => z.2 b)
      ((@finSumFinEquiv l m).symm i)) -
    (Sum.elim (fun a : Fin l => w a) (fun b : Fin m => v b)
      ((@finSumFinEquiv l m).symm i)) * z.1 0 = _
  cases (@finSumFinEquiv l m).symm i with
  | inl a =>
    simp only [Sum.elim_inl]
    ring
  | inr b =>
    simp only [Sum.elim_inr]
    ring

/-- Equality of `PA (toMat (w, v))` after reordering is equivalent to equality of `quot w v`. -/
private lemma PA_toMat_reorderL_eq_iff (w : E l) (v : E m) (z' z : Z (l + 1) m) :
    PA (toMat (w, v)) (reorderL l m z') = PA (toMat (w, v)) (reorderL l m z) ↔
      quot w v z' = quot w v z := by
  constructor
  · intro h
    refine Prod.ext ?_ ?_
    · apply (EuclideanSpace.equiv (Fin l) ℝ).injective
      funext a
      have hi := congr_arg (fun y : E (l + m) => y (@finSumFinEquiv l m (Sum.inl a))) h
      rw [PA_toMat_reorderL_coord, PA_toMat_reorderL_coord] at hi
      simpa using hi
    · apply (EuclideanSpace.equiv (Fin m) ℝ).injective
      funext b
      have hi := congr_arg (fun y : E (l + m) => y (@finSumFinEquiv l m (Sum.inr b))) h
      rw [PA_toMat_reorderL_coord, PA_toMat_reorderL_coord] at hi
      simpa using hi
  · intro h
    apply (EuclideanSpace.equiv (Fin (l + m)) ℝ).injective
    funext i
    change PA (toMat (w, v)) (reorderL l m z') i = PA (toMat (w, v)) (reorderL l m z) i
    rw [PA_toMat_reorderL_coord, PA_toMat_reorderL_coord, h]

/-- Reordering identifies `lineSing w v K` with `sing (toMat (w, v)) (reorderL l m '' K)`. -/
private lemma reorderL_image_lineSing (w : E l) (v : E m) (K : Set (Z (l + 1) m)) :
    reorderL l m '' lineSing w v K = sing (toMat (w, v)) (reorderL l m '' K) := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzK, huniq⟩, rfl⟩
    refine ⟨⟨z, hzK, rfl⟩, ?_⟩
    rintro y' ⟨z', hz'K, rfl⟩ hPA
    rw [huniq z' hz'K ((PA_toMat_reorderL_eq_iff w v z' z).mp hPA)]
  · rintro ⟨⟨z, hzK, rfl⟩, huniq⟩
    refine ⟨z, ⟨hzK, fun z' hz'K hq => ?_⟩, rfl⟩
    have hPA := (PA_toMat_reorderL_eq_iff w v z' z).mpr hq
    exact (reorderL l m).injective (huniq (reorderL l m z') ⟨z', hz'K, rfl⟩ hPA)

/-- Every compact set in `Z k n` satisfies `BoxCount` with ambient dimension `k + n`. -/
private lemma boxCount_of_isCompact {k n : ℕ} {K : Set (Z k n)} (hK : IsCompact K) :
    BoxCount K ((k + n : ℕ) : ℝ) := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  set R : ℕ := max 1 ⌈R0⌉₊
  have hR_bound : ∀ z ∈ K, ‖z‖ ≤ (R : ℝ) := by
    intro z hz
    have h1 : dist z 0 ≤ R0 := Metric.mem_closedBall.mp (hR0 hz)
    rw [dist_zero_right] at h1
    exact h1.trans ((Nat.le_ceil R0).trans (Nat.cast_le.mpr (le_max_right 1 ⌈R0⌉₊)))
  refine ⟨((2 * R + 1 : ℕ) : ℝ) ^ (k + n), fun j => ?_⟩
  set N : ℤ := ((2 ^ j * R : ℕ) : ℤ)
  set S : Finset ((Fin k → ℤ) × (Fin n → ℤ)) :=
    (Fintype.piFinset fun _ : Fin k => Finset.Icc (-N) N) ×ˢ
      (Fintype.piFinset fun _ : Fin n => Finset.Icc (-N) N)
  have hsub : cell j '' K ⊆ (S : Set ((Fin k → ℤ) × (Fin n → ℤ))) := by
    rintro _ ⟨z, hzK, rfl⟩
    have hz : ‖z‖ ≤ (R : ℝ) := hR_bound z hzK
    rw [Prod.norm_def] at hz
    have h2j : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
    rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · intro i
      have hcoord : |z.1 i| ≤ (R : ℝ) := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le z.1 i).trans ((le_max_left _ _).trans hz)
      have ⟨hlo, hhi⟩ := abs_le.mp hcoord
      have hlo' : ((-N : ℤ) : ℝ) ≤ (2 : ℝ) ^ j * z.1 i := by
        have : -((2 : ℝ) ^ j * (R : ℝ)) ≤ (2 : ℝ) ^ j * z.1 i := by nlinarith
        simpa [N] using this
      have hhi' : (2 : ℝ) ^ j * z.1 i ≤ (N : ℝ) := by
        have : (2 : ℝ) ^ j * z.1 i ≤ (2 : ℝ) ^ j * (R : ℝ) := by nlinarith
        simpa [N] using this
      exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr hlo',
        (Int.floor_mono hhi').trans_eq (Int.floor_intCast N)⟩
    · intro i
      have hcoord : |z.2 i| ≤ (R : ℝ) := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le z.2 i).trans ((le_max_right _ _).trans hz)
      have ⟨hlo, hhi⟩ := abs_le.mp hcoord
      have hlo' : ((-N : ℤ) : ℝ) ≤ (2 : ℝ) ^ j * z.2 i := by
        have : -((2 : ℝ) ^ j * (R : ℝ)) ≤ (2 : ℝ) ^ j * z.2 i := by nlinarith
        simpa [N] using this
      have hhi' : (2 : ℝ) ^ j * z.2 i ≤ (N : ℝ) := by
        have : (2 : ℝ) ^ j * z.2 i ≤ (2 : ℝ) ^ j * (R : ℝ) := by nlinarith
        simpa [N] using this
      exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr hlo',
        (Int.floor_mono hhi').trans_eq (Int.floor_intCast N)⟩
  refine ⟨S.finite_toSet.subset hsub, ?_⟩
  have hcard_le : (cell j '' K).ncard ≤ S.card := by
    simpa using Set.ncard_le_ncard hsub S.finite_toSet
  have hIcc : (Finset.Icc (-N) N).card = 2 * (2 ^ j * R) + 1 := by
    rw [Int.card_Icc]
    have hcalc : N + 1 - -N = ((2 * (2 ^ j * R) + 1 : ℕ) : ℤ) := by
      simp only [N]
      push_cast
      ring
    rw [hcalc, Int.toNat_natCast]
  have hScard : S.card = (2 * (2 ^ j * R) + 1) ^ (k + n) := by
    simp [S, Finset.card_product, Fintype.card_piFinset, hIcc, pow_add]
  have hbase : (2 * (2 ^ j * R) + 1 : ℕ) ≤ (2 * R + 1) * 2 ^ j := by
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    nlinarith
  have hle_nat : (cell j '' K).ncard ≤ ((2 * R + 1) * 2 ^ j) ^ (k + n) :=
    hcard_le.trans (hScard.le.trans (Nat.pow_le_pow_left hbase (k + n)))
  calc ((cell j '' K).ncard : ℝ)
      ≤ ((((2 * R + 1) * 2 ^ j) ^ (k + n) : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
    _ = ((2 * R + 1 : ℕ) : ℝ) ^ (k + n) * ((2 : ℝ) ^ j) ^ (k + n) := by
        push_cast
        rw [mul_pow]
    _ = ((2 * R + 1 : ℕ) : ℝ) ^ (k + n) * (2 : ℝ) ^ ((j : ℝ) * ((k + n : ℕ) : ℝ)) := by
        congr 1
        rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]

/-- Step 1: For a.e. `(w, v)`, `dimH (lineSing w v K) ≤ ofReal (l + 1 + m - 1 / 2)`. -/
private lemma ae_dimH_lineSing (hl : 1 ≤ l) (hm : 1 ≤ m) {K : Set (Z (l + 1) m)}
    (hK : IsCompact K) :
    ∀ᵐ p : E l × E m, dimH (lineSing p.1 p.2 K) ≤ ENNReal.ofReal ((l : ℝ) + 1 + m - 1 / 2) := by
  have hK' : IsCompact (reorderL l m '' K) := hK.image (reorderL l m).continuous
  have hlm : 1 ≤ l + m := by omega
  have hD : BoxCount (reorderL l m '' K) ((1 + (l + m) : ℕ) : ℝ) :=
    boxCount_of_isCompact hK'
  have hDm : ((l + m : ℕ) : ℝ) < ((1 + (l + m) : ℕ) : ℝ) := by
    push_cast
    linarith
  have hbox := box_theorem (le_rfl : 1 ≤ 1) hlm hK' hDm hD
  have hbox' := ae_comp_toMat
    (fun A => dimH (sing A (reorderL l m '' K)) ≤
      ENNReal.ofReal ((((l + m : ℕ) : ℝ) + ((1 + (l + m) : ℕ) : ℝ)) / 2)) hbox
  filter_upwards [hbox'] with p hp
  have hdim : dimH (lineSing p.1 p.2 K) = dimH (sing (toMat p) (reorderL l m '' K)) := by
    rw [← dimH_image_reorderL, reorderL_image_lineSing]
  rw [hdim]
  have heq : (((l + m : ℕ) : ℝ) + ((1 + (l + m) : ℕ) : ℝ)) / 2 =
      (l : ℝ) + 1 + m - 1 / 2 := by
    push_cast
    ring
  rwa [heq] at hp

/-- `lineSing w v K` is Borel measurable when `K` is compact. -/
private lemma measurableSet_lineSing {K : Set (Z (l + 1) m)} (hK : IsCompact K)
    (w : E l) (v : E m) : MeasurableSet (lineSing w v K) := by
  have hsing := measurableSet_sing (hK.image (reorderL l m).continuous) (toMat (w, v))
  have hpre : lineSing w v K =
      (reorderL l m) ⁻¹' sing (toMat (w, v)) (reorderL l m '' K) := by
    rw [← reorderL_image_lineSing]
    ext z
    simp
  rw [hpre]
  exact hsing.preimage (reorderL l m).continuous.measurable

/-- Every singleton section of `joinA w v B` lies inside `lineSing w v K`. -/
private lemma sing_joinA_subset_lineSing (w : E l) (v : E m) (B : Mat l m)
    (K : Set (Z (l + 1) m)) : sing (joinA w v B) K ⊆ lineSing w v K := by
  rintro z ⟨hzK, huniq⟩
  refine ⟨hzK, fun z' hz'K hq => huniq z' hz'K ?_⟩
  rw [← PA_quot w v B z', ← PA_quot w v B z, hq]

/-- Measurability of `B ↦ σ (joinA w v B)`. -/
private lemma measurable_sigma_joinA
    (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)) (w : E l) (v : E m) :
    Measurable fun B : Mat l m => σ (joinA w v B) :=
  σ.measurable.comp
    (measurable_joinA.comp ((measurable_const (a := (w, v))).prodMk measurable_id))

/-- Step 2: `fiberM σ w v` is carried by `lineSing w v K`. -/
private lemma fiberM_lineSing_compl {K : Set (Z (l + 1) m)} (hK : IsCompact K) {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (w : E l) (v : E m) : fiberM σ w v (lineSing w v K)ᶜ = 0 := by
  rw [fiberM, Measure.bind_apply (measurableSet_lineSing hK w v).compl
    (measurable_sigma_joinA σ w v).aemeasurable]
  have hzero : ∀ B : Mat l m, σ (joinA w v B) (lineSing w v K)ᶜ = 0 := by
    intro B
    obtain ⟨F, _, hFsub, hFzero⟩ := hσ.carrier (joinA w v B)
    have hcompl : (lineSing w v K)ᶜ ⊆ Fᶜ :=
      Set.compl_subset_compl.mpr (hFsub.trans (sing_joinA_subset_lineSing w v B K))
    exact measure_mono_null hcompl hFzero
  simp [hzero]

/-- Step 3: `fiberM σ w v` is a finite measure for every `(w, v)`. -/
private lemma isFiniteMeasure_fiberM {K : Set (Z (l + 1) m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (w : E l) (v : E m) : IsFiniteMeasure (fiberM σ w v) := by
  refine ⟨?_⟩
  rw [fiberM, Measure.bind_apply MeasurableSet.univ (measurable_sigma_joinA σ w v).aemeasurable]
  have hbox_eq : (box l m 1 : Set (Fin m → Fin l → ℝ)) =
      Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin l => Set.Icc (-1 : ℝ) 1 := by
    ext B
    constructor
    · intro hB i _ j _
      exact Set.mem_Icc.mpr (abs_le.mp (hB i j))
    · intro hB i j
      exact abs_le.mpr (Set.mem_Icc.mp (hB i (Set.mem_univ i) j (Set.mem_univ j)))
  have hbox_meas : MeasurableSet (box l m 1) := by
    change MeasurableSet (box l m 1 : Set (Fin m → Fin l → ℝ))
    rw [hbox_eq]
    exact MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbox_compact : IsCompact
      (Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin l => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hbox_vol : (volume : Measure (Mat l m)) (box l m 1) < ⊤ := by
    change (volume : Measure (Fin m → Fin l → ℝ)) (box l m 1) < ⊤
    rw [hbox_eq]
    exact hbox_compact.measure_lt_top
  refine lt_of_le_of_lt ?_ hbox_vol
  calc ∫⁻ B : Mat l m, σ (joinA w v B) univ
      ≤ ∫⁻ B : Mat l m, (box l m 1).indicator (fun _ => (1 : ℝ≥0∞)) B := by
        refine lintegral_mono fun B => ?_
        by_cases hB : B ∈ box l m 1
        · simpa [Set.indicator, hB] using hσ.mass_le (joinA w v B)
        · have hnot : joinA w v B ∉ box (l + 1) m 1 := by
            intro hmem
            apply hB
            intro i j
            simpa [joinA] using hmem i j.succ
          simp [Set.indicator, hB, hσ.chart _ hnot]
    _ = volume (box l m 1) := by
        rw [lintegral_indicator hbox_meas, setLIntegral_const, one_mul]

/-- Each dyadic cube `cube j c` is Borel measurable. -/
private lemma measurableSet_cube {k n : ℕ} (j : ℕ) (c : (Fin k → ℤ) × (Fin n → ℤ)) :
    MeasurableSet (cube j c) := by
  have heq : cube j c =
      (⋂ i : Fin k, (fun z : Z k n => (2 : ℝ) ^ j * z.1 i) ⁻¹'
        Set.Ico (c.1 i : ℝ) ((c.1 i : ℝ) + 1)) ∩
      (⋂ i : Fin n, (fun z : Z k n => (2 : ℝ) ^ j * z.2 i) ⁻¹'
        Set.Ico (c.2 i : ℝ) ((c.2 i : ℝ) + 1)) := by
    ext z
    simp [cube, cell, Prod.ext_iff, funext_iff, Int.floor_eq_iff]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i => measurableSet_Ico.preimage ?_
    exact (continuous_const.mul ((continuous_apply i).comp
      ((EuclideanSpace.equiv (Fin k) ℝ).continuous.comp continuous_fst))).measurable
  · refine MeasurableSet.iInter fun i => measurableSet_Ico.preimage ?_
    exact (continuous_const.mul ((continuous_apply i).comp
      ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_snd))).measurable

/-- The set `heavy μ j q` is Borel measurable. -/
private lemma measurableSet_heavy {k n : ℕ} (μ : Measure (Z k n)) (j : ℕ) (q : ℝ) :
    MeasurableSet (heavy μ j q) := by
  have heq : heavy μ j q =
      ⋃ (c : (Fin k → ℤ) × (Fin n → ℤ)) (_ : (2 : ℝ) ^ (-(j : ℝ) * q) ≤ μ.real (cube j c)),
        cube j c := by
    ext z
    constructor
    · intro hz
      exact Set.mem_iUnion.mpr ⟨cell j z, Set.mem_iUnion.mpr ⟨hz, rfl⟩⟩
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨c, hc⟩
      rcases Set.mem_iUnion.mp hc with ⟨hge, hcell⟩
      change (2 : ℝ) ^ (-(j : ℝ) * q) ≤ μ.real (cube j (cell j z))
      rwa [show cell j z = c from hcell]
  rw [heq]
  exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ => measurableSet_cube j c

/-- Mass distribution principle: a finite Frostman measure with exponent `q > 0` and positive mass on
`T` implies `ofReal q ≤ dimH T`. -/
private lemma frost_le_dimH {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {T : Set X} {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    (hFrost : Frost ν q C) (hνT : ν T ≠ 0) : ENNReal.ofReal q ≤ dimH T := by
  have hU : ∀ U : Set X,
      ν U ≤ ENNReal.ofReal C * ⨆ _ : U.Nonempty, Metric.ediam U ^ q := by
    intro U
    by_cases hne : U.Nonempty
    · rw [iSup_pos hne]
      rcases hne with ⟨x, hx⟩
      by_cases htop : Metric.ediam U = ⊤
      · rw [htop, ENNReal.top_rpow_of_pos hq,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
        exact le_top
      · by_cases hzero : Metric.ediam U = 0
        · have hνU : ν U = 0 := by
            by_contra hpos
            have hval : 0 < (ν U).toReal := ENNReal.toReal_pos hpos (measure_ne_top ν U)
            set r : ℝ := ((ν U).toReal / (2 * C)) ^ q⁻¹
            have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
            have hsub : U ⊆ Metric.closedBall x r := by
              intro y hy
              rw [Metric.mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff hr.le, ← edist_dist]
              exact (Metric.edist_le_ediam_of_mem hy hx).trans (by rw [hzero]; exact zero_le)
            have hle : ν U ≤ ENNReal.ofReal (C * r ^ q) :=
              (measure_mono hsub).trans (hFrost x r hr)
            have hrq : C * r ^ q = (ν U).toReal / 2 := by
              have h1 : r ^ q = (ν U).toReal / (2 * C) :=
                Real.rpow_inv_rpow (by positivity) hq.ne'
              rw [h1, mul_comm 2 C, ← mul_div_assoc, mul_div_mul_left _ _ hC.ne']
            rw [hrq] at hle
            have hlt : ENNReal.ofReal ((ν U).toReal / 2) < ENNReal.ofReal (ν U).toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hval).mpr (by linarith)
            rw [ENNReal.ofReal_toReal (measure_ne_top ν U)] at hlt
            exact not_lt_of_ge hle hlt
          rw [hνU]
          exact zero_le
        · set r : ℝ := (Metric.ediam U).toReal
          have hr : 0 < r := ENNReal.toReal_pos hzero htop
          have hsub : U ⊆ Metric.closedBall x r := by
            intro y hy
            rw [Metric.mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff hr.le, ← edist_dist,
              ENNReal.ofReal_toReal htop]
            exact Metric.edist_le_ediam_of_mem hy hx
          calc ν U
              ≤ ν (Metric.closedBall x r) := measure_mono hsub
            _ ≤ ENNReal.ofReal (C * r ^ q) := hFrost x r hr
            _ = ENNReal.ofReal C * ENNReal.ofReal (r ^ q) := ENNReal.ofReal_mul hC.le
            _ = ENNReal.ofReal C * (ENNReal.ofReal r) ^ q := by
                rw [← ENNReal.ofReal_rpow_of_pos hr]
            _ = ENNReal.ofReal C * (Metric.ediam U) ^ q := by
                rw [ENNReal.ofReal_toReal htop]
    · have hempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, measure_empty]
      exact zero_le
  have hle : ν T / ENNReal.ofReal C ≤ μH[q] T := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one ?_
    refine le_iInf fun t => le_iInf fun ht => le_iInf fun _ => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hC).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    calc ν T
        ≤ ν (⋃ n, t n) := measure_mono ht
      _ ≤ ∑' n, ν (t n) := measure_iUnion_le t
      _ ≤ ∑' n, ENNReal.ofReal C * ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ q :=
          ENNReal.tsum_le_tsum fun n => hU (t n)
      _ = (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ q) * ENNReal.ofReal C := by
          rw [ENNReal.tsum_mul_left, mul_comm]
  have hdiv_ne : ν T / ENNReal.ofReal C ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hνT, ENNReal.ofReal_ne_top⟩
  have hμH_ne : μH[q] T ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hdiv_ne) hle)
  let q_nn : ℝ≥0 := ⟨q, hq.le⟩
  have hdim : (q_nn : ℝ≥0∞) ≤ dimH T := le_dimH_of_hausdorffMeasure_ne_zero hμH_ne
  rwa [← ENNReal.ofReal_coe_nnreal] at hdim

/-- Step 4: If `dimH (lineSing w v K) ≤ ofReal (l + 1 + m - 1 / 2)`, then `fiberM σ w v`-a.e. point
lies in `heavy (fiberM σ w v) j (l + 1 + m - 1 / 2 + δ)` infinitely often. -/
private lemma upper_heavy_of_dimH (hl : 1 ≤ l) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {K : Set (Z (l + 1) m)} (hK : IsCompact K) {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (w : E l) (v : E m)
    (hdim : dimH (lineSing w v K) ≤ ENNReal.ofReal ((l : ℝ) + 1 + m - 1 / 2)) :
    ∀ᵐ z ∂fiberM σ w v, ∃ᶠ j : ℕ in atTop,
      z ∈ heavy (fiberM σ w v) j ((l : ℝ) + 1 + m - 1 / 2 + δ) := by
  set μ' : Measure (Z (l + 1) m) := fiberM σ w v
  set q : ℝ := (l : ℝ) + 1 + m - 1 / 2 + δ
  haveI : IsFiniteMeasure μ' := isFiniteMeasure_fiberM hσ w v
  have hq : 0 < q := by
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [q]
    linarith
  by_contra hnot
  let T : ℕ → Set (Z (l + 1) m) := fun j₀ =>
    lineSing w v K ∩ ⋂ j, ⋂ (_ : j₀ ≤ j), (heavy μ' j q)ᶜ
  have hT_meas : ∀ j₀, MeasurableSet (T j₀) := fun j₀ =>
    (measurableSet_lineSing hK w v).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_heavy μ' j q).compl)
  have hex : ∃ j₀ : ℕ, μ' (T j₀) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hsub : {z | ¬ ∃ᶠ j : ℕ in atTop, z ∈ heavy μ' j q} ⊆
        (lineSing w v K)ᶜ ∪ ⋃ j₀ : ℕ, T j₀ := by
      intro z hz
      by_cases hS : z ∈ lineSing w v K
      · right
        rw [Set.mem_setOf_eq, Filter.not_frequently, Filter.eventually_atTop] at hz
        rcases hz with ⟨j₀, hj₀⟩
        exact Set.mem_iUnion.mpr ⟨j₀, hS,
          Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj => hj₀ j hj⟩
      · exact Or.inl hS
    have hzero : μ' {z | ¬ ∃ᶠ j : ℕ in atTop, z ∈ heavy μ' j q} = 0 := by
      refine le_antisymm ?_ zero_le
      calc μ' {z | ¬ ∃ᶠ j : ℕ in atTop, z ∈ heavy μ' j q}
          ≤ μ' ((lineSing w v K)ᶜ ∪ ⋃ j₀ : ℕ, T j₀) := measure_mono hsub
        _ ≤ μ' (lineSing w v K)ᶜ + μ' (⋃ j₀ : ℕ, T j₀) := measure_union_le _ _
        _ ≤ μ' (lineSing w v K)ᶜ + ∑' j₀ : ℕ, μ' (T j₀) :=
            add_le_add le_rfl (measure_iUnion_le T)
        _ = 0 := by simp [μ', fiberM_lineSing_compl hK hσ w v, hall]
    exact hnot (ae_iff.mpr hzero)
  rcases hex with ⟨j₀, hTj₀⟩
  set ν : Measure (Z (l + 1) m) := μ'.restrict (T j₀)
  haveI : IsFiniteMeasure ν := inferInstance
  have hνT : ν (T j₀) ≠ 0 := by
    rw [Measure.restrict_apply (hT_meas j₀), Set.inter_self]
    exact hTj₀
  have hcube : ∀ j : ℕ, j₀ ≤ j → ∀ c : (Fin (l + 1) → ℤ) × (Fin m → ℤ),
      ν (cube j c) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * q)) := by
    intro j hj c
    rw [Measure.restrict_apply (measurableSet_cube j c)]
    by_cases hne : (cube j c ∩ T j₀).Nonempty
    · rcases hne with ⟨z, hzc, hzT⟩
      have hcell : cell j z = c := hzc
      have hnot_heavy : z ∉ heavy μ' j q := by
        have h1 := (Set.mem_iInter.mp hzT.2) j
        exact (Set.mem_iInter.mp h1) hj
      have hlt : μ'.real (cube j c) < (2 : ℝ) ^ (-(j : ℝ) * q) := by
        have hlt' : ¬ (2 : ℝ) ^ (-(j : ℝ) * q) ≤ μ'.real (cube j (cell j z)) := hnot_heavy
        rw [hcell] at hlt'
        exact lt_of_not_ge hlt'
      calc μ' (cube j c ∩ T j₀)
          ≤ μ' (cube j c) := measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal (μ'.real (cube j c)) := by
            rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ' _)]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * q)) := ENNReal.ofReal_le_ofReal hlt.le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le
  set C : ℝ := max (ν.real univ * (2 : ℝ) ^ ((j₀ : ℝ) * q))
    ((3 : ℝ) ^ (l + 1 + m) * (2 : ℝ) ^ q)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hFrost : Frost ν q C := by
    intro x r hr
    by_cases hlarge : ((2 : ℝ) ^ j₀)⁻¹ ≤ r
    · have h2j0 : (0 : ℝ) < (2 : ℝ) ^ j₀ := by positivity
      have hrpow : ((2 : ℝ) ^ j₀)⁻¹ ^ q ≤ r ^ q :=
        Real.rpow_le_rpow (by positivity) hlarge hq.le
      have hprod : 1 ≤ (2 : ℝ) ^ ((j₀ : ℝ) * q) * r ^ q := by
        have hinv : (2 : ℝ) ^ ((j₀ : ℝ) * q) * ((2 : ℝ) ^ j₀)⁻¹ ^ q = 1 := by
          rw [Real.inv_rpow h2j0.le, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          exact mul_inv_cancel₀ (by positivity)
        have : (2 : ℝ) ^ ((j₀ : ℝ) * q) * ((2 : ℝ) ^ j₀)⁻¹ ^ q ≤
            (2 : ℝ) ^ ((j₀ : ℝ) * q) * r ^ q :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
        linarith
      have hle_real : ν.real univ ≤ C * r ^ q := by
        have h1 : ν.real univ ≤ (ν.real univ * (2 : ℝ) ^ ((j₀ : ℝ) * q)) * r ^ q := by
          calc ν.real univ = ν.real univ * 1 := (mul_one _).symm
            _ ≤ ν.real univ * ((2 : ℝ) ^ ((j₀ : ℝ) * q) * r ^ q) :=
                mul_le_mul_of_nonneg_left hprod (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)
            _ = (ν.real univ * (2 : ℝ) ^ ((j₀ : ℝ) * q)) * r ^ q := by ring
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc ν (Metric.closedBall x r)
          ≤ ν univ := measure_mono (Set.subset_univ _)
        _ = ENNReal.ofReal (ν.real univ) := by
            rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν univ)]
        _ ≤ ENNReal.ofReal (C * r ^ q) := ENNReal.ofReal_le_ofReal hle_real
    · push_neg at hlarge
      have h2j0 : (0 : ℝ) < (2 : ℝ) ^ j₀ := by positivity
      have h1 : (2 : ℝ) ^ j₀ < 1 / r := by
        have hmul : r * (2 : ℝ) ^ j₀ < 1 := by
          simpa [inv_mul_cancel₀ h2j0.ne'] using mul_lt_mul_of_pos_right hlarge h2j0
        rw [lt_div_iff₀ hr]
        linarith
      have hlog_gt : (j₀ : ℝ) < Real.logb 2 (1 / r) := by
        have h2eq : Real.logb 2 ((2 : ℝ) ^ j₀) = (j₀ : ℝ) := by
          rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
        rw [← h2eq, Real.logb, Real.logb]
        exact div_lt_div_of_pos_right (Real.log_lt_log h2j0 h1) (Real.log_pos one_lt_two)
      set j : ℕ := ⌊Real.logb 2 (1 / r)⌋₊
      have hj0 : j₀ ≤ j := Nat.le_floor hlog_gt.le
      have hlog_nn : 0 ≤ Real.logb 2 (1 / r) := (Nat.cast_nonneg j₀).trans hlog_gt.le
      have hj_le : (j : ℝ) ≤ Real.logb 2 (1 / r) := Nat.floor_le hlog_nn
      have hlog_lt : Real.logb 2 (1 / r) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2jr : (2 : ℝ) ^ j * r ≤ 1 := by
        have hpow : (2 : ℝ) ^ j ≤ 1 / r := by
          rw [← Real.rpow_natCast]
          calc (2 : ℝ) ^ (j : ℝ)
              ≤ (2 : ℝ) ^ Real.logb 2 (1 / r) :=
                (Real.rpow_le_rpow_left_iff one_lt_two).mpr hj_le
            _ = 1 / r := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
        exact (le_div_iff₀ hr).mp hpow
      have h2j_inv : (2 : ℝ) ^ (-(j : ℝ)) < 2 * r := by
        have hpow : 1 / r < (2 : ℝ) ^ (j : ℝ) * 2 := by
          calc 1 / r = (2 : ℝ) ^ Real.logb 2 (1 / r) :=
                (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
            _ < (2 : ℝ) ^ ((j : ℝ) + 1) :=
                (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hlog_lt
            _ = (2 : ℝ) ^ (j : ℝ) * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
        have hmul : 1 < (2 : ℝ) ^ (j : ℝ) * (2 * r) := by
          calc (1 : ℝ) < (2 : ℝ) ^ (j : ℝ) * 2 * r := (div_lt_iff₀ hr).mp hpow
            _ = (2 : ℝ) ^ (j : ℝ) * (2 * r) := by ring
        have hneg : (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (j : ℝ) = 1 := by
          rw [Real.rpow_neg (by norm_num)]
          exact inv_mul_cancel₀ (by positivity)
        calc (2 : ℝ) ^ (-(j : ℝ))
            = (2 : ℝ) ^ (-(j : ℝ)) * 1 := (mul_one _).symm
          _ < (2 : ℝ) ^ (-(j : ℝ)) * ((2 : ℝ) ^ (j : ℝ) * (2 * r)) :=
              mul_lt_mul_of_pos_left hmul (by positivity)
          _ = ((2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (j : ℝ)) * (2 * r) := by ring
          _ = 2 * r := by rw [hneg, one_mul]
      have h2jq : (2 : ℝ) ^ (-(j : ℝ) * q) ≤ (2 : ℝ) ^ q * r ^ q := by
        calc (2 : ℝ) ^ (-(j : ℝ) * q)
            = ((2 : ℝ) ^ (-(j : ℝ))) ^ q := Real.rpow_mul (by norm_num) _ _
          _ ≤ (2 * r) ^ q := Real.rpow_le_rpow (by positivity) h2j_inv.le hq.le
          _ = (2 : ℝ) ^ q * r ^ q := Real.mul_rpow (by norm_num) hr.le
      set F : Finset ((Fin (l + 1) → ℤ) × (Fin m → ℤ)) :=
        (Fintype.piFinset fun i : Fin (l + 1) =>
          Finset.Icc (⌊(2 : ℝ) ^ j * x.1 i⌋ - 1) (⌊(2 : ℝ) ^ j * x.1 i⌋ + 1)) ×ˢ
        (Fintype.piFinset fun i : Fin m =>
          Finset.Icc (⌊(2 : ℝ) ^ j * x.2 i⌋ - 1) (⌊(2 : ℝ) ^ j * x.2 i⌋ + 1))
      have hball_sub : Metric.closedBall x r ⊆ ⋃ c ∈ F, cube j c := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hz
        refine Set.mem_iUnion.mpr ⟨cell j z, Set.mem_iUnion.mpr ⟨?_, rfl⟩⟩
        rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
        dsimp only [cell]
        have h2j_nn : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
        constructor
        · intro i
          have hd : |z.1 i - x.1 i| ≤ r := by
            have h1 : ‖(z.1 - x.1) i‖ ≤ ‖z.1 - x.1‖ := PiLp.norm_apply_le (z.1 - x.1) i
            rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
            exact h1.trans ((le_max_left _ _).trans hz)
          have hd2 : |(2 : ℝ) ^ j * z.1 i - (2 : ℝ) ^ j * x.1 i| ≤ 1 := by
            have heq : (2 : ℝ) ^ j * z.1 i - (2 : ℝ) ^ j * x.1 i =
                (2 : ℝ) ^ j * (z.1 i - x.1 i) := by ring
            rw [heq, abs_mul, abs_of_nonneg h2j_nn]
            exact (mul_le_mul_of_nonneg_left hd h2j_nn).trans h2jr
          have ⟨hlo, hhi⟩ := abs_le.mp hd2
          set a : ℤ := ⌊(2 : ℝ) ^ j * x.1 i⌋
          have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ j * x.1 i := Int.floor_le _
          have ha_lt : (2 : ℝ) ^ j * x.1 i < (a : ℝ) + 1 := Int.lt_floor_add_one _
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · exact Int.le_floor.mpr (by push_cast; linarith)
          · have hlt2 : ⌊(2 : ℝ) ^ j * z.1 i⌋ < a + 2 :=
              Int.floor_lt.mpr (by push_cast; linarith)
            omega
        · intro i
          have hd : |z.2 i - x.2 i| ≤ r := by
            have h1 : ‖(z.2 - x.2) i‖ ≤ ‖z.2 - x.2‖ := PiLp.norm_apply_le (z.2 - x.2) i
            rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
            exact h1.trans ((le_max_right _ _).trans hz)
          have hd2 : |(2 : ℝ) ^ j * z.2 i - (2 : ℝ) ^ j * x.2 i| ≤ 1 := by
            have heq : (2 : ℝ) ^ j * z.2 i - (2 : ℝ) ^ j * x.2 i =
                (2 : ℝ) ^ j * (z.2 i - x.2 i) := by ring
            rw [heq, abs_mul, abs_of_nonneg h2j_nn]
            exact (mul_le_mul_of_nonneg_left hd h2j_nn).trans h2jr
          have ⟨hlo, hhi⟩ := abs_le.mp hd2
          set a : ℤ := ⌊(2 : ℝ) ^ j * x.2 i⌋
          have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ j * x.2 i := Int.floor_le _
          have ha_lt : (2 : ℝ) ^ j * x.2 i < (a : ℝ) + 1 := Int.lt_floor_add_one _
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · exact Int.le_floor.mpr (by push_cast; linarith)
          · have hlt2 : ⌊(2 : ℝ) ^ j * z.2 i⌋ < a + 2 :=
              Int.floor_lt.mpr (by push_cast; linarith)
            omega
      have hcard_Icc : ∀ a : ℤ, (Finset.Icc (a - 1) (a + 1)).card = 3 := by
        intro a
        rw [Int.card_Icc]
        have : a + 1 + 1 - (a - 1) = (3 : ℤ) := by ring
        rw [this]
        rfl
      have hFcard : F.card = 3 ^ (l + 1 + m) := by
        simp [F, Finset.card_product, Fintype.card_piFinset, hcard_Icc, pow_add]
      calc ν (Metric.closedBall x r)
          ≤ ν (⋃ c ∈ F, cube j c) := measure_mono hball_sub
        _ ≤ ∑ c ∈ F, ν (cube j c) := measure_biUnion_finset_le F _
        _ ≤ ∑ _c ∈ F, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * q)) :=
            Finset.sum_le_sum fun c _ => hcube j hj0 c
        _ = (F.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((3 : ℝ) ^ (l + 1 + m) * (2 : ℝ) ^ (-(j : ℝ) * q)) := by
            rw [hFcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            push_cast
            rfl
        _ ≤ ENNReal.ofReal (C * r ^ q) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (3 : ℝ) ^ (l + 1 + m) * (2 : ℝ) ^ (-(j : ℝ) * q) ≤
                ((3 : ℝ) ^ (l + 1 + m) * (2 : ℝ) ^ q) * r ^ q := by
              calc (3 : ℝ) ^ (l + 1 + m) * (2 : ℝ) ^ (-(j : ℝ) * q)
                  ≤ (3 : ℝ) ^ (l + 1 + m) * ((2 : ℝ) ^ q * r ^ q) :=
                    mul_le_mul_of_nonneg_left h2jq (by positivity)
                _ = ((3 : ℝ) ^ (l + 1 + m) * (2 : ℝ) ^ q) * r ^ q := by ring
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hlow : ENNReal.ofReal q ≤ dimH (T j₀) := frost_le_dimH hq hC hFrost hνT
  have hup : dimH (T j₀) ≤ ENNReal.ofReal ((l : ℝ) + 1 + m - 1 / 2) :=
    (dimH_mono Set.inter_subset_left).trans hdim
  have hlt : ENNReal.ofReal ((l : ℝ) + 1 + m - 1 / 2) < ENNReal.ofReal q :=
    (ENNReal.ofReal_lt_ofReal_iff hq).mpr (by dsimp only [q]; linarith)
  exact not_lt_of_ge (hlow.trans hup) hlt

/-- For almost every line the conditional average has cubes of mass at least `2^{-j(n - 1/2 + δ)}`
infinitely often. -/
theorem upper_heavy (hl : 1 ≤ l) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {K : Set (Z (l + 1) m)}
    (hK : IsCompact K) {s : ℝ} {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)}
    (hσ : TestFamily K s σ) :
    ∀ᵐ w ∂(volume.restrict (wbox l)), ∀ᵐ v : E m, ∀ᵐ z ∂fiberM σ w v, ∃ᶠ j : ℕ in atTop,
      z ∈ heavy (fiberM σ w v) j ((l : ℝ) + 1 + m - 1 / 2 + δ) := by
  have hae : ∀ᵐ p : E l × E m, ∀ᵐ z ∂fiberM σ p.1 p.2, ∃ᶠ j : ℕ in atTop,
      z ∈ heavy (fiberM σ p.1 p.2) j ((l : ℝ) + 1 + m - 1 / 2 + δ) := by
    filter_upwards [ae_dimH_lineSing hl hm hK] with p hp
    exact upper_heavy_of_dimH hl hm hδ hK hσ p.1 p.2 hp
  exact ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hae)

end KPlane
