-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.Defs

/-!
# Flag reduction (`B`, Lemma 7.1)

Transfers an almost-everywhere Hausdorff dimension bound `b < j` on singleton sections by
`j`-planes in `ℝ^{m+j}` to all `k ≥ j` in `ℝ^{m+k}`.

In the companion singleton-rectangle paper, this is applied with `m = 2`, `j = 4`, `b = 3.49 < 4` to lift Proposition 5.1
from `k = 4` to every `k ≥ 4`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace SingletonRect

open KPlane

/-! ### Part 1: Reverse Grassmannian-to-matrix transfer -/

section ReverseTransfer

private def graphEmb' {k m : ℕ} (A : Mat k m) : E k →ₗ[ℝ] E (k + m) :=
  (glue k m).toLinearEquiv.toLinearMap.comp ((LinearMap.id).prod (Matrix.toEuclideanLin A))

private lemma graphEmb'_apply {k m : ℕ} (A : Mat k m) (u : E k) :
    graphEmb' A u = glue k m (u, Matrix.toEuclideanLin A u) := rfl

private lemma graphEmb'_injective {k m : ℕ} (A : Mat k m) : Function.Injective (graphEmb' A) := by
  intro u₁ u₂ h
  have h1 := congrArg (fun x ↦ ((glue k m).symm x).1) h
  simpa [graphEmb'_apply] using h1

private def graphSub {k m : ℕ} (A : Mat k m) : Gr (k + m) k :=
  ⟨LinearMap.range (graphEmb' A), by
    rw [LinearMap.finrank_range_of_inj (graphEmb'_injective A), finrank_euclideanSpace_fin]⟩

private lemma mem_graphSub_iff {k m : ℕ} (A : Mat k m) (z : Z k m) :
    glue k m z ∈ (graphSub A).1 ↔ z.2 = Matrix.toEuclideanLin A z.1 := by
  change glue k m z ∈ LinearMap.range (graphEmb' A) ↔ _
  simp only [LinearMap.mem_range, graphEmb'_apply]
  constructor
  · rintro ⟨u, hu⟩
    have h := (glue k m).injective hu
    have h1 : u = z.1 := congrArg Prod.fst h
    have h2 : Matrix.toEuclideanLin A u = z.2 := congrArg Prod.snd h
    rw [← h2, h1]
  · intro h
    exact ⟨z.1, congrArg (glue k m) (Prod.ext rfl h.symm)⟩

private lemma dimH_sing_eq_graphSub {k m : ℕ} (F : Set (Z k m)) (A : Mat k m) :
    dimH (sing A F) = dimH (singletonSection (glue k m '' F) (graphSub A).1) := by
  have hPA : ∀ z w : Z k m, PA A w = PA A z ↔ glue k m (w - z) ∈ (graphSub A).1 := by
    intro z w
    have e : PA A w - PA A z = (w - z).2 - Matrix.toEuclideanLin A (w - z).1 := by
      simp only [PA, Prod.fst_sub, Prod.snd_sub, map_sub]
      abel
    rw [mem_graphSub_iff, ← sub_eq_zero (a := PA A w) (b := PA A z), e, sub_eq_zero]
  have himg : singletonSection (glue k m '' F) (graphSub A).1 = glue k m '' sing A F := by
    ext x
    obtain ⟨z, rfl⟩ := (glue k m).surjective x
    rw [(glue k m).injective.mem_set_image]
    constructor
    · rintro ⟨hz, hs⟩
      have hz' : z ∈ F := (glue k m).injective.mem_set_image.mp hz
      refine ⟨hz', fun w hw hwz ↦ ?_⟩
      have h1 : glue k m w ∈ ((fun v ↦ glue k m z + v) '' ((graphSub A).1 : Set (E (k + m)))) ∩
          (glue k m '' F) :=
        ⟨⟨glue k m (w - z), (hPA z w).1 hwz, by simp [map_sub]⟩, ⟨w, hw, rfl⟩⟩
      rw [hs] at h1
      exact (glue k m).injective h1
    · rintro ⟨hz, hs⟩
      refine ⟨⟨z, hz, rfl⟩, Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨⟨v, hv, rfl⟩, ⟨w, hwF, hvw⟩⟩
        obtain ⟨t, rfl⟩ := (glue k m).surjective v
        have hzt : z + t = w := (glue k m).injective (by rw [map_add]; exact hvw.symm)
        have hPA' : PA A (z + t) = PA A z := (hPA z (z + t)).2 (by rw [add_sub_cancel_left]; exact hv)
        have h3 := hs (z + t) (hzt ▸ hwF) hPA'
        change glue k m z + glue k m t = glue k m z
        rw [← map_add, h3]
      · rintro _ rfl
        exact ⟨⟨0, (graphSub A).1.zero_mem, add_zero _⟩, ⟨z, hz, rfl⟩⟩
  rw [himg, ContinuousLinearEquiv.dimH_image]

/-- Gram matrix `I_k + Aᵀ A` is positive definite, hence invertible. -/
private lemma gram_det_ne_zero {k m : ℕ} (A : Mat k m) :
    ((1 : Matrix (Fin k) (Fin k) ℝ) + A.transpose * A).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdot : dotProduct v (((1 : Matrix (Fin k) (Fin k) ℝ) + A.transpose * A).mulVec v) = 0 := by
    rw [hv0, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
  have h1 : 0 ≤ dotProduct v v :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have h2 : 0 ≤ dotProduct (A.mulVec v) (A.mulVec v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (A.mulVec v i)
  have hvv : dotProduct v v = 0 := by linarith
  apply hv_ne
  ext i
  have hi : v i * v i = 0 := by
    have hle : v i * v i ≤ ∑ j : Fin k, v j * v j :=
      Finset.single_le_sum (f := fun j ↦ v j * v j) (fun j _ ↦ mul_self_nonneg (v j))
        (Finset.mem_univ i)
    exact le_antisymm (hle.trans_eq hvv) (mul_self_nonneg (v i))
  exact mul_self_eq_zero.mp hi

/-- Explicit formula for the orthogonal projection onto `graphSub A`. -/
private lemma starProjection_graphSub {k m : ℕ} (A : Mat k m) (x : E (k + m)) :
    (graphSub A).1.starProjection x =
      graphEmb' A (Matrix.toEuclideanLin ((1 + A.transpose * A)⁻¹)
        (((glue k m).symm x).1 + Matrix.toEuclideanLin A.transpose ((glue k m).symm x).2)) := by
  let G : Matrix (Fin k) (Fin k) ℝ := 1 + A.transpose * A
  have hG : IsUnit G.det := isUnit_iff_ne_zero.mpr (gram_det_ne_zero A)
  let r : E k := ((glue k m).symm x).1 + Matrix.toEuclideanLin A.transpose ((glue k m).symm x).2
  let u₀ : E k := Matrix.toEuclideanLin G⁻¹ r
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨u₀, rfl⟩ ?_
  rintro _ ⟨u, rfl⟩
  have hinner : ∀ a b : E (k + m),
      inner ℝ a b = inner ℝ ((glue k m).symm a).1 ((glue k m).symm b).1 +
        inner ℝ ((glue k m).symm a).2 ((glue k m).symm b).2 := by
    intro a b
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Fin.sum_univ_add]
    rfl
  rw [hinner]
  have hsymm_sub : (glue k m).symm (x - graphEmb' A u₀) =
      (((glue k m).symm x).1 - u₀, ((glue k m).symm x).2 - Matrix.toEuclideanLin A u₀) := by
    rw [map_sub, graphEmb'_apply, ContinuousLinearEquiv.symm_apply_apply]; rfl
  have hsymm_u : (glue k m).symm (graphEmb' A u) = (u, Matrix.toEuclideanLin A u) := by
    rw [graphEmb'_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hsymm_sub, hsymm_u]
  have hadj : ∀ (M : Mat k m) (v : E m) (w : E k),
      inner ℝ v (Matrix.toEuclideanLin M w) = inner ℝ (Matrix.toEuclideanLin M.transpose v) w := by
    intro M v w
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hadj, ← inner_add_left]
  have hGu : u₀ + Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A u₀) = r := by
    have hmul : Matrix.toEuclideanLin G u₀ = r := by
      change Matrix.toEuclideanLin G (Matrix.toEuclideanLin G⁻¹ r) = r
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv G hG,
        Matrix.toLpLin_one]
      rfl
    rw [← hmul]
    ext i
    change u₀ i + ∑ j, (A.transpose) i j * (∑ l, A j l * u₀ l) =
      ∑ l, ((1 : Matrix (Fin k) (Fin k) ℝ) + A.transpose * A) i l * u₀ l
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hzero : (((glue k m).symm x).1 - u₀) +
      Matrix.toEuclideanLin A.transpose (((glue k m).symm x).2 - Matrix.toEuclideanLin A u₀) = 0 := by
    rw [map_sub]
    have : (((glue k m).symm x).1 - u₀) +
        (Matrix.toEuclideanLin A.transpose ((glue k m).symm x).2 -
          Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A u₀)) =
        r - (u₀ + Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A u₀)) := by
      simp only [r]; abel
    rw [this, hGu, sub_self]
  rw [hzero, inner_zero_left]

set_option maxHeartbeats 800000 in
private lemma measurable_graphSub (k m : ℕ) :
    Measurable (graphSub : Mat k m → Gr (k + m) k) := by
  refine measurable_comap_iff.mpr ?_
  borelize (E (k + m) →L[ℝ] E (k + m))
  refine Continuous.measurable ?_
  refine continuous_clm_apply.mpr fun x ↦ ?_
  change Continuous fun A : Mat k m ↦ (graphSub A).1.starProjection x
  have heq : (fun A : Mat k m ↦ (graphSub A).1.starProjection x) = fun A ↦
      graphEmb' A (Matrix.toEuclideanLin ((1 + A.transpose * A)⁻¹)
        (((glue k m).symm x).1 + Matrix.toEuclideanLin A.transpose ((glue k m).symm x).2)) :=
    funext fun A ↦ starProjection_graphSub A x
  rw [heq]
  have hG_cont : Continuous (fun A : Mat k m ↦ (1 : Matrix (Fin k) (Fin k) ℝ) + A.transpose * A) := by
    refine continuous_const.add ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun A : Mat k m ↦ ∑ l : Fin m, A l i * A l j
    refine continuous_finsetSum _ fun l _ ↦ ?_
    exact (Continuous.matrix_elem continuous_id l i).mul (Continuous.matrix_elem continuous_id l j)
  have hinv_cont : Continuous (fun A : Mat k m ↦ ((1 : Matrix (Fin k) (Fin k) ℝ) + A.transpose * A)⁻¹) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have h1 : ∀ A : Mat k m, (((1 : Matrix (Fin k) (Fin k) ℝ) + A.transpose * A)⁻¹) i j =
        ((1 : Matrix (Fin k) (Fin k) ℝ) + A.transpose * A).det⁻¹ *
          ((1 : Matrix (Fin k) (Fin k) ℝ) + A.transpose * A).adjugate i j := by
      intro A; simp [Matrix.inv_def]
    simp_rw [h1]
    exact ((Continuous.matrix_det hG_cont).inv₀ gram_det_ne_zero).mul
      ((Continuous.matrix_adjugate hG_cont).matrix_elem i j)
  have hlin_cont : ∀ {a b : ℕ}, Continuous (fun p : Matrix (Fin b) (Fin a) ℝ × E a ↦
      Matrix.toEuclideanLin p.1 p.2) := by
    intro a b
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    change Continuous fun p : Matrix (Fin b) (Fin a) ℝ × E a ↦ ∑ j : Fin a, p.1 i j * p.2 j
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (Continuous.matrix_elem continuous_fst i j).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin a ↦ ℝ) j).comp continuous_snd)
  have hr_cont : Continuous (fun A : Mat k m ↦
      ((glue k m).symm x).1 + Matrix.toEuclideanLin A.transpose ((glue k m).symm x).2) := by
    refine continuous_const.add (hlin_cont.comp (Continuous.prodMk ?_ continuous_const))
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
  have hu_cont : Continuous (fun A : Mat k m ↦
      Matrix.toEuclideanLin ((1 + A.transpose * A)⁻¹)
        (((glue k m).symm x).1 + Matrix.toEuclideanLin A.transpose ((glue k m).symm x).2)) :=
    hlin_cont.comp (hinv_cont.prodMk hr_cont)
  exact (glue k m).continuous.comp (hu_cont.prodMk (hlin_cont.comp (continuous_id.prodMk hu_cont)))

private lemma measurable_rotate_pair {α : Type*} [MeasurableSpace α] {n k : ℕ}
    {f : α → Matrix.orthogonalGroup (Fin n) ℝ} {g : α → Gr n k}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ rotate (f a) (g a)) := by
  refine measurable_comap_iff.mpr ?_
  borelize (E n →L[ℝ] E n)
  have hclm : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hc : Continuous (fun q : Matrix.orthogonalGroup (Fin n) ℝ × (E n →L[ℝ] E n) ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (q.1 : Matrix (Fin n) (Fin n) ℝ)).comp
        (q.2.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (star (q.1 : Matrix (Fin n) (Fin n) ℝ))))) :=
    ((hclm.comp continuous_subtypeVal).comp continuous_fst).clm_comp
      (continuous_snd.clm_comp
        ((hclm.comp continuous_subtypeVal.star).comp continuous_fst))
  have hg' : Measurable (fun a ↦ (g a).1.starProjection) :=
    (comap_measurable fun V : Gr n k ↦ V.1.starProjection).comp hg
  have hres := hc.measurable.comp (hf.prodMk hg')
  convert hres using 1
  ext1 a
  exact starProjection_rotate (f a) (g a)

/-- Transitivity of `O(k+m)` on `Gr (k+m) k`: every `k`-plane is a rotation of `stdSubspace`. -/
private lemma exists_orth_rotate_std {k m : ℕ} (V : Gr (k + m) k) :
    ∃ Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ,
      rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m)) = V := by
  have h1 : Module.finrank ℝ V.1 = k := V.2
  have h2 : Module.finrank ℝ (V.1ᗮ : Submodule ℝ (E (k + m))) = m := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V.1
    rw [h1, finrank_euclideanSpace_fin] at hsum
    omega
  let b1 : OrthonormalBasis (Fin k) ℝ V.1 := stdOrthonormalBasis ℝ V.1 |>.reindex (finCongr h1)
  let b2 : OrthonormalBasis (Fin m) ℝ (V.1ᗮ : Submodule ℝ (E (k + m))) :=
    stdOrthonormalBasis ℝ (V.1ᗮ : Submodule ℝ (E (k + m))) |>.reindex (finCongr h2)
  let cols : Fin (k + m) → E (k + m) :=
    Fin.append (fun i ↦ (b1 i : E (k + m))) (fun j ↦ (b2 j : E (k + m)))
  have hcols_orth : Orthonormal ℝ cols := by
    rw [orthonormal_iff_ite]
    intro a b
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a <;>
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
    · simp only [cols, Fin.append_left, Fin.castAdd_inj]
      exact orthonormal_iff_ite.mp b1.orthonormal i j
    · simp only [cols, Fin.append_left, Fin.append_right]
      have hne : Fin.castAdd m i ≠ Fin.natAdd k j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [if_neg hne]
      exact (b2 j).2 (b1 i : E (k + m)) (b1 i).2
    · simp only [cols, Fin.append_left, Fin.append_right]
      have hne : Fin.natAdd k i ≠ Fin.castAdd m j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [if_neg hne, real_inner_comm]
      exact (b2 i).2 (b1 j : E (k + m)) (b1 j).2
    · simp only [cols, Fin.append_right, Fin.natAdd_inj]
      exact orthonormal_iff_ite.mp b2.orthonormal i j
  let Qmat : Matrix (Fin (k + m)) (Fin (k + m)) ℝ := Matrix.of fun i j ↦ cols j i
  have hQmem : Qmat ∈ Matrix.orthogonalGroup (Fin (k + m)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp hcols_orth a b,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change cols a i * cols b i = cols b i * cols a i
    exact mul_comm _ _
  let Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ := ⟨Qmat, hQmem⟩
  refine ⟨Q, Subtype.ext ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((rotate Q _).2.trans V.2.symm)
  change Submodule.map (Matrix.toEuclideanLin Qmat)
    (Submodule.span ℝ (range fun i : Fin k ↦
      (EuclideanSpace.single (Fin.castLE (Nat.le_add_right k m) i) (1 : ℝ) : E (k + m)))) ≤ V.1
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have heq : Matrix.toEuclideanLin Qmat
      (EuclideanSpace.single (Fin.castLE (Nat.le_add_right k m) i) (1 : ℝ)) = (b1 i : E (k + m)) := by
    ext r
    have h1 : Matrix.toEuclideanLin Qmat
        (EuclideanSpace.single (Fin.castLE (Nat.le_add_right k m) i) (1 : ℝ)) r =
        ∑ j : Fin (k + m), Qmat r j *
          (EuclideanSpace.single (Fin.castLE (Nat.le_add_right k m) i) (1 : ℝ)) j := rfl
    rw [h1]
    have h2 : ∑ j : Fin (k + m), Qmat r j *
        (EuclideanSpace.single (Fin.castLE (Nat.le_add_right k m) i) (1 : ℝ)) j =
        Qmat r (Fin.castLE (Nat.le_add_right k m) i) := by
      rw [Finset.sum_eq_single (Fin.castLE (Nat.le_add_right k m) i)]
      · simp [EuclideanSpace.single, Pi.single_apply]
      · intro j _ hj
        simp [EuclideanSpace.single, Pi.single_apply, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h2]
    change cols (Fin.castAdd m i) r = (b1 i : E (k + m)) r
    simp [cols]
  rw [heq]
  exact (b1 i).2

private lemma map_rotate_haarO_eq_grassmannian {k m : ℕ} (V : Gr (k + m) k) :
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
      (Matrix.orthogonalGroup (Fin (k + m)) ℝ))).map (fun Q ↦ rotate Q V) =
      grassmannian (k + m) k (Nat.le_add_right k m) := by
  obtain ⟨Q₀, rfl⟩ := exists_orth_rotate_std V
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.orthogonalGroup (Fin (k + m)) ℝ))
  have hcomp : (fun Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ ↦
      rotate Q (rotate Q₀ (stdSubspace (k + m) k (Nat.le_add_right k m)))) =
      (fun Q ↦ rotate Q (stdSubspace (k + m) k (Nat.le_add_right k m))) ∘ (fun Q ↦ Q * Q₀) := by
    funext Q
    apply Subtype.ext
    change Submodule.map _ (Submodule.map _ _) = Submodule.map _ _
    rw [← Submodule.map_comp, ← Matrix.toLpLin_mul_same]
    rfl
  rw [hcomp, ← Measure.map_map (measurable_rotate_left _) (measurable_mul_const Q₀)]
  have hmap_eq : μ.map (fun Q ↦ Q * Q₀) = μ := by
    haveI : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
    haveI : (μ.map (fun Q ↦ Q * Q₀)).IsHaarMeasure := Measure.isHaarMeasure_map_mul_right μ Q₀
    have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (fun Q ↦ Q * Q₀)) μ
    have h1 : μ univ = 1 := by
      rw [← TopologicalSpace.PositiveCompacts.coe_top
        (α := Matrix.orthogonalGroup (Fin (k + m)) ℝ)]
      exact Measure.haarMeasure_self
    have h2 : (μ.map (fun Q ↦ Q * Q₀)) univ = 1 := by
      rw [Measure.map_apply (measurable_mul_const Q₀) MeasurableSet.univ, preimage_univ, h1]
    have hfac : Measure.haarScalarFactor (μ.map (fun Q ↦ Q * Q₀)) μ = 1 := by
      have hu := congrArg (fun ν : Measure _ ↦ ν univ) hsmul
      rw [Measure.smul_apply, h1, h2, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
      exact ENNReal.coe_inj.mp hu.symm
    rw [hsmul, hfac, one_smul]
  rw [hmap_eq]
  rfl

private def joinP {k m : ℕ} (p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) :
    Matrix (Fin (k + m)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Fin.append (fun a ↦ p.1 a j) (fun a ↦ p.2 a j) i

private def cutP {k m : ℕ} (G : Matrix (Fin (k + m)) (Fin k) ℝ) :
    (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) :=
  (fun i j ↦ G (Fin.castAdd m i) j, fun i j ↦ G (Fin.natAdd k i) j)

private def actP {k m : ℕ} (M : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) :
    ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) →ₗ[ℝ]
      ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) where
  toFun p := cutP (M * joinP p)
  map_add' p q := by
    have hadd : joinP (p + q) = joinP p + joinP q := by
      ext i j; refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp [joinP]
    rw [hadd, Matrix.mul_add]; rfl
  map_smul' c p := by
    have hsmul : joinP (c • p) = c • joinP p := by
      ext i j; refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp [joinP]
    rw [hsmul, Matrix.mul_smul]; rfl

private def gphP {k m : ℕ} (p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) : Mat k m :=
  Matrix.of p.2 * (Matrix.of p.1)⁻¹

private lemma measurable_gphP (k m : ℕ) :
    Measurable (gphP (k := k) (m := m)) := by
  have hdet : Measurable (fun p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) ↦
      (Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ).det) := by
    have hc : Continuous fun A : Fin k → Fin k → ℝ ↦ (Matrix.of A : Matrix (Fin k) (Fin k) ℝ).det :=
      Continuous.matrix_det continuous_id
    exact hc.measurable.comp measurable_fst
  have hadj : ∀ i j, Measurable (fun p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) ↦
      (Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ).adjugate i j) := fun i j ↦ by
    have hc : Continuous fun A : Fin k → Fin k → ℝ ↦
        (Matrix.of A : Matrix (Fin k) (Fin k) ℝ).adjugate i j :=
      (Continuous.matrix_adjugate continuous_id).matrix_elem i j
    exact hc.measurable.comp measurable_fst
  change Measurable (fun p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) ↦ (gphP p : Fin m → Fin k → ℝ))
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  have he : (fun p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) ↦ gphP p i j) = fun p ↦
      ∑ l, p.2 i l * ((Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ).det⁻¹ *
        (Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ).adjugate l j) := by
    funext p; simp [gphP, Matrix.mul_apply, Matrix.inv_def]
  rw [he]
  refine Finset.measurable_fun_sum _ fun l _ ↦ ?_
  have h2 : Measurable (fun p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) ↦ p.2 i l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_snd)
  exact h2.mul (hdet.inv.mul (hadj l j))

/-- Helper for reverse transfer: a measurable `grassmannian`-null set `S` pulls back to a
`volume`-null set of matrices under `graphSub`. -/
private lemma volume_preimage_graphSub_eq_zero {k m : ℕ} (S : Set (Gr (k + m) k))
    (hS_meas : MeasurableSet S)
    (hS_zero : grassmannian (k + m) k (Nat.le_add_right k m) S = 0) :
    (volume : Measure (Mat k m)) {A : Mat k m | graphSub A ∈ S} = 0 := by
  let μO := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.orthogonalGroup (Fin (k + m)) ℝ))
  have hgphP_meas : Measurable (gphP (k := k) (m := m)) := measurable_gphP k m
  have hW_meas : MeasurableSet
      {x : ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) ×
        Matrix.orthogonalGroup (Fin (k + m)) ℝ |
        rotate x.2 (graphSub (gphP x.1)) ∉ S} := by
    have hm1 : Measurable (fun x : ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) ×
        Matrix.orthogonalGroup (Fin (k + m)) ℝ ↦ graphSub (gphP x.1)) :=
      (measurable_graphSub k m).comp (hgphP_meas.comp measurable_fst)
    have hm : Measurable (fun x : ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) ×
        Matrix.orthogonalGroup (Fin (k + m)) ℝ ↦
        rotate x.2 (graphSub (gphP x.1))) :=
      measurable_rotate_pair measurable_snd hm1
    exact (hm hS_meas).compl
  haveI : IsProbabilityMeasure μO := ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin (k + m)) ℝ)]
    exact Measure.haarMeasure_self⟩
  have h1 : ∀ᵐ p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ),
      ∀ᵐ Q ∂μO, rotate Q (graphSub (gphP p)) ∉ S := by
    refine Eventually.of_forall fun p ↦ ?_
    rw [ae_iff]
    have hpre : {Q : Matrix.orthogonalGroup (Fin (k + m)) ℝ | ¬ rotate Q (graphSub (gphP p)) ∉ S} =
        (fun Q ↦ rotate Q (graphSub (gphP p))) ⁻¹' S := by ext Q; simp
    rw [hpre, ← Measure.map_apply (measurable_rotate_left _) hS_meas,
      map_rotate_haarO_eq_grassmannian, hS_zero]
  have h2 : ∀ᵐ Q ∂μO, ∀ᵐ p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ),
      rotate Q (graphSub (gphP p)) ∉ S :=
    (Measure.ae_ae_comm (μ := (volume : Measure ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ))))
      (ν := μO) (p := fun p Q ↦ rotate Q (graphSub (gphP p)) ∉ S) hW_meas).mp h1
  obtain ⟨Q, hQ⟩ := h2.exists
  -- Check `rotate Q (graphSub (gphP p)) = graphSub (gphP (actP Q p))` when both upper blocks are invertible.
  have hrot_eq : ∀ p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ),
      (Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 →
      (Matrix.of (actP Q p).1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 →
      rotate Q (graphSub (gphP p)) = graphSub (gphP (actP Q p)) := by
    intro p hp1 hq1
    let q := actP Q p
    have hjoin_q : joinP q = (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) * joinP p := by
      ext i j; refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp [q, actP, joinP, cutP]
    have hp_unit : IsUnit (Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ).det :=
      isUnit_iff_ne_zero.mpr hp1
    have hq_unit : IsUnit (Matrix.of q.1 : Matrix (Fin k) (Fin k) ℝ).det :=
      isUnit_iff_ne_zero.mpr hq1
    apply Subtype.ext
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((rotate Q _).2.trans (graphSub _).2.symm)
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    -- Express `graphEmb' (gphP p) u` as `(joinP p) * (p.1⁻¹ * u)`.
    let c : Fin k → ℝ := (Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ)⁻¹.mulVec u
    have hgp : graphEmb' (gphP p) u = WithLp.toLp 2 ((joinP p).mulVec c) := by
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
      · have h1 : (Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ).mulVec c = fun i ↦ u i := by
          rw [show c = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hp_unit,
            Matrix.one_mulVec]
        simpa [graphEmb'_apply, glue, joinP, Matrix.mulVec, dotProduct] using (congrFun h1 a).symm
      · have h2 : (Matrix.of p.2 : Matrix (Fin m) (Fin k) ℝ).mulVec c =
            (gphP p).mulVec u := by
          rw [show c = _ from rfl, Matrix.mulVec_mulVec]; rfl
        simpa [graphEmb'_apply, glue, joinP, Matrix.mulVec, dotProduct] using (congrFun h2 a).symm
    let v : E k := WithLp.toLp 2 ((Matrix.of q.1 : Matrix (Fin k) (Fin k) ℝ).mulVec c)
    refine ⟨v, ?_⟩
    rw [hgp]
    ext i
    have hQv : (Matrix.toEuclideanLin (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ)
        (WithLp.toLp 2 ((joinP p).mulVec c))) i = ((joinP q).mulVec c) i := by
      rw [hjoin_q, ← Matrix.mulVec_mulVec]; rfl
    rw [hQv]
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
    · simpa [graphEmb'_apply, glue, joinP, v, Matrix.mulVec, dotProduct]
    · have h2 : (gphP q).mulVec v = (Matrix.of q.2 : Matrix (Fin m) (Fin k) ℝ).mulVec c := by
        change (Matrix.of q.2 * (Matrix.of q.1)⁻¹).mulVec
          ((Matrix.of q.1 : Matrix (Fin k) (Fin k) ℝ).mulVec c) = _
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hq_unit,
          Matrix.mul_one]
      simpa [graphEmb'_apply, glue, joinP, Matrix.mulVec, dotProduct] using (congrFun h2 a)
  -- `actP Q` is a linear equivalence on `(Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)`.
  have hQ_inv : (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) *
      (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
  have hQ_inv' : (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).transpose *
      (Q : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2
  have hact_inv : ∀ M N : Matrix (Fin (k + m)) (Fin (k + m)) ℝ, M * N = 1 →
      ∀ p, actP M (actP N p) = p := by
    intro M N hMN p
    have hjc : ∀ G : Matrix (Fin (k + m)) (Fin k) ℝ, joinP (cutP G) = G := by
      intro G; ext i j; refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp [joinP, cutP]
    have hcj : ∀ q : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ), cutP (joinP q) = q := by
      intro q; refine Prod.ext ?_ ?_ <;> funext i j <;> simp [joinP, cutP]
    change cutP (M * joinP (cutP (N * joinP p))) = p
    rw [hjc, ← Matrix.mul_assoc, hMN, Matrix.one_mul, hcj]
  let eQ : ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) ≃ₗ[ℝ]
      ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ)) :=
    LinearEquiv.ofLinear (actP Q.1) (actP Q.1.transpose)
      (LinearMap.ext fun p ↦ hact_inv _ _ hQ_inv p)
      (LinearMap.ext fun p ↦ hact_inv _ _ hQ_inv' p)
  haveI : (volume : Measure ((Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    haveI : (volume : Measure (Fin k → Fin k → ℝ)).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin k ↦ (volume : Measure (Fin k → ℝ)))
    haveI : (volume : Measure (Fin m → Fin k → ℝ)).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin m ↦ (volume : Measure (Fin k → ℝ)))
    exact Measure.prod.instIsAddHaarMeasure _ _
  -- Almost every `k × k` matrix is invertible.
  have hae_det : ∀ᵐ M : Fin k → Fin k → ℝ, (Matrix.of M : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 := by
    have hcont : Continuous fun x : (Fin k → Fin k → ℝ) × ℝ ↦
        (Matrix.of x.1 + x.2 • (1 : Matrix (Fin k) (Fin k) ℝ)).det :=
      Continuous.matrix_det (continuous_fst.add (continuous_snd.smul continuous_const))
    have hSm : MeasurableSet {x : (Fin k → Fin k → ℝ) × ℝ |
        (Matrix.of x.1 + x.2 • (1 : Matrix (Fin k) (Fin k) ℝ)).det ≠ 0} :=
      (measurableSet_eq_fun hcont.measurable measurable_const).compl
    have ha1 : ∀ᵐ A : Fin k → Fin k → ℝ, ∀ᵐ t : ℝ,
        (Matrix.of A + t • (1 : Matrix (Fin k) (Fin k) ℝ)).det ≠ 0 := by
      refine Eventually.of_forall fun A ↦ ?_
      have hfin := Polynomial.finite_setOfPred_isRoot
        (Matrix.charpoly_monic (-(Matrix.of A : Matrix (Fin k) (Fin k) ℝ))).ne_zero
      refine ae_iff.2 (measure_mono_null (fun t ht ↦ ?_) (hfin.measure_zero volume))
      have ht' : (Matrix.of A + t • (1 : Matrix (Fin k) (Fin k) ℝ)).det = 0 := not_not.1 ht
      change Polynomial.eval t (Matrix.charpoly (-(Matrix.of A : Matrix (Fin k) (Fin k) ℝ))) = 0
      have he : Matrix.scalar (Fin k) t - -(Matrix.of A : Matrix (Fin k) (Fin k) ℝ) =
          Matrix.of A + t • (1 : Matrix (Fin k) (Fin k) ℝ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, add_comm]
      rw [Matrix.eval_charpoly, he]; exact ht'
    obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm hSm).1 ha1).exists
    have h2 := (measurePreserving_add_right (volume : Measure (Fin k → Fin k → ℝ))
      (fun i j ↦ -(t • (1 : Matrix (Fin k) (Fin k) ℝ)) i j)).quasiMeasurePreserving.ae ht
    filter_upwards [h2] with A hA
    have he : (Matrix.of (A + fun i j ↦ -(t • (1 : Matrix (Fin k) (Fin k) ℝ)) i j) +
        t • (1 : Matrix (Fin k) (Fin k) ℝ)) = Matrix.of A := by ext i j; simp
    rwa [he] at hA
  have hae_det_p : ∀ᵐ p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ),
      (Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_det
  have hae_pre : ∀ᵐ q : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ),
      (Matrix.of (eQ.symm q).1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 ∧
      rotate Q (graphSub (gphP (eQ.symm q))) ∉ S := by
    have hnull : volume {p : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) |
        ¬ ((Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 ∧
           rotate Q (graphSub (gphP p)) ∉ S)} = 0 :=
      ae_iff.mp (hae_det_p.and hQ)
    rw [ae_iff]
    have hsub : {q | ¬ ((Matrix.of (eQ.symm q).1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 ∧
        rotate Q (graphSub (gphP (eQ.symm q))) ∉ S)} =
        eQ.symm ⁻¹' {p | ¬ ((Matrix.of p.1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 ∧
        rotate Q (graphSub (gphP p)) ∉ S)} := rfl
    rw [hsub, Measure.addHaar_preimage_linearEquiv, hnull, mul_zero]
  have hae_q : ∀ᵐ q : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ),
      (Matrix.of q.1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 ∧ graphSub (gphP q) ∉ S := by
    filter_upwards [hae_det_p, hae_pre] with q hq1 ⟨hp1, hnotS⟩
    refine ⟨hq1, ?_⟩
    have hact_eq : actP Q.1 (eQ.symm q) = q := eQ.apply_symm_apply q
    have hrot := hrot_eq (eQ.symm q) hp1 (hact_eq.symm ▸ hq1)
    rw [hact_eq] at hrot
    rwa [← hrot]
  -- Fubini on `q = (M, B)` to fix one invertible `M`.
  have hq_meas : MeasurableSet {q : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) |
      (Matrix.of q.1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 ∧ graphSub (gphP q) ∉ S} := by
    have hdet_m : Measurable (fun q : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) ↦
        (Matrix.of q.1 : Matrix (Fin k) (Fin k) ℝ).det) := by
      have hc : Continuous fun A : Fin k → Fin k → ℝ ↦ (Matrix.of A : Matrix (Fin k) (Fin k) ℝ).det :=
        Continuous.matrix_det continuous_id
      exact hc.measurable.comp measurable_fst
    have h1 : MeasurableSet {q : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) |
        (Matrix.of q.1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0} :=
      (measurableSet_eq_fun hdet_m measurable_const).compl
    have h2 : MeasurableSet {q : (Fin k → Fin k → ℝ) × (Fin m → Fin k → ℝ) |
        graphSub (gphP q) ∉ S} :=
      (((measurable_graphSub k m).comp hgphP_meas) hS_meas).compl
    exact h1.inter h2
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hq_meas] at hae_q
  obtain ⟨M, hM⟩ := hae_q.exists
  obtain ⟨B₀, hMdet, _⟩ := hM.exists
  have hM_unit : IsUnit (Matrix.of M : Matrix (Fin k) (Fin k) ℝ).det :=
    isUnit_iff_ne_zero.mpr hMdet
  let rmulM : (Fin m → Fin k → ℝ) ≃ₗ[ℝ] (Fin m → Fin k → ℝ) :=
    { toFun := fun B i j ↦ (Matrix.of B * (Matrix.of M : Matrix (Fin k) (Fin k) ℝ)⁻¹) i j
      invFun := fun A i j ↦ (Matrix.of A * (Matrix.of M : Matrix (Fin k) (Fin k) ℝ)) i j
      map_add' := fun A B ↦ by
        funext i j; simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        funext i j; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      left_inv := fun B ↦ by
        have h1 : Matrix.of B * (Matrix.of M : Matrix (Fin k) (Fin k) ℝ)⁻¹ * Matrix.of M = Matrix.of B := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM_unit, Matrix.mul_one]
        funext i j; exact congrFun (congrFun h1 i) j
      right_inv := fun A ↦ by
        have h1 : Matrix.of A * (Matrix.of M : Matrix (Fin k) (Fin k) ℝ) * (Matrix.of M)⁻¹ = Matrix.of A := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_unit, Matrix.mul_one]
        funext i j; exact congrFun (congrFun h1 i) j }
  haveI : (volume : Measure (Fin m → Fin k → ℝ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin m ↦ (volume : Measure (Fin k → ℝ)))
  have hB_null : (volume : Measure (Fin m → Fin k → ℝ))
      {B : Fin m → Fin k → ℝ | graphSub (Matrix.of (rmulM B)) ∈ S} = 0 := by
    have h1 : (volume : Measure (Fin m → Fin k → ℝ))
        {B | ¬ ((Matrix.of M : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 ∧ graphSub (gphP (M, B)) ∉ S)} = 0 :=
      ae_iff.mp hM
    refine measure_mono_null (fun B hB ↦ ?_) h1
    intro ⟨_, hnot⟩; exact hnot hB
  have hA_null : (volume : Measure (Fin m → Fin k → ℝ))
      {A : Fin m → Fin k → ℝ | graphSub (Matrix.of A) ∈ S} = 0 := by
    have hsub : {A : Fin m → Fin k → ℝ | graphSub (Matrix.of A) ∈ S} =
        rmulM.symm ⁻¹' {B : Fin m → Fin k → ℝ | graphSub (Matrix.of (rmulM B)) ∈ S} := by
      ext A; simp [rmulM.apply_symm_apply]
    rw [hsub, Measure.addHaar_preimage_linearEquiv, hB_null, mul_zero]
  exact hA_null

/-- Reverse transfer: a bound for `grassmannian (k+m) k`-a.e. `k`-plane implies the bound for
`volume`-a.e. matrix `A : Mat k m`. -/
theorem ae_sing_of_ae_grassmannian {k m : ℕ} (F : Set (Z k m)) (b : ℝ≥0∞)
    (h : ∀ᵐ U ∂grassmannian (k + m) k (Nat.le_add_right k m),
      dimH (singletonSection (glue k m '' F) U.1) ≤ b) :
    ∀ᵐ A : Mat k m, dimH (sing A F) ≤ b := by
  let μG := grassmannian (k + m) k (Nat.le_add_right k m)
  let S₀ : Set (Gr (k + m) k) := {U | ¬ dimH (singletonSection (glue k m '' F) U.1) ≤ b}
  have hS₀ : μG S₀ = 0 := ae_iff.mp h
  let S : Set (Gr (k + m) k) := toMeasurable μG S₀
  have hA_null := volume_preimage_graphSub_eq_zero S (measurableSet_toMeasurable μG S₀)
    ((measure_toMeasurable S₀).trans hS₀)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hA_null] with A hA
  rw [dimH_sing_eq_graphSub]
  by_contra hgt
  exact hA (subset_toMeasurable μG S₀ hgt)

end ReverseTransfer

/-! ### Part 2: Finite `t`-energy ⇒ `dimH ≥ t` and Frostman `s` ⇒ finite `t`-energy -/

section EnergyDimH

/-- If a finite measure `ν` supported on `S` (`ν Sᶜ = 0`, `0 < ν S`) has finite `t`-energy
(`t > 0`), then `ENNReal.ofReal t ≤ dimH S`. -/
private theorem dimH_ge_of_finite_energy {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] {S : Set X} {t : ℝ}
    (ht : 0 < t) (hpos : 0 < ν S) (hsupp : ν Sᶜ = 0)
    (henergy : ∫⁻ x, ∫⁻ y, (edist x y)⁻¹ ^ t ∂ν ∂ν < ⊤) :
    ENNReal.ofReal t ≤ dimH S := by
  -- Define potential `pot x := ∫⁻ y, (edist x y)⁻¹ ^ t ∂ν`.
  let pot : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, (edist x y)⁻¹ ^ t ∂ν
  have hpot_int : ∫⁻ x, pot x ∂ν < ⊤ := henergy
  have hpot_ae : ∀ᵐ x ∂ν, pot x < ⊤ := ae_lt_top' (by
    have hmeas : Measurable (fun p : X × X ↦ (edist p.1 p.2)⁻¹ ^ t) :=
      (continuous_edist.measurable.inv).pow_const t
    exact (hmeas.lintegral_prod_right').aemeasurable) hpot_int.ne
  -- Find a finite threshold `C > 0` such that `ν {x | pot x ≤ C} > 0`.
  have hunion : (⋃ n : ℕ, {x | pot x ≤ (n + 1 : ℝ≥0∞)}) = {x | pot x < ⊤} := by
    ext x
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨n, hn⟩; exact hn.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ENNReal.one_lt_top⟩)
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge (pot x).toReal
      refine ⟨n, ?_⟩
      rw [← ENNReal.ofReal_toReal hx.ne]
      have h1 : (pot x).toReal ≤ ((n : ℝ) + 1) := by linarith
      exact (ENNReal.ofReal_le_ofReal h1).trans (by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one])
  have hpos_lt : 0 < ν {x | pot x < ⊤} := by
    have hcompl : ν {x | pot x < ⊤}ᶜ = 0 := ae_iff.mp hpot_ae
    have huniv : 0 < ν univ := hpos.trans_le (measure_mono (subset_univ S))
    have hle : ν univ ≤ ν {x | pot x < ⊤} + ν {x | pot x < ⊤}ᶜ := by
      calc ν univ = ν ({x | pot x < ⊤} ∪ {x | pot x < ⊤}ᶜ) := by rw [union_compl_self]
        _ ≤ _ := measure_union_le _ _
    rw [hcompl, add_zero] at hle
    exact huniv.trans_le hle
  obtain ⟨n, hn_pos⟩ : ∃ n : ℕ, 0 < ν {x | pot x ≤ (n + 1 : ℝ≥0∞)} := by
    by_contra hall
    push Not at hall
    have hzero : ν (⋃ n : ℕ, {x | pot x ≤ (n + 1 : ℝ≥0∞)}) = 0 :=
      measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n)
    rw [hunion] at hzero
    exact hpos_lt.ne' hzero
  let C : ℝ≥0∞ := (n + 1 : ℝ≥0∞)
  have hC_pos : 0 < C := by positivity
  have hC_lt_top : C < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ENNReal.one_lt_top⟩
  let G : Set X := {x | pot x ≤ C}
  have hSG_pos : 0 < ν (S ∩ G) := by
    have hdiff : ν (G \ S) = 0 := measure_mono_null (fun _ h ↦ h.2) hsupp
    have hle : ν G ≤ ν (S ∩ G) + ν (G \ S) := by
      calc ν G ≤ ν ((S ∩ G) ∪ (G \ S)) := measure_mono fun x hx ↦ by
            by_cases hS : x ∈ S
            · exact Or.inl ⟨hS, hx⟩
            · exact Or.inr ⟨hx, hS⟩
        _ ≤ _ := measure_union_le _ _
    rw [hdiff, add_zero] at hle
    exact hn_pos.trans_le hle
  -- Ball bound on `G`: for `x ∈ G` and `0 < r < ⊤`, `ν (closedEBall x r) ≤ C * r ^ t`.
  have hball : ∀ x ∈ G, ∀ r : ℝ≥0∞, r ≠ 0 → r ≠ ⊤ → ν (Metric.closedEBall x r) ≤ C * r ^ t := by
    intro x hx r hr0 hrtop
    have h1 : r⁻¹ ^ t * ν (Metric.closedEBall x r) ≤ pot x := by
      rw [← setLIntegral_const]
      calc ∫⁻ _y in Metric.closedEBall x r, r⁻¹ ^ t ∂ν
          ≤ ∫⁻ y in Metric.closedEBall x r, (edist x y)⁻¹ ^ t ∂ν := by
            refine setLIntegral_mono' Metric.isClosed_closedEBall.measurableSet fun y hy ↦ ?_
            refine ENNReal.rpow_le_rpow ?_ ht.le
            exact ENNReal.inv_le_inv.mpr (by rwa [edist_comm])
        _ ≤ ∫⁻ y, (edist x y)⁻¹ ^ t ∂ν := setLIntegral_le_lintegral _ _
    have h2 : r⁻¹ ^ t * ν (Metric.closedEBall x r) ≤ C := h1.trans hx
    have hmul : r ^ t * (r⁻¹ ^ t * ν (Metric.closedEBall x r)) ≤ r ^ t * C :=
      mul_le_mul_right h2 (r ^ t)
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ ht.le, ENNReal.mul_inv_cancel hr0 hrtop,
      ENNReal.one_rpow, one_mul] at hmul
    exact hmul.trans_eq (mul_comm _ _)
  -- Also singleton mass at `x ∈ G` is 0.
  have hsing_zero : ∀ x ∈ G, ν (Metric.closedEBall x 0) = 0 := by
    intro x hx
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hC_real : 0 < C.toReal := ENNReal.toReal_pos hC_pos.ne' hC_lt_top.ne
    let δ : ℝ := min 1 (((ε : ℝ) / (2 * C.toReal)) ^ (1 / t))
    have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hδ_le : ν (Metric.closedEBall x 0) ≤ C * (ENNReal.ofReal δ) ^ t :=
      (measure_mono (Metric.closedEBall_subset_closedEBall bot_le)).trans
        (hball x hx (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos).ne' ENNReal.ofReal_ne_top)
    refine hδ_le.trans ?_
    rw [ENNReal.ofReal_rpow_of_pos hδ_pos, ← ENNReal.ofReal_toReal hC_lt_top.ne,
      ← ENNReal.ofReal_mul hC_real.le, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have hpow : δ ^ t ≤ (ε : ℝ) / (2 * C.toReal) := by
      calc δ ^ t ≤ (((ε : ℝ) / (2 * C.toReal)) ^ (1 / t)) ^ t :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) ht.le
        _ = (ε : ℝ) / (2 * C.toReal) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht.ne', Real.rpow_one]
    have hε0 : (0 : ℝ) < (ε : ℝ) := hε
    calc C.toReal * δ ^ t ≤ C.toReal * ((ε : ℝ) / (2 * C.toReal)) := by gcongr
      _ = (ε : ℝ) / 2 := by field_simp [hC_real.ne']
      _ ≤ (ε : ℝ) := by linarith
  -- Apply `Measure.le_hausdorffMeasure` to `C⁻¹ • ν.restrict G`.
  have hG_meas : MeasurableSet G := by
    have hm : Measurable pot :=
      ((continuous_edist.measurable.inv).pow_const t).lintegral_prod_right'
    exact measurableSet_le hm measurable_const
  have hle_H : C⁻¹ • ν.restrict G ≤ μH[t] := by
    refine Measure.le_hausdorffMeasure t (C⁻¹ • ν.restrict G) 1 zero_lt_one fun U hU ↦ ?_
    have hbound : ν (U ∩ G) ≤ C * Metric.ediam U ^ t := by
      by_cases hne : (U ∩ G).Nonempty
      · obtain ⟨x, hxU, hxG⟩ := hne
        have hsub : U ⊆ Metric.closedEBall x (Metric.ediam U) := fun y hy ↦ by
          rw [Metric.mem_closedEBall]
          exact Metric.edist_le_ediam_of_mem hy hxU
        have hd_ne_top : Metric.ediam U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hU
        by_cases hd0 : Metric.ediam U = 0
        · have hsub0 : U ∩ G ⊆ Metric.closedEBall x 0 :=
            Set.inter_subset_left.trans (hd0 ▸ hsub)
          rw [measure_mono_null hsub0 (hsing_zero x hxG)]
          exact bot_le
        · exact (measure_mono (Set.inter_subset_left.trans hsub)).trans
            (hball x hxG (Metric.ediam U) hd0 hd_ne_top)
      · have hemp : U ∩ G = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        rw [hemp, measure_empty]; exact bot_le
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hG_meas]
    calc C⁻¹ * ν (U ∩ G)
        ≤ C⁻¹ * (C * Metric.ediam U ^ t) := by gcongr
      _ = Metric.ediam U ^ t := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC_pos.ne' hC_lt_top.ne, one_mul]
  have hH_pos : 0 < μH[t] S := by
    have h1 : (C⁻¹ • ν.restrict G) S ≤ μH[t] S := hle_H S
    have h2 : 0 < (C⁻¹ • ν.restrict G) S := by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hG_meas]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hC_lt_top.ne) hSG_pos.ne'
    exact h2.trans_le h1
  -- Deduce `ENNReal.ofReal t ≤ dimH S`.
  by_contra hlt
  push Not at hlt
  rw [ENNReal.ofReal_eq_coe_nnreal ht.le] at hlt
  have hzero := hausdorffMeasure_of_dimH_lt hlt
  exact hH_pos.ne' hzero

/-- Any finite `s`-Frostman measure has finite `t`-energy for `0 < t < s`. -/
private lemma lintegral_edist_rpow_lt_top_of_frost {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {s t C : ℝ} (ht : 0 < t) (hts : t < s) (hC : 0 ≤ C) (hμ : Frost μ s C) :
    ∫⁻ x, ∫⁻ y, (edist x y)⁻¹ ^ t ∂μ ∂μ < ⊤ := by
  have hs : 0 < s := ht.trans hts
  -- Uniform bound on the inner integral for every `x`.
  have hinner : ∀ x : X, ∫⁻ y, (edist x y)⁻¹ ^ t ∂μ ≤
      μ univ + ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ t * C) *
        ENNReal.ofReal ((2 : ℝ) ^ (t - s)) ^ n := by
    intro x
    -- Decompose `X` into `{y | 1 < edist x y}`, `{y | edist x y = 0}`, and dyadic annuli.
    let A0 : Set X := {y | 1 < edist x y}
    let Z0 : Set X := {y | edist x y = 0}
    let An : ℕ → Set X := fun n ↦
      {y | ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) < edist x y ∧
           edist x y ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)}
    have hZ0 : μ Z0 = 0 := by
      refine le_antisymm ?_ bot_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      by_cases hC0 : C = 0
      · have h1 : μ Z0 ≤ μ (Metric.closedBall x 1) := measure_mono fun y hy ↦ by
          rw [Metric.mem_closedBall, ← edist_le_ofReal zero_le_one, edist_comm, hy]; exact bot_le
        have h2 := hμ x 1 one_pos
        rw [hC0, zero_mul, ENNReal.ofReal_zero] at h2
        exact (h1.trans h2).trans bot_le
      · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
        let δ : ℝ := min 1 (((ε : ℝ) / (2 * C)) ^ (1 / s))
        have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
        have hsub : Z0 ⊆ Metric.closedBall x δ := fun y hy ↦ by
          rw [Metric.mem_closedBall, ← edist_le_ofReal hδ_pos.le, edist_comm, hy]; exact bot_le
        refine ((measure_mono hsub).trans (hμ x δ hδ_pos)).trans ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        have hpow : δ ^ s ≤ (ε : ℝ) / (2 * C) := by
          calc δ ^ s ≤ (((ε : ℝ) / (2 * C)) ^ (1 / s)) ^ s :=
                Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hs.le
            _ = (ε : ℝ) / (2 * C) := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]
        have hε0 : (0 : ℝ) < (ε : ℝ) := hε
        calc C * δ ^ s ≤ C * ((ε : ℝ) / (2 * C)) := by gcongr
          _ = (ε : ℝ) / 2 := by field_simp [hCpos.ne']
          _ ≤ (ε : ℝ) := by linarith
    have hcov : (univ : Set X) ⊆ A0 ∪ Z0 ∪ ⋃ n : ℕ, An n := by
      intro y _
      by_cases h1 : 1 < edist x y
      · exact Or.inl (Or.inl h1)
      · by_cases h0 : edist x y = 0
        · exact Or.inl (Or.inr h0)
        · right
          push Not at h1
          have hpos : 0 < (edist x y).toReal :=
            ENNReal.toReal_pos h0 (ne_top_of_le_ne_top ENNReal.one_ne_top h1)
          have hle1 : (edist x y).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
          have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) < (edist x y).toReal := by
            have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
                (tendsto_add_atTop_nat 1)
            exact (htend.eventually (gt_mem_nhds hpos)).exists
          let n := Nat.find hex
          have hn1 : (2 : ℝ)⁻¹ ^ (n + 1) < (edist x y).toReal := Nat.find_spec hex
          have hn2 : (edist x y).toReal ≤ (2 : ℝ)⁻¹ ^ n := by
            match hn : n with
            | 0 => simpa using hle1
            | m + 1 => exact not_lt.mp (Nat.find_min hex (by omega))
          refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
          · rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h1)]
            exact ENNReal.ofReal_lt_ofReal_iff hpos |>.mpr hn1
          · rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h1)]
            exact ENNReal.ofReal_le_ofReal hn2
    have hA0_le : ∫⁻ y in A0, (edist x y)⁻¹ ^ t ∂μ ≤ μ univ := by
      calc ∫⁻ y in A0, (edist x y)⁻¹ ^ t ∂μ
          ≤ ∫⁻ _y in A0, (1 : ℝ≥0∞) ∂μ := by
            refine setLIntegral_mono' (isOpen_lt continuous_const (continuous_edist.comp
              (continuous_const.prodMk continuous_id))).measurableSet fun y hy ↦ ?_
            have hinv : (edist x y)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hy.le
            exact (ENNReal.rpow_le_rpow hinv ht.le).trans_eq (ENNReal.one_rpow t)
        _ = μ A0 := by rw [setLIntegral_const, one_mul]
        _ ≤ μ univ := measure_mono (subset_univ _)
    have hAn_le : ∀ n : ℕ, ∫⁻ y in An n, (edist x y)⁻¹ ^ t ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ t * C) * ENNReal.ofReal ((2 : ℝ) ^ (t - s)) ^ n := by
      intro n
      have hAn_meas : MeasurableSet (An n) :=
        (isOpen_lt continuous_const (continuous_edist.comp
          (continuous_const.prodMk continuous_id))).measurableSet.inter
        (isClosed_le (continuous_edist.comp
          (continuous_const.prodMk continuous_id)) continuous_const).measurableSet
      have hsub : An n ⊆ Metric.closedBall x ((2 : ℝ)⁻¹ ^ n) := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_comm, ← edist_le_ofReal (by positivity)]
        exact hy.2
      calc ∫⁻ y in An n, (edist x y)⁻¹ ^ t ∂μ
          ≤ ∫⁻ _y in An n, (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)))⁻¹ ^ t ∂μ := by
            refine setLIntegral_mono' hAn_meas fun y hy ↦ ?_
            exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr hy.1.le) ht.le
        _ = (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)))⁻¹ ^ t * μ (An n) := setLIntegral_const _ _
        _ ≤ (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)))⁻¹ ^ t * ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ n) ^ s) := by
            gcongr
            exact (measure_mono hsub).trans (hμ x ((2 : ℝ)⁻¹ ^ n) (by positivity))
        _ = ENNReal.ofReal ((2 : ℝ) ^ t * C) * ENNReal.ofReal ((2 : ℝ) ^ (t - s)) ^ n := by
            rw [← ENNReal.ofReal_inv_of_pos (by positivity),
              ENNReal.ofReal_rpow_of_pos (by positivity),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1 : (((2 : ℝ)⁻¹ ^ (n + 1))⁻¹) ^ t = (2 : ℝ) ^ t * ((2 : ℝ) ^ t) ^ n := by
              rw [inv_pow, inv_inv, pow_succ', Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity), mul_comm (n : ℝ) t,
                Real.rpow_mul (by positivity), Real.rpow_natCast]
            have h2 : ((2 : ℝ)⁻¹ ^ n) ^ s = ((2 : ℝ) ^ (-s)) ^ n := by
              rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg (by positivity),
                ← Real.rpow_mul (by positivity), mul_comm (- (n : ℝ)) s,
                show s * -(n : ℝ) = (-s) * (n : ℝ) by ring, Real.rpow_mul (by positivity),
                Real.rpow_natCast]
            have h3 : ((2 : ℝ) ^ t) ^ n * ((2 : ℝ) ^ (-s)) ^ n = ((2 : ℝ) ^ (t - s)) ^ n := by
              rw [← mul_pow, ← Real.rpow_add two_pos, sub_eq_add_neg]
            rw [h1, h2]
            calc (2 : ℝ) ^ t * ((2 : ℝ) ^ t) ^ n * (C * ((2 : ℝ) ^ (-s)) ^ n)
                = ((2 : ℝ) ^ t * C) * (((2 : ℝ) ^ t) ^ n * ((2 : ℝ) ^ (-s)) ^ n) := by ring
              _ = (2 : ℝ) ^ t * C * ((2 : ℝ) ^ (t - s)) ^ n := by rw [h3]
    calc ∫⁻ y, (edist x y)⁻¹ ^ t ∂μ
        = ∫⁻ y in univ, (edist x y)⁻¹ ^ t ∂μ := (setLIntegral_univ _).symm
      _ ≤ ∫⁻ y in (A0 ∪ Z0 ∪ ⋃ n : ℕ, An n), (edist x y)⁻¹ ^ t ∂μ :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ y in A0, (edist x y)⁻¹ ^ t ∂μ) + (∫⁻ y in Z0, (edist x y)⁻¹ ^ t ∂μ) +
            ∑' n : ℕ, ∫⁻ y in An n, (edist x y)⁻¹ ^ t ∂μ := by
          refine (lintegral_union_le _ _ _).trans ?_
          exact add_le_add (lintegral_union_le _ _ _) (lintegral_iUnion_le _ _)
      _ ≤ μ univ + 0 + ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ t * C) *
            ENNReal.ofReal ((2 : ℝ) ^ (t - s)) ^ n := by
          rw [setLIntegral_measure_zero Z0 _ hZ0]
          exact add_le_add (add_le_add hA0_le le_rfl) (ENNReal.tsum_le_tsum hAn_le)
      _ = _ := by rw [add_zero]
  -- The geometric series is finite since `2^(t - s) < 1`.
  have hgeom_lt : ENNReal.ofReal ((2 : ℝ) ^ (t - s)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have htsum_lt : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ t * C) *
      ENNReal.ofReal ((2 : ℝ) ^ (t - s)) ^ n) < ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hgeom_lt))
  calc ∫⁻ x, ∫⁻ y, (edist x y)⁻¹ ^ t ∂μ ∂μ
      ≤ ∫⁻ _x, (μ univ + ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ t * C) *
          ENNReal.ofReal ((2 : ℝ) ^ (t - s)) ^ n) ∂μ := lintegral_mono hinner
    _ = (μ univ + ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ t * C) *
          ENNReal.ofReal ((2 : ℝ) ^ (t - s)) ^ n) * μ univ := by rw [lintegral_const]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ, htsum_lt⟩)
        (measure_lt_top μ univ)

end EnergyDimH

/-! ### Part 3: Single-step reduction `k → k + 1` via shear projection -/

section StepReduction

/-- Split `E (k + 1)` into `(E k, ℝ)` (first `k` coordinates and last coordinate). -/
private def splitE {k : ℕ} (u : E (k + 1)) : E k × ℝ :=
  (WithLp.toLp 2 fun i : Fin k ↦ u (Fin.castSucc i), u (Fin.last k))

/-- Join `(E k, ℝ)` back into `E (k + 1)`. -/
private def joinE {k : ℕ} (p : E k × ℝ) : E (k + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin k ↦ p.1 i) p.2)

/-- Split a matrix `A : Mat (k + 1) m` into `(A₀ : Mat k m, c : E m)` (first `k` columns and last column). -/
private def splitMat {k m : ℕ} (A : Mat (k + 1) m) : Mat k m × E m :=
  (Matrix.of fun i j ↦ A i (Fin.castSucc j), WithLp.toLp 2 fun i ↦ A i (Fin.last k))

/-- Join `(A₀ : Mat k m, c : E m)` back into `Mat (k + 1) m`. -/
private def joinMat {k m : ℕ} (p : Mat k m × E m) : Mat (k + 1) m :=
  Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l : Fin k ↦ p.1 i l) (p.2 i) j

private lemma joinMat_splitMat {k m : ℕ} (A : Mat (k + 1) m) : joinMat (splitMat A) = A := by
  ext i j
  refine Fin.lastCases ?_ (fun l ↦ ?_) j <;> simp [joinMat, splitMat]

private lemma splitMat_joinMat {k m : ℕ} (p : Mat k m × E m) : splitMat (joinMat p) = p := by
  refine Prod.ext ?_ ?_
  · ext i j; simp [splitMat, joinMat]
  · ext i; simp [splitMat, joinMat]

/-- The shear projection `π_{w, d} : Z (k + 1) m → Z k m` sending `(u, u_last, z)` to
`(u - u_last • w, z - u_last • d)`. -/
private def shearProj {k m : ℕ} (w : E k) (d : E m) (x : Z (k + 1) m) : Z k m :=
  let sp := splitE x.1
  (sp.1 - sp.2 • w, x.2 - sp.2 • d)

private lemma continuous_shearProj {k m : ℕ} (w : E k) (d : E m) :
    Continuous (shearProj w d : Z (k + 1) m → Z k m) := by
  have h1 : Continuous (fun x : Z (k + 1) m ↦ (splitE x.1).1) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) (Fin.castSucc i)).comp continuous_fst)
  have h2 : Continuous (fun x : Z (k + 1) m ↦ (splitE x.1).2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).comp continuous_fst
  exact (h1.sub (h2.smul continuous_const)).prodMk (continuous_snd.sub (h2.smul continuous_const))

private lemma PA_shearProj {k m : ℕ} (A₀ : Mat k m) (c : E m) (w : E k) (x : Z (k + 1) m) :
    PA A₀ (shearProj w (Matrix.toEuclideanLin A₀ w + c) x) = PA (joinMat (A₀, c)) x := by
  ext i
  simp only [PA, shearProj, splitE, joinMat, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hsum : ∑ l : Fin k, A₀ i l * (x.1 (Fin.castSucc l) - x.1 (Fin.last k) * w l) =
      (∑ l : Fin k, A₀ i l * x.1 (Fin.castSucc l)) -
      x.1 (Fin.last k) * (∑ l : Fin k, A₀ i l * w l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  ring

private lemma shearProj_maps_sing {k m : ℕ} (K : Set (Z (k + 1) m)) (A₀ : Mat k m) (c : E m)
    (w : E k) :
    shearProj w (Matrix.toEuclideanLin A₀ w + c) '' sing (joinMat (A₀, c)) K ⊆
      sing A₀ (shearProj w (Matrix.toEuclideanLin A₀ w + c) '' K) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  rintro _ ⟨x', hx'K, rfl⟩ hPA
  rw [PA_shearProj, PA_shearProj] at hPA
  rw [hx.2 x' hx'K hPA]

/-- Linear equivalence `Mat (k + 1) m ≃ₗ[ℝ] Mat k m × E m` via `splitMat`. -/
private def splitMatEquiv (k m : ℕ) : Mat (k + 1) m ≃ₗ[ℝ] Mat k m × E m where
  toFun := splitMat
  invFun := joinMat
  left_inv := joinMat_splitMat
  right_inv := splitMat_joinMat
  map_add' A B := by
    refine Prod.ext ?_ ?_
    · ext i j; simp [splitMat]
    · ext i; simp [splitMat]
  map_smul' r A := by
    refine Prod.ext ?_ ?_
    · ext i j; simp [splitMat]
    · ext i; simp [splitMat]

/-- Measure-preserving product splitting `(Fin m → α × β) ≃ᵐ (Fin m → α) × (Fin m → β)`. -/
private lemma measurePreserving_piProd (α β : Type*) [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)] (m : ℕ) :
    MeasurePreserving (fun f : Fin m → α × β ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2))
      volume volume := by
  induction m with
  | zero =>
    refine ⟨(measurable_pi_iff.mpr fun i ↦ i.elim0).prodMk (measurable_pi_iff.mpr fun i ↦ i.elim0), ?_⟩
    symm
    refine Measure.ext fun s hs ↦ ?_
    haveI : Subsingleton ((Fin 0 → α) × (Fin 0 → β)) := inferInstance
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs_univ : s = univ := by ext y; simp [Subsingleton.elim y x, hx]
      subst hs_univ
      rw [Measure.map_apply ((measurable_pi_iff.mpr fun i ↦ i.elim0).prodMk
        (measurable_pi_iff.mpr fun i ↦ i.elim0)) MeasurableSet.univ, preimage_univ]
      rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure α)) univ *
        Measure.pi (fun _ : Fin 0 ↦ (volume : Measure β)) univ =
        Measure.pi (fun _ : Fin 0 ↦ (volume : Measure (α × β))) univ
      simp [Measure.pi_univ]
  | succ m ih =>
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α × β) (0 : Fin (m + 1))
    have hmp0 : MeasurePreserving e0 volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ α × β) 0
    have hmp1 : MeasurePreserving
        (Prod.map (id : α × β → α × β) (fun f : Fin m → α × β ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)))
        volume volume :=
      (MeasurePreserving.id volume).prod ih
    let rearr : ((α × β) × ((Fin m → α) × (Fin m → β))) →
        ((α × (Fin m → α)) × (β × (Fin m → β))) :=
      fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
    have hmp_rearr : MeasurePreserving rearr volume volume := by
      have h1 := MeasureTheory.measurePreserving_prodAssoc (volume : Measure α)
        (volume : Measure β) (volume : Measure ((Fin m → α) × (Fin m → β)))
      have h2 := (MeasurePreserving.id (volume : Measure α)).prod
        (MeasureTheory.measurePreserving_prodAssoc (volume : Measure β)
          (volume : Measure (Fin m → α)) (volume : Measure (Fin m → β))).symm
      have h3 := (MeasurePreserving.id (volume : Measure α)).prod
        ((Measure.measurePreserving_swap (μ := (volume : Measure β))
          (ν := (volume : Measure (Fin m → α)))).prod (MeasurePreserving.id (volume : Measure (Fin m → β))))
      have h4 := (MeasurePreserving.id (volume : Measure α)).prod
        (MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Fin m → α))
          (volume : Measure β) (volume : Measure (Fin m → β)))
      have h5 := (MeasureTheory.measurePreserving_prodAssoc (volume : Measure α)
        (volume : Measure (Fin m → α)) (volume : Measure (β × (Fin m → β)))).symm
      exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
    let eA := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) (0 : Fin (m + 1))).symm
    let eB := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) (0 : Fin (m + 1))).symm
    have hmpAB : MeasurePreserving (Prod.map eA eB) volume volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0).symm.prod
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm
    have hcomp := hmpAB.comp (hmp_rearr.comp (hmp1.comp hmp0))
    convert hcomp using 1
    funext f
    refine Prod.ext ?_ ?_
    · ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [e0, eA, rearr]
      · simp only [Function.comp_apply, Prod.map_apply, e0, eA, rearr,
          MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
        change (f j.succ).1 = Fin.insertNth (α := fun _ ↦ α) 0 (f 0).1
          (fun l ↦ (f (Fin.succAbove 0 l)).1) j.succ
        rw [← congrFun Fin.succAbove_zero j, Fin.insertNth_apply_succAbove]
    · ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [e0, eB, rearr]
      · simp only [Function.comp_apply, Prod.map_apply, e0, eB, rearr,
          MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
        change (f j.succ).2 = Fin.insertNth (α := fun _ ↦ β) 0 (f 0).2
          (fun l ↦ (f (Fin.succAbove 0 l)).2) j.succ
        rw [← congrFun Fin.succAbove_zero j, Fin.insertNth_apply_succAbove]

private lemma splitMat_null_iff {k m : ℕ} (S : Set (Mat k m × E m)) :
    volume (splitMat (k := k) (m := m) ⁻¹' S) = 0 ↔ volume S = 0 := by
  have hmp_row : MeasurePreserving
      (fun f : Fin (k + 1) → ℝ ↦ (fun j : Fin k ↦ f (Fin.castSucc j), f (Fin.last k)))
      volume volume := by
    have h1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    have h2 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin k → ℝ)))
    convert h2.comp h1 using 1
    funext f
    refine Prod.ext ?_ rfl
    ext j; simp [Fin.succAbove_last, Fin.init]
  have hmp1 : MeasurePreserving
      (fun A : Fin m → Fin (k + 1) → ℝ ↦
        fun i : Fin m ↦ (fun j : Fin k ↦ A i (Fin.castSucc j), A i (Fin.last k)))
      volume volume :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin m ↦ (volume : Measure (Fin (k + 1) → ℝ)))
      (fun _ : Fin m ↦ (volume : Measure ((Fin k → ℝ) × ℝ))) (fun _ ↦ hmp_row)
  have hmp2 := measurePreserving_piProd (Fin k → ℝ) ℝ m
  have hmp3 : MeasurePreserving
      (Prod.map (id : (Fin m → Fin k → ℝ) → (Fin m → Fin k → ℝ))
        (MeasurableEquiv.toLp 2 (Fin m → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))
  have hmp : MeasurePreserving (splitMat (k := k) (m := m)) volume volume :=
    hmp3.comp (hmp2.comp hmp1)
  have hpre : volume (splitMat (k := k) (m := m) ⁻¹' S) = volume S := by
    let e : Mat (k + 1) m ≃ᵐ Mat k m × E m :=
      { toFun := splitMat
        invFun := joinMat
        left_inv := joinMat_splitMat
        right_inv := splitMat_joinMat
        measurable_toFun := hmp.measurable
        measurable_invFun := by
          change Measurable (fun p : (Fin m → Fin k → ℝ) × E m ↦
            (joinMat (Matrix.of p.1, p.2) : Fin m → Fin (k + 1) → ℝ))
          refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
          refine Fin.lastCases ?_ (fun l ↦ ?_) j
          · have h1 : (fun p : (Fin m → Fin k → ℝ) × E m ↦
                joinMat (Matrix.of p.1, p.2) i (Fin.last k)) = fun p ↦ p.2 i := by
              funext p; simp [joinMat]
            rw [h1]
            exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp measurable_snd
          · have h1 : (fun p : (Fin m → Fin k → ℝ) × E m ↦
                joinMat (Matrix.of p.1, p.2) i (Fin.castSucc l)) = fun p ↦ p.1 i l := by
              funext p; simp [joinMat]
            rw [h1]
            exact (measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst) }
    change volume (e ⁻¹' S) = volume S
    rw [← e.map_apply]
    exact congrArg (fun ν : Measure _ ↦ ν S) hmp.map_eq
  rw [hpre]

/-- For `0 < t < k`, `∫⁻ z in closedBall (0 : E k) 1, (ENNReal.ofReal ‖z‖)⁻¹ ^ t ∂volume < ⊤`. -/
private lemma lintegral_ball_norm_rpow_lt_top {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (htk : t < k) :
    ∫⁻ z in Metric.closedBall (0 : E k) 1, (ENNReal.ofReal ‖z‖)⁻¹ ^ t ∂volume < ⊤ := by
  -- Use dyadic shells `2^{-(n+1)} < ‖z‖ ≤ 2^{-n}` inside `closedBall 0 1`.
  have hvol_ball : ∀ r : ℝ, 0 ≤ r →
      (volume : Measure (E k)) (Metric.closedBall (0 : E k) r) =
        ENNReal.ofReal (r ^ k) * (volume : Measure (E k)) (Metric.ball (0 : E k) 1) := by
    intro r hr
    simpa [finrank_euclideanSpace_fin] using
      (Measure.addHaar_closedBall (volume : Measure (E k)) (0 : E k) hr)
  let V1 : ℝ≥0∞ := (volume : Measure (E k)) (Metric.ball (0 : E k) 1)
  have hV1_lt : V1 < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : E k) 1).measure_lt_top
  let An : ℕ → Set (E k) := fun n ↦
    {z | (2 : ℝ)⁻¹ ^ (n + 1) < ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ)⁻¹ ^ n}
  have hcov : Metric.closedBall (0 : E k) 1 ⊆ {(0 : E k)} ∪ ⋃ n : ℕ, An n := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    by_cases h0 : ‖z‖ = 0
    · exact Or.inl (norm_eq_zero.mp h0)
    · right
      have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm h0)
      have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) < ‖z‖ := by
        have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        exact (htend.eventually (gt_mem_nhds hpos)).exists
      let n := Nat.find hex
      refine mem_iUnion.mpr ⟨n, Nat.find_spec hex, ?_⟩
      match hn : n with
      | 0 => simpa using hz
      | m + 1 => exact not_lt.mp (Nat.find_min hex (by omega))
  have hsing : (volume : Measure (E k)) {(0 : E k)} = 0 := by
    haveI : Nontrivial (E k) := ⟨⟨0, WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ)), fun h ↦ by
      have := congrArg (fun v : E k ↦ v ⟨0, hk⟩) h; norm_num at this⟩⟩
    exact measure_singleton 0
  have hAn_le : ∀ n : ℕ, ∫⁻ z in An n, (ENNReal.ofReal ‖z‖)⁻¹ ^ t ∂volume ≤
      (ENNReal.ofReal ((2 : ℝ) ^ t) * V1) * ENNReal.ofReal ((2 : ℝ) ^ (t - k)) ^ n := by
    intro n
    have hAn_m : MeasurableSet (An n) :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hsub : An n ⊆ Metric.closedBall (0 : E k) ((2 : ℝ)⁻¹ ^ n) := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2
    calc ∫⁻ z in An n, (ENNReal.ofReal ‖z‖)⁻¹ ^ t ∂volume
        ≤ ∫⁻ _z in An n, (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)))⁻¹ ^ t ∂volume := by
          refine setLIntegral_mono' hAn_m fun z hz ↦ ?_
          exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hz.1.le)) ht.le
      _ = (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)))⁻¹ ^ t * volume (An n) := setLIntegral_const _ _
      _ ≤ (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)))⁻¹ ^ t *
            (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ k) * V1) := by
          gcongr
          exact (measure_mono hsub).trans_eq (hvol_ball _ (by positivity))
      _ = (ENNReal.ofReal ((2 : ℝ) ^ t) * V1) * ENNReal.ofReal ((2 : ℝ) ^ (t - k)) ^ n := by
          rw [← ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_rpow_of_pos (by positivity),
            ← ENNReal.ofReal_pow (by positivity)]
          have hmul : ENNReal.ofReal ((((2 : ℝ)⁻¹ ^ (n + 1))⁻¹) ^ t) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ k) =
              ENNReal.ofReal ((2 : ℝ) ^ t) * ENNReal.ofReal (((2 : ℝ) ^ (t - k)) ^ n) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h1 : (((2 : ℝ)⁻¹ ^ (n + 1))⁻¹) ^ t = (2 : ℝ) ^ t * ((2 : ℝ) ^ t) ^ n := by
              rw [inv_pow, inv_inv, pow_succ', Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity), mul_comm (n : ℝ) t,
                Real.rpow_mul (by positivity), Real.rpow_natCast]
            have h2 : ((2 : ℝ)⁻¹ ^ n) ^ k = ((2 : ℝ) ^ (-(k : ℝ))) ^ n := by
              rw [← pow_mul, mul_comm n k, pow_mul, inv_pow,
                ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg two_pos.le]
            have h3 : ((2 : ℝ) ^ t) ^ n * ((2 : ℝ) ^ (-(k : ℝ))) ^ n = ((2 : ℝ) ^ (t - k)) ^ n := by
              rw [← mul_pow, ← Real.rpow_add two_pos, sub_eq_add_neg]
            rw [h1, h2]; linarith [show (2 : ℝ) ^ t * ((2 : ℝ) ^ t) ^ n * ((2 : ℝ) ^ (-(k : ℝ))) ^ n =
              (2 : ℝ) ^ t * ((2 : ℝ) ^ (t - k)) ^ n by rw [mul_assoc, h3]]
          calc ENNReal.ofReal ((((2 : ℝ)⁻¹ ^ (n + 1))⁻¹) ^ t) *
                (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ k) * V1)
              = (ENNReal.ofReal ((((2 : ℝ)⁻¹ ^ (n + 1))⁻¹) ^ t) *
                  ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ k)) * V1 := by ring
            _ = (ENNReal.ofReal ((2 : ℝ) ^ t) * ENNReal.ofReal (((2 : ℝ) ^ (t - k)) ^ n)) * V1 := by
                rw [hmul]
            _ = (ENNReal.ofReal ((2 : ℝ) ^ t) * V1) * ENNReal.ofReal (((2 : ℝ) ^ (t - k)) ^ n) := by ring
  have hgeom : ENNReal.ofReal ((2 : ℝ) ^ (t - k)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  calc ∫⁻ z in Metric.closedBall (0 : E k) 1, (ENNReal.ofReal ‖z‖)⁻¹ ^ t ∂volume
      ≤ ∫⁻ z in ({(0 : E k)} ∪ ⋃ n : ℕ, An n), (ENNReal.ofReal ‖z‖)⁻¹ ^ t ∂volume :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ z in {(0 : E k)}, (ENNReal.ofReal ‖z‖)⁻¹ ^ t ∂volume) +
          ∑' n : ℕ, ∫⁻ z in An n, (ENNReal.ofReal ‖z‖)⁻¹ ^ t ∂volume :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_iUnion_le _ _))
    _ ≤ 0 + ∑' n : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ t) * V1) *
          ENNReal.ofReal ((2 : ℝ) ^ (t - k)) ^ n := by
        rw [setLIntegral_measure_zero _ _ hsing]
        exact add_le_add le_rfl (ENNReal.tsum_le_tsum hAn_le)
    _ = (ENNReal.ofReal ((2 : ℝ) ^ t) * V1) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (t - k)))⁻¹ := by
        rw [zero_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV1_lt)
        (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hgeom))

/-- Uniform bound on `∫_{w ∈ closedBall 0 1} ‖w - w₀‖^{-t} dw` for all `w₀ ∈ E k`. -/
private lemma lintegral_ball_sub_rpow_le {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) (htk : t < k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ w₀ : E k,
      ∫⁻ w in Metric.closedBall (0 : E k) 1, (ENNReal.ofReal ‖w - w₀‖)⁻¹ ^ t ∂volume ≤ C := by
  let I1 := ∫⁻ z in Metric.closedBall (0 : E k) 1, (ENNReal.ofReal ‖z‖)⁻¹ ^ t ∂volume
  let V1 := (volume : Measure (E k)) (Metric.closedBall (0 : E k) 1)
  have hI1 : I1 < ⊤ := lintegral_ball_norm_rpow_lt_top hk ht htk
  have hV1 : V1 < ⊤ := (isCompact_closedBall (0 : E k) 1).measure_lt_top
  refine ⟨I1 + V1, ENNReal.add_lt_top.mpr ⟨hI1, hV1⟩, fun w₀ ↦ ?_⟩
  let S1 : Set (E k) := Metric.closedBall (0 : E k) 1 ∩ Metric.closedBall w₀ 1
  let S2 : Set (E k) := Metric.closedBall (0 : E k) 1 \ Metric.closedBall w₀ 1
  have hcov : Metric.closedBall (0 : E k) 1 ⊆ S1 ∪ S2 := fun w hw ↦ by
    by_cases h : w ∈ Metric.closedBall w₀ 1
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  have h1 : ∫⁻ w in S1, (ENNReal.ofReal ‖w - w₀‖)⁻¹ ^ t ∂volume ≤ I1 := by
    have hsub : S1 ⊆ (fun w ↦ w - w₀) ⁻¹' Metric.closedBall (0 : E k) 1 := fun w hw ↦ by
      simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw.2
    refine (lintegral_mono_set hsub).trans ?_
    have hmp : MeasurePreserving (fun w : E k ↦ w - w₀) volume volume :=
      measurePreserving_sub_right volume w₀
    have heq : ∫⁻ w in (fun w ↦ w - w₀) ⁻¹' Metric.closedBall (0 : E k) 1,
        (ENNReal.ofReal ‖w - w₀‖)⁻¹ ^ t ∂volume =
        ∫⁻ z in Metric.closedBall (0 : E k) 1, (ENNReal.ofReal ‖z‖)⁻¹ ^ t ∂volume := by
      exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subRight w₀).measurableEmbedding
        (fun z : E k ↦ (ENNReal.ofReal ‖z‖)⁻¹ ^ t) (Metric.closedBall (0 : E k) 1)
    exact heq.le
  have h2 : ∫⁻ w in S2, (ENNReal.ofReal ‖w - w₀‖)⁻¹ ^ t ∂volume ≤ V1 := by
    calc ∫⁻ w in S2, (ENNReal.ofReal ‖w - w₀‖)⁻¹ ^ t ∂volume
        ≤ ∫⁻ _w in S2, (1 : ℝ≥0∞) ∂volume := by
          refine setLIntegral_mono' (Metric.isClosed_closedBall.measurableSet.diff
            Metric.isClosed_closedBall.measurableSet) fun w hw ↦ ?_
          have hgt : 1 < ‖w - w₀‖ := by
            have := Metric.mem_closedBall.not.mp hw.2
            rwa [dist_eq_norm, not_le] at this
          have hinv : (ENNReal.ofReal ‖w - w₀‖)⁻¹ ≤ 1 :=
            ENNReal.inv_le_one.mpr (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hgt.le)
          exact (ENNReal.rpow_le_rpow hinv ht.le).trans_eq (ENNReal.one_rpow t)
      _ = volume S2 := by rw [setLIntegral_const, one_mul]
      _ ≤ V1 := measure_mono diff_subset
  exact (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans (add_le_add h1 h2))

/-- Key shear projection `t`-energy kernel bound for `A ∈ box (k + 1) m 1` and `0 < t < k`. -/
private lemma lintegral_shearProj_rpow_le {k m : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) (htk : t < k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (A : Mat (k + 1) m), A ∈ box (k + 1) m 1 →
      ∀ x x' : Z (k + 1) m,
        let spA := splitMat A
        ∫⁻ w in Metric.closedBall (0 : E k) 1,
          (edist (shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x)
                 (shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x'))⁻¹ ^ t ∂volume ≤
          C * (edist x x')⁻¹ ^ t := by
  obtain ⟨Cw, hCw_lt, hCw⟩ := lintegral_ball_sub_rpow_le hk ht htk
  let V1 : ℝ≥0∞ := (volume : Measure (E k)) (Metric.closedBall (0 : E k) 1)
  have hV1_lt : V1 < ⊤ := (isCompact_closedBall (0 : E k) 1).measure_lt_top
  -- Bound on `‖A₀ w + c‖` for `A ∈ box (k+1) m 1` and `‖w‖ ≤ 1`.
  let M : ℝ := ((m : ℝ) + 1) * ((k : ℝ) + 1) + 1
  have hM_pos : 0 < M := by positivity
  let c₀ : ℝ := 1 / (10 * M)
  have hc₀_pos : 0 < c₀ := by positivity
  let C : ℝ≥0∞ := ENNReal.ofReal (c₀⁻¹ ^ t) * (Cw + V1)
  refine ⟨C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hCw_lt, hV1_lt⟩), ?_⟩
  intro A hA x x' spA
  by_cases hxx' : x = x'
  · subst hxx'
    have hC_ne : C ≠ 0 := by
      have hV1_pos : 0 < V1 := (Metric.isOpen_ball.measure_pos volume
        (Metric.nonempty_ball.mpr one_pos)).trans_le (measure_mono Metric.ball_subset_closedBall)
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (hV1_pos.trans_le le_add_self).ne').ne'
    simp [edist_self, ENNReal.inv_zero, ENNReal.top_rpow_of_pos ht, ENNReal.mul_top hC_ne]
  have hdist_pos : 0 < ‖x - x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx')
  -- Coordinates of `x - x'`.
  let du : E k := (splitE (x.1 - x'.1)).1
  let dl : ℝ := (splitE (x.1 - x'.1)).2
  let dz : E m := x.2 - x'.2
  -- Bound `‖spA.1 w + spA.2‖ ≤ M` for `‖w‖ ≤ 1`.
  have hAwc_le : ∀ w : E k, ‖w‖ ≤ 1 → ‖Matrix.toEuclideanLin spA.1 w + spA.2‖ ≤ M := by
    intro w hw
    have h1 : ∀ i : Fin m, |(Matrix.toEuclideanLin spA.1 w + spA.2) i| ≤ (k : ℝ) + 1 := by
      intro i
      change |∑ j : Fin k, A i (Fin.castSucc j) * w j + A i (Fin.last k)| ≤ (k : ℝ) + 1
      have hs : |∑ j : Fin k, A i (Fin.castSucc j) * w j| ≤ k := by
        calc |∑ j : Fin k, A i (Fin.castSucc j) * w j|
            ≤ ∑ j : Fin k, |A i (Fin.castSucc j) * w j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              have hAj : |A i (Fin.castSucc j)| ≤ 1 := hA i (Fin.castSucc j)
              have hwj : |w j| ≤ 1 := by
                have hsq : |w j| ^ 2 ≤ ‖w‖ ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq]
                  simpa [Real.norm_eq_abs] using
                    Finset.single_le_sum (f := fun l : Fin k ↦ ‖w l‖ ^ 2)
                      (fun l _ ↦ sq_nonneg _) (Finset.mem_univ j)
                nlinarith [abs_nonneg (w j), norm_nonneg w]
              nlinarith [abs_nonneg (A i (Fin.castSucc j)), abs_nonneg (w j)]
          _ = k := by simp
      have hAl : |A i (Fin.last k)| ≤ 1 := hA i (Fin.last k)
      linarith [abs_add_le (∑ j : Fin k, A i (Fin.castSucc j) * w j) (A i (Fin.last k))]
    have hnorm_sum : ‖Matrix.toEuclideanLin spA.1 w + spA.2‖ ≤
        ∑ i : Fin m, |(Matrix.toEuclideanLin spA.1 w + spA.2) i| := by
      have hsq : ‖Matrix.toEuclideanLin spA.1 w + spA.2‖ ^ 2 ≤
          (∑ i : Fin m, |(Matrix.toEuclideanLin spA.1 w + spA.2) i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum_sq : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ), (∀ i ∈ s, 0 ≤ f i) →
            ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
          intro s f hf
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
            have hfa := hf a (Finset.mem_insert_self a s)
            have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
            have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
            nlinarith
        simpa [Real.norm_eq_abs] using hsum_sq Finset.univ
          (fun i ↦ |(Matrix.toEuclideanLin spA.1 w + spA.2) i|) (fun i _ ↦ abs_nonneg _)
      have hnn : 0 ≤ ∑ i : Fin m, |(Matrix.toEuclideanLin spA.1 w + spA.2) i| :=
        Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      nlinarith [norm_nonneg (Matrix.toEuclideanLin spA.1 w + spA.2)]
    calc ‖Matrix.toEuclideanLin spA.1 w + spA.2‖
        ≤ ∑ i : Fin m, |(Matrix.toEuclideanLin spA.1 w + spA.2) i| := hnorm_sum
      _ ≤ ∑ _i : Fin m, ((k : ℝ) + 1) := Finset.sum_le_sum fun i _ ↦ h1 i
      _ = (m : ℝ) * ((k : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ M := by dsimp only [M]; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  -- Compute the difference of `shearProj`.
  have hdiff_eq : ∀ w : E k,
      shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x -
      shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x' =
      (du - dl • w, dz - dl • (Matrix.toEuclideanLin spA.1 w + spA.2)) := by
    intro w
    refine Prod.ext ?_ ?_
    · ext i; simp [shearProj, splitE, du, dl]; ring
    · ext i; simp [shearProj, splitE, dz, dl]; ring
  -- Split into `|dl| ≤ c₀ * ‖x - x'‖` vs `c₀ * ‖x - x'‖ < |dl|`.
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have h1 : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((k : ℝ) + 1) := by positivity
    dsimp only [M]; linarith
  by_cases hdl : |dl| ≤ c₀ * ‖x - x'‖
  · -- Case 1: for every `w ∈ closedBall 0 1`, `‖shearProj x - shearProj x'‖ ≥ c₀ * ‖x - x'‖`.
    have hpt : ∀ w ∈ Metric.closedBall (0 : E k) 1,
        c₀ * ‖x - x'‖ ≤ ‖shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x -
          shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x'‖ := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [hdiff_eq w, Prod.norm_def]
      -- Note `‖x - x'‖ = max ‖x.1 - x'.1‖ ‖dz‖`, and `‖x.1 - x'.1‖ ≤ ‖du‖ + |dl|`.
      have hfst_le : ‖x.1 - x'.1‖ ≤ ‖du‖ + |dl| := by
        have hsq : ‖x.1 - x'.1‖ ^ 2 = ‖du‖ ^ 2 + |dl| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          simp [du, dl, splitE, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (x.1 - x'.1), norm_nonneg du, abs_nonneg dl]
      have hmax : ‖x - x'‖ = max ‖x.1 - x'.1‖ ‖dz‖ := Prod.norm_def (x - x')
      rcases le_total ‖x.1 - x'.1‖ ‖dz‖ with hle | hle
      · -- `‖x - x'‖ = ‖dz‖`: use second component!
        have hxeq : ‖x - x'‖ = ‖dz‖ := by rw [hmax, max_eq_right hle]
        have h2 : ‖dz - dl • (Matrix.toEuclideanLin spA.1 w + spA.2)‖ ≥ c₀ * ‖x - x'‖ := by
          have htri : ‖dz‖ - ‖dl • (Matrix.toEuclideanLin spA.1 w + spA.2)‖ ≤
              ‖dz - dl • (Matrix.toEuclideanLin spA.1 w + spA.2)‖ := norm_sub_norm_le _ _
          have hsmul : ‖dl • (Matrix.toEuclideanLin spA.1 w + spA.2)‖ ≤ (1 / 10) * ‖x - x'‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            calc |dl| * ‖Matrix.toEuclideanLin spA.1 w + spA.2‖
                ≤ (c₀ * ‖x - x'‖) * M := mul_le_mul hdl (hAwc_le w hw) (norm_nonneg _) (by positivity)
              _ = (1 / 10) * ‖x - x'‖ := by simp only [c₀]; field_simp [hM_pos.ne']
          have hc₀_le : c₀ ≤ 1 / 10 := by
            simp only [c₀]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith [mul_le_mul_of_nonneg_right hc₀_le hdist_pos.le]
        exact h2.trans (le_max_right _ _)
      · -- `‖x - x'‖ = ‖x.1 - x'.1‖`: use first component `du - dl • w`!
        have hxeq : ‖x - x'‖ = ‖x.1 - x'.1‖ := by rw [hmax, max_eq_left hle]
        have h1 : ‖du - dl • w‖ ≥ c₀ * ‖x - x'‖ := by
          have htri : ‖du‖ - ‖dl • w‖ ≤ ‖du - dl • w‖ := norm_sub_norm_le _ _
          have hsmul : ‖dl • w‖ ≤ |dl| := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg dl) hw
          have hc₀_le : c₀ ≤ 1 / 10 := by
            simp only [c₀]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have hdu_ge : (1 - c₀) * ‖x - x'‖ ≤ ‖du‖ := by linarith
          linarith [mul_le_mul_of_nonneg_right hc₀_le hdist_pos.le]
        exact h1.trans (le_max_left _ _)
    calc ∫⁻ w in Metric.closedBall (0 : E k) 1,
          (edist (shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x)
                 (shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x'))⁻¹ ^ t ∂volume
        ≤ ∫⁻ _w in Metric.closedBall (0 : E k) 1,
            (ENNReal.ofReal (c₀ * ‖x - x'‖))⁻¹ ^ t ∂volume := by
          refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun w hw ↦ ?_
          rw [edist_dist, dist_eq_norm]
          exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hpt w hw))) ht.le
      _ = (ENNReal.ofReal (c₀ * ‖x - x'‖))⁻¹ ^ t * V1 := setLIntegral_const _ _
      _ = ENNReal.ofReal (c₀⁻¹ ^ t) * V1 * (edist x x')⁻¹ ^ t := by
          rw [edist_dist, dist_eq_norm, ENNReal.ofReal_mul hc₀_pos.le, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc₀_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ ht.le, ← ENNReal.ofReal_inv_of_pos hc₀_pos,
            ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc₀_pos)]
          ring
      _ ≤ C * (edist x x')⁻¹ ^ t := by
          dsimp only [C]; gcongr; exact le_add_self
  · -- Case 2: `c₀ * ‖x - x'‖ < |dl|`: use `‖du - dl • w‖ = |dl| * ‖w - dl⁻¹ • du‖`!
    push Not at hdl
    have hdl_pos : 0 < |dl| := (mul_pos hc₀_pos hdist_pos).trans hdl
    have hdl_ne : dl ≠ 0 := abs_pos.mp hdl_pos
    let w₀ : E k := dl⁻¹ • du
    have hpt : ∀ w : E k,
        (edist (shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x)
               (shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x'))⁻¹ ^ t ≤
        ENNReal.ofReal (c₀⁻¹ ^ t) * (edist x x')⁻¹ ^ t * (ENNReal.ofReal ‖w - w₀‖)⁻¹ ^ t := by
      intro w
      rw [edist_dist, dist_eq_norm, hdiff_eq w, edist_dist, dist_eq_norm]
      have hge : c₀ * ‖x - x'‖ * ‖w - w₀‖ ≤
          ‖(du - dl • w, dz - dl • (Matrix.toEuclideanLin spA.1 w + spA.2))‖ := by
        have h1 : |dl| * ‖w - w₀‖ = ‖du - dl • w‖ := by
          have heq : dl • (w - w₀) = -(du - dl • w) := by
            simp only [w₀, smul_sub, smul_smul, mul_inv_cancel₀ hdl_ne, one_smul]; abel
          rw [← Real.norm_eq_abs, ← norm_smul, heq, norm_neg]
        calc c₀ * ‖x - x'‖ * ‖w - w₀‖ ≤ |dl| * ‖w - w₀‖ :=
              mul_le_mul_of_nonneg_right hdl.le (norm_nonneg _)
          _ = ‖du - dl • w‖ := h1
          _ ≤ ‖(du - dl • w, dz - dl • (Matrix.toEuclideanLin spA.1 w + spA.2))‖ := le_max_left _ _
      by_cases hww₀ : w = w₀
      · subst hww₀
        simp only [sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.inv_zero,
          ENNReal.top_rpow_of_pos ht]
        rw [ENNReal.mul_top (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (ENNReal.rpow_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top)
            (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hdist_pos).ne')).ne').ne']
        exact le_top
      · have hnw_pos : 0 < ‖w - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hww₀)
        have hinv := ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hge)) ht.le
        refine hinv.trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc₀_pos.le,
          ENNReal.mul_inv (Or.inl (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne'
            (ENNReal.ofReal_pos.mpr hdist_pos).ne').ne') (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)),
          ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc₀_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ ht.le, ENNReal.mul_rpow_of_nonneg _ _ ht.le,
          ← ENNReal.ofReal_inv_of_pos hc₀_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc₀_pos)]
    calc ∫⁻ w in Metric.closedBall (0 : E k) 1,
          (edist (shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x)
                 (shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x'))⁻¹ ^ t ∂volume
        ≤ ∫⁻ w in Metric.closedBall (0 : E k) 1,
            ENNReal.ofReal (c₀⁻¹ ^ t) * (edist x x')⁻¹ ^ t *
              (ENNReal.ofReal ‖w - w₀‖)⁻¹ ^ t ∂volume :=
          setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun w _ ↦ hpt w
      _ = ENNReal.ofReal (c₀⁻¹ ^ t) * (edist x x')⁻¹ ^ t *
            ∫⁻ w in Metric.closedBall (0 : E k) 1, (ENNReal.ofReal ‖w - w₀‖)⁻¹ ^ t ∂volume := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_lt_top_of_nonneg ht.le (ENNReal.inv_ne_top.mpr
              (by rw [edist_dist, dist_eq_norm]; exact (ENNReal.ofReal_pos.mpr hdist_pos).ne'))).ne)]
      _ ≤ ENNReal.ofReal (c₀⁻¹ ^ t) * (edist x x')⁻¹ ^ t * Cw := by gcongr; exact hCw w₀
      _ = ENNReal.ofReal (c₀⁻¹ ^ t) * Cw * (edist x x')⁻¹ ^ t := by ring
      _ ≤ C * (edist x x')⁻¹ ^ t := by dsimp only [C]; gcongr; exact le_self_add

end StepReduction

/-- Single-step flag reduction: if the Hausdorff dimension bound `b < k` holds for `k`-planes in
`ℝ^{k+m}`, then it holds for `(k+1)`-planes in `ℝ^{k+1+m}`. -/
private theorem flag_step {m k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb0 : 0 ≤ b) (hbk : b < k)
    (hstep : ∀ F : Set (E (k + m)), IsCompact F →
      ∀ᵐ U ∂grassmannian (k + m) k (Nat.le_add_right k m),
        dimH (singletonSection F U.1) ≤ ENNReal.ofReal b)
    (K : Set (E (k + 1 + m))) (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian (k + 1 + m) (k + 1) (Nat.le_add_right (k + 1) m),
      dimH (singletonSection K V.1) ≤ ENNReal.ofReal b := by
  refine perm_transfer (k + 1) m K (ENNReal.ofReal b) fun π ↦ ?_
  let K' : Set (Z (k + 1) m) := glue (k + 1) m ⁻¹' (permE π '' K)
  have hK' : IsCompact K' := by
    have heq : K' = (glue (k + 1) m).symm '' (permE π '' K) := by
      ext z
      simp only [K', mem_preimage, mem_image]
      constructor
      · intro hz; exact ⟨glue (k + 1) m z, hz, (glue (k + 1) m).symm_apply_apply z⟩
      · rintro ⟨y, hy, rfl⟩; rwa [(glue (k + 1) m).apply_symm_apply]
    rw [heq]
    exact (hK.image (permE π).continuous).image (glue (k + 1) m).symm.continuous
  -- It suffices to prove the a.e. bound for every `s ∈ (b, k)` (then intersect over `s_n ↓ b`).
  suffices hs_all : ∀ s : ℝ, b < s → s < k →
      ∀ᵐ A ∂(volume.restrict (box (k + 1) m 1)), dimH (sing A K') ≤ ENNReal.ofReal s by
    have hseq : ∀ n : ℕ, ∀ᵐ A ∂(volume.restrict (box (k + 1) m 1)),
        dimH (sing A K') ≤ ENNReal.ofReal (b + (k - b) / ((n : ℝ) + 2)) := fun n ↦ by
      refine hs_all (b + (k - b) / ((n : ℝ) + 2)) ?_ ?_
      · have hkb : 0 < (k : ℝ) - b := sub_pos.mpr hbk
        linarith [show 0 < ((k : ℝ) - b) / ((n : ℝ) + 2) by positivity]
      · have hkb : 0 < (k : ℝ) - b := sub_pos.mpr hbk
        have hlt : ((k : ℝ) - b) / ((n : ℝ) + 2) < (k : ℝ) - b := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
    filter_upwards [ae_all_iff.mpr hseq] with A hA
    by_contra hgt
    push Not at hgt
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (b + (k - b) / ((n : ℝ) + 2)))
        atTop (𝓝 (ENNReal.ofReal b)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ ((k : ℝ) - b) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hgt)).exists
    exact (hn.trans_le (hA n)).false
  intro s hbs hsk
  by_contra hbad
  have hs_pos : 0 < s := lt_of_le_of_lt hb0 hbs
  obtain ⟨σ, hσ1, hσf, hσs, hσz, hσp⟩ := KPlane.selection hK' hs_pos hbad
  haveI : ProbabilityTheory.IsFiniteKernel σ :=
    ⟨1, ENNReal.one_lt_top, fun A ↦ hσ1 A⟩
  let t : ℝ := (b + s) / 2
  have hbt : b < t := by simp only [t]; linarith
  have hts : t < s := by simp only [t]; linarith
  have ht_pos : 0 < t := lt_of_le_of_lt hb0 hbt
  have htk : t < k := hts.trans hsk
  obtain ⟨Csh, hCsh_lt, hCsh⟩ := lintegral_shearProj_rpow_le (m := m) hk ht_pos htk
  -- Define the projected `t`-energy `E_energy A w`.
  let projOf : Mat (k + 1) m → E k → Z (k + 1) m → Z k m := fun A w x ↦
    let spA := splitMat A
    shearProj w (Matrix.toEuclideanLin spA.1 w + spA.2) x
  let E_energy : Mat (k + 1) m → E k → ℝ≥0∞ := fun A w ↦
    ∫⁻ x, ∫⁻ x', (edist (projOf A w x) (projOf A w x'))⁻¹ ^ t ∂(σ A) ∂(σ A)
  -- Measurability of `E_energy` as a function of `(A, w)`.
  have hproj_cont : Continuous (fun p : (Mat (k + 1) m × E k) × Z (k + 1) m ↦
      projOf p.1.1 p.1.2 p.2) := by
    have hsp1 : Continuous (fun A : Mat (k + 1) m ↦ (splitMat A).1) := by
      change Continuous fun A : Fin m → Fin (k + 1) → ℝ ↦
        (fun i : Fin m ↦ fun j : Fin k ↦ A i (Fin.castSucc j))
      exact continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (Fin.castSucc j)).comp (continuous_apply i)
    have hsp2 : Continuous (fun A : Mat (k + 1) m ↦ (splitMat A).2) := by
      change Continuous fun A : Fin m → Fin (k + 1) → ℝ ↦
        WithLp.toLp 2 (fun i : Fin m ↦ A i (Fin.last k))
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ (continuous_apply (Fin.last k)).comp (continuous_apply i))
    have hlin : Continuous (fun p : Mat k m × E k ↦ Matrix.toEuclideanLin p.1 p.2) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      change Continuous fun p : Mat k m × E k ↦ ∑ j : Fin k, p.1 i j * p.2 j
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact (Continuous.matrix_elem continuous_fst i j).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).comp continuous_snd)
    have hd : Continuous (fun q : Mat (k + 1) m × E k ↦
        Matrix.toEuclideanLin (splitMat q.1).1 q.2 + (splitMat q.1).2) :=
      (hlin.comp ((hsp1.comp continuous_fst).prodMk continuous_snd)).add (hsp2.comp continuous_fst)
    have hfu : Continuous (fun x : Z (k + 1) m ↦ (splitE x.1).1) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) (Fin.castSucc i)).comp continuous_fst)
    have hfl : Continuous (fun x : Z (k + 1) m ↦ (splitE x.1).2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).comp continuous_fst
    exact ((hfu.comp continuous_snd).sub ((hfl.comp continuous_snd).smul
        (continuous_snd.comp continuous_fst))).prodMk
      ((continuous_snd.comp continuous_snd).sub ((hfl.comp continuous_snd).smul
        (hd.comp continuous_fst)))
  have hker_meas : Measurable (fun p : ((Mat (k + 1) m × E k) × Z (k + 1) m) × Z (k + 1) m ↦
      (edist (projOf p.1.1.1 p.1.1.2 p.1.2) (projOf p.1.1.1 p.1.1.2 p.2))⁻¹ ^ t) := by
    have h1 : Continuous (fun p : ((Mat (k + 1) m × E k) × Z (k + 1) m) × Z (k + 1) m ↦
        projOf p.1.1.1 p.1.1.2 p.1.2) := hproj_cont.comp continuous_fst
    have h2 : Continuous (fun p : ((Mat (k + 1) m × E k) × Z (k + 1) m) × Z (k + 1) m ↦
        projOf p.1.1.1 p.1.1.2 p.2) :=
      hproj_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact ((continuous_edist.comp (h1.prodMk h2)).measurable.inv).pow_const t
  have hE_meas : Measurable (Function.uncurry E_energy) := by
    let σ' : ProbabilityTheory.Kernel (Mat (k + 1) m × E k) (Z (k + 1) m) :=
      σ.comap Prod.fst measurable_fst
    haveI : ProbabilityTheory.IsSFiniteKernel σ' := inferInstance
    let σ'' : ProbabilityTheory.Kernel ((Mat (k + 1) m × E k) × Z (k + 1) m) (Z (k + 1) m) :=
      σ'.comap Prod.fst measurable_fst
    haveI : ProbabilityTheory.IsSFiniteKernel σ'' := inferInstance
    have hinner_m : Measurable (fun q : (Mat (k + 1) m × E k) × Z (k + 1) m ↦
        ∫⁻ x', (edist (projOf q.1.1 q.1.2 q.2) (projOf q.1.1 q.1.2 x'))⁻¹ ^ t ∂(σ'' q)) :=
      hker_meas.lintegral_kernel_prod_right'
    have houter_m : Measurable (fun q : Mat (k + 1) m × E k ↦
        ∫⁻ x, ∫⁻ x', (edist (projOf q.1 q.2 x) (projOf q.1 q.2 x'))⁻¹ ^ t ∂(σ' q) ∂(σ' q)) :=
      hinner_m.lintegral_kernel_prod_right'
    exact houter_m
  -- Define the measurable good set in `Mat (k + 1) m × E k`.
  let Good : Set (Mat (k + 1) m × E k) :=
    {p | p.1 ∈ box (k + 1) m 1 ∧ p.2 ∈ Metric.closedBall (0 : E k) 1 ∧
         σ p.1 univ ≠ 0 ∧ E_energy p.1 p.2 < ⊤}
  have hbox_meas : MeasurableSet (box (k + 1) m 1) := by
    have hclosed : IsClosed (box (k + 1) m 1) := by
      have heq : box (k + 1) m 1 = ⋂ i : Fin m, ⋂ j : Fin (k + 1), {A : Mat (k + 1) m | |A i j| ≤ 1} := by
        ext A; simp [box]
      rw [heq]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (((continuous_apply j).comp (continuous_apply i)).abs) continuous_const
    exact hclosed.measurableSet
  have hGood_meas : MeasurableSet Good := by
    have h1 : MeasurableSet {p : Mat (k + 1) m × E k | p.1 ∈ box (k + 1) m 1} :=
      measurable_fst hbox_meas
    have h2 : MeasurableSet {p : Mat (k + 1) m × E k | p.2 ∈ Metric.closedBall (0 : E k) 1} :=
      measurable_snd Metric.isClosed_closedBall.measurableSet
    have h3 : MeasurableSet {p : Mat (k + 1) m × E k | σ p.1 univ ≠ 0} :=
      (measurableSet_eq_fun ((ProbabilityTheory.Kernel.measurable_coe σ MeasurableSet.univ).comp
        measurable_fst) measurable_const).compl
    have h4 : MeasurableSet {p : Mat (k + 1) m × E k | E_energy p.1 p.2 < ⊤} :=
      measurableSet_lt hE_meas measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  -- For every `A ∈ box (k+1) m 1`, `∫_{w ∈ closedBall 0 1} E_energy A w < ⊤`.
  have hE_int_lt : ∀ A ∈ box (k + 1) m 1,
      ∫⁻ w in Metric.closedBall (0 : E k) 1, E_energy A w ∂volume < ⊤ := by
    intro A hA
    haveI : IsFiniteMeasure (σ A) := ⟨(hσ1 A).trans_lt ENNReal.one_lt_top⟩
    have hm1 : Measurable (fun q : E k × (Z (k + 1) m × Z (k + 1) m) ↦
        (edist (projOf A q.1 q.2.1) (projOf A q.1 q.2.2))⁻¹ ^ t) := by
      have hc1 : Continuous (fun q : E k × (Z (k + 1) m × Z (k + 1) m) ↦
          projOf A q.1 q.2.1) :=
        hproj_cont.comp ((continuous_const.prodMk continuous_fst).prodMk (continuous_fst.comp continuous_snd))
      have hc2 : Continuous (fun q : E k × (Z (k + 1) m × Z (k + 1) m) ↦
          projOf A q.1 q.2.2) :=
        hproj_cont.comp ((continuous_const.prodMk continuous_fst).prodMk (continuous_snd.comp continuous_snd))
      exact ((continuous_edist.comp (hc1.prodMk hc2)).measurable.inv).pow_const t
    have hswap : ∫⁻ w in Metric.closedBall (0 : E k) 1, E_energy A w ∂volume =
        ∫⁻ x, ∫⁻ x', ∫⁻ w in Metric.closedBall (0 : E k) 1,
          (edist (projOf A w x) (projOf A w x'))⁻¹ ^ t ∂volume ∂(σ A) ∂(σ A) := by
      have hprod : ∀ w : E k, E_energy A w =
          ∫⁻ z : Z (k + 1) m × Z (k + 1) m,
            (edist (projOf A w z.1) (projOf A w z.2))⁻¹ ^ t ∂((σ A).prod (σ A)) := fun w ↦ by
        exact (lintegral_prod _ (hm1.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
      simp_rw [hprod]
      rw [lintegral_lintegral_swap hm1.aemeasurable]
      exact lintegral_prod _ (hm1.lintegral_prod_left'.aemeasurable)
    rw [hswap]
    have hle : ∫⁻ x, ∫⁻ x', ∫⁻ w in Metric.closedBall (0 : E k) 1,
          (edist (projOf A w x) (projOf A w x'))⁻¹ ^ t ∂volume ∂(σ A) ∂(σ A) ≤
        Csh * ∫⁻ x, ∫⁻ x', (edist x x')⁻¹ ^ t ∂(σ A) ∂(σ A) := by
      rw [← lintegral_const_mul' Csh _ hCsh_lt.ne]
      refine lintegral_mono fun x ↦ ?_
      rw [← lintegral_const_mul' Csh _ hCsh_lt.ne]
      refine lintegral_mono fun x' ↦ hCsh A hA x x'
    refine hle.trans_lt (ENNReal.mul_lt_top hCsh_lt ?_)
    exact lintegral_edist_rpow_lt_top_of_frost (σ A) ht_pos hts zero_le_one (hσf A)
  -- Therefore `Good` has positive product measure.
  have hGood_pos : 0 < (volume.prod volume) Good := by
    rw [Measure.prod_apply hGood_meas]
    have hV1_pos : 0 < (volume : Measure (E k)) (Metric.closedBall (0 : E k) 1) :=
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    have hsub : {A : Mat (k + 1) m | σ A ≠ 0} ⊆
        {A | (volume : Measure (E k)) (Prod.mk A ⁻¹' Good) =
          (volume : Measure (E k)) (Metric.closedBall (0 : E k) 1)} := by
      intro A hA_ne
      have hA_box : A ∈ box (k + 1) m 1 := by
        by_contra hnot; exact hA_ne (hσz A hnot)
      have hA_univ : σ A univ ≠ 0 := by
        intro h0; exact hA_ne (Measure.measure_univ_eq_zero.mp h0)
      have hae : ∀ᵐ w ∂(volume.restrict (Metric.closedBall (0 : E k) 1)), E_energy A w < ⊤ :=
        ae_lt_top' (hE_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
          (hE_int_lt A hA_box).ne
      have hnull : (volume : Measure (E k))
          (Metric.closedBall (0 : E k) 1 \ (Prod.mk A ⁻¹' Good)) = 0 := by
        have h1 := ae_iff.mp hae
        rw [Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet] at h1
        refine measure_mono_null (fun w hw ↦ ?_) h1
        refine ⟨?_, hw.1⟩
        intro hlt
        exact hw.2 ⟨hA_box, hw.1, hA_univ, hlt⟩
      have hsub1 : Prod.mk A ⁻¹' Good ⊆ Metric.closedBall (0 : E k) 1 := fun w hw ↦ hw.2.1
      have hunion : Metric.closedBall (0 : E k) 1 =
          (Prod.mk A ⁻¹' Good) ∪ (Metric.closedBall (0 : E k) 1 \ (Prod.mk A ⁻¹' Good)) :=
        (union_diff_cancel hsub1).symm
      apply le_antisymm (measure_mono hsub1)
      calc volume (Metric.closedBall (0 : E k) 1)
          = volume ((Prod.mk A ⁻¹' Good) ∪ (Metric.closedBall (0 : E k) 1 \ (Prod.mk A ⁻¹' Good))) := by
            rw [← hunion]
        _ ≤ volume (Prod.mk A ⁻¹' Good) + volume (Metric.closedBall (0 : E k) 1 \ (Prod.mk A ⁻¹' Good)) :=
            measure_union_le _ _
        _ = volume (Prod.mk A ⁻¹' Good) := by rw [hnull, add_zero]
    have hpos_set : 0 < volume {A : Mat (k + 1) m |
        volume (Prod.mk A ⁻¹' Good) = volume (Metric.closedBall (0 : E k) 1)} :=
      hσp.trans_le (measure_mono hsub)
    have hmeas_sliceL : Measurable (fun A : Mat (k + 1) m ↦
        (volume : Measure (E k)) (Prod.mk A ⁻¹' Good)) := by
      have h1 : (fun A : Mat (k + 1) m ↦ (volume : Measure (E k)) (Prod.mk A ⁻¹' Good)) =
          fun A ↦ ∫⁻ w : E k, Good.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, w) ∂volume := by
        funext A
        have hmA : MeasurableSet (Prod.mk A ⁻¹' Good) :=
          (measurable_const.prodMk measurable_id) hGood_meas
        rw [← lintegral_indicator_one hmA]
        refine lintegral_congr fun w ↦ ?_
        by_cases h : (A, w) ∈ Good <;> simp [h]
      rw [h1]
      exact (measurable_const.indicator hGood_meas).lintegral_prod_right'
    calc 0 < volume (Metric.closedBall (0 : E k) 1) *
          volume {A : Mat (k + 1) m | volume (Prod.mk A ⁻¹' Good) =
            volume (Metric.closedBall (0 : E k) 1)} := ENNReal.mul_pos hV1_pos.ne' hpos_set.ne'
      _ = ∫⁻ _A in {A : Mat (k + 1) m | volume (Prod.mk A ⁻¹' Good) =
            volume (Metric.closedBall (0 : E k) 1)},
            volume (Metric.closedBall (0 : E k) 1) ∂volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ A in {A : Mat (k + 1) m | volume (Prod.mk A ⁻¹' Good) =
            volume (Metric.closedBall (0 : E k) 1)},
            volume (Prod.mk A ⁻¹' Good) ∂volume := by
          refine setLIntegral_mono' (measurableSet_eq_fun hmeas_sliceL measurable_const)
            fun A hA ↦ hA.symm.le
      _ ≤ ∫⁻ A, volume (Prod.mk A ⁻¹' Good) ∂volume := setLIntegral_le_lintegral _ _
  -- Pick one `w` whose `A`-slice of `Good` has positive measure.
  rw [Measure.prod_apply_symm hGood_meas] at hGood_pos
  have hex_w : ∃ w : E k, 0 < volume ((fun A : Mat (k + 1) m ↦ (A, w)) ⁻¹' Good) := by
    by_contra hall
    push Not at hall
    have hmeas_sliceR : Measurable (fun w : E k ↦
        volume ((fun A : Mat (k + 1) m ↦ (A, w)) ⁻¹' Good)) := by
      have h1 : (fun w : E k ↦ volume ((fun A : Mat (k + 1) m ↦ (A, w)) ⁻¹' Good)) =
          fun w ↦ ∫⁻ A : Mat (k + 1) m, Good.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, w) ∂volume := by
        funext w
        have hmw : MeasurableSet ((fun A : Mat (k + 1) m ↦ (A, w)) ⁻¹' Good) :=
          (measurable_id.prodMk measurable_const) hGood_meas
        rw [← lintegral_indicator_one hmw]
        refine lintegral_congr fun A ↦ ?_
        by_cases h : (A, w) ∈ Good <;> simp [h]
      rw [h1]
      exact (measurable_const.indicator hGood_meas).lintegral_prod_left'
    have h0 : ∫⁻ w : E k, volume ((fun A : Mat (k + 1) m ↦ (A, w)) ⁻¹' Good) ∂volume = 0 := by
      refine lintegral_eq_zero_iff hmeas_sliceR |>.mpr ?_
      exact Eventually.of_forall fun w ↦ nonpos_iff_eq_zero.mp (hall w)
    exact hGood_pos.ne' h0
  obtain ⟨w, hw_pos⟩ := hex_w
  -- Transfer the positive-measure slice in `Mat (k+1) m` to `Mat k m × E m` via `splitMat` and shear `d = A₀ w + c`.
  let Gw : Set (Mat (k + 1) m) := (fun A ↦ (A, w)) ⁻¹' Good
  have hGw_meas : MeasurableSet Gw := (measurable_id.prodMk measurable_const) hGood_meas
  let shearW : ((Fin m → Fin k → ℝ) × E m) ≃ₗ[ℝ] ((Fin m → Fin k → ℝ) × E m) :=
    { toFun := fun p ↦ (p.1, Matrix.toEuclideanLin (Matrix.of p.1) w + p.2)
      invFun := fun q ↦ (q.1, q.2 - Matrix.toEuclideanLin (Matrix.of q.1) w)
      map_add' := fun p q ↦ by
        refine Prod.ext rfl ?_
        ext i
        change (∑ j : Fin k, (p.1 i j + q.1 i j) * w j) + (p.2 i + q.2 i) =
          ((∑ j : Fin k, p.1 i j * w j) + p.2 i) + ((∑ j : Fin k, q.1 i j * w j) + q.2 i)
        simp only [add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r p ↦ by
        refine Prod.ext rfl ?_
        ext i
        change (∑ j : Fin k, (r * p.1 i j) * w j) + r * p.2 i =
          r * ((∑ j : Fin k, p.1 i j * w j) + p.2 i)
        rw [mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      left_inv := fun p ↦ Prod.ext rfl (add_sub_cancel_left _ _)
      right_inv := fun q ↦ Prod.ext rfl (add_sub_cancel _ _) }
  let G_split : Set ((Fin m → Fin k → ℝ) × E m) := joinMat ⁻¹' Gw
  have hG_split_pos : 0 < volume G_split := by
    rw [pos_iff_ne_zero]
    intro h0
    have hpre : splitMat ⁻¹' G_split = Gw := by
      ext A
      change joinMat (splitMat A) ∈ Gw ↔ A ∈ Gw
      rw [joinMat_splitMat]
    have hGw0 : volume Gw = 0 := hpre ▸ (splitMat_null_iff G_split).mpr h0
    exact hw_pos.ne' hGw0
  let G_sheared : Set ((Fin m → Fin k → ℝ) × E m) := shearW.symm ⁻¹' G_split
  haveI : (volume : Measure ((Fin m → Fin k → ℝ) × E m)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    haveI : (volume : Measure (Fin m → Fin k → ℝ)).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin m ↦ (volume : Measure (Fin k → ℝ)))
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hG_sheared_pos : 0 < volume G_sheared := by
    rw [pos_iff_ne_zero]
    intro h0
    have h1 : (volume : Measure ((Fin m → Fin k → ℝ) × E m)) (shearW ⁻¹' G_sheared) = 0 := by
      rw [Measure.addHaar_preimage_linearEquiv, h0, mul_zero]
    have heq : shearW ⁻¹' G_sheared = G_split := by ext p; simp [G_sheared]
    exact hG_split_pos.ne' (heq ▸ h1)
  have hG_sheared_meas : MeasurableSet G_sheared := by
    have hjoin_cont : Continuous (fun p : (Fin m → Fin k → ℝ) × E m ↦
        (joinMat (Matrix.of p.1, p.2) : Fin m → Fin (k + 1) → ℝ)) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      refine Fin.lastCases ?_ (fun l ↦ ?_) j
      · have h1 : (fun p : (Fin m → Fin k → ℝ) × E m ↦
            joinMat (Matrix.of p.1, p.2) i (Fin.last k)) = fun p ↦ p.2 i := by
          funext p; simp [joinMat]
        rw [h1]
        exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_snd
      · have h1 : (fun p : (Fin m → Fin k → ℝ) × E m ↦
            joinMat (Matrix.of p.1, p.2) i (Fin.castSucc l)) = fun p ↦ p.1 i l := by
          funext p; simp [joinMat]
        rw [h1]
        exact (continuous_apply l).comp ((continuous_apply i).comp continuous_fst)
    exact (shearW.symm.toContinuousLinearEquiv.continuous.measurable) (hjoin_cont.measurable hGw_meas)
  -- Pick one `d : E m` whose `A₀`-slice in `Mat k m` has positive measure.
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hG_sheared_meas] at hG_sheared_pos
  have hex_d : ∃ d : E m, 0 < volume ((fun A₀ : Fin m → Fin k → ℝ ↦ (A₀, d)) ⁻¹' G_sheared) := by
    by_contra hall
    push Not at hall
    have hmeas_d : Measurable (fun d : E m ↦
        volume ((fun A₀ : Fin m → Fin k → ℝ ↦ (A₀, d)) ⁻¹' G_sheared)) := by
      have h1 : (fun d : E m ↦ volume ((fun A₀ : Fin m → Fin k → ℝ ↦ (A₀, d)) ⁻¹' G_sheared)) =
          fun d ↦ ∫⁻ A₀ : Fin m → Fin k → ℝ,
            G_sheared.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A₀, d) ∂volume := by
        funext d
        have hmd : MeasurableSet ((fun A₀ : Fin m → Fin k → ℝ ↦ (A₀, d)) ⁻¹' G_sheared) :=
          (measurable_id.prodMk measurable_const) hG_sheared_meas
        rw [← lintegral_indicator_one hmd]
        refine lintegral_congr fun A₀ ↦ ?_
        by_cases h : (A₀, d) ∈ G_sheared <;> simp [h]
      rw [h1]
      exact (measurable_const.indicator hG_sheared_meas).lintegral_prod_left'
    have h0 : ∫⁻ d : E m, volume ((fun A₀ : Fin m → Fin k → ℝ ↦ (A₀, d)) ⁻¹' G_sheared) ∂volume = 0 := by
      refine lintegral_eq_zero_iff hmeas_d |>.mpr ?_
      exact Eventually.of_forall fun d ↦ nonpos_iff_eq_zero.mp (hall d)
    exact hG_sheared_pos.ne' h0
  obtain ⟨d, hd_pos⟩ := hex_d
  -- Apply the induction hypothesis `hstep` to the compact set `F := shearProj w d '' K'`.
  let F : Set (Z k m) := shearProj w d '' K'
  have hF_comp : IsCompact (glue k m '' F) :=
    (hK'.image (continuous_shearProj w d)).image (glue k m).continuous
  have hae_F : ∀ᵐ A₀ : Mat k m, dimH (sing A₀ F) ≤ ENNReal.ofReal b :=
    ae_sing_of_ae_grassmannian F (ENNReal.ofReal b) (hstep (glue k m '' F) hF_comp)
  -- Show that every `A₀` in the positive-measure slice has `ENNReal.ofReal t ≤ dimH (sing A₀ F)`, contradiction!
  have hsub_bad : ((fun A₀ : Mat k m ↦ (A₀, d)) ⁻¹' G_sheared) ⊆
      {A₀ : Mat k m | ¬ dimH (sing A₀ F) ≤ ENNReal.ofReal b} := by
    intro A₀ hA₀ hle_b
    let c : E m := d - Matrix.toEuclideanLin A₀ w
    let A : Mat (k + 1) m := joinMat (A₀, c)
    have hAw : (A, w) ∈ Good := hA₀
    have hAc_eq : Matrix.toEuclideanLin (splitMat A).1 w + (splitMat A).2 = d := by
      rw [splitMat_joinMat]; simp [c]
    have hproj_eq : projOf A w = shearProj w d := by
      funext x; simp only [projOf, hAc_eq]
    haveI : IsFiniteMeasure (σ A) := ⟨(hσ1 A).trans_lt ENNReal.one_lt_top⟩
    let ν : Measure (Z k m) := (σ A).map (shearProj w d)
    haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (σ A) (shearProj w d)
    obtain ⟨Fc, hFc_comp, hFc_sing, hFc_supp⟩ := hσs A
    have hS_sub : shearProj w d '' Fc ⊆ sing A₀ F := by
      have h1 : shearProj w d '' Fc ⊆ shearProj w d '' sing A K' := Set.image_mono hFc_sing
      refine h1.trans ?_
      have h2 := shearProj_maps_sing K' A₀ c w
      have hd_eq : Matrix.toEuclideanLin A₀ w + c = d := by simp [c]
      simpa only [hd_eq, A, F] using h2
    have hν_supp : ν (sing A₀ F)ᶜ = 0 := by
      have hFc_img_comp : IsCompact (shearProj w d '' Fc) :=
        hFc_comp.image (continuous_shearProj w d)
      refine measure_mono_null (compl_subset_compl.mpr hS_sub) ?_
      rw [Measure.map_apply (continuous_shearProj w d).measurable hFc_img_comp.isClosed.measurableSet.compl]
      refine measure_mono_null (fun x (hx : x ∈ shearProj w d ⁻¹' (shearProj w d '' Fc)ᶜ) ↦
        show x ∈ Fcᶜ from fun hmem ↦ hx ⟨x, hmem, rfl⟩) hFc_supp
    have hν_pos : 0 < ν (sing A₀ F) := by
      have huniv : 0 < ν univ := by
        rw [Measure.map_apply (continuous_shearProj w d).measurable MeasurableSet.univ, preimage_univ]
        exact pos_iff_ne_zero.mpr hAw.2.2.1
      have hle : ν univ ≤ ν (sing A₀ F) + ν (sing A₀ F)ᶜ := by
        calc ν univ = ν (sing A₀ F ∪ (sing A₀ F)ᶜ) := by rw [union_compl_self]
          _ ≤ _ := measure_union_le _ _
      rw [hν_supp, add_zero] at hle
      exact huniv.trans_le hle
    have hν_energy : ∫⁻ y, ∫⁻ y', (edist y y')⁻¹ ^ t ∂ν ∂ν < ⊤ := by
      have hmeas_e : Measurable (fun p : Z k m × Z k m ↦ (edist p.1 p.2)⁻¹ ^ t) :=
        (continuous_edist.measurable.inv).pow_const t
      have h1 : ∫⁻ y, ∫⁻ y', (edist y y')⁻¹ ^ t ∂ν ∂ν = E_energy A w := by
        dsimp only [E_energy, ν]
        rw [hproj_eq]
        rw [lintegral_map (hmeas_e.lintegral_prod_right') (continuous_shearProj w d).measurable]
        refine lintegral_congr fun x ↦ ?_
        exact lintegral_map (hmeas_e.comp (measurable_const.prodMk measurable_id))
          (continuous_shearProj w d).measurable
      rw [h1]
      exact hAw.2.2.2
    have hdim_ge : ENNReal.ofReal t ≤ dimH (sing A₀ F) :=
      dimH_ge_of_finite_energy ν ht_pos hν_pos hν_supp hν_energy
    have hlt_b : ENNReal.ofReal b < ENNReal.ofReal t :=
      (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr hbt
    exact (hlt_b.trans_le (hdim_ge.trans hle_b)).false
  have hzero : volume ((fun A₀ : Mat k m ↦ (A₀, d)) ⁻¹' G_sheared) = 0 :=
    measure_mono_null hsub_bad (ae_iff.mp hae_F)
  exact hd_pos.ne' hzero

/-- **Flag reduction (`B`, Lemma 7.1).**
Fix `m ≥ 1` and `j ≥ 1`, and suppose `0 ≤ b < j` is an upper bound for `dim_H S_U(F)` for every
compact `F ⊆ ℝ^{m+j}` and `grassmannian (m + j) j`-almost every `j`-plane `U`.
Then `b` is also an upper bound for `dim_H S_V(K)` for every `k ≥ j`, every compact `K ⊆ ℝ^{m+k}`,
and `grassmannian (m + k) k`-almost every `k`-plane `V`. -/
theorem flag_reduction_lemma {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) {b : ℝ}
    (hb0 : 0 ≤ b) (hbj : b < j)
    (hbase : ∀ F : Set (E (j + m)), IsCompact F →
      ∀ᵐ U ∂grassmannian (j + m) j (Nat.le_add_right j m),
        dimH (singletonSection F U.1) ≤ ENNReal.ofReal b) :
    ∀ {k : ℕ} (hk : j ≤ k) (K : Set (E (k + m))), IsCompact K →
      ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m),
        dimH (singletonSection K V.1) ≤ ENNReal.ofReal b := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ k hjk ih =>
    exact flag_step (hj.trans hjk) hb0 (hbj.trans_le (Nat.cast_le.mpr hjk)) ih

end SingletonRect
