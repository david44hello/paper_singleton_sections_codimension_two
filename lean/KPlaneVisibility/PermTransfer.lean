-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Transfer
public import KPlaneVisibility.Grassmannian

/-!
# A bounded chart

After a permutation of the coordinates every plane is the graph of a matrix with entries in `[-1, 1]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-- A permutation of the coordinates. -/
noncomputable def permE {n : ℕ} (π : Equiv.Perm (Fin n)) : E n ≃ₗᵢ[ℝ] E n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π

private lemma permE_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (v : E n) (i : Fin n) :
    permE π v i = v (π.symm i) :=
  rfl

private noncomputable def permOrth {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨(permE π).toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    (permE π).toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ)⟩

private lemma toEuclideanLin_permOrth {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix.toEuclideanLin (permOrth π : Matrix (Fin n) (Fin n) ℝ) =
      (permE π : E n →ₗ[ℝ] E n) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ (permE π : E n →ₗ[ℝ] E n)

private lemma rotate_permOrth_coe {n : ℕ} (π : Equiv.Perm (Fin n)) (V : Gr n k) :
    ((rotate (permOrth π) V).1 : Set (E n)) = permE π '' (V.1 : Set (E n)) := by
  ext x
  change x ∈ V.1.map (Matrix.toEuclideanLin (permOrth π : Matrix (Fin n) (Fin n) ℝ)) ↔ _
  rw [toEuclideanLin_permOrth, Submodule.mem_map]
  rfl

private lemma glue_castAdd (z : Z k m) (i : Fin k) :
    glue k m z (Fin.castAdd m i) = z.1 i := by
  simp [glue]

private lemma glue_natAdd (z : Z k m) (i : Fin m) :
    glue k m z (Fin.natAdd k i) = z.2 i := by
  simp [glue]

private lemma glue_symm_fst_apply (x : E (k + m)) (i : Fin k) :
    ((glue k m).symm x).1 i = x (Fin.castAdd m i) :=
  rfl

private lemma glue_symm_snd_apply (x : E (k + m)) (i : Fin m) :
    ((glue k m).symm x).2 i = x (Fin.natAdd k i) :=
  rfl

private def graphSet (A : Mat k m) : Set (E (k + m)) :=
  {x | PA A ((glue k m).symm x) = 0}

private noncomputable def graphEmb (A : Mat k m) : E k →ₗ[ℝ] E (k + m) :=
  (glue k m).toLinearEquiv.toLinearMap.comp ((LinearMap.id).prod (Matrix.toEuclideanLin A))

private lemma graphEmb_apply (A : Mat k m) (u : E k) :
    graphEmb A u = glue k m (u, Matrix.toEuclideanLin A u) :=
  rfl

private lemma graphEmb_injective (A : Mat k m) : Function.Injective (graphEmb A) := by
  intro u₁ u₂ h
  have h1 := congrArg (fun x ↦ ((glue k m).symm x).1) h
  simpa [graphEmb_apply] using h1

private lemma range_graphEmb_coe (A : Mat k m) :
    (LinearMap.range (graphEmb A) : Set (E (k + m))) = graphSet A := by
  ext x
  simp only [SetLike.mem_coe, LinearMap.mem_range, graphSet, Set.mem_ofPred_eq, PA, sub_eq_zero]
  constructor
  · rintro ⟨u, rfl⟩
    simp [graphEmb_apply]
  · intro h
    refine ⟨((glue k m).symm x).1, ?_⟩
    rw [graphEmb_apply, ← h, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]

private lemma finrank_range_graphEmb (A : Mat k m) :
    Module.finrank ℝ (LinearMap.range (graphEmb A)) = k := by
  rw [LinearMap.finrank_range_of_inj (graphEmb_injective A), finrank_euclideanSpace_fin]

private lemma eq_of_graphSet_eq {A B : Mat k m} (h : graphSet A = graphSet B) : A = B := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro u
  have hx : graphEmb A u ∈ graphSet A := by
    rw [← range_graphEmb_coe]
    exact ⟨u, rfl⟩
  rw [h] at hx
  simpa [graphSet, graphEmb_apply, PA, sub_eq_zero] using hx

private lemma linearIndependent_rows_iff_det_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    LinearIndependent ℝ (fun i ↦ M i) ↔ M.det ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, Matrix.linearIndependent_rows_of_det_ne_zero⟩
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hsum : ∑ i : Fin d, v i • M i = 0 := by
    ext r
    simpa [Matrix.vecMul, dotProduct] using congrFun hv0 r
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp h v hsum))

private lemma exists_submatrix_det_ne_zero {n d : ℕ} (G : Matrix (Fin n) (Fin d) ℝ)
    (hG : LinearIndependent ℝ (fun c_idx : Fin d ↦ fun r : Fin n ↦ G r c_idx)) :
    ∃ e : Fin d → Fin n, Function.Injective e ∧ (G.submatrix e id).det ≠ 0 := by
  let s : Set (E d) := Set.range fun r : Fin n ↦ WithLp.toLp 2 (G r)
  have hspan : Submodule.span ℝ s = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro c hc
    have hsum : ∑ c_idx : Fin d, c c_idx • (fun r : Fin n ↦ G r c_idx) = 0 := by
      ext r
      have hr : WithLp.toLp 2 (G r) ∈ Submodule.span ℝ s := Submodule.subset_span ⟨r, rfl⟩
      have h0 : inner ℝ (WithLp.toLp 2 (G r)) c = 0 := hc _ hr
      rw [PiLp.inner_apply] at h0
      simp only [Real.inner_apply, mul_comm (G r _)] at h0
      simpa [Finset.sum_apply] using h0
    ext c_idx
    exact Fintype.linearIndependent_iff.mp hG (fun i ↦ c i) hsum c_idx
  have hdim : Module.finrank ℝ (Submodule.span ℝ s) = d := by
    rw [hspan, finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨f, hfs, -, hfli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  let f' : Fin d → E d := f ∘ finCongr hdim.symm
  have hf's : ∀ i : Fin d, ∃ r : Fin n, WithLp.toLp 2 (G r) = f' i :=
    fun i ↦ hfs (finCongr hdim.symm i)
  choose e he using hf's
  have hfli' : LinearIndependent ℝ f' := hfli.comp _ (finCongr hdim.symm).injective
  have hgli : LinearIndependent ℝ (fun i : Fin d ↦ G (e i)) := by
    have hfeq : (fun i : Fin d ↦ G (e i)) = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) ∘ f' := by
      ext i r
      exact congrArg (fun v : E d ↦ v r) (he i)
    rw [hfeq]
    exact ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.linearIndependent_iff
      (LinearEquiv.ker _)).mpr hfli'
  have he_inj : Function.Injective e :=
    Function.Injective.of_comp (f := fun r ↦ G r) hgli.injective
  exact ⟨e, he_inj, (linearIndependent_rows_iff_det_ne_zero (G.submatrix e id)).mp hgli⟩

private lemma ae_graphSet (k m : ℕ) {N : Set (Mat k m)} (hN : volume N = 0) :
    ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m),
      ∃ A ∉ N, (V.1 : Set (E (k + m))) = graphSet A := by
  filter_upwards [ae_graph k m hN] with V hV
  obtain ⟨A, hA, hg⟩ := hV
  refine ⟨A, hA, Set.ext fun x ↦ ?_⟩
  have h := hg ((glue k m).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.trans sub_eq_zero.symm

private lemma exists_perm_box_graph (V : Gr (k + m) k) :
    ∃ (π : Equiv.Perm (Fin (k + m))) (B : Mat k m),
      B ∈ box k m 1 ∧ permE π '' (V.1 : Set (E (k + m))) = graphSet B := by
  let bV : Module.Basis (Fin k) ℝ V.1 := Module.finBasisOfFinrankEq ℝ V.1 V.2
  let G : Matrix (Fin (k + m)) (Fin k) ℝ := Matrix.of fun r c_idx ↦ (bV c_idx : E (k + m)) r
  let G₁ : Equiv.Perm (Fin (k + m)) → Matrix (Fin k) (Fin k) ℝ := fun π ↦
    Matrix.of fun i c_idx ↦ G (π.symm (Fin.castAdd m i)) c_idx
  let G₂ : Equiv.Perm (Fin (k + m)) → Mat k m := fun π ↦
    Matrix.of fun i c_idx ↦ G (π.symm (Fin.natAdd k i)) c_idx
  have hbV_E : LinearIndependent ℝ (fun c_idx : Fin k ↦ (bV c_idx : E (k + m))) :=
    LinearIndependent.map' bV.linearIndependent V.1.subtype (Submodule.ker_subtype V.1)
  have hG_li : LinearIndependent ℝ (fun c_idx : Fin k ↦ fun r : Fin (k + m) ↦ G r c_idx) := by
    have hcomp : (fun c_idx : Fin k ↦ fun r : Fin (k + m) ↦ G r c_idx) =
        (WithLp.linearEquiv 2 ℝ (Fin (k + m) → ℝ)).toLinearMap ∘
          (fun c_idx : Fin k ↦ (bV c_idx : E (k + m))) := rfl
    rw [hcomp]
    exact ((WithLp.linearEquiv 2 ℝ (Fin (k + m) → ℝ)).toLinearMap.linearIndependent_iff
      (LinearEquiv.ker _)).mpr hbV_E
  obtain ⟨e, he_inj, he_det⟩ := exists_submatrix_det_ne_zero G hG_li
  obtain ⟨σ, hσ⟩ :=
    Equiv.Perm.exists_extending_pair (Fin.castAdd m) e (Fin.castAdd_injective k m) he_inj
  let τ₀ : Equiv.Perm (Fin (k + m)) := σ.symm
  have hτ₀_eq : G₁ τ₀ = G.submatrix e id := by
    ext i c_idx
    simp [G₁, τ₀, hσ i]
  have hτ₀_det : (G₁ τ₀).det ≠ 0 := by
    rw [hτ₀_eq]
    exact he_det
  obtain ⟨π, -, hπ_max⟩ :=
    Finset.exists_max_image Finset.univ
      (fun τ : Equiv.Perm (Fin (k + m)) ↦ |(G₁ τ).det|) ⟨1, Finset.mem_univ 1⟩
  have hπ_pos : 0 < |(G₁ π).det| :=
    lt_of_lt_of_le (abs_pos.mpr hτ₀_det) (hπ_max τ₀ (Finset.mem_univ τ₀))
  have hπ_det : (G₁ π).det ≠ 0 := abs_pos.mp hπ_pos
  have hunit : IsUnit (G₁ π).det := isUnit_iff_ne_zero.mpr hπ_det
  let B : Mat k m := G₂ π * (G₁ π)⁻¹
  have hBG : B * G₁ π = G₂ π := by
    dsimp only [B]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (G₁ π) hunit, Matrix.mul_one]
  have hB_box : B ∈ box k m 1 := by
    intro i l
    let s : Equiv.Perm (Fin (k + m)) := Equiv.swap (Fin.castAdd m l) (Fin.natAdd k i)
    let τ : Equiv.Perm (Fin (k + m)) := π.trans s.symm
    have hG₁τ : G₁ τ = (G₁ π).updateRow l (G₂ π i) := by
      ext r c_idx
      have hsymm : τ.symm (Fin.castAdd m r) = π.symm (s (Fin.castAdd m r)) := rfl
      by_cases hrl : r = l
      · subst hrl
        simp [G₁, G₂, hsymm, s, Matrix.updateRow_self, Equiv.swap_apply_left]
      · have hne1 : Fin.castAdd m r ≠ Fin.castAdd m l :=
          fun h ↦ hrl (Fin.castAdd_injective k m h)
        have hne2 : Fin.castAdd m r ≠ Fin.natAdd k i := by
          intro h
          have hval := congrArg Fin.val h
          simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hval
          omega
        simp [G₁, hsymm, s, Matrix.updateRow_ne hrl, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hrow : G₂ π i = ∑ r : Fin k, B i r • G₁ π r := by
      ext c_idx
      have hmul : (B * G₁ π) i c_idx = G₂ π i c_idx := congrFun (congrFun hBG i) c_idx
      simpa [Matrix.mul_apply, Finset.sum_apply] using hmul.symm
    have hdetτ : (G₁ τ).det = B i l * (G₁ π).det := by
      rw [hG₁τ, hrow, Matrix.det_updateRow_sum]
      rfl
    have hle : |B i l| * |(G₁ π).det| ≤ 1 * |(G₁ π).det| := by
      rw [← abs_mul, ← hdetτ, one_mul]
      exact hπ_max τ (Finset.mem_univ τ)
    exact le_of_mul_le_mul_right hle hπ_pos
  have hbasis_mem : ∀ c_idx : Fin k, permE π (bV c_idx : E (k + m)) ∈
      LinearMap.range (graphEmb B) := by
    intro c_idx
    let u : E k := ((glue k m).symm (permE π (bV c_idx : E (k + m)))).1
    refine ⟨u, ?_⟩
    apply (glue k m).symm.injective
    rw [graphEmb_apply, ContinuousLinearEquiv.symm_apply_apply]
    refine Prod.ext rfl ?_
    ext i
    rw [Matrix.toLpLin_apply, PiLp.toLp_apply, glue_symm_snd_apply, permE_apply]
    have hmul : (B * G₁ π) i c_idx = G₂ π i c_idx := congrFun (congrFun hBG i) c_idx
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, u, G₁, G₂, G,
      glue_symm_fst_apply, permE_apply] using hmul
  have hle : (rotate (permOrth π) V).1 ≤ LinearMap.range (graphEmb B) := by
    intro x hx
    have hx' : x ∈ permE π '' (V.1 : Set (E (k + m))) := by
      rw [← rotate_permOrth_coe]
      exact hx
    rcases hx' with ⟨v, hv, rfl⟩
    have hv_eq : v = ∑ c_idx : Fin k, bV.repr ⟨v, hv⟩ c_idx • (bV c_idx : E (k + m)) := by
      have hsum := congrArg (Subtype.val : V.1 → E (k + m)) (bV.sum_repr ⟨v, hv⟩)
      exact hsum.symm.trans (map_sum V.1.subtype _ _)
    rw [hv_eq, map_sum]
    refine Submodule.sum_mem _ fun c_idx _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hbasis_mem c_idx)
  have heq : (rotate (permOrth π) V).1 = LinearMap.range (graphEmb B) :=
    Submodule.eq_of_le_of_finrank_eq hle
      ((rotate (permOrth π) V).2.trans (finrank_range_graphEmb B).symm)
  refine ⟨π, B, hB_box, ?_⟩
  rw [← rotate_permOrth_coe, heq, range_graphEmb_coe]

private lemma PA_sub (A : Mat k m) (w z : Z k m) :
    PA A (w - z) = PA A w - PA A z := by
  simp only [PA, Prod.fst_sub, Prod.snd_sub, map_sub]
  abel

private lemma mem_singletonSection_iff {n : ℕ} {K : Set (E n)} {V : Submodule ℝ (E n)}
    {x : E n} :
    x ∈ singletonSection K V ↔ x ∈ K ∧ ∀ y ∈ K, y - x ∈ V → y = x := by
  simp only [singletonSection, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hxK
  rw [Set.eq_singleton_iff_unique_mem]
  simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨-, huniq⟩ y hyK hyx
    exact huniq y ⟨⟨y - x, hyx, add_sub_cancel x y⟩, hyK⟩
  · intro h
    refine ⟨⟨⟨0, V.zero_mem, add_zero x⟩, hxK⟩, ?_⟩
    rintro y ⟨⟨v, hvV, rfl⟩, hyK⟩
    exact h (x + v) hyK (by simpa using hvV)

private lemma dimH_singletonSection_eq (K : Set (E (k + m))) (V : Gr (k + m) k)
    (π : Equiv.Perm (Fin (k + m))) (A : Mat k m)
    (hA : permE π '' (V.1 : Set (E (k + m))) = graphSet A) :
    dimH (singletonSection K V.1) = dimH (sing A (glue k m ⁻¹' (permE π '' K))) := by
  let L : E (k + m) ≃L[ℝ] Z k m :=
    (permE π).toContinuousLinearEquiv.trans (glue k m).symm
  have hmemV : ∀ u : E (k + m), u ∈ V.1 ↔ PA A (L u) = 0 := by
    intro u
    have h1 : permE π u ∈ permE π '' (V.1 : Set (E (k + m))) ↔ u ∈ V.1 :=
      ⟨by rintro ⟨w, hw, hw_eq⟩; exact (permE π).injective hw_eq ▸ hw,
       fun hu ↦ ⟨u, hu, rfl⟩⟩
    rw [← h1, hA]
    rfl
  have himg : L '' singletonSection K V.1 = sing A (glue k m ⁻¹' (permE π '' K)) := by
    ext z
    simp only [Set.mem_image, sing, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_singletonSection_iff] at hx
      refine ⟨⟨x, hx.1, by simp [L]⟩, ?_⟩
      rintro w ⟨y, hyK, hyw⟩ hPA
      have hw : w = L y := by
        apply (glue k m).injective
        simpa [L] using hyw.symm
      rw [hw] at hPA ⊢
      have hyx : y - x ∈ V.1 := by
        rw [hmemV, map_sub, PA_sub, sub_eq_zero]
        exact hPA
      rw [hx.2 y hyK hyx]
    · rintro ⟨⟨x, hxK, hxz⟩, huniq⟩
      have hLx : z = L x := by
        apply (glue k m).injective
        simpa [L] using hxz.symm
      refine ⟨x, ?_, hLx.symm⟩
      rw [mem_singletonSection_iff]
      refine ⟨hxK, fun y hyK hyx ↦ L.injective ?_⟩
      have hLy : L y ∈ glue k m ⁻¹' (permE π '' K) := ⟨y, hyK, by simp [L]⟩
      have hPA : PA A (L y) = PA A z := by
        rw [hLx, ← sub_eq_zero, ← PA_sub, ← map_sub, ← hmemV]
        exact hyx
      exact (huniq (L y) hLy hPA).trans hLx
  rw [← himg, L.dimH_image]

/-- A bound for almost every matrix in the box, for all permuted sets, gives the bound for almost
every plane. -/
theorem perm_transfer (k m : ℕ) (K : Set (E (k + m))) (b : ℝ≥0∞)
    (h : ∀ π : Equiv.Perm (Fin (k + m)), ∀ᵐ A ∂(volume.restrict (box k m 1)),
      dimH (sing A (glue k m ⁻¹' (permE π '' K))) ≤ b) :
    ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m), dimH (singletonSection K V.1) ≤ b := by
  let hk := Nat.le_add_right k m
  let N : Equiv.Perm (Fin (k + m)) → Set (Mat k m) := fun π ↦
    {A | A ∈ box k m 1 ∧ ¬ dimH (sing A (glue k m ⁻¹' (permE π '' K))) ≤ b}
  have hN : ∀ π : Equiv.Perm (Fin (k + m)), volume (N π) = 0 := by
    intro π
    have hπ : ∀ᵐ A : Mat k m, A ∈ box k m 1 →
        dimH (sing A (glue k m ⁻¹' (permE π '' K))) ≤ b :=
      ae_imp_of_ae_restrict (h π)
    rw [ae_iff] at hπ
    refine measure_mono_null (fun A hA ↦ ?_) hπ
    exact fun hcon ↦ hA.2 (hcon hA.1)
  have hae_each : ∀ π : Equiv.Perm (Fin (k + m)),
      ∀ᵐ V ∂grassmannian (k + m) k hk,
        ∃ A ∉ N π, ((rotate (permOrth π) V).1 : Set (E (k + m))) = graphSet A := by
    intro π
    have hmp : MeasurePreserving (rotate (permOrth π))
        (grassmannian (k + m) k hk) (grassmannian (k + m) k hk) :=
      ⟨measurable_rotate_right (permOrth π), map_rotate_grassmannian hk (permOrth π)⟩
    exact hmp.quasiMeasurePreserving.ae (ae_graphSet k m (hN π))
  have hae_all : ∀ᵐ V ∂grassmannian (k + m) k hk,
      ∀ π : Equiv.Perm (Fin (k + m)),
        ∃ A ∉ N π, ((rotate (permOrth π) V).1 : Set (E (k + m))) = graphSet A :=
    eventually_all.mpr hae_each
  filter_upwards [hae_all] with V hV
  obtain ⟨π, B, hB_box, hB_graph⟩ := exists_perm_box_graph V
  obtain ⟨A, hA_notN, hA_graph⟩ := hV π
  rw [rotate_permOrth_coe] at hA_graph
  have hAB : A = B := eq_of_graphSet_eq (hA_graph.symm.trans hB_graph)
  subst hAB
  have hdim_le : dimH (sing A (glue k m ⁻¹' (permE π '' K))) ≤ b := by
    by_contra hnot
    exact hA_notN ⟨hB_box, hnot⟩
  rw [dimH_singletonSection_eq K V π A hA_graph]
  exact hdim_le

end KPlane
