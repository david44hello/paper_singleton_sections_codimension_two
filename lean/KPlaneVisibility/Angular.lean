-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.HyperDefs

/-!
# The angular estimate

Objects of Section 5. A rotation `Q` of `ℝ^{j+1}` stands for the unit vector `e = Qᵀ e₀` and the hyperplane `e^⊥` with coordinates.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

private lemma isProbabilityMeasure_haarO (n : ℕ) : IsProbabilityMeasure (haarO n) :=
  ⟨by
    unfold haarO
    rw [← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin n) ℝ)]
    exact Measure.haarMeasure_self⟩

private lemma isHaarMeasure_haarO (n : ℕ) : Measure.IsHaarMeasure (haarO n) :=
  Measure.isHaarMeasure_haarMeasure _

private lemma haarO_map_mul_right {n : ℕ} (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    (haarO n).map (· * R) = haarO n := by
  haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  haveI : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
    (⟨rfl⟩ : Topology.IsInducing
      (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)).secondCountableTopology
  haveI : Measure.IsHaarMeasure (haarO n) := isHaarMeasure_haarO n
  haveI : IsProbabilityMeasure (haarO n) := isProbabilityMeasure_haarO n
  set ν := (haarO n).map (· * R)
  have hcontR : Continuous (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Q * R) :=
    continuous_id.mul continuous_const
  haveI : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.map_apply hcontR.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  haveI : Measure.IsMulLeftInvariant ν := ⟨fun g ↦ by
    have hcontg : Continuous (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ g * Q) :=
      continuous_const.mul continuous_id
    dsimp only [ν]
    rw [Measure.map_map hcontg.measurable hcontR.measurable]
    have hcomp : ((fun Q ↦ g * Q) ∘ (fun Q ↦ Q * R)) = ((fun Q ↦ Q * R) ∘ (fun Q ↦ g * Q)) := by
      funext Q; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hcontR.measurable hcontg.measurable,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
  haveI : Measure.IsOpenPosMeasure ν := ⟨fun U hU hne ↦ by
    dsimp only [ν]
    rw [Measure.map_apply hcontR.measurable hU.measurableSet]
    rcases hne with ⟨x, hx⟩
    refine Measure.IsOpenPosMeasure.open_pos _ (hU.preimage hcontR) ⟨x * R⁻¹, ?_⟩
    simpa using hx⟩
  haveI : Measure.IsHaarMeasure ν := {}
  have huniq := Measure.haarMeasure_unique (μ := ν)
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin n) ℝ))
  have htop : ν (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin n) ℝ)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top]
    exact measure_univ
  rw [htop, one_smul] at huniq
  exact huniq

private lemma haarO_preimage_mul_right {n : ℕ} (R : Matrix.orthogonalGroup (Fin n) ℝ)
    {s : Set (Matrix.orthogonalGroup (Fin n) ℝ)} (hs : MeasurableSet s) :
    haarO n ((· * R) ⁻¹' s) = haarO n s := by
  have hcontR : Continuous (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Q * R) :=
    continuous_id.mul continuous_const
  rw [← Measure.map_apply hcontR.measurable hs, haarO_map_mul_right R]

private lemma sum_apply_E {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → E n) (c : Fin n) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma abs_apply_le_norm {n : ℕ} (x : E n) (a : Fin n) : |x a| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, ← Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i ↦ ‖x i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)

private lemma continuous_apply_E {n : ℕ} (a : Fin n) : Continuous (fun x : E n ↦ x a) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  exact abs_apply_le_norm (x - y) a

private lemma eq_sum_single {n : ℕ} (y : E n) :
    y = ∑ a : Fin n, (y a) • (WithLp.toLp 2 (Pi.single a (1 : ℝ)) : E n) := by
  ext c
  change y c = (∑ a : Fin n, (y a) • (WithLp.toLp 2 (Pi.single a (1 : ℝ)) : E n)) c
  rw [sum_apply_E]
  have hterm : ∀ a : Fin n,
      ((y a) • (WithLp.toLp 2 (Pi.single a (1 : ℝ)) : E n)) c =
        y a * (if c = a then (1 : ℝ) else 0) := fun a ↦ by
    change y a * (Pi.single (M := fun _ : Fin n ↦ ℝ) a (1 : ℝ)) c = _
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca]
  simp_rw [hterm]
  simp

private lemma toEuclideanLin_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : E n) (a : Fin n) :
    Matrix.toEuclideanLin M x a = ∑ b, M a b * x b := rfl

private lemma rot_apply (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (x : E (j + 1))
    (a : Fin (j + 1)) :
    rot Q x a = ∑ b, (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * x b := rfl

private lemma rot_mul (Q₁ Q₂ : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (x : E (j + 1)) :
    rot (Q₁ * Q₂) x = rot Q₁ (rot Q₂ x) := by
  have h := Matrix.toLpLin_mul_same (p := 2) (Q₁ : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)
    (Q₂ : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)
  exact LinearMap.congr_fun h x

private lemma rot_smul (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (c : ℝ) (x : E (j + 1)) :
    rot Q (c • x) = c • rot Q x :=
  map_smul (Matrix.toEuclideanLin (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)) c x

private lemma norm_rot (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (x : E (j + 1)) :
    ‖rot Q x‖ = ‖x‖ :=
  (orthIso Q).norm_map x

private lemma tailE_smul (c : ℝ) (x : E (j + 1)) : tailE (c • x) = c • tailE x := by
  ext i
  rfl

private lemma tailE_sub (x y : E (j + 1)) : tailE (x - y) = tailE x - tailE y := by
  ext i
  rfl

private lemma norm_tailE_le (y : E (j + 1)) : ‖tailE y‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  have h0 : 0 ≤ ‖y 0‖ ^ 2 := sq_nonneg _
  have htail : ∑ i : Fin j, ‖tailE y i‖ ^ 2 = ∑ i : Fin j, ‖y i.succ‖ ^ 2 := rfl
  linarith

private lemma continuous_tailE : Continuous (tailE (j := j)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← tailE_sub]
  exact norm_tailE_le (x - y)

private lemma continuous_sum {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hsplit : (fun a ↦ ∑ k ∈ insert i s, f k a) = fun a ↦ f i a + ∑ k ∈ s, f k a := by
      funext a
      exact Finset.sum_insert hi
    rw [hsplit]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma continuous_rot_uncurry :
    Continuous (fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦ rot p.1 p.2) := by
  have hfun : (fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦ rot p.1 p.2) =
      fun p ↦ ∑ a : Fin (j + 1), (∑ b : Fin (j + 1),
        (p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * p.2 b) •
          (WithLp.toLp 2 (Pi.single a (1 : ℝ)) : E (j + 1)) := by
    funext p
    rw [eq_sum_single (rot p.1 p.2)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [rot_apply]
  rw [hfun]
  refine continuous_sum _ _ fun a _ ↦ ?_
  have hscalar : Continuous (fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦
      ∑ b : Fin (j + 1), (p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * p.2 b) := by
    refine continuous_sum _ _ fun b _ ↦ ?_
    have hM1 : Continuous (fun M : Fin (j + 1) → Fin (j + 1) → ℝ ↦ M a) := continuous_apply a
    have hM2 : Continuous (fun row : Fin (j + 1) → ℝ ↦ row b) := continuous_apply b
    have hM : Continuous (fun M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ ↦ M a b) := hM2.comp hM1
    have hval : Continuous (fun Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦
        (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)) := continuous_subtype_val
    have hfst : Continuous (Prod.fst : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) →
        Matrix.orthogonalGroup (Fin (j + 1)) ℝ) := continuous_fst
    have hsnd : Continuous (Prod.snd : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) →
        E (j + 1)) := continuous_snd
    have h1 : Continuous (fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦
        (p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b) :=
      (hM.comp hval).comp hfst
    have h2 : Continuous (fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦ p.2 b) :=
      (continuous_apply_E b).comp hsnd
    exact h1.mul h2
  have hconst : Continuous (fun _ : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦
      (WithLp.toLp 2 (Pi.single a (1 : ℝ)) : E (j + 1))) := continuous_const
  exact hscalar.smul hconst

private lemma det_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det (Matrix.toEuclideanLin M) = M.det := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] E n := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let b := (Pi.basisFun ℝ (Fin n)).map e
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext a c
  rw [LinearMap.toMatrix_apply]
  have hrepr : ∀ y : E n, b.repr y a = y a := fun y ↦ by
    change (Pi.basisFun ℝ (Fin n)).repr (e.symm y) a = y a
    rw [Pi.basisFun_repr]
    rfl
  rw [hrepr, toEuclideanLin_apply]
  have hbc : ∀ d : Fin n, b c d = if d = c then 1 else 0 := fun d ↦ by
    change (Pi.basisFun ℝ (Fin n) c) d = _
    simp [Pi.basisFun_apply, Pi.single_apply]
  simp [hbc]

private lemma volume_preimage_rot (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ)
    (s : Set (E (j + 1))) :
    volume ((rot Q) ⁻¹' s) = volume s := by
  have hpre : (rot Q) ⁻¹' s = (orthIso Q).symm.toLinearMap '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨rot Q x, hx, (orthIso Q).symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change (orthIso Q) ((orthIso Q).symm y) ∈ s
      simpa using hy
  have hmap : (orthIso Q).symm.toLinearMap =
      Matrix.toEuclideanLin (star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)) := by
    ext x
    rfl
  have hdet_sq : (star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)).det ^ 2 = 1 := by
    have h1 : star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
        (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp Q.2
    have h2 : (star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)).det =
        (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).det := by
      rw [Matrix.star_eq_conjTranspose]
      have : (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).conjTranspose =
          (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).transpose := by
        ext a b; simp [Matrix.conjTranspose_apply]
      rw [this, Matrix.det_transpose]
    calc (star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)).det ^ 2
        = (star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)).det *
            (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).det := by rw [sq, h2]
      _ = (star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
            (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [h1, Matrix.det_one]
  have hdet_abs : |LinearMap.det (orthIso Q).symm.toLinearMap| = 1 := by
    rw [hmap, det_toEuclideanLin]
    rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  rw [hpre, Measure.addHaar_image_linearMap, hdet_abs, ENNReal.ofReal_one, one_mul]

private lemma exists_rot_eq {u v : E (j + 1)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ R : Matrix.orthogonalGroup (Fin (j + 1)) ℝ, rot R u = v := by
  by_cases huv : u = v
  · refine ⟨1, ?_⟩
    subst huv
    change Matrix.toEuclideanLin (1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) u = u
    rw [Matrix.toLpLin_one]
    rfl
  · let w : E (j + 1) := u - v
    have hw : w ≠ 0 := sub_ne_zero.mpr huv
    let S : ℝ := ∑ b : Fin (j + 1), (w b) ^ 2
    have hS_eq : S = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hS_pos : 0 < S := by
      rw [hS_eq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hw)
    have hS_ne : S ≠ 0 := hS_pos.ne'
    let c : ℝ := 2 / S
    let M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
      Matrix.of fun a b ↦ (if a = b then (1 : ℝ) else 0) - c * w a * w b
    have hM_symm : star M = M := by
      ext a b
      simp only [M, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_trivial]
      by_cases hab : a = b
      · subst hab; ring
      · have hba : b ≠ a := Ne.symm hab
        rw [if_neg hba, if_neg hab]
        ring
    have hM_mul : M * M = 1 := by
      ext a d
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hterm : ∀ b : Fin (j + 1),
          M a b * M b d =
            (if a = b then (1 : ℝ) else 0) * (if b = d then (1 : ℝ) else 0)
            - (if a = b then (1 : ℝ) else 0) * (c * w b * w d)
            - (c * w a * w b) * (if b = d then (1 : ℝ) else 0)
            + c ^ 2 * w a * w d * (w b) ^ 2 := fun b ↦ by
        simp only [M, Matrix.of_apply]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ b : Fin (j + 1),
          (if a = b then (1 : ℝ) else 0) * (if b = d then (1 : ℝ) else 0) =
          if a = d then 1 else 0 := by simp
      have h2 : ∑ b : Fin (j + 1),
          (if a = b then (1 : ℝ) else 0) * (c * w b * w d) = c * w a * w d := by simp
      have h3 : ∑ b : Fin (j + 1),
          (c * w a * w b) * (if b = d then (1 : ℝ) else 0) = c * w a * w d := by simp
      have h4 : ∑ b : Fin (j + 1), c ^ 2 * w a * w d * (w b) ^ 2 =
          c ^ 2 * w a * w d * S := by rw [← Finset.mul_sum]
      rw [h1, h2, h3, h4]
      have hcS : c ^ 2 * S = 2 * c := by
        dsimp only [c]
        field_simp
      calc (if a = d then (1 : ℝ) else 0) - c * w a * w d - c * w a * w d +
            c ^ 2 * w a * w d * S
          = (if a = d then (1 : ℝ) else 0) + (c ^ 2 * S - 2 * c) * w a * w d := by ring
        _ = if a = d then 1 else 0 := by rw [hcS]; ring
    let R : Matrix.orthogonalGroup (Fin (j + 1)) ℝ :=
      ⟨M, Matrix.mem_unitaryGroup_iff.mpr (by rw [hM_symm, hM_mul])⟩
    refine ⟨R, ?_⟩
    have hu_sq : ∑ b : Fin (j + 1), (u b) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow] at this
      rw [this]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hv_sq : ∑ b : Fin (j + 1), (v b) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq v
      rw [hv, one_pow] at this
      rw [this]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hwu : 2 * (∑ b : Fin (j + 1), w b * u b) = S := by
      have hS_exp : S = (∑ b : Fin (j + 1), (u b) ^ 2) - 2 * (∑ b : Fin (j + 1), u b * v b) +
          (∑ b : Fin (j + 1), (v b) ^ 2) := by
        dsimp only [S]
        have hpt : ∀ b : Fin (j + 1), (w b) ^ 2 = (u b) ^ 2 - 2 * (u b * v b) + (v b) ^ 2 :=
          fun b ↦ by change (u b - v b) ^ 2 = _; ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hwu_exp : ∑ b : Fin (j + 1), w b * u b =
          (∑ b : Fin (j + 1), (u b) ^ 2) - ∑ b : Fin (j + 1), u b * v b := by
        have hpt : ∀ b : Fin (j + 1), w b * u b = (u b) ^ 2 - u b * v b :=
          fun b ↦ by change (u b - v b) * u b = _; ring
        simp_rw [hpt]
        rw [Finset.sum_sub_distrib]
      rw [hS_exp, hwu_exp, hu_sq, hv_sq]
      ring
    have hcwu : c * (∑ b : Fin (j + 1), w b * u b) = 1 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, hwu, div_self hS_ne]
    ext a
    change rot R u a = v a
    rw [rot_apply]
    have hterm : ∀ b : Fin (j + 1),
        (R : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a b * u b =
          (if a = b then (1 : ℝ) else 0) * u b - (c * w a) * (w b * u b) := fun b ↦ by
      change M a b * u b = _
      simp only [M, Matrix.of_apply]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ b : Fin (j + 1), (if a = b then (1 : ℝ) else 0) * u b = u a := by simp
    rw [h1]
    have hwa : w a = u a - v a := rfl
    calc u a - c * w a * ∑ b : Fin (j + 1), w b * u b
        = u a - w a * (c * ∑ b : Fin (j + 1), w b * u b) := by ring
      _ = u a - (u a - v a) * 1 := by rw [hcwu, hwa]
      _ = v a := by ring

private lemma haarO_cap_eq {s : ℝ} {g₁ g₂ : E (j + 1)} (h₁ : g₁ ≠ 0) (h₂ : g₂ ≠ 0) :
    haarO (j + 1) {Q | ‖tailE (rot Q g₁)‖ ≤ s * ‖g₁‖} =
      haarO (j + 1) {Q | ‖tailE (rot Q g₂)‖ ≤ s * ‖g₂‖} := by
  have hscale : ∀ g : E (j + 1), g ≠ 0 →
      {Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ | ‖tailE (rot Q g)‖ ≤ s * ‖g‖} =
        {Q | ‖tailE (rot Q (‖g‖⁻¹ • g))‖ ≤ s * ‖‖g‖⁻¹ • g‖} := by
    intro g hg
    have hng : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hinv : 0 < ‖g‖⁻¹ := inv_pos.mpr hng
    ext Q
    simp only [Set.mem_setOf_eq, rot_smul, tailE_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hinv]
    rw [inv_mul_cancel₀ hng.ne', mul_one]
    constructor
    · intro h
      calc ‖g‖⁻¹ * ‖tailE (rot Q g)‖
          ≤ ‖g‖⁻¹ * (s * ‖g‖) := mul_le_mul_of_nonneg_left h hinv.le
        _ = s := by field_simp
    · intro h
      calc ‖tailE (rot Q g)‖
          = ‖g‖ * (‖g‖⁻¹ * ‖tailE (rot Q g)‖) := by field_simp
        _ ≤ ‖g‖ * s := mul_le_mul_of_nonneg_left h hng.le
        _ = s * ‖g‖ := mul_comm _ _
  rw [hscale g₁ h₁, hscale g₂ h₂]
  let u₁ : E (j + 1) := ‖g₁‖⁻¹ • g₁
  let u₂ : E (j + 1) := ‖g₂‖⁻¹ • g₂
  have hu₁ : ‖u₁‖ = 1 := by
    simp [u₁, norm_smul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h₁)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₁)]
  have hu₂ : ‖u₂‖ = 1 := by
    simp [u₂, norm_smul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h₂)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₂)]
  obtain ⟨R, hR⟩ := exists_rot_eq hu₁ hu₂
  have hpre : {Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ | ‖tailE (rot Q u₂)‖ ≤ s * ‖u₂‖} =
      (· * R) ⁻¹' {Q | ‖tailE (rot Q u₁)‖ ≤ s * ‖u₁‖} := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_setOf_eq, rot_mul, hR, hu₁, hu₂]
  have hmeas : MeasurableSet
      {Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ | ‖tailE (rot Q u₁)‖ ≤ s * ‖u₁‖} :=
    (isClosed_le
      ((continuous_tailE.comp (continuous_rot_uncurry.comp
        (continuous_id.prodMk continuous_const))).norm)
      continuous_const).measurableSet
  rw [hpre, haarO_preimage_mul_right R hmeas]

private lemma vol_slice_le {s : ℝ} (hs : 0 < s) :
    volume {g : E (j + 1) | g ∈ Metric.closedBall 0 1 ∧ ‖tailE g‖ ≤ s * ‖g‖} ≤
      ENNReal.ofReal (s ^ j) * volume {g : E (j + 1) | ∀ k, |g k| ≤ 1} := by
  let D : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
    Matrix.diagonal (Fin.cons (1 : ℝ) (fun _ : Fin j ↦ s))
  let T : E (j + 1) →ₗ[ℝ] E (j + 1) := Matrix.toEuclideanLin D
  let Q₀ : Set (E (j + 1)) := {g | ∀ k, |g k| ≤ 1}
  have hsub : {g : E (j + 1) | g ∈ Metric.closedBall 0 1 ∧ ‖tailE g‖ ≤ s * ‖g‖} ⊆ T '' Q₀ := by
    rintro g ⟨hgB, hgt⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hgB
    let u : E (j + 1) := WithLp.toLp 2 (Fin.cons (g 0) (fun i : Fin j ↦ s⁻¹ * g i.succ))
    refine ⟨u, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · change |g 0| ≤ 1
        exact (abs_apply_le_norm g 0).trans hgB
      · intro i
        change |s⁻¹ * g i.succ| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
        have hi : |g i.succ| ≤ ‖tailE g‖ := abs_apply_le_norm (tailE g) i
        calc s⁻¹ * |g i.succ|
            ≤ s⁻¹ * ‖tailE g‖ := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hs.le)
          _ ≤ s⁻¹ * (s * ‖g‖) := mul_le_mul_of_nonneg_left hgt (inv_nonneg.mpr hs.le)
          _ = ‖g‖ := by field_simp
          _ ≤ 1 := hgB
    · ext k
      change T u k = g k
      rw [show T u k = ∑ b, D k b * u b from toEuclideanLin_apply D u k]
      simp [D, Matrix.diagonal_apply]
      refine Fin.cases ?_ ?_ k
      · change (1 : ℝ) * g 0 = g 0
        ring
      · intro i
        change s * (s⁻¹ * g i.succ) = g i.succ
        field_simp
  have hdet : |LinearMap.det T| = s ^ j := by
    rw [show LinearMap.det T = D.det from det_toEuclideanLin D,
      Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [abs_of_pos (pow_pos hs j)]
  calc volume {g : E (j + 1) | g ∈ Metric.closedBall 0 1 ∧ ‖tailE g‖ ≤ s * ‖g‖}
      ≤ volume (T '' Q₀) := measure_mono hsub
    _ = ENNReal.ofReal |LinearMap.det T| * volume Q₀ := Measure.addHaar_image_linearMap volume T Q₀
    _ = ENNReal.ofReal (s ^ j) * volume Q₀ := by rw [hdet]

private lemma haarO_cap_le (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : E (j + 1)) (t : ℝ), x ≠ 0 → 0 < t →
      haarO (j + 1) {Q | ‖tailE (rot Q x)‖ ≤ t} ≤ ENNReal.ofReal (K * (t / ‖x‖) ^ j) := by
  let B : Set (E (j + 1)) := Metric.closedBall 0 1
  let Q₀ : Set (E (j + 1)) := {g | ∀ k, |g k| ≤ 1}
  have hB_pos : 0 < volume B := by
    refine lt_of_lt_of_le ?_ (measure_mono Metric.ball_subset_closedBall)
    exact pos_iff_ne_zero.mpr (Measure.IsOpenPosMeasure.open_pos (Metric.ball 0 1)
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩)
  have hB_top : volume B ≠ ⊤ := (isCompact_closedBall (0 : E (j + 1)) 1).measure_lt_top.ne
  have hQ₀_sub : Q₀ ⊆ Metric.closedBall 0 ((j : ℝ) + 1) := by
    intro g hg
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnn : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    rw [← sq_le_sq₀ (norm_nonneg _) hnn, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin (j + 1), ‖g i‖ ^ 2 ≤ ∑ _i : Fin (j + 1), (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
      have h1 : |g i| ≤ 1 := hg i
      nlinarith [abs_nonneg (g i)]
    have hcard : (∑ _i : Fin (j + 1), (1 : ℝ)) = (j : ℝ) + 1 := by simp
    nlinarith
  have hQ₀_top : volume Q₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : E (j + 1)) ((j : ℝ) + 1)).measure_lt_top.ne
      (measure_mono hQ₀_sub)
  let volB : ℝ := (volume B).toReal
  let volQ₀ : ℝ := (volume Q₀).toReal
  have hvolB_pos : 0 < volB := ENNReal.toReal_pos hB_pos.ne' hB_top
  have hvolQ₀_nn : 0 ≤ volQ₀ := ENNReal.toReal_nonneg
  refine ⟨volQ₀ / volB, div_nonneg hvolQ₀_nn hvolB_pos.le, fun x t hx ht ↦ ?_⟩
  haveI : IsProbabilityMeasure (haarO (j + 1)) := isProbabilityMeasure_haarO (j + 1)
  let s : ℝ := t / ‖x‖
  have hs : 0 < s := div_pos ht (norm_pos_iff.mpr hx)
  have hsx : s * ‖x‖ = t := div_mul_cancel₀ t (norm_ne_zero_iff.mpr hx)
  let Es : Set (Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1)) :=
    {p | p.2 ∈ B ∧ ‖tailE (rot p.1 p.2)‖ ≤ s * ‖p.2‖}
  have hEs_closed : IsClosed Es :=
    (Metric.isClosed_closedBall.preimage continuous_snd).inter
      (isClosed_le ((continuous_tailE.comp continuous_rot_uncurry).norm)
        (continuous_const.mul continuous_snd.norm))
  let f : Matrix.orthogonalGroup (Fin (j + 1)) ℝ → E (j + 1) → ℝ≥0∞ :=
    fun Q g ↦ Es.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Q, g)
  have hf_meas : Measurable (Function.uncurry f) :=
    measurable_const.indicator hEs_closed.measurableSet
  have hswap : ∫⁻ Q, ∫⁻ g, f Q g ∂volume ∂haarO (j + 1) =
      ∫⁻ g, ∫⁻ Q, f Q g ∂haarO (j + 1) ∂volume :=
    lintegral_lintegral_swap hf_meas.aemeasurable
  have hLHS : ∫⁻ Q, ∫⁻ g, f Q g ∂volume ∂haarO (j + 1) =
      volume {g : E (j + 1) | g ∈ B ∧ ‖tailE g‖ ≤ s * ‖g‖} := by
    have hinner : ∀ Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ,
        ∫⁻ g, f Q g ∂volume = volume {g : E (j + 1) | g ∈ B ∧ ‖tailE g‖ ≤ s * ‖g‖} := by
      intro Q
      let Sg : Set (E (j + 1)) := {g | g ∈ B ∧ ‖tailE (rot Q g)‖ ≤ s * ‖g‖}
      have hSg_closed : IsClosed Sg :=
        Metric.isClosed_closedBall.inter
          (isClosed_le ((continuous_tailE.comp (orthIso Q).continuous).norm)
            (continuous_const.mul continuous_norm))
      have hfeq : (fun g ↦ f Q g) = Sg.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext g
        by_cases hg : g ∈ Sg
        · have hEs : (Q, g) ∈ Es := hg
          simp [f, hEs, hg]
        · have hEs : (Q, g) ∉ Es := hg
          simp [f, hEs, hg]
      rw [hfeq, lintegral_indicator_const hSg_closed.measurableSet, one_mul]
      have hpre : Sg = (rot Q) ⁻¹' {g : E (j + 1) | g ∈ B ∧ ‖tailE g‖ ≤ s * ‖g‖} := by
        ext g
        simp [Sg, B, Metric.mem_closedBall, dist_zero_right, norm_rot]
      rw [hpre, volume_preimage_rot Q]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
  let qx : ℝ≥0∞ := haarO (j + 1) {Q | ‖tailE (rot Q x)‖ ≤ t}
  have hRHS_ge : qx * volume B ≤ ∫⁻ g, ∫⁻ Q, f Q g ∂haarO (j + 1) ∂volume := by
    rw [← lintegral_indicator_const Metric.isClosed_closedBall.measurableSet qx]
    refine lintegral_mono fun g ↦ ?_
    by_cases hgB : g ∈ B
    · rw [Set.indicator_of_mem hgB]
      let SQ : Set (Matrix.orthogonalGroup (Fin (j + 1)) ℝ) :=
        {Q | ‖tailE (rot Q g)‖ ≤ s * ‖g‖}
      have hSQ_closed : IsClosed SQ :=
        isClosed_le
          ((continuous_tailE.comp (continuous_rot_uncurry.comp
            (continuous_id.prodMk continuous_const))).norm)
          continuous_const
      have hfeq : (fun Q ↦ f Q g) = SQ.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext Q
        by_cases hQ : Q ∈ SQ
        · have hEs : (Q, g) ∈ Es := ⟨hgB, hQ⟩
          simp [f, hEs, hQ]
        · have hEs : (Q, g) ∉ Es := fun h ↦ hQ h.2
          simp [f, hEs, hQ]
      rw [hfeq, lintegral_indicator_const hSQ_closed.measurableSet, one_mul]
      by_cases hg0 : g = 0
      · subst hg0
        have hSQ_univ : SQ = univ := by
          ext Q
          have hrot0 : rot Q 0 = 0 := map_zero _
          have htail0 : tailE (0 : E (j + 1)) = 0 := by ext i; rfl
          simp [SQ, hrot0, htail0]
        rw [hSQ_univ, measure_univ]
        exact prob_le_one
      · have hcap := haarO_cap_eq (s := s) hx hg0
        dsimp only [qx, SQ]
        rw [← hsx, hcap]
    · change g ∉ Metric.closedBall 0 1 at hgB
      simp [hgB]
  have hcomb : qx * volume B ≤ ENNReal.ofReal (s ^ j) * volume Q₀ :=
    hRHS_ge.trans (hswap.symm.le.trans (hLHS.le.trans (vol_slice_le hs)))
  have hqx_top : qx ≠ ⊤ := measure_ne_top (haarO (j + 1)) _
  have hreal : qx.toReal * volB ≤ s ^ j * volQ₀ := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ₀_top) hcomb
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs.le j)] at h1
    exact h1
  have hqle : qx.toReal ≤ volQ₀ / volB * s ^ j := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hvolB_pos]
    linarith
  change qx ≤ ENNReal.ofReal (volQ₀ / volB * s ^ j)
  rw [← ENNReal.ofReal_toReal hqx_top]
  exact ENNReal.ofReal_le_ofReal hqle

/-- The angular estimate (5.5). -/
theorem angular (hj : 1 ≤ j) {h C C₀ : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ (j : ℝ) - 1 / 2) : ∃ C' : ℝ,
    ∀ (ν : Measure (E (j + 1))) [IsFiniteMeasure ν], Frost ν h C → ν univ ≤ ENNReal.ofReal C →
      ∀ (y : E (j + 1)) (r p : ℝ), 0 < r → r ≤ 1 → 0 < p → p ≤ 1 →
        ∀ S : Set (Matrix.orthogonalGroup (Fin (j + 1)) ℝ), MeasurableSet S →
          haarO (j + 1) S ≤ ENNReal.ofReal p →
            ∫⁻ Q in S, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ C₀ * r} ∂haarO (j + 1) ≤
              ENNReal.ofReal (C' * r ^ h * p ^ (1 - h / j)) := by
  obtain ⟨K, hK0, hK⟩ := haarO_cap_le j
  haveI : IsProbabilityMeasure (haarO (j + 1)) := isProbabilityMeasure_haarO (j + 1)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj)
  have hj_ne : (j : ℝ) ≠ 0 := hj_pos.ne'
  let C₁ : ℝ := max C₀ 1
  have hC₁_ge : 1 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge
  have hC₀_le : C₀ ≤ C₁ := le_max_left _ _
  let Cp : ℝ := max C 0
  have hCp_nn : 0 ≤ Cp := le_max_right _ _
  have hC_le : C ≤ Cp := le_max_left _ _
  let q : ℝ := (2 : ℝ) ^ (-((j : ℝ) - h))
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := by
    simpa [q] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : -((j : ℝ) - h) < 0)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  refine ⟨Cp + K * C₁ ^ j * Cp * (2 : ℝ) ^ h * (1 - q)⁻¹, ?_⟩
  intro ν hν_fin hFrost _hν_univ y r p hr _hr1 hp _hp1 S hS hpS
  have hFrost' : Frost ν h Cp := fun x ρ hρ ↦
    (hFrost x ρ hρ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hρ.le h)))
  have hmono_C :
      ∫⁻ Q in S, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ C₀ * r} ∂haarO (j + 1) ≤
        ∫⁻ Q in S, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ C₁ * r} ∂haarO (j + 1) :=
    lintegral_mono fun Q ↦ measure_mono fun y' hy' ↦
      hy'.trans (mul_le_mul_of_nonneg_right hC₀_le hr.le)
  let Eset : Set (Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1)) :=
    {u | u.1 ∈ S ∧ ‖tailE (rot u.1 (y - u.2))‖ ≤ C₁ * r}
  have hEset_meas : MeasurableSet Eset :=
    (hS.preimage measurable_fst).inter
      (isClosed_le
        ((continuous_tailE.comp (continuous_rot_uncurry.comp
          (continuous_fst.prodMk (continuous_const.sub continuous_snd)))).norm)
        continuous_const).measurableSet
  let F : Matrix.orthogonalGroup (Fin (j + 1)) ℝ → E (j + 1) → ℝ≥0∞ :=
    fun Q y' ↦ Eset.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Q, y')
  have hF_meas : Measurable (Function.uncurry F) := measurable_const.indicator hEset_meas
  let g : E (j + 1) → ℝ≥0∞ :=
    fun y' ↦ haarO (j + 1) (S ∩ {Q | ‖tailE (rot Q (y - y'))‖ ≤ C₁ * r})
  have htonelli :
      ∫⁻ Q in S, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ C₁ * r} ∂haarO (j + 1) =
        ∫⁻ y', g y' ∂ν := by
    rw [← lintegral_indicator hS]
    have hL : ∀ Q, S.indicator (fun Q ↦ ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ C₁ * r}) Q =
        ∫⁻ y', F Q y' ∂ν := by
      intro Q
      by_cases hQ : Q ∈ S
      · rw [Set.indicator_of_mem hQ]
        let Ay : Set (E (j + 1)) := {y' | ‖tailE (rot Q (y - y'))‖ ≤ C₁ * r}
        have hAy_closed : IsClosed Ay :=
          isClosed_le
            ((continuous_tailE.comp ((orthIso Q).continuous.comp
              (continuous_const.sub continuous_id))).norm)
            continuous_const
        have hFeq : (fun y' ↦ F Q y') = Ay.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          funext y'
          by_cases hy' : y' ∈ Ay
          · have hE : (Q, y') ∈ Eset := ⟨hQ, hy'⟩
            simp [F, hE, hy']
          · have hE : (Q, y') ∉ Eset := fun h ↦ hy' h.2
            simp [F, hE, hy']
        rw [hFeq, lintegral_indicator_const hAy_closed.measurableSet, one_mul]
      · simp [hQ, F, Eset]
    have hR : ∀ y', ∫⁻ Q, F Q y' ∂haarO (j + 1) = g y' := by
      intro y'
      let AQ : Set (Matrix.orthogonalGroup (Fin (j + 1)) ℝ) :=
        S ∩ {Q | ‖tailE (rot Q (y - y'))‖ ≤ C₁ * r}
      have hAQ_meas : MeasurableSet AQ :=
        hS.inter (isClosed_le
          ((continuous_tailE.comp (continuous_rot_uncurry.comp
            (continuous_id.prodMk continuous_const))).norm)
          continuous_const).measurableSet
      have hFeq : (fun Q ↦ F Q y') = AQ.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext Q
        by_cases hQ : Q ∈ AQ
        · have hE : (Q, y') ∈ Eset := ⟨hQ.1, hQ.2⟩
          simp [F, hE, hQ]
        · have hE : (Q, y') ∉ Eset := fun h ↦ hQ ⟨h.1, h.2⟩
          simp [F, hE, hQ]
      rw [hFeq, lintegral_indicator_const hAQ_meas, one_mul]
    simp_rw [hL]
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    simp_rw [hR]
  let R₀ : ℝ := r * p ^ (-(j : ℝ)⁻¹)
  have hR₀_pos : 0 < R₀ := mul_pos hr (Real.rpow_pos_of_pos hp _)
  let B₀ : Set (E (j + 1)) := Metric.closedBall y R₀
  let A : ℕ → Set (E (j + 1)) := fun i ↦
    Metric.closedBall y ((2 : ℝ) ^ (i + 1) * R₀) \ Metric.closedBall y ((2 : ℝ) ^ i * R₀)
  have hB₀_meas : MeasurableSet B₀ := Metric.isClosed_closedBall.measurableSet
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  let c : ℕ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (K * (C₁ * r / ((2 : ℝ) ^ i * R₀)) ^ j)
  let hfun : ℕ → E (j + 1) → ℝ≥0∞ := fun N y' ↦
    B₀.indicator (fun _ ↦ ENNReal.ofReal p) y' +
      ∑ i ∈ Finset.range N, (A i).indicator (fun _ ↦ c i) y'
  have hhfun_meas : ∀ N, Measurable (hfun N) := by
    intro N
    refine (measurable_const.indicator hB₀_meas).add ?_
    induction N with
    | zero => simpa using measurable_const
    | succ N ih =>
      have hsplit : (fun y' ↦ ∑ i ∈ Finset.range (N + 1), (A i).indicator (fun _ ↦ c i) y') =
          fun y' ↦ (∑ i ∈ Finset.range N, (A i).indicator (fun _ ↦ c i) y') +
            (A N).indicator (fun _ ↦ c N) y' := by
        funext y'
        exact Finset.sum_range_succ _ N
      rw [hsplit]
      exact ih.add (measurable_const.indicator (hA_meas N))
  have hhfun_mono : Monotone hfun := by
    refine monotone_nat_of_le_succ fun N y' ↦ ?_
    dsimp only [hfun]
    rw [Finset.sum_range_succ, ← add_assoc]
    exact le_self_add
  have hpt : ∀ y' : E (j + 1), g y' ≤ ⨆ N : ℕ, hfun N y' := by
    intro y'
    by_cases hyB : y' ∈ B₀
    · refine le_trans ?_ (le_iSup (fun N ↦ hfun N y') 0)
      dsimp only [hfun]
      rw [Set.indicator_of_mem hyB, Finset.range_zero, Finset.sum_empty, add_zero]
      exact (measure_mono inter_subset_left).trans hpS
    · have hgtR₀ : R₀ < dist y' y := by
        simpa [B₀, Metric.mem_closedBall, not_le] using hyB
      have hex : ∃ n : ℕ, dist y' y ≤ (2 : ℝ) ^ n * R₀ := by
        obtain ⟨n, hn⟩ := exists_nat_ge (dist y' y / R₀)
        refine ⟨n, ?_⟩
        have h2 : ∀ m : ℕ, (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
          intro m
          induction m with
          | zero => norm_num
          | succ k ih =>
            push_cast
            rw [pow_succ]
            linarith [Nat.cast_nonneg (α := ℝ) k]
        have hle : dist y' y / R₀ ≤ (2 : ℝ) ^ n := by linarith [h2 n]
        exact (div_le_iff₀ hR₀_pos).mp hle
      classical
      have hm_spec : dist y' y ≤ (2 : ℝ) ^ (Nat.find hex) * R₀ := Nat.find_spec hex
      cases hm_eq : Nat.find hex with
      | zero =>
        rw [hm_eq, pow_zero, one_mul] at hm_spec
        linarith
      | succ i =>
        have hi_le : dist y' y ≤ (2 : ℝ) ^ (i + 1) * R₀ := by rwa [hm_eq] at hm_spec
        have hi_gt : (2 : ℝ) ^ i * R₀ < dist y' y := by
          have hi_lt : i < Nat.find hex := by rw [hm_eq]; exact Nat.lt_succ_self i
          exact lt_of_not_ge (Nat.find_min hex hi_lt)
        have hyA : y' ∈ A i := by
          refine ⟨?_, ?_⟩
          · simpa [Metric.mem_closedBall] using hi_le
          · simpa [Metric.mem_closedBall, not_le] using hi_gt
        have hnorm_eq : ‖y - y'‖ = dist y' y := by rw [dist_comm, dist_eq_norm]
        have h2iR_pos : 0 < (2 : ℝ) ^ i * R₀ := by positivity
        have hnorm_gt : (2 : ℝ) ^ i * R₀ < ‖y - y'‖ := by rwa [hnorm_eq]
        have hne0 : y - y' ≠ 0 := norm_pos_iff.mp (h2iR_pos.trans hnorm_gt)
        have hcap : g y' ≤ c i := by
          refine (measure_mono inter_subset_right).trans ?_
          refine (hK (y - y') (C₁ * r) hne0 (mul_pos hC₁_pos hr)).trans ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have hdiv_le : C₁ * r / ‖y - y'‖ ≤ C₁ * r / ((2 : ℝ) ^ i * R₀) :=
            div_le_div_of_nonneg_left (mul_pos hC₁_pos hr).le h2iR_pos hnorm_gt.le
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg (mul_pos hC₁_pos hr).le (norm_nonneg _)) hdiv_le j) hK0
        have hterm : c i ≤ ∑ k ∈ Finset.range (i + 1), (A k).indicator (fun _ ↦ c k) y' := by
          rw [Finset.sum_range_succ, Set.indicator_of_mem hyA]
          exact le_add_self
        calc g y'
            ≤ c i := hcap
          _ ≤ ∑ k ∈ Finset.range (i + 1), (A k).indicator (fun _ ↦ c k) y' := hterm
          _ ≤ hfun (i + 1) y' := le_add_self
          _ ≤ ⨆ N : ℕ, hfun N y' := le_iSup (fun N ↦ hfun N y') (i + 1)
  have hint_N : ∀ N : ℕ,
      ∫⁻ y', hfun N y' ∂ν = ENNReal.ofReal p * ν B₀ + ∑ i ∈ Finset.range N, c i * ν (A i) := by
    intro N
    induction N with
    | zero =>
      have h0 : hfun 0 = B₀.indicator (fun _ ↦ ENNReal.ofReal p) := by
        funext y'
        simp [hfun]
      rw [h0, lintegral_indicator_const hB₀_meas, Finset.range_zero, Finset.sum_empty, add_zero]
    | succ N ih =>
      have hstep : hfun (N + 1) = fun y' ↦ hfun N y' + (A N).indicator (fun _ ↦ c N) y' := by
        funext y'
        dsimp only [hfun]
        rw [Finset.sum_range_succ, add_assoc]
      rw [hstep, lintegral_add_left (hhfun_meas N), ih, lintegral_indicator_const (hA_meas N),
        Finset.sum_range_succ, add_assoc]
  have hrR₀ : (r / R₀) ^ j = p := by
    have hdiv : r / R₀ = p ^ ((j : ℝ)⁻¹) := by
      dsimp only [R₀]
      rw [div_mul_eq_div_div, div_self hr.ne', one_div, ← Real.rpow_neg hp.le, neg_neg]
    rw [hdiv, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, inv_mul_cancel₀ hj_ne, Real.rpow_one]
  have hpR₀ : p * R₀ ^ h = r ^ h * p ^ (1 - h / (j : ℝ)) := by
    have hR₀h : R₀ ^ h = r ^ h * p ^ (-(h / (j : ℝ))) := by
      dsimp only [R₀]
      rw [Real.mul_rpow hr.le (Real.rpow_pos_of_pos hp _).le, ← Real.rpow_mul hp.le]
      congr 2
      ring
    rw [hR₀h]
    calc p * (r ^ h * p ^ (-(h / (j : ℝ))))
        = r ^ h * (p ^ (1 : ℝ) * p ^ (-(h / (j : ℝ)))) := by rw [Real.rpow_one]; ring
      _ = r ^ h * p ^ (1 + -(h / (j : ℝ))) := by rw [← Real.rpow_add hp]
      _ = r ^ h * p ^ (1 - h / (j : ℝ)) := by rw [sub_eq_add_neg]
  have hball : ENNReal.ofReal p * ν B₀ ≤
      ENNReal.ofReal (Cp * (r ^ h * p ^ (1 - h / (j : ℝ)))) := by
    calc ENNReal.ofReal p * ν B₀
        ≤ ENNReal.ofReal p * ENNReal.ofReal (Cp * R₀ ^ h) := by
          gcongr
          exact hFrost' y R₀ hR₀_pos
      _ = ENNReal.ofReal (p * (Cp * R₀ ^ h)) := (ENNReal.ofReal_mul hp.le).symm
      _ = ENNReal.ofReal (Cp * (r ^ h * p ^ (1 - h / (j : ℝ)))) := by
          congr 1
          rw [← hpR₀]
          ring
  let M : ℝ := K * C₁ ^ j * Cp * (2 : ℝ) ^ h * (r ^ h * p ^ (1 - h / (j : ℝ)))
  have hM_nn : 0 ≤ M := by
    have h1' : 0 ≤ (2 : ℝ) ^ h := Real.rpow_nonneg (by norm_num) _
    have h2' : 0 ≤ r ^ h := Real.rpow_nonneg hr.le _
    have h3' : 0 ≤ p ^ (1 - h / (j : ℝ)) := Real.rpow_nonneg hp.le _
    positivity
  have hshell : ∀ i : ℕ, c i * ν (A i) ≤ ENNReal.ofReal (M * q ^ i) := by
    intro i
    have hrad_pos : 0 < (2 : ℝ) ^ (i + 1) * R₀ := by positivity
    have hνA : ν (A i) ≤ ENNReal.ofReal (Cp * ((2 : ℝ) ^ (i + 1) * R₀) ^ h) :=
      (measure_mono diff_subset).trans (hFrost' y ((2 : ℝ) ^ (i + 1) * R₀) hrad_pos)
    have hci_nn : 0 ≤ K * (C₁ * r / ((2 : ℝ) ^ i * R₀)) ^ j := by positivity
    calc c i * ν (A i)
        ≤ c i * ENNReal.ofReal (Cp * ((2 : ℝ) ^ (i + 1) * R₀) ^ h) := by
          gcongr
      _ = ENNReal.ofReal (K * (C₁ * r / ((2 : ℝ) ^ i * R₀)) ^ j *
            (Cp * ((2 : ℝ) ^ (i + 1) * R₀) ^ h)) := (ENNReal.ofReal_mul hci_nn).symm
      _ = ENNReal.ofReal (M * q ^ i) := by
          congr 1
          have hpow1 : (C₁ * r / ((2 : ℝ) ^ i * R₀)) ^ j =
              C₁ ^ j * (r / R₀) ^ j * ((2 : ℝ) ^ i)⁻¹ ^ j := by
            have hdiv : C₁ * r / ((2 : ℝ) ^ i * R₀) = C₁ * (r / R₀) * ((2 : ℝ) ^ i)⁻¹ := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
              ring
            rw [hdiv, mul_pow, mul_pow]
          have hpow2 : ((2 : ℝ) ^ (i + 1) * R₀) ^ h = ((2 : ℝ) ^ (i + 1)) ^ h * R₀ ^ h :=
            Real.mul_rpow (by positivity) hR₀_pos.le
          have h2pow : ((2 : ℝ) ^ i)⁻¹ ^ j * ((2 : ℝ) ^ (i + 1)) ^ h = (2 : ℝ) ^ h * q ^ i := by
            have hL2 : ((2 : ℝ) ^ i)⁻¹ ^ j = (2 : ℝ) ^ (-((i * j : ℕ) : ℝ)) := by
              rw [inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
            have hM2 : ((2 : ℝ) ^ (i + 1)) ^ h = (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * h) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            have hR2 : q ^ i = (2 : ℝ) ^ (-((j : ℝ) - h) * (i : ℝ)) := by
              dsimp only [q]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            rw [hL2, hM2, hR2, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1
            push_cast
            ring
          rw [hpow1, hrR₀, hpow2]
          calc K * (C₁ ^ j * p * ((2 : ℝ) ^ i)⁻¹ ^ j) *
                (Cp * (((2 : ℝ) ^ (i + 1)) ^ h * R₀ ^ h))
              = K * C₁ ^ j * Cp * (p * R₀ ^ h) *
                  (((2 : ℝ) ^ i)⁻¹ ^ j * ((2 : ℝ) ^ (i + 1)) ^ h) := by ring
            _ = K * C₁ ^ j * Cp * (r ^ h * p ^ (1 - h / (j : ℝ))) *
                  ((2 : ℝ) ^ h * q ^ i) := by rw [hpR₀, h2pow]
            _ = M * q ^ i := by dsimp only [M]; ring
  have hgeom_eq : ∀ N : ℕ, (∑ i ∈ Finset.range N, q ^ i) * (1 - q) = 1 - q ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hgeom_le : ∀ N : ℕ, ∑ i ∈ Finset.range N, q ^ i ≤ (1 - q)⁻¹ := by
    intro N
    rw [← one_div, le_div_iff₀ h1q_pos, hgeom_eq N]
    linarith [pow_nonneg hq0 N]
  have hsum_N : ∀ N : ℕ, ∑ i ∈ Finset.range N, c i * ν (A i) ≤ ENNReal.ofReal (M * (1 - q)⁻¹) := by
    intro N
    have hfin : ∑ i ∈ Finset.range N, c i * ν (A i) ≤
        ENNReal.ofReal (∑ i ∈ Finset.range N, M * q ^ i) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          ENNReal.ofReal_add
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg hM_nn (pow_nonneg hq0 i))
            (mul_nonneg hM_nn (pow_nonneg hq0 N))]
        exact add_le_add ih (hshell N)
    refine hfin.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hgeom_le N) hM_nn
  have hint_bound : ∫⁻ y', g y' ∂ν ≤
      ENNReal.ofReal ((Cp + K * C₁ ^ j * Cp * (2 : ℝ) ^ h * (1 - q)⁻¹) *
        r ^ h * p ^ (1 - h / (j : ℝ))) := by
    calc ∫⁻ y', g y' ∂ν
        ≤ ∫⁻ y', (⨆ N : ℕ, hfun N y') ∂ν := lintegral_mono hpt
      _ = ⨆ N : ℕ, ∫⁻ y', hfun N y' ∂ν := lintegral_iSup hhfun_meas hhfun_mono
      _ ≤ ENNReal.ofReal ((Cp + K * C₁ ^ j * Cp * (2 : ℝ) ^ h * (1 - q)⁻¹) *
            r ^ h * p ^ (1 - h / (j : ℝ))) := by
          refine iSup_le fun N ↦ ?_
          rw [hint_N N]
          calc ENNReal.ofReal p * ν B₀ + ∑ i ∈ Finset.range N, c i * ν (A i)
              ≤ ENNReal.ofReal (Cp * (r ^ h * p ^ (1 - h / (j : ℝ)))) +
                  ENNReal.ofReal (M * (1 - q)⁻¹) := add_le_add hball (hsum_N N)
            _ = ENNReal.ofReal (Cp * (r ^ h * p ^ (1 - h / (j : ℝ))) + M * (1 - q)⁻¹) :=
                (ENNReal.ofReal_add (mul_nonneg hCp_nn (mul_nonneg (Real.rpow_nonneg hr.le _)
                  (Real.rpow_nonneg hp.le _))) (mul_nonneg hM_nn (inv_nonneg.mpr h1q_pos.le))).symm
            _ = ENNReal.ofReal ((Cp + K * C₁ ^ j * Cp * (2 : ℝ) ^ h * (1 - q)⁻¹) *
                  r ^ h * p ^ (1 - h / (j : ℝ))) := by
                congr 1
                dsimp only [M]
                ring
  exact hmono_C.trans (htonelli.le.trans hint_bound)

end KPlane
