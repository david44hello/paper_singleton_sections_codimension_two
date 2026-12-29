-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.HyperDefs

/-!
# Polar coordinates for hyperplanes

Objects of Section 5. A rotation `Q` of `ℝ^{j+1}` stands for the unit vector `e = Qᵀ e₀` and the hyperplane `e^⊥` with coordinates.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

private lemma toEuclideanLin_apply_coord {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : E n)
    (c : Fin n) :
    Matrix.toEuclideanLin M y c = ∑ b : Fin n, M c b * y b :=
  rfl

private lemma rot_mul (Q₁ Q₂ : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (x : E (j + 1)) :
    rot (Q₁ * Q₂) x = rot Q₁ (rot Q₂ x) := by
  change Matrix.toEuclideanLin
    ((Q₁ : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
      (Q₂ : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)) x = _
  rw [Matrix.toLpLin_mul_same]
  rfl

private lemma exists_rot_eq {n : ℕ} (x y : E n) (h : ‖x‖ = ‖y‖) :
    ∃ R : Matrix.orthogonalGroup (Fin n) ℝ,
      Matrix.toEuclideanLin (R : Matrix (Fin n) (Fin n) ℝ) y = x := by
  by_cases hxy : x = y
  · refine ⟨1, ?_⟩
    subst hxy
    change Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) x = x
    rw [Matrix.toLpLin_one]
    rfl
  · set v : E n := x - y with hv_def
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxy
    have hnorm_sq : ∀ z : E n, ‖z‖ ^ 2 = ∑ b : Fin n, z b ^ 2 := by
      intro z
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hsum_xy : ∑ b : Fin n, x b ^ 2 = ∑ b : Fin n, y b ^ 2 := by
      rw [← hnorm_sq x, ← hnorm_sq y, h]
    set s : ℝ := ∑ b : Fin n, v b ^ 2 with hs_def
    have hs_pos : 0 < s := by
      rw [hs_def, ← hnorm_sq v]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hinv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_ne
    let M : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun a b ↦ (1 : Matrix (Fin n) (Fin n) ℝ) a b - (2 / s) * v a * v b
    have hstar : star M = M := by
      ext a b
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
        M, Matrix.of_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; ring
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
        ring
    have hMM : M * M = 1 := by
      ext a c
      rw [Matrix.mul_apply]
      have h1 : ∑ b : Fin n, M a b * M b c =
          (∑ b : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) a b * (1 : Matrix (Fin n) (Fin n) ℝ) b c) -
          (∑ b : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) a b * ((2 / s) * v b * v c)) -
          (∑ b : Fin n, ((2 / s) * v a * v b) * (1 : Matrix (Fin n) (Fin n) ℝ) b c) +
          (∑ b : Fin n, ((2 / s) * v a * v b) * ((2 / s) * v b * v c)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [M, Matrix.of_apply]
        ring
      rw [h1]
      have ha : ∑ b : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) a b *
          (1 : Matrix (Fin n) (Fin n) ℝ) b c = (1 : Matrix (Fin n) (Fin n) ℝ) a c := by
        rw [← Matrix.mul_apply, mul_one]
      have hb : ∑ b : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) a b * ((2 / s) * v b * v c) =
          (2 / s) * v a * v c := by
        simp [Matrix.one_apply]
      have hc : ∑ b : Fin n, ((2 / s) * v a * v b) * (1 : Matrix (Fin n) (Fin n) ℝ) b c =
          (2 / s) * v a * v c := by
        simp [Matrix.one_apply]
      have hd : ∑ b : Fin n, ((2 / s) * v a * v b) * ((2 / s) * v b * v c) =
          (4 / s) * v a * v c := by
        have hfac : ∑ b : Fin n, ((2 / s) * v a * v b) * ((2 / s) * v b * v c) =
            ((2 / s) ^ 2 * v a * v c) * ∑ b : Fin n, v b ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        rw [hfac, ← hs_def]
        calc
          ((2 / s) ^ 2 * v a * v c) * s = (4 * v a * v c) * (s⁻¹ * (s⁻¹ * s)) := by ring
          _ = (4 * v a * v c) * (s⁻¹ * 1) := by rw [hinv]
          _ = (4 / s) * v a * v c := by ring
      rw [ha, hb, hc, hd]
      ring
    have hM_mem : M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff, hstar]
      exact hMM
    refine ⟨⟨M, hM_mem⟩, ?_⟩
    ext a
    rw [toEuclideanLin_apply_coord]
    have hvy : ∑ b : Fin n, v b * y b = -s / 2 := by
      have hdiff : ∑ b : Fin n, (2 * (v b * y b) + v b ^ 2) =
          (∑ b : Fin n, x b ^ 2) - ∑ b : Fin n, y b ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hvb : v b = x b - y b := rfl
        rw [hvb]
        ring
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hs_def, hsum_xy, sub_self] at hdiff
      linarith
    have h2 : ∑ b : Fin n, M a b * y b =
        (∑ b : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) a b * y b) -
        ((2 / s) * v a) * ∑ b : Fin n, v b * y b := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [M, Matrix.of_apply]
      ring
    rw [h2]
    have h3 : ∑ b : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) a b * y b = y a := by
      simp [Matrix.one_apply]
    rw [h3, hvy]
    have hva : v a = x a - y a := rfl
    rw [hva]
    calc
      y a - 2 / s * (x a - y a) * (-s / 2) = y a + (x a - y a) * (s⁻¹ * s) := by ring
      _ = y a + (x a - y a) * 1 := by rw [hinv]
      _ = x a := by ring

private lemma norm_embed (η : E j) :
    ‖(WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η i) : E (j + 1))‖ = ‖η‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  change ‖(0 : ℝ)‖ ^ 2 + ∑ i : Fin j, ‖η i‖ ^ 2 = ∑ i : Fin j, ‖η i‖ ^ 2
  simp

private lemma continuous_embed :
    Continuous fun η : E j ↦ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η i) : E (j + 1)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  have hsub : (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ y i) : E (j + 1)) -
      (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ x i) : E (j + 1)) =
      (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ (y - x) i) : E (j + 1)) := by
    ext a
    refine Fin.cases ?_ (fun i ↦ rfl) a
    change (0 : ℝ) - 0 = 0
    ring
  rw [dist_eq_norm, hsub, norm_embed, ← dist_eq_norm]
  exact hy

private lemma cont_sum {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_coord {n : ℕ} (b : Fin n) : Continuous fun y : E n ↦ y b := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have hle : |y b - x b| ≤ ‖y - x‖ := by
    have hsq : |y b - x b| ^ 2 ≤ ‖y - x‖ ^ 2 := by
      rw [sq_abs, EuclideanSpace.norm_sq_eq]
      calc
        (y b - x b) ^ 2 = ‖(y - x) b‖ ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs]
          rfl
        _ ≤ ∑ c : Fin n, ‖(y - x) c‖ ^ 2 :=
          Finset.single_le_sum (f := fun c : Fin n ↦ ‖(y - x) c‖ ^ 2)
            (fun c _ ↦ sq_nonneg ‖(y - x) c‖) (Finset.mem_univ b)
    by_contra h
    push_neg at h
    nlinarith [abs_nonneg (y b - x b), norm_nonneg (y - x)]
  exact lt_of_le_of_lt hle (by rwa [← dist_eq_norm])

private lemma orthogonalGroup_inv_val {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      star (Q : Matrix (Fin n) (Fin n) ℝ) := by
  have h1 : ((Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    congr_arg Subtype.val (inv_mul_cancel Q)
  calc
    ((Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      = ((Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * 1 :=
          (mul_one _).symm
    _ = ((Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          ((Q : Matrix (Fin n) (Fin n) ℝ) * star (Q : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [Matrix.mem_unitaryGroup_iff.mp Q.2]
    _ = (((Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          (Q : Matrix (Fin n) (Fin n) ℝ)) * star (Q : Matrix (Fin n) (Fin n) ℝ) := by
          rw [mul_assoc]
    _ = 1 * star (Q : Matrix (Fin n) (Fin n) ℝ) := by rw [h1]
    _ = star (Q : Matrix (Fin n) (Fin n) ℝ) := one_mul _

private lemma orthogonalGroup_inv_apply {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (a b : Fin n) :
    ((Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b =
      (Q : Matrix (Fin n) (Fin n) ℝ) b a := by
  rw [orthogonalGroup_inv_val Q]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial]

private lemma continuous_rot_inv :
    Continuous fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦ rot p.1⁻¹ p.2 := by
  rw [continuous_iff_continuousAt]
  intro ⟨Q₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let d : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) → ℝ := fun p ↦
    ∑ a : Fin (j + 1),
      (∑ b : Fin (j + 1),
        ((p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) b a * p.2 b -
          (Q₀ : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) b a * y₀ b)) ^ 2
  have hd_cont : Continuous d := by
    refine cont_sum Finset.univ fun a _ ↦ Continuous.pow ?_ 2
    refine cont_sum Finset.univ fun b _ ↦ Continuous.sub ?_ continuous_const
    have hval : Continuous fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦
        (p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hrow : Continuous fun M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ ↦ M b :=
      continuous_apply b
    have hentry : Continuous fun r : Fin (j + 1) → ℝ ↦ r a :=
      continuous_apply a
    have hM : Continuous fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦
        (p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) b a :=
      hentry.comp (hrow.comp hval)
    have hy : Continuous fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦ p.2 b :=
      (continuous_coord b).comp continuous_snd
    exact hM.mul hy
  have hd0 : d (Q₀, y₀) = 0 := by
    simp [d]
  have hlt : ∀ᶠ p in 𝓝 (Q₀, y₀), d p < ε ^ 2 := by
    have ht : Tendsto d (𝓝 (Q₀, y₀)) (𝓝 0) := by
      rw [← hd0]
      exact hd_cont.continuousAt
    exact ht (Iio_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hlt] with p hp
  rw [dist_eq_norm]
  have hsq : ‖rot p.1⁻¹ p.2 - rot Q₀⁻¹ y₀‖ ^ 2 = d p := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hcoord : (rot p.1⁻¹ p.2 - rot Q₀⁻¹ y₀) a =
        ∑ b : Fin (j + 1),
          ((p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) b a * p.2 b -
            (Q₀ : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) b a * y₀ b) := by
      have h1 : (rot p.1⁻¹ p.2 - rot Q₀⁻¹ y₀) a = rot p.1⁻¹ p.2 a - rot Q₀⁻¹ y₀ a := rfl
      rw [h1, rot, rot, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [orthogonalGroup_inv_apply p.1 a b, orthogonalGroup_inv_apply Q₀ a b]
    rw [hcoord]
  have hsq_lt : ‖rot p.1⁻¹ p.2 - rot Q₀⁻¹ y₀‖ ^ 2 < ε ^ 2 := hsq ▸ hp
  by_contra h
  push_neg at h
  nlinarith [norm_nonneg (rot p.1⁻¹ p.2 - rot Q₀⁻¹ y₀)]

private lemma isProbabilityMeasure_haarO (n : ℕ) : IsProbabilityMeasure (haarO n) :=
  ⟨by
    rw [haarO, ← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin n) ℝ)]
    exact Measure.haarMeasure_self⟩

private lemma isMulLeftInvariant_haarO (n : ℕ) : Measure.IsMulLeftInvariant (haarO n) := by
  unfold haarO
  infer_instance

private lemma lintegral_rot_inv (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ)
    {f : E (j + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ : E (j + 1), f (rot Q⁻¹ ξ) ∂volume = ∫⁻ ξ : E (j + 1), f ξ ∂volume := by
  have hmp : MeasurePreserving (orthIso Q⁻¹) volume volume :=
    (orthIso Q⁻¹).measurePreserving
  calc
    ∫⁻ ξ : E (j + 1), f (rot Q⁻¹ ξ) ∂volume
      = ∫⁻ ξ : E (j + 1), f (orthIso Q⁻¹ ξ) ∂volume := rfl
    _ = ∫⁻ ξ : E (j + 1), f ξ ∂(Measure.map (orthIso Q⁻¹) volume) :=
        (lintegral_map hf hmp.measurable).symm
    _ = ∫⁻ ξ : E (j + 1), f ξ ∂volume := by rw [hmp.map_eq]

private lemma nontrivial_E {d : ℕ} (hd : 1 ≤ d) : Nontrivial (E d) := by
  refine ⟨⟨0, WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), ?_⟩⟩
  intro h
  have h0 := congr_arg (fun x : E d ↦ x ⟨0, hd⟩) h
  change (0 : ℝ) = 1 at h0
  norm_num at h0

private lemma volume_ball_pos (d : ℕ) :
    0 < (volume : Measure (E d)) (Metric.ball (0 : E d) 1) :=
  Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)

private lemma volume_closedBall_ne_top (d : ℕ) (r : ℝ) :
    (volume : Measure (E d)) (Metric.closedBall (0 : E d) r) ≠ ⊤ :=
  (isCompact_closedBall (0 : E d) r).measure_lt_top.ne

private lemma volume_ball_ne_top (d : ℕ) :
    (volume : Measure (E d)) (Metric.ball (0 : E d) 1) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    (isCompact_closedBall (0 : E d) 1).measure_lt_top).ne

private lemma volume_closedBall_zero_eq {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (E d)) (Metric.closedBall (0 : E d) r) =
      ENNReal.ofReal (r ^ d) * (volume : Measure (E d)) (Metric.ball (0 : E d) 1) := by
  simpa [finrank_euclideanSpace_fin] using
    (Measure.addHaar_closedBall (volume : Measure (E d)) (0 : E d) hr)

private lemma map_norm_volume (d : ℕ) (hd : 1 ≤ d) :
    (volume : Measure (E d)).map (fun x : E d ↦ ‖x‖) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun r ↦ (d : ℝ≥0∞) * (volume : Measure (E d)) (Metric.ball (0 : E d) 1) *
          ENNReal.ofReal (r ^ (d - 1))) := by
  haveI : Nontrivial (E d) := nontrivial_E hd
  set c : ℝ≥0∞ := (volume : Measure (E d)) (Metric.ball (0 : E d) 1) with hc_def
  set w : ℝ → ℝ≥0∞ := fun r ↦ (d : ℝ≥0∞) * c * ENNReal.ofReal (r ^ (d - 1)) with hw_def
  haveI : IsLocallyFiniteMeasure ((volume : Measure (E d)).map (fun x : E d ↦ ‖x‖)) := by
    refine ⟨fun t ↦ ⟨Iio (t + 1), Iio_mem_nhds (lt_add_one t), ?_⟩⟩
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iio]
    have hsub : (fun x : E d ↦ ‖x‖) ⁻¹' Iio (t + 1) ⊆ Metric.closedBall (0 : E d) (t + 1) := by
      intro x hx
      simp only [mem_preimage, mem_Iio] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.le
    exact lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall (0 : E d) (t + 1)).measure_lt_top
  have hρ : ∀ a b : ℝ, a < b →
      ((volume.restrict (Ioi (0 : ℝ))).withDensity w) (Ioc a b) =
        if b ≤ 0 then 0 else c * ENNReal.ofReal (b ^ d - max a 0 ^ d) := by
    intro a b hab
    rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    split_ifs with hb
    · have hemp : Ioc a b ∩ Ioi (0 : ℝ) = ∅ := by
        ext r
        simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        linarith
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
    · push_neg at hb
      have hinter : Ioc a b ∩ Ioi (0 : ℝ) = Ioc (max a 0) b := by
        ext r
        simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]
        tauto
      rw [hinter]
      set a' : ℝ := max a 0
      have ha'_nonneg : 0 ≤ a' := le_max_right a 0
      have ha'_le : a' ≤ b := max_le hab.le hb.le
      have hpull : ∫⁻ r in Ioc a' b, w r ∂volume =
          c * ∫⁻ r in Ioc a' b, ENNReal.ofReal ((d : ℝ) * r ^ (d - 1)) ∂volume := by
        rw [← lintegral_const_mul' c _ (volume_ball_ne_top d)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        simp only [hw_def]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
        ring
      rw [hpull]
      congr 1
      have hint : IntegrableOn (fun r : ℝ ↦ (d : ℝ) * r ^ (d - 1)) (Ioc a' b) volume :=
        (continuous_const.mul (continuous_pow (d - 1))).integrableOn_Ioc
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc a' b)] fun r : ℝ ↦ (d : ℝ) * r ^ (d - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (le_trans ha'_nonneg hr.1.le) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      congr 1
      rw [← intervalIntegral.integral_of_le ha'_le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hasDerivAt_pow d r)
        ((continuous_const.mul (continuous_pow (d - 1))).intervalIntegrable a' b)
  have hν : ∀ a b : ℝ, a < b →
      ((volume : Measure (E d)).map (fun x : E d ↦ ‖x‖)) (Ioc a b) =
        if b ≤ 0 then 0 else c * ENNReal.ofReal (b ^ d - max a 0 ^ d) := by
    intro a b hab
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Ioc]
    split_ifs with hb
    · have hsub : (fun x : E d ↦ ‖x‖) ⁻¹' Ioc a b ⊆ {(0 : E d)} := by
        intro x hx
        simp only [mem_preimage, mem_Ioc] at hx
        have h0 : ‖x‖ = 0 := le_antisymm (hx.2.trans hb) (norm_nonneg x)
        exact mem_singleton_iff.mpr (norm_eq_zero.mp h0)
      exact measure_mono_null hsub (measure_singleton (0 : E d))
    · push_neg at hb
      by_cases ha : a ≤ 0
      · have hmax : max a 0 = 0 := max_eq_right ha
        have h0d : (0 : ℝ) ^ d = 0 := zero_pow (by omega)
        rw [hmax, h0d, sub_zero]
        have hsub1 : Metric.closedBall (0 : E d) b \ {(0 : E d)} ⊆
            (fun x : E d ↦ ‖x‖) ⁻¹' Ioc a b := by
          intro x ⟨hx1, hx2⟩
          simp only [mem_preimage, mem_Ioc]
          rw [Metric.mem_closedBall, dist_zero_right] at hx1
          have hpos : 0 < ‖x‖ := norm_pos_iff.mpr (by simpa using hx2)
          exact ⟨lt_of_le_of_lt ha hpos, hx1⟩
        have hsub2 : (fun x : E d ↦ ‖x‖) ⁻¹' Ioc a b ⊆ Metric.closedBall (0 : E d) b := by
          intro x hx
          simp only [mem_preimage, mem_Ioc] at hx
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hx.2
        have hvol : (volume : Measure (E d)) ((fun x : E d ↦ ‖x‖) ⁻¹' Ioc a b) =
            (volume : Measure (E d)) (Metric.closedBall (0 : E d) b) := by
          apply le_antisymm (measure_mono hsub2)
          calc
            (volume : Measure (E d)) (Metric.closedBall (0 : E d) b)
              = (volume : Measure (E d)) (Metric.closedBall (0 : E d) b \ {(0 : E d)}) := by
                  rw [measure_diff_null (measure_singleton (0 : E d))]
            _ ≤ (volume : Measure (E d)) ((fun x : E d ↦ ‖x‖) ⁻¹' Ioc a b) := measure_mono hsub1
        rw [hvol, volume_closedBall_zero_eq hb.le, mul_comm]
      · push_neg at ha
        have hmax : max a 0 = a := max_eq_left ha.le
        rw [hmax]
        have hset : (fun x : E d ↦ ‖x‖) ⁻¹' Ioc a b =
            Metric.closedBall (0 : E d) b \ Metric.closedBall (0 : E d) a := by
          ext x
          simp only [mem_preimage, mem_Ioc, mem_diff, Metric.mem_closedBall, dist_zero_right,
            not_le]
          tauto
        rw [hset]
        have hunion : Metric.closedBall (0 : E d) b =
            (Metric.closedBall (0 : E d) b \ Metric.closedBall (0 : E d) a) ∪
              Metric.closedBall (0 : E d) a :=
          (diff_union_of_subset (Metric.closedBall_subset_closedBall hab.le)).symm
        have hvol_eq : (volume : Measure (E d)) (Metric.closedBall (0 : E d) a) +
            (volume : Measure (E d))
              (Metric.closedBall (0 : E d) b \ Metric.closedBall (0 : E d) a) =
            (volume : Measure (E d)) (Metric.closedBall (0 : E d) a) +
              c * ENNReal.ofReal (b ^ d - a ^ d) := by
          have h1 : (volume : Measure (E d)) (Metric.closedBall (0 : E d) a) +
              (volume : Measure (E d))
                (Metric.closedBall (0 : E d) b \ Metric.closedBall (0 : E d) a) =
              (volume : Measure (E d)) (Metric.closedBall (0 : E d) b) := by
            rw [add_comm]
            conv_rhs => rw [hunion]
            exact (measure_union disjoint_sdiff_left measurableSet_closedBall).symm
          have hsub_add : a ^ d + (b ^ d - a ^ d) = b ^ d := by ring
          rw [h1, volume_closedBall_zero_eq hb.le, volume_closedBall_zero_eq ha.le,
            mul_comm (ENNReal.ofReal (b ^ d)), mul_comm (ENNReal.ofReal (a ^ d)), ← mul_add,
            ← ENNReal.ofReal_add (pow_nonneg ha.le d) (sub_nonneg.mpr (by gcongr)),
            hsub_add]
        exact (ENNReal.add_right_inj (volume_closedBall_ne_top d a)).mp hvol_eq
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [hν a b hab, hρ a b hab]

private lemma lintegral_fun_norm_volume {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : E d, g ‖x‖ ∂volume =
      (d : ℝ≥0∞) * (volume : Measure (E d)) (Metric.ball (0 : E d) 1) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g r ∂volume := by
  have hw : Measurable (fun r : ℝ ↦
      (d : ℝ≥0∞) * (volume : Measure (E d)) (Metric.ball (0 : E d) 1) *
        ENNReal.ofReal (r ^ (d - 1))) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  calc
    ∫⁻ x : E d, g ‖x‖ ∂volume
      = ∫⁻ r, g r ∂((volume : Measure (E d)).map (fun x : E d ↦ ‖x‖)) :=
        (lintegral_map hg continuous_norm.measurable).symm
    _ = ∫⁻ r, g r ∂((volume.restrict (Ioi (0 : ℝ))).withDensity (fun r ↦
          (d : ℝ≥0∞) * (volume : Measure (E d)) (Metric.ball (0 : E d) 1) *
            ENNReal.ofReal (r ^ (d - 1)))) := by
        rw [map_norm_volume d hd]
    _ = ∫⁻ r in Ioi (0 : ℝ),
          ((d : ℝ≥0∞) * (volume : Measure (E d)) (Metric.ball (0 : E d) 1) *
            ENNReal.ofReal (r ^ (d - 1))) * g r ∂volume :=
        lintegral_withDensity_eq_lintegral_mul _ hw hg
    _ = (d : ℝ≥0∞) * (volume : Measure (E d)) (Metric.ball (0 : E d) 1) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g r ∂volume := by
        have hfg : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 1)) * g r :=
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul hg
        rw [← lintegral_const_mul _ hfg]
        refine lintegral_congr fun r ↦ ?_
        exact mul_assoc _ _ _

private noncomputable def eZero (j : ℕ) : E (j + 1) :=
  WithLp.toLp 2 (Fin.cons (1 : ℝ) fun _ : Fin j ↦ (0 : ℝ))

private lemma norm_eZero (j : ℕ) : ‖eZero j‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  change ‖(1 : ℝ)‖ ^ 2 + ∑ _ : Fin j, ‖(0 : ℝ)‖ ^ 2 = 1 ^ 2
  simp

private noncomputable def radAvg (f : E (j + 1) → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ Q, f (rot Q⁻¹ (r • eZero j)) ∂haarO (j + 1)

private lemma lintegral_rot_inv_eq_radAvg (f : E (j + 1) → ℝ≥0∞) (x : E (j + 1)) :
    ∫⁻ Q, f (rot Q⁻¹ x) ∂haarO (j + 1) = radAvg f ‖x‖ := by
  haveI : Measure.IsMulLeftInvariant (haarO (j + 1)) := isMulLeftInvariant_haarO (j + 1)
  have hnorm : ‖‖x‖ • eZero j‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), norm_eZero, mul_one]
  obtain ⟨R, hR⟩ := exists_rot_eq x (‖x‖ • eZero j) hnorm.symm
  have hrot : ∀ Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ,
      rot Q⁻¹ x = rot (R⁻¹ * Q)⁻¹ (‖x‖ • eZero j) := by
    intro Q
    rw [mul_inv_rev, inv_inv, rot_mul]
    exact congr_arg (rot Q⁻¹) hR.symm
  calc
    ∫⁻ Q, f (rot Q⁻¹ x) ∂haarO (j + 1)
      = ∫⁻ Q, f (rot (R⁻¹ * Q)⁻¹ (‖x‖ • eZero j)) ∂haarO (j + 1) := by
        refine lintegral_congr fun Q ↦ ?_
        rw [hrot Q]
    _ = ∫⁻ Q, f (rot Q⁻¹ (‖x‖ • eZero j)) ∂haarO (j + 1) :=
        lintegral_mul_left_eq_self (fun Q ↦ f (rot Q⁻¹ (‖x‖ • eZero j))) R⁻¹

private lemma measurable_radAvg {f : E (j + 1) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (radAvg f) := by
  haveI : IsProbabilityMeasure (haarO (j + 1)) := isProbabilityMeasure_haarO (j + 1)
  have h : Measurable fun p : ℝ × Matrix.orthogonalGroup (Fin (j + 1)) ℝ ↦
      f (rot p.2⁻¹ (p.1 • eZero j)) :=
    hf.comp (continuous_rot_inv.comp
      (continuous_snd.prodMk (continuous_fst.smul continuous_const))).measurable
  exact h.lintegral_prod_right'

private lemma continuous_rot_inv_embed (j : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E j ↦
      rot p.1⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ p.2 i)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨Q₀, η₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let d : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E j → ℝ := fun p ↦
    ∑ a : Fin (j + 1),
      (∑ i : Fin j,
        ((p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i.succ a * p.2 i -
          (Q₀ : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i.succ a * η₀ i)) ^ 2
  have hd_cont : Continuous d := by
    refine cont_sum Finset.univ fun a _ ↦ Continuous.pow ?_ 2
    refine cont_sum Finset.univ fun i _ ↦ Continuous.sub ?_ continuous_const
    have hval : Continuous fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E j ↦
        (p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hrow : Continuous fun M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ ↦ M i.succ :=
      continuous_apply i.succ
    have hentry : Continuous fun r : Fin (j + 1) → ℝ ↦ r a :=
      continuous_apply a
    have hM : Continuous fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E j ↦
        (p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i.succ a :=
      hentry.comp (hrow.comp hval)
    have hη : Continuous fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E j ↦ p.2 i :=
      (continuous_coord i).comp continuous_snd
    exact hM.mul hη
  have hd0 : d (Q₀, η₀) = 0 := by
    simp [d]
  have hlt : ∀ᶠ p in 𝓝 (Q₀, η₀), d p < ε ^ 2 := by
    have ht : Tendsto d (𝓝 (Q₀, η₀)) (𝓝 0) := by
      rw [← hd0]
      exact hd_cont.continuousAt
    exact ht (Iio_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hlt] with p hp
  rw [dist_eq_norm]
  change ‖rot p.1⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ p.2 i)) -
      rot Q₀⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η₀ i))‖ < ε
  have hsq :
      ‖rot p.1⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ p.2 i)) -
        rot Q₀⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η₀ i))‖ ^ 2 = d p := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hcoord_one : ∀ (Q : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) (η : E j),
        rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η i)) a =
          ∑ i : Fin j, (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i.succ a * η i := by
      intro Q η
      rw [rot, toEuclideanLin_apply_coord, Fin.sum_univ_succ]
      change ((Q⁻¹ : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) :
            Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a 0 * (0 : ℝ) +
          ∑ i : Fin j,
            ((Q⁻¹ : Matrix.orthogonalGroup (Fin (j + 1)) ℝ) :
              Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a i.succ * η i = _
      rw [mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [orthogonalGroup_inv_apply Q a i.succ]
    have hcoord :
        (rot p.1⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ p.2 i)) -
          rot Q₀⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η₀ i))) a =
        ∑ i : Fin j,
          ((p.1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i.succ a * p.2 i -
            (Q₀ : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) i.succ a * η₀ i) := by
      have h1 :
          (rot p.1⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ p.2 i)) -
            rot Q₀⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η₀ i))) a =
          rot p.1⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ p.2 i)) a -
            rot Q₀⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η₀ i)) a := rfl
      rw [h1, hcoord_one p.1 p.2, hcoord_one Q₀ η₀, ← Finset.sum_sub_distrib]
    rw [hcoord]
  have hsq_lt :
      ‖rot p.1⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ p.2 i)) -
        rot Q₀⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η₀ i))‖ ^ 2 < ε ^ 2 :=
    hsq ▸ hp
  by_contra h
  push_neg at h
  nlinarith [norm_nonneg (rot p.1⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ p.2 i)) -
    rot Q₀⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η₀ i)))]

private lemma lintegral_hyp_eq (hj : 1 ≤ j) {f : E (j + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ *
      f (rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η i))) ∂volume ∂haarO (j + 1) =
      (j : ℝ≥0∞) * (volume : Measure (E j)) (Metric.ball (0 : E j) 1) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ j) * radAvg f r ∂volume := by
  haveI : IsProbabilityMeasure (haarO (j + 1)) := isProbabilityMeasure_haarO (j + 1)
  have hmeas1 : Measurable fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E j ↦
      ENNReal.ofReal ‖p.2‖ *
        f (rot p.1⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ p.2 i))) := by
    have h1 : Measurable fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E j ↦
        ENNReal.ofReal ‖p.2‖ :=
      ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_snd)
    exact h1.mul (hf.comp (continuous_rot_inv_embed j).measurable)
  calc
    ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ *
        f (rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η i))) ∂volume ∂haarO (j + 1)
      = ∫⁻ η : E j, ∫⁻ Q, ENNReal.ofReal ‖η‖ *
          f (rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η i)))
          ∂haarO (j + 1) ∂volume :=
        lintegral_lintegral_swap hmeas1.aemeasurable
    _ = ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * radAvg f ‖η‖ ∂volume := by
        refine lintegral_congr fun η ↦ ?_
        rw [lintegral_const_mul' (ENNReal.ofReal ‖η‖) _ ENNReal.ofReal_ne_top,
          lintegral_rot_inv_eq_radAvg, norm_embed]
    _ = (j : ℝ≥0∞) * (volume : Measure (E j)) (Metric.ball (0 : E j) 1) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (j - 1)) * (ENNReal.ofReal r * radAvg f r)
            ∂volume := by
        have hg : Measurable fun r : ℝ ↦ ENNReal.ofReal r * radAvg f r :=
          ENNReal.measurable_ofReal.mul (measurable_radAvg hf)
        exact lintegral_fun_norm_volume hj hg
    _ = (j : ℝ≥0∞) * (volume : Measure (E j)) (Metric.ball (0 : E j) 1) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ j) * radAvg f r ∂volume := by
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← pow_succ,
          Nat.sub_add_cancel hj]

private lemma lintegral_space_eq {f : E (j + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ : E (j + 1), f ξ ∂volume =
      ((j + 1 : ℕ) : ℝ≥0∞) * (volume : Measure (E (j + 1))) (Metric.ball (0 : E (j + 1)) 1) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ j) * radAvg f r ∂volume := by
  haveI : IsProbabilityMeasure (haarO (j + 1)) := isProbabilityMeasure_haarO (j + 1)
  have hmeas2 : Measurable fun p : Matrix.orthogonalGroup (Fin (j + 1)) ℝ × E (j + 1) ↦
      f (rot p.1⁻¹ p.2) :=
    hf.comp continuous_rot_inv.measurable
  calc
    ∫⁻ ξ : E (j + 1), f ξ ∂volume
      = ∫⁻ _ : Matrix.orthogonalGroup (Fin (j + 1)) ℝ,
          (∫⁻ ξ : E (j + 1), f ξ ∂volume) ∂haarO (j + 1) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ Q, ∫⁻ ξ : E (j + 1), f (rot Q⁻¹ ξ) ∂volume ∂haarO (j + 1) := by
        refine lintegral_congr fun Q ↦ ?_
        exact (lintegral_rot_inv Q hf).symm
    _ = ∫⁻ ξ : E (j + 1), ∫⁻ Q, f (rot Q⁻¹ ξ) ∂haarO (j + 1) ∂volume :=
        lintegral_lintegral_swap hmeas2.aemeasurable
    _ = ∫⁻ ξ : E (j + 1), radAvg f ‖ξ‖ ∂volume := by
        refine lintegral_congr fun ξ ↦ lintegral_rot_inv_eq_radAvg f ξ
    _ = ((j + 1 : ℕ) : ℝ≥0∞) * (volume : Measure (E (j + 1))) (Metric.ball (0 : E (j + 1)) 1) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ j) * radAvg f r ∂volume :=
        lintegral_fun_norm_volume (by omega) (measurable_radAvg hf)

/-- Integration over all hyperplanes with the weight `|η|` is integration over the space. -/
theorem hyperplane_polar (hj : 1 ≤ j) : ∃ C : ℝ, 0 < C ∧ ∀ f : E (j + 1) → ℝ≥0∞, Measurable f →
    ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ *
      f (rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η i))) ∂volume ∂haarO (j + 1) =
        ENNReal.ofReal C * ∫⁻ ξ, f ξ := by
  set vj : ℝ≥0∞ := (volume : Measure (E j)) (Metric.ball (0 : E j) 1)
  set vj1 : ℝ≥0∞ := (volume : Measure (E (j + 1))) (Metric.ball (0 : E (j + 1)) 1)
  have hvj_pos : 0 < vj.toReal :=
    ENNReal.toReal_pos (volume_ball_pos j).ne' (volume_ball_ne_top j)
  have hvj1_pos : 0 < vj1.toReal :=
    ENNReal.toReal_pos (volume_ball_pos (j + 1)).ne' (volume_ball_ne_top (j + 1))
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  set C : ℝ := ((j : ℝ) * vj.toReal) / (((j + 1 : ℕ) : ℝ) * vj1.toReal)
  have hC_pos : 0 < C := div_pos (mul_pos hj_pos hvj_pos) (mul_pos hj1_pos hvj1_pos)
  have hC_eq : (j : ℝ≥0∞) * vj = ENNReal.ofReal C * (((j + 1 : ℕ) : ℝ≥0∞) * vj1) := by
    have hdenom_ne : ((j + 1 : ℕ) : ℝ) * vj1.toReal ≠ 0 := (mul_pos hj1_pos hvj1_pos).ne'
    calc
      (j : ℝ≥0∞) * vj
        = ENNReal.ofReal (j : ℝ) * ENNReal.ofReal vj.toReal := by
          rw [ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (volume_ball_ne_top j)]
      _ = ENNReal.ofReal ((j : ℝ) * vj.toReal) := (ENNReal.ofReal_mul (Nat.cast_nonneg j)).symm
      _ = ENNReal.ofReal (C * (((j + 1 : ℕ) : ℝ) * vj1.toReal)) := by
          rw [div_mul_cancel₀ _ hdenom_ne]
      _ = ENNReal.ofReal C * ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * vj1.toReal) :=
          ENNReal.ofReal_mul hC_pos.le
      _ = ENNReal.ofReal C * (((j + 1 : ℕ) : ℝ≥0∞) * vj1) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg (j + 1)), ENNReal.ofReal_natCast,
            ENNReal.ofReal_toReal (volume_ball_ne_top (j + 1))]
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  rw [lintegral_hyp_eq hj hf, lintegral_space_eq hf]
  change (j : ℝ≥0∞) * vj * _ = ENNReal.ofReal C * (((j + 1 : ℕ) : ℝ≥0∞) * vj1 * _)
  rw [← mul_assoc, ← hC_eq]

end KPlane
