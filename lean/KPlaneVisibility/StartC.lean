-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FibInst
public import KPlaneVisibility.FibMeas
public import KPlaneVisibility.DirGeom

/-!
# Starting bounds for the conditional averages

The determinant argument for lines, and two planes with a common line.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {K : Set (Z 3 2)} {d b C : ℝ}

private abbrev Ix : Type := (Fin 3 → ℤ) × (Fin 2 → ℤ)

/-! ### Continuity, measurability, and basic volume bounds -/

private lemma continuous_eval_E {n : ℕ} (j : Fin n) : Continuous fun x : E n ↦ (x j : ℝ) :=
  PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j

private lemma continuous_mat_entry {k m : ℕ} (i : Fin m) (j : Fin k) :
    Continuous fun A : Mat k m ↦ A i j :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_slope {l m : ℕ} :
    Continuous fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ ?_)
  refine ((continuous_mat_entry r 0).comp continuous_fst).add ?_
  have hsum : ∀ s : Finset (Fin l),
      Continuous fun p : Mat (l + 1) m × E l ↦ ∑ c ∈ s, p.1 r c.succ * p.2 c := by
    intro s
    classical
    refine Finset.induction_on s (by simpa using continuous_const) fun c s hc ih ↦ ?_
    simp_rw [Finset.sum_insert hc]
    exact (((continuous_mat_entry r c.succ).comp continuous_fst).mul
      ((continuous_eval_E c).comp continuous_snd)).add ih
  exact hsum Finset.univ

private lemma continuous_tailC {l m : ℕ} : Continuous (tailC (l := l) (m := m)) :=
  continuous_pi fun i ↦ continuous_pi fun c ↦ continuous_mat_entry i c.succ

private lemma continuous_tri :
    Continuous fun t : E 2 × E 2 × E 2 ↦ tri t.1 t.2.1 t.2.2 := by
  unfold tri
  have h10 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.1 0 :=
    (continuous_eval_E 0).comp continuous_fst
  have h11 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.1 1 :=
    (continuous_eval_E 1).comp continuous_fst
  have h20 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.2.1 0 :=
    (continuous_eval_E 0).comp (continuous_fst.comp continuous_snd)
  have h21 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.2.1 1 :=
    (continuous_eval_E 1).comp (continuous_fst.comp continuous_snd)
  have h30 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.2.2 0 :=
    (continuous_eval_E 0).comp (continuous_snd.comp continuous_snd)
  have h31 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.2.2 1 :=
    (continuous_eval_E 1).comp (continuous_snd.comp continuous_snd)
  exact ((h20.sub h10).mul (h31.sub h11)).sub ((h21.sub h11).mul (h30.sub h10))

private lemma tailC_joinA {l m : ℕ} (w : E l) (v : E m) (B : Mat l m) :
    tailC (joinA w v B) = B := by
  ext i c
  simp [tailC, joinA]

private lemma measurableSet_wbox (l : ℕ) : MeasurableSet (wbox l) := by
  have hEq : wbox l = ⋂ j : Fin l, (fun w : E l ↦ |w j|) ⁻¹' Set.Iic 1 := by
    ext w
    simp [wbox]
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Iic.preimage (continuous_eval_E j).abs.measurable

private lemma measurableSet_box {k m : ℕ} (r : ℝ) : MeasurableSet (box k m r) := by
  have hEq : box k m r =
      ⋂ i : Fin m, ⋂ j : Fin k, (fun A : Mat k m ↦ |A i j|) ⁻¹' Set.Iic r := by
    ext A
    simp [box]
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_Iic.preimage (continuous_mat_entry i j).abs.measurable

private lemma measurableSet_cube (i : ℕ) (q : Ix) :
    MeasurableSet (cube (k := 3) (m := 2) i q) := by
  have hEq : cube (k := 3) (m := 2) i q =
      (⋂ a : Fin 3, (fun z : Z 3 2 ↦ (2 : ℝ) ^ i * z.1 a) ⁻¹'
        Set.Ico (q.1 a : ℝ) ((q.1 a : ℝ) + 1)) ∩
      (⋂ a : Fin 2, (fun z : Z 3 2 ↦ (2 : ℝ) ^ i * z.2 a) ⁻¹'
        Set.Ico (q.2 a : ℝ) ((q.2 a : ℝ) + 1)) := by
    ext z
    simp [cube, cell, Prod.ext_iff, funext_iff, Int.floor_eq_iff, Set.mem_Ico]
  rw [hEq]
  refine (MeasurableSet.iInter fun a ↦ measurableSet_Ico.preimage ?_).inter
    (MeasurableSet.iInter fun a ↦ measurableSet_Ico.preimage ?_)
  · exact (continuous_const.mul ((continuous_eval_E a).comp continuous_fst)).measurable
  · exact (continuous_const.mul ((continuous_eval_E a).comp continuous_snd)).measurable

private lemma volume_wbox_lt_top (l : ℕ) : (volume : Measure (E l)) (wbox l) < ⊤ := by
  have hsub : wbox l ⊆ Metric.closedBall (0 : E l) ((l : ℝ) + 1) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin l, ‖w j‖ ^ 2 ≤ ((l : ℝ) + 1) ^ 2 := by
      calc ∑ j : Fin l, ‖w j‖ ^ 2
          ≤ ∑ _j : Fin l, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
            have h1 := abs_le.mp (hw j)
            nlinarith
        _ = (l : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((l : ℝ) + 1) ^ 2 := by nlinarith
    calc √(∑ j : Fin l, ‖w j‖ ^ 2)
        ≤ √(((l : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = (l : ℝ) + 1 := Real.sqrt_sq (by positivity)
  exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top

private lemma volume_wbox_pos (l : ℕ) : 0 < (volume : Measure (E l)) (wbox l) := by
  have hsub : Metric.ball (0 : E l) 1 ⊆ wbox l := by
    intro w hw j
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hsq : |w j| ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hmem : j ∈ (Finset.univ : Finset (Fin l)) := Finset.mem_univ j
      have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖w i‖) hmem
      simpa [Real.norm_eq_abs] using hle
    have habs : |w j| ≤ ‖w‖ := by
      nlinarith [abs_nonneg (w j), norm_nonneg w]
    linarith
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 one_pos) (measure_mono hsub)

private lemma volume_box_lt_top : (volume : Measure (Mat 3 2)) (box 3 2 1) < ⊤ := by
  have hEq : (box 3 2 1 : Set (Fin 2 → Fin 3 → ℝ)) =
      Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1 := by
    ext A
    constructor
    · intro h i _ j _
      exact abs_le.mp (h i j)
    · intro h i j
      exact abs_le.mpr (h i (mem_univ i) j (mem_univ j))
  change (volume : Measure (Fin 2 → Fin 3 → ℝ)) (box 3 2 1) < ⊤
  rw [hEq]
  change (Measure.pi fun _ : Fin 2 ↦ (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)))
    (Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) < ⊤
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi, Real.volume_Icc]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.pow_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

/-! ### `ENNReal` and `lintegral` utilities -/

private lemma ofReal_inv_eq {x : ℝ} (hx : 0 < x) :
    (ENNReal.ofReal x)⁻¹ = ENNReal.ofReal x⁻¹ := by
  have hne0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.mpr hx).ne'
  have hnet : ENNReal.ofReal x ≠ ∞ := ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal x * ENNReal.ofReal x⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hx.le, mul_inv_cancel₀ hx.ne', ENNReal.ofReal_one]
  calc (ENNReal.ofReal x)⁻¹ = (ENNReal.ofReal x)⁻¹ * 1 := (mul_one _).symm
    _ = (ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal x * ENNReal.ofReal x⁻¹) := by rw [hmul]
    _ = ((ENNReal.ofReal x)⁻¹ * ENNReal.ofReal x) * ENNReal.ofReal x⁻¹ := (mul_assoc _ _ _).symm
    _ = 1 * ENNReal.ofReal x⁻¹ := by rw [ENNReal.inv_mul_cancel hne0 hnet]
    _ = ENNReal.ofReal x⁻¹ := one_mul _

private lemma ofReal_lt_of_lt_toReal {x : ℝ≥0∞} {Z : ℝ} (hZ : 0 < Z) (h : Z < x.toReal) :
    ENNReal.ofReal Z < x := by
  by_contra hle
  push_neg at hle
  have hle' : x.toReal ≤ Z := by
    calc x.toReal ≤ (ENNReal.ofReal Z).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = Z := ENNReal.toReal_ofReal hZ.le
  linarith

private lemma lt_toReal_of_ofReal_lt {x : ℝ≥0∞} {Z : ℝ} (hZ : 0 ≤ Z) (hx : x ≠ ∞)
    (h : ENNReal.ofReal Z < x) : Z < x.toReal := by
  rw [← ENNReal.toReal_ofReal hZ]
  exact ENNReal.toReal_strict_mono hx h

private lemma two_rpow_pow_nat (a : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ a) ^ n = (2 : ℝ) ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ a) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

private lemma two_rpow_inv (a : ℝ) : ((2 : ℝ) ^ a)⁻¹ = (2 : ℝ) ^ (-a) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma lintegral_ite_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {P : α → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) :
    ∫⁻ x, (if P x then (1 : ℝ≥0∞) else 0) ∂μ = μ {x | P x} := by
  have hEq : (fun x ↦ if P x then (1 : ℝ≥0∞) else 0) =
      {x | P x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : P x <;> simp [hx]
  rw [hEq, lintegral_indicator_const hP, one_mul]

private lemma setLIntegral_ite_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) :
    ∫⁻ x in s, (if P x then (1 : ℝ≥0∞) else 0) ∂μ = μ {x | x ∈ s ∧ P x} := by
  rw [← lintegral_indicator hs]
  have hEq : s.indicator (fun x ↦ if P x then (1 : ℝ≥0∞) else 0) =
      {x | x ∈ s ∧ P x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ s <;> by_cases hPx : P x <;> simp [hx, hPx]
  have hsP : MeasurableSet {x | x ∈ s ∧ P x} := hs.inter hP
  rw [hEq, lintegral_indicator_const hsP, one_mul]

private lemma lintegral_gt_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ≥0∞} (hf : Measurable f) {Z : ℝ≥0∞} (hZ0 : Z ≠ 0) (hZt : Z ≠ ∞) :
    ∫⁻ x, (if Z < f x then (1 : ℝ≥0∞) else 0) ∂μ ≤ Z⁻¹ * ∫⁻ x, f x ∂μ := by
  have hmeas : Measurable fun x ↦ if Z < f x then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_Ioi.preimage hf) measurable_const measurable_const
  have h1 : Z * ∫⁻ x, (if Z < f x then (1 : ℝ≥0∞) else 0) ∂μ ≤ ∫⁻ x, f x ∂μ := by
    rw [← lintegral_const_mul Z hmeas]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : Z < f x
    · simp only [hx, ↓reduceIte, mul_one]
      exact hx.le
    · simp [hx]
  calc ∫⁻ x, (if Z < f x then (1 : ℝ≥0∞) else 0) ∂μ
      = (Z⁻¹ * Z) * ∫⁻ x, (if Z < f x then (1 : ℝ≥0∞) else 0) ∂μ := by
        rw [ENNReal.inv_mul_cancel hZ0 hZt, one_mul]
    _ = Z⁻¹ * (Z * ∫⁻ x, (if Z < f x then (1 : ℝ≥0∞) else 0) ∂μ) := mul_assoc _ _ _
    _ ≤ Z⁻¹ * ∫⁻ x, f x ∂μ := mul_le_mul' le_rfl h1

private lemma measure_cube_pred (ν : Measure (Z 3 2)) (i : ℕ) (P : Ix → Prop) [DecidablePred P] :
    ν {z | P (cell i z)} = ∑' q : Ix, if P q then ν (cube i q) else 0 := by
  have hEq : {z : Z 3 2 | P (cell i z)} = ⋃ q : Ix, if P q then cube i q else ∅ := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hz
      exact ⟨cell i z, by simp [hz, cube]⟩
    · rintro ⟨q, hq⟩
      by_cases hPq : P q
      · simp only [hPq, ↓reduceIte, cube, mem_setOf_eq] at hq
        rwa [hq]
      · simp [hPq] at hq
  rw [hEq, measure_iUnion]
  · congr 1
    funext q
    split_ifs <;> simp
  · intro q₁ q₂ hne
    rw [Function.onFun]
    by_cases h1 : P q₁ <;> by_cases h2 : P q₂ <;> simp [h1, h2]
    exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ hne (hz1.symm.trans hz2)
  · intro q
    split_ifs
    · exact measurableSet_cube i q
    · exact MeasurableSet.empty

private lemma tsum_cube (ν : Measure (Z 3 2)) (i : ℕ) :
    ∑' q : Ix, ν (cube i q) = ν univ := by
  have h := measure_cube_pred ν i (fun _ ↦ True)
  simpa using h.symm

private lemma avg_apply_eq {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) {S : Set (Z 3 2)} (hS : MeasurableSet S) :
    avg σ S = ∫⁻ A : Mat 3 2, σ A S := by
  rw [avg, Measure.bind_apply hS σ.measurable.aemeasurable,
    ← lintegral_indicator (measurableSet_box 1)]
  congr 1
  funext A
  by_cases hA : A ∈ box 3 2 1 <;> simp [hA, h0]

private lemma avg_univ_lt_top {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (hσ1 : ∀ A, σ A univ ≤ 1) : avg σ univ < ⊤ := by
  rw [avg, Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
  calc ∫⁻ A in box 3 2 1, σ A univ
      ≤ ∫⁻ _A in box 3 2 1, (1 : ℝ≥0∞) := lintegral_mono fun A ↦ hσ1 A
    _ = volume (box 3 2 1) := by rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ < ⊤ := volume_box_lt_top

private lemma avg_univ_pos {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (hne : avg σ ≠ 0) : 0 < avg σ univ := by
  by_contra h
  rw [not_lt, nonpos_iff_eq_zero] at h
  exact hne (Measure.measure_univ_eq_zero.mp h)

/-! ### Cube diameter and Frostman cube bounds -/

private lemma coord_close {i : ℕ} {a b : ℝ} (h : ⌊(2 : ℝ) ^ i * a⌋ = ⌊(2 : ℝ) ^ i * b⌋) :
    |a - b| ≤ (2 : ℝ) ^ (-(i : ℝ)) := by
  have h1 : (⌊(2 : ℝ) ^ i * a⌋ : ℝ) ≤ (2 : ℝ) ^ i * a := Int.floor_le _
  have h2 : (2 : ℝ) ^ i * a < (⌊(2 : ℝ) ^ i * a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : (⌊(2 : ℝ) ^ i * a⌋ : ℝ) ≤ (2 : ℝ) ^ i * b := by rw [h]; exact Int.floor_le _
  have h4 : (2 : ℝ) ^ i * b < (⌊(2 : ℝ) ^ i * a⌋ : ℝ) + 1 := by rw [h]; exact Int.lt_floor_add_one _
  have hab : |(2 : ℝ) ^ i * (a - b)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  rw [abs_mul, abs_of_pos h2pos] at hab
  have hrw : (2 : ℝ) ^ (-(i : ℝ)) = ((2 : ℝ) ^ i)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hrw]
  calc |a - b| = ((2 : ℝ) ^ i)⁻¹ * ((2 : ℝ) ^ i * |a - b|) := by field_simp
    _ ≤ ((2 : ℝ) ^ i)⁻¹ * 1 := mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr h2pos.le)
    _ = ((2 : ℝ) ^ i)⁻¹ := mul_one _

private lemma cube_subset_closedBall (i : ℕ) (q : Ix) {z₀ : Z 3 2} (hz₀ : z₀ ∈ cube i q) :
    cube i q ⊆ Metric.closedBall z₀ (2 * (2 : ℝ) ^ (-(i : ℝ))) := by
  intro z hz
  have hcell : cell i z = cell i z₀ := hz.trans hz₀.symm
  have hr : 0 ≤ (2 : ℝ) ^ (-(i : ℝ)) := by positivity
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ a : Fin 3, ‖(z.1 - z₀.1) a‖ ^ 2 ≤ (2 * (2 : ℝ) ^ (-(i : ℝ))) ^ 2 := by
      calc ∑ a : Fin 3, ‖(z.1 - z₀.1) a‖ ^ 2
          ≤ ∑ _a : Fin 3, ((2 : ℝ) ^ (-(i : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have hfa : ⌊(2 : ℝ) ^ i * z.1 a⌋ = ⌊(2 : ℝ) ^ i * z₀.1 a⌋ :=
              congrFun (congrArg Prod.fst hcell) a
            have hcc := abs_le.mp (coord_close hfa)
            nlinarith
        _ = 3 * ((2 : ℝ) ^ (-(i : ℝ))) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (2 : ℝ) ^ (-(i : ℝ))) ^ 2 := by nlinarith
    calc √(∑ a : Fin 3, ‖(z.1 - z₀.1) a‖ ^ 2)
        ≤ √((2 * (2 : ℝ) ^ (-(i : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = 2 * (2 : ℝ) ^ (-(i : ℝ)) := Real.sqrt_sq (by positivity)
  · rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ a : Fin 2, ‖(z.2 - z₀.2) a‖ ^ 2 ≤ (2 * (2 : ℝ) ^ (-(i : ℝ))) ^ 2 := by
      calc ∑ a : Fin 2, ‖(z.2 - z₀.2) a‖ ^ 2
          ≤ ∑ _a : Fin 2, ((2 : ℝ) ^ (-(i : ℝ))) ^ 2 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have hfa : ⌊(2 : ℝ) ^ i * z.2 a⌋ = ⌊(2 : ℝ) ^ i * z₀.2 a⌋ :=
              congrFun (congrArg Prod.snd hcell) a
            have hcc := abs_le.mp (coord_close hfa)
            nlinarith
        _ = 2 * ((2 : ℝ) ^ (-(i : ℝ))) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (2 : ℝ) ^ (-(i : ℝ))) ^ 2 := by nlinarith
    calc √(∑ a : Fin 2, ‖(z.2 - z₀.2) a‖ ^ 2)
        ≤ √((2 * (2 : ℝ) ^ (-(i : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = 2 * (2 : ℝ) ^ (-(i : ℝ)) := Real.sqrt_sq (by positivity)

private lemma frost_cube_le {ν : Measure (Z 3 2)} {α M : ℝ} (hF : Frost ν α M) (i : ℕ) (q : Ix) :
    ν (cube i q) ≤ ENNReal.ofReal (max M 1 * (2 : ℝ) ^ α * (2 : ℝ) ^ (-(i : ℝ) * α)) := by
  by_cases hne : (cube i q).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hpos : 0 < 2 * (2 : ℝ) ^ (-(i : ℝ)) := by positivity
    calc ν (cube i q)
        ≤ ν (Metric.closedBall z₀ (2 * (2 : ℝ) ^ (-(i : ℝ)))) :=
          measure_mono (cube_subset_closedBall i q hz₀)
      _ ≤ ENNReal.ofReal (M * (2 * (2 : ℝ) ^ (-(i : ℝ))) ^ α) := hF z₀ _ hpos
      _ ≤ ENNReal.ofReal (max M 1 * (2 : ℝ) ^ α * (2 : ℝ) ^ (-(i : ℝ) * α)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left M 1) (by positivity)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact zero_le

/-! ### Cube masses and `A`-coordinate formulas for `lineFib` and `flagFib` -/

private lemma lineFib_fib_cube (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (i : ℕ) (q : Ix) (θ : E 2 × E 2) :
    lineFib.fib σ θ (cube i q) = ∫⁻ B : Mat 2 2, σ (joinA θ.1 θ.2 B) (cube i q) := by
  have hm : AEMeasurable (fun B : Mat 2 2 ↦ σ (lineFib.join θ B)) volume :=
    (σ.measurable.comp (lineFib_isFib.join_cont θ).measurable).aemeasurable
  rw [Fib.fib, Measure.bind_apply (measurableSet_cube i q) hm]
  rfl

private lemma measurable_lineFib_fib_cube (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (i : ℕ) (q : Ix) :
    Measurable fun θ : E 2 × E 2 ↦ lineFib.fib σ θ (cube i q) := by
  simp_rw [lineFib_fib_cube]
  exact ((σ.measurable_coe (measurableSet_cube i q)).comp measurable_joinA).lintegral_prod_right'

private lemma lintegral_lineFib_fib_cube {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (i : ℕ) (q : Ix) (w : E 2) :
    ∫⁻ v : E 2, lineFib.fib σ (w, v) (cube i q) = avg σ (cube i q) := by
  simp_rw [lineFib_fib_cube]
  rw [lintegral_joinA w _ (σ.measurable_coe (measurableSet_cube i q)),
    avg_apply_eq h0 (measurableSet_cube i q)]

private lemma flagFib_fib_cube (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (i : ℕ) (Q : Ix) (θ : (E 2 × E 2) × (E 1 × E 2)) :
    flagFib.fib σ θ (cube i Q) =
      ∫⁻ c : Mat 1 2, σ (joinA θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 c)) (cube i Q) := by
  have hm : AEMeasurable (fun c : Mat 1 2 ↦ σ (flagFib.join θ c)) volume :=
    (σ.measurable.comp (flagFib_isFib.join_cont θ).measurable).aemeasurable
  rw [Fib.fib, Measure.bind_apply (measurableSet_cube i Q) hm]
  rfl

private lemma measurable_flagFib_fib_cube (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (i : ℕ) (Q : Ix) :
    Measurable fun θ : (E 2 × E 2) × (E 1 × E 2) ↦ flagFib.fib σ θ (cube i Q) := by
  simp_rw [flagFib_fib_cube]
  exact ((σ.measurable_coe (measurableSet_cube i Q)).comp
    flagFib_isFib.join_meas).lintegral_prod_right'

private lemma lintegral_flagFib_fib_cube (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (i : ℕ) (Q : Ix) (w v : E 2) (q : E 1) :
    ∫⁻ v' : E 2, flagFib.fib σ ((w, v), (q, v')) (cube i Q) =
      lineFib.fib σ (w, v) (cube i Q) := by
  simp_rw [flagFib_fib_cube, lineFib_fib_cube]
  exact lintegral_joinA q (fun B : Mat 2 2 ↦ σ (joinA w v B) (cube i Q))
    ((σ.measurable_coe (measurableSet_cube i Q)).comp
      (lineFib_isFib.join_cont (w, v)).measurable)

private lemma lineFib_prob_cube_eq (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (i : ℕ) (Ev : (E 2 × E 2) → Ix → Prop) [∀ θ q, Decidable (Ev θ q)]
    (hEv : ∀ q, MeasurableSet {θ : E 2 × E 2 | Ev θ q}) :
    lineFib.prob σ (fun θ _ z ↦ Ev θ (cell i z)) =
      ∑' q : Ix, ∫⁻ A : Mat 3 2,
        σ A (cube i q) * volume {w : E 2 | w ∈ wbox 2 ∧ Ev (w, slope A w) q} := by
  simp only [Fib.prob, lineFib]
  have hinner : ∀ θ : E 2 × E 2,
      ∫⁻ B : Mat 2 2, σ (joinA θ.1 θ.2 B) {z | Ev θ (cell i z)} =
        ∑' q : Ix, ∫⁻ B : Mat 2 2,
          if Ev θ q then σ (joinA θ.1 θ.2 B) (cube i q) else 0 := by
    intro θ
    simp_rw [measure_cube_pred]
    refine lintegral_tsum fun q ↦ ?_
    by_cases hq : Ev θ q
    · simp only [hq, ↓reduceIte]
      exact ((σ.measurable_coe (measurableSet_cube i q)).comp
        (lineFib_isFib.join_cont θ).measurable).aemeasurable
    · simp [hq]
  simp_rw [hinner]
  have hmeas_q : ∀ q : Ix, Measurable fun θ : E 2 × E 2 ↦
      ∫⁻ B : Mat 2 2, if Ev θ q then σ (joinA θ.1 θ.2 B) (cube i q) else 0 := by
    intro q
    have hj : Measurable fun p : (E 2 × E 2) × Mat 2 2 ↦
        if Ev p.1 q then σ (joinA p.1.1 p.1.2 p.2) (cube i q) else 0 :=
      Measurable.ite ((hEv q).preimage measurable_fst)
        ((σ.measurable_coe (measurableSet_cube i q)).comp measurable_joinA)
        measurable_const
    exact hj.lintegral_prod_right'
  rw [lintegral_tsum fun q ↦ (hmeas_q q).aemeasurable]
  congr 1
  funext q
  rw [lintegral_prod _ (hmeas_q q).aemeasurable]
  have hjoin : ∀ w : E 2,
      ∫⁻ v : E 2, ∫⁻ B : Mat 2 2,
          (if Ev (w, v) q then σ (joinA w v B) (cube i q) else 0) =
        ∫⁻ A : Mat 3 2,
          if Ev (w, slope A w) q then σ A (cube i q) else 0 := by
    intro w
    have hstep : ∀ v : E 2, ∀ B : Mat 2 2,
        (if Ev (w, v) q then σ (joinA w v B) (cube i q) else 0) =
          (if Ev (w, slope (joinA w v B) w) q then σ (joinA w v B) (cube i q) else 0) := by
      intro v B
      rw [slope_joinA]
    simp_rw [hstep]
    refine lintegral_joinA w (fun A : Mat 3 2 ↦
      if Ev (w, slope A w) q then σ A (cube i q) else 0) ?_
    have hmap : Measurable fun A : Mat 3 2 ↦ (w, slope A w) :=
      measurable_const.prodMk
        (continuous_slope.comp (continuous_id.prodMk continuous_const)).measurable
    exact Measurable.ite ((hEv q).preimage hmap)
      (σ.measurable_coe (measurableSet_cube i q)) measurable_const
  simp_rw [hjoin]
  have hpair : Measurable fun p : E 2 × Mat 3 2 ↦
      if Ev (p.1, slope p.2 p.1) q then σ p.2 (cube i q) else 0 := by
    have hmap : Measurable fun p : E 2 × Mat 3 2 ↦ (p.1, slope p.2 p.1) :=
      measurable_fst.prodMk
        (continuous_slope.comp (continuous_snd.prodMk continuous_fst)).measurable
    exact Measurable.ite ((hEv q).preimage hmap)
      ((σ.measurable_coe (measurableSet_cube i q)).comp measurable_snd) measurable_const
  rw [lintegral_lintegral_swap hpair.aemeasurable]
  congr 1
  funext A
  have hfac : ∀ w : E 2,
      (if Ev (w, slope A w) q then σ A (cube i q) else 0) =
        σ A (cube i q) * (if Ev (w, slope A w) q then (1 : ℝ≥0∞) else 0) := by
    intro w
    split_ifs <;> simp
  simp_rw [hfac]
  have hmeas_w : MeasurableSet {w : E 2 | Ev (w, slope A w) q} := by
    have hmap : Measurable fun w : E 2 ↦ (w, slope A w) :=
      measurable_id.prodMk
        (continuous_slope.comp (continuous_const.prodMk continuous_id)).measurable
    exact (hEv q).preimage hmap
  rw [lintegral_const_mul _ (Measurable.ite hmeas_w measurable_const measurable_const),
    setLIntegral_ite_one volume (measurableSet_wbox 2) hmeas_w]

private lemma flagFib_prob_cube_eq (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (i : ℕ) (Ev : ((E 2 × E 2) × (E 1 × E 2)) → Ix → Prop) [∀ θ Q, Decidable (Ev θ Q)]
    (hEv : ∀ Q, MeasurableSet {θ | Ev θ Q}) :
    flagFib.prob σ (fun θ _ z ↦ Ev θ (cell i z)) =
      ∑' Q : Ix, ∫⁻ w in wbox 2, ∫⁻ A : Mat 3 2,
        σ A (cube i Q) *
          volume {q : E 1 | q ∈ wbox 1 ∧ Ev ((w, slope A w), (q, slope (tailC A) q)) Q} := by
  simp only [Fib.prob, flagFib]
  have hinner : ∀ θ : (E 2 × E 2) × (E 1 × E 2),
      ∫⁻ c : Mat 1 2, σ (joinA θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 c)) {z | Ev θ (cell i z)} =
        ∑' Q : Ix, ∫⁻ c : Mat 1 2,
          if Ev θ Q then σ (joinA θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 c)) (cube i Q) else 0 := by
    intro θ
    simp_rw [measure_cube_pred]
    refine lintegral_tsum fun Q ↦ ?_
    by_cases hQ : Ev θ Q
    · simp only [hQ, ↓reduceIte]
      exact ((σ.measurable_coe (measurableSet_cube i Q)).comp
        (flagFib_isFib.join_cont θ).measurable).aemeasurable
    · simp [hQ]
  simp_rw [hinner]
  have hH_meas : ∀ Q : Ix, Measurable fun θ : (E 2 × E 2) × (E 1 × E 2) ↦
      ∫⁻ c : Mat 1 2,
        if Ev θ Q then σ (joinA θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 c)) (cube i Q) else 0 := by
    intro Q
    have hj : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
        if Ev p.1 Q then σ (flagFib.join p.1 p.2) (cube i Q) else 0 :=
      Measurable.ite ((hEv Q).preimage measurable_fst)
        ((σ.measurable_coe (measurableSet_cube i Q)).comp flagFib_isFib.join_meas)
        measurable_const
    exact hj.lintegral_prod_right'
  rw [lintegral_tsum fun Q ↦ (hH_meas Q).aemeasurable]
  congr 1
  funext Q
  let H : (E 2 × E 2) × (E 1 × E 2) → ℝ≥0∞ := fun θ ↦
    ∫⁻ c : Mat 1 2,
      if Ev θ Q then σ (joinA θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 c)) (cube i Q) else 0
  have hH : Measurable H := hH_meas Q
  rw [lintegral_prod H hH.aemeasurable]
  have hH2 : ∀ θ₁ : E 2 × E 2,
      ∫⁻ θ₂, H (θ₁, θ₂) ∂((volume.restrict (wbox 1)).prod volume) =
        ∫⁻ q in wbox 1, ∫⁻ v' : E 2, H (θ₁, (q, v')) := by
    intro θ₁
    exact lintegral_prod (fun θ₂ ↦ H (θ₁, θ₂))
      (hH.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hH1 : Measurable fun θ₁ : E 2 × E 2 ↦
      ∫⁻ θ₂, H (θ₁, θ₂) ∂((volume.restrict (wbox 1)).prod volume) :=
    hH.lintegral_prod_right'
  rw [lintegral_prod _ hH1.aemeasurable]
  simp_rw [hH2]
  congr 1
  funext w
  have hvq_meas : Measurable fun p : E 2 × E 1 ↦ ∫⁻ v' : E 2, H ((w, p.1), (p.2, v')) := by
    have hmap : Measurable fun p : (E 2 × E 1) × E 2 ↦ ((w, p.1.1), (p.1.2, p.2)) :=
      (measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (hH.comp hmap).lintegral_prod_right'
  rw [lintegral_lintegral_swap hvq_meas.aemeasurable]
  have hstep1 : ∀ q : E 1, ∀ v : E 2,
      ∫⁻ v' : E 2, H ((w, v), (q, v')) =
        ∫⁻ B : Mat 2 2,
          if Ev ((w, v), (q, slope B q)) Q then σ (joinA w v B) (cube i Q) else 0 := by
    intro q v
    change ∫⁻ v' : E 2, ∫⁻ c : Mat 1 2,
        (if Ev ((w, v), (q, v')) Q then σ (joinA w v (joinA q v' c)) (cube i Q) else 0) = _
    have hrew : ∀ v' : E 2, ∀ c : Mat 1 2,
        (if Ev ((w, v), (q, v')) Q then σ (joinA w v (joinA q v' c)) (cube i Q) else 0) =
          (if Ev ((w, v), (q, slope (joinA q v' c) q)) Q then
            σ (joinA w v (joinA q v' c)) (cube i Q) else 0) := by
      intro v' c
      rw [slope_joinA]
    simp_rw [hrew]
    refine lintegral_joinA q (fun B : Mat 2 2 ↦
      if Ev ((w, v), (q, slope B q)) Q then σ (joinA w v B) (cube i Q) else 0) ?_
    have hmap : Measurable fun B : Mat 2 2 ↦ ((w, v), (q, slope B q)) :=
      measurable_const.prodMk
        (measurable_const.prodMk
          (continuous_slope.comp (continuous_id.prodMk continuous_const)).measurable)
    exact Measurable.ite ((hEv Q).preimage hmap)
      ((σ.measurable_coe (measurableSet_cube i Q)).comp
        (lineFib_isFib.join_cont (w, v)).measurable)
      measurable_const
  simp_rw [hstep1]
  have hstep2 : ∀ q : E 1,
      ∫⁻ v : E 2, ∫⁻ B : Mat 2 2,
          (if Ev ((w, v), (q, slope B q)) Q then σ (joinA w v B) (cube i Q) else 0) =
        ∫⁻ A : Mat 3 2,
          if Ev ((w, slope A w), (q, slope (tailC A) q)) Q then σ A (cube i Q) else 0 := by
    intro q
    have hrew : ∀ v : E 2, ∀ B : Mat 2 2,
        (if Ev ((w, v), (q, slope B q)) Q then σ (joinA w v B) (cube i Q) else 0) =
          (if Ev ((w, slope (joinA w v B) w), (q, slope (tailC (joinA w v B)) q)) Q then
            σ (joinA w v B) (cube i Q) else 0) := by
      intro v B
      rw [slope_joinA, tailC_joinA]
    simp_rw [hrew]
    refine lintegral_joinA w (fun A : Mat 3 2 ↦
      if Ev ((w, slope A w), (q, slope (tailC A) q)) Q then σ A (cube i Q) else 0) ?_
    have hmap : Measurable fun A : Mat 3 2 ↦ ((w, slope A w), (q, slope (tailC A) q)) :=
      (measurable_const.prodMk
        (continuous_slope.comp (continuous_id.prodMk continuous_const)).measurable).prodMk
        (measurable_const.prodMk
          (continuous_slope.comp (continuous_tailC.prodMk continuous_const)).measurable)
    exact Measurable.ite ((hEv Q).preimage hmap)
      (σ.measurable_coe (measurableSet_cube i Q)) measurable_const
  simp_rw [hstep2]
  have hqA_meas : Measurable fun p : E 1 × Mat 3 2 ↦
      if Ev ((w, slope p.2 w), (p.1, slope (tailC p.2) p.1)) Q then σ p.2 (cube i Q) else 0 := by
    have hmap : Measurable fun p : E 1 × Mat 3 2 ↦
        ((w, slope p.2 w), (p.1, slope (tailC p.2) p.1)) :=
      (measurable_const.prodMk
        (continuous_slope.comp (continuous_snd.prodMk continuous_const)).measurable).prodMk
        (measurable_fst.prodMk
          (continuous_slope.comp
            ((continuous_tailC.comp continuous_snd).prodMk continuous_fst)).measurable)
    exact Measurable.ite ((hEv Q).preimage hmap)
      ((σ.measurable_coe (measurableSet_cube i Q)).comp measurable_snd) measurable_const
  rw [lintegral_lintegral_swap hqA_meas.aemeasurable]
  congr 1
  funext A
  have hfac : ∀ q : E 1,
      (if Ev ((w, slope A w), (q, slope (tailC A) q)) Q then σ A (cube i Q) else 0) =
        σ A (cube i Q) *
          (if Ev ((w, slope A w), (q, slope (tailC A) q)) Q then (1 : ℝ≥0∞) else 0) := by
    intro q
    split_ifs <;> simp
  simp_rw [hfac]
  have hmeas_q : MeasurableSet {q : E 1 | Ev ((w, slope A w), (q, slope (tailC A) q)) Q} := by
    have hmap : Measurable fun q : E 1 ↦ ((w, slope A w), (q, slope (tailC A) q)) :=
      measurable_const.prodMk
        (measurable_id.prodMk
          (continuous_slope.comp (continuous_const.prodMk continuous_id)).measurable)
    exact (hEv Q).preimage hmap
  rw [lintegral_const_mul _ (Measurable.ite hmeas_q measurable_const measurable_const),
    setLIntegral_ite_one volume (measurableSet_wbox 1) hmeas_q]

private lemma flagFib_prob_first_eq (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (i : ℕ) (Ev₁ : (E 2 × E 2) → Ix → Prop) [∀ θ₁ Q, Decidable (Ev₁ θ₁ Q)]
    (hEv₁ : ∀ Q, MeasurableSet {θ₁ : E 2 × E 2 | Ev₁ θ₁ Q}) :
    flagFib.prob σ (fun θ _ z ↦ Ev₁ θ.1 (cell i z)) =
      volume (wbox 1) * lineFib.prob σ (fun θ₁ _ z ↦ Ev₁ θ₁ (cell i z)) := by
  rw [flagFib_prob_cube_eq σ i (fun θ Q ↦ Ev₁ θ.1 Q) (fun Q ↦ (hEv₁ Q).preimage measurable_fst),
    lineFib_prob_cube_eq σ i Ev₁ hEv₁, ← ENNReal.tsum_mul_left]
  congr 1
  funext Q
  have hvol : ∀ (w : E 2) (A : Mat 3 2),
      volume {q : E 1 | q ∈ wbox 1 ∧ Ev₁ (w, slope A w) Q} =
        volume (wbox 1) * (if Ev₁ (w, slope A w) Q then (1 : ℝ≥0∞) else 0) := by
    intro w A
    by_cases h : Ev₁ (w, slope A w) Q <;> simp [h]
  simp_rw [hvol]
  have hrew : ∀ (w : E 2) (A : Mat 3 2),
      σ A (cube i Q) * (volume (wbox 1) * (if Ev₁ (w, slope A w) Q then (1 : ℝ≥0∞) else 0)) =
        volume (wbox 1) * (if Ev₁ (w, slope A w) Q then σ A (cube i Q) else 0) := by
    intro w A
    split_ifs <;> ring
  simp_rw [hrew]
  have hpair : Measurable fun p : E 2 × Mat 3 2 ↦
      if Ev₁ (p.1, slope p.2 p.1) Q then σ p.2 (cube i Q) else 0 := by
    have hmap : Measurable fun p : E 2 × Mat 3 2 ↦ (p.1, slope p.2 p.1) :=
      measurable_fst.prodMk
        (continuous_slope.comp (continuous_snd.prodMk continuous_fst)).measurable
    exact Measurable.ite ((hEv₁ Q).preimage hmap)
      ((σ.measurable_coe (measurableSet_cube i Q)).comp measurable_snd) measurable_const
  have hpull : ∀ w : E 2,
      ∫⁻ A : Mat 3 2,
          volume (wbox 1) * (if Ev₁ (w, slope A w) Q then σ A (cube i Q) else 0) =
        volume (wbox 1) * ∫⁻ A : Mat 3 2,
          if Ev₁ (w, slope A w) Q then σ A (cube i Q) else 0 := by
    intro w
    exact lintegral_const_mul _ (hpair.comp (measurable_const.prodMk measurable_id))
  simp_rw [hpull]
  rw [lintegral_const_mul _ hpair.lintegral_prod_right',
    lintegral_lintegral_swap hpair.aemeasurable]
  congr 1
  congr 1
  funext A
  have hfac : ∀ w : E 2,
      (if Ev₁ (w, slope A w) Q then σ A (cube i Q) else 0) =
        σ A (cube i Q) * (if Ev₁ (w, slope A w) Q then (1 : ℝ≥0∞) else 0) := by
    intro w
    split_ifs <;> simp
  simp_rw [hfac]
  have hmeas_w : MeasurableSet {w : E 2 | Ev₁ (w, slope A w) Q} := by
    have hmap : Measurable fun w : E 2 ↦ (w, slope A w) :=
      measurable_id.prodMk
        (continuous_slope.comp (continuous_const.prodMk continuous_id)).measurable
    exact (hEv₁ Q).preimage hmap
  rw [lintegral_const_mul _ (Measurable.ite hmeas_w measurable_const measurable_const),
    setLIntegral_ite_one volume (measurableSet_wbox 2) hmeas_w]

/-! ### Separated pairs in one dimension -/

private lemma set_abs_lt_eq_ball (q : E 1) (δ : ℝ) :
    {q' : E 1 | |q 0 - q' 0| < δ} = Metric.ball q δ := by
  ext q'
  simp only [mem_setOf_eq, Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq,
    Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [abs_sub_comm]

private lemma volume_ball_E1 (q : E 1) {δ : ℝ} (hδ : 0 < δ) :
    (volume : Measure (E 1)) (Metric.ball q δ) =
      ENNReal.ofReal δ * (volume : Measure (E 1)) (Metric.ball (0 : E 1) 1) := by
  rw [Measure.addHaar_ball (volume : Measure (E 1)) q hδ.le]
  simp

private lemma oneD_pairs : ∃ c : ℝ, 0 < c ∧ ∀ (S : Set (E 1)), MeasurableSet S →
    volume S < ⊤ →
    ENNReal.ofReal ((volume.real S) ^ 2 / 2) ≤
      (volume : Measure (E 1)).prod volume
        {t : E 1 × E 1 | t.1 ∈ S ∧ t.2 ∈ S ∧ c * volume.real S ≤ |t.1 0 - t.2 0|} := by
  set V₁ : ℝ≥0∞ := (volume : Measure (E 1)) (Metric.ball (0 : E 1) 1)
  have hV₁_pos : 0 < V₁ := Metric.measure_ball_pos volume 0 one_pos
  have hV₁_lt : V₁ < ⊤ := measure_ball_lt_top
  set V₁r : ℝ := V₁.toReal
  have hV₁r_pos : 0 < V₁r := ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne
  refine ⟨1 / (2 * V₁r), by positivity, fun S hS hSlt ↦ ?_⟩
  set p : ℝ := volume.real S
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  by_cases hp : p = 0
  · rw [hp]
    norm_num
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  set δ : ℝ := 1 / (2 * V₁r) * p
  have hδ_pos : 0 < δ := by positivity
  have hTmeas : MeasurableSet {t : E 1 × E 1 | t.1 ∈ S ∧ t.2 ∈ S ∧ δ ≤ |t.1 0 - t.2 0|} := by
    have h1 : Continuous fun t : E 1 × E 1 ↦ (t.1 0 : ℝ) :=
      (continuous_eval_E 0).comp continuous_fst
    have h2 : Continuous fun t : E 1 × E 1 ↦ (t.2 0 : ℝ) :=
      (continuous_eval_E 0).comp continuous_snd
    have hcont : Continuous fun t : E 1 × E 1 ↦ |t.1 0 - t.2 0| := (h1.sub h2).abs
    exact (hS.preimage measurable_fst).inter
      ((hS.preimage measurable_snd).inter (measurableSet_Ici.preimage hcont.measurable))
  have hslice : ∀ q ∈ S,
      ENNReal.ofReal (p / 2) ≤ volume {q' : E 1 | q' ∈ S ∧ δ ≤ |q 0 - q' 0|} := by
    intro q _hq
    have hsub : S ⊆ {q' : E 1 | |q 0 - q' 0| < δ} ∪ {q' : E 1 | q' ∈ S ∧ δ ≤ |q 0 - q' 0|} := by
      intro q' hq'
      by_cases hlt : |q 0 - q' 0| < δ
      · exact Or.inl hlt
      · exact Or.inr ⟨hq', le_of_not_gt hlt⟩
    have hvol_bad : volume {q' : E 1 | |q 0 - q' 0| < δ} = ENNReal.ofReal (p / 2) := by
      rw [set_abs_lt_eq_ball, volume_ball_E1 q hδ_pos]
      change ENNReal.ofReal δ * V₁ = ENNReal.ofReal (p / 2)
      rw [← ENNReal.ofReal_toReal hV₁_lt.ne, ← ENNReal.ofReal_mul hδ_pos.le]
      congr 1
      change 1 / (2 * V₁r) * p * V₁r = p / 2
      field_simp
    have hle : ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) ≤
        ENNReal.ofReal (p / 2) + volume {q' : E 1 | q' ∈ S ∧ δ ≤ |q 0 - q' 0|} := by
      calc ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2)
          = ENNReal.ofReal p := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ = volume S := ENNReal.ofReal_toReal hSlt.ne
        _ ≤ volume ({q' : E 1 | |q 0 - q' 0| < δ} ∪
              {q' : E 1 | q' ∈ S ∧ δ ≤ |q 0 - q' 0|}) := measure_mono hsub
        _ ≤ volume {q' : E 1 | |q 0 - q' 0| < δ} +
              volume {q' : E 1 | q' ∈ S ∧ δ ≤ |q 0 - q' 0|} := measure_union_le _ _
        _ = ENNReal.ofReal (p / 2) + volume {q' : E 1 | q' ∈ S ∧ δ ≤ |q 0 - q' 0|} := by
            rw [hvol_bad]
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
  calc ENNReal.ofReal (p ^ 2 / 2)
      = ENNReal.ofReal (p / 2) * ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = ENNReal.ofReal (p / 2) * volume S := by
        rw [show ENNReal.ofReal p = volume S from ENNReal.ofReal_toReal hSlt.ne]
    _ = ∫⁻ _q in S, ENNReal.ofReal (p / 2) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
    _ = ∫⁻ q, S.indicator (fun _ ↦ ENNReal.ofReal (p / 2)) q :=
        (lintegral_indicator hS _).symm
    _ ≤ ∫⁻ q, volume (Prod.mk q ⁻¹'
          {t : E 1 × E 1 | t.1 ∈ S ∧ t.2 ∈ S ∧ δ ≤ |t.1 0 - t.2 0|}) := by
        refine lintegral_mono fun q ↦ ?_
        by_cases hq : q ∈ S
        · simp only [Set.indicator_of_mem hq]
          have hpre : Prod.mk q ⁻¹'
              {t : E 1 × E 1 | t.1 ∈ S ∧ t.2 ∈ S ∧ δ ≤ |t.1 0 - t.2 0|} =
              {q' : E 1 | q' ∈ S ∧ δ ≤ |q 0 - q' 0|} := by
            ext q'
            simp [hq]
          rw [hpre]
          exact hslice q hq
        · simp [hq]
    _ = (volume.prod volume) {t : E 1 × E 1 | t.1 ∈ S ∧ t.2 ∈ S ∧ δ ≤ |t.1 0 - t.2 0|} :=
        (Measure.prod_apply hTmeas).symm

/-! ### Proof of `line_start` -/

/-- `C ≥ (2d+s)/3` for lines. -/
theorem line_start (hD : FiveData K σ d b C) (hd : 49 / 10 ≤ d) (hd5 : d ≤ 5) :
    ∀ c < (2 * d + 3.492) / 3, PolyExc fun i ↦ lineFib.prob σ fun θ _ z ↦
      (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (lineFib.fib σ θ) z := by
  classical
  intro c hc
  obtain ⟨c₃, hc₃, hthree⟩ := three_points
  set ε : ℝ := (2 * d + 3.492) / 3 - c
  have hε : 0 < ε := sub_pos.mpr hc
  set T : ℝ≥0∞ := avg σ univ
  have hT_pos : 0 < T := avg_univ_pos hD.ne
  have hT_lt : T < ⊤ := avg_univ_lt_top hD.test.mass_le
  set T_r : ℝ := T.toReal
  have hT_r_pos : 0 < T_r := ENNReal.toReal_pos hT_pos.ne' hT_lt.ne
  set W₂ : ℝ≥0∞ := (volume : Measure (E 2)) (wbox 2)
  have hW₂_lt : W₂ < ⊤ := volume_wbox_lt_top 2
  set W₂_r : ℝ := W₂.toReal
  have hW₂_r_nonneg : 0 ≤ W₂_r := ENNReal.toReal_nonneg
  set Cs : ℝ := (2 : ℝ) ^ (3.492 : ℝ)
  have hCs_pos : 0 < Cs := by positivity
  set Cd : ℝ := max C 1 * (2 : ℝ) ^ d
  have hCd_pos : 0 < Cd := by positivity
  set K₁ : ℝ := 64 * T_r ^ 6 * Cs * W₂_r ^ 3 * Cd ^ 2 / c₃ ^ 3
  have hK₁_nonneg : 0 ≤ K₁ := by positivity
  set K₁' : ℝ := max K₁ 1
  have hK₁'_pos : 0 < K₁' := lt_of_lt_of_le one_pos (le_max_right K₁ 1)
  set C₀ : ℝ := K₁' ^ (1 / 6 : ℝ)
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  refine ⟨ε / 2, C₀, by positivity, fun i ↦ ?_⟩
  set Z : ℝ := (2 : ℝ) ^ (-(i : ℝ) * c)
  have hZ_pos : 0 < Z := by positivity
  set Zₑ : ℝ≥0∞ := ENNReal.ofReal Z
  have hZₑ_ne0 : Zₑ ≠ 0 := (ENNReal.ofReal_pos.mpr hZ_pos).ne'
  have hZₑ_net : Zₑ ≠ ∞ := ENNReal.ofReal_ne_top
  set P' : ℝ≥0∞ := lineFib.prob σ fun θ _ z ↦ Zₑ < lineFib.fib σ θ (cube i (cell i z))
  have hP_le : lineFib.prob σ (fun θ _ z ↦ Z < cm i (lineFib.fib σ θ) z) ≤ P' :=
    prob_mono fun θ _ z hz ↦ ofReal_lt_of_lt_toReal hZ_pos hz
  refine hP_le.trans ?_
  have hEv_meas : ∀ q : Ix, MeasurableSet {θ : E 2 × E 2 | Zₑ < lineFib.fib σ θ (cube i q)} :=
    fun q ↦ measurableSet_Ioi.preimage (measurable_lineFib_fib_cube σ i q)
  have hP'_eq : P' = ∑' q : Ix, ∫⁻ A : Mat 3 2,
      σ A (cube i q) * volume {w : E 2 | w ∈ wbox 2 ∧ Zₑ < lineFib.fib σ (w, slope A w) (cube i q)} :=
    lineFib_prob_cube_eq σ i (fun θ q ↦ Zₑ < lineFib.fib σ θ (cube i q)) hEv_meas
  have hP'_lt : P' < ⊤ := by
    rw [hP'_eq]
    calc ∑' q : Ix, ∫⁻ A : Mat 3 2,
            σ A (cube i q) *
              volume {w : E 2 | w ∈ wbox 2 ∧ Zₑ < lineFib.fib σ (w, slope A w) (cube i q)}
        ≤ ∑' q : Ix, ∫⁻ A : Mat 3 2, σ A (cube i q) * W₂ := by
          refine ENNReal.tsum_le_tsum fun q ↦ lintegral_mono fun A ↦
            mul_le_mul' le_rfl (measure_mono fun w hw ↦ hw.1)
      _ = ∑' q : Ix, avg σ (cube i q) * W₂ := by
          congr 1; funext q
          rw [lintegral_mul_const _ (σ.measurable_coe (measurableSet_cube i q)),
            avg_apply_eq hD.test.chart (measurableSet_cube i q)]
      _ = T * W₂ := by rw [ENNReal.tsum_mul_right, tsum_cube]
      _ < ⊤ := ENNReal.mul_lt_top hT_lt hW₂_lt
  set P_r : ℝ := P'.toReal
  have hP_r_nonneg : 0 ≤ P_r := ENNReal.toReal_nonneg
  by_cases hP0 : P_r = 0
  · have hP'_zero : P' = 0 := by
      rw [← ENNReal.ofReal_toReal hP'_lt.ne]
      change ENNReal.ofReal P_r = 0
      rw [hP0, ENNReal.ofReal_zero]
    rw [hP'_zero]
    exact zero_le
  have hP_r_pos : 0 < P_r := lt_of_le_of_ne hP_r_nonneg (Ne.symm hP0)
  set lam : ℝ := P_r / (2 * T_r)
  have hlam_pos : 0 < lam := by positivity
  set Δ : ℝ := c₃ * lam ^ (3 / 2 : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  let S : Ix → Mat 3 2 → Set (E 2) := fun q A ↦
    {w : E 2 | w ∈ wbox 2 ∧ Zₑ < lineFib.fib σ (w, slope A w) (cube i q)}
  have hS_sub : ∀ q A, S q A ⊆ wbox 2 := fun _ _ _ hw ↦ hw.1
  have hS_meas : ∀ q A, MeasurableSet (S q A) := by
    intro q A
    have hmap : Measurable fun w : E 2 ↦ (w, slope A w) :=
      measurable_id.prodMk
        (continuous_slope.comp (continuous_const.prodMk continuous_id)).measurable
    exact (measurableSet_wbox 2).inter ((hEv_meas q).preimage hmap)
  have hS_vol_meas : ∀ q : Ix, Measurable fun A : Mat 3 2 ↦ volume (S q A) := by
    intro q
    have hEq : ∀ A : Mat 3 2,
        volume (S q A) =
          ∫⁻ w in wbox 2, (if Zₑ < lineFib.fib σ (w, slope A w) (cube i q) then (1 : ℝ≥0∞) else 0) := by
      intro A
      have hmap : Measurable fun w : E 2 ↦ (w, slope A w) :=
        measurable_id.prodMk
          (continuous_slope.comp (continuous_const.prodMk continuous_id)).measurable
      exact (setLIntegral_ite_one volume (measurableSet_wbox 2) ((hEv_meas q).preimage hmap)).symm
    simp_rw [hEq]
    have hjoint : Measurable fun p : Mat 3 2 × E 2 ↦
        if Zₑ < lineFib.fib σ (p.2, slope p.1 p.2) (cube i q) then (1 : ℝ≥0∞) else 0 := by
      have hmap : Measurable fun p : Mat 3 2 × E 2 ↦ (p.2, slope p.1 p.2) :=
        measurable_snd.prodMk continuous_slope.measurable
      exact Measurable.ite ((hEv_meas q).preimage hmap) measurable_const measurable_const
    exact hjoint.lintegral_prod_right'
  have hsplit : ENNReal.ofReal (P_r / 2) ≤
      ∑' q : Ix, ∫⁻ A : Mat 3 2,
        if ENNReal.ofReal lam ≤ volume (S q A) then σ A (cube i q) * volume (S q A) else 0 := by
    have hle : P' ≤
        (∑' q : Ix, ∫⁻ A : Mat 3 2, σ A (cube i q) * ENNReal.ofReal lam) +
        (∑' q : Ix, ∫⁻ A : Mat 3 2,
          if ENNReal.ofReal lam ≤ volume (S q A) then σ A (cube i q) * volume (S q A) else 0) := by
      rw [hP'_eq, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun q ↦ ?_
      rw [← lintegral_add_left ((σ.measurable_coe (measurableSet_cube i q)).mul_const _)]
      refine lintegral_mono fun A ↦ ?_
      by_cases hbig : ENNReal.ofReal lam ≤ volume (S q A)
      · simp only [hbig, ↓reduceIte]
        exact le_add_self
      · simp only [hbig, ↓reduceIte, add_zero]
        exact mul_le_mul' le_rfl (le_of_not_ge hbig)
    have hfirst : (∑' q : Ix, ∫⁻ A : Mat 3 2, σ A (cube i q) * ENNReal.ofReal lam) =
        ENNReal.ofReal (P_r / 2) := by
      have hq : ∀ q : Ix,
          ∫⁻ A : Mat 3 2, σ A (cube i q) * ENNReal.ofReal lam =
            avg σ (cube i q) * ENNReal.ofReal lam := by
        intro q
        rw [lintegral_mul_const _ (σ.measurable_coe (measurableSet_cube i q)),
          avg_apply_eq hD.test.chart (measurableSet_cube i q)]
      simp_rw [hq]
      rw [ENNReal.tsum_mul_right, tsum_cube]
      change T * ENNReal.ofReal lam = ENNReal.ofReal (P_r / 2)
      rw [← ENNReal.ofReal_toReal hT_lt.ne, ← ENNReal.ofReal_mul hT_r_pos.le]
      congr 1
      change T_r * (P_r / (2 * T_r)) = P_r / 2
      field_simp
    have hP'_split : ENNReal.ofReal (P_r / 2) + ENNReal.ofReal (P_r / 2) = P' := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
        ENNReal.ofReal_toReal hP'_lt.ne]
    rw [hfirst, ← hP'_split] at hle
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
  set vol₃ : Measure (E 2 × E 2 × E 2) :=
    (volume : Measure (E 2)).prod ((volume : Measure (E 2)).prod volume)
  set Fs : ℝ≥0∞ := ENNReal.ofReal (Cs * (2 : ℝ) ^ (-(i : ℝ) * 3.492))
  have hFs_bound : ∀ (A : Mat 3 2) (q : Ix), σ A (cube i q) ≤ Fs := by
    intro A q
    have h := frost_cube_le (hD.test.frost A) i q
    simpa [Fs, Cs] using h
  have hstep_three : ENNReal.ofReal (c₃ * lam ^ 2 * (P_r / 2)) ≤
      ∑' q : Ix, ∫⁻ A : Mat 3 2,
        Fs * vol₃ {t : E 2 × E 2 × E 2 |
          t.1 ∈ S q A ∧ t.2.1 ∈ S q A ∧ t.2.2 ∈ S q A ∧ Δ ≤ |tri t.1 t.2.1 t.2.2|} := by
    have hmul : ENNReal.ofReal (c₃ * lam ^ 2) * ENNReal.ofReal (P_r / 2) ≤
        ENNReal.ofReal (c₃ * lam ^ 2) * ∑' q : Ix, ∫⁻ A : Mat 3 2,
          if ENNReal.ofReal lam ≤ volume (S q A) then σ A (cube i q) * volume (S q A) else 0 :=
      mul_le_mul' le_rfl hsplit
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.tsum_mul_left] at hmul
    refine hmul.trans (ENNReal.tsum_le_tsum fun q ↦ ?_)
    have hmeas_ite : Measurable fun A : Mat 3 2 ↦
        if ENNReal.ofReal lam ≤ volume (S q A) then σ A (cube i q) * volume (S q A) else 0 :=
      Measurable.ite (measurableSet_Ici.preimage (hS_vol_meas q))
        ((σ.measurable_coe (measurableSet_cube i q)).mul (hS_vol_meas q)) measurable_const
    rw [← lintegral_const_mul _ hmeas_ite]
    refine lintegral_mono fun A ↦ ?_
    by_cases hbig : ENNReal.ofReal lam ≤ volume (S q A)
    · simp only [hbig, ↓reduceIte]
      have hSA_lt : volume (S q A) < ⊤ := lt_of_le_of_lt (measure_mono (hS_sub q A)) hW₂_lt
      have hlam_le : lam ≤ volume.real (S q A) := by
        rw [← ENNReal.ofReal_toReal hSA_lt.ne] at hbig
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hbig
      have hcube_pow : ENNReal.ofReal (c₃ * lam ^ 2) * volume (S q A) ≤
          ENNReal.ofReal (c₃ * (volume.real (S q A)) ^ 3) := by
        rw [← ENNReal.ofReal_toReal hSA_lt.ne, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        change c₃ * lam ^ 2 * volume.real (S q A) ≤ c₃ * (volume.real (S q A)) ^ 3
        have hp_nonneg : 0 ≤ volume.real (S q A) := ENNReal.toReal_nonneg
        have hsq : lam ^ 2 ≤ (volume.real (S q A)) ^ 2 := by nlinarith
        have h1 : c₃ * lam ^ 2 * volume.real (S q A) ≤
            c₃ * (volume.real (S q A)) ^ 2 * volume.real (S q A) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc₃.le) hp_nonneg
        linarith [show c₃ * (volume.real (S q A)) ^ 2 * volume.real (S q A) =
          c₃ * (volume.real (S q A)) ^ 3 by ring]
      have hΔ_le : Δ ≤ c₃ * (volume.real (S q A)) ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hlam_pos.le hlam_le (by norm_num)) hc₃.le
      have htp : ENNReal.ofReal (c₃ * (volume.real (S q A)) ^ 3) ≤
          vol₃ {t : E 2 × E 2 × E 2 |
            t.1 ∈ S q A ∧ t.2.1 ∈ S q A ∧ t.2.2 ∈ S q A ∧ Δ ≤ |tri t.1 t.2.1 t.2.2|} := by
        refine (hthree (S q A) (hS_meas q A) (hS_sub q A)).trans (measure_mono ?_)
        rintro t ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, hΔ_le.trans h4⟩
      calc ENNReal.ofReal (c₃ * lam ^ 2) * (σ A (cube i q) * volume (S q A))
          = σ A (cube i q) * (ENNReal.ofReal (c₃ * lam ^ 2) * volume (S q A)) := by ring
        _ ≤ Fs * vol₃ {t : E 2 × E 2 × E 2 |
              t.1 ∈ S q A ∧ t.2.1 ∈ S q A ∧ t.2.2 ∈ S q A ∧ Δ ≤ |tri t.1 t.2.1 t.2.2|} :=
            mul_le_mul' (hFs_bound A q) (hcube_pow.trans htp)
    · simp [hbig]
  have hq_bound : ∀ q : Ix,
      ∫⁻ A : Mat 3 2,
          vol₃ {t : E 2 × E 2 × E 2 |
            t.1 ∈ S q A ∧ t.2.1 ∈ S q A ∧ t.2.2 ∈ S q A ∧ Δ ≤ |tri t.1 t.2.1 t.2.2|} ≤
        W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * (Zₑ⁻¹ * avg σ (cube i q)) ^ 3 := by
    intro q
    let P3 : Mat 3 2 → E 2 × E 2 × E 2 → Prop := fun A t ↦
      t.1 ∈ S q A ∧ t.2.1 ∈ S q A ∧ t.2.2 ∈ S q A ∧ Δ ≤ |tri t.1 t.2.1 t.2.2|
    have hP3_joint : MeasurableSet {p : Mat 3 2 × (E 2 × E 2 × E 2) | P3 p.1 p.2} := by
      have hm1 : MeasurableSet {p : Mat 3 2 × (E 2 × E 2 × E 2) | p.2.1 ∈ S q p.1} := by
        have hmap : Measurable fun p : Mat 3 2 × (E 2 × E 2 × E 2) ↦
            (p.2.1, slope p.1 p.2.1) :=
          (measurable_fst.comp measurable_snd).prodMk
            (continuous_slope.comp
              (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).measurable
        exact ((measurableSet_wbox 2).preimage (measurable_fst.comp measurable_snd)).inter
          ((hEv_meas q).preimage hmap)
      have hm2 : MeasurableSet {p : Mat 3 2 × (E 2 × E 2 × E 2) | p.2.2.1 ∈ S q p.1} := by
        have hmap : Measurable fun p : Mat 3 2 × (E 2 × E 2 × E 2) ↦
            (p.2.2.1, slope p.1 p.2.2.1) :=
          (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (continuous_slope.comp
              (continuous_fst.prodMk
                (continuous_fst.comp (continuous_snd.comp continuous_snd)))).measurable
        exact ((measurableSet_wbox 2).preimage
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
          ((hEv_meas q).preimage hmap)
      have hm3 : MeasurableSet {p : Mat 3 2 × (E 2 × E 2 × E 2) | p.2.2.2 ∈ S q p.1} := by
        have hmap : Measurable fun p : Mat 3 2 × (E 2 × E 2 × E 2) ↦
            (p.2.2.2, slope p.1 p.2.2.2) :=
          (measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
            (continuous_slope.comp
              (continuous_fst.prodMk
                (continuous_snd.comp (continuous_snd.comp continuous_snd)))).measurable
        exact ((measurableSet_wbox 2).preimage
          (measurable_snd.comp (measurable_snd.comp measurable_snd))).inter
          ((hEv_meas q).preimage hmap)
      have hm4 : MeasurableSet {p : Mat 3 2 × (E 2 × E 2 × E 2) |
          Δ ≤ |tri p.2.1 p.2.2.1 p.2.2.2|} :=
        measurableSet_Ici.preimage (continuous_tri.comp continuous_snd).abs.measurable
      exact hm1.inter (hm2.inter (hm3.inter hm4))
    have hA_eq : ∀ A : Mat 3 2,
        vol₃ {t | P3 A t} = ∫⁻ t, (if P3 A t then (1 : ℝ≥0∞) else 0) ∂vol₃ := by
      intro A
      exact (lintegral_ite_one vol₃ (hP3_joint.preimage (measurable_const.prodMk measurable_id))).symm
    change ∫⁻ A : Mat 3 2, vol₃ {t | P3 A t} ≤ _
    simp_rw [hA_eq]
    have hite_meas : Measurable fun p : Mat 3 2 × (E 2 × E 2 × E 2) ↦
        if P3 p.1 p.2 then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite hP3_joint measurable_const measurable_const
    rw [lintegral_lintegral_swap hite_meas.aemeasurable]
    have ht_le : ∀ t : E 2 × E 2 × E 2,
        ∫⁻ A : Mat 3 2, (if P3 A t then (1 : ℝ≥0∞) else 0) ≤
          if t.1 ∈ wbox 2 ∧ t.2.1 ∈ wbox 2 ∧ t.2.2 ∈ wbox 2 then
            ENNReal.ofReal (Δ⁻¹ ^ 2) * (Zₑ⁻¹ * avg σ (cube i q)) ^ 3
          else 0 := by
      intro t
      by_cases hbox : t.1 ∈ wbox 2 ∧ t.2.1 ∈ wbox 2 ∧ t.2.2 ∈ wbox 2
      · simp only [hbox, ↓reduceIte]
        by_cases htri_ge : Δ ≤ |tri t.1 t.2.1 t.2.2|
        · have htri_ne : tri t.1 t.2.1 t.2.2 ≠ 0 := abs_pos.mp (lt_of_lt_of_le hΔ_pos htri_ge)
          let g : E 2 → E 2 → ℝ≥0∞ := fun w v ↦
            if Zₑ < lineFib.fib σ (w, v) (cube i q) then (1 : ℝ≥0∞) else 0
          have hg_meas : ∀ w : E 2, Measurable (g w) := fun w ↦
            Measurable.ite ((hEv_meas q).preimage (measurable_const.prodMk measurable_id))
              measurable_const measurable_const
          have hrew : ∀ A : Mat 3 2,
              (if P3 A t then (1 : ℝ≥0∞) else 0) =
                g t.1 (slope A t.1) * g t.2.1 (slope A t.2.1) * g t.2.2 (slope A t.2.2) := by
            intro A
            simp only [P3, S, g, mem_setOf_eq, hbox.1, hbox.2.1, hbox.2.2, htri_ge, true_and,
              and_true]
            split_ifs <;> simp_all
          simp_rw [hrew]
          have hf_meas : Measurable fun p : E 2 × E 2 × E 2 ↦
              g t.1 p.1 * g t.2.1 p.2.1 * g t.2.2 p.2.2 :=
            (((hg_meas t.1).comp measurable_fst).mul
              ((hg_meas t.2.1).comp (measurable_fst.comp measurable_snd))).mul
              ((hg_meas t.2.2).comp (measurable_snd.comp measurable_snd))
          rw [lintegral_three t.1 t.2.1 t.2.2 htri_ne
            (fun v₁ v₂ v₃ ↦ g t.1 v₁ * g t.2.1 v₂ * g t.2.2 v₃) hf_meas]
          have hfac3 : (∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2, ∫⁻ v₃ : E 2,
              g t.1 v₁ * g t.2.1 v₂ * g t.2.2 v₃) =
              (∫⁻ v₁ : E 2, g t.1 v₁) * (∫⁻ v₂ : E 2, g t.2.1 v₂) *
                (∫⁻ v₃ : E 2, g t.2.2 v₃) := by
            simp_rw [lintegral_const_mul _ (hg_meas t.2.2)]
            have h2 : ∀ v₁ : E 2,
                ∫⁻ v₂ : E 2, g t.1 v₁ * g t.2.1 v₂ * ∫⁻ v₃ : E 2, g t.2.2 v₃ =
                  g t.1 v₁ * ((∫⁻ v₂ : E 2, g t.2.1 v₂) * ∫⁻ v₃ : E 2, g t.2.2 v₃) := by
              intro v₁
              simp_rw [mul_assoc]
              rw [lintegral_const_mul _ ((hg_meas t.2.1).mul_const _),
                lintegral_mul_const _ (hg_meas t.2.1)]
            simp_rw [h2]
            rw [lintegral_mul_const _ (hg_meas t.1), mul_assoc]
          rw [hfac3]
          have hmarkov : ∀ w : E 2, ∫⁻ v : E 2, g w v ≤ Zₑ⁻¹ * avg σ (cube i q) := by
            intro w
            calc ∫⁻ v : E 2, g w v
                ≤ Zₑ⁻¹ * ∫⁻ v : E 2, lineFib.fib σ (w, v) (cube i q) :=
                  lintegral_gt_le volume
                    ((measurable_lineFib_fib_cube σ i q).comp (measurable_const.prodMk measurable_id))
                    hZₑ_ne0 hZₑ_net
              _ = Zₑ⁻¹ * avg σ (cube i q) := by rw [lintegral_lineFib_fib_cube hD.test.chart]
          have htri_inv : ENNReal.ofReal (|tri t.1 t.2.1 t.2.2|⁻¹ ^ 2) ≤
              ENNReal.ofReal (Δ⁻¹ ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (inv_anti₀ hΔ_pos htri_ge) 2
          calc ENNReal.ofReal (|tri t.1 t.2.1 t.2.2|⁻¹ ^ 2) *
                  ((∫⁻ v₁, g t.1 v₁) * (∫⁻ v₂, g t.2.1 v₂) * (∫⁻ v₃, g t.2.2 v₃))
              ≤ ENNReal.ofReal (Δ⁻¹ ^ 2) *
                  ((Zₑ⁻¹ * avg σ (cube i q)) * (Zₑ⁻¹ * avg σ (cube i q)) *
                    (Zₑ⁻¹ * avg σ (cube i q))) :=
                mul_le_mul' htri_inv
                  (mul_le_mul' (mul_le_mul' (hmarkov t.1) (hmarkov t.2.1)) (hmarkov t.2.2))
            _ = ENNReal.ofReal (Δ⁻¹ ^ 2) * (Zₑ⁻¹ * avg σ (cube i q)) ^ 3 := by ring
        · have hzero : ∀ A : Mat 3 2, (if P3 A t then (1 : ℝ≥0∞) else 0) = 0 := by
            intro A
            simp [P3, htri_ge]
          simp [hzero]
      · simp only [hbox, ↓reduceIte]
        have hzero : ∀ A : Mat 3 2, (if P3 A t then (1 : ℝ≥0∞) else 0) = 0 := by
          intro A
          have hn : ¬ P3 A t := fun h ↦ hbox ⟨h.1.1, h.2.1.1, h.2.2.1.1⟩
          simp [hn]
        simp [hzero]
    calc ∫⁻ t, (∫⁻ A : Mat 3 2, if P3 A t then (1 : ℝ≥0∞) else 0) ∂vol₃
        ≤ ∫⁻ t, (if t.1 ∈ wbox 2 ∧ t.2.1 ∈ wbox 2 ∧ t.2.2 ∈ wbox 2 then
            ENNReal.ofReal (Δ⁻¹ ^ 2) * (Zₑ⁻¹ * avg σ (cube i q)) ^ 3 else 0) ∂vol₃ :=
          lintegral_mono ht_le
      _ = (ENNReal.ofReal (Δ⁻¹ ^ 2) * (Zₑ⁻¹ * avg σ (cube i q)) ^ 3) *
            vol₃ (wbox 2 ×ˢ (wbox 2 ×ˢ wbox 2)) := by
          have hEq : (fun t : E 2 × E 2 × E 2 ↦
              if t.1 ∈ wbox 2 ∧ t.2.1 ∈ wbox 2 ∧ t.2.2 ∈ wbox 2 then
                ENNReal.ofReal (Δ⁻¹ ^ 2) * (Zₑ⁻¹ * avg σ (cube i q)) ^ 3
              else 0) =
              (wbox 2 ×ˢ (wbox 2 ×ˢ wbox 2)).indicator
                (fun _ ↦ ENNReal.ofReal (Δ⁻¹ ^ 2) * (Zₑ⁻¹ * avg σ (cube i q)) ^ 3) := by
            funext t
            by_cases ht : t.1 ∈ wbox 2 ∧ t.2.1 ∈ wbox 2 ∧ t.2.2 ∈ wbox 2
            · simp [ht]
            · simp [ht]
          rw [hEq, lintegral_indicator_const
            ((measurableSet_wbox 2).prod ((measurableSet_wbox 2).prod (measurableSet_wbox 2)))]
      _ = W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * (Zₑ⁻¹ * avg σ (cube i q)) ^ 3 := by
          simp only [vol₃, Measure.prod_prod]
          change (ENNReal.ofReal (Δ⁻¹ ^ 2) * (Zₑ⁻¹ * avg σ (cube i q)) ^ 3) *
            (W₂ * (W₂ * W₂)) = _
          ring
  set Fd : ℝ≥0∞ := ENNReal.ofReal (Cd * (2 : ℝ) ^ (-(i : ℝ) * d))
  have hFd_bound : ∀ q : Ix, avg σ (cube i q) ≤ Fd := fun q ↦ frost_cube_le hD.source i q
  have hmain_enn : ENNReal.ofReal (c₃ * lam ^ 2 * (P_r / 2)) ≤
      Fs * W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * Zₑ⁻¹ ^ 3 * Fd ^ 2 * T := by
    refine hstep_three.trans ?_
    have hpull_Fs : ∀ q : Ix,
        ∫⁻ A : Mat 3 2,
            Fs * vol₃ {t : E 2 × E 2 × E 2 |
              t.1 ∈ S q A ∧ t.2.1 ∈ S q A ∧ t.2.2 ∈ S q A ∧ Δ ≤ |tri t.1 t.2.1 t.2.2|} ≤
          Fs * (W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * (Zₑ⁻¹ * avg σ (cube i q)) ^ 3) := by
      intro q
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (hq_bound q)
    calc ∑' q : Ix, ∫⁻ A : Mat 3 2,
            Fs * vol₃ {t : E 2 × E 2 × E 2 |
              t.1 ∈ S q A ∧ t.2.1 ∈ S q A ∧ t.2.2 ∈ S q A ∧ Δ ≤ |tri t.1 t.2.1 t.2.2|}
        ≤ ∑' q : Ix, Fs * (W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) *
            (Zₑ⁻¹ * avg σ (cube i q)) ^ 3) := ENNReal.tsum_le_tsum hpull_Fs
      _ = ∑' q : Ix, (Fs * W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * Zₑ⁻¹ ^ 3) *
            (avg σ (cube i q)) ^ 3 := by
          congr 1; funext q; ring
      _ ≤ ∑' q : Ix, (Fs * W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * Zₑ⁻¹ ^ 3 * Fd ^ 2) *
            avg σ (cube i q) := by
          refine ENNReal.tsum_le_tsum fun q ↦ ?_
          have hq3 : (avg σ (cube i q)) ^ 3 ≤ Fd ^ 2 * avg σ (cube i q) := by
            calc (avg σ (cube i q)) ^ 3 = (avg σ (cube i q)) ^ 2 * avg σ (cube i q) := by ring
              _ ≤ Fd ^ 2 * avg σ (cube i q) :=
                mul_le_mul' (pow_le_pow_left' (hFd_bound q) 2) le_rfl
          calc (Fs * W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * Zₑ⁻¹ ^ 3) * (avg σ (cube i q)) ^ 3
              ≤ (Fs * W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * Zₑ⁻¹ ^ 3) *
                  (Fd ^ 2 * avg σ (cube i q)) := mul_le_mul' le_rfl hq3
            _ = (Fs * W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * Zₑ⁻¹ ^ 3 * Fd ^ 2) *
                  avg σ (cube i q) := by ring
      _ = Fs * W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * Zₑ⁻¹ ^ 3 * Fd ^ 2 * T := by
          rw [ENNReal.tsum_mul_left, tsum_cube]
  have hmain_real : c₃ * lam ^ 2 * (P_r / 2) ≤
      (Cs * (2 : ℝ) ^ (-(i : ℝ) * 3.492)) * W₂_r ^ 3 * (Δ⁻¹ ^ 2) *
        (Z⁻¹) ^ 3 * (Cd * (2 : ℝ) ^ (-(i : ℝ) * d)) ^ 2 * T_r := by
    have hrhs : Fs * W₂ ^ 3 * ENNReal.ofReal (Δ⁻¹ ^ 2) * Zₑ⁻¹ ^ 3 * Fd ^ 2 * T =
        ENNReal.ofReal ((Cs * (2 : ℝ) ^ (-(i : ℝ) * 3.492)) * W₂_r ^ 3 * (Δ⁻¹ ^ 2) *
          (Z⁻¹) ^ 3 * (Cd * (2 : ℝ) ^ (-(i : ℝ) * d)) ^ 2 * T_r) := by
      simp only [Fs, Fd, Zₑ]
      rw [← ENNReal.ofReal_toReal hW₂_lt.ne, ← ENNReal.ofReal_toReal hT_lt.ne,
        ofReal_inv_eq hZ_pos, ← ENNReal.ofReal_pow hW₂_r_nonneg,
        ← ENNReal.ofReal_pow (inv_nonneg.mpr hZ_pos.le),
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ Cd * (2 : ℝ) ^ (-(i : ℝ) * d)),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    rw [hrhs] at hmain_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain_enn
  have hlam3 : Δ⁻¹ ^ 2 = c₃⁻¹ ^ 2 * lam⁻¹ ^ 3 := by
    change (c₃ * lam ^ (3 / 2 : ℝ))⁻¹ ^ 2 = c₃⁻¹ ^ 2 * lam⁻¹ ^ 3
    rw [mul_inv, mul_pow]
    congr 1
    rw [inv_pow, inv_pow]
    congr 1
    rw [← Real.rpow_natCast (lam ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hlam_pos.le,
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow2 : (2 : ℝ) ^ (-(i : ℝ) * 3.492) * (Z⁻¹) ^ 3 * ((2 : ℝ) ^ (-(i : ℝ) * d)) ^ 2 =
      (2 : ℝ) ^ (-(i : ℝ) * (3 * ε)) := by
    change (2 : ℝ) ^ (-(i : ℝ) * 3.492) * (((2 : ℝ) ^ (-(i : ℝ) * c))⁻¹) ^ 3 *
      ((2 : ℝ) ^ (-(i : ℝ) * d)) ^ 2 = _
    rw [two_rpow_inv, two_rpow_pow_nat, two_rpow_pow_nat,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    simp only [ε]
    push_cast
    ring
  have hP6 : P_r ^ 6 ≤ K₁ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε)) := by
    have hfac_pos : 0 < 8 * T_r ^ 2 * P_r ^ 3 / c₃ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmain_real hfac_pos.le
    have hlhs_eq : (8 * T_r ^ 2 * P_r ^ 3 / c₃) * (c₃ * lam ^ 2 * (P_r / 2)) = P_r ^ 6 := by
      simp only [lam]
      field_simp
      ring
    have hrhs_eq : (8 * T_r ^ 2 * P_r ^ 3 / c₃) *
        ((Cs * (2 : ℝ) ^ (-(i : ℝ) * 3.492)) * W₂_r ^ 3 * (Δ⁻¹ ^ 2) *
          (Z⁻¹) ^ 3 * (Cd * (2 : ℝ) ^ (-(i : ℝ) * d)) ^ 2 * T_r) =
        K₁ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε)) := by
      rw [hlam3, ← hpow2]
      simp only [K₁, lam]
      field_simp
      ring
    rw [hlhs_eq, hrhs_eq] at hmul
    exact hmul
  have hP6' : P_r ^ 6 ≤ (C₀ * (2 : ℝ) ^ (-(i : ℝ) * (ε / 2))) ^ 6 := by
    calc P_r ^ 6 ≤ K₁ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε)) := hP6
      _ ≤ K₁' * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε)) :=
          mul_le_mul_of_nonneg_right (le_max_left K₁ 1) (by positivity)
      _ = (C₀ * (2 : ℝ) ^ (-(i : ℝ) * (ε / 2))) ^ 6 := by
          simp only [C₀]
          rw [mul_pow, ← Real.rpow_natCast (K₁' ^ (1 / 6 : ℝ)) 6,
            ← Real.rpow_mul hK₁'_pos.le,
            show (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
            two_rpow_pow_nat]
          congr 2
          push_cast
          ring
  have hP_r_le : P_r ≤ C₀ * (2 : ℝ) ^ (-(i : ℝ) * (ε / 2)) :=
    le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) (by positivity) hP6'
  rw [← ENNReal.ofReal_toReal hP'_lt.ne]
  exact ENNReal.ofReal_le_ofReal hP_r_le

/-! ### Proof of `plane_start` -/

private lemma indicator_eq_mul3 {P0 P1 P2 Q1 Q2 Q3 : Prop}
    [Decidable P0] [Decidable P1] [Decidable P2]
    (hQ1 : Q1) (hQ2 : Q2) (hQ3 : Q3)
    {α : Type*} {s : Set α} {a : α}
    (hmem : a ∈ s ↔ P0 ∧ (Q1 ∧ P1) ∧ (Q2 ∧ P2) ∧ Q3) :
    s.indicator (fun _ ↦ (1 : ℝ≥0∞)) a =
      (if P0 then 1 else 0) * (if P1 then 1 else 0) * (if P2 then 1 else 0) := by
  by_cases h0 : P0 <;> by_cases h1 : P1 <;> by_cases h2 : P2 <;>
    simp [Set.indicator_apply, hmem, hQ1, hQ2, hQ3, h0, h1, h2]

private lemma plane_start_v_inner {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (i : ℕ) (Q : Ix) (w v : E 2) (q₁ q₂ : E 1) (Zₑ Z₁ₑ : ℝ≥0∞)
    (hZₑ_ne0 : Zₑ ≠ 0) (hZₑ_net : Zₑ ≠ ∞) :
    ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2,
        (if lineFib.fib σ (w, v) (cube i Q) ≤ Z₁ₑ then (1 : ℝ≥0∞) else 0) *
        (if Zₑ < flagFib.fib σ ((w, v), (q₁, v₁)) (cube i Q) then (1 : ℝ≥0∞) else 0) *
        (if Zₑ < flagFib.fib σ ((w, v), (q₂, v₂)) (cube i Q) then (1 : ℝ≥0∞) else 0) ≤
      (Zₑ⁻¹ ^ 2 * Z₁ₑ) * lineFib.fib σ (w, v) (cube i Q) := by
  have hEvFlag : MeasurableSet
      {θ : (E 2 × E 2) × (E 1 × E 2) | Zₑ < flagFib.fib σ θ (cube i Q)} :=
    measurableSet_Ioi.preimage (measurable_flagFib_fib_cube σ i Q)
  have hmap1v : Measurable fun v₁ : E 2 ↦ ((w, v), (q₁, v₁)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hmap2v : Measurable fun v₂ : E 2 ↦ ((w, v), (q₂, v₂)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  let g1 : E 2 → ℝ≥0∞ := fun v₁ ↦
    if Zₑ < flagFib.fib σ ((w, v), (q₁, v₁)) (cube i Q) then (1 : ℝ≥0∞) else 0
  let g2 : E 2 → ℝ≥0∞ := fun v₂ ↦
    if Zₑ < flagFib.fib σ ((w, v), (q₂, v₂)) (cube i Q) then (1 : ℝ≥0∞) else 0
  have hg1 : Measurable g1 :=
    Measurable.ite (hEvFlag.preimage hmap1v) measurable_const measurable_const
  have hg2 : Measurable g2 :=
    Measurable.ite (hEvFlag.preimage hmap2v) measurable_const measurable_const
  have hm1 : ∫⁻ v₁ : E 2, g1 v₁ ≤ Zₑ⁻¹ * lineFib.fib σ (w, v) (cube i Q) := by
    calc ∫⁻ v₁ : E 2, g1 v₁
        ≤ Zₑ⁻¹ * ∫⁻ v₁ : E 2, flagFib.fib σ ((w, v), (q₁, v₁)) (cube i Q) :=
          lintegral_gt_le volume ((measurable_flagFib_fib_cube σ i Q).comp hmap1v) hZₑ_ne0 hZₑ_net
      _ = Zₑ⁻¹ * lineFib.fib σ (w, v) (cube i Q) := by rw [lintegral_flagFib_fib_cube]
  have hm2 : ∫⁻ v₂ : E 2, g2 v₂ ≤ Zₑ⁻¹ * lineFib.fib σ (w, v) (cube i Q) := by
    calc ∫⁻ v₂ : E 2, g2 v₂
        ≤ Zₑ⁻¹ * ∫⁻ v₂ : E 2, flagFib.fib σ ((w, v), (q₂, v₂)) (cube i Q) :=
          lintegral_gt_le volume ((measurable_flagFib_fib_cube σ i Q).comp hmap2v) hZₑ_ne0 hZₑ_net
      _ = Zₑ⁻¹ * lineFib.fib σ (w, v) (cube i Q) := by rw [lintegral_flagFib_fib_cube]
  set a0 : ℝ≥0∞ := if lineFib.fib σ (w, v) (cube i Q) ≤ Z₁ₑ then (1 : ℝ≥0∞) else 0
  change ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2, a0 * g1 v₁ * g2 v₂ ≤ _
  have h1 : ∀ v₁ : E 2, ∫⁻ v₂ : E 2, a0 * g1 v₁ * g2 v₂ = a0 * (g1 v₁ * ∫⁻ v₂ : E 2, g2 v₂) := by
    intro v₁
    rw [lintegral_const_mul _ hg2, mul_assoc]
  rw [lintegral_congr h1, lintegral_const_mul _ (hg1.mul_const _), lintegral_mul_const _ hg1]
  by_cases hMv : lineFib.fib σ (w, v) (cube i Q) ≤ Z₁ₑ
  · have ha0 : a0 = 1 := if_pos hMv
    rw [ha0, one_mul]
    calc (∫⁻ v₁, g1 v₁) * (∫⁻ v₂, g2 v₂)
        ≤ (Zₑ⁻¹ * lineFib.fib σ (w, v) (cube i Q)) *
            (Zₑ⁻¹ * lineFib.fib σ (w, v) (cube i Q)) := mul_le_mul' hm1 hm2
      _ = Zₑ⁻¹ ^ 2 * lineFib.fib σ (w, v) (cube i Q) *
            lineFib.fib σ (w, v) (cube i Q) := by ring
      _ ≤ Zₑ⁻¹ ^ 2 * Z₁ₑ * lineFib.fib σ (w, v) (cube i Q) :=
          mul_le_mul' (mul_le_mul' le_rfl hMv) le_rfl
  · have ha0 : a0 = 0 := if_neg hMv
    rw [ha0, zero_mul]
    exact zero_le

private lemma plane_start_t_bound {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (hchart : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (i : ℕ) (Q : Ix) (w : E 2) (Zₑ Z₁ₑ : ℝ≥0∞) (hZₑ_ne0 : Zₑ ≠ 0) (hZₑ_net : Zₑ ≠ ∞)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (t : E 1 × E 1) :
    ∫⁻ A : Mat 3 2,
        {p : Mat 3 2 × (E 1 × E 1) |
          lineFib.fib σ (w, slope p.1 w) (cube i Q) ≤ Z₁ₑ ∧
          (p.2.1 ∈ wbox 1 ∧
            Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.1, slope (tailC p.1) p.2.1)) (cube i Q)) ∧
          (p.2.2 ∈ wbox 1 ∧
            Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.2, slope (tailC p.1) p.2.2)) (cube i Q)) ∧
          δ₀ ≤ |p.2.1 0 - p.2.2 0|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, t) ≤
      (wbox 1 ×ˢ wbox 1).indicator
        (fun _ ↦ ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * avg σ (cube i Q)) t := by
  by_cases hbox : t.1 ∈ wbox 1 ∧ t.2 ∈ wbox 1
  · rw [Set.indicator_of_mem (show t ∈ wbox 1 ×ˢ wbox 1 from hbox)]
    by_cases hsep : δ₀ ≤ |t.1 0 - t.2 0|
    · have hne : t.1 0 ≠ t.2 0 :=
        sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le hδ₀_pos hsep))
      let f0 : E 2 → ℝ≥0∞ := fun v ↦
        if lineFib.fib σ (w, v) (cube i Q) ≤ Z₁ₑ then (1 : ℝ≥0∞) else 0
      let f1 : E 2 → E 2 → ℝ≥0∞ := fun v v₁ ↦
        if Zₑ < flagFib.fib σ ((w, v), (t.1, v₁)) (cube i Q) then (1 : ℝ≥0∞) else 0
      let f2 : E 2 → E 2 → ℝ≥0∞ := fun v v₂ ↦
        if Zₑ < flagFib.fib σ ((w, v), (t.2, v₂)) (cube i Q) then (1 : ℝ≥0∞) else 0
      have hEvLine : MeasurableSet {θ : E 2 × E 2 | lineFib.fib σ θ (cube i Q) ≤ Z₁ₑ} :=
        measurableSet_Iic.preimage (measurable_lineFib_fib_cube σ i Q)
      have hEvFlag : MeasurableSet
          {θ : (E 2 × E 2) × (E 1 × E 2) | Zₑ < flagFib.fib σ θ (cube i Q)} :=
        measurableSet_Ioi.preimage (measurable_flagFib_fib_cube σ i Q)
      have hmap0 : Measurable fun p : E 2 × E 2 × E 2 ↦ (w, p.1) :=
        measurable_const.prodMk measurable_fst
      have hmap1 : Measurable fun p : E 2 × E 2 × E 2 ↦ ((w, p.1), (t.1, p.2.1)) :=
        (measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk (measurable_fst.comp measurable_snd))
      have hmap2 : Measurable fun p : E 2 × E 2 × E 2 ↦ ((w, p.1), (t.2, p.2.2)) :=
        (measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk (measurable_snd.comp measurable_snd))
      have hf0_comp : Measurable fun p : E 2 × E 2 × E 2 ↦ f0 p.1 :=
        Measurable.ite (hEvLine.preimage hmap0) measurable_const measurable_const
      have hf1_comp : Measurable fun p : E 2 × E 2 × E 2 ↦ f1 p.1 p.2.1 :=
        Measurable.ite (hEvFlag.preimage hmap1) measurable_const measurable_const
      have hf2_comp : Measurable fun p : E 2 × E 2 × E 2 ↦ f2 p.1 p.2.2 :=
        Measurable.ite (hEvFlag.preimage hmap2) measurable_const measurable_const
      have hf_meas : Measurable fun p : E 2 × E 2 × E 2 ↦
          f0 p.1 * f1 p.1 p.2.1 * f2 p.1 p.2.2 :=
        (hf0_comp.mul hf1_comp).mul hf2_comp
      have hrew : ∀ A : Mat 3 2,
          {p : Mat 3 2 × (E 1 × E 1) |
            lineFib.fib σ (w, slope p.1 w) (cube i Q) ≤ Z₁ₑ ∧
            (p.2.1 ∈ wbox 1 ∧
              Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.1, slope (tailC p.1) p.2.1)) (cube i Q)) ∧
            (p.2.2 ∈ wbox 1 ∧
              Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.2, slope (tailC p.1) p.2.2)) (cube i Q)) ∧
            δ₀ ≤ |p.2.1 0 - p.2.2 0|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, t) =
          f0 (slope A w) * f1 (slope A w) (slope (tailC A) t.1) *
            f2 (slope A w) (slope (tailC A) t.2) := by
        intro A
        dsimp only [f0, f1, f2]
        exact indicator_eq_mul3 hbox.1 hbox.2 hsep Iff.rfl
      rw [lintegral_congr hrew,
        lintegral_flag w t.1 t.2 hne (fun v v₁ v₂ ↦ f0 v * f1 v v₁ * f2 v v₂) hf_meas]
      have hsep_inv : ENNReal.ofReal (|t.1 0 - t.2 0|⁻¹ ^ 2) ≤ ENNReal.ofReal (δ₀⁻¹ ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (inv_anti₀ hδ₀_pos hsep) 2
      have hm_v : Measurable fun v : E 2 ↦ lineFib.fib σ (w, v) (cube i Q) :=
        (measurable_lineFib_fib_cube σ i Q).comp (measurable_const.prodMk measurable_id)
      calc ENNReal.ofReal (|t.1 0 - t.2 0|⁻¹ ^ 2) *
              ∫⁻ v : E 2, ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2, f0 v * f1 v v₁ * f2 v v₂
          ≤ ENNReal.ofReal (δ₀⁻¹ ^ 2) *
              ∫⁻ v : E 2, (Zₑ⁻¹ ^ 2 * Z₁ₑ) * lineFib.fib σ (w, v) (cube i Q) :=
            mul_le_mul' hsep_inv (lintegral_mono fun v ↦
              plane_start_v_inner i Q w v t.1 t.2 Zₑ Z₁ₑ hZₑ_ne0 hZₑ_net)
        _ = ENNReal.ofReal (δ₀⁻¹ ^ 2) * ((Zₑ⁻¹ ^ 2 * Z₁ₑ) * avg σ (cube i Q)) := by
            rw [lintegral_const_mul _ hm_v, lintegral_lineFib_fib_cube hchart]
        _ = ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * avg σ (cube i Q) := by ring
    · have hzero : ∀ A : Mat 3 2,
          {p : Mat 3 2 × (E 1 × E 1) |
            lineFib.fib σ (w, slope p.1 w) (cube i Q) ≤ Z₁ₑ ∧
            (p.2.1 ∈ wbox 1 ∧
              Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.1, slope (tailC p.1) p.2.1)) (cube i Q)) ∧
            (p.2.2 ∈ wbox 1 ∧
              Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.2, slope (tailC p.1) p.2.2)) (cube i Q)) ∧
            δ₀ ≤ |p.2.1 0 - p.2.2 0|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, t) = 0 := by
        intro A
        classical
        rw [Set.indicator_apply, if_neg]
        rintro ⟨_, _, _, h4⟩
        exact hsep h4
      rw [lintegral_congr hzero, lintegral_zero]
      exact zero_le
  · have ht_not : t ∉ wbox 1 ×ˢ wbox 1 := hbox
    have hrhs : (wbox 1 ×ˢ wbox 1).indicator
        (fun _ ↦ ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * avg σ (cube i Q)) t = 0 := by
      classical
      rw [Set.indicator_apply, if_neg ht_not]
    rw [hrhs]
    have hzero : ∀ A : Mat 3 2,
        {p : Mat 3 2 × (E 1 × E 1) |
          lineFib.fib σ (w, slope p.1 w) (cube i Q) ≤ Z₁ₑ ∧
          (p.2.1 ∈ wbox 1 ∧
            Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.1, slope (tailC p.1) p.2.1)) (cube i Q)) ∧
          (p.2.2 ∈ wbox 1 ∧
            Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.2, slope (tailC p.1) p.2.2)) (cube i Q)) ∧
          δ₀ ≤ |p.2.1 0 - p.2.2 0|}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, t) = 0 := by
      intro A
      classical
      rw [Set.indicator_apply, if_neg]
      rintro ⟨_, ⟨h1, _⟩, ⟨h2, _⟩, _⟩
      exact hbox ⟨h1, h2⟩
    rw [lintegral_congr hzero, lintegral_zero]

private lemma plane_start_Qw_bound {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (hchart : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (i : ℕ) (Q : Ix) (w : E 2) (Zₑ Z₁ₑ : ℝ≥0∞) (hZₑ_ne0 : Zₑ ≠ 0) (hZₑ_net : Zₑ ≠ ∞)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) :
    ∫⁻ A : Mat 3 2,
        (if lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ then
          ((volume : Measure (E 1)).prod volume)
            {t : E 1 × E 1 |
              (t.1 ∈ wbox 1 ∧
                Zₑ < flagFib.fib σ ((w, slope A w), (t.1, slope (tailC A) t.1)) (cube i Q)) ∧
              (t.2 ∈ wbox 1 ∧
                Zₑ < flagFib.fib σ ((w, slope A w), (t.2, slope (tailC A) t.2)) (cube i Q)) ∧
              δ₀ ≤ |t.1 0 - t.2 0|}
        else 0) ≤
      ((volume : Measure (E 1)) (wbox 1)) ^ 2 * ENNReal.ofReal (δ₀⁻¹ ^ 2) *
        Zₑ⁻¹ ^ 2 * Z₁ₑ * avg σ (cube i Q) := by
  set vol₂ : Measure (E 1 × E 1) := (volume : Measure (E 1)).prod volume
  let E2 : Set (Mat 3 2 × (E 1 × E 1)) :=
    {p | lineFib.fib σ (w, slope p.1 w) (cube i Q) ≤ Z₁ₑ ∧
      (p.2.1 ∈ wbox 1 ∧
        Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.1, slope (tailC p.1) p.2.1)) (cube i Q)) ∧
      (p.2.2 ∈ wbox 1 ∧
        Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.2, slope (tailC p.1) p.2.2)) (cube i Q)) ∧
      δ₀ ≤ |p.2.1 0 - p.2.2 0|}
  have hE2_meas : MeasurableSet E2 := by
    have hm0 : MeasurableSet {p : Mat 3 2 × (E 1 × E 1) |
        lineFib.fib σ (w, slope p.1 w) (cube i Q) ≤ Z₁ₑ} := by
      have hmap : Measurable fun p : Mat 3 2 × (E 1 × E 1) ↦ (w, slope p.1 w) :=
        measurable_const.prodMk
          (continuous_slope.comp (continuous_fst.prodMk continuous_const)).measurable
      exact (measurableSet_Iic.preimage (measurable_lineFib_fib_cube σ i Q)).preimage hmap
    have hm1 : MeasurableSet {p : Mat 3 2 × (E 1 × E 1) |
        p.2.1 ∈ wbox 1 ∧
          Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.1, slope (tailC p.1) p.2.1)) (cube i Q)} := by
      have hmap : Measurable fun p : Mat 3 2 × (E 1 × E 1) ↦
          ((w, slope p.1 w), (p.2.1, slope (tailC p.1) p.2.1)) :=
        (measurable_const.prodMk
          (continuous_slope.comp (continuous_fst.prodMk continuous_const)).measurable).prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            (continuous_slope.comp
              ((continuous_tailC.comp continuous_fst).prodMk
                (continuous_fst.comp continuous_snd))).measurable)
      exact ((measurableSet_wbox 1).preimage (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_Ioi.preimage (measurable_flagFib_fib_cube σ i Q)).preimage hmap)
    have hm2 : MeasurableSet {p : Mat 3 2 × (E 1 × E 1) |
        p.2.2 ∈ wbox 1 ∧
          Zₑ < flagFib.fib σ ((w, slope p.1 w), (p.2.2, slope (tailC p.1) p.2.2)) (cube i Q)} := by
      have hmap : Measurable fun p : Mat 3 2 × (E 1 × E 1) ↦
          ((w, slope p.1 w), (p.2.2, slope (tailC p.1) p.2.2)) :=
        (measurable_const.prodMk
          (continuous_slope.comp (continuous_fst.prodMk continuous_const)).measurable).prodMk
          ((measurable_snd.comp measurable_snd).prodMk
            (continuous_slope.comp
              ((continuous_tailC.comp continuous_fst).prodMk
                (continuous_snd.comp continuous_snd))).measurable)
      exact ((measurableSet_wbox 1).preimage (measurable_snd.comp measurable_snd)).inter
        ((measurableSet_Ioi.preimage (measurable_flagFib_fib_cube σ i Q)).preimage hmap)
    have hm3 : MeasurableSet {p : Mat 3 2 × (E 1 × E 1) | δ₀ ≤ |p.2.1 0 - p.2.2 0|} := by
      have h1 : Continuous fun p : Mat 3 2 × (E 1 × E 1) ↦ (p.2.1 0 : ℝ) :=
        (continuous_eval_E 0).comp (continuous_fst.comp continuous_snd)
      have h2 : Continuous fun p : Mat 3 2 × (E 1 × E 1) ↦ (p.2.2 0 : ℝ) :=
        (continuous_eval_E 0).comp (continuous_snd.comp continuous_snd)
      exact measurableSet_Ici.preimage (h1.sub h2).abs.measurable
    exact hm0.inter (hm1.inter (hm2.inter hm3))
  have hA_eq : ∀ A : Mat 3 2,
      (if lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ then
        vol₂ {t : E 1 × E 1 |
          (t.1 ∈ wbox 1 ∧
            Zₑ < flagFib.fib σ ((w, slope A w), (t.1, slope (tailC A) t.1)) (cube i Q)) ∧
          (t.2 ∈ wbox 1 ∧
            Zₑ < flagFib.fib σ ((w, slope A w), (t.2, slope (tailC A) t.2)) (cube i Q)) ∧
          δ₀ ≤ |t.1 0 - t.2 0|}
      else 0) =
      ∫⁻ t, E2.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, t) ∂vol₂ := by
    intro A
    have hslice_meas : MeasurableSet (Prod.mk A ⁻¹' E2) :=
      hE2_meas.preimage (measurable_const.prodMk measurable_id)
    have hind : (fun t : E 1 × E 1 ↦ E2.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, t)) =
        (Prod.mk A ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext t
      by_cases ht : (A, t) ∈ E2 <;> simp [Set.indicator_apply, ht]
    rw [hind, lintegral_indicator_const hslice_meas, one_mul]
    by_cases hM : lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ
    · simp only [hM, ↓reduceIte]
      congr 1
      ext t
      simp [E2, hM]
    · simp only [hM, ↓reduceIte]
      have hempty : Prod.mk A ⁻¹' E2 = ∅ := by
        ext t
        simp [E2, hM]
      rw [hempty, measure_empty]
  simp_rw [hA_eq]
  have hind_meas : Measurable fun p : Mat 3 2 × (E 1 × E 1) ↦
      E2.indicator (fun _ ↦ (1 : ℝ≥0∞)) p :=
    measurable_const.indicator hE2_meas
  rw [lintegral_lintegral_swap hind_meas.aemeasurable]
  calc ∫⁻ t, (∫⁻ A : Mat 3 2, E2.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, t)) ∂vol₂
      ≤ ∫⁻ t, (wbox 1 ×ˢ wbox 1).indicator
          (fun _ ↦ ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * avg σ (cube i Q)) t ∂vol₂ :=
        lintegral_mono fun t ↦
          plane_start_t_bound hchart i Q w Zₑ Z₁ₑ hZₑ_ne0 hZₑ_net hδ₀_pos t
    _ = (ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * avg σ (cube i Q)) *
          vol₂ (wbox 1 ×ˢ wbox 1) :=
        lintegral_indicator_const ((measurableSet_wbox 1).prod (measurableSet_wbox 1)) _
    _ = ((volume : Measure (E 1)) (wbox 1)) ^ 2 * ENNReal.ofReal (δ₀⁻¹ ^ 2) *
          Zₑ⁻¹ ^ 2 * Z₁ₑ * avg σ (cube i Q) := by
        simp only [vol₂, Measure.prod_prod]
        ring

private lemma plane_start_good (hD : FiveData K σ d b C) {c : ℝ} (hc : c < (d + 2 * 3.492) / 3) :
    let ε := (d + 2 * 3.492) / 3 - c
    let c₁ := (2 * d + 3.492) / 3 - ε / 2
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ i : ℕ,
      flagFib.prob σ (fun θ _ z ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * c)) < flagFib.fib σ θ (cube i (cell i z)) ∧
        lineFib.fib σ θ.1 (cube i (cell i z)) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * c₁))) ≤
        ENNReal.ofReal (C₂ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 8))) := by
  classical
  intro ε c₁
  have hε : 0 < ε := sub_pos.mpr hc
  obtain ⟨c₁D, hc₁D, h1D⟩ := oneD_pairs
  set T : ℝ≥0∞ := avg σ univ
  have hT_pos : 0 < T := avg_univ_pos hD.ne
  have hT_lt : T < ⊤ := avg_univ_lt_top hD.test.mass_le
  set T_r : ℝ := T.toReal
  have hT_r_pos : 0 < T_r := ENNReal.toReal_pos hT_pos.ne' hT_lt.ne
  set W₂ : ℝ≥0∞ := (volume : Measure (E 2)) (wbox 2)
  have hW₂_pos : 0 < W₂ := volume_wbox_pos 2
  have hW₂_lt : W₂ < ⊤ := volume_wbox_lt_top 2
  set W₂_r : ℝ := W₂.toReal
  have hW₂_r_pos : 0 < W₂_r := ENNReal.toReal_pos hW₂_pos.ne' hW₂_lt.ne
  set W₁ : ℝ≥0∞ := (volume : Measure (E 1)) (wbox 1)
  have hW₁_lt : W₁ < ⊤ := volume_wbox_lt_top 1
  set W₁_r : ℝ := W₁.toReal
  have hW₁_r_nonneg : 0 ≤ W₁_r := ENNReal.toReal_nonneg
  set Cs : ℝ := (2 : ℝ) ^ (3.492 : ℝ)
  have hCs_pos : 0 < Cs := by positivity
  set K₂ : ℝ := 32 * Cs * W₂_r ^ 4 * W₁_r ^ 2 * T_r ^ 4 / c₁D ^ 2
  have hK₂_nonneg : 0 ≤ K₂ := by positivity
  set K₂' : ℝ := max K₂ 1
  have hK₂'_pos : 0 < K₂' := lt_of_lt_of_le one_pos (le_max_right K₂ 1)
  set C₂ : ℝ := K₂' ^ (1 / 4 : ℝ)
  refine ⟨C₂, by positivity, fun i ↦ ?_⟩
  set Z : ℝ := (2 : ℝ) ^ (-(i : ℝ) * c)
  have hZ_pos : 0 < Z := by positivity
  set Zₑ : ℝ≥0∞ := ENNReal.ofReal Z
  have hZₑ_ne0 : Zₑ ≠ 0 := (ENNReal.ofReal_pos.mpr hZ_pos).ne'
  have hZₑ_net : Zₑ ≠ ∞ := ENNReal.ofReal_ne_top
  set Z₁ : ℝ := (2 : ℝ) ^ (-(i : ℝ) * c₁)
  have hZ₁_pos : 0 < Z₁ := by positivity
  set Z₁ₑ : ℝ≥0∞ := ENNReal.ofReal Z₁
  set P'' : ℝ≥0∞ := flagFib.prob σ fun θ _ z ↦
    Zₑ < flagFib.fib σ θ (cube i (cell i z)) ∧ lineFib.fib σ θ.1 (cube i (cell i z)) ≤ Z₁ₑ
  have hEv_meas : ∀ Q : Ix, MeasurableSet {θ : (E 2 × E 2) × (E 1 × E 2) |
      Zₑ < flagFib.fib σ θ (cube i Q) ∧ lineFib.fib σ θ.1 (cube i Q) ≤ Z₁ₑ} := fun Q ↦
    (measurableSet_Ioi.preimage (measurable_flagFib_fib_cube σ i Q)).inter
      (measurableSet_Iic.preimage ((measurable_lineFib_fib_cube σ i Q).comp measurable_fst))
  let R : Ix → E 2 → Mat 3 2 → Set (E 1) := fun Q w A ↦
    {q : E 1 | q ∈ wbox 1 ∧ Zₑ < flagFib.fib σ ((w, slope A w), (q, slope (tailC A) q)) (cube i Q)}
  have hP''_eq : P'' = ∑' Q : Ix, ∫⁻ w in wbox 2, ∫⁻ A : Mat 3 2,
      if lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ then
        σ A (cube i Q) * volume (R Q w A)
      else 0 := by
    dsimp only [P'']
    rw [flagFib_prob_cube_eq σ i (fun θ Q ↦
      Zₑ < flagFib.fib σ θ (cube i Q) ∧ lineFib.fib σ θ.1 (cube i Q) ≤ Z₁ₑ) hEv_meas]
    congr 1; funext Q; congr 1; funext w; congr 1; funext A
    by_cases hM : lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ
    · simp only [hM, and_true, ↓reduceIte, R]
    · simp [hM]
  have hP''_lt : P'' < ⊤ := by
    rw [hP''_eq]
    calc ∑' Q : Ix, ∫⁻ w in wbox 2, ∫⁻ A : Mat 3 2,
            (if lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ then
              σ A (cube i Q) * volume (R Q w A)
            else 0)
        ≤ ∑' Q : Ix, ∫⁻ _w in wbox 2, ∫⁻ A : Mat 3 2, σ A (cube i Q) * W₁ := by
          refine ENNReal.tsum_le_tsum fun Q ↦ lintegral_mono fun w ↦ lintegral_mono fun A ↦ ?_
          split_ifs
          · exact mul_le_mul' le_rfl (measure_mono fun q hq ↦ hq.1)
          · exact zero_le
      _ = ∑' Q : Ix, (avg σ (cube i Q) * W₁) * W₂ := by
          congr 1; funext Q
          rw [lintegral_const, Measure.restrict_apply_univ,
            lintegral_mul_const _ (σ.measurable_coe (measurableSet_cube i Q)),
            avg_apply_eq hD.test.chart (measurableSet_cube i Q)]
      _ = T * W₁ * W₂ := by
          simp_rw [ENNReal.tsum_mul_right]
          rw [tsum_cube]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hT_lt hW₁_lt) hW₂_lt
  set P_r : ℝ := P''.toReal
  have hP_r_nonneg : 0 ≤ P_r := ENNReal.toReal_nonneg
  by_cases hP0 : P_r = 0
  · have hP''_zero : P'' = 0 := by
      rw [← ENNReal.ofReal_toReal hP''_lt.ne]
      change ENNReal.ofReal P_r = 0
      rw [hP0, ENNReal.ofReal_zero]
    change P'' ≤ _
    rw [hP''_zero]
    exact zero_le
  have hP_r_pos : 0 < P_r := lt_of_le_of_ne hP_r_nonneg (Ne.symm hP0)
  set lam : ℝ := P_r / (2 * W₂_r * T_r)
  have hlam_pos : 0 < lam := by positivity
  set δ₀ : ℝ := c₁D * lam
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hR_sub : ∀ Q w A, R Q w A ⊆ wbox 1 := fun _ _ _ _ hq ↦ hq.1
  have hR_meas : ∀ Q w A, MeasurableSet (R Q w A) := by
    intro Q w A
    have hmap : Measurable fun q : E 1 ↦ ((w, slope A w), (q, slope (tailC A) q)) :=
      measurable_const.prodMk
        (measurable_id.prodMk
          (continuous_slope.comp (continuous_const.prodMk continuous_id)).measurable)
    exact (measurableSet_wbox 1).inter
      ((measurableSet_Ioi.preimage (measurable_flagFib_fib_cube σ i Q)).preimage hmap)
  have hsplit : ENNReal.ofReal (P_r / 2) ≤
      ∑' Q : Ix, ∫⁻ w in wbox 2, ∫⁻ A : Mat 3 2,
        if lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ ∧ ENNReal.ofReal lam ≤ volume (R Q w A)
        then σ A (cube i Q) * volume (R Q w A) else 0 := by
    have hle : P'' ≤
        (∑' Q : Ix, ∫⁻ _w in wbox 2, ∫⁻ A : Mat 3 2, σ A (cube i Q) * ENNReal.ofReal lam) +
        (∑' Q : Ix, ∫⁻ w in wbox 2, ∫⁻ A : Mat 3 2,
          if lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ ∧ ENNReal.ofReal lam ≤ volume (R Q w A)
          then σ A (cube i Q) * volume (R Q w A) else 0) := by
      rw [hP''_eq, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun Q ↦ ?_
      rw [← lintegral_add_left measurable_const]
      refine lintegral_mono fun w ↦ ?_
      rw [← lintegral_add_left ((σ.measurable_coe (measurableSet_cube i Q)).mul_const _)]
      refine lintegral_mono fun A ↦ ?_
      by_cases hM : lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ
      · by_cases hbig : ENNReal.ofReal lam ≤ volume (R Q w A)
        · simp only [hM, hbig, and_self, ↓reduceIte]
          exact le_add_self
        · simp only [hM, hbig, and_false, ↓reduceIte, add_zero]
          exact mul_le_mul' le_rfl (le_of_not_ge hbig)
      · simp [hM]
    have hfirst : (∑' Q : Ix, ∫⁻ _w in wbox 2, ∫⁻ A : Mat 3 2,
        σ A (cube i Q) * ENNReal.ofReal lam) = ENNReal.ofReal (P_r / 2) := by
      have hQ : ∀ Q : Ix,
          ∫⁻ _w in wbox 2, ∫⁻ A : Mat 3 2, σ A (cube i Q) * ENNReal.ofReal lam =
            avg σ (cube i Q) * ENNReal.ofReal lam * W₂ := by
        intro Q
        rw [lintegral_const, Measure.restrict_apply_univ,
          lintegral_mul_const _ (σ.measurable_coe (measurableSet_cube i Q)),
          avg_apply_eq hD.test.chart (measurableSet_cube i Q)]
      simp_rw [hQ]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, tsum_cube]
      change T * ENNReal.ofReal lam * W₂ = ENNReal.ofReal (P_r / 2)
      rw [← ENNReal.ofReal_toReal hT_lt.ne, ← ENNReal.ofReal_toReal hW₂_lt.ne,
        ← ENNReal.ofReal_mul hT_r_pos.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change T_r * (P_r / (2 * W₂_r * T_r)) * W₂_r = P_r / 2
      field_simp
    have hP''_split : ENNReal.ofReal (P_r / 2) + ENNReal.ofReal (P_r / 2) = P'' := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
        ENNReal.ofReal_toReal hP''_lt.ne]
    rw [hfirst, ← hP''_split] at hle
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
  set Fs : ℝ≥0∞ := ENNReal.ofReal (Cs * (2 : ℝ) ^ (-(i : ℝ) * 3.492))
  have hFs_bound : ∀ (A : Mat 3 2) (Q : Ix), σ A (cube i Q) ≤ Fs := by
    intro A Q
    have h := frost_cube_le (hD.test.frost A) i Q
    simpa [Fs, Cs] using h
  set vol₂ : Measure (E 1 × E 1) := (volume : Measure (E 1)).prod volume
  have hstep_pairs : ENNReal.ofReal (lam * P_r / 4) ≤
      ∑' Q : Ix, ∫⁻ w in wbox 2, ∫⁻ A : Mat 3 2,
        Fs * (if lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ then
          vol₂ {t : E 1 × E 1 | t.1 ∈ R Q w A ∧ t.2 ∈ R Q w A ∧ δ₀ ≤ |t.1 0 - t.2 0|}
        else 0) := by
    have hmul : ENNReal.ofReal (lam / 2) * ENNReal.ofReal (P_r / 2) ≤
        ENNReal.ofReal (lam / 2) * ∑' Q : Ix, ∫⁻ w in wbox 2, ∫⁻ A : Mat 3 2,
          if lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ ∧ ENNReal.ofReal lam ≤ volume (R Q w A)
          then σ A (cube i Q) * volume (R Q w A) else 0 :=
      mul_le_mul' le_rfl hsplit
    rw [← ENNReal.ofReal_mul (by positivity),
      show lam / 2 * (P_r / 2) = lam * P_r / 4 by ring, ← ENNReal.tsum_mul_left] at hmul
    refine hmul.trans (ENNReal.tsum_le_tsum fun Q ↦ ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun A ↦ ?_
    by_cases hM : lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ
    · by_cases hbig : ENNReal.ofReal lam ≤ volume (R Q w A)
      · simp only [hM, hbig, and_self, ↓reduceIte]
        have hRA_lt : volume (R Q w A) < ⊤ := lt_of_le_of_lt (measure_mono (hR_sub Q w A)) hW₁_lt
        have hlam_le : lam ≤ volume.real (R Q w A) := by
          rw [← ENNReal.ofReal_toReal hRA_lt.ne] at hbig
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hbig
        have hsq : ENNReal.ofReal (lam / 2) * volume (R Q w A) ≤
            ENNReal.ofReal ((volume.real (R Q w A)) ^ 2 / 2) := by
          rw [← ENNReal.ofReal_toReal hRA_lt.ne, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          change lam / 2 * volume.real (R Q w A) ≤ (volume.real (R Q w A)) ^ 2 / 2
          have hp0 : 0 ≤ volume.real (R Q w A) := ENNReal.toReal_nonneg
          nlinarith
        have hδ_le : δ₀ ≤ c₁D * volume.real (R Q w A) :=
          mul_le_mul_of_nonneg_left hlam_le hc₁D.le
        have hpairs : ENNReal.ofReal ((volume.real (R Q w A)) ^ 2 / 2) ≤
            vol₂ {t : E 1 × E 1 | t.1 ∈ R Q w A ∧ t.2 ∈ R Q w A ∧ δ₀ ≤ |t.1 0 - t.2 0|} := by
          refine (h1D (R Q w A) (hR_meas Q w A) hRA_lt).trans (measure_mono ?_)
          rintro t ⟨h1, h2, h3⟩
          exact ⟨h1, h2, hδ_le.trans h3⟩
        calc ENNReal.ofReal (lam / 2) * (σ A (cube i Q) * volume (R Q w A))
            = σ A (cube i Q) * (ENNReal.ofReal (lam / 2) * volume (R Q w A)) := by ring
          _ ≤ Fs * vol₂ {t : E 1 × E 1 |
                t.1 ∈ R Q w A ∧ t.2 ∈ R Q w A ∧ δ₀ ≤ |t.1 0 - t.2 0|} :=
              mul_le_mul' (hFs_bound A Q) (hsq.trans hpairs)
      · simp [hM, hbig]
    · simp [hM]
  have hQw_bound : ∀ (Q : Ix) (w : E 2),
      ∫⁻ A : Mat 3 2,
          (if lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ then
            vol₂ {t : E 1 × E 1 | t.1 ∈ R Q w A ∧ t.2 ∈ R Q w A ∧ δ₀ ≤ |t.1 0 - t.2 0|}
          else 0) ≤
        W₁ ^ 2 * ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * avg σ (cube i Q) :=
    fun Q w ↦ plane_start_Qw_bound hD.test.chart i Q w Zₑ Z₁ₑ hZₑ_ne0 hZₑ_net hδ₀_pos
  have hmain_enn : ENNReal.ofReal (lam * P_r / 4) ≤
      Fs * W₂ * W₁ ^ 2 * ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * T := by
    refine hstep_pairs.trans ?_
    calc ∑' Q : Ix, ∫⁻ w in wbox 2, ∫⁻ A : Mat 3 2,
            Fs * (if lineFib.fib σ (w, slope A w) (cube i Q) ≤ Z₁ₑ then
              vol₂ {t : E 1 × E 1 | t.1 ∈ R Q w A ∧ t.2 ∈ R Q w A ∧ δ₀ ≤ |t.1 0 - t.2 0|}
            else 0)
        ≤ ∑' Q : Ix, ∫⁻ _w in wbox 2,
            Fs * (W₁ ^ 2 * ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * avg σ (cube i Q)) := by
          refine ENNReal.tsum_le_tsum fun Q ↦ lintegral_mono fun w ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (hQw_bound Q w)
      _ = ∑' Q : Ix, (Fs * W₂ * W₁ ^ 2 * ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ) *
            avg σ (cube i Q) := by
          congr 1; funext Q
          rw [lintegral_const, Measure.restrict_apply_univ]
          change Fs * (W₁ ^ 2 * ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * avg σ (cube i Q)) *
            W₂ = _
          ring
      _ = Fs * W₂ * W₁ ^ 2 * ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * T := by
          rw [ENNReal.tsum_mul_left, tsum_cube]
  have hmain_real : lam * P_r / 4 ≤
      (Cs * (2 : ℝ) ^ (-(i : ℝ) * 3.492)) * W₂_r * W₁_r ^ 2 * (δ₀⁻¹ ^ 2) *
        (Z⁻¹) ^ 2 * Z₁ * T_r := by
    have hrhs : Fs * W₂ * W₁ ^ 2 * ENNReal.ofReal (δ₀⁻¹ ^ 2) * Zₑ⁻¹ ^ 2 * Z₁ₑ * T =
        ENNReal.ofReal ((Cs * (2 : ℝ) ^ (-(i : ℝ) * 3.492)) * W₂_r * W₁_r ^ 2 * (δ₀⁻¹ ^ 2) *
          (Z⁻¹) ^ 2 * Z₁ * T_r) := by
      simp only [Fs, Zₑ, Z₁ₑ]
      rw [← ENNReal.ofReal_toReal hW₂_lt.ne, ← ENNReal.ofReal_toReal hW₁_lt.ne,
        ← ENNReal.ofReal_toReal hT_lt.ne, ofReal_inv_eq hZ_pos,
        ← ENNReal.ofReal_pow hW₁_r_nonneg,
        ← ENNReal.ofReal_pow (inv_nonneg.mpr hZ_pos.le),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    rw [hrhs] at hmain_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain_enn
  have hpow2 : (2 : ℝ) ^ (-(i : ℝ) * 3.492) * (Z⁻¹) ^ 2 * Z₁ =
      (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 2)) := by
    change (2 : ℝ) ^ (-(i : ℝ) * 3.492) * (((2 : ℝ) ^ (-(i : ℝ) * c))⁻¹) ^ 2 *
      (2 : ℝ) ^ (-(i : ℝ) * c₁) = _
    rw [two_rpow_inv, two_rpow_pow_nat,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    simp only [c₁, ε]
    push_cast
    ring
  have hP4 : P_r ^ 4 ≤ K₂ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 2)) := by
    have hfac_pos : 0 < 8 * W₂_r * T_r * P_r ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmain_real hfac_pos.le
    have hlhs_eq : (8 * W₂_r * T_r * P_r ^ 2) * (lam * P_r / 4) = P_r ^ 4 := by
      simp only [lam]
      field_simp
      ring
    have hrhs_eq : (8 * W₂_r * T_r * P_r ^ 2) *
        ((Cs * (2 : ℝ) ^ (-(i : ℝ) * 3.492)) * W₂_r * W₁_r ^ 2 * (δ₀⁻¹ ^ 2) *
          (Z⁻¹) ^ 2 * Z₁ * T_r) =
        K₂ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 2)) := by
      rw [← hpow2]
      simp only [K₂, δ₀, lam]
      field_simp
      ring
    rw [hlhs_eq, hrhs_eq] at hmul
    exact hmul
  have hP4' : P_r ^ 4 ≤ (C₂ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 8))) ^ 4 := by
    calc P_r ^ 4 ≤ K₂ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 2)) := hP4
      _ ≤ K₂' * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left K₂ 1) (by positivity)
      _ = (C₂ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 8))) ^ 4 := by
          simp only [C₂]
          rw [mul_pow, ← Real.rpow_natCast (K₂' ^ (1 / 4 : ℝ)) 4,
            ← Real.rpow_mul hK₂'_pos.le,
            show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
            two_rpow_pow_nat]
          congr 2
          push_cast
          ring
  have hP_r_le : P_r ≤ C₂ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 8)) :=
    le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hP4'
  change P'' ≤ ENNReal.ofReal (C₂ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 8)))
  rw [← ENNReal.ofReal_toReal hP''_lt.ne]
  exact ENNReal.ofReal_le_ofReal hP_r_le

/-- `C ≥ (d+2s)/3` for planes. -/
theorem plane_start (hD : FiveData K σ d b C) (hd : 49 / 10 ≤ d) (hd5 : d ≤ 5) :
    ∀ c < (d + 2 * 3.492) / 3, PolyExc fun i ↦ flagFib.prob σ fun θ _ z ↦
      (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (flagFib.fib σ θ) z := by
  classical
  intro c hc
  set ε : ℝ := (d + 2 * 3.492) / 3 - c
  have hε : 0 < ε := sub_pos.mpr hc
  set c₁ : ℝ := (2 * d + 3.492) / 3 - ε / 2
  have hc₁ : c₁ < (2 * d + 3.492) / 3 := by dsimp only [c₁]; linarith
  obtain ⟨κ₁, C₁, hκ₁, hline⟩ := line_start hD hd hd5 c₁ hc₁
  obtain ⟨C₂, hC₂, hgood⟩ := plane_start_good hD hc
  set W₁ : ℝ≥0∞ := (volume : Measure (E 1)) (wbox 1)
  have hW₁_lt : W₁ < ⊤ := volume_wbox_lt_top 1
  set W₁_r : ℝ := W₁.toReal
  have hW₁_r_nonneg : 0 ≤ W₁_r := ENNReal.toReal_nonneg
  set κ : ℝ := min κ₁ (3 * ε / 8)
  have hκ_pos : 0 < κ := lt_min hκ₁ (by positivity)
  refine ⟨κ, W₁_r * max C₁ 0 + C₂, hκ_pos, fun i ↦ ?_⟩
  set Z₀ : ℝ := (2 : ℝ) ^ (-(i : ℝ) * c)
  have hZ₀_pos : 0 < Z₀ := by positivity
  set Zₑ : ℝ≥0∞ := ENNReal.ofReal Z₀
  set Z₁ : ℝ := (2 : ℝ) ^ (-(i : ℝ) * c₁)
  have hZ₁_pos : 0 < Z₁ := by positivity
  set Z₁ₑ : ℝ≥0∞ := ENNReal.ofReal Z₁
  have hbad_meas : MeasurableSet
      {p : (((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2) × Z 3 2 |
        Z₁ₑ < lineFib.fib σ p.1.1.1 (cube i (cell i p.2))} := by
    have hEq : {p : (((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2) × Z 3 2 |
          Z₁ₑ < lineFib.fib σ p.1.1.1 (cube i (cell i p.2))} =
        ⋃ q : Ix, ({p | Z₁ₑ < lineFib.fib σ p.1.1.1 (cube i q)} ∩ {p | p.2 ∈ cube i q}) := by
      ext p
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, cube]
      constructor
      · intro hp
        exact ⟨cell i p.2, hp, rfl⟩
      · rintro ⟨q, hp, hq⟩
        rwa [hq]
    rw [hEq]
    refine MeasurableSet.iUnion fun q ↦ ?_
    have hm1 : Measurable fun p : (((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2) × Z 3 2 ↦
        lineFib.fib σ p.1.1.1 (cube i q) :=
      (measurable_lineFib_fib_cube σ i q).comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst))
    exact (measurableSet_Ioi.preimage hm1).inter ((measurableSet_cube i q).preimage measurable_snd)
  have hsplit : flagFib.prob σ (fun θ _ z ↦ Z₀ < cm i (flagFib.fib σ θ) z) ≤
      flagFib.prob σ (fun θ _ z ↦ Z₁ₑ < lineFib.fib σ θ.1 (cube i (cell i z))) +
      flagFib.prob σ (fun θ _ z ↦
        Zₑ < flagFib.fib σ θ (cube i (cell i z)) ∧ lineFib.fib σ θ.1 (cube i (cell i z)) ≤ Z₁ₑ) := by
    refine (prob_mono fun θ _ z hz ↦ ?_).trans (prob_or flagFib_isFib hD.test.mass_le hbad_meas)
    have hgt : Zₑ < flagFib.fib σ θ (cube i (cell i z)) := ofReal_lt_of_lt_toReal hZ₀_pos hz
    by_cases hM : Z₁ₑ < lineFib.fib σ θ.1 (cube i (cell i z))
    · exact Or.inl hM
    · exact Or.inr ⟨hgt, le_of_not_gt hM⟩
  have hbad_bound : flagFib.prob σ (fun θ _ z ↦ Z₁ₑ < lineFib.fib σ θ.1 (cube i (cell i z))) ≤
      ENNReal.ofReal (W₁_r * max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ₁)) := by
    rw [flagFib_prob_first_eq σ i (fun θ₁ q ↦ Z₁ₑ < lineFib.fib σ θ₁ (cube i q))
      (fun q ↦ measurableSet_Ioi.preimage (measurable_lineFib_fib_cube σ i q))]
    have hline_cmp :
        lineFib.prob σ (fun θ₁ _ z ↦ Z₁ₑ < lineFib.fib σ θ₁ (cube i (cell i z))) ≤
          lineFib.prob σ (fun θ₁ _ z ↦ Z₁ < cm i (lineFib.fib σ θ₁) z) := by
      refine lintegral_mono_ae ?_
      have hgood_ae : ∀ᵐ θ₁ ∂lineFib.dir, θ₁ ∈ lineFib.good :=
        ae_iff.mpr lineFib_isFib.dir_good
      filter_upwards [hgood_ae] with θ₁ hθ₁
      refine lintegral_mono fun B ↦ measure_mono fun z hz ↦ ?_
      have hfin : lineFib.fib σ θ₁ (cube i (cell i z)) ≠ ∞ := by
        have hle16 := (fib_univ_le lineFib_isFib hD.test.mass_le hD.test.chart hθ₁).1
        exact ne_top_of_le_ne_top (by simp : (16 : ℝ≥0∞) ≠ ∞)
          ((measure_mono (subset_univ _)).trans hle16)
      exact lt_toReal_of_ofReal_lt hZ₁_pos.le hfin hz
    calc W₁ * lineFib.prob σ (fun θ₁ _ z ↦ Z₁ₑ < lineFib.fib σ θ₁ (cube i (cell i z)))
        ≤ W₁ * ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(i : ℝ) * κ₁)) :=
          mul_le_mul' le_rfl (hline_cmp.trans (hline i))
      _ ≤ W₁ * ENNReal.ofReal (max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ₁)) :=
          mul_le_mul' le_rfl
            (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity)))
      _ = ENNReal.ofReal (W₁_r * max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ₁)) := by
          rw [← ENNReal.ofReal_toReal hW₁_lt.ne, ← ENNReal.ofReal_mul hW₁_r_nonneg]
          congr 1
          change W₁_r * (max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ₁)) = _
          ring
  have hexp1 : (2 : ℝ) ^ (-(i : ℝ) * κ₁) ≤ (2 : ℝ) ^ (-(i : ℝ) * κ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hle : κ ≤ κ₁ := min_le_left _ _
    nlinarith
  have hexp2 : (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 8)) ≤ (2 : ℝ) ^ (-(i : ℝ) * κ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hle : κ ≤ 3 * ε / 8 := min_le_right _ _
    nlinarith
  calc flagFib.prob σ (fun θ _ z ↦ Z₀ < cm i (flagFib.fib σ θ) z)
      ≤ ENNReal.ofReal (W₁_r * max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ₁)) +
          ENNReal.ofReal (C₂ * (2 : ℝ) ^ (-(i : ℝ) * (3 * ε / 8))) :=
        hsplit.trans (add_le_add hbad_bound (hgood i))
    _ ≤ ENNReal.ofReal (W₁_r * max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ)) +
          ENNReal.ofReal (C₂ * (2 : ℝ) ^ (-(i : ℝ) * κ)) :=
        add_le_add
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp2 hC₂))
    _ = ENNReal.ofReal ((W₁_r * max C₁ 0 + C₂) * (2 : ℝ) ^ (-(i : ℝ) * κ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end KPlane
