-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LowPass

/-!
# The low passes vanish on the test

If the pairing tends to zero, the low passes tend to zero in mean on the test.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

private lemma integrable_abs {f : E m → ℝ} {μ : Measure (E m)} (hf : Integrable f μ) :
    Integrable (fun p ↦ |f p|) μ := by
  simpa only [Real.norm_eq_abs] using hf.norm

private lemma charFun_eq_integral (μ : Measure (E m)) (ξ : E m) :
    charFun μ ξ = ∫ x, Complex.exp ((inner ℝ ξ x : ℝ) * Complex.I) ∂μ := by
  rw [charFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  apply congr_arg Complex.exp
  rw [real_inner_comm]

private lemma norm_charFun_le_real (μ : Measure (E m)) [IsFiniteMeasure μ] (ξ : E m) :
    ‖charFun μ ξ‖ ≤ μ.real univ := by
  rw [charFun_eq_integral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  trans (∫ _ : E m, (1 : ℝ) ∂μ)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  · simp

private lemma continuous_charFun' (μ : Measure (E m)) [IsFiniteMeasure μ] :
    Continuous (charFun μ) := by
  have h : charFun μ = fun ξ ↦ ∫ x, Complex.exp ((inner ℝ ξ x : ℝ) * Complex.I) ∂μ := by
    ext ξ; exact charFun_eq_integral μ ξ
  rw [h]
  refine continuous_of_dominated (fun ξ ↦ ?_) (fun ξ ↦ ?_) (integrable_const (1 : ℝ)) ?_
  · exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
        continuous_const)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)

private lemma cutoff_nonneg (ξ : E m) : 0 ≤ cutoff ξ :=
  Real.smoothTransition.nonneg _

private lemma cutoff_le_one (ξ : E m) : cutoff ξ ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma continuous_conj_charFun (μ : Measure (E m)) [IsFiniteMeasure μ] :
    Continuous (fun ξ : E m ↦ (starRingEnd ℂ) (charFun μ ξ)) := by
  simpa only [Function.comp_def, Complex.conjCLE_apply] using
    Complex.conjCLE.continuous.comp (continuous_charFun' μ)

private lemma cutoff_continuous : Continuous (cutoff (m := m)) :=
  Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_norm.pow 2))

private lemma continuous_cutoff_smul (t : ℝ) :
    Continuous (fun ξ : E m ↦ cutoff (t • ξ)) :=
  cutoff_continuous.comp (continuous_const_smul t)

private lemma cutoff_zero : cutoff (0 : E m) = 1 := by
  unfold cutoff
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

private lemma cutoff_eq_zero_of_norm_gt {ξ : E m} (h : √2 < ‖ξ‖) : cutoff ξ = 0 := by
  unfold cutoff
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (2 : ℝ) < ‖ξ‖ ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

private lemma gE_inner_integrable (β : Measure (E m)) [IsFiniteMeasure β] (t : ℝ) (x : E m) :
    Integrable (fun y : E m ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) β := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun y ↦ ?_)
  · exact (Real.continuous_exp.comp
      ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private lemma gE_outer_integrable (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (t : ℝ) :
    Integrable (fun x : E m ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β) α := by
  have hcont : Continuous (fun x : E m ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β) := by
    refine continuous_of_dominated (fun x ↦ (gE_inner_integrable β t x).aestronglyMeasurable)
      (fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_) (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    · exact Real.continuous_exp.comp
        ((((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _)
  refine Integrable.of_bound hcont.aestronglyMeasurable (β.real univ)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ Real.exp_nonneg _)]
  calc ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β
      ≤ ∫ _ : E m, (1 : ℝ) ∂β :=
        integral_mono (gE_inner_integrable β t x) (integrable_const 1) fun y ↦
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    _ = β.real univ := by simp

private lemma gE_nonneg (t : ℝ) (α β : Measure (E m)) : 0 ≤ gE t α β :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _

private lemma gE_mono {α₁ α₂ β₁ β₂ : Measure (E m)} [IsFiniteMeasure α₂] [IsFiniteMeasure β₂]
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) (t : ℝ) :
    gE t α₁ β₁ ≤ gE t α₂ β₂ := by
  haveI : IsFiniteMeasure α₁ := ⟨lt_of_le_of_lt (hα univ) (measure_lt_top α₂ univ)⟩
  haveI : IsFiniteMeasure β₁ := ⟨lt_of_le_of_lt (hβ univ) (measure_lt_top β₂ univ)⟩
  calc gE t α₁ β₁
      = ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β₁ ∂α₁ := rfl
    _ ≤ ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β₂ ∂α₁ := by
        refine integral_mono (gE_outer_integrable α₁ β₁ t) (gE_outer_integrable α₁ β₂ t) fun x ↦ ?_
        exact integral_mono_measure hβ (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
          (gE_inner_integrable β₂ t x)
    _ ≤ ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β₂ ∂α₂ :=
        integral_mono_measure hα
          (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
          (gE_outer_integrable α₂ β₂ t)

private lemma J_nonneg {t : ℝ} (ht : 0 < t) (α β : Measure (E m)) : 0 ≤ J t α β :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (gE_nonneg t α β)

private lemma J_mono {α₁ α₂ β₁ β₂ : Measure (E m)} [IsFiniteMeasure α₂] [IsFiniteMeasure β₂]
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) {t : ℝ} (ht : 0 < t) :
    J t α₁ β₁ ≤ J t α₂ β₂ :=
  mul_le_mul_of_nonneg_left (gE_mono hα hβ t) (Real.rpow_nonneg ht.le _)

private lemma integrable_lowPass (α μ : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) : Integrable (lowPass t α) μ := by
  obtain ⟨C₀, _, hsm⟩ := lowPass_smooth m 0
  obtain ⟨hcd, hbd⟩ := hsm α t ht
  have hcont : Continuous (lowPass t α) := contDiff_zero.mp hcd
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (C₀ * t ^ (-(m : ℝ) - (0 : ℕ)) * α.real univ) (Filter.Eventually.of_forall fun p ↦ ?_)
  simpa only [norm_iteratedFDeriv_zero] using hbd p

private lemma integrable_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : E m ↦ Real.exp (-b * ‖ξ‖ ^ 2)) := by
  let t : ℝ := √(2 * b)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = 2 * b := Real.sq_sqrt (by linarith)
  have hJ := J_eq_fourier (Measure.dirac (0 : E m)) (Measure.dirac (0 : E m)) ht
  have hdirac : ∀ ξ : E m, charFun (Measure.dirac (0 : E m)) ξ = 1 := by
    intro ξ
    rw [charFun_eq_integral]
    simp
  have hJpos : 0 < J t (Measure.dirac (0 : E m)) (Measure.dirac (0 : E m)) := by
    unfold J gE
    simp only [integral_dirac, sub_self, norm_zero, sq, mul_zero, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact Real.rpow_pos_of_pos ht _
  have hint_ne : ∫ ξ : E m, (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ) ≠ 0 := by
    intro hzero
    have hLHS_ne : ((J t (Measure.dirac (0 : E m)) (Measure.dirac (0 : E m)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hJpos.ne'
    apply hLHS_ne
    rw [hJ]
    have heq : (fun ξ : E m ↦ charFun (Measure.dirac (0 : E m)) ξ *
        (starRingEnd ℂ) (charFun (Measure.dirac (0 : E m)) ξ) *
        (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)) =
        (fun ξ : E m ↦ (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ)) := by
      ext ξ
      rw [hdirac, map_one, one_mul, one_mul]
      congr 2
      rw [ht2]
      ring
    rw [heq, hzero, mul_zero]
  have hintC : Integrable (fun ξ : E m ↦ (Real.exp (-b * ‖ξ‖ ^ 2) : ℂ)) := by
    by_contra h
    exact hint_ne (integral_undef h)
  exact (Complex.reCLM.integrable_comp hintC).congr
    (Filter.Eventually.of_forall fun ξ ↦ by
      simp only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re])

private lemma SE_integrable (α : Measure (E m)) [IsFiniteMeasure α] (M : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E m ↦ ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
      Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
  let c : ℝ := (4 : ℝ)⁻¹ ^ M
  have hc : 0 < c := by positivity
  let b : ℝ := c * t ^ 2 / 4
  have hb : 0 < b := by positivity
  let K : ℝ := (α.real univ) ^ 2 * (4 / c) ^ (2 * M) * ((2 * M).factorial : ℝ)
  refine ((integrable_exp_neg_mul_norm_sq hb).const_mul K).mono' ?_ ?_
  · refine ((((continuous_norm.comp (continuous_charFun' α)).pow 2).mul
      ((continuous_const.mul (continuous_norm.pow 2)).pow (2 * M))).mul ?_).aestronglyMeasurable
    exact Real.continuous_exp.comp
      ((continuous_const.mul (continuous_const.mul (continuous_norm.pow 2))).div_const 2)
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    have hnn : 0 ≤ ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
        Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by positivity
    rw [Real.norm_of_nonneg hnn]
    set x : ℝ := b * ‖ξ‖ ^ 2
    have hx : 0 ≤ x := by positivity
    have htx : t ^ 2 * ‖ξ‖ ^ 2 = (4 / c) * x := by
      simp only [x, b]
      field_simp [hc.ne']
    have hexp_eq : -(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2 = -x + -x := by
      simp only [x, b, c]
      ring
    have hfac : x ^ (2 * M) * Real.exp (-x) ≤ ((2 * M).factorial : ℝ) := by
      have h1 := Real.pow_div_factorial_le_exp x hx (2 * M)
      have h2 : (0 : ℝ) < ((2 * M).factorial : ℝ) := by positivity
      have h3 : x ^ (2 * M) ≤ ((2 * M).factorial : ℝ) * Real.exp x := by
        rw [div_le_iff₀ h2] at h1
        linarith
      calc x ^ (2 * M) * Real.exp (-x)
          ≤ ((2 * M).factorial : ℝ) * Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
        _ = ((2 * M).factorial : ℝ) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hcf : ‖charFun α ξ‖ ^ 2 ≤ (α.real univ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_real α ξ) 2
    rw [hexp_eq, htx, Real.exp_add, mul_pow]
    calc ‖charFun α ξ‖ ^ 2 * ((4 / c) ^ (2 * M) * x ^ (2 * M)) * (Real.exp (-x) * Real.exp (-x))
        = ‖charFun α ξ‖ ^ 2 * (4 / c) ^ (2 * M) * (x ^ (2 * M) * Real.exp (-x)) *
            Real.exp (-x) := by ring
      _ ≤ (α.real univ) ^ 2 * (4 / c) ^ (2 * M) * ((2 * M).factorial : ℝ) * Real.exp (-x) := by
          gcongr
      _ = K * Real.exp (-b * ‖ξ‖ ^ 2) := by
          simp only [K, x, neg_mul]

private lemma J_self_integrable (μ : Measure (E m)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E m ↦ ‖charFun μ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
  have hb : 0 < t ^ 2 / 2 := by positivity
  refine ((integrable_exp_neg_mul_norm_sq hb).const_mul ((μ.real univ) ^ 2)).mono' ?_ ?_
  · exact (((continuous_norm.comp (continuous_charFun' μ)).pow 2).mul
      (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_norm.pow 2)).neg).div_const 2))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖charFun μ ξ‖ ^ 2 ≤ (μ.real univ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_real μ ξ) 2
    have hexp : Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) = Real.exp (-(t ^ 2 / 2) * ‖ξ‖ ^ 2) := by
      congr 1; ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hnorm (Real.exp_nonneg _)

private lemma J_self_eq_fourier (μ : Measure (E m)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    ∫ ξ : E m, ‖charFun μ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) =
      (2 * Real.pi) ^ ((m : ℝ) / 2) * J t μ μ := by
  have hintC : Integrable (fun ξ : E m ↦ charFun μ ξ * (starRingEnd ℂ) (charFun μ ξ) *
      (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)) := by
    refine (J_self_integrable μ ht).mono' ?_ ?_
    · have h1 : Continuous (fun ξ : E m ↦ charFun μ ξ * (starRingEnd ℂ) (charFun μ ξ)) :=
        (continuous_charFun' μ).mul (continuous_conj_charFun μ)
      have h2 : Continuous (fun ξ : E m ↦ (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (((continuous_const.mul (continuous_norm.pow 2)).neg).div_const 2))
      exact (h1.mul h2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ξ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), ← sq]
  have hJ := congr_arg Complex.re (J_eq_fourier μ μ ht)
  simp only [Complex.ofReal_re] at hJ
  have hre : (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) *
      ∫ ξ : E m, charFun μ ξ * (starRingEnd ℂ) (charFun μ ξ) *
        (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)).re =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) *
      ∫ ξ : E m, ‖charFun μ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hcomp := Complex.reCLM.integral_comp_comm hintC
    simp only [Complex.reCLM_apply] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hre] at hJ
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc ∫ ξ : E m, ‖charFun μ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)
      = ((2 * Real.pi) ^ ((m : ℝ) / 2) * (2 * Real.pi) ^ (-(m : ℝ) / 2)) *
          ∫ ξ : E m, ‖charFun μ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
        rw [← Real.rpow_add hpi]
        have : (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 := by ring
        rw [this, Real.rpow_zero, one_mul]
    _ = (2 * Real.pi) ^ ((m : ℝ) / 2) * J t μ μ := by
        rw [mul_assoc, ← hJ]

private lemma mem_ball_or_annulus (ξ : E m) :
    ξ ∈ Metric.ball (0 : E m) 1 ∨
      ∃ n : ℕ, 1 ≤ (2 : ℝ)⁻¹ ^ n * ‖ξ‖ ∧ (2 : ℝ)⁻¹ ^ n * ‖ξ‖ ≤ 2 := by
  by_cases h : ‖ξ‖ < 1
  · left
    simpa [Metric.mem_ball, dist_zero_right] using h
  · right
    push_neg at h
    have hex : ∃ n : ℕ, ‖ξ‖ < (2 : ℝ) ^ (n + 1) := by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖ξ‖
      refine ⟨N, lt_trans hN ?_⟩
      exact_mod_cast Nat.lt_trans (Nat.lt_succ_self N) Nat.lt_two_pow_self
    classical
    let n := Nat.find hex
    have hn_lt : ‖ξ‖ < (2 : ℝ) ^ (n + 1) := Nat.find_spec hex
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    refine ⟨n, ?_, ?_⟩
    · rcases eq_or_ne n 0 with hn0 | hn0
      · rw [hn0]; simpa using h
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hj_lt : j < n := by omega
        have hge : (2 : ℝ) ^ (j + 1) ≤ ‖ξ‖ := le_of_not_gt (Nat.find_min hex hj_lt)
        rw [inv_pow, inv_mul_eq_div, one_le_div hpow_pos, hj]
        exact hge
    · rw [inv_pow, inv_mul_eq_div, div_le_iff₀ hpow_pos]
      rw [pow_succ] at hn_lt
      linarith

private lemma integral_mul_le_of_sq_le
    {A : Set (E m)} (hA : MeasurableSet A) {u v f g : E m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hg_nn : ∀ ξ, 0 ≤ g ξ)
    (hf_int : Integrable f) (hg_int : Integrable g)
    (huv_int : IntegrableOn (fun ξ ↦ u ξ * v ξ) A)
    (hu_le : ∀ ξ ∈ A, u ξ ^ 2 ≤ K * f ξ)
    (hv_le : ∀ ξ ∈ A, v ξ ^ 2 ≤ K * g ξ) :
    ∫ ξ in A, u ξ * v ξ ≤ K * √(∫ ξ, f ξ) * √(∫ ξ, g ξ) := by
  set I := ∫ ξ, f ξ
  set J' := ∫ ξ, g ξ
  have hI_nn : 0 ≤ I := integral_nonneg hf_nn
  have hJ_nn : 0 ≤ J' := integral_nonneg hg_nn
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hf0 : f =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hf_nn) hf_int).mp hI0.symm
    have huv0 : (fun ξ ↦ u ξ * v ξ) =ᵐ[volume.restrict A] 0 := by
      filter_upwards [ae_restrict_of_ae hf0, ae_restrict_mem hA] with ξ hξf hξA
      have hu2 : u ξ ^ 2 ≤ 0 := by simpa [hξf] using hu_le ξ hξA
      have hu0 : u ξ = 0 := by nlinarith [sq_nonneg (u ξ)]
      simp [hu0]
    rw [integral_congr_ae huv0]
    simp [← hI0]
  · rcases eq_or_lt_of_le hJ_nn with hJ0 | hJ_pos
    · have hg0 : g =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hg_nn) hg_int).mp hJ0.symm
      have huv0 : (fun ξ ↦ u ξ * v ξ) =ᵐ[volume.restrict A] 0 := by
        filter_upwards [ae_restrict_of_ae hg0, ae_restrict_mem hA] with ξ hξg hξA
        have hv2 : v ξ ^ 2 ≤ 0 := by simpa [hξg] using hv_le ξ hξA
        have hv0 : v ξ = 0 := by nlinarith [sq_nonneg (v ξ)]
        simp [hv0]
      rw [integral_congr_ae huv0]
      simp [← hJ0]
    · let a := √I
      let b := √J'
      have ha : 0 < a := Real.sqrt_pos.mpr hI_pos
      have hb : 0 < b := Real.sqrt_pos.mpr hJ_pos
      have ha2 : a ^ 2 = I := Real.sq_sqrt hI_nn
      have hb2 : b ^ 2 = J' := Real.sq_sqrt hJ_nn
      have hstep : 2 * (a * b) * ∫ ξ in A, u ξ * v ξ ≤
          K * (J' * (∫ ξ in A, f ξ) + I * (∫ ξ in A, g ξ)) := by
        calc 2 * (a * b) * ∫ ξ in A, u ξ * v ξ
            = ∫ ξ in A, 2 * (a * b) * (u ξ * v ξ) := (integral_const_mul _ _).symm
          _ ≤ ∫ ξ in A, K * (J' * f ξ + I * g ξ) := by
              refine integral_mono_ae (huv_int.const_mul _)
                (((hf_int.integrableOn.const_mul J').add (hg_int.integrableOn.const_mul I)).const_mul K) ?_
              filter_upwards [ae_restrict_mem hA] with ξ hξA
              have h1 : 2 * (a * b) * (u ξ * v ξ) ≤ b ^ 2 * u ξ ^ 2 + a ^ 2 * v ξ ^ 2 := by
                nlinarith [sq_nonneg (b * u ξ - a * v ξ)]
              have h2 : b ^ 2 * u ξ ^ 2 ≤ J' * (K * f ξ) := by
                rw [hb2]; exact mul_le_mul_of_nonneg_left (hu_le ξ hξA) hJ_nn
              have h3 : a ^ 2 * v ξ ^ 2 ≤ I * (K * g ξ) := by
                rw [ha2]; exact mul_le_mul_of_nonneg_left (hv_le ξ hξA) hI_nn
              linarith
          _ = K * (J' * (∫ ξ in A, f ξ) + I * (∫ ξ in A, g ξ)) := by
              rw [integral_const_mul,
                integral_add (hf_int.integrableOn.const_mul J') (hg_int.integrableOn.const_mul I),
                integral_const_mul, integral_const_mul]
      have hfA : ∫ ξ in A, f ξ ≤ I :=
        integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall hf_nn) hf_int
      have hgA : ∫ ξ in A, g ξ ≤ J' :=
        integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall hg_nn) hg_int
      have hbound : K * (J' * (∫ ξ in A, f ξ) + I * (∫ ξ in A, g ξ)) ≤ 2 * (a * b) * (K * a * b) := by
        have hsum_le : J' * (∫ ξ in A, f ξ) + I * (∫ ξ in A, g ξ) ≤ J' * I + I * J' :=
          add_le_add (mul_le_mul_of_nonneg_left hfA hJ_nn) (mul_le_mul_of_nonneg_left hgA hI_nn)
        have hK_le : K * (J' * (∫ ξ in A, f ξ) + I * (∫ ξ in A, g ξ)) ≤ K * (2 * (I * J')) := by
          nlinarith
        have hIJ : I * J' = (a * b) * (a * b) := by
          calc I * J' = a ^ 2 * b ^ 2 := by rw [ha2, hb2]
            _ = (a * b) * (a * b) := by ring
        nlinarith
      have hab_pos : 0 < 2 * (a * b) := by positivity
      exact le_of_mul_le_mul_left (hstep.trans hbound) hab_pos

private lemma integrable_charFun_mul (M : ℕ) (α ν μ : Measure (E m))
    [IsFiniteMeasure α] [IsFiniteMeasure ν] (hμν : μ ≤ ν)
    (hsum : Summable (fun n : ℕ ↦ √(SE M ((2 : ℝ)⁻¹ ^ n) α) *
      √(((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ n) ν ν))) :
    Integrable (fun ξ : E m ↦ ‖charFun α ξ‖ * ‖charFun μ ξ‖) := by
  haveI : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (hμν univ) (measure_lt_top ν univ)⟩
  let h : E m → ℝ := fun ξ ↦ ‖charFun α ξ‖ * ‖charFun μ ξ‖
  have h_nn : ∀ ξ, 0 ≤ h ξ := fun ξ ↦ by positivity
  have h_cont : Continuous h :=
    (continuous_norm.comp (continuous_charFun' α)).mul
      (continuous_norm.comp (continuous_charFun' μ))
  have h_bound : ∀ ξ, h ξ ≤ α.real univ * μ.real univ := fun ξ ↦
    mul_le_mul (norm_charFun_le_real α ξ) (norm_charFun_le_real μ ξ) (norm_nonneg _)
      (measureReal_nonneg)
  let B : Set (E m) := Metric.ball (0 : E m) 1
  let A : ℕ → Set (E m) := fun n ↦
    {ξ : E m | 1 ≤ (2 : ℝ)⁻¹ ^ n * ‖ξ‖ ∧ (2 : ℝ)⁻¹ ^ n * ‖ξ‖ ≤ 2}
  let C_ann : ℝ := Real.exp 2 * √((2 * Real.pi) ^ ((m : ℝ) / 2))
  have hC_ann : 0 ≤ C_ann := by positivity
  have hcover : (univ : Set (E m)) ⊆ B ∪ ⋃ n : ℕ, A n := by
    intro ξ _
    rcases mem_ball_or_annulus ξ with hB | ⟨n, hn⟩
    · exact Or.inl hB
    · exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
  have hB_lt : ∫⁻ ξ in B, ENNReal.ofReal (h ξ) < ⊤ := by
    calc ∫⁻ ξ in B, ENNReal.ofReal (h ξ)
        ≤ ∫⁻ _ in B, ENNReal.ofReal (α.real univ * μ.real univ) :=
          lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal (h_bound ξ)
      _ = ENNReal.ofReal (α.real univ * μ.real univ) * volume B := by
          simp [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hA_le : ∀ n : ℕ, ∫⁻ ξ in A n, ENNReal.ofReal (h ξ) ≤
      ENNReal.ofReal (C_ann * (√(SE M ((2 : ℝ)⁻¹ ^ n) α) *
        √(((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ n) ν ν))) := by
    intro n
    set t : ℝ := (2 : ℝ)⁻¹ ^ n
    have ht : 0 < t := by positivity
    have hA_meas : MeasurableSet (A n) := by
      have hm : Measurable (fun ξ : E m ↦ t * ‖ξ‖) :=
        (continuous_const.mul continuous_norm).measurable
      exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
    have hA_sub : A n ⊆ Metric.closedBall (0 : E m) (2 / t) := by
      intro ξ hξ
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (le_div_iff₀' ht).mpr hξ.2
    have hA_fin : volume (A n) < ⊤ :=
      lt_of_le_of_lt (measure_mono hA_sub) (isCompact_closedBall (0 : E m) (2 / t)).measure_lt_top
    haveI : IsFiniteMeasure (volume.restrict (A n)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hA_fin⟩
    have hA_int : IntegrableOn h (A n) :=
      Integrable.of_bound h_cont.aestronglyMeasurable (α.real univ * μ.real univ)
        (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (h_nn ξ)]; exact h_bound ξ)
    rw [← ofReal_integral_eq_lintegral_ofReal hA_int (Filter.Eventually.of_forall h_nn)]
    apply ENNReal.ofReal_le_ofReal
    have hcs : ∫ ξ in A n, h ξ ≤
        Real.exp 2 * √(SE M t α) *
          √(∫ ξ : E m, ‖charFun μ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
      refine integral_mul_le_of_sq_le hA_meas (Real.exp_nonneg 2)
        (fun ξ ↦ by positivity) (fun ξ ↦ by positivity)
        (SE_integrable α M ht) (J_self_integrable μ ht) hA_int ?_ ?_
      · intro ξ hξ
        have h1' : 1 ≤ t * ‖ξ‖ := hξ.1
        have h2' : t * ‖ξ‖ ≤ 2 := hξ.2
        have hsq1 : 1 ≤ t ^ 2 * ‖ξ‖ ^ 2 := by nlinarith
        have hsq2 : t ^ 2 * ‖ξ‖ ^ 2 ≤ 4 := by nlinarith
        have hpow : 1 ≤ (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) := one_le_pow₀ hsq1
        have h4 : (4 : ℝ)⁻¹ ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hexp : Real.exp (-2) ≤ Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h1 : Real.exp (-2) ≤ (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
            Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
          calc Real.exp (-2)
              = 1 * Real.exp (-2) := (one_mul _).symm
            _ ≤ (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
                  Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2) :=
                mul_le_mul hpow hexp (Real.exp_nonneg _) (by positivity)
        calc ‖charFun α ξ‖ ^ 2
            = Real.exp 2 * (‖charFun α ξ‖ ^ 2 * Real.exp (-2)) := by
              rw [← mul_assoc, mul_comm (Real.exp 2), mul_assoc, ← Real.exp_add]
              norm_num
          _ ≤ Real.exp 2 * (‖charFun α ξ‖ ^ 2 *
                ((t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
                  Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2))) := by
              gcongr
          _ = Real.exp 2 * (‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
                Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by ring
      · intro ξ hξ
        have h1' : 1 ≤ t * ‖ξ‖ := hξ.1
        have h2' : t * ‖ξ‖ ≤ 2 := hξ.2
        have hsq2 : t ^ 2 * ‖ξ‖ ^ 2 ≤ 4 := by nlinarith
        have hexp : Real.exp (-2) ≤ Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        calc ‖charFun μ ξ‖ ^ 2
            = Real.exp 2 * (‖charFun μ ξ‖ ^ 2 * Real.exp (-2)) := by
              rw [← mul_assoc, mul_comm (Real.exp 2), mul_assoc, ← Real.exp_add]
              norm_num
          _ ≤ Real.exp 2 * (‖charFun μ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
              gcongr
    rw [J_self_eq_fourier μ ht, Real.sqrt_mul (by positivity)] at hcs
    have hJle : J t μ μ ≤ t ^ (-(m : ℝ)) * gE t ν ν := J_mono hμν hμν ht
    calc ∫ ξ in A n, h ξ
        ≤ Real.exp 2 * √(SE M t α) * (√((2 * Real.pi) ^ ((m : ℝ) / 2)) * √(J t μ μ)) := hcs
      _ = C_ann * (√(SE M t α) * √(J t μ μ)) := by simp only [C_ann]; ring
      _ ≤ C_ann * (√(SE M t α) * √(t ^ (-(m : ℝ)) * gE t ν ν)) := by
          gcongr
  have hsum_lt : ∑' n : ℕ, ∫⁻ ξ in A n, ENNReal.ofReal (h ξ) < ⊤ := by
    calc ∑' n : ℕ, ∫⁻ ξ in A n, ENNReal.ofReal (h ξ)
        ≤ ∑' n : ℕ, ENNReal.ofReal (C_ann * (√(SE M ((2 : ℝ)⁻¹ ^ n) α) *
            √(((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ n) ν ν))) :=
          ENNReal.tsum_le_tsum hA_le
      _ = ENNReal.ofReal (∑' n : ℕ, C_ann * (√(SE M ((2 : ℝ)⁻¹ ^ n) α) *
            √(((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ n) ν ν))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hsum.mul_left C_ann)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hfin : ∫⁻ ξ, ENNReal.ofReal (h ξ) < ⊤ := by
    calc ∫⁻ ξ, ENNReal.ofReal (h ξ)
        = ∫⁻ ξ in (univ : Set (E m)), ENNReal.ofReal (h ξ) := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ ξ in B ∪ ⋃ n : ℕ, A n, ENNReal.ofReal (h ξ) := lintegral_mono_set hcover
      _ ≤ (∫⁻ ξ in B, ENNReal.ofReal (h ξ)) +
            ∫⁻ ξ in ⋃ n : ℕ, A n, ENNReal.ofReal (h ξ) :=
          lintegral_union_le (fun ξ ↦ ENNReal.ofReal (h ξ)) B (⋃ n : ℕ, A n)
      _ ≤ (∫⁻ ξ in B, ENNReal.ofReal (h ξ)) +
            ∑' n : ℕ, ∫⁻ ξ in A n, ENNReal.ofReal (h ξ) :=
          add_le_add le_rfl (lintegral_iUnion_le A _)
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hB_lt, hsum_lt⟩
  exact ⟨h_cont.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h_nn)).mpr hfin⟩

private lemma integral_lowPass_eq_fourier (α μ : Measure (E m))
    [IsFiniteMeasure α] [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    ∫ p, lowPass t α p ∂μ =
      (2 * Real.pi) ^ (-(m : ℝ)) *
        ∫ ξ : E m, cutoff (t • ξ) * (charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)).re := by
  unfold lowPass
  rw [integral_const_mul]
  congr 1
  let F : E m → E m → ℝ := fun p ξ ↦
    cutoff (t • ξ) * (charFun α ξ * Complex.exp (-(inner ℝ p ξ : ℝ) * Complex.I)).re
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun z : E m × E m ↦ cutoff (t • z.2)) :=
      (continuous_cutoff_smul t).comp continuous_snd
    have h2 : Continuous (fun z : E m × E m ↦ charFun α z.2) :=
      (continuous_charFun' α).comp continuous_snd
    have h3 : Continuous (fun z : E m × E m ↦ inner ℝ z.1 z.2) :=
      continuous_fst.inner continuous_snd
    have h4 : Continuous (fun z : E m × E m ↦
        Complex.exp (-(inner ℝ z.1 z.2 : ℝ) * Complex.I)) := by
      have h4' : Continuous (fun z : E m × E m ↦
          Complex.exp (-((inner ℝ z.1 z.2 : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp h3).neg).mul continuous_const)
      simpa only [Complex.ofReal_neg] using h4'
    have h5 : Continuous (fun z : E m × E m ↦
        (charFun α z.2 * Complex.exp (-(inner ℝ z.1 z.2 : ℝ) * Complex.I)).re) :=
      Complex.continuous_re.comp (h2.mul h4)
    exact h1.mul h5
  have hF_int : Integrable (Function.uncurry F) (μ.prod volume) := by
    let B : Set (E m) := Metric.closedBall (0 : E m) (√2 / t)
    have hB_int : Integrable (B.indicator (fun _ : E m ↦ α.real univ)) volume := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      haveI : IsFiniteMeasure (volume.restrict B) :=
        ⟨by
          simpa [Measure.restrict_apply_univ] using
            (isCompact_closedBall (0 : E m) (√2 / t)).measure_lt_top⟩
      exact integrable_const (α.real univ)
    have hdom : Integrable (fun z : E m × E m ↦ (1 : ℝ) * B.indicator (fun _ ↦ α.real univ) z.2)
        (μ.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod hB_int
    refine hdom.mono' hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨p, ξ⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, F, one_mul]
    by_cases hξ : ξ ∈ B
    · simp only [Set.indicator, if_pos hξ, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (cutoff_nonneg _)]
      calc cutoff (t • ξ) * |(charFun α ξ * Complex.exp (-(inner ℝ p ξ : ℝ) * Complex.I)).re|
          ≤ 1 * ‖charFun α ξ * Complex.exp (-(inner ℝ p ξ : ℝ) * Complex.I)‖ :=
            mul_le_mul (cutoff_le_one _) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
        _ = ‖charFun α ξ‖ := by
            rw [one_mul, norm_mul, Complex.norm_exp]
            simp [Complex.mul_re, Complex.ofReal_neg]
        _ ≤ α.real univ := norm_charFun_le_real α ξ
    · simp only [Set.indicator, if_neg hξ]
      have hgt : √2 < ‖t • ξ‖ := by
        simp only [B, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_comm]
        exact (div_lt_iff₀ ht).mp hξ
      rw [cutoff_eq_zero_of_norm_gt hgt, zero_mul, norm_zero]
  change ∫ p, ∫ ξ, F p ξ ∂volume ∂μ = _
  rw [integral_integral_swap hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [F]
  rw [integral_const_mul]
  congr 1
  have hinner_int : Integrable
      (fun p : E m ↦ charFun α ξ * Complex.exp (-(inner ℝ p ξ : ℝ) * Complex.I)) μ := by
    have hcont : Continuous
        (fun p : E m ↦ charFun α ξ * Complex.exp (-(inner ℝ p ξ : ℝ) * Complex.I)) := by
      have hcont' : Continuous (fun p : E m ↦
          charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg).mul
            continuous_const))
      simpa only [Complex.ofReal_neg] using hcont'
    refine Integrable.of_bound hcont.aestronglyMeasurable (α.real univ)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    simpa [Complex.mul_re, Complex.ofReal_neg] using norm_charFun_le_real α ξ
  have hre := Complex.reCLM.integral_comp_comm hinner_int
  simp only [Complex.reCLM_apply] at hre
  rw [hre, integral_const_mul]
  congr 2
  have hcf_int : Integrable (fun p : E m ↦ Complex.exp ((inner ℝ ξ p : ℝ) * Complex.I)) μ := by
    have hcont : Continuous (fun p : E m ↦ Complex.exp ((inner ℝ ξ p : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
          continuous_const)
    refine Integrable.of_bound hcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hcf_int
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj
  rw [charFun_eq_integral, ← hconj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [← Complex.exp_conj]
  apply congr_arg Complex.exp
  rw [real_inner_comm]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma tendsto_integral_lowPass_zero (M : ℕ) (α ν μ : Measure (E m))
    [IsFiniteMeasure α] [IsFiniteMeasure ν] (hμν : μ ≤ ν)
    (hsum : Summable (fun n : ℕ ↦ √(SE M ((2 : ℝ)⁻¹ ^ n) α) *
      √(((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ n) ν ν)))
    (htend : Tendsto (fun n : ℕ ↦ J ((2 : ℝ)⁻¹ ^ n) α ν) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ p, lowPass ((2 : ℝ)⁻¹ ^ n) α p ∂μ) atTop (𝓝 0) := by
  haveI : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (hμν univ) (measure_lt_top ν univ)⟩
  have h_int : Integrable (fun ξ : E m ↦ ‖charFun α ξ‖ * ‖charFun μ ξ‖) :=
    integrable_charFun_mul M α ν μ hμν hsum
  have ht_zero : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  set I_S : ℝ := ∫ ξ : E m, (charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)).re
  have h_low_lim : Tendsto (fun n : ℕ ↦ ∫ p, lowPass ((2 : ℝ)⁻¹ ^ n) α p ∂μ) atTop
      (𝓝 ((2 * Real.pi) ^ (-(m : ℝ)) * I_S)) := by
    have heq : (fun n : ℕ ↦ ∫ p, lowPass ((2 : ℝ)⁻¹ ^ n) α p ∂μ) =
        fun n ↦ (2 * Real.pi) ^ (-(m : ℝ)) *
          ∫ ξ : E m, cutoff (((2 : ℝ)⁻¹ ^ n) • ξ) *
            (charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)).re := by
      ext n
      exact integral_lowPass_eq_fourier α μ (by positivity)
    rw [heq]
    refine (tendsto_integral_of_dominated_convergence
      (fun ξ : E m ↦ ‖charFun α ξ‖ * ‖charFun μ ξ‖) ?_ h_int ?_ ?_).const_mul _
    · intro n
      have h1 : Continuous (fun ξ : E m ↦ cutoff (((2 : ℝ)⁻¹ ^ n) • ξ)) :=
        continuous_cutoff_smul ((2 : ℝ)⁻¹ ^ n)
      have h2 : Continuous (fun ξ : E m ↦ (charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)).re) :=
        Complex.continuous_re.comp ((continuous_charFun' α).mul (continuous_conj_charFun μ))
      exact (h1.mul h2).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg _)]
      calc cutoff (((2 : ℝ)⁻¹ ^ n) • ξ) * |(charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)).re|
          ≤ 1 * ‖charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)‖ :=
            mul_le_mul (cutoff_le_one _) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
        _ = ‖charFun α ξ‖ * ‖charFun μ ξ‖ := by
            rw [one_mul, norm_mul, Complex.norm_conj]
    · refine Filter.Eventually.of_forall fun ξ ↦ ?_
      have hcut : Tendsto (fun n : ℕ ↦ cutoff (((2 : ℝ)⁻¹ ^ n) • ξ)) atTop (𝓝 1) := by
        have hsmul : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • ξ) atTop (𝓝 (0 : E m)) := by
          rw [← zero_smul ℝ ξ]
          exact ht_zero.smul_const ξ
        have hcomp := (cutoff_continuous.tendsto (0 : E m)).comp hsmul
        simpa only [Function.comp_def, cutoff_zero] using hcomp
      have hmul := hcut.mul_const (charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)).re
      rw [one_mul] at hmul
      exact hmul
  have h_J_lim : Tendsto (fun n : ℕ ↦ J ((2 : ℝ)⁻¹ ^ n) α μ) atTop
      (𝓝 ((2 * Real.pi) ^ (-(m : ℝ) / 2) * I_S)) := by
    have heq : (fun n : ℕ ↦ J ((2 : ℝ)⁻¹ ^ n) α μ) =
        fun n ↦ (2 * Real.pi) ^ (-(m : ℝ) / 2) *
          ∫ ξ : E m, (charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)).re *
            Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2) := by
      ext n
      have hJn := congr_arg Complex.re (J_eq_fourier α μ (t := (2 : ℝ)⁻¹ ^ n) (by positivity))
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hJn
      rw [hJn]
      congr 1
      have hintC : Integrable (fun ξ : E m ↦ charFun α ξ * (starRingEnd ℂ) (charFun μ ξ) *
          (Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)) := by
        refine h_int.mono' ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
        · have h1 : Continuous (fun ξ : E m ↦ charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)) :=
            (continuous_charFun' α).mul (continuous_conj_charFun μ)
          have h2 : Continuous (fun ξ : E m ↦
              (Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (Real.continuous_exp.comp
                (((continuous_const.mul (continuous_norm.pow 2)).neg).div_const 2))
          exact (h1.mul h2).aestronglyMeasurable
        · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_nonneg _)]
          have hexp : Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (by positivity)) (by norm_num))
          exact mul_le_of_le_one_right (by positivity) hexp
      have hcomp := Complex.reCLM.integral_comp_comm hintC
      simp only [Complex.reCLM_apply] at hcomp
      rw [← hcomp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [heq]
    refine (tendsto_integral_of_dominated_convergence
      (fun ξ : E m ↦ ‖charFun α ξ‖ * ‖charFun μ ξ‖) ?_ h_int ?_ ?_).const_mul _
    · intro n
      have h1 : Continuous (fun ξ : E m ↦ (charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)).re) :=
        Complex.continuous_re.comp ((continuous_charFun' α).mul (continuous_conj_charFun μ))
      have h2 : Continuous (fun ξ : E m ↦
          Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2)) :=
        Real.continuous_exp.comp
          (((continuous_const.mul (continuous_norm.pow 2)).neg).div_const 2)
      exact (h1.mul h2).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have hexp : Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by positivity)) (by norm_num))
      calc |(charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)).re| *
              Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2)
          ≤ ‖charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)‖ * 1 :=
            mul_le_mul (Complex.abs_re_le_norm _) hexp (Real.exp_nonneg _) (norm_nonneg _)
        _ = ‖charFun α ξ‖ * ‖charFun μ ξ‖ := by
            rw [mul_one, norm_mul, Complex.norm_conj]
    · refine Filter.Eventually.of_forall fun ξ ↦ ?_
      have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2))
          atTop (𝓝 1) := by
        have harg : Tendsto (fun n : ℕ ↦ -(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) ^ 2) atTop (𝓝 0) := by
            have h0 := ht_zero.pow 2
            simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h0
          have h2 := ((h1.mul_const (‖ξ‖ ^ 2)).neg).div_const 2
          simpa only [zero_mul, neg_zero, zero_div] using h2
        have h3 := (Real.continuous_exp.tendsto 0).comp harg
        simpa only [Function.comp_def, Real.exp_zero] using h3
      have h4 := hexp_lim.const_mul (charFun α ξ * (starRingEnd ℂ) (charFun μ ξ)).re
      rw [mul_one] at h4
      exact h4
  have h_J_zero : Tendsto (fun n : ℕ ↦ J ((2 : ℝ)⁻¹ ^ n) α μ) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ J_nonneg (by positivity) α μ)
      (fun n ↦ J_mono le_rfl hμν (by positivity)) htend
  have hI_mul : (2 * Real.pi) ^ (-(m : ℝ) / 2) * I_S = 0 :=
    tendsto_nhds_unique h_J_lim h_J_zero
  have hpi_ne : (2 * Real.pi) ^ (-(m : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hI0 : I_S = 0 := (mul_eq_zero.mp hI_mul).resolve_left hpi_ne
  simpa only [hI0, mul_zero] using h_low_lim

private lemma cauchySeq_of_dist_succ_le {X : Type*} [PseudoMetricSpace X]
    {f : ℕ → X} {b : ℕ → ℝ} (hb : Summable b) (h : ∀ n, dist (f n) (f (n + 1)) ≤ b n) :
    CauchySeq f := by
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ le_trans dist_nonneg (h n)
  have hico : ∀ n k : ℕ, dist (f n) (f (n + k)) ≤ ∑ j ∈ Finset.Ico n (n + k), b j := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right n k)]
      exact (dist_triangle (f n) (f (n + k)) (f (n + k + 1))).trans (add_le_add ih (h (n + k)))
  have hs_cauchy : CauchySeq (fun N : ℕ ↦ ∑ j ∈ Finset.range N, b j) :=
    hb.hasSum.tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff] at hs_cauchy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hs_cauchy ε hε
  refine ⟨N, fun u hu v hv ↦ ?_⟩
  rcases le_total u v with huv | hvu
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
    calc dist (f u) (f (u + k))
        ≤ ∑ j ∈ Finset.Ico u (u + k), b j := hico u k
      _ = (∑ j ∈ Finset.range (u + k), b j) - ∑ j ∈ Finset.range u, b j :=
          Finset.sum_Ico_eq_sub _ (Nat.le_add_right u k)
      _ ≤ |(∑ j ∈ Finset.range (u + k), b j) - ∑ j ∈ Finset.range u, b j| := le_abs_self _
      _ = dist (∑ j ∈ Finset.range (u + k), b j) (∑ j ∈ Finset.range u, b j) :=
          (Real.dist_eq _ _).symm
      _ < ε := hN (u + k) hv u hu
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hvu
    rw [dist_comm]
    calc dist (f v) (f (v + k))
        ≤ ∑ j ∈ Finset.Ico v (v + k), b j := hico v k
      _ = (∑ j ∈ Finset.range (v + k), b j) - ∑ j ∈ Finset.range v, b j :=
          Finset.sum_Ico_eq_sub _ (Nat.le_add_right v k)
      _ ≤ |(∑ j ∈ Finset.range (v + k), b j) - ∑ j ∈ Finset.range v, b j| := le_abs_self _
      _ = dist (∑ j ∈ Finset.range (v + k), b j) (∑ j ∈ Finset.range v, b j) :=
          (Real.dist_eq _ _).symm
      _ < ε := hN (v + k) hu v hv

private lemma l1_limit_exists
    (L : ℕ → E m → ℝ) (ν : Measure (E m)) [IsFiniteMeasure ν]
    (hLint : ∀ n, Integrable (L n) ν)
    (b : ℕ → ℝ) (hb_sum : Summable b)
    (hstep : ∀ n, ∫ p, |L (n + 1) p - L n p| ∂ν ≤ b n) :
    ∃ G : E m → ℝ, Integrable G ν ∧
      Tendsto (fun n ↦ ∫ p, |L n p - G p| ∂ν) atTop (𝓝 0) := by
  let f : ℕ → Lp ℝ 1 ν := fun n ↦ (hLint n).toL1 (L n)
  have hdist : ∀ u v : ℕ, dist (f u) (f v) = ∫ p, |L u p - L v p| ∂ν := by
    intro u v
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (f u) (f v), (hLint u).coeFn_toL1, (hLint v).coeFn_toL1]
      with p hp hu hv
    simp only [Pi.sub_apply] at hp
    rw [hp, hu, hv, Real.norm_eq_abs]
  have hcauchy : CauchySeq f :=
    cauchySeq_of_dist_succ_le hb_sum fun n ↦ by rw [dist_comm, hdist]; exact hstep n
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨(g : E m → ℝ), L1.integrable_coeFn g, ?_⟩
  have hdist_g : ∀ n, ∫ p, |L n p - g p| ∂ν = dist (f n) g := by
    intro n
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (f n) g, (hLint n).coeFn_toL1] with p hp hn
    simp only [Pi.sub_apply] at hp
    rw [hp, hn, Real.norm_eq_abs]
  simpa only [hdist_g] using tendsto_iff_dist_tendsto_zero.mp hg

private lemma ae_eq_zero_of_forall_setIntegral_eq_zero
    {G : E m → ℝ} {ν : Measure (E m)} (hG : Integrable G ν)
    (hzero : ∀ s : Set (E m), MeasurableSet s → ∫ x in s, G x ∂ν = 0) :
    G =ᵐ[ν] 0 := by
  let G₀ : E m → ℝ := hG.aestronglyMeasurable.mk G
  have hG_eq : G =ᵐ[ν] G₀ := hG.aestronglyMeasurable.ae_eq_mk
  have hG₀_sm : StronglyMeasurable G₀ := hG.aestronglyMeasurable.stronglyMeasurable_mk
  have hG₀_int : Integrable G₀ ν := hG.congr hG_eq
  have hG₀_zero : ∀ s : Set (E m), MeasurableSet s → ∫ x in s, G₀ x ∂ν = 0 := by
    intro s hs
    rw [← integral_congr_ae (ae_restrict_of_ae hG_eq)]
    exact hzero s hs
  have hs_pos : MeasurableSet {x | 0 ≤ G₀ x} :=
    measurableSet_le measurable_const hG₀_sm.measurable
  have hs_neg : MeasurableSet {x | G₀ x ≤ 0} :=
    measurableSet_le hG₀_sm.measurable measurable_const
  have hpos : G₀ =ᵐ[ν.restrict {x | 0 ≤ G₀ x}] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hs_pos).mono fun _ hx ↦ hx) hG₀_int.integrableOn).mp
      (hG₀_zero _ hs_pos)
  have hneg : G₀ =ᵐ[ν.restrict {x | G₀ x ≤ 0}] 0 := by
    have h1 : (-G₀) =ᵐ[ν.restrict {x | G₀ x ≤ 0}] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_mem hs_neg).mono fun _ hx ↦ neg_nonneg.mpr hx)
        hG₀_int.neg.integrableOn).mp ?_
      change ∫ x in {x | G₀ x ≤ 0}, -G₀ x ∂ν = 0
      rw [integral_neg, hG₀_zero _ hs_neg, neg_zero]
    exact h1.mono fun x hx ↦ neg_eq_zero.mp hx
  have hG₀_ae : G₀ =ᵐ[ν] 0 := by
    have hpos' : ∀ᵐ x ∂ν, 0 ≤ G₀ x → G₀ x = 0 := (ae_restrict_iff' hs_pos).mp hpos
    have hneg' : ∀ᵐ x ∂ν, G₀ x ≤ 0 → G₀ x = 0 := (ae_restrict_iff' hs_neg).mp hneg
    filter_upwards [hpos', hneg'] with x h1 h2
    rcases le_total 0 (G₀ x) with h | h
    · exact h1 h
    · exact h2 h
  exact hG_eq.trans hG₀_ae

/-- The low passes have limit zero on the test, with the rate given by the annular pieces. The test
`ζ` may be any part of `ν`. -/
theorem lowPass_tail (m M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (α ν ζ : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure ν], ζ ≤ ν →
      Summable (fun i : ℕ ↦ √(SE M ((2 : ℝ)⁻¹ ^ i) α) *
        √(((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ i) ν ν)) →
      Tendsto (fun i : ℕ ↦ J ((2 : ℝ)⁻¹ ^ i) α ν) atTop (𝓝 0) →
      ∀ i : ℕ, ∫ p, |lowPass ((2 : ℝ)⁻¹ ^ i) α p| ∂ζ ≤
        C * ∑' l : ℕ, √(SE M ((2 : ℝ)⁻¹ ^ (i + l)) α) *
          √(((2 : ℝ)⁻¹ ^ (i + l)) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ (i + l)) ζ ζ) := by
  obtain ⟨C, hC, hdiff⟩ := lowPass_diff_integral m M
  refine ⟨C, hC, ?_⟩
  intro α ν ζ _ _ hζν hsum htend i
  haveI : IsFiniteMeasure ζ := ⟨lt_of_le_of_lt (hζν univ) (measure_lt_top ν univ)⟩
  let L : ℕ → E m → ℝ := fun n ↦ lowPass ((2 : ℝ)⁻¹ ^ n) α
  have hLint_ν : ∀ n : ℕ, Integrable (L n) ν := fun n ↦
    integrable_lowPass α ν (by positivity)
  have hLint_ζ : ∀ n : ℕ, Integrable (L n) ζ := fun n ↦
    integrable_lowPass α ζ (by positivity)
  have hstep_ν : ∀ n : ℕ, ∫ p, |L (n + 1) p - L n p| ∂ν ≤
      C * (√(SE M ((2 : ℝ)⁻¹ ^ n) α) *
        √(((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ n) ν ν)) := by
    intro n
    have ht_succ : (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n / 2 := by
      rw [pow_succ, div_eq_mul_inv]
    dsimp only [L]
    rw [ht_succ]
    simpa only [mul_assoc] using hdiff α ν ((2 : ℝ)⁻¹ ^ n) (by positivity)
  obtain ⟨G, hG_int, hG_lim⟩ := l1_limit_exists L ν hLint_ν _ (hsum.mul_left C) hstep_ν
  have hG_set : ∀ s : Set (E m), MeasurableSet s → ∫ p in s, G p ∂ν = 0 := by
    intro s _
    have hL_to_G : Tendsto (fun n : ℕ ↦ ∫ p in s, L n p ∂ν) atTop (𝓝 (∫ p in s, G p ∂ν)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hG_lim
      rw [Real.dist_eq, ← integral_sub (hLint_ν n).integrableOn hG_int.integrableOn]
      calc |∫ p in s, (L n p - G p) ∂ν|
          ≤ ∫ p in s, |L n p - G p| ∂ν := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun p ↦ L n p - G p)
        _ ≤ ∫ p, |L n p - G p| ∂ν :=
            integral_mono_measure Measure.restrict_le_self
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_abs ((hLint_ν n).sub hG_int))
    have hL_to_zero : Tendsto (fun n : ℕ ↦ ∫ p in s, L n p ∂ν) atTop (𝓝 0) :=
      tendsto_integral_lowPass_zero M α ν (ν.restrict s) Measure.restrict_le_self hsum htend
    exact tendsto_nhds_unique hL_to_G hL_to_zero
  have hG0 : G =ᵐ[ν] 0 := ae_eq_zero_of_forall_setIntegral_eq_zero hG_int hG_set
  have hL_ν_zero : Tendsto (fun n : ℕ ↦ ∫ p, |L n p| ∂ν) atTop (𝓝 0) := by
    have hL_eq : ∀ n : ℕ, ∫ p, |L n p| ∂ν = ∫ p, |L n p - G p| ∂ν := by
      intro n
      refine integral_congr_ae ?_
      filter_upwards [hG0] with p hp
      simp [hp]
    simpa only [hL_eq] using hG_lim
  have hL_ζ_zero : Tendsto (fun n : ℕ ↦ ∫ p, |L n p| ∂ζ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ integral_mono_measure hζν (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_abs (hLint_ν n)))
      hL_ν_zero
  have hsum_ζ : Summable (fun n : ℕ ↦ √(SE M ((2 : ℝ)⁻¹ ^ n) α) *
      √(((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ n) ζ ζ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    have hg : gE ((2 : ℝ)⁻¹ ^ n) ζ ζ ≤ gE ((2 : ℝ)⁻¹ ^ n) ν ν := gE_mono hζν hζν _
    gcongr
  have hsum_ζ_shift : Summable (fun l : ℕ ↦ √(SE M ((2 : ℝ)⁻¹ ^ (i + l)) α) *
      √(((2 : ℝ)⁻¹ ^ (i + l)) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ (i + l)) ζ ζ)) := by
    simpa only [add_comm i] using (summable_nat_add_iff i).mpr hsum_ζ
  have hboundN_fin : ∀ N : ℕ,
      ∫ p, |L i p| ∂ζ ≤
        (∫ p, |L (i + N) p| ∂ζ) +
          ∑ l ∈ Finset.range N, ∫ p, |L (i + l + 1) p - L (i + l) p| ∂ζ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep1 : ∫ p, |L (i + N) p| ∂ζ ≤
          (∫ p, |L (i + (N + 1)) p| ∂ζ) + ∫ p, |L (i + N + 1) p - L (i + N) p| ∂ζ := by
        have hpt : ∀ p, |L (i + N) p| ≤
            |L (i + (N + 1)) p| + |L (i + N + 1) p - L (i + N) p| := by
          intro p
          have hsplit : L (i + N) p = L (i + (N + 1)) p - (L (i + N + 1) p - L (i + N) p) := by
            have hidx : i + (N + 1) = i + N + 1 := by omega
            rw [hidx]; ring
          calc |L (i + N) p|
              = |L (i + (N + 1)) p - (L (i + N + 1) p - L (i + N) p)| := congr_arg abs hsplit
            _ ≤ |L (i + (N + 1)) p| + |L (i + N + 1) p - L (i + N) p| := abs_sub _ _
        calc ∫ p, |L (i + N) p| ∂ζ
            ≤ ∫ p, (|L (i + (N + 1)) p| + |L (i + N + 1) p - L (i + N) p|) ∂ζ :=
              integral_mono (integrable_abs (hLint_ζ (i + N)))
                ((integrable_abs (hLint_ζ (i + (N + 1)))).add
                  (integrable_abs ((hLint_ζ (i + N + 1)).sub (hLint_ζ (i + N))))) hpt
          _ = (∫ p, |L (i + (N + 1)) p| ∂ζ) + ∫ p, |L (i + N + 1) p - L (i + N) p| ∂ζ :=
              integral_add (integrable_abs (hLint_ζ (i + (N + 1))))
                (integrable_abs ((hLint_ζ (i + N + 1)).sub (hLint_ζ (i + N))))
      linarith
  have hboundN : ∀ N : ℕ,
      ∫ p, |L i p| ∂ζ ≤
        (∫ p, |L (i + N) p| ∂ζ) +
          C * ∑' l : ℕ, √(SE M ((2 : ℝ)⁻¹ ^ (i + l)) α) *
            √(((2 : ℝ)⁻¹ ^ (i + l)) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ (i + l)) ζ ζ) := by
    intro N
    calc ∫ p, |L i p| ∂ζ
        ≤ (∫ p, |L (i + N) p| ∂ζ) +
            ∑ l ∈ Finset.range N, ∫ p, |L (i + l + 1) p - L (i + l) p| ∂ζ := hboundN_fin N
      _ ≤ (∫ p, |L (i + N) p| ∂ζ) +
            ∑ l ∈ Finset.range N, C * (√(SE M ((2 : ℝ)⁻¹ ^ (i + l)) α) *
              √(((2 : ℝ)⁻¹ ^ (i + l)) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ (i + l)) ζ ζ)) := by
          gcongr with l _
          have ht_succ : (2 : ℝ)⁻¹ ^ (i + l + 1) = (2 : ℝ)⁻¹ ^ (i + l) / 2 := by
            rw [pow_succ, div_eq_mul_inv]
          dsimp only [L]
          rw [ht_succ]
          simpa only [mul_assoc] using hdiff α ζ ((2 : ℝ)⁻¹ ^ (i + l)) (by positivity)
      _ ≤ (∫ p, |L (i + N) p| ∂ζ) +
            C * ∑' l : ℕ, √(SE M ((2 : ℝ)⁻¹ ^ (i + l)) α) *
              √(((2 : ℝ)⁻¹ ^ (i + l)) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ (i + l)) ζ ζ) := by
          rw [← Finset.mul_sum]
          gcongr
          exact hsum_ζ_shift.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  have hL_ζ_zero_shift : Tendsto (fun N : ℕ ↦ ∫ p, |L (i + N) p| ∂ζ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_comm i] using hL_ζ_zero.comp (tendsto_add_atTop_nat i)
  have htend_rhs : Tendsto (fun N : ℕ ↦
      (∫ p, |L (i + N) p| ∂ζ) +
        C * ∑' l : ℕ, √(SE M ((2 : ℝ)⁻¹ ^ (i + l)) α) *
          √(((2 : ℝ)⁻¹ ^ (i + l)) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ (i + l)) ζ ζ))
      atTop (𝓝 (0 + C * ∑' l : ℕ, √(SE M ((2 : ℝ)⁻¹ ^ (i + l)) α) *
        √(((2 : ℝ)⁻¹ ^ (i + l)) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ (i + l)) ζ ζ))) :=
    hL_ζ_zero_shift.add tendsto_const_nhds
  rw [zero_add] at htend_rhs
  exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hboundN)

end KPlane
