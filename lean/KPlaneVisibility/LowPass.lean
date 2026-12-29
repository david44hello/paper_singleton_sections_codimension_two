-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LowPassDefs
public import KPlaneVisibility.Annulus

/-!
# Estimates for the low passes

Cauchy--Schwarz on frequency annuli, smoothness, and convergence after mollification.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-! ### The cutoff -/

private lemma lp_ns (s : ℝ) (ξ : E m) : ‖s • ξ‖ ^ 2 = s ^ 2 * ‖ξ‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private lemma lp_cut_nn (ξ : E m) : 0 ≤ cutoff ξ := Real.smoothTransition.nonneg _

private lemma lp_cut_le (ξ : E m) : cutoff ξ ≤ 1 := Real.smoothTransition.le_one _

private lemma lp_cut_one {ξ : E m} (h : ‖ξ‖ ^ 2 ≤ 1) : cutoff ξ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma lp_cut_zero {ξ : E m} (h : 2 ≤ ‖ξ‖ ^ 2) : cutoff ξ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma lp_cut_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoff : E m → ℝ) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ξ : E m ↦ (2 : ℝ) - ‖ξ‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  exact Real.smoothTransition.contDiff.comp h

private lemma lp_cut_cont : Continuous (cutoff : E m → ℝ) := lp_cut_smooth.continuous

private lemma lp_cut_hcs : HasCompactSupport (cutoff : E m → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E m) 2) fun x hx ↦ ?_
  have hx' : 2 < ‖x‖ := by simpa using hx
  exact lp_cut_zero (by nlinarith)

private lemma lp_cut_int : Integrable (cutoff : E m → ℝ) :=
  lp_cut_cont.integrable_of_hasCompactSupport lp_cut_hcs

/-! ### General facts on integrals -/

private lemma lp_re {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : Integrable f μ) : ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re := by
  have h := integral_re (𝕜 := ℂ) hf
  exact h

private lemma lp_ne (x : ℝ) : ‖Complex.exp (-(x : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma lp_cs {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable (fun a ↦ f a ^ 2) μ) (hg : Integrable (fun a ↦ g a ^ 2) μ)
    (hfg : Integrable (fun a ↦ f a * g a) μ) :
    ∫ a, f a * g a ∂μ ≤ √(∫ a, f a ^ 2 ∂μ) * √(∫ a, g a ^ 2 ∂μ) := by
  have h : ∀ x : ℝ, 0 ≤ (∫ a, f a ^ 2 ∂μ) * (x * x) + (2 * ∫ a, f a * g a ∂μ) * x
      + ∫ a, g a ^ 2 ∂μ := by
    intro x
    have i1 : Integrable (fun a ↦ (x * x) * f a ^ 2) μ := hf.const_mul _
    have i2 : Integrable (fun a ↦ (2 * x) * (f a * g a)) μ := hfg.const_mul _
    have i3 : Integrable (fun a ↦ (2 * x) * (f a * g a) + g a ^ 2) μ := i2.add hg
    have e : ∫ a, (f a * x + g a) ^ 2 ∂μ = (∫ a, f a ^ 2 ∂μ) * (x * x)
        + (2 * ∫ a, f a * g a ∂μ) * x + ∫ a, g a ^ 2 ∂μ := by
      have e1 : (fun a ↦ (f a * x + g a) ^ 2)
          = fun a ↦ (x * x) * f a ^ 2 + ((2 * x) * (f a * g a) + g a ^ 2) := by
        funext a
        ring
      rw [e1, integral_add i1 i3, integral_add i2 hg, integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg fun a ↦ sq_nonneg _
  have d := discrim_le_zero h
  unfold discrim at d
  have h2 : (∫ a, f a * g a ∂μ) ^ 2 ≤ (∫ a, f a ^ 2 ∂μ) * ∫ a, g a ^ 2 ∂μ := by nlinarith [d]
  calc ∫ a, f a * g a ∂μ ≤ |∫ a, f a * g a ∂μ| := le_abs_self _
    _ ≤ √((∫ a, f a ^ 2 ∂μ) * ∫ a, g a ^ 2 ∂μ) := Real.abs_le_sqrt h2
    _ = _ := Real.sqrt_mul (integral_nonneg fun a ↦ sq_nonneg _) _

/-! ### Gaussian weights -/

private lemma lp_gauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : E m ↦ Real.exp (-b * ‖ξ‖ ^ 2)) := by
  have hb' : 0 < ((b : ℂ)).re := by simpa using hb
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E m) hb' 0 0).norm
  refine h.congr (ae_of_all _ fun ξ ↦ ?_)
  have e : -(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E m) ξ : ℝ) : ℂ)
      = ((-b * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  show ‖Complex.exp (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E m) ξ : ℝ) : ℂ))‖ = _
  rw [e, Complex.norm_exp, Complex.ofReal_re]

private lemma lp_poly (n : ℕ) {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    y ^ n * Real.exp (-a * y) ≤
      (n.factorial : ℝ) * (2 / a) ^ n * Real.exp (-(a / 2) * y) := by
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have h1 : (a / 2 * y) ^ n ≤ (n.factorial : ℝ) * Real.exp (a / 2 * y) := by
    have h := Real.pow_div_factorial_le_exp (x := a / 2 * y) (hx := by positivity) (n := n)
    rw [div_le_iff₀ hf] at h
    linarith
  have h2 : y ^ n = (2 / a) ^ n * (a / 2 * y) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h3 : Real.exp (-a * y) = Real.exp (-(a / 2) * y) * Real.exp (-(a / 2) * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (a / 2 * y) * Real.exp (-(a / 2) * y) = 1 := by
    rw [← Real.exp_add, show a / 2 * y + -(a / 2) * y = 0 by ring, Real.exp_zero]
  have h5 : 0 ≤ (2 / a) ^ n * Real.exp (-(a / 2) * y) * Real.exp (-(a / 2) * y) := by positivity
  calc y ^ n * Real.exp (-a * y)
      = (a / 2 * y) ^ n *
          ((2 / a) ^ n * Real.exp (-(a / 2) * y) * Real.exp (-(a / 2) * y)) := by
        rw [h2, h3]
        ring
    _ ≤ ((n.factorial : ℝ) * Real.exp (a / 2 * y)) *
          ((2 / a) ^ n * Real.exp (-(a / 2) * y) * Real.exp (-(a / 2) * y)) :=
        mul_le_mul_of_nonneg_right h1 h5
    _ = (n.factorial : ℝ) * (2 / a) ^ n * Real.exp (-(a / 2) * y) *
          (Real.exp (a / 2 * y) * Real.exp (-(a / 2) * y)) := by ring
    _ = _ := by rw [h4, mul_one]

private lemma lp_F_int (α : Measure (E m)) [IsFiniteMeasure α] (n : ℕ) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) :
    Integrable (fun ξ : E m ↦ ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ n *
      Real.exp (-a * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
  have hg := (lp_gauss (m := m) (b := a / 4 * t ^ 2) (by positivity)).const_mul
    (α.real univ ^ 2 * ((n.factorial : ℝ) * (2 / (a / 2)) ^ n))
  refine hg.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · have m1 : Measurable (fun ξ : E m ↦ ‖charFun α ξ‖ ^ 2) := measurable_charFun.norm.pow_const 2
    have m2 : Measurable (fun ξ : E m ↦ (t ^ 2 * ‖ξ‖ ^ 2) ^ n) :=
      Continuous.measurable (by fun_prop)
    have m3 : Measurable (fun ξ : E m ↦ Real.exp (-a * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) :=
      Continuous.measurable (by fun_prop)
    exact ((m1.mul m2).mul m3).aestronglyMeasurable
  · have h1 : ‖charFun α ξ‖ ^ 2 ≤ α.real univ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2
    have h2 := lp_poly n (a := a / 2) (y := t ^ 2 * ‖ξ‖ ^ 2) (by positivity) (by positivity)
    have e1 : Real.exp (-a * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
        = Real.exp (-(a / 2) * (t ^ 2 * ‖ξ‖ ^ 2)) := by
      congr 1
      ring
    have e2 : Real.exp (-(a / 2 / 2) * (t ^ 2 * ‖ξ‖ ^ 2))
        = Real.exp (-(a / 4 * t ^ 2) * ‖ξ‖ ^ 2) := by
      congr 1
      ring
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ n * Real.exp (-a * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
        = ‖charFun α ξ‖ ^ 2 *
            ((t ^ 2 * ‖ξ‖ ^ 2) ^ n * Real.exp (-(a / 2) * (t ^ 2 * ‖ξ‖ ^ 2))) := by
          rw [e1, mul_assoc]
      _ ≤ α.real univ ^ 2 * ((n.factorial : ℝ) * (2 / (a / 2)) ^ n *
            Real.exp (-(a / 2 / 2) * (t ^ 2 * ‖ξ‖ ^ 2))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by
          rw [e2]
          ring

private lemma lp_gE (β : Measure (E m)) [IsFiniteMeasure β] {t : ℝ} (ht : 0 < t) :
    ∫ ξ : E m, ‖charFun β ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)
      = (2 * Real.pi) ^ ((m : ℝ) / 2) * (t ^ (-(m : ℝ)) * gE t β β) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h := J_eq_fourier β β ht
  have e : ∫ ξ : E m, charFun β ξ * (starRingEnd ℂ) (charFun β ξ) *
        (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)
      = ((∫ ξ : E m, ‖charFun β ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) := by
    refine Eq.trans ?_ (integral_complex_ofReal
      (f := fun ξ : E m ↦ ‖charFun β ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)))
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [e] at h
  have h' : J t β β = (2 * Real.pi) ^ (-(m : ℝ) / 2) *
      ∫ ξ : E m, ‖charFun β ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) :=
    Complex.ofReal_injective (by rw [h, Complex.ofReal_mul])
  change _ = (2 * Real.pi) ^ ((m : ℝ) / 2) * J t β β
  rw [h', ← mul_assoc, ← Real.rpow_add hpi, show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring,
    Real.rpow_zero, one_mul]

/-! ### Fourier multipliers applied to a measure -/

/-- The multiplier `w` applied to `α`, without the constant. -/
private noncomputable def lpT (w : E m → ℂ) (α : Measure (E m)) (p : E m) : ℝ :=
  ∫ ξ : E m, (w ξ * (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re

private lemma lp_bd (w : ℂ) (α : Measure (E m)) [IsFiniteMeasure α] (p ξ : E m) :
    ‖(w * (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re‖
      ≤ α.real univ * ‖w‖ := by
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, lp_ne, mul_one]
  exact (mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_right (norm_charFun_le ξ) (norm_nonneg _))

private lemma lp_meas2 {w : E m → ℂ} (hw : Measurable w) (α : Measure (E m)) [IsFiniteMeasure α] :
    Measurable (fun z : E m × E m ↦
      (w z.2 * (charFun α z.2 *
        Complex.exp (-((inner ℝ z.1 z.2 : ℝ) : ℂ) * Complex.I))).re) := by
  have m1 : Measurable (fun z : E m × E m ↦ w z.2) := hw.comp measurable_snd
  have m2 : Measurable (fun z : E m × E m ↦ charFun α z.2) :=
    measurable_charFun.comp measurable_snd
  have m3 : Measurable (fun z : E m × E m ↦
      Complex.exp (-((inner ℝ z.1 z.2 : ℝ) : ℂ) * Complex.I)) :=
    Continuous.measurable (by fun_prop)
  exact Complex.measurable_re.comp (m1.mul (m2.mul m3))

private lemma lp_meas1 {w : E m → ℂ} (hw : Measurable w) (α : Measure (E m)) [IsFiniteMeasure α]
    (p : E m) : Measurable (fun ξ : E m ↦
      (w ξ * (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re) := by
  have h : Measurable (fun ξ : E m ↦ (p, ξ)) := measurable_const.prodMk measurable_id
  exact (lp_meas2 hw α).comp h

private lemma lp_int1 {w : E m → ℂ} (hw : Measurable w) (hwi : Integrable w)
    (α : Measure (E m)) [IsFiniteMeasure α] (p : E m) : Integrable (fun ξ : E m ↦
      (w ξ * (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re) :=
  (hwi.norm.const_mul (α.real univ)).mono' (lp_meas1 hw α p).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ lp_bd (w ξ) α p ξ)

private lemma lpT_meas {w : E m → ℂ} (hw : Measurable w) (α : Measure (E m)) [IsFiniteMeasure α] :
    Measurable (lpT w α) := by
  have h := MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := (volume : Measure (E m)))
    (f := fun p ξ : E m ↦
      (w ξ * (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re)
    (lp_meas2 hw α).stronglyMeasurable
  exact h.measurable

private lemma lpT_int {w : E m → ℂ} (hw : Measurable w) (hwi : Integrable w)
    (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    Integrable (lpT w α) β := by
  refine Integrable.of_bound (lpT_meas hw α).aestronglyMeasurable
    (∫ ξ : E m, α.real univ * ‖w ξ‖) (ae_of_all _ fun p ↦ ?_)
  exact norm_integral_le_of_norm_le (hwi.norm.const_mul (α.real univ))
    (ae_of_all _ fun ξ ↦ lp_bd (w ξ) α p ξ)

private lemma lp_pair {w : E m → ℂ} (hw : Measurable w) (hwi : Integrable w)
    (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    ∫ p, lpT w α p ∂β =
      ∫ ξ : E m, (w ξ * (charFun α ξ * (starRingEnd ℂ) (charFun β ξ))).re := by
  have H : Integrable (Function.uncurry fun p ξ : E m ↦
      (w ξ * (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re)
      (β.prod volume) :=
    ((hwi.norm.comp_snd β).const_mul (α.real univ)).mono' (lp_meas2 hw α).aestronglyMeasurable
      (ae_of_all _ fun z ↦ lp_bd (w z.2) α z.1 z.2)
  refine (integral_integral_swap H).trans (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
  have i0 : Integrable (fun p : E m ↦
      Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I)) β :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun p ↦ (lp_ne _).le)
  have i1 : Integrable (fun p : E m ↦ w ξ * (charFun α ξ *
      Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))) β :=
    (i0.const_mul (charFun α ξ)).const_mul (w ξ)
  have e0 : ∫ p : E m, Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I) ∂β
      = (starRingEnd ℂ) (charFun β ξ) := by
    rw [← charFun_neg, charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [inner_neg_right, Complex.ofReal_neg]
  show ∫ p : E m, (w ξ * (charFun α ξ *
      Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re ∂β = _
  rw [lp_re i1, integral_const_mul, integral_const_mul, e0]

/-! ### Cauchy--Schwarz on the annulus -/

private lemma lp_core (m M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] (t : ℝ), 0 < t →
      ∀ w : E m → ℂ, Measurable w → Integrable w → (∀ ξ, ‖w ξ‖ ≤ 1) →
        (∀ ξ, w ξ ≠ 0 → 1 ≤ t ^ 2 * ‖ξ‖ ^ 2 ∧ t ^ 2 * ‖ξ‖ ^ 2 ≤ 8) →
          |∫ p, lpT w α p ∂β| ≤ C * √(SE M t α) * √(t ^ (-(m : ℝ)) * gE t β β) := by
  refine ⟨Real.exp 4 * √((2 * Real.pi) ^ ((m : ℝ) / 2)), by positivity, ?_⟩
  intro α β _ _ t ht w hw hwi hw1 hws
  have hc : (0 : ℝ) < (4 : ℝ)⁻¹ ^ M := by positivity
  have hc1 : (4 : ℝ)⁻¹ ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨f, hf⟩ : ∃ f : E m → ℝ, ∀ ξ, f ξ = ‖charFun α ξ‖ * (t ^ 2 * ‖ξ‖ ^ 2) ^ M *
      Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 4) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : E m → ℝ, ∀ ξ, g ξ = ‖charFun β ξ‖ *
      Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 4) := ⟨_, fun _ ↦ rfl⟩
  have hexp : ∀ x : ℝ, Real.exp (x / 4) ^ 2 = Real.exp (x / 2) := by
    intro x
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hf2 : ∀ ξ, f ξ ^ 2 = ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
      Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
    intro ξ
    have e : ((t ^ 2 * ‖ξ‖ ^ 2) ^ M) ^ 2 = (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) := by
      rw [mul_comm 2 M]
      exact (pow_mul _ _ _).symm
    rw [hf, mul_pow, mul_pow, hexp, e]
  have hg2 : ∀ ξ, g ξ ^ 2 = ‖charFun β ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
    intro ξ
    rw [hg, mul_pow, hexp]
  have hfn : ∀ ξ, 0 ≤ f ξ := by
    intro ξ
    rw [hf]
    positivity
  have hgn : ∀ ξ, 0 ≤ g ξ := by
    intro ξ
    rw [hg]
    positivity
  have hfi : Integrable (fun ξ ↦ f ξ ^ 2) :=
    (lp_F_int α (2 * M) hc ht).congr (ae_of_all _ fun ξ ↦ (hf2 ξ).symm)
  have hgi : Integrable (fun ξ ↦ g ξ ^ 2) := by
    refine (lp_F_int β 0 one_pos ht).congr (ae_of_all _ fun ξ ↦ ?_)
    show ‖charFun β ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ 0 * Real.exp (-1 * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
      = g ξ ^ 2
    rw [hg2, pow_zero, mul_one, neg_one_mul]
  have hfm : Measurable f := by
    have m1 : Measurable (fun ξ : E m ↦ ‖charFun α ξ‖) := measurable_charFun.norm
    have m2 : Measurable (fun ξ : E m ↦ (t ^ 2 * ‖ξ‖ ^ 2) ^ M) :=
      Continuous.measurable (by fun_prop)
    have m3 : Measurable (fun ξ : E m ↦
        Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 4)) :=
      Continuous.measurable (by fun_prop)
    rw [show f = _ from funext hf]
    exact (m1.mul m2).mul m3
  have hgm : Measurable g := by
    have m1 : Measurable (fun ξ : E m ↦ ‖charFun β ξ‖) := measurable_charFun.norm
    have m3 : Measurable (fun ξ : E m ↦ Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 4)) :=
      Continuous.measurable (by fun_prop)
    rw [show g = _ from funext hg]
    exact m1.mul m3
  have hfg : Integrable (fun ξ ↦ f ξ * g ξ) := by
    refine (hfi.add hgi).mono' (hfm.mul hgm).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    show ‖f ξ * g ξ‖ ≤ f ξ ^ 2 + g ξ ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (hfn ξ) (hgn ξ))]
    nlinarith [sq_nonneg (f ξ - g ξ), sq_nonneg (f ξ), sq_nonneg (g ξ)]
  have hpt : ∀ ξ, ‖(w ξ * (charFun α ξ * (starRingEnd ℂ) (charFun β ξ))).re‖
      ≤ Real.exp 4 * (f ξ * g ξ) := by
    intro ξ
    by_cases h0 : w ξ = 0
    · rw [h0, zero_mul, Complex.zero_re, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hfn ξ) (hgn ξ))
    obtain ⟨h1, h8⟩ := hws ξ h0
    have hY : (1 : ℝ) ≤ (t ^ 2 * ‖ξ‖ ^ 2) ^ M := one_le_pow₀ h1
    have hcY : (4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) ≤ 8 := by
      calc (4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) ≤ 1 * (t ^ 2 * ‖ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hc1 (by linarith)
        _ ≤ 8 := by linarith
    have hE : 1 ≤ Real.exp 4 * (Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 4) *
        Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.one_le_exp
      have e : -(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) = -((4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2)) := by
        ring
      rw [e]
      linarith
    have hK : 1 ≤ (t ^ 2 * ‖ξ‖ ^ 2) ^ M * (Real.exp 4 *
        (Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 4) *
          Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 4))) := one_le_mul_of_one_le_of_one_le hY hE
    have hab : 0 ≤ ‖charFun α ξ‖ * ‖charFun β ξ‖ := by positivity
    rw [Real.norm_eq_abs]
    calc |(w ξ * (charFun α ξ * (starRingEnd ℂ) (charFun β ξ))).re|
        ≤ ‖w ξ * (charFun α ξ * (starRingEnd ℂ) (charFun β ξ))‖ := Complex.abs_re_le_norm _
      _ = ‖w ξ‖ * (‖charFun α ξ‖ * ‖charFun β ξ‖) := by
          rw [norm_mul, norm_mul, RCLike.norm_conj]
      _ ≤ 1 * (‖charFun α ξ‖ * ‖charFun β ξ‖) := mul_le_mul_of_nonneg_right (hw1 ξ) hab
      _ = (‖charFun α ξ‖ * ‖charFun β ξ‖) * 1 := by ring
      _ ≤ (‖charFun α ξ‖ * ‖charFun β ξ‖) * ((t ^ 2 * ‖ξ‖ ^ 2) ^ M * (Real.exp 4 *
            (Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 4) *
              Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 4)))) := mul_le_mul_of_nonneg_left hK hab
      _ = Real.exp 4 * (f ξ * g ξ) := by
          rw [hf, hg]
          ring
  have hA : ∫ ξ, f ξ ^ 2 = SE M t α := integral_congr_ae (ae_of_all _ hf2)
  have hB : ∫ ξ, g ξ ^ 2 = (2 * Real.pi) ^ ((m : ℝ) / 2) * (t ^ (-(m : ℝ)) * gE t β β) :=
    (integral_congr_ae (ae_of_all _ hg2)).trans (lp_gE β ht)
  have hcs := lp_cs hfi hgi hfg
  have hP : (0 : ℝ) ≤ (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  rw [hA, hB, Real.sqrt_mul hP] at hcs
  rw [lp_pair hw hwi α β, ← Real.norm_eq_abs]
  calc ‖∫ ξ : E m, (w ξ * (charFun α ξ * (starRingEnd ℂ) (charFun β ξ))).re‖
      ≤ ∫ ξ, Real.exp 4 * (f ξ * g ξ) :=
        norm_integral_le_of_norm_le (hfg.const_mul _) (ae_of_all _ hpt)
    _ = Real.exp 4 * ∫ ξ, f ξ * g ξ := integral_const_mul _ _
    _ ≤ Real.exp 4 * (√(SE M t α) * (√((2 * Real.pi) ^ ((m : ℝ) / 2)) *
          √(t ^ (-(m : ℝ)) * gE t β β))) :=
        mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
    _ = _ := by ring

/-! ### Restricting a measure lowers the Gaussian pairing -/

private lemma lp_ker_le (t : ℝ) (x y : E m) : Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma lp_ker_int1 (t : ℝ) (x : E m) (ν : Measure (E m)) [IsFiniteMeasure ν] :
    Integrable (fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ν := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact lp_ker_le t x y

private lemma lp_ker_int2 (t : ℝ) (μ ν : Measure (E m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) μ := by
  have h : Integrable (fun z : E m × E m ↦ Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * t ^ 2)))
      (μ.prod ν) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact lp_ker_le t z.1 z.2
  exact h.integral_prod_left

private lemma lp_gE_restrict (t : ℝ) (ζ : Measure (E m)) [IsFiniteMeasure ζ] (S : Set (E m)) :
    gE t (ζ.restrict S) (ζ.restrict S) ≤ gE t ζ ζ := by
  have h1 : gE t (ζ.restrict S) (ζ.restrict S)
      ≤ ∫ x in S, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ζ ∂ζ := by
    refine integral_mono (lp_ker_int2 t (ζ.restrict S) (ζ.restrict S))
      (lp_ker_int2 t (ζ.restrict S) ζ) fun x ↦ ?_
    exact setIntegral_le_integral (lp_ker_int1 t x ζ) (ae_of_all _ fun y ↦ (Real.exp_pos _).le)
  refine h1.trans ?_
  exact setIntegral_le_integral (lp_ker_int2 t ζ ζ)
    (ae_of_all _ fun x ↦ integral_nonneg fun y ↦ (Real.exp_pos _).le)

private lemma lp_abs (m M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (α ζ : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure ζ] (t : ℝ), 0 < t →
      ∀ w : E m → ℂ, Measurable w → Integrable w → (∀ ξ, ‖w ξ‖ ≤ 1) →
        (∀ ξ, w ξ ≠ 0 → 1 ≤ t ^ 2 * ‖ξ‖ ^ 2 ∧ t ^ 2 * ‖ξ‖ ^ 2 ≤ 8) →
          ∫ p, |lpT w α p| ∂ζ ≤ C * √(SE M t α) * √(t ^ (-(m : ℝ)) * gE t ζ ζ) := by
  obtain ⟨C, hC, hcore⟩ := lp_core m M
  refine ⟨2 * C, by positivity, ?_⟩
  intro α ζ _ _ t ht w hw hwi hw1 hws
  have hD := lpT_meas hw α
  have hDi := lpT_int hw hwi α ζ
  have hS : MeasurableSet {p : E m | 0 ≤ lpT w α p} := measurableSet_le measurable_const hD
  obtain ⟨S, hSm, hmem⟩ : ∃ S : Set (E m), MeasurableSet S ∧ ∀ p, p ∈ S ↔ 0 ≤ lpT w α p :=
    ⟨_, hS, fun p ↦ by first | exact Iff.rfl | simp⟩
  have key : ∀ U : Set (E m), |∫ p in U, lpT w α p ∂ζ|
      ≤ C * √(SE M t α) * √(t ^ (-(m : ℝ)) * gE t ζ ζ) := by
    intro U
    refine (hcore α (ζ.restrict U) t ht w hw hwi hw1 hws).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (lp_gE_restrict t ζ U) (Real.rpow_nonneg ht.le _)
  have e1 : ∫ p in S, |lpT w α p| ∂ζ = ∫ p in S, lpT w α p ∂ζ :=
    setIntegral_congr_fun hSm fun p hp ↦ abs_of_nonneg ((hmem p).1 hp)
  have e2 : ∫ p in Sᶜ, |lpT w α p| ∂ζ = -∫ p in Sᶜ, lpT w α p ∂ζ := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hSm.compl fun p hp ↦
      abs_of_nonpos (not_le.1 fun h ↦ (mem_compl_iff S p).1 hp ((hmem p).2 h)).le
  have e3 := integral_add_compl hSm hDi.abs
  rw [← e3, e1, e2]
  have k1 := (le_abs_self _).trans (key S)
  have k2 := (neg_le_abs _).trans (key Sᶜ)
  calc _ ≤ C * √(SE M t α) * √(t ^ (-(m : ℝ)) * gE t ζ ζ)
        + C * √(SE M t α) * √(t ^ (-(m : ℝ)) * gE t ζ ζ) := add_le_add k1 k2
    _ = _ := by ring
/-! ### Low passes as multipliers -/

private lemma lp_cutc_meas (t : ℝ) : Measurable (fun ξ : E m ↦ (cutoff (t • ξ) : ℂ)) :=
  (Complex.continuous_ofReal.comp (lp_cut_cont.comp (continuous_const_smul t))).measurable

private lemma lp_cutc_int {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E m ↦ (cutoff (t • ξ) : ℂ)) :=
  (lp_cut_int.comp_smul ht.ne').ofReal

private lemma lp_lowPass (t : ℝ) (α : Measure (E m)) (p : E m) :
    lowPass t α p = (2 * Real.pi) ^ (-(m : ℝ)) * lpT (fun ξ ↦ (cutoff (t • ξ) : ℂ)) α p := by
  unfold lowPass lpT
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  exact (Complex.re_ofReal_mul _ _).symm

/-- The multiplier of the difference of two consecutive low passes. -/
private noncomputable def lpW (t : ℝ) (ξ : E m) : ℂ :=
  (cutoff ((t / 2) • ξ) : ℂ) - (cutoff (t • ξ) : ℂ)

private lemma lpW_meas (t : ℝ) : Measurable (lpW t : E m → ℂ) :=
  (lp_cutc_meas (t / 2)).sub (lp_cutc_meas t)

private lemma lpW_int {t : ℝ} (ht : 0 < t) : Integrable (lpW t : E m → ℂ) :=
  (lp_cutc_int (half_pos ht)).sub (lp_cutc_int ht)

private lemma lpW_le (t : ℝ) (ξ : E m) : ‖lpW t ξ‖ ≤ 1 := by
  unfold lpW
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 := lp_cut_nn ((t / 2) • ξ)
  have h2 := lp_cut_le ((t / 2) • ξ)
  have h3 := lp_cut_nn (t • ξ)
  have h4 := lp_cut_le (t • ξ)
  constructor <;> linarith

private lemma lpW_supp (t : ℝ) (ξ : E m) (h : lpW t ξ ≠ 0) :
    1 ≤ t ^ 2 * ‖ξ‖ ^ 2 ∧ t ^ 2 * ‖ξ‖ ^ 2 ≤ 8 := by
  have e2 : (t / 2) ^ 2 * ‖ξ‖ ^ 2 = t ^ 2 * ‖ξ‖ ^ 2 / 4 := by ring
  have hn : 0 ≤ t ^ 2 * ‖ξ‖ ^ 2 := by positivity
  constructor
  · by_contra hlt
    have hlt' := not_le.1 hlt
    apply h
    unfold lpW
    rw [lp_cut_one (ξ := (t / 2) • ξ) (by rw [lp_ns, e2]; linarith),
      lp_cut_one (ξ := t • ξ) (by rw [lp_ns]; linarith), sub_self]
  · by_contra hlt
    have hlt' := not_le.1 hlt
    apply h
    unfold lpW
    rw [lp_cut_zero (ξ := (t / 2) • ξ) (by rw [lp_ns, e2]; linarith),
      lp_cut_zero (ξ := t • ξ) (by rw [lp_ns]; linarith), sub_self]

private lemma lp_diff (α : Measure (E m)) [IsFiniteMeasure α] {t : ℝ} (ht : 0 < t) (p : E m) :
    lowPass (t / 2) α p - lowPass t α p = (2 * Real.pi) ^ (-(m : ℝ)) * lpT (lpW t) α p := by
  rw [lp_lowPass, lp_lowPass, ← mul_sub]
  congr 1
  unfold lpT
  rw [← integral_sub (lp_int1 (lp_cutc_meas (t / 2)) (lp_cutc_int (half_pos ht)) α p)
    (lp_int1 (lp_cutc_meas t) (lp_cutc_int ht) α p)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [lpW, sub_mul, Complex.sub_re]

/-! ### The bump function and its Fourier transform -/

private lemma lp_bump_nn {r : ℝ} (hr : 0 < r) (y : E m) : 0 ≤ bump r y :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (lp_cut_nn _))
    (integral_nonneg fun ξ ↦ lp_cut_nn ξ)

private lemma lp_bump_smooth (r : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump r : E m → ℝ) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E m ↦ cutoff (r⁻¹ • y)) :=
    lp_cut_smooth.comp (contDiff_const_smul r⁻¹)
  exact (contDiff_const.mul h).div_const _

private lemma lp_bump_cont (r : ℝ) : Continuous (bump r : E m → ℝ) :=
  (lp_bump_smooth r).continuous

private lemma lp_bump_int {r : ℝ} (hr : 0 < r) : Integrable (bump r : E m → ℝ) :=
  ((lp_cut_int.comp_smul (inv_ne_zero hr.ne')).const_mul _).div_const _

private lemma lp_bump_zero {r : ℝ} (hr : 0 < r) {y : E m} (hy : 2 * r < ‖y‖) : bump r y = 0 := by
  have h : cutoff (r⁻¹ • y) = 0 := by
    apply lp_cut_zero
    have h2 : 2 < ‖r⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div, lt_div_iff₀ hr]
      exact hy
    nlinarith
  unfold bump
  rw [h, mul_zero, zero_div]

private lemma lp_bump_one {r : ℝ} (hr : 0 < r) : ∫ y : E m, bump r y ≤ 1 := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E m))
    (cutoff : E m → ℝ) hr.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
  have hrm : r ^ m ≠ 0 := (pow_pos hr m).ne'
  have e : ∫ y : E m, bump r y = (∫ ξ : E m, cutoff ξ) / ∫ ξ : E m, cutoff ξ := by
    simp only [bump]
    rw [integral_div, integral_const_mul, h, Real.rpow_neg hr.le, Real.rpow_natCast,
      inv_mul_cancel_left₀ hrm]
  rw [e]
  exact div_self_le_one _

/-- The Fourier transform of the bump function. -/
private noncomputable def lpB (r : ℝ) (ξ : E m) : ℂ :=
  ∫ z : E m, (bump r z : ℂ) * Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)

private lemma lpB_int1 {r : ℝ} (hr : 0 < r) (ξ : E m) : Integrable (fun z : E m ↦
    (bump r z : ℂ) * Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)) := by
  have c1 : Continuous (fun z : E m ↦ (bump r z : ℂ)) :=
    Complex.continuous_ofReal.comp (lp_bump_cont r)
  have c2 : Continuous (fun z : E m ↦ Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  refine (lp_bump_int hr).norm.mono' (c1.mul c2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma lpB_le {r : ℝ} (hr : 0 < r) (ξ : E m) : ‖lpB r ξ‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le (lp_bump_int hr) (ae_of_all _ fun z ↦ ?_)).trans
    (lp_bump_one hr)
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (lp_bump_nn hr z)]

private lemma lpB_meas (r : ℝ) : Measurable (lpB r : E m → ℂ) := by
  have c1 : Continuous (fun z : E m × E m ↦ (bump r z.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((lp_bump_cont r).comp continuous_snd)
  have c2 : Continuous (fun z : E m × E m ↦
      Complex.exp (((inner ℝ z.2 z.1 : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have h := MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := (volume : Measure (E m)))
    (f := fun ξ z : E m ↦
      (bump r z : ℂ) * Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I))
    (c1.mul c2).measurable.stronglyMeasurable
  exact h.measurable

/-- Mollifying multiplies the Fourier side by `lpB`. -/
private lemma lp_moll {r : ℝ} (hr : 0 < r) {w : E m → ℂ} (hw : Measurable w) (hwi : Integrable w)
    (α : Measure (E m)) [IsFiniteMeasure α] (c : ℝ) (p : E m) :
    moll r (fun q ↦ c * lpT w α q) p = c * lpT (fun ξ ↦ w ξ * lpB r ξ) α p := by
  have s1 : moll r (fun q ↦ c * lpT w α q) p
      = ∫ z : E m, bump r z * (c * lpT w α (p - z)) := by
    have h := integral_sub_left_eq_self
      (fun z : E m ↦ bump r z * (c * lpT w α (p - z))) volume p
    simp only [sub_sub_cancel] at h
    exact h
  have s2 : ∀ z : E m, bump r z * (c * lpT w α (p - z)) = c * ∫ ξ : E m, bump r z *
      (w ξ * (charFun α ξ *
        Complex.exp (-((inner ℝ (p - z) ξ : ℝ) : ℂ) * Complex.I))).re := by
    intro z
    rw [integral_const_mul]
    unfold lpT
    ring
  have H : Integrable (Function.uncurry fun z ξ : E m ↦ bump r z *
      (w ξ * (charFun α ξ *
        Complex.exp (-((inner ℝ (p - z) ξ : ℝ) : ℂ) * Complex.I))).re)
      ((volume : Measure (E m)).prod volume) := by
    have m1 : Measurable (fun z : E m × E m ↦ bump r z.1) :=
      (lp_bump_cont r).measurable.comp measurable_fst
    have m2 := (lp_meas2 hw α).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd :
        Measurable fun z : E m × E m ↦ (p - z.1, z.2))
    refine ((lp_bump_int hr).norm.mul_prod (hwi.norm.const_mul (α.real univ))).mono'
      (m1.mul m2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    exact (norm_mul (bump r z.1) _).le.trans
      (mul_le_mul_of_nonneg_left (lp_bd (w z.2) α (p - z.1) z.2) (norm_nonneg _))
  rw [s1, integral_congr_ae (ae_of_all _ s2), integral_const_mul]
  congr 1
  refine (integral_integral_swap H).trans (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
  have e : ∀ z : E m, bump r z * (w ξ * (charFun α ξ *
        Complex.exp (-((inner ℝ (p - z) ξ : ℝ) : ℂ) * Complex.I))).re
      = ((w ξ * (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))) *
        ((bump r z : ℂ) * Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I))).re := by
    intro z
    have e0 : Complex.exp (-((inner ℝ (p - z) ξ : ℝ) : ℂ) * Complex.I)
        = Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, inner_sub_left]
      congr 1
      push_cast
      ring
    rw [← Complex.re_ofReal_mul, e0]
    congr 1
    ring
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  rw [lp_re ((lpB_int1 hr ξ).const_mul _), integral_const_mul]
  show ((w ξ * (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))) *
    lpB r ξ).re = (w ξ * lpB r ξ *
      (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re
  congr 1
  ring

/-! ### Fourier inversion with the angular frequency -/

open scoped FourierTransform SchwartzMap in
private lemma lp_four (f : E m → ℂ) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) :
    Integrable (fun ξ : E m ↦
      ∫ z : E m, f z * Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)) ∧
    ∀ q : E m, ∫ ξ : E m,
      (∫ z : E m, f z * Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-((inner ℝ q ξ : ℝ) : ℂ) * Complex.I)
      = ((2 * Real.pi) ^ m : ℝ) • f q := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hfi : Integrable f := hs.continuous.integrable_of_hasCompactSupport hc
  have hFi : Integrable (𝓕 f) := by
    have h : Integrable (⇑(𝓕 (hc.toSchwartzMap hs) : 𝓢(E m, ℂ))) (volume : Measure (E m)) :=
      SchwartzMap.integrable _
    rw [SchwartzMap.fourier_coe] at h
    exact h
  have hGi : Integrable (𝓕⁻ f) :=
    hFi.comp_neg.congr (ae_of_all _ fun x ↦ (Real.fourierInv_eq_fourier_neg f x).symm)
  have hB : ∀ ξ : E m, ∫ z : E m, f z * Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)
      = 𝓕⁻ f ((2 * Real.pi)⁻¹ • ξ) := by
    intro ξ
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    show f z * Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((2 * Real.pi * inner ℝ z ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ) * Complex.I) • f z
    rw [real_inner_smul_right, mul_inv_cancel_left₀ hpi, smul_eq_mul]
    exact mul_comm _ _
  refine ⟨(hGi.comp_smul (inv_ne_zero hpi)).congr (ae_of_all _ fun ξ ↦ (hB ξ).symm), fun q ↦ ?_⟩
  have e1 : ∀ ξ : E m,
      (∫ z : E m, f z * Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-((inner ℝ q ξ : ℝ) : ℂ) * Complex.I)
      = (fun η : E m ↦ 𝓕⁻ f η *
          Complex.exp (-((2 * Real.pi * inner ℝ q η : ℝ) : ℂ) * Complex.I))
            ((2 * Real.pi)⁻¹ • ξ) := by
    intro ξ
    show _ = 𝓕⁻ f ((2 * Real.pi)⁻¹ • ξ) * Complex.exp
      (-((2 * Real.pi * inner ℝ q ((2 * Real.pi)⁻¹ • ξ) : ℝ) : ℂ) * Complex.I)
    rw [hB, real_inner_smul_right, mul_inv_cancel_left₀ hpi]
  have e2 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E m))
    (fun η : E m ↦ 𝓕⁻ f η *
      Complex.exp (-((2 * Real.pi * inner ℝ q η : ℝ) : ℂ) * Complex.I)) hpi0
  rw [finrank_euclideanSpace_fin] at e2
  have e3 : ∫ η : E m, 𝓕⁻ f η *
      Complex.exp (-((2 * Real.pi * inner ℝ q η : ℝ) : ℂ) * Complex.I) = f q := by
    have h := congrFun (hs.continuous.fourier_fourierInv_eq hfi hFi) q
    rw [Real.fourier_eq'] at h
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun η ↦ ?_)) h
    have hh : -((2 * Real.pi * inner ℝ q η : ℝ) : ℂ) * Complex.I
        = ((-2 * Real.pi * inner ℝ η q : ℝ) : ℂ) * Complex.I := by
      rw [real_inner_comm q η]
      push_cast
      ring
    show 𝓕⁻ f η * Complex.exp (-((2 * Real.pi * inner ℝ q η : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((-2 * Real.pi * inner ℝ η q : ℝ) : ℂ) * Complex.I) • 𝓕⁻ f η
    rw [hh, smul_eq_mul]
    exact mul_comm _ _
  exact (integral_congr_ae (ae_of_all _ e1)).trans
    (e2.trans (congrArg (fun x : ℂ ↦ ((2 * Real.pi) ^ m : ℝ) • x) e3))

private lemma lpB_key {r : ℝ} (hr : 0 < r) : Integrable (lpB r : E m → ℂ) ∧
    ∀ q : E m, ∫ ξ : E m, lpB r ξ * Complex.exp (-((inner ℝ q ξ : ℝ) : ℂ) * Complex.I)
      = ((2 * Real.pi) ^ m : ℝ) • (bump r q : ℂ) := by
  refine lp_four (fun z : E m ↦ (bump r z : ℂ)) (Complex.ofRealCLM.contDiff.comp
    (lp_bump_smooth r)) ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E m) (2 * r)) fun x hx ↦ ?_
  have hx' : 2 * r < ‖x‖ := by simpa using hx
  show (bump r x : ℂ) = 0
  rw [lp_bump_zero hr hx', Complex.ofReal_zero]

private lemma lp_mollM {r : ℝ} (hr : 0 < r) (α : Measure (E m)) [IsFiniteMeasure α] (p : E m) :
    (2 * Real.pi) ^ (-(m : ℝ)) * lpT (lpB r) α p = mollM r α p := by
  obtain ⟨hBi, hBq⟩ := lpB_key (m := m) hr
  have hpi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpim : ((2 * Real.pi) ^ m : ℝ) ≠ 0 := by positivity
  have H : Integrable (Function.uncurry fun ξ x : E m ↦ lpB r ξ *
      Complex.exp (-((inner ℝ (p - x) ξ : ℝ) : ℂ) * Complex.I))
      ((volume : Measure (E m)).prod α) := by
    have m1 : Measurable (fun z : E m × E m ↦ lpB r z.1) := (lpB_meas r).comp measurable_fst
    have m2 : Measurable (fun z : E m × E m ↦
        Complex.exp (-((inner ℝ (p - z.2) z.1 : ℝ) : ℂ) * Complex.I)) :=
      Continuous.measurable (by fun_prop)
    refine (hBi.norm.comp_fst α).mono' (m1.mul m2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    show ‖lpB r z.1 * Complex.exp (-((inner ℝ (p - z.2) z.1 : ℝ) : ℂ) * Complex.I)‖
      ≤ ‖lpB r z.1‖
    rw [norm_mul, lp_ne, mul_one]
  have a : ∀ ξ : E m, lpB r ξ * (charFun α ξ *
        Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))
      = ∫ x, lpB r ξ * Complex.exp (-((inner ℝ (p - x) ξ : ℝ) : ℂ) * Complex.I) ∂α := by
    intro ξ
    rw [integral_const_mul, charFun_apply, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    show Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I)
      = Complex.exp (-((inner ℝ (p - x) ξ : ℝ) : ℂ) * Complex.I)
    rw [← Complex.exp_add, inner_sub_left]
    congr 1
    push_cast
    ring
  have i1 : Integrable (fun ξ : E m ↦ lpB r ξ * (charFun α ξ *
      Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))) :=
    H.integral_prod_left.congr (ae_of_all _ fun ξ ↦ (a ξ).symm)
  have b : ∫ ξ : E m, lpB r ξ * (charFun α ξ *
      Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))
      = (((2 * Real.pi) ^ m * mollM r α p : ℝ) : ℂ) := by
    calc ∫ ξ : E m, lpB r ξ * (charFun α ξ *
          Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))
        = ∫ ξ : E m, ∫ x, lpB r ξ *
            Complex.exp (-((inner ℝ (p - x) ξ : ℝ) : ℂ) * Complex.I) ∂α :=
          integral_congr_ae (ae_of_all _ a)
      _ = ∫ x, (∫ ξ : E m, lpB r ξ *
            Complex.exp (-((inner ℝ (p - x) ξ : ℝ) : ℂ) * Complex.I)) ∂α :=
          integral_integral_swap H
      _ = ∫ x, (((2 * Real.pi) ^ m * bump r (p - x) : ℝ) : ℂ) ∂α := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          refine (hBq (p - x)).trans ?_
          rw [Complex.real_smul, ← Complex.ofReal_mul]
      _ = ((∫ x, (2 * Real.pi) ^ m * bump r (p - x) ∂α : ℝ) : ℂ) := integral_complex_ofReal
      _ = _ := by
          rw [integral_const_mul]
          rfl
  have e : lpT (lpB r) α p = (2 * Real.pi) ^ m * mollM r α p := by
    unfold lpT
    rw [lp_re i1, b, Complex.ofReal_re]
  rw [e, Real.rpow_neg hpi0, Real.rpow_natCast, inv_mul_cancel_left₀ hpim]

/-! ### The theorems -/

/-- One annular piece of the source, integrated in absolute value against a test. -/
theorem lowPass_diff_integral (m M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (α ζ : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure ζ] (t : ℝ), 0 < t →
      ∫ p, |lowPass (t / 2) α p - lowPass t α p| ∂ζ ≤
        C * √(SE M t α) * √(t ^ (-(m : ℝ)) * gE t ζ ζ) := by
  obtain ⟨C, hC, h⟩ := lp_abs m M
  have hc : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(m : ℝ)) := by positivity
  refine ⟨(2 * Real.pi) ^ (-(m : ℝ)) * C, mul_nonneg hc hC, ?_⟩
  intro α ζ _ _ t ht
  have e : ∀ p : E m, |lowPass (t / 2) α p - lowPass t α p|
      = (2 * Real.pi) ^ (-(m : ℝ)) * |lpT (lpW t) α p| := by
    intro p
    rw [lp_diff α ht p, abs_mul, abs_of_nonneg hc]
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (h α ζ t ht (lpW t) (lpW_meas t) (lpW_int ht) (lpW_le t) (lpW_supp t)) hc).trans_eq ?_
  ring

/-- The same bound after a further mollification. -/
theorem moll_lowPass_diff_integral (m M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (α ζ : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure ζ] (t r : ℝ), 0 < t → 0 < r →
      ∫ p, |moll r (fun q ↦ lowPass (t / 2) α q - lowPass t α q) p| ∂ζ ≤
        C * √(SE M t α) * √(t ^ (-(m : ℝ)) * gE t ζ ζ) := by
  obtain ⟨C, hC, h⟩ := lp_abs m M
  have hc : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(m : ℝ)) := by positivity
  refine ⟨(2 * Real.pi) ^ (-(m : ℝ)) * C, mul_nonneg hc hC, ?_⟩
  intro α ζ _ _ t r ht hr
  have e0 : (fun q : E m ↦ lowPass (t / 2) α q - lowPass t α q)
      = fun q ↦ (2 * Real.pi) ^ (-(m : ℝ)) * lpT (lpW t) α q := funext (lp_diff α ht)
  have e : ∀ p : E m, |moll r (fun q ↦ lowPass (t / 2) α q - lowPass t α q) p|
      = (2 * Real.pi) ^ (-(m : ℝ)) * |lpT (fun ξ ↦ lpW t ξ * lpB r ξ) α p| := by
    intro p
    rw [e0, lp_moll hr (lpW_meas t) (lpW_int ht) α _ p, abs_mul, abs_of_nonneg hc]
  have w1 : Measurable (fun ξ : E m ↦ lpW t ξ * lpB r ξ) := (lpW_meas t).mul (lpB_meas r)
  have w2 : ∀ ξ : E m, ‖lpW t ξ * lpB r ξ‖ ≤ ‖lpW t ξ‖ := fun ξ ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (lpB_le hr ξ)
  have w3 : Integrable (fun ξ : E m ↦ lpW t ξ * lpB r ξ) :=
    (lpW_int ht).norm.mono' w1.aestronglyMeasurable (ae_of_all _ w2)
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (h α ζ t ht _ w1 w3 (fun ξ ↦ (w2 ξ).trans (lpW_le t ξ))
      (fun ξ hξ ↦ lpW_supp t ξ (left_ne_zero_of_mul hξ))) hc).trans_eq ?_
  ring

private lemma lp_phi_int (n : ℕ) : Integrable (fun u : E m ↦ ‖u‖ ^ n * cutoff u) :=
  Continuous.integrable_of_hasCompactSupport ((continuous_norm.pow n).mul lp_cut_cont)
    (HasCompactSupport.intro (isCompact_closedBall (0 : E m) 2) fun x hx ↦ by
      have hx' : 2 < ‖x‖ := by simpa using hx
      rw [lp_cut_zero (ξ := x) (by nlinarith), mul_zero])

private lemma lp_phi_eq (n : ℕ) {t : ℝ} (ht : 0 < t) (v : E m) :
    ‖v‖ ^ n * cutoff (t • v) = (t ^ n)⁻¹ * (‖t • v‖ ^ n * cutoff (t • v)) := by
  have h : t ^ n ≠ 0 := (pow_pos ht n).ne'
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_assoc, inv_mul_cancel_left₀ h]

private lemma lp_h_int (α : Measure (E m)) [IsFiniteMeasure α] (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun v : E m ↦ ‖v‖ ^ n * ‖(cutoff (t • v) : ℂ) * charFun α v‖) ∧
    ∫ v : E m, ‖v‖ ^ n * ‖(cutoff (t • v) : ℂ) * charFun α v‖
      ≤ α.real univ * ((t ^ n)⁻¹ * ((t ^ m)⁻¹ * ∫ u : E m, ‖u‖ ^ n * cutoff u)) := by
  have g0 : Integrable (fun v : E m ↦ ‖v‖ ^ n * cutoff (t • v)) :=
    (((lp_phi_int (m := m) n).comp_smul ht.ne').const_mul (t ^ n)⁻¹).congr
      (ae_of_all _ fun v ↦ (lp_phi_eq n ht v).symm)
  have bd : ∀ v : E m, ‖v‖ ^ n * ‖(cutoff (t • v) : ℂ) * charFun α v‖
      ≤ α.real univ * (‖v‖ ^ n * cutoff (t • v)) := by
    intro v
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lp_cut_nn _)]
    have h0 : 0 ≤ ‖v‖ ^ n * cutoff (t • v) := mul_nonneg (by positivity) (lp_cut_nn _)
    calc ‖v‖ ^ n * (cutoff (t • v) * ‖charFun α v‖)
        = ‖charFun α v‖ * (‖v‖ ^ n * cutoff (t • v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (norm_charFun_le v) h0
  have hm : Measurable (fun v : E m ↦ ‖v‖ ^ n * ‖(cutoff (t • v) : ℂ) * charFun α v‖) :=
    (continuous_norm.pow n).measurable.mul ((lp_cutc_meas t).mul measurable_charFun).norm
  have hi : Integrable (fun v : E m ↦ ‖v‖ ^ n * ‖(cutoff (t • v) : ℂ) * charFun α v‖) := by
    refine (g0.const_mul (α.real univ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact bd v
  refine ⟨hi, (integral_mono hi (g0.const_mul (α.real univ)) bd).trans_eq ?_⟩
  have s := Measure.integral_comp_smul_of_nonneg (volume : Measure (E m))
    (fun u : E m ↦ ‖u‖ ^ n * cutoff u) t (hR := ht.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at s
  rw [integral_const_mul, integral_congr_ae (ae_of_all _ (lp_phi_eq n ht)), integral_const_mul]
  exact congrArg (fun x ↦ α.real univ * ((t ^ n)⁻¹ * x)) s

/-- The bilinear form that turns `e^{-2πi⟨x,ξ⟩}` into `e^{-i⟨x,ξ⟩}`. -/
private noncomputable def lpL (m : ℕ) : E m →L[ℝ] E m →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • (innerSL ℝ : E m →L[ℝ] E m →L[ℝ] ℝ)

private lemma lpL_apply (v p : E m) : lpL m v p = (2 * Real.pi)⁻¹ * inner ℝ v p := rfl

private lemma lp_as_fourier (α : Measure (E m)) [IsFiniteMeasure α] {t : ℝ} (ht : 0 < t) :
    lowPass t α = ⇑(((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) • Complex.reCLM) ∘
      VectorFourier.fourierIntegral Real.fourierChar volume (lpL m).toLinearMap₁₂
        (fun v : E m ↦ (cutoff (t • v) : ℂ) * charFun α v) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  funext p
  have e : ∀ v : E m, Real.fourierChar (-((lpL m).toLinearMap₁₂ v p)) •
        ((cutoff (t • v) : ℂ) * charFun α v)
      = (cutoff (t • v) : ℂ) * (charFun α v *
        Complex.exp (-((inner ℝ p v : ℝ) : ℂ) * Complex.I)) := by
    intro v
    have hL : 2 * Real.pi * -((lpL m).toLinearMap₁₂ v p) = -(inner ℝ p v : ℝ) := by
      rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, lpL_apply, mul_neg,
        mul_inv_cancel_left₀ hpi, real_inner_comm]
    rw [Circle.smul_def, Real.fourierChar_apply, hL, Complex.ofReal_neg, smul_eq_mul]
    ring
  have i : Integrable (fun v : E m ↦ (cutoff (t • v) : ℂ) * (charFun α v *
      Complex.exp (-((inner ℝ p v : ℝ) : ℂ) * Complex.I))) := by
    have m1 : Measurable (fun v : E m ↦
        Complex.exp (-((inner ℝ p v : ℝ) : ℂ) * Complex.I)) :=
      Continuous.measurable (by fun_prop)
    refine ((lp_cutc_int ht).norm.const_mul (α.real univ)).mono'
      ((lp_cutc_meas t).mul (measurable_charFun.mul m1)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)
    rw [norm_mul, norm_mul, lp_ne, mul_one]
    exact (mul_comm _ _).le.trans
      (mul_le_mul_of_nonneg_right (norm_charFun_le v) (norm_nonneg _))
  have F : VectorFourier.fourierIntegral Real.fourierChar volume (lpL m).toLinearMap₁₂
      (fun v : E m ↦ (cutoff (t • v) : ℂ) * charFun α v) p
      = ∫ v : E m, (cutoff (t • v) : ℂ) * (charFun α v *
        Complex.exp (-((inner ℝ p v : ℝ) : ℂ) * Complex.I)) :=
    integral_congr_ae (ae_of_all _ e)
  have hr : ∀ z : ℂ, (((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) • Complex.reCLM) z
      = (2 * Real.pi) ^ (-(m : ℝ)) * z.re := fun z ↦ by
    first
      | rfl
      | rw [_root_.smul_apply, Complex.reCLM_apply, smul_eq_mul]
      | simp
  rw [Function.comp_apply, F, lp_lowPass, hr, ← lp_re i]
  rfl

/-- The low pass at frequency `1/t` is smooth at scale `t`. -/
theorem lowPass_smooth (m q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (α : Measure (E m)) [IsFiniteMeasure α] (t : ℝ), 0 < t →
      ContDiff ℝ q (lowPass t α) ∧
        ∀ p, ‖iteratedFDeriv ℝ q (lowPass t α) p‖ ≤ C * t ^ (-(m : ℝ) - q) * α.real univ := by
  have hc : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(m : ℝ)) := by positivity
  have hI : 0 ≤ ∫ u : E m, ‖u‖ ^ q * cutoff u :=
    integral_nonneg fun u ↦ mul_nonneg (by positivity) (lp_cut_nn u)
  have hLq : 0 ≤ (2 * Real.pi * ‖lpL m‖) ^ q := by positivity
  refine ⟨(2 * Real.pi) ^ (-(m : ℝ)) * ((2 * Real.pi * ‖lpL m‖) ^ q *
    ∫ u : E m, ‖u‖ ^ q * cutoff u), mul_nonneg hc (mul_nonneg hLq hI), ?_⟩
  intro α _ t ht
  have hint : ∀ n : ℕ, (n : ℕ∞) ≤ (q : ℕ∞) →
      Integrable (fun v : E m ↦ ‖v‖ ^ n * ‖(cutoff (t • v) : ℂ) * charFun α v‖) :=
    fun n _ ↦ (lp_h_int α n ht).1
  have hmeas : AEStronglyMeasurable (fun v : E m ↦ (cutoff (t • v) : ℂ) * charFun α v) volume :=
    ((lp_cutc_meas t).mul measurable_charFun).aestronglyMeasurable
  have hF := VectorFourier.contDiff_fourierIntegral (lpL m) hint
  have hF' : ContDiff ℝ q (VectorFourier.fourierIntegral Real.fourierChar volume
      (lpL m).toLinearMap₁₂ (fun v : E m ↦ (cutoff (t • v) : ℂ) * charFun α v)) := by
    exact_mod_cast hF
  rw [lp_as_fourier α ht]
  refine ⟨(ContinuousLinearMap.contDiff _).comp hF', fun p ↦ ?_⟩
  have b1 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
    (((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) • Complex.reCLM) (x := p) (n := q)
    hF'.contDiffAt le_rfl
  have b0 : ‖((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) • Complex.reCLM‖ ≤ (2 * Real.pi) ^ (-(m : ℝ)) := by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.reCLM_norm, mul_one, Real.norm_of_nonneg hc]
  have b2 : ‖iteratedFDeriv ℝ q (VectorFourier.fourierIntegral Real.fourierChar volume
      (lpL m).toLinearMap₁₂ (fun v : E m ↦ (cutoff (t • v) : ℂ) * charFun α v)) p‖
      ≤ (2 * Real.pi * ‖lpL m‖) ^ q *
        ∫ v : E m, ‖v‖ ^ q * ‖(cutoff (t • v) : ℂ) * charFun α v‖ := by
    rw [VectorFourier.iteratedFDeriv_fourierIntegral (lpL m) hint hmeas le_rfl]
    refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun v ↦ norm_nonneg _)
      ((lp_h_int α q ht).1.const_mul _) (ae_of_all _ fun v ↦ ?_)
    exact (VectorFourier.norm_fourierPowSMulRight_le (lpL m) _ v q).trans_eq (mul_assoc _ _ _)
  have b3 := (lp_h_int α q ht).2
  have et : t ^ (-(m : ℝ) - q) = (t ^ m)⁻¹ * (t ^ q)⁻¹ := by
    rw [Real.rpow_sub ht, Real.rpow_neg ht.le, Real.rpow_natCast, Real.rpow_natCast,
      div_eq_mul_inv]
  refine b1.trans ((mul_le_mul b0 (b2.trans (mul_le_mul_of_nonneg_left b3 hLq))
    (norm_nonneg _) hc).trans_eq ?_)
  rw [et]
  ring

/-- After mollification the low passes converge to the mollified measure. -/
theorem moll_lowPass_tendsto (α : Measure (E m)) [IsFiniteMeasure α] {r : ℝ} (hr : 0 < r) (p : E m) :
    Tendsto (fun i : ℕ ↦ moll r (lowPass ((2 : ℝ)⁻¹ ^ i) α) p) atTop (𝓝 (mollM r α p)) := by
  have hBi := (lpB_key (m := m) hr).1
  have hB := lpB_meas (m := m) r
  have e : ∀ i : ℕ, moll r (lowPass ((2 : ℝ)⁻¹ ^ i) α) p = (2 * Real.pi) ^ (-(m : ℝ)) *
      lpT (fun ξ ↦ (cutoff (((2 : ℝ)⁻¹ ^ i) • ξ) : ℂ) * lpB r ξ) α p := by
    intro i
    have hi : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
    rw [show lowPass ((2 : ℝ)⁻¹ ^ i) α = _ from funext (lp_lowPass ((2 : ℝ)⁻¹ ^ i) α)]
    exact lp_moll hr (lp_cutc_meas _) (lp_cutc_int hi) α _ p
  rw [show (fun i : ℕ ↦ moll r (lowPass ((2 : ℝ)⁻¹ ^ i) α) p) = _ from funext e,
    ← lp_mollM hr α p]
  refine Tendsto.const_mul _ ?_
  unfold lpT
  refine tendsto_integral_of_dominated_convergence (fun ξ ↦ α.real univ * ‖lpB r ξ‖)
    (fun i ↦ (lp_meas1 ((lp_cutc_meas _).mul hB) α p).aestronglyMeasurable)
    (hBi.norm.const_mul _) (fun i ↦ ae_of_all _ fun ξ ↦ ?_) (ae_of_all _ fun ξ ↦ ?_)
  · refine (lp_bd _ α p ξ).trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lp_cut_nn _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (lp_cut_le _)
  · have t0 : Tendsto (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have c0 : Continuous (fun s : ℝ ↦ (((cutoff (s • ξ) : ℝ) : ℂ) * lpB r ξ *
        (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re) := by
      have c1 : Continuous (fun s : ℝ ↦ ((cutoff (s • ξ) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (lp_cut_cont.comp (continuous_id.smul continuous_const))
      exact Complex.continuous_re.comp ((c1.mul continuous_const).mul continuous_const)
    have h := (c0.tendsto 0).comp t0
    have z : cutoff ((0 : ℝ) • ξ) = 1 := lp_cut_one (by rw [zero_smul, norm_zero]; norm_num)
    have lim : (((cutoff ((0 : ℝ) • ξ) : ℝ) : ℂ) * lpB r ξ *
        (charFun α ξ * Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re
        = (lpB r ξ * (charFun α ξ *
          Complex.exp (-((inner ℝ p ξ : ℝ) : ℂ) * Complex.I))).re := by
      rw [z, Complex.ofReal_one, one_mul]
    rw [← lim]
    exact h

end KPlane
