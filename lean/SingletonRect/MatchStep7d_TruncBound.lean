-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep7c_Density
public import SingletonRect.MatchStep2_GWZCor

/-!
# Proposition 2.1 Step 7d: Jointly Measurable 3D `L²` Density `g_M`, Truncation Plancherel, and `(2.4)`–`(2.5)`

Constructs a **jointly measurable** 3D `L²` density `(M, x) ↦ g_M(x)` for the projected spatial
measure `ν_M = (μ.map (splitZ k')).map (PA M)` (`M ∈ box k' 3 b'`) by taking a single
`M`-independent rapidly Cauchy subsequence of Gaussian mollifications `gMoll ν_M (2⁻ⁿ)` in
`L²(box k' 3 b' × E 3)`. Proves:
1. Pointwise-in-`M` `L²` density properties (`g_M ≥ 0`, `supp(g_M) ⊆ closedBall 0 R₀`,
   `fHat3 g_M = charFun ν_M`, `∫ g_M² = (2π)⁻³ ∫ ‖charFun ν_M‖²`, and exact `L²` translation
   difference formula).
2. Pointwise-in-`M` truncation Plancherel bound for `h_M = min(g_M, M_tr)`.
3. `M`-averaged truncation bounds `(2.4)` (`B_t ≲ m t^{s-3}`), Gaussian-band `L²` bound, and
   record-weighted `(2.5)` (`P(t) * B_t ≲ m r^{-3ε} t² + m r^{L(s-3)}`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical

namespace SingletonRect.MatchHelpers

open KPlane

/-! ### Part 0: Local elementary helpers (Cauchy–Schwarz on `lintegral`, ENNReal tsum measurability/summability) -/

/-- Cauchy–Schwarz inequality for `lintegral` of nonnegative functions. -/
private lemma lintegral_mul_le_sqrt_mul_sqrt_7d {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f x * g x ∂μ ≤
      (∫⁻ x, f x ^ 2 ∂μ) ^ ((1 : ℝ) / 2) * (∫⁻ x, g x ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp hf.aemeasurable hg.aemeasurable
  have h2 : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := fun a ↦ by
    rw [← ENNReal.rpow_natCast]; norm_num
  simpa only [Pi.mul_apply, h2] using h

/-- Split a `tsum` over `ℕ` in `ℝ≥0∞` into `Finset.range N` plus shifted tail. -/
private lemma ennreal_tsum_split_7d (f : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑' n : ℕ, f n) = (∑ n ∈ Finset.range N, f n) + ∑' n : ℕ, f (n + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : f N + (∑' d : ℕ, f (d + (N + 1))) = ∑' d : ℕ, f (d + N) := by
      have h0 : (∑' d : ℕ, f (d + N)) = f (0 + N) + ∑' d : ℕ, f (d + 1 + N) :=
        tsum_eq_zero_add' ENNReal.summable
      rw [zero_add] at h0
      rw [h0]
      congr 1
      exact tsum_congr fun d ↦ congrArg f (by omega)
    rw [hstep, ih]

/-- Pointwise countable `tsum` of measurable `ℝ≥0∞`-valued functions is measurable. -/
private lemma measurable_tsum_ennreal {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) : Measurable (fun x ↦ ∑' k : ℕ, f k x) := by
  have hEq : (fun x ↦ ∑' k : ℕ, f k x) = fun x ↦ ⨆ s : Finset ℕ, ∑ k ∈ s, f k x := by
    ext x; exact ENNReal.tsum_eq_iSup_sum
  rw [hEq]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun k _ ↦ hf k

/-- If `a : ℕ → ℝ` is nonnegative and `∑' k, ENNReal.ofReal (a k) < ⊤`, then `Summable a`. -/
private lemma summable_of_tsum_ofReal_lt_top {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hfin : (∑' k : ℕ, ENNReal.ofReal (a k)) < ⊤) : Summable a := by
  refine summable_of_sum_le ha (c := (∑' k : ℕ, ENNReal.ofReal (a k)).toReal) fun s ↦ ?_
  have h1 : ENNReal.ofReal (∑ k ∈ s, a k) ≤ ∑' k : ℕ, ENNReal.ofReal (a k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ha k]
    exact ENNReal.sum_le_tsum s
  have h2 := ENNReal.toReal_mono hfin.ne h1
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ ha k)] at h2

/-! ### Part 1: Fourier transform of `gMoll` and `L¹`/`L²` convergence of a rapidly Cauchy subsequence -/

/-- Exact Fourier transform of `gMoll ν t`: `fHat3 (gMoll ν t) ξ = charFun ν ξ * exp(-t² ‖ξ‖² / 2)`. -/
lemma fHat3_gMoll (ν : Measure (E 3)) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) (ξ : E 3) :
    fHat3 (gMoll ν t) ξ = charFun ν ξ * (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) := by
  unfold fHat3 gMoll
  have hprod_int : Integrable (Function.uncurry fun x w : E 3 ↦
      (((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) *
        Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)) (volume.prod ν) := by
    have hnorm_g : Integrable (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) volume :=
      (integrable_gaussian_E3 (a := 1 / (2 * t ^ 2)) (by positivity)).congr
        (ae_of_all _ fun z ↦ by dsimp only; congr 1; ring)
    have hfin : ∫⁻ p : E 3 × E 3, ‖(((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) *
          Complex.exp ((inner ℝ p.1 ξ : ℝ) * Complex.I)‖ₑ ∂(volume.prod ν) < ⊤ := by
      have h1 : ∀ p : E 3 × E 3,
          ‖(((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
            Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) *
            Complex.exp ((inner ℝ p.1 ξ : ℝ) * Complex.I)‖ₑ =
          ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))) := by
        intro p
        have he : ∀ z : ℂ, ‖z‖ₑ = ENNReal.ofReal ‖z‖ := fun z ↦ by
          rw [enorm_eq_nnnorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]; rfl
        rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp_rw [h1]
      have hm_e : Measurable fun p : E 3 × E 3 ↦
          ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))) :=
        measurable_const.mul (ENNReal.measurable_ofReal.comp
          (by fun_prop : Continuous fun p : E 3 × E 3 ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))).measurable)
      rw [lintegral_prod_symm _ hm_e.aemeasurable]
      have hinner : ∀ w : E 3,
          ∫⁻ x : E 3, ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) ∂volume = 1 := by
        intro w
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (hnorm_g.comp_sub_right w)
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          integral_sub_right_eq_self (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) w]
        have hEq : (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) =
            fun z : E 3 ↦ Real.exp (-(1 / (2 * t ^ 2)) * ‖z‖ ^ 2) := by ext z; congr 1; ring
        rw [hEq, gaussian_integral_E3 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        have hsimp : Real.pi / (1 / (2 * t ^ 2)) = 2 * Real.pi * t ^ 2 := by field_simp [ht.ne']
        rw [hsimp, ← Real.rpow_add (by positivity), show -(3 : ℝ) / 2 + 3 / 2 = 0 by ring,
          Real.rpow_zero, ENNReal.ofReal_one]
      simp_rw [hinner]
      rw [lintegral_const, one_mul]
      exact measure_lt_top ν univ
    exact ⟨(by fun_prop : Continuous fun p : E 3 × E 3 ↦
      (((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) *
        Complex.exp ((inner ℝ p.1 ξ : ℝ) * Complex.I)).aestronglyMeasurable, hfin⟩
  have hrew : ∀ x : E 3,
      (((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
          ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂ν : ℝ) : ℂ) *
        Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) =
      ∫ w : E 3, (((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
          Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) *
        Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) ∂ν := by
    intro x
    rw [Complex.ofReal_mul, ← integral_complex_ofReal, mul_assoc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only; rw [Complex.ofReal_mul]; ring
  simp_rw [hrew]
  rw [integral_integral_swap hprod_int, charFun_apply, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun x : E 3 ↦
    (((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) *
      Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)) w]
  have hshift : ∀ z : E 3,
      (((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z + w - w‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) *
        Complex.exp ((inner ℝ (z + w) ξ : ℝ) * Complex.I) =
      Complex.exp ((inner ℝ w ξ : ℝ) * Complex.I) *
        (((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (-((1 / (2 * t ^ 2) : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2) *
          Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)) := by
    intro z
    rw [add_sub_cancel_right, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]
    have hexp : Complex.exp (-((1 / (2 * t ^ 2) : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2) =
        ((Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp]; ring
  simp_rw [hshift]
  rw [integral_const_mul, mul_assoc]
  congr 1
  have hft : ∫ z : E 3, Complex.exp (-((1 / (2 * t ^ 2) : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2) *
        Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume =
      ((2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) : ℝ) * (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) := by
    have ha_re : 0 < (((1 / (2 * t ^ 2) : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E 3) ha_re Complex.I ξ
    have hEq_lhs : (fun z : E 3 ↦ Complex.exp (-((1 / (2 * t ^ 2) : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2) *
        Complex.exp (((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)) =
        fun z : E 3 ↦ Complex.exp (-((1 / (2 * t ^ 2) : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 +
          Complex.I * ((inner ℝ ξ z : ℝ) : ℂ)) := by
      ext z; rw [← Complex.exp_add, real_inner_comm z ξ]; congr 1; ring
    rw [hEq_lhs, h]
    have hdim : (Module.finrank ℝ (E 3) : ℂ) = 3 := by
      rw [finrank_euclideanSpace_fin]; norm_num
    have hpi : (Real.pi : ℂ) / ((1 / (2 * t ^ 2) : ℝ) : ℂ) = ((2 * Real.pi * t ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [ht.ne']
    have hquad : Complex.I ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * ((1 / (2 * t ^ 2) : ℝ) : ℂ)) =
        ((-(t ^ 2 * ‖ξ‖ ^ 2) / 2 : ℝ) : ℂ) := by
      rw [Complex.I_sq]; push_cast; field_simp [ht.ne']; ring
    rw [hdim, hpi, hquad, ← Complex.ofReal_exp,
      show (3 : ℂ) / 2 = (((3 : ℝ) / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity)]
  rw [hft, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
    show -(3 : ℝ) / 2 + 3 / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Tail `L¹` integral of `gMoll ν t` outside `closedBall 0 (R₀ + 1)` when `ν` is supported in
`closedBall 0 R₀`: bounded by `2^(3/2) * exp(-1 / (4 t²)) * ν.real univ`. -/
lemma gMoll_tail_L1_le (ν : Measure (E 3)) [IsFiniteMeasure ν] {R₀ t : ℝ} (hR₀ : 0 ≤ R₀) (ht : 0 < t)
    (hsupp : ν (Metric.closedBall (0 : E 3) R₀)ᶜ = 0) :
    ∫ x in (Metric.closedBall (0 : E 3) (R₀ + 1))ᶜ, gMoll ν t x ∂volume ≤
      2 ^ ((3 : ℝ) / 2) * Real.exp (-1 / (4 * t ^ 2)) * ν.real univ := by
  have hint_g := integrable_gMoll ν ht
  have hmeas_c : MeasurableSet (Metric.closedBall (0 : E 3) (R₀ + 1))ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hpt : ∀ x ∈ (Metric.closedBall (0 : E 3) (R₀ + 1))ᶜ,
      gMoll ν t x ≤ Real.exp (-1 / (4 * t ^ 2)) *
        ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
          ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (4 * t ^ 2)) ∂ν) := by
    intro x hx
    unfold gMoll
    have hpull : Real.exp (-1 / (4 * t ^ 2)) * ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
        ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (4 * t ^ 2)) ∂ν) =
      (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
        ∫ w : E 3, Real.exp (-1 / (4 * t ^ 2)) * Real.exp (-‖x - w‖ ^ 2 / (4 * t ^ 2)) ∂ν := by
      rw [integral_const_mul]; ring
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) by positivity)
    have hi1 : Integrable (fun w : E 3 ↦ Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) ν :=
      Integrable.of_bound (by fun_prop : Continuous fun w : E 3 ↦
        Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x - w‖)) (show 0 ≤ 2 * t ^ 2 by positivity))
    have hi2 : Integrable (fun w : E 3 ↦ Real.exp (-1 / (4 * t ^ 2)) * Real.exp (-‖x - w‖ ^ 2 / (4 * t ^ 2))) ν :=
      (Integrable.of_bound (by fun_prop : Continuous fun w : E 3 ↦
        Real.exp (-‖x - w‖ ^ 2 / (4 * t ^ 2))).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x - w‖)) (show 0 ≤ 4 * t ^ 2 by positivity))).const_mul _
    refine integral_mono_ae hi1 hi2 ?_
    have hae : ∀ᵐ w ∂ν, w ∈ Metric.closedBall (0 : E 3) R₀ := ae_iff.mpr hsupp
    filter_upwards [hae] with w hw
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hx_gt : R₀ + 1 < ‖x‖ := by
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx
    have hw_le : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hdiff : 1 ≤ ‖x - w‖ := by
      have htri : ‖x‖ - ‖w‖ ≤ ‖x - w‖ := by
        have := norm_sub_norm_le x w; linarith
      linarith
    have hdiff_sq : 1 ≤ ‖x - w‖ ^ 2 := by nlinarith
    have hle1 : (-2 * ‖x - w‖ ^ 2) / (4 * t ^ 2) ≤ (-1 + -‖x - w‖ ^ 2) / (4 * t ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [show -‖x - w‖ ^ 2 / (2 * t ^ 2) = (-2 * ‖x - w‖ ^ 2) / (4 * t ^ 2) by ring,
      show -1 / (4 * t ^ 2) + -‖x - w‖ ^ 2 / (4 * t ^ 2) = (-1 + -‖x - w‖ ^ 2) / (4 * t ^ 2) by ring]
  have hg2_eq : ∀ x : E 3,
      (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (4 * t ^ 2)) ∂ν =
      2 ^ ((3 : ℝ) / 2) * gMoll ν (Real.sqrt 2 * t) x := by
    intro x; unfold gMoll
    have hsq : 2 * (Real.sqrt 2 * t) ^ 2 = 4 * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hsq, ← mul_assoc]
    congr 1
    have h1 : 2 * Real.pi * (Real.sqrt 2 * t) ^ 2 = 2 * (2 * Real.pi * t ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [h1, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 2 * Real.pi * t ^ 2),
      ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hint_g2 := integrable_gMoll ν (show 0 < Real.sqrt 2 * t by positivity)
  have hint_g2_val : ∫ x : E 3, gMoll ν (Real.sqrt 2 * t) x ∂volume = ν.real univ := by
    have h0 := fHat3_gMoll ν (show 0 < Real.sqrt 2 * t by positivity) 0
    simp only [fHat3, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      norm_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one,
      integral_complex_ofReal, charFun_zero] at h0
    have hre := congrArg Complex.re h0
    simpa using hre
  calc ∫ x in (Metric.closedBall (0 : E 3) (R₀ + 1))ᶜ, gMoll ν t x ∂volume
      ≤ ∫ x in (Metric.closedBall (0 : E 3) (R₀ + 1))ᶜ,
          (Real.exp (-1 / (4 * t ^ 2)) * (2 ^ ((3 : ℝ) / 2) * gMoll ν (Real.sqrt 2 * t) x)) ∂volume := by
        refine setIntegral_mono_on hint_g.integrableOn
          ((hint_g2.const_mul _).const_mul _).integrableOn hmeas_c fun x hx ↦ ?_
        rw [← hg2_eq x]; exact hpt x hx
    _ ≤ ∫ x : E 3, Real.exp (-1 / (4 * t ^ 2)) * (2 ^ ((3 : ℝ) / 2) * gMoll ν (Real.sqrt 2 * t) x) ∂volume :=
        setIntegral_le_integral ((hint_g2.const_mul _).const_mul _)
          (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (by positivity) (gMoll_nonneg ν (by positivity) x)))
    _ = 2 ^ ((3 : ℝ) / 2) * Real.exp (-1 / (4 * t ^ 2)) * ν.real univ := by
        rw [integral_const_mul, integral_const_mul, hint_g2_val]; ring

/-- Explicit measurable `L²`-limit density `gLim ν R₀ φ` on `closedBall 0 R₀`. -/
def gLim (ν : Measure (E 3)) (R₀ : ℝ) (φ : ℕ → ℕ) (x : E 3) : ℝ :=
  if x ∈ Metric.closedBall (0 : E 3) R₀ then
    (Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (gMoll ν ((2 : ℝ)⁻¹ ^ (φ k)) x)) atTop).toReal
  else 0

/-- Core pointwise-in-`ν` theorem: if `∑' k, 2^k * ∫ (f_{k+1} - f_k)² < ∞`, then `g := gLim ν R₀ φ`
is measurable, nonnegative, supported in `closedBall 0 R₀`, satisfies `f_k → g` in `L²` and `L¹`,
`fHat3 g = charFun ν`, `∫ g² = (2π)⁻³ ∫ ‖charFun ν‖²`, and exact `L²` shift identity! -/
theorem gLim_properties (ν : Measure (E 3)) [IsFiniteMeasure ν] {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hsupp : ν (Metric.closedBall (0 : E 3) R₀)ᶜ = 0)
    (hcf2 : Integrable (fun ξ : E 3 ↦ ‖charFun ν ξ‖ ^ 2) volume)
    {φ : ℕ → ℕ} (hφ_tend : Tendsto φ atTop atTop)
    (hsum_cauchy : Summable fun k : ℕ ↦
      (2 : ℝ) ^ k * ∫ x : E 3, (gMoll ν ((2 : ℝ)⁻¹ ^ (φ (k + 1))) x -
        gMoll ν ((2 : ℝ)⁻¹ ^ (φ k)) x) ^ 2 ∂volume) :
    let g := gLim ν R₀ φ
    Measurable g ∧
    (∀ x, 0 ≤ g x) ∧
    (∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → g x = 0) ∧
    Integrable g volume ∧
    Integrable (fun x : E 3 ↦ (g x) ^ 2) volume ∧
    (∫ x : E 3, (g x) ^ 2 ∂volume = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume) ∧
    (∀ ξ : E 3, fHat3 g ξ = charFun ν ξ) ∧
    (∀ y : E 3, ∫ x : E 3, (g (x + y) - g x) ^ 2 ∂volume =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
          ‖charFun ν ξ‖ ^ 2 ∂volume) := by
  intro g
  let f : ℕ → E 3 → ℝ := fun k x ↦ gMoll ν ((2 : ℝ)⁻¹ ^ (φ k)) x
  have hf_cont : ∀ k, Continuous (f k) := fun k ↦ continuous_gMoll ν (by positivity)
  have hf_nn : ∀ k x, 0 ≤ f k x := fun k x ↦ gMoll_nonneg ν (by positivity) x
  have hf_int : ∀ k, Integrable (f k) volume := fun k ↦ integrable_gMoll ν (by positivity)
  have hf_sq_int : ∀ k, Integrable (fun x : E 3 ↦ (f k x) ^ 2) volume := fun k ↦ by
    refine ((hf_int k).mul_const ((2 * Real.pi * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2) ^ (-(3 : ℝ) / 2) * ν.real univ)).mono'
      ((hf_cont k).pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_left (gMoll_le_const ν (by positivity) x) (hf_nn k x)
  have hg_meas : Measurable g := by
    change Measurable (fun x : E 3 ↦ if x ∈ Metric.closedBall (0 : E 3) R₀ then
      (Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (gMoll ν ((2 : ℝ)⁻¹ ^ (φ k)) x)) atTop).toReal else 0)
    refine Measurable.ite Metric.isClosed_closedBall.measurableSet ?_ measurable_const
    exact ENNReal.measurable_toReal.comp (Measurable.limsup fun k ↦ ENNReal.measurable_ofReal.comp (hf_cont k).measurable)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    change 0 ≤ if x ∈ Metric.closedBall (0 : E 3) R₀ then _ else 0
    split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl
  have hg_supp : ∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → g x = 0 := fun x hx ↦ by
    change (if x ∈ Metric.closedBall (0 : E 3) R₀ then _ else 0) = 0
    exact if_neg hx
  have hm_W : ∀ k : ℕ, Measurable fun x : E 3 ↦ ENNReal.ofReal ((2 : ℝ) ^ k * (f (k + 1) x - f k x) ^ 2) :=
    fun k ↦ ENNReal.measurable_ofReal.comp
      (measurable_const.mul (((hf_cont (k + 1)).sub (hf_cont k)).pow 2).measurable)
  have hW_fin : ∫⁻ x : E 3, ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k * (f (k + 1) x - f k x) ^ 2) ∂volume < ⊤ := by
    rw [lintegral_tsum (f := fun k x ↦ ENNReal.ofReal ((2 : ℝ) ^ k * (f (k + 1) x - f k x) ^ 2))
      fun k ↦ (hm_W k).aemeasurable]
    have hterm : ∀ k : ℕ,
        ∫⁻ x : E 3, ENNReal.ofReal ((2 : ℝ) ^ k * (f (k + 1) x - f k x) ^ 2) ∂volume =
        ENNReal.ofReal ((2 : ℝ) ^ k * ∫ x : E 3, (f (k + 1) x - f k x) ^ 2 ∂volume) := by
      intro k
      have hi_diff : Integrable (fun x : E 3 ↦ (f (k + 1) x - f k x) ^ 2) volume := by
        refine (((hf_sq_int (k + 1)).add (hf_sq_int k)).const_mul 2).mono'
          (((hf_cont (k + 1)).sub (hf_cont k)).pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f (k + 1) x + f k x)]
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi_diff.const_mul _)
        (ae_of_all _ fun _ ↦ by positivity)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)) hsum_cauchy]
    exact ENNReal.ofReal_lt_top
  have hae_W : ∀ᵐ x ∂volume, (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k * (f (k + 1) x - f k x) ^ 2)) < ⊤ :=
    ae_lt_top (measurable_tsum_ennreal hm_W) hW_fin.ne
  have hout_tend0 : ∀ x : E 3, x ∉ Metric.closedBall (0 : E 3) R₀ → Tendsto (fun k ↦ f k x) atTop (𝓝 0) := by
    intro x hx
    have hx_gt : R₀ < ‖x‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx
    set d : ℝ := ‖x‖ - R₀
    have hd : 0 < d := sub_pos.mpr hx_gt
    have hle : ∀ k : ℕ, f k x ≤ (2 * Real.pi * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2) ^ (-(3 : ℝ) / 2) *
        Real.exp (-d ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2)) * ν.real univ := by
      intro k; dsimp [f, gMoll]
      have hae : ∀ᵐ w ∂ν, w ∈ Metric.closedBall (0 : E 3) R₀ := ae_iff.mpr hsupp
      have hint_le : ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2)) ∂ν ≤
          Real.exp (-d ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2)) * ν.real univ := by
        have hi_k : Integrable (fun w : E 3 ↦ Real.exp (-‖x - w‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2))) ν :=
          Integrable.of_bound (by fun_prop : Continuous fun w : E 3 ↦
            Real.exp (-‖x - w‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2))).aestronglyMeasurable 1
            (ae_of_all _ fun w ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x - w‖))
                (show 0 ≤ 2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 by positivity))
        calc ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2)) ∂ν
            ≤ ∫ _w : E 3, Real.exp (-d ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2)) ∂ν := by
              refine integral_mono_ae hi_k (integrable_const _) ?_
              filter_upwards [hae] with w hw
              apply Real.exp_le_exp.mpr
              have hw_le : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
              have hdiff : d ≤ ‖x - w‖ := by have := norm_sub_norm_le x w; linarith
              have hdiff_sq : d ^ 2 ≤ ‖x - w‖ ^ 2 := by nlinarith
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = Real.exp (-d ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2)) * ν.real univ := by
              rw [integral_const, smul_eq_mul, mul_comm]
      calc (2 * Real.pi * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2) ^ (-(3 : ℝ) / 2) *
            ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2)) ∂ν
          ≤ (2 * Real.pi * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2) ^ (-(3 : ℝ) / 2) *
            (Real.exp (-d ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2)) * ν.real univ) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (2 * Real.pi * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2) ^ (-(3 : ℝ) / 2) *
            Real.exp (-d ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ (φ k)) ^ 2)) * ν.real univ := by ring
    have ht_zero : Tendsto (fun k ↦ (2 : ℝ)⁻¹ ^ (φ k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hφ_tend
    refine squeeze_zero (fun k ↦ hf_nn k x) (fun k ↦ (hle k).trans ?_)
      (by simpa using (ht_zero.const_mul ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (8 / d ^ 4) * ν.real univ)))
    set t := (2 : ℝ)⁻¹ ^ (φ k)
    have ht : 0 < t := by positivity
    have hpow : (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * t ^ (-3 : ℤ) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg t), ← Real.rpow_natCast t 2,
        ← Real.rpow_mul ht.le, show (2 : ℕ) * (-(3 : ℝ) / 2) = ((-3 : ℤ) : ℝ) by norm_num,
        Real.rpow_intCast]
    have hexp_bd : Real.exp (-d ^ 2 / (2 * t ^ 2)) ≤ (8 / d ^ 4) * t ^ 4 := by
      have hu : 0 ≤ d ^ 2 / (2 * t ^ 2) := by positivity
      have h2 := Real.pow_div_factorial_le_exp (d ^ 2 / (2 * t ^ 2)) hu 2
      have hfac : (2 : ℕ).factorial = 2 := by norm_num
      rw [hfac, Nat.cast_ofNat] at h2
      have hexp_ge : d ^ 4 / (8 * t ^ 4) ≤ Real.exp (d ^ 2 / (2 * t ^ 2)) := by
        calc d ^ 4 / (8 * t ^ 4) = (d ^ 2 / (2 * t ^ 2)) ^ 2 / 2 := by ring
          _ ≤ Real.exp (d ^ 2 / (2 * t ^ 2)) := h2
      rw [neg_div, Real.exp_neg]
      have hinv := inv_anti₀ (by positivity) hexp_ge
      calc (Real.exp (d ^ 2 / (2 * t ^ 2)))⁻¹ ≤ (d ^ 4 / (8 * t ^ 4))⁻¹ := hinv
        _ = (8 / d ^ 4) * t ^ 4 := by field_simp [hd.ne', ht.ne']
    rw [hpow]
    have ht34 : t ^ (-3 : ℤ) * ((8 / d ^ 4) * t ^ 4) = (8 / d ^ 4) * t := by
      rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]; field_simp [ht.ne']
    calc (2 * Real.pi) ^ (-(3 : ℝ) / 2) * t ^ (-3 : ℤ) * Real.exp (-d ^ 2 / (2 * t ^ 2)) * ν.real univ
        ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * t ^ (-3 : ℤ) * ((8 / d ^ 4) * t ^ 4) * ν.real univ := by gcongr
      _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (t ^ (-3 : ℤ) * ((8 / d ^ 4) * t ^ 4)) * ν.real univ := by ring
      _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (8 / d ^ 4) * ν.real univ * t := by rw [ht34]; ring
      _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (8 / d ^ 4) * ν.real univ * ((2 : ℝ) ^ (φ k))⁻¹ := by
          dsimp [t]; rw [inv_pow]
  have hae_tend : ∀ᵐ x ∂volume, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) := by
    filter_upwards [hae_W] with x hxW
    have hsum_sq : Summable fun k : ℕ ↦ (2 : ℝ) ^ k * (f (k + 1) x - f k x) ^ 2 :=
      summable_of_tsum_ofReal_lt_top (fun _ ↦ by positivity) hxW
    have hsum_abs : Summable fun k : ℕ ↦ |f (k + 1) x - f k x| := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
        ((hsum_sq.add (summable_geometric_two)).div_const 2)
      have h1 : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      have h2 := sq_nonneg (Real.sqrt ((2 : ℝ) ^ k) * |f (k + 1) x - f k x| - Real.sqrt ((2 : ℝ)⁻¹ ^ k))
      have hcross : Real.sqrt ((2 : ℝ) ^ k) * |f (k + 1) x - f k x| * Real.sqrt ((2 : ℝ)⁻¹ ^ k) =
          |f (k + 1) x - f k x| := by
        calc Real.sqrt ((2 : ℝ) ^ k) * |f (k + 1) x - f k x| * Real.sqrt ((2 : ℝ)⁻¹ ^ k)
            = (Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ)⁻¹ ^ k)) * |f (k + 1) x - f k x| := by ring
          _ = Real.sqrt ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) * |f (k + 1) x - f k x| := by
              rw [← Real.sqrt_mul (by positivity)]
          _ = |f (k + 1) x - f k x| := by rw [h1, Real.sqrt_one, one_mul]
      rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity), sq_abs, Real.sq_sqrt (by positivity),
        mul_assoc 2, hcross] at h2
      show |f (k + 1) x - f k x| ≤ ((2 : ℝ) ^ k * (f (k + 1) x - f k x) ^ 2 + (1 / 2 : ℝ) ^ k) / 2
      rw [one_div]; linarith
    have hcauchy : CauchySeq (fun k ↦ f k x) :=
      cauchySeq_of_summable_dist (by simpa [Real.dist_eq, abs_sub_comm] using hsum_abs)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL_nn : 0 ≤ L := ge_of_tendsto' hL (fun k ↦ hf_nn k x)
    have hg_eq : g x = L := by
      unfold g gLim
      by_cases hxB : x ∈ Metric.closedBall (0 : E 3) R₀
      · rw [if_pos hxB]
        have hL_en : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (f k x)) atTop (𝓝 (ENNReal.ofReal L)) :=
          (ENNReal.continuous_ofReal.tendsto L).comp hL
        rw [hL_en.limsup_eq, ENNReal.toReal_ofReal hL_nn]
      · rw [if_neg hxB]
        exact (tendsto_nhds_unique hL (hout_tend0 x hxB)).symm
    rwa [hg_eq]
  have hcauchy_L2 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∫ x : E 3, (f m x - f n x) ^ 2 ∂volume ≤ ε := by
    intro ε hε
    have htail : Tendsto (fun k : ℕ ↦ (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 *
          (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ∂volume) atTop (𝓝 0) := by
      have hdom : Tendsto (fun k : ℕ ↦ ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 *
          (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ∂volume)
          atTop (𝓝 (∫ _ξ : E 3, (0 : ℝ) ∂volume)) := by
        refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖charFun ν ξ‖ ^ 2) ?_ hcf2 ?_ ?_
        · intro k
          exact ((measurable_charFun.norm.pow_const 2).mul
            (by fun_prop : Continuous fun ξ : E 3 ↦
              (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2).measurable).aestronglyMeasurable
        · intro k; refine ae_of_all _ fun ξ ↦ ?_
          rw [Real.norm_of_nonneg (by positivity)]
          have he0 : 0 ≤ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2) := (Real.exp_pos _).le
          have he1 : Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
          have hsq1 : (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ‖charFun ν ξ‖]
        · refine ae_of_all _ fun ξ ↦ ?_
          have ht0 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (φ k)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hφ_tend
          have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2))
              atTop (𝓝 (Real.exp (-(0 ^ 2 * ‖ξ‖ ^ 2) / 2))) :=
            (Real.continuous_exp.tendsto _).comp ((((ht0.pow 2).mul_const (‖ξ‖ ^ 2)).neg).div_const 2)
          simp only [zero_pow two_ne_zero, zero_mul, neg_zero, zero_div, Real.exp_zero] at hexp
          have h1 : Tendsto (fun k : ℕ ↦ ‖charFun ν ξ‖ ^ 2 *
              (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2)
              atTop (𝓝 (‖charFun ν ξ‖ ^ 2 * (1 - 1) ^ 2)) :=
            tendsto_const_nhds.mul ((tendsto_const_nhds.sub hexp).pow 2)
          simpa using h1
      simpa using hdom.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨N, hN⟩ := htail (ε / 4) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_bd : (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 * (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ∂volume < ε / 4 := by
      have h1 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))] at h1
      exact h1
    have hn_bd : (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 * (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ n)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ∂volume < ε / 4 := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))] at h1
      exact h1
    rw [integral_gMoll_sub_sq ν (by positivity) (by positivity)]
    have hi_pair : ∀ k : ℕ, Integrable (fun ξ : E 3 ↦ ‖charFun ν ξ‖ ^ 2 *
        (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2) volume := fun k ↦ by
      refine hcf2.mono' ((measurable_charFun.norm.pow_const 2).mul
        (by fun_prop : Continuous fun ξ : E 3 ↦
          (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2).measurable).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have he0 : 0 ≤ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2) := (Real.exp_pos _).le
      have he1 : Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
      have hsq1 : (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖charFun ν ξ‖]
    have hi_diff : Integrable (fun ξ : E 3 ↦ ‖charFun ν ξ‖ ^ 2 *
        (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2) -
          Real.exp (-(((2 : ℝ)⁻¹ ^ (φ n)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2) volume := by
      refine hcf2.mono' ((measurable_charFun.norm.pow_const 2).mul
        (by fun_prop : Continuous fun ξ : E 3 ↦
          (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2) -
            Real.exp (-(((2 : ℝ)⁻¹ ^ (φ n)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2).measurable).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hem0 : 0 ≤ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2) := (Real.exp_pos _).le
      have hem1 : Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
      have hen0 : 0 ≤ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ n)) ^ 2 * ‖ξ‖ ^ 2) / 2) := (Real.exp_pos _).le
      have hen1 : Real.exp (-(((2 : ℝ)⁻¹ ^ (φ n)) ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
      have hsq1 : (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2) -
          Real.exp (-(((2 : ℝ)⁻¹ ^ (φ n)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖charFun ν ξ‖]
    have hle_int : ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 *
        (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2) -
          Real.exp (-(((2 : ℝ)⁻¹ ^ (φ n)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ∂volume ≤
        2 * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 * (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ∂volume +
        2 * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 * (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ n)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ∂volume := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi_pair m).const_mul 2) ((hi_pair n).const_mul 2)]
      refine integral_mono hi_diff (((hi_pair m).const_mul 2).add ((hi_pair n).const_mul 2)) fun ξ ↦ ?_
      dsimp only [Pi.add_apply]
      set a := Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2)
      set b := Real.exp (-(((2 : ℝ)⁻¹ ^ (φ n)) ^ 2 * ‖ξ‖ ^ 2) / 2)
      have hab : (a - b) ^ 2 ≤ 2 * (1 - a) ^ 2 + 2 * (1 - b) ^ 2 := by
        nlinarith [sq_nonneg ((1 - a) + (1 - b))]
      nlinarith [sq_nonneg ‖charFun ν ξ‖]
    have hmul := mul_le_mul_of_nonneg_left hle_int (show 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ)) by positivity)
    linarith
  have hL2_enn : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      ∫⁻ x : E 3, ENNReal.ofReal ((f m x - g x) ^ 2) ∂volume ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_L2 ε hε
    refine ⟨N, fun m hm ↦ ?_⟩
    have hliminf : ∀ᵐ x ∂volume, ENNReal.ofReal ((f m x - g x) ^ 2) =
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((f m x - f n x) ^ 2)) atTop := by
      filter_upwards [hae_tend] with x hx
      have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((f m x - f n x) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((f m x - g x) ^ 2))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds.sub hx).pow 2)
      exact ht.liminf_eq.symm
    rw [lintegral_congr_ae hliminf]
    refine (lintegral_liminf_le (f := fun n x ↦ ENNReal.ofReal ((f m x - f n x) ^ 2))
      fun n ↦ ENNReal.measurable_ofReal.comp (((hf_cont m).sub (hf_cont n)).pow 2).measurable).trans ?_
    refine liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hi_diff : Integrable (fun x : E 3 ↦ (f m x - f n x) ^ 2) volume := by
      refine (((hf_sq_int m).add (hf_sq_int n)).const_mul 2).mono'
        (((hf_cont m).sub (hf_cont n)).pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f m x + f n x)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi_diff (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hN m hm n hn)
  have hg_sq_int : Integrable (fun x : E 3 ↦ (g x) ^ 2) volume := by
    obtain ⟨N, hN⟩ := hL2_enn 1 one_pos
    have hfin : ∫⁻ x : E 3, ‖(g x) ^ 2‖ₑ ∂volume < ⊤ := by
      have hpw : ∀ x : E 3, ‖(g x) ^ 2‖ₑ ≤ ENNReal.ofReal (2 * (f N x) ^ 2) +
          ENNReal.ofReal (2 * (f N x - g x) ^ 2) := by
        intro x
        rw [Real.eNorm_eq_ofReal (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f N x + (f N x - g x))])
      calc ∫⁻ x : E 3, ‖(g x) ^ 2‖ₑ ∂volume
          ≤ ∫⁻ x : E 3, (ENNReal.ofReal (2 * (f N x) ^ 2) + ENNReal.ofReal (2 * (f N x - g x) ^ 2)) ∂volume :=
            lintegral_mono hpw
        _ = (∫⁻ x : E 3, ENNReal.ofReal (2 * (f N x) ^ 2) ∂volume) +
              (∫⁻ x : E 3, ENNReal.ofReal (2 * (f N x - g x) ^ 2) ∂volume) :=
            lintegral_add_left (ENNReal.measurable_ofReal.comp (measurable_const.mul ((hf_cont N).pow 2).measurable)) _
        _ < ⊤ := by
            refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
            · rw [← ofReal_integral_eq_lintegral_ofReal ((hf_sq_int N).const_mul 2) (ae_of_all _ fun _ ↦ by positivity)]
              exact ENNReal.ofReal_lt_top
            · have h2 : ∫⁻ x : E 3, ENNReal.ofReal (2 * (f N x - g x) ^ 2) ∂volume =
                  ENNReal.ofReal 2 * ∫⁻ x : E 3, ENNReal.ofReal ((f N x - g x) ^ 2) ∂volume := by
                rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                exact lintegral_congr fun x ↦ ENNReal.ofReal_mul (by norm_num)
              rw [h2]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hN N le_rfl).trans_lt ENNReal.ofReal_lt_top)
    exact ⟨(hg_meas.pow_const 2).aestronglyMeasurable, hfin⟩
  have hg_int : Integrable g volume := by
    have hvol_B : (volume : Measure (E 3)) (Metric.closedBall (0 : E 3) R₀) < ⊤ :=
      measure_closedBall_lt_top
    have hfin : ∫⁻ x : E 3, ‖g x‖ₑ ∂volume < ⊤ := by
      have hpw : ∀ x : E 3, ‖g x‖ₑ ≤ (Metric.closedBall (0 : E 3) R₀).indicator 1 x +
          ENNReal.ofReal ((g x) ^ 2) := by
        intro x
        rw [Real.eNorm_eq_ofReal (hg_nn x)]
        by_cases hx : x ∈ Metric.closedBall (0 : E 3) R₀
        · rw [Set.indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_nonneg (g x - 1)]
        · rw [hg_supp x hx, ENNReal.ofReal_zero]; exact zero_le
      have h1m : Measurable ((Metric.closedBall (0 : E 3) R₀).indicator (1 : E 3 → ℝ≥0∞)) :=
        measurable_const.indicator Metric.isClosed_closedBall.measurableSet
      calc ∫⁻ x : E 3, ‖g x‖ₑ ∂volume
          ≤ ∫⁻ x : E 3, ((Metric.closedBall (0 : E 3) R₀).indicator (1 : E 3 → ℝ≥0∞) x +
              ENNReal.ofReal ((g x) ^ 2)) ∂volume := lintegral_mono hpw
        _ = volume (Metric.closedBall (0 : E 3) R₀) + ∫⁻ x : E 3, ENNReal.ofReal ((g x) ^ 2) ∂volume := by
            rw [lintegral_add_left h1m, lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hvol_B, by
            rw [← ofReal_integral_eq_lintegral_ofReal hg_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
            exact ENNReal.ofReal_lt_top⟩
    exact ⟨hg_meas.aestronglyMeasurable, hfin⟩
  have hL2_tend : Tendsto (fun m : ℕ ↦ ∫ x : E 3, (f m x - g x) ^ 2 ∂volume) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hL2_enn (ε / 2) (by positivity)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hi_diff : Integrable (fun x : E 3 ↦ (f m x - g x) ^ 2) volume := by
      refine (((hf_sq_int m).add hg_sq_int).const_mul 2).mono'
        (((hf_cont m).measurable.sub hg_meas).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f m x + g x)]
    have hle := hN m hm
    rw [← ofReal_integral_eq_lintegral_ofReal hi_diff (ae_of_all _ fun _ ↦ sq_nonneg _)] at hle
    have hreal : ∫ x : E 3, (f m x - g x) ^ 2 ∂volume ≤ ε / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    linarith
  have hg_L2_eq : ∫ x : E 3, (g x) ^ 2 ∂volume =
      (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume := by
    have hfm_sq : Tendsto (fun m : ℕ ↦ ∫ x : E 3, (f m x) ^ 2 ∂volume) atTop
        (𝓝 ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume)) := by
      have hEq : ∀ m : ℕ, ∫ x : E 3, (f m x) ^ 2 ∂volume =
          (2 * Real.pi) ^ (-(3 : ℝ)) *
            ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 * Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2)) ∂volume := by
        intro m
        have h := integral_gMoll_mul_gMoll ν ν (show 0 < (2 : ℝ)⁻¹ ^ (φ m) by positivity)
          (show 0 < (2 : ℝ)⁻¹ ^ (φ m) by positivity)
        have hsq : (fun x : E 3 ↦ (f m x) ^ 2) = fun x ↦ gMoll ν ((2 : ℝ)⁻¹ ^ (φ m)) x * gMoll ν ((2 : ℝ)⁻¹ ^ (φ m)) x := by
          ext x; dsimp [f]; ring
        rw [hsq, h]
        congr 1
        have hre : (fun ξ : E 3 ↦ charFun ν ξ * (starRingEnd ℂ) (charFun ν ξ) *
            (Real.exp (-((((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 + ((2 : ℝ)⁻¹ ^ (φ m)) ^ 2) * ‖ξ‖ ^ 2) / 2) : ℝ)) =
            fun ξ : E 3 ↦ ((‖charFun ν ξ‖ ^ 2 * Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
          ext ξ; rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]; congr 3; ring
        rw [hre, integral_complex_ofReal, Complex.ofReal_re]
      simp_rw [hEq]
      refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖charFun ν ξ‖ ^ 2) ?_ hcf2 ?_ ?_)
      · intro m
        exact ((measurable_charFun.norm.pow_const 2).mul
          (by fun_prop : Continuous fun ξ : E 3 ↦ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2))).measurable).aestronglyMeasurable
      · intro m; refine ae_of_all _ fun ξ ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      · refine ae_of_all _ fun ξ ↦ ?_
        have ht0 : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (φ m)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hφ_tend
        have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2)))
            atTop (𝓝 (Real.exp (-(0 ^ 2 * ‖ξ‖ ^ 2)))) :=
          (Real.continuous_exp.tendsto _).comp (((ht0.pow 2).mul_const (‖ξ‖ ^ 2)).neg)
        simpa using tendsto_const_nhds.mul hexp
    have hfm_to_g : Tendsto (fun m : ℕ ↦ ∫ x : E 3, (f m x) ^ 2 ∂volume) atTop
        (𝓝 (∫ x : E 3, (g x) ^ 2 ∂volume)) := by
      have hdiff_le : ∀ m : ℕ,
          |∫ x : E 3, (f m x) ^ 2 ∂volume - ∫ x : E 3, (g x) ^ 2 ∂volume| ≤
          Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) *
            (Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) + 2 * Real.sqrt (∫ x : E 3, (g x) ^ 2 ∂volume)) := by
        intro m
        have hi_fg : Integrable (fun x : E 3 ↦ (f m x - g x) * g x) volume := by
          refine (((hf_sq_int m).add hg_sq_int).const_mul 2).mono'
            (((hf_cont m).measurable.sub hg_meas).mul hg_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          dsimp only [Pi.add_apply]
          have h1 : |f m x - g x| ≤ |f m x| + |g x| := abs_sub _ _
          have h2 : |f m x| * |g x| ≤ ((f m x) ^ 2 + (g x) ^ 2) / 2 := by
            have := sq_nonneg (|f m x| - |g x|); rw [sub_sq, sq_abs, sq_abs] at this; linarith
          nlinarith [abs_nonneg (f m x), abs_nonneg (g x), sq_abs (g x)]
        have hi_diff : Integrable (fun x : E 3 ↦ (f m x - g x) ^ 2) volume := by
          refine (((hf_sq_int m).add hg_sq_int).const_mul 2).mono'
            (((hf_cont m).measurable.sub hg_meas).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f m x + g x)]
        have hEq : ∫ x : E 3, (f m x) ^ 2 ∂volume - ∫ x : E 3, (g x) ^ 2 ∂volume =
            (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) + 2 * ∫ x : E 3, (f m x - g x) * g x ∂volume := by
          rw [← integral_sub (hf_sq_int m) hg_sq_int, ← integral_const_mul, ← integral_add hi_diff (hi_fg.const_mul 2)]
          refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        have hcs : |∫ x : E 3, (f m x - g x) * g x ∂volume| ≤
            Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) * Real.sqrt (∫ x : E 3, (g x) ^ 2 ∂volume) := by
          have h1 : |∫ x : E 3, (f m x - g x) * g x ∂volume| ≤ ∫ x : E 3, |f m x - g x| * |g x| ∂volume := by
            calc |∫ x : E 3, (f m x - g x) * g x ∂volume|
                ≤ ∫ x : E 3, |(f m x - g x) * g x| ∂volume := abs_integral_le_integral_abs
              _ = ∫ x : E 3, |f m x - g x| * |g x| ∂volume := by simp_rw [abs_mul]
          have hcs_e := lintegral_mul_le_sqrt_mul_sqrt_7d (μ := (volume : Measure (E 3)))
            (f := fun x ↦ ENNReal.ofReal |f m x - g x|) (g := fun x ↦ ENNReal.ofReal |g x|)
            (ENNReal.measurable_ofReal.comp ((hf_cont m).measurable.sub hg_meas).abs)
            (ENNReal.measurable_ofReal.comp hg_meas.abs)
          have hl : (∫⁻ x : E 3, ENNReal.ofReal |f m x - g x| * ENNReal.ofReal |g x| ∂volume) =
              ENNReal.ofReal (∫ x : E 3, |f m x - g x| * |g x| ∂volume) := by
            rw [ofReal_integral_eq_lintegral_ofReal (by simpa only [abs_mul] using hi_fg.abs)
              (ae_of_all _ fun _ ↦ by positivity)]
            exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (abs_nonneg _)).symm
          have hr1 : (∫⁻ x : E 3, (ENNReal.ofReal |f m x - g x|) ^ 2 ∂volume) =
              ENNReal.ofReal (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) := by
            rw [ofReal_integral_eq_lintegral_ofReal hi_diff (ae_of_all _ fun _ ↦ sq_nonneg _)]
            refine lintegral_congr fun x ↦ ?_
            rw [sq, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs]
          have hr2 : (∫⁻ x : E 3, (ENNReal.ofReal |g x|) ^ 2 ∂volume) =
              ENNReal.ofReal (∫ x : E 3, (g x) ^ 2 ∂volume) := by
            rw [ofReal_integral_eq_lintegral_ofReal hg_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
            refine lintegral_congr fun x ↦ ?_
            rw [sq, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs]
          rw [hl, hr1, hr2, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)] at hcs_e
          have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcs_e
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hreal
          exact h1.trans hreal
        rw [hEq]
        calc |(∫ x : E 3, (f m x - g x) ^ 2 ∂volume) + 2 * ∫ x : E 3, (f m x - g x) * g x ∂volume|
            ≤ |∫ x : E 3, (f m x - g x) ^ 2 ∂volume| + 2 * |∫ x : E 3, (f m x - g x) * g x ∂volume| := by
              have h := abs_add_le (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) (2 * ∫ x : E 3, (f m x - g x) * g x ∂volume)
              rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
          _ = (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) + 2 * |∫ x : E 3, (f m x - g x) * g x ∂volume| := by
              rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          _ ≤ (Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume)) ^ 2 +
                2 * (Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) * Real.sqrt (∫ x : E 3, (g x) ^ 2 ∂volume)) := by
              rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; linarith
          _ = _ := by ring
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hrhs_tend : Tendsto (fun m : ℕ ↦ Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) *
          (Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) + 2 * Real.sqrt (∫ x : E 3, (g x) ^ 2 ∂volume)))
          atTop (𝓝 0) := by
        have hsq : Tendsto (fun m : ℕ ↦ Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume)) atTop (𝓝 0) := by
          have h1 := (Real.continuous_sqrt.tendsto 0).comp hL2_tend
          simpa only [Function.comp_def, Real.sqrt_zero] using h1
        simpa using hsq.mul (hsq.add tendsto_const_nhds)
      rw [Metric.tendsto_atTop] at hrhs_tend
      obtain ⟨N, hN⟩ := hrhs_tend ε hε
      refine ⟨N, fun m hm ↦ ?_⟩
      have h1 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact (hdiff_le m).trans_lt h1
    exact tendsto_nhds_unique hfm_to_g hfm_sq
  have hL1_tend : Tendsto (fun m : ℕ ↦ ∫ x : E 3, |f m x - g x| ∂volume) atTop (𝓝 0) := by
    let B : Set (E 3) := Metric.closedBall (0 : E 3) (R₀ + 1)
    have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
    have hbound : ∀ m : ℕ, ∫ x : E 3, |f m x - g x| ∂volume ≤
        Real.sqrt (volume.real B) * Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) +
        2 ^ ((3 : ℝ) / 2) * Real.exp (-1 / (4 * ((2 : ℝ)⁻¹ ^ (φ m)) ^ 2)) * ν.real univ := by
      intro m
      have hi_abs : Integrable (fun x : E 3 ↦ |f m x - g x|) volume := ((hf_int m).sub hg_int).abs
      rw [← integral_add_compl hB_meas hi_abs]
      refine add_le_add ?_ ?_
      · have hcs_e := lintegral_mul_le_sqrt_mul_sqrt_7d (μ := (volume.restrict B))
          (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun x ↦ ENNReal.ofReal |f m x - g x|)
          measurable_const (ENNReal.measurable_ofReal.comp ((hf_cont m).measurable.sub hg_meas).abs)
        simp only [one_mul, one_pow, lintegral_const, Measure.restrict_apply_univ] at hcs_e
        have hl : ∫⁻ x in B, ENNReal.ofReal |f m x - g x| ∂volume =
            ENNReal.ofReal (∫ x in B, |f m x - g x| ∂volume) :=
          (ofReal_integral_eq_lintegral_ofReal hi_abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
        have hr2 : ∫⁻ x in B, (ENNReal.ofReal |f m x - g x|) ^ 2 ∂volume ≤
            ENNReal.ofReal (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) := by
          have hi_diff : Integrable (fun x : E 3 ↦ (f m x - g x) ^ 2) volume := by
            refine (((hf_sq_int m).add hg_sq_int).const_mul 2).mono'
              (((hf_cont m).measurable.sub hg_meas).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f m x + g x)]
          calc ∫⁻ x in B, (ENNReal.ofReal |f m x - g x|) ^ 2 ∂volume
              ≤ ∫⁻ x : E 3, (ENNReal.ofReal |f m x - g x|) ^ 2 ∂volume := setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal (∫ x : E 3, (f m x - g x) ^ 2 ∂volume) := by
                rw [ofReal_integral_eq_lintegral_ofReal hi_diff (ae_of_all _ fun _ ↦ sq_nonneg _)]
                refine lintegral_congr fun x ↦ ?_
                rw [sq, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs]
        have hstep : ENNReal.ofReal (∫ x in B, |f m x - g x| ∂volume) ≤
            ENNReal.ofReal (Real.sqrt (volume.real B) * Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume)) := by
          rw [hl] at hcs_e
          refine hcs_e.trans ?_
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num),
            ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
            Measure.real, ENNReal.ofReal_toReal hB_fin.ne]
          gcongr
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hstep
      · have hcongr : ∫ x in Bᶜ, |f m x - g x| ∂volume = ∫ x in Bᶜ, f m x ∂volume := by
          refine setIntegral_congr_fun hB_meas.compl fun x hx ↦ ?_
          have hnotB0 : x ∉ Metric.closedBall (0 : E 3) R₀ := fun h0 ↦ hx (by
            simp only [B, Metric.mem_closedBall, dist_zero_right] at h0 ⊢; linarith)
          rw [hg_supp x hnotB0, sub_zero, abs_of_nonneg (hf_nn m x)]
        rw [hcongr]
        exact gMoll_tail_L1_le ν hR₀ (by positivity) hsupp
    have ht1 : Tendsto (fun m : ℕ ↦ Real.sqrt (volume.real B) * Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun m : ℕ ↦ Real.sqrt (∫ x : E 3, (f m x - g x) ^ 2 ∂volume)) atTop (𝓝 0) := by
        have h1 := (Real.continuous_sqrt.tendsto 0).comp hL2_tend
        simpa only [Function.comp_def, Real.sqrt_zero] using h1
      simpa using hsq.const_mul (Real.sqrt (volume.real B))
    have ht2 : Tendsto (fun m : ℕ ↦ 2 ^ ((3 : ℝ) / 2) * Real.exp (-1 / (4 * ((2 : ℝ)⁻¹ ^ (φ m)) ^ 2)) * ν.real univ)
        atTop (𝓝 0) := by
      have ht0 : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (φ m)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hφ_tend
      have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-1 / (4 * ((2 : ℝ)⁻¹ ^ (φ m)) ^ 2))) atTop (𝓝 0) := by
        have htop : Tendsto (fun m : ℕ ↦ 4 * ((2 : ℝ)⁻¹ ^ (φ m)) ^ 2) atTop (𝓝 0) := by
          simpa using (ht0.pow 2).const_mul 4
        refine squeeze_zero (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_) htop
        set u : ℝ := 4 * ((2 : ℝ)⁻¹ ^ (φ m)) ^ 2
        have hu : 0 < u := by positivity
        have h1 : 1 / u ≤ Real.exp (1 / u) := by linarith [Real.add_one_le_exp (1 / u)]
        rw [neg_div, Real.exp_neg]
        have hinv := inv_anti₀ (show 0 < 1 / u by positivity) h1
        have heq : (1 / u)⁻¹ = u := by rw [one_div, inv_inv]
        exact hinv.trans_eq heq
      simpa using (hexp0.const_mul (2 ^ ((3 : ℝ) / 2))).mul_const (ν.real univ)
    refine squeeze_zero (fun m ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound ?_
    simpa using ht1.add ht2
  have hfHat_eq : ∀ ξ : E 3, fHat3 g ξ = charFun ν ξ := by
    intro ξ
    have ht_fm : Tendsto (fun m : ℕ ↦ fHat3 (f m) ξ) atTop (𝓝 (charFun ν ξ)) := by
      have hfm_eq : ∀ m : ℕ, fHat3 (f m) ξ = charFun ν ξ * ((Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) :=
        fun m ↦ fHat3_gMoll ν (show 0 < (2 : ℝ)⁻¹ ^ (φ m) by positivity) ξ
      simp_rw [hfm_eq]
      have ht0 : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (φ m)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hφ_tend
      have hexp : Tendsto (fun m : ℕ ↦ ((Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ))
          atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ ↦ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2) / 2))
            atTop (𝓝 (Real.exp (-(0 ^ 2 * ‖ξ‖ ^ 2) / 2))) :=
          (Real.continuous_exp.tendsto _).comp ((((ht0.pow 2).mul_const (‖ξ‖ ^ 2)).neg).div_const 2)
        simp only [zero_pow two_ne_zero, zero_mul, neg_zero, zero_div, Real.exp_zero] at h1
        have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
        simpa only [Function.comp_def, Complex.ofReal_one] using h2
      simpa using tendsto_const_nhds.mul hexp
    have ht_g : Tendsto (fun m : ℕ ↦ fHat3 (f m) ξ) atTop (𝓝 (fHat3 g ξ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hL1_tend
      unfold fHat3
      have hi1 : Integrable (fun x : E 3 ↦ (f m x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)) volume :=
        (hf_int m).norm.mono' ((Complex.continuous_ofReal.measurable.comp (hf_cont m).measurable).mul
          (by fun_prop : Continuous fun x : E 3 ↦ Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)).measurable).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one])
      have hi2 : Integrable (fun x : E 3 ↦ (g x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)) volume :=
        hg_int.norm.mono' ((Complex.continuous_ofReal.measurable.comp hg_meas).mul
          (by fun_prop : Continuous fun x : E 3 ↦ Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)).measurable).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one])
      rw [← integral_sub hi1 hi2]
      calc ‖∫ x : E 3, ((f m x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) -
              (g x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)) ∂volume‖
          ≤ ∫ x : E 3, ‖(f m x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) -
              (g x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ = ∫ x : E 3, |f m x - g x| ∂volume := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
    exact tendsto_nhds_unique ht_g ht_fm
  have hshift_eq : ∀ y : E 3, ∫ x : E 3, (g (x + y) - g x) ^ 2 ∂volume =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
          ‖charFun ν ξ‖ ^ 2 ∂volume := by
    intro y
    have hrhs_tend : Tendsto (fun m : ℕ ↦ ∫ x : E 3, (f m (x + y) - f m x) ^ 2 ∂volume) atTop
        (𝓝 ((2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
            ‖charFun ν ξ‖ ^ 2 ∂volume)) := by
      have hEq : ∀ m : ℕ, ∫ x : E 3, (f m (x + y) - f m x) ^ 2 ∂volume =
          (2 * Real.pi) ^ (-(3 : ℝ)) *
            ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
              ‖charFun ν ξ‖ ^ 2 * Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2)) ∂volume :=
        fun m ↦ integral_gMoll_shift_sub_sq ν (by positivity) y
      simp_rw [hEq]
      refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun ξ ↦ 4 * ‖charFun ν ξ‖ ^ 2)
        ?_ (hcf2.const_mul 4) ?_ ?_)
      · intro m
        exact (((by fun_prop : Continuous fun ξ : E 3 ↦
            ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2).measurable.mul
          (measurable_charFun.norm.pow_const 2)).mul
          (by fun_prop : Continuous fun ξ : E 3 ↦ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2))).measurable).aestronglyMeasurable
      · intro m; refine ae_of_all _ fun ξ ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
        have h4 : ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤ 4 :=
          (norm_cexp_neg_I_sub_one_sq_le _).trans (min_le_left _ _)
        have he : Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        calc ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 * ‖charFun ν ξ‖ ^ 2 *
              Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2))
            ≤ 4 * ‖charFun ν ξ‖ ^ 2 * 1 := by gcongr
          _ = 4 * ‖charFun ν ξ‖ ^ 2 := mul_one _
      · refine ae_of_all _ fun ξ ↦ ?_
        have ht0 : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (φ m)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hφ_tend
        have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ m)) ^ 2 * ‖ξ‖ ^ 2)))
            atTop (𝓝 (Real.exp (-(0 ^ 2 * ‖ξ‖ ^ 2)))) :=
          (Real.continuous_exp.tendsto _).comp (((ht0.pow 2).mul_const (‖ξ‖ ^ 2)).neg)
        simpa using tendsto_const_nhds.mul hexp
    have hlhs_tend : Tendsto (fun m : ℕ ↦ ∫ x : E 3, (f m (x + y) - f m x) ^ 2 ∂volume) atTop
        (𝓝 (∫ x : E 3, (g (x + y) - g x) ^ 2 ∂volume)) := by
      let Δg : E 3 → ℝ := fun x ↦ g (x + y) - g x
      let Δf : ℕ → E 3 → ℝ := fun m x ↦ f m (x + y) - f m x
      have hΔg_sq : Integrable (fun x : E 3 ↦ (Δg x) ^ 2) volume := by
        refine (((hg_sq_int.comp_add_right y).add hg_sq_int).const_mul 2).mono'
          (((hg_meas.comp (measurable_id.add_const y)).sub hg_meas).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Δg, Pi.add_apply]; nlinarith [sq_nonneg (g (x + y) + g x)]
      have hΔf_sq : ∀ m, Integrable (fun x : E 3 ↦ (Δf m x) ^ 2) volume := fun m ↦ by
        refine ((((hf_sq_int m).comp_add_right y).add (hf_sq_int m)).const_mul 2).mono'
          ((((hf_cont m).comp (continuous_id.add continuous_const)).sub (hf_cont m)).pow 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Δf, Pi.add_apply]; nlinarith [sq_nonneg (f m (x + y) + f m x)]
      have hΔdiff_le : ∀ m, ∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume ≤ 4 * ∫ x : E 3, (f m x - g x) ^ 2 ∂volume := by
        intro m
        have hi_diff : Integrable (fun x : E 3 ↦ (f m x - g x) ^ 2) volume := by
          refine (((hf_sq_int m).add hg_sq_int).const_mul 2).mono'
            (((hf_cont m).measurable.sub hg_meas).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f m x + g x)]
        have hi_Δdiff : Integrable (fun x : E 3 ↦ (Δf m x - Δg x) ^ 2) volume := by
          refine (((hi_diff.comp_add_right y).add hi_diff).const_mul 2).mono'
            (((((hf_cont m).measurable.comp (measurable_id.add_const y)).sub (hf_cont m).measurable).sub
              ((hg_meas.comp (measurable_id.add_const y)).sub hg_meas)).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          dsimp only [Δf, Δg, Pi.add_apply]
          nlinarith [sq_nonneg ((f m (x + y) - g (x + y)) + (f m x - g x))]
        calc ∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume
            ≤ ∫ x : E 3, (2 * (f m (x + y) - g (x + y)) ^ 2 + 2 * (f m x - g x) ^ 2) ∂volume := by
              refine integral_mono hi_Δdiff (((hi_diff.comp_add_right y).const_mul 2).add (hi_diff.const_mul 2)) fun x ↦ ?_
              dsimp only [Δf, Δg, Pi.add_apply]
              nlinarith [sq_nonneg ((f m (x + y) - g (x + y)) + (f m x - g x))]
          _ = 2 * ∫ x : E 3, (f m (x + y) - g (x + y)) ^ 2 ∂volume + 2 * ∫ x : E 3, (f m x - g x) ^ 2 ∂volume := by
              rw [integral_add ((hi_diff.comp_add_right y).const_mul 2) (hi_diff.const_mul 2),
                integral_const_mul, integral_const_mul]
          _ = 4 * ∫ x : E 3, (f m x - g x) ^ 2 ∂volume := by
              rw [integral_add_right_eq_self (fun x : E 3 ↦ (f m x - g x) ^ 2) y]; ring
      have hΔdiff_tend : Tendsto (fun m : ℕ ↦ ∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hΔdiff_le
          (by simpa using hL2_tend.const_mul 4)
      have hdiff_le : ∀ m : ℕ,
          |∫ x : E 3, (Δf m x) ^ 2 ∂volume - ∫ x : E 3, (Δg x) ^ 2 ∂volume| ≤
          Real.sqrt (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) *
            (Real.sqrt (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) + 2 * Real.sqrt (∫ x : E 3, (Δg x) ^ 2 ∂volume)) := by
        intro m
        have hΔf_m : Measurable (Δf m) :=
          ((hf_cont m).measurable.comp (measurable_id.add_const y)).sub (hf_cont m).measurable
        have hΔg_m : Measurable Δg := (hg_meas.comp (measurable_id.add_const y)).sub hg_meas
        have hi_diff : Integrable (fun x : E 3 ↦ (Δf m x - Δg x) ^ 2) volume := by
          refine (((hΔf_sq m).add hΔg_sq).const_mul 2).mono'
            ((hΔf_m.sub hΔg_m).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (Δf m x + Δg x)]
        have hi_fg : Integrable (fun x : E 3 ↦ (Δf m x - Δg x) * Δg x) volume := by
          refine (((hi_diff.add hΔg_sq).div_const 2)).mono'
            ((hΔf_m.sub hΔg_m).mul hΔg_m).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          dsimp only [Pi.add_apply]
          have := sq_nonneg (|Δf m x - Δg x| - |Δg x|)
          rw [sub_sq, sq_abs, sq_abs] at this; linarith
        have hEq : ∫ x : E 3, (Δf m x) ^ 2 ∂volume - ∫ x : E 3, (Δg x) ^ 2 ∂volume =
            (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) + 2 * ∫ x : E 3, (Δf m x - Δg x) * Δg x ∂volume := by
          rw [← integral_sub (hΔf_sq m) hΔg_sq, ← integral_const_mul, ← integral_add hi_diff (hi_fg.const_mul 2)]
          refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        have hcs : |∫ x : E 3, (Δf m x - Δg x) * Δg x ∂volume| ≤
            Real.sqrt (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) * Real.sqrt (∫ x : E 3, (Δg x) ^ 2 ∂volume) := by
          have h1 : |∫ x : E 3, (Δf m x - Δg x) * Δg x ∂volume| ≤ ∫ x : E 3, |Δf m x - Δg x| * |Δg x| ∂volume := by
            calc |∫ x : E 3, (Δf m x - Δg x) * Δg x ∂volume|
                ≤ ∫ x : E 3, |(Δf m x - Δg x) * Δg x| ∂volume := abs_integral_le_integral_abs
              _ = ∫ x : E 3, |Δf m x - Δg x| * |Δg x| ∂volume := by simp_rw [abs_mul]
          have hcs_e := lintegral_mul_le_sqrt_mul_sqrt_7d (μ := (volume : Measure (E 3)))
            (f := fun x ↦ ENNReal.ofReal |Δf m x - Δg x|) (g := fun x ↦ ENNReal.ofReal |Δg x|)
            (ENNReal.measurable_ofReal.comp (hΔf_m.sub hΔg_m).abs)
            (ENNReal.measurable_ofReal.comp hΔg_m.abs)
          have hl : (∫⁻ x : E 3, ENNReal.ofReal |Δf m x - Δg x| * ENNReal.ofReal |Δg x| ∂volume) =
              ENNReal.ofReal (∫ x : E 3, |Δf m x - Δg x| * |Δg x| ∂volume) := by
            rw [ofReal_integral_eq_lintegral_ofReal (by simpa only [abs_mul] using hi_fg.abs)
              (ae_of_all _ fun _ ↦ by positivity)]
            exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (abs_nonneg _)).symm
          have hr1 : (∫⁻ x : E 3, (ENNReal.ofReal |Δf m x - Δg x|) ^ 2 ∂volume) =
              ENNReal.ofReal (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) := by
            rw [ofReal_integral_eq_lintegral_ofReal hi_diff (ae_of_all _ fun _ ↦ sq_nonneg _)]
            refine lintegral_congr fun x ↦ ?_
            rw [sq, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs]
          have hr2 : (∫⁻ x : E 3, (ENNReal.ofReal |Δg x|) ^ 2 ∂volume) =
              ENNReal.ofReal (∫ x : E 3, (Δg x) ^ 2 ∂volume) := by
            rw [ofReal_integral_eq_lintegral_ofReal hΔg_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
            refine lintegral_congr fun x ↦ ?_
            rw [sq, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq, sq_abs]
          rw [hl, hr1, hr2, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)] at hcs_e
          have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcs_e
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hreal
          exact h1.trans hreal
        rw [hEq]
        calc |(∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) + 2 * ∫ x : E 3, (Δf m x - Δg x) * Δg x ∂volume|
            ≤ |∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume| + 2 * |∫ x : E 3, (Δf m x - Δg x) * Δg x ∂volume| := by
              have h := abs_add_le (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) (2 * ∫ x : E 3, (Δf m x - Δg x) * Δg x ∂volume)
              rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
          _ = (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) + 2 * |∫ x : E 3, (Δf m x - Δg x) * Δg x ∂volume| := by
              rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          _ ≤ (Real.sqrt (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume)) ^ 2 +
                2 * (Real.sqrt (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) * Real.sqrt (∫ x : E 3, (Δg x) ^ 2 ∂volume)) := by
              rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; linarith
          _ = _ := by ring
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hrt : Tendsto (fun m : ℕ ↦ Real.sqrt (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) *
          (Real.sqrt (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume) + 2 * Real.sqrt (∫ x : E 3, (Δg x) ^ 2 ∂volume)))
          atTop (𝓝 0) := by
        have hsq : Tendsto (fun m : ℕ ↦ Real.sqrt (∫ x : E 3, (Δf m x - Δg x) ^ 2 ∂volume)) atTop (𝓝 0) := by
          have h1 := (Real.continuous_sqrt.tendsto 0).comp hΔdiff_tend
          simpa only [Function.comp_def, Real.sqrt_zero] using h1
        simpa using hsq.mul (hsq.add tendsto_const_nhds)
      rw [Metric.tendsto_atTop] at hrt
      obtain ⟨N, hN⟩ := hrt ε hε
      refine ⟨N, fun m hm ↦ ?_⟩
      have h1 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact (hdiff_le m).trans_lt h1
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
  exact ⟨hg_meas, hg_nn, hg_supp, hg_int, hg_sq_int, hg_L2_eq, hfHat_eq, hshift_eq⟩

/-! ### Part 2: Pointwise Truncation Plancherel Bound for `h = min(g, M_tr)` -/

/-- **Pointwise Truncation Plancherel Theorem** for `h = min(g, M_tr)`. -/
theorem truncation_plancherel_bound (ν : Measure (E 3)) [IsFiniteMeasure ν]
    (hcf2 : Integrable (fun ξ : E 3 ↦ ‖charFun ν ξ‖ ^ 2) volume)
    {g : E 3 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hg_sq : Integrable (fun x : E 3 ↦ (g x) ^ 2) volume)
    (hg_L2 : ∫ x : E 3, (g x) ^ 2 ∂volume = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume)
    (hg_shift : ∀ y : E 3, ∫ x : E 3, (g (x + y) - g x) ^ 2 ∂volume =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
          ‖charFun ν ξ‖ ^ 2 ∂volume)
    {M_tr : ℝ} (hM : 0 < M_tr) :
    let h : E 3 → ℝ := fun x ↦ min (g x) M_tr
    let ν_h : Measure (E 3) := volume.withDensity (fun x ↦ ENNReal.ofReal (h x))
    (∫ x : E 3, (g x - h x) ∂volume ≤ (1 / M_tr) * (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume) ∧
    (∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun ν_h ξ‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume)) ∧
    (∀ t : ℝ, 0 < t →
      ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun ν_h ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (2 * ∫ ξ : E 3, min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) *
          ‖charFun ν ξ‖ ^ 2 ∂volume)) := by
  intro h ν_h
  have hh_meas : Measurable h := hg_meas.min measurable_const
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ le_min (hg_nn x) hM.le
  have hh_le_g : ∀ x, h x ≤ g x := fun x ↦ min_le_left _ _
  have hh_int : Integrable h volume :=
    hg_int.mono' hh_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hh_nn x)]; exact hh_le_g x)
  have hh_sq : Integrable (fun x : E 3 ↦ (h x) ^ 2) volume :=
    hg_sq.mono' (hh_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hh_nn x) (hh_le_g x) 2)
  have hpi_inv : ENNReal.ofReal ((2 * Real.pi) ^ (3 : ℝ)) * ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity),
      show (3 : ℝ) + -(3 : ℝ) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  have hlost : ∫ x : E 3, (g x - h x) ∂volume ≤
      (1 / M_tr) * (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume := by
    calc ∫ x : E 3, (g x - h x) ∂volume
        ≤ (1 / M_tr) * ∫ x : E 3, (g x) ^ 2 ∂volume :=
          integral_sub_min_le hg_nn (hg_int.sub hh_int) hg_sq hM
      _ = (1 / M_tr) * ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume) := by rw [hg_L2]
      _ = _ := by ring
  have htot : ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun ν_h ξ‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume) := by
    have hp := plancherel_upper_of_L1_L2 hh_meas hh_int hh_sq
    simp_rw [← charFun_withDensity_eq_fHat3 hh_meas hh_nn] at hp
    have hsq_le : ∫ x : E 3, (h x) ^ 2 ∂volume ≤ ∫ x : E 3, (g x) ^ 2 ∂volume :=
      integral_mono hh_sq hg_sq fun x ↦ pow_le_pow_left₀ (hh_nn x) (hh_le_g x) 2
    have h1 : ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
        ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun ν_h ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume) := by
      rw [← hg_L2]
      exact hp.trans (ENNReal.ofReal_le_ofReal hsq_le)
    calc ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun ν_h ξ‖ ^ 2) ∂volume
        = ENNReal.ofReal ((2 * Real.pi) ^ (3 : ℝ)) *
            (ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
              ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun ν_h ξ‖ ^ 2) ∂volume) := by
          rw [← mul_assoc, hpi_inv, one_mul]
      _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ (3 : ℝ)) *
            ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume) :=
          mul_le_mul' le_rfl h1
      _ = ENNReal.ofReal (∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 ∂volume) := by
          rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, hpi_inv, one_mul]
  have htail : ∀ t : ℝ, 0 < t →
      ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun ν_h ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (2 * ∫ ξ : E 3, min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) *
          ‖charFun ν ξ‖ ^ 2 ∂volume) := by
    intro t ht
    have hshift_y : ∀ y : E 3,
        ∫⁻ ξ : E 3, ENNReal.ofReal (‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
          ‖charFun ν_h ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
          ‖charFun ν ξ‖ ^ 2 ∂volume) := by
      intro y
      let Δh : E 3 → ℝ := fun x ↦ h (x + y) - h x
      have hΔh_m : Measurable Δh := (hh_meas.comp (measurable_id.add_const y)).sub hh_meas
      have hΔh_1 : Integrable Δh volume := (hh_int.comp_add_right y).sub hh_int
      have hΔh_2 : Integrable (fun x : E 3 ↦ (Δh x) ^ 2) volume := by
        refine (((hh_sq.comp_add_right y).add hh_sq).const_mul 2).mono'
          (hΔh_m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Δh, Pi.add_apply]; nlinarith [sq_nonneg (h (x + y) + h x)]
      have hΔg_2 : Integrable (fun x : E 3 ↦ (g (x + y) - g x) ^ 2) volume := by
        refine (((hg_sq.comp_add_right y).add hg_sq).const_mul 2).mono'
          (((hg_meas.comp (measurable_id.add_const y)).sub hg_meas).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (g (x + y) + g x)]
      have hfHat_Δh : ∀ ξ : E 3, fHat3 Δh ξ =
          (Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1) * charFun ν_h ξ := by
        intro ξ
        rw [charFun_withDensity_eq_fHat3 hh_meas hh_nn ξ, fHat3, fHat3]
        have hi1 : Integrable (fun x : E 3 ↦ (h (x + y) : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)) volume :=
          (hh_int.comp_add_right y).norm.mono'
            ((Complex.continuous_ofReal.measurable.comp (hh_meas.comp (measurable_id.add_const y))).mul
              (by fun_prop : Continuous fun x : E 3 ↦ Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)).measurable).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one])
        have hi2 : Integrable (fun x : E 3 ↦ (h x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)) volume :=
          hh_int.norm.mono' ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
            (by fun_prop : Continuous fun x : E 3 ↦ Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)).measurable).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one])
        have h1 : ∫ x : E 3, (Δh x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) ∂volume =
            (∫ x : E 3, (h (x + y) : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) ∂volume) -
            (∫ x : E 3, (h x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) ∂volume) := by
          rw [← integral_sub hi1 hi2]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only [Δh]; rw [Complex.ofReal_sub, sub_mul]
        rw [h1, sub_mul, one_mul]
        congr 1
        have hsh : ∫ x : E 3, (h (x + y) : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) ∂volume =
            ∫ z : E 3, (h z : ℂ) * Complex.exp ((inner ℝ (z - y) ξ : ℝ) * Complex.I) ∂volume := by
          rw [← integral_add_right_eq_self (fun z : E 3 ↦ (h z : ℂ) * Complex.exp ((inner ℝ (z - y) ξ : ℝ) * Complex.I)) y]
          refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [add_sub_cancel_right])
        rw [hsh, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        have hph : Complex.exp ((inner ℝ (z - y) ξ : ℝ) * Complex.I) =
            Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) * Complex.exp ((inner ℝ z ξ : ℝ) * Complex.I) := by
          rw [← Complex.exp_add, inner_sub_left]; congr 1; push_cast; ring
        rw [hph]; ring
      have hp := plancherel_upper_of_L1_L2 hΔh_m hΔh_1 hΔh_2
      have hnorm_sq : ∀ ξ : E 3, ‖fHat3 Δh ξ‖ ^ 2 =
          ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 * ‖charFun ν_h ξ‖ ^ 2 := fun ξ ↦ by
        rw [hfHat_Δh ξ, norm_mul, mul_pow]
      simp_rw [hnorm_sq] at hp
      have hcontr : ∫ x : E 3, (Δh x) ^ 2 ∂volume ≤ ∫ x : E 3, (g (x + y) - g x) ^ 2 ∂volume := by
        refine integral_mono hΔh_2 hΔg_2 fun x ↦ ?_
        have hlip := abs_min_sub_min_le (g (x + y)) (g x) M_tr
        calc (Δh x) ^ 2 = |min (g (x + y)) M_tr - min (g x) M_tr| ^ 2 := (sq_abs _).symm
          _ ≤ |g (x + y) - g x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
          _ = (g (x + y) - g x) ^ 2 := sq_abs _
      have h1 : ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
          ∫⁻ ξ : E 3, ENNReal.ofReal (‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
            ‖charFun ν_h ξ‖ ^ 2) ∂volume ≤
          ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ)) *
            ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
              ‖charFun ν ξ‖ ^ 2 ∂volume) := by
        rw [← hg_shift y]
        exact hp.trans (ENNReal.ofReal_le_ofReal hcontr)
      calc ∫⁻ ξ : E 3, ENNReal.ofReal (‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
            ‖charFun ν_h ξ‖ ^ 2) ∂volume
          = ENNReal.ofReal ((2 * Real.pi) ^ (3 : ℝ)) *
              (ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
                ∫⁻ ξ : E 3, ENNReal.ofReal (‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
                  ‖charFun ν_h ξ‖ ^ 2) ∂volume) := by rw [← mul_assoc, hpi_inv, one_mul]
        _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ (3 : ℝ)) *
              ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ)) *
                ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
                  ‖charFun ν ξ‖ ^ 2 ∂volume) := mul_le_mul' le_rfl h1
        _ = ENNReal.ofReal (∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
              ‖charFun ν ξ‖ ^ 2 ∂volume) := by
            rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, hpi_inv, one_mul]
    let Q : Set (E 3) := {y : E 3 | ∀ j : Fin 3, |y j| ≤ Real.pi * t}
    have hQ_meas : MeasurableSet Q := by
      have hEq : Q = ⋂ j : Fin 3, {y : E 3 | |y j| ≤ Real.pi * t} := by ext y; simp [Q]
      rw [hEq]
      exact MeasurableSet.iInter fun j ↦
        (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ j)) continuous_const).measurableSet
    have hQ_vol : (volume : Measure (E 3)) Q = ENNReal.ofReal ((2 * Real.pi * t) ^ 3) := by
      have hmp := PiLp.volume_preserving_ofLp (Fin 3)
      have hpre : Q = WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 3 ↦ Icc (-(Real.pi * t)) (Real.pi * t)) := by
        ext y; simp [Q, abs_le, Pi.le_def, forall_and]
      rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
      change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi, Fin.prod_univ_three, Real.volume_Icc,
        show Real.pi * t - -(Real.pi * t) = 2 * Real.pi * t by ring,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hQ_fin : volume Q < ⊤ := hQ_vol ▸ ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
    haveI : IsFiniteMeasure ν_h := ⟨by
      dsimp [ν_h]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lt_of_le_of_lt (ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn)).ge ENNReal.ofReal_lt_top⟩
    have hm_lhs : Measurable (Function.uncurry fun y ξ : E 3 ↦
        ENNReal.ofReal (‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
          ‖charFun ν_h ξ‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((by fun_prop : Continuous fun p : E 3 × E 3 ↦
        ‖Complex.exp (-((inner ℝ p.1 p.2 : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2).measurable.mul
        ((measurable_charFun.norm.pow_const 2).comp measurable_snd))
    have hswap_lhs : ENNReal.ofReal ((2 * Real.pi * t) ^ (-3 : ℤ)) *
          ∫⁻ y in Q, ∫⁻ ξ : E 3, ENNReal.ofReal (‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
            ‖charFun ν_h ξ‖ ^ 2) ∂volume ∂volume =
        ∫⁻ ξ : E 3, ENNReal.ofReal (diffMult3 t ξ * ‖charFun ν_h ξ‖ ^ 2) ∂volume := by
      rw [lintegral_lintegral_swap hm_lhs.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ξ ↦ ?_
      have hi_y : IntegrableOn (fun y : E 3 ↦ ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
          ‖charFun ν_h ξ‖ ^ 2) Q volume := by
        have h1 : Integrable (fun y : E 3 ↦ ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2) (volume.restrict Q) :=
          Integrable.of_bound (by fun_prop : Continuous fun y : E 3 ↦
            ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2).aestronglyMeasurable 4
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact (norm_cexp_neg_I_sub_one_sq_le _).trans (min_le_left _ _))
        exact h1.mul_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hi_y (ae_of_all _ fun _ ↦ by positivity),
        integral_mul_const, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; unfold diffMult3; ring
    have hprod_rhs : Integrable (Function.uncurry fun y ξ : E 3 ↦
        ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 * ‖charFun ν ξ‖ ^ 2)
        ((volume.restrict Q).prod volume) := by
      refine ((integrable_const (4 : ℝ) (μ := volume.restrict Q)).mul_prod hcf2).mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · exact ((by fun_prop : Continuous fun p : E 3 × E 3 ↦
          ‖Complex.exp (-((inner ℝ p.1 p.2 : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2).measurable.mul
          ((measurable_charFun.norm.pow_const 2).comp measurable_snd)).aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right ((norm_cexp_neg_I_sub_one_sq_le _).trans (min_le_left _ _)) (sq_nonneg _)
    have hswap_rhs : ENNReal.ofReal ((2 * Real.pi * t) ^ (-3 : ℤ)) *
          ∫⁻ y in Q, ENNReal.ofReal (∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
            ‖charFun ν ξ‖ ^ 2 ∂volume) ∂volume =
        ENNReal.ofReal (∫ ξ : E 3, diffMult3 t ξ * ‖charFun ν ξ‖ ^ 2 ∂volume) := by
      have hi_left : Integrable (fun y : E 3 ↦ ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
            ‖charFun ν ξ‖ ^ 2 ∂volume) (volume.restrict Q) := hprod_rhs.integral_prod_left
      have hswap_int : ∫ y in Q, ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
            ‖charFun ν ξ‖ ^ 2 ∂volume ∂volume =
          ∫ ξ : E 3, ∫ y in Q, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
            ‖charFun ν ξ‖ ^ 2 ∂volume ∂volume := integral_integral_swap hprod_rhs
      rw [← ofReal_integral_eq_lintegral_ofReal hi_left
          (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ by positivity),
        hswap_int, ← ENNReal.ofReal_mul (show 0 ≤ (2 * Real.pi * t) ^ (-3 : ℤ) by positivity), ← integral_const_mul]
      congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only; rw [integral_mul_const]; unfold diffMult3; ring
    have havg : ∫⁻ ξ : E 3, ENNReal.ofReal (diffMult3 t ξ * ‖charFun ν_h ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (∫ ξ : E 3, diffMult3 t ξ * ‖charFun ν ξ‖ ^ 2 ∂volume) := by
      rw [← hswap_lhs, ← hswap_rhs]
      exact mul_le_mul' le_rfl (setLIntegral_mono' hQ_meas fun y _ ↦ hshift_y y)
    have hS_meas : MeasurableSet {ξ : E 3 | t⁻¹ ≤ ‖ξ‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    have hlhs_ge : ENNReal.ofReal ((1 : ℝ) / 2) *
          ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun ν_h ξ‖ ^ 2) ∂volume ≤
        ∫⁻ ξ : E 3, ENNReal.ofReal (diffMult3 t ξ * ‖charFun ν_h ξ‖ ^ 2) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' hS_meas fun ξ hξ ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (half_le_diffMult3 ht hξ) (sq_nonneg _))
    have hrhs_le : ∫ ξ : E 3, diffMult3 t ξ * ‖charFun ν ξ‖ ^ 2 ∂volume ≤
        ∫ ξ : E 3, min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun ν ξ‖ ^ 2 ∂volume := by
      have hi1 : Integrable (fun ξ : E 3 ↦ diffMult3 t ξ * ‖charFun ν ξ‖ ^ 2) volume := by
        have h1 := hprod_rhs.integral_prod_right
        have hEq : (fun ξ : E 3 ↦ diffMult3 t ξ * ‖charFun ν ξ‖ ^ 2) =
            fun ξ ↦ (2 * Real.pi * t) ^ (-3 : ℤ) *
              ∫ y in Q, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 * ‖charFun ν ξ‖ ^ 2 ∂volume := by
          ext ξ; unfold diffMult3; rw [integral_mul_const]; ring
        rw [hEq]; exact h1.const_mul _
      have hi2 : Integrable (fun ξ : E 3 ↦ min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun ν ξ‖ ^ 2) volume := by
        refine (hcf2.const_mul 4).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
        · exact ((measurable_const.min (by fun_prop : Continuous fun ξ : E 3 ↦
            9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2).measurable).mul (measurable_charFun.norm.pow_const 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (le_min (by norm_num) (by positivity)) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      exact integral_mono hi1 hi2 fun ξ ↦ mul_le_mul_of_nonneg_right (diffMult3_le ht ξ) (sq_nonneg _)
    have h2inv : ENNReal.ofReal 2 * ENNReal.ofReal ((1 : ℝ) / 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    calc ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun ν_h ξ‖ ^ 2) ∂volume
        = ENNReal.ofReal 2 * (ENNReal.ofReal ((1 : ℝ) / 2) *
            ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun ν_h ξ‖ ^ 2) ∂volume) := by
          rw [← mul_assoc, h2inv, one_mul]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (∫ ξ : E 3, diffMult3 t ξ * ‖charFun ν ξ‖ ^ 2 ∂volume) :=
          mul_le_mul' le_rfl (hlhs_ge.trans havg)
      _ ≤ ENNReal.ofReal (2 * ∫ ξ : E 3, min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun ν ξ‖ ^ 2 ∂volume) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrhs_le (by norm_num))
  exact ⟨hlost, htot, htail⟩

/-! ### Part 3: Jointly Measurable 3D `L²` Density & Modular Bounds `(2.4)`, Gaussian Band, and `(2.5)` -/

/-- Radius `R₀` covering `PA M (splitZ k' x)` for all `M ∈ box k' 3 b'` and `‖x‖ ≤ R_K`. -/
lemma norm_PA_splitZ_le {k' : ℕ} {b' R_K : ℝ} (hb' : 0 ≤ b') (hR : 0 ≤ R_K)
    {M : Mat k' 3} (hM : M ∈ box k' 3 b') {x : Z (k' + 1) 2} (hx : ‖x‖ ≤ R_K) :
    ‖PA M (splitZ k' x)‖ ≤ (2 + 3 * b' * (k' : ℝ)) * R_K := by
  have hx1 : ‖x.1‖ ≤ R_K := (le_max_left _ _).trans hx
  have hx2 : ‖x.2‖ ≤ R_K := (le_max_right _ _).trans hx
  have hcoord : ∀ a : Fin 3, |PA M (splitZ k' x) a| ≤ (1 + b' * (k' : ℝ)) * R_K := by
    intro a; unfold PA; rw [PiLp.sub_apply]
    have hsnd : |(splitZ k' x).2 a| ≤ R_K := by
      refine Fin.cases ?_ (fun i ↦ ?_) a
      · simpa [splitZ] using (PiLp.norm_apply_le x.1 0).trans hx1
      · simpa [splitZ] using (PiLp.norm_apply_le x.2 i).trans hx2
    have hmul : |(Matrix.toEuclideanLin M (splitZ k' x).1) a| ≤ b' * (k' : ℝ) * R_K := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      calc |∑ j : Fin k', M a j * (splitZ k' x).1 j|
          ≤ ∑ j : Fin k', |M a j * (splitZ k' x).1 j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k', (b' * R_K) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hxj : |(splitZ k' x).1 j| ≤ R_K := by
              simpa [splitZ] using (PiLp.norm_apply_le x.1 j.succ).trans hx1
            exact mul_le_mul (hM a j) hxj (abs_nonneg _) hb'
        _ = (k' : ℝ) * (b' * R_K) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = b' * (k' : ℝ) * R_K := by ring
    calc |(splitZ k' x).2 a - (Matrix.toEuclideanLin M (splitZ k' x).1) a|
        ≤ |(splitZ k' x).2 a| + |(Matrix.toEuclideanLin M (splitZ k' x).1) a| := abs_sub _ _
      _ ≤ R_K + b' * (k' : ℝ) * R_K := add_le_add hsnd hmul
      _ = (1 + b' * (k' : ℝ)) * R_K := by ring
  have hsq : ‖PA M (splitZ k' x)‖ ^ 2 ≤ ((2 + 3 * b' * (k' : ℝ)) * R_K) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2
    simp only [Real.norm_eq_abs]
    nlinarith [show (0 : ℝ) ≤ (1 + b' * (k' : ℝ)) * R_K by positivity,
      show (0 : ℝ) ≤ b' * (k' : ℝ) * R_K by positivity]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Joint measurability of `(M, ξ) ↦ charFun ((μ.map (splitZ k')).map (PA M)) ξ`. -/
lemma measurable_charFun_proj3 {k' : ℕ} (μ : Measure (Z (k' + 1) 2)) [IsFiniteMeasure μ] :
    Measurable fun p : Mat k' 3 × E 3 ↦ charFun ((μ.map (splitZ k')).map (PA p.1)) p.2 := by
  have hEq : (fun p : Mat k' 3 × E 3 ↦ charFun ((μ.map (splitZ k')).map (PA p.1)) p.2) =
      fun p ↦ ∫ x : Z (k' + 1) 2, Complex.exp ((inner ℝ (PA p.1 (splitZ k' x)) p.2 : ℝ) * Complex.I) ∂μ := by
    ext ⟨M, ξ⟩
    rw [charFun_apply]
    have hPA_cont : Continuous (PA M) :=
      continuous_snd.sub ((Matrix.toEuclideanLin M).continuous_of_finiteDimensional.comp continuous_fst)
    rw [integral_map hPA_cont.measurable.aemeasurable
        (by fun_prop : Continuous fun u : E 3 ↦ Complex.exp ((inner ℝ u ξ : ℝ) * Complex.I)).aestronglyMeasurable,
      integral_map (splitZ k').continuous.measurable.aemeasurable
        (by fun_prop : Continuous fun x : Z k' 3 ↦ Complex.exp ((inner ℝ (PA M x) ξ : ℝ) * Complex.I)).aestronglyMeasurable]
  rw [hEq]
  have hc_PA : Continuous fun q : (Mat k' 3 × E 3) × Z (k' + 1) 2 ↦ PA q.1.1 (splitZ k' q.2) := by
    unfold PA
    refine (continuous_snd.comp ((splitZ k').continuous.comp continuous_snd)).sub ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)
    change Continuous fun q : (Mat k' 3 × E 3) × Z (k' + 1) 2 ↦
      ∑ j : Fin k', q.1.1 a j * (splitZ k' q.2).1 j
    have hsum_cont : ∀ s : Finset (Fin k'),
        Continuous fun q : (Mat k' 3 × E 3) × Z (k' + 1) 2 ↦ ∑ j ∈ s, q.1.1 a j * (splitZ k' q.2).1 j := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact (((continuous_fst.comp continuous_fst).matrix_elem a j).mul
            ((PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp ((splitZ k').continuous.comp continuous_snd)))).add ih
    exact hsum_cont Finset.univ
  have hc : Continuous fun q : (Mat k' 3 × E 3) × Z (k' + 1) 2 ↦
      Complex.exp ((inner ℝ (PA q.1.1 (splitZ k' q.2)) q.1.2 : ℝ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (hc_PA.inner (continuous_snd.comp continuous_fst))).mul continuous_const)
  exact hc.stronglyMeasurable.integral_prod_right.measurable

/-- Joint measurability of `(M, x) ↦ gMoll ((μ.map (splitZ k')).map (PA M)) t x`. -/
lemma measurable_gMoll_proj3 {k' : ℕ} (μ : Measure (Z (k' + 1) 2)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    Measurable fun p : Mat k' 3 × E 3 ↦ gMoll ((μ.map (splitZ k')).map (PA p.1)) t p.2 := by
  have hEq : (fun p : Mat k' 3 × E 3 ↦ gMoll ((μ.map (splitZ k')).map (PA p.1)) t p.2) =
      fun p ↦ (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
        ∫ w : Z (k' + 1) 2, Real.exp (-‖p.2 - PA p.1 (splitZ k' w)‖ ^ 2 / (2 * t ^ 2)) ∂μ := by
    ext ⟨M, x⟩; unfold gMoll; congr 1
    have hPA_cont : Continuous (PA M) :=
      continuous_snd.sub ((Matrix.toEuclideanLin M).continuous_of_finiteDimensional.comp continuous_fst)
    rw [integral_map hPA_cont.measurable.aemeasurable
        (by fun_prop : Continuous fun u : E 3 ↦ Real.exp (-‖x - u‖ ^ 2 / (2 * t ^ 2))).aestronglyMeasurable,
      integral_map (splitZ k').continuous.measurable.aemeasurable
        (by fun_prop : Continuous fun u : Z k' 3 ↦ Real.exp (-‖x - PA M u‖ ^ 2 / (2 * t ^ 2))).aestronglyMeasurable]
  rw [hEq]
  have hc_PA : Continuous fun q : (Mat k' 3 × E 3) × Z (k' + 1) 2 ↦ PA q.1.1 (splitZ k' q.2) := by
    unfold PA
    refine (continuous_snd.comp ((splitZ k').continuous.comp continuous_snd)).sub ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)
    change Continuous fun q : (Mat k' 3 × E 3) × Z (k' + 1) 2 ↦
      ∑ j : Fin k', q.1.1 a j * (splitZ k' q.2).1 j
    have hsum_cont : ∀ s : Finset (Fin k'),
        Continuous fun q : (Mat k' 3 × E 3) × Z (k' + 1) 2 ↦ ∑ j ∈ s, q.1.1 a j * (splitZ k' q.2).1 j := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact (((continuous_fst.comp continuous_fst).matrix_elem a j).mul
            ((PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp ((splitZ k').continuous.comp continuous_snd)))).add ih
    exact hsum_cont Finset.univ
  have hc : Continuous fun q : (Mat k' 3 × E 3) × Z (k' + 1) 2 ↦
      Real.exp (-‖q.1.2 - PA q.1.1 (splitZ k' q.2)‖ ^ 2 / (2 * t ^ 2)) :=
    Real.continuous_exp.comp (((((continuous_snd.comp continuous_fst).sub hc_PA).norm.pow 2).neg).div_const _)
  exact measurable_const.mul hc.stronglyMeasurable.integral_prod_right.measurable

/-- Standard decomposition of `E 3` into `{‖ξ‖ < 1}` and dyadic shells `{2^i ≤ ‖ξ‖ < 2^(i+1)}`. -/
lemma lintegral_split_E3_dyadic {k' : ℕ} {b' : ℝ} (F : Mat k' 3 → E 3 → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3, F M ξ ∂volume ∂volume ≤
      (∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, F M ξ ∂volume ∂volume) +
      ∑' i : ℕ, ∫⁻ M in box k' 3 b',
        ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}, F M ξ ∂volume ∂volume := by
  have hdecomp : (univ : Set (E 3)) = {ξ : E 3 | ‖ξ‖ < 1} ∪
      ⋃ i : ℕ, {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)} := by
    ext ξ; simp only [mem_univ, mem_union, mem_setOf_eq, mem_iUnion, true_iff]
    by_cases h1 : ‖ξ‖ < 1
    · exact Or.inl h1
    · right
      have hge1 : 1 ≤ ‖ξ‖ := not_lt.mp h1
      refine ⟨Nat.floor (Real.logb 2 ‖ξ‖), ?_, ?_⟩
      · have hfl := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hge1)
        calc (2 : ℝ) ^ Nat.floor (Real.logb 2 ‖ξ‖)
            = (2 : ℝ) ^ ((Nat.floor (Real.logb 2 ‖ξ‖) : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
          _ ≤ (2 : ℝ) ^ (Real.logb 2 ‖ξ‖) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
          _ = ‖ξ‖ := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
      · have hlt := Nat.lt_floor_add_one (Real.logb 2 ‖ξ‖)
        calc ‖ξ‖ = (2 : ℝ) ^ (Real.logb 2 ‖ξ‖) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
          _ < (2 : ℝ) ^ (((Nat.floor (Real.logb 2 ‖ξ‖) + 1 : ℕ) : ℝ)) := by
              rw [Nat.cast_add, Nat.cast_one]
              exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
          _ = (2 : ℝ) ^ (Nat.floor (Real.logb 2 ‖ξ‖) + 1) := Real.rpow_natCast 2 _
  have hbox_meas : MeasurableSet (box k' 3 b') := by
    have hEq : box k' 3 b' = ⋂ (a : Fin 3) (j : Fin k'), {M : Mat k' 3 | |M a j| ≤ b'} := by ext M; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem a j)) continuous_const).measurableSet
  have hpt : ∀ M : Mat k' 3, ∫⁻ ξ : E 3, F M ξ ∂volume ≤
      (∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, F M ξ ∂volume) +
      ∑' i : ℕ, ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}, F M ξ ∂volume := by
    intro M; rw [← setLIntegral_univ, hdecomp]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_iUnion_le _ _))
  have hm_B1 : Measurable fun M : Mat k' 3 ↦ ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, F M ξ ∂volume :=
    hF.lintegral_prod_right'
  have hm_Ai : ∀ i : ℕ, Measurable fun M : Mat k' 3 ↦
      ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}, F M ξ ∂volume :=
    fun i ↦ hF.lintegral_prod_right'
  calc ∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3, F M ξ ∂volume ∂volume
      ≤ ∫⁻ M in box k' 3 b', ((∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, F M ξ ∂volume) +
          ∑' i : ℕ, ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}, F M ξ ∂volume) ∂volume :=
        setLIntegral_mono' hbox_meas fun M _ ↦ hpt M
    _ = (∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, F M ξ ∂volume ∂volume) +
        ∫⁻ M in box k' 3 b', ∑' i : ℕ,
          ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}, F M ξ ∂volume ∂volume :=
        lintegral_add_left hm_B1 _
    _ = _ := by rw [lintegral_tsum fun i ↦ (hm_Ai i).aemeasurable]

/-- **Theorem 7d.1 (Existence of Jointly Measurable 3D `L²` Density `g_M`):**
Given `k' ≥ 1`, `3 < s`, `b' > 0`, `R₀ ≥ (2 + 3 b' k') R_K`, and `μ` supported in `{‖x‖ ≤ R_K}`
with `(μ univ).toReal ≤ m_max` and uniform `s`-ball bound, constructs a jointly measurable
`g : Mat k' 3 → E 3 → ℝ` with `g ≥ 0`, `supp(g M) ⊆ closedBall 0 R₀`, total `L²` Fourier energy
`≤ C_tot * (μ univ).toReal`, and a.e. `gLim_properties` on `box k' 3 b'`. -/
theorem exists_joint_L2_density {k' : ℕ} (hk' : 1 ≤ k') {s : ℝ} (hs3 : 3 < s)
    {b' R_K R₀ C_ball m_max : ℝ} (hb' : 0 < b') (hRK : 0 ≤ R_K)
    (hR₀_ge : (2 + 3 * b' * (k' : ℝ)) * R_K ≤ R₀) (hR₀_pos : 1 ≤ R₀)
    (hC_ball : 0 < C_ball) (hm_max : 0 < m_max) :
    ∃ C_tot > (0 : ℝ), ∀ (μ : Measure (Z (k' + 1) 2)) [IsFiniteMeasure μ],
      μ {x | R_K < ‖x‖} = 0 →
      (μ univ).toReal ≤ m_max →
      (∀ (i : ℕ) (q : (Fin (k' + 1) → ℤ) × (Fin 2 → ℤ)),
        μ (cube i q) ≤ ENNReal.ofReal (C_ball * ((2 : ℝ)⁻¹ ^ i) ^ s)) →
      ∃ g : Mat k' 3 → E 3 → ℝ,
        Measurable (Function.uncurry g) ∧
        (∀ M x, 0 ≤ g M x) ∧
        (∀ M x, x ∉ Metric.closedBall (0 : E 3) R₀ → g M x = 0) ∧
        (∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3,
            ENNReal.ofReal (‖charFun ((μ.map (splitZ k')).map (PA M)) ξ‖ ^ 2) ∂volume ∂volume ≤
          ENNReal.ofReal (C_tot * (μ univ).toReal)) ∧
        (∀ᵐ M ∂(volume.restrict (box k' 3 b')),
          let ν_M := (μ.map (splitZ k')).map (PA M)
          Integrable (fun ξ : E 3 ↦ ‖charFun ν_M ξ‖ ^ 2) volume ∧
          Integrable (g M) volume ∧
          Integrable (fun x : E 3 ↦ (g M x) ^ 2) volume ∧
          (∫ x : E 3, (g M x) ^ 2 ∂volume = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν_M ξ‖ ^ 2 ∂volume) ∧
          (∀ ξ : E 3, fHat3 (g M) ξ = charFun ν_M ξ) ∧
          (∀ y : E 3, ∫ x : E 3, (g M (x + y) - g M x) ^ 2 ∂volume =
            (2 * Real.pi) ^ (-(3 : ℝ)) *
              ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
                ‖charFun ν_M ξ‖ ^ 2 ∂volume)) := by
  obtain ⟨C3, hC3_pos, h3d⟩ := source_3d_annulus_fourier_bound hk' hb'
  have hbox_meas : MeasurableSet (box k' 3 b') := by
    have hEq : box k' 3 b' = ⋂ (a : Fin 3) (j : Fin k'), {M : Mat k' 3 | |M a j| ≤ b'} := by ext M; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem a j)) continuous_const).measurableSet
  have hbox_vol : (volume : Measure (Mat k' 3)) (box k' 3 b') = ENNReal.ofReal ((2 * b') ^ (3 * k')) := by
    have h := volume_box_match (k := k') (m := 3) (b := b') hb'.le; simpa [mul_comm] using h
  have hB1_meas : MeasurableSet {ξ : E 3 | ‖ξ‖ < 1} := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hB1_vol : (volume : Measure (E 3)) {ξ : E 3 | ‖ξ‖ < 1} < ⊤ :=
    (measure_mono (fun ξ hξ ↦ by simpa [Metric.mem_ball, dist_zero_right] using hξ :
      {ξ : E 3 | ‖ξ‖ < 1} ⊆ Metric.ball (0 : E 3) 1)).trans_lt measure_ball_lt_top
  set γ : ℝ := s - 3
  have hγ0 : 0 < γ := sub_pos.mpr hs3
  have hqγ_lt1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqγ_pos : 0 < 1 - (2 : ℝ) ^ (-γ) := sub_pos.mpr hqγ_lt1
  set V_box : ℝ := (2 * b') ^ (3 * k')
  have hV_box : 0 < V_box := by positivity
  set V_B1 : ℝ := ((volume : Measure (E 3)) {ξ : E 3 | ‖ξ‖ < 1}).toReal
  have hV_B1 : 0 ≤ V_B1 := ENNReal.toReal_nonneg
  set C_tot : ℝ := V_box * V_B1 * m_max + C3 * C_ball / (1 - (2 : ℝ) ^ (-γ))
  have hC_tot : 0 < C_tot := add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  refine ⟨C_tot, hC_tot, fun μ _ hsupp_μ hm_le hcube_s ↦ ?_⟩
  let ν : Mat k' 3 → Measure (E 3) := fun M ↦ (μ.map (splitZ k')).map (PA M)
  haveI : ∀ M, IsFiniteMeasure (ν M) := fun M ↦ Measure.isFiniteMeasure_map _ _
  have hν_real : ∀ M, (ν M).real univ = (μ univ).toReal := fun M ↦ by
    dsimp [ν]
    have h1 : Measurable (PA M) :=
      (continuous_snd.sub ((Matrix.toEuclideanLin M).continuous_of_finiteDimensional.comp continuous_fst)).measurable
    rw [Measure.real, Measure.map_apply h1 MeasurableSet.univ, preimage_univ,
      Measure.map_apply (splitZ k').continuous.measurable MeasurableSet.univ, preimage_univ]
  have hν_supp : ∀ M ∈ box k' 3 b', ν M (Metric.closedBall (0 : E 3) R₀)ᶜ = 0 := by
    intro M hM; dsimp [ν]
    have h1 : Measurable (PA M) :=
      (continuous_snd.sub ((Matrix.toEuclideanLin M).continuous_of_finiteDimensional.comp continuous_fst)).measurable
    rw [Measure.map_apply h1 Metric.isClosed_closedBall.measurableSet.compl,
      Measure.map_apply (splitZ k').continuous.measurable (h1 Metric.isClosed_closedBall.measurableSet.compl)]
    refine measure_mono_null (fun x hx ↦ ?_) hsupp_μ
    simp only [mem_preimage, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp only [mem_setOf_eq]
    by_contra hle; push Not at hle
    exact (not_le_of_gt hx) ((norm_PA_splitZ_le hb'.le hRK hM hle).trans hR₀_ge)
  have hm_cf : Measurable fun p : Mat k' 3 × E 3 ↦ charFun (ν p.1) p.2 := measurable_charFun_proj3 μ
  have htot_bd : ∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (C_tot * (μ univ).toReal) := by
    refine (lintegral_split_E3_dyadic (fun M ξ ↦ ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2))
      (ENNReal.measurable_ofReal.comp (hm_cf.norm.pow_const 2))).trans ?_
    have hB1 : ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1},
        ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (V_box * V_B1 * m_max * (μ univ).toReal) := by
      have hpt : ∀ M, ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (V_B1 * m_max * (μ univ).toReal) := fun M ↦ by
        calc ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume
            ≤ ∫⁻ _ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal ((μ univ).toReal ^ 2) ∂volume :=
              setLIntegral_mono' hB1_meas fun ξ _ ↦ ENNReal.ofReal_le_ofReal (by
                have h1 := norm_charFun_le (μ := ν M) ξ; rw [hν_real M] at h1
                exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
          _ = ENNReal.ofReal ((μ univ).toReal ^ 2) * volume {ξ : E 3 | ‖ξ‖ < 1} := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (V_B1 * m_max * (μ univ).toReal) := by
              rw [← ENNReal.ofReal_toReal hB1_vol.ne, ← ENNReal.ofReal_mul (sq_nonneg _)]
              apply ENNReal.ofReal_le_ofReal
              have : (μ univ).toReal ^ 2 ≤ m_max * (μ univ).toReal := by
                rw [sq]; exact mul_le_mul_of_nonneg_right hm_le ENNReal.toReal_nonneg
              dsimp [V_B1]; nlinarith
      calc ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume
          ≤ ∫⁻ _M in box k' 3 b', ENNReal.ofReal (V_B1 * m_max * (μ univ).toReal) ∂volume :=
            setLIntegral_mono' hbox_meas fun M _ ↦ hpt M
        _ = ENNReal.ofReal (V_box * V_B1 * m_max * (μ univ).toReal) := by
            rw [setLIntegral_const, hbox_vol, ← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [V_box]; ring
    have hA : (∑' i : ℕ, ∫⁻ M in box k' 3 b',
        ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume) ≤
        ENNReal.ofReal (C3 * C_ball / (1 - (2 : ℝ) ^ (-γ)) * (μ univ).toReal) := by
      have hAi : ∀ i : ℕ, ∫⁻ M in box k' 3 b',
          ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
            ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
          ENNReal.ofReal (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ i) := by
        intro i
        refine (h3d μ i (by positivity) (hcube_s i)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hpow : ((2 : ℝ) ^ i) ^ 3 * ((2 : ℝ)⁻¹ ^ i) ^ s = ((2 : ℝ) ^ (-γ)) ^ i := by
          have h1 : ((2 : ℝ) ^ i) ^ 3 = (2 : ℝ) ^ ((3 * i : ℕ) : ℝ) := by rw [← pow_mul, mul_comm, Real.rpow_natCast]
          have h2 : ((2 : ℝ)⁻¹ ^ i) ^ s = (2 : ℝ) ^ (-(i : ℝ) * s) := by
            rw [inv_pow, ← Real.rpow_natCast 2 i, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
          rw [h1, h2, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) i,
            ← Real.rpow_mul (by norm_num)]
          congr 1; dsimp [γ]; push_cast; ring
        exact le_of_eq (by
          calc C3 * (μ univ).toReal * ((2 : ℝ) ^ i) ^ 3 * (C_ball * ((2 : ℝ)⁻¹ ^ i) ^ s)
              = C3 * C_ball * (μ univ).toReal * (((2 : ℝ) ^ i) ^ 3 * ((2 : ℝ)⁻¹ ^ i) ^ s) := by ring
            _ = _ := by rw [hpow])
      calc ∑' i : ℕ, _
          ≤ ∑' i : ℕ, ENNReal.ofReal (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ i) :=
            ENNReal.tsum_le_tsum hAi
        _ = ENNReal.ofReal (∑' i : ℕ, C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ i) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              ((summable_geometric_of_lt_one (by positivity) hqγ_lt1).mul_left _)).symm
        _ = ENNReal.ofReal (C3 * C_ball / (1 - (2 : ℝ) ^ (-γ)) * (μ univ).toReal) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hqγ_lt1]; congr 1; ring
    refine (add_le_add hB1 hA).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal; dsimp [C_tot]; linarith
  have hcf2_joint_int : Integrable (fun p : Mat k' 3 × E 3 ↦ ‖charFun (ν p.1) p.2‖ ^ 2)
      ((volume.restrict (box k' 3 b')).prod volume) := by
    refine ⟨(hm_cf.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun p : Mat k' 3 × E 3 ↦ ‖‖charFun (ν p.1) p.2‖ ^ 2‖ₑ) =
        fun p ↦ ENNReal.ofReal (‖charFun (ν p.1) p.2‖ ^ 2) := by
      ext p; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [hEq, lintegral_prod (f := fun p : Mat k' 3 × E 3 ↦ ENNReal.ofReal (‖charFun (ν p.1) p.2‖ ^ 2))
      (ENNReal.measurable_ofReal.comp (hm_cf.norm.pow_const 2)).aemeasurable]
    exact htot_bd.trans_lt ENNReal.ofReal_lt_top
  have hae_cf2 : ∀ᵐ M ∂(volume.restrict (box k' 3 b')),
      Integrable (fun ξ : E 3 ↦ ‖charFun (ν M) ξ‖ ^ 2) volume := hcf2_joint_int.prod_right_ae
  have hDCT_joint : Tendsto (fun n : ℕ ↦ ∫ p : Mat k' 3 × E 3, ‖charFun (ν p.1) p.2‖ ^ 2 *
      (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2
      ∂((volume.restrict (box k' 3 b')).prod volume)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun n (p : Mat k' 3 × E 3) ↦ ‖charFun (ν p.1) p.2‖ ^ 2 *
        (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2)
      (fun p : Mat k' 3 × E 3 ↦ ‖charFun (ν p.1) p.2‖ ^ 2)
      (fun n ↦ ((hm_cf.norm.pow_const 2).mul (by fun_prop : Continuous fun p : Mat k' 3 × E 3 ↦
        (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2).measurable).aestronglyMeasurable)
      hcf2_joint_int
      (fun n ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have he0 : 0 ≤ Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2) := (Real.exp_pos _).le
        have he1 : Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
        have hsq1 : (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ‖charFun (ν p.1) p.2‖])
      (ae_of_all _ fun p ↦ by
        have ht0 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2))
            atTop (𝓝 (Real.exp (-(0 ^ 2 * ‖p.2‖ ^ 2) / 2))) :=
          (Real.continuous_exp.tendsto _).comp ((((ht0.pow 2).mul_const (‖p.2‖ ^ 2)).neg).div_const 2)
        simp only [zero_pow two_ne_zero, zero_mul, neg_zero, zero_div, Real.exp_zero] at hexp
        simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.sub hexp).pow 2))
    simpa using h
  have hex_phi : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧
      ∫ p : Mat k' 3 × E 3, ‖charFun (ν p.1) p.2‖ ^ 2 *
        (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2
        ∂((volume.restrict (box k' 3 b')).prod volume) ≤ (4 : ℝ)⁻¹ ^ k := by
    intro k
    rw [Metric.tendsto_atTop] at hDCT_joint
    obtain ⟨N, hN⟩ := hDCT_joint ((4 : ℝ)⁻¹ ^ k) (by positivity)
    refine ⟨max k N, le_max_left _ _, ?_⟩
    have h1 := hN (max k N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at h1
    exact h1.le
  choose φ hφ_ge hφ_bd using hex_phi
  have hφ_tend : Tendsto φ atTop atTop := tendsto_atTop_mono hφ_ge tendsto_id
  let g : Mat k' 3 → E 3 → ℝ := fun M x ↦ gLim (ν M) R₀ φ x
  have hg_joint_meas : Measurable (Function.uncurry g) := by
    have hEq : Function.uncurry g = fun p : Mat k' 3 × E 3 ↦
        if p.2 ∈ Metric.closedBall (0 : E 3) R₀ then
          (Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (gMoll (ν p.1) ((2 : ℝ)⁻¹ ^ (φ k)) p.2)) atTop).toReal
        else 0 := rfl
    rw [hEq]
    refine Measurable.ite (measurable_snd Metric.isClosed_closedBall.measurableSet) ?_ measurable_const
    exact ENNReal.measurable_toReal.comp (Measurable.limsup fun k ↦
      ENNReal.measurable_ofReal.comp (measurable_gMoll_proj3 μ (by positivity)))
  have hsum_int_k : ∀ k : ℕ,
      ∫⁻ M in box k' 3 b', ENNReal.ofReal ((2 : ℝ) ^ k *
        ∫ x : E 3, (gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ (k + 1))) x - gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ k)) x) ^ 2 ∂volume)
        ∂volume ≤ ENNReal.ofReal (4 * (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ)⁻¹ ^ k)) := by
    intro k
    have hrew : ∀ M : Mat k' 3,
        ∫ x : E 3, (gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ (k + 1))) x - gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ k)) x) ^ 2 ∂volume =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ ξ : E 3, ‖charFun (ν M) ξ‖ ^ 2 *
            (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖ξ‖ ^ 2) / 2) -
              Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ∂volume :=
      fun M ↦ integral_gMoll_sub_sq (ν M) (by positivity) (by positivity)
    simp_rw [hrew]
    have hdom_k : ∀ n : ℕ, Integrable (fun p : Mat k' 3 × E 3 ↦ ‖charFun (ν p.1) p.2‖ ^ 2 *
        (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2)
        ((volume.restrict (box k' 3 b')).prod volume) := fun n ↦
      hcf2_joint_int.mono' ((hm_cf.norm.pow_const 2).mul (by fun_prop : Continuous fun p : Mat k' 3 × E 3 ↦
        (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2).measurable).aestronglyMeasurable (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have he0 : 0 ≤ Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2) := (Real.exp_pos _).le
        have he1 : Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
        have hsq1 : (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ‖charFun (ν p.1) p.2‖])
    have hdiff_int : Integrable (fun p : Mat k' 3 × E 3 ↦ ‖charFun (ν p.1) p.2‖ ^ 2 *
        (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖p.2‖ ^ 2) / 2) -
          Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2)
        ((volume.restrict (box k' 3 b')).prod volume) :=
      hcf2_joint_int.mono' ((hm_cf.norm.pow_const 2).mul (by fun_prop : Continuous fun p : Mat k' 3 × E 3 ↦
        (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖p.2‖ ^ 2) / 2) -
          Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2).measurable).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have ha0 : 0 ≤ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖p.2‖ ^ 2) / 2) := (Real.exp_pos _).le
        have ha1 : Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖p.2‖ ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
        have hb0 : 0 ≤ Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖p.2‖ ^ 2) / 2) := (Real.exp_pos _).le
        have hb1 : Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖p.2‖ ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
        have hsq1 : (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖p.2‖ ^ 2) / 2) -
            Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ‖charFun (ν p.1) p.2‖])
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((hdiff_int.integral_prod_left.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))).const_mul ((2 : ℝ) ^ k))
        (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul, integral_const_mul, ← integral_prod _ hdiff_int]
    have hle : ∫ p : Mat k' 3 × E 3, ‖charFun (ν p.1) p.2‖ ^ 2 *
        (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖p.2‖ ^ 2) / 2) -
          Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2
        ∂((volume.restrict (box k' 3 b')).prod volume) ≤
        2 * (4 : ℝ)⁻¹ ^ (k + 1) + 2 * (4 : ℝ)⁻¹ ^ k := by
      have h1 : ∫ p : Mat k' 3 × E 3, ‖charFun (ν p.1) p.2‖ ^ 2 *
          (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖p.2‖ ^ 2) / 2) -
            Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2
          ∂((volume.restrict (box k' 3 b')).prod volume) ≤
          2 * ∫ p : Mat k' 3 × E 3, ‖charFun (ν p.1) p.2‖ ^ 2 *
            (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2
            ∂((volume.restrict (box k' 3 b')).prod volume) +
          2 * ∫ p : Mat k' 3 × E 3, ‖charFun (ν p.1) p.2‖ ^ 2 *
            (1 - Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2
            ∂((volume.restrict (box k' 3 b')).prod volume) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hdom_k (φ (k + 1))).const_mul 2) ((hdom_k (φ k)).const_mul 2)]
        refine integral_mono hdiff_int (((hdom_k (φ (k + 1))).const_mul 2).add ((hdom_k (φ k)).const_mul 2)) fun p ↦ ?_
        dsimp only [Pi.add_apply]
        set a := Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖p.2‖ ^ 2) / 2)
        set b := Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖p.2‖ ^ 2) / 2)
        have : (a - b) ^ 2 ≤ 2 * (1 - a) ^ 2 + 2 * (1 - b) ^ 2 := by nlinarith [sq_nonneg ((1 - a) + (1 - b))]
        nlinarith [sq_nonneg ‖charFun (ν p.1) p.2‖]
      linarith [hφ_bd (k + 1), hφ_bd k]
    have h4k : (2 : ℝ) ^ k * (2 * (4 : ℝ)⁻¹ ^ (k + 1) + 2 * (4 : ℝ)⁻¹ ^ k) ≤ 4 * ((2 : ℝ)⁻¹ ^ k) := by
      have h1 : (4 : ℝ)⁻¹ ^ (k + 1) ≤ (4 : ℝ)⁻¹ ^ k := by
        rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ (4 : ℝ)⁻¹ by norm_num) k]
      have h2 : (2 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ k := by rw [← mul_pow]; congr 1; norm_num
      calc (2 : ℝ) ^ k * (2 * (4 : ℝ)⁻¹ ^ (k + 1) + 2 * (4 : ℝ)⁻¹ ^ k)
          ≤ (2 : ℝ) ^ k * (2 * (4 : ℝ)⁻¹ ^ k + 2 * (4 : ℝ)⁻¹ ^ k) := by gcongr
        _ = 4 * ((2 : ℝ) ^ k * (4 : ℝ)⁻¹ ^ k) := by ring
        _ = 4 * (2 : ℝ)⁻¹ ^ k := by rw [h2]
    calc (2 : ℝ) ^ k * ((2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ p : Mat k' 3 × E 3, ‖charFun (ν p.1) p.2‖ ^ 2 *
            (Real.exp (-(((2 : ℝ)⁻¹ ^ (φ (k + 1))) ^ 2 * ‖p.2‖ ^ 2) / 2) -
              Real.exp (-(((2 : ℝ)⁻¹ ^ (φ k)) ^ 2 * ‖p.2‖ ^ 2) / 2)) ^ 2
            ∂((volume.restrict (box k' 3 b')).prod volume))
        ≤ (2 : ℝ) ^ k * ((2 * Real.pi) ^ (-(3 : ℝ)) * (2 * (4 : ℝ)⁻¹ ^ (k + 1) + 2 * (4 : ℝ)⁻¹ ^ k)) := by gcongr
      _ = (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ) ^ k * (2 * (4 : ℝ)⁻¹ ^ (k + 1) + 2 * (4 : ℝ)⁻¹ ^ k)) := by ring
      _ ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * (4 * (2 : ℝ)⁻¹ ^ k) := by gcongr
      _ = 4 * (2 * Real.pi) ^ (-(3 : ℝ)) * (2 : ℝ)⁻¹ ^ k := by ring
  have hm_diff_k : ∀ k : ℕ, Measurable fun M : Mat k' 3 ↦ ENNReal.ofReal ((2 : ℝ) ^ k *
      ∫ x : E 3, (gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ (k + 1))) x - gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ k)) x) ^ 2 ∂volume) := fun k ↦
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (((measurable_gMoll_proj3 μ (by positivity)).sub (measurable_gMoll_proj3 μ (by positivity))).pow_const 2).stronglyMeasurable.integral_prod_right.measurable)
  have htsum_fin : ∫⁻ M in box k' 3 b', ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k *
      ∫ x : E 3, (gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ (k + 1))) x - gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ k)) x) ^ 2 ∂volume)
      ∂volume < ⊤ := by
    rw [lintegral_tsum (f := fun k M ↦ ENNReal.ofReal ((2 : ℝ) ^ k *
      ∫ x : E 3, (gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ (k + 1))) x - gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ k)) x) ^ 2 ∂volume))
      fun k ↦ (hm_diff_k k).aemeasurable]
    calc ∑' k : ℕ, _
        ≤ ∑' k : ℕ, ENNReal.ofReal (4 * (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ)⁻¹ ^ k)) :=
          ENNReal.tsum_le_tsum hsum_int_k
      _ = ENNReal.ofReal (∑' k : ℕ, 4 * (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ)⁻¹ ^ k)) := by
          have hs : Summable fun k : ℕ ↦ 4 * (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ)⁻¹ ^ k) :=
            (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _
          exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_sum : ∀ᵐ M ∂(volume.restrict (box k' 3 b')),
      Summable fun k : ℕ ↦ (2 : ℝ) ^ k *
        ∫ x : E 3, (gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ (k + 1))) x - gMoll (ν M) ((2 : ℝ)⁻¹ ^ (φ k)) x) ^ 2 ∂volume := by
    filter_upwards [ae_lt_top (measurable_tsum_ennreal hm_diff_k) htsum_fin.ne] with M hM
    exact summable_of_tsum_ofReal_lt_top (fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)) hM
  have hae_g : ∀ᵐ M ∂(volume.restrict (box k' 3 b')),
      Integrable (fun ξ : E 3 ↦ ‖charFun (ν M) ξ‖ ^ 2) volume ∧
      Integrable (g M) volume ∧
      Integrable (fun x : E 3 ↦ (g M x) ^ 2) volume ∧
      (∫ x : E 3, (g M x) ^ 2 ∂volume = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun (ν M) ξ‖ ^ 2 ∂volume) ∧
      (∀ ξ : E 3, fHat3 (g M) ξ = charFun (ν M) ξ) ∧
      (∀ y : E 3, ∫ x : E 3, (g M (x + y) - g M x) ^ 2 ∂volume =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
            ‖charFun (ν M) ξ‖ ^ 2 ∂volume) := by
    filter_upwards [ae_restrict_mem hbox_meas, hae_cf2, hae_sum] with M hM hcf2M hsumM
    have hprop := gLim_properties (ν M) (by linarith) (hν_supp M hM) hcf2M hφ_tend hsumM
    exact ⟨hcf2M, hprop.2.2.2.1, hprop.2.2.2.2.1, hprop.2.2.2.2.2.1, hprop.2.2.2.2.2.2.1, hprop.2.2.2.2.2.2.2⟩
  refine ⟨g, hg_joint_meas,
    fun M x ↦ by change 0 ≤ if x ∈ Metric.closedBall (0 : E 3) R₀ then _ else 0; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl,
    fun M x hx ↦ by change (if x ∈ Metric.closedBall (0 : E 3) R₀ then _ else 0) = 0; exact if_neg hx,
    htot_bd, hae_g⟩

set_option maxHeartbeats 600000 in
/-- **Theorem 7d.2 (Averaged Lost Mass, Bound `(2.4)`, and Gaussian-Band `L²` Bound):**
For any jointly measurable `g : Mat k' 3 → E 3 → ℝ` satisfying the `L²`-density properties a.e. on
`box k' 3 b'`, its truncation `h M x := min (g M x) M_tr` (`M_tr > 0`) satisfies (uniformly in `M_tr`):
1. Integrated lost mass `≤ C_24 * m / M_tr`,
2. High-frequency tail `(2.4)` `≤ C_24 * m * t^(s - 3)` for `0 < t ≤ 1`,
3. Gaussian-band `L²` energy `∫_M ∫_x (gMoll ν_{h_M} (t/2) x - gMoll ν_{h_M} t x)² ≤ C_24 * m * t^(s - 3)`. -/
theorem trunc_bounds_24_and_gdiff {k' : ℕ} (hk' : 1 ≤ k') {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    {b' C_ball m_max : ℝ} (hb' : 0 < b') (hC_ball : 0 < C_ball) (hm_max : 0 < m_max) :
    ∃ C_24 > (0 : ℝ), ∀ (μ : Measure (Z (k' + 1) 2)) [IsFiniteMeasure μ]
      (g : Mat k' 3 → E 3 → ℝ),
      Measurable (Function.uncurry g) →
      (∀ M x, 0 ≤ g M x) →
      (μ univ).toReal ≤ m_max →
      (∀ (i : ℕ) (q : (Fin (k' + 1) → ℤ) × (Fin 2 → ℤ)),
        μ (cube i q) ≤ ENNReal.ofReal (C_ball * ((2 : ℝ)⁻¹ ^ i) ^ s)) →
      (∀ᵐ M ∂(volume.restrict (box k' 3 b')),
        let ν_M := (μ.map (splitZ k')).map (PA M)
        Integrable (fun ξ : E 3 ↦ ‖charFun ν_M ξ‖ ^ 2) volume ∧
        Integrable (g M) volume ∧
        Integrable (fun x : E 3 ↦ (g M x) ^ 2) volume ∧
        (∫ x : E 3, (g M x) ^ 2 ∂volume = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν_M ξ‖ ^ 2 ∂volume) ∧
        (∀ y : E 3, ∫ x : E 3, (g M (x + y) - g M x) ^ 2 ∂volume =
          (2 * Real.pi) ^ (-(3 : ℝ)) *
            ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
              ‖charFun ν_M ξ‖ ^ 2 ∂volume)) →
      ∀ (M_tr : ℝ), 0 < M_tr →
        let h : Mat k' 3 → E 3 → ℝ := fun M x ↦ min (g M x) M_tr
        let ν_h : Mat k' 3 → Measure (E 3) := fun M ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (h M x))
        (∫⁻ M in box k' 3 b', ∫⁻ x : E 3, ENNReal.ofReal (g M x - h M x) ∂volume ∂volume ≤
          ENNReal.ofReal (C_24 * (μ univ).toReal / M_tr)) ∧
        (∀ t : ℝ, 0 < t → t ≤ 1 →
          ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖},
            ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume ≤
          ENNReal.ofReal (C_24 * (μ univ).toReal * t ^ (s - 3))) ∧
        (∀ t : ℝ, 0 < t → t ≤ 1 →
          ∫⁻ M in box k' 3 b', ∫⁻ x : E 3,
            ENNReal.ofReal ((gMoll (ν_h M) (t / 2) x - gMoll (ν_h M) t x) ^ 2) ∂volume ∂volume ≤
          ENNReal.ofReal (C_24 * (μ univ).toReal * t ^ (s - 3))) := by
  obtain ⟨C3, hC3_pos, h3d⟩ := source_3d_annulus_fourier_bound hk' hb'
  have hbox_meas : MeasurableSet (box k' 3 b') := by
    have hEq : box k' 3 b' = ⋂ (a : Fin 3) (j : Fin k'), {M : Mat k' 3 | |M a j| ≤ b'} := by ext M; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem a j)) continuous_const).measurableSet
  have hbox_vol : (volume : Measure (Mat k' 3)) (box k' 3 b') = ENNReal.ofReal ((2 * b') ^ (3 * k')) := by
    have h := volume_box_match (k := k') (m := 3) (b := b') hb'.le; simpa [mul_comm] using h
  have hB1_meas : MeasurableSet {ξ : E 3 | ‖ξ‖ < 1} := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hB1_vol : (volume : Measure (E 3)) {ξ : E 3 | ‖ξ‖ < 1} < ⊤ :=
    (measure_mono (fun ξ hξ ↦ by simpa [Metric.mem_ball, dist_zero_right] using hξ :
      {ξ : E 3 | ‖ξ‖ < 1} ⊆ Metric.ball (0 : E 3) 1)).trans_lt measure_ball_lt_top
  have hA_meas : ∀ i : ℕ, MeasurableSet {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)} := fun i ↦
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  set γ : ℝ := s - 3
  have hγ0 : 0 < γ := sub_pos.mpr hs3
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hqγ_lt1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqγ_pos : 0 < 1 - (2 : ℝ) ^ (-γ) := sub_pos.mpr hqγ_lt1
  have h2mg_gt1 : 1 < (2 : ℝ) ^ (2 - γ) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h4mg_gt1 : 1 < (2 : ℝ) ^ (4 - γ) := Real.one_lt_rpow (by norm_num) (by linarith)
  set V_box : ℝ := (2 * b') ^ (3 * k')
  have hV_box : 0 < V_box := by positivity
  set V_B1 : ℝ := ((volume : Measure (E 3)) {ξ : E 3 | ‖ξ‖ < 1}).toReal
  have hV_B1 : 0 ≤ V_B1 := ENNReal.toReal_nonneg
  set C_tot : ℝ := V_box * V_B1 * m_max + C3 * C_ball / (1 - (2 : ℝ) ^ (-γ))
  have hC_tot : 0 < C_tot := add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  set C_tail : ℝ := 2 * (9 * Real.pi ^ 2 * V_box * V_B1 * m_max +
      C3 * C_ball * (36 * Real.pi ^ 2 * ((2 : ℝ) ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) - 1)) +
        4 / (1 - (2 : ℝ) ^ (-γ))))
  have hC_tail : 0 < C_tail := by
    have h1 : 0 < (2 : ℝ) ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) - 1) := div_pos (by positivity) (sub_pos.mpr h2mg_gt1)
    have h2 : 0 < 4 / (1 - (2 : ℝ) ^ (-γ)) := div_pos (by norm_num) hqγ_pos
    positivity
  set C_gdiff : ℝ := (2 * Real.pi) ^ (-(3 : ℝ)) *
      (C_tot + C_tail * (16 * ((2 : ℝ) ^ (4 - γ) / ((2 : ℝ) ^ (4 - γ) - 1)) + 1))
  have hC_gdiff : 0 < C_gdiff := by
    have h1 : 0 < (2 : ℝ) ^ (4 - γ) / ((2 : ℝ) ^ (4 - γ) - 1) := div_pos (by positivity) (sub_pos.mpr h4mg_gt1)
    positivity
  set C_24 : ℝ := max ((2 * Real.pi) ^ (-(3 : ℝ)) * C_tot) (max C_tail C_gdiff)
  have hC_24 : 0 < C_24 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_24, hC_24, fun μ _ g hg_meas hg_nn hm_le hcube_s hae_g M_tr hM_tr ↦ ?_⟩
  intro h ν_h
  let ν : Mat k' 3 → Measure (E 3) := fun M ↦ (μ.map (splitZ k')).map (PA M)
  haveI : ∀ M, IsFiniteMeasure (ν M) := fun M ↦ Measure.isFiniteMeasure_map _ _
  have hν_real : ∀ M, (ν M).real univ = (μ univ).toReal := fun M ↦ by
    dsimp [ν]
    have h1 : Measurable (PA M) :=
      (continuous_snd.sub ((Matrix.toEuclideanLin M).continuous_of_finiteDimensional.comp continuous_fst)).measurable
    rw [Measure.real, Measure.map_apply h1 MeasurableSet.univ, preimage_univ,
      Measure.map_apply (splitZ k').continuous.measurable MeasurableSet.univ, preimage_univ]
  have hm_cf : Measurable fun p : Mat k' 3 × E 3 ↦ charFun (ν p.1) p.2 := measurable_charFun_proj3 μ
  -- Unit ball & dyadic shells for `ν`:
  have hB1_bd : ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1},
      ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (V_box * V_B1 * m_max * (μ univ).toReal) := by
    have hpt : ∀ M, ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (V_B1 * m_max * (μ univ).toReal) := fun M ↦ by
      calc ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume
          ≤ ∫⁻ _ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal ((μ univ).toReal ^ 2) ∂volume :=
            setLIntegral_mono' hB1_meas fun ξ _ ↦ ENNReal.ofReal_le_ofReal (by
              have h1 := norm_charFun_le (μ := ν M) ξ; rw [hν_real M] at h1
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
        _ = ENNReal.ofReal ((μ univ).toReal ^ 2) * volume {ξ : E 3 | ‖ξ‖ < 1} := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (V_B1 * m_max * (μ univ).toReal) := by
            rw [← ENNReal.ofReal_toReal hB1_vol.ne, ← ENNReal.ofReal_mul (sq_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            have : (μ univ).toReal ^ 2 ≤ m_max * (μ univ).toReal := by
              rw [sq]; exact mul_le_mul_of_nonneg_right hm_le ENNReal.toReal_nonneg
            dsimp [V_B1]; nlinarith
    calc ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume
        ≤ ∫⁻ _M in box k' 3 b', ENNReal.ofReal (V_B1 * m_max * (μ univ).toReal) ∂volume :=
          setLIntegral_mono' hbox_meas fun M _ ↦ hpt M
      _ = ENNReal.ofReal (V_box * V_B1 * m_max * (μ univ).toReal) := by
          rw [setLIntegral_const, hbox_vol, ← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [V_box]; ring
  have hAi_s_bd : ∀ i : ℕ, ∫⁻ M in box k' 3 b',
      ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
        ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ i) := by
    intro i
    refine (h3d μ i (by positivity) (hcube_s i)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : ((2 : ℝ) ^ i) ^ 3 * ((2 : ℝ)⁻¹ ^ i) ^ s = ((2 : ℝ) ^ (-γ)) ^ i := by
      have h1 : ((2 : ℝ) ^ i) ^ 3 = (2 : ℝ) ^ ((3 * i : ℕ) : ℝ) := by rw [← pow_mul, mul_comm, Real.rpow_natCast]
      have h2 : ((2 : ℝ)⁻¹ ^ i) ^ s = (2 : ℝ) ^ (-(i : ℝ) * s) := by
        rw [inv_pow, ← Real.rpow_natCast 2 i, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
      rw [h1, h2, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) i,
        ← Real.rpow_mul (by norm_num)]
      congr 1; dsimp [γ]; push_cast; ring
    exact le_of_eq (by
      calc C3 * (μ univ).toReal * ((2 : ℝ) ^ i) ^ 3 * (C_ball * ((2 : ℝ)⁻¹ ^ i) ^ s)
          = C3 * C_ball * (μ univ).toReal * (((2 : ℝ) ^ i) ^ 3 * ((2 : ℝ)⁻¹ ^ i) ^ s) := by ring
        _ = _ := by rw [hpow])
  have htot_bd : ∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (C_tot * (μ univ).toReal) := by
    refine (lintegral_split_E3_dyadic (fun M ξ ↦ ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2))
      (ENNReal.measurable_ofReal.comp (hm_cf.norm.pow_const 2))).trans ?_
    have hsum_A : (∑' i : ℕ, ∫⁻ M in box k' 3 b',
        ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume) ≤
        ENNReal.ofReal (C3 * C_ball / (1 - (2 : ℝ) ^ (-γ)) * (μ univ).toReal) := by
      calc ∑' i : ℕ, _
          ≤ ∑' i : ℕ, ENNReal.ofReal (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ i) :=
            ENNReal.tsum_le_tsum hAi_s_bd
        _ = ENNReal.ofReal (∑' i : ℕ, C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ i) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              ((summable_geometric_of_lt_one (by positivity) hqγ_lt1).mul_left _)).symm
        _ = ENNReal.ofReal (C3 * C_ball / (1 - (2 : ℝ) ^ (-γ)) * (μ univ).toReal) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hqγ_lt1]; congr 1; ring
    refine (add_le_add hB1_bd hsum_A).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal; dsimp [C_tot]; linarith
  have hM_trunc_ae : ∀ᵐ M ∂(volume.restrict (box k' 3 b')),
      (∫ x : E 3, (g M x - h M x) ∂volume ≤
        (1 / M_tr) * (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun (ν M) ξ‖ ^ 2 ∂volume) ∧
      (∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (∫ ξ : E 3, ‖charFun (ν M) ξ‖ ^ 2 ∂volume)) ∧
      (∀ t : ℝ, 0 < t →
        ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (2 * ∫ ξ : E 3, min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) *
            ‖charFun (ν M) ξ‖ ^ 2 ∂volume)) := by
    filter_upwards [hae_g] with M ⟨hcf2M, hg1, hg2, hgL2, hgshift⟩
    exact truncation_plancherel_bound (ν M) hcf2M
      (hg_meas.comp (measurable_const.prodMk measurable_id)) (hg_nn M) hg1 hg2 hgL2 hgshift hM_tr
  -- 1. Lost mass bound:
  have hlost_avg : ∫⁻ M in box k' 3 b', ∫⁻ x : E 3, ENNReal.ofReal (g M x - h M x) ∂volume ∂volume ≤
      ENNReal.ofReal (C_24 * (μ univ).toReal / M_tr) := by
    have hmono : ∫⁻ M in box k' 3 b', ∫⁻ x : E 3, ENNReal.ofReal (g M x - h M x) ∂volume ∂volume ≤
        ∫⁻ M in box k' 3 b', ENNReal.ofReal ((1 / M_tr) * (2 * Real.pi) ^ (-(3 : ℝ))) *
          ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae_g, hM_trunc_ae] with M ⟨hcf2M, hg1, _, _, _⟩ ⟨hlostM, _, _⟩
      have hgm : Measurable (g M) := hg_meas.comp (measurable_const.prodMk measurable_id)
      have hh1 : Integrable (h M) volume := hg1.mono' (hgm.min measurable_const).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (le_min (hg_nn M x) hM_tr.le)]; exact min_le_left _ _)
      have hsub_int : Integrable (fun x : E 3 ↦ g M x - h M x) volume := hg1.sub hh1
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_int (ae_of_all _ fun x ↦ sub_nonneg.mpr (min_le_left _ _)),
        ← ofReal_integral_eq_lintegral_ofReal hcf2M (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hlostM
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmono
    refine hmono.trans ((mul_le_mul' le_rfl htot_bd).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hC : (2 * Real.pi) ^ (-(3 : ℝ)) * C_tot ≤ C_24 := le_max_left _ _
    calc (1 / M_tr) * (2 * Real.pi) ^ (-(3 : ℝ)) * (C_tot * (μ univ).toReal)
        = ((2 * Real.pi) ^ (-(3 : ℝ)) * C_tot) * (μ univ).toReal / M_tr := by ring
      _ ≤ C_24 * (μ univ).toReal / M_tr := by gcongr
  -- 2. Bound `(2.4)`:
  have h24_tail : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖},
        ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (C_tail * (μ univ).toReal * t ^ γ) := by
    intro t ht ht1
    have hmaster : ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖},
          ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal 2 * ∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3,
          ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_g, hM_trunc_ae] with M ⟨hcf2M, _, _, _, _⟩ ⟨_, _, htailM⟩
      refine (htailM t ht).trans ?_
      have hi : Integrable (fun ξ : E 3 ↦ min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) volume :=
        (hcf2M.const_mul 4).mono'
          ((measurable_const.min (by fun_prop : Continuous fun ξ : E 3 ↦ 9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2).measurable).mul
            (measurable_charFun.norm.pow_const 2)).aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (le_min (by norm_num) (by positivity)) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun ξ ↦ mul_nonneg (le_min (by norm_num) (by positivity)) (sq_nonneg _))]
    have hm_w : Measurable (Function.uncurry fun M (ξ : E 3) ↦
        ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_const.min (by fun_prop : Continuous fun p : Mat k' 3 × E 3 ↦
            9 * Real.pi ^ 2 * t ^ 2 * ‖p.2‖ ^ 2).measurable)).mul (hm_cf.norm.pow_const 2))
    refine (hmaster.trans (mul_le_mul' le_rfl (lintegral_split_E3_dyadic _ hm_w))).trans ?_
    have hB1_t : ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1},
        ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (9 * Real.pi ^ 2 * V_box * V_B1 * m_max * (μ univ).toReal * t ^ γ) := by
      have h1 : ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1},
          ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
          ENNReal.ofReal (9 * Real.pi ^ 2 * t ^ 2) *
            ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1},
              ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hbox_meas fun M _ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hB1_meas fun ξ hξ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hξ1 : ‖ξ‖ ^ 2 ≤ 1 := by have : ‖ξ‖ ≤ 1 := le_of_lt hξ; nlinarith [norm_nonneg ξ]
        have h9 : 0 ≤ 9 * Real.pi ^ 2 * t ^ 2 := by positivity
        have hmin : min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) ≤ 9 * Real.pi ^ 2 * t ^ 2 :=
          (min_le_right _ _).trans (by nlinarith)
        exact mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      refine h1.trans ((mul_le_mul' le_rfl hB1_bd).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have ht2g : t ^ 2 ≤ t ^ γ := by
        rw [← Real.rpow_natCast t 2, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
      calc 9 * Real.pi ^ 2 * t ^ 2 * (V_box * V_B1 * m_max * (μ univ).toReal)
          = 9 * Real.pi ^ 2 * V_box * V_B1 * m_max * (μ univ).toReal * t ^ 2 := by ring
        _ ≤ 9 * Real.pi ^ 2 * V_box * V_B1 * m_max * (μ univ).toReal * t ^ γ := by gcongr
    set N : ℕ := Nat.floor (Real.logb 2 t⁻¹)
    have htinv_ge1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
    have h2N_le : (2 : ℝ) ^ N ≤ t⁻¹ := by
      have hfl := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) htinv_ge1)
      calc (2 : ℝ) ^ N = (2 : ℝ) ^ ((N : ℕ) : ℝ) := (Real.rpow_natCast 2 N).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 t⁻¹) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
        _ = t⁻¹ := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have htinv_lt : t⁻¹ < (2 : ℝ) ^ (N + 1) := by
      have hlt := Nat.lt_floor_add_one (Real.logb 2 t⁻¹)
      calc t⁻¹ = (2 : ℝ) ^ (Real.logb 2 t⁻¹) := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ < (2 : ℝ) ^ (((N + 1 : ℕ) : ℝ)) := by
            rw [Nat.cast_add, Nat.cast_one]
            exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
        _ = (2 : ℝ) ^ (N + 1) := Real.rpow_natCast 2 _
    have hAi_t : ∀ i : ℕ, ∫⁻ M in box k' 3 b',
        ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (min 4 (36 * Real.pi ^ 2 * t ^ 2 * ((2 : ℝ) ^ i) ^ 2) *
          (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ i)) := by
      intro i
      have h1 : ∫⁻ M in box k' 3 b',
          ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
            ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
          ENNReal.ofReal (min 4 (36 * Real.pi ^ 2 * t ^ 2 * ((2 : ℝ) ^ i) ^ 2)) *
            ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hbox_meas fun M _ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' (hA_meas i) fun ξ hξ ↦ ?_
        rw [← ENNReal.ofReal_mul (le_min (by norm_num) (by positivity))]
        apply ENNReal.ofReal_le_ofReal
        have hξ_sq : ‖ξ‖ ^ 2 ≤ 4 * ((2 : ℝ) ^ i) ^ 2 := by
          have hhi : ‖ξ‖ ≤ 2 * (2 : ℝ) ^ i := by rw [pow_succ'] at hξ; linarith [hξ.2]
          have hsq := pow_le_pow_left₀ (norm_nonneg ξ) hhi 2
          linarith [show (2 * (2 : ℝ) ^ i) ^ 2 = 4 * ((2 : ℝ) ^ i) ^ 2 by ring]
        have h9 : 0 ≤ 9 * Real.pi ^ 2 * t ^ 2 := by positivity
        have hmin : min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) ≤
            min 4 (36 * Real.pi ^ 2 * t ^ 2 * ((2 : ℝ) ^ i) ^ 2) :=
          min_le_min le_rfl (by nlinarith)
        exact mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      refine h1.trans ((mul_le_mul' le_rfl (hAi_s_bd i)).trans ?_)
      rw [← ENNReal.ofReal_mul (le_min (by norm_num) (by positivity))]
    have hsum_Ai : (∑' i : ℕ, ∫⁻ M in box k' 3 b',
        ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume) ≤
        ENNReal.ofReal (C3 * C_ball * (μ univ).toReal *
          (36 * Real.pi ^ 2 * ((2 : ℝ) ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) - 1)) +
            4 / (1 - (2 : ℝ) ^ (-γ))) * t ^ γ) := by
      rw [ennreal_tsum_split_7d _ (N + 1)]
      have hhead : (∑ i ∈ Finset.range (N + 1), ∫⁻ M in box k' 3 b',
          ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
            ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume) ≤
          ENNReal.ofReal (C3 * C_ball * (μ univ).toReal *
            (36 * Real.pi ^ 2 * ((2 : ℝ) ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) - 1))) * t ^ γ) := by
        calc ∑ i ∈ Finset.range (N + 1), _
            ≤ ∑ i ∈ Finset.range (N + 1),
                ENNReal.ofReal (36 * Real.pi ^ 2 * t ^ 2 * C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (2 - γ)) ^ i) := by
              refine Finset.sum_le_sum fun i _ ↦ (hAi_t i).trans (ENNReal.ofReal_le_ofReal ?_)
              have hpow : ((2 : ℝ) ^ i) ^ 2 * ((2 : ℝ) ^ (-γ)) ^ i = ((2 : ℝ) ^ (2 - γ)) ^ i := by
                rw [← pow_mul, mul_comm i 2, pow_mul, ← mul_pow, ← Real.rpow_two 2,
                  ← Real.rpow_add (by norm_num), sub_eq_add_neg]
              have h1 : min 4 (36 * Real.pi ^ 2 * t ^ 2 * ((2 : ℝ) ^ i) ^ 2) ≤
                  36 * Real.pi ^ 2 * t ^ 2 * ((2 : ℝ) ^ i) ^ 2 := min_le_right _ _
              calc min 4 (36 * Real.pi ^ 2 * t ^ 2 * ((2 : ℝ) ^ i) ^ 2) *
                    (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ i)
                  ≤ 36 * Real.pi ^ 2 * t ^ 2 * ((2 : ℝ) ^ i) ^ 2 *
                    (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ i) := by gcongr
                _ = 36 * Real.pi ^ 2 * t ^ 2 * C3 * C_ball * (μ univ).toReal *
                    (((2 : ℝ) ^ i) ^ 2 * ((2 : ℝ) ^ (-γ)) ^ i) := by ring
                _ = _ := by rw [hpow]
          _ = ENNReal.ofReal (36 * Real.pi ^ 2 * t ^ 2 * C3 * C_ball * (μ univ).toReal *
                ∑ i ∈ Finset.range (N + 1), ((2 : ℝ) ^ (2 - γ)) ^ i) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum]
          _ ≤ ENNReal.ofReal (C3 * C_ball * (μ univ).toReal *
                (36 * Real.pi ^ 2 * ((2 : ℝ) ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) - 1))) * t ^ γ) := by
              apply ENNReal.ofReal_le_ofReal
              have hgeom : ∑ i ∈ Finset.range (N + 1), ((2 : ℝ) ^ (2 - γ)) ^ i ≤
                  ((2 : ℝ) ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) - 1)) * (t⁻¹) ^ (2 - γ) := by
                rw [geom_sum_eq (ne_of_gt h2mg_gt1)]
                have hnum : ((2 : ℝ) ^ (2 - γ)) ^ (N + 1) - 1 ≤ (2 : ℝ) ^ (2 - γ) * ((2 : ℝ) ^ N) ^ (2 - γ) := by
                  have hrew : ((2 : ℝ) ^ (2 - γ)) ^ (N + 1) = (2 : ℝ) ^ (2 - γ) * ((2 : ℝ) ^ N) ^ (2 - γ) := by
                    rw [pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ (2 - γ)) N, ← Real.rpow_mul (by norm_num),
                      ← Real.rpow_natCast 2 N, ← Real.rpow_mul (by norm_num), mul_comm (2 - γ)]
                  linarith
                have hmono : ((2 : ℝ) ^ N) ^ (2 - γ) ≤ (t⁻¹) ^ (2 - γ) :=
                  Real.rpow_le_rpow (by positivity) h2N_le (by linarith)
                calc (((2 : ℝ) ^ (2 - γ)) ^ (N + 1) - 1) / ((2 : ℝ) ^ (2 - γ) - 1)
                    ≤ ((2 : ℝ) ^ (2 - γ) * ((2 : ℝ) ^ N) ^ (2 - γ)) / ((2 : ℝ) ^ (2 - γ) - 1) :=
                      div_le_div_of_nonneg_right hnum (sub_pos.mpr h2mg_gt1).le
                  _ = ((2 : ℝ) ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) - 1)) * ((2 : ℝ) ^ N) ^ (2 - γ) := by ring
                  _ ≤ ((2 : ℝ) ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) - 1)) * (t⁻¹) ^ (2 - γ) :=
                      mul_le_mul_of_nonneg_left hmono (div_pos (by positivity) (sub_pos.mpr h2mg_gt1)).le
              have ht_pow : t ^ 2 * (t⁻¹) ^ (2 - γ) = t ^ γ := by
                rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_natCast t 2, Nat.cast_ofNat,
                  ← Real.rpow_add ht]; congr 1; ring
              calc 36 * Real.pi ^ 2 * t ^ 2 * C3 * C_ball * (μ univ).toReal *
                    ∑ i ∈ Finset.range (N + 1), ((2 : ℝ) ^ (2 - γ)) ^ i
                  ≤ 36 * Real.pi ^ 2 * t ^ 2 * C3 * C_ball * (μ univ).toReal *
                    (((2 : ℝ) ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) - 1)) * (t⁻¹) ^ (2 - γ)) := by gcongr
                _ = C3 * C_ball * (μ univ).toReal *
                    (36 * Real.pi ^ 2 * ((2 : ℝ) ^ (2 - γ) / ((2 : ℝ) ^ (2 - γ) - 1))) * (t ^ 2 * (t⁻¹) ^ (2 - γ)) := by ring
                _ = _ := by rw [ht_pow]
      have htail_part : (∑' i : ℕ, ∫⁻ M in box k' 3 b',
          ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ (i + (N + 1)) ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + (N + 1) + 1)},
            ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume) ≤
          ENNReal.ofReal (C3 * C_ball * (μ univ).toReal * (4 / (1 - (2 : ℝ) ^ (-γ))) * t ^ γ) := by
        calc ∑' i : ℕ, _
            ≤ ∑' i : ℕ, ENNReal.ofReal (4 * C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ (N + 1) * ((2 : ℝ) ^ (-γ)) ^ i) := by
              refine ENNReal.tsum_le_tsum fun i ↦ (hAi_t (i + (N + 1))).trans (ENNReal.ofReal_le_ofReal ?_)
              have h1 : min 4 (36 * Real.pi ^ 2 * t ^ 2 * ((2 : ℝ) ^ (i + (N + 1))) ^ 2) ≤ 4 := min_le_left _ _
              calc min 4 (36 * Real.pi ^ 2 * t ^ 2 * ((2 : ℝ) ^ (i + (N + 1))) ^ 2) *
                    (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ (i + (N + 1)))
                  ≤ 4 * (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ (i + (N + 1))) :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = 4 * C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ (N + 1) * ((2 : ℝ) ^ (-γ)) ^ i := by
                    rw [pow_add]; ring
          _ = ENNReal.ofReal (∑' i : ℕ, 4 * C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ (N + 1) * ((2 : ℝ) ^ (-γ)) ^ i) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
                ((summable_geometric_of_lt_one (by positivity) hqγ_lt1).mul_left _)).symm
          _ ≤ ENNReal.ofReal (C3 * C_ball * (μ univ).toReal * (4 / (1 - (2 : ℝ) ^ (-γ))) * t ^ γ) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hqγ_lt1]
              apply ENNReal.ofReal_le_ofReal
              have h2N1 : ((2 : ℝ) ^ (-γ)) ^ (N + 1) ≤ t ^ γ := by
                have h1 : ((2 : ℝ) ^ (N + 1))⁻¹ ≤ t := (inv_le_comm₀ (by positivity) ht).mpr htinv_lt.le
                have h2 : ((2 : ℝ) ^ (-γ)) ^ (N + 1) = (((2 : ℝ) ^ (N + 1))⁻¹) ^ γ := by
                  rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
                    ← Real.rpow_natCast 2 (N + 1), ← Real.rpow_mul (by norm_num),
                    ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) (N + 1), ← Real.rpow_mul (by norm_num)]
                  congr 1; ring
                rw [h2]
                exact Real.rpow_le_rpow (by positivity) h1 hγ0.le
              calc 4 * C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ (N + 1) * (1 - (2 : ℝ) ^ (-γ))⁻¹
                  = C3 * C_ball * (μ univ).toReal * (4 / (1 - (2 : ℝ) ^ (-γ))) * ((2 : ℝ) ^ (-γ)) ^ (N + 1) := by
                    rw [div_eq_mul_inv]; ring
                _ ≤ C3 * C_ball * (μ univ).toReal * (4 / (1 - (2 : ℝ) ^ (-γ))) * t ^ γ := by gcongr
      refine (add_le_add hhead htail_part).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal; linarith
    refine (mul_le_mul' le_rfl (add_le_add hB1_t hsum_Ai)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal; dsimp [C_tail]; linarith
  -- 3. Gaussian-band `L²` bound:
  have hgdiff_bd : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫⁻ M in box k' 3 b', ∫⁻ x : E 3,
        ENNReal.ofReal ((gMoll (ν_h M) (t / 2) x - gMoll (ν_h M) t x) ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (C_gdiff * (μ univ).toReal * t ^ γ) := by
    intro t ht ht1
    have hpt_M : ∀ᵐ M ∂(volume.restrict (box k' 3 b')),
        ∫⁻ x : E 3, ENNReal.ofReal ((gMoll (ν_h M) (t / 2) x - gMoll (ν_h M) t x) ^ 2) ∂volume =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
          ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2 *
            (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2) ∂volume := by
      filter_upwards [hae_g] with M ⟨_, hg1, _, _, _⟩
      have hgm : Measurable (g M) := hg_meas.comp (measurable_const.prodMk measurable_id)
      have hhnn : ∀ x, 0 ≤ h M x := fun x ↦ le_min (hg_nn M x) hM_tr.le
      have hh1 : Integrable (h M) volume := hg1.mono' (hgm.min measurable_const).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hhnn x)]; exact min_le_left _ _)
      haveI : IsFiniteMeasure (ν_h M) := ⟨by
        dsimp [ν_h]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact lt_of_le_of_lt (ofReal_integral_eq_lintegral_ofReal hh1 (ae_of_all _ hhnn)).ge ENNReal.ofReal_lt_top⟩
      have hi_l : Integrable (fun x : E 3 ↦ (gMoll (ν_h M) (t / 2) x - gMoll (ν_h M) t x) ^ 2) volume := by
        have h1 : Integrable (fun x : E 3 ↦ (gMoll (ν_h M) (t / 2) x) ^ 2) volume :=
          ((integrable_gMoll (ν_h M) (show 0 < t / 2 by positivity)).mul_const
            ((2 * Real.pi * (t / 2) ^ 2) ^ (-(3 : ℝ) / 2) * (ν_h M).real univ)).mono'
            ((continuous_gMoll (ν_h M) (show 0 < t / 2 by positivity)).pow 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), sq]
              exact mul_le_mul_of_nonneg_left (gMoll_le_const (ν_h M) (show 0 < t / 2 by positivity) x)
                (gMoll_nonneg (ν_h M) (show 0 < t / 2 by positivity) x))
        have h2 : Integrable (fun x : E 3 ↦ (gMoll (ν_h M) t x) ^ 2) volume :=
          ((integrable_gMoll (ν_h M) ht).mul_const
            ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (ν_h M).real univ)).mono'
            ((continuous_gMoll (ν_h M) ht).pow 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), sq]
              exact mul_le_mul_of_nonneg_left (gMoll_le_const (ν_h M) ht x) (gMoll_nonneg (ν_h M) ht x))
        refine ((h1.add h2).const_mul 2).mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact (((continuous_gMoll (ν_h M) (show 0 < t / 2 by positivity)).sub (continuous_gMoll (ν_h M) ht)).pow 2).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          show (gMoll (ν_h M) (t / 2) x - gMoll (ν_h M) t x) ^ 2 ≤
            2 * ((gMoll (ν_h M) (t / 2) x) ^ 2 + (gMoll (ν_h M) t x) ^ 2)
          nlinarith [sq_nonneg (gMoll (ν_h M) (t / 2) x + gMoll (ν_h M) t x)]
      have hi_r : Integrable (fun ξ : E 3 ↦ ‖charFun (ν_h M) ξ‖ ^ 2 *
          (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2) volume := by
        refine ((integrable_gaussian_E3 (a := (t / 2) ^ 2 / 2) (by positivity)).const_mul (4 * (ν_h M).real univ ^ 2)).mono'
          ((measurable_charFun.norm.pow_const 2).mul (by fun_prop : Continuous fun ξ : E 3 ↦
            (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2).measurable).aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hcf := pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le (μ := ν_h M) ξ) 2
        have he_le : Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t, sq_nonneg ‖ξ‖])
        have hdiff_le : (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ≤
            Real.exp (-((t / 2) ^ 2 / 2) * ‖ξ‖ ^ 2) := by
          have he0 : 0 ≤ Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) := (Real.exp_pos _).le
          have he1 : Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
          have hsq_le : (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ≤
              Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) := by nlinarith
          refine hsq_le.trans_eq (by congr 1; ring)
        calc ‖charFun (ν_h M) ξ‖ ^ 2 * (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2
            ≤ (ν_h M).real univ ^ 2 * Real.exp (-((t / 2) ^ 2 / 2) * ‖ξ‖ ^ 2) := by gcongr
          _ ≤ 4 * (ν_h M).real univ ^ 2 * Real.exp (-((t / 2) ^ 2 / 2) * ‖ξ‖ ^ 2) := by
              nlinarith [sq_nonneg ((ν_h M).real univ), Real.exp_pos (-((t / 2) ^ 2 / 2) * ‖ξ‖ ^ 2)]
      rw [← ofReal_integral_eq_lintegral_ofReal hi_l (ae_of_all _ fun _ ↦ sq_nonneg _),
        integral_gMoll_sub_sq (ν_h M) (by positivity) ht, ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal hi_r (ae_of_all _ fun _ ↦ by positivity)]
    rw [lintegral_congr_ae hpt_M, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    set N : ℕ := Nat.floor (Real.logb 2 t⁻¹)
    have htinv_ge1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
    have h2N_le : (2 : ℝ) ^ N ≤ t⁻¹ := by
      have hfl := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) htinv_ge1)
      calc (2 : ℝ) ^ N = (2 : ℝ) ^ ((N : ℕ) : ℝ) := (Real.rpow_natCast 2 N).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 t⁻¹) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
        _ = t⁻¹ := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have hψ_le : ∀ ξ : E 3,
        (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ≤
        min 1 ((t ^ 2 * ‖ξ‖ ^ 2) ^ 2) := by
      intro ξ
      set a : ℝ := (t / 2) ^ 2 * ‖ξ‖ ^ 2 / 2
      have ha : 0 ≤ a := by positivity
      have h4a : t ^ 2 * ‖ξ‖ ^ 2 / 2 = 4 * a := by dsimp [a]; ring
      have he1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he2 : 0 ≤ Real.exp (-(4 * a)) := (Real.exp_pos _).le
      have hdiff_nn : 0 ≤ Real.exp (-a) - Real.exp (-(4 * a)) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
      rw [show -((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2 = -a by dsimp [a]; ring,
        show -(t ^ 2 * ‖ξ‖ ^ 2) / 2 = -(4 * a) by linarith, le_min_iff]
      constructor
      · nlinarith
      · have h1 : Real.exp (-a) - Real.exp (-(4 * a)) ≤ 3 * a := by
          have hsub : Real.exp (-a) - Real.exp (-(4 * a)) = Real.exp (-a) * (1 - Real.exp (-(3 * a))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          have hex : 1 - Real.exp (-(3 * a)) ≤ 3 * a := by linarith [Real.add_one_le_exp (-(3 * a))]
          rw [hsub]
          calc Real.exp (-a) * (1 - Real.exp (-(3 * a))) ≤ 1 * (3 * a) :=
                mul_le_mul he1 hex (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) zero_le_one
            _ = 3 * a := one_mul _
        have h3a : 3 * a ≤ t ^ 2 * ‖ξ‖ ^ 2 := by dsimp [a]; nlinarith [sq_nonneg t, sq_nonneg ‖ξ‖]
        exact pow_le_pow_left₀ hdiff_nn (h1.trans h3a) 2
    have hcov : (univ : Set (E 3)) ⊆ {ξ : E 3 | ‖ξ‖ < 1} ∪
        (⋃ i ∈ Finset.range (N + 1), {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}) ∪
        {ξ : E 3 | t⁻¹ ≤ ‖ξ‖} := by
      intro ξ _
      by_cases h1 : ‖ξ‖ < 1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : t⁻¹ ≤ ‖ξ‖
        · exact Or.inr h2
        · left; right
          have hge1 : 1 ≤ ‖ξ‖ := not_lt.mp h1
          have hlt_t : ‖ξ‖ < t⁻¹ := not_le.mp h2
          set i0 := Nat.floor (Real.logb 2 ‖ξ‖)
          refine mem_biUnion (x := i0) (Finset.mem_range.mpr ?_) ⟨?_, ?_⟩
          · have hle : i0 ≤ N := Nat.floor_mono (Real.logb_le_logb_of_le (by norm_num) (by linarith) hlt_t.le)
            omega
          · have hfl := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hge1)
            calc (2 : ℝ) ^ i0 = (2 : ℝ) ^ ((i0 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
              _ ≤ (2 : ℝ) ^ (Real.logb 2 ‖ξ‖) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
              _ = ‖ξ‖ := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
          · have hlt := Nat.lt_floor_add_one (Real.logb 2 ‖ξ‖)
            calc ‖ξ‖ = (2 : ℝ) ^ (Real.logb 2 ‖ξ‖) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
              _ < (2 : ℝ) ^ (((i0 + 1 : ℕ) : ℝ)) := by
                  rw [Nat.cast_add, Nat.cast_one]
                  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
              _ = (2 : ℝ) ^ (i0 + 1) := Real.rpow_natCast 2 _
    have hpt_split : ∀ M : Mat k' 3,
        ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2 *
          (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2) ∂volume ≤
        ENNReal.ofReal (t ^ γ) * ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume +
        (∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4) *
          ∫⁻ ξ in {ξ : E 3 | ((2 : ℝ)⁻¹ ^ i)⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume) +
        ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume := by
      intro M; rw [← setLIntegral_univ]
      refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
      refine add_le_add ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)) ?_
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' hB1_meas fun ξ hξ ↦ ?_).trans (setLIntegral_le_lintegral _ _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hξ1 : ‖ξ‖ ^ 2 ≤ 1 := by have : ‖ξ‖ ≤ 1 := le_of_lt hξ; nlinarith [norm_nonneg ξ]
        have ht4g : t ^ 4 ≤ t ^ γ := by
          rw [← Real.rpow_natCast t 4, Nat.cast_ofNat]
          exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
        have h1 : (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ≤ t ^ γ :=
          (hψ_le ξ).trans ((min_le_right _ _).trans (by
            have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
            have hmul : t ^ 2 * ‖ξ‖ ^ 2 ≤ t ^ 2 := mul_le_of_le_one_right ht2 hξ1
            have hsq : (t ^ 2 * ‖ξ‖ ^ 2) ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
            linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring]))
        nlinarith [sq_nonneg ‖charFun (ν_h M) ξ‖]
      · have hbi : ∀ (s : Finset ℕ),
            ∫⁻ ξ in ⋃ i ∈ s, {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2 *
                (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2) ∂volume ≤
            ∑ i ∈ s, ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2 *
                (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2) ∂volume := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
              exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
        refine (hbi _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hsub_i : {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)} ⊆
            {ξ : E 3 | ((2 : ℝ)⁻¹ ^ i)⁻¹ ≤ ‖ξ‖} := by
          intro ξ hξ; simp only [mem_setOf_eq, inv_pow, inv_inv] at hξ ⊢; exact hξ.1
        refine (setLIntegral_mono' (hA_meas i) fun ξ hξ ↦ ?_).trans (lintegral_mono_set hsub_i)
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hξ_hi : ‖ξ‖ ^ 2 ≤ 4 * ((2 : ℝ) ^ i) ^ 2 := by
          have : ‖ξ‖ ≤ 2 * (2 : ℝ) ^ i := by rw [pow_succ'] at hξ; linarith [hξ.2]
          have hsq := pow_le_pow_left₀ (norm_nonneg ξ) this 2
          linarith [show (2 * (2 : ℝ) ^ i) ^ 2 = 4 * ((2 : ℝ) ^ i) ^ 2 by ring]
        have h1 : (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ≤
            16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4 := by
          refine (hψ_le ξ).trans ((min_le_right _ _).trans ?_)
          have : t ^ 2 * ‖ξ‖ ^ 2 ≤ 4 * t ^ 2 * ((2 : ℝ) ^ i) ^ 2 := by nlinarith [sq_nonneg t]
          have hsq := pow_le_pow_left₀ (by positivity) this 2
          linarith [show (4 * t ^ 2 * ((2 : ℝ) ^ i) ^ 2) ^ 2 = 16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4 by ring]
        nlinarith [sq_nonneg ‖charFun (ν_h M) ξ‖]
      · refine setLIntegral_mono' (isClosed_le continuous_const continuous_norm).measurableSet fun ξ _ ↦ ?_
        apply ENNReal.ofReal_le_ofReal
        have h1 := (hψ_le ξ).trans (min_le_left _ _)
        nlinarith [sq_nonneg ‖charFun (ν_h M) ξ‖]
    have hm_cf_h : Measurable (Function.uncurry fun M (ξ : E 3) ↦ ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2)) := by
      have hEq : (Function.uncurry fun M (ξ : E 3) ↦ ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2)) =
          fun p : Mat k' 3 × E 3 ↦ ENNReal.ofReal (‖∫ x : E 3, (h p.1 x : ℂ) *
            Complex.exp ((inner ℝ x p.2 : ℝ) * Complex.I) ∂volume‖ ^ 2) := by
        ext ⟨M, ξ⟩; dsimp [Function.uncurry]
        have hgm : Measurable (g M) := hg_meas.comp (measurable_const.prodMk measurable_id)
        rw [charFun_withDensity_eq_fHat3 (hgm.min measurable_const) (fun x ↦ le_min (hg_nn M x) hM_tr.le) ξ, fHat3]
      rw [hEq]
      have hm_int : Measurable (fun p : (Mat k' 3 × E 3) × E 3 ↦
          (h p.1.1 p.2 : ℂ) * Complex.exp ((inner ℝ p.2 p.1.2 : ℝ) * Complex.I)) :=
        (Complex.continuous_ofReal.measurable.comp
          ((hg_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).min measurable_const)).mul
          (by fun_prop : Continuous fun p : (Mat k' 3 × E 3) × E 3 ↦
            Complex.exp ((inner ℝ p.2 p.1.2 : ℝ) * Complex.I)).measurable
      exact ENNReal.measurable_ofReal.comp ((hm_int.stronglyMeasurable.integral_prod_right.measurable).norm.pow_const 2)
    have hsum_M : ∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2 *
          (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal ((C_tot + C_tail * (16 * ((2 : ℝ) ^ (4 - γ) / ((2 : ℝ) ^ (4 - γ) - 1)) + 1)) *
          (μ univ).toReal * t ^ γ) := by
      have hm1 : Measurable fun M : Mat k' 3 ↦ ENNReal.ofReal (t ^ γ) *
          ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume :=
        measurable_const.mul hm_cf_h.lintegral_prod_right'
      have hm2 : ∀ i : ℕ, Measurable fun M : Mat k' 3 ↦ ENNReal.ofReal (16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4) *
          ∫⁻ ξ in {ξ : E 3 | ((2 : ℝ)⁻¹ ^ i)⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume :=
        fun i ↦ measurable_const.mul hm_cf_h.lintegral_prod_right'
      have h1 : ∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2 *
            (Real.exp (-((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2) ∂volume ∂volume ≤
          ENNReal.ofReal (t ^ γ) * (∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume) +
          (∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4) *
            ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ((2 : ℝ)⁻¹ ^ i)⁻¹ ≤ ‖ξ‖},
              ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume) +
          ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume := by
        refine (setLIntegral_mono' hbox_meas fun M _ ↦ hpt_split M).trans ?_
        have hadd1 := lintegral_add_left (μ := volume.restrict (box k' 3 b'))
          (f := fun M ↦ ENNReal.ofReal (t ^ γ) * ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume +
            ∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4) *
              ∫⁻ ξ in {ξ : E 3 | ((2 : ℝ)⁻¹ ^ i)⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume)
          (hm1.add (Finset.measurable_sum _ fun i _ ↦ hm2 i))
          (fun M ↦ ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume)
        have hadd2 := lintegral_add_left (μ := volume.restrict (box k' 3 b')) hm1
          (fun M ↦ ∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4) *
            ∫⁻ ξ in {ξ : E 3 | ((2 : ℝ)⁻¹ ^ i)⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume)
        have hfin_sum : ∀ s : Finset ℕ,
            ∫⁻ M in box k' 3 b', ∑ i ∈ s, ENNReal.ofReal (16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4) *
              ∫⁻ ξ in {ξ : E 3 | ((2 : ℝ)⁻¹ ^ i)⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume =
            ∑ i ∈ s, ∫⁻ M in box k' 3 b', ENNReal.ofReal (16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4) *
              ∫⁻ ξ in {ξ : E 3 | ((2 : ℝ)⁻¹ ^ i)⁻¹ ≤ ‖ξ‖}, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              rw [lintegral_add_left (hm2 a), ih]
        rw [hadd1, hadd2, hfin_sum, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine le_of_eq ?_
        congr 1; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have hp1 : ENNReal.ofReal (t ^ γ) *
            ∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume ≤
          ENNReal.ofReal (C_tot * (μ univ).toReal * t ^ γ) := by
        have hle_tot : ∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume ≤
            ENNReal.ofReal (C_tot * (μ univ).toReal) := by
          refine (lintegral_mono_ae ?_).trans htot_bd
          filter_upwards [hae_g, hM_trunc_ae] with M ⟨hcf2M, _, _, _, _⟩ ⟨_, htotM, _⟩
          rwa [ofReal_integral_eq_lintegral_ofReal hcf2M (ae_of_all _ fun _ ↦ sq_nonneg _)] at htotM
        refine (mul_le_mul' le_rfl hle_tot).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact le_of_eq (by congr 1; ring)
      have hp2 : (∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4) *
            ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ((2 : ℝ)⁻¹ ^ i)⁻¹ ≤ ‖ξ‖},
              ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume) ≤
          ENNReal.ofReal (C_tail * (16 * ((2 : ℝ) ^ (4 - γ) / ((2 : ℝ) ^ (4 - γ) - 1))) * (μ univ).toReal * t ^ γ) := by
        calc ∑ i ∈ Finset.range (N + 1), _
            ≤ ∑ i ∈ Finset.range (N + 1),
                ENNReal.ofReal (16 * t ^ 4 * C_tail * (μ univ).toReal * ((2 : ℝ) ^ (4 - γ)) ^ i) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hti := h24_tail ((2 : ℝ)⁻¹ ^ i) (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
              refine (mul_le_mul' le_rfl hti).trans ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hpow : ((2 : ℝ) ^ i) ^ 4 * ((2 : ℝ)⁻¹ ^ i) ^ γ = ((2 : ℝ) ^ (4 - γ)) ^ i := by
                have h1 : ((2 : ℝ) ^ i) ^ 4 = (2 : ℝ) ^ ((4 * i : ℕ) : ℝ) := by rw [← pow_mul, mul_comm, Real.rpow_natCast]
                have h2 : ((2 : ℝ)⁻¹ ^ i) ^ γ = (2 : ℝ) ^ (-(i : ℝ) * γ) := by
                  rw [inv_pow, ← Real.rpow_natCast 2 i, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
                rw [h1, h2, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (4 - γ)) i,
                  ← Real.rpow_mul (by norm_num)]
                congr 1; push_cast; ring
              exact le_of_eq (by
                calc 16 * t ^ 4 * ((2 : ℝ) ^ i) ^ 4 * (C_tail * (μ univ).toReal * ((2 : ℝ)⁻¹ ^ i) ^ γ)
                    = 16 * t ^ 4 * C_tail * (μ univ).toReal * (((2 : ℝ) ^ i) ^ 4 * ((2 : ℝ)⁻¹ ^ i) ^ γ) := by ring
                  _ = _ := by rw [hpow])
          _ = ENNReal.ofReal (16 * t ^ 4 * C_tail * (μ univ).toReal *
                ∑ i ∈ Finset.range (N + 1), ((2 : ℝ) ^ (4 - γ)) ^ i) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum]
          _ ≤ ENNReal.ofReal (C_tail * (16 * ((2 : ℝ) ^ (4 - γ) / ((2 : ℝ) ^ (4 - γ) - 1))) * (μ univ).toReal * t ^ γ) := by
              apply ENNReal.ofReal_le_ofReal
              have hgeom : ∑ i ∈ Finset.range (N + 1), ((2 : ℝ) ^ (4 - γ)) ^ i ≤
                  ((2 : ℝ) ^ (4 - γ) / ((2 : ℝ) ^ (4 - γ) - 1)) * (t⁻¹) ^ (4 - γ) := by
                rw [geom_sum_eq (ne_of_gt h4mg_gt1)]
                have hnum : ((2 : ℝ) ^ (4 - γ)) ^ (N + 1) - 1 ≤ (2 : ℝ) ^ (4 - γ) * ((2 : ℝ) ^ N) ^ (4 - γ) := by
                  have hrew : ((2 : ℝ) ^ (4 - γ)) ^ (N + 1) = (2 : ℝ) ^ (4 - γ) * ((2 : ℝ) ^ N) ^ (4 - γ) := by
                    rw [pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ (4 - γ)) N, ← Real.rpow_mul (by norm_num),
                      ← Real.rpow_natCast 2 N, ← Real.rpow_mul (by norm_num), mul_comm (4 - γ)]
                  linarith
                have hmono : ((2 : ℝ) ^ N) ^ (4 - γ) ≤ (t⁻¹) ^ (4 - γ) :=
                  Real.rpow_le_rpow (by positivity) h2N_le (by linarith)
                calc (((2 : ℝ) ^ (4 - γ)) ^ (N + 1) - 1) / ((2 : ℝ) ^ (4 - γ) - 1)
                    ≤ ((2 : ℝ) ^ (4 - γ) * ((2 : ℝ) ^ N) ^ (4 - γ)) / ((2 : ℝ) ^ (4 - γ) - 1) :=
                      div_le_div_of_nonneg_right hnum (sub_pos.mpr h4mg_gt1).le
                  _ = ((2 : ℝ) ^ (4 - γ) / ((2 : ℝ) ^ (4 - γ) - 1)) * ((2 : ℝ) ^ N) ^ (4 - γ) := by ring
                  _ ≤ ((2 : ℝ) ^ (4 - γ) / ((2 : ℝ) ^ (4 - γ) - 1)) * (t⁻¹) ^ (4 - γ) :=
                      mul_le_mul_of_nonneg_left hmono (div_pos (by positivity) (sub_pos.mpr h4mg_gt1)).le
              have ht_pow : t ^ 4 * (t⁻¹) ^ (4 - γ) = t ^ γ := by
                rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_natCast t 4, Nat.cast_ofNat,
                  ← Real.rpow_add ht]; congr 1; ring
              calc 16 * t ^ 4 * C_tail * (μ univ).toReal * ∑ i ∈ Finset.range (N + 1), ((2 : ℝ) ^ (4 - γ)) ^ i
                  ≤ 16 * t ^ 4 * C_tail * (μ univ).toReal *
                    (((2 : ℝ) ^ (4 - γ) / ((2 : ℝ) ^ (4 - γ) - 1)) * (t⁻¹) ^ (4 - γ)) := by gcongr
                _ = C_tail * (16 * ((2 : ℝ) ^ (4 - γ) / ((2 : ℝ) ^ (4 - γ) - 1))) * (μ univ).toReal * (t ^ 4 * (t⁻¹) ^ (4 - γ)) := by ring
                _ = _ := by rw [ht_pow]
      have hp3 := h24_tail t ht ht1
      refine h1.trans ((add_le_add (add_le_add hp1 hp2) hp3).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal; linarith
    refine (mul_le_mul' le_rfl hsum_M).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal; dsimp [C_gdiff]; linarith
  exact ⟨hlost_avg,
    fun t ht ht1 ↦ (h24_tail t ht ht1).trans (ENNReal.ofReal_le_ofReal (by
      have hle : C_tail ≤ C_24 := (le_max_left _ _).trans (le_max_right _ _)
      gcongr)),
    fun t ht ht1 ↦ (hgdiff_bd t ht ht1).trans (ENNReal.ofReal_le_ofReal (by
      have hle : C_gdiff ≤ C_24 := (le_max_right _ _).trans (le_max_right _ _)
      gcongr))⟩

/-- **Theorem 7d.3 (Record-Weighted Truncation Bound `(2.5)`):**
Under the cross-bound hypothesis on a record of depth `N_rec` (`Q_top i * P_t ≤ C_cross * (2⁻ⁱ)^j * max 1 ((t / 2⁻ⁱ)^2)`
for `i ≤ N_rec`, `j > 5`), bounds `P_t * ∫_M ∫_{‖ξ‖ ≥ t⁻¹} ‖charFun (ν_h M) ξ‖²` by
`C_25 * m * (C_cross / (1 - 2^{-(j-5)}) * t² + P_t * (2^{-N_rec})^(s - 3))`. -/
theorem trunc_bound_25 {k' : ℕ} (hk' : 1 ≤ k') {s : ℝ} (hs3 : 3 < s)
    {b' C_ball : ℝ} (hb' : 0 < b') (hC_ball : 0 < C_ball) :
    ∃ C_25 > (0 : ℝ), ∀ (μ : Measure (Z (k' + 1) 2)) [IsFiniteMeasure μ]
      (g : Mat k' 3 → E 3 → ℝ),
      Measurable (Function.uncurry g) →
      (∀ M x, 0 ≤ g M x) →
      (∀ (i : ℕ) (q : (Fin (k' + 1) → ℤ) × (Fin 2 → ℤ)),
        μ (cube i q) ≤ ENNReal.ofReal (C_ball * ((2 : ℝ)⁻¹ ^ i) ^ s)) →
      (∀ᵐ M ∂(volume.restrict (box k' 3 b')),
        let ν_M := (μ.map (splitZ k')).map (PA M)
        Integrable (fun ξ : E 3 ↦ ‖charFun ν_M ξ‖ ^ 2) volume ∧
        Integrable (g M) volume ∧
        Integrable (fun x : E 3 ↦ (g M x) ^ 2) volume ∧
        (∫ x : E 3, (g M x) ^ 2 ∂volume = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν_M ξ‖ ^ 2 ∂volume) ∧
        (∀ y : E 3, ∫ x : E 3, (g M (x + y) - g M x) ^ 2 ∂volume =
          (2 * Real.pi) ^ (-(3 : ℝ)) *
            ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
              ‖charFun ν_M ξ‖ ^ 2 ∂volume)) →
      ∀ (M_tr : ℝ), 0 < M_tr →
        let ν_h : Mat k' 3 → Measure (E 3) := fun M ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (min (g M x) M_tr))
        ∀ (N_rec : ℕ) (Q_top : ℕ → ℝ) (j : ℝ) (P_t C_cross t : ℝ),
          5 < j → 0 ≤ P_t → 0 ≤ C_cross → 0 < t → t ≤ 1 →
          (∀ i ≤ N_rec, 0 ≤ Q_top i) →
          (∀ i ≤ N_rec, ∀ q, μ (cube i q) ≤ ENNReal.ofReal (Q_top i)) →
          (∀ i ≤ N_rec, Q_top i * P_t ≤ C_cross * ((2 : ℝ)⁻¹ ^ i) ^ j * max 1 ((t / ((2 : ℝ)⁻¹ ^ i)) ^ 2)) →
          (μ univ).toReal * P_t ≤ C_cross →
          ENNReal.ofReal P_t *
            ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖},
              ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume ≤
          ENNReal.ofReal (C_25 * (μ univ).toReal *
            (C_cross * (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2 +
              P_t * ((2 : ℝ)⁻¹ ^ N_rec) ^ (s - 3))) := by
  obtain ⟨C3, hC3_pos, h3d⟩ := source_3d_annulus_fourier_bound hk' hb'
  have hbox_meas : MeasurableSet (box k' 3 b') := by
    have hEq : box k' 3 b' = ⋂ (a : Fin 3) (j : Fin k'), {M : Mat k' 3 | |M a j| ≤ b'} := by ext M; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem a j)) continuous_const).measurableSet
  have hbox_vol : (volume : Measure (Mat k' 3)) (box k' 3 b') = ENNReal.ofReal ((2 * b') ^ (3 * k')) := by
    have h := volume_box_match (k := k') (m := 3) (b := b') hb'.le; simpa [mul_comm] using h
  have hB1_meas : MeasurableSet {ξ : E 3 | ‖ξ‖ < 1} := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hB1_vol : (volume : Measure (E 3)) {ξ : E 3 | ‖ξ‖ < 1} < ⊤ :=
    (measure_mono (fun ξ hξ ↦ by simpa [Metric.mem_ball, dist_zero_right] using hξ :
      {ξ : E 3 | ‖ξ‖ < 1} ⊆ Metric.ball (0 : E 3) 1)).trans_lt measure_ball_lt_top
  have hA_meas : ∀ i : ℕ, MeasurableSet {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)} := fun i ↦
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  set γ : ℝ := s - 3
  have hγ0 : 0 < γ := sub_pos.mpr hs3
  have hqγ_lt1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqγ_pos : 0 < 1 - (2 : ℝ) ^ (-γ) := sub_pos.mpr hqγ_lt1
  set V_box : ℝ := (2 * b') ^ (3 * k')
  have hV_box : 0 < V_box := by positivity
  set V_B1 : ℝ := ((volume : Measure (E 3)) {ξ : E 3 | ‖ξ‖ < 1}).toReal
  have hV_B1 : 0 ≤ V_B1 := ENNReal.toReal_nonneg
  set C_25 : ℝ := 2 * max (9 * Real.pi ^ 2 * V_box * V_B1 + 36 * Real.pi ^ 2 * C3)
      (4 * C3 * C_ball / (1 - (2 : ℝ) ^ (-γ)))
  have hC_25 : 0 < C_25 := by positivity
  refine ⟨C_25, hC_25, fun μ _ g hg_meas hg_nn hcube_s hae_g M_tr hM_tr N_rec Q_top j P_t C_cross t
    hj5 hPt hCc ht ht1 hQnn hQcube hQcross hmPt ↦ ?_⟩
  let ν_h : Mat k' 3 → Measure (E 3) := fun M ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (min (g M x) M_tr))
  let ν : Mat k' 3 → Measure (E 3) := fun M ↦ (μ.map (splitZ k')).map (PA M)
  haveI : ∀ M, IsFiniteMeasure (ν M) := fun M ↦ Measure.isFiniteMeasure_map _ _
  have hν_real : ∀ M, (ν M).real univ = (μ univ).toReal := fun M ↦ by
    dsimp [ν]
    have h1 : Measurable (PA M) :=
      (continuous_snd.sub ((Matrix.toEuclideanLin M).continuous_of_finiteDimensional.comp continuous_fst)).measurable
    rw [Measure.real, Measure.map_apply h1 MeasurableSet.univ, preimage_univ,
      Measure.map_apply (splitZ k').continuous.measurable MeasurableSet.univ, preimage_univ]
  have hm_cf : Measurable fun p : Mat k' 3 × E 3 ↦ charFun (ν p.1) p.2 := measurable_charFun_proj3 μ
  have hB1_bd : ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1},
      ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (V_box * V_B1 * (μ univ).toReal * (μ univ).toReal) := by
    have hpt : ∀ M, ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (V_B1 * (μ univ).toReal * (μ univ).toReal) := fun M ↦ by
      calc ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume
          ≤ ∫⁻ _ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal ((μ univ).toReal ^ 2) ∂volume :=
            setLIntegral_mono' hB1_meas fun ξ _ ↦ ENNReal.ofReal_le_ofReal (by
              have h1 := norm_charFun_le (μ := ν M) ξ; rw [hν_real M] at h1
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
        _ = ENNReal.ofReal ((μ univ).toReal ^ 2) * volume {ξ : E 3 | ‖ξ‖ < 1} := setLIntegral_const _ _
        _ = ENNReal.ofReal (V_B1 * (μ univ).toReal * (μ univ).toReal) := by
            rw [← ENNReal.ofReal_toReal hB1_vol.ne, ← ENNReal.ofReal_mul (sq_nonneg _)]
            congr 1; dsimp [V_B1]; ring
    calc ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume
        ≤ ∫⁻ _M in box k' 3 b', ENNReal.ofReal (V_B1 * (μ univ).toReal * (μ univ).toReal) ∂volume :=
          setLIntegral_mono' hbox_meas fun M _ ↦ hpt M
      _ = ENNReal.ofReal (V_box * V_B1 * (μ univ).toReal * (μ univ).toReal) := by
          rw [setLIntegral_const, hbox_vol, ← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [V_box]; ring
  have hAi_s_bd : ∀ i : ℕ, ∫⁻ M in box k' 3 b',
      ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
        ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ i) := by
    intro i
    refine (h3d μ i (by positivity) (hcube_s i)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : ((2 : ℝ) ^ i) ^ 3 * ((2 : ℝ)⁻¹ ^ i) ^ s = ((2 : ℝ) ^ (-γ)) ^ i := by
      have h1 : ((2 : ℝ) ^ i) ^ 3 = (2 : ℝ) ^ ((3 * i : ℕ) : ℝ) := by rw [← pow_mul, mul_comm, Real.rpow_natCast]
      have h2 : ((2 : ℝ)⁻¹ ^ i) ^ s = (2 : ℝ) ^ (-(i : ℝ) * s) := by
        rw [inv_pow, ← Real.rpow_natCast 2 i, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
      rw [h1, h2, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) i,
        ← Real.rpow_mul (by norm_num)]
      congr 1; dsimp [γ]; push_cast; ring
    exact le_of_eq (by
      calc C3 * (μ univ).toReal * ((2 : ℝ) ^ i) ^ 3 * (C_ball * ((2 : ℝ)⁻¹ ^ i) ^ s)
          = C3 * C_ball * (μ univ).toReal * (((2 : ℝ) ^ i) ^ 3 * ((2 : ℝ)⁻¹ ^ i) ^ s) := by ring
        _ = _ := by rw [hpow])
  have hmaster : ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | t⁻¹ ≤ ‖ξ‖},
        ENNReal.ofReal (‖charFun (ν_h M) ξ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal 2 * ∫⁻ M in box k' 3 b', ∫⁻ ξ : E 3,
        ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_g] with M ⟨hcf2M, hg1, hg2, hgL2, hgshift⟩
    have htailM := (truncation_plancherel_bound (ν M) hcf2M
      (hg_meas.comp (measurable_const.prodMk measurable_id)) (hg_nn M) hg1 hg2 hgL2 hgshift hM_tr).2.2 t ht
    refine htailM.trans ?_
    have hi : Integrable (fun ξ : E 3 ↦ min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) volume :=
      (hcf2M.const_mul 4).mono'
        ((measurable_const.min (by fun_prop : Continuous fun ξ : E 3 ↦ 9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2).measurable).mul
          (measurable_charFun.norm.pow_const 2)).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (le_min (by norm_num) (by positivity)) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun ξ ↦ mul_nonneg (le_min (by norm_num) (by positivity)) (sq_nonneg _))]
  have hm_w : Measurable (Function.uncurry fun M (ξ : E 3) ↦
      ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.min (by fun_prop : Continuous fun p : Mat k' 3 × E 3 ↦
          9 * Real.pi ^ 2 * t ^ 2 * ‖p.2‖ ^ 2).measurable)).mul (hm_cf.norm.pow_const 2))
  refine (mul_le_mul' le_rfl (hmaster.trans (mul_le_mul' le_rfl (lintegral_split_E3_dyadic _ hm_w)))).trans ?_
  rw [mul_left_comm, mul_add]
  have hqj_lt1 : (2 : ℝ) ^ (-(j - 5)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqj_pos : 0 < 1 - (2 : ℝ) ^ (-(j - 5)) := sub_pos.mpr hqj_lt1
  have hinv_ge1 : (1 : ℝ) ≤ 1 / (1 - (2 : ℝ) ^ (-(j - 5))) :=
    (one_le_div hqj_pos).mpr (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(j - 5))])
  have hp1 : ENNReal.ofReal P_t * ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1},
      ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * C_cross * t ^ 2) := by
    have h1 : ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1},
        ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (9 * Real.pi ^ 2 * t ^ 2) *
          ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | ‖ξ‖ < 1},
            ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hbox_meas fun M _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hB1_meas fun ξ hξ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hξ1 : ‖ξ‖ ^ 2 ≤ 1 := by have : ‖ξ‖ ≤ 1 := le_of_lt hξ; nlinarith [norm_nonneg ξ]
      have h9 : 0 ≤ 9 * Real.pi ^ 2 * t ^ 2 := by positivity
      have hmin : min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) ≤ 9 * Real.pi ^ 2 * t ^ 2 :=
        (min_le_right _ _).trans (by nlinarith)
      exact mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
    refine (mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl hB1_bd))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hPt]
    apply ENNReal.ofReal_le_ofReal
    calc P_t * (9 * Real.pi ^ 2 * t ^ 2 * (V_box * V_B1 * (μ univ).toReal * (μ univ).toReal))
        = 9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * ((μ univ).toReal * P_t) * t ^ 2 := by ring
      _ ≤ 9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * C_cross * t ^ 2 := by gcongr
  have hp2 : ENNReal.ofReal P_t * ∑' i : ℕ, ∫⁻ M in box k' 3 b',
      ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
        ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross * (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2 +
        (4 * C3 * C_ball / (1 - (2 : ℝ) ^ (-γ))) * (μ univ).toReal * P_t * ((2 : ℝ)⁻¹ ^ N_rec) ^ γ) := by
    rw [ennreal_tsum_split_7d _ (N_rec + 1), mul_add]
    have hhead25 : ENNReal.ofReal P_t * ∑ i ∈ Finset.range (N_rec + 1),
        ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross *
          (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2) := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ Finset.range (N_rec + 1), ENNReal.ofReal P_t *
            ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume
          ≤ ∑ i ∈ Finset.range (N_rec + 1),
              ENNReal.ofReal (36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross * t ^ 2 * ((2 : ℝ) ^ (-(j - 5))) ^ i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ N_rec := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 : ∫⁻ M in box k' 3 b',
                ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
                  ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
                ENNReal.ofReal (36 * Real.pi ^ 2 * min 1 ((t / ((2 : ℝ)⁻¹ ^ i)) ^ 2)) *
                  ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
                    ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_mono' hbox_meas fun M _ ↦ ?_
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_mono' (hA_meas i) fun ξ hξ ↦ ?_
              rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _)))]
              apply ENNReal.ofReal_le_ofReal
              have hξ_sq : ‖ξ‖ ^ 2 ≤ 4 * ((2 : ℝ) ^ i) ^ 2 := by
                have : ‖ξ‖ ≤ 2 * (2 : ℝ) ^ i := by rw [pow_succ'] at hξ; linarith [hξ.2]
                have hsq := pow_le_pow_left₀ (norm_nonneg ξ) this 2
                linarith [show (2 * (2 : ℝ) ^ i) ^ 2 = 4 * ((2 : ℝ) ^ i) ^ 2 by ring]
              have hdiv : (t / ((2 : ℝ)⁻¹ ^ i)) ^ 2 = t ^ 2 * ((2 : ℝ) ^ i) ^ 2 := by
                rw [div_pow, inv_pow, inv_pow, div_inv_eq_mul]
              have h9 : 0 ≤ 9 * Real.pi ^ 2 * t ^ 2 := by positivity
              have hmin : min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) ≤
                  36 * Real.pi ^ 2 * min 1 ((t / ((2 : ℝ)⁻¹ ^ i)) ^ 2) := by
                rw [hdiv, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 36 * Real.pi ^ 2), mul_one]
                refine min_le_min ?_ (by nlinarith)
                nlinarith [Real.pi_gt_three]
              exact mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
            have h3di := h3d μ i (hQnn i hi_le) (hQcube i hi_le)
            refine (mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl h3di))).trans ?_
            rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _))),
              ← ENNReal.ofReal_mul hPt]
            apply ENNReal.ofReal_le_ofReal
            set a : ℝ := (t / ((2 : ℝ)⁻¹ ^ i)) ^ 2
            have hminmax : min 1 a * max 1 a = a := by
              rcases le_total 1 a with h | h
              · rw [min_eq_left h, max_eq_right h, one_mul]
              · rw [min_eq_right h, max_eq_left h, mul_one]
            have hpow : ((2 : ℝ) ^ i) ^ 3 * (((2 : ℝ)⁻¹ ^ i) ^ j * a) = t ^ 2 * ((2 : ℝ) ^ (-(j - 5))) ^ i := by
              have hdiv_a : a = t ^ 2 * ((2 : ℝ) ^ i) ^ 2 := by
                dsimp [a]; rw [div_pow, inv_pow, inv_pow, div_inv_eq_mul]
              rw [hdiv_a]
              have h1' : ((2 : ℝ) ^ i) ^ 3 * ((2 : ℝ) ^ i) ^ 2 = (2 : ℝ) ^ ((5 * i : ℕ) : ℝ) := by
                rw [← pow_add, ← pow_mul, mul_comm, Real.rpow_natCast]
              have h2' : ((2 : ℝ)⁻¹ ^ i) ^ j = (2 : ℝ) ^ (-(i : ℝ) * j) := by
                rw [inv_pow, ← Real.rpow_natCast 2 i, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
              calc ((2 : ℝ) ^ i) ^ 3 * (((2 : ℝ)⁻¹ ^ i) ^ j * (t ^ 2 * ((2 : ℝ) ^ i) ^ 2))
                  = t ^ 2 * ((((2 : ℝ) ^ i) ^ 3 * ((2 : ℝ) ^ i) ^ 2) * ((2 : ℝ)⁻¹ ^ i) ^ j) := by ring
                _ = t ^ 2 * ((2 : ℝ) ^ ((5 * i : ℕ) : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * j)) := by rw [h1', h2']
                _ = t ^ 2 * ((2 : ℝ) ^ (-(j - 5))) ^ i := by
                    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(j - 5))) i,
                      ← Real.rpow_mul (by norm_num)]; congr 2; push_cast; ring
            have hmin_nn : 0 ≤ min 1 a := le_min zero_le_one (sq_nonneg _)
            calc P_t * (36 * Real.pi ^ 2 * min 1 a * (C3 * (μ univ).toReal * ((2 : ℝ) ^ i) ^ 3 * Q_top i))
                = 36 * Real.pi ^ 2 * C3 * (μ univ).toReal * ((2 : ℝ) ^ i) ^ 3 * (min 1 a * (Q_top i * P_t)) := by ring
              _ ≤ 36 * Real.pi ^ 2 * C3 * (μ univ).toReal * ((2 : ℝ) ^ i) ^ 3 *
                    (min 1 a * (C_cross * ((2 : ℝ)⁻¹ ^ i) ^ j * max 1 a)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQcross i hi_le) hmin_nn) (by positivity)
              _ = 36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross *
                    (((2 : ℝ) ^ i) ^ 3 * (((2 : ℝ)⁻¹ ^ i) ^ j * (min 1 a * max 1 a))) := by ring
              _ = 36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross *
                    (((2 : ℝ) ^ i) ^ 3 * (((2 : ℝ)⁻¹ ^ i) ^ j * a)) := by rw [hminmax]
              _ = 36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross * t ^ 2 * ((2 : ℝ) ^ (-(j - 5))) ^ i := by
                  rw [hpow]; ring
        _ = ENNReal.ofReal (36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross * t ^ 2 *
              ∑ i ∈ Finset.range (N_rec + 1), ((2 : ℝ) ^ (-(j - 5))) ^ i) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross *
              (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have hsum_le : ∑ i ∈ Finset.range (N_rec + 1), ((2 : ℝ) ^ (-(j - 5))) ^ i ≤
                1 / (1 - (2 : ℝ) ^ (-(j - 5))) := by
              rw [one_div, ← tsum_geometric_of_lt_one (by positivity) hqj_lt1]
              exact (summable_geometric_of_lt_one (by positivity) hqj_lt1).sum_le_tsum
                (Finset.range (N_rec + 1)) (fun _ _ ↦ by positivity)
            calc 36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross * t ^ 2 *
                  ∑ i ∈ Finset.range (N_rec + 1), ((2 : ℝ) ^ (-(j - 5))) ^ i
                ≤ 36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross * t ^ 2 *
                  (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) := by gcongr
              _ = _ := by ring
    have htail25 : ENNReal.ofReal P_t * ∑' i : ℕ,
        ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ (i + (N_rec + 1)) ≤ ‖ξ‖ ∧
          ‖ξ‖ < (2 : ℝ) ^ (i + (N_rec + 1) + 1)},
          ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal ((4 * C3 * C_ball / (1 - (2 : ℝ) ^ (-γ))) * (μ univ).toReal * P_t *
          ((2 : ℝ)⁻¹ ^ N_rec) ^ γ) := by
      rw [← ENNReal.tsum_mul_left]
      calc ∑' i : ℕ, ENNReal.ofReal P_t *
            ∫⁻ M in box k' 3 b', ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ (i + (N_rec + 1)) ≤ ‖ξ‖ ∧
              ‖ξ‖ < (2 : ℝ) ^ (i + (N_rec + 1) + 1)},
              ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume
          ≤ ∑' i : ℕ, ENNReal.ofReal (4 * C3 * C_ball * (μ univ).toReal * P_t *
              ((2 : ℝ)⁻¹ ^ N_rec) ^ γ * ((2 : ℝ) ^ (-γ)) ^ i) := by
            refine ENNReal.tsum_le_tsum fun i ↦ ?_
            have h1 : ∫⁻ M in box k' 3 b',
                ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ (i + (N_rec + 1)) ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + (N_rec + 1) + 1)},
                  ENNReal.ofReal (min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume ≤
                ENNReal.ofReal 4 * ∫⁻ M in box k' 3 b',
                  ∫⁻ ξ in {ξ : E 3 | (2 : ℝ) ^ (i + (N_rec + 1)) ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + (N_rec + 1) + 1)},
                    ENNReal.ofReal (‖charFun (ν M) ξ‖ ^ 2) ∂volume ∂volume := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_mono' hbox_meas fun M _ ↦ ?_
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_mono' (hA_meas _) fun ξ _ ↦ ?_
              rw [← ENNReal.ofReal_mul (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
            refine (mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (hAi_s_bd (i + (N_rec + 1)))))).trans ?_
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hPt]
            apply ENNReal.ofReal_le_ofReal
            have hpow : ((2 : ℝ) ^ (-γ)) ^ (i + (N_rec + 1)) ≤ ((2 : ℝ)⁻¹ ^ N_rec) ^ γ * ((2 : ℝ) ^ (-γ)) ^ i := by
              rw [pow_add, pow_succ]
              have h2eq : ((2 : ℝ) ^ (-γ)) ^ N_rec = ((2 : ℝ)⁻¹ ^ N_rec) ^ γ := by
                rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
                  ← Real.rpow_natCast 2 N_rec, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) N_rec, ← Real.rpow_mul (by norm_num)]
                congr 1; ring
              rw [h2eq]
              have hle1 : (2 : ℝ) ^ (-γ) ≤ 1 := hqγ_lt1.le
              have hprod_nn : 0 ≤ ((2 : ℝ) ^ (-γ)) ^ i * ((2 : ℝ)⁻¹ ^ N_rec) ^ γ := by positivity
              calc ((2 : ℝ) ^ (-γ)) ^ i * (((2 : ℝ)⁻¹ ^ N_rec) ^ γ * (2 : ℝ) ^ (-γ))
                  = (((2 : ℝ) ^ (-γ)) ^ i * ((2 : ℝ)⁻¹ ^ N_rec) ^ γ) * (2 : ℝ) ^ (-γ) := by ring
                _ ≤ (((2 : ℝ) ^ (-γ)) ^ i * ((2 : ℝ)⁻¹ ^ N_rec) ^ γ) * 1 := mul_le_mul_of_nonneg_left hle1 hprod_nn
                _ = ((2 : ℝ)⁻¹ ^ N_rec) ^ γ * ((2 : ℝ) ^ (-γ)) ^ i := by ring
            calc P_t * (4 * (C3 * C_ball * (μ univ).toReal * ((2 : ℝ) ^ (-γ)) ^ (i + (N_rec + 1))))
                = 4 * C3 * C_ball * (μ univ).toReal * P_t * ((2 : ℝ) ^ (-γ)) ^ (i + (N_rec + 1)) := by ring
              _ ≤ 4 * C3 * C_ball * (μ univ).toReal * P_t * (((2 : ℝ)⁻¹ ^ N_rec) ^ γ * ((2 : ℝ) ^ (-γ)) ^ i) := by gcongr
              _ = _ := by ring
        _ = ENNReal.ofReal (∑' i : ℕ, 4 * C3 * C_ball * (μ univ).toReal * P_t *
              ((2 : ℝ)⁻¹ ^ N_rec) ^ γ * ((2 : ℝ) ^ (-γ)) ^ i) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              ((summable_geometric_of_lt_one (by positivity) hqγ_lt1).mul_left _)).symm
        _ = ENNReal.ofReal ((4 * C3 * C_ball / (1 - (2 : ℝ) ^ (-γ))) * (μ univ).toReal * P_t *
              ((2 : ℝ)⁻¹ ^ N_rec) ^ γ) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hqγ_lt1]
            congr 1; rw [div_eq_mul_inv]; ring
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hhead25 htail25
  refine (mul_le_mul' le_rfl (add_le_add hp1 hp2)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * C_cross * t ^ 2 ≤
      9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * C_cross * (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2 := by
    have hnn : 0 ≤ 9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * C_cross * t ^ 2 := by positivity
    calc 9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * C_cross * t ^ 2
        = (9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * C_cross * t ^ 2) * 1 := (mul_one _).symm
      _ ≤ (9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * C_cross * t ^ 2) *
            (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) := mul_le_mul_of_nonneg_left hinv_ge1 hnn
      _ = _ := by ring
  have hA : 2 * (9 * Real.pi ^ 2 * V_box * V_B1 + 36 * Real.pi ^ 2 * C3) ≤ C_25 := by
    dsimp [C_25]; gcongr; exact le_max_left _ _
  have hB : 2 * (4 * C3 * C_ball / (1 - (2 : ℝ) ^ (-γ))) ≤ C_25 := by
    dsimp [C_25]; gcongr; exact le_max_right _ _
  calc 2 * (9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * C_cross * t ^ 2 +
        (36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross * (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2 +
          4 * C3 * C_ball / (1 - (2 : ℝ) ^ (-γ)) * (μ univ).toReal * P_t * ((2 : ℝ)⁻¹ ^ N_rec) ^ γ))
      ≤ 2 * (9 * Real.pi ^ 2 * V_box * V_B1 * (μ univ).toReal * C_cross * (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2 +
        (36 * Real.pi ^ 2 * C3 * (μ univ).toReal * C_cross * (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2 +
          4 * C3 * C_ball / (1 - (2 : ℝ) ^ (-γ)) * (μ univ).toReal * P_t * ((2 : ℝ)⁻¹ ^ N_rec) ^ γ)) := by linarith
    _ = (2 * (9 * Real.pi ^ 2 * V_box * V_B1 + 36 * Real.pi ^ 2 * C3)) *
          ((μ univ).toReal * (C_cross * (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2)) +
        (2 * (4 * C3 * C_ball / (1 - (2 : ℝ) ^ (-γ)))) *
          ((μ univ).toReal * (P_t * ((2 : ℝ)⁻¹ ^ N_rec) ^ γ)) := by ring
    _ ≤ C_25 * ((μ univ).toReal * (C_cross * (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2)) +
        C_25 * ((μ univ).toReal * (P_t * ((2 : ℝ)⁻¹ ^ N_rec) ^ γ)) := by gcongr
    _ = C_25 * (μ univ).toReal *
          (C_cross * (1 / (1 - (2 : ℝ) ^ (-(j - 5)))) * t ^ 2 + P_t * ((2 : ℝ)⁻¹ ^ N_rec) ^ γ) := by ring

end SingletonRect.MatchHelpers
