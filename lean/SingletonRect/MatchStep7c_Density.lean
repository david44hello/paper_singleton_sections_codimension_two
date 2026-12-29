-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep7b_Plancherel

/-!
# Proposition 2.1 Step 7c: 3D `L²` Density `g_M` & Truncation Plancherel Estimate `(2.4)`–`(2.5)`

Constructs the `L²` density `g` of any compactly supported finite measure `ν` on `E 3` with
`charFun ν ∈ L²(E 3)` as the `L²`-limit of Gaussian mollifications `gMoll ν (2⁻ⁿ)`, and proves
that its height-`M` truncation `h = min(g, M)` satisfies:
1. `0 ≤ h ≤ M` everywhere and `h = 0` outside `closedBall 0 R₀`,
2. `charFun (g dx) = charFun ν` and `∫ (g - h) ≤ (1 / M) * (2π)⁻³ ∫ ‖charFun ν‖²`,
3. Truncation Plancherel bound for every `t > 0`:
   `∫⁻_{‖ξ‖ ≥ t⁻¹} ofReal (‖charFun (h dx) ξ‖²) ≤ ofReal (2 * ∫ min(4, 9 π² t² ‖ξ‖²) ‖charFun ν ξ‖²)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SingletonRect.MatchHelpers

open KPlane

/-- Gaussian mollification of a finite measure `ν` on `E 3` at scale `t > 0`. -/
def gMoll (ν : Measure (E 3)) (t : ℝ) (x : E 3) : ℝ :=
  (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
    ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂ν

lemma gMoll_nonneg (ν : Measure (E 3)) {t : ℝ} (ht : 0 < t) (x : E 3) :
    0 ≤ gMoll ν t x :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

lemma continuous_gMoll (ν : Measure (E 3)) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    Continuous (gMoll ν t) := by
  unfold gMoll
  refine continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_)
  · intro x; exact (by fun_prop : Continuous fun w : E 3 ↦
      Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))).aestronglyMeasurable
  · intro x; refine ae_of_all _ fun w ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  · exact ae_of_all _ fun w ↦ by fun_prop

lemma gMoll_le_const (ν : Measure (E 3)) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) (x : E 3) :
    gMoll ν t x ≤ (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * ν.real univ := by
  unfold gMoll
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂ν
      ≤ ∫ _w : E 3, (1 : ℝ) ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (integrable_const 1)
          (ae_of_all _ fun w ↦ Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    _ = ν.real univ := by simp

lemma integrable_gMoll (ν : Measure (E 3)) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    Integrable (gMoll ν t) volume := by
  have hm : Measurable (gMoll ν t) := (continuous_gMoll ν ht).measurable
  have hfin : ∫⁻ x : E 3, ENNReal.ofReal (gMoll ν t x) ∂volume < ⊤ := by
    have h1 : ∀ x : E 3, ENNReal.ofReal (gMoll ν t x) =
        ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2)) *
          ∫⁻ w : E 3, ENNReal.ofReal (Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) ∂ν := by
      intro x; unfold gMoll
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hi : Integrable (fun w : E 3 ↦ Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) ν :=
        Integrable.of_bound (by fun_prop : Continuous fun w : E 3 ↦
          Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    simp_rw [h1]
    have hm_pair : Measurable (Function.uncurry fun x w : E 3 ↦
        ENNReal.ofReal (Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun p : E 3 × E 3 ↦
        Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))).measurable
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hm_pair.aemeasurable]
    have hinner : ∀ w : E 3,
        ∫⁻ x : E 3, ENNReal.ofReal (Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) ∂volume =
          ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2)) := by
      intro w
      have hi : Integrable (fun x : E 3 ↦ Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) volume := by
        have h0 : Integrable (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) volume :=
          (integrable_gaussian_E3 (a := 1 / (2 * t ^ 2)) (by positivity)).congr
            (ae_of_all _ fun z ↦ by dsimp only; congr 1; ring)
        exact h0.comp_sub_right w
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        integral_sub_right_eq_self (fun x : E 3 ↦ Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2))) w]
      have heq : (fun x : E 3 ↦ Real.exp (-‖x‖ ^ 2 / (2 * t ^ 2))) =
          fun x : E 3 ↦ Real.exp (-(1 / (2 * t ^ 2)) * ‖x‖ ^ 2) := by ext x; congr 1; ring
      rw [heq, gaussian_integral_E3 (by positivity)]
      congr 1; congr 1; field_simp [ht.ne']
    simp_rw [hinner]
    rw [lintegral_const, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add (by positivity), show -(3 : ℝ) / 2 + 3 / 2 = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    exact measure_lt_top ν univ
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hEq : (∫⁻ x : E 3, ‖gMoll ν t x‖ₑ ∂volume) = ∫⁻ x : E 3, ENNReal.ofReal (gMoll ν t x) ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.enorm_eq_ofReal (gMoll_nonneg ν ht x)]
  rw [HasFiniteIntegral, hEq]
  exact hfin

/-- Exact `L²` inner product of two Gaussian mollifications via `gaussian_conv_E3` + `KPlane.J_eq_fourier`. -/
lemma integral_gMoll_mul_gMoll (ν₁ ν₂ : Measure (E 3)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ∫ x : E 3, gMoll ν₁ t x * gMoll ν₂ s x ∂volume =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        (∫ ξ : E 3, charFun ν₁ ξ * (starRingEnd ℂ) (charFun ν₂ ξ) *
          (Real.exp (-((t ^ 2 + s ^ 2) * ‖ξ‖ ^ 2) / 2) : ℝ) ∂volume).re := by
  -- Use `lintegral` Tonelli (all terms nonnegative) to swap `x` inside `(w₁, w₂)`.
  set C_ts : ℝ := (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * s ^ 2) ^ (-(3 : ℝ) / 2)
  have hC_ts : 0 < C_ts := by positivity
  set ρ : ℝ := Real.sqrt (t ^ 2 + s ^ 2)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ2 : ρ ^ 2 = t ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hprod_int : Integrable (fun x : E 3 ↦ gMoll ν₁ t x * gMoll ν₂ s x) volume := by
    refine ((integrable_gMoll ν₁ ht).mul_const ((2 * Real.pi * s ^ 2) ^ (-(3 : ℝ) / 2) * ν₂.real univ)).mono'
      ((continuous_gMoll ν₁ ht).mul (continuous_gMoll ν₂ hs)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gMoll_nonneg ν₁ ht x) (gMoll_nonneg ν₂ hs x))]
    exact mul_le_mul_of_nonneg_left (gMoll_le_const ν₂ hs x) (gMoll_nonneg ν₁ ht x)
  have hLHS_enn : ENNReal.ofReal (∫ x : E 3, gMoll ν₁ t x * gMoll ν₂ s x ∂volume) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * KPlane.J ρ ν₁ ν₂) := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ fun x ↦ mul_nonneg (gMoll_nonneg ν₁ ht x) (gMoll_nonneg ν₂ hs x))]
    have hpt : ∀ x : E 3, ENNReal.ofReal (gMoll ν₁ t x * gMoll ν₂ s x) =
        ENNReal.ofReal C_ts *
          ∫⁻ w₁ : E 3, ∫⁻ w₂ : E 3,
            ENNReal.ofReal (Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) *
              Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2))) ∂ν₂ ∂ν₁ := by
      intro x
      have hi1 : Integrable (fun w₁ : E 3 ↦ Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2))) ν₁ :=
        Integrable.of_bound (by fun_prop : Continuous fun w : E 3 ↦
          Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hi2 : Integrable (fun w₂ : E 3 ↦ Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2))) ν₂ :=
        Integrable.of_bound (by fun_prop : Continuous fun w : E 3 ↦
          Real.exp (-‖x - w‖ ^ 2 / (2 * s ^ 2))).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      unfold gMoll
      have hm_w1 : Measurable (fun w₁ : E 3 ↦ ENNReal.ofReal (Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)))) :=
        ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun w₁ : E 3 ↦
          Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2))).measurable
      rw [show (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (∫ w₁, Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) ∂ν₁) *
            ((2 * Real.pi * s ^ 2) ^ (-(3 : ℝ) / 2) * (∫ w₂, Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2)) ∂ν₂)) =
            C_ts * ((∫ w₁, Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) ∂ν₁) *
              (∫ w₂, Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2)) ∂ν₂)) by dsimp [C_ts]; ring,
        ENNReal.ofReal_mul hC_ts.le, ENNReal.ofReal_mul (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
        ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ← lintegral_mul_const _ hm_w1]
      congr 1; refine lintegral_congr fun w₁ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun w₂ ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm3 : Measurable fun p : E 3 × (E 3 × E 3) ↦
        ENNReal.ofReal (Real.exp (-‖p.1 - p.2.1‖ ^ 2 / (2 * t ^ 2)) *
          Real.exp (-‖p.1 - p.2.2‖ ^ 2 / (2 * s ^ 2))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun p : E 3 × (E 3 × E 3) ↦
        Real.exp (-‖p.1 - p.2.1‖ ^ 2 / (2 * t ^ 2)) *
          Real.exp (-‖p.1 - p.2.2‖ ^ 2 / (2 * s ^ 2))).measurable
    have hswap1 : (∫⁻ x : E 3, ∫⁻ w₁ : E 3, ∫⁻ w₂ : E 3,
          ENNReal.ofReal (Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) *
            Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2))) ∂ν₂ ∂ν₁ ∂volume) =
        ∫⁻ w₁ : E 3, ∫⁻ w₂ : E 3, ∫⁻ x : E 3,
          ENNReal.ofReal (Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) *
            Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2))) ∂volume ∂ν₂ ∂ν₁ := by
      have h1 : ∀ x : E 3,
          (∫⁻ w₁ : E 3, ∫⁻ w₂ : E 3,
            ENNReal.ofReal (Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) *
              Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2))) ∂ν₂ ∂ν₁) =
          ∫⁻ q : E 3 × E 3,
            ENNReal.ofReal (Real.exp (-‖x - q.1‖ ^ 2 / (2 * t ^ 2)) *
              Real.exp (-‖x - q.2‖ ^ 2 / (2 * s ^ 2))) ∂(ν₁.prod ν₂) := fun x ↦
        (lintegral_prod _ (hm3.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
      simp_rw [h1]
      rw [lintegral_lintegral_swap hm3.aemeasurable, lintegral_prod _ (hm3.lintegral_prod_left').aemeasurable]
    rw [hswap1]
    have hconv : ∀ w₁ w₂ : E 3,
        ∫⁻ x : E 3, ENNReal.ofReal (Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) *
            Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2))) ∂volume =
          ENNReal.ofReal ((2 * Real.pi * t ^ 2 * s ^ 2 / (t ^ 2 + s ^ 2)) ^ ((3 : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp (-‖w₁ - w₂‖ ^ 2 / (2 * ρ ^ 2))) := by
      intro w₁ w₂
      have hi : Integrable (fun x : E 3 ↦
          Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) * Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2))) volume := by
        have hdom1 : Integrable (fun x : E 3 ↦ Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2))) volume := by
          have h0 : Integrable (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) volume :=
            (integrable_gaussian_E3 (a := 1 / (2 * t ^ 2)) (by positivity)).congr
              (ae_of_all _ fun z ↦ by dsimp only; congr 1; ring)
          exact h0.comp_sub_right w₁
        refine hdom1.mono'
          (by fun_prop : Continuous fun x : E 3 ↦ Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) *
            Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (show 0 ≤ 2 * s ^ 2 by positivity)))
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity),
        gaussian_conv_E3 ht hs w₁ w₂, hρ2, ENNReal.ofReal_mul (by positivity)]
    simp_rw [hconv]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC_ts.le]
    have hcoeff : C_ts * (2 * Real.pi * t ^ 2 * s ^ 2 / (t ^ 2 + s ^ 2)) ^ ((3 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ρ ^ (-(3 : ℝ)) := by
      dsimp [C_ts]
      have h1 : (2 * Real.pi * t ^ 2 * s ^ 2 / (t ^ 2 + s ^ 2)) ^ ((3 : ℝ) / 2) =
          (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) * (s ^ 2) ^ ((3 : ℝ) / 2) * (ρ ^ 2) ^ (-(3 : ℝ) / 2) := by
        rw [← hρ2, show 2 * Real.pi * t ^ 2 * s ^ 2 / ρ ^ 2 = (2 * Real.pi * t ^ 2) * s ^ 2 * (ρ ^ 2)⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity), neg_div, ← Real.rpow_neg (by positivity)]
      have h2 : (2 * Real.pi * s ^ 2) ^ (-(3 : ℝ) / 2) =
          (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (s ^ 2) ^ (-(3 : ℝ) / 2) :=
        Real.mul_rpow (by positivity) (by positivity)
      have h3 : (ρ ^ 2) ^ (-(3 : ℝ) / 2) = ρ ^ (-(3 : ℝ)) := by
        rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]; congr 1; norm_num
      rw [h1, h2, h3]
      have hc1 : (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), show -(3 : ℝ) / 2 + 3 / 2 = 0 by ring, Real.rpow_zero]
      have hc2 : (s ^ 2) ^ (-(3 : ℝ) / 2) * (s ^ 2) ^ ((3 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), show -(3 : ℝ) / 2 + 3 / 2 = 0 by ring, Real.rpow_zero]
      calc (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
            ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (s ^ 2) ^ (-(3 : ℝ) / 2)) *
            ((2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) * (s ^ 2) ^ ((3 : ℝ) / 2) * ρ ^ (-(3 : ℝ)))
          = ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2)) *
            ((s ^ 2) ^ (-(3 : ℝ) / 2) * (s ^ 2) ^ ((3 : ℝ) / 2)) *
            ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * ρ ^ (-(3 : ℝ))) := by ring
        _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ρ ^ (-(3 : ℝ)) := by rw [hc1, hc2, one_mul, one_mul]
    rw [hcoeff]
    have hgE_enn : (∫⁻ w₁ : E 3, ∫⁻ w₂ : E 3,
          ENNReal.ofReal (Real.exp (-‖w₁ - w₂‖ ^ 2 / (2 * ρ ^ 2))) ∂ν₂ ∂ν₁) =
        ENNReal.ofReal (gE ρ ν₁ ν₂) := by
      unfold gE
      have hinner : ∀ w₁ : E 3,
          ∫⁻ w₂ : E 3, ENNReal.ofReal (Real.exp (-‖w₁ - w₂‖ ^ 2 / (2 * ρ ^ 2))) ∂ν₂ =
            ENNReal.ofReal (∫ w₂ : E 3, Real.exp (-‖w₁ - w₂‖ ^ 2 / (2 * ρ ^ 2)) ∂ν₂) := by
        intro w₁
        have hi : Integrable (fun w₂ : E 3 ↦ Real.exp (-‖w₁ - w₂‖ ^ 2 / (2 * ρ ^ 2))) ν₂ :=
          Integrable.of_bound (by fun_prop : Continuous fun w : E 3 ↦
            Real.exp (-‖w₁ - w‖ ^ 2 / (2 * ρ ^ 2))).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
      simp_rw [hinner]
      have ho : Integrable (fun w₁ : E 3 ↦ ∫ w₂ : E 3, Real.exp (-‖w₁ - w₂‖ ^ 2 / (2 * ρ ^ 2)) ∂ν₂) ν₁ := by
        refine Integrable.of_bound ?_ (ν₂.real univ) (ae_of_all _ fun w₁ ↦ ?_)
        · exact ((by fun_prop : Continuous fun p : E 3 × E 3 ↦
            Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * ρ ^ 2))).stronglyMeasurable.integral_prod_right).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
          calc ∫ w₂ : E 3, Real.exp (-‖w₁ - w₂‖ ^ 2 / (2 * ρ ^ 2)) ∂ν₂
              ≤ ∫ _w₂ : E 3, (1 : ℝ) ∂ν₂ :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (integrable_const 1)
                  (ae_of_all _ fun w ↦ Real.exp_le_one_iff.mpr
                    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
            _ = ν₂.real univ := by simp
      exact (ofReal_integral_eq_lintegral_ofReal ho (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)).symm
    rw [hgE_enn, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold KPlane.J; ring
  have hLHS_real : ∫ x : E 3, gMoll ν₁ t x * gMoll ν₂ s x ∂volume =
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * KPlane.J ρ ν₁ ν₂ := by
    have hnn1 : 0 ≤ ∫ x : E 3, gMoll ν₁ t x * gMoll ν₂ s x ∂volume :=
      integral_nonneg fun x ↦ mul_nonneg (gMoll_nonneg ν₁ ht x) (gMoll_nonneg ν₂ hs x)
    have hnn2 : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * KPlane.J ρ ν₁ ν₂ := by
      unfold KPlane.J gE; exact mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le))
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hLHS_enn
  rw [hLHS_real]
  have hJ := congrArg Complex.re (KPlane.J_eq_fourier ν₁ ν₂ hρ)
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hJ
  rw [hJ, ← mul_assoc, ← Real.rpow_add (by positivity), Nat.cast_ofNat,
    show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -(3 : ℝ) by ring, hρ2]

/-- Exact `L²` distance squared between two Gaussian mollifications `gMoll ν t` and `gMoll ν s`. -/
lemma integral_gMoll_sub_sq (ν : Measure (E 3)) [IsFiniteMeasure ν] {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    ∫ x : E 3, (gMoll ν t x - gMoll ν s x) ^ 2 ∂volume =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 *
          (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(s ^ 2 * ‖ξ‖ ^ 2) / 2)) ^ 2 ∂volume := by
  have hi_mul : ∀ {a b : ℝ}, 0 < a → 0 < b → Integrable (fun x : E 3 ↦ gMoll ν a x * gMoll ν b x) volume := by
    intro a b ha hb
    refine ((integrable_gMoll ν ha).mul_const ((2 * Real.pi * b ^ 2) ^ (-(3 : ℝ) / 2) * ν.real univ)).mono'
      ((continuous_gMoll ν ha).mul (continuous_gMoll ν hb)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gMoll_nonneg ν ha x) (gMoll_nonneg ν hb x))]
    exact mul_le_mul_of_nonneg_left (gMoll_le_const ν hb x) (gMoll_nonneg ν ha x)
  have h1 : (fun x : E 3 ↦ (gMoll ν t x - gMoll ν s x) ^ 2) =
      fun x : E 3 ↦ gMoll ν t x * gMoll ν t x - 2 * (gMoll ν t x * gMoll ν s x) + gMoll ν s x * gMoll ν s x := by
    ext x; ring
  have hsub_i : Integrable (fun x : E 3 ↦ gMoll ν t x * gMoll ν t x - 2 * (gMoll ν t x * gMoll ν s x)) volume :=
    (hi_mul ht ht).sub ((hi_mul ht hs).const_mul 2)
  rw [h1, integral_add hsub_i (hi_mul hs hs),
    integral_sub (hi_mul ht ht) ((hi_mul ht hs).const_mul 2), integral_const_mul,
    integral_gMoll_mul_gMoll ν ν ht ht, integral_gMoll_mul_gMoll ν ν ht hs,
    integral_gMoll_mul_gMoll ν ν hs hs]
  have hre_cf : ∀ {a : ℝ}, 0 < a →
      (∫ ξ : E 3, charFun ν ξ * (starRingEnd ℂ) (charFun ν ξ) *
        (Real.exp (-(a * ‖ξ‖ ^ 2) / 2) : ℝ) ∂volume).re =
      ∫ ξ : E 3, ‖charFun ν ξ‖ ^ 2 * Real.exp (-(a * ‖ξ‖ ^ 2) / 2) ∂volume := by
    intro a ha
    have hEq : (fun ξ : E 3 ↦ charFun ν ξ * (starRingEnd ℂ) (charFun ν ξ) *
        (Real.exp (-(a * ‖ξ‖ ^ 2) / 2) : ℝ)) =
        fun ξ : E 3 ↦ ((‖charFun ν ξ‖ ^ 2 * Real.exp (-(a * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) := by
      ext ξ; rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hEq, integral_complex_ofReal, Complex.ofReal_re]
  rw [hre_cf (by positivity : 0 < t ^ 2 + t ^ 2),
    hre_cf (by positivity : 0 < t ^ 2 + s ^ 2),
    hre_cf (by positivity : 0 < s ^ 2 + s ^ 2)]
  have hint_g : ∀ {a : ℝ}, 0 < a →
      Integrable (fun ξ : E 3 ↦ ‖charFun ν ξ‖ ^ 2 * Real.exp (-(a * ‖ξ‖ ^ 2) / 2)) volume := by
    intro a ha
    refine ((integrable_gaussian_E3 (a := a / 2) (by positivity)).const_mul (ν.real univ ^ 2)).mono'
      ((measurable_charFun.norm.pow_const 2).mul
        (by fun_prop : Continuous fun ξ : E 3 ↦ Real.exp (-(a * ‖ξ‖ ^ 2) / 2)).measurable).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), show -(a * ‖ξ‖ ^ 2) / 2 = -(a / 2) * ‖ξ‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2) (Real.exp_pos _).le
  rw [← mul_assoc, mul_comm 2 ((2 * Real.pi) ^ (-(3 : ℝ))), mul_assoc, ← mul_sub, ← mul_add]
  congr 1
  have hsub_cf : Integrable (fun ξ : E 3 ↦
      ‖charFun ν ξ‖ ^ 2 * Real.exp (-((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2) -
      2 * (‖charFun ν ξ‖ ^ 2 * Real.exp (-((t ^ 2 + s ^ 2) * ‖ξ‖ ^ 2) / 2))) volume :=
    (hint_g (by positivity)).sub ((hint_g (by positivity)).const_mul 2)
  rw [← integral_const_mul, ← integral_sub (hint_g (by positivity)) ((hint_g (by positivity)).const_mul 2),
    ← integral_add hsub_cf (hint_g (by positivity))]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have e1 : Real.exp (-((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2) = Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-((t ^ 2 + s ^ 2) * ‖ξ‖ ^ 2) / 2) =
      Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) * Real.exp (-(s ^ 2 * ‖ξ‖ ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((s ^ 2 + s ^ 2) * ‖ξ‖ ^ 2) / 2) = Real.exp (-(s ^ 2 * ‖ξ‖ ^ 2) / 2) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring
  dsimp only
  rw [e1, e2, e3]; ring

/-- Exact `L²` translation-difference norm squared for `gMoll ν t`:
`∫ x, (gMoll ν t (x + y) - gMoll ν t x)² = (2π)⁻³ ∫ ‖exp(-i ⟨y, ξ⟩) - 1‖² ‖charFun ν ξ‖² exp(-t² ‖ξ‖²)`. -/
lemma integral_gMoll_shift_sub_sq (ν : Measure (E 3)) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t)
    (y : E 3) :
    ∫ x : E 3, (gMoll ν t (x + y) - gMoll ν t x) ^ 2 ∂volume =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
          ‖charFun ν ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2)) ∂volume := by
  let νy : Measure (E 3) := ν.map (fun w : E 3 ↦ w - y)
  haveI : IsFiniteMeasure νy := Measure.isFiniteMeasure_map ν _
  have hshift_eq : ∀ x : E 3, gMoll ν t (x + y) = gMoll νy t x := by
    intro x; unfold gMoll; congr 1
    dsimp [νy]
    rw [integral_map (by fun_prop : Continuous fun w : E 3 ↦ w - y).measurable.aemeasurable
      (by fun_prop : Continuous fun w : E 3 ↦ Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only; rw [show x - (w - y) = x + y - w by abel]
  have hcf_y : ∀ ξ : E 3, charFun νy ξ = Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) * charFun ν ξ := by
    intro ξ
    rw [charFun_apply, charFun_apply]
    dsimp [νy]
    rw [integral_map (by fun_prop : Continuous fun w : E 3 ↦ w - y).measurable.aemeasurable
      (by fun_prop : Continuous fun w : E 3 ↦ Complex.exp ((inner ℝ w ξ : ℝ) * Complex.I)).aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [← Complex.exp_add, inner_sub_left]
    congr 1; push_cast; ring
  simp_rw [hshift_eq]
  have hi_mul : ∀ (α β : Measure (E 3)) [IsFiniteMeasure α] [IsFiniteMeasure β],
      Integrable (fun x : E 3 ↦ gMoll α t x * gMoll β t x) volume := by
    intro α β _ _
    refine ((integrable_gMoll α ht).mul_const ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * β.real univ)).mono'
      ((continuous_gMoll α ht).mul (continuous_gMoll β ht)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gMoll_nonneg α ht x) (gMoll_nonneg β ht x))]
    exact mul_le_mul_of_nonneg_left (gMoll_le_const β ht x) (gMoll_nonneg α ht x)
  have h1 : (fun x : E 3 ↦ (gMoll νy t x - gMoll ν t x) ^ 2) =
      fun x : E 3 ↦ gMoll νy t x * gMoll νy t x - 2 * (gMoll νy t x * gMoll ν t x) + gMoll ν t x * gMoll ν t x := by
    ext x; ring
  have hsub_y : Integrable (fun x : E 3 ↦ gMoll νy t x * gMoll νy t x - 2 * (gMoll νy t x * gMoll ν t x)) volume :=
    (hi_mul νy νy).sub ((hi_mul νy ν).const_mul 2)
  rw [h1, integral_add hsub_y (hi_mul ν ν),
    integral_sub (hi_mul νy νy) ((hi_mul νy ν).const_mul 2), integral_const_mul,
    integral_gMoll_mul_gMoll νy νy ht ht, integral_gMoll_mul_gMoll νy ν ht ht,
    integral_gMoll_mul_gMoll ν ν ht ht]
  rw [← mul_assoc, mul_comm 2 ((2 * Real.pi) ^ (-(3 : ℝ))), mul_assoc, ← mul_sub, ← mul_add]
  congr 1
  have hcomb : ∀ (α β : Measure (E 3)) [IsFiniteMeasure α] [IsFiniteMeasure β],
      Integrable (fun ξ : E 3 ↦ charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
        (Real.exp (-((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2) : ℝ)) volume := by
    intro α β _ _
    refine ((integrable_gaussian_E3 (a := t ^ 2) (by positivity)).const_mul (α.real univ * β.real univ)).mono'
      (((measurable_charFun.mul (Complex.continuous_conj.measurable.comp measurable_charFun)).mul
        (Complex.continuous_ofReal.measurable.comp (by fun_prop : Continuous fun ξ : E 3 ↦
          Real.exp (-((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2)).measurable)).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, show -((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2 = -(t ^ 2) * ‖ξ‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (norm_charFun_le ξ) (norm_charFun_le ξ) (norm_nonneg _) measureReal_nonneg)
      (Real.exp_pos _).le
  have hre_pull : ∀ (α β : Measure (E 3)) [IsFiniteMeasure α] [IsFiniteMeasure β],
      (∫ ξ : E 3, charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
        (Real.exp (-((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2) : ℝ) ∂volume).re =
      ∫ ξ : E 3, (charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
        (Real.exp (-((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2) : ℝ)).re ∂volume :=
    fun α β _ _ ↦ (Complex.reCLM.integral_comp_comm (hcomb α β)).symm
  rw [hre_pull νy νy, hre_pull νy ν, hre_pull ν ν, ← integral_const_mul]
  have hre_int : ∀ (α β : Measure (E 3)) [IsFiniteMeasure α] [IsFiniteMeasure β],
      Integrable (fun ξ : E 3 ↦ (charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
        (Real.exp (-((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2) : ℝ)).re) volume :=
    fun α β _ _ ↦ Complex.reCLM.integrable_comp (hcomb α β)
  have hsub_re : Integrable (fun ξ : E 3 ↦
      (charFun νy ξ * (starRingEnd ℂ) (charFun νy ξ) * (Real.exp (-((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2) : ℝ)).re -
      2 * (charFun νy ξ * (starRingEnd ℂ) (charFun ν ξ) * (Real.exp (-((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2) : ℝ)).re) volume :=
    (hre_int νy νy).sub ((hre_int νy ν).const_mul 2)
  rw [← integral_sub (hre_int νy νy) ((hre_int νy ν).const_mul 2),
    ← integral_add hsub_re (hre_int ν ν)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hcf_sq : (charFun νy ξ * (starRingEnd ℂ) (charFun νy ξ)).re = ‖charFun ν ξ‖ ^ 2 := by
    rw [hcf_y ξ, Complex.mul_conj', norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hcf_cross : (charFun νy ξ * (starRingEnd ℂ) (charFun ν ξ)).re =
      Real.cos (inner ℝ y ξ) * ‖charFun ν ξ‖ ^ 2 := by
    rw [hcf_y ξ, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      show -((inner ℝ y ξ : ℝ) : ℂ) * Complex.I = ((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re]
    ring
  have hcf_nu : (charFun ν ξ * (starRingEnd ℂ) (charFun ν ξ)).re = ‖charFun ν ξ‖ ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre_mul_r : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r ↦ by
    simp [Complex.mul_re]
  rw [hre_mul_r, hre_mul_r, hre_mul_r, hcf_sq, hcf_cross, hcf_nu,
    show -((t ^ 2 + t ^ 2) * ‖ξ‖ ^ 2) / 2 = -(t ^ 2 * ‖ξ‖ ^ 2) by ring,
    norm_cexp_neg_I_sub_one_sq]
  ring

end SingletonRect.MatchHelpers
