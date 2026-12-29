-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep7_FlagTrunc
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Proposition 2.1 Step 7b: Elementary Gaussian `L²` Plancherel, 3D Density `g_M`, and Truncation Bound

Proves completely from `KPlane.J_eq_fourier` and `integral_gaussian` (zero `SchwartzMap` /
`TemperedDistribution` overhead):
1. `gaussian_integral_E3` & `gaussian_conv_E3`: exact 3D Gaussian integral and convolution identity.
2. `plancherel_upper_of_L1_L2`: for any `f ∈ L¹(E 3) ∩ L²(E 3)`,
   `(2π)⁻³ ∫⁻ ξ, ofReal (‖fHat3 f ξ‖²) ≤ ofReal (∫ x, (f x)²)`.
3. `exists_L2_density_and_trunc_fourier`: for any compactly supported finite measure `ν` on `E 3`
   with `charFun ν ∈ L²(E 3)` and any `M_tr > 0`, constructs a measurable nonnegative density `g`
   with `charFun (g dx) = charFun ν`, `∫ g² = (2π)⁻³ ∫ ‖charFun ν‖²`, and shows its truncation
   `h = min(g, M_tr)` satisfies:
   - lost mass `∫ (g - h) ≤ (1 / M_tr) * (2π)⁻³ ∫ ‖charFun ν‖²`,
   - truncation Plancherel bound for all `t > 0`:
     `∫⁻_{‖ξ‖ ≥ 1/t} ‖charFun (h dx) ξ‖² dξ ≤ 2 ∫ min(4, 9 π² t² ‖ξ‖²) ‖charFun ν ξ‖² dξ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SingletonRect.MatchHelpers

open KPlane

/-- Exact 3D Gaussian integral on `E 3`: `∫ x : E 3, exp (-a * ‖x‖^2) = (π / a)^(3/2)` for `a > 0`. -/
lemma gaussian_integral_E3 {a : ℝ} (ha : 0 < a) :
    ∫ x : E 3, Real.exp (-a * ‖x‖ ^ 2) ∂volume = (Real.pi / a) ^ ((3 : ℝ) / 2) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 3)
  let g3 : (Fin 3 → ℝ) → ℝ := fun v ↦ ∏ j : Fin 3, Real.exp (-a * (v j) ^ 2)
  have hEq : ∀ x : E 3, Real.exp (-a * ‖x‖ ^ 2) = g3 x.ofLp := by
    intro x; dsimp [g3]
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs]
  simp_rw [hEq]
  rw [hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding g3]
  have hfact := MeasureTheory.integral_fintype_prod_eq_prod (ι := Fin 3)
    (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ)) (f := fun _ u ↦ Real.exp (-a * u ^ 2))
  change ∫ v : Fin 3 → ℝ, ∏ j : Fin 3, Real.exp (-a * (v j) ^ 2) ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) = _
  rw [hfact]
  simp_rw [integral_gaussian a]
  rw [Fin.prod_univ_three]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
  congr 1; norm_num

/-- Integrability of `x ↦ exp(-a * ‖x‖^2)` on `E 3` for `a > 0`. -/
lemma integrable_gaussian_E3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E 3 ↦ Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have ha' : 0 < ((a : ℝ) : ℂ).re := by simpa using ha
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 3) ha' 0 0).norm.congr
    (ae_of_all _ fun x ↦ ?_)
  have e : -((a : ℂ) * (‖x‖ : ℂ) ^ 2) + 0 * ((inner ℝ (0 : E 3) x : ℝ) : ℂ) =
      ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  show ‖Complex.exp (-((a : ℂ)) * (‖x‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 3) x : ℝ) : ℂ))‖ = _
  rw [neg_mul, e, Complex.norm_exp, Complex.ofReal_re]

/-- Exact 3D Gaussian convolution identity:
`∫ x : E 3, exp(-‖x - w₁‖² / (2t²)) * exp(-‖x - w₂‖² / (2s²)) = (2π t² s² / (t² + s²))^(3/2) * exp(-‖w₁ - w₂‖² / (2(t² + s²)))`. -/
lemma gaussian_conv_E3 {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (w₁ w₂ : E 3) :
    ∫ x : E 3, Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) *
        Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2)) ∂volume =
      (2 * Real.pi * t ^ 2 * s ^ 2 / (t ^ 2 + s ^ 2)) ^ ((3 : ℝ) / 2) *
        Real.exp (-‖w₁ - w₂‖ ^ 2 / (2 * (t ^ 2 + s ^ 2))) := by
  set D : ℝ := t ^ 2 + s ^ 2
  have hD : 0 < D := by positivity
  set a : ℝ := D / (2 * t ^ 2 * s ^ 2)
  have ha : 0 < a := by positivity
  set c : E 3 := (s ^ 2 / D) • w₁ + (t ^ 2 / D) • w₂
  have hsq : ∀ x : E 3,
      -‖x - w₁‖ ^ 2 / (2 * t ^ 2) + -‖x - w₂‖ ^ 2 / (2 * s ^ 2) =
        -a * ‖x - c‖ ^ 2 + -‖w₁ - w₂‖ ^ 2 / (2 * D) := by
    intro x
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, Fin.sum_univ_three]
    have ht2 : t ^ 2 ≠ 0 := by positivity
    have hs2 : s ^ 2 ≠ 0 := by positivity
    dsimp [a, c, D]
    field_simp [ht2, hs2, hD.ne']
    ring
  have hrew : ∀ x : E 3,
      Real.exp (-‖x - w₁‖ ^ 2 / (2 * t ^ 2)) * Real.exp (-‖x - w₂‖ ^ 2 / (2 * s ^ 2)) =
        Real.exp (-‖w₁ - w₂‖ ^ 2 / (2 * D)) * Real.exp (-a * ‖x - c‖ ^ 2) := by
    intro x; rw [← Real.exp_add, hsq x, Real.exp_add, mul_comm]
  simp_rw [hrew]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : E 3 ↦ Real.exp (-a * ‖x‖ ^ 2)) c,
    gaussian_integral_E3 ha, mul_comm]
  congr 1; congr 1
  dsimp [a, D]; field_simp [ht.ne', hs.ne', hD.ne']

/-- Fourier integral of a real function `f : E 3 → ℝ` matching the `charFun` phase `exp(i ⟨x, ξ⟩)`. -/
def fHat3 (f : E 3 → ℝ) (ξ : E 3) : ℂ :=
  ∫ x : E 3, (f x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) ∂volume

/-- For a nonnegative integrable `g : E 3 → ℝ`, `charFun (volume.withDensity (ofReal ∘ g)) = fHat3 g`. -/
lemma charFun_withDensity_eq_fHat3 {g : E 3 → ℝ} (hgm : Measurable g) (hgnn : ∀ x, 0 ≤ g x)
    (ξ : E 3) :
    charFun (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) ξ = fHat3 g ξ := by
  have hm' : Measurable (fun x : E 3 ↦ ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hgm
  rw [charFun_apply, fHat3, integral_withDensity_eq_integral_toReal_smul hm'
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hgnn x), Complex.real_smul]

/-- **Plancherel upper bound on `E 3` from `KPlane.J_eq_fourier`:**
For any measurable `f : E 3 → ℝ` in `L¹ ∩ L²`,
`(2π)⁻³ * ∫⁻ ξ, ofReal (‖fHat3 f ξ‖²) ≤ ofReal (∫ x, (f x)²)`. -/
theorem plancherel_upper_of_L1_L2 {f : E 3 → ℝ} (hfm : Measurable f)
    (hf1 : Integrable f volume) (hf2 : Integrable (fun x : E 3 ↦ (f x) ^ 2) volume) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
        ∫⁻ ξ : E 3, ENNReal.ofReal (‖fHat3 f ξ‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (∫ x : E 3, (f x) ^ 2 ∂volume) := by
  let fp : E 3 → ℝ := fun x ↦ max (f x) 0
  let fm : E 3 → ℝ := fun x ↦ max (-f x) 0
  have hfp_m : Measurable fp := hfm.max measurable_const
  have hfm_m : Measurable fm := hfm.neg.max measurable_const
  have hfp_nn : ∀ x, 0 ≤ fp x := fun x ↦ le_max_right _ _
  have hfm_nn : ∀ x, 0 ≤ fm x := fun x ↦ le_max_right _ _
  have hf_eq : ∀ x, f x = fp x - fm x := fun x ↦ by
    dsimp [fp, fm]; rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hfp_le : ∀ x, fp x ≤ |f x| := fun x ↦ max_le (le_abs_self _) (abs_nonneg _)
  have hfm_le : ∀ x, fm x ≤ |f x| := fun x ↦ max_le (neg_le_abs _) (abs_nonneg _)
  have hfp_int : Integrable fp volume :=
    hf1.norm.mono' hfp_m.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hfp_nn x)]; exact hfp_le x)
  have hfm_int : Integrable fm volume :=
    hf1.norm.mono' hfm_m.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hfm_nn x)]; exact hfm_le x)
  let αp : Measure (E 3) := volume.withDensity (fun x ↦ ENNReal.ofReal (fp x))
  let αm : Measure (E 3) := volume.withDensity (fun x ↦ ENNReal.ofReal (fm x))
  haveI : IsFiniteMeasure αp := ⟨by
    dsimp [αp]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (ofReal_integral_eq_lintegral_ofReal hfp_int (ae_of_all _ hfp_nn)).ge ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure αm := ⟨by
    dsimp [αm]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (ofReal_integral_eq_lintegral_ofReal hfm_int (ae_of_all _ hfm_nn)).ge ENNReal.ofReal_lt_top⟩
  have hcf_eq : ∀ ξ : E 3, fHat3 f ξ = charFun αp ξ - charFun αm ξ := by
    intro ξ
    rw [charFun_withDensity_eq_fHat3 hfp_m hfp_nn ξ, charFun_withDensity_eq_fHat3 hfm_m hfm_nn ξ,
      fHat3, fHat3, fHat3]
    have hi_p : Integrable (fun x : E 3 ↦ (fp x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)) volume := by
      refine hfp_int.mono' ((Complex.continuous_ofReal.measurable.comp hfp_m).mul
        (by fun_prop : Continuous fun x : E 3 ↦ Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)).measurable).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfp_nn x),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hi_m : Integrable (fun x : E 3 ↦ (fm x : ℂ) * Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)) volume := by
      refine hfm_int.mono' ((Complex.continuous_ofReal.measurable.comp hfm_m).mul
        (by fun_prop : Continuous fun x : E 3 ↦ Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)).measurable).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfm_nn x),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← integral_sub hi_p hi_m]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hf_eq x, Complex.ofReal_sub, sub_mul]
  -- For any `t > 0`, show `(2π)⁻³ ∫ ‖fHat3 f ξ‖² exp(-t²‖ξ‖²/2) dξ ≤ ∫ (f x)² dx`.
  have hstep_t : ∀ t : ℝ, 0 < t →
      (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ ξ : E 3, ‖fHat3 f ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) ∂volume ≤
        ∫ x : E 3, (f x) ^ 2 ∂volume := by
    intro t ht
    have hg_int : ∀ (α β : Measure (E 3)) [IsFiniteMeasure α] [IsFiniteMeasure β],
        Integrable (fun ξ : E 3 ↦ charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
          (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)) volume := by
      intro α β _ _
      refine ((integrable_gaussian_E3 (a := t ^ 2 / 2) (by positivity)).const_mul
        (α.real univ * β.real univ)).mono'
        (((measurable_charFun.mul (Complex.continuous_conj.measurable.comp measurable_charFun)).mul
          (Complex.continuous_ofReal.measurable.comp (by fun_prop : Continuous fun ξ : E 3 ↦
            Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)).measurable)).aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, show -(t ^ 2 * ‖ξ‖ ^ 2) / 2 = -(t ^ 2 / 2) * ‖ξ‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (norm_charFun_le ξ) (norm_charFun_le ξ) (norm_nonneg _) measureReal_nonneg)
        (Real.exp_pos _).le
    have hJpp := KPlane.J_eq_fourier αp αp ht
    have hJpm := KPlane.J_eq_fourier αp αm ht
    have hJmp := KPlane.J_eq_fourier αm αp ht
    have hJmm := KPlane.J_eq_fourier αm αm ht
    have hcomb_C : ((KPlane.J t αp αp - KPlane.J t αp αm - KPlane.J t αm αp + KPlane.J t αm αm : ℝ) : ℂ) =
        ((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) *
          ((∫ ξ : E 3, ‖fHat3 f ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) ∂volume : ℝ) : ℂ) := by
      push_cast
      rw [hJpp, hJpm, hJmp, hJmm]
      have h12 : Integrable (fun ξ : E 3 ↦
          charFun αp ξ * (starRingEnd ℂ) (charFun αp ξ) * (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) -
          charFun αp ξ * (starRingEnd ℂ) (charFun αm ξ) * (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)) volume :=
        (hg_int αp αp).sub (hg_int αp αm)
      have h123 : Integrable (fun ξ : E 3 ↦
          charFun αp ξ * (starRingEnd ℂ) (charFun αp ξ) * (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) -
          charFun αp ξ * (starRingEnd ℂ) (charFun αm ξ) * (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) -
          charFun αm ξ * (starRingEnd ℂ) (charFun αp ξ) * (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)) volume :=
        h12.sub (hg_int αm αp)
      rw [← mul_sub, ← mul_sub, ← mul_add, ← integral_sub (hg_int αp αp) (hg_int αp αm),
        ← integral_sub h12 (hg_int αm αp), ← integral_add h123 (hg_int αm αm), ← integral_complex_ofReal]
      congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [hcf_eq ξ, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
      simp only [map_sub]
      ring
    have hcomb : KPlane.J t αp αp - KPlane.J t αp αm - KPlane.J t αm αp + KPlane.J t αm αm =
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
          ∫ ξ : E 3, ‖fHat3 f ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) ∂volume :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hcomb_C)
    -- Rewrite LHS as `t⁻³ * ∫ x, ∫ y, exp(-‖x - y‖² / (2t²)) * f x * f y`.
    have hgE_wd : ∀ (g₁ g₂ : E 3 → ℝ), Measurable g₁ → Measurable g₂ →
        (∀ x, 0 ≤ g₁ x) → (∀ x, 0 ≤ g₂ x) → Integrable g₁ volume → Integrable g₂ volume →
        gE t (volume.withDensity (fun x ↦ ENNReal.ofReal (g₁ x)))
             (volume.withDensity (fun x ↦ ENNReal.ofReal (g₂ x))) =
          ∫ x : E 3, ∫ y : E 3, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) * (g₁ x * g₂ y) ∂volume ∂volume := by
      intro g₁ g₂ hg₁m hg₂m hg₁0 hg₂0 hg₁i hg₂i
      unfold gE
      have hm1 : Measurable (fun x : E 3 ↦ ENNReal.ofReal (g₁ x)) := ENNReal.measurable_ofReal.comp hg₁m
      have hm2 : Measurable (fun x : E 3 ↦ ENNReal.ofReal (g₂ x)) := ENNReal.measurable_ofReal.comp hg₂m
      rw [integral_withDensity_eq_integral_toReal_smul hm1 (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hg₁0 x), smul_eq_mul,
        integral_withDensity_eq_integral_toReal_smul hm2 (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hg₂0 y), smul_eq_mul]; ring
    have hpair_int : ∀ (g₁ g₂ : E 3 → ℝ), Measurable g₁ → Measurable g₂ →
        Integrable g₁ volume → Integrable g₂ volume →
        Integrable (fun p : E 3 × E 3 ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) * (g₁ p.1 * g₂ p.2))
          (volume.prod volume) := by
      intro g₁ g₂ hg₁m hg₂m hg₁i hg₂i
      refine (hg₁i.norm.mul_prod hg₂i.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · exact ((by fun_prop : Continuous fun p : E 3 × E 3 ↦
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))).measurable.mul
          ((hg₁m.comp measurable_fst).mul (hg₂m.comp measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
        exact mul_le_of_le_one_left (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hLHS_eq : KPlane.J t αp αp - KPlane.J t αp αm - KPlane.J t αm αp + KPlane.J t αm αm =
        t ^ (-(3 : ℝ)) * ∫ x : E 3, ∫ y : E 3,
          Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) * (f x * f y) ∂volume ∂volume := by
      unfold KPlane.J
      rw [← mul_sub, ← mul_sub, ← mul_add,
        hgE_wd fp fp hfp_m hfp_m hfp_nn hfp_nn hfp_int hfp_int,
        hgE_wd fp fm hfp_m hfm_m hfp_nn hfm_nn hfp_int hfm_int,
        hgE_wd fm fp hfm_m hfp_m hfm_nn hfp_nn hfm_int hfp_int,
        hgE_wd fm fm hfm_m hfm_m hfm_nn hfm_nn hfm_int hfm_int]
      congr 1
      have hp12 : Integrable (fun p : E 3 × E 3 ↦
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) * (fp p.1 * fp p.2) -
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) * (fp p.1 * fm p.2)) (volume.prod volume) :=
        (hpair_int fp fp hfp_m hfp_m hfp_int hfp_int).sub (hpair_int fp fm hfp_m hfm_m hfp_int hfm_int)
      have hp123 : Integrable (fun p : E 3 × E 3 ↦
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) * (fp p.1 * fp p.2) -
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) * (fp p.1 * fm p.2) -
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) * (fm p.1 * fp p.2)) (volume.prod volume) :=
        hp12.sub (hpair_int fm fp hfm_m hfp_m hfm_int hfp_int)
      rw [← integral_prod _ (hpair_int fp fp hfp_m hfp_m hfp_int hfp_int),
        ← integral_prod _ (hpair_int fp fm hfp_m hfm_m hfp_int hfm_int),
        ← integral_prod _ (hpair_int fm fp hfm_m hfp_m hfm_int hfp_int),
        ← integral_prod _ (hpair_int fm fm hfm_m hfm_m hfm_int hfm_int),
        ← integral_sub (hpair_int fp fp hfp_m hfp_m hfp_int hfp_int) (hpair_int fp fm hfp_m hfm_m hfp_int hfm_int),
        ← integral_sub hp12 (hpair_int fm fp hfm_m hfp_m hfm_int hfp_int),
        ← integral_add hp123 (hpair_int fm fm hfm_m hfm_m hfm_int hfm_int),
        ← integral_prod _ (hpair_int f f hfm hfm hf1 hf1)]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [hf_eq p.1, hf_eq p.2]; ring
    -- Bound the double integral by `(2π t²)^(3/2) * ∫ (f x)²` via `y = x + z` and `f x * f (x + z) ≤ ((f x)² + (f (x+z))²)/2`!
    have hshift : ∫ x : E 3, ∫ y : E 3, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) * (f x * f y) ∂volume ∂volume =
        ∫ z : E 3, Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) * (∫ x : E 3, f x * f (x + z) ∂volume) ∂volume := by
      have h1 : ∀ x : E 3,
          ∫ y : E 3, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) * (f x * f y) ∂volume =
          ∫ z : E 3, Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) * (f x * f (x + z)) ∂volume := by
        intro x
        rw [← integral_add_left_eq_self (fun y : E 3 ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) * (f x * f y)) x]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [show x - (x + z) = -z by abel, norm_neg]
      simp_rw [h1]
      have hprod_int : Integrable (Function.uncurry fun x z : E 3 ↦
          Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) * (f x * f (x + z))) (volume.prod volume) := by
        -- Bound by `exp(-‖z‖²/(2t²)) * ((f x)² + (f (x+z))²)/2` which is integrable!
        have hm_f : Measurable fun p : E 3 × E 3 ↦ Real.exp (-‖p.2‖ ^ 2 / (2 * t ^ 2)) * (f p.1 * f (p.1 + p.2)) :=
          (by fun_prop : Continuous fun p : E 3 × E 3 ↦ Real.exp (-‖p.2‖ ^ 2 / (2 * t ^ 2))).measurable.mul
            ((hfm.comp measurable_fst).mul (hfm.comp (measurable_fst.add measurable_snd)))
        have hgt_int : Integrable (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) volume :=
          (integrable_gaussian_E3 (a := 1 / (2 * t ^ 2)) (by positivity)).congr
            (ae_of_all _ fun z ↦ by congr 1; ring)
        have hi1 : Integrable (fun p : E 3 × E 3 ↦ (f p.1) ^ 2 * Real.exp (-‖p.2‖ ^ 2 / (2 * t ^ 2)))
            (volume.prod volume) := hf2.mul_prod hgt_int
        have hi2 : Integrable (fun p : E 3 × E 3 ↦ (f (p.1 + p.2)) ^ 2 * Real.exp (-‖p.2‖ ^ 2 / (2 * t ^ 2)))
            (volume.prod volume) := by
          let eAdd : E 3 × E 3 ≃ᵐ E 3 × E 3 :=
            { toFun := fun p ↦ (p.1 + p.2, p.2)
              invFun := fun p ↦ (p.1 - p.2, p.2)
              left_inv := fun ⟨x, z⟩ ↦ by simp
              right_inv := fun ⟨x, z⟩ ↦ by simp
              measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
              measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
          have hmp : MeasurePreserving eAdd (volume.prod volume) (volume.prod volume) := by
            refine ⟨eAdd.measurable, Measure.ext fun S hS ↦ ?_⟩
            rw [Measure.map_apply eAdd.measurable hS,
              Measure.prod_apply_symm (eAdd.measurable hS), Measure.prod_apply_symm hS]
            refine lintegral_congr fun z ↦ ?_
            have hpre : (fun x : E 3 ↦ (x, z)) ⁻¹' (eAdd ⁻¹' S) =
                (fun x : E 3 ↦ x + z) ⁻¹' ((fun x : E 3 ↦ (x, z)) ⁻¹' S) := by ext x; rfl
            rw [hpre]
            exact (measurePreserving_add_right volume z).measure_preimage
              (hS.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet
          exact (hmp.integrable_comp_emb eAdd.measurableEmbedding).mpr hi1
        refine ((hi1.add hi2).div_const 2).mono' hm_f.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
        dsimp only [Function.uncurry, Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
        have hab : |f p.1| * |f (p.1 + p.2)| ≤ ((f p.1) ^ 2 + (f (p.1 + p.2)) ^ 2) / 2 := by
          have := sq_nonneg (|f p.1| - |f (p.1 + p.2)|)
          rw [sub_sq, sq_abs, sq_abs] at this; linarith
        calc Real.exp (-‖p.2‖ ^ 2 / (2 * t ^ 2)) * (|f p.1| * |f (p.1 + p.2)|)
            ≤ Real.exp (-‖p.2‖ ^ 2 / (2 * t ^ 2)) * (((f p.1) ^ 2 + (f (p.1 + p.2)) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le
          _ = ((f p.1) ^ 2 * Real.exp (-‖p.2‖ ^ 2 / (2 * t ^ 2)) +
                (f (p.1 + p.2)) ^ 2 * Real.exp (-‖p.2‖ ^ 2 / (2 * t ^ 2))) / 2 := by ring
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      exact integral_const_mul _ _
    have hinner_le : ∀ z : E 3, ∫ x : E 3, f x * f (x + z) ∂volume ≤ ∫ x : E 3, (f x) ^ 2 ∂volume := by
      intro z
      have hf2z : Integrable (fun x : E 3 ↦ (f (x + z)) ^ 2) volume :=
        hf2.comp_add_right z
      have hprod_x : Integrable (fun x : E 3 ↦ f x * f (x + z)) volume := by
        refine ((hf2.add hf2z).div_const 2).mono'
          (hfm.mul (hfm.comp (measurable_id.add_const z))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul]
        have := sq_nonneg (|f x| - |f (x + z)|)
        rw [sub_sq, sq_abs, sq_abs] at this; nlinarith
      calc ∫ x : E 3, f x * f (x + z) ∂volume
          ≤ ∫ x : E 3, ((f x) ^ 2 + (f (x + z)) ^ 2) / 2 ∂volume := by
            refine integral_mono hprod_x ((hf2.add hf2z).div_const 2) fun x ↦ ?_
            nlinarith [sq_nonneg (f x - f (x + z))]
        _ = ((∫ x : E 3, (f x) ^ 2 ∂volume) + ∫ x : E 3, (f (x + z)) ^ 2 ∂volume) / 2 := by
            rw [integral_div, integral_add hf2 hf2z]
        _ = ∫ x : E 3, (f x) ^ 2 ∂volume := by
            rw [integral_add_right_eq_self (fun x : E 3 ↦ (f x) ^ 2) z]; ring
    have hgauss_t : ∫ z : E 3, Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) ∂volume =
        (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) := by
      have hEq : (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) =
          fun z : E 3 ↦ Real.exp (-(1 / (2 * t ^ 2)) * ‖z‖ ^ 2) := by ext z; congr 1; ring
      rw [hEq, gaussian_integral_E3 (by positivity)]
      congr 1; field_simp [ht.ne']
    have hgauss_int : Integrable (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) volume :=
      (integrable_gaussian_E3 (a := 1 / (2 * t ^ 2)) (by positivity)).congr
        (ae_of_all _ fun z ↦ by congr 1; ring)
    have hLHS_le : KPlane.J t αp αp - KPlane.J t αp αm - KPlane.J t αm αp + KPlane.J t αm αm ≤
        (2 * Real.pi) ^ ((3 : ℝ) / 2) * ∫ x : E 3, (f x) ^ 2 ∂volume := by
      rw [hLHS_eq, hshift]
      have hbound_z : ∫ z : E 3, Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) * (∫ x : E 3, f x * f (x + z) ∂volume) ∂volume ≤
          (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) * ∫ x : E 3, (f x) ^ 2 ∂volume := by
        rw [← hgauss_t, ← integral_mul_const]
        refine integral_mono ?_ (hgauss_int.mul_const _) fun z ↦
          mul_le_mul_of_nonneg_left (hinner_le z) (Real.exp_pos _).le
        -- Integrability of `z ↦ exp(-‖z‖²/(2t²)) * ∫ f(x) f(x+z) dx`:
        have hdom : ∀ z : E 3, |∫ x : E 3, f x * f (x + z) ∂volume| ≤ ∫ x : E 3, (f x) ^ 2 ∂volume := by
          intro z
          have hf2z : Integrable (fun x : E 3 ↦ (f (x + z)) ^ 2) volume := hf2.comp_add_right z
          calc |∫ x : E 3, f x * f (x + z) ∂volume|
              ≤ ∫ x : E 3, |f x * f (x + z)| ∂volume := abs_integral_le_integral_abs
            _ ≤ ∫ x : E 3, ((f x) ^ 2 + (f (x + z)) ^ 2) / 2 ∂volume := by
                refine integral_mono ?_ ((hf2.add hf2z).div_const 2) fun x ↦ ?_
                · refine ((hf2.add hf2z).div_const 2).mono'
                    (hfm.mul (hfm.comp (measurable_id.add_const z))).abs.aestronglyMeasurable
                    (ae_of_all _ fun x ↦ ?_)
                  dsimp only [Pi.add_apply]
                  rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
                  have := sq_nonneg (|f x| - |f (x + z)|)
                  rw [sub_sq, sq_abs, sq_abs] at this; nlinarith
                · rw [abs_mul]; have := sq_nonneg (|f x| - |f (x + z)|)
                  rw [sub_sq, sq_abs, sq_abs] at this; nlinarith
            _ = ∫ x : E 3, (f x) ^ 2 ∂volume := by
                rw [integral_div, integral_add hf2 hf2z, integral_add_right_eq_self (fun x : E 3 ↦ (f x) ^ 2) z]; ring
        refine (hgauss_int.mul_const (∫ x : E 3, (f x) ^ 2 ∂volume)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
        · exact ((by fun_prop : Continuous fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))).measurable.mul
            ((hfm.comp measurable_fst).mul (hfm.comp (measurable_fst.add measurable_snd))).stronglyMeasurable.integral_prod_left.measurable).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hdom z) (Real.exp_pos _).le
      have hscale : t ^ (-(3 : ℝ)) * (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) = (2 * Real.pi) ^ ((3 : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg t), ← Real.rpow_natCast t 2,
          ← Real.rpow_mul ht.le, show (2 : ℕ) * ((3 : ℝ) / 2) = 3 by norm_num,
          ← mul_assoc, mul_comm (t ^ (-(3 : ℝ))), mul_assoc, ← Real.rpow_add ht,
          show -(3 : ℝ) + 3 = 0 by ring, Real.rpow_zero, mul_one]
      calc t ^ (-(3 : ℝ)) * ∫ z : E 3, Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) * (∫ x : E 3, f x * f (x + z) ∂volume) ∂volume
          ≤ t ^ (-(3 : ℝ)) * ((2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) * ∫ x : E 3, (f x) ^ 2 ∂volume) :=
            mul_le_mul_of_nonneg_left hbound_z (by positivity)
        _ = (t ^ (-(3 : ℝ)) * (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2)) * ∫ x : E 3, (f x) ^ 2 ∂volume := by ring
        _ = (2 * Real.pi) ^ ((3 : ℝ) / 2) * ∫ x : E 3, (f x) ^ 2 ∂volume := by rw [hscale]
    rw [hcomb] at hLHS_le
    have hmul_pi := mul_le_mul_of_nonneg_left hLHS_le (show 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) by positivity)
    have hpi1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) = (2 * Real.pi) ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hpi2 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ ((3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show -(3 : ℝ) / 2 + 3 / 2 = 0 by ring, Real.rpow_zero]
    rw [← mul_assoc, hpi1, ← mul_assoc, hpi2, one_mul] at hmul_pi
    exact hmul_pi
  -- Take monotone limit as `t_n = (2 : ℝ)⁻¹ ^ n → 0` via `lintegral_iSup`!
  let F : ℕ → E 3 → ℝ≥0∞ := fun n ξ ↦
    ENNReal.ofReal (‖fHat3 f ξ‖ ^ 2 * Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2))
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦ by
    have hm_cf : Measurable (fHat3 f) := by
      have hEq : fHat3 f = fun ξ ↦ charFun αp ξ - charFun αm ξ := funext hcf_eq
      rw [hEq]; exact measurable_charFun.sub measurable_charFun
    exact ENNReal.measurable_ofReal.comp ((hm_cf.norm.pow_const 2).mul
      (by fun_prop : Continuous fun ξ : E 3 ↦ Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2)).measurable)
  have hF_mono : Monotone F := by
    intro m n hmn ξ
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ m :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hmn
    have hsq : ((2 : ℝ)⁻¹ ^ n) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpow 2
    nlinarith [sq_nonneg ‖ξ‖]
  have hF_sup : ∀ ξ : E 3, (⨆ n : ℕ, F n ξ) = ENNReal.ofReal (‖fHat3 f ξ‖ ^ 2) := by
    intro ξ
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))))) ?_
    have htend : Tendsto (fun n : ℕ ↦ F n ξ) atTop (𝓝 (ENNReal.ofReal (‖fHat3 f ξ‖ ^ 2))) := by
      have ht0 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have hexp : Tendsto (fun n : ℕ ↦ ‖fHat3 f ξ‖ ^ 2 * Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2))
          atTop (𝓝 (‖fHat3 f ξ‖ ^ 2 * Real.exp (-(0 ^ 2 * ‖ξ‖ ^ 2) / 2))) := by
        refine tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp ?_)
        exact (((ht0.pow 2).mul_const (‖ξ‖ ^ 2)).neg).div_const 2
      simp only [zero_pow two_ne_zero, zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one] at hexp
      exact (ENNReal.continuous_ofReal.tendsto _).comp hexp
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ le_iSup (fun k ↦ F k ξ) n)
  have hsup_eq : ∫⁻ ξ : E 3, ENNReal.ofReal (‖fHat3 f ξ‖ ^ 2) ∂volume =
      ⨆ n : ℕ, ∫⁻ ξ : E 3, F n ξ ∂volume := by
    rw [← lintegral_iSup hF_meas hF_mono]
    exact lintegral_congr fun ξ ↦ (hF_sup ξ).symm
  rw [hsup_eq, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  have ht_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hint_n : Integrable (fun ξ : E 3 ↦
      ‖fHat3 f ξ‖ ^ 2 * Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2)) volume := by
    have hbd : ∀ ξ : E 3, ‖fHat3 f ξ‖ ^ 2 ≤ (αp.real univ + αm.real univ) ^ 2 := fun ξ ↦ by
      rw [hcf_eq ξ]
      have h1 : ‖charFun αp ξ - charFun αm ξ‖ ≤ αp.real univ + αm.real univ :=
        (norm_sub_le _ _).trans (add_le_add (norm_charFun_le ξ) (norm_charFun_le ξ))
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hm_cf : Measurable (fHat3 f) := by
      have hEq : fHat3 f = fun ξ ↦ charFun αp ξ - charFun αm ξ := funext hcf_eq
      rw [hEq]; exact measurable_charFun.sub measurable_charFun
    refine ((integrable_gaussian_E3 (a := ((2 : ℝ)⁻¹ ^ n) ^ 2 / 2) (by positivity)).const_mul
      ((αp.real univ + αm.real univ) ^ 2)).mono'
      ((hm_cf.norm.pow_const 2).mul
        (by fun_prop : Continuous fun ξ : E 3 ↦ Real.exp (-(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2)).measurable).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity),
      show -(((2 : ℝ)⁻¹ ^ n) ^ 2 * ‖ξ‖ ^ 2) / 2 = -(((2 : ℝ)⁻¹ ^ n) ^ 2 / 2) * ‖ξ‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hbd ξ) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hstep_t ((2 : ℝ)⁻¹ ^ n) ht_pos)

end SingletonRect.MatchHelpers
