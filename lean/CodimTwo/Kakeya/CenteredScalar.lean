-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.Defs
import CodimTwo.Kakeya.TwoAngleSwitch
import CodimTwo.Kakeya.TransverseSourceCombine
import KPlaneVisibility.LADefs

/-!
# Part V Section 15.1–15.3: Centered scalar masses, weak integrated-test bound, and height distribution

Formalizes equations `(kakang:weak)`, `(kakang:positive)`, and `(kakang:height)` of this paper (version 3)
(Part V, `singleton_sections_codimension_two_v3.tex` lines 7831–8243).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace CodimTwo.Kakeya

open KPlane CodimTwo

universe u

private def massFactor (m n : ℝ) : ℝ :=
  n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ)

private def sourceMass {ι : Type u} (ρi : ι → Measure (Z 4 2)) : ℝ :=
  ((Measure.sum ρi) univ).toReal

private def testMass {ι : Type u} [Fintype ι] (b : ℝ)
    (νi : ι → Kernel (Mat 4 2) (E 2)) : ℝ :=
  (∫⁻ A in box 4 2 b, ∑ i, νi i A univ ∂volume).toReal

private lemma sourceMass_nonneg {ι : Type u} (ρi : ι → Measure (Z 4 2)) :
    0 ≤ sourceMass ρi :=
  ENNReal.toReal_nonneg

private lemma testMass_nonneg {ι : Type u} [Fintype ι] (b : ℝ)
    (νi : ι → Kernel (Mat 4 2) (E 2)) :
    0 ≤ testMass b νi :=
  ENNReal.toReal_nonneg

private lemma massFactor_nonneg {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    0 ≤ massFactor m n := by
  unfold massFactor
  positivity

private lemma massFactor_mul_ratio {m n : ℝ} (hm : 0 ≤ m) (hn : 0 < n) :
    massFactor m n * (n / (m + n)) ^ (0.389 : ℝ) = n := by
  have hM : 0 < m + n := by positivity
  unfold massFactor
  rw [Real.div_rpow hn.le hM.le]
  calc
    _ = n ^ (0.611 : ℝ) * n ^ (0.389 : ℝ) := by
      have h : (m + n) ^ (0.389 : ℝ) ≠ 0 := by positivity
      field_simp
    _ = n := by
      rw [← Real.rpow_add hn]
      norm_num

private lemma testMass_le_factor {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    n ≤ massFactor m n := by
  rcases hn.eq_or_lt with hz | hn'
  · subst n
    exact massFactor_nonneg hm le_rfl
  have hM : 0 < m + n := by positivity
  have hr : n / (m + n) ≤ 1 := (div_le_one hM).2 (by linarith)
  calc
    n = massFactor m n * (n / (m + n)) ^ (0.389 : ℝ) :=
      (massFactor_mul_ratio hm hn').symm
    _ ≤ massFactor m n * 1 := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (by positivity) hr (by norm_num))
        (massFactor_nonneg hm hn)
    _ = _ := mul_one _

private lemma small_test_factor {m n t : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (ht : 0 < t) (ht1 : t ≤ 1) (hsmall : n ≤ t ^ 6 * (m + n)) :
    n ≤ massFactor m n * t ^ 2 := by
  rcases hn.eq_or_lt with hz | hn'
  · subst n
    exact mul_nonneg (massFactor_nonneg hm le_rfl) (sq_nonneg _)
  have hM : 0 < m + n := by positivity
  have hr : n / (m + n) ≤ t ^ 6 := (div_le_iff₀ hM).2 hsmall
  have hpow : (n / (m + n)) ^ (0.389 : ℝ) ≤ t ^ 2 := by
    calc
      _ ≤ (t ^ 6) ^ (0.389 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hr (by norm_num)
      _ = t ^ ((6 : ℝ) * 0.389) := by
        rw [Real.rpow_mul ht.le]
        norm_num
      _ ≤ t ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
      _ = t ^ 2 := Real.rpow_two _
  calc
    n = massFactor m n * (n / (m + n)) ^ (0.389 : ℝ) :=
      (massFactor_mul_ratio hm hn').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (massFactor_nonneg hm hn)

private lemma ratio_exponent {m n t : ℝ} (hm : 0 ≤ m) (hn : 0 < n)
    (ht : 0 < t) (ht1 : t ≤ 1) (hlarge : t ^ 6 * (m + n) < n) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 6 ∧ t ^ σ = n / (m + n) := by
  have hM : 0 < m + n := by positivity
  have h₀ : t ^ (6 : ℝ) < n / (m + n) := by
    have h := (lt_div_iff₀ hM).2 hlarge
    norm_num at h ⊢
    exact h
  have h₁ : n / (m + n) ≤ t ^ (0 : ℝ) := by
    rw [Real.rpow_zero]
    exact (div_le_one hM).2 (by linarith)
  have hc : Continuous (fun a : ℝ => t ^ a) := by
    simp_rw [Real.rpow_def_of_pos ht]
    fun_prop
  obtain ⟨σ, hσ, heq⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 6 by norm_num) hc.continuousOn
      (show n / (m + n) ∈ Icc (t ^ (6 : ℝ)) (t ^ (0 : ℝ)) from ⟨h₀.le, h₁⟩)
  refine ⟨σ, hσ.1, ?_, heq⟩
  exact lt_of_le_of_ne hσ.2 (by
    intro h
    subst σ
    exact h₀.ne heq)

private lemma angular_power_identity {m n t σ C s ε : ℝ}
    (hm : 0 ≤ m) (hn : 0 < n) (ht : 0 < t)
    (hσ : t ^ σ = n / (m + n)) :
    (C * massFactor m n * t ^ (-(3.5 - s) / 2 - ε)) ^ 2 =
      C ^ 2 * (n * (m + n)) * t ^ (-(3.5 - s) + 0.222 * σ - 2 * ε) := by
  have hM : 0 < m + n := by positivity
  have hw : massFactor m n ^ 2 = n * (m + n) * t ^ (σ * 0.222) := by
    rw [Real.rpow_mul ht.le, hσ, Real.div_rpow hn.le hM.le,
      ← mul_div_assoc, eq_div_iff (by positivity : (m + n) ^ (0.222 : ℝ) ≠ 0)]
    unfold massFactor
    calc
      _ = (n ^ (0.611 : ℝ) * n ^ (0.611 : ℝ)) *
          ((m + n) ^ (0.389 : ℝ) * (m + n) ^ (0.389 : ℝ) *
            (m + n) ^ (0.222 : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hn, ← Real.rpow_add hM, ← Real.rpow_add hM,
          show (0.611 : ℝ) + 0.611 = 1 + 0.222 by norm_num,
          show (0.389 : ℝ) + 0.389 + 0.222 = 1 by norm_num,
          Real.rpow_add hn, Real.rpow_one, Real.rpow_one]
        ring
  rw [mul_pow, mul_pow, hw]
  have hp : (t ^ (-(3.5 - s) / 2 - ε)) ^ 2 =
      t ^ ((-(3.5 - s) / 2 - ε) + (-(3.5 - s) / 2 - ε)) := by
    rw [Real.rpow_add ht, sq]
  rw [hp]
  calc
    _ = C ^ 2 * (n * (m + n)) *
        (t ^ (σ * 0.222) *
          t ^ ((-(3.5 - s) / 2 - ε) + (-(3.5 - s) / 2 - ε))) := by ring
    _ = _ := by
      rw [← Real.rpow_add ht]
      congr 2 <;> ring

private lemma box_volume_finite (b : ℝ) :
    (volume : Measure (Mat 4 2)) (box 4 2 b) < ∞ := by
  change (volume : Measure (Fin 2 → Fin 4 → ℝ)) {A | ∀ i j, |A i j| ≤ b} < ∞
  have hsub : {A : Fin 2 → Fin 4 → ℝ | ∀ i j, |A i j| ≤ b} ⊆
      Icc (fun _ _ => -b) (fun _ _ => b) := by
    intro A hA
    exact ⟨fun i j => (abs_le.mp (hA i j)).1,
      fun i j => (abs_le.mp (hA i j)).2⟩
  exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top

private lemma test_integral_finite {ι : Type u} [Fintype ι] {b M : ℝ}
    (νi : ι → Kernel (Mat 4 2) (E 2))
    (hν : ∀ A, (∑ i, νi i A univ) ≤ ENNReal.ofReal M) :
    (∫⁻ A in box 4 2 b, ∑ i, νi i A univ ∂volume) ≠ ∞ := by
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _A in box 4 2 b, ENNReal.ofReal M ∂volume :=
      lintegral_mono hν
    _ < ∞ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (box_volume_finite b)

private lemma bounded_source_mass {R s C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Z 4 2),
      μ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
      HasBallBound μ s C → μ univ ≤ ENNReal.ofReal K := by
  classical
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : Z 4 2) R).elim_finite_subcover
    (fun x : Z 4 2 => Metric.ball x 1)
    (fun _ => Metric.isOpen_ball)
    (by
      intro x _
      exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨(S.card : ℝ) * C + 1, by positivity, ?_⟩
  intro μ hsupp hμ
  have hball (x : Z 4 2) : μ (Metric.ball x 1) ≤ ENNReal.ofReal C := by
    refine (measure_mono Metric.ball_subset_closedBall).trans ?_
    simpa using hμ x 1 (by norm_num) le_rfl
  calc
    μ univ ≤ μ (Metric.closedBall (0 : Z 4 2) R) +
        μ (Metric.closedBall (0 : Z 4 2) R)ᶜ := by
      simpa using measure_union_le (μ := μ) (Metric.closedBall (0 : Z 4 2) R)
        (Metric.closedBall (0 : Z 4 2) R)ᶜ
    _ = μ (Metric.closedBall (0 : Z 4 2) R) := by rw [hsupp, add_zero]
    _ ≤ μ (⋃ x ∈ S, Metric.ball x 1) := measure_mono hS
    _ ≤ ∑ x ∈ S, μ (Metric.ball x 1) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ S, ENNReal.ofReal C :=
      Finset.sum_le_sum fun x _ => hball x
    _ = ENNReal.ofReal ((S.card : ℝ) * C) := by
      simp [nsmul_eq_mul, ENNReal.ofReal_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

private lemma sum_support {ι : Type u} [Fintype ι] {R : ℝ}
    (ρi : ι → Measure (Z 4 2))
    (hsupp : ∀ i, ρi i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) :
    Measure.sum ρi (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 := by
  rw [Measure.sum_apply _ measurableSet_closedBall.compl]
  simp [hsupp]

private lemma measurable_PA_fixed (A : Mat 4 2) : Measurable (PA A) := by
  exact (continuous_snd.sub
    ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
      continuous_fst)).measurable

private lemma projected_mass_le {ι : Type u} [Fintype ι]
    (ρi : ι → Measure (Z 4 2)) [∀ i, IsFiniteMeasure (ρi i)]
    (i : ι) (A : Mat 4 2) :
    ((ρi i).map (PA A)).real univ ≤ sourceMass ρi := by
  unfold sourceMass Measure.real
  rw [Measure.map_apply (measurable_PA_fixed A) MeasurableSet.univ,
    preimage_univ, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  apply ENNReal.toReal_mono
  · exact ENNReal.sum_ne_top.mpr fun j _ => measure_ne_top (ρi j) _
  · exact Finset.single_le_sum (f := fun j => ρi j univ)
      (fun j _ => by positivity) (Finset.mem_univ i)

private def phase (y ξ : E 2) : ℂ :=
  Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)

private def wave (α : Measure (E 2)) (y ξ : E 2) : ℝ :=
  (charFun α ξ * phase y ξ).re

private lemma phase_norm (y ξ : E 2) : ‖phase y ξ‖ = 1 := by
  simp [phase, Complex.norm_exp]

private lemma wave_bound (α : Measure (E 2)) [IsFiniteMeasure α] (y ξ : E 2) :
    |wave α y ξ| ≤ α.real univ := by
  unfold wave
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, phase_norm, mul_one]
  unfold charFun
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [Complex.norm_exp]

private lemma wave_continuous (α : Measure (E 2)) [IsFiniteMeasure α] :
    Continuous (fun p : E 2 × E 2 => wave α p.1 p.2) := by
  have hc : Continuous (charFun α) := by
    first
    | exact continuous_charFun
    | exact continuous_charFun α
    | fun_prop
  unfold wave phase
  fun_prop

private lemma cutoff_nonneg' (ξ : E 2) : 0 ≤ cutoff ξ :=
  Real.smoothTransition.nonneg _

private lemma cutoff_le_one' (ξ : E 2) : cutoff ξ ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma cutoff_one' {ξ : E 2} (h : ‖ξ‖ ≤ 1) : cutoff ξ = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg ξ]

private lemma cutoff_zero' {ξ : E 2} (h : 2 ≤ ‖ξ‖ ^ 2) : cutoff ξ = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

private lemma cutoff_continuous' (t : ℝ) :
    Continuous (fun ξ : E 2 => cutoff (t • ξ)) := by
  unfold cutoff
  exact Real.smoothTransition.continuous.comp (by fun_prop)

private lemma cutoff_integrable' {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E 2 => cutoff (t • ξ)) := by
  apply (cutoff_continuous' t).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E 2) (2 / t))
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  have hx : 2 < t * ‖ξ‖ := by
    simpa [mul_comm] using (div_lt_iff₀ ht).mp h
  apply hξ
  apply cutoff_zero'
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith

private lemma weighted_wave_integrable {w : E 2 → ℝ} (hw : Integrable w)
    (α : Measure (E 2)) [IsFiniteMeasure α] (y : E 2) :
    Integrable (fun ξ => w ξ * wave α y ξ) := by
  have hc : Continuous (fun ξ => wave α y ξ) :=
    (wave_continuous α).comp (continuous_const.prodMk continuous_id)
  refine (hw.norm.mul_const (α.real univ)).mono'
    (hw.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with ξ
  rw [norm_mul, Real.norm_eq_abs (wave _ _ _)]
  exact mul_le_mul_of_nonneg_left (wave_bound α y ξ) (norm_nonneg _)

private lemma annular_eq_difference {t : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] (A : Mat 4 2) (y : E 2) :
    annularField t ρ A y =
      lowPass t (ρ.map (PA A)) y - lowPass (2 * t) (ρ.map (PA A)) y := by
  let α := ρ.map (PA A)
  have h₁ := weighted_wave_integrable (cutoff_integrable' ht) α y
  have h₂ := weighted_wave_integrable
    (cutoff_integrable' (show 0 < 2 * t by positivity)) α y
  have he : (fun ξ : E 2 => psiDyadic (t • ξ) * wave α y ξ) =
      (fun ξ => cutoff (t • ξ) * wave α y ξ -
        cutoff ((2 * t) • ξ) * wave α y ξ) := by
    funext ξ
    rw [psiDyadic, smul_smul, sub_mul]
  change (2 * Real.pi) ^ (-(2 : ℝ)) *
      (∫ ξ : E 2, psiDyadic (t • ξ) * wave α y ξ) = _
  rw [he, integral_sub h₁ h₂, mul_sub]
  simp only [lowPass, α, wave, phase, Nat.cast_ofNat]

private lemma lowPass_uniform :
    ∃ D : ℝ, 0 < D ∧
      ∀ (α : Measure (E 2)) [IsFiniteMeasure α] (t : ℝ), 0 < t →
        ∀ y : E 2, |lowPass t α y| ≤ D * (t ^ 2)⁻¹ * α.real univ := by
  obtain ⟨D, hD, h⟩ := lowPass_smooth 2 0
  refine ⟨D + 1, by positivity, ?_⟩
  intro α _ t ht y
  have hy := (h α t ht).2 y
  have hy' : |lowPass t α y| ≤ D * (t ^ 2)⁻¹ * α.real univ := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.rpow_neg ht.le,
      Real.rpow_two] using hy
  exact hy'.trans (by
    have hm : 0 ≤ α.real univ := ENNReal.toReal_nonneg
    gcongr
    linarith)

private lemma annular_uniform {D : ℝ}
    (hD : 0 < D)
    (h : ∀ (α : Measure (E 2)) [IsFiniteMeasure α] (t : ℝ), 0 < t →
      ∀ y : E 2, |lowPass t α y| ≤ D * (t ^ 2)⁻¹ * α.real univ)
    {ι : Type u} [Fintype ι] (ρi : ι → Measure (Z 4 2))
    [∀ i, IsFiniteMeasure (ρi i)] {t : ℝ} (ht : 0 < t)
    (i : ι) (A : Mat 4 2) (y : E 2) :
    |annularField t (ρi i) A y| ≤ 2 * D * (t ^ 2)⁻¹ * sourceMass ρi := by
  rw [annular_eq_difference ht]
  let α := (ρi i).map (PA A)
  have hm : 0 ≤ α.real univ := ENNReal.toReal_nonneg
  have hi : ((2 * t) ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ := by
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg t]
  calc
    _ ≤ |lowPass t α y| + |lowPass (2 * t) α y| := abs_sub _ _
    _ ≤ D * (t ^ 2)⁻¹ * α.real univ + D * ((2 * t) ^ 2)⁻¹ * α.real univ :=
      add_le_add (h α t ht y) (h α _ (by positivity) y)
    _ ≤ D * (t ^ 2)⁻¹ * α.real univ + D * (t ^ 2)⁻¹ * α.real univ := by
      gcongr
    _ = 2 * D * (t ^ 2)⁻¹ * α.real univ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (projected_mass_le ρi i A) (by positivity)

private def Covered {ι : Type u} [Fintype ι] (b : ℝ)
    (νi : ι → Kernel (Mat 4 2) (E 2))
    (F : ι → Mat 4 2 → E 2 → ℝ) (B : ℝ) : Prop :=
  ∃ G : ι → Mat 4 2 → ℝ,
    (∀ i, Measurable (G i)) ∧
    (∀ i A y, |F i A y| ≤ G i A) ∧
    (∑ i, ∫⁻ A in box 4 2 b,
      ENNReal.ofReal (G i A) * νi i A univ ∂volume) ≤ ENNReal.ofReal B

private lemma covered_mono {ι : Type u} [Fintype ι] {b B B' : ℝ}
    {νi : ι → Kernel (Mat 4 2) (E 2)}
    {F : ι → Mat 4 2 → E 2 → ℝ}
    (h : Covered b νi F B) (hB : B ≤ B') : Covered b νi F B' := by
  obtain ⟨G, hm, hG, hc⟩ := h
  exact ⟨G, hm, hG, hc.trans (ENNReal.ofReal_le_ofReal hB)⟩

private lemma covered_constant {ι : Type u} [Fintype ι] {b L M : ℝ}
    (νi : ι → Kernel (Mat 4 2) (E 2))
    (hν : ∀ A, (∑ i, νi i A univ) ≤ ENNReal.ofReal M)
    (F : ι → Mat 4 2 → E 2 → ℝ)
    (hL : 0 ≤ L) (hF : ∀ i A y, |F i A y| ≤ L) :
    Covered b νi F (L * testMass b νi) := by
  refine ⟨fun _ _ => L, fun _ => measurable_const, hF, ?_⟩
  have hf := test_integral_finite (b := b) νi hν
  unfold testMass
  rw [ENNReal.ofReal_mul hL, ENNReal.ofReal_toReal hf]
  have he :
      (∫⁻ A in box 4 2 b, ∑ i, νi i A univ ∂volume) =
        ∑ i, ∫⁻ A in box 4 2 b, νi i A univ ∂volume := by
    apply lintegral_finsetSum
    intro i _
    exact Kernel.measurable_coe (νi i) MeasurableSet.univ
  rw [he, Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro i _
  exact lintegral_const_mul _ (Kernel.measurable_coe (νi i) MeasurableSet.univ)

private lemma covered_add {ι : Type u} [Fintype ι] {b B D : ℝ}
    {νi : ι → Kernel (Mat 4 2) (E 2)}
    {F H : ι → Mat 4 2 → E 2 → ℝ}
    (hF : Covered b νi F B) (hH : Covered b νi H D)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (U : ι → Mat 4 2 → E 2 → ℝ)
    (hU : ∀ i A y, |U i A y| ≤ |F i A y| + |H i A y|) :
    Covered b νi U (B + D) := by
  obtain ⟨G, hm, hg, hc⟩ := hF
  obtain ⟨K, hn, hk, hd⟩ := hH
  refine ⟨fun i A => G i A + K i A, fun i => (hm i).add (hn i),
    fun i A y => (hU i A y).trans (add_le_add (hg i A y) (hk i A y)), ?_⟩
  rw [ENNReal.ofReal_add hB hD]
  refine le_trans ?_ (add_le_add hc hd)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmeas : Measurable (fun A => ENNReal.ofReal (G i A) * νi i A univ) :=
    (hm i).ennreal_ofReal.mul (Kernel.measurable_coe (νi i) MeasurableSet.univ)
  rw [← lintegral_add_left hmeas]
  apply lintegral_mono
  intro A
  have hg₀ := (abs_nonneg _).trans (hg i A 0)
  have hk₀ := (abs_nonneg _).trans (hk i A 0)
  dsimp only
  rw [ENNReal.ofReal_add hg₀ hk₀, add_mul]

private lemma covered_evaluate {ι : Type u} [Fintype ι] {b B d : ℝ}
    {νi : ι → Kernel (Mat 4 2) (E 2)}
    {F : ι → Mat 4 2 → E 2 → ℝ}
    (hF : Covered b νi F B) (hd : 0 ≤ d)
    (U : ι → Mat 4 2 → E 2 → ℝ≥0∞)
    (hU : ∀ i A y L, (∀ z, |F i A z| ≤ L) → U i A y ≤ ENNReal.ofReal (d * L)) :
    (∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y, U i A y ∂(νi i A) ∂volume) ≤
      ENNReal.ofReal (d * B) := by
  obtain ⟨G, hm, hg, hc⟩ := hF
  rw [ENNReal.ofReal_mul hd]
  refine le_trans ?_ (mul_le_mul_right hc (ENNReal.ofReal d))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmeas : Measurable (fun A => ENNReal.ofReal (G i A) * νi i A univ) :=
    (hm i).ennreal_ofReal.mul (Kernel.measurable_coe (νi i) MeasurableSet.univ)
  rw [← lintegral_const_mul _ hmeas]
  apply lintegral_mono
  intro A
  calc
    _ ≤ ∫⁻ _y : E 2, ENNReal.ofReal (d * G i A) ∂(νi i A) :=
      lintegral_mono fun y => hU i A y (G i A) (hg i A)
    _ = _ := by
      rw [lintegral_const, ENNReal.ofReal_mul hd, mul_assoc]

private lemma lowPass_add_measure' (α β : Measure (E 2))
    [IsFiniteMeasure α] [IsFiniteMeasure β] {t : ℝ} (ht : 0 < t) (y : E 2) :
    lowPass t (α + β) y = lowPass t α y + lowPass t β y := by
  have hi (μ : Measure (E 2)) [IsFiniteMeasure μ] (ξ : E 2) :
      Integrable (fun x : E 2 => Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)) μ := by
    refine (integrable_const (μ := μ) (1 : ℝ)).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      fun_prop
    · filter_upwards with x
      simp [Complex.norm_exp]
  have hc (ξ : E 2) : charFun (α + β) ξ = charFun α ξ + charFun β ξ := by
    unfold charFun
    exact integral_add_measure (hi α ξ) (hi β ξ)
  have hw (ξ : E 2) : wave (α + β) y ξ = wave α y ξ + wave β y ξ := by
    unfold wave
    rw [hc, add_mul, Complex.add_re]
  have hα := weighted_wave_integrable (cutoff_integrable' ht) α y
  have hβ := weighted_wave_integrable (cutoff_integrable' ht) β y
  have he : (fun ξ : E 2 => cutoff (t • ξ) * wave (α + β) y ξ) =
      (fun ξ => cutoff (t • ξ) * wave α y ξ +
        cutoff (t • ξ) * wave β y ξ) := by
    funext ξ
    rw [hw, mul_add]
  change (2 * Real.pi) ^ (-((2 : ℕ) : ℝ)) *
      (∫ ξ : E 2, cutoff (t • ξ) * wave (α + β) y ξ) = _
  rw [he, integral_add hα hβ, mul_add] <;> rfl

private lemma annular_add_measure (ρ τ : Measure (Z 4 2))
    [IsFiniteMeasure ρ] [IsFiniteMeasure τ] {t : ℝ} (ht : 0 < t)
    (A : Mat 4 2) (y : E 2) :
    annularField t (ρ + τ) A y =
      annularField t ρ A y + annularField t τ A y := by
  have hm : (ρ + τ).map (PA A) = ρ.map (PA A) + τ.map (PA A) := by
    ext S hS
    simp only [Measure.map_apply (measurable_PA_fixed A) hS, Measure.add_apply]
  rw [annular_eq_difference ht, annular_eq_difference ht, annular_eq_difference ht,
    hm, lowPass_add_measure' _ _ ht,
    lowPass_add_measure' _ _ (show 0 < 2 * t by positivity)]
  ring

private lemma measurable_index_sum {κ : Type u} [Fintype κ]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommMonoid Y] [MeasurableAdd₂ Y]
    (f : κ → X → Y) (hf : ∀ k, Measurable (f k)) :
    Measurable (fun x => ∑ k, f k x) := by
  classical
  have aux (S : Finset κ) : Measurable (fun x => ∑ k ∈ S, f k x) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | @insert k S hk ih =>
      simp only [Finset.sum_insert hk]
      exact (hf k).add ih
  exact aux Finset.univ

private lemma averaged_cover {ι κ : Type u} [Fintype ι] [Fintype κ] [Nonempty κ]
    {b B : ℝ} (νi : ι → Kernel (Mat 4 2) (E 2))
    (F : ι → Mat 4 2 → E 2 → ℝ) (G : κ → Mat 4 2 → ℝ)
    (hm : ∀ k, Measurable (G k)) (hpos : ∀ k A, 0 ≤ G k A)
    (hcost : ∀ k, (∫⁻ A in box 4 2 b,
      ENNReal.ofReal (G k A) * (∑ i, νi i A univ) ∂volume) ≤ ENNReal.ofReal B)
    (hdom : ∀ i A y, (Fintype.card κ : ℝ) * |F i A y| ≤
      2 * ∑ k, G k A) :
    Covered b νi F (2 * B) := by
  classical
  let N := (Fintype.card κ : ℝ)
  let U := fun A : Mat 4 2 => (2 / N) * ∑ k, G k A
  let w := fun A : Mat 4 2 => ∑ i, νi i A univ
  have hN : 0 < N := by unfold N; positivity
  have hU : Measurable U :=
    measurable_const.mul (measurable_index_sum G hm)
  have hw : Measurable w :=
    measurable_index_sum (fun i A => νi i A univ)
      (fun i => Kernel.measurable_coe (νi i) MeasurableSet.univ)
  refine ⟨fun _ => U, fun _ => hU, ?_, ?_⟩
  · intro i A y
    apply le_of_mul_le_mul_left _ hN
    refine (hdom i A y).trans_eq ?_
    change 2 * ∑ k, G k A = N * (2 / N * ∑ k, G k A)
    field_simp
  · have hsplit :
        (∑ i, ∫⁻ A in box 4 2 b, ENNReal.ofReal (U A) * νi i A univ ∂volume) =
          ∫⁻ A in box 4 2 b, ENNReal.ofReal (U A) * w A ∂volume := by
      symm
      unfold w
      simp_rw [Finset.mul_sum]
      apply lintegral_finsetSum
      intro i _
      exact hU.ennreal_ofReal.mul (Kernel.measurable_coe (νi i) MeasurableSet.univ)
    have hg (k : κ) :
        Measurable (fun A => ENNReal.ofReal (G k A) * w A) :=
      (hm k).ennreal_ofReal.mul hw
    have hsum : Measurable
        (fun A => ∑ k, ENNReal.ofReal (G k A) * w A) :=
      measurable_index_sum (fun k A => ENNReal.ofReal (G k A) * w A) hg
    have he (A : Mat 4 2) :
        ENNReal.ofReal (U A) * w A =
          ENNReal.ofReal (2 / N) * (∑ k, ENNReal.ofReal (G k A) * w A) := by
      have hreal (S : Finset κ) :
          ENNReal.ofReal (∑ k ∈ S, G k A) = ∑ k ∈ S, ENNReal.ofReal (G k A) := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert k S hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk,
            ENNReal.ofReal_add (hpos k A) (Finset.sum_nonneg fun j _ => hpos j A), ih]
      unfold U
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / N), hreal,
        mul_assoc, Finset.sum_mul]
    have hint :
        (∫⁻ A in box 4 2 b, ∑ k, ENNReal.ofReal (G k A) * w A ∂volume) =
          ∑ k, ∫⁻ A in box 4 2 b, ENNReal.ofReal (G k A) * w A ∂volume := by
      apply lintegral_finsetSum
      exact fun k _ => hg k
    change (∑ i, ∫⁻ A in box 4 2 b, ENNReal.ofReal (U A) * νi i A univ ∂volume) ≤ _
    rw [hsplit]
    simp_rw [he]
    rw [lintegral_const_mul _ hsum, hint]
    calc
      _ ≤ ENNReal.ofReal (2 / N) * ∑ _k : κ, ENNReal.ofReal B :=
        mul_le_mul_right (Finset.sum_le_sum fun k _ => hcost k) _
      _ = ENNReal.ofReal (2 / N * (N * B)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / N), ENNReal.ofReal_mul hN.le]
        simp [N, nsmul_eq_mul]
      _ = _ := by
        have heq : 2 / N * (N * B) = 2 * B := by field_simp
        rw [heq]

private lemma geometric_level_cover {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ≥0∞) (F : X → Y → ℝ)
    {L M n U : ℝ} (hL : 0 < L) (hM : 0 < M) (hn : 0 ≤ n)
    (hw : Measurable w) (hwM : ∀ x, w x ≤ ENNReal.ofReal M)
    (hmass : (∫⁻ x, w x ∂μ) = ENNReal.ofReal n)
    (htop : ∀ x y, |F x y| ≤ U)
    (hlevel : ∀ k : ℕ, μ {x | ∃ y, L * (2 : ℝ) ^ k < |F x y|} ≤
      ENNReal.ofReal (n * ((2 : ℝ)⁻¹ ^ k) ^ 2)) :
    ∃ G : X → ℝ, Measurable G ∧
      (∀ x y, |F x y| ≤ G x) ∧
      (∫⁻ x, ENNReal.ofReal (G x) * w x ∂μ) ≤
        ENNReal.ofReal (L * n + 2 * (L * M * n)) := by
  classical
  let B := fun k : ℕ =>
    L * n + 2 * (L * M * n) * (1 - (2 : ℝ)⁻¹ ^ k)
  have hB (k : ℕ) : 0 ≤ B k := by
    have hp : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ k :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    unfold B
    positivity
  have aux (k : ℕ) :
      ∃ G : X → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, min |F x y| (L * (2 : ℝ) ^ k) ≤ G x) ∧
        (∫⁻ x, ENNReal.ofReal (G x) * w x ∂μ) ≤ ENNReal.ofReal (B k) := by
    induction k with
    | zero =>
      refine ⟨fun _ => L, measurable_const, fun _ => hL.le, ?_, ?_⟩
      · intro x y
        simpa only [pow_zero, mul_one] using min_le_right |F x y| L
      · simp only [B, pow_zero, sub_self, mul_zero, add_zero]
        rw [lintegral_const_mul _ hw, hmass, ENNReal.ofReal_mul hL.le]
    | succ k ih =>
      obtain ⟨G, hG, hG₀, hdom, hc⟩ := ih
      let a := L * (2 : ℝ) ^ k
      let S := {x | ∃ y, a < |F x y|}
      let T := toMeasurable μ S
      let H := T.indicator (fun _ => a)
      have ha : 0 ≤ a := by unfold a; positivity
      have hT : MeasurableSet T := measurableSet_toMeasurable _ _
      have hvol : μ T ≤ ENNReal.ofReal (n * ((2 : ℝ)⁻¹ ^ k) ^ 2) := by
        unfold T
        rw [measure_toMeasurable]
        exact hlevel k
      have hH : Measurable H := measurable_const.indicator hT
      have hH₀ (x : X) : 0 ≤ H x := by
        by_cases hx : x ∈ T
        · simpa only [H, indicator_of_mem hx] using ha
        · simp [H, hx]
      have hextra :
          (∫⁻ x, ENNReal.ofReal (H x) * w x ∂μ) ≤
            ENNReal.ofReal (L * M * n * (2 : ℝ)⁻¹ ^ k) := by
        calc
          _ ≤ ∫⁻ x, T.indicator (fun _ => ENNReal.ofReal (a * M)) x ∂μ := by
            apply lintegral_mono
            intro x
            by_cases hx : x ∈ T
            · simp only [H, indicator_of_mem hx, ENNReal.ofReal_mul ha]
              exact mul_le_mul_right (hwM x) _
            · simp [H, hx]
          _ = ENNReal.ofReal (a * M) * μ T := by
            rw [lintegral_indicator hT, setLIntegral_const]
          _ ≤ ENNReal.ofReal (a * M) *
              ENNReal.ofReal (n * ((2 : ℝ)⁻¹ ^ k) ^ 2) :=
            mul_le_mul_right hvol _
          _ = _ := by
            rw [← ENNReal.ofReal_mul (mul_nonneg ha hM.le)]
            apply congrArg ENNReal.ofReal
            have hp : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
              rw [← mul_pow]
              norm_num
            calc
              _ = L * M * n * ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) *
                  (2 : ℝ)⁻¹ ^ k := by unfold a; ring
              _ = _ := by rw [hp, mul_one]
      refine ⟨fun x => G x + H x, hG.add hH,
        fun x => add_nonneg (hG₀ x) (hH₀ x), ?_, ?_⟩
      · intro x y
        have hg : min |F x y| a ≤ G x := hdom x y
        have he : L * (2 : ℝ) ^ (k + 1) = a + a := by
          unfold a
          rw [pow_succ]
          ring
        rw [he]
        by_cases hy : a < |F x y|
        · have hx : x ∈ T :=
            subset_toMeasurable μ S (show x ∈ S from ⟨y, hy⟩)
          rw [min_eq_right hy.le] at hg
          change min |F x y| (a + a) ≤ G x + T.indicator (fun _ => a) x
          rw [indicator_of_mem hx]
          exact (min_le_right _ _).trans (add_le_add hg le_rfl)
        · rw [min_eq_left (le_of_not_gt hy)] at hg
          exact (min_le_left _ _).trans
            (hg.trans (le_add_of_nonneg_right (hH₀ x)))
      · have hmeas : Measurable (fun x => ENNReal.ofReal (G x) * w x) :=
          hG.ennreal_ofReal.mul hw
        have he (x : X) :
            ENNReal.ofReal (G x + H x) * w x =
              ENNReal.ofReal (G x) * w x + ENNReal.ofReal (H x) * w x := by
          rw [ENNReal.ofReal_add (hG₀ x) (hH₀ x), add_mul]
        simp_rw [he]
        rw [lintegral_add_left hmeas]
        refine (add_le_add hc hextra).trans_eq ?_
        rw [← ENNReal.ofReal_add (hB k) (by positivity)]
        apply congrArg ENNReal.ofReal
        unfold B
        rw [pow_succ]
        ring
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (U / L)
    (by norm_num : (1 : ℝ) < 2)
  have hk' : U ≤ L * (2 : ℝ) ^ k := by
    simpa only [mul_comm] using ((div_lt_iff₀ hL).mp hk).le
  obtain ⟨G, hG, _, hdom, hc⟩ := aux k
  refine ⟨G, hG, ?_, hc.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · intro x y
    simpa only [min_eq_left ((htop x y).trans hk')] using hdom x y
  · unfold B
    have hp : 0 ≤ L * M * n * (2 : ℝ)⁻¹ ^ k := by positivity
    nlinarith

private lemma finite_output_level {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : X → E 2 → ℝ)
    (hc : ∀ x, Continuous (F x)) (L : ℝ) {B : ℝ≥0∞}
    (h : ∀ Y : Finset (E 2), μ {x | ∃ y ∈ Y, L < |F x y|} ≤ B) :
    μ {x | ∃ y, L < |F x y|} ≤ B := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : ℕ → E 2, DenseRange z := by
    first
    | exact TopologicalSpace.exists_dense_seq (E 2)
    | exact ⟨TopologicalSpace.denseSeq (E 2),
        TopologicalSpace.denseRange_denseSeq (E 2)⟩
  let S := fun k : ℕ => {x | ∃ i : ℕ, i < k ∧ L < |F x (z i)|}
  have hmono : Monotone S := by
    intro k l hkl x hx
    obtain ⟨i, hi, hx⟩ := hx
    exact ⟨i, lt_of_lt_of_le hi hkl, hx⟩
  have hsub : {x | ∃ y, L < |F x y|} ⊆ ⋃ k, S k := by
    rintro x ⟨y, hy⟩
    have ho : IsOpen {w | L < |F x w|} :=
      isOpen_lt continuous_const (hc x).abs
    have hy' : y ∈ closure (Set.range z) := hz y
    obtain ⟨w, hw, ⟨i, rfl⟩⟩ := mem_closure_iff.mp hy' _ ho hy
    exact mem_iUnion.mpr ⟨i + 1, i, Nat.lt_succ_self i, hw⟩
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun k => ?_
  refine le_trans (measure_mono ?_) (h ((Finset.range k).image z))
  rintro x ⟨i, hi, hx⟩
  exact ⟨z i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩, hx⟩

private lemma annular_continuous_output (ρ : Measure (Z 4 2))
    [IsFiniteMeasure ρ] {t : ℝ} (ht : 0 < t) (A : Mat 4 2) :
    Continuous (fun y => annularField t ρ A y) := by
  obtain ⟨_, _, hsmooth⟩ := lowPass_smooth 2 0
  simp_rw [annular_eq_difference ht]
  exact (hsmooth (ρ.map (PA A)) t ht).1.continuous.sub
    (hsmooth (ρ.map (PA A)) (2 * t) (by positivity)).1.continuous

private lemma measurable_matrix_box (b : ℝ) : MeasurableSet (box 4 2 b) := by
  change MeasurableSet {A : Fin 2 → Fin 4 → ℝ | ∀ i j, |A i j| ≤ b}
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  exact (isClosed_le (((continuous_apply j).comp
    (continuous_apply i)).abs) continuous_const).measurableSet

private lemma annular_measurable_matrix (ρ : Measure (Z 4 2))
    [IsFiniteMeasure ρ] (t : ℝ) (y : E 2) :
    Measurable (fun A : Mat 4 2 => annularField t ρ A y) := by
  have hp : Continuous (fun p : (Mat 4 2 × E 2) × Z 4 2 =>
      PA p.1.1 p.2) := by
    change Continuous (fun p : ((Fin 2 → Fin 4 → ℝ) × E 2) × Z 4 2 =>
      p.2.2 - (WithLp.toLp 2 (fun i : Fin 2 =>
        ∑ j : Fin 4, p.1.1 i j * p.2.1 j) : E 2))
    refine continuous_snd.snd.sub ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    change Continuous (fun p : ((Fin 2 → Fin 4 → ℝ) × E 2) × Z 4 2 =>
      ∑ j : Fin 4, p.1.1 i j * p.2.1 j)
    fun_prop
  let f := fun p : (Mat 4 2 × E 2) × Z 4 2 =>
    Complex.exp ((inner ℝ (PA p.1.1 p.2) p.1.2 : ℝ) * Complex.I)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hi : StronglyMeasurable (fun p : Mat 4 2 × E 2 =>
      ∫ x, f (p, x) ∂ρ) := by
    exact hf.stronglyMeasurable.integral_prod_right
  have he : (fun p : Mat 4 2 × E 2 => charFun (ρ.map (PA p.1)) p.2) =
      (fun p => ∫ x, f (p, x) ∂ρ) := by
    funext p
    unfold charFun
    exact integral_map (measurable_PA_fixed p.1).aemeasurable
      (show Continuous (fun x : E 2 =>
        Complex.exp ((inner ℝ x p.2 : ℝ) * Complex.I)) by
          fun_prop).aestronglyMeasurable
  have hchar : Measurable (fun p : Mat 4 2 × E 2 =>
      charFun (ρ.map (PA p.1)) p.2) := by
    rw [he]
    exact hi.measurable
  have hψ : Continuous (fun p : Mat 4 2 × E 2 =>
      psiDyadic (t • p.2)) := by
    simp only [psiDyadic, smul_smul]
    exact ((cutoff_continuous' t).comp continuous_snd).sub
      ((cutoff_continuous' (2 * t)).comp continuous_snd)
  have hphase : Continuous (fun p : Mat 4 2 × E 2 => phase y p.2) := by
    unfold phase
    fun_prop
  let g := fun p : Mat 4 2 × E 2 =>
    psiDyadic (t • p.2) * wave (ρ.map (PA p.1)) y p.2
  have hg : Measurable g :=
    hψ.measurable.mul
      (Complex.continuous_re.measurable.comp (hchar.mul hphase.measurable))
  have hgi : StronglyMeasurable (fun A : Mat 4 2 =>
      ∫ ξ : E 2, g (A, ξ)) := by
    exact hg.stronglyMeasurable.integral_prod_right
  change Measurable (fun A : Mat 4 2 =>
    (2 * Real.pi) ^ (-(2 : ℝ)) * ∫ ξ : E 2, g (A, ξ))
  exact measurable_const.mul hgi.measurable

private lemma finite_graph_selection {X : Type*} [MeasurableSpace X]
    (F : X → E 2 → ℝ) (hf : ∀ y, Measurable (fun x => F x y))
    (L : ℝ) (Y : Finset (E 2)) :
    MeasurableSet {x | ∃ y ∈ Y, L < |F x y|} ∧
      ∃ z : X → E 2, Measurable z ∧ (Set.range z).Finite ∧
        ∀ x, (∃ y ∈ Y, L < |F x y|) → L < |F x (z x)| := by
  classical
  induction Y using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun _ => 0, measurable_const, ?_, ?_⟩
    · exact (Set.finite_singleton (0 : E 2)).subset (by
        rintro _ ⟨x, rfl⟩
        exact Set.mem_singleton _)
    · simp
  | @insert y Y hy ih =>
    obtain ⟨hm, z, hz, hfin, hsel⟩ := ih
    let S := {x | L < |F x y|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (hf y).abs
    have hu : {x | ∃ v ∈ insert y Y, L < |F x v|} =
        S ∪ {x | ∃ v ∈ Y, L < |F x v|} := by
      ext x
      simp [S, or_and_right, exists_or]
    refine ⟨hu.symm ▸ hS.union hm, S.piecewise (fun _ => y) z,
      Measurable.piecewise hS measurable_const hz, ?_, ?_⟩
    · refine (hfin.insert y).subset ?_
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ S
      · simp [Set.piecewise, hx]
      · have hz' : z x ∈ Set.range z := ⟨x, rfl⟩
        simp [Set.piecewise, hx, hz']
    · intro x hx
      by_cases h : x ∈ S
      · simpa only [Set.piecewise, if_pos h] using
          (show L < |F x y| from h)
      · have hx' : x ∈ S ∪ {x | ∃ v ∈ Y, L < |F x v|} := by
          rw [← hu]
          exact hx
        simpa only [Set.piecewise, if_neg h] using hsel x (hx'.resolve_left h)

private def fiberMatrix (Q : Matrix.orthogonalGroup (Fin 2) ℝ)
    (A : Mat 4 2) (B : E 4) : Mat 4 2 :=
  rotMat (j := 1) Q⁻¹ (stack B (Matrix.of fun (i : Fin 1) (j : Fin 4) =>
    rotMat (j := 1) Q A i.succ j))

private def graphWindow (z : Mat 4 2 → E 2) (S : Set (Mat 4 2))
    (p r : ℝ) (A : Mat 4 2) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal p * volume {B : E 4 | fiberMatrix Q A B ∈ S ∧
    ‖tailE (j := 1) (rot (j := 1) Q (z A - z (fiberMatrix Q A B)))‖ ≤ r}

private def graphCap (z : Mat 4 2 → E 2) (S : Set (Mat 4 2))
    (p r L : ℝ) (A : Mat 4 2) : ℝ≥0∞ :=
  ∫⁻ Q, min (graphWindow z S p r A Q) (ENNReal.ofReal L) ∂haarO 2

private def graphExcess (z : Mat 4 2 → E 2) (S : Set (Mat 4 2))
    (p r L H : ℝ) : Set (Mat 4 2) :=
  {A ∈ S | 1 ≤ L ∨
    ENNReal.ofReal H < haarO 2 {Q | ENNReal.ofReal L < graphWindow z S p r A Q}}

private lemma graphWindow_mono (z : Mat 4 2 → E 2)
    {S T : Set (Mat 4 2)} (hT : T ⊆ S)
    {p r r' : ℝ} (hr : r' ≤ r) (A : Mat 4 2)
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    graphWindow z T p r' A Q ≤ graphWindow z S p r A Q := by
  unfold graphWindow
  apply mul_le_mul_right
  exact measure_mono fun _ h => ⟨hT h.1, h.2.trans hr⟩

private lemma graphCap_initial (z : Mat 4 2 → E 2) (S : Set (Mat 4 2))
    (p r L : ℝ) (A : Mat 4 2) :
    graphCap z S p r L A ≤ ENNReal.ofReal L := by
  have hu : haarO 2 univ = 1 := by
    unfold haarO
    rw [← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin 2) ℝ)]
    exact Measure.haarMeasure_self
  unfold graphCap
  calc
    _ ≤ ∫⁻ _Q, ENNReal.ofReal L ∂haarO 2 :=
      lintegral_mono fun _ => min_le_right _ _
    _ = _ := by rw [lintegral_const, hu, mul_one]

private lemma graphCap_step (z : Mat 4 2 → E 2)
    {S T : Set (Mat 4 2)} (hT : T ⊆ S)
    {p r t D a δ «λ» : ℝ} (hr : 0 < r) (ht : 0 < t) (hD : 0 < D)
    (A : Mat 4 2) (hA : A ∈ S)
    (hcap : graphCap z S p r (t ^ (a - δ)) A ≤ ENNReal.ofReal (D * t ^ a))
    (hgood : A ∉ graphExcess z S p (r / 4) (t ^ (a - δ)) (t ^ (δ + «λ»))) :
    graphCap z T p (r / 4) (t ^ (a - (δ + «λ»))) A ≤
      ENNReal.ofReal ((D + 1) * t ^ a) := by
  classical
  let L := t ^ (a - δ)
  let L' := t ^ (a - (δ + «λ»))
  let H := t ^ (δ + «λ»)
  let P := {Q | ENNReal.ofReal L < graphWindow z S p (r / 4) A Q}
  let U := toMeasurable (haarO 2) P
  let g := U.indicator (fun _ => ENNReal.ofReal L')
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hg : Measurable g := measurable_const.indicator hU
  have hvol : haarO 2 U ≤ ENNReal.ofReal H := by
    unfold U
    rw [measure_toMeasurable]
    exact le_of_not_gt fun h => hgood ⟨hA, Or.inr h⟩
  have hi : (∫⁻ Q, g Q ∂haarO 2) ≤ ENNReal.ofReal (t ^ a) := by
    calc
      _ = ENNReal.ofReal L' * haarO 2 U := by
        unfold g
        rw [lintegral_indicator hU, setLIntegral_const]
      _ ≤ ENNReal.ofReal L' * ENNReal.ofReal H :=
        mul_le_mul_right hvol _
      _ = _ := by
        unfold L' H
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht,
          sub_add_cancel]
  calc
    _ ≤ ∫⁻ Q, g Q + min (graphWindow z S p r A Q)
        (ENNReal.ofReal L) ∂haarO 2 := by
      apply lintegral_mono
      intro Q
      change min (graphWindow z T p (r / 4) A Q) (ENNReal.ofReal L') ≤
        g Q + min (graphWindow z S p r A Q) (ENNReal.ofReal L)
      by_cases hQ : Q ∈ U
      · have he : g Q = ENNReal.ofReal L' := indicator_of_mem hQ _
        rw [he]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right bot_le)
      · have he : g Q = 0 := indicator_of_notMem hQ _
        rw [he, zero_add]
        have hQ' : Q ∉ P := fun h => hQ (subset_toMeasurable _ _ h)
        have hle : graphWindow z S p (r / 4) A Q ≤ ENNReal.ofReal L :=
          le_of_not_gt hQ'
        have hw := graphWindow_mono (p := p) z hT
          (show r / 4 ≤ r / 4 from le_rfl) A Q
        exact (min_le_left _ _).trans
          (le_min (graphWindow_mono z hT (by linarith) A Q) (hw.trans hle))
    _ ≤ ENNReal.ofReal (t ^ a) + ENNReal.ofReal (D * t ^ a) := by
      rw [lintegral_add_left hg]
      exact add_le_add hi hcap
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply congrArg ENNReal.ofReal
      ring

private def graphBandPower (s σ δ β : ℝ) : ℝ :=
  (2 - s) * β + (s - 3 - (0.5 + 0.222 * σ - δ)) + δ +
    0.444 * σ + (1 - (s - 1) / (2.98 + 2.77 * (s - 2))) * β -
    (1 / (2.98 + 2.77 * (s - 2))) * δ - δ

private lemma graphBandPower_le {s σ δ β ε : ℝ}
    (hs : 3.498 ≤ s) (hs' : s < 3.5)
    (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hβ' : β ≤ δ + ε / 4)
    (hε : 0 < ε) :
    -(3.5 - s) + 0.222 * σ - 2 * ε ≤
      graphBandPower s σ δ β - 1.5 * ε := by
  let Q := 2.98 + 2.77 * (s - 2)
  have hQ : 7.12 ≤ Q := by unfold Q; linarith
  have hQ₀ : 0 < Q := by linarith
  have hb : (s - 1) / Q ≤ 0.355 := by
    rw [div_le_iff₀ hQ₀]
    linarith
  have hh : 1 / Q ≤ 0.141 := by
    rw [div_le_iff₀ hQ₀]
    linarith
  have hb' : -0.855 ≤ (2 - s) + (1 - (s - 1) / Q) := by
    linarith
  have hh' : 0.859 ≤ 1 - 1 / Q := by linarith
  have hp := mul_le_mul_of_nonneg_right hb' hβ
  have hp' := mul_le_mul_of_nonneg_right hh' hδ
  have he :
      graphBandPower s σ δ β =
        -(3.5 - s) + 0.222 * σ +
          ((2 - s) + (1 - (s - 1) / Q)) * β +
          (1 - 1 / Q) * δ := by
    unfold graphBandPower Q
    ring
  rw [he]
  linarith only [hp, hp', hδ, hβ', hε]

private lemma graph_pair_power {m n t σ s ε C : ℝ}
    (ht : 0 < t) (hn : n = m * t ^ σ) :
    (C * t ^ (-(3.5 - s) / 2 - ε - 0.389 * σ) * n) ^ 2 =
      C ^ 2 * (m * n) * t ^ (-(3.5 - s) + 0.222 * σ - 2 * ε) := by
  let q := -(3.5 - s) / 2 - ε - 0.389 * σ
  have he : σ + (q + q) = -(3.5 - s) + 0.222 * σ - 2 * ε := by
    unfold q
    ring
  calc
    _ = C ^ 2 * (m * n) * (t ^ σ * (t ^ q * t ^ q)) := by
      rw [hn]
      unfold q
      ring
    _ = _ := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht, he]

private def graphPairing (ρ : Measure (Z 4 2)) (t p : ℝ)
    (z : Mat 4 2 → E 2) (T : Set (Mat 4 2)) : ℝ≥0∞ :=
  ENNReal.ofReal p *
    ∫⁻ A in T, ENNReal.ofReal |annularField t ρ A (z A)| ∂volume

private lemma graph_pairing_lower (ρ : Measure (Z 4 2)) (t p L : ℝ)
    (z : Mat 4 2 → E 2) {S T : Set (Mat 4 2)}
    (hS : MeasurableSet S) (hT : T ⊆ S)
    (hlarge : ∀ A ∈ S, L < |annularField t ρ A (z A)|) :
    ENNReal.ofReal L * (ENNReal.ofReal p * volume T) ≤
      graphPairing ρ t p z T := by
  have hae : ∀ᵐ A ∂(volume.restrict T), A ∈ S := by
    apply ae_iff.mpr
    change volume.restrict T Sᶜ = 0
    rw [Measure.restrict_apply hS.compl]
    have he : Sᶜ ∩ T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro A hA
      exact hA.1 (hT hA.2)
    rw [he, measure_empty]
  unfold graphPairing
  rw [mul_left_comm]
  apply mul_le_mul_right
  calc
    _ = ∫⁻ _A in T, ENNReal.ofReal L ∂volume :=
      (setLIntegral_const _ _).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hae] with A hA
      exact ENNReal.ofReal_le_ofReal (hlarge A hA).le

private lemma graph_pairing_consequence {ρ : Measure (Z 4 2)}
    {t p C γ m n s σ ε : ℝ}
    (z : Mat 4 2 → E 2) {S T : Set (Mat 4 2)}
    (hS : MeasurableSet S) (hT : T ⊆ S)
    (hfin : volume T ≠ ∞)
    (ht : 0 < t) (hp : 0 < p) (hC : 0 < C) (hγ : 0 < γ)
    (hm : 0 ≤ m) (hn : n = m * t ^ σ)
    (hlarge : ∀ A ∈ S,
      C / γ * t ^ (-(3.5 - s) / 2 - ε - 0.389 * σ) <
        |annularField t ρ A (z A)|)
    (hpair : graphPairing ρ t p z T ^ 2 ≤
      ENNReal.ofReal (C ^ 2 * (m * n) *
        t ^ (-(3.5 - s) + 0.222 * σ - 2 * ε))) :
    ENNReal.ofReal p * volume T ≤ ENNReal.ofReal (γ * n) := by
  let q := -(3.5 - s) / 2 - ε - 0.389 * σ
  let v := p * (volume T).toReal
  have hv : 0 ≤ v := by unfold v; positivity
  have hn₀ : 0 ≤ n := by rw [hn]; positivity
  have hCq : 0 < C / γ * t ^ q := by positivity
  have hev : ENNReal.ofReal v = ENNReal.ofReal p * volume T := by
    unfold v
    rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_toReal hfin]
  have hlow : ENNReal.ofReal (C / γ * t ^ q * v) ≤
      graphPairing ρ t p z T := by
    rw [ENNReal.ofReal_mul hCq.le, hev]
    exact graph_pairing_lower ρ t p _ z hS hT hlarge
  have hsq :
      ENNReal.ofReal ((C / γ * t ^ q * v) ^ 2) ≤
        ENNReal.ofReal ((C * t ^ q * n) ^ 2) := by
    have he : (C * t ^ q * n) ^ 2 =
        C ^ 2 * (m * n) * t ^ (-(3.5 - s) + 0.222 * σ - 2 * ε) :=
      graph_pair_power ht hn
    rw [he, sq, ENNReal.ofReal_mul (mul_nonneg hCq.le hv)]
    exact (mul_le_mul' hlow hlow).trans (by simpa only [sq] using hpair)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
  rw [ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
  have h := sq_le_sq.mp hreal
  rw [abs_of_nonneg (mul_nonneg hCq.le hv),
    abs_of_nonneg (by positivity : 0 ≤ C * t ^ q * n)] at h
  rw [← hev]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ hCq
  calc
    _ ≤ C * t ^ q * n := h
    _ = _ := by field_simp <;> ring

private lemma graph_haar_probability : IsProbabilityMeasure (haarO 2) := by
  constructor
  unfold haarO
  rw [← TopologicalSpace.PositiveCompacts.coe_top
    (α := Matrix.orthogonalGroup (Fin 2) ℝ)]
  exact Measure.haarMeasure_self

private lemma graph_orth_entry_meas (i j : Fin 2) :
    Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      (Q : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtypeVal)

private lemma graph_orth_inv_entry_eq (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (i j : Fin 2) :
    ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (Q : Matrix (Fin 2) (Fin 2) ℝ) j i := by
  have h : ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      star (Q : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  rw [h]
  rfl

private lemma graph_orth_inv_entry_meas (i j : Fin 2) :
    Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
  simp_rw [graph_orth_inv_entry_eq]
  exact graph_orth_entry_meas j i

private lemma graph_mat_entry_meas (i : Fin 2) (j : Fin 4) :
    Measurable (fun A : Mat 4 2 => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma graph_rotMat_meas {X : Type*} [MeasurableSpace X]
    {Q : X → Matrix.orthogonalGroup (Fin 2) ℝ} {A : X → Mat 4 2}
    (hQ : Measurable Q) (hA : Measurable A) :
    Measurable (fun x => rotMat (j := 1) (Q x) (A x)) := by
  change Measurable (fun x => fun i : Fin 2 => fun j : Fin 4 =>
    ∑ k : Fin 2, ((Q x : Matrix (Fin 2) (Fin 2) ℝ) i k) * (A x k j))
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  simp only [Fin.sum_univ_two]
  exact (((graph_orth_entry_meas i 0).comp hQ).mul ((graph_mat_entry_meas 0 j).comp hA)).add
    (((graph_orth_entry_meas i 1).comp hQ).mul ((graph_mat_entry_meas 1 j).comp hA))

private lemma graph_rotMat_inv_meas {X : Type*} [MeasurableSpace X]
    {Q : X → Matrix.orthogonalGroup (Fin 2) ℝ} {A : X → Mat 4 2}
    (hQ : Measurable Q) (hA : Measurable A) :
    Measurable (fun x => rotMat (j := 1) (Q x)⁻¹ (A x)) := by
  change Measurable (fun x => fun i : Fin 2 => fun j : Fin 4 =>
    ∑ k : Fin 2, (((Q x)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i k *
      (A x k j))
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  simp only [Fin.sum_univ_two]
  exact (((graph_orth_inv_entry_meas i 0).comp hQ).mul ((graph_mat_entry_meas 0 j).comp hA)).add
    (((graph_orth_inv_entry_meas i 1).comp hQ).mul ((graph_mat_entry_meas 1 j).comp hA))

private lemma graph_fiber_measurable :
    Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      fiberMatrix u.1.2 u.1.1 u.2) := by
  unfold fiberMatrix
  refine graph_rotMat_inv_meas (measurable_snd.comp measurable_fst) ?_
  have hQA : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      rotMat (j := 1) u.1.2 u.1.1) :=
    graph_rotMat_meas (measurable_snd.comp measurable_fst)
      (measurable_fst.comp measurable_fst)
  change Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
    fun i : Fin 2 => fun j : Fin 4 =>
      stack u.2 (Matrix.of fun (k : Fin 1) (l : Fin 4) =>
        rotMat (j := 1) u.1.2 u.1.1 k.succ l) i j)
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [stack, Matrix.of_apply, Fin.cons_zero]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).measurable).comp measurable_snd
  · change Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      rotMat (j := 1) u.1.2 u.1.1 k.succ j)
    exact (graph_mat_entry_meas k.succ j).comp hQA

private lemma graph_tail_measurable :
    Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 =>
      tailE (j := 1) (rot (j := 1) u.1 u.2)) := by
  change Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 =>
    (WithLp.toLp 2 (fun i : Fin 1 =>
      ∑ j : Fin 2, (u.1 : Matrix (Fin 2) (Fin 2) ℝ) i.succ j * u.2 j) : E 1))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i => ?_)
  simp only [Fin.sum_univ_two]
  exact (((graph_orth_entry_meas i.succ 0).comp measurable_fst).mul
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable).comp measurable_snd)).add
    (((graph_orth_entry_meas i.succ 1).comp measurable_fst).mul
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable).comp measurable_snd))

open MeasureTheory.Measure in
private lemma graph_section_measure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {V : Set (X × Y)} (hV : MeasurableSet V) :
    Measurable (fun x : X => μ {y | (x, y) ∈ V}) := by
  change Measurable (fun x : X => μ (Prod.mk x ⁻¹' V))
  exact measurable_measure_prodMk_left (ν := μ) hV

private lemma measurable_comp_prodMk {X Y Z W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    {g : Y × Z → W} {f₁ : X → Y} {f₂ : X → Z}
    (hg : Measurable g) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun x => g (f₁ x, f₂ x)) :=
  hg.comp (hf₁.prodMk hf₂)

private lemma graphWindow_measurable {z : Mat 4 2 → E 2}
    {S : Set (Mat 4 2)} (hz : Measurable z) (hS : MeasurableSet S)
    (p r : ℝ) :
    Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
      graphWindow z S p r u.1 u.2) := by
  let V := {u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 |
    fiberMatrix u.1.2 u.1.1 u.2 ∈ S ∧
      ‖tailE (j := 1) (rot (j := 1) u.1.2
        (z u.1.1 - z (fiberMatrix u.1.2 u.1.1 u.2)))‖ ≤ r}
  have hf := graph_fiber_measurable
  have hz1 : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      z u.1.1) := hz.comp (measurable_fst.comp measurable_fst)
  have hz2 : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      z (fiberMatrix u.1.2 u.1.1 u.2)) := hz.comp hf
  have hsub : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      z u.1.1 - z (fiberMatrix u.1.2 u.1.1 u.2)) :=
    measurable_comp_prodMk continuous_sub.measurable hz1 hz2
  have ht : Measurable
      (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
        tailE (j := 1) (rot (j := 1) u.1.2
          (z u.1.1 - z (fiberMatrix u.1.2 u.1.1 u.2)))) :=
    measurable_comp_prodMk graph_tail_measurable (measurable_snd.comp measurable_fst) hsub
  have hV : MeasurableSet V :=
    (hf hS).inter (measurableSet_le ht.norm measurable_const)
  change Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
    ENNReal.ofReal p * volume {B : E 4 | (u, B) ∈ V})
  exact measurable_const.mul (graph_section_measure
    (volume : Measure (E 4)) hV)

private lemma graphExcess_measurable {z : Mat 4 2 → E 2}
    {S : Set (Mat 4 2)} (hz : Measurable z) (hS : MeasurableSet S)
    (p r L H : ℝ) :
    MeasurableSet (graphExcess z S p r L H) := by
  let V := {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ |
    ENNReal.ofReal L < graphWindow z S p r u.1 u.2}
  have hV : MeasurableSet V :=
    measurableSet_lt measurable_const (graphWindow_measurable hz hS p r)
  have hm := graph_section_measure (haarO 2) hV
  by_cases h : 1 ≤ L
  · simpa only [graphExcess, h, true_or, and_true, Set.ofPred_mem_eq] using hS
  · have he : graphExcess z S p r L H =
        S ∩ {A | ENNReal.ofReal H < haarO 2 {Q | (A, Q) ∈ V}} := by
      ext A
      simp only [graphExcess, V, Set.mem_ofPred_eq, mem_inter_iff, h, false_or]
    rw [he]
    exact hS.inter (measurableSet_lt measurable_const hm)

private lemma graphCap_markov {z : Mat 4 2 → E 2}
    {S : Set (Mat 4 2)} (hz : Measurable z) (hS : MeasurableSet S)
    {p r t a δ D : ℝ} (ht : 0 < t) (hD : 0 < D)
    (A : Mat 4 2)
    (hcap : graphCap z S p r (t ^ (a - δ)) A ≤
      ENNReal.ofReal (D * t ^ a)) :
    haarO 2 {Q | ENNReal.ofReal (t ^ (a - δ)) <
      graphWindow z S p r A Q} ≤ ENNReal.ofReal (D * t ^ δ) := by
  classical
  let L := t ^ (a - δ)
  let P : Set (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    {Q | ENNReal.ofReal L < graphWindow z S p r A Q}
  have hL : 0 < L := by unfold L; positivity
  have hw : Measurable (fun Q => graphWindow z S p r A Q) :=
    measurable_comp_prodMk (graphWindow_measurable hz hS p r) measurable_const measurable_id
  have hP : MeasurableSet P := measurableSet_lt measurable_const hw
  have hPne : haarO 2 P ≠ ⊤ := by
    have hu : haarO 2 univ = 1 := graph_haar_probability.measure_univ
    exact ((measure_mono (subset_univ P)).trans_lt (by rw [hu]; exact ENNReal.one_lt_top)).ne
  have hlow : ENNReal.ofReal L * haarO 2 P ≤ graphCap z S p r L A := by
    calc
      ENNReal.ofReal L * haarO 2 P
          = ∫⁻ Q, P.indicator (fun _ => ENNReal.ofReal L) Q ∂haarO 2 := by
        rw [lintegral_indicator hP, setLIntegral_const]
      _ ≤ graphCap z S p r L A := by
        unfold graphCap
        apply lintegral_mono
        intro Q
        by_cases hQ : Q ∈ P
        · rw [indicator_of_mem hQ]
          exact le_min (le_of_lt hQ) le_rfl
        · rw [indicator_of_notMem hQ]
          exact bot_le
  have hle : ENNReal.ofReal L * haarO 2 P ≤ ENNReal.ofReal (D * t ^ a) :=
    hlow.trans hcap
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ D * t ^ a)] at hreal
  change haarO 2 P ≤ ENNReal.ofReal (D * t ^ δ)
  rw [← ENNReal.ofReal_toReal hPne]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ hL
  calc
    L * (haarO 2 P).toReal ≤ D * t ^ a := hreal
    _ = L * (D * t ^ δ) := by
      unfold L
      rw [mul_left_comm, ← Real.rpow_add ht, sub_add_cancel]

private def graphGaussian (c t : ℝ) (x w : Z 4 2) : ℝ :=
  Real.exp (-c * ‖x - w‖ ^ 2 / t ^ 2)

private lemma graphGaussian_le_one {c : ℝ} (hc : 0 < c)
    (t : ℝ) (x w : Z 4 2) :
    graphGaussian c t x w ≤ 1 := by
  unfold graphGaussian
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
    (sq_nonneg _)

private lemma graphGaussian_integrable (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    {c : ℝ} (hc : 0 < c) (t : ℝ) (x : Z 4 2) :
    Integrable (graphGaussian c t x) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold graphGaussian
    fun_prop
  · filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < graphGaussian c t x w from
      Real.exp_pos _)]
    exact graphGaussian_le_one hc t x w

private lemma graphGaussian_step {c L t : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hcL : 64 ≤ c * L ^ 2) (ht : 0 < t) (x w : Z 4 2) :
    graphGaussian c t x w ≤
      (Metric.closedBall x (L * t)).indicator (fun _ => (1 : ℝ)) w +
        1 / 32 * graphGaussian c (2 * t) x w := by
  by_cases hw : w ∈ Metric.closedBall x (L * t)
  · rw [indicator_of_mem hw]
    exact (graphGaussian_le_one hc t x w).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.exp_pos _).le))
  rw [indicator_of_notMem hw, zero_add]
  have hd : L * t < ‖x - w‖ := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hw
    exact lt_of_not_ge hw
  have hd' : 64 * t ^ 2 ≤ c * ‖x - w‖ ^ 2 := by
    calc
      _ ≤ c * L ^ 2 * t ^ 2 :=
        mul_le_mul_of_nonneg_right hcL (sq_nonneg _)
      _ = c * (L * t) ^ 2 := by ring
      _ ≤ _ := by gcongr
  let u := 3 * c * ‖x - w‖ ^ 2 / (4 * t ^ 2)
  have hu : 32 ≤ u := by
    unfold u
    rw [le_div_iff₀ (by positivity : 0 < 4 * t ^ 2)]
    nlinarith [sq_nonneg t]
  have hexp : 32 ≤ Real.exp u := by
    linarith [Real.add_one_le_exp u]
  have hmul := mul_le_mul_of_nonneg_right hexp
    (show 0 ≤ graphGaussian c t x w from (Real.exp_pos _).le)
  have he : u + -c * ‖x - w‖ ^ 2 / t ^ 2 =
      -c * ‖x - w‖ ^ 2 / (2 * t) ^ 2 := by
    unfold u
    field_simp
    <;> ring
  unfold graphGaussian at hmul ⊢
  rw [← Real.exp_add, he] at hmul
  linarith

private lemma graphGaussian_frost {c K s : ℝ} (hc : 0 < c)
    (hK : 0 < K) (hs : 0 ≤ s) (hs' : s ≤ 4) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (μ : Measure (Z 4 2)) [IsFiniteMeasure μ],
        Frost μ s K → (μ univ).toReal ≤ K →
        ∀ t : ℝ, 0 < t →
          gZ c t μ ≤ D * (μ univ).toReal * t ^ s := by
  let L := 1 + 64 / c
  let D := 2 * K * L ^ s
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL₀ : 0 < L := by linarith
  have hcL : 64 ≤ c * L ^ 2 := by
    calc
      64 ≤ c * L := by
        unfold L
        rw [mul_add, mul_div_cancel₀ _ hc.ne']
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hc.le
  have hD : 0 < D := by unfold D; positivity
  have hKD : K ≤ D := by
    have h := Real.one_le_rpow hL hs
    unfold D
    nlinarith [mul_le_mul_of_nonneg_left h hK.le]
  refine ⟨D, hD, ?_⟩
  intro μ _ hfr hm
  have hinner (x : Z 4 2) (j : ℕ) :
      ∀ t : ℝ, 0 < t → 1 ≤ (2 : ℝ) ^ j * t →
        (∫ w, graphGaussian c t x w ∂μ) ≤ D * t ^ s := by
    induction j with
    | zero =>
      intro t ht ht1
      simp only [pow_zero, one_mul] at ht1
      calc
        _ ≤ ∫ _w, (1 : ℝ) ∂μ :=
          integral_mono (graphGaussian_integrable μ hc t x)
            (integrable_const _) (graphGaussian_le_one hc t x)
        _ = (μ univ).toReal := by
          rw [integral_const, smul_eq_mul, mul_one]
          rfl
        _ ≤ D := hm.trans hKD
        _ ≤ _ := le_mul_of_one_le_right hD.le (Real.one_le_rpow ht1 hs)
    | succ j ih =>
      intro t ht hj
      have hj' : 1 ≤ (2 : ℝ) ^ j * (2 * t) := by
        rw [pow_succ, mul_assoc] at hj
        exact hj
      have hrec := ih (2 * t) (by positivity) hj'
      have hi : Integrable
          ((Metric.closedBall x (L * t)).indicator (fun _ => (1 : ℝ))) μ :=
        (integrable_const (μ := μ) (1 : ℝ)).indicator measurableSet_closedBall
      have hg := graphGaussian_integrable μ hc (2 * t) x
      have hcomp := integral_mono (graphGaussian_integrable μ hc t x)
        (hi.add (hg.const_mul (1 / 32 : ℝ)))
        (graphGaussian_step hc hL₀ hcL ht x)
      change (∫ w, graphGaussian c t x w ∂μ) ≤
        ∫ w, (Metric.closedBall x (L * t)).indicator (fun _ => (1 : ℝ)) w +
          1 / 32 * graphGaussian c (2 * t) x w ∂μ at hcomp
      rw [integral_add hi (hg.const_mul (1 / 32 : ℝ)),
        integral_indicator measurableSet_closedBall, setIntegral_const,
        smul_eq_mul, mul_one, integral_const_mul] at hcomp
      have hball : μ.real (Metric.closedBall x (L * t)) ≤
          K * (L ^ s * t ^ s) := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (hfr x (L * t) (by positivity))
        rw [ENNReal.toReal_ofReal (by positivity),
          Real.mul_rpow hL₀.le ht.le] at h
        exact h
      have hscale : (2 * t) ^ s ≤ 16 * t ^ s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ (2 : ℝ) ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hs'
          _ = _ := by norm_num
      calc
        _ ≤ μ.real (Metric.closedBall x (L * t)) +
            1 / 32 * (∫ w, graphGaussian c (2 * t) x w ∂μ) := hcomp
        _ ≤ K * (L ^ s * t ^ s) + 1 / 32 * (D * (16 * t ^ s)) :=
          add_le_add hball (mul_le_mul_of_nonneg_left
            (hrec.trans (mul_le_mul_of_nonneg_left hscale hD.le)) (by norm_num))
        _ = _ := by unfold D; ring
  intro t ht
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / t)
    (by norm_num : (1 : ℝ) < 2)
  have hj' : 1 ≤ (2 : ℝ) ^ j * t := ((div_lt_iff₀ ht).mp hj).le
  change (∫ x, ∫ w, graphGaussian c t x w ∂μ ∂μ) ≤ _
  by_cases hi : Integrable (fun x => ∫ w, graphGaussian c t x w ∂μ) μ
  · calc
      _ ≤ ∫ _x, D * t ^ s ∂μ :=
        integral_mono hi (integrable_const _) (fun x => hinner x j t ht hj')
      _ = _ := by
        rw [integral_const, smul_eq_mul, Measure.real]
        ring
  · rw [integral_undef hi]
    positivity

private def graphSourceEnergy (b t : ℝ) (ρ : Measure (Z 4 2)) : ℝ≥0∞ :=
  ∫⁻ A in box 4 2 b, ENNReal.ofReal (SE 1 t (ρ.map (PA A))) ∂volume

private lemma graph_source_square {b K s : ℝ} (hb : 0 < b)
    (hK : 0 < K) (hs : 0 ≤ s) (hs' : s ≤ 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        Frost ρ s K → (ρ univ).toReal ≤ K →
        ∀ t : ℝ, 0 < t →
          graphSourceEnergy b t ρ ≤
            ENNReal.ofReal (C * (ρ univ).toReal * t ^ (s - 2)) := by
  obtain ⟨A, c, hA, hc, hSE⟩ :=
    lintegral_SE_le (k := 4) (m := 2) (by norm_num) (by norm_num)
      1 (by norm_num) b hb
  obtain ⟨D, hD, hg⟩ := graphGaussian_frost hc hK hs hs'
  refine ⟨(A + 1) * D, by positivity, ?_⟩
  intro ρ _ hfr hm t ht
  have hpow : t ^ (-((2 : ℕ) : ℝ)) * t ^ s = t ^ (s - 2) := by
    rw [← Real.rpow_add ht]
    congr 1
    norm_num
    <;> ring
  refine (hSE ρ t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ A * t ^ (-((2 : ℕ) : ℝ)) *
        (D * (ρ univ).toReal * t ^ s) :=
      mul_le_mul_of_nonneg_left (hg ρ hfr hm t ht) (by positivity)
    _ = A * D * (ρ univ).toReal *
        (t ^ (-((2 : ℕ) : ℝ)) * t ^ s) := by ring
    _ = A * D * (ρ univ).toReal * t ^ (s - 2) := by rw [hpow]
    _ ≤ _ := by
      gcongr
      linarith

private def emb1 (η : E 1) : E 2 :=
  WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i => η i)

private lemma continuous_emb1 : Continuous emb1 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases continuous_const (fun i => ?_) i
  exact PiLp.continuous_apply 2 _ i

private lemma norm_emb1 (η : E 1) : ‖emb1 η‖ = ‖η‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  change ‖(0 : ℝ)‖ ^ 2 + ∑ i : Fin 1, ‖η i‖ ^ 2 = ∑ i : Fin 1, ‖η i‖ ^ 2
  simp

private lemma norm_rot1 (Q : OO 1) (y : E 2) : ‖rot Q y‖ = ‖y‖ :=
  (orthIso Q).norm_map y

private lemma rot_inv_cancel1 (Q : OO 1) (y : E 2) : rot Q (rot Q⁻¹ y) = y := by
  have h := Matrix.toLpLin_mul_same (p := 2) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    ((Q⁻¹ : OO 1) : Matrix (Fin 2) (Fin 2) ℝ)
  have h1 : (Q : Matrix (Fin 2) (Fin 2) ℝ) *
      ((Q⁻¹ : OO 1) : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel Q)
  rw [h1, Matrix.toLpLin_one] at h
  exact (LinearMap.congr_fun h y).symm

private lemma inner_rot_inv_emb1 (Q : OO 1) (y : E 2) (η : E 1) :
    inner ℝ y (rot Q⁻¹ (emb1 η)) = inner ℝ (tailE (rot Q y)) η := by
  have e := (orthIso Q).inner_map_map y (rot Q⁻¹ (emb1 η))
  change inner ℝ (rot Q y) (rot Q (rot Q⁻¹ (emb1 η))) = _ at e
  rw [← e, rot_inv_cancel1, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  have e0 : inner ℝ ((rot Q y) 0) ((emb1 η) 0) = 0 := by
    change inner ℝ ((rot Q y) 0) (0 : ℝ) = 0
    exact inner_zero_right _
  rw [e0, zero_add]
  rfl

private lemma psiDyadic_rot_inv_emb1 (t : ℝ) (Q : OO 1) (η : E 1) :
    psiDyadic (t • rot Q⁻¹ (emb1 η)) = psiDyadic (t • emb1 η) := by
  have hn : ‖rot Q⁻¹ (emb1 η)‖ = ‖emb1 η‖ := norm_rot1 Q⁻¹ (emb1 η)
  have h1 : ‖t • rot Q⁻¹ (emb1 η)‖ = ‖t • emb1 η‖ := by
    rw [norm_smul, norm_smul, hn]
  have h2 : ‖(2 : ℝ) • (t • rot Q⁻¹ (emb1 η))‖ = ‖(2 : ℝ) • (t • emb1 η)‖ := by
    simp only [norm_smul, hn]
  simp only [psiDyadic, cutoff, h1, h2]

private lemma graph_rot_inv_emb1_meas :
    Measurable (fun p : OO 1 × E 1 => rot p.1⁻¹ (emb1 p.2)) := by
  change Measurable (fun p : OO 1 × E 1 =>
    (WithLp.toLp 2 (fun i : Fin 2 =>
      ∑ j : Fin 2, ((p.1⁻¹ : OO 1) : Matrix (Fin 2) (Fin 2) ℝ) i j * (emb1 p.2) j) : E 2))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i => ?_)
  simp only [Fin.sum_univ_two]
  have he0 : (fun p : OO 1 × E 1 => (emb1 p.2) 0) = fun _ => (0 : ℝ) := rfl
  have he1 : (fun p : OO 1 × E 1 => (emb1 p.2) 1) = fun p => p.2 0 := rfl
  exact (((graph_orth_inv_entry_meas i 0).comp measurable_fst).mul
    (by rw [he0]; exact measurable_const)).add
    (((graph_orth_inv_entry_meas i 1).comp measurable_fst).mul
    (by rw [he1]; exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable).comp measurable_snd))

private lemma graph_backMat_meas {X : Type*} [MeasurableSpace X]
    {Q : X → OO 1} {w : X → Mat 4 1} {B : X → E 4}
    (hQ : Measurable Q) (hw : Measurable w) (hB : Measurable B) :
    Measurable (fun x => backMat (Q x) (w x) (B x)) := by
  unfold backMat
  refine graph_rotMat_inv_meas hQ ?_
  change Measurable (fun x => fun i : Fin 2 => fun j : Fin 4 => stack (B x) (w x) i j)
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · change Measurable (fun x => (B x) j)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).measurable.comp hB
  · change Measurable (fun x => (w x) k j)
    exact ((measurable_pi_apply j).comp (measurable_pi_apply k)).comp hw

private lemma abs_psiDyadic_le_one (ξ : E 2) : |psiDyadic ξ| ≤ 1 := by
  unfold psiDyadic
  have h1 := cutoff_nonneg' ξ
  have h2 := cutoff_le_one' ξ
  have h3 := cutoff_nonneg' ((2 : ℝ) • ξ)
  have h4 := cutoff_le_one' ((2 : ℝ) • ξ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_psiDyadic_le_se_weight {t : ℝ} (ht : 0 < t) (ξ : E 2) :
    |psiDyadic (t • ξ)| ≤
      32 * (t ^ 2 * ‖ξ‖ ^ 2) ^ 2 * Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
  by_cases h1 : ‖t • ξ‖ ≤ 1 / 2
  · rw [psiDyadic_eq_zero_of_norm_le_half h1, abs_zero]
    positivity
  by_cases h2 : Real.sqrt 2 ≤ ‖t • ξ‖
  · rw [psiDyadic_eq_zero_of_sqrt_two_le_norm h2, abs_zero]
    positivity
  push_neg at h1 h2
  have hnorm : ‖t • ξ‖ = t * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hsq : t ^ 2 * ‖ξ‖ ^ 2 = ‖t • ξ‖ ^ 2 := by
    rw [hnorm]; ring
  have hlo : 1 / 4 ≤ t ^ 2 * ‖ξ‖ ^ 2 := by
    rw [hsq]; nlinarith
  have hhi : t ^ 2 * ‖ξ‖ ^ 2 ≤ 2 := by
    rw [hsq]
    have h := mul_self_le_mul_self (norm_nonneg (t • ξ)) h2.le
    rw [Real.mul_self_sqrt (by norm_num)] at h
    linarith [sq (‖t • ξ‖)]
  have hexp : 1 / 2 ≤ Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
    have h := Real.add_one_le_exp (-(4 : ℝ)⁻¹ ^ 1 * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
    linarith
  have hsq2 : 1 / 16 ≤ (t ^ 2 * ‖ξ‖ ^ 2) ^ 2 := by nlinarith
  exact (abs_psiDyadic_le_one _).trans (by nlinarith)

private lemma measurable_comp_finite_range {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {F : X → E 2 → Y} (hF : ∀ y, Measurable (fun x => F x y))
    {z : X → E 2} (hz : Measurable z) (hfin : (Set.range z).Finite) :
    Measurable (fun x => F x (z x)) := by
  intro U hU
  have heq : (fun x => F x (z x)) ⁻¹' U =
      ⋃ y ∈ hfin.toFinset, (z ⁻¹' {y} ∩ (fun x => F x y) ⁻¹' U) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff,
      Set.Finite.mem_toFinset]
    constructor
    · intro hx; exact ⟨z x, ⟨x, rfl⟩, rfl, hx⟩
    · rintro ⟨y, _, rfl, hx⟩; exact hx
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun y _ =>
    (hz (measurableSet_singleton y)).inter (hF y hU)

private lemma ennreal_cs {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * (∫⁻ x, g x ^ 2 ∂μ) := by
  set A := ∫⁻ x, f x ^ 2 ∂μ
  set B := ∫⁻ x, g x ^ 2 ∂μ
  by_cases hA0 : A = 0
  · have hfae : ∀ᵐ x ∂μ, f x ^ 2 = 0 := (lintegral_eq_zero_iff (hf.pow_const 2)).mp hA0
    have hzero : ∫⁻ x, f x * g x ∂μ = 0 := by
      refine (lintegral_eq_zero_iff (hf.mul hg)).mpr ?_
      filter_upwards [hfae] with x hx
      have hfx : f x = 0 := by
        by_contra h
        exact absurd hx (pow_ne_zero 2 h)
      simp [hfx]
    simp [hzero]
  by_cases hB0 : B = 0
  · have hgae : ∀ᵐ x ∂μ, g x ^ 2 = 0 := (lintegral_eq_zero_iff (hg.pow_const 2)).mp hB0
    have hzero : ∫⁻ x, f x * g x ∂μ = 0 := by
      refine (lintegral_eq_zero_iff (hf.mul hg)).mpr ?_
      filter_upwards [hgae] with x hx
      have hgx : g x = 0 := by
        by_contra h
        exact absurd hx (pow_ne_zero 2 h)
      simp [hgx]
    simp [hzero]
  by_cases hAt : A = ∞
  · rw [hAt, ENNReal.top_mul hB0]; exact le_top
  by_cases hBt : B = ∞
  · rw [hBt, ENNReal.mul_top hA0]; exact le_top
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hA0 hAt
  have hBr : 0 < B.toReal := ENNReal.toReal_pos hB0 hBt
  let s : ℝ := Real.sqrt (B.toReal / A.toReal)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hBr hAr)
  have hpt : ∀ x, (2 : ℝ≥0∞) * (f x * g x) ≤
      ENNReal.ofReal s * f x ^ 2 + ENNReal.ofReal s⁻¹ * g x ^ 2 := by
    intro x
    by_cases hfx : f x = ∞
    · rw [hfx]; simp [(ENNReal.ofReal_pos.mpr hs).ne']
    by_cases hgx : g x = ∞
    · rw [hgx]; simp [(ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne']
    have hf' : ENNReal.ofReal (f x).toReal = f x := ENNReal.ofReal_toReal hfx
    have hg' : ENNReal.ofReal (g x).toReal = g x := ENNReal.ofReal_toReal hgx
    rw [← hf', ← hg', ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul hs.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : 0 ≤ (Real.sqrt s * (f x).toReal - (Real.sqrt s)⁻¹ * (g x).toReal) ^ 2 :=
      sq_nonneg _
    have hexp : (Real.sqrt s * (f x).toReal - (Real.sqrt s)⁻¹ * (g x).toReal) ^ 2 =
        Real.sqrt s ^ 2 * (f x).toReal ^ 2 -
          2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * ((f x).toReal * (g x).toReal) +
          (Real.sqrt s)⁻¹ ^ 2 * (g x).toReal ^ 2 := by ring
    rw [hexp, Real.sq_sqrt hs.le, inv_pow, Real.sq_sqrt hs.le,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne', mul_one] at hsq
    linarith
  have h2 : (2 : ℝ≥0∞) * ∫⁻ x, f x * g x ∂μ ≤
      ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B := by
    calc
      (2 : ℝ≥0∞) * ∫⁻ x, f x * g x ∂μ = ∫⁻ x, (2 : ℝ≥0∞) * (f x * g x) ∂μ :=
        (lintegral_const_mul _ (hf.mul hg)).symm
      _ ≤ ∫⁻ x, (ENNReal.ofReal s * f x ^ 2 + ENNReal.ofReal s⁻¹ * g x ^ 2) ∂μ :=
        lintegral_mono hpt
      _ = ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B := by
        rw [lintegral_add_left (f := fun x => ENNReal.ofReal s * f x ^ 2)
            (measurable_const.mul (hf.pow_const 2)),
          lintegral_const_mul _ (hf.pow_const 2),
          lintegral_const_mul _ (hg.pow_const 2)]
  have hsum : ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B =
      (2 : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal)) := by
    have h1 : s * A.toReal = Real.sqrt (A.toReal * B.toReal) := by
      unfold s
      calc Real.sqrt (B.toReal / A.toReal) * A.toReal
          = Real.sqrt (B.toReal / A.toReal) * Real.sqrt (A.toReal ^ 2) := by
            rw [Real.sqrt_sq hAr.le]
        _ = Real.sqrt (B.toReal / A.toReal * A.toReal ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (A.toReal * B.toReal) := by congr 1; field_simp
    have h2' : s⁻¹ * B.toReal = Real.sqrt (A.toReal * B.toReal) := by
      unfold s
      calc (Real.sqrt (B.toReal / A.toReal))⁻¹ * B.toReal
          = Real.sqrt (A.toReal / B.toReal) * Real.sqrt (B.toReal ^ 2) := by
            rw [← Real.sqrt_inv, inv_div, Real.sqrt_sq hBr.le]
        _ = Real.sqrt (A.toReal / B.toReal * B.toReal ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (A.toReal * B.toReal) := by congr 1; field_simp
    calc ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B
        = ENNReal.ofReal s * ENNReal.ofReal A.toReal +
            ENNReal.ofReal s⁻¹ * ENNReal.ofReal B.toReal := by
          rw [ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal hBt]
      _ = ENNReal.ofReal (s * A.toReal + s⁻¹ * B.toReal) := by
          rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (2 * Real.sqrt (A.toReal * B.toReal)) := by
          congr 1; linarith
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hsum] at h2
  have hfin_int : ∫⁻ x, f x * g x ∂μ ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top (by norm_num)] at h2
    exact absurd (top_le_iff.mp h2) (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  have hle : ∫⁻ x, f x * g x ∂μ ≤ ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal)) := by
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      show ((2 : ℝ≥0∞)).toReal = 2 by norm_num] at hr
    rw [← ENNReal.ofReal_toReal hfin_int]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal))) ^ 2 :=
      pow_le_pow_left hle 2
    _ = ENNReal.ofReal (A.toReal * B.toReal) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    _ = A * B := by
      rw [ENNReal.ofReal_mul hAr.le, ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal hBt]

private lemma polar_bochner_real {C_pol : ℝ} (hCpol : 0 < C_pol)
    (hpol : ∀ f : E 2 → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E 1, ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (emb1 η)) ∂volume ∂haarO 2 =
        ENNReal.ofReal C_pol * ∫⁻ ξ : E 2, f ξ ∂volume)
    {f : E 2 → ℝ} (hf : Measurable f) (hint : Integrable f) :
    ∫ ξ : E 2, f ξ =
      C_pol⁻¹ * ∫ Q, ∫ η : E 1, ‖η‖ * f (rot Q⁻¹ (emb1 η)) ∂volume ∂haarO 2 := by
  have hrot : Measurable (fun p : OO 1 × E 1 => rot p.1⁻¹ (emb1 p.2)) :=
    graph_rot_inv_emb1_meas
  let g : OO 1 × E 1 → ℝ := fun p => ‖p.2‖ * f (rot p.1⁻¹ (emb1 p.2))
  have hg_meas : Measurable g :=
    (continuous_norm.measurable.comp measurable_snd).mul (hf.comp hrot)
  have hnorm_eq : ∫⁻ p : OO 1 × E 1, ENNReal.ofReal |g p| ∂((haarO 2).prod volume) =
      ENNReal.ofReal C_pol * ∫⁻ ξ : E 2, ENNReal.ofReal |f ξ| ∂volume := by
    rw [lintegral_prod _ (hg_meas.abs.ennreal_ofReal).aemeasurable]
    have hcongr : ∀ Q : OO 1,
        ∫⁻ η : E 1, ENNReal.ofReal |g (Q, η)| ∂volume =
          ∫⁻ η : E 1, ENNReal.ofReal ‖η‖ * ENNReal.ofReal |f (rot Q⁻¹ (emb1 η))| ∂volume := by
      intro Q
      refine lintegral_congr fun η => ?_
      change ENNReal.ofReal |‖η‖ * f (rot Q⁻¹ (emb1 η))| = _
      rw [abs_mul, abs_of_nonneg (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]
    simp_rw [hcongr]
    exact hpol (fun ξ => ENNReal.ofReal |f ξ|) hf.abs.ennreal_ofReal
  have hg_int : Integrable g ((haarO 2).prod volume) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ p : OO 1 × E 1, ‖g p‖ₑ ∂((haarO 2).prod volume) < ∞
    have hfin : (∫⁻ ξ : E 2, ENNReal.ofReal |f ξ| ∂volume) < ∞ := by
      have h0 : ∫⁻ ξ : E 2, ‖f ξ‖ₑ ∂volume < ∞ := hint.2
      simpa only [Real.eNorm_eq_ofReal_abs] using h0
    have hle : ∫⁻ p : OO 1 × E 1, ‖g p‖ₑ ∂((haarO 2).prod volume) =
        ENNReal.ofReal C_pol * ∫⁻ ξ : E 2, ENNReal.ofReal |f ξ| ∂volume := by
      simpa only [Real.eNorm_eq_ofReal_abs] using hnorm_eq
    rw [hle]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hpart : ∀ h : E 2 → ℝ, Measurable h → (∀ ξ, 0 ≤ h ξ) → Integrable h →
      ∫ Q, ∫ η : E 1, ‖η‖ * h (rot Q⁻¹ (emb1 η)) ∂volume ∂haarO 2 =
        C_pol * ∫ ξ : E 2, h ξ := by
    intro h hm h0 hi
    let gh : OO 1 × E 1 → ℝ := fun p => ‖p.2‖ * h (rot p.1⁻¹ (emb1 p.2))
    have hgh_meas : Measurable gh :=
      (continuous_norm.measurable.comp measurable_snd).mul (hm.comp hrot)
    have hgh0 : ∀ p, 0 ≤ gh p := fun p => mul_nonneg (norm_nonneg _) (h0 _)
    have hlint : ∫⁻ p : OO 1 × E 1, ENNReal.ofReal (gh p) ∂((haarO 2).prod volume) =
        ENNReal.ofReal C_pol * ∫⁻ ξ : E 2, ENNReal.ofReal (h ξ) ∂volume := by
      rw [lintegral_prod _ hgh_meas.ennreal_ofReal.aemeasurable]
      have hcongr : ∀ Q : OO 1,
          ∫⁻ η : E 1, ENNReal.ofReal (gh (Q, η)) ∂volume =
            ∫⁻ η : E 1, ENNReal.ofReal ‖η‖ * ENNReal.ofReal (h (rot Q⁻¹ (emb1 η))) ∂volume :=
        fun Q => lintegral_congr fun η => ENNReal.ofReal_mul (norm_nonneg _)
      simp_rw [hcongr]
      exact hpol (fun ξ => ENNReal.ofReal (h ξ)) hm.ennreal_ofReal
    have hgh_int : Integrable gh ((haarO 2).prod volume) := by
      refine ⟨hgh_meas.aestronglyMeasurable, ?_⟩
      change ∫⁻ p : OO 1 × E 1, ‖gh p‖ₑ ∂((haarO 2).prod volume) < ∞
      have hfin : (∫⁻ ξ : E 2, ENNReal.ofReal (h ξ) ∂volume) < ∞ := by
        have h0' : ∫⁻ ξ : E 2, ‖h ξ‖ₑ ∂volume < ∞ := hi.2
        refine lt_of_eq_of_lt ?_ h0'
        exact lintegral_congr fun ξ => (Real.eNorm_eq_ofReal (h0 ξ)).symm
      have hle : ∫⁻ p : OO 1 × E 1, ‖gh p‖ₑ ∂((haarO 2).prod volume) =
          ENNReal.ofReal C_pol * ∫⁻ ξ : E 2, ENNReal.ofReal (h ξ) ∂volume := by
        rw [← hlint]
        exact lintegral_congr fun p => Real.eNorm_eq_ofReal (hgh0 p)
      rw [hle]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    have h1 := ofReal_integral_eq_lintegral_ofReal hgh_int (ae_of_all _ hgh0)
    have h2 := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)
    have heq : ENNReal.ofReal (∫ p, gh p ∂((haarO 2).prod volume)) =
        ENNReal.ofReal (C_pol * ∫ ξ, h ξ) := by
      rw [h1, hlint, ← h2, ← ENNReal.ofReal_mul hCpol.le]
    have hnn1 : 0 ≤ ∫ p, gh p ∂((haarO 2).prod volume) := integral_nonneg hgh0
    have hnn2 : 0 ≤ C_pol * ∫ ξ, h ξ := mul_nonneg hCpol.le (integral_nonneg h0)
    have hreal := (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp heq
    rw [← integral_prod _ hgh_int]
    exact hreal
  let fp : E 2 → ℝ := fun ξ => max (f ξ) 0
  let fm : E 2 → ℝ := fun ξ => max (-f ξ) 0
  have hfp_m : Measurable fp := hf.max measurable_const
  have hfm_m : Measurable fm := hf.neg.max measurable_const
  have hfp_i : Integrable fp := hint.pos_part
  have hfm_i : Integrable fm := hint.neg.pos_part
  have hsplit_f : ∀ ξ, f ξ = fp ξ - fm ξ := fun ξ => by
    simp only [fp, fm]
    rcases le_total 0 (f ξ) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have h1 := hpart fp hfp_m (fun _ => le_max_right _ _) hfp_i
  have h2 := hpart fm hfm_m (fun _ => le_max_right _ _) hfm_i
  have hfp_g : Integrable (fun p : OO 1 × E 1 => ‖p.2‖ * fp (rot p.1⁻¹ (emb1 p.2)))
      ((haarO 2).prod volume) := by
    refine hg_int.norm.mono' ((continuous_norm.measurable.comp measurable_snd).mul
      (hfp_m.comp hrot)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hfm_g : Integrable (fun p : OO 1 × E 1 => ‖p.2‖ * fm (rot p.1⁻¹ (emb1 p.2)))
      ((haarO 2).prod volume) := by
    refine hg_int.norm.mono' ((continuous_norm.measurable.comp measurable_snd).mul
      (hfm_m.comp hrot)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hsub : ∫ Q, ∫ η : E 1, ‖η‖ * f (rot Q⁻¹ (emb1 η)) ∂volume ∂haarO 2 =
      C_pol * ∫ ξ : E 2, f ξ := by
    have he1 : (fun p : OO 1 × E 1 => g p) =
        fun p => ‖p.2‖ * fp (rot p.1⁻¹ (emb1 p.2)) - ‖p.2‖ * fm (rot p.1⁻¹ (emb1 p.2)) := by
      funext p; dsimp only [g]; rw [hsplit_f, mul_sub]
    calc
      ∫ Q, ∫ η : E 1, ‖η‖ * f (rot Q⁻¹ (emb1 η)) ∂volume ∂haarO 2
          = ∫ p, g p ∂((haarO 2).prod volume) := (integral_prod _ hg_int).symm
      _ = (∫ p, ‖p.2‖ * fp (rot p.1⁻¹ (emb1 p.2)) ∂((haarO 2).prod volume)) -
            (∫ p, ‖p.2‖ * fm (rot p.1⁻¹ (emb1 p.2)) ∂((haarO 2).prod volume)) := by
          rw [he1, integral_sub hfp_g hfm_g]
      _ = (C_pol * ∫ ξ, fp ξ) - (C_pol * ∫ ξ, fm ξ) := by
          rw [integral_prod _ hfp_g, integral_prod _ hfm_g, h1, h2]
      _ = C_pol * ∫ ξ, f ξ := by
          rw [← mul_sub, ← integral_sub hfp_i hfm_i]
          congr 1; exact integral_congr_ae (ae_of_all _ fun ξ => (hsplit_f ξ).symm)
  rw [hsub, inv_mul_cancel_left₀ hCpol.ne']

private lemma rotMat_inv_cancel41 (Q : OO 1) (A : Mat 4 2) :
    rotMat Q (rotMat Q⁻¹ A) = A := by
  unfold rotMat
  rw [← Matrix.mul_assoc]
  have h1 : (Q : Matrix (Fin 2) (Fin 2) ℝ) *
      ((Q⁻¹ : OO 1) : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel Q)
  rw [h1, Matrix.one_mul]

private lemma rotMat_cancel_inv41 (Q : OO 1) (A : Mat 4 2) :
    rotMat Q⁻¹ (rotMat Q A) = A := by
  simpa using rotMat_inv_cancel41 Q⁻¹ A

private lemma backMat_fiberMatrix (Q : OO 1) (w : Mat 4 1) (B B' : E 4) :
    fiberMatrix Q (backMat Q w B) B' = backMat Q w B' := by
  unfold fiberMatrix backMat
  rw [rotMat_inv_cancel41]
  rfl

private lemma rotMat_mem_box42 (Q : OO 1) {b : ℝ} (hb : 0 ≤ b) {A : Mat 4 2}
    (hA : A ∈ box 4 2 b) : rotMat Q A ∈ box 4 2 (2 * b) := by
  intro i l
  change |∑ r : Fin 2, (Q : Matrix (Fin 2) (Fin 2) ℝ) i r * A r l| ≤ 2 * b
  have hq : ∀ r : Fin 2, |(Q : Matrix (Fin 2) (Fin 2) ℝ) i r| ≤ 1 := by
    intro r
    have hmul : ((Q : Matrix (Fin 2) (Fin 2) ℝ) * star (Q : Matrix (Fin 2) (Fin 2) ℝ)) i i = 1 := by
      rw [Matrix.mem_unitaryGroup_iff.mp Q.2]; simp
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hmul
    have hsq : (Q : Matrix (Fin 2) (Fin 2) ℝ) i 0 ^ 2 +
        (Q : Matrix (Fin 2) (Fin 2) ℝ) i 1 ^ 2 = 1 := by
      simpa [Matrix.star_apply, sq] using hmul
    have hle : (Q : Matrix (Fin 2) (Fin 2) ℝ) i r ^ 2 ≤ 1 := by
      fin_cases r
      · change (Q : Matrix (Fin 2) (Fin 2) ℝ) i 0 ^ 2 ≤ 1
        nlinarith [sq_nonneg ((Q : Matrix (Fin 2) (Fin 2) ℝ) i 1)]
      · change (Q : Matrix (Fin 2) (Fin 2) ℝ) i 1 ^ 2 ≤ 1
        nlinarith [sq_nonneg ((Q : Matrix (Fin 2) (Fin 2) ℝ) i 0)]
    exact abs_le_of_sq_le_sq (by simpa using hle) zero_le_one
  rw [Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h0 := mul_le_mul (hq 0) (hA 0 l) (abs_nonneg _) zero_le_one
  have h1 := mul_le_mul (hq 1) (hA 1 l) (abs_nonneg _) zero_le_one
  linarith

private lemma backMat_mem_box42 (Q : OO 1) {b : ℝ} (hb : 0 ≤ b) {w : Mat 4 1} {B : E 4}
    (hw : w ∈ box 4 1 (2 * b)) (hB : ∀ i, |B i| ≤ 2 * b) :
    backMat Q w B ∈ box 4 2 (4 * b) := by
  have hst : stack B w ∈ box 4 2 (2 * b) := by
    intro i l
    refine Fin.cases ?_ (fun j => ?_) i
    · change |B l| ≤ 2 * b; exact hB l
    · change |w j l| ≤ 2 * b; exact hw j l
  have h := rotMat_mem_box42 Q⁻¹ (show 0 ≤ 2 * b by positivity) hst
  have he : 2 * (2 * b) = 4 * b := by ring
  rwa [he] at h

private lemma measurePreserving_backMat41 (Q : OO 1) :
    MeasurePreserving (fun p : E 4 × Mat 4 1 => backMat Q p.2 p.1)
      ((volume : Measure (E 4)).prod (volume : Measure (Mat 4 1)))
      (volume : Measure (Mat 4 2)) := by
  let rotEquiv : (Fin 2 → Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → Fin 4 → ℝ) :=
    { toFun := fun A => rotMat Q⁻¹ (Matrix.of A)
      invFun := fun A => rotMat Q (Matrix.of A)
      map_add' := fun A B => Matrix.mul_add _ (Matrix.of A) (Matrix.of B)
      map_smul' := fun c A => Matrix.mul_smul _ c (Matrix.of A)
      left_inv := fun A => rotMat_inv_cancel41 Q (Matrix.of A)
      right_inv := fun A => rotMat_cancel_inv41 Q (Matrix.of A) }
  have hrot : MeasurePreserving (fun A : Mat 4 2 => rotMat Q⁻¹ A) volume volume := by
    let L : (Fin 2 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → Fin 4 → ℝ) := rotEquiv.toLinearMap
    have hdet : LinearMap.det L ≠ 0 := (LinearEquiv.isUnit_det' rotEquiv).ne_zero
    let U : Set (Fin 2 → Fin 4 → ℝ) := {A | ∑ l : Fin 4, ∑ i : Fin 2, A i l ^ 2 < 1}
    have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hU0 : (volume : Measure (Fin 2 → Fin 4 → ℝ)) U ≠ 0 :=
      (hUo.measure_pos volume ⟨0, by simp [U]⟩).ne'
    have hUt : (volume : Measure (Fin 2 → Fin 4 → ℝ)) U ≠ ⊤ := by
      have hsub : U ⊆ Metric.closedBall 0 1 := by
        intro A hA
        have hA' : ∑ l : Fin 4, ∑ i : Fin 2, A i l ^ 2 < 1 := hA
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro l
        have h1 : A i l ^ 2 ≤ ∑ i : Fin 2, A i l ^ 2 :=
          Finset.single_le_sum (f := fun i => A i l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have h2 : ∑ i : Fin 2, A i l ^ 2 ≤ ∑ l : Fin 4, ∑ i : Fin 2, A i l ^ 2 :=
          Finset.single_le_sum (f := fun l => ∑ i : Fin 2, A i l ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l)
        rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
        linarith
      exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
    have hpre : L ⁻¹' U = U := by
      ext A
      have hsum : ∑ l : Fin 4, ∑ i : Fin 2, (L A) i l ^ 2 =
          ∑ l : Fin 4, ∑ i : Fin 2, A i l ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 := congrArg (fun x : ℝ => x ^ 2) (norm_rot1 Q⁻¹ (WithLp.toLp 2 fun i => A i l))
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rfl
      change ∑ l : Fin 4, ∑ i : Fin 2, (L A) i l ^ 2 < 1 ↔
        ∑ l : Fin 4, ∑ i : Fin 2, A i l ^ 2 < 1
      rw [hsum]
    have hone : ENNReal.ofReal |(LinearMap.det L)⁻¹| = 1 := by
      have h1 := Measure.addHaar_preimage_linearMap
        (volume : Measure (Fin 2 → Fin 4 → ℝ)) hdet U
      rw [hpre] at h1
      exact (ENNReal.mul_left_inj hU0 hUt).mp (h1.symm.trans (one_mul _).symm)
    have hmeas : Measurable (fun A : Mat 4 2 => rotMat Q⁻¹ A) :=
      (la_cont_rotMat continuous_const continuous_id).measurable
    refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hmeas hs]
    have h1 := Measure.addHaar_preimage_linearMap
      (volume : Measure (Fin 2 → Fin 4 → ℝ)) hdet s
    rw [hone, one_mul] at h1
    exact h1
  have hstack : MeasurePreserving (fun p : E 4 × Mat 4 1 => stack p.1 p.2)
      ((volume : Measure (E 4)).prod (volume : Measure (Mat 4 1)))
      (volume : Measure (Mat 4 2)) := by
    have h1 : MeasurePreserving (Prod.map (WithLp.ofLp : E 4 → Fin 4 → ℝ) (id : Mat 4 1 → Mat 4 1))
        ((volume : Measure (E 4)).prod (volume : Measure (Mat 4 1)))
        ((volume : Measure (Fin 4 → ℝ)).prod (volume : Measure (Mat 4 1))) :=
      (PiLp.volume_preserving_ofLp (Fin 4)).prod (MeasurePreserving.id _)
    have h2 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Fin 4 → ℝ) 0).symm
        ((volume : Measure (Fin 4 → ℝ)).prod (volume : Measure (Mat 4 1)))
        (volume : Measure (Mat 4 2)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => Fin 4 → ℝ) 0).symm
    have h5 : (fun p : E 4 × Mat 4 1 => stack p.1 p.2) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Fin 4 → ℝ) 0).symm ∘
          Prod.map (WithLp.ofLp : E 4 → Fin 4 → ℝ) (id : Mat 4 1 → Mat 4 1) := by
      funext p i l
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, stack, Prod.map]
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, stack, Prod.map]
    rw [h5]
    exact h2.comp h1
  exact hrot.comp hstack

private def charFunHyp41 (ρ : Measure (Z 4 2)) (Q : OO 1) (w : Mat 4 1) (η : E 1) : ℂ :=
  ∫ x, Complex.exp (((inner ℝ (tailE (rot Q x.2) - Matrix.toEuclideanLin w x.1) η : ℝ) : ℂ) *
    Complex.I) ∂ρ

private lemma charFun_PA_backMat41 (ρ : Measure (Z 4 2)) (Q : OO 1) (w : Mat 4 1)
    (B : E 4) (η : E 1) :
    charFun (ρ.map (PA (backMat Q w B))) (rot Q⁻¹ (emb1 η)) = charFunHyp41 ρ Q w η := by
  rw [charFun, integral_map (measurable_PA_fixed _).aemeasurable
    (show Continuous (fun x : E 2 =>
      Complex.exp ((inner ℝ x (rot Q⁻¹ (emb1 η)) : ℝ) * Complex.I)) by
        fun_prop).aestronglyMeasurable]
  unfold charFunHyp41
  congr 1; ext x
  rw [inner_rot_inv_emb1]
  have htail : tailE (rot Q (PA (backMat Q w B) x)) =
      tailE (rot Q x.2) - Matrix.toEuclideanLin w x.1 := by
    ext i
    have hPA : rot Q (PA (backMat Q w B) x) =
        rot Q x.2 - Matrix.toEuclideanLin (stack B w) x.1 := by
      unfold PA backMat rot rotMat
      rw [map_sub]
      congr 1
      have hmul := Matrix.toLpLin_mul_same (p := 2) (Q : Matrix (Fin 2) (Fin 2) ℝ)
        (((Q⁻¹ : OO 1) : Matrix (Fin 2) (Fin 2) ℝ) * stack B w)
      have h1 : (Q : Matrix (Fin 2) (Fin 2) ℝ) *
          (((Q⁻¹ : OO 1) : Matrix (Fin 2) (Fin 2) ℝ) * stack B w) = stack B w := by
        rw [← Matrix.mul_assoc, show (Q : Matrix (Fin 2) (Fin 2) ℝ) *
          ((Q⁻¹ : OO 1) : Matrix (Fin 2) (Fin 2) ℝ) = 1 from
          congrArg Subtype.val (mul_inv_cancel Q), Matrix.one_mul]
      rw [h1] at hmul
      exact (LinearMap.congr_fun hmul x.1).symm
    rw [hPA]
    change (rot Q x.2) i.succ - (Matrix.mulVec (stack B w) x.1.ofLp) i.succ =
      (tailE (rot Q x.2)) i - (Matrix.mulVec w x.1.ofLp) i
    rfl
  rw [htail]

private lemma gauss_fourier_E1 {a : ℝ} (ha : 0 < a) (u : E 1) :
    ∫ v : E 1, Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-‖u‖ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  set t : ℝ := Real.sqrt (2 * a)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hJ := J_eq_fourier (Measure.dirac u) (Measure.dirac (0 : E 1)) ht
  have hcf_u : ∀ ξ : E 1, charFun (Measure.dirac u) ξ =
      Complex.exp (((inner ℝ u ξ : ℝ) : ℂ) * Complex.I) := fun ξ => by simp [charFun]
  have hcf_0 : ∀ ξ : E 1, charFun (Measure.dirac (0 : E 1)) ξ = 1 := fun ξ => by simp [charFun]
  have hJval : J t (Measure.dirac u) (Measure.dirac (0 : E 1)) =
      t ^ (-(1 : ℝ)) * Real.exp (-‖u‖ ^ 2 / (4 * a)) := by
    simp only [J, gE, integral_dirac, sub_zero, ht2, Nat.cast_one]
    congr 2; ring
  have hexp : ∀ ξ : E 1, -(t ^ 2 * ‖ξ‖ ^ 2) / 2 = -a * ‖ξ‖ ^ 2 := fun ξ => by rw [ht2]; ring
  simp_rw [hcf_u, hcf_0, map_one, mul_one, hexp] at hJ
  rw [hJval] at hJ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmul : (2 * Real.pi) ^ ((1 : ℝ) / 2) * t ^ (-(1 : ℝ)) = Real.sqrt (Real.pi / a) := by
    rw [← Real.sqrt_eq_rpow, Real.rpow_neg ht.le, Real.rpow_one, ← div_eq_mul_inv,
      show t = Real.sqrt (2 * a) from rfl, ← Real.sqrt_div (by positivity)]
    congr 1; field_simp
  have hcancel : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add h2pi_pos]
    have : (1 : ℝ) / 2 + -((1 : ℕ) : ℝ) / 2 = 0 := by norm_num
    rw [this, Real.rpow_zero, Complex.ofReal_one]
  calc ∫ v : E 1, Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ)
      = (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            ∫ v : E 1, Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ)) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ = (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ((t ^ (-(1 : ℝ)) * Real.exp (-‖u‖ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
        rw [← hJ]
    _ = ((Real.sqrt (Real.pi / a) * Real.exp (-‖u‖ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_assoc, hmul]

private lemma gaussian_fourier_sq1 {c : ℝ} (hc : 0 < c) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (φ : X → ℂ) (hφm : Measurable φ)
    (hφb : ∀ x, ‖φ x‖ ≤ 1) (π : X → E 1) (hπm : Measurable π) :
    ∫⁻ η : E 1, ENNReal.ofReal (Real.exp (-c * ‖η‖ ^ 2) *
        ‖∫ x, φ x * Complex.exp (-((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / c)) *
        ∫⁻ x, ∫⁻ x', ENNReal.ofReal (‖φ x‖ * ‖φ x'‖ *
          Real.exp (-‖π x - π x'‖ ^ 2 / (4 * c))) ∂μ ∂μ := by
  let I : E 1 → ℂ := fun η =>
    ∫ x, φ x * Complex.exp (-((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I) ∂μ
  let K : (X × X) → E 1 → ℂ := fun q η =>
    φ q.1 * starRingEnd ℂ (φ q.2) *
      Complex.exp (((inner ℝ (π q.2 - π q.1) η : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-c * ‖η‖ ^ 2) : ℝ) : ℂ)
  have hK_norm : ∀ q η, ‖K q η‖ = ‖φ q.1‖ * ‖φ q.2‖ * Real.exp (-c * ‖η‖ ^ 2) := by
    intro q η
    simp only [K, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      RCLike.norm_conj]
    have h1 : ‖Complex.exp (((inner ℝ (π q.2 - π q.1) η : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      simpa using la_norm_e (-(inner ℝ (π q.2 - π q.1) η))
    rw [h1, mul_one]
  have hK_meas : Measurable (Function.uncurry K) := by
    have hφ1 : Measurable fun p : (X × X) × E 1 => φ p.1.1 :=
      hφm.comp (measurable_fst.comp measurable_fst)
    have hφ2 : Measurable fun p : (X × X) × E 1 => starRingEnd ℂ (φ p.1.2) :=
      Complex.continuous_conj.measurable.comp (hφm.comp (measurable_snd.comp measurable_fst))
    have hπ1 : Measurable fun p : (X × X) × E 1 => π p.1.1 :=
      hπm.comp (measurable_fst.comp measurable_fst)
    have hπ2 : Measurable fun p : (X × X) × E 1 => π p.1.2 :=
      hπm.comp (measurable_snd.comp measurable_fst)
    have hinner : Measurable fun p : (X × X) × E 1 => inner ℝ (π p.1.2 - π p.1.1) p.2 :=
      (hπ2.sub hπ1).inner measurable_snd
    have hexp1 : Measurable fun p : (X × X) × E 1 =>
        Complex.exp (((inner ℝ (π p.1.2 - π p.1.1) p.2 : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp hinner).mul measurable_const)
    have hexp2 : Measurable fun p : (X × X) × E 1 =>
        ((Real.exp (-c * ‖p.2‖ ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_snd.norm.pow_const 2)))
    exact ((hφ1.mul hφ2).mul hexp1).mul hexp2
  have hK_int : Integrable (Function.uncurry K) ((μ.prod μ).prod volume) := by
    have hdom : Integrable (fun p : (X × X) × E 1 => Real.exp (-c * ‖p.2‖ ^ 2))
        ((μ.prod μ).prod volume) := by
      simpa using (integrable_const (1 : ℝ) (μ := μ.prod μ)).mul_prod (la_gauss (m := 1) hc)
    refine hdom.mono' hK_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Function.uncurry_apply_pair, hK_norm]
    calc ‖φ p.1.1‖ * ‖φ p.1.2‖ * Real.exp (-c * ‖p.2‖ ^ 2)
        ≤ 1 * 1 * Real.exp (-c * ‖p.2‖ ^ 2) := by
          gcongr; exact hφb p.1.1; exact hφb p.1.2
      _ = Real.exp (-c * ‖p.2‖ ^ 2) := by ring
  have hslice_eta : ∀ η : E 1,
      ∫ q : X × X, K q η ∂(μ.prod μ) =
        ((Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 : ℝ) : ℂ) := by
    intro η
    have hf1 : Integrable (fun x => φ x *
        Complex.exp (-((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I)) μ := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (hφm.mul (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp (hπm.inner measurable_const)).neg.mul
            measurable_const))).aestronglyMeasurable
      · rw [norm_mul, la_norm_e, mul_one]; exact hφb x
    have hf2 : Integrable (fun x => starRingEnd ℂ (φ x) *
        Complex.exp (((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I)) μ := by
      have hconj : (fun x => starRingEnd ℂ (φ x) *
          Complex.exp (((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I)) =
          fun x => starRingEnd ℂ (φ x *
            Complex.exp (-((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I)) := by
        funext x
        rw [map_mul, ← Complex.exp_conj]
        congr 2; simp [Complex.conj_ofReal]
      rw [hconj]
      exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hf1
    have hK_fac : ∀ q : X × X, K q η =
        ((Real.exp (-c * ‖η‖ ^ 2) : ℝ) : ℂ) *
          ((φ q.1 * Complex.exp (-((inner ℝ (π q.1) η : ℝ) : ℂ) * Complex.I)) *
            (starRingEnd ℂ (φ q.2) * Complex.exp (((inner ℝ (π q.2) η : ℝ) : ℂ) * Complex.I))) := by
      intro q
      dsimp only [K]
      have hex : Complex.exp (((inner ℝ (π q.2 - π q.1) η : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-((inner ℝ (π q.1) η : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((inner ℝ (π q.2) η : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, inner_sub_left, Complex.ofReal_sub]
        congr 1; ring
      rw [hex]; ring
    simp_rw [hK_fac]
    rw [integral_const_mul, integral_prod_mul (f := fun x => φ x *
        Complex.exp (-((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I))
      (g := fun x => starRingEnd ℂ (φ x) *
        Complex.exp (((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I))]
    have hconj_int : ∫ x, starRingEnd ℂ (φ x) *
        Complex.exp (((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I) ∂μ = starRingEnd ℂ (I η) := by
      have hconj : (fun x => starRingEnd ℂ (φ x) *
          Complex.exp (((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I)) =
          fun x => starRingEnd ℂ (φ x *
            Complex.exp (-((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I)) := by
        funext x
        rw [map_mul, ← Complex.exp_conj]
        congr 2; simp [Complex.conj_ofReal]
      rw [hconj]
      exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf1
    rw [hconj_int]
    change ((Real.exp (-c * ‖η‖ ^ 2) : ℝ) : ℂ) * (I η * starRingEnd ℂ (I η)) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hslice_q : ∀ q : X × X,
      ∫ η : E 1, K q η ∂volume =
        φ q.1 * starRingEnd ℂ (φ q.2) *
          ((Real.sqrt (Real.pi / c) * Real.exp (-‖π q.2 - π q.1‖ ^ 2 / (4 * c)) : ℝ) : ℂ) := by
    intro q
    have hK_eq : (fun η => K q η) = fun η => (φ q.1 * starRingEnd ℂ (φ q.2)) *
        (Complex.exp (((inner ℝ (π q.2 - π q.1) η : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-c * ‖η‖ ^ 2) : ℝ) : ℂ)) := by
      funext η; dsimp only [K]; ring
    rw [hK_eq, integral_const_mul, gauss_fourier_E1 hc]
  have hswap := integral_integral_swap hK_int
  simp_rw [hslice_eta, hslice_q] at hswap
  have hlhs_int : Integrable (fun η : E 1 => Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2) volume := by
    have hI_bound : ∀ η, ‖I η‖ ≤ μ.real univ := by
      intro η
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_const (1 : ℝ)) (ae_of_all _ fun x => ?_)).trans_eq ?_
      · change ‖φ x * Complex.exp (-((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I)‖ ≤ 1
        rw [norm_mul, la_norm_e, mul_one]; exact hφb x
      · rw [integral_const, smul_eq_mul, mul_one]
    have hI_meas : Measurable (fun η : E 1 => Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2) := by
      have hm : StronglyMeasurable I := by
        refine StronglyMeasurable.integral_prod_right ?_
        exact (hφm.comp measurable_snd).stronglyMeasurable.mul
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              ((hπm.comp measurable_snd).inner measurable_fst)).neg.mul
              measurable_const)).stronglyMeasurable
      exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_norm.measurable.pow_const 2))).mul
        (hm.measurable.norm.pow_const 2)
    refine ((la_gauss (m := 1) hc).mul_const ((μ.real univ) ^ 2)).mono'
      hI_meas.aestronglyMeasurable (ae_of_all _ fun η => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hI_bound η) 2)
      (Real.exp_pos _).le
  have hrhs_int : Integrable (fun q : X × X => ‖φ q.1‖ * ‖φ q.2‖ *
      Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c))) (μ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun q => ?_)
    · exact (((hφm.comp measurable_fst).norm.mul (hφm.comp measurable_snd).norm).mul
        (Real.continuous_exp.measurable.comp
          ((((hπm.comp measurable_fst).sub (hπm.comp measurable_snd)).norm.pow_const 2).neg.div_const
            _))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      calc ‖φ q.1‖ * ‖φ q.2‖ * Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c))
          ≤ 1 * 1 * 1 := by
            gcongr
            · exact hφb q.1
            · exact hφb q.2
            · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        _ = 1 := by ring
  have hreal : ∫ η : E 1, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 ≤
      Real.sqrt (Real.pi / c) * ∫ q : X × X,
        ‖φ q.1‖ * ‖φ q.2‖ * Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) ∂(μ.prod μ) := by
    have h1 : ((∫ η : E 1, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 : ℝ) : ℂ) =
        ∫ q : X × X, φ q.1 * starRingEnd ℂ (φ q.2) *
          ((Real.sqrt (Real.pi / c) * Real.exp (-‖π q.2 - π q.1‖ ^ 2 / (4 * c)) : ℝ) : ℂ)
          ∂(μ.prod μ) := by
      change Complex.ofRealCLM (∫ η : E 1, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2) = _
      rw [← Complex.ofRealCLM.integral_comp_comm hlhs_int]
      exact hswap.symm
    have h2 : ∫ η : E 1, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 ≤
        ‖((∫ η : E 1, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    rw [h1] at h2
    refine h2.trans ((norm_integral_le_integral_norm _).trans ?_)
    rw [← integral_const_mul]
    refine le_of_eq (integral_congr_ae (ae_of_all _ fun q => ?_))
    dsimp only
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_sub_rev]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int (ae_of_all _ fun _ => by positivity)]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hrhs_int (ae_of_all _ fun _ => by positivity),
    lintegral_prod _ hrhs_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal]

private lemma tsum_int_gauss_bound :
    ∃ K : ℝ, 0 < K ∧
      (∑' k : ℤ, ENNReal.ofReal (Real.exp (-((max ((|k| : ℝ) - 1) 0) ^ 2 / 8)))) ≤
        ENNReal.ofReal K := by
  let f : ℤ → ℝ := fun k => Real.exp (-((max ((|k| : ℝ) - 1) 0) ^ 2 / 8))
  let g : ℕ → ℝ := fun n => Real.exp (-((max ((n : ℝ) - 1) 0) ^ 2 / 8))
  have hgn : ∀ n : ℕ, g n ≤ Real.exp (1 / 4) * (Real.exp (-(1 / 8 : ℝ))) ^ n := by
    intro n
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    by_cases hn : n = 0
    · subst hn; norm_num
    · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      rw [max_eq_left (sub_nonneg.mpr h1)]
      nlinarith
  have hlt : Real.exp (-(1 / 8 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeo : Summable (fun n : ℕ => (Real.exp (-(1 / 8 : ℝ))) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt
  have hsum_g : Summable g :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hgn (hgeo.mul_left _)
  let K₀ : ℝ := Real.exp (1 / 4) * (1 - Real.exp (-(1 / 8 : ℝ)))⁻¹
  have hK₀ : 0 < K₀ := by
    unfold K₀; have : 0 < 1 - Real.exp (-(1 / 8 : ℝ)) := sub_pos.mpr hlt; positivity
  have hg_sum : ∀ s : Finset ℕ, ∑ n ∈ s, g n ≤ K₀ := by
    intro s
    calc ∑ n ∈ s, g n ≤ ∑' n : ℕ, g n :=
          hsum_g.sum_le_tsum s (fun _ _ => (Real.exp_pos _).le)
      _ ≤ ∑' n : ℕ, Real.exp (1 / 4) * (Real.exp (-(1 / 8 : ℝ))) ^ n :=
          hsum_g.tsum_le_tsum hgn (hgeo.mul_left _)
      _ = K₀ := by
          unfold K₀; rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]
  refine ⟨2 * K₀, by positivity, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let s₁ : Finset ℤ := s.filter (fun k => 0 ≤ k)
  let s₂ : Finset ℤ := s.filter (fun k => k < 0)
  have hsplit : ∑ k ∈ s, ENNReal.ofReal (f k) =
      (∑ k ∈ s₁, ENNReal.ofReal (f k)) + (∑ k ∈ s₂, ENNReal.ofReal (f k)) := by
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hunion : s = s₁ ∪ s₂ := by
      ext k
      simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
      by_cases hk : 0 ≤ k
      · simp [hk]
      · have hk' : k < 0 := lt_of_not_ge hk
        simp [hk, hk']
    conv_lhs => rw [hunion]
    exact Finset.sum_union hdisj
  have hfk : ∀ k : ℤ, f k = g k.natAbs := fun k => by
    have habs : (|(k : ℝ)| : ℝ) = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    simp only [f, g, habs]
  have hs₁ : ∑ k ∈ s₁, ENNReal.ofReal (f k) ≤ ENNReal.ofReal K₀ := by
    have hinj : Set.InjOn Int.natAbs (s₁ : Set ℤ) := by
      intro a ha b hb hab
      have ha' : 0 ≤ a := (Finset.mem_filter.mp ha).2
      have hb' : 0 ≤ b := (Finset.mem_filter.mp hb).2
      omega
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_congr rfl fun k _ => hfk k, ← Finset.sum_image hinj]
    exact hg_sum (s₁.image Int.natAbs)
  have hs₂ : ∑ k ∈ s₂, ENNReal.ofReal (f k) ≤ ENNReal.ofReal K₀ := by
    have hinj : Set.InjOn Int.natAbs (s₂ : Set ℤ) := by
      intro a ha b hb hab
      have ha' : a < 0 := (Finset.mem_filter.mp ha).2
      have hb' : b < 0 := (Finset.mem_filter.mp hb).2
      omega
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_congr rfl fun k _ => hfk k, ← Finset.sum_image hinj]
    exact hg_sum (s₂.image Int.natAbs)
  rw [hsplit]
  calc (∑ k ∈ s₁, ENNReal.ofReal (f k)) + (∑ k ∈ s₂, ENNReal.ofReal (f k))
      ≤ ENNReal.ofReal K₀ + ENNReal.ofReal K₀ := add_le_add hs₁ hs₂
    _ = ENNReal.ofReal (2 * K₀) := by rw [← ENNReal.ofReal_add hK₀.le hK₀.le, two_mul]

set_option maxHeartbeats 3200000 in
private lemma graph_preimage_prodMk {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {V : Set (Y × Z)} {f : X → Y} {g : X → Z}
    (hV : MeasurableSet V) (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : X | (f x, g x) ∈ V} :=
  hV.preimage (hf.prodMk hg)

private lemma measurable_comp_prodMk3 {X Y₁ Y₂ Z W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSpace Z] [MeasurableSpace W]
    {g : (Y₁ × Y₂) × Z → W} {f₁ : X → Y₁} {f₂ : X → Y₂} {f₃ : X → Z}
    (hg : Measurable g) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    Measurable (fun x => g ((f₁ x, f₂ x), f₃ x)) :=
  hg.comp ((hf₁.prodMk hf₂).prodMk hf₃)

private noncomputable def backMatEquiv (Q : OO 1) : E 4 × Mat 4 1 ≃ᵐ Mat 4 2 where
  toFun := fun p => backMat Q p.2 p.1
  invFun := fun A =>
    (WithLp.toLp 2 (fun l : Fin 4 => rotMat Q A 0 l),
      Matrix.of fun (i : Fin 1) (l : Fin 4) => rotMat Q A i.succ l)
  left_inv := fun ⟨B, w⟩ => by
    apply Prod.ext
    · ext l
      change rotMat Q (backMat Q w B) 0 l = B l
      unfold backMat; rw [rotMat_inv_cancel41]; rfl
    · ext i l
      change rotMat Q (backMat Q w B) i.succ l = w i l
      unfold backMat; rw [rotMat_inv_cancel41]; fin_cases i; rfl
  right_inv := fun A => by
    change rotMat Q⁻¹ (stack (WithLp.toLp 2 (fun l : Fin 4 => rotMat Q A 0 l))
        (Matrix.of fun (i : Fin 1) (l : Fin 4) => rotMat Q A i.succ l)) = A
    have hst : stack (WithLp.toLp 2 (fun l : Fin 4 => rotMat Q A 0 l))
        (Matrix.of fun (i : Fin 1) (l : Fin 4) => rotMat Q A i.succ l) = rotMat Q A := by
      ext i l
      fin_cases i <;> rfl
    rw [hst, rotMat_cancel_inv41]
  measurable_toFun := graph_backMat_meas measurable_const measurable_snd measurable_fst
  measurable_invFun := by
    have hrot : Measurable (fun A : Mat 4 2 => rotMat Q A) :=
      graph_rotMat_meas measurable_const measurable_id
    refine Measurable.prodMk ?_ ?_
    · exact (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun l => (graph_mat_entry_meas 0 l).comp hrot)
    · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun l =>
        (graph_mat_entry_meas i.succ l).comp hrot

private lemma graph_charFun_PA_meas (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] :
    Measurable (fun q : Mat 4 2 × E 2 => charFun (ρ.map (PA q.1)) q.2) := by
  have hp : Continuous (fun q : (Mat 4 2 × E 2) × Z 4 2 => PA q.1.1 q.2) := by
    change Continuous (fun q : ((Fin 2 → Fin 4 → ℝ) × E 2) × Z 4 2 =>
      q.2.2 - (WithLp.toLp 2 (fun i : Fin 2 =>
        ∑ j : Fin 4, q.1.1 i j * q.2.1 j) : E 2))
    refine continuous_snd.snd.sub ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    change Continuous (fun q : ((Fin 2 → Fin 4 → ℝ) × E 2) × Z 4 2 =>
      ∑ j : Fin 4, q.1.1 i j * q.2.1 j)
    fun_prop
  have he : (fun q : Mat 4 2 × E 2 => charFun (ρ.map (PA q.1)) q.2) =
      fun q => ∫ x, Complex.exp ((inner ℝ (PA q.1 x) q.2 : ℝ) * Complex.I) ∂ρ := by
    funext q; unfold charFun
    exact integral_map (measurable_PA_fixed q.1).aemeasurable
      (show Continuous (fun x : E 2 =>
        Complex.exp ((inner ℝ x q.2 : ℝ) * Complex.I)) by fun_prop).aestronglyMeasurable
  rw [he]
  exact (show Continuous (fun q : (Mat 4 2 × E 2) × Z 4 2 =>
    Complex.exp ((inner ℝ (PA q.1.1 q.2) q.1.2 : ℝ) * Complex.I)) by
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (hp.inner (continuous_snd.comp continuous_fst))).mul
        continuous_const)).stronglyMeasurable.integral_prod_right.measurable

private lemma graph_fourier_terminal_source {b C_pol t : ℝ}
    (hb : 0 < b) (hCpol : 0 < C_pol) (ht : 0 < t)
    (hpol : ∀ f : E 2 → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E 1, ENNReal.ofReal ‖η‖ *
        f (rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η i))) ∂volume ∂haarO 2 =
      ENNReal.ofReal C_pol * ∫⁻ ξ, f ξ)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] :
    ∫⁻ A in box 4 2 (4 * b), ∫⁻ Q, ∫⁻ η : E 1,
        ENNReal.ofReal (‖η‖ * |psiDyadic (t • emb1 η)| *
          ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ ^ 2)
        ∂volume ∂haarO 2 ∂volume ≤
      ENNReal.ofReal (32 * C_pol) * graphSourceEnergy (4 * b) t ρ := by
  let m := (ρ univ).toReal
  unfold graphSourceEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun A => ?_
  have hmeas_xi : Measurable (fun ξ : E 2 =>
      ENNReal.ofReal (|psiDyadic (t • ξ)| * ‖charFun (ρ.map (PA A)) ξ‖ ^ 2)) := by
    have hc1 : Continuous (fun ξ : E 2 => psiDyadic (t • ξ)) := by
      simp only [psiDyadic, smul_smul]
      exact (cutoff_continuous' t).sub (cutoff_continuous' (2 * t))
    exact ENNReal.measurable_ofReal.comp
      (hc1.abs.measurable.mul ((continuous_charFun (μ := ρ.map (PA A))).norm.pow 2).measurable)
  have hpolA := hpol _ hmeas_xi
  have hcongr : ∫⁻ Q, ∫⁻ η : E 1,
      ENNReal.ofReal (‖η‖ * |psiDyadic (t • emb1 η)| *
        ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ ^ 2)
      ∂volume ∂haarO 2 =
      ∫⁻ Q, ∫⁻ η : E 1, ENNReal.ofReal ‖η‖ *
        ENNReal.ofReal (|psiDyadic (t • rot Q⁻¹ (emb1 η))| *
          ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ ^ 2) ∂volume ∂haarO 2 := by
    refine lintegral_congr fun Q => lintegral_congr fun η => ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg _), psiDyadic_rot_inv_emb1, mul_assoc]
  rw [hcongr]
  have hpolA' : ∫⁻ Q, ∫⁻ η : E 1, ENNReal.ofReal ‖η‖ *
        ENNReal.ofReal (|psiDyadic (t • rot Q⁻¹ (emb1 η))| *
          ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ ^ 2) ∂volume ∂haarO 2 =
      ENNReal.ofReal C_pol * ∫⁻ ξ : E 2,
        ENNReal.ofReal (|psiDyadic (t • ξ)| * ‖charFun (ρ.map (PA A)) ξ‖ ^ 2) ∂volume :=
    hpolA
  rw [hpolA']
  have hSE_int : Integrable (fun ξ : E 2 =>
      ‖charFun (ρ.map (PA A)) ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * 1) *
        Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) volume := by
    have hpm : (ρ.map (PA A)).real univ = m := by
      rw [Measure.real, Measure.map_apply (measurable_PA_fixed A) MeasurableSet.univ, preimage_univ]
    have hpoly : Integrable (fun ξ : E 2 =>
        (t ^ 2 * ‖ξ‖ ^ 2) ^ 2 * Real.exp (-(1 / 8 : ℝ) * (t ^ 2 * ‖ξ‖ ^ 2))) volume := by
      refine ((la_gauss (m := 2) (b := (1 / 16 : ℝ) * t ^ 2) (by positivity)).const_mul
        ((16 : ℝ) ^ 2 * 2)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      let u := (1 / 16 : ℝ) * (t ^ 2 * ‖ξ‖ ^ 2)
      have hu : 0 ≤ u := by unfold u; positivity
      have hex : u ^ 2 / 2 ≤ Real.exp u := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp u hu 2
      have h3 : u ^ 2 ≤ 2 * Real.exp u := by linarith
      have hexp1 : Real.exp (-(1 / 8 : ℝ) * (t ^ 2 * ‖ξ‖ ^ 2)) = Real.exp (-u) * Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; unfold u; ring
      have hexp2 : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hu2 : (t ^ 2 * ‖ξ‖ ^ 2) ^ 2 = (16 : ℝ) ^ 2 * u ^ 2 := by unfold u; ring
      have hexp3 : Real.exp (-u) = Real.exp (-((1 / 16 : ℝ) * t ^ 2) * ‖ξ‖ ^ 2) := by
        congr 1; unfold u; ring
      calc (t ^ 2 * ‖ξ‖ ^ 2) ^ 2 * Real.exp (-(1 / 8 : ℝ) * (t ^ 2 * ‖ξ‖ ^ 2))
          = (16 : ℝ) ^ 2 * (u ^ 2 * Real.exp (-u)) * Real.exp (-u) := by rw [hu2, hexp1]; ring
        _ ≤ (16 : ℝ) ^ 2 * ((2 * Real.exp u) * Real.exp (-u)) * Real.exp (-u) := by gcongr
        _ = (16 : ℝ) ^ 2 * 2 * Real.exp (-((1 / 16 : ℝ) * t ^ 2) * ‖ξ‖ ^ 2) := by
            rw [mul_assoc 2, hexp2, mul_one, hexp3]
    refine (hpoly.const_mul (m ^ 2)).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact ((((continuous_charFun (μ := ρ.map (PA A))).norm.pow 2).mul (by fun_prop)).mul
        (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hcf : ‖charFun (ρ.map (PA A)) ξ‖ ≤ m := by
        unfold charFun
        refine (norm_integral_le_integral_norm _).trans ?_
        simp [Complex.norm_exp, hpm]
      have hsq : ‖charFun (ρ.map (PA A)) ξ‖ ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcf 2
      have heq_e : -(4 : ℝ)⁻¹ ^ 1 * (t ^ 2 * ‖ξ‖ ^ 2) / 2 = -(1 / 8 : ℝ) * (t ^ 2 * ‖ξ‖ ^ 2) := by ring
      rw [heq_e, show 2 * 1 = 2 by rfl, mul_assoc]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
  unfold SE
  rw [ofReal_integral_eq_lintegral_ofReal hSE_int (ae_of_all _ fun _ => by positivity),
    show ENNReal.ofReal (32 * C_pol) = ENNReal.ofReal C_pol * ENNReal.ofReal 32 by
      rw [← ENNReal.ofReal_mul hCpol.le]; congr 1; ring,
    mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := abs_psiDyadic_le_se_weight ht ξ
  calc |psiDyadic (t • ξ)| * ‖charFun (ρ.map (PA A)) ξ‖ ^ 2
      ≤ (32 * (t ^ 2 * ‖ξ‖ ^ 2) ^ 2 *
          Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) *
          ‖charFun (ρ.map (PA A)) ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = _ := by ring

open Classical in
private lemma graph_fourier_terminal_bad {b C_pol D t p n a : ℝ}
    (hb : 0 < b) (hCpol : 0 < C_pol) (hD : 0 < D) (ht : 0 < t)
    (hp : 0 < p) (hp1 : p ≤ 1) (hn0 : 0 ≤ n)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (z : Mat 4 2 → E 2) (S T : Set (Mat 4 2))
    (hT : MeasurableSet T) (hTS : T ⊆ S) (hTbox : T ⊆ box 4 2 b)
    (hmass : ENNReal.ofReal p * volume S ≤ ENNReal.ofReal n)
    (Bad : Mat 4 2 → Set (OO 1))
    (hBad_meas_prod : MeasurableSet {u : Mat 4 2 × OO 1 | u.2 ∈ Bad u.1})
    (hBad_meas : ∀ A, MeasurableSet (Bad A))
    (hBad_cap : ∀ A ∈ T, haarO 2 (Bad A) ≤ ENNReal.ofReal (D * t ^ a))
    (h_eta_bound : ∫⁻ η : E 1, ENNReal.ofReal (‖η‖ * |psiDyadic (t • emb1 η)|) ∂volume ≤
      ENNReal.ofReal (4 * t ^ (-(2 : ℝ))))
    (hSource_polar :
      ∫⁻ A in box 4 2 (4 * b), ∫⁻ Q, ∫⁻ η : E 1,
          ENNReal.ofReal (‖η‖ * |psiDyadic (t • emb1 η)| *
            ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ ^ 2)
          ∂volume ∂haarO 2 ∂volume ≤
        ENNReal.ofReal (32 * C_pol) * graphSourceEnergy (4 * b) t ρ) :
    (ENNReal.ofReal p *
      ∫⁻ A in T, ∫⁻ Q in Bad A, ∫⁻ η : E 1,
        ENNReal.ofReal |‖η‖ * psiDyadic (t • emb1 η) *
          wave (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))| ∂volume ∂haarO 2 ∂volume) ^ 2 ≤
      graphSourceEnergy (4 * b) t ρ * ENNReal.ofReal (128 * C_pol * D * n * t ^ (a - 2)) := by
  let wPsi : E 1 → ℝ := fun η => psiDyadic (t • emb1 η)
  have hwPsi_cont : Continuous wPsi := by
    unfold wPsi psiDyadic; simp only [smul_smul]
    exact ((cutoff_continuous' t).comp continuous_emb1).sub
      ((cutoff_continuous' (2 * t)).comp continuous_emb1)
  let μB : Measure ((Mat 4 2 × OO 1) × E 1) :=
    ((volume.restrict T).prod (haarO 2)).prod volume
  let fB : (Mat 4 2 × OO 1) × E 1 → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (Real.sqrt (‖u.2‖ * |wPsi u.2|) *
      ‖charFun (ρ.map (PA u.1.1)) (rot u.1.2⁻¹ (emb1 u.2))‖)
  let gB : (Mat 4 2 × OO 1) × E 1 → ℝ≥0∞ := fun u =>
    {v : Mat 4 2 × OO 1 | v.2 ∈ Bad v.1}.indicator
      (fun _ => ENNReal.ofReal (p * Real.sqrt (‖u.2‖ * |wPsi u.2|))) u.1
  have hchar_meas : Measurable (fun u : (Mat 4 2 × OO 1) × E 1 =>
      charFun (ρ.map (PA u.1.1)) (rot u.1.2⁻¹ (emb1 u.2))) :=
    measurable_comp_prodMk (graph_charFun_PA_meas ρ) (measurable_fst.comp measurable_fst)
      (measurable_comp_prodMk graph_rot_inv_emb1_meas (measurable_snd.comp measurable_fst) measurable_snd)
  have hfB_meas : Measurable fB :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_sqrt.measurable.comp
        ((continuous_norm.measurable.comp measurable_snd).mul
          (hwPsi_cont.abs.measurable.comp measurable_snd))).mul hchar_meas.norm)
  have hgB_meas : Measurable gB := by
    have heq : gB = fun u : (Mat 4 2 × OO 1) × E 1 =>
        if u.1.2 ∈ Bad u.1.1 then
          ENNReal.ofReal (p * Real.sqrt (‖u.2‖ * |wPsi u.2|)) else 0 :=
      funext fun u => by by_cases hu : u.1.2 ∈ Bad u.1.1 <;> simp [gB, Set.indicator, hu]
    rw [heq]
    exact Measurable.ite (hBad_meas_prod.preimage measurable_fst)
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.continuous_sqrt.measurable.comp
          ((continuous_norm.measurable.comp measurable_snd).mul
            (hwPsi_cont.abs.measurable.comp measurable_snd)))))
      measurable_const
  have hIbad_le : ENNReal.ofReal p *
      ∫⁻ A in T, ∫⁻ Q in Bad A, ∫⁻ η : E 1,
        ENNReal.ofReal |‖η‖ * wPsi η * wave (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))|
        ∂volume ∂haarO 2 ∂volume ≤ ∫⁻ u, fB u * gB u ∂μB := by
    have hmeas_fg : Measurable (fun u : (Mat 4 2 × OO 1) × E 1 => fB u * gB u) :=
      hfB_meas.mul hgB_meas
    rw [lintegral_prod _ hmeas_fg.aemeasurable,
      lintegral_prod _ (hmeas_fg.lintegral_prod_right' (ν := volume)).aemeasurable]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun A => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (hBad_meas A)]
    refine lintegral_mono fun Q => ?_
    by_cases hQ : Q ∈ Bad A
    · rw [indicator_of_mem hQ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun η => ?_
      dsimp only [fB, gB]
      rw [indicator_of_mem (show (A, Q) ∈ {v : Mat 4 2 × OO 1 | v.2 ∈ Bad v.1} from hQ),
        ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hw : |wave (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))| ≤
          ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ := by
        unfold wave
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, phase_norm, mul_one]
      rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
      calc p * (‖η‖ * |wPsi η| * |wave (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))|)
          ≤ p * (‖η‖ * |wPsi η| * ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) hp.le
        _ = Real.sqrt (‖η‖ * |wPsi η|) * ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ *
              (p * Real.sqrt (‖η‖ * |wPsi η|)) := by
            have hsq : Real.sqrt (‖η‖ * |wPsi η|) * Real.sqrt (‖η‖ * |wPsi η|) = ‖η‖ * |wPsi η| :=
              Real.mul_self_sqrt (by positivity)
            calc p * (‖η‖ * |wPsi η| * ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖)
                = p * ((Real.sqrt (‖η‖ * |wPsi η|) * Real.sqrt (‖η‖ * |wPsi η|)) *
                    ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖) := by rw [hsq]
              _ = _ := by ring
    · rw [indicator_of_notMem hQ]; exact bot_le
  have hfB_sq : ∫⁻ u, fB u ^ 2 ∂μB ≤ ENNReal.ofReal (32 * C_pol) * graphSourceEnergy (4 * b) t ρ := by
    rw [lintegral_prod _ (hfB_meas.pow_const 2).aemeasurable,
      lintegral_prod _ ((hfB_meas.pow_const 2).lintegral_prod_right' (ν := volume)).aemeasurable]
    have hsub : T ⊆ box 4 2 (4 * b) :=
      hTbox.trans (fun A hA i l => (hA i l).trans (by linarith))
    refine (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans ?_
    refine (lintegral_mono fun A => lintegral_mono fun Q => lintegral_mono fun η => ?_).trans
      hSource_polar
    dsimp only [fB]
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have hgB_sq : ∫⁻ u, gB u ^ 2 ∂μB ≤ ENNReal.ofReal (4 * D * n * t ^ (a - 2)) := by
    rw [lintegral_prod _ (hgB_meas.pow_const 2).aemeasurable,
      lintegral_prod _ ((hgB_meas.pow_const 2).lintegral_prod_right' (ν := volume)).aemeasurable]
    have hinner : ∀ A ∈ T, ∫⁻ Q, ∫⁻ η : E 1, gB ((A, Q), η) ^ 2 ∂volume ∂haarO 2 ≤
        ENNReal.ofReal (p ^ 2 * (4 * D * t ^ (a - 2))) := by
      intro A hA
      have heqQ : ∀ Q, ∫⁻ η : E 1, gB ((A, Q), η) ^ 2 ∂volume =
          (Bad A).indicator (fun _ => ENNReal.ofReal (p ^ 2) *
            ∫⁻ η : E 1, ENNReal.ofReal (‖η‖ * |wPsi η|) ∂volume) Q := by
        intro Q
        by_cases hQ : Q ∈ Bad A
        · rw [indicator_of_mem hQ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun η => ?_
          dsimp only [gB]
          rw [indicator_of_mem (show (A, Q) ∈ {v : Mat 4 2 × OO 1 | v.2 ∈ Bad v.1} from hQ),
            ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (by positivity),
            ENNReal.ofReal_mul (sq_nonneg _)]
        · rw [indicator_of_notMem hQ]; simp [gB, hQ]
      simp_rw [heqQ]
      rw [lintegral_indicator (hBad_meas A), setLIntegral_const]
      calc ENNReal.ofReal (p ^ 2) * (∫⁻ η : E 1, ENNReal.ofReal (‖η‖ * |wPsi η|) ∂volume) *
            haarO 2 (Bad A)
          ≤ ENNReal.ofReal (p ^ 2) * ENNReal.ofReal (4 * t ^ (-(2 : ℝ))) *
              ENNReal.ofReal (D * t ^ a) :=
            mul_le_mul' (mul_le_mul' le_rfl h_eta_bound) (hBad_cap A hA)
        _ = ENNReal.ofReal (p ^ 2 * (4 * D * t ^ (a - 2))) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [show a - 2 = a + -(2 : ℝ) by ring, Real.rpow_add ht]; ring
    calc ∫⁻ A in T, ∫⁻ Q, ∫⁻ η : E 1, gB ((A, Q), η) ^ 2 ∂volume ∂haarO 2 ∂volume
        ≤ ∫⁻ _A in T, ENNReal.ofReal (p ^ 2 * (4 * D * t ^ (a - 2))) ∂volume :=
          setLIntegral_mono_ae' hT (ae_of_all _ hinner)
      _ = ENNReal.ofReal (p ^ 2 * (4 * D * t ^ (a - 2))) * volume T := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (4 * D * t ^ (a - 2)) * (ENNReal.ofReal p * volume S) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), sq, ENNReal.ofReal_mul hp.le]
          have hp_le : ENNReal.ofReal p ≤ 1 := by
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1
          calc ENNReal.ofReal p * ENNReal.ofReal p * ENNReal.ofReal (4 * D * t ^ (a - 2)) * volume T
              = ENNReal.ofReal p * (ENNReal.ofReal (4 * D * t ^ (a - 2)) * (ENNReal.ofReal p * volume T)) := by
                ring
            _ ≤ 1 * (ENNReal.ofReal (4 * D * t ^ (a - 2)) * (ENNReal.ofReal p * volume S)) :=
                mul_le_mul' hp_le (mul_le_mul' le_rfl (mul_le_mul' le_rfl (measure_mono hTS)))
            _ = _ := one_mul _
      _ ≤ ENNReal.ofReal (4 * D * t ^ (a - 2)) * ENNReal.ofReal n :=
          mul_le_mul' le_rfl hmass
      _ = ENNReal.ofReal (4 * D * n * t ^ (a - 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc _ ≤ (∫⁻ u, fB u * gB u ∂μB) ^ 2 := pow_le_pow_left' hIbad_le 2
    _ ≤ (∫⁻ u, fB u ^ 2 ∂μB) * (∫⁻ u, gB u ^ 2 ∂μB) := ennreal_cs μB hfB_meas hgB_meas
    _ ≤ (ENNReal.ofReal (32 * C_pol) * graphSourceEnergy (4 * b) t ρ) *
          ENNReal.ofReal (4 * D * n * t ^ (a - 2)) := mul_le_mul' hfB_sq hgB_sq
    _ = graphSourceEnergy (4 * b) t ρ * ENNReal.ofReal (128 * C_pol * D * n * t ^ (a - 2)) := by
        rw [mul_comm (ENNReal.ofReal (32 * C_pol)), mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

open Classical in
private lemma graph_fourier_terminal_good_Q {b t d p : ℝ}
    (hb : 0 < b) (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (z : Mat 4 2 → E 2) (S T : Set (Mat 4 2))
    (hz : Measurable z) (hfin : (Set.range z).Finite)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hTbox : T ⊆ box 4 2 b)
    (hTfin : volume T ≠ ∞)
    (sgn : Mat 4 2 → ℝ) (hsgn_meas : Measurable sgn) (hsgn_abs : ∀ A, |sgn A| = 1)
    (h_eta_int : Integrable (fun η : E 1 => ‖η‖ * |psiDyadic (t • emb1 η)|) volume)
    (Q : OO 1) :
    let wPsi : E 1 → ℝ := fun η => psiDyadic (t • emb1 η)
    let Fkern : Mat 4 2 → OO 1 → E 1 → ℝ := fun A Q' η =>
      ‖η‖ * wPsi η * wave (ρ.map (PA A)) (z A) (rot Q'⁻¹ (emb1 η))
    let Good : Mat 4 2 → Set (OO 1) := fun A => {Q' | graphWindow z S p (d * t) A Q' ≤ 1}
    let boxW : Set (Mat 4 1) := box 4 1 (2 * b)
    let boxB : Set (E 4) := {B : E 4 | ∀ i : Fin 4, |B i| ≤ 2 * b}
    let Phi : Mat 4 1 → E 1 → ℂ := fun w η =>
      ∫ B in boxB, (if backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B) then
        ((sgn (backMat Q w B) : ℝ) : ℂ) *
          Complex.exp (-((inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I)
        else 0) ∂volume
    |∫ A in T, (if Q ∈ Good A then ∫ η : E 1, sgn A * Fkern A Q η ∂volume else 0) ∂volume| ≤
      ∫ w in boxW, ∫ η : E 1, ‖η‖ * |wPsi η| * ‖charFunHyp41 ρ Q w η‖ * ‖Phi w η‖ ∂volume := by
  intro wPsi Fkern Good boxW boxB Phi
  let m := (ρ univ).toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  let volB : ℝ := (4 * b) ^ 4
  have hvolB : 0 < volB := by unfold volB; positivity
  have hwPsi_cont : Continuous wPsi := by
    unfold wPsi psiDyadic; simp only [smul_smul]
    exact ((cutoff_continuous' t).comp continuous_emb1).sub
      ((cutoff_continuous' (2 * t)).comp continuous_emb1)
  have hboxW_meas : MeasurableSet boxW := by
    change MeasurableSet {w : Fin 1 → Fin 4 → ℝ | ∀ i j, |w i j| ≤ 2 * b}
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (isClosed_le (((continuous_apply j).comp (continuous_apply i)).abs) continuous_const).measurableSet
  have hboxB_meas : MeasurableSet boxB := by
    have he : boxB = ⋂ i : Fin 4, {B : E 4 | |B i| ≤ 2 * b} := by ext B; simp [boxB]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le ((PiLp.continuous_apply 2 _ i).abs) continuous_const).measurableSet
  have hvol_boxB : (volume : Measure (E 4)) boxB = ENNReal.ofReal volB := by
    have hpre : boxB = (WithLp.ofLp : E 4 → Fin 4 → ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin 4 => Set.Icc (-(2 * b)) (2 * b)) := by
      ext B; simp only [boxB, mem_setOf_eq, mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
      exact ⟨fun h i => abs_le.mp (h i), fun h i => abs_le.mpr (h i)⟩
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
    rw [← ENNReal.ofReal_pow (by linarith)]
    congr 1; unfold volB; ring
  have hGood_meas_prod : MeasurableSet {u : Mat 4 2 × OO 1 | u.2 ∈ Good u.1} :=
    measurableSet_le (graphWindow_measurable hz hS p (d * t)) measurable_const
  have hGood_Q : MeasurableSet {A : Mat 4 2 | Q ∈ Good A} :=
    measurableSet_le (measurable_comp_prodMk (graphWindow_measurable hz hS p (d * t))
      measurable_id measurable_const) measurable_const
  have hFkern_bound : ∀ A η, |Fkern A Q η| ≤ m * (‖η‖ * |wPsi η|) := by
    intro A η; dsimp only [Fkern]
    rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hpm : (ρ.map (PA A)).real univ = m := by
      rw [Measure.real, Measure.map_apply (measurable_PA_fixed A) MeasurableSet.univ, preimage_univ]
    have hw := (wave_bound (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))).trans_eq hpm
    calc ‖η‖ * |wPsi η| * |wave (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))|
        ≤ ‖η‖ * |wPsi η| * m := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = m * (‖η‖ * |wPsi η|) := by ring
  have hfkQ_joint : Measurable (fun q : Mat 4 2 × E 1 => Fkern q.1 Q q.2) := by
    have hrotQ : Measurable (fun q : Mat 4 2 × E 1 => rot Q⁻¹ (emb1 q.2)) :=
      (la_cont_rot continuous_const continuous_emb1).measurable.comp measurable_snd
    have hchar := graph_charFun_PA_meas ρ
    have hwave_y : ∀ y : E 2, Measurable (fun q : Mat 4 2 × E 1 =>
        wave (ρ.map (PA q.1)) y (rot Q⁻¹ (emb1 q.2))) := fun y => by
      have hph : Continuous (fun ξ : E 2 => phase y ξ) := by unfold phase; fun_prop
      exact Complex.continuous_re.measurable.comp
        ((measurable_comp_prodMk hchar measurable_fst hrotQ).mul (hph.measurable.comp hrotQ))
    have hwave : Measurable (fun q : Mat 4 2 × E 1 =>
        wave (ρ.map (PA q.1)) (z q.1) (rot Q⁻¹ (emb1 q.2))) :=
      measurable_comp_finite_range hwave_y (hz.comp measurable_fst)
        (hfin.subset (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, rfl⟩))
    exact ((continuous_norm.measurable.comp measurable_snd).mul
      (hwPsi_cont.measurable.comp measurable_snd)).mul hwave
  haveI : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact hTfin.lt_top⟩
  let gQ : Mat 4 2 → E 1 → ℝ := fun A η =>
    if A ∈ T ∧ Q ∈ Good A then sgn A * Fkern A Q η else 0
  have hgQ_int : Integrable (Function.uncurry gQ) ((volume : Measure (Mat 4 2)).prod volume) := by
    have hdom : Integrable (fun q : Mat 4 2 × E 1 =>
        T.indicator (fun _ => m * (‖q.2‖ * |wPsi q.2|)) q.1)
        ((volume : Measure (Mat 4 2)).prod volume) := by
      have h1 : Integrable (T.indicator (fun _ : Mat 4 2 => (1 : ℝ))) volume := by
        rw [integrable_indicator_iff hT]; exact integrable_const (1 : ℝ)
      refine (h1.mul_prod (h_eta_int.const_mul m)).congr (ae_of_all _ fun q => ?_)
      dsimp only
      by_cases hq : q.1 ∈ T
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, one_mul]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, zero_mul]
    have hmeas : Measurable (Function.uncurry gQ) :=
      Measurable.ite
        ((hT.preimage measurable_fst).inter (hGood_Q.preimage measurable_fst))
        ((hsgn_meas.comp measurable_fst).mul hfkQ_joint) measurable_const
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    dsimp only [Function.uncurry, gQ]
    by_cases h1 : q.1 ∈ T
    · rw [indicator_of_mem h1]
      by_cases h2 : Q ∈ Good q.1
      · simp only [h1, h2, and_self, ite_true, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul]
        exact hFkern_bound q.1 q.2
      · simp [h1, h2]; positivity
    · rw [indicator_of_notMem h1]; simp [h1]
  have heq_A : ∫ A in T, (if Q ∈ Good A then ∫ η : E 1, sgn A * Fkern A Q η ∂volume else 0) ∂volume =
      ∫ A : Mat 4 2, ∫ η : E 1, gQ A η ∂volume := by
    rw [← integral_indicator hT]
    refine integral_congr_ae (ae_of_all _ fun A => ?_)
    by_cases h1 : A ∈ T
    · rw [indicator_of_mem h1]
      by_cases h2 : Q ∈ Good A <;> simp [gQ, h1, h2]
    · rw [indicator_of_notMem h1]; simp [gQ, h1]
  rw [heq_A, integral_integral_swap hgQ_int]
  have hch : ∀ η : E 1, ∫ A : Mat 4 2, gQ A η ∂volume =
      ∫ w in boxW, ‖η‖ * wPsi η * (charFunHyp41 ρ Q w η * Phi w η).re ∂volume := by
    intro η
    have hmp := measurePreserving_backMat41 Q
    have hη_int : Integrable (fun A : Mat 4 2 => gQ A η) volume := by
      have h1 : Integrable (T.indicator (fun _ : Mat 4 2 => m * (‖η‖ * |wPsi η|))) volume := by
        rw [integrable_indicator_iff hT]; exact integrable_const _
      refine h1.mono' ?_ (ae_of_all _ fun A => ?_)
      · have hfkA : Measurable (fun A : Mat 4 2 => Fkern A Q η) :=
          measurable_comp_prodMk hfkQ_joint measurable_id measurable_const
        exact (Measurable.ite (hT.inter hGood_Q)
          (hsgn_meas.mul hfkA) measurable_const).aestronglyMeasurable
      · dsimp only [gQ]
        by_cases hA : A ∈ T
        · rw [indicator_of_mem hA]
          by_cases hG : Q ∈ Good A
          · simp only [hA, hG, and_self, ite_true, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul]
            exact hFkern_bound A η
          · simp [hA, hG]; positivity
        · rw [indicator_of_notMem hA]; simp [hA]
    rw [← hmp.integral_comp (backMatEquiv Q).measurableEmbedding (fun A => gQ A η)]
    have hprod_int : Integrable (fun p : E 4 × Mat 4 1 => gQ (backMat Q p.2 p.1) η)
        ((volume : Measure (E 4)).prod volume) :=
      hmp.integrable_comp_of_integrable hη_int
    rw [integral_prod_symm _ hprod_int]
    have hsuppW : ∀ w ∉ boxW, ∫ B : E 4, gQ (backMat Q w B) η ∂volume = 0 := by
      intro w hw
      refine integral_eq_zero_of_ae (ae_of_all _ fun B => ?_)
      have hnotT : backMat Q w B ∉ T := by
        intro hmem
        have hrotB := rotMat_mem_box42 Q hb.le (hTbox hmem)
        apply hw; intro i l
        have he : w i l = rotMat Q (backMat Q w B) i.succ l := by
          unfold backMat; rw [rotMat_inv_cancel41]; fin_cases i; rfl
        rw [he]; exact hrotB i.succ l
      simp [gQ, hnotT]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppW]
    refine setIntegral_congr_fun hboxW_meas fun w _ => ?_
    have hsuppB : ∀ B ∉ boxB, gQ (backMat Q w B) η = 0 := by
      intro B hB
      have hnotT : backMat Q w B ∉ T := by
        intro hmem
        have hrotB := rotMat_mem_box42 Q hb.le (hTbox hmem)
        apply hB; intro l
        have he : B l = rotMat Q (backMat Q w B) 0 l := by
          unfold backMat; rw [rotMat_inv_cancel41]; rfl
        rw [he]; exact hrotB 0 l
      simp [gQ, hnotT]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppB]
    have hre : ∀ B : E 4, gQ (backMat Q w B) η =
        ‖η‖ * wPsi η * (charFunHyp41 ρ Q w η *
          (if backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B) then
            ((sgn (backMat Q w B) : ℝ) : ℂ) *
              Complex.exp (-((inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I)
          else 0)).re := by
      intro B; dsimp only [gQ, Fkern]
      by_cases hcond : backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B)
      · rw [if_pos hcond, if_pos hcond]
        rw [← charFun_PA_backMat41 ρ Q w B η]
        unfold wave phase
        rw [inner_rot_inv_emb1, mul_left_comm (charFun _ _)]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      · simp [hcond]
    simp_rw [hre]
    rw [integral_const_mul]
    congr 1
    have hPhi_int : Integrable (fun B : E 4 =>
        if backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B) then
          ((sgn (backMat Q w B) : ℝ) : ℂ) *
            Complex.exp (-((inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I)
        else 0) (volume.restrict boxB) := by
      haveI : IsFiniteMeasure (volume.restrict boxB) :=
        ⟨by rw [Measure.restrict_apply_univ, hvol_boxB]; exact ENNReal.ofReal_lt_top⟩
      have hbm : Measurable (fun B : E 4 => backMat Q w B) :=
        graph_backMat_meas measurable_const measurable_const measurable_id
      have hsetB : MeasurableSet {B : E 4 | backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B)} :=
        (hbm hT).inter (hbm hGood_Q)
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun B => ?_)
      · refine (Measurable.ite hsetB ?_ measurable_const).aestronglyMeasurable
        have htailB : Measurable (fun B : E 4 => tailE (j := 1) (rot (j := 1) Q (z (backMat Q w B)))) :=
          measurable_comp_prodMk graph_tail_measurable measurable_const (hz.comp hbm)
        exact (Complex.continuous_ofReal.measurable.comp (hsgn_meas.comp hbm)).mul
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              (htailB.inner measurable_const)).neg.mul measurable_const))
      · by_cases hcond : backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B)
        · rw [if_pos hcond, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsgn_abs, one_mul,
            show -((inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I =
              ((-inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        · simp [hcond]
    dsimp only [Phi]
    rw [← integral_const_mul]
    exact Complex.reCLM.integral_comp_comm (hPhi_int.const_mul (charFunHyp41 ρ Q w η))
  simp_rw [hch]
  have hboxW_fin : (volume : Measure (Mat 4 1)) boxW < ∞ := by
    change (volume : Measure (Fin 1 → Fin 4 → ℝ)) {w | ∀ i j, |w i j| ≤ 2 * b} < ∞
    have hsub : {w : Fin 1 → Fin 4 → ℝ | ∀ i j, |w i j| ≤ 2 * b} ⊆
        Icc (fun _ _ => -(2 * b)) (fun _ _ => 2 * b) :=
      fun w hw => ⟨fun i j => (abs_le.mp (hw i j)).1, fun i j => (abs_le.mp (hw i j)).2⟩
    exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top
  haveI : IsFiniteMeasure ((volume : Measure (Mat 4 1)).restrict boxW) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hboxW_fin⟩
  have hPhi_meas_Q : Measurable (fun p : E 1 × Mat 4 1 => Phi p.2 p.1) := by
    have hbm : Measurable (fun q : (E 1 × Mat 4 1) × E 4 => backMat Q q.1.2 q.2) :=
      graph_backMat_meas measurable_const (measurable_snd.comp measurable_fst) measurable_snd
    have htail_m : Measurable (fun q : (E 1 × Mat 4 1) × E 4 =>
        tailE (j := 1) (rot (j := 1) Q (z (backMat Q q.1.2 q.2)))) :=
      measurable_comp_prodMk graph_tail_measurable measurable_const (hz.comp hbm)
    have hval : Measurable (fun q : (E 1 × Mat 4 1) × E 4 =>
        if backMat Q q.1.2 q.2 ∈ T ∧ Q ∈ Good (backMat Q q.1.2 q.2) then
          ((sgn (backMat Q q.1.2 q.2) : ℝ) : ℂ) *
            Complex.exp (-((inner ℝ (tailE (rot Q (z (backMat Q q.1.2 q.2)))) q.1.1 : ℝ) : ℂ) * Complex.I)
        else 0) :=
      Measurable.ite ((hbm hT).inter (hbm hGood_Q))
        ((Complex.continuous_ofReal.measurable.comp (hsgn_meas.comp hbm)).mul
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              (htail_m.inner (measurable_fst.comp measurable_fst))).neg.mul measurable_const)))
        measurable_const
    exact hval.stronglyMeasurable.integral_prod_right.measurable
  have hPhi_bd : ∀ w η, ‖Phi w η‖ ≤ volB := by
    intro w η
    haveI : IsFiniteMeasure (volume.restrict boxB) :=
      ⟨by rw [Measure.restrict_apply_univ, hvol_boxB]; exact ENNReal.ofReal_lt_top⟩
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun B => ?_)).trans_eq ?_
    · dsimp only
      by_cases hcond : backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B)
      · rw [if_pos hcond, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsgn_abs, one_mul,
          show -((inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I =
            ((-inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      · simp [hcond]
    · rw [integral_const, smul_eq_mul, mul_one, Measure.real,
        Measure.restrict_apply_univ, hvol_boxB, ENNReal.toReal_ofReal hvolB.le]
  have hcf_bd : ∀ w η, ‖charFunHyp41 ρ Q w η‖ ≤ m := by
    intro w η; unfold charFunHyp41
    refine (norm_integral_le_integral_norm _).trans ?_
    simp [Complex.norm_exp, m, Measure.real]
  have hcf_meas_w : Measurable (fun p : E 1 × Mat 4 1 => charFunHyp41 ρ Q p.2 p.1) := by
    have hc : Continuous (fun p : (E 1 × Mat 4 1) × Z 4 2 =>
        Complex.exp (((inner ℝ (tailE (rot Q p.2.2) - Matrix.toEuclideanLin p.1.2 p.2.1)
          p.1.1 : ℝ) : ℂ) * Complex.I)) := by
      have h1 : Continuous (fun p : (E 1 × Mat 4 1) × Z 4 2 =>
          tailE (rot Q p.2.2) - Matrix.toEuclideanLin p.1.2 p.2.1) :=
        (la_cont_tail (la_cont_rot continuous_const (continuous_snd.comp continuous_snd))).sub
          (la_cont_lin (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_snd))
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (h1.inner (continuous_fst.comp continuous_fst))).mul
          continuous_const)
    exact hc.stronglyMeasurable.integral_prod_right.measurable
  have hInt_maj : Integrable (fun p : E 1 × Mat 4 1 =>
      ‖p.1‖ * |wPsi p.1| * ‖charFunHyp41 ρ Q p.2 p.1‖ * ‖Phi p.2 p.1‖)
      (volume.prod (volume.restrict boxW)) := by
    have hdom : Integrable (fun p : E 1 × Mat 4 1 => (‖p.1‖ * |wPsi p.1|) * (m * volB))
        (volume.prod (volume.restrict boxW)) :=
      h_eta_int.mul_prod (integrable_const (m * volB))
    refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((((continuous_norm.measurable.comp measurable_fst).mul
        (hwPsi_cont.abs.measurable.comp measurable_fst)).mul hcf_meas_w.norm).mul
        hPhi_meas_Q.norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      calc ‖p.1‖ * |wPsi p.1| * ‖charFunHyp41 ρ Q p.2 p.1‖ * ‖Phi p.2 p.1‖
          = (‖p.1‖ * |wPsi p.1|) * (‖charFunHyp41 ρ Q p.2 p.1‖ * ‖Phi p.2 p.1‖) := by ring
        _ ≤ (‖p.1‖ * |wPsi p.1|) * (m * volB) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hcf_bd p.2 p.1) (hPhi_bd p.2 p.1)
              (norm_nonneg _) hm0) (by positivity)
  calc |∫ η : E 1, ∫ w in boxW, ‖η‖ * wPsi η * (charFunHyp41 ρ Q w η * Phi w η).re|
      ≤ ∫ η : E 1, |∫ w in boxW, ‖η‖ * wPsi η * (charFunHyp41 ρ Q w η * Phi w η).re| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ η : E 1, ∫ w in boxW, ‖η‖ * |wPsi η| * ‖charFunHyp41 ρ Q w η‖ * ‖Phi w η‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          hInt_maj.integral_prod_left (ae_of_all _ fun η => ?_)
        refine abs_integral_le_integral_abs.trans ?_
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (by
            have h1 : Integrable (fun w : Mat 4 1 => (‖η‖ * |wPsi η|) * (m * volB))
                (volume.restrict boxW) := integrable_const _
            refine h1.mono' ?_ (ae_of_all _ fun w => ?_)
            · exact ((measurable_const.mul
                (measurable_comp_prodMk hcf_meas_w measurable_const measurable_id).norm).mul
                (measurable_comp_prodMk hPhi_meas_Q measurable_const measurable_id).norm).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (by positivity)]
              calc ‖η‖ * |wPsi η| * ‖charFunHyp41 ρ Q w η‖ * ‖Phi w η‖
                  = (‖η‖ * |wPsi η|) * (‖charFunHyp41 ρ Q w η‖ * ‖Phi w η‖) := by ring
                _ ≤ (‖η‖ * |wPsi η|) * (m * volB) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul (hcf_bd w η) (hPhi_bd w η)
                      (norm_nonneg _) hm0) (by positivity))
          (ae_of_all _ fun w => ?_)
        dsimp only
        rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), mul_assoc (‖η‖ * |wPsi η|)]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (abs_nonneg _))
        exact (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
    _ = ∫ w in boxW, ∫ η : E 1, ‖η‖ * |wPsi η| * ‖charFunHyp41 ρ Q w η‖ * ‖Phi w η‖ :=
        integral_integral_swap hInt_maj

open Classical in
private lemma graph_fourier_terminal_good_gG {b d D K_int t p n a : ℝ}
    (hb : 0 < b) (hd : 1 ≤ d) (hD : 0 < D) (hKint : 0 < K_int)
    (ht : 0 < t) (hp : 0 < p) (hn0 : 0 ≤ n)
    (htsum : (∑' k : ℤ, ENNReal.ofReal (Real.exp (-((max ((|k| : ℝ) - 1) 0) ^ 2 / 8)))) ≤
      ENNReal.ofReal K_int)
    (z : Mat 4 2 → E 2) (S T : Set (Mat 4 2))
    (hz : Measurable z) (hS : MeasurableSet S) (hT : MeasurableSet T) (hTS : T ⊆ S)
    (hmass : ENNReal.ofReal p * volume S ≤ ENNReal.ofReal n)
    (hcap : ∀ A ∈ T, graphCap z S p (d * t) 1 A ≤ ENNReal.ofReal (D * t ^ a))
    (sgn : Mat 4 2 → ℝ) (hsgn_meas : Measurable sgn) (hsgn_abs : ∀ A, |sgn A| = 1) :
    let wPsi : E 1 → ℝ := fun η => psiDyadic (t • emb1 η)
    let Good : Mat 4 2 → Set (OO 1) := fun A => {Q' | graphWindow z S p (d * t) A Q' ≤ 1}
    let boxW : Set (Mat 4 1) := box 4 1 (2 * b)
    let boxB : Set (E 4) := {B : E 4 | ∀ i : Fin 4, |B i| ≤ 2 * b}
    let Phi : OO 1 → Mat 4 1 → E 1 → ℂ := fun Q w η =>
      ∫ B in boxB, (if backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B) then
        ((sgn (backMat Q w B) : ℝ) : ℂ) *
          Complex.exp (-((inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I)
        else 0) ∂volume
    ∫⁻ Q, ∫⁻ w in boxW, ∫⁻ η : E 1,
        ENNReal.ofReal (p * Real.sqrt (‖η‖ * |wPsi η|) * ‖Phi Q w η‖) ^ 2
        ∂volume ∂volume ∂haarO 2 ≤
      ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * D * n * t ^ (a - 2)) := by
  intro wPsi Good boxW boxB Phi
  let volB : ℝ := (4 * b) ^ 4
  have hvolB : 0 < volB := by unfold volB; positivity
  have hwPsi_zero : ∀ η : E 1, Real.sqrt 2 / t ≤ ‖η‖ → wPsi η = 0 := by
    intro η hη
    apply psiDyadic_eq_zero_of_sqrt_two_le_norm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_emb1]
    exact (div_le_iff₀' ht).mp hη
  have hboxB_meas : MeasurableSet boxB := by
    have he : boxB = ⋂ i : Fin 4, {B : E 4 | |B i| ≤ 2 * b} := by ext B; simp [boxB]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le ((PiLp.continuous_apply 2 _ i).abs) continuous_const).measurableSet
  have hvol_boxB : (volume : Measure (E 4)) boxB = ENNReal.ofReal volB := by
    have hpre : boxB = (WithLp.ofLp : E 4 → Fin 4 → ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin 4 => Set.Icc (-(2 * b)) (2 * b)) := by
      ext B; simp only [boxB, mem_setOf_eq, mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
      exact ⟨fun h i => abs_le.mp (h i), fun h i => abs_le.mpr (h i)⟩
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
    rw [← ENNReal.ofReal_pow (by linarith)]
    congr 1; unfold volB; ring
  have hpsi_gauss : ∀ η : E 1,
      ‖η‖ * |wPsi η| ≤ 2 * t⁻¹ * Real.exp 1 * Real.exp (-(t ^ 2 / 2) * ‖η‖ ^ 2) := by
    intro η
    by_cases hη : Real.sqrt 2 / t ≤ ‖η‖
    · rw [hwPsi_zero η hη, abs_zero, mul_zero]; positivity
    push_neg at hη
    have h1 : ‖η‖ ≤ 2 * t⁻¹ := by
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc ‖η‖ ≤ Real.sqrt 2 / t := hη.le
        _ ≤ 2 / t := div_le_div_of_nonneg_right hs2 ht.le
        _ = 2 * t⁻¹ := div_eq_mul_inv _ _
    have h2 : (t ^ 2 / 2) * ‖η‖ ^ 2 ≤ 1 := by
      have hsq : ‖η‖ ^ 2 ≤ 2 / t ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hη.le 2
        rw [div_pow, Real.sq_sqrt (by norm_num)] at this; exact this
      calc (t ^ 2 / 2) * ‖η‖ ^ 2 ≤ (t ^ 2 / 2) * (2 / t ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 1 := by field_simp
    have h3 : 1 ≤ Real.exp 1 * Real.exp (-(t ^ 2 / 2) * ‖η‖ ^ 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
    calc ‖η‖ * |wPsi η| ≤ 2 * t⁻¹ * 1 :=
          mul_le_mul h1 (abs_psiDyadic_le_one _) (abs_nonneg _) (by positivity)
      _ ≤ 2 * t⁻¹ * (Real.exp 1 * Real.exp (-(t ^ 2 / 2) * ‖η‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hQw_bound : ∀ (Q : OO 1) (w : Mat 4 1),
      ∫⁻ η : E 1, ENNReal.ofReal (p * Real.sqrt (‖η‖ * |wPsi η|) * ‖Phi Q w η‖) ^ 2 ∂volume ≤
        ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * t ^ (-(2 : ℝ))) *
          (ENNReal.ofReal p * ∫⁻ B in boxB,
            {B : E 4 | backMat Q w B ∈ T}.indicator
              (fun B => min (graphWindow z S p (d * t) (backMat Q w B) Q) 1) B ∂volume) := by
    intro Q w
    haveI : IsFiniteMeasure (volume.restrict boxB) :=
      ⟨by rw [Measure.restrict_apply_univ, hvol_boxB]; exact ENNReal.ofReal_lt_top⟩
    let Egood : Set (E 4) := {B : E 4 | backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B)}
    have hbm : Measurable (fun B : E 4 => backMat Q w B) :=
      graph_backMat_meas measurable_const measurable_const measurable_id
    have hGood_Q : MeasurableSet {A : Mat 4 2 | Q ∈ Good A} :=
      measurableSet_le (measurable_comp_prodMk (graphWindow_measurable hz hS p (d * t))
        measurable_id measurable_const) measurable_const
    have hEgood_meas : MeasurableSet Egood := (hbm hT).inter (hbm hGood_Q)
    let φw : E 4 → ℂ := fun B =>
      if B ∈ Egood then ((sgn (backMat Q w B) : ℝ) : ℂ) else 0
    let πw : E 4 → E 1 := fun B => tailE (rot Q (z (backMat Q w B)))
    have hφw_meas : Measurable φw :=
      Measurable.ite hEgood_meas
        (Complex.continuous_ofReal.measurable.comp (hsgn_meas.comp hbm)) measurable_const
    have hφw_le : ∀ B, ‖φw B‖ ≤ 1 := fun B => by
      dsimp only [φw]; split_ifs
      · simp [Complex.norm_real, hsgn_abs]
      · simp
    have hπw_meas : Measurable πw :=
      measurable_comp_prodMk graph_tail_measurable measurable_const (hz.comp hbm)
    have hPhi_eq : ∀ η : E 1, Phi Q w η =
        ∫ B in boxB, φw B * Complex.exp (-((inner ℝ (πw B) η : ℝ) : ℂ) * Complex.I) ∂volume := by
      intro η; refine setIntegral_congr_fun hboxB_meas fun B _ => ?_
      by_cases hB : backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B) <;> simp [φw, Egood, πw, hB]
    have h1 : ∫⁻ η : E 1, ENNReal.ofReal (p * Real.sqrt (‖η‖ * |wPsi η|) * ‖Phi Q w η‖) ^ 2 ∂volume ≤
        ENNReal.ofReal (p ^ 2 * (2 * t⁻¹ * Real.exp 1)) *
          ∫⁻ η : E 1, ENNReal.ofReal (Real.exp (-(t ^ 2 / 2) * ‖η‖ ^ 2) *
            ‖∫ B in boxB, φw B *
              Complex.exp (-((inner ℝ (πw B) η : ℝ) : ℂ) * Complex.I) ∂volume‖ ^ 2) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun η => ?_
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← hPhi_eq η]
      apply ENNReal.ofReal_le_ofReal
      have hsq : (p * Real.sqrt (‖η‖ * |wPsi η|) * ‖Phi Q w η‖) ^ 2 =
          p ^ 2 * (‖η‖ * |wPsi η|) * ‖Phi Q w η‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      rw [hsq]
      calc p ^ 2 * (‖η‖ * |wPsi η|) * ‖Phi Q w η‖ ^ 2
          ≤ p ^ 2 * (2 * t⁻¹ * Real.exp 1 * Real.exp (-(t ^ 2 / 2) * ‖η‖ ^ 2)) * ‖Phi Q w η‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpsi_gauss η) (sq_nonneg p))
              (sq_nonneg _)
        _ = _ := by ring
    have h2 := gaussian_fourier_sq1 (c := t ^ 2 / 2) (by positivity)
      (volume.restrict boxB) φw hφw_meas hφw_le πw hπw_meas
    have hsqrt_t : Real.sqrt (Real.pi / (t ^ 2 / 2)) = Real.sqrt (2 * Real.pi) * t⁻¹ := by
      rw [show Real.pi / (t ^ 2 / 2) = (2 * Real.pi) / t ^ 2 by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq ht.le, div_eq_mul_inv]
    have h4c : ∀ B B' : E 4, 4 * (t ^ 2 / 2) = 2 * t ^ 2 := fun _ _ => by ring
    let cell1 : E 4 → ℤ := fun B => ⌊(2 / t) * (πw B 0)⌋
    let Em : ℤ → Set (E 4) := fun k => (Egood ∩ boxB) ∩ {B | cell1 B = k}
    have hcell_meas : Measurable cell1 :=
      Int.measurable_floor.comp (measurable_const.mul
        ((PiLp.continuous_apply 2 _ 0).measurable.comp hπw_meas))
    have hEm_meas : ∀ k : ℤ, MeasurableSet (Em k) := fun k =>
      (hEgood_meas.inter hboxB_meas).inter (hcell_meas (measurableSet_singleton k))
    have hEm_disj : Pairwise (Function.onFun Disjoint Em) := by
      intro k l hkl; change Disjoint (Em k) (Em l); rw [Set.disjoint_left]; intro B hBk hBl
      exact hkl (hBk.2.symm.trans hBl.2)
    have hEm_union : (⋃ k : ℤ, Em k) = Egood ∩ boxB := by ext B; simp [Em]
    have hEm_bound : ∀ (k : ℤ) (B : E 4), B ∈ Em k →
        ENNReal.ofReal p * volume (Em k) ≤
          min (graphWindow z S p (d * t) (backMat Q w B) Q) 1 := by
      intro k B hBk
      have hB_good : Q ∈ Good (backMat Q w B) := hBk.1.1.2
      have hsub : Em k ⊆ {B' : E 4 | fiberMatrix Q (backMat Q w B) B' ∈ S ∧
          ‖tailE (rot Q (z (backMat Q w B) - z (fiberMatrix Q (backMat Q w B) B')))‖ ≤ d * t} := by
        intro B' hB'
        change fiberMatrix Q (backMat Q w B) B' ∈ S ∧
          ‖tailE (rot Q (z (backMat Q w B) - z (fiberMatrix Q (backMat Q w B) B')))‖ ≤ d * t
        rw [backMat_fiberMatrix]
        refine ⟨hTS hB'.1.1.1, ?_⟩
        have hlin : tailE (rot Q (z (backMat Q w B) - z (backMat Q w B'))) = πw B - πw B' := by
          have hsr : rot Q (z (backMat Q w B) - z (backMat Q w B')) =
              rot Q (z (backMat Q w B)) - rot Q (z (backMat Q w B')) := (orthIso Q).map_sub _ _
          rw [hsr]; ext i; rfl
        rw [hlin, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
          Real.norm_eq_abs]
        have hfl : ⌊(2 / t) * πw B 0⌋ = ⌊(2 / t) * πw B' 0⌋ := hBk.2.trans hB'.2.symm
        have h1' := Int.floor_le ((2 / t) * πw B 0)
        have h2' := Int.lt_floor_add_one ((2 / t) * πw B 0)
        have h3' := Int.floor_le ((2 / t) * πw B' 0)
        have h4' := Int.lt_floor_add_one ((2 / t) * πw B' 0)
        rw [hfl] at h1' h2'
        have habs : |(2 / t) * (πw B 0 - πw B' 0)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / t)] at habs
        have hdt : |πw B 0 - πw B' 0| ≤ t / 2 := by
          have hmul := mul_le_mul_of_nonneg_left habs (show 0 ≤ t / 2 by positivity)
          have hcancel : (t / 2) * ((2 / t) * |πw B 0 - πw B' 0|) = |πw B 0 - πw B' 0| := by
            field_simp
          linarith
        calc |πw B 0 - πw B' 0| ≤ t / 2 := hdt
          _ ≤ d * t := by nlinarith
      have hw_le : ENNReal.ofReal p * volume (Em k) ≤
          graphWindow z S p (d * t) (backMat Q w B) Q :=
        mul_le_mul_right (measure_mono hsub) _
      exact le_min hw_le (hw_le.trans hB_good)
    have hEm_sq : ∀ k : ℤ, (ENNReal.ofReal p * volume (Em k)) ^ 2 ≤
        ENNReal.ofReal p * ∫⁻ B in Em k,
          min (graphWindow z S p (d * t) (backMat Q w B) Q) 1 ∂volume := by
      intro k
      rw [sq, show ENNReal.ofReal p * volume (Em k) * (ENNReal.ofReal p * volume (Em k)) =
          ENNReal.ofReal p * (ENNReal.ofReal p * volume (Em k) * volume (Em k)) by ring]
      refine mul_le_mul_right ?_ _
      calc ENNReal.ofReal p * volume (Em k) * volume (Em k)
          = ∫⁻ _B in Em k, ENNReal.ofReal p * volume (Em k) ∂volume := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ B in Em k, min (graphWindow z S p (d * t) (backMat Q w B) Q) 1 ∂volume :=
            setLIntegral_mono_ae' (hEm_meas k) (ae_of_all _ (hEm_bound k))
    have hdist_Em : ∀ (k l : ℤ) (B : E 4), B ∈ Em k → ∀ (B' : E 4), B' ∈ Em l →
        Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2)) ≤
          Real.exp (-((max ((|(k - l : ℤ)| : ℝ) - 1) 0) ^ 2 / 8)) := by
      intro k l B hB B' hB'
      apply Real.exp_le_exp.mpr
      have hnorm : ‖πw B - πw B'‖ = |πw B 0 - πw B' 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
          Real.norm_eq_abs]; rfl
      rw [hnorm]
      have hlower : max ((|(k - l : ℤ)| : ℝ) - 1) 0 * (t / 2) ≤ |πw B 0 - πw B' 0| := by
        rcases le_total ((|(k - l : ℤ)| : ℝ) - 1) 0 with hle | hge
        · rw [max_eq_right hle, zero_mul]; exact abs_nonneg _
        · rw [max_eq_left hge]
          have h1' := Int.floor_le ((2 / t) * πw B 0)
          have h2' := Int.lt_floor_add_one ((2 / t) * πw B 0)
          have h3' := Int.floor_le ((2 / t) * πw B' 0)
          have h4' := Int.lt_floor_add_one ((2 / t) * πw B' 0)
          have hk : (k : ℝ) = (⌊(2 / t) * πw B 0⌋ : ℝ) := by exact_mod_cast hB.2.symm
          have hl : (l : ℝ) = (⌊(2 / t) * πw B' 0⌋ : ℝ) := by exact_mod_cast hB'.2.symm
          have hdiff : |(k : ℝ) - (l : ℝ)| - 1 ≤ (2 / t) * |πw B 0 - πw B' 0| := by
            have hpos2t : 0 < 2 / t := by positivity
            calc |(k : ℝ) - (l : ℝ)| - 1
                = |(⌊(2 / t) * πw B 0⌋ : ℝ) - (⌊(2 / t) * πw B' 0⌋ : ℝ)| - 1 := by rw [hk, hl]
              _ ≤ |(2 / t) * πw B 0 - (2 / t) * πw B' 0| := by
                  rcases le_total ((⌊(2 / t) * πw B 0⌋ : ℝ)) ((⌊(2 / t) * πw B' 0⌋ : ℝ)) with h | h
                  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
                    have : (2 / t) * πw B' 0 - (2 / t) * πw B 0 ≥
                        (⌊(2 / t) * πw B' 0⌋ : ℝ) - (⌊(2 / t) * πw B 0⌋ : ℝ) - 1 := by linarith
                    exact le_trans (by linarith) (neg_le_abs _)
                  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
                    have : (2 / t) * πw B 0 - (2 / t) * πw B' 0 ≥
                        (⌊(2 / t) * πw B 0⌋ : ℝ) - (⌊(2 / t) * πw B' 0⌋ : ℝ) - 1 := by linarith
                    exact le_trans (by linarith) (le_abs_self _)
              _ = (2 / t) * |πw B 0 - πw B' 0| := by
                  rw [← mul_sub, abs_mul, abs_of_pos hpos2t]
          have hcast : (|(k - l : ℤ)| : ℝ) = |(k : ℝ) - (l : ℝ)| := by push_cast; rfl
          rw [hcast]
          have := mul_le_mul_of_nonneg_right hdiff (show 0 ≤ t / 2 by positivity)
          have he : (2 / t) * |πw B 0 - πw B' 0| * (t / 2) = |πw B 0 - πw B' 0| := by field_simp
          linarith
      have hsq : (max ((|(k - l : ℤ)| : ℝ) - 1) 0 * (t / 2)) ^ 2 ≤ |πw B 0 - πw B' 0| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlower 2
      rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      have he : (max ((|(k - l : ℤ)| : ℝ) - 1) 0 * (t / 2)) ^ 2 * 8 =
          (max ((|(k - l : ℤ)| : ℝ) - 1) 0) ^ 2 * (2 * t ^ 2) := by ring
      nlinarith
    have hpair_grid :
        ENNReal.ofReal (p ^ 2) *
          ∫⁻ B in boxB, ∫⁻ B' in boxB,
            ENNReal.ofReal (‖φw B‖ * ‖φw B'‖ * Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2)))
            ∂volume ∂volume ≤
          ENNReal.ofReal (2 * K_int) *
            (ENNReal.ofReal p * ∫⁻ B in boxB,
              {B : E 4 | backMat Q w B ∈ T}.indicator
                (fun B => min (graphWindow z S p (d * t) (backMat Q w B) Q) 1) B ∂volume) := by
      have hrestrict :
          ∫⁻ B in boxB, ∫⁻ B' in boxB,
            ENNReal.ofReal (‖φw B‖ * ‖φw B'‖ * Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2)))
            ∂volume ∂volume ≤
          ∫⁻ B in Egood ∩ boxB, ∫⁻ B' in Egood ∩ boxB,
            ENNReal.ofReal (Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2))) ∂volume ∂volume := by
        rw [← lintegral_indicator (hEgood_meas.inter hboxB_meas),
          ← lintegral_indicator hboxB_meas]
        refine lintegral_mono fun B => ?_
        by_cases hB : B ∈ Egood ∧ B ∈ boxB
        · rw [indicator_of_mem hB.2, indicator_of_mem hB,
            ← lintegral_indicator (hEgood_meas.inter hboxB_meas),
            ← lintegral_indicator hboxB_meas]
          refine lintegral_mono fun B' => ?_
          by_cases hB' : B' ∈ Egood ∧ B' ∈ boxB
          · rw [indicator_of_mem hB'.2, indicator_of_mem hB']
            apply ENNReal.ofReal_le_ofReal
            calc ‖φw B‖ * ‖φw B'‖ * Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2))
                ≤ 1 * 1 * Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2)) := by
                  gcongr; exact hφw_le B; exact hφw_le B'
              _ = _ := by ring
          · rw [indicator_of_notMem (show B' ∉ Egood ∩ boxB from hB')]
            by_cases hB'b : B' ∈ boxB
            · rw [indicator_of_mem hB'b]
              have hnot : B' ∉ Egood := fun h => hB' ⟨h, hB'b⟩
              simp [φw, hnot]
            · rw [indicator_of_notMem hB'b]
        · rw [indicator_of_notMem (show B ∉ Egood ∩ boxB from hB)]
          by_cases hBb : B ∈ boxB
          · rw [indicator_of_mem hBb]
            have hnot : B ∉ Egood := fun h => hB ⟨h, hBb⟩
            simp [φw, hnot]
          · rw [indicator_of_notMem hBb]
      let wG : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-((max ((|k| : ℝ) - 1) 0) ^ 2 / 8)))
      have hab : ∀ a b : ℝ≥0∞, a * b ≤ a ^ 2 + b ^ 2 := fun a b => by
        rcases le_total a b with h | h
        · exact (mul_le_mul_left h b).trans (by rw [← sq]; exact le_add_left le_rfl)
        · exact (mul_le_mul_right h a).trans (by rw [← sq]; exact le_add_right le_rfl)
      calc ENNReal.ofReal (p ^ 2) *
            ∫⁻ B in boxB, ∫⁻ B' in boxB,
              ENNReal.ofReal (‖φw B‖ * ‖φw B'‖ * Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2)))
              ∂volume ∂volume
          ≤ ENNReal.ofReal (p ^ 2) *
              ∫⁻ B in Egood ∩ boxB, ∫⁻ B' in Egood ∩ boxB,
                ENNReal.ofReal (Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2))) ∂volume ∂volume :=
            mul_le_mul_right hrestrict _
        _ = ENNReal.ofReal (p ^ 2) * ∑' k : ℤ, ∑' l : ℤ,
              ∫⁻ B in Em k, ∫⁻ B' in Em l,
                ENNReal.ofReal (Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2))) ∂volume ∂volume := by
            congr 1
            rw [← hEm_union, lintegral_iUnion hEm_meas hEm_disj]
            refine tsum_congr fun k => ?_
            have hinner_eq : ∀ B, ∫⁻ B' in ⋃ l : ℤ, Em l,
                ENNReal.ofReal (Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2))) ∂volume =
                ∑' l : ℤ, ∫⁻ B' in Em l,
                  ENNReal.ofReal (Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2))) ∂volume :=
              fun B => lintegral_iUnion hEm_meas hEm_disj _
            simp_rw [hinner_eq]
            refine lintegral_tsum fun l => ?_
            exact (ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp
                ((((hπw_meas.comp measurable_fst).sub (hπw_meas.comp measurable_snd)).norm.pow_const
                  2).neg.div_const _))).lintegral_prod_right'.aemeasurable
        _ ≤ ∑' k : ℤ, ∑' l : ℤ, wG (k - l) *
              ((ENNReal.ofReal p * volume (Em k)) * (ENNReal.ofReal p * volume (Em l))) := by
            rw [← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun k => ?_
            rw [← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun l => ?_
            have hkl : ∫⁻ B in Em k, ∫⁻ B' in Em l,
                ENNReal.ofReal (Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2))) ∂volume ∂volume ≤
                wG (k - l) * (volume (Em k) * volume (Em l)) := by
              calc _ ≤ ∫⁻ _B in Em k, ∫⁻ _B' in Em l, wG (k - l) ∂volume ∂volume :=
                    setLIntegral_mono_ae' (hEm_meas k) (ae_of_all _ fun B hB =>
                      setLIntegral_mono_ae' (hEm_meas l) (ae_of_all _ fun B' hB' =>
                        ENNReal.ofReal_le_ofReal (hdist_Em k l B hB B' hB')))
                _ = wG (k - l) * (volume (Em k) * volume (Em l)) := by
                    rw [setLIntegral_const, setLIntegral_const]; ring
            calc ENNReal.ofReal (p ^ 2) * _ ≤ ENNReal.ofReal (p ^ 2) * (wG (k - l) * (volume (Em k) * volume (Em l))) :=
                  mul_le_mul_right hkl _
              _ = _ := by rw [sq, ENNReal.ofReal_mul hp.le]; ring
        _ ≤ ∑' k : ℤ, ∑' l : ℤ, (wG (k - l) * (ENNReal.ofReal p * volume (Em k)) ^ 2 +
              wG (k - l) * (ENNReal.ofReal p * volume (Em l)) ^ 2) := by
            refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun l => ?_
            rw [← mul_add]; exact mul_le_mul_right (hab _ _) _
        _ = (∑' r : ℤ, wG r) * (∑' k : ℤ, (ENNReal.ofReal p * volume (Em k)) ^ 2) +
              (∑' r : ℤ, wG r) * (∑' l : ℤ, (ENNReal.ofReal p * volume (Em l)) ^ 2) := by
            simp_rw [ENNReal.tsum_add]
            congr 1
            · rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun k => ?_
              rw [ENNReal.tsum_mul_right]; congr 1
              exact (Equiv.subLeft k).tsum_eq wG
            · rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun l => ?_
              rw [ENNReal.tsum_mul_right]; congr 1
              exact (Equiv.subRight l).tsum_eq wG
        _ ≤ ENNReal.ofReal (2 * K_int) * (∑' k : ℤ, (ENNReal.ofReal p * volume (Em k)) ^ 2) := by
            rw [← add_mul, ← two_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have h2w : (2 : ℝ≥0∞) * (∑' r : ℤ, wG r) ≤ ENNReal.ofReal 2 * ENNReal.ofReal K_int := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
              exact mul_le_mul_right htsum _
            exact mul_le_mul_left h2w _
        _ ≤ ENNReal.ofReal (2 * K_int) *
              (ENNReal.ofReal p * ∫⁻ B in boxB,
                {B : E 4 | backMat Q w B ∈ T}.indicator
                  (fun B => min (graphWindow z S p (d * t) (backMat Q w B) Q) 1) B ∂volume) := by
            refine mul_le_mul_right ?_ _
            calc ∑' k : ℤ, (ENNReal.ofReal p * volume (Em k)) ^ 2
                ≤ ∑' k : ℤ, ENNReal.ofReal p * ∫⁻ B in Em k,
                    min (graphWindow z S p (d * t) (backMat Q w B) Q) 1 ∂volume :=
                  ENNReal.tsum_le_tsum hEm_sq
              _ = ENNReal.ofReal p * ∫⁻ B in Egood ∩ boxB,
                    min (graphWindow z S p (d * t) (backMat Q w B) Q) 1 ∂volume := by
                  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hEm_meas hEm_disj, hEm_union]
              _ ≤ _ := by
                  refine mul_le_mul_right ?_ _
                  rw [← lintegral_indicator (hEgood_meas.inter hboxB_meas),
                    ← lintegral_indicator hboxB_meas]
                  refine lintegral_mono fun B => ?_
                  by_cases hB : B ∈ Egood ∧ B ∈ boxB
                  · rw [indicator_of_mem hB, indicator_of_mem hB.2,
                      indicator_of_mem (show B ∈ {B : E 4 | backMat Q w B ∈ T} from hB.1.1)]
                  · rw [indicator_of_notMem (show B ∉ Egood ∩ boxB from hB)]; exact bot_le
    calc ∫⁻ η : E 1, ENNReal.ofReal (p * Real.sqrt (‖η‖ * |wPsi η|) * ‖Phi Q w η‖) ^ 2 ∂volume
        ≤ ENNReal.ofReal (p ^ 2 * (2 * t⁻¹ * Real.exp 1)) *
            (ENNReal.ofReal (Real.sqrt (Real.pi / (t ^ 2 / 2))) *
              ∫⁻ B in boxB, ∫⁻ B' in boxB,
                ENNReal.ofReal (‖φw B‖ * ‖φw B'‖ *
                  Real.exp (-‖πw B - πw B'‖ ^ 2 / (4 * (t ^ 2 / 2)))) ∂volume ∂volume) :=
          h1.trans (mul_le_mul_right h2 _)
      _ = ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * t ^ (-(2 : ℝ))) *
            (ENNReal.ofReal (p ^ 2) * ∫⁻ B in boxB, ∫⁻ B' in boxB,
              ENNReal.ofReal (‖φw B‖ * ‖φw B'‖ *
                Real.exp (-‖πw B - πw B'‖ ^ 2 / (2 * t ^ 2))) ∂volume ∂volume) := by
          rw [show 4 * (t ^ 2 / 2) = 2 * t ^ 2 by ring, hsqrt_t, ← mul_assoc]
          have hcoef : ENNReal.ofReal (p ^ 2 * (2 * t⁻¹ * Real.exp 1)) *
              ENNReal.ofReal (Real.sqrt (2 * Real.pi) * t⁻¹) =
              ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * t ^ (-(2 : ℝ))) *
                ENNReal.ofReal (p ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [Real.rpow_neg ht.le, Real.rpow_two]; ring
          rw [hcoef, mul_assoc]
      _ ≤ ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * t ^ (-(2 : ℝ))) *
            (ENNReal.ofReal (2 * K_int) *
              (ENNReal.ofReal p * ∫⁻ B in boxB,
                {B : E 4 | backMat Q w B ∈ T}.indicator
                  (fun B => min (graphWindow z S p (d * t) (backMat Q w B) Q) 1) B ∂volume)) :=
          mul_le_mul_right hpair_grid _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  calc ∫⁻ Q, ∫⁻ w in boxW, ∫⁻ η : E 1,
        ENNReal.ofReal (p * Real.sqrt (‖η‖ * |wPsi η|) * ‖Phi Q w η‖) ^ 2 ∂volume ∂volume ∂haarO 2
      ≤ ∫⁻ Q, ∫⁻ w in boxW,
          ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * t ^ (-(2 : ℝ))) *
            (ENNReal.ofReal p * ∫⁻ B in boxB,
              {B : E 4 | backMat Q w B ∈ T}.indicator
                (fun B => min (graphWindow z S p (d * t) (backMat Q w B) Q) 1) B ∂volume)
          ∂volume ∂haarO 2 :=
        lintegral_mono fun Q => lintegral_mono fun w => hQw_bound Q w
    _ = ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * t ^ (-(2 : ℝ))) *
          (ENNReal.ofReal p * ∫⁻ Q, ∫⁻ w in boxW, ∫⁻ B in boxB,
            {B : E 4 | backMat Q w B ∈ T}.indicator
              (fun B => min (graphWindow z S p (d * t) (backMat Q w B) Q) 1) B
            ∂volume ∂volume ∂haarO 2) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * t ^ (-(2 : ℝ))) *
          (ENNReal.ofReal p * ∫⁻ A in T, graphCap z S p (d * t) 1 A ∂volume) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        have hback_Q : ∀ Q : OO 1,
            ∫⁻ w in boxW, ∫⁻ B in boxB,
              {B : E 4 | backMat Q w B ∈ T}.indicator
                (fun B => min (graphWindow z S p (d * t) (backMat Q w B) Q) 1) B
              ∂volume ∂volume ≤
            ∫⁻ A in T, min (graphWindow z S p (d * t) A Q) 1 ∂volume := by
          intro Q
          let hQ : Mat 4 2 → ℝ≥0∞ :=
            T.indicator (fun A => min (graphWindow z S p (d * t) A Q) 1)
          have hhQ_meas : Measurable hQ :=
            ((measurable_comp_prodMk (graphWindow_measurable hz hS p (d * t))
              measurable_id measurable_const).min measurable_const).indicator hT
          have hmp := measurePreserving_backMat41 Q
          calc ∫⁻ w in boxW, ∫⁻ B in boxB,
                {B : E 4 | backMat Q w B ∈ T}.indicator
                  (fun B => min (graphWindow z S p (d * t) (backMat Q w B) Q) 1) B
                ∂volume ∂volume
              ≤ ∫⁻ w : Mat 4 1, ∫⁻ B : E 4, hQ (backMat Q w B) ∂volume ∂volume := by
                refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
                refine lintegral_mono fun w =>
                  (lintegral_mono' Measure.restrict_le_self le_rfl).trans (le_of_eq ?_)
                refine lintegral_congr fun B => ?_
                by_cases hmem : backMat Q w B ∈ T <;> simp [hQ, Set.indicator, hmem]
            _ = ∫⁻ p : E 4 × Mat 4 1, hQ (backMat Q p.2 p.1) ∂(volume.prod volume) := by
                have hmQ : Measurable (fun p : E 4 × Mat 4 1 => hQ (backMat Q p.2 p.1)) :=
                  hhQ_meas.comp (graph_backMat_meas measurable_const measurable_snd measurable_fst)
                exact (lintegral_prod_symm (fun p : E 4 × Mat 4 1 => hQ (backMat Q p.2 p.1))
                  hmQ.aemeasurable).symm
            _ = ∫⁻ A : Mat 4 2, hQ A ∂volume := hmp.lintegral_comp hhQ_meas
            _ = ∫⁻ A in T, min (graphWindow z S p (d * t) A Q) 1 ∂volume :=
                lintegral_indicator hT _
        refine (lintegral_mono hback_Q).trans_eq ?_
        have hmin_meas : Measurable (fun u : OO 1 × Mat 4 2 =>
            min (graphWindow z S p (d * t) u.2 u.1) 1) :=
          (measurable_comp_prodMk (graphWindow_measurable hz hS p (d * t))
            measurable_snd measurable_fst).min measurable_const
        rw [lintegral_lintegral_swap hmin_meas.aemeasurable]
        refine lintegral_congr fun A => ?_
        unfold graphCap; simp only [ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * t ^ (-(2 : ℝ))) *
          (ENNReal.ofReal p * (ENNReal.ofReal (D * t ^ a) * volume T)) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        calc ∫⁻ A in T, graphCap z S p (d * t) 1 A ∂volume
            ≤ ∫⁻ _A in T, ENNReal.ofReal (D * t ^ a) ∂volume :=
              setLIntegral_mono_ae' hT (ae_of_all _ hcap)
          _ = ENNReal.ofReal (D * t ^ a) * volume T := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * t ^ (-(2 : ℝ))) *
          (ENNReal.ofReal (D * t ^ a) * ENNReal.ofReal n) := by
        refine mul_le_mul_right ?_ _
        rw [mul_left_comm]
        exact mul_le_mul_right ((mul_le_mul_right (measure_mono hTS) _).trans hmass) _
    _ = ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * D * n * t ^ (a - 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show a - 2 = a + -(2 : ℝ) by ring, Real.rpow_add ht]; ring

open Classical in
set_option maxHeartbeats 600000 in
private lemma graph_fourier_terminal_good {b d D C_pol K_int t p n a : ℝ}
    (hb : 0 < b) (hd : 1 ≤ d) (hD : 0 < D) (hCpol : 0 < C_pol) (hKint : 0 < K_int)
    (ht : 0 < t) (hp : 0 < p) (hn0 : 0 ≤ n)
    (htsum : (∑' k : ℤ, ENNReal.ofReal (Real.exp (-((max ((|k| : ℝ) - 1) 0) ^ 2 / 8)))) ≤
      ENNReal.ofReal K_int)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (z : Mat 4 2 → E 2) (S T : Set (Mat 4 2))
    (hz : Measurable z) (hfin : (Set.range z).Finite)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hTS : T ⊆ S) (hTbox : T ⊆ box 4 2 b)
    (hTfin : volume T ≠ ∞)
    (hmass : ENNReal.ofReal p * volume S ≤ ENNReal.ofReal n)
    (hcap : ∀ A ∈ T, graphCap z S p (d * t) 1 A ≤ ENNReal.ofReal (D * t ^ a))
    (sgn : Mat 4 2 → ℝ) (hsgn_meas : Measurable sgn) (hsgn_abs : ∀ A, |sgn A| = 1)
    (h_eta_int : Integrable (fun η : E 1 => ‖η‖ * |psiDyadic (t • emb1 η)|) volume)
    (hFk_meas_triple : Measurable (fun u : (Mat 4 2 × OO 1) × E 1 =>
      ‖u.2‖ * psiDyadic (t • emb1 u.2) * wave (ρ.map (PA u.1.1)) (z u.1.1) (rot u.1.2⁻¹ (emb1 u.2))))
    (hFk_int_triple : Integrable (fun u : (Mat 4 2 × OO 1) × E 1 =>
      ‖u.2‖ * psiDyadic (t • emb1 u.2) * wave (ρ.map (PA u.1.1)) (z u.1.1) (rot u.1.2⁻¹ (emb1 u.2)))
      (((volume.restrict T).prod (haarO 2)).prod volume))
    (hSource_polar :
      ∫⁻ A in box 4 2 (4 * b), ∫⁻ Q, ∫⁻ η : E 1,
          ENNReal.ofReal (‖η‖ * |psiDyadic (t • emb1 η)| *
            ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ ^ 2)
          ∂volume ∂haarO 2 ∂volume ≤
        ENNReal.ofReal (32 * C_pol) * graphSourceEnergy (4 * b) t ρ) :
    let wPsi : E 1 → ℝ := fun η => psiDyadic (t • emb1 η)
    let Fkern : Mat 4 2 → OO 1 → E 1 → ℝ := fun A Q η =>
      ‖η‖ * wPsi η * wave (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))
    let Good : Mat 4 2 → Set (OO 1) := fun A => {Q | graphWindow z S p (d * t) A Q ≤ 1}
    ENNReal.ofReal (p * |∫ A in T, ∫ Q in Good A,
      ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2 ∂volume|) ^ 2 ≤
      graphSourceEnergy (4 * b) t ρ *
        ENNReal.ofReal ((32 * C_pol * ((4 * b) ^ 4)⁻¹ *
          (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * D)) * n * t ^ (a - 2)) := by
  intro wPsi Fkern Good
  let m := (ρ univ).toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  let volB : ℝ := (4 * b) ^ 4
  have hvolB : 0 < volB := by unfold volB; positivity
  let boxW : Set (Mat 4 1) := box 4 1 (2 * b)
  let boxB : Set (E 4) := {B : E 4 | ∀ i : Fin 4, |B i| ≤ 2 * b}
  have hwPsi_cont : Continuous wPsi := by
    unfold wPsi psiDyadic; simp only [smul_smul]
    exact ((cutoff_continuous' t).comp continuous_emb1).sub
      ((cutoff_continuous' (2 * t)).comp continuous_emb1)
  have hGood_meas_prod : MeasurableSet {u : Mat 4 2 × OO 1 | u.2 ∈ Good u.1} :=
    measurableSet_le (graphWindow_measurable hz hS p (d * t)) measurable_const
  have hGood_meas : ∀ A, MeasurableSet (Good A) := fun A =>
    graph_preimage_prodMk hGood_meas_prod measurable_const measurable_id
  have hboxW_meas : MeasurableSet boxW := by
    change MeasurableSet {w : Fin 1 → Fin 4 → ℝ | ∀ i j, |w i j| ≤ 2 * b}
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (isClosed_le (((continuous_apply j).comp (continuous_apply i)).abs) continuous_const).measurableSet
  have hboxB_meas : MeasurableSet boxB := by
    have he : boxB = ⋂ i : Fin 4, {B : E 4 | |B i| ≤ 2 * b} := by ext B; simp [boxB]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le ((PiLp.continuous_apply 2 _ i).abs) continuous_const).measurableSet
  have hvol_boxB : (volume : Measure (E 4)) boxB = ENNReal.ofReal volB := by
    have hpre : boxB = (WithLp.ofLp : E 4 → Fin 4 → ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin 4 => Set.Icc (-(2 * b)) (2 * b)) := by
      ext B; simp only [boxB, mem_setOf_eq, mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
      exact ⟨fun h i => abs_le.mp (h i), fun h i => abs_le.mpr (h i)⟩
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
    rw [← ENNReal.ofReal_pow (by linarith)]
    congr 1; unfold volB; ring
  let Phi : OO 1 → Mat 4 1 → E 1 → ℂ := fun Q w η =>
    ∫ B in boxB, (if backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B) then
      ((sgn (backMat Q w B) : ℝ) : ℂ) *
        Complex.exp (-((inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I)
      else 0) ∂volume
  have hPhi_meas : Measurable (fun u : (OO 1 × Mat 4 1) × E 1 => Phi u.1.1 u.1.2 u.2) := by
    have hbm : Measurable (fun q : ((OO 1 × Mat 4 1) × E 1) × E 4 =>
        backMat q.1.1.1 q.1.1.2 q.2) :=
      graph_backMat_meas (measurable_fst.comp (measurable_fst.comp measurable_fst))
        (measurable_snd.comp (measurable_fst.comp measurable_fst)) measurable_snd
    have hset : MeasurableSet {q : ((OO 1 × Mat 4 1) × E 1) × E 4 |
        backMat q.1.1.1 q.1.1.2 q.2 ∈ T ∧ q.1.1.1 ∈ Good (backMat q.1.1.1 q.1.1.2 q.2)} :=
      (hbm hT).inter
        (graph_preimage_prodMk hGood_meas_prod hbm
          (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    have htail_m : Measurable (fun q : ((OO 1 × Mat 4 1) × E 1) × E 4 =>
        tailE (rot q.1.1.1 (z (backMat q.1.1.1 q.1.1.2 q.2)))) :=
      measurable_comp_prodMk graph_tail_measurable
        (measurable_fst.comp (measurable_fst.comp measurable_fst)) (hz.comp hbm)
    have hval : Measurable (fun q : ((OO 1 × Mat 4 1) × E 1) × E 4 =>
        if backMat q.1.1.1 q.1.1.2 q.2 ∈ T ∧ q.1.1.1 ∈ Good (backMat q.1.1.1 q.1.1.2 q.2) then
          ((sgn (backMat q.1.1.1 q.1.1.2 q.2) : ℝ) : ℂ) *
            Complex.exp (-((inner ℝ (tailE (rot q.1.1.1 (z (backMat q.1.1.1 q.1.1.2 q.2))))
              q.1.2 : ℝ) : ℂ) * Complex.I)
        else 0) :=
      Measurable.ite hset
        ((Complex.continuous_ofReal.measurable.comp (hsgn_meas.comp hbm)).mul
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              (htail_m.inner (measurable_snd.comp measurable_fst))).neg.mul
              measurable_const)))
        measurable_const
    exact hval.stronglyMeasurable.integral_prod_right.measurable
  have hIgood_le : ENNReal.ofReal (p * |∫ A in T, ∫ Q in Good A,
      ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2 ∂volume|) ≤ ENNReal.ofReal p *
      ∫⁻ Q, ∫⁻ w in boxW, ∫⁻ η : E 1,
        ENNReal.ofReal (‖η‖ * |wPsi η| * ‖charFunHyp41 ρ Q w η‖ * ‖Phi Q w η‖)
        ∂volume ∂volume ∂haarO 2 := by
    haveI : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact hTfin.lt_top⟩
    have hG_int_triple : Integrable (fun u : (Mat 4 2 × OO 1) × E 1 =>
        if u.1.2 ∈ Good u.1.1 then sgn u.1.1 * Fkern u.1.1 u.1.2 u.2 else 0)
        (((volume.restrict T).prod (haarO 2)).prod volume) := by
      refine hFk_int_triple.norm.mono' ?_ (ae_of_all _ fun u => ?_)
      · exact (Measurable.ite (hGood_meas_prod.preimage measurable_fst)
          ((hsgn_meas.comp (measurable_fst.comp measurable_fst)).mul hFk_meas_triple)
          measurable_const).aestronglyMeasurable
      · by_cases hu : u.1.2 ∈ Good u.1.1
        · rw [if_pos hu, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul]; exact le_rfl
        · rw [if_neg hu, norm_zero]; exact norm_nonneg _
    have hswap1 : ∫ A in T, ∫ Q in Good A, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2 =
        ∫ Q, ∫ A in T, (if Q ∈ Good A then
          ∫ η : E 1, sgn A * Fkern A Q η ∂volume else 0) ∂volume ∂haarO 2 := by
      have h1 : ∀ A, ∫ Q in Good A, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2 =
          ∫ Q, (if Q ∈ Good A then ∫ η : E 1, sgn A * Fkern A Q η ∂volume else 0) ∂haarO 2 := by
        intro A; rw [← integral_indicator (hGood_meas A)]
        refine integral_congr_ae (ae_of_all _ fun Q => ?_)
        by_cases hQ : Q ∈ Good A <;> simp [Set.indicator, hQ]
      simp_rw [h1]
      have h2 : Integrable (fun p : Mat 4 2 × OO 1 =>
          if p.2 ∈ Good p.1 then ∫ η : E 1, sgn p.1 * Fkern p.1 p.2 η ∂volume else 0)
          ((volume.restrict T).prod (haarO 2)) := by
        refine hG_int_triple.integral_prod_left.congr (ae_of_all _ fun p => ?_)
        by_cases hp : p.2 ∈ Good p.1 <;> simp [hp]
      exact integral_integral_swap h2
    rw [ENNReal.ofReal_mul hp.le, hswap1]
    refine mul_le_mul_right ?_ _
    have hreal_good : |∫ Q, ∫ A in T, (if Q ∈ Good A then
        ∫ η : E 1, sgn A * Fkern A Q η ∂volume else 0) ∂volume ∂haarO 2| ≤
        ∫ Q, |∫ A in T, (if Q ∈ Good A then
          ∫ η : E 1, sgn A * Fkern A Q η ∂volume else 0) ∂volume| ∂haarO 2 :=
      abs_integral_le_integral_abs
    refine (ENNReal.ofReal_le_ofReal hreal_good).trans ?_
    have hInt_Qabs : Integrable (fun Q : OO 1 => |∫ A in T, (if Q ∈ Good A then
        ∫ η : E 1, sgn A * Fkern A Q η ∂volume else 0) ∂volume|) (haarO 2) := by
      have h2 : Integrable (fun p : Mat 4 2 × OO 1 =>
          if p.2 ∈ Good p.1 then ∫ η : E 1, sgn p.1 * Fkern p.1 p.2 η ∂volume else 0)
          ((volume.restrict T).prod (haarO 2)) := by
        refine hG_int_triple.integral_prod_left.congr (ae_of_all _ fun p => ?_)
        by_cases hp : p.2 ∈ Good p.1 <;> simp [hp]
      exact h2.integral_prod_right.norm
    rw [ofReal_integral_eq_lintegral_ofReal hInt_Qabs (ae_of_all _ fun _ => abs_nonneg _)]
    refine lintegral_mono fun Q => ?_
    have hQ_bound := graph_fourier_terminal_good_Q (d := d) (p := p) hb ht ρ z S T hz hfin hS hT hTbox hTfin
      sgn hsgn_meas hsgn_abs h_eta_int Q
    refine (ENNReal.ofReal_le_ofReal hQ_bound).trans ?_
    have hcf_meas_Q : Measurable (fun p : Mat 4 1 × E 1 => charFunHyp41 ρ Q p.1 p.2) := by
      have hc : Continuous (fun p : (Mat 4 1 × E 1) × Z 4 2 =>
          Complex.exp (((inner ℝ (tailE (rot Q p.2.2) - Matrix.toEuclideanLin p.1.1 p.2.1)
            p.1.2 : ℝ) : ℂ) * Complex.I)) := by
        have h1 : Continuous (fun p : (Mat 4 1 × E 1) × Z 4 2 =>
            tailE (rot Q p.2.2) - Matrix.toEuclideanLin p.1.1 p.2.1) :=
          (la_cont_tail (la_cont_rot continuous_const (continuous_snd.comp continuous_snd))).sub
            (la_cont_lin (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (h1.inner (continuous_snd.comp continuous_fst))).mul
            continuous_const)
      exact hc.stronglyMeasurable.integral_prod_right.measurable
    have hboxW_fin : (volume : Measure (Mat 4 1)) boxW < ∞ := by
      change (volume : Measure (Fin 1 → Fin 4 → ℝ)) {w | ∀ i j, |w i j| ≤ 2 * b} < ∞
      have hsub : {w : Fin 1 → Fin 4 → ℝ | ∀ i j, |w i j| ≤ 2 * b} ⊆
          Icc (fun _ _ => -(2 * b)) (fun _ _ => 2 * b) :=
        fun w hw => ⟨fun i j => (abs_le.mp (hw i j)).1, fun i j => (abs_le.mp (hw i j)).2⟩
      exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top
    haveI : IsFiniteMeasure ((volume : Measure (Mat 4 1)).restrict boxW) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hboxW_fin⟩
    have hPhi_bd : ∀ w η, ‖Phi Q w η‖ ≤ volB := by
      intro w η
      haveI : IsFiniteMeasure (volume.restrict boxB) :=
        ⟨by rw [Measure.restrict_apply_univ, hvol_boxB]; exact ENNReal.ofReal_lt_top⟩
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_const (1 : ℝ)) (ae_of_all _ fun B => ?_)).trans_eq ?_
      · dsimp only
        by_cases hcond : backMat Q w B ∈ T ∧ Q ∈ Good (backMat Q w B)
        · rw [if_pos hcond, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsgn_abs, one_mul,
            show -((inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I =
              ((-inner ℝ (tailE (rot Q (z (backMat Q w B)))) η : ℝ) : ℂ) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        · simp [hcond]
      · rw [integral_const, smul_eq_mul, mul_one, Measure.real,
          Measure.restrict_apply_univ, hvol_boxB, ENNReal.toReal_ofReal hvolB.le]
    have hcf_bd : ∀ w η, ‖charFunHyp41 ρ Q w η‖ ≤ m := by
      intro w η; unfold charFunHyp41
      refine (norm_integral_le_integral_norm _).trans ?_
      simp [Complex.norm_exp, m, Measure.real]
    have hInt_w_eta : Integrable (fun p : Mat 4 1 × E 1 =>
        ‖p.2‖ * |wPsi p.2| * ‖charFunHyp41 ρ Q p.1 p.2‖ * ‖Phi Q p.1 p.2‖)
        ((volume.restrict boxW).prod volume) := by
      have hdom : Integrable (fun p : Mat 4 1 × E 1 => (m * volB) * (‖p.2‖ * |wPsi p.2|))
          ((volume.restrict boxW).prod volume) :=
        (integrable_const (m * volB)).mul_prod h_eta_int
      refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
      · exact ((((continuous_norm.measurable.comp measurable_snd).mul
          (hwPsi_cont.abs.measurable.comp measurable_snd)).mul hcf_meas_Q.norm).mul
          (measurable_comp_prodMk3 hPhi_meas measurable_const measurable_fst measurable_snd).norm).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        calc ‖p.2‖ * |wPsi p.2| * ‖charFunHyp41 ρ Q p.1 p.2‖ * ‖Phi Q p.1 p.2‖
            = (‖charFunHyp41 ρ Q p.1 p.2‖ * ‖Phi Q p.1 p.2‖) * (‖p.2‖ * |wPsi p.2|) := by ring
          _ ≤ (m * volB) * (‖p.2‖ * |wPsi p.2|) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hcf_bd p.1 p.2) (hPhi_bd p.1 p.2)
                (norm_nonneg _) hm0) (by positivity)
    rw [← integral_prod _ hInt_w_eta,
      ofReal_integral_eq_lintegral_ofReal hInt_w_eta (ae_of_all _ fun _ => by positivity),
      lintegral_prod _ hInt_w_eta.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  let μG : Measure ((OO 1 × Mat 4 1) × E 1) :=
    ((haarO 2).prod (volume.restrict boxW)).prod volume
  let fG : (OO 1 × Mat 4 1) × E 1 → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (Real.sqrt (‖u.2‖ * |wPsi u.2|) * ‖charFunHyp41 ρ u.1.1 u.1.2 u.2‖)
  let gG : (OO 1 × Mat 4 1) × E 1 → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (p * Real.sqrt (‖u.2‖ * |wPsi u.2|) * ‖Phi u.1.1 u.1.2 u.2‖)
  have hcf_meas_all : Measurable (fun u : (OO 1 × Mat 4 1) × E 1 =>
      charFunHyp41 ρ u.1.1 u.1.2 u.2) := by
    have hm : Measurable (fun q : ((OO 1 × Mat 4 1) × E 1) × Z 4 2 =>
        Complex.exp (((inner ℝ (tailE (rot q.1.1.1 q.2.2) -
          Matrix.toEuclideanLin q.1.1.2 q.2.1) q.1.2 : ℝ) : ℂ) * Complex.I)) := by
      have hlin : Measurable (fun q : ((OO 1 × Mat 4 1) × E 1) × Z 4 2 =>
          Matrix.toEuclideanLin q.1.1.2 q.2.1) :=
        (la_cont_lin (continuous_snd.comp (continuous_fst.comp continuous_fst))
          (continuous_fst.comp continuous_snd)).measurable
      have htail_q : Measurable (fun q : ((OO 1 × Mat 4 1) × E 1) × Z 4 2 =>
          tailE (j := 1) (rot (j := 1) q.1.1.1 q.2.2)) :=
        measurable_comp_prodMk graph_tail_measurable
          (measurable_fst.comp (measurable_fst.comp measurable_fst))
          (measurable_snd.comp measurable_snd)
      have h1 : Measurable (fun q : ((OO 1 × Mat 4 1) × E 1) × Z 4 2 =>
          tailE (rot q.1.1.1 q.2.2) - Matrix.toEuclideanLin q.1.1.2 q.2.1) :=
        measurable_comp_prodMk continuous_sub.measurable htail_q hlin
      exact Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (h1.inner (measurable_snd.comp measurable_fst))).mul measurable_const)
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hfG_meas : Measurable fG :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_sqrt.measurable.comp
        ((continuous_norm.measurable.comp measurable_snd).mul
          (hwPsi_cont.abs.measurable.comp measurable_snd))).mul hcf_meas_all.norm)
  have hgG_meas : Measurable gG :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (Real.continuous_sqrt.measurable.comp
        ((continuous_norm.measurable.comp measurable_snd).mul
          (hwPsi_cont.abs.measurable.comp measurable_snd)))).mul hPhi_meas.norm)
  have hIG_prod : ENNReal.ofReal (p * |∫ A in T, ∫ Q in Good A,
      ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2 ∂volume|) ≤ ∫⁻ u, fG u * gG u ∂μG := by
    refine hIgood_le.trans ?_
    have hfg : Measurable (fun u : (OO 1 × Mat 4 1) × E 1 => fG u * gG u) := hfG_meas.mul hgG_meas
    rw [lintegral_prod _ hfg.aemeasurable,
      lintegral_prod _ (hfg.lintegral_prod_right' (ν := volume)).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun Q => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun η => ?_
    dsimp only [fG, gG]
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hsq : Real.sqrt (‖η‖ * |wPsi η|) * Real.sqrt (‖η‖ * |wPsi η|) = ‖η‖ * |wPsi η| :=
      Real.mul_self_sqrt (by positivity)
    exact le_of_eq (by
      calc p * (‖η‖ * |wPsi η| * ‖charFunHyp41 ρ Q w η‖ * ‖Phi Q w η‖)
          = p * ((Real.sqrt (‖η‖ * |wPsi η|) * Real.sqrt (‖η‖ * |wPsi η|)) *
              ‖charFunHyp41 ρ Q w η‖ * ‖Phi Q w η‖) := by rw [hsq]
        _ = _ := by ring)
  have hfG_sq : ∫⁻ u, fG u ^ 2 ∂μG ≤
      ENNReal.ofReal (32 * C_pol * volB⁻¹) * graphSourceEnergy (4 * b) t ρ := by
    rw [lintegral_prod _ (hfG_meas.pow_const 2).aemeasurable,
      lintegral_prod _ ((hfG_meas.pow_const 2).lintegral_prod_right' (ν := volume)).aemeasurable]
    have hStep1 : ∀ Q : OO 1,
        ENNReal.ofReal volB * ∫⁻ w in boxW, ∫⁻ η : E 1, fG ((Q, w), η) ^ 2 ∂volume ∂volume ≤
          ∫⁻ A in box 4 2 (4 * b), ∫⁻ η : E 1,
            ENNReal.ofReal (‖η‖ * |wPsi η| * ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ ^ 2)
            ∂volume ∂volume := by
      intro Q
      have h1 : ENNReal.ofReal volB * ∫⁻ w in boxW, ∫⁻ η : E 1, fG ((Q, w), η) ^ 2 ∂volume ∂volume =
          ∫⁻ B in boxB, ∫⁻ w in boxW, ∫⁻ η : E 1,
            ENNReal.ofReal (‖η‖ * |wPsi η| *
              ‖charFun (ρ.map (PA (backMat Q w B))) (rot Q⁻¹ (emb1 η))‖ ^ 2)
            ∂volume ∂volume ∂volume := by
        rw [← hvol_boxB, mul_comm, ← setLIntegral_const]
        refine lintegral_congr fun B => lintegral_congr fun w => lintegral_congr fun η => ?_
        dsimp only [fG]
        rw [charFun_PA_backMat41, ← ENNReal.ofReal_pow (by positivity), mul_pow,
          Real.sq_sqrt (by positivity)]
      rw [h1]
      let F_A : Mat 4 2 → ℝ≥0∞ := fun A =>
        ∫⁻ η : E 1, ENNReal.ofReal (‖η‖ * |wPsi η| *
          ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ ^ 2) ∂volume
      have hFA_meas : Measurable F_A := by
        have hrotA : Measurable (fun u : Mat 4 2 × E 1 => rot Q⁻¹ (emb1 u.2)) :=
          (la_cont_rot continuous_const continuous_emb1).measurable.comp measurable_snd
        exact (ENNReal.measurable_ofReal.comp
          (((continuous_norm.measurable.comp measurable_snd).mul
            (hwPsi_cont.abs.measurable.comp measurable_snd)).mul
            ((measurable_comp_prodMk (graph_charFun_PA_meas ρ) measurable_fst hrotA).norm.pow_const 2))).lintegral_prod_right'
      have hmp := measurePreserving_backMat41 Q
      have hbox4_meas : MeasurableSet (box 4 2 (4 * b)) := measurable_matrix_box (4 * b)
      calc ∫⁻ B in boxB, ∫⁻ w in boxW, F_A (backMat Q w B) ∂volume ∂volume
          = ∫⁻ p in boxB ×ˢ boxW, F_A (backMat Q p.2 p.1) ∂(volume.prod volume) := by
            rw [← Measure.prod_restrict]
            have hmFA : Measurable (fun p : E 4 × Mat 4 1 => F_A (backMat Q p.2 p.1)) :=
              hFA_meas.comp (graph_backMat_meas measurable_const measurable_snd measurable_fst)
            exact (lintegral_prod (fun p : E 4 × Mat 4 1 => F_A (backMat Q p.2 p.1))
              hmFA.aemeasurable).symm
        _ ≤ ∫⁻ p, (box 4 2 (4 * b)).indicator F_A (backMat Q p.2 p.1) ∂(volume.prod volume) := by
            rw [← lintegral_indicator (hboxB_meas.prod hboxW_meas)]
            refine lintegral_mono fun p => ?_
            by_cases hp : p ∈ boxB ×ˢ boxW
            · rw [indicator_of_mem hp, indicator_of_mem (backMat_mem_box42 Q hb.le hp.2 hp.1)]
            · rw [indicator_of_notMem hp]; exact bot_le
        _ = ∫⁻ A, (box 4 2 (4 * b)).indicator F_A A ∂volume :=
            hmp.lintegral_comp (hFA_meas.indicator hbox4_meas)
        _ = ∫⁻ A in box 4 2 (4 * b), F_A A ∂volume := lintegral_indicator hbox4_meas _
    have hswap_src : ∫⁻ Q, ∫⁻ A in box 4 2 (4 * b), ∫⁻ η : E 1,
        ENNReal.ofReal (‖η‖ * |wPsi η| * ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ ^ 2)
        ∂volume ∂volume ∂haarO 2 =
        ∫⁻ A in box 4 2 (4 * b), ∫⁻ Q, ∫⁻ η : E 1,
          ENNReal.ofReal (‖η‖ * |wPsi η| * ‖charFun (ρ.map (PA A)) (rot Q⁻¹ (emb1 η))‖ ^ 2)
          ∂volume ∂haarO 2 ∂volume := by
      have hmeas_int : Measurable (fun u : (OO 1 × Mat 4 2) × E 1 =>
          ENNReal.ofReal (‖u.2‖ * |wPsi u.2| *
            ‖charFun (ρ.map (PA u.1.2)) (rot u.1.1⁻¹ (emb1 u.2))‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_norm.measurable.comp measurable_snd).mul
            (hwPsi_cont.abs.measurable.comp measurable_snd)).mul
            ((measurable_comp_prodMk (graph_charFun_PA_meas ρ) (measurable_snd.comp measurable_fst)
              (measurable_comp_prodMk graph_rot_inv_emb1_meas
                (measurable_fst.comp measurable_fst) measurable_snd)).norm.pow_const 2))
      exact lintegral_lintegral_swap (hmeas_int.lintegral_prod_right' (ν := volume)).aemeasurable
    have hmul_vol : ENNReal.ofReal volB *
        (∫⁻ Q, ∫⁻ w in boxW, ∫⁻ η : E 1, fG ((Q, w), η) ^ 2 ∂volume ∂volume ∂haarO 2) ≤
        ENNReal.ofReal (32 * C_pol) * graphSourceEnergy (4 * b) t ρ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (lintegral_mono hStep1).trans (hswap_src.le.trans hSource_polar)
    have hinv : ENNReal.ofReal volB⁻¹ * ENNReal.ofReal volB = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hvolB.le), inv_mul_cancel₀ hvolB.ne',
        ENNReal.ofReal_one]
    calc ∫⁻ Q, ∫⁻ w in boxW, ∫⁻ η : E 1, fG ((Q, w), η) ^ 2 ∂volume ∂volume ∂haarO 2
        = ENNReal.ofReal volB⁻¹ * (ENNReal.ofReal volB *
            ∫⁻ Q, ∫⁻ w in boxW, ∫⁻ η : E 1, fG ((Q, w), η) ^ 2 ∂volume ∂volume ∂haarO 2) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ ENNReal.ofReal volB⁻¹ * (ENNReal.ofReal (32 * C_pol) * graphSourceEnergy (4 * b) t ρ) :=
          mul_le_mul_right hmul_vol _
      _ = ENNReal.ofReal (32 * C_pol * volB⁻¹) * graphSourceEnergy (4 * b) t ρ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvolB.le), mul_comm volB⁻¹]
  have hgG_sq : ∫⁻ u, gG u ^ 2 ∂μG ≤
      ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * D * n * t ^ (a - 2)) := by
    rw [lintegral_prod _ (hgG_meas.pow_const 2).aemeasurable,
      lintegral_prod _ ((hgG_meas.pow_const 2).lintegral_prod_right' (ν := volume)).aemeasurable]
    exact graph_fourier_terminal_good_gG hb hd hD hKint ht hp hn0 htsum z S T hz hS hT hTS
      hmass hcap sgn hsgn_meas hsgn_abs
  calc _ ≤ (∫⁻ u, fG u * gG u ∂μG) ^ 2 := pow_le_pow_left' hIG_prod 2
    _ ≤ (∫⁻ u, fG u ^ 2 ∂μG) * (∫⁻ u, gG u ^ 2 ∂μG) := ennreal_cs μG hfG_meas hgG_meas
    _ ≤ (ENNReal.ofReal (32 * C_pol * volB⁻¹) * graphSourceEnergy (4 * b) t ρ) *
          ENNReal.ofReal (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * D * n * t ^ (a - 2)) :=
        mul_le_mul' hfG_sq hgG_sq
    _ = graphSourceEnergy (4 * b) t ρ *
          ENNReal.ofReal ((32 * C_pol * volB⁻¹ *
            (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * D)) * n * t ^ (a - 2)) := by
        rw [mul_comm (ENNReal.ofReal (32 * C_pol * volB⁻¹)), mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

set_option maxHeartbeats 600000 in
private lemma graph_fourier_terminal {b d D : ℝ}
    (hb : 0 < b) (hd : 1 ≤ d) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ∀ t σ : ℝ, 0 < t → t < 1 / 2 → 0 ≤ σ →
          ∀ (z : Mat 4 2 → E 2) (S T : Set (Mat 4 2)) (p : ℝ),
            Measurable z → (Set.range z).Finite →
            MeasurableSet S → S ⊆ box 4 2 b →
            MeasurableSet T → T ⊆ S →
            0 < p → p ≤ 1 →
            ENNReal.ofReal p * volume S ≤ ENNReal.ofReal ((ρ univ).toReal * t ^ σ) →
            (∀ A ∈ T, graphCap z S p (d * t) 1 A ≤
                ENNReal.ofReal (D * t ^ (0.5 + 0.222 * σ))) →
            graphPairing ρ t p z T ^ 2 ≤ graphSourceEnergy (4 * b) t ρ *
              ENNReal.ofReal (C ^ 2 * ((ρ univ).toReal * t ^ σ) *
                t ^ ((0.5 + 0.222 * σ) - 2)) := by
  classical
  obtain ⟨C_pol, hCpol, hpol⟩ := hyperplane_polar (j := 1) le_rfl
  obtain ⟨K_int, hKint, htsum⟩ := tsum_int_gauss_bound
  let volB : ℝ := (4 * b) ^ 4
  have hvolB : 0 < volB := by unfold volB; positivity
  let C_bad : ℝ := 128 * C_pol * D
  let C_good : ℝ := 32 * C_pol * volB⁻¹ * (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * (2 * K_int) * D)
  let C_tot : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹ *
      Real.sqrt (2 * (C_bad + C_good))
  have hCtot : 0 < C_tot := by unfold C_tot C_bad C_good; positivity
  refine ⟨C_tot, hCtot, ?_⟩
  intro ρ _ t σ ht ht2 hσ z S T p hz hfin hS hbox hT hTS hp hp1 hmass hcap
  let m := (ρ univ).toReal
  let n := m * t ^ σ
  let a := 0.5 + 0.222 * σ
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hn0 : 0 ≤ n := by unfold n; positivity
  have hTbox : T ⊆ box 4 2 b := hTS.trans hbox
  have hTfin : volume T ≠ ∞ :=
    ne_of_lt ((measure_mono hTbox).trans_lt (box_volume_finite b))
  have h_ann_meas : Measurable (fun A : Mat 4 2 => annularField t ρ A (z A)) :=
    measurable_comp_finite_range (annular_measurable_matrix ρ t) hz hfin
  let sgn : Mat 4 2 → ℝ := fun A => if 0 ≤ annularField t ρ A (z A) then 1 else -1
  have hsgn_meas : Measurable sgn :=
    Measurable.ite (measurableSet_le measurable_const h_ann_meas) measurable_const measurable_const
  have hsgn_abs : ∀ A, |sgn A| = 1 := fun A => by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_eq : ∀ A, |annularField t ρ A (z A)| = sgn A * annularField t ρ A (z A) := fun A => by
    dsimp only [sgn]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  let Bad : Mat 4 2 → Set (OO 1) := fun A => {Q | 1 < graphWindow z S p (d * t) A Q}
  let Good : Mat 4 2 → Set (OO 1) := fun A => {Q | graphWindow z S p (d * t) A Q ≤ 1}
  have hBad_meas_prod : MeasurableSet {u : Mat 4 2 × OO 1 | u.2 ∈ Bad u.1} :=
    measurableSet_lt measurable_const (graphWindow_measurable hz hS p (d * t))
  have hGood_meas_prod : MeasurableSet {u : Mat 4 2 × OO 1 | u.2 ∈ Good u.1} :=
    measurableSet_le (graphWindow_measurable hz hS p (d * t)) measurable_const
  have hBad_meas : ∀ A, MeasurableSet (Bad A) := fun A =>
    graph_preimage_prodMk hBad_meas_prod measurable_const measurable_id
  have hGood_meas : ∀ A, MeasurableSet (Good A) := fun A =>
    graph_preimage_prodMk hGood_meas_prod measurable_const measurable_id
  have hBad_cap : ∀ A ∈ T, haarO 2 (Bad A) ≤ ENNReal.ofReal (D * t ^ a) := by
    intro A hA
    calc haarO 2 (Bad A)
        = ∫⁻ Q, (Bad A).indicator (fun _ => (1 : ℝ≥0∞)) Q ∂haarO 2 := by
          rw [lintegral_indicator (hBad_meas A), setLIntegral_const, one_mul]
      _ ≤ graphCap z S p (d * t) 1 A := by
          unfold graphCap
          refine lintegral_mono fun Q => ?_
          by_cases hQ : Q ∈ Bad A
          · rw [indicator_of_mem hQ, ENNReal.ofReal_one]
            exact le_min (le_of_lt hQ) le_rfl
          · rw [indicator_of_notMem hQ]; exact bot_le
      _ ≤ ENNReal.ofReal (D * t ^ a) := hcap A hA
  let wPsi : E 1 → ℝ := fun η => psiDyadic (t • emb1 η)
  have hwPsi_cont : Continuous wPsi := by
    unfold wPsi psiDyadic; simp only [smul_smul]
    exact ((cutoff_continuous' t).comp continuous_emb1).sub
      ((cutoff_continuous' (2 * t)).comp continuous_emb1)
  have hwPsi_zero : ∀ η : E 1, Real.sqrt 2 / t ≤ ‖η‖ → wPsi η = 0 := by
    intro η hη
    apply psiDyadic_eq_zero_of_sqrt_two_le_norm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_emb1]
    exact (div_le_iff₀' ht).mp hη
  have h_eta_int : Integrable (fun η : E 1 => ‖η‖ * |wPsi η|) volume := by
    refine (continuous_norm.mul hwPsi_cont.abs).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E 1) (Real.sqrt 2 / t)) fun η hη => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h; apply hη; simp [hwPsi_zero η h.le]
  have h_eta_bound : ∫⁻ η : E 1, ENNReal.ofReal (‖η‖ * |wPsi η|) ∂volume ≤
      ENNReal.ofReal (4 * t ^ (-(2 : ℝ))) := by
    let R1 : ℝ := Real.sqrt 2 / t
    have hR1 : 0 < R1 := by unfold R1; positivity
    have hpt : ∀ η : E 1, ENNReal.ofReal (‖η‖ * |wPsi η|) ≤
        (Metric.closedBall (0 : E 1) R1).indicator (fun _ => ENNReal.ofReal R1) η := by
      intro η
      by_cases hη : η ∈ Metric.closedBall (0 : E 1) R1
      · rw [indicator_of_mem hη]; rw [Metric.mem_closedBall, dist_zero_right] at hη
        apply ENNReal.ofReal_le_ofReal
        calc ‖η‖ * |wPsi η| ≤ R1 * 1 :=
              mul_le_mul hη (abs_psiDyadic_le_one _) (abs_nonneg _) hR1.le
          _ = R1 := mul_one _
      · rw [indicator_of_notMem hη]; rw [Metric.mem_closedBall, dist_zero_right] at hη
        rw [hwPsi_zero η (lt_of_not_ge hη).le, abs_zero, mul_zero, ENNReal.ofReal_zero]
    calc ∫⁻ η : E 1, ENNReal.ofReal (‖η‖ * |wPsi η|) ∂volume
        ≤ ∫⁻ η : E 1, (Metric.closedBall (0 : E 1) R1).indicator
            (fun _ => ENNReal.ofReal R1) η ∂volume := lintegral_mono hpt
      _ = ENNReal.ofReal R1 * volume (Metric.closedBall (0 : E 1) R1) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ = ENNReal.ofReal (4 * t ^ (-(2 : ℝ))) := by
          have hvol1 : (volume : Measure (E 1)) (Metric.closedBall (0 : E 1) R1) =
              ENNReal.ofReal (2 * R1) := by
            have hpre : Metric.closedBall (0 : E 1) R1 =
                (WithLp.ofLp : E 1 → Fin 1 → ℝ) ⁻¹'
                  (Set.univ.pi fun _ : Fin 1 => Set.Icc (-R1) R1) := by
              ext x
              simp only [Metric.mem_closedBall, dist_zero_right, mem_preimage,
                Set.mem_univ_pi, Set.mem_Icc]
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
                Real.norm_eq_abs]
              constructor
              · intro hx i; fin_cases i; exact abs_le.mp hx
              · intro hx; exact abs_le.mpr (hx 0)
            rw [hpre, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
              (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
              MeasureTheory.volume_pi_pi]
            simp only [Fin.prod_univ_one, Real.volume_Icc]
            congr 1; ring
          rw [hvol1, ← ENNReal.ofReal_mul hR1.le]
          congr 1; unfold R1
          rw [Real.rpow_neg ht.le, Real.rpow_two]
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp; nlinarith
  let Fkern : Mat 4 2 → OO 1 → E 1 → ℝ := fun A Q η =>
    ‖η‖ * wPsi η * wave (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))
  have hFkern_bound : ∀ A Q η, |Fkern A Q η| ≤ m * (‖η‖ * |wPsi η|) := by
    intro A Q η; dsimp only [Fkern]
    rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hpm : (ρ.map (PA A)).real univ = m := by
      rw [Measure.real, Measure.map_apply (measurable_PA_fixed A) MeasurableSet.univ, preimage_univ]
    have hw := (wave_bound (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))).trans_eq hpm
    calc ‖η‖ * |wPsi η| * |wave (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))|
        ≤ ‖η‖ * |wPsi η| * m := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = m * (‖η‖ * |wPsi η|) := by ring
  have h_ann_polar : ∀ A : Mat 4 2,
      |annularField t ρ A (z A)| ≤
        (2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹ *
          ((∫ Q in Bad A, ∫ η : E 1, |Fkern A Q η| ∂volume ∂haarO 2) +
            (∫ Q in Good A, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2)) := by
    intro A
    have hψ_int : Integrable (fun ξ : E 2 => psiDyadic (t • ξ) * wave (ρ.map (PA A)) (z A) ξ) := by
      have h1 := weighted_wave_integrable (cutoff_integrable' ht) (ρ.map (PA A)) (z A)
      have h2 := weighted_wave_integrable
        (cutoff_integrable' (show 0 < 2 * t by positivity)) (ρ.map (PA A)) (z A)
      have he : (fun ξ : E 2 => psiDyadic (t • ξ) * wave (ρ.map (PA A)) (z A) ξ) =
          fun ξ => cutoff (t • ξ) * wave (ρ.map (PA A)) (z A) ξ -
            cutoff ((2 * t) • ξ) * wave (ρ.map (PA A)) (z A) ξ := by
        funext ξ; rw [psiDyadic, smul_smul, sub_mul]
      rw [he]; exact h1.sub h2
    have hψ_meas : Measurable (fun ξ : E 2 => psiDyadic (t • ξ) * wave (ρ.map (PA A)) (z A) ξ) := by
      have hc1 : Continuous (fun ξ : E 2 => psiDyadic (t • ξ)) := by
        simp only [psiDyadic, smul_smul]
        exact (cutoff_continuous' t).sub (cutoff_continuous' (2 * t))
      have hc2 : Continuous (fun ξ : E 2 => wave (ρ.map (PA A)) (z A) ξ) :=
        (wave_continuous _).comp (continuous_const.prodMk continuous_id)
      exact (hc1.mul hc2).measurable
    have hpolA := polar_bochner_real hCpol hpol hψ_meas hψ_int
    have h_eq_F : ∀ Q η, ‖η‖ * (psiDyadic (t • rot Q⁻¹ (emb1 η)) *
        wave (ρ.map (PA A)) (z A) (rot Q⁻¹ (emb1 η))) = Fkern A Q η := by
      intro Q η; dsimp only [Fkern, wPsi]; rw [psiDyadic_rot_inv_emb1]; ring
    simp_rw [h_eq_F] at hpolA
    have hFk_int : Integrable (Function.uncurry (Fkern A)) ((haarO 2).prod volume) := by
      have hm_fk : Measurable (Function.uncurry (Fkern A)) := by
        have hw : Measurable (fun p : OO 1 × E 1 =>
            wave (ρ.map (PA A)) (z A) (rot p.1⁻¹ (emb1 p.2))) :=
          ((wave_continuous _).comp (continuous_const.prodMk continuous_id)).measurable.comp
            graph_rot_inv_emb1_meas
        exact ((continuous_norm.measurable.comp measurable_snd).mul
          (hwPsi_cont.measurable.comp measurable_snd)).mul hw
      have hdom : Integrable (fun p : OO 1 × E 1 => m * (‖p.2‖ * |wPsi p.2|))
          ((haarO 2).prod volume) := by
        simpa using (integrable_const (1 : ℝ) (μ := haarO 2)).mul_prod (h_eta_int.const_mul m)
      exact hdom.mono' hm_fk.aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]; exact hFkern_bound A p.1 p.2)
    have hQ_int : Integrable (fun Q => ∫ η : E 1, Fkern A Q η ∂volume) (haarO 2) :=
      hFk_int.integral_prod_left
    have hsplitQ : ∫ Q, (∫ η : E 1, sgn A * Fkern A Q η ∂volume) ∂haarO 2 =
        (∫ Q in Bad A, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2) +
          (∫ Q in Good A, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2) := by
      have hcompl : Good A = (Bad A)ᶜ := by ext Q; simp [Good, Bad]
      rw [hcompl]
      have hS_int : Integrable (fun Q => ∫ η : E 1, sgn A * Fkern A Q η ∂volume) (haarO 2) := by
        simp_rw [integral_const_mul]; exact hQ_int.const_mul (sgn A)
      exact (integral_add_compl (hBad_meas A) hS_int).symm
    have hbad_le : ∫ Q in Bad A, (∫ η : E 1, sgn A * Fkern A Q η ∂volume) ∂haarO 2 ≤
        ∫ Q in Bad A, ∫ η : E 1, |Fkern A Q η| ∂volume ∂haarO 2 := by
      have h1 : Integrable (fun Q => ∫ η : E 1, sgn A * Fkern A Q η ∂volume)
          ((haarO 2).restrict (Bad A)) := by
        simp_rw [integral_const_mul]; exact (hQ_int.const_mul (sgn A)).restrict
      have h2 : Integrable (fun Q => ∫ η : E 1, |Fkern A Q η| ∂volume)
          ((haarO 2).restrict (Bad A)) := (hFk_int.norm.integral_prod_left).restrict
      refine integral_mono h1 h2 fun Q => ?_
      refine (le_abs_self _).trans ?_
      rw [integral_const_mul, abs_mul, hsgn_abs, one_mul]
      exact abs_integral_le_integral_abs
    rw [hsgn_eq A]
    change sgn A * ((2 * Real.pi) ^ (-(2 : ℝ)) *
      ∫ ξ : E 2, psiDyadic (t • ξ) * wave (ρ.map (PA A)) (z A) ξ) ≤ _
    rw [hpolA, show sgn A * ((2 * Real.pi) ^ (-(2 : ℝ)) *
        (C_pol⁻¹ * ∫ Q, ∫ η : E 1, Fkern A Q η ∂volume ∂haarO 2)) =
        (2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹ *
          ∫ Q, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2 by
      simp_rw [integral_const_mul]; ring]
    rw [hsplitQ]
    exact mul_le_mul_of_nonneg_left (add_le_add hbad_le le_rfl) (by positivity)
  have hFk_meas_triple : Measurable (fun u : (Mat 4 2 × OO 1) × E 1 => Fkern u.1.1 u.1.2 u.2) := by
    have hrot : Measurable (fun u : (Mat 4 2 × OO 1) × E 1 => rot u.1.2⁻¹ (emb1 u.2)) :=
      measurable_comp_prodMk graph_rot_inv_emb1_meas (measurable_snd.comp measurable_fst) measurable_snd
    have hwave_y : ∀ y : E 2, Measurable (fun u : (Mat 4 2 × OO 1) × E 1 =>
        wave (ρ.map (PA u.1.1)) y (rot u.1.2⁻¹ (emb1 u.2))) := fun y => by
      have hph : Continuous (fun ξ : E 2 => phase y ξ) := by unfold phase; fun_prop
      exact Complex.continuous_re.measurable.comp
        ((measurable_comp_prodMk (graph_charFun_PA_meas ρ)
          (measurable_fst.comp measurable_fst) hrot).mul (hph.measurable.comp hrot))
    have hwave : Measurable (fun u : (Mat 4 2 × OO 1) × E 1 =>
        wave (ρ.map (PA u.1.1)) (z u.1.1) (rot u.1.2⁻¹ (emb1 u.2))) :=
      measurable_comp_finite_range hwave_y (hz.comp (measurable_fst.comp measurable_fst))
        (hfin.subset (by rintro _ ⟨u, rfl⟩; exact ⟨u.1.1, rfl⟩))
    exact ((continuous_norm.measurable.comp measurable_snd).mul
      (hwPsi_cont.measurable.comp measurable_snd)).mul hwave
  have hFk_int_triple : Integrable (fun u : (Mat 4 2 × OO 1) × E 1 => Fkern u.1.1 u.1.2 u.2)
      (((volume.restrict T).prod (haarO 2)).prod volume) := by
    haveI : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact hTfin.lt_top⟩
    have hdom : Integrable (fun u : (Mat 4 2 × OO 1) × E 1 => m * (‖u.2‖ * |wPsi u.2|))
        (((volume.restrict T).prod (haarO 2)).prod volume) := by
      simpa using (integrable_const (1 : ℝ) (μ := (volume.restrict T).prod (haarO 2))).mul_prod
        (h_eta_int.const_mul m)
    exact hdom.mono' hFk_meas_triple.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hFkern_bound u.1.1 u.1.2 u.2)
  let I_bad : ℝ≥0∞ := ENNReal.ofReal p *
    ∫⁻ A in T, ∫⁻ Q in Bad A, ∫⁻ η : E 1, ENNReal.ofReal |Fkern A Q η| ∂volume ∂haarO 2 ∂volume
  let I_good : ℝ≥0∞ := ENNReal.ofReal (p * |∫ A in T, ∫ Q in Good A,
    ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2 ∂volume|)
  have hI_real_le : graphPairing ρ t p z T ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹) * (I_bad + I_good) := by
    haveI : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact hTfin.lt_top⟩
    have hInt_ann : Integrable (fun A => |annularField t ρ A (z A)|) (volume.restrict T) := by
      obtain ⟨D₀, hD₀, hlp⟩ := lowPass_uniform
      refine (integrable_const (2 * D₀ * (t ^ 2)⁻¹ * m)).mono'
        h_ann_meas.abs.aestronglyMeasurable (ae_of_all _ fun A => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h := annular_uniform hD₀ hlp (fun _ : Unit => ρ) ht () A (z A)
      have he : sourceMass (fun _ : Unit => ρ) = m := by
        rw [sourceMass, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, Fintype.sum_unique]
      rwa [he] at h
    have hInt_bad : Integrable (fun A => ∫ Q in Bad A, ∫ η : E 1, |Fkern A Q η| ∂volume ∂haarO 2)
        (volume.restrict T) := by
      have h1 : Integrable (fun u : (Mat 4 2 × OO 1) × E 1 =>
          {v : Mat 4 2 × OO 1 | v.2 ∈ Bad v.1}.indicator (fun _ => |Fkern u.1.1 u.1.2 u.2|) u.1)
          (((volume.restrict T).prod (haarO 2)).prod volume) := by
        refine hFk_int_triple.norm.mono' ?_ (ae_of_all _ fun u => ?_)
        · have hm : Measurable (fun u : (Mat 4 2 × OO 1) × E 1 =>
              if u.1.2 ∈ Bad u.1.1 then |Fkern u.1.1 u.1.2 u.2| else 0) :=
            Measurable.ite (hBad_meas_prod.preimage measurable_fst) hFk_meas_triple.abs measurable_const
          refine hm.aestronglyMeasurable.congr (ae_of_all _ fun u => ?_)
          by_cases hu : u.1.2 ∈ Bad u.1.1 <;> simp [Set.indicator, hu]
        · by_cases hu : u.1.2 ∈ Bad u.1.1 <;> simp [Set.indicator, hu]
      refine h1.integral_prod_left.integral_prod_left.congr (ae_of_all _ fun A => ?_)
      dsimp only; symm; rw [← integral_indicator (hBad_meas A)]
      refine integral_congr_ae (ae_of_all _ fun Q => ?_)
      by_cases hQ : Q ∈ Bad A <;> simp [Set.indicator, hQ]
    have hInt_good : Integrable (fun A => ∫ Q in Good A, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2)
        (volume.restrict T) := by
      have h1 : Integrable (fun u : (Mat 4 2 × OO 1) × E 1 =>
          if u.1.2 ∈ Good u.1.1 then sgn u.1.1 * Fkern u.1.1 u.1.2 u.2 else 0)
          (((volume.restrict T).prod (haarO 2)).prod volume) := by
        refine hFk_int_triple.norm.mono' ?_ (ae_of_all _ fun u => ?_)
        · exact (Measurable.ite (hGood_meas_prod.preimage measurable_fst)
            ((hsgn_meas.comp (measurable_fst.comp measurable_fst)).mul hFk_meas_triple)
            measurable_const).aestronglyMeasurable
        · by_cases hu : u.1.2 ∈ Good u.1.1
          · simp [hu, abs_mul, hsgn_abs]
          · simp [hu]
      refine h1.integral_prod_left.integral_prod_left.congr (ae_of_all _ fun A => ?_)
      dsimp only; symm; rw [← integral_indicator (hGood_meas A)]
      refine integral_congr_ae (ae_of_all _ fun Q => ?_)
      by_cases hQ : Q ∈ Good A <;> simp [Set.indicator, hQ]
    have hreal_int : ∫ A in T, |annularField t ρ A (z A)| ≤
        (2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹ *
          ((∫ A in T, ∫ Q in Bad A, ∫ η : E 1, |Fkern A Q η| ∂volume ∂haarO 2) +
            |∫ A in T, ∫ Q in Good A, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2|) := by
      calc ∫ A in T, |annularField t ρ A (z A)|
          ≤ ∫ A in T, (2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹ *
              ((∫ Q in Bad A, ∫ η : E 1, |Fkern A Q η| ∂volume ∂haarO 2) +
                (∫ Q in Good A, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2)) :=
            integral_mono hInt_ann ((hInt_bad.add hInt_good).const_mul _) h_ann_polar
        _ = (2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹ *
              ((∫ A in T, ∫ Q in Bad A, ∫ η : E 1, |Fkern A Q η| ∂volume ∂haarO 2) +
                (∫ A in T, ∫ Q in Good A, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2)) := by
            rw [integral_const_mul, integral_add hInt_bad hInt_good]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_abs_self _)) (by positivity)
    have hBad_ofReal : ENNReal.ofReal
        (∫ A in T, ∫ Q in Bad A, ∫ η : E 1, |Fkern A Q η| ∂volume ∂haarO 2) ≤
        ∫⁻ A in T, ∫⁻ Q in Bad A, ∫⁻ η : E 1, ENNReal.ofReal |Fkern A Q η| ∂volume ∂haarO 2 ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hInt_bad
        (ae_of_all _ fun A => integral_nonneg fun Q => integral_nonneg fun η => abs_nonneg _)]
      refine lintegral_mono fun A => ?_
      have hInt_bad_Q : Integrable (fun Q => ∫ η : E 1, |Fkern A Q η| ∂volume)
          ((haarO 2).restrict (Bad A)) := by
        have hdom : Integrable (fun Q : OO 1 => m * ∫ η : E 1, ‖η‖ * |wPsi η| ∂volume)
            ((haarO 2).restrict (Bad A)) := integrable_const _
        refine hdom.mono' ?_ (ae_of_all _ fun Q => ?_)
        · exact ((measurable_comp_prodMk3 hFk_meas_triple
            measurable_const measurable_fst measurable_snd).abs.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _), ← integral_const_mul]
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (h_eta_int.const_mul m) (ae_of_all _ fun η => hFkern_bound A Q η)
      rw [ofReal_integral_eq_lintegral_ofReal hInt_bad_Q
        (ae_of_all _ fun Q => integral_nonneg fun _ => abs_nonneg _)]
      refine lintegral_mono fun Q => ?_
      have hInt_bad_eta : Integrable (fun η : E 1 => |Fkern A Q η|) volume := by
        refine (h_eta_int.const_mul m).mono' ?_ (ae_of_all _ fun η => ?_)
        · exact (measurable_comp_prodMk3 hFk_meas_triple
            measurable_const measurable_const measurable_id).abs.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hFkern_bound A Q η
      exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hInt_bad_eta
        (ae_of_all _ fun _ => abs_nonneg _))
    unfold graphPairing
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_ann (ae_of_all _ fun _ => abs_nonneg _)]
    calc ENNReal.ofReal p * ENNReal.ofReal (∫ A in T, |annularField t ρ A (z A)|)
        ≤ ENNReal.ofReal p * ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹ *
            ((∫ A in T, ∫ Q in Bad A, ∫ η : E 1, |Fkern A Q η| ∂volume ∂haarO 2) +
              |∫ A in T, ∫ Q in Good A, ∫ η : E 1, sgn A * Fkern A Q η ∂volume ∂haarO 2|)) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal hreal_int) _
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹) *
            (ENNReal.ofReal p *
                ENNReal.ofReal (∫ A in T, ∫ Q in Bad A, ∫ η : E 1, |Fkern A Q η| ∂volume ∂haarO 2) +
              I_good) := by
          unfold I_good
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
            (integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)
            (abs_nonneg _), mul_left_comm, mul_add, ENNReal.ofReal_mul hp.le]
      _ ≤ _ := mul_le_mul_right (add_le_add (mul_le_mul_right hBad_ofReal _) le_rfl) _
  have hSource_polar := graph_fourier_terminal_source hb hCpol ht hpol ρ
  have hBad_sq : I_bad ^ 2 ≤ graphSourceEnergy (4 * b) t ρ * ENNReal.ofReal (C_bad * n * t ^ (a - 2)) :=
    graph_fourier_terminal_bad hb hCpol hD ht hp hp1 hn0 ρ z S T hT hTS hTbox hmass
      Bad hBad_meas_prod hBad_meas hBad_cap h_eta_bound hSource_polar
  have hGood_sq : I_good ^ 2 ≤ graphSourceEnergy (4 * b) t ρ * ENNReal.ofReal (C_good * n * t ^ (a - 2)) :=
    graph_fourier_terminal_good hb hd hD hCpol hKint ht hp hn0 htsum ρ z S T hz hfin hS hT hTS
      hTbox hTfin hmass hcap sgn hsgn_meas hsgn_abs h_eta_int hFk_meas_triple hFk_int_triple
      hSource_polar
  calc graphPairing ρ t p z T ^ 2
      ≤ (ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹) * (I_bad + I_good)) ^ 2 :=
        pow_le_pow_left' hI_real_le 2
    _ = ENNReal.ofReal (((2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹) ^ 2) * (I_bad + I_good) ^ 2 := by
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity)]
    _ ≤ ENNReal.ofReal (((2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹) ^ 2) *
          ((2 : ℝ≥0∞) * (I_bad ^ 2 + I_good ^ 2)) :=
        mul_le_mul_right (by
          have h2 : ∀ x y : ℝ≥0∞, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
            intro x y
            by_cases hx : x = ∞
            · subst hx; simp
            by_cases hy : y = ∞
            · subst hy; simp
            rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy,
              ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            apply ENNReal.ofReal_le_ofReal
            nlinarith [sq_nonneg (x.toReal - y.toReal)]
          exact h2 I_bad I_good) _
    _ ≤ ENNReal.ofReal (((2 * Real.pi) ^ (-(2 : ℝ)) * C_pol⁻¹) ^ 2) *
          ((2 : ℝ≥0∞) * (graphSourceEnergy (4 * b) t ρ * ENNReal.ofReal (C_bad * n * t ^ (a - 2)) +
            graphSourceEnergy (4 * b) t ρ * ENNReal.ofReal (C_good * n * t ^ (a - 2)))) :=
        mul_le_mul_right (mul_le_mul_right (add_le_add hBad_sq hGood_sq) _) _
    _ = graphSourceEnergy (4 * b) t ρ * ENNReal.ofReal (C_tot ^ 2 * n * t ^ (a - 2)) := by
        rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
          mul_left_comm (2 : ℝ≥0∞), mul_left_comm (ENNReal.ofReal _),
          ← mul_assoc (ENNReal.ofReal _), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        unfold C_tot
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring

private lemma graph_fourier_transverse {R b K s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hε : 0 < ε) (hε' : ε ≤ 0.001)
    (d D : ℝ) (hd : 1 ≤ d) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K → (ρ univ).toReal ≤ K →
        ∀ t σ : ℝ, 0 < t → t < 1 / 2 → 0 ≤ σ → 0.389 * σ < 2 →
          K * t ^ 2 < (ρ univ).toReal * (t ^ σ) ^ (0.389 : ℝ) →
          ∀ (z : Mat 4 2 → E 2) (S T : Set (Mat 4 2)) (p δ : ℝ),
            Measurable z → (Set.range z).Finite →
            MeasurableSet S → S ⊆ box 4 2 b →
            MeasurableSet T → T ⊆ S →
            0 < p → p ≤ 1 → 0 ≤ δ →
            ENNReal.ofReal p * volume S ≤ ENNReal.ofReal ((ρ univ).toReal * t ^ σ) →
            let m := (ρ univ).toReal
            let n := m * t ^ σ
            let a := 0.5 + 0.222 * σ
            let L := t ^ (a - δ)
            let I := graphPairing ρ t p z T
            L < 1 →
            (∀ A ∈ S, haarO 2 {Q | ENNReal.ofReal L <
              graphWindow z S p (d * t) A Q} ≤ ENNReal.ofReal (D * t ^ δ)) →
            (∀ A ∈ T, ENNReal.ofReal (t ^ (δ + ε / 4)) <
              haarO 2 {Q | ENNReal.ofReal L <
                graphWindow z S p (d * t / 4) A Q}) →
            ∃ β : ℝ, 0 ≤ β ∧ β ≤ δ + ε / 4 ∧
              I ^ 2 ≤ ENNReal.ofReal
                (C ^ 2 * (m * n) * t ^ (graphBandPower s σ δ β - 1.5 * ε)) :=
  graph_fourier_transverse_of_source hR hb hK hs_lo hs_hi hε hε' d D hd hD
    (fun _ _ hClist hCdom => kakang_transverse_source hR hb hK hs_lo hs_hi hClist hCdom)

private lemma graph_fourier_local {R b K s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hε : 0 < ε) (hε' : ε ≤ 0.001)
    (d D : ℝ) (hd : 1 ≤ d) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K → (ρ univ).toReal ≤ K →
        ∀ t σ : ℝ, 0 < t → t < 1 / 2 → 0 ≤ σ → 0.389 * σ < 2 →
          K * t ^ 2 < (ρ univ).toReal * (t ^ σ) ^ (0.389 : ℝ) →
          ∀ (z : Mat 4 2 → E 2) (S T : Set (Mat 4 2)) (p δ : ℝ),
            Measurable z → (Set.range z).Finite →
            MeasurableSet S → S ⊆ box 4 2 b →
            MeasurableSet T → T ⊆ S →
            0 < p → p ≤ 1 → 0 ≤ δ →
            ENNReal.ofReal p * volume S ≤ ENNReal.ofReal ((ρ univ).toReal * t ^ σ) →
            let m := (ρ univ).toReal
            let n := m * t ^ σ
            let a := 0.5 + 0.222 * σ
            let L := t ^ (a - δ)
            let I := graphPairing ρ t p z T
            ((∀ A ∈ T, graphCap z S p (d * t) 1 A ≤
                ENNReal.ofReal (D * t ^ a)) →
              I ^ 2 ≤ graphSourceEnergy (4 * b) t ρ *
                ENNReal.ofReal (C ^ 2 * n * t ^ (a - 2))) ∧
            (L < 1 →
              (∀ A ∈ S, haarO 2 {Q | ENNReal.ofReal L <
                graphWindow z S p (d * t) A Q} ≤ ENNReal.ofReal (D * t ^ δ)) →
              (∀ A ∈ T, ENNReal.ofReal (t ^ (δ + ε / 4)) <
                haarO 2 {Q | ENNReal.ofReal L <
                  graphWindow z S p (d * t / 4) A Q}) →
              ∃ β : ℝ, 0 ≤ β ∧ β ≤ δ + ε / 4 ∧
                I ^ 2 ≤ ENNReal.ofReal
                  (C ^ 2 * (m * n) * t ^ (graphBandPower s σ δ β - 1.5 * ε))) := by
  obtain ⟨C₁, hC₁, hterm⟩ := graph_fourier_terminal hb hd hD
  obtain ⟨C₂, hC₂, htr⟩ := graph_fourier_transverse hR hb hK hs_lo hs_hi hε hε' d D hd hD
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro ρ _ hsupp hfr hm t σ ht ht2 hσ hσ' hreg z S T p δ hz hfin hS hbox hT hTS hp hp1 hδ hmass
  refine ⟨fun hcap => ?_, fun hL hup hlo => ?_⟩
  · refine (hterm ρ t σ ht ht2 hσ z S T p hz hfin hS hbox hT hTS hp hp1 hmass hcap).trans ?_
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    have hle : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hn : 0 ≤ (ρ univ).toReal * t ^ σ := by positivity
    gcongr
  · obtain ⟨β, hβ, hβ', hbd⟩ := htr ρ hsupp hfr hm t σ ht ht2 hσ hσ' hreg
      z S T p δ hz hfin hS hbox hT hTS hp hp1 hδ hmass hL hup hlo
    refine ⟨β, hβ, hβ', hbd.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hle : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hm0 : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
    have hn0 : 0 ≤ (ρ univ).toReal * t ^ σ := by positivity
    gcongr

private lemma scalar_graph_band_pairing {R b K s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hε : 0 < ε) (hε' : ε ≤ 0.001)
    (d D : ℝ) (hd : 1 ≤ d) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K → (ρ univ).toReal ≤ K →
        ∀ t σ : ℝ, 0 < t → t < 1 / 2 → 0 ≤ σ → 0.389 * σ < 2 →
          K * t ^ 2 < (ρ univ).toReal * (t ^ σ) ^ (0.389 : ℝ) →
          ∀ (z : Mat 4 2 → E 2) (S : Set (Mat 4 2)) (p δ : ℝ),
            Measurable z → (Set.range z).Finite →
            MeasurableSet S → S ⊆ box 4 2 b → 0 < p → p ≤ 1 → 0 ≤ δ →
            ENNReal.ofReal p * volume S ≤ ENNReal.ofReal ((ρ univ).toReal * t ^ σ) →
            (∀ A ∈ S, graphCap z S p (d * t)
              (t ^ (0.5 + 0.222 * σ - δ)) A ≤
                ENNReal.ofReal (D * t ^ (0.5 + 0.222 * σ))) →
            let m := (ρ univ).toReal
            let n := m * t ^ σ
            let L := t ^ (0.5 + 0.222 * σ - δ)
            let T := graphExcess z S p (d * t / 4) L (t ^ (δ + ε / 4))
            let I := graphPairing ρ t p z T
            (1 ≤ L ∧ I ^ 2 ≤ ENNReal.ofReal
              (C ^ 2 * (m * n) * t ^ (s - 2 + (0.5 + 0.222 * σ - 2)))) ∨
            (L < 1 ∧ ∃ β : ℝ, 0 ≤ β ∧ β ≤ δ + ε / 4 ∧
              I ^ 2 ≤ ENNReal.ofReal
                (C ^ 2 * (m * n) * t ^ (graphBandPower s σ δ β - 1.5 * ε))) := by
  obtain ⟨A, hA, hsource⟩ := graph_source_square (s := s) (show 0 < 4 * b by positivity) hK
    (by linarith) (by linarith)
  obtain ⟨C, hC, hlocal⟩ := graph_fourier_local hR hb hK
    hs_lo hs_hi hε hε' d D hd hD
  refine ⟨(A + 1) * C, by positivity, ?_⟩
  intro ρ _ hsupp hfr hm t σ ht ht2 hσ hσ' hreg
    z S p δ hz hfin hS hbox hp hp1 hδ hmass hcap
  let m := (ρ univ).toReal
  let n := m * t ^ σ
  let a := 0.5 + 0.222 * σ
  let L := t ^ (a - δ)
  let T := graphExcess z S p (d * t / 4) L (t ^ (δ + ε / 4))
  let I := graphPairing ρ t p z T
  have hm₀ : 0 ≤ m := ENNReal.toReal_nonneg
  have hn₀ : 0 ≤ n := by unfold n; positivity
  have hT : T ⊆ S := fun _ h => h.1
  have hTm : MeasurableSet T :=
    graphExcess_measurable hz hS p (d * t / 4) L (t ^ (δ + ε / 4))
  obtain ⟨hterminal, htransverse⟩ := hlocal ρ hsupp hfr hm t σ ht ht2
    hσ hσ' hreg z S T p δ hz hfin hS hbox hTm hT hp hp1 hδ hmass
  by_cases hL : 1 ≤ L
  · refine Or.inl ⟨hL, ?_⟩
    have hcap₁ : ∀ A' ∈ T, graphCap z S p (d * t) 1 A' ≤
        ENNReal.ofReal (D * t ^ a) := by
      intro A' hA'
      refine le_trans ?_ (hcap A' (hT hA'))
      unfold graphCap
      apply lintegral_mono
      intro Q
      exact min_le_min le_rfl (ENNReal.ofReal_le_ofReal hL)
    have hE : graphSourceEnergy (4 * b) t ρ ≤
        ENNReal.ofReal (A * m * t ^ (s - 2)) :=
      hsource ρ hfr hm t ht
    have hA' : A ≤ (A + 1) ^ 2 := by nlinarith [sq_nonneg A]
    calc
      I ^ 2 ≤ graphSourceEnergy (4 * b) t ρ *
          ENNReal.ofReal (C ^ 2 * n * t ^ (a - 2)) :=
        hterminal hcap₁
      _ ≤ ENNReal.ofReal (A * m * t ^ (s - 2)) *
          ENNReal.ofReal (C ^ 2 * n * t ^ (a - 2)) :=
        mul_le_mul' hE le_rfl
      _ = ENNReal.ofReal (A * m * t ^ (s - 2) *
          (C ^ 2 * n * t ^ (a - 2))) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A * m * t ^ (s - 2))]
      _ ≤ ENNReal.ofReal (((A + 1) * C) ^ 2 * (m * n) *
          t ^ (s - 2 + (a - 2))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_add ht]
        calc
          _ ≤ (A + 1) ^ 2 * m * t ^ (s - 2) *
              (C ^ 2 * n * t ^ (a - 2)) := by
            gcongr
          _ = _ := by ring
  · have hL' := lt_of_not_ge hL
    have hupper : ∀ A' ∈ S, haarO 2 {Q | ENNReal.ofReal L <
        graphWindow z S p (d * t) A' Q} ≤ ENNReal.ofReal (D * t ^ δ) := by
      intro A' hA'
      exact graphCap_markov (a := a) (δ := δ) hz hS ht hD A' (hcap A' hA')
    have hlower : ∀ A' ∈ T, ENNReal.ofReal (t ^ (δ + ε / 4)) <
        haarO 2 {Q | ENNReal.ofReal L <
          graphWindow z S p (d * t / 4) A' Q} := by
      intro A' hA'
      exact hA'.2.resolve_left hL
    obtain ⟨β, hβ, hβ', hpair⟩ := htransverse hL' hupper hlower
    refine Or.inr ⟨hL', β, hβ, hβ', hpair.trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    have hC' : C ≤ (A + 1) * C :=
      le_mul_of_one_le_left hC.le (by linarith)
    change C ^ 2 * (m * n) * t ^ (graphBandPower s σ δ β - 1.5 * ε) ≤
      ((A + 1) * C) ^ 2 * (m * n) * t ^ (graphBandPower s σ δ β - 1.5 * ε)
    gcongr

private lemma scalar_angular_one_scale {R b K s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hε : 0 < ε) (hε' : ε ≤ 0.001)
    (d D γ : ℝ) (hd : 1 ≤ d) (hD : 0 < D) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K → (ρ univ).toReal ≤ K →
        ∀ t σ : ℝ, 0 < t → t < 1 / 2 → 0 ≤ σ → 0.389 * σ < 2 →
          K * t ^ 2 < (ρ univ).toReal * (t ^ σ) ^ (0.389 : ℝ) →
          ∀ (z : Mat 4 2 → E 2) (S : Set (Mat 4 2)) (p δ : ℝ),
            Measurable z → (Set.range z).Finite →
            MeasurableSet S → S ⊆ box 4 2 b → 0 < p → p ≤ 1 → 0 ≤ δ →
            ENNReal.ofReal p * volume S ≤ ENNReal.ofReal ((ρ univ).toReal * t ^ σ) →
            (∀ A ∈ S, C * t ^ (-(3.5 - s) / 2 - ε - 0.389 * σ) <
              |annularField t ρ A (z A)|) →
            (∀ A ∈ S, graphCap z S p (d * t)
              (t ^ (0.5 + 0.222 * σ - δ)) A ≤
                ENNReal.ofReal (D * t ^ (0.5 + 0.222 * σ))) →
            ENNReal.ofReal p * volume (graphExcess z S p (d * t / 4)
              (t ^ (0.5 + 0.222 * σ - δ)) (t ^ (δ + ε / 4))) ≤
                ENNReal.ofReal (γ * ((ρ univ).toReal * t ^ σ)) := by
  obtain ⟨C, hC, hpair⟩ := scalar_graph_band_pairing hR hb hK
    hs_lo hs_hi hε hε' d D hd hD
  refine ⟨C / γ, by positivity, ?_⟩
  intro ρ _ hsupp hfr hm t σ ht ht2 hσ hσ' hreg
    z S p δ hz hfin hS hbox hp hp1 hδ hmass hlarge hcap
  let m := (ρ univ).toReal
  let n := m * t ^ σ
  let L := t ^ (0.5 + 0.222 * σ - δ)
  let T := graphExcess z S p (d * t / 4) L (t ^ (δ + ε / 4))
  have hm₀ : 0 ≤ m := ENNReal.toReal_nonneg
  have hn₀ : 0 ≤ n := by unfold n; positivity
  have hT : T ⊆ S := fun _ h => h.1
  have hTfin : volume T ≠ ∞ :=
    ne_of_lt ((measure_mono (hT.trans hbox)).trans_lt (box_volume_finite b))
  have hraw := hpair ρ hsupp hfr hm t σ ht ht2 hσ hσ' hreg
    z S p δ hz hfin hS hbox hp hp1 hδ hmass hcap
  have hscale (a : ℝ)
      (ha : -(3.5 - s) + 0.222 * σ - 2 * ε ≤ a) :
      ENNReal.ofReal (C ^ 2 * (m * n) * t ^ a) ≤
        ENNReal.ofReal (C ^ 2 * (m * n) *
          t ^ (-(3.5 - s) + 0.222 * σ - 2 * ε)) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge ht (by linarith) ha
  refine graph_pairing_consequence (ρ := ρ) (t := t) (p := p)
    (C := C) (γ := γ) (m := m) (n := n) (s := s) (σ := σ) (ε := ε)
    z hS hT hTfin ht hp hC hγ hm₀ rfl hlarge ?_
  rcases hraw with ⟨_, hterminal⟩ | ⟨_, β, hβ, hβ', hband⟩
  · exact hterminal.trans (hscale (s - 2 + (0.5 + 0.222 * σ - 2))
      (by linarith))
  · exact hband.trans (hscale (graphBandPower s σ δ β - 1.5 * ε)
      (graphBandPower_le hs_lo hs_hi hδ hβ hβ' hε))

private lemma scalar_angular_descent {R b K s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hε : 0 < ε) (hε' : ε ≤ 0.001) (j : ℕ) :
    ∀ D γ δ : ℝ, 0 < D → 0 < γ → 0 ≤ δ →
      2 ≤ δ + (j : ℝ) * (ε / 4) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
          ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
          Frost ρ s K → (ρ univ).toReal ≤ K →
          ∀ t σ : ℝ, 0 < t → t < 1 / 2 → 0 ≤ σ → 0.389 * σ < 2 →
            K * t ^ 2 < (ρ univ).toReal * (t ^ σ) ^ (0.389 : ℝ) →
            ∀ (z : Mat 4 2 → E 2) (S : Set (Mat 4 2)) (p : ℝ),
              Measurable z → (Set.range z).Finite →
              MeasurableSet S → S ⊆ box 4 2 b → 0 < p → p ≤ 1 →
              ENNReal.ofReal p * volume S ≤ ENNReal.ofReal ((ρ univ).toReal * t ^ σ) →
              (∀ A ∈ S, C * t ^ (-(3.5 - s) / 2 - ε - 0.389 * σ) <
                |annularField t ρ A (z A)|) →
              (∀ A ∈ S, graphCap z S p ((4 : ℝ) ^ j * t)
                (t ^ (0.5 + 0.222 * σ - δ)) A ≤
                  ENNReal.ofReal (D * t ^ (0.5 + 0.222 * σ))) →
              ENNReal.ofReal p * volume S ≤
                ENNReal.ofReal (γ * ((ρ univ).toReal * t ^ σ)) := by
  classical
  induction j with
  | zero =>
    intro D γ δ hD hγ hδ hend
    obtain ⟨C, hC, hstep⟩ := scalar_angular_one_scale hR hb hK
      hs_lo hs_hi hε hε' 1 D γ le_rfl hD hγ
    refine ⟨C, hC, ?_⟩
    intro ρ _ hsupp hfr hm t σ ht ht2 hσ hσ' hreg
      z S p hz hfin hS hbox hp hp1 hmass hlarge hcap
    simp only [pow_zero] at hcap
    have h := hstep ρ hsupp hfr hm t σ ht ht2 hσ hσ' hreg
      z S p δ hz hfin hS hbox hp hp1 hδ hmass hlarge hcap
    have hL : 1 ≤ t ^ (0.5 + 0.222 * σ - δ) := by
      simp only [Nat.cast_zero, zero_mul, add_zero] at hend
      calc
        1 = t ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht (by linarith)
          (by linarith)
    refine le_trans ?_ h
    apply mul_le_mul_right
    exact measure_mono fun A hA => ⟨hA, Or.inl hL⟩
  | succ j ih =>
    intro D γ δ hD hγ hδ hend
    have hend' : 2 ≤ δ + ε / 4 + (j : ℝ) * (ε / 4) := by
      rw [Nat.cast_succ] at hend
      linarith
    obtain ⟨C₁, hC₁, hstep⟩ := scalar_angular_one_scale hR hb hK
      hs_lo hs_hi hε hε' ((4 : ℝ) ^ (j + 1)) D (γ / 2)
      (one_le_pow₀ (by norm_num)) hD (by positivity)
    obtain ⟨C₂, hC₂, hnext⟩ := ih (D + 1) (γ / 2) (δ + ε / 4)
      (by positivity) (by positivity) (by positivity) hend'
    refine ⟨C₁ + C₂, by positivity, ?_⟩
    intro ρ _ hsupp hfr hm t σ ht ht2 hσ hσ' hreg
      z S p hz hfin hS hbox hp hp1 hmass hlarge hcap
    let a := 0.5 + 0.222 * σ
    let r := (4 : ℝ) ^ (j + 1) * t
    let B := graphExcess z S p (r / 4) (t ^ (a - δ)) (t ^ (δ + ε / 4))
    let U := toMeasurable volume B
    let T := S \ U
    have hT : T ⊆ S := fun _ h => h.1
    have hTm : MeasurableSet T :=
      hS.diff (measurableSet_toMeasurable _ _)
    have hr : 0 < r := by unfold r; positivity
    have hr' : r / 4 = (4 : ℝ) ^ j * t := by
      unfold r
      rw [pow_succ]
      ring
    have hB : ENNReal.ofReal p * volume B ≤
        ENNReal.ofReal (γ / 2 * ((ρ univ).toReal * t ^ σ)) := by
      refine hstep ρ hsupp hfr hm t σ ht ht2 hσ hσ' hreg
        z S p δ hz hfin hS hbox hp hp1 hδ hmass ?_ hcap
      intro A hA
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le)
          (by positivity)) (hlarge A hA)
    have hcap' : ∀ A ∈ T, graphCap z T p ((4 : ℝ) ^ j * t)
        (t ^ (0.5 + 0.222 * σ - (δ + ε / 4))) A ≤
          ENNReal.ofReal ((D + 1) * t ^ (0.5 + 0.222 * σ)) := by
      intro A hA
      have hnot : A ∉ B := fun h => hA.2 (subset_toMeasurable _ _ h)
      rw [← hr']
      exact graphCap_step (a := a) (δ := δ) («λ» := ε / 4)
        z hT hr ht hD A hA.1 (hcap A hA.1) hnot
    have hcostT : ENNReal.ofReal p * volume T ≤
        ENNReal.ofReal (γ / 2 * ((ρ univ).toReal * t ^ σ)) := by
      refine hnext ρ hsupp hfr hm t σ ht ht2 hσ hσ' hreg
        z T p hz hfin hTm (hT.trans hbox) hp hp1
        ((mul_le_mul_right (measure_mono hT) _).trans hmass) ?_ hcap'
      intro A hA
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le)
          (by positivity)) (hlarge A (hT hA))
    have hvol : volume S ≤ volume B + volume T := by
      have hsub : S ⊆ U ∪ T := by
        intro A hA
        by_cases hu : A ∈ U
        · exact Or.inl hu
        · exact Or.inr ⟨hA, hu⟩
      calc
        _ ≤ volume (U ∪ T) := measure_mono hsub
        _ ≤ volume U + volume T := measure_union_le _ _
        _ = _ := by unfold U; rw [measure_toMeasurable]
    refine (mul_le_mul_right hvol _).trans ?_
    rw [mul_add]
    refine (add_le_add hB hcostT).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply congrArg ENNReal.ofReal
    ring

private lemma scalar_angular_finite {R b K s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hε : 0 < ε) (hε' : ε ≤ 0.001) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K → (ρ univ).toReal ≤ K →
        ∀ t σ : ℝ, 0 < t → t < 1 / 2 → 0 ≤ σ → 0.389 * σ < 2 →
          K * t ^ 2 < (ρ univ).toReal * (t ^ σ) ^ (0.389 : ℝ) →
          ∀ Y : Finset (E 2),
            (volume.restrict (box 4 2 b))
              {A | ∃ y ∈ Y, C * t ^ (-(3.5 - s) / 2 - ε - 0.389 * σ) <
                |annularField t ρ A y|} ≤
              ENNReal.ofReal ((ρ univ).toReal * t ^ σ) := by
  classical
  obtain ⟨j, hj⟩ := exists_nat_ge (2 / (ε / 4))
  have hend : (2 : ℝ) ≤ 0 + (j : ℝ) * (ε / 4) := by
    rw [zero_add]
    exact (div_le_iff₀ (by positivity : 0 < ε / 4)).mp hj
  obtain ⟨C, hC, hdesc⟩ := scalar_angular_descent hR hb hK
    hs_lo hs_hi hε hε' j 1 (1 / 2) 0
      (by norm_num) (by norm_num) le_rfl hend
  refine ⟨C, hC, ?_⟩
  intro ρ _ hsupp hfr hm t σ ht ht2 hσ hσ' hreg Y
  let L := C * t ^ (-(3.5 - s) / 2 - ε - 0.389 * σ)
  let N := (ρ univ).toReal * t ^ σ
  let E₀ := {A : Mat 4 2 | ∃ y ∈ Y, L < |annularField t ρ A y|}
  let S := E₀ ∩ box 4 2 b
  obtain ⟨hE, z, hz, hfin, hsel⟩ := finite_graph_selection
    (fun A y => annularField t ρ A y)
    (annular_measurable_matrix ρ t) L Y
  have hS : MeasurableSet S := hE.inter (measurable_matrix_box b)
  have hbox : S ⊆ box 4 2 b := inter_subset_right
  have htop : volume S ≠ ∞ :=
    ne_of_lt ((measure_mono hbox).trans_lt (box_volume_finite b))
  have hm' : 0 < (ρ univ).toReal := by
    by_contra! h
    have hnon := mul_nonpos_of_nonpos_of_nonneg h
      (by positivity : 0 ≤ (t ^ σ) ^ (0.389 : ℝ))
    exact hreg.not_ge (hnon.trans (by positivity))
  have hN : 0 < N := by unfold N; positivity
  change (volume.restrict (box 4 2 b)) E₀ ≤ ENNReal.ofReal N
  rw [Measure.restrict_apply hE]
  change volume S ≤ ENNReal.ofReal N
  by_contra! hlarge
  have hvol : N < (volume S).toReal := by
    by_contra! h
    apply hlarge.not_ge
    exact (ENNReal.ofReal_toReal htop).symm.le.trans
      (ENNReal.ofReal_le_ofReal h)
  let p := N / (volume S).toReal
  have hv : 0 < (volume S).toReal := hN.trans hvol
  have hp : 0 < p := div_pos hN hv
  have hp1 : p ≤ 1 := (div_le_one hv).2 hvol.le
  have he : ENNReal.ofReal p * volume S = ENNReal.ofReal N := by
    calc
      _ = ENNReal.ofReal p * ENNReal.ofReal (volume S).toReal := by
        rw [ENNReal.ofReal_toReal htop]
      _ = _ := by
        rw [← ENNReal.ofReal_mul hp.le]
        unfold p
        rw [div_mul_cancel₀ _ hv.ne']
  have hcost := hdesc ρ hsupp hfr hm t σ ht ht2 hσ hσ' hreg
    z S p hz hfin hS hbox hp hp1 he.le
    (fun A hA => hsel A hA.1)
    (by
      intro A _
      rw [sub_zero, one_mul]
      exact graphCap_initial z S p _ _ A)
  rw [he] at hcost
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
  change (ENNReal.ofReal N).toReal ≤
    (ENNReal.ofReal (1 / 2 * N)).toReal at hreal
  rw [ENNReal.toReal_ofReal hN.le, ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith

private lemma scalar_angular_level {R b C_ball s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound ρ s C_ball →
        ∀ t u : ℝ, 0 < t → t < 1 → t ^ 6 < u → u ≤ 1 →
          (volume.restrict (box 4 2 b))
            {A | ∃ y : E 2, C * t ^ (-(3.5 - s) / 2 - ε) /
              u ^ (0.389 : ℝ) < |annularField t ρ A y|} ≤
            ENNReal.ofReal ((ρ univ).toReal * u) := by
  obtain ⟨K, hK, hmass⟩ := bounded_source_mass (R := R) (s := s) hCb
  obtain ⟨D, hD, hlp⟩ := lowPass_uniform
  let B := C_ball + K
  let e := min ε 0.001
  have hB : 0 < B := by unfold B; positivity
  have he : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he' : e ≤ 0.001 := min_le_right _ _
  obtain ⟨C, hC, hlevel⟩ :=
    scalar_angular_finite hR hb hB hs_lo hs_hi he he'
  refine ⟨C + 8 * D * B, by positivity, ?_⟩
  intro ρ _ hsupp hball t u ht ht1 hu6 hu1
  let m := (ρ univ).toReal
  let q := -(3.5 - s) / 2 - ε
  let v := u ^ (0.389 : ℝ)
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hu : 0 < u := lt_trans (by positivity) hu6
  have hv : 0 < v := by unfold v; positivity
  have hv1 : v ≤ 1 := Real.rpow_le_one hu.le hu1 (by norm_num)
  have hmK : ρ univ ≤ ENNReal.ofReal K := hmass ρ hsupp hball
  have hKB : K ≤ B := le_add_of_nonneg_left hCb.le
  have hmB : m ≤ B :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hmK).trans_eq
      (ENNReal.toReal_ofReal hK.le)).trans hKB
  have hq : 1 ≤ t ^ q := by
    calc
      1 = t ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht ht1.le
        (by unfold q; linarith)
  have htop (A : Mat 4 2) (y : E 2) :
      |annularField t ρ A y| ≤ 2 * D * (t ^ 2)⁻¹ * m := by
    have h := annular_uniform hD hlp (fun _ : Unit => ρ) ht () A y
    have heq : sourceMass (fun _ : Unit => ρ) = m := by
      rw [sourceMass, Measure.sum_apply _ MeasurableSet.univ,
        tsum_fintype, Fintype.sum_unique]
    rw [heq] at h
    exact h
  change (volume.restrict (box 4 2 b))
    {A | ∃ y : E 2, (C + 8 * D * B) * t ^ q / v <
      |annularField t ρ A y|} ≤ ENNReal.ofReal (m * u)
  by_cases htriv : m * v ≤ 4 * B * t ^ 2
  · have hthreshold :
        2 * D * (t ^ 2)⁻¹ * m ≤ (C + 8 * D * B) * t ^ q / v := by
      rw [le_div_iff₀ hv]
      calc
        _ = 2 * D * (t ^ 2)⁻¹ * (m * v) := by ring
        _ ≤ 2 * D * (t ^ 2)⁻¹ * (4 * B * t ^ 2) :=
          mul_le_mul_of_nonneg_left htriv (by positivity)
        _ = 8 * D * B := by field_simp <;> ring
        _ ≤ C + 8 * D * B := le_add_of_nonneg_left hC.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hq
    have hempty :
        {A | ∃ y : E 2, (C + 8 * D * B) * t ^ q / v <
          |annularField t ρ A y|} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro A ⟨y, hy⟩
      exact hy.not_ge ((htop A y).trans hthreshold)
    rw [hempty, measure_empty]
    exact bot_le
  have ht2 : t < 1 / 2 := by
    by_contra! ht2
    have h4 : 1 ≤ 4 * t ^ 2 := by nlinarith
    have hmv : m * v ≤ B :=
      (mul_le_of_le_one_right hm hv1).trans hmB
    apply htriv
    exact hmv.trans (by nlinarith [mul_le_mul_of_nonneg_left h4 hB.le])
  have hv2 : t ^ 2 < v := by
    by_contra! h
    exact htriv (mul_le_mul (show m ≤ 4 * B by linarith) h hv.le
      (by positivity))
  have hfr : Frost ρ s B := by
    intro x r hr
    by_cases hr1 : r ≤ 1
    · exact (hball x r hr hr1).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (show C_ball ≤ B from
          le_add_of_nonneg_right hK.le) (by positivity)))
    · have hp : 1 ≤ r ^ s :=
        Real.one_le_rpow (lt_of_not_ge hr1).le (by linarith)
      exact (measure_mono (subset_univ _)).trans (hmK.trans
        (ENNReal.ofReal_le_ofReal
          (hKB.trans (le_mul_of_one_le_right hB.le hp))))
  have hlarge : t ^ 6 * (1 - u + u) < u := by
    rw [sub_add_cancel, mul_one]
    exact hu6
  obtain ⟨σ, hσ₀, _, hσu⟩ :=
    ratio_exponent (sub_nonneg.mpr hu1) hu ht ht1.le hlarge
  rw [sub_add_cancel, div_one] at hσu
  have hσ₂ : 0.389 * σ < 2 := by
    by_contra! h
    apply hv2.not_ge
    unfold v
    rw [← hσu, ← Real.rpow_mul ht.le]
    exact (Real.rpow_le_rpow_of_exponent_ge ht ht1.le
      (show (2 : ℝ) ≤ σ * 0.389 by linarith)).trans_eq (Real.rpow_two _)
  have hreg : B * t ^ 2 < (ρ univ).toReal * (t ^ σ) ^ (0.389 : ℝ) := by
    rw [hσu]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (show B ≤ 4 * B by linarith) (sq_nonneg _))
      (lt_of_not_ge htriv)
  have hcomp : C * t ^ (-(3.5 - s) / 2 - e - 0.389 * σ) ≤
      (C + 8 * D * B) * t ^ q / v := by
    rw [Real.rpow_sub ht, mul_comm (0.389 : ℝ) σ,
      Real.rpow_mul ht.le, hσu, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hv.le
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.rpow_le_rpow_of_exponent_ge ht ht1.le
        (by unfold q; linarith)) (by positivity) (by positivity)
  refine finite_output_level (volume.restrict (box 4 2 b))
    (fun A y => annularField t ρ A y)
    (annular_continuous_output ρ ht) _ ?_
  intro Y
  have hfin := hlevel ρ hsupp hfr hmB t σ ht ht2 hσ₀ hσ₂ hreg Y
  rw [hσu] at hfin
  refine le_trans (measure_mono ?_) hfin
  rintro A ⟨y, hy, hAy⟩
  exact ⟨y, hy, lt_of_le_of_lt hcomp hAy⟩

private lemma scalar_angular_square {R b C_ball M_test s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] (w : Mat 4 2 → ℝ≥0∞),
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound ρ s C_ball →
        Measurable w →
        (∀ A, A ∉ box 4 2 b → w A = 0) →
        (∀ A, w A ≤ ENNReal.ofReal M_test) →
        ∀ m n t σ : ℝ, (ρ univ).toReal ≤ m →
          n = (∫⁻ A in box 4 2 b, w A ∂volume).toReal →
          0 < t → t < 1 → 0 ≤ σ → σ < 6 →
          0 < m → 0 < n → t ^ σ = n / (m + n) →
          ∃ G : Mat 4 2 → ℝ, Measurable G ∧
            (∀ A y, |annularField t ρ A y| ≤ G A) ∧
            (∫⁻ A in box 4 2 b, ENNReal.ofReal (G A) * w A ∂volume) ≤
              ENNReal.ofReal (C * Real.sqrt (n * (m + n) *
                t ^ (-(3.5 - s) + 0.222 * σ - 2 * ε))) := by
  obtain ⟨C, hC, hlevel⟩ :=
    scalar_angular_level hR hb hCb hs_lo hs_hi hε
  obtain ⟨K, hK, hmass⟩ := bounded_source_mass (R := R) (s := s) hCb
  obtain ⟨D, hD, hlp⟩ := lowPass_uniform
  let B := C + 2 * D * K
  have hB : 0 < B := by unfold B; positivity
  have hCB : C ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B * (1 + 2 * M_test), by positivity, ?_⟩
  intro ρ _ w hsupp hball hw _ hwM m n t σ hmρ hnw ht ht1 hσ₀ _ hm hn hσ
  let μ := (volume : Measure (Mat 4 2)).restrict (box 4 2 b)
  let q := -(3.5 - s) / 2 - ε
  let r := t ^ σ
  let L := B * t ^ q / r ^ (0.389 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one ht.le ht1.le hσ₀
  have hL : 0 < L := by unfold L; positivity
  have hq : 1 ≤ t ^ q := by
    calc
      1 = t ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht ht1.le
        (by unfold q; linarith)
  have hratio : (m + n) * r = n := by
    unfold r
    rw [hσ, mul_div_cancel₀ _ (by positivity : m + n ≠ 0)]
  have hmK : (ρ univ).toReal ≤ K :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass ρ hsupp hball)).trans_eq
      (ENNReal.toReal_ofReal hK.le)
  have htop (A : Mat 4 2) (y : E 2) :
      |annularField t ρ A y| ≤ 2 * D * (t ^ 2)⁻¹ * K := by
    have h := annular_uniform hD hlp (fun _ : Unit => ρ) ht () A y
    have he : sourceMass (fun _ : Unit => ρ) = (ρ univ).toReal := by
      rw [sourceMass, Measure.sum_apply _ MeasurableSet.univ,
        tsum_fintype, Fintype.sum_unique]
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left hmK (by positivity))
  have hfinite : (∫⁻ A, w A ∂μ) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _A, ENNReal.ofReal M_test ∂μ := lintegral_mono hwM
      _ < ∞ := by
        rw [lintegral_const]
        unfold μ
        rw [Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (box_volume_finite b)
  have hwmass : (∫⁻ A, w A ∂μ) = ENNReal.ofReal n := by
    rw [hnw]
    exact (ENNReal.ofReal_toReal hfinite).symm
  have htail (k : ℕ) :
      μ {A | ∃ y, L * (2 : ℝ) ^ k < |annularField t ρ A y|} ≤
        ENNReal.ofReal (n * ((2 : ℝ)⁻¹ ^ k) ^ 2) := by
    let v := (2 : ℝ)⁻¹ ^ k
    let u := r * v ^ 2
    have hv : 0 < v := by unfold v; positivity
    have hv1 : v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hu : 0 < u := by unfold u; positivity
    have hu1 : u ≤ 1 := by
      unfold u
      exact mul_le_one₀ hr1 (sq_nonneg _)
        (pow_le_one₀ hv.le hv1)
    have hv' : v ≤ (v ^ 2) ^ (0.389 : ℝ) := by
      calc
        v = v ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ v ^ ((2 : ℝ) * 0.389) :=
          Real.rpow_le_rpow_of_exponent_ge hv hv1 (by norm_num)
        _ = _ := by rw [Real.rpow_mul hv.le, Real.rpow_two]
    have hscale : B * t ^ q / u ^ (0.389 : ℝ) ≤ L * (2 : ℝ) ^ k := by
      unfold u
      rw [Real.mul_rpow hr.le (sq_nonneg v)]
      calc
        _ ≤ B * t ^ q / (r ^ (0.389 : ℝ) * v) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hv' (by positivity))
        _ = _ := by
          unfold L v
          rw [inv_pow]
          field_simp
    by_cases hu6 : t ^ 6 < u
    · calc
        _ ≤ μ {A | ∃ y, C * t ^ q / u ^ (0.389 : ℝ) <
            |annularField t ρ A y|} := by
          apply measure_mono
          rintro A ⟨y, hy⟩
          refine ⟨y, lt_of_le_of_lt (le_trans ?_ hscale) hy⟩
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCB (by positivity)) (by positivity)
        _ ≤ ENNReal.ofReal ((ρ univ).toReal * u) :=
          hlevel ρ hsupp hball t u ht ht1 hu6 hu1
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc
            _ ≤ (m + n) * u :=
              mul_le_mul_of_nonneg_right (by linarith) hu.le
            _ = _ := by unfold u v; rw [← mul_assoc, hratio]
    · have hsmall : u ^ (0.389 : ℝ) ≤ t ^ 2 := by
        calc
          _ ≤ (t ^ 6) ^ (0.389 : ℝ) :=
            Real.rpow_le_rpow hu.le (le_of_not_gt hu6) (by norm_num)
          _ = t ^ ((6 : ℝ) * 0.389) := by
            rw [Real.rpow_mul ht.le]
            norm_num
          _ ≤ t ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by norm_num)
          _ = t ^ 2 := Real.rpow_two _
      have htriv : 2 * D * (t ^ 2)⁻¹ * K ≤ B * t ^ q / u ^ (0.389 : ℝ) := by
        rw [le_div_iff₀ (by positivity : 0 < u ^ (0.389 : ℝ))]
        calc
          _ ≤ 2 * D * (t ^ 2)⁻¹ * K * t ^ 2 :=
            mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = 2 * D * K := by field_simp
          _ ≤ B := le_add_of_nonneg_left hC.le
          _ ≤ _ := le_mul_of_one_le_right hB.le hq
      have he : {A | ∃ y, L * (2 : ℝ) ^ k < |annularField t ρ A y|} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro A ⟨y, hy⟩
        exact hy.not_ge ((htop A y).trans (htriv.trans hscale))
      rw [he, measure_empty]
      exact bot_le
  obtain ⟨G, hG, hdom, hc⟩ := geometric_level_cover μ w
    (fun A y => annularField t ρ A y) hL hMt hn.le hw hwM hwmass htop htail
  have hfac : massFactor m n * r ^ (0.389 : ℝ) = n := by
    unfold r
    rw [hσ]
    exact massFactor_mul_ratio hm.le hn
  have hLn : L * n = B * (massFactor m n * t ^ q) := by
    calc
      L * n = L * (massFactor m n * r ^ (0.389 : ℝ)) :=
        congrArg (L * ·) hfac.symm
      _ = _ := by
        unfold L
        field_simp
        <;> ring
  have hid := angular_power_identity (C := 1) (s := s) (ε := ε) hm.le hn ht hσ
  simp only [one_mul, one_pow] at hid
  have hroot :
      Real.sqrt (n * (m + n) * t ^ (-(3.5 - s) + 0.222 * σ - 2 * ε)) =
        massFactor m n * t ^ q := by
    rw [← hid, Real.sqrt_sq
      (mul_nonneg (massFactor_nonneg hm.le hn.le) (by positivity))]
  refine ⟨G, hG, hdom, hc.trans_eq ?_⟩
  rw [hroot]
  apply congrArg ENNReal.ofReal
  calc
    L * n + 2 * (L * M_test * n) = (L * n) * (1 + 2 * M_test) := by ring
    _ = _ := by rw [hLn]; ring

private lemma centered_angular_square {R b C_ball M_test s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type u} [Fintype ι]
        (ρi : ι → Measure (Z 4 2))
        (νi : ι → Kernel (Mat 4 2) (E 2))
        [∀ i, IsFiniteMeasure (ρi i)]
        [∀ i, IsSFiniteKernel (νi i)],
        (∀ i, ρi i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        HasBallBound (Measure.sum ρi) s C_ball →
        (∀ A, A ∉ box 4 2 b → ∀ i, νi i A = 0) →
        (∀ A, (∑ i, νi i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ t σ : ℝ, 0 < t → t < 1 → 0 ≤ σ → σ < 6 →
          0 < sourceMass ρi → 0 < testMass b νi →
          t ^ σ = testMass b νi / (sourceMass ρi + testMass b νi) →
          ∃ D : ℝ,
            Covered b νi (fun i A y => annularField t (ρi i) A y) D ∧
            D ^ 2 ≤ C ^ 2 * (testMass b νi * (sourceMass ρi + testMass b νi)) *
              t ^ (-(3.5 - s) + 0.222 * σ - 2 * ε) := by
  classical
  obtain ⟨C, hC, hscalar⟩ :=
    scalar_angular_square hR hb hCb hMt hs_lo hs_hi hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro ι _ ρi νi _ _ hsupp hball hzero hν t σ ht ht1 hσ₀ hσ₆ hm hn hσ
  let w := fun A : Mat 4 2 => ∑ i, νi i A univ
  let S := fun (f : ι → Bool) (i : ι) => if f i then ρi i else 0
  let μ := fun f : ι → Bool => Measure.sum (S f)
  let V := testMass b νi * (sourceMass ρi + testMass b νi) *
    t ^ (-(3.5 - s) + 0.222 * σ - 2 * ε)
  have hV : 0 ≤ V := by unfold V; positivity
  have hw : Measurable w :=
    measurable_index_sum (fun i A => νi i A univ)
      (fun i => Kernel.measurable_coe (νi i) MeasurableSet.univ)
  have hw₀ (A : Mat 4 2) (hA : A ∉ box 4 2 b) : w A = 0 := by
    simp [w, hzero A hA]
  have hle (f : ι → Bool) (T : Set (Z 4 2)) (hT : MeasurableSet T) :
      μ f T ≤ Measure.sum ρi T := by
    simp only [μ, Measure.sum_apply _ hT, tsum_fintype]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold S
    split
    · exact le_rfl
    · simp
  have hfin : Measure.sum ρi univ ≠ ∞ := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun j _ => measure_ne_top (ρi j) _
  letI : ∀ f, IsFiniteMeasure (μ f) := fun f =>
    ⟨(hle f univ MeasurableSet.univ).trans_lt (lt_of_le_of_ne le_top hfin)⟩
  have htest (f : ι → Bool) :
      ∃ G : Mat 4 2 → ℝ, Measurable G ∧
        (∀ A y, |annularField t (μ f) A y| ≤ G A) ∧
        (∫⁻ A in box 4 2 b, ENNReal.ofReal (G A) * w A ∂volume) ≤
          ENNReal.ofReal (C * Real.sqrt V) := by
    have hs : μ f (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 := by
      apply le_antisymm _ bot_le
      exact (hle f _ measurableSet_closedBall.compl).trans_eq (sum_support ρi hsupp)
    have hball' : HasBallBound (μ f) s C_ball := by
      intro x r hr hr1
      exact (hle f _ measurableSet_closedBall).trans (hball x r hr hr1)
    have hmass : (μ f univ).toReal ≤ sourceMass ρi :=
      ENNReal.toReal_mono hfin (hle f univ MeasurableSet.univ)
    exact hscalar (μ f) w hs hball' hw hw₀ hν
      (sourceMass ρi) (testMass b νi) t σ hmass rfl ht ht1 hσ₀ hσ₆ hm hn hσ
  choose G hG hbound hcost using htest
  have hpos (f : ι → Bool) (A : Mat 4 2) : 0 ≤ G f A :=
    (abs_nonneg _).trans (hbound f A 0)
  refine ⟨2 * (C * Real.sqrt V), ?_, ?_⟩
  · refine averaged_cover νi _ G hG hpos hcost ?_
    intro i A y
    let flip := fun (f : ι → Bool) (j : ι) =>
      if j = i then !(f j) else f j
    have hflip : Function.Involutive flip := by
      intro f
      funext j
      by_cases h : j = i <;> simp [flip, h]
    let e : Equiv.Perm (ι → Bool) := ⟨flip, flip, hflip, hflip⟩
    have hstep (f : ι → Bool) (hf : f i = false) :
        μ (flip f) = ρi i + μ f := by
      ext T hT
      have hterm (j : ι) :
          S (flip f) j T = (if j = i then ρi i T else 0) + S f j T := by
        by_cases h : j = i
        · subst j
          simp [S, flip, hf]
        · simp [S, flip, h]
      simp only [μ, Measure.sum_apply _ hT, tsum_fintype,
        Measure.add_apply, hterm, Finset.sum_add_distrib]
      simp
    have hp (f : ι → Bool) (hf : f i = false) :
        |annularField t (ρi i) A y| ≤ G f A + G (flip f) A := by
      have ha := hbound (flip f) A y
      rw [hstep f hf, annular_add_measure _ _ ht] at ha
      have hb' := hbound f A y
      rw [abs_le] at ha hb' ⊢
      constructor <;> linarith
    have hpair (f : ι → Bool) :
        |annularField t (ρi i) A y| ≤ G f A + G (flip f) A := by
      cases hf : f i with
      | false => exact hp f hf
      | true =>
        have h := hp (flip f) (by simp [flip, hf])
        rw [hflip f, add_comm] at h
        exact h
    have he : (∑ f, G (flip f) A) = ∑ f, G f A :=
      Equiv.sum_comp e (fun f => G f A)
    have hsum :
        (∑ _f : ι → Bool, |annularField t (ρi i) A y|) ≤
          ∑ f, (G f A + G (flip f) A) :=
      Finset.sum_le_sum fun f _ => hpair f
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_add_distrib, he, ← two_mul] at hsum
    exact hsum
  · simp only [mul_pow, Real.sq_sqrt hV]
    unfold V
    exact le_of_eq (by ring)

private lemma centered_weak_cover {R b C_ball M_test s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type u} [Fintype ι]
        (ρi : ι → Measure (Z 4 2))
        (νi : ι → Kernel (Mat 4 2) (E 2))
        [∀ i, IsFiniteMeasure (ρi i)]
        [∀ i, IsSFiniteKernel (νi i)],
        (∀ i, ρi i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        HasBallBound (Measure.sum ρi) s C_ball →
        (∀ A, A ∉ box 4 2 b → ∀ i, νi i A = 0) →
        (∀ A, (∑ i, νi i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
          Covered b νi (fun i A y => annularField t (ρi i) A y)
            (C * massFactor (sourceMass ρi) (testMass b νi) *
              t ^ (-(3.5 - s) / 2 - ε)) := by
  obtain ⟨C, hC, hcore⟩ :=
    centered_angular_square.{u} hR hb hCb hMt hs_lo hs_hi hε
  obtain ⟨K, hK, hmass⟩ := bounded_source_mass (R := R) (s := s) hCb
  obtain ⟨D, hD, hlp⟩ := lowPass_uniform
  refine ⟨C + 2 * D * K, by positivity, ?_⟩
  intro ι _ ρi νi _ _ hsupp hball hzero hν t ht ht1
  let m := sourceMass ρi
  let n := testMass b νi
  let W := massFactor m n
  let q := -(3.5 - s) / 2 - ε
  have hm : 0 ≤ m := sourceMass_nonneg ρi
  have hn : 0 ≤ n := testMass_nonneg b νi
  have hw : 0 ≤ W := massFactor_nonneg hm hn
  have hmK : m ≤ K := by
    have h := hmass (Measure.sum ρi) (sum_support ρi hsupp) hball
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal hK.le)
  have hq : 1 ≤ t ^ q := by
    calc
      1 = t ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by unfold q; linarith)
  have hbase :
      Covered b νi (fun i A y => annularField t (ρi i) A y)
        (2 * D * (t ^ 2)⁻¹ * m * n) :=
    covered_constant (b := b) νi hν _
      (by positivity : 0 ≤ 2 * D * (t ^ 2)⁻¹ * m)
      (annular_uniform hD hlp ρi ht)
  change Covered b νi _ ((C + 2 * D * K) * W * t ^ q)
  by_cases hm0 : m = 0
  · apply covered_mono hbase
    rw [hm0, mul_zero, zero_mul]
    positivity
  by_cases hsmall : n ≤ t ^ 6 * (m + n)
  · apply covered_mono hbase
    have hsn : n ≤ W * t ^ 2 := small_test_factor hm hn ht ht1 hsmall
    calc
      _ ≤ 2 * D * (t ^ 2)⁻¹ * K * (W * t ^ 2) := by
        gcongr
      _ = 2 * D * K * W := by
        field_simp
      _ ≤ (C + 2 * D * K) * W := by
        gcongr
        linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hq
  have hlarge := lt_of_not_ge hsmall
  have hn' : 0 < n := lt_of_le_of_lt (by positivity) hlarge
  have ht' : t < 1 := by
    apply lt_of_le_of_ne ht1
    intro he
    rw [he, one_pow, one_mul] at hlarge
    linarith
  obtain ⟨σ, hσ₀, hσ₆, hσ⟩ := ratio_exponent hm hn' ht ht1 hlarge
  obtain ⟨B, hcov, hsq⟩ :=
    hcore ρi νi hsupp hball hzero hν t σ ht ht' hσ₀ hσ₆
      (lt_of_le_of_ne hm (Ne.symm hm0)) hn' hσ
  apply covered_mono hcov
  have hident :
      (C * W * t ^ q) ^ 2 =
        C ^ 2 * (n * (m + n)) * t ^ (-(3.5 - s) + 0.222 * σ - 2 * ε) :=
    angular_power_identity hm hn' ht hσ
  have hsq' : B ^ 2 ≤ (C * W * t ^ q) ^ 2 :=
    hsq.trans_eq hident.symm
  calc
    B ≤ |B| := le_abs_self _
    _ ≤ |C * W * t ^ q| := sq_le_sq.mp hsq'
    _ = C * W * t ^ q := abs_of_nonneg (by positivity)
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)

/-- **Weak integrated-test estimate (`(kakang:weak)`, Part V §15.2).**
For fixed support radius `R ≥ 1`, chart bound `b > 0`, ball exponent `s = 3.5 - η` with
`0 < η ≤ 0.002`, and `ε > 0`, there exists `C > 0` depending only on `(R, b, C_ball, M_test, ε)`
such that for any finite decomposition `ρ = ∑ i, ρ_i` supported in `closedBall 0 R` with
`HasBallBound (∑ i, ρ_i) s C_ball`, any measurable test kernels `ν_i : Kernel (Mat 4 2) (E 2)`
whose sum `ν A = ∑ i, ν_i A` is supported in `box 4 2 b` with `ν A univ ≤ M_test`, and any
`0 < t ≤ 1`:
`∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y, ofReal |annularField t (ρ_i) A y| ∂(ν_i A) ∂volume`
`≤ ofReal (C * n^0.611 * (m + n)^0.389 * t^(-η/2 - ε))`,
where `m = (∑ i, ρ_i) univ` and `n = ∫⁻ A in box 4 2 b, (∑ i, ν_i A) univ ∂volume`. -/
theorem kakang_weak {R b C_ball M_test s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι]
        (ρi : ι → Measure (Z 4 2))
        (νi : ι → Kernel (Mat 4 2) (E 2))
        [∀ i, IsFiniteMeasure (ρi i)]
        [∀ i, IsSFiniteKernel (νi i)],
        (∀ i, ρi i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        HasBallBound (Measure.sum ρi) s C_ball →
        (∀ A, A ∉ box 4 2 b → ∀ i, νi i A = 0) →
        (∀ A, (∑ i, νi i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
          let m : ℝ := ((Measure.sum ρi) univ).toReal
          let n : ℝ := (∫⁻ A in box 4 2 b, ∑ i, νi i A univ ∂volume).toReal
          ∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
              ENNReal.ofReal |annularField t (ρi i) A y| ∂(νi i A) ∂volume ≤
            ENNReal.ofReal (C * n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ) *
              t ^ (-(3.5 - s) / 2 - ε)) := by
  obtain ⟨C, hC, h⟩ := centered_weak_cover hR hb hCb hMt hs_lo hs_hi hε
  refine ⟨C, hC, ?_⟩
  intro ι _ ρi νi _ _ hsupp hball hzero hν t ht ht1
  have hc := h ρi νi hsupp hball hzero hν t ht ht1
  have he := covered_evaluate hc (show (0 : ℝ) ≤ 1 by norm_num)
    (fun i A y => ENNReal.ofReal |annularField t (ρi i) A y|)
    (by
      intro i A y L hL
      rw [one_mul]
      exact ENNReal.ofReal_le_ofReal (hL y))
  simpa only [one_mul, massFactor, sourceMass, testMass, mul_assoc] using he

private def dyadicScale (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

private lemma dyadicScale_pos (j : ℕ) : 0 < dyadicScale j := by
  unfold dyadicScale
  positivity

private lemma dyadicScale_le_one (j : ℕ) : dyadicScale j ≤ 1 := by
  exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)

private lemma dyadicScale_succ (j : ℕ) :
    dyadicScale (j + 1) = dyadicScale j * (2 : ℝ)⁻¹ := by
  exact pow_succ _ _

private lemma dyadic_lowPass_step (j : ℕ) (ρ : Measure (Z 4 2))
    [IsFiniteMeasure ρ] (A : Mat 4 2) (y : E 2) :
    lowPass (dyadicScale (j + 1)) (ρ.map (PA A)) y =
      lowPass (dyadicScale j) (ρ.map (PA A)) y +
        annularField (dyadicScale (j + 1)) ρ A y := by
  rw [annular_eq_difference (dyadicScale_pos _)]
  have he : 2 * dyadicScale (j + 1) = dyadicScale j := by
    rw [dyadicScale_succ]
    ring
  rw [he]
  ring

private lemma dyadic_weight_step (j : ℕ) (q : ℝ) :
    dyadicScale j ^ (-q) =
      (2 : ℝ)⁻¹ ^ q * dyadicScale (j + 1) ^ (-q) := by
  rw [dyadicScale_succ, Real.mul_rpow (dyadicScale_pos j).le (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have h : (2 : ℝ)⁻¹ ^ q ≠ 0 := by positivity
  field_simp

private lemma dyadic_scale_exists {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ j : ℕ, dyadicScale j ≤ x ∧ x / 2 ≤ dyadicScale j := by
  classical
  have hex : ∃ j : ℕ, dyadicScale j ≤ x := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hx
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨j, hj.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero =>
    simp only [dyadicScale, pow_zero]
    linarith
  | succ j =>
    have hj : j < Nat.find hex := by omega
    have hprev : x < dyadicScale j :=
      lt_of_not_ge (Nat.find_min hex hj)
    rw [dyadicScale_succ]
    linarith

private lemma dyadic_scale_loss {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {j : ℕ}
    (hj : r ^ (1.02 : ℝ) / 2 ≤ dyadicScale j) :
    dyadicScale j ^ (-(0.00104 : ℝ)) ≤
      (2 : ℝ) ^ (0.00104 : ℝ) * r ^ (-(0.00108 : ℝ)) := by
  calc
    _ ≤ (r ^ (1.02 : ℝ) / 2) ^ (-(0.00104 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hj (by norm_num)
    _ = (2 : ℝ) ^ (0.00104 : ℝ) *
        r ^ ((1.02 : ℝ) * (-(0.00104 : ℝ))) := by
      rw [Real.div_rpow (by positivity) (by norm_num),
        Real.rpow_mul hr.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)

private lemma dyadic_cover_bound {R b C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ j : ℕ,
          Covered b (fun _ : Unit => ν)
            (fun _ A y => lowPass (dyadicScale j) (ρ.map (PA A)) y)
            (C * massFactor (ρ univ).toReal
              (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal *
              dyadicScale j ^ (-(0.00104 : ℝ))) := by
  obtain ⟨C, hC, hc⟩ := centered_weak_cover.{0} hR hb hCb hMt hs_lo hs_hi
    (show (0 : ℝ) < 0.00004 by norm_num)
  obtain ⟨K, hK, hmass⟩ := bounded_source_mass (R := R) (s := s) hCb
  obtain ⟨D, hD, hlp⟩ := lowPass_uniform
  let a := (2 : ℝ)⁻¹ ^ (0.00104 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := by
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let B := D * K + C / (1 - a)
  have hden : 0 < 1 - a := by linarith
  have hB : 0 < B := by unfold B; positivity
  have hB₀ : D * K ≤ B := by
    unfold B
    exact le_add_of_nonneg_right (by positivity)
  have hB₁ : B * a + C ≤ B := by
    have he : C / (1 - a) * (1 - a) = C := div_mul_cancel₀ _ hden.ne'
    have hpos : 0 ≤ D * K * (1 - a) := by positivity
    unfold B
    nlinarith
  refine ⟨B, hB, ?_⟩
  intro ρ _ ν _ hsupp hball hzero hν
  let m := (ρ univ).toReal
  let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
  let W := massFactor m n
  let ρ' : Unit → Measure (Z 4 2) := fun _ => ρ
  let ν' : Unit → Kernel (Mat 4 2) (E 2) := fun _ => ν
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hw : 0 ≤ W := massFactor_nonneg hm hn
  have hmK : m ≤ K :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass ρ hsupp hball)).trans_eq
      (ENNReal.toReal_ofReal hK.le)
  have hsum : Measure.sum ρ' = ρ := by
    ext S hS
    rw [Measure.sum_apply _ hS, tsum_fintype, Fintype.sum_unique]
  have hsource : sourceMass ρ' = m := by
    unfold sourceMass
    rw [hsum]
  have htest : testMass b ν' = n := by
    simp only [testMass, ν', Fintype.sum_unique, n]
  have hν' : ∀ A, (∑ i, ν' i A univ) ≤ ENNReal.ofReal M_test := by
    intro A
    simpa only [ν', Fintype.sum_unique] using hν A
  have hband (j : ℕ) :
      Covered b ν' (fun _ A y => annularField (dyadicScale j) ρ A y)
        (C * W * dyadicScale j ^ (-(0.00104 : ℝ))) := by
    have h := hc ρ' ν' (fun _ => hsupp) (by rw [hsum]; exact hball)
      (fun A hA _ => hzero A hA) hν' (dyadicScale j)
      (dyadicScale_pos j) (dyadicScale_le_one j)
    rw [hsource, htest] at h
    apply covered_mono h
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hw)
    exact Real.rpow_le_rpow_of_exponent_ge (dyadicScale_pos j)
      (dyadicScale_le_one j) (by linarith)
  intro j
  change Covered b ν' _ (B * W * dyadicScale j ^ (-(0.00104 : ℝ)))
  induction j with
  | zero =>
    have hinit : ∀ (_i : Unit) (A : Mat 4 2) (y : E 2),
        |lowPass (dyadicScale 0) (ρ.map (PA A)) y| ≤ D * K := by
      intro i A y
      have hpm : (ρ.map (PA A)).real univ ≤ K := by
        rw [Measure.real, Measure.map_apply (measurable_PA_fixed A)
          MeasurableSet.univ, preimage_univ]
        exact hmK
      have hp := hlp (ρ.map (PA A)) 1 (by norm_num) y
      simp only [dyadicScale, pow_zero, one_pow, inv_one, mul_one] at hp ⊢
      exact hp.trans (mul_le_mul_of_nonneg_left hpm hD.le)
    have hcov := covered_constant (b := b) ν' hν'
      (fun _ A y => lowPass (dyadicScale 0) (ρ.map (PA A)) y)
      (mul_nonneg hD.le hK.le) hinit
    rw [htest] at hcov
    apply covered_mono hcov
    simp only [dyadicScale, pow_zero, Real.one_rpow, mul_one]
    exact mul_le_mul hB₀ (testMass_le_factor hm hn) hn hB.le
  | succ j ih =>
    have hp := dyadicScale_pos j
    have hp' := dyadicScale_pos (j + 1)
    have hadd := covered_add ih (hband (j + 1)) (by positivity) (by positivity)
      (fun _ A y => lowPass (dyadicScale (j + 1)) (ρ.map (PA A)) y)
      (by
        intro i A y
        rw [dyadic_lowPass_step j ρ A y]
        exact abs_add_le _ _)
    apply covered_mono hadd
    rw [dyadic_weight_step j]
    change B * W * (a * dyadicScale (j + 1) ^ (-(0.00104 : ℝ))) +
        C * W * dyadicScale (j + 1) ^ (-(0.00104 : ℝ)) ≤ _
    calc
      _ = (B * a + C) * W * dyadicScale (j + 1) ^ (-(0.00104 : ℝ)) := by ring
      _ ≤ _ := by gcongr

private def gaussianWeight (t : ℝ) (ξ : E 2) : ℝ :=
  Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)

private lemma gaussianWeight_pos (t : ℝ) (ξ : E 2) :
    0 < gaussianWeight t ξ :=
  Real.exp_pos _

private lemma gaussianWeight_continuous (t : ℝ) :
    Continuous (gaussianWeight t) := by
  unfold gaussianWeight
  fun_prop

private lemma gaussianWeight_le_one (t : ℝ) (ξ : E 2) :
    gaussianWeight t ξ ≤ 1 := by
  unfold gaussianWeight
  apply Real.exp_le_one_iff.mpr
  have h : 0 ≤ t ^ 2 * ‖ξ‖ ^ 2 := by positivity
  linarith

private lemma gaussian_projection_fourier (α : Measure (E 2)) [IsFiniteMeasure α]
    {t : ℝ} (ht : 0 < t) (y : E 2) :
    (∫ ξ : E 2, charFun α ξ * phase y ξ * (gaussianWeight t ξ : ℂ)) =
      (((2 * Real.pi) * (t ^ 2)⁻¹ *
        ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂α : ℝ) : ℂ) := by
  have hconj (ξ : E 2) :
      (starRingEnd ℂ) (charFun (Measure.dirac y) ξ) = phase y ξ := by
    simp [charFun, phase, ← Complex.exp_conj, neg_mul]
  have he : (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_one]
  have ht' : t ^ (-((2 : ℕ) : ℝ)) = (t ^ 2)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  have h := J_eq_fourier α (Measure.dirac y) ht
  simp only [J, gE, integral_dirac, hconj, he, ht'] at h
  let I := ∫ ξ : E 2, charFun α ξ * phase y ξ * (gaussianWeight t ξ : ℂ)
  let T := ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂α
  change (((t ^ 2)⁻¹ * T : ℝ) : ℂ) =
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * I at h
  change I = (((2 * Real.pi) * (t ^ 2)⁻¹ * T : ℝ) : ℂ)
  rw [mul_assoc, Complex.ofReal_mul, h, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
    Complex.ofReal_one, one_mul]

private lemma integral_real_part {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := by
  exact Complex.reCLM.integral_comp_comm hf

private lemma gaussianWeight_integral {t : ℝ} (ht : 0 < t) :
    Integrable (gaussianWeight t) ∧
      (∫ ξ : E 2, gaussianWeight t ξ) = 2 * Real.pi * (t ^ 2)⁻¹ := by
  have h :
      (∫ ξ : E 2, (gaussianWeight t ξ : ℂ)) =
        ((2 * Real.pi * (t ^ 2)⁻¹ : ℝ) : ℂ) := by
    simpa [charFun, phase] using
      gaussian_projection_fourier (Measure.dirac (0 : E 2)) ht 0
  have hi : Integrable (fun ξ : E 2 => (gaussianWeight t ξ : ℂ)) := by
    by_contra hn
    rw [integral_undef hn] at h
    have hp : (2 * Real.pi * (t ^ 2)⁻¹ : ℝ) ≠ 0 := by positivity
    exact hp (Complex.ofReal_injective (by simpa using h.symm))
  refine ⟨?_, ?_⟩
  · have he : (fun ξ : E 2 => ‖(gaussianWeight t ξ : ℂ)‖) = gaussianWeight t := by
      funext ξ
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussianWeight_pos t ξ)]
    rw [← he]
    exact hi.norm
  · have he := integral_real_part hi
    rw [h] at he
    simpa only [Complex.ofReal_re] using he

private lemma gaussian_projection_real (α : Measure (E 2)) [IsFiniteMeasure α]
    {t : ℝ} (ht : 0 < t) (y : E 2) :
    (∫ ξ : E 2, gaussianWeight t ξ * wave α y ξ) =
      2 * Real.pi * (t ^ 2)⁻¹ *
        ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂α := by
  have hg := (gaussianWeight_integral ht).1
  have hc : Continuous (charFun α) := by
    first
    | exact continuous_charFun
    | exact continuous_charFun α
    | fun_prop
  have hi : Integrable (fun ξ : E 2 =>
      charFun α ξ * phase y ξ * (gaussianWeight t ξ : ℂ)) := by
    refine (hg.mul_const (α.real univ)).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold phase gaussianWeight
      fun_prop
    · filter_upwards with ξ
      rw [norm_mul, norm_mul, phase_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (gaussianWeight_pos t ξ), mul_comm]
      apply mul_le_mul_of_nonneg_left _ (gaussianWeight_pos t ξ).le
      unfold charFun
      refine (norm_integral_le_integral_norm _).trans ?_
      simp [Complex.norm_exp]
  have he := integral_real_part hi
  rw [gaussian_projection_fourier α ht y] at he
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, sub_zero, wave, mul_comm] using he

private lemma gaussian_centered_lower (α : Measure (E 2)) [IsFiniteMeasure α]
    {r : ℝ} (hr : 0 < r) (y : E 2) :
    (α (Metric.closedBall y r)).toReal ≤ Real.exp 1 *
      ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2)) ∂α := by
  let f := fun x : E 2 => Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2))
  have hf : Integrable f α := by
    refine (integrable_const (μ := α) (1 : ℝ)).mono' ?_ ?_
    · exact (show Continuous f by unfold f; fun_prop).aestronglyMeasurable
    · filter_upwards with x
      unfold f
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)
  have hi : Integrable ((Metric.closedBall y r).indicator (fun _ => (1 : ℝ))) α :=
    (integrable_const (μ := α) (1 : ℝ)).indicator measurableSet_closedBall
  have hpt (x : E 2) :
      (Metric.closedBall y r).indicator (fun _ => (1 : ℝ)) x ≤ Real.exp 1 * f x := by
    by_cases hx : x ∈ Metric.closedBall y r
    · rw [indicator_of_mem hx]
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      unfold f
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hsq : ‖x - y‖ ^ 2 ≤ r ^ 2 := by
        nlinarith [norm_nonneg (x - y)]
      have hdiv : -1 ≤ -‖x - y‖ ^ 2 / (2 * r ^ 2) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * r ^ 2)]
        nlinarith [sq_nonneg r]
      linarith
    · rw [indicator_of_notMem hx]
      unfold f
      positivity
  have he := integral_mono hi (hf.const_mul (Real.exp 1)) hpt
  rw [integral_indicator measurableSet_closedBall, setIntegral_const,
    smul_eq_mul, mul_one, integral_const_mul] at he
  exact he

private def gaussianTailConstant : ℝ :=
  (4 : ℝ) ^ 50 * ((50 : ℕ).factorial : ℝ)

private lemma gaussianTailConstant_pos : 0 < gaussianTailConstant := by
  unfold gaussianTailConstant
  positivity

private lemma gaussian_high_frequency {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (htr : t ≤ r ^ (1.02 : ℝ)) (ξ : E 2) (hξ : 1 ≤ t * ‖ξ‖) :
    gaussianWeight r ξ ≤
      gaussianTailConstant * r ^ 2 * gaussianWeight (r / 2) ξ := by
  let u := r ^ 2 * ‖ξ‖ ^ 2 / 4
  have hu : 0 ≤ u := by unfold u; positivity
  have hx : 1 ≤ r ^ (1.02 : ℝ) * ‖ξ‖ :=
    hξ.trans (mul_le_mul_of_nonneg_right htr (norm_nonneg _))
  have hp : (r ^ (1.02 : ℝ)) ^ 100 = r ^ 102 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    rw [show (1.02 : ℝ) * ((100 : ℕ) : ℝ) = ((102 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hf : (0 : ℝ) < ((50 : ℕ).factorial : ℝ) := by positivity
  have he : u ^ 50 ≤ ((50 : ℕ).factorial : ℝ) * Real.exp u := by
    have h := Real.pow_div_factorial_le_exp u hu 50
    have h' := (div_le_iff₀ hf).mp h
    simpa [mul_comm] using h'
  have h1 : 1 ≤ gaussianTailConstant * r ^ 2 * Real.exp u := by
    calc
      1 ≤ (r ^ (1.02 : ℝ) * ‖ξ‖) ^ 100 := one_le_pow₀ hx
      _ = (4 : ℝ) ^ 50 * r ^ 2 * u ^ 50 := by
        rw [mul_pow, hp]
        unfold u
        ring
      _ ≤ (4 : ℝ) ^ 50 * r ^ 2 * (((50 : ℕ).factorial : ℝ) * Real.exp u) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by unfold gaussianTailConstant; ring
  have hw : Real.exp u * gaussianWeight r ξ ≤ gaussianWeight (r / 2) ξ := by
    unfold gaussianWeight
    rw [← Real.exp_add, Real.exp_le_exp]
    unfold u
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg ‖ξ‖)]
  calc
    _ ≤ gaussianTailConstant * r ^ 2 * Real.exp u * gaussianWeight r ξ :=
      le_mul_of_one_le_left (gaussianWeight_pos _ _).le h1
    _ = gaussianTailConstant * r ^ 2 * (Real.exp u * gaussianWeight r ξ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw
      (mul_nonneg gaussianTailConstant_pos.le (sq_nonneg _))

private lemma gaussian_cutoff_error (α : Measure (E 2)) [IsFiniteMeasure α]
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (htr : t ≤ r ^ (1.02 : ℝ))
    (y ξ : E 2) :
    gaussianWeight r ξ * wave α y ξ ≤
      cutoff (t • ξ) * (gaussianWeight r ξ * wave α y ξ) +
      gaussianTailConstant * r ^ 2 * α.real univ * gaussianWeight (r / 2) ξ := by
  have hm : 0 ≤ α.real univ := ENNReal.toReal_nonneg
  have htail : 0 ≤ gaussianTailConstant * r ^ 2 * α.real univ *
      gaussianWeight (r / 2) ξ :=
    mul_nonneg (mul_nonneg (mul_nonneg gaussianTailConstant_pos.le
      (sq_nonneg _)) hm) (gaussianWeight_pos _ _).le
  by_cases hx : ‖t • ξ‖ ≤ 1
  · rw [cutoff_one' hx, one_mul]
    exact le_add_of_nonneg_right htail
  have hξ : 1 ≤ t * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hx
    exact (lt_of_not_ge hx).le
  have hh := gaussian_high_frequency hr ht htr ξ hξ
  have hc := cutoff_nonneg' (t • ξ)
  have hc' := cutoff_le_one' (t • ξ)
  have hw := (le_abs_self _).trans (wave_bound α y ξ)
  have hg := gaussianWeight_pos r ξ
  have haux :
      (1 - cutoff (t • ξ)) * (gaussianWeight r ξ * wave α y ξ) ≤
        gaussianTailConstant * r ^ 2 * α.real univ * gaussianWeight (r / 2) ξ := by
    calc
      _ ≤ (1 - cutoff (t • ξ)) * (gaussianWeight r ξ * α.real univ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hg.le)
          (sub_nonneg.mpr hc')
      _ ≤ 1 * (gaussianWeight r ξ * α.real univ) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hg.le hm)
      _ ≤ 1 * (gaussianTailConstant * r ^ 2 *
          gaussianWeight (r / 2) ξ * α.real univ) := by
        gcongr
      _ = _ := by ring
  linarith

private lemma gaussian_wave_average (α : Measure (E 2)) [IsFiniteMeasure α]
    {r : ℝ} (hr : 0 < r) (y ξ : E 2) :
    (∫ z : E 2, gaussianWeight 1 z * wave α (y + r • z) ξ) =
      2 * Real.pi * (gaussianWeight r ξ * wave α y ξ) := by
  have hg := (gaussianWeight_integral (show (0 : ℝ) < 1 by norm_num)).1
  have hphase :
      (∫ z : E 2, phase (r • ξ) z * (gaussianWeight 1 z : ℂ)) =
        ((2 * Real.pi * gaussianWeight r ξ : ℝ) : ℂ) := by
    have h := gaussian_projection_fourier (Measure.dirac (0 : E 2))
      (show (0 : ℝ) < 1 by norm_num) (r • ξ)
    simpa [charFun, gaussianWeight, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_pow] using h
  have hs (z : E 2) :
      phase (y + r • z) ξ = phase y ξ * phase (r • ξ) z := by
    unfold phase
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm z ξ, ← Complex.exp_add]
    push_cast
    congr 1 <;> ring
  let c := charFun α ξ * phase y ξ
  let f := fun z : E 2 => c * (phase (r • ξ) z * (gaussianWeight 1 z : ℂ))
  have hi : Integrable f := by
    refine (hg.mul_const ‖c‖).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      unfold f phase gaussianWeight
      fun_prop
    · filter_upwards with z
      unfold f
      rw [norm_mul, norm_mul (phase (r • ξ) z) (gaussianWeight 1 z : ℂ),
        phase_norm (r • ξ) z, one_mul, Complex.norm_real,
        Real.norm_eq_abs (gaussianWeight 1 z), abs_of_pos (gaussianWeight_pos 1 z),
        mul_comm ‖c‖]
  have hw (z : E 2) :
      (f z).re = gaussianWeight 1 z * wave α (y + r • z) ξ := by
    unfold f wave
    rw [hs, ← mul_assoc (charFun α ξ)]
    change (c * (phase (r • ξ) z * (gaussianWeight 1 z : ℂ))).re =
      gaussianWeight 1 z * (c * phase (r • ξ) z).re
    rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, mul_comm]
  calc
    _ = ∫ z : E 2, (f z).re := by simp_rw [hw]
    _ = (∫ z : E 2, f z).re := integral_real_part hi
    _ = _ := by
      unfold f
      rw [integral_const_mul, hphase, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      change wave α y ξ * (2 * Real.pi * gaussianWeight r ξ) = _
      ring

private lemma averaged_lowPass_fourier (α : Measure (E 2)) [IsFiniteMeasure α]
    {r t B : ℝ} (hr : 0 < r) (ht : 0 < t) (hB : 0 ≤ B)
    (h : ∀ z : E 2, |lowPass t α z| ≤ B) (y : E 2) :
    (∫ ξ : E 2, cutoff (t • ξ) * (gaussianWeight r ξ * wave α y ξ)) ≤
      (2 * Real.pi) ^ 2 * B := by
  let F := fun (z ξ : E 2) =>
    gaussianWeight 1 z * (cutoff (t • ξ) * wave α (y + r • z) ξ)
  let g := fun p : E 2 × E 2 =>
    gaussianWeight 1 p.1 * (cutoff (t • p.2) * α.real univ)
  have hg := gaussianWeight_integral (show (0 : ℝ) < 1 by norm_num)
  have hc := cutoff_integrable' ht
  have hga : Continuous (fun p : E 2 × E 2 => gaussianWeight 1 p.1) :=
    (gaussianWeight_continuous 1).comp continuous_fst
  have hcu : Continuous (fun p : E 2 × E 2 => cutoff (t • p.2)) :=
    (cutoff_continuous' t).comp continuous_snd
  have hw : Continuous (fun p : E 2 × E 2 => wave α (y + r • p.1) p.2) :=
    (wave_continuous α).comp
      (show Continuous (fun p : E 2 × E 2 => (y + r • p.1, p.2)) by fun_prop)
  have hgi : Integrable g ((volume : Measure (E 2)).prod volume) := by
    have hgc : Continuous g := hga.mul (hcu.mul continuous_const)
    apply (integrable_prod_iff hgc.aestronglyMeasurable).2
    constructor
    · filter_upwards with z
      exact (hc.mul_const (α.real univ)).const_mul (gaussianWeight 1 z)
    · change Integrable (fun z : E 2 =>
        ∫ ξ : E 2, ‖gaussianWeight 1 z * (cutoff (t • ξ) * α.real univ)‖)
      simp_rw [norm_mul, integral_const_mul]
      exact hg.1.norm.mul_const _
  have hF : Integrable (Function.uncurry F)
      ((volume : Measure (E 2)).prod volume) := by
    have hcont : Continuous (Function.uncurry F) := hga.mul (hcu.mul hw)
    refine hgi.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖gaussianWeight 1 p.1 *
        (cutoff (t • p.2) * wave α (y + r • p.1) p.2)‖ ≤
      gaussianWeight 1 p.1 * (cutoff (t • p.2) * α.real univ)
    rw [norm_mul, norm_mul, Real.norm_eq_abs (gaussianWeight 1 p.1),
      abs_of_pos (gaussianWeight_pos _ _), Real.norm_eq_abs (cutoff _),
      abs_of_nonneg (cutoff_nonneg' _), Real.norm_eq_abs (wave _ _ _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (wave_bound α _ _) (cutoff_nonneg' _))
      (gaussianWeight_pos _ _).le
  have hlow (z : E 2) :
      (∫ ξ : E 2, cutoff (t • ξ) * wave α z ξ) ≤ (2 * Real.pi) ^ 2 * B := by
    have hu := (le_abs_self _).trans (h z)
    unfold lowPass at hu
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast] at hu
    have hm := mul_le_mul_of_nonneg_left hu (sq_nonneg (2 * Real.pi))
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * Real.pi) ^ 2 ≠ 0),
      one_mul] at hm
    exact hm
  have hrow (z : E 2) :
      (∫ ξ : E 2, F z ξ) ≤ gaussianWeight 1 z * ((2 * Real.pi) ^ 2 * B) := by
    unfold F
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hlow _) (gaussianWeight_pos _ _).le
  have hcol (ξ : E 2) :
      (∫ z : E 2, F z ξ) =
        2 * Real.pi * (cutoff (t • ξ) * (gaussianWeight r ξ * wave α y ξ)) := by
    have he : (∫ z : E 2, F z ξ) =
        cutoff (t • ξ) * (∫ z : E 2, gaussianWeight 1 z * wave α (y + r • z) ξ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      unfold F
      ring
    rw [he, gaussian_wave_average α hr y ξ]
    ring
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * Real.pi)
  calc
    _ = ∫ ξ : E 2, ∫ z : E 2, F z ξ := by
      simp_rw [hcol]
      rw [integral_const_mul]
    _ = ∫ z : E 2, ∫ ξ : E 2, F z ξ := (integral_integral_swap hF).symm
    _ ≤ ∫ z : E 2, gaussianWeight 1 z * ((2 * Real.pi) ^ 2 * B) := by
      by_cases hi : Integrable (fun z : E 2 => ∫ ξ : E 2, F z ξ)
      · exact integral_mono hi (hg.1.mul_const _) hrow
      · rw [integral_undef hi]
        exact integral_nonneg fun z =>
          mul_nonneg (gaussianWeight_pos _ _).le (by positivity)
    _ = _ := by
      rw [integral_mul_const, hg.2]
      norm_num

private lemma gaussian_disk_majorant :
    ∃ D : ℝ, 0 < D ∧
      ∀ (α : Measure (E 2)) [IsFiniteMeasure α] (r t B : ℝ),
        0 < r → 0 < t → t ≤ r ^ (1.02 : ℝ) →
        (∀ z : E 2, |lowPass t α z| ≤ B) →
        ∀ y : E 2, r ^ (-(2 : ℝ)) * (α (Metric.closedBall y r)).toReal ≤
          D * (B + α.real univ) := by
  let P := 2 * Real.pi
  let H := gaussianTailConstant
  have hP : 0 < P := by unfold P; positivity
  have hH : 0 < H := gaussianTailConstant_pos
  refine ⟨Real.exp 1 * (P + 4 * H), by positivity, ?_⟩
  intro α _ r t B hr ht htr hB y
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm : 0 ≤ α.real univ := ENNReal.toReal_nonneg
  have hg := (gaussianWeight_integral hr).1
  have hg' := gaussianWeight_integral (show 0 < r / 2 by positivity)
  have hw := weighted_wave_integrable hg α y
  have hi : Integrable (fun ξ : E 2 =>
      cutoff (t • ξ) * (gaussianWeight r ξ * wave α y ξ)) := by
    refine hw.norm.mono' ((cutoff_continuous' t).aestronglyMeasurable.mul
      hw.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [norm_mul, Real.norm_eq_abs (cutoff _),
      abs_of_nonneg (cutoff_nonneg' _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one' _)
  have he := hg'.1.const_mul (H * r ^ 2 * α.real univ)
  have hcmp := integral_mono hw (hi.add he)
    (gaussian_cutoff_error α hr ht htr y)
  simp only [Pi.add_apply] at hcmp
  rw [integral_add hi he, integral_const_mul, hg'.2,
    gaussian_projection_real α hr y] at hcmp
  have havg := averaged_lowPass_fourier α hr ht hB₀ hB y
  let J := ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2)) ∂α
  have hmul : P * (r ^ 2)⁻¹ * J ≤
      P ^ 2 * B + H * r ^ 2 * α.real univ * (P * ((r / 2) ^ 2)⁻¹) :=
    hcmp.trans (add_le_add havg le_rfl)
  have htail :
      H * r ^ 2 * α.real univ * (P * ((r / 2) ^ 2)⁻¹) =
        P * (4 * H * α.real univ) := by
    field_simp
    <;> ring
  rw [htail] at hmul
  have hj : (r ^ 2)⁻¹ * J ≤ P * B + 4 * H * α.real univ := by
    apply le_of_mul_le_mul_left _ hP
    calc
      _ = P * (r ^ 2)⁻¹ * J := by ring
      _ ≤ P ^ 2 * B + P * (4 * H * α.real univ) := hmul
      _ = _ := by ring
  have hd := gaussian_centered_lower α hr y
  rw [Real.rpow_neg hr.le, Real.rpow_two]
  calc
    _ ≤ (r ^ 2)⁻¹ * (Real.exp 1 * J) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = Real.exp 1 * ((r ^ 2)⁻¹ * J) := by ring
    _ ≤ Real.exp 1 * (P * B + 4 * H * α.real univ) :=
      mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le
    _ ≤ Real.exp 1 * ((P + 4 * H) * (B + α.real univ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      nlinarith [mul_nonneg hP.le hm, mul_nonneg hH.le hB₀]
    _ = _ := by ring

private lemma projected_disk_real (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (A : Mat 4 2) (y : E 2) (r : ℝ) :
    ((ρ.map (PA A)) (Metric.closedBall y r)).toReal =
      (ρ {x : Z 4 2 | ‖PA A x - y‖ ≤ r}).toReal := by
  rw [Measure.map_apply (measurable_PA_fixed A) measurableSet_closedBall]
  congr 2

private lemma positive_dyadic_cover {R b C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ j : ℕ,
          Covered b (fun _ : Unit => ν)
            (fun _ A y => |lowPass (dyadicScale j) (ρ.map (PA A)) y| +
              (ρ univ).toReal)
            (C * massFactor (ρ univ).toReal
              (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal *
              dyadicScale j ^ (-(0.00104 : ℝ))) := by
  obtain ⟨C, hC, hc⟩ := dyadic_cover_bound hR hb hCb hMt hs_lo hs_hi
  obtain ⟨K, hK, hmass⟩ := bounded_source_mass (R := R) (s := s) hCb
  refine ⟨C + K, by positivity, ?_⟩
  intro ρ _ ν _ hsupp hball hzero hν j
  let m := (ρ univ).toReal
  let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
  let W := massFactor m n
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hw : 0 ≤ W := massFactor_nonneg hm hn
  have hmK : m ≤ K :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass ρ hsupp hball)).trans_eq
      (ENNReal.toReal_ofReal hK.le)
  have ht := dyadicScale_pos j
  have hweight : 1 ≤ dyadicScale j ^ (-(0.00104 : ℝ)) := by
    calc
      1 = dyadicScale j ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht (dyadicScale_le_one j)
        (by norm_num)
  have hν' : ∀ A, (∑ _i : Unit, ν A univ) ≤ ENNReal.ofReal M_test := by
    intro A
    simpa only [Fintype.sum_unique] using hν A
  have hconst := covered_constant (b := b) (fun _ : Unit => ν) hν'
    (fun _ _ _ => m) hm (fun _ _ _ => (abs_of_nonneg hm).le)
  have htest : testMass b (fun _ : Unit => ν) = n := by
    simp only [testMass, Fintype.sum_unique, n]
  rw [htest] at hconst
  have hlp := hc ρ ν hsupp hball hzero hν j
  have hadd := covered_add hlp hconst
    (show 0 ≤ C * W * dyadicScale j ^ (-(0.00104 : ℝ)) by positivity)
    (mul_nonneg hm hn)
    (fun _ A y => |lowPass (dyadicScale j) (ρ.map (PA A)) y| + m)
    (by
      intro i A y
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hm), abs_of_nonneg hm])
  apply covered_mono hadd
  have hmn : m * n ≤ K * W * dyadicScale j ^ (-(0.00104 : ℝ)) := by
    calc
      _ ≤ K * W := mul_le_mul hmK (testMass_le_factor hm hn) hn hK.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hweight
  change C * W * dyadicScale j ^ (-(0.00104 : ℝ)) + m * n ≤
    (C + K) * W * dyadicScale j ^ (-(0.00104 : ℝ))
  linarith

/-- **Positive disk-count estimate (`(kakang:positive)`, Part V §15.2).**
Follows from `kakang_weak` by summing dyadic scales with a nonnegative Schwartz majorant. -/
theorem kakang_positive {R b C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ r : ℝ, 0 < r → r ≤ 1 →
          let m : ℝ := (ρ univ).toReal
          let n : ℝ := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
          ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
              ENNReal.ofReal (r ^ (-(2 : ℝ))) * ρ {x : Z 4 2 | ‖PA A x - y‖ ≤ r} ∂(ν A) ∂volume ≤
            ENNReal.ofReal (C * r ^ (-(0.00108 : ℝ)) * n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := positive_dyadic_cover hR hb hCb hMt hs_lo hs_hi
  obtain ⟨D, hD, hdisk⟩ := gaussian_disk_majorant
  refine ⟨D * C * (2 : ℝ) ^ (0.00104 : ℝ), by positivity, ?_⟩
  intro ρ _ ν _ hsupp hball hzero hν r hr hr1
  let m := (ρ univ).toReal
  let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
  let W := massFactor m n
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hw : 0 ≤ W := massFactor_nonneg hm hn
  obtain ⟨j, hj, hj'⟩ := dyadic_scale_exists
    (show 0 < r ^ (1.02 : ℝ) by positivity)
    (Real.rpow_le_one hr.le hr1 (by norm_num))
  have hcov := hc ρ ν hsupp hball hzero hν j
  have hpt : ∀ (_i : Unit) (A : Mat 4 2) (y : E 2) (L : ℝ),
      (∀ z : E 2, abs (abs (lowPass (dyadicScale j) (ρ.map (PA A)) z) + m) ≤ L) →
      ENNReal.ofReal (r ^ (-(2 : ℝ))) *
        ρ {x : Z 4 2 | ‖PA A x - y‖ ≤ r} ≤ ENNReal.ofReal (D * L) := by
    intro i A y L hL
    have hlow : ∀ z : E 2, |lowPass (dyadicScale j) (ρ.map (PA A)) z| ≤ L - m := by
      intro z
      have h := hL z
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hm)] at h
      linarith
    have h := hdisk (ρ.map (PA A)) r (dyadicScale j) (L - m)
      hr (dyadicScale_pos j) hj hlow y
    have hp : (ρ.map (PA A)).real univ = m := by
      rw [Measure.real, Measure.map_apply (measurable_PA_fixed A)
        MeasurableSet.univ, preimage_univ]
    rw [hp, sub_add_cancel, projected_disk_real] at h
    have he := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ (-(2 : ℝ))),
      ENNReal.ofReal_toReal (measure_ne_top ρ _)] at he
    exact he
  have he := covered_evaluate hcov hD.le
    (fun _ A y => ENNReal.ofReal (r ^ (-(2 : ℝ))) *
      ρ {x : Z 4 2 | ‖PA A x - y‖ ≤ r}) hpt
  simp only [Fintype.sum_unique] at he
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  have hscale := dyadic_scale_loss hr hr1 hj'
  change D * (C * W * dyadicScale j ^ (-(0.00104 : ℝ))) ≤
    D * C * (2 : ℝ) ^ (0.00104 : ℝ) * r ^ (-(0.00108 : ℝ)) *
      n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ)
  calc
    _ ≤ D * (C * W * ((2 : ℝ) ^ (0.00104 : ℝ) *
        r ^ (-(0.00108 : ℝ)))) := by gcongr
    _ = _ := by
      unfold W massFactor
      ring

end CodimTwo.Kakeya
