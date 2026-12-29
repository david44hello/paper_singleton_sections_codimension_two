-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.Defs
public import SingletonRect.MatchStep6_StartExp

/-!
# Shared Annular Matching — Part 1: Low-Pass Kernel Decay & Singleton Vanishing

Given any abstract annular Fourier decay hypothesis `AnnularDecayAt s ω` (`ω > 0`, `3 < s < 4`),
proves that on every measurable subset `S ⊆ box 4 2 fam.b × K` of a `SingletonFamily 4 s K`,
the integrated low-pass pairing at scale `t_{N₀} = 2^{-N₀}` vanishes at rate `O((2⁻¹^{N₀})^ω)`:
- `lowPass_kernel_decay`: 3-fold 1D integration by parts on `cutoff` gives `|K_t(w)| ≤ C_K * t / ‖w‖^3`.
- `lowPass_tendsto_zero_of_disjoint`: `lowPass (2⁻¹^N) α y → 0` when `α (ball y δ) = 0`.
- `integral_lowPass_eq_fourier`: exact 2D Fourier identity for `∫ y, lowPass t (ρ.map (PA A)) y ∂ν`.
- `singleton_lowPass_tail_bound`: 729-shift neighbor decomposition + DCT on non-neighbors with
  `L¹` dominator `|lowPass 1| + ∑ |annularField|` proves `|∫ A, ∫ y, lowPass (2⁻¹^{N₀}) ...| ≤ C_tail * (2⁻¹^{N₀})^ω`.
-/

@[expose] public noncomputable section

set_option linter.constructorNameAsVariable false

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical

namespace CodimTwo.AnnularMatching

open KPlane SingletonRect SingletonRect.MatchHelpers CodimTwo CodimTwo.Kakeya

/-- Abstract dyadic annular Fourier decay at exponent `s` with power gain `ω > 0`.
Instantiated both by `lemma_kakang_annulus` (`s ∈ [3.498, 3.5)`, `ω = 0.0003`, from
`KakeyaMaximal3D`) and by `prelim_annulus_decay` (`s ∈ (3.5, 3.5075]`, `ω = (s - 3.5)/20`,
Kakeya-free). -/
def AnnularDecayAt (s ω : ℝ) : Prop :=
  ∀ {R b M_src C_ball M_test : ℝ},
    1 ≤ R → 0 < b → 0 < M_src → 0 < C_ball → 0 < M_test →
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type} [Fintype ι]
        (ρi : ι → Measure (Z 4 2))
        (νi : ι → Kernel (Mat 4 2) (E 2))
        [∀ i, IsFiniteMeasure (ρi i)]
        [∀ i, IsSFiniteKernel (νi i)],
        (∀ i, ρi i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        (Measure.sum ρi) univ ≤ ENNReal.ofReal M_src →
        HasBallBound (Measure.sum ρi) s C_ball →
        (∀ A, A ∉ box 4 2 b → ∀ i, νi i A = 0) →
        (∀ A, (∑ i, νi i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ j : ℕ, 1 ≤ j →
          let t : ℝ := (2 : ℝ)⁻¹ ^ j
          ∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
              ENNReal.ofReal |annularField t (ρi i) A y| ∂(νi i A) ∂volume ≤
            ENNReal.ofReal (C * t ^ ω)

/-! ### Part 1: Smoothness of `cutoff` and 3-fold 1D IBP kernel decay -/

lemma norm_charFun_le_toReal' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] (ξ : E) :
    ‖charFun μ ξ‖ ≤ (μ univ).toReal := by
  rw [charFun_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h1 : ∀ x : E, ‖Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)‖ = 1 := fun x ↦
    Complex.norm_exp_ofReal_mul_I _
  simp_rw [h1, integral_const, smul_eq_mul, mul_one, Measure.real_def]
  exact le_rfl

lemma integrable_finset_sum_r {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α E μ
  | insert i s hi ih =>
    have h1 : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma integral_finset_sum_r {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : ∀ a, ∑ j ∈ insert i s, f j a = f i a + ∑ j ∈ s, f j a := fun a ↦ Finset.sum_insert hi
    simp_rw [h1]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_r s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

lemma integrable_finset_sum_measure_r {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E]
    (s : Finset ι) (μ : ι → Measure α) {f : α → E} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Integrable.add_measure (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma integral_finset_sum_measure_r {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (μ : ι → Measure α) {f : α → E} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ a, f a ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ a, f a ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, integral_add_measure (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_measure_r s μ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

lemma lintegral_finset_sum_r {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : ∀ a, ∑ j ∈ insert i s, f j a = f i a + ∑ j ∈ s, f j a := fun a ↦ Finset.sum_insert hi
    simp_rw [h1]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

lemma cutoff_nonneg_2 (ξ : E 2) : 0 ≤ cutoff ξ := Real.smoothTransition.nonneg _

lemma cutoff_le_one_2 (ξ : E 2) : cutoff ξ ≤ 1 := Real.smoothTransition.le_one _

lemma cutoff_eq_one_2 {ξ : E 2} (h : ‖ξ‖ ≤ 1) : cutoff ξ = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg ξ])

lemma cutoff_eq_zero_2 {ξ : E 2} (h : Real.sqrt 2 ≤ ‖ξ‖) : cutoff ξ = 0 := by
  have h2 : 2 ≤ ‖ξ‖ ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg 2) h
    rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutoff_contDiff_2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoff : E 2 → ℝ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma cutoff_continuous_2 : Continuous (cutoff : E 2 → ℝ) :=
  cutoff_contDiff_2.continuous

lemma cutoff_hasCompactSupport_2 : HasCompactSupport (cutoff : E 2 → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E 2) 2) fun x hx ↦ ?_
  have hx' : 2 < ‖x‖ := by simpa using hx
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

lemma cutoff_integrable_2 {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E 2 ↦ cutoff (t • ξ)) volume :=
  (cutoff_continuous_2.integrable_of_hasCompactSupport cutoff_hasCompactSupport_2).comp_smul ht.ne'

private lemma deriv_eq_zero_of_vanish_gt {f : ℝ → ℝ} (hf : ∀ u : ℝ, 3 / 2 < |u| → f u = 0) :
    ∀ u : ℝ, 3 / 2 < |u| → deriv f u = 0 := by
  intro u hu
  have hopen : IsOpen {x : ℝ | 3 / 2 < |x|} := isOpen_lt continuous_const continuous_abs
  have hev : f =ᶠ[𝓝 u] (fun _ ↦ (0 : ℝ)) := Filter.eventually_of_mem (hopen.mem_nhds hu) hf
  rw [hev.deriv_eq, deriv_const]

private lemma ibp_1d_cexp {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : ∀ u : ℝ, 3 / 2 < |u| → g u = 0) {a : ℝ} (ha : a ≠ 0) :
    ∫ u in (-2 : ℝ)..2, (g u : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) =
      (Complex.I * (a : ℂ))⁻¹ *
        ∫ u in (-2 : ℝ)..2, ((deriv g u : ℝ) : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) := by
  let F : ℝ → ℂ := fun u ↦ (g u : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)
  have hF_deriv : ∀ u ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt F (((deriv g u : ℝ) : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) +
        (g u : ℂ) * (-(Complex.I * (a : ℂ)) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ (g x : ℂ)) ((deriv g u : ℝ) : ℂ) u :=
      ((hg.differentiable (by decide) u).hasDerivAt).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ ↦ -((a * x : ℝ) : ℂ) * Complex.I) (-(Complex.I * (a : ℂ))) u := by
      have hl : HasDerivAt (fun x : ℝ ↦ -(Complex.I * (a : ℂ)) * (x : ℂ)) (-(Complex.I * (a : ℂ)) * 1) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-(Complex.I * (a : ℂ)))
      have hEq : (fun x : ℝ ↦ -((a * x : ℝ) : ℂ) * Complex.I) =
          fun x : ℝ ↦ -(Complex.I * (a : ℂ)) * (x : ℂ) := by
        ext x; push_cast; ring
      rw [hEq]; simpa using hl
    exact h1.mul (h2.cexp.congr_deriv (by ring))
  have h1_int : IntervalIntegrable (fun u : ℝ ↦ ((deriv g u : ℝ) : ℂ) *
      Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)) volume (-2) 2 := by
    have hc : Continuous fun u : ℝ ↦ ((deriv g u : ℝ) : ℂ) *
        Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (hg.continuous_deriv le_rfl)).mul
        (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul continuous_const))
    exact hc.intervalIntegrable _ _
  have h2_int : IntervalIntegrable (fun u : ℝ ↦ (g u : ℂ) *
      (-(Complex.I * (a : ℂ)) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I))) volume (-2) 2 := by
    have hc : Continuous fun u : ℝ ↦ (g u : ℂ) *
        (-(Complex.I * (a : ℂ)) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp hg.continuous).mul
        (continuous_const.mul (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul continuous_const)))
    exact hc.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (h1_int.add h2_int)
  have hF2 : F 2 = 0 := by dsimp [F]; rw [hsupp 2 (by norm_num)]; simp
  have hFm2 : F (-2) = 0 := by dsimp [F]; rw [hsupp (-2) (by norm_num)]; simp
  rw [hF2, hFm2, sub_self, intervalIntegral.integral_add h1_int h2_int] at hFTC
  have hrew : (∫ u in (-2 : ℝ)..2, (g u : ℂ) *
        (-(Complex.I * (a : ℂ)) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I))) =
      -(Complex.I * (a : ℂ)) * ∫ u in (-2 : ℝ)..2, (g u : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hrew] at hFTC
  have hia : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
  have hmul : (Complex.I * (a : ℂ)) *
      ∫ u in (-2 : ℝ)..2, (g u : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) =
      ∫ u in (-2 : ℝ)..2, ((deriv g u : ℝ) : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) := by
    linear_combination -hFTC
  rw [← hmul, inv_mul_cancel_left₀ hia]

private lemma ibp3_1d_cexp {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hsupp : ∀ u : ℝ, 3 / 2 < |u| → g u = 0) {a : ℝ} (ha : a ≠ 0) :
    ‖∫ u in (-2 : ℝ)..2, (g u : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)‖ ≤
      (|a| ^ 3)⁻¹ * ∫ u in (-2 : ℝ)..2, |deriv (deriv (deriv g)) u| := by
  have h1 := ibp_1d_cexp (hg.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)) hsupp ha
  have hg1 : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hs1 := deriv_eq_zero_of_vanish_gt hsupp
  have h2 := ibp_1d_cexp (hg1.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)) hs1 ha
  have hg2 : ContDiff ℝ 1 (deriv (deriv g)) := (contDiff_succ_iff_deriv.mp hg1).2.2
  have hs2 := deriv_eq_zero_of_vanish_gt hs1
  have h3 := ibp_1d_cexp hg2 hs2 ha
  rw [h1, h2, h3, norm_mul, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hnorm_int : ‖∫ u in (-2 : ℝ)..2, ((deriv (deriv (deriv g)) u : ℝ) : ℂ) *
      Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)‖ ≤
      ∫ u in (-2 : ℝ)..2, |deriv (deriv (deriv g)) u| := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -((a * u : ℝ) : ℂ) * Complex.I = ((-(a * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  calc |a|⁻¹ * (|a|⁻¹ * (|a|⁻¹ * ‖∫ u in (-2 : ℝ)..2, ((deriv (deriv (deriv g)) u : ℝ) : ℂ) *
          Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)‖))
      = (|a| ^ 3)⁻¹ * ‖∫ u in (-2 : ℝ)..2, ((deriv (deriv (deriv g)) u : ℝ) : ℂ) *
          Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)‖ := by
        rw [pow_three, mul_inv, mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm_int (by positivity)

/-- Inverse Fourier transform kernel decay for `cutoff`:
`∃ C_K > 0, ∀ t > 0, ∀ w ≠ 0, ‖∫ ξ : E 2, (cutoff (t • ξ) : ℂ) * exp(-i ⟨w, ξ⟩)‖ ≤ C_K * t / ‖w‖^3`. -/
theorem lowPass_kernel_decay :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {t : ℝ}, 0 < t → ∀ w : E 2, w ≠ 0 →
      ‖∫ ξ : E 2, (cutoff (t • ξ) : ℂ) * Complex.exp (-((inner ℝ w ξ : ℝ) : ℂ) * Complex.I) ∂volume‖ ≤
        C_K * t / ‖w‖ ^ 3 := by
  let g2 : ℝ → ℝ → ℝ := fun u v ↦ Real.smoothTransition (2 - (u ^ 2 + v ^ 2))
  have hg2_eq_cut : ∀ ξ : E 2, g2 (ξ 0) (ξ 1) = cutoff ξ := fun ξ ↦ by
    dsimp [g2, cutoff]; congr 1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hg2_symm : ∀ u v, g2 u v = g2 v u := fun u v ↦ by dsimp [g2]; ring_nf
  have hg2_supp : ∀ u v, 3 / 2 < |u| → g2 u v = 0 := fun u v hu ↦ by
    dsimp [g2]
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs u, sq_nonneg v])
  let φ : ℝ × ℝ → ℝ := fun p ↦ g2 p.1 p.2
  have hφ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
  have hD3_cont : Continuous fun p : ℝ × ℝ ↦ deriv (deriv (deriv (fun u ↦ g2 u p.2))) p.1 := by
    let e₁ : ℝ × ℝ := (1, 0)
    have hle_top : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun _ ↦
      WithTop.coe_le_coe.mpr le_top
    have hEq : (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (fun u ↦ g2 u p.2))) p.1) =
        fun p ↦ iteratedFDeriv ℝ 3 φ p (fun _ ↦ e₁) := by
      ext ⟨u, v⟩
      have hcomp : ∀ n : ℕ, (fun t : ℝ ↦ iteratedFDeriv ℝ n φ (t, v) (fun _ ↦ e₁)) =
          deriv^[n] (fun t : ℝ ↦ g2 t v) := by
        intro n
        induction n with
        | zero => ext t; simp [φ]
        | succ n ih =>
          rw [Function.iterate_succ']
          ext t
          have hφ_it : ContDiff ℝ 1 (iteratedFDeriv ℝ n φ) :=
            hφ_cd.iteratedFDeriv_right (by
              have h1 : ((1 + n : ℕ) : ℕ∞) ≤ (⊤ : ℕ∞) := le_top
              exact WithTop.coe_le_coe.mpr h1)
          have hcd_n : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ iteratedFDeriv ℝ n φ x (fun _ ↦ e₁)) :=
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ (fun _ ↦ e₁)).contDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top)).comp hφ_it
          have hcurve : HasDerivAt (fun s : ℝ ↦ (s, v)) e₁ t := by
            simpa [e₁] using (hasDerivAt_id t).prodMk (hasDerivAt_const t v)
          have hfderiv := (hcd_n.differentiable (by decide) (t, v)).hasFDerivAt.comp_hasDerivAt t hcurve
          have hval : deriv (fun s : ℝ ↦ iteratedFDeriv ℝ n φ (s, v) (fun _ ↦ e₁)) t =
              fderiv ℝ (fun x : ℝ × ℝ ↦ iteratedFDeriv ℝ n φ x (fun _ ↦ e₁)) (t, v) e₁ := hfderiv.deriv
          rw [Function.comp_apply, ← ih, hval]
          have hlin : fderiv ℝ (fun x : ℝ × ℝ ↦ iteratedFDeriv ℝ n φ x (fun _ ↦ e₁)) (t, v) e₁ =
              fderiv ℝ (iteratedFDeriv ℝ n φ) (t, v) e₁ (fun _ ↦ e₁) := by
            let L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ →L[ℝ] ℝ :=
              ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ (fun _ ↦ e₁)
            have h1 := L.hasFDerivAt.comp (t, v) (hφ_it.differentiable (by decide) (t, v)).hasFDerivAt
            have h2 : (fun x : ℝ × ℝ ↦ iteratedFDeriv ℝ n φ x (fun _ ↦ e₁)) = L ∘ iteratedFDeriv ℝ n φ := rfl
            rw [h2, h1.fderiv]; rfl
          rw [hlin]
          exact iteratedFDeriv_succ_apply_left (n := n) (f := φ) (x := (t, v)) (m := fun _ ↦ e₁)
      simpa [Function.iterate_succ'] using (congrFun (hcomp 3) u).symm
    rw [hEq]
    have h1 : Continuous (iteratedFDeriv ℝ 3 φ) :=
      (hφ_cd.iteratedFDeriv_right (m := 0) (by
        have : ((0 + 3 : ℕ) : ℕ∞) ≤ (⊤ : ℕ∞) := le_top
        exact WithTop.coe_le_coe.mpr this)).continuous
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ ℝ × ℝ) ℝ (fun _ ↦ e₁)).continuous).comp h1
  have hcomp_box : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_raw, hM_raw⟩ := hcomp_box.exists_bound_of_continuousOn hD3_cont.continuousOn
  set M : ℝ := max M_raw 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bd : ∀ u ∈ Icc (-2 : ℝ) 2, ∀ v ∈ Icc (-2 : ℝ) 2,
      |deriv (deriv (deriv (fun t ↦ g2 t v))) u| ≤ M := fun u hu v hv ↦ by
    have h := hM_raw (u, v) ⟨hu, hv⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  -- Main bound for `t = 1`:
  have hunit : ∀ a : E 2, a ≠ 0 →
      ‖∫ ξ : E 2, (cutoff ξ : ℂ) * Complex.exp (-((inner ℝ a ξ : ℝ) : ℂ) * Complex.I) ∂volume‖ ≤
        64 * M / ‖a‖ ^ 3 := by
    intro a ha
    let e2 : E 2 ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
    have he2_mp : MeasurePreserving e2 (volume : Measure (E 2)) ((volume : Measure ℝ).prod volume) :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
    let F2 : ℝ × ℝ → ℂ := fun p ↦ (g2 p.1 p.2 : ℂ) *
      Complex.exp (-((a 0 * p.1 + a 1 * p.2 : ℝ) : ℂ) * Complex.I)
    have hEq_e2 : (∫ ξ : E 2, (cutoff ξ : ℂ) * Complex.exp (-((inner ℝ a ξ : ℝ) : ℂ) * Complex.I) ∂volume) =
        ∫ p : ℝ × ℝ, F2 p ∂((volume : Measure ℝ).prod volume) := by
      have hcomp := he2_mp.integral_comp e2.measurableEmbedding F2
      rw [← hcomp]; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      change (cutoff ξ : ℂ) * Complex.exp (-((inner ℝ a ξ : ℝ) : ℂ) * Complex.I) = F2 (e2 ξ)
      have he2_val : e2 ξ = (ξ 0, ξ 1) := rfl
      rw [he2_val]; dsimp [F2]; rw [hg2_eq_cut ξ, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]; congr 3; ring
    have h1d_est : ∀ (c₁ c₂ : ℝ), c₁ ≠ 0 →
        ‖∫ p : ℝ × ℝ, (g2 p.1 p.2 : ℂ) * Complex.exp (-((c₁ * p.1 + c₂ * p.2 : ℝ) : ℂ) * Complex.I)
          ∂((volume : Measure ℝ).prod volume)‖ ≤ 16 * M / |c₁| ^ 3 := by
      intro c₁ c₂ hc₁
      have hF_int' : Integrable (fun p : ℝ × ℝ ↦ (g2 p.1 p.2 : ℂ) *
          Complex.exp (-((c₁ * p.1 + c₂ * p.2 : ℝ) : ℂ) * Complex.I)) ((volume : Measure ℝ).prod volume) := by
        have hc : Continuous fun p : ℝ × ℝ ↦ (g2 p.1 p.2 : ℂ) *
            Complex.exp (-((c₁ * p.1 + c₂ * p.2 : ℝ) : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp hφ_cd.continuous).mul
            (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).neg).mul continuous_const))
        refine hc.integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.intro hcomp_box fun p hp ↦ ?_
        have h0 : g2 p.1 p.2 = 0 := by
          by_contra hne; apply hp
          have h1 : |p.1| ≤ 3 / 2 := by by_contra h; push Not at h; exact hne (hg2_supp p.1 p.2 h)
          have h2 : |p.2| ≤ 3 / 2 := by
            by_contra h; push Not at h; rw [hg2_symm] at hne; exact hne (hg2_supp p.2 p.1 h)
          exact ⟨abs_le.mp (h1.trans (by norm_num)), abs_le.mp (h2.trans (by norm_num))⟩
        simp [h0]
      rw [MeasureTheory.integral_prod_symm _ hF_int']
      have hv_zero : ∀ v : ℝ, v ∉ Icc (-2 : ℝ) 2 →
          (∫ u : ℝ, (g2 u v : ℂ) * Complex.exp (-((c₁ * u + c₂ * v : ℝ) : ℂ) * Complex.I) ∂volume) = 0 := by
        intro v hv
        have hv' : 3 / 2 < |v| := by
          rw [mem_Icc] at hv; push Not at hv
          rcases lt_or_ge v (-2) with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · have h2 := hv h; rw [abs_of_nonneg (by linarith)]; linarith
        have hzero : ∀ u : ℝ, g2 u v = 0 := fun u ↦ by rw [hg2_symm]; exact hg2_supp v u hv'
        simp [hzero]
      have hset_eq : (∫ v : ℝ, ∫ u : ℝ, (g2 u v : ℂ) *
            Complex.exp (-((c₁ * u + c₂ * v : ℝ) : ℂ) * Complex.I) ∂volume ∂volume) =
          ∫ v in Icc (-2 : ℝ) 2, ∫ u : ℝ, (g2 u v : ℂ) *
            Complex.exp (-((c₁ * u + c₂ * v : ℝ) : ℂ) * Complex.I) ∂volume ∂volume := by
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        by_cases hv : v ∈ Icc (-2 : ℝ) 2
        · rw [indicator_of_mem hv]
        · rw [indicator_of_notMem hv]; exact hv_zero v hv
      rw [hset_eq]
      have hinner_bd : ∀ v ∈ Icc (-2 : ℝ) 2,
          ‖∫ u : ℝ, (g2 u v : ℂ) * Complex.exp (-((c₁ * u + c₂ * v : ℝ) : ℂ) * Complex.I) ∂volume‖ ≤
            4 * M / |c₁| ^ 3 := by
        intro v hv
        have hfac : ∀ u : ℝ, (g2 u v : ℂ) * Complex.exp (-((c₁ * u + c₂ * v : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-((c₂ * v : ℝ) : ℂ) * Complex.I) *
              ((g2 u v : ℂ) * Complex.exp (-((c₁ * u : ℝ) : ℂ) * Complex.I)) := fun u ↦ by
          rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        simp_rw [hfac, integral_const_mul, norm_mul,
          show -((c₂ * v : ℝ) : ℂ) * Complex.I = ((-(c₂ * v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        have hint_eq : (∫ u : ℝ, (g2 u v : ℂ) * Complex.exp (-((c₁ * u : ℝ) : ℂ) * Complex.I) ∂volume) =
            ∫ u in (-2 : ℝ)..2, (g2 u v : ℂ) * Complex.exp (-((c₁ * u : ℝ) : ℂ) * Complex.I) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
            ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          by_cases hu : u ∈ Ioc (-2 : ℝ) 2
          · rw [indicator_of_mem hu]
          · rw [indicator_of_notMem hu]
            have hu' : 3 / 2 < |u| := by
              rw [mem_Ioc] at hu; push Not at hu
              rcases le_or_gt u (-2) with h | h
              · rw [abs_of_neg (by linarith)]; linarith
              · have h2 := hu h; rw [abs_of_nonneg (by linarith)]; linarith
            simp [hg2_supp u v hu']
        rw [hint_eq]
        have hcd_v : ContDiff ℝ 3 (fun u : ℝ ↦ g2 u v) :=
          (hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_id.prodMk contDiff_const)
        refine (ibp3_1d_cexp hcd_v (fun u hu ↦ hg2_supp u v hu) hc₁).trans ?_
        rw [div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle_M : ∫ u in (-2 : ℝ)..2, |deriv (deriv (deriv (fun t ↦ g2 t v))) u| ≤
            ∫ _u in (-2 : ℝ)..2, M := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const fun u hu ↦ hM_bd u hu v hv
          exact (continuous_abs.comp (hD3_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
        refine hle_M.trans (le_of_eq ?_)
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hmeas_v : IntegrableOn (fun _ : ℝ ↦ 4 * M / |c₁| ^ 3) (Icc (-2 : ℝ) 2) volume :=
        integrableOn_const (by simp)
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on (hF_int'.integral_prod_right.norm.integrableOn) hmeas_v measurableSet_Icc hinner_bd).trans ?_
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      simp only [smul_eq_mul]; ring_nf; rfl
    rw [hEq_e2]
    rcases le_total |a 1| |a 0| with h01 | h10
    · have ha0_ne : a 0 ≠ 0 := by
        intro h0; apply ha; ext i; fin_cases i
        · exact h0
        · simp [h0] at h01; exact h01
      have hnorm_le : ‖a‖ ^ 2 ≤ 2 * |a 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
        nlinarith [sq_nonneg |a 0|, sq_nonneg |a 1|, mul_self_le_mul_self (abs_nonneg _) h01]
      have hpow3 : ‖a‖ ^ 3 ≤ 4 * |a 0| ^ 3 := by
        have h1 : ‖a‖ ≤ Real.sqrt 2 * |a 0| := by
          have := Real.sqrt_le_sqrt hnorm_le
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)] at this
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 3
        rw [mul_pow] at h2
        have hs2 : Real.sqrt 2 ^ 3 ≤ 4 := by
          have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hle2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        exact h2.trans (mul_le_mul_of_nonneg_right hs2 (by positivity))
      refine (h1d_est (a 0) (a 1) ha0_ne).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have ha1_ne : a 1 ≠ 0 := by
        intro h1; apply ha; ext i; fin_cases i
        · simp [h1] at h10; exact h10
        · exact h1
      have hswap : (∫ p : ℝ × ℝ, F2 p ∂((volume : Measure ℝ).prod volume)) =
          ∫ p : ℝ × ℝ, (g2 p.1 p.2 : ℂ) * Complex.exp (-((a 1 * p.1 + a 0 * p.2 : ℝ) : ℂ) * Complex.I)
            ∂((volume : Measure ℝ).prod volume) := by
        rw [← (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).integral_comp
          MeasurableEquiv.prodComm.measurableEmbedding]
        refine integral_congr_ae (ae_of_all _ fun ⟨u, v⟩ ↦ ?_)
        dsimp [F2]; rw [hg2_symm u v]; congr 3; ring
      rw [hswap]
      have hnorm_le : ‖a‖ ^ 2 ≤ 2 * |a 1| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
        nlinarith [sq_nonneg |a 0|, sq_nonneg |a 1|, mul_self_le_mul_self (abs_nonneg _) h10]
      have hpow3 : ‖a‖ ^ 3 ≤ 4 * |a 1| ^ 3 := by
        have h1 : ‖a‖ ≤ Real.sqrt 2 * |a 1| := by
          have := Real.sqrt_le_sqrt hnorm_le
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)] at this
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 3
        rw [mul_pow] at h2
        have hs2 : Real.sqrt 2 ^ 3 ≤ 4 := by
          have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hle2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        exact h2.trans (mul_le_mul_of_nonneg_right hs2 (by positivity))
      refine (h1d_est (a 1) (a 0) ha1_ne).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  refine ⟨64 * M, by positivity, fun {t} ht w hw ↦ ?_⟩
  have hscale : (∫ ξ : E 2, (cutoff (t • ξ) : ℂ) * Complex.exp (-((inner ℝ w ξ : ℝ) : ℂ) * Complex.I) ∂volume) =
      (t ^ (-2 : ℤ) : ℝ) • ∫ u : E 2, (cutoff u : ℂ) *
        Complex.exp (-((inner ℝ (t⁻¹ • w) u : ℝ) : ℂ) * Complex.I) ∂volume := by
    have hch := Measure.integral_comp_smul (μ := (volume : Measure (E 2)))
      (fun u : E 2 ↦ (cutoff u : ℂ) * Complex.exp (-((inner ℝ (t⁻¹ • w) u : ℝ) : ℂ) * Complex.I)) t
    have hrew : (fun ξ : E 2 ↦ (cutoff (t • ξ) : ℂ) * Complex.exp (-((inner ℝ (t⁻¹ • w) (t • ξ) : ℝ) : ℂ) * Complex.I)) =
        fun ξ : E 2 ↦ (cutoff (t • ξ) : ℂ) * Complex.exp (-((inner ℝ w ξ : ℝ) : ℂ) * Complex.I) := by
      ext ξ; rw [inner_smul_left, inner_smul_right, conj_trivial]; field_simp [ht.ne']
    have hfr : Module.finrank ℝ (E 2) = 2 := by simp [E]
    rw [← hrew, hch, hfr, abs_of_pos (by positivity), zpow_neg, zpow_two, sq]
  rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htw_ne : t⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero ht.ne') hw
  refine (mul_le_mul_of_nonneg_left (hunit (t⁻¹ • w) htw_ne) (by positivity)).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_pow, zpow_neg, zpow_two]
  field_simp [ht.ne', (norm_ne_zero_iff.mpr hw)]

/-- If `α` assigns zero measure to `ball y δ` (`δ > 0`), then `lowPass (2⁻¹^N) α y → 0` as `N → ∞`. -/
theorem lowPass_tendsto_zero_of_disjoint (α : Measure (E 2)) [IsFiniteMeasure α]
    (y : E 2) {δ : ℝ} (hδ : 0 < δ) (hzero : α (Metric.ball y δ) = 0) :
    Tendsto (fun N : ℕ ↦ lowPass ((2 : ℝ)⁻¹ ^ N) α y) atTop (𝓝 0) := by
  obtain ⟨C_K, hCK, hdec⟩ := lowPass_kernel_decay
  have hbd : ∀ N : ℕ, |lowPass ((2 : ℝ)⁻¹ ^ N) α y| ≤
      (2 * Real.pi) ^ (-(2 : ℝ)) * (C_K / δ ^ 3 * (α univ).toReal) * (2 : ℝ)⁻¹ ^ N := by
    intro N
    set t : ℝ := (2 : ℝ)⁻¹ ^ N
    have ht : 0 < t := by positivity
    unfold lowPass
    have hpi_nn : 0 ≤ (2 * Real.pi) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    simp only [Nat.cast_ofNat]
    rw [abs_mul, abs_of_nonneg hpi_nn, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hpi_nn
    -- Swap `∫ ξ` and `∫ x ∂α` inside `charFun α ξ`:
    let G : E 2 × E 2 → ℂ := fun p ↦ (cutoff (t • p.1) : ℂ) *
      Complex.exp (((inner ℝ (p.2 - y) p.1 : ℝ) : ℂ) * Complex.I)
    have hG_int : Integrable G (volume.prod α) := by
      have hc : Continuous G :=
        (Complex.continuous_ofReal.comp ((cutoff_continuous_2.comp (continuous_const_smul t)).comp continuous_fst)).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (Continuous.inner (continuous_snd.sub continuous_const) continuous_fst)).mul continuous_const))
      refine ((cutoff_integrable_2 ht).comp_fst α).mono' hc.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      dsimp [G]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg_2 _),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcf_swap : (∫ ξ : E 2, cutoff (t • ξ) * (charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) =
        (∫ x : E 2, ∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
          Complex.exp (-((inner ℝ (y - x) ξ : ℝ) : ℂ) * Complex.I) ∂volume ∂α).re := by
      have h1 : ∀ ξ : E 2, cutoff (t • ξ) * (charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re =
          (∫ x : E 2, G (ξ, x) ∂α).re := by
        intro ξ
        rw [← Complex.re_ofReal_mul, charFun_apply, ← integral_mul_const, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp [G]; rw [← Complex.exp_add]; congr 2
        rw [inner_sub_left]; push_cast; ring
      simp_rw [h1]
      have hint_ξ : Integrable (fun ξ : E 2 ↦ ∫ x : E 2, G (ξ, x) ∂α) volume := hG_int.integral_prod_left
      change (∫ ξ : E 2, Complex.reCLM (∫ x : E 2, G (ξ, x) ∂α)) = _
      rw [Complex.reCLM.integral_comp_comm hint_ξ, MeasureTheory.integral_integral_swap hG_int]
      simp only [Complex.reCLM_apply]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp [G]; congr 2; rw [inner_sub_left, inner_sub_left]; push_cast; ring
    rw [hcf_swap]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hae : ∀ᵐ x ∂α, ‖∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
        Complex.exp (-((inner ℝ (y - x) ξ : ℝ) : ℂ) * Complex.I) ∂volume‖ ≤ C_K * t / δ ^ 3 := by
      have hnot : ∀ᵐ x ∂α, x ∉ Metric.ball y δ := by
        rw [ae_iff]; simpa only [not_not, Set.setOf_mem_eq] using hzero
      filter_upwards [hnot] with x hx
      have hge : δ ≤ ‖y - x‖ := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx; exact not_lt.mp hx
      have hne : y - x ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hδ hge).ne'
      refine (hdec ht (y - x) hne).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hδ.le hge 3)
    have hnorm_int : Integrable (fun x : E 2 ↦ ‖∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
        Complex.exp (-((inner ℝ (y - x) ξ : ℝ) : ℂ) * Complex.I) ∂volume‖) α := by
      have hEq : (fun x : E 2 ↦ ‖∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
          Complex.exp (-((inner ℝ (y - x) ξ : ℝ) : ℂ) * Complex.I) ∂volume‖) =
          fun x ↦ ‖∫ ξ : E 2, G (ξ, x) ∂volume‖ := by
        ext x; congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp [G]; congr 2; rw [inner_sub_left, inner_sub_left]; push_cast; ring
      rw [hEq]; exact hG_int.integral_prod_right.norm
    refine (integral_mono_ae hnorm_int (integrable_const _) hae).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul, Measure.real_def]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h0 : Tendsto (fun N : ℕ ↦ (2 * Real.pi) ^ (-(2 : ℝ)) * (C_K / δ ^ 3 * (α univ).toReal) * (2 : ℝ)⁻¹ ^ N)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul
      ((2 * Real.pi) ^ (-(2 : ℝ)) * (C_K / δ ^ 3 * (α univ).toReal))
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp h0) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h1 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  exact (hbd N).trans_lt h1

/-! ### Part 2: Exact Fourier identity and telescoping for `lowPass` and `annularField` -/

/-- Exact 2D Fourier pairing identity for `lowPass t`:
`∫ y, lowPass t (ρ.map (PA A)) y ∂ν = (2π)⁻² * ∫ ξ, cutoff (t • ξ) * (charFun (ρ.map (PA A)) ξ * conj (charFun ν ξ)).re`. -/
theorem integral_lowPass_eq_fourier (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (ν : Measure (E 2)) [IsFiniteMeasure ν] (A : Mat 4 2) {t : ℝ} (ht : 0 < t) :
    ∫ y : E 2, lowPass t (ρ.map (PA A)) y ∂ν =
      (2 * Real.pi) ^ (-(2 : ℝ)) *
        ∫ ξ : E 2, cutoff (t • ξ) *
          (charFun (ρ.map (PA A)) ξ * starRingEnd ℂ (charFun ν ξ)).re ∂volume := by
  let α := ρ.map (PA A)
  haveI : IsFiniteMeasure α := Measure.isFiniteMeasure_map _ _
  let H : E 2 × E 2 → ℝ := fun p ↦
    cutoff (t • p.2) * (charFun α p.2 * Complex.exp (-((inner ℝ p.1 p.2 : ℝ) : ℂ) * Complex.I)).re
  have hH_int : Integrable H (ν.prod volume) := by
    have hc : Continuous H :=
      (cutoff_continuous_2.comp (continuous_const_smul t |>.comp continuous_snd)).mul
        (Complex.continuous_re.comp (((continuous_charFun (μ := α)).comp continuous_snd).mul
          (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
            (Continuous.inner continuous_fst continuous_snd)).neg).mul continuous_const))))
    refine (((cutoff_integrable_2 ht).const_mul (α univ).toReal).comp_snd ν).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    dsimp [H]
    rw [abs_mul, abs_of_nonneg (cutoff_nonneg_2 _)]
    have hre : |(charFun α p.2 * Complex.exp (-((inner ℝ p.1 p.2 : ℝ) : ℂ) * Complex.I)).re| ≤ (α univ).toReal := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, show -((inner ℝ p.1 p.2 : ℝ) : ℂ) * Complex.I = ((-(inner ℝ p.1 p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (norm_charFun_le_toReal' α p.2)
    nlinarith [cutoff_nonneg_2 (t • p.2)]
  unfold lowPass
  rw [integral_const_mul]
  congr 1
  change ∫ y : E 2, ∫ ξ : E 2, H (y, ξ) ∂volume ∂ν = _
  rw [MeasureTheory.integral_integral_swap hH_int]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp [H]
  rw [integral_const_mul]
  congr 1
  have hcf_conj : ∫ y : E 2, Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) ∂ν =
      starRingEnd ℂ (charFun ν ξ) := by
    rw [charFun_apply (μ := ν) (t := ξ), ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj]
    congr 1; simp
  have hint_y : Integrable (fun y : E 2 ↦ charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)) ν := by
    refine (integrable_const ‖charFun α ξ‖).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact (continuous_const.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (Continuous.inner continuous_id continuous_const)).neg).mul continuous_const))).aestronglyMeasurable
    · rw [norm_mul, show -((inner ℝ y ξ : ℝ) : ℂ) * Complex.I = ((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcomm := Complex.reCLM.integral_comp_comm hint_y
  simp only [Complex.reCLM_apply] at hcomm
  rw [hcomm, integral_const_mul, hcf_conj]

/-- Exact dyadic telescoping identity between `lowPass` and `annularField`:
`lowPass (2⁻¹^N) (ρ.map (PA A)) y - lowPass (2⁻¹^N₀) (ρ.map (PA A)) y = ∑ j ∈ Ico N₀ N, annularField (2⁻¹^(j+1)) ρ A y`. -/
lemma lowPass_sub_eq_sum_annularField (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (A : Mat 4 2) (y : E 2) {N₀ N : ℕ} (hN : N₀ ≤ N) :
    lowPass ((2 : ℝ)⁻¹ ^ N) (ρ.map (PA A)) y - lowPass ((2 : ℝ)⁻¹ ^ N₀) (ρ.map (PA A)) y =
      ∑ j ∈ Finset.Ico N₀ N, annularField ((2 : ℝ)⁻¹ ^ (j + 1)) ρ A y := by
  let α := ρ.map (PA A)
  haveI : IsFiniteMeasure α := Measure.isFiniteMeasure_map _ _
  have hint_cut : ∀ m : ℕ, Integrable (fun ξ : E 2 ↦ cutoff (((2 : ℝ)⁻¹ ^ m) • ξ) *
      (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re) volume := fun m ↦ by
    have hc : Continuous fun ξ : E 2 ↦ cutoff (((2 : ℝ)⁻¹ ^ m) • ξ) *
        (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re :=
      (cutoff_continuous_2.comp (continuous_const_smul _)).mul
        (Complex.continuous_re.comp ((continuous_charFun (μ := α)).mul
          (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
            (Continuous.inner continuous_const continuous_id)).neg).mul continuous_const))))
    refine ((cutoff_integrable_2 (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)).const_mul (α univ).toReal).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg_2 _)]
    have hre : |(charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re| ≤ (α univ).toReal := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, show -((inner ℝ y ξ : ℝ) : ℂ) * Complex.I = ((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact norm_charFun_le_toReal' α ξ
    nlinarith [cutoff_nonneg_2 (((2 : ℝ)⁻¹ ^ m) • ξ)]
  have hint_psi : ∀ j : ℕ, Integrable (fun ξ : E 2 ↦ psiDyadic (((2 : ℝ)⁻¹ ^ (j + 1)) • ξ) *
      (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re) volume := fun j ↦ by
    have hEq : (fun ξ : E 2 ↦ psiDyadic (((2 : ℝ)⁻¹ ^ (j + 1)) • ξ) *
        (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re) =
        fun ξ ↦ cutoff (((2 : ℝ)⁻¹ ^ (j + 1)) • ξ) *
          (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re -
        cutoff (((2 : ℝ)⁻¹ ^ j) • ξ) *
          (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re := by
      ext ξ; unfold psiDyadic
      have h2 : (2 : ℝ) • (((2 : ℝ)⁻¹ ^ (j + 1)) • ξ) = ((2 : ℝ)⁻¹ ^ j) • ξ := by
        rw [smul_smul, pow_succ']; congr 1; ring
      rw [h2]; ring
    rw [hEq]; exact (hint_cut (j + 1)).sub (hint_cut j)
  unfold lowPass annularField
  rw [← mul_sub, ← Finset.mul_sum, ← integral_sub (hint_cut N) (hint_cut N₀),
    ← integral_finset_sum_r _ (fun j _ ↦ hint_psi j)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [← sub_mul, ← Finset.sum_mul]
  congr 1
  have h1 := cutoff_add_sum_psiDyadic N ξ
  have h2 := cutoff_add_sum_psiDyadic N₀ ξ
  have hsum : ∑ j ∈ Finset.Ico N₀ N, psiDyadic (((2 : ℝ)⁻¹ ^ (j + 1)) • ξ) =
      (∑ j ∈ Finset.range N, psiDyadic (((2 : ℝ)⁻¹ ^ (j + 1)) • ξ)) -
      (∑ j ∈ Finset.range N₀, psiDyadic (((2 : ℝ)⁻¹ ^ (j + 1)) • ξ)) :=
    Finset.sum_Ico_eq_sub _ hN
  linarith

/-- Pointwise bound `|lowPass t (ρ.map (PA A)) y| ≤ (2π)⁻² * (4 * (2 / t)^2) * (ρ univ).toReal`. -/
lemma abs_lowPass_le (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] (A : Mat 4 2) (y : E 2)
    {t : ℝ} (ht : 0 < t) :
    |lowPass t (ρ.map (PA A)) y| ≤ (2 * Real.pi) ^ (-(2 : ℝ)) * (16 / t ^ 2) * (ρ univ).toReal := by
  let α := ρ.map (PA A)
  haveI : IsFiniteMeasure α := Measure.isFiniteMeasure_map _ _
  have hα_univ : (α univ).toReal = (ρ univ).toReal := by
    have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
    dsimp [α]; rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
  unfold lowPass
  rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : {ξ : E 2 | cutoff (t • ξ) ≠ 0} ⊆ {ξ : E 2 | ∀ i : Fin 2, |ξ i| ≤ 2 / t} := by
    intro ξ hξ i
    have hlt : ‖t • ξ‖ < Real.sqrt 2 := by
      by_contra hge; push Not at hge; exact hξ (cutoff_eq_zero_2 hge)
    rw [norm_smul, Real.norm_of_nonneg ht.le] at hlt
    have hnorm : ‖ξ‖ ≤ 2 / t := by
      rw [le_div_iff₀ ht]
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    exact (PiLp.norm_apply_le ξ i).trans hnorm
  let Bbox : Set (E 2) := {ξ : E 2 | ∀ i : Fin 2, |ξ i| ≤ 2 / t}
  have hBbox_m : MeasurableSet Bbox := by
    have hEq : Bbox = ⋂ i : Fin 2, {ξ : E 2 | |ξ i| ≤ 2 / t} := by ext ξ; simp [Bbox]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const).measurableSet
  have hvol_B : (volume : Measure (E 2)) Bbox = ENNReal.ofReal (16 / t ^ 2) := by
    let e2 : E 2 ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
    have hmp : MeasurePreserving e2 (volume : Measure (E 2)) ((volume : Measure ℝ).prod volume) :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
    have hset : Bbox = e2 ⁻¹' (Icc (-(2 / t)) (2 / t) ×ˢ Icc (-(2 / t)) (2 / t)) := by
      ext ξ; simp [Bbox, e2, Fin.forall_fin_two, abs_le]; tauto
    rw [hset, hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith [div_pos two_pos ht])]
    congr 1; field_simp [ht.ne']; ring
  have hset_int : (∫ ξ : E 2, cutoff (t • ξ) * (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re) =
      ∫ ξ in Bbox, cutoff (t • ξ) * (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re := by
    rw [← integral_indicator hBbox_m]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Bbox
    · rw [indicator_of_mem hξ]
    · rw [indicator_of_notMem hξ]
      have h0 : cutoff (t • ξ) = 0 := by by_contra hne; exact hξ (hsub hne)
      simp [h0]
  rw [hset_int, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpw : ∀ ξ ∈ Bbox,
      ‖cutoff (t • ξ) * (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re‖ ≤ (ρ univ).toReal := by
    intro ξ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg_2 _)]
    have hre : |(charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re| ≤ (ρ univ).toReal := by
      rw [← hα_univ]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, show -((inner ℝ y ξ : ℝ) : ℂ) * Complex.I = ((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact norm_charFun_le_toReal' α ξ
    calc cutoff (t • ξ) * |(charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re|
        ≤ 1 * (ρ univ).toReal := mul_le_mul (cutoff_le_one_2 _) hre (abs_nonneg _) zero_le_one
      _ = (ρ univ).toReal := one_mul _
  have hint_on : IntegrableOn (fun ξ : E 2 ↦ ‖cutoff (t • ξ) *
      (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re‖) Bbox volume := by
    refine (integrableOn_const (C := (ρ univ).toReal) (by rw [hvol_B]; exact ENNReal.ofReal_lt_top.ne)).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact ((cutoff_continuous_2.comp (continuous_const_smul t)).mul
        (Complex.continuous_re.comp ((continuous_charFun (μ := α)).mul
          (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
            (Continuous.inner continuous_const continuous_id)).neg).mul continuous_const))))).norm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hξ : ξ ∈ Bbox
      · exact hpw ξ hξ
      · have h0 : cutoff (t • ξ) = 0 := by by_contra hne; exact hξ (hsub hne)
        simp [h0, ENNReal.toReal_nonneg]
  refine (setIntegral_mono_on hint_on (integrableOn_const (by rw [hvol_B]; exact ENNReal.ofReal_lt_top.ne)) hBbox_m hpw).trans ?_
  rw [setIntegral_const, Measure.real_def, hvol_B, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-! ### Part 3: Measurable restricted pushforward kernel and Singleton Vanishing -/

/-- The finite kernel sending `A ↦ ((fam.σ A).restrict (Prod.mk A ⁻¹' S_set)).map (PA A)`. -/
def restrictPushKernel {s : ℝ} {K : Set (Z 4 2)} (fam : SingletonFamily 4 s K)
    {S_set : Set (Mat 4 2 × Z 4 2)} (hE : MeasurableSet S_set) : Kernel (Mat 4 2) (E 2) where
  toFun A := ((fam.σ A).restrict (Prod.mk A ⁻¹' S_set)).map (PA A)
  measurable' := by
    let _ : IsSFiniteKernel fam.σ := fam.hSFin
    refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
    have hEq : (fun A : Mat 4 2 ↦ ((fam.σ A).restrict (Prod.mk A ⁻¹' S_set)).map (PA A) U) =
        fun A ↦ fam.σ A (Prod.mk A ⁻¹' ({p : Mat 4 2 × Z 4 2 | PA p.1 p.2 ∈ U} ∩ S_set)) := by
      ext A
      have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hPA_m hU, Measure.restrict_apply (hPA_m hU)]; rfl
    rw [hEq]
    exact Kernel.measurable_kernel_prodMk_left ((hU.preimage measurable_PA_joint).inter hE)

instance isFiniteKernel_restrictPushKernel {s : ℝ} {K : Set (Z 4 2)} (fam : SingletonFamily 4 s K)
    {S_set : Set (Mat 4 2 × Z 4 2)} (hE : MeasurableSet S_set) :
    IsFiniteKernel (restrictPushKernel fam hE) := by
  refine ⟨⟨ENNReal.ofReal fam.Cmass, ENNReal.ofReal_lt_top, fun A ↦ ?_⟩⟩
  change ((fam.σ A).restrict (Prod.mk A ⁻¹' S_set)).map (PA A) univ ≤ ENNReal.ofReal fam.Cmass
  have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact (measure_mono (subset_univ _)).trans (fam.hmass A)

private lemma continuous_finset_sum_r {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuous_lowPass_joint (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] {t : ℝ} (ht : 0 < t) :
    Continuous fun p : Mat 4 2 × E 2 ↦ lowPass t (ρ.map (PA p.1)) p.2 := by
  letI : FirstCountableTopology (Mat 4 2) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 4 → ℝ))
  unfold lowPass
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun ξ : E 2 ↦ (ρ univ).toReal * cutoff (t • ξ)) ?_ ?_ ?_ ?_
  · intro p
    have h1 : Continuous fun ξ : E 2 ↦ cutoff (t • ξ) *
        (charFun (ρ.map (PA p.1)) ξ * Complex.exp (-((inner ℝ p.2 ξ : ℝ) : ℂ) * Complex.I)).re :=
      (cutoff_continuous_2.comp (continuous_const_smul t)).mul
        (Complex.continuous_re.comp ((continuous_charFun (μ := ρ.map (PA p.1))).mul
          (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
            (Continuous.inner continuous_const continuous_id)).neg).mul continuous_const))))
    exact h1.aestronglyMeasurable
  · intro p; refine ae_of_all _ fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg_2 _)]
    haveI : IsFiniteMeasure (ρ.map (PA p.1)) := Measure.isFiniteMeasure_map _ _
    have hre : |(charFun (ρ.map (PA p.1)) ξ * Complex.exp (-((inner ℝ p.2 ξ : ℝ) : ℂ) * Complex.I)).re| ≤
        (ρ univ).toReal := by
      have hPA_m : Measurable (PA p.1) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
      have hαu : ((ρ.map (PA p.1)) univ).toReal = (ρ univ).toReal := by
        rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
      rw [← hαu]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, show -((inner ℝ p.2 ξ : ℝ) : ℂ) * Complex.I = ((-(inner ℝ p.2 ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact norm_charFun_le_toReal' _ _
    nlinarith [cutoff_nonneg_2 (t • ξ)]
  · exact (cutoff_integrable_2 ht).const_mul _
  · refine ae_of_all _ fun ξ ↦ ?_
    refine continuous_const.mul (Complex.continuous_re.comp ?_)
    have hcf_cont : Continuous fun p : Mat 4 2 × E 2 ↦ charFun (ρ.map (PA p.1)) ξ := by
      have hEq : (fun p : Mat 4 2 × E 2 ↦ charFun (ρ.map (PA p.1)) ξ) =
          fun p ↦ ∫ x : Z 4 2, Complex.exp (((inner ℝ (PA p.1 x) ξ : ℝ) : ℂ) * Complex.I) ∂ρ := by
        ext p
        have hPA_m : Measurable (PA p.1) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
        rw [charFun_apply (μ := ρ.map (PA p.1)) (t := ξ), integral_map hPA_m.aemeasurable]
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (Continuous.inner continuous_id continuous_const)).mul continuous_const)).aestronglyMeasurable
      rw [hEq]
      refine continuous_of_dominated (bound := fun _ : Z 4 2 ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · intro p
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (Continuous.inner (continuous_PA_fixed p.1) continuous_const)).mul continuous_const)).aestronglyMeasurable
      · intro p; exact ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I]
      · refine ae_of_all _ fun x ↦ Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (Continuous.inner ?_ continuous_const)).mul continuous_const)
        have hPA_cont : Continuous fun A : Mat 4 2 ↦ PA A x := by
          unfold PA; refine continuous_const.sub ?_
          change Continuous fun A : Mat 4 2 ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ l : Fin 4, A i l * x.1 l)
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_finset_sum_r _ _ fun l _ ↦ ?_)
          exact (continuous_id.matrix_elem i l).mul continuous_const
        exact hPA_cont.comp continuous_fst
    exact hcf_cont.mul (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      (Continuous.inner continuous_snd continuous_const)).neg).mul continuous_const))
  where
    continuous_PA_fixed (A : Mat 4 2) : Continuous (PA A) := by
      unfold PA; refine continuous_snd.sub ?_
      change Continuous fun x : Z 4 2 ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ l : Fin 4, A i l * x.1 l)
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_finset_sum_r _ _ fun l _ ↦ ?_)
      exact continuous_const.mul ((PiLp.continuous_apply 2 _ l).comp continuous_fst)

lemma continuous_annularField_joint (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] {t : ℝ} (ht : 0 < t) :
    Continuous fun p : Mat 4 2 × E 2 ↦ annularField t ρ p.1 p.2 := by
  have hEq : (fun p : Mat 4 2 × E 2 ↦ annularField t ρ p.1 p.2) =
      fun p ↦ lowPass t (ρ.map (PA p.1)) p.2 - lowPass (2 * t) (ρ.map (PA p.1)) p.2 := by
    ext ⟨A, y⟩
    unfold annularField lowPass psiDyadic
    let α := ρ.map (PA A)
    haveI : IsFiniteMeasure α := Measure.isFiniteMeasure_map _ _
    have hint : ∀ r > (0 : ℝ), Integrable (fun ξ : E 2 ↦ cutoff (r • ξ) *
        (charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re) volume := fun r hr ↦ by
      refine ((cutoff_integrable_2 hr).const_mul (α univ).toReal).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact ((cutoff_continuous_2.comp (continuous_const_smul r)).mul
          (Complex.continuous_re.comp ((continuous_charFun (μ := α)).mul
            (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
              (Continuous.inner continuous_const continuous_id)).neg).mul continuous_const))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg_2 _)]
        have hre : |(charFun α ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re| ≤ (α univ).toReal := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, show -((inner ℝ y ξ : ℝ) : ℂ) * Complex.I = ((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact norm_charFun_le_toReal' α ξ
        nlinarith [cutoff_nonneg_2 (r • ξ)]
    rw [← mul_sub, ← integral_sub (hint t ht) (hint (2 * t) (by positivity))]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [α]; rw [sub_mul, smul_smul]
  rw [hEq]
  exact (continuous_lowPass_joint ρ ht).sub (continuous_lowPass_joint ρ (by positivity))

/-- **Singleton vanishing & tail bound (`singleton_lowPass_tail_bound`):**
Given `AnnularDecayAt s ω` (`3 < s < 4`, `ω > 0`) and `fam : SingletonFamily 4 s K`, there exists
`C_tail > 0` such that on EVERY measurable subset `S ⊆ Mat 4 2 × Z 4 2` and EVERY `N₀ ≥ 1`:
`|∫ A in box 4 2 fam.b, ∫ y, lowPass (2⁻¹^{N₀}) (μ'.map (PA A)) y ∂(ν'_A A)| ≤ C_tail * (2⁻¹^{N₀})^ω`. -/
theorem singleton_lowPass_tail_bound {s ω : ℝ} (hs3 : 3 < s) (hs4 : s < 4) (hω : 0 < ω)
    (hDec : AnnularDecayAt s ω)
    {K : Set (Z 4 2)} (fam : SingletonFamily 4 s K) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ (S : Set (Mat 4 2 × Z 4 2)), MeasurableSet S →
        ∀ N₀ : ℕ, 1 ≤ N₀ →
          let μ' : Measure (Z 4 2) := ((@jointLaw 4 2 fam.σ fam.hSFin).restrict S).map Prod.snd
          let ν'_A : Mat 4 2 → Measure (E 2) := fun A ↦ ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)
          |∫ A in box 4 2 fam.b, ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ N₀) (μ'.map (PA A)) y ∂(ν'_A A) ∂volume| ≤
            C_tail * ((2 : ℝ)⁻¹ ^ N₀) ^ ω := by
  let _ : IsSFiniteKernel fam.σ := fam.hSFin
  haveI := isFiniteMeasure_spatialAvg fam
  haveI := isFiniteMeasure_jointLaw fam
  obtain ⟨RK_raw, hRK_raw⟩ := fam.hK.isBounded.subset_closedBall (0 : Z 4 2)
  set R_K : ℝ := max RK_raw 1
  have hRK1 : 1 ≤ R_K := le_max_right _ _
  have hK_sub : K ⊆ Metric.closedBall (0 : Z 4 2) R_K :=
    hRK_raw.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  set Vbox : ℝ := (2 * fam.b) ^ (4 * 2)
  have hVbox : 0 < Vbox := pow_pos (mul_pos two_pos fam.hb) _
  set M_src : ℝ := (spatialAvg fam.σ univ).toReal + 1
  have hMsrc : 0 < M_src := by positivity
  set C_ball : ℝ := Vbox * fam.Cfrost
  have hCball : 0 < C_ball := mul_pos hVbox fam.hCfrost
  have hbox_meas : MeasurableSet (box 4 2 fam.b) := by
    have hEq : box 4 2 fam.b = ⋂ (i : Fin 2) (l : Fin 4), {A : Mat 4 2 | |A i l| ≤ fam.b} := by ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      (isClosed_le (continuous_abs.comp ((continuous_apply l).comp (continuous_apply i))) continuous_const).measurableSet
  have havg_ball : HasBallBound (spatialAvg fam.σ) s C_ball := by
    intro x r hr0 hr1
    unfold spatialAvg
    rw [Measure.bind_apply Metric.isClosed_closedBall.measurableSet fam.σ.measurable.aemeasurable]
    have hle : ∀ A : Mat 4 2, fam.σ A (Metric.closedBall x r) ≤
        (box 4 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal (fam.Cfrost * r ^ s)) A := fun A ↦ by
      by_cases hA : A ∈ box 4 2 fam.b
      · rw [indicator_of_mem hA]; exact fam.hfrost A x r hr0 hr1
      · rw [indicator_of_notMem hA, fam.hzero A hA]; simp
    calc ∫⁻ A, fam.σ A (Metric.closedBall x r) ∂volume
        ≤ ∫⁻ A, (box 4 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal (fam.Cfrost * r ^ s)) A ∂volume := lintegral_mono hle
      _ = ENNReal.ofReal (fam.Cfrost * r ^ s) * volume (box 4 2 fam.b) := by
          rw [lintegral_indicator hbox_meas, setLIntegral_const]
      _ = ENNReal.ofReal (C_ball * r ^ s) := by
          rw [volume_box_match 4 2 fam.hb.le, ← ENNReal.ofReal_mul (mul_nonneg fam.hCfrost.le (by positivity))]
          congr 1; dsimp [C_ball, Vbox]; ring
  obtain ⟨C_dec, hCdec, hDecay⟩ := hDec hRK1 fam.hb hMsrc hCball fam.hCmass
  have hq_ω : (2 : ℝ) ^ (-ω) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set G_ω : ℝ := 1 / (1 - (2 : ℝ) ^ (-ω))
  have hG_ω : 0 < G_ω := div_pos zero_lt_one (sub_pos.mpr hq_ω)
  set C_tail : ℝ := C_dec * G_ω
  refine ⟨C_tail, mul_pos hCdec hG_ω, fun S hS N₀ hN₀ ↦ ?_⟩
  set μ' : Measure (Z 4 2) := ((@jointLaw 4 2 fam.σ fam.hSFin).restrict S).map Prod.snd
  haveI : IsFiniteMeasure μ' := ⟨by
    dsimp [μ']
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  let ν'_A : Mat 4 2 → Measure (E 2) := fun A ↦ ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)
  have hμ'_le_avg : μ' ≤ spatialAvg fam.σ := by
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    dsimp [μ']; rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (hE.preimage measurable_snd)]
    calc (@jointLaw 4 2 fam.σ fam.hSFin) (Prod.snd ⁻¹' E ∩ S)
        ≤ (@jointLaw 4 2 fam.σ fam.hSFin) (univ ×ˢ E) := measure_mono fun p hp ↦ ⟨mem_univ _, hp.1⟩
      _ = spatialAvg fam.σ E := by
          unfold jointLaw spatialAvg
          rw [Measure.compProd_apply (MeasurableSet.univ.prod hE),
            Measure.bind_apply hE fam.σ.measurable.aemeasurable]
          refine lintegral_congr fun A ↦ by congr 1; ext x; simp
  have hμ'_suppK : μ' Kᶜ = 0 := by
    refine le_antisymm ((hμ'_le_avg Kᶜ).trans ?_) zero_le
    unfold spatialAvg
    rw [Measure.bind_apply fam.hK.isClosed.measurableSet.compl fam.σ.measurable.aemeasurable]
    exact le_of_eq ((lintegral_eq_zero_iff (Kernel.measurable_coe fam.σ fam.hK.isClosed.measurableSet.compl)).mpr
      (ae_of_all _ fun A ↦ fam.hsupp A))
  have hμ'_suppR : μ' (Metric.closedBall (0 : Z 4 2) R_K)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hK_sub) hμ'_suppK
  -- Helper: any finite disjoint restriction of `μ'` and `S` obeys `hDecay`:
  have hdec_apply : ∀ {ι : Type} [Fintype ι] (ρi : ι → Measure (Z 4 2)) (Ei : ι → Set (Mat 4 2 × Z 4 2))
      (hEi : ∀ i, MeasurableSet (Ei i)),
      (∀ i, ρi i ≤ μ') → Measure.sum ρi ≤ μ' →
      (∀ A, ∑ i, fam.σ A (Prod.mk A ⁻¹' Ei i) ≤ ENNReal.ofReal fam.Cmass) →
      ∀ j : ℕ, 1 ≤ j →
        ∑ i, ∫⁻ A in box 4 2 fam.b, ∫⁻ y : E 2,
            ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ j) (ρi i) A y| ∂(restrictPushKernel fam (hEi i) A) ∂volume ≤
          ENNReal.ofReal (C_dec * ((2 : ℝ)⁻¹ ^ j) ^ ω) := by
    intro ι _ ρi Ei hEi hρ_le hsum_le hν_sum j hj
    haveI : ∀ i, IsFiniteMeasure (ρi i) := fun i ↦ ⟨(hρ_le i univ).trans_lt (measure_lt_top μ' univ)⟩
    refine hDecay ρi (fun i ↦ restrictPushKernel fam (hEi i))
      (fun i ↦ le_antisymm ((hρ_le i _).trans (le_of_eq hμ'_suppR)) zero_le) ?_ ?_ ?_ ?_ j hj
    · calc (Measure.sum ρi) univ ≤ spatialAvg fam.σ univ := (hsum_le univ).trans (hμ'_le_avg univ)
        _ ≤ ENNReal.ofReal M_src := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top (spatialAvg fam.σ) univ)]
            exact ENNReal.ofReal_le_ofReal (by dsimp [M_src]; linarith)
    · intro x r hr0 hr1
      exact ((hsum_le _).trans (hμ'_le_avg _)).trans (havg_ball x r hr0 hr1)
    · intro A hA i
      change ((fam.σ A).restrict (Prod.mk A ⁻¹' Ei i)).map (PA A) = 0
      rw [fam.hzero A hA, Measure.restrict_zero, Measure.map_zero]
    · intro A
      have hEq : ∀ i, restrictPushKernel fam (hEi i) A univ = fam.σ A (Prod.mk A ⁻¹' Ei i) := fun i ↦ by
        change ((fam.σ A).restrict (Prod.mk A ⁻¹' Ei i)).map (PA A) univ = _
        have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      simp_rw [hEq]; exact hν_sum A
  -- Define `I N := ∫ A in box, ∫ y, lowPass (2⁻¹^N) (μ'.map (PA A)) y ∂(ν'_A A)`.
  let I : ℕ → ℝ := fun N ↦
    ∫ A in box 4 2 fam.b, ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ N) (μ'.map (PA A)) y ∂(ν'_A A) ∂volume
  -- Step A: For every `N ≥ N₀`, `|I N - I N₀| ≤ C_tail * (2⁻¹^{N₀})^ω`.
  have hdiff_N : ∀ N : ℕ, N₀ ≤ N → |I N - I N₀| ≤ C_tail * ((2 : ℝ)⁻¹ ^ N₀) ^ ω := by
    intro N hN
    have hint_lp : ∀ m : ℕ, IntegrableOn (fun A : Mat 4 2 ↦
        ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ m) (μ'.map (PA A)) y ∂(ν'_A A)) (box 4 2 fam.b) volume := fun m ↦ by
      have hbd : ∀ A : Mat 4 2, ‖∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ m) (μ'.map (PA A)) y ∂(ν'_A A)‖ ≤
          (2 * Real.pi) ^ (-(2 : ℝ)) * (16 / ((2 : ℝ)⁻¹ ^ m) ^ 2) * (μ' univ).toReal * fam.Cmass := fun A ↦ by
        haveI : IsFiniteMeasure (ν'_A A) :=
          @IsFiniteKernel.isFiniteMeasure _ _ _ _ _ (isFiniteKernel_restrictPushKernel fam hS) A
        refine (norm_integral_le_integral_norm _).trans ?_
        have h1 : ∫ y : E 2, ‖lowPass ((2 : ℝ)⁻¹ ^ m) (μ'.map (PA A)) y‖ ∂(ν'_A A) ≤
            ∫ _y : E 2, (2 * Real.pi) ^ (-(2 : ℝ)) * (16 / ((2 : ℝ)⁻¹ ^ m) ^ 2) * (μ' univ).toReal ∂(ν'_A A) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const ((2 * Real.pi) ^ (-(2 : ℝ)) * (16 / ((2 : ℝ)⁻¹ ^ m) ^ 2) * (μ' univ).toReal))
            (ae_of_all _ fun y ↦ by
              dsimp only; rw [Real.norm_eq_abs]; exact abs_lowPass_le μ' A y (t := (2 : ℝ)⁻¹ ^ m) (by positivity))
        refine h1.trans ?_
        rw [integral_const, smul_eq_mul, Measure.real_def]
        have hν_le : (ν'_A A univ).toReal ≤ fam.Cmass := by
          have h1 : ν'_A A univ ≤ ENNReal.ofReal fam.Cmass := by
            have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
            change ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A) univ ≤ _
            rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
            exact (measure_mono (subset_univ _)).trans (fam.hmass A)
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          rwa [ENNReal.toReal_ofReal fam.hCmass.le] at h2
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hν_le (by positivity)
      refine (integrableOn_const (by rw [volume_box_match 4 2 fam.hb.le]; exact ENNReal.ofReal_lt_top.ne)).mono'
        ?_ (ae_of_all _ hbd)
      have hmeas_lp : Measurable fun A : Mat 4 2 ↦
          ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ m) (μ'.map (PA A)) y ∂(restrictPushKernel fam hS A) :=
        StronglyMeasurable.measurable (StronglyMeasurable.integral_kernel_prod_right
          (continuous_lowPass_joint μ' (by positivity)).stronglyMeasurable)
      exact hmeas_lp.aestronglyMeasurable
    have hI_sub : I N - I N₀ = ∫ A in box 4 2 fam.b,
        ∑ j ∈ Finset.Ico N₀ N, ∫ y : E 2, annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y ∂(ν'_A A) ∂volume := by
      dsimp [I]
      rw [← integral_sub (hint_lp N) (hint_lp N₀)]
      refine setIntegral_congr_fun hbox_meas fun A _ ↦ ?_
      haveI : IsFiniteMeasure (ν'_A A) :=
        @IsFiniteKernel.isFiniteMeasure _ _ _ _ _ (isFiniteKernel_restrictPushKernel fam hS) A
      have hint_y : ∀ m : ℕ, Integrable (fun y : E 2 ↦ lowPass ((2 : ℝ)⁻¹ ^ m) (μ'.map (PA A)) y) (ν'_A A) := fun m ↦
        (integrable_const _).mono' ((continuous_lowPass_joint μ' (by positivity)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_lowPass_le μ' A y (by positivity))
      have hint_ann : ∀ j : ℕ, Integrable (fun y : E 2 ↦ annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y) (ν'_A A) := fun j ↦ by
        have hEq : (fun y : E 2 ↦ annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y) =
            fun y ↦ lowPass ((2 : ℝ)⁻¹ ^ (j + 1)) (μ'.map (PA A)) y - lowPass ((2 : ℝ)⁻¹ ^ j) (μ'.map (PA A)) y := by
          ext y; have := lowPass_sub_eq_sum_annularField μ' A y (Nat.le_succ j)
          simpa using this.symm
        rw [hEq]; exact (hint_y (j + 1)).sub (hint_y j)
      rw [← integral_sub (hint_y N) (hint_y N₀), ← integral_finset_sum_r _ (fun j _ ↦ hint_ann j)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ lowPass_sub_eq_sum_annularField μ' A y hN)
    rw [hI_sub]
    have hnorm_le : |∫ A in box 4 2 fam.b,
        ∑ j ∈ Finset.Ico N₀ N, ∫ y : E 2, annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y ∂(ν'_A A) ∂volume| ≤
        (∫⁻ A in box 4 2 fam.b, ∑ j ∈ Finset.Ico N₀ N,
          ∫⁻ y : E 2, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y| ∂(ν'_A A) ∂volume).toReal := by
      have h1 : ∀ A : Mat 4 2,
          ‖∑ j ∈ Finset.Ico N₀ N, ∫ y : E 2, annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y ∂(ν'_A A)‖ₑ ≤
          ∑ j ∈ Finset.Ico N₀ N, ∫⁻ y : E 2, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y| ∂(ν'_A A) := by
        intro A
        refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
        rw [Real.eNorm_eq_ofReal_abs]
      have h2 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (box 4 2 fam.b))
        (f := fun A ↦ ∑ j ∈ Finset.Ico N₀ N, ∫ y : E 2, annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y ∂(ν'_A A))
      have h3 := h2.trans (lintegral_mono h1)
      have hfin : (∫⁻ A in box 4 2 fam.b, ∑ j ∈ Finset.Ico N₀ N,
          ∫⁻ y : E 2, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y| ∂(ν'_A A) ∂volume) < ⊤ := by
        change (∫⁻ A in box 4 2 fam.b, ∑ j ∈ Finset.Ico N₀ N,
          ∫⁻ y : E 2, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y| ∂(restrictPushKernel fam hS A) ∂volume) < ⊤
        rw [lintegral_finset_sum_r _ fun j _ ↦ Measurable.lintegral_kernel_prod_right
            (κ := restrictPushKernel fam hS)
            (f := fun A y ↦ ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y|)
            (ENNReal.measurable_ofReal.comp ((continuous_annularField_joint μ' (t := (2 : ℝ)⁻¹ ^ (j + 1)) (by positivity)).abs.measurable))]
        refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
        have hd := hdec_apply (ι := Unit) (fun _ ↦ μ') (fun _ ↦ S) (fun _ ↦ hS)
          (fun _ ↦ le_rfl) (by simp) (fun A ↦ by
            simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
            exact (measure_mono (subset_univ _)).trans (fam.hmass A)) (j + 1) (Nat.succ_pos j)
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hd
        exact hd.trans_lt ENNReal.ofReal_lt_top
      have hto := ENNReal.toReal_mono hfin.ne h3
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hto
    refine hnorm_le.trans ?_
    have hsum_en : ∫⁻ A in box 4 2 fam.b, ∑ j ∈ Finset.Ico N₀ N,
        ∫⁻ y : E 2, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y| ∂(ν'_A A) ∂volume ≤
        ENNReal.ofReal (C_tail * ((2 : ℝ)⁻¹ ^ N₀) ^ ω) := by
      change ∫⁻ A in box 4 2 fam.b, ∑ j ∈ Finset.Ico N₀ N,
        ∫⁻ y : E 2, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y| ∂(restrictPushKernel fam hS A) ∂volume ≤ _
      rw [lintegral_finset_sum_r _ fun j _ ↦ Measurable.lintegral_kernel_prod_right (κ := restrictPushKernel fam hS)
        (f := fun A y ↦ ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y|)
        (ENNReal.measurable_ofReal.comp ((continuous_annularField_joint μ' (t := (2 : ℝ)⁻¹ ^ (j + 1)) (by positivity)).abs.measurable))]
      have hterm : ∀ j ∈ Finset.Ico N₀ N,
          ∫⁻ A in box 4 2 fam.b, ∫⁻ y : E 2, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) μ' A y| ∂(ν'_A A) ∂volume ≤
          ENNReal.ofReal (C_dec * ((2 : ℝ)⁻¹ ^ N₀) ^ ω * ((2 : ℝ) ^ (-ω)) ^ (j - N₀)) := by
        intro j hj
        have hj_ge : N₀ ≤ j := (Finset.mem_Ico.mp hj).1
        have hd := hdec_apply (ι := Unit) (fun _ ↦ μ') (fun _ ↦ S) (fun _ ↦ hS)
          (fun _ ↦ le_rfl) (by simp) (fun A ↦ by
            simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
            exact (measure_mono (subset_univ _)).trans (fam.hmass A)) (j + 1) (Nat.succ_pos j)
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hd
        refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
        have hpow : ((2 : ℝ)⁻¹ ^ (j + 1)) ^ ω ≤ ((2 : ℝ)⁻¹ ^ N₀) ^ ω * ((2 : ℝ) ^ (-ω)) ^ (j - N₀) := by
          have h1 : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ j := pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ j)
          refine (Real.rpow_le_rpow (by positivity) h1 hω.le).trans (le_of_eq ?_)
          conv_lhs => rw [show j = N₀ + (j - N₀) by omega, pow_add, Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) (j - N₀), ← Real.rpow_mul (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-ω)) (j - N₀), ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have hmul := mul_le_mul_of_nonneg_left hpow hCdec.le
        linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity), ← Finset.mul_sum]
      apply ENNReal.ofReal_le_ofReal
      have hgeom : ∑ j ∈ Finset.Ico N₀ N, ((2 : ℝ) ^ (-ω)) ^ (j - N₀) ≤ G_ω := by
        have hshift : ∑ j ∈ Finset.Ico N₀ N, ((2 : ℝ) ^ (-ω)) ^ (j - N₀) =
            ∑ d ∈ Finset.range (N - N₀), ((2 : ℝ) ^ (-ω)) ^ d := by
          refine Finset.sum_nbij (fun j ↦ j - N₀) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
          · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
          · simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂; dsimp only at h; omega
          · simp only [Finset.mem_coe, Finset.mem_range] at hd
            exact ⟨N₀ + d, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        rw [hshift]
        have hg := (summable_geometric_of_lt_one (by positivity) hq_ω).sum_le_tsum
          (Finset.range (N - N₀)) (fun d _ ↦ pow_nonneg (by positivity) d)
        rwa [tsum_geometric_of_lt_one (by positivity) hq_ω, ← one_div] at hg
      calc C_dec * ((2 : ℝ)⁻¹ ^ N₀) ^ ω * ∑ j ∈ Finset.Ico N₀ N, ((2 : ℝ) ^ (-ω)) ^ (j - N₀)
          ≤ C_dec * ((2 : ℝ)⁻¹ ^ N₀) ^ ω * G_ω := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = C_tail * ((2 : ℝ)⁻¹ ^ N₀) ^ ω := by dsimp [C_tail]; ring
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_en
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  -- Step B: Prove `Tendsto I atTop (𝓝 0)` via neighbor/non-neighbor cube split at side `2⁻ᵐ`:
  have hI_zero : Tendsto I atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    -- Constants for neighbor bound across `3^6 = 729` shifts:
    set C_nb1 : ℝ := (729 : ℝ) * ((2 * Real.pi) ^ (-(2 : ℝ)) * 16 * C_ball * (μ' univ).toReal * (6 : ℝ) ^ s)
    set C_nb2 : ℝ := (729 : ℝ) * C_tail
    have ht1 : Tendsto (fun m : ℕ ↦ C_nb1 * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (s - 2)) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith))
      have hEq : (fun m : ℕ ↦ C_nb1 * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2)) =
          fun m ↦ C_nb1 * ((2 : ℝ)⁻¹ ^ (s - 2)) ^ m := by
        ext m; congr 1
        rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) m, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ (s - 2)) m, ← Real.rpow_mul (by positivity), mul_comm]
      rw [hEq]; simpa using h0.const_mul C_nb1
    have ht2 : Tendsto (fun m : ℕ ↦ C_nb2 * ((2 : ℝ)⁻¹ ^ m) ^ ω) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ ω) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one (by positivity) (by norm_num) hω)
      have hEq : (fun m : ℕ ↦ C_nb2 * ((2 : ℝ)⁻¹ ^ m) ^ ω) =
          fun m ↦ C_nb2 * ((2 : ℝ)⁻¹ ^ ω) ^ m := by
        ext m; congr 1
        rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) m, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ ω) m, ← Real.rpow_mul (by positivity), mul_comm]
      rw [hEq]; simpa using h0.const_mul C_nb2
    obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp ht1) (η / 4) (by positivity)
    obtain ⟨m₂, hm₂⟩ := (Metric.tendsto_atTop.mp ht2) (η / 4) (by positivity)
    set m : ℕ := max (max m₁ m₂) 3
    have hm3 : 3 ≤ m := le_max_right _ _
    have hm_nb1 : C_nb1 * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2) < η / 4 := by
      have h := hm₁ m ((le_max_left m₁ m₂).trans (le_max_left _ _))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hm_nb2 : C_nb2 * ((2 : ℝ)⁻¹ ^ m) ^ ω < η / 4 := by
      have h := hm₂ m ((le_max_right m₁ m₂).trans (le_max_left _ _))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    -- Finite grid of level-`m` cubes covering `K`:
    set Mq : ℤ := ⌈(2 : ℝ) ^ m * R_K⌉ + 1
    let box1 : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-Mq) Mq
    let box2 : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-Mq) Mq
    let Cubes : Finset ((Fin 4 → ℤ) × (Fin 2 → ℤ)) := box1 ×ˢ box2
    have hK_cov : ∀ x ∈ K, cell m x ∈ Cubes := by
      intro x hx
      have hxR := hK_sub hx
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hxR
      have hfl : ∀ u : ℝ, |u| ≤ R_K → -Mq ≤ ⌊(2 : ℝ) ^ m * u⌋ ∧ ⌊(2 : ℝ) ^ m * u⌋ ≤ Mq := by
        intro u hu
        have hsc : |(2 : ℝ) ^ m * u| ≤ (2 : ℝ) ^ m * R_K := by
          rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left hu (by positivity)
        rw [abs_le] at hsc
        have hf1 := Int.floor_le ((2 : ℝ) ^ m * u)
        have hf2 := Int.lt_floor_add_one ((2 : ℝ) ^ m * u)
        have hceil := Int.le_ceil ((2 : ℝ) ^ m * R_K)
        have hMq : (Mq : ℝ) = (⌈(2 : ℝ) ^ m * R_K⌉ : ℝ) + 1 := by dsimp [Mq]; push_cast; rfl
        constructor
        · have h1 : ((-Mq - 1 : ℤ) : ℝ) < (⌊(2 : ℝ) ^ m * u⌋ : ℝ) := by push_cast; linarith
          have : -Mq - 1 < ⌊(2 : ℝ) ^ m * u⌋ := by exact_mod_cast h1
          omega
        · have h1 : (⌊(2 : ℝ) ^ m * u⌋ : ℝ) < ((Mq + 1 : ℤ) : ℝ) := by push_cast; linarith
          have : ⌊(2 : ℝ) ^ m * u⌋ < Mq + 1 := by exact_mod_cast h1
          omega
      rw [Finset.mem_product]
      constructor
      · rw [Fintype.mem_piFinset]; intro a; rw [Finset.mem_Icc]
        exact hfl (x.1 a) ((PiLp.norm_apply_le x.1 a).trans hxR.1)
      · rw [Fintype.mem_piFinset]; intro b; rw [Finset.mem_Icc]
        exact hfl (x.2 b) ((PiLp.norm_apply_le x.2 b).trans hxR.2)
    -- Define piece measures `ρq q := μ'.restrict (cube m q)` and test sets `Sq q := S ∩ (univ ×ˢ cube m q)`.
    let ρq : ((Fin 4 → ℤ) × (Fin 2 → ℤ)) → Measure (Z 4 2) := fun q ↦ μ'.restrict (cube m q)
    let Sq : ((Fin 4 → ℤ) × (Fin 2 → ℤ)) → Set (Mat 4 2 × Z 4 2) := fun q ↦ S ∩ (univ ×ˢ cube m q)
    have hSq_m : ∀ q, MeasurableSet (Sq q) := fun q ↦
      hS.inter (MeasurableSet.univ.prod (measurableSet_cube_match m q))
    let νq : ((Fin 4 → ℤ) × (Fin 2 → ℤ)) → Mat 4 2 → Measure (E 2) := fun q A ↦
      restrictPushKernel fam (hSq_m q) A
    have hρq_fin : ∀ q, IsFiniteMeasure (ρq q) := fun q ↦
      ⟨(Measure.restrict_le_self univ).trans_lt (measure_lt_top μ' univ)⟩
    -- Exact decomposition `I N = ∑ q₁ ∈ Cubes, ∑ q₂ ∈ Cubes, Ipair q₁ q₂ N`:
    let Ipair : ((Fin 4 → ℤ) × (Fin 2 → ℤ)) → ((Fin 4 → ℤ) × (Fin 2 → ℤ)) → ℕ → ℝ := fun q₁ q₂ N ↦
      ∫ A in box 4 2 fam.b, ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA A)) y ∂(νq q₂ A) ∂volume
    have hμ'_eq_sum : μ' = Measure.sum (fun q : Cubes ↦ ρq q.1) := by
      refine Measure.ext fun E hE ↦ ?_
      rw [Measure.sum_apply _ hE]
      have hcov : μ' (E \ ⋃ q ∈ Cubes, cube m q) = 0 :=
        measure_mono_null (t := Kᶜ) (fun x hx ↦ show x ∉ K from fun hxK ↦ hx.2 (mem_biUnion (hK_cov x hxK) rfl)) hμ'_suppK
      have hdisj : Pairwise (Function.onFun Disjoint fun q : Cubes ↦ E ∩ cube m q.1) := by
        intro q₁ q₂ hne; rw [Function.onFun, Set.disjoint_left]
        intro x hx1 hx2; apply hne; exact Subtype.ext (hx1.2.symm.trans hx2.2)
      have hU_eq : E ∩ (⋃ q ∈ Cubes, cube m q) = ⋃ q : Cubes, (E ∩ cube m q.1) := by
        ext x; simp [mem_iUnion]
      have h1 : μ' E = μ' (E ∩ ⋃ q ∈ Cubes, cube m q) := by
        have hpart : E = (E ∩ ⋃ q ∈ Cubes, cube m q) ∪ (E \ ⋃ q ∈ Cubes, cube m q) := (inter_union_diff _ _).symm
        conv_lhs => rw [hpart]
        rw [measure_union (Set.disjoint_of_subset_left inter_subset_right disjoint_sdiff_self_right)
          (hE.diff (Finset.measurableSet_biUnion Cubes fun q _ ↦ measurableSet_cube_match m q)),
          hcov, add_zero]
      rw [h1, hU_eq, measure_iUnion hdisj fun q ↦ hE.inter (measurableSet_cube_match m q.1)]
      refine tsum_congr fun q ↦ ?_
      dsimp [ρq]; rw [Measure.restrict_apply hE]
    have hν'_eq_sum : ∀ A : Mat 4 2, ν'_A A = Measure.sum (fun q : Cubes ↦ νq q.1 A) := by
      intro A
      have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
      refine Measure.ext fun U hU ↦ ?_
      rw [Measure.sum_apply _ hU]
      dsimp [ν'_A, νq, restrictPushKernel]
      rw [Measure.map_apply hPA_m hU, Measure.restrict_apply (hPA_m hU)]
      have hE : MeasurableSet (PA A ⁻¹' U ∩ Prod.mk A ⁻¹' S) :=
        (hPA_m hU).inter (hS.preimage (measurable_const.prodMk measurable_id))
      have hcov : fam.σ A ((PA A ⁻¹' U ∩ Prod.mk A ⁻¹' S) \ ⋃ q ∈ Cubes, cube m q) = 0 :=
        measure_mono_null (t := Kᶜ) (fun x hx ↦ show x ∉ K from fun hxK ↦ hx.2 (mem_biUnion (hK_cov x hxK) rfl)) (fam.hsupp A)
      have hdisj : Pairwise (Function.onFun Disjoint fun q : Cubes ↦ (PA A ⁻¹' U ∩ Prod.mk A ⁻¹' S) ∩ cube m q.1) := by
        intro q₁ q₂ hne; rw [Function.onFun, Set.disjoint_left]
        intro x hx1 hx2; apply hne; exact Subtype.ext (hx1.2.symm.trans hx2.2)
      have hU_eq : (PA A ⁻¹' U ∩ Prod.mk A ⁻¹' S) ∩ (⋃ q ∈ Cubes, cube m q) =
          ⋃ q : Cubes, ((PA A ⁻¹' U ∩ Prod.mk A ⁻¹' S) ∩ cube m q.1) := by ext x; simp [mem_iUnion]
      have h1 : fam.σ A (PA A ⁻¹' U ∩ Prod.mk A ⁻¹' S) =
          fam.σ A ((PA A ⁻¹' U ∩ Prod.mk A ⁻¹' S) ∩ ⋃ q ∈ Cubes, cube m q) := by
        have hpart : PA A ⁻¹' U ∩ Prod.mk A ⁻¹' S =
            (PA A ⁻¹' U ∩ Prod.mk A ⁻¹' S ∩ ⋃ q ∈ Cubes, cube m q) ∪
            ((PA A ⁻¹' U ∩ Prod.mk A ⁻¹' S) \ ⋃ q ∈ Cubes, cube m q) := (inter_union_diff _ _).symm
        conv_lhs => rw [hpart]
        rw [measure_union (Set.disjoint_of_subset_left inter_subset_right disjoint_sdiff_self_right)
          (hE.diff (Finset.measurableSet_biUnion Cubes fun q _ ↦ measurableSet_cube_match m q)),
          hcov, add_zero]
      rw [h1, hU_eq, measure_iUnion hdisj fun q ↦ hE.inter (measurableSet_cube_match m q.1)]
      refine tsum_congr fun q ↦ ?_
      rw [Measure.map_apply hPA_m hU, Measure.restrict_apply (hPA_m hU)]
      congr 1; ext x; simp [Sq, and_assoc]
    have hI_split : ∀ N : ℕ, I N = ∑ q₁ ∈ Cubes, ∑ q₂ ∈ Cubes, Ipair q₁ q₂ N := by
      intro N
      have hlp_add : ∀ A y, lowPass ((2 : ℝ)⁻¹ ^ N) (μ'.map (PA A)) y =
          ∑ q₁ ∈ Cubes, lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA A)) y := by
        intro A y
        have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
        have hcf_sum : ∀ ξ : E 2, charFun (μ'.map (PA A)) ξ = ∑ q₁ ∈ Cubes, charFun ((ρq q₁).map (PA A)) ξ := by
          intro ξ
          rw [hμ'_eq_sum, Measure.map_sum hPA_m.aemeasurable, Measure.sum_fintype]
          rw [charFun_apply, integral_finset_sum_measure_r Finset.univ (fun q : Cubes ↦ (ρq q.1).map (PA A)) (fun q _ ↦ by
            haveI : IsFiniteMeasure ((ρq q.1).map (PA A)) := Measure.isFiniteMeasure_map _ _
            exact (integrable_const (1 : ℝ)).mono' (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (Continuous.inner continuous_id continuous_const)).mul continuous_const)).aestronglyMeasurable
              (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I]))]
          rw [Finset.sum_coe_sort Cubes (fun q₁ ↦ ∫ x : E 2, Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I) ∂((ρq q₁).map (PA A)))]
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          rw [charFun_apply]
        unfold lowPass
        rw [← Finset.mul_sum]
        congr 1
        have hint_q : ∀ q₁ ∈ Cubes, Integrable (fun ξ : E 2 ↦ cutoff (((2 : ℝ)⁻¹ ^ N) • ξ) *
            (charFun ((ρq q₁).map (PA A)) ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re) volume := fun q₁ _ ↦ by
          haveI := hρq_fin q₁
          haveI : IsFiniteMeasure ((ρq q₁).map (PA A)) := Measure.isFiniteMeasure_map _ _
          refine ((cutoff_integrable_2 (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N)).const_mul (((ρq q₁).map (PA A)) univ).toReal).mono'
            ?_ (ae_of_all _ fun ξ ↦ ?_)
          · exact ((cutoff_continuous_2.comp (continuous_const_smul _)).mul
              (Complex.continuous_re.comp ((continuous_charFun (μ := (ρq q₁).map (PA A))).mul
                (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
                  (Continuous.inner continuous_const continuous_id)).neg).mul continuous_const))))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg_2 _)]
            have hre : |(charFun ((ρq q₁).map (PA A)) ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re| ≤
                (((ρq q₁).map (PA A)) univ).toReal := by
              refine (Complex.abs_re_le_norm _).trans ?_
              rw [norm_mul, show -((inner ℝ y ξ : ℝ) : ℂ) * Complex.I = ((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              exact norm_charFun_le_toReal' _ _
            nlinarith [cutoff_nonneg_2 (((2 : ℝ)⁻¹ ^ N) • ξ)]
        rw [← integral_finset_sum_r Cubes hint_q]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only
        rw [hcf_sum ξ, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
      have hint_pair : ∀ q₁ ∈ Cubes, ∀ q₂ ∈ Cubes,
          IntegrableOn (fun A : Mat 4 2 ↦ ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA A)) y ∂(νq q₂ A))
            (box 4 2 fam.b) volume := fun q₁ _ q₂ _ ↦ by
        haveI := hρq_fin q₁
        refine (integrableOn_const (C := (2 * Real.pi) ^ (-(2 : ℝ)) * (16 / ((2 : ℝ)⁻¹ ^ N) ^ 2) * (ρq q₁ univ).toReal * fam.Cmass)
          (by rw [volume_box_match 4 2 fam.hb.le]; exact ENNReal.ofReal_lt_top.ne)).mono' ?_
          (ae_of_all _ fun A ↦ ?_)
        · exact (StronglyMeasurable.integral_kernel_prod_right (κ := restrictPushKernel fam (hSq_m q₂))
            (f := fun A y ↦ lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA A)) y)
            (continuous_lowPass_joint (ρq q₁) (t := (2 : ℝ)⁻¹ ^ N) (by positivity)).stronglyMeasurable).aestronglyMeasurable
        · haveI : IsFiniteMeasure (νq q₂ A) :=
            @IsFiniteKernel.isFiniteMeasure _ _ _ _ _ (isFiniteKernel_restrictPushKernel fam (hSq_m q₂)) A
          refine (norm_integral_le_integral_norm _).trans ?_
          have h1 := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const (μ := νq q₂ A) ((2 * Real.pi) ^ (-(2 : ℝ)) * (16 / ((2 : ℝ)⁻¹ ^ N) ^ 2) * (ρq q₁ univ).toReal))
            (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs]; exact abs_lowPass_le (ρq q₁) A y (t := (2 : ℝ)⁻¹ ^ N) (by positivity))
          refine h1.trans ?_
          rw [integral_const, smul_eq_mul, Measure.real_def]
          have hν_le : (νq q₂ A univ).toReal ≤ fam.Cmass := by
            have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
            have hle : νq q₂ A univ ≤ ENNReal.ofReal fam.Cmass := by
              change ((fam.σ A).restrict (Prod.mk A ⁻¹' Sq q₂)).map (PA A) univ ≤ _
              rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
              exact (measure_mono (subset_univ _)).trans (fam.hmass A)
            have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            rwa [ENNReal.toReal_ofReal fam.hCmass.le] at h2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hν_le (by
            have : 0 ≤ (ρq q₁ univ).toReal := ENNReal.toReal_nonneg
            positivity)
      dsimp [I, Ipair]
      have hinner_sum : ∀ q₁ ∈ Cubes,
          ∑ q₂ ∈ Cubes, ∫ A in box 4 2 fam.b, ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA A)) y ∂(νq q₂ A) ∂volume =
          ∫ A in box 4 2 fam.b, ∑ q₂ ∈ Cubes, ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA A)) y ∂(νq q₂ A) ∂volume :=
        fun q₁ hq₁ ↦ (integral_finset_sum_r Cubes (fun q₂ hq₂ ↦ hint_pair q₁ hq₁ q₂ hq₂)).symm
      rw [Finset.sum_congr rfl hinner_sum,
        ← integral_finset_sum_r Cubes (fun q₁ hq₁ ↦ integrable_finset_sum_r Cubes (fun q₂ hq₂ ↦ hint_pair q₁ hq₁ q₂ hq₂))]
      refine setIntegral_congr_fun hbox_meas fun A _ ↦ ?_
      rw [hν'_eq_sum A, Measure.sum_fintype, integral_finset_sum_measure_r Finset.univ (fun q₂ : Cubes ↦ νq q₂.1 A) (fun q₂ _ ↦ by
        haveI : IsFiniteMeasure (νq q₂.1 A) :=
          @IsFiniteKernel.isFiniteMeasure _ _ _ _ _ (isFiniteKernel_restrictPushKernel fam (hSq_m q₂.1)) A
        exact (integrable_const _).mono' ((continuous_lowPass_joint μ' (t := (2 : ℝ)⁻¹ ^ N) (by positivity)).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_lowPass_le μ' A y (t := (2 : ℝ)⁻¹ ^ N) (by positivity)))]
      rw [Finset.sum_coe_sort Cubes (fun q₂ ↦ ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ N) (μ'.map (PA A)) y ∂(νq q₂ A))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      haveI : IsFiniteMeasure (νq q₂ A) :=
        @IsFiniteKernel.isFiniteMeasure _ _ _ _ _ (isFiniteKernel_restrictPushKernel fam (hSq_m q₂)) A
      rw [← integral_finset_sum_r Cubes (fun q₁ _ ↦ by
        haveI := hρq_fin q₁
        exact (integrable_const _).mono' ((continuous_lowPass_joint (ρq q₁) (t := (2 : ℝ)⁻¹ ^ N) (by positivity)).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_lowPass_le (ρq q₁) A y (t := (2 : ℝ)⁻¹ ^ N) (by positivity)))]
      exact integral_congr_ae (ae_of_all _ fun y ↦ hlp_add A y)
    -- Split `Cubes ×ˢ Cubes` into Neighbors and Non-Neighbors:
    let IsNb : ((Fin 4 → ℤ) × (Fin 2 → ℤ)) → ((Fin 4 → ℤ) × (Fin 2 → ℤ)) → Prop := fun q₁ q₂ ↦
      (∀ a : Fin 4, |q₂.1 a - q₁.1 a| ≤ 1) ∧ (∀ b : Fin 2, |q₂.2 b - q₁.2 b| ≤ 1)
    let Shift := (Fin 4 → Fin 3) × (Fin 2 → Fin 3)
    let addShift : ((Fin 4 → ℤ) × (Fin 2 → ℤ)) → Shift → ((Fin 4 → ℤ) × (Fin 2 → ℤ)) := fun q δ ↦
      (fun a ↦ q.1 a + ((δ.1 a : ℤ) - 1), fun b ↦ q.2 b + ((δ.2 b : ℤ) - 1))
    -- 1. Neighbor sum bound (`∀ N ≥ m`, `|∑_{nb} Ipair q₁ q₂ N| < η / 2`):
    have hnb_bound : ∀ N : ℕ, m ≤ N →
        |∑ p ∈ (Cubes ×ˢ Cubes).filter (fun p ↦ IsNb p.1 p.2), Ipair p.1 p.2 N| < η / 2 := by
      intro N hNm
      -- Biject neighbor pairs into `Shift × Cubes` (actually injection):
      have hshift_bound : ∀ δ : Shift,
          |∑ q ∈ Cubes.filter (fun q ↦ addShift q δ ∈ Cubes), Ipair q (addShift q δ) N| ≤
            ((2 * Real.pi) ^ (-(2 : ℝ)) * 16 * C_ball * (μ' univ).toReal * (6 : ℝ) ^ s) * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2) +
            C_tail * ((2 : ℝ)⁻¹ ^ m) ^ ω := by
        intro δ
        let Qδ := Cubes.filter (fun q ↦ addShift q δ ∈ Cubes)
        -- Split `Ipair q (addShift q δ) N = Ipair q (addShift q δ) m + (Ipair N - Ipair m)`:
        have hpart1 : |∑ q ∈ Qδ, Ipair q (addShift q δ) m| ≤
            ((2 * Real.pi) ^ (-(2 : ℝ)) * 16 * C_ball * (μ' univ).toReal * (6 : ℝ) ^ s) * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2) := by
          have hq_ball : ∀ q, (ρq q univ).toReal ≤ C_ball * (6 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ m) ^ s := by
            intro q
            by_cases hne : (cube m q).Nonempty
            · obtain ⟨x, hx⟩ := hne
              have hsub : cube m q ⊆ Metric.closedBall x (6 * (2 : ℝ)⁻¹ ^ m) := by
                have h1 := cube_subset_closedBall_match m x
                rw [show q = cell m x from hx.symm]
                refine h1.trans (Metric.closedBall_subset_closedBall ?_)
                exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              have hr1 : 6 * (2 : ℝ)⁻¹ ^ m ≤ 1 := by
                have h2m : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (by norm_num) hm3
                norm_num at h2m; linarith
              have hle : ρq q univ ≤ ENNReal.ofReal (C_ball * (6 * (2 : ℝ)⁻¹ ^ m) ^ s) := by
                dsimp [ρq]; rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
                exact ((measure_mono hsub).trans (hμ'_le_avg _)).trans (havg_ball x _ (by positivity) hr1)
              have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
              rw [ENNReal.toReal_ofReal (by positivity), Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc] at hto
              exact hto
            · have he : cube m q = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
              dsimp [ρq]; rw [he, Measure.restrict_empty]; simp; positivity
          have hterm_q : ∀ q ∈ Qδ, |Ipair q (addShift q δ) m| ≤
              ((2 * Real.pi) ^ (-(2 : ℝ)) * 16 * C_ball * (6 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2)) *
                (∫⁻ A in box 4 2 fam.b, νq (addShift q δ) A univ ∂volume).toReal := by
            intro q _
            haveI := hρq_fin q
            dsimp [Ipair]
            have h1 : ∀ A ∈ box 4 2 fam.b,
                ‖∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ m) ((ρq q).map (PA A)) y ∂(νq (addShift q δ) A)‖ ≤
                ((2 * Real.pi) ^ (-(2 : ℝ)) * 16 * C_ball * (6 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2)) *
                  (νq (addShift q δ) A univ).toReal := by
              intro A _
              haveI : IsFiniteMeasure (νq (addShift q δ) A) :=
                @IsFiniteKernel.isFiniteMeasure _ _ _ _ _ (isFiniteKernel_restrictPushKernel fam (hSq_m (addShift q δ))) A
              refine (norm_integral_le_integral_norm _).trans ?_
              have hpw := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (integrable_const (μ := νq (addShift q δ) A) ((2 * Real.pi) ^ (-(2 : ℝ)) * (16 / ((2 : ℝ)⁻¹ ^ m) ^ 2) * (ρq q univ).toReal))
                (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs]; exact abs_lowPass_le (ρq q) A y (t := (2 : ℝ)⁻¹ ^ m) (by positivity))
              refine hpw.trans ?_
              rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
              have hpow_eq : ((2 : ℝ)⁻¹ ^ m) ^ s / ((2 : ℝ)⁻¹ ^ m) ^ 2 = ((2 : ℝ)⁻¹ ^ m) ^ (s - 2) := by
                rw [Real.rpow_sub (by positivity), Real.rpow_two]
              have h2 := hq_ball q
              calc (2 * Real.pi) ^ (-(2 : ℝ)) * (16 / ((2 : ℝ)⁻¹ ^ m) ^ 2) * (ρq q univ).toReal
                  ≤ (2 * Real.pi) ^ (-(2 : ℝ)) * (16 / ((2 : ℝ)⁻¹ ^ m) ^ 2) * (C_ball * (6 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ m) ^ s) := by gcongr
                _ = (2 * Real.pi) ^ (-(2 : ℝ)) * 16 * C_ball * (6 : ℝ) ^ s * (((2 : ℝ)⁻¹ ^ m) ^ s / ((2 : ℝ)⁻¹ ^ m) ^ 2) := by ring
                _ = _ := by rw [hpow_eq]
            have h2 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (box 4 2 fam.b))
              (f := fun A ↦ ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ m) ((ρq q).map (PA A)) y ∂(νq (addShift q δ) A))
            have h3 : ∫⁻ A in box 4 2 fam.b,
                ‖∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ m) ((ρq q).map (PA A)) y ∂(νq (addShift q δ) A)‖ₑ ∂volume ≤
                ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ)) * 16 * C_ball * (6 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2)) *
                ∫⁻ A in box 4 2 fam.b, νq (addShift q δ) A univ ∂volume := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_mono' hbox_meas fun A hA ↦ ?_
              have hfin_ν : νq (addShift q δ) A univ ≠ ⊤ := by
                haveI : IsFiniteMeasure (νq (addShift q δ) A) :=
                  @IsFiniteKernel.isFiniteMeasure _ _ _ _ _ (isFiniteKernel_restrictPushKernel fam (hSq_m (addShift q δ))) A
                exact measure_ne_top _ _
              rw [← ENNReal.ofReal_toReal hfin_ν, ← ENNReal.ofReal_mul (by positivity),
                enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
              exact ENNReal.ofReal_le_ofReal (h1 A hA)
            have hfin_int : ∫⁻ A in box 4 2 fam.b, νq (addShift q δ) A univ ∂volume < ⊤ := by
              calc _ ≤ ∫⁻ A in box 4 2 fam.b, fam.σ A univ ∂volume := setLIntegral_mono' hbox_meas fun A _ ↦ by
                    have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
                    change ((fam.σ A).restrict (Prod.mk A ⁻¹' Sq (addShift q δ))).map (PA A) univ ≤ _
                    rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
                    exact measure_mono (subset_univ _)
                _ ≤ ∫⁻ _A in box 4 2 fam.b, ENNReal.ofReal fam.Cmass ∂volume := setLIntegral_mono' hbox_meas fun A _ ↦ fam.hmass A
                _ < ⊤ := by rw [setLIntegral_const, volume_box_match 4 2 fam.hb.le]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
            have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_int.ne) (h2.trans h3)
            rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (by positivity)] at hto
            exact hto
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_q).trans ?_)
          rw [← Finset.mul_sum]
          have hsum_ν : ∑ q ∈ Qδ, (∫⁻ A in box 4 2 fam.b, νq (addShift q δ) A univ ∂volume).toReal ≤ (μ' univ).toReal := by
            have hdisj : Pairwise (Function.onFun Disjoint fun q : Qδ ↦ Sq (addShift q.1 δ)) := by
              intro q₁ q₂ hne; rw [Function.onFun, Set.disjoint_left]
              intro p hp1 hp2; apply hne; apply Subtype.ext
              have hEq : addShift q₁.1 δ = addShift q₂.1 δ := hp1.2.2.symm.trans hp2.2.2
              ext a
              · have := congrFun (congrArg Prod.fst hEq) a; dsimp [addShift] at this; omega
              · have := congrFun (congrArg Prod.snd hEq) a; dsimp [addShift] at this; omega
            have hle_en : ∑ q ∈ Qδ, ∫⁻ A in box 4 2 fam.b, νq (addShift q δ) A univ ∂volume ≤ μ' univ := by
              have hEq_q : ∀ q, ∫⁻ A in box 4 2 fam.b, νq (addShift q δ) A univ ∂volume =
                  (@jointLaw 4 2 fam.σ fam.hSFin) (Sq (addShift q δ)) := fun q ↦ by
                rw [jointLaw, Measure.compProd_apply (hSq_m _), ← lintegral_indicator hbox_meas]
                refine lintegral_congr fun A ↦ ?_
                by_cases hA : A ∈ box 4 2 fam.b
                · rw [indicator_of_mem hA]
                  have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
                  change ((fam.σ A).restrict (Prod.mk A ⁻¹' Sq (addShift q δ))).map (PA A) univ = _
                  rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
                · rw [indicator_of_notMem hA, fam.hzero A hA]; simp
              simp_rw [hEq_q]
              calc ∑ q ∈ Qδ, (@jointLaw 4 2 fam.σ fam.hSFin) (Sq (addShift q δ))
                  = ∑ q : Qδ, (@jointLaw 4 2 fam.σ fam.hSFin) (Sq (addShift q.1 δ)) :=
                    (Finset.sum_coe_sort Qδ (fun q ↦ (@jointLaw 4 2 fam.σ fam.hSFin) (Sq (addShift q δ)))).symm
                _ = ∑' q : Qδ, (@jointLaw 4 2 fam.σ fam.hSFin) (Sq (addShift q.1 δ)) := (tsum_fintype _).symm
                _ = (@jointLaw 4 2 fam.σ fam.hSFin) (⋃ q : Qδ, Sq (addShift q.1 δ)) :=
                    (measure_iUnion hdisj fun q ↦ hSq_m _).symm
                _ ≤ (@jointLaw 4 2 fam.σ fam.hSFin) S := measure_mono (iUnion_subset fun q ↦ inter_subset_left)
                _ = μ' univ := by
                    dsimp [μ']; rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
                      Measure.restrict_apply MeasurableSet.univ, univ_inter]
            have hfin_q : ∀ q ∈ Qδ, ∫⁻ A in box 4 2 fam.b, νq (addShift q δ) A univ ∂volume ≠ ⊤ := fun q hq ↦
              ((Finset.single_le_sum (fun _ _ ↦ zero_le) hq).trans hle_en).trans_lt (measure_lt_top μ' univ) |>.ne
            rw [← ENNReal.toReal_sum hfin_q]
            exact ENNReal.toReal_mono (measure_ne_top μ' univ) hle_en
          calc ((2 * Real.pi) ^ (-(2 : ℝ)) * 16 * C_ball * (6 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2)) *
                ∑ q ∈ Qδ, (∫⁻ A in box 4 2 fam.b, νq (addShift q δ) A univ ∂volume).toReal
              ≤ ((2 * Real.pi) ^ (-(2 : ℝ)) * 16 * C_ball * (6 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2)) * (μ' univ).toReal :=
                mul_le_mul_of_nonneg_left hsum_ν (by positivity)
            _ = _ := by ring
        have hpart2 : |∑ q ∈ Qδ, (Ipair q (addShift q δ) N - Ipair q (addShift q δ) m)| ≤
            C_tail * ((2 : ℝ)⁻¹ ^ m) ^ ω := by
          have hdisj_ρ : Measure.sum (fun q : Qδ ↦ ρq q.1) ≤ μ' := by
            refine Measure.le_iff.mpr fun E hE ↦ ?_
            rw [Measure.sum_apply _ hE]
            have hdisj : Pairwise (Function.onFun Disjoint fun q : Qδ ↦ E ∩ cube m q.1) := by
              intro q₁ q₂ hne; rw [Function.onFun, Set.disjoint_left]
              intro x hx1 hx2; apply hne; exact Subtype.ext (hx1.2.symm.trans hx2.2)
            calc ∑' q : Qδ, μ'.restrict (cube m q.1) E
                = ∑' q : Qδ, μ' (E ∩ cube m q.1) := tsum_congr fun q ↦ Measure.restrict_apply hE
              _ = μ' (⋃ q : Qδ, E ∩ cube m q.1) := (measure_iUnion hdisj fun q ↦ hE.inter (measurableSet_cube_match m q.1)).symm
              _ ≤ μ' E := measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
          have hdisj_ν : ∀ A, ∑ q : Qδ, fam.σ A (Prod.mk A ⁻¹' Sq (addShift q.1 δ)) ≤ ENNReal.ofReal fam.Cmass := by
            intro A
            have hdisj : Pairwise (Function.onFun Disjoint fun q : Qδ ↦ Prod.mk A ⁻¹' Sq (addShift q.1 δ)) := by
              intro q₁ q₂ hne; rw [Function.onFun, Set.disjoint_left]
              intro x hx1 hx2; apply hne; apply Subtype.ext
              have hEq : addShift q₁.1 δ = addShift q₂.1 δ := hx1.2.2.symm.trans hx2.2.2
              ext a
              · have := congrFun (congrArg Prod.fst hEq) a; dsimp [addShift] at this; omega
              · have := congrFun (congrArg Prod.snd hEq) a; dsimp [addShift] at this; omega
            calc ∑ q : Qδ, fam.σ A (Prod.mk A ⁻¹' Sq (addShift q.1 δ))
                = ∑' q : Qδ, fam.σ A (Prod.mk A ⁻¹' Sq (addShift q.1 δ)) := (tsum_fintype _).symm
              _ = fam.σ A (⋃ q : Qδ, Prod.mk A ⁻¹' Sq (addShift q.1 δ)) :=
                  (measure_iUnion hdisj fun q ↦ (hSq_m _).preimage (measurable_const.prodMk measurable_id)).symm
              _ ≤ fam.σ A univ := measure_mono (subset_univ _)
              _ ≤ ENNReal.ofReal fam.Cmass := fam.hmass A
          have hstep_j : ∀ j ∈ Finset.Ico m N,
              ∑ q ∈ Qδ, ∫⁻ A in box 4 2 fam.b, ∫⁻ y : E 2,
                ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y| ∂(νq (addShift q δ) A) ∂volume ≤
              ENNReal.ofReal (C_dec * ((2 : ℝ)⁻¹ ^ m) ^ ω * ((2 : ℝ) ^ (-ω)) ^ (j - m)) := by
            intro j hj
            have hj_ge : m ≤ j := (Finset.mem_Ico.mp hj).1
            have hd := hdec_apply (ι := Qδ) (fun q ↦ ρq q.1) (fun q ↦ Sq (addShift q.1 δ))
              (fun q ↦ hSq_m _) (fun q ↦ Measure.restrict_le_self) hdisj_ρ hdisj_ν (j + 1) (Nat.succ_pos j)
            rw [Finset.sum_coe_sort Qδ (fun q ↦ ∫⁻ A in box 4 2 fam.b, ∫⁻ y : E 2,
              ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y| ∂(νq (addShift q δ) A) ∂volume)] at hd
            refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
            have hpow : ((2 : ℝ)⁻¹ ^ (j + 1)) ^ ω ≤ ((2 : ℝ)⁻¹ ^ m) ^ ω * ((2 : ℝ) ^ (-ω)) ^ (j - m) := by
              have h1 : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ j := pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ j)
              refine (Real.rpow_le_rpow (by positivity) h1 hω.le).trans (le_of_eq ?_)
              conv_lhs => rw [show j = m + (j - m) by omega, pow_add, Real.mul_rpow (by positivity) (by positivity)]
              congr 1
              rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) (j - m), ← Real.rpow_mul (by positivity),
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ (-ω)) (j - m), ← Real.rpow_mul (by norm_num)]
              congr 1; ring
            have hmul := mul_le_mul_of_nonneg_left hpow hCdec.le
            linarith
          have hpair_sub : ∀ q ∈ Qδ, |Ipair q (addShift q δ) N - Ipair q (addShift q δ) m| ≤
              (∑ j ∈ Finset.Ico m N, ∫⁻ A in box 4 2 fam.b, ∫⁻ y : E 2,
                ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y| ∂(νq (addShift q δ) A) ∂volume).toReal := by
            intro q hq
            haveI := hρq_fin q
            have hint_lp_q : ∀ r_idx : ℕ, IntegrableOn (fun A : Mat 4 2 ↦
                ∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ r_idx) ((ρq q).map (PA A)) y ∂(νq (addShift q δ) A))
                (box 4 2 fam.b) volume := fun r_idx ↦ by
              refine (integrableOn_const (C := (2 * Real.pi) ^ (-(2 : ℝ)) * (16 / ((2 : ℝ)⁻¹ ^ r_idx) ^ 2) * (ρq q univ).toReal * fam.Cmass)
                (by rw [volume_box_match 4 2 fam.hb.le]; exact ENNReal.ofReal_lt_top.ne)).mono' ?_
                (ae_of_all _ fun A ↦ ?_)
              · exact (StronglyMeasurable.integral_kernel_prod_right (κ := restrictPushKernel fam (hSq_m (addShift q δ)))
                  (f := fun A y ↦ lowPass ((2 : ℝ)⁻¹ ^ r_idx) ((ρq q).map (PA A)) y)
                  (continuous_lowPass_joint (ρq q) (t := (2 : ℝ)⁻¹ ^ r_idx) (by positivity)).stronglyMeasurable).aestronglyMeasurable
              · haveI : IsFiniteMeasure (νq (addShift q δ) A) :=
                  @IsFiniteKernel.isFiniteMeasure _ _ _ _ _ (isFiniteKernel_restrictPushKernel fam (hSq_m (addShift q δ))) A
                refine (norm_integral_le_integral_norm _).trans ?_
                have h1 := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                  (integrable_const (μ := νq (addShift q δ) A) ((2 * Real.pi) ^ (-(2 : ℝ)) * (16 / ((2 : ℝ)⁻¹ ^ r_idx) ^ 2) * (ρq q univ).toReal))
                  (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs]; exact abs_lowPass_le (ρq q) A y (t := (2 : ℝ)⁻¹ ^ r_idx) (by positivity))
                refine h1.trans ?_; rw [integral_const, smul_eq_mul, Measure.real_def]
                have hν_le : (νq (addShift q δ) A univ).toReal ≤ fam.Cmass := by
                  have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
                  have hle : νq (addShift q δ) A univ ≤ ENNReal.ofReal fam.Cmass := by
                    change ((fam.σ A).restrict (Prod.mk A ⁻¹' Sq (addShift q δ))).map (PA A) univ ≤ _
                    rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
                    exact (measure_mono (subset_univ _)).trans (fam.hmass A)
                  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
                  rwa [ENNReal.toReal_ofReal fam.hCmass.le] at h2
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left hν_le (by
                  have : 0 ≤ (ρq q univ).toReal := ENNReal.toReal_nonneg
                  positivity)
            dsimp [Ipair]
            rw [← integral_sub (hint_lp_q N) (hint_lp_q m)]
            have hEq_sub : ∫ A in box 4 2 fam.b,
                ((∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q).map (PA A)) y ∂(νq (addShift q δ) A)) -
                 (∫ y : E 2, lowPass ((2 : ℝ)⁻¹ ^ m) ((ρq q).map (PA A)) y ∂(νq (addShift q δ) A))) ∂volume =
                ∫ A in box 4 2 fam.b, ∑ j ∈ Finset.Ico m N,
                  ∫ y : E 2, annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y ∂(νq (addShift q δ) A) ∂volume := by
              refine setIntegral_congr_fun hbox_meas fun A _ ↦ ?_
              haveI : IsFiniteMeasure (νq (addShift q δ) A) :=
                @IsFiniteKernel.isFiniteMeasure _ _ _ _ _ (isFiniteKernel_restrictPushKernel fam (hSq_m (addShift q δ))) A
              have hint_y : ∀ r_idx : ℕ, Integrable (fun y : E 2 ↦ lowPass ((2 : ℝ)⁻¹ ^ r_idx) ((ρq q).map (PA A)) y)
                  (νq (addShift q δ) A) := fun r_idx ↦
                (integrable_const _).mono' ((continuous_lowPass_joint (ρq q) (by positivity)).comp
                  (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                  (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_lowPass_le (ρq q) A y (by positivity))
              have hint_ann : ∀ j : ℕ, Integrable (fun y : E 2 ↦ annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y)
                  (νq (addShift q δ) A) := fun j ↦ by
                have hEq : (fun y : E 2 ↦ annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y) =
                    fun y ↦ lowPass ((2 : ℝ)⁻¹ ^ (j + 1)) ((ρq q).map (PA A)) y - lowPass ((2 : ℝ)⁻¹ ^ j) ((ρq q).map (PA A)) y := by
                  ext y; simpa using (lowPass_sub_eq_sum_annularField (ρq q) A y (Nat.le_succ j)).symm
                rw [hEq]; exact (hint_y (j + 1)).sub (hint_y j)
              rw [← integral_sub (hint_y N) (hint_y m), ← integral_finset_sum_r _ (fun j _ ↦ hint_ann j)]
              exact integral_congr_ae (ae_of_all _ fun y ↦ lowPass_sub_eq_sum_annularField (ρq q) A y hNm)
            rw [hEq_sub]
            have h2 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (box 4 2 fam.b))
              (f := fun A ↦ ∑ j ∈ Finset.Ico m N, ∫ y : E 2, annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y ∂(νq (addShift q δ) A))
            have h3 : ∫⁻ A in box 4 2 fam.b,
                ‖∑ j ∈ Finset.Ico m N, ∫ y : E 2, annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y ∂(νq (addShift q δ) A)‖ₑ ∂volume ≤
                ∑ j ∈ Finset.Ico m N, ∫⁻ A in box 4 2 fam.b, ∫⁻ y : E 2,
                  ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y| ∂(νq (addShift q δ) A) ∂volume := by
              rw [← lintegral_finset_sum_r _ fun j _ ↦ Measurable.lintegral_kernel_prod_right
                (κ := restrictPushKernel fam (hSq_m (addShift q δ)))
                (f := fun A y ↦ ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y|)
                (ENNReal.measurable_ofReal.comp ((continuous_annularField_joint (ρq q) (t := (2 : ℝ)⁻¹ ^ (j + 1)) (by positivity)).abs.measurable))]
              refine lintegral_mono fun A ↦ (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y ↦ by rw [Real.enorm_eq_ofReal_abs])
            have hfin_q : ∑ j ∈ Finset.Ico m N, ∫⁻ A in box 4 2 fam.b, ∫⁻ y : E 2,
                ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y| ∂(νq (addShift q δ) A) ∂volume < ⊤ :=
              ENNReal.sum_lt_top.mpr fun j hj ↦ ((Finset.single_le_sum (fun _ _ ↦ zero_le) hq).trans (hstep_j j hj)).trans_lt ENNReal.ofReal_lt_top
            have hto := ENNReal.toReal_mono hfin_q.ne (h2.trans h3)
            rwa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hto
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpair_sub).trans ?_)
          have hfin_sum : ∀ q ∈ Qδ, ∑ j ∈ Finset.Ico m N, ∫⁻ A in box 4 2 fam.b, ∫⁻ y : E 2,
              ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y| ∂(νq (addShift q δ) A) ∂volume ≠ ⊤ := fun q hq ↦
            (ENNReal.sum_lt_top.mpr fun j hj ↦ ((Finset.single_le_sum (fun _ _ ↦ zero_le) hq).trans (hstep_j j hj)).trans_lt ENNReal.ofReal_lt_top).ne
          rw [← ENNReal.toReal_sum hfin_sum, Finset.sum_comm]
          have htot_en : ∑ j ∈ Finset.Ico m N, ∑ q ∈ Qδ, ∫⁻ A in box 4 2 fam.b, ∫⁻ y : E 2,
              ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q) A y| ∂(νq (addShift q δ) A) ∂volume ≤
              ENNReal.ofReal (C_tail * ((2 : ℝ)⁻¹ ^ m) ^ ω) := by
            refine (Finset.sum_le_sum hstep_j).trans ?_
            rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity), ← Finset.mul_sum]
            apply ENNReal.ofReal_le_ofReal
            have hgeom : ∑ j ∈ Finset.Ico m N, ((2 : ℝ) ^ (-ω)) ^ (j - m) ≤ G_ω := by
              have hshift : ∑ j ∈ Finset.Ico m N, ((2 : ℝ) ^ (-ω)) ^ (j - m) =
                  ∑ d ∈ Finset.range (N - m), ((2 : ℝ) ^ (-ω)) ^ d := by
                refine Finset.sum_nbij (fun j ↦ j - m) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
                · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
                · simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂; dsimp only at h; omega
                · simp only [Finset.mem_coe, Finset.mem_range] at hd
                  exact ⟨m + d, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
              rw [hshift]
              have hg := (summable_geometric_of_lt_one (by positivity) hq_ω).sum_le_tsum
                (Finset.range (N - m)) (fun d _ ↦ pow_nonneg (by positivity) d)
              rwa [tsum_geometric_of_lt_one (by positivity) hq_ω, ← one_div] at hg
            calc C_dec * ((2 : ℝ)⁻¹ ^ m) ^ ω * ∑ j ∈ Finset.Ico m N, ((2 : ℝ) ^ (-ω)) ^ (j - m)
                ≤ C_dec * ((2 : ℝ)⁻¹ ^ m) ^ ω * G_ω := mul_le_mul_of_nonneg_left hgeom (by positivity)
              _ = C_tail * ((2 : ℝ)⁻¹ ^ m) ^ ω := by dsimp [C_tail]; ring
          have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_en
          rwa [ENNReal.toReal_ofReal (by positivity)] at hto
        have htri : ∑ q ∈ Qδ, Ipair q (addShift q δ) N =
            (∑ q ∈ Qδ, Ipair q (addShift q δ) m) + ∑ q ∈ Qδ, (Ipair q (addShift q δ) N - Ipair q (addShift q δ) m) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ by ring
        rw [htri]
        exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
      -- Rewrite the neighbor sum as a sum over `δ : Shift`:
      have hnb_eq : ∑ p ∈ (Cubes ×ˢ Cubes).filter (fun p ↦ IsNb p.1 p.2), Ipair p.1 p.2 N =
          ∑ δ : Shift, ∑ q ∈ Cubes.filter (fun q ↦ addShift q δ ∈ Cubes), Ipair q (addShift q δ) N := by
        let fiber : Shift → Finset (((Fin 4 → ℤ) × (Fin 2 → ℤ)) × ((Fin 4 → ℤ) × (Fin 2 → ℤ))) := fun δ ↦
          (Cubes.filter (fun q ↦ addShift q δ ∈ Cubes)).image (fun q ↦ (q, addShift q δ))
        have hfib_sum : ∀ δ : Shift, ∑ p ∈ fiber δ, Ipair p.1 p.2 N =
            ∑ q ∈ Cubes.filter (fun q ↦ addShift q δ ∈ Cubes), Ipair q (addShift q δ) N := fun δ ↦
          Finset.sum_image fun q₁ _ q₂ _ h ↦ congrArg Prod.fst h
        have hdisj_fib : Set.PairwiseDisjoint (↑(Finset.univ : Finset Shift)) fiber := by
          intro δ₁ _ δ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨q₂, _, heq⟩ := Finset.mem_image.mp hp2
          have hq : q₂ = q₁ := congrArg Prod.fst heq
          subst hq
          have hadd : addShift q₂ δ₂ = addShift q₂ δ₁ := congrArg Prod.snd heq
          apply hne; apply Prod.ext
          · funext a; apply Fin.ext
            have := congrFun (congrArg Prod.fst hadd) a
            dsimp [addShift] at this; have := (δ₁.1 a).2; have := (δ₂.1 a).2; omega
          · funext b; apply Fin.ext
            have := congrFun (congrArg Prod.snd hadd) b
            dsimp [addShift] at this; have := (δ₁.2 b).2; have := (δ₂.2 b).2; omega
        have hcov_eq : (Cubes ×ˢ Cubes).filter (fun p ↦ IsNb p.1 p.2) =
            (Finset.univ : Finset Shift).biUnion fiber := by
          ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
            true_and, fiber, Finset.mem_image]
          constructor
          · rintro ⟨⟨hp1, hp2⟩, ha, hb⟩
            let δp : Shift := (fun a ↦ ⟨min 2 (p.2.1 a - p.1.1 a + 1).toNat, by omega⟩,
              fun b ↦ ⟨min 2 (p.2.2 b - p.1.2 b + 1).toNat, by omega⟩)
            have hEq : addShift p.1 δp = p.2 := by
              ext a
              · dsimp [addShift, δp]; have := abs_le.mp (ha a); omega
              · dsimp [addShift, δp]; have := abs_le.mp (hb a); omega
            exact ⟨δp, p.1, ⟨hp1, hEq.symm ▸ hp2⟩, Prod.ext rfl hEq⟩
          · rintro ⟨δ, q, ⟨hq1, hq2⟩, rfl⟩
            refine ⟨⟨hq1, hq2⟩, fun a ↦ ?_, fun b ↦ ?_⟩
            · dsimp [addShift]; rw [abs_le]; have := (δ.1 a).2; omega
            · dsimp [addShift]; rw [abs_le]; have := (δ.2 b).2; omega
        rw [hcov_eq, Finset.sum_biUnion hdisj_fib]
        exact Finset.sum_congr rfl fun δ _ ↦ hfib_sum δ
      rw [hnb_eq]
      have hcard_shift : (Fintype.card Shift : ℝ) = 729 := by
        dsimp [Shift]
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
        norm_num
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum fun δ _ ↦ hshift_bound δ).trans_lt ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_shift]
      calc (729 : ℝ) * (((2 * Real.pi) ^ (-(2 : ℝ)) * 16 * C_ball * (μ' univ).toReal * (6 : ℝ) ^ s) * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2) +
            C_tail * ((2 : ℝ)⁻¹ ^ m) ^ ω)
          = C_nb1 * ((2 : ℝ)⁻¹ ^ m) ^ (s - 2) + C_nb2 * ((2 : ℝ)⁻¹ ^ m) ^ ω := by dsimp [C_nb1, C_nb2]; ring
        _ < η / 4 + η / 4 := add_lt_add hm_nb1 hm_nb2
        _ = η / 2 := by ring
    -- 2. Non-neighbor convergence (`∀ (q₁, q₂) ∈ Cubes ×ˢ Cubes`, `¬ IsNb q₁ q₂ → Tendsto (Ipair q₁ q₂) atTop (𝓝 0)`):
    have hnon_nb_zero : ∀ q₁ ∈ Cubes, ∀ q₂ ∈ Cubes, ¬ IsNb q₁ q₂ →
        Tendsto (Ipair q₁ q₂) atTop (𝓝 0) := by
      intro q₁ _ q₂ _ hnotnb
      haveI := hρq_fin q₁
      -- Work on the product measure `Γ₂ := (@jointLaw 4 2 fam.σ fam.hSFin).restrict (Sq q₂)`!
      let Γ₂ : Measure (Mat 4 2 × Z 4 2) := (@jointLaw 4 2 fam.σ fam.hSFin).restrict (Sq q₂)
      haveI : IsFiniteMeasure Γ₂ := ⟨(Measure.restrict_le_self univ).trans_lt (measure_lt_top _ _)⟩
      have hIpair_eq : ∀ N : ℕ, Ipair q₁ q₂ N =
          ∫ p : Mat 4 2 × Z 4 2, lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA p.1)) (PA p.1 p.2) ∂Γ₂ := by
        intro N
        dsimp [Ipair, Γ₂]
        have hPA_c : Continuous fun p : Mat 4 2 × Z 4 2 ↦ (p.1, PA p.1 p.2) := by
          refine continuous_fst.prodMk ?_
          unfold PA; refine (continuous_snd.comp continuous_snd).sub ?_
          change Continuous fun p : Mat 4 2 × Z 4 2 ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ l : Fin 4, p.1 i l * p.2.1 l)
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_finset_sum_r _ _ fun l _ ↦ ?_)
          exact ((continuous_id.matrix_elem i l).comp continuous_fst).mul
            ((PiLp.continuous_apply 2 _ l).comp (continuous_fst.comp continuous_snd))
        have hInt_Γ : Integrable (fun p : Mat 4 2 × Z 4 2 ↦
            lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA p.1)) (PA p.1 p.2)) Γ₂ :=
          (integrable_const _).mono' ((continuous_lowPass_joint (ρq q₁) (t := (2 : ℝ)⁻¹ ^ N) (by positivity)).comp hPA_c).aestronglyMeasurable
            (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact abs_lowPass_le (ρq q₁) p.1 (PA p.1 p.2) (t := (2 : ℝ)⁻¹ ^ N) (by positivity))
        -- Rewrite via `jointLaw = volume.compProd fam.σ`:
        have hcomp_eq : ∫ p : Mat 4 2 × Z 4 2,
            lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA p.1)) (PA p.1 p.2) ∂Γ₂ =
            ∫ A : Mat 4 2, ∫ x in Prod.mk A ⁻¹' Sq q₂,
              lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA A)) (PA A x) ∂(fam.σ A) ∂volume := by
          dsimp [Γ₂]
          rw [← integral_indicator (hSq_m q₂), jointLaw,
            Measure.integral_compProd ((integrable_indicator_iff (hSq_m q₂)).mpr hInt_Γ)]
          refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
          dsimp only
          have hpre : MeasurableSet (Prod.mk A ⁻¹' Sq q₂) :=
            (hSq_m q₂).preimage (measurable_const.prodMk measurable_id)
          rw [← integral_indicator hpre]
          refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
          dsimp only
          by_cases hb : (A, b) ∈ Sq q₂
          · rw [indicator_of_mem hb, indicator_of_mem (show b ∈ Prod.mk A ⁻¹' Sq q₂ from hb)]
          · rw [indicator_of_notMem hb, indicator_of_notMem (show b ∉ Prod.mk A ⁻¹' Sq q₂ from hb)]
        rw [hcomp_eq, ← integral_indicator hbox_meas]
        refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
        by_cases hA : A ∈ box 4 2 fam.b
        · rw [indicator_of_mem hA]
          have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          dsimp [νq, restrictPushKernel]
          exact integral_map hPA_m.aemeasurable ((continuous_lowPass_joint (ρq q₁) (t := (2 : ℝ)⁻¹ ^ N) (by positivity)).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · rw [indicator_of_notMem hA]
          dsimp only
          rw [fam.hzero A hA, Measure.restrict_zero, integral_zero_measure]
      -- Construct `L¹(Γ₂)` dominator `G p := |lowPass 1 ...| + ∑'_j |annularField (2⁻¹^(j+1)) ...|`:
      let G_en : (Mat 4 2 × Z 4 2) → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal |lowPass 1 ((ρq q₁).map (PA p.1)) (PA p.1 p.2)| +
        ∑' j : ℕ, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) p.1 (PA p.1 p.2)|
      have hPA_c : Continuous fun p : Mat 4 2 × Z 4 2 ↦ (p.1, PA p.1 p.2) := by
        refine continuous_fst.prodMk ?_
        unfold PA; refine (continuous_snd.comp continuous_snd).sub ?_
        change Continuous fun p : Mat 4 2 × Z 4 2 ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ l : Fin 4, p.1 i l * p.2.1 l)
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_finset_sum_r _ _ fun l _ ↦ ?_)
        exact ((continuous_id.matrix_elem i l).comp continuous_fst).mul
          ((PiLp.continuous_apply 2 _ l).comp (continuous_fst.comp continuous_snd))
      have hm_lp1 : Measurable fun p : Mat 4 2 × Z 4 2 ↦
          ENNReal.ofReal |lowPass 1 ((ρq q₁).map (PA p.1)) (PA p.1 p.2)| :=
        ENNReal.measurable_ofReal.comp ((continuous_lowPass_joint (ρq q₁) zero_lt_one).comp hPA_c).abs.measurable
      have hG_en_m : Measurable G_en := by
        dsimp only [G_en]
        refine hm_lp1.add ?_
        have hEq_sup : (fun p : Mat 4 2 × Z 4 2 ↦ ∑' j : ℕ, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) p.1 (PA p.1 p.2)|) =
            fun p : Mat 4 2 × Z 4 2 ↦ ⨆ s : Finset ℕ, ∑ j ∈ s, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) p.1 (PA p.1 p.2)| := by
          ext p; exact ENNReal.tsum_eq_iSup_sum
        rw [hEq_sup]
        exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun j _ ↦
          ENNReal.measurable_ofReal.comp ((continuous_annularField_joint (ρq q₁) (t := (2 : ℝ)⁻¹ ^ (j + 1)) (by positivity)).comp hPA_c).abs.measurable
      have hG_fin : ∫⁻ p, G_en p ∂Γ₂ < ⊤ := by
        dsimp only [G_en]
        rw [lintegral_add_left hm_lp1]
        refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
        · calc ∫⁻ p, ENNReal.ofReal |lowPass 1 ((ρq q₁).map (PA p.1)) (PA p.1 p.2)| ∂Γ₂
              ≤ ∫⁻ _p, ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ)) * (16 / 1 ^ 2) * (ρq q₁ univ).toReal) ∂Γ₂ :=
                lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (abs_lowPass_le (ρq q₁) p.1 (PA p.1 p.2) zero_lt_one)
            _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Γ₂ univ)
        · rw [lintegral_tsum fun j ↦ (show Measurable fun p : Mat 4 2 × Z 4 2 ↦
              ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) p.1 (PA p.1 p.2)| from
              ENNReal.measurable_ofReal.comp ((continuous_annularField_joint (ρq q₁) (t := (2 : ℝ)⁻¹ ^ (j + 1))
                (by positivity)).comp hPA_c).abs.measurable).aemeasurable]
          have hterm_j : ∀ j : ℕ,
              ∫⁻ p, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) p.1 (PA p.1 p.2)| ∂Γ₂ ≤
              ENNReal.ofReal C_dec * ENNReal.ofReal (((2 : ℝ) ^ (-ω)) ^ j) := by
            intro j
            have hEq_j : ∫⁻ p, ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) p.1 (PA p.1 p.2)| ∂Γ₂ =
                ∫⁻ A in box 4 2 fam.b, ∫⁻ y : E 2,
                  ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) A y| ∂(νq q₂ A) ∂volume := by
              dsimp [Γ₂]
              have hmj : Measurable fun p : Mat 4 2 × Z 4 2 ↦
                  ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) p.1 (PA p.1 p.2)| :=
                ENNReal.measurable_ofReal.comp ((continuous_annularField_joint (ρq q₁)
                  (t := (2 : ℝ)⁻¹ ^ (j + 1)) (by positivity)).comp hPA_c).abs.measurable
              rw [← lintegral_indicator (hSq_m q₂), jointLaw,
                Measure.lintegral_compProd (hmj.indicator (hSq_m q₂)),
                ← lintegral_indicator hbox_meas]
              refine lintegral_congr fun A ↦ ?_
              by_cases hA : A ∈ box 4 2 fam.b
              · rw [indicator_of_mem hA]
                have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
                dsimp [νq, restrictPushKernel]
                have hmf : Measurable fun y : E 2 ↦
                    ENNReal.ofReal |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) A y| :=
                  ENNReal.measurable_ofReal.comp ((continuous_annularField_joint (ρq q₁)
                    (t := (2 : ℝ)⁻¹ ^ (j + 1)) (by positivity)).comp
                    (continuous_const.prodMk continuous_id)).abs.measurable
                have hpre : MeasurableSet (Prod.mk A ⁻¹' Sq q₂) :=
                  (hSq_m q₂).preimage (measurable_const.prodMk measurable_id)
                rw [lintegral_map hmf hPA_m, ← lintegral_indicator hpre]
                refine lintegral_congr fun b ↦ ?_
                by_cases hb : (A, b) ∈ Sq q₂
                · rw [indicator_of_mem hb, indicator_of_mem (show b ∈ Prod.mk A ⁻¹' Sq q₂ from hb)]
                · rw [indicator_of_notMem hb, indicator_of_notMem (show b ∉ Prod.mk A ⁻¹' Sq q₂ from hb)]
              · rw [indicator_of_notMem hA, fam.hzero A hA]; simp
            rw [hEq_j]
            have hd := hdec_apply (ι := Unit) (fun _ ↦ ρq q₁) (fun _ ↦ Sq q₂) (fun _ ↦ hSq_m q₂)
              (fun _ ↦ Measure.restrict_le_self)
              (Measure.le_iff.mpr fun E hE ↦ by
                rw [Measure.sum_apply _ hE, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
                exact Measure.restrict_le_self E)
              (fun A ↦ by
                simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
                exact (measure_mono (subset_univ _)).trans (fam.hmass A)) (j + 1) (Nat.succ_pos j)
            simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hd
            refine hd.trans ?_
            rw [← ENNReal.ofReal_mul hCdec.le]
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul_of_nonneg_left ?_ hCdec.le
            have h1 : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ j := pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ j)
            refine (Real.rpow_le_rpow (by positivity) h1 hω.le).trans (le_of_eq ?_)
            rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) j, ← Real.rpow_mul (by positivity),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-ω)) j, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          calc ∑' j : ℕ, _ ≤ ∑' j : ℕ, ENNReal.ofReal C_dec * ENNReal.ofReal (((2 : ℝ) ^ (-ω)) ^ j) := tsum_le_tsum hterm_j
            _ = ENNReal.ofReal C_dec * ∑' j : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-ω)) ^ j) := ENNReal.tsum_mul_left
            _ ≤ ENNReal.ofReal C_dec * ENNReal.ofReal G_ω := by
                have hts : ∑' j : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-ω)) ^ j) ≤ ENNReal.ofReal G_ω := by
                  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) (summable_geometric_of_lt_one (by positivity) hq_ω),
                    tsum_geometric_of_lt_one (by positivity) hq_ω, ← one_div]
                exact mul_le_mul_right hts _
            _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hG_ae_fin : ∀ᵐ p ∂Γ₂, G_en p ≠ ⊤ := ae_lt_top hG_en_m hG_fin.ne |>.mono fun _ h ↦ h.ne
      let G : (Mat 4 2 × Z 4 2) → ℝ := fun p ↦ (G_en p).toReal
      have hG_int : Integrable G Γ₂ := by
        refine ⟨hG_en_m.ennreal_toReal.aestronglyMeasurable, ?_⟩
        calc ∫⁻ p, ‖G p‖ₑ ∂Γ₂ ≤ ∫⁻ p, G_en p ∂Γ₂ := lintegral_mono fun p ↦ by
              rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
          _ < ⊤ := hG_fin
      -- Pointwise a.e. convergence to `0` on `Γ₂`:
      have hpw_zero : ∀ᵐ p ∂Γ₂,
          Tendsto (fun N : ℕ ↦ lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA p.1)) (PA p.1 p.2)) atTop (𝓝 0) := by
        have hsing_Γ : ∀ᵐ p ∂Γ₂, p.2 ∈ sing p.1 K := ae_restrict_of_ae fam.hsing
        have hmem_q2 : ∀ᵐ p ∂Γ₂, p.2 ∈ cube m q₂ :=
          (ae_restrict_mem (hSq_m q₂)).mono fun p hp ↦ hp.2.2
        filter_upwards [hsing_Γ, hmem_q2] with p hsing hpq2
        -- Show `PA p.1 '' (K ∩ closure (cube m q₁))` is compact and does not contain `PA p.1 p.2`:
        have hdisj_x : ∀ z ∈ closure (cube m q₁), z ≠ p.2 := by
          intro z hz heq
          have hpq2' : z ∈ cube m q₂ := heq.symm ▸ hpq2
          have hcl_coord : ∀ (a : Fin 4), (q₁.1 a : ℝ) / (2 : ℝ) ^ m ≤ z.1 a ∧ z.1 a ≤ ((q₁.1 a : ℝ) + 1) / (2 : ℝ) ^ m := by
            intro a
            have hsub_a : cube m q₁ ⊆ {w : Z 4 2 | (q₁.1 a : ℝ) / (2 : ℝ) ^ m ≤ w.1 a ∧ w.1 a ≤ ((q₁.1 a : ℝ) + 1) / (2 : ℝ) ^ m} := by
              intro w hw
              have hf : ⌊(2 : ℝ) ^ m * w.1 a⌋ = q₁.1 a := congrFun (congrArg Prod.fst hw) a
              have h1 := Int.floor_le ((2 : ℝ) ^ m * w.1 a)
              have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ m * w.1 a)
              rw [hf] at h1 h2
              exact ⟨(div_le_iff₀' (by positivity)).mpr h1, (le_div_iff₀' (by positivity)).mpr h2.le⟩
            have hcl_a : IsClosed {w : Z 4 2 | (q₁.1 a : ℝ) / (2 : ℝ) ^ m ≤ w.1 a ∧ w.1 a ≤ ((q₁.1 a : ℝ) + 1) / (2 : ℝ) ^ m} :=
              (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ a).comp continuous_fst)).inter
                (isClosed_le ((PiLp.continuous_apply 2 _ a).comp continuous_fst) continuous_const)
            exact closure_minimal hsub_a hcl_a hz
          have hcl_coord2 : ∀ (b : Fin 2), (q₁.2 b : ℝ) / (2 : ℝ) ^ m ≤ z.2 b ∧ z.2 b ≤ ((q₁.2 b : ℝ) + 1) / (2 : ℝ) ^ m := by
            intro b
            have hsub_b : cube m q₁ ⊆ {w : Z 4 2 | (q₁.2 b : ℝ) / (2 : ℝ) ^ m ≤ w.2 b ∧ w.2 b ≤ ((q₁.2 b : ℝ) + 1) / (2 : ℝ) ^ m} := by
              intro w hw
              have hf : ⌊(2 : ℝ) ^ m * w.2 b⌋ = q₁.2 b := congrFun (congrArg Prod.snd hw) b
              have h1 := Int.floor_le ((2 : ℝ) ^ m * w.2 b)
              have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ m * w.2 b)
              rw [hf] at h1 h2
              exact ⟨(div_le_iff₀' (by positivity)).mpr h1, (le_div_iff₀' (by positivity)).mpr h2.le⟩
            have hcl_b : IsClosed {w : Z 4 2 | (q₁.2 b : ℝ) / (2 : ℝ) ^ m ≤ w.2 b ∧ w.2 b ≤ ((q₁.2 b : ℝ) + 1) / (2 : ℝ) ^ m} :=
              (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ b).comp continuous_snd)).inter
                (isClosed_le ((PiLp.continuous_apply 2 _ b).comp continuous_snd) continuous_const)
            exact closure_minimal hsub_b hcl_b hz
          apply hnotnb; constructor
          · intro a
            have h1 := hcl_coord a
            have hf2 : ⌊(2 : ℝ) ^ m * z.1 a⌋ = q₂.1 a := congrFun (congrArg Prod.fst hpq2') a
            have h2a := Int.floor_le ((2 : ℝ) ^ m * z.1 a)
            have h2b := Int.lt_floor_add_one ((2 : ℝ) ^ m * z.1 a)
            rw [hf2] at h2a h2b
            have hlo : (q₁.1 a : ℝ) ≤ (2 : ℝ) ^ m * z.1 a := (div_le_iff₀' (by positivity)).mp h1.1
            have hhi : (2 : ℝ) ^ m * z.1 a ≤ (q₁.1 a : ℝ) + 1 := (le_div_iff₀' (by positivity)).mp h1.2
            have hi1 : (q₂.1 a : ℝ) < (q₁.1 a : ℝ) + 2 := by linarith
            have hi2 : (q₁.1 a : ℝ) < (q₂.1 a : ℝ) + 2 := by linarith
            have h1z : q₂.1 a < q₁.1 a + 2 := by exact_mod_cast hi1
            have h2z : q₁.1 a < q₂.1 a + 2 := by exact_mod_cast hi2
            rw [abs_le]; omega
          · intro b
            have h1 := hcl_coord2 b
            have hf2 : ⌊(2 : ℝ) ^ m * z.2 b⌋ = q₂.2 b := congrFun (congrArg Prod.snd hpq2') b
            have h2a := Int.floor_le ((2 : ℝ) ^ m * z.2 b)
            have h2b := Int.lt_floor_add_one ((2 : ℝ) ^ m * z.2 b)
            rw [hf2] at h2a h2b
            have hlo : (q₁.2 b : ℝ) ≤ (2 : ℝ) ^ m * z.2 b := (div_le_iff₀' (by positivity)).mp h1.1
            have hhi : (2 : ℝ) ^ m * z.2 b ≤ (q₁.2 b : ℝ) + 1 := (le_div_iff₀' (by positivity)).mp h1.2
            have hi1 : (q₂.2 b : ℝ) < (q₁.2 b : ℝ) + 2 := by linarith
            have hi2 : (q₁.2 b : ℝ) < (q₂.2 b : ℝ) + 2 := by linarith
            have h1z : q₂.2 b < q₁.2 b + 2 := by exact_mod_cast hi1
            have h2z : q₁.2 b < q₂.2 b + 2 := by exact_mod_cast hi2
            rw [abs_le]; omega
        have hPA_cont : Continuous (PA p.1) := by
          unfold PA; refine continuous_snd.sub ?_
          change Continuous fun x : Z 4 2 ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ l : Fin 4, p.1 i l * x.1 l)
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_finset_sum_r _ _ fun l _ ↦ ?_)
          exact continuous_const.mul ((PiLp.continuous_apply 2 _ l).comp continuous_fst)
        have hcomp_im : IsCompact (PA p.1 '' (K ∩ closure (cube m q₁))) :=
          (fam.hK.inter_right isClosed_closure).image hPA_cont
        have hnot_mem : PA p.1 p.2 ∉ PA p.1 '' (K ∩ closure (cube m q₁)) := by
          rintro ⟨z, ⟨hzK, hzcl⟩, hzeq⟩
          exact hdisj_x z hzcl (hsing.2 z hzK hzeq)
        obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hcomp_im.isClosed.isOpen_compl (PA p.1 p.2) hnot_mem
        have hzero_ball : ((ρq q₁).map (PA p.1)) (Metric.ball (PA p.1 p.2) δ) = 0 := by
          rw [Measure.map_apply hPA_cont.measurable Metric.isOpen_ball.measurableSet]
          dsimp [ρq]; rw [Measure.restrict_apply (hPA_cont.measurable Metric.isOpen_ball.measurableSet)]
          refine measure_mono_null (t := Kᶜ) (fun z hz ↦ show z ∉ K from fun hzK ↦ ?_) hμ'_suppK
          exact hball_sub hz.1 ⟨z, ⟨hzK, subset_closure hz.2⟩, rfl⟩
        exact lowPass_tendsto_zero_of_disjoint ((ρq q₁).map (PA p.1)) (PA p.1 p.2) hδ hzero_ball
      have hdom : ∀ N : ℕ, ∀ᵐ p ∂Γ₂,
          ‖lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA p.1)) (PA p.1 p.2)‖ ≤ G p := fun N ↦ by
        filter_upwards [hG_ae_fin] with p hpfin
        rw [Real.norm_eq_abs]
        have hle_en : ENNReal.ofReal |lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA p.1)) (PA p.1 p.2)| ≤ G_en p := by
          have htele := lowPass_sub_eq_sum_annularField (ρq q₁) p.1 (PA p.1 p.2) (Nat.zero_le N)
          have hrew : lowPass ((2 : ℝ)⁻¹ ^ N) ((ρq q₁).map (PA p.1)) (PA p.1 p.2) =
              lowPass 1 ((ρq q₁).map (PA p.1)) (PA p.1 p.2) +
              ∑ j ∈ Finset.Ico 0 N, annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) p.1 (PA p.1 p.2) := by
            have h0 : ((2 : ℝ)⁻¹ ^ 0 : ℝ) = 1 := pow_zero _
            rw [h0] at htele
            exact eq_add_of_sub_eq' htele
          rw [hrew]
          have habs : |lowPass 1 ((ρq q₁).map (PA p.1)) (PA p.1 p.2) +
              ∑ j ∈ Finset.Ico 0 N, annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) p.1 (PA p.1 p.2)| ≤
              |lowPass 1 ((ρq q₁).map (PA p.1)) (PA p.1 p.2)| +
              ∑ j ∈ Finset.Ico 0 N, |annularField ((2 : ℝ)⁻¹ ^ (j + 1)) (ρq q₁) p.1 (PA p.1 p.2)| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
          refine (ENNReal.ofReal_le_ofReal habs).trans ?_
          rw [ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
          exact add_le_add le_rfl (ENNReal.sum_le_tsum (Finset.Ico 0 N))
        have hto := ENNReal.toReal_mono hpfin hle_en
        rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hto
      change Tendsto (fun N : ℕ ↦ Ipair q₁ q₂ N) atTop (𝓝 0)
      simp_rw [hIpair_eq]
      have hlim := tendsto_integral_of_dominated_convergence G
        (fun N ↦ ((continuous_lowPass_joint (ρq q₁) (t := (2 : ℝ)⁻¹ ^ N) (by positivity)).comp hPA_c).aestronglyMeasurable)
        hG_int hdom hpw_zero
      simpa using hlim
    -- Combine finite sum of non-neighbors tending to 0 with neighbor bound `< η / 2`:
    have hnon_sum : Tendsto (fun N : ℕ ↦
        ∑ p ∈ (Cubes ×ˢ Cubes).filter (fun p ↦ ¬ IsNb p.1 p.2), Ipair p.1 p.2 N) atTop (𝓝 0) := by
      have h1 : ∀ s : Finset (((Fin 4 → ℤ) × (Fin 2 → ℤ)) × ((Fin 4 → ℤ) × (Fin 2 → ℤ))),
          (∀ p ∈ s, Tendsto (Ipair p.1 p.2) atTop (𝓝 0)) →
          Tendsto (fun N : ℕ ↦ ∑ p ∈ s, Ipair p.1 p.2 N) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert p s hp ih =>
          intro hall
          have hEq : (fun N ↦ ∑ q ∈ insert p s, Ipair q.1 q.2 N) =
              fun N ↦ Ipair p.1 p.2 N + ∑ q ∈ s, Ipair q.1 q.2 N := by
            ext N; exact Finset.sum_insert hp
          rw [hEq]
          have hadd := (hall p (Finset.mem_insert_self _ _)).add
            (ih fun q hq ↦ hall q (Finset.mem_insert_of_mem hq))
          rwa [add_zero] at hadd
      exact h1 _ fun p hp ↦ hnon_nb_zero p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        p.2 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hnon_sum) (η / 2) (by positivity)
    refine ⟨max m N₁, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, hI_split N]
    have hpart : ∑ q₁ ∈ Cubes, ∑ q₂ ∈ Cubes, Ipair q₁ q₂ N =
        (∑ p ∈ (Cubes ×ˢ Cubes).filter (fun p ↦ IsNb p.1 p.2), Ipair p.1 p.2 N) +
        (∑ p ∈ (Cubes ×ˢ Cubes).filter (fun p ↦ ¬ IsNb p.1 p.2), Ipair p.1 p.2 N) := by
      rw [← Finset.sum_product', Finset.sum_filter_add_sum_filter_not]
    rw [hpart]
    have h2 := hN₁ N ((le_max_right m N₁).trans hN)
    rw [Real.dist_eq, sub_zero] at h2
    exact (abs_add_le _ _).trans_lt (by linarith [hnb_bound N ((le_max_left m N₁).trans hN)])
  -- Step C: Let `N → ∞` in `|I N₀| ≤ |I N - I N₀| + |I N|`:
  have hle_lim : ∀ ε > (0 : ℝ), |I N₀| ≤ C_tail * ((2 : ℝ)⁻¹ ^ N₀) ^ ω + ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hI_zero) ε hε
    set N := max N₀ N₁
    have h1 := hdiff_N N (le_max_left _ _)
    have h2 := hN₁ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero] at h2
    have htri : |I N₀| ≤ |I N - I N₀| + |I N| := by
      have := abs_sub_le (I N₀) (I N) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at this; exact this
    linarith
  change |I N₀| ≤ C_tail * ((2 : ℝ)⁻¹ ^ N₀) ^ ω
  by_contra hgt; push Not at hgt
  set δ := |I N₀| - C_tail * ((2 : ℝ)⁻¹ ^ N₀) ^ ω
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hhalf := hle_lim (δ / 2) (by positivity)
  dsimp only [δ] at hhalf
  linarith

end CodimTwo.AnnularMatching
