-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.AnnularMatching_Vanish
public import SingletonRect.MatchStep9b_Helpers

/-!
# Shared Annular Matching — Part 2: Record Pairing, Monotone Slicing, and Bootstrap

Proves `annular_matching_of_decay`: given ANY `AnnularDecayAt s ω` (`3 < s < 4`, `ω > 0`) and any
`fam : SingletonFamily 4 s K`, at `jointLaw`-a.e. `(A, x)`:
1. `J := lowerDyadicExp (fun j ↦ massQ fam.σ j x * massP fam.σ j A x) ≥ 2 * s`, and
2. `R := lowerDyadicExp (fun j ↦ massQ fam.σ j x * massP fam.σ j A x / massF fam.σ j A x) ≥ min (J / 2) 4`.

Shared engine for BOTH:
- **Part V (`KakangMatching`):** `s = 3.4995`, `ω = 0.0003` (from `lemma_kakang_annulus` + `KakeyaMaximal3D`)
  -> closes **Theorem 1.5(b)**.
- **Part III (`PrelimMatching`):** `3.5 < s ≤ 3.5075`, `ω = (s - 3.5) / 20` (from `prelim_annulus_decay`,
  Kakeya-free) -> closes **Theorem 1.4(b)**.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical

namespace CodimTwo.AnnularMatching

open KPlane SingletonRect SingletonRect.MatchHelpers CodimTwo CodimTwo.Kakeya

/-! ### Part 1: Fixed-Record Pairing from Annular Decay (`annular_pairing_on_record`) -/

private lemma exp_tail_poly_bound {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    u ^ k * Real.exp (-u) ≤ (k.factorial : ℝ) := by
  have h1 : u ^ k / (k.factorial : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu k
  have h2 : u ^ k ≤ (k.factorial : ℝ) * Real.exp u :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1 |>.trans (le_of_eq (mul_comm _ _))
  calc u ^ k * Real.exp (-u) ≤ ((k.factorial : ℝ) * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = (k.factorial : ℝ) * (Real.exp u * Real.exp (-u)) := by ring
    _ = (k.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

set_option maxHeartbeats 1200000 in
/-- **Fixed-Record Annular Pairing Theorem (`annular_pairing_on_record`):**
Given `3 < s < 4`, `ω > 0`, `hDec : AnnularDecayAt s ω`, `fam : SingletonFamily 4 s K`,
`4 < j_exp < 8`, and `0 < ε < 1 / 20`, chooses `L ≥ 2` and constants `C_up1, C_up2 > 0` such that
on ANY measurable record `S` with bin-top bounds `Q_top, P_top` on `0 ≤ i ≤ L * n` (`n ≥ 1`):
`∫⁻ A in box, ∫⁻ x, q'_n p'_n / f_n ∂σ'_A ≤ ofReal (C_up1 * √C_rec * m * r^(j_exp/2 - ε) + C_up2 * r^5)`. -/
theorem annular_pairing_on_record {s ω : ℝ} (hs3 : 3 < s) (hs4 : s < 4) (hω : 0 < ω)
    (hDec : AnnularDecayAt s ω)
    {K : Set (Z 4 2)} (fam : SingletonFamily 4 s K)
    {j_exp ε : ℝ} (hj4 : 4 < j_exp) (hj8 : j_exp < 8) (hε0 : 0 < ε) (hε_small : ε < 1 / 20) :
    ∃ (L : ℕ), 2 ≤ L ∧ ∃ C_up1 > (0 : ℝ), ∃ C_up2 > (0 : ℝ),
      ∀ (S : Set (Mat 4 2 × Z 4 2)), MeasurableSet S →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ {C_rec : ℝ}, 1 ≤ C_rec →
        ∀ (Q_top P_top : ℕ → ℝ),
          (∀ i ≤ L * n, 0 ≤ Q_top i ∧ 0 ≤ P_top i) →
          (let μ' : Measure (Z 4 2) := ((@jointLaw 4 2 fam.σ fam.hSFin).restrict S).map Prod.snd
           let r : ℝ := (2 : ℝ)⁻¹ ^ n
           (∀ i ≤ L * n, ∀ q, μ' (cube i q) ≤ ENNReal.ofReal (Q_top i)) ∧
           (∀ A ∈ box 4 2 fam.b, ∀ i ≤ L * n, ∀ r_out,
             ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A) (outputCube i r_out) ≤
               ENNReal.ofReal (P_top i)) ∧
           (∀ i ≤ L * n, Q_top i * P_top i ≤ C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp)) →
          let μ' : Measure (Z 4 2) := ((@jointLaw 4 2 fam.σ fam.hSFin).restrict S).map Prod.snd
          ∫⁻ A in box 4 2 fam.b,
            ∫⁻ x, μ' (cube n (cell n x)) *
                (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) (outputCube n (outputCell n (PA A x))) /
                fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' S)) ∂volume ≤
            ENNReal.ofReal (C_up1 * Real.sqrt C_rec * (μ' univ).toReal * ((2 : ℝ)⁻¹ ^ n) ^ (j_exp / 2 - ε) +
              C_up2 * ((2 : ℝ)⁻¹ ^ n) ^ (5 : ℝ)) := by
  let _ : IsSFiniteKernel fam.σ := fam.hSFin
  haveI := isFiniteMeasure_spatialAvg fam
  haveI := isFiniteMeasure_jointLaw fam
  obtain ⟨C_tail, hCtail, hTail⟩ := singleton_lowPass_tail_bound hs3 hs4 hω hDec fam
  obtain ⟨C_src, hCsrc, hSrc⟩ := source_annulus_fourier_bound (k := 4) (by omega) fam.hb
  obtain ⟨C_out, hCout, hOut⟩ := output_ball_fourier_bound
  obtain ⟨N_K, hNK, hCovK⟩ := compact_unit_cube_cover fam.hK
  set L : ℕ := max 2 (Nat.ceil (10 / ω))
  have hL2 : 2 ≤ L := le_max_left _ _
  have hLω : (10 : ℝ) ≤ (L : ℝ) * ω := by
    have h1 : 10 / ω ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (10 / ω)))
    linarith [(div_le_iff₀ hω).mp h1]
  set C_diam : ℝ := (2 + fam.b * (4 : ℝ)) * (2 : ℝ) + 1
  have hCdiam1 : 1 ≤ C_diam := by dsimp [C_diam]; linarith [fam.hb]
  set Vbox : ℝ := (2 * fam.b) ^ (4 * 2)
  have hVbox : 0 < Vbox := pow_pos (mul_pos two_pos fam.hb) _
  have hq1 : (2 : ℝ) ^ (-(4 - j_exp / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq2 : (2 : ℝ) ^ (-(j_exp / 2 - 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set G1 : ℝ := 1 / (1 - (2 : ℝ) ^ (-(4 - j_exp / 2)))
  set G2 : ℝ := 1 / (1 - (2 : ℝ) ^ (-(j_exp / 2 - 2)))
  have hG1 : 0 < G1 := div_pos zero_lt_one (sub_pos.mpr hq1)
  have hG2 : 0 < G2 := div_pos zero_lt_one (sub_pos.mpr hq2)
  set C_ball0 : ℝ := Real.sqrt ((Vbox * 4 * N_K) * C_out)
  set C_ann : ℝ := Real.sqrt (C_src * C_out)
  set C_pref : ℝ := Real.exp (1 / 2) * (2 * Real.pi * C_diam ^ 2)
  set C_fourier : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) *
    (C_diam ^ 2 * C_ball0 + 4 * C_diam ^ 2 * C_ann * G1 + 2 * C_ann * G2)
  set m_max : ℝ := (spatialAvg fam.σ univ).toReal + 1
  set C_gauss_tail : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) * (64 * 5040 * 4 * m_max ^ 2)
  set C_up1 : ℝ := C_pref * C_fourier + 1
  set C_up2 : ℝ := C_pref * (C_gauss_tail + C_tail) + 1
  refine ⟨L, hL2, C_up1, by positivity, C_up2, by positivity,
    fun S hS n hn1 C_rec hCrec Q_top P_top hQP_nn ⟨hQ_bd, hP_bd, hQP_prod⟩ ↦ ?_⟩
  set μ' : Measure (Z 4 2) := ((@jointLaw 4 2 fam.σ fam.hSFin).restrict S).map Prod.snd
  haveI : IsFiniteMeasure μ' := ⟨by
    dsimp [μ']
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  let ν'_A : Mat 4 2 → Measure (E 2) := fun A ↦ ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)
  haveI : ∀ A, IsFiniteMeasure ((fam.σ A).restrict (Prod.mk A ⁻¹' S)) := fun A ↦ ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans_lt ((fam.hmass A).trans_lt ENNReal.ofReal_lt_top)⟩
  haveI : ∀ A, IsFiniteMeasure (ν'_A A) := fun A ↦ Measure.isFiniteMeasure_map _ _
  set m_tot : ℝ := (μ' univ).toReal
  have hm_tot_nn : 0 ≤ m_tot := ENNReal.toReal_nonneg
  set r : ℝ := (2 : ℝ)⁻¹ ^ n
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  set σ_r : ℝ := C_diam * r
  have hσ_r : 0 < σ_r := by positivity
  set N₀ : ℕ := L * n
  have hN₀1 : 1 ≤ N₀ := Nat.mul_pos (by omega) hn1
  set t_L : ℝ := (2 : ℝ)⁻¹ ^ N₀
  have htL_pos : 0 < t_L := by positivity
  have hbox_meas : MeasurableSet (box 4 2 fam.b) := by
    have hEq : box 4 2 fam.b = ⋂ (i : Fin 2) (l : Fin 4), {A : Mat 4 2 | |A i l| ≤ fam.b} := by ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      (isClosed_le (continuous_abs.comp ((continuous_apply l).comp (continuous_apply i))) continuous_const).measurableSet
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
  have hm_le_max : m_tot ≤ m_max := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) (hμ'_le_avg univ)
    dsimp [m_tot, m_max]; linarith
  have hμ'_suppK : μ' Kᶜ = 0 := by
    refine le_antisymm ((hμ'_le_avg Kᶜ).trans ?_) zero_le
    unfold spatialAvg
    rw [Measure.bind_apply fam.hK.isClosed.measurableSet.compl fam.σ.measurable.aemeasurable]
    exact le_of_eq ((lintegral_eq_zero_iff (Kernel.measurable_coe fam.σ fam.hK.isClosed.measurableSet.compl)).mpr
      (ae_of_all _ fun A ↦ fam.hsupp A))
  have hm_le_NQ0 : m_tot ≤ N_K * Q_top 0 := by
    have hcov := hCovK μ' hμ'_suppK (hQP_nn 0 (Nat.zero_le _)).1 (hQ_bd 0 (Nat.zero_le _))
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcov
    rwa [ENNReal.toReal_ofReal (mul_nonneg hNK.le (hQP_nn 0 (Nat.zero_le _)).1)] at h1
  have hν'_int_mass : ∫⁻ A in box 4 2 fam.b, ν'_A A univ ∂volume = μ' univ := by
    have hEq_all : ∫⁻ A : Mat 4 2, ν'_A A univ ∂volume = μ' univ := by
      have hEq : (fun A : Mat 4 2 ↦ ν'_A A univ) = fun A ↦ fam.σ A (Prod.mk A ⁻¹' S) := by
        ext A; dsimp [ν'_A]
        have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      rw [hEq]; dsimp [μ']
      rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, jointLaw, Measure.compProd_apply hS]
    rw [← hEq_all, ← lintegral_indicator hbox_meas]
    refine lintegral_congr fun A ↦ ?_
    by_cases hA : A ∈ box 4 2 fam.b
    · rw [indicator_of_mem hA]
    · rw [indicator_of_notMem hA]; dsimp [ν'_A]; rw [fam.hzero A hA, Measure.restrict_zero, Measure.map_zero]; simp
  have hgE_eq_all : ∀ A : Mat 4 2,
      ∫⁻ x', ∫⁻ y, ENNReal.ofReal (Real.exp (-‖PA A x' - y‖ ^ 2 / (2 * σ_r ^ 2))) ∂(ν'_A A) ∂μ' =
        ENNReal.ofReal (gE σ_r (μ'.map (PA A)) (ν'_A A)) := fun A ↦ by
    have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
    haveI : IsFiniteMeasure (μ'.map (PA A)) := Measure.isFiniteMeasure_map _ _
    have h1 : ∀ x : E 2, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * σ_r ^ 2))) ∂(ν'_A A) =
        ENNReal.ofReal (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂(ν'_A A)) := fun x ↦ by
      have hi : Integrable (fun y : E 2 ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ_r ^ 2))) (ν'_A A) :=
        (integrable_const (1 : ℝ)).mono' (Real.continuous_exp.comp
          ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm
    have h2 : Integrable (fun x : E 2 ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂(ν'_A A)) (μ'.map (PA A)) := by
      have hc : Continuous fun p : E 2 × E 2 ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ_r ^ 2)) :=
        Real.continuous_exp.comp ((((continuous_fst.sub continuous_snd).norm.pow 2).neg).div_const _)
      refine (integrable_const ((ν'_A A univ).toReal)).mono' (hc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
      calc ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂(ν'_A A)
          ≤ ∫ _y, (1 : ℝ) ∂(ν'_A A) := integral_mono
            ((integrable_const (1 : ℝ)).mono' (Real.continuous_exp.comp
              ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)).aestronglyMeasurable
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
                exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
            (integrable_const 1) fun y ↦ Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        _ = (ν'_A A univ).toReal := by rw [integral_const, smul_eq_mul, mul_one, Measure.real_def]
    unfold gE
    rw [ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    simp_rw [← h1]
    exact (lintegral_map (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
      ((((continuous_fst.sub continuous_snd).norm.pow 2).neg).div_const _)).measurable)) hPA_m).symm
  -- Step 1: Positive comparison at each `A ∈ box 4 2 b`:
  have hpos_A : ∀ A ∈ box 4 2 fam.b,
      ∫⁻ x, μ' (cube n (cell n x)) * ν'_A A (outputCube n (outputCell n (PA A x))) /
          fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' S)) ≤
      ENNReal.ofReal (Real.exp (1 / 2) * (2 * Real.pi * σ_r ^ 2)) *
        ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A)) := by
    intro A hA
    have hK_m : Measurable fun w : E 2 ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * σ_r ^ 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((continuous_norm.pow 2).neg.div_const (2 * σ_r ^ 2)).measurable)
    have hK_lb : ∀ w : E 2, ‖w‖ ≤ ((2 + fam.b * (4 : ℝ)) * (2 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n →
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) ≤ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * σ_r ^ 2))) := by
      intro w hw
      apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
      have hsq : ‖w‖ ^ 2 ≤ σ_r ^ 2 := pow_le_pow_left₀ (norm_nonneg w) (by simpa [σ_r, C_diam, r] using hw) 2
      have hdiv : ‖w‖ ^ 2 / (2 * σ_r ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [show -‖w‖ ^ 2 / (2 * σ_r ^ 2) = -(‖w‖ ^ 2 / (2 * σ_r ^ 2)) by ring]
      linarith
    have hcomp := positive_comparison_fixed_A (k := 4) (m := 2) fam.hb.le hA n
      μ' (fam.σ A) ((fam.σ A).restrict (Prod.mk A ⁻¹' S)) Measure.restrict_le_self _ hK_m hK_lb
    have hcomp' : ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) *
        ∫⁻ x, μ' (cube n (cell n x)) * ν'_A A (outputCube n (outputCell n (PA A x))) /
          fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' S)) ≤
        ENNReal.ofReal (gE σ_r (μ'.map (PA A)) (ν'_A A)) := hgE_eq_all A ▸ hcomp
    have hmul_inv : ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    have hgE_nn : 0 ≤ gE σ_r (μ'.map (PA A)) (ν'_A A) := by
      unfold gE; exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _
    calc _ = ENNReal.ofReal (Real.exp (1 / 2)) * (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) * _) := by
          rw [← mul_assoc, hmul_inv, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (gE σ_r (μ'.map (PA A)) (ν'_A A)) :=
          mul_le_mul_right hcomp' _
      _ = ENNReal.ofReal (Real.exp (1 / 2) * (2 * Real.pi * σ_r ^ 2)) *
            ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [Real.pi_pos.ne', hσ_r.ne']
  -- Step 2: Express `(2π σ_r²)⁻¹ * gE σ_r - ∫ lowPass t_L` via 2D Fourier transform!
  have hdiff_A : ∀ A ∈ box 4 2 fam.b,
      (2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A) -
        ∫ y : E 2, lowPass t_L (μ'.map (PA A)) y ∂(ν'_A A) ≤
      (2 * Real.pi) ^ (-(2 : ℝ)) *
        (∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ *
          |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - cutoff (t_L • ξ)|) ∂volume).toReal := by
    intro A _
    haveI : IsFiniteMeasure (μ'.map (PA A)) := Measure.isFiniteMeasure_map _ _
    have hJ_eq : (2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A) =
        (2 * Real.pi) ^ (-(2 : ℝ)) *
          ∫ ξ : E 2, Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) *
            (charFun (μ'.map (PA A)) ξ * starRingEnd ℂ (charFun (ν'_A A) ξ)).re ∂volume := by
      have hJf := congr_arg Complex.re (KPlane.J_eq_fourier (μ'.map (PA A)) (ν'_A A) hσ_r)
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hJf
      have hintC : Integrable (fun ξ : E 2 ↦ charFun (μ'.map (PA A)) ξ * starRingEnd ℂ (charFun (ν'_A A) ξ) *
          (Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)) volume := by
        have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 2)
          (b := ((σ_r ^ 2 / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm.const_mul
          (((μ'.map (PA A)) univ).toReal * (ν'_A A univ).toReal)
        refine hg.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
        · exact (((continuous_charFun (μ := μ'.map (PA A))).mul
            (Complex.continuous_conj.comp (continuous_charFun (μ := ν'_A A)))).mul
            (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
              (((continuous_const.mul (continuous_norm.pow 2)).neg).div_const 2)))).aestronglyMeasurable
        · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
          have e : -((σ_r ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ) =
              ((-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
          have he : ‖Complex.exp (-((σ_r ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ))‖ =
              Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) := by
            rw [e, Complex.norm_exp, Complex.ofReal_re]
          rw [he]
          have h1 := norm_charFun_le_toReal' (μ'.map (PA A)) ξ
          have h2 := norm_charFun_le_toReal' (ν'_A A) ξ
          have hprod : ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ ≤
              ((μ'.map (PA A)) univ).toReal * (ν'_A A univ).toReal :=
            mul_le_mul h1 h2 (norm_nonneg _) ENNReal.toReal_nonneg
          exact mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
      have hre_comm := Complex.reCLM.integral_comp_comm hintC
      simp only [Complex.reCLM_apply] at hre_comm
      rw [← hre_comm] at hJf
      have hrew_J : (2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A) =
          (2 * Real.pi) ^ (-(1 : ℝ)) * KPlane.J σ_r (μ'.map (PA A)) (ν'_A A) := by
        unfold KPlane.J
        rw [Real.rpow_neg_one, Real.rpow_neg hσ_r.le, Real.rpow_natCast]
        field_simp [Real.pi_pos.ne', hσ_r.ne']
      rw [hrew_J, hJf, ← mul_assoc]
      have hpi_eq : (2 * Real.pi) ^ (-(1 : ℝ)) * (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      rw [hpi_eq]
      congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
    have hLP_eq := integral_lowPass_eq_fourier μ' (ν'_A A) A htL_pos
    rw [hJ_eq, hLP_eq, ← mul_sub]
    have hint1 : Integrable (fun ξ : E 2 ↦ Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) *
        (charFun (μ'.map (PA A)) ξ * starRingEnd ℂ (charFun (ν'_A A) ξ)).re) volume := by
      have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 2)
        (b := ((σ_r ^ 2 / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm.const_mul
        (((μ'.map (PA A)) univ).toReal * (ν'_A A univ).toReal)
      refine hg.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact ((Real.continuous_exp.comp (((continuous_const.mul (continuous_norm.pow 2)).neg).div_const 2)).mul
          (Complex.continuous_re.comp ((continuous_charFun (μ := μ'.map (PA A))).mul
            (Complex.continuous_conj.comp (continuous_charFun (μ := ν'_A A)))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        have e : -((σ_r ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ) =
            ((-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
        have he : ‖Complex.exp (-((σ_r ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ))‖ =
            Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) := by rw [e, Complex.norm_exp, Complex.ofReal_re]
        rw [he]
        have hre : |(charFun (μ'.map (PA A)) ξ * starRingEnd ℂ (charFun (ν'_A A) ξ)).re| ≤
            ((μ'.map (PA A)) univ).toReal * (ν'_A A univ).toReal := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (norm_charFun_le_toReal' _ _) (norm_charFun_le_toReal' _ _) (norm_nonneg _) ENNReal.toReal_nonneg
        nlinarith [Real.exp_nonneg (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)]
    have hint2 : Integrable (fun ξ : E 2 ↦ cutoff (t_L • ξ) *
        (charFun (μ'.map (PA A)) ξ * starRingEnd ℂ (charFun (ν'_A A) ξ)).re) volume := by
      refine ((cutoff_integrable_2 htL_pos).const_mul (((μ'.map (PA A)) univ).toReal * (ν'_A A univ).toReal)).mono'
        ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact ((cutoff_continuous_2.comp (continuous_const_smul t_L)).mul
          (Complex.continuous_re.comp ((continuous_charFun (μ := μ'.map (PA A))).mul
            (Complex.continuous_conj.comp (continuous_charFun (μ := ν'_A A)))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg_2 _)]
        have hre : |(charFun (μ'.map (PA A)) ξ * starRingEnd ℂ (charFun (ν'_A A) ξ)).re| ≤
            ((μ'.map (PA A)) univ).toReal * (ν'_A A univ).toReal := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (norm_charFun_le_toReal' _ _) (norm_charFun_le_toReal' _ _) (norm_nonneg _) ENNReal.toReal_nonneg
        nlinarith [cutoff_nonneg_2 (t_L • ξ)]
    rw [← integral_sub hint1 hint2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdom_int : Integrable (fun ξ : E 2 ↦ ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ *
        |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - cutoff (t_L • ξ)|) volume := by
      have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 2)
        (b := ((σ_r ^ 2 / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
      have hsum := (h1.add (cutoff_integrable_2 htL_pos)).const_mul (((μ'.map (PA A)) univ).toReal * (ν'_A A univ).toReal)
      refine hsum.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact ((((continuous_charFun (μ := μ'.map (PA A))).norm.mul
          (continuous_charFun (μ := ν'_A A)).norm).mul
          ((Real.continuous_exp.comp (((continuous_const.mul (continuous_norm.pow 2)).neg).div_const 2)).sub
            (cutoff_continuous_2.comp (continuous_const_smul t_L))).abs)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        dsimp only [Pi.add_apply]
        have e : -((σ_r ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ) =
            ((-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
        have he : ‖Complex.exp (-((σ_r ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ))‖ =
            Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) := by rw [e, Complex.norm_exp, Complex.ofReal_re]
        rw [he]
        have habs : |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - cutoff (t_L • ξ)| ≤
            Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) + cutoff (t_L • ξ) := by
          rw [abs_le]; constructor <;> linarith [Real.exp_nonneg (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2), cutoff_nonneg_2 (t_L • ξ)]
        have hcf : ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ ≤
            ((μ'.map (PA A)) univ).toReal * (ν'_A A univ).toReal :=
          mul_le_mul (norm_charFun_le_toReal' _ _) (norm_charFun_le_toReal' _ _) (norm_nonneg _) ENNReal.toReal_nonneg
        calc _ ≤ (((μ'.map (PA A)) univ).toReal * (ν'_A A univ).toReal) *
              (Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) + cutoff (t_L • ξ)) := mul_le_mul hcf habs (abs_nonneg _) (by positivity)
          _ = _ := by rfl
    have hle_int : ∫ ξ : E 2, (Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) *
          (charFun (μ'.map (PA A)) ξ * starRingEnd ℂ (charFun (ν'_A A) ξ)).re -
        cutoff (t_L • ξ) * (charFun (μ'.map (PA A)) ξ * starRingEnd ℂ (charFun (ν'_A A) ξ)).re) ∂volume ≤
        ∫ ξ : E 2, ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ *
          |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - cutoff (t_L • ξ)| ∂volume := by
      refine integral_mono (hint1.sub hint2) hdom_int fun ξ ↦ ?_
      rw [← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])) (abs_nonneg _)
    refine hle_int.trans (le_of_eq ?_)
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
      ofReal_integral_eq_lintegral_ofReal hdom_int (ae_of_all _ fun _ ↦ by positivity)]
  -- Step 3: Bound the 2D Fourier difference integral over `box 4 2 fam.b × E 2`!
  have hcf_src_m : Measurable fun p : Mat 4 2 × E 2 ↦ ‖charFun (μ'.map (PA p.1)) p.2‖ :=
    meas_charFun_src_9b (k' := 3) μ'
  have hcf_out_m : Measurable fun p : Mat 4 2 × E 2 ↦ ‖charFun (ν'_A p.1) p.2‖ :=
    meas_charFun_out_9b (k' := 3) fam hS
  let Δ : E 2 → ℝ := fun ξ ↦ |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - cutoff (t_L • ξ)|
  have hΔ_m : Measurable Δ :=
    ((Real.continuous_exp.comp (((continuous_const.mul (continuous_norm.pow 2)).neg).div_const 2)).sub
      (cutoff_continuous_2.comp (continuous_const_smul t_L))).abs.measurable
  let Ann : ℕ → Set (E 2) := fun i ↦ {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}
  have hAnn_m : ∀ i, MeasurableSet (Ann i) := fun i ↦
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  -- (a) Ball `‖ξ‖ < 1`:
  have hBall :
      ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in {ξ : E 2 | ‖ξ‖ < 1},
        ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
      ENNReal.ofReal (C_diam ^ 2 * C_ball0 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε)) := by
    let μ2 := (volume.restrict (box 4 2 fam.b)).prod (volume.restrict {ξ : E 2 | ‖ξ‖ < 1})
    have hΔ_b : ∀ ξ : E 2, ‖ξ‖ < 1 → Δ ξ ≤ C_diam ^ 2 * r ^ 2 := by
      intro ξ hξ
      have htξ : ‖t_L • ξ‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg htL_pos.le]
        exact (mul_le_mul_of_nonneg_left hξ.le htL_pos.le).trans (by rw [mul_one]; exact pow_le_one₀ (by positivity) (by norm_num))
      dsimp [Δ]; rw [cutoff_eq_one_2 htξ]
      have h1 : |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp 0| ≤ σ_r ^ 2 * ‖ξ‖ ^ 2 / 2 := by
        rw [show -(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2 = -(σ_r ^ 2 * ‖ξ‖ ^ 2 / 2) by ring, show (0 : ℝ) = -0 by norm_num]
        have hab := abs_exp_neg_sub_exp_neg_le (by positivity : (0 : ℝ) ≤ σ_r ^ 2 * ‖ξ‖ ^ 2 / 2) le_rfl
        exact hab.trans ((min_le_right _ _).trans_eq (max_eq_left (by positivity)))
      rw [Real.exp_zero] at h1
      have hsq : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
      have hσ : σ_r ^ 2 = C_diam ^ 2 * r ^ 2 := by dsimp [σ_r]; rw [mul_pow]
      rw [hσ] at h1 ⊢
      have hmul : C_diam ^ 2 * r ^ 2 * ‖ξ‖ ^ 2 ≤ C_diam ^ 2 * r ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have hnn : 0 ≤ C_diam ^ 2 * r ^ 2 := by positivity
      linarith
    have hpull : ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in {ξ : E 2 | ‖ξ‖ < 1},
        ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
        ENNReal.ofReal (C_diam ^ 2 * r ^ 2) *
          ∫⁻ p : Mat 4 2 × E 2, ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ * ‖charFun (ν'_A p.1) p.2‖) ∂μ2 := by
      dsimp only [μ2]
      have hm_prod : Measurable fun p : Mat 4 2 × E 2 ↦ ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ * ‖charFun (ν'_A p.1) p.2‖) :=
        ENNReal.measurable_ofReal.comp (hcf_src_m.mul hcf_out_m)
      rw [lintegral_prod _ hm_prod.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hbox_meas fun A _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (isOpen_lt continuous_norm continuous_const).measurableSet fun ξ hξ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ
          ≤ ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * (C_diam ^ 2 * r ^ 2) :=
            mul_le_mul_of_nonneg_left (hΔ_b ξ hξ) (by positivity)
        _ = _ := by ring
    have hS0 : ∫⁻ p : Mat 4 2 × E 2, ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2) ∂μ2 ≤
        ENNReal.ofReal (Vbox * 4 * N_K * m_tot * Q_top 0) := by
      dsimp only [μ2]
      have hm_sq : Measurable fun p : Mat 4 2 × E 2 ↦ ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (hcf_src_m.pow_const 2)
      rw [lintegral_prod _ hm_sq.aemeasurable]
      have hpw : ∀ A ∈ box 4 2 fam.b, ∀ ξ ∈ {ξ : E 2 | ‖ξ‖ < 1},
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ ^ 2) ≤ ENNReal.ofReal (m_tot * (N_K * Q_top 0)) := by
        intro A _ ξ _
        apply ENNReal.ofReal_le_ofReal
        haveI : IsFiniteMeasure (μ'.map (PA A)) := Measure.isFiniteMeasure_map _ _
        have h1 : ‖charFun (μ'.map (PA A)) ξ‖ ≤ m_tot := by
          have h := norm_charFun_le_toReal' (μ'.map (PA A)) ξ
          have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          rwa [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ] at h
        rw [sq]; exact mul_le_mul h1 (h1.trans hm_le_NQ0) (norm_nonneg _) hm_tot_nn
      calc _ ≤ ∫⁻ _A in box 4 2 fam.b, ∫⁻ _ξ in {ξ : E 2 | ‖ξ‖ < 1},
              ENNReal.ofReal (m_tot * (N_K * Q_top 0)) ∂volume ∂volume :=
            setLIntegral_mono' hbox_meas fun A hA ↦
              setLIntegral_mono' (isOpen_lt continuous_norm continuous_const).measurableSet (hpw A hA)
        _ = ENNReal.ofReal (m_tot * (N_K * Q_top 0)) * volume {ξ : E 2 | ‖ξ‖ < 1} * volume (box 4 2 fam.b) := by
            rw [setLIntegral_const, setLIntegral_const, mul_assoc]
        _ ≤ ENNReal.ofReal (m_tot * (N_K * Q_top 0)) * ENNReal.ofReal 4 * ENNReal.ofReal Vbox := by
            rw [volume_box_match 4 2 fam.hb.le]
            have hvol1 : (volume : Measure (E 2)) {ξ : E 2 | ‖ξ‖ < 1} ≤ ENNReal.ofReal 4 := by
              have hsub : {ξ : E 2 | ‖ξ‖ < 1} ⊆ Metric.closedBall (0 : E 2) 1 := fun ξ hξ ↦ by
                rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.le
              exact (measure_mono hsub).trans (by simpa using volume_closedBall_E2_le (R := 1) zero_le_one)
            exact mul_le_mul_left (mul_le_mul_right hvol1 _) _
        _ = ENNReal.ofReal (Vbox * 4 * N_K * m_tot * Q_top 0) := by
            have hQ0 := (hQP_nn 0 (Nat.zero_le _)).1
            rw [← ENNReal.ofReal_mul (mul_nonneg hm_tot_nn (mul_nonneg hNK.le hQ0)),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hm_tot_nn (mul_nonneg hNK.le hQ0)) (by norm_num))]
            congr 1; ring
    have hO0 : ∫⁻ p : Mat 4 2 × E 2, ENNReal.ofReal (‖charFun (ν'_A p.1) p.2‖ ^ 2) ∂μ2 ≤
        ENNReal.ofReal (C_out * m_tot * P_top 0) := by
      dsimp only [μ2]
      have hm_sq : Measurable fun p : Mat 4 2 × E 2 ↦ ENNReal.ofReal (‖charFun (ν'_A p.1) p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (hcf_out_m.pow_const 2)
      rw [lintegral_prod _ hm_sq.aemeasurable]
      have hA_le : ∀ A ∈ box 4 2 fam.b,
          ∫⁻ ξ in {ξ : E 2 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (ν'_A A) ξ‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (C_out * P_top 0) * ν'_A A univ := by
        intro A hA
        have hsub : {ξ : E 2 | ‖ξ‖ < 1} ⊆ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (0 + 1)) := fun ξ hξ ↦ by
          have hξ' : ‖ξ‖ < 1 := hξ
          rw [Metric.mem_closedBall, dist_zero_right]; norm_num; linarith
        have ho := hOut (ν'_A A) 0 (hQP_nn 0 (Nat.zero_le _)).2 (hP_bd A hA 0 (Nat.zero_le _))
        refine (lintegral_mono_set hsub).trans (ho.trans (le_of_eq ?_))
        conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top (ν'_A A) univ)]
        rw [← ENNReal.ofReal_mul (mul_nonneg hCout.le (hQP_nn 0 (Nat.zero_le _)).2)]
        congr 1; norm_num; ring
      calc _ ≤ ∫⁻ A in box 4 2 fam.b, ENNReal.ofReal (C_out * P_top 0) * ν'_A A univ ∂volume :=
            setLIntegral_mono' hbox_meas hA_le
        _ = ENNReal.ofReal (C_out * P_top 0) * μ' univ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hν'_int_mass]
        _ = ENNReal.ofReal (C_out * m_tot * P_top 0) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ' univ),
              ← ENNReal.ofReal_mul (mul_nonneg hCout.le (hQP_nn 0 (Nat.zero_le _)).2)]
            congr 1; dsimp [m_tot]; ring
    have hcs := lintegral_mul_le_sqrt_mul_sqrt_9b hcf_src_m hcf_out_m (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (mul_nonneg (by positivity) (hQP_nn 0 (Nat.zero_le _)).1)
      (mul_nonneg (by positivity) (hQP_nn 0 (Nat.zero_le _)).2) hS0 hO0
    refine hpull.trans ((mul_le_mul_right hcs _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hprod0 : Q_top 0 * P_top 0 ≤ C_rec * r ^ (-2 * ε) := by simpa using hQP_prod 0 (Nat.zero_le _)
    have hsqrt_le : Real.sqrt ((Vbox * 4 * N_K * m_tot * Q_top 0) * (C_out * m_tot * P_top 0)) ≤
        C_ball0 * Real.sqrt C_rec * m_tot * r ^ (-ε) := by
      have h1 : (Vbox * 4 * N_K * m_tot * Q_top 0) * (C_out * m_tot * P_top 0) ≤
          ((Vbox * 4 * N_K) * C_out) * C_rec * m_tot ^ 2 * r ^ (-2 * ε) := by
        calc _ = ((Vbox * 4 * N_K) * C_out) * m_tot ^ 2 * (Q_top 0 * P_top 0) := by ring
          _ ≤ ((Vbox * 4 * N_K) * C_out) * m_tot ^ 2 * (C_rec * r ^ (-2 * ε)) := by gcongr
          _ = _ := by ring
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity) (r ^ (-2 * ε)), Real.sqrt_mul (by positivity) (m_tot ^ 2),
        Real.sqrt_mul (by positivity) C_rec, Real.sqrt_sq hm_tot_nn]
      have hr_sq : Real.sqrt (r ^ (-2 * ε)) = r ^ (-ε) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le]; congr 1; ring
      rw [hr_sq]
    have hr_exp : r ^ 2 * r ^ (-ε) ≤ r ^ (j_exp / 2 - 2 - ε) := by
      rw [← Real.rpow_two r, ← Real.rpow_add hr_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
    calc C_diam ^ 2 * r ^ 2 * Real.sqrt ((Vbox * 4 * N_K * m_tot * Q_top 0) * (C_out * m_tot * P_top 0))
        ≤ C_diam ^ 2 * r ^ 2 * (C_ball0 * Real.sqrt C_rec * m_tot * r ^ (-ε)) := by gcongr
      _ = C_diam ^ 2 * C_ball0 * Real.sqrt C_rec * m_tot * (r ^ 2 * r ^ (-ε)) := by ring
      _ ≤ _ := by gcongr
  -- (b) Single annulus `0 ≤ i ≤ N₀` Cauchy-Schwarz bound:
  have hAnn_cs : ∀ i : ℕ, i ≤ N₀ →
      ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
        ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖) ∂volume ∂volume ≤
      ENNReal.ofReal (C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2)) := by
    intro i hi
    let μ2 := (volume.restrict (box 4 2 fam.b)).prod (volume.restrict (Ann i))
    have hSi : ∫⁻ p : Mat 4 2 × E 2, ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2) ∂μ2 ≤
        ENNReal.ofReal (C_src * m_tot * ((2 : ℝ) ^ i) ^ 2 * Q_top i) := by
      dsimp only [μ2]
      have hm_sq : Measurable fun p : Mat 4 2 × E 2 ↦ ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (hcf_src_m.pow_const 2)
      rw [lintegral_prod _ hm_sq.aemeasurable]
      exact hSrc μ' i (hQP_nn i hi).1 (hQ_bd i hi)
    have hOi : ∫⁻ p : Mat 4 2 × E 2, ENNReal.ofReal (‖charFun (ν'_A p.1) p.2‖ ^ 2) ∂μ2 ≤
        ENNReal.ofReal (C_out * m_tot * ((2 : ℝ) ^ i) ^ 2 * P_top i) := by
      dsimp only [μ2]
      have hm_sq : Measurable fun p : Mat 4 2 × E 2 ↦ ENNReal.ofReal (‖charFun (ν'_A p.1) p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (hcf_out_m.pow_const 2)
      rw [lintegral_prod _ hm_sq.aemeasurable]
      have hA_le : ∀ A ∈ box 4 2 fam.b,
          ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (ν'_A A) ξ‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (C_out * ((2 : ℝ) ^ i) ^ 2 * P_top i) * ν'_A A univ := by
        intro A hA
        have hsub : Ann i ⊆ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (i + 1)) := fun ξ hξ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2.le
        have ho := hOut (ν'_A A) i (hQP_nn i hi).2 (hP_bd A hA i hi)
        refine (lintegral_mono_set hsub).trans (ho.trans (le_of_eq ?_))
        conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top (ν'_A A) univ)]
        rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hQP_nn i hi).2)]
        congr 1; ring
      calc _ ≤ ∫⁻ A in box 4 2 fam.b, ENNReal.ofReal (C_out * ((2 : ℝ) ^ i) ^ 2 * P_top i) * ν'_A A univ ∂volume :=
            setLIntegral_mono' hbox_meas hA_le
        _ = ENNReal.ofReal (C_out * ((2 : ℝ) ^ i) ^ 2 * P_top i) * μ' univ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hν'_int_mass]
        _ = ENNReal.ofReal (C_out * m_tot * ((2 : ℝ) ^ i) ^ 2 * P_top i) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ' univ),
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hQP_nn i hi).2)]
            congr 1; dsimp [m_tot]; ring
    have hcs := lintegral_mul_le_sqrt_mul_sqrt_9b hcf_src_m hcf_out_m (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (mul_nonneg (by positivity) (hQP_nn i hi).1)
      (mul_nonneg (by positivity) (hQP_nn i hi).2) hSi hOi
    dsimp only [μ2] at hcs
    have hm_prod : Measurable fun p : Mat 4 2 × E 2 ↦ ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ * ‖charFun (ν'_A p.1) p.2‖) :=
      ENNReal.measurable_ofReal.comp (hcf_src_m.mul hcf_out_m)
    rw [lintegral_prod _ hm_prod.aemeasurable] at hcs
    refine hcs.trans (ENNReal.ofReal_le_ofReal ?_)
    have hprod := hQP_prod i hi
    have h1 : (C_src * m_tot * ((2 : ℝ) ^ i) ^ 2 * Q_top i) * (C_out * m_tot * ((2 : ℝ) ^ i) ^ 2 * P_top i) ≤
        (C_src * C_out) * C_rec * m_tot ^ 2 * r ^ (-2 * ε) * (((2 : ℝ) ^ i) ^ (2 - j_exp / 2)) ^ 2 := by
      have hpow : (((2 : ℝ) ^ i) ^ 2) ^ 2 * ((2 : ℝ)⁻¹ ^ i) ^ j_exp = (((2 : ℝ) ^ i) ^ (2 - j_exp / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ i) 2, ← Real.rpow_natCast (((2 : ℝ) ^ i) ^ ((2 : ℕ) : ℝ)) 2,
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (((2 : ℝ) ^ i) ^ (2 - j_exp / 2)) 2,
          ← Real.rpow_mul (by positivity), inv_pow, Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
        congr 1; push_cast; ring
      calc _ = (C_src * C_out) * m_tot ^ 2 * (((2 : ℝ) ^ i) ^ 2) ^ 2 * (Q_top i * P_top i) := by ring
        _ ≤ (C_src * C_out) * m_tot ^ 2 * (((2 : ℝ) ^ i) ^ 2) ^ 2 * (C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) := by gcongr
        _ = (C_src * C_out) * C_rec * m_tot ^ 2 * r ^ (-2 * ε) * ((((2 : ℝ) ^ i) ^ 2) ^ 2 * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) := by ring
        _ = _ := by rw [hpow]
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity) ((((2 : ℝ) ^ i) ^ (2 - j_exp / 2)) ^ 2),
      Real.sqrt_mul (by positivity) (r ^ (-2 * ε)),
      Real.sqrt_mul (by positivity) (m_tot ^ 2),
      Real.sqrt_mul (by positivity) C_rec,
      Real.sqrt_sq hm_tot_nn, Real.sqrt_sq (by positivity)]
    have hr_sq : Real.sqrt (r ^ (-2 * ε)) = r ^ (-ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    rw [hr_sq]
  -- (c) Coarse sum `0 ≤ i < n`:
  have hCoarse :
      ∑ i ∈ Finset.range n, ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
        ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
      ENNReal.ofReal (4 * C_diam ^ 2 * C_ann * G1 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε)) := by
    have hterm : ∀ i ∈ Finset.range n,
        ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
        ENNReal.ofReal (4 * C_diam ^ 2 * C_ann * Real.sqrt C_rec * m_tot * r ^ (2 - ε) * ((2 : ℝ) ^ i) ^ (4 - j_exp / 2)) := by
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      have hiN : i ≤ N₀ := hin.le.trans (Nat.le_mul_of_pos_left n (by omega))
      have hΔ_i : ∀ ξ ∈ Ann i, Δ ξ ≤ 4 * C_diam ^ 2 * r ^ 2 * ((2 : ℝ) ^ i) ^ 2 := by
        intro ξ hξ
        have htξ : ‖t_L • ξ‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg htL_pos.le]
          have hi1 : i + 1 ≤ N₀ := by
            have : n ≤ N₀ := Nat.le_mul_of_pos_left n (by omega)
            omega
          have h2 : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) hi1
          calc t_L * ‖ξ‖ ≤ t_L * (2 : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left hξ.2.le htL_pos.le
            _ ≤ t_L * (2 : ℝ) ^ N₀ := mul_le_mul_of_nonneg_left h2 htL_pos.le
            _ = 1 := by dsimp [t_L]; rw [inv_pow, inv_mul_cancel₀ (by positivity)]
        dsimp [Δ]; rw [cutoff_eq_one_2 htξ]
        have h1 : |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp 0| ≤ σ_r ^ 2 * ‖ξ‖ ^ 2 / 2 := by
          rw [show -(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2 = -(σ_r ^ 2 * ‖ξ‖ ^ 2 / 2) by ring, show (0 : ℝ) = -0 by norm_num]
          have hab := abs_exp_neg_sub_exp_neg_le (by positivity : (0 : ℝ) ≤ σ_r ^ 2 * ‖ξ‖ ^ 2 / 2) le_rfl
          exact hab.trans ((min_le_right _ _).trans_eq (max_eq_left (by positivity)))
        rw [Real.exp_zero] at h1
        have hsq : ‖ξ‖ ^ 2 ≤ 4 * ((2 : ℝ) ^ i) ^ 2 := by
          have h2 := pow_le_pow_left₀ (norm_nonneg ξ) hξ.2.le 2
          rw [pow_succ (2 : ℝ) i, mul_pow] at h2; nlinarith
        have hσ : σ_r ^ 2 = C_diam ^ 2 * r ^ 2 := by dsimp [σ_r]; rw [mul_pow]
        rw [hσ] at h1 ⊢
        have hmul : C_diam ^ 2 * r ^ 2 * ‖ξ‖ ^ 2 ≤ C_diam ^ 2 * r ^ 2 * (4 * ((2 : ℝ) ^ i) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have hnn : 0 ≤ C_diam ^ 2 * r ^ 2 * ((2 : ℝ) ^ i) ^ 2 := by positivity
        linarith
      have hpull : ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
          ENNReal.ofReal (4 * C_diam ^ 2 * r ^ 2 * ((2 : ℝ) ^ i) ^ 2) *
          ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
            ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖) ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hbox_meas fun A _ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' (hAnn_m i) fun ξ hξ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc _ ≤ ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * (4 * C_diam ^ 2 * r ^ 2 * ((2 : ℝ) ^ i) ^ 2) :=
              mul_le_mul_of_nonneg_left (hΔ_i ξ hξ) (by positivity)
          _ = _ := by ring
      refine hpull.trans ((mul_le_mul_right (hAnn_cs i hiN) _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hr2 : r ^ 2 * r ^ (-ε) = r ^ (2 - ε) := by
        rw [← Real.rpow_two r, ← Real.rpow_add hr_pos, sub_eq_add_neg]
      have h2i : ((2 : ℝ) ^ i) ^ 2 * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2) = ((2 : ℝ) ^ i) ^ (4 - j_exp / 2) := by
        rw [← Real.rpow_two ((2 : ℝ) ^ i), ← Real.rpow_add (by positivity)]; congr 1; ring
      calc 4 * C_diam ^ 2 * r ^ 2 * ((2 : ℝ) ^ i) ^ 2 *
            (C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2))
          = 4 * C_diam ^ 2 * C_ann * Real.sqrt C_rec * m_tot * (r ^ 2 * r ^ (-ε)) *
            (((2 : ℝ) ^ i) ^ 2 * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2)) := by ring
        _ = _ := by rw [hr2, h2i]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have hsum := sum_two_pow_rpow_le (show 0 < 4 - j_exp / 2 by linarith) n
    have hr_comb : r ^ (2 - ε) * ((2 : ℝ) ^ n) ^ (4 - j_exp / 2) = r ^ (j_exp / 2 - 2 - ε) := by
      have h2n : ((2 : ℝ) ^ n) ^ (4 - j_exp / 2) = r ^ (-(4 - j_exp / 2)) := by
        dsimp [r]; rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
      rw [h2n, ← Real.rpow_add hr_pos]; congr 1; ring
    calc 4 * C_diam ^ 2 * C_ann * Real.sqrt C_rec * m_tot * r ^ (2 - ε) *
          ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i) ^ (4 - j_exp / 2)
        ≤ 4 * C_diam ^ 2 * C_ann * Real.sqrt C_rec * m_tot * r ^ (2 - ε) *
          (((2 : ℝ) ^ n) ^ (4 - j_exp / 2) * G1) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 * C_diam ^ 2 * C_ann * G1 * Real.sqrt C_rec * m_tot * (r ^ (2 - ε) * ((2 : ℝ) ^ n) ^ (4 - j_exp / 2)) := by ring
      _ = _ := by rw [hr_comb]
  -- (d) Fine sum `n ≤ i ≤ N₀`:
  have hFine :
      ∑ i ∈ Finset.Icc n N₀, ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
        ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
      ENNReal.ofReal (2 * C_ann * G2 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε)) := by
    have hterm : ∀ i ∈ Finset.Icc n N₀,
        ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
        ENNReal.ofReal (2 * C_ann * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε) *
          ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n)) := by
      intro i hi
      have hni : n ≤ i := (Finset.mem_Icc.mp hi).1
      have hiN : i ≤ N₀ := (Finset.mem_Icc.mp hi).2
      have hΔ2 : ∀ ξ : E 2, Δ ξ ≤ 2 := fun ξ ↦ by
        dsimp [Δ]; rw [abs_le]
        have h1 := Real.exp_nonneg (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)
        have h2 : Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
        constructor <;> linarith [cutoff_nonneg_2 (t_L • ξ), cutoff_le_one_2 (t_L • ξ)]
      have hpull : ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
          ENNReal.ofReal 2 * ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
            ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖) ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hbox_meas fun A _ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' (hAnn_m i) fun ξ _ ↦ ?_
        rw [← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        calc _ ≤ ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * 2 :=
              mul_le_mul_of_nonneg_left (hΔ2 ξ) (by positivity)
          _ = _ := by ring
      refine hpull.trans ((mul_le_mul_right (hAnn_cs i hiN) _).trans ?_)
      rw [← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hpow : r ^ (-ε) * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2) =
          r ^ (j_exp / 2 - 2 - ε) * ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n) := by
        conv_lhs => rw [show i = n + (i - n) by omega, pow_add, Real.mul_rpow (by positivity) (by positivity)]
        have h1 : ((2 : ℝ) ^ n) ^ (2 - j_exp / 2) = r ^ (j_exp / 2 - 2) := by
          dsimp [r]; rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]; congr 1; ring
        have h2 : ((2 : ℝ) ^ (i - n)) ^ (2 - j_exp / 2) = ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n) := by
          rw [← Real.rpow_natCast (2 : ℝ) (i - n), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(j_exp / 2 - 2))) (i - n), ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [h1, h2, ← mul_assoc, ← Real.rpow_add hr_pos]; congr 2; ring
      calc 2 * (C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2))
          = 2 * C_ann * Real.sqrt C_rec * m_tot * (r ^ (-ε) * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2)) := by ring
        _ = _ := by rw [hpow]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have hgeom : ∑ i ∈ Finset.Icc n N₀, ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n) ≤ G2 := by
      have hnN : n ≤ N₀ := Nat.le_mul_of_pos_left n (by omega)
      have hshift : ∑ i ∈ Finset.Icc n N₀, ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n) =
          ∑ d ∈ Finset.range (N₀ - n + 1), ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ d := by
        refine Finset.sum_nbij (fun i ↦ i - n) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
        · simp only [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂; dsimp only at h; omega
        · simp only [Finset.mem_coe, Finset.mem_range] at hd
          exact ⟨n + d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      rw [hshift]
      have hg := (summable_geometric_of_lt_one (by positivity) hq2).sum_le_tsum
        (Finset.range (N₀ - n + 1)) (fun d _ ↦ pow_nonneg (by positivity) d)
      rwa [tsum_geometric_of_lt_one (by positivity) hq2, ← one_div] at hg
    calc 2 * C_ann * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε) *
          ∑ i ∈ Finset.Icc n N₀, ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n)
        ≤ 2 * C_ann * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε) * G2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by ring
  -- (e) Ultra-high Gaussian tail `‖ξ‖ ≥ 2^{N₀ + 1}`:
  have hGaussTail :
      ∑' d : ℕ, ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann (N₀ + 1 + d),
        ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
      ENNReal.ofReal (64 * 5040 * 4 * m_max ^ 2 * r ^ (3 : ℝ)) := by
    have hterm_d : ∀ d : ℕ,
        ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann (N₀ + 1 + d),
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
        ENNReal.ofReal (64 * 5040 * 2 * m_max ^ 2 * r ^ (3 : ℝ)) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) := by
      intro d
      have hΔ_d : ∀ ξ ∈ Ann (N₀ + 1 + d),
          Δ ξ ≤ Real.exp (-((4 : ℝ) ^ ((L - 1) * n))) * Real.exp (-((4 : ℝ) ^ d)) := by
        intro ξ hξ
        have htξ : Real.sqrt 2 ≤ ‖t_L • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg htL_pos.le]
          have h1 : (2 : ℝ) ≤ t_L * (2 : ℝ) ^ (N₀ + 1 + d) := by
            dsimp [t_L]; rw [pow_add, pow_add, pow_one, inv_pow, ← mul_assoc, ← mul_assoc,
              inv_mul_cancel₀ (by positivity), one_mul]
            have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            linarith
          have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact hs2.trans (h1.trans (mul_le_mul_of_nonneg_left hξ.1 htL_pos.le))
        dsimp [Δ]; rw [cutoff_eq_zero_2 htξ, sub_zero, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (2 : ℝ) ^ ((L - 1) * n + 1 + d) ≤ σ_r * ‖ξ‖ := by
          have h2 : r * (2 : ℝ) ^ (N₀ + 1 + d) = (2 : ℝ) ^ ((L - 1) * n + 1 + d) := by
            dsimp [r, N₀]
            have hEq : L * n + 1 + d = n + ((L - 1) * n + 1 + d) := by
              have hL1 : L = 1 + (L - 1) := by omega
              have hLn : L * n = n + (L - 1) * n := by
                conv_lhs => rw [hL1, add_mul, one_mul]
              omega
            rw [hEq, pow_add (2 : ℝ) n, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          calc (2 : ℝ) ^ ((L - 1) * n + 1 + d) = r * (2 : ℝ) ^ (N₀ + 1 + d) := h2.symm
            _ ≤ σ_r * ‖ξ‖ := mul_le_mul (by dsimp [σ_r]; nlinarith) hξ.1 (by positivity) hσ_r.le
        have hsq : 2 * (4 : ℝ) ^ ((L - 1) * n) * (4 : ℝ) ^ d ≤ σ_r ^ 2 * ‖ξ‖ ^ 2 / 2 := by
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow] at h2
          have hlhs : ((2 : ℝ) ^ ((L - 1) * n + 1 + d)) ^ 2 = 4 * (4 : ℝ) ^ ((L - 1) * n) * (4 : ℝ) ^ d := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul,
              ← pow_add, ← pow_add]
            congr 1; ring
          linarith
        have h2ab : (4 : ℝ) ^ ((L - 1) * n) + (4 : ℝ) ^ d ≤ 2 * (4 : ℝ) ^ ((L - 1) * n) * (4 : ℝ) ^ d := by
          have ha : (1 : ℝ) ≤ (4 : ℝ) ^ ((L - 1) * n) := one_le_pow₀ (by norm_num)
          have hb : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          nlinarith
        linarith
      have hpw : ∀ A ∈ box 4 2 fam.b, ∀ ξ ∈ Ann (N₀ + 1 + d),
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ≤
          ENNReal.ofReal (m_tot * (Real.exp (-((4 : ℝ) ^ ((L - 1) * n))) * Real.exp (-((4 : ℝ) ^ d)))) * ν'_A A univ := by
        intro A _ ξ hξ
        haveI : IsFiniteMeasure (μ'.map (PA A)) := Measure.isFiniteMeasure_map _ _
        have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
        have h1 : ‖charFun (μ'.map (PA A)) ξ‖ ≤ m_tot := by
          have h := norm_charFun_le_toReal' (μ'.map (PA A)) ξ
          rwa [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ] at h
        have h2 : ‖charFun (ν'_A A) ξ‖ ≤ (ν'_A A univ).toReal := norm_charFun_le_toReal' _ _
        rw [← ENNReal.ofReal_toReal (measure_ne_top (ν'_A A) univ), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h3 := hΔ_d ξ hξ
        calc ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ
            ≤ m_tot * (ν'_A A univ).toReal * (Real.exp (-((4 : ℝ) ^ ((L - 1) * n))) * Real.exp (-((4 : ℝ) ^ d))) := by gcongr
          _ = _ := by ring
      have hvol_ann : (volume : Measure (E 2)) (Ann (N₀ + 1 + d)) ≤ ENNReal.ofReal (64 * (4 : ℝ) ^ N₀ * (4 : ℝ) ^ d) := by
        have hsub : Ann (N₀ + 1 + d) ⊆ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (N₀ + 2 + d)) := fun ξ hξ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          have h2 := hξ.2
          rw [show N₀ + 1 + d + 1 = N₀ + 2 + d by omega] at h2
          exact h2.le
        refine (measure_mono hsub).trans ((volume_closedBall_E2_le (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
        rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1; ring
      calc _ ≤ ∫⁻ A in box 4 2 fam.b, ∫⁻ _ξ in Ann (N₀ + 1 + d),
              ENNReal.ofReal (m_tot * (Real.exp (-((4 : ℝ) ^ ((L - 1) * n))) * Real.exp (-((4 : ℝ) ^ d)))) * ν'_A A univ
              ∂volume ∂volume :=
            setLIntegral_mono' hbox_meas fun A hA ↦ setLIntegral_mono' (hAnn_m _) (hpw A hA)
        _ = ENNReal.ofReal (m_tot * (Real.exp (-((4 : ℝ) ^ ((L - 1) * n))) * Real.exp (-((4 : ℝ) ^ d)))) *
              volume (Ann (N₀ + 1 + d)) * μ' univ := by
            simp_rw [setLIntegral_const, mul_right_comm _ (ν'_A _ univ)]
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvol_ann.trans_lt ENNReal.ofReal_lt_top).ne),
              hν'_int_mass]
        _ ≤ ENNReal.ofReal (m_tot * (Real.exp (-((4 : ℝ) ^ ((L - 1) * n))) * Real.exp (-((4 : ℝ) ^ d)))) *
              ENNReal.ofReal (64 * (4 : ℝ) ^ N₀ * (4 : ℝ) ^ d) * ENNReal.ofReal m_tot := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ' univ)]
            exact mul_le_mul_left (mul_le_mul_right hvol_ann _) _
        _ ≤ ENNReal.ofReal (64 * 5040 * 2 * m_max ^ 2 * r ^ (3 : ℝ)) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            -- `4^N₀ * r^(-3) ≤ (4^((L-1)*n))^7` and `u^7 * exp(-u) ≤ 5040`, `(4^d)^2 * exp(-4^d) ≤ 2`:
            have hpoly_n : (4 : ℝ) ^ N₀ * Real.exp (-((4 : ℝ) ^ ((L - 1) * n))) ≤ 5040 * r ^ (3 : ℝ) := by
              set u : ℝ := (4 : ℝ) ^ ((L - 1) * n)
              have hu_pos : 0 < u := by positivity
              have hN_le : (4 : ℝ) ^ N₀ ≤ u ^ 2 := by
                dsimp [u, N₀]; rw [← pow_mul]
                exact pow_le_pow_right₀ (by norm_num) (by
                  have h1 : L ≤ 2 * (L - 1) := by omega
                  have h2 := Nat.mul_le_mul_right n h1
                  linarith)
              have hr_inv : r ^ (-(3 : ℝ)) ≤ u ^ 5 := by
                dsimp [r, u]
                rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
                  show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul, ← pow_mul,
                  show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
                exact pow_le_pow_right₀ (by norm_num) (by
                  have h1 : 1 ≤ L - 1 := by omega
                  have h2 := Nat.mul_le_mul_right n h1
                  linarith)
              have h7 := exp_tail_poly_bound hu_pos.le 7
              have hfac7 : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
              rw [hfac7] at h7
              have hmul : (4 : ℝ) ^ N₀ * r ^ (-(3 : ℝ)) ≤ u ^ 7 := by
                calc (4 : ℝ) ^ N₀ * r ^ (-(3 : ℝ)) ≤ u ^ 2 * u ^ 5 := mul_le_mul hN_le hr_inv (by positivity) (by positivity)
                  _ = u ^ 7 := by ring
              have hres : (4 : ℝ) ^ N₀ * r ^ (-(3 : ℝ)) * Real.exp (-u) ≤ 5040 :=
                (mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)).trans h7
              have hrc : r ^ (-(3 : ℝ)) * r ^ (3 : ℝ) = 1 := by
                rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
              calc (4 : ℝ) ^ N₀ * Real.exp (-u) = ((4 : ℝ) ^ N₀ * r ^ (-(3 : ℝ)) * Real.exp (-u)) * r ^ (3 : ℝ) := by
                    rw [mul_assoc, mul_comm (Real.exp (-u)), ← mul_assoc, mul_assoc ((4 : ℝ) ^ N₀), hrc, mul_one]
                _ ≤ 5040 * r ^ (3 : ℝ) := mul_le_mul_of_nonneg_right hres (by positivity)
            have hpoly_d : (4 : ℝ) ^ d * Real.exp (-((4 : ℝ) ^ d)) ≤ 2 * (2 : ℝ)⁻¹ ^ d := by
              have h2 := exp_tail_poly_bound (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ d) 2
              have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
              rw [hfac2] at h2
              have h4d_pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
              have h1 : (4 : ℝ) ^ d * Real.exp (-((4 : ℝ) ^ d)) ≤ 2 * ((4 : ℝ) ^ d)⁻¹ := by
                rw [← div_eq_mul_inv, le_div_iff₀ h4d_pos]
                nlinarith [h2]
              have hinv : ((4 : ℝ) ^ d)⁻¹ ≤ (2 : ℝ)⁻¹ ^ d := by
                rw [inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
              exact h1.trans (mul_le_mul_of_nonneg_left hinv (by norm_num))
            calc m_tot * (Real.exp (-((4 : ℝ) ^ ((L - 1) * n))) * Real.exp (-((4 : ℝ) ^ d))) *
                  (64 * (4 : ℝ) ^ N₀ * (4 : ℝ) ^ d) * m_tot
                = 64 * m_tot ^ 2 * ((4 : ℝ) ^ N₀ * Real.exp (-((4 : ℝ) ^ ((L - 1) * n)))) *
                  ((4 : ℝ) ^ d * Real.exp (-((4 : ℝ) ^ d))) := by ring
              _ ≤ 64 * m_max ^ 2 * (5040 * r ^ (3 : ℝ)) * (2 * (2 : ℝ)⁻¹ ^ d) := by gcongr
              _ = _ := by ring
    calc ∑' d : ℕ, _
        ≤ ∑' d : ℕ, ENNReal.ofReal (64 * 5040 * 2 * m_max ^ 2 * r ^ (3 : ℝ)) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) :=
          tsum_le_tsum hterm_d
      _ = ENNReal.ofReal (64 * 5040 * 2 * m_max ^ 2 * r ^ (3 : ℝ)) * ∑' d : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (64 * 5040 * 2 * m_max ^ 2 * r ^ (3 : ℝ)) * ENNReal.ofReal (1 / (1 - (2 : ℝ)⁻¹)) :=
          mul_le_mul_right (tsum_ofReal_pow_le (by norm_num) (by norm_num)) _
      _ = ENNReal.ofReal (64 * 5040 * 4 * m_max ^ 2 * r ^ (3 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- Combine all frequency regions:
  have hTotal_F :
      ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
        ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ : E 2,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
      ENNReal.ofReal (C_fourier * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε) +
        C_gauss_tail * r ^ (3 : ℝ)) := by
    have hcov_E2 : (univ : Set (E 2)) ⊆ {ξ : E 2 | ‖ξ‖ < 1} ∪ (⋃ i ∈ Finset.range n, Ann i) ∪
        (⋃ i ∈ Finset.Icc n N₀, Ann i) ∪ (⋃ d : ℕ, Ann (N₀ + 1 + d)) := by
      intro ξ _
      by_cases h1 : ‖ξ‖ < 1
      · exact Or.inl (Or.inl (Or.inl h1))
      · push Not at h1
        have hex : ∃ m : ℕ, ‖ξ‖ < (2 : ℝ) ^ m := by
          obtain ⟨m, hm⟩ := exists_nat_gt ‖ξ‖
          exact ⟨m, hm.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
        let m := Nat.find hex
        have hm_lt : ‖ξ‖ < (2 : ℝ) ^ m := Nat.find_spec hex
        have hm_pos : 0 < m := by
          by_contra hm0; push Not at hm0
          have : m = 0 := Nat.le_zero.mp hm0
          rw [this, pow_zero] at hm_lt; linarith
        have hmem_ann : ξ ∈ Ann (m - 1) := by
          refine ⟨?_, by rwa [Nat.sub_add_cancel hm_pos]⟩
          have hnot : ¬ (‖ξ‖ < (2 : ℝ) ^ (m - 1)) := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)
          exact not_lt.mp hnot
        by_cases hmn : m - 1 < n
        · exact Or.inl (Or.inl (Or.inr (mem_biUnion (Finset.mem_range.mpr hmn) hmem_ann)))
        · push Not at hmn
          by_cases hmN : m - 1 ≤ N₀
          · exact Or.inl (Or.inr (mem_biUnion (Finset.mem_Icc.mpr ⟨hmn, hmN⟩) hmem_ann))
          · push Not at hmN
            refine Or.inr (mem_iUnion.mpr ⟨m - 1 - (N₀ + 1), ?_⟩)
            rwa [show N₀ + 1 + (m - 1 - (N₀ + 1)) = m - 1 by omega]
    have hm_ann_int : ∀ k : ℕ, Measurable fun A : Mat 4 2 ↦
        ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume := fun k ↦
      Measurable.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict (Ann k))
        (ENNReal.measurable_ofReal.comp ((hcf_src_m.mul hcf_out_m).mul (hΔ_m.comp measurable_snd)))
    have hsplit :
        ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ : E 2,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume ≤
        (∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in {ξ : E 2 | ‖ξ‖ < 1},
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume) +
        (∑ i ∈ Finset.range n, ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume) +
        (∑ i ∈ Finset.Icc n N₀, ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann i,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume) +
        (∑' d : ℕ, ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ in Ann (N₀ + 1 + d),
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume) := by
      have hpw_A : ∀ A : Mat 4 2,
          ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ≤
          (∫⁻ ξ in {ξ : E 2 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume) +
          (∑ i ∈ Finset.range n, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume) +
          (∑ i ∈ Finset.Icc n N₀, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume) +
          (∑' d : ℕ, ∫⁻ ξ in Ann (N₀ + 1 + d), ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume) := by
        intro A
        rw [← setLIntegral_univ]
        refine (lintegral_mono_set hcov_E2).trans ?_
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ (lintegral_iUnion_le _ _))
        refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
        · refine (lintegral_union_le _ _ _).trans (add_le_add le_rfl ?_)
          have : ∀ s : Finset ℕ, ∫⁻ ξ in ⋃ i ∈ s, Ann i,
              ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ≤
              ∑ i ∈ s, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert i s hi ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
              exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
          exact this (Finset.range n)
        · have : ∀ s : Finset ℕ, ∫⁻ ξ in ⋃ i ∈ s, Ann i,
              ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ≤
              ∑ i ∈ s, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert i s hi ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
              exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
          exact this (Finset.Icc n N₀)
      have hm_b : Measurable fun A : Mat 4 2 ↦
          ∫⁻ ξ in {ξ : E 2 | ‖ξ‖ < 1}, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume :=
        Measurable.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict {ξ : E 2 | ‖ξ‖ < 1})
          (ENNReal.measurable_ofReal.comp ((hcf_src_m.mul hcf_out_m).mul (hΔ_m.comp measurable_snd)))
      have hm_tsum : Measurable fun A : Mat 4 2 ↦
          ∑' d : ℕ, ∫⁻ ξ in Ann (N₀ + 1 + d), ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume := by
        simp_rw [tsum_eq_iSup_sum]
        exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun d _ ↦ hm_ann_int (N₀ + 1 + d)
      refine (lintegral_mono hpw_A).trans (le_of_eq ?_)
      rw [lintegral_add_right _ hm_tsum,
        lintegral_add_right _ (Finset.measurable_sum _ fun i _ ↦ hm_ann_int i),
        lintegral_add_right _ (Finset.measurable_sum _ fun i _ ↦ hm_ann_int i),
        lintegral_finset_sum_r _ (fun i _ ↦ hm_ann_int i),
        lintegral_finset_sum_r _ (fun i _ ↦ hm_ann_int i),
        lintegral_tsum fun d ↦ (hm_ann_int (N₀ + 1 + d)).aemeasurable]
    refine (mul_le_mul_right (hsplit.trans (add_le_add (add_le_add (add_le_add hBall hCoarse) hFine) hGaussTail)) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp [C_fourier, C_gauss_tail]; ring
  -- Step 4: Integrate `hpos_A` over `box 4 2 fam.b` and combine `hTotal_F` + `hTail`:
  have hgE_int : ∫⁻ A in box 4 2 fam.b,
      ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A)) ∂volume ≤
      ENNReal.ofReal (C_fourier * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε) +
        (C_gauss_tail + C_tail) * r ^ (3 : ℝ)) := by
    have hTail_S := hTail S hS N₀ hN₀1
    have htL_ω : t_L ^ ω ≤ r ^ (3 : ℝ) := by
      have h1 : t_L ^ ω = r ^ ((L : ℝ) * ω) := by
        dsimp [t_L, r, N₀]
        rw [mul_comm L n, pow_mul, ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ n) L, ← Real.rpow_mul hr_pos.le]
      rw [h1]; exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
    have hI_le : ∫ A in box 4 2 fam.b, ∫ y : E 2, lowPass t_L (μ'.map (PA A)) y ∂(ν'_A A) ∂volume ≤
        C_tail * r ^ (3 : ℝ) :=
      (le_abs_self _).trans (hTail_S.trans (mul_le_mul_of_nonneg_left htL_ω hCtail.le))
    have hgE_int_on : IntegrableOn (fun A : Mat 4 2 ↦ (2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A))
        (box 4 2 fam.b) volume := by
      refine (integrableOn_const (C := (2 * Real.pi * σ_r ^ 2)⁻¹ * (m_tot * fam.Cmass))
        (by rw [volume_box_match 4 2 fam.hb.le]; exact ENNReal.ofReal_lt_top.ne)).mono' ?_
        (ae_of_all _ fun A ↦ ?_)
      · have hm_gE : Measurable fun A : Mat 4 2 ↦ gE σ_r (μ'.map (PA A)) (ν'_A A) := by
          have hEq : (fun A : Mat 4 2 ↦ gE σ_r (μ'.map (PA A)) (ν'_A A)) =
              fun A ↦ (∫⁻ x', ∫⁻ y, ENNReal.ofReal (Real.exp (-‖PA A x' - y‖ ^ 2 / (2 * σ_r ^ 2))) ∂(ν'_A A) ∂μ').toReal := by
            ext A
            rw [hgE_eq_all A, ENNReal.toReal_ofReal (by unfold gE; exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)]
          rw [hEq]
          have hm_ker : Measurable fun p : (Mat 4 2 × Z 4 2) × E 2 ↦
              ENNReal.ofReal (Real.exp (-‖PA p.1.1 p.1.2 - p.2‖ ^ 2 / (2 * σ_r ^ 2))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              ((((measurable_PA_joint.comp measurable_fst).sub measurable_snd).norm.pow_const 2).neg.div_const _))
          have hm_in : Measurable fun p : Mat 4 2 × Z 4 2 ↦
              ∫⁻ y : E 2, ENNReal.ofReal (Real.exp (-‖PA p.1 p.2 - y‖ ^ 2 / (2 * σ_r ^ 2))) ∂(restrictPushKernel fam hS p.1) :=
            Measurable.lintegral_kernel_prod_right (κ := (restrictPushKernel fam hS).comap Prod.fst measurable_fst) hm_ker
          exact (hm_in.lintegral_prod_right' (ν := μ')).ennreal_toReal
        exact (measurable_const.mul hm_gE).aestronglyMeasurable
      · have hgE_bd : gE σ_r (μ'.map (PA A)) (ν'_A A) ≤ m_tot * fam.Cmass := by
          haveI : IsFiniteMeasure (μ'.map (PA A)) := Measure.isFiniteMeasure_map _ _
          have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          have hμ_eq : ((μ'.map (PA A)) univ).toReal = m_tot := by
            rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
          have hν_le : (ν'_A A univ).toReal ≤ fam.Cmass := by
            have hle : ν'_A A univ ≤ ENNReal.ofReal fam.Cmass := by
              dsimp [ν'_A]; rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ,
                Measure.restrict_apply MeasurableSet.univ, univ_inter]
              exact (measure_mono (subset_univ _)).trans (fam.hmass A)
            have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            rwa [ENNReal.toReal_ofReal fam.hCmass.le] at h2
          unfold gE
          have h1 : ∀ x : E 2, ∫ y : E 2, Real.exp (-‖x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂(ν'_A A) ≤ (ν'_A A univ).toReal := fun x ↦ by
            refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
              (integrable_const (1 : ℝ)) (ae_of_all _ fun y ↦
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans_eq ?_
            rw [integral_const, smul_eq_mul, mul_one, Measure.real_def]
          have h2 : ∫ x : E 2, ∫ y : E 2, Real.exp (-‖x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂(ν'_A A) ∂(μ'.map (PA A)) ≤
              ∫ _x : E 2, (ν'_A A univ).toReal ∂(μ'.map (PA A)) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
              (integrable_const _) (ae_of_all _ h1)
          refine h2.trans ?_
          rw [integral_const, smul_eq_mul, Measure.real_def, hμ_eq]
          exact mul_le_mul_of_nonneg_left hν_le hm_tot_nn
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by unfold gE; exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_left hgE_bd (by positivity)
    have hLP_int_on : IntegrableOn (fun A : Mat 4 2 ↦ ∫ y : E 2, lowPass t_L (μ'.map (PA A)) y ∂(ν'_A A))
        (box 4 2 fam.b) volume := by
      refine (integrableOn_const (C := (2 * Real.pi) ^ (-(2 : ℝ)) * (16 / t_L ^ 2) * m_tot * fam.Cmass)
        (by rw [volume_box_match 4 2 fam.hb.le]; exact ENNReal.ofReal_lt_top.ne)).mono' ?_
        (ae_of_all _ fun A ↦ ?_)
      · exact (StronglyMeasurable.integral_kernel_prod_right (κ := restrictPushKernel fam hS)
          (f := fun A y ↦ lowPass t_L (μ'.map (PA A)) y)
          (continuous_lowPass_joint μ' htL_pos).stronglyMeasurable).aestronglyMeasurable
      · refine (norm_integral_le_integral_norm _).trans ?_
        have h1 : ∫ y : E 2, ‖lowPass t_L (μ'.map (PA A)) y‖ ∂(ν'_A A) ≤
            ∫ _y : E 2, ((2 * Real.pi) ^ (-(2 : ℝ)) * (16 / t_L ^ 2) * m_tot) ∂(ν'_A A) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const ((2 * Real.pi) ^ (-(2 : ℝ)) * (16 / t_L ^ 2) * m_tot))
            (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs, m_tot] using abs_lowPass_le μ' A y htL_pos)
        refine h1.trans ?_; rw [integral_const, smul_eq_mul, Measure.real_def]
        have hν_le : (ν'_A A univ).toReal ≤ fam.Cmass := by
          have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          have hle : ν'_A A univ ≤ ENNReal.ofReal fam.Cmass := by
            dsimp [ν'_A]; rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ,
              Measure.restrict_apply MeasurableSet.univ, univ_inter]
            exact (measure_mono (subset_univ _)).trans (fam.hmass A)
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
          rwa [ENNReal.toReal_ofReal fam.hCmass.le] at h2
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hν_le (by positivity)
    have hF_int_on : IntegrableOn (fun A : Mat 4 2 ↦ (2 * Real.pi) ^ (-(2 : ℝ)) *
        (∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume).toReal)
        (box 4 2 fam.b) volume := by
      have hm_F : Measurable fun A : Mat 4 2 ↦
          ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume :=
        Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp ((hcf_src_m.mul hcf_out_m).mul (hΔ_m.comp measurable_snd)))
      refine ⟨(measurable_const.mul hm_F.ennreal_toReal).aestronglyMeasurable, ?_⟩
      calc ∫⁻ A in box 4 2 fam.b, ‖(2 * Real.pi) ^ (-(2 : ℝ)) *
              (∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume).toReal‖ₑ ∂volume
          ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
              ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ : E 2,
                ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun A ↦ ?_
            rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (by positivity)]
            exact mul_le_mul_right ENNReal.ofReal_toReal_le _
        _ < ⊤ := hTotal_F.trans_lt ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hgE_int_on (ae_of_all _ fun A ↦ mul_nonneg (by positivity)
      (by unfold gE; exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hsub_le : (∫ A in box 4 2 fam.b, (2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A) ∂volume) -
        (∫ A in box 4 2 fam.b, ∫ y : E 2, lowPass t_L (μ'.map (PA A)) y ∂(ν'_A A) ∂volume) ≤
        ∫ A in box 4 2 fam.b, (2 * Real.pi) ^ (-(2 : ℝ)) *
          (∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume).toReal ∂volume := by
      rw [← integral_sub hgE_int_on hLP_int_on]
      exact setIntegral_mono_on (hgE_int_on.sub hLP_int_on) hF_int_on hbox_meas hdiff_A
    have hF_real : (∫ A in box 4 2 fam.b, (2 * Real.pi) ^ (-(2 : ℝ)) *
          (∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume).toReal ∂volume) ≤
        C_fourier * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε) + C_gauss_tail * r ^ (3 : ℝ) := by
      have h1 : ENNReal.ofReal (∫ A in box 4 2 fam.b, (2 * Real.pi) ^ (-(2 : ℝ)) *
          (∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume).toReal ∂volume) ≤
          ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
          ∫⁻ A in box 4 2 fam.b, ∫⁻ ξ : E 2,
            ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * Δ ξ) ∂volume ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hF_int_on (ae_of_all _ fun _ ↦ by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun A ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_right ENNReal.ofReal_toReal_le _
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans hTotal_F)
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
        ENNReal.toReal_ofReal (by positivity)] at hto
    linarith
  calc ∫⁻ A in box 4 2 fam.b,
        ∫⁻ x, μ' (cube n (cell n x)) * ν'_A A (outputCube n (outputCell n (PA A x))) /
          fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' S)) ∂volume
      ≤ ∫⁻ A in box 4 2 fam.b,
          ENNReal.ofReal (Real.exp (1 / 2) * (2 * Real.pi * σ_r ^ 2)) *
          ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A)) ∂volume :=
        setLIntegral_mono' hbox_meas hpos_A
    _ = ENNReal.ofReal (C_pref * r ^ 2) *
          ∫⁻ A in box 4 2 fam.b, ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A)) ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 2; dsimp [C_pref, σ_r]; ring
    _ ≤ ENNReal.ofReal (C_pref * r ^ 2) *
          ENNReal.ofReal (C_fourier * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε) +
            (C_gauss_tail + C_tail) * r ^ (3 : ℝ)) :=
        mul_le_mul_right hgE_int _
    _ ≤ ENNReal.ofReal (C_up1 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - ε) + C_up2 * r ^ (5 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hr_main : r ^ 2 * r ^ (j_exp / 2 - 2 - ε) = r ^ (j_exp / 2 - ε) := by
          rw [← Real.rpow_two r, ← Real.rpow_add hr_pos]; congr 1; ring
        have hr_5 : r ^ 2 * r ^ (3 : ℝ) = r ^ (5 : ℝ) := by
          rw [← Real.rpow_two r, ← Real.rpow_add hr_pos]; norm_num
        have hEq : C_pref * r ^ 2 * (C_fourier * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - ε) +
              (C_gauss_tail + C_tail) * r ^ (3 : ℝ)) =
            (C_pref * C_fourier) * Real.sqrt C_rec * m_tot * (r ^ 2 * r ^ (j_exp / 2 - 2 - ε)) +
            (C_pref * (C_gauss_tail + C_tail)) * (r ^ 2 * r ^ (3 : ℝ)) := by ring
        rw [hEq, hr_main, hr_5]
        dsimp [C_up1, C_up2]
        have h1 : 0 ≤ Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - ε) := by positivity
        have h2 : 0 ≤ r ^ (5 : ℝ) := by positivity
        linarith

/-! ### Part 2: Longer-Record Slicing, Borel–Cantelli, and Full Matching Bootstrap -/

/-- **Annular Borel–Cantelli slice (`slice_annular_R`):**
Given `AnnularDecayAt s ω` (`3 < s < 4`, `ω > 0`), `4 < j_exp < 8`, `0 < ε < 1/20`, and `J_start`,
at `jointLaw`-a.e. `(A, x)` with `q_i p_i ≤ (2⁻¹^i)^j_exp` (`i ≥ J_start`), eventually
`q_n p_n / f_n ≤ (2⁻¹^n)^(j_exp/2 - 5ε)`. -/
theorem slice_annular_R {s ω : ℝ} (hs3 : 3 < s) (hs4 : s < 4) (hω : 0 < ω)
    (hDec : AnnularDecayAt s ω)
    {K : Set (Z 4 2)} (fam : SingletonFamily 4 s K)
    {j_exp ε : ℝ} (hj4 : 4 < j_exp) (hj8 : j_exp < 8) (hε0 : 0 < ε) (hε_small : ε < 1 / 20)
    (J_start : ℕ) :
    ∀ᵐ p ∂(@jointLaw 4 2 fam.σ fam.hSFin),
      (p.1 ∈ box 4 2 fam.b ∧ p.2 ∈ K ∧
        (∀ i ≥ J_start, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp) ∧
        (∀ i : ℕ, 0 < massF fam.σ i p.1 p.2)) →
      ∀ᶠ n : ℕ in atTop,
        massQ fam.σ n p.2 * massP fam.σ n p.1 p.2 / massF fam.σ n p.1 p.2 ≤
          ((2 : ℝ)⁻¹ ^ n) ^ (j_exp / 2 - 5 * ε) := by
  let _ : IsSFiniteKernel fam.σ := fam.hSFin
  haveI := isFiniteMeasure_spatialAvg fam
  haveI := isFiniteMeasure_jointLaw fam
  have hs0 : 0 < s := by linarith
  obtain ⟨L, hL2, C_up1, hCup1, C_up2, hCup2, hpair⟩ :=
    annular_pairing_on_record hs3 hs4 hω hDec fam hj4 hj8 hε0 hε_small
  obtain ⟨C_Q, hCQ, hQ_frost⟩ := massQ_le_frost hs0 fam
  obtain ⟨M_int, hM_int⟩ := exists_nat_gt (max C_Q fam.Cmass + 1)
  set M₀ : ℝ := (2 : ℝ) ^ M_int
  have hM₀_pos : 0 < M₀ := by positivity
  have hQ_le_M0 : ∀ i x, massQ fam.σ i x ≤ M₀ := fun i x ↦ by
    have h1 : ((2 : ℝ)⁻¹ ^ i) ^ s ≤ 1 := Real.rpow_le_one (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) hs0.le
    have h2 : massQ fam.σ i x ≤ C_Q := (hQ_frost i x).trans (by nlinarith)
    have h3 : (M_int : ℝ) < M₀ := by dsimp [M₀]; exact_mod_cast Nat.lt_two_pow_self
    linarith [le_max_left C_Q fam.Cmass]
  have hP_le_M0 : ∀ i A x, massP fam.σ i A x ≤ M₀ := fun i A x ↦ by
    have h2 : massP fam.σ i A x ≤ fam.Cmass := massP_le_Cmass fam i A x
    have h3 : (M_int : ℝ) < M₀ := by dsimp [M₀]; exact_mod_cast Nat.lt_two_pow_self
    linarith [le_max_right C_Q fam.Cmass]
  obtain ⟨RK, hRK⟩ := fam.hK.isBounded.subset_closedBall (0 : Z 4 2)
  set R_src : ℝ := max RK 1
  have hR_src : 1 ≤ R_src := le_max_right RK 1
  set R_out : ℝ := R_src * (1 + (4 : ℝ) * fam.b) + 1
  have hR_out : 1 ≤ R_out := by dsimp [R_out]; nlinarith [fam.hb]
  have hbox_meas : MeasurableSet (box 4 2 fam.b) := by
    have hEq : box 4 2 fam.b = ⋂ (i : Fin 2) (l : Fin 4), {A : Mat 4 2 | |A i l| ≤ fam.b} := by ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      (isClosed_le (continuous_abs.comp ((continuous_apply l).comp (continuous_apply i))) continuous_const).measurableSet
  let E₀ : Set (Mat 4 2 × Z 4 2) :=
    {p | p.1 ∈ box 4 2 fam.b ∧ p.2 ∈ K ∧
      (∀ i ≥ J_start, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp) ∧
      (∀ i : ℕ, 0 < massF fam.σ i p.1 p.2)}
  have hE₀_meas : MeasurableSet E₀ := by
    have h1 : MeasurableSet {p : Mat 4 2 × Z 4 2 | p.1 ∈ box 4 2 fam.b} := hbox_meas.preimage measurable_fst
    have h2 : MeasurableSet {p : Mat 4 2 × Z 4 2 | p.2 ∈ K} := fam.hK.isClosed.measurableSet.preimage measurable_snd
    have h3 : MeasurableSet {p : Mat 4 2 × Z 4 2 | ∀ i ≥ J_start,
        massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp} := by
      rw [show {p : Mat 4 2 × Z 4 2 | ∀ i ≥ J_start, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp} =
          ⋂ (i : ℕ) (_ : i ≥ J_start), {p | massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp} by ext p; simp]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (((measurable_massQ fam.σ i).comp measurable_snd).mul (measurable_massP fam.σ i)) measurable_const
    have h4 : MeasurableSet {p : Mat 4 2 × Z 4 2 | ∀ i : ℕ, 0 < massF fam.σ i p.1 p.2} := by
      rw [show {p : Mat 4 2 × Z 4 2 | ∀ i : ℕ, 0 < massF fam.σ i p.1 p.2} =
          ⋂ i : ℕ, {p | 0 < massF fam.σ i p.1 p.2} by ext p; simp]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_massF fam.σ i)
    exact h1.inter (h2.inter (h3.inter h4))
  let Bad : ℕ → Set (Mat 4 2 × Z 4 2) := fun n ↦
    {p ∈ E₀ | ((2 : ℝ)⁻¹ ^ n) ^ (j_exp / 2 - 5 * ε) <
      massQ fam.σ n p.2 * massP fam.σ n p.1 p.2 / massF fam.σ n p.1 p.2}
  have hBad_meas : ∀ n : ℕ, MeasurableSet (Bad n) := fun n ↦
    hE₀_meas.inter (measurableSet_lt measurable_const
      ((((measurable_massQ fam.σ n).comp measurable_snd).mul (measurable_massP fam.σ n)).div
        (measurable_massF fam.σ n)))
  set D_pow : ℕ := 7 * L + 2
  set B : ℕ := Nat.ceil (((M_int : ℝ) + (D_pow : ℝ)) / ε) + 1
  set C_rec : ℝ := max 1 (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp)
  have hCrec1 : 1 ≤ C_rec := le_max_left _ _
  set μ_tot : ℝ := ((@jointLaw 4 2 fam.σ fam.hSFin) univ).toReal
  have hμ_tot_nn : 0 ≤ μ_tot := ENNReal.toReal_nonneg
  set Vbox_vol : ℝ := (2 * fam.b) ^ (4 * 2)
  set C_tiny_Q : ℝ := (2 * R_src + 5) ^ 6
  set C_tiny_P : ℝ := Vbox_vol * (2 * R_out + 5) ^ 2
  set C_main : ℝ := C_tiny_Q + C_tiny_P + ((L : ℝ) + (B : ℝ) + 2) ^ (2 * B) * (2 * μ_tot + C_up2) +
    C_up1 * Real.sqrt C_rec * μ_tot
  have hC_tiny_Q : 0 ≤ C_tiny_Q := by dsimp [C_tiny_Q]; positivity
  have hC_tiny_P : 0 ≤ C_tiny_P := by dsimp [C_tiny_P, Vbox_vol]; have := fam.hb.le; positivity
  have hC_main_nn : 0 ≤ C_main := by dsimp [C_main]; positivity
  have hBad_n : ∀ n : ℕ, 1 ≤ n →
      (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n) ≤
        ENNReal.ofReal (C_main * ((n : ℝ) + 2) ^ (2 * B) * ((2 : ℝ)⁻¹ ^ n) ^ ε) := by
    intro n hn1
    set r : ℝ := (2 : ℝ)⁻¹ ^ n
    have hr_pos : 0 < r := by positivity
    have hr_lt1 : r < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
    set N_rec : ℕ := L * n
    set thresh : ℝ := r ^ D_pow
    have hthresh_pos : 0 < thresh := by positivity
    set ρ : ℝ := r ^ ε
    have hρ_pos : 0 < ρ := by positivity
    have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hr_pos.le hr_lt1 hε0
    have hbin_cover : M₀ * ρ ^ B < thresh := by
      have hB_gt : ((M_int : ℝ) + (D_pow : ℝ)) / ε < (B : ℝ) := by
        dsimp [B]; exact (Nat.le_ceil _).trans_lt (by push_cast; linarith)
      have hεB : (M_int : ℝ) + (D_pow : ℝ) < (B : ℝ) * ε := (div_lt_iff₀ hε0).mp hB_gt
      have hM0_le : M₀ ≤ ((2 : ℝ) ^ n) ^ M_int := by
        dsimp [M₀]; exact pow_le_pow_left₀ (by norm_num)
          (show (2 : ℝ) ≤ (2 : ℝ) ^ n by simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn1)) M_int
      have hρB : ρ ^ B = r ^ ((B : ℝ) * ε) := by
        dsimp [ρ]; rw [← Real.rpow_natCast (r ^ ε) B, ← Real.rpow_mul hr_pos.le, mul_comm]
      have h2n_eq : ((2 : ℝ) ^ n) ^ M_int = r ^ (-(M_int : ℝ)) := by
        dsimp [r]; rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
          inv_inv, Real.rpow_natCast]
      rw [hρB]
      calc M₀ * r ^ ((B : ℝ) * ε) ≤ r ^ (-(M_int : ℝ)) * r ^ ((B : ℝ) * ε) := by
            rw [← h2n_eq]; exact mul_le_mul_of_nonneg_right hM0_le (by positivity)
        _ = r ^ ((B : ℝ) * ε - (M_int : ℝ)) := by rw [← Real.rpow_add hr_pos]; congr 1; ring
        _ < r ^ (D_pow : ℝ) := Real.rpow_lt_rpow_of_exponent_gt hr_pos hr_lt1 (by linarith)
        _ = thresh := by rw [Real.rpow_natCast]
    let TinyQ : Set (Mat 4 2 × Z 4 2) := {p ∈ E₀ | massQ fam.σ N_rec p.2 < thresh}
    let TinyP : Set (Mat 4 2 × Z 4 2) := {p ∈ E₀ | massP fam.σ N_rec p.1 p.2 < thresh}
    let GoodN : Set (Mat 4 2 × Z 4 2) :=
      {p ∈ E₀ | thresh ≤ massQ fam.σ N_rec p.2 ∧ thresh ≤ massP fam.σ N_rec p.1 p.2}
    -- (a) `TinyQ` bound:
    have hTinyQ : (@jointLaw 4 2 fam.σ fam.hSFin) TinyQ ≤ ENNReal.ofReal (C_tiny_Q * r ^ 2) := by
      set Mq : ℤ := ⌈(2 : ℝ) ^ N_rec * R_src⌉ + 1
      let box1 : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-Mq) Mq
      let box2 : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-Mq) Mq
      let cubes := box1 ×ˢ box2
      let smallCubes := cubes.filter fun q ↦ (spatialAvg fam.σ (cube N_rec q)).toReal < thresh
      have hsub_Q : TinyQ ⊆ univ ×ˢ ⋃ q ∈ smallCubes, cube N_rec q := by
        intro ⟨A, x⟩ ⟨⟨_, hxK, _, _⟩, hlt⟩
        refine ⟨mem_univ A, mem_biUnion (x := cell N_rec x) ?_ (show x ∈ cube N_rec (cell N_rec x) from rfl)⟩
        rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨?_, hlt⟩
        rw [Finset.mem_product]
        have hxR := hRK hxK
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hxR
        have hfl : ∀ u : ℝ, |u| ≤ RK → -Mq ≤ ⌊(2 : ℝ) ^ N_rec * u⌋ ∧ ⌊(2 : ℝ) ^ N_rec * u⌋ ≤ Mq := by
          intro u hu
          have hu' : |u| ≤ R_src := hu.trans (le_max_left RK 1)
          have hsc : |(2 : ℝ) ^ N_rec * u| ≤ (2 : ℝ) ^ N_rec * R_src := by
            rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left hu' (by positivity)
          rw [abs_le] at hsc
          have hf1 := Int.floor_le ((2 : ℝ) ^ N_rec * u)
          have hf2 := Int.lt_floor_add_one ((2 : ℝ) ^ N_rec * u)
          have hceil := Int.le_ceil ((2 : ℝ) ^ N_rec * R_src)
          have hMq : (Mq : ℝ) = (⌈(2 : ℝ) ^ N_rec * R_src⌉ : ℝ) + 1 := by dsimp [Mq]; push_cast; rfl
          constructor
          · have h1 : ((-Mq - 1 : ℤ) : ℝ) < (⌊(2 : ℝ) ^ N_rec * u⌋ : ℝ) := by push_cast; linarith
            have : -Mq - 1 < ⌊(2 : ℝ) ^ N_rec * u⌋ := by exact_mod_cast h1
            omega
          · have h1 : (⌊(2 : ℝ) ^ N_rec * u⌋ : ℝ) < ((Mq + 1 : ℤ) : ℝ) := by push_cast; linarith
            have : ⌊(2 : ℝ) ^ N_rec * u⌋ < Mq + 1 := by exact_mod_cast h1
            omega
        constructor
        · rw [Fintype.mem_piFinset]; intro a; rw [Finset.mem_Icc]
          exact hfl (x.1 a) ((PiLp.norm_apply_le x.1 a).trans hxR.1)
        · rw [Fintype.mem_piFinset]; intro b; rw [Finset.mem_Icc]
          exact hfl (x.2 b) ((PiLp.norm_apply_le x.2 b).trans hxR.2)
      have hcard_le : (cubes.card : ℝ) ≤ C_tiny_Q * ((2 : ℝ) ^ N_rec) ^ 6 := by
        have hMq_nn : 0 ≤ Mq := by
          have : (0 : ℤ) ≤ ⌈(2 : ℝ) ^ N_rec * R_src⌉ := Int.ceil_nonneg (by positivity)
          dsimp [Mq]; omega
        have hIcc : ((Finset.Icc (-Mq) Mq).card : ℝ) ≤ (2 * R_src + 5) * (2 : ℝ) ^ N_rec := by
          rw [Int.card_Icc]
          have hcast : ((Mq + 1 - -Mq).toNat : ℝ) = (2 * Mq + 1 : ℤ) := by
            have h1 : (Mq + 1 - -Mq).toNat = (2 * Mq + 1).toNat := by congr 1; omega
            rw [h1]; exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [hcast]
          have hceil_lt := Int.ceil_lt_add_one ((2 : ℝ) ^ N_rec * R_src)
          have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ N_rec := one_le_pow₀ (by norm_num)
          have hMq_r : (Mq : ℝ) = (⌈(2 : ℝ) ^ N_rec * R_src⌉ : ℝ) + 1 := by dsimp [Mq]; push_cast; rfl
          push_cast; linarith
        have h1 : (box1.card : ℝ) = ((Finset.Icc (-Mq) Mq).card : ℝ) ^ 4 := by
          dsimp [box1]; rw [Fintype.card_piFinset]; simp
        have h2 : (box2.card : ℝ) = ((Finset.Icc (-Mq) Mq).card : ℝ) ^ 2 := by
          dsimp [box2]; rw [Fintype.card_piFinset]; simp
        dsimp [cubes, C_tiny_Q]
        rw [Finset.card_product, Nat.cast_mul, h1, h2, ← pow_add, ← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hIcc 6
      have hmeas_U : MeasurableSet (⋃ q ∈ smallCubes, cube N_rec q) :=
        Finset.measurableSet_biUnion _ fun q _ ↦ measurableSet_cube_match N_rec q
      have hjl_eq : (@jointLaw 4 2 fam.σ fam.hSFin) (univ ×ˢ ⋃ q ∈ smallCubes, cube N_rec q) =
          spatialAvg fam.σ (⋃ q ∈ smallCubes, cube N_rec q) := by
        unfold jointLaw spatialAvg
        rw [Measure.compProd_apply (MeasurableSet.univ.prod hmeas_U),
          Measure.bind_apply hmeas_U fam.σ.measurable.aemeasurable]
        refine lintegral_congr fun A ↦ by congr 1; ext x; simp
      calc (@jointLaw 4 2 fam.σ fam.hSFin) TinyQ
          ≤ spatialAvg fam.σ (⋃ q ∈ smallCubes, cube N_rec q) := hjl_eq ▸ measure_mono hsub_Q
        _ ≤ ∑ q ∈ smallCubes, spatialAvg fam.σ (cube N_rec q) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _q ∈ smallCubes, ENNReal.ofReal thresh := Finset.sum_le_sum fun q hq ↦ by
            rw [← ENNReal.ofReal_toReal (measure_ne_top (spatialAvg fam.σ) _)]
            exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hq).2.le
        _ = (smallCubes.card : ℝ≥0∞) * ENNReal.ofReal thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (cubes.card : ℝ≥0∞) * ENNReal.ofReal thresh := by gcongr; exact Finset.filter_subset _ _
        _ ≤ ENNReal.ofReal (C_tiny_Q * ((2 : ℝ) ^ N_rec) ^ 6) * ENNReal.ofReal thresh := by
            rw [← ENNReal.ofReal_natCast]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard_le) _
        _ = ENNReal.ofReal (C_tiny_Q * (((2 : ℝ) ^ N_rec) ^ 6 * thresh)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (C_tiny_Q * r ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hpow : ((2 : ℝ) ^ N_rec) ^ 6 * thresh = r ^ (L + 2) := by
              dsimp [thresh, N_rec, D_pow, r]
              rw [show 7 * L + 2 = L * 6 + (L + 2) by ring, pow_add, ← mul_assoc,
                ← pow_mul, ← pow_mul, inv_pow,
                show L * n * 6 = n * (L * 6) by ring,
                mul_inv_cancel₀ (by positivity), one_mul]
            rw [hpow]; exact pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
    -- (b) `TinyP` bound:
    have hTinyP : (@jointLaw 4 2 fam.σ fam.hSFin) TinyP ≤ ENNReal.ofReal (C_tiny_P * r ^ 2) := by
      set Mp : ℤ := ⌈(2 : ℝ) ^ N_rec * R_out⌉ + 1
      let ocubes : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-Mp) Mp
      have hcard_p : (ocubes.card : ℝ) ≤ (2 * R_out + 5) ^ 2 * ((2 : ℝ) ^ N_rec) ^ 2 := by
        have hMp_nn : 0 ≤ Mp := by
          have : (0 : ℤ) ≤ ⌈(2 : ℝ) ^ N_rec * R_out⌉ := Int.ceil_nonneg (by positivity)
          dsimp [Mp]; omega
        have hIcc : ((Finset.Icc (-Mp) Mp).card : ℝ) ≤ (2 * R_out + 5) * (2 : ℝ) ^ N_rec := by
          rw [Int.card_Icc]
          have hcast : ((Mp + 1 - -Mp).toNat : ℝ) = (2 * Mp + 1 : ℤ) := by
            have h1 : (Mp + 1 - -Mp).toNat = (2 * Mp + 1).toNat := by congr 1; omega
            rw [h1]; exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [hcast]
          have hceil_lt := Int.ceil_lt_add_one ((2 : ℝ) ^ N_rec * R_out)
          have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ N_rec := one_le_pow₀ (by norm_num)
          have hMp_r : (Mp : ℝ) = (⌈(2 : ℝ) ^ N_rec * R_out⌉ : ℝ) + 1 := by dsimp [Mp]; push_cast; rfl
          push_cast; linarith
        dsimp [ocubes]; rw [Fintype.card_piFinset]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_pow, ← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hIcc 2
      have hTinyP_m : MeasurableSet TinyP := hE₀_meas.inter (measurableSet_lt (measurable_massP fam.σ N_rec) measurable_const)
      have hslice_A : ∀ A : Mat 4 2,
          fam.σ A (Prod.mk A ⁻¹' TinyP) ≤
            (box 4 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 2)) A := by
        intro A
        by_cases hA : A ∈ box 4 2 fam.b
        · rw [indicator_of_mem hA]
          have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          let smallO := ocubes.filter fun o ↦ (outputPush fam.σ A (outputCube N_rec o)).toReal < thresh
          have hsub_P : Prod.mk A ⁻¹' TinyP ⊆ PA A ⁻¹' ⋃ o ∈ smallO, outputCube N_rec o := by
            intro x hx
            refine mem_biUnion (x := outputCell N_rec (PA A x)) ?_ (show PA A x ∈ outputCube N_rec (outputCell N_rec (PA A x)) from rfl)
            rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨?_, hx.2⟩
            rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
            have hxR := hRK hx.1.2.1
            rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hxR
            have hcoord : |PA A x i| ≤ R_out := by
              change |x.2 i - ∑ l : Fin 4, A i l * x.1 l| ≤ R_out
              have h1 : |x.2 i| ≤ R_src := ((PiLp.norm_apply_le x.2 i).trans hxR.2).trans (le_max_left RK 1)
              have h2 : |∑ l : Fin 4, A i l * x.1 l| ≤ (4 : ℝ) * fam.b * R_src := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                calc ∑ l : Fin 4, |A i l * x.1 l| ≤ ∑ _l : Fin 4, fam.b * R_src := Finset.sum_le_sum fun l _ ↦ by
                      rw [abs_mul]; exact mul_le_mul (hA i l) (((PiLp.norm_apply_le x.1 l).trans hxR.1).trans (le_max_left RK 1))
                        (abs_nonneg _) fam.hb.le
                  _ = (4 : ℝ) * (fam.b * R_src) := by simp
                  _ = _ := by ring
              have htri := abs_sub (x.2 i) (∑ l : Fin 4, A i l * x.1 l)
              dsimp [R_out]; linarith
            have hsc : |(2 : ℝ) ^ N_rec * PA A x i| ≤ (2 : ℝ) ^ N_rec * R_out := by
              rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left hcoord (by positivity)
            rw [abs_le] at hsc
            have hf1 := Int.floor_le ((2 : ℝ) ^ N_rec * PA A x i)
            have hf2 := Int.lt_floor_add_one ((2 : ℝ) ^ N_rec * PA A x i)
            have hceil := Int.le_ceil ((2 : ℝ) ^ N_rec * R_out)
            have hMp : (Mp : ℝ) = (⌈(2 : ℝ) ^ N_rec * R_out⌉ : ℝ) + 1 := by dsimp [Mp]; push_cast; rfl
            change -Mp ≤ ⌊(2 : ℝ) ^ N_rec * PA A x i⌋ ∧ ⌊(2 : ℝ) ^ N_rec * PA A x i⌋ ≤ Mp
            constructor
            · have h1 : ((-Mp - 1 : ℤ) : ℝ) < (⌊(2 : ℝ) ^ N_rec * PA A x i⌋ : ℝ) := by push_cast; linarith
              have : -Mp - 1 < ⌊(2 : ℝ) ^ N_rec * PA A x i⌋ := by exact_mod_cast h1
              omega
            · have h1 : (⌊(2 : ℝ) ^ N_rec * PA A x i⌋ : ℝ) < ((Mp + 1 : ℤ) : ℝ) := by push_cast; linarith
              have : ⌊(2 : ℝ) ^ N_rec * PA A x i⌋ < Mp + 1 := by exact_mod_cast h1
              omega
          have hmeas_O : MeasurableSet (⋃ o ∈ smallO, outputCube N_rec o) :=
            Finset.measurableSet_biUnion _ fun o _ ↦ measurableSet_outputCube_match N_rec o
          have hfin_O : ∀ o, outputPush fam.σ A (outputCube N_rec o) ≠ ⊤ := fun o ↦ by
            unfold outputPush; refine (measure_mono (subset_univ _)).trans_lt ?_ |>.ne
            rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
            exact (fam.hmass A).trans_lt ENNReal.ofReal_lt_top
          calc fam.σ A (Prod.mk A ⁻¹' TinyP)
              ≤ fam.σ A (PA A ⁻¹' ⋃ o ∈ smallO, outputCube N_rec o) := measure_mono hsub_P
            _ = outputPush fam.σ A (⋃ o ∈ smallO, outputCube N_rec o) := (Measure.map_apply hPA_m hmeas_O).symm
            _ ≤ ∑ o ∈ smallO, outputPush fam.σ A (outputCube N_rec o) := measure_biUnion_finset_le _ _
            _ ≤ ∑ _o ∈ smallO, ENNReal.ofReal thresh := Finset.sum_le_sum fun o ho ↦ by
                rw [← ENNReal.ofReal_toReal (hfin_O o)]; exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp ho).2.le
            _ = (smallO.card : ℝ≥0∞) * ENNReal.ofReal thresh := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (ocubes.card : ℝ≥0∞) * ENNReal.ofReal thresh := by gcongr; exact Finset.filter_subset _ _
            _ ≤ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * ((2 : ℝ) ^ N_rec) ^ 2) * ENNReal.ofReal thresh := by
                rw [← ENNReal.ofReal_natCast]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard_p) _
            _ = ENNReal.ofReal ((2 * R_out + 5) ^ 2 * (((2 : ℝ) ^ N_rec) ^ 2 * thresh)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            _ ≤ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 2) := by
                apply ENNReal.ofReal_le_ofReal
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hpow : ((2 : ℝ) ^ N_rec) ^ 2 * thresh = r ^ (5 * L + 2) := by
                  dsimp [thresh, N_rec, D_pow, r]
                  rw [show 7 * L + 2 = L * 2 + (5 * L + 2) by ring, pow_add, ← mul_assoc,
                    ← pow_mul, ← pow_mul, inv_pow,
                    show L * n * 2 = n * (L * 2) by ring,
                    mul_inv_cancel₀ (by positivity), one_mul]
                rw [hpow]; exact pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
        · rw [indicator_of_notMem hA, fam.hzero A hA]; simp
      rw [jointLaw, Measure.compProd_apply hTinyP_m]
      calc ∫⁻ A, fam.σ A (Prod.mk A ⁻¹' TinyP) ∂volume
          ≤ ∫⁻ A, (box 4 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 2)) A ∂volume :=
            lintegral_mono hslice_A
        _ = ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 2) * volume (box 4 2 fam.b) := by
            rw [lintegral_indicator hbox_meas, setLIntegral_const]
        _ = ENNReal.ofReal (C_tiny_P * r ^ 2) := by
            rw [volume_box_match 4 2 fam.hb.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [C_tiny_P, Vbox_vol]; ring
    -- (c) Monotone record decomposition on `GoodN` over `0 ≤ i ≤ N_rec`:
    let binIdx : ℝ → Fin (B + 1) := fun v ↦
      ⟨(Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card,
        Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)))⟩
    have hbin_anti : Antitone binIdx := fun u v huv ↦ by
      change (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card ≤
        (Finset.univ.filter fun b : Fin B ↦ u ≤ M₀ * ρ ^ (b.1 + 1)).card
      exact Finset.card_le_card fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; linarith
    have hbin_bounds : ∀ v : ℝ, thresh ≤ v → v ≤ M₀ →
        ρ * (M₀ * ρ ^ (binIdx v).1) < v ∧ v ≤ M₀ * ρ ^ (binIdx v).1 := by
      intro v hv_lo hv_hi
      set c := (binIdx v).1
      have hlt_B : c < B := by
        by_contra hge
        have hEqB : (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card = B :=
          le_antisymm (by simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1))) (not_lt.mp hge)
        have hB_pos : 0 < B := Nat.succ_pos _
        have hall := Finset.eq_univ_of_card (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)) (by simpa [Fintype.card_fin] using hEqB)
        have hmem : (⟨B - 1, Nat.sub_lt hB_pos zero_lt_one⟩ : Fin B) ∈
            Finset.univ.filter (fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)) := by rw [hall]; exact Finset.mem_univ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [show B - 1 + 1 = B by omega] at hmem; linarith [hbin_cover]
      have hhi : v ≤ M₀ * ρ ^ c := by
        rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
        · rw [hc0, pow_zero, mul_one]; exact hv_hi
        · by_contra hgt; push Not at hgt
          have hsub : Finset.univ.filter (fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)) ⊆
              Finset.univ.filter (fun b : Fin B ↦ b.1 < c - 1) := by
            intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            by_contra hge
            have hpow : ρ ^ (b.1 + 1) ≤ ρ ^ c := pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)
            linarith [mul_le_mul_of_nonneg_left hpow hM₀_pos.le]
          have hcard_lt : (Finset.univ.filter (fun b : Fin B ↦ b.1 < c - 1)).card ≤ c - 1 := by
            have hbij : (Finset.univ.filter (fun b : Fin B ↦ b.1 < c - 1)).card = (Finset.range (c - 1)).card :=
              Finset.card_bij (fun b _ ↦ b.1) (fun b hb ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; simp [hb])
                (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ by simp only [Finset.mem_range] at hm; exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩)
            rw [hbij, Finset.card_range]
          have := (Finset.card_le_card hsub).trans hcard_lt
          change c ≤ c - 1 at this; omega
      have hlo : M₀ * ρ ^ (c + 1) < v := by
        by_contra hle; push Not at hle
        have hsub : Finset.univ.filter (fun b : Fin B ↦ b.1 ≤ c) ⊆
            Finset.univ.filter (fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)) := by
          intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          have hpow : ρ ^ (c + 1) ≤ ρ ^ (b.1 + 1) := pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)
          linarith [mul_le_mul_of_nonneg_left hpow hM₀_pos.le]
        have hcard_ge : c + 1 ≤ (Finset.univ.filter (fun b : Fin B ↦ b.1 ≤ c)).card := by
          have hbij : (Finset.univ.filter (fun b : Fin B ↦ b.1 ≤ c)).card = (Finset.range (c + 1)).card :=
            Finset.card_bij (fun b _ ↦ b.1) (fun b hb ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; simp; omega)
              (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ by simp only [Finset.mem_range] at hm; exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩)
          rw [hbij, Finset.card_range]
        have := hcard_ge.trans (Finset.card_le_card hsub)
        change c + 1 ≤ c at this; omega
      exact ⟨by rw [pow_succ'] at hlo; linarith, hhi⟩
    let Rec := {f : Fin (N_rec + 1) → Fin (B + 1) // Monotone f} × {f : Fin (N_rec + 1) → Fin (B + 1) // Monotone f}
    let Erec : Rec → Set (Mat 4 2 × Z 4 2) := fun rec ↦
      {p ∈ GoodN | (∀ i : Fin (N_rec + 1), binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i) ∧
        (∀ i : Fin (N_rec + 1), binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i)}
    have hErec_meas : ∀ rec : Rec, MeasurableSet (Erec rec) := by
      intro rec
      have hGoodN_meas : MeasurableSet GoodN :=
        hE₀_meas.inter ((measurableSet_le measurable_const ((measurable_massQ fam.σ N_rec).comp measurable_snd)).inter
          (measurableSet_le measurable_const (measurable_massP fam.σ N_rec)))
      have hbin_m : Measurable binIdx := by
        refine measurable_to_countable' fun c ↦ ?_
        have hEq : binIdx ⁻¹' {c} = {v : ℝ | (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card = c.1} := by
          ext v; simp [binIdx, Fin.ext_iff]
        rw [hEq]
        have hfin_m : Measurable fun v : ℝ ↦ ∑ b : Fin B, if v ≤ M₀ * ρ ^ (b.1 + 1) then (1 : ℕ) else 0 :=
          Finset.measurable_sum Finset.univ fun b _ ↦
            measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const
        have hcard_eq : (fun v : ℝ ↦ (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card) =
            fun v ↦ ∑ b : Fin B, if v ≤ M₀ * ρ ^ (b.1 + 1) then (1 : ℕ) else 0 := by ext v; simp [Finset.sum_boole]
        change MeasurableSet ((fun v : ℝ ↦ (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card) ⁻¹' {c.1})
        rw [hcard_eq]; exact hfin_m (measurableSet_singleton c.1)
      have hQ_m : MeasurableSet {p : Mat 4 2 × Z 4 2 | ∀ i : Fin (N_rec + 1), binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i} := by
        rw [show {p : Mat 4 2 × Z 4 2 | ∀ i : Fin (N_rec + 1), binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i} =
            ⋂ i : Fin (N_rec + 1), {p | binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i} by ext p; simp]
        exact MeasurableSet.iInter fun i ↦ (hbin_m.comp ((measurable_massQ fam.σ i.1).comp measurable_snd)) (measurableSet_singleton _)
      have hP_m : MeasurableSet {p : Mat 4 2 × Z 4 2 | ∀ i : Fin (N_rec + 1), binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i} := by
        rw [show {p : Mat 4 2 × Z 4 2 | ∀ i : Fin (N_rec + 1), binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i} =
            ⋂ i : Fin (N_rec + 1), {p | binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i} by ext p; simp]
        exact MeasurableSet.iInter fun i ↦ (hbin_m.comp (measurable_massP fam.σ i.1)) (measurableSet_singleton _)
      exact hGoodN_meas.inter (hQ_m.inter hP_m)
    have hGoodN_cov : GoodN ⊆ ⋃ rec : Rec, Erec rec := fun p hp ↦
      mem_iUnion.mpr ⟨(⟨fun i ↦ binIdx (massQ fam.σ i.1 p.2), fun _ _ hij ↦ hbin_anti (massQ_anti fam hij p.2)⟩,
        ⟨fun i ↦ binIdx (massP fam.σ i.1 p.1 p.2), fun _ _ hij ↦ hbin_anti (massP_anti fam hij p.1 p.2)⟩),
        ⟨hp, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    have hRec_disj : Pairwise (Function.onFun Disjoint Erec) := by
      intro r1 r2 hne; rw [Function.onFun, Set.disjoint_left]; intro p hp1 hp2; apply hne
      ext i
      · exact congrArg Fin.val ((hp1.2.1 i).symm.trans (hp2.2.1 i))
      · exact congrArg Fin.val ((hp1.2.2 i).symm.trans (hp2.2.2 i))
    -- Per-record bound via restoration + `hpair` + Markov:
    have hrec_bound : ∀ rec : Rec,
        (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n ∩ Erec rec) ≤
          ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) +
          ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) *
            (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) := by
      intro rec
      by_cases hemp : (Erec rec).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hemp
        let μ' : Measure (Z 4 2) := ((@jointLaw 4 2 fam.σ fam.hSFin).restrict (Erec rec)).map Prod.snd
        have hμ'_univ : μ' univ = (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) := by
          dsimp [μ']; rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
            Measure.restrict_apply MeasurableSet.univ, univ_inter]
        let Q_top : ℕ → ℝ := fun i ↦ if h : i ≤ N_rec then M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le h⟩).1 else 0
        let P_top : ℕ → ℝ := fun i ↦ if h : i ≤ N_rec then M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le h⟩).1 else 0
        have hQP_nn : ∀ i ≤ N_rec, 0 ≤ Q_top i ∧ 0 ≤ P_top i := fun i hi ↦ by
          dsimp [Q_top, P_top]; rw [dif_pos hi, dif_pos hi]; exact ⟨by positivity, by positivity⟩
        have hQ_bd : ∀ i ≤ N_rec, ∀ q, μ' (cube i q) ≤ ENNReal.ofReal (Q_top i) := by
          intro i hi q
          by_cases hhit : ∃ p ∈ Erec rec, p.2 ∈ cube i q
          · obtain ⟨p, hp, hpx⟩ := hhit
            have hq_eq : q = cell i p.2 := hpx.symm
            have hbd : massQ fam.σ i p.2 ≤ M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1 := by
              have hlo : thresh ≤ massQ fam.σ i p.2 := hp.1.2.1.trans (massQ_anti fam hi p.2)
              have h := (hbin_bounds _ hlo (hQ_le_M0 i p.2)).2
              rwa [hp.2.1 ⟨i, Nat.lt_succ_of_le hi⟩] at h
            have hle_avg : μ' (cube i q) ≤ spatialAvg fam.σ (cube i q) := by
              dsimp [μ']; rw [Measure.map_apply measurable_snd (measurableSet_cube_match i q),
                Measure.restrict_apply ((measurableSet_cube_match i q).preimage measurable_snd)]
              calc (@jointLaw 4 2 fam.σ fam.hSFin) (Prod.snd ⁻¹' cube i q ∩ Erec rec)
                  ≤ (@jointLaw 4 2 fam.σ fam.hSFin) (univ ×ˢ cube i q) := measure_mono fun z hz ↦ ⟨mem_univ _, hz.1⟩
                _ = spatialAvg fam.σ (cube i q) := by
                    unfold jointLaw spatialAvg
                    rw [Measure.compProd_apply (MeasurableSet.univ.prod (measurableSet_cube_match i q)),
                      Measure.bind_apply (measurableSet_cube_match i q) fam.σ.measurable.aemeasurable]
                    refine lintegral_congr fun A ↦ by congr 1; ext x; simp
            refine hle_avg.trans ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top (spatialAvg fam.σ) _), hq_eq]
            apply ENNReal.ofReal_le_ofReal; dsimp [Q_top]; rw [dif_pos hi]; exact hbd
          · dsimp [μ']; rw [Measure.map_apply measurable_snd (measurableSet_cube_match i q),
              Measure.restrict_apply ((measurableSet_cube_match i q).preimage measurable_snd)]
            have he : Prod.snd ⁻¹' cube i q ∩ Erec rec = ∅ := by
              ext p; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
              rintro ⟨h1, h2⟩; exact hhit ⟨p, h2, h1⟩
            rw [he, measure_empty]; exact zero_le
        have hP_bd : ∀ A ∈ box 4 2 fam.b, ∀ i ≤ N_rec, ∀ r_out,
            ((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A) (outputCube i r_out) ≤
              ENNReal.ofReal (P_top i) := by
          intro A _ i hi r_out
          have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_apply hPA_m (measurableSet_outputCube_match i r_out),
            Measure.restrict_apply (hPA_m (measurableSet_outputCube_match i r_out))]
          by_cases hhit : ∃ x ∈ Prod.mk A ⁻¹' Erec rec, PA A x ∈ outputCube i r_out
          · obtain ⟨x, hx, hxo⟩ := hhit
            have hr_eq : r_out = outputCell i (PA A x) := hxo.symm
            have hbd : massP fam.σ i A x ≤ M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1 := by
              have hlo : thresh ≤ massP fam.σ i A x := hx.1.2.2.trans (massP_anti fam hi A x)
              have h := (hbin_bounds _ hlo (hP_le_M0 i A x)).2
              rwa [hx.2.2 ⟨i, Nat.lt_succ_of_le hi⟩] at h
            have hle_out : fam.σ A (PA A ⁻¹' outputCube i r_out ∩ Prod.mk A ⁻¹' Erec rec) ≤
                outputPush fam.σ A (outputCube i r_out) := by
              unfold outputPush; rw [Measure.map_apply hPA_m (measurableSet_outputCube_match i r_out)]
              exact measure_mono inter_subset_left
            have hfin : outputPush fam.σ A (outputCube i r_out) ≠ ⊤ := by
              unfold outputPush; rw [Measure.map_apply hPA_m (measurableSet_outputCube_match i r_out)]
              exact ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top |>.ne
            refine hle_out.trans ?_
            rw [← ENNReal.ofReal_toReal hfin, hr_eq]
            apply ENNReal.ofReal_le_ofReal; dsimp [P_top]; rw [dif_pos hi]; exact hbd
          · have he : PA A ⁻¹' outputCube i r_out ∩ Prod.mk A ⁻¹' Erec rec = ∅ := by
              ext x; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
              rintro ⟨h1, h2⟩; exact hhit ⟨x, h2, h1⟩
            rw [he, measure_empty]; exact zero_le
        have hQP_prod : ∀ i ≤ N_rec, Q_top i * P_top i ≤ C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp := by
          intro i hi
          dsimp [Q_top, P_top]; rw [dif_pos hi, dif_pos hi]
          by_cases hiJ : J_start ≤ i
          · have hq_lo := (hbin_bounds _ (hp₀.1.2.1.trans (massQ_anti fam hi p₀.2)) (hQ_le_M0 i p₀.2)).1
            have hp_lo := (hbin_bounds _ (hp₀.1.2.2.trans (massP_anti fam hi p₀.1 p₀.2)) (hP_le_M0 i p₀.1 p₀.2)).1
            rw [hp₀.2.1 ⟨i, Nat.lt_succ_of_le hi⟩] at hq_lo
            rw [hp₀.2.2 ⟨i, Nat.lt_succ_of_le hi⟩] at hp_lo
            have hmul_lo : (ρ * (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) *
                (ρ * (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp :=
              (mul_le_mul hq_lo.le hp_lo.le (by positivity) ENNReal.toReal_nonneg).trans (hp₀.1.1.2.2.1 i hiJ)
            have hρ2 : ρ * ρ * r ^ (-2 * ε) = 1 := by
              dsimp [ρ]; rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
              have : ε + ε + -2 * ε = 0 := by ring
              rw [this, Real.rpow_zero]
            have h1 : (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) *
                (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) ≤ r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp := by
              calc _ = (ρ * ρ * r ^ (-2 * ε)) * ((M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) *
                      (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) := by rw [hρ2, one_mul]
                _ = r ^ (-2 * ε) * ((ρ * (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) *
                      (ρ * (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1))) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hmul_lo (by positivity)
            exact h1.trans (by
              calc r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp = 1 * (r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) := by ring
                _ ≤ C_rec * (r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) := mul_le_mul_of_nonneg_right hCrec1 (by positivity)
                _ = _ := by ring)
          · push Not at hiJ
            have hle1 : ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1 ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
            have hle2 : ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1 ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
            have hr_ge1 : 1 ≤ r ^ (-2 * ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos hr_lt1.le (by linarith)
            have hi_ge : ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp :=
              Real.rpow_le_rpow (by positivity) (pow_le_pow_of_le_one (by positivity) (by norm_num) hiJ.le) (by linarith)
            have hcancel : ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp = 1 := by
              rw [← Real.mul_rpow (by positivity) (by positivity), inv_pow, mul_inv_cancel₀ (by positivity), Real.one_rpow]
            calc (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) * (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)
                ≤ (M₀ * 1) * (M₀ * 1) := mul_le_mul (mul_le_mul_of_nonneg_left hle1 hM₀_pos.le)
                  (mul_le_mul_of_nonneg_left hle2 hM₀_pos.le) (by positivity) (by positivity)
              _ = M₀ ^ 2 * (((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp) * 1 := by rw [hcancel]; ring
              _ ≤ (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * r ^ (-2 * ε) := by
                  have h1 : M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp ≤
                      M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ i) ^ j_exp :=
                    mul_le_mul_of_nonneg_left hi_ge (by positivity)
                  calc M₀ ^ 2 * (((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp) * 1
                      = (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp) * 1 := by ring
                    _ ≤ _ := mul_le_mul h1 hr_ge1 zero_le_one (by positivity)
              _ ≤ C_rec * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * r ^ (-2 * ε) := by gcongr; exact le_max_right _ _
              _ = _ := by ring
        have hpair_rec := hpair (Erec rec) (hErec_meas rec) n hn1 hCrec1 Q_top P_top hQP_nn ⟨hQ_bd, hP_bd, hQP_prod⟩
        -- Cell restoration (`DropQ`, `DropP`) + Markov on `KeptBad`:
        let DropQ : Set (Mat 4 2 × Z 4 2) :=
          {p ∈ Erec rec | μ' (cube n (cell n p.2)) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n p.2))}
        let DropP : Set (Mat 4 2 × Z 4 2) :=
          {p ∈ Erec rec | ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1)
              (outputCube n (outputCell n (PA p.1 p.2))) <
            ENNReal.ofReal (r ^ ε) * outputPush fam.σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))}
        let KeptBad : Set (Mat 4 2 × Z 4 2) := (Bad n ∩ Erec rec) \ (DropQ ∪ DropP)
        have hDropQ_m : MeasurableSet DropQ := by
          have h1 : Measurable fun p : Mat 4 2 × Z 4 2 ↦ μ' (cube n (cell n p.2)) :=
            (Measurable.of_discrete (f := fun q ↦ μ' (cube n q))).comp ((measurable_cell_match n).comp measurable_snd)
          have h2 : Measurable fun p : Mat 4 2 × Z 4 2 ↦ spatialAvg fam.σ (cube n (cell n p.2)) :=
            (Measurable.of_discrete (f := fun q ↦ spatialAvg fam.σ (cube n q))).comp ((measurable_cell_match n).comp measurable_snd)
          exact (hErec_meas rec).inter (measurableSet_lt h1 (measurable_const.mul h2))
        have hDropQ_le : (@jointLaw 4 2 fam.σ fam.hSFin) DropQ ≤ ENNReal.ofReal (r ^ ε * μ_tot) := by
          let badX : Set (Z 4 2) :=
            {x | μ' (cube n (cell n x)) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n x))}
          have hbadX_m : MeasurableSet badX := by
            have h1 : Measurable fun x : Z 4 2 ↦ μ' (cube n (cell n x)) :=
              (Measurable.of_discrete (f := fun q ↦ μ' (cube n q))).comp (measurable_cell_match n)
            have h2 : Measurable fun x : Z 4 2 ↦ spatialAvg fam.σ (cube n (cell n x)) :=
              (Measurable.of_discrete (f := fun q ↦ spatialAvg fam.σ (cube n q))).comp (measurable_cell_match n)
            exact measurableSet_lt h1 (measurable_const.mul h2)
          have hsub : DropQ ⊆ Prod.snd ⁻¹' badX ∩ Erec rec := fun p hp ↦ ⟨hp.2, hp.1⟩
          calc (@jointLaw 4 2 fam.σ fam.hSFin) DropQ
              ≤ (@jointLaw 4 2 fam.σ fam.hSFin) (Prod.snd ⁻¹' badX ∩ Erec rec) := measure_mono hsub
            _ = μ' badX := by
                dsimp [μ']; rw [Measure.map_apply measurable_snd hbadX_m, Measure.restrict_apply (hbadX_m.preimage measurable_snd)]
            _ ≤ ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ univ :=
                cell_restoration_general μ' (spatialAvg fam.σ) (cell n) (measurableSet_cube_match n) (ENNReal.ofReal (r ^ ε))
            _ = ENNReal.ofReal (r ^ ε * μ_tot) := by
                have havg_eq : spatialAvg fam.σ univ = (@jointLaw 4 2 fam.σ fam.hSFin) univ := by
                  unfold spatialAvg jointLaw
                  rw [Measure.bind_apply MeasurableSet.univ fam.σ.measurable.aemeasurable,
                    Measure.compProd_apply MeasurableSet.univ]
                  refine lintegral_congr fun A ↦ by rfl
                rw [havg_eq, ← ENNReal.ofReal_toReal (measure_ne_top (@jointLaw 4 2 fam.σ fam.hSFin) univ),
                  ← ENNReal.ofReal_mul (by positivity)]
        have hDropP_m : MeasurableSet DropP := by
          have h1 : Measurable fun p : Mat 4 2 × Z 4 2 ↦
              ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1) (outputCube n (outputCell n (PA p.1 p.2))) := by
            have hEq : (fun p : Mat 4 2 × Z 4 2 ↦
                ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1) (outputCube n (outputCell n (PA p.1 p.2)))) =
                fun p ↦ ∑' r_out : Fin 2 → ℤ,
                  ({q : Mat 4 2 × Z 4 2 | outputCell n (PA q.1 q.2) = r_out}).indicator
                    (fun q ↦ (fam.σ q.1) (PA q.1 ⁻¹' outputCube n r_out ∩ Prod.mk q.1 ⁻¹' Erec rec)) p := by
              ext ⟨A, x⟩
              have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
              rw [tsum_eq_single (outputCell n (PA A x))]
              · rw [indicator_of_mem rfl, Measure.map_apply hPA_m (measurableSet_outputCube_match n _),
                  Measure.restrict_apply (hPA_m (measurableSet_outputCube_match n _))]
              · intro r' hr'; rw [indicator_of_notMem (by simpa using hr'.symm)]
            rw [hEq]
            have hterm_m : ∀ r_out : Fin 2 → ℤ, Measurable fun q : Mat 4 2 × Z 4 2 ↦
                ({p : Mat 4 2 × Z 4 2 | outputCell n (PA p.1 p.2) = r_out}).indicator
                  (fun p ↦ (fam.σ p.1) (PA p.1 ⁻¹' outputCube n r_out ∩ Prod.mk p.1 ⁻¹' Erec rec)) q := fun r_out ↦ by
              have hs1 : MeasurableSet {p : Mat 4 2 × Z 4 2 | outputCell n (PA p.1 p.2) = r_out} :=
                (measurableSet_outputCube_match n r_out).preimage measurable_PA_joint
              have hE_r : MeasurableSet ({p : Mat 4 2 × Z 4 2 | PA p.1 p.2 ∈ outputCube n r_out} ∩ Erec rec) :=
                ((measurableSet_outputCube_match n r_out).preimage measurable_PA_joint).inter (hErec_meas rec)
              exact ((Kernel.measurable_kernel_prodMk_left hE_r).comp measurable_fst).indicator hs1
            have hEq_sup : (fun p ↦ ∑' r_out : Fin 2 → ℤ,
                ({q : Mat 4 2 × Z 4 2 | outputCell n (PA q.1 q.2) = r_out}).indicator
                  (fun q ↦ (fam.σ q.1) (PA q.1 ⁻¹' outputCube n r_out ∩ Prod.mk q.1 ⁻¹' Erec rec)) p) =
                fun p ↦ ⨆ s : Finset (Fin 2 → ℤ), ∑ r_out ∈ s,
                  ({q : Mat 4 2 × Z 4 2 | outputCell n (PA q.1 q.2) = r_out}).indicator
                    (fun q ↦ (fam.σ q.1) (PA q.1 ⁻¹' outputCube n r_out ∩ Prod.mk q.1 ⁻¹' Erec rec)) p := by
              ext p; exact ENNReal.tsum_eq_iSup_sum
            rw [hEq_sup]
            exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun r_out _ ↦ hterm_m r_out
          have h2 : Measurable fun p : Mat 4 2 × Z 4 2 ↦
              outputPush fam.σ p.1 (outputCube n (outputCell n (PA p.1 p.2))) := by
            have hEq : (fun p : Mat 4 2 × Z 4 2 ↦
                outputPush fam.σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))) =
                fun p ↦ ENNReal.ofReal (massP fam.σ n p.1 p.2) := by
              ext p; unfold massP
              have hPA_m : Measurable (PA p.1) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
              have hfin : outputPush fam.σ p.1 (outputCube n (outputCell n (PA p.1 p.2))) ≠ ⊤ := by
                unfold outputPush; refine (measure_mono (subset_univ _)).trans_lt ?_ |>.ne
                rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
                exact (fam.hmass p.1).trans_lt ENNReal.ofReal_lt_top
              exact (ENNReal.ofReal_toReal hfin).symm
            rw [hEq]; exact ENNReal.measurable_ofReal.comp (measurable_massP fam.σ n)
          exact (hErec_meas rec).inter (measurableSet_lt h1 (measurable_const.mul h2))
        have hDropP_le : (@jointLaw 4 2 fam.σ fam.hSFin) DropP ≤ ENNReal.ofReal (r ^ ε * μ_tot) := by
          rw [jointLaw, Measure.compProd_apply hDropP_m]
          have hslice : ∀ A : Mat 4 2,
              fam.σ A (Prod.mk A ⁻¹' DropP) ≤ ENNReal.ofReal (r ^ ε) * fam.σ A univ := by
            intro A
            have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
            let ν'_A := ((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A)
            let badY : Set (E 2) := {y | ν'_A (outputCube n (outputCell n y)) <
              ENNReal.ofReal (r ^ ε) * outputPush fam.σ A (outputCube n (outputCell n y))}
            have hbadY_m : MeasurableSet badY := by
              have hm1 : Measurable fun y : E 2 ↦ ν'_A (outputCube n (outputCell n y)) :=
                (Measurable.of_discrete (f := fun q ↦ ν'_A (outputCube n q))).comp (measurable_outputCell_match n)
              have hm2 : Measurable fun y : E 2 ↦ outputPush fam.σ A (outputCube n (outputCell n y)) :=
                (Measurable.of_discrete (f := fun q ↦ outputPush fam.σ A (outputCube n q))).comp (measurable_outputCell_match n)
              exact measurableSet_lt hm1 (measurable_const.mul hm2)
            have hsub : Prod.mk A ⁻¹' DropP ⊆ PA A ⁻¹' badY ∩ Prod.mk A ⁻¹' Erec rec := fun x hx ↦ ⟨hx.2, hx.1⟩
            calc fam.σ A (Prod.mk A ⁻¹' DropP)
                ≤ fam.σ A (PA A ⁻¹' badY ∩ Prod.mk A ⁻¹' Erec rec) := measure_mono hsub
              _ = ν'_A badY := by
                  dsimp [ν'_A]; rw [Measure.map_apply hPA_m hbadY_m, Measure.restrict_apply (hPA_m hbadY_m)]
              _ ≤ ENNReal.ofReal (r ^ ε) * outputPush fam.σ A univ :=
                  cell_restoration_general ν'_A (outputPush fam.σ A) (outputCell n) (measurableSet_outputCube_match n) (ENNReal.ofReal (r ^ ε))
              _ = ENNReal.ofReal (r ^ ε) * fam.σ A univ := by
                  unfold outputPush; rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
          calc ∫⁻ A, fam.σ A (Prod.mk A ⁻¹' DropP) ∂volume
              ≤ ∫⁻ A, ENNReal.ofReal (r ^ ε) * fam.σ A univ ∂volume := lintegral_mono hslice
            _ = ENNReal.ofReal (r ^ ε) * (@jointLaw 4 2 fam.σ fam.hSFin) univ := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, jointLaw, Measure.compProd_apply MeasurableSet.univ]
                rfl
            _ = ENNReal.ofReal (r ^ ε * μ_tot) := by
                rw [← ENNReal.ofReal_toReal (measure_ne_top (@jointLaw 4 2 fam.σ fam.hSFin) univ),
                  ← ENNReal.ofReal_mul (by positivity)]
        have hKept_meas : MeasurableSet KeptBad :=
          ((hBad_meas n).inter (hErec_meas rec)).diff (hDropQ_m.union hDropP_m)
        set thr : ℝ := r ^ (j_exp / 2 - 3 * ε)
        have hthr_pos : 0 < thr := by positivity
        have hmarkov : ENNReal.ofReal thr * (@jointLaw 4 2 fam.σ fam.hSFin) KeptBad ≤
            ∫⁻ A in box 4 2 fam.b,
              ∫⁻ x, μ' (cube n (cell n x)) *
                  (((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A)) (outputCube n (outputCell n (PA A x))) /
                  fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)) ∂volume := by
          rw [jointLaw, Measure.compProd_apply hKept_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hrestrict_box : ∫⁻ A, ENNReal.ofReal thr * fam.σ A (Prod.mk A ⁻¹' KeptBad) ∂volume =
              ∫⁻ A in box 4 2 fam.b, ENNReal.ofReal thr * fam.σ A (Prod.mk A ⁻¹' KeptBad) ∂volume := by
            rw [← lintegral_indicator hbox_meas]; congr 1; ext A
            by_cases hA : A ∈ box 4 2 fam.b
            · rw [indicator_of_mem hA]
            · rw [indicator_of_notMem hA, fam.hzero A hA]; simp
          rw [hrestrict_box]
          refine setLIntegral_mono' hbox_meas fun A _ ↦ ?_
          have hKeptA_m : MeasurableSet (Prod.mk A ⁻¹' KeptBad) := hKept_meas.preimage (measurable_const.prodMk measurable_id)
          have hKeptA_sub : Prod.mk A ⁻¹' KeptBad ⊆ Prod.mk A ⁻¹' Erec rec := fun x hx ↦ hx.1.2
          have h1 : ENNReal.ofReal thr * fam.σ A (Prod.mk A ⁻¹' KeptBad) =
              ∫⁻ _x in Prod.mk A ⁻¹' KeptBad, ENNReal.ofReal thr ∂((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)) := by
            rw [setLIntegral_const, Measure.restrict_apply hKeptA_m, inter_eq_left.mpr hKeptA_sub]
          rw [h1]
          refine (setLIntegral_mono' hKeptA_m fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
          have hnotQ : ¬ (μ' (cube n (cell n x)) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n x))) :=
            fun hlt ↦ hx.2 (Or.inl ⟨hx.1.2, hlt⟩)
          have hnotP : ¬ (((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A)
              (outputCube n (outputCell n (PA A x))) <
            ENNReal.ofReal (r ^ ε) * outputPush fam.σ A (outputCube n (outputCell n (PA A x)))) :=
            fun hlt ↦ hx.2 (Or.inr ⟨hx.1.2, hlt⟩)
          push Not at hnotQ hnotP
          have hf_pos : 0 < massF fam.σ n A x := hx.1.1.1.2.2.2 n
          have hf_ne0 : fam.σ A (cube n (cell n x)) ≠ 0 := fun h0 ↦ by
            unfold massF at hf_pos; rw [h0] at hf_pos; simp at hf_pos
          have hf_top : fam.σ A (cube n (cell n x)) ≠ ⊤ :=
            ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top |>.ne
          have hq_top : spatialAvg fam.σ (cube n (cell n x)) ≠ ⊤ := measure_ne_top _ _
          have hp_top : outputPush fam.σ A (outputCube n (outputCell n (PA A x))) ≠ ⊤ := by
            unfold outputPush
            have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
            refine (measure_mono (subset_univ _)).trans_lt ?_ |>.ne
            rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
            exact (fam.hmass A).trans_lt ENNReal.ofReal_lt_top
          have hbad_ineq : r ^ (j_exp / 2 - 5 * ε) < massQ fam.σ n x * massP fam.σ n A x / massF fam.σ n A x := hx.1.1.2
          have hthr_le : thr ≤ (r ^ ε * massQ fam.σ n x) * (r ^ ε * massP fam.σ n A x) / massF fam.σ n A x := by
            have hr_eq : r ^ ε * r ^ ε * r ^ (j_exp / 2 - 5 * ε) = thr := by
              dsimp [thr]; rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
            calc thr = r ^ ε * r ^ ε * r ^ (j_exp / 2 - 5 * ε) := hr_eq.symm
              _ ≤ r ^ ε * r ^ ε * (massQ fam.σ n x * massP fam.σ n A x / massF fam.σ n A x) :=
                  mul_le_mul_of_nonneg_left hbad_ineq.le (by positivity)
              _ = _ := by ring
          have hmq_nn : 0 ≤ massQ fam.σ n x := ENNReal.toReal_nonneg
          have hmp_nn : 0 ≤ massP fam.σ n A x := ENNReal.toReal_nonneg
          have hofReal_div : ENNReal.ofReal ((r ^ ε * massQ fam.σ n x) * (r ^ ε * massP fam.σ n A x) / massF fam.σ n A x) =
              (ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n x))) *
              (ENNReal.ofReal (r ^ ε) * outputPush fam.σ A (outputCube n (outputCell n (PA A x)))) /
              fam.σ A (cube n (cell n x)) := by
            rw [ENNReal.ofReal_div_of_pos hf_pos, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
            unfold massQ massP massF
            rw [ENNReal.ofReal_toReal hq_top, ENNReal.ofReal_toReal hp_top, ENNReal.ofReal_toReal hf_top]
          refine (ENNReal.ofReal_le_ofReal hthr_le).trans ?_
          rw [hofReal_div]
          exact ENNReal.div_le_div_right (mul_le_mul' hnotQ hnotP) _
        have hKept_le : (@jointLaw 4 2 fam.σ fam.hSFin) KeptBad ≤
            ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) +
            ENNReal.ofReal (C_up2 * r ^ ε) := by
          have hinv_thr : ENNReal.ofReal thr⁻¹ * ENNReal.ofReal thr = 1 := by
            rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hthr_pos.ne', ENNReal.ofReal_one]
          have h1 : (@jointLaw 4 2 fam.σ fam.hSFin) KeptBad ≤
              ENNReal.ofReal thr⁻¹ * ENNReal.ofReal (C_up1 * Real.sqrt C_rec * (μ' univ).toReal * r ^ (j_exp / 2 - ε) +
                C_up2 * r ^ (5 : ℝ)) := by
            calc (@jointLaw 4 2 fam.σ fam.hSFin) KeptBad
                = ENNReal.ofReal thr⁻¹ * (ENNReal.ofReal thr * (@jointLaw 4 2 fam.σ fam.hSFin) KeptBad) := by
                    rw [← mul_assoc, hinv_thr, one_mul]
              _ ≤ _ := mul_le_mul_right (hmarkov.trans hpair_rec) _
          refine h1.trans ?_
          rw [← ENNReal.ofReal_mul (by positivity), mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
          refine add_le_add ?_ ?_
          · have hr_eq : thr⁻¹ * r ^ (j_exp / 2 - ε) = r ^ (2 * ε) := by
              dsimp [thr]; rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]; congr 1; ring
            have hr21 : r ^ (2 * ε) ≤ r ^ ε := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le (by linarith)
            have hfin_rec : (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) ≠ ⊤ := measure_ne_top _ _
            have hμ'_fin : μ' univ ≠ ⊤ := hμ'_univ.symm ▸ hfin_rec
            have hμ_eq : (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) = ENNReal.ofReal (μ' univ).toReal := by
              rw [← hμ'_univ, ENNReal.ofReal_toReal hμ'_fin]
            rw [hμ_eq, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            calc thr⁻¹ * (C_up1 * Real.sqrt C_rec * (μ' univ).toReal * r ^ (j_exp / 2 - ε))
                = C_up1 * Real.sqrt C_rec * (thr⁻¹ * r ^ (j_exp / 2 - ε)) * (μ' univ).toReal := by ring
              _ = C_up1 * Real.sqrt C_rec * r ^ (2 * ε) * (μ' univ).toReal := by rw [hr_eq]
              _ ≤ C_up1 * Real.sqrt C_rec * r ^ ε * (μ' univ).toReal := by gcongr
          · apply ENNReal.ofReal_le_ofReal
            have hr_5 : thr⁻¹ * r ^ (5 : ℝ) ≤ r ^ ε := by
              dsimp [thr]; rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]
              exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le (by linarith)
            calc thr⁻¹ * (C_up2 * r ^ (5 : ℝ)) = C_up2 * (thr⁻¹ * r ^ (5 : ℝ)) := by ring
              _ ≤ C_up2 * r ^ ε := mul_le_mul_of_nonneg_left hr_5 hCup2.le
        have hsub_rec : Bad n ∩ Erec rec ⊆ KeptBad ∪ DropQ ∪ DropP := fun p hp ↦ by
          by_cases hQ : p ∈ DropQ
          · exact Or.inl (Or.inr hQ)
          · by_cases hP : p ∈ DropP
            · exact Or.inr hP
            · exact Or.inl (Or.inl ⟨hp, fun hU ↦ hU.elim hQ hP⟩)
        calc (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n ∩ Erec rec)
            ≤ (@jointLaw 4 2 fam.σ fam.hSFin) KeptBad + (@jointLaw 4 2 fam.σ fam.hSFin) DropQ +
                (@jointLaw 4 2 fam.σ fam.hSFin) DropP :=
              (measure_mono hsub_rec).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
          _ ≤ (ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) +
                ENNReal.ofReal (C_up2 * r ^ ε)) + ENNReal.ofReal (r ^ ε * μ_tot) + ENNReal.ofReal (r ^ ε * μ_tot) :=
              add_le_add (add_le_add hKept_le hDropQ_le) hDropP_le
          _ = ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) +
                ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) := by
              have hsum3 : ENNReal.ofReal (C_up2 * r ^ ε) + ENNReal.ofReal (r ^ ε * μ_tot) +
                  ENNReal.ofReal (r ^ ε * μ_tot) = ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
              calc (ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) +
                    ENNReal.ofReal (C_up2 * r ^ ε)) + ENNReal.ofReal (r ^ ε * μ_tot) + ENNReal.ofReal (r ^ ε * μ_tot)
                  = (ENNReal.ofReal (C_up2 * r ^ ε) + ENNReal.ofReal (r ^ ε * μ_tot) +
                    ENNReal.ofReal (r ^ ε * μ_tot)) +
                    ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) := by ac_rfl
                _ = _ := by rw [hsum3]
      · have he : Erec rec = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
        rw [he, inter_empty, measure_empty]; exact zero_le
    -- Sum over `Rec` and combine `TinyQ`, `TinyP`, and `GoodN`:
    have hcard_rec : (Fintype.card Rec : ℝ) ≤ (((L : ℝ) + (B : ℝ) + 2) * ((n : ℝ) + 2)) ^ (2 * B) := by
      have h1 := card_monotone_fin_le (N_rec + 1) B
      have hcard_f : (Fintype.card {f : Fin (N_rec + 1) → Fin (B + 1) // Monotone f} : ℝ) ≤
          (((L : ℝ) + (B : ℝ) + 2) * ((n : ℝ) + 2)) ^ B := by
        have hle_nat : N_rec + 1 + B ≤ (L + B + 2) * (n + 2) := by
          dsimp [N_rec]
          have h1 : L * n ≤ (L + B + 2) * n := Nat.mul_le_mul_right n (by omega)
          have h2 : 1 + B ≤ (L + B + 2) * 2 := by omega
          nlinarith
        have hle_r : ((N_rec + 1 + B : ℕ) : ℝ) ≤ ((L : ℝ) + (B : ℝ) + 2) * ((n : ℝ) + 2) := by
          exact_mod_cast hle_nat
        calc (Fintype.card {f : Fin (N_rec + 1) → Fin (B + 1) // Monotone f} : ℝ)
            ≤ ((N_rec + 1 + 1 : ℕ) : ℝ) ^ B := by exact_mod_cast h1
          _ ≤ ((N_rec + 1 + B : ℕ) : ℝ) ^ B :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show N_rec + 1 + 1 ≤ N_rec + 1 + B by dsimp [B]; omega)) B
          _ ≤ (((L : ℝ) + (B : ℝ) + 2) * ((n : ℝ) + 2)) ^ B :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hle_r B
      dsimp [Rec]
      rw [Fintype.card_prod, Nat.cast_mul, show 2 * B = B + B by ring, pow_add]
      exact mul_le_mul hcard_f hcard_f (Nat.cast_nonneg _) (by positivity)
    have hGood_sum : (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n ∩ GoodN) ≤
        ENNReal.ofReal ((((L : ℝ) + (B : ℝ) + 2) ^ (2 * B) * (2 * μ_tot + C_up2) +
          C_up1 * Real.sqrt C_rec * μ_tot) * ((n : ℝ) + 2) ^ (2 * B) * r ^ ε) := by
      have hsub_u : Bad n ∩ GoodN ⊆ ⋃ rec : Rec, Bad n ∩ Erec rec := by
        intro p ⟨hB, hG⟩
        obtain ⟨rec, hrec⟩ := mem_iUnion.mp (hGoodN_cov hG)
        exact mem_iUnion.mpr ⟨rec, hB, hrec⟩
      have hsum_E : ∑ rec : Rec, (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) ≤
          (@jointLaw 4 2 fam.σ fam.hSFin) univ := by
        calc ∑ rec : Rec, (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec)
            = ∑' rec : Rec, (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) := (tsum_fintype _).symm
          _ = (@jointLaw 4 2 fam.σ fam.hSFin) (⋃ rec : Rec, Erec rec) := (measure_iUnion hRec_disj hErec_meas).symm
          _ ≤ (@jointLaw 4 2 fam.σ fam.hSFin) univ := measure_mono (subset_univ _)
      calc (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n ∩ GoodN)
          ≤ (@jointLaw 4 2 fam.σ fam.hSFin) (⋃ rec : Rec, Bad n ∩ Erec rec) := measure_mono hsub_u
        _ ≤ ∑' rec : Rec, (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n ∩ Erec rec) := measure_iUnion_le _
        _ = ∑ rec : Rec, (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n ∩ Erec rec) := tsum_fintype _
        _ ≤ ∑ rec : Rec, (ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) +
              ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec)) :=
            Finset.sum_le_sum fun rec _ ↦ hrec_bound rec
        _ = (Fintype.card Rec : ℝ≥0∞) * ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) +
              ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) *
              ∑ rec : Rec, (@jointLaw 4 2 fam.σ fam.hSFin) (Erec rec) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal ((((L : ℝ) + (B : ℝ) + 2) * ((n : ℝ) + 2)) ^ (2 * B)) *
              ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) +
            ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * ENNReal.ofReal μ_tot := by
            refine add_le_add ?_ ?_
            · rw [← ENNReal.ofReal_natCast]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard_rec) _
            · have hμ_eq : ENNReal.ofReal μ_tot = (@jointLaw 4 2 fam.σ fam.hSFin) univ := by
                dsimp [μ_tot]; exact ENNReal.ofReal_toReal (measure_ne_top _ _)
              rw [hμ_eq]; exact mul_le_mul_right hsum_E _
        _ ≤ ENNReal.ofReal ((((L : ℝ) + (B : ℝ) + 2) ^ (2 * B) * (2 * μ_tot + C_up2) +
              C_up1 * Real.sqrt C_rec * μ_tot) * ((n : ℝ) + 2) ^ (2 * B) * r ^ ε) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hn2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (2 * B) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            rw [mul_pow]
            nlinarith [show 0 ≤ C_up1 * Real.sqrt C_rec * μ_tot * r ^ ε by positivity]
    have hBad_cov : Bad n ⊆ TinyQ ∪ TinyP ∪ (Bad n ∩ GoodN) := by
      intro p hp
      by_cases hQ : massQ fam.σ N_rec p.2 < thresh
      · exact Or.inl (Or.inl ⟨hp.1, hQ⟩)
      · by_cases hP : massP fam.σ N_rec p.1 p.2 < thresh
        · exact Or.inl (Or.inr ⟨hp.1, hP⟩)
        · exact Or.inr ⟨hp, hp.1, not_lt.mp hQ, not_lt.mp hP⟩
    calc (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n)
        ≤ (@jointLaw 4 2 fam.σ fam.hSFin) TinyQ + (@jointLaw 4 2 fam.σ fam.hSFin) TinyP +
            (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n ∩ GoodN) :=
          (measure_mono hBad_cov).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ ENNReal.ofReal (C_tiny_Q * r ^ 2) + ENNReal.ofReal (C_tiny_P * r ^ 2) +
            ENNReal.ofReal ((((L : ℝ) + (B : ℝ) + 2) ^ (2 * B) * (2 * μ_tot + C_up2) +
              C_up1 * Real.sqrt C_rec * μ_tot) * ((n : ℝ) + 2) ^ (2 * B) * r ^ ε) :=
          add_le_add (add_le_add hTinyQ hTinyP) hGood_sum
      _ ≤ ENNReal.ofReal (C_main * ((n : ℝ) + 2) ^ (2 * B) * r ^ ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hr2ε : r ^ 2 ≤ r ^ ε := by
            rw [← Real.rpow_two r]
            exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le (by linarith)
          have hn2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (2 * B) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hTQ : C_tiny_Q * r ^ 2 ≤ C_tiny_Q * ((n : ℝ) + 2) ^ (2 * B) * r ^ ε := by
            calc C_tiny_Q * r ^ 2 ≤ C_tiny_Q * r ^ ε := mul_le_mul_of_nonneg_left hr2ε (by positivity)
              _ = C_tiny_Q * 1 * r ^ ε := by ring
              _ ≤ C_tiny_Q * ((n : ℝ) + 2) ^ (2 * B) * r ^ ε := by gcongr
          have hTP : C_tiny_P * r ^ 2 ≤ C_tiny_P * ((n : ℝ) + 2) ^ (2 * B) * r ^ ε := by
            calc C_tiny_P * r ^ 2 ≤ C_tiny_P * r ^ ε := mul_le_mul_of_nonneg_left hr2ε (by positivity)
              _ = C_tiny_P * 1 * r ^ ε := by ring
              _ ≤ C_tiny_P * ((n : ℝ) + 2) ^ (2 * B) * r ^ ε := by gcongr
          dsimp [C_main]; linarith
  -- Borel–Cantelli (`ae_eventually_notMem`):
  have hsumm : ∑' n : ℕ, (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n) ≠ ⊤ := by
    have hsumm_r : Summable fun n : ℕ ↦ C_main * ((n : ℝ) + 2) ^ (2 * B) * ((2 : ℝ)⁻¹ ^ n) ^ ε := by
      simpa [mul_assoc] using (summable_poly_two_pow_neg hε0 (2 * B)).mul_left C_main
    have htail : ∑' k : ℕ, (@jointLaw 4 2 fam.σ fam.hSFin) (Bad (1 + k)) < ⊤ := by
      calc ∑' k : ℕ, (@jointLaw 4 2 fam.σ fam.hSFin) (Bad (1 + k))
          ≤ ∑' k : ℕ, ENNReal.ofReal (C_main * (((1 + k : ℕ) : ℝ) + 2) ^ (2 * B) * ((2 : ℝ)⁻¹ ^ (1 + k)) ^ ε) :=
            tsum_le_tsum fun k ↦ hBad_n (1 + k) (by omega)
        _ = ENNReal.ofReal (∑' k : ℕ, C_main * (((1 + k : ℕ) : ℝ) + 2) ^ (2 * B) * ((2 : ℝ)⁻¹ ^ (1 + k)) ^ ε) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (mul_nonneg hC_main_nn (by positivity)) (by positivity)) (hsumm_r.comp_injective (add_right_injective 1))).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    rw [ennreal_tsum_split_9b (fun n ↦ (@jointLaw 4 2 fam.σ fam.hSFin) (Bad n)) 1]
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _, htail⟩).ne
  have hae_bc := MeasureTheory.ae_eventually_notMem hsumm
  filter_upwards [hae_bc] with p hp hE₀p
  filter_upwards [hp] with n hn
  by_contra hlt; push Not at hlt
  exact hn ⟨hE₀p, hlt⟩

/-- **Shared Annular Matching Theorem (`annular_matching_of_decay`):**
Given `3 < s < 4`, `ω > 0`, `AnnularDecayAt s ω`, and any `fam : SingletonFamily 4 s K`,
at `jointLaw`-almost every `(A, x)`:
`((2 * s : ℝ) : EReal) ≤ J ∧ min (J / 2) (4 : EReal) ≤ R`. -/
theorem annular_matching_of_decay {s ω : ℝ} (hs3 : 3 < s) (hs4 : s < 4) (hω : 0 < ω)
    (hDec : AnnularDecayAt s ω)
    {K : Set (Z 4 2)} (fam : SingletonFamily 4 s K) :
    ∀ᵐ p ∂(@jointLaw 4 2 fam.σ fam.hSFin),
      let J : EReal := lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2)
      let R : EReal :=
        lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
          massF fam.σ j p.1 p.2)
      ((2 * s : ℝ) : EReal) ≤ J ∧ min (J / 2) (4 : EReal) ≤ R := by
  let _ : IsSFiniteKernel fam.σ := fam.hSFin
  have hs0 : 0 < s := by linarith
  have hk : 2 ≤ (4 : ℕ) := by decide
  have hall : ∀ᵐ p ∂(@jointLaw 4 2 fam.σ fam.hSFin),
      ∀ (q : ℚ) (J_start : ℕ) (m : ℕ),
        4 < (q : ℝ) → (q : ℝ) < 8 →
        (p.1 ∈ box 4 2 fam.b ∧ p.2 ∈ K ∧
          (∀ i ≥ J_start, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ (q : ℝ)) ∧
          (∀ i : ℕ, 0 < massF fam.σ i p.1 p.2)) →
        ∀ᶠ n : ℕ in atTop,
          massQ fam.σ n p.2 * massP fam.σ n p.1 p.2 / massF fam.σ n p.1 p.2 ≤
            ((2 : ℝ)⁻¹ ^ n) ^ ((q : ℝ) / 2 - 5 * (1 / (20 * ((m : ℝ) + 2)))) := by
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro J_start
    rw [ae_all_iff]; intro m
    by_cases hq : 4 < (q : ℝ) ∧ (q : ℝ) < 8
    · have hε0 : (0 : ℝ) < 1 / (20 * ((m : ℝ) + 2)) := by positivity
      have hε_small : 1 / (20 * ((m : ℝ) + 2)) < 1 / 20 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      filter_upwards [slice_annular_R hs3 hs4 hω hDec fam hq.1 hq.2 hε0 hε_small J_start] with p hp _ _ hcond
      exact hp hcond
    · exact ae_of_all _ fun _ h1 h2 _ ↦ False.elim (hq ⟨h1, h2⟩)
  -- 1. Prove `min (J / 2) 4 ≤ R` a.e.:
  have hR_ge : ∀ᵐ p ∂(@jointLaw 4 2 fam.σ fam.hSFin),
      min (lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) / 2) (4 : EReal) ≤
        lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
          massF fam.σ j p.1 p.2) := by
    filter_upwards [ae_good_base fam, prop_2_1_starting_exponent hk hs3 hs4 fam, hall] with p hbase hJ5 hp_all
    set J : EReal := lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2)
    by_contra hlt_R; push Not at hlt_R
    obtain ⟨β, hβ_gt_R, hx⟩ := EReal.exists_between_coe_real hlt_R
    have hJ5' : ((s + 2 : ℝ) : EReal) ≤ J := hJ5
    have hβ4 : β < 4 := by
      have hlt : ((β : ℝ) : EReal) < ((4 : ℝ) : EReal) := lt_of_lt_of_le hx (min_le_right _ _)
      exact EReal.coe_lt_coe_iff.mp hlt
    have h2β_lt_J : ((2 * β : ℝ) : EReal) < J := by
      have hlt : ((β : ℝ) : EReal) < J / 2 := lt_of_lt_of_le hx (min_le_left _ _)
      cases hJeq : J with
      | bot =>
        rw [hJeq] at hJ5'
        exact False.elim (not_le_of_gt (EReal.bot_lt_coe (s + 2)) hJ5')
      | top => exact EReal.coe_lt_top _
      | coe jv =>
        rw [hJeq] at hlt
        have h1 : (β : ℝ) < jv / 2 := by
          have hdiv : ((jv : ℝ) : EReal) / (2 : EReal) = ((jv / 2 : ℝ) : EReal) := by
            change ((jv : ℝ) : EReal) / ((2 : ℝ) : EReal) = ((jv / 2 : ℝ) : EReal)
            exact (EReal.coe_div jv 2).symm
          rw [hdiv] at hlt
          exact EReal.coe_lt_coe_iff.mp hlt
        exact_mod_cast (show 2 * β < jv by linarith)
    have h4_lt_J : ((4 : ℝ) : EReal) < J :=
      lt_of_lt_of_le (by exact_mod_cast (show (4 : ℝ) < s + 2 by linarith)) hJ5'
    have hex_q : ∃ q : ℚ, max 4 (2 * β) < (q : ℝ) ∧ (q : ℝ) < 8 ∧ ((q : ℝ) : EReal) < J := by
      cases hJeq : J with
      | bot =>
        rw [hJeq] at hJ5'
        exact False.elim (not_le_of_gt (EReal.bot_lt_coe (s + 2)) hJ5')
      | top =>
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 4 (2 * β) < 8 by exact max_lt (by norm_num) (by linarith))
        exact ⟨q, hq1, hq2, EReal.coe_lt_top _⟩
      | coe jv =>
        rw [hJeq] at h2β_lt_J h4_lt_J
        have hjv4 : 4 < jv := by exact_mod_cast h4_lt_J
        have hjv2β : 2 * β < jv := by exact_mod_cast h2β_lt_J
        have hlt_min : max 4 (2 * β) < min jv 8 :=
          lt_min (max_lt hjv4 hjv2β) (max_lt (by norm_num) (by linarith))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_min
        exact ⟨q, hq1, lt_of_lt_of_le hq2 (min_le_right _ _),
          by exact_mod_cast lt_of_lt_of_le hq2 (min_le_left _ _)⟩
    obtain ⟨q, hq_lo, hq_hi, hq_J⟩ := hex_q
    have hq4 : 4 < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
    have h2β_q : 2 * β < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
    have hev_J : ∀ᶠ i : ℕ in atTop, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ (q : ℝ) := by
      cases hJeq : J with
      | bot =>
        rw [hJeq] at hJ5'
        exact False.elim (not_le_of_gt (EReal.bot_lt_coe (s + 2)) hJ5')
      | top =>
        exact eventually_le_of_lt_lowerDyadicExp (α := (q : ℝ) + 1)
          (show (((q : ℝ) + 1 : ℝ) : EReal) ≤ J by rw [hJeq]; exact le_top) (by linarith)
      | coe jv =>
        rw [hJeq] at hq_J
        have hjvq : (q : ℝ) < jv := by exact_mod_cast hq_J
        exact eventually_le_of_lt_lowerDyadicExp (α := jv)
          (show ((jv : ℝ) : EReal) ≤ J by rw [hJeq]) hjvq
    rw [Filter.eventually_atTop] at hev_J
    obtain ⟨J_start, hJ_start⟩ := hev_J
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (4 * ((q : ℝ) / 2 - β)))
    have hε_lt : 5 * (1 / (20 * ((m : ℝ) + 2))) < (q : ℝ) / 2 - β := by
      have hpos : (0 : ℝ) < 4 * ((m : ℝ) + 2) := by positivity
      have h1 : 1 / (4 * ((m : ℝ) + 2)) < (q : ℝ) / 2 - β := by
        rw [div_lt_iff₀ hpos]
        have h2 : 1 / (4 * ((q : ℝ) / 2 - β)) < (m : ℝ) + 2 := hm.trans (by linarith)
        have h3 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 4 * ((q : ℝ) / 2 - β))).mp h2
        linarith
      have hEq : 5 * (1 / (20 * ((m : ℝ) + 2))) = 1 / (4 * ((m : ℝ) + 2)) := by field_simp; ring
      linarith
    have hev_R := hp_all q J_start m hq4 hq_hi ⟨hbase.1, hbase.2.1, hJ_start, hbase.2.2⟩
    have hβ_le_R : ((β : ℝ) : EReal) ≤
        lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
          massF fam.σ j p.1 p.2) := by
      refine le_lowerDyadicExp_of_forall_lt fun γ hγ ↦ ?_
      filter_upwards [hev_R] with n hn
      exact hn.trans (Real.rpow_le_rpow_of_exponent_ge (by positivity)
        (pow_le_one₀ (by positivity) (by norm_num)) (by linarith))
    exact not_le_of_gt hβ_gt_R hβ_le_R
  -- 2. Iterate `jSeq 0 = s + 2`, `jSeq (m + 1) = s + jSeq m / 2 → 2 * s`:
  let jSeq : ℕ → ℝ := fun m ↦ 2 * s - (s - 2) * (1 / 2 : ℝ) ^ m
  have hjSeq_lt8 : ∀ m : ℕ, jSeq m < 8 := fun m ↦ by
    dsimp [jSeq]
    have hs2 : 0 < s - 2 := by linarith
    have h1 : (0 : ℝ) < (s - 2) * (1 / 2 : ℝ) ^ m := by positivity
    linarith
  have hjSeq_ae : ∀ m : ℕ, ∀ᵐ p ∂(@jointLaw 4 2 fam.σ fam.hSFin),
      ((jSeq m : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) := by
    intro m
    induction m with
    | zero =>
      have h0 : jSeq 0 = s + 2 := by dsimp [jSeq]; ring
      rw [h0]; exact prop_2_1_starting_exponent hk hs3 hs4 fam
    | succ m ih =>
      have hR_m : ∀ᵐ p ∂(@jointLaw 4 2 fam.σ fam.hSFin),
          ((jSeq m / 2 : ℝ) : EReal) ≤
            lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
              massF fam.σ j p.1 p.2) := by
        filter_upwards [ih, hR_ge] with p hpJ hpR
        have hlt4 : ((jSeq m / 2 : ℝ) : EReal) ≤ (4 : EReal) := by
          change ((jSeq m / 2 : ℝ) : EReal) ≤ ((4 : ℝ) : EReal)
          exact EReal.coe_le_coe_iff.mpr (by linarith [hjSeq_lt8 m])
        have hleJ2 : ((jSeq m / 2 : ℝ) : EReal) ≤
            lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) / 2 := by
          cases hJ : lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) with
          | bot =>
            rw [hJ] at hpJ
            exact False.elim (not_le_of_gt (EReal.bot_lt_coe (jSeq m)) hpJ)
          | top =>
            have htop2 : (⊤ : EReal) / (2 : EReal) = ⊤ := by
              rw [div_eq_mul_inv]
              have hinv : (0 : EReal) < (2 : EReal)⁻¹ := by
                change ((0 : ℝ) : EReal) < (((2 : ℝ)⁻¹ : ℝ) : EReal)
                exact EReal.coe_lt_coe_iff.mpr (by norm_num)
              exact EReal.top_mul_of_pos hinv
            rw [htop2]; exact le_top
          | coe jv =>
            rw [hJ] at hpJ
            have hj : jSeq m ≤ jv := by exact_mod_cast hpJ
            have hdiv : ((jv : ℝ) : EReal) / (2 : EReal) = ((jv / 2 : ℝ) : EReal) := by
              change ((jv : ℝ) : EReal) / ((2 : ℝ) : EReal) = ((jv / 2 : ℝ) : EReal)
              exact (EReal.coe_div jv 2).symm
            rw [hdiv]
            exact EReal.coe_le_coe_iff.mpr (by linarith)
        exact (le_min hleJ2 hlt4).trans hpR
      have hup := upgrade_J_from_R hs0 fam hR_m
      have hrec : s + jSeq m / 2 = jSeq (m + 1) := by
        dsimp [jSeq]; rw [pow_succ]; ring
      rwa [hrec] at hup
  have hJ_2s : ∀ᵐ p ∂(@jointLaw 4 2 fam.σ fam.hSFin),
      ((2 * s : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) := by
    have hall_m : ∀ᵐ p ∂(@jointLaw 4 2 fam.σ fam.hSFin),
        ∀ m : ℕ, ((jSeq m : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) :=
      ae_all_iff.mpr hjSeq_ae
    filter_upwards [hall_m] with p hp
    by_contra hlt_J; push Not at hlt_J
    obtain ⟨β, hβ_gt_J, hx⟩ := EReal.exists_between_coe_real hlt_J
    have hβ : β < 2 * s := by exact_mod_cast hx
    have htend : Tendsto jSeq atTop (𝓝 (2 * s)) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [jSeq] using tendsto_const_nhds.sub (h0.const_mul (s - 2))
    have hev := (tendsto_order.mp htend).1 β hβ
    obtain ⟨m, hm⟩ := hev.exists
    exact not_le_of_gt hβ_gt_J (le_trans (EReal.coe_le_coe_iff.mpr hm.le) (hp m))
  filter_upwards [hJ_2s, hR_ge] with p h1 h2
  exact ⟨h1, h2⟩

end CodimTwo.AnnularMatching
