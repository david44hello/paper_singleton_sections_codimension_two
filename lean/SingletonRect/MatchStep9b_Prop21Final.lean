-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep9b_FourierBounds

/-!
# Proposition 2.1 Step 9b: Upgraded Record Pairing, Longer Records, and Full Proof of Proposition 2.1

Completes Section 2 of the companion singleton-rectangle paper (`refine:matching`) with complete:
1. `upgraded_pairing_on_record`: wires `pos_gE_and_shearM_reduction_9b`,
   `master_shearM_decomposition`, `trunc_bounds_24_and_gdiff`, `low_freq_bound_9b`,
   `high_freq_bound_9b`, and `gwz_tail_estimate_26`.
2. `slice_upgraded_R`: longer-record monotone binning (`0 ≤ i ≤ L * n`), `child_comparison_bad_le`
   at all `5 * n ≤ k ≤ H * n` and `k ≤ i ≤ L * n`, cell restoration, Markov, and Borel–Cantelli.
3. `prop_2_1_matching_proved`: countable rational exhaustion (`R ≥ min (J/2) 4`) and iterative
   bootstrap `j_0 = s + 2 → j_{m+1} = s + j_m / 2 → 2 * s` (`J ≥ 2 * s`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical

namespace SingletonRect.MatchHelpers

open KPlane

/-! ### Part 1: Upgraded Fixed-Record Pairing Theorem (`upgraded_pairing_on_record`) -/

private lemma lintegral_triple_split_low {k' : ℕ} {b b' : ℝ} {LowSet : Set (E 2)}
    (hLow_m : MeasurableSet LowSet) {F : (Mat k' 3 × E 2) × E 2 → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, ∫⁻ ξ : E 2, F ((M, c), ξ) ∂volume ∂volume ∂volume =
    (∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, ∫⁻ ξ in LowSet, F ((M, c), ξ) ∂volume ∂volume ∂volume) +
    (∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, ∫⁻ ξ in LowSetᶜ, F ((M, c), ξ) ∂volume ∂volume ∂volume) := by
  have hm_c : ∀ M : Mat k' 3, Measurable fun c : E 2 ↦ ∫⁻ ξ in LowSetᶜ, F ((M, c), ξ) ∂volume := fun M ↦
    Measurable.lintegral_prod_right (ν := volume.restrict LowSetᶜ)
      (f := fun c ξ ↦ F ((M, c), ξ))
      (hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hm_M : Measurable fun M : Mat k' 3 ↦
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, ∫⁻ ξ in LowSetᶜ, F ((M, c), ξ) ∂volume ∂volume :=
    Measurable.lintegral_prod_right (ν := volume.restrict {c : E 2 | ∀ i : Fin 2, |c i| ≤ b})
      (f := fun M c ↦ ∫⁻ ξ in LowSetᶜ, F ((M, c), ξ) ∂volume)
      (Measurable.lintegral_prod_right (ν := volume.restrict LowSetᶜ) (f := fun p ξ ↦ F (p, ξ)) hF)
  have h1 : ∀ (M : Mat k' 3) (c : E 2),
      ∫⁻ ξ : E 2, F ((M, c), ξ) ∂volume =
      (∫⁻ ξ in LowSet, F ((M, c), ξ) ∂volume) + (∫⁻ ξ in LowSetᶜ, F ((M, c), ξ) ∂volume) := fun M c ↦ by
    rw [← setLIntegral_univ, ← union_compl_self LowSet, lintegral_union hLow_m.compl disjoint_compl_right]
  have h2 : ∀ M : Mat k' 3,
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, ∫⁻ ξ : E 2, F ((M, c), ξ) ∂volume ∂volume =
      (∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, ∫⁻ ξ in LowSet, F ((M, c), ξ) ∂volume ∂volume) +
      (∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, ∫⁻ ξ in LowSetᶜ, F ((M, c), ξ) ∂volume ∂volume) := fun M ↦ by
    simp_rw [h1 M]; exact lintegral_add_right _ (hm_c M)
  simp_rw [h2]; exact lintegral_add_right _ hm_M

private lemma measurable_triple_of_factors {α β γ δ ε : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace ε]
    {f1 : α × ε → ℝ} {f2 : δ × γ → ℝ} {f3 : β × γ → ℝ}
    {g2 : α × β → δ} {h1 : β × γ → ε}
    (hf1 : Measurable f1) (hf2 : Measurable f2) (hf3 : Measurable f3)
    (hg2 : Measurable g2) (hh1 : Measurable h1) :
    Measurable fun q : (α × β) × γ ↦
      ENNReal.ofReal (f1 (q.1.1, h1 (q.1.2, q.2)) * f2 (g2 q.1, q.2) * f3 (q.1.2, q.2)) :=
  ENNReal.measurable_ofReal.comp
    (((hf1.comp ((measurable_fst.comp measurable_fst).prodMk (hh1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).mul
      (hf2.comp ((hg2.comp measurable_fst).prodMk measurable_snd))).mul
      (hf3.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

set_option maxHeartbeats 800000 in
/-- **Upgraded Fixed-Record Pairing Theorem (`upgraded_pairing_on_record`):**
Given `k = k' + 1` (`1 ≤ k'`), `3 < s < 4`, `fam : SingletonFamily (k' + 1) s K`, `hGWZ : GWZShadingEstimate`,
`5 < j_exp < 8`, and `0 < ε < 1 / 20`, chooses record-length integers `5 ≤ H ≤ L` and constants
`C_up1, C_up2 > 0` such that on ANY measurable record subset `S` satisfying the bin-top and
child-comparison hypotheses up to scale `L * n` (`n ≥ 1`):
`∫⁻ A in box, ∫⁻ x, q'_n p'_n / f_n ∂σ'_A ≤ ofReal (C_up1 * √C_rec * m * r^(j_exp/2 - 3ε/2) + C_up2 * r^5)`. -/
theorem upgraded_pairing_on_record {k' : ℕ} (hk' : 1 ≤ k') {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    {K : Set (Z (k' + 1) 2)} (fam : SingletonFamily (k' + 1) s K) (hGWZ : GWZShadingEstimate)
    {j_exp ε : ℝ} (hj5 : 5 < j_exp) (hj8 : j_exp < 8) (hε0 : 0 < ε) (hε_small : ε < 1 / 20) :
    ∃ (H L : ℕ), 5 ≤ H ∧ H ≤ L ∧ ∃ C_up1 > (0 : ℝ), ∃ C_up2 > (0 : ℝ),
      ∀ (S : Set (Mat (k' + 1) 2 × Z (k' + 1) 2)), MeasurableSet S →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ {C_rec : ℝ}, 1 ≤ C_rec →
        ∀ (Q_top P_top : ℕ → ℝ),
          (∀ i ≤ L * n, 0 ≤ Q_top i ∧ 0 ≤ P_top i ∧ P_top i ≤ fam.Cmass) →
          (let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
           let r : ℝ := (2 : ℝ)⁻¹ ^ n
           (∀ i ≤ L * n, ∀ q, μ' (cube i q) ≤ ENNReal.ofReal (Q_top i)) ∧
           (∀ A ∈ box (k' + 1) 2 fam.b, ∀ i ≤ L * n, ∀ r_out,
             ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A) (outputCube i r_out) ≤
               ENNReal.ofReal (P_top i)) ∧
           (∀ i ≤ L * n, Q_top i * P_top i ≤ C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) ∧
           (∀ i ≤ L * n, ∀ k, 5 * n ≤ k → k ≤ H * n →
             Q_top i * P_top k ≤
               C_rec * r ^ (-3 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * max 1 (((2 : ℝ)⁻¹ ^ k / ((2 : ℝ)⁻¹ ^ i)) ^ 2)) ∧
           (∀ k, 5 * n ≤ k → k ≤ H * n → Q_top 0 * P_top k ≤ C_rec * r ^ (-3 * ε))) →
          let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
          ∫⁻ A in box (k' + 1) 2 fam.b,
            ∫⁻ x, μ' (cube n (cell n x)) *
                (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) (outputCube n (outputCell n (PA A x))) /
                fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' S)) ∂volume ≤
            ENNReal.ofReal (C_up1 * Real.sqrt C_rec * (μ' univ).toReal * ((2 : ℝ)⁻¹ ^ n) ^ (j_exp / 2 - 3 * ε / 2) +
              C_up2 * ((2 : ℝ)⁻¹ ^ n) ^ (5 : ℝ)) := by
  let _ : IsSFiniteKernel fam.σ := fam.hSFin
  have := isFiniteMeasure_spatialAvg fam
  have := isFiniteMeasure_jointLaw fam
  have hs0 : 0 < s := by linarith
  set b : ℝ := fam.b
  have hb : 0 < b := fam.hb
  set b' : ℝ := b + b ^ 2
  have hb' : 0 < b' := by positivity
  obtain ⟨RK_raw, hRK_raw⟩ := fam.hK.isBounded.subset_closedBall (0 : Z (k' + 1) 2)
  set R_K : ℝ := max RK_raw 1
  have hRK_nn : 0 ≤ R_K := by positivity
  have hK_sub_RK : K ⊆ Metric.closedBall (0 : Z (k' + 1) 2) R_K :=
    hRK_raw.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  set R₀ : ℝ := max ((2 + 3 * b' * (k' : ℝ)) * R_K) 1
  have hR₀_ge : (2 + 3 * b' * (k' : ℝ)) * R_K ≤ R₀ := le_max_left _ _
  have hR₀_1 : 1 ≤ R₀ := le_max_right _ _
  obtain ⟨C_ball, hC_ball, hQ_frost⟩ := massQ_le_frost hs0 fam
  set m_max : ℝ := (spatialAvg fam.σ univ).toReal + 1
  have hm_max : 0 < m_max := by positivity
  obtain ⟨C_tot, hC_tot, hDensity⟩ :=
    exists_joint_L2_density hk' hs3 hb' hRK_nn hR₀_ge hR₀_1 hC_ball hm_max
  obtain ⟨C_24, hC_24, hTrunc24⟩ := trunc_bounds_24_and_gdiff hk' hs3 hs4 hb' hC_ball hm_max
  obtain ⟨C_25, hC_25, hTrunc25⟩ := trunc_bound_25 hk' hs3 hb' hC_ball
  obtain ⟨κ, hκ0, hκ_lt, C_26, hC_26, hGWZ26⟩ :=
    gwz_tail_estimate_26 hGWZ hk' hs3 hs4 hb hb' hR₀_1 hC_ball hm_max
  obtain ⟨C_src, hC_src, hSrc⟩ := source_annulus_fourier_bound (k := k' + 1) (by omega) hb
  obtain ⟨C_out, hC_out, hOut⟩ := output_ball_fourier_bound
  obtain ⟨N_K, hN_K, hCovK⟩ := compact_unit_cube_cover fam.hK
  set H : ℕ := max 5 (Nat.ceil (25 / κ))
  have hH5 : 5 ≤ H := le_max_left _ _
  have hHκ : (25 : ℝ) ≤ (H : ℝ) * κ := by
    have h1 : 25 / κ ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 5 (Nat.ceil (25 / κ)))
    linarith [(div_le_iff₀ hκ0).mp h1]
  set L : ℕ := max H (Nat.ceil ((2 * (H : ℝ)) / (s - 3)))
  have hHL : H ≤ L := le_max_left _ _
  have hLs : (2 * (H : ℝ)) ≤ (L : ℝ) * (s - 3) := by
    have h1 : (2 * (H : ℝ)) / (s - 3) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp [L]; exact_mod_cast le_max_right H (Nat.ceil ((2 * (H : ℝ)) / (s - 3))))
    linarith [(div_le_iff₀ (sub_pos.mpr hs3)).mp h1]
  have hCmass0 : 0 < fam.Cmass := fam.hCmass
  set C_diam : ℝ := (2 + b * ((k' + 1 : ℕ) : ℝ)) * (2 : ℝ) + 1
  have hC_diam0 : 0 < C_diam := by dsimp [C_diam]; positivity
  set Vbox : ℝ := (2 * b) ^ ((k' + 1) * 2)
  have hVbox0 : 0 < Vbox := by dsimp [Vbox]; positivity
  set Vbox2 : ℝ := (2 * b) ^ (2 : ℕ)
  have hVbox20 : 0 < Vbox2 := by dsimp [Vbox2]; positivity
  set C_Δ : ℝ := (1 + 2 * b ^ 2) * C_diam ^ 2
  have hC_Δ0 : 0 < C_Δ := by dsimp [C_Δ]; positivity
  have hq_α1 : (2 : ℝ) ^ (-(4 - j_exp / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_α2 : (2 : ℝ) ^ (-(j_exp / 2 - 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_j5 : (2 : ℝ) ^ (-(j_exp - 5)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq_κ : (2 : ℝ) ^ (-κ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set G_α1 : ℝ := 1 / (1 - (2 : ℝ) ^ (-(4 - j_exp / 2)))
  set G_α2 : ℝ := 1 / (1 - (2 : ℝ) ^ (-(j_exp / 2 - 2)))
  set G_j5 : ℝ := 1 / (1 - (2 : ℝ) ^ (-(j_exp - 5)))
  set G_half : ℝ := 1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  set G_κ : ℝ := 1 / (1 - (2 : ℝ) ^ (-κ))
  have hG_α1 : 0 < G_α1 := div_pos zero_lt_one (sub_pos.mpr hq_α1)
  have hG_α2 : 0 < G_α2 := div_pos zero_lt_one (sub_pos.mpr hq_α2)
  have hG_j5 : 0 < G_j5 := div_pos zero_lt_one (sub_pos.mpr hq_j5)
  have hG_half : 0 < G_half := div_pos zero_lt_one (sub_pos.mpr hq_half)
  have hG_κ : 0 < G_κ := div_pos zero_lt_one (sub_pos.mpr hq_κ)
  set C_K : ℝ := max 1 N_K
  have hC_K : 1 ≤ C_K := le_max_left _ _
  set C_ball0 : ℝ := Real.sqrt ((Vbox * 4 * N_K) * C_out)
  have hC_ball0_nn : 0 ≤ C_ball0 := Real.sqrt_nonneg _
  set C_ann : ℝ := Real.sqrt (C_src * C_out)
  have hC_ann_nn : 0 ≤ C_ann := Real.sqrt_nonneg _
  set C_inter : ℝ := Real.sqrt ((2 * b * Real.sqrt 2 * C_out * (2 * b') ^ k') * (C_25 * (C_K * G_j5 + fam.Cmass)))
  have hC_inter_nn : 0 ≤ C_inter := Real.sqrt_nonneg _
  set C_swap1 : ℝ := (2 * Real.pi * C_diam ^ 2)⁻¹ * fam.Cmass * C_24 * Vbox2
  have hC_swap1_nn : 0 ≤ C_swap1 := by dsimp [C_swap1]; positivity
  set C_swap2 : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) * fam.Cmass * 4 * C_24 * Vbox2
  have hC_swap2_nn : 0 ≤ C_swap2 := by dsimp [C_swap2]; positivity
  set C_coarse : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) * (2 * b') ^ k' *
      (C_Δ * C_ball0 + 4 * C_Δ * C_ann * G_α1 + C_ann * G_α2)
  have hC_coarse_nn : 0 ≤ C_coarse := by dsimp [C_coarse]; positivity
  set C_mid : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) * C_inter * G_half
  have hC_mid_nn : 0 ≤ C_mid := by dsimp [C_mid]; positivity
  set C_uh : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) * 8 * C_inter
  have hC_uh_nn : 0 ≤ C_uh := by dsimp [C_uh]; positivity
  set C_gwz_m : ℝ := fam.Cmass * C_26 * G_κ
  have hC_gwz_m_nn : 0 ≤ C_gwz_m := by dsimp [C_gwz_m]; positivity
  set C_pref : ℝ := Real.exp (1 / 2) * ((2 * b) ^ k')⁻¹ * (2 * Real.pi * C_diam ^ 2)
  have hC_pref_pos : 0 < C_pref := by dsimp [C_pref]; positivity
  set C_up1 : ℝ := C_pref * (C_swap1 + C_swap2 + C_coarse + C_mid + C_uh + C_gwz_m) + 1
  set C_up2 : ℝ := C_pref * (fam.Cmass * C_26 * G_κ) + 1
  refine ⟨H, L, hH5, hHL, C_up1, by dsimp [C_up1]; positivity, C_up2, by dsimp [C_up2]; positivity,
    fun S hS n hn1 C_rec hCrec Q_top P_top hQP_nn ⟨hQ_bd, hP_bd, hQP_prod, hQP_cross, hQ0_Pk⟩ ↦ ?_⟩
  set μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
  haveI : IsFiniteMeasure μ' := ⟨by
    dsimp [μ']
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  set m_tot : ℝ := (μ' univ).toReal
  have hm_tot_nn : 0 ≤ m_tot := ENNReal.toReal_nonneg
  set r : ℝ := (2 : ℝ)⁻¹ ^ n
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  set σ_r : ℝ := C_diam * r
  have hσ_r : 0 < σ_r := by positivity
  set M_tr : ℝ := r ^ (-(20 : ℝ))
  have hM_tr : 0 < M_tr := by positivity
  set N₀ : ℕ := H * n
  set t_H : ℝ := (2 : ℝ)⁻¹ ^ N₀
  have hμ'_le_avg : ∀ E : Set (Z (k' + 1) 2), MeasurableSet E → μ' E ≤ spatialAvg fam.σ E := by
    intro E hE; dsimp [μ']
    rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (hE.preimage measurable_snd)]
    calc (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Prod.snd ⁻¹' E ∩ S)
        ≤ (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (univ ×ˢ E) := measure_mono fun p hp ↦ ⟨mem_univ _, hp.1⟩
      _ = spatialAvg fam.σ E := by
          unfold jointLaw spatialAvg
          rw [Measure.compProd_apply (MeasurableSet.univ.prod hE),
            Measure.bind_apply hE fam.σ.measurable.aemeasurable]
          refine lintegral_congr fun A ↦ by congr 1; ext x; simp
  have hμ'_mmax : m_tot ≤ m_max := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) (hμ'_le_avg univ MeasurableSet.univ)
    dsimp [m_tot, m_max]; linarith
  have hμ'_suppK : μ' Kᶜ = 0 := by
    refine le_antisymm ((hμ'_le_avg Kᶜ fam.hK.isClosed.measurableSet.compl).trans ?_) zero_le
    unfold spatialAvg
    rw [Measure.bind_apply fam.hK.isClosed.measurableSet.compl fam.σ.measurable.aemeasurable]
    exact le_of_eq ((lintegral_eq_zero_iff (Kernel.measurable_coe fam.σ fam.hK.isClosed.measurableSet.compl)).mpr
      (ae_of_all _ fun A ↦ fam.hsupp A))
  have hμ'_suppRK : μ' {x | R_K < ‖x‖} = 0 := by
    refine measure_mono_null (s := {x | R_K < ‖x‖}) (t := Kᶜ) (fun x hx ↦ show x ∉ K from fun hK ↦ ?_) hμ'_suppK
    have hle := hK_sub_RK hK; rw [Metric.mem_closedBall, dist_zero_right] at hle
    exact not_lt.mpr hle hx
  have hμ'_cube_s : ∀ (i : ℕ) (q : (Fin (k' + 1) → ℤ) × (Fin 2 → ℤ)),
      μ' (cube i q) ≤ ENNReal.ofReal (C_ball * ((2 : ℝ)⁻¹ ^ i) ^ s) := by
    intro i q
    by_cases hne : (cube i q).Nonempty
    · obtain ⟨x, hx⟩ := hne; rw [show q = cell i x from hx.symm]
      refine (hμ'_le_avg _ (measurableSet_cube_match i _)).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top (spatialAvg fam.σ) _)]
      exact ENNReal.ofReal_le_ofReal (hQ_frost i x)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
  have hm_le_NQ0 : m_tot ≤ N_K * Q_top 0 := by
    have hcov := hCovK μ' hμ'_suppK (hQP_nn 0 (Nat.zero_le _)).1 (hQ_bd 0 (Nat.zero_le _))
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcov
    rwa [ENNReal.toReal_ofReal (mul_nonneg hN_K.le (hQP_nn 0 (Nat.zero_le _)).1)] at h1
  obtain ⟨g, hg_meas, hg_nn, hg_supp, _, hae_g⟩ := hDensity μ' hμ'_suppRK hμ'_mmax hμ'_cube_s
  have hae_g_5 : ∀ᵐ M ∂(volume.restrict (box k' 3 b')),
      let ν_M := (μ'.map (splitZ k')).map (PA M)
      Integrable (fun ξ : E 3 ↦ ‖charFun ν_M ξ‖ ^ 2) volume ∧
      Integrable (g M) volume ∧
      Integrable (fun x : E 3 ↦ (g M x) ^ 2) volume ∧
      (∫ x : E 3, (g M x) ^ 2 ∂volume = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν_M ξ‖ ^ 2 ∂volume) ∧
      (∀ y : E 3, ∫ x : E 3, (g M (x + y) - g M x) ^ 2 ∂volume =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
            ‖charFun ν_M ξ‖ ^ 2 ∂volume) := by
    filter_upwards [hae_g] with M ⟨h1, h2, h3, h4, _, h6⟩; exact ⟨h1, h2, h3, h4, h6⟩
  have hae_g_2 : ∀ᵐ M ∂(volume.restrict (box k' 3 b')),
      Integrable (g M) volume ∧ ∀ ξ : E 3, fHat3 (g M) ξ = charFun ((μ'.map (splitZ k')).map (PA M)) ξ := by
    filter_upwards [hae_g] with M ⟨_, h2, _, _, h5, _⟩; exact ⟨h2, h5⟩
  have hLHS_le := pos_gE_and_shearM_reduction_9b fam hS n
  have hmaster_Mc := master_shearM_decomposition fam hS hR₀_1 hM_tr hσ_r N₀ hg_meas hg_nn hg_supp hae_g_2
  have hT24 := (hTrunc24 μ' g hg_meas hg_nn hμ'_mmax hμ'_cube_s hae_g_5 M_tr hM_tr).1
  have hMtr_inv : (M_tr)⁻¹ = r ^ (20 : ℝ) := by
    dsimp [M_tr]; rw [← Real.rpow_neg hr_pos.le, neg_neg]
  -- Term 1 (`g - h_tr`):
  have hTerm1 :
      ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * fam.Cmass * Vbox2) *
        ∫⁻ M in box k' 3 b', ∫⁻ x : E 3, ENNReal.ofReal (g M x - min (g M x) M_tr) ∂volume ∂volume ≤
      ENNReal.ofReal (C_swap1 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
    refine (mul_le_mul_right hT24 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hr_pow : r ^ (-(2 : ℝ)) * r ^ (20 : ℝ) ≤ r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by
      rw [← Real.rpow_add hr_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
    have hsqrt1 : 1 ≤ Real.sqrt C_rec := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCrec
    have hσ_eq : (2 * Real.pi * σ_r ^ 2)⁻¹ = (2 * Real.pi * C_diam ^ 2)⁻¹ * r ^ (-(2 : ℝ)) := by
      dsimp [σ_r]
      rw [mul_pow, mul_inv, mul_inv, Real.rpow_neg hr_pos.le, Real.rpow_two]; ring
    rw [div_eq_mul_inv, hMtr_inv, hσ_eq]
    calc (2 * Real.pi * C_diam ^ 2)⁻¹ * r ^ (-(2 : ℝ)) * fam.Cmass * Vbox2 * (C_24 * m_tot * r ^ (20 : ℝ))
        = C_swap1 * 1 * m_tot * (r ^ (-(2 : ℝ)) * r ^ (20 : ℝ)) := by dsimp [C_swap1]; ring
      _ ≤ C_swap1 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by gcongr
  -- Term 2 (Low + High via modular lemmas):
  have hLow := low_freq_bound_9b fam hS hj5 hj8 hε0 hε_small hH5 hHL hn1 hCrec hC_24 hC_src hC_out hN_K
    hg_meas hg_nn (fun i hi ↦ ⟨(hQP_nn i hi).1, (hQP_nn i hi).2.1⟩) hQP_prod hm_le_NQ0 hae_g_2 hT24
    (fun i hi ↦ hSrc μ' i (hQP_nn i (by nlinarith)).1 (hQ_bd i (by nlinarith)))
    (fun A hA i hi ↦ by
      have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
      haveI : IsFiniteMeasure (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) := ⟨by
        rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ]
        exact ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top⟩
      exact hOut _ i (hQP_nn i (by nlinarith)).2.1 (hP_bd A hA i (by nlinarith)))
  have hT25_all : ∀ k₀, 5 * n ≤ k₀ → k₀ ≤ H * n →
      let ν_h : Mat k' 3 → Measure (E 3) := fun M ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (min (g M x) M_tr))
      let tk₀ : ℝ := (2 : ℝ)⁻¹ ^ k₀
      ENNReal.ofReal (P_top k₀) *
        ∫⁻ M in box k' 3 b', ∫⁻ η in {η : E 3 | tk₀⁻¹ ≤ ‖η‖},
          ENNReal.ofReal (‖charFun (ν_h M) η‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (C_25 * m_tot *
          ((C_K * C_rec * r ^ (-3 * ε)) * G_j5 * tk₀ ^ 2 + P_top k₀ * ((2 : ℝ)⁻¹ ^ (L * n)) ^ (s - 3))) := by
    intro k₀ hk₀5 hk₀H
    have hk₀L : k₀ ≤ L * n := hk₀H.trans (Nat.mul_le_mul_right n hHL)
    have hcross_hyp : ∀ i ≤ L * n, Q_top i * P_top k₀ ≤
        (C_K * C_rec * r ^ (-3 * ε)) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * max 1 (((2 : ℝ)⁻¹ ^ k₀ / ((2 : ℝ)⁻¹ ^ i)) ^ 2) := by
      intro i hiL
      have h1 := hQP_cross i hiL k₀ hk₀5 hk₀H
      have hCK : C_rec * r ^ (-3 * ε) ≤ C_K * C_rec * r ^ (-3 * ε) := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC_K
      exact h1.trans (by gcongr)
    have hmP_hyp : m_tot * P_top k₀ ≤ C_K * C_rec * r ^ (-3 * ε) := by
      have h1 := hQ0_Pk k₀ hk₀5 hk₀H
      have hNK : N_K ≤ C_K := le_max_right 1 N_K
      calc m_tot * P_top k₀ ≤ (N_K * Q_top 0) * P_top k₀ :=
            mul_le_mul_of_nonneg_right hm_le_NQ0 (hQP_nn k₀ hk₀L).2.1
        _ = N_K * (Q_top 0 * P_top k₀) := by ring
        _ ≤ C_K * (C_rec * r ^ (-3 * ε)) :=
            mul_le_mul hNK h1 (mul_nonneg (hQP_nn 0 (Nat.zero_le _)).1 (hQP_nn k₀ hk₀L).2.1) (by positivity)
        _ = C_K * C_rec * r ^ (-3 * ε) := by ring
    exact hTrunc25 μ' g hg_meas hg_nn hμ'_cube_s hae_g_5 M_tr hM_tr (L * n) Q_top j_exp
      (P_top k₀) (C_K * C_rec * r ^ (-3 * ε)) ((2 : ℝ)⁻¹ ^ k₀) hj5 (hQP_nn k₀ hk₀L).2.1 (by positivity)
      (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
      (fun i hi ↦ (hQP_nn i hi).1) hQ_bd hcross_hyp hmP_hyp
  have hHigh := high_freq_bound_9b hs3 fam hS hj5 hj8 hε0 hε_small hH5 hHL hLs hn1 hCrec hC_25 hC_out hN_K
    hg_meas hg_nn hQP_nn hP_bd hOut hT25_all
  let LowSet : Set (E 2) := {ξ : E 2 | ‖ξ‖ < (2 : ℝ) ^ (5 * n)}
  have hLow_m : MeasurableSet LowSet := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hcf_nh_meas := meas_charFun_nh_9b hg_meas hg_nn hM_tr
  have hcf_out_meas := meas_charFun_out_9b fam hS
  have hΔ_meas := meas_Delta_9b σ_r t_H
  have hTerm2 :
      ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
        ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ : E 2, ENNReal.ofReal
            (‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (min (g M x) M_tr)) (liftC c ξ)‖ *
              ‖charFun (((fam.σ (shearM M c)).restrict (Prod.mk (shearM M c) ⁻¹' S)).map (PA (shearM M c))) ξ‖ *
              |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)|) ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal ((C_swap2 + C_coarse + C_mid + C_uh) * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
    have hF_meas := measurable_triple_of_factors hcf_nh_meas hcf_out_meas hΔ_meas continuous_shearM.measurable meas_liftC_9b
    have hsplit := lintegral_triple_split_low (b := b) (b' := b') hLow_m hF_meas
    rw [hsplit, mul_add]
    refine (add_le_add hLow hHigh).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  -- Term 3 (GWZ tail):
  have hTerm3 :
      ENNReal.ofReal fam.Cmass *
        ∑' d : ℕ, ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          supFiberL1 c (hBand (volume.withDensity fun x ↦ ENNReal.ofReal (min (g M x) M_tr))
            ((2 : ℝ)⁻¹ ^ (N₀ + d))) ∂volume ∂volume ≤
      ENNReal.ofReal (C_gwz_m * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) +
        (fam.Cmass * C_26 * G_κ) * r ^ (3 : ℝ)) := by
    have hterm_d : ∀ d : ℕ,
        ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          supFiberL1 c (hBand (volume.withDensity fun x ↦ ENNReal.ofReal (min (g M x) M_tr))
            ((2 : ℝ)⁻¹ ^ (N₀ + d))) ∂volume ∂volume ≤
        ENNReal.ofReal (C_26 * (M_tr + m_tot / M_tr) * t_H ^ κ) * ENNReal.ofReal (((2 : ℝ) ^ (-κ)) ^ d) := by
      intro d
      have h26 := hGWZ26 μ' g hg_meas hg_nn hg_supp hμ'_mmax hμ'_cube_s hae_g_5 M_tr ((2 : ℝ)⁻¹ ^ (N₀ + d)) hM_tr
        (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
      refine h26.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : ((2 : ℝ)⁻¹ ^ (N₀ + d)) ^ κ = t_H ^ κ * ((2 : ℝ) ^ (-κ)) ^ d := by
        dsimp [t_H]
        rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) d, ← Real.rpow_mul (by positivity),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-κ)) d, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hpow]; ring
    have hsum_d : ∑' d : ℕ, ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          supFiberL1 c (hBand (volume.withDensity fun x ↦ ENNReal.ofReal (min (g M x) M_tr))
            ((2 : ℝ)⁻¹ ^ (N₀ + d))) ∂volume ∂volume ≤
        ENNReal.ofReal (C_26 * (M_tr + m_tot / M_tr) * t_H ^ κ * G_κ) := by
      calc ∑' d : ℕ, _
          ≤ ∑' d : ℕ, ENNReal.ofReal (C_26 * (M_tr + m_tot / M_tr) * t_H ^ κ) *
              ENNReal.ofReal (((2 : ℝ) ^ (-κ)) ^ d) := tsum_le_tsum hterm_d
        _ = ENNReal.ofReal (C_26 * (M_tr + m_tot / M_tr) * t_H ^ κ) *
              ∑' d : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-κ)) ^ d) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (C_26 * (M_tr + m_tot / M_tr) * t_H ^ κ) * ENNReal.ofReal G_κ :=
            mul_le_mul_right (tsum_ofReal_pow_le (by positivity) hq_κ) _
        _ = ENNReal.ofReal (C_26 * (M_tr + m_tot / M_tr) * t_H ^ κ * G_κ) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    refine (mul_le_mul_right hsum_d _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have htH_κ : t_H ^ κ ≤ r ^ (25 : ℝ) := by
      have h1 : t_H ^ κ = r ^ ((H : ℝ) * κ) := by
        dsimp [t_H, r, N₀]
        rw [mul_comm H n, pow_mul, ← Real.rpow_natCast (((2 : ℝ)⁻¹ ^ n)) H, ← Real.rpow_mul hr_pos.le]
      rw [h1]; exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hHκ
    have hM1 : M_tr * t_H ^ κ ≤ r ^ (3 : ℝ) := by
      calc M_tr * t_H ^ κ ≤ r ^ (-(20 : ℝ)) * r ^ (25 : ℝ) := mul_le_mul_of_nonneg_left htH_κ (by positivity)
        _ = r ^ (5 : ℝ) := by rw [← Real.rpow_add hr_pos]; norm_num
        _ ≤ r ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by norm_num)
    have hM2 : (m_tot / M_tr) * t_H ^ κ ≤ Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by
      have hsqrt1 : 1 ≤ Real.sqrt C_rec := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCrec
      rw [div_eq_mul_inv, hMtr_inv]
      calc m_tot * r ^ (20 : ℝ) * t_H ^ κ
          ≤ m_tot * r ^ (20 : ℝ) * r ^ (25 : ℝ) := mul_le_mul_of_nonneg_left htH_κ (by positivity)
        _ = 1 * m_tot * r ^ (45 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hr_pos]; norm_num
        _ ≤ Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by
            have hr45 : r ^ (45 : ℝ) ≤ r ^ (j_exp / 2 - 2 - 3 * ε / 2) :=
              Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hsqrt1 hm_tot_nn) hr45 (by positivity) (by positivity)
    dsimp [C_gwz_m]
    have hsplit : fam.Cmass * (C_26 * (M_tr + m_tot / M_tr) * t_H ^ κ * G_κ) =
        fam.Cmass * C_26 * G_κ * ((m_tot / M_tr) * t_H ^ κ) +
        fam.Cmass * C_26 * G_κ * (M_tr * t_H ^ κ) := by ring
    rw [hsplit]
    have hcoeff_nn : 0 ≤ fam.Cmass * C_26 * G_κ := by positivity
    have ha1 := mul_le_mul_of_nonneg_left hM2 hcoeff_nn
    have ha2 := mul_le_mul_of_nonneg_left hM1 hcoeff_nn
    linarith
  -- Final assembly:
  refine hLHS_le.trans ((mul_le_mul_right hmaster_Mc _).trans ?_)
  refine (mul_le_mul_right (add_le_add (add_le_add hTerm1 hTerm2) hTerm3) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hr_main : r ^ 2 * r ^ (j_exp / 2 - 2 - 3 * ε / 2) = r ^ (j_exp / 2 - 3 * ε / 2) := by
    rw [← Real.rpow_two r, ← Real.rpow_add hr_pos]; congr 1; ring
  have hr_5 : r ^ 2 * r ^ (3 : ℝ) = r ^ (5 : ℝ) := by
    rw [← Real.rpow_two r, ← Real.rpow_add hr_pos]; norm_num
  have hLHS_eq : C_pref * r ^ 2 *
      (C_swap1 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) +
        (C_swap2 + C_coarse + C_mid + C_uh) * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) +
        (C_gwz_m * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) + fam.Cmass * C_26 * G_κ * r ^ (3 : ℝ))) =
      C_pref * (C_swap1 + C_swap2 + C_coarse + C_mid + C_uh + C_gwz_m) *
        Real.sqrt C_rec * m_tot * (r ^ 2 * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) +
      C_pref * (fam.Cmass * C_26 * G_κ) * (r ^ 2 * r ^ (3 : ℝ)) := by ring
  rw [hLHS_eq, hr_main, hr_5]
  dsimp [C_up1, C_up2]
  have h1 : 0 ≤ Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 3 * ε / 2) := by positivity
  have h2 : 0 ≤ r ^ (5 : ℝ) := by positivity
  linarith

/-! ### Part 2: Longer-Record Slicing, Borel–Cantelli, and Full Proposition 2.1 Bootstrap -/

set_option maxHeartbeats 800000 in
/-- **Longer-record Borel–Cantelli slice (`slice_upgraded_R`):**
For any `5 < j_exp < 8`, `0 < ε < 1 / 20`, and `J_start : ℕ`, at `jointLaw`-a.e. `(A, x)`
satisfying `q_i p_i ≤ (2⁻¹^i)^j_exp` for all `i ≥ J_start`, eventually `q_n p_n / f_n ≤ (2⁻¹^n)^(j_exp/2 - 5ε)`. -/
theorem slice_upgraded_R {k' : ℕ} (hk' : 1 ≤ k') {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    {K : Set (Z (k' + 1) 2)} (fam : SingletonFamily (k' + 1) s K) (hGWZ : GWZShadingEstimate)
    {j_exp ε : ℝ} (hj5 : 5 < j_exp) (hj8 : j_exp < 8) (hε0 : 0 < ε) (hε_small : ε < 1 / 20)
    (J_start : ℕ) :
    ∀ᵐ p ∂(@jointLaw (k' + 1) 2 fam.σ fam.hSFin),
      (p.1 ∈ box (k' + 1) 2 fam.b ∧ p.2 ∈ K ∧
        (∀ i ≥ J_start, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp) ∧
        (∀ i : ℕ, 0 < massF fam.σ i p.1 p.2)) →
      ∀ᶠ n : ℕ in atTop,
        massQ fam.σ n p.2 * massP fam.σ n p.1 p.2 / massF fam.σ n p.1 p.2 ≤
          ((2 : ℝ)⁻¹ ^ n) ^ (j_exp / 2 - 5 * ε) := by
  let _ : IsSFiniteKernel fam.σ := fam.hSFin
  haveI := isFiniteMeasure_spatialAvg fam
  haveI := isFiniteMeasure_jointLaw fam
  have hs0 : 0 < s := by linarith
  obtain ⟨H, L, hH5, hHL, C_up1, hCup1, C_up2, hCup2, hpair⟩ :=
    upgraded_pairing_on_record hk' hs3 hs4 fam hGWZ hj5 hj8 hε0 hε_small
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
  obtain ⟨RK, hRK⟩ := fam.hK.isBounded.subset_closedBall (0 : Z (k' + 1) 2)
  set R_src : ℝ := max RK 1
  have hR_src : 1 ≤ R_src := le_max_right RK 1
  set R_out : ℝ := R_src * (1 + ((k' + 1 : ℕ) : ℝ) * fam.b) + 1
  have hR_out : 1 ≤ R_out := by dsimp [R_out]; nlinarith [mul_nonneg (Nat.cast_nonneg (k' + 1)) fam.hb.le]
  have hbox_meas : MeasurableSet (box (k' + 1) 2 fam.b) := by
    have hEq : box (k' + 1) 2 fam.b = ⋂ (i : Fin 2) (l : Fin (k' + 1)), {A : Mat (k' + 1) 2 | |A i l| ≤ fam.b} := by
      ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      (isClosed_le (continuous_abs.comp ((continuous_apply l).comp (continuous_apply i)))
        continuous_const).measurableSet
  let E₀ : Set (Mat (k' + 1) 2 × Z (k' + 1) 2) :=
    {p | p.1 ∈ box (k' + 1) 2 fam.b ∧ p.2 ∈ K ∧
      (∀ i ≥ J_start, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp) ∧
      (∀ i : ℕ, 0 < massF fam.σ i p.1 p.2)}
  have hE₀_meas : MeasurableSet E₀ := by
    have h1 : MeasurableSet {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | p.1 ∈ box (k' + 1) 2 fam.b} :=
      hbox_meas.preimage measurable_fst
    have h2 : MeasurableSet {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | p.2 ∈ K} :=
      fam.hK.isClosed.measurableSet.preimage measurable_snd
    have h3 : MeasurableSet {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | ∀ i ≥ J_start,
        massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp} := by
      have hEq : {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | ∀ i ≥ J_start,
          massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp} =
          ⋂ (i : ℕ) (_ : i ≥ J_start),
            {p | massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp} := by ext p; simp
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (((measurable_massQ fam.σ i).comp measurable_snd).mul (measurable_massP fam.σ i))
          measurable_const
    have h4 : MeasurableSet {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | ∀ i : ℕ, 0 < massF fam.σ i p.1 p.2} := by
      have hEq : {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | ∀ i : ℕ, 0 < massF fam.σ i p.1 p.2} =
          ⋂ i : ℕ, {p | 0 < massF fam.σ i p.1 p.2} := by ext p; simp
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_massF fam.σ i)
    exact h1.inter (h2.inter (h3.inter h4))
  let Bad : ℕ → Set (Mat (k' + 1) 2 × Z (k' + 1) 2) := fun n ↦
    {p ∈ E₀ | ((2 : ℝ)⁻¹ ^ n) ^ (j_exp / 2 - 5 * ε) <
      massQ fam.σ n p.2 * massP fam.σ n p.1 p.2 / massF fam.σ n p.1 p.2}
  have hBad_meas : ∀ n : ℕ, MeasurableSet (Bad n) := fun n ↦
    hE₀_meas.inter (measurableSet_lt measurable_const
      ((((measurable_massQ fam.σ n).comp measurable_snd).mul (measurable_massP fam.σ n)).div
        (measurable_massF fam.σ n)))
  -- Number of bins `B` is independent of `n`:
  set D_pow : ℕ := (k' + 4) * L + 2
  set B : ℕ := Nat.ceil (((M_int : ℝ) + (D_pow : ℝ)) / ε) + 1
  set C_rec : ℝ := max 1 (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp)
  have hCrec1 : 1 ≤ C_rec := le_max_left _ _
  set μ_tot : ℝ := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ).toReal
  have hμ_tot_nn : 0 ≤ μ_tot := ENNReal.toReal_nonneg
  set Vbox_vol : ℝ := (2 * fam.b) ^ ((k' + 1) * 2)
  have hVbox_vol_nn : 0 ≤ Vbox_vol := by dsimp [Vbox_vol]; have := fam.hb; positivity
  have hRsrc_nn : 0 ≤ R_src := by dsimp [R_src]; positivity
  have hRout_nn : 0 ≤ R_out := by dsimp [R_out]; have := fam.hb; positivity
  set C_tiny_Q : ℝ := (2 * R_src + 5) ^ (k' + 3)
  have hCtinyQ_nn : 0 ≤ C_tiny_Q := by dsimp [C_tiny_Q]; positivity
  set C_tiny_P : ℝ := Vbox_vol * (2 * R_out + 5) ^ 2
  have hCtinyP_nn : 0 ≤ C_tiny_P := by dsimp [C_tiny_P]; positivity
  set C_main : ℝ := C_tiny_Q + C_tiny_P + ((H : ℝ) + 1) * ((L : ℝ) + 1) * μ_tot +
    ((L : ℝ) + 2) ^ (2 * B) * (2 * μ_tot + C_up2) + C_up1 * Real.sqrt C_rec * μ_tot
  have hCmain_nn : 0 ≤ C_main := by dsimp [C_main]; positivity
  have hBad_n : ∀ n : ℕ, 1 ≤ n →
      (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad n) ≤
        ENNReal.ofReal (C_main * ((n : ℝ) + 2) ^ (2 * B + 2) * ((2 : ℝ)⁻¹ ^ n) ^ ε) := by
    intro n hn1
    set r : ℝ := (2 : ℝ)⁻¹ ^ n
    have hr_pos : 0 < r := by positivity
    have hr_lt1 : r < 1 := by
      dsimp [r]; exact pow_lt_one₀ (by positivity) (by norm_num) (by omega)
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
    let TinyQ : Set (Mat (k' + 1) 2 × Z (k' + 1) 2) := {p ∈ E₀ | massQ fam.σ N_rec p.2 < thresh}
    let TinyP : Set (Mat (k' + 1) 2 × Z (k' + 1) 2) := {p ∈ E₀ | massP fam.σ N_rec p.1 p.2 < thresh}
    let ChildBad_ki : ℕ → ℕ → Set (Mat (k' + 1) 2 × Z (k' + 1) 2) := fun k i ↦
      {p ∈ E₀ | outputPush fam.σ p.1 (outputCube i (outputCell i (PA p.1 p.2))) <
        ENNReal.ofReal (r ^ ε * ((2 : ℝ) ^ (i - k))⁻¹ ^ 2) *
          outputPush fam.σ p.1 (outputCube k (outputCell k (PA p.1 p.2)))}
    let ChildBad : Set (Mat (k' + 1) 2 × Z (k' + 1) 2) :=
      ⋃ k ∈ Finset.Icc (5 * n) (H * n), ⋃ i ∈ Finset.Icc k N_rec, ChildBad_ki k i
    let GoodN : Set (Mat (k' + 1) 2 × Z (k' + 1) 2) :=
      {p ∈ E₀ | thresh ≤ massQ fam.σ N_rec p.2 ∧ thresh ≤ massP fam.σ N_rec p.1 p.2} \ ChildBad
    -- (a) `TinyQ` bound:
    have hTinyQ : (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) TinyQ ≤ ENNReal.ofReal (C_tiny_Q * r ^ 2) := by
      set Mq : ℤ := ⌈(2 : ℝ) ^ N_rec * R_src⌉ + 1
      let box1 : Finset (Fin (k' + 1) → ℤ) := Fintype.piFinset fun _ : Fin (k' + 1) ↦ Finset.Icc (-Mq) Mq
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
      have hcard_le : (cubes.card : ℝ) ≤ C_tiny_Q * ((2 : ℝ) ^ N_rec) ^ (k' + 3) := by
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
        have h1 : (box1.card : ℝ) = ((Finset.Icc (-Mq) Mq).card : ℝ) ^ (k' + 1) := by
          dsimp [box1]; rw [Fintype.card_piFinset]; simp
        have h2 : (box2.card : ℝ) = ((Finset.Icc (-Mq) Mq).card : ℝ) ^ 2 := by
          dsimp [box2]; rw [Fintype.card_piFinset]; simp
        dsimp [cubes, C_tiny_Q]
        rw [Finset.card_product, Nat.cast_mul, h1, h2, ← pow_add, ← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hIcc (k' + 3)
      have hmeas_U : MeasurableSet (⋃ q ∈ smallCubes, cube N_rec q) :=
        Finset.measurableSet_biUnion _ fun q _ ↦ measurableSet_cube_match N_rec q
      have hjl_eq : (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (univ ×ˢ ⋃ q ∈ smallCubes, cube N_rec q) =
          spatialAvg fam.σ (⋃ q ∈ smallCubes, cube N_rec q) := by
        unfold jointLaw spatialAvg
        rw [Measure.compProd_apply (MeasurableSet.univ.prod hmeas_U),
          Measure.bind_apply hmeas_U fam.σ.measurable.aemeasurable]
        refine lintegral_congr fun A ↦ by congr 1; ext x; simp
      calc (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) TinyQ
          ≤ spatialAvg fam.σ (⋃ q ∈ smallCubes, cube N_rec q) := hjl_eq ▸ measure_mono hsub_Q
        _ ≤ ∑ q ∈ smallCubes, spatialAvg fam.σ (cube N_rec q) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _q ∈ smallCubes, ENNReal.ofReal thresh := Finset.sum_le_sum fun q hq ↦ by
            rw [← ENNReal.ofReal_toReal (measure_ne_top (spatialAvg fam.σ) _)]
            exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hq).2.le
        _ = (smallCubes.card : ℝ≥0∞) * ENNReal.ofReal thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (cubes.card : ℝ≥0∞) * ENNReal.ofReal thresh := by gcongr; exact Finset.filter_subset _ _
        _ ≤ ENNReal.ofReal (C_tiny_Q * ((2 : ℝ) ^ N_rec) ^ (k' + 3)) * ENNReal.ofReal thresh := by
            rw [← ENNReal.ofReal_natCast]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard_le) _
        _ = ENNReal.ofReal (C_tiny_Q * (((2 : ℝ) ^ N_rec) ^ (k' + 3) * thresh)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (C_tiny_Q * r ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hpow : ((2 : ℝ) ^ N_rec) ^ (k' + 3) * thresh = r ^ (L + 2) := by
              dsimp [thresh, N_rec, D_pow, r]
              rw [show (k' + 4) * L + 2 = L * (k' + 3) + (L + 2) by ring, pow_add ((2 : ℝ)⁻¹ ^ n), ← mul_assoc,
                ← pow_mul, ← pow_mul, inv_pow, show n * (L * (k' + 3)) = (L * n) * (k' + 3) by ring,
                mul_inv_cancel₀ (by positivity), one_mul]
            rw [hpow]; exact pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
    -- (b) `TinyP` bound:
    have hTinyP : (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) TinyP ≤ ENNReal.ofReal (C_tiny_P * r ^ 2) := by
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
      have hslice_A : ∀ A : Mat (k' + 1) 2,
          fam.σ A (Prod.mk A ⁻¹' TinyP) ≤
            (box (k' + 1) 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 2)) A := by
        intro A
        by_cases hA : A ∈ box (k' + 1) 2 fam.b
        · rw [indicator_of_mem hA]
          let smallO := ocubes.filter fun q ↦ (outputPush fam.σ A (outputCube N_rec q)).toReal < thresh
          have hsub_A : Prod.mk A ⁻¹' TinyP ⊆ PA A ⁻¹' (⋃ q ∈ smallO, outputCube N_rec q) := by
            intro x hx
            refine mem_biUnion (x := outputCell N_rec (PA A x)) ?_ rfl
            rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨?_, hx.2⟩
            rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
            have hxR := hRK hx.1.2.1
            rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hxR
            have hPA_le : |PA A x i| ≤ R_out := by
              have hval : PA A x i = x.2 i - ∑ j : Fin (k' + 1), A i j * x.1 j := by
                simp [PA, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
              have hsum : |∑ j : Fin (k' + 1), A i j * x.1 j| ≤ ((k' + 1 : ℕ) : ℝ) * fam.b * R_src := by
                calc |∑ j : Fin (k' + 1), A i j * x.1 j|
                    ≤ ∑ j : Fin (k' + 1), |A i j * x.1 j| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _j : Fin (k' + 1), (fam.b * R_src) := Finset.sum_le_sum fun j _ ↦ by
                      rw [abs_mul]
                      exact mul_le_mul (hA i j) (((PiLp.norm_apply_le x.1 j).trans hxR.1).trans (le_max_left RK 1))
                        (abs_nonneg _) fam.hb.le
                  _ = ((k' + 1 : ℕ) : ℝ) * fam.b * R_src := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
              have hx2 : |x.2 i| ≤ R_src := ((PiLp.norm_apply_le x.2 i).trans hxR.2).trans (le_max_left RK 1)
              rw [hval]
              have htri := abs_sub (x.2 i) (∑ j : Fin (k' + 1), A i j * x.1 j)
              dsimp [R_out]; linarith
            have hsc : |(2 : ℝ) ^ N_rec * PA A x i| ≤ (2 : ℝ) ^ N_rec * R_out := by
              rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left hPA_le (by positivity)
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
          have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          have hU_m : MeasurableSet (⋃ q ∈ smallO, outputCube N_rec q) :=
            Finset.measurableSet_biUnion _ fun q _ ↦ measurableSet_outputCube_match N_rec q
          haveI : IsFiniteMeasure (outputPush fam.σ A) := ⟨by
            unfold outputPush; rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
            exact (fam.hmass A).trans_lt ENNReal.ofReal_lt_top⟩
          calc fam.σ A (Prod.mk A ⁻¹' TinyP)
              ≤ fam.σ A (PA A ⁻¹' (⋃ q ∈ smallO, outputCube N_rec q)) := measure_mono hsub_A
            _ = outputPush fam.σ A (⋃ q ∈ smallO, outputCube N_rec q) := (Measure.map_apply hPA_m hU_m).symm
            _ ≤ ∑ q ∈ smallO, outputPush fam.σ A (outputCube N_rec q) := measure_biUnion_finset_le _ _
            _ ≤ ∑ _q ∈ smallO, ENNReal.ofReal thresh := Finset.sum_le_sum fun q hq ↦ by
                rw [← ENNReal.ofReal_toReal (measure_ne_top (outputPush fam.σ A) _)]
                exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hq).2.le
            _ = (smallO.card : ℝ≥0∞) * ENNReal.ofReal thresh := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (ocubes.card : ℝ≥0∞) * ENNReal.ofReal thresh := by gcongr; exact Finset.filter_subset _ _
            _ ≤ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * ((2 : ℝ) ^ N_rec) ^ 2) * ENNReal.ofReal thresh := by
                rw [← ENNReal.ofReal_natCast]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard_p) _
            _ = ENNReal.ofReal ((2 * R_out + 5) ^ 2 * (((2 : ℝ) ^ N_rec) ^ 2 * thresh)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            _ ≤ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 2) := by
                apply ENNReal.ofReal_le_ofReal
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hpow : ((2 : ℝ) ^ N_rec) ^ 2 * thresh = r ^ ((k' + 2) * L + 2) := by
                  dsimp [thresh, N_rec, D_pow, r]
                  rw [show (k' + 4) * L + 2 = L * 2 + ((k' + 2) * L + 2) by ring, pow_add ((2 : ℝ)⁻¹ ^ n), ← mul_assoc,
                    ← pow_mul, ← pow_mul, inv_pow, show n * (L * 2) = (L * n) * 2 by ring,
                    mul_inv_cancel₀ (by positivity), one_mul]
                rw [hpow]; exact pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
        · rw [indicator_of_notMem hA, fam.hzero A hA, Measure.coe_zero, Pi.zero_apply]
      rw [jointLaw, Measure.compProd_apply hTinyP_m]
      calc ∫⁻ A, fam.σ A (Prod.mk A ⁻¹' TinyP) ∂volume
          ≤ ∫⁻ A, (box (k' + 1) 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 2)) A ∂volume :=
            lintegral_mono hslice_A
        _ = ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 2) * volume (box (k' + 1) 2 fam.b) := by
            rw [lintegral_indicator hbox_meas, setLIntegral_const]
        _ = ENNReal.ofReal (C_tiny_P * r ^ 2) := by
            have hvol := volume_box_match (k := k' + 1) (m := 2) (b := fam.b) fam.hb.le
            rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [C_tiny_P, Vbox_vol]; ring
    -- (c) `ChildBad` bound via `child_comparison_bad_le`:
    have hChildBad_meas : MeasurableSet ChildBad := by
      refine Finset.measurableSet_biUnion _ fun k _ ↦ Finset.measurableSet_biUnion _ fun i _ ↦ ?_
      have h1 : Measurable fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
          outputPush fam.σ p.1 (outputCube i (outputCell i (PA p.1 p.2))) := by
        have hEq : (fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
            outputPush fam.σ p.1 (outputCube i (outputCell i (PA p.1 p.2)))) =
            fun p ↦ ENNReal.ofReal (massP fam.σ i p.1 p.2) := by
          ext p; unfold massP
          have hPA_m : Measurable (PA p.1) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          have hfin : outputPush fam.σ p.1 (outputCube i (outputCell i (PA p.1 p.2))) ≠ ⊤ := by
            unfold outputPush
            refine (measure_mono (subset_univ _)).trans_lt ?_ |>.ne
            rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
            exact (fam.hmass p.1).trans_lt ENNReal.ofReal_lt_top
          exact (ENNReal.ofReal_toReal hfin).symm
        rw [hEq]; exact ENNReal.measurable_ofReal.comp (measurable_massP fam.σ i)
      have h2 : Measurable fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
          outputPush fam.σ p.1 (outputCube k (outputCell k (PA p.1 p.2))) := by
        have hEq : (fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
            outputPush fam.σ p.1 (outputCube k (outputCell k (PA p.1 p.2)))) =
            fun p ↦ ENNReal.ofReal (massP fam.σ k p.1 p.2) := by
          ext p; unfold massP
          have hPA_m : Measurable (PA p.1) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          have hfin : outputPush fam.σ p.1 (outputCube k (outputCell k (PA p.1 p.2))) ≠ ⊤ := by
            unfold outputPush
            refine (measure_mono (subset_univ _)).trans_lt ?_ |>.ne
            rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
            exact (fam.hmass p.1).trans_lt ENNReal.ofReal_lt_top
          exact (ENNReal.ofReal_toReal hfin).symm
        rw [hEq]; exact ENNReal.measurable_ofReal.comp (measurable_massP fam.σ k)
      exact hE₀_meas.inter (measurableSet_lt h1 (measurable_const.mul h2))
    have hChildBad : (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) ChildBad ≤
        ENNReal.ofReal (((H : ℝ) + 1) * ((L : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 * μ_tot * r ^ ε) := by
      have hki_le : ∀ k ∈ Finset.Icc (5 * n) (H * n), ∀ i ∈ Finset.Icc k N_rec,
          (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (ChildBad_ki k i) ≤
            ENNReal.ofReal (r ^ ε) * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ := by
        intro k _ i hi
        have hki : k ≤ i := (Finset.mem_Icc.mp hi).1
        have h1m : Measurable fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
            outputPush fam.σ p.1 (outputCube i (outputCell i (PA p.1 p.2))) := by
          have hEq : (fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
              outputPush fam.σ p.1 (outputCube i (outputCell i (PA p.1 p.2)))) =
              fun p ↦ ENNReal.ofReal (massP fam.σ i p.1 p.2) := by
            ext p; unfold massP
            have hPA_m : Measurable (PA p.1) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
            have hfin : outputPush fam.σ p.1 (outputCube i (outputCell i (PA p.1 p.2))) ≠ ⊤ := by
              unfold outputPush; refine (measure_mono (subset_univ _)).trans_lt ?_ |>.ne
              rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
              exact (fam.hmass p.1).trans_lt ENNReal.ofReal_lt_top
            exact (ENNReal.ofReal_toReal hfin).symm
          rw [hEq]; exact ENNReal.measurable_ofReal.comp (measurable_massP fam.σ i)
        have h2m : Measurable fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
            outputPush fam.σ p.1 (outputCube k (outputCell k (PA p.1 p.2))) := by
          have hEq : (fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
              outputPush fam.σ p.1 (outputCube k (outputCell k (PA p.1 p.2)))) =
              fun p ↦ ENNReal.ofReal (massP fam.σ k p.1 p.2) := by
            ext p; unfold massP
            have hPA_m : Measurable (PA p.1) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
            have hfin : outputPush fam.σ p.1 (outputCube k (outputCell k (PA p.1 p.2))) ≠ ⊤ := by
              unfold outputPush; refine (measure_mono (subset_univ _)).trans_lt ?_ |>.ne
              rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
              exact (fam.hmass p.1).trans_lt ENNReal.ofReal_lt_top
            exact (ENNReal.ofReal_toReal hfin).symm
          rw [hEq]; exact ENNReal.measurable_ofReal.comp (measurable_massP fam.σ k)
        have hki_m : MeasurableSet (ChildBad_ki k i) :=
          hE₀_meas.inter (measurableSet_lt h1m (measurable_const.mul h2m))
        rw [jointLaw, Measure.compProd_apply hki_m, Measure.compProd_apply MeasurableSet.univ,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun A ↦ ?_
        have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
        haveI : IsFiniteMeasure (outputPush fam.σ A) := ⟨by
          unfold outputPush; rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
          exact (fam.hmass A).trans_lt ENNReal.ofReal_lt_top⟩
        let BadY : Set (E 2) := {y : E 2 | outputPush fam.σ A (outputCube i (outputCell i y)) <
          ENNReal.ofReal (r ^ ε * ((2 : ℝ) ^ (i - k))⁻¹ ^ 2) *
            outputPush fam.σ A (outputCube k (outputCell k y))}
        have hBadY_m : MeasurableSet BadY := by
          have hfm : ∀ j : ℕ, Measurable fun y : E 2 ↦ outputPush fam.σ A (outputCube j (outputCell j y)) := fun j ↦
            (Measurable.of_discrete (f := fun q ↦ outputPush fam.σ A (outputCube j q))).comp
              (measurable_outputCell_match j)
          exact measurableSet_lt (hfm i) (measurable_const.mul (hfm k))
        have hsub : Prod.mk A ⁻¹' ChildBad_ki k i ⊆ PA A ⁻¹' BadY := fun x hx ↦ hx.2
        calc fam.σ A (Prod.mk A ⁻¹' ChildBad_ki k i)
            ≤ fam.σ A (PA A ⁻¹' BadY) := measure_mono hsub
          _ = outputPush fam.σ A BadY := (Measure.map_apply hPA_m hBadY_m).symm
          _ ≤ ENNReal.ofReal (r ^ ε) * outputPush fam.σ A univ :=
              child_comparison_bad_le (outputPush fam.σ A) hki hρ_pos
          _ = ENNReal.ofReal (r ^ ε) * fam.σ A (Prod.mk A ⁻¹' univ) := by
              unfold outputPush; rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]; rfl
      calc (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) ChildBad
          ≤ ∑ k ∈ Finset.Icc (5 * n) (H * n), ∑ i ∈ Finset.Icc k N_rec,
              (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (ChildBad_ki k i) :=
            (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ ↦ measure_biUnion_finset_le _ _)
        _ ≤ ∑ _k ∈ Finset.Icc (5 * n) (H * n), ∑ _i ∈ Finset.Icc 0 N_rec,
              (ENNReal.ofReal (r ^ ε) * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ) :=
            Finset.sum_le_sum fun k hk ↦ (Finset.sum_le_sum fun i hi ↦ hki_le k hk i hi).trans
              (Finset.sum_le_sum_of_subset fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hi).2⟩)
        _ = ((Finset.Icc (5 * n) (H * n)).card : ℝ≥0∞) * ((Finset.Icc 0 N_rec).card : ℝ≥0∞) *
              (ENNReal.ofReal (r ^ ε) * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        _ ≤ ENNReal.ofReal (((H : ℝ) + 1) * ((L : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 * μ_tot * r ^ ε) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_toReal (measure_ne_top (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hc1 : ((Finset.Icc (5 * n) (H * n)).card : ℝ) ≤ ((H : ℝ) + 1) * ((n : ℝ) + 2) := by
              have h1 : (Finset.Icc (5 * n) (H * n)).card ≤ H * n + 1 := by
                rw [Nat.card_Icc]; omega
              have h2 : ((Finset.Icc (5 * n) (H * n)).card : ℝ) ≤ (H : ℝ) * (n : ℝ) + 1 := by exact_mod_cast h1
              nlinarith
            have hc2 : ((Finset.Icc 0 N_rec).card : ℝ) ≤ ((L : ℝ) + 1) * ((n : ℝ) + 2) := by
              have h1 : (Finset.Icc 0 N_rec).card = L * n + 1 := by rw [Nat.card_Icc, Nat.sub_zero]
              rw [h1]; push_cast; nlinarith
            have hprod : ((Finset.Icc (5 * n) (H * n)).card : ℝ) * ((Finset.Icc 0 N_rec).card : ℝ) ≤
                ((H : ℝ) + 1) * ((L : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 := by
              calc _ ≤ (((H : ℝ) + 1) * ((n : ℝ) + 2)) * (((L : ℝ) + 1) * ((n : ℝ) + 2)) :=
                    mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
                _ = _ := by ring
            calc ((Finset.Icc (5 * n) (H * n)).card : ℝ) * ((Finset.Icc 0 N_rec).card : ℝ) * (r ^ ε * μ_tot)
                ≤ (((H : ℝ) + 1) * ((L : ℝ) + 1) * ((n : ℝ) + 2) ^ 2) * (r ^ ε * μ_tot) :=
                  mul_le_mul_of_nonneg_right hprod (by positivity)
              _ = _ := by ring
    -- (d) Monotone record decomposition on `GoodN` over `0 ≤ i ≤ N_rec`:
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
        have hall := Finset.eq_univ_of_card (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)) (by rw [Fintype.card_fin]; exact hEqB)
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
    let Erec : Rec → Set (Mat (k' + 1) 2 × Z (k' + 1) 2) := fun rec ↦
      {p ∈ GoodN | (∀ i : Fin (N_rec + 1), binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i) ∧
        (∀ i : Fin (N_rec + 1), binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i)}
    have hErec_meas : ∀ rec : Rec, MeasurableSet (Erec rec) := by
      intro rec
      have hGoodN_meas : MeasurableSet GoodN :=
        (hE₀_meas.inter ((measurableSet_le measurable_const ((measurable_massQ fam.σ N_rec).comp measurable_snd)).inter
          (measurableSet_le measurable_const (measurable_massP fam.σ N_rec)))).diff hChildBad_meas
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
      have hQ_m : MeasurableSet {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | ∀ i : Fin (N_rec + 1), binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i} := by
        rw [show {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | ∀ i : Fin (N_rec + 1), binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i} =
            ⋂ i : Fin (N_rec + 1), {p | binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i} by ext p; simp]
        exact MeasurableSet.iInter fun i ↦ (hbin_m.comp ((measurable_massQ fam.σ i.1).comp measurable_snd)) (measurableSet_singleton _)
      have hP_m : MeasurableSet {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | ∀ i : Fin (N_rec + 1), binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i} := by
        rw [show {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | ∀ i : Fin (N_rec + 1), binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i} =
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
        (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad n ∩ Erec rec) ≤
          ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) +
          ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) *
            (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Erec rec) := by
      intro rec
      by_cases hemp : (Erec rec).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hemp
        let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict (Erec rec)).map Prod.snd
        have hμ'_univ : μ' univ = (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Erec rec) := by
          dsimp [μ']; rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
            Measure.restrict_apply MeasurableSet.univ, univ_inter]
        let Q_top : ℕ → ℝ := fun i ↦ if h : i ≤ N_rec then M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le h⟩).1 else 0
        let P_top : ℕ → ℝ := fun i ↦ if h : i ≤ N_rec then min fam.Cmass (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le h⟩).1) else 0
        have hQP_nn : ∀ i ≤ N_rec, 0 ≤ Q_top i ∧ 0 ≤ P_top i ∧ P_top i ≤ fam.Cmass := fun i hi ↦ by
          dsimp [Q_top, P_top]; rw [dif_pos hi, dif_pos hi]
          exact ⟨by positivity, le_min fam.hCmass.le (by positivity), min_le_left _ _⟩
        have hQ_bd : ∀ i ≤ N_rec, ∀ q, μ' (cube i q) ≤ ENNReal.ofReal (Q_top i) := by
          intro i hi q
          by_cases hhit : ∃ p ∈ Erec rec, p.2 ∈ cube i q
          · obtain ⟨p, hp, hpx⟩ := hhit
            have hq_eq : q = cell i p.2 := hpx.symm
            have hbd : massQ fam.σ i p.2 ≤ M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1 := by
              have hlo : thresh ≤ massQ fam.σ i p.2 := hp.1.1.2.1.trans (massQ_anti fam hi p.2)
              have h := (hbin_bounds _ hlo (hQ_le_M0 i p.2)).2
              rwa [hp.2.1 ⟨i, Nat.lt_succ_of_le hi⟩] at h
            have hle_avg : μ' (cube i q) ≤ spatialAvg fam.σ (cube i q) := by
              dsimp [μ']; rw [Measure.map_apply measurable_snd (measurableSet_cube_match i q),
                Measure.restrict_apply ((measurableSet_cube_match i q).preimage measurable_snd)]
              calc (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Prod.snd ⁻¹' cube i q ∩ Erec rec)
                  ≤ (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (univ ×ˢ cube i q) := measure_mono fun z hz ↦ ⟨mem_univ _, hz.1⟩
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
        have hP_bd : ∀ A ∈ box (k' + 1) 2 fam.b, ∀ i ≤ N_rec, ∀ r_out,
            ((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A) (outputCube i r_out) ≤
              ENNReal.ofReal (P_top i) := by
          intro A _ i hi r_out
          have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_apply hPA_m (measurableSet_outputCube_match i r_out),
            Measure.restrict_apply (hPA_m (measurableSet_outputCube_match i r_out))]
          by_cases hhit : ∃ x ∈ Prod.mk A ⁻¹' Erec rec, PA A x ∈ outputCube i r_out
          · obtain ⟨x, hx, hxo⟩ := hhit
            have hr_eq : r_out = outputCell i (PA A x) := hxo.symm
            have hbd : massP fam.σ i A x ≤ min fam.Cmass (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) := by
              refine le_min (massP_le_Cmass fam i A x) ?_
              have hlo : thresh ≤ massP fam.σ i A x := hx.1.1.2.2.trans (massP_anti fam hi A x)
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
          refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
          by_cases hiJ : J_start ≤ i
          · have hq_lo := (hbin_bounds _ (hp₀.1.1.2.1.trans (massQ_anti fam hi p₀.2)) (hQ_le_M0 i p₀.2)).1
            have hp_lo := (hbin_bounds _ (hp₀.1.1.2.2.trans (massP_anti fam hi p₀.1 p₀.2)) (hP_le_M0 i p₀.1 p₀.2)).1
            rw [hp₀.2.1 ⟨i, Nat.lt_succ_of_le hi⟩] at hq_lo
            rw [hp₀.2.2 ⟨i, Nat.lt_succ_of_le hi⟩] at hp_lo
            have hmul_lo : (ρ * (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) *
                (ρ * (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp :=
              (mul_le_mul hq_lo.le hp_lo.le (by positivity) ENNReal.toReal_nonneg).trans (hp₀.1.1.1.2.2.1 i hiJ)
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
        have hQP_cross : ∀ i ≤ N_rec, ∀ k, 5 * n ≤ k → k ≤ H * n →
            Q_top i * P_top k ≤
              C_rec * r ^ (-3 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * max 1 (((2 : ℝ)⁻¹ ^ k / ((2 : ℝ)⁻¹ ^ i)) ^ 2) := by
          intro i hi k hk5 hkH
          have hkN : k ≤ N_rec := hkH.trans (Nat.mul_le_mul_right n hHL)
          by_cases hik : i ≤ k
          · have hPk_le : P_top k ≤ P_top i := by
              dsimp [P_top]; rw [dif_pos hkN, dif_pos hi]
              refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ hM₀_pos.le)
              exact pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (rec.2.2 (show (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (N_rec + 1)) ≤ ⟨k, Nat.lt_succ_of_le hkN⟩ from hik))
            have hr_ge : r ^ (-2 * ε) ≤ r ^ (-3 * ε) :=
              Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le (by linarith)
            calc Q_top i * P_top k ≤ Q_top i * P_top i := mul_le_mul_of_nonneg_left hPk_le (hQP_nn i hi).1
              _ ≤ C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp := hQP_prod i hi
              _ ≤ C_rec * r ^ (-3 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * 1 := by rw [mul_one]; gcongr
              _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
          · push Not at hik
            have hki : k ≤ i := hik.le
            dsimp [Q_top, P_top]; rw [dif_pos hi, dif_pos hkN]
            refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
            by_cases hiJ : J_start ≤ i
            · have hnotCB : p₀ ∉ ChildBad_ki k i := fun hmem ↦
                hp₀.1.2 (mem_biUnion (Finset.mem_Icc.mpr ⟨hk5, hkH⟩) (mem_biUnion (Finset.mem_Icc.mpr ⟨hki, hi⟩) hmem))
              have hge_en : ENNReal.ofReal (r ^ ε * ((2 : ℝ) ^ (i - k))⁻¹ ^ 2) *
                  outputPush fam.σ p₀.1 (outputCube k (outputCell k (PA p₀.1 p₀.2))) ≤
                  outputPush fam.σ p₀.1 (outputCube i (outputCell i (PA p₀.1 p₀.2))) := by
                by_contra hlt; push Not at hlt; exact hnotCB ⟨hp₀.1.1.1, hlt⟩
              have hfin_i : outputPush fam.σ p₀.1 (outputCube i (outputCell i (PA p₀.1 p₀.2))) ≠ ⊤ := by
                unfold outputPush
                have hPA_m : Measurable (PA p₀.1) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
                refine (measure_mono (subset_univ _)).trans_lt ?_ |>.ne
                rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
                exact (fam.hmass p₀.1).trans_lt ENNReal.ofReal_lt_top
              have hge_r : r ^ ε * ((2 : ℝ) ^ (i - k))⁻¹ ^ 2 * massP fam.σ k p₀.1 p₀.2 ≤ massP fam.σ i p₀.1 p₀.2 := by
                have h1 := ENNReal.toReal_mono hfin_i hge_en
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1; exact h1
              have hq_lo := (hbin_bounds _ (hp₀.1.1.2.1.trans (massQ_anti fam hi p₀.2)) (hQ_le_M0 i p₀.2)).1
              have hp_lo := (hbin_bounds _ (hp₀.1.1.2.2.trans (massP_anti fam hkN p₀.1 p₀.2)) (hP_le_M0 k p₀.1 p₀.2)).1
              rw [hp₀.2.1 ⟨i, Nat.lt_succ_of_le hi⟩] at hq_lo
              rw [hp₀.2.2 ⟨k, Nat.lt_succ_of_le hkN⟩] at hp_lo
              have hratio : ((2 : ℝ) ^ (i - k)) ^ 2 = ((2 : ℝ)⁻¹ ^ k / ((2 : ℝ)⁻¹ ^ i)) ^ 2 := by
                congr 1
                have hik : (2 : ℝ) ^ i = (2 : ℝ) ^ k * (2 : ℝ) ^ (i - k) := by
                  rw [← pow_add, Nat.add_sub_of_le hki]
                rw [inv_pow, inv_pow, div_eq_mul_inv, inv_inv, hik,
                  ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
              have hprod_p₀ := hp₀.1.1.1.2.2.1 i hiJ
              have hρ3 : ρ * ρ * r ^ ε * r ^ (-3 * ε) = 1 := by
                dsimp [ρ]; rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
                have : ε + ε + ε + -3 * ε = 0 := by ring
                rw [this, Real.rpow_zero]
              have hcomb : (ρ * (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) *
                  (r ^ ε * ((2 : ℝ) ^ (i - k))⁻¹ ^ 2 * (ρ * (M₀ * ρ ^ (rec.2.1 ⟨k, Nat.lt_succ_of_le hkN⟩).1))) ≤
                  ((2 : ℝ)⁻¹ ^ i) ^ j_exp := by
                have hpk : r ^ ε * ((2 : ℝ) ^ (i - k))⁻¹ ^ 2 * (ρ * (M₀ * ρ ^ (rec.2.1 ⟨k, Nat.lt_succ_of_le hkN⟩).1)) ≤
                    massP fam.σ i p₀.1 p₀.2 :=
                  (mul_le_mul_of_nonneg_left hp_lo.le (by positivity)).trans hge_r
                exact (mul_le_mul hq_lo.le hpk (by positivity) ENNReal.toReal_nonneg).trans hprod_p₀
              have h1 : (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) *
                  (M₀ * ρ ^ (rec.2.1 ⟨k, Nat.lt_succ_of_le hkN⟩).1) ≤
                  r ^ (-3 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * ((2 : ℝ) ^ (i - k)) ^ 2 := by
                have h2c : ((2 : ℝ) ^ (i - k))⁻¹ ^ 2 * ((2 : ℝ) ^ (i - k)) ^ 2 = 1 := by
                  rw [inv_pow, inv_mul_cancel₀ (by positivity)]
                calc _ = (ρ * ρ * r ^ ε * r ^ (-3 * ε)) * (((2 : ℝ) ^ (i - k))⁻¹ ^ 2 * ((2 : ℝ) ^ (i - k)) ^ 2) *
                        ((M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) * (M₀ * ρ ^ (rec.2.1 ⟨k, Nat.lt_succ_of_le hkN⟩).1)) := by
                      rw [hρ3, h2c, one_mul, one_mul]
                  _ = r ^ (-3 * ε) * ((ρ * (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) *
                        (r ^ ε * ((2 : ℝ) ^ (i - k))⁻¹ ^ 2 * (ρ * (M₀ * ρ ^ (rec.2.1 ⟨k, Nat.lt_succ_of_le hkN⟩).1)))) *
                        ((2 : ℝ) ^ (i - k)) ^ 2 := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by positivity)) (by positivity)
              rw [hratio] at h1
              calc _ ≤ 1 * (r ^ (-3 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * ((2 : ℝ)⁻¹ ^ k / ((2 : ℝ)⁻¹ ^ i)) ^ 2) := by linarith
                _ ≤ C_rec * (r ^ (-3 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * ((2 : ℝ)⁻¹ ^ k / ((2 : ℝ)⁻¹ ^ i)) ^ 2) :=
                    mul_le_mul_of_nonneg_right hCrec1 (by positivity)
                _ ≤ C_rec * r ^ (-3 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * max 1 (((2 : ℝ)⁻¹ ^ k / ((2 : ℝ)⁻¹ ^ i)) ^ 2) := by
                    rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
            · push Not at hiJ
              have hle1 : ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1 ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
              have hle2 : ρ ^ (rec.2.1 ⟨k, Nat.lt_succ_of_le hkN⟩).1 ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
              have hr_ge1 : 1 ≤ r ^ (-3 * ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos hr_lt1.le (by linarith)
              have hi_ge : ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp :=
                Real.rpow_le_rpow (by positivity) (pow_le_pow_of_le_one (by positivity) (by norm_num) hiJ.le) (by linarith)
              have hcancel : ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp = 1 := by
                rw [← Real.mul_rpow (by positivity) (by positivity), inv_pow, mul_inv_cancel₀ (by positivity), Real.one_rpow]
              calc (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) * (M₀ * ρ ^ (rec.2.1 ⟨k, Nat.lt_succ_of_le hkN⟩).1)
                  ≤ (M₀ * 1) * (M₀ * 1) := mul_le_mul (mul_le_mul_of_nonneg_left hle1 hM₀_pos.le)
                    (mul_le_mul_of_nonneg_left hle2 hM₀_pos.le) (by positivity) (by positivity)
                _ = (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp) * 1 * 1 := by
                    calc _ = M₀ ^ 2 * (((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp) := by rw [hcancel]; ring
                      _ = _ := by ring
                _ ≤ (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) * r ^ (-3 * ε) * 1 := by
                    gcongr
                _ ≤ C_rec * r ^ (-3 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * max 1 (((2 : ℝ)⁻¹ ^ k / ((2 : ℝ)⁻¹ ^ i)) ^ 2) := by
                    have hM_le : M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp ≤ C_rec := le_max_right _ _
                    have hmax1 : (1 : ℝ) ≤ max 1 (((2 : ℝ)⁻¹ ^ k / ((2 : ℝ)⁻¹ ^ i)) ^ 2) := le_max_left _ _
                    calc (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) * r ^ (-3 * ε) * 1
                        = (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp) * r ^ (-3 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp * 1 := by ring
                      _ ≤ _ := by gcongr
        have hQ0_Pk : ∀ k, 5 * n ≤ k → k ≤ H * n → Q_top 0 * P_top k ≤ C_rec * r ^ (-3 * ε) := by
          intro k _ hkH
          have hkN : k ≤ N_rec := hkH.trans (Nat.mul_le_mul_right n hHL)
          dsimp [Q_top, P_top]; rw [dif_pos hkN]
          have hle1 : ρ ^ (rec.1.1 ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩).1 ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
          have hle2 : ρ ^ (rec.2.1 ⟨k, Nat.lt_succ_of_le hkN⟩).1 ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
          have hr_ge1 : 1 ≤ r ^ (-3 * ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos hr_lt1.le (by linarith)
          have h2J : (1 : ℝ) ≤ ((2 : ℝ) ^ J_start) ^ j_exp := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by linarith)
          have hM_le : M₀ ^ 2 ≤ C_rec := by
            calc M₀ ^ 2 = M₀ ^ 2 * 1 := (mul_one _).symm
              _ ≤ M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp := mul_le_mul_of_nonneg_left h2J (by positivity)
              _ ≤ C_rec := le_max_right _ _
          calc (M₀ * ρ ^ (rec.1.1 ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩).1) *
                min fam.Cmass (M₀ * ρ ^ (rec.2.1 ⟨k, Nat.lt_succ_of_le hkN⟩).1)
              ≤ (M₀ * 1) * (M₀ * 1) := mul_le_mul (mul_le_mul_of_nonneg_left hle1 hM₀_pos.le)
                ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hle2 hM₀_pos.le))
                (le_min fam.hCmass.le (by positivity)) (by positivity)
            _ = M₀ ^ 2 * 1 := by ring
            _ ≤ C_rec * r ^ (-3 * ε) := mul_le_mul hM_le hr_ge1 zero_le_one (zero_le_one.trans hCrec1)
        have hpair_rec := hpair (Erec rec) (hErec_meas rec) n hn1 hCrec1 Q_top P_top hQP_nn
          ⟨hQ_bd, hP_bd, hQP_prod, hQP_cross, hQ0_Pk⟩
        -- Cell restoration (`DropQ`, `DropP`) + Markov on `KeptBad`:
        let DropQ : Set (Mat (k' + 1) 2 × Z (k' + 1) 2) :=
          {p ∈ Erec rec | μ' (cube n (cell n p.2)) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n p.2))}
        let DropP : Set (Mat (k' + 1) 2 × Z (k' + 1) 2) :=
          {p ∈ Erec rec | ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1)
              (outputCube n (outputCell n (PA p.1 p.2))) <
            ENNReal.ofReal (r ^ ε) * outputPush fam.σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))}
        let KeptBad : Set (Mat (k' + 1) 2 × Z (k' + 1) 2) := (Bad n ∩ Erec rec) \ (DropQ ∪ DropP)
        have hDropQ_le : (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) DropQ ≤ ENNReal.ofReal (r ^ ε * μ_tot) := by
          let badX : Set (Z (k' + 1) 2) :=
            {x | μ' (cube n (cell n x)) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n x))}
          have hbadX_m : MeasurableSet badX := by
            have h1 : Measurable fun x : Z (k' + 1) 2 ↦ μ' (cube n (cell n x)) :=
              (Measurable.of_discrete (f := fun q ↦ μ' (cube n q))).comp (measurable_cell_match n)
            have h2 : Measurable fun x : Z (k' + 1) 2 ↦ spatialAvg fam.σ (cube n (cell n x)) :=
              (Measurable.of_discrete (f := fun q ↦ spatialAvg fam.σ (cube n q))).comp (measurable_cell_match n)
            exact measurableSet_lt h1 (measurable_const.mul h2)
          have hsub : DropQ ⊆ Prod.snd ⁻¹' badX ∩ Erec rec := fun p hp ↦ ⟨hp.2, hp.1⟩
          calc (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) DropQ
              ≤ (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Prod.snd ⁻¹' badX ∩ Erec rec) := measure_mono hsub
            _ = μ' badX := by
                dsimp [μ']; rw [Measure.map_apply measurable_snd hbadX_m, Measure.restrict_apply (hbadX_m.preimage measurable_snd)]
            _ ≤ ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ univ :=
                cell_restoration_general μ' (spatialAvg fam.σ) (cell n) (measurableSet_cube_match n) (ENNReal.ofReal (r ^ ε))
            _ = ENNReal.ofReal (r ^ ε * μ_tot) := by
                have havg_eq : spatialAvg fam.σ univ = (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ := by
                  unfold spatialAvg jointLaw
                  rw [Measure.bind_apply MeasurableSet.univ fam.σ.measurable.aemeasurable,
                    Measure.compProd_apply MeasurableSet.univ]
                  refine lintegral_congr fun A ↦ by rfl
                rw [havg_eq, ← ENNReal.ofReal_toReal (measure_ne_top (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ),
                  ← ENNReal.ofReal_mul (by positivity)]
        have hDropP_m : MeasurableSet DropP := by
          have h1 : Measurable fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
              ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1) (outputCube n (outputCell n (PA p.1 p.2))) := by
            have hEq : (fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
                ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1) (outputCube n (outputCell n (PA p.1 p.2)))) =
                fun p ↦ ∑' r_out : Fin 2 → ℤ,
                  ({q : Mat (k' + 1) 2 × Z (k' + 1) 2 | outputCell n (PA q.1 q.2) = r_out}).indicator
                    (fun q ↦ (fam.σ q.1) (PA q.1 ⁻¹' outputCube n r_out ∩ Prod.mk q.1 ⁻¹' Erec rec)) p := by
              ext ⟨A, x⟩
              have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
              rw [tsum_eq_single (outputCell n (PA A x))]
              · rw [indicator_of_mem rfl, Measure.map_apply hPA_m (measurableSet_outputCube_match n _),
                  Measure.restrict_apply (hPA_m (measurableSet_outputCube_match n _))]
              · intro r' hr'; rw [indicator_of_notMem (by simpa using hr'.symm)]
            rw [hEq]
            have hterm_m : ∀ r_out : Fin 2 → ℤ, Measurable fun q : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
                ({p : Mat (k' + 1) 2 × Z (k' + 1) 2 | outputCell n (PA p.1 p.2) = r_out}).indicator
                  (fun p ↦ (fam.σ p.1) (PA p.1 ⁻¹' outputCube n r_out ∩ Prod.mk p.1 ⁻¹' Erec rec)) q := fun r_out ↦ by
              have hs1 : MeasurableSet {p : Mat (k' + 1) 2 × Z (k' + 1) 2 | outputCell n (PA p.1 p.2) = r_out} :=
                (measurableSet_outputCube_match n r_out).preimage measurable_PA_joint
              have hE_r : MeasurableSet ({p : Mat (k' + 1) 2 × Z (k' + 1) 2 | PA p.1 p.2 ∈ outputCube n r_out} ∩ Erec rec) :=
                ((measurableSet_outputCube_match n r_out).preimage measurable_PA_joint).inter (hErec_meas rec)
              have hmA : Measurable fun A : Mat (k' + 1) 2 ↦
                  fam.σ A (PA A ⁻¹' outputCube n r_out ∩ Prod.mk A ⁻¹' Erec rec) :=
                Kernel.measurable_kernel_prodMk_left hE_r
              exact (hmA.comp measurable_fst).indicator hs1
            have hEq_sup : (fun p ↦ ∑' r_out : Fin 2 → ℤ,
                ({q : Mat (k' + 1) 2 × Z (k' + 1) 2 | outputCell n (PA q.1 q.2) = r_out}).indicator
                  (fun q ↦ (fam.σ q.1) (PA q.1 ⁻¹' outputCube n r_out ∩ Prod.mk q.1 ⁻¹' Erec rec)) p) =
                fun p ↦ ⨆ s : Finset (Fin 2 → ℤ), ∑ r_out ∈ s,
                  ({q : Mat (k' + 1) 2 × Z (k' + 1) 2 | outputCell n (PA q.1 q.2) = r_out}).indicator
                    (fun q ↦ (fam.σ q.1) (PA q.1 ⁻¹' outputCube n r_out ∩ Prod.mk q.1 ⁻¹' Erec rec)) p := by
              ext p; exact ENNReal.tsum_eq_iSup_sum
            rw [hEq_sup]
            exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun r_out _ ↦ hterm_m r_out
          have h2 : Measurable fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
              outputPush fam.σ p.1 (outputCube n (outputCell n (PA p.1 p.2))) := by
            have hEq : (fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦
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
        have hDropP_le : (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) DropP ≤ ENNReal.ofReal (r ^ ε * μ_tot) := by
          rw [jointLaw, Measure.compProd_apply hDropP_m]
          have hslice : ∀ A : Mat (k' + 1) 2,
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
            _ = ENNReal.ofReal (r ^ ε) * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, jointLaw, Measure.compProd_apply MeasurableSet.univ]
                rfl
            _ = ENNReal.ofReal (r ^ ε * μ_tot) := by
                rw [← ENNReal.ofReal_toReal (measure_ne_top (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ),
                  ← ENNReal.ofReal_mul (by positivity)]
        have hDropQ_m : MeasurableSet DropQ := by
          have h1 : Measurable fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦ μ' (cube n (cell n p.2)) :=
            (Measurable.of_discrete (f := fun q ↦ μ' (cube n q))).comp ((measurable_cell_match n).comp measurable_snd)
          have h2 : Measurable fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦ spatialAvg fam.σ (cube n (cell n p.2)) :=
            (Measurable.of_discrete (f := fun q ↦ spatialAvg fam.σ (cube n q))).comp ((measurable_cell_match n).comp measurable_snd)
          exact (hErec_meas rec).inter (measurableSet_lt h1 (measurable_const.mul h2))
        have hKept_meas : MeasurableSet KeptBad :=
          ((hBad_meas n).inter (hErec_meas rec)).diff (hDropQ_m.union hDropP_m)
        set thr : ℝ := r ^ (j_exp / 2 - 3 * ε)
        have hthr_pos : 0 < thr := by positivity
        have hmarkov : ENNReal.ofReal thr * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) KeptBad ≤
            ∫⁻ A in box (k' + 1) 2 fam.b,
              ∫⁻ x, μ' (cube n (cell n x)) *
                  (((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A)) (outputCube n (outputCell n (PA A x))) /
                  fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)) ∂volume := by
          rw [jointLaw, Measure.compProd_apply hKept_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hrestrict_box : ∫⁻ A, ENNReal.ofReal thr * fam.σ A (Prod.mk A ⁻¹' KeptBad) ∂volume =
              ∫⁻ A in box (k' + 1) 2 fam.b, ENNReal.ofReal thr * fam.σ A (Prod.mk A ⁻¹' KeptBad) ∂volume := by
            rw [← lintegral_indicator hbox_meas]; congr 1; ext A
            by_cases hA : A ∈ box (k' + 1) 2 fam.b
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
            fun h ↦ hx.2 (Or.inl ⟨hx.1.2, h⟩)
          have hnotP : ¬ (((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A)
                (outputCube n (outputCell n (PA A x))) <
              ENNReal.ofReal (r ^ ε) * outputPush fam.σ A (outputCube n (outputCell n (PA A x)))) :=
            fun h ↦ hx.2 (Or.inr ⟨hx.1.2, h⟩)
          push Not at hnotQ hnotP
          have hbad_gt : r ^ (j_exp / 2 - 5 * ε) < massQ fam.σ n x * massP fam.σ n A x / massF fam.σ n A x := hx.1.1.2
          have hf_pos : 0 < massF fam.σ n A x := hx.1.1.1.2.2.2 n
          have hf_fin : fam.σ A (cube n (cell n x)) ≠ ⊤ :=
            ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top |>.ne
          have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          have hp_fin : outputPush fam.σ A (outputCube n (outputCell n (PA A x))) ≠ ⊤ := by
            unfold outputPush; refine (measure_mono (subset_univ _)).trans_lt ?_ |>.ne
            rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
            exact (fam.hmass A).trans_lt ENNReal.ofReal_lt_top
          have hq_fin : spatialAvg fam.σ (cube n (cell n x)) ≠ ⊤ := measure_ne_top (spatialAvg fam.σ) _
          have hthr_eq : thr = (r ^ ε * r ^ ε) * r ^ (j_exp / 2 - 5 * ε) := by
            dsimp [thr]; rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
          have hnum_le : ENNReal.ofReal (r ^ ε * r ^ ε) *
              (spatialAvg fam.σ (cube n (cell n x)) * outputPush fam.σ A (outputCube n (outputCell n (PA A x)))) ≤
              μ' (cube n (cell n x)) * (((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A))
                (outputCube n (outputCell n (PA A x))) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            calc ENNReal.ofReal (r ^ ε) * ENNReal.ofReal (r ^ ε) *
                    (spatialAvg fam.σ (cube n (cell n x)) * outputPush fam.σ A (outputCube n (outputCell n (PA A x))))
                = (ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n x))) *
                    (ENNReal.ofReal (r ^ ε) * outputPush fam.σ A (outputCube n (outputCell n (PA A x)))) := by ring
              _ ≤ _ := mul_le_mul' hnotQ hnotP
          have hquot : ENNReal.ofReal (r ^ (j_exp / 2 - 5 * ε)) ≤
              spatialAvg fam.σ (cube n (cell n x)) * outputPush fam.σ A (outputCube n (outputCell n (PA A x))) /
                fam.σ A (cube n (cell n x)) := by
            have hf_pos' : 0 < (fam.σ A (cube n (cell n x))).toReal := hf_pos
            rw [← ENNReal.ofReal_toReal hq_fin, ← ENNReal.ofReal_toReal hp_fin, ← ENNReal.ofReal_toReal hf_fin,
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_div_of_pos hf_pos']
            exact ENNReal.ofReal_le_ofReal hbad_gt.le
          calc ENNReal.ofReal thr
              = ENNReal.ofReal (r ^ ε * r ^ ε) * ENNReal.ofReal (r ^ (j_exp / 2 - 5 * ε)) := by
                rw [hthr_eq, ENNReal.ofReal_mul (by positivity)]
            _ ≤ ENNReal.ofReal (r ^ ε * r ^ ε) *
                  (spatialAvg fam.σ (cube n (cell n x)) * outputPush fam.σ A (outputCube n (outputCell n (PA A x))) /
                    fam.σ A (cube n (cell n x))) := mul_le_mul_right hquot _
            _ = (ENNReal.ofReal (r ^ ε * r ^ ε) *
                  (spatialAvg fam.σ (cube n (cell n x)) * outputPush fam.σ A (outputCube n (outputCell n (PA A x))))) /
                  fam.σ A (cube n (cell n x)) := by rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
            _ ≤ _ := ENNReal.div_le_div_right hnum_le _
        have hKept_le : (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) KeptBad ≤
            ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Erec rec) +
            ENNReal.ofReal (C_up2 * r ^ ε) := by
          have hinv : ENNReal.ofReal thr⁻¹ * ENNReal.ofReal thr = 1 := by
            rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hthr_pos.ne', ENNReal.ofReal_one]
          calc (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) KeptBad
              = ENNReal.ofReal thr⁻¹ * (ENNReal.ofReal thr * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) KeptBad) := by
                rw [← mul_assoc, hinv, one_mul]
            _ ≤ ENNReal.ofReal thr⁻¹ * ENNReal.ofReal (C_up1 * Real.sqrt C_rec * (μ' univ).toReal * r ^ (j_exp / 2 - 3 * ε / 2) +
                  C_up2 * r ^ (5 : ℝ)) := mul_le_mul_right (hmarkov.trans hpair_rec) _
            _ = ENNReal.ofReal (thr⁻¹ * (C_up1 * Real.sqrt C_rec * (μ' univ).toReal * r ^ (j_exp / 2 - 3 * ε / 2))) +
                ENNReal.ofReal (thr⁻¹ * (C_up2 * r ^ (5 : ℝ))) := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_add,
                  ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            _ ≤ ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Erec rec) +
                ENNReal.ofReal (C_up2 * r ^ ε) := by
                refine add_le_add ?_ ?_
                · have hE_eq : (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Erec rec) = ENNReal.ofReal (μ' univ).toReal := by
                    rw [← hμ'_univ, ENNReal.ofReal_toReal (measure_ne_top μ' univ)]
                  rw [hE_eq, ← ENNReal.ofReal_mul (by positivity)]
                  apply ENNReal.ofReal_le_ofReal
                  have hr1 : thr⁻¹ * r ^ (j_exp / 2 - 3 * ε / 2) ≤ r ^ ε := by
                    dsimp [thr]; rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]
                    exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le (by linarith)
                  calc thr⁻¹ * (C_up1 * Real.sqrt C_rec * (μ' univ).toReal * r ^ (j_exp / 2 - 3 * ε / 2))
                      = C_up1 * Real.sqrt C_rec * (thr⁻¹ * r ^ (j_exp / 2 - 3 * ε / 2)) * (μ' univ).toReal := by ring
                    _ ≤ C_up1 * Real.sqrt C_rec * r ^ ε * (μ' univ).toReal := by gcongr
                · apply ENNReal.ofReal_le_ofReal
                  have hr2 : thr⁻¹ * r ^ (5 : ℝ) ≤ r ^ ε := by
                    dsimp [thr]; rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]
                    exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le (by linarith)
                  calc thr⁻¹ * (C_up2 * r ^ (5 : ℝ)) = C_up2 * (thr⁻¹ * r ^ (5 : ℝ)) := by ring
                    _ ≤ C_up2 * r ^ ε := mul_le_mul_of_nonneg_left hr2 hCup2.le
        have hsub_u : Bad n ∩ Erec rec ⊆ KeptBad ∪ DropQ ∪ DropP := by
          intro p hp; by_cases hQ : p ∈ DropQ
          · exact Or.inl (Or.inr hQ)
          · by_cases hP : p ∈ DropP
            · exact Or.inr hP
            · exact Or.inl (Or.inl ⟨hp, fun h ↦ h.elim hQ hP⟩)
        calc (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad n ∩ Erec rec)
            ≤ (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) KeptBad +
              (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) DropQ +
              (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) DropP :=
              (measure_mono hsub_u).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
          _ ≤ (ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Erec rec) +
                ENNReal.ofReal (C_up2 * r ^ ε)) +
              ENNReal.ofReal (r ^ ε * μ_tot) + ENNReal.ofReal (r ^ ε * μ_tot) :=
              add_le_add (add_le_add hKept_le hDropQ_le) hDropP_le
          _ = ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) +
              ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Erec rec) := by
              have hrearr : ∀ a b c d : ℝ≥0∞, (a + b) + c + d = (b + (c + d)) + a := fun a b c d ↦ by ac_rfl
              rw [hrearr, ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring_nf
      · rw [Set.not_nonempty_iff_eq_empty.mp hemp, inter_empty, measure_empty]; exact zero_le
    -- Sum over all records `Rec` and combine with `TinyQ`, `TinyP`, `ChildBad`:
    have hGood_bad : (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad n ∩ GoodN) ≤
        ENNReal.ofReal ((((L : ℝ) + 2) ^ (2 * B) * (2 * μ_tot + C_up2) + C_up1 * Real.sqrt C_rec * μ_tot) *
          ((n : ℝ) + 2) ^ (2 * B) * r ^ ε) := by
      have hsub : Bad n ∩ GoodN ⊆ ⋃ rec ∈ (Finset.univ : Finset Rec), (Bad n ∩ Erec rec) := by
        intro p ⟨hpb, hpg⟩; obtain ⟨rec, hrec⟩ := mem_iUnion.mp (hGoodN_cov hpg)
        exact mem_biUnion (Finset.mem_univ rec) ⟨hpb, hrec⟩
      have hcard_rec : (Fintype.card Rec : ℝ) ≤ ((L : ℝ) + 2) ^ (2 * B) * ((n : ℝ) + 2) ^ (2 * B) := by
        dsimp [Rec]; rw [Fintype.card_prod, Nat.cast_mul]
        have h1 : (Fintype.card {f : Fin (N_rec + 1) → Fin (B + 1) // Monotone f} : ℝ) ≤
            (((L : ℝ) + 2) * ((n : ℝ) + 2)) ^ B := by
          have := card_monotone_fin_le (N_rec + 1) B
          have hle : (N_rec + 1 + 1 : ℝ) ≤ ((L : ℝ) + 2) * ((n : ℝ) + 2) := by
            dsimp [N_rec]; push_cast; nlinarith
          calc (Fintype.card {f : Fin (N_rec + 1) → Fin (B + 1) // Monotone f} : ℝ)
              ≤ ((N_rec + 1 + 1 : ℕ) : ℝ) ^ B := by exact_mod_cast this
            _ ≤ (((L : ℝ) + 2) * ((n : ℝ) + 2)) ^ B := by push_cast; exact pow_le_pow_left₀ (by positivity) hle B
        calc _ ≤ (((L : ℝ) + 2) * ((n : ℝ) + 2)) ^ B * (((L : ℝ) + 2) * ((n : ℝ) + 2)) ^ B :=
              mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
          _ = ((L : ℝ) + 2) ^ (2 * B) * ((n : ℝ) + 2) ^ (2 * B) := by rw [← pow_add, ← two_mul, mul_pow]
      have hsum_disj : ∑ rec : Rec, (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Erec rec) ≤
          (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ := by
        rw [← measure_biUnion_finset (fun r1 _ r2 _ hne ↦ hRec_disj hne) (fun r _ ↦ hErec_meas r)]
        exact measure_mono (subset_univ _)
      calc (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad n ∩ GoodN)
          ≤ ∑ rec : Rec, (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad n ∩ Erec rec) :=
            (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ rec : Rec, (ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) +
              ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Erec rec)) :=
            Finset.sum_le_sum fun rec _ ↦ hrec_bound rec
        _ = (Fintype.card Rec : ℝ≥0∞) * ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) +
            ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) *
              ∑ rec : Rec, (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Erec rec) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (((L : ℝ) + 2) ^ (2 * B) * ((n : ℝ) + 2) ^ (2 * B)) *
              ENNReal.ofReal ((2 * μ_tot + C_up2) * r ^ ε) +
            ENNReal.ofReal (C_up1 * Real.sqrt C_rec * r ^ ε) * (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ := by
            refine add_le_add ?_ (mul_le_mul_right hsum_disj _)
            rw [← ENNReal.ofReal_natCast]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard_rec) _
        _ ≤ ENNReal.ofReal ((((L : ℝ) + 2) ^ (2 * B) * (2 * μ_tot + C_up2) + C_up1 * Real.sqrt C_rec * μ_tot) *
              ((n : ℝ) + 2) ^ (2 * B) * r ^ ε) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) univ),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hpow1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (2 * B) := one_le_pow₀ (by linarith)
            have hterm2 : C_up1 * Real.sqrt C_rec * r ^ ε * μ_tot ≤
                C_up1 * Real.sqrt C_rec * μ_tot * ((n : ℝ) + 2) ^ (2 * B) * r ^ ε := by
              calc C_up1 * Real.sqrt C_rec * r ^ ε * μ_tot
                  = (C_up1 * Real.sqrt C_rec * μ_tot * r ^ ε) * 1 := by ring
                _ ≤ (C_up1 * Real.sqrt C_rec * μ_tot * r ^ ε) * ((n : ℝ) + 2) ^ (2 * B) :=
                    mul_le_mul_of_nonneg_left hpow1 (by positivity)
                _ = _ := by ring
            linarith
    have hBad_sub : Bad n ⊆ (Bad n ∩ GoodN) ∪ TinyQ ∪ TinyP ∪ ChildBad := by
      intro p hp
      by_cases hQ : massQ fam.σ N_rec p.2 < thresh
      · exact Or.inl (Or.inl (Or.inr ⟨hp.1, hQ⟩))
      · by_cases hP : massP fam.σ N_rec p.1 p.2 < thresh
        · exact Or.inl (Or.inr ⟨hp.1, hP⟩)
        · by_cases hC : p ∈ ChildBad
          · exact Or.inr hC
          · push Not at hQ hP; exact Or.inl (Or.inl (Or.inl ⟨hp, ⟨⟨hp.1, hQ, hP⟩, hC⟩⟩))
    calc (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad n)
        ≤ (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad n ∩ GoodN) +
          (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) TinyQ +
          (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) TinyP +
          (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) ChildBad :=
          (measure_mono hBad_sub).trans ((measure_union_le _ _).trans
            (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
      _ ≤ ENNReal.ofReal ((((L : ℝ) + 2) ^ (2 * B) * (2 * μ_tot + C_up2) + C_up1 * Real.sqrt C_rec * μ_tot) *
            ((n : ℝ) + 2) ^ (2 * B) * r ^ ε) +
          ENNReal.ofReal (C_tiny_Q * r ^ 2) + ENNReal.ofReal (C_tiny_P * r ^ 2) +
          ENNReal.ofReal (((H : ℝ) + 1) * ((L : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 * μ_tot * r ^ ε) :=
          add_le_add (add_le_add (add_le_add hGood_bad hTinyQ) hTinyP) hChildBad
      _ ≤ ENNReal.ofReal (C_main * ((n : ℝ) + 2) ^ (2 * B + 2) * r ^ ε) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hr2 : r ^ 2 ≤ r ^ ε := by
            rw [← Real.rpow_two r]; exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le (by linarith)
          have h1 : ((n : ℝ) + 2) ^ (2 * B) ≤ ((n : ℝ) + 2) ^ (2 * B + 2) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have h2 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + 2) ^ (2 * B + 2) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have h3 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (2 * B + 2) := one_le_pow₀ (by linarith)
          have ht1 : (((L : ℝ) + 2) ^ (2 * B) * (2 * μ_tot + C_up2) + C_up1 * Real.sqrt C_rec * μ_tot) *
              ((n : ℝ) + 2) ^ (2 * B) * r ^ ε ≤
              (((L : ℝ) + 2) ^ (2 * B) * (2 * μ_tot + C_up2) + C_up1 * Real.sqrt C_rec * μ_tot) *
              ((n : ℝ) + 2) ^ (2 * B + 2) * r ^ ε := by gcongr
          have ht2 : C_tiny_Q * r ^ 2 ≤ C_tiny_Q * ((n : ℝ) + 2) ^ (2 * B + 2) * r ^ ε := by
            calc C_tiny_Q * r ^ 2 = C_tiny_Q * 1 * r ^ 2 := by ring
              _ ≤ C_tiny_Q * ((n : ℝ) + 2) ^ (2 * B + 2) * r ^ ε := by gcongr
          have ht3 : C_tiny_P * r ^ 2 ≤ C_tiny_P * ((n : ℝ) + 2) ^ (2 * B + 2) * r ^ ε := by
            calc C_tiny_P * r ^ 2 = C_tiny_P * 1 * r ^ 2 := by ring
              _ ≤ C_tiny_P * ((n : ℝ) + 2) ^ (2 * B + 2) * r ^ ε := by gcongr
          have ht4 : ((H : ℝ) + 1) * ((L : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 * μ_tot * r ^ ε ≤
              ((H : ℝ) + 1) * ((L : ℝ) + 1) * μ_tot * ((n : ℝ) + 2) ^ (2 * B + 2) * r ^ ε := by
            calc ((H : ℝ) + 1) * ((L : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 * μ_tot * r ^ ε
                = ((H : ℝ) + 1) * ((L : ℝ) + 1) * μ_tot * ((n : ℝ) + 2) ^ 2 * r ^ ε := by ring
              _ ≤ ((H : ℝ) + 1) * ((L : ℝ) + 1) * μ_tot * ((n : ℝ) + 2) ^ (2 * B + 2) * r ^ ε := by gcongr
          dsimp [C_main]; linarith
  -- Borel–Cantelli!
  have hsum_lt_top : (∑' n : ℕ, (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad n)) < ⊤ := by
    have hsplit := tsum_eq_zero_add' (f := fun n ↦ (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad n)) CompleteLattice.summable
    rw [hsplit]
    refine ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ?_⟩
    have htsum_tail : ∑' m : ℕ, (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Bad (m + 1)) ≤
        ∑' m : ℕ, ENNReal.ofReal (C_main * (((m + 1 : ℕ) : ℝ) + 2) ^ (2 * B + 2) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ ε) :=
      tsum_le_tsum fun m ↦ hBad_n (m + 1) (Nat.succ_pos m)
    have hsummable_all : Summable fun n : ℕ ↦ C_main * ((n : ℝ) + 2) ^ (2 * B + 2) * ((2 : ℝ)⁻¹ ^ n) ^ ε :=
      ((summable_poly_two_pow_neg hε0 (2 * B + 2)).mul_left C_main).congr fun n ↦ by ring
    have hsummable : Summable fun m : ℕ ↦
        C_main * (((m + 1 : ℕ) : ℝ) + 2) ^ (2 * B + 2) * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ ε :=
      hsummable_all.comp_injective Nat.succ_injective
    refine htsum_tail.trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsummable]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hsum_lt_top.ne] with p hp hE₀
  filter_upwards [hp] with n hn
  by_contra hlt; push Not at hlt
  exact hn ⟨hE₀, hlt⟩

/-- **Proposition 2.1 (`refine:matching`, full proved version).**
Combines `prop_2_1_starting_exponent` (`J ≥ s + 2 > 5` a.e.), `slice_upgraded_R` along a countable
rational mesh (`R ≥ min (J / 2) 4` a.e.), and `upgrade_J_from_R` along `j_m → 2 * s` (`J ≥ 2 * s` a.e.). -/
theorem prop_2_1_matching_proved {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    {K : Set (Z k 2)} (fam : SingletonFamily k s K) (hGWZ : GWZShadingEstimate) :
    ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      let J : EReal := lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2)
      let R : EReal :=
        lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
          massF fam.σ j p.1 p.2)
      ((2 * s : ℝ) : EReal) ≤ J ∧ min (J / 2) (4 : EReal) ≤ R := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk' : 1 ≤ k' := by omega
  have hs0 : 0 < s := by linarith
  -- 1. Countable rational exhaustion of `slice_upgraded_R` gives `min (J / 2) 4 ≤ R` a.e.!
  have hR_ge : ∀ᵐ p ∂(@jointLaw (k' + 1) 2 fam.σ fam.hSFin),
      let J : EReal := lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2)
      let R : EReal :=
        lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
          massF fam.σ j p.1 p.2)
      min (J / 2) (4 : EReal) ≤ R := by
    have hall : ∀ᵐ p ∂(@jointLaw (k' + 1) 2 fam.σ fam.hSFin),
        ∀ (q : ℚ) (J_start m : ℕ), 5 < (q : ℝ) → (q : ℝ) < 8 →
          (p.1 ∈ box (k' + 1) 2 fam.b ∧ p.2 ∈ K ∧
            (∀ i ≥ J_start, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ (q : ℝ)) ∧
            (∀ i : ℕ, 0 < massF fam.σ i p.1 p.2)) →
          ∀ᶠ n : ℕ in atTop,
            massQ fam.σ n p.2 * massP fam.σ n p.1 p.2 / massF fam.σ n p.1 p.2 ≤
              ((2 : ℝ)⁻¹ ^ n) ^ ((q : ℝ) / 2 - 5 * (1 / (20 * ((m : ℝ) + 2)))) := by
      rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro J_start; rw [ae_all_iff]; intro m
      by_cases hq : 5 < (q : ℝ) ∧ (q : ℝ) < 8
      · have hε0 : (0 : ℝ) < 1 / (20 * ((m : ℝ) + 2)) := by positivity
        have hε_sm : (1 : ℝ) / (20 * ((m : ℝ) + 2)) < 1 / 20 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        filter_upwards [slice_upgraded_R hk' hs3 hs4 fam hGWZ hq.1 hq.2 hε0 hε_sm J_start] with p hp _ _ hE
        exact hp hE
      · exact ae_of_all _ fun _ h1 h2 ↦ False.elim (hq ⟨h1, h2⟩)
    filter_upwards [ae_good_base fam, prop_2_1_starting_exponent hk hs3 hs4 fam, hall] with p hbase hJ5 hp_all
    intro J R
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
    have h5_lt_J : ((5 : ℝ) : EReal) < J :=
      lt_of_lt_of_le (by exact_mod_cast (show (5 : ℝ) < s + 2 by linarith)) hJ5'
    -- Pick a rational `q` with `max 5 (2 * β) < q < min J 8`:
    have hex_q : ∃ q : ℚ, max 5 (2 * β) < (q : ℝ) ∧ (q : ℝ) < 8 ∧ ((q : ℝ) : EReal) < J := by
      cases hJeq : J with
      | bot =>
        rw [hJeq] at hJ5'
        exact False.elim (not_le_of_gt (EReal.bot_lt_coe (s + 2)) hJ5')
      | top =>
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 5 (2 * β) < 8 by exact max_lt (by norm_num) (by linarith))
        exact ⟨q, hq1, hq2, EReal.coe_lt_top _⟩
      | coe jv =>
        rw [hJeq] at h2β_lt_J h5_lt_J
        have hjv5 : 5 < jv := by exact_mod_cast h5_lt_J
        have hjv2β : 2 * β < jv := by exact_mod_cast h2β_lt_J
        have hlt_min : max 5 (2 * β) < min jv 8 :=
          lt_min (max_lt hjv5 hjv2β) (max_lt (by norm_num) (by linarith))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_min
        exact ⟨q, hq1, lt_of_lt_of_le hq2 (min_le_right _ _),
          by exact_mod_cast lt_of_lt_of_le hq2 (min_le_left _ _)⟩
    obtain ⟨q, hq_lo, hq_hi, hq_J⟩ := hex_q
    have hq5 : 5 < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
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
    -- Choose `m` so `β < q / 2 - 5 / (20 * (m + 2))`:
    have hgap : 0 < (q : ℝ) / 2 - β := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (4 * ((q : ℝ) / 2 - β)))
    have hε_lt : 5 * (1 / (20 * ((m : ℝ) + 2))) < (q : ℝ) / 2 - β := by
      have hpos : (0 : ℝ) < 4 * ((m : ℝ) + 2) := by positivity
      have h1 : 1 / (4 * ((m : ℝ) + 2)) < (q : ℝ) / 2 - β := by
        rw [div_lt_iff₀ hpos]
        have h2 : 1 / (4 * ((q : ℝ) / 2 - β)) < (m : ℝ) + 2 := hm.trans (by linarith)
        have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ((q : ℝ) / 2 - β))).mp h2
        linarith
      have hEq : 5 * (1 / (20 * ((m : ℝ) + 2))) = 1 / (4 * ((m : ℝ) + 2)) := by field_simp; ring
      linarith
    have hev_R := hp_all q J_start m hq5 hq_hi ⟨hbase.1, hbase.2.1, hJ_start, hbase.2.2⟩
    have hβ_le_R : ((β : ℝ) : EReal) ≤ R := by
      refine le_lowerDyadicExp_of_forall_lt fun γ hγ ↦ ?_
      filter_upwards [hev_R] with n hn
      exact hn.trans (Real.rpow_le_rpow_of_exponent_ge (by positivity)
        (pow_le_one₀ (by positivity) (by norm_num)) (by linarith))
    exact not_le_of_gt hβ_gt_R hβ_le_R
  -- 2. Iterate `jSeq 0 = s + 2`, `jSeq (m + 1) = s + jSeq m / 2 → 2 * s`!
  let jSeq : ℕ → ℝ := fun m ↦ 2 * s - (s - 2) * (1 / 2 : ℝ) ^ m
  have hjSeq_lt8 : ∀ m : ℕ, jSeq m < 8 := fun m ↦ by
    dsimp [jSeq]
    have hs2 : 0 < s - 2 := by linarith
    have h1 : (0 : ℝ) < (s - 2) * (1 / 2 : ℝ) ^ m := by positivity
    linarith
  have hjSeq_ae : ∀ m : ℕ, ∀ᵐ p ∂(@jointLaw (k' + 1) 2 fam.σ fam.hSFin),
      ((jSeq m : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) := by
    intro m
    induction m with
    | zero =>
      have h0 : jSeq 0 = s + 2 := by dsimp [jSeq]; ring
      rw [h0]; exact prop_2_1_starting_exponent hk hs3 hs4 fam
    | succ m ih =>
      have hR_m : ∀ᵐ p ∂(@jointLaw (k' + 1) 2 fam.σ fam.hSFin),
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
  have hJ_2s : ∀ᵐ p ∂(@jointLaw (k' + 1) 2 fam.σ fam.hSFin),
      ((2 * s : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) := by
    have hall_m : ∀ᵐ p ∂(@jointLaw (k' + 1) 2 fam.σ fam.hSFin),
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

end SingletonRect.MatchHelpers
