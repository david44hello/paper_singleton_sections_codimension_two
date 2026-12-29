-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep9b_Helpers

/-!
# Proposition 2.1 Step 9b Fourier Bounds (Low, Intermediate, and Ultra-High Frequencies)

Small-context modular lemmas bounding the Fourier-difference integral in `upgraded_pairing_on_record`:
1. `low_freq_bound_9b`: `{‖ξ‖ < 2^(5*n)}` (truncation swap + `‖ξ‖ < 1` + `0 ≤ i < n` + `n ≤ i < 5*n`).
2. `high_freq_bound_9b`: `{‖ξ‖ ≥ 2^(5*n)}` (intermediate `5*n ≤ k < H*n` + ultra-high `k = H*n + d`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical

namespace SingletonRect.MatchHelpers

open KPlane

private lemma lintegral_finset_sum_9b {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : ∀ a, ∑ j ∈ insert i s, f j a = f i a + ∑ j ∈ s, f j a := fun a ↦ Finset.sum_insert hi
    simp_rw [h1]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

private lemma lintegral_biUnion_finset_le_9b {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (t : ι → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ a in ⋃ i ∈ s, t i, f a ∂μ ≤ ∑ i ∈ s, ∫⁻ a in t i, f a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

private lemma meas_liftC_prod_9b {α : Type*} [MeasurableSpace α] :
    Measurable fun p : (α × E 2) × E 2 ↦ (p.1.1, liftC p.1.2 p.2) :=
  (measurable_fst.comp measurable_fst).prodMk
    (meas_liftC_9b.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private lemma measurable_shearM_9b {k' : ℕ} :
    Measurable (fun p : Mat k' 3 × E 2 ↦ shearM p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  refine Fin.cases ?_ (fun a ↦ ?_) j
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp measurable_snd
  · exact ((measurable_pi_apply a).comp ((measurable_pi_apply i.succ).comp measurable_fst)).sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp measurable_snd).mul
        ((measurable_pi_apply a).comp ((measurable_pi_apply 0).comp measurable_fst)))

private lemma meas_shearM_prod_9b {k' : ℕ} :
    Measurable fun p : (Mat k' 3 × E 2) × E 2 ↦ (shearM p.1.1 p.1.2, p.2) :=
  (measurable_shearM_9b.comp measurable_fst).prodMk measurable_snd

private lemma meas_Delta_prod_9b {α : Type*} [MeasurableSpace α] (σ_r t_H : ℝ) :
    Measurable fun p : (α × E 2) × E 2 ↦
      |Real.exp (-(σ_r ^ 2 * ‖p.2‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC p.1.2 p.2‖ ^ 2) / 2)| := by
  have h1 : Measurable fun p : (α × E 2) × E 2 ↦ p.1.2 := measurable_snd.comp measurable_fst
  have h2 : Measurable fun p : (α × E 2) × E 2 ↦ p.2 := measurable_snd
  have h3 : Measurable fun p : (α × E 2) × E 2 ↦ liftC p.1.2 p.2 := meas_liftC_9b.comp (h1.prodMk h2)
  exact ((Real.continuous_exp.measurable.comp (((measurable_const.mul (h2.norm.pow_const 2)).neg).div_const 2)).sub
    (Real.continuous_exp.measurable.comp (((measurable_const.mul (h3.norm.pow_const 2)).neg).div_const 2))).abs

set_option maxHeartbeats 600000 in
/-- Step 4a (Low frequencies `{‖ξ‖ < 2^(5*n)}`): swaps `ν_h M` to `ν_M M` and applies
Cauchy–Schwarz with `source_annulus_fourier_bound` and `output_ball_fourier_bound`. -/
lemma low_freq_bound_9b {k' : ℕ} {s : ℝ}
    {K : Set (Z (k' + 1) 2)} (fam : SingletonFamily (k' + 1) s K)
    {S : Set (Mat (k' + 1) 2 × Z (k' + 1) 2)} (hS : MeasurableSet S)
    {j_exp ε : ℝ} (hj5 : 5 < j_exp) (hj8 : j_exp < 8) (hε0 : 0 < ε) (hε_small : ε < 1 / 20)
    {H L n : ℕ} (hH5 : 5 ≤ H) (hHL : H ≤ L) (hn1 : 1 ≤ n)
    {C_rec C_24 C_src C_out N_K : ℝ} (hCrec : 1 ≤ C_rec) (hC_24 : 0 < C_24)
    (hC_src : 0 < C_src) (hC_out : 0 < C_out) (hN_K : 0 < N_K)
    {g : Mat k' 3 → E 3 → ℝ} (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ M x, 0 ≤ g M x)
    {Q_top P_top : ℕ → ℝ}
    (hQP_nn : ∀ i ≤ L * n, 0 ≤ Q_top i ∧ 0 ≤ P_top i)
    (hQP_prod : ∀ i ≤ L * n, Q_top i * P_top i ≤ C_rec * ((2 : ℝ)⁻¹ ^ n) ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp)
    (hm_le_NQ0 : ((((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd) univ).toReal ≤ N_K * Q_top 0)
    (hae_g_2 : ∀ᵐ M ∂(volume.restrict (box k' 3 (fam.b + fam.b ^ 2))),
      let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
      Integrable (g M) volume ∧ ∀ ξ : E 3, fHat3 (g M) ξ = charFun ((μ'.map (splitZ k')).map (PA M)) ξ)
    (hT24 : let r : ℝ := (2 : ℝ)⁻¹ ^ n
      let M_tr : ℝ := r ^ (-(20 : ℝ))
      let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
      ∫⁻ M in box k' 3 (fam.b + fam.b ^ 2), ∫⁻ x : E 3, ENNReal.ofReal (g M x - min (g M x) M_tr) ∂volume ∂volume ≤
        ENNReal.ofReal (C_24 * (μ' univ).toReal / M_tr))
    (hSrc_all : ∀ i < 5 * n,
      let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
      ∫⁻ A in box (k' + 1) 2 fam.b,
        ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (C_src * (μ' univ).toReal * ((2 : ℝ) ^ i) ^ 2 * Q_top i))
    (hOut_all : ∀ A ∈ box (k' + 1) 2 fam.b, ∀ i < 5 * n,
      let ν'_A : Measure (E 2) := ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)
      ∫⁻ ξ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (i + 1)),
        ENNReal.ofReal (‖charFun ν'_A ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (C_out * (ν'_A univ).toReal * ((2 : ℝ) ^ i) ^ 2 * P_top i)) :
    let b : ℝ := fam.b
    let b' : ℝ := b + b ^ 2
    let r : ℝ := (2 : ℝ)⁻¹ ^ n
    let C_diam : ℝ := (2 + b * ((k' + 1 : ℕ) : ℝ)) * (2 : ℝ) + 1
    let σ_r : ℝ := C_diam * r
    let M_tr : ℝ := r ^ (-(20 : ℝ))
    let t_H : ℝ := (2 : ℝ)⁻¹ ^ (H * n)
    let C_Δ : ℝ := (1 + 2 * b ^ 2) * C_diam ^ 2
    let Vbox : ℝ := (2 * b) ^ ((k' + 1) * 2)
    let Vbox2 : ℝ := (2 * b) ^ (2 : ℕ)
    let G_α1 : ℝ := 1 / (1 - (2 : ℝ) ^ (-(4 - j_exp / 2)))
    let G_α2 : ℝ := 1 / (1 - (2 : ℝ) ^ (-(j_exp / 2 - 2)))
    let C_ball0 : ℝ := Real.sqrt ((Vbox * 4 * N_K) * C_out)
    let C_ann : ℝ := Real.sqrt (C_src * C_out)
    let C_swap2 : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) * fam.Cmass * 4 * C_24 * Vbox2
    let C_coarse : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) * (2 * b') ^ k' *
        (C_Δ * C_ball0 + 4 * C_Δ * C_ann * G_α1 + C_ann * G_α2)
    let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
    let ν_h : Mat k' 3 → Measure (E 3) := fun M ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (min (g M x) M_tr))
    let ν'_A : Mat (k' + 1) 2 → Measure (E 2) := fun A ↦ ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)
    let Δ_mult : E 2 → E 2 → ℝ := fun c ξ ↦
      |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)|
    ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
      ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ∫⁻ ξ in {ξ : E 2 | ‖ξ‖ < (2 : ℝ) ^ (5 * n)},
          ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume ∂volume ≤
    ENNReal.ofReal ((C_swap2 + C_coarse) * Real.sqrt C_rec * (μ' univ).toReal * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
  letI : IsSFiniteKernel fam.σ := fam.hSFin
  haveI := isFiniteMeasure_jointLaw fam
  intro b b' r C_diam σ_r M_tr t_H C_Δ Vbox Vbox2 G_α1 G_α2 C_ball0 C_ann C_swap2 C_coarse μ' ν_h ν'_A Δ_mult
  have hb : 0 < b := fam.hb
  have hb' : 0 < b' := by dsimp [b']; positivity
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hC_diam1 : 1 ≤ C_diam := by dsimp [C_diam]; linarith [mul_nonneg hb.le (Nat.cast_nonneg (k' + 1))]
  have hM_tr : 0 < M_tr := by positivity
  have ht_H_pos : 0 < t_H := by positivity
  have ht_H_le_r : t_H ≤ r := pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_mul_of_pos_left n (by omega))
  have hC_Δ_pos : 0 < C_Δ := by dsimp [C_Δ]; positivity
  have hα1 : 0 < 4 - j_exp / 2 := by linarith
  have hα2 : 0 < j_exp / 2 - 2 := by linarith
  have hq_α1 : (2 : ℝ) ^ (-(4 - j_exp / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_α2 : (2 : ℝ) ^ (-(j_exp / 2 - 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hG_α1 : 0 < G_α1 := div_pos zero_lt_one (sub_pos.mpr hq_α1)
  have hG_α2 : 0 < G_α2 := div_pos zero_lt_one (sub_pos.mpr hq_α2)
  have hCmass0 : 0 < fam.Cmass := fam.hCmass
  have hVbox_pos : 0 < Vbox := by dsimp [Vbox]; positivity
  have hC_swap2_nn : 0 ≤ C_swap2 := by dsimp [C_swap2, Vbox2]; positivity
  have hC_coarse_nn : 0 ≤ C_coarse := by dsimp [C_coarse, C_ball0, C_ann]; positivity
  haveI : IsFiniteMeasure μ' := ⟨by
    dsimp [μ']
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  haveI : ∀ A, IsFiniteMeasure ((fam.σ A).restrict (Prod.mk A ⁻¹' S)) := fun A ↦ ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans_lt ((fam.hmass A).trans_lt ENNReal.ofReal_lt_top)⟩
  haveI : ∀ A, IsFiniteMeasure (ν'_A A) := fun A ↦ Measure.isFiniteMeasure_map _ _
  set m_tot : ℝ := (μ' univ).toReal
  have hm_tot_nn : 0 ≤ m_tot := ENNReal.toReal_nonneg
  have hν'_zero : ∀ A, A ∉ box (k' + 1) 2 b → ν'_A A = 0 := fun A hA ↦ by
    dsimp [ν'_A]; rw [fam.hzero A hA, Measure.restrict_zero, Measure.map_zero]
  have hν'_mass : ∀ A, ν'_A A univ ≤ ENNReal.ofReal fam.Cmass := fun A ↦ by
    dsimp [ν'_A]
    have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans (fam.hmass A)
  have hboxA_meas : MeasurableSet (box (k' + 1) 2 b) := by
    have hEq : box (k' + 1) 2 b = ⋂ (i : Fin 2) (j : Fin (k' + 1)), {A : Mat (k' + 1) 2 | |A i j| ≤ b} := by
      ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const).measurableSet
  have hbox2_m : MeasurableSet {c : E 2 | ∀ i : Fin 2, |c i| ≤ b} := by
    have hEq : {c : E 2 | ∀ i : Fin 2, |c i| ≤ b} = ⋂ i : Fin 2, {c : E 2 | |c i| ≤ b} := by ext c; simp
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)) continuous_const).measurableSet
  have hboxA_vol : (volume : Measure (Mat (k' + 1) 2)) (box (k' + 1) 2 b) = ENNReal.ofReal Vbox := by
    have h := volume_box_match (k := k' + 1) (m := 2) (b := b) hb.le
    simpa [Vbox, mul_comm] using h
  have hν'_int_mass : ∫⁻ A in box (k' + 1) 2 b, ν'_A A univ ∂volume = μ' univ := by
    have hEq_all : ∫⁻ A : Mat (k' + 1) 2, ν'_A A univ ∂volume = μ' univ := by
      have hEq : (fun A : Mat (k' + 1) 2 ↦ ν'_A A univ) = fun A ↦ fam.σ A (Prod.mk A ⁻¹' S) := by
        ext A; dsimp [ν'_A]
        have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      rw [hEq]; dsimp [μ']
      rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, jointLaw, Measure.compProd_apply hS]
    rw [← hEq_all, ← lintegral_indicator hboxA_meas]
    refine lintegral_congr fun A ↦ ?_
    by_cases hA : A ∈ box (k' + 1) 2 b
    · rw [indicator_of_mem hA]
    · rw [indicator_of_notMem hA, hν'_zero A hA, Measure.coe_zero, Pi.zero_apply]
  let LowSet : Set (E 2) := {ξ : E 2 | ‖ξ‖ < (2 : ℝ) ^ (5 * n)}
  have hLow_m : MeasurableSet LowSet := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hcf_src_meas := meas_charFun_src_9b μ'
  have hcf_out_meas := meas_charFun_out_9b fam hS
  have hΔ_le_c : ∀ c, (∀ i : Fin 2, |c i| ≤ b) → ∀ ξ : E 2,
      Δ_mult c ξ ≤ min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2) := by
    intro c hc ξ
    have h1 := abs_exp_neg_sub_exp_neg_le (a := σ_r ^ 2 * ‖ξ‖ ^ 2 / 2)
      (b := t_H ^ 2 * ‖liftC c ξ‖ ^ 2 / 2) (by positivity) (by positivity)
    have h2 := (norm_liftC_bounds_9b (ξ := ξ) hc).2
    have hlift1 : (1 : ℝ) ≤ 1 + 2 * b ^ 2 := by nlinarith
    have ha : σ_r ^ 2 * ‖ξ‖ ^ 2 / 2 ≤ C_Δ * r ^ 2 * ‖ξ‖ ^ 2 := by
      dsimp [C_Δ, σ_r]; nlinarith [sq_nonneg (C_diam * r * ‖ξ‖)]
    have hb_le : t_H ^ 2 * ‖liftC c ξ‖ ^ 2 / 2 ≤ C_Δ * r ^ 2 * ‖ξ‖ ^ 2 := by
      have ht2 : t_H ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ht_H_pos.le ht_H_le_r 2
      have hcd2 : 1 ≤ C_diam ^ 2 := by nlinarith
      calc t_H ^ 2 * ‖liftC c ξ‖ ^ 2 / 2
          ≤ r ^ 2 * ((1 + 2 * b ^ 2) * ‖ξ‖ ^ 2) / 2 := by gcongr
        _ ≤ r ^ 2 * ((1 + 2 * b ^ 2) * ‖ξ‖ ^ 2) := by linarith [show 0 ≤ r ^ 2 * ((1 + 2 * b ^ 2) * ‖ξ‖ ^ 2) by positivity]
        _ ≤ C_diam ^ 2 * (r ^ 2 * ((1 + 2 * b ^ 2) * ‖ξ‖ ^ 2)) := le_mul_of_one_le_left (by positivity) hcd2
        _ = C_Δ * r ^ 2 * ‖ξ‖ ^ 2 := by dsimp [C_Δ]; ring
    have hneg1 : -(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2 = -(σ_r ^ 2 * ‖ξ‖ ^ 2 / 2) := by ring
    have hneg2 : -(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2 = -(t_H ^ 2 * ‖liftC c ξ‖ ^ 2 / 2) := by ring
    dsimp [Δ_mult]; rw [hneg1, hneg2]
    exact h1.trans (min_le_min le_rfl (max_le ha hb_le))
  -- 1. Swap `ν_h M` to `ν_M M` a.e. in `M`:
  have hsplit_M : ∀ᵐ M ∂(volume.restrict (box k' 3 b')),
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ∫⁻ ξ in LowSet, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
          Δ_mult c ξ) ∂volume ∂volume ≤
      ENNReal.ofReal (fam.Cmass * (4 * ((2 : ℝ) ^ (5 * n)) ^ 2) * Vbox2) *
        ∫⁻ x : E 3, ENNReal.ofReal (g M x - min (g M x) M_tr) ∂volume +
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ∫⁻ ξ in LowSet, ENNReal.ofReal (‖charFun (μ'.map (PA (shearM M c))) ξ‖ *
          ‖charFun (ν'_A (shearM M c)) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume := by
    filter_upwards [hae_g_2] with M ⟨hg1, hfHat⟩
    have hh_mM : Measurable (fun x : E 3 ↦ min (g M x) M_tr) :=
      (hg_meas.comp (measurable_const.prodMk measurable_id)).min measurable_const
    have hh_int : Integrable (fun x : E 3 ↦ min (g M x) M_tr) volume :=
      hg1.mono' hh_mM.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (hg_nn M x) hM_tr.le)]
        exact min_le_left _ _)
    have hsub_int : Integrable (fun x : E 3 ↦ g M x - min (g M x) M_tr) volume := hg1.sub hh_int
    have hdiff_cf : ∀ η : E 3,
        ‖charFun (ν_h M) η - charFun ((μ'.map (splitZ k')).map (PA M)) η‖ ≤
          ∫ x : E 3, (g M x - min (g M x) M_tr) ∂volume := by
      intro η
      rw [charFun_withDensity_eq_fHat3 hh_mM (fun x ↦ le_min (hg_nn M x) hM_tr.le) η, ← hfHat η]
      unfold fHat3
      rw [← integral_sub]
      · refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          hsub_int (ae_of_all _ fun x ↦ ?_))
        dsimp only [Pi.sub_apply]
        rw [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      · exact hh_int.norm.mono' ((Complex.continuous_ofReal.measurable.comp hh_mM).mul
          (by fun_prop : Continuous fun x : E 3 ↦ Complex.exp ((inner ℝ x η : ℝ) * Complex.I)).measurable).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real])
      · exact hg1.norm.mono' ((Complex.continuous_ofReal.measurable.comp (hg_meas.comp (measurable_const.prodMk measurable_id))).mul
          (by fun_prop : Continuous fun x : E 3 ↦ Complex.exp ((inner ℝ x η : ℝ) * Complex.I)).measurable).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real])
    have hpw_c : ∀ c ∈ {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ∫⁻ ξ in LowSet, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
          Δ_mult c ξ) ∂volume ≤
        ENNReal.ofReal (fam.Cmass * (4 * ((2 : ℝ) ^ (5 * n)) ^ 2)) *
          ∫⁻ x : E 3, ENNReal.ofReal (g M x - min (g M x) M_tr) ∂volume +
        ∫⁻ ξ in LowSet, ENNReal.ofReal (‖charFun (μ'.map (PA (shearM M c))) ξ‖ *
          ‖charFun (ν'_A (shearM M c)) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume := by
      intro c hc
      have hstep_ξ : ∀ ξ ∈ LowSet,
          ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ) ≤
          ENNReal.ofReal (fam.Cmass * ∫ x : E 3, (g M x - min (g M x) M_tr) ∂volume) +
          ENNReal.ofReal (‖charFun (μ'.map (PA (shearM M c))) ξ‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) := by
        intro ξ _
        rw [← ENNReal.ofReal_add (mul_nonneg fam.hCmass.le (integral_nonneg fun x ↦ sub_nonneg.mpr (min_le_left _ _)))
          (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have htri : ‖charFun (ν_h M) (liftC c ξ)‖ ≤
            ‖charFun (μ'.map (PA (shearM M c))) ξ‖ + ∫ x : E 3, (g M x - min (g M x) M_tr) ∂volume := by
          rw [← charFun_proj3_liftC μ' M c ξ]
          calc ‖charFun (ν_h M) (liftC c ξ)‖
              = ‖charFun ((μ'.map (splitZ k')).map (PA M)) (liftC c ξ) +
                  (charFun (ν_h M) (liftC c ξ) - charFun ((μ'.map (splitZ k')).map (PA M)) (liftC c ξ))‖ := by ring_nf
            _ ≤ ‖charFun ((μ'.map (splitZ k')).map (PA M)) (liftC c ξ)‖ +
                  ‖charFun (ν_h M) (liftC c ξ) - charFun ((μ'.map (splitZ k')).map (PA M)) (liftC c ξ)‖ := norm_add_le _ _
            _ ≤ _ := add_le_add le_rfl (hdiff_cf _)
        have hΔ1 : Δ_mult c ξ ≤ 1 := (hΔ_le_c c hc ξ).trans (min_le_left _ _)
        have hΔ2 : Δ_mult c ξ ≤ min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2) := hΔ_le_c c hc ξ
        have hΔ0 : 0 ≤ Δ_mult c ξ := abs_nonneg _
        have hcf_out_le : ‖charFun (ν'_A (shearM M c)) ξ‖ ≤ fam.Cmass := by
          calc ‖charFun (ν'_A (shearM M c)) ξ‖ ≤ (ν'_A (shearM M c) univ).toReal := by
                rw [charFun_apply]
                refine (norm_integral_le_integral_norm _).trans ?_
                simp only [Complex.norm_exp_ofReal_mul_I, integral_const, smul_eq_mul, mul_one, Measure.real]
                exact le_rfl
            _ ≤ fam.Cmass := by
                have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hν'_mass (shearM M c))
                rwa [ENNReal.toReal_ofReal fam.hCmass.le] at h1
        have hI0 : 0 ≤ ∫ x : E 3, (g M x - min (g M x) M_tr) ∂volume :=
          integral_nonneg fun x ↦ sub_nonneg.mpr (min_le_left _ _)
        have hterm1 : (∫ x : E 3, (g M x - min (g M x) M_tr) ∂volume) * ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ ≤
            fam.Cmass * ∫ x : E 3, (g M x - min (g M x) M_tr) ∂volume := by
          calc (∫ x : E 3, (g M x - min (g M x) M_tr) ∂volume) * ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ
              ≤ (∫ x : E 3, (g M x - min (g M x) M_tr) ∂volume) * fam.Cmass * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hcf_out_le hI0) hΔ1 hΔ0 (by positivity)
            _ = _ := by ring
        have hterm2 : ‖charFun (μ'.map (PA (shearM M c))) ξ‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ ≤
            ‖charFun (μ'.map (PA (shearM M c))) ξ‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hΔ2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc ‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ
            ≤ (‖charFun (μ'.map (PA (shearM M c))) ξ‖ + ∫ x : E 3, (g M x - min (g M x) M_tr) ∂volume) *
                ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htri (norm_nonneg _)) hΔ0
          _ = ‖charFun (μ'.map (PA (shearM M c))) ξ‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ +
              (∫ x : E 3, (g M x - min (g M x) M_tr) ∂volume) * ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ := by ring
          _ ≤ _ := by linarith
      have hm_rhs : Measurable fun ξ : E 2 ↦
          ENNReal.ofReal (‖charFun (μ'.map (PA (shearM M c))) ξ‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((hcf_src_meas.comp (measurable_const.prodMk measurable_id)).mul
            (hcf_out_meas.comp (measurable_const.prodMk measurable_id))).mul
            (measurable_const.min (measurable_const.mul (continuous_norm.measurable.pow_const 2))))
      refine (setLIntegral_mono' hLow_m hstep_ξ).trans ?_
      rw [lintegral_add_right _ hm_rhs, setLIntegral_const]
      refine add_le_add ?_ le_rfl
      have hvol_low : (volume : Measure (E 2)) LowSet ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ (5 * n)) ^ 2) :=
        (measure_mono fun ξ hξ ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hξ).trans
          (volume_closedBall_E2_le (by positivity))
      rw [ENNReal.ofReal_mul fam.hCmass.le,
        ofReal_integral_eq_lintegral_ofReal hsub_int (ae_of_all _ fun x ↦ sub_nonneg.mpr (min_le_left _ _))]
      calc ENNReal.ofReal fam.Cmass * (∫⁻ x : E 3, ENNReal.ofReal (g M x - min (g M x) M_tr) ∂volume) * volume LowSet
          ≤ ENNReal.ofReal fam.Cmass * (∫⁻ x : E 3, ENNReal.ofReal (g M x - min (g M x) M_tr) ∂volume) *
              ENNReal.ofReal (4 * ((2 : ℝ) ^ (5 * n)) ^ 2) := mul_le_mul_right hvol_low _
        _ = ENNReal.ofReal (fam.Cmass * (4 * ((2 : ℝ) ^ (5 * n)) ^ 2)) *
              ∫⁻ x : E 3, ENNReal.ofReal (g M x - min (g M x) M_tr) ∂volume := by
            rw [ENNReal.ofReal_mul fam.hCmass.le]; ring
    have hm_c2 : Measurable fun c : E 2 ↦
        ∫⁻ ξ in LowSet, ENNReal.ofReal (‖charFun (μ'.map (PA (shearM M c))) ξ‖ *
          ‖charFun (ν'_A (shearM M c)) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume := by
      refine Measurable.lintegral_prod_right ?_
      exact ENNReal.measurable_ofReal.comp
        (((hcf_src_meas.comp ((continuous_shearM.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)).mul
          (hcf_out_meas.comp ((continuous_shearM.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))).mul
          (measurable_const.min (measurable_const.mul (measurable_snd.norm.pow_const 2))))
    refine (setLIntegral_mono' hbox2_m hpw_c).trans ?_
    rw [lintegral_add_right _ hm_c2, setLIntegral_const, box2_vol_9b hb]
    refine add_le_add (le_of_eq ?_) le_rfl
    rw [mul_right_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hm_M_rhs : Measurable fun M : Mat k' 3 ↦
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ∫⁻ ξ in LowSet, ENNReal.ofReal (‖charFun (μ'.map (PA (shearM M c))) ξ‖ *
          ‖charFun (ν'_A (shearM M c)) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume := by
    have hm_in : Measurable fun p : Mat k' 3 × E 2 ↦
        ∫⁻ ξ in LowSet, ENNReal.ofReal (‖charFun (μ'.map (PA (shearM p.1 p.2))) ξ‖ *
          ‖charFun (ν'_A (shearM p.1 p.2)) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume :=
      Measurable.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict LowSet)
        (ENNReal.measurable_ofReal.comp
          (((hcf_src_meas.comp ((continuous_shearM.measurable.comp measurable_fst).prodMk measurable_snd)).mul
            (hcf_out_meas.comp ((continuous_shearM.measurable.comp measurable_fst).prodMk measurable_snd))).mul
            (measurable_const.min (measurable_const.mul (measurable_snd.norm.pow_const 2)))))
    exact hm_in.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict {c : E 2 | ∀ i : Fin 2, |c i| ≤ b})
  -- 2. Swap error bound:
  have hSwap_err :
      ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
        (ENNReal.ofReal (fam.Cmass * (4 * ((2 : ℝ) ^ (5 * n)) ^ 2) * Vbox2) *
          ∫⁻ M in box k' 3 b', ∫⁻ x : E 3, ENNReal.ofReal (g M x - min (g M x) M_tr) ∂volume ∂volume) ≤
      ENNReal.ofReal (C_swap2 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
    refine (mul_le_mul_right (mul_le_mul_right hT24 _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hMtr_inv : (M_tr)⁻¹ = r ^ (20 : ℝ) := by
      dsimp [M_tr]; rw [← Real.rpow_neg hr_pos.le, neg_neg]
    have h5n : ((2 : ℝ) ^ (5 * n)) ^ 2 = r ^ (-(10 : ℝ)) := by
      change ((2 : ℝ) ^ (5 * n)) ^ 2 = ((2 : ℝ)⁻¹ ^ n) ^ (-(10 : ℝ))
      rw [Real.rpow_neg (by positivity), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_pow, inv_pow, inv_inv, ← pow_mul, ← pow_mul]; congr 1; ring
    have hsqrt1 : 1 ≤ Real.sqrt C_rec := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCrec
    have hr10 : r ^ (-(10 : ℝ)) * r ^ (20 : ℝ) ≤ r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by
      rw [← Real.rpow_add hr_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
    rw [h5n, div_eq_mul_inv, hMtr_inv]
    calc (2 * Real.pi) ^ (-(2 : ℝ)) * (fam.Cmass * (4 * r ^ (-(10 : ℝ))) * Vbox2 * (C_24 * m_tot * r ^ (20 : ℝ)))
        = C_swap2 * 1 * m_tot * (r ^ (-(10 : ℝ)) * r ^ (20 : ℝ)) := by dsimp [C_swap2]; ring
      _ ≤ C_swap2 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by gcongr
  -- 3. Coarse + medium-low `A`-integral:
  let Ψ_low : Mat (k' + 1) 2 → ℝ≥0∞ := fun A ↦
    ∫⁻ ξ in LowSet, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
      ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume
  have hΨ_low_m : Measurable Ψ_low :=
    Measurable.lintegral_prod_right (ENNReal.measurable_ofReal.comp ((hcf_src_meas.mul hcf_out_meas).mul
      (measurable_const.min (measurable_const.mul (measurable_snd.norm.pow_const 2)))))
  have hΨ_low_box : ∫⁻ A : Mat (k' + 1) 2, Ψ_low A ∂volume = ∫⁻ A in box (k' + 1) 2 b, Ψ_low A ∂volume := by
    rw [← lintegral_indicator hboxA_meas]
    refine lintegral_congr fun A ↦ ?_
    by_cases hA : A ∈ box (k' + 1) 2 b
    · rw [indicator_of_mem hA]
    · rw [indicator_of_notMem hA]; dsimp [Ψ_low]
      have h0 : ∀ ξ : E 2, charFun (ν'_A A) ξ = 0 := fun ξ ↦ by
        rw [hν'_zero A hA, charFun_apply, integral_zero_measure]
      simp [h0]
  let B0 : Set (E 2) := {ξ : E 2 | ‖ξ‖ < 1}
  let Ann : ℕ → Set (E 2) := fun i ↦ {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}
  have hB0_m : MeasurableSet B0 := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hAnn_m : ∀ i, MeasurableSet (Ann i) := fun i ↦
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hB0_le :
      ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in B0, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
        ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume ≤
      ENNReal.ofReal (C_Δ * C_ball0 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
    let μB0 := (volume.restrict (box (k' + 1) 2 b)).prod (volume.restrict B0)
    have hm_prod0 : Measurable fun p : Mat (k' + 1) 2 × E 2 ↦
        ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ * ‖charFun (ν'_A p.1) p.2‖) :=
      ENNReal.measurable_ofReal.comp (hcf_src_meas.mul hcf_out_meas)
    have hstep1 :
        ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in B0, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume ≤
        ENNReal.ofReal (C_Δ * r ^ 2) * ∫⁻ p : Mat (k' + 1) 2 × E 2,
          ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ * ‖charFun (ν'_A p.1) p.2‖) ∂μB0 := by
      dsimp only [μB0]
      rw [lintegral_prod _ hm_prod0.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hboxA_meas fun A _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hB0_m fun ξ hξ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hξ2 : ‖ξ‖ ^ 2 ≤ 1 := by have h1 : ‖ξ‖ ≤ 1 := le_of_lt hξ; nlinarith [norm_nonneg ξ]
      have hmin : min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2) ≤ C_Δ * r ^ 2 :=
        (min_le_right _ _).trans (by nlinarith [show 0 ≤ C_Δ * r ^ 2 by positivity])
      calc ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)
          ≤ ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * (C_Δ * r ^ 2) :=
            mul_le_mul_of_nonneg_left hmin (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
    have hSrc0 : ∫⁻ p : Mat (k' + 1) 2 × E 2, ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2) ∂μB0 ≤
        ENNReal.ofReal (Vbox * 4 * N_K * Q_top 0 * m_tot) := by
      have hm_s0 : Measurable fun p : Mat (k' + 1) 2 × E 2 ↦ ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (hcf_src_meas.pow_const 2)
      dsimp only [μB0]; rw [lintegral_prod _ hm_s0.aemeasurable]
      have hpw : ∀ A ∈ box (k' + 1) 2 b, ∀ ξ ∈ B0,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ ^ 2) ≤ ENNReal.ofReal (N_K * Q_top 0 * m_tot) := by
        intro A _ ξ _
        apply ENNReal.ofReal_le_ofReal
        have hle_m : ‖charFun (μ'.map (PA A)) ξ‖ ≤ m_tot := by
          rw [charFun_apply]
          refine (norm_integral_le_integral_norm _).trans ?_
          simp only [Complex.norm_exp_ofReal_mul_I, integral_const, smul_eq_mul, mul_one, Measure.real]
          have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
          rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
        have hsq : ‖charFun (μ'.map (PA A)) ξ‖ ^ 2 ≤ m_tot * m_tot := by
          rw [sq]; exact mul_le_mul hle_m hle_m (norm_nonneg _) hm_tot_nn
        exact hsq.trans (mul_le_mul_of_nonneg_right hm_le_NQ0 hm_tot_nn)
      have hvol_B0 : (volume : Measure (E 2)) B0 ≤ ENNReal.ofReal 4 := by
        have h4 : (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) ≤ ENNReal.ofReal 4 := by
          simpa using volume_closedBall_E2_le (R := 1) (by norm_num)
        refine (measure_mono fun ξ hξ ↦ ?_).trans h4
        rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hξ
      calc ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in B0, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ ^ 2) ∂volume ∂volume
          ≤ ∫⁻ A in box (k' + 1) 2 b, ∫⁻ _ξ in B0, ENNReal.ofReal (N_K * Q_top 0 * m_tot) ∂volume ∂volume :=
            setLIntegral_mono' hboxA_meas fun A hA ↦ setLIntegral_mono' hB0_m fun ξ hξ ↦ hpw A hA ξ hξ
        _ = ENNReal.ofReal (N_K * Q_top 0 * m_tot) * (volume B0) * (volume (box (k' + 1) 2 b)) := by
            simp only [setLIntegral_const]
        _ ≤ ENNReal.ofReal (N_K * Q_top 0 * m_tot) * ENNReal.ofReal 4 * ENNReal.ofReal Vbox := by
            rw [hboxA_vol]; gcongr
        _ = ENNReal.ofReal (Vbox * 4 * N_K * Q_top 0 * m_tot) := by
            have hnn1 : 0 ≤ N_K * Q_top 0 * m_tot := mul_nonneg (mul_nonneg hN_K.le (hQP_nn 0 (Nat.zero_le _)).1) hm_tot_nn
            rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 (by norm_num))]
            congr 1; ring
    have hOut0 : ∫⁻ p : Mat (k' + 1) 2 × E 2, ENNReal.ofReal (‖charFun (ν'_A p.1) p.2‖ ^ 2) ∂μB0 ≤
        ENNReal.ofReal (C_out * m_tot * P_top 0) := by
      have hm_o0 : Measurable fun p : Mat (k' + 1) 2 × E 2 ↦ ENNReal.ofReal (‖charFun (ν'_A p.1) p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (hcf_out_meas.pow_const 2)
      dsimp only [μB0]; rw [lintegral_prod _ hm_o0.aemeasurable]
      have hA_le : ∀ A ∈ box (k' + 1) 2 b,
          ∫⁻ ξ in B0, ENNReal.ofReal (‖charFun (ν'_A A) ξ‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (C_out * P_top 0) * ν'_A A univ := by
        intro A hA
        have hsub : B0 ⊆ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (0 + 1)) := fun ξ hξ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; norm_num; linarith [show ‖ξ‖ < 1 from hξ]
        have ho := hOut_all A hA 0 (by omega)
        refine (lintegral_mono_set hsub).trans (ho.trans (le_of_eq ?_))
        conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top (ν'_A A) univ)]
        rw [← ENNReal.ofReal_mul (mul_nonneg hC_out.le (hQP_nn 0 (Nat.zero_le _)).2)]
        congr 1; ring
      calc ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in B0, ENNReal.ofReal (‖charFun (ν'_A A) ξ‖ ^ 2) ∂volume ∂volume
          ≤ ∫⁻ A in box (k' + 1) 2 b, ENNReal.ofReal (C_out * P_top 0) * ν'_A A univ ∂volume :=
            setLIntegral_mono' hboxA_meas hA_le
        _ = ENNReal.ofReal (C_out * P_top 0) * ∫⁻ A in box (k' + 1) 2 b, ν'_A A univ ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (C_out * m_tot * P_top 0) := by
            rw [hν'_int_mass, ← ENNReal.ofReal_toReal (measure_ne_top μ' univ),
              ← ENNReal.ofReal_mul (mul_nonneg hC_out.le (hQP_nn 0 (Nat.zero_le _)).2)]
            congr 1; dsimp [m_tot]; ring
    have hcs0 := lintegral_mul_le_sqrt_mul_sqrt_9b hcf_src_meas hcf_out_meas
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (hQP_nn 0 (Nat.zero_le _)).1) hm_tot_nn)
      (mul_nonneg (mul_nonneg hC_out.le hm_tot_nn) (hQP_nn 0 (Nat.zero_le _)).2)
      hSrc0 hOut0
    refine hstep1.trans ((mul_le_mul_right hcs0 _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hprod0 := hQP_prod 0 (Nat.zero_le _)
    simp only [pow_zero, Real.one_rpow, mul_one] at hprod0
    have hsq_le : Real.sqrt (Vbox * 4 * N_K * Q_top 0 * m_tot * (C_out * m_tot * P_top 0)) ≤
        C_ball0 * Real.sqrt C_rec * m_tot * r ^ (-ε) := by
      have h1 : Vbox * 4 * N_K * Q_top 0 * m_tot * (C_out * m_tot * P_top 0) =
          ((Vbox * 4 * N_K) * C_out) * (Q_top 0 * P_top 0) * m_tot ^ 2 := by ring
      rw [h1]
      have h2 : ((Vbox * 4 * N_K) * C_out) * (Q_top 0 * P_top 0) * m_tot ^ 2 ≤
          ((Vbox * 4 * N_K) * C_out) * (C_rec * r ^ (-2 * ε)) * m_tot ^ 2 := by gcongr
      refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity) (r ^ (-2 * ε)), Real.sqrt_sq hm_tot_nn]
      have hr_sq : Real.sqrt (r ^ (-2 * ε)) = r ^ (-ε) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le]; congr 1; ring
      rw [hr_sq]; dsimp [C_ball0]; ring
    have hr_exp : r ^ 2 * r ^ (-ε) ≤ r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by
      rw [← Real.rpow_two r, ← Real.rpow_add hr_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
    calc C_Δ * r ^ 2 * Real.sqrt (Vbox * 4 * N_K * Q_top 0 * m_tot * (C_out * m_tot * P_top 0))
        ≤ C_Δ * r ^ 2 * (C_ball0 * Real.sqrt C_rec * m_tot * r ^ (-ε)) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = C_Δ * C_ball0 * Real.sqrt C_rec * m_tot * (r ^ 2 * r ^ (-ε)) := by ring
      _ ≤ _ := by gcongr
  have hAnn_cs : ∀ i < 5 * n,
      ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i,
        ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖) ∂volume ∂volume ≤
      ENNReal.ofReal (C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2)) := by
    intro i hi
    have hiL : i ≤ L * n := by nlinarith [hH5, hHL]
    let μAi := (volume.restrict (box (k' + 1) 2 b)).prod (volume.restrict (Ann i))
    have hSrc_i : ∫⁻ p : Mat (k' + 1) 2 × E 2, ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2) ∂μAi ≤
        ENNReal.ofReal (C_src * m_tot * ((2 : ℝ) ^ i) ^ 2 * Q_top i) := by
      have hm_si : Measurable fun p : Mat (k' + 1) 2 × E 2 ↦ ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (hcf_src_meas.pow_const 2)
      dsimp only [μAi]; rw [lintegral_prod _ hm_si.aemeasurable]
      exact hSrc_all i hi
    have hOut_i : ∫⁻ p : Mat (k' + 1) 2 × E 2, ENNReal.ofReal (‖charFun (ν'_A p.1) p.2‖ ^ 2) ∂μAi ≤
        ENNReal.ofReal (C_out * m_tot * ((2 : ℝ) ^ i) ^ 2 * P_top i) := by
      have hm_oi : Measurable fun p : Mat (k' + 1) 2 × E 2 ↦ ENNReal.ofReal (‖charFun (ν'_A p.1) p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (hcf_out_meas.pow_const 2)
      dsimp only [μAi]; rw [lintegral_prod _ hm_oi.aemeasurable]
      have hA_le : ∀ A ∈ box (k' + 1) 2 b,
          ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (ν'_A A) ξ‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (C_out * ((2 : ℝ) ^ i) ^ 2 * P_top i) * ν'_A A univ := by
        intro A hA
        have hsub : Ann i ⊆ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (i + 1)) := fun ξ hξ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hξ.2
        have ho := hOut_all A hA i hi
        refine (lintegral_mono_set hsub).trans (ho.trans (le_of_eq ?_))
        conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top (ν'_A A) univ)]
        rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hQP_nn i hiL).2)]
        congr 1; ring
      calc ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (ν'_A A) ξ‖ ^ 2) ∂volume ∂volume
          ≤ ∫⁻ A in box (k' + 1) 2 b, ENNReal.ofReal (C_out * ((2 : ℝ) ^ i) ^ 2 * P_top i) * ν'_A A univ ∂volume :=
            setLIntegral_mono' hboxA_meas hA_le
        _ = ENNReal.ofReal (C_out * ((2 : ℝ) ^ i) ^ 2 * P_top i) * ∫⁻ A in box (k' + 1) 2 b, ν'_A A univ ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (C_out * m_tot * ((2 : ℝ) ^ i) ^ 2 * P_top i) := by
            rw [hν'_int_mass, ← ENNReal.ofReal_toReal (measure_ne_top μ' univ),
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hQP_nn i hiL).2)]
            congr 1; dsimp [m_tot]; ring
    have hcs_i := lintegral_mul_le_sqrt_mul_sqrt_9b hcf_src_meas hcf_out_meas
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (mul_nonneg (by positivity) (hQP_nn i hiL).1)
      (mul_nonneg (by positivity) (hQP_nn i hiL).2)
      hSrc_i hOut_i
    have hm_pi : Measurable fun p : Mat (k' + 1) 2 × E 2 ↦
        ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ * ‖charFun (ν'_A p.1) p.2‖) :=
      ENNReal.measurable_ofReal.comp (hcf_src_meas.mul hcf_out_meas)
    dsimp only [μAi] at hcs_i
    rw [lintegral_prod _ hm_pi.aemeasurable] at hcs_i
    refine hcs_i.trans (ENNReal.ofReal_le_ofReal ?_)
    have hprod_i := hQP_prod i hiL
    have h1 : C_src * m_tot * ((2 : ℝ) ^ i) ^ 2 * Q_top i * (C_out * m_tot * ((2 : ℝ) ^ i) ^ 2 * P_top i) =
        (C_src * C_out) * (Q_top i * P_top i) * (m_tot * ((2 : ℝ) ^ i) ^ 2) ^ 2 := by ring
    rw [h1]
    have h2 : (C_src * C_out) * (Q_top i * P_top i) * (m_tot * ((2 : ℝ) ^ i) ^ 2) ^ 2 ≤
        (C_src * C_out) * (C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) * (m_tot * ((2 : ℝ) ^ i) ^ 2) ^ 2 := by
      gcongr
    refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity) ((m_tot * ((2 : ℝ) ^ i) ^ 2) ^ 2),
      Real.sqrt_mul (by positivity) (C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp),
      Real.sqrt_mul (by positivity) (((2 : ℝ)⁻¹ ^ i) ^ j_exp),
      Real.sqrt_mul (by positivity) (r ^ (-2 * ε)),
      Real.sqrt_sq (mul_nonneg hm_tot_nn (by positivity))]
    have hr_sq : Real.sqrt (r ^ (-2 * ε)) = r ^ (-ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    have h2i_sq : Real.sqrt (((2 : ℝ)⁻¹ ^ i) ^ j_exp) * ((2 : ℝ) ^ i) ^ 2 = ((2 : ℝ) ^ i) ^ (2 - j_exp / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), inv_pow,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_two ((2 : ℝ) ^ i), ← Real.rpow_add (by positivity)]
      congr 1; ring
    rw [hr_sq]; dsimp [C_ann]
    calc Real.sqrt (C_src * C_out) * (Real.sqrt C_rec * r ^ (-ε) * Real.sqrt (((2 : ℝ)⁻¹ ^ i) ^ j_exp)) *
          (m_tot * ((2 : ℝ) ^ i) ^ 2)
        = Real.sqrt (C_src * C_out) * Real.sqrt C_rec * m_tot * r ^ (-ε) *
          (Real.sqrt (((2 : ℝ)⁻¹ ^ i) ^ j_exp) * ((2 : ℝ) ^ i) ^ 2) := by ring
      _ = _ := by rw [h2i_sq]
  have hSum_coarse :
      ∑ i ∈ Finset.range n,
        ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume ≤
      ENNReal.ofReal (4 * C_Δ * C_ann * G_α1 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
    have hterm : ∀ i ∈ Finset.range n,
        ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume ≤
        ENNReal.ofReal (4 * C_Δ * C_ann * Real.sqrt C_rec * m_tot * r ^ (2 - ε) * ((2 : ℝ) ^ i) ^ (4 - j_exp / 2)) := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hmul : ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
            ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume ≤
          ENNReal.ofReal (4 * C_Δ * r ^ 2 * ((2 : ℝ) ^ i) ^ 2) *
            ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i,
              ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖) ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hboxA_meas fun A _ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' (hAnn_m i) fun ξ hξ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hξ2 : ‖ξ‖ ^ 2 ≤ 4 * ((2 : ℝ) ^ i) ^ 2 := by
          have h1 : ‖ξ‖ ^ 2 ≤ ((2 : ℝ) ^ (i + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) (le_of_lt hξ.2) 2
          have h2 : ((2 : ℝ) ^ (i + 1)) ^ 2 = 4 * ((2 : ℝ) ^ i) ^ 2 := by rw [pow_succ]; ring
          linarith
        have hmin : min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2) ≤ 4 * C_Δ * r ^ 2 * ((2 : ℝ) ^ i) ^ 2 :=
          (min_le_right _ _).trans (by nlinarith [show 0 ≤ C_Δ * r ^ 2 by positivity])
        calc ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)
            ≤ ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ * (4 * C_Δ * r ^ 2 * ((2 : ℝ) ^ i) ^ 2) :=
              mul_le_mul_of_nonneg_left hmin (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := by ring
      refine hmul.trans ((mul_le_mul_right (hAnn_cs i (by omega)) _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hr2 : r ^ 2 * r ^ (-ε) = r ^ (2 - ε) := by
        rw [← Real.rpow_two r, ← Real.rpow_add hr_pos, sub_eq_add_neg]
      have h2i : ((2 : ℝ) ^ i) ^ 2 * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2) = ((2 : ℝ) ^ i) ^ (4 - j_exp / 2) := by
        rw [← Real.rpow_two ((2 : ℝ) ^ i), ← Real.rpow_add (by positivity)]; congr 1; ring
      exact le_of_eq (by
        calc 4 * C_Δ * r ^ 2 * ((2 : ℝ) ^ i) ^ 2 *
              (C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2))
            = 4 * C_Δ * C_ann * Real.sqrt C_rec * m_tot * (r ^ 2 * r ^ (-ε)) *
              (((2 : ℝ) ^ i) ^ 2 * ((2 : ℝ) ^ i) ^ (2 - j_exp / 2)) := by ring
          _ = 4 * C_Δ * C_ann * Real.sqrt C_rec * m_tot * r ^ (2 - ε) * ((2 : ℝ) ^ i) ^ (4 - j_exp / 2) := by
              rw [hr2, h2i])
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have hgs := sum_two_pow_rpow_le hα1 n
    have hr_comb : r ^ (2 - ε) * ((2 : ℝ) ^ n) ^ (4 - j_exp / 2) ≤ r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by
      have h2n : ((2 : ℝ) ^ n) ^ (4 - j_exp / 2) = r ^ (-(4 - j_exp / 2)) := by
        dsimp [r]; rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
      rw [h2n, ← Real.rpow_add hr_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
    calc 4 * C_Δ * C_ann * Real.sqrt C_rec * m_tot * r ^ (2 - ε) * ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i) ^ (4 - j_exp / 2)
        ≤ 4 * C_Δ * C_ann * Real.sqrt C_rec * m_tot * r ^ (2 - ε) * (((2 : ℝ) ^ n) ^ (4 - j_exp / 2) * G_α1) :=
          mul_le_mul_of_nonneg_left hgs (by positivity)
      _ = 4 * C_Δ * C_ann * G_α1 * Real.sqrt C_rec * m_tot * (r ^ (2 - ε) * ((2 : ℝ) ^ n) ^ (4 - j_exp / 2)) := by ring
      _ ≤ _ := by gcongr
  have hSum_medlow :
      ∑ i ∈ Finset.Ico n (5 * n),
        ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume ≤
      ENNReal.ofReal (C_ann * G_α2 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
    have hterm : ∀ i ∈ Finset.Ico n (5 * n),
        ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume ≤
        ENNReal.ofReal (C_ann * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) *
          ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n)) := by
      intro i hi
      have hi_ge : n ≤ i := (Finset.mem_Ico.mp hi).1
      have hi_lt : i < 5 * n := (Finset.mem_Ico.mp hi).2
      have h1 : ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
            ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume ≤
          ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i,
            ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖) ∂volume ∂volume := by
        refine setLIntegral_mono' hboxA_meas fun A _ ↦ setLIntegral_mono' (hAnn_m i) fun ξ _ ↦ ?_
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (min_le_left _ _)
      refine h1.trans ((hAnn_cs i hi_lt).trans (ENNReal.ofReal_le_ofReal ?_))
      have hpow : ((2 : ℝ) ^ i) ^ (2 - j_exp / 2) = r ^ (j_exp / 2 - 2) * ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n) := by
        have hi_eq : i = n + (i - n) := (Nat.add_sub_of_le hi_ge).symm
        conv_lhs => rw [hi_eq]
        rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
        have h2a : 2 - j_exp / 2 = -(j_exp / 2 - 2) := by ring
        rw [h2a]; congr 1
        · dsimp [r]; rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
        · rw [← Real.rpow_natCast (2 : ℝ) (i - n), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(j_exp / 2 - 2))) (i - n), ← Real.rpow_mul (by norm_num)]
          congr 1; ring
      have hr_exp : r ^ (-ε) * r ^ (j_exp / 2 - 2) ≤ r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by
        rw [← Real.rpow_add hr_pos]
        exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
      rw [hpow]
      calc C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * (r ^ (j_exp / 2 - 2) * ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n))
          = C_ann * Real.sqrt C_rec * m_tot * (r ^ (-ε) * r ^ (j_exp / 2 - 2)) * ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n) := by ring
        _ ≤ _ := by gcongr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have hsum_le : ∑ i ∈ Finset.Ico n (5 * n), ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n) ≤ G_α2 := by
      have hshift : ∑ i ∈ Finset.Ico n (5 * n), ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n) =
          ∑ d ∈ Finset.range (4 * n), ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ d := by
        refine Finset.sum_nbij (fun i ↦ i - n) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
        · simp only [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂; dsimp only at h; omega
        · simp only [Finset.mem_coe, Finset.mem_range] at hd
          exact ⟨n + d, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      rw [hshift]
      have hgeom := (summable_geometric_of_lt_one (by positivity) hq_α2).sum_le_tsum
        (Finset.range (4 * n)) (fun d _ ↦ pow_nonneg (by positivity) d)
      rwa [tsum_geometric_of_lt_one (by positivity) hq_α2, ← one_div] at hgeom
    calc C_ann * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) *
          ∑ i ∈ Finset.Ico n (5 * n), ((2 : ℝ) ^ (-(j_exp / 2 - 2))) ^ (i - n)
        ≤ C_ann * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) * G_α2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := by ring
  have hLow_sub : LowSet ⊆ B0 ∪ ⋃ i ∈ Finset.range (5 * n), Ann i := by
    intro ξ hξ
    by_cases h1 : ‖ξ‖ < 1
    · exact Or.inl h1
    · right; push Not at h1
      have hex : ∃ m : ℕ, ‖ξ‖ < (2 : ℝ) ^ m := ⟨5 * n, hξ⟩
      let m := Nat.find hex
      have hm_lt : ‖ξ‖ < (2 : ℝ) ^ m := Nat.find_spec hex
      have hm_le : m ≤ 5 * n := Nat.find_min' hex hξ
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [hm0, pow_zero] at hm_lt; linarith
      refine mem_biUnion (x := m - 1) (Finset.mem_range.mpr (by omega)) ⟨?_, ?_⟩
      · exact not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
      · rwa [Nat.sub_add_cancel hm_pos]
  have hm_part : ∀ S_ξ : Set (E 2), MeasurableSet S_ξ →
      Measurable fun A : Mat (k' + 1) 2 ↦ ∫⁻ ξ in S_ξ, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
        ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume := fun S_ξ _ ↦
    Measurable.lintegral_prod_right (ENNReal.measurable_ofReal.comp ((hcf_src_meas.mul hcf_out_meas).mul
      (measurable_const.min (measurable_const.mul (measurable_snd.norm.pow_const 2)))))
  have hCoarse_A :
      ∫⁻ A in box (k' + 1) 2 b, Ψ_low A ∂volume ≤
      ENNReal.ofReal ((C_Δ * C_ball0 + 4 * C_Δ * C_ann * G_α1 + C_ann * G_α2) *
        Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
    have hsplit_A : ∀ A ∈ box (k' + 1) 2 b,
        Ψ_low A ≤
        (∫⁻ ξ in B0, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ *
          min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume) +
        (∑ i ∈ Finset.range n, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume) +
        (∑ i ∈ Finset.Ico n (5 * n), ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume) := by
      intro A _
      let F : E 2 → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
        ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2))
      have h1 : ∫⁻ ξ in LowSet, F ξ ∂volume ≤
          (∫⁻ ξ in B0, F ξ ∂volume) + ∑ i ∈ Finset.range (5 * n), ∫⁻ ξ in Ann i, F ξ ∂volume :=
        (lintegral_mono_set hLow_sub).trans ((lintegral_union_le _ _ _).trans
          (add_le_add le_rfl (lintegral_biUnion_finset_le_9b _ _ _)))
      have h2 : ∑ i ∈ Finset.range (5 * n), ∫⁻ ξ in Ann i, F ξ ∂volume =
          (∑ i ∈ Finset.range n, ∫⁻ ξ in Ann i, F ξ ∂volume) +
          ∑ i ∈ Finset.Ico n (5 * n), ∫⁻ ξ in Ann i, F ξ ∂volume := by
        rw [← Finset.sum_union]
        · congr 1; ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        · rw [Finset.disjoint_left]; intro i h1 h2
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [h2, ← add_assoc] at h1; exact h1
    calc ∫⁻ A in box (k' + 1) 2 b, Ψ_low A ∂volume
        ≤ ∫⁻ A in box (k' + 1) 2 b,
            ((∫⁻ ξ in B0, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun (ν'_A A) ξ‖ *
              min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume) +
            (∑ i ∈ Finset.range n, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
              ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume) +
            (∑ i ∈ Finset.Ico n (5 * n), ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
              ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume)) ∂volume :=
          setLIntegral_mono' hboxA_meas hsplit_A
      _ = (∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in B0, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
            ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume) +
          (∑ i ∈ Finset.range n, ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
            ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume) +
          (∑ i ∈ Finset.Ico n (5 * n), ∫⁻ A in box (k' + 1) 2 b, ∫⁻ ξ in Ann i, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
            ‖charFun (ν'_A A) ξ‖ * min 1 (C_Δ * r ^ 2 * ‖ξ‖ ^ 2)) ∂volume ∂volume) := by
          rw [lintegral_add_right _ (Finset.measurable_sum _ fun i _ ↦ hm_part (Ann i) (hAnn_m i)),
            lintegral_add_right _ (Finset.measurable_sum _ fun i _ ↦ hm_part (Ann i) (hAnn_m i)),
            lintegral_finset_sum_9b _ fun i _ ↦ hm_part (Ann i) (hAnn_m i),
            lintegral_finset_sum_9b _ fun i _ ↦ hm_part (Ann i) (hAnn_m i)]
      _ ≤ ENNReal.ofReal (C_Δ * C_ball0 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) +
          ENNReal.ofReal (4 * C_Δ * C_ann * G_α1 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) +
          ENNReal.ofReal (C_ann * G_α2 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) :=
          add_le_add (add_le_add hB0_le hSum_coarse) hSum_medlow
      _ = ENNReal.ofReal ((C_Δ * C_ball0 + 4 * C_Δ * C_ann * G_α1 + C_ann * G_α2) *
            Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- 4. Final assembly:
  calc ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
          ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
            ∫⁻ ξ in LowSet, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
              Δ_mult c ξ) ∂volume ∂volume ∂volume
      ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
          ((ENNReal.ofReal (fam.Cmass * (4 * ((2 : ℝ) ^ (5 * n)) ^ 2) * Vbox2) *
            ∫⁻ M in box k' 3 b', ∫⁻ x : E 3, ENNReal.ofReal (g M x - min (g M x) M_tr) ∂volume ∂volume) +
          ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, Ψ_low (shearM M c) ∂volume ∂volume) := by
        refine mul_le_mul_right ((lintegral_mono_ae hsplit_M).trans (le_of_eq ?_)) _
        rw [lintegral_add_right _ hm_M_rhs, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
          (ENNReal.ofReal (fam.Cmass * (4 * ((2 : ℝ) ^ (5 * n)) ^ 2) * Vbox2) *
            ∫⁻ M in box k' 3 b', ∫⁻ x : E 3, ENNReal.ofReal (g M x - min (g M x) M_tr) ∂volume ∂volume) +
        ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
          ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, Ψ_low (shearM M c) ∂volume ∂volume :=
        mul_add _ _ _
    _ ≤ ENNReal.ofReal (C_swap2 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) +
        ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
          (ENNReal.ofReal ((2 * b') ^ k') * ∫⁻ A in box (k' + 1) 2 b, Ψ_low A ∂volume) := by
        refine add_le_add hSwap_err (mul_le_mul_right ?_ _)
        rw [← hΨ_low_box]; exact lintegral_shearM_le_box (b := b) hb' hΨ_low_m
    _ ≤ ENNReal.ofReal (C_swap2 * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) +
        ENNReal.ofReal (C_coarse * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
        refine add_le_add le_rfl ?_
        refine (mul_le_mul_right (mul_le_mul_right hCoarse_A _) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [C_coarse]; ring
    _ = ENNReal.ofReal ((C_swap2 + C_coarse) * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

set_option maxHeartbeats 600000 in
/-- Step 4b+4c (High frequencies `{‖ξ‖ ≥ 2^(5*n)}`): intermediate (`5*n ≤ k < H*n`) and ultra-high
(`k = H*n + d`) annuli via `lintegral_annulus_liftC_le` and `trunc_bound_25`. -/
lemma high_freq_bound_9b {k' : ℕ} {s : ℝ} (hs3 : 3 < s)
    {K : Set (Z (k' + 1) 2)} (fam : SingletonFamily (k' + 1) s K)
    {S : Set (Mat (k' + 1) 2 × Z (k' + 1) 2)} (hS : MeasurableSet S)
    {j_exp ε : ℝ} (hj5 : 5 < j_exp) (hj8 : j_exp < 8) (hε0 : 0 < ε) (hε_small : ε < 1 / 20)
    {H L n : ℕ} (hH5 : 5 ≤ H) (hHL : H ≤ L) (hLs : (2 * (H : ℝ)) ≤ (L : ℝ) * (s - 3)) (hn1 : 1 ≤ n)
    {C_rec C_25 C_out N_K : ℝ} (hCrec : 1 ≤ C_rec) (hC_25 : 0 < C_25)
    (hC_out : 0 < C_out) (hN_K : 0 < N_K)
    {g : Mat k' 3 → E 3 → ℝ} (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ M x, 0 ≤ g M x)
    {Q_top P_top : ℕ → ℝ}
    (hQP_nn : ∀ i ≤ L * n, 0 ≤ Q_top i ∧ 0 ≤ P_top i ∧ P_top i ≤ fam.Cmass)
    (hP_bd : ∀ A ∈ box (k' + 1) 2 fam.b, ∀ i ≤ L * n, ∀ r_out,
      ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A) (outputCube i r_out) ≤ ENNReal.ofReal (P_top i))
    (hOut : ∀ (ν : Measure (E 2)) [IsFiniteMeasure ν] (i : ℕ) {P : ℝ},
      0 ≤ P → (∀ r_out, ν (outputCube i r_out) ≤ ENNReal.ofReal P) →
      ∫⁻ ξ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (i + 1)),
        ENNReal.ofReal (‖charFun ν ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (C_out * (ν univ).toReal * ((2 : ℝ) ^ i) ^ 2 * P))
    (hT25_all : ∀ k₀, 5 * n ≤ k₀ → k₀ ≤ H * n →
      let r : ℝ := (2 : ℝ)⁻¹ ^ n
      let M_tr : ℝ := r ^ (-(20 : ℝ))
      let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
      let ν_h : Mat k' 3 → Measure (E 3) := fun M ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (min (g M x) M_tr))
      let C_K : ℝ := max 1 N_K
      let G_j5 : ℝ := 1 / (1 - (2 : ℝ) ^ (-(j_exp - 5)))
      let tk₀ : ℝ := (2 : ℝ)⁻¹ ^ k₀
      ENNReal.ofReal (P_top k₀) *
        ∫⁻ M in box k' 3 (fam.b + fam.b ^ 2), ∫⁻ η in {η : E 3 | tk₀⁻¹ ≤ ‖η‖},
          ENNReal.ofReal (‖charFun (ν_h M) η‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (C_25 * (μ' univ).toReal *
          ((C_K * C_rec * r ^ (-3 * ε)) * G_j5 * tk₀ ^ 2 + P_top k₀ * ((2 : ℝ)⁻¹ ^ (L * n)) ^ (s - 3)))) :
    let b : ℝ := fam.b
    let b' : ℝ := b + b ^ 2
    let r : ℝ := (2 : ℝ)⁻¹ ^ n
    let C_diam : ℝ := (2 + b * ((k' + 1 : ℕ) : ℝ)) * (2 : ℝ) + 1
    let σ_r : ℝ := C_diam * r
    let M_tr : ℝ := r ^ (-(20 : ℝ))
    let t_H : ℝ := (2 : ℝ)⁻¹ ^ (H * n)
    let C_K : ℝ := max 1 N_K
    let G_j5 : ℝ := 1 / (1 - (2 : ℝ) ^ (-(j_exp - 5)))
    let G_half : ℝ := 1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    let C_inter : ℝ := Real.sqrt ((2 * b * Real.sqrt 2 * C_out * (2 * b') ^ k') * (C_25 * (C_K * G_j5 + fam.Cmass)))
    let C_mid : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) * C_inter * G_half
    let C_uh : ℝ := (2 * Real.pi) ^ (-(2 : ℝ)) * 8 * C_inter
    let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
    let ν_h : Mat k' 3 → Measure (E 3) := fun M ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (min (g M x) M_tr))
    let ν'_A : Mat (k' + 1) 2 → Measure (E 2) := fun A ↦ ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)
    let Δ_mult : E 2 → E 2 → ℝ := fun c ξ ↦
      |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)|
    ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
      ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ∫⁻ ξ in {ξ : E 2 | ‖ξ‖ < (2 : ℝ) ^ (5 * n)}ᶜ,
          ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume ∂volume ≤
    ENNReal.ofReal ((C_mid + C_uh) * Real.sqrt C_rec * (μ' univ).toReal * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
  letI : IsSFiniteKernel fam.σ := fam.hSFin
  haveI := isFiniteMeasure_jointLaw fam
  intro b b' r C_diam σ_r M_tr t_H C_K G_j5 G_half C_inter C_mid C_uh μ' ν_h ν'_A Δ_mult
  have hb : 0 < b := fam.hb
  have hb' : 0 < b' := by dsimp [b']; positivity
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hC_diam1 : 1 ≤ C_diam := by dsimp [C_diam]; linarith [mul_nonneg hb.le (Nat.cast_nonneg (k' + 1))]
  have hM_tr : 0 < M_tr := by positivity
  set N₀ : ℕ := H * n
  have ht_H_pos : 0 < t_H := by positivity
  have ht_H_le_r : t_H ≤ r := pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_mul_of_pos_left n (by omega))
  have hq_j5 : (2 : ℝ) ^ (-(j_exp - 5)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hG_j5 : 0 < G_j5 := div_pos zero_lt_one (sub_pos.mpr hq_j5)
  have hG_half : 0 < G_half := div_pos zero_lt_one (sub_pos.mpr hq_half)
  have hCmass0 : 0 < fam.Cmass := fam.hCmass
  have hC_K_pos : 0 < C_K := lt_of_lt_of_le zero_lt_one (le_max_left 1 N_K)
  have hC_inter_nn : 0 ≤ C_inter := Real.sqrt_nonneg _
  have hC_mid_nn : 0 ≤ C_mid := by dsimp [C_mid]; positivity
  have hC_uh_nn : 0 ≤ C_uh := by dsimp [C_uh]; positivity
  haveI : IsFiniteMeasure μ' := ⟨by
    dsimp [μ']
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  haveI : ∀ A, IsFiniteMeasure ((fam.σ A).restrict (Prod.mk A ⁻¹' S)) := fun A ↦ ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans_lt ((fam.hmass A).trans_lt ENNReal.ofReal_lt_top)⟩
  haveI : ∀ A, IsFiniteMeasure (ν'_A A) := fun A ↦ Measure.isFiniteMeasure_map _ _
  set m_tot : ℝ := (μ' univ).toReal
  have hm_tot_nn : 0 ≤ m_tot := ENNReal.toReal_nonneg
  have hν'_zero : ∀ A, A ∉ box (k' + 1) 2 b → ν'_A A = 0 := fun A hA ↦ by
    dsimp [ν'_A]; rw [fam.hzero A hA, Measure.restrict_zero, Measure.map_zero]
  have hboxM_meas : MeasurableSet (box k' 3 b') := by
    have hEq : box k' 3 b' = ⋂ (i : Fin 3) (j : Fin k'), {M : Mat k' 3 | |M i j| ≤ b'} := by ext M; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const).measurableSet
  have hboxA_meas : MeasurableSet (box (k' + 1) 2 b) := by
    have hEq : box (k' + 1) 2 b = ⋂ (i : Fin 2) (j : Fin (k' + 1)), {A : Mat (k' + 1) 2 | |A i j| ≤ b} := by
      ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const).measurableSet
  have hbox2_m : MeasurableSet {c : E 2 | ∀ i : Fin 2, |c i| ≤ b} := by
    have hEq : {c : E 2 | ∀ i : Fin 2, |c i| ≤ b} = ⋂ i : Fin 2, {c : E 2 | |c i| ≤ b} := by ext c; simp
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)) continuous_const).measurableSet
  have hν'_int_mass : ∫⁻ A in box (k' + 1) 2 b, ν'_A A univ ∂volume = μ' univ := by
    have hEq_all : ∫⁻ A : Mat (k' + 1) 2, ν'_A A univ ∂volume = μ' univ := by
      have hEq : (fun A : Mat (k' + 1) 2 ↦ ν'_A A univ) = fun A ↦ fam.σ A (Prod.mk A ⁻¹' S) := by
        ext A; dsimp [ν'_A]
        have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      rw [hEq]; dsimp [μ']
      rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, jointLaw, Measure.compProd_apply hS]
    rw [← hEq_all, ← lintegral_indicator hboxA_meas]
    refine lintegral_congr fun A ↦ ?_
    by_cases hA : A ∈ box (k' + 1) 2 b
    · rw [indicator_of_mem hA]
    · rw [indicator_of_notMem hA, hν'_zero A hA, Measure.coe_zero, Pi.zero_apply]
  have hcf_nh_meas : Measurable fun q : Mat k' 3 × E 3 ↦ ‖charFun (ν_h q.1) q.2‖ :=
    meas_charFun_nh_9b hg_meas hg_nn hM_tr
  have hcf_out_meas : Measurable fun p : Mat (k' + 1) 2 × E 2 ↦ ‖charFun (ν'_A p.1) p.2‖ :=
    meas_charFun_out_9b fam hS
  have hlift_joint_m := meas_liftC_9b
  have hΔ_meas := meas_Delta_9b σ_r t_H
  let Ann : ℕ → Set (E 2) := fun k ↦ {ξ : E 2 | (2 : ℝ) ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1)}
  have hAnn_m : ∀ k, MeasurableSet (Ann k) := fun k ↦
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  -- 1. Single-annulus Cauchy-Schwarz bound for any `k ≥ 5 * n`:
  have hHigh_ann : ∀ k : ℕ, 5 * n ≤ k →
      ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖)
          ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (C_inter * Real.sqrt C_rec * m_tot * r ^ (-(3 * ε / 2)) *
        Real.sqrt ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (min k N₀)) ^ 2)) := by
    intro k hk5
    set k₀ : ℕ := min k N₀
    have hk₀_ge : 5 * n ≤ k₀ := le_min hk5 (Nat.mul_le_mul_right n hH5)
    have hk₀_leN : k₀ ≤ N₀ := min_le_right k N₀
    have hk₀_lek : k₀ ≤ k := min_le_left k N₀
    have hk₀_leL : k₀ ≤ L * n := hk₀_leN.trans (Nat.mul_le_mul_right n hHL)
    let μ3 := ((volume.restrict (box k' 3 b')).prod (volume.restrict {c : E 2 | ∀ i : Fin 2, |c i| ≤ b})).prod
      (volume.restrict (Ann k))
    have hf1_m : Measurable fun p : (Mat k' 3 × E 2) × E 2 ↦ ‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ := by
      have h := hcf_nh_meas.comp meas_liftC_prod_9b; exact h
    have hf2_m : Measurable fun p : (Mat k' 3 × E 2) × E 2 ↦ ‖charFun (ν'_A (shearM p.1.1 p.1.2)) p.2‖ := by
      have h := hcf_out_meas.comp meas_shearM_prod_9b; exact h
    have hOut_k : ∫⁻ p : (Mat k' 3 × E 2) × E 2,
        ENNReal.ofReal (‖charFun (ν'_A (shearM p.1.1 p.1.2)) p.2‖ ^ 2) ∂μ3 ≤
        ENNReal.ofReal ((2 * b') ^ k' * C_out * m_tot * ((2 : ℝ) ^ k) ^ 2 * P_top k₀) := by
      have hm_o2 : Measurable fun p : (Mat k' 3 × E 2) × E 2 ↦
          ENNReal.ofReal (‖charFun (ν'_A (shearM p.1.1 p.1.2)) p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (hf2_m.pow_const 2)
      have hm_o2_in : Measurable fun p : Mat k' 3 × E 2 ↦
          ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν'_A (shearM p.1 p.2)) ξ‖ ^ 2) ∂volume :=
        hm_o2.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict (Ann k))
      dsimp only [μ3]
      rw [lintegral_prod _ hm_o2.aemeasurable, lintegral_prod _ hm_o2_in.aemeasurable]
      let Ψ_k : Mat (k' + 1) 2 → ℝ≥0∞ := fun A ↦
        ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν'_A A) ξ‖ ^ 2) ∂volume
      have hΨ_k_m : Measurable Ψ_k :=
        Measurable.lintegral_prod_right (ENNReal.measurable_ofReal.comp (hcf_out_meas.pow_const 2))
      have hΨ_k_box : ∫⁻ A : Mat (k' + 1) 2, Ψ_k A ∂volume = ∫⁻ A in box (k' + 1) 2 b, Ψ_k A ∂volume := by
        rw [← lintegral_indicator hboxA_meas]
        refine lintegral_congr fun A ↦ ?_
        by_cases hA : A ∈ box (k' + 1) 2 b
        · rw [indicator_of_mem hA]
        · rw [indicator_of_notMem hA]; dsimp [Ψ_k]
          have h0 : ∀ ξ : E 2, charFun (ν'_A A) ξ = 0 := fun ξ ↦ by
            rw [hν'_zero A hA, charFun_apply, integral_zero_measure]
          simp [h0]
      refine (lintegral_shearM_le_box (b := b) hb' hΨ_k_m).trans ?_
      rw [hΨ_k_box]
      have hA_le : ∀ A ∈ box (k' + 1) 2 b, Ψ_k A ≤ ENNReal.ofReal (C_out * ((2 : ℝ) ^ k) ^ 2 * P_top k₀) * ν'_A A univ := by
        intro A hA
        have hsub : Ann k ⊆ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (k + 1)) := fun ξ hξ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hξ.2
        have hP_k : ∀ r_out, ν'_A A (outputCube k r_out) ≤ ENNReal.ofReal (P_top k₀) := fun r_out ↦ by
          by_cases hne : (outputCube k r_out).Nonempty
          · obtain ⟨y, hy⟩ := hne
            have hcube_sub : outputCube k r_out ⊆ outputCube k₀ (outputCell k₀ y) := by
              rw [show r_out = outputCell k y from hy.symm]
              exact outputCube_subset_outputCube_of_le hk₀_lek y
            exact (measure_mono hcube_sub).trans (hP_bd A hA k₀ hk₀_leL (outputCell k₀ y))
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
        have ho := hOut (ν'_A A) k (hQP_nn k₀ hk₀_leL).2.1 hP_k
        refine (lintegral_mono_set hsub).trans (ho.trans (le_of_eq ?_))
        conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top (ν'_A A) univ)]
        rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hQP_nn k₀ hk₀_leL).2.1)]
        congr 1; ring
      calc ENNReal.ofReal ((2 * b') ^ k') * ∫⁻ A in box (k' + 1) 2 b, Ψ_k A ∂volume
          ≤ ENNReal.ofReal ((2 * b') ^ k') *
              ∫⁻ A in box (k' + 1) 2 b, ENNReal.ofReal (C_out * ((2 : ℝ) ^ k) ^ 2 * P_top k₀) * ν'_A A univ ∂volume :=
            mul_le_mul_right (setLIntegral_mono' hboxA_meas hA_le) _
        _ = ENNReal.ofReal ((2 * b') ^ k') * (ENNReal.ofReal (C_out * ((2 : ℝ) ^ k) ^ 2 * P_top k₀) * μ' univ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hν'_int_mass]
        _ = ENNReal.ofReal ((2 * b') ^ k' * C_out * m_tot * ((2 : ℝ) ^ k) ^ 2 * P_top k₀) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ' univ),
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hQP_nn k₀ hk₀_leL).2.1),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [m_tot]; ring
    set tk₀ : ℝ := (2 : ℝ)⁻¹ ^ k₀
    have htk₀_inv : tk₀⁻¹ = (2 : ℝ) ^ k₀ := by dsimp [tk₀]; rw [inv_pow, inv_inv]
    have hSrc_k :
        ENNReal.ofReal (P_top k₀) *
          ∫⁻ p : (Mat k' 3 × E 2) × E 2, ENNReal.ofReal (‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ ^ 2) ∂μ3 ≤
        ENNReal.ofReal (2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k *
          (C_25 * (C_K * G_j5 + fam.Cmass) * C_rec * r ^ (-3 * ε) * m_tot * tk₀ ^ 2)) := by
      have hswap_M : ∫⁻ p : (Mat k' 3 × E 2) × E 2,
          ENNReal.ofReal (‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ ^ 2) ∂μ3 ≤
          ENNReal.ofReal (2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k) *
            ∫⁻ M in box k' 3 b', ∫⁻ η in {η : E 3 | tk₀⁻¹ ≤ ‖η‖},
              ENNReal.ofReal (‖charFun (ν_h M) η‖ ^ 2) ∂volume ∂volume := by
        have hm_s1 : Measurable fun p : (Mat k' 3 × E 2) × E 2 ↦
            ENNReal.ofReal (‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ ^ 2) :=
          ENNReal.measurable_ofReal.comp (hf1_m.pow_const 2)
        have hm_s1_in : Measurable fun p : Mat k' 3 × E 2 ↦
            ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h p.1) (liftC p.2 ξ)‖ ^ 2) ∂volume :=
          hm_s1.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict (Ann k))
        dsimp only [μ3]
        rw [lintegral_prod _ hm_s1.aemeasurable, lintegral_prod _ hm_s1_in.aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hboxM_meas fun M _ ↦ ?_
        have hF_m : Measurable fun η : E 3 ↦ ENNReal.ofReal (‖charFun (ν_h M) η‖ ^ 2) :=
          ENNReal.measurable_ofReal.comp ((hcf_nh_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2)
        have hF2 : Measurable (Function.uncurry fun c ξ : E 2 ↦ ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ ^ 2)) :=
          hF_m.comp hlift_joint_m
        rw [lintegral_lintegral_swap hF2.aemeasurable]
        refine (lintegral_annulus_liftC_le hb k hF_m).trans (mul_le_mul_right ?_ _)
        refine lintegral_mono_set fun η hη ↦ ?_
        rw [htk₀_inv]
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk₀_lek).trans hη
      refine (mul_le_mul_right hswap_M _).trans ?_
      rw [mul_left_comm]
      have h25 := hT25_all k₀ hk₀_ge hk₀_leN
      refine (mul_le_mul_right h25 _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htail_le : ((2 : ℝ)⁻¹ ^ (L * n)) ^ (s - 3) ≤ tk₀ ^ 2 := by
        have h1 : ((2 : ℝ)⁻¹ ^ (L * n)) ^ (s - 3) = r ^ ((L : ℝ) * (s - 3)) := by
          dsimp [r]; rw [mul_comm L n, pow_mul, ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ n) L, ← Real.rpow_mul hr_pos.le]
        have h2 : t_H ^ 2 = r ^ (2 * (H : ℝ)) := by
          dsimp [t_H, r, N₀]
          rw [mul_comm H n, pow_mul, ← pow_mul, ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ n) (H * 2)]
          congr 1; push_cast; ring
        have h3 : t_H ≤ tk₀ := pow_le_pow_of_le_one (by positivity) (by norm_num) hk₀_leN
        calc ((2 : ℝ)⁻¹ ^ (L * n)) ^ (s - 3) = r ^ ((L : ℝ) * (s - 3)) := h1
          _ ≤ r ^ (2 * (H : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hLs
          _ = t_H ^ 2 := h2.symm
          _ ≤ tk₀ ^ 2 := pow_le_pow_left₀ ht_H_pos.le h3 2
      have hP_le : P_top k₀ ≤ fam.Cmass * C_rec * r ^ (-3 * ε) := by
        have hr_ge1 : 1 ≤ r ^ (-3 * ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos hr_le1 (by linarith)
        have hcr : 1 ≤ C_rec * r ^ (-3 * ε) := by nlinarith
        calc P_top k₀ ≤ fam.Cmass := (hQP_nn k₀ hk₀_leL).2.2
          _ ≤ fam.Cmass * (C_rec * r ^ (-3 * ε)) := le_mul_of_one_le_right fam.hCmass.le hcr
          _ = fam.Cmass * C_rec * r ^ (-3 * ε) := by ring
      have hcomb : C_K * C_rec * r ^ (-3 * ε) * G_j5 * tk₀ ^ 2 + P_top k₀ * ((2 : ℝ)⁻¹ ^ (L * n)) ^ (s - 3) ≤
          (C_K * G_j5 + fam.Cmass) * C_rec * r ^ (-3 * ε) * tk₀ ^ 2 := by
        have hterm2 : P_top k₀ * ((2 : ℝ)⁻¹ ^ (L * n)) ^ (s - 3) ≤ fam.Cmass * C_rec * r ^ (-3 * ε) * tk₀ ^ 2 :=
          mul_le_mul hP_le htail_le (by positivity) (by positivity)
        linarith
      calc C_25 * m_tot * (C_K * C_rec * r ^ (-3 * ε) * G_j5 * tk₀ ^ 2 + P_top k₀ * ((2 : ℝ)⁻¹ ^ (L * n)) ^ (s - 3))
          ≤ C_25 * m_tot * ((C_K * G_j5 + fam.Cmass) * C_rec * r ^ (-3 * ε) * tk₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = C_25 * (C_K * G_j5 + fam.Cmass) * C_rec * r ^ (-3 * ε) * m_tot * tk₀ ^ 2 := by ring
    by_cases hPk0 : P_top k₀ = 0
    · have hzero : ∫⁻ p : (Mat k' 3 × E 2) × E 2,
          ENNReal.ofReal (‖charFun (ν'_A (shearM p.1.1 p.1.2)) p.2‖ ^ 2) ∂μ3 = 0 :=
        le_antisymm (by simpa [hPk0] using hOut_k) zero_le
      have hae0 := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (hf2_m.pow_const 2))).mp hzero
      have hprod0 : ∫⁻ p : (Mat k' 3 × E 2) × E 2,
          ENNReal.ofReal (‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ *
            ‖charFun (ν'_A (shearM p.1.1 p.1.2)) p.2‖) ∂μ3 = 0 := by
        refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (hf1_m.mul hf2_m))).mpr ?_
        filter_upwards [hae0] with p hp
        have hsq0 : ‖charFun (ν'_A (shearM p.1.1 p.1.2)) p.2‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hp
        have hnorm0 : ‖charFun (ν'_A (shearM p.1.1 p.1.2)) p.2‖ = 0 := by nlinarith [norm_nonneg (charFun (ν'_A (shearM p.1.1 p.1.2)) p.2)]
        simp [hnorm0]
      have hm_pr : Measurable fun p : (Mat k' 3 × E 2) × E 2 ↦
          ENNReal.ofReal (‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ * ‖charFun (ν'_A (shearM p.1.1 p.1.2)) p.2‖) :=
        ENNReal.measurable_ofReal.comp (hf1_m.mul hf2_m)
      have hm_pr_in : Measurable fun p : Mat k' 3 × E 2 ↦
          ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h p.1) (liftC p.2 ξ)‖ * ‖charFun (ν'_A (shearM p.1 p.2)) ξ‖) ∂volume :=
        hm_pr.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict (Ann k))
      dsimp only [μ3] at hprod0
      rw [lintegral_prod _ hm_pr.aemeasurable, lintegral_prod _ hm_pr_in.aemeasurable] at hprod0
      rw [hprod0]; exact zero_le
    · have hPk_pos : 0 < P_top k₀ := lt_of_le_of_ne (hQP_nn k₀ hk₀_leL).2.1 (Ne.symm hPk0)
      have hSrc_div : ∫⁻ p : (Mat k' 3 × E 2) × E 2,
          ENNReal.ofReal (‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ ^ 2) ∂μ3 ≤
          ENNReal.ofReal ((2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k *
            (C_25 * (C_K * G_j5 + fam.Cmass) * C_rec * r ^ (-3 * ε) * m_tot * tk₀ ^ 2)) / P_top k₀) := by
        have hmul_inv : ENNReal.ofReal (P_top k₀)⁻¹ * ENNReal.ofReal (P_top k₀) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hPk_pos.ne', ENNReal.ofReal_one]
        calc ∫⁻ p, ENNReal.ofReal (‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ ^ 2) ∂μ3
            = ENNReal.ofReal (P_top k₀)⁻¹ * (ENNReal.ofReal (P_top k₀) *
                ∫⁻ p, ENNReal.ofReal (‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ ^ 2) ∂μ3) := by
              rw [← mul_assoc, hmul_inv, one_mul]
          _ ≤ ENNReal.ofReal (P_top k₀)⁻¹ * ENNReal.ofReal (2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k *
                (C_25 * (C_K * G_j5 + fam.Cmass) * C_rec * r ^ (-3 * ε) * m_tot * tk₀ ^ 2)) :=
              mul_le_mul_right hSrc_k _
          _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
      have hcs := lintegral_mul_le_sqrt_mul_sqrt_9b hf1_m hf2_m (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
        (by positivity) (by positivity) hSrc_div hOut_k
      have hm_pr : Measurable fun p : (Mat k' 3 × E 2) × E 2 ↦
          ENNReal.ofReal (‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ * ‖charFun (ν'_A (shearM p.1.1 p.1.2)) p.2‖) :=
        ENNReal.measurable_ofReal.comp (hf1_m.mul hf2_m)
      have hm_pr_in : Measurable fun p : Mat k' 3 × E 2 ↦
          ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h p.1) (liftC p.2 ξ)‖ * ‖charFun (ν'_A (shearM p.1 p.2)) ξ‖) ∂volume :=
        hm_pr.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict (Ann k))
      dsimp only [μ3] at hcs
      rw [lintegral_prod _ hm_pr.aemeasurable, lintegral_prod _ hm_pr_in.aemeasurable] at hcs
      refine hcs.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      have hsimp : (2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k *
            (C_25 * (C_K * G_j5 + fam.Cmass) * C_rec * r ^ (-3 * ε) * m_tot * tk₀ ^ 2)) / P_top k₀ *
          ((2 * b') ^ k' * C_out * m_tot * ((2 : ℝ) ^ k) ^ 2 * P_top k₀) =
          ((2 * b * Real.sqrt 2 * C_out * (2 * b') ^ k') * (C_25 * (C_K * G_j5 + fam.Cmass))) *
            C_rec * m_tot ^ 2 * r ^ (-3 * ε) * ((2 : ℝ) ^ k * tk₀ ^ 2) := by
        have h2k : (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ k := by
          rw [inv_pow, sq, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        have hPne : P_top k₀ ≠ 0 := hPk_pos.ne'
        calc _ = ((2 * b * Real.sqrt 2 * C_out * (2 * b') ^ k') * (C_25 * (C_K * G_j5 + fam.Cmass))) *
                C_rec * m_tot ^ 2 * r ^ (-3 * ε) * (((2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k) ^ 2) * tk₀ ^ 2) := by
              field_simp [hPne]
          _ = _ := by rw [h2k]
      rw [hsimp,
        Real.sqrt_mul (by positivity) ((2 : ℝ) ^ k * tk₀ ^ 2),
        Real.sqrt_mul (by positivity) (r ^ (-3 * ε)),
        Real.sqrt_mul (by positivity) (m_tot ^ 2),
        Real.sqrt_mul (by positivity) C_rec,
        Real.sqrt_sq hm_tot_nn]
      have hr_sq : Real.sqrt (r ^ (-3 * ε)) = r ^ (-(3 * ε / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le]; congr 1; ring
      rw [hr_sq]
  -- 2. Split `{‖ξ‖ ≥ 2^(5*n)}` into `5*n ≤ k < N₀` and `k = N₀ + d`:
  have hHigh_sub : {ξ : E 2 | ‖ξ‖ < (2 : ℝ) ^ (5 * n)}ᶜ ⊆ ⋃ d : ℕ, Ann (5 * n + d) := by
    intro ξ hξ
    have hge : (2 : ℝ) ^ (5 * n) ≤ ‖ξ‖ := not_lt.mp hξ
    have hex : ∃ m : ℕ, ‖ξ‖ < (2 : ℝ) ^ m := by
      obtain ⟨m, hm⟩ := exists_nat_gt ‖ξ‖
      exact ⟨m, hm.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
    let m := Nat.find hex
    have hm_lt : ‖ξ‖ < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_gt : 5 * n < m := by
      by_contra hle; push Not at hle
      have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (5 * n) := pow_le_pow_right₀ (by norm_num) hle
      linarith
    refine mem_iUnion.mpr ⟨m - 1 - 5 * n, ?_, ?_⟩
    · have hnot : ¬ (‖ξ‖ < (2 : ℝ) ^ (m - 1)) := Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one)
      rw [show 5 * n + (m - 1 - 5 * n) = m - 1 by omega]; exact not_lt.mp hnot
    · rw [show 5 * n + (m - 1 - 5 * n) + 1 = m by omega]; exact hm_lt
  have hm_int_k : ∀ k : ℕ, Measurable fun M : Mat k' 3 ↦
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
          Δ_mult c ξ) ∂volume ∂volume := fun k ↦ by
    have h1m : Measurable fun p : (Mat k' 3 × E 2) × E 2 ↦ ‖charFun (ν_h p.1.1) (liftC p.1.2 p.2)‖ := by
      have h := hcf_nh_meas.comp meas_liftC_prod_9b; exact h
    have h2m : Measurable fun p : (Mat k' 3 × E 2) × E 2 ↦ ‖charFun (ν'_A (shearM p.1.1 p.1.2)) p.2‖ := by
      have h := hcf_out_meas.comp meas_shearM_prod_9b; exact h
    have h3m : Measurable fun p : (Mat k' 3 × E 2) × E 2 ↦ Δ_mult p.1.2 p.2 :=
      meas_Delta_prod_9b σ_r t_H
    have hm_in : Measurable fun p : Mat k' 3 × E 2 ↦
        ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h p.1) (liftC p.2 ξ)‖ * ‖charFun (ν'_A (shearM p.1 p.2)) ξ‖ *
          Δ_mult p.2 ξ) ∂volume :=
      Measurable.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict (Ann k))
        (ENNReal.measurable_ofReal.comp ((h1m.mul h2m).mul h3m))
    exact hm_in.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict {c : E 2 | ∀ i : Fin 2, |c i| ≤ b})
  have hsplit_high :
      ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ∫⁻ ξ in {ξ : E 2 | ‖ξ‖ < (2 : ℝ) ^ (5 * n)}ᶜ,
          ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume ∂volume ≤
      (∑ k ∈ Finset.Ico (5 * n) N₀,
        ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume ∂volume) +
      (∑' d : ℕ,
        ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ in Ann (N₀ + d), ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume ∂volume) := by
    have htsum_le :
        ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ in {ξ : E 2 | ‖ξ‖ < (2 : ℝ) ^ (5 * n)}ᶜ,
            ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
              Δ_mult c ξ) ∂volume ∂volume ∂volume ≤
        ∑' d : ℕ, ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ in Ann (5 * n + d), ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume ∂volume := by
      calc _ ≤ ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
              ∑' d : ℕ, ∫⁻ ξ in Ann (5 * n + d), ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ *
                ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ) ∂volume ∂volume ∂volume :=
            lintegral_mono fun M ↦ lintegral_mono fun c ↦ (lintegral_mono_set hHigh_sub).trans (lintegral_iUnion_le _ _)
        _ = ∫⁻ M in box k' 3 b', ∑' d : ℕ, ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
              ∫⁻ ξ in Ann (5 * n + d), ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ *
                ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ) ∂volume ∂volume ∂volume := by
            congr 1; ext M
            exact lintegral_tsum fun d ↦ (Measurable.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict (Ann (5 * n + d)))
              (ENNReal.measurable_ofReal.comp
                (((hcf_nh_meas.comp (measurable_const.prodMk hlift_joint_m)).mul
                  (hcf_out_meas.comp ((continuous_shearM.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))).mul
                  hΔ_meas))).aemeasurable
        _ = _ := lintegral_tsum fun d ↦ (hm_int_k (5 * n + d)).aemeasurable
    refine htsum_le.trans (le_of_eq ?_)
    rw [ennreal_tsum_split_9b _ (N₀ - 5 * n)]
    have hN0_ge : 5 * n ≤ N₀ := Nat.mul_le_mul_right n hH5
    congr 1
    · refine Finset.sum_nbij (fun d ↦ 5 * n + d) (fun d hd ↦ ?_) (fun d₁ _ d₂ _ h ↦ by dsimp only at h; omega)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hd; rw [Finset.mem_Ico]; omega
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k - 5 * n, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · exact tsum_congr fun d ↦ by congr 1; ext M; congr 1; ext c; congr 1; rw [show 5 * n + (N₀ - 5 * n + d) = N₀ + d by omega]
  -- 3. Intermediate sum (`5*n ≤ k < N₀`):
  have hMid_sum :
      ∑ k ∈ Finset.Ico (5 * n) N₀,
        ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (C_inter * G_half * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
    have hterm : ∀ k ∈ Finset.Ico (5 * n) N₀,
        ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume ∂volume ≤
        ENNReal.ofReal (C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k - 5 * n)) := by
      intro k hk
      have hk5 : 5 * n ≤ k := (Finset.mem_Ico.mp hk).1
      have hkN : k < N₀ := (Finset.mem_Ico.mp hk).2
      have hdrop : ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
            ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
              Δ_mult c ξ) ∂volume ∂volume ∂volume ≤
          ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
            ∫⁻ ξ in Ann k, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖)
              ∂volume ∂volume ∂volume := by
        refine lintegral_mono fun M ↦ lintegral_mono fun c ↦ lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal ?_
        have hΔ1 : Δ_mult c ξ ≤ 1 := by
          dsimp [Δ_mult]
          have hneg1 : -(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2 = -(σ_r ^ 2 * ‖ξ‖ ^ 2 / 2) := by ring
          have hneg2 : -(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2 = -(t_H ^ 2 * ‖liftC c ξ‖ ^ 2 / 2) := by ring
          rw [hneg1, hneg2]
          exact (abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)).trans (min_le_left _ _)
        exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hΔ1
      refine hdrop.trans ((hHigh_ann k hk5).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [min_eq_left hkN.le]
      have hsqrt_k : Real.sqrt ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ 2) = r ^ ((5 : ℝ) / 2) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k - 5 * n) := by
        have h1 : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ 2 = (2 : ℝ)⁻¹ ^ k := by
          rw [sq, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
        rw [h1]
        conv_lhs => rw [show k = 5 * n + (k - 5 * n) by omega]
        rw [pow_add, Real.sqrt_mul (by positivity)]
        congr 1
        · dsimp [r]; rw [mul_comm 5 n, pow_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ n) 5,
            ← Real.rpow_mul hr_pos.le]; congr 1; norm_num
        · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ)⁻¹) (k - 5 * n), ← Real.rpow_mul (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) (k - 5 * n), ← Real.rpow_mul (by norm_num)]
          congr 1; ring
      have hr_exp : r ^ (-(3 * ε / 2)) * r ^ ((5 : ℝ) / 2) ≤ r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by
        rw [← Real.rpow_add hr_pos]
        exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
      rw [hsqrt_k]
      calc C_inter * Real.sqrt C_rec * m_tot * r ^ (-(3 * ε / 2)) *
            (r ^ ((5 : ℝ) / 2) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k - 5 * n))
          = C_inter * Real.sqrt C_rec * m_tot * (r ^ (-(3 * ε / 2)) * r ^ ((5 : ℝ) / 2)) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k - 5 * n) := by ring
        _ ≤ _ := by gcongr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity), ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have hsum_le : ∑ k ∈ Finset.Ico (5 * n) N₀, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k - 5 * n) ≤ G_half := by
      have hN0_ge : 5 * n ≤ N₀ := Nat.mul_le_mul_right n hH5
      have hshift : ∑ k ∈ Finset.Ico (5 * n) N₀, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k - 5 * n) =
          ∑ d ∈ Finset.range (N₀ - 5 * n), ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ d := by
        refine Finset.sum_nbij (fun k ↦ k - 5 * n) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp only at h; omega
        · simp only [Finset.mem_coe, Finset.mem_range] at hd
          exact ⟨5 * n + d, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      rw [hshift]
      have hgeom := (summable_geometric_of_lt_one (by positivity) hq_half).sum_le_tsum
        (Finset.range (N₀ - 5 * n)) (fun d _ ↦ pow_nonneg (by positivity) d)
      rwa [tsum_geometric_of_lt_one (by positivity) hq_half, ← one_div] at hgeom
    calc C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) *
          ∑ k ∈ Finset.Ico (5 * n) N₀, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k - 5 * n)
        ≤ C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) * G_half :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := by ring
  -- 4. Ultra-high sum (`k = N₀ + d`):
  have hUH_sum :
      ∑' d : ℕ,
        ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ in Ann (N₀ + d), ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (8 * C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
    have hterm_d : ∀ d : ℕ,
        ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ in Ann (N₀ + d), ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume ∂volume ≤
        ENNReal.ofReal (4 * C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) *
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) := by
      intro d
      have hΔ_uh : ∀ c, (∀ i : Fin 2, |c i| ≤ b) → ∀ ξ ∈ Ann (N₀ + d),
          Δ_mult c ξ ≤ 2 * Real.exp (-((4 : ℝ) ^ d) / 2) := by
        intro c hc ξ hξ
        have hξ_ge : (2 : ℝ) ^ (N₀ + d) ≤ ‖ξ‖ := hξ.1
        have h1 : (4 : ℝ) ^ d ≤ t_H ^ 2 * ‖ξ‖ ^ 2 := by
          have hpow : t_H * (2 : ℝ) ^ (N₀ + d) = (2 : ℝ) ^ d := by
            dsimp [t_H]; rw [pow_add, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          have hle : (2 : ℝ) ^ d ≤ t_H * ‖ξ‖ := by
            rw [← hpow]; exact mul_le_mul_of_nonneg_left hξ_ge ht_H_pos.le
          have hsq := pow_le_pow_left₀ (by positivity) hle 2
          rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul] at hsq
          simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
        have h2 : (4 : ℝ) ^ d ≤ σ_r ^ 2 * ‖ξ‖ ^ 2 := by
          have hst : t_H ≤ σ_r := ht_H_le_r.trans (by dsimp [σ_r]; nlinarith)
          exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht_H_pos.le hst 2) (sq_nonneg _))
        have h3 : (4 : ℝ) ^ d ≤ t_H ^ 2 * ‖liftC c ξ‖ ^ 2 :=
          h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ξ) (norm_liftC_bounds_9b hc).1 2) (sq_nonneg _))
        have he1 : Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ Real.exp (-((4 : ℝ) ^ d) / 2) := Real.exp_le_exp.mpr (by linarith)
        have he2 : Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) ≤ Real.exp (-((4 : ℝ) ^ d) / 2) := Real.exp_le_exp.mpr (by linarith)
        dsimp [Δ_mult]
        rw [abs_le]; constructor <;> linarith [Real.exp_nonneg (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2),
          Real.exp_nonneg (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)]
      have hpull :
          ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
            ∫⁻ ξ in Ann (N₀ + d), ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
              Δ_mult c ξ) ∂volume ∂volume ∂volume ≤
          ENNReal.ofReal (2 * Real.exp (-((4 : ℝ) ^ d) / 2)) *
            ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
              ∫⁻ ξ in Ann (N₀ + d), ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖)
                ∂volume ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hboxM_meas fun M _ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hbox2_m fun c hc ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' (hAnn_m (N₀ + d)) fun ξ hξ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc ‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ * Δ_mult c ξ
            ≤ ‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ * (2 * Real.exp (-((4 : ℝ) ^ d) / 2)) :=
              mul_le_mul_of_nonneg_left (hΔ_uh c hc ξ hξ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := by ring
      have h5_le : 5 * n ≤ N₀ + d := (Nat.mul_le_mul_right n hH5).trans (Nat.le_add_right _ _)
      refine hpull.trans ((mul_le_mul_right (hHigh_ann (N₀ + d) h5_le) _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [min_eq_right (Nat.le_add_right _ _)]
      have hsqrt_d : Real.sqrt ((2 : ℝ) ^ (N₀ + d) * ((2 : ℝ)⁻¹ ^ N₀) ^ 2) ≤
          r ^ ((5 : ℝ) / 2) * ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2) := by
        have h1 : (2 : ℝ) ^ (N₀ + d) * ((2 : ℝ)⁻¹ ^ N₀) ^ 2 = t_H * (2 : ℝ) ^ d := by
          dsimp [t_H]; rw [pow_add, sq, inv_pow]; field_simp [show (2 : ℝ) ^ N₀ ≠ 0 by positivity]
        have htH5 : t_H ≤ r ^ 5 := by
          dsimp [t_H, r, N₀]
          rw [← pow_mul, mul_comm n 5]
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.mul_le_mul_right n hH5)
        rw [h1, Real.sqrt_mul ht_H_pos.le, Real.sqrt_eq_rpow ((2 : ℝ) ^ d)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine (Real.sqrt_le_sqrt htH5).trans (le_of_eq ?_)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r 5, ← Real.rpow_mul hr_pos.le]; congr 1; norm_num
      have hr_exp : r ^ (-(3 * ε / 2)) * r ^ ((5 : ℝ) / 2) ≤ r ^ (j_exp / 2 - 2 - 3 * ε / 2) := by
        rw [← Real.rpow_add hr_pos]
        exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
      have hdec := uh_decay_9b d
      calc 2 * Real.exp (-((4 : ℝ) ^ d) / 2) *
            (C_inter * Real.sqrt C_rec * m_tot * r ^ (-(3 * ε / 2)) *
              Real.sqrt ((2 : ℝ) ^ (N₀ + d) * ((2 : ℝ)⁻¹ ^ N₀) ^ 2))
          ≤ 2 * Real.exp (-((4 : ℝ) ^ d) / 2) *
            (C_inter * Real.sqrt C_rec * m_tot * r ^ (-(3 * ε / 2)) *
              (r ^ ((5 : ℝ) / 2) * ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2))) := by gcongr
        _ = C_inter * Real.sqrt C_rec * m_tot * (r ^ (-(3 * ε / 2)) * r ^ ((5 : ℝ) / 2)) *
            (2 * Real.exp (-((4 : ℝ) ^ d) / 2) * ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) * (4 * (2 : ℝ)⁻¹ ^ d) := by gcongr
        _ = 4 * C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2) * (2 : ℝ)⁻¹ ^ d := by ring
    calc ∑' d : ℕ, _
        ≤ ∑' d : ℕ, ENNReal.ofReal (4 * C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) *
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) :=
          tsum_le_tsum hterm_d
      _ = ENNReal.ofReal (4 * C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) *
            ∑' d : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (4 * C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) *
            ENNReal.ofReal (1 / (1 - (2 : ℝ)⁻¹)) :=
          mul_le_mul_right (tsum_ofReal_pow_le (by norm_num) (by norm_num)) _
      _ = ENNReal.ofReal (8 * C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) * _
      ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
          (ENNReal.ofReal (C_inter * G_half * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) +
            ENNReal.ofReal (8 * C_inter * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2))) :=
        mul_le_mul_right (hsplit_high.trans (add_le_add hMid_sum hUH_sum)) _
    _ = ENNReal.ofReal ((C_mid + C_uh) * Real.sqrt C_rec * m_tot * r ^ (j_exp / 2 - 2 - 3 * ε / 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [C_mid, C_uh]; ring

end SingletonRect.MatchHelpers
