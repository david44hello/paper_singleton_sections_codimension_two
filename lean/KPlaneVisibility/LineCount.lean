-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LineFresh

/-!
# Two directions in the horizontal three-space (9.10)

The count of Section 9.5.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-! ### Auxiliary real, geometric and measure-theoretic lemmas -/

private lemma lc_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  nlinarith

private lemma lc_exponent_le_of_rpow_le {h x y : ℝ} (hh : 0 < h) (hh1 : h < 1)
    (hle : h ^ x ≤ h ^ y) : y ≤ x := by
  have hlog : Real.log (h ^ x) ≤ Real.log (h ^ y) :=
    Real.log_le_log (Real.rpow_pos_of_pos hh x) hle
  rw [Real.log_rpow hh, Real.log_rpow hh] at hlog
  have hneg : Real.log h < 0 := Real.log_neg hh hh1
  nlinarith

private lemma lc_continuous_eval {n : ℕ} (i : Fin n) : Continuous (fun x : E n ↦ x i) := by
  fun_prop

private lemma lc_continuous_slope : Continuous (fun p : Mat 3 2 × E 2 ↦ slope p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hentry : ∀ j : Fin 3, Continuous (fun p : Mat 3 2 × E 2 ↦ p.1 i j) := fun j ↦
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have heval : ∀ c : Fin 2, Continuous (fun p : Mat 3 2 × E 2 ↦ p.2 c) := fun c ↦
    (lc_continuous_eval c).comp continuous_snd
  have h1 : Continuous (fun p : Mat 3 2 × E 2 ↦ p.1 i (0 : Fin 2).succ * p.2 0) :=
    (hentry (0 : Fin 2).succ).mul (heval 0)
  have h2 : Continuous (fun p : Mat 3 2 × E 2 ↦ p.1 i (1 : Fin 2).succ * p.2 1) :=
    (hentry (1 : Fin 2).succ).mul (heval 1)
  have h12 : Continuous (fun p : Mat 3 2 × E 2 ↦
      p.1 i (0 : Fin 2).succ * p.2 0 + p.1 i (1 : Fin 2).succ * p.2 1) :=
    continuous_add.comp (h1.prodMk h2)
  have hall : Continuous (fun p : Mat 3 2 × E 2 ↦
      p.1 i 0 + (p.1 i (0 : Fin 2).succ * p.2 0 + p.1 i (1 : Fin 2).succ * p.2 1)) :=
    continuous_add.comp ((hentry 0).prodMk h12)
  simpa only [Fin.sum_univ_two] using hall

private lemma lc_continuous_tri :
    Continuous (fun t : E 2 × E 2 × E 2 ↦ tri t.1 t.2.1 t.2.2) := by
  unfold tri
  have h10 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.1 0 :=
    (lc_continuous_eval 0).comp continuous_fst
  have h11 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.1 1 :=
    (lc_continuous_eval 1).comp continuous_fst
  have h20 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.2.1 0 :=
    (lc_continuous_eval 0).comp (continuous_fst.comp continuous_snd)
  have h21 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.2.1 1 :=
    (lc_continuous_eval 1).comp (continuous_fst.comp continuous_snd)
  have h30 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.2.2 0 :=
    (lc_continuous_eval 0).comp (continuous_snd.comp continuous_snd)
  have h31 : Continuous fun t : E 2 × E 2 × E 2 ↦ t.2.2 1 :=
    (lc_continuous_eval 1).comp (continuous_snd.comp continuous_snd)
  exact ((h20.sub h10).mul (h31.sub h11)).sub ((h21.sub h11).mul (h30.sub h10))

private lemma lc_abs_apply_le_norm {n : ℕ} (x : E n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  refine lc_le_of_sq_le (norm_nonneg x) ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)

private lemma lc_measurableSet_wbox2 : MeasurableSet (wbox 2) := by
  have h : wbox 2 = ⋂ i : Fin 2, {w : E 2 | |w i| ≤ 1} := by ext w; simp [wbox]
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le (lc_continuous_eval i).abs continuous_const).measurableSet

private lemma lc_wbox2_subset_closedBall : wbox 2 ⊆ Metric.closedBall (0 : E 2) 2 := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  refine lc_le_of_sq_le (by norm_num) ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0sq : w 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hw 0)]
  have h1sq : w 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hw 1)]
  linarith

private lemma lc_volume_wbox2_lt_top : volume (wbox 2) < ⊤ :=
  (measure_mono lc_wbox2_subset_closedBall).trans_lt measure_closedBall_lt_top

private lemma lc_measurableSet_box (k m : ℕ) : MeasurableSet (box k m 1) := by
  have h : box k m 1 = ⋂ i : Fin m, ⋂ j : Fin k, {A : Mat k m | |A i j| ≤ 1} := by
    ext A; simp [box]
  rw [h]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  exact (isClosed_le ((continuous_apply j).comp (continuous_apply i)).abs
    continuous_const).measurableSet

private lemma lc_volume_box_lt_top (k m : ℕ) : (volume : Measure (Mat k m)) (box k m 1) < ⊤ := by
  let S : Set (Fin m → Fin k → ℝ) := {A | ∀ i j, |A i j| ≤ 1}
  have h : S = Metric.closedBall (0 : Fin m → Fin k → ℝ) 1 := by
    ext A
    simp [S, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  change (volume : Measure (Fin m → Fin k → ℝ)) S < ⊤
  rw [h]
  exact measure_closedBall_lt_top

private lemma lc_volume_closedBall_E2 (c : E 2) {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall c r) =
      ENNReal.ofReal (r ^ 2 * volume.real (Metric.ball (0 : E 2) 1)) := by
  have hcb := Measure.addHaar_closedBall (volume : Measure (E 2)) c (r := r) hr.le
  rw [finrank_euclideanSpace_fin] at hcb
  have hlt : volume (Metric.ball (0 : E 2) 1) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt measure_closedBall_lt_top
  rw [hcb, ENNReal.ofReal_mul (sq_nonneg r), Measure.real, ENNReal.ofReal_toReal hlt.ne]

private lemma lc_lintegral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma lc_measurable_ind1 {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) : Measurable (s.indicator (1 : α → ℝ≥0∞)) :=
  (measurable_const : Measurable (1 : α → ℝ≥0∞)).indicator hs

/-! ### Integrability, measurability and fiber bounds -/

private lemma lc_integrable_f {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hs : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) : Integrable (f x) := by
  refine ⟨(hs.meas x).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hs.nonneg x))]
  calc ∫⁻ A, ENNReal.ofReal (f x A)
      ≤ ∫⁻ A, (box 3 2 1).indicator 1 A := by
        refine lintegral_mono fun A ↦ ?_
        by_cases hA : A ∈ box 3 2 1
        · simp only [indicator_of_mem hA, Pi.one_apply]
          exact ENNReal.ofReal_le_one.mpr
            ((Finset.single_le_sum (fun y _ ↦ hs.nonneg y A) hx).trans (hs.mass A))
        · simp [hA, hs.chart x A hA]
    _ = volume (box 3 2 1) := lintegral_indicator_one (lc_measurableSet_box 3 2)
    _ < ⊤ := lc_volume_box_lt_top 3 2

private lemma lc_integrable_joinA {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hs : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) (w v : E 2) :
    Integrable (fun B : Mat 2 2 ↦ f x (joinA w v B)) := by
  have hmeas : Measurable (fun B : Mat 2 2 ↦ f x (joinA w v B)) :=
    (hs.meas x).comp
      (measurable_joinA.comp
        ((measurable_const : Measurable fun _ : Mat 2 2 ↦ (w, v)).prodMk measurable_id))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun B ↦ hs.nonneg x _)]
  calc ∫⁻ B : Mat 2 2, ENNReal.ofReal (f x (joinA w v B))
      ≤ ∫⁻ B : Mat 2 2, (box 2 2 1).indicator 1 B := by
        refine lintegral_mono fun B ↦ ?_
        by_cases hB : B ∈ box 2 2 1
        · simp only [indicator_of_mem hB, Pi.one_apply]
          exact ENNReal.ofReal_le_one.mpr
            ((Finset.single_le_sum (fun y _ ↦ hs.nonneg y _) hx).trans (hs.mass _))
        · have hnot : joinA w v B ∉ box 3 2 1 := by
            intro hj
            apply hB
            intro i j
            have hij := hj i j.succ
            simpa [joinA] using hij
          simp [hB, hs.chart x _ hnot]
    _ = volume (box 2 2 1) := lintegral_indicator_one (lc_measurableSet_box 2 2)
    _ < ⊤ := lc_volume_box_lt_top 2 2

private lemma lc_measurable_fib1 {g : Mat 3 2 → ℝ} (hg : Measurable g) :
    Measurable (fun p : E 2 × E 2 ↦ fib1 g p.1 p.2) := by
  have h1 : Measurable (fun p : (E 2 × E 2) × Mat 2 2 ↦ g (joinA p.1.1 p.1.2 p.2)) :=
    hg.comp measurable_joinA
  exact h1.stronglyMeasurable.integral_prod_right.measurable

private lemma lc_lintegral_fib1 {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hs : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) (w : E 2) :
    ∫⁻ v : E 2, ENNReal.ofReal (fib1 (f x) w v) = ENNReal.ofReal (∫ A, f x A) := by
  have hfib : ∀ v : E 2, ENNReal.ofReal (fib1 (f x) w v) =
      ∫⁻ B : Mat 2 2, ENNReal.ofReal (f x (joinA w v B)) := fun v ↦
    ofReal_integral_eq_lintegral_ofReal (lc_integrable_joinA hs hx w v)
      (ae_of_all _ fun B ↦ hs.nonneg x _)
  simp_rw [hfib]
  rw [lintegral_joinA w (fun A ↦ ENNReal.ofReal (f x A)) (hs.meas x).ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal (lc_integrable_f hs hx) (ae_of_all _ (hs.nonneg x))]

private lemma lc_sum_lintegral_f_le {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hs : CubeScale ε R h X f) :
    ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) ≤ ENNReal.ofReal (volume.real (box 3 2 1)) := by
  rw [← lc_lintegral_finset_sum X (fun x _ ↦ (hs.meas x).ennreal_ofReal)]
  calc ∫⁻ A, ∑ x ∈ X, ENNReal.ofReal (f x A)
      ≤ ∫⁻ A, (box 3 2 1).indicator 1 A := by
        refine lintegral_mono fun A ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hs.nonneg x A)]
        by_cases hA : A ∈ box 3 2 1
        · simp only [indicator_of_mem hA, Pi.one_apply]
          exact ENNReal.ofReal_le_one.mpr (hs.mass A)
        · have hzero : ∑ x ∈ X, f x A = 0 :=
            Finset.sum_eq_zero fun x _ ↦ hs.chart x A hA
          simp [hA, hzero]
    _ = volume (box 3 2 1) := lintegral_indicator_one (lc_measurableSet_box 3 2)
    _ = ENNReal.ofReal (volume.real (box 3 2 1)) := by
        rw [Measure.real, ENNReal.ofReal_toReal (lc_volume_box_lt_top 3 2).ne]

private lemma lc_volume_Ev_le {D C ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hs : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X)
    (hm : ∫ A, f x A ≤ h ^ (D - ε)) (w : E 2) :
    volume {v : E 2 | h ^ (C + ε) ≤ fib1 (f x) w v} ≤ ENNReal.ofReal (h ^ (D - C - 2 * ε)) := by
  have hmeas_v : Measurable (fun v : E 2 ↦ fib1 (f x) w v) :=
    (lc_measurable_fib1 (hs.meas x)).comp (measurable_const.prodMk measurable_id)
  have hset : MeasurableSet {v : E 2 | h ^ (C + ε) ≤ fib1 (f x) w v} :=
    measurableSet_le measurable_const hmeas_v
  have hmarkov : ENNReal.ofReal (h ^ (C + ε)) * volume {v : E 2 | h ^ (C + ε) ≤ fib1 (f x) w v} ≤
      ENNReal.ofReal (h ^ (D - ε)) := by
    calc ENNReal.ofReal (h ^ (C + ε)) * volume {v : E 2 | h ^ (C + ε) ≤ fib1 (f x) w v}
        = ∫⁻ v, {v : E 2 | h ^ (C + ε) ≤ fib1 (f x) w v}.indicator
            (fun _ ↦ ENNReal.ofReal (h ^ (C + ε))) v := by
          rw [lintegral_indicator_const hset]
      _ ≤ ∫⁻ v, ENNReal.ofReal (fib1 (f x) w v) := by
          refine lintegral_mono fun v ↦ ?_
          by_cases hv : h ^ (C + ε) ≤ fib1 (f x) w v
          · simp [hv, ENNReal.ofReal_le_ofReal hv]
          · simp [hv]
      _ = ENNReal.ofReal (∫ A, f x A) := lc_lintegral_fib1 hs hx w
      _ ≤ ENNReal.ofReal (h ^ (D - ε)) := ENNReal.ofReal_le_ofReal hm
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (h ^ (-(C + ε))))) hmarkov
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.h_pos.le _),
    ← Real.rpow_add hs.h_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.h_pos.le _), ← Real.rpow_add hs.h_pos] at hmul
  have hexp : -(C + ε) + (D - ε) = D - C - 2 * ε := by ring
  rwa [hexp] at hmul

/-! ### Objects of the double count -/

private noncomputable def lcV (a D C ε R h ρ : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
    (x y : Z 3 2) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ v, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v)

private def lcS (C ε h : ℝ) (f : Z 3 2 → Mat 3 2 → ℝ) (y : Z 3 2) (B : Mat 3 2) : Set (E 2) :=
  {w' : E 2 | w' ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}

private noncomputable def lcP (C ε h : ℝ) (f : Z 3 2 → Mat 3 2 → ℝ) (y : Z 3 2) (B : Mat 3 2) :
    ℝ≥0∞ :=
  volume (lcS C ε h f y B)

private noncomputable def lcBallConst : ℝ :=
  64 ^ 4 * (volume.real (Metric.ball (0 : E 2) 1)) ^ 2

private lemma lc_measurableSet_and {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {a | P a}) (hQ : MeasurableSet {a | Q a}) :
    MeasurableSet {a | P a ∧ Q a} :=
  hP.inter hQ

private lemma lcV_eq_zero {a D C ε R h ρ : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    {x y : Z 3 2} (hnot : ∀ w v, ¬ AdmL a D C ε R h ρ X f x y w v) :
    lcV a D C ε R h ρ X f x y = 0 := by
  unfold lcV
  have h0 : ∀ w v,
      {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v) = (0 : ℝ≥0∞) := by
    intro w v
    simp [hnot w v]
  simp_rw [h0]
  simp

private lemma lc_measurableSet_AdmL (a D C ε R h ρ : ℝ) (X : Finset (Z 3 2))
    (f : Z 3 2 → Mat 3 2 → ℝ) (hs : CubeScale ε R h X f) (x y : Z 3 2) :
    MeasurableSet {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2} := by
  unfold AdmL
  have hq : ∀ z : Z 3 2, Measurable (fun p : E 2 × E 2 ↦ ‖quot p.1 p.2 z‖) := fun z ↦
    continuous_norm.measurable.comp (measurable_quot.comp (measurable_id.prodMk measurable_const))
  have hsum : Measurable (fun p : E 2 × E 2 ↦
      ∑ y' ∈ X with ‖quot p.1 p.2 (y' - x)‖ ≤ R * h, fib1 (f y') p.1 p.2) := by
    simp_rw [Finset.sum_filter]
    refine Finset.measurable_sum X fun y' _ ↦ ?_
    exact Measurable.ite (measurableSet_le (hq (y' - x)) measurable_const)
      (lc_measurable_fib1 (hs.meas y')) measurable_const
  refine lc_measurableSet_and (lc_measurableSet_wbox2.preimage measurable_fst) ?_
  refine lc_measurableSet_and (MeasurableSet.const _) ?_
  refine lc_measurableSet_and (MeasurableSet.const _) ?_
  refine lc_measurableSet_and (measurableSet_le (hq (y - x)) measurable_const) ?_
  refine lc_measurableSet_and (measurableSet_le measurable_const (lc_measurable_fib1 (hs.meas x))) ?_
  refine lc_measurableSet_and (measurableSet_le measurable_const (lc_measurable_fib1 (hs.meas y))) ?_
  refine lc_measurableSet_and (measurableSet_le hsum measurable_const) ?_
  exact lc_measurableSet_and (MeasurableSet.const _) (MeasurableSet.const _)

private lemma lc_measurableSet_S (C ε h : ℝ) {f : Z 3 2 → Mat 3 2 → ℝ} {y : Z 3 2}
    (hf : Measurable (f y)) (B : Mat 3 2) : MeasurableSet (lcS C ε h f y B) := by
  unfold lcS
  have h1 : Measurable (fun w' : E 2 ↦ fib1 (f y) w' (slope B w')) :=
    (lc_measurable_fib1 hf).comp
      (measurable_id.prodMk
        (lc_continuous_slope.measurable.comp (measurable_const.prodMk measurable_id)))
  exact lc_measurableSet_wbox2.inter (measurableSet_le measurable_const h1)

private lemma lc_measurable_P (C ε h : ℝ) {f : Z 3 2 → Mat 3 2 → ℝ} {y : Z 3 2}
    (hf : Measurable (f y)) : Measurable (lcP C ε h f y) := by
  let S_joint : Set (Mat 3 2 × E 2) :=
    {p | p.2 ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f y) p.2 (slope p.1 p.2)}
  have hS_joint : MeasurableSet S_joint := by
    dsimp only [S_joint]
    have h1 : Measurable (fun p : Mat 3 2 × E 2 ↦ fib1 (f y) p.2 (slope p.1 p.2)) :=
      (lc_measurable_fib1 hf).comp (measurable_snd.prodMk lc_continuous_slope.measurable)
    exact (lc_measurableSet_wbox2.preimage measurable_snd).inter
      (measurableSet_le measurable_const h1)
  have heq : lcP C ε h f y = fun B ↦ ∫⁻ w', S_joint.indicator 1 (B, w') := by
    funext B
    unfold lcP
    rw [← lintegral_indicator_one (lc_measurableSet_S C ε h hf B)]
    refine lintegral_congr fun w' ↦ ?_
    by_cases hw : w' ∈ lcS C ε h f y B
    · have hw' : (B, w') ∈ S_joint := hw
      simp [hw, hw']
    · have hw' : (B, w') ∉ S_joint := hw
      simp [hw, hw']
  rw [heq]
  exact (lc_measurable_ind1 hS_joint).lintegral_prod_right'

private lemma lc_freshL_eq (a D C ε R h ρ : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
    (hs : CubeScale ε R h X f) :
    freshL a D C ε R h ρ X f =
      ∑ x ∈ X, ∑ y ∈ X, lcV a D C ε R h ρ X f x y *
        ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) * lcP C ε h f y B := by
  unfold freshL lcV lcP lcS
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  set I : ℝ≥0∞ := ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) *
    volume {w' : E 2 | w' ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}
  have hAdm := lc_measurableSet_AdmL a D C ε R h ρ X f hs x y
  have hind : ∀ w v,
      {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator (fun _ ↦ I) (w, v) =
      {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v) * I := by
    intro w v
    by_cases hA : AdmL a D C ε R h ρ X f x y w v <;> simp [hA]
  simp_rw [hind]
  have hinner : ∀ w, ∫⁻ v,
      {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v) * I =
      (∫⁻ v, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v)) * I := by
    intro w
    exact lintegral_mul_const I ((lc_measurable_ind1 hAdm).comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  exact lintegral_mul_const I (lc_measurable_ind1 hAdm).lintegral_prod_right'

/-! ### Step 1: Pointwise bound on `V(x, y)` -/

private lemma lc_norm_v_le {C ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hs : CubeScale ε R h X f) {x : Z 3 2} {w v : E 2}
    (hw : w ∈ wbox 2) (hfx : h ^ (C + ε) ≤ fib1 (f x) w v) : ‖v‖ ≤ 5 := by
  have hpos : 0 < fib1 (f x) w v := lt_of_lt_of_le (Real.rpow_pos_of_pos hs.h_pos _) hfx
  have hne : ∃ B : Mat 2 2, f x (joinA w v B) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hzero : fib1 (f x) w v = 0 := by unfold fib1; simp [hall]
    linarith
  rcases hne with ⟨B, hB⟩
  have hbox : joinA w v B ∈ box 3 2 1 := by
    by_contra hnot
    exact hB (hs.chart x _ hnot)
  have hv_eq : v = slope (joinA w v B) w := (slope_joinA w v B).symm
  have hcoord : ∀ i : Fin 2, |v i| ≤ 3 := by
    intro i
    rw [hv_eq]
    simp only [slope, Fin.sum_univ_two]
    have h0 : |joinA w v B i 0| ≤ 1 := hbox i 0
    have h1 : |joinA w v B i 1| ≤ 1 := hbox i 1
    have h2 : |joinA w v B i 2| ≤ 1 := hbox i 2
    have hw0 : |w 0| ≤ 1 := hw 0
    have hw1 : |w 1| ≤ 1 := hw 1
    calc |joinA w v B i 0 + (joinA w v B i (0 : Fin 2).succ * w 0 +
            joinA w v B i (1 : Fin 2).succ * w 1)|
        ≤ |joinA w v B i 0| + |joinA w v B i 1 * w 0 + joinA w v B i 2 * w 1| := abs_add_le _ _
      _ ≤ |joinA w v B i 0| + (|joinA w v B i 1 * w 0| + |joinA w v B i 2 * w 1|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ = |joinA w v B i 0| + (|joinA w v B i 1| * |w 0| + |joinA w v B i 2| * |w 1|) := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 + (1 * 1 + 1 * 1) := by gcongr
      _ = 3 := by norm_num
  refine lc_le_of_sq_le (by norm_num) ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0sq : v 0 ^ 2 ≤ 9 := by nlinarith [abs_le.mp (hcoord 0)]
  have h1sq : v 1 ^ 2 ≤ 9 := by nlinarith [abs_le.mp (hcoord 1)]
  linarith

private lemma lc_norm_z_le {h : ℝ} (hh : 0 < h) {w v : E 2} (hw : w ∈ wbox 2) (hv : ‖v‖ ≤ 5)
    {z : Z 3 2} (hq : ‖quot w v z‖ ≤ 4 * h) : ‖z‖ ≤ 6 * |z.1 0| + 8 * h := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine lc_le_of_sq_le (by positivity) ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have hq1 : ∀ i : Fin 2, |z.1 i.succ - z.1 0 * w i| ≤ 4 * h := fun i ↦ by
      have h1 : |(quot w v z).1 i| ≤ ‖(quot w v z).1‖ := lc_abs_apply_le_norm _ i
      have h2 : ‖(quot w v z).1‖ ≤ ‖quot w v z‖ := le_max_left _ _
      simpa [quot] using (h1.trans h2).trans hq
    have hz1 : |z.1 1| ≤ |z.1 0| + 4 * h := by
      have hsub : |z.1 1 - z.1 0 * w 0| ≤ 4 * h := hq1 0
      have hw0 : |w 0| ≤ 1 := hw 0
      calc |z.1 1| = |(z.1 1 - z.1 0 * w 0) + z.1 0 * w 0| := by ring_nf
        _ ≤ |z.1 1 - z.1 0 * w 0| + |z.1 0 * w 0| := abs_add_le _ _
        _ = |z.1 1 - z.1 0 * w 0| + |z.1 0| * |w 0| := by rw [abs_mul]
        _ ≤ 4 * h + |z.1 0| * 1 := by gcongr
        _ = |z.1 0| + 4 * h := by ring
    have hz2 : |z.1 2| ≤ |z.1 0| + 4 * h := by
      have hsub : |z.1 2 - z.1 0 * w 1| ≤ 4 * h := hq1 1
      have hw1 : |w 1| ≤ 1 := hw 1
      calc |z.1 2| = |(z.1 2 - z.1 0 * w 1) + z.1 0 * w 1| := by ring_nf
        _ ≤ |z.1 2 - z.1 0 * w 1| + |z.1 0 * w 1| := abs_add_le _ _
        _ = |z.1 2 - z.1 0 * w 1| + |z.1 0| * |w 1| := by rw [abs_mul]
        _ ≤ 4 * h + |z.1 0| * 1 := by gcongr
        _ = |z.1 0| + 4 * h := by ring
    have hsq1 : z.1 1 ^ 2 ≤ (|z.1 0| + 4 * h) ^ 2 := by
      rw [← sq_abs (z.1 1)]
      nlinarith [abs_nonneg (z.1 1), abs_nonneg (z.1 0)]
    have hsq2 : z.1 2 ^ 2 ≤ (|z.1 0| + 4 * h) ^ 2 := by
      rw [← sq_abs (z.1 2)]
      nlinarith [abs_nonneg (z.1 2), abs_nonneg (z.1 0)]
    have hsq0 : z.1 0 ^ 2 = |z.1 0| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (z.1 0)]
  · have hq2 : ‖z.2 - z.1 0 • v‖ ≤ 4 * h := (le_max_right _ _).trans hq
    calc ‖z.2‖ = ‖(z.2 - z.1 0 • v) + z.1 0 • v‖ := by abel_nf
      _ ≤ ‖z.2 - z.1 0 • v‖ + ‖z.1 0 • v‖ := norm_add_le _ _
      _ = ‖z.2 - z.1 0 • v‖ + |z.1 0| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 4 * h + |z.1 0| * 5 := by gcongr
      _ ≤ 6 * |z.1 0| + 8 * h := by linarith [abs_nonneg (z.1 0)]

private lemma lc_step1 {a D C ε R h ρ : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hs : CubeScale ε R h X f) (hρ : 0 < ρ) (h32 : 32 * h ≤ ρ) (x y : Z 3 2) :
    lcV a D C ε R h ρ X f x y ≤ ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4) := by
  by_cases hex : ∃ w v : E 2, AdmL a D C ε R h ρ X f x y w v
  · rcases hex with ⟨w₁, v₁, hadm₁⟩
    rcases hadm₁ with ⟨hw₁, hρ_lo₁, _, hq₁, hfx₁, _, _, _, _⟩
    have hv₁ : ‖v₁‖ ≤ 5 := lc_norm_v_le hs hw₁ hfx₁
    have hnorm₁ : ‖y - x‖ ≤ 6 * |(y - x).1 0| + 8 * h := lc_norm_z_le hs.h_pos hw₁ hv₁ hq₁
    set δ₀ : ℝ := (y - x).1 0
    have hδ₀ : ρ / 8 ≤ |δ₀| := by linarith
    have hδ₀_ne : δ₀ ≠ 0 := abs_pos.mp (by linarith)
    set w₀ : E 2 := WithLp.toLp 2 fun i : Fin 2 ↦ (y - x).1 i.succ / δ₀
    set v₀ : E 2 := δ₀⁻¹ • (y - x).2
    set r : ℝ := 64 * (h / ρ)
    have hr : 0 < r := by have := hs.h_pos; positivity
    have hsub : ∀ w v, AdmL a D C ε R h ρ X f x y w v →
        w ∈ Metric.closedBall w₀ r ∧ v ∈ Metric.closedBall v₀ r := by
      intro w v hadm
      rcases hadm with ⟨_, _, _, hq, _, _, _, _, _⟩
      constructor
      · rw [Metric.mem_closedBall, dist_eq_norm]
        refine lc_le_of_sq_le hr.le ?_
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have hcoord : ∀ i : Fin 2, |(w - w₀) i| ≤ 32 * (h / ρ) := fun i ↦ by
          have hqi : |(y - x).1 i.succ - δ₀ * w i| ≤ 4 * h := by
            have h1 : |(quot w v (y - x)).1 i| ≤ ‖(quot w v (y - x)).1‖ :=
              lc_abs_apply_le_norm _ i
            have h2 : ‖(quot w v (y - x)).1‖ ≤ ‖quot w v (y - x)‖ := le_max_left _ _
            simpa [quot, δ₀] using (h1.trans h2).trans hq
          have heq : (w - w₀) i = -((y - x).1 i.succ - δ₀ * w i) / δ₀ := by
            rw [PiLp.sub_apply]
            change w i - (y - x).1 i.succ / δ₀ = -((y - x).1 i.succ - δ₀ * w i) / δ₀
            field_simp [hδ₀_ne]
            ring
          rw [heq, abs_div, abs_neg]
          calc |(y - x).1 i.succ - δ₀ * w i| / |δ₀|
              ≤ (4 * h) / (ρ / 8) := div_le_div₀ (by linarith [hs.h_pos]) hqi (by linarith) hδ₀
            _ = 32 * (h / ρ) := by ring
        have h0sq : (w - w₀) 0 ^ 2 ≤ (32 * (h / ρ)) ^ 2 := by
          rw [← sq_abs]; nlinarith [hcoord 0, abs_nonneg ((w - w₀) 0)]
        have h1sq : (w - w₀) 1 ^ 2 ≤ (32 * (h / ρ)) ^ 2 := by
          rw [← sq_abs]; nlinarith [hcoord 1, abs_nonneg ((w - w₀) 1)]
        have hκ : 0 ≤ h / ρ := div_nonneg hs.h_pos.le hρ.le
        change (w - w₀) 0 ^ 2 + (w - w₀) 1 ^ 2 ≤ (64 * (h / ρ)) ^ 2
        nlinarith
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hq2 : ‖(y - x).2 - δ₀ • v‖ ≤ 4 * h := (le_max_right _ _).trans hq
        have heq : v - v₀ = (-δ₀⁻¹) • ((y - x).2 - δ₀ • v) := by
          simp only [v₀]
          rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hδ₀_ne, neg_smul, neg_smul,
            one_smul ℝ, sub_neg_eq_add, add_comm, sub_eq_add_neg]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, inv_mul_eq_div]
        calc ‖(y - x).2 - δ₀ • v‖ / |δ₀|
            ≤ (4 * h) / (ρ / 8) := div_le_div₀ (by linarith [hs.h_pos]) hq2 (by linarith) hδ₀
          _ = 32 * (h / ρ) := by ring
          _ ≤ 64 * (h / ρ) := by linarith [div_nonneg hs.h_pos.le hρ.le]
    unfold lcV
    calc ∫⁻ w, ∫⁻ v, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v)
        ≤ ∫⁻ w, ∫⁻ v, (Metric.closedBall w₀ r).indicator 1 w *
            (Metric.closedBall v₀ r).indicator 1 v := by
          refine lintegral_mono fun w ↦ lintegral_mono fun v ↦ ?_
          by_cases hA : AdmL a D C ε R h ρ X f x y w v
          · rcases hsub w v hA with ⟨hwm, hvm⟩
            simp [hA, hwm, hvm]
          · simp [hA]
      _ = ∫⁻ w, (Metric.closedBall w₀ r).indicator 1 w * volume (Metric.closedBall v₀ r) := by
          refine lintegral_congr fun w ↦ ?_
          rw [lintegral_const_mul _ (lc_measurable_ind1 measurableSet_closedBall),
            lintegral_indicator_one measurableSet_closedBall]
      _ = volume (Metric.closedBall w₀ r) * volume (Metric.closedBall v₀ r) := by
          rw [lintegral_mul_const _ (lc_measurable_ind1 measurableSet_closedBall),
            lintegral_indicator_one measurableSet_closedBall]
      _ = ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4) := by
          have hb_nn : 0 ≤ volume.real (Metric.ball (0 : E 2) 1) := ENNReal.toReal_nonneg
          rw [lc_volume_closedBall_E2 w₀ hr, lc_volume_closedBall_E2 v₀ hr,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          unfold lcBallConst
          simp only [r]
          ring
  · rw [lcV_eq_zero fun w v hA ↦ hex ⟨w, v, hA⟩]
    exact zero_le

/-! ### Step 2: Sum of `V(x, y)` over `y` -/

private lemma lc_step2 {a D C ε R h ρ : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hs : CubeScale ε R h X f) (hR : 10 ≤ R) {x : Z 3 2} (hx : x ∈ X) :
    ∑ y ∈ X, lcV a D C ε R h ρ X f x y ≤
      ENNReal.ofReal (volume.real (wbox 2) * h ^ (a + D - 2 * C - 4 * ε)) := by
  by_cases hcx : ∫ A, f x A ≤ h ^ (D - ε)
  · unfold lcV
    have hAdm : ∀ y, MeasurableSet {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2} :=
      fun y ↦ lc_measurableSet_AdmL a D C ε R h ρ X f hs x y
    rw [← lc_lintegral_finset_sum X fun y _ ↦ (lc_measurable_ind1 (hAdm y)).lintegral_prod_right']
    have hswap : ∀ w,
        ∑ y ∈ X, ∫⁻ v, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v) =
        ∫⁻ v, ∑ y ∈ X, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v) :=
      fun w ↦ (lc_lintegral_finset_sum X fun y _ ↦
        (lc_measurable_ind1 (hAdm y)).comp (measurable_const.prodMk measurable_id)).symm
    simp_rw [hswap]
    have hpt : ∀ w v,
        ∑ y ∈ X, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v) ≤
        (wbox 2).indicator (fun _ ↦ {v' : E 2 | h ^ (C + ε) ≤ fib1 (f x) w v'}.indicator
          (fun _ ↦ ENNReal.ofReal (h ^ (a - C - 2 * ε))) v) w := by
      intro w v
      by_cases hwv : w ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f x) w v
      · rcases hwv with ⟨hw, hfx⟩
        have hfx_mem : v ∈ {v' : E 2 | h ^ (C + ε) ≤ fib1 (f x) w v'} := hfx
        simp only [indicator_of_mem hw, indicator_of_mem hfx_mem]
        letI : DecidablePred (fun y ↦ AdmL a D C ε R h ρ X f x y w v) := Classical.decPred _
        let T : Finset (Z 3 2) := X.filter (fun y ↦ AdmL a D C ε R h ρ X f x y w v)
        have hsum_card : ∑ y ∈ X,
            {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v) =
            (T.card : ℝ≥0∞) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
          simp only [T, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hA : AdmL a D C ε R h ρ X f x y w v <;> simp [hA]
        rw [hsum_card]
        by_cases hT : T.Nonempty
        · rcases hT with ⟨y₀, hy₀⟩
          have hy₀' : y₀ ∈ X ∧ AdmL a D C ε R h ρ X f x y₀ w v := by
            simpa only [T, Finset.mem_filter] using hy₀
          rcases hy₀'.2 with ⟨_, _, _, _, _, _, hbase, _, _⟩
          have hcard_mul : (T.card : ℝ) * h ^ (C + ε) ≤ h ^ (a - ε) := by
            calc (T.card : ℝ) * h ^ (C + ε)
                = ∑ _y ∈ T, h ^ (C + ε) := by simp
              _ ≤ ∑ y ∈ T, fib1 (f y) w v := by
                  refine Finset.sum_le_sum fun y hy ↦ ?_
                  have hy' : y ∈ X ∧ AdmL a D C ε R h ρ X f x y w v := by
                    simpa only [T, Finset.mem_filter] using hy
                  rcases hy'.2 with ⟨_, _, _, _, _, hfy, _, _, _⟩
                  exact hfy
              _ ≤ ∑ y' ∈ X with ‖quot w v (y' - x)‖ ≤ R * h, fib1 (f y') w v := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                    (fun y' _ _ ↦ integral_nonneg fun B ↦ hs.nonneg y' _)
                  intro y hy
                  simp only [T, Finset.mem_filter] at hy ⊢
                  rcases hy.2 with ⟨_, _, _, hq, _, _, _, _, _⟩
                  exact ⟨hy.1, hq.trans (by nlinarith [hs.h_pos])⟩
              _ ≤ h ^ (a - ε) := hbase
          have hcard_le : (T.card : ℝ) ≤ h ^ (a - C - 2 * ε) := by
            have h1 : (T.card : ℝ) ≤ h ^ (a - ε) / h ^ (C + ε) :=
              (le_div_iff₀ (Real.rpow_pos_of_pos hs.h_pos _)).mpr hcard_mul
            rw [← Real.rpow_sub hs.h_pos] at h1
            have hexp : a - ε - (C + ε) = a - C - 2 * ε := by ring
            rwa [hexp] at h1
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hcard_le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
          simp
      · have hzero : ∀ y ∈ X,
            {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v) = (0 : ℝ≥0∞) := by
          intro y _
          have hnot : ¬ AdmL a D C ε R h ρ X f x y w v := by
            intro hA
            rcases hA with ⟨hw, _, _, _, hfx, _, _, _, _⟩
            exact hwv ⟨hw, hfx⟩
          simp [hnot]
        rw [Finset.sum_eq_zero hzero]
        exact zero_le
    calc ∫⁻ w, ∫⁻ v, ∑ y ∈ X,
            {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator 1 (w, v)
        ≤ ∫⁻ w, ∫⁻ v, (wbox 2).indicator (fun _ ↦ {v' : E 2 | h ^ (C + ε) ≤ fib1 (f x) w v'}.indicator
            (fun _ ↦ ENNReal.ofReal (h ^ (a - C - 2 * ε))) v) w :=
          lintegral_mono fun w ↦ lintegral_mono fun v ↦ hpt w v
      _ ≤ ∫⁻ w, (wbox 2).indicator
            (fun _ ↦ ENNReal.ofReal (h ^ (a + D - 2 * C - 4 * ε))) w := by
          refine lintegral_mono fun w ↦ ?_
          by_cases hw : w ∈ wbox 2
          · simp only [indicator_of_mem hw]
            have hmeas_v : Measurable (fun v : E 2 ↦ fib1 (f x) w v) :=
              (lc_measurable_fib1 (hs.meas x)).comp (measurable_const.prodMk measurable_id)
            have hset : MeasurableSet {v' : E 2 | h ^ (C + ε) ≤ fib1 (f x) w v'} :=
              measurableSet_le measurable_const hmeas_v
            rw [lintegral_indicator_const hset]
            calc ENNReal.ofReal (h ^ (a - C - 2 * ε)) *
                  volume {v' : E 2 | h ^ (C + ε) ≤ fib1 (f x) w v'}
                ≤ ENNReal.ofReal (h ^ (a - C - 2 * ε)) *
                  ENNReal.ofReal (h ^ (D - C - 2 * ε)) :=
                  mul_le_mul' le_rfl (lc_volume_Ev_le hs hx hcx w)
              _ = ENNReal.ofReal (h ^ (a + D - 2 * C - 4 * ε)) := by
                  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.h_pos.le _),
                    ← Real.rpow_add hs.h_pos,
                    show a - C - 2 * ε + (D - C - 2 * ε) = a + D - 2 * C - 4 * ε by ring]
          · simp [hw]
      _ = ENNReal.ofReal (h ^ (a + D - 2 * C - 4 * ε)) * volume (wbox 2) :=
          lintegral_indicator_const lc_measurableSet_wbox2 _
      _ = ENNReal.ofReal (volume.real (wbox 2) * h ^ (a + D - 2 * C - 4 * ε)) := by
          rw [← ENNReal.ofReal_toReal lc_volume_wbox2_lt_top.ne, Measure.real,
            mul_comm, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  · have hzero : ∀ y ∈ X, lcV a D C ε R h ρ X f x y = 0 := fun y _ ↦
      lcV_eq_zero fun w v hA ↦ by
        rcases hA with ⟨_, _, _, _, _, _, _, ⟨_, hhi⟩, _⟩
        exact hcx hhi
    rw [Finset.sum_eq_zero hzero]
    exact zero_le

/-! ### Step 4 helpers: ball sum bound, `κ₁⁴ ρ^s` bound, and three-slope integral -/

private lemma lc_ball_sum_le {ε R h ρ : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hs : CubeScale ε R h X f) (hε : 0 < ε) (hρ_lo : h ^ (99 / 100 : ℝ) ≤ ρ)
    {y : Z 3 2} (hy : y ∈ X) (B : Mat 3 2) :
    (∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ, f x B) ≤ h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ) := by
  have hh_le_ρ : h ≤ ρ := by
    calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
      _ ≤ h ^ (99 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hs.h_pos hs.h_lt.le (by norm_num)
      _ ≤ ρ := hρ_lo
  by_cases h2ρ : 2 * ρ ≤ 1
  · exact hs.ball_le y hy B (2 * ρ) (by linarith [hs.h_pos]) h2ρ
  · push_neg at h2ρ
    have hsum1 : (∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ, f x B) ≤ 1 := by
      calc (∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ, f x B)
          ≤ ∑ x ∈ X, f x B :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ X)
              (fun x _ _ ↦ hs.nonneg x B)
        _ ≤ 1 := hs.mass B
    have h1 : 1 ≤ h ^ (-ε) := by
      rw [← Real.rpow_zero h]
      exact Real.rpow_le_rpow_of_exponent_ge hs.h_pos hs.h_lt.le (by linarith)
    have h2 : 1 ≤ (2 * ρ) ^ (3.492 : ℝ) := Real.one_le_rpow h2ρ.le (by norm_num)
    nlinarith

private lemma lc_kappa_rho_le {h ρ l Kf ε : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hκ : h / ρ ≤ h ^ (l - Kf * ε)) :
    (h / ρ) ^ 4 * ρ ^ (3.492 : ℝ) ≤ h ^ (3.492 + (4 - 3.492) * (l - Kf * ε)) := by
  have h4 : (h / ρ) ^ (4 : ℕ) * ρ ^ (3.492 : ℝ) = h ^ (3.492 : ℝ) * (h / ρ) ^ (4 - 3.492 : ℝ) := by
    rw [← Real.rpow_natCast (h / ρ) 4, Real.div_rpow hh.le hρ.le, Real.div_rpow hh.le hρ.le,
      Real.rpow_sub hρ (4 : ℝ) (3.492 : ℝ)]
    have hadd : h ^ (3.492 : ℝ) * h ^ (4 - 3.492 : ℝ) = h ^ (4 : ℝ) := by
      rw [← Real.rpow_add hh]; norm_num
    have hρ4 : ρ ^ (4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    have hρs : ρ ^ (3.492 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    rw [Nat.cast_ofNat]
    field_simp
    rw [hadd]
  rw [h4]
  have hpow : (h / ρ) ^ (4 - 3.492 : ℝ) ≤ h ^ ((4 - 3.492) * (l - Kf * ε)) := by
    calc (h / ρ) ^ (4 - 3.492 : ℝ)
        ≤ (h ^ (l - Kf * ε)) ^ (4 - 3.492 : ℝ) :=
          Real.rpow_le_rpow (div_nonneg hh.le hρ.le) hκ (by norm_num)
      _ = h ^ ((l - Kf * ε) * (4 - 3.492)) := (Real.rpow_mul hh.le _ _).symm
      _ = h ^ ((4 - 3.492) * (l - Kf * ε)) := by ring_nf
  calc h ^ (3.492 : ℝ) * (h / ρ) ^ (4 - 3.492 : ℝ)
      ≤ h ^ (3.492 : ℝ) * h ^ ((4 - 3.492) * (l - Kf * ε)) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hh.le _)
    _ = h ^ (3.492 + (4 - 3.492) * (l - Kf * ε)) := (Real.rpow_add hh _ _).symm

private lemma lc_three_integral_le {D C ε R h c₃ β : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hs : CubeScale ε R h X f) (hc₃ : 0 < c₃) (hβ : 0 < β)
    {y : Z 3 2} (hy : y ∈ X) (hym : ∫ A, f y A ≤ h ^ (D - ε)) :
    let μ₃ : Measure (E 2 × E 2 × E 2) :=
      (volume : Measure (E 2)).prod ((volume : Measure (E 2)).prod volume)
    let Ey : Set (Mat 3 2 × (E 2 × E 2 × E 2)) :=
      {p | p.2.1 ∈ wbox 2 ∧ p.2.2.1 ∈ wbox 2 ∧ p.2.2.2 ∈ wbox 2 ∧
        c₃ * β ^ (3 / 2 : ℝ) ≤ |tri p.2.1 p.2.2.1 p.2.2.2| ∧
        h ^ (C + ε) ≤ fib1 (f y) p.2.1 (slope p.1 p.2.1) ∧
        h ^ (C + ε) ≤ fib1 (f y) p.2.2.1 (slope p.1 p.2.2.1) ∧
        h ^ (C + ε) ≤ fib1 (f y) p.2.2.2 (slope p.1 p.2.2.2)}
    MeasurableSet Ey ∧
      ∫⁻ B : Mat 3 2, ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ ≤
        ENNReal.ofReal ((volume.real (wbox 2)) ^ 3 *
          (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) := by
  intro μ₃ Ey
  have hfib_m : ∀ (proj : Mat 3 2 × (E 2 × E 2 × E 2) → E 2), Continuous proj →
      Measurable (fun p : Mat 3 2 × (E 2 × E 2 × E 2) ↦ fib1 (f y) (proj p) (slope p.1 (proj p))) := by
    intro proj hproj
    have hpair : Measurable (fun p : Mat 3 2 × (E 2 × E 2 × E 2) ↦ (proj p, slope p.1 (proj p))) :=
      hproj.measurable.prodMk
        (lc_continuous_slope.measurable.comp (measurable_fst.prodMk hproj.measurable))
    exact (lc_measurable_fib1 (hs.meas y)).comp hpair
  have hp1 : Continuous (fun p : Mat 3 2 × (E 2 × E 2 × E 2) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have hp2 : Continuous (fun p : Mat 3 2 × (E 2 × E 2 × E 2) ↦ p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hp3 : Continuous (fun p : Mat 3 2 × (E 2 × E 2 × E 2) ↦ p.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hEy_meas : MeasurableSet Ey := by
    dsimp only [Ey]
    refine lc_measurableSet_and (lc_measurableSet_wbox2.preimage hp1.measurable) ?_
    refine lc_measurableSet_and (lc_measurableSet_wbox2.preimage hp2.measurable) ?_
    refine lc_measurableSet_and (lc_measurableSet_wbox2.preimage hp3.measurable) ?_
    refine lc_measurableSet_and
      (isClosed_le continuous_const (lc_continuous_tri.comp continuous_snd).abs).measurableSet ?_
    refine lc_measurableSet_and (measurableSet_le measurable_const (hfib_m _ hp1)) ?_
    refine lc_measurableSet_and (measurableSet_le measurable_const (hfib_m _ hp2)) ?_
    exact measurableSet_le measurable_const (hfib_m _ hp3)
  refine ⟨hEy_meas, ?_⟩
  have hEy_aem : AEMeasurable
      (Function.uncurry fun B t ↦ Ey.indicator (1 : (Mat 3 2 × E 2 × E 2 × E 2) → ℝ≥0∞) (B, t))
      ((volume : Measure (Mat 3 2)).prod μ₃) :=
    (lc_measurable_ind1 hEy_meas).aemeasurable
  rw [lintegral_lintegral_swap hEy_aem]
  set δ := c₃ * β ^ (3 / 2 : ℝ)
  have hδ : 0 < δ := mul_pos hc₃ (Real.rpow_pos_of_pos hβ _)
  have hδ_sq : δ⁻¹ ^ 2 = c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) := by
    simp only [δ, mul_inv, mul_pow]
    rw [← Real.rpow_neg hβ.le, ← Real.rpow_natCast (β ^ (-(3 / 2 : ℝ))) 2,
      ← Real.rpow_mul hβ.le, show -(3 / 2 : ℝ) * (2 : ℕ) = -3 by norm_num]
  have hinner : ∀ t : E 2 × E 2 × E 2, ∫⁻ B : Mat 3 2, Ey.indicator 1 (B, t) ≤
      (wbox 2 ×ˢ (wbox 2 ×ˢ wbox 2)).indicator
        (fun _ ↦ ENNReal.ofReal (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) t := by
    intro t
    by_cases ht : t.1 ∈ wbox 2 ∧ t.2.1 ∈ wbox 2 ∧ t.2.2 ∈ wbox 2 ∧ δ ≤ |tri t.1 t.2.1 t.2.2|
    · rcases ht with ⟨hw1, hw2, hw3, htri⟩
      have ht_mem : t ∈ wbox 2 ×ˢ (wbox 2 ×ˢ wbox 2) := ⟨hw1, hw2, hw3⟩
      simp only [indicator_of_mem ht_mem]
      have htri_pos : 0 < |tri t.1 t.2.1 t.2.2| := lt_of_lt_of_le hδ htri
      have htri_ne : tri t.1 t.2.1 t.2.2 ≠ 0 := abs_ne_zero.mp htri_pos.ne'
      let A1 : Set (E 2) := {v | h ^ (C + ε) ≤ fib1 (f y) t.1 v}
      let A2 : Set (E 2) := {v | h ^ (C + ε) ≤ fib1 (f y) t.2.1 v}
      let A3 : Set (E 2) := {v | h ^ (C + ε) ≤ fib1 (f y) t.2.2 v}
      have hA1 : MeasurableSet A1 :=
        measurableSet_le measurable_const
          ((lc_measurable_fib1 (hs.meas y)).comp (measurable_const.prodMk measurable_id))
      have hA2 : MeasurableSet A2 :=
        measurableSet_le measurable_const
          ((lc_measurable_fib1 (hs.meas y)).comp (measurable_const.prodMk measurable_id))
      have hA3 : MeasurableSet A3 :=
        measurableSet_le measurable_const
          ((lc_measurable_fib1 (hs.meas y)).comp (measurable_const.prodMk measurable_id))
      let ψ : E 2 → E 2 → E 2 → ℝ≥0∞ :=
        fun v₁ v₂ v₃ ↦ (A1.indicator 1 v₁ * A2.indicator 1 v₂) * A3.indicator 1 v₃
      have hψ_meas : Measurable fun p : E 2 × E 2 × E 2 ↦ ψ p.1 p.2.1 p.2.2 := by
        refine (((lc_measurable_ind1 hA1).comp measurable_fst).mul
          ((lc_measurable_ind1 hA2).comp (measurable_fst.comp measurable_snd))).mul
          ((lc_measurable_ind1 hA3).comp (measurable_snd.comp measurable_snd))
      have heq_B : ∀ B : Mat 3 2, Ey.indicator 1 (B, t) = ψ (slope B t.1) (slope B t.2.1) (slope B t.2.2) := by
        intro B
        have htri' : c₃ * β ^ (3 / 2 : ℝ) ≤ |tri t.1 t.2.1 t.2.2| := htri
        by_cases h1 : h ^ (C + ε) ≤ fib1 (f y) t.1 (slope B t.1) <;>
          by_cases h2 : h ^ (C + ε) ≤ fib1 (f y) t.2.1 (slope B t.2.1) <;>
          by_cases h3 : h ^ (C + ε) ≤ fib1 (f y) t.2.2 (slope B t.2.2) <;>
          simp [Ey, ψ, A1, A2, A3, hw1, hw2, hw3, htri', h1, h2, h3]
      simp_rw [heq_B]
      rw [lintegral_three t.1 t.2.1 t.2.2 htri_ne ψ hψ_meas]
      have hprod : ∫⁻ v₁, ∫⁻ v₂, ∫⁻ v₃, ψ v₁ v₂ v₃ = volume A1 * volume A2 * volume A3 := by
        have h3 : ∀ v₁ v₂, ∫⁻ v₃, ψ v₁ v₂ v₃ = (A1.indicator 1 v₁ * A2.indicator 1 v₂) * volume A3 := by
          intro v₁ v₂
          exact (lintegral_const_mul _ (lc_measurable_ind1 hA3)).trans
            (by rw [lintegral_indicator_one hA3])
        simp_rw [h3]
        have h2 : ∀ v₁, ∫⁻ v₂, (A1.indicator 1 v₁ * A2.indicator 1 v₂) * volume A3 =
            A1.indicator 1 v₁ * volume A2 * volume A3 := by
          intro v₁
          have heq : ∀ v₂, A1.indicator 1 v₁ * A2.indicator 1 v₂ * volume A3 =
              (A1.indicator 1 v₁ * volume A3) * A2.indicator 1 v₂ := fun v₂ ↦ by ring
          simp_rw [heq]
          rw [lintegral_const_mul _ (lc_measurable_ind1 hA2), lintegral_indicator_one hA2]
          ring
        simp_rw [h2]
        have heq1 : ∀ v₁, A1.indicator 1 v₁ * volume A2 * volume A3 =
            (volume A2 * volume A3) * A1.indicator 1 v₁ := fun v₁ ↦ by ring
        simp_rw [heq1]
        rw [lintegral_const_mul _ (lc_measurable_ind1 hA1), lintegral_indicator_one hA1]
        ring
      rw [hprod]
      have htri_inv : |tri t.1 t.2.1 t.2.2|⁻¹ ^ 2 ≤ c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) := by
        rw [← hδ_sq]
        have hinv : |tri t.1 t.2.1 t.2.2|⁻¹ ≤ δ⁻¹ :=
          inv_anti₀ hδ htri
        exact pow_le_pow_left₀ (inv_nonneg.mpr htri_pos.le) hinv 2
      have hEv1 : volume A1 ≤ ENNReal.ofReal (h ^ (D - C - 2 * ε)) := lc_volume_Ev_le hs hy hym t.1
      have hEv2 : volume A2 ≤ ENNReal.ofReal (h ^ (D - C - 2 * ε)) := lc_volume_Ev_le hs hy hym t.2.1
      have hEv3 : volume A3 ≤ ENNReal.ofReal (h ^ (D - C - 2 * ε)) := lc_volume_Ev_le hs hy hym t.2.2
      calc ENNReal.ofReal (|tri t.1 t.2.1 t.2.2|⁻¹ ^ 2) * (volume A1 * volume A2 * volume A3)
          ≤ ENNReal.ofReal (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ)) *
              (ENNReal.ofReal (h ^ (D - C - 2 * ε)) * ENNReal.ofReal (h ^ (D - C - 2 * ε)) *
                ENNReal.ofReal (h ^ (D - C - 2 * ε))) := by
            gcongr
        _ = ENNReal.ofReal (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε))) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.h_pos.le _),
              ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs.h_pos.le _) (Real.rpow_nonneg hs.h_pos.le _)),
              ← Real.rpow_add hs.h_pos, ← Real.rpow_add hs.h_pos,
              ← ENNReal.ofReal_mul (by positivity),
              show (D - C - 2 * ε) + (D - C - 2 * ε) + (D - C - 2 * ε) =
                3 * (D - C - 2 * ε) by ring]
    · have hzero : ∀ B : Mat 3 2, Ey.indicator 1 (B, t) = (0 : ℝ≥0∞) := by
        intro B
        have hnot : (B, t) ∉ Ey := by
          intro hmem
          exact ht ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1⟩
        simp [hnot]
      simp_rw [hzero]
      simp
  calc ∫⁻ t, ∫⁻ B : Mat 3 2, Ey.indicator 1 (B, t) ∂volume ∂μ₃
      ≤ ∫⁻ t, (wbox 2 ×ˢ (wbox 2 ×ˢ wbox 2)).indicator
          (fun _ ↦ ENNReal.ofReal (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) t ∂μ₃ :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε))) *
          μ₃ (wbox 2 ×ˢ (wbox 2 ×ˢ wbox 2)) :=
        lintegral_indicator_const
          (lc_measurableSet_wbox2.prod (lc_measurableSet_wbox2.prod lc_measurableSet_wbox2)) _
    _ = ENNReal.ofReal ((volume.real (wbox 2)) ^ 3 *
          (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) := by
        have hw_nn : 0 ≤ volume.real (wbox 2) := ENNReal.toReal_nonneg
        have hX_nn : 0 ≤ c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)) := by
          have hh_nn : 0 ≤ h := hs.h_pos.le
          positivity
        simp only [μ₃, Measure.prod_prod]
        have hw_eq : volume (wbox 2) = ENNReal.ofReal (volume.real (wbox 2)) :=
          (ENNReal.ofReal_toReal lc_volume_wbox2_lt_top.ne).symm
        rw [hw_eq, ← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul hw_nn,
          ← ENNReal.ofReal_mul hX_nn]
        congr 1
        ring

/-! ### Main theorem -/

/-- For cells as `line_select` gives them, at a small scale and up to a small error, the count with lines gives
a linear inequality between the exponents. -/
theorem line_count : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ ε : ℝ, 0 < ε → K₀ * ε ≤ 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ ε →
    ∀ R : ℝ, 10 ≤ R → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (a D C l c₂ h : ℝ) (X : Finset (Z 3 2))
      (f : Z 3 2 → Mat 3 2 → ℝ) (G : Z 3 2 → Set (Mat 3 2 × E 2)), h < h₀ → 0 ≤ a → a ≤ 4 →
      0 ≤ D → D ≤ 6 → 0 ≤ C → C ≤ 10 → 1 / 10 ≤ l → l ≤ 5 → 0 ≤ c₂ → c₂ ≤ 10 →
      LineScale a D C l c₂ ε η R h X f G →
        -(K₀ * ε) ≤ 19 * C - 5 * a - 7 * D - 3.492 - (10 - 3.492) * l - 6 * c₂ := by
  rcases line_fresh with ⟨Kf, hKf_one, hfresh⟩
  rcases three_points with ⟨c₃, hc₃_pos, hthree⟩
  refine ⟨10 * Kf + 40, by linarith, fun ε hε hK₀ε η hη hηε R hR ↦ ?_⟩
  have hKfε : Kf * ε ≤ 1 / 100 := by nlinarith
  rcases hfresh ε hε hKfε η hη hηε R hR with ⟨h₁, hh₁_pos, hfresh_use⟩
  set C_step3 : ℝ := 2 * volume.real (wbox 2) * volume.real (box 3 2 1) + 1
  have hC3_pos : 0 < C_step3 := by
    have : 0 ≤ volume.real (wbox 2) := ENNReal.toReal_nonneg
    have : 0 ≤ volume.real (box 3 2 1) := ENNReal.toReal_nonneg
    positivity
  set C_tot : ℝ := 2 * lcBallConst * (2 : ℝ) ^ (3.492 : ℝ) * volume.real (box 3 2 1) *
    (volume.real (wbox 2)) ^ 3 * c₃⁻¹ ^ 2
  have hC_ball_nonneg : 0 ≤ lcBallConst := by unfold lcBallConst; positivity
  have hC_tot_nonneg : 0 ≤ C_tot := by
    have : 0 ≤ volume.real (wbox 2) := ENNReal.toReal_nonneg
    have : 0 ≤ volume.real (box 3 2 1) := ENNReal.toReal_nonneg
    positivity
  set C_step5 : ℝ := c₃⁻¹ * C_tot + 1
  have hC5_pos : 0 < C_step5 := by positivity
  set h₀ : ℝ := min h₁ (min ((32 : ℝ) ^ (-100 : ℝ)) (min (C_step3 ^ (-ε⁻¹)) (C_step5 ^ (-ε⁻¹))))
  have hh₀_pos : 0 < h₀ := by
    refine lt_min hh₁_pos (lt_min (Real.rpow_pos_of_pos (by norm_num) _)
      (lt_min (Real.rpow_pos_of_pos hC3_pos _) (Real.rpow_pos_of_pos hC5_pos _)))
  refine ⟨h₀, hh₀_pos, fun a D C l c₂ h X f G hh ha0 ha4 hD0 hD6 hC0 hC10 hl1 hl5 hc20 hc210 hs ↦ ?_⟩
  have hh_lt_h1 : h < h₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh_le_32 : h ≤ (32 : ℝ) ^ (-100 : ℝ) :=
    le_of_lt (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_le_C3 : h ≤ C_step3 ^ (-ε⁻¹) :=
    le_of_lt (lt_of_lt_of_le hh
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
  have hh_le_C5 : h ≤ C_step5 ^ (-ε⁻¹) :=
    le_of_lt (lt_of_lt_of_le hh
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)))
  rcases hfresh_use a D C l c₂ h X f G hh_lt_h1 ha0 ha4 hD0 hD6 hC0 hC10 hl1 hl5 hc20 hc210 hs with
    ⟨ρ, hρ_lo, hρ_hi, hκ_le, hL_lo⟩
  have hh_pos : 0 < h := hs.h_pos
  have hw_nn : 0 ≤ volume.real (wbox 2) := ENNReal.toReal_nonneg
  have hb_nn : 0 ≤ volume.real (box 3 2 1) := ENNReal.toReal_nonneg
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos hs.h_pos _) hρ_lo
  have h32h : 32 * h ≤ ρ := by
    have h1 : h ^ (1 / 100 : ℝ) ≤ (32 : ℝ)⁻¹ := by
      calc h ^ (1 / 100 : ℝ)
          ≤ ((32 : ℝ) ^ (-100 : ℝ)) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow hs.h_pos.le hh_le_32 (by norm_num)
        _ = (32 : ℝ) ^ ((-100 : ℝ) * (1 / 100 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (32 : ℝ) ^ (-1 : ℝ) := by rw [show (-100 : ℝ) * (1 / 100 : ℝ) = -1 by norm_num]
        _ = (32 : ℝ)⁻¹ := Real.rpow_neg_one 32
    have h2 : 32 * h ^ (1 / 100 : ℝ) ≤ 1 := by linarith
    have h3 : h = h ^ (99 / 100 : ℝ) * h ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hs.h_pos, show (99 / 100 : ℝ) + (1 / 100 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    calc 32 * h = 32 * (h ^ (99 / 100 : ℝ) * h ^ (1 / 100 : ℝ)) := by rw [← h3]
      _ = h ^ (99 / 100 : ℝ) * (32 * h ^ (1 / 100 : ℝ)) := by ring
      _ ≤ h ^ (99 / 100 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hs.h_pos.le _)
      _ = h ^ (99 / 100 : ℝ) := mul_one _
      _ ≤ ρ := hρ_lo
  have hStep3_small : 2 * volume.real (wbox 2) * volume.real (box 3 2 1) * h ^ ε ≤ 1 := by
    have hpow : h ^ ε ≤ C_step3⁻¹ := by
      calc h ^ ε ≤ (C_step3 ^ (-ε⁻¹)) ^ ε := Real.rpow_le_rpow hs.h_pos.le hh_le_C3 hε.le
        _ = C_step3 ^ ((-ε⁻¹) * ε) := (Real.rpow_mul hC3_pos.le _ _).symm
        _ = C_step3 ^ (-1 : ℝ) := by rw [neg_mul, inv_mul_cancel₀ hε.ne']
        _ = C_step3⁻¹ := Real.rpow_neg_one C_step3
    calc 2 * volume.real (wbox 2) * volume.real (box 3 2 1) * h ^ ε
        ≤ C_step3 * C_step3⁻¹ := by
          have h1 : 2 * volume.real (wbox 2) * volume.real (box 3 2 1) ≤ C_step3 := by
            simp only [C_step3]; linarith
          exact mul_le_mul h1 hpow (Real.rpow_nonneg hs.h_pos.le _) hC3_pos.le
      _ = 1 := mul_inv_cancel₀ hC3_pos.ne'
  have hStep5_const : c₃⁻¹ * C_tot ≤ h ^ (-ε) := by
    have h1 : c₃⁻¹ * C_tot ≤ C_step5 := by simp only [C_step5]; linarith
    have h2 : C_step5 ≤ h ^ (-ε) := by
      calc C_step5 = C_step5 ^ (1 : ℝ) := (Real.rpow_one C_step5).symm
        _ = C_step5 ^ ((-ε⁻¹) * (-ε)) := by rw [neg_mul_neg, inv_mul_cancel₀ hε.ne']
        _ = (C_step5 ^ (-ε⁻¹)) ^ (-ε) := Real.rpow_mul hC5_pos.le _ _
        _ ≤ h ^ (-ε) := Real.rpow_le_rpow_of_nonpos hs.h_pos hh_le_C5 (by linarith)
    exact h1.trans h2
  -- Step 3: truncate `lcP ≥ β` and cube
  set P : ℝ := 3 * C - c₂ - l - a - D
  set K₁ : ℝ := Kf + 5
  set β : ℝ := h ^ (P + K₁ * ε)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hs.h_pos _
  set L : ℝ≥0∞ := freshL a D C ε R h ρ X f
  set L_small : ℝ≥0∞ := ∑ x ∈ X, ∑ y ∈ X, lcV a D C ε R h ρ X f x y *
    ∫⁻ B : Mat 3 2, {B | lcP C ε h f y B < ENNReal.ofReal β}.indicator
      (fun B ↦ ENNReal.ofReal (f x B) * lcP C ε h f y B) B
  set L_big : ℝ≥0∞ := ∑ x ∈ X, ∑ y ∈ X, lcV a D C ε R h ρ X f x y *
    ∫⁻ B : Mat 3 2, {B | ENNReal.ofReal β ≤ lcP C ε h f y B}.indicator
      (fun B ↦ ENNReal.ofReal (f x B) * lcP C ε h f y B) B
  set L_cube : ℝ≥0∞ := ∑ x ∈ X, ∑ y ∈ X, lcV a D C ε R h ρ X f x y *
    ∫⁻ B : Mat 3 2, {B | ENNReal.ofReal β ≤ lcP C ε h f y B}.indicator
      (fun B ↦ ENNReal.ofReal (f x B) * (lcP C ε h f y B) ^ 3) B
  have hL_eq : L = L_small + L_big := by
    simp only [L, L_small, L_big]
    rw [lc_freshL_eq a D C ε R h ρ X f hs.toCubeScale, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_add]
    congr 1
    have hP_m : Measurable (lcP C ε h f y) := lc_measurable_P C ε h (hs.meas y)
    have hfg_m : Measurable (fun B : Mat 3 2 ↦ ENNReal.ofReal (f x B) * lcP C ε h f y B) :=
      (hs.meas x).ennreal_ofReal.mul hP_m
    rw [← lintegral_add_left (hfg_m.indicator (measurableSet_lt hP_m measurable_const))]
    refine lintegral_congr fun B ↦ ?_
    by_cases hB : lcP C ε h f y B < ENNReal.ofReal β
    · have hB' : ¬ (ENNReal.ofReal β ≤ lcP C ε h f y B) := not_le.mpr hB
      simp [hB, hB']
    · have hB' : ENNReal.ofReal β ≤ lcP C ε h f y B := not_lt.mp hB
      simp [hB, hB']
  have hL_ne_top : L ≠ ⊤ := by
    rw [show L = ∑ x ∈ X, ∑ y ∈ X, lcV a D C ε R h ρ X f x y *
        ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) * lcP C ε h f y B from
      lc_freshL_eq a D C ε R h ρ X f hs.toCubeScale]
    refine ENNReal.sum_ne_top.mpr fun x hx ↦ ENNReal.sum_ne_top.mpr fun y _ ↦ ?_
    refine ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lc_step1 hs.toCubeScale hρ_pos h32h x y)) ?_
    have hI_le : ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) * lcP C ε h f y B ≤
        volume (wbox 2) * volume (box 3 2 1) := by
      calc ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) * lcP C ε h f y B
          ≤ ∫⁻ B : Mat 3 2, (box 3 2 1).indicator (fun _ ↦ volume (wbox 2)) B := by
            refine lintegral_mono fun B ↦ ?_
            by_cases hB : B ∈ box 3 2 1
            · simp only [indicator_of_mem hB]
              have hfx1 : ENNReal.ofReal (f x B) ≤ 1 := ENNReal.ofReal_le_one.mpr
                ((Finset.single_le_sum (fun z _ ↦ hs.nonneg z B) hx).trans (hs.mass B))
              have hP1 : lcP C ε h f y B ≤ volume (wbox 2) :=
                measure_mono fun w' hw' ↦ hw'.1
              calc ENNReal.ofReal (f x B) * lcP C ε h f y B
                  ≤ 1 * volume (wbox 2) := mul_le_mul' hfx1 hP1
                _ = volume (wbox 2) := one_mul _
            · simp [hB, hs.chart x B hB]
        _ = volume (wbox 2) * volume (box 3 2 1) :=
            lintegral_indicator_const (lc_measurableSet_box 3 2) _
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top lc_volume_wbox2_lt_top.ne (lc_volume_box_lt_top 3 2).ne) hI_le
  have hL_small_le : 2 * L_small ≤ ENNReal.ofReal (h ^ (C - c₂ - l + Kf * ε)) := by
    have h1 : L_small ≤ ∑ x ∈ X, (∑ y ∈ X, lcV a D C ε R h ρ X f x y) *
        (ENNReal.ofReal β * ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B)) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ ↦ mul_le_mul' le_rfl ?_
      calc ∫⁻ B : Mat 3 2, {B | lcP C ε h f y B < ENNReal.ofReal β}.indicator
              (fun B ↦ ENNReal.ofReal (f x B) * lcP C ε h f y B) B
          ≤ ∫⁻ B : Mat 3 2, ENNReal.ofReal β * ENNReal.ofReal (f x B) := by
            refine lintegral_mono fun B ↦ ?_
            by_cases hB : lcP C ε h f y B < ENNReal.ofReal β
            · have hB_mem : B ∈ {B | lcP C ε h f y B < ENNReal.ofReal β} := hB
              simp only [indicator_of_mem hB_mem]
              rw [mul_comm (ENNReal.ofReal β)]
              exact mul_le_mul' le_rfl hB.le
            · simp [hB]
        _ = ENNReal.ofReal β * ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) :=
            lintegral_const_mul _ (hs.meas x).ennreal_ofReal
    have h2 : L_small ≤ ENNReal.ofReal (volume.real (wbox 2) * h ^ (a + D - 2 * C - 4 * ε)) *
        ENNReal.ofReal β * ENNReal.ofReal (volume.real (box 3 2 1)) := by
      calc L_small
          ≤ ∑ x ∈ X, (∑ y ∈ X, lcV a D C ε R h ρ X f x y) *
              (ENNReal.ofReal β * ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B)) := h1
        _ ≤ ∑ x ∈ X, ENNReal.ofReal (volume.real (wbox 2) * h ^ (a + D - 2 * C - 4 * ε)) *
              (ENNReal.ofReal β * ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B)) :=
            Finset.sum_le_sum fun x hx ↦
              mul_le_mul' (lc_step2 hs.toCubeScale hR hx) le_rfl
        _ = ENNReal.ofReal (volume.real (wbox 2) * h ^ (a + D - 2 * C - 4 * ε)) *
              ENNReal.ofReal β * ∑ x ∈ X, ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (volume.real (wbox 2) * h ^ (a + D - 2 * C - 4 * ε)) *
              ENNReal.ofReal β * ENNReal.ofReal (volume.real (box 3 2 1)) :=
            mul_le_mul' le_rfl (lc_sum_lintegral_f_le hs.toCubeScale)
    calc 2 * L_small
        ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (volume.real (wbox 2) * h ^ (a + D - 2 * C - 4 * ε)) *
            ENNReal.ofReal β * ENNReal.ofReal (volume.real (box 3 2 1))) :=
          mul_le_mul' (show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num).le h2
      _ = ENNReal.ofReal ((2 * volume.real (wbox 2) * volume.real (box 3 2 1) * h ^ ε) *
            h ^ (C - c₂ - l + Kf * ε)) := by
          have hw_nn : 0 ≤ volume.real (wbox 2) := ENNReal.toReal_nonneg
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [β, P, K₁]
          have hexp : h ^ (a + D - 2 * C - 4 * ε) * h ^ (3 * C - c₂ - l - a - D + (Kf + 5) * ε) =
              h ^ ε * h ^ (C - c₂ - l + Kf * ε) := by
            rw [← Real.rpow_add hs.h_pos, ← Real.rpow_add hs.h_pos]
            congr 1; ring
          calc 2 * (volume.real (wbox 2) * h ^ (a + D - 2 * C - 4 * ε) *
                h ^ (3 * C - c₂ - l - a - D + (Kf + 5) * ε) * volume.real (box 3 2 1))
              = (2 * volume.real (wbox 2) * volume.real (box 3 2 1)) *
                (h ^ (a + D - 2 * C - 4 * ε) *
                  h ^ (3 * C - c₂ - l - a - D + (Kf + 5) * ε)) := by ring
            _ = (2 * volume.real (wbox 2) * volume.real (box 3 2 1)) *
                (h ^ ε * h ^ (C - c₂ - l + Kf * ε)) := by rw [hexp]
            _ = (2 * volume.real (wbox 2) * volume.real (box 3 2 1) * h ^ ε) *
                h ^ (C - c₂ - l + Kf * ε) := by ring
      _ ≤ ENNReal.ofReal (1 * h ^ (C - c₂ - l + Kf * ε)) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hStep3_small (Real.rpow_nonneg hs.h_pos.le _))
      _ = ENNReal.ofReal (h ^ (C - c₂ - l + Kf * ε)) := by rw [one_mul]
  have hL_big_lo : ENNReal.ofReal (h ^ (C - c₂ - l + Kf * ε)) ≤ 2 * L_big := by
    have h2small : L_small + L_small ≤ L_small + L_big := by
      calc L_small + L_small = 2 * L_small := (two_mul L_small).symm
        _ ≤ ENNReal.ofReal (h ^ (C - c₂ - l + Kf * ε)) := hL_small_le
        _ ≤ L := hL_lo
        _ = L_small + L_big := hL_eq
    have hsmall_ne_top : L_small ≠ ⊤ :=
      ne_top_of_le_ne_top hL_ne_top (hL_eq ▸ le_self_add)
    have hsb : L_small ≤ L_big := (ENNReal.add_le_add_iff_left hsmall_ne_top).mp h2small
    calc ENNReal.ofReal (h ^ (C - c₂ - l + Kf * ε))
        ≤ L := hL_lo
      _ = L_small + L_big := hL_eq
      _ ≤ L_big + L_big := add_le_add hsb le_rfl
      _ = 2 * L_big := (two_mul L_big).symm
  have hL_cube_lo : ENNReal.ofReal (β ^ 2) * L_big ≤ L_cube := by
    simp only [L_big, L_cube]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    have hP_m : Measurable (lcP C ε h f y) := lc_measurable_P C ε h (hs.meas y)
    have hint_m : Measurable ({B : Mat 3 2 | ENNReal.ofReal β ≤ lcP C ε h f y B}.indicator
        (fun B ↦ ENNReal.ofReal (f x B) * lcP C ε h f y B)) :=
      ((hs.meas x).ennreal_ofReal.mul hP_m).indicator (measurableSet_le measurable_const hP_m)
    rw [← lintegral_const_mul _ hint_m]
    refine lintegral_mono fun B ↦ ?_
    by_cases hB : ENNReal.ofReal β ≤ lcP C ε h f y B
    · have hB_mem : B ∈ {B | ENNReal.ofReal β ≤ lcP C ε h f y B} := hB
      simp only [indicator_of_mem hB_mem]
      rw [ENNReal.ofReal_pow hβ_pos.le 2]
      calc ENNReal.ofReal β ^ 2 * (ENNReal.ofReal (f x B) * lcP C ε h f y B)
          = ENNReal.ofReal (f x B) * (ENNReal.ofReal β ^ 2 * lcP C ε h f y B) := by ring
        _ ≤ ENNReal.ofReal (f x B) * (lcP C ε h f y B ^ 2 * lcP C ε h f y B) := by gcongr
        _ = ENNReal.ofReal (f x B) * lcP C ε h f y B ^ 3 := by ring
    · simp [hB]
  -- Step 4: upper bound on `ENNReal.ofReal c₃ * L_cube`
  let Y : Finset (Z 3 2) := X.filter (fun y ↦ h ^ (D + ε) ≤ ∫ A, f y A ∧ ∫ A, f y A ≤ h ^ (D - ε))
  have hY_card : (Y.card : ℝ≥0∞) ≤ ENNReal.ofReal (volume.real (box 3 2 1) * h ^ (-D - ε)) := by
    have hY_mul : (Y.card : ℝ≥0∞) * ENNReal.ofReal (h ^ (D + ε)) ≤
        ENNReal.ofReal (volume.real (box 3 2 1)) := by
      calc (Y.card : ℝ≥0∞) * ENNReal.ofReal (h ^ (D + ε))
          = ∑ _y ∈ Y, ENNReal.ofReal (h ^ (D + ε)) := by simp
        _ ≤ ∑ y ∈ Y, ENNReal.ofReal (∫ A, f y A) :=
            Finset.sum_le_sum fun y hy ↦ ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hy).2.1
        _ = ∑ y ∈ Y, ∫⁻ A, ENNReal.ofReal (f y A) := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            exact ofReal_integral_eq_lintegral_ofReal
              (lc_integrable_f hs.toCubeScale (Finset.mem_filter.mp hy).1)
              (ae_of_all _ (hs.nonneg y))
        _ ≤ ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ X)
        _ ≤ ENNReal.ofReal (volume.real (box 3 2 1)) := lc_sum_lintegral_f_le hs.toCubeScale
    have hmul := mul_le_mul' hY_mul (le_refl (ENNReal.ofReal (h ^ (-D - ε))))
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.h_pos.le _),
      ← Real.rpow_add hs.h_pos, show D + ε + (-D - ε) = 0 by ring, Real.rpow_zero,
      ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul hb_nn] at hmul
    exact hmul
  let μ₃ : Measure (E 2 × E 2 × E 2) :=
    (volume : Measure (E 2)).prod ((volume : Measure (E 2)).prod volume)
  have hL_cube_hi : ENNReal.ofReal c₃ * L_cube ≤
      ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) *
      ENNReal.ofReal (volume.real (box 3 2 1) * h ^ (-D - ε)) *
      ENNReal.ofReal ((volume.real (wbox 2)) ^ 3 *
        (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) := by
    have hY_sum : L_cube = ∑ y ∈ Y, ∑ x ∈ X, lcV a D C ε R h ρ X f x y *
        ∫⁻ B : Mat 3 2, {B | ENNReal.ofReal β ≤ lcP C ε h f y B}.indicator
          (fun B ↦ ENNReal.ofReal (f x B) * (lcP C ε h f y B) ^ 3) B := by
      simp only [L_cube]
      rw [Finset.sum_comm]
      refine (Finset.sum_filter_of_ne fun y _ hne ↦ ?_).symm
      by_contra hnotY
      apply hne
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hV0 : lcV a D C ε R h ρ X f x y = 0 := lcV_eq_zero fun w v hA ↦ by
        rcases hA with ⟨_, _, _, _, _, _, _, _, hcy⟩
        exact hnotY hcy
      simp [hV0]
    rw [hY_sum, Finset.mul_sum]
    have hterm_y : ∀ y ∈ Y,
        ENNReal.ofReal c₃ * (∑ x ∈ X, lcV a D C ε R h ρ X f x y *
          ∫⁻ B : Mat 3 2, {B | ENNReal.ofReal β ≤ lcP C ε h f y B}.indicator
            (fun B ↦ ENNReal.ofReal (f x B) * (lcP C ε h f y B) ^ 3) B) ≤
        ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) *
          ENNReal.ofReal ((volume.real (wbox 2)) ^ 3 *
            (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) := by
      intro y hyY
      have hyX : y ∈ X := (Finset.mem_filter.mp hyY).1
      have hym : ∫ A, f y A ≤ h ^ (D - ε) := (Finset.mem_filter.mp hyY).2.2
      let Ey : Set (Mat 3 2 × (E 2 × E 2 × E 2)) :=
        {p | p.2.1 ∈ wbox 2 ∧ p.2.2.1 ∈ wbox 2 ∧ p.2.2.2 ∈ wbox 2 ∧
          c₃ * β ^ (3 / 2 : ℝ) ≤ |tri p.2.1 p.2.2.1 p.2.2.2| ∧
          h ^ (C + ε) ≤ fib1 (f y) p.2.1 (slope p.1 p.2.1) ∧
          h ^ (C + ε) ≤ fib1 (f y) p.2.2.1 (slope p.1 p.2.2.1) ∧
          h ^ (C + ε) ≤ fib1 (f y) p.2.2.2 (slope p.1 p.2.2.2)}
      have hEy_and := lc_three_integral_le (D := D) (C := C) hs.toCubeScale hc₃_pos hβ_pos hyX hym
      have hEy_meas : MeasurableSet Ey := hEy_and.1
      have hEy_int : ∫⁻ B : Mat 3 2, ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ ≤
          ENNReal.ofReal ((volume.real (wbox 2)) ^ 3 *
            (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) := hEy_and.2
      have hG_meas : Measurable (fun B : Mat 3 2 ↦ ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃) :=
        (lc_measurable_ind1 hEy_meas).lintegral_prod_right'
      have hpt_three : ∀ x ∈ X, ∀ B : Mat 3 2,
          ENNReal.ofReal c₃ * ({B | ENNReal.ofReal β ≤ lcP C ε h f y B}.indicator
            (fun B ↦ ENNReal.ofReal (f x B) * (lcP C ε h f y B) ^ 3) B) ≤
          ENNReal.ofReal (f x B) * ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ := by
        intro x _ B
        by_cases hB : ENNReal.ofReal β ≤ lcP C ε h f y B
        · have hB_mem : B ∈ {B | ENNReal.ofReal β ≤ lcP C ε h f y B} := hB
          simp only [indicator_of_mem hB_mem]
          have hS_meas : MeasurableSet (lcS C ε h f y B) := lc_measurableSet_S C ε h (hs.meas y) B
          have hS_sub : lcS C ε h f y B ⊆ wbox 2 := fun w' hw' ↦ hw'.1
          have hS_fin : volume (lcS C ε h f y B) ≠ ⊤ :=
            ne_top_of_le_ne_top lc_volume_wbox2_lt_top.ne (measure_mono hS_sub)
          have hP_eq : lcP C ε h f y B = ENNReal.ofReal (volume.real (lcS C ε h f y B)) := by
            unfold lcP
            rw [Measure.real, ENNReal.ofReal_toReal hS_fin]
          have hβ_le_real : β ≤ volume.real (lcS C ε h f y B) := by
            rw [hP_eq] at hB
            exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hB
          have h3 := hthree (lcS C ε h f y B) hS_meas hS_sub
          have hsub_t : {t : E 2 × E 2 × E 2 | t.1 ∈ lcS C ε h f y B ∧ t.2.1 ∈ lcS C ε h f y B ∧
              t.2.2 ∈ lcS C ε h f y B ∧
              c₃ * (volume.real (lcS C ε h f y B)) ^ (3 / 2 : ℝ) ≤ |tri t.1 t.2.1 t.2.2|} ⊆
              {t : E 2 × E 2 × E 2 | (B, t) ∈ Ey} := by
            intro t ⟨ht1, ht2, ht3, htri⟩
            have hβ32 : c₃ * β ^ (3 / 2 : ℝ) ≤
                c₃ * (volume.real (lcS C ε h f y B)) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hβ_pos.le hβ_le_real (by norm_num)) hc₃_pos.le
            exact ⟨ht1.1, ht2.1, ht3.1, hβ32.trans htri, ht1.2, ht2.2, ht3.2⟩
          have hslice_meas : MeasurableSet {t : E 2 × E 2 × E 2 | (B, t) ∈ Ey} :=
            hEy_meas.preimage (measurable_const.prodMk measurable_id)
          have hslice_eq : μ₃ {t : E 2 × E 2 × E 2 | (B, t) ∈ Ey} =
              ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ := by
            rw [← lintegral_indicator_one hslice_meas]
            refine lintegral_congr fun t ↦ ?_
            by_cases ht : (B, t) ∈ Ey <;> simp [ht]
          have hS_nn : 0 ≤ volume.real (lcS C ε h f y B) := ENNReal.toReal_nonneg
          have hcP3 : ENNReal.ofReal c₃ * (lcP C ε h f y B) ^ 3 ≤
              ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ := by
            rw [hP_eq, ← ENNReal.ofReal_pow hS_nn 3,
              ← ENNReal.ofReal_mul hc₃_pos.le, ← hslice_eq]
            exact h3.trans (measure_mono hsub_t)
          calc ENNReal.ofReal c₃ * (ENNReal.ofReal (f x B) * lcP C ε h f y B ^ 3)
              = ENNReal.ofReal (f x B) * (ENNReal.ofReal c₃ * lcP C ε h f y B ^ 3) := by ring
            _ ≤ ENNReal.ofReal (f x B) * ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ :=
                mul_le_mul' le_rfl hcP3
        · simp [hB]
      have hball_B : ∀ B : Mat 3 2,
          ∑ x ∈ X, lcV a D C ε R h ρ X f x y * ENNReal.ofReal (f x B) ≤
          ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) := by
        intro B
        have hfilt : ∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ,
            lcV a D C ε R h ρ X f x y * ENNReal.ofReal (f x B) =
            ∑ x ∈ X, lcV a D C ε R h ρ X f x y * ENNReal.ofReal (f x B) := by
          refine Finset.sum_filter_of_ne fun x _ hne ↦ ?_
          have hVne : lcV a D C ε R h ρ X f x y ≠ 0 := left_ne_zero_of_mul hne
          by_contra hfar
          apply hVne
          exact lcV_eq_zero fun w v hA ↦ by
            rcases hA with ⟨_, _, hρ_hi, _⟩
            exact hfar hρ_hi
        rw [← hfilt]
        calc ∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ, lcV a D C ε R h ρ X f x y * ENNReal.ofReal (f x B)
            ≤ ∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ,
                ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4) * ENNReal.ofReal (f x B) :=
              Finset.sum_le_sum fun x _ ↦
                mul_le_mul' (lc_step1 hs.toCubeScale hρ_pos h32h x y) le_rfl
          _ = ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4) *
                ∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ, ENNReal.ofReal (f x B) := (Finset.mul_sum ..).symm
          _ = ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4) *
                ENNReal.ofReal (∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ, f x B) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hs.nonneg x B)]
          _ ≤ ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4) *
                ENNReal.ofReal (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ)) :=
              mul_le_mul' le_rfl
                (ENNReal.ofReal_le_ofReal (lc_ball_sum_le hs.toCubeScale hε hρ_lo hyX B))
          _ = ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
      rw [Finset.mul_sum]
      calc ∑ x ∈ X, ENNReal.ofReal c₃ * (lcV a D C ε R h ρ X f x y *
              ∫⁻ B : Mat 3 2, {B | ENNReal.ofReal β ≤ lcP C ε h f y B}.indicator
                (fun B ↦ ENNReal.ofReal (f x B) * (lcP C ε h f y B) ^ 3) B)
          ≤ ∑ x ∈ X, lcV a D C ε R h ρ X f x y *
              ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) * ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [mul_left_comm]
            refine mul_le_mul' le_rfl ?_
            have hP_m : Measurable (lcP C ε h f y) := lc_measurable_P C ε h (hs.meas y)
            have hint_m : Measurable ({B : Mat 3 2 | ENNReal.ofReal β ≤ lcP C ε h f y B}.indicator
                (fun B ↦ ENNReal.ofReal (f x B) * (lcP C ε h f y B) ^ 3)) :=
              ((hs.meas x).ennreal_ofReal.mul (hP_m.pow_const 3)).indicator
                (measurableSet_le measurable_const hP_m)
            rw [← lintegral_const_mul _ hint_m]
            exact lintegral_mono (hpt_three x hx)
        _ = ∑ x ∈ X, ∫⁻ B : Mat 3 2,
              (lcV a D C ε R h ρ X f x y * ENNReal.ofReal (f x B)) *
                ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hfxG : Measurable (fun B : Mat 3 2 ↦
                ENNReal.ofReal (f x B) * ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃) :=
              (hs.meas x).ennreal_ofReal.mul hG_meas
            rw [← lintegral_const_mul _ hfxG]
            refine lintegral_congr fun B ↦ by rw [mul_assoc]
        _ = ∫⁻ B : Mat 3 2, (∑ x ∈ X, lcV a D C ε R h ρ X f x y * ENNReal.ofReal (f x B)) *
              ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ := by
            have hterm_m : ∀ x ∈ X, Measurable (fun B : Mat 3 2 ↦
                (lcV a D C ε R h ρ X f x y * ENNReal.ofReal (f x B)) *
                  ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃) := fun x _ ↦
              ((measurable_const : Measurable fun _ : Mat 3 2 ↦ lcV a D C ε R h ρ X f x y).mul
                (hs.meas x).ennreal_ofReal).mul hG_meas
            rw [← lc_lintegral_finset_sum X hterm_m]
            refine lintegral_congr fun B ↦ by rw [Finset.sum_mul]
        _ ≤ ∫⁻ B : Mat 3 2,
              ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) *
                ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ :=
            lintegral_mono fun B ↦ mul_le_mul' (hball_B B) le_rfl
        _ = ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) *
              ∫⁻ B : Mat 3 2, ∫⁻ t, Ey.indicator 1 (B, t) ∂μ₃ :=
            lintegral_const_mul _ hG_meas
        _ ≤ ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) *
              ENNReal.ofReal ((volume.real (wbox 2)) ^ 3 *
                (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) :=
            mul_le_mul' le_rfl hEy_int
    calc ∑ y ∈ Y, ENNReal.ofReal c₃ * (∑ x ∈ X, lcV a D C ε R h ρ X f x y *
            ∫⁻ B : Mat 3 2, {B | ENNReal.ofReal β ≤ lcP C ε h f y B}.indicator
              (fun B ↦ ENNReal.ofReal (f x B) * (lcP C ε h f y B) ^ 3) B)
        ≤ ∑ _y ∈ Y,
            ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) *
              ENNReal.ofReal ((volume.real (wbox 2)) ^ 3 *
                (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) :=
          Finset.sum_le_sum hterm_y
      _ = ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) *
            (Y.card : ℝ≥0∞) *
            ENNReal.ofReal ((volume.real (wbox 2)) ^ 3 *
              (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) *
            ENNReal.ofReal (volume.real (box 3 2 1) * h ^ (-D - ε)) *
            ENNReal.ofReal ((volume.real (wbox 2)) ^ 3 *
              (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))) := by
          gcongr
  -- Step 5: combine lower and upper bounds and compare exponents
  have hcombined_enn :
      ENNReal.ofReal (c₃ * β ^ 2 * h ^ (C - c₂ - l + Kf * ε)) ≤
      ENNReal.ofReal (C_tot * ((h / ρ) ^ 4 * ρ ^ (3.492 : ℝ)) * h ^ (-ε) * h ^ (-D - ε) *
        β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε))) := by
    calc ENNReal.ofReal (c₃ * β ^ 2 * h ^ (C - c₂ - l + Kf * ε))
        = ENNReal.ofReal c₃ * (ENNReal.ofReal (β ^ 2) *
            ENNReal.ofReal (h ^ (C - c₂ - l + Kf * ε))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc₃_pos.le, mul_assoc]
      _ ≤ ENNReal.ofReal c₃ * (ENNReal.ofReal (β ^ 2) * (2 * L_big)) := by gcongr
      _ = 2 * (ENNReal.ofReal c₃ * (ENNReal.ofReal (β ^ 2) * L_big)) := by ring
      _ ≤ 2 * (ENNReal.ofReal c₃ * L_cube) := by gcongr
      _ ≤ ENNReal.ofReal 2 * (
            ENNReal.ofReal (lcBallConst * (h / ρ) ^ 4 * (h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ))) *
            ENNReal.ofReal (volume.real (box 3 2 1) * h ^ (-D - ε)) *
            ENNReal.ofReal ((volume.real (wbox 2)) ^ 3 *
              (c₃⁻¹ ^ 2 * β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε))))) :=
          mul_le_mul' (show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num).le hL_cube_hi
      _ = ENNReal.ofReal (C_tot * ((h / ρ) ^ 4 * ρ ^ (3.492 : ℝ)) * h ^ (-ε) * h ^ (-D - ε) *
            β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε))) := by
          have hw_nn : 0 ≤ volume.real (wbox 2) := ENNReal.toReal_nonneg
          have hb_nn : 0 ≤ volume.real (box 3 2 1) := ENNReal.toReal_nonneg
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ_pos.le]
          simp only [C_tot]
          ring
  have hcombined_real :
      c₃ * β ^ 2 * h ^ (C - c₂ - l + Kf * ε) ≤
      C_tot * ((h / ρ) ^ 4 * ρ ^ (3.492 : ℝ)) * h ^ (-ε) * h ^ (-D - ε) *
        β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)) := by
    refine (ENNReal.ofReal_le_ofReal_iff ?_).mp hcombined_enn
    have hh_nn : 0 ≤ h := hs.h_pos.le
    positivity
  have hκρ := lc_kappa_rho_le hs.h_pos hρ_pos hκ_le
  have hstep5_1 :
      c₃ * β ^ 2 * h ^ (C - c₂ - l + Kf * ε) ≤
      C_tot * h ^ (3.492 + (4 - 3.492) * (l - Kf * ε)) * h ^ (-ε) * h ^ (-D - ε) *
        β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)) := by
    refine hcombined_real.trans ?_
    have hh_nn : 0 ≤ h := hs.h_pos.le
    gcongr
  have hmul_pos : 0 < c₃⁻¹ * β ^ (3 : ℝ) := mul_pos (inv_pos.mpr hc₃_pos) (Real.rpow_pos_of_pos hβ_pos _)
  have hstep5_2 := mul_le_mul_of_nonneg_left hstep5_1 hmul_pos.le
  have hβ_lhs : c₃⁻¹ * β ^ (3 : ℝ) * (c₃ * β ^ 2 * h ^ (C - c₂ - l + Kf * ε)) =
      h ^ (5 * (P + K₁ * ε) + (C - c₂ - l + Kf * ε)) := by
    have hβ5 : β ^ (3 : ℝ) * β ^ (2 : ℕ) = h ^ (5 * (P + K₁ * ε)) := by
      rw [← Real.rpow_natCast β 2, ← Real.rpow_add hβ_pos, show (3 : ℝ) + (2 : ℕ) = 5 by norm_num]
      simp only [β]
      rw [← Real.rpow_mul hs.h_pos.le]
      congr 1; ring
    calc c₃⁻¹ * β ^ (3 : ℝ) * (c₃ * β ^ 2 * h ^ (C - c₂ - l + Kf * ε))
        = (c₃⁻¹ * c₃) * (β ^ (3 : ℝ) * β ^ 2) * h ^ (C - c₂ - l + Kf * ε) := by ring
      _ = 1 * h ^ (5 * (P + K₁ * ε)) * h ^ (C - c₂ - l + Kf * ε) := by
          rw [inv_mul_cancel₀ hc₃_pos.ne', hβ5]
      _ = h ^ (5 * (P + K₁ * ε) + (C - c₂ - l + Kf * ε)) := by
          rw [one_mul, ← Real.rpow_add hs.h_pos]
  have hβ_rhs :
      c₃⁻¹ * β ^ (3 : ℝ) *
        (C_tot * h ^ (3.492 + (4 - 3.492) * (l - Kf * ε)) * h ^ (-ε) * h ^ (-D - ε) *
          β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε))) =
      (c₃⁻¹ * C_tot) * h ^ (3.492 + (4 - 3.492) * (l - Kf * ε) + (-ε) + (-D - ε) +
        3 * (D - C - 2 * ε)) := by
    have hβ0 : β ^ (3 : ℝ) * β ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_add hβ_pos, add_neg_cancel, Real.rpow_zero]
    calc c₃⁻¹ * β ^ (3 : ℝ) *
          (C_tot * h ^ (3.492 + (4 - 3.492) * (l - Kf * ε)) * h ^ (-ε) * h ^ (-D - ε) *
            β ^ (-3 : ℝ) * h ^ (3 * (D - C - 2 * ε)))
        = (c₃⁻¹ * C_tot) * (β ^ (3 : ℝ) * β ^ (-3 : ℝ)) *
            (h ^ (3.492 + (4 - 3.492) * (l - Kf * ε)) * h ^ (-ε) * h ^ (-D - ε) *
              h ^ (3 * (D - C - 2 * ε))) := by ring
      _ = (c₃⁻¹ * C_tot) *
            h ^ (3.492 + (4 - 3.492) * (l - Kf * ε) + (-ε) + (-D - ε) +
              3 * (D - C - 2 * ε)) := by
          rw [hβ0, mul_one, ← Real.rpow_add hs.h_pos, ← Real.rpow_add hs.h_pos,
            ← Real.rpow_add hs.h_pos]
  rw [hβ_lhs, hβ_rhs] at hstep5_2
  have hstep5_3 :
      h ^ (5 * (P + K₁ * ε) + (C - c₂ - l + Kf * ε)) ≤
      h ^ (-ε + (3.492 + (4 - 3.492) * (l - Kf * ε) + (-ε) + (-D - ε) +
        3 * (D - C - 2 * ε))) := by
    calc h ^ (5 * (P + K₁ * ε) + (C - c₂ - l + Kf * ε))
        ≤ (c₃⁻¹ * C_tot) *
            h ^ (3.492 + (4 - 3.492) * (l - Kf * ε) + (-ε) + (-D - ε) +
              3 * (D - C - 2 * ε)) := hstep5_2
      _ ≤ h ^ (-ε) *
            h ^ (3.492 + (4 - 3.492) * (l - Kf * ε) + (-ε) + (-D - ε) +
              3 * (D - C - 2 * ε)) :=
          mul_le_mul_of_nonneg_right hStep5_const (Real.rpow_nonneg hs.h_pos.le _)
      _ = h ^ (-ε + (3.492 + (4 - 3.492) * (l - Kf * ε) + (-ε) + (-D - ε) +
            3 * (D - C - 2 * ε))) := (Real.rpow_add hs.h_pos _ _).symm
  have hexp := lc_exponent_le_of_rpow_le hs.h_pos hs.h_lt hstep5_3
  simp only [P, K₁] at hexp
  have hKfε_nn : 0 ≤ Kf * ε := mul_nonneg (by linarith) hε.le
  have h1 : (Kf + 5) * ε = Kf * ε + 5 * ε := by ring
  have h2 : (10 * Kf + 40) * ε = 10 * (Kf * ε) + 40 * ε := by ring
  rw [h1] at hexp
  rw [h2]
  linarith

end KPlane
