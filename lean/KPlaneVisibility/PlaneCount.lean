-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.PlaneFresh

/-!
# Two planes with a common column (9.12)

The count of Section 9.6.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise Classical

namespace KPlane

/-! ### Volumes, norms and real powers -/

private lemma pc_norm_E1 (u : E 1) : ‖u‖ = |u 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma pc_mem_closedBall_E1 {q₁ q₂ : E 1} {r : ℝ} :
    q₂ ∈ Metric.closedBall q₁ r ↔ |q₁ 0 - q₂ 0| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, pc_norm_E1, PiLp.sub_apply, abs_sub_comm]

private lemma pc_volume_closedBall_E {n : ℕ} (x : E n) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (E n)) (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ n) * (volume : Measure (E n)) (Metric.closedBall (0 : E n) 1) := by
  have h1 : Metric.closedBall x r = (fun y ↦ y + (-x)) ⁻¹' Metric.closedBall 0 r := by
    ext y
    simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
  have h2 : Metric.closedBall (0 : E n) r = r • Metric.closedBall (0 : E n) 1 := by
    ext y
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
    constructor
    · intro hy
      refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      exact (inv_mul_le_iff₀ hr).mpr (by simpa using hy)
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le hz
  rw [h1, measure_preimage_add_right, h2, Measure.addHaar_smul]
  simp [abs_of_pos hr, ENNReal.ofReal_pow hr.le, E, finrank_euclideanSpace_fin]

private lemma pc_volume_closedBall_pos (n : ℕ) :
    0 < (volume : Measure (E n)) (Metric.closedBall (0 : E n) 1) :=
  lt_of_lt_of_le
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one))
    (measure_mono Metric.ball_subset_closedBall)

private lemma pc_volume_wbox_lt_top (l : ℕ) : (volume : Measure (E l)) (wbox l) < ⊤ := by
  have hsub : wbox l ⊆ Metric.closedBall (0 : E l) √(l : ℝ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin l, ‖w i‖ ^ 2
        ≤ ∑ _i : Fin l, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          have hwi : |w i| ≤ 1 := hw i
          nlinarith [abs_nonneg (w i)]
      _ = (l : ℝ) := by simp
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

private lemma pc_volume_box_one (k m : ℕ) :
    (volume : Measure (Mat k m)) (box k m 1) = (2 : ℝ≥0∞) ^ (m * k) := by
  have h : (box k m 1 : Set (Fin m → Fin k → ℝ)) =
      Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1)) := by
    refine Set.ext fun (A : Fin m → Fin k → ℝ) ↦ ?_
    change (∀ i j, |A i j| ≤ 1) ↔
      A ∈ Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1))
    constructor
    · intro hA i _ j _
      exact abs_le.mp (hA i j)
    · intro hA i j
      exact abs_le.mpr (hA i (Set.mem_univ i) j (Set.mem_univ j))
  change (Measure.pi fun _ : Fin m ↦ (volume : Measure (Fin k → ℝ)))
    (box k m 1 : Set (Fin m → Fin k → ℝ)) = _
  rw [h, Measure.pi_pi]
  have h1 : (volume : Measure (Fin k → ℝ))
      (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1) = (2 : ℝ≥0∞) ^ k := by
    change (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    simp [Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num]
  rw [Finset.prod_const, h1, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm k m]

private lemma pc_volume_box_lt_top (k m : ℕ) : (volume : Measure (Mat k m)) (box k m 1) < ⊤ := by
  rw [pc_volume_box_one]
  exact ENNReal.pow_lt_top (by simp)

private lemma pc_ofReal_half_le {a : ℝ} (ha : 0 ≤ a) {I₁ I₂ : ℝ≥0∞}
    (hsum : ENNReal.ofReal a ≤ I₁ + I₂) (h1 : I₁ ≤ ENNReal.ofReal (a / 2)) :
    ENNReal.ofReal (a / 2) ≤ I₂ := by
  have hle : ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) ≤ ENNReal.ofReal (a / 2) + I₂ := by
    calc ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2)
        = ENNReal.ofReal (a / 2 + a / 2) := (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ = ENNReal.ofReal a := by congr 1; ring
      _ ≤ I₁ + I₂ := hsum
      _ ≤ ENNReal.ofReal (a / 2) + I₂ := add_le_add h1 le_rfl
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle

private lemma pc_rpow_eps_mul_le_one {M ε h : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hh : 0 < h)
    (hhM : h < M ^ (-(1 / ε))) : M * h ^ ε ≤ 1 := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hε0 : ε ≠ 0 := hε.ne'
  have h1 : h ^ ε ≤ (M ^ (-(1 / ε))) ^ ε := Real.rpow_le_rpow hh.le hhM.le hε.le
  rw [← Real.rpow_mul hM0.le] at h1
  have h2 : -(1 / ε) * ε = -1 := by field_simp
  rw [h2, Real.rpow_neg_one] at h1
  calc M * h ^ ε ≤ M * M⁻¹ := mul_le_mul_of_nonneg_left h1 hM0.le
    _ = 1 := mul_inv_cancel₀ hM0.ne'

private lemma pc_kappa_rho_bound {h ρ s l b K₁ ε : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hκ : h ^ (s - l - b + K₁ * ε) ≤ h / ρ) (hs : 3 < s) :
    (h / ρ) ^ 3 * ρ ^ s ≤ h ^ (s - (s - 3) * (s - l - b + K₁ * ε)) := by
  have hs3 : 0 < s - 3 := by linarith
  have hident : (h / ρ) ^ 3 * ρ ^ s = h ^ s * ((h / ρ) ^ (s - 3))⁻¹ := by
    rw [← Real.rpow_natCast (h / ρ) 3, Nat.cast_ofNat, Real.div_rpow hh.le hρ.le,
      Real.div_rpow hh.le hρ.le, inv_div]
    have hρ3 : ρ ^ (3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    have hh3 : h ^ (s - 3) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have hpow_h : h ^ (3 : ℝ) * h ^ (s - 3) = h ^ s := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hpow_ρ : ρ ^ (3 : ℝ) * ρ ^ (s - 3) = ρ ^ s := by
      rw [← Real.rpow_add hρ]; congr 1; ring
    field_simp
    rw [← hpow_h, ← hpow_ρ]
    ring
  rw [hident]
  have h1 : (h ^ (s - l - b + K₁ * ε)) ^ (s - 3) ≤ (h / ρ) ^ (s - 3) :=
    Real.rpow_le_rpow (Real.rpow_pos_of_pos hh _).le hκ hs3.le
  have h2 : ((h / ρ) ^ (s - 3))⁻¹ ≤ ((h ^ (s - l - b + K₁ * ε)) ^ (s - 3))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hh _) _) h1
  calc h ^ s * ((h / ρ) ^ (s - 3))⁻¹
      ≤ h ^ s * ((h ^ (s - l - b + K₁ * ε)) ^ (s - 3))⁻¹ :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hh _).le
    _ = h ^ s * h ^ (-((s - l - b + K₁ * ε) * (s - 3))) := by
        rw [← Real.rpow_mul hh.le, ← Real.rpow_neg hh.le]
    _ = h ^ (s - (s - 3) * (s - l - b + K₁ * ε)) := by
        rw [← Real.rpow_add hh]; congr 1; ring

/-! ### Measurability and fiber identities -/

private lemma pc_measurable_eval_E {n : ℕ} (i : Fin n) :
    Measurable (β := ℝ) fun x : E n ↦ x i :=
  (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable

private lemma pc_measurable_eval_mat {k m : ℕ} (i : Fin m) (j : Fin k) :
    Measurable fun A : Mat k m ↦ A i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma pc_measurableSet_wbox (l : ℕ) : MeasurableSet (wbox l) := by
  have h : wbox l = ⋂ i : Fin l, {w : E l | |w i| ≤ 1} := by
    ext w; simp [wbox]
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (continuous_abs.measurable.comp (pc_measurable_eval_E i)) measurable_const

private lemma pc_measurableSet_box (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) := by
  have h : box k m b = ⋂ i : Fin m, ⋂ j : Fin k, {A : Mat k m | |A i j| ≤ b} := by
    ext A; simp [box]
  rw [h]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_le (continuous_abs.measurable.comp (pc_measurable_eval_mat i j)) measurable_const

private lemma pc_measurable_tailC {l m : ℕ} : Measurable (tailC (l := l) (m := m)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun c ↦ pc_measurable_eval_mat i c.succ

private lemma pc_measurable_slope {l m : ℕ} :
    Measurable fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  refine ((pc_measurable_eval_mat i 0).comp measurable_fst).add ?_
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((pc_measurable_eval_mat i j.succ).comp measurable_fst).mul
      ((pc_measurable_eval_E j).comp measurable_snd)

private lemma pc_measurable_joinA_right {l m : ℕ} (w : E l) (v : E m) :
    Measurable fun B : Mat l m ↦ joinA w v B :=
  measurable_joinA.comp
    (show Measurable fun B : Mat l m ↦ ((w, v), B) from measurable_const.prodMk measurable_id)

private lemma pc_lintegral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : Measurable (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Measurable (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left hfi, ih hfs]

private lemma pc_joinA_mem_box {l m : ℕ} {w : E l} {v : E m} {B : Mat l m}
    (h : joinA w v B ∈ box (l + 1) m 1) : B ∈ box l m 1 := by
  intro i j
  have hij := h i j.succ
  simpa [joinA] using hij

private lemma pc_ofReal_fib1 {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) (w v : E 2) :
    ENNReal.ofReal (fib1 (f x) w v) = ∫⁻ B : Mat 2 2, ENNReal.ofReal (f x (joinA w v B)) := by
  haveI : IsFiniteMeasure ((volume : Measure (Mat 2 2)).restrict (box 2 2 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact pc_volume_box_lt_top 2 2⟩
  have hdom : Integrable ((box 2 2 1).indicator (fun _ : Mat 2 2 ↦ (1 : ℝ))) :=
    (integrable_indicator_iff (pc_measurableSet_box 2 2 1)).mpr (integrable_const (1 : ℝ))
  have hm : Measurable fun B : Mat 2 2 ↦ f x (joinA w v B) :=
    (hC.meas x).comp (pc_measurable_joinA_right w v)
  have hint : Integrable (fun B : Mat 2 2 ↦ f x (joinA w v B)) := by
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun B ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hC.nonneg x _)]
    by_cases hB : B ∈ box 2 2 1
    · rw [Set.indicator_apply, if_pos hB]
      calc f x (joinA w v B) ≤ ∑ y ∈ X, f y (joinA w v B) :=
            Finset.single_le_sum (fun y _ ↦ hC.nonneg y _) hx
        _ ≤ 1 := hC.mass _
    · rw [Set.indicator_apply, if_neg hB]
      have hnot : joinA w v B ∉ box 3 2 1 := fun h3 ↦ hB (pc_joinA_mem_box h3)
      rw [hC.chart x _ hnot]
  exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun B ↦ hC.nonneg x _)

private lemma pc_ofReal_fib2 {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) (w v : E 2) (q : E 1) (v' : E 2) :
    ENNReal.ofReal (fib2 (f x) w v q v') =
      ∫⁻ c : Mat 1 2, ENNReal.ofReal (f x (joinA w v (joinA q v' c))) := by
  haveI : IsFiniteMeasure ((volume : Measure (Mat 1 2)).restrict (box 1 2 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact pc_volume_box_lt_top 1 2⟩
  have hdom : Integrable ((box 1 2 1).indicator (fun _ : Mat 1 2 ↦ (1 : ℝ))) :=
    (integrable_indicator_iff (pc_measurableSet_box 1 2 1)).mpr (integrable_const (1 : ℝ))
  have hm : Measurable fun c : Mat 1 2 ↦ f x (joinA w v (joinA q v' c)) :=
    (hC.meas x).comp ((pc_measurable_joinA_right w v).comp (pc_measurable_joinA_right q v'))
  have hint : Integrable (fun c : Mat 1 2 ↦ f x (joinA w v (joinA q v' c))) := by
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hC.nonneg x _)]
    by_cases hc : c ∈ box 1 2 1
    · rw [Set.indicator_apply, if_pos hc]
      calc f x (joinA w v (joinA q v' c)) ≤ ∑ y ∈ X, f y (joinA w v (joinA q v' c)) :=
            Finset.single_le_sum (fun y _ ↦ hC.nonneg y _) hx
        _ ≤ 1 := hC.mass _
    · rw [Set.indicator_apply, if_neg hc]
      have hnot : joinA w v (joinA q v' c) ∉ box 3 2 1 :=
        fun h3 ↦ hc (pc_joinA_mem_box (pc_joinA_mem_box h3))
      rw [hC.chart x _ hnot]
  exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun c ↦ hC.nonneg x _)

private lemma pc_measurable_fib1 {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) :
    Measurable fun p : E 2 × E 2 ↦ fib1 (f x) p.1 p.2 := by
  have heq : (fun p : E 2 × E 2 ↦ fib1 (f x) p.1 p.2) =
      fun p ↦ (∫⁻ B : Mat 2 2, ENNReal.ofReal (f x (joinA p.1 p.2 B))).toReal := by
    funext p
    rw [← pc_ofReal_fib1 hC hx p.1 p.2,
      ENNReal.toReal_ofReal (show 0 ≤ fib1 (f x) p.1 p.2 from integral_nonneg fun B ↦ hC.nonneg x _)]
  rw [heq]
  have hm : Measurable fun q : (E 2 × E 2) × Mat 2 2 ↦ ENNReal.ofReal (f x (joinA q.1.1 q.1.2 q.2)) :=
    ENNReal.measurable_ofReal.comp ((hC.meas x).comp measurable_joinA)
  exact ENNReal.measurable_toReal.comp hm.lintegral_prod_right'

private lemma pc_measurable_fib2 {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) :
    Measurable fun p : (E 2 × E 2) × (E 1 × E 2) ↦ fib2 (f x) p.1.1 p.1.2 p.2.1 p.2.2 := by
  have heq : (fun p : (E 2 × E 2) × (E 1 × E 2) ↦ fib2 (f x) p.1.1 p.1.2 p.2.1 p.2.2) =
      fun p ↦ (∫⁻ c : Mat 1 2, ENNReal.ofReal (f x (joinA p.1.1 p.1.2 (joinA p.2.1 p.2.2 c)))).toReal := by
    funext p
    rw [← pc_ofReal_fib2 hC hx p.1.1 p.1.2 p.2.1 p.2.2,
      ENNReal.toReal_ofReal (show 0 ≤ fib2 (f x) p.1.1 p.1.2 p.2.1 p.2.2 from
        integral_nonneg fun c ↦ hC.nonneg x _)]
  rw [heq]
  have hm_in : Measurable fun t : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      joinA t.1.2.1 t.1.2.2 t.2 :=
    measurable_joinA.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm_out : Measurable fun t : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      ENNReal.ofReal (f x (joinA t.1.1.1 t.1.1.2 (joinA t.1.2.1 t.1.2.2 t.2))) :=
    ENNReal.measurable_ofReal.comp ((hC.meas x).comp
      (measurable_joinA.comp ((measurable_fst.comp measurable_fst).prodMk hm_in)))
  exact ENNReal.measurable_toReal.comp hm_out.lintegral_prod_right'

private lemma pc_measurable_fib2_v' {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) (w v : E 2) (q : E 1) :
    Measurable fun v' : E 2 ↦ fib2 (f x) w v q v' :=
  (pc_measurable_fib2 hC hx).comp
    (show Measurable fun v' : E 2 ↦ ((w, v), (q, v')) from
      measurable_const.prodMk (measurable_const.prodMk measurable_id))

private lemma pc_lintegral_fib2 {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) (w v : E 2) (q : E 1) :
    ∫⁻ v' : E 2, ENNReal.ofReal (fib2 (f x) w v q v') = ENNReal.ofReal (fib1 (f x) w v) := by
  simp_rw [pc_ofReal_fib2 hC hx]
  rw [pc_ofReal_fib1 hC hx]
  have hm : Measurable fun B : Mat 2 2 ↦ ENNReal.ofReal (f x (joinA w v B)) :=
    ENNReal.measurable_ofReal.comp ((hC.meas x).comp (pc_measurable_joinA_right w v))
  exact lintegral_joinA q (fun B : Mat 2 2 ↦ ENNReal.ofReal (f x (joinA w v B))) hm

private lemma pc_lintegral_fib1 {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) (w : E 2) :
    ∫⁻ v : E 2, ENNReal.ofReal (fib1 (f x) w v) = ∫⁻ A : Mat 3 2, ENNReal.ofReal (f x A) := by
  simp_rw [pc_ofReal_fib1 hC hx]
  exact lintegral_joinA w (fun A : Mat 3 2 ↦ ENNReal.ofReal (f x A))
    (ENNReal.measurable_ofReal.comp (hC.meas x))

private lemma pc_sum_lintegral_f_le {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) :
    ∑ x ∈ X, ∫⁻ A : Mat 3 2, ENNReal.ofReal (f x A) ≤ (volume : Measure (Mat 3 2)) (box 3 2 1) := by
  have hmf : ∀ x ∈ X, Measurable fun A : Mat 3 2 ↦ ENNReal.ofReal (f x A) :=
    fun x _ ↦ ENNReal.measurable_ofReal.comp (hC.meas x)
  rw [← pc_lintegral_finset_sum X hmf]
  calc ∫⁻ A : Mat 3 2, ∑ x ∈ X, ENNReal.ofReal (f x A)
      ≤ ∫⁻ A : Mat 3 2, (box 3 2 1).indicator (1 : Mat 3 2 → ℝ≥0∞) A := by
        refine lintegral_mono fun A ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hC.nonneg x A]
        by_cases hA : A ∈ box 3 2 1
        · rw [Set.indicator_apply, if_pos hA]
          exact (ENNReal.ofReal_le_ofReal (hC.mass A)).trans (by simp)
        · rw [Set.indicator_apply, if_neg hA]
          have h0 : ∑ x ∈ X, f x A = 0 :=
            Finset.sum_eq_zero fun x _ ↦ hC.chart x A hA
          simp [h0]
    _ = (volume : Measure (Mat 3 2)) (box 3 2 1) :=
        lintegral_indicator_one (pc_measurableSet_box 3 2 1)

private lemma pc_markov_fib2 {C ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) (w v : E 2) (q : E 1) :
    volume {v' : E 2 | h ^ (C + ε) ≤ fib2 (f x) w v q v'} ≤
      ENNReal.ofReal (h ^ (-(C + ε))) * ENNReal.ofReal (fib1 (f x) w v) := by
  set t := ENNReal.ofReal (h ^ (C + ε))
  have hm : Measurable fun v' : E 2 ↦ ENNReal.ofReal (fib2 (f x) w v q v') :=
    ENNReal.measurable_ofReal.comp (pc_measurable_fib2_v' hC hx w v q)
  have hmarkov : t * volume {v' : E 2 | h ^ (C + ε) ≤ fib2 (f x) w v q v'} ≤
      ENNReal.ofReal (fib1 (f x) w v) := by
    calc t * volume {v' : E 2 | h ^ (C + ε) ≤ fib2 (f x) w v q v'}
        ≤ t * volume {v' : E 2 | t ≤ ENNReal.ofReal (fib2 (f x) w v q v')} :=
          mul_le_mul' le_rfl (measure_mono fun v' hv' ↦ ENNReal.ofReal_le_ofReal hv')
      _ ≤ ∫⁻ v' : E 2, ENNReal.ofReal (fib2 (f x) w v q v') :=
          mul_meas_ge_le_lintegral₀ hm.aemeasurable t
      _ = ENNReal.ofReal (fib1 (f x) w v) := pc_lintegral_fib2 hC hx w v q
  have hinv : ENNReal.ofReal (h ^ (-(C + ε))) * t = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hC.h_pos _).le,
      ← Real.rpow_add hC.h_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc volume {v' : E 2 | h ^ (C + ε) ≤ fib2 (f x) w v q v'}
      = 1 * volume {v' : E 2 | h ^ (C + ε) ≤ fib2 (f x) w v q v'} := (one_mul _).symm
    _ = ENNReal.ofReal (h ^ (-(C + ε))) *
          (t * volume {v' : E 2 | h ^ (C + ε) ≤ fib2 (f x) w v q v'}) := by
        rw [← mul_assoc, hinv]
    _ ≤ ENNReal.ofReal (h ^ (-(C + ε))) * ENNReal.ofReal (fib1 (f x) w v) :=
        mul_le_mul' le_rfl hmarkov

/-! ### Shorthand and measurability for `AdmP`, `U`, and `p` -/

private noncomputable def pcU (a C c₁ ε R h ρ τ : ℝ) (X : Finset (Z 3 2))
    (f : Z 3 2 → Mat 3 2 → ℝ) (x y : Z 3 2) (w v : E 2) (q : E 1) : ℝ≥0∞ :=
  volume {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w v q v'}

private def pcPset (C ε h : ℝ) (f : Z 3 2 → Mat 3 2 → ℝ) (y : Z 3 2) (w : E 2) (B : Mat 3 2) :
    Set (E 1) :=
  {q' : E 1 | q' ∈ wbox 1 ∧ h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q' (slope (tailC B) q')}

private noncomputable def pcP (C ε h : ℝ) (f : Z 3 2 → Mat 3 2 → ℝ) (y : Z 3 2) (w : E 2)
    (B : Mat 3 2) : ℝ≥0∞ :=
  volume (pcPset C ε h f y w B)

private lemma pc_measurableSet_AdmP {a C c₁ ε R h ρ τ : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hC : CubeScale ε R h X f) {x y : Z 3 2}
    (hx : x ∈ X) (hy : y ∈ X) :
    MeasurableSet {p : ((E 2 × E 2) × E 1) × E 2 |
      AdmP a C c₁ ε R h ρ τ X f x y p.1.1.1 p.1.1.2 p.1.2 p.2} := by
  let re : ((E 2 × E 2) × E 1) × E 2 → (E 2 × E 2) × (E 1 × E 2) :=
    fun p ↦ (p.1.1, (p.1.2, p.2))
  have hre : Measurable re :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hq : ∀ z : Z 3 2, Measurable fun p : ((E 2 × E 2) × E 1) × E 2 ↦
      ‖quot p.1.2 p.2 (quot p.1.1.1 p.1.1.2 z)‖ := fun z ↦
    continuous_norm.measurable.comp (measurable_quot.comp
      (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_quot.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const))))
  have h1 : MeasurableSet {p : ((E 2 × E 2) × E 1) × E 2 | ρ ≤ ‖y - x‖} :=
    measurableSet_le measurable_const measurable_const
  have h2 : MeasurableSet {p : ((E 2 × E 2) × E 1) × E 2 | ‖y - x‖ ≤ 2 * ρ} :=
    measurableSet_le measurable_const measurable_const
  have h3 : MeasurableSet {p : ((E 2 × E 2) × E 1) × E 2 |
      τ * ρ ≤ |(y - x).1 1 - (y - x).1 0 * p.1.1.1 0|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (measurable_const.sub (measurable_const.mul
        ((pc_measurable_eval_E 0).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))))))
  have h4 : MeasurableSet {p : ((E 2 × E 2) × E 1) × E 2 |
      ‖quot p.1.2 p.2 (quot p.1.1.1 p.1.1.2 (y - x))‖ ≤ 4 * h} :=
    measurableSet_le (hq (y - x)) measurable_const
  have h5 : MeasurableSet {p : ((E 2 × E 2) × E 1) × E 2 |
      h ^ (C + ε) ≤ fib2 (f x) p.1.1.1 p.1.1.2 p.1.2 p.2} :=
    measurableSet_le measurable_const ((pc_measurable_fib2 hC hx).comp hre)
  have h6 : MeasurableSet {p : ((E 2 × E 2) × E 1) × E 2 |
      h ^ (C + ε) ≤ fib2 (f y) p.1.1.1 p.1.1.2 p.1.2 p.2} :=
    measurableSet_le measurable_const ((pc_measurable_fib2 hC hy).comp hre)
  have h7 : MeasurableSet {p : ((E 2 × E 2) × E 1) × E 2 |
      (∑ y' ∈ X with ‖quot p.1.2 p.2 (quot p.1.1.1 p.1.1.2 (y' - x))‖ ≤ R * h,
        fib2 (f y') p.1.1.1 p.1.1.2 p.1.2 p.2) ≤ h ^ (a - ε)} := by
    simp_rw [Finset.sum_filter]
    refine measurableSet_le (Finset.measurable_sum X fun y' hy' ↦ ?_) measurable_const
    exact Measurable.ite (measurableSet_le (hq (y' - x)) measurable_const)
      ((pc_measurable_fib2 hC hy').comp hre) measurable_const
  have h8 : MeasurableSet {p : ((E 2 × E 2) × E 1) × E 2 |
      fib1 (f x) p.1.1.1 p.1.1.2 ≤ h ^ (c₁ - ε)} :=
    measurableSet_le ((pc_measurable_fib1 hC hx).comp (measurable_fst.comp measurable_fst))
      measurable_const
  have h9 : MeasurableSet {p : ((E 2 × E 2) × E 1) × E 2 |
      fib1 (f y) p.1.1.1 p.1.1.2 ≤ h ^ (c₁ - ε)} :=
    measurableSet_le ((pc_measurable_fib1 hC hy).comp (measurable_fst.comp measurable_fst))
      measurable_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter (h8.inter h9)))))))

private lemma pc_measurable_U {a C c₁ ε R h ρ τ : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hC : CubeScale ε R h X f) {x y : Z 3 2}
    (hx : x ∈ X) (hy : y ∈ X) :
    Measurable fun t : (E 2 × E 2) × E 1 ↦ pcU a C c₁ ε R h ρ τ X f x y t.1.1 t.1.2 t.2 := by
  let S : Set (((E 2 × E 2) × E 1) × E 2) :=
    {p | AdmP a C c₁ ε R h ρ τ X f x y p.1.1.1 p.1.1.2 p.1.2 p.2}
  have hS : MeasurableSet S := pc_measurableSet_AdmP hC hx hy
  have heq : (fun t : (E 2 × E 2) × E 1 ↦ pcU a C c₁ ε R h ρ τ X f x y t.1.1 t.1.2 t.2) =
      fun t ↦ ∫⁻ v' : E 2, S.indicator (1 : (((E 2 × E 2) × E 1) × E 2) → ℝ≥0∞) (t, v') := by
    funext t
    have hslice : MeasurableSet {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y t.1.1 t.1.2 t.2 v'} :=
      hS.preimage (show Measurable fun v' : E 2 ↦ (t, v') from measurable_const.prodMk measurable_id)
    rw [pcU, ← lintegral_indicator_one hslice]
    refine lintegral_congr fun v' ↦ ?_
    simp [Set.indicator_apply, S]
  rw [heq]
  exact ((measurable_const : Measurable (1 : (((E 2 × E 2) × E 1) × E 2) → ℝ≥0∞)).indicator hS).lintegral_prod_right'

private lemma pc_measurableSet_Pset {C ε R h : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hC : CubeScale ε R h X f) {y : Z 3 2} (hy : y ∈ X) :
    MeasurableSet {p : (E 2 × Mat 3 2) × E 1 | p.2 ∈ pcPset C ε h f y p.1.1 p.1.2} := by
  have hm1 : MeasurableSet {p : (E 2 × Mat 3 2) × E 1 | p.2 ∈ wbox 1} :=
    (pc_measurableSet_wbox 1).preimage measurable_snd
  have harg : Measurable fun p : (E 2 × Mat 3 2) × E 1 ↦
      ((p.1.1, slope p.1.2 p.1.1), (p.2, slope (tailC p.1.2) p.2)) := by
    refine ((measurable_fst.comp measurable_fst).prodMk
      (pc_measurable_slope.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_fst)))).prodMk
      (measurable_snd.prodMk (pc_measurable_slope.comp
        ((pc_measurable_tailC.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  have hm2 : MeasurableSet {p : (E 2 × Mat 3 2) × E 1 |
      h ^ (C + ε) ≤ fib2 (f y) p.1.1 (slope p.1.2 p.1.1) p.2 (slope (tailC p.1.2) p.2)} :=
    measurableSet_le measurable_const ((pc_measurable_fib2 hC hy).comp harg)
  exact hm1.inter hm2

private lemma pc_measurable_P {C ε R h : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hC : CubeScale ε R h X f) {y : Z 3 2} (hy : y ∈ X) :
    Measurable fun t : E 2 × Mat 3 2 ↦ pcP C ε h f y t.1 t.2 := by
  let S : Set ((E 2 × Mat 3 2) × E 1) := {p | p.2 ∈ pcPset C ε h f y p.1.1 p.1.2}
  have hS : MeasurableSet S := pc_measurableSet_Pset hC hy
  have heq : (fun t : E 2 × Mat 3 2 ↦ pcP C ε h f y t.1 t.2) =
      fun t ↦ ∫⁻ q' : E 1, S.indicator (1 : ((E 2 × Mat 3 2) × E 1) → ℝ≥0∞) (t, q') := by
    funext t
    have hslice : MeasurableSet (pcPset C ε h f y t.1 t.2) :=
      hS.preimage (show Measurable fun q' : E 1 ↦ (t, q') from measurable_const.prodMk measurable_id)
    rw [pcP, ← lintegral_indicator_one hslice]
    refine lintegral_congr fun q' ↦ ?_
    simp [Set.indicator_apply, S]
  rw [heq]
  exact ((measurable_const : Measurable (1 : ((E 2 × Mat 3 2) × E 1) → ℝ≥0∞)).indicator hS).lintegral_prod_right'

/-! ### Step 1: Bound on `∫⁻ q in wbox 1, U(x, y, w, v, q)` -/

private lemma pc_lintegral_U_le {a C c₁ ε R h ρ τ : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hτ : 0 < τ)
    (x y : Z 3 2) (w v : E 2) :
    ∫⁻ q in wbox 1, pcU a C c₁ ε R h ρ τ X f x y w v q ≤
      if ‖y - x‖ ≤ 2 * ρ ∧ fib1 (f y) w v ≤ h ^ (c₁ - ε) then
        ENNReal.ofReal ((4 * h / (τ * ρ)) ^ 3) *
          ((volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) *
            (volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1))
      else 0 := by
  by_cases hcond : ‖y - x‖ ≤ 2 * ρ ∧ fib1 (f y) w v ≤ h ^ (c₁ - ε)
  · simp only [hcond, ↓reduceIte]
    set Δ : ℝ := (y - x).1 1 - (y - x).1 0 * w 0
    by_cases hΔ : τ * ρ ≤ |Δ|
    · set r : ℝ := 4 * h / (τ * ρ)
      have hτρ : 0 < τ * ρ := mul_pos hτ hρ
      have hΔ_pos : 0 < |Δ| := lt_of_lt_of_le hτρ hΔ
      have hΔ_ne : Δ ≠ 0 := abs_pos.mp hΔ_pos
      have hr : 0 < r := div_pos (by positivity) hτρ
      set z₁ : Z 2 2 := quot w v (y - x)
      have hz₁0 : z₁.1 0 = Δ := by simp [z₁, quot, Δ]
      set q₀ : E 1 := WithLp.toLp 2 fun _ ↦ z₁.1 1 / Δ
      set v₀ : E 2 := Δ⁻¹ • z₁.2
      have hAdm_balls : ∀ (q : E 1) (v' : E 2), AdmP a C c₁ ε R h ρ τ X f x y w v q v' →
          q ∈ Metric.closedBall q₀ r ∧ v' ∈ Metric.closedBall v₀ r := by
        intro q v' hA
        rcases hA with ⟨_, _, _, h4, _, _, _, _, _⟩
        constructor
        · have h1 : |(quot q v' z₁).1 0| ≤ 4 * h := by
            rw [← pc_norm_E1]
            exact (norm_fst_le (quot q v' z₁)).trans h4
          have h1' : |z₁.1 1 - Δ * q 0| ≤ 4 * h := by
            simpa [quot, hz₁0] using h1
          rw [pc_mem_closedBall_E1]
          have hsub : q₀ 0 - q 0 = (z₁.1 1 - Δ * q 0) / Δ := by
            simp only [q₀, WithLp.ofLp_toLp]
            field_simp
          rw [hsub, abs_div]
          calc |z₁.1 1 - Δ * q 0| / |Δ|
              ≤ (4 * h) / |Δ| := div_le_div_of_nonneg_right h1' hΔ_pos.le
            _ ≤ (4 * h) / (τ * ρ) := div_le_div_of_nonneg_left (by positivity) hτρ hΔ
        · have h2 : ‖z₁.2 - Δ • v'‖ ≤ 4 * h := by
            have := (norm_snd_le (quot q v' z₁)).trans h4
            simpa [quot, hz₁0] using this
          have hsmul : Δ • (v₀ - v') = z₁.2 - Δ • v' := by
            rw [smul_sub, smul_inv_smul₀ hΔ_ne]
          have hmul : |Δ| * ‖v' - v₀‖ ≤ 4 * h := by
            rw [norm_sub_rev, ← Real.norm_eq_abs, ← norm_smul, hsmul]
            exact h2
          rw [Metric.mem_closedBall, dist_eq_norm]
          calc ‖v' - v₀‖ ≤ (4 * h) / |Δ| := (le_div_iff₀' hΔ_pos).mpr hmul
            _ ≤ (4 * h) / (τ * ρ) := div_le_div_of_nonneg_left (by positivity) hτρ hΔ
      have hU_le : ∀ q : E 1, pcU a C c₁ ε R h ρ τ X f x y w v q ≤
          (Metric.closedBall q₀ r).indicator
            (fun _ ↦ ENNReal.ofReal (r ^ 2) *
              (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1)) q := by
        intro q
        by_cases hq : q ∈ Metric.closedBall q₀ r
        · rw [Set.indicator_apply, if_pos hq]
          calc pcU a C c₁ ε R h ρ τ X f x y w v q
              ≤ volume (Metric.closedBall v₀ r) :=
                measure_mono fun v' hv' ↦ (hAdm_balls q v' hv').2
            _ = ENNReal.ofReal (r ^ 2) *
                  (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) :=
                pc_volume_closedBall_E v₀ hr
        · rw [Set.indicator_apply, if_neg hq]
          have hemp : {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w v q v'} = ∅ := by
            ext v'
            simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
            intro hA
            exact hq (hAdm_balls q v' hA).1
          simp [pcU, hemp]
      calc ∫⁻ q in wbox 1, pcU a C c₁ ε R h ρ τ X f x y w v q
          ≤ ∫⁻ q : E 1, (Metric.closedBall q₀ r).indicator
              (fun _ ↦ ENNReal.ofReal (r ^ 2) *
                (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1)) q :=
            (lintegral_mono hU_le).trans (setLIntegral_le_lintegral _ _)
        _ = ENNReal.ofReal (r ^ 2) *
              (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) *
              volume (Metric.closedBall q₀ r) :=
            lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
        _ = ENNReal.ofReal (r ^ 3) *
              ((volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) *
                (volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1)) := by
            rw [pc_volume_closedBall_E q₀ hr, pow_one]
            have hr3 : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal r = ENNReal.ofReal (r ^ 3) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg r), show r ^ 2 * r = r ^ 3 by ring]
            calc ENNReal.ofReal (r ^ 2) *
                    (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) *
                    (ENNReal.ofReal r *
                      (volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1))
                = (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal r) *
                    ((volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) *
                      (volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1)) := by ring
              _ = _ := by rw [hr3]
    · have h0 : ∀ q : E 1, pcU a C c₁ ε R h ρ τ X f x y w v q = 0 := fun q ↦ by
        have hemp : {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w v q v'} = ∅ := by
          ext v'
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
          intro hA
          exact hΔ hA.2.2.1
        simp [pcU, hemp]
      simp [h0]
  · simp only [hcond, ↓reduceIte]
    have h0 : ∀ q : E 1, pcU a C c₁ ε R h ρ τ X f x y w v q = 0 := fun q ↦ by
      have hemp : {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w v q v'} = ∅ := by
        ext v'
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨_, h2, _, _, _, _, _, _, h9⟩
        exact hcond ⟨h2, h9⟩
      simp [pcU, hemp]
    simp [h0]

/-! ### Step 2: Bound on `∑ y ∈ X, U(x, y, w, v, q)` -/

private lemma pc_sum_U_le {a C c₁ ε R h ρ τ : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hC : CubeScale ε R h X f) (hR : 10 ≤ R)
    {x : Z 3 2} (hx : x ∈ X) (w v : E 2) (q : E 1) :
    ∑ y ∈ X, pcU a C c₁ ε R h ρ τ X f x y w v q ≤ ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) := by
  have hslice : ∀ y ∈ X,
      MeasurableSet {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w v q v'} := fun y hy ↦
    (pc_measurableSet_AdmP hC hx hy).preimage
      (show Measurable fun v' : E 2 ↦ (((w, v), q), v') from measurable_const.prodMk measurable_id)
  have hUeq : ∑ y ∈ X, pcU a C c₁ ε R h ρ τ X f x y w v q =
      ∫⁻ v' : E 2, ∑ y ∈ X,
        {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w v q v'}.indicator (1 : E 2 → ℝ≥0∞) v' := by
    have h1m : ∀ y ∈ X, Measurable
        ({v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w v q v'}.indicator (1 : E 2 → ℝ≥0∞)) :=
      fun y hy ↦ measurable_const.indicator (hslice y hy)
    rw [pc_lintegral_finset_sum X h1m]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [pcU, lintegral_indicator_one (hslice y hy)]
  rw [hUeq]
  set Sx : Set (E 2) := {v' : E 2 | h ^ (C + ε) ≤ fib2 (f x) w v q v' ∧ fib1 (f x) w v ≤ h ^ (c₁ - ε)}
  have hSx_meas : MeasurableSet Sx := by
    have h1 : MeasurableSet {v' : E 2 | h ^ (C + ε) ≤ fib2 (f x) w v q v'} :=
      measurableSet_le measurable_const (pc_measurable_fib2_v' hC hx w v q)
    have h2 : MeasurableSet {v' : E 2 | fib1 (f x) w v ≤ h ^ (c₁ - ε)} :=
      measurableSet_le measurable_const measurable_const
    exact h1.inter h2
  have hpt : ∀ v' : E 2,
      (∑ y ∈ X, {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w v q v'}.indicator (1 : E 2 → ℝ≥0∞) v') ≤
        Sx.indicator (fun _ ↦ ENNReal.ofReal (h ^ (a - C - 2 * ε))) v' := by
    intro v'
    set Y := X.filter (fun y ↦ AdmP a C c₁ ε R h ρ τ X f x y w v q v')
    have hcard : (∑ y ∈ X, {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w v q v'}.indicator
        (1 : E 2 → ℝ≥0∞) v') = (Y.card : ℝ≥0∞) := by
      rw [show (Y.card : ℝ≥0∞) = ∑ _y ∈ Y, (1 : ℝ≥0∞) by simp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [Set.indicator_apply]
    rw [hcard]
    by_cases hY : Y.Nonempty
    · rcases hY with ⟨y₀, hy₀⟩
      have hA₀ := (Finset.mem_filter.mp hy₀).2
      rcases hA₀ with ⟨_, _, _, _, hfibx, _, hbase, hfib1x, _⟩
      have hv'S : v' ∈ Sx := ⟨hfibx, hfib1x⟩
      rw [Set.indicator_apply, if_pos hv'S]
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub : Y ⊆ X.filter (fun y' ↦ ‖quot q v' (quot w v (y' - x))‖ ≤ R * h) := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyX, hAy⟩
        rcases hAy with ⟨_, _, _, h4, _, _, _, _, _⟩
        exact Finset.mem_filter.mpr ⟨hyX, h4.trans (by nlinarith [hC.h_pos])⟩
      have hmul : (Y.card : ℝ) * h ^ (C + ε) ≤ h ^ (a - ε) := by
        calc (Y.card : ℝ) * h ^ (C + ε)
            = ∑ _y ∈ Y, h ^ (C + ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ Y, fib2 (f y) w v q v' :=
              Finset.sum_le_sum fun y hy ↦ by
                rcases (Finset.mem_filter.mp hy).2 with ⟨_, _, _, _, _, h6, _, _, _⟩
                exact h6
          _ ≤ ∑ y' ∈ X.filter (fun y' ↦ ‖quot q v' (quot w v (y' - x))‖ ≤ R * h),
                fib2 (f y') w v q v' :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun y' _ _ ↦
                integral_nonneg fun c ↦ hC.nonneg y' _
          _ ≤ h ^ (a - ε) := hbase
      have hpos : 0 < h ^ (C + ε) := Real.rpow_pos_of_pos hC.h_pos _
      calc (Y.card : ℝ) ≤ h ^ (a - ε) / h ^ (C + ε) := (le_div_iff₀ hpos).mpr hmul
        _ = h ^ (a - C - 2 * ε) := by rw [← Real.rpow_sub hC.h_pos]; congr 1; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hY]
      simp
  have hvol : volume Sx ≤ ENNReal.ofReal (h ^ (c₁ - C - 2 * ε)) := by
    by_cases hfib1 : fib1 (f x) w v ≤ h ^ (c₁ - ε)
    · calc volume Sx
          ≤ volume {v' : E 2 | h ^ (C + ε) ≤ fib2 (f x) w v q v'} :=
            measure_mono fun v' hv' ↦ hv'.1
        _ ≤ ENNReal.ofReal (h ^ (-(C + ε))) * ENNReal.ofReal (fib1 (f x) w v) :=
            pc_markov_fib2 hC hx w v q
        _ ≤ ENNReal.ofReal (h ^ (-(C + ε))) * ENNReal.ofReal (h ^ (c₁ - ε)) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hfib1)
        _ = ENNReal.ofReal (h ^ (c₁ - C - 2 * ε)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hC.h_pos _).le,
              ← Real.rpow_add hC.h_pos]
            congr 2; ring
    · have hemp : Sx = ∅ := by
        ext v'
        simp only [Sx, mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hv'
        exact hfib1 hv'.2
      simp [hemp]
  calc ∫⁻ v' : E 2, ∑ y ∈ X,
          {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w v q v'}.indicator (1 : E 2 → ℝ≥0∞) v'
      ≤ ∫⁻ v' : E 2, Sx.indicator (fun _ ↦ ENNReal.ofReal (h ^ (a - C - 2 * ε))) v' :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (h ^ (a - C - 2 * ε)) * volume Sx :=
        lintegral_indicator_const hSx_meas _
    _ ≤ ENNReal.ofReal (h ^ (a - C - 2 * ε)) * ENNReal.ofReal (h ^ (c₁ - C - 2 * ε)) :=
        mul_le_mul' le_rfl hvol
    _ = ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hC.h_pos _).le,
          ← Real.rpow_add hC.h_pos]
        congr 2; ring

/-! ### Step 3 & Step 4: Ball mass bound, separated pairs, and flag change of variables -/

private lemma pc_ball_sum_le {ε R h ρ : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) (hε : 0 < ε) {y : Z 3 2} (hy : y ∈ X) (hρ : h ≤ ρ) (B : Mat 3 2) :
    (∑ x ∈ X, if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x B) else 0) ≤
      ENNReal.ofReal (2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ)) := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hC.h_pos hρ
  have hsum : (∑ x ∈ X, if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x B) else 0) =
      ENNReal.ofReal (∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ, f x B) := by
    rw [Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    · intro x _
      split_ifs
      · exact hC.nonneg x B
      · exact le_rfl
  rw [hsum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul : h ^ (-ε) * (2 * ρ) ^ (3.492 : ℝ) = 2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ) := by
    rw [Real.mul_rpow zero_le_two hρ_pos.le]; ring
  rw [← hmul]
  by_cases h2ρ : 2 * ρ ≤ 1
  · exact hC.ball_le y hy B (2 * ρ) (by linarith) h2ρ
  · have h1 : (∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ, f x B) ≤ 1 := by
      calc (∑ x ∈ X with ‖y - x‖ ≤ 2 * ρ, f x B)
          ≤ ∑ x ∈ X, f x B :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun x _ _ ↦ hC.nonneg x B
        _ ≤ 1 := hC.mass B
    have h2 : (1 : ℝ) ≤ (2 * ρ) ^ (3.492 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have h3 : (1 : ℝ) ≤ h ^ (-ε) := by
      rw [← Real.rpow_zero h]
      exact Real.rpow_le_rpow_of_exponent_ge hC.h_pos hC.h_lt.le (by linarith)
    nlinarith

private lemma pc_sq_le_pairs {S : Set (E 1)} (hSm : MeasurableSet S) (hSw : S ⊆ wbox 1)
    {β : ℝ} (hβ : 0 < β) (hSβ : ENNReal.ofReal β ≤ volume S) :
    volume S * volume S ≤
      2 * ∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1,
        if q₁ ∈ S ∧ q₂ ∈ S ∧
            β / (2 * ((volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1)).toReal) ≤
              |q₁ 0 - q₂ 0|
        then (1 : ℝ≥0∞) else 0 := by
  set V₁ : ℝ≥0∞ := (volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1)
  have hV₁_pos : 0 < V₁ := pc_volume_closedBall_pos 1
  have hV₁_lt : V₁ < ⊤ := measure_closedBall_lt_top
  set v₁ : ℝ := V₁.toReal
  have hv₁_pos : 0 < v₁ := ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne
  have hV₁_eq : ENNReal.ofReal v₁ = V₁ := ENNReal.ofReal_toReal hV₁_lt.ne
  set δ : ℝ := β / (2 * v₁)
  have hδ_pos : 0 < δ := div_pos hβ (by positivity)
  have h2δV₁ : (2 : ℝ≥0∞) * (ENNReal.ofReal δ * V₁) = ENNReal.ofReal β := by
    rw [← hV₁_eq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hδ_pos.le,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have hv₁_ne : v₁ ≠ 0 := hv₁_pos.ne'
    dsimp [δ]
    field_simp
  have hS_lt : volume S < ⊤ := (measure_mono hSw).trans_lt (pc_volume_wbox_lt_top 1)
  have hA_ne : volume S * volume S ≠ ⊤ := ENNReal.mul_ne_top hS_lt.ne hS_lt.ne
  set F_near : E 1 → E 1 → ℝ≥0∞ :=
    fun q₁ q₂ ↦ if q₁ ∈ S ∧ q₂ ∈ S ∧ |q₁ 0 - q₂ 0| < δ then 1 else 0
  set F_far : E 1 → E 1 → ℝ≥0∞ :=
    fun q₁ q₂ ↦ if q₁ ∈ S ∧ q₂ ∈ S ∧ δ ≤ |q₁ 0 - q₂ 0| then 1 else 0
  have hnear_meas : Measurable fun p : E 1 × E 1 ↦ F_near p.1 p.2 := by
    have hm1 : Measurable (β := ℝ) fun p : E 1 × E 1 ↦ p.1 0 :=
      (pc_measurable_eval_E 0).comp measurable_fst
    have hm2 : Measurable (β := ℝ) fun p : E 1 × E 1 ↦ p.2 0 :=
      (pc_measurable_eval_E 0).comp measurable_snd
    have hset : MeasurableSet {p : E 1 × E 1 | p.1 ∈ S ∧ p.2 ∈ S ∧ |p.1 0 - p.2 0| < δ} :=
      (hSm.preimage measurable_fst).inter ((hSm.preimage measurable_snd).inter
        (measurableSet_lt (continuous_abs.measurable.comp (hm1.sub hm2)) measurable_const))
    exact Measurable.ite hset measurable_const measurable_const
  have hA_eq : volume S * volume S =
      ∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, if q₁ ∈ S ∧ q₂ ∈ S then (1 : ℝ≥0∞) else 0 := by
    have hinner : ∀ q₁ : E 1,
        (∫⁻ q₂ in wbox 1, if q₁ ∈ S ∧ q₂ ∈ S then (1 : ℝ≥0∞) else 0) =
          S.indicator (fun _ ↦ volume S) q₁ := by
      intro q₁
      by_cases h1 : q₁ ∈ S
      · rw [Set.indicator_apply, if_pos h1]
        simp only [h1, true_and]
        have heq : (fun q₂ : E 1 ↦ if q₂ ∈ S then (1 : ℝ≥0∞) else 0) = S.indicator 1 := by
          funext q₂; simp [Set.indicator_apply]
        rw [heq, lintegral_indicator_one hSm, Measure.restrict_apply hSm, Set.inter_eq_left.mpr hSw]
      · simp [h1, Set.indicator_apply]
    simp_rw [hinner]
    rw [lintegral_indicator_const hSm, Measure.restrict_apply hSm, Set.inter_eq_left.mpr hSw]
  have hsplit : volume S * volume S ≤
      (∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, F_near q₁ q₂) +
      (∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, F_far q₁ q₂) := by
    have hnear_int : Measurable fun q₁ : E 1 ↦ ∫⁻ q₂ in wbox 1, F_near q₁ q₂ :=
      hnear_meas.lintegral_prod_right'
    rw [hA_eq, ← lintegral_add_left hnear_int]
    refine lintegral_mono fun q₁ ↦ ?_
    have hnear_q₁ : Measurable fun q₂ : E 1 ↦ F_near q₁ q₂ :=
      hnear_meas.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_add_left hnear_q₁]
    refine lintegral_mono fun q₂ ↦ ?_
    dsimp [F_near, F_far]
    by_cases h12 : q₁ ∈ S ∧ q₂ ∈ S
    · by_cases hlt : |q₁ 0 - q₂ 0| < δ
      · simp [h12, hlt, not_le.mpr hlt]
      · simp [h12, hlt, not_lt.mp hlt]
    · simp [h12]
  have hnear_le : 2 * (∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, F_near q₁ q₂) ≤ volume S * volume S := by
    rw [← lintegral_const_mul' 2 _ (by simp)]
    calc ∫⁻ q₁ in wbox 1, 2 * ∫⁻ q₂ in wbox 1, F_near q₁ q₂
        ≤ ∫⁻ q₁ in wbox 1, S.indicator (fun _ ↦ volume S) q₁ := by
          refine lintegral_mono fun q₁ ↦ ?_
          by_cases h1 : q₁ ∈ S
          · rw [Set.indicator_apply, if_pos h1]
            calc 2 * ∫⁻ q₂ in wbox 1, F_near q₁ q₂
                ≤ 2 * ∫⁻ q₂ : E 1, (Metric.closedBall q₁ δ).indicator (1 : E 1 → ℝ≥0∞) q₂ := by
                  refine mul_le_mul' le_rfl ((lintegral_mono fun q₂ ↦ ?_).trans
                    (setLIntegral_le_lintegral _ _))
                  dsimp [F_near]
                  split_ifs with h
                  · have hmem : q₂ ∈ Metric.closedBall q₁ δ :=
                      pc_mem_closedBall_E1.mpr h.2.2.le
                    simp [Set.indicator_apply, hmem]
                  · exact zero_le
              _ = 2 * volume (Metric.closedBall q₁ δ) := by
                  rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
              _ = 2 * (ENNReal.ofReal δ * V₁) := by
                  rw [pc_volume_closedBall_E q₁ hδ_pos, pow_one]
              _ = ENNReal.ofReal β := h2δV₁
              _ ≤ volume S := hSβ
          · simp [Set.indicator_apply, h1, F_near]
      _ = volume S * volume S := by
          rw [lintegral_indicator_const hSm, Measure.restrict_apply hSm, Set.inter_eq_left.mpr hSw]
  have h2A : volume S * volume S + volume S * volume S ≤
      volume S * volume S + 2 * ∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, F_far q₁ q₂ := by
    calc volume S * volume S + volume S * volume S
        = 2 * (volume S * volume S) := by rw [two_mul]
      _ ≤ 2 * ((∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, F_near q₁ q₂) +
            (∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, F_far q₁ q₂)) := mul_le_mul' le_rfl hsplit
      _ = 2 * (∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, F_near q₁ q₂) +
            2 * (∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, F_far q₁ q₂) := mul_add _ _ _
      _ ≤ volume S * volume S + 2 * (∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, F_far q₁ q₂) :=
            add_le_add hnear_le le_rfl
  exact (ENNReal.add_le_add_iff_left hA_ne).mp h2A

private lemma pc_flag_integral_le {C c₁ ε R h δ : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hC : CubeScale ε R h X f) {y : Z 3 2} (hy : y ∈ X)
    (w : E 2) (q₁ q₂ : E 1) (hδ : 0 < δ) (hsep : δ ≤ |q₁ 0 - q₂ 0|) :
    ∫⁻ B : Mat 3 2,
      (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧
          h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q₁ (slope (tailC B) q₁) ∧
          h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q₂ (slope (tailC B) q₂)
        then (1 : ℝ≥0∞) else 0) ≤
    ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
      ∫⁻ A : Mat 3 2, ENNReal.ofReal (f y A) := by
  have hne : q₁ 0 ≠ q₂ 0 := by
    intro heq
    have h0 : |q₁ 0 - q₂ 0| = 0 := by simp [heq]
    linarith
  let F : E 2 → E 2 → E 2 → ℝ≥0∞ := fun v v₁ v₂ ↦
    if fib1 (f y) w v ≤ h ^ (c₁ - ε) ∧
        h ^ (C + ε) ≤ fib2 (f y) w v q₁ v₁ ∧
        h ^ (C + ε) ≤ fib2 (f y) w v q₂ v₂
    then 1 else 0
  have hFm : Measurable fun p : E 2 × E 2 × E 2 ↦ F p.1 p.2.1 p.2.2 := by
    have h1 : MeasurableSet {p : E 2 × E 2 × E 2 | fib1 (f y) w p.1 ≤ h ^ (c₁ - ε)} :=
      measurableSet_le ((pc_measurable_fib1 hC hy).comp
        (show Measurable fun p : E 2 × E 2 × E 2 ↦ (w, p.1) from
          measurable_const.prodMk measurable_fst))
        measurable_const
    have h2 : MeasurableSet {p : E 2 × E 2 × E 2 | h ^ (C + ε) ≤ fib2 (f y) w p.1 q₁ p.2.1} :=
      measurableSet_le measurable_const ((pc_measurable_fib2 hC hy).comp
        (show Measurable fun p : E 2 × E 2 × E 2 ↦ ((w, p.1), (q₁, p.2.1)) from
          (measurable_const.prodMk measurable_fst).prodMk
            (measurable_const.prodMk (measurable_fst.comp measurable_snd))))
    have h3 : MeasurableSet {p : E 2 × E 2 × E 2 | h ^ (C + ε) ≤ fib2 (f y) w p.1 q₂ p.2.2} :=
      measurableSet_le measurable_const ((pc_measurable_fib2 hC hy).comp
        (show Measurable fun p : E 2 × E 2 × E 2 ↦ ((w, p.1), (q₂, p.2.2)) from
          (measurable_const.prodMk measurable_fst).prodMk
            (measurable_const.prodMk (measurable_snd.comp measurable_snd))))
    exact Measurable.ite (h1.inter (h2.inter h3)) measurable_const measurable_const
  change ∫⁻ B : Mat 3 2, F (slope B w) (slope (tailC B) q₁) (slope (tailC B) q₂) ≤ _
  rw [lintegral_flag w q₁ q₂ hne F hFm]
  have hinv : ENNReal.ofReal (|q₁ 0 - q₂ 0|⁻¹ ^ 2) ≤ ENNReal.ofReal (δ⁻¹ ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _))
      (inv_anti₀ hδ hsep) 2)
  have hinner : ∀ v : E 2, ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2, F v v₁ v₂ ≤
      ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) * ENNReal.ofReal (fib1 (f y) w v) := by
    intro v
    by_cases hfib1 : fib1 (f y) w v ≤ h ^ (c₁ - ε)
    · set S₁ : Set (E 2) := {v₁ : E 2 | h ^ (C + ε) ≤ fib2 (f y) w v q₁ v₁}
      set S₂ : Set (E 2) := {v₂ : E 2 | h ^ (C + ε) ≤ fib2 (f y) w v q₂ v₂}
      have hS₁ : MeasurableSet S₁ :=
        measurableSet_le measurable_const (pc_measurable_fib2_v' hC hy w v q₁)
      have hS₂ : MeasurableSet S₂ :=
        measurableSet_le measurable_const (pc_measurable_fib2_v' hC hy w v q₂)
      have hF : ∀ v₁ v₂ : E 2, F v v₁ v₂ = S₁.indicator (1 : E 2 → ℝ≥0∞) v₁ *
          S₂.indicator (1 : E 2 → ℝ≥0∞) v₂ := fun v₁ v₂ ↦ by
        dsimp [F, S₁, S₂]
        simp only [hfib1, true_and, Set.indicator_apply, mem_setOf_eq, Pi.one_apply]
        by_cases h1 : h ^ (C + ε) ≤ fib2 (f y) w v q₁ v₁ <;>
        by_cases h2 : h ^ (C + ε) ≤ fib2 (f y) w v q₂ v₂ <;>
        simp [h1, h2]
      simp_rw [hF]
      have hS₁m : Measurable (S₁.indicator (1 : E 2 → ℝ≥0∞)) :=
        measurable_const.indicator hS₁
      have hS₂m : Measurable (S₂.indicator (1 : E 2 → ℝ≥0∞)) :=
        measurable_const.indicator hS₂
      have hprod : ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2,
          S₁.indicator (1 : E 2 → ℝ≥0∞) v₁ * S₂.indicator (1 : E 2 → ℝ≥0∞) v₂ =
          volume S₁ * volume S₂ := by
        simp_rw [lintegral_const_mul _ hS₂m, lintegral_indicator_one hS₂]
        rw [lintegral_mul_const _ hS₁m, lintegral_indicator_one hS₁]
      rw [hprod]
      have hb1 : volume S₁ ≤ ENNReal.ofReal (h ^ (-(C + ε))) * ENNReal.ofReal (fib1 (f y) w v) :=
        pc_markov_fib2 hC hy w v q₁
      have hb2 : volume S₂ ≤ ENNReal.ofReal (h ^ (-(C + ε))) * ENNReal.ofReal (h ^ (c₁ - ε)) :=
        (pc_markov_fib2 hC hy w v q₂).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hfib1))
      calc volume S₁ * volume S₂
          ≤ (ENNReal.ofReal (h ^ (-(C + ε))) * ENNReal.ofReal (fib1 (f y) w v)) *
              (ENNReal.ofReal (h ^ (-(C + ε))) * ENNReal.ofReal (h ^ (c₁ - ε))) :=
            mul_le_mul' hb1 hb2
        _ = (ENNReal.ofReal (h ^ (-(C + ε))) * ENNReal.ofReal (h ^ (-(C + ε))) *
              ENNReal.ofReal (h ^ (c₁ - ε))) * ENNReal.ofReal (fib1 (f y) w v) := by ring
        _ = ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) * ENNReal.ofReal (fib1 (f y) w v) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hC.h_pos _).le,
              ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_pos_of_pos hC.h_pos _).le
                (Real.rpow_pos_of_pos hC.h_pos _).le),
              ← Real.rpow_add hC.h_pos, ← Real.rpow_add hC.h_pos]
            congr 3; ring
    · have h0 : ∀ v₁ v₂ : E 2, F v v₁ v₂ = 0 := fun v₁ v₂ ↦ by simp [F, hfib1]
      simp [h0]
  calc ENNReal.ofReal (|q₁ 0 - q₂ 0|⁻¹ ^ 2) * ∫⁻ v : E 2, ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2, F v v₁ v₂
      ≤ ENNReal.ofReal (δ⁻¹ ^ 2) *
          ∫⁻ v : E 2, ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) * ENNReal.ofReal (fib1 (f y) w v) :=
        mul_le_mul' hinv (lintegral_mono hinner)
    _ = ENNReal.ofReal (δ⁻¹ ^ 2) *
          (ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
            ∫⁻ v : E 2, ENNReal.ofReal (fib1 (f y) w v)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
          ∫⁻ A : Mat 3 2, ENNReal.ofReal (f y A) := by
        rw [pc_lintegral_fib1 hC hy w, mul_assoc]

private lemma pc_J_le {C c₁ ε R h β : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hC : CubeScale ε R h X f) (hβ : 0 < β) :
    ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ B : Mat 3 2,
      (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
        then pcP C ε h f y w B * pcP C ε h f y w B else 0) ≤
    2 * ENNReal.ofReal ((β / (2 * ((volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1)).toReal))⁻¹ ^ 2) *
      ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
      (volume (wbox 2) * volume (wbox 1) * volume (wbox 1) * volume (box 3 2 1)) := by
  set V₁ : ℝ≥0∞ := (volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1)
  have hV₁_pos : 0 < V₁ := pc_volume_closedBall_pos 1
  have hV₁_lt : V₁ < ⊤ := measure_closedBall_lt_top
  have hv₁_pos : 0 < V₁.toReal := ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne
  set δ : ℝ := β / (2 * V₁.toReal)
  have hδ_pos : 0 < δ := div_pos hβ (by positivity)
  have hy_bound : ∀ y ∈ X, ∀ w : E 2,
      ∫⁻ B : Mat 3 2,
        (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
          then pcP C ε h f y w B * pcP C ε h f y w B else 0) ≤
      2 * ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
        (volume (wbox 1) * volume (wbox 1)) * ∫⁻ A : Mat 3 2, ENNReal.ofReal (f y A) := by
    intro y hy w
    let H : Mat 3 2 → E 1 → E 1 → ℝ≥0∞ := fun B q₁ q₂ ↦
      if δ ≤ |q₁ 0 - q₂ 0| ∧
          fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧
          h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q₁ (slope (tailC B) q₁) ∧
          h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q₂ (slope (tailC B) q₂)
      then 1 else 0
    have hHm : Measurable fun p : (Mat 3 2 × E 1) × E 1 ↦ H p.1.1 p.1.2 p.2 := by
      have h1 : MeasurableSet {p : (Mat 3 2 × E 1) × E 1 | δ ≤ |p.1.2 0 - p.2 0|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp
          (((pc_measurable_eval_E 0).comp (measurable_snd.comp measurable_fst)).sub
            ((pc_measurable_eval_E 0).comp measurable_snd)))
      have hsl : Measurable fun p : (Mat 3 2 × E 1) × E 1 ↦ slope p.1.1 w :=
        pc_measurable_slope.comp
          (show Measurable fun p : (Mat 3 2 × E 1) × E 1 ↦ (p.1.1, w) from
            (measurable_fst.comp measurable_fst).prodMk measurable_const)
      have h2 : MeasurableSet {p : (Mat 3 2 × E 1) × E 1 |
          fib1 (f y) w (slope p.1.1 w) ≤ h ^ (c₁ - ε)} :=
        measurableSet_le ((pc_measurable_fib1 hC hy).comp
          (show Measurable fun p : (Mat 3 2 × E 1) × E 1 ↦ (w, slope p.1.1 w) from
            measurable_const.prodMk hsl))
          measurable_const
      have harg1 : Measurable fun p : (Mat 3 2 × E 1) × E 1 ↦
          ((w, slope p.1.1 w), (p.1.2, slope (tailC p.1.1) p.1.2)) :=
        (measurable_const.prodMk hsl).prodMk
          ((measurable_snd.comp measurable_fst).prodMk
            (pc_measurable_slope.comp
              ((pc_measurable_tailC.comp (measurable_fst.comp measurable_fst)).prodMk
                (measurable_snd.comp measurable_fst))))
      have h3 : MeasurableSet {p : (Mat 3 2 × E 1) × E 1 |
          h ^ (C + ε) ≤ fib2 (f y) w (slope p.1.1 w) p.1.2 (slope (tailC p.1.1) p.1.2)} :=
        measurableSet_le measurable_const ((pc_measurable_fib2 hC hy).comp harg1)
      have harg2 : Measurable fun p : (Mat 3 2 × E 1) × E 1 ↦
          ((w, slope p.1.1 w), (p.2, slope (tailC p.1.1) p.2)) :=
        (measurable_const.prodMk hsl).prodMk
          (measurable_snd.prodMk
            (pc_measurable_slope.comp
              ((pc_measurable_tailC.comp (measurable_fst.comp measurable_fst)).prodMk
                measurable_snd)))
      have h4 : MeasurableSet {p : (Mat 3 2 × E 1) × E 1 |
          h ^ (C + ε) ≤ fib2 (f y) w (slope p.1.1 w) p.2 (slope (tailC p.1.1) p.2)} :=
        measurableSet_le measurable_const ((pc_measurable_fib2 hC hy).comp harg2)
      exact Measurable.ite (h1.inter (h2.inter (h3.inter h4))) measurable_const measurable_const
    have hpt : ∀ B : Mat 3 2,
        (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
          then pcP C ε h f y w B * pcP C ε h f y w B else 0) ≤
        2 * ∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, H B q₁ q₂ := by
      intro B
      by_cases hcond : fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
      · simp only [hcond, ↓reduceIte]
        have hSm : MeasurableSet (pcPset C ε h f y w B) :=
          (pc_measurableSet_Pset hC hy).preimage
            (show Measurable fun q' : E 1 ↦ ((w, B), q') from measurable_const.prodMk measurable_id)
        have hSw : pcPset C ε h f y w B ⊆ wbox 1 := fun q' hq' ↦ hq'.1
        refine (pc_sq_le_pairs hSm hSw hβ hcond.2).trans ?_
        refine mul_le_mul' le_rfl (lintegral_mono fun q₁ ↦ lintegral_mono fun q₂ ↦ ?_)
        dsimp [H]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          exact h2 ⟨h1.2.2, hcond.1, h1.1.2, h1.2.1.2⟩
        · exact zero_le
        · exact le_rfl
      · simp only [hcond, ↓reduceIte]
        exact zero_le
    calc ∫⁻ B : Mat 3 2,
            (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
              then pcP C ε h f y w B * pcP C ε h f y w B else 0)
        ≤ ∫⁻ B : Mat 3 2, 2 * ∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, H B q₁ q₂ :=
          lintegral_mono hpt
      _ = 2 * ∫⁻ B : Mat 3 2, ∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, H B q₁ q₂ :=
          lintegral_const_mul' 2 _ (by simp)
      _ = 2 * ∫⁻ q₁ in wbox 1, ∫⁻ B : Mat 3 2, ∫⁻ q₂ in wbox 1, H B q₁ q₂ := by
          congr 1
          have hHm1 : Measurable fun p : Mat 3 2 × E 1 ↦ ∫⁻ q₂ in wbox 1, H p.1 p.2 q₂ :=
            hHm.lintegral_prod_right'
          exact lintegral_lintegral_swap hHm1.aemeasurable
      _ = 2 * ∫⁻ q₁ in wbox 1, ∫⁻ q₂ in wbox 1, ∫⁻ B : Mat 3 2, H B q₁ q₂ := by
          congr 1
          refine lintegral_congr fun q₁ ↦ ?_
          have hm' : Measurable fun p : Mat 3 2 × E 1 ↦ H p.1 q₁ p.2 :=
            hHm.comp (show Measurable fun p : Mat 3 2 × E 1 ↦ ((p.1, q₁), p.2) from
              (measurable_fst.prodMk measurable_const).prodMk measurable_snd)
          exact lintegral_lintegral_swap hm'.aemeasurable
      _ ≤ 2 * ∫⁻ _q₁ in wbox 1, ∫⁻ _q₂ in wbox 1,
            ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
              ∫⁻ A : Mat 3 2, ENNReal.ofReal (f y A) := by
          refine mul_le_mul' le_rfl (lintegral_mono fun q₁ ↦ lintegral_mono fun q₂ ↦ ?_)
          by_cases hsep : δ ≤ |q₁ 0 - q₂ 0|
          · have hHeq : ∀ B : Mat 3 2, H B q₁ q₂ =
                if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧
                    h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q₁ (slope (tailC B) q₁) ∧
                    h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q₂ (slope (tailC B) q₂)
                then 1 else 0 := fun B ↦ by simp [H, hsep]
            simp_rw [hHeq]
            exact pc_flag_integral_le hC hy w q₁ q₂ hδ_pos hsep
          · have hH0 : ∀ B : Mat 3 2, H B q₁ q₂ = 0 := fun B ↦ by simp [H, hsep]
            simp [hH0]
      _ = 2 * ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
            (volume (wbox 1) * volume (wbox 1)) * ∫⁻ A : Mat 3 2, ENNReal.ofReal (f y A) := by
          rw [setLIntegral_const, setLIntegral_const]
          ring
  calc ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ B : Mat 3 2,
          (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
            then pcP C ε h f y w B * pcP C ε h f y w B else 0)
      ≤ ∑ y ∈ X, ∫⁻ _w in wbox 2,
          2 * ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
            (volume (wbox 1) * volume (wbox 1)) * ∫⁻ A : Mat 3 2, ENNReal.ofReal (f y A) :=
        Finset.sum_le_sum fun y hy ↦ lintegral_mono fun w ↦ hy_bound y hy w
    _ = 2 * ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
          (volume (wbox 2) * volume (wbox 1) * volume (wbox 1)) *
          ∑ y ∈ X, ∫⁻ A : Mat 3 2, ENNReal.ofReal (f y A) := by
        simp_rw [setLIntegral_const]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ ≤ 2 * ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
          (volume (wbox 2) * volume (wbox 1) * volume (wbox 1) * volume (box 3 2 1)) := by
        calc 2 * ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
              (volume (wbox 2) * volume (wbox 1) * volume (wbox 1)) *
              ∑ y ∈ X, ∫⁻ A : Mat 3 2, ENNReal.ofReal (f y A)
            ≤ 2 * ENNReal.ofReal (δ⁻¹ ^ 2) * ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
                (volume (wbox 2) * volume (wbox 1) * volume (wbox 1)) * volume (box 3 2 1) :=
              mul_le_mul' le_rfl (pc_sum_lintegral_f_le hC)
          _ = _ := by ring

private lemma pc_sum_lintegral_three {α β γ ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (η : Measure γ) [SFinite ν] [SFinite η]
    (s : Finset ι) (g : ι → α → β → γ → ℝ≥0∞)
    (hg : ∀ i ∈ s, Measurable fun p : (α × β) × γ ↦ g i p.1.1 p.1.2 p.2) :
    ∑ i ∈ s, ∫⁻ a, ∫⁻ b, ∫⁻ c, g i a b c ∂η ∂ν ∂μ =
      ∫⁻ a, ∫⁻ b, ∫⁻ c, ∑ i ∈ s, g i a b c ∂η ∂ν ∂μ := by
  have hg1 : ∀ i ∈ s, Measurable fun p : α × β ↦ ∫⁻ c, g i p.1 p.2 c ∂η :=
    fun i hi ↦ (hg i hi).lintegral_prod_right'
  have hg2 : ∀ i ∈ s, Measurable fun a : α ↦ ∫⁻ b, ∫⁻ c, g i a b c ∂η ∂ν :=
    fun i hi ↦ (hg1 i hi).lintegral_prod_right'
  rw [← pc_lintegral_finset_sum s hg2]
  refine lintegral_congr fun a ↦ ?_
  have hg1a : ∀ i ∈ s, Measurable fun b : β ↦ ∫⁻ c, g i a b c ∂η :=
    fun i hi ↦ (hg1 i hi).comp (show Measurable fun b : β ↦ (a, b) from
      measurable_const.prodMk measurable_id)
  rw [← pc_lintegral_finset_sum s hg1a]
  refine lintegral_congr fun b ↦ ?_
  have hg0 : ∀ i ∈ s, Measurable fun c : γ ↦ g i a b c :=
    fun i hi ↦ (hg i hi).comp (show Measurable fun c : γ ↦ ((a, b), c) from
      measurable_const.prodMk measurable_id)
  exact (pc_lintegral_finset_sum s hg0).symm

private lemma pc_lintegral_add_three {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (η : Measure γ) [SFinite ν] [SFinite η]
    (g₁ g₂ : α → β → γ → ℝ≥0∞)
    (hg₁ : Measurable fun p : (α × β) × γ ↦ g₁ p.1.1 p.1.2 p.2) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, (g₁ a b c + g₂ a b c) ∂η ∂ν ∂μ =
      (∫⁻ a, ∫⁻ b, ∫⁻ c, g₁ a b c ∂η ∂ν ∂μ) + (∫⁻ a, ∫⁻ b, ∫⁻ c, g₂ a b c ∂η ∂ν ∂μ) := by
  have h1 : Measurable fun p : α × β ↦ ∫⁻ c, g₁ p.1 p.2 c ∂η := hg₁.lintegral_prod_right'
  have h2 : Measurable fun a : α ↦ ∫⁻ b, ∫⁻ c, g₁ a b c ∂η ∂ν := h1.lintegral_prod_right'
  rw [← lintegral_add_left h2]
  refine lintegral_congr fun a ↦ ?_
  have h1a : Measurable fun b : β ↦ ∫⁻ c, g₁ a b c ∂η :=
    h1.comp (show Measurable fun b : β ↦ (a, b) from measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left h1a]
  refine lintegral_congr fun b ↦ ?_
  have h0 : Measurable fun c : γ ↦ g₁ a b c :=
    hg₁.comp (show Measurable fun c : γ ↦ ((a, b), c) from measurable_const.prodMk measurable_id)
  exact lintegral_add_left h0 _

/-! ### Splitting `freshP` at threshold `β` -/

private lemma pc_freshP_small_le {a C c₁ ε R h ρ τ β : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hC : CubeScale ε R h X f) (hR : 10 ≤ R) :
    ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
      (if pcP C ε h f y w B < ENNReal.ofReal β then
        ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
      else 0) ≤
    ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) *
      (volume (wbox 2) * volume (wbox 1) * volume (box 3 2 1)) := by
  have hx_bound : ∀ x ∈ X,
      ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
        (if pcP C ε h f y w B < ENNReal.ofReal β then
          ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
        else 0) ≤
      ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) *
        (volume (wbox 2) * volume (wbox 1)) * ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) := by
    intro x hx
    have hm : ∀ y ∈ X, Measurable fun p : (E 2 × E 1) × Mat 3 2 ↦
        ENNReal.ofReal (f x p.2) * pcU a C c₁ ε R h ρ τ X f x y p.1.1 (slope p.2 p.1.1) p.1.2 *
          ENNReal.ofReal β := fun y hy ↦ by
      have hm1 : Measurable fun p : (E 2 × E 1) × Mat 3 2 ↦ ENNReal.ofReal (f x p.2) :=
        ENNReal.measurable_ofReal.comp ((hC.meas x).comp measurable_snd)
      have hm2 : Measurable fun p : (E 2 × E 1) × Mat 3 2 ↦
          pcU a C c₁ ε R h ρ τ X f x y p.1.1 (slope p.2 p.1.1) p.1.2 :=
        (pc_measurable_U hC hx hy).comp
          (((measurable_fst.comp measurable_fst).prodMk
            (pc_measurable_slope.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).prodMk
            (measurable_snd.comp measurable_fst))
      exact (hm1.mul hm2).mul measurable_const
    calc ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
            (if pcP C ε h f y w B < ENNReal.ofReal β then
              ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
            else 0)
        ≤ ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
            ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * ENNReal.ofReal β := by
          refine Finset.sum_le_sum fun y _ ↦ lintegral_mono fun w ↦ lintegral_mono fun q ↦
            lintegral_mono fun B ↦ ?_
          split_ifs with hlt
          · exact mul_le_mul' le_rfl hlt.le
          · exact zero_le
      _ = ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
            ∑ y ∈ X, ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q *
              ENNReal.ofReal β :=
          pc_sum_lintegral_three
            ((volume : Measure (E 2)).restrict (wbox 2))
            ((volume : Measure (E 1)).restrict (wbox 1))
            (volume : Measure (Mat 3 2)) X
            (fun y w q B ↦ ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q *
              ENNReal.ofReal β) hm
      _ ≤ ∫⁻ _w in wbox 2, ∫⁻ _q in wbox 1, ∫⁻ B : Mat 3 2,
            ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) *
              ENNReal.ofReal (f x B) := by
          refine lintegral_mono fun w ↦ lintegral_mono fun q ↦ lintegral_mono fun B ↦ ?_
          calc ∑ y ∈ X, ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q *
                ENNReal.ofReal β
              = ENNReal.ofReal β * ENNReal.ofReal (f x B) *
                  ∑ y ∈ X, pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ ↦ by ring
            _ ≤ ENNReal.ofReal β * ENNReal.ofReal (f x B) *
                  ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) :=
                mul_le_mul' le_rfl (pc_sum_U_le hC hR hx w (slope B w) q)
            _ = ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) *
                  ENNReal.ofReal (f x B) := by ring
      _ = ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) *
            (volume (wbox 2) * volume (wbox 1)) * ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) := by
          rw [setLIntegral_const, setLIntegral_const,
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          ring
  calc ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
          (if pcP C ε h f y w B < ENNReal.ofReal β then
            ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
          else 0)
      ≤ ∑ x ∈ X, ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) *
          (volume (wbox 2) * volume (wbox 1)) * ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) :=
        Finset.sum_le_sum hx_bound
    _ = ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) *
          (volume (wbox 2) * volume (wbox 1)) * ∑ x ∈ X, ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) *
          (volume (wbox 2) * volume (wbox 1) * volume (box 3 2 1)) := by
        calc _ ≤ ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) *
              (volume (wbox 2) * volume (wbox 1)) * volume (box 3 2 1) :=
            mul_le_mul' le_rfl (pc_sum_lintegral_f_le hC)
          _ = _ := by ring

private lemma pc_freshP_large_le {a C c₁ ε R h ρ τ β : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hC : CubeScale ε R h X f) (hε : 0 < ε)
    (hρ : h ≤ ρ) (hτ : 0 < τ) (hβ : 0 < β) :
    ENNReal.ofReal β *
      (∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
        (if ENNReal.ofReal β ≤ pcP C ε h f y w B then
          ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
        else 0)) ≤
    ENNReal.ofReal (2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ)) *
      (ENNReal.ofReal ((4 * h / (τ * ρ)) ^ 3) *
        ((volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) *
          (volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1))) *
      (2 * ENNReal.ofReal ((β / (2 * ((volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1)).toReal))⁻¹ ^ 2) *
        ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
        (volume (wbox 2) * volume (wbox 1) * volume (wbox 1) * volume (box 3 2 1))) := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hC.h_pos hρ
  set C_U : ℝ≥0∞ := ENNReal.ofReal ((4 * h / (τ * ρ)) ^ 3) *
    ((volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) *
      (volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1))
  have hCU_ne : C_U ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne)
  have hstep1 : ∀ x ∈ X, ∀ y ∈ X, ∀ w : E 2,
      ENNReal.ofReal β * ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
        (if ENNReal.ofReal β ≤ pcP C ε h f y w B then
          ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
        else 0) ≤
      ∫⁻ B : Mat 3 2,
        (if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x B) else 0) *
        (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
          then pcP C ε h f y w B * pcP C ε h f y w B else 0) * C_U := by
    intro x hx y hy w
    have hqB_meas : Measurable fun p : E 1 × Mat 3 2 ↦
        ENNReal.ofReal (f x p.2) *
          (if ENNReal.ofReal β ≤ pcP C ε h f y w p.2 then pcP C ε h f y w p.2 * pcP C ε h f y w p.2 else 0) *
          pcU a C c₁ ε R h ρ τ X f x y w (slope p.2 w) p.1 := by
      have hm1 : Measurable fun p : E 1 × Mat 3 2 ↦ ENNReal.ofReal (f x p.2) :=
        ENNReal.measurable_ofReal.comp ((hC.meas x).comp measurable_snd)
      have hmp : Measurable fun p : E 1 × Mat 3 2 ↦ pcP C ε h f y w p.2 :=
        (pc_measurable_P hC hy).comp
          (show Measurable fun p : E 1 × Mat 3 2 ↦ (w, p.2) from
            measurable_const.prodMk measurable_snd)
      have hm2 : Measurable fun p : E 1 × Mat 3 2 ↦
          if ENNReal.ofReal β ≤ pcP C ε h f y w p.2 then pcP C ε h f y w p.2 * pcP C ε h f y w p.2 else 0 :=
        Measurable.ite (measurableSet_le measurable_const hmp) (hmp.mul hmp) measurable_const
      have hm3 : Measurable fun p : E 1 × Mat 3 2 ↦
          pcU a C c₁ ε R h ρ τ X f x y w (slope p.2 w) p.1 :=
        (pc_measurable_U hC hx hy).comp
          (show Measurable fun p : E 1 × Mat 3 2 ↦ ((w, slope p.2 w), p.1) from
            (measurable_const.prodMk
              (pc_measurable_slope.comp
                (show Measurable fun p : E 1 × Mat 3 2 ↦ (p.2, w) from
                  measurable_snd.prodMk measurable_const))).prodMk measurable_fst)
      exact (hm1.mul hm2).mul hm3
    calc ENNReal.ofReal β * ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
            (if ENNReal.ofReal β ≤ pcP C ε h f y w B then
              ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
            else 0)
        = ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
            ENNReal.ofReal β *
              (if ENNReal.ofReal β ≤ pcP C ε h f y w B then
                ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
              else 0) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun q ↦ ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
            ENNReal.ofReal (f x B) *
              (if ENNReal.ofReal β ≤ pcP C ε h f y w B then pcP C ε h f y w B * pcP C ε h f y w B else 0) *
              pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q := by
          refine lintegral_mono fun q ↦ lintegral_mono fun B ↦ ?_
          split_ifs with hge
          · calc ENNReal.ofReal β *
                    (ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B)
                = ENNReal.ofReal (f x B) * (ENNReal.ofReal β * pcP C ε h f y w B) *
                    pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q := by ring
              _ ≤ ENNReal.ofReal (f x B) * (pcP C ε h f y w B * pcP C ε h f y w B) *
                    pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q :=
                  mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hge le_rfl)) le_rfl
          · simp
      _ = ∫⁻ B : Mat 3 2, ∫⁻ q in wbox 1,
            ENNReal.ofReal (f x B) *
              (if ENNReal.ofReal β ≤ pcP C ε h f y w B then pcP C ε h f y w B * pcP C ε h f y w B else 0) *
              pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q :=
          lintegral_lintegral_swap hqB_meas.aemeasurable
      _ = ∫⁻ B : Mat 3 2,
            ENNReal.ofReal (f x B) *
              (if ENNReal.ofReal β ≤ pcP C ε h f y w B then pcP C ε h f y w B * pcP C ε h f y w B else 0) *
              ∫⁻ q in wbox 1, pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q := by
          refine lintegral_congr fun B ↦ ?_
          have hmU : Measurable fun q : E 1 ↦ pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q :=
            (pc_measurable_U hC hx hy).comp
              (show Measurable fun q : E 1 ↦ ((w, slope B w), q) from
                measurable_const.prodMk measurable_id)
          exact lintegral_const_mul _ hmU
      _ ≤ ∫⁻ B : Mat 3 2,
            (if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x B) else 0) *
            (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
              then pcP C ε h f y w B * pcP C ε h f y w B else 0) * C_U := by
          refine lintegral_mono fun B ↦ ?_
          calc ENNReal.ofReal (f x B) *
                  (if ENNReal.ofReal β ≤ pcP C ε h f y w B then pcP C ε h f y w B * pcP C ε h f y w B else 0) *
                  ∫⁻ q in wbox 1, pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q
              ≤ ENNReal.ofReal (f x B) *
                  (if ENNReal.ofReal β ≤ pcP C ε h f y w B then pcP C ε h f y w B * pcP C ε h f y w B else 0) *
                  (if ‖y - x‖ ≤ 2 * ρ ∧ fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) then C_U else 0) :=
                mul_le_mul' le_rfl (pc_lintegral_U_le hC.h_pos hρ_pos hτ x y w (slope B w))
            _ = (if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x B) else 0) *
                  (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
                    then pcP C ε h f y w B * pcP C ε h f y w B else 0) * C_U := by
                by_cases h1 : ‖y - x‖ ≤ 2 * ρ <;>
                by_cases h2 : fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) <;>
                by_cases h3 : ENNReal.ofReal β ≤ pcP C ε h f y w B <;>
                simp [h1, h2, h3]
  have hm_xy : ∀ x ∈ X, ∀ y ∈ X, Measurable fun p : E 2 × Mat 3 2 ↦
      (if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x p.2) else 0) *
      (if fib1 (f y) p.1 (slope p.2 p.1) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y p.1 p.2
        then pcP C ε h f y p.1 p.2 * pcP C ε h f y p.1 p.2 else 0) * C_U := fun x _ y hy ↦ by
    have hm1 : Measurable fun p : E 2 × Mat 3 2 ↦
        if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x p.2) else 0 :=
      Measurable.ite (measurableSet_le measurable_const measurable_const)
        (ENNReal.measurable_ofReal.comp ((hC.meas x).comp measurable_snd)) measurable_const
    have hmsl : Measurable fun p : E 2 × Mat 3 2 ↦ slope p.2 p.1 :=
      pc_measurable_slope.comp (measurable_snd.prodMk measurable_fst)
    have hmf1 : Measurable fun p : E 2 × Mat 3 2 ↦ fib1 (f y) p.1 (slope p.2 p.1) :=
      (pc_measurable_fib1 hC hy).comp (measurable_fst.prodMk hmsl)
    have hmp : Measurable fun p : E 2 × Mat 3 2 ↦ pcP C ε h f y p.1 p.2 :=
      pc_measurable_P hC hy
    have hm2 : Measurable fun p : E 2 × Mat 3 2 ↦
        if fib1 (f y) p.1 (slope p.2 p.1) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y p.1 p.2
        then pcP C ε h f y p.1 p.2 * pcP C ε h f y p.1 p.2 else 0 :=
      Measurable.ite ((measurableSet_le hmf1 measurable_const).inter
        (measurableSet_le measurable_const hmp)) (hmp.mul hmp) measurable_const
    exact (hm1.mul hm2).mul measurable_const
  calc ENNReal.ofReal β *
          (∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
            (if ENNReal.ofReal β ≤ pcP C ε h f y w B then
              ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
            else 0))
      = ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ENNReal.ofReal β * ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
          (if ENNReal.ofReal β ≤ pcP C ε h f y w B then
            ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
          else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ B : Mat 3 2,
          (if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x B) else 0) *
          (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
            then pcP C ε h f y w B * pcP C ε h f y w B else 0) * C_U :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦
          lintegral_mono fun w ↦ hstep1 x hx y hy w
    _ = ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ B : Mat 3 2,
          (∑ x ∈ X, if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x B) else 0) *
          (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
            then pcP C ε h f y w B * pcP C ε h f y w B else 0) * C_U := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hm_xy1 : ∀ x ∈ X, Measurable fun w : E 2 ↦ ∫⁻ B : Mat 3 2,
            (if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x B) else 0) *
            (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
              then pcP C ε h f y w B * pcP C ε h f y w B else 0) * C_U :=
          fun x hx ↦ (hm_xy x hx y hy).lintegral_prod_right'
        rw [← pc_lintegral_finset_sum X hm_xy1]
        refine lintegral_congr fun w ↦ ?_
        have hm_xy2 : ∀ x ∈ X, Measurable fun B : Mat 3 2 ↦
            (if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x B) else 0) *
            (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
              then pcP C ε h f y w B * pcP C ε h f y w B else 0) * C_U :=
          fun x hx ↦ (hm_xy x hx y hy).comp (measurable_const.prodMk measurable_id)
        rw [← pc_lintegral_finset_sum X hm_xy2]
        refine lintegral_congr fun B ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ ENNReal.ofReal (2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ)) * C_U *
          ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ B : Mat 3 2,
            (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
              then pcP C ε h f y w B * pcP C ε h f y w B else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCU_ne)]
        refine lintegral_mono fun w ↦ ?_
        rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCU_ne)]
        refine lintegral_mono fun B ↦ ?_
        calc (∑ x ∈ X, if ‖y - x‖ ≤ 2 * ρ then ENNReal.ofReal (f x B) else 0) *
                (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
                  then pcP C ε h f y w B * pcP C ε h f y w B else 0) * C_U
            ≤ ENNReal.ofReal (2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ)) *
                (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
                  then pcP C ε h f y w B * pcP C ε h f y w B else 0) * C_U :=
              mul_le_mul' (mul_le_mul' (pc_ball_sum_le hC hε hy hρ B) le_rfl) le_rfl
          _ = ENNReal.ofReal (2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ)) * C_U *
                (if fib1 (f y) w (slope B w) ≤ h ^ (c₁ - ε) ∧ ENNReal.ofReal β ≤ pcP C ε h f y w B
                  then pcP C ε h f y w B * pcP C ε h f y w B else 0) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (pc_J_le hC hβ)

private lemma pc_freshP_split {a C c₁ ε R h ρ τ β : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} (hC : CubeScale ε R h X f) :
    freshP a C c₁ ε R h ρ τ X f ≤
      (∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
        (if pcP C ε h f y w B < ENNReal.ofReal β then
          ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
        else 0)) +
      (∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
        (if ENNReal.ofReal β ≤ pcP C ε h f y w B then
          ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
        else 0)) := by
  change ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
    ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B ≤ _
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
  have hsm : Measurable fun p : (E 2 × E 1) × Mat 3 2 ↦
      if pcP C ε h f y p.1.1 p.2 < ENNReal.ofReal β then
        ENNReal.ofReal (f x p.2) * pcU a C c₁ ε R h ρ τ X f x y p.1.1 (slope p.2 p.1.1) p.1.2 *
          pcP C ε h f y p.1.1 p.2
      else 0 := by
    have hmp : Measurable fun p : (E 2 × E 1) × Mat 3 2 ↦ pcP C ε h f y p.1.1 p.2 :=
      (pc_measurable_P hC hy).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hmf : Measurable fun p : (E 2 × E 1) × Mat 3 2 ↦ ENNReal.ofReal (f x p.2) :=
      ENNReal.measurable_ofReal.comp ((hC.meas x).comp measurable_snd)
    have hmU : Measurable fun p : (E 2 × E 1) × Mat 3 2 ↦
        pcU a C c₁ ε R h ρ τ X f x y p.1.1 (slope p.2 p.1.1) p.1.2 :=
      (pc_measurable_U hC hx hy).comp
        (((measurable_fst.comp measurable_fst).prodMk
          (pc_measurable_slope.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).prodMk
          (measurable_snd.comp measurable_fst))
    exact Measurable.ite (measurableSet_lt hmp measurable_const) ((hmf.mul hmU).mul hmp)
      measurable_const
  rw [← pc_lintegral_add_three
    ((volume : Measure (E 2)).restrict (wbox 2))
    ((volume : Measure (E 1)).restrict (wbox 1))
    (volume : Measure (Mat 3 2))
    (fun w q B ↦ if pcP C ε h f y w B < ENNReal.ofReal β then
      ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
      else 0)
    (fun w q B ↦ if ENNReal.ofReal β ≤ pcP C ε h f y w B then
      ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
      else 0)
    hsm]
  refine lintegral_mono fun w ↦ lintegral_mono fun q ↦ lintegral_mono fun B ↦ ?_
  by_cases hlt : pcP C ε h f y w B < ENNReal.ofReal β
  · simp [hlt, not_le.mpr hlt]
  · simp [hlt, not_lt.mp hlt]

private lemma pc_exponent_bound {K₁ b a C l c₁ ε h ρ v₂ v₁ w₂ w₁ b₃ : ℝ}
    (hK₁ : 1 ≤ K₁) (hε : 0 < ε) (hh_pos : 0 < h) (hh_lt : h < 1) (hρ_pos : 0 < ρ)
    (hv₁_pos : 0 < v₁)
    (hκ : h ^ (3.492 - l - b + K₁ * ε) ≤ h / ρ)
    (hC_univ_le : 2 * (2 ^ (3.492 : ℝ) * 64 * v₂ * v₁ * 2 * (4 * v₁ ^ 2) * (w₂ * w₁ * w₁ * b₃)) ≤
      h ^ (-ε))
    (hcomb : h ^ (3 * C - 3.492 - l - a - c₁ + (K₁ + 5) * ε) *
        (h ^ (C - 3.492 - l + K₁ * ε) / 2) ≤
      2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ) *
        ((4 * h / (h ^ (K₁ * ε) * ρ)) ^ 3 * (v₂ * v₁)) *
        (2 * (h ^ (3 * C - 3.492 - l - a - c₁ + (K₁ + 5) * ε) / (2 * v₁))⁻¹ ^ 2 *
          h ^ (c₁ - 2 * C - 3 * ε) * (w₂ * w₁ * w₁ * b₃))) :
    -((8 * K₁ + 20) * ε) ≤
      12 * C - 3 * a - 4 * l - 5 * 3.492 - 4 * c₁ + (3.492 - 3) * (3.492 - l - b) := by
  set τ : ℝ := h ^ (K₁ * ε)
  set β : ℝ := h ^ (3 * C - 3.492 - l - a - c₁ + (K₁ + 5) * ε)
  set C_univ : ℝ := 2 * (2 ^ (3.492 : ℝ) * 64 * v₂ * v₁ * 2 * (4 * v₁ ^ 2) * (w₂ * w₁ * w₁ * b₃))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hh_pos _
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hh_pos _
  have hreal : β ^ 3 * h ^ (C - 3.492 - l + K₁ * ε) ≤
      C_univ * h ^ (-ε) * (τ ^ 3)⁻¹ * h ^ (c₁ - 2 * C - 3 * ε) * ((h / ρ) ^ 3 * ρ ^ (3.492 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * β ^ 2)
    have hβ0 : β ≠ 0 := hβ_pos.ne'
    have hτ0 : τ ≠ 0 := hτ_pos.ne'
    have hρ0 : ρ ≠ 0 := hρ_pos.ne'
    have hv₁0 : v₁ ≠ 0 := hv₁_pos.ne'
    have hlhs_eq : 2 * β ^ 2 * (β * (h ^ (C - 3.492 - l + K₁ * ε) / 2)) =
        β ^ 3 * h ^ (C - 3.492 - l + K₁ * ε) := by ring
    have hrhs_eq : 2 * β ^ 2 * (2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ) *
          ((4 * h / (τ * ρ)) ^ 3 * (v₂ * v₁)) *
          (2 * (β / (2 * v₁))⁻¹ ^ 2 * h ^ (c₁ - 2 * C - 3 * ε) * (w₂ * w₁ * w₁ * b₃))) =
        C_univ * h ^ (-ε) * (τ ^ 3)⁻¹ * h ^ (c₁ - 2 * C - 3 * ε) *
          ((h / ρ) ^ 3 * ρ ^ (3.492 : ℝ)) := by
      dsimp [C_univ]
      rw [inv_div]
      field_simp
      ring
    rw [hlhs_eq, hrhs_eq] at hmul
    exact hmul
  have hkr : (h / ρ) ^ 3 * ρ ^ (3.492 : ℝ) ≤
      h ^ (3.492 - (3.492 - 3) * (3.492 - l - b + K₁ * ε)) :=
    pc_kappa_rho_bound hh_pos hρ_pos hκ (by norm_num)
  have hβ3 : β ^ 3 = h ^ (3 * (3 * C - 3.492 - l - a - c₁ + (K₁ + 5) * ε)) := by
    dsimp [β]
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hh_pos.le]
    congr 1; ring
  have hτ3 : (τ ^ 3)⁻¹ = h ^ (-(3 * K₁ * ε)) := by
    dsimp [τ]
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hh_pos.le, ← Real.rpow_neg hh_pos.le]
    congr 1; ring
  set E_L : ℝ := 3 * (3 * C - 3.492 - l - a - c₁ + (K₁ + 5) * ε) + (C - 3.492 - l + K₁ * ε)
  set E_R : ℝ := -ε + -ε + -(3 * K₁ * ε) + (c₁ - 2 * C - 3 * ε) +
    (3.492 - (3.492 - 3) * (3.492 - l - b + K₁ * ε))
  have hpow_le : h ^ E_L ≤ h ^ E_R := by
    calc h ^ E_L
        = β ^ 3 * h ^ (C - 3.492 - l + K₁ * ε) := by
          rw [hβ3, ← Real.rpow_add hh_pos]
      _ ≤ C_univ * h ^ (-ε) * (τ ^ 3)⁻¹ * h ^ (c₁ - 2 * C - 3 * ε) *
            ((h / ρ) ^ 3 * ρ ^ (3.492 : ℝ)) := hreal
      _ ≤ h ^ (-ε) * h ^ (-ε) * h ^ (-(3 * K₁ * ε)) * h ^ (c₁ - 2 * C - 3 * ε) *
            h ^ (3.492 - (3.492 - 3) * (3.492 - l - b + K₁ * ε)) := by
          rw [hτ3]
          refine mul_le_mul ?_ hkr (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hh_pos _).le
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hh_pos _).le
          exact mul_le_mul_of_nonneg_right hC_univ_le (Real.rpow_pos_of_pos hh_pos _).le
      _ = h ^ E_R := by
          simp only [E_R, Real.rpow_add hh_pos]
  have hexp : E_R ≤ E_L := by
    by_contra hlt
    push_neg at hlt
    exact not_lt_of_ge hpow_le (Real.rpow_lt_rpow_of_exponent_gt hh_pos hh_lt hlt)
  have halg : 12 * C - 3 * a - 4 * l - 5 * 3.492 - 4 * c₁ + (3.492 - 3) * (3.492 - l - b) +
      (8 * K₁ + 20) * ε = (E_L - E_R) + (8 - 7.492) * (K₁ * ε) := by
    dsimp [E_L, E_R]; ring
  have hK₁ε_pos : 0 < K₁ * ε := mul_pos (by linarith) hε
  linarith

/-! ### Main theorem -/

/-- For cells as `plane_select` gives them, at a small scale and up to a small error, the count with planes
gives a linear inequality between the exponents. -/
theorem plane_count : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ ε : ℝ, 0 < ε → K₀ * ε ≤ 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ ε →
    ∀ R : ℝ, 10 ≤ R → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (b a C l c₁ h : ℝ) (X : Finset (Z 3 2))
      (f : Z 3 2 → Mat 3 2 → ℝ) (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)), h < h₀ →
      19 / 10 ≤ b → b ≤ 2 → 0 ≤ a → a ≤ 3 → 0 ≤ C → C ≤ 10 → 1 / 10 ≤ l → l ≤ 5 → 0 ≤ c₁ → c₁ ≤ 10 →
      PlaneScale b a C l c₁ ε η R h X f G →
        -(K₀ * ε) ≤ 12 * C - 3 * a - 4 * l - 5 * 3.492 - 4 * c₁ + (3.492 - 3) * (3.492 - l - b) := by
  rcases plane_fresh with ⟨K₁, hK₁, hfresh⟩
  refine ⟨8 * K₁ + 20, by linarith, fun ε hε hK₀ε η hη hηε R hR ↦ ?_⟩
  have hK₁ε : K₁ * ε ≤ 1 / 100 := by nlinarith
  rcases hfresh ε hε hK₁ε η hη hηε R hR with ⟨h₁, hh₁, hfresh_at⟩
  set V₂ : ℝ≥0∞ := (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1)
  set V₁ : ℝ≥0∞ := (volume : Measure (E 1)) (Metric.closedBall (0 : E 1) 1)
  set W₂ : ℝ≥0∞ := (volume : Measure (E 2)) (wbox 2)
  set W₁ : ℝ≥0∞ := (volume : Measure (E 1)) (wbox 1)
  set B₃ : ℝ≥0∞ := (volume : Measure (Mat 3 2)) (box 3 2 1)
  have hV₂_lt : V₂ < ⊤ := measure_closedBall_lt_top
  have hV₁_lt : V₁ < ⊤ := measure_closedBall_lt_top
  have hV₁_pos : 0 < V₁ := pc_volume_closedBall_pos 1
  have hW₂_lt : W₂ < ⊤ := pc_volume_wbox_lt_top 2
  have hW₁_lt : W₁ < ⊤ := pc_volume_wbox_lt_top 1
  have hB₃_lt : B₃ < ⊤ := pc_volume_box_lt_top 3 2
  set v₂ : ℝ := V₂.toReal
  set v₁ : ℝ := V₁.toReal
  set w₂ : ℝ := W₂.toReal
  set w₁ : ℝ := W₁.toReal
  set b₃ : ℝ := B₃.toReal
  have hv₂_nn : 0 ≤ v₂ := ENNReal.toReal_nonneg
  have hv₁_pos : 0 < v₁ := ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne
  have hw₂_nn : 0 ≤ w₂ := ENNReal.toReal_nonneg
  have hw₁_nn : 0 ≤ w₁ := ENNReal.toReal_nonneg
  have hb₃_nn : 0 ≤ b₃ := ENNReal.toReal_nonneg
  set m₀ : ℝ := w₂ * w₁ * b₃
  have hm₀_nn : 0 ≤ m₀ := by positivity
  set C_univ : ℝ := 2 * (2 ^ (3.492 : ℝ) * 64 * v₂ * v₁ * 2 * (4 * v₁ ^ 2) * (w₂ * w₁ * w₁ * b₃))
  have hC_univ_nn : 0 ≤ C_univ := by positivity
  set h₂ : ℝ := (2 * (m₀ + 1)) ^ (-(1 / ε))
  set h₃ : ℝ := (C_univ + 1) ^ (-(1 / ε))
  have hh₂ : 0 < h₂ := Real.rpow_pos_of_pos (by linarith) _
  have hh₃ : 0 < h₃ := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨min h₁ (min h₂ h₃), lt_min hh₁ (lt_min hh₂ hh₃), ?_⟩
  intro b a C l c₁ h X f G hh hb1 hb2 ha1 ha2 hC1 hC2 hl1 hl2 hc1 hc2 hP
  have hhh₁ : h < h₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hhh₂ : h < h₂ := lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _))
  have hhh₃ : h < h₃ := lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _))
  have hCube : CubeScale ε R h X f := hP.toCubeScale
  have hh_pos : 0 < h := hCube.h_pos
  have hh_lt : h < 1 := hCube.h_lt
  rcases hfresh_at b a C l c₁ h X f G hhh₁ hb1 hb2 ha1 ha2 hC1 hC2 hl1 hl2 hc1 hc2 hP with
    ⟨ρ, hρ_lo, hρ_hi, hκ, hL⟩
  have hρ_ge_h : h ≤ ρ := by
    calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
      _ ≤ h ^ (99 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh_pos hh_lt.le (by norm_num)
      _ ≤ ρ := hρ_lo
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hh_pos hρ_ge_h
  set τ : ℝ := h ^ (K₁ * ε)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hh_pos _
  set β : ℝ := h ^ (3 * C - 3.492 - l - a - c₁ + (K₁ + 5) * ε)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hh_pos _
  -- Split `freshP` into the `pcP < ofReal β` and `ofReal β ≤ pcP` parts.
  set I_small : ℝ≥0∞ :=
    ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
      (if pcP C ε h f y w B < ENNReal.ofReal β then
        ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
      else 0)
  set I_large : ℝ≥0∞ :=
    ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 3 2,
      (if ENNReal.ofReal β ≤ pcP C ε h f y w B then
        ENNReal.ofReal (f x B) * pcU a C c₁ ε R h ρ τ X f x y w (slope B w) q * pcP C ε h f y w B
      else 0)
  have hfresh_split : freshP a C c₁ ε R h ρ τ X f ≤ I_small + I_large :=
    pc_freshP_split hCube
  -- Bound `I_small` by half the lower bound on `freshP`.
  have hm₀_small : m₀ * h ^ ε ≤ 1 / 2 := by
    have h1 := pc_rpow_eps_mul_le_one (by linarith : 1 ≤ 2 * (m₀ + 1)) hε hh_pos hhh₂
    have hpos : 0 < h ^ ε := Real.rpow_pos_of_pos hh_pos _
    nlinarith
  have hI_small : I_small ≤ ENNReal.ofReal (h ^ (C - 3.492 - l + K₁ * ε) / 2) := by
    calc I_small
        ≤ ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) * (W₂ * W₁ * B₃) :=
          pc_freshP_small_le hCube hR
      _ = ENNReal.ofReal (m₀ * β * h ^ (a + c₁ - 2 * C - 4 * ε)) := by
          rw [← ENNReal.ofReal_toReal hW₂_lt.ne, ← ENNReal.ofReal_toReal hW₁_lt.ne,
            ← ENNReal.ofReal_toReal hB₃_lt.ne]
          change ENNReal.ofReal β * ENNReal.ofReal (h ^ (a + c₁ - 2 * C - 4 * ε)) *
              (ENNReal.ofReal w₂ * ENNReal.ofReal w₁ * ENNReal.ofReal b₃) = _
          rw [← ENNReal.ofReal_mul hβ_pos.le, ← ENNReal.ofReal_mul hw₂_nn,
            ← ENNReal.ofReal_mul (mul_nonneg hw₂_nn hw₁_nn),
            ← ENNReal.ofReal_mul (mul_nonneg hβ_pos.le (Real.rpow_pos_of_pos hh_pos _).le)]
          congr 1; dsimp [m₀]; ring
      _ = ENNReal.ofReal ((m₀ * h ^ ε) * h ^ (C - 3.492 - l + K₁ * ε)) := by
          congr 1
          have hexp : β * h ^ (a + c₁ - 2 * C - 4 * ε) =
              h ^ ε * h ^ (C - 3.492 - l + K₁ * ε) := by
            dsimp [β]
            rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos]
            congr 1; ring
          calc m₀ * β * h ^ (a + c₁ - 2 * C - 4 * ε)
              = m₀ * (β * h ^ (a + c₁ - 2 * C - 4 * ε)) := mul_assoc _ _ _
            _ = m₀ * (h ^ ε * h ^ (C - 3.492 - l + K₁ * ε)) := by rw [hexp]
            _ = (m₀ * h ^ ε) * h ^ (C - 3.492 - l + K₁ * ε) := (mul_assoc _ _ _).symm
      _ ≤ ENNReal.ofReal ((1 / 2) * h ^ (C - 3.492 - l + K₁ * ε)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm₀_small
            (Real.rpow_pos_of_pos hh_pos _).le)
      _ = ENNReal.ofReal (h ^ (C - 3.492 - l + K₁ * ε) / 2) := by congr 1; ring
  have hI_large_lo : ENNReal.ofReal (h ^ (C - 3.492 - l + K₁ * ε) / 2) ≤ I_large :=
    pc_ofReal_half_le (Real.rpow_pos_of_pos hh_pos _).le (hL.trans hfresh_split) hI_small
  -- Combine lower and upper bounds on `ENNReal.ofReal β * I_large`.
  have hcomb_enn :
      ENNReal.ofReal (β * (h ^ (C - 3.492 - l + K₁ * ε) / 2)) ≤
      ENNReal.ofReal (2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ) *
        ((4 * h / (τ * ρ)) ^ 3 * (v₂ * v₁)) *
        (2 * (β / (2 * v₁))⁻¹ ^ 2 * h ^ (c₁ - 2 * C - 3 * ε) * (w₂ * w₁ * w₁ * b₃))) := by
    have hlhs : ENNReal.ofReal (β * (h ^ (C - 3.492 - l + K₁ * ε) / 2)) =
        ENNReal.ofReal β * ENNReal.ofReal (h ^ (C - 3.492 - l + K₁ * ε) / 2) :=
      ENNReal.ofReal_mul hβ_pos.le
    rw [hlhs]
    refine (mul_le_mul' le_rfl hI_large_lo).trans ?_
    refine (pc_freshP_large_le hCube hε hρ_ge_h hτ_pos hβ_pos).trans_eq ?_
    change ENNReal.ofReal (2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ)) *
        (ENNReal.ofReal ((4 * h / (τ * ρ)) ^ 3) * (V₂ * V₁)) *
        (2 * ENNReal.ofReal ((β / (2 * v₁))⁻¹ ^ 2) *
          ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
          (W₂ * W₁ * W₁ * B₃)) = _
    rw [← ENNReal.ofReal_toReal hV₂_lt.ne, ← ENNReal.ofReal_toReal hV₁_lt.ne,
      ← ENNReal.ofReal_toReal hW₂_lt.ne, ← ENNReal.ofReal_toReal hW₁_lt.ne,
      ← ENNReal.ofReal_toReal hB₃_lt.ne, ← ENNReal.ofReal_ofNat 2]
    change ENNReal.ofReal (2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ)) *
        (ENNReal.ofReal ((4 * h / (τ * ρ)) ^ 3) * (ENNReal.ofReal v₂ * ENNReal.ofReal v₁)) *
        (ENNReal.ofReal 2 * ENNReal.ofReal ((β / (2 * v₁))⁻¹ ^ 2) *
          ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) *
          (ENNReal.ofReal w₂ * ENNReal.ofReal w₁ * ENNReal.ofReal w₁ * ENNReal.ofReal b₃)) = _
    have hnn1 : 0 ≤ 2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ) := by positivity
    have hnn2 : 0 ≤ (4 * h / (τ * ρ)) ^ 3 := by positivity
    have hnn12 : 0 ≤ 2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ) *
        ((4 * h / (τ * ρ)) ^ 3 * (v₂ * v₁)) := by positivity
    have hnnw12 : 0 ≤ w₂ * w₁ := mul_nonneg hw₂_nn hw₁_nn
    have hnnw123 : 0 ≤ w₂ * w₁ * w₁ := mul_nonneg hnnw12 hw₁_nn
    have hnn3a : 0 ≤ 2 * (β / (2 * v₁))⁻¹ ^ 2 := by positivity
    have hnn3b : 0 ≤ 2 * (β / (2 * v₁))⁻¹ ^ 2 * h ^ (c₁ - 2 * C - 3 * ε) := by positivity
    have hf2 : ENNReal.ofReal ((4 * h / (τ * ρ)) ^ 3) * (ENNReal.ofReal v₂ * ENNReal.ofReal v₁) =
        ENNReal.ofReal ((4 * h / (τ * ρ)) ^ 3 * (v₂ * v₁)) := by
      rw [← ENNReal.ofReal_mul hv₂_nn, ← ENNReal.ofReal_mul hnn2]
    have hf3w : ENNReal.ofReal w₂ * ENNReal.ofReal w₁ * ENNReal.ofReal w₁ * ENNReal.ofReal b₃ =
        ENNReal.ofReal (w₂ * w₁ * w₁ * b₃) := by
      rw [← ENNReal.ofReal_mul hw₂_nn, ← ENNReal.ofReal_mul hnnw12, ← ENNReal.ofReal_mul hnnw123]
    have hf3 : ENNReal.ofReal 2 * ENNReal.ofReal ((β / (2 * v₁))⁻¹ ^ 2) *
          ENNReal.ofReal (h ^ (c₁ - 2 * C - 3 * ε)) * ENNReal.ofReal (w₂ * w₁ * w₁ * b₃) =
        ENNReal.ofReal (2 * (β / (2 * v₁))⁻¹ ^ 2 * h ^ (c₁ - 2 * C - 3 * ε) *
          (w₂ * w₁ * w₁ * b₃)) := by
      rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul hnn3a, ← ENNReal.ofReal_mul hnn3b]
    rw [hf2, hf3w, hf3, ← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn12]
  have hcomb : β * (h ^ (C - 3.492 - l + K₁ * ε) / 2) ≤
      2 ^ (3.492 : ℝ) * h ^ (-ε) * ρ ^ (3.492 : ℝ) *
        ((4 * h / (τ * ρ)) ^ 3 * (v₂ * v₁)) *
        (2 * (β / (2 * v₁))⁻¹ ^ 2 * h ^ (c₁ - 2 * C - 3 * ε) * (w₂ * w₁ * w₁ * b₃)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb_enn
  have hC_univ_le : C_univ ≤ h ^ (-ε) := by
    have h1 := pc_rpow_eps_mul_le_one (by linarith : 1 ≤ C_univ + 1) hε hh_pos hhh₃
    have hpos : 0 < h ^ ε := Real.rpow_pos_of_pos hh_pos _
    have h2 : C_univ * h ^ ε ≤ 1 := by nlinarith
    rw [Real.rpow_neg hh_pos.le, ← one_div]
    exact (le_div_iff₀ hpos).mpr h2
  exact pc_exponent_bound hK₁ hε hh_pos hh_lt hρ_pos hv₁_pos hκ hC_univ_le hcomb

end KPlane
