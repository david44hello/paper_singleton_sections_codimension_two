-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.CountFresh

/-!
# Counting with a new matrix (Section 8.3)

The lower and the upper bound for the number of aligned pairs differ by the power `k/2 - 1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-! ### Basic measurability, box volumes, and threshold helpers -/

private lemma measurableSet_box (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) := by
  have h : box k m b = ⋂ i : Fin m, ⋂ j : Fin k, {A : Mat k m | |A i j| ≤ b} := by
    ext A; simp [box]
  rw [h]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have hc : Continuous fun A : Mat k m ↦ A i j :=
    show Continuous fun A : Fin m → Fin k → ℝ ↦ A i j from
      (continuous_apply j).comp (continuous_apply i)
  exact (isClosed_le hc.abs continuous_const).measurableSet

private lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hEq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hEq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cont_finset_prod {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hEq : (fun a ↦ ∏ j ∈ insert i s, f j a) = fun a ↦ f i a * ∏ j ∈ s, f j a := by
      ext a; exact Finset.prod_insert hi
    rw [hEq]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma my_lintegral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hEq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hEq, lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma measurable_indicator_one {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) : Measurable (s.indicator (1 : α → ℝ≥0∞)) :=
  (measurable_const : Measurable fun _ : α ↦ (1 : ℝ≥0∞)).indicator hs

private lemma volume_box_one (k m : ℕ) :
    (volume : Measure (Mat k m)) (box k m 1) = (2 : ℝ≥0∞) ^ (m * k) := by
  have h : box k m 1 =
      Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1 := by
    ext A
    constructor
    · intro hA i _ j _; exact abs_le.mp (hA i j)
    · intro hA i j; exact abs_le.mpr (hA i trivial j trivial)
  have hinner : (volume : Measure (Fin k → ℝ))
      (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1) = (2 : ℝ≥0∞) ^ k := by
    change (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc]
    have h2 : ENNReal.ofReal ((1 : ℝ) - -1) = 2 := by norm_num
    simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (Measure.pi fun _ : Fin m ↦ (volume : Measure (Fin k → ℝ))) (box k m 1) = _
  rw [h, Measure.pi_pi]
  simp only [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

private lemma isClosed_wbox (l : ℕ) : IsClosed (wbox l) := by
  have h : wbox l = ⋂ i : Fin l, {w : E l | |w i| ≤ 1} := by
    ext w; simp [wbox]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_le (EuclideanSpace.proj i).continuous.abs continuous_const

private lemma measurableSet_wbox (l : ℕ) : MeasurableSet (wbox l) :=
  (isClosed_wbox l).measurableSet

private lemma volume_coord_box (d : ℕ) (a b : Fin d → ℝ) (_hab : ∀ i, a i ≤ b i) :
    (volume : Measure (E d)) {x : E d | ∀ i, x i ∈ Set.Icc (a i) (b i)} =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  let s : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Set.Icc (a i) (b i)
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpre : (WithLp.ofLp : E d → Fin d → ℝ) ⁻¹' s =
      {x : E d | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
    ext x; simp only [s, Set.mem_preimage, Set.mem_univ_pi, Set.mem_setOf_eq]
  have hmp : MeasurePreserving (WithLp.ofLp : E d → Fin d → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  rw [← hpre, hmp.measure_preimage hs.nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) s = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc]

private lemma volume_wbox (l : ℕ) : (volume : Measure (E l)) (wbox l) = (2 : ℝ≥0∞) ^ l := by
  have h : wbox l = {x : E l | ∀ i : Fin l, x i ∈ Set.Icc (-1 : ℝ) 1} := by
    ext x; simp [wbox, abs_le]
  rw [h, volume_coord_box l (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ by norm_num)]
  have h2 : ENNReal.ofReal ((1 : ℝ) - -1) = 2 := by norm_num
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma continuous_slope : Continuous (fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  have h0 : Continuous fun p : Mat (l + 1) m × E l ↦ p.1 i 0 :=
    (show Continuous fun A : Fin m → Fin (l + 1) → ℝ ↦ A i 0 from
      (continuous_apply (0 : Fin (l + 1))).comp (continuous_apply i)).comp continuous_fst
  refine h0.add (cont_finset_sum _ _ fun j _ ↦ ?_)
  have h1 : Continuous fun p : Mat (l + 1) m × E l ↦ p.1 i j.succ :=
    (show Continuous fun A : Fin m → Fin (l + 1) → ℝ ↦ A i j.succ from
      (continuous_apply j.succ).comp (continuous_apply i)).comp continuous_fst
  have h2 : Continuous fun p : Mat (l + 1) m × E l ↦ p.2 j :=
    (EuclideanSpace.proj j).continuous.comp continuous_snd
  exact h1.mul h2

private lemma exists_h0_pow_le (C α : ℝ) (hα : 0 < α) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → C * h ^ α ≤ 1 := by
  set M := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨M ^ (-α⁻¹), Real.rpow_pos_of_pos hM _, fun h hh hh0 ↦ ?_⟩
  have h1 : h ^ α ≤ (M ^ (-α⁻¹)) ^ α :=
    Real.rpow_le_rpow hh.le hh0.le hα.le
  rw [← Real.rpow_mul hM.le, neg_mul, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one] at h1
  calc C * h ^ α ≤ M * h ^ α :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hh.le _)
    _ ≤ M * M⁻¹ := mul_le_mul_of_nonneg_left h1 hM.le
    _ = 1 := mul_inv_cancel₀ hM.ne'

private lemma sum_lintegral_f_le {R ε h : ℝ} {X : Finset (Z (l + 1) m)}
    {f : Z (l + 1) m → Mat (l + 1) m → ℝ} {S : Z (l + 1) m → E l → Finset (E m)}
    {G : Z (l + 1) m → Set (Mat (l + 1) m × E l)}
    (hOS : OneScale l m R ε h X f S G) :
    ∑ x ∈ X, ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B) ≤ (2 : ℝ≥0∞) ^ (m * (l + 1)) := by
  rw [← my_lintegral_finset_sum _ (fun x _ ↦ (hOS.meas x).ennreal_ofReal)]
  calc ∫⁻ B : Mat (l + 1) m, ∑ x ∈ X, ENNReal.ofReal (f x B)
      ≤ ∫⁻ B : Mat (l + 1) m, (box (l + 1) m 1).indicator 1 B := by
        refine lintegral_mono fun B ↦ ?_
        by_cases hB : B ∈ box (l + 1) m 1
        · rw [Set.indicator_of_mem hB, Pi.one_apply,
            ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hOS.nonneg x B)]
          exact ENNReal.ofReal_le_one.mpr (hOS.mass B)
        · simp only [Set.indicator, hB, ↓reduceIte]
          have h0 : ∀ x ∈ X, ENNReal.ofReal (f x B) = 0 := fun x _ ↦ by
            rw [hOS.chart x B hB, ENNReal.ofReal_zero]
          rw [Finset.sum_eq_zero h0]
    _ = volume (box (l + 1) m 1) := lintegral_indicator_one (measurableSet_box (l + 1) m 1)
    _ = (2 : ℝ≥0∞) ^ (m * (l + 1)) := volume_box_one (l + 1) m

/-! ### Measurable thickening via finite nets -/

private lemma exists_measurable_thickening {h ρ : ℝ} (hh : 0 < h) (hρ : 0 ≤ ρ)
    (S : E l → Finset (E m))
    (hS : MeasurableSet {q : E l × E m | ∃ c ∈ S q.1, ‖q.2 - c‖ ≤ h}) :
    ∃ U : Set (E l × E m), MeasurableSet U ∧
      {q : E l × E m | ∃ c ∈ S q.1, ‖q.2 - c‖ ≤ ρ} ⊆ U ∧
      U ⊆ {q : E l × E m | ∃ c ∈ S q.1, ‖q.2 - c‖ ≤ ρ + h} := by
  obtain ⟨t, htc, htfin, hcov⟩ :=
    (isCompact_closedBall (0 : E m) ρ).elim_finite_subcover_image
      (c := fun u : E m ↦ Metric.ball u h)
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hh))
  refine ⟨⋃ u ∈ t, (fun q : E l × E m ↦ (q.1, q.2 - u)) ⁻¹'
      {q : E l × E m | ∃ c ∈ S q.1, ‖q.2 - c‖ ≤ h}, ?_, ?_, ?_⟩
  · refine MeasurableSet.biUnion htfin.countable fun u _ ↦ ?_
    exact hS.preimage (continuous_fst.prodMk (continuous_snd.sub continuous_const)).measurable
  · rintro ⟨w, v⟩ ⟨c, hc, hvc⟩
    have hmem : v - c ∈ Metric.closedBall (0 : E m) ρ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hvc
    obtain ⟨u, hut, hu⟩ := Set.mem_iUnion₂.mp (hcov hmem)
    refine Set.mem_iUnion₂.mpr ⟨u, hut, ⟨c, hc, ?_⟩⟩
    have h1 : ‖v - c - u‖ < h := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    rw [sub_right_comm]
    exact h1.le
  · rintro ⟨w, v⟩ hq
    obtain ⟨u, hut, c, hc, hvu⟩ := Set.mem_iUnion₂.mp hq
    refine ⟨c, hc, ?_⟩
    have hu : ‖u‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using htc hut
    calc ‖v - c‖ = ‖(v - u - c) + u‖ := by congr 1; abel
      _ ≤ ‖v - u - c‖ + ‖u‖ := norm_add_le _ _
      _ ≤ h + ρ := add_le_add hvu hu
      _ = ρ + h := add_comm h ρ

private lemma exists_Q_meas {R ε h R' : ℝ} {X : Finset (Z (l + 1) m)}
    {f : Z (l + 1) m → Mat (l + 1) m → ℝ} {S : Z (l + 1) m → E l → Finset (E m)}
    {G : Z (l + 1) m → Set (Mat (l + 1) m × E l)}
    (hR' : 1 ≤ R') (hOS : OneScale l m R ε h X f S G) :
    ∃ Q : Z (l + 1) m → Set (Mat (l + 1) m × E l),
      (∀ y ∈ X, MeasurableSet (Q y)) ∧
      (∀ y ∈ X, ∀ B w', (∃ c ∈ S y w', ‖slope B w' - c‖ ≤ R' * h) → (B, w') ∈ Q y) ∧
      (∀ y ∈ X, ∀ B w', (B, w') ∈ Q y → ∃ c ∈ S y w', ‖slope B w' - c‖ ≤ (R' + 1) * h) := by
  classical
  have hEx : ∀ y : Z (l + 1) m,
      ∃ Qy : Set (Mat (l + 1) m × E l),
        (y ∈ X → MeasurableSet Qy) ∧
        (y ∈ X → ∀ B w', (∃ c ∈ S y w', ‖slope B w' - c‖ ≤ R' * h) → (B, w') ∈ Qy) ∧
        (y ∈ X → ∀ B w', (B, w') ∈ Qy → ∃ c ∈ S y w', ‖slope B w' - c‖ ≤ (R' + 1) * h) := by
    intro y
    by_cases hy : y ∈ X
    · obtain ⟨U, hUm, hsub1, hsub2⟩ := exists_measurable_thickening hOS.h_pos
        (mul_nonneg (by linarith) hOS.h_pos.le) (S y) (hOS.slopes_meas y hy)
      refine ⟨(fun p : Mat (l + 1) m × E l ↦ (p.2, slope p.1 p.2)) ⁻¹' U, ?_, ?_, ?_⟩
      · intro _
        exact hUm.preimage (continuous_snd.prodMk continuous_slope).measurable
      · intro _ B w' h1
        exact hsub1 h1
      · intro _ B w' h2
        have h3 := hsub2 h2
        simpa [add_mul, one_mul] using h3
    · exact ⟨∅, fun h ↦ absurd h hy, fun h ↦ absurd h hy, fun h ↦ absurd h hy⟩
  choose Q hQ1 hQ2 hQ3 using hEx
  exact ⟨Q, fun y hy ↦ hQ1 y hy, fun y hy ↦ hQ2 y hy, fun y hy ↦ hQ3 y hy⟩

private lemma exists_AdmM_meas {R ε h R' η : ℝ} {X : Finset (Z (l + 1) m)}
    {f : Z (l + 1) m → Mat (l + 1) m → ℝ} {S : Z (l + 1) m → E l → Finset (E m)}
    {G : Z (l + 1) m → Set (Mat (l + 1) m × E l)}
    (hR' : 1 ≤ R') (hOS : OneScale l m R ε h X f S G) :
    ∃ AdmM : Z (l + 1) m → Z (l + 1) m → Set (E l),
      (∀ x ∈ X, ∀ y ∈ X, MeasurableSet (AdmM x y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ w, Adm l m R' η h S x y w → w ∈ AdmM x y) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ w, w ∈ AdmM x y → Adm l m (R' + 1) η h S x y w) := by
  classical
  have hEx : ∀ x y : Z (l + 1) m,
      ∃ M : Set (E l),
        (x ∈ X → y ∈ X → MeasurableSet M) ∧
        (x ∈ X → y ∈ X → ∀ w, Adm l m R' η h S x y w → w ∈ M) ∧
        (x ∈ X → y ∈ X → ∀ w, w ∈ M → Adm l m (R' + 1) η h S x y w) := by
    intro x y
    by_cases hxy : x ∈ X ∧ y ∈ X ∧
        h ^ (1 + η) ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ h ^ (1 - η) ∧ h ^ (1 + η) ≤ |(y - x).1 0|
    · obtain ⟨hx, hy, hnorm1, hnorm2, ht_ge⟩ := hxy
      set t : ℝ := (y - x).1 0
      have ht_pos : 0 < |t| := lt_of_lt_of_le (Real.rpow_pos_of_pos hOS.h_pos _) ht_ge
      have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
      set v₀ : E m := t⁻¹ • (y - x).2
      set ρ : ℝ := R' * h ^ (2 - η) / |t|
      have hρ : 0 ≤ ρ := div_nonneg
        (mul_nonneg (by linarith) (Real.rpow_nonneg hOS.h_pos.le _)) ht_pos.le
      obtain ⟨U, hUm, hsub1, hsub2⟩ :=
        exists_measurable_thickening hOS.h_pos hρ (S x) (hOS.slopes_meas x hx)
      refine ⟨{w : E l | (∀ i : Fin l, |(y - x).1 i.succ - t * w i| ≤ R' * h ^ 2) ∧
          (w, v₀) ∈ U}, ?_, ?_, ?_⟩
      · intro _ _
        have h1 : MeasurableSet {w : E l | ∀ i : Fin l, |(y - x).1 i.succ - t * w i| ≤ R' * h ^ 2} := by
          have : {w : E l | ∀ i : Fin l, |(y - x).1 i.succ - t * w i| ≤ R' * h ^ 2} =
              ⋂ i : Fin l, {w : E l | |(y - x).1 i.succ - t * w i| ≤ R' * h ^ 2} := by
            ext w; simp
          rw [this]
          refine MeasurableSet.iInter fun i ↦ ?_
          have hc : Continuous fun w : E l ↦ |(y - x).1 i.succ - t * w i| :=
            (continuous_const.sub (continuous_const.mul (EuclideanSpace.proj i).continuous)).abs
          exact (isClosed_le hc continuous_const).measurableSet
        have h2 : MeasurableSet {w : E l | (w, v₀) ∈ U} :=
          hUm.preimage (continuous_id.prodMk continuous_const).measurable
        exact h1.inter h2
      · intro _ _ w hadm
        refine ⟨hadm.2.2.2.1, ?_⟩
        obtain ⟨c, hc, hvc⟩ := hadm.2.2.2.2
        refine hsub1 ⟨c, hc, ?_⟩
        have hrew : v₀ - c = t⁻¹ • ((y - x).2 - t • c) := by
          rw [smul_sub, inv_smul_smul₀ ht_ne]
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right hvc ht_pos.le
      · intro _ _ w ⟨hlin, hU⟩
        refine ⟨hnorm1, hnorm2, ht_ge, fun i ↦ ?_, ?_⟩
        · calc |(y - x).1 i.succ - t * w i| ≤ R' * h ^ 2 := hlin i
            _ ≤ (R' + 1) * h ^ 2 := by nlinarith [sq_nonneg h]
        · obtain ⟨c, hc, hvc⟩ := hsub2 hU
          refine ⟨c, hc, ?_⟩
          have hrew : (y - x).2 - t • c = t • (v₀ - c) := by
            rw [smul_sub, smul_inv_smul₀ ht_ne]
          have ht_le : |t| ≤ h ^ (1 - η) := by
            have h1 : |t| ≤ ‖(y - x).1‖ := by
              simpa [t, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x).1 (0 : Fin (l + 1))
            have h2 : ‖(y - x).1‖ ≤ ‖y - x‖ := by
              rw [Prod.norm_def]; exact le_max_left _ _
            exact le_trans (le_trans h1 h2) hnorm2
          have hth : |t| * h ≤ h ^ (2 - η) := by
            calc |t| * h ≤ h ^ (1 - η) * h :=
                  mul_le_mul_of_nonneg_right ht_le hOS.h_pos.le
              _ = h ^ (1 - η) * h ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = h ^ ((1 - η) + 1) := (Real.rpow_add hOS.h_pos _ _).symm
              _ = h ^ (2 - η) := by congr 1; ring
          rw [hrew, norm_smul, Real.norm_eq_abs]
          calc |t| * ‖v₀ - c‖ ≤ |t| * (ρ + h) := mul_le_mul_of_nonneg_left hvc ht_pos.le
            _ = |t| * ρ + |t| * h := mul_add _ _ _
            _ = R' * h ^ (2 - η) + |t| * h := by
                rw [mul_div_cancel₀ _ ht_pos.ne']
            _ ≤ R' * h ^ (2 - η) + h ^ (2 - η) := add_le_add le_rfl hth
            _ = (R' + 1) * h ^ (2 - η) := by ring
    · refine ⟨∅, fun _ _ ↦ MeasurableSet.empty, ?_, fun _ _ _ hw ↦ hw.elim⟩
      intro hx hy w hadm
      exfalso
      exact hxy ⟨hx, hy, hadm.1, hadm.2.1, hadm.2.2.1⟩
  choose AdmM h1 h2 h3 using hEx
  exact ⟨AdmM, fun x hx y hy ↦ h1 x y hx hy,
    fun x hx y hy ↦ h2 x y hx hy, fun x hx y hy ↦ h3 x y hx hy⟩

/-! ### Center norm bound, volume packing, and Step 1 counting -/

private lemma norm_slope_le {B : Mat (l + 1) m} {w : E l}
    (hB : B ∈ box (l + 1) m 1) (hw : w ∈ wbox l) :
    ‖slope B w‖ ≤ Real.sqrt m * ((l : ℝ) + 1) := by
  rw [EuclideanSpace.norm_eq]
  have hterm : ∀ i : Fin m, ‖(slope B w) i‖ ^ 2 ≤ ((l : ℝ) + 1) ^ 2 := by
    intro i
    rw [Real.norm_eq_abs]
    have habs : |(slope B w) i| ≤ (l : ℝ) + 1 := by
      change |B i 0 + ∑ j : Fin l, B i j.succ * w j| ≤ (l : ℝ) + 1
      calc |B i 0 + ∑ j : Fin l, B i j.succ * w j|
          ≤ |B i 0| + |∑ j : Fin l, B i j.succ * w j| := abs_add_le _ _
        _ ≤ 1 + ∑ j : Fin l, |B i j.succ * w j| :=
            add_le_add (hB i 0) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ 1 + ∑ _ : Fin l, (1 : ℝ) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul]
            calc |B i j.succ| * |w j| ≤ 1 * 1 :=
                mul_le_mul (hB i j.succ) (hw j) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (l : ℝ) + 1 := by simp [add_comm]
    exact sq_le_sq' (by linarith [abs_nonneg ((slope B w) i)]) habs
  calc √(∑ i : Fin m, ‖(slope B w) i‖ ^ 2)
      ≤ √(∑ _ : Fin m, ((l : ℝ) + 1) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = √((m : ℝ) * ((l : ℝ) + 1) ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = Real.sqrt m * ((l : ℝ) + 1) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]

private lemma norm_center_le {R ε h : ℝ} {X : Finset (Z (l + 1) m)}
    {f : Z (l + 1) m → Mat (l + 1) m → ℝ} {S : Z (l + 1) m → E l → Finset (E m)}
    {G : Z (l + 1) m → Set (Mat (l + 1) m × E l)}
    (hR : 1 ≤ R) (hOS : OneScale l m R ε h X f S G)
    {x : Z (l + 1) m} (hx : x ∈ X) {w : E l} (hw : w ∈ wbox l) {c : E m} (hc : c ∈ S x w) :
    ‖c‖ ≤ Real.sqrt m * ((l : ℝ) + 1) + R := by
  have hpos : 0 < ∫ B in {B : Mat (l + 1) m | ‖slope B w - c‖ ≤ R * h}, f x B :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hOS.h_pos _) (hOS.slopes_heavy x hx w hw c hc)
  have hex : ∃ B : Mat (l + 1) m, ‖slope B w - c‖ ≤ R * h ∧ f x B ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hmeas : MeasurableSet {B : Mat (l + 1) m | ‖slope B w - c‖ ≤ R * h} :=
      (isClosed_le ((continuous_slope.comp (continuous_id.prodMk continuous_const)).sub
        continuous_const).norm continuous_const).measurableSet
    have hzero : ∫ B in {B : Mat (l + 1) m | ‖slope B w - c‖ ≤ R * h}, f x B = 0 :=
      MeasureTheory.integral_eq_zero_of_ae (ae_restrict_of_forall_mem hmeas fun B hB ↦ hno B hB)
    linarith
  obtain ⟨B, hBclose, hfne⟩ := hex
  have hBbox : B ∈ box (l + 1) m 1 := by
    by_contra hnot
    exact hfne (hOS.chart x B hnot)
  calc ‖c‖ = ‖slope B w - (slope B w - c)‖ := by congr 1; abel
    _ ≤ ‖slope B w‖ + ‖slope B w - c‖ := norm_sub_le _ _
    _ ≤ Real.sqrt m * ((l : ℝ) + 1) + R * h := add_le_add (norm_slope_le hBbox hw) hBclose
    _ ≤ Real.sqrt m * ((l : ℝ) + 1) + R := by
        have : R * h ≤ R := by nlinarith [hOS.h_lt, hR]
        linarith

private lemma volume_ball_Z_ge (z : Z (l + 1) m) {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal ((2 * ρ / ((l : ℝ) + 2)) ^ (l + 1) * (2 * ρ / ((m : ℝ) + 1)) ^ m) ≤
      (volume : Measure (Z (l + 1) m)) (Metric.ball z ρ) := by
  let r1 : ℝ := ρ / ((l : ℝ) + 2)
  let r2 : ℝ := ρ / ((m : ℝ) + 1)
  have hr1 : 0 < r1 := div_pos hρ (by positivity)
  have hr2 : 0 < r2 := div_pos hρ (by positivity)
  let S1 : Set (E (l + 1)) := {u | ∀ i, u i ∈ Set.Icc (z.1 i - r1) (z.1 i + r1)}
  let S2 : Set (E m) := {v | ∀ j, v j ∈ Set.Icc (z.2 j - r2) (z.2 j + r2)}
  have hsub : S1 ×ˢ S2 ⊆ Metric.ball z ρ := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
    refine max_lt ?_ ?_
    · rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin (l + 1), ‖(u - z.1) i‖ ^ 2 ≤ ((l : ℝ) + 1) * r1 ^ 2 := by
        calc ∑ i : Fin (l + 1), ‖(u - z.1) i‖ ^ 2
            ≤ ∑ _ : Fin (l + 1), r1 ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi := hu i
              rw [Real.norm_eq_abs]
              have habs : |(u - z.1) i| ≤ r1 := by
                change |u i - z.1 i| ≤ r1
                rw [abs_le]; constructor <;> linarith [hi.1, hi.2]
              exact sq_le_sq' (by linarith [abs_nonneg ((u - z.1) i)]) habs
          _ = ((l : ℝ) + 1) * r1 ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hlt : ((l : ℝ) + 1) * r1 ^ 2 < ρ ^ 2 := by
        have hden : 0 < ((l : ℝ) + 2) ^ 2 := by positivity
        have : ((l : ℝ) + 1) * (ρ / ((l : ℝ) + 2)) ^ 2 =
            ((l : ℝ) + 1) / ((l : ℝ) + 2) ^ 2 * ρ ^ 2 := by rw [div_pow]; ring
        rw [this]
        have hfrac : ((l : ℝ) + 1) / ((l : ℝ) + 2) ^ 2 < 1 := by
          rw [div_lt_one hden]; nlinarith
        nlinarith [sq_pos_of_pos hρ]
      calc √(∑ i : Fin (l + 1), ‖(u - z.1) i‖ ^ 2)
          < √(ρ ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (lt_of_le_of_lt hsq hlt)
        _ = ρ := Real.sqrt_sq hρ.le
    · rw [EuclideanSpace.norm_eq]
      have hsq : ∑ j : Fin m, ‖(v - z.2) j‖ ^ 2 ≤ (m : ℝ) * r2 ^ 2 := by
        calc ∑ j : Fin m, ‖(v - z.2) j‖ ^ 2
            ≤ ∑ _ : Fin m, r2 ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj := hv j
              rw [Real.norm_eq_abs]
              have habs : |(v - z.2) j| ≤ r2 := by
                change |v j - z.2 j| ≤ r2
                rw [abs_le]; constructor <;> linarith [hj.1, hj.2]
              exact sq_le_sq' (by linarith [abs_nonneg ((v - z.2) j)]) habs
          _ = (m : ℝ) * r2 ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hlt : (m : ℝ) * r2 ^ 2 < ρ ^ 2 := by
        have hden : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
        have : (m : ℝ) * (ρ / ((m : ℝ) + 1)) ^ 2 =
            (m : ℝ) / ((m : ℝ) + 1) ^ 2 * ρ ^ 2 := by rw [div_pow]; ring
        rw [this]
        have hfrac : (m : ℝ) / ((m : ℝ) + 1) ^ 2 < 1 := by
          rw [div_lt_one hden]; nlinarith
        nlinarith [sq_pos_of_pos hρ]
      calc √(∑ j : Fin m, ‖(v - z.2) j‖ ^ 2)
          < √(ρ ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (lt_of_le_of_lt hsq hlt)
        _ = ρ := Real.sqrt_sq hρ.le
  have hvol : (volume : Measure (Z (l + 1) m)) (S1 ×ˢ S2) =
      ENNReal.ofReal ((2 * ρ / ((l : ℝ) + 2)) ^ (l + 1) * (2 * ρ / ((m : ℝ) + 1)) ^ m) := by
    change (volume.prod volume) (S1 ×ˢ S2) = _
    rw [Measure.prod_prod]
    rw [volume_coord_box (l + 1) _ _ (fun i ↦ by linarith),
      volume_coord_box m _ _ (fun j ↦ by linarith)]
    have h1 : ∀ i : Fin (l + 1), z.1 i + r1 - (z.1 i - r1) = 2 * ρ / ((l : ℝ) + 2) := by
      intro i; simp [r1]; ring
    have h2 : ∀ j : Fin m, z.2 j + r2 - (z.2 j - r2) = 2 * ρ / ((m : ℝ) + 1) := by
      intro j; simp [r2]; ring
    simp only [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [← hvol]
  exact measure_mono hsub

private lemma volume_shear_tube_le (w : E l) (c : E m) {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (volume : Measure (Z (l + 1) m))
      {z : Z (l + 1) m | |z.1 0| ≤ A ∧ (∀ i : Fin l, |z.1 i.succ - z.1 0 * w i| ≤ B) ∧
        ∀ j : Fin m, |z.2 j - z.1 0 * c j| ≤ C} ≤
      ENNReal.ofReal (2 * A * (2 * B) ^ l * (2 * C) ^ m) := by
  let S1 : Set (E (l + 1)) :=
    {u | |u 0| ≤ A ∧ ∀ i : Fin l, |u i.succ - u 0 * w i| ≤ B}
  let S : Set (Z (l + 1) m) :=
    {z | |z.1 0| ≤ A ∧ (∀ i : Fin l, |z.1 i.succ - z.1 0 * w i| ≤ B) ∧
      ∀ j : Fin m, |z.2 j - z.1 0 * c j| ≤ C}
  let T : Set (ℝ × (Fin l → ℝ)) :=
    {p | |p.1| ≤ A ∧ ∀ i : Fin l, |p.2 i - p.1 * w i| ≤ B}
  have hS1_meas : MeasurableSet S1 := by
    have heq : S1 = {u : E (l + 1) | |u 0| ≤ A} ∩
        ⋂ i : Fin l, {u : E (l + 1) | |u i.succ - u 0 * w i| ≤ B} := by
      ext u; simp [S1]
    rw [heq]
    refine MeasurableSet.inter
      (isClosed_le (EuclideanSpace.proj (0 : Fin (l + 1))).continuous.abs continuous_const).measurableSet
      (MeasurableSet.iInter fun i ↦ ?_)
    have hc : Continuous fun u : E (l + 1) ↦ |u i.succ - u 0 * w i| :=
      ((EuclideanSpace.proj i.succ).continuous.sub
        ((EuclideanSpace.proj (0 : Fin (l + 1))).continuous.mul continuous_const)).abs
    exact (isClosed_le hc continuous_const).measurableSet
  have hS_meas : MeasurableSet S := by
    have heq : S = (Prod.fst ⁻¹' S1) ∩
        ⋂ j : Fin m, {z : Z (l + 1) m | |z.2 j - z.1 0 * c j| ≤ C} := by
      ext z; simp [S, S1, and_assoc]
    rw [heq]
    refine MeasurableSet.inter (hS1_meas.preimage continuous_fst.measurable)
      (MeasurableSet.iInter fun j ↦ ?_)
    have hc : Continuous fun z : Z (l + 1) m ↦ |z.2 j - z.1 0 * c j| :=
      (((EuclideanSpace.proj j).continuous.comp continuous_snd).sub
        (((EuclideanSpace.proj (0 : Fin (l + 1))).continuous.comp continuous_fst).mul
          continuous_const)).abs
    exact (isClosed_le hc continuous_const).measurableSet
  have hT_meas : MeasurableSet T := by
    have heq : T = {p : ℝ × (Fin l → ℝ) | |p.1| ≤ A} ∩
        ⋂ i : Fin l, {p : ℝ × (Fin l → ℝ) | |p.2 i - p.1 * w i| ≤ B} := by
      ext p; simp [T]
    rw [heq]
    refine MeasurableSet.inter
      (isClosed_le continuous_fst.abs continuous_const).measurableSet
      (MeasurableSet.iInter fun i ↦ ?_)
    have hpi : Continuous fun p : ℝ × (Fin l → ℝ) ↦ p.2 i :=
      (continuous_apply (A := fun _ : Fin l ↦ ℝ) i).comp continuous_snd
    have hc : Continuous fun p : ℝ × (Fin l → ℝ) ↦ |p.2 i - p.1 * w i| :=
      (hpi.sub (continuous_fst.mul continuous_const)).abs
    exact (isClosed_le hc continuous_const).measurableSet
  have hvol_T : (volume : Measure (ℝ × (Fin l → ℝ))) T =
      ENNReal.ofReal (2 * A * (2 * B) ^ l) := by
    change (volume.prod volume) T = _
    rw [Measure.prod_apply hT_meas]
    have hslice : ∀ t : ℝ, (volume : Measure (Fin l → ℝ)) (Prod.mk t ⁻¹' T) =
        (Set.Icc (-A) A).indicator (fun _ ↦ ENNReal.ofReal ((2 * B) ^ l)) t := by
      intro t
      by_cases ht : |t| ≤ A
      · have hmem : t ∈ Set.Icc (-A) A := abs_le.mp ht
        rw [Set.indicator_of_mem hmem]
        have heq : Prod.mk t ⁻¹' T =
            Set.univ.pi fun i : Fin l ↦ Set.Icc (t * w i - B) (t * w i + B) := by
          ext v
          simp only [Set.mem_preimage, T, Set.mem_setOf_eq, ht, true_and,
            Set.mem_univ_pi, Set.mem_Icc]
          constructor <;> intro h i
          · have hi := abs_le.mp (h i); exact ⟨by linarith, by linarith⟩
          · have hi := h i; exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [heq]
        change (Measure.pi fun _ : Fin l ↦ (volume : Measure ℝ)) _ = _
        rw [Measure.pi_pi]
        simp only [Real.volume_Icc]
        have hdiff : ∀ i : Fin l, t * w i + B - (t * w i - B) = 2 * B := fun _ ↦ by ring
        simp only [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by positivity)]
      · have hnot : t ∉ Set.Icc (-A) A := fun h ↦ ht (abs_le.mpr h)
        simp only [Set.indicator, hnot, ↓reduceIte]
        have heq : Prod.mk t ⁻¹' T = ∅ := by
          ext v; simp [T, ht]
        rw [heq, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) ↦ ℝ) 0
  have hmp_e : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (l + 1) ↦ ℝ) 0
  let S1' : Set (Fin (l + 1) → ℝ) :=
    {u | |u 0| ≤ A ∧ ∀ i : Fin l, |u i.succ - u 0 * w i| ≤ B}
  have hpre_e : e ⁻¹' T = S1' := by
    ext u
    have he1 : (e u).1 = u 0 := rfl
    have he2 : ∀ i : Fin l, (e u).2 i = u i.succ := fun i ↦ by
      change u ((0 : Fin (l + 1)).succAbove i) = u i.succ
      rw [Fin.succAbove_zero]
    simp only [Set.mem_preimage, T, S1', Set.mem_setOf_eq, he1, he2]
  have hS1'_meas : MeasurableSet S1' := by
    rw [← hpre_e]; exact hT_meas.preimage e.measurable
  have hpre_lp : (WithLp.ofLp : E (l + 1) → Fin (l + 1) → ℝ) ⁻¹' S1' = S1 := by
    ext u; rfl
  have hvol_S1 : (volume : Measure (E (l + 1))) S1 = ENNReal.ofReal (2 * A * (2 * B) ^ l) := by
    have hmp_lp : MeasurePreserving (WithLp.ofLp : E (l + 1) → Fin (l + 1) → ℝ) volume volume :=
      PiLp.volume_preserving_ofLp (Fin (l + 1))
    rw [← hpre_lp, hmp_lp.measure_preimage hS1'_meas.nullMeasurableSet,
      ← hpre_e, hmp_e.measure_preimage hT_meas.nullMeasurableSet, hvol_T]
  have hvol_S : (volume : Measure (Z (l + 1) m)) S =
      ENNReal.ofReal (2 * A * (2 * B) ^ l * (2 * C) ^ m) := by
    change (volume.prod volume) S = _
    rw [Measure.prod_apply hS_meas]
    have hslice : ∀ u : E (l + 1), (volume : Measure (E m)) (Prod.mk u ⁻¹' S) =
        S1.indicator (fun _ ↦ ENNReal.ofReal ((2 * C) ^ m)) u := by
      intro u
      by_cases hu : u ∈ S1
      · rw [Set.indicator_of_mem hu]
        have heq : Prod.mk u ⁻¹' S =
            {v : E m | ∀ j : Fin m, v j ∈ Set.Icc (u 0 * c j - C) (u 0 * c j + C)} := by
          ext v
          simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_Icc]
          constructor
          · intro h j
            have hj := abs_le.mp (h.2.2 j); exact ⟨by linarith, by linarith⟩
          · intro h
            refine ⟨hu.1, hu.2, fun j ↦ ?_⟩
            have hj := h j; exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [heq, volume_coord_box m _ _ (fun j ↦ by linarith)]
        have hdiff : ∀ j : Fin m, u 0 * c j + C - (u 0 * c j - C) = 2 * C := fun _ ↦ by ring
        simp only [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by positivity)]
      · simp only [Set.indicator, hu, ↓reduceIte]
        have heq : Prod.mk u ⁻¹' S = ∅ := by
          ext v
          simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro h; exact hu ⟨h.1, h.2.1⟩
        rw [heq, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator_const hS1_meas, hvol_S1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  exact le_of_eq hvol_S

private lemma card_X_le {R ε h : ℝ} {X : Finset (Z (l + 1) m)}
    {f : Z (l + 1) m → Mat (l + 1) m → ℝ} {S : Z (l + 1) m → E l → Finset (E m)}
    {G : Z (l + 1) m → Set (Mat (l + 1) m × E l)}
    (hR : 1 ≤ R) (hOS : OneScale l m R ε h X f S G) :
    (X.card : ℝ) ≤
      (2 * (R + 1)) ^ (l + 1 + m) * (R * ((l : ℝ) + 2)) ^ (l + 1) *
        (R * ((m : ℝ) + 1)) ^ m * h ^ (-2 * ((l : ℝ) + 1 + m)) := by
  have hh_pos_loc : 0 < h := hOS.h_pos
  set ρ : ℝ := R⁻¹ * h ^ 2 / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have hh2 : h ^ 2 ≤ 1 := by nlinarith [hOS.h_pos, hOS.h_lt]
    have : R⁻¹ * h ^ 2 ≤ 1 := by nlinarith [hOS.h_pos, hOS.h_lt]
    dsimp only [ρ]; linarith
  have hdisj : (X : Set (Z (l + 1) m)).PairwiseDisjoint fun x ↦ Metric.ball x ρ := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
    have hsep := hOS.separated x hx y hy hxy
    have htri : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(z - y) - (z - x)‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = ‖z - x‖ + ‖z - y‖ := add_comm _ _
    dsimp only [ρ] at hzx hzy; linarith
  let Big : Set (Z (l + 1) m) :=
    {u : E (l + 1) | ∀ i, u i ∈ Set.Icc (-(R + 1)) (R + 1)} ×ˢ
      {v : E m | ∀ j, v j ∈ Set.Icc (-(R + 1)) (R + 1)}
  have hsub : (⋃ x ∈ X, Metric.ball x ρ) ⊆ Big := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    rw [Metric.mem_ball, dist_eq_norm] at hzx
    have hz_norm : ‖z‖ ≤ R + 1 := by
      calc ‖z‖ = ‖(z - x) + x‖ := by congr 1; abel
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ρ + R := add_le_add hzx.le (hOS.bounded x hx)
        _ ≤ R + 1 := by linarith
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi : |z.1 i| ≤ R + 1 := by
        have h1 : |z.1 i| ≤ ‖z.1‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 i
        have h2 : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        linarith
      exact abs_le.mp hi
    · have hj : |z.2 j| ≤ R + 1 := by
        have h1 : |z.2 j| ≤ ‖z.2‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 j
        have h2 : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        linarith
      exact abs_le.mp hj
  have hvol_big : (volume : Measure (Z (l + 1) m)) Big =
      ENNReal.ofReal ((2 * (R + 1)) ^ (l + 1 + m)) := by
    change (volume.prod volume) Big = _
    rw [Measure.prod_prod,
      volume_coord_box (l + 1) _ _ (fun _ ↦ by linarith),
      volume_coord_box m _ _ (fun _ ↦ by linarith)]
    have h2R : (R + 1) - -(R + 1) = 2 * (R + 1) := by ring
    simp only [h2R, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← pow_add]
  set vball : ℝ := (2 * ρ / ((l : ℝ) + 2)) ^ (l + 1) * (2 * ρ / ((m : ℝ) + 1)) ^ m
  have hvball_pos : 0 < vball := by positivity
  have hmeas_pack : (X.card : ℝ≥0∞) * ENNReal.ofReal vball ≤
      ENNReal.ofReal ((2 * (R + 1)) ^ (l + 1 + m)) := by
    calc (X.card : ℝ≥0∞) * ENNReal.ofReal vball
        = ∑ _ ∈ X, ENNReal.ofReal vball := by simp [Finset.sum_const]
      _ ≤ ∑ x ∈ X, (volume : Measure (Z (l + 1) m)) (Metric.ball x ρ) :=
          Finset.sum_le_sum fun x _ ↦ volume_ball_Z_ge x hρ
      _ = (volume : Measure (Z (l + 1) m)) (⋃ x ∈ X, Metric.ball x ρ) :=
          (measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)).symm
      _ ≤ (volume : Measure (Z (l + 1) m)) Big := measure_mono hsub
      _ = ENNReal.ofReal ((2 * (R + 1)) ^ (l + 1 + m)) := hvol_big
  have hreal : (X.card : ℝ) * vball ≤ (2 * (R + 1)) ^ (l + 1 + m) := by
    have h1 : ENNReal.ofReal ((X.card : ℝ) * vball) ≤
        ENNReal.ofReal ((2 * (R + 1)) ^ (l + 1 + m)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact hmeas_pack
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hvball_eq : vball =
      h ^ (2 * (l + 1 + m)) /
        ((R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m) := by
    have hRne : R ≠ 0 := by linarith
    have h2ρ : 2 * ρ = h ^ 2 / R := by dsimp only [ρ]; field_simp
    simp only [vball, h2ρ, div_div, div_pow, ← pow_mul]
    rw [div_mul_div_comm, ← pow_add]
    congr 2
    ring
  rw [hvball_eq] at hreal
  have hD_pos : 0 < (R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m := by positivity
  have hh_pow : h ^ (2 * (l + 1 + m)) = h ^ (2 * ((l : ℝ) + 1 + m)) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have hmul : (X.card : ℝ) * h ^ (2 * ((l : ℝ) + 1 + m)) ≤
      (2 * (R + 1)) ^ (l + 1 + m) *
        ((R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m) := by
    rw [← hh_pow]
    exact (div_le_iff₀ hD_pos).mp (by simpa [mul_div_assoc] using hreal)
  have hh_pos : 0 < h ^ (2 * ((l : ℝ) + 1 + m)) := Real.rpow_pos_of_pos hOS.h_pos _
  calc (X.card : ℝ)
      = ((X.card : ℝ) * h ^ (2 * ((l : ℝ) + 1 + m))) * h ^ (-2 * ((l : ℝ) + 1 + m)) := by
        rw [mul_assoc, ← Real.rpow_add hOS.h_pos]
        have : 2 * ((l : ℝ) + 1 + m) + -2 * ((l : ℝ) + 1 + m) = 0 := by ring
        rw [this, Real.rpow_zero, mul_one]
    _ ≤ ((2 * (R + 1)) ^ (l + 1 + m) *
          ((R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m)) *
          h ^ (-2 * ((l : ℝ) + 1 + m)) :=
        mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hOS.h_pos.le _)
    _ = (2 * (R + 1)) ^ (l + 1 + m) * (R * ((l : ℝ) + 2)) ^ (l + 1) *
          (R * ((m : ℝ) + 1)) ^ m * h ^ (-2 * ((l : ℝ) + 1 + m)) := by ring

private noncomputable def admConst (l m : ℕ) (R R' : ℝ) : ℝ :=
  4 * (2 * (R' + 2)) ^ l * (2 * (R' + 2 + (Real.sqrt m * ((l : ℝ) + 1) + R))) ^ m *
    (R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m

private lemma admConst_pos (l m : ℕ) {R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R') :
    0 < admConst l m R R' := by
  unfold admConst
  positivity

private lemma card_adm_le {R ε h R' η : ℝ} {X : Finset (Z (l + 1) m)}
    {f : Z (l + 1) m → Mat (l + 1) m → ℝ} {S : Z (l + 1) m → E l → Finset (E m)}
    {G : Z (l + 1) m → Set (Mat (l + 1) m × E l)}
    (hR : 1 ≤ R) (hR' : 1 ≤ R') (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hOS : OneScale l m R ε h X f S G)
    {x : Z (l + 1) m} (hx : x ∈ X) {w : E l} (hw : w ∈ wbox l)
    [hdec : DecidablePred fun y ↦ Adm l m (R' + 1) η h S x y w] :
    (((X.filter fun y ↦ Adm l m (R' + 1) η h S x y w).card : ℝ)) ≤
      admConst l m R R' * h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η) := by
  classical
  have hh_pos_loc : 0 < h := hOS.h_pos
  set R₁ : ℝ := R' + 1
  set C_c : ℝ := Real.sqrt m * ((l : ℝ) + 1) + R
  set ρ : ℝ := R⁻¹ * h ^ 2 / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_le : ρ ≤ h ^ 2 / 2 := by
    have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    dsimp only [ρ]; nlinarith [sq_nonneg h]
  have hh2_le_1 : h ^ 2 ≤ h ^ (1 - η) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hOS.h_pos hOS.h_lt.le (by linarith)
  have hh2_le_2 : h ^ 2 ≤ h ^ (2 - η) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hOS.h_pos hOS.h_lt.le (by linarith)
  set A : ℝ := 2 * h ^ (1 - η)
  set B : ℝ := (R₁ + 1) * h ^ 2
  set C_rad : ℝ := (R₁ + 1 + C_c) * h ^ (2 - η)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B, R₁]; positivity
  have hC_rad : 0 ≤ C_rad := by dsimp only [C_rad, R₁, C_c]; positivity
  let Yc : E m → Finset (Z (l + 1) m) := fun c ↦
    X.filter fun y ↦
      ‖y - x‖ ≤ h ^ (1 - η) ∧
      (∀ i : Fin l, |(y - x).1 i.succ - (y - x).1 0 * w i| ≤ R₁ * h ^ 2) ∧
      ‖(y - x).2 - (y - x).1 0 • c‖ ≤ R₁ * h ^ (2 - η)
  have hcov : (X.filter fun y ↦ Adm l m (R' + 1) η h S x y w) ⊆ (S x w).biUnion Yc := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨hyX, _, hnorm, _, hlin, c, hc, hvc⟩ := hy
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hyX, hnorm, hlin, hvc⟩⟩
  have hcard_c : ∀ c ∈ S x w,
      ((Yc c).card : ℝ) ≤ admConst l m R R' * h ^ (-1 - ((m : ℝ) + 1) * η) := by
    intro c hc
    have hcnorm : ‖c‖ ≤ C_c := norm_center_le hR hOS hx hw hc
    have hdisj : ((Yc c) : Set (Z (l + 1) m)).PairwiseDisjoint fun y ↦ Metric.ball (y - x) ρ := by
      intro y₁ hy₁ y₂ hy₂ hne
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
      have hy₁X : y₁ ∈ X := (Finset.mem_filter.mp hy₁).1
      have hy₂X : y₂ ∈ X := (Finset.mem_filter.mp hy₂).1
      have hsep := hOS.separated y₁ hy₁X y₂ hy₂X hne
      have htri : ‖y₁ - y₂‖ ≤ ‖z - (y₁ - x)‖ + ‖z - (y₂ - x)‖ := by
        calc ‖y₁ - y₂‖ = ‖(z - (y₂ - x)) - (z - (y₁ - x))‖ := by congr 1; abel
          _ ≤ ‖z - (y₂ - x)‖ + ‖z - (y₁ - x)‖ := norm_sub_le _ _
          _ = ‖z - (y₁ - x)‖ + ‖z - (y₂ - x)‖ := add_comm _ _
      dsimp only [ρ] at hz₁ hz₂; linarith
    let Tube : Set (Z (l + 1) m) :=
      {z : Z (l + 1) m | |z.1 0| ≤ A ∧ (∀ i : Fin l, |z.1 i.succ - z.1 0 * w i| ≤ B) ∧
        ∀ j : Fin m, |z.2 j - z.1 0 * c j| ≤ C_rad}
    have hsub : (⋃ y ∈ Yc c, Metric.ball (y - x) ρ) ⊆ Tube := by
      intro z hz
      obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz
      rw [Metric.mem_ball, dist_eq_norm] at hzy
      have hmem := (Finset.mem_filter.mp hy).2
      set Δ : Z (l + 1) m := y - x
      have hzd : ‖z - Δ‖ ≤ h ^ 2 / 2 := le_trans hzy.le hρ_le
      have hzd1 : ∀ i : Fin (l + 1), |z.1 i - Δ.1 i| ≤ h ^ 2 / 2 := fun i ↦ by
        have h1 : |z.1 i - Δ.1 i| ≤ ‖z.1 - Δ.1‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z.1 - Δ.1) i
        have h2 : ‖z.1 - Δ.1‖ ≤ ‖z - Δ‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        linarith
      have hzd2 : ∀ j : Fin m, |z.2 j - Δ.2 j| ≤ h ^ 2 / 2 := fun j ↦ by
        have h1 : |z.2 j - Δ.2 j| ≤ ‖z.2 - Δ.2‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z.2 - Δ.2) j
        have h2 : ‖z.2 - Δ.2‖ ≤ ‖z - Δ‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        linarith
      refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hΔ0 : |Δ.1 0| ≤ h ^ (1 - η) := by
          have h1 : |Δ.1 0| ≤ ‖Δ.1‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Δ.1 (0 : Fin (l + 1))
          have h2 : ‖Δ.1‖ ≤ ‖Δ‖ := by rw [Prod.norm_def]; exact le_max_left _ _
          linarith [hmem.1]
        calc |z.1 0| = |(z.1 0 - Δ.1 0) + Δ.1 0| := by congr 1; ring
          _ ≤ |z.1 0 - Δ.1 0| + |Δ.1 0| := abs_add_le _ _
          _ ≤ h ^ 2 / 2 + h ^ (1 - η) := add_le_add (hzd1 0) hΔ0
          _ ≤ 2 * h ^ (1 - η) := by linarith
      · have hwi : |w i| ≤ 1 := hw i
        have heq : z.1 i.succ - z.1 0 * w i =
            (Δ.1 i.succ - Δ.1 0 * w i) + (z.1 i.succ - Δ.1 i.succ) -
              (z.1 0 - Δ.1 0) * w i := by ring
        rw [heq]
        calc |(Δ.1 i.succ - Δ.1 0 * w i) + (z.1 i.succ - Δ.1 i.succ) - (z.1 0 - Δ.1 0) * w i|
            ≤ |(Δ.1 i.succ - Δ.1 0 * w i) + (z.1 i.succ - Δ.1 i.succ)| +
                |(z.1 0 - Δ.1 0) * w i| := abs_sub _ _
          _ ≤ |Δ.1 i.succ - Δ.1 0 * w i| + |z.1 i.succ - Δ.1 i.succ| +
                |z.1 0 - Δ.1 0| * |w i| := by
                rw [abs_mul]; linarith [abs_add_le (Δ.1 i.succ - Δ.1 0 * w i) (z.1 i.succ - Δ.1 i.succ)]
          _ ≤ R₁ * h ^ 2 + h ^ 2 / 2 + (h ^ 2 / 2) * 1 := by
                have hm1 : |z.1 0 - Δ.1 0| * |w i| ≤ (h ^ 2 / 2) * 1 :=
                  mul_le_mul (hzd1 0) hwi (abs_nonneg _) (by positivity)
                linarith [hmem.2.1 i, hzd1 i.succ]
          _ = (R₁ + 1) * h ^ 2 := by ring
      · have hcj : |c j| ≤ C_c := by
          have h1 : |c j| ≤ ‖c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le c j
          linarith
        have hΔ2 : |Δ.2 j - Δ.1 0 * c j| ≤ R₁ * h ^ (2 - η) := by
          have h1 : |Δ.2 j - Δ.1 0 * c j| ≤ ‖Δ.2 - Δ.1 0 • c‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Δ.2 - Δ.1 0 • c) j
          linarith [hmem.2.2]
        have heq : z.2 j - z.1 0 * c j =
            (Δ.2 j - Δ.1 0 * c j) + (z.2 j - Δ.2 j) - (z.1 0 - Δ.1 0) * c j := by ring
        rw [heq]
        calc |(Δ.2 j - Δ.1 0 * c j) + (z.2 j - Δ.2 j) - (z.1 0 - Δ.1 0) * c j|
            ≤ |(Δ.2 j - Δ.1 0 * c j) + (z.2 j - Δ.2 j)| + |(z.1 0 - Δ.1 0) * c j| := abs_sub _ _
          _ ≤ |Δ.2 j - Δ.1 0 * c j| + |z.2 j - Δ.2 j| + |z.1 0 - Δ.1 0| * |c j| := by
                rw [abs_mul]; linarith [abs_add_le (Δ.2 j - Δ.1 0 * c j) (z.2 j - Δ.2 j)]
          _ ≤ R₁ * h ^ (2 - η) + h ^ 2 / 2 + (h ^ 2 / 2) * C_c := by
                have hm1 : |z.1 0 - Δ.1 0| * |c j| ≤ (h ^ 2 / 2) * C_c :=
                  mul_le_mul (hzd1 0) hcj (abs_nonneg _) (by positivity)
                linarith [hzd2 j]
          _ ≤ R₁ * h ^ (2 - η) + h ^ (2 - η) + h ^ (2 - η) * C_c := by
                have hC_pos : 0 ≤ C_c := by dsimp only [C_c]; positivity
                nlinarith
          _ = (R₁ + 1 + C_c) * h ^ (2 - η) := by ring
    set vball : ℝ := (2 * ρ / ((l : ℝ) + 2)) ^ (l + 1) * (2 * ρ / ((m : ℝ) + 1)) ^ m
    have hpack : ((Yc c).card : ℝ≥0∞) * ENNReal.ofReal vball ≤
        ENNReal.ofReal (2 * A * (2 * B) ^ l * (2 * C_rad) ^ m) := by
      calc ((Yc c).card : ℝ≥0∞) * ENNReal.ofReal vball
          = ∑ _ ∈ Yc c, ENNReal.ofReal vball := by simp [Finset.sum_const]
        _ ≤ ∑ y ∈ Yc c, (volume : Measure (Z (l + 1) m)) (Metric.ball (y - x) ρ) :=
            Finset.sum_le_sum fun y _ ↦ volume_ball_Z_ge (y - x) hρ
        _ = (volume : Measure (Z (l + 1) m)) (⋃ y ∈ Yc c, Metric.ball (y - x) ρ) :=
            (measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)).symm
        _ ≤ (volume : Measure (Z (l + 1) m)) Tube := measure_mono hsub
        _ ≤ ENNReal.ofReal (2 * A * (2 * B) ^ l * (2 * C_rad) ^ m) :=
            volume_shear_tube_le w c hA hB hC_rad
    have hreal : ((Yc c).card : ℝ) * vball ≤ 2 * A * (2 * B) ^ l * (2 * C_rad) ^ m := by
      have h1 : ENNReal.ofReal (((Yc c).card : ℝ) * vball) ≤
          ENNReal.ofReal (2 * A * (2 * B) ^ l * (2 * C_rad) ^ m) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        exact hpack
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hvball_eq : vball =
        h ^ (2 * (l + 1 + m)) /
          ((R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m) := by
      have hRne : R ≠ 0 := by linarith
      have h2ρ : 2 * ρ = h ^ 2 / R := by dsimp only [ρ]; field_simp
      simp only [vball, h2ρ, div_div, div_pow, ← pow_mul]
      rw [div_mul_div_comm, ← pow_add]
      congr 2
      ring
    have hD_pos : 0 < (R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m := by positivity
    rw [hvball_eq] at hreal
    have hmul : ((Yc c).card : ℝ) * h ^ (2 * ((l : ℝ) + 1 + m)) ≤
        (2 * A * (2 * B) ^ l * (2 * C_rad) ^ m) *
          ((R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m) := by
      have hh_pow : h ^ (2 * (l + 1 + m)) = h ^ (2 * ((l : ℝ) + 1 + m)) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [← hh_pow]
      exact (div_le_iff₀ hD_pos).mp (by simpa [mul_div_assoc] using hreal)
    have hrhs_eq :
        (2 * A * (2 * B) ^ l * (2 * C_rad) ^ m) *
            ((R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m) *
            h ^ (-2 * ((l : ℝ) + 1 + m)) =
          admConst l m R R' * h ^ (-1 - ((m : ℝ) + 1) * η) := by
      have h1 : (2 * B) ^ l = (2 * (R' + 2)) ^ l * h ^ (2 * (l : ℝ)) := by
        have hB' : 2 * B = (2 * (R' + 2)) * h ^ 2 := by dsimp only [B, R₁]; ring
        rw [hB', mul_pow, ← pow_mul, ← Real.rpow_natCast h]
        congr 2; push_cast; ring
      have h2 : (2 * C_rad) ^ m =
          (2 * (R' + 2 + C_c)) ^ m * h ^ ((m : ℝ) * (2 - η)) := by
        have hC' : 2 * C_rad = (2 * (R' + 2 + C_c)) * h ^ (2 - η) := by
          dsimp only [C_rad, R₁]; ring
        rw [hC', mul_pow, ← Real.rpow_natCast (h ^ (2 - η)),
          ← Real.rpow_mul hOS.h_pos.le]
        congr 2; ring
      have h3 : 2 * A = 4 * h ^ (1 - η) := by dsimp only [A]; ring
      rw [h3, h1, h2]
      have hexp :
          h ^ (1 - η) * h ^ (2 * (l : ℝ)) * h ^ ((m : ℝ) * (2 - η)) *
            h ^ (-2 * ((l : ℝ) + 1 + m)) =
          h ^ (-1 - ((m : ℝ) + 1) * η) := by
        rw [← Real.rpow_add hOS.h_pos, ← Real.rpow_add hOS.h_pos, ← Real.rpow_add hOS.h_pos]
        congr 1; ring
      calc (4 * h ^ (1 - η) * ((2 * (R' + 2)) ^ l * h ^ (2 * (l : ℝ))) *
              ((2 * (R' + 2 + C_c)) ^ m * h ^ ((m : ℝ) * (2 - η)))) *
            ((R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m) *
            h ^ (-2 * ((l : ℝ) + 1 + m))
          = (4 * (2 * (R' + 2)) ^ l * (2 * (R' + 2 + C_c)) ^ m *
              (R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m) *
            (h ^ (1 - η) * h ^ (2 * (l : ℝ)) * h ^ ((m : ℝ) * (2 - η)) *
              h ^ (-2 * ((l : ℝ) + 1 + m))) := by ring
        _ = admConst l m R R' * h ^ (-1 - ((m : ℝ) + 1) * η) := by
            rw [hexp]; rfl
    calc ((Yc c).card : ℝ)
        = (((Yc c).card : ℝ) * h ^ (2 * ((l : ℝ) + 1 + m))) * h ^ (-2 * ((l : ℝ) + 1 + m)) := by
          rw [mul_assoc, ← Real.rpow_add hOS.h_pos]
          have : 2 * ((l : ℝ) + 1 + m) + -2 * ((l : ℝ) + 1 + m) = 0 := by ring
          rw [this, Real.rpow_zero, mul_one]
      _ ≤ (2 * A * (2 * B) ^ l * (2 * C_rad) ^ m) *
            ((R * ((l : ℝ) + 2)) ^ (l + 1) * (R * ((m : ℝ) + 1)) ^ m) *
            h ^ (-2 * ((l : ℝ) + 1 + m)) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hOS.h_pos.le _)
      _ = admConst l m R R' * h ^ (-1 - ((m : ℝ) + 1) * η) := hrhs_eq
  have hle_sum : ((X.filter fun y ↦ Adm l m (R' + 1) η h S x y w).card : ℝ) ≤
      ∑ c ∈ S x w, ((Yc c).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hfinal : ((X.filter fun y ↦ Adm l m (R' + 1) η h S x y w).card : ℝ) ≤
      admConst l m R R' * h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η) := by
    calc ((X.filter fun y ↦ Adm l m (R' + 1) η h S x y w).card : ℝ)
        ≤ ∑ c ∈ S x w, ((Yc c).card : ℝ) := hle_sum
      _ ≤ ∑ _ ∈ S x w, (admConst l m R R' * h ^ (-1 - ((m : ℝ) + 1) * η)) :=
          Finset.sum_le_sum hcard_c
      _ = ((S x w).card : ℝ) * (admConst l m R R' * h ^ (-1 - ((m : ℝ) + 1) * η)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ h ^ (1 - (m : ℝ) - ε) * (admConst l m R R' * h ^ (-1 - ((m : ℝ) + 1) * η)) := by
          refine mul_le_mul_of_nonneg_right (hOS.slopes_card x hx w) ?_
          exact mul_nonneg (admConst_pos l m hR hR').le (Real.rpow_nonneg hOS.h_pos.le _)
      _ = admConst l m R R' * (h ^ (1 - (m : ℝ) - ε) * h ^ (-1 - ((m : ℝ) + 1) * η)) := by ring
      _ = admConst l m R R' * h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η) := by
          rw [← Real.rpow_add hOS.h_pos]; congr 2; ring
  refine le_trans (le_of_eq ?_) hfinal
  exact congrArg (fun s : Finset (Z (l + 1) m) ↦ (s.card : ℝ)) (by ext y; simp)

/-! ### Direction matrix, Gram determinant identity, and Step 3 geometry -/

private noncomputable def liftDir (w : E l) : E (l + 1) :=
  WithLp.toLp 2 (Fin.cons (1 : ℝ) (fun i ↦ w i))

private lemma liftDir_zero (w : E l) : liftDir w 0 = 1 := rfl

private lemma liftDir_succ (w : E l) (i : Fin l) : liftDir w i.succ = w i := rfl

private noncomputable def dirMat (w : Fin (l + 1) → E l) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun i j ↦ (liftDir (w j)) i

private noncomputable def gramMat {r : ℕ} (v : Fin r → E (l + 1)) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (v i) (v j)

private lemma real_inner_mul (x y : ℝ) : inner ℝ x y = x * y := by
  have h1 : inner ℝ (1 : ℝ) (1 : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_one, one_pow]
  calc inner ℝ x y = inner ℝ (x • (1 : ℝ)) (y • (1 : ℝ)) := by simp
    _ = x * (y * inner ℝ (1 : ℝ) (1 : ℝ)) := by
        rw [real_inner_smul_left, real_inner_smul_right]
    _ = x * y := by rw [h1, mul_one]

private lemma continuous_dirMat_det :
    Continuous fun ws : Fin (l + 1) → E l ↦ (dirMat ws).det := by
  have hentry : ∀ i j : Fin (l + 1), Continuous fun ws : Fin (l + 1) → E l ↦ dirMat ws i j := by
    intro i j
    refine Fin.cases ?_ (fun s ↦ ?_) i
    · simpa [dirMat, liftDir_zero] using
        (continuous_const : Continuous fun _ : Fin (l + 1) → E l ↦ (1 : ℝ))
    · have h1 : Continuous fun ws : Fin (l + 1) → E l ↦ ws j := continuous_apply j
      simpa [dirMat, liftDir_succ, Function.comp_def] using
        (EuclideanSpace.proj s).continuous.comp h1
  have hdet : (fun ws : Fin (l + 1) → E l ↦ (dirMat ws).det) =
      fun ws ↦ ∑ σ : Equiv.Perm (Fin (l + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (l + 1), dirMat ws (σ i) i := by
    ext ws
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact cont_finset_sum _ _ fun σ _ ↦
    continuous_const.mul (cont_finset_prod _ _ fun i _ ↦ hentry (σ i) i)

private lemma continuous_gramMat_liftDir_det (r : ℕ) :
    Continuous fun ws : Fin r → E l ↦ (gramMat (fun j ↦ liftDir (ws j))).det := by
  have hentry : ∀ a b : Fin r,
      Continuous fun ws : Fin r → E l ↦ gramMat (fun j ↦ liftDir (ws j)) a b := by
    intro a b
    have heq : (fun ws : Fin r → E l ↦ gramMat (fun j ↦ liftDir (ws j)) a b) =
        fun ws ↦ (1 : ℝ) + ∑ s : Fin l, ws a s * ws b s := by
      ext ws
      simp only [gramMat, Matrix.of_apply, PiLp.inner_apply, Fin.sum_univ_succ, liftDir_zero,
        liftDir_succ, real_inner_mul, one_mul]
    rw [heq]
    refine continuous_const.add (cont_finset_sum _ _ fun s _ ↦ ?_)
    have ha : Continuous fun ws : Fin r → E l ↦ ws a := continuous_apply a
    have hb : Continuous fun ws : Fin r → E l ↦ ws b := continuous_apply b
    exact ((EuclideanSpace.proj s).continuous.comp ha).mul
      ((EuclideanSpace.proj s).continuous.comp hb)
  have hdet : (fun ws : Fin r → E l ↦ (gramMat (fun j ↦ liftDir (ws j))).det) =
      fun ws ↦ ∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin r, gramMat (fun j ↦ liftDir (ws j)) (σ i) i := by
    ext ws
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact cont_finset_sum _ _ fun σ _ ↦
    continuous_const.mul (cont_finset_prod _ _ fun i _ ↦ hentry (σ i) i)

private lemma gramMat_dirMat_det (w : Fin (l + 1) → E l) :
    (gramMat (fun j ↦ liftDir (w j))).det = ((dirMat w).det) ^ 2 := by
  have hEq : gramMat (fun j ↦ liftDir (w j)) = (dirMat w).transpose * dirMat w := by
    ext a b
    simp only [gramMat, dirMat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      PiLp.inner_apply, real_inner_mul]
  rw [hEq, Matrix.det_mul, Matrix.det_transpose, sq]

private lemma gramMat_det_succ {r : ℕ} (v : Fin (r + 1) → E (l + 1))
    (z : E (l + 1)) (hz : z ∈ Submodule.span ℝ (Set.range (Fin.init v)))
    (hp : v (Fin.last r) - z ∈ (Submodule.span ℝ (Set.range (Fin.init v)))ᗮ) :
    (gramMat v).det = (gramMat (Fin.init v)).det * ‖v (Fin.last r) - z‖ ^ 2 := by
  have hlin : ∃ c : Fin r → ℝ, ∑ j : Fin r, c j • Fin.init v j = z := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, rfl⟩
      refine ⟨fun k ↦ if k = j then 1 else 0, ?_⟩
      simp
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
      refine ⟨cx + cy, ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hcx, hcy]
    · rintro a x _ ⟨cx, hcx⟩
      refine ⟨a • cx, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hcx]
  obtain ⟨c, hc⟩ := hlin
  set p := v (Fin.last r) - z
  let E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of (Fin.lastCases
      (Fin.lastCases (1 : ℝ) (fun j ↦ -c j))
      (fun i ↦ Fin.lastCases (0 : ℝ) (fun j ↦ if i = j then 1 else 0)))
  have hE_tri : E.BlockTriangular OrderDual.toDual := by
    intro a b hab
    have hab' : a < b := hab
    refine Fin.lastCases ?_ (fun i ↦ ?_) a hab'
    · intro hlt
      exact absurd hlt (not_lt.mpr (Fin.le_last b))
    · refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · intro _
        simp [E]
      · intro hlt
        have hne : i ≠ j := ne_of_lt (Fin.castSucc_lt_castSucc_iff.mp hlt)
        simp [E, hne]
  have hE_diag : ∀ a, E a a = 1 := by
    intro a
    refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [E]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_lowerTriangular E hE_tri]
    simp [hE_diag]
  let w : Fin (r + 1) → KPlane.E (l + 1) := Fin.lastCases p (Fin.init v)
  have hEw : ∀ a : Fin (r + 1), ∑ k : Fin (r + 1), E a k • v k = w a := by
    intro a
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · rw [Fin.sum_univ_castSucc]
      simp only [E, w, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, one_smul,
        neg_smul, Finset.sum_neg_distrib]
      have hc' : ∑ j : Fin r, c j • v j.castSucc = z := hc
      rw [hc', neg_add_eq_sub]
    · rw [Fin.sum_univ_castSucc]
      simp only [E, w, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, zero_smul,
        add_zero, ite_smul, one_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.init]
  set M := E * gramMat v * E.transpose
  have hM_entry : ∀ a b, M a b = inner ℝ (w a) (w b) := by
    intro a b
    have h1 : M a b = ∑ k : Fin (r + 1), ∑ k' : Fin (r + 1),
        E a k * inner ℝ (v k) (v k') * E b k' := by
      simp only [M, gramMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Finset.sum_mul]
      exact Finset.sum_comm
    rw [h1, ← hEw a, ← hEw b, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hM_det : M.det = (gramMat v).det := by
    simp [M, Matrix.det_mul, Matrix.det_transpose, hE_det]
  rw [← hM_det, Matrix.det_succ_row M (Fin.last r)]
  have hzero : ∀ j : Fin (r + 1), j ≠ Fin.last r → M (Fin.last r) j = 0 := by
    intro j hj
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    rw [hM_entry]
    simp only [w, Fin.lastCases_last, Fin.lastCases_castSucc]
    have hvi : Fin.init v i ∈ Submodule.span ℝ (Set.range (Fin.init v)) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [real_inner_comm]
    have hp' := hp
    rw [Submodule.mem_orthogonal] at hp'
    exact hp' _ hvi
  rw [Finset.sum_eq_single (Fin.last r)]
  · have hsign : (-1 : ℝ) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    have hsub : M.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
        gramMat (Fin.init v) := by
      ext i j
      simp [Matrix.submatrix_apply, Fin.succAbove_last, hM_entry, w, Fin.lastCases_castSucc,
        gramMat]
    rw [hsign, one_mul, hsub, hM_entry]
    simp only [w, Fin.lastCases_last, real_inner_self_eq_norm_sq, p, mul_comm]
  · intro j _ hj
    simp [hzero j hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma exists_orth_proj_span {r : ℕ} (v : Fin r → E (l + 1)) (x : E (l + 1)) :
    ∃ z ∈ Submodule.span ℝ (Set.range v),
      x - z ∈ (Submodule.span ℝ (Set.range v))ᗮ := by
  induction r generalizing x with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [sub_zero, Submodule.mem_orthogonal]
    intro u hu
    have hrange : Set.range v = ∅ := Set.range_eq_empty v
    rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hu
    rw [hu, inner_zero_left]
  | succ r ih =>
    set V₀ := Submodule.span ℝ (Set.range (Fin.init v))
    set V := Submodule.span ℝ (Set.range v)
    have hV₀_le : V₀ ≤ V :=
      Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩)
    obtain ⟨z₀, hz₀, hq_orth⟩ := ih (Fin.init v) (v (Fin.last r))
    set q := v (Fin.last r) - z₀
    have hq_mem : q ∈ V :=
      Submodule.sub_mem V (Submodule.subset_span ⟨Fin.last r, rfl⟩) (hV₀_le hz₀)
    obtain ⟨z₁, hz₁, hy_orth⟩ := ih (Fin.init v) x
    set y := x - z₁
    by_cases hq0 : q = 0
    · refine ⟨z₁, hV₀_le hz₁, ?_⟩
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hV_le : V ≤ V₀ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine Fin.lastCases ?_ (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) j
        have hvlast : v (Fin.last r) = z₀ := sub_eq_zero.mp hq0
        rw [hvlast]; exact hz₀
      have hy' := hy_orth
      rw [Submodule.mem_orthogonal] at hy'
      exact hy' u (hV_le hu)
    · set t : ℝ := inner ℝ y q / ‖q‖ ^ 2
      refine ⟨z₁ + t • q, Submodule.add_mem V (hV₀_le hz₁) (Submodule.smul_mem V t hq_mem), ?_⟩
      have hdiff : x - (z₁ + t • q) = y - t • q := by simp only [y]; abel
      rw [hdiff, Submodule.mem_orthogonal]
      intro u hu
      have hV₀_perp : ∀ a ∈ V₀, inner ℝ a (y - t • q) = 0 := fun a ha ↦ by
        have hy' := hy_orth; rw [Submodule.mem_orthogonal] at hy'
        have hq' := hq_orth; rw [Submodule.mem_orthogonal] at hq'
        rw [inner_sub_right, real_inner_smul_right, hy' a ha, hq' a ha, mul_zero, sub_zero]
      have hq_perp : inner ℝ q (y - t • q) = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm y q]
        have hqnorm : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq0)
        dsimp only [t]
        rw [div_mul_cancel₀ _ hqnorm, sub_self]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩
        refine Fin.lastCases ?_ (fun i ↦ hV₀_perp _ (Submodule.subset_span ⟨i, rfl⟩)) j
        have heq : v (Fin.last r) = z₀ + q := by simp only [q]; abel
        rw [heq, inner_add_left, hV₀_perp z₀ hz₀, hq_perp, zero_add]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [real_inner_smul_left, ha, mul_zero]

private lemma exists_unit_orth_of_lt {r' : ℕ} (hr' : r' < l) (prev : Fin (r' + 1) → E l) :
    ∃ u : E (l + 1),
      u ∈ (Submodule.span ℝ (Set.range fun j : Fin (r' + 1) ↦ liftDir (prev j)))ᗮ ∧
      ‖u‖ = 1 := by
  set V := Submodule.span ℝ (Set.range fun j : Fin (r' + 1) ↦ liftDir (prev j))
  let L : (Fin (r' + 1) → ℝ) →ₗ[ℝ] E (l + 1) :=
    { toFun := fun c ↦ ∑ j : Fin (r' + 1), c j • liftDir (prev j)
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hV_le : V ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨fun k ↦ if k = j then 1 else 0, ?_⟩
    simp [L]
  have hfr : Module.finrank ℝ V < Module.finrank ℝ (E (l + 1)) := by
    have h1 : Module.finrank ℝ V ≤ r' + 1 := by
      calc Module.finrank ℝ V
          ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hV_le
        _ ≤ Module.finrank ℝ (Fin (r' + 1) → ℝ) := LinearMap.finrank_range_le L
        _ = r' + 1 := Module.finrank_fin_fun ℝ
    have h2 : Module.finrank ℝ (E (l + 1)) = l + 1 :=
      (EuclideanSpace.equiv (Fin (l + 1)) ℝ).toLinearEquiv.finrank_eq.trans
        (Module.finrank_fin_fun ℝ)
    omega
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hfr
    exact lt_irrefl _ hfr
  have hex : ∃ x : E (l + 1), x ∉ V := by
    by_contra hall
    push_neg at hall
    apply hV_ne_top
    ext x; simp [hall x]
  obtain ⟨x, hx⟩ := hex
  obtain ⟨z, hz, hp⟩ := exists_orth_proj_span (fun j : Fin (r' + 1) ↦ liftDir (prev j)) x
  have hp_ne : x - z ≠ 0 := fun h0 ↦ hx (sub_eq_zero.mp h0 ▸ hz)
  refine ⟨‖x - z‖⁻¹ • (x - z), Submodule.smul_mem Vᗮ _ hp, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp_ne)]

private lemma measure_bad_hyperplane_le (hl : 2 ≤ l) (u : E (l + 1)) (hu : ‖u‖ = 1)
    (w₀ : E l) (hw₀ : w₀ ∈ wbox l) (hperp : inner ℝ u (liftDir w₀) = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume : Measure (E l)) {w ∈ wbox l | |inner ℝ u (liftDir w)| < δ} ≤
      ENNReal.ofReal ((2 : ℝ) ^ l * ((l : ℝ) + 1) * δ) := by
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have hinner_lift : ∀ w : E (l' + 1),
      inner ℝ u (liftDir w) = u 0 + ∑ i : Fin (l' + 1), u i.succ * w i := by
    intro w
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp only [liftDir_zero, liftDir_succ, real_inner_mul, one_mul, mul_one]
  have hnorm_sq : (u 0) ^ 2 + ∑ i : Fin (l' + 1), (u i.succ) ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = ∑ k : Fin (l' + 1 + 1), (u k) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hu, one_pow, Fin.sum_univ_succ] at h1
    exact h1.symm
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin (l' + 1) ↦ |u i.succ|) Finset.univ_nonempty
  set M : ℝ := |u i₀.succ|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hu0_le : |u 0| ≤ ((l' + 1 : ℕ) : ℝ) * M := by
    have heq : u 0 = -(∑ i : Fin (l' + 1), u i.succ * w₀ i) := by
      have h0 := hperp; rw [hinner_lift] at h0; linarith
    rw [heq, abs_neg]
    calc |∑ i : Fin (l' + 1), u i.succ * w₀ i|
        ≤ ∑ i : Fin (l' + 1), |u i.succ * w₀ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (l' + 1), M := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          calc |u i.succ| * |w₀ i| ≤ M * 1 :=
              mul_le_mul (hi₀_max i (Finset.mem_univ i)) (hw₀ i) (abs_nonneg _) hM_nonneg
            _ = M := mul_one M
      _ = ((l' + 1 : ℕ) : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_sq_le : ∑ i : Fin (l' + 1), (u i.succ) ^ 2 ≤ ((l' + 1 : ℕ) : ℝ) * M ^ 2 := by
    calc ∑ i : Fin (l' + 1), (u i.succ) ^ 2
        ≤ ∑ _ : Fin (l' + 1), M ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (u i.succ), hi₀_max i (Finset.mem_univ i)])
            (hi₀_max i (Finset.mem_univ i))
      _ = ((l' + 1 : ℕ) : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hu0_sq_le : (u 0) ^ 2 ≤ (((l' + 1 : ℕ) : ℝ) * M) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (u 0)]) hu0_le
  have hM_lb : 1 ≤ (((l' + 1 : ℕ) : ℝ) + 1) * M := by
    have hnn : (0 : ℝ) ≤ ((l' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq : 1 ≤ ((((l' + 1 : ℕ) : ℝ) + 1) * M) ^ 2 := by
      nlinarith [hnorm_sq, hu0_sq_le, hsum_sq_le, sq_nonneg M, mul_nonneg hnn (sq_nonneg M)]
    have hpos_rhs : 0 ≤ (((l' + 1 : ℕ) : ℝ) + 1) * M := by positivity
    nlinarith
  have hM_pos : 0 < M := by
    by_contra hle
    push_neg at hle
    have h0 : M = 0 := le_antisymm hle hM_nonneg
    rw [h0, mul_zero] at hM_lb
    linarith
  have hui₀_ne : u i₀.succ ≠ 0 := abs_pos.mp hM_pos
  have hMinv_le : M⁻¹ ≤ ((l' + 1 : ℕ) : ℝ) + 1 := by
    rw [inv_eq_one_div, div_le_iff₀ hM_pos]
    linarith
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l' + 1) ↦ ℝ) i₀
  have hmp_e : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (l' + 1) ↦ ℝ) i₀
  let T : Set (ℝ × (Fin l' → ℝ)) :=
    {p | (∀ j : Fin l', |p.2 j| ≤ 1) ∧
      |u 0 + u i₀.succ * p.1 + ∑ j : Fin l', u (i₀.succAbove j).succ * p.2 j| ≤ δ}
  have hT_meas : MeasurableSet T := by
    have heq : T = (⋂ j : Fin l', {p : ℝ × (Fin l' → ℝ) | |p.2 j| ≤ 1}) ∩
        {p : ℝ × (Fin l' → ℝ) |
          |u 0 + u i₀.succ * p.1 + ∑ j : Fin l', u (i₀.succAbove j).succ * p.2 j| ≤ δ} := by
      ext p; simp [T]
    rw [heq]
    refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ ?_) ?_
    · have hpj : Continuous fun p : ℝ × (Fin l' → ℝ) ↦ p.2 j :=
        (continuous_apply (A := fun _ : Fin l' ↦ ℝ) j).comp continuous_snd
      exact (isClosed_le hpj.abs continuous_const).measurableSet
    · have hsum : Continuous fun p : ℝ × (Fin l' → ℝ) ↦
          ∑ j : Fin l', u (i₀.succAbove j).succ * p.2 j :=
        cont_finset_sum _ _ fun j _ ↦
          continuous_const.mul ((continuous_apply (A := fun _ : Fin l' ↦ ℝ) j).comp continuous_snd)
      have hc : Continuous fun p : ℝ × (Fin l' → ℝ) ↦
          |u 0 + u i₀.succ * p.1 + ∑ j : Fin l', u (i₀.succAbove j).succ * p.2 j| :=
        ((continuous_const.add (continuous_const.mul continuous_fst)).add hsum).abs
      exact (isClosed_le hc continuous_const).measurableSet
  have hsub : {w : E (l' + 1) | w ∈ wbox (l' + 1) ∧ |inner ℝ u (liftDir w)| < δ} ⊆
      (WithLp.ofLp : E (l' + 1) → Fin (l' + 1) → ℝ) ⁻¹' (e ⁻¹' T) := by
    intro w hw
    have hlin : |u 0 + ∑ i : Fin (l' + 1), u i.succ * w i| ≤ δ := by
      rw [← hinner_lift w]; exact hw.2.le
    have hsplit : ∑ i : Fin (l' + 1), u i.succ * w i =
        u i₀.succ * w i₀ + ∑ j : Fin l', u (i₀.succAbove j).succ * w (i₀.succAbove j) :=
      Fin.sum_univ_succAbove (fun i : Fin (l' + 1) ↦ u i.succ * w i) i₀
    refine ⟨fun j ↦ hw.1 (i₀.succAbove j), ?_⟩
    change |u 0 + u i₀.succ * w i₀ + ∑ j : Fin l', u (i₀.succAbove j).succ * w (i₀.succAbove j)| ≤ δ
    have heq : u 0 + u i₀.succ * w i₀ + ∑ j : Fin l', u (i₀.succAbove j).succ * w (i₀.succAbove j) =
        u 0 + ∑ i : Fin (l' + 1), u i.succ * w i := by rw [hsplit]; ring
    rw [heq]; exact hlin
  let box_y : Set (Fin l' → ℝ) := Set.univ.pi fun _ : Fin l' ↦ Set.Icc (-1 : ℝ) 1
  have hbox_y_meas : MeasurableSet box_y := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hbox_y_vol : (volume : Measure (Fin l' → ℝ)) box_y = (2 : ℝ≥0∞) ^ l' := by
    change (Measure.pi fun _ : Fin l' ↦ (volume : Measure ℝ)) box_y = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc]
    have h2 : ENNReal.ofReal ((1 : ℝ) - -1) = 2 := by norm_num
    simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hvol_T : (volume : Measure (ℝ × (Fin l' → ℝ))) T ≤
      ENNReal.ofReal ((2 : ℝ) ^ (l' + 1) * (((l' + 1 : ℕ) : ℝ) + 1) * δ) := by
    change (volume.prod volume) T ≤ _
    rw [Measure.prod_apply_symm hT_meas]
    have hslice : ∀ y : Fin l' → ℝ,
        (volume : Measure ℝ) {t : ℝ | (t, y) ∈ T} ≤
          box_y.indicator (fun _ ↦ ENNReal.ofReal (2 * (((l' + 1 : ℕ) : ℝ) + 1) * δ)) y := by
      intro y
      by_cases hy : y ∈ box_y
      · rw [Set.indicator_of_mem hy]
        set a : ℝ := u 0 + ∑ j : Fin l', u (i₀.succAbove j).succ * y j
        have htsub : {t : ℝ | (t, y) ∈ T} ⊆
            Set.Icc (-a / u i₀.succ - δ / M) (-a / u i₀.succ + δ / M) := by
          intro t ht
          have h1 : |u i₀.succ * t + a| ≤ δ := by
            have heq : u i₀.succ * t + a =
                u 0 + u i₀.succ * t + ∑ j : Fin l', u (i₀.succAbove j).succ * y j := by
              dsimp only [a]; ring
            rw [heq]; exact ht.2
          have h2 : |t - (-a / u i₀.succ)| ≤ δ / M := by
            have heq : t - (-a / u i₀.succ) = (u i₀.succ * t + a) / u i₀.succ := by
              field_simp [hui₀_ne]; ring
            rw [heq, abs_div]
            exact div_le_div_of_nonneg_right h1 hM_pos.le
          have h3 := abs_le.mp h2
          exact ⟨by linarith, by linarith⟩
        calc (volume : Measure ℝ) {t : ℝ | (t, y) ∈ T}
            ≤ volume (Set.Icc (-a / u i₀.succ - δ / M) (-a / u i₀.succ + δ / M)) :=
              measure_mono htsub
          _ = ENNReal.ofReal (2 * δ * M⁻¹) := by
              rw [Real.volume_Icc]; congr 1; ring
          _ ≤ ENNReal.ofReal (2 * (((l' + 1 : ℕ) : ℝ) + 1) * δ) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hm : 2 * δ * M⁻¹ ≤ 2 * δ * (((l' + 1 : ℕ) : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hMinv_le (by positivity)
              linarith
      · simp only [Set.indicator, hy, ↓reduceIte]
        have hempty : {t : ℝ | (t, y) ∈ T} = ∅ := by
          ext t
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro ht
          exact hy (fun j _ ↦ abs_le.mp (ht.1 j))
        rw [hempty, measure_empty]
    calc ∫⁻ y : Fin l' → ℝ, (volume : Measure ℝ) {t : ℝ | (t, y) ∈ T}
        ≤ ∫⁻ y : Fin l' → ℝ,
            box_y.indicator (fun _ ↦ ENNReal.ofReal (2 * (((l' + 1 : ℕ) : ℝ) + 1) * δ)) y :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (2 * (((l' + 1 : ℕ) : ℝ) + 1) * δ) * volume box_y :=
          lintegral_indicator_const hbox_y_meas _
      _ = ENNReal.ofReal (2 * (((l' + 1 : ℕ) : ℝ) + 1) * δ) * ENNReal.ofReal ((2 : ℝ) ^ l') := by
          rw [hbox_y_vol, ENNReal.ofReal_pow (by norm_num)]; norm_num
      _ = ENNReal.ofReal ((2 : ℝ) ^ (l' + 1) * (((l' + 1 : ℕ) : ℝ) + 1) * δ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [pow_succ]; ring
  have hmp_lp : MeasurePreserving (WithLp.ofLp : E (l' + 1) → Fin (l' + 1) → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (l' + 1))
  calc (volume : Measure (E (l' + 1))) {w ∈ wbox (l' + 1) | |inner ℝ u (liftDir w)| < δ}
      ≤ (volume : Measure (E (l' + 1)))
          ((WithLp.ofLp : E (l' + 1) → Fin (l' + 1) → ℝ) ⁻¹' (e ⁻¹' T)) := measure_mono hsub
    _ = (volume : Measure (Fin (l' + 1) → ℝ)) (e ⁻¹' T) :=
          hmp_lp.measure_preimage (hT_meas.preimage e.measurable).nullMeasurableSet
    _ = (volume : Measure (ℝ × (Fin l' → ℝ))) T :=
          hmp_e.measure_preimage hT_meas.nullMeasurableSet
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (l' + 1) * (((l' + 1 : ℕ) : ℝ) + 1) * δ) := hvol_T

private lemma volume_good_tuples_ge (hl : 2 ≤ l) {P : Set (E l)} (hPm : MeasurableSet P)
    (hPsub : P ⊆ wbox l) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hPvol : ENNReal.ofReal θ ≤ volume P)
    (hδθ : (2 : ℝ) ^ l * ((l : ℝ) + 1) * δ ≤ θ / 2) :
    ENNReal.ofReal ((θ / 2) ^ (l + 1)) ≤
      (volume : Measure (Fin (l + 1) → E l))
        {ws : Fin (l + 1) → E l | (∀ j, ws j ∈ P) ∧ δ ^ l ≤ |(dirMat ws).det|} := by
  let G : (r' : ℕ) → Set (Fin (r' + 1) → E l) := fun r' ↦
    {ws | (∀ j, ws j ∈ P) ∧ δ ^ (2 * r') ≤ (gramMat (fun j ↦ liftDir (ws j))).det}
  have hG_meas : ∀ r' : ℕ, MeasurableSet (G r') := by
    intro r'
    have heq : G r' = (⋂ j : Fin (r' + 1), (fun ws : Fin (r' + 1) → E l ↦ ws j) ⁻¹' P) ∩
        {ws : Fin (r' + 1) → E l | δ ^ (2 * r') ≤ (gramMat (fun j ↦ liftDir (ws j))).det} := by
      ext ws; simp [G]
    rw [heq]
    refine MeasurableSet.inter
      (MeasurableSet.iInter fun j ↦
        hPm.preimage (continuous_apply (A := fun _ : Fin (r' + 1) ↦ E l) j).measurable)
      (isClosed_le continuous_const (continuous_gramMat_liftDir_det (r' + 1))).measurableSet
  have hInd : ∀ r' : ℕ, r' ≤ l →
      ENNReal.ofReal ((θ / 2) ^ (r' + 1)) ≤ (volume : Measure (Fin (r' + 1) → E l)) (G r') := by
    intro r'
    induction r' with
    | zero =>
      intro _
      have hsub : Set.univ.pi (fun _ : Fin 1 ↦ P) ⊆ G 0 := by
        intro ws hws
        refine ⟨fun j ↦ hws j trivial, ?_⟩
        rw [mul_zero, pow_zero, Matrix.det_fin_one]
        change (1 : ℝ) ≤ inner ℝ (liftDir (ws 0)) (liftDir (ws 0))
        rw [real_inner_self_eq_norm_sq]
        have h1 : (1 : ℝ) ≤ ‖liftDir (ws 0)‖ := by
          have h0 : |liftDir (ws 0) 0| ≤ ‖liftDir (ws 0)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (liftDir (ws 0)) (0 : Fin (l + 1))
          simpa [liftDir_zero] using h0
        nlinarith
      calc ENNReal.ofReal ((θ / 2) ^ 1)
          = ENNReal.ofReal (θ / 2) := by rw [pow_one]
        _ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ volume P := hPvol
        _ = ∏ _ : Fin 1, volume P := by simp
        _ = (volume : Measure (Fin 1 → E l)) (Set.univ.pi fun _ : Fin 1 ↦ P) :=
            (Measure.pi_pi _ _).symm
        _ ≤ (volume : Measure (Fin 1 → E l)) (G 0) := measure_mono hsub
    | succ r' ih =>
      intro hr'
      have hr'_lt : r' < l := by omega
      have hih := ih (by omega)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r' + 2) ↦ E l) (Fin.last (r' + 1))
      have hmp_e : MeasurePreserving e volume volume :=
        MeasureTheory.volume_preserving_piFinSuccAbove
          (fun _ : Fin (r' + 2) ↦ E l) (Fin.last (r' + 1))
      let T : Set (E l × (Fin (r' + 1) → E l)) := e.symm ⁻¹' G (r' + 1)
      have hT_meas : MeasurableSet T := (hG_meas (r' + 1)).preimage e.symm.measurable
      have hpre_e : e ⁻¹' T = G (r' + 1) := by
        ext ws
        simp only [T, Set.mem_preimage, e.symm_apply_apply]
      have hvol_eq : (volume : Measure (Fin (r' + 2) → E l)) (G (r' + 1)) =
          ∫⁻ prev : Fin (r' + 1) → E l, (volume : Measure (E l)) {w : E l | (w, prev) ∈ T} := by
        rw [← hpre_e, hmp_e.measure_preimage hT_meas.nullMeasurableSet]
        change (volume.prod volume) T = _
        exact Measure.prod_apply_symm hT_meas
      have hslice_lb : ∀ prev : Fin (r' + 1) → E l,
          (G r').indicator (fun _ ↦ ENNReal.ofReal (θ / 2)) prev ≤
            (volume : Measure (E l)) {w : E l | (w, prev) ∈ T} := by
        intro prev
        by_cases hprev : prev ∈ G r'
        · rw [Set.indicator_of_mem hprev]
          obtain ⟨u, hu_orth, hu_norm⟩ := exists_unit_orth_of_lt hr'_lt prev
          have hperp : inner ℝ u (liftDir (prev 0)) = 0 := by
            rw [real_inner_comm]
            have hu' := hu_orth; rw [Submodule.mem_orthogonal] at hu'
            exact hu' _ (Submodule.subset_span ⟨0, rfl⟩)
          let Good_w : Set (E l) := {w ∈ P | δ ≤ |inner ℝ u (liftDir w)|}
          have hGood_sub : Good_w ⊆ {w : E l | (w, prev) ∈ T} := by
            intro w hw
            change e.symm (w, prev) ∈ G (r' + 1)
            set ws := e.symm (w, prev)
            have hre : e ws = (w, prev) := e.apply_symm_apply (w, prev)
            have hlast : ws (Fin.last (r' + 1)) = w := congrArg Prod.fst hre
            have hinit : Fin.init ws = prev := by
              funext j
              have hj := congrFun (congrArg Prod.snd hre) j
              change ws ((Fin.last (r' + 1)).succAbove j) = prev j at hj
              rwa [Fin.succAbove_last] at hj
            refine ⟨fun j ↦ ?_, ?_⟩
            · refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · rw [hlast]; exact hw.1
              · change Fin.init ws i ∈ P; rw [hinit]; exact hprev.1 i
            · let v : Fin (r' + 2) → E (l + 1) := fun j ↦ liftDir (ws j)
              have hv_init : Fin.init v = fun j : Fin (r' + 1) ↦ liftDir (prev j) := by
                funext j; change liftDir (Fin.init ws j) = liftDir (prev j); rw [hinit]
              have hv_last : v (Fin.last (r' + 1)) = liftDir w := by
                change liftDir (ws (Fin.last (r' + 1))) = liftDir w; rw [hlast]
              obtain ⟨z, hz, hp⟩ := exists_orth_proj_span (Fin.init v) (v (Fin.last (r' + 1)))
              have hdet_eq := gramMat_det_succ v z hz hp
              have huz : inner ℝ u z = 0 := by
                rw [real_inner_comm]
                rw [hv_init] at hz
                have hu' := hu_orth; rw [Submodule.mem_orthogonal] at hu'
                exact hu' _ hz
              have hinner_eq : inner ℝ u (v (Fin.last (r' + 1)) - z) = inner ℝ u (liftDir w) := by
                rw [hv_last, inner_sub_right, huz, sub_zero]
              have hnorm_ge : δ ≤ ‖v (Fin.last (r' + 1)) - z‖ := by
                calc δ ≤ |inner ℝ u (liftDir w)| := hw.2
                  _ = |inner ℝ u (v (Fin.last (r' + 1)) - z)| := by rw [hinner_eq]
                  _ ≤ ‖u‖ * ‖v (Fin.last (r' + 1)) - z‖ := abs_real_inner_le_norm _ _
                  _ = ‖v (Fin.last (r' + 1)) - z‖ := by rw [hu_norm, one_mul]
              have hsq_ge : δ ^ 2 ≤ ‖v (Fin.last (r' + 1)) - z‖ ^ 2 :=
                sq_le_sq' (by linarith [norm_nonneg (v (Fin.last (r' + 1)) - z)]) hnorm_ge
              have hprev_det : δ ^ (2 * r') ≤ (gramMat (Fin.init v)).det := by
                rw [hv_init]; exact hprev.2
              calc δ ^ (2 * (r' + 1))
                  = δ ^ (2 * r') * δ ^ 2 := by rw [mul_add, mul_one, pow_add]
                _ ≤ (gramMat (Fin.init v)).det * ‖v (Fin.last (r' + 1)) - z‖ ^ 2 :=
                    mul_le_mul hprev_det hsq_ge (sq_nonneg δ)
                      (le_trans (pow_nonneg hδ.le _) hprev_det)
                _ = (gramMat v).det := hdet_eq.symm
          have hPcov : P ⊆ Good_w ∪ {w ∈ wbox l | |inner ℝ u (liftDir w)| < δ} := by
            intro w hwP
            by_cases hge : δ ≤ |inner ℝ u (liftDir w)|
            · exact Or.inl ⟨hwP, hge⟩
            · exact Or.inr ⟨hPsub hwP, not_le.mp hge⟩
          have hbad_le :
              (volume : Measure (E l)) {w ∈ wbox l | |inner ℝ u (liftDir w)| < δ} ≤
                ENNReal.ofReal (θ / 2) :=
            le_trans
              (measure_bad_hyperplane_le hl u hu_norm (prev 0) (hPsub (hprev.1 0)) hperp hδ.le)
              (ENNReal.ofReal_le_ofReal hδθ)
          have hsum_ge : ENNReal.ofReal (θ / 2) + ENNReal.ofReal (θ / 2) ≤
              volume Good_w + ENNReal.ofReal (θ / 2) := by
            have hθ_split : ENNReal.ofReal (θ / 2) + ENNReal.ofReal (θ / 2) = ENNReal.ofReal θ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
            rw [hθ_split]
            calc ENNReal.ofReal θ ≤ volume P := hPvol
              _ ≤ volume (Good_w ∪ {w ∈ wbox l | |inner ℝ u (liftDir w)| < δ}) :=
                  measure_mono hPcov
              _ ≤ volume Good_w + volume {w ∈ wbox l | |inner ℝ u (liftDir w)| < δ} :=
                  measure_union_le _ _
              _ ≤ volume Good_w + ENNReal.ofReal (θ / 2) := add_le_add le_rfl hbad_le
          have hGood_ge : ENNReal.ofReal (θ / 2) ≤ volume Good_w :=
            (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_ge
          exact le_trans hGood_ge (measure_mono hGood_sub)
        · simp only [Set.indicator, hprev, ↓reduceIte]
          exact zero_le
      rw [hvol_eq]
      calc ENNReal.ofReal ((θ / 2) ^ (r' + 2))
          = ENNReal.ofReal (θ / 2) * ENNReal.ofReal ((θ / 2) ^ (r' + 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← pow_succ']
        _ ≤ ENNReal.ofReal (θ / 2) * (volume : Measure (Fin (r' + 1) → E l)) (G r') :=
            mul_le_mul_of_nonneg_left hih zero_le
        _ = ∫⁻ prev : Fin (r' + 1) → E l,
              (G r').indicator (fun _ ↦ ENNReal.ofReal (θ / 2)) prev :=
            (lintegral_indicator_const (hG_meas r') _).symm
        _ ≤ ∫⁻ prev : Fin (r' + 1) → E l,
              (volume : Measure (E l)) {w : E l | (w, prev) ∈ T} :=
            lintegral_mono hslice_lb
  have hfinal_sub : G l ⊆ {ws : Fin (l + 1) → E l | (∀ j, ws j ∈ P) ∧ δ ^ l ≤ |(dirMat ws).det|} := by
    intro ws hws
    refine ⟨hws.1, ?_⟩
    have hsq : (δ ^ l) ^ 2 ≤ |(dirMat ws).det| ^ 2 := by
      rw [sq_abs, ← gramMat_dirMat_det ws, ← pow_mul, mul_comm l 2]
      exact hws.2
    have h1 : 0 ≤ δ ^ l := pow_nonneg hδ.le l
    have h2 : 0 ≤ |(dirMat ws).det| := abs_nonneg _
    nlinarith
  exact le_trans (hInd l le_rfl) (measure_mono hfinal_sub)

/-! ### Step 4 geometric volume bounds -/

private lemma volume_adm_w_le {x y : Z (l + 1) m} {R₁ η h : ℝ}
    (hR₁ : 0 < R₁) (hh : 0 < h) (ht : h ^ (1 + η) ≤ |(y - x).1 0|) :
    (volume : Measure (E l))
      {w : E l | ∀ i : Fin l, |(y - x).1 i.succ - (y - x).1 0 * w i| ≤ R₁ * h ^ 2} ≤
      ENNReal.ofReal ((2 * R₁ * h ^ (1 - η)) ^ l) := by
  set t : ℝ := (y - x).1 0
  have ht_pos : 0 < |t| := lt_of_lt_of_le (Real.rpow_pos_of_pos hh _) ht
  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
  set rad : ℝ := R₁ * h ^ (1 - η)
  have hrad : 0 ≤ rad := mul_nonneg hR₁.le (Real.rpow_nonneg hh.le _)
  let a : Fin l → ℝ := fun i ↦ (y - x).1 i.succ / t - rad
  let b : Fin l → ℝ := fun i ↦ (y - x).1 i.succ / t + rad
  have hsub : {w : E l | ∀ i : Fin l, |(y - x).1 i.succ - t * w i| ≤ R₁ * h ^ 2} ⊆
      {w : E l | ∀ i : Fin l, w i ∈ Set.Icc (a i) (b i)} := by
    intro w hw i
    have hi := hw i
    have hdiv : |w i - (y - x).1 i.succ / t| ≤ rad := by
      have heq : w i - (y - x).1 i.succ / t = -(((y - x).1 i.succ - t * w i) / t) := by
        field_simp [ht_ne]; ring
      rw [heq, abs_neg, abs_div]
      calc |(y - x).1 i.succ - t * w i| / |t|
          ≤ (R₁ * h ^ 2) / |t| := div_le_div_of_nonneg_right hi ht_pos.le
        _ ≤ (R₁ * h ^ 2) / h ^ (1 + η) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hh _) ht
        _ = R₁ * (h ^ (2 : ℝ) / h ^ (1 + η)) := by rw [Real.rpow_two]; ring
        _ = R₁ * h ^ (2 - (1 + η)) := by rw [← Real.rpow_sub hh]
        _ = rad := by dsimp only [rad]; congr 2; ring
    have habs := abs_le.mp hdiv
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  calc (volume : Measure (E l))
        {w : E l | ∀ i : Fin l, |(y - x).1 i.succ - t * w i| ≤ R₁ * h ^ 2}
      ≤ (volume : Measure (E l)) {w : E l | ∀ i : Fin l, w i ∈ Set.Icc (a i) (b i)} :=
        measure_mono hsub
    _ = ∏ i : Fin l, ENNReal.ofReal (b i - a i) :=
        volume_coord_box l a b (fun i ↦ by dsimp only [a, b]; linarith)
    _ = ENNReal.ofReal ((2 * R₁ * h ^ (1 - η)) ^ l) := by
        have hba : ∀ i : Fin l, b i - a i = 2 * R₁ * h ^ (1 - η) := by
          intro i; simp [a, b, rad]; ring
        simp only [hba, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by positivity)]

private lemma volume_mat_slope_le (ws : Fin (l + 1) → E l) (hdet : (dirMat ws).det ≠ 0)
    (c : Fin (l + 1) → E m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (volume : Measure (Mat (l + 1) m))
      {B : Mat (l + 1) m | ∀ j : Fin (l + 1), ‖slope B (ws j) - c j‖ ≤ ρ} ≤
      ENNReal.ofReal (|(dirMat ws).det|⁻¹ ^ m * (2 * ρ) ^ (m * (l + 1))) := by
  let M : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := (dirMat ws).transpose
  let L : (Fin (l + 1) → ℝ) →ₗ[ℝ] (Fin (l + 1) → ℝ) := Matrix.toLin' M
  have hLdet_eq : LinearMap.det L = (dirMat ws).det := by
    calc LinearMap.det L = M.det := by simp [L]
      _ = (dirMat ws).det := Matrix.det_transpose _
  have hLdet : LinearMap.det L ≠ 0 := hLdet_eq.symm ▸ hdet
  have hrow_vol : ∀ i : Fin m,
      (volume : Measure (Fin (l + 1) → ℝ))
        (L ⁻¹' (Set.univ.pi fun j : Fin (l + 1) ↦ Set.Icc (c j i - ρ) (c j i + ρ))) =
        ENNReal.ofReal (|(dirMat ws).det|⁻¹ * (2 * ρ) ^ (l + 1)) := by
    intro i
    let box_i : Set (Fin (l + 1) → ℝ) :=
      Set.univ.pi fun j : Fin (l + 1) ↦ Set.Icc (c j i - ρ) (c j i + ρ)
    have hbox_vol : (volume : Measure (Fin (l + 1) → ℝ)) box_i =
        ENNReal.ofReal ((2 * ρ) ^ (l + 1)) := by
      change (Measure.pi fun _ : Fin (l + 1) ↦ (volume : Measure ℝ)) box_i = _
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc]
      have hdiff : ∀ j : Fin (l + 1), c j i + ρ - (c j i - ρ) = 2 * ρ := fun _ ↦ by ring
      simp only [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity)]
    rw [Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin (l + 1) → ℝ))) hLdet box_i,
      hLdet_eq, hbox_vol, abs_inv, ← ENNReal.ofReal_mul (by positivity)]
  have hsub : {B : Mat (l + 1) m | ∀ j : Fin (l + 1), ‖slope B (ws j) - c j‖ ≤ ρ} ⊆
      Set.univ.pi fun i : Fin m ↦
        L ⁻¹' (Set.univ.pi fun j : Fin (l + 1) ↦ Set.Icc (c j i - ρ) (c j i + ρ)) := by
    intro B hB i _ j _
    have hcoord : |(slope B (ws j) - c j) i| ≤ ρ := by
      have h1 : |(slope B (ws j) - c j) i| ≤ ‖slope B (ws j) - c j‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (slope B (ws j) - c j) i
      exact le_trans h1 (hB j)
    have hLval : L (B i) j = (slope B (ws j)) i := by
      change (M.mulVec (B i)) j = B i 0 + ∑ s : Fin l, B i s.succ * ws j s
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      simp only [M, Matrix.transpose_apply, dirMat, Matrix.of_apply, liftDir_zero, liftDir_succ,
        one_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    have habs : |L (B i) j - c j i| ≤ ρ := by
      rw [hLval]; exact hcoord
    have hle := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩
  calc (volume : Measure (Mat (l + 1) m))
        {B : Mat (l + 1) m | ∀ j : Fin (l + 1), ‖slope B (ws j) - c j‖ ≤ ρ}
      ≤ (volume : Measure (Fin m → Fin (l + 1) → ℝ))
          (Set.univ.pi fun i : Fin m ↦
            L ⁻¹' (Set.univ.pi fun j : Fin (l + 1) ↦ Set.Icc (c j i - ρ) (c j i + ρ))) :=
        measure_mono hsub
    _ = ∏ i : Fin m, (volume : Measure (Fin (l + 1) → ℝ))
          (L ⁻¹' (Set.univ.pi fun j : Fin (l + 1) ↦ Set.Icc (c j i - ρ) (c j i + ρ))) := by
        change (Measure.pi fun _ : Fin m ↦ (volume : Measure (Fin (l + 1) → ℝ))) _ = _
        rw [Measure.pi_pi]
    _ = ∏ _ : Fin m, ENNReal.ofReal (|(dirMat ws).det|⁻¹ * (2 * ρ) ^ (l + 1)) :=
        Finset.prod_congr rfl fun i _ ↦ hrow_vol i
    _ = ENNReal.ofReal (|(dirMat ws).det|⁻¹ ^ m * (2 * ρ) ^ (m * (l + 1))) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← pow_mul, mul_comm (l + 1) m]

/-! ### Main theorem -/

/-- For `k ≥ 3` and small losses the counting data cannot exist at small scales. -/
theorem counting (hl : 2 ≤ l) (hm : 1 ≤ m) : ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 1 ≤ R → ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ (h : ℝ) (X : Finset (Z (l + 1) m)) (f : Z (l + 1) m → Mat (l + 1) m → ℝ)
      (S : Z (l + 1) m → E l → Finset (E m)) (G : Z (l + 1) m → Set (Mat (l + 1) m × E l)),
      h < h₀ → ¬ OneScale l m R ε h X f S G := by
  classical
  obtain ⟨c, hc1, hfresh⟩ := count_fresh hl hm
  set c₁ : ℝ := 2 + ((m : ℝ) + 1) * c
  set c₂ : ℝ := c + c₁ + 2
  set c₃ : ℝ := c₂ + 1
  set c₄ : ℝ := (l : ℝ) * c₃
  set c₅ : ℝ := ((l : ℝ) + 1) * c₂ + c + 2
  set c₇ : ℝ := (l : ℝ) * c + 1 + c * ((m : ℝ) + ((l : ℝ) + 1) / 2) +
    ((l : ℝ) + 1 + (m : ℝ) * c₄) + 1
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hc₃_pos : 0 < c₃ := by dsimp only [c₃]; positivity
  have hc₄_pos : 0 < c₄ := by dsimp only [c₄]; positivity
  have hc₅_pos : 0 < c₅ := by dsimp only [c₅]; positivity
  have hc₇_pos : 0 < c₇ := by dsimp only [c₇]; positivity
  set ε : ℝ := min (1 / (100 * c)) (1 / (4 * (c₅ + c₇)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hcε : c * ε ≤ 1 / 100 := by
    have hle : ε ≤ 1 / (100 * c) := min_le_left _ _
    have : c * ε ≤ c * (1 / (100 * c)) := mul_le_mul_of_nonneg_left hle hc_pos.le
    calc c * ε ≤ c * (1 / (100 * c)) := this
      _ = 1 / 100 := by field_simp [hc_pos.ne']
  have hsum_eps : (c₅ + c₇) * ε ≤ 1 / 4 := by
    have hle : ε ≤ 1 / (4 * (c₅ + c₇)) := min_le_right _ _
    have hpos : 0 < c₅ + c₇ := by positivity
    calc (c₅ + c₇) * ε ≤ (c₅ + c₇) * (1 / (4 * (c₅ + c₇))) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = 1 / 4 := by field_simp [hpos.ne']
  refine ⟨ε, hε_pos, fun R hR ↦ ?_⟩
  obtain ⟨R', h₀_fresh, hR'1, hh₀_fresh, hcount⟩ := hfresh ε hε_pos hcε R hR
  set C_V : ℝ := (2 : ℝ) ^ l * (2 : ℝ) ^ (m * (l + 1)) * admConst l m R R'
  set C_X : ℝ := (2 * (R + 1)) ^ (l + 1 + m) * (R * ((l : ℝ) + 2)) ^ (l + 1) *
    (R * ((m : ℝ) + 1)) ^ m
  set C_4 : ℝ := C_X * (2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
    (2 * (R' + 1)) ^ (m * (l + 1))
  obtain ⟨h₀_1, hh₀_1, h1_bound⟩ := exists_h0_pow_le C_V ε hε_pos
  obtain ⟨h₀_2a, hh₀_2a, h2a_bound⟩ := exists_h0_pow_le 2 (2 * ε) (by positivity)
  obtain ⟨h₀_2b, hh₀_2b, h2b_bound⟩ := exists_h0_pow_le ((2 : ℝ) ^ (l + 1)) ε hε_pos
  obtain ⟨h₀_3a, hh₀_3a, h3a_bound⟩ :=
    exists_h0_pow_le ((2 : ℝ) ^ (l + 1) * ((l : ℝ) + 1)) ε hε_pos
  obtain ⟨h₀_4, hh₀_4, h4_bound⟩ := exists_h0_pow_le C_4 ε hε_pos
  set h₀ : ℝ := min h₀_fresh (min h₀_1 (min h₀_2a (min h₀_2b (min h₀_3a h₀_4))))
  have hh₀ : 0 < h₀ :=
    lt_min hh₀_fresh (lt_min hh₀_1 (lt_min hh₀_2a (lt_min hh₀_2b (lt_min hh₀_3a hh₀_4))))
  refine ⟨h₀, hh₀, fun h X f S G hh_lt hOS ↦ ?_⟩
  have hh_fresh : h < h₀_fresh := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_1 : h < h₀_1 := lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hh_2a : h < h₀_2a :=
    lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hh_2b : h < h₀_2b :=
    lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hh_3a : h < h₀_3a :=
    lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hh_4 : h < h₀_4 :=
    lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))))
  have hh_pos : 0 < h := hOS.h_pos
  have hadmC_pos : 0 < admConst l m R R' := admConst_pos l m hR hR'1
  set η : ℝ := c * ε
  have hη_pos : 0 < η := mul_pos hc_pos hε_pos
  have hη_half : η ≤ 1 / 2 := by dsimp only [η]; linarith
  -- Lower bound from count_fresh
  have hfresh_lb : ENNReal.ofReal (h ^ (-(m : ℝ) + c * ε)) ≤ freshSum l m R' η h X f S :=
    hcount h X f S G hh_fresh hOS
  -- Measurable thickenings Q and AdmM
  obtain ⟨Q, hQ_meas, hQ_sup, hQ_sub⟩ := exists_Q_meas hR'1 hOS
  obtain ⟨AdmM, hAdm_meas, hAdm_sup, hAdm_sub⟩ := exists_AdmM_meas (η := η) hR'1 hOS
  -- Define p y B
  let p : Z (l + 1) m → Mat (l + 1) m → ℝ≥0∞ := fun y B ↦
    ∫⁻ w' in wbox l, (Q y).indicator 1 (B, w')
  have hp_meas : ∀ y ∈ X, Measurable (p y) := fun y hy ↦
    (measurable_const.indicator (hQ_meas y hy)).lintegral_prod_right'
  have hp_le : ∀ y B, p y B ≤ (2 : ℝ≥0∞) ^ l := fun y B ↦ by
    calc p y B ≤ ∫⁻ _ in wbox l, (1 : ℝ≥0∞) :=
          lintegral_mono fun w' ↦ by by_cases hmem : (B, w') ∈ Q y <;> simp [Set.indicator, hmem]
      _ = volume (wbox l) := by simp
      _ = (2 : ℝ≥0∞) ^ l := volume_wbox l
  -- Step 1: V upper bound
  let V : ℝ≥0∞ := ∑ x ∈ X, ∑ y ∈ X,
    ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
      (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B)) w
  have hV_le : V ≤ ENNReal.ofReal (h ^ (-(m : ℝ) - c₁ * ε)) := by
    have hV_term : ∀ x ∈ X,
        ∑ y ∈ X, ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
            (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B)) w ≤
          (2 : ℝ≥0∞) ^ l * ENNReal.ofReal (admConst l m R R' *
              h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η)) *
            ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B) := by
      intro x hx
      have hfactor : ∀ y ∈ X,
          ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
              (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B)) w =
            (∫⁻ w in wbox l, (AdmM x y).indicator 1 w) *
              ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B) := by
        intro y hy
        have hinner : ∀ w : E l,
            ∫⁻ B : Mat (l + 1) m, (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B)) w =
              (AdmM x y).indicator 1 w * ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B) := by
          intro w
          by_cases hw : w ∈ AdmM x y
          · simp [Set.indicator_of_mem hw]
          · simp [Set.indicator, hw]
        simp_rw [hinner]
        exact lintegral_mul_const _ (measurable_indicator_one (hAdm_meas x hx y hy))
      have hsum_eq :
          ∑ y ∈ X, ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
              (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B)) w =
            (∫⁻ w in wbox l, ∑ y ∈ X, (AdmM x y).indicator 1 w) *
              ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B) := by
        calc ∑ y ∈ X, ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
                (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B)) w
            = ∑ y ∈ X, (∫⁻ w in wbox l, (AdmM x y).indicator 1 w) *
                ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B) :=
              Finset.sum_congr rfl fun y hy ↦ hfactor y hy
          _ = (∑ y ∈ X, ∫⁻ w in wbox l, (AdmM x y).indicator 1 w) *
                ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B) := (Finset.sum_mul _ _ _).symm
          _ = (∫⁻ w in wbox l, ∑ y ∈ X, (AdmM x y).indicator 1 w) *
                ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B) := by
              rw [my_lintegral_finset_sum _ fun y hy ↦
                measurable_indicator_one (hAdm_meas x hx y hy)]
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      have hpw : ∀ w ∈ wbox l, ∑ y ∈ X, (AdmM x y).indicator (1 : E l → ℝ≥0∞) w ≤
          ENNReal.ofReal (admConst l m R R' * h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η)) := by
        intro w hw
        have h1 : ∑ y ∈ X, (AdmM x y).indicator (1 : E l → ℝ≥0∞) w ≤
            ∑ y ∈ X, if Adm l m (R' + 1) η h S x y w then (1 : ℝ≥0∞) else 0 := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          by_cases hmem : w ∈ AdmM x y
          · have hadm := hAdm_sub x hx y hy w hmem
            simp [Set.indicator_of_mem hmem, hadm]
          · simp [Set.indicator, hmem]
        have h2 : (∑ y ∈ X, if Adm l m (R' + 1) η h S x y w then (1 : ℝ≥0∞) else 0) =
            ((X.filter fun y ↦ Adm l m (R' + 1) η h S x y w).card : ℝ≥0∞) := by
          simp [Finset.sum_boole]
        rw [h2] at h1
        refine le_trans h1 ?_
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (card_adm_le hR hR'1 hη_pos hη_half hOS hx hw)
      calc ∫⁻ w in wbox l, ∑ y ∈ X, (AdmM x y).indicator 1 w
          ≤ ∫⁻ _ in wbox l, ENNReal.ofReal (admConst l m R R' *
              h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η)) :=
            setLIntegral_mono' (measurableSet_wbox l) hpw
        _ = volume (wbox l) * ENNReal.ofReal (admConst l m R R' *
              h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η)) := by
            rw [setLIntegral_const, mul_comm]
        _ = (2 : ℝ≥0∞) ^ l * ENNReal.ofReal (admConst l m R R' *
              h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η)) := by rw [volume_wbox]
    calc V ≤ ∑ x ∈ X, (2 : ℝ≥0∞) ^ l * ENNReal.ofReal (admConst l m R R' *
              h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η)) *
            ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B) :=
          Finset.sum_le_sum hV_term
      _ = (2 : ℝ≥0∞) ^ l * ENNReal.ofReal (admConst l m R R' *
              h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η)) *
            ∑ x ∈ X, ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ≥0∞) ^ l * ENNReal.ofReal (admConst l m R R' *
              h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η)) * (2 : ℝ≥0∞) ^ (m * (l + 1)) :=
          mul_le_mul_of_nonneg_left (sum_lintegral_f_le hOS) zero_le
      _ = ENNReal.ofReal (C_V * h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η)) := by
          have h2a : (2 : ℝ≥0∞) ^ l = ENNReal.ofReal ((2 : ℝ) ^ l) := by
            rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
          have h2b : (2 : ℝ≥0∞) ^ (m * (l + 1)) = ENNReal.ofReal ((2 : ℝ) ^ (m * (l + 1))) := by
            rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
          rw [h2a, h2b, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
              (mul_nonneg hadmC_pos.le (Real.rpow_nonneg hh_pos.le _)))]
          congr 1; simp only [C_V]; ring
      _ ≤ ENNReal.ofReal (h ^ (-(m : ℝ) - c₁ * ε)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hCV : C_V * h ^ ε ≤ 1 := h1_bound h hOS.h_pos hh_1
          have hexp : h ^ (-(m : ℝ) - ε - ((m : ℝ) + 1) * η) =
              h ^ ε * h ^ (-(m : ℝ) - c₁ * ε) := by
            rw [← Real.rpow_add hOS.h_pos]
            congr 1; simp only [c₁, η]; ring
          rw [hexp, ← mul_assoc]
          calc (C_V * h ^ ε) * h ^ (-(m : ℝ) - c₁ * ε)
              ≤ 1 * h ^ (-(m : ℝ) - c₁ * ε) :=
                mul_le_mul_of_nonneg_right hCV (Real.rpow_nonneg hOS.h_pos.le _)
            _ = h ^ (-(m : ℝ) - c₁ * ε) := one_mul _
  -- Step 2: Threshold p y B at θ = h ^ (c₂ * ε)
  set θ_real : ℝ := h ^ (c₂ * ε)
  have hθ_pos : 0 < θ_real := Real.rpow_pos_of_pos hOS.h_pos _
  set θ : ℝ≥0∞ := ENNReal.ofReal θ_real
  let I_total : ℝ≥0∞ := ∑ x ∈ X, ∑ y ∈ X,
    ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
      (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B) * p y B) w
  have hfresh_le_Itotal : freshSum l m R' η h X f S ≤ I_total := by
    refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
    refine lintegral_mono fun w ↦ lintegral_mono fun B ↦ ?_
    by_cases hw : w ∈ AdmM x y
    · rw [Set.indicator_of_mem hw]
      calc ∫⁻ w' in wbox l,
            {q : E l × Mat (l + 1) m × E l | Adm l m R' η h S x y q.1 ∧
              ∃ c ∈ S y q.2.2, ‖slope q.2.1 q.2.2 - c‖ ≤ R' * h}.indicator
              (fun q ↦ ENNReal.ofReal (f x q.2.1)) (w, B, w')
          ≤ ∫⁻ w' in wbox l, ENNReal.ofReal (f x B) * (Q y).indicator 1 (B, w') := by
            refine lintegral_mono fun w' ↦ ?_
            by_cases hcond : Adm l m R' η h S x y w ∧
                ∃ c ∈ S y w', ‖slope B w' - c‖ ≤ R' * h
            · have hqmem : (B, w') ∈ Q y := hQ_sup y hy B w' hcond.2
              simp [Set.indicator, hcond, hqmem]
            · simp [Set.indicator, hcond]
        _ = ENNReal.ofReal (f x B) * p y B :=
            lintegral_const_mul _ ((measurable_indicator_one (hQ_meas y hy)).comp
              (continuous_const.prodMk continuous_id).measurable)
    · have hnot : ¬ Adm l m R' η h S x y w := fun h ↦ hw (hAdm_sup x hx y hy w h)
      simp [Set.indicator, hw, hnot]
  let I_good : ℝ≥0∞ := ∑ x ∈ X, ∑ y ∈ X,
    ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
      (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B) *
        {B : Mat (l + 1) m | θ ≤ p y B}.indicator 1 B) w
  have hItotal_split : I_total ≤ θ * V + (2 : ℝ≥0∞) ^ l * I_good := by
    have hpt : ∀ y B, p y B ≤ θ + (2 : ℝ≥0∞) ^ l * {B | θ ≤ p y B}.indicator 1 B := by
      intro y B
      by_cases hge : θ ≤ p y B
      · simp only [Set.indicator, Set.mem_setOf_eq, hge, ↓reduceIte, Pi.one_apply, mul_one]
        exact le_trans (hp_le y B) (le_add_of_nonneg_left zero_le)
      · simp only [Set.indicator, Set.mem_setOf_eq, hge, ↓reduceIte, mul_zero, add_zero]
        exact (not_le.mp hge).le
    calc I_total
        ≤ ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
            ((AdmM x y).indicator (fun _ ↦ θ * ENNReal.ofReal (f x B)) w +
              (AdmM x y).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ l *
                (ENNReal.ofReal (f x B) * {B | θ ≤ p y B}.indicator 1 B)) w) := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
            lintegral_mono fun w ↦ lintegral_mono fun B ↦ ?_
          by_cases hw : w ∈ AdmM x y
          · simp only [Set.indicator_of_mem hw]
            calc ENNReal.ofReal (f x B) * p y B
                ≤ ENNReal.ofReal (f x B) * (θ + (2 : ℝ≥0∞) ^ l * {B | θ ≤ p y B}.indicator 1 B) :=
                  mul_le_mul_of_nonneg_left (hpt y B) zero_le
              _ = θ * ENNReal.ofReal (f x B) +
                    (2 : ℝ≥0∞) ^ l * (ENNReal.ofReal (f x B) * {B | θ ≤ p y B}.indicator 1 B) := by
                  rw [mul_add, mul_comm _ θ, mul_left_comm]
          · simp [Set.indicator, hw]
      _ = θ * V + (2 : ℝ≥0∞) ^ l * I_good := by
          have hadd : ∀ x ∈ X, ∀ y ∈ X,
              ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
                  ((AdmM x y).indicator (fun _ ↦ θ * ENNReal.ofReal (f x B)) w +
                    (AdmM x y).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ l *
                      (ENNReal.ofReal (f x B) * {B | θ ≤ p y B}.indicator 1 B)) w) =
                θ * (∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
                    (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B)) w) +
                  (2 : ℝ≥0∞) ^ l * (∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
                    (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B) *
                      {B | θ ≤ p y B}.indicator 1 B) w) := by
            intro x hx y hy
            have hm1 : ∀ w, Measurable fun B : Mat (l + 1) m ↦
                (AdmM x y).indicator (fun _ ↦ θ * ENNReal.ofReal (f x B)) w := fun w ↦ by
              by_cases hw : w ∈ AdmM x y
              · simpa [Set.indicator_of_mem hw] using (hOS.meas x).ennreal_ofReal.const_mul θ
              · simp [Set.indicator, hw]
            rw [lintegral_congr fun w ↦ lintegral_add_left (hm1 w) _]
            have hm1_w : Measurable fun w : E l ↦
                ∫⁻ B : Mat (l + 1) m,
                  (AdmM x y).indicator (fun _ ↦ θ * ENNReal.ofReal (f x B)) w := by
              have : (fun w : E l ↦ ∫⁻ B : Mat (l + 1) m,
                  (AdmM x y).indicator (fun _ ↦ θ * ENNReal.ofReal (f x B)) w) =
                  (AdmM x y).indicator (fun _ ↦ ∫⁻ B : Mat (l + 1) m, θ * ENNReal.ofReal (f x B)) := by
                ext w; by_cases hw : w ∈ AdmM x y <;> simp [Set.indicator, hw]
              rw [this]; exact measurable_const.indicator (hAdm_meas x hx y hy)
            rw [lintegral_add_left hm1_w]
            congr 1
            · have hm_f1 : Measurable fun w : E l ↦
                  ∫⁻ B : Mat (l + 1) m, (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B)) w := by
                have : (fun w : E l ↦ ∫⁻ B : Mat (l + 1) m,
                    (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B)) w) =
                    (AdmM x y).indicator (fun _ ↦ ∫⁻ B : Mat (l + 1) m, ENNReal.ofReal (f x B)) := by
                  ext w; by_cases hw : w ∈ AdmM x y <;> simp [Set.indicator, hw]
                rw [this]; exact measurable_const.indicator (hAdm_meas x hx y hy)
              rw [← lintegral_const_mul _ hm_f1]
              refine lintegral_congr fun w ↦ ?_
              by_cases hw : w ∈ AdmM x y
              · simp only [Set.indicator_of_mem hw]
                exact lintegral_const_mul θ (hOS.meas x).ennreal_ofReal
              · simp [Set.indicator, hw]
            · have hm_f2 : Measurable fun w : E l ↦
                  ∫⁻ B : Mat (l + 1) m,
                    (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B) *
                      {B | θ ≤ p y B}.indicator 1 B) w := by
                have : (fun w : E l ↦ ∫⁻ B : Mat (l + 1) m,
                    (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B) *
                      {B | θ ≤ p y B}.indicator 1 B) w) =
                    (AdmM x y).indicator (fun _ ↦ ∫⁻ B : Mat (l + 1) m,
                      ENNReal.ofReal (f x B) * {B | θ ≤ p y B}.indicator 1 B) := by
                  ext w; by_cases hw : w ∈ AdmM x y <;> simp [Set.indicator, hw]
                rw [this]; exact measurable_const.indicator (hAdm_meas x hx y hy)
              rw [← lintegral_const_mul _ hm_f2]
              refine lintegral_congr fun w ↦ ?_
              by_cases hw : w ∈ AdmM x y
              · simp only [Set.indicator_of_mem hw]
                have hset : MeasurableSet {B : Mat (l + 1) m | θ ≤ p y B} :=
                  measurableSet_le measurable_const (hp_meas y hy)
                exact lintegral_const_mul ((2 : ℝ≥0∞) ^ l)
                  ((hOS.meas x).ennreal_ofReal.mul (measurable_indicator_one hset))
              · simp [Set.indicator, hw]
          calc ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
                  ((AdmM x y).indicator (fun _ ↦ θ * ENNReal.ofReal (f x B)) w +
                    (AdmM x y).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ l *
                      (ENNReal.ofReal (f x B) * {B | θ ≤ p y B}.indicator 1 B)) w)
              = ∑ x ∈ X, ∑ y ∈ X,
                  (θ * (∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
                      (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B)) w) +
                    (2 : ℝ≥0∞) ^ l * (∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m,
                      (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B) *
                        {B | θ ≤ p y B}.indicator 1 B) w)) :=
                Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hadd x hx y hy
            _ = θ * V + (2 : ℝ≥0∞) ^ l * I_good := by
                simp only [V, I_good, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hθV_le : θ * V ≤ ENNReal.ofReal ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) := by
    calc θ * V ≤ θ * ENNReal.ofReal (h ^ (-(m : ℝ) - c₁ * ε)) :=
          mul_le_mul_of_nonneg_left hV_le zero_le
      _ = ENNReal.ofReal (h ^ (c₂ * ε) * h ^ (-(m : ℝ) - c₁ * ε)) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hOS.h_pos.le _)).symm
      _ = ENNReal.ofReal (h ^ (2 * ε) * h ^ (-(m : ℝ) + c * ε)) := by
          congr 1
          rw [← Real.rpow_add hOS.h_pos, ← Real.rpow_add hOS.h_pos]
          congr 1; simp only [c₂]; ring
      _ ≤ ENNReal.ofReal ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
            (Real.rpow_nonneg hOS.h_pos.le _))
          linarith [h2a_bound h hOS.h_pos hh_2a]
  have hIgood_ge : ENNReal.ofReal (h ^ (-(m : ℝ) + (c + 1) * ε)) ≤ I_good := by
    have hhalf_nonneg : 0 ≤ (1 / 2) * h ^ (-(m : ℝ) + c * ε) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hh_pos.le _)
    have hhalf_sum :
        ENNReal.ofReal ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) +
          ENNReal.ofReal ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) =
        ENNReal.ofReal (h ^ (-(m : ℝ) + c * ε)) := by
      rw [← ENNReal.ofReal_add hhalf_nonneg hhalf_nonneg]
      congr 1; ring
    have h1 : ENNReal.ofReal ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) +
          ENNReal.ofReal ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) ≤
        ENNReal.ofReal ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) + (2 : ℝ≥0∞) ^ l * I_good := by
      rw [hhalf_sum]
      exact le_trans (le_trans hfresh_lb hfresh_le_Itotal)
        (le_trans hItotal_split (add_le_add hθV_le le_rfl))
    have h2 : ENNReal.ofReal ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) ≤ (2 : ℝ≥0∞) ^ l * I_good :=
      (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1
    have h2l : (2 : ℝ≥0∞) ^ l = ENNReal.ofReal ((2 : ℝ) ^ l) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    have h3 : (2 : ℝ≥0∞) ^ l * ENNReal.ofReal (h ^ (-(m : ℝ) + (c + 1) * ε)) ≤
        ENNReal.ofReal ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) := by
      rw [h2l, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb : (2 : ℝ) ^ (l + 1) * h ^ ε ≤ 1 := h2b_bound h hOS.h_pos hh_2b
      have hexp : (2 : ℝ) ^ l * h ^ (-(m : ℝ) + (c + 1) * ε) =
          ((2 : ℝ) ^ (l + 1) * h ^ ε) * ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) := by
        have : h ^ (-(m : ℝ) + (c + 1) * ε) = h ^ ε * h ^ (-(m : ℝ) + c * ε) := by
          rw [← Real.rpow_add hOS.h_pos]; congr 1; ring
        rw [this, pow_succ]; ring
      rw [hexp]
      calc ((2 : ℝ) ^ (l + 1) * h ^ ε) * ((1 / 2) * h ^ (-(m : ℝ) + c * ε))
          ≤ 1 * ((1 / 2) * h ^ (-(m : ℝ) + c * ε)) :=
            mul_le_mul_of_nonneg_right hb hhalf_nonneg
        _ = (1 / 2) * h ^ (-(m : ℝ) + c * ε) := one_mul _
    have h4 : (2 : ℝ≥0∞) ^ l * ENNReal.ofReal (h ^ (-(m : ℝ) + (c + 1) * ε)) ≤
        (2 : ℝ≥0∞) ^ l * I_good := le_trans h3 h2
    have hne0 : (2 : ℝ≥0∞) ^ l ≠ 0 := by
      rw [h2l]; exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
    have hnetop : (2 : ℝ≥0∞) ^ l ≠ ⊤ := by
      rw [h2l]; exact ENNReal.ofReal_ne_top
    calc ENNReal.ofReal (h ^ (-(m : ℝ) + (c + 1) * ε))
        = ((2 : ℝ≥0∞) ^ l)⁻¹ *
            ((2 : ℝ≥0∞) ^ l * ENNReal.ofReal (h ^ (-(m : ℝ) + (c + 1) * ε))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
      _ ≤ ((2 : ℝ≥0∞) ^ l)⁻¹ * ((2 : ℝ≥0∞) ^ l * I_good) :=
          mul_le_mul_of_nonneg_left h4 zero_le
      _ = I_good := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
  -- Step 3: k = l + 1 independent directions
  set δ : ℝ := h ^ (c₃ * ε)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hOS.h_pos _
  set δ_det : ℝ := δ ^ l
  have hδ_det_eq : δ_det = h ^ (c₄ * ε) := by
    simp only [δ_det, δ, c₄]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hOS.h_pos.le]
    congr 1; ring
  have hδθ : (2 : ℝ) ^ l * ((l : ℝ) + 1) * δ ≤ θ_real / 2 := by
    have hb : (2 : ℝ) ^ (l + 1) * ((l : ℝ) + 1) * h ^ ε ≤ 1 := h3a_bound h hOS.h_pos hh_3a
    have hδ_eq : δ = h ^ ε * θ_real := by
      simp only [δ, θ_real, c₃]
      rw [← Real.rpow_add hOS.h_pos]; congr 1; ring
    rw [hδ_eq]
    have hlhs : (2 : ℝ) ^ l * ((l : ℝ) + 1) * (h ^ ε * θ_real) =
        ((2 : ℝ) ^ (l + 1) * ((l : ℝ) + 1) * h ^ ε) * (θ_real / 2) := by
      rw [pow_succ]; ring
    rw [hlhs]
    calc ((2 : ℝ) ^ (l + 1) * ((l : ℝ) + 1) * h ^ ε) * (θ_real / 2)
        ≤ 1 * (θ_real / 2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = θ_real / 2 := one_mul _
  let GoodDirs : Z (l + 1) m → Set (Mat (l + 1) m × (Fin (l + 1) → E l)) := fun y ↦
    {q | (∀ j : Fin (l + 1), q.2 j ∈ wbox l ∧ (q.1, q.2 j) ∈ Q y) ∧
      δ_det ≤ |(dirMat q.2).det|}
  have hGoodDirs_meas : ∀ y ∈ X, MeasurableSet (GoodDirs y) := by
    intro y hy
    have h1 : MeasurableSet {q : Mat (l + 1) m × (Fin (l + 1) → E l) |
        ∀ j : Fin (l + 1), q.2 j ∈ wbox l ∧ (q.1, q.2 j) ∈ Q y} := by
      have : {q : Mat (l + 1) m × (Fin (l + 1) → E l) |
          ∀ j : Fin (l + 1), q.2 j ∈ wbox l ∧ (q.1, q.2 j) ∈ Q y} =
          ⋂ j : Fin (l + 1), ((fun q : Mat (l + 1) m × (Fin (l + 1) → E l) ↦ q.2 j) ⁻¹' wbox l) ∩
            ((fun q : Mat (l + 1) m × (Fin (l + 1) → E l) ↦ (q.1, q.2 j)) ⁻¹' Q y) := by
        ext q; simp
      rw [this]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hproj : Continuous fun q : Mat (l + 1) m × (Fin (l + 1) → E l) ↦ q.2 j :=
        (continuous_apply (A := fun _ : Fin (l + 1) ↦ E l) j).comp continuous_snd
      exact MeasurableSet.inter
        ((measurableSet_wbox l).preimage hproj.measurable)
        ((hQ_meas y hy).preimage (continuous_fst.prodMk hproj).measurable)
    have h2 : MeasurableSet {q : Mat (l + 1) m × (Fin (l + 1) → E l) |
        δ_det ≤ |(dirMat q.2).det|} :=
      (isClosed_le continuous_const (continuous_dirMat_det.comp continuous_snd).abs).measurableSet
    exact h1.inter h2
  let W : ℝ≥0∞ := ∑ x ∈ X, ∑ y ∈ X,
    ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
      (AdmM x y).indicator
        (fun _ ↦ ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws)) w
  have hW_ge : ENNReal.ofReal (h ^ (-(m : ℝ) + c₅ * ε)) ≤ W := by
    have hstep3_pt : ∀ y ∈ X, ∀ B : Mat (l + 1) m,
        ENNReal.ofReal ((θ_real / 2) ^ (l + 1)) * {B | θ ≤ p y B}.indicator 1 B ≤
          ∫⁻ ws : Fin (l + 1) → E l, (GoodDirs y).indicator 1 (B, ws) := by
      intro y hy B
      by_cases hge : θ ≤ p y B
      · rw [Set.indicator_of_mem (show B ∈ {B | θ ≤ p y B} from hge), Pi.one_apply, mul_one]
        let P : Set (E l) := wbox l ∩ {w' | (B, w') ∈ Q y}
        have hPm : MeasurableSet P :=
          (measurableSet_wbox l).inter
            ((hQ_meas y hy).preimage (continuous_const.prodMk continuous_id).measurable)
        have hPvol : θ ≤ volume P := by
          have : p y B = volume P := by
            simp only [p, P]
            have hfun : (fun w' : E l ↦
                (Q y).indicator (1 : Mat (l + 1) m × E l → ℝ≥0∞) (B, w')) =
                {w' : E l | (B, w') ∈ Q y}.indicator 1 := by
              ext w'; by_cases hmem : (B, w') ∈ Q y <;> simp [Set.indicator, hmem]
            have hsm : MeasurableSet {w' : E l | (B, w') ∈ Q y} :=
              (hQ_meas y hy).preimage (continuous_const.prodMk continuous_id).measurable
            rw [hfun, lintegral_indicator_one hsm, Measure.restrict_apply hsm, Set.inter_comm]
          rw [← this]; exact hge
        have hvol_ge := volume_good_tuples_ge hl hPm Set.inter_subset_left
          hθ_pos hδ_pos hPvol hδθ
        have hslice : {ws : Fin (l + 1) → E l | (B, ws) ∈ GoodDirs y} =
            {ws : Fin (l + 1) → E l | (∀ j, ws j ∈ P) ∧ δ_det ≤ |(dirMat ws).det|} := by
          ext ws; simp [GoodDirs, P, δ_det]
        have hslice_meas : MeasurableSet {ws : Fin (l + 1) → E l | (B, ws) ∈ GoodDirs y} :=
          (hGoodDirs_meas y hy).preimage (continuous_const.prodMk continuous_id).measurable
        calc ENNReal.ofReal ((θ_real / 2) ^ (l + 1))
            ≤ volume {ws : Fin (l + 1) → E l | (∀ j, ws j ∈ P) ∧ δ_det ≤ |(dirMat ws).det|} :=
              hvol_ge
          _ = volume {ws : Fin (l + 1) → E l | (B, ws) ∈ GoodDirs y} := by rw [hslice]
          _ = ∫⁻ ws : Fin (l + 1) → E l, (GoodDirs y).indicator 1 (B, ws) := by
              rw [← lintegral_indicator_one hslice_meas]
              refine lintegral_congr fun ws ↦ ?_
              by_cases hmem : (B, ws) ∈ GoodDirs y <;> simp [Set.indicator, hmem]
      · simp [Set.indicator, hge]
    have hmul_Igood : ENNReal.ofReal ((θ_real / 2) ^ (l + 1)) * I_good ≤ W := by
      simp only [I_good, W, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
      have hm_ig : Measurable fun w : E l ↦ ∫⁻ B : Mat (l + 1) m,
          (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B) *
            {B | θ ≤ p y B}.indicator 1 B) w := by
        have : (fun w : E l ↦ ∫⁻ B : Mat (l + 1) m,
            (AdmM x y).indicator (fun _ ↦ ENNReal.ofReal (f x B) *
              {B | θ ≤ p y B}.indicator 1 B) w) =
            (AdmM x y).indicator (fun _ ↦ ∫⁻ B : Mat (l + 1) m,
              ENNReal.ofReal (f x B) * {B | θ ≤ p y B}.indicator 1 B) := by
          ext w; by_cases hw : w ∈ AdmM x y <;> simp [Set.indicator, hw]
        rw [this]; exact measurable_const.indicator (hAdm_meas x hx y hy)
      rw [← lintegral_const_mul _ hm_ig]
      refine lintegral_mono fun w ↦ ?_
      by_cases hw : w ∈ AdmM x y
      · simp only [Set.indicator_of_mem hw]
        have hset : MeasurableSet {B : Mat (l + 1) m | θ ≤ p y B} :=
          measurableSet_le measurable_const (hp_meas y hy)
        have hm_fB : Measurable fun B : Mat (l + 1) m ↦
            ENNReal.ofReal (f x B) * {B | θ ≤ p y B}.indicator 1 B :=
          (hOS.meas x).ennreal_ofReal.mul (measurable_indicator_one hset)
        rw [← lintegral_const_mul _ hm_fB]
        refine lintegral_mono fun B ↦ ?_
        have hm_gd : Measurable fun ws : Fin (l + 1) → E l ↦
            (GoodDirs y).indicator
              (1 : Mat (l + 1) m × (Fin (l + 1) → E l) → ℝ≥0∞) (B, ws) :=
          (measurable_indicator_one (hGoodDirs_meas y hy)).comp
            (continuous_const.prodMk continuous_id).measurable
        have hpull : ∫⁻ ws : Fin (l + 1) → E l,
              ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws) =
            ENNReal.ofReal (f x B) * ∫⁻ ws : Fin (l + 1) → E l,
              (GoodDirs y).indicator 1 (B, ws) :=
          lintegral_const_mul _ hm_gd
        rw [hpull]
        calc ENNReal.ofReal ((θ_real / 2) ^ (l + 1)) *
              (ENNReal.ofReal (f x B) * {B | θ ≤ p y B}.indicator 1 B)
            = ENNReal.ofReal (f x B) *
              (ENNReal.ofReal ((θ_real / 2) ^ (l + 1)) * {B | θ ≤ p y B}.indicator 1 B) :=
              mul_left_comm _ _ _
          _ ≤ ENNReal.ofReal (f x B) *
              ∫⁻ ws : Fin (l + 1) → E l, (GoodDirs y).indicator 1 (B, ws) :=
              mul_le_mul_of_nonneg_left (hstep3_pt y hy B) zero_le
      · simp [Set.indicator, hw]
    calc ENNReal.ofReal (h ^ (-(m : ℝ) + c₅ * ε))
        ≤ ENNReal.ofReal ((θ_real / 2) ^ (l + 1)) *
            ENNReal.ofReal (h ^ (-(m : ℝ) + (c + 1) * ε)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hb : (2 : ℝ) ^ (l + 1) * h ^ ε ≤ 1 := h2b_bound h hOS.h_pos hh_2b
          have hpow : (θ_real / 2) ^ (l + 1) =
              ((2 : ℝ) ^ (l + 1))⁻¹ * h ^ (((l : ℝ) + 1) * c₂ * ε) := by
            rw [div_pow, div_eq_inv_mul]
            congr 1
            simp only [θ_real]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hOS.h_pos.le]
            congr 1; push_cast; ring
          rw [hpow]
          have h2inv : h ^ ε ≤ ((2 : ℝ) ^ (l + 1))⁻¹ := by
            rw [inv_eq_one_div, le_div_iff₀ (by positivity), mul_comm]
            exact hb
          have hprod : h ^ (-(m : ℝ) + c₅ * ε) =
              h ^ ε * (h ^ (((l : ℝ) + 1) * c₂ * ε) * h ^ (-(m : ℝ) + (c + 1) * ε)) := by
            rw [← Real.rpow_add hOS.h_pos, ← Real.rpow_add hOS.h_pos]
            congr 1; simp only [c₅]; ring
          rw [hprod, mul_assoc ((2 : ℝ) ^ (l + 1))⁻¹]
          exact mul_le_mul_of_nonneg_right h2inv
            (mul_nonneg (Real.rpow_nonneg hOS.h_pos.le _) (Real.rpow_nonneg hOS.h_pos.le _))
      _ ≤ ENNReal.ofReal ((θ_real / 2) ^ (l + 1)) * I_good :=
          mul_le_mul_of_nonneg_left hIgood_ge zero_le
      _ ≤ W := hmul_Igood
  -- Step 4: Upper bound for W
  have hW_le : W ≤ ENNReal.ofReal (h ^ (-(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε)) := by
    -- Inner B-ws double integral for each y ∈ X
    have hBws_le : ∀ y ∈ X,
        ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l, (GoodDirs y).indicator 1 (B, ws) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (l * (l + 1)) * (2 * (R' + 1)) ^ (m * (l + 1)) *
            h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)) := by
      intro y hy
      have hswap :
          ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l, (GoodDirs y).indicator 1 (B, ws) =
            ∫⁻ ws : Fin (l + 1) → E l, ∫⁻ B : Mat (l + 1) m, (GoodDirs y).indicator 1 (B, ws) :=
        lintegral_lintegral_swap
          (μ := (volume : Measure (Mat (l + 1) m)))
          (ν := (volume : Measure (Fin (l + 1) → E l)))
          (f := fun B (ws : Fin (l + 1) → E l) ↦
            (GoodDirs y).indicator (1 : Mat (l + 1) m × (Fin (l + 1) → E l) → ℝ≥0∞) (B, ws))
          (measurable_indicator_one (hGoodDirs_meas y hy)).aemeasurable
      rw [hswap]
      let Wgood : Set (Fin (l + 1) → E l) :=
        {ws | (∀ j : Fin (l + 1), ws j ∈ wbox l) ∧ δ_det ≤ |(dirMat ws).det|}
      have hWgood_sub : Wgood ⊆ Set.univ.pi (fun _ : Fin (l + 1) ↦ wbox l) := fun ws hws j _ ↦
        hws.1 j
      have hWgood_vol : (volume : Measure (Fin (l + 1) → E l)) Wgood ≤
          ENNReal.ofReal ((2 : ℝ) ^ (l * (l + 1))) := by
        calc (volume : Measure (Fin (l + 1) → E l)) Wgood
            ≤ (volume : Measure (Fin (l + 1) → E l))
                (Set.univ.pi fun _ : Fin (l + 1) ↦ wbox l) := measure_mono hWgood_sub
          _ = ∏ _ : Fin (l + 1), volume (wbox l) := Measure.pi_pi _ _
          _ = ((2 : ℝ≥0∞) ^ l) ^ (l + 1) := by
              simp only [volume_wbox, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = (2 : ℝ≥0∞) ^ (l * (l + 1)) := by rw [← pow_mul]
          _ = ENNReal.ofReal ((2 : ℝ) ^ (l * (l + 1))) := by
              rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
      have hfiber_le : ∀ ws : Fin (l + 1) → E l,
          ∫⁻ B : Mat (l + 1) m, (GoodDirs y).indicator 1 (B, ws) ≤
            Wgood.indicator (fun _ ↦ ENNReal.ofReal ((2 * (R' + 1)) ^ (m * (l + 1)) *
              h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε))) ws := by
        intro ws
        by_cases hws : ws ∈ Wgood
        · rw [Set.indicator_of_mem hws]
          have hslice_meas : MeasurableSet {B : Mat (l + 1) m | (B, ws) ∈ GoodDirs y} :=
            (hGoodDirs_meas y hy).preimage (continuous_id.prodMk continuous_const).measurable
          have heq_vol : ∫⁻ B : Mat (l + 1) m, (GoodDirs y).indicator 1 (B, ws) =
              volume {B : Mat (l + 1) m | (B, ws) ∈ GoodDirs y} := by
            rw [← lintegral_indicator_one hslice_meas]
            refine lintegral_congr fun B ↦ ?_
            by_cases hmem : (B, ws) ∈ GoodDirs y <;> simp [Set.indicator, hmem]
          rw [heq_vol]
          have hδ_det_pos : 0 < δ_det := pow_pos hδ_pos l
          have hdet_pos : 0 < |(dirMat ws).det| := lt_of_lt_of_le hδ_det_pos hws.2
          have hdet_ne : (dirMat ws).det ≠ 0 := abs_pos.mp hdet_pos
          let Cs : Finset (Fin (l + 1) → E m) := Fintype.piFinset fun j ↦ S y (ws j)
          have hBsub : {B : Mat (l + 1) m | (B, ws) ∈ GoodDirs y} ⊆
              ⋃ c ∈ Cs, {B : Mat (l + 1) m | ∀ j : Fin (l + 1),
                ‖slope B (ws j) - c j‖ ≤ (R' + 1) * h} := by
            intro B hB
            have hchoose : ∀ j : Fin (l + 1), ∃ cj ∈ S y (ws j),
                ‖slope B (ws j) - cj‖ ≤ (R' + 1) * h :=
              fun j ↦ hQ_sub y hy B (ws j) (hB.1 j).2
            choose c hc1 hc2 using hchoose
            exact Set.mem_iUnion₂.mpr ⟨c, Fintype.mem_piFinset.mpr hc1, hc2⟩
          have hcard_Cs : (Cs.card : ℝ) ≤ h ^ (((l : ℝ) + 1) * (1 - (m : ℝ) - ε)) := by
            have h1 : (Cs.card : ℝ) = ∏ j : Fin (l + 1), ((S y (ws j)).card : ℝ) := by
              simp only [Cs, Fintype.card_piFinset, Nat.cast_prod]
            rw [h1]
            have hprod_le : ∀ s : Finset (Fin (l + 1)),
                0 ≤ ∏ j ∈ s, ((S y (ws j)).card : ℝ) ∧
                ∏ j ∈ s, ((S y (ws j)).card : ℝ) ≤ ∏ _ ∈ s, h ^ (1 - (m : ℝ) - ε) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert j s hj ih =>
                simp only [Finset.prod_insert hj]
                exact ⟨mul_nonneg (Nat.cast_nonneg _) ih.1,
                  mul_le_mul (hOS.slopes_card y hy (ws j)) ih.2 ih.1
                    (Real.rpow_nonneg hOS.h_pos.le _)⟩
            calc ∏ j : Fin (l + 1), ((S y (ws j)).card : ℝ)
                ≤ ∏ _ : Fin (l + 1), h ^ (1 - (m : ℝ) - ε) := (hprod_le Finset.univ).2
              _ = (h ^ (1 - (m : ℝ) - ε)) ^ (l + 1) := by
                  simp [Finset.prod_const]
              _ = h ^ (((l : ℝ) + 1) * (1 - (m : ℝ) - ε)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hOS.h_pos.le, mul_comm]
                  congr 1; push_cast; ring
          have hdet_inv : |(dirMat ws).det|⁻¹ ^ m ≤ h ^ (-(m : ℝ) * c₄ * ε) := by
            have h1 : |(dirMat ws).det|⁻¹ ≤ δ_det⁻¹ := inv_anti₀ hδ_det_pos hws.2
            calc |(dirMat ws).det|⁻¹ ^ m ≤ δ_det⁻¹ ^ m :=
                  pow_le_pow_left₀ (by positivity) h1 m
              _ = (h ^ (c₄ * ε))⁻¹ ^ m := by rw [hδ_det_eq]
              _ = (h ^ (-(c₄ * ε))) ^ (m : ℝ) := by
                  rw [← Real.rpow_neg hOS.h_pos.le, ← Real.rpow_natCast]
              _ = h ^ (-(m : ℝ) * c₄ * ε) := by
                  rw [← Real.rpow_mul hOS.h_pos.le]; congr 1; ring
          calc volume {B : Mat (l + 1) m | (B, ws) ∈ GoodDirs y}
              ≤ volume (⋃ c ∈ Cs, {B : Mat (l + 1) m | ∀ j : Fin (l + 1),
                  ‖slope B (ws j) - c j‖ ≤ (R' + 1) * h}) := measure_mono hBsub
            _ ≤ ∑ c ∈ Cs, volume {B : Mat (l + 1) m | ∀ j : Fin (l + 1),
                  ‖slope B (ws j) - c j‖ ≤ (R' + 1) * h} := measure_biUnion_finset_le _ _
            _ ≤ ∑ _ ∈ Cs, ENNReal.ofReal (|(dirMat ws).det|⁻¹ ^ m *
                  (2 * ((R' + 1) * h)) ^ (m * (l + 1))) :=
                Finset.sum_le_sum fun c _ ↦
                  volume_mat_slope_le ws hdet_ne c (by positivity)
            _ = (Cs.card : ℝ≥0∞) * ENNReal.ofReal (|(dirMat ws).det|⁻¹ ^ m *
                  (2 * ((R' + 1) * h)) ^ (m * (l + 1))) := by simp [Finset.sum_const]
            _ = ENNReal.ofReal ((Cs.card : ℝ) * (|(dirMat ws).det|⁻¹ ^ m *
                  (2 * ((R' + 1) * h)) ^ (m * (l + 1)))) := by
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            _ ≤ ENNReal.ofReal ((2 * (R' + 1)) ^ (m * (l + 1)) *
                  h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have h2R : (2 * ((R' + 1) * h)) ^ (m * (l + 1)) =
                    (2 * (R' + 1)) ^ (m * (l + 1)) * h ^ ((m : ℝ) * ((l : ℝ) + 1)) := by
                  have : 2 * ((R' + 1) * h) = (2 * (R' + 1)) * h := by ring
                  rw [this, mul_pow, ← Real.rpow_natCast h]
                  congr 2; push_cast; ring
                rw [h2R]
                have hm1 : (Cs.card : ℝ) * |(dirMat ws).det|⁻¹ ^ m ≤
                    h ^ (((l : ℝ) + 1) * (1 - (m : ℝ) - ε)) * h ^ (-(m : ℝ) * c₄ * ε) :=
                  mul_le_mul hcard_Cs hdet_inv (by positivity)
                    (Real.rpow_nonneg hOS.h_pos.le _)
                calc (Cs.card : ℝ) * (|(dirMat ws).det|⁻¹ ^ m *
                        ((2 * (R' + 1)) ^ (m * (l + 1)) * h ^ ((m : ℝ) * ((l : ℝ) + 1))))
                    = ((Cs.card : ℝ) * |(dirMat ws).det|⁻¹ ^ m) *
                        ((2 * (R' + 1)) ^ (m * (l + 1)) * h ^ ((m : ℝ) * ((l : ℝ) + 1))) := by ring
                  _ ≤ (h ^ (((l : ℝ) + 1) * (1 - (m : ℝ) - ε)) * h ^ (-(m : ℝ) * c₄ * ε)) *
                        ((2 * (R' + 1)) ^ (m * (l + 1)) * h ^ ((m : ℝ) * ((l : ℝ) + 1))) :=
                      mul_le_mul_of_nonneg_right hm1
                        (mul_nonneg (by positivity) (Real.rpow_nonneg hh_pos.le _))
                  _ = (2 * (R' + 1)) ^ (m * (l + 1)) *
                        (h ^ (((l : ℝ) + 1) * (1 - (m : ℝ) - ε)) * h ^ (-(m : ℝ) * c₄ * ε) *
                          h ^ ((m : ℝ) * ((l : ℝ) + 1))) := by ring
                  _ = (2 * (R' + 1)) ^ (m * (l + 1)) *
                        h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε) := by
                      rw [← Real.rpow_add hOS.h_pos, ← Real.rpow_add hOS.h_pos]
                      congr 2; ring
        · have h0 : ∀ B : Mat (l + 1) m,
              (GoodDirs y).indicator
                (1 : Mat (l + 1) m × (Fin (l + 1) → E l) → ℝ≥0∞) (B, ws) = 0 := by
            intro B
            have hnot : (B, ws) ∉ GoodDirs y := fun h ↦ hws ⟨fun j ↦ (h.1 j).1, h.2⟩
            simp [Set.indicator, hnot]
          have hint : ∫⁻ B : Mat (l + 1) m, (GoodDirs y).indicator 1 (B, ws) = 0 := by
            calc ∫⁻ B : Mat (l + 1) m, (GoodDirs y).indicator 1 (B, ws)
                = ∫⁻ _ : Mat (l + 1) m, (0 : ℝ≥0∞) := lintegral_congr h0
              _ = 0 := lintegral_zero
          rw [hint]
          exact zero_le
      have hWgood_meas : MeasurableSet Wgood := by
        have h1 : MeasurableSet {ws : Fin (l + 1) → E l | ∀ j : Fin (l + 1), ws j ∈ wbox l} := by
          have : {ws : Fin (l + 1) → E l | ∀ j : Fin (l + 1), ws j ∈ wbox l} =
              ⋂ j : Fin (l + 1), (fun ws : Fin (l + 1) → E l ↦ ws j) ⁻¹' wbox l := by
            ext ws; simp
          rw [this]
          exact MeasurableSet.iInter fun j ↦
            (measurableSet_wbox l).preimage
              (continuous_apply (A := fun _ : Fin (l + 1) ↦ E l) j).measurable
        have h2 : MeasurableSet {ws : Fin (l + 1) → E l | δ_det ≤ |(dirMat ws).det|} :=
          (isClosed_le continuous_const continuous_dirMat_det.abs).measurableSet
        exact h1.inter h2
      calc ∫⁻ ws : Fin (l + 1) → E l, ∫⁻ B : Mat (l + 1) m, (GoodDirs y).indicator 1 (B, ws)
          ≤ ∫⁻ ws : Fin (l + 1) → E l,
              Wgood.indicator (fun _ ↦ ENNReal.ofReal ((2 * (R' + 1)) ^ (m * (l + 1)) *
                h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε))) ws :=
            lintegral_mono hfiber_le
        _ = volume Wgood * ENNReal.ofReal ((2 * (R' + 1)) ^ (m * (l + 1)) *
              h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)) := by
            rw [lintegral_indicator_const hWgood_meas, mul_comm]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (l * (l + 1))) *
              ENNReal.ofReal ((2 * (R' + 1)) ^ (m * (l + 1)) *
                h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)) :=
            mul_le_mul_of_nonneg_right hWgood_vol zero_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ (l * (l + 1)) * (2 * (R' + 1)) ^ (m * (l + 1)) *
              h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    -- Bound for fixed y ∈ X summed over x ∈ X
    have hWy_le : ∀ y ∈ X,
        ∑ x ∈ X, ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
            (AdmM x y).indicator
              (fun _ ↦ ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws)) w ≤
          ENNReal.ofReal ((2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
            (2 * (R' + 1)) ^ (m * (l + 1)) *
            h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
              (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε))) := by
      intro y hy
      -- Factor out w integral
      have hfactor_w : ∀ x ∈ X,
          ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
              (AdmM x y).indicator
                (fun _ ↦ ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws)) w =
            (volume (AdmM x y ∩ wbox l)) *
              ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
                ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws) := by
        intro x hx
        have hconst_w : (fun w : E l ↦ ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
            (AdmM x y).indicator
              (fun _ ↦ ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws)) w) =
            (AdmM x y).indicator (fun _ ↦ ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
              ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws)) := by
          ext w; by_cases hw : w ∈ AdmM x y <;> simp [Set.indicator, hw]
        rw [hconst_w, lintegral_indicator_const (hAdm_meas x hx y hy),
          Measure.restrict_apply (hAdm_meas x hx y hy), mul_comm]
      have hvol_w_bound : ∀ x ∈ X,
          volume (AdmM x y ∩ wbox l) ≤
            if ‖y - x‖ ≤ h ^ (1 - η) then
              ENNReal.ofReal ((2 * (R' + 1) * h ^ (1 - η)) ^ l)
            else 0 := by
        intro x hx
        by_cases hne : (AdmM x y).Nonempty
        · obtain ⟨w₀, hw₀⟩ := hne
          have hadm := hAdm_sub x hx y hy w₀ hw₀
          rw [if_pos hadm.2.1]
          have hsub : AdmM x y ∩ wbox l ⊆
              {w : E l | ∀ i : Fin l, |(y - x).1 i.succ - (y - x).1 0 * w i| ≤ (R' + 1) * h ^ 2} :=
            fun w hw ↦ (hAdm_sub x hx y hy w hw.1).2.2.2.1
          exact le_trans (measure_mono hsub)
            (volume_adm_w_le (by linarith) hOS.h_pos hadm.2.2.1)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.empty_inter, measure_empty]
          exact zero_le
      let Near : Finset (Z (l + 1) m) := X.filter fun x ↦ ‖y - x‖ ≤ h ^ (1 - η)
      have hball_bound : ∀ B : Mat (l + 1) m,
          ∑ x ∈ Near, ENNReal.ofReal (f x B) ≤
            ENNReal.ofReal (h ^ (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2))) := by
        intro B
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hOS.nonneg x B)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hρ1 : h ^ 2 ≤ h ^ (1 - η) := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_ge hOS.h_pos hOS.h_lt.le (by linarith)
        have hρ2 : h ^ (1 - η) ≤ 1 := Real.rpow_le_one hOS.h_pos.le hOS.h_lt.le (by linarith)
        have hb := hOS.ball_le y hy B (h ^ (1 - η)) hρ1 hρ2
        have hNear_eq : ∑ x ∈ Near, f x B = ∑ x ∈ X with ‖y - x‖ ≤ h ^ (1 - η), f x B :=
          Finset.sum_congr (by ext x; simp [Near]) fun _ _ ↦ rfl
        calc ∑ x ∈ Near, f x B
            = ∑ x ∈ X with ‖y - x‖ ≤ h ^ (1 - η), f x B := hNear_eq
          _ ≤ h ^ (-ε) * (h ^ (1 - η)) ^ ((m : ℝ) + ((l : ℝ) + 1) / 2) := by
              simpa [Nat.cast_add, Nat.cast_one] using hb
          _ = h ^ (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) := by
              rw [← Real.rpow_mul hOS.h_pos.le, ← Real.rpow_add hOS.h_pos]
      have hmeas_inner : ∀ x ∈ X, Measurable fun B : Mat (l + 1) m ↦
          ∫⁻ ws : Fin (l + 1) → E l,
            ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws) := fun x _ ↦
        (((hOS.meas x).ennreal_ofReal.comp measurable_fst).mul
          (measurable_indicator_one (hGoodDirs_meas y hy))).lintegral_prod_right'
      have hsum_near :
          ∑ x ∈ Near, ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
              ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws) ≤
            ENNReal.ofReal (h ^ (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2))) *
              ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
                (GoodDirs y).indicator 1 (B, ws) := by
        rw [← my_lintegral_finset_sum _ (fun x hx ↦ hmeas_inner x (Finset.mem_filter.mp hx).1)]
        have hm_gd_int : Measurable fun B : Mat (l + 1) m ↦
            ∫⁻ ws : Fin (l + 1) → E l, (GoodDirs y).indicator 1 (B, ws) :=
          (measurable_indicator_one (hGoodDirs_meas y hy)).lintegral_prod_right'
        rw [← lintegral_const_mul _ hm_gd_int]
        refine lintegral_mono fun B ↦ ?_
        have hm_gd : Measurable fun ws : Fin (l + 1) → E l ↦
            (GoodDirs y).indicator
              (1 : Mat (l + 1) m × (Fin (l + 1) → E l) → ℝ≥0∞) (B, ws) :=
          (measurable_indicator_one (hGoodDirs_meas y hy)).comp
            (continuous_const.prodMk continuous_id).measurable
        have hm_ws : ∀ x ∈ Near, Measurable fun ws : Fin (l + 1) → E l ↦
            ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws) := fun x _ ↦
          hm_gd.const_mul _
        rw [← my_lintegral_finset_sum _ hm_ws]
        rw [← lintegral_const_mul _ hm_gd]
        refine lintegral_mono fun ws ↦ ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hball_bound B) zero_le
      calc ∑ x ∈ X, ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
              (AdmM x y).indicator
                (fun _ ↦ ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws)) w
          = ∑ x ∈ X, volume (AdmM x y ∩ wbox l) *
              ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
                ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws) :=
            Finset.sum_congr rfl fun x hx ↦ hfactor_w x hx
        _ ≤ ∑ x ∈ X, (if ‖y - x‖ ≤ h ^ (1 - η) then
              ENNReal.ofReal ((2 * (R' + 1) * h ^ (1 - η)) ^ l) else 0) *
              ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
                ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws) :=
            Finset.sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_right (hvol_w_bound x hx) zero_le
        _ = ENNReal.ofReal ((2 * (R' + 1) * h ^ (1 - η)) ^ l) *
              ∑ x ∈ Near, ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
                ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws) := by
            dsimp only [Near]
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : ‖y - x‖ ≤ h ^ (1 - η) <;> simp [hx]
        _ ≤ ENNReal.ofReal ((2 * (R' + 1) * h ^ (1 - η)) ^ l) *
              (ENNReal.ofReal (h ^ (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2))) *
                ENNReal.ofReal ((2 : ℝ) ^ (l * (l + 1)) * (2 * (R' + 1)) ^ (m * (l + 1)) *
                  h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε))) :=
            mul_le_mul_of_nonneg_left
              (le_trans hsum_near (mul_le_mul_of_nonneg_left (hBws_le y hy) zero_le))
              zero_le
        _ = ENNReal.ofReal ((2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
              (2 * (R' + 1)) ^ (m * (l + 1)) *
              h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
                (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε))) := by
            have hpow_nn : 0 ≤ (2 * (R' + 1) * h ^ (1 - η)) ^ l :=
              pow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hOS.h_pos.le _)) l
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hOS.h_pos.le _),
              ← ENNReal.ofReal_mul hpow_nn]
            congr 1
            have hpowl : (2 * (R' + 1) * h ^ (1 - η)) ^ l =
                (2 * (R' + 1)) ^ l * h ^ ((l : ℝ) * (1 - η)) := by
              rw [mul_pow, ← Real.rpow_natCast (h ^ (1 - η)),
                ← Real.rpow_mul hOS.h_pos.le]
              congr 2; ring
            rw [hpowl]
            have hexp : h ^ ((l : ℝ) * (1 - η)) *
                h ^ (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) *
                h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε) =
                h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
                  (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)) := by
              rw [← Real.rpow_add hOS.h_pos, ← Real.rpow_add hOS.h_pos]
            calc (2 * (R' + 1)) ^ l * h ^ ((l : ℝ) * (1 - η)) *
                  (h ^ (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) *
                    ((2 : ℝ) ^ (l * (l + 1)) * (2 * (R' + 1)) ^ (m * (l + 1)) *
                      h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)))
                = (2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
                    (2 * (R' + 1)) ^ (m * (l + 1)) *
                    (h ^ ((l : ℝ) * (1 - η)) *
                      h ^ (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) *
                      h ^ (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)) := by ring
              _ = (2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
                    (2 * (R' + 1)) ^ (m * (l + 1)) *
                    h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
                      (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)) := by
                  rw [hexp]
    -- Swap outer sums x and y and sum over y ∈ X
    calc W = ∑ y ∈ X, ∑ x ∈ X, ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m, ∫⁻ ws : Fin (l + 1) → E l,
              (AdmM x y).indicator
                (fun _ ↦ ENNReal.ofReal (f x B) * (GoodDirs y).indicator 1 (B, ws)) w :=
          Finset.sum_comm
      _ ≤ ∑ _ ∈ X, ENNReal.ofReal ((2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
            (2 * (R' + 1)) ^ (m * (l + 1)) *
            h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
              (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε))) :=
          Finset.sum_le_sum hWy_le
      _ = (X.card : ℝ≥0∞) * ENNReal.ofReal ((2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
            (2 * (R' + 1)) ^ (m * (l + 1)) *
            h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
              (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε))) := by
          simp [Finset.sum_const]
      _ = ENNReal.ofReal ((X.card : ℝ) * ((2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
            (2 * (R' + 1)) ^ (m * (l + 1)) *
            h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
              (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (h ^ (-(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcardX : (X.card : ℝ) ≤ C_X * h ^ (-2 * ((l : ℝ) + 1 + m)) := card_X_le hR hOS
          have hC4_bound : C_4 * h ^ ε ≤ 1 := h4_bound h hOS.h_pos hh_4
          have hnonneg : 0 ≤ (2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
              (2 * (R' + 1)) ^ (m * (l + 1)) *
              h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
                (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)) :=
            mul_nonneg (by positivity) (Real.rpow_nonneg hOS.h_pos.le _)
          calc (X.card : ℝ) * ((2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
                (2 * (R' + 1)) ^ (m * (l + 1)) *
                h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
                  (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)))
              ≤ (C_X * h ^ (-2 * ((l : ℝ) + 1 + m))) *
                  ((2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
                    (2 * (R' + 1)) ^ (m * (l + 1)) *
                    h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
                      (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε))) :=
                mul_le_mul_of_nonneg_right hcardX hnonneg
            _ = (C_4 * h ^ ε) * h ^ (-(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε) := by
                have hexp : h ^ (-2 * ((l : ℝ) + 1 + m)) *
                    h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
                      (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)) =
                    h ^ ε * h ^ (-(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε) := by
                  rw [← Real.rpow_add hOS.h_pos, ← Real.rpow_add hOS.h_pos]
                  congr 1; simp only [c₇, η]; ring
                calc (C_X * h ^ (-2 * ((l : ℝ) + 1 + m))) *
                      ((2 * (R' + 1)) ^ l * (2 : ℝ) ^ (l * (l + 1)) *
                        (2 * (R' + 1)) ^ (m * (l + 1)) *
                        h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
                          (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε)))
                    = C_4 * (h ^ (-2 * ((l : ℝ) + 1 + m)) *
                        h ^ ((l : ℝ) * (1 - η) + (-ε + (1 - η) * ((m : ℝ) + ((l : ℝ) + 1) / 2)) +
                          (((l : ℝ) + 1) - ((l : ℝ) + 1 + (m : ℝ) * c₄) * ε))) := by
                      simp only [C_4]; ring
                  _ = (C_4 * h ^ ε) * h ^ (-(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε) := by
                      rw [hexp]; ring
            _ ≤ 1 * h ^ (-(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε) :=
                mul_le_mul_of_nonneg_right hC4_bound (Real.rpow_nonneg hOS.h_pos.le _)
            _ = h ^ (-(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε) := one_mul _
  -- Step 5: Contradiction
  have hle_W : ENNReal.ofReal (h ^ (-(m : ℝ) + c₅ * ε)) ≤
      ENNReal.ofReal (h ^ (-(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε)) := le_trans hW_ge hW_le
  have hle_real : h ^ (-(m : ℝ) + c₅ * ε) ≤ h ^ (-(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hOS.h_pos.le _)).mp hle_W
  have hl_real : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hsum_eps' : c₅ * ε + c₇ * ε ≤ 1 / 4 := by rw [← add_mul]; exact hsum_eps
  have hexp_lt : -(m : ℝ) + c₅ * ε < -(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε := by
    linarith
  have hlt_real : h ^ (-(m : ℝ) + ((l : ℝ) - 1) / 2 - c₇ * ε) < h ^ (-(m : ℝ) + c₅ * ε) := by
    rw [Real.rpow_def_of_pos hOS.h_pos, Real.rpow_def_of_pos hOS.h_pos]
    refine Real.exp_lt_exp.mpr ?_
    exact mul_lt_mul_of_neg_left hexp_lt (Real.log_neg hOS.h_pos hOS.h_lt)
  exact not_lt.mpr hle_real hlt_real

end KPlane
