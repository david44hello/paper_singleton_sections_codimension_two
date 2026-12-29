-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.SourceAverage

/-!
# Source bounds for almost every matrix

Markov's inequality and Borel--Cantelli over dyadic scales and spatial partitions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

private lemma pow_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ r * Real.exp (-(2 * δ) * x) ≤ (δ / ((r : ℝ) + 1))⁻¹ ^ r * Real.exp (-δ * x) := by
  set a : ℝ := δ / ((r : ℝ) + 1)
  have ha : 0 < a := by positivity
  have h1 : a * x ≤ Real.exp (a * x) := by linarith [Real.add_one_le_exp (a * x)]
  have h2 : (a * x) ^ r ≤ Real.exp ((r : ℝ) * (a * x)) := by
    calc (a * x) ^ r ≤ (Real.exp (a * x)) ^ r := pow_le_pow_left₀ (by positivity) h1 r
      _ = Real.exp ((r : ℝ) * (a * x)) := by rw [Real.exp_nat_mul]
  have h3 : (r : ℝ) * (a * x) ≤ δ * x := by
    have hr : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hmul : (r : ℝ) * a ≤ δ := by
      calc (r : ℝ) * a = (r : ℝ) / ((r : ℝ) + 1) * δ := by simp only [a]; ring
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hr hδ.le
        _ = δ := one_mul δ
    calc (r : ℝ) * (a * x) = ((r : ℝ) * a) * x := (mul_assoc _ _ _).symm
      _ ≤ δ * x := mul_le_mul_of_nonneg_right hmul hx
  have h4 : a ^ r * x ^ r ≤ Real.exp (δ * x) := by
    rw [← mul_pow]
    exact h2.trans (Real.exp_le_exp.mpr h3)
  have h5 : x ^ r ≤ a⁻¹ ^ r * Real.exp (δ * x) := by
    calc x ^ r = a⁻¹ ^ r * (a ^ r * x ^ r) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
      _ ≤ a⁻¹ ^ r * Real.exp (δ * x) := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc x ^ r * Real.exp (-(2 * δ) * x)
      ≤ a⁻¹ ^ r * Real.exp (δ * x) * Real.exp (-(2 * δ) * x) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = a⁻¹ ^ r * (Real.exp (δ * x) * Real.exp (-(2 * δ) * x)) := mul_assoc _ _ _
    _ = a⁻¹ ^ r * Real.exp (-δ * x) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma tsum_ofReal_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-δ * (n : ℝ))) =
      ENNReal.ofReal ((1 - Real.exp (-δ))⁻¹) := by
  have hr0 : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  have hsub_pos : 0 < 1 - Real.exp (-δ) := sub_pos.mpr hr1
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (-δ * (n : ℝ))) = (ENNReal.ofReal (Real.exp (-δ))) ^ n := by
    intro n
    rw [← ENNReal.ofReal_pow hr0, ← Real.exp_nat_mul]
    congr 2; ring
  simp_rw [hterm, ENNReal.tsum_geometric]
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-δ)) =
      ENNReal.ofReal (1 - Real.exp (-δ)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr0]
  rw [h1]
  have hne0 : ENNReal.ofReal (1 - Real.exp (-δ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hsub_pos).ne'
  have hmul : ENNReal.ofReal (1 - Real.exp (-δ)) * ENNReal.ofReal ((1 - Real.exp (-δ))⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hsub_pos.le, mul_inv_cancel₀ hsub_pos.ne', ENNReal.ofReal_one]
  calc (ENNReal.ofReal (1 - Real.exp (-δ)))⁻¹
      = (ENNReal.ofReal (1 - Real.exp (-δ)))⁻¹ *
          (ENNReal.ofReal (1 - Real.exp (-δ)) * ENNReal.ofReal ((1 - Real.exp (-δ))⁻¹)) := by
        rw [hmul, mul_one]
    _ = ((ENNReal.ofReal (1 - Real.exp (-δ)))⁻¹ * ENNReal.ofReal (1 - Real.exp (-δ))) *
          ENNReal.ofReal ((1 - Real.exp (-δ))⁻¹) := (mul_assoc _ _ _).symm
    _ = 1 * ENNReal.ofReal ((1 - Real.exp (-δ))⁻¹) := by
        rw [ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((1 - Real.exp (-δ))⁻¹) := one_mul _

private lemma continuous_gauss_prod (c t : ℝ) :
    Continuous (fun p : Z k m × Z k m ↦ Real.exp (-c * ‖p.1 - p.2‖ ^ 2 / t ^ 2)) := by
  have h1 : Continuous (fun p : Z k m × Z k m ↦ ‖p.1.1 - p.2.1‖) :=
    ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm
  have h2 : Continuous (fun p : Z k m × Z k m ↦ ‖p.1.2 - p.2.2‖) :=
    ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).norm
  have hnorm : Continuous (fun p : Z k m × Z k m ↦ ‖p.1 - p.2‖) := by
    have heq : (fun p : Z k m × Z k m ↦ ‖p.1 - p.2‖) =
        fun p ↦ max ‖p.1.1 - p.2.1‖ ‖p.1.2 - p.2.2‖ := by
      ext p; rw [Prod.norm_def]; rfl
    rw [heq]
    exact h1.max h2
  exact Real.continuous_exp.comp
    ((continuous_const.mul (hnorm.pow 2)).div_const (t ^ 2))

private lemma continuous_gauss_right (c t : ℝ) (z : Z k m) :
    Continuous (fun w : Z k m ↦ Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) := by
  have h1 : Continuous (fun w : Z k m ↦ ‖z.1 - w.1‖) :=
    (continuous_const.sub continuous_fst).norm
  have h2 : Continuous (fun w : Z k m ↦ ‖z.2 - w.2‖) :=
    (continuous_const.sub continuous_snd).norm
  have hnorm : Continuous (fun w : Z k m ↦ ‖z - w‖) := by
    have heq : (fun w : Z k m ↦ ‖z - w‖) =
        fun w ↦ max ‖z.1 - w.1‖ ‖z.2 - w.2‖ := by
      ext w; rw [Prod.norm_def]; rfl
    rw [heq]
    exact h1.max h2
  exact Real.continuous_exp.comp
    ((continuous_const.mul (hnorm.pow 2)).div_const (t ^ 2))

private lemma ofReal_gZ_eq_lintegral (c t : ℝ) (hc : 0 < c) (ht : 0 < t)
    (ν : Measure (Z k m)) [IsFiniteMeasure ν] :
    ENNReal.ofReal (gZ c t ν) =
      ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂ν ∂ν := by
  let F : Z k m → Z k m → ℝ := fun z w ↦ Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)
  have hF_nonneg : ∀ z w, 0 ≤ F z w := fun z w ↦ (Real.exp_pos _).le
  have hF_le_one : ∀ z w, F z w ≤ 1 := fun z w ↦ by
    apply Real.exp_le_one_iff.mpr
    have hnum : 0 ≤ c * ‖z - w‖ ^ 2 / t ^ 2 := by positivity
    have : -c * ‖z - w‖ ^ 2 / t ^ 2 = -(c * ‖z - w‖ ^ 2 / t ^ 2) := by ring
    linarith
  have hinner_eq : ∀ z : Z k m,
      ENNReal.ofReal (∫ w, F z w ∂ν) = ∫⁻ w, ENNReal.ofReal (F z w) ∂ν := by
    intro z
    have hcont_w : Continuous (F z) := continuous_gauss_right c t z
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hF_nonneg z))
      hcont_w.aestronglyMeasurable]
    apply ENNReal.ofReal_toReal
    have hle : ∫⁻ w, ENNReal.ofReal (F z w) ∂ν ≤ ν univ := by
      calc ∫⁻ w, ENNReal.ofReal (F z w) ∂ν
          ≤ ∫⁻ _w, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun w ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hF_le_one z w)
        _ = ν univ := by rw [lintegral_const, one_mul]
    exact (hle.trans_lt (measure_lt_top ν univ)).ne
  have houter_sm : StronglyMeasurable (fun z ↦ ∫ w, F z w ∂ν) := by
    refine StronglyMeasurable.integral_prod_right (Continuous.stronglyMeasurable ?_)
    unfold Function.uncurry F
    exact continuous_gauss_prod c t
  have houter_nonneg : ∀ z, 0 ≤ ∫ w, F z w ∂ν :=
    fun z ↦ integral_nonneg (hF_nonneg z)
  change ENNReal.ofReal (∫ z, ∫ w, F z w ∂ν ∂ν) = ∫⁻ z, ∫⁻ w, ENNReal.ofReal (F z w) ∂ν ∂ν
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ houter_nonneg)
    houter_sm.aestronglyMeasurable]
  simp_rw [hinner_eq]
  apply ENNReal.ofReal_toReal
  have hle2 : ∫⁻ z, ∫⁻ w, ENNReal.ofReal (F z w) ∂ν ∂ν ≤ ν univ * ν univ := by
    calc ∫⁻ z, ∫⁻ w, ENNReal.ofReal (F z w) ∂ν ∂ν
        ≤ ∫⁻ _z, ν univ ∂ν := lintegral_mono fun z ↦ by
          calc ∫⁻ w, ENNReal.ofReal (F z w) ∂ν
              ≤ ∫⁻ _w, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun w ↦ by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (hF_le_one z w)
            _ = ν univ := by rw [lintegral_const, one_mul]
      _ = ν univ * ν univ := lintegral_const _
  exact (hle2.trans_lt (ENNReal.mul_lt_top (measure_lt_top ν univ) (measure_lt_top ν univ))).ne

private lemma gZ_le_of_frost {μ : Measure (Z k m)} [IsFiniteMeasure μ]
    {d Cμ : ℝ} (hd : 0 < d) (hμ : Frost μ d Cμ) {c : ℝ} (hc : 0 < c) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ t : ℝ, 0 < t → gZ c t μ ≤ Cg * t ^ d := by
  set Cμ' : ℝ := max Cμ 0
  have hCμ' : 0 ≤ Cμ' := le_max_right _ _
  have hμ' : Frost μ d Cμ' := fun x r hr ↦
    (hμ x r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)))
  set r : ℕ := ⌈d⌉₊
  set δ : ℝ := c / 2
  have hδ : 0 < δ := by positivity
  set K : ℝ := Real.exp c * (δ / ((r : ℝ) + 1))⁻¹ ^ r
  have hK : 0 ≤ K := by positivity
  set S : ℝ := (1 - Real.exp (-δ))⁻¹
  have hS : 0 ≤ S := inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hμ_nonneg : 0 ≤ (μ univ).toReal := ENNReal.toReal_nonneg
  set Cg : ℝ := Cμ' * K * S * (μ univ).toReal
  refine ⟨Cg, by positivity, fun t ht ↦ ?_⟩
  have hinner : ∀ z : Z k m,
      ∫⁻ w, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂μ ≤
        ENNReal.ofReal (Cμ' * K * S * t ^ d) := by
    intro z
    have hpt : ∀ w : Z k m,
        ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ≤
          ∑' n : ℕ, (Metric.closedBall z (((n : ℝ) + 1) * t)).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2))) w := by
      intro w
      set n : ℕ := ⌊‖z - w‖ / t⌋₊
      have hn1 : (n : ℝ) * t ≤ ‖z - w‖ :=
        (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (norm_nonneg _) ht.le))
      have hn2 : ‖z - w‖ < ((n : ℝ) + 1) * t :=
        (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (‖z - w‖ / t))
      have hmem : w ∈ Metric.closedBall z (((n : ℝ) + 1) * t) := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hn2.le
      have hexp : Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2) ≤ Real.exp (-c * (n : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hsq : (n : ℝ) ^ 2 * t ^ 2 ≤ ‖z - w‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hn1 2
        have hdiv : (n : ℝ) ^ 2 ≤ ‖z - w‖ ^ 2 / t ^ 2 :=
          (le_div_iff₀ (pow_pos ht 2)).mpr hsq
        have : -c * ‖z - w‖ ^ 2 / t ^ 2 = -c * (‖z - w‖ ^ 2 / t ^ 2) := by ring
        rw [this]
        nlinarith
      let g : ℕ → ℝ≥0∞ := fun n' ↦ (Metric.closedBall z (((n' : ℝ) + 1) * t)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (n' : ℝ) ^ 2))) w
      calc ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2))
          ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) := ENNReal.ofReal_le_ofReal hexp
        _ = g n := (Set.indicator_of_mem hmem
            (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)))).symm
        _ ≤ ∑' n' : ℕ, g n' := ENNReal.le_tsum n
    have hterm_le : ∀ n : ℕ,
        ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
            μ (Metric.closedBall z (((n : ℝ) + 1) * t)) ≤
          ENNReal.ofReal (Cμ' * K * t ^ d) * ENNReal.ofReal (Real.exp (-δ * (n : ℝ))) := by
      intro n
      have hball := hμ' z (((n : ℝ) + 1) * t) (by positivity)
      have hrpow : (((n : ℝ) + 1) * t) ^ d = ((n : ℝ) + 1) ^ d * t ^ d :=
        Real.mul_rpow (by positivity) ht.le
      have hpow_le : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ r := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (Nat.le_ceil d)
      have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
      have hexp1 : Real.exp (-c * (n : ℝ) ^ 2) ≤
          Real.exp c * Real.exp (-(2 * δ) * ((n : ℝ) + 1)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have : c + -(2 * δ) * ((n : ℝ) + 1) = -c * (n : ℝ) := by simp only [δ]; ring
        rw [this]
        nlinarith
      have hexp2 : ((n : ℝ) + 1) ^ r * Real.exp (-(2 * δ) * ((n : ℝ) + 1)) ≤
          (δ / ((r : ℝ) + 1))⁻¹ ^ r * Real.exp (-δ * (n : ℝ)) := by
        calc ((n : ℝ) + 1) ^ r * Real.exp (-(2 * δ) * ((n : ℝ) + 1))
            ≤ (δ / ((r : ℝ) + 1))⁻¹ ^ r * Real.exp (-δ * ((n : ℝ) + 1)) :=
              pow_mul_exp_neg_le hδ r (by positivity)
          _ ≤ (δ / ((r : ℝ) + 1))⁻¹ ^ r * Real.exp (-δ * (n : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              linarith
      have hreal : Real.exp (-c * (n : ℝ) ^ 2) * (Cμ' * (((n : ℝ) + 1) * t) ^ d) ≤
          (Cμ' * K * t ^ d) * Real.exp (-δ * (n : ℝ)) := by
        rw [hrpow]
        calc Real.exp (-c * (n : ℝ) ^ 2) * (Cμ' * (((n : ℝ) + 1) ^ d * t ^ d))
            ≤ (Real.exp c * Real.exp (-(2 * δ) * ((n : ℝ) + 1))) *
                (Cμ' * (((n : ℝ) + 1) ^ r * t ^ d)) := by
              apply mul_le_mul hexp1 _ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (by positivity)) hCμ'
          _ = Cμ' * Real.exp c * t ^ d *
                (((n : ℝ) + 1) ^ r * Real.exp (-(2 * δ) * ((n : ℝ) + 1))) := by ring
          _ ≤ Cμ' * Real.exp c * t ^ d *
                ((δ / ((r : ℝ) + 1))⁻¹ ^ r * Real.exp (-δ * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp2 (by positivity)
          _ = (Cμ' * K * t ^ d) * Real.exp (-δ * (n : ℝ)) := by simp only [K]; ring
      calc ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
              μ (Metric.closedBall z (((n : ℝ) + 1) * t))
          ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
              ENNReal.ofReal (Cμ' * (((n : ℝ) + 1) * t) ^ d) := by gcongr
        _ = ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2) * (Cμ' * (((n : ℝ) + 1) * t) ^ d)) :=
            (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
        _ ≤ ENNReal.ofReal ((Cμ' * K * t ^ d) * Real.exp (-δ * (n : ℝ))) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (Cμ' * K * t ^ d) * ENNReal.ofReal (Real.exp (-δ * (n : ℝ))) :=
            ENNReal.ofReal_mul (by positivity)
    calc ∫⁻ w, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂μ
        ≤ ∫⁻ w, ∑' n : ℕ, (Metric.closedBall z (((n : ℝ) + 1) * t)).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2))) w ∂μ :=
          lintegral_mono hpt
      _ = ∑' n : ℕ, ∫⁻ w, (Metric.closedBall z (((n : ℝ) + 1) * t)).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2))) w ∂μ :=
          lintegral_tsum fun n ↦
            (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
            μ (Metric.closedBall z (((n : ℝ) + 1) * t)) := by
          congr 1; ext n
          exact lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (Cμ' * K * t ^ d) *
            ENNReal.ofReal (Real.exp (-δ * (n : ℝ))) :=
          ENNReal.tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (Cμ' * K * t ^ d) *
            ∑' n : ℕ, ENNReal.ofReal (Real.exp (-δ * (n : ℝ))) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (Cμ' * K * t ^ d) * ENNReal.ofReal S := by
          rw [tsum_ofReal_exp_neg hδ]
      _ = ENNReal.ofReal (Cμ' * K * S * t ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hbound : ENNReal.ofReal (gZ c t μ) ≤ ENNReal.ofReal (Cg * t ^ d) := by
    rw [ofReal_gZ_eq_lintegral c t hc ht μ]
    calc ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂μ ∂μ
        ≤ ∫⁻ _z, ENNReal.ofReal (Cμ' * K * S * t ^ d) ∂μ := lintegral_mono hinner
      _ = ENNReal.ofReal (Cμ' * K * S * t ^ d) * μ univ := lintegral_const _
      _ = ENNReal.ofReal (Cμ' * K * S * t ^ d) * ENNReal.ofReal (μ univ).toReal := by
          rw [ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      _ = ENNReal.ofReal (Cg * t ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [Cg]; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

private lemma continuous_coord {n : ℕ} (i : Fin n) :
    Continuous (fun x : E n ↦ x i) := by
  have h : (fun x : E n ↦ x i) =
      fun x ↦ inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) x := by
    ext x
    rw [← EuclideanSpace.basisFun_repr, OrthonormalBasis.repr_apply_apply]
  rw [h]
  exact continuous_const.inner continuous_id

private lemma measurable_cell (j : ℕ) : Measurable (cell (k := k) (m := m) j) := by
  unfold cell
  apply Measurable.prodMk
  · refine measurable_pi_lambda fun i ↦ ?_
    exact Int.measurable_floor.comp
      ((continuous_const.mul ((continuous_coord i).comp continuous_fst)).measurable)
  · refine measurable_pi_lambda fun i ↦ ?_
    exact Int.measurable_floor.comp
      ((continuous_const.mul ((continuous_coord i).comp continuous_snd)).measurable)

private lemma measurableSet_cube (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube (k := k) (m := m) j q) :=
  (measurable_cell j) (measurableSet_singleton q)

private lemma tsum_gZ_restrict_cube_le (c t : ℝ) (hc : 0 < c) (ht : 0 < t)
    (μ : Measure (Z k m)) [IsFiniteMeasure μ] (j : ℕ) :
    ∑' q, ENNReal.ofReal (gZ c t (μ.restrict (cube j q))) ≤ ENNReal.ofReal (gZ c t μ) := by
  have hdisj : Pairwise (Function.onFun Disjoint (cube (k := k) (m := m) j)) :=
    fun q₁ q₂ hne ↦ Set.disjoint_left.mpr fun z h1 h2 ↦ hne (Eq.trans (Eq.symm h1) h2)
  have hunion : (⋃ q, cube (k := k) (m := m) j q) = univ :=
    eq_univ_of_forall fun z ↦ mem_iUnion.mpr ⟨cell j z, rfl⟩
  have hq : ∀ q, ENNReal.ofReal (gZ c t (μ.restrict (cube j q))) =
      ∫⁻ z in cube j q,
        ∫⁻ w in cube j q, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂μ ∂μ :=
    fun q ↦ ofReal_gZ_eq_lintegral c t hc ht (μ.restrict (cube j q))
  rw [ofReal_gZ_eq_lintegral c t hc ht μ]
  simp_rw [hq]
  calc ∑' q, ∫⁻ z in cube j q,
          ∫⁻ w in cube j q, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂μ ∂μ
      ≤ ∑' q, ∫⁻ z in cube j q,
          ∫⁻ w, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂μ ∂μ :=
        ENNReal.tsum_le_tsum fun q ↦
          lintegral_mono fun z ↦ lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ z in ⋃ q, cube j q,
          ∫⁻ w, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂μ ∂μ :=
        (lintegral_iUnion (measurableSet_cube j) hdisj _).symm
    _ = ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂μ ∂μ := by
        rw [hunion, Measure.restrict_univ]

private lemma continuous_sum {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mat_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Mat k m) (i : Fin m) (j : Fin k) :
    (∑ c ∈ s, f c) i j = ∑ c ∈ s, f c i j := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact (congrArg (fun M : Mat k m ↦ M i j) Finset.sum_empty).trans Finset.sum_empty.symm
  | insert a s ha ih =>
    have h1 : (∑ c ∈ insert a s, f c) i j = (f a + ∑ c ∈ s, f c) i j :=
      congrArg (fun M : Mat k m ↦ M i j) (Finset.sum_insert ha)
    have h2 : (f a + ∑ c ∈ s, f c) i j = f a i j + (∑ c ∈ s, f c) i j := rfl
    have h3 : f a i j + (∑ c ∈ s, f c) i j = f a i j + ∑ c ∈ s, f c i j :=
      congrArg (f a i j + ·) ih
    have h4 : f a i j + ∑ c ∈ s, f c i j = ∑ c ∈ insert a s, f c i j := by
      rw [Finset.sum_insert ha]
    exact h1.trans (h2.trans (h3.trans h4))

private lemma continuous_PA : Continuous (fun p : Mat k m × Z k m ↦ PA p.1 p.2) := by
  let Eij (i : Fin m) (j : Fin k) : Mat k m :=
    fun i' j' ↦ if i' = i then if j' = j then (1 : ℝ) else 0 else 0
  let L : Mat k m →ₗ[ℝ] (E k →ₗ[ℝ] E m) :=
    (Matrix.toEuclideanLin : Mat k m ≃ₗ[ℝ] (E k →ₗ[ℝ] E m)).toLinearMap
  have hlin : ∀ (A : Mat k m) (u : E k),
      Matrix.toEuclideanLin A u =
        ∑ i : Fin m, ∑ j : Fin k, ∑ r : Fin k,
          (A i j * inner ℝ (EuclideanSpace.basisFun (Fin k) ℝ r) u) •
            Matrix.toEuclideanLin (Eij i j) (EuclideanSpace.basisFun (Fin k) ℝ r) := by
    intro A u
    let a : Fin m → Fin k → ℝ := fun i j ↦ A i j
    have hA : A = ∑ i : Fin m, ∑ j : Fin k, a i j • Eij i j := by
      ext i' j'
      have h1 : (∑ i : Fin m, ∑ j : Fin k, a i j • Eij i j) i' j' =
          ∑ i : Fin m, (∑ j : Fin k, a i j • Eij i j) i' j' :=
        mat_sum_apply Finset.univ (fun i ↦ ∑ j : Fin k, a i j • Eij i j) i' j'
      have h2 : ∀ i : Fin m, (∑ j : Fin k, a i j • Eij i j) i' j' =
          ∑ j : Fin k, a i j * Eij i j i' j' := fun i ↦
        (mat_sum_apply Finset.univ (fun j ↦ a i j • Eij i j) i' j').trans
          (Finset.sum_congr rfl fun j _ ↦ smul_eq_mul (a i j) (Eij i j i' j'))
      have h3 : ∑ i : Fin m, ∑ j : Fin k, a i j * Eij i j i' j' = a i' j' := by
        rw [Finset.sum_eq_single i']
        · rw [Finset.sum_eq_single j']
          · simp [Eij]
          · intro j _ hj; simp [Eij, Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ j') h
        · intro i _ hi
          apply Finset.sum_eq_zero
          intro j _
          simp [Eij, Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ i') h
      exact (h1.trans ((Finset.sum_congr rfl fun i _ ↦ h2 i).trans h3)).symm
    have hu : u = ∑ r : Fin k,
        (inner ℝ (EuclideanSpace.basisFun (Fin k) ℝ r) u) •
          EuclideanSpace.basisFun (Fin k) ℝ r := by
      simpa [OrthonormalBasis.repr_apply_apply] using
        ((EuclideanSpace.basisFun (Fin k) ℝ).sum_repr u).symm
    have hLA : L A = ∑ i : Fin m, ∑ j : Fin k, a i j • L (Eij i j) := by
      calc L A = L (∑ i : Fin m, ∑ j : Fin k, a i j • Eij i j) := congrArg L hA
        _ = ∑ i : Fin m, L (∑ j : Fin k, a i j • Eij i j) := map_sum L _ _
        _ = ∑ i : Fin m, ∑ j : Fin k, L (a i j • Eij i j) :=
            Finset.sum_congr rfl fun i _ ↦ map_sum L _ _
        _ = ∑ i : Fin m, ∑ j : Fin k, a i j • L (Eij i j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              L.map_smul (a i j) (Eij i j)
    have h1 : L A u = ∑ i : Fin m, ∑ j : Fin k, (a i j • L (Eij i j)) u := by
      calc L A u = (∑ i : Fin m, ∑ j : Fin k, a i j • L (Eij i j)) u :=
            congrArg (fun f : E k →ₗ[ℝ] E m ↦ f u) hLA
        _ = ∑ i : Fin m, ∑ j : Fin k, (a i j • L (Eij i j)) u := by
            simp only [LinearMap.sum_apply]
    have h2 : ∀ (i : Fin m) (j : Fin k), (a i j • L (Eij i j)) u =
        ∑ r : Fin k, (a i j * inner ℝ (EuclideanSpace.basisFun (Fin k) ℝ r) u) •
          L (Eij i j) (EuclideanSpace.basisFun (Fin k) ℝ r) := by
      intro i j
      rw [LinearMap.smul_apply]
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    calc Matrix.toEuclideanLin A u
        = L A u := rfl
      _ = ∑ i : Fin m, ∑ j : Fin k, (a i j • L (Eij i j)) u := h1
      _ = ∑ i : Fin m, ∑ j : Fin k, ∑ r : Fin k,
            (a i j * inner ℝ (EuclideanSpace.basisFun (Fin k) ℝ r) u) •
              Matrix.toEuclideanLin (Eij i j) (EuclideanSpace.basisFun (Fin k) ℝ r) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h2 i j
  have hcont_lin : Continuous (fun p : Mat k m × Z k m ↦ Matrix.toEuclideanLin p.1 p.2.1) := by
    have heq : (fun p : Mat k m × Z k m ↦ Matrix.toEuclideanLin p.1 p.2.1) =
        fun p ↦ ∑ i : Fin m, ∑ j : Fin k, ∑ r : Fin k,
          (p.1 i j * inner ℝ (EuclideanSpace.basisFun (Fin k) ℝ r) p.2.1) •
            Matrix.toEuclideanLin (Eij i j) (EuclideanSpace.basisFun (Fin k) ℝ r) :=
      funext fun p ↦ hlin p.1 p.2.1
    rw [heq]
    refine continuous_sum Finset.univ fun i _ ↦ continuous_sum Finset.univ fun j _ ↦
      continuous_sum Finset.univ fun r _ ↦ ?_
    have hrow : Continuous (fun A : Mat k m ↦ A i) := continuous_apply i
    have hentry : Continuous (fun r : Fin k → ℝ ↦ r j) := continuous_apply j
    have hmat1 : Continuous (fun A : Mat k m ↦ A i j) := hentry.comp hrow
    have hmat : Continuous (fun p : Mat k m × Z k m ↦ p.1 i j) :=
      hmat1.comp continuous_fst
    have hvec : Continuous (fun p : Mat k m × Z k m ↦
        inner ℝ (EuclideanSpace.basisFun (Fin k) ℝ r) p.2.1) :=
      continuous_const.inner (continuous_fst.comp continuous_snd)
    have hconst : Continuous (fun _ : Mat k m × Z k m ↦
        Matrix.toEuclideanLin (Eij i j) (EuclideanSpace.basisFun (Fin k) ℝ r)) :=
      continuous_const
    have hsmul : Continuous (fun q : ℝ × E m ↦ q.1 • q.2) :=
      ContinuousSMul.continuous_smul
    exact hsmul.comp ((hmat.mul hvec).prodMk hconst)
  unfold PA
  exact (continuous_snd.comp continuous_snd).sub hcont_lin

private lemma measurable_ofReal_SE (M : ℕ) (t : ℝ)
    (ν : Measure (Z k m)) [IsFiniteMeasure ν] :
    Measurable (fun A : Mat k m ↦ ENNReal.ofReal (SE M t (ν.map (PA A)))) := by
  have hPA_z : ∀ A : Mat k m, Continuous (PA A) :=
    fun A ↦ continuous_PA.comp (continuous_const.prodMk continuous_id)
  have hchar_eq : ∀ (A : Mat k m) (ξ : E m),
      charFun (ν.map (PA A)) ξ =
        ∫ z, Complex.exp ((inner ℝ ξ (PA A z) : ℂ) * Complex.I) ∂ν := by
    intro A ξ
    rw [charFun_apply, integral_map (hPA_z A).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    congr 1; ext z; congr 1
    first | rfl | rw [real_inner_comm] | rw [mul_comm] | (rw [real_inner_comm, mul_comm])
  have hchar_sm : StronglyMeasurable
      (fun p : Mat k m × E m ↦ charFun (ν.map (PA p.1)) p.2) := by
    simp_rw [hchar_eq]
    refine StronglyMeasurable.integral_prod_right (Continuous.stronglyMeasurable ?_)
    unfold Function.uncurry
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_snd.comp continuous_fst).inner
          (continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))).mul
        continuous_const)
  have hSE_sm : StronglyMeasurable (fun A : Mat k m ↦ SE M t (ν.map (PA A))) := by
    unfold SE
    refine StronglyMeasurable.integral_prod_right ?_
    unfold Function.uncurry
    have h1 : StronglyMeasurable
        (fun p : Mat k m × E m ↦ ‖charFun (ν.map (PA p.1)) p.2‖ ^ 2) :=
      hchar_sm.norm.pow 2
    have h2 : Continuous (fun p : Mat k m × E m ↦
        (t ^ 2 * ‖p.2‖ ^ 2) ^ (2 * M)) :=
      (continuous_const.mul (continuous_snd.norm.pow 2)).pow (2 * M)
    have h3 : Continuous (fun p : Mat k m × E m ↦
        Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖p.2‖ ^ 2) / 2)) :=
      Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.mul (continuous_snd.norm.pow 2))).div_const 2)
    exact (h1.mul h2.stronglyMeasurable).mul h3.stronglyMeasurable
  exact ENNReal.measurable_ofReal.comp hSE_sm.measurable

private lemma measurableSet_box (b : ℝ) : MeasurableSet (box k m b) := by
  have h : box k m b = ⋂ i : Fin m, ⋂ j : Fin k, {A : Mat k m | |A i j| ≤ b} := by
    ext A; simp [box]
  rw [h]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  exact (isClosed_le ((continuous_apply j).comp (continuous_apply i)).abs
    continuous_const).measurableSet

private lemma measurable_ennreal_tsum {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ ∑' i, f i x) := by
  have h : (fun x ↦ ∑' i, f i x) = fun x ↦ ⨆ s : Finset ι, ∑ i ∈ s, f i x := by
    ext x; exact ENNReal.tsum_eq_iSup_sum
  rw [h]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hf i

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- `A` is a good matrix for the source `μ`: at every scale and for every dyadic spatial partition
that is not finer, the square sum of the spectral energies has the expected size. -/
def GoodSource (M : ℕ) (μ : Measure (Z k m)) (d : ℝ) (A : Mat k m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ i j : ℕ, j ≤ i →
    ∑' q, ENNReal.ofReal (SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube j q)).map (PA A))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(i : ℝ) * (d - m - ε)))

/-- If `μ` has ball exponent `d > m` and `k ≤ 4M`, almost every matrix is good. The test measures play no
role here. -/
theorem ae_goodSource (hk : 1 ≤ k) (hm : 1 ≤ m) {μ : Measure (Z k m)} [IsFiniteMeasure μ]
    {d Cμ : ℝ} (hd : (m : ℝ) < d) (hμ : Frost μ d Cμ) (M : ℕ) (hM : k ≤ 4 * M) :
    ∀ᵐ A : Mat k m, GoodSource M μ d A := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg m) hd
  have hBl : ∀ (B l : ℕ),
      ∀ᵐ A ∂(volume.restrict (box k m ((B : ℝ) + 1))),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : ℕ, j ≤ i →
          ∑' q, ENNReal.ofReal
              (SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube j q)).map (PA A))) ≤
            ENNReal.ofReal (C * (2 : ℝ) ^ (-(i : ℝ) * (d - m - ((l : ℝ) + 1)⁻¹))) := by
    intro B l
    set b : ℝ := (B : ℝ) + 1
    have hb : 0 < b := by positivity
    set ε₀ : ℝ := ((l : ℝ) + 1)⁻¹
    have hε₀ : 0 < ε₀ := by positivity
    obtain ⟨C, c, hC, hc, hSE⟩ := lintegral_SE_le hk hm M hM b hb
    obtain ⟨Cg, hCg, hgZ⟩ := gZ_le_of_frost hd0 hμ hc
    let term : ℕ → ℕ → Mat k m → ℝ≥0∞ := fun i j A ↦
      ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * (d - m - ε₀))) *
        ∑' q, ENNReal.ofReal
          (SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube j q)).map (PA A)))
    let S : Mat k m → ℝ≥0∞ := fun A ↦
      ∑' i : ℕ, ∑ j ∈ Finset.range (i + 1), term i j A
    have hterm_meas : ∀ i j, Measurable (term i j) := fun i j ↦
      (measurable_ennreal_tsum fun q ↦
        measurable_ofReal_SE M ((2 : ℝ)⁻¹ ^ i) (μ.restrict (cube j q))).const_mul _
    have hS_meas : Measurable S :=
      measurable_ennreal_tsum fun i ↦
        Finset.measurable_sum (Finset.range (i + 1)) fun j _ ↦ hterm_meas i j
    have hterm_int : ∀ i j : ℕ,
        ∫⁻ A in box k m b, term i j A ≤
          ENNReal.ofReal ((C * Cg) * (2 : ℝ) ^ (-(i : ℝ) * ε₀)) := by
      intro i j
      set t : ℝ := (2 : ℝ)⁻¹ ^ i
      have ht : 0 < t := by positivity
      have htsum_int :
          ∫⁻ A in box k m b,
              ∑' q, ENNReal.ofReal (SE M t ((μ.restrict (cube j q)).map (PA A))) ≤
            ENNReal.ofReal ((C * Cg) * (2 : ℝ) ^ (-(i : ℝ) * (d - m))) := by
        calc ∫⁻ A in box k m b,
                ∑' q, ENNReal.ofReal (SE M t ((μ.restrict (cube j q)).map (PA A)))
            = ∑' q, ∫⁻ A in box k m b,
                ENNReal.ofReal (SE M t ((μ.restrict (cube j q)).map (PA A))) :=
              lintegral_tsum fun q ↦
                (measurable_ofReal_SE M t (μ.restrict (cube j q))).aemeasurable
          _ ≤ ∑' q, ENNReal.ofReal (C * t ^ (-(m : ℝ)) * gZ c t (μ.restrict (cube j q))) :=
              ENNReal.tsum_le_tsum fun q ↦ hSE (μ.restrict (cube j q)) t ht
          _ = ∑' q, ENNReal.ofReal (C * t ^ (-(m : ℝ))) *
                ENNReal.ofReal (gZ c t (μ.restrict (cube j q))) := by
              congr 1; ext q
              exact ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (C * t ^ (-(m : ℝ))) *
                ∑' q, ENNReal.ofReal (gZ c t (μ.restrict (cube j q))) :=
              ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal (C * t ^ (-(m : ℝ))) * ENNReal.ofReal (gZ c t μ) := by
              gcongr; exact tsum_gZ_restrict_cube_le c t hc ht μ j
          _ ≤ ENNReal.ofReal (C * t ^ (-(m : ℝ))) * ENNReal.ofReal (Cg * t ^ d) := by
              gcongr; exact hgZ t ht
          _ = ENNReal.ofReal ((C * Cg) * (2 : ℝ) ^ (-(i : ℝ) * (d - m))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have ht_eq : t = (2 : ℝ) ^ (-(i : ℝ)) := by
                rw [show t = (2 : ℝ)⁻¹ ^ i from rfl, inv_pow, ← Real.rpow_natCast,
                  ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              have hpow : t ^ (-(m : ℝ)) * t ^ d = (2 : ℝ) ^ (-(i : ℝ) * (d - m)) := by
                rw [← Real.rpow_add ht, ht_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                congr 1; ring
              calc C * t ^ (-(m : ℝ)) * (Cg * t ^ d)
                  = (C * Cg) * (t ^ (-(m : ℝ)) * t ^ d) := by ring
                _ = (C * Cg) * (2 : ℝ) ^ (-(i : ℝ) * (d - m)) := by rw [hpow]
      calc ∫⁻ A in box k m b, term i j A
          = ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * (d - m - ε₀))) *
              ∫⁻ A in box k m b,
                ∑' q, ENNReal.ofReal (SE M t ((μ.restrict (cube j q)).map (PA A))) :=
            lintegral_const_mul _ (measurable_ennreal_tsum fun q ↦
              measurable_ofReal_SE M t (μ.restrict (cube j q)))
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * (d - m - ε₀))) *
              ENNReal.ofReal ((C * Cg) * (2 : ℝ) ^ (-(i : ℝ) * (d - m))) := by gcongr
        _ = ENNReal.ofReal ((C * Cg) * (2 : ℝ) ^ (-(i : ℝ) * ε₀)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hexp : (2 : ℝ) ^ ((i : ℝ) * (d - m - ε₀)) *
                (2 : ℝ) ^ (-(i : ℝ) * (d - m)) = (2 : ℝ) ^ (-(i : ℝ) * ε₀) := by
              rw [← Real.rpow_add zero_lt_two]; congr 1; ring
            calc (2 : ℝ) ^ ((i : ℝ) * (d - m - ε₀)) *
                    ((C * Cg) * (2 : ℝ) ^ (-(i : ℝ) * (d - m)))
                = (C * Cg) * ((2 : ℝ) ^ ((i : ℝ) * (d - m - ε₀)) *
                    (2 : ℝ) ^ (-(i : ℝ) * (d - m))) := by ring
              _ = (C * Cg) * (2 : ℝ) ^ (-(i : ℝ) * ε₀) := by rw [hexp]
    set δ : ℝ := ε₀ * Real.log 2 / 2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hδ : 0 < δ := by positivity
    set K : ℝ := Real.exp (2 * δ) * (δ / (((1 : ℕ) : ℝ) + 1))⁻¹ ^ 1
    have hK : 0 ≤ K := by positivity
    have hS_lt_top : ∫⁻ A in box k m b, S A < ⊤ := by
      have hstep : ∫⁻ A in box k m b, S A ≤
          ENNReal.ofReal (C * Cg * K) * ENNReal.ofReal ((1 - Real.exp (-δ))⁻¹) := by
        calc ∫⁻ A in box k m b, S A
            = ∑' i : ℕ, ∫⁻ A in box k m b, ∑ j ∈ Finset.range (i + 1), term i j A :=
              lintegral_tsum fun i ↦
                (Finset.measurable_sum (Finset.range (i + 1)) fun j _ ↦
                  hterm_meas i j).aemeasurable
          _ = ∑' i : ℕ, ∑ j ∈ Finset.range (i + 1), ∫⁻ A in box k m b, term i j A := by
              congr 1; ext i
              exact lintegral_sum_finset (Finset.range (i + 1)) fun j _ ↦ hterm_meas i j
          _ ≤ ∑' i : ℕ, ∑ _j ∈ Finset.range (i + 1),
                ENNReal.ofReal ((C * Cg) * (2 : ℝ) ^ (-(i : ℝ) * ε₀)) :=
              ENNReal.tsum_le_tsum fun i ↦ Finset.sum_le_sum fun j _ ↦ hterm_int i j
          _ ≤ ∑' i : ℕ, ENNReal.ofReal (C * Cg * K) *
                ENNReal.ofReal (Real.exp (-δ * (i : ℝ))) := by
              refine ENNReal.tsum_le_tsum fun i ↦ ?_
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have h2i : (2 : ℝ) ^ (-(i : ℝ) * ε₀) =
                  Real.exp (2 * δ) * Real.exp (-(2 * δ) * ((i : ℝ) + 1)) := by
                rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]
                congr 1; simp only [δ]; ring
              have hdom : ((i : ℝ) + 1) ^ 1 * Real.exp (-(2 * δ) * ((i : ℝ) + 1)) ≤
                  (δ / (((1 : ℕ) : ℝ) + 1))⁻¹ ^ 1 * Real.exp (-δ * (i : ℝ)) := by
                calc ((i : ℝ) + 1) ^ 1 * Real.exp (-(2 * δ) * ((i : ℝ) + 1))
                    ≤ (δ / (((1 : ℕ) : ℝ) + 1))⁻¹ ^ 1 * Real.exp (-δ * ((i : ℝ) + 1)) :=
                      pow_mul_exp_neg_le hδ 1 (by positivity)
                  _ ≤ (δ / (((1 : ℕ) : ℝ) + 1))⁻¹ ^ 1 * Real.exp (-δ * (i : ℝ)) := by
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      exact Real.exp_le_exp.mpr (by linarith)
              have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; rfl
              rw [hcast, h2i]
              calc ((i : ℝ) + 1) *
                      (C * Cg * (Real.exp (2 * δ) * Real.exp (-(2 * δ) * ((i : ℝ) + 1))))
                  = C * Cg * Real.exp (2 * δ) *
                      (((i : ℝ) + 1) ^ 1 * Real.exp (-(2 * δ) * ((i : ℝ) + 1))) := by ring
                _ ≤ C * Cg * Real.exp (2 * δ) *
                      ((δ / (((1 : ℕ) : ℝ) + 1))⁻¹ ^ 1 * Real.exp (-δ * (i : ℝ))) :=
                    mul_le_mul_of_nonneg_left hdom (by positivity)
                _ = C * Cg * K * Real.exp (-δ * (i : ℝ)) := by simp only [K]; ring
          _ = ENNReal.ofReal (C * Cg * K) *
                ∑' i : ℕ, ENNReal.ofReal (Real.exp (-δ * (i : ℝ))) :=
              ENNReal.tsum_mul_left
          _ = ENNReal.ofReal (C * Cg * K) * ENNReal.ofReal ((1 - Real.exp (-δ))⁻¹) := by
              rw [tsum_ofReal_exp_neg hδ]
      exact hstep.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    filter_upwards [ae_lt_top hS_meas hS_lt_top.ne] with A hSA
    refine ⟨(S A).toReal, ENNReal.toReal_nonneg, fun i j hji ↦ ?_⟩
    have hterm_le : term i j A ≤ ENNReal.ofReal (S A).toReal := by
      rw [ENNReal.ofReal_toReal hSA.ne]
      let f_j : ℕ → ℝ≥0∞ := fun j' ↦ term i j' A
      let g_i : ℕ → ℝ≥0∞ := fun i' ↦ ∑ j' ∈ Finset.range (i' + 1), term i' j' A
      calc term i j A
          = f_j j := rfl
        _ ≤ ∑ j' ∈ Finset.range (i + 1), f_j j' :=
            Finset.single_le_sum (fun _ _ ↦ zero_le)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hji))
        _ = g_i i := rfl
        _ ≤ ∑' i' : ℕ, g_i i' := ENNReal.le_tsum i
        _ = S A := rfl
    have hcancel : ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (d - m - ε₀))) *
        ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * (d - m - ε₀))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add zero_lt_two]
      have : -(i : ℝ) * (d - m - ε₀) + (i : ℝ) * (d - m - ε₀) = 0 := by ring
      rw [this, Real.rpow_zero, ENNReal.ofReal_one]
    calc ∑' q, ENNReal.ofReal
            (SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube j q)).map (PA A)))
        = 1 * ∑' q, ENNReal.ofReal
            (SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube j q)).map (PA A))) := (one_mul _).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (d - m - ε₀))) * term i j A := by
          rw [← hcancel, mul_assoc]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (d - m - ε₀))) *
            ENNReal.ofReal (S A).toReal := by gcongr
      _ = ENNReal.ofReal ((S A).toReal * (2 : ℝ) ^ (-(i : ℝ) * (d - m - ε₀))) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hB : ∀ B : ℕ, ∀ᵐ A : Mat k m,
      A ∈ box k m ((B : ℝ) + 1) →
        ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : ℕ, j ≤ i →
          ∑' q, ENNReal.ofReal
              (SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube j q)).map (PA A))) ≤
            ENNReal.ofReal (C * (2 : ℝ) ^ (-(i : ℝ) * (d - m - ((l : ℝ) + 1)⁻¹))) := by
    intro B
    rw [← ae_restrict_iff' (measurableSet_box ((B : ℝ) + 1))]
    exact ae_all_iff.mpr (hBl B)
  filter_upwards [ae_all_iff.mpr hB] with A hA ε hε
  set M_A : ℝ := ∑ i : Fin m, ∑ j : Fin k, |A i j|
  have hA_box : A ∈ box k m ((⌈M_A⌉₊ : ℝ) + 1) := by
    intro i j
    have h1 : |A i j| ≤ ∑ j' : Fin k, |A i j'| := by
      let g : Fin k → ℝ := fun j' ↦ |A i j'|
      change g j ≤ ∑ j' : Fin k, g j'
      exact Finset.single_le_sum (fun j' _ ↦ abs_nonneg (A i j')) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin k, |A i j'| ≤ M_A := by
      let g : Fin m → ℝ := fun i' ↦ ∑ j' : Fin k, |A i' j'|
      change g i ≤ ∑ i' : Fin m, g i'
      exact Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (A i' j'))
        (Finset.mem_univ i)
    linarith [Nat.le_ceil M_A]
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
  rw [one_div] at hl
  obtain ⟨C, hC0, hCbound⟩ := hA ⌈M_A⌉₊ hA_box l
  refine ⟨C, fun i j hji ↦ (hCbound i j hji).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC0
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  nlinarith

end KPlane
