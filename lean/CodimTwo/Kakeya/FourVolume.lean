-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.SlabDefs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace CodimTwo.Kakeya

open KPlane CodimTwo

/-!
# Standalone 6D 4-volume inverse 0.994-moment lemma (`kakang_inverse_moment`)

Proves this paper (version 3) §15.1 / §8.1: for a finite measure `σ` on `Z 4 2 = ℝ⁴ × ℝ²` supported in
`closedBall 0 R` (`R ≥ 1`) satisfying `HasBallBound σ s C_ball` with `3.498 ≤ s < 3.5`,
`∫⁻ x, ∫⁻ q, ENNReal.ofReal ((max (vol4 x q) (r0 ^ 4)) ^ (-(0.994 : ℝ))) ∂σ⁴ ∂σ ≤ C * σ(univ)`.
-/

/-! ### Section 1: `invPow` and Euclidean ball-bound utilities -/

private def invPow (η v : ℝ) : ℝ≥0∞ :=
  if v ≤ 0 then ⊤ else ENNReal.ofReal (v ^ (-η))

private lemma invPow_of_pos {η v : ℝ} (hv : 0 < v) :
    invPow η v = ENNReal.ofReal (v ^ (-η)) := by
  simp [invPow, not_le.mpr hv]

private lemma invPow_of_nonpos {η v : ℝ} (hv : v ≤ 0) :
    invPow η v = ⊤ := by
  simp [invPow, hv]

private lemma invPow_antitone {η : ℝ} (hη : 0 ≤ η) {v w : ℝ} (hvw : v ≤ w) :
    invPow η w ≤ invPow η v := by
  by_cases hv : v ≤ 0
  · simp [invPow, hv]
  · push Not at hv
    have hw : 0 < w := lt_of_lt_of_le hv hvw
    rw [invPow_of_pos hv, invPow_of_pos hw]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hv hvw (neg_nonpos.mpr hη))

private lemma invPow_mul {η : ℝ} {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    invPow η (v * w) = invPow η v * invPow η w := by
  rcases eq_or_lt_of_le hv with rfl | hv'
  · rw [zero_mul, invPow_of_nonpos le_rfl]
    rcases eq_or_lt_of_le hw with rfl | hw'
    · simp [invPow_of_nonpos le_rfl]
    · rw [invPow_of_pos hw', ENNReal.top_mul]
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hw' _)).ne'
  · rcases eq_or_lt_of_le hw with rfl | hw'
    · rw [mul_zero, invPow_of_nonpos le_rfl, invPow_of_pos hv',
        ENNReal.mul_top]
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hv' _)).ne'
    · rw [invPow_of_pos (mul_pos hv' hw'), invPow_of_pos hv', invPow_of_pos hw',
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hv'.le _), Real.mul_rpow hv'.le hw'.le]

private lemma ofReal_max_rpow_le_invPow {η v δ : ℝ} (hη : 0 ≤ η) :
    ENNReal.ofReal ((max v δ) ^ (-η)) ≤ invPow η v := by
  by_cases hv : v ≤ 0
  · simp [invPow, hv]
  · push Not at hv
    rw [invPow_of_pos hv]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hv (le_max_left v δ) (neg_nonpos.mpr hη))

private lemma measurable_invPow (η : ℝ) : Measurable (invPow η) := by
  unfold invPow
  exact Measurable.ite measurableSet_Iic measurable_const
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-η)))

private lemma norm_charFun_le_toReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (ξ : E) :
    ‖charFun μ ξ‖ ≤ (μ univ).toReal := by
  rw [charFun_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h1 : ∀ x : E, ‖Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)‖ = 1 := fun x =>
    Complex.norm_exp_ofReal_mul_I _
  simp_rw [h1, integral_const, smul_eq_mul, mul_one, Measure.real_def]
  exact le_rfl

/-- Uniform ball-growth condition on `E n` for radii `0 < r ≤ 1`. -/
private def HasBallBoundE {n : ℕ} (μ : Measure (E n)) (d K : ℝ) : Prop :=
  ∀ (x : E n) (r : ℝ), 0 < r → r ≤ 1 →
    μ (Metric.closedBall x r) ≤ ENNReal.ofReal (K * r ^ d)

private def ballCoverCount (n : ℕ) (R : ℝ) : ℕ :=
  (2 * (Nat.ceil (R * (n + 1 : ℝ)) + 1) + 1) ^ n

private lemma ballCoverCount_pos (n : ℕ) (R : ℝ) : 0 < ballCoverCount n R := by
  unfold ballCoverCount; positivity

private lemma hasBallBoundE_univ_le_const {n : ℕ} {R d K : ℝ} (_hR : 1 ≤ R) (_hK : 0 ≤ K)
    {μ : Measure (E n)} (hsupp : μ (Metric.closedBall (0 : E n) R)ᶜ = 0)
    (hbb : HasBallBoundE μ d K) :
    μ univ ≤ ENNReal.ofReal ((ballCoverCount n R : ℝ) * K) := by
  set M : ℕ := Nat.ceil (R * (n + 1 : ℝ)) + 1
  let center : (Fin n → Fin (2 * M + 1)) → E n := fun f =>
    WithLp.toLp 2 fun i => ((f i : ℤ) - (M : ℤ) : ℝ) / ((n + 1 : ℝ))
  have hcov : Metric.closedBall (0 : E n) R ⊆
      ⋃ f : Fin n → Fin (2 * M + 1), Metric.closedBall (center f) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hcoord : ∀ i : Fin n, |x i| ≤ R := fun i =>
      (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans hx
    have hidx : ∀ i : Fin n, ∃ k : Fin (2 * M + 1),
        |(x i) - (((k : ℤ) - (M : ℤ) : ℝ) / (n + 1 : ℝ))| ≤ 1 / (n + 1 : ℝ) := by
      intro i
      set y : ℝ := (n + 1 : ℝ) * x i
      set z : ℤ := ⌊y⌋
      have hz_abs : |y| ≤ (M : ℝ) - 1 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
        have h1 : R * (n + 1 : ℝ) ≤ (Nat.ceil (R * (n + 1 : ℝ)) : ℝ) := Nat.le_ceil _
        have h2 : (n + 1 : ℝ) * |x i| ≤ R * (n + 1 : ℝ) := by nlinarith [hcoord i]
        have hM_cast : (M : ℝ) = (Nat.ceil (R * (n + 1 : ℝ)) : ℝ) + 1 := by simp [M]
        linarith
      have hz_lo : -(M : ℤ) ≤ z := by
        have h1 : -((M : ℝ) - 1) ≤ y := (abs_le.mp hz_abs).1
        exact Int.le_floor.mpr (by push_cast; linarith)
      have hz_hi : z ≤ (M : ℤ) := by
        have h1 : y ≤ (M : ℝ) - 1 := (abs_le.mp hz_abs).2
        have h2 : y < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
        have h3 : z < (M : ℤ) + 1 := Int.floor_lt.mpr (by exact_mod_cast h2)
        omega
      have hkn : 0 ≤ z + (M : ℤ) ∧ z + (M : ℤ) < (2 * M + 1 : ℤ) := by omega
      refine ⟨⟨(z + (M : ℤ)).toNat, by omega⟩, ?_⟩
      have hk_eq : ((((z + (M : ℤ)).toNat : ℤ) - (M : ℤ)) : ℝ) = (z : ℝ) := by
        have : ((z + (M : ℤ)).toNat : ℤ) = z + (M : ℤ) := Int.toNat_of_nonneg hkn.1
        rw [this]; push_cast; ring
      simp only [hk_eq]
      have hfl1 : (z : ℝ) ≤ y := Int.floor_le y
      have hfl2 : y < (z : ℝ) + 1 := Int.lt_floor_add_one y
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hmul_sub : (n + 1 : ℝ) * (x i - (z : ℝ) / (n + 1 : ℝ)) = y - (z : ℝ) := by
        field_simp [hpos.ne']; ring
      rw [abs_le]
      constructor
      · have h0 : -(1 : ℝ) ≤ y - (z : ℝ) := by linarith
        rw [← hmul_sub] at h0
        have h1 := (div_le_iff₀' hpos).mpr h0
        rw [neg_div] at h1
        exact h1
      · have h0 : y - (z : ℝ) ≤ 1 := by linarith
        rw [← hmul_sub] at h0
        exact (le_div_iff₀' hpos).mpr h0
    choose f hf using hidx
    refine Set.mem_iUnion.mpr ⟨f, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    calc ∑ i : Fin n, ‖(x - center f) i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 / ((n + 1 : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
      _ = (n : ℝ) * (1 / ((n + 1 : ℝ))) ^ 2 := by simp
      _ ≤ 1 := by
          have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
          rw [one_div, inv_pow, mul_inv_le_iff₀ (sq_pos_of_pos hpos)]
          nlinarith
  have huniv : μ univ = μ (Metric.closedBall (0 : E n) R) := by
    rw [← measure_add_measure_compl measurableSet_closedBall, hsupp, add_zero]
  rw [huniv]
  calc μ (Metric.closedBall (0 : E n) R)
      ≤ μ (⋃ f, Metric.closedBall (center f) 1) := measure_mono hcov
    _ ≤ ∑ f : Fin n → Fin (2 * M + 1), μ (Metric.closedBall (center f) 1) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _f : Fin n → Fin (2 * M + 1), ENNReal.ofReal (K * (1 : ℝ) ^ d) :=
        Finset.sum_le_sum fun f _ => hbb (center f) 1 zero_lt_one le_rfl
    _ = ((Fintype.card (Fin n → Fin (2 * M + 1))) : ℝ≥0∞) * ENNReal.ofReal K := by
        simp [Real.one_rpow]
    _ = ENNReal.ofReal ((ballCoverCount n R : ℝ) * K) := by
        have hcard : Fintype.card (Fin n → Fin (2 * M + 1)) = ballCoverCount n R := by
          simp [ballCoverCount, M]
        rw [hcard, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private lemma hasBallBoundE_all_r {n : ℕ} {R d K : ℝ} (hR : 1 ≤ R) (hd : 0 ≤ d) (hK : 0 ≤ K)
    {μ : Measure (E n)} (hsupp : μ (Metric.closedBall (0 : E n) R)ᶜ = 0)
    (hbb : HasBallBoundE μ d K) (x : E n) {r : ℝ} (hr : 0 < r) :
    μ (Metric.closedBall x r) ≤ ENNReal.ofReal ((ballCoverCount n R : ℝ) * K * r ^ d) := by
  have hN1 : (1 : ℝ) ≤ (ballCoverCount n R : ℝ) := by
    exact_mod_cast ballCoverCount_pos n R
  by_cases hr1 : r ≤ 1
  · refine (hbb x r hr hr1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hrp : 0 ≤ r ^ d := Real.rpow_nonneg hr.le d
    nlinarith [mul_nonneg hK hrp]
  · push Not at hr1
    have hrp : 1 ≤ r ^ d := Real.one_le_rpow hr1.le hd
    calc μ (Metric.closedBall x r)
        ≤ μ univ := measure_mono (Set.subset_univ _)
      _ ≤ ENNReal.ofReal ((ballCoverCount n R : ℝ) * K) :=
          hasBallBoundE_univ_le_const hR hK hsupp hbb
      _ ≤ ENNReal.ofReal ((ballCoverCount n R : ℝ) * K * r ^ d) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hNK : 0 ≤ (ballCoverCount n R : ℝ) * K := by positivity
          nlinarith

private lemma lintegral_invPow_norm_le {n : ℕ} {R d K η : ℝ}
    (hR : 1 ≤ R) (hK : 0 < K) (hη : 0 < η) (hηd : η < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (E n)) [IsFiniteMeasure μ],
      μ (Metric.closedBall (0 : E n) R)ᶜ = 0 →
      HasBallBoundE μ d K →
      ∀ x : E n, ∫⁻ y, invPow η ‖y - x‖ ∂μ ≤ ENNReal.ofReal C := by
  set r0 : ℝ := 2 ^ (-(d - η))
  have hr0_pos : 0 < r0 := by positivity
  have hr0_lt : r0 < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C : ℝ := (ballCoverCount n R : ℝ) * K + 2 ^ η * K * (1 - r0)⁻¹
  refine ⟨C, by positivity, fun μ _ hsupp hbb x => ?_⟩
  have hzero : μ {x} = 0 := by
    have hle : ∀ k : ℕ, μ {x} ≤ ENNReal.ofReal (K * ((2 : ℝ)⁻¹ ^ k) ^ d) := fun k =>
      (measure_mono (by
        intro y hy; simp only [mem_singleton_iff] at hy; subst hy
        simp [Metric.mem_closedBall])).trans
        (hbb x ((2 : ℝ)⁻¹ ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (K * ((2 : ℝ)⁻¹ ^ k) ^ d)) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹ ^ k) ^ d) atTop (nhds 0) := by
        have : (fun k : ℕ => ((2 : ℝ)⁻¹ ^ k) ^ d) = fun k : ℕ => ((2 : ℝ)⁻¹ ^ d) ^ k := by
          ext k; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
        rw [this]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_lt_one (by norm_num) (by norm_num) (hη.trans hηd))
      simpa using h1.const_mul K
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le
  let S_hi : Set (E n) := {y | 1 < ‖y - x‖}
  let S_sh : ℕ → Set (E n) := fun k => {y | (2 : ℝ)⁻¹ ^ (k + 1) < ‖y - x‖ ∧ ‖y - x‖ ≤ (2 : ℝ)⁻¹ ^ k}
  have hcov : univ ⊆ {x} ∪ S_hi ∪ ⋃ k : ℕ, S_sh k := by
    intro y _
    by_cases hyx : y = x
    · exact Or.inl (Or.inl hyx)
    · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      by_cases h1 : 1 < ‖y - x‖
      · exact Or.inl (Or.inr h1)
      · push Not at h1
        right
        have hlt : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < ‖y - x‖ := by
          have ht : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) atTop (nhds 0) := by
            have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
            exact this.comp (tendsto_add_atTop_nat 1)
          exact ((tendsto_order.mp ht).2 ‖y - x‖ hpos).exists
        set k := Nat.find hlt
        refine mem_iUnion.mpr ⟨k, Nat.find_spec hlt, ?_⟩
        by_cases hk0 : k = 0
        · simpa [hk0] using h1
        · have hprev := Nat.find_min hlt (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
          push Not at hprev
          have hk_eq : Nat.find hlt - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
          rwa [hk_eq] at hprev
  have hle_sum : ∫⁻ y, invPow η ‖y - x‖ ∂μ ≤
      ∫⁻ y in S_hi, invPow η ‖y - x‖ ∂μ + ∑' k : ℕ, ∫⁻ y in S_sh k, invPow η ‖y - x‖ ∂μ := by
    calc ∫⁻ y, invPow η ‖y - x‖ ∂μ
        = ∫⁻ y in univ, invPow η ‖y - x‖ ∂μ := (Measure.restrict_univ (μ := μ)).symm ▸ rfl
      _ ≤ ∫⁻ y in ({x} ∪ S_hi ∪ ⋃ k, S_sh k), invPow η ‖y - x‖ ∂μ :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ y in ({x} ∪ S_hi), invPow η ‖y - x‖ ∂μ) +
            ∫⁻ y in ⋃ k, S_sh k, invPow η ‖y - x‖ ∂μ := lintegral_union_le _ _ _
      _ ≤ ((∫⁻ y in {x}, invPow η ‖y - x‖ ∂μ) + ∫⁻ y in S_hi, invPow η ‖y - x‖ ∂μ) +
            ∑' k, ∫⁻ y in S_sh k, invPow η ‖y - x‖ ∂μ :=
          add_le_add (lintegral_union_le _ _ _) (lintegral_iUnion_le _ _)
      _ = ∫⁻ y in S_hi, invPow η ‖y - x‖ ∂μ + ∑' k, ∫⁻ y in S_sh k, invPow η ‖y - x‖ ∂μ := by
          rw [setLIntegral_measure_zero _ _ hzero, zero_add]
  have hhi : ∫⁻ y in S_hi, invPow η ‖y - x‖ ∂μ ≤ ENNReal.ofReal ((ballCoverCount n R : ℝ) * K) := by
    calc ∫⁻ y in S_hi, invPow η ‖y - x‖ ∂μ
        ≤ ∫⁻ _y in S_hi, 1 ∂μ := by
          refine setLIntegral_mono'
            (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet
            fun y hy => ?_
          calc invPow η ‖y - x‖ ≤ invPow η 1 := invPow_antitone hη.le hy.le
            _ = 1 := by simp [invPow_of_pos zero_lt_one]
      _ = μ S_hi := by simp
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ ≤ ENNReal.ofReal ((ballCoverCount n R : ℝ) * K) :=
          hasBallBoundE_univ_le_const hR hK.le hsupp hbb
  have hsh : ∀ k : ℕ, ∫⁻ y in S_sh k, invPow η ‖y - x‖ ∂μ ≤
      ENNReal.ofReal (2 ^ η * K * r0 ^ k) := by
    intro k
    have hmeas_sh : MeasurableSet (S_sh k) :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet.inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
    have hpt : ∀ y ∈ S_sh k, invPow η ‖y - x‖ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-η)) := by
      intro y hy
      calc invPow η ‖y - x‖ ≤ invPow η ((2 : ℝ)⁻¹ ^ (k + 1)) := invPow_antitone hη.le hy.1.le
        _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-η)) := invPow_of_pos (by positivity)
    have hsub : S_sh k ⊆ Metric.closedBall x ((2 : ℝ)⁻¹ ^ k) := fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hy.2
    calc ∫⁻ y in S_sh k, invPow η ‖y - x‖ ∂μ
        ≤ ∫⁻ _y in S_sh k, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-η)) ∂μ :=
          setLIntegral_mono' hmeas_sh hpt
      _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-η)) * μ (S_sh k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-η)) *
            ENNReal.ofReal (K * ((2 : ℝ)⁻¹ ^ k) ^ d) := by
          gcongr
          exact (measure_mono hsub).trans
            (hbb x ((2 : ℝ)⁻¹ ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
      _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-η) * (K * ((2 : ℝ)⁻¹ ^ k) ^ d)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      _ = ENNReal.ofReal (2 ^ η * K * r0 ^ k) := by
          congr 1
          have h1 : ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-η) = (2 : ℝ) ^ η * (2 : ℝ) ^ ((k : ℝ) * η) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            push_cast
            rw [← Real.rpow_add (by norm_num)]
            congr 1; ring
          have h2 : ((2 : ℝ)⁻¹ ^ k) ^ d = (2 : ℝ) ^ (-((k : ℝ) * d)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
          have h3 : r0 ^ k = (2 : ℝ) ^ (-((k : ℝ) * (d - η))) := by
            dsimp only [r0]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [h1, h2, h3]
          calc (2 : ℝ) ^ η * (2 : ℝ) ^ ((k : ℝ) * η) * (K * (2 : ℝ) ^ (-((k : ℝ) * d)))
              = (2 : ℝ) ^ η * K * ((2 : ℝ) ^ ((k : ℝ) * η) * (2 : ℝ) ^ (-((k : ℝ) * d))) := by ring
            _ = (2 : ℝ) ^ η * K * (2 : ℝ) ^ (-((k : ℝ) * (d - η))) := by
                rw [← Real.rpow_add (by norm_num)]; congr 2; ring
  have hsum : ∑' k : ℕ, ∫⁻ y in S_sh k, invPow η ‖y - x‖ ∂μ ≤
      ENNReal.ofReal (2 ^ η * K * (1 - r0)⁻¹) := by
    calc ∑' k : ℕ, ∫⁻ y in S_sh k, invPow η ‖y - x‖ ∂μ
        ≤ ∑' k : ℕ, ENNReal.ofReal (2 ^ η * K * r0 ^ k) := tsum_le_tsum hsh
      _ = ENNReal.ofReal (∑' k : ℕ, 2 ^ η * K * r0 ^ k) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one hr0_pos.le hr0_lt).mul_left _)]
      _ = ENNReal.ofReal (2 ^ η * K * (1 - r0)⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0_pos.le hr0_lt]
  calc ∫⁻ y, invPow η ‖y - x‖ ∂μ
      ≤ ∫⁻ y in S_hi, invPow η ‖y - x‖ ∂μ + ∑' k, ∫⁻ y in S_sh k, invPow η ‖y - x‖ ∂μ := hle_sum
    _ ≤ ENNReal.ofReal ((ballCoverCount n R : ℝ) * K) +
          ENNReal.ofReal (2 ^ η * K * (1 - r0)⁻¹) := add_le_add hhi hsum
    _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

private lemma summable_exp_sq_mul_rpow (d : ℝ) (hd : 0 ≤ d) :
    Summable fun m : ℕ => Real.exp (-(m : ℝ) ^ 2 / 2) * ((m : ℝ) + 1) ^ d := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le he1).mul_left
      (Real.exp ((d + 1) ^ 2 / 2)))
  have h1 : ((m : ℝ) + 1) ^ d ≤ Real.exp (d * (m : ℝ)) := by
    calc ((m : ℝ) + 1) ^ d
        ≤ (Real.exp (m : ℝ)) ^ d :=
          Real.rpow_le_rpow (by positivity) (Real.add_one_le_exp (m : ℝ)) hd
      _ = Real.exp (d * (m : ℝ)) := by rw [← Real.exp_mul, mul_comm]
  have h2 : Real.exp (-(m : ℝ) ^ 2 / 2) * Real.exp (d * (m : ℝ)) ≤
      Real.exp ((d + 1) ^ 2 / 2) * (Real.exp (-1)) ^ m := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg ((m : ℝ) - (d + 1))]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h2

private lemma gE_le_of_ballBound {R d K : ℝ} (hR : 1 ≤ R) (hd : 0 < d) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (E 2)) [IsFiniteMeasure μ],
      μ (Metric.closedBall (0 : E 2) R)ᶜ = 0 →
      HasBallBoundE μ d K →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        gE t μ μ ≤ C * t ^ d * (μ univ).toReal := by
  have hsum := summable_exp_sq_mul_rpow d hd.le
  set S : ℝ := ∑' m : ℕ, Real.exp (-(m : ℝ) ^ 2 / 2) * ((m : ℝ) + 1) ^ d
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.exp (-((0 : ℕ) : ℝ) ^ 2 / 2) * (((0 : ℕ) : ℝ) + 1) ^ d)
      (hsum.le_tsum 0 (fun m _ => by positivity))
  set K' : ℝ := (ballCoverCount 2 R : ℝ) * K
  have hK'_pos : 0 < K' := by
    have : 0 < (ballCoverCount 2 R : ℝ) := by exact_mod_cast ballCoverCount_pos 2 R
    positivity
  refine ⟨K' * S, by positivity, fun μ _ hsupp hbb t ht ht1 => ?_⟩
  unfold gE
  have hinner : ∀ x : E 2, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂μ ≤ K' * S * t ^ d := by
    intro x
    have hint : Integrable (fun y : E 2 => Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        ((Real.continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)).aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ K' * S * t ^ d)]
    have hli : ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂μ ≤
        ENNReal.ofReal (K' * S * t ^ d) := by
      let A : ℕ → Set (E 2) := fun m => {y | (m : ℝ) * t ≤ ‖x - y‖ ∧ ‖x - y‖ < ((m : ℝ) + 1) * t}
      have hcov : univ ⊆ ⋃ m : ℕ, A m := by
        intro y _
        refine mem_iUnion.mpr ⟨⌊‖x - y‖ / t⌋₊, ?_, ?_⟩
        · exact (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (norm_nonneg _) ht.le))
        · exact (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (‖x - y‖ / t))
      calc ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂μ
          = ∫⁻ y in univ, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂μ := by
            rw [Measure.restrict_univ]
        _ ≤ ∫⁻ y in ⋃ m, A m, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂μ :=
            lintegral_mono_set hcov
        _ ≤ ∑' m : ℕ, ∫⁻ y in A m, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂μ :=
            lintegral_iUnion_le _ _
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (K' * (Real.exp (-(m : ℝ) ^ 2 / 2) * ((m : ℝ) + 1) ^ d) * t ^ d) := by
            refine tsum_le_tsum fun m => ?_
            have hmeasA : MeasurableSet (A m) :=
              (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet.inter
                (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
            have hpt : ∀ y ∈ A m,
                ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ≤
                ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2 / 2)) := by
              intro y hy
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
              have hsq : ((m : ℝ) * t) ^ 2 ≤ ‖x - y‖ ^ 2 :=
                pow_le_pow_left₀ (by positivity) hy.1 2
              have hdiv : (m : ℝ) ^ 2 / 2 ≤ ‖x - y‖ ^ 2 / (2 * t ^ 2) := by
                rw [div_le_div_iff₀ (by norm_num) (by positivity)]
                nlinarith
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact hdiv
            have hsub : A m ⊆ Metric.closedBall x (((m : ℝ) + 1) * t) := fun y hy => by
              rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hy.2.le
            calc ∫⁻ y in A m, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂μ
                ≤ ∫⁻ _y in A m, ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2 / 2)) ∂μ :=
                  setLIntegral_mono' hmeasA hpt
              _ = ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2 / 2)) * μ (A m) := setLIntegral_const _ _
              _ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2 / 2)) *
                    ENNReal.ofReal (K' * (((m : ℝ) + 1) * t) ^ d) := by
                  gcongr
                  exact (measure_mono hsub).trans
                    (hasBallBoundE_all_r hR hd.le hK.le hsupp hbb x (by positivity))
              _ = ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2 / 2) * (K' * (((m : ℝ) + 1) * t) ^ d)) := by
                  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
              _ = ENNReal.ofReal (K' * (Real.exp (-(m : ℝ) ^ 2 / 2) * ((m : ℝ) + 1) ^ d) * t ^ d) := by
                  congr 1; rw [Real.mul_rpow (by positivity) ht.le]; ring
        _ = ENNReal.ofReal (∑' m : ℕ, K' * (Real.exp (-(m : ℝ) ^ 2 / 2) * ((m : ℝ) + 1) ^ d) * t ^ d) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
              ((hsum.mul_left K').mul_right (t ^ d))]
        _ = ENNReal.ofReal (K' * S * t ^ d) := by
            congr 1; rw [tsum_mul_right, tsum_mul_left]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (Real.exp_pos _).le) hint.aestronglyMeasurable]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hli
  have hint_outer : Integrable (fun x : E 2 => ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂μ) μ := by
    refine (integrable_const (K' * S * t ^ d)).mono' ?_ (ae_of_all _ fun x => ?_)
    · have hcont : Continuous (fun p : E 2 × E 2 => Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))) :=
        Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _)
      exact (StronglyMeasurable.integral_prod_right hcont.stronglyMeasurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
      exact hinner x
  calc ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂μ ∂μ
      ≤ ∫ _x, K' * S * t ^ d ∂μ := integral_mono hint_outer (integrable_const _) hinner
    _ = K' * S * t ^ d * (μ univ).toReal := by
        rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]

/-! ### Section 2: Gaussian-smoothed scalar projections and planar triangle moment -/

/-- Orthogonal unit vector `(-sin φ, cos φ)` to `unitDir2 φ = (cos φ, sin φ)`. -/
private def unitDir2Perp (φ : ℝ) : E 2 :=
  WithLp.toLp 2 ![-Real.sin φ, Real.cos φ]

private lemma norm_unitDir2 (φ : ℝ) : ‖unitDir2 φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [unitDir2, Real.cos_sq_add_sin_sq]

private lemma norm_unitDir2Perp (φ : ℝ) : ‖unitDir2Perp φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [unitDir2Perp, Real.sin_sq_add_cos_sq]

private lemma inner_unitDir2_perp (φ : ℝ) : inner ℝ (unitDir2 φ) (unitDir2Perp φ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [unitDir2, unitDir2Perp]; ring

private lemma decomp_unitDir2 (φ : ℝ) (x : E 2) :
    x = inner ℝ (unitDir2 φ) x • unitDir2 φ + inner ℝ (unitDir2Perp φ) x • unitDir2Perp φ := by
  ext i
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i
  · simp [unitDir2, unitDir2Perp]
    linear_combination -x.ofLp 0 * Real.cos_sq_add_sin_sq φ
  · simp [unitDir2, unitDir2Perp]
    linear_combination -x.ofLp 1 * Real.cos_sq_add_sin_sq φ

/-- 1D normalized Gaussian kernel `(√(2π) r)⁻¹ exp(-(p - u)² / (2 r²))`. -/
private def gauss1DKernel (r p u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * r)⁻¹ * Real.exp (-(p - u) ^ 2 / (2 * r ^ 2))

private lemma gauss1DKernel_nonneg {r : ℝ} (hr : 0 < r) (p u : ℝ) : 0 ≤ gauss1DKernel r p u := by
  unfold gauss1DKernel; positivity

private lemma continuous_gauss1DKernel_comp {α : Type*} [TopologicalSpace α]
    (r φ : ℝ) {fx : α → E 2} {fu : α → ℝ} (hfx : Continuous fx) (hfu : Continuous fu) :
    Continuous (fun a : α => gauss1DKernel r (inner ℝ (unitDir2 φ) (fx a)) (fu a)) := by
  unfold gauss1DKernel
  exact continuous_const.mul (Real.continuous_exp.comp
    ((((continuous_const.inner hfx).sub hfu).pow 2).neg.div_const _))

private lemma continuous_gauss1DKernel (r φ : ℝ) :
    Continuous (fun q : E 2 × ℝ => gauss1DKernel r (inner ℝ (unitDir2 φ) q.1) q.2) :=
  continuous_gauss1DKernel_comp r φ continuous_fst continuous_snd

private lemma integrable_gauss1DKernel_u {r : ℝ} (hr : 0 < r) (p : ℝ) :
    Integrable (fun u : ℝ => gauss1DKernel r p u) volume := by
  unfold gauss1DKernel
  have h1 : Integrable (fun u : ℝ => Real.exp (-(1 / (2 * r ^ 2)) * (u - p) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * r ^ 2))).comp_sub_right p
  refine (h1.const_mul ((Real.sqrt (2 * Real.pi) * r)⁻¹)).congr (ae_of_all _ fun u => ?_)
  ring_nf

private lemma lintegral_gauss1DKernel_u {r : ℝ} (hr : 0 < r) (p : ℝ) :
    ∫⁻ u : ℝ, ENNReal.ofReal (gauss1DKernel r p u) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gauss1DKernel_u hr p)
    (ae_of_all _ fun u => gauss1DKernel_nonneg hr p u)]
  have hev : ∫ u : ℝ, gauss1DKernel r p u = 1 := by
    unfold gauss1DKernel
    have hrew : (fun u : ℝ => Real.exp (-(p - u) ^ 2 / (2 * r ^ 2))) =
        fun u : ℝ => Real.exp (-(2 * r ^ 2)⁻¹ * (u - p) ^ 2) := by
      ext u; congr 1; ring
    rw [integral_const_mul, hrew,
      integral_sub_right_eq_self (fun v : ℝ => Real.exp (-(2 * r ^ 2)⁻¹ * v ^ 2)) p,
      integral_gaussian ((2 * r ^ 2)⁻¹)]
    rw [div_inv_eq_mul, mul_comm Real.pi (2 * r ^ 2),
      show 2 * r ^ 2 * Real.pi = (2 * Real.pi) * r ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hr.le]
    exact inv_mul_cancel₀ (by positivity)
  rw [hev, ENNReal.ofReal_one]

/-- Gaussian-smoothed scalar projection density of `μ` at width `t > 0`, angle `φ`, position `u`. -/
private def gaussProj (μ : Measure (E 2)) (t φ u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * t)⁻¹ *
    ∫ x, Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2)) ∂μ

private lemma gaussProj_eq_integral_gauss1DKernel (μ : Measure (E 2)) (t φ u : ℝ) :
    gaussProj μ t φ u = ∫ x, gauss1DKernel t (inner ℝ (unitDir2 φ) x) u ∂μ := by
  unfold gaussProj gauss1DKernel; rw [integral_const_mul]

private lemma ofReal_gaussProj_eq (μ : Measure (E 2)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (φ u : ℝ) :
    ENNReal.ofReal (gaussProj μ t φ u) =
      ∫⁻ x, ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) x) u) ∂μ := by
  rw [gaussProj_eq_integral_gauss1DKernel]
  refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => gauss1DKernel_nonneg ht _ u)
  refine (integrable_const ((Real.sqrt (2 * Real.pi) * t)⁻¹)).mono'
    (continuous_gauss1DKernel_comp t φ continuous_id continuous_const).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (gauss1DKernel_nonneg ht _ u)]
  unfold gauss1DKernel
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma lintegral_gaussProj_eq (μ : Measure (E 2)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (φ : ℝ) :
    ∫⁻ u : ℝ, ENNReal.ofReal (gaussProj μ t φ u) = μ univ := by
  simp_rw [ofReal_gaussProj_eq μ ht φ]
  have hm : Measurable (Function.uncurry fun (u : ℝ) (x : E 2) =>
      ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) x) u)) :=
    (ENNReal.continuous_ofReal.comp ((continuous_gauss1DKernel t φ).comp continuous_swap)).measurable
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp [lintegral_gauss1DKernel_u ht]

private lemma gaussProj_nonneg (μ : Measure (E 2)) {t : ℝ} (ht : 0 < t) (φ u : ℝ) :
    0 ≤ gaussProj μ t φ u := by
  unfold gaussProj
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg fun _ => (Real.exp_pos _).le)

private lemma continuous_unitDir2 : Continuous unitDir2 := by
  unfold unitDir2
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

private lemma continuous_gaussProj (μ : Measure (E 2)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => gaussProj μ t p.1 p.2) := by
  unfold gaussProj
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro p
    exact (Real.continuous_exp.comp
      ((((continuous_const.inner continuous_id).sub continuous_const).pow 2).neg.div_const _)).aestronglyMeasurable
  · intro p
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  · refine ae_of_all _ fun x => ?_
    exact Real.continuous_exp.comp
      ((((continuous_unitDir2.comp continuous_fst).inner continuous_const).sub continuous_snd).pow 2 |>.neg.div_const _)

private lemma continuous_gaussProj_u (μ : Measure (E 2)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (φ : ℝ) :
    Continuous (fun u : ℝ => gaussProj μ t φ u) := by
  unfold gaussProj
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro u
    exact (Real.continuous_exp.comp
      ((((continuous_const.inner continuous_id).sub continuous_const).pow 2).neg.div_const _)).aestronglyMeasurable
  · intro u
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  · refine ae_of_all _ fun x => ?_
    exact Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).pow 2).neg.div_const _)

/-- Uniform `L^∞` bound on `gaussProj μ t φ u` for `t ∈ (0, 1]`. -/
private lemma gaussProj_le_Linf {R d K : ℝ} (hR : 1 ≤ R) (hd : 0 < d) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (E 2)) [IsFiniteMeasure μ],
      μ (Metric.closedBall (0 : E 2) R)ᶜ = 0 →
      HasBallBoundE μ d K →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ φ u : ℝ,
        gaussProj μ t φ u ≤ C * t ^ (d - 2) := by
  have hsum := summable_exp_sq_mul_rpow 0 le_rfl
  set S : ℝ := ∑' m : ℕ, Real.exp (-(m : ℝ) ^ 2 / 2)
  have hsum' : Summable fun m : ℕ => Real.exp (-(m : ℝ) ^ 2 / 2) := by
    simpa using hsum
  have hS_pos : 0 < S := lt_of_lt_of_le (Real.exp_pos _) (hsum'.le_tsum 0 fun _ _ => (Real.exp_pos _).le)
  set K' : ℝ := (ballCoverCount 2 R : ℝ) * K
  have hK'_pos : 0 < K' := by
    have : 0 < (ballCoverCount 2 R : ℝ) := by exact_mod_cast ballCoverCount_pos 2 R
    positivity
  set C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (8 * R * K' * 2 ^ d * S)
  refine ⟨C, by positivity, fun μ _ hsupp hbb t ht ht1 φ u => ?_⟩
  -- Bound the measure of any strip `{x ∈ closedBall 0 R | c ≤ ⟨e_φ, x⟩ ≤ c + t}`
  have hstrip : ∀ c : ℝ,
      μ ({x : E 2 | c ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ c + t}) ≤
      ENNReal.ofReal (4 * R * K' * 2 ^ d * t ^ (d - 1)) := by
    intro c
    set M : ℕ := Nat.ceil (2 * R / t) + 1
    let ctr : Fin M → E 2 := fun j => c • unitDir2 φ + (-R + (j : ℝ) * t) • unitDir2Perp φ
    have hcov : ({x : E 2 | c ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ c + t} ∩
        Metric.closedBall (0 : E 2) R) ⊆
        ⋃ j : Fin M, Metric.closedBall (ctr j) (2 * t) := by
      intro x ⟨⟨hc1, hc2⟩, hxR⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hxR
      set a : ℝ := inner ℝ (unitDir2 φ) x
      set b : ℝ := inner ℝ (unitDir2Perp φ) x
      have hb_abs : |b| ≤ R := by
        calc |b| = ‖inner ℝ (unitDir2Perp φ) x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖unitDir2Perp φ‖ * ‖x‖ := abs_real_inner_le_norm _ _
          _ = ‖x‖ := by rw [norm_unitDir2Perp, one_mul]
          _ ≤ R := hxR
      have hb_nonneg : 0 ≤ (b + R) / t := div_nonneg (by linarith [(abs_le.mp hb_abs).1]) ht.le
      set jn : ℕ := ⌊(b + R) / t⌋₊
      have hjn_lt : jn < M := by
        have h1 : (jn : ℝ) ≤ (b + R) / t := Nat.floor_le hb_nonneg
        have h2 : (b + R) / t ≤ 2 * R / t :=
          div_le_div_of_nonneg_right (by linarith [(abs_le.mp hb_abs).2]) ht.le
        have h3 : (jn : ℝ) ≤ (Nat.ceil (2 * R / t) : ℝ) := h1.trans (h2.trans (Nat.le_ceil _))
        have h4 : jn ≤ Nat.ceil (2 * R / t) := by exact_mod_cast h3
        omega
      refine mem_iUnion.mpr ⟨⟨jn, hjn_lt⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : x - ctr ⟨jn, hjn_lt⟩ =
          (a - c) • unitDir2 φ + (b - (-R + (jn : ℝ) * t)) • unitDir2Perp φ := by
        have hdec := decomp_unitDir2 φ x
        dsimp only [ctr]
        rw [hdec, sub_smul, sub_smul]
        abel
      rw [hdiff]
      have ha_diff : |a - c| ≤ t := by rw [abs_le]; constructor <;> linarith
      have hb_diff : |b - (-R + (jn : ℝ) * t)| ≤ t := by
        have hlo : (jn : ℝ) * t ≤ b + R := (le_div_iff₀ ht).mp (Nat.floor_le hb_nonneg)
        have hhi : b + R < ((jn : ℝ) + 1) * t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
        rw [abs_le]; constructor <;> linarith
      calc ‖(a - c) • unitDir2 φ + (b - (-R + (jn : ℝ) * t)) • unitDir2Perp φ‖
          ≤ ‖(a - c) • unitDir2 φ‖ + ‖(b - (-R + (jn : ℝ) * t)) • unitDir2Perp φ‖ := norm_add_le _ _
        _ = |a - c| * 1 + |b - (-R + (jn : ℝ) * t)| * 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              norm_unitDir2, norm_unitDir2Perp]
        _ ≤ 2 * t := by linarith
    have hM_le : (M : ℝ) ≤ 4 * R / t := by
      have hceil : (Nat.ceil (2 * R / t) : ℝ) < 2 * R / t + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1t : (1 : ℝ) ≤ R / t := (one_le_div ht).mpr (ht1.trans hR)
      have hM_cast : (M : ℝ) = (Nat.ceil (2 * R / t) : ℝ) + 1 := by simp [M]
      have h2t : (2 : ℝ) ≤ 2 * R / t := by
        have := mul_le_mul_of_nonneg_left h1t (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show 2 * (R / t) = 2 * R / t by ring]
      have h4t : 2 * R / t + 2 * R / t = 4 * R / t := by ring
      linarith
    have hsub_compl : {x : E 2 | c ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ c + t} ⊆
        ({x : E 2 | c ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ c + t} ∩
          Metric.closedBall (0 : E 2) R) ∪ (Metric.closedBall (0 : E 2) R)ᶜ := by
      intro x hx
      by_cases h : x ∈ Metric.closedBall (0 : E 2) R
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    calc μ ({x : E 2 | c ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ c + t})
        ≤ μ (({x : E 2 | c ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ c + t} ∩
            Metric.closedBall (0 : E 2) R) ∪ (Metric.closedBall (0 : E 2) R)ᶜ) :=
          measure_mono hsub_compl
      _ ≤ μ ({x : E 2 | c ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ c + t} ∩
            Metric.closedBall (0 : E 2) R) + μ (Metric.closedBall (0 : E 2) R)ᶜ :=
          measure_union_le _ _
      _ = μ ({x : E 2 | c ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ c + t} ∩
            Metric.closedBall (0 : E 2) R) := by rw [hsupp, add_zero]
      _ ≤ μ (⋃ j : Fin M, Metric.closedBall (ctr j) (2 * t)) := measure_mono hcov
      _ ≤ ∑ j : Fin M, μ (Metric.closedBall (ctr j) (2 * t)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin M, ENNReal.ofReal (K' * (2 * t) ^ d) :=
          Finset.sum_le_sum fun j _ => hasBallBoundE_all_r hR hd.le hK.le hsupp hbb (ctr j) (by positivity)
      _ = ENNReal.ofReal ((M : ℝ) * (K' * (2 * t) ^ d)) := by
          simp [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (4 * R * K' * 2 ^ d * t ^ (d - 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow (by norm_num) ht.le]
          have hpow : t ^ d / t = t ^ (d - 1) := by
            rw [Real.rpow_sub ht, Real.rpow_one]
          calc (M : ℝ) * (K' * (2 ^ d * t ^ d))
              ≤ (4 * R / t) * (K' * (2 ^ d * t ^ d)) :=
                mul_le_mul_of_nonneg_right hM_le (by positivity)
            _ = 4 * R * K' * 2 ^ d * (t ^ d / t) := by ring
            _ = 4 * R * K' * 2 ^ d * t ^ (d - 1) := by rw [hpow]
  -- Now bound the Gaussian integral by summing strips `m * t ≤ |⟨e_φ, x⟩ - u| ≤ (m + 1) * t`
  unfold gaussProj
  have hint : Integrable (fun x : E 2 => Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2))) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp (((continuous_const.inner continuous_id).sub continuous_const).pow 2 |>.neg.div_const _)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hli : ∫⁻ x, ENNReal.ofReal (Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2))) ∂μ ≤
      ENNReal.ofReal (8 * R * K' * 2 ^ d * S * t ^ (d - 1)) := by
    let B : ℕ → Set (E 2) := fun m =>
      {x | (m : ℝ) * t ≤ |inner ℝ (unitDir2 φ) x - u| ∧ |inner ℝ (unitDir2 φ) x - u| ≤ ((m : ℝ) + 1) * t}
    have hcov : univ ⊆ ⋃ m : ℕ, B m := by
      intro x _
      refine mem_iUnion.mpr ⟨⌊|inner ℝ (unitDir2 φ) x - u| / t⌋₊, ?_, ?_⟩
      · exact (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (abs_nonneg _) ht.le))
      · exact ((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)).le
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2))) ∂μ
        = ∫⁻ x in univ, ENNReal.ofReal (Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2))) ∂μ := by
          rw [Measure.restrict_univ]
      _ ≤ ∫⁻ x in ⋃ m, B m, ENNReal.ofReal (Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2))) ∂μ :=
          lintegral_mono_set hcov
      _ ≤ ∑' m : ℕ, ∫⁻ x in B m, ENNReal.ofReal (Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2))) ∂μ :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (8 * R * K' * 2 ^ d * t ^ (d - 1) * Real.exp (-(m : ℝ) ^ 2 / 2)) := by
          refine tsum_le_tsum fun m => ?_
          have hmeasB : MeasurableSet (B m) := by
            change MeasurableSet ({x : E 2 | (m : ℝ) * t ≤ |inner ℝ (unitDir2 φ) x - u|} ∩
              {x : E 2 | |inner ℝ (unitDir2 φ) x - u| ≤ ((m : ℝ) + 1) * t})
            exact (isClosed_le continuous_const (continuous_abs.comp ((continuous_const.inner continuous_id).sub continuous_const))).measurableSet.inter
              (isClosed_le (continuous_abs.comp ((continuous_const.inner continuous_id).sub continuous_const)) continuous_const).measurableSet
          have hpt : ∀ x ∈ B m,
              ENNReal.ofReal (Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2))) ≤
              ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2 / 2)) := by
            intro x hx
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hsq : ((m : ℝ) * t) ^ 2 ≤ (inner ℝ (unitDir2 φ) x - u) ^ 2 := by
              rw [← sq_abs (inner ℝ (unitDir2 φ) x - u)]
              exact pow_le_pow_left₀ (by positivity) hx.1 2
            have hdiv : (m : ℝ) ^ 2 / 2 ≤ (inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2) := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              nlinarith
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact hdiv
          have hBsub : B m ⊆
              {x | u + (m : ℝ) * t ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ u + (m : ℝ) * t + t} ∪
              {x | u - ((m : ℝ) + 1) * t ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ u - ((m : ℝ) + 1) * t + t} := by
            intro x ⟨hlo, hhi⟩
            rcases le_or_gt 0 (inner ℝ (unitDir2 φ) x - u) with h0 | h0
            · left; rw [abs_of_nonneg h0] at hlo hhi; constructor <;> linarith
            · right; rw [abs_of_neg h0] at hlo hhi; constructor <;> linarith
          have hμB : μ (B m) ≤ ENNReal.ofReal (8 * R * K' * 2 ^ d * t ^ (d - 1)) := by
            calc μ (B m)
                ≤ μ ({x | u + (m : ℝ) * t ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ u + (m : ℝ) * t + t}) +
                  μ ({x | u - ((m : ℝ) + 1) * t ≤ inner ℝ (unitDir2 φ) x ∧ inner ℝ (unitDir2 φ) x ≤ u - ((m : ℝ) + 1) * t + t}) :=
                  (measure_mono hBsub).trans (measure_union_le _ _)
              _ ≤ ENNReal.ofReal (4 * R * K' * 2 ^ d * t ^ (d - 1)) +
                  ENNReal.ofReal (4 * R * K' * 2 ^ d * t ^ (d - 1)) :=
                  add_le_add (hstrip _) (hstrip _)
              _ = ENNReal.ofReal (8 * R * K' * 2 ^ d * t ^ (d - 1)) := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
          calc ∫⁻ x in B m, ENNReal.ofReal (Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2))) ∂μ
              ≤ ∫⁻ _x in B m, ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2 / 2)) ∂μ :=
                setLIntegral_mono' hmeasB hpt
            _ = ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2 / 2)) * μ (B m) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2 / 2)) *
                  ENNReal.ofReal (8 * R * K' * 2 ^ d * t ^ (d - 1)) := by gcongr
            _ = ENNReal.ofReal (8 * R * K' * 2 ^ d * t ^ (d - 1) * Real.exp (-(m : ℝ) ^ 2 / 2)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      _ = ENNReal.ofReal (∑' m : ℕ, 8 * R * K' * 2 ^ d * t ^ (d - 1) * Real.exp (-(m : ℝ) ^ 2 / 2)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (hsum'.mul_left _)]
      _ = ENNReal.ofReal (8 * R * K' * 2 ^ d * S * t ^ (d - 1)) := by
          congr 1; rw [tsum_mul_left]; ring
  have hint_le : ∫ x, Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2)) ∂μ ≤
      8 * R * K' * 2 ^ d * S * t ^ (d - 1) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hint.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 8 * R * K' * 2 ^ d * S * t ^ (d - 1))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hli
  calc (Real.sqrt (2 * Real.pi) * t)⁻¹ * ∫ x, Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * t ^ 2)) ∂μ
      ≤ (Real.sqrt (2 * Real.pi) * t)⁻¹ * (8 * R * K' * 2 ^ d * S * t ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C * (t ^ (d - 1) / t) := by dsimp only [C]; ring
    _ = C * t ^ (d - 2) := by
        congr 1; rw [← Real.rpow_sub_one ht.ne']; congr 1; ring

/-- Exact convolution of two 1D Gaussians. -/
private lemma integral_mul_gauss1D {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p q : ℝ) :
    ∫ u : ℝ, ((Real.sqrt (2 * Real.pi) * s)⁻¹ * Real.exp (-(p - u) ^ 2 / (2 * s ^ 2))) *
      ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(q - u) ^ 2 / (2 * t ^ 2))) =
    (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
      Real.exp (-(p - q) ^ 2 / (2 * (s ^ 2 + t ^ 2))) := by
  have hst : 0 < s ^ 2 + t ^ 2 := by positivity
  set a : ℝ := (s ^ 2 + t ^ 2) / (2 * s ^ 2 * t ^ 2)
  set c : ℝ := (t ^ 2 * p + s ^ 2 * q) / (s ^ 2 + t ^ 2)
  have ha : 0 < a := by positivity
  have hsq : ∀ u : ℝ,
      -(p - u) ^ 2 / (2 * s ^ 2) + -(q - u) ^ 2 / (2 * t ^ 2) =
      -(a * (u - c) ^ 2) + -(p - q) ^ 2 / (2 * (s ^ 2 + t ^ 2)) := by
    intro u
    dsimp only [a, c]
    field_simp [hs.ne', ht.ne', hst.ne']
    ring
  have hrew : (fun u : ℝ => ((Real.sqrt (2 * Real.pi) * s)⁻¹ * Real.exp (-(p - u) ^ 2 / (2 * s ^ 2))) *
      ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(q - u) ^ 2 / (2 * t ^ 2)))) =
      fun u : ℝ => ((Real.sqrt (2 * Real.pi) * s)⁻¹ * (Real.sqrt (2 * Real.pi) * t)⁻¹ *
        Real.exp (-(p - q) ^ 2 / (2 * (s ^ 2 + t ^ 2)))) * Real.exp (-a * (u - c) ^ 2) := by
    ext u
    have := hsq u
    calc ((Real.sqrt (2 * Real.pi) * s)⁻¹ * Real.exp (-(p - u) ^ 2 / (2 * s ^ 2))) *
          ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(q - u) ^ 2 / (2 * t ^ 2)))
        = (Real.sqrt (2 * Real.pi) * s)⁻¹ * (Real.sqrt (2 * Real.pi) * t)⁻¹ *
          Real.exp (-(p - u) ^ 2 / (2 * s ^ 2) + -(q - u) ^ 2 / (2 * t ^ 2)) := by
          rw [Real.exp_add]; ring
      _ = (Real.sqrt (2 * Real.pi) * s)⁻¹ * (Real.sqrt (2 * Real.pi) * t)⁻¹ *
          Real.exp (-(a * (u - c) ^ 2) + -(p - q) ^ 2 / (2 * (s ^ 2 + t ^ 2))) := by
          rw [this]
      _ = ((Real.sqrt (2 * Real.pi) * s)⁻¹ * (Real.sqrt (2 * Real.pi) * t)⁻¹ *
          Real.exp (-(p - q) ^ 2 / (2 * (s ^ 2 + t ^ 2)))) * Real.exp (-a * (u - c) ^ 2) := by
          rw [Real.exp_add, neg_mul]; ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun v : ℝ => Real.exp (-a * v ^ 2)) c,
    integral_gaussian a]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hconst : (Real.sqrt (2 * Real.pi) * s)⁻¹ * (Real.sqrt (2 * Real.pi) * t)⁻¹ *
      Real.sqrt (Real.pi / a) = (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ := by
    dsimp only [a]
    rw [div_div_eq_mul_div,
      show Real.pi * (2 * s ^ 2 * t ^ 2) = (2 * Real.pi) * (s * t) ^ 2 by ring,
      Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      Real.sqrt_sq (by positivity : 0 ≤ s * t),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsqrt_st : Real.sqrt (s ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hst).ne'
    field_simp [hs.ne', ht.ne', hsqrt_ne, hsqrt_st]
  calc (Real.sqrt (2 * Real.pi) * s)⁻¹ * (Real.sqrt (2 * Real.pi) * t)⁻¹ *
        Real.exp (-(p - q) ^ 2 / (2 * (s ^ 2 + t ^ 2))) * Real.sqrt (Real.pi / a)
      = ((Real.sqrt (2 * Real.pi) * s)⁻¹ * (Real.sqrt (2 * Real.pi) * t)⁻¹ *
          Real.sqrt (Real.pi / a)) * Real.exp (-(p - q) ^ 2 / (2 * (s ^ 2 + t ^ 2))) := by ring
    _ = (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
          Real.exp (-(p - q) ^ 2 / (2 * (s ^ 2 + t ^ 2))) := by rw [hconst]

/-- 1D Plancherel identity for the inner product of two Gaussian-smoothed scalar projections,
derived directly from `integral_mul_gauss1D` and 1D `KPlane.J_eq_fourier`. -/
private lemma integral_gaussProj_mul (μ : Measure (E 2)) [IsFiniteMeasure μ]
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (φ : ℝ) :
    ∫ u : ℝ, gaussProj μ s φ u * gaussProj μ t φ u =
      (2 * Real.pi)⁻¹ *
        ∫ ξ : ℝ, ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 * Real.exp (-(s ^ 2 + t ^ 2) * ξ ^ 2 / 2) := by
  have hst : 0 < s ^ 2 + t ^ 2 := by positivity
  set σ : ℝ := Real.sqrt (s ^ 2 + t ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hst
  have hσ2 : σ ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt hst.le
  -- Step 1: Express LHS via Tonelli + `integral_mul_gauss1D` as a double μ-integral
  have hton : ∫⁻ u : ℝ, ENNReal.ofReal (gaussProj μ s φ u * gaussProj μ t φ u) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
        Real.exp (-(inner ℝ (unitDir2 φ) (x - y)) ^ 2 / (2 * (s ^ 2 + t ^ 2)))) ∂μ ∂μ := by
    have hprod_eq : ∀ u : ℝ,
        ENNReal.ofReal (gaussProj μ s φ u * gaussProj μ t φ u) =
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (gauss1DKernel s (inner ℝ (unitDir2 φ) x) u *
          gauss1DKernel t (inner ℝ (unitDir2 φ) y) u) ∂μ ∂μ := by
      intro u
      have hfin_y : (∫⁻ y, ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) y) u) ∂μ) ≠ ⊤ := by
        rw [← ofReal_gaussProj_eq μ ht φ u]; exact ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_mul (gaussProj_nonneg μ hs φ u),
        ofReal_gaussProj_eq μ hs φ u, ofReal_gaussProj_eq μ ht φ u,
        ← lintegral_mul_const' _ _ hfin_y]
      refine lintegral_congr fun x => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [ENNReal.ofReal_mul (gauss1DKernel_nonneg hs _ u)]
    simp_rw [hprod_eq]
    have hcont3 : Continuous (fun q : (ℝ × E 2) × E 2 =>
        ENNReal.ofReal (gauss1DKernel s (inner ℝ (unitDir2 φ) q.1.2) q.1.1 *
          gauss1DKernel t (inner ℝ (unitDir2 φ) q.2) q.1.1)) :=
      ENNReal.continuous_ofReal.comp
        ((continuous_gauss1DKernel_comp s φ (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)).mul
          (continuous_gauss1DKernel_comp t φ continuous_snd (continuous_fst.comp continuous_fst)))
    have hm1 : Measurable (Function.uncurry fun (u : ℝ) (x : E 2) => ∫⁻ y, ENNReal.ofReal
        (gauss1DKernel s (inner ℝ (unitDir2 φ) x) u * gauss1DKernel t (inner ℝ (unitDir2 φ) y) u) ∂μ) :=
      Measurable.lintegral_prod_right' hcont3.measurable
    rw [lintegral_lintegral_swap hm1.aemeasurable]
    refine lintegral_congr fun x => ?_
    have hcont2 : Continuous (Function.uncurry fun (u : ℝ) (y : E 2) =>
        ENNReal.ofReal (gauss1DKernel s (inner ℝ (unitDir2 φ) x) u *
          gauss1DKernel t (inner ℝ (unitDir2 φ) y) u)) :=
      ENNReal.continuous_ofReal.comp
        ((continuous_gauss1DKernel_comp s φ continuous_const continuous_fst).mul
          (continuous_gauss1DKernel_comp t φ continuous_snd continuous_fst))
    rw [lintegral_lintegral_swap hcont2.measurable.aemeasurable]
    refine lintegral_congr fun y => ?_
    have hprod_int : Integrable (fun u : ℝ => gauss1DKernel s (inner ℝ (unitDir2 φ) x) u *
        gauss1DKernel t (inner ℝ (unitDir2 φ) y) u) volume := by
      refine ((integrable_gauss1DKernel_u hs (inner ℝ (unitDir2 φ) x)).const_mul
          ((Real.sqrt (2 * Real.pi) * t)⁻¹)).mono'
        ((continuous_gauss1DKernel_comp s φ continuous_const continuous_id).mul
          (continuous_gauss1DKernel_comp t φ continuous_const continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gauss1DKernel_nonneg hs _ u) (gauss1DKernel_nonneg ht _ u)), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (gauss1DKernel_nonneg hs _ u)
      unfold gauss1DKernel
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    rw [← ofReal_integral_eq_lintegral_ofReal hprod_int
        (ae_of_all _ fun u => mul_nonneg (gauss1DKernel_nonneg hs _ u) (gauss1DKernel_nonneg ht _ u))]
    unfold gauss1DKernel
    rw [integral_mul_gauss1D hs ht (inner ℝ (unitDir2 φ) x) (inner ℝ (unitDir2 φ) y),
      inner_sub_right]
  -- Convert `hton` to Bochner integral equality
  have hRHS_fin : (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
      Real.exp (-(inner ℝ (unitDir2 φ) (x - y)) ^ 2 / (2 * (s ^ 2 + t ^ 2)))) ∂μ ∂μ) < ⊤ := by
    have hle : (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
        Real.exp (-(inner ℝ (unitDir2 φ) (x - y)) ^ 2 / (2 * (s ^ 2 + t ^ 2)))) ∂μ ∂μ) ≤
        ∫⁻ _x, ∫⁻ _y, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹) ∂μ ∂μ := by
      refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const, lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))
      (measure_lt_top μ univ)
  have hLHS_int : Integrable (fun u : ℝ => gaussProj μ s φ u * gaussProj μ t φ u) volume := by
    refine ⟨((continuous_gaussProj_u μ hs φ).mul (continuous_gaussProj_u μ ht φ)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u =>
      mul_nonneg (gaussProj_nonneg μ hs φ u) (gaussProj_nonneg μ ht φ u))]
    rwa [hton]
  have hstep1 : ∫ u : ℝ, gaussProj μ s φ u * gaussProj μ t φ u =
      (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
        ∫ x, ∫ y, Real.exp (-(inner ℝ (unitDir2 φ) (x - y)) ^ 2 / (2 * (s ^ 2 + t ^ 2))) ∂μ ∂μ := by
    have h1 := congrArg ENNReal.toReal hton
    rw [← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun u => mul_nonneg (gaussProj_nonneg μ hs φ u) (gaussProj_nonneg μ ht φ u))
        hLHS_int.aestronglyMeasurable] at h1
    rw [h1]
    have hcont2 : Continuous (fun p : E 2 × E 2 =>
        (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
          Real.exp (-(inner ℝ (unitDir2 φ) (p.1 - p.2)) ^ 2 / (2 * (s ^ 2 + t ^ 2)))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.inner (continuous_fst.sub continuous_snd)).pow 2).neg.div_const _))
    have hint_y : ∀ x : E 2, Integrable (fun y : E 2 =>
        (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
          Real.exp (-(inner ℝ (unitDir2 φ) (x - y)) ^ 2 / (2 * (s ^ 2 + t ^ 2)))) μ := by
      intro x
      refine (integrable_const ((Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹)).mono'
        (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hinner_eq : ∀ x : E 2,
        (∫⁻ y, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
          Real.exp (-(inner ℝ (unitDir2 φ) (x - y)) ^ 2 / (2 * (s ^ 2 + t ^ 2)))) ∂μ) =
        ENNReal.ofReal (∫ y, (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
          Real.exp (-(inner ℝ (unitDir2 φ) (x - y)) ^ 2 / (2 * (s ^ 2 + t ^ 2))) ∂μ) := fun x =>
      (ofReal_integral_eq_lintegral_ofReal (hint_y x) (ae_of_all _ fun _ => by positivity)).symm
    simp_rw [hinner_eq]
    have hint_x : Integrable (fun x : E 2 => ∫ y,
        (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
          Real.exp (-(inner ℝ (unitDir2 φ) (x - y)) ^ 2 / (2 * (s ^ 2 + t ^ 2))) ∂μ) μ := by
      refine (integrable_const ((Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ * (μ univ).toReal)).mono'
        (StronglyMeasurable.integral_prod_right hcont2.stronglyMeasurable).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
      calc ∫ y, (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
              Real.exp (-(inner ℝ (unitDir2 φ) (x - y)) ^ 2 / (2 * (s ^ 2 + t ^ 2))) ∂μ
          ≤ ∫ _y, (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ ∂μ :=
            integral_mono (hint_y x) (integrable_const _) fun y =>
              mul_le_of_le_one_right (by positivity)
                (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        _ = (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ * (μ univ).toReal := by
            rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun _ => integral_nonneg fun _ => by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)]
    simp_rw [integral_const_mul]
  -- Step 2: Apply 1D `J_eq_fourier` to the pushed-forward measure `μ_φ` on `E 1`
  let πφ : E 2 → E 1 := fun x => WithLp.toLp 2 ![inner ℝ (unitDir2 φ) x]
  have hπφ_cont : Continuous πφ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i; exact continuous_const.inner continuous_id)
  set μφ : Measure (E 1) := μ.map πφ
  have : IsFiniteMeasure μφ := Measure.isFiniteMeasure_map μ πφ
  have hJ_eq : (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ *
      ∫ x, ∫ y, Real.exp (-(inner ℝ (unitDir2 φ) (x - y)) ^ 2 / (2 * (s ^ 2 + t ^ 2))) ∂μ ∂μ =
      (Real.sqrt (2 * Real.pi))⁻¹ * J σ μφ μφ := by
    unfold J gE
    have hsc : (Real.sqrt (2 * Real.pi * (s ^ 2 + t ^ 2)))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ * σ ^ (-((1 : ℕ) : ℝ)) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv, Nat.cast_one, Real.rpow_neg_one]
    rw [hsc, mul_assoc]
    congr 1
    -- Identify double integral over `μφ` with double integral over `μ`
    have hnorm : ∀ x y : E 2, ‖πφ x - πφ y‖ ^ 2 = (inner ℝ (unitDir2 φ) (x - y)) ^ 2 := by
      intro x y
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [πφ, inner_sub_right]
    have hinner_map : ∀ a : E 1,
        ∫ b : E 1, Real.exp (-‖a - b‖ ^ 2 / (2 * σ ^ 2)) ∂μφ =
        ∫ y : E 2, Real.exp (-‖a - πφ y‖ ^ 2 / (2 * σ ^ 2)) ∂μ := fun a =>
      integral_map hπφ_cont.measurable.aemeasurable
        (Real.continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)).aestronglyMeasurable
    have houter_map : ∫ a : E 1, (∫ b : E 1, Real.exp (-‖a - b‖ ^ 2 / (2 * σ ^ 2)) ∂μφ) ∂μφ =
        ∫ x : E 2, ∫ y : E 2, Real.exp (-‖πφ x - πφ y‖ ^ 2 / (2 * σ ^ 2)) ∂μ ∂μ := by
      simp_rw [hinner_map]
      refine integral_map hπφ_cont.measurable.aemeasurable ?_
      have hcont : Continuous (fun p : E 1 × E 2 => Real.exp (-‖p.1 - πφ p.2‖ ^ 2 / (2 * σ ^ 2))) :=
        Real.continuous_exp.comp (((continuous_fst.sub (hπφ_cont.comp continuous_snd)).norm.pow 2).neg.div_const _)
      exact (StronglyMeasurable.integral_prod_right hcont.stronglyMeasurable).aestronglyMeasurable
    rw [houter_map]
    simp_rw [hnorm, hσ2]
  have hcf_map : ∀ ξ : E 1, charFun μφ ξ = charFun μ ((ξ 0) • unitDir2 φ) := by
    intro ξ
    rw [charFun_apply, charFun_apply]
    have hmeas_exp : AEStronglyMeasurable
        (fun a : E 1 => Complex.exp (((inner ℝ a ξ : ℝ) : ℂ) * Complex.I)) μφ :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable
    rw [integral_map hπφ_cont.measurable.aemeasurable hmeas_exp]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hinn : inner ℝ (πφ x) ξ = inner ℝ x ((ξ 0) • unitDir2 φ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp [πφ, inner_smul_right, real_inner_comm]
    rw [hinn]
  have hJF := J_eq_fourier μφ μφ hσ
  have hJF_re : J σ μφ μφ = (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) *
      ∫ ξ : E 1, ‖charFun μφ ξ‖ ^ 2 * Real.exp (-(σ ^ 2 * ‖ξ‖ ^ 2) / 2) := by
    have hint_c : (∫ ξ : E 1, charFun μφ ξ * (starRingEnd ℂ) (charFun μφ ξ) *
        ((Real.exp (-(σ ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) =
        ((∫ ξ : E 1, ‖charFun μφ ξ‖ ^ 2 * Real.exp (-(σ ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      beta_reduce
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    rw [hint_c, ← Complex.ofReal_mul] at hJF
    exact Complex.ofReal_injective hJF
  -- Identify integral over `E 1` with integral over `ℝ`
  let e1 : E 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp1 : MeasurePreserving e1 volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hint_E1 : ∫ ξ : E 1, ‖charFun μφ ξ‖ ^ 2 * Real.exp (-(σ ^ 2 * ‖ξ‖ ^ 2) / 2) =
      ∫ ξ : ℝ, ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 * Real.exp (-(s ^ 2 + t ^ 2) * ξ ^ 2 / 2) := by
    rw [← hmp1.symm.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    have he10 : (e1.symm ξ) 0 = ξ := rfl
    have he1n : ‖e1.symm ξ‖ ^ 2 = ξ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [he10]
    rw [hcf_map, he10, he1n, hσ2]
    ring_nf
  rw [hstep1, hJ_eq, hJF_re, hint_E1, ← mul_assoc]
  congr 1
  have hpi2 : 0 < 2 * Real.pi := by positivity
  rw [Nat.cast_one, Real.sqrt_eq_rpow, ← Real.rpow_neg hpi2.le, ← Real.rpow_add hpi2]
  norm_num [Real.rpow_neg_one]

/-- Elementary inequality `(1 - exp (-w))^2 ≤ √w` for all `w ≥ 0`. -/
private lemma one_sub_exp_neg_sq_le_sqrt {w : ℝ} (hw : 0 ≤ w) :
    (1 - Real.exp (-w)) ^ 2 ≤ Real.sqrt w := by
  have h0 : 0 ≤ 1 - Real.exp (-w) := by
    have : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h1 : 1 - Real.exp (-w) ≤ 1 := by linarith [Real.exp_pos (-w)]
  by_cases hw1 : w ≤ 1
  · have hlin : 1 - Real.exp (-w) ≤ w := by linarith [Real.add_one_le_exp (-w)]
    have hsq : (1 - Real.exp (-w)) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ h0 hlin 2
    have hw_sqrt : w ^ 2 ≤ Real.sqrt w := by
      rw [← Real.sqrt_sq (sq_nonneg w)]
      refine Real.sqrt_le_sqrt ?_
      have hw3 : w ^ 3 ≤ 1 := pow_le_one₀ hw hw1
      have hpow : (w ^ 2) ^ 2 = w * w ^ 3 := by ring
      nlinarith
    exact hsq.trans hw_sqrt
  · push Not at hw1
    have hsq : (1 - Real.exp (-w)) ^ 2 ≤ 1 := by nlinarith
    have h1s : 1 ≤ Real.sqrt w := Real.one_le_sqrt.mpr hw1.le
    exact hsq.trans h1s

/-- Integrated `L²` bound on the dyadic Gaussian projection increment
`gaussProj μ (b / 2) φ u - gaussProj μ b φ u` via 1D/2D `J_eq_fourier` and 2D polar coordinates. -/
private lemma lintegral_gaussProj_diff_sq {R d K : ℝ} (hR : 1 ≤ R) (hd : 0 < d) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (E 2)) [IsFiniteMeasure μ],
      μ (Metric.closedBall (0 : E 2) R)ᶜ = 0 →
      HasBallBoundE μ d K →
      ∀ b : ℝ, 0 < b → b ≤ 1 →
        ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ∫⁻ u : ℝ, ENNReal.ofReal ((gaussProj μ (b / 2) φ u - gaussProj μ b φ u) ^ 2) ≤
        ENNReal.ofReal (C * b ^ (d - 1) * (μ univ).toReal) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := gE_le_of_ballBound hR hd hK
  set C : ℝ := 4 * Cg * (Real.sqrt 2) ^ (-d)
  refine ⟨C, by positivity, fun μ _ hsupp hbb b hb hb1 => ?_⟩
  have hb2 : 0 < b / 2 := half_pos hb
  -- Step 1: For each φ, compute `∫⁻ u, ofReal ((G_{b/2} - G_b)^2)` and bound by `|ξ|` integral
  have hinner_le : ∀ φ : ℝ,
      ∫⁻ u : ℝ, ENNReal.ofReal ((gaussProj μ (b / 2) φ u - gaussProj μ b φ u) ^ 2) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * b) *
        ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| * ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
          Real.exp (-(b ^ 2 * ξ ^ 2) / 4)) := by
    intro φ
    have hmul_int : ∀ s t : ℝ, 0 < s → 0 < t →
        Integrable (fun u : ℝ => gaussProj μ s φ u * gaussProj μ t φ u) volume := by
      intro s t hs ht
      -- Already integrable since `G_s * G_t ≤ ‖G_s‖_∞ * G_t` and `∫ G_t = μ univ`
      have hGt_int : Integrable (fun u : ℝ => gaussProj μ t φ u) volume := by
        refine ⟨(continuous_gaussProj_u μ ht φ).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => gaussProj_nonneg μ ht φ u),
          lintegral_gaussProj_eq μ ht φ]
        exact measure_lt_top μ univ
      have hGs_bd : ∀ u : ℝ, gaussProj μ s φ u ≤ (Real.sqrt (2 * Real.pi) * s)⁻¹ * (μ univ).toReal := by
        intro u
        unfold gaussProj
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hi : Integrable (fun x : E 2 => Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * s ^ 2))) μ := by
          refine (integrable_const (1 : ℝ)).mono'
            (Real.continuous_exp.comp (((continuous_const.inner continuous_id).sub continuous_const).pow 2 |>.neg.div_const _)).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        calc ∫ x, Real.exp (-(inner ℝ (unitDir2 φ) x - u) ^ 2 / (2 * s ^ 2)) ∂μ
            ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono hi (integrable_const 1) fun x =>
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          _ = (μ univ).toReal := by simp [Measure.real_def]
      refine (hGt_int.const_mul ((Real.sqrt (2 * Real.pi) * s)⁻¹ * (μ univ).toReal)).mono'
        ((continuous_gaussProj_u μ hs φ).mul (continuous_gaussProj_u μ ht φ)).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gaussProj_nonneg μ hs φ u) (gaussProj_nonneg μ ht φ u))]
      exact mul_le_mul_of_nonneg_right (hGs_bd u) (gaussProj_nonneg μ ht φ u)
    have hdiff_int : Integrable (fun u : ℝ => (gaussProj μ (b / 2) φ u - gaussProj μ b φ u) ^ 2) volume := by
      have hrew : (fun u : ℝ => (gaussProj μ (b / 2) φ u - gaussProj μ b φ u) ^ 2) =
          fun u : ℝ => gaussProj μ (b / 2) φ u * gaussProj μ (b / 2) φ u -
            2 * (gaussProj μ (b / 2) φ u * gaussProj μ b φ u) +
            gaussProj μ b φ u * gaussProj μ b φ u := by ext u; ring
      rw [hrew]
      exact ((hmul_int _ _ hb2 hb2).sub ((hmul_int _ _ hb2 hb).const_mul 2)).add (hmul_int _ _ hb hb)
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ => sq_nonneg _)]
    have hexp_eq : ∫ u : ℝ, (gaussProj μ (b / 2) φ u - gaussProj μ b φ u) ^ 2 =
        (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
          (Real.exp (-(b ^ 2 * ξ ^ 2) / 4) * (1 - Real.exp (-(3 * b ^ 2 * ξ ^ 2 / 8))) ^ 2) := by
      have hrew : (fun u : ℝ => (gaussProj μ (b / 2) φ u - gaussProj μ b φ u) ^ 2) =
          fun u : ℝ => (gaussProj μ (b / 2) φ u * gaussProj μ (b / 2) φ u -
            2 * (gaussProj μ (b / 2) φ u * gaussProj μ b φ u)) +
            gaussProj μ b φ u * gaussProj μ b φ u := by ext u; ring
      rw [hrew,
        integral_add (f := fun u => gaussProj μ (b / 2) φ u * gaussProj μ (b / 2) φ u -
            2 * (gaussProj μ (b / 2) φ u * gaussProj μ b φ u))
          (g := fun u => gaussProj μ b φ u * gaussProj μ b φ u)
          ((hmul_int _ _ hb2 hb2).sub ((hmul_int _ _ hb2 hb).const_mul 2)) (hmul_int _ _ hb hb),
        integral_sub (f := fun u => gaussProj μ (b / 2) φ u * gaussProj μ (b / 2) φ u)
          (g := fun u => 2 * (gaussProj μ (b / 2) φ u * gaussProj μ b φ u))
          (hmul_int _ _ hb2 hb2) ((hmul_int _ _ hb2 hb).const_mul 2),
        integral_const_mul,
        integral_gaussProj_mul μ hb2 hb2 φ, integral_gaussProj_mul μ hb2 hb φ,
        integral_gaussProj_mul μ hb hb φ]
      have hint_f : ∀ c : ℝ, 0 < c →
          Integrable (fun ξ : ℝ => ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 * Real.exp (-c * ξ ^ 2)) volume := by
        intro c hc
        refine ((integrable_exp_neg_mul_sq hc).const_mul ((μ univ).toReal ^ 2)).mono' ?_ (ae_of_all _ fun ξ => ?_)
        · have hcf_c : Continuous (fun ξ : ℝ => charFun μ (ξ • unitDir2 φ)) :=
            (continuous_charFun (μ := μ)).comp (continuous_id.smul continuous_const)
          exact ((hcf_c.norm.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_toReal _) 2
      have hi1 : Integrable (fun ξ : ℝ => ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
          Real.exp (-((b / 2) ^ 2 + (b / 2) ^ 2) * ξ ^ 2 / 2)) volume := by
        refine (hint_f (b ^ 2 / 4) (by positivity)).congr (ae_of_all _ fun ξ => ?_)
        ring_nf
      have hi2 : Integrable (fun ξ : ℝ => ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
          Real.exp (-((b / 2) ^ 2 + b ^ 2) * ξ ^ 2 / 2)) volume := by
        refine (hint_f (5 * b ^ 2 / 8) (by positivity)).congr (ae_of_all _ fun ξ => ?_)
        ring_nf
      have hi3 : Integrable (fun ξ : ℝ => ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
          Real.exp (-(b ^ 2 + b ^ 2) * ξ ^ 2 / 2)) volume := by
        refine (hint_f (b ^ 2) (by positivity)).congr (ae_of_all _ fun ξ => ?_)
        ring_nf
      have hcomb : (2 * Real.pi)⁻¹ * (∫ ξ : ℝ, ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
            Real.exp (-((b / 2) ^ 2 + (b / 2) ^ 2) * ξ ^ 2 / 2)) -
          2 * ((2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
            Real.exp (-((b / 2) ^ 2 + b ^ 2) * ξ ^ 2 / 2)) +
          (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
            Real.exp (-(b ^ 2 + b ^ 2) * ξ ^ 2 / 2) =
          (2 * Real.pi)⁻¹ * ((∫ ξ : ℝ, ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
            Real.exp (-((b / 2) ^ 2 + (b / 2) ^ 2) * ξ ^ 2 / 2)) -
          2 * (∫ ξ : ℝ, ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
            Real.exp (-((b / 2) ^ 2 + b ^ 2) * ξ ^ 2 / 2)) +
          ∫ ξ : ℝ, ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
            Real.exp (-(b ^ 2 + b ^ 2) * ξ ^ 2 / 2)) := by ring
      have hsub_int : Integrable (fun ξ : ℝ => ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
            Real.exp (-((b / 2) ^ 2 + (b / 2) ^ 2) * ξ ^ 2 / 2) -
          2 * (‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
            Real.exp (-((b / 2) ^ 2 + b ^ 2) * ξ ^ 2 / 2))) volume :=
        hi1.sub (hi2.const_mul 2)
      rw [hcomb, ← integral_const_mul, ← integral_sub hi1 (hi2.const_mul 2),
        ← integral_add hsub_int hi3]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      have he1 : Real.exp (-((b / 2) ^ 2 + (b / 2) ^ 2) * ξ ^ 2 / 2) =
          Real.exp (-(b ^ 2 * ξ ^ 2) / 4) := by congr 1; ring
      have he2 : Real.exp (-((b / 2) ^ 2 + b ^ 2) * ξ ^ 2 / 2) =
          Real.exp (-(b ^ 2 * ξ ^ 2) / 4) * Real.exp (-(3 * b ^ 2 * ξ ^ 2 / 8)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (-(b ^ 2 + b ^ 2) * ξ ^ 2 / 2) =
          Real.exp (-(b ^ 2 * ξ ^ 2) / 4) * (Real.exp (-(3 * b ^ 2 * ξ ^ 2 / 8))) ^ 2 := by
        rw [pow_two (Real.exp _), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [he1, he2, he3]; ring
    rw [hexp_eq]
    have hint_rhs : Integrable (fun ξ : ℝ => |ξ| * ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
        Real.exp (-(b ^ 2 * ξ ^ 2) / 4)) volume := by
      have h1 : Integrable (fun ξ : ℝ => |ξ| * Real.exp (-(b ^ 2 / 4) * ξ ^ 2)) volume := by
        -- `|ξ| * exp(-c * ξ^2) ≤ (1 + ξ^2) * exp(-c * ξ^2)` or `≤ exp(-(c/2) * ξ^2) * C`
        refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b ^ 2 / 8)).const_mul
          (Real.exp (2 / b ^ 2))).mono'
          ((continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable)
          (ae_of_all _ fun ξ => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have habs : |ξ| ≤ Real.exp (b ^ 2 / 8 * ξ ^ 2 + 2 / b ^ 2) := by
          have hq : |ξ| ≤ 1 + (b ^ 2 / 8 * ξ ^ 2 + 2 / b ^ 2) := by
            have h3 : 0 ≤ (b / 2 * |ξ| - 2 / b) ^ 2 := sq_nonneg _
            have hcross : b / 2 * |ξ| * (2 / b) = |ξ| := by field_simp [hb.ne']
            have h4 : (b / 2 * |ξ| - 2 / b) ^ 2 = b ^ 2 / 4 * ξ ^ 2 - 2 * |ξ| + 4 / b ^ 2 := by
              rw [sub_sq, mul_pow, sq_abs, mul_assoc, hcross]; ring
            have hdiv2 : b ^ 2 / 4 * ξ ^ 2 + 4 / b ^ 2 = 2 * (b ^ 2 / 8 * ξ ^ 2 + 2 / b ^ 2) := by ring
            linarith
          exact hq.trans (by linarith [Real.add_one_le_exp (b ^ 2 / 8 * ξ ^ 2 + 2 / b ^ 2)])
        calc |ξ| * Real.exp (-(b ^ 2 / 4) * ξ ^ 2)
            ≤ Real.exp (b ^ 2 / 8 * ξ ^ 2 + 2 / b ^ 2) * Real.exp (-(b ^ 2 / 4) * ξ ^ 2) :=
              mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
          _ = Real.exp (2 / b ^ 2) * Real.exp (-(b ^ 2 / 8) * ξ ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      refine (h1.const_mul ((μ univ).toReal ^ 2)).mono' ?_ (ae_of_all _ fun ξ => ?_)
      · have hcf_c : Continuous (fun ξ : ℝ => charFun μ (ξ • unitDir2 φ)) :=
          (continuous_charFun (μ := μ)).comp (continuous_id.smul continuous_const)
        exact ((continuous_abs.mul (hcf_c.norm.pow 2)).mul
          (Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).neg).div_const 4))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hcf_bd : ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 ≤ (μ univ).toReal ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_toReal _) 2
        have heq : -(b ^ 2 * ξ ^ 2) / 4 = -(b ^ 2 / 4) * ξ ^ 2 := by ring
        rw [heq]
        calc |ξ| * ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 * Real.exp (-(b ^ 2 / 4) * ξ ^ 2)
            ≤ |ξ| * (μ univ).toReal ^ 2 * Real.exp (-(b ^ 2 / 4) * ξ ^ 2) := by
              gcongr
          _ = (μ univ).toReal ^ 2 * (|ξ| * Real.exp (-(b ^ 2 / 4) * ξ ^ 2)) := by ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    rw [← integral_const_mul]
    refine integral_mono ?_ (hint_rhs.const_mul b) fun ξ => ?_
    · refine (hint_rhs.const_mul b).mono' ?_ (ae_of_all _ fun ξ => ?_)
      · have hcf_c : Continuous (fun ξ : ℝ => charFun μ (ξ • unitDir2 φ)) :=
          (continuous_charFun (μ := μ)).comp (continuous_id.smul continuous_const)
        exact ((hcf_c.norm.pow 2).mul ((Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).neg).div_const 4)).mul
          ((continuous_const.sub (Real.continuous_exp.comp (((continuous_const.mul (continuous_id.pow 2)).div_const 8).neg))).pow 2))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hsq := one_sub_exp_neg_sq_le_sqrt (w := 3 * b ^ 2 * ξ ^ 2 / 8) (by positivity)
        have hsqrt_le : Real.sqrt (3 * b ^ 2 * ξ ^ 2 / 8) ≤ b * |ξ| := by
          rw [← Real.sqrt_sq (mul_nonneg hb.le (abs_nonneg ξ))]
          refine Real.sqrt_le_sqrt ?_
          rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (b * ξ)]
        calc ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
              (Real.exp (-(b ^ 2 * ξ ^ 2) / 4) * (1 - Real.exp (-(3 * b ^ 2 * ξ ^ 2 / 8))) ^ 2)
            ≤ ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 * (Real.exp (-(b ^ 2 * ξ ^ 2) / 4) * (b * |ξ|)) := by
              gcongr; exact hsq.trans hsqrt_le
          _ = b * (|ξ| * ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 * Real.exp (-(b ^ 2 * ξ ^ 2) / 4)) := by ring
    · have hsq := one_sub_exp_neg_sq_le_sqrt (w := 3 * b ^ 2 * ξ ^ 2 / 8) (by positivity)
      have hsqrt_le : Real.sqrt (3 * b ^ 2 * ξ ^ 2 / 8) ≤ b * |ξ| := by
        rw [← Real.sqrt_sq (mul_nonneg hb.le (abs_nonneg ξ))]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (b * ξ)]
      calc ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
            (Real.exp (-(b ^ 2 * ξ ^ 2) / 4) * (1 - Real.exp (-(3 * b ^ 2 * ξ ^ 2 / 8))) ^ 2)
          ≤ ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 * (Real.exp (-(b ^ 2 * ξ ^ 2) / 4) * (b * |ξ|)) := by
            gcongr; exact hsq.trans hsqrt_le
        _ = b * (|ξ| * ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 * Real.exp (-(b ^ 2 * ξ ^ 2) / 4)) := by ring
  -- Step 2: Integrate over `φ ∈ Ioo (-π) π`, fold `ξ < 0` into `ξ > 0`, and apply 2D polar coordinates
  have hchar_neg : ∀ η : E 2, ‖charFun μ (-η)‖ = ‖charFun μ η‖ := by
    intro η
    have hconj : charFun μ (-η) = starRingEnd ℂ (charFun μ η) := by
      rw [charFun_apply, charFun_apply, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [inner_neg_right, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    rw [hconj, RCLike.norm_conj]
  have hfold : ∀ φ : ℝ,
      ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| * ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
        Real.exp (-(b ^ 2 * ξ ^ 2) / 4)) =
      2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * ‖charFun μ (r • unitDir2 φ)‖ ^ 2 *
        Real.exp (-(b ^ 2 * r ^ 2) / 4)) := by
    intro φ
    let g : ℝ → ℝ≥0∞ := fun ξ => ENNReal.ofReal (|ξ| * ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
      Real.exp (-(b ^ 2 * ξ ^ 2) / 4))
    have hsplit : ∫⁻ ξ : ℝ, g ξ = (∫⁻ ξ in Ioi (0 : ℝ), g ξ) + (∫⁻ ξ in Iio (0 : ℝ), g ξ) := by
      have hunion : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {(0 : ℝ)} := by
        ext x; simp
      have hcompl : volume (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = 0 := by rw [hunion]; simp
      have hrestrict : volume.restrict (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = volume :=
        Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl)
      have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio (0 : ℝ)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => lt_asymm hx1 hx2
      conv_lhs => rw [← hrestrict]
      rw [Measure.restrict_union hdisj measurableSet_Iio, lintegral_add_measure]
    have hneg : ∫⁻ ξ in Iio (0 : ℝ), g ξ = ∫⁻ r in Ioi (0 : ℝ), g r := by
      have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume := Measure.measurePreserving_neg volume
      have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioi (0 : ℝ)), hpre]
      refine setLIntegral_congr_fun measurableSet_Iio fun r _ => ?_
      change ENNReal.ofReal (|r| * ‖charFun μ (r • unitDir2 φ)‖ ^ 2 * Real.exp (-(b ^ 2 * r ^ 2) / 4)) =
        ENNReal.ofReal (|-r| * ‖charFun μ ((-r) • unitDir2 φ)‖ ^ 2 * Real.exp (-(b ^ 2 * (-r) ^ 2) / 4))
      rw [abs_neg, neg_smul, hchar_neg, neg_sq]
    have hpos : ∫⁻ r in Ioi (0 : ℝ), g r =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * ‖charFun μ (r • unitDir2 φ)‖ ^ 2 *
          Real.exp (-(b ^ 2 * r ^ 2) / 4)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      dsimp only [g]; rw [abs_of_pos hr]
    rw [hsplit, hneg, hpos, two_mul]
  -- Apply 2D polar coordinates
  let e2 : E 2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp2 : MeasurePreserving e2 volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let F2 : E 2 → ℝ≥0∞ := fun η =>
    ENNReal.ofReal (‖charFun μ η‖ ^ 2 * Real.exp (-((b / Real.sqrt 2) ^ 2 * ‖η‖ ^ 2) / 2))
  have hpolar : ∫⁻ φ in Ioo (-Real.pi) Real.pi,
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * ‖charFun μ (r • unitDir2 φ)‖ ^ 2 *
        Real.exp (-(b ^ 2 * r ^ 2) / 4)) =
      ∫⁻ η : E 2, F2 η := by
    rw [← hmp2.symm.lintegral_comp_emb e2.symm.measurableEmbedding]
    rw [← lintegral_comp_polarCoord_symm (fun p => F2 (e2.symm p))]
    have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have heq_vec : e2.symm (polarCoord.symm (r, φ)) = r • unitDir2 φ := by
        ext i; fin_cases i <;> simp [e2, polarCoord, unitDir2]
      have hnorm_vec : ‖r • unitDir2 φ‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_unitDir2, mul_one]
      have hexp_eq : -((b / Real.sqrt 2) ^ 2 * r ^ 2) / 2 = -(b ^ 2 * r ^ 2) / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
      dsimp only [F2]
      rw [heq_vec, hnorm_vec, hexp_eq, smul_eq_mul, ← ENNReal.ofReal_mul hr.le]
      congr 1; ring
    · have hcont_p : Continuous (fun p : ℝ × ℝ =>
          p.1 * (‖charFun μ (e2.symm (polarCoord.symm p))‖ ^ 2 *
            Real.exp (-((b / Real.sqrt 2) ^ 2 * ‖e2.symm (polarCoord.symm p)‖ ^ 2) / 2))) := by
        have hp_cont : Continuous (fun p : ℝ × ℝ => e2.symm (polarCoord.symm p)) := by
          have : (fun p : ℝ × ℝ => e2.symm (polarCoord.symm p)) =
              fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by
            ext p i; fin_cases i <;> simp [e2, polarCoord]
          rw [this]
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
          · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd)
        exact continuous_fst.mul
          ((((continuous_charFun (μ := μ)).comp hp_cont).norm.pow 2).mul
            (Real.continuous_exp.comp (((continuous_const.mul (hp_cont.norm.pow 2)).neg).div_const 2)))
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • F2 (e2.symm (polarCoord.symm p))) := by
        refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
        have hp_meas : Measurable (fun p : ℝ × ℝ => e2.symm (polarCoord.symm p)) := by
          have : (fun p : ℝ × ℝ => e2.symm (polarCoord.symm p)) =
              fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by
            ext p i; fin_cases i <;> simp [e2, polarCoord]
          rw [this]
          exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
            fin_cases i
            · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
            · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).measurable
        exact ENNReal.measurable_ofReal.comp
          ((((continuous_charFun (μ := μ)).measurable.comp hp_meas).norm.pow_const 2).mul
            (Real.continuous_exp.measurable.comp (((measurable_const.mul (hp_meas.norm.pow_const 2)).neg).div_const 2)))
      exact hm.aemeasurable
  -- Step 3: Evaluate `∫⁻ η, F2 η` via 2D `J_eq_fourier` and bound via `gE_le_of_ballBound`
  set t' : ℝ := b / Real.sqrt 2
  have ht'_pos : 0 < t' := div_pos hb (Real.sqrt_pos.mpr (by norm_num))
  have ht'_le1 : t' ≤ 1 := by
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    exact (div_le_one (by positivity)).mpr (hb1.trans hsq2)
  have hF2_int : Integrable (fun η : E 2 => ‖charFun μ η‖ ^ 2 * Real.exp (-(t' ^ 2 * ‖η‖ ^ 2) / 2)) volume := by
    -- Domination by `‖μ univ‖^2 * exp(-(t'^2 / 2) * ‖η‖^2)`
    have hgauss : Integrable (fun η : E 2 => Real.exp (-(t' ^ 2 / 2) * ‖η‖ ^ 2)) volume := by
      have h1 : Integrable (fun p : ℝ × ℝ => Real.exp (-(t' ^ 2 / 2) * p.1 ^ 2) *
          Real.exp (-(t' ^ 2 / 2) * p.2 ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity : 0 < t' ^ 2 / 2)).mul_prod
          (integrable_exp_neg_mul_sq (by positivity : 0 < t' ^ 2 / 2))
      rw [← hmp2.symm.integrable_comp_emb e2.symm.measurableEmbedding]
      refine h1.congr (ae_of_all _ fun p => ?_)
      dsimp only [Function.comp_apply]
      have hn : ‖e2.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
      rw [hn, ← Real.exp_add]; congr 1; ring
    refine (hgauss.const_mul ((μ univ).toReal ^ 2)).mono' ?_ (ae_of_all _ fun η => ?_)
    · exact (((continuous_charFun (μ := μ)).norm.pow 2).mul
        (Real.continuous_exp.comp (((continuous_const.mul (continuous_norm.pow 2)).neg).div_const 2))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hcf : ‖charFun μ η‖ ^ 2 ≤ (μ univ).toReal ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_toReal _) 2
      have heq : -(t' ^ 2 * ‖η‖ ^ 2) / 2 = -(t' ^ 2 / 2) * ‖η‖ ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hcf (Real.exp_pos _).le
  have hF2_eq : ∫⁻ η : E 2, F2 η = ENNReal.ofReal ((2 * Real.pi) * t' ^ (-(2 : ℝ)) * gE t' μ μ) := by
    have hJF := J_eq_fourier μ μ ht'_pos
    have hint_c : (∫ η : E 2, charFun μ η * (starRingEnd ℂ) (charFun μ η) *
        ((Real.exp (-(t' ^ 2 * ‖η‖ ^ 2) / 2) : ℝ) : ℂ)) =
        ((∫ η : E 2, ‖charFun μ η‖ ^ 2 * Real.exp (-(t' ^ 2 * ‖η‖ ^ 2) / 2) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      beta_reduce
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    rw [hint_c, ← Complex.ofReal_mul] at hJF
    have hR := Complex.ofReal_injective hJF
    have hpi : (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      norm_num [Real.rpow_neg_one]
    rw [hpi] at hR
    have hval : ∫ η : E 2, ‖charFun μ η‖ ^ 2 * Real.exp (-(t' ^ 2 * ‖η‖ ^ 2) / 2) =
        (2 * Real.pi) * t' ^ (-(2 : ℝ)) * gE t' μ μ := by
      have hJ_unfold : J t' μ μ = t' ^ (-(2 : ℝ)) * gE t' μ μ := by unfold J; norm_num
      rw [hJ_unfold] at hR
      have hne : (2 * Real.pi) ≠ 0 := by positivity
      calc ∫ η : E 2, ‖charFun μ η‖ ^ 2 * Real.exp (-(t' ^ 2 * ‖η‖ ^ 2) / 2)
          = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
              ∫ η : E 2, ‖charFun μ η‖ ^ 2 * Real.exp (-(t' ^ 2 * ‖η‖ ^ 2) / 2)) := by
            field_simp [hne]
        _ = (2 * Real.pi) * (t' ^ (-(2 : ℝ)) * gE t' μ μ) := by rw [← hR]
        _ = (2 * Real.pi) * t' ^ (-(2 : ℝ)) * gE t' μ μ := by ring
    dsimp only [F2]
    rw [← ofReal_integral_eq_lintegral_ofReal hF2_int (ae_of_all _ fun _ => by positivity), hval]
  -- Combine Steps 1, 2, 3
  calc ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ∫⁻ u : ℝ, ENNReal.ofReal ((gaussProj μ (b / 2) φ u - gaussProj μ b φ u) ^ 2)
      ≤ ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * b) *
            ∫⁻ ξ : ℝ, ENNReal.ofReal (|ξ| * ‖charFun μ (ξ • unitDir2 φ)‖ ^ 2 *
              Real.exp (-(b ^ 2 * ξ ^ 2) / 4)) :=
        setLIntegral_mono' measurableSet_Ioo fun φ _ => hinner_le φ
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * b) *
          ∫⁻ φ in Ioo (-Real.pi) Real.pi,
            (2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * ‖charFun μ (r • unitDir2 φ)‖ ^ 2 *
              Real.exp (-(b ^ 2 * r ^ 2) / 4))) := by
        simp_rw [hfold]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * b) * (2 * ∫⁻ η : E 2, F2 η) := by
        rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), hpolar]
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * b * 2 * ((2 * Real.pi) * t' ^ (-(2 : ℝ)) * gE t' μ μ)) := by
        rw [hF2_eq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C * b ^ (d - 1) * (μ univ).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hgE := hCg μ hsupp hbb t' ht'_pos ht'_le1
        have ht'2 : t' ^ (-(2 : ℝ)) = 2 * b ^ (-(2 : ℝ)) := by
          dsimp only [t']
          rw [Real.div_rpow hb.le (Real.sqrt_nonneg 2), Real.rpow_neg (Real.sqrt_nonneg 2),
            Real.rpow_two, Real.sq_sqrt (by norm_num), div_inv_eq_mul, mul_comm]
        have ht'd : t' ^ d = (Real.sqrt 2) ^ (-d) * b ^ d := by
          dsimp only [t']
          rw [Real.div_rpow hb.le (Real.sqrt_nonneg 2), div_eq_mul_inv,
            ← Real.rpow_neg (Real.sqrt_nonneg 2), mul_comm]
        have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
        have hpow_b : b * b ^ (-(2 : ℝ)) * b ^ d = b ^ (d - 1) := by
          rw [show b * b ^ (-(2 : ℝ)) * b ^ d = b ^ (1 : ℝ) * b ^ (-(2 : ℝ)) * b ^ d by rw [Real.rpow_one]]
          rw [← Real.rpow_add hb, ← Real.rpow_add hb]; congr 1; ring
        calc (2 * Real.pi)⁻¹ * b * 2 * ((2 * Real.pi) * t' ^ (-(2 : ℝ)) * gE t' μ μ)
            = 2 * b * t' ^ (-(2 : ℝ)) * gE t' μ μ := by field_simp [hpi_ne]
          _ ≤ 2 * b * t' ^ (-(2 : ℝ)) * (Cg * t' ^ d * (μ univ).toReal) :=
              mul_le_mul_of_nonneg_left hgE (by positivity)
          _ = 4 * Cg * (Real.sqrt 2) ^ (-d) * (b * b ^ (-(2 : ℝ)) * b ^ d) * (μ univ).toReal := by
              rw [ht'2, ht'd]; ring
          _ = C * b ^ (d - 1) * (μ univ).toReal := by rw [hpow_b]

/-- Integrated `L³` bound on `gaussProj μ (2⁻¹ ^ N)` for `d₀ = 1.4975`. -/
private lemma lintegral_gaussProj_cube_dyadic {R K : ℝ} (hR : 1 ≤ R) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (E 2)) [IsFiniteMeasure μ],
      μ (Metric.closedBall (0 : E 2) R)ᶜ = 0 →
      HasBallBoundE μ 1.4975 K →
      ∀ N : ℕ,
        ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ∫⁻ u : ℝ, ENNReal.ofReal (gaussProj μ ((2 : ℝ)⁻¹ ^ N) φ u ^ 3) ≤
        ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ N) ^ (-(0.005 : ℝ)) * (μ univ).toReal) := by
  have hd : (0 : ℝ) < 1.4975 := by norm_num
  obtain ⟨Cinf, hCinf_pos, hCinf⟩ := gaussProj_le_Linf hR hd hK
  obtain ⟨C2, hC2_pos, hC2⟩ := lintegral_gaussProj_diff_sq hR hd hK
  set M_inf : ℝ := Cinf * (1 + (2 : ℝ) ^ (2 - (1.4975 : ℝ)))
  have hMinf_pos : 0 < M_inf := by positivity
  -- Constant for `G_1`: `∫_φ ∫_u G_1^3 ≤ Cinf^2 * 2π * μ(univ)`
  set A0 : ℝ := (Cinf ^ 2 * (2 * Real.pi)) ^ ((1 : ℝ) / 3)
  -- Constant for `Δ_k`: `‖Δ_k‖_3 ≤ (M_inf * C2)^(1/3) * (b_k)^(-0.005/3) * μ(univ)^(1/3)`
  set A1 : ℝ := (M_inf * C2) ^ ((1 : ℝ) / 3)
  set r : ℝ := (2 : ℝ) ^ ((0.005 : ℝ) / 3)
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  set C : ℝ := (A0 + A1 / (r - 1)) ^ 3
  refine ⟨C, by positivity, fun μ _ hsupp hbb N => ?_⟩
  set ν : Measure (ℝ × ℝ) := (volume.restrict (Ioo (-Real.pi) Real.pi)).prod volume
  have hto_eLpNorm : ∀ (f : ℝ × ℝ → ℝ), Continuous f →
      (∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ u : ℝ, ENNReal.ofReal (|f (φ, u)| ^ 3)) =
      (eLpNorm f 3 ν) ^ (3 : ℝ) := by
    intro f hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (3 : ℝ) ≠ 0),
      ENNReal.rpow_one]
    rw [lintegral_prod]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      refine lintegral_congr fun u => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · exact (hf.measurable.eNorm.pow_const (3 : ℝ)).aemeasurable
  -- Bound `eLpNorm (G 1) 3 ν`
  let G : ℝ → ℝ × ℝ → ℝ := fun t p => gaussProj μ t p.1 p.2
  have hG1_norm : eLpNorm (G 1) 3 ν ≤ ENNReal.ofReal (A0 * (μ univ).toReal ^ ((1 : ℝ) / 3)) := by
    have hcube : ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ u : ℝ, ENNReal.ofReal (|G 1 (φ, u)| ^ 3) ≤
        ENNReal.ofReal (Cinf ^ 2 * (2 * Real.pi) * (μ univ).toReal) := by
      have hG1_int : ∀ φ : ℝ, ∫⁻ u : ℝ, ENNReal.ofReal (G 1 (φ, u)) = μ univ := fun φ =>
        lintegral_gaussProj_eq μ zero_lt_one φ
      calc ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ u : ℝ, ENNReal.ofReal (|G 1 (φ, u)| ^ 3)
          ≤ ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ u : ℝ,
              ENNReal.ofReal (Cinf ^ 2) * ENNReal.ofReal (G 1 (φ, u)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun φ _ => lintegral_mono fun u => ?_
            have hnn : 0 ≤ G 1 (φ, u) := gaussProj_nonneg μ zero_lt_one φ u
            have hbd : G 1 (φ, u) ≤ Cinf := by
              simpa [Real.one_rpow] using hCinf μ hsupp hbb 1 zero_lt_one le_rfl φ u
            rw [abs_of_nonneg hnn, ← ENNReal.ofReal_mul (sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hsq : G 1 (φ, u) ^ 2 ≤ Cinf ^ 2 := pow_le_pow_left₀ hnn hbd 2
            calc G 1 (φ, u) ^ 3 = G 1 (φ, u) ^ 2 * G 1 (φ, u) := by ring
              _ ≤ Cinf ^ 2 * G 1 (φ, u) := mul_le_mul_of_nonneg_right hsq hnn
        _ = ENNReal.ofReal (Cinf ^ 2) * ∫⁻ φ in Ioo (-Real.pi) Real.pi, μ univ := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hG1_int]
        _ = ENNReal.ofReal (Cinf ^ 2 * (2 * Real.pi) * (μ univ).toReal) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
            conv_lhs => rw [← ENNReal.ofReal_toReal (measure_lt_top μ univ).ne]
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    rw [hto_eLpNorm (G 1) (continuous_gaussProj μ zero_lt_one)] at hcube
    have hpow := ENNReal.rpow_le_rpow hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (3 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 3),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg] at hpow
    exact hpow
  -- Bound `eLpNorm (Δ k) 3 ν` for each `k : ℕ`
  let Δ : ℕ → ℝ × ℝ → ℝ := fun k p =>
    G ((2 : ℝ)⁻¹ ^ (k + 1)) p - G ((2 : ℝ)⁻¹ ^ k) p
  have hΔ_norm : ∀ k : ℕ, eLpNorm (Δ k) 3 ν ≤
      ENNReal.ofReal (A1 * r ^ k * (μ univ).toReal ^ ((1 : ℝ) / 3)) := by
    intro k
    set b : ℝ := (2 : ℝ)⁻¹ ^ k
    have hb : 0 < b := by positivity
    have hb1 : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hb2_eq : (2 : ℝ)⁻¹ ^ (k + 1) = b / 2 := by rw [pow_succ]; ring
    have hΔ_inf : ∀ φ u : ℝ, |Δ k (φ, u)| ≤ M_inf * b ^ ((1.4975 : ℝ) - 2) := by
      intro φ u
      have h1 : 0 ≤ G (b / 2) (φ, u) := gaussProj_nonneg μ (half_pos hb) φ u
      have h2 : 0 ≤ G b (φ, u) := gaussProj_nonneg μ hb φ u
      have hb_inf := hCinf μ hsupp hbb b hb hb1 φ u
      have hb2_inf := hCinf μ hsupp hbb (b / 2) (half_pos hb) (by linarith) φ u
      have hdiv_pow : (b / 2) ^ ((1.4975 : ℝ) - 2) = (2 : ℝ) ^ (2 - (1.4975 : ℝ)) * b ^ ((1.4975 : ℝ) - 2) := by
        rw [Real.div_rpow hb.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
        congr 2; ring
      have habs : |G (b / 2) (φ, u) - G b (φ, u)| ≤ G (b / 2) (φ, u) + G b (φ, u) := by
        rw [abs_le]; constructor <;> linarith
      dsimp only [Δ, M_inf]; rw [hb2_eq]
      calc |G (b / 2) (φ, u) - G b (φ, u)|
          ≤ G (b / 2) (φ, u) + G b (φ, u) := habs
        _ ≤ Cinf * (b / 2) ^ ((1.4975 : ℝ) - 2) + Cinf * b ^ ((1.4975 : ℝ) - 2) := add_le_add hb2_inf hb_inf
        _ = Cinf * (1 + (2 : ℝ) ^ (2 - (1.4975 : ℝ))) * b ^ ((1.4975 : ℝ) - 2) := by rw [hdiv_pow]; ring
    have hcube : ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ u : ℝ, ENNReal.ofReal (|Δ k (φ, u)| ^ 3) ≤
        ENNReal.ofReal (M_inf * C2 * b ^ (-(0.005 : ℝ)) * (μ univ).toReal) := by
      have hsq_bd := hC2 μ hsupp hbb b hb hb1
      calc ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ u : ℝ, ENNReal.ofReal (|Δ k (φ, u)| ^ 3)
          ≤ ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ u : ℝ,
              ENNReal.ofReal (M_inf * b ^ ((1.4975 : ℝ) - 2)) *
                ENNReal.ofReal ((gaussProj μ (b / 2) φ u - gaussProj μ b φ u) ^ 2) := by
            refine setLIntegral_mono' measurableSet_Ioo fun φ _ => lintegral_mono fun u => ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h3 : |Δ k (φ, u)| ^ 3 = |Δ k (φ, u)| * (gaussProj μ (b / 2) φ u - gaussProj μ b φ u) ^ 2 := by
              dsimp only [Δ, G]; rw [hb2_eq, pow_succ', sq_abs]
            rw [h3]
            exact mul_le_mul_of_nonneg_right (hΔ_inf φ u) (sq_nonneg _)
        _ = ENNReal.ofReal (M_inf * b ^ ((1.4975 : ℝ) - 2)) *
              ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ u : ℝ,
                ENNReal.ofReal ((gaussProj μ (b / 2) φ u - gaussProj μ b φ u) ^ 2) := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (M_inf * b ^ ((1.4975 : ℝ) - 2)) *
              ENNReal.ofReal (C2 * b ^ ((1.4975 : ℝ) - 1) * (μ univ).toReal) := by gcongr
        _ = ENNReal.ofReal (M_inf * C2 * b ^ (-(0.005 : ℝ)) * (μ univ).toReal) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hbp : b ^ ((1.4975 : ℝ) - 2) * b ^ ((1.4975 : ℝ) - 1) = b ^ (-(0.005 : ℝ)) := by
              rw [← Real.rpow_add hb]; congr 1; norm_num
            calc M_inf * b ^ ((1.4975 : ℝ) - 2) * (C2 * b ^ ((1.4975 : ℝ) - 1) * (μ univ).toReal)
                = M_inf * C2 * (b ^ ((1.4975 : ℝ) - 2) * b ^ ((1.4975 : ℝ) - 1)) * (μ univ).toReal := by ring
              _ = M_inf * C2 * b ^ (-(0.005 : ℝ)) * (μ univ).toReal := by rw [hbp]
    have hcontΔ : Continuous (Δ k) :=
      (continuous_gaussProj μ (by positivity)).sub (continuous_gaussProj μ hb)
    rw [hto_eLpNorm (Δ k) hcontΔ] at hcube
    have hpow := ENNReal.rpow_le_rpow hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (3 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 3),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hb.le _)] at hpow
    refine hpow.trans (ENNReal.ofReal_le_ofReal ?_)
    have hrk : (b ^ (-(0.005 : ℝ))) ^ ((1 : ℝ) / 3) = r ^ k := by
      dsimp only [b, r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    rw [hrk]
  -- Telescope `G (2⁻¹ ^ N) = G 1 + ∑ k ∈ range N, Δ k` and apply Minkowski (`eLpNorm_add_le`)
  have htele : ∀ p : ℝ × ℝ, G ((2 : ℝ)⁻¹ ^ N) p = G 1 p + ∑ k ∈ Finset.range N, Δ k p := by
    intro p
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      dsimp only [Δ]; ring
  have hsum_norm : ∀ M : ℕ, eLpNorm (fun p => G 1 p + ∑ k ∈ Finset.range M, Δ k p) 3 ν ≤
      eLpNorm (G 1) 3 ν + ∑ k ∈ Finset.range M, eLpNorm (Δ k) 3 ν := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have heq : (fun p => G 1 p + ∑ k ∈ Finset.range (m + 1), Δ k p) =
          (fun p => G 1 p + ∑ k ∈ Finset.range m, Δ k p) + Δ m := by
        ext p; simp [Finset.sum_range_succ, add_assoc]
      rw [heq, Finset.sum_range_succ, ← add_assoc]
      exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 3)).trans (by gcongr)
  have hgeom : ∑ k ∈ Finset.range N, r ^ k ≤ r ^ N / (r - 1) := by
    rw [geom_sum_eq hr_gt1.ne']
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hrN : r ^ N = (((2 : ℝ)⁻¹ ^ N) ^ (-(0.005 : ℝ))) ^ ((1 : ℝ) / 3) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  have h1_le_rN : (1 : ℝ) ≤ r ^ N := one_le_pow₀ hr_gt1.le
  have htot : eLpNorm (G ((2 : ℝ)⁻¹ ^ N)) 3 ν ≤
      ENNReal.ofReal ((A0 + A1 / (r - 1)) * r ^ N * (μ univ).toReal ^ ((1 : ℝ) / 3)) := by
    have hfun : G ((2 : ℝ)⁻¹ ^ N) = fun p => G 1 p + ∑ k ∈ Finset.range N, Δ k p := funext htele
    rw [hfun]
    calc eLpNorm (fun p => G 1 p + ∑ k ∈ Finset.range N, Δ k p) 3 ν
        ≤ eLpNorm (G 1) 3 ν + ∑ k ∈ Finset.range N, eLpNorm (Δ k) 3 ν := hsum_norm N
      _ ≤ ENNReal.ofReal (A0 * (μ univ).toReal ^ ((1 : ℝ) / 3)) +
            ∑ k ∈ Finset.range N, ENNReal.ofReal (A1 * r ^ k * (μ univ).toReal ^ ((1 : ℝ) / 3)) :=
          add_le_add hG1_norm (Finset.sum_le_sum fun k _ => hΔ_norm k)
      _ = ENNReal.ofReal (A0 * (μ univ).toReal ^ ((1 : ℝ) / 3) +
            ∑ k ∈ Finset.range N, A1 * r ^ k * (μ univ).toReal ^ ((1 : ℝ) / 3)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
            ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun k _ => by positivity)]
      _ ≤ ENNReal.ofReal ((A0 + A1 / (r - 1)) * r ^ N * (μ univ).toReal ^ ((1 : ℝ) / 3)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum_eq : ∑ k ∈ Finset.range N, A1 * r ^ k * (μ univ).toReal ^ ((1 : ℝ) / 3) =
              A1 * (∑ k ∈ Finset.range N, r ^ k) * (μ univ).toReal ^ ((1 : ℝ) / 3) := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hsum_eq]
          have hμp : 0 ≤ (μ univ).toReal ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ENNReal.toReal_nonneg _
          have hA0 : A0 * (μ univ).toReal ^ ((1 : ℝ) / 3) ≤ A0 * r ^ N * (μ univ).toReal ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1_le_rN) hμp
          have hA1 : A1 * (∑ k ∈ Finset.range N, r ^ k) * (μ univ).toReal ^ ((1 : ℝ) / 3) ≤
              A1 / (r - 1) * r ^ N * (μ univ).toReal ^ ((1 : ℝ) / 3) := by
            have h1 : A1 * (∑ k ∈ Finset.range N, r ^ k) ≤ A1 * (r ^ N / (r - 1)) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
            have h2 : A1 * (r ^ N / (r - 1)) = A1 / (r - 1) * r ^ N := by ring
            rw [h2] at h1
            exact mul_le_mul_of_nonneg_right h1 hμp
          linarith
  -- Cube both sides
  have hcube_final := ENNReal.rpow_le_rpow htot (by norm_num : (0 : ℝ) ≤ 3)
  rw [← hto_eLpNorm (G ((2 : ℝ)⁻¹ ^ N)) (continuous_gaussProj μ (by positivity))] at hcube_final
  have hlhs_eq : ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ u : ℝ,
      ENNReal.ofReal (gaussProj μ ((2 : ℝ)⁻¹ ^ N) φ u ^ 3) =
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, ∫⁻ u : ℝ, ENNReal.ofReal (|G ((2 : ℝ)⁻¹ ^ N) (φ, u)| ^ 3) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => lintegral_congr fun u => ?_
    dsimp only [G]
    rw [abs_of_nonneg (gaussProj_nonneg μ (by positivity) φ u)]
  rw [hlhs_eq]
  refine hcube_final.trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 3)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    Real.mul_rpow (by positivity) (by positivity), hrN]
  have h0 : (A0 + A1 / (r - 1)) ^ (3 : ℝ) = C := by
    dsimp only [C]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : ((((2 : ℝ)⁻¹ ^ N) ^ (-(0.005 : ℝ))) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) =
      ((2 : ℝ)⁻¹ ^ N) ^ (-(0.005 : ℝ)) := by
    rw [← Real.rpow_mul (Real.rpow_nonneg (by positivity) _)]
    norm_num
  have h2 : ((μ univ).toReal ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = (μ univ).toReal := by
    rw [← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  rw [h0, h1, h2]

/-- Averaged triple scalar-diameter bound in `E 2`:
for all `0 < a ≤ 3`,
`∫⁻ φ in (-π, π), μ³{(x, y₁, y₂) | |⟨e_φ, y₁ - x⟩| ≤ a ∧ |⟨e_φ, y₂ - x⟩| ≤ a} ≤ C * a^(1.995) * μ(univ)`. -/
private lemma lintegral_scalar_diam_le {R K : ℝ} (hR : 1 ≤ R) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (E 2)) [IsFiniteMeasure μ],
      μ (Metric.closedBall (0 : E 2) R)ᶜ = 0 →
      HasBallBoundE μ 1.4975 K →
      ∀ a : ℝ, 0 < a → a ≤ 3 →
        ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          (μ.prod (μ.prod μ))
            {p : E 2 × (E 2 × E 2) |
              |inner ℝ (unitDir2 φ) (p.2.1 - p.1)| ≤ a ∧
              |inner ℝ (unitDir2 φ) (p.2.2 - p.1)| ≤ a} ≤
        ENNReal.ofReal (C * a ^ (1.995 : ℝ) * (μ univ).toReal) := by
  obtain ⟨Ccube, hCcube_pos, hCcube⟩ := lintegral_gaussProj_cube_dyadic hR hK
  set c0 : ℝ := Real.exp (-(9 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi)) ^ 3
  have hc0_pos : 0 < c0 := by positivity
  set C_small : ℝ := c0⁻¹ * Ccube * (2 : ℝ) ^ (1.995 : ℝ)
  set C_big : ℝ := 2 * Real.pi * ((ballCoverCount 2 R : ℝ) * K) ^ 2 * (2 : ℝ) ^ (1.995 : ℝ)
  set C : ℝ := max C_small C_big
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun μ _ hsupp hbb a ha ha3 => ?_⟩
  by_cases ha1 : a ≤ 1
  · -- Pick `N : ℕ` such that `a ≤ 2⁻¹ ^ N < 2 * a`
    have hlt : ∃ N : ℕ, (2 : ℝ)⁻¹ ^ (N + 1) < a := by
      have ht : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ (N + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      exact ((tendsto_order.mp ht).2 a ha).exists
    set N : ℕ := Nat.find hlt
    set t : ℝ := (2 : ℝ)⁻¹ ^ N
    have ht_pos : 0 < t := by positivity
    have ha_le_t : a ≤ t := by
      by_cases hN0 : N = 0
      · simpa [t, hN0] using ha1
      · have hprev := Nat.find_min hlt (Nat.sub_lt (Nat.pos_of_ne_zero hN0) zero_lt_one)
        push Not at hprev
        have hNeq : Nat.find hlt - 1 + 1 = N := Nat.sub_add_cancel (Nat.pos_of_ne_zero hN0)
        rwa [hNeq] at hprev
    have ht_lt_2a : t < 2 * a := by
      have hspec : (2 : ℝ)⁻¹ ^ (N + 1) < a := Nat.find_spec hlt
      rw [pow_succ] at hspec
      dsimp only [t]; linarith
    -- For each φ, compare triple measure with `∫⁻ u, G_t(φ, u)^3`
    have hphi_le : ∀ φ : ℝ,
        ENNReal.ofReal (c0 * t ^ (-(2 : ℝ))) *
          (μ.prod (μ.prod μ))
            {p : E 2 × (E 2 × E 2) |
              |inner ℝ (unitDir2 φ) (p.2.1 - p.1)| ≤ a ∧
              |inner ℝ (unitDir2 φ) (p.2.2 - p.1)| ≤ a} ≤
        ∫⁻ u : ℝ, ENNReal.ofReal (gaussProj μ t φ u ^ 3) := by
      intro φ
      have hG3 : ∀ u : ℝ, ENNReal.ofReal (gaussProj μ t φ u ^ 3) =
          ∫⁻ p : E 2 × (E 2 × E 2), ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) p.1) u *
            gauss1DKernel t (inner ℝ (unitDir2 φ) p.2.1) u *
            gauss1DKernel t (inner ℝ (unitDir2 φ) p.2.2) u) ∂(μ.prod (μ.prod μ)) := by
        intro u
        have hG1 := ofReal_gaussProj_eq μ ht_pos φ u
        have hG1_ne : (∫⁻ x, ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) x) u) ∂μ) ≠ ⊤ := by
          rw [← hG1]; exact ENNReal.ofReal_ne_top
        have hpow3 : ENNReal.ofReal (gaussProj μ t φ u ^ 3) =
            (∫⁻ x, ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) x) u) ∂μ) *
            ((∫⁻ y₁, ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) y₁) u) ∂μ) *
              ∫⁻ y₂, ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) y₂) u) ∂μ) := by
          rw [pow_succ, pow_two, ENNReal.ofReal_mul (mul_nonneg (gaussProj_nonneg μ ht_pos φ u) (gaussProj_nonneg μ ht_pos φ u)),
            ENNReal.ofReal_mul (gaussProj_nonneg μ ht_pos φ u), hG1, mul_assoc]
        have hcont_p3 : Continuous (fun p : E 2 × (E 2 × E 2) =>
            ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) p.1) u *
              gauss1DKernel t (inner ℝ (unitDir2 φ) p.2.1) u *
              gauss1DKernel t (inner ℝ (unitDir2 φ) p.2.2) u)) :=
          ENNReal.continuous_ofReal.comp
            (((continuous_gauss1DKernel_comp t φ continuous_fst continuous_const).mul
              (continuous_gauss1DKernel_comp t φ (continuous_fst.comp continuous_snd) continuous_const)).mul
              (continuous_gauss1DKernel_comp t φ (continuous_snd.comp continuous_snd) continuous_const))
        rw [hpow3, lintegral_prod _ hcont_p3.measurable.aemeasurable]
        rw [← lintegral_mul_const' _ _ (ENNReal.mul_ne_top hG1_ne hG1_ne)]
        refine lintegral_congr fun x => ?_
        have hcont_p2 : Continuous (fun q : E 2 × E 2 =>
            ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) x) u *
              gauss1DKernel t (inner ℝ (unitDir2 φ) q.1) u *
              gauss1DKernel t (inner ℝ (unitDir2 φ) q.2) u)) :=
          ENNReal.continuous_ofReal.comp
            ((continuous_const.mul (continuous_gauss1DKernel_comp t φ continuous_fst continuous_const)).mul
              (continuous_gauss1DKernel_comp t φ continuous_snd continuous_const))
        rw [lintegral_prod _ hcont_p2.measurable.aemeasurable]
        rw [← lintegral_mul_const' _ _ hG1_ne, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y₁ => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y₂ => ?_
        rw [← ENNReal.ofReal_mul (gauss1DKernel_nonneg ht_pos _ u),
          ← ENNReal.ofReal_mul (gauss1DKernel_nonneg ht_pos _ u), mul_assoc]
      simp_rw [hG3]
      have hcont_swap : Continuous (Function.uncurry fun (u : ℝ) (p : E 2 × (E 2 × E 2)) =>
          ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) p.1) u *
            gauss1DKernel t (inner ℝ (unitDir2 φ) p.2.1) u *
            gauss1DKernel t (inner ℝ (unitDir2 φ) p.2.2) u)) :=
        ENNReal.continuous_ofReal.comp
          (((continuous_gauss1DKernel_comp t φ (continuous_fst.comp continuous_snd) continuous_fst).mul
            (continuous_gauss1DKernel_comp t φ ((continuous_fst.comp continuous_snd).comp continuous_snd) continuous_fst)).mul
            (continuous_gauss1DKernel_comp t φ ((continuous_snd.comp continuous_snd).comp continuous_snd) continuous_fst))
      rw [lintegral_lintegral_swap hcont_swap.measurable.aemeasurable]
      let S : Set (E 2 × (E 2 × E 2)) :=
        {p | |inner ℝ (unitDir2 φ) (p.2.1 - p.1)| ≤ a ∧ |inner ℝ (unitDir2 φ) (p.2.2 - p.1)| ≤ a}
      have hS_meas : MeasurableSet S := by
        change MeasurableSet ({p : E 2 × (E 2 × E 2) | |inner ℝ (unitDir2 φ) (p.2.1 - p.1)| ≤ a} ∩
          {p : E 2 × (E 2 × E 2) | |inner ℝ (unitDir2 φ) (p.2.2 - p.1)| ≤ a})
        exact (isClosed_le (continuous_abs.comp (continuous_const.inner ((continuous_fst.comp continuous_snd).sub continuous_fst))) continuous_const).measurableSet.inter
          (isClosed_le (continuous_abs.comp (continuous_const.inner ((continuous_snd.comp continuous_snd).sub continuous_fst))) continuous_const).measurableSet
      calc ENNReal.ofReal (c0 * t ^ (-(2 : ℝ))) * (μ.prod (μ.prod μ)) S
          = ∫⁻ _p in S, ENNReal.ofReal (c0 * t ^ (-(2 : ℝ))) ∂(μ.prod (μ.prod μ)) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ p in S, (∫⁻ u : ℝ, ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) p.1) u *
              gauss1DKernel t (inner ℝ (unitDir2 φ) p.2.1) u *
              gauss1DKernel t (inner ℝ (unitDir2 φ) p.2.2) u)) ∂(μ.prod (μ.prod μ)) := by
            refine setLIntegral_mono' hS_meas fun p hp => ?_
            set p0 : ℝ := inner ℝ (unitDir2 φ) p.1
            set p1 : ℝ := inner ℝ (unitDir2 φ) p.2.1
            set p2 : ℝ := inner ℝ (unitDir2 φ) p.2.2
            have hp1 : |p1 - p0| ≤ t := by
              have h := hp.1; rw [inner_sub_right] at h; exact h.trans ha_le_t
            have hp2 : |p2 - p0| ≤ t := by
              have h := hp.2; rw [inner_sub_right] at h; exact h.trans ha_le_t
            calc ENNReal.ofReal (c0 * t ^ (-(2 : ℝ)))
                = ENNReal.ofReal (Real.exp (-(9 / 2 : ℝ)) * (Real.sqrt (2 * Real.pi) * t)⁻¹ ^ 3) *
                    volume (Icc p0 (p0 + t)) := by
                  rw [Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; dsimp only [c0]
                  rw [mul_inv, mul_pow, inv_pow, inv_pow, Real.rpow_neg ht_pos.le, Real.rpow_two]
                  field_simp [ht_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
              _ = ∫⁻ _u in Icc p0 (p0 + t),
                    ENNReal.ofReal (Real.exp (-(9 / 2 : ℝ)) * (Real.sqrt (2 * Real.pi) * t)⁻¹ ^ 3) :=
                  (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ u in Icc p0 (p0 + t), ENNReal.ofReal (gauss1DKernel t p0 u *
                    gauss1DKernel t p1 u * gauss1DKernel t p2 u) := by
                  refine setLIntegral_mono' measurableSet_Icc fun u hu => ENNReal.ofReal_le_ofReal ?_
                  have hu0 : |p0 - u| ≤ t := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
                  have hu1 : |p1 - u| ≤ 2 * t := by
                    calc |p1 - u| = |(p1 - p0) + (p0 - u)| := by ring_nf
                      _ ≤ |p1 - p0| + |p0 - u| := abs_add_le _ _
                      _ ≤ 2 * t := by linarith
                  have hu2 : |p2 - u| ≤ 2 * t := by
                    calc |p2 - u| = |(p2 - p0) + (p0 - u)| := by ring_nf
                      _ ≤ |p2 - p0| + |p0 - u| := abs_add_le _ _
                      _ ≤ 2 * t := by linarith
                  have hsq0 : (p0 - u) ^ 2 ≤ t ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu0 2
                  have hsq1 : (p1 - u) ^ 2 ≤ 4 * t ^ 2 := by
                    rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) hu1 2; linarith
                  have hsq2 : (p2 - u) ^ 2 ≤ 4 * t ^ 2 := by
                    rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) hu2 2; linarith
                  unfold gauss1DKernel
                  have hprod : ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(p0 - u) ^ 2 / (2 * t ^ 2))) *
                      ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(p1 - u) ^ 2 / (2 * t ^ 2))) *
                      ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(p2 - u) ^ 2 / (2 * t ^ 2))) =
                      Real.exp (-((p0 - u) ^ 2 + (p1 - u) ^ 2 + (p2 - u) ^ 2) / (2 * t ^ 2)) *
                        (Real.sqrt (2 * Real.pi) * t)⁻¹ ^ 3 := by
                    calc ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(p0 - u) ^ 2 / (2 * t ^ 2))) *
                          ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(p1 - u) ^ 2 / (2 * t ^ 2))) *
                          ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(p2 - u) ^ 2 / (2 * t ^ 2)))
                        = (Real.exp (-(p0 - u) ^ 2 / (2 * t ^ 2)) * Real.exp (-(p1 - u) ^ 2 / (2 * t ^ 2)) *
                            Real.exp (-(p2 - u) ^ 2 / (2 * t ^ 2))) * (Real.sqrt (2 * Real.pi) * t)⁻¹ ^ 3 := by ring
                      _ = Real.exp (-((p0 - u) ^ 2 + (p1 - u) ^ 2 + (p2 - u) ^ 2) / (2 * t ^ 2)) *
                            (Real.sqrt (2 * Real.pi) * t)⁻¹ ^ 3 := by
                          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
                  rw [hprod]
                  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
                  rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
                  nlinarith
              _ ≤ ∫⁻ u : ℝ, ENNReal.ofReal (gauss1DKernel t p0 u *
                    gauss1DKernel t p1 u * gauss1DKernel t p2 u) :=
                  setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ p : E 2 × (E 2 × E 2), (∫⁻ u : ℝ, ENNReal.ofReal (gauss1DKernel t (inner ℝ (unitDir2 φ) p.1) u *
              gauss1DKernel t (inner ℝ (unitDir2 φ) p.2.1) u *
              gauss1DKernel t (inner ℝ (unitDir2 φ) p.2.2) u)) ∂(μ.prod (μ.prod μ)) :=
            setLIntegral_le_lintegral _ _
    have hmul_int : ENNReal.ofReal (c0 * t ^ (-(2 : ℝ))) *
        (∫⁻ φ in Ioo (-Real.pi) Real.pi,
          (μ.prod (μ.prod μ))
            {p : E 2 × (E 2 × E 2) |
              |inner ℝ (unitDir2 φ) (p.2.1 - p.1)| ≤ a ∧
              |inner ℝ (unitDir2 φ) (p.2.2 - p.1)| ≤ a}) ≤
        ENNReal.ofReal (Ccube * t ^ (-(0.005 : ℝ)) * (μ univ).toReal) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (setLIntegral_mono' measurableSet_Ioo fun φ _ => hphi_le φ).trans
        (hCcube μ hsupp hbb N)
    -- Multiply by `(c0 * t ^ (-2))⁻¹ = c0⁻¹ * t^2`
    have hinv_mul : ENNReal.ofReal (c0⁻¹ * t ^ 2) * ENNReal.ofReal (c0 * t ^ (-(2 : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h1 : c0⁻¹ * t ^ 2 * (c0 * t ^ (-(2 : ℝ))) = 1 := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_two]; field_simp [hc0_pos.ne', ht_pos.ne']
      rw [h1, ENNReal.ofReal_one]
    calc ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          (μ.prod (μ.prod μ))
            {p : E 2 × (E 2 × E 2) |
              |inner ℝ (unitDir2 φ) (p.2.1 - p.1)| ≤ a ∧
              |inner ℝ (unitDir2 φ) (p.2.2 - p.1)| ≤ a}
        = ENNReal.ofReal (c0⁻¹ * t ^ 2) * (ENNReal.ofReal (c0 * t ^ (-(2 : ℝ))) * _) := by
          rw [← mul_assoc, hinv_mul, one_mul]
      _ ≤ ENNReal.ofReal (c0⁻¹ * t ^ 2) *
            ENNReal.ofReal (Ccube * t ^ (-(0.005 : ℝ)) * (μ univ).toReal) := by gcongr
      _ = ENNReal.ofReal (c0⁻¹ * Ccube * t ^ (1.995 : ℝ) * (μ univ).toReal) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have htpow : t ^ 2 * t ^ (-(0.005 : ℝ)) = t ^ (1.995 : ℝ) := by
            rw [← Real.rpow_two, ← Real.rpow_add ht_pos]; congr 1; norm_num
          calc c0⁻¹ * t ^ 2 * (Ccube * t ^ (-(0.005 : ℝ)) * (μ univ).toReal)
              = c0⁻¹ * Ccube * (t ^ 2 * t ^ (-(0.005 : ℝ))) * (μ univ).toReal := by ring
            _ = c0⁻¹ * Ccube * t ^ (1.995 : ℝ) * (μ univ).toReal := by rw [htpow]
      _ ≤ ENNReal.ofReal (C * a ^ (1.995 : ℝ) * (μ univ).toReal) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have htp : t ^ (1.995 : ℝ) ≤ (2 : ℝ) ^ (1.995 : ℝ) * a ^ (1.995 : ℝ) := by
            rw [← Real.mul_rpow (by norm_num) ha.le]
            exact Real.rpow_le_rpow ht_pos.le ht_lt_2a.le (by norm_num)
          have hC1 : C_small ≤ C := le_max_left _ _
          have hμ0 : 0 ≤ (μ univ).toReal := ENNReal.toReal_nonneg
          calc c0⁻¹ * Ccube * t ^ (1.995 : ℝ) * (μ univ).toReal
              ≤ c0⁻¹ * Ccube * ((2 : ℝ) ^ (1.995 : ℝ) * a ^ (1.995 : ℝ)) * (μ univ).toReal := by gcongr
            _ = C_small * a ^ (1.995 : ℝ) * (μ univ).toReal := by dsimp only [C_small]; ring
            _ ≤ C * a ^ (1.995 : ℝ) * (μ univ).toReal := by gcongr
  · -- Case `1 < a ≤ 3`: trivial upper bound by `2π * μ(univ)^3 ≤ 2π * (N_R * K)^2 * μ(univ)`
    push Not at ha1
    have huniv := hasBallBoundE_univ_le_const hR hK.le hsupp hbb
    have hap : (1 : ℝ) ≤ a ^ (1.995 : ℝ) := Real.one_le_rpow ha1.le (by norm_num)
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (1.995 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    calc ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          (μ.prod (μ.prod μ))
            {p : E 2 × (E 2 × E 2) |
              |inner ℝ (unitDir2 φ) (p.2.1 - p.1)| ≤ a ∧
              |inner ℝ (unitDir2 φ) (p.2.2 - p.1)| ≤ a}
        ≤ ∫⁻ _φ in Ioo (-Real.pi) Real.pi, (μ.prod (μ.prod μ)) univ :=
          setLIntegral_mono' measurableSet_Ioo fun _ _ => measure_mono (subset_univ _)
      _ = ENNReal.ofReal (2 * Real.pi) * (μ univ * (μ univ * μ univ)) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
            ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod, mul_comm]
      _ ≤ ENNReal.ofReal (2 * Real.pi) *
            (ENNReal.ofReal ((ballCoverCount 2 R : ℝ) * K) *
              (ENNReal.ofReal ((ballCoverCount 2 R : ℝ) * K) * μ univ)) := by
          gcongr
      _ = ENNReal.ofReal (2 * Real.pi * ((ballCoverCount 2 R : ℝ) * K) ^ 2 * (μ univ).toReal) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal (measure_lt_top μ univ).ne]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C * a ^ (1.995 : ℝ) * (μ univ).toReal) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hC2 : C_big ≤ C := le_max_right _ _
          have hμ0 : 0 ≤ (μ univ).toReal := ENNReal.toReal_nonneg
          calc 2 * Real.pi * ((ballCoverCount 2 R : ℝ) * K) ^ 2 * (μ univ).toReal
              ≤ 2 * Real.pi * ((ballCoverCount 2 R : ℝ) * K) ^ 2 * (2 : ℝ) ^ (1.995 : ℝ) *
                  a ^ (1.995 : ℝ) * (μ univ).toReal := by
                have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1.995 : ℝ) * a ^ (1.995 : ℝ) := by nlinarith
                have hnn : 0 ≤ 2 * Real.pi * ((ballCoverCount 2 R : ℝ) * K) ^ 2 * (μ univ).toReal := by positivity
                nlinarith
            _ = C_big * a ^ (1.995 : ℝ) * (μ univ).toReal := by dsimp only [C_big]
            _ ≤ C * a ^ (1.995 : ℝ) * (μ univ).toReal := by gcongr

/-- Twice the signed triangle area in `E 2`: `|det(y₁ - x, y₂ - x)|`. -/
private def tri2 (x y₁ y₂ : E 2) : ℝ :=
  |(y₁ 0 - x 0) * (y₂ 1 - x 1) - (y₁ 1 - x 1) * (y₂ 0 - x 0)|

private lemma tri2_nonneg (x y₁ y₂ : E 2) : 0 ≤ tri2 x y₁ y₂ := abs_nonneg _

private lemma tri2_symm (x y₁ y₂ : E 2) : tri2 x y₁ y₂ = tri2 x y₂ y₁ := by
  unfold tri2; rw [← abs_neg]; congr 1; ring

private lemma continuous_tri2 : Continuous (fun p : E 2 × (E 2 × E 2) => tri2 p.1 p.2.1 p.2.2) := by
  unfold tri2
  have hc : ∀ i : Fin 2, Continuous (fun v : E 2 => v i) := fun i => PiLp.continuous_apply 2 _ i
  exact (((((hc 0).comp (continuous_fst.comp continuous_snd)).sub ((hc 0).comp continuous_fst)).mul
    (((hc 1).comp (continuous_snd.comp continuous_snd)).sub ((hc 1).comp continuous_fst))).sub
    ((((hc 1).comp (continuous_fst.comp continuous_snd)).sub ((hc 1).comp continuous_fst)).mul
    (((hc 0).comp (continuous_snd.comp continuous_snd)).sub ((hc 0).comp continuous_fst)))).abs

/-- For any nonzero vector `v₁ ∈ E 2`, there is an angle `φ₀ ∈ [-π, π]` whose unit vector
`unitDir2 φ₀` is orthogonal to `v₁`, and `|⟨unitDir2 φ₀, v₂⟩| = |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / ‖v₁‖`. -/
private lemma exists_perp_unitDir2 {v₁ : E 2} (hv₁ : v₁ ≠ 0) :
    ∃ φ₀ ∈ Icc (-Real.pi) Real.pi,
      inner ℝ (unitDir2 φ₀) v₁ = 0 ∧
      ∀ v₂ : E 2, |inner ℝ (unitDir2 φ₀) v₂| = |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / ‖v₁‖ := by
  have hnorm : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁
  set z : ℂ := ⟨-(v₁ 1) / ‖v₁‖, (v₁ 0) / ‖v₁‖⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z]
    have hvsq : (v₁ 0) ^ 2 + (v₁ 1) ^ 2 = ‖v₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
    have h1 : -(v₁ 1) / ‖v₁‖ * (-(v₁ 1) / ‖v₁‖) + v₁ 0 / ‖v₁‖ * (v₁ 0 / ‖v₁‖) = 1 := by
      field_simp [hnorm.ne']; linarith
    rw [h1, Real.sqrt_one]
  set φ₀ : ℝ := Complex.arg z
  have hφ₀_mem : φ₀ ∈ Icc (-Real.pi) Real.pi :=
    ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hcos : Real.cos φ₀ = -(v₁ 1) / ‖v₁‖ := by
    have := Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm)
    rw [hz_norm, div_one] at this; exact this
  have hsin : Real.sin φ₀ = (v₁ 0) / ‖v₁‖ := by
    have := Complex.sin_arg z
    rw [hz_norm, div_one] at this; exact this
  refine ⟨φ₀, hφ₀_mem, ?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [unitDir2, hcos, hsin]; ring
  · intro v₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [unitDir2, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, hcos, hsin]
    have heq : v₂ 0 * (-(v₁ 1) / ‖v₁‖) + v₂ 1 * (v₁ 0 / ‖v₁‖) = (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) / ‖v₁‖ := by
      ring
    rw [heq, abs_div, abs_of_pos hnorm]

private lemma norm_unitDir2_sub_le (φ₁ φ₂ : ℝ) : ‖unitDir2 φ₁ - unitDir2 φ₂‖ ≤ |φ₁ - φ₂| := by
  have h1 : ‖unitDir2 φ₁ - unitDir2 φ₂‖ ^ 2 = 2 - 2 * Real.cos (φ₁ - φ₂) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, unitDir2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.cos_sub]
    have hcs1 := Real.cos_sq_add_sin_sq φ₁
    have hcs2 := Real.cos_sq_add_sin_sq φ₂
    nlinarith
  have h2 : 2 - 2 * Real.cos (φ₁ - φ₂) ≤ (φ₁ - φ₂) ^ 2 := by
    have hhalf : 2 - 2 * Real.cos (φ₁ - φ₂) = 4 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 := by
      have hc := Real.cos_two_mul ((φ₁ - φ₂) / 2)
      rw [show 2 * ((φ₁ - φ₂) / 2) = φ₁ - φ₂ by ring] at hc
      have hcs := Real.cos_sq_add_sin_sq ((φ₁ - φ₂) / 2)
      nlinarith
    rw [hhalf]
    have hsin : |Real.sin ((φ₁ - φ₂) / 2)| ≤ |(φ₁ - φ₂) / 2| := Real.abs_sin_le_abs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs, sq_abs] at hsq
    nlinarith
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (abs_nonneg _), h1, sq_abs]
  exact Real.sqrt_le_sqrt h2

/-- Planar triangle small-area measure bound:
`μ³{(x, y₁, y₂) : tri2 x y₁ y₂ ≤ ε} ≤ C * ε^(0.995) * μ(univ)` for all `0 < ε ≤ 1`. -/
private lemma measure_tri2_le {R K : ℝ} (hR : 1 ≤ R) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (E 2)) [IsFiniteMeasure μ],
      μ (Metric.closedBall (0 : E 2) R)ᶜ = 0 →
      HasBallBoundE μ 1.4975 K →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (μ.prod (μ.prod μ)) {p : E 2 × (E 2 × E 2) | tri2 p.1 p.2.1 p.2.2 ≤ ε} ≤
        ENNReal.ofReal (C * ε ^ (0.995 : ℝ) * (μ univ).toReal) := by
  obtain ⟨Cs, hCs_pos, hCs⟩ := lintegral_scalar_diam_le hR hK
  set q : ℝ := (2 : ℝ) ^ (-(0.005 : ℝ))
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set C : ℝ := K ^ 2 + 2 * Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) * (1 - q)⁻¹
  refine ⟨C, by positivity, fun μ _ hsupp hbb ε hε hε1 => ?_⟩
  set μ3 : Measure (E 2 × (E 2 × E 2)) := μ.prod (μ.prod μ)
  -- Support of `μ3` is inside `(closedBall 0 R)^3`, where `‖y_i - x‖ ≤ 2 R`
  let B_R : Set (E 2) := Metric.closedBall (0 : E 2) R
  let S_all : Set (E 2 × (E 2 × E 2)) :=
    {p | tri2 p.1 p.2.1 p.2.2 ≤ ε ∧ p.1 ∈ B_R ∧ p.2.1 ∈ B_R ∧ p.2.2 ∈ B_R}
  have hcompl_zero : μ3 ({p | tri2 p.1 p.2.1 p.2.2 ≤ ε} \ S_all) = 0 := by
    have hsub : {p : E 2 × (E 2 × E 2) | tri2 p.1 p.2.1 p.2.2 ≤ ε} \ S_all ⊆
        (B_Rᶜ ×ˢ univ) ∪ (univ ×ˢ (B_Rᶜ ×ˢ univ)) ∪ (univ ×ˢ (univ ×ˢ B_Rᶜ)) := by
      intro p ⟨hp1, hp2⟩
      by_contra h
      simp only [mem_union, mem_prod, mem_univ, mem_compl_iff, true_and, and_true, not_or, not_not] at h
      exact hp2 ⟨hp1, h.1.1, h.1.2, h.2⟩
    refine measure_mono_null hsub ?_
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · rw [Measure.prod_prod, hsupp, zero_mul]
    · rw [Measure.prod_prod, Measure.prod_prod, hsupp, zero_mul, mul_zero]
    · rw [Measure.prod_prod, Measure.prod_prod, hsupp, mul_zero, mul_zero]
  have hred : μ3 {p | tri2 p.1 p.2.1 p.2.2 ≤ ε} ≤ μ3 S_all := by
    calc μ3 {p | tri2 p.1 p.2.1 p.2.2 ≤ ε}
        ≤ μ3 (S_all ∪ ({p | tri2 p.1 p.2.1 p.2.2 ≤ ε} \ S_all)) :=
          measure_mono (fun p hp => by by_cases h : p ∈ S_all <;> simp [hp, h])
      _ ≤ μ3 S_all + μ3 ({p | tri2 p.1 p.2.1 p.2.2 ≤ ε} \ S_all) := measure_union_le _ _
      _ = μ3 S_all := by rw [hcompl_zero, add_zero]
  -- Split `S_all` into small diameter `max ≤ √ε` and dyadic diameter bins `D_j = 2 R * 2^(-j)`
  let S_small : Set (E 2 × (E 2 × E 2)) :=
    {p | ‖p.2.1 - p.1‖ ≤ Real.sqrt ε ∧ ‖p.2.2 - p.1‖ ≤ Real.sqrt ε}
  let D : ℕ → ℝ := fun j => 2 * R * (2 : ℝ)⁻¹ ^ j
  let S_bin1 : ℕ → Set (E 2 × (E 2 × E 2)) := fun j =>
    {p | tri2 p.1 p.2.1 p.2.2 ≤ ε ∧ D j / 2 < ‖p.2.1 - p.1‖ ∧
      ‖p.2.1 - p.1‖ ≤ D j ∧ ‖p.2.2 - p.1‖ ≤ D j ∧ Real.sqrt ε ≤ D j}
  let S_bin2 : ℕ → Set (E 2 × (E 2 × E 2)) := fun j =>
    {p | tri2 p.1 p.2.1 p.2.2 ≤ ε ∧ D j / 2 < ‖p.2.2 - p.1‖ ∧
      ‖p.2.1 - p.1‖ ≤ D j ∧ ‖p.2.2 - p.1‖ ≤ D j ∧ Real.sqrt ε ≤ D j}
  have hcov : S_all ⊆ S_small ∪ (⋃ j : ℕ, S_bin1 j) ∪ (⋃ j : ℕ, S_bin2 j) := by
    intro p ⟨htri, hx, hy1, hy2⟩
    set m : ℝ := max ‖p.2.1 - p.1‖ ‖p.2.2 - p.1‖
    by_cases hm : m ≤ Real.sqrt ε
    · exact Or.inl (Or.inl ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩)
    · push Not at hm
      have hm_le : m ≤ 2 * R := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx hy1 hy2
        exact max_le ((norm_sub_le _ _).trans (by linarith)) ((norm_sub_le _ _).trans (by linarith))
      have hm_pos : 0 < m := lt_of_le_of_lt (Real.sqrt_nonneg _) hm
      have hex : ∃ j : ℕ, D j / 2 < m := by
        have ht : Tendsto (fun j : ℕ => D j / 2) atTop (nhds 0) := by
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul (2 * R)
          simpa [D] using this.div_const 2
        exact ((tendsto_order.mp ht).2 m hm_pos).exists
      set j : ℕ := Nat.find hex
      have hj_lo : D j / 2 < m := Nat.find_spec hex
      have hj_hi : m ≤ D j := by
        by_cases hj0 : j = 0
        · simpa [D, hj0] using hm_le
        · have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one)
          push Not at hprev
          have hDeq : D (Nat.find hex - 1) / 2 = D j := by
            dsimp only [D]
            have h1 : (2 : ℝ)⁻¹ ^ (Nat.find hex - 1) * (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ j := by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
            rw [div_eq_mul_inv, mul_assoc, h1]
          rwa [hDeq] at hprev
      have hDj_ge : Real.sqrt ε ≤ D j := hm.le.trans hj_hi
      have h1_le : ‖p.2.1 - p.1‖ ≤ D j := (le_max_left _ _).trans hj_hi
      have h2_le : ‖p.2.2 - p.1‖ ≤ D j := (le_max_right _ _).trans hj_hi
      dsimp only [m] at hj_lo
      rcases le_total ‖p.2.2 - p.1‖ ‖p.2.1 - p.1‖ with hle | hle
      · rw [max_eq_left hle] at hj_lo
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, htri, hj_lo, h1_le, h2_le, hDj_ge⟩))
      · rw [max_eq_right hle] at hj_lo
        exact Or.inr (mem_iUnion.mpr ⟨j, htri, hj_lo, h1_le, h2_le, hDj_ge⟩)
  -- Bound `μ3 S_small`
  have hsmall_bd : μ3 S_small ≤ ENNReal.ofReal (K ^ 2 * ε ^ (0.995 : ℝ) * (μ univ).toReal) := by
    have hS_meas : MeasurableSet S_small := by
      change MeasurableSet ({p : E 2 × (E 2 × E 2) | ‖p.2.1 - p.1‖ ≤ Real.sqrt ε} ∩
        {p : E 2 × (E 2 × E 2) | ‖p.2.2 - p.1‖ ≤ Real.sqrt ε})
      exact (isClosed_le ((continuous_fst.comp continuous_snd).sub continuous_fst).norm continuous_const).measurableSet.inter
        (isClosed_le ((continuous_snd.comp continuous_snd).sub continuous_fst).norm continuous_const).measurableSet
    rw [Measure.prod_apply hS_meas]
    have hsec : ∀ x : E 2,
        (μ.prod μ) (Prod.mk x ⁻¹' S_small) ≤ ENNReal.ofReal (K ^ 2 * ε ^ (0.995 : ℝ)) := by
      intro x
      have hpre : Prod.mk x ⁻¹' S_small =
          Metric.closedBall x (Real.sqrt ε) ×ˢ Metric.closedBall x (Real.sqrt ε) := by
        ext q; simp [S_small, Metric.mem_closedBall, dist_eq_norm]
      rw [hpre, Measure.prod_prod]
      have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have hsq_le1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
      calc μ (Metric.closedBall x (Real.sqrt ε)) * μ (Metric.closedBall x (Real.sqrt ε))
          ≤ ENNReal.ofReal (K * (Real.sqrt ε) ^ (1.4975 : ℝ)) *
              ENNReal.ofReal (K * (Real.sqrt ε) ^ (1.4975 : ℝ)) :=
            mul_le_mul' (hbb x _ hsq_pos hsq_le1) (hbb x _ hsq_pos hsq_le1)
        _ = ENNReal.ofReal (K ^ 2 * ε ^ (1.4975 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow : (Real.sqrt ε) ^ (1.4975 : ℝ) * (Real.sqrt ε) ^ (1.4975 : ℝ) = ε ^ (1.4975 : ℝ) := by
              rw [← Real.mul_rpow hsq_pos.le hsq_pos.le, Real.mul_self_sqrt hε.le]
            calc K * (Real.sqrt ε) ^ (1.4975 : ℝ) * (K * (Real.sqrt ε) ^ (1.4975 : ℝ))
                = K ^ 2 * ((Real.sqrt ε) ^ (1.4975 : ℝ) * (Real.sqrt ε) ^ (1.4975 : ℝ)) := by ring
              _ = K ^ 2 * ε ^ (1.4975 : ℝ) := by rw [hpow]
        _ ≤ ENNReal.ofReal (K ^ 2 * ε ^ (0.995 : ℝ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hεp : ε ^ (1.4975 : ℝ) ≤ ε ^ (0.995 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
            exact mul_le_mul_of_nonneg_left hεp (sq_nonneg K)
    calc ∫⁻ x, (μ.prod μ) (Prod.mk x ⁻¹' S_small) ∂μ
        ≤ ∫⁻ _x, ENNReal.ofReal (K ^ 2 * ε ^ (0.995 : ℝ)) ∂μ := lintegral_mono hsec
      _ = ENNReal.ofReal (K ^ 2 * ε ^ (0.995 : ℝ) * (μ univ).toReal) := by
          rw [lintegral_const]
          conv_lhs => rw [← ENNReal.ofReal_toReal (measure_lt_top μ univ).ne]
          rw [← ENNReal.ofReal_mul (by positivity)]
  -- Bound `μ3 (S_bin1 j)` for each `j`
  have hbin1_bd : ∀ j : ℕ, μ3 (S_bin1 j) ≤
      ENNReal.ofReal (Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) * q ^ j *
        ε ^ (0.995 : ℝ) * (μ univ).toReal) := by
    intro j
    by_cases hDj : Real.sqrt ε ≤ D j
    · have hDj_pos : 0 < D j := by dsimp only [D]; positivity
      set δ : ℝ := ε / (D j) ^ 2
      have hδ_pos : 0 < δ := by positivity
      have hδ_le1 : δ ≤ 1 := by
        dsimp only [δ]
        rw [div_le_one (sq_pos_of_pos hDj_pos)]
        have := pow_le_pow_left₀ (Real.sqrt_nonneg ε) hDj 2
        rwa [Real.sq_sqrt hε.le] at this
      set a : ℝ := 3 * ε / D j
      have ha_pos : 0 < a := by positivity
      have ha_le3 : a ≤ 3 := by
        dsimp only [a]
        have h1 : ε / D j ≤ Real.sqrt ε := by
          rw [div_le_iff₀ hDj_pos]
          have := mul_le_mul_of_nonneg_left hDj (Real.sqrt_nonneg ε)
          rwa [Real.mul_self_sqrt hε.le] at this
        have h2 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
        have h3 : ε / D j ≤ 1 := h1.trans h2
        calc 3 * ε / D j = 3 * (ε / D j) := by ring
          _ ≤ 3 * 1 := by linarith
          _ = 3 := by ring
      -- For every `p ∈ S_bin1 j`, the set of good `φ ∈ (-π, π)` has measure `≥ δ`
      let Egood : Set (ℝ × (E 2 × (E 2 × E 2))) :=
        {q | |inner ℝ (unitDir2 q.1) (q.2.2.1 - q.2.1)| ≤ a ∧
          |inner ℝ (unitDir2 q.1) (q.2.2.2 - q.2.1)| ≤ a}
      have hEgood_meas : MeasurableSet Egood := by
        have h1 : MeasurableSet {q : ℝ × (E 2 × (E 2 × E 2)) | |inner ℝ (unitDir2 q.1) (q.2.2.1 - q.2.1)| ≤ a} :=
          (isClosed_le (continuous_abs.comp ((continuous_unitDir2.comp continuous_fst).inner
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub (continuous_fst.comp continuous_snd))))
            continuous_const).measurableSet
        have h2 : MeasurableSet {q : ℝ × (E 2 × (E 2 × E 2)) | |inner ℝ (unitDir2 q.1) (q.2.2.2 - q.2.1)| ≤ a} :=
          (isClosed_le (continuous_abs.comp ((continuous_unitDir2.comp continuous_fst).inner
            ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub (continuous_fst.comp continuous_snd))))
            continuous_const).measurableSet
        exact h1.inter h2
      have hgood_len : ∀ p ∈ S_bin1 j,
          ENNReal.ofReal δ ≤ volume {φ ∈ Ioo (-Real.pi) Real.pi | (φ, p) ∈ Egood} := by
        intro p ⟨htri, h1_lo, h1_hi, h2_hi, _⟩
        have hv1_ne : p.2.1 - p.1 ≠ 0 := by
          intro h0; rw [h0, norm_zero] at h1_lo; linarith
        obtain ⟨φ₀, hφ₀_mem, hperp1, hperp2⟩ := exists_perp_unitDir2 hv1_ne
        have hδ_lt_pi : δ ≤ Real.pi := hδ_le1.trans (by linarith [Real.pi_gt_three])
        -- Pick subinterval of length `δ` inside `Ioo (-π) π` around `φ₀`
        have hex_sub : ∃ I : Set ℝ, I ⊆ {φ ∈ Ioo (-Real.pi) Real.pi | (φ, p) ∈ Egood} ∧
            volume I = ENNReal.ofReal δ := by
          have hcheck : ∀ φ : ℝ, |φ - φ₀| ≤ δ → (φ, p) ∈ Egood := by
            intro φ hφ
            have hnorm_diff : ‖unitDir2 φ - unitDir2 φ₀‖ ≤ δ :=
              (norm_unitDir2_sub_le φ φ₀).trans hφ
            constructor
            · calc |inner ℝ (unitDir2 φ) (p.2.1 - p.1)|
                  = |inner ℝ (unitDir2 φ - unitDir2 φ₀) (p.2.1 - p.1)| := by
                    rw [inner_sub_left, hperp1, sub_zero]
                _ ≤ ‖unitDir2 φ - unitDir2 φ₀‖ * ‖p.2.1 - p.1‖ := abs_real_inner_le_norm _ _
                _ ≤ δ * D j := mul_le_mul hnorm_diff h1_hi (norm_nonneg _) hδ_pos.le
                _ = ε / D j := by dsimp only [δ]; field_simp [hDj_pos.ne']
                _ ≤ a := by
                    dsimp only [a]
                    have hnn : 0 ≤ ε / D j := div_nonneg hε.le hDj_pos.le
                    have h3eq : 3 * ε / D j = 3 * (ε / D j) := by ring
                    linarith
            · have h2_0 : |inner ℝ (unitDir2 φ₀) (p.2.2 - p.1)| ≤ 2 * ε / D j := by
                rw [hperp2 (p.2.2 - p.1)]
                have htri_eq : |(p.2.1 - p.1) 0 * (p.2.2 - p.1) 1 - (p.2.1 - p.1) 1 * (p.2.2 - p.1) 0| =
                    tri2 p.1 p.2.1 p.2.2 := by
                  unfold tri2; simp
                rw [htri_eq]
                calc tri2 p.1 p.2.1 p.2.2 / ‖p.2.1 - p.1‖
                    ≤ ε / (D j / 2) := by
                      exact div_le_div₀ hε.le htri (by positivity) h1_lo.le
                  _ = 2 * ε / D j := by ring
              have h2_diff : |inner ℝ (unitDir2 φ - unitDir2 φ₀) (p.2.2 - p.1)| ≤ ε / D j := by
                calc |inner ℝ (unitDir2 φ - unitDir2 φ₀) (p.2.2 - p.1)|
                    ≤ ‖unitDir2 φ - unitDir2 φ₀‖ * ‖p.2.2 - p.1‖ := abs_real_inner_le_norm _ _
                  _ ≤ δ * D j := mul_le_mul hnorm_diff h2_hi (norm_nonneg _) hδ_pos.le
                  _ = ε / D j := by dsimp only [δ]; field_simp [hDj_pos.ne']
              calc |inner ℝ (unitDir2 φ) (p.2.2 - p.1)|
                  = |inner ℝ (unitDir2 φ₀) (p.2.2 - p.1) +
                      inner ℝ (unitDir2 φ - unitDir2 φ₀) (p.2.2 - p.1)| := by
                    rw [inner_sub_left]; ring_nf
                _ ≤ |inner ℝ (unitDir2 φ₀) (p.2.2 - p.1)| +
                      |inner ℝ (unitDir2 φ - unitDir2 φ₀) (p.2.2 - p.1)| := abs_add_le _ _
                _ ≤ 2 * ε / D j + ε / D j := add_le_add h2_0 h2_diff
                _ = a := by dsimp only [a]; ring
          rcases le_or_gt φ₀ 0 with hφ0 | hφ0
          · refine ⟨Ioo φ₀ (φ₀ + δ), ?_, ?_⟩
            · intro φ ⟨h1, h2⟩
              refine ⟨⟨by linarith [hφ₀_mem.1], by linarith⟩, hcheck φ ?_⟩
              rw [abs_le]; constructor <;> linarith
            · rw [Real.volume_Ioo, add_sub_cancel_left]
          · refine ⟨Ioo (φ₀ - δ) φ₀, ?_, ?_⟩
            · intro φ ⟨h1, h2⟩
              refine ⟨⟨by linarith, by linarith [hφ₀_mem.2]⟩, hcheck φ ?_⟩
              rw [abs_le]; constructor <;> linarith
            · rw [Real.volume_Ioo, sub_sub_cancel]
        rcases hex_sub with ⟨I, hIsub, hIvol⟩
        rw [← hIvol]; exact measure_mono hIsub
      -- Tonelli on `Ioo (-π) π × (E 2)^3`
      have hS_bin1_meas : MeasurableSet (S_bin1 j) := by
        have h1 : MeasurableSet {p : E 2 × (E 2 × E 2) | tri2 p.1 p.2.1 p.2.2 ≤ ε} :=
          (isClosed_le continuous_tri2 continuous_const).measurableSet
        have h2 : MeasurableSet {p : E 2 × (E 2 × E 2) | D j / 2 < ‖p.2.1 - p.1‖} :=
          (isOpen_lt continuous_const ((continuous_fst.comp continuous_snd).sub continuous_fst).norm).measurableSet
        have h3 : MeasurableSet {p : E 2 × (E 2 × E 2) | ‖p.2.1 - p.1‖ ≤ D j} :=
          (isClosed_le ((continuous_fst.comp continuous_snd).sub continuous_fst).norm continuous_const).measurableSet
        have h4 : MeasurableSet {p : E 2 × (E 2 × E 2) | ‖p.2.2 - p.1‖ ≤ D j} :=
          (isClosed_le ((continuous_snd.comp continuous_snd).sub continuous_fst).norm continuous_const).measurableSet
        have h5 : MeasurableSet {p : E 2 × (E 2 × E 2) | Real.sqrt ε ≤ D j} :=
          MeasurableSet.const _
        exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
      let oneF : ℝ × (E 2 × (E 2 × E 2)) → ℝ≥0∞ := fun _ => 1
      have hton : ENNReal.ofReal δ * μ3 (S_bin1 j) ≤
          ∫⁻ φ in Ioo (-Real.pi) Real.pi,
            μ3 {p : E 2 × (E 2 × E 2) |
              |inner ℝ (unitDir2 φ) (p.2.1 - p.1)| ≤ a ∧
              |inner ℝ (unitDir2 φ) (p.2.2 - p.1)| ≤ a} := by
        calc ENNReal.ofReal δ * μ3 (S_bin1 j)
            = ∫⁻ _p in S_bin1 j, ENNReal.ofReal δ ∂μ3 := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ p in S_bin1 j, (∫⁻ φ in Ioo (-Real.pi) Real.pi, Egood.indicator oneF (φ, p)) ∂μ3 := by
              refine setLIntegral_mono' hS_bin1_meas fun p hp => ?_
              have hind : ∫⁻ φ in Ioo (-Real.pi) Real.pi, Egood.indicator oneF (φ, p) =
                  volume {φ ∈ Ioo (-Real.pi) Real.pi | (φ, p) ∈ Egood} := by
                have heq : ∀ φ : ℝ, Egood.indicator oneF (φ, p) =
                    ({φ : ℝ | (φ, p) ∈ Egood}).indicator (fun _ => (1 : ℝ≥0∞)) φ := fun φ => by
                  by_cases h : (φ, p) ∈ Egood <;> simp [h, oneF]
                simp_rw [heq]
                have hm_sec : MeasurableSet {φ : ℝ | (φ, p) ∈ Egood} :=
                  hEgood_meas.preimage (measurable_id.prodMk measurable_const)
                rw [lintegral_indicator hm_sec, setLIntegral_one, Measure.restrict_apply hm_sec,
                  inter_comm]
                rfl
              rw [hind]; exact hgood_len p hp
          _ ≤ ∫⁻ p, (∫⁻ φ in Ioo (-Real.pi) Real.pi, Egood.indicator oneF (φ, p)) ∂μ3 :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ φ in Ioo (-Real.pi) Real.pi, (∫⁻ p, Egood.indicator oneF (φ, p) ∂μ3) := by
              have hm_sw : Measurable (Function.uncurry fun (p : E 2 × (E 2 × E 2)) (φ : ℝ) =>
                  Egood.indicator oneF (φ, p)) :=
                (measurable_const.indicator hEgood_meas).comp measurable_swap
              rw [lintegral_lintegral_swap hm_sw.aemeasurable]
          _ = ∫⁻ φ in Ioo (-Real.pi) Real.pi,
                μ3 {p : E 2 × (E 2 × E 2) |
                  |inner ℝ (unitDir2 φ) (p.2.1 - p.1)| ≤ a ∧
                  |inner ℝ (unitDir2 φ) (p.2.2 - p.1)| ≤ a} := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
              have heq : ∀ p, Egood.indicator oneF (φ, p) =
                  ({p | (φ, p) ∈ Egood}).indicator (fun _ => (1 : ℝ≥0∞)) p := fun p => by
                by_cases h : (φ, p) ∈ Egood <;> simp [h, oneF]
              simp_rw [heq]
              have hm_sec : MeasurableSet {p | (φ, p) ∈ Egood} :=
                hEgood_meas.preimage (measurable_const.prodMk measurable_id)
              rw [lintegral_indicator hm_sec, setLIntegral_one]
              rfl
      have hsc := hCs μ hsupp hbb a ha_pos ha_le3
      have hprod_le := hton.trans hsc
      have hinv : ENNReal.ofReal δ⁻¹ * ENNReal.ofReal δ = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le), inv_mul_cancel₀ hδ_pos.ne', ENNReal.ofReal_one]
      calc μ3 (S_bin1 j)
          = ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal δ * μ3 (S_bin1 j)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (Cs * a ^ (1.995 : ℝ) * (μ univ).toReal) := by gcongr
        _ = ENNReal.ofReal (Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) * q ^ j *
              ε ^ (0.995 : ℝ) * (μ univ).toReal) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le)]
            congr 1
            have hapow : a ^ (1.995 : ℝ) = (3 : ℝ) ^ (1.995 : ℝ) * ε ^ (1.995 : ℝ) * (D j) ^ (-(1.995 : ℝ)) := by
              dsimp only [a]
              rw [Real.div_rpow (by positivity) hDj_pos.le, Real.mul_rpow (by norm_num) hε.le,
                div_eq_mul_inv, ← Real.rpow_neg hDj_pos.le]
            have hDjpow : (D j) ^ (0.005 : ℝ) = (2 * R) ^ (0.005 : ℝ) * q ^ j := by
              dsimp only [D, q]
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
              congr 2; ring
            have hD_comb : (D j) ^ 2 * (D j) ^ (-(1.995 : ℝ)) = (D j) ^ (0.005 : ℝ) := by
              rw [← Real.rpow_two, ← Real.rpow_add hDj_pos]; congr 1; norm_num
            have hε_comb : ε⁻¹ * ε ^ (1.995 : ℝ) = ε ^ (0.995 : ℝ) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hε]; congr 1; norm_num
            dsimp only [δ]; rw [inv_div, hapow]
            calc (D j) ^ 2 / ε * (Cs * ((3 : ℝ) ^ (1.995 : ℝ) * ε ^ (1.995 : ℝ) * (D j) ^ (-(1.995 : ℝ))) * (μ univ).toReal)
                = Cs * (3 : ℝ) ^ (1.995 : ℝ) * ((D j) ^ 2 * (D j) ^ (-(1.995 : ℝ))) *
                    (ε⁻¹ * ε ^ (1.995 : ℝ)) * (μ univ).toReal := by ring
              _ = Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) * q ^ j *
                    ε ^ (0.995 : ℝ) * (μ univ).toReal := by rw [hD_comb, hDjpow, hε_comb]; ring
    · -- `S_bin1 j` is empty!
      have hempty : S_bin1 j = ∅ := by
        ext p; simp only [S_bin1, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hDj h.2.2.2.2
      rw [hempty, measure_empty]; exact zero_le
  -- Symmetry `μ3 (S_bin2 j) = μ3 (S_bin1 j)`
  have hbin2_eq : ∀ j : ℕ, μ3 (S_bin2 j) = μ3 (S_bin1 j) := by
    intro j
    let sw : (E 2 × (E 2 × E 2)) ≃ᵐ (E 2 × (E 2 × E 2)) :=
      (MeasurableEquiv.refl (E 2)).prodCongr (MeasurableEquiv.prodComm)
    have hmp : MeasurePreserving sw μ3 μ3 :=
      (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap)
    have hsw : ∀ p : E 2 × (E 2 × E 2), sw p = (p.1, (p.2.2, p.2.1)) := fun _ => rfl
    have hpre : sw ⁻¹' S_bin1 j = S_bin2 j := by
      ext p; simp only [mem_preimage, hsw, S_bin1, S_bin2, mem_ofPred_eq]
      rw [tri2_symm p.1 p.2.2 p.2.1]; tauto
    rw [← hpre, hmp.measure_preimage_emb sw.measurableEmbedding]
  -- Sum all pieces
  have hsum_bin : ∑' j : ℕ, μ3 (S_bin1 j) ≤
      ENNReal.ofReal (Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) * (1 - q)⁻¹ *
        ε ^ (0.995 : ℝ) * (μ univ).toReal) := by
    calc ∑' j : ℕ, μ3 (S_bin1 j)
        ≤ ∑' j : ℕ, ENNReal.ofReal (Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) * q ^ j *
            ε ^ (0.995 : ℝ) * (μ univ).toReal) := tsum_le_tsum hbin1_bd
      _ = ENNReal.ofReal (∑' j : ℕ, (Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) *
            ε ^ (0.995 : ℝ) * (μ univ).toReal) * q ^ j) := by
          have hrew : ∀ j : ℕ, Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) * q ^ j *
              ε ^ (0.995 : ℝ) * (μ univ).toReal =
              (Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) *
                ε ^ (0.995 : ℝ) * (μ univ).toReal) * q ^ j := fun j => by ring
          simp_rw [hrew]
          rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
            ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _)]
      _ = ENNReal.ofReal (Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) * (1 - q)⁻¹ *
            ε ^ (0.995 : ℝ) * (μ univ).toReal) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
          congr 1; ring
  calc μ3 {p | tri2 p.1 p.2.1 p.2.2 ≤ ε}
      ≤ μ3 S_all := hred
    _ ≤ μ3 (S_small ∪ (⋃ j : ℕ, S_bin1 j) ∪ (⋃ j : ℕ, S_bin2 j)) := measure_mono hcov
    _ ≤ μ3 S_small + μ3 (⋃ j : ℕ, S_bin1 j) + μ3 (⋃ j : ℕ, S_bin2 j) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ μ3 S_small + (∑' j : ℕ, μ3 (S_bin1 j)) + (∑' j : ℕ, μ3 (S_bin2 j)) := by
        gcongr
        · exact measure_iUnion_le _
        · exact measure_iUnion_le _
    _ = μ3 S_small + (∑' j : ℕ, μ3 (S_bin1 j)) + (∑' j : ℕ, μ3 (S_bin1 j)) := by
        simp_rw [hbin2_eq]
    _ ≤ ENNReal.ofReal (K ^ 2 * ε ^ (0.995 : ℝ) * (μ univ).toReal) +
          ENNReal.ofReal (Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) * (1 - q)⁻¹ *
            ε ^ (0.995 : ℝ) * (μ univ).toReal) +
          ENNReal.ofReal (Cs * (3 : ℝ) ^ (1.995 : ℝ) * (2 * R) ^ (0.005 : ℝ) * (1 - q)⁻¹ *
            ε ^ (0.995 : ℝ) * (μ univ).toReal) :=
        add_le_add (add_le_add hsmall_bd hsum_bin) hsum_bin
    _ = ENNReal.ofReal (C * ε ^ (0.995 : ℝ) * (μ univ).toReal) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [C]; ring

/-- **Stage 1 Main Theorem**: Planar triangle inverse `0.994`-moment for `d₀ = 1.4975`. -/
private lemma planar_triangle_inv_moment {R K : ℝ} (hR : 1 ≤ R) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (E 2)) [IsFiniteMeasure μ],
      μ (Metric.closedBall (0 : E 2) R)ᶜ = 0 →
      HasBallBoundE μ 1.4975 K →
      ∫⁻ x, ∫⁻ y₁, ∫⁻ y₂, invPow 0.994 (tri2 x y₁ y₂) ∂μ ∂μ ∂μ ≤
        ENNReal.ofReal (C * (μ univ).toReal) := by
  obtain ⟨Ct, hCt_pos, hCt⟩ := measure_tri2_le hR hK
  set q : ℝ := (2 : ℝ) ^ (-(0.001 : ℝ))
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set C : ℝ := ((ballCoverCount 2 R : ℝ) * K) ^ 2 + (2 : ℝ) ^ (0.994 : ℝ) * Ct * (1 - q)⁻¹
  refine ⟨C, by positivity, fun μ _ hsupp hbb => ?_⟩
  set μ3 : Measure (E 2 × (E 2 × E 2)) := μ.prod (μ.prod μ)
  -- Rewrite nested `∫⁻` as `∫⁻` over `μ3`
  have hmeas_inv : Measurable (fun p : E 2 × (E 2 × E 2) => invPow 0.994 (tri2 p.1 p.2.1 p.2.2)) :=
    (measurable_invPow 0.994).comp continuous_tri2.measurable
  have hnest : ∫⁻ x, ∫⁻ y₁, ∫⁻ y₂, invPow 0.994 (tri2 x y₁ y₂) ∂μ ∂μ ∂μ =
      ∫⁻ p, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3 := by
    rw [lintegral_prod _ hmeas_inv.aemeasurable]
    refine lintegral_congr fun x => ?_
    have hm_x : Measurable (fun q : E 2 × E 2 => invPow 0.994 (tri2 x q.1 q.2)) :=
      hmeas_inv.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_prod _ hm_x.aemeasurable).symm
  rw [hnest]
  -- Null set `{tri2 = 0}`
  have hzero : μ3 {p | tri2 p.1 p.2.1 p.2.2 ≤ 0} = 0 := by
    have hle : ∀ k : ℕ, μ3 {p | tri2 p.1 p.2.1 p.2.2 ≤ 0} ≤
        ENNReal.ofReal (Ct * ((2 : ℝ)⁻¹ ^ k) ^ (0.995 : ℝ) * (μ univ).toReal) := fun k =>
      (measure_mono (show {p : E 2 × (E 2 × E 2) | tri2 p.1 p.2.1 p.2.2 ≤ 0} ⊆
          {p : E 2 × (E 2 × E 2) | tri2 p.1 p.2.1 p.2.2 ≤ (2 : ℝ)⁻¹ ^ k} from
          fun p hp => le_trans hp (pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) k))).trans
        (hCt μ hsupp hbb ((2 : ℝ)⁻¹ ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (Ct * ((2 : ℝ)⁻¹ ^ k) ^ (0.995 : ℝ) * (μ univ).toReal))
        atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹ ^ k) ^ (0.995 : ℝ)) atTop (nhds 0) := by
        have : (fun k : ℕ => ((2 : ℝ)⁻¹ ^ k) ^ (0.995 : ℝ)) = fun k : ℕ => ((2 : ℝ)⁻¹ ^ (0.995 : ℝ)) ^ k := by
          ext k; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
        rw [this]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
      simpa using (h1.const_mul Ct).mul_const (μ univ).toReal
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le
  let S_hi : Set (E 2 × (E 2 × E 2)) := {p | 1 < tri2 p.1 p.2.1 p.2.2}
  let S_sh : ℕ → Set (E 2 × (E 2 × E 2)) := fun k =>
    {p | (2 : ℝ)⁻¹ ^ (k + 1) < tri2 p.1 p.2.1 p.2.2 ∧ tri2 p.1 p.2.1 p.2.2 ≤ (2 : ℝ)⁻¹ ^ k}
  have hcov : univ ⊆ {p | tri2 p.1 p.2.1 p.2.2 ≤ 0} ∪ S_hi ∪ ⋃ k : ℕ, S_sh k := by
    intro p _
    by_cases h0 : tri2 p.1 p.2.1 p.2.2 ≤ 0
    · exact Or.inl (Or.inl h0)
    · push Not at h0
      by_cases h1 : 1 < tri2 p.1 p.2.1 p.2.2
      · exact Or.inl (Or.inr h1)
      · push Not at h1
        right
        have hlt : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < tri2 p.1 p.2.1 p.2.2 := by
          have ht : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
              (tendsto_add_atTop_nat 1)
          exact ((tendsto_order.mp ht).2 _ h0).exists
        set k := Nat.find hlt
        refine mem_iUnion.mpr ⟨k, Nat.find_spec hlt, ?_⟩
        by_cases hk0 : k = 0
        · simpa [hk0] using h1
        · have hprev := Nat.find_min hlt (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
          push Not at hprev
          have hk_eq : Nat.find hlt - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
          rwa [hk_eq] at hprev
  have hhi : ∫⁻ p in S_hi, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3 ≤
      ENNReal.ofReal (((ballCoverCount 2 R : ℝ) * K) ^ 2 * (μ univ).toReal) := by
    have huniv := hasBallBoundE_univ_le_const hR hK.le hsupp hbb
    calc ∫⁻ p in S_hi, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3
        ≤ ∫⁻ _p in S_hi, 1 ∂μ3 :=
          setLIntegral_mono' (isOpen_lt continuous_const continuous_tri2).measurableSet fun p hp => by
            calc invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ≤ invPow 0.994 1 := invPow_antitone (by norm_num) hp.le
              _ = 1 := by simp [invPow_of_pos zero_lt_one]
      _ = μ3 S_hi := by simp
      _ ≤ μ3 univ := measure_mono (subset_univ _)
      _ = μ univ * (μ univ * μ univ) := by
          dsimp only [μ3]
          rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
      _ ≤ ENNReal.ofReal ((ballCoverCount 2 R : ℝ) * K) *
            (ENNReal.ofReal ((ballCoverCount 2 R : ℝ) * K) * μ univ) := by gcongr
      _ = ENNReal.ofReal (((ballCoverCount 2 R : ℝ) * K) ^ 2 * (μ univ).toReal) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal (measure_lt_top μ univ).ne]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hsh : ∀ k : ℕ, ∫⁻ p in S_sh k, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3 ≤
      ENNReal.ofReal ((2 : ℝ) ^ (0.994 : ℝ) * Ct * q ^ k * (μ univ).toReal) := by
    intro k
    have hmeas_sh : MeasurableSet (S_sh k) := by
      change MeasurableSet ({p : E 2 × (E 2 × E 2) | (2 : ℝ)⁻¹ ^ (k + 1) < tri2 p.1 p.2.1 p.2.2} ∩
        {p : E 2 × (E 2 × E 2) | tri2 p.1 p.2.1 p.2.2 ≤ (2 : ℝ)⁻¹ ^ k})
      exact (isOpen_lt continuous_const continuous_tri2).measurableSet.inter
        (isClosed_le continuous_tri2 continuous_const).measurableSet
    calc ∫⁻ p in S_sh k, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3
        ≤ ∫⁻ _p in S_sh k, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-(0.994 : ℝ))) ∂μ3 :=
          setLIntegral_mono' hmeas_sh fun p hp => by
            calc invPow 0.994 (tri2 p.1 p.2.1 p.2.2)
                ≤ invPow 0.994 ((2 : ℝ)⁻¹ ^ (k + 1)) := invPow_antitone (by norm_num) hp.1.le
              _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-(0.994 : ℝ))) := invPow_of_pos (by positivity)
      _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-(0.994 : ℝ))) * μ3 (S_sh k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-(0.994 : ℝ))) *
            ENNReal.ofReal (Ct * ((2 : ℝ)⁻¹ ^ k) ^ (0.995 : ℝ) * (μ univ).toReal) := by
          gcongr
          exact (measure_mono (show S_sh k ⊆ {p : E 2 × (E 2 × E 2) | tri2 p.1 p.2.1 p.2.2 ≤ (2 : ℝ)⁻¹ ^ k} from
            fun p hp => hp.2)).trans
            (hCt μ hsupp hbb ((2 : ℝ)⁻¹ ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
      _ = ENNReal.ofReal ((2 : ℝ) ^ (0.994 : ℝ) * Ct * q ^ k * (μ univ).toReal) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          congr 1
          have h1 : ((2 : ℝ)⁻¹ ^ (k + 1)) ^ (-(0.994 : ℝ)) =
              (2 : ℝ) ^ (0.994 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (0.994 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            push_cast; rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          have h2 : ((2 : ℝ)⁻¹ ^ k) ^ (0.995 : ℝ) = (2 : ℝ) ^ (-((k : ℝ) * (0.995 : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
          have h3 : q ^ k = (2 : ℝ) ^ (-((k : ℝ) * (0.001 : ℝ))) := by
            dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
          rw [h1, h2, h3]
          calc (2 : ℝ) ^ (0.994 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (0.994 : ℝ)) *
                (Ct * (2 : ℝ) ^ (-((k : ℝ) * (0.995 : ℝ))) * (μ univ).toReal)
              = (2 : ℝ) ^ (0.994 : ℝ) * Ct *
                  ((2 : ℝ) ^ ((k : ℝ) * (0.994 : ℝ)) * (2 : ℝ) ^ (-((k : ℝ) * (0.995 : ℝ)))) *
                  (μ univ).toReal := by ring
            _ = (2 : ℝ) ^ (0.994 : ℝ) * Ct * (2 : ℝ) ^ (-((k : ℝ) * (0.001 : ℝ))) * (μ univ).toReal := by
                rw [← Real.rpow_add (by norm_num)]; congr 3; ring
  have hsum : ∑' k : ℕ, ∫⁻ p in S_sh k, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3 ≤
      ENNReal.ofReal ((2 : ℝ) ^ (0.994 : ℝ) * Ct * (1 - q)⁻¹ * (μ univ).toReal) := by
    calc ∑' k : ℕ, ∫⁻ p in S_sh k, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3
        ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (0.994 : ℝ) * Ct * q ^ k * (μ univ).toReal) :=
          tsum_le_tsum hsh
      _ = ENNReal.ofReal (∑' k : ℕ, ((2 : ℝ) ^ (0.994 : ℝ) * Ct * (μ univ).toReal) * q ^ k) := by
          have hrew : ∀ k : ℕ, (2 : ℝ) ^ (0.994 : ℝ) * Ct * q ^ k * (μ univ).toReal =
              ((2 : ℝ) ^ (0.994 : ℝ) * Ct * (μ univ).toReal) * q ^ k := fun k => by ring
          simp_rw [hrew]
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (0.994 : ℝ) * Ct * (1 - q)⁻¹ * (μ univ).toReal) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]; congr 1; ring
  calc ∫⁻ p, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3
      = ∫⁻ p in univ, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3 := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ p in ({p | tri2 p.1 p.2.1 p.2.2 ≤ 0} ∪ S_hi ∪ ⋃ k, S_sh k),
          invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3 := lintegral_mono_set hcov
    _ ≤ ((∫⁻ p in {p | tri2 p.1 p.2.1 p.2.2 ≤ 0}, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3) +
          ∫⁻ p in S_hi, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3) +
          ∑' k, ∫⁻ p in S_sh k, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3 :=
        (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) (lintegral_iUnion_le _ _))
    _ = ∫⁻ p in S_hi, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3 +
          ∑' k, ∫⁻ p in S_sh k, invPow 0.994 (tri2 p.1 p.2.1 p.2.2) ∂μ3 := by
        rw [setLIntegral_measure_zero _ _ hzero, zero_add]
    _ ≤ ENNReal.ofReal (((ballCoverCount 2 R : ℝ) * K) ^ 2 * (μ univ).toReal) +
          ENNReal.ofReal ((2 : ℝ) ^ (0.994 : ℝ) * Ct * (1 - q)⁻¹ * (μ univ).toReal) :=
        add_le_add hhi hsum
    _ = ENNReal.ofReal (C * (μ univ).toReal) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [C]; ring

/-! ### Section 3: 4D 4-Volume Inverse 0.994-Moment (`E 4`, ball exponent `s' = 3.4975`) -/

/-- Explicit 7-point Vandermonde / moment-curve poles `w(t) = (1, t, t²)` in `E 3`. -/
private def wVec (t : Fin 7) : E 3 :=
  WithLp.toLp 2 ![(1 : ℝ), (t : ℝ), (t : ℝ) ^ 2]

private lemma inner_wVec (u : E 3) (t : Fin 7) :
    inner ℝ u (wVec t) = u 0 + u 1 * (t : ℝ) + u 2 * (t : ℝ) ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [wVec, mul_comm]

private lemma vandermonde_at_most_two {u : E 3} (hu : ‖u‖ = 1) :
    (Finset.univ.filter fun t : Fin 7 => |inner ℝ u (wVec t)| < 1 / 120).card ≤ 2 := by
  by_contra h
  push Not at h
  have hlt : 2 < (Finset.univ.filter fun t : Fin 7 => |inner ℝ u (wVec t)| < 1 / 120).card := h
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂ ht₃
  set a : ℝ := u 0
  set b : ℝ := u 1
  set c : ℝ := u 2
  set x₁ : ℝ := (t₁ : ℝ)
  set x₂ : ℝ := (t₂ : ℝ)
  set x₃ : ℝ := (t₃ : ℝ)
  set p₁ : ℝ := inner ℝ u (wVec t₁)
  set p₂ : ℝ := inner ℝ u (wVec t₂)
  set p₃ : ℝ := inner ℝ u (wVec t₃)
  have hp₁ : p₁ = a + b * x₁ + c * x₁ ^ 2 := inner_wVec u t₁
  have hp₂ : p₂ = a + b * x₂ + c * x₂ ^ 2 := inner_wVec u t₂
  have hp₃ : p₃ = a + b * x₃ + c * x₃ ^ 2 := inner_wVec u t₃
  have hdist : ∀ s t : Fin 7, s ≠ t → (1 : ℝ) ≤ |(s : ℝ) - (t : ℝ)| := by
    intro s t hst
    have hne : (s : ℕ) ≠ (t : ℕ) := fun h => hst (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ((s : ℕ) : ℝ) + 1 ≤ ((t : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : ((t : ℕ) : ℝ) + 1 ≤ ((s : ℕ) : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hd12 : (1 : ℝ) ≤ |x₁ - x₂| := hdist t₁ t₂ h12
  have hd13 : (1 : ℝ) ≤ |x₁ - x₃| := hdist t₁ t₃ h13
  have hd23 : (1 : ℝ) ≤ |x₂ - x₃| := hdist t₂ t₃ h23
  have hne12 : x₁ - x₂ ≠ 0 := by intro h0; rw [h0, abs_zero] at hd12; linarith
  have hne13 : x₁ - x₃ ≠ 0 := by intro h0; rw [h0, abs_zero] at hd13; linarith
  have hne21 : x₂ - x₁ ≠ 0 := by intro h0; exact hne12 (by linarith)
  have hne23 : x₂ - x₃ ≠ 0 := by intro h0; rw [h0, abs_zero] at hd23; linarith
  have hne31 : x₃ - x₁ ≠ 0 := by intro h0; exact hne13 (by linarith)
  have hne32 : x₃ - x₂ ≠ 0 := by intro h0; exact hne23 (by linarith)
  have hx_bd : ∀ t : Fin 7, 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 6 := fun t =>
    ⟨Nat.cast_nonneg _, by have := t.isLt; exact_mod_cast Nat.lt_succ_iff.mp this⟩
  have hx1 := hx_bd t₁; have hx2 := hx_bd t₂; have hx3 := hx_bd t₃
  -- Denominators `≥ 1`
  have hD1 : (1 : ℝ) ≤ |(x₁ - x₂) * (x₁ - x₃)| := by
    rw [abs_mul]; exact one_le_mul_of_one_le_of_one_le hd12 hd13
  have hD2 : (1 : ℝ) ≤ |(x₂ - x₁) * (x₂ - x₃)| := by
    rw [abs_mul, abs_sub_comm]; exact one_le_mul_of_one_le_of_one_le hd12 hd23
  have hD3 : (1 : ℝ) ≤ |(x₃ - x₁) * (x₃ - x₂)| := by
    rw [abs_mul, abs_sub_comm x₃ x₁, abs_sub_comm x₃ x₂]
    exact one_le_mul_of_one_le_of_one_le hd13 hd23
  -- Lagrange interpolation identities for `c, b, a`
  have hc_eq : c = p₁ / ((x₁ - x₂) * (x₁ - x₃)) + p₂ / ((x₂ - x₁) * (x₂ - x₃)) +
      p₃ / ((x₃ - x₁) * (x₃ - x₂)) := by
    rw [hp₁, hp₂, hp₃]
    field_simp [hne12, hne13, hne21, hne23, hne31, hne32]
    ring
  have hb_eq : b = -((x₂ + x₃) * p₁ / ((x₁ - x₂) * (x₁ - x₃))) -
      ((x₁ + x₃) * p₂ / ((x₂ - x₁) * (x₂ - x₃))) -
      ((x₁ + x₂) * p₃ / ((x₃ - x₁) * (x₃ - x₂))) := by
    rw [hp₁, hp₂, hp₃]
    field_simp [hne12, hne13, hne21, hne23, hne31, hne32]
    ring
  have ha_eq : a = (x₂ * x₃) * p₁ / ((x₁ - x₂) * (x₁ - x₃)) +
      (x₁ * x₃) * p₂ / ((x₂ - x₁) * (x₂ - x₃)) +
      (x₁ * x₂) * p₃ / ((x₃ - x₁) * (x₃ - x₂)) := by
    rw [hp₁, hp₂, hp₃]
    field_simp [hne12, hne13, hne21, hne23, hne31, hne32]
    ring
  have hdiv_le : ∀ {num den B : ℝ}, 1 ≤ |den| → |num| ≤ B → |num / den| ≤ B := by
    intro num den B hden hnum
    rw [abs_div]
    exact (div_le_self (abs_nonneg num) hden).trans hnum
  have hc_bd : |c| ≤ 3 / 120 := by
    rw [hc_eq]
    have h1 := hdiv_le hD1 ht₁.le
    have h2 := hdiv_le hD2 ht₂.le
    have h3 := hdiv_le hD3 ht₃.le
    have htri1 := abs_add_le (p₁ / ((x₁ - x₂) * (x₁ - x₃)) + p₂ / ((x₂ - x₁) * (x₂ - x₃)))
      (p₃ / ((x₃ - x₁) * (x₃ - x₂)))
    have htri2 := abs_add_le (p₁ / ((x₁ - x₂) * (x₁ - x₃))) (p₂ / ((x₂ - x₁) * (x₂ - x₃)))
    linarith
  have hb_bd : |b| ≤ 36 / 120 := by
    rw [hb_eq]
    have h1 : |(x₂ + x₃) * p₁ / ((x₁ - x₂) * (x₁ - x₃))| ≤ 12 / 120 := by
      refine hdiv_le hD1 ?_
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul (by linarith : x₂ + x₃ ≤ 12) ht₁.le (abs_nonneg p₁) (by norm_num)).trans (by norm_num)
    have h2 : |(x₁ + x₃) * p₂ / ((x₂ - x₁) * (x₂ - x₃))| ≤ 12 / 120 := by
      refine hdiv_le hD2 ?_
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul (by linarith : x₁ + x₃ ≤ 12) ht₂.le (abs_nonneg p₂) (by norm_num)).trans (by norm_num)
    have h3 : |(x₁ + x₂) * p₃ / ((x₃ - x₁) * (x₃ - x₂))| ≤ 12 / 120 := by
      refine hdiv_le hD3 ?_
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul (by linarith : x₁ + x₂ ≤ 12) ht₃.le (abs_nonneg p₃) (by norm_num)).trans (by norm_num)
    have htri1 := abs_sub (-((x₂ + x₃) * p₁ / ((x₁ - x₂) * (x₁ - x₃))) -
      (x₁ + x₃) * p₂ / ((x₂ - x₁) * (x₂ - x₃))) ((x₁ + x₂) * p₃ / ((x₃ - x₁) * (x₃ - x₂)))
    have htri2 := abs_sub (-((x₂ + x₃) * p₁ / ((x₁ - x₂) * (x₁ - x₃))))
      ((x₁ + x₃) * p₂ / ((x₂ - x₁) * (x₂ - x₃)))
    rw [abs_neg] at htri2
    linarith
  have ha_bd : |a| ≤ 108 / 120 := by
    rw [ha_eq]
    have h1 : |(x₂ * x₃) * p₁ / ((x₁ - x₂) * (x₁ - x₃))| ≤ 36 / 120 := by
      refine hdiv_le hD1 ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg hx2.1 hx3.1)]
      have hmul : x₂ * x₃ ≤ 36 := by nlinarith [hx2.1, hx2.2, hx3.1, hx3.2]
      exact (mul_le_mul hmul ht₁.le (abs_nonneg p₁) (by norm_num)).trans (by norm_num)
    have h2 : |(x₁ * x₃) * p₂ / ((x₂ - x₁) * (x₂ - x₃))| ≤ 36 / 120 := by
      refine hdiv_le hD2 ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg hx1.1 hx3.1)]
      have hmul : x₁ * x₃ ≤ 36 := by nlinarith [hx1.1, hx1.2, hx3.1, hx3.2]
      exact (mul_le_mul hmul ht₂.le (abs_nonneg p₂) (by norm_num)).trans (by norm_num)
    have h3 : |(x₁ * x₂) * p₃ / ((x₃ - x₁) * (x₃ - x₂))| ≤ 36 / 120 := by
      refine hdiv_le hD3 ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg hx1.1 hx2.1)]
      have hmul : x₁ * x₂ ≤ 36 := by nlinarith [hx1.1, hx1.2, hx2.1, hx2.2]
      exact (mul_le_mul hmul ht₃.le (abs_nonneg p₃) (by norm_num)).trans (by norm_num)
    have htri1 := abs_add_le ((x₂ * x₃) * p₁ / ((x₁ - x₂) * (x₁ - x₃)) +
      (x₁ * x₃) * p₂ / ((x₂ - x₁) * (x₂ - x₃))) ((x₁ * x₂) * p₃ / ((x₃ - x₁) * (x₃ - x₂)))
    have htri2 := abs_add_le ((x₂ * x₃) * p₁ / ((x₁ - x₂) * (x₁ - x₃)))
      ((x₁ * x₃) * p₂ / ((x₂ - x₁) * (x₂ - x₃)))
    linarith
  have hnorm_sq : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [a, b, c, sq] using h1
  have ha2 : a ^ 2 ≤ (108 / 120 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha_bd 2
  have hb2 : b ^ 2 ≤ (36 / 120 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb_bd 2
  have hc2 : c ^ 2 ≤ (3 / 120 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc_bd 2
  linarith

private lemma exists_good_pole {u₂ u₃ u₄ : E 3} (h₂ : ‖u₂‖ = 1) (h₃ : ‖u₃‖ = 1) (h₄ : ‖u₄‖ = 1) :
    ∃ t : Fin 7, 1 / 120 ≤ |inner ℝ u₂ (wVec t)| ∧
      1 / 120 ≤ |inner ℝ u₃ (wVec t)| ∧ 1 / 120 ≤ |inner ℝ u₄ (wVec t)| := by
  let bad : E 3 → Finset (Fin 7) := fun u => Finset.univ.filter fun t => |inner ℝ u (wVec t)| < 1 / 120
  have hcard : (bad u₂ ∪ bad u₃ ∪ bad u₄).card < (Finset.univ : Finset (Fin 7)).card := by
    have h1 := Finset.card_union_le (bad u₂ ∪ bad u₃) (bad u₄)
    have h2 := Finset.card_union_le (bad u₂) (bad u₃)
    have hb2 : (bad u₂).card ≤ 2 := vandermonde_at_most_two h₂
    have hb3 : (bad u₃).card ≤ 2 := vandermonde_at_most_two h₃
    have hb4 : (bad u₄).card ≤ 2 := vandermonde_at_most_two h₄
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, _, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, bad, not_or, not_lt] at ht_not
  exact ⟨t, ht_not.1.1, ht_not.1.2, ht_not.2⟩

/-- 3D absolute determinant `|det(v₂, v₃, v₄)|` in `E 3`. -/
private def det3 (v₂ v₃ v₄ : E 3) : ℝ :=
  |Matrix.det (Matrix.of fun i j : Fin 3 => (![v₂, v₃, v₄] i) j)|

private lemma det3_nonneg (v₂ v₃ v₄ : E 3) : 0 ≤ det3 v₂ v₃ v₄ := abs_nonneg _

private lemma continuous_det3 : Continuous (fun p : E 3 × (E 3 × E 3) => det3 p.1 p.2.1 p.2.2) := by
  unfold det3
  have hdet : Continuous (fun p : E 3 × (E 3 × E 3) =>
      Matrix.det (Matrix.of fun i j : Fin 3 => (![p.1, p.2.1, p.2.2] i) j)) := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_fst
    · exact (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)
    · exact (PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp continuous_snd)
  exact hdet.abs

private lemma det3_smul (a₂ a₃ a₄ : ℝ) (v₂ v₃ v₄ : E 3) :
    det3 (a₂ • v₂) (a₃ • v₃) (a₄ • v₄) = |a₂| * |a₃| * |a₄| * det3 v₂ v₃ v₄ := by
  unfold det3
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul]
  rw [← abs_mul, ← abs_mul, ← abs_mul]
  congr 1; ring

/-- Gnomonic chart `u ↦ (u₁ / ⟨u, w(t)⟩, u₂ / ⟨u, w(t)⟩)` for pole `wVec t`. -/
private def gnomonic (t : Fin 7) (u : E 3) : E 2 :=
  WithLp.toLp 2 ![u 1 / inner ℝ u (wVec t), u 2 / inner ℝ u (wVec t)]

private lemma measurable_gnomonic (t : Fin 7) : Measurable (gnomonic t) := by
  unfold gnomonic
  refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact ((PiLp.continuous_apply 2 _ (1 : Fin 3)).measurable).div
      (continuous_id.inner continuous_const).measurable
  · exact ((PiLp.continuous_apply 2 _ (2 : Fin 3)).measurable).div
      (continuous_id.inner continuous_const).measurable

private lemma det3_eq_gnomonic (t : Fin 7) {u₂ u₃ u₄ : E 3}
    (hc₂ : inner ℝ u₂ (wVec t) ≠ 0) (hc₃ : inner ℝ u₃ (wVec t) ≠ 0)
    (hc₄ : inner ℝ u₄ (wVec t) ≠ 0) :
    det3 u₂ u₃ u₄ =
      |inner ℝ u₂ (wVec t)| * |inner ℝ u₃ (wVec t)| * |inner ℝ u₄ (wVec t)| *
        tri2 (gnomonic t u₂) (gnomonic t u₃) (gnomonic t u₄) := by
  unfold det3 tri2 gnomonic
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← abs_mul, ← abs_mul, ← abs_mul]
  congr 1
  have h2 := inner_wVec u₂ t
  have h3 := inner_wVec u₃ t
  have h4 := inner_wVec u₄ t
  set c₂ := inner ℝ u₂ (wVec t)
  set c₃ := inner ℝ u₃ (wVec t)
  set c₄ := inner ℝ u₄ (wVec t)
  field_simp [hc₂, hc₃, hc₄]
  rw [h2, h3, h4]
  ring

private lemma gnomonic_mem_closedBall (t : Fin 7) {u : E 3} (hu : ‖u‖ = 1)
    (hc : 1 / 120 ≤ |inner ℝ u (wVec t)|) :
    gnomonic t u ∈ Metric.closedBall (0 : E 2) 170 := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [gnomonic, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_toLp]
  have hu1 : |u 1| ≤ 1 := by
    have := PiLp.norm_apply_le u (1 : Fin 3); rw [Real.norm_eq_abs, hu] at this; exact this
  have hu2 : |u 2| ≤ 1 := by
    have := PiLp.norm_apply_le u (2 : Fin 3); rw [Real.norm_eq_abs, hu] at this; exact this
  have hdiv1 : |u 1 / inner ℝ u (wVec t)| ≤ 120 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hc)]
    linarith
  have hdiv2 : |u 2 / inner ℝ u (wVec t)| ≤ 120 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hc)]
    linarith
  have hsq1 : (u 1 / inner ℝ u (wVec t)) ^ 2 ≤ 120 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiv1 2
  have hsq2 : (u 2 / inner ℝ u (wVec t)) ^ 2 ≤ 120 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiv2 2
  nlinarith

private lemma gnomonic_dist_le (t : Fin 7) {u v : E 3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hsgn : (0 < inner ℝ u (wVec t) ∧ 0 < inner ℝ v (wVec t)) ∨
      (inner ℝ u (wVec t) < 0 ∧ inner ℝ v (wVec t) < 0)) :
    ‖u - v‖ ≤ 4000 * ‖gnomonic t u - gnomonic t v‖ := by
  set cu : ℝ := inner ℝ u (wVec t)
  set cv : ℝ := inner ℝ v (wVec t)
  have hcu_ne : cu ≠ 0 := by rcases hsgn with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hcv_ne : cv ≠ 0 := by rcases hsgn with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  set r : ℝ := ‖gnomonic t u - gnomonic t v‖
  have hr : 0 ≤ r := norm_nonneg _
  set au : E 3 := cu⁻¹ • u
  set av : E 3 := cv⁻¹ • v
  have hcoord1 : (au - av) 1 = (gnomonic t u - gnomonic t v) 0 := by
    simp [au, av, cu, cv, gnomonic, PiLp.sub_apply, div_eq_inv_mul]
  have hcoord2 : (au - av) 2 = (gnomonic t u - gnomonic t v) 1 := by
    simp [au, av, cu, cv, gnomonic, PiLp.sub_apply, div_eq_inv_mul]
  have hcoord0 : (au - av) 0 = -((t : ℝ) * (gnomonic t u - gnomonic t v) 0 +
      (t : ℝ) ^ 2 * (gnomonic t u - gnomonic t v) 1) := by
    have hiu : cu = u 0 + u 1 * (t : ℝ) + u 2 * (t : ℝ) ^ 2 := inner_wVec u t
    have hiv : cv = v 0 + v 1 * (t : ℝ) + v 2 * (t : ℝ) ^ 2 := inner_wVec v t
    simp only [PiLp.sub_apply, au, av, PiLp.smul_apply, smul_eq_mul, gnomonic,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change cu⁻¹ * u 0 - cv⁻¹ * v 0 = -((t : ℝ) * (u 1 / cu - v 1 / cv) + (t : ℝ) ^ 2 * (u 2 / cu - v 2 / cv))
    field_simp [hcu_ne, hcv_ne]
    linear_combination cv * hiu.symm - cu * hiv.symm
  have hd0_le : |(gnomonic t u - gnomonic t v) 0| ≤ r := by
    have := PiLp.norm_apply_le (gnomonic t u - gnomonic t v) (0 : Fin 2)
    rwa [Real.norm_eq_abs] at this
  have hd1_le : |(gnomonic t u - gnomonic t v) 1| ≤ r := by
    have := PiLp.norm_apply_le (gnomonic t u - gnomonic t v) (1 : Fin 2)
    rwa [Real.norm_eq_abs] at this
  have ht_le : (t : ℝ) ≤ 6 := by have := t.isLt; exact_mod_cast Nat.lt_succ_iff.mp this
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have hda0 : |(au - av) 0| ≤ 42 * r := by
    rw [hcoord0, abs_neg]
    calc |(t : ℝ) * (gnomonic t u - gnomonic t v) 0 + (t : ℝ) ^ 2 * (gnomonic t u - gnomonic t v) 1|
        ≤ |(t : ℝ) * (gnomonic t u - gnomonic t v) 0| + |(t : ℝ) ^ 2 * (gnomonic t u - gnomonic t v) 1| :=
          abs_add_le _ _
      _ = (t : ℝ) * |(gnomonic t u - gnomonic t v) 0| + (t : ℝ) ^ 2 * |(gnomonic t u - gnomonic t v) 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht_nn, abs_of_nonneg (sq_nonneg (t : ℝ))]
      _ ≤ 6 * r + 36 * r := by
          have h1 : (t : ℝ) * |(gnomonic t u - gnomonic t v) 0| ≤ 6 * r :=
            mul_le_mul ht_le hd0_le (abs_nonneg _) (by norm_num)
          have h2 : (t : ℝ) ^ 2 * |(gnomonic t u - gnomonic t v) 1| ≤ 36 * r :=
            mul_le_mul (by nlinarith : (t : ℝ) ^ 2 ≤ 36) hd1_le (abs_nonneg _) (by norm_num)
          linarith
      _ = 42 * r := by ring
  have hauv_le : ‖au - av‖ ≤ 43 * r := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : (au - av) 0 ^ 2 ≤ (42 * r) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hda0 2
    have h1 : (au - av) 1 ^ 2 ≤ r ^ 2 := by
      rw [hcoord1, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd0_le 2
    have h2 : (au - av) 2 ^ 2 ≤ r ^ 2 := by
      rw [hcoord2, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1_le 2
    nlinarith [sq_nonneg r]
  have hcu_bd : |cu| ≤ 43 := by
    have hiu : cu = u 0 + u 1 * (t : ℝ) + u 2 * (t : ℝ) ^ 2 := inner_wVec u t
    have hu0 : |u 0| ≤ 1 := by have := PiLp.norm_apply_le u (0 : Fin 3); rwa [Real.norm_eq_abs, hu] at this
    have hu1 : |u 1| ≤ 1 := by have := PiLp.norm_apply_le u (1 : Fin 3); rwa [Real.norm_eq_abs, hu] at this
    have hu2 : |u 2| ≤ 1 := by have := PiLp.norm_apply_le u (2 : Fin 3); rwa [Real.norm_eq_abs, hu] at this
    rw [hiu]
    have htri1 := abs_add_le (u 0 + u 1 * (t : ℝ)) (u 2 * (t : ℝ) ^ 2)
    have htri2 := abs_add_le (u 0) (u 1 * (t : ℝ))
    have hm1 : |u 1 * (t : ℝ)| ≤ 6 := by
      rw [abs_mul, abs_of_nonneg ht_nn]
      exact (mul_le_mul hu1 ht_le ht_nn (by norm_num)).trans (by norm_num)
    have hm2 : |u 2 * (t : ℝ) ^ 2| ≤ 36 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (t : ℝ))]
      exact (mul_le_mul hu2 (by nlinarith : (t : ℝ) ^ 2 ≤ 36) (sq_nonneg _) (by norm_num)).trans (by norm_num)
    linarith
  have hau_norm : ‖au‖ = |cu|⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, hu, mul_one]
  have hav_norm : ‖av‖ = |cv|⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, hv, mul_one]
  have hau_pos : 0 < ‖au‖ := by rw [hau_norm]; exact inv_pos.mpr (abs_pos.mpr hcu_ne)
  have hav_pos : 0 < ‖av‖ := by rw [hav_norm]; exact inv_pos.mpr (abs_pos.mpr hcv_ne)
  have hunit_diff : ‖‖au‖⁻¹ • au - ‖av‖⁻¹ • av‖ ≤ 2 * ‖au‖⁻¹ * ‖au - av‖ := by
    have hsplit : ‖au‖⁻¹ • au - ‖av‖⁻¹ • av =
        ‖au‖⁻¹ • (au - av) + (‖au‖⁻¹ - ‖av‖⁻¹) • av := by
      rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    calc ‖‖au‖⁻¹ • (au - av) + (‖au‖⁻¹ - ‖av‖⁻¹) • av‖
        ≤ ‖‖au‖⁻¹ • (au - av)‖ + ‖(‖au‖⁻¹ - ‖av‖⁻¹) • av‖ := norm_add_le _ _
      _ = ‖au‖⁻¹ * ‖au - av‖ + |‖au‖⁻¹ - ‖av‖⁻¹| * ‖av‖ := by
          rw [norm_smul (‖au‖⁻¹) (au - av), norm_smul (‖au‖⁻¹ - ‖av‖⁻¹) av,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hau_pos)]
      _ = ‖au‖⁻¹ * ‖au - av‖ + ‖au‖⁻¹ * |‖av‖ - ‖au‖| := by
          congr 1
          have h1 : (‖au‖⁻¹ - ‖av‖⁻¹) * ‖av‖ = ‖au‖⁻¹ * (‖av‖ - ‖au‖) := by
            field_simp [hau_pos.ne', hav_pos.ne']
          calc |‖au‖⁻¹ - ‖av‖⁻¹| * ‖av‖
              = |‖au‖⁻¹ - ‖av‖⁻¹| * |‖av‖| := by rw [abs_of_pos hav_pos]
            _ = |(‖au‖⁻¹ - ‖av‖⁻¹) * ‖av‖| := (abs_mul _ _).symm
            _ = |‖au‖⁻¹ * (‖av‖ - ‖au‖)| := by rw [h1]
            _ = ‖au‖⁻¹ * |‖av‖ - ‖au‖| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hau_pos)]
      _ ≤ ‖au‖⁻¹ * ‖au - av‖ + ‖au‖⁻¹ * ‖au - av‖ := by
          gcongr
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le au av
      _ = 2 * ‖au‖⁻¹ * ‖au - av‖ := by ring
  have huv_eq : ‖u - v‖ = ‖‖au‖⁻¹ • au - ‖av‖⁻¹ • av‖ := by
    rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu_eq : ‖au‖⁻¹ • au = u := by
        rw [hau_norm, inv_inv, abs_of_pos h1, smul_smul, mul_inv_cancel₀ hcu_ne, one_smul]
      have hv_eq : ‖av‖⁻¹ • av = v := by
        rw [hav_norm, inv_inv, abs_of_pos h2, smul_smul, mul_inv_cancel₀ hcv_ne, one_smul]
      rw [hu_eq, hv_eq]
    · have hu_eq : ‖au‖⁻¹ • au = -u := by
        rw [hau_norm, inv_inv, abs_of_neg h1, smul_smul, neg_mul, mul_inv_cancel₀ hcu_ne, neg_one_smul]
      have hv_eq : ‖av‖⁻¹ • av = -v := by
        rw [hav_norm, inv_inv, abs_of_neg h2, smul_smul, neg_mul, mul_inv_cancel₀ hcv_ne, neg_one_smul]
      rw [hu_eq, hv_eq, show -u - -v = -(u - v) by abel, norm_neg]
  rw [huv_eq]
  calc ‖‖au‖⁻¹ • au - ‖av‖⁻¹ • av‖
      ≤ 2 * ‖au‖⁻¹ * ‖au - av‖ := hunit_diff
    _ = 2 * |cu| * ‖au - av‖ := by rw [hau_norm, inv_inv]
    _ ≤ 2 * 43 * (43 * r) := by gcongr
    _ ≤ 4000 * r := by linarith

private lemma lintegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma measurable_tri2_comp {α : Type*} [MeasurableSpace α]
    {f₁ f₂ f₃ : α → E 2} (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    Measurable (fun a => invPow 0.994 (tri2 (f₁ a) (f₂ a) (f₃ a))) := by
  have hc : ∀ i : Fin 2, Measurable (fun v : E 2 => v i) := fun i => (PiLp.continuous_apply 2 _ i).measurable
  refine (measurable_invPow 0.994).comp ?_
  unfold tri2
  exact (((((hc 0).comp h₂).sub ((hc 0).comp h₁)).mul (((hc 1).comp h₃).sub ((hc 1).comp h₁))).sub
    ((((hc 1).comp h₂).sub ((hc 1).comp h₁)).mul (((hc 0).comp h₃).sub ((hc 0).comp h₁)))).abs

private lemma measurable_det3_comp {α : Type*} [MeasurableSpace α]
    {f₁ f₂ f₃ : α → E 3} (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    Measurable (fun a => invPow 0.994 (det3 (f₁ a) (f₂ a) (f₃ a))) := by
  have hc : ∀ i : Fin 3, Measurable (fun v : E 3 => v i) := fun i => (PiLp.continuous_apply 2 _ i).measurable
  refine (measurable_invPow 0.994).comp ?_
  have hrew : (fun a => det3 (f₁ a) (f₂ a) (f₃ a)) = fun a =>
      |f₁ a 0 * f₂ a 1 * f₃ a 2 - f₁ a 0 * f₂ a 2 * f₃ a 1 - f₁ a 1 * f₂ a 0 * f₃ a 2 +
        f₁ a 1 * f₂ a 2 * f₃ a 0 + f₁ a 2 * f₂ a 0 * f₃ a 1 - f₁ a 2 * f₂ a 1 * f₃ a 0| := by
    ext a; unfold det3; rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hrew]
  exact (((((((((hc 0).comp h₁).mul ((hc 1).comp h₂)).mul ((hc 2).comp h₃)).sub
    ((((hc 0).comp h₁).mul ((hc 2).comp h₂)).mul ((hc 1).comp h₃))).sub
    ((((hc 1).comp h₁).mul ((hc 0).comp h₂)).mul ((hc 2).comp h₃))).add
    ((((hc 1).comp h₁).mul ((hc 2).comp h₂)).mul ((hc 0).comp h₃))).add
    ((((hc 2).comp h₁).mul ((hc 0).comp h₂)).mul ((hc 1).comp h₃))).sub
    ((((hc 2).comp h₁).mul ((hc 1).comp h₂)).mul ((hc 0).comp h₃))).abs

/-- Spherical `det3` inverse `0.994`-moment for a measure on `S² ⊂ E 3` with ball exponent `1.4975`. -/
private lemma sphere_det3_inv_moment {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : Measure (E 3)) [IsFiniteMeasure lam],
      lam (Metric.sphere (0 : E 3) 1)ᶜ = 0 →
      HasBallBoundE lam 1.4975 K →
      ∫⁻ u₂, ∫⁻ u₃, ∫⁻ u₄, invPow 0.994 (det3 u₂ u₃ u₄) ∂lam ∂lam ∂lam ≤
        ENNReal.ofReal (C * (lam univ).toReal) := by
  set K_chart : ℝ := 2 * (ballCoverCount 3 1 : ℝ) * K * (8000 : ℝ) ^ (1.4975 : ℝ)
  have hKc_pos : 0 < K_chart := by
    have : 0 < (ballCoverCount 3 1 : ℝ) := by exact_mod_cast ballCoverCount_pos 3 1
    positivity
  obtain ⟨Cp, hCp_pos, hCp⟩ := planar_triangle_inv_moment (R := 170) (K := K_chart) (by norm_num) hKc_pos
  set C : ℝ := 7 * (120 : ℝ) ^ (3 * (0.994 : ℝ)) * Cp
  refine ⟨C, by positivity, fun lam _ hsph hbb => ?_⟩
  have hsupp1 : lam (Metric.closedBall (0 : E 3) 1)ᶜ = 0 :=
    measure_mono_null (show (Metric.closedBall (0 : E 3) 1)ᶜ ⊆ (Metric.sphere (0 : E 3) 1)ᶜ from
      fun u hu h => hu (by
        rw [Metric.mem_closedBall, dist_zero_right]; rw [Metric.mem_sphere, dist_zero_right] at h; exact h.le)) hsph
  -- For each `t : Fin 7`, define the restricted chart measure `μ_t` on `E 2`
  let S : Fin 7 → Set (E 3) := fun t => {u : E 3 | ‖u‖ = 1 ∧ 1 / 120 ≤ |inner ℝ u (wVec t)|}
  have hS_meas : ∀ t : Fin 7, MeasurableSet (S t) := fun t => by
    have h1 : MeasurableSet {u : E 3 | ‖u‖ = 1} := (isClosed_eq continuous_norm continuous_const).measurableSet
    have h2 : MeasurableSet {u : E 3 | 1 / 120 ≤ |inner ℝ u (wVec t)|} :=
      (isClosed_le continuous_const (continuous_abs.comp (continuous_id.inner continuous_const))).measurableSet
    exact h1.inter h2
  -- Show each chart pushforward satisfies `HasBallBoundE` with `K_chart` and support in `closedBall 0 170`
  have hchart_bound : ∀ t : Fin 7,
      ∫⁻ u₂ in S t, ∫⁻ u₃ in S t, ∫⁻ u₄ in S t,
        invPow 0.994 (tri2 (gnomonic t u₂) (gnomonic t u₃) (gnomonic t u₄)) ∂lam ∂lam ∂lam ≤
      ENNReal.ofReal (Cp * (lam univ).toReal) := by
    intro t
    set lam_t : Measure (E 3) := lam.restrict (S t)
    set μ_t : Measure (E 2) := lam_t.map (gnomonic t)
    have : IsFiniteMeasure lam_t := inferInstance
    have : IsFiniteMeasure μ_t := Measure.isFiniteMeasure_map lam_t (gnomonic t)
    have hsupp_t : μ_t (Metric.closedBall (0 : E 2) 170)ᶜ = 0 := by
      rw [Measure.map_apply (measurable_gnomonic t) measurableSet_closedBall.compl,
        Measure.restrict_apply ((measurable_gnomonic t) measurableSet_closedBall.compl)]
      have hempty : gnomonic t ⁻¹' (Metric.closedBall (0 : E 2) 170)ᶜ ∩ S t = ∅ := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
        intro hnot ⟨hu, hc⟩
        exact hnot (gnomonic_mem_closedBall t hu hc)
      rw [hempty, measure_empty]
    have hbb_t : HasBallBoundE μ_t 1.4975 K_chart := by
      intro p r hr _
      rw [Measure.map_apply (measurable_gnomonic t) measurableSet_closedBall,
        Measure.restrict_apply ((measurable_gnomonic t) measurableSet_closedBall)]
      let A_pos : Set (E 3) := {u ∈ gnomonic t ⁻¹' Metric.closedBall p r ∩ S t | 0 < inner ℝ u (wVec t)}
      let A_neg : Set (E 3) := {u ∈ gnomonic t ⁻¹' Metric.closedBall p r ∩ S t | inner ℝ u (wVec t) < 0}
      have hsub_pn : gnomonic t ⁻¹' Metric.closedBall p r ∩ S t ⊆ A_pos ∪ A_neg := by
        intro u ⟨hp, hu, hc⟩
        rcases lt_or_gt_of_ne (show inner ℝ u (wVec t) ≠ 0 by
          intro h0; rw [h0, abs_zero] at hc; norm_num at hc) with hlt | hgt
        · exact Or.inr ⟨⟨hp, hu, hc⟩, hlt⟩
        · exact Or.inl ⟨⟨hp, hu, hc⟩, hgt⟩
      have hhalf_bd : ∀ A : Set (E 3),
          (∀ u ∈ A, ∀ v ∈ A, ‖u - v‖ ≤ 8000 * r) →
          lam A ≤ ENNReal.ofReal ((ballCoverCount 3 1 : ℝ) * K * (8000 * r) ^ (1.4975 : ℝ)) := by
        intro A hdiam
        rcases A.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
        · simp
        · have hsub : A ⊆ Metric.closedBall u₀ (8000 * r) := fun u hu => by
            rw [Metric.mem_closedBall, dist_eq_norm]; exact hdiam u hu u₀ hu₀
          exact (measure_mono hsub).trans
            (hasBallBoundE_all_r (n := 3) (R := 1) le_rfl (by norm_num) hK.le hsupp1 hbb u₀ (by positivity))
      have hpos_bd : lam A_pos ≤ ENNReal.ofReal ((ballCoverCount 3 1 : ℝ) * K * (8000 * r) ^ (1.4975 : ℝ)) := by
        refine hhalf_bd A_pos fun u hu v hv => ?_
        have hg : ‖gnomonic t u - gnomonic t v‖ ≤ 2 * r := by
          have h1 : dist (gnomonic t u) p ≤ r := hu.1.1
          have h2 : dist (gnomonic t v) p ≤ r := hv.1.1
          rw [← dist_eq_norm]
          exact (dist_triangle_right _ _ p).trans (by linarith)
        exact (gnomonic_dist_le t hu.1.2.1 hv.1.2.1 (Or.inl ⟨hu.2, hv.2⟩)).trans (by linarith)
      have hneg_bd : lam A_neg ≤ ENNReal.ofReal ((ballCoverCount 3 1 : ℝ) * K * (8000 * r) ^ (1.4975 : ℝ)) := by
        refine hhalf_bd A_neg fun u hu v hv => ?_
        have hg : ‖gnomonic t u - gnomonic t v‖ ≤ 2 * r := by
          have h1 : dist (gnomonic t u) p ≤ r := hu.1.1
          have h2 : dist (gnomonic t v) p ≤ r := hv.1.1
          rw [← dist_eq_norm]
          exact (dist_triangle_right _ _ p).trans (by linarith)
        exact (gnomonic_dist_le t hu.1.2.1 hv.1.2.1 (Or.inr ⟨hu.2, hv.2⟩)).trans (by linarith)
      calc lam (gnomonic t ⁻¹' Metric.closedBall p r ∩ S t)
          ≤ lam (A_pos ∪ A_neg) := measure_mono hsub_pn
        _ ≤ lam A_pos + lam A_neg := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((ballCoverCount 3 1 : ℝ) * K * (8000 * r) ^ (1.4975 : ℝ)) +
              ENNReal.ofReal ((ballCoverCount 3 1 : ℝ) * K * (8000 * r) ^ (1.4975 : ℝ)) :=
            add_le_add hpos_bd hneg_bd
        _ = ENNReal.ofReal (K_chart * r ^ (1.4975 : ℝ)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp only [K_chart]
            rw [Real.mul_rpow (by norm_num) hr.le]; ring
    -- Push forward triple integral via `lintegral_map`
    have hmap3 : ∫⁻ u₂, ∫⁻ u₃, ∫⁻ u₄,
        invPow 0.994 (tri2 (gnomonic t u₂) (gnomonic t u₃) (gnomonic t u₄)) ∂lam_t ∂lam_t ∂lam_t =
        ∫⁻ x, ∫⁻ y₁, ∫⁻ y₂, invPow 0.994 (tri2 x y₁ y₂) ∂μ_t ∂μ_t ∂μ_t := by
      have hm_y2 : ∀ x y₁ : E 2, Measurable (fun y₂ : E 2 => invPow 0.994 (tri2 x y₁ y₂)) := fun x y₁ =>
        measurable_tri2_comp measurable_const measurable_const measurable_id
      have h3 : ∀ x y₁ : E 2, ∫⁻ y₂, invPow 0.994 (tri2 x y₁ y₂) ∂μ_t =
          ∫⁻ u₄, invPow 0.994 (tri2 x y₁ (gnomonic t u₄)) ∂lam_t := fun x y₁ =>
        lintegral_map (hm_y2 x y₁) (measurable_gnomonic t)
      have hm_y1 : ∀ x : E 2, Measurable (fun y₁ : E 2 => ∫⁻ y₂, invPow 0.994 (tri2 x y₁ y₂) ∂μ_t) := fun x =>
        Measurable.lintegral_prod_right' (f := fun p : E 2 × E 2 => invPow 0.994 (tri2 x p.1 p.2))
          (measurable_tri2_comp measurable_const measurable_fst measurable_snd)
      have h2 : ∀ x : E 2, ∫⁻ y₁, (∫⁻ y₂, invPow 0.994 (tri2 x y₁ y₂) ∂μ_t) ∂μ_t =
          ∫⁻ u₃, ∫⁻ u₄, invPow 0.994 (tri2 x (gnomonic t u₃) (gnomonic t u₄)) ∂lam_t ∂lam_t := by
        intro x
        rw [lintegral_map (hm_y1 x) (measurable_gnomonic t)]
        exact lintegral_congr fun u₃ => h3 x (gnomonic t u₃)
      have hm_xy : Measurable (fun p : E 2 × E 2 => ∫⁻ y₂, invPow 0.994 (tri2 p.1 p.2 y₂) ∂μ_t) :=
        Measurable.lintegral_prod_right' (f := fun q : (E 2 × E 2) × E 2 => invPow 0.994 (tri2 q.1.1 q.1.2 q.2))
          (measurable_tri2_comp (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd)
      have hm_x : Measurable (fun x : E 2 => ∫⁻ y₁, ∫⁻ y₂, invPow 0.994 (tri2 x y₁ y₂) ∂μ_t ∂μ_t) :=
        Measurable.lintegral_prod_right' hm_xy
      rw [lintegral_map hm_x (measurable_gnomonic t)]
      exact (lintegral_congr fun u₂ => h2 (gnomonic t u₂)).symm
    have hμ_univ : (μ_t univ).toReal ≤ (lam univ).toReal := by
      have hle : μ_t univ ≤ lam univ := by
        rw [Measure.map_apply (measurable_gnomonic t) MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ]
        exact measure_mono (subset_univ _)
      exact ENNReal.toReal_mono (measure_lt_top lam univ).ne hle
    exact (hmap3.le.trans (hCp μ_t hsupp_t hbb_t)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hμ_univ hCp_pos.le))
  -- Pointwise bound over `t : Fin 7` on `(sphere 0 1)³`
  have hpt : ∀ u₂ u₃ u₄ : E 3, u₂ ∈ Metric.sphere (0 : E 3) 1 →
      u₃ ∈ Metric.sphere (0 : E 3) 1 → u₄ ∈ Metric.sphere (0 : E 3) 1 →
      invPow 0.994 (det3 u₂ u₃ u₄) ≤
      ∑ t : Fin 7, ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
        (S t).indicator (fun a => (S t).indicator (fun b => (S t).indicator
          (fun c => invPow 0.994 (tri2 (gnomonic t a) (gnomonic t b) (gnomonic t c))) u₄) u₃) u₂ := by
    intro u₂ u₃ u₄ hu₂ hu₃ hu₄
    rw [Metric.mem_sphere, dist_zero_right] at hu₂ hu₃ hu₄
    obtain ⟨t, ht2, ht3, ht4⟩ := exists_good_pole hu₂ hu₃ hu₄
    refine le_trans ?_ (Finset.single_le_sum (f := fun t : Fin 7 =>
      ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
        (S t).indicator (fun a => (S t).indicator (fun b => (S t).indicator
          (fun c => invPow 0.994 (tri2 (gnomonic t a) (gnomonic t b) (gnomonic t c))) u₄) u₃) u₂)
      (fun _ _ => zero_le) (Finset.mem_univ t))
    have hmem2 : u₂ ∈ S t := ⟨hu₂, ht2⟩
    have hmem3 : u₃ ∈ S t := ⟨hu₃, ht3⟩
    have hmem4 : u₄ ∈ S t := ⟨hu₄, ht4⟩
    simp only [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem3, Set.indicator_of_mem hmem4]
    have hc2 : inner ℝ u₂ (wVec t) ≠ 0 := by intro h0; rw [h0, abs_zero] at ht2; norm_num at ht2
    have hc3 : inner ℝ u₃ (wVec t) ≠ 0 := by intro h0; rw [h0, abs_zero] at ht3; norm_num at ht3
    have hc4 : inner ℝ u₄ (wVec t) ≠ 0 := by intro h0; rw [h0, abs_zero] at ht4; norm_num at ht4
    rw [det3_eq_gnomonic t hc2 hc3 hc4]
    have hprod_ge : (1 / 120 : ℝ) ^ 3 ≤ |inner ℝ u₂ (wVec t)| * |inner ℝ u₃ (wVec t)| * |inner ℝ u₄ (wVec t)| := by
      have h12 : (1 / 120 : ℝ) * (1 / 120) ≤ |inner ℝ u₂ (wVec t)| * |inner ℝ u₃ (wVec t)| :=
        mul_le_mul ht2 ht3 (by norm_num) (abs_nonneg _)
      have h123 : ((1 / 120 : ℝ) * (1 / 120)) * (1 / 120) ≤
          (|inner ℝ u₂ (wVec t)| * |inner ℝ u₃ (wVec t)|) * |inner ℝ u₄ (wVec t)| :=
        mul_le_mul h12 ht4 (by norm_num) (by positivity)
      linarith [show (1 / 120 : ℝ) ^ 3 = (1 / 120 : ℝ) * (1 / 120) * (1 / 120) by ring]
    have hinv_le : invPow 0.994 (|inner ℝ u₂ (wVec t)| * |inner ℝ u₃ (wVec t)| * |inner ℝ u₄ (wVec t)|) ≤
        ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) := by
      calc invPow 0.994 (|inner ℝ u₂ (wVec t)| * |inner ℝ u₃ (wVec t)| * |inner ℝ u₄ (wVec t)|)
          ≤ invPow 0.994 ((1 / 120 : ℝ) ^ 3) := invPow_antitone (by norm_num) hprod_ge
        _ = ENNReal.ofReal (((1 / 120 : ℝ) ^ 3) ^ (-(0.994 : ℝ))) := invPow_of_pos (by positivity)
        _ = ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) := by
            congr 1
            rw [one_div, inv_pow, ← Real.rpow_natCast, Real.inv_rpow (by positivity),
              ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
            push_cast; congr 1; ring
    rw [invPow_mul (by positivity) (tri2_nonneg _ _ _)]
    gcongr
  -- Integrate `hpt` over `lam × lam × lam`
  have hae_sph : ∀ᵐ u ∂lam, u ∈ Metric.sphere (0 : E 3) 1 := mem_ae_iff.mpr hsph
  calc ∫⁻ u₂, ∫⁻ u₃, ∫⁻ u₄, invPow 0.994 (det3 u₂ u₃ u₄) ∂lam ∂lam ∂lam
      ≤ ∫⁻ u₂, ∫⁻ u₃, ∫⁻ u₄,
          (∑ t : Fin 7, ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
            (S t).indicator (fun a => (S t).indicator (fun b => (S t).indicator
              (fun c => invPow 0.994 (tri2 (gnomonic t a) (gnomonic t b) (gnomonic t c))) u₄) u₃) u₂)
          ∂lam ∂lam ∂lam := by
        refine lintegral_mono_ae (hae_sph.mono fun u₂ hu₂ => ?_)
        refine lintegral_mono_ae (hae_sph.mono fun u₃ hu₃ => ?_)
        exact lintegral_mono_ae (hae_sph.mono fun u₄ hu₄ => hpt u₂ u₃ u₄ hu₂ hu₃ hu₄)
    _ = ∑ t : Fin 7, ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
          ∫⁻ u₂ in S t, ∫⁻ u₃ in S t, ∫⁻ u₄ in S t,
            invPow 0.994 (tri2 (gnomonic t u₂) (gnomonic t u₃) (gnomonic t u₄)) ∂lam ∂lam ∂lam := by
        have hm_term : ∀ t : Fin 7, ∀ u₂ u₃ : E 3, Measurable (fun u₄ : E 3 =>
            ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
              (S t).indicator (fun a => (S t).indicator (fun b => (S t).indicator
                (fun c => invPow 0.994 (tri2 (gnomonic t a) (gnomonic t b) (gnomonic t c))) u₄) u₃) u₂) := by
          intro t u₂ u₃
          refine measurable_const.mul ?_
          by_cases h2 : u₂ ∈ S t <;> by_cases h3 : u₃ ∈ S t <;> simp [h2, h3]
          refine Measurable.indicator ?_ (hS_meas t)
          exact measurable_tri2_comp measurable_const measurable_const (measurable_gnomonic t)
        have hstep3 : ∀ u₂ u₃ : E 3,
            (∫⁻ u₄, ∑ t : Fin 7, ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
              (S t).indicator (fun a => (S t).indicator (fun b => (S t).indicator
                (fun c => invPow 0.994 (tri2 (gnomonic t a) (gnomonic t b) (gnomonic t c))) u₄) u₃) u₂ ∂lam) =
            ∑ t : Fin 7, ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
              (S t).indicator (fun a => (S t).indicator (fun b =>
                ∫⁻ u₄ in S t, invPow 0.994 (tri2 (gnomonic t a) (gnomonic t b) (gnomonic t u₄)) ∂lam) u₃) u₂ := by
          intro u₂ u₃
          rw [lintegral_finset_sum_aux _ fun t _ => hm_term t u₂ u₃]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          by_cases h2 : u₂ ∈ S t <;> by_cases h3 : u₃ ∈ S t <;> simp [h2, h3, lintegral_indicator (hS_meas t)]
        simp_rw [hstep3]
        have hm_term2 : ∀ t : Fin 7, ∀ u₂ : E 3, Measurable (fun u₃ : E 3 =>
            ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
              (S t).indicator (fun a => (S t).indicator (fun b =>
                ∫⁻ u₄ in S t, invPow 0.994 (tri2 (gnomonic t a) (gnomonic t b) (gnomonic t u₄)) ∂lam) u₃) u₂) := by
          intro t u₂
          refine measurable_const.mul ?_
          by_cases h2 : u₂ ∈ S t <;> simp [h2]
          refine Measurable.indicator ?_ (hS_meas t)
          exact Measurable.lintegral_prod_right' (f := fun p : E 3 × E 3 =>
              invPow 0.994 (tri2 (gnomonic t u₂) (gnomonic t p.1) (gnomonic t p.2)))
            (measurable_tri2_comp measurable_const ((measurable_gnomonic t).comp measurable_fst)
              ((measurable_gnomonic t).comp measurable_snd))
        have hstep2 : ∀ u₂ : E 3,
            (∫⁻ u₃, ∑ t : Fin 7, ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
              (S t).indicator (fun a => (S t).indicator (fun b =>
                ∫⁻ u₄ in S t, invPow 0.994 (tri2 (gnomonic t a) (gnomonic t b) (gnomonic t u₄)) ∂lam) u₃) u₂ ∂lam) =
            ∑ t : Fin 7, ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
              (S t).indicator (fun a =>
                ∫⁻ u₃ in S t, ∫⁻ u₄ in S t,
                  invPow 0.994 (tri2 (gnomonic t a) (gnomonic t u₃) (gnomonic t u₄)) ∂lam ∂lam) u₂ := by
          intro u₂
          rw [lintegral_finset_sum_aux _ fun t _ => hm_term2 t u₂]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          by_cases h2 : u₂ ∈ S t <;> simp [h2, lintegral_indicator (hS_meas t)]
        simp_rw [hstep2]
        have hm_term1 : ∀ t : Fin 7, Measurable (fun u₂ : E 3 =>
            ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) *
              (S t).indicator (fun a =>
                ∫⁻ u₃ in S t, ∫⁻ u₄ in S t,
                  invPow 0.994 (tri2 (gnomonic t a) (gnomonic t u₃) (gnomonic t u₄)) ∂lam ∂lam) u₂) := by
          intro t
          refine measurable_const.mul (Measurable.indicator ?_ (hS_meas t))
          have hm_23 : Measurable (fun p : E 3 × E 3 =>
              ∫⁻ u₄ in S t, invPow 0.994 (tri2 (gnomonic t p.1) (gnomonic t p.2) (gnomonic t u₄)) ∂lam) :=
            Measurable.lintegral_prod_right' (f := fun q : (E 3 × E 3) × E 3 =>
                invPow 0.994 (tri2 (gnomonic t q.1.1) (gnomonic t q.1.2) (gnomonic t q.2)))
              (measurable_tri2_comp ((measurable_gnomonic t).comp (measurable_fst.comp measurable_fst))
                ((measurable_gnomonic t).comp (measurable_snd.comp measurable_fst))
                ((measurable_gnomonic t).comp measurable_snd))
          exact Measurable.lintegral_prod_right' hm_23
        rw [lintegral_finset_sum_aux _ fun t _ => hm_term1 t]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (hS_meas t)]
    _ ≤ ∑ _t : Fin 7, ENNReal.ofReal ((120 : ℝ) ^ (3 * (0.994 : ℝ))) * ENNReal.ofReal (Cp * (lam univ).toReal) :=
        Finset.sum_le_sum fun t _ => by gcongr; exact hchart_bound t
    _ = ENNReal.ofReal (C * (lam univ).toReal) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; dsimp only [C]; ring

/-- 3D `det3` inverse `0.994`-moment for a measure `ν₃` on `E 3` with ball exponent `2.4975`. -/
private lemma e3_det3_inv_moment {R K : ℝ} (hR : 1 ≤ R) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (E 3)) [IsFiniteMeasure ν],
      ν (Metric.closedBall (0 : E 3) R)ᶜ = 0 →
      HasBallBoundE ν 2.4975 K →
      ∫⁻ v₂, ∫⁻ v₃, ∫⁻ v₄, invPow 0.994 (det3 v₂ v₃ v₄) ∂ν ∂ν ∂ν ≤ ENNReal.ofReal C := by
  obtain ⟨Crad, hCrad_pos, hCrad⟩ :=
    lintegral_invPow_norm_le (n := 3) (R := R) (d := 2.4975) (K := K) (η := 0.994)
      hR hK (by norm_num) (by norm_num)
  set K' : ℝ := (ballCoverCount 3 R : ℝ) * K
  have hK'_pos : 0 < K' := by
    have : 0 < (ballCoverCount 3 R : ℝ) := by exact_mod_cast ballCoverCount_pos 3 R
    positivity
  set q : ℝ := (2 : ℝ) ^ (-((2.4975 : ℝ) - 0.994))
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set K_lam : ℝ := (2 : ℝ) ^ (0.994 : ℝ) * 3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) *
    R ^ ((2.4975 : ℝ) - 0.994) * (1 - q)⁻¹
  have hKlam_pos : 0 < K_lam := by positivity
  obtain ⟨Csph, hCsph_pos, hCsph⟩ := sphere_det3_inv_moment hKlam_pos
  refine ⟨Csph * Crad, by positivity, fun ν _ hsupp hbb => ?_⟩
  have hzero : ν {0} = 0 := by
    have hle : ∀ k : ℕ, ν {0} ≤ ENNReal.ofReal (K * ((2 : ℝ)⁻¹ ^ k) ^ (2.4975 : ℝ)) := fun k =>
      (measure_mono (by intro y hy; simp only [mem_singleton_iff] at hy; subst hy; simp [Metric.mem_closedBall])).trans
        (hbb 0 ((2 : ℝ)⁻¹ ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (K * ((2 : ℝ)⁻¹ ^ k) ^ (2.4975 : ℝ))) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹ ^ k) ^ (2.4975 : ℝ)) atTop (nhds 0) := by
        have : (fun k : ℕ => ((2 : ℝ)⁻¹ ^ k) ^ (2.4975 : ℝ)) = fun k : ℕ => ((2 : ℝ)⁻¹ ^ (2.4975 : ℝ)) ^ k := by
          ext k; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
        rw [this]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
      simpa using h1.const_mul K
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le
  -- Define weighted radial pushforward `lam` on `S² ⊂ E 3`
  let w : E 3 → ℝ≥0∞ := fun v => invPow 0.994 ‖v‖
  have hw_meas : Measurable w := (measurable_invPow 0.994).comp continuous_norm.measurable
  let nrm : E 3 → E 3 := fun v => (‖v‖⁻¹) • v
  have hnrm_meas : Measurable nrm := (continuous_norm.measurable.inv).smul measurable_id
  set ν_w : Measure (E 3) := ν.withDensity w
  set lam : Measure (E 3) := ν_w.map nrm
  have hνw_univ : ν_w univ ≤ ENNReal.ofReal Crad := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h0 := hCrad ν hsupp hbb 0
    simpa [w] using h0
  have : IsFiniteMeasure ν_w := ⟨lt_of_le_of_lt hνw_univ ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure lam := Measure.isFiniteMeasure_map ν_w nrm
  have hlam_univ : (lam univ).toReal ≤ Crad := by
    have h1 : lam univ ≤ ENNReal.ofReal Crad := by
      rw [Measure.map_apply hnrm_meas MeasurableSet.univ, preimage_univ]
      exact hνw_univ
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (by rw [ENNReal.toReal_ofReal hCrad_pos.le])
  have hlam_sph : lam (Metric.sphere (0 : E 3) 1)ᶜ = 0 := by
    rw [Measure.map_apply hnrm_meas (Metric.isClosed_sphere (x := (0 : E 3)) (ε := 1)).measurableSet.compl,
      withDensity_apply _ (hnrm_meas (Metric.isClosed_sphere (x := (0 : E 3)) (ε := 1)).measurableSet.compl)]
    have hsub : nrm ⁻¹' (Metric.sphere (0 : E 3) 1)ᶜ ⊆ {0} := by
      intro v hv
      simp only [mem_preimage, mem_compl_iff, Metric.mem_sphere, dist_zero_right] at hv
      by_contra hne
      have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
      apply hv
      dsimp only [nrm]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    exact setLIntegral_measure_zero _ _ (measure_mono_null hsub hzero)
  -- Prove `HasBallBoundE lam 1.4975 K_lam` via dyadic shells `R * 2^(-k)`
  have hlam_bb : HasBallBoundE lam 1.4975 K_lam := by
    intro u₀ a ha ha1
    rw [Measure.map_apply hnrm_meas measurableSet_closedBall,
      withDensity_apply _ (hnrm_meas measurableSet_closedBall)]
    let cap : Set (E 3) := nrm ⁻¹' Metric.closedBall u₀ a
    let sh : ℕ → Set (E 3) := fun k => {v : E 3 | R * (2 : ℝ)⁻¹ ^ (k + 1) < ‖v‖ ∧ ‖v‖ ≤ R * (2 : ℝ)⁻¹ ^ k}
    have hcov : cap ⊆ {0} ∪ (Metric.closedBall (0 : E 3) R)ᶜ ∪ ⋃ k : ℕ, (cap ∩ sh k) := by
      intro v hv
      by_cases hv0 : v = 0
      · exact Or.inl (Or.inl hv0)
      · by_cases hvR : ‖v‖ ≤ R
        · right
          have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          have hex : ∃ k : ℕ, R * (2 : ℝ)⁻¹ ^ (k + 1) < ‖v‖ := by
            have ht : Tendsto (fun k : ℕ => R * (2 : ℝ)⁻¹ ^ (k + 1)) atTop (nhds 0) := by
              have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
                (tendsto_add_atTop_nat 1)
              simpa using this.const_mul R
            exact ((tendsto_order.mp ht).2 ‖v‖ hvpos).exists
          set k := Nat.find hex
          refine mem_iUnion.mpr ⟨k, hv, Nat.find_spec hex, ?_⟩
          by_cases hk0 : k = 0
          · simpa [hk0] using hvR
          · have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
            push Not at hprev
            have hk_eq : Nat.find hex - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
            rwa [hk_eq] at hprev
        · exact Or.inl (Or.inr (by simp [Metric.mem_closedBall, hvR]))
    have hsh_bd : ∀ k : ℕ, ∫⁻ v in cap ∩ sh k, w v ∂ν ≤
        ENNReal.ofReal ((2 : ℝ) ^ (0.994 : ℝ) * 3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) *
          R ^ ((2.4975 : ℝ) - 0.994) * a ^ (1.4975 : ℝ) * q ^ k) := by
      intro k
      rcases (cap ∩ sh k).eq_empty_or_nonempty with hemp | ⟨v₀, hv₀_cap, hv₀_sh⟩
      · rw [hemp, setLIntegral_empty]; exact zero_le
      · set rk : ℝ := R * (2 : ℝ)⁻¹ ^ k
        have hrk_pos : 0 < rk := by dsimp only [rk]; positivity
        have hu₀_le : ‖u₀‖ ≤ 2 := by
          have hv₀_ne : v₀ ≠ 0 := by
            intro h0; have := hv₀_sh.1; rw [h0, norm_zero] at this; linarith [show (0 : ℝ) < R * (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
          have hnrm1 : ‖nrm v₀‖ = 1 := by
            dsimp only [nrm]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv₀_ne)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
          have hdist : ‖nrm v₀ - u₀‖ ≤ a := by simpa [cap, Metric.mem_closedBall, dist_eq_norm] using hv₀_cap
          have := norm_sub_norm_le u₀ (nrm v₀)
          rw [norm_sub_rev] at this
          linarith
        -- Cover `cap ∩ sh k` by `M = Nat.ceil (1 / a) + 1 ≤ 3 / a` balls of radius `2 * a * rk`
        set M : ℕ := Nat.ceil (1 / a) + 1
        let ctr : Fin M → E 3 := fun m => (rk / 2 + (m : ℝ) * (a * rk / 2)) • u₀
        have hcov_sh : cap ∩ sh k ⊆ ⋃ m : Fin M, Metric.closedBall (ctr m) (2 * a * rk) := by
          intro v ⟨hv_cap, hv_lo, hv_hi⟩
          have hv_lo' : rk / 2 < ‖v‖ := by
            dsimp only [rk]
            have hpow : R * (2 : ℝ)⁻¹ ^ (k + 1) = R * (2 : ℝ)⁻¹ ^ k / 2 := by rw [pow_succ]; ring
            linarith
          have hstep_pos : 0 < a * rk / 2 := by positivity
          have hnn : 0 ≤ (‖v‖ - rk / 2) / (a * rk / 2) := div_nonneg (by linarith) hstep_pos.le
          set mn : ℕ := ⌊(‖v‖ - rk / 2) / (a * rk / 2)⌋₊
          have hmn_lt : mn < M := by
            have h1 : (mn : ℝ) ≤ (‖v‖ - rk / 2) / (a * rk / 2) := Nat.floor_le hnn
            have h2 : (‖v‖ - rk / 2) / (a * rk / 2) ≤ 1 / a := by
              have hv_hi' : ‖v‖ ≤ rk := hv_hi
              rw [div_le_div_iff₀ hstep_pos ha]; nlinarith [hv_hi']
            have h3 : mn ≤ Nat.ceil (1 / a) := by exact_mod_cast h1.trans (h2.trans (Nat.le_ceil _))
            omega
          refine mem_iUnion.mpr ⟨⟨mn, hmn_lt⟩, ?_⟩
          rw [Metric.mem_closedBall, dist_eq_norm]
          set tm : ℝ := rk / 2 + (mn : ℝ) * (a * rk / 2)
          have htm_diff : |‖v‖ - tm| ≤ a * rk / 2 := by
            have hlo : (mn : ℝ) * (a * rk / 2) ≤ ‖v‖ - rk / 2 := (le_div_iff₀ hstep_pos).mp (Nat.floor_le hnn)
            have hhi : ‖v‖ - rk / 2 < ((mn : ℝ) + 1) * (a * rk / 2) := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
            dsimp only [tm]; rw [abs_le]; constructor <;> linarith
          have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_lo'; linarith
          have hv_eq : v = ‖v‖ • nrm v := by
            dsimp only [nrm]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv_ne), one_smul]
          have hdist_u : ‖nrm v - u₀‖ ≤ a := by simpa [cap, Metric.mem_closedBall, dist_eq_norm] using hv_cap
          calc ‖v - ctr ⟨mn, hmn_lt⟩‖
              = ‖‖v‖ • (nrm v - u₀) + (‖v‖ - tm) • u₀‖ := by
                dsimp only [ctr, tm]; conv_lhs => rw [hv_eq]
                rw [smul_sub, sub_smul]; congr 1; abel
            _ ≤ ‖‖v‖ • (nrm v - u₀)‖ + ‖(‖v‖ - tm) • u₀‖ := norm_add_le _ _
            _ = ‖v‖ * ‖nrm v - u₀‖ + |‖v‖ - tm| * ‖u₀‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            _ ≤ rk * a + (a * rk / 2) * 2 := by
                have h1 : ‖v‖ * ‖nrm v - u₀‖ ≤ rk * a := mul_le_mul hv_hi hdist_u (norm_nonneg _) hrk_pos.le
                have h2 : |‖v‖ - tm| * ‖u₀‖ ≤ (a * rk / 2) * 2 := mul_le_mul htm_diff hu₀_le (norm_nonneg _) (by positivity)
                linarith
            _ = 2 * a * rk := by ring
        have hM_le : (M : ℝ) ≤ 3 / a := by
          have hceil : (Nat.ceil (1 / a) : ℝ) < 1 / a + 1 := Nat.ceil_lt_add_one (by positivity)
          have h1a : (1 : ℝ) ≤ 1 / a := (one_le_div ha).mpr ha1
          have hM_cast : (M : ℝ) = (Nat.ceil (1 / a) : ℝ) + 1 := by simp [M]
          have h3a : 1 / a + 1 / a + 1 / a = 3 / a := by ring
          linarith
        have hν_sh : ν (cap ∩ sh k) ≤ ENNReal.ofReal (3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) *
            a ^ (1.4975 : ℝ) * rk ^ (2.4975 : ℝ)) := by
          calc ν (cap ∩ sh k)
              ≤ ν (⋃ m : Fin M, Metric.closedBall (ctr m) (2 * a * rk)) := measure_mono hcov_sh
            _ ≤ ∑ m : Fin M, ν (Metric.closedBall (ctr m) (2 * a * rk)) := measure_iUnion_fintype_le _ _
            _ ≤ ∑ _m : Fin M, ENNReal.ofReal (K' * (2 * a * rk) ^ (2.4975 : ℝ)) :=
                Finset.sum_le_sum fun m _ =>
                  hasBallBoundE_all_r hR (by norm_num) hK.le hsupp hbb (ctr m) (by positivity)
            _ = ENNReal.ofReal ((M : ℝ) * (K' * (2 * a * rk) ^ (2.4975 : ℝ))) := by
                simp [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) * a ^ (1.4975 : ℝ) * rk ^ (2.4975 : ℝ)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [Real.mul_rpow (by positivity) hrk_pos.le, Real.mul_rpow (by norm_num) ha.le]
                have hap : a⁻¹ * a ^ (2.4975 : ℝ) = a ^ (1.4975 : ℝ) := by
                  rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 1; norm_num
                calc (M : ℝ) * (K' * ((2 : ℝ) ^ (2.4975 : ℝ) * a ^ (2.4975 : ℝ) * rk ^ (2.4975 : ℝ)))
                    ≤ (3 / a) * (K' * ((2 : ℝ) ^ (2.4975 : ℝ) * a ^ (2.4975 : ℝ) * rk ^ (2.4975 : ℝ))) :=
                      mul_le_mul_of_nonneg_right hM_le (by positivity)
                  _ = 3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) * (a⁻¹ * a ^ (2.4975 : ℝ)) * rk ^ (2.4975 : ℝ) := by ring
                  _ = 3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) * a ^ (1.4975 : ℝ) * rk ^ (2.4975 : ℝ) := by rw [hap]
        have hmeas_sh : MeasurableSet (cap ∩ sh k) := by
          have h1 : MeasurableSet cap := hnrm_meas measurableSet_closedBall
          have h2 : MeasurableSet {v : E 3 | R * (2 : ℝ)⁻¹ ^ (k + 1) < ‖v‖} :=
            (isOpen_lt continuous_const continuous_norm).measurableSet
          have h3 : MeasurableSet {v : E 3 | ‖v‖ ≤ R * (2 : ℝ)⁻¹ ^ k} :=
            (isClosed_le continuous_norm continuous_const).measurableSet
          exact h1.inter (h2.inter h3)
        calc ∫⁻ v in cap ∩ sh k, w v ∂ν
            ≤ ∫⁻ _v in cap ∩ sh k, ENNReal.ofReal ((rk / 2) ^ (-(0.994 : ℝ))) ∂ν :=
              setLIntegral_mono' hmeas_sh fun v hv => by
                have hlo' : rk / 2 < ‖v‖ := by
                  dsimp only [rk]
                  have hpow : R * (2 : ℝ)⁻¹ ^ (k + 1) = R * (2 : ℝ)⁻¹ ^ k / 2 := by rw [pow_succ]; ring
                  linarith [hv.2.1]
                calc invPow 0.994 ‖v‖ ≤ invPow 0.994 (rk / 2) := invPow_antitone (by norm_num) hlo'.le
                  _ = ENNReal.ofReal ((rk / 2) ^ (-(0.994 : ℝ))) := invPow_of_pos (by positivity)
          _ = ENNReal.ofReal ((rk / 2) ^ (-(0.994 : ℝ))) * ν (cap ∩ sh k) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal ((rk / 2) ^ (-(0.994 : ℝ))) *
                ENNReal.ofReal (3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) * a ^ (1.4975 : ℝ) * rk ^ (2.4975 : ℝ)) := by gcongr
          _ = ENNReal.ofReal ((2 : ℝ) ^ (0.994 : ℝ) * 3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) *
                R ^ ((2.4975 : ℝ) - 0.994) * a ^ (1.4975 : ℝ) * q ^ k) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
              congr 1
              have h1 : (rk / 2) ^ (-(0.994 : ℝ)) = (2 : ℝ) ^ (0.994 : ℝ) * rk ^ (-(0.994 : ℝ)) := by
                rw [Real.div_rpow hrk_pos.le (by norm_num), div_eq_mul_inv,
                  ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
              have h2 : rk ^ (-(0.994 : ℝ)) * rk ^ (2.4975 : ℝ) = rk ^ ((2.4975 : ℝ) - 0.994) := by
                rw [← Real.rpow_add hrk_pos]; congr 1; ring
              have h3 : rk ^ ((2.4975 : ℝ) - 0.994) = R ^ ((2.4975 : ℝ) - 0.994) * q ^ k := by
                dsimp only [rk, q]
                rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
                congr 2; ring
              rw [h1]
              calc (2 : ℝ) ^ (0.994 : ℝ) * rk ^ (-(0.994 : ℝ)) *
                    (3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) * a ^ (1.4975 : ℝ) * rk ^ (2.4975 : ℝ))
                  = (2 : ℝ) ^ (0.994 : ℝ) * 3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) * a ^ (1.4975 : ℝ) *
                      (rk ^ (-(0.994 : ℝ)) * rk ^ (2.4975 : ℝ)) := by ring
                _ = (2 : ℝ) ^ (0.994 : ℝ) * 3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) *
                      R ^ ((2.4975 : ℝ) - 0.994) * a ^ (1.4975 : ℝ) * q ^ k := by rw [h2, h3]; ring
    calc ∫⁻ v in cap, w v ∂ν
        ≤ ∫⁻ v in ({0} ∪ (Metric.closedBall (0 : E 3) R)ᶜ ∪ ⋃ k, (cap ∩ sh k)), w v ∂ν :=
          lintegral_mono_set hcov
      _ ≤ ((∫⁻ v in {0}, w v ∂ν) + ∫⁻ v in (Metric.closedBall (0 : E 3) R)ᶜ, w v ∂ν) +
            ∑' k, ∫⁻ v in cap ∩ sh k, w v ∂ν :=
          (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) (lintegral_iUnion_le _ _))
      _ = ∑' k, ∫⁻ v in cap ∩ sh k, w v ∂ν := by
          rw [setLIntegral_measure_zero _ _ hzero, setLIntegral_measure_zero _ _ hsupp, zero_add, zero_add]
      _ ≤ ∑' k, ENNReal.ofReal ((2 : ℝ) ^ (0.994 : ℝ) * 3 * K' * (2 : ℝ) ^ (2.4975 : ℝ) *
            R ^ ((2.4975 : ℝ) - 0.994) * a ^ (1.4975 : ℝ) * q ^ k) := tsum_le_tsum hsh_bd
      _ = ENNReal.ofReal (K_lam * a ^ (1.4975 : ℝ)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _),
            tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
          congr 1; dsimp only [K_lam]; ring
  -- Rewrite triple integral over `ν` as triple integral over `lam`
  have hae_ne0 : ∀ᵐ v ∂ν, v ≠ 0 := by
    rw [ae_iff]; simpa using hzero
  have hfactor : ∀ v₂ v₃ v₄ : E 3, v₂ ≠ 0 → v₃ ≠ 0 → v₄ ≠ 0 →
      invPow 0.994 (det3 v₂ v₃ v₄) =
      w v₂ * (w v₃ * (w v₄ * invPow 0.994 (det3 (nrm v₂) (nrm v₃) (nrm v₄)))) := by
    intro v₂ v₃ v₄ h2 h3 h4
    have hv2 : ‖v₂‖ • nrm v₂ = v₂ := by dsimp only [nrm]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h2), one_smul]
    have hv3 : ‖v₃‖ • nrm v₃ = v₃ := by dsimp only [nrm]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h3), one_smul]
    have hv4 : ‖v₄‖ • nrm v₄ = v₄ := by dsimp only [nrm]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h4), one_smul]
    conv_lhs => rw [← hv2, ← hv3, ← hv4, det3_smul]
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
      invPow_mul (by positivity) (det3_nonneg _ _ _),
      invPow_mul (by positivity) (norm_nonneg _),
      invPow_mul (norm_nonneg _) (norm_nonneg _), mul_assoc, mul_assoc]
  have hrew : ∫⁻ v₂, ∫⁻ v₃, ∫⁻ v₄, invPow 0.994 (det3 v₂ v₃ v₄) ∂ν ∂ν ∂ν =
      ∫⁻ u₂, ∫⁻ u₃, ∫⁻ u₄, invPow 0.994 (det3 u₂ u₃ u₄) ∂lam ∂lam ∂lam := by
    have h1 : ∫⁻ v₂, ∫⁻ v₃, ∫⁻ v₄, invPow 0.994 (det3 v₂ v₃ v₄) ∂ν ∂ν ∂ν =
        ∫⁻ v₂, ∫⁻ v₃, ∫⁻ v₄, w v₂ * (w v₃ * (w v₄ * invPow 0.994 (det3 (nrm v₂) (nrm v₃) (nrm v₄)))) ∂ν ∂ν ∂ν := by
      refine lintegral_congr_ae (hae_ne0.mono fun v₂ h2 => ?_)
      refine lintegral_congr_ae (hae_ne0.mono fun v₃ h3 => ?_)
      exact lintegral_congr_ae (hae_ne0.mono fun v₄ h4 => hfactor v₂ v₃ v₄ h2 h3 h4)
    rw [h1]
    have hstep_w : ∀ v₂ v₃ : E 3,
        (∫⁻ v₄, w v₂ * (w v₃ * (w v₄ * invPow 0.994 (det3 (nrm v₂) (nrm v₃) (nrm v₄)))) ∂ν) =
        w v₂ * (w v₃ * ∫⁻ u₄, invPow 0.994 (det3 (nrm v₂) (nrm v₃) u₄) ∂lam) := by
      intro v₂ v₃
      have hm4 : Measurable (fun u₄ : E 3 => invPow 0.994 (det3 (nrm v₂) (nrm v₃) u₄)) :=
        measurable_det3_comp measurable_const measurable_const measurable_id
      have hm4' : Measurable (fun v₄ : E 3 => invPow 0.994 (det3 (nrm v₂) (nrm v₃) (nrm v₄))) :=
        measurable_det3_comp measurable_const measurable_const hnrm_meas
      have hmul4 : Measurable (fun v₄ : E 3 => w v₄ * invPow 0.994 (det3 (nrm v₂) (nrm v₃) (nrm v₄))) :=
        hw_meas.mul hm4'
      have hmul4' : Measurable (fun v₄ : E 3 => w v₃ * (w v₄ * invPow 0.994 (det3 (nrm v₂) (nrm v₃) (nrm v₄)))) :=
        measurable_const.mul hmul4
      rw [lintegral_const_mul (w v₂) hmul4',
        lintegral_const_mul (w v₃) hmul4,
        lintegral_map hm4 hnrm_meas,
        lintegral_withDensity_eq_lintegral_mul ν hw_meas hm4']
      rfl
    simp_rw [hstep_w]
    have hm3 : ∀ u₂ : E 3, Measurable (fun u₃ : E 3 => ∫⁻ u₄, invPow 0.994 (det3 u₂ u₃ u₄) ∂lam) := fun u₂ =>
      Measurable.lintegral_prod_right' (f := fun p : E 3 × E 3 => invPow 0.994 (det3 u₂ p.1 p.2))
        (measurable_det3_comp measurable_const measurable_fst measurable_snd)
    have hstep_w2 : ∀ v₂ : E 3,
        (∫⁻ v₃, w v₂ * (w v₃ * ∫⁻ u₄, invPow 0.994 (det3 (nrm v₂) (nrm v₃) u₄) ∂lam) ∂ν) =
        w v₂ * ∫⁻ u₃, ∫⁻ u₄, invPow 0.994 (det3 (nrm v₂) u₃ u₄) ∂lam ∂lam := by
      intro v₂
      have hm3' : Measurable (fun v₃ : E 3 => ∫⁻ u₄, invPow 0.994 (det3 (nrm v₂) (nrm v₃) u₄) ∂lam) :=
        (hm3 (nrm v₂)).comp hnrm_meas
      have hmul3 : Measurable (fun v₃ : E 3 => w v₃ * ∫⁻ u₄, invPow 0.994 (det3 (nrm v₂) (nrm v₃) u₄) ∂lam) :=
        hw_meas.mul hm3'
      rw [lintegral_const_mul (w v₂) hmul3,
        lintegral_map (hm3 (nrm v₂)) hnrm_meas,
        lintegral_withDensity_eq_lintegral_mul ν hw_meas hm3']
      rfl
    simp_rw [hstep_w2]
    have hm23 : Measurable (fun p : E 3 × E 3 => ∫⁻ u₄, invPow 0.994 (det3 p.1 p.2 u₄) ∂lam) :=
      Measurable.lintegral_prod_right' (f := fun q : (E 3 × E 3) × E 3 => invPow 0.994 (det3 q.1.1 q.1.2 q.2))
        (measurable_det3_comp (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd)
    have hm2 : Measurable (fun u₂ : E 3 => ∫⁻ u₃, ∫⁻ u₄, invPow 0.994 (det3 u₂ u₃ u₄) ∂lam ∂lam) :=
      Measurable.lintegral_prod_right' hm23
    have hm2' : Measurable (fun v₂ : E 3 => ∫⁻ u₃, ∫⁻ u₄, invPow 0.994 (det3 (nrm v₂) u₃ u₄) ∂lam ∂lam) :=
      hm2.comp hnrm_meas
    rw [lintegral_map hm2 hnrm_meas,
      lintegral_withDensity_eq_lintegral_mul ν hw_meas hm2']
    rfl
  rw [hrew]
  exact (hCsph lam hlam_sph hlam_bb).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlam_univ hCsph_pos.le))

/-- 4D absolute determinant `|det(q.1.1 - x, q.1.2 - x, q.2.1 - x, q.2.2 - x)|` in `E 4`. -/
private def vol4E4 (x : E 4) (q : (E 4 × E 4) × (E 4 × E 4)) : ℝ :=
  |Matrix.det (Matrix.of fun i j : Fin 4 =>
    (![q.1.1 - x, q.1.2 - x, q.2.1 - x, q.2.2 - x] i) j)|

private lemma vol4E4_nonneg (x : E 4) (q : (E 4 × E 4) × (E 4 × E 4)) : 0 ≤ vol4E4 x q :=
  abs_nonneg _

private lemma continuous_vol4E4 :
    Continuous (fun p : E 4 × ((E 4 × E 4) × (E 4 × E 4)) => vol4E4 p.1 p.2) := by
  unfold vol4E4
  have hdet : Continuous (fun p : E 4 × ((E 4 × E 4) × (E 4 × E 4)) =>
      Matrix.det (Matrix.of fun i j : Fin 4 =>
        (![p.2.1.1 - p.1, p.2.1.2 - p.1, p.2.2.1 - p.1, p.2.2.2 - p.1] i) j)) := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_fst.comp (continuous_fst.comp continuous_snd)).sub continuous_fst)
    · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_snd.comp (continuous_fst.comp continuous_snd)).sub continuous_fst)
    · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_fst)
    · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_fst)
  exact hdet.abs

private lemma toEuclideanLin_coord {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (z : E n) (i : Fin m) :
    (Matrix.toEuclideanLin A z) i = ∑ j : Fin n, A i j * z j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Householder orthogonal matrix `M_Q` in `ℝ^{4×4}` mapping a nonzero vector `v₀` to `‖v₀‖ • e₀`,
with `M_Q * M_Q = 1`, `M_Q.transpose = M_Q`, `|det M_Q| = 1`, and preserving norms. -/
private lemma exists_householder_E4 {v₀ : E 4} (hv₀ : v₀ ≠ 0) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ,
      |Q.det| = 1 ∧
      (∀ z : E 4, ‖Matrix.toEuclideanLin Q z‖ = ‖z‖) ∧
      (∀ z : E 4, Matrix.toEuclideanLin Q (Matrix.toEuclideanLin Q z) = z) ∧
      (Matrix.toEuclideanLin Q v₀) 0 = ‖v₀‖ ∧
      ∀ i : Fin 3, (Matrix.toEuclideanLin Q v₀) i.succ = 0 := by
  set e₀ : E 4 := EuclideanSpace.single 0 (1 : ℝ)
  set u : E 4 := (‖v₀‖⁻¹) • v₀
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₀_pos), inv_mul_cancel₀ hv₀_pos.ne']
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  by_cases hue : u = e₀
  · refine ⟨1, by simp, fun z => by simp [Matrix.toEuclideanLin], fun z => by simp [Matrix.toEuclideanLin], ?_, ?_⟩
    · have hv : v₀ = ‖v₀‖ • e₀ := by
        rw [← hue, smul_smul, mul_inv_cancel₀ hv₀_pos.ne', one_smul]
      conv_lhs => rw [hv]
      simp [e₀, Matrix.toEuclideanLin]
    · intro i
      have hv : v₀ = ‖v₀‖ • e₀ := by
        rw [← hue, smul_smul, mul_inv_cancel₀ hv₀_pos.ne', one_smul]
      rw [hv]; simp [e₀, Matrix.toEuclideanLin, Fin.succ_ne_zero]
  · set w : E 4 := u - e₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hue
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let Q : Matrix (Fin 4) (Fin 4) ℝ :=
      1 - Matrix.of fun i j : Fin 4 => (2 / ‖w‖ ^ 2) * w i * w j
    have hQ_apply : ∀ z : E 4, Matrix.toEuclideanLin Q z = z - (2 * inner ℝ w z / ‖w‖ ^ 2) • w := by
      intro z
      ext i
      rw [toEuclideanLin_coord]
      simp only [Q, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hinn : inner ℝ w z = ∑ j : Fin 4, w j * z j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      rw [hinn, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hQ_inv : ∀ z : E 4, Matrix.toEuclideanLin Q (Matrix.toEuclideanLin Q z) = z := by
      intro z
      rw [hQ_apply, hQ_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have h1 : 2 * (inner ℝ w z - 2 * inner ℝ w z / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * inner ℝ w z / ‖w‖ ^ 2) := by
        field_simp [hw_pos.ne']; ring
      rw [h1, neg_smul]; abel
    have hQ_sq : Q * Q = 1 := by
      ext i j
      let ej : E 4 := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have h := congrArg (fun v : E 4 => v i) (hQ_inv ej)
      rw [toEuclideanLin_coord] at h
      simp_rw [toEuclideanLin_coord, Finset.mul_sum] at h
      rw [Finset.sum_comm] at h
      have hlhs : ∑ x : Fin 4, ∑ y : Fin 4, Q i y * (Q y x * ej x) = (Q * Q) i j := by
        rw [Matrix.mul_apply]
        have h1 : ∀ x : Fin 4,
            (∑ y : Fin 4, Q i y * (Q y x * ej x)) =
            if x = j then ∑ y : Fin 4, Q i y * Q y j else 0 := by
          intro x
          by_cases hxj : x = j
          · subst hxj; simp [ej]
          · simp [ej, hxj]
        simp_rw [h1]
        simp
      have hrhs : ej i = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
        simp [ej, Pi.single_apply, Matrix.one_apply]
      rw [← hlhs, ← hrhs]; exact h
    have hQ_det : |Q.det| = 1 := by
      have hsq : Q.det ^ 2 = 1 := by rw [sq, ← Matrix.det_mul, hQ_sq, Matrix.det_one]
      rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]
    have hQ_norm : ∀ z : E 4, ‖Matrix.toEuclideanLin Q z‖ = ‖z‖ := by
      intro z
      rw [hQ_apply]
      have hsq : ‖z - (2 * inner ℝ w z / ‖w‖ ^ 2) • w‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm z w]
        field_simp [hw_pos.ne']; ring
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z), hsq]
    have hQ_u : Matrix.toEuclideanLin Q u = e₀ := by
      rw [hQ_apply]
      have hw_sq : ‖w‖ ^ 2 = 2 * inner ℝ w u := by
        dsimp only [w]
        rw [norm_sub_sq_real, hu_norm, he₀_norm, inner_sub_left, real_inner_self_eq_norm_sq,
          hu_norm, real_inner_comm e₀ u]
        ring
      have hcoef : 2 * inner ℝ w u / ‖w‖ ^ 2 = 1 := by
        rw [hw_sq, div_self (by rw [← hw_sq]; exact hw_pos.ne')]
      rw [hcoef, one_smul]; dsimp only [w]; abel
    have hQ_v₀ : Matrix.toEuclideanLin Q v₀ = ‖v₀‖ • e₀ := by
      have hv : v₀ = ‖v₀‖ • u := by rw [smul_smul, mul_inv_cancel₀ hv₀_pos.ne', one_smul]
      conv_lhs => rw [hv]
      rw [map_smul, hQ_u]
    refine ⟨Q, hQ_det, hQ_norm, hQ_inv, ?_, ?_⟩
    · rw [hQ_v₀]; simp [e₀]
    · intro i; rw [hQ_v₀]; simp [e₀, Fin.succ_ne_zero]

/-- **Stage 2 Main Theorem**: 4D 4-volume inverse `0.994`-moment for `s' = 3.4975`. -/
private lemma e4_vol4_inv_moment {R K : ℝ} (hR : 1 ≤ R) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (E 4)) [IsFiniteMeasure ν],
      ν (Metric.closedBall (0 : E 4) R)ᶜ = 0 →
      HasBallBoundE ν 3.4975 K →
      ∫⁻ x, ∫⁻ q, invPow 0.994 (vol4E4 x q) ∂((ν.prod ν).prod (ν.prod ν)) ∂ν ≤
        ENNReal.ofReal (C * (ν univ).toReal) := by
  obtain ⟨C1, hC1_pos, hC1⟩ :=
    lintegral_invPow_norm_le (n := 4) (R := R) (d := 3.4975) (K := K) (η := 0.994)
      hR hK (by norm_num) (by norm_num)
  set K' : ℝ := (ballCoverCount 4 R : ℝ) * K
  have hK'_pos : 0 < K' := by
    have : 0 < (ballCoverCount 4 R : ℝ) := by exact_mod_cast ballCoverCount_pos 4 R
    positivity
  set K3 : ℝ := 6 * R * K' * (2 : ℝ) ^ (3.4975 : ℝ)
  have hK3_pos : 0 < K3 := by positivity
  obtain ⟨C3, hC3_pos, hC3⟩ := e3_det3_inv_moment (R := 2 * R) (K := K3) (by linarith) hK3_pos
  refine ⟨C1 * C3, by positivity, fun ν _ hsupp hbb => ?_⟩
  let drop0 : E 4 → E 3 := fun z => WithLp.toLp 2 fun i : Fin 3 => z i.succ
  have hdrop0_cont : Continuous drop0 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ i.succ)
  -- For fixed `x ∈ closedBall 0 R` and `y₁ ≠ x`, bound the inner triple integral over `(y₂, y₃, y₄)`
  have hinner_3 : ∀ x ∈ Metric.closedBall (0 : E 4) R, ∀ y₁ : E 4, y₁ ≠ x →
      ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, invPow 0.994 (vol4E4 x ((y₁, y₂), (y₃, y₄))) ∂ν ∂ν ∂ν ≤
      invPow 0.994 ‖y₁ - x‖ * ENNReal.ofReal C3 := by
    intro x hx y₁ hy₁
    have hv₀_ne : y₁ - x ≠ 0 := sub_ne_zero.mpr hy₁
    obtain ⟨Q, hQ_det, hQ_norm, hQ_inv, hQ_v0, hQ_vsucc⟩ := exists_householder_E4 hv₀_ne
    let P : E 4 → E 3 := fun y => drop0 (Matrix.toEuclideanLin Q (y - x))
    have hP_cont : Continuous P :=
      hdrop0_cont.comp ((Matrix.toEuclideanLin Q).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))
    set ν₃ : Measure (E 3) := ν.map P
    have : IsFiniteMeasure ν₃ := Measure.isFiniteMeasure_map ν P
    -- Support of `ν₃` is inside `closedBall 0 (2 * R)`
    have hsupp3 : ν₃ (Metric.closedBall (0 : E 3) (2 * R))ᶜ = 0 := by
      rw [Measure.map_apply hP_cont.measurable measurableSet_closedBall.compl]
      refine measure_mono_null ?_ hsupp
      intro y hy hyR
      apply hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx hyR ⊢
      have hdrop_le : ∀ z : E 4, ‖drop0 z‖ ≤ ‖z‖ := fun z => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        conv_rhs => rw [Fin.sum_univ_succ]
        have htail : ∑ i : Fin 3, ‖(drop0 z) i‖ ^ 2 = ∑ i : Fin 3, ‖z i.succ‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => rfl
        rw [htail]
        linarith [sq_nonneg ‖z 0‖]
      calc ‖P y‖ ≤ ‖Matrix.toEuclideanLin Q (y - x)‖ := hdrop_le _
        _ = ‖y - x‖ := hQ_norm _
        _ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    -- Cylinder cover: `HasBallBoundE ν₃ 2.4975 K3`
    have hbb3 : HasBallBoundE ν₃ 2.4975 K3 := by
      intro z r hr hr1
      rw [Measure.map_apply hP_cont.measurable measurableSet_closedBall]
      set M : ℕ := Nat.ceil (4 * R / r) + 1
      let ctr : Fin M → E 4 := fun m =>
        x + Matrix.toEuclideanLin Q (WithLp.toLp 2 (Fin.cons (-2 * R + (m : ℝ) * r) (fun i : Fin 3 => z i)))
      have hcov : (P ⁻¹' Metric.closedBall z r) ∩ Metric.closedBall (0 : E 4) R ⊆
          ⋃ m : Fin M, Metric.closedBall (ctr m) (2 * r) := by
        intro y ⟨hyP, hyR⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hx hyR
        set qy : E 4 := Matrix.toEuclideanLin Q (y - x)
        have hqy_norm : ‖qy‖ ≤ 2 * R := by
          rw [hQ_norm]; exact (norm_sub_le y x).trans (by linarith)
        have hqy0 : |qy 0| ≤ 2 * R :=
          (Real.norm_eq_abs (qy 0) ▸ PiLp.norm_apply_le qy (0 : Fin 4)).trans hqy_norm
        have hnn : 0 ≤ (qy 0 + 2 * R) / r := div_nonneg (by linarith [(abs_le.mp hqy0).1]) hr.le
        set mn : ℕ := ⌊(qy 0 + 2 * R) / r⌋₊
        have hmn_lt : mn < M := by
          have h1 : (mn : ℝ) ≤ (qy 0 + 2 * R) / r := Nat.floor_le hnn
          have h2 : (qy 0 + 2 * R) / r ≤ 4 * R / r :=
            div_le_div_of_nonneg_right (by linarith [(abs_le.mp hqy0).2]) hr.le
          have h3 : mn ≤ Nat.ceil (4 * R / r) := by exact_mod_cast h1.trans (h2.trans (Nat.le_ceil _))
          omega
        refine mem_iUnion.mpr ⟨⟨mn, hmn_lt⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        set w_ctr : E 4 := WithLp.toLp 2 (Fin.cons (-2 * R + (mn : ℝ) * r) (fun i : Fin 3 => z i))
        have hdiff_norm : ‖y - ctr ⟨mn, hmn_lt⟩‖ = ‖qy - w_ctr‖ := by
          have h1 : Matrix.toEuclideanLin Q (y - ctr ⟨mn, hmn_lt⟩) = qy - w_ctr := by
            dsimp only [ctr, qy, w_ctr]
            rw [show y - (x + Matrix.toEuclideanLin Q w_ctr) = (y - x) - Matrix.toEuclideanLin Q w_ctr by abel,
              map_sub, hQ_inv]
          rw [← hQ_norm (y - ctr ⟨mn, hmn_lt⟩), h1]
        rw [hdiff_norm, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [Fin.sum_univ_succ]
        have h0_diff : |qy 0 - (-2 * R + (mn : ℝ) * r)| ≤ r := by
          have hlo : (mn : ℝ) * r ≤ qy 0 + 2 * R := (le_div_iff₀ hr).mp (Nat.floor_le hnn)
          have hhi : qy 0 + 2 * R < ((mn : ℝ) + 1) * r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
          rw [abs_le]; constructor <;> linarith
        have h0_sq : ‖(qy - w_ctr) 0‖ ^ 2 ≤ r ^ 2 := by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have : w_ctr 0 = -2 * R + (mn : ℝ) * r := rfl
          rw [this, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0_diff 2
        have htail_sq : ∑ i : Fin 3, ‖(qy - w_ctr) i.succ‖ ^ 2 ≤ r ^ 2 := by
          have hP_dist : ‖drop0 qy - z‖ ≤ r := by simpa [P, qy, Metric.mem_closedBall, dist_eq_norm] using hyP
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hP_dist 2
          rw [EuclideanSpace.norm_sq_eq] at hsq
          refine le_trans ?_ hsq
          refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
          have : w_ctr i.succ = z i := rfl
          simp [drop0, this]
        nlinarith [sq_nonneg r]
      have hM_le : (M : ℝ) ≤ 6 * R / r := by
        have hceil : (Nat.ceil (4 * R / r) : ℝ) < 4 * R / r + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1r : (1 : ℝ) ≤ R / r := (one_le_div hr).mpr (hr1.trans hR)
        have hM_cast : (M : ℝ) = (Nat.ceil (4 * R / r) : ℝ) + 1 := by simp [M]
        have h2r : (2 : ℝ) ≤ 2 * R / r := by
          have := mul_le_mul_of_nonneg_left h1r (by norm_num : (0 : ℝ) ≤ 2)
          linarith [show 2 * (R / r) = 2 * R / r by ring]
        have h6r : 4 * R / r + 2 * R / r = 6 * R / r := by ring
        linarith
      have hsub_c : P ⁻¹' Metric.closedBall z r ⊆
          (P ⁻¹' Metric.closedBall z r ∩ Metric.closedBall (0 : E 4) R) ∪ (Metric.closedBall (0 : E 4) R)ᶜ :=
        fun y hy => by by_cases h : y ∈ Metric.closedBall (0 : E 4) R <;> simp [hy, h]
      calc ν (P ⁻¹' Metric.closedBall z r)
          ≤ ν ((P ⁻¹' Metric.closedBall z r ∩ Metric.closedBall (0 : E 4) R) ∪
              (Metric.closedBall (0 : E 4) R)ᶜ) := measure_mono hsub_c
        _ ≤ ν (P ⁻¹' Metric.closedBall z r ∩ Metric.closedBall (0 : E 4) R) +
              ν (Metric.closedBall (0 : E 4) R)ᶜ := measure_union_le _ _
        _ = ν (P ⁻¹' Metric.closedBall z r ∩ Metric.closedBall (0 : E 4) R) := by rw [hsupp, add_zero]
        _ ≤ ν (⋃ m : Fin M, Metric.closedBall (ctr m) (2 * r)) := measure_mono hcov
        _ ≤ ∑ m : Fin M, ν (Metric.closedBall (ctr m) (2 * r)) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _m : Fin M, ENNReal.ofReal (K' * (2 * r) ^ (3.4975 : ℝ)) :=
            Finset.sum_le_sum fun m _ =>
              hasBallBoundE_all_r hR (by norm_num) hK.le hsupp hbb (ctr m) (by positivity)
        _ = ENNReal.ofReal ((M : ℝ) * (K' * (2 * r) ^ (3.4975 : ℝ))) := by
            simp [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (K3 * r ^ (2.4975 : ℝ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.mul_rpow (by norm_num) hr.le]
            have hrp : r⁻¹ * r ^ (3.4975 : ℝ) = r ^ (2.4975 : ℝ) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hr]; congr 1; norm_num
            calc (M : ℝ) * (K' * ((2 : ℝ) ^ (3.4975 : ℝ) * r ^ (3.4975 : ℝ)))
                ≤ (6 * R / r) * (K' * ((2 : ℝ) ^ (3.4975 : ℝ) * r ^ (3.4975 : ℝ))) :=
                  mul_le_mul_of_nonneg_right hM_le (by positivity)
              _ = 6 * R * K' * (2 : ℝ) ^ (3.4975 : ℝ) * (r⁻¹ * r ^ (3.4975 : ℝ)) := by ring
              _ = K3 * r ^ (2.4975 : ℝ) := by rw [hrp]
    -- Determinant factorization: `vol4E4 x ((y₁, y₂), (y₃, y₄)) = ‖y₁ - x‖ * det3 (P y₂) (P y₃) (P y₄)`
    have hdet_fac : ∀ y₂ y₃ y₄ : E 4,
        vol4E4 x ((y₁, y₂), (y₃, y₄)) = ‖y₁ - x‖ * det3 (P y₂) (P y₃) (P y₄) := by
      intro y₂ y₃ y₄
      let A : Matrix (Fin 4) (Fin 4) ℝ :=
        Matrix.of fun i j : Fin 4 => (![y₁ - x, y₂ - x, y₃ - x, y₄ - x] i) j
      let B : Matrix (Fin 4) (Fin 4) ℝ :=
        Matrix.of fun i j : Fin 4 => (Matrix.toEuclideanLin Q (![y₁ - x, y₂ - x, y₃ - x, y₄ - x] i)) j
      have hB_eq : B = A * Q.transpose := by
        ext i j
        simp only [B, A, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
        rw [toEuclideanLin_coord]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hdet_eq : |B.det| = |A.det| := by
        rw [hB_eq, Matrix.det_mul, Matrix.det_transpose, abs_mul, hQ_det, mul_one]
      have hB_row0 : B.det = ‖y₁ - x‖ *
          (B.submatrix Fin.succ Fin.succ).det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have hzero_rest : ∑ i : Fin 3, (-1 : ℝ) ^ (i.succ : ℕ) * B 0 i.succ *
            (B.submatrix Fin.succ i.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have h0 : B 0 i.succ = 0 := by
            dsimp only [B]; simp only [Matrix.of_apply, Matrix.cons_val_zero]; exact hQ_vsucc i
          rw [h0, mul_zero, zero_mul]
        rw [hzero_rest, add_zero]
        have h00 : B 0 0 = ‖y₁ - x‖ := by
          dsimp only [B]; simp only [Matrix.of_apply, Matrix.cons_val_zero]; exact hQ_v0
        simp [h00]
      have hsub_eq : B.submatrix Fin.succ Fin.succ =
          Matrix.of fun i j : Fin 3 => (![P y₂, P y₃, P y₄] i) j := by
        ext i j
        fin_cases i <;>
        · simp only [B, P, drop0, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_succ]
          rfl
      unfold vol4E4 det3
      change |A.det| = ‖y₁ - x‖ * _
      rw [← hdet_eq, hB_row0, hsub_eq, abs_mul, abs_of_nonneg (norm_nonneg _)]
    -- Push forward triple integral to `ν₃` and apply `e3_det3_inv_moment`
    have hmap3 : ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, invPow 0.994 (det3 (P y₂) (P y₃) (P y₄)) ∂ν ∂ν ∂ν =
        ∫⁻ v₂, ∫⁻ v₃, ∫⁻ v₄, invPow 0.994 (det3 v₂ v₃ v₄) ∂ν₃ ∂ν₃ ∂ν₃ := by
      have hm4 : ∀ v₂ v₃ : E 3, Measurable (fun v₄ : E 3 => invPow 0.994 (det3 v₂ v₃ v₄)) := fun v₂ v₃ =>
        measurable_det3_comp measurable_const measurable_const measurable_id
      have h4 : ∀ v₂ v₃ : E 3, ∫⁻ v₄, invPow 0.994 (det3 v₂ v₃ v₄) ∂ν₃ =
          ∫⁻ y₄, invPow 0.994 (det3 v₂ v₃ (P y₄)) ∂ν := fun v₂ v₃ =>
        lintegral_map (hm4 v₂ v₃) hP_cont.measurable
      have hm3 : ∀ v₂ : E 3, Measurable (fun v₃ : E 3 => ∫⁻ v₄, invPow 0.994 (det3 v₂ v₃ v₄) ∂ν₃) := fun v₂ =>
        Measurable.lintegral_prod_right' (f := fun p : E 3 × E 3 => invPow 0.994 (det3 v₂ p.1 p.2))
          (measurable_det3_comp measurable_const measurable_fst measurable_snd)
      have h3 : ∀ v₂ : E 3, ∫⁻ v₃, (∫⁻ v₄, invPow 0.994 (det3 v₂ v₃ v₄) ∂ν₃) ∂ν₃ =
          ∫⁻ y₃, ∫⁻ y₄, invPow 0.994 (det3 v₂ (P y₃) (P y₄)) ∂ν ∂ν := by
        intro v₂
        rw [lintegral_map (hm3 v₂) hP_cont.measurable]
        exact lintegral_congr fun y₃ => h4 v₂ (P y₃)
      have hm23 : Measurable (fun p : E 3 × E 3 => ∫⁻ v₄, invPow 0.994 (det3 p.1 p.2 v₄) ∂ν₃) :=
        Measurable.lintegral_prod_right' (f := fun q : (E 3 × E 3) × E 3 => invPow 0.994 (det3 q.1.1 q.1.2 q.2))
          (measurable_det3_comp (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd)
      have hm2 : Measurable (fun v₂ : E 3 => ∫⁻ v₃, ∫⁻ v₄, invPow 0.994 (det3 v₂ v₃ v₄) ∂ν₃ ∂ν₃) :=
        Measurable.lintegral_prod_right' hm23
      rw [lintegral_map hm2 hP_cont.measurable]
      exact (lintegral_congr fun y₂ => h3 (P y₂)).symm
    have hfac_int : ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, invPow 0.994 (vol4E4 x ((y₁, y₂), (y₃, y₄))) ∂ν ∂ν ∂ν =
        invPow 0.994 ‖y₁ - x‖ * ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, invPow 0.994 (det3 (P y₂) (P y₃) (P y₄)) ∂ν ∂ν ∂ν := by
      have hne_top : invPow 0.994 ‖y₁ - x‖ ≠ ⊤ := by
        rw [invPow_of_pos (norm_pos_iff.mpr hv₀_ne)]; exact ENNReal.ofReal_ne_top
      simp_rw [hdet_fac, invPow_mul (norm_nonneg _) (det3_nonneg _ _ _),
        lintegral_const_mul' _ _ hne_top]
    rw [hfac_int, hmap3]
    gcongr
    exact hC3 ν₃ hsupp3 hbb3
  -- Integrate `y₁` (noting `ν {x} = 0`) and `x` over `ν`
  have hcont_v4_x : ∀ x : E 4,
      Continuous (fun q : (E 4 × E 4) × (E 4 × E 4) => vol4E4 x q) := by
    intro x
    unfold vol4E4
    refine (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)).abs
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_fst.comp continuous_fst).sub continuous_const)
    · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_snd.comp continuous_fst).sub continuous_const)
    · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_fst.comp continuous_snd).sub continuous_const)
    · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_snd.comp continuous_snd).sub continuous_const)
  have hcont_v4_xy : ∀ x y₁ y₂ : E 4,
      Continuous (fun r : E 4 × E 4 => vol4E4 x ((y₁, y₂), r)) := by
    intro x y₁ y₂
    unfold vol4E4
    have hM : Continuous (fun r : E 4 × E 4 => Matrix.of fun i j : Fin 4 =>
        (![y₁ - x, y₂ - x, r.1 - x, r.2 - x] i) j) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact (PiLp.continuous_apply 2 _ j).comp (continuous_fst.sub continuous_const)
      · exact (PiLp.continuous_apply 2 _ j).comp (continuous_snd.sub continuous_const)
    exact hM.matrix_det.abs
  have hunpack : ∀ x : E 4,
      ∫⁻ q, invPow 0.994 (vol4E4 x q) ∂((ν.prod ν).prod (ν.prod ν)) =
      ∫⁻ y₁, ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, invPow 0.994 (vol4E4 x ((y₁, y₂), (y₃, y₄))) ∂ν ∂ν ∂ν ∂ν := by
    intro x
    have hm_x : Measurable (fun q : (E 4 × E 4) × (E 4 × E 4) => invPow 0.994 (vol4E4 x q)) :=
      (measurable_invPow 0.994).comp (hcont_v4_x x).measurable
    rw [lintegral_prod _ hm_x.aemeasurable]
    have hm_left : Measurable (fun p : E 4 × E 4 =>
        ∫⁻ r : E 4 × E 4, invPow 0.994 (vol4E4 x (p, r)) ∂(ν.prod ν)) :=
      Measurable.lintegral_prod_right' hm_x
    rw [lintegral_prod _ hm_left.aemeasurable]
    refine lintegral_congr fun y₁ => lintegral_congr fun y₂ => ?_
    have hm_r : Measurable (fun r : E 4 × E 4 => invPow 0.994 (vol4E4 x ((y₁, y₂), r))) :=
      (measurable_invPow 0.994).comp (hcont_v4_xy x y₁ y₂).measurable
    exact lintegral_prod _ hm_r.aemeasurable
  have hsingleton : ∀ x : E 4, ν {x} = 0 := by
    intro x
    have hle : ∀ k : ℕ, ν {x} ≤ ENNReal.ofReal (K * ((2 : ℝ)⁻¹ ^ k) ^ (3.4975 : ℝ)) := fun k =>
      (measure_mono (by intro y hy; simp only [mem_singleton_iff] at hy; subst hy; simp [Metric.mem_closedBall])).trans
        (hbb x ((2 : ℝ)⁻¹ ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (K * ((2 : ℝ)⁻¹ ^ k) ^ (3.4975 : ℝ))) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹ ^ k) ^ (3.4975 : ℝ)) atTop (nhds 0) := by
        have : (fun k : ℕ => ((2 : ℝ)⁻¹ ^ k) ^ (3.4975 : ℝ)) = fun k : ℕ => ((2 : ℝ)⁻¹ ^ (3.4975 : ℝ)) ^ k := by
          ext k; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
        rw [this]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
      simpa using h1.const_mul K
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le
  have hx_bd : ∀ x ∈ Metric.closedBall (0 : E 4) R,
      ∫⁻ q, invPow 0.994 (vol4E4 x q) ∂((ν.prod ν).prod (ν.prod ν)) ≤
      ENNReal.ofReal (C1 * C3) := by
    intro x hx
    rw [hunpack x]
    have hae_nex : ∀ᵐ y₁ ∂ν, y₁ ≠ x := by rw [ae_iff]; simpa using hsingleton x
    calc ∫⁻ y₁, ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, invPow 0.994 (vol4E4 x ((y₁, y₂), (y₃, y₄))) ∂ν ∂ν ∂ν ∂ν
        ≤ ∫⁻ y₁, (invPow 0.994 ‖y₁ - x‖ * ENNReal.ofReal C3) ∂ν :=
          lintegral_mono_ae (hae_nex.mono fun y₁ hy₁ => hinner_3 x hx y₁ hy₁)
      _ = (∫⁻ y₁, invPow 0.994 ‖y₁ - x‖ ∂ν) * ENNReal.ofReal C3 :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C1 * ENNReal.ofReal C3 := by gcongr; exact hC1 ν hsupp hbb x
      _ = ENNReal.ofReal (C1 * C3) := (ENNReal.ofReal_mul hC1_pos.le).symm
  have hae_R : ∀ᵐ x ∂ν, x ∈ Metric.closedBall (0 : E 4) R := mem_ae_iff.mpr hsupp
  calc ∫⁻ x, ∫⁻ q, invPow 0.994 (vol4E4 x q) ∂((ν.prod ν).prod (ν.prod ν)) ∂ν
      ≤ ∫⁻ _x, ENNReal.ofReal (C1 * C3) ∂ν := lintegral_mono_ae (hae_R.mono hx_bd)
    _ = ENNReal.ofReal (C1 * C3 * (ν univ).toReal) := by
        rw [lintegral_const]
        conv_lhs => rw [← ENNReal.ofReal_toReal (measure_lt_top ν univ).ne]
        rw [← ENNReal.ofReal_mul (by positivity)]

/-! ### Section 4: Random 4D Projection `Z 4 2 → E 4` and `kakang_inverse_moment` -/

/-- Linear projection `Π_A(u, v) = u + A v` from `Z 4 2 = E 4 × E 2` to `E 4`,
parameterized by `A : Mat 2 4 = Matrix (Fin 4) (Fin 2) ℝ`. -/
private def proj4 (A : Mat 2 4) (z : Z 4 2) : E 4 :=
  z.1 + Matrix.toEuclideanLin A z.2

private lemma proj4_coord (A : Mat 2 4) (z : Z 4 2) (i : Fin 4) :
    (proj4 A z) i = z.1 i + A i 0 * z.2 0 + A i 1 * z.2 1 := by
  unfold proj4
  rw [PiLp.add_apply, toEuclideanLin_coord, Fin.sum_univ_two]
  ring

private lemma proj4_sub (A : Mat 2 4) (y x : Z 4 2) :
    proj4 A (y - x) = proj4 A y - proj4 A x := by
  unfold proj4
  rw [Prod.fst_sub, Prod.snd_sub, map_sub]
  abel

private lemma continuous_proj4_joint :
    Continuous (fun p : Mat 2 4 × Z 4 2 => proj4 p.1 p.2) := by
  have hrew : (fun p : Mat 2 4 × Z 4 2 => proj4 p.1 p.2) =
      fun p : Mat 2 4 × Z 4 2 => WithLp.toLp 2 fun i : Fin 4 =>
        p.2.1 i + p.1 i 0 * p.2.2 0 + p.1 i 1 * p.2.2 1 := by
    ext p i; exact proj4_coord p.1 p.2 i
  rw [hrew]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hcA : ∀ j : Fin 2, Continuous (fun p : Mat 2 4 × Z 4 2 => p.1 i j) := fun j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hc1 : Continuous (fun p : Mat 2 4 × Z 4 2 => p.2.1 i) :=
    (PiLp.continuous_apply 2 _ i).comp (continuous_fst.comp continuous_snd)
  have hc2 : ∀ j : Fin 2, Continuous (fun p : Mat 2 4 × Z 4 2 => p.2.2 j) := fun j =>
    (PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp continuous_snd)
  exact (hc1.add ((hcA 0).mul (hc2 0))).add ((hcA 1).mul (hc2 1))

private lemma continuous_proj4 (A : Mat 2 4) : Continuous (proj4 A) := by
  unfold proj4
  exact continuous_fst.add ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_snd)

private lemma continuous_proj4_A (z : Z 4 2) : Continuous (fun A : Mat 2 4 => proj4 A z) := by
  have hrew : (fun A : Mat 2 4 => proj4 A z) =
      fun A : Mat 2 4 => WithLp.toLp 2 fun i : Fin 4 =>
        z.1 i + A i 0 * z.2 0 + A i 1 * z.2 1 := by
    ext A i; exact proj4_coord A z i
  rw [hrew]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hcA : ∀ j : Fin 2, Continuous (fun A : Mat 2 4 => A i j) := fun j =>
    (continuous_apply j).comp (continuous_apply i)
  exact (continuous_const.add ((hcA 0).mul continuous_const)).add ((hcA 1).mul continuous_const)

private lemma norm_toEuclideanLin_box_le {A : Mat 2 4} (hA : A ∈ box 2 4 1) (v : E 2) :
    ‖Matrix.toEuclideanLin A v‖ ≤ 3 * ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hv_sq : (v 0) ^ 2 + (v 1) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
  have hcoord : ∀ i : Fin 4, ‖(Matrix.toEuclideanLin A v) i‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    intro i
    rw [toEuclideanLin_coord, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 : |A i 0 * v 0| ≤ |v 0| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hA i 0)
    have h1 : |A i 1 * v 1| ≤ |v 1| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hA i 1)
    have habs : |A i 0 * v 0 + A i 1 * v 1| ≤ |v 0| + |v 1| :=
      (abs_add_le _ _).trans (add_le_add h0 h1)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_abs (v 0), sq_abs (v 1)]
  calc ∑ i : Fin 4, ‖(Matrix.toEuclideanLin A v) i‖ ^ 2
      ≤ ∑ _i : Fin 4, (2 * ‖v‖ ^ 2) := Finset.sum_le_sum fun i _ => hcoord i
    _ = 8 * ‖v‖ ^ 2 := by simp; ring
    _ ≤ (3 * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]

private lemma norm_proj4_box_le {A : Mat 2 4} (hA : A ∈ box 2 4 1) (z : Z 4 2) :
    ‖proj4 A z‖ ≤ 4 * ‖z‖ := by
  unfold proj4
  calc ‖z.1 + Matrix.toEuclideanLin A z.2‖
      ≤ ‖z.1‖ + ‖Matrix.toEuclideanLin A z.2‖ := norm_add_le _ _
    _ ≤ ‖z.1‖ + 3 * ‖z.2‖ := add_le_add_right (norm_toEuclideanLin_box_le hA z.2) _
    _ ≤ ‖z‖ + 3 * ‖z‖ := by
        have h1 : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
        have h2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
        linarith
    _ = 4 * ‖z‖ := by ring

private lemma norm_proj4_glue_symm_le {A : Mat 2 4} (hA : A ∈ box 2 4 1) (w : E 6) :
    ‖proj4 A ((glue 4 2).symm w)‖ ≤ 4 * ‖w‖ := by
  have h1 : ‖((glue 4 2).symm w).1‖ ≤ ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hsum : ∑ i : Fin 4, ‖((glue 4 2).symm w).1 i‖ ^ 2 =
        ∑ i : Fin 4, ‖w (Fin.castAdd 2 i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => rfl
    have hsplit : ∑ i : Fin (4 + 2), ‖w i‖ ^ 2 =
        (∑ i : Fin 4, ‖w (Fin.castAdd 2 i)‖ ^ 2) + ∑ i : Fin 2, ‖w (Fin.natAdd 4 i)‖ ^ 2 :=
      Fin.sum_univ_add (fun i : Fin (4 + 2) => ‖w i‖ ^ 2)
    rw [hsum]
    change _ ≤ ∑ i : Fin (4 + 2), ‖w i‖ ^ 2
    rw [hsplit]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : ‖((glue 4 2).symm w).2‖ ≤ ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hsum : ∑ i : Fin 2, ‖((glue 4 2).symm w).2 i‖ ^ 2 =
        ∑ i : Fin 2, ‖w (Fin.natAdd 4 i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => rfl
    have hsplit : ∑ i : Fin (4 + 2), ‖w i‖ ^ 2 =
        (∑ i : Fin 4, ‖w (Fin.castAdd 2 i)‖ ^ 2) + ∑ i : Fin 2, ‖w (Fin.natAdd 4 i)‖ ^ 2 :=
      Fin.sum_univ_add (fun i : Fin (4 + 2) => ‖w i‖ ^ 2)
    rw [hsum]
    change _ ≤ ∑ i : Fin (4 + 2), ‖w i‖ ^ 2
    rw [hsplit]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold proj4
  calc ‖((glue 4 2).symm w).1 + Matrix.toEuclideanLin A ((glue 4 2).symm w).2‖
      ≤ ‖((glue 4 2).symm w).1‖ + ‖Matrix.toEuclideanLin A ((glue 4 2).symm w).2‖ := norm_add_le _ _
    _ ≤ ‖w‖ + 3 * ‖w‖ := add_le_add h1 ((norm_toEuclideanLin_box_le hA _).trans (by linarith))
    _ = 4 * ‖w‖ := by ring

/-- Gram volume contraction for `proj4 A` (`A ∈ box 2 4 1`):
`vol4E4 (proj4 A x) (proj4^4 A q) ≤ (24 * 4^4) * vol4 x q`. -/
private lemma vol4E4_proj4_le {A : Mat 2 4} (hA : A ∈ box 2 4 1)
    (x : Z 4 2) (q : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) :
    vol4E4 (proj4 A x) ((proj4 A q.1.1, proj4 A q.1.2), (proj4 A q.2.1, proj4 A q.2.2)) ≤
      (24 * 4 ^ 4 : ℝ) * vol4 x q := by
  let T : E 6 →ₗ[ℝ] E 4 :=
    (LinearMap.fst ℝ (E 4) (E 2) + (Matrix.toEuclideanLin A).comp (LinearMap.snd ℝ (E 4) (E 2))).comp
      (glue 4 2).symm.toLinearMap
  have hT_apply : ∀ w : E 6, T w = proj4 A ((glue 4 2).symm w) := fun _ => rfl
  have hT_norm : ∀ w : E 6, ‖T w‖ ≤ 4 * ‖w‖ := fun w => norm_proj4_glue_symm_le hA w
  let v : Fin 4 → E 6 := edge4 x q
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 => (T (v i)) j
  have hvol_lhs : vol4E4 (proj4 A x) ((proj4 A q.1.1, proj4 A q.1.2), (proj4 A q.2.1, proj4 A q.2.2)) =
      |M.det| := by
    unfold vol4E4
    congr 2
    ext i j
    fin_cases i <;>
    · simp [M, v, edge4, hT_apply, proj4_sub]
  rw [hvol_lhs]
  by_cases hli : LinearIndependent ℝ v
  · -- Linearly independent case: take orthonormal basis of `W = span(range v)`
    let W : Submodule ℝ (E 6) := Submodule.span ℝ (Set.range v)
    have hdim : Module.finrank ℝ W = 4 := by
      have h1 := finrank_span_eq_card hli
      simpa [W] using h1
    let b : OrthonormalBasis (Fin 4) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
    let C : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i k : Fin 4 => inner ℝ (b k : E 6) (v i)
    let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k j : Fin 4 => (T (b k : E 6)) j
    have hv_mem : ∀ i : Fin 4, v i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
    have hv_exp : ∀ i : Fin 4, v i = ∑ k : Fin 4, C i k • (b k : E 6) := by
      intro i
      have hrepr := b.sum_repr ⟨v i, hv_mem i⟩
      have hcoe := congrArg (fun u : W => (u : E 6)) hrepr
      rw [Submodule.coe_sum] at hcoe
      dsimp only at hcoe
      rw [← hcoe]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [SetLike.val_smul]
      congr 1
      dsimp only [C]
      rw [Matrix.of_apply, OrthonormalBasis.repr_apply_apply]
      rfl
    have hb_ortho : ∀ k l : Fin 4, inner ℝ (b k : E 6) (b l : E 6) = if k = l then 1 else 0 := by
      intro k l
      have h := b.orthonormal
      by_cases hkl : k = l
      · subst hkl
        have h1 : ‖(b k : E 6)‖ = 1 := h.1 k
        simp [h1]
      · simp only [hkl, ↓reduceIte]
        exact h.2 hkl
    have hGram_eq : (Matrix.of fun i j : Fin 4 => inner ℝ (v i) (v j)) = C * C.transpose := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
      conv_lhs => rw [hv_exp i, hv_exp j]
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hb_ortho]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_comm]
    have hvol_rhs : vol4 x q = |C.det| := by
      unfold vol4
      change Real.sqrt (Matrix.of fun i j : Fin 4 => inner ℝ (v i) (v j)).det = |C.det|
      rw [hGram_eq, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]
    have hM_eq : M = C * B := by
      ext i j
      simp only [M, B, Matrix.of_apply, Matrix.mul_apply]
      conv_lhs => rw [hv_exp i]
      rw [map_sum]
      have hsum_coord : (∑ k : Fin 4, T (C i k • (b k : E 6))) j =
          ∑ k : Fin 4, (T (C i k • (b k : E 6))) j := by
        simp
      rw [hsum_coord]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, PiLp.smul_apply, smul_eq_mul]
    have hB_entry : ∀ k j : Fin 4, |B k j| ≤ 4 := by
      intro k j
      dsimp only [B]; rw [Matrix.of_apply]
      have h1 : |(T (b k : E 6)) j| ≤ ‖T (b k : E 6)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T (b k : E 6)) j
      have h2 : ‖(b k : E 6)‖ = 1 := b.orthonormal.1 k
      calc |(T (b k : E 6)) j| ≤ ‖T (b k : E 6)‖ := h1
        _ ≤ 4 * ‖(b k : E 6)‖ := hT_norm _
        _ = 4 := by rw [h2, mul_one]
    have hB_det : |B.det| ≤ (24 * 4 ^ 4 : ℝ) := by
      rw [Matrix.det_apply]
      calc |∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) • ∏ k : Fin 4, B (σ k) k|
          ≤ ∑ σ : Equiv.Perm (Fin 4), |(Equiv.Perm.sign σ : ℤ) • ∏ k : Fin 4, B (σ k) k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin 4), (4 : ℝ) ^ 4 := by
            refine Finset.sum_le_sum fun σ _ => ?_
            rw [zsmul_eq_mul, abs_mul]
            have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, one_mul, Finset.abs_prod]
            calc ∏ k : Fin 4, |B (σ k) k|
                ≤ ∏ _k : Fin 4, (4 : ℝ) := by
                  gcongr with k; exact hB_entry (σ k) k
              _ = 4 ^ 4 := by simp
        _ = (24 * 4 ^ 4 : ℝ) := by
            simp [Fintype.card_perm]; norm_num
    rw [hvol_rhs, hM_eq, Matrix.det_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hB_det (abs_nonneg _)
  · -- Linearly dependent case: `M.det = 0`
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨f, hf_sum, i₀, hi₀⟩ := hli
    have hM_mul : M.transpose.mulVec f = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply, Pi.zero_apply]
      have hT0 : T (∑ i : Fin 4, f i • v i) = 0 := by rw [hf_sum, map_zero]
      have hcoord := congrArg (fun z : E 4 => z j) hT0
      rw [map_sum] at hcoord
      have hsum_coord : (∑ i : Fin 4, T (f i • v i)) j = ∑ i : Fin 4, (T (f i • v i)) j := by
        simp
      rw [hsum_coord] at hcoord
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hcoord
      rw [← hcoord]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hdet0 : M.det = 0 := by
      have h1 : M.transpose.det • f = 0 := by
        have h2 := congrArg (M.transpose.adjugate.mulVec) hM_mul
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h2
        exact h2
      have h3 := congrArg (fun g : Fin 4 → ℝ => g i₀) h1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
      have htd : M.transpose.det = 0 := (mul_eq_zero.mp h3).resolve_right hi₀
      rwa [Matrix.det_transpose] at htd
    rw [hdet0, abs_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- Uniform probability measure on `box 2 4 1 = [-1, 1]^{4×2} ⊂ Mat 2 4`. -/
private def μBox : Measure (Mat 2 4) :=
  (ENNReal.ofReal (256 : ℝ))⁻¹ • (volume : Measure (Mat 2 4)).restrict (box 2 4 1)

private lemma volume_box_2_4_1 : (volume : Measure (Mat 2 4)) (box 2 4 1) = ENNReal.ofReal 256 := by
  have hbox_eq : box 2 4 1 =
      (Set.univ : Set (Fin 4)).pi fun _ => (Set.univ : Set (Fin 2)).pi fun _ => Icc (-1 : ℝ) 1 := by
    ext A
    constructor
    · intro h i _ j _; exact abs_le.mp (h i j)
    · intro h i j; exact abs_le.mpr (h i trivial j trivial)
  change (volume : Measure (Fin 4 → Fin 2 → ℝ)) (box 2 4 1) = ENNReal.ofReal 256
  rw [hbox_eq, MeasureTheory.volume_pi_pi]
  have hrow : (volume : Measure (Fin 2 → ℝ))
      ((Set.univ : Set (Fin 2)).pi fun _ => Icc (-1 : ℝ) 1) = ENNReal.ofReal 4 := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hrow, ← ENNReal.ofReal_pow (by norm_num)]
  norm_num

private instance instIsProbabilityMeasureμBox : IsProbabilityMeasure μBox := by
  constructor
  unfold μBox
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, volume_box_2_4_1,
    ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofReal_ne_top]

/-- Small-ball probability bound for the random 4D projection `proj4 A z` (`A ~ μBox`). -/
private lemma prob_proj4_le {z : Z 4 2} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    μBox {A : Mat 2 4 | ‖proj4 A z‖ ≤ r} ≤ ENNReal.ofReal (10000 * min 1 ((r / ‖z‖) ^ 4)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hzr : ‖z‖ ≤ r
  · have hmin : min 1 ((r / ‖z‖) ^ 4) = 1 :=
      min_eq_left (one_le_pow₀ ((one_le_div hz_pos).mpr hzr))
    rw [hmin, mul_one]
    calc μBox {A : Mat 2 4 | ‖proj4 A z‖ ≤ r}
        ≤ μBox univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal 10000 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  · push Not at hzr
    have hmin : min 1 ((r / ‖z‖) ^ 4) = (r / ‖z‖) ^ 4 :=
      min_eq_right (pow_le_one₀ (by positivity) ((div_le_one hz_pos).mpr hzr.le))
    rw [hmin]
    by_cases hv : ‖z.2‖ ≤ ‖z.1‖ / 6
    · -- `z.1` dominates: `‖proj4 A z‖ ≥ ‖z‖ / 2` for every `A ∈ box 2 4 1`
      have hz1_eq : ‖z‖ = ‖z.1‖ := max_eq_left (by linarith [norm_nonneg z.2])
      by_cases hr2 : r < ‖z‖ / 2
      · have hempty : {A : Mat 2 4 | ‖proj4 A z‖ ≤ r} ∩ box 2 4 1 = ∅ := by
          ext A; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hle hA
          have hlow : ‖z‖ / 2 ≤ ‖proj4 A z‖ := by
            unfold proj4
            have htri := norm_add_le (z.1 + Matrix.toEuclideanLin A z.2) (-(Matrix.toEuclideanLin A z.2))
            rw [add_neg_cancel_right, norm_neg] at htri
            have hAv := norm_toEuclideanLin_box_le hA z.2
            linarith
          linarith
        unfold μBox
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.restrict_apply (isClosed_le (continuous_proj4_A z).norm continuous_const).measurableSet,
          hempty, measure_empty, mul_zero]
        exact zero_le
      · push Not at hr2
        have hpow : (1 / 16 : ℝ) ≤ (r / ‖z‖) ^ 4 := by
          have h1 : (1 / 2 : ℝ) ≤ r / ‖z‖ := (le_div_iff₀ hz_pos).mpr (by linarith)
          have := pow_le_pow_left₀ (by norm_num) h1 4
          linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
        calc μBox {A : Mat 2 4 | ‖proj4 A z‖ ≤ r}
            ≤ μBox univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
          _ ≤ ENNReal.ofReal (10000 * (r / ‖z‖) ^ 4) := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by linarith)
    · -- `z.2` is large: `‖z‖ / 10 ≤ max |z.2 0| |z.2 1|`, use row independence!
      push Not at hv
      have hz_le6 : ‖z‖ ≤ 6 * ‖z.2‖ := max_le (by linarith) (by linarith [norm_nonneg z.2])
      have hex_j : ∃ j₀ : Fin 2, ‖z‖ / 10 ≤ |z.2 j₀| := by
        by_contra hall
        push Not at hall
        have h0 : |z.2 0| < ‖z‖ / 10 := hall 0
        have h1 : |z.2 1| < ‖z‖ / 10 := hall 1
        have hsq : ‖z.2‖ ^ 2 < 2 * (‖z‖ / 10) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          have hs0 : (z.2 0) ^ 2 < (‖z‖ / 10) ^ 2 := by
            rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (z.2 0)]) h0
          have hs1 : (z.2 1) ^ 2 < (‖z‖ / 10) ^ 2 := by
            rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (z.2 1)]) h1
          linarith
        have hsq2 : ‖z‖ ^ 2 ≤ 36 * ‖z.2‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg z) hz_le6 2; linarith
        nlinarith [sq_pos_of_pos hz_pos]
      obtain ⟨j₀, hj₀⟩ := hex_j
      have hvj_pos : 0 < |z.2 j₀| := lt_of_lt_of_le (by positivity) hj₀
      -- Row-wise containment: `‖proj4 A z‖ ≤ r` implies for every `i`, `|z.1 i + A i 0 * z.2 0 + A i 1 * z.2 1| ≤ r`
      let Srow : Fin 4 → Set (Fin 2 → ℝ) := fun i =>
        {row | |row 0| ≤ 1 ∧ |row 1| ≤ 1 ∧ |z.1 i + row 0 * z.2 0 + row 1 * z.2 1| ≤ r}
      have hsub_pi : {A : Mat 2 4 | ‖proj4 A z‖ ≤ r} ∩ box 2 4 1 ⊆
          (Set.univ : Set (Fin 4)).pi Srow := by
        intro A ⟨hnorm, hbox⟩ i _
        refine ⟨hbox i 0, hbox i 1, ?_⟩
        have hci : |(proj4 A z) i| ≤ r :=
          (Real.norm_eq_abs ((proj4 A z) i) ▸ PiLp.norm_apply_le (proj4 A z) i).trans hnorm
        rwa [proj4_coord] at hci
      -- Bound 2D volume of each row slice `Srow i` by `4 * r / |z.2 j₀|`
      have hrow_vol : ∀ i : Fin 4,
          (volume : Measure (Fin 2 → ℝ)) (Srow i) ≤ ENNReal.ofReal (4 * r / |z.2 j₀|) := by
        intro i
        let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
        have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_finTwoArrow ℝ
        have hSrow_meas : MeasurableSet (Srow i) := by
          have h1 : MeasurableSet {row : Fin 2 → ℝ | |row 0| ≤ 1} :=
            (isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).measurableSet
          have h2 : MeasurableSet {row : Fin 2 → ℝ | |row 1| ≤ 1} :=
            (isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const).measurableSet
          have h3 : MeasurableSet {row : Fin 2 → ℝ | |z.1 i + row 0 * z.2 0 + row 1 * z.2 1| ≤ r} :=
            (isClosed_le (continuous_abs.comp ((continuous_const.add ((continuous_apply 0).mul continuous_const)).add
              ((continuous_apply 1).mul continuous_const))) continuous_const).measurableSet
          exact h1.inter (h2.inter h3)
        let T2 : Set (ℝ × ℝ) := e.symm ⁻¹' Srow i
        have hT2_meas : MeasurableSet T2 := e.symm.measurable hSrow_meas
        rw [← hmp.symm.measure_preimage_emb e.symm.measurableEmbedding]
        change (volume : Measure (ℝ × ℝ)) T2 ≤ ENNReal.ofReal (4 * r / |z.2 j₀|)
        rw [Measure.volume_eq_prod]
        fin_cases j₀
        · -- `j₀ = 0`: integrate `a` first for each fixed `b ∈ [-1, 1]`
          have hvj0 : 0 < |z.2 0| := hvj_pos
          rw [Measure.prod_apply_symm hT2_meas]
          have hslice : ∀ b : ℝ, volume ((fun a : ℝ => (a, b)) ⁻¹' T2) ≤
              (Icc (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * r / |z.2 0|)) b := by
            intro b
            by_cases hb : b ∈ Icc (-1 : ℝ) 1
            · rw [Set.indicator_of_mem hb]
              set ctr : ℝ := -(z.1 i + b * z.2 1) / z.2 0
              have hsub : (fun a : ℝ => (a, b)) ⁻¹' T2 ⊆ Icc (ctr - r / |z.2 0|) (ctr + r / |z.2 0|) := by
                intro a ha
                have h3 : |z.1 i + a * z.2 0 + b * z.2 1| ≤ r := ha.2.2
                have hne0 : z.2 0 ≠ 0 := abs_pos.mp hvj0
                have hmul : |z.2 0| * |a - ctr| = |z.1 i + a * z.2 0 + b * z.2 1| := by
                  rw [← abs_mul]; congr 1; dsimp only [ctr]; field_simp [hne0]; ring
                have hdist : |a - ctr| ≤ r / |z.2 0| := by
                  rw [le_div_iff₀' hvj0, hmul]; exact h3
                rw [abs_le] at hdist
                exact ⟨by linarith, by linarith⟩
              calc volume ((fun a : ℝ => (a, b)) ⁻¹' T2)
                  ≤ volume (Icc (ctr - r / |z.2 0|) (ctr + r / |z.2 0|)) := measure_mono hsub
                _ = ENNReal.ofReal (2 * r / |z.2 0|) := by
                    rw [Real.volume_Icc]; congr 1; ring
            · rw [Set.indicator_of_notMem hb]
              have hemp : (fun a : ℝ => (a, b)) ⁻¹' T2 = ∅ := by
                ext a; simp only [mem_preimage, mem_empty_iff_false, iff_false]
                intro ha; exact hb (abs_le.mp ha.2.1)
              rw [hemp, measure_empty]
          calc ∫⁻ b : ℝ, volume ((fun a : ℝ => (a, b)) ⁻¹' T2)
              ≤ ∫⁻ b : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * r / |z.2 0|)) b :=
                lintegral_mono hslice
            _ = ENNReal.ofReal (2 * r / |z.2 0|) * volume (Icc (-1 : ℝ) 1) := by
                rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
            _ = ENNReal.ofReal (4 * r / |z.2 0|) := by
                rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        · -- `j₀ = 1`: integrate `b` first for each fixed `a ∈ [-1, 1]`
          have hvj1 : 0 < |z.2 1| := hvj_pos
          rw [Measure.prod_apply hT2_meas]
          have hslice : ∀ a : ℝ, volume (Prod.mk a ⁻¹' T2) ≤
              (Icc (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * r / |z.2 1|)) a := by
            intro a
            by_cases ha : a ∈ Icc (-1 : ℝ) 1
            · rw [Set.indicator_of_mem ha]
              set ctr : ℝ := -(z.1 i + a * z.2 0) / z.2 1
              have hsub : Prod.mk a ⁻¹' T2 ⊆ Icc (ctr - r / |z.2 1|) (ctr + r / |z.2 1|) := by
                intro b hb
                have h3 : |z.1 i + a * z.2 0 + b * z.2 1| ≤ r := hb.2.2
                have hne1 : z.2 1 ≠ 0 := abs_pos.mp hvj1
                have hmul : |z.2 1| * |b - ctr| = |z.1 i + a * z.2 0 + b * z.2 1| := by
                  rw [← abs_mul]; congr 1; dsimp only [ctr]; field_simp [hne1]; ring
                have hdist : |b - ctr| ≤ r / |z.2 1| := by
                  rw [le_div_iff₀' hvj1, hmul]; exact h3
                rw [abs_le] at hdist
                exact ⟨by linarith, by linarith⟩
              calc volume (Prod.mk a ⁻¹' T2)
                  ≤ volume (Icc (ctr - r / |z.2 1|) (ctr + r / |z.2 1|)) := measure_mono hsub
                _ = ENNReal.ofReal (2 * r / |z.2 1|) := by
                    rw [Real.volume_Icc]; congr 1; ring
            · rw [Set.indicator_of_notMem ha]
              have hemp : Prod.mk a ⁻¹' T2 = ∅ := by
                ext b; simp only [mem_preimage, mem_empty_iff_false, iff_false]
                intro hb; exact ha (abs_le.mp hb.1)
              rw [hemp, measure_empty]
          calc ∫⁻ a : ℝ, volume (Prod.mk a ⁻¹' T2)
              ≤ ∫⁻ a : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * r / |z.2 1|)) a :=
                lintegral_mono hslice
            _ = ENNReal.ofReal (2 * r / |z.2 1|) * volume (Icc (-1 : ℝ) 1) := by
                rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
            _ = ENNReal.ofReal (4 * r / |z.2 1|) := by
                rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      -- Combine the 4 rows via `MeasureTheory.volume_pi_pi`
      have hmeas_set : MeasurableSet {A : Mat 2 4 | ‖proj4 A z‖ ≤ r} :=
        (isClosed_le (continuous_proj4_A z).norm continuous_const).measurableSet
      unfold μBox
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hmeas_set]
      have hvol_le : (volume : Measure (Mat 2 4)) ({A : Mat 2 4 | ‖proj4 A z‖ ≤ r} ∩ box 2 4 1) ≤
          ENNReal.ofReal ((4 * r / |z.2 j₀|) ^ 4) := by
        calc (volume : Measure (Mat 2 4)) ({A : Mat 2 4 | ‖proj4 A z‖ ≤ r} ∩ box 2 4 1)
            ≤ (volume : Measure (Fin 4 → Fin 2 → ℝ)) ((Set.univ : Set (Fin 4)).pi Srow) :=
              measure_mono hsub_pi
          _ = ∏ i : Fin 4, (volume : Measure (Fin 2 → ℝ)) (Srow i) := MeasureTheory.volume_pi_pi Srow
          _ ≤ ∏ _i : Fin 4, ENNReal.ofReal (4 * r / |z.2 j₀|) := by
              gcongr with i; exact hrow_vol i
          _ = ENNReal.ofReal ((4 * r / |z.2 j₀|) ^ 4) := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rw [← ENNReal.ofReal_pow (by positivity)]
      calc (ENNReal.ofReal 256)⁻¹ * (volume : Measure (Mat 2 4)) ({A : Mat 2 4 | ‖proj4 A z‖ ≤ r} ∩ box 2 4 1)
          ≤ (ENNReal.ofReal 256)⁻¹ * ENNReal.ofReal ((4 * r / |z.2 j₀|) ^ 4) := by gcongr
        _ = ENNReal.ofReal (256⁻¹ * (4 * r / |z.2 j₀|) ^ 4) := by
            rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ ENNReal.ofReal (10000 * (r / ‖z‖) ^ 4) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : 256⁻¹ * (4 * r / |z.2 j₀|) ^ 4 = (r / |z.2 j₀|) ^ 4 := by ring
            have h2 : r / |z.2 j₀| ≤ 10 * (r / ‖z‖) := by
              rw [div_le_iff₀ hvj_pos]
              have h3 : 10 * (r / ‖z‖) * |z.2 j₀| = r * (10 * |z.2 j₀| / ‖z‖) := by ring
              rw [h3]
              exact le_mul_of_one_le_right hr.le ((one_le_div hz_pos).mpr (by linarith))
            rw [h1]
            calc (r / |z.2 j₀|) ^ 4 ≤ (10 * (r / ‖z‖)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
              _ = 10000 * (r / ‖z‖) ^ 4 := by ring

/-- Cover `closedBall (0 : Z 4 2) R` by finitely many unit balls to bound `σ univ` and extend
`HasBallBound σ s C_ball` to all radii `r > 0`. -/
private lemma hasBallBoundZ_all_r {R s C_ball : ℝ} (_hR : 1 ≤ R) (hs : 0 ≤ s) (hCb : 0 ≤ C_ball)
    {σ : Measure (Z 4 2)} (hsupp : σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0)
    (hbb : HasBallBound σ s C_ball) (x : Z 4 2) {r : ℝ} (hr : 0 < r) :
    σ (Metric.closedBall x r) ≤
      ENNReal.ofReal ((ballCoverCount 4 R * ballCoverCount 2 R : ℝ) * C_ball * r ^ s) := by
  set M4 : ℕ := Nat.ceil (R * (4 + 1 : ℝ)) + 1
  set M2 : ℕ := Nat.ceil (R * (2 + 1 : ℝ)) + 1
  let c4 : (Fin 4 → Fin (2 * M4 + 1)) → E 4 := fun f =>
    WithLp.toLp 2 fun i => ((f i : ℤ) - (M4 : ℤ) : ℝ) / (4 + 1 : ℝ)
  let c2 : (Fin 2 → Fin (2 * M2 + 1)) → E 2 := fun g =>
    WithLp.toLp 2 fun i => ((g i : ℤ) - (M2 : ℤ) : ℝ) / (2 + 1 : ℝ)
  have hcov_E : ∀ (n : ℕ) (x : E n), x ∈ Metric.closedBall (0 : E n) R →
      ∃ f : Fin n → Fin (2 * (Nat.ceil (R * (n + 1 : ℝ)) + 1) + 1),
        x ∈ Metric.closedBall (WithLp.toLp 2 fun i =>
          ((f i : ℤ) - ((Nat.ceil (R * (n + 1 : ℝ)) + 1 : ℕ) : ℤ) : ℝ) / (n + 1 : ℝ)) 1 := by
    intro n x hx
    set M : ℕ := Nat.ceil (R * (n + 1 : ℝ)) + 1
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hcoord : ∀ i : Fin n, |x i| ≤ R := fun i =>
      (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans hx
    have hidx : ∀ i : Fin n, ∃ k : Fin (2 * M + 1),
        |x i - (((k : ℤ) - (M : ℤ) : ℝ) / (n + 1 : ℝ))| ≤ 1 / (n + 1 : ℝ) := by
      intro i
      set y : ℝ := (n + 1 : ℝ) * x i
      set z : ℤ := ⌊y⌋
      have hz_abs : |y| ≤ (M : ℝ) - 1 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
        have h1 : R * (n + 1 : ℝ) ≤ (Nat.ceil (R * (n + 1 : ℝ)) : ℝ) := Nat.le_ceil _
        have h2 : (n + 1 : ℝ) * |x i| ≤ R * (n + 1 : ℝ) := by nlinarith [hcoord i]
        have hM_cast : (M : ℝ) = (Nat.ceil (R * (n + 1 : ℝ)) : ℝ) + 1 := by simp [M]
        linarith
      have hz_lo : -(M : ℤ) ≤ z := Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hz_abs).1])
      have hz_hi : z ≤ (M : ℤ) := by
        have h2 : y < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith [(abs_le.mp hz_abs).2]
        have h3 : z < (M : ℤ) + 1 := Int.floor_lt.mpr (by exact_mod_cast h2)
        omega
      have hkn : 0 ≤ z + (M : ℤ) ∧ z + (M : ℤ) < (2 * M + 1 : ℤ) := by omega
      refine ⟨⟨(z + (M : ℤ)).toNat, by omega⟩, ?_⟩
      have hk_eq : ((((z + (M : ℤ)).toNat : ℤ) - (M : ℤ)) : ℝ) = (z : ℝ) := by
        have : ((z + (M : ℤ)).toNat : ℤ) = z + (M : ℤ) := Int.toNat_of_nonneg hkn.1
        rw [this]; push_cast; ring
      simp only [hk_eq]
      have hfl1 : (z : ℝ) ≤ y := Int.floor_le y
      have hfl2 : y < (z : ℝ) + 1 := Int.lt_floor_add_one y
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hmul_sub : (n + 1 : ℝ) * (x i - (z : ℝ) / (n + 1 : ℝ)) = y - (z : ℝ) := by
        field_simp [hpos.ne']; ring
      rw [abs_le]
      constructor
      · have h0 : -(1 : ℝ) ≤ y - (z : ℝ) := by linarith
        rw [← hmul_sub] at h0
        have h1 := (div_le_iff₀' hpos).mpr h0
        rwa [neg_div] at h1
      · have h0 : y - (z : ℝ) ≤ 1 := by linarith
        rw [← hmul_sub] at h0
        exact (le_div_iff₀' hpos).mpr h0
    choose f hf using hidx
    refine ⟨f, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    calc ∑ i : Fin n, ‖(x - WithLp.toLp 2 fun j => (((f j : ℤ) - (M : ℤ) : ℝ) / (n + 1 : ℝ))) i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 / (n + 1 : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
      _ = (n : ℝ) * (1 / (n + 1 : ℝ)) ^ 2 := by simp
      _ ≤ 1 := by
          have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
          rw [one_div, inv_pow, mul_inv_le_iff₀ (sq_pos_of_pos hpos)]
          nlinarith
  have hcov : Metric.closedBall (0 : Z 4 2) R ⊆
      ⋃ fg : (Fin 4 → Fin (2 * M4 + 1)) × (Fin 2 → Fin (2 * M2 + 1)),
        Metric.closedBall (c4 fg.1, c2 fg.2) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1 : z.1 ∈ Metric.closedBall (0 : E 4) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_left _ _).trans hz
    have h2 : z.2 ∈ Metric.closedBall (0 : E 2) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_right _ _).trans hz
    obtain ⟨f, hf⟩ := hcov_E 4 z.1 h1
    obtain ⟨g, hg⟩ := hcov_E 2 z.2 h2
    refine mem_iUnion.mpr ⟨(f, g), ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le hf hg
  have huniv : σ univ ≤ ENNReal.ofReal ((ballCoverCount 4 R * ballCoverCount 2 R : ℝ) * C_ball) := by
    have hu : σ univ = σ (Metric.closedBall (0 : Z 4 2) R) := by
      rw [← measure_add_measure_compl measurableSet_closedBall, hsupp, add_zero]
    rw [hu]
    calc σ (Metric.closedBall (0 : Z 4 2) R)
        ≤ σ (⋃ fg : (Fin 4 → Fin (2 * M4 + 1)) × (Fin 2 → Fin (2 * M2 + 1)),
            Metric.closedBall (c4 fg.1, c2 fg.2) 1) := measure_mono hcov
      _ ≤ ∑ fg : (Fin 4 → Fin (2 * M4 + 1)) × (Fin 2 → Fin (2 * M2 + 1)),
            σ (Metric.closedBall (c4 fg.1, c2 fg.2) 1) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _fg : (Fin 4 → Fin (2 * M4 + 1)) × (Fin 2 → Fin (2 * M2 + 1)),
            ENNReal.ofReal (C_ball * (1 : ℝ) ^ s) :=
          Finset.sum_le_sum fun fg _ => hbb (c4 fg.1, c2 fg.2) 1 zero_lt_one le_rfl
      _ = ENNReal.ofReal ((ballCoverCount 4 R * ballCoverCount 2 R : ℝ) * C_ball) := by
          simp only [Real.one_rpow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : (Fintype.card ((Fin 4 → Fin (2 * M4 + 1)) × (Fin 2 → Fin (2 * M2 + 1))) : ℝ) =
              (ballCoverCount 4 R : ℝ) * (ballCoverCount 2 R : ℝ) := by
            simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
            simp [ballCoverCount, M4, M2]
          rw [← ENNReal.ofReal_natCast, hcard, ← ENNReal.ofReal_mul (by positivity)]
  have hN1 : (1 : ℝ) ≤ (ballCoverCount 4 R : ℝ) * (ballCoverCount 2 R : ℝ) := by
    have h4 : (1 : ℝ) ≤ ballCoverCount 4 R := by exact_mod_cast ballCoverCount_pos 4 R
    have h2 : (1 : ℝ) ≤ ballCoverCount 2 R := by exact_mod_cast ballCoverCount_pos 2 R
    nlinarith
  by_cases hr1 : r ≤ 1
  · refine (hbb x r hr hr1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hrp : 0 ≤ r ^ s := Real.rpow_nonneg hr.le s
    nlinarith [mul_nonneg hCb hrp]
  · push Not at hr1
    have hrp : 1 ≤ r ^ s := Real.one_le_rpow hr1.le hs
    calc σ (Metric.closedBall x r)
        ≤ σ univ := measure_mono (subset_univ _)
      _ ≤ ENNReal.ofReal ((ballCoverCount 4 R * ballCoverCount 2 R : ℝ) * C_ball) := huniv
      _ ≤ ENNReal.ofReal ((ballCoverCount 4 R * ballCoverCount 2 R : ℝ) * C_ball * r ^ s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hnn : 0 ≤ (ballCoverCount 4 R * ballCoverCount 2 R : ℝ) * C_ball := by positivity
          nlinarith

/-- Expected projected ball mass under `A ~ μBox`:
`∫⁻ A, σ {y | ‖proj4 A (y - x)‖ ≤ r} ∂μBox ≤ ENNReal.ofReal (C_exp * r ^ s)`. -/
private lemma expected_proj4_ball {R C_ball s : ℝ} (hR : 1 ≤ R) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C_exp : ℝ, 0 < C_exp ∧ ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
      σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
      HasBallBound σ s C_ball →
      ∀ (x : Z 4 2) (r : ℝ), 0 < r →
        ∫⁻ A, σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ r} ∂μBox ≤
          ENNReal.ofReal (C_exp * r ^ s) := by
  set Kz : ℝ := (ballCoverCount 4 R * ballCoverCount 2 R : ℝ) * C_ball
  have hKz_pos : 0 < Kz := by
    have h4 : 0 < (ballCoverCount 4 R : ℝ) := by exact_mod_cast ballCoverCount_pos 4 R
    have h2 : 0 < (ballCoverCount 2 R : ℝ) := by exact_mod_cast ballCoverCount_pos 2 R
    positivity
  set q : ℝ := (2 : ℝ) ^ (s - 4)
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C_exp : ℝ := Kz + 10000 * (2 : ℝ) ^ s * Kz * (1 - q)⁻¹
  refine ⟨C_exp, by positivity, fun σ _ hsupp hbb x r hr => ?_⟩
  -- Tonelli on `Mat 2 4 × Z 4 2`
  let Eset : Set (Mat 2 4 × Z 4 2) := {p | ‖proj4 p.1 (p.2 - x)‖ ≤ r}
  have hEset_meas : MeasurableSet Eset := by
    have hcont : Continuous (fun p : Mat 2 4 × Z 4 2 => ‖proj4 p.1 (p.2 - x)‖) :=
      (continuous_proj4_joint.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).norm
    exact (isClosed_le hcont continuous_const).measurableSet
  have hton : ∫⁻ A, σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ r} ∂μBox =
      ∫⁻ y, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ∂σ := by
    have hlhs : ∀ A : Mat 2 4, σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ r} =
        ∫⁻ y, Eset.indicator (fun _ => (1 : ℝ≥0∞)) (A, y) ∂σ := by
      intro A
      have heq : ∀ y, Eset.indicator (fun _ => (1 : ℝ≥0∞)) (A, y) =
          ({y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ r}).indicator (fun _ => (1 : ℝ≥0∞)) y := fun y => by
        by_cases h : ‖proj4 A (y - x)‖ ≤ r <;> simp [Eset, h]
      simp_rw [heq]
      have hm : MeasurableSet {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ r} :=
        (isClosed_le ((continuous_proj4 A).comp (continuous_id.sub continuous_const)).norm continuous_const).measurableSet
      rw [lintegral_indicator hm, setLIntegral_one]
    have hrhs : ∀ y : Z 4 2, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} =
        ∫⁻ A, Eset.indicator (fun _ => (1 : ℝ≥0∞)) (A, y) ∂μBox := by
      intro y
      have heq : ∀ A, Eset.indicator (fun _ => (1 : ℝ≥0∞)) (A, y) =
          ({A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r}).indicator (fun _ => (1 : ℝ≥0∞)) A := fun A => by
        by_cases h : ‖proj4 A (y - x)‖ ≤ r <;> simp [Eset, h]
      simp_rw [heq]
      have hm : MeasurableSet {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} :=
        (isClosed_le (continuous_proj4_A (y - x)).norm continuous_const).measurableSet
      rw [lintegral_indicator hm, setLIntegral_one]
    simp_rw [hlhs, hrhs]
    exact lintegral_lintegral_swap (measurable_const.indicator hEset_meas).aemeasurable
  rw [hton]
  -- Split `y` into `closedBall x r` and dyadic shells `2^k * r < ‖y - x‖ ≤ 2^(k+1) * r`
  let S0 : Set (Z 4 2) := Metric.closedBall x r
  let Sh : ℕ → Set (Z 4 2) := fun k =>
    {y | (2 : ℝ) ^ k * r < ‖y - x‖ ∧ ‖y - x‖ ≤ (2 : ℝ) ^ (k + 1) * r}
  have hcov : univ ⊆ S0 ∪ ⋃ k : ℕ, Sh k := by
    intro y _
    by_cases h0 : ‖y - x‖ ≤ r
    · exact Or.inl (by rwa [Metric.mem_closedBall, dist_eq_norm])
    · push Not at h0
      right
      have hex : ∃ k : ℕ, ‖y - x‖ ≤ (2 : ℝ) ^ (k + 1) * r := by
        obtain ⟨k, hk⟩ := exists_nat_gt (‖y - x‖ / r)
        refine ⟨k, ?_⟩
        have h1 : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          have : k ≤ 2 ^ (k + 1) := le_trans (Nat.le_succ k) (Nat.lt_two_pow_self.le)
          exact_mod_cast this
        exact (div_le_iff₀ hr).mp (hk.le.trans h1)
      set k := Nat.find hex
      refine mem_iUnion.mpr ⟨k, ?_, Nat.find_spec hex⟩
      by_cases hk0 : k = 0
      · simpa [hk0] using h0
      · have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
        push Not at hprev
        have hk_eq : Nat.find hex - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
        rwa [hk_eq] at hprev
  have hS0 : ∫⁻ y in S0, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ∂σ ≤
      ENNReal.ofReal (Kz * r ^ s) := by
    calc ∫⁻ y in S0, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ∂σ
        ≤ ∫⁻ _y in S0, 1 ∂σ :=
          setLIntegral_mono' measurableSet_closedBall fun _ _ =>
            (measure_mono (subset_univ _)).trans (le_of_eq measure_univ)
      _ = σ (Metric.closedBall x r) := by simp [S0]
      _ ≤ ENNReal.ofReal (Kz * r ^ s) := hasBallBoundZ_all_r hR (by linarith) hCb.le hsupp hbb x hr
  have hSh : ∀ k : ℕ, ∫⁻ y in Sh k, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ∂σ ≤
      ENNReal.ofReal (10000 * (2 : ℝ) ^ s * Kz * r ^ s * q ^ k) := by
    intro k
    have hmeas_sh : MeasurableSet (Sh k) := by
      have h1 : MeasurableSet {y : Z 4 2 | (2 : ℝ) ^ k * r < ‖y - x‖} :=
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet
      have h2 : MeasurableSet {y : Z 4 2 | ‖y - x‖ ≤ (2 : ℝ) ^ (k + 1) * r} :=
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
      exact h1.inter h2
    have hpt : ∀ y ∈ Sh k, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ≤
        ENNReal.ofReal (10000 * ((2 : ℝ) ^ k) ^ (-(4 : ℝ))) := by
      intro y hy
      have hyne : y - x ≠ 0 := by
        intro h0; have := hy.1; rw [h0, norm_zero] at this; linarith [show (0 : ℝ) < (2 : ℝ) ^ k * r by positivity]
      refine (prob_proj4_le hyne hr).trans (ENNReal.ofReal_le_ofReal ?_)
      have hmin_le : min 1 ((r / ‖y - x‖) ^ 4) ≤ (r / ‖y - x‖) ^ 4 := min_le_right _ _
      have hdiv_le : r / ‖y - x‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
        rw [div_le_iff₀ (norm_pos_iff.mpr hyne), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith [hy.1]
      have hpow_le : (r / ‖y - x‖) ^ 4 ≤ ((2 : ℝ) ^ k) ^ (-(4 : ℝ)) := by
        calc (r / ‖y - x‖) ^ 4 ≤ (((2 : ℝ) ^ k)⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) hdiv_le 4
          _ = ((2 : ℝ) ^ k) ^ (-(4 : ℝ)) := by
              rw [inv_pow, Real.rpow_neg (by positivity),
                show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (hmin_le.trans hpow_le) (by norm_num)
    have hsub : Sh k ⊆ Metric.closedBall x ((2 : ℝ) ^ (k + 1) * r) := fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hy.2
    calc ∫⁻ y in Sh k, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ∂σ
        ≤ ∫⁻ _y in Sh k, ENNReal.ofReal (10000 * ((2 : ℝ) ^ k) ^ (-(4 : ℝ))) ∂σ :=
          setLIntegral_mono' hmeas_sh hpt
      _ = ENNReal.ofReal (10000 * ((2 : ℝ) ^ k) ^ (-(4 : ℝ))) * σ (Sh k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (10000 * ((2 : ℝ) ^ k) ^ (-(4 : ℝ))) *
            ENNReal.ofReal (Kz * ((2 : ℝ) ^ (k + 1) * r) ^ s) := by
          gcongr
          exact (measure_mono hsub).trans (hasBallBoundZ_all_r hR (by linarith) hCb.le hsupp hbb x (by positivity))
      _ = ENNReal.ofReal (10000 * (2 : ℝ) ^ s * Kz * r ^ s * q ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1 : ((2 : ℝ) ^ (k + 1) * r) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ ((k : ℝ) * s) * r ^ s := by
            rw [Real.mul_rpow (by positivity) hr.le, pow_succ, Real.mul_rpow (by positivity) (by norm_num),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            ring
          have h2 : ((2 : ℝ) ^ k) ^ (-(4 : ℝ)) = (2 : ℝ) ^ (-((k : ℝ) * 4)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
          have h3 : q ^ k = (2 : ℝ) ^ ((k : ℝ) * s + -((k : ℝ) * 4)) := by
            dsimp only [q]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
          rw [h1, h2, h3]
          calc 10000 * (2 : ℝ) ^ (-((k : ℝ) * 4)) * (Kz * ((2 : ℝ) ^ s * (2 : ℝ) ^ ((k : ℝ) * s) * r ^ s))
              = 10000 * (2 : ℝ) ^ s * Kz * r ^ s * ((2 : ℝ) ^ ((k : ℝ) * s) * (2 : ℝ) ^ (-((k : ℝ) * 4))) := by ring
            _ = 10000 * (2 : ℝ) ^ s * Kz * r ^ s * (2 : ℝ) ^ ((k : ℝ) * s + -((k : ℝ) * 4)) := by
                rw [← Real.rpow_add (by norm_num)]
  calc ∫⁻ y, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ∂σ
      = ∫⁻ y in univ, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ∂σ := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ y in (S0 ∪ ⋃ k, Sh k), μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ∂σ := lintegral_mono_set hcov
    _ ≤ (∫⁻ y in S0, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ∂σ) +
          ∑' k, ∫⁻ y in Sh k, μBox {A : Mat 2 4 | ‖proj4 A (y - x)‖ ≤ r} ∂σ :=
        (lintegral_union_le _ _ _).trans (by gcongr; exact lintegral_iUnion_le _ _)
    _ ≤ ENNReal.ofReal (Kz * r ^ s) +
          ∑' k, ENNReal.ofReal (10000 * (2 : ℝ) ^ s * Kz * r ^ s * q ^ k) :=
        add_le_add hS0 (tsum_le_tsum hSh)
    _ = ENNReal.ofReal (C_exp * r ^ s) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _),
          tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [C_exp]; ring

/-- **Main Theorem (this paper (version 3) §15.1 / §8.1)**:
Standalone 6D 4-volume inverse `0.994`-moment lemma with complete and zero custom axioms. -/
theorem kakang_inverse_moment {R C_ball s : ℝ}
    (hR : 1 ≤ R) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound σ s C_ball →
        ∀ r0 : ℝ, 0 < r0 →
          (∫⁻ x, ∫⁻ q, ENNReal.ofReal
            ((max (vol4 x q) (r0 ^ 4)) ^ (-(0.994 : ℝ)))
              ∂((σ.prod σ).prod (σ.prod σ)) ∂σ) ≤
            ENNReal.ofReal (C * (σ univ).toReal) := by
  obtain ⟨C_exp, hCexp_pos, hCexp⟩ := expected_proj4_ball hR hCb hs_lo hs_hi
  set δs : ℝ := s - 3.4975
  have hδs_pos : 0 < δs := by dsimp only [δs]; linarith
  set q : ℝ := (2 : ℝ) ^ (-δs)
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set K0 : ℝ := 10 * C_exp * (2 : ℝ) ^ δs * (1 - q)⁻¹ + 1
  have hK0_pos : 0 < K0 := by positivity
  set K4 : ℝ := (4 : ℝ) ^ (3.4975 : ℝ) * K0
  have hK4_pos : 0 < K4 := by positivity
  obtain ⟨C4, hC4_pos, hC4⟩ := e4_vol4_inv_moment (R := 4 * R) (K := K4) (by linarith) hK4_pos
  set L : ℝ := 24 * 4 ^ 4
  set C : ℝ := 2 * L ^ (0.994 : ℝ) * C4
  refine ⟨C, by positivity, fun σ _ hsupp hbb r0 _ => ?_⟩
  -- Define surviving good set `G A ⊆ Z 4 2` for each `A : Mat 2 4`
  let rk : ℕ → ℝ := fun k => 2 * (2 : ℝ)⁻¹ ^ k
  let G : Mat 2 4 → Set (Z 4 2) := fun A =>
    {x | ∀ k : ℕ, σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k} ≤
      ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ))}
  -- Joint measurability of `{(A, x) | x ∈ G A}`
  have hG_joint_meas : MeasurableSet {p : Mat 2 4 × Z 4 2 | p.2 ∈ G p.1} := by
    have heq : {p : Mat 2 4 × Z 4 2 | p.2 ∈ G p.1} =
        ⋂ k : ℕ, {p : Mat 2 4 × Z 4 2 | σ {y : Z 4 2 | ‖proj4 p.1 (y - p.2)‖ ≤ rk k} ≤
          ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ))} := by
      ext p; simp [G]
    rw [heq]
    refine MeasurableSet.iInter fun k => ?_
    let S3 : Set ((Mat 2 4 × Z 4 2) × Z 4 2) := {w | ‖proj4 w.1.1 (w.2 - w.1.2)‖ ≤ rk k}
    have hS3_meas : MeasurableSet S3 := by
      have hcont : Continuous (fun w : (Mat 2 4 × Z 4 2) × Z 4 2 => ‖proj4 w.1.1 (w.2 - w.1.2)‖) :=
        (continuous_proj4_joint.comp
          ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.sub (continuous_snd.comp continuous_fst)))).norm
      exact (isClosed_le hcont continuous_const).measurableSet
    have hm_mass : Measurable (fun p : Mat 2 4 × Z 4 2 =>
        σ {y : Z 4 2 | ‖proj4 p.1 (y - p.2)‖ ≤ rk k}) := by
      have hrew : (fun p : Mat 2 4 × Z 4 2 => σ {y : Z 4 2 | ‖proj4 p.1 (y - p.2)‖ ≤ rk k}) =
          fun p : Mat 2 4 × Z 4 2 => ∫⁻ y, S3.indicator (fun _ => (1 : ℝ≥0∞)) (p, y) ∂σ := by
        ext p
        have heq1 : ∀ y, S3.indicator (fun _ => (1 : ℝ≥0∞)) (p, y) =
            ({y : Z 4 2 | ‖proj4 p.1 (y - p.2)‖ ≤ rk k}).indicator (fun _ => (1 : ℝ≥0∞)) y := fun y => by
          by_cases h : ‖proj4 p.1 (y - p.2)‖ ≤ rk k <;> simp [S3, h]
        simp_rw [heq1]
        have hm : MeasurableSet {y : Z 4 2 | ‖proj4 p.1 (y - p.2)‖ ≤ rk k} :=
          (isClosed_le ((continuous_proj4 p.1).comp (continuous_id.sub continuous_const)).norm continuous_const).measurableSet
        rw [lintegral_indicator hm, setLIntegral_one]
      rw [hrew]
      exact Measurable.lintegral_prod_right' (measurable_const.indicator hS3_meas)
    exact measurableSet_le hm_mass measurable_const
  -- Markov + union bound: for every `x : Z 4 2`, `μBox {A | x ∉ G A} ≤ 1 / 10`
  have hbad_le : ∀ x : Z 4 2, μBox {A : Mat 2 4 | x ∉ G A} ≤ ENNReal.ofReal (1 / 10) := by
    intro x
    let Bk : ℕ → Set (Mat 2 4) := fun k =>
      {A | ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ)) < σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k}}
    have hsub : {A : Mat 2 4 | x ∉ G A} ⊆ ⋃ k : ℕ, Bk k := by
      intro A hA
      simp only [mem_ofPred_eq, G, not_forall, not_le] at hA
      obtain ⟨k, hk⟩ := hA
      exact mem_iUnion.mpr ⟨k, hk⟩
    have hBk_le : ∀ k : ℕ, μBox (Bk k) ≤ ENNReal.ofReal ((C_exp * (2 : ℝ) ^ δs / K0) * q ^ k) := by
      intro k
      have hrk_pos : 0 < rk k := by dsimp only [rk]; positivity
      have hth_pos : 0 < K0 * (rk k) ^ (3.4975 : ℝ) := by positivity
      have hmeas_Bk : MeasurableSet (Bk k) := by
        have hsec : Measurable (fun A : Mat 2 4 => σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k}) := by
          let S2 : Set (Mat 2 4 × Z 4 2) := {p | ‖proj4 p.1 (p.2 - x)‖ ≤ rk k}
          have hS2_meas : MeasurableSet S2 :=
            (isClosed_le (continuous_proj4_joint.comp
              (continuous_fst.prodMk (continuous_snd.sub continuous_const))).norm continuous_const).measurableSet
          have hrew : (fun A : Mat 2 4 => σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k}) =
              fun A : Mat 2 4 => ∫⁻ y, S2.indicator (fun _ => (1 : ℝ≥0∞)) (A, y) ∂σ := by
            ext A
            have heq1 : ∀ y, S2.indicator (fun _ => (1 : ℝ≥0∞)) (A, y) =
                ({y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k}).indicator (fun _ => (1 : ℝ≥0∞)) y := fun y => by
              by_cases h : ‖proj4 A (y - x)‖ ≤ rk k <;> simp [S2, h]
            simp_rw [heq1]
            have hm : MeasurableSet {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k} :=
              (isClosed_le ((continuous_proj4 A).comp (continuous_id.sub continuous_const)).norm continuous_const).measurableSet
            rw [lintegral_indicator hm, setLIntegral_one]
          rw [hrew]
          exact Measurable.lintegral_prod_right' (measurable_const.indicator hS2_meas)
        exact measurableSet_lt measurable_const hsec
      have hmarkov : ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ)) * μBox (Bk k) ≤
          ENNReal.ofReal (C_exp * (rk k) ^ s) := by
        calc ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ)) * μBox (Bk k)
            = ∫⁻ _A in Bk k, ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ)) ∂μBox :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ A in Bk k, σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k} ∂μBox :=
              setLIntegral_mono' hmeas_Bk fun A hA => hA.le
          _ ≤ ∫⁻ A, σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k} ∂μBox :=
              setLIntegral_le_lintegral _ _
          _ ≤ ENNReal.ofReal (C_exp * (rk k) ^ s) := hCexp σ hsupp hbb x (rk k) hrk_pos
      have hinv : ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ))⁻¹ *
          ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ)) = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hth_pos.le), inv_mul_cancel₀ hth_pos.ne', ENNReal.ofReal_one]
      calc μBox (Bk k)
          = ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ))⁻¹ *
              (ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ)) * μBox (Bk k)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ))⁻¹ * ENNReal.ofReal (C_exp * (rk k) ^ s) := by gcongr
        _ = ENNReal.ofReal ((C_exp * (2 : ℝ) ^ δs / K0) * q ^ k) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hth_pos.le)]
            congr 1
            have hrk_pow : (rk k) ^ (-(3.4975 : ℝ)) * (rk k) ^ s = (rk k) ^ δs := by
              rw [← Real.rpow_add hrk_pos]; congr 1; dsimp only [δs]; ring
            have hrk_δ : (rk k) ^ δs = (2 : ℝ) ^ δs * q ^ k := by
              dsimp only [rk, q]
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
              congr 2; ring
            rw [mul_inv, ← Real.rpow_neg hrk_pos.le]
            calc K0⁻¹ * (rk k) ^ (-(3.4975 : ℝ)) * (C_exp * (rk k) ^ s)
                = C_exp / K0 * ((rk k) ^ (-(3.4975 : ℝ)) * (rk k) ^ s) := by ring
              _ = (C_exp * (2 : ℝ) ^ δs / K0) * q ^ k := by rw [hrk_pow, hrk_δ]; ring
    calc μBox {A : Mat 2 4 | x ∉ G A}
        ≤ μBox (⋃ k : ℕ, Bk k) := measure_mono hsub
      _ ≤ ∑' k : ℕ, μBox (Bk k) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((C_exp * (2 : ℝ) ^ δs / K0) * q ^ k) := tsum_le_tsum hBk_le
      _ = ENNReal.ofReal ((C_exp * (2 : ℝ) ^ δs / K0) * (1 - q)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _),
            tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
      _ ≤ ENNReal.ofReal (1 / 10) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : C_exp * (2 : ℝ) ^ δs * (1 - q)⁻¹ * 10 ≤ K0 := by dsimp only [K0]; linarith
          have h2 : (C_exp * (2 : ℝ) ^ δs / K0) * (1 - q)⁻¹ = (C_exp * (2 : ℝ) ^ δs * (1 - q)⁻¹) / K0 := by ring
          rw [h2, div_le_iff₀ hK0_pos]
          linarith
  -- 5-tuple survival probability ≥ 1/2
  have hsurv5 : ∀ (x : Z 4 2) (q : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)),
      ENNReal.ofReal (1 / 2) ≤
      μBox {A : Mat 2 4 | x ∈ G A ∧ q.1.1 ∈ G A ∧ q.1.2 ∈ G A ∧ q.2.1 ∈ G A ∧ q.2.2 ∈ G A} := by
    intro x q
    let Good5 : Set (Mat 2 4) := {A | x ∈ G A ∧ q.1.1 ∈ G A ∧ q.1.2 ∈ G A ∧ q.2.1 ∈ G A ∧ q.2.2 ∈ G A}
    have hcov_bad : Good5ᶜ ⊆ {A | x ∉ G A} ∪ {A | q.1.1 ∉ G A} ∪ {A | q.1.2 ∉ G A} ∪
        {A | q.2.1 ∉ G A} ∪ {A | q.2.2 ∉ G A} := by
      intro A hA
      simp only [Good5, mem_compl_iff, mem_ofPred_eq, not_and] at hA
      by_cases h0 : x ∈ G A
      · by_cases h1 : q.1.1 ∈ G A
        · by_cases h2 : q.1.2 ∈ G A
          · by_cases h3 : q.2.1 ∈ G A
            · exact Or.inr (hA h0 h1 h2 h3)
            · exact Or.inl (Or.inr h3)
          · exact Or.inl (Or.inl (Or.inr h2))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
    have hbad5 : μBox Good5ᶜ ≤ ENNReal.ofReal (1 / 2) := by
      calc μBox Good5ᶜ
          ≤ μBox ({A | x ∉ G A} ∪ {A | q.1.1 ∉ G A} ∪ {A | q.1.2 ∉ G A} ∪
              {A | q.2.1 ∉ G A} ∪ {A | q.2.2 ∉ G A}) := measure_mono hcov_bad
        _ ≤ μBox {A | x ∉ G A} + μBox {A | q.1.1 ∉ G A} + μBox {A | q.1.2 ∉ G A} +
              μBox {A | q.2.1 ∉ G A} + μBox {A | q.2.2 ∉ G A} := by
            calc μBox ({A | x ∉ G A} ∪ {A | q.1.1 ∉ G A} ∪ {A | q.1.2 ∉ G A} ∪
                    {A | q.2.1 ∉ G A} ∪ {A | q.2.2 ∉ G A})
                ≤ μBox ({A | x ∉ G A} ∪ {A | q.1.1 ∉ G A} ∪ {A | q.1.2 ∉ G A} ∪
                    {A | q.2.1 ∉ G A}) + μBox {A | q.2.2 ∉ G A} := measure_union_le _ _
              _ ≤ (μBox ({A | x ∉ G A} ∪ {A | q.1.1 ∉ G A} ∪ {A | q.1.2 ∉ G A}) +
                    μBox {A | q.2.1 ∉ G A}) + μBox {A | q.2.2 ∉ G A} := by gcongr; exact measure_union_le _ _
              _ ≤ ((μBox ({A | x ∉ G A} ∪ {A | q.1.1 ∉ G A}) + μBox {A | q.1.2 ∉ G A}) +
                    μBox {A | q.2.1 ∉ G A}) + μBox {A | q.2.2 ∉ G A} := by gcongr; exact measure_union_le _ _
              _ ≤ (((μBox {A | x ∉ G A} + μBox {A | q.1.1 ∉ G A}) + μBox {A | q.1.2 ∉ G A}) +
                    μBox {A | q.2.1 ∉ G A}) + μBox {A | q.2.2 ∉ G A} := by gcongr; exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) +
              ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) := by
            gcongr <;> exact hbad_le _
        _ = ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            congr 1; norm_num
    have hsum1 : 1 ≤ μBox Good5 + μBox Good5ᶜ := by
      calc (1 : ℝ≥0∞) = μBox univ := measure_univ.symm
        _ = μBox (Good5 ∪ Good5ᶜ) := by rw [union_compl_self]
        _ ≤ μBox Good5 + μBox Good5ᶜ := measure_union_le _ _
    have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hle_add : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤ μBox Good5 + ENNReal.ofReal (1 / 2) := by
      calc ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)
          = 1 := h1eq.symm
        _ ≤ μBox Good5 + μBox Good5ᶜ := hsum1
        _ ≤ μBox Good5 + ENNReal.ofReal (1 / 2) := by gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle_add
  -- Measurability of each fiber `G A` directly (without `preimage` on `prodMk`)
  have hGA_meas_all : ∀ A : Mat 2 4, MeasurableSet (G A) := by
    intro A
    have heq : G A = ⋂ k : ℕ, {x : Z 4 2 | σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k} ≤
        ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ))} := by ext x; simp [G]
    rw [heq]
    refine MeasurableSet.iInter fun k => ?_
    let S2 : Set (Z 4 2 × Z 4 2) := {p | ‖proj4 A (p.2 - p.1)‖ ≤ rk k}
    have hS2_meas : MeasurableSet S2 :=
      (isClosed_le ((continuous_proj4 A).comp (continuous_snd.sub continuous_fst)).norm continuous_const).measurableSet
    have hm_x : Measurable (fun x : Z 4 2 => σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k}) := by
      have hrew : (fun x : Z 4 2 => σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k}) =
          fun x : Z 4 2 => ∫⁻ y, S2.indicator (fun _ => (1 : ℝ≥0∞)) (x, y) ∂σ := by
        ext x
        have heq1 : ∀ y, S2.indicator (fun _ => (1 : ℝ≥0∞)) (x, y) =
            ({y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k}).indicator (fun _ => (1 : ℝ≥0∞)) y := fun y => by
          by_cases h : ‖proj4 A (y - x)‖ ≤ rk k <;> simp [S2, h]
        simp_rw [heq1]
        have hm : MeasurableSet {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k} :=
          (isClosed_le ((continuous_proj4 A).comp (continuous_id.sub continuous_const)).norm continuous_const).measurableSet
        rw [lintegral_indicator hm, setLIntegral_one]
      rw [hrew]
      exact Measurable.lintegral_prod_right' (measurable_const.indicator hS2_meas)
    exact measurableSet_le hm_x measurable_const
  -- For each `A ∈ box 2 4 1`, apply Stage 2 (`e4_vol4_inv_moment`) to `ν_A = (σ.restrict (G A)).map (proj4 A)`
  have hA_bound : ∀ A ∈ box 2 4 1,
      ∫⁻ x in G A, ∫⁻ q,
        ({q : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2) |
          q.1.1 ∈ G A ∧ q.1.2 ∈ G A ∧ q.2.1 ∈ G A ∧ q.2.2 ∈ G A}).indicator
          (fun q => invPow 0.994 (vol4E4 (proj4 A x) ((proj4 A q.1.1, proj4 A q.1.2), (proj4 A q.2.1, proj4 A q.2.2)))) q
        ∂((σ.prod σ).prod (σ.prod σ)) ∂σ ≤
      ENNReal.ofReal (C4 * (σ univ).toReal) := by
    intro A hA
    have hGA_meas : MeasurableSet (G A) := hGA_meas_all A
    set σ_A : Measure (Z 4 2) := σ.restrict (G A)
    set ν_A : Measure (E 4) := σ_A.map (proj4 A)
    have : IsFiniteMeasure σ_A := inferInstance
    have : IsFiniteMeasure ν_A := Measure.isFiniteMeasure_map σ_A (proj4 A)
    have hsupp_A : ν_A (Metric.closedBall (0 : E 4) (4 * R))ᶜ = 0 := by
      rw [Measure.map_apply (continuous_proj4 A).measurable measurableSet_closedBall.compl,
        Measure.restrict_apply ((continuous_proj4 A).measurable measurableSet_closedBall.compl)]
      refine measure_mono_null ?_ hsupp
      intro z ⟨hz1, _⟩ hzR
      apply hz1
      rw [Metric.mem_closedBall, dist_zero_right] at hzR ⊢
      exact (norm_proj4_box_le hA z).trans (by linarith)
    have hbb_A : HasBallBoundE ν_A 3.4975 K4 := by
      intro z r hr hr1
      rw [Measure.map_apply (continuous_proj4 A).measurable measurableSet_closedBall,
        Measure.restrict_apply ((continuous_proj4 A).measurable measurableSet_closedBall)]
      rcases (proj4 A ⁻¹' Metric.closedBall z r ∩ G A).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀_ball, hx₀_G⟩
      · rw [hemp, measure_empty]; exact zero_le
      · have hex_k : ∃ k : ℕ, rk (k + 1) < 2 * r := by
          have ht : Tendsto (fun k : ℕ => rk (k + 1)) atTop (nhds 0) := by
            have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
              (tendsto_add_atTop_nat 1)
            simpa [rk] using this.const_mul 2
          exact ((tendsto_order.mp ht).2 (2 * r) (by positivity)).exists
        set k := Nat.find hex_k
        have h2r_le : 2 * r ≤ rk k := by
          by_cases hk0 : k = 0
          · simpa [rk, hk0] using (by linarith : 2 * r ≤ 2)
          · have hprev := Nat.find_min hex_k (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
            push Not at hprev
            have hk_eq : Nat.find hex_k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
            rwa [hk_eq] at hprev
        have hrk_lt : rk k < 4 * r := by
          have hspec : rk (k + 1) < 2 * r := Nat.find_spec hex_k
          have heq : rk (k + 1) = rk k / 2 := by dsimp only [rk]; rw [pow_succ]; ring
          linarith
        have hsub : proj4 A ⁻¹' Metric.closedBall z r ∩ G A ⊆
            {y : Z 4 2 | ‖proj4 A (y - x₀)‖ ≤ rk k} := by
          intro y ⟨hy_ball, _⟩
          rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hy_ball hx₀_ball
          rw [mem_ofPred_eq, proj4_sub]
          calc ‖proj4 A y - proj4 A x₀‖
              ≤ ‖proj4 A y - z‖ + ‖z - proj4 A x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ z _
            _ = ‖proj4 A y - z‖ + ‖proj4 A x₀ - z‖ := by rw [norm_sub_rev z]
            _ ≤ 2 * r := by linarith
            _ ≤ rk k := h2r_le
        calc σ (proj4 A ⁻¹' Metric.closedBall z r ∩ G A)
            ≤ σ {y : Z 4 2 | ‖proj4 A (y - x₀)‖ ≤ rk k} := measure_mono hsub
          _ ≤ ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ)) := hx₀_G k
          _ ≤ ENNReal.ofReal (K4 * r ^ (3.4975 : ℝ)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hpow : (rk k) ^ (3.4975 : ℝ) ≤ (4 * r) ^ (3.4975 : ℝ) :=
                Real.rpow_le_rpow (by dsimp only [rk]; positivity) hrk_lt.le (by norm_num)
              rw [Real.mul_rpow (by norm_num) hr.le] at hpow
              dsimp only [K4]
              calc K0 * (rk k) ^ (3.4975 : ℝ) ≤ K0 * ((4 : ℝ) ^ (3.4975 : ℝ) * r ^ (3.4975 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hpow hK0_pos.le
                _ = (4 : ℝ) ^ (3.4975 : ℝ) * K0 * r ^ (3.4975 : ℝ) := by ring
    -- Push forward the 5-fold integral to `ν_A`
    have hpush5 : ∫⁻ x in G A, ∫⁻ q,
        ({q : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2) |
          q.1.1 ∈ G A ∧ q.1.2 ∈ G A ∧ q.2.1 ∈ G A ∧ q.2.2 ∈ G A}).indicator
          (fun q => invPow 0.994 (vol4E4 (proj4 A x) ((proj4 A q.1.1, proj4 A q.1.2), (proj4 A q.2.1, proj4 A q.2.2)))) q
        ∂((σ.prod σ).prod (σ.prod σ)) ∂σ =
        ∫⁻ x', ∫⁻ q', invPow 0.994 (vol4E4 x' q') ∂((ν_A.prod ν_A).prod (ν_A.prod ν_A)) ∂ν_A := by
      let f4 : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2) → (E 4 × E 4) × (E 4 × E 4) := fun q =>
        ((proj4 A q.1.1, proj4 A q.1.2), (proj4 A q.2.1, proj4 A q.2.2))
      have hf4_meas : Measurable f4 :=
        (((continuous_proj4 A).comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_proj4 A).comp (continuous_snd.comp continuous_fst))).prodMk
          (((continuous_proj4 A).comp (continuous_fst.comp continuous_snd)).prodMk
            ((continuous_proj4 A).comp (continuous_snd.comp continuous_snd))) |>.measurable
      have hprod_map : ((ν_A.prod ν_A).prod (ν_A.prod ν_A)) =
          ((σ_A.prod σ_A).prod (σ_A.prod σ_A)).map f4 := by
        have h2 : ν_A.prod ν_A = (σ_A.prod σ_A).map (Prod.map (proj4 A) (proj4 A)) :=
          Measure.map_prod_map σ_A σ_A (continuous_proj4 A).measurable (continuous_proj4 A).measurable
        rw [h2, Measure.map_prod_map (σ_A.prod σ_A) (σ_A.prod σ_A)
          ((continuous_proj4 A).measurable.prodMap (continuous_proj4 A).measurable)
          ((continuous_proj4 A).measurable.prodMap (continuous_proj4 A).measurable)]
        rfl
      have hprod_rest : ((σ_A.prod σ_A).prod (σ_A.prod σ_A)) =
          ((σ.prod σ).prod (σ.prod σ)).restrict
            {q : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2) |
              q.1.1 ∈ G A ∧ q.1.2 ∈ G A ∧ q.2.1 ∈ G A ∧ q.2.2 ∈ G A} := by
        have h1 : σ_A.prod σ_A = (σ.prod σ).restrict (G A ×ˢ G A) :=
          Measure.prod_restrict (G A) (G A)
        rw [h1, Measure.prod_restrict (G A ×ˢ G A) (G A ×ˢ G A)]
        congr 1; ext q; simp [and_assoc]
      have hG4_meas : MeasurableSet {q : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2) |
          q.1.1 ∈ G A ∧ q.1.2 ∈ G A ∧ q.2.1 ∈ G A ∧ q.2.2 ∈ G A} := by
        have heq : {q : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2) |
            q.1.1 ∈ G A ∧ q.1.2 ∈ G A ∧ q.2.1 ∈ G A ∧ q.2.2 ∈ G A} =
            (G A ×ˢ G A) ×ˢ (G A ×ˢ G A) := by ext q; simp [and_assoc]
        rw [heq]
        exact (hGA_meas.prod hGA_meas).prod (hGA_meas.prod hGA_meas)
      have hm_outer : Measurable (fun x' : E 4 =>
          ∫⁻ q', invPow 0.994 (vol4E4 x' q') ∂((ν_A.prod ν_A).prod (ν_A.prod ν_A))) :=
        Measurable.lintegral_prod_right' ((measurable_invPow 0.994).comp continuous_vol4E4.measurable)
      rw [lintegral_map hm_outer (continuous_proj4 A).measurable]
      refine setLIntegral_congr_fun hGA_meas fun x _ => ?_
      have hcont_q : Continuous (fun q' : (E 4 × E 4) × (E 4 × E 4) => vol4E4 (proj4 A x) q') := by
        unfold vol4E4
        refine (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)).abs
        fin_cases i
        · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_fst.comp continuous_fst).sub continuous_const)
        · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_snd.comp continuous_fst).sub continuous_const)
        · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_fst.comp continuous_snd).sub continuous_const)
        · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_snd.comp continuous_snd).sub continuous_const)
      have hmq : Measurable (fun q' : (E 4 × E 4) × (E 4 × E 4) => invPow 0.994 (vol4E4 (proj4 A x) q')) :=
        (measurable_invPow 0.994).comp hcont_q.measurable
      rw [hprod_map, lintegral_map hmq hf4_meas, hprod_rest, ← lintegral_indicator hG4_meas]
    have hν_univ : (ν_A univ).toReal ≤ (σ univ).toReal := by
      have h1 : ν_A univ ≤ σ univ := by
        rw [Measure.map_apply (continuous_proj4 A).measurable MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ]
        exact measure_mono (subset_univ _)
      exact ENNReal.toReal_mono (measure_lt_top σ univ).ne h1
    rw [hpush5]
    exact (hC4 ν_A hsupp_A hbb_A).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hν_univ hC4_pos.le))
  -- Combine via Tonelli over `A ~ μBox`, `(x, q) ~ σ × σ⁴`
  have : BorelSpace (Z 4 2 × Z 4 2) := inferInstance
  have : BorelSpace ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) := inferInstance
  have : BorelSpace (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2))) := inferInstance
  have : BorelSpace (Mat 2 4 × (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)))) := inferInstance
  have hbox_meas : MeasurableSet (box 2 4 1) := by
    have heq : box 2 4 1 = ⋂ i : Fin 4, ⋂ j : Fin 2, {A : Mat 2 4 | |A i j| ≤ 1} := by
      ext A; simp [box]
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (isClosed_le (continuous_abs.comp ((continuous_apply j).comp (continuous_apply i))) continuous_const).measurableSet
  have hae_box_all : ∀ᵐ A ∂μBox, A ∈ box 2 4 1 := by
    unfold μBox
    rw [ae_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change (ENNReal.ofReal 256)⁻¹ * (volume.restrict (box 2 4 1)) (box 2 4 1)ᶜ = 0
    rw [Measure.restrict_apply hbox_meas.compl, compl_inter_self, measure_empty, mul_zero]
  set σ4 : Measure ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) := (σ.prod σ).prod (σ.prod σ)
  let GoodAll : Set (Mat 2 4 × (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)))) :=
    {w | w.2.1 ∈ G w.1 ∧ w.2.2.1.1 ∈ G w.1 ∧ w.2.2.1.2 ∈ G w.1 ∧
      w.2.2.2.1 ∈ G w.1 ∧ w.2.2.2.2 ∈ G w.1}
  have hGoodAll_meas : MeasurableSet GoodAll := by
    let P_set : Set (Mat 2 4 × Z 4 2) := {p | p.2 ∈ G p.1}
    have hP_meas : MeasurableSet P_set := hG_joint_meas
    have h0 : MeasurableSet ((fun w : Mat 2 4 × (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2))) => (w.1, w.2.1)) ⁻¹' P_set) :=
      hP_meas.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h1 : MeasurableSet ((fun w : Mat 2 4 × (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2))) => (w.1, w.2.2.1.1)) ⁻¹' P_set) :=
      hP_meas.preimage (measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    have h2 : MeasurableSet ((fun w : Mat 2 4 × (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2))) => (w.1, w.2.2.1.2)) ⁻¹' P_set) :=
      hP_meas.preimage (measurable_fst.prodMk (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    have h3 : MeasurableSet ((fun w : Mat 2 4 × (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2))) => (w.1, w.2.2.2.1)) ⁻¹' P_set) :=
      hP_meas.preimage (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have h4 : MeasurableSet ((fun w : Mat 2 4 × (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2))) => (w.1, w.2.2.2.2)) ⁻¹' P_set) :=
      hP_meas.preimage (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    exact h0.inter (h1.inter (h2.inter (h3.inter h4)))
  have hvol4_cont : Continuous (fun p : Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) => vol4 p.1 p.2) := by
    unfold vol4
    refine Real.continuous_sqrt.comp (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_))
    have hedge_c : ∀ k : Fin 4, Continuous (fun p : Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) =>
        edge4 p.1 p.2 k) := fun k => by
      fin_cases k
      · exact (glue 4 2).continuous.comp ((continuous_fst.comp (continuous_fst.comp continuous_snd)).sub continuous_fst)
      · exact (glue 4 2).continuous.comp ((continuous_snd.comp (continuous_fst.comp continuous_snd)).sub continuous_fst)
      · exact (glue 4 2).continuous.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_fst)
      · exact (glue 4 2).continuous.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_fst)
    exact (hedge_c i).inner (hedge_c j)
  have hmain_inv : ∫⁻ x, ∫⁻ q, invPow 0.994 (vol4 x q) ∂σ4 ∂σ ≤
      ENNReal.ofReal (C * (σ univ).toReal) := by
    have h1 : ENNReal.ofReal (1 / 2) * ∫⁻ x, ∫⁻ q, invPow 0.994 (vol4 x q) ∂σ4 ∂σ ≤
        ENNReal.ofReal (L ^ (0.994 : ℝ) * C4 * (σ univ).toReal) := by
      have hm_vol4 : Measurable (fun p : Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) =>
          invPow 0.994 (vol4 p.1 p.2)) := (measurable_invPow 0.994).comp hvol4_cont.measurable
      have hpack : ∫⁻ x, ∫⁻ q, invPow 0.994 (vol4 x q) ∂σ4 ∂σ =
          ∫⁻ p, invPow 0.994 (vol4 p.1 p.2) ∂(σ.prod σ4) :=
        (lintegral_prod _ hm_vol4.aemeasurable).symm
      rw [hpack, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hstep_p : ∀ p : Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)),
          ENNReal.ofReal (1 / 2) * invPow 0.994 (vol4 p.1 p.2) ≤
          ENNReal.ofReal (L ^ (0.994 : ℝ)) *
            ∫⁻ A, GoodAll.indicator (fun w => invPow 0.994
              (vol4E4 (proj4 w.1 w.2.1)
                ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2))))
              (A, p) ∂μBox := by
        intro p
        have hsec_meas : MeasurableSet {A : Mat 2 4 | (A, p) ∈ GoodAll} := by
          have hsec1 : ∀ x : Z 4 2, MeasurableSet {A : Mat 2 4 | x ∈ G A} := fun x => by
            have heq : {A : Mat 2 4 | x ∈ G A} =
                ⋂ k : ℕ, {A : Mat 2 4 | σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k} ≤
                  ENNReal.ofReal (K0 * (rk k) ^ (3.4975 : ℝ))} := by ext A; simp [G]
            rw [heq]
            refine MeasurableSet.iInter fun k => ?_
            let S2 : Set (Mat 2 4 × Z 4 2) := {q | ‖proj4 q.1 (q.2 - x)‖ ≤ rk k}
            have hS2_meas : MeasurableSet S2 :=
              (isClosed_le (continuous_proj4_joint.comp
                (continuous_fst.prodMk (continuous_snd.sub continuous_const))).norm continuous_const).measurableSet
            have hm_A : Measurable (fun A : Mat 2 4 => σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k}) := by
              have hrew : (fun A : Mat 2 4 => σ {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k}) =
                  fun A : Mat 2 4 => ∫⁻ y, S2.indicator (fun _ => (1 : ℝ≥0∞)) (A, y) ∂σ := by
                ext A
                have heq1 : ∀ y, S2.indicator (fun _ => (1 : ℝ≥0∞)) (A, y) =
                    ({y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k}).indicator (fun _ => (1 : ℝ≥0∞)) y := fun y => by
                  by_cases h : ‖proj4 A (y - x)‖ ≤ rk k <;> simp [S2, h]
                simp_rw [heq1]
                have hm : MeasurableSet {y : Z 4 2 | ‖proj4 A (y - x)‖ ≤ rk k} :=
                  (isClosed_le ((continuous_proj4 A).comp (continuous_id.sub continuous_const)).norm continuous_const).measurableSet
                rw [lintegral_indicator hm, setLIntegral_one]
              rw [hrew]
              exact Measurable.lintegral_prod_right' (measurable_const.indicator hS2_meas)
            exact measurableSet_le hm_A measurable_const
          exact (hsec1 p.1).inter ((hsec1 p.2.1.1).inter ((hsec1 p.2.1.2).inter ((hsec1 p.2.2.1).inter (hsec1 p.2.2.2))))
        calc ENNReal.ofReal (1 / 2) * invPow 0.994 (vol4 p.1 p.2)
            ≤ μBox {A : Mat 2 4 | (A, p) ∈ GoodAll} * invPow 0.994 (vol4 p.1 p.2) := by
              gcongr; exact hsurv5 p.1 p.2
          _ = ∫⁻ A, GoodAll.indicator (fun _ => invPow 0.994 (vol4 p.1 p.2)) (A, p) ∂μBox := by
              have heq : ∀ A, GoodAll.indicator (fun _ => invPow 0.994 (vol4 p.1 p.2)) (A, p) =
                  ({A : Mat 2 4 | (A, p) ∈ GoodAll}).indicator (fun _ => invPow 0.994 (vol4 p.1 p.2)) A :=
                fun A => by by_cases h : (A, p) ∈ GoodAll <;> simp [h]
              simp_rw [heq]
              rw [lintegral_indicator hsec_meas, setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ A, ENNReal.ofReal (L ^ (0.994 : ℝ)) *
                GoodAll.indicator (fun w => invPow 0.994
                  (vol4E4 (proj4 w.1 w.2.1)
                    ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2))))
                  (A, p) ∂μBox := by
              refine lintegral_mono_ae (hae_box_all.mono fun A hA => ?_)
              by_cases hG : (A, p) ∈ GoodAll
              · simp only [Set.indicator_of_mem hG]
                have hcontr : vol4E4 (proj4 A p.1)
                    ((proj4 A p.2.1.1, proj4 A p.2.1.2), (proj4 A p.2.2.1, proj4 A p.2.2.2)) ≤
                    L * vol4 p.1 p.2 := vol4E4_proj4_le hA p.1 p.2
                have hinvL : invPow 0.994 (L * vol4 p.1 p.2) ≤
                    invPow 0.994 (vol4E4 (proj4 A p.1)
                      ((proj4 A p.2.1.1, proj4 A p.2.1.2), (proj4 A p.2.2.1, proj4 A p.2.2.2))) :=
                  invPow_antitone (by norm_num) hcontr
                rw [invPow_mul (by positivity : (0 : ℝ) ≤ L) (show 0 ≤ vol4 p.1 p.2 from Real.sqrt_nonneg _),
                  invPow_of_pos (by positivity : (0 : ℝ) < L)] at hinvL
                have hmulL : ENNReal.ofReal (L ^ (0.994 : ℝ)) * ENNReal.ofReal (L ^ (-(0.994 : ℝ))) = 1 := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity : (0 : ℝ) < L),
                    add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
                calc invPow 0.994 (vol4 p.1 p.2)
                    = ENNReal.ofReal (L ^ (0.994 : ℝ)) *
                        (ENNReal.ofReal (L ^ (-(0.994 : ℝ))) * invPow 0.994 (vol4 p.1 p.2)) := by
                      rw [← mul_assoc, hmulL, one_mul]
                  _ ≤ ENNReal.ofReal (L ^ (0.994 : ℝ)) *
                        invPow 0.994 (vol4E4 (proj4 A p.1)
                          ((proj4 A p.2.1.1, proj4 A p.2.1.2), (proj4 A p.2.2.1, proj4 A p.2.2.2))) := by gcongr
              · simp [Set.indicator_of_notMem hG]
          _ = ENNReal.ofReal (L ^ (0.994 : ℝ)) *
                ∫⁻ A, GoodAll.indicator (fun w => invPow 0.994
                  (vol4E4 (proj4 w.1 w.2.1)
                    ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2))))
                  (A, p) ∂μBox :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have hm_joint : Measurable (fun w : Mat 2 4 × (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2))) =>
          GoodAll.indicator (fun w => invPow 0.994
            (vol4E4 (proj4 w.1 w.2.1)
              ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2)))) w) := by
        refine Measurable.indicator ?_ hGoodAll_meas
        refine (measurable_invPow 0.994).comp ?_
        unfold vol4E4
        refine (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)).abs.measurable
        have hp_c : ∀ f : (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2))) → Z 4 2, Continuous f →
            Continuous (fun w : Mat 2 4 × (Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2))) =>
              proj4 w.1 (f w.2)) := fun f hf =>
          continuous_proj4_joint.comp (continuous_fst.prodMk (hf.comp continuous_snd))
        have hx_c := hp_c Prod.fst continuous_fst
        fin_cases i
        · exact (PiLp.continuous_apply 2 _ j).comp ((hp_c (fun p => p.2.1.1) (continuous_fst.comp (continuous_fst.comp continuous_snd))).sub hx_c)
        · exact (PiLp.continuous_apply 2 _ j).comp ((hp_c (fun p => p.2.1.2) (continuous_snd.comp (continuous_fst.comp continuous_snd))).sub hx_c)
        · exact (PiLp.continuous_apply 2 _ j).comp ((hp_c (fun p => p.2.2.1) (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub hx_c)
        · exact (PiLp.continuous_apply 2 _ j).comp ((hp_c (fun p => p.2.2.2) (continuous_snd.comp (continuous_snd.comp continuous_snd))).sub hx_c)
      calc ∫⁻ p, ENNReal.ofReal (1 / 2) * invPow 0.994 (vol4 p.1 p.2) ∂(σ.prod σ4)
          ≤ ∫⁻ p, (ENNReal.ofReal (L ^ (0.994 : ℝ)) *
              ∫⁻ A, GoodAll.indicator (fun w => invPow 0.994
                (vol4E4 (proj4 w.1 w.2.1)
                  ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2))))
                (A, p) ∂μBox) ∂(σ.prod σ4) := lintegral_mono hstep_p
        _ = ENNReal.ofReal (L ^ (0.994 : ℝ)) *
              ∫⁻ p, ∫⁻ A, GoodAll.indicator (fun w => invPow 0.994
                (vol4E4 (proj4 w.1 w.2.1)
                  ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2))))
                (A, p) ∂μBox ∂(σ.prod σ4) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (L ^ (0.994 : ℝ)) *
              ∫⁻ A, ∫⁻ p, GoodAll.indicator (fun w => invPow 0.994
                (vol4E4 (proj4 w.1 w.2.1)
                  ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2))))
                (A, p) ∂(σ.prod σ4) ∂μBox := by
            congr 1
            exact lintegral_lintegral_swap (hm_joint.comp measurable_swap).aemeasurable
        _ ≤ ENNReal.ofReal (L ^ (0.994 : ℝ)) * ∫⁻ _A, ENNReal.ofReal (C4 * (σ univ).toReal) ∂μBox := by
            refine mul_le_mul_of_nonneg_left (lintegral_mono_ae (hae_box_all.mono fun A hA => ?_)) zero_le
            have hGA_meas : MeasurableSet (G A) := hGA_meas_all A
            have hGA5_meas : MeasurableSet {p : Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) | (A, p) ∈ GoodAll} := by
              have heq : {p : Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) | (A, p) ∈ GoodAll} =
                  G A ×ˢ ((G A ×ˢ G A) ×ˢ (G A ×ˢ G A)) := by
                ext p; simp [GoodAll, and_assoc]
              rw [heq]
              exact hGA_meas.prod ((hGA_meas.prod hGA_meas).prod (hGA_meas.prod hGA_meas))
            have hm_A : Measurable (fun p : Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) =>
                GoodAll.indicator (fun w => invPow 0.994
                  (vol4E4 (proj4 w.1 w.2.1)
                    ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2))))
                  (A, p)) := by
              have hrew : (fun p : Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) =>
                  GoodAll.indicator (fun w => invPow 0.994
                    (vol4E4 (proj4 w.1 w.2.1)
                      ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2))))
                    (A, p)) =
                  Set.indicator {p : Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) | (A, p) ∈ GoodAll}
                    (fun p => invPow 0.994
                      (vol4E4 (proj4 A p.1)
                        ((proj4 A p.2.1.1, proj4 A p.2.1.2), (proj4 A p.2.2.1, proj4 A p.2.2.2)))) := by
                ext p; by_cases h : (A, p) ∈ GoodAll <;> simp [h]
              rw [hrew]
              refine Measurable.indicator ?_ hGA5_meas
              refine (measurable_invPow 0.994).comp ?_
              unfold vol4E4
              refine (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)).abs.measurable
              have hx_c : Continuous (fun p : Z 4 2 × ((Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)) => proj4 A p.1) :=
                (continuous_proj4 A).comp continuous_fst
              fin_cases i
              · exact (PiLp.continuous_apply 2 _ j).comp (((continuous_proj4 A).comp (continuous_fst.comp (continuous_fst.comp continuous_snd))).sub hx_c)
              · exact (PiLp.continuous_apply 2 _ j).comp (((continuous_proj4 A).comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).sub hx_c)
              · exact (PiLp.continuous_apply 2 _ j).comp (((continuous_proj4 A).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub hx_c)
              · exact (PiLp.continuous_apply 2 _ j).comp (((continuous_proj4 A).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).sub hx_c)
            rw [lintegral_prod _ hm_A.aemeasurable]
            have hunfold : (∫⁻ x, ∫⁻ q, GoodAll.indicator (fun w => invPow 0.994
                (vol4E4 (proj4 w.1 w.2.1)
                  ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2))))
                (A, (x, q)) ∂σ4 ∂σ) =
                ∫⁻ x in G A, ∫⁻ q,
                  ({q : (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2) |
                    q.1.1 ∈ G A ∧ q.1.2 ∈ G A ∧ q.2.1 ∈ G A ∧ q.2.2 ∈ G A}).indicator
                    (fun q => invPow 0.994 (vol4E4 (proj4 A x) ((proj4 A q.1.1, proj4 A q.1.2), (proj4 A q.2.1, proj4 A q.2.2)))) q
                  ∂σ4 ∂σ := by
              rw [← lintegral_indicator hGA_meas]
              refine lintegral_congr fun x => ?_
              by_cases hx : x ∈ G A
              · rw [Set.indicator_of_mem hx]
                refine lintegral_congr fun q => ?_
                by_cases hq : q.1.1 ∈ G A ∧ q.1.2 ∈ G A ∧ q.2.1 ∈ G A ∧ q.2.2 ∈ G A
                · simp [GoodAll, hx, hq]
                · simp [GoodAll, hx, hq]
              · rw [Set.indicator_of_notMem hx]
                have hzero : ∀ q, GoodAll.indicator (fun w => invPow 0.994
                    (vol4E4 (proj4 w.1 w.2.1)
                      ((proj4 w.1 w.2.2.1.1, proj4 w.1 w.2.2.1.2), (proj4 w.1 w.2.2.2.1, proj4 w.1 w.2.2.2.2))))
                    (A, (x, q)) = 0 := fun q => by simp [GoodAll, hx]
                simp [hzero]
            rw [hunfold]
            exact hA_bound A hA
        _ = ENNReal.ofReal (L ^ (0.994 : ℝ) * C4 * (σ univ).toReal) := by
            rw [lintegral_const, measure_univ (μ := μBox), mul_one, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hmul2 : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    calc ∫⁻ x, ∫⁻ q, invPow 0.994 (vol4 x q) ∂σ4 ∂σ
        = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * ∫⁻ x, ∫⁻ q, invPow 0.994 (vol4 x q) ∂σ4 ∂σ) := by
          rw [← mul_assoc, hmul2, one_mul]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (L ^ (0.994 : ℝ) * C4 * (σ univ).toReal) := by gcongr
      _ = ENNReal.ofReal (C * (σ univ).toReal) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; dsimp only [C]; ring
  calc ∫⁻ x, ∫⁻ q, ENNReal.ofReal ((max (vol4 x q) (r0 ^ 4)) ^ (-(0.994 : ℝ))) ∂σ4 ∂σ
      ≤ ∫⁻ x, ∫⁻ q, invPow 0.994 (vol4 x q) ∂σ4 ∂σ :=
        lintegral_mono fun x => lintegral_mono fun q => ofReal_max_rpow_le_invPow (by norm_num)
    _ ≤ ENNReal.ofReal (C * (σ univ).toReal) := hmain_inv

end CodimTwo.Kakeya
