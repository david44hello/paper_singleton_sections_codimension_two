-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Selection
public import KPlaneVisibility.Pairing
public import KPlaneVisibility.Comparison
public import KPlaneVisibility.Stratum

/-!
# The bound for sets of given box dimension

The two comparisons of the pairing in Section 3.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-! ### Numerical lemmas -/

private lemma bx_pos (i : ℕ) (x : ℝ) : 0 < (2 : ℝ) ^ (-(i : ℝ) * x) :=
  Real.rpow_pos_of_pos two_pos _

private lemma bx_mul (i : ℕ) (x y : ℝ) :
    (2 : ℝ) ^ (-(i : ℝ) * x) * (2 : ℝ) ^ (-(i : ℝ) * y) = (2 : ℝ) ^ (-(i : ℝ) * (x + y)) := by
  rw [← Real.rpow_add two_pos, mul_add]

private lemma bx_inv (i : ℕ) : (2 : ℝ)⁻¹ ^ i = (2 : ℝ) ^ (-(i : ℝ)) := by
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]

private lemma bx_inv_rpow (i : ℕ) (x : ℝ) :
    ((2 : ℝ)⁻¹ ^ i) ^ x = (2 : ℝ) ^ (-(i : ℝ) * x) := by
  rw [bx_inv, ← Real.rpow_mul two_pos.le]

private lemma bx_nat (i m : ℕ) : (2 : ℝ) ^ (i * m) = (2 : ℝ) ^ (-(i : ℝ) * (-(m : ℝ))) := by
  have h : -(i : ℝ) * (-(m : ℝ)) = ((i * m : ℕ) : ℝ) := by push_cast; ring
  rw [h, Real.rpow_natCast]

private lemma bx_scale_pos (i : ℕ) : 0 < (2 : ℝ)⁻¹ ^ i := pow_pos (inv_pos.2 two_pos) i

private lemma bx_scale_le_one (i : ℕ) : (2 : ℝ)⁻¹ ^ i ≤ 1 :=
  pow_le_one₀ (inv_pos.2 two_pos).le (by norm_num)

/-- Cancel a common positive factor. -/
private lemma bx_cancel {a q g C P Q : ℝ} (ha : 0 < a) (hq : 0 < q) (h : a * q * g ≤ C * Q)
    (hQ : Q = P * q) : g ≤ C / a * P := by
  subst hQ
  have h1 : a * g ≤ C * P := by
    refine le_of_mul_le_mul_right ?_ hq
    calc a * g * q = a * q * g := by ring
      _ ≤ C * (P * q) := h
      _ = C * P * q := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

/-- A bound for large indices gives a bound for all indices. -/
private lemma bx_all {a p : ℕ → ℝ} (hp : ∀ i, 0 < p i) {j₀ : ℕ} {C : ℝ}
    (h : ∀ i, j₀ ≤ i → a i ≤ C * p i) : ∃ C', ∀ i, a i ≤ C' * p i := by
  have hnn : ∀ i ∈ Finset.range j₀, 0 ≤ |a i| / p i := fun i _ ↦
    div_nonneg (abs_nonneg _) (hp i).le
  refine ⟨|C| + ∑ i ∈ Finset.range j₀, |a i| / p i, fun i ↦ ?_⟩
  have hS := Finset.sum_nonneg hnn
  rcases le_or_gt j₀ i with hi | hi
  · refine (h i hi).trans (mul_le_mul_of_nonneg_right ?_ (hp i).le)
    linarith [le_abs_self C]
  · have h1 := Finset.single_le_sum hnn (Finset.mem_range.2 hi)
    have h2 : a i ≤ |a i| / p i * p i := by
      rw [div_mul_cancel₀ _ (hp i).ne']
      exact le_abs_self _
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (hp i).le)
    linarith [abs_nonneg C]

/-- Compare two geometric sequences. -/
private lemma bx_exponent {a C x y : ℝ} (ha : 0 < a)
    (h : ∀ i : ℕ, a * (2 : ℝ) ^ (-(i : ℝ) * x) ≤ C * (2 : ℝ) ^ (-(i : ℝ) * y)) : y ≤ x := by
  by_contra hxy
  have hxy' : 0 < y - x := by linarith [not_le.1 hxy]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / a)
    (Real.one_lt_rpow (one_lt_two : (1 : ℝ) < 2) hxy')
  have hp := bx_pos n y
  have h1 : (2 : ℝ) ^ (-(n : ℝ) * x) = ((2 : ℝ) ^ (y - x)) ^ n * (2 : ℝ) ^ (-(n : ℝ) * y) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    congr 1
    ring
  have h2 := h n
  rw [h1, ← mul_assoc] at h2
  have h3 := le_of_mul_le_mul_right h2 hp
  rw [div_lt_iff₀ ha] at hn
  linarith

/-- The bootstrap of the energy exponent. -/
private lemma bx_sup {m e ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) {P : ℝ → Prop} (h0 : P 0)
    (hstep : ∀ β, 0 ≤ β → β ≤ m → P β → β / 2 + e ≤ m ∧ (0 ≤ β / 2 + e → P (β / 2 + e))) :
    ∃ β, 0 ≤ β ∧ β ≤ m ∧ P β ∧ 2 * e - ε < β := by
  let B : Set ℝ := {β | 0 ≤ β ∧ β ≤ m ∧ P β}
  have hne : B.Nonempty := ⟨0, le_rfl, hm, h0⟩
  have hbd : BddAbove B := ⟨m, fun β hβ ↦ hβ.2.1⟩
  have hS0 : 0 ≤ sSup B := le_csSup hbd ⟨le_rfl, hm, h0⟩
  have h1 : ∀ β ∈ B, β ≤ 2 * (sSup B - e) := by
    intro β hβ
    obtain ⟨h2, h3⟩ := hstep β hβ.1 hβ.2.1 hβ.2.2
    rcases le_or_gt 0 (β / 2 + e) with h4 | h4
    · have h5 : β / 2 + e ≤ sSup B := le_csSup hbd ⟨h4, h2, h3 h4⟩
      linarith
    · linarith
  have h2 : sSup B ≤ 2 * (sSup B - e) := csSup_le hne h1
  have h3 : 2 * e - ε < sSup B := by linarith
  obtain ⟨β, hβ, h4⟩ := exists_lt_of_lt_csSup hne h3
  exact ⟨β, hβ.1, hβ.2.1, hβ.2.2, h4⟩

/-- A doubling function that is bounded at dyadic scales is bounded at all scales. -/
private lemma bx_dyadic {G : ℝ → ℝ} {m : ℕ}
    (hd : ∀ t T : ℝ, 0 < t → t ≤ T → G T ≤ (T / t) ^ (m : ℝ) * G t) {β C : ℝ} (hβ : 0 ≤ β)
    (h : ∀ i : ℕ, G ((2 : ℝ)⁻¹ ^ i) ≤ C * (2 : ℝ) ^ (-(i : ℝ) * β)) :
    ∃ C' : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → G t ≤ C' * t ^ β := by
  refine ⟨(2 : ℝ) ^ (m : ℝ) * |C|, fun t ht ht1 ↦ ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one ht ht1
    (inv_pos.2 two_pos : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hs := bx_scale_pos (n + 1)
  have hb := h (n + 1)
  rw [← bx_inv_rpow] at hb
  have hsucc : (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n * 2⁻¹ := pow_succ _ _
  generalize (2 : ℝ)⁻¹ ^ (n + 1) = u at hn1 hs hb hsucc
  have hq : t / u ≤ 2 := by
    rw [div_le_iff₀ hs]
    linarith
  have hq0 : 0 ≤ t / u := (div_pos ht hs).le
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : u ^ β ≤ t ^ β := Real.rpow_le_rpow hs.le hn1.le hβ
  have h2 : (t / u) ^ (m : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow hq0 hq hm0
  have h3 : 0 ≤ u ^ β := Real.rpow_nonneg hs.le β
  have h4 : 0 ≤ (t / u) ^ (m : ℝ) := Real.rpow_nonneg hq0 _
  have h5 : G u ≤ |C| * t ^ β :=
    (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) h3)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
  have h6 : 0 ≤ |C| * t ^ β := mul_nonneg (abs_nonneg C) (h3.trans h1)
  calc G t ≤ (t / u) ^ (m : ℝ) * G u := hd u t hs hn1.le
    _ ≤ (t / u) ^ (m : ℝ) * (|C| * t ^ β) := mul_le_mul_of_nonneg_left h5 h4
    _ ≤ (2 : ℝ) ^ (m : ℝ) * (|C| * t ^ β) := mul_le_mul_of_nonneg_right h2 h6
    _ = (2 : ℝ) ^ (m : ℝ) * |C| * t ^ β := by ring

/-! ### Auxiliary facts on measures -/

private lemma bx_null {α : Type*} [MeasurableSpace α] {τ σ : Measure α} (h : τ ≤ σ) {S : Set α}
    (hS : σ S = 0) : τ S = 0 :=
  nonpos_iff_eq_zero.1 ((h S).trans hS.le)

private lemma bx_real_mono {α : Type*} [MeasurableSpace α] {τ σ : Measure α} [IsFiniteMeasure σ]
    (h : τ ≤ σ) (S : Set α) : τ.real S ≤ σ.real S := by
  simp only [measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top σ S) (h S)

private lemma bx_real_restrict_univ {α : Type*} [MeasurableSpace α] (σ : Measure α) (W : Set α) :
    (σ.restrict W).real univ = σ.real W := by
  simp only [measureReal_def, Measure.restrict_apply_univ]

private lemma bx_eq_zero {α : Type*} [MeasurableSpace α] {σ : Measure α}
    (h : ∀ᵐ _z ∂σ, False) : σ = 0 :=
  ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h)

private lemma bx_measurable_PA (A : Mat k m) : Measurable (PA A) := by
  have hL : Continuous (Matrix.toEuclideanLin A) := LinearMap.continuous_of_finiteDimensional _
  have h : Continuous (PA A) := continuous_snd.sub (hL.comp continuous_fst)
  exact h.measurable

private lemma bx_measurable_cell (i : ℕ) :
    Measurable (cell i : Z k m → (Fin k → ℤ) × (Fin m → ℤ)) := by
  have h1 : ∀ a : Fin k, Measurable fun z : Z k m ↦ ⌊(2 : ℝ) ^ i * z.1 a⌋ := by
    intro a
    have hc : Continuous fun z : Z k m ↦ z.1 a := by
      first
        | fun_prop
        | exact (EuclideanSpace.proj a : E k →L[ℝ] ℝ).continuous.comp continuous_fst
    exact Int.measurable_floor.comp (hc.measurable.const_mul _)
  have h2 : ∀ a : Fin m, Measurable fun z : Z k m ↦ ⌊(2 : ℝ) ^ i * z.2 a⌋ := by
    intro a
    have hc : Continuous fun z : Z k m ↦ z.2 a := by
      first
        | fun_prop
        | exact (EuclideanSpace.proj a : E m →L[ℝ] ℝ).continuous.comp continuous_snd
    exact Int.measurable_floor.comp (hc.measurable.const_mul _)
  exact (measurable_pi_iff.2 h1).prodMk (measurable_pi_iff.2 h2)

private lemma bx_measurable_heavy (μ : Measure (Z k m)) (i : ℕ) (a : ℝ) :
    MeasurableSet {z : Z k m | a ≤ μ.real (cube i (cell i z))} := by
  have h1 : Measurable fun q : (Fin k → ℤ) × (Fin m → ℤ) ↦ μ.real (cube i q) :=
    measurable_of_countable _
  exact measurableSet_le measurable_const (h1.comp (bx_measurable_cell i))

private lemma bx_gE_le (t : ℝ) (ν : Measure (E m)) [IsFiniteMeasure ν] :
    gE t ν ν ≤ ν.real univ * ν.real univ := by
  have h1 : ∀ x : E m, ‖∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν‖ ≤ 1 * ν.real univ := by
    intro x
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
  have h2 := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun x : E m ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) (ae_of_all _ h1)
  rw [one_mul] at h2
  exact (Real.le_norm_self _).trans h2

private lemma bx_floor {i : ℕ} {x y : ℝ} (h : ⌊(2 : ℝ) ^ i * x⌋ = ⌊(2 : ℝ) ^ i * y⌋) :
    |x - y| ≤ (2 : ℝ)⁻¹ ^ i := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have hp : (0 : ℝ) < (2 : ℝ) ^ i := pow_pos two_pos i
  rw [← mul_sub, abs_mul, abs_of_pos hp] at h1
  rw [inv_pow, ← one_div, le_div_iff₀ hp]
  linarith

private lemma bx_norm {n : ℕ} (x : E n) {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |x i| ≤ a) :
    ‖x‖ ≤ n * a := by
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  refine le_of_sq_le_sq ?_ (mul_nonneg (Nat.cast_nonneg n) ha)
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 : ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, a ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have h2 : ∑ _i : Fin n, a ^ 2 = (n : ℝ) * a ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h2] at h1
  refine h1.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hn (sq_nonneg a)

private lemma bx_cube_mass (hk : 1 ≤ k) {σ : Measure (Z k m)} {s : ℝ} (hσ : Frost σ s 1) (i : ℕ)
    (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    σ.real (cube i q) ≤ ((k : ℝ) + m) ^ s * (2 : ℝ) ^ (-(i : ℝ) * s) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) < (k : ℝ) + m := by linarith
  have ha := bx_scale_pos i
  rcases (cube i q : Set (Z k m)).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h, measureReal_empty]
    exact mul_nonneg (Real.rpow_nonneg hn.le _) (bx_pos i s).le
  · have hr : 0 < ((k : ℝ) + m) * (2 : ℝ)⁻¹ ^ i := mul_pos hn ha
    have hsub : (cube i q : Set (Z k m)) ⊆
        Metric.closedBall z (((k : ℝ) + m) * (2 : ℝ)⁻¹ ^ i) := by
      intro w hw
      have hw' : cell i w = q := hw
      have hz' : cell i z = q := hz
      have hc : cell i w = cell i z := hw'.trans hz'.symm
      have h1 : ∀ a, |(w - z).1 a| ≤ (2 : ℝ)⁻¹ ^ i := by
        intro a
        have h3 : |w.1 a - z.1 a| ≤ (2 : ℝ)⁻¹ ^ i :=
          bx_floor (congrFun (congrArg Prod.fst hc) a)
        first
          | exact h3
          | simpa using h3
      have h2 : ∀ a, |(w - z).2 a| ≤ (2 : ℝ)⁻¹ ^ i := by
        intro a
        have h3 : |w.2 a - z.2 a| ≤ (2 : ℝ)⁻¹ ^ i :=
          bx_floor (congrFun (congrArg Prod.snd hc) a)
        first
          | exact h3
          | simpa using h3
      rw [Metric.mem_closedBall, dist_eq_norm, norm_prod_le_iff]
      exact ⟨(bx_norm _ ha.le h1).trans (mul_le_mul_of_nonneg_right (by linarith) ha.le),
        (bx_norm _ ha.le h2).trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)⟩
    have h := (measure_mono hsub).trans (hσ z _ hr)
    rw [measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg zero_le_one (Real.rpow_nonneg hr.le _)) h).trans_eq ?_
    rw [one_mul, Real.mul_rpow hn.le ha.le, bx_inv_rpow]

/-- A nonzero measure on `ℝᵏ × ℝᵐ` has ball exponent at most `k + m`. -/
private lemma bx_dim {μ : Measure (Z k m)} (h0 : μ ≠ 0) {d C : ℝ} (hμ : Frost μ d C) :
    d ≤ k + m := by
  by_contra hcon
  have hd : (k : ℝ) + m < d := not_le.1 hcon
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd0 : 0 < d := by linarith
  obtain ⟨C', hC', hCC'⟩ : ∃ C' : ℝ, 0 < C' ∧ C ≤ C' :=
    ⟨max C 1, lt_max_of_lt_right one_pos, le_max_left _ _⟩
  have hc0 : ENNReal.ofReal C' ≠ 0 := (ENNReal.ofReal_pos.2 hC').ne'
  have key : ∀ S : Set (Z k m), μ S ≤ ENNReal.ofReal C' * Metric.ediam S ^ d := by
    intro S
    rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
    · rw [hS, measure_empty]
      exact bot_le
    have hr : ∀ r : ℝ, 0 < r → Metric.ediam S ≤ ENNReal.ofReal r →
        μ S ≤ ENNReal.ofReal (C' * r ^ d) := by
      intro r hr hS
      have hsub : S ⊆ Metric.closedBall x r := fun y hy ↦ by
        rw [Metric.mem_closedBall, ← edist_le_ofReal hr.le]
        exact (Metric.edist_le_ediam_of_mem hy hx).trans hS
      exact ((measure_mono hsub).trans (hμ x r hr)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg hr.le _)))
    by_cases htop : Metric.ediam S = ⊤
    · rw [htop, ENNReal.top_rpow_of_pos hd0, ENNReal.mul_top hc0]
      exact le_top
    by_cases hz : Metric.ediam S = 0
    · rw [hz, ENNReal.zero_rpow_of_pos hd0, mul_zero]
      have h1 : Continuous fun r : ℝ ↦ ENNReal.ofReal (C' * r ^ d) :=
        ENNReal.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_rpow_const hd0.le))
      have h2 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C' * r ^ d)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (C' * (0 : ℝ) ^ d))) := (h1.tendsto 0).mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow hd0.ne', mul_zero, ENNReal.ofReal_zero] at h2
      refine ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun r hr' ↦ hr r hr' ?_)
      rw [hz]
      exact bot_le
    · have hp := ENNReal.toReal_pos hz htop
      have h := hr _ hp (ENNReal.ofReal_toReal htop).ge
      rwa [ENNReal.ofReal_mul hC'.le, ← ENNReal.ofReal_rpow_of_pos hp,
        ENNReal.ofReal_toReal htop] at h
  have hle : (ENNReal.ofReal C')⁻¹ • μ ≤ Measure.hausdorffMeasure d := by
    refine Measure.le_hausdorffMeasure d _ 1 one_pos fun S _ ↦ ?_
    rw [Measure.smul_apply, smul_eq_mul]
    calc (ENNReal.ofReal C')⁻¹ * μ S
        ≤ (ENNReal.ofReal C')⁻¹ * (ENNReal.ofReal C' * Metric.ediam S ^ d) :=
          mul_le_mul' le_rfl (key S)
      _ = Metric.ediam S ^ d := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
  have hz : (Measure.hausdorffMeasure d : Measure (Z k m)) univ = 0 := by
    obtain ⟨d', hd'⟩ : ∃ d' : ℝ≥0, (d' : ℝ) = d := ⟨d.toNNReal, Real.coe_toNNReal d hd0.le⟩
    have hfr : Module.finrank ℝ (Z k m) = k + m := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    have h5 : ((k + m : ℕ) : ℝ≥0) < d' := by
      rw [← NNReal.coe_lt_coe, hd']
      push_cast
      exact hd
    rw [← hd']
    apply hausdorffMeasure_of_dimH_lt
    rw [Real.dimH_univ_eq_finrank (Z k m), hfr]
    exact_mod_cast h5
  have h6 := bx_null hle hz
  rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h6
  rcases h6 with h6 | h6
  · exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top h6
  · exact h0 (Measure.measure_univ_eq_zero.1 h6)
/-! ### Reduction to bounded matrices and a measurable family of tests -/

private lemma bx_reduce {K : Set (Z k m)} {D : ℝ}
    (h : ¬ ∀ᵐ A : Mat k m, dimH (sing A K) ≤ ENNReal.ofReal ((m + D) / 2)) :
    ∃ b s : ℝ, (m + D) / 2 < s ∧
      ¬ ∀ᵐ A ∂(volume.restrict (box k m b)), dimH (sing A K) ≤ ENNReal.ofReal s := by
  by_contra hcon
  have hcon' : ∀ b s : ℝ, (m + D) / 2 < s →
      ∀ᵐ A ∂(volume.restrict (box k m b)), dimH (sing A K) ≤ ENNReal.ofReal s :=
    fun b s hs ↦ by_contra fun hn ↦ hcon ⟨b, s, hs, hn⟩
  apply h
  have hU : (⋃ N : ℕ, box k m (N : ℝ)) = univ := by
    refine eq_univ_of_forall fun A ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, ∑ j, |A i j|)
    refine mem_iUnion.2 ⟨N, fun i j ↦ ?_⟩
    have h1 : |A i j| ≤ ∑ j, |A i j| :=
      Finset.single_le_sum (f := fun j ↦ |A i j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j, |A i j| ≤ ∑ i, ∑ j, |A i j| :=
      Finset.single_le_sum (f := fun i ↦ ∑ j, |A i j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans (h2.trans hN)
  have hN : ∀ N : ℕ, ∀ᵐ A ∂(volume.restrict (box k m (N : ℝ))),
      dimH (sing A K) ≤ ENNReal.ofReal ((m + D) / 2) := by
    intro N
    have h1 := ae_all_iff.2 fun n : ℕ ↦ hcon' N ((m + D) / 2 + 1 / ((n : ℝ) + 1))
      (lt_add_of_pos_right _ (by positivity))
    have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((m + D) / 2 + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal ((m + D) / 2))) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add ((m + D) / 2)
      rw [add_zero] at h2
      exact ENNReal.tendsto_ofReal h2
    exact h1.mono fun A hA ↦ ge_of_tendsto' ht hA
  have h3 := (ae_restrict_iUnion_iff (μ := (volume : Measure (Mat k m)))
    (fun N : ℕ ↦ box k m (N : ℝ))
    (fun A ↦ dimH (sing A K) ≤ ENNReal.ofReal ((m + D) / 2))).2 hN
  rwa [hU, Measure.restrict_univ] at h3

private lemma bx_box_lt_top (k m : ℕ) (b : ℝ) : volume (box k m b) < ⊤ := by
  have h : IsCompact (Set.pi univ fun _ : Fin m ↦ Set.pi univ fun _ : Fin k ↦ Icc (-b) b) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h1 : (volume : Measure (Fin m → Fin k → ℝ)) (box k m b) ≤
      (volume : Measure (Fin m → Fin k → ℝ))
        (Set.pi univ fun _ : Fin m ↦ Set.pi univ fun _ : Fin k ↦ Icc (-b) b) :=
    measure_mono fun A hA i _ j _ ↦ abs_le.1 (hA i j)
  exact h1.trans_lt h.measure_lt_top

/-- The averaged measure, and the choice of one matrix from it. -/
private lemma bx_family {K : Set (Z k m)} (hK : IsCompact K) {s b : ℝ} (hs : 0 < s)
    (hbad : ¬ ∀ᵐ A ∂(volume.restrict (box k m b)), dimH (sing A K) ≤ ENNReal.ofReal s) :
    ∃ (σ : Mat k m → Measure (Z k m)) (μ₀ : Measure (Z k m)),
      IsFiniteMeasure μ₀ ∧ μ₀ ≠ 0 ∧ μ₀ Kᶜ = 0 ∧ (∃ C₀, Frost μ₀ s C₀) ∧
      (∀ A, IsFiniteMeasure (σ A)) ∧ (∀ A, Frost (σ A) s 1) ∧
      (∀ A, ∃ F, IsCompact F ∧ F ⊆ sing A K ∧ σ A Fᶜ = 0) ∧
      (∀ S, MeasurableSet S → μ₀ S ≠ 0 → ∀ Q : Mat k m → Prop, (∀ᵐ A, Q A) →
        ∀ p : Z k m → Prop, (∀ᵐ z ∂(μ₀.restrict S), p z) →
          ∃ A, Q A ∧ σ A S ≠ 0 ∧ ∀ᵐ z ∂((σ A).restrict S), p z) := by
  obtain ⟨σ, hσ1, hσF, hσK, hσb, hσv⟩ := selection hK hs hbad
  obtain ⟨lam, hlam⟩ : ∃ lam : Measure (Mat k m), lam = volume.restrict (box k m b) := ⟨_, rfl⟩
  haveI hlf : IsFiniteMeasure lam :=
    ⟨by rw [hlam, Measure.restrict_apply_univ]; exact bx_box_lt_top k m b⟩
  haveI hσf : ProbabilityTheory.IsFiniteKernel σ := ⟨⟨1, ENNReal.one_lt_top, hσ1⟩⟩
  have hmeas : AEMeasurable (⇑σ) lam := σ.measurable.aemeasurable
  have happ : ∀ S, MeasurableSet S → lam.bind (⇑σ) S = ∫⁻ A, σ A S ∂lam :=
    fun S hS ↦ Measure.bind_apply hS hmeas
  refine ⟨fun A ↦ σ A, lam.bind (⇑σ), ?_, ?_, ?_, ⟨(lam univ).toReal, ?_⟩, fun A ↦ ?_, hσF, hσK, ?_⟩
  · refine ⟨?_⟩
    rw [happ _ MeasurableSet.univ]
    calc ∫⁻ A, σ A univ ∂lam ≤ ∫⁻ _A, 1 ∂lam := lintegral_mono fun A ↦ hσ1 A
      _ = lam univ := lintegral_one
      _ < ⊤ := measure_lt_top lam univ
  · intro h
    have h1 := happ univ MeasurableSet.univ
    rw [h, Measure.coe_zero, Pi.zero_apply] at h1
    have h2 := (lintegral_eq_zero_iff (σ.measurable_coe MeasurableSet.univ)).1 h1.symm
    have h3 : lam {A | σ A ≠ 0} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      exact h2.mono fun A hA hA' ↦ hA' (Measure.measure_univ_eq_zero.1 hA)
    have h4 : volume {A | σ A ≠ 0} ≤ lam {A | σ A ≠ 0} := by
      rw [hlam]
      refine (measure_mono ?_).trans (Measure.le_restrict_apply (box k m b) {A | σ A ≠ 0})
      exact fun A hA ↦ ⟨hA, by_contra fun hb ↦ hA (hσb A hb)⟩
    exact absurd (h4.trans h3.le) (not_le.2 hσv)
  · rw [happ _ hK.measurableSet.compl]
    have h1 : ∀ A, σ A Kᶜ = 0 := fun A ↦ by
      obtain ⟨F, -, hF, h0⟩ := hσK A
      exact measure_mono_null (compl_subset_compl.2 (hF.trans fun z hz ↦ hz.1)) h0
    simp only [h1, lintegral_zero]
  · intro x r hr
    rw [happ _ Metric.isClosed_closedBall.measurableSet]
    calc ∫⁻ A, σ A (Metric.closedBall x r) ∂lam
        ≤ ∫⁻ _A, ENNReal.ofReal (1 * r ^ s) ∂lam := lintegral_mono fun A ↦ hσF A x r hr
      _ = ENNReal.ofReal (1 * r ^ s) * lam univ := lintegral_const _
      _ = ENNReal.ofReal ((lam univ).toReal * r ^ s) := by
          rw [one_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
  · exact ⟨(hσ1 A).trans_lt ENNReal.one_lt_top⟩
  · intro S hS hS0 Q hQ p hp
    rw [ae_restrict_iff' hS] at hp
    have h1 : ∀ᵐ A ∂lam, ∀ᵐ z ∂(σ A), z ∈ S → p z := Measure.ae_ae_of_ae_bind hmeas hp
    have h2 : ∀ᵐ A ∂lam, Q A := by
      rw [hlam]
      exact ae_restrict_of_ae hQ
    have h3 : ∃ᵐ A ∂lam, σ A S ≠ 0 := by
      intro h
      apply hS0
      rw [happ S hS]
      have h4 : (fun A ↦ σ A S) =ᵐ[lam] fun _ ↦ 0 := h.mono fun A hA ↦ not_not.1 hA
      exact (lintegral_congr_ae h4).trans lintegral_zero
    obtain ⟨A, h4, h5, h6⟩ := (h3.and_eventually (h1.and h2)).exists
    exact ⟨A, h6, h4, (ae_restrict_iff' hS).2 h5⟩

/-! ### Measures and dyadic cubes -/

/-- Heavy points give heavy cubes. -/
private lemma bx_heavy {μ τ : Measure (Z k m)} [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    {s e C₂ : ℝ} (hC₂ : 0 < C₂) {i : ℕ}
    (hτ : ∀ q, τ.real (cube i q) ≤ C₂ * (2 : ℝ) ^ (-(i : ℝ) * s))
    (h : ∀ᵐ z ∂τ, (2 : ℝ) ^ (-(i : ℝ) * e) ≤ μ.real (cube i (cell i z)))
    (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    C₂⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (e - s)) * τ.real (cube i q) ≤ μ.real (cube i q) := by
  by_cases h0 : τ (cube i q) = 0
  · have h1 : τ.real (cube i q) = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [h1, mul_zero]
    exact measureReal_nonneg
  · have hf : ∃ᵐ z ∂τ, z ∈ cube i q := frequently_ae_mem_iff.2 h0
    obtain ⟨z, hz, hz'⟩ := (hf.and_eventually h).exists
    have hq : cell i z = q := hz
    rw [hq] at hz'
    have hp := bx_pos i (e - s)
    have hm := bx_mul i (e - s) s
    rw [sub_add_cancel] at hm
    have hc : 0 ≤ C₂⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (e - s)) := (mul_pos (inv_pos.2 hC₂) hp).le
    calc C₂⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (e - s)) * τ.real (cube i q)
        ≤ C₂⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (e - s)) * (C₂ * (2 : ℝ) ^ (-(i : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left (hτ q) hc
      _ = (C₂⁻¹ * C₂) * ((2 : ℝ) ^ (-(i : ℝ) * (e - s)) * (2 : ℝ) ^ (-(i : ℝ) * s)) := by ring
      _ = (2 : ℝ) ^ (-(i : ℝ) * e) := by rw [hm, inv_mul_cancel₀ hC₂.ne', one_mul]
      _ ≤ μ.real (cube i q) := hz'

/-- The lower bound for the energy exponent of the projected test. -/
private lemma bx_energy (hk : 1 ≤ k) (hm : 1 ≤ m) {K : Set (Z k m)} (hK : IsCompact K)
    {μ : Measure (Z k m)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {s d D ε Cμ C₂ : ℝ}
    (hε : 0 < ε) (hmd : (m : ℝ) < d) (hdn : d ≤ k + m) (hμ : Frost μ d Cμ) {A : Mat k m}
    (hA : GoodSource (k + m) μ d A) {σ : Measure (Z k m)} [IsFiniteMeasure σ]
    (hσ0 : 0 < σ.real univ) (hC₂ : 0 < C₂)
    (hσs : ∀ i q, σ.real (cube i q) ≤ C₂ * (2 : ℝ) ^ (-(i : ℝ) * s)) {F : Set (Z k m)}
    (hF : IsCompact F) (hFs : F ⊆ sing A K) (hσF : σ Fᶜ = 0) {R : ℝ}
    (hσR : σ (Metric.closedBall 0 R)ᶜ = 0) {j₀ : ℕ}
    (h1 : ∀ j, j₀ ≤ j → ∀ᵐ z ∂σ, (2 : ℝ) ^ (-(j : ℝ) * (D + ε)) ≤ μ.real (cube j (cell j z))) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ m ∧ (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      gE t (σ.map (PA A)) (σ.map (PA A)) ≤ C * t ^ β) ∧ 2 * (d / 2 - D + s - 2 * ε) - ε < β := by
  obtain ⟨c, hc, hcomp⟩ := comparison A
  obtain ⟨c₁, hc₁, hlow⟩ := gE_lower A R
  refine bx_sup (P := fun β ↦ ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    gE t (σ.map (PA A)) (σ.map (PA A)) ≤ C * t ^ β) (Nat.cast_nonneg m) hε ?_ ?_
  · refine ⟨(σ.map (PA A)).real univ * (σ.map (PA A)).real univ, fun t _ _ ↦ ?_⟩
    rw [Real.rpow_zero, mul_one]
    exact bx_gE_le t _
  · rintro β hβ0 hβm ⟨Cβ, hβ⟩
    obtain ⟨C, hC⟩ := pairing_bound hk hm hK hμK hmd hdn hμ (le_refl (k + m)) hA hF hFs hσF
      hβ0 hβm hβ hε
    have hi : ∀ i, j₀ ≤ i → gE ((2 : ℝ)⁻¹ ^ i) (σ.map (PA A)) (σ.map (PA A)) ≤
        C / (c * C₂⁻¹) * (2 : ℝ) ^ (-(i : ℝ) * (β / 2 + (d / 2 - D + s - 2 * ε))) := by
      intro i hi
      have hp := bx_pos i (D + ε - s)
      have hκ := bx_heavy (μ := μ) (τ := σ) (e := D + ε) hC₂ (hσs i) (h1 i hi)
      have h3 := hcomp μ σ i _ (mul_pos (inv_pos.2 hC₂) hp).le hκ
      have h4 := h3.trans (hC i)
      refine bx_cancel (a := c * C₂⁻¹)
        (q := (2 : ℝ) ^ (-(i : ℝ) * (D + ε - s)) * (2 : ℝ) ^ (i * m))
        (mul_pos hc (inv_pos.2 hC₂)) (mul_pos hp (pow_pos two_pos _))
        (le_of_eq_of_le (by ring) h4) ?_
      rw [bx_nat, bx_mul, bx_mul]
      congr 1
      ring
    obtain ⟨C', hC'⟩ := bx_all
      (fun i ↦ bx_pos i (β / 2 + (d / 2 - D + s - 2 * ε))) hi
    refine ⟨?_, fun h0 ↦ ?_⟩
    · refine bx_exponent (a := c₁ * σ.real univ ^ 2) (C := C') (mul_pos hc₁ (pow_pos hσ0 2))
        fun i ↦ ?_
      have h5 := hlow σ hσR _ (bx_scale_pos i) (bx_scale_le_one i)
      rw [bx_inv_rpow] at h5
      exact le_of_eq_of_le (by ring) (h5.trans (hC' i))
    · exact bx_dyadic (G := fun t ↦ gE t (σ.map (PA A)) (σ.map (PA A)))
        (fun t T ht htT ↦ gE_doubling _ ht htT) h0 hC'

/-- The points that are heavy at level `i` have small mass. -/
private lemma bx_mass (hk : 1 ≤ k) (hm : 1 ≤ m) {K : Set (Z k m)} (hK : IsCompact K)
    {μ : Measure (Z k m)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {s d D ε Cμ C₂ : ℝ}
    (hε : 0 < ε) (hmd : (m : ℝ) < d) (hdn : d ≤ k + m) (hgap : 100 * ε < 2 * s - D - m)
    (hμ : Frost μ d Cμ) {A : Mat k m}
    (hA : GoodSource (k + m) μ d A) {σ : Measure (Z k m)} [IsFiniteMeasure σ]
    (hσ0 : 0 < σ.real univ) (hC₂ : 0 < C₂)
    (hσs : ∀ i q, σ.real (cube i q) ≤ C₂ * (2 : ℝ) ^ (-(i : ℝ) * s)) {F : Set (Z k m)}
    (hF : IsCompact F) (hFs : F ⊆ sing A K) (hσF : σ Fᶜ = 0) {R : ℝ}
    (hσR : σ (Metric.closedBall 0 R)ᶜ = 0) {j₀ : ℕ}
    (h1 : ∀ j, j₀ ≤ j → ∀ᵐ z ∂σ, (2 : ℝ) ^ (-(j : ℝ) * (D + ε)) ≤ μ.real (cube j (cell j z))) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ∀ i : ℕ,
      σ.real {z | (2 : ℝ) ^ (-(i : ℝ) * (d + 3 * ε)) ≤ μ.real (cube i (cell i z))} ^ 2 ≤
        C * (2 : ℝ) ^ (-(i : ℝ) * ρ) := by
  obtain ⟨β, hβ0, hβm, ⟨Cβ, hβ⟩, hβe⟩ := bx_energy (R := R) hk hm hK hμK hε hmd hdn hμ hA hσ0 hC₂
    hσs hF hFs hσF hσR h1
  obtain ⟨c, hc, hcomp⟩ := comparison A
  obtain ⟨c₁, hc₁, hlow⟩ := gE_lower A R
  obtain ⟨C, hC⟩ := pairing_bound hk hm hK hμK hmd hdn hμ (le_refl (k + m)) hA hF hFs hσF
    hβ0 hβm hβ hε
  refine ⟨C / (c * C₂⁻¹ * c₁), (d + β - 2 * m) / 2 - ε - (d + 3 * ε - s), by linarith,
    fun i ↦ ?_⟩
  have hW := bx_measurable_heavy μ i ((2 : ℝ) ^ (-(i : ℝ) * (d + 3 * ε)))
  generalize hWdef :
    {z | (2 : ℝ) ^ (-(i : ℝ) * (d + 3 * ε)) ≤ μ.real (cube i (cell i z))} = W at hW ⊢
  have hle : σ.restrict W ≤ σ := Measure.restrict_le_self
  have hp := bx_pos i (d + 3 * ε - s)
  have hκ := bx_heavy (μ := μ) (τ := σ.restrict W) (s := s) (e := d + 3 * ε) (i := i) hC₂
    (fun q ↦ (bx_real_mono hle _).trans (hσs i q))
    ((ae_restrict_mem hW).mono fun z hz ↦ by rw [← hWdef] at hz; exact hz)
  have h3 := hcomp μ (σ.restrict W) i _ (mul_pos (inv_pos.2 hC₂) hp).le hκ
  have h4 : J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) ((σ.restrict W).map (PA A)) ≤
      J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (σ.map (PA A)) :=
    J_mono_right (bx_scale_pos i) _ (Measure.map_mono hle (bx_measurable_PA A))
  have h5 := hlow (σ.restrict W) (bx_null hle hσR) _
    (bx_scale_pos i) (bx_scale_le_one i)
  rw [bx_inv_rpow, bx_real_restrict_univ] at h5
  have hp' : 0 < (2 : ℝ) ^ (i * m) := pow_pos two_pos _
  have h6 := (mul_le_mul_of_nonneg_left h5
    (mul_pos (mul_pos hc (mul_pos (inv_pos.2 hC₂) hp)) hp').le).trans (h3.trans (h4.trans (hC i)))
  refine bx_cancel (a := c * C₂⁻¹ * c₁)
    (q := (2 : ℝ) ^ (-(i : ℝ) * (d + 3 * ε - s)) * (2 : ℝ) ^ (i * m) *
      (2 : ℝ) ^ (-(i : ℝ) * (m : ℝ)))
    (mul_pos (mul_pos hc (inv_pos.2 hC₂)) hc₁) (mul_pos (mul_pos hp hp') (bx_pos i m))
    (le_of_eq_of_le (by ring) h6) ?_
  rw [bx_nat, bx_mul, bx_mul, bx_mul]
  congr 1
  ring

/-- The contradiction for one matrix. -/
private lemma bx_matrix (hk : 1 ≤ k) (hm : 1 ≤ m) {K : Set (Z k m)} (hK : IsCompact K)
    {μ : Measure (Z k m)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {s d D ε Cμ : ℝ}
    (hε : 0 < ε) (hmd : (m : ℝ) < d) (hdn : d ≤ k + m) (hgap : 100 * ε < 2 * s - D - m)
    (hμ : Frost μ d Cμ) {A : Mat k m}
    (hA : GoodSource (k + m) μ d A) {σ : Measure (Z k m)} [IsFiniteMeasure σ]
    (hσ0 : σ ≠ 0) (hσs : Frost σ s 1) {F : Set (Z k m)}
    (hF : IsCompact F) (hFs : F ⊆ sing A K) (hσF : σ Fᶜ = 0)
    (h1 : ∀ᵐ z ∂σ, ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * (D + ε)) ≤ μ.real (cube j (cell j z)))
    (h2 : ∀ᵐ z ∂σ, ∃ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * (d + 3 * ε)) ≤ μ.real (cube j (cell j z))) : False := by
  have hT : ∃ j₀ : ℕ, σ {z | ∀ j, j₀ ≤ j →
      (2 : ℝ) ^ (-(j : ℝ) * (D + ε)) ≤ μ.real (cube j (cell j z))} ≠ 0 := by
    by_contra h
    have h3 : ∀ᵐ z ∂σ, ∀ j₀ : ℕ, z ∉ {z | ∀ j, j₀ ≤ j →
        (2 : ℝ) ^ (-(j : ℝ) * (D + ε)) ≤ μ.real (cube j (cell j z))} :=
      ae_all_iff.2 fun j₀ ↦ measure_eq_zero_iff_ae_notMem.1 (by_contra fun hn ↦ h ⟨j₀, hn⟩)
    refine hσ0 (bx_eq_zero ((h1.and h3).mono fun z hz ↦ ?_))
    obtain ⟨j₀, hj⟩ := eventually_atTop.1 hz.1
    exact hz.2 j₀ hj
  obtain ⟨j₀, hj₀⟩ := hT
  have hTm : MeasurableSet {z : Z k m | ∀ j, j₀ ≤ j →
      (2 : ℝ) ^ (-(j : ℝ) * (D + ε)) ≤ μ.real (cube j (cell j z))} := by
    have he : {z : Z k m | ∀ j, j₀ ≤ j →
        (2 : ℝ) ^ (-(j : ℝ) * (D + ε)) ≤ μ.real (cube j (cell j z))} =
        ⋂ j : ℕ, ⋂ _ : j₀ ≤ j,
          {z | (2 : ℝ) ^ (-(j : ℝ) * (D + ε)) ≤ μ.real (cube j (cell j z))} := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq]
    rw [he]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ bx_measurable_heavy μ j _
  have hTz := ae_restrict_mem (μ := σ) hTm
  generalize hTdef : {z : Z k m | ∀ j, j₀ ≤ j →
      (2 : ℝ) ^ (-(j : ℝ) * (D + ε)) ≤ μ.real (cube j (cell j z))} = T at hj₀ hTm hTz
  have hle : σ.restrict T ≤ σ := Measure.restrict_le_self
  have hC₂ : 0 < ((k : ℝ) + m) ^ s := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact Real.rpow_pos_of_pos (by linarith) _
  have hmass0 : 0 < (σ.restrict T).real univ := by
    rw [bx_real_restrict_univ]
    exact ENNReal.toReal_pos hj₀ (measure_ne_top σ T)
  obtain ⟨R, hR⟩ := hF.isBounded.subset_closedBall (0 : Z k m)
  obtain ⟨C₃, ρ, hρ, hmass⟩ := bx_mass (σ := σ.restrict T) (R := R) (j₀ := j₀) hk hm hK hμK hε hmd
    hdn hgap hμ hA hmass0 hC₂ (fun i q ↦ (bx_real_mono hle _).trans (bx_cube_mass hk hσs i q))
    hF hFs (bx_null hle hσF)
    (bx_null hle (measure_mono_null (compl_subset_compl.2 hR) hσF))
    (fun j hj ↦ hTz.mono fun z hz ↦ by rw [← hTdef] at hz; exact hz j hj)
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ρ / 2)) := (Real.rpow_pos_of_pos two_pos _).le
  have hr1 : (2 : ℝ) ^ (-(ρ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsq : ∀ i : ℕ, (σ.restrict T).real
      {z | (2 : ℝ) ^ (-(i : ℝ) * (d + 3 * ε)) ≤ μ.real (cube i (cell i z))} ≤
        √|C₃| * ((2 : ℝ) ^ (-(ρ / 2))) ^ i := by
    intro i
    refine le_of_sq_le_sq ((hmass i).trans ?_) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hr0 i))
    have h3 : (((2 : ℝ) ^ (-(ρ / 2))) ^ i) ^ 2 = (2 : ℝ) ^ (-(i : ℝ) * ρ) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      congr 1
      push_cast
      ring
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), h3]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (bx_pos i ρ).le
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hsq
    ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
  have h4 := hsum.tsum_ofReal_ne_top
  have he : ∀ i : ℕ, ENNReal.ofReal ((σ.restrict T).real
      {z | (2 : ℝ) ^ (-(i : ℝ) * (d + 3 * ε)) ≤ μ.real (cube i (cell i z))}) =
      σ.restrict T {z | (2 : ℝ) ^ (-(i : ℝ) * (d + 3 * ε)) ≤ μ.real (cube i (cell i z))} :=
    fun i ↦ ofReal_measureReal (measure_ne_top _ _)
  simp only [he] at h4
  have h5 := ae_eventually_notMem h4
  have h6 : σ.restrict T = 0 :=
    bx_eq_zero ((h5.and (ae_restrict_of_ae h2)).mono fun z hz ↦ hz.2 hz.1)
  exact hj₀ (Measure.restrict_eq_zero.1 h6)

/-- Theorem 1.2 for a compact set with `O(2^{jD})` cubes at level `j` and `D > m`, in graph coordinates. -/
theorem box_theorem (hk : 1 ≤ k) (hm : 1 ≤ m) {K : Set (Z k m)} (hK : IsCompact K) {D : ℝ}
    (hDm : (m : ℝ) < D) (hD : BoxCount K D) :
    ∀ᵐ A : Mat k m, dimH (sing A K) ≤ ENNReal.ofReal ((m + D) / 2) := by
  by_contra hbad0
  obtain ⟨b, s, hs, hbad⟩ := bx_reduce hbad0
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hs0 : 0 < s := by linarith
  obtain ⟨ε, hε, hgap, hεm, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ 100 * ε < 2 * s - D - m ∧
      (m : ℝ) < s - ε ∧ ε < s :=
    ⟨(2 * s - D - m) / 200, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨σ, μ₀, hfin, hne, hμ₀K, ⟨C₀, hC₀⟩, hσfin, hσF, hσK, htr⟩ := bx_family hK hs0 hbad
  obtain ⟨d, C, S, hsd, hdD, hS, hS0, hμF, hP1, hP2⟩ :=
    stratum hne hμ₀K hs0 hC₀ hD hε hεs
  have hmd : (m : ℝ) < d := by linarith
  have hμK : (μ₀.restrict S) Kᶜ = 0 := bx_null Measure.restrict_le_self hμ₀K
  have hdn : d ≤ k + m := bx_dim (fun h ↦ hS0 (Measure.restrict_eq_zero.1 h)) hμF
  obtain ⟨A, hA, hAS, hp⟩ := htr S hS hS0 _
    (ae_goodSource hk hm hmd hμF (k + m) (by omega)) _ (hP1.and hP2)
  obtain ⟨F, hF, hFs, hF0⟩ := hσK A
  haveI := hσfin A
  have hle : (σ A).restrict S ≤ σ A := Measure.restrict_le_self
  exact bx_matrix hk hm hK hμK hε hmd hdn hgap hμF hA
    (fun h ↦ hAS (Measure.restrict_eq_zero.1 h))
    (fun x r hr ↦ (hle _).trans (hσF A x r hr)) hF hFs (bx_null hle hF0)
    (hp.mono fun z hz ↦ hz.1) (hp.mono fun z hz ↦ hz.2)

end KPlane
