-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Chart

/-!
# Ratios of cube masses and the pairing

The positive pairing bounds the average ratio of the masses of source and test.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-! ### Abstract partitions -/

private lemma rp_split {X ι : Type*} [MeasurableSpace X] [Countable ι] (c : X → ι)
    (hc : ∀ q, MeasurableSet ({x | c x = q} : Set X)) (ν : Measure X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂ν = ∑' q, ∫⁻ x in ({x | c x = q} : Set X), f x ∂ν := by
  have hU : (⋃ q, ({x | c x = q} : Set X)) = Set.univ := by
    ext x
    simp
  have hd : Pairwise (Function.onFun Disjoint fun q ↦ ({x | c x = q} : Set X)) := by
    intro p q hpq
    refine Set.disjoint_left.2 fun x hx hx' ↦ hpq ?_
    have h1 : c x = p := hx
    have h2 : c x = q := hx'
    exact h1.symm.trans h2
  have h := lintegral_iUnion (μ := ν) hc hd f
  rw [hU, Measure.restrict_univ] at h
  exact h

private lemma rp_total {X ι : Type*} [MeasurableSpace X] [Countable ι] (c : X → ι)
    (hc : ∀ q, MeasurableSet ({x | c x = q} : Set X)) (ν : Measure X) :
    ∑' q, ν ({x | c x = q} : Set X) = ν Set.univ := by
  have h := rp_split c hc ν (fun _ ↦ 1)
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at h
  exact h.symm

private lemma rp_avg {X ι : Type*} [MeasurableSpace X] [Countable ι] (c : X → ι)
    (hc : ∀ q, MeasurableSet ({x | c x = q} : Set X)) (μ ω : Measure X) (g G : X → ℝ≥0∞)
    (hg : ∀ x y, c x = c y → g x ≤ G y) :
    ∫⁻ x, μ ({z | c z = c x} : Set X) / ω ({z | c z = c x} : Set X) * g x ∂ω ≤
      ∫⁻ y, G y ∂μ := by
  rw [rp_split c hc ω, rp_split c hc μ G]
  refine ENNReal.tsum_le_tsum fun q ↦ ?_
  have h1 : ∀ x ∈ ({x | c x = q} : Set X),
      μ ({z | c z = c x} : Set X) / ω ({z | c z = c x} : Set X) * g x ≤
        (∫⁻ y in ({y | c y = q} : Set X), G y ∂μ) / ω ({z | c z = q} : Set X) := by
    intro x hx
    have hx' : c x = q := hx
    rw [hx']
    have h2 : μ ({z | c z = q} : Set X) * g x ≤
        ∫⁻ y in ({y | c y = q} : Set X), G y ∂μ := by
      calc μ ({z | c z = q} : Set X) * g x = g x * μ ({z | c z = q} : Set X) := mul_comm _ _
        _ = ∫⁻ _ in ({y | c y = q} : Set X), g x ∂μ := (setLIntegral_const _ _).symm
        _ ≤ _ := setLIntegral_mono' (hc q) fun y hy ↦ by
              have hy' : c y = q := hy
              exact hg x y (hx'.trans hy'.symm)
    calc μ ({z | c z = q} : Set X) / ω ({z | c z = q} : Set X) * g x
        = (μ ({z | c z = q} : Set X) * g x) / ω ({z | c z = q} : Set X) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
      _ ≤ _ := ENNReal.div_le_div_right h2 _
  refine (setLIntegral_mono' (hc q) h1).trans ?_
  rw [setLIntegral_const, mul_comm]
  exact ENNReal.mul_div_le

private lemma rp_shift {X ι : Type*} [MeasurableSpace X] [Countable ι] [AddCommGroup ι]
    (c : X → ι) (hc : ∀ q, MeasurableSet ({x | c x = q} : Set X)) (ω : Measure X)
    (S : Finset ι) (B : X → Set X) (hB : ∀ x, ∀ y ∈ B x, c y - c x ∈ S) :
    ∫⁻ x, ω (B x) / ω ({z | c z = c x} : Set X) ∂ω ≤ (S.card : ℝ≥0∞) * ω Set.univ := by
  have hpt : ∀ x, ω (B x) ≤ ∑ s ∈ S, ω ({z | c z = c x + s} : Set X) := by
    intro x
    have hsub : B x ⊆ ⋃ s ∈ S, ({z | c z = c x + s} : Set X) := by
      intro y hy
      refine Set.mem_iUnion₂.2 ⟨c y - c x, hB x y hy, ?_⟩
      show c y = c x + (c y - c x)
      abel
    exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  rw [rp_split c hc ω]
  have h1 : ∀ q, ∫⁻ x in ({x | c x = q} : Set X), ω (B x) / ω ({z | c z = c x} : Set X) ∂ω ≤
      ∑ s ∈ S, ω ({z | c z = q + s} : Set X) := by
    intro q
    have h2 : ∀ x ∈ ({x | c x = q} : Set X), ω (B x) / ω ({z | c z = c x} : Set X) ≤
        (∑ s ∈ S, ω ({z | c z = q + s} : Set X)) / ω ({z | c z = q} : Set X) := by
      intro x hx
      have hx' : c x = q := hx
      have h3 := hpt x
      rw [hx'] at h3 ⊢
      exact ENNReal.div_le_div_right h3 _
    refine (setLIntegral_mono' (hc q) h2).trans ?_
    rw [setLIntegral_const, mul_comm]
    exact ENNReal.mul_div_le
  calc ∑' q, ∫⁻ x in ({x | c x = q} : Set X), ω (B x) / ω ({z | c z = c x} : Set X) ∂ω
      ≤ ∑' q, ∑ s ∈ S, ω ({z | c z = q + s} : Set X) := ENNReal.tsum_le_tsum h1
    _ = ∑ s ∈ S, ∑' q, ω ({z | c z = q + s} : Set X) :=
        Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable
    _ = ∑ _s ∈ S, ω Set.univ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        exact ((Equiv.addRight s).tsum_eq (fun q ↦ ω ({z | c z = q} : Set X))).trans
          (rp_total c hc ω)
    _ = (S.card : ℝ≥0∞) * ω Set.univ := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Real quotients and `ℝ≥0∞` quotients -/

private lemma rp_div {X : Type*} [MeasurableSpace X] (μ ω : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ω] (s t : Set X) :
    ENNReal.ofReal (μ.real s / ω.real t) ≤ μ s / ω t := by
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ ω.real t) with h | h
  · rw [← h, div_zero, ENNReal.ofReal_zero]
    exact zero_le
  · rw [ENNReal.ofReal_div_of_pos h, ofReal_measureReal (measure_ne_top _ _),
      ofReal_measureReal (measure_ne_top _ _)]

private lemma rp_div_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ω : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ω]
    [IsFiniteMeasure ν] (s t : Set X) (u : Set Y) :
    ENNReal.ofReal (μ.real s / ω.real t * ν.real u) ≤ μ s / ω t * ν u := by
  have h0 : 0 ≤ μ.real s / ω.real t := div_nonneg measureReal_nonneg measureReal_nonneg
  rw [ENNReal.ofReal_mul h0, ofReal_measureReal (measure_ne_top ν u)]
  exact mul_le_mul' (rp_div μ ω s t) le_rfl

/-! ### The Gaussian kernel -/

section Kernel

variable {F : Type*} [NormedAddCommGroup F]

private lemma rp_cont (r : ℝ) :
    Continuous (fun z : F × F ↦ Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * r ^ 2))) := by
  first
    | exact Real.continuous_exp.comp
        ((((continuous_fst.sub continuous_snd).norm.pow 2).neg).div_const _)
    | fun_prop

private lemma rp_cont_right (r : ℝ) (x : F) :
    Continuous (fun y : F ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2))) := by
  first
    | exact Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)
    | fun_prop

private lemma rp_norm_le (r : ℝ) (x y : F) :
    ‖Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2))‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_one_iff.2 ?_
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

private lemma rp_int (r : ℝ) (x : F) (β : Measure F) [IsFiniteMeasure β] :
    Integrable (fun y : F ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2))) β :=
  Integrable.of_bound (rp_cont_right r x).stronglyMeasurable.aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ rp_norm_le r x y)

private lemma rp_meas_int (r : ℝ) (β : Measure F) [IsFiniteMeasure β] :
    StronglyMeasurable (fun x : F ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2)) ∂β) := by
  have h : StronglyMeasurable
      (fun z : F × F ↦ Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * r ^ 2))) :=
    (rp_cont r).stronglyMeasurable
  exact h.integral_prod_right'

private lemma rp_ball {r : ℝ} (hr : 0 < r) (s : ℝ) (x : F) (β : Measure F)
    [IsFiniteMeasure β] :
    β (Metric.closedBall x (s * r)) ≤ ENNReal.ofReal
      (Real.exp (s ^ 2 / 2) * ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2)) ∂β) := by
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := β)
    (f := fun y : F ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2)))
    (ae_of_all _ fun y ↦ (Real.exp_pos _).le) (rp_int r x β) (Real.exp (-(s ^ 2 / 2)))
  have hsub : Metric.closedBall x (s * r) ⊆
      ({y | Real.exp (-(s ^ 2 / 2)) ≤ Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2))} : Set F) := by
    intro y hy
    have h1 : ‖x - y‖ ≤ s * r := by
      have h := Metric.mem_closedBall'.1 hy
      rwa [dist_eq_norm] at h
    have h2 : ‖x - y‖ ^ 2 ≤ (s * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    show Real.exp (-(s ^ 2 / 2)) ≤ Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2))
    refine Real.exp_le_exp.2 ?_
    have h3 : ‖x - y‖ ^ 2 / (2 * r ^ 2) ≤ s ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc ‖x - y‖ ^ 2 ≤ (s * r) ^ 2 := h2
        _ = s ^ 2 / 2 * (2 * r ^ 2) := by ring
    rw [neg_div]
    exact neg_le_neg h3
  have hle := measureReal_mono (μ := β) hsub (measure_ne_top _ _)
  have hE : Real.exp (s ^ 2 / 2) * Real.exp (-(s ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← ofReal_measureReal (measure_ne_top β (Metric.closedBall x (s * r)))]
  refine ENNReal.ofReal_le_ofReal ?_
  calc β.real (Metric.closedBall x (s * r))
      = Real.exp (s ^ 2 / 2) *
          (Real.exp (-(s ^ 2 / 2)) * β.real (Metric.closedBall x (s * r))) := by
        rw [← mul_assoc, hE, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans hM) (Real.exp_pos _).le

private lemma rp_pair {X : Type*} [MeasurableSpace X] {p : X → F} (hp : Measurable p)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (μ : Measure X) (β : Measure F) [IsFiniteMeasure μ]
    [IsFiniteMeasure β] :
    ∫⁻ x, β (Metric.closedBall (p x) (s * r)) ∂μ ≤ ENNReal.ofReal
      (Real.exp (s ^ 2 / 2) *
        ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2)) ∂β ∂(μ.map p)) := by
  have hm := rp_meas_int (F := F) r β
  have hmp : AEStronglyMeasurable
      (fun x : X ↦ ∫ y, Real.exp (-‖p x - y‖ ^ 2 / (2 * r ^ 2)) ∂β) μ :=
    (hm.comp_measurable hp).aestronglyMeasurable
  have hi0 : Integrable
      (fun x : X ↦ ∫ y, Real.exp (-‖p x - y‖ ^ 2 / (2 * r ^ 2)) ∂β) μ :=
    Integrable.of_bound hmp (1 * β.real Set.univ) (ae_of_all _ fun x ↦
      norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ rp_norm_le r (p x) y))
  have hi : Integrable (fun x : X ↦ Real.exp (s ^ 2 / 2) *
      ∫ y, Real.exp (-‖p x - y‖ ^ 2 / (2 * r ^ 2)) ∂β) μ := hi0.const_mul _
  have hnn : 0 ≤ᵐ[μ] (fun x : X ↦ Real.exp (s ^ 2 / 2) *
      ∫ y, Real.exp (-‖p x - y‖ ^ 2 / (2 * r ^ 2)) ∂β) :=
    ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun y ↦ (Real.exp_pos _).le)
  have hmap : ∫ x, (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2)) ∂β) ∂(μ.map p) =
      ∫ x, (∫ y, Real.exp (-‖p x - y‖ ^ 2 / (2 * r ^ 2)) ∂β) ∂μ :=
    integral_map hp.aemeasurable hm.aestronglyMeasurable
  calc ∫⁻ x, β (Metric.closedBall (p x) (s * r)) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (s ^ 2 / 2) *
          ∫ y, Real.exp (-‖p x - y‖ ^ 2 / (2 * r ^ 2)) ∂β) ∂μ :=
        lintegral_mono fun x ↦ rp_ball hr s (p x) β
    _ = ENNReal.ofReal (∫ x, Real.exp (s ^ 2 / 2) *
          (∫ y, Real.exp (-‖p x - y‖ ^ 2 / (2 * r ^ 2)) ∂β) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hi hnn).symm
    _ = _ := by rw [integral_const_mul, hmap]

end Kernel

/-! ### Measurability of the cells and of `P_A` -/

private lemma rp_coord_fst (j : Fin k) : Measurable (fun z : Z k m ↦ z.1 j) := by
  first
    | exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_fst
    | fun_prop

private lemma rp_coord_snd (j : Fin m) : Measurable (fun z : Z k m ↦ z.2 j) := by
  first
    | exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_snd
    | fun_prop

private lemma rp_meas_cell (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet ({x | cell i x = q} : Set (Z k m)) := by
  have h1 : Measurable (fun z : Z k m ↦ fun j : Fin k ↦ ⌊(2 : ℝ) ^ i * z.1 j⌋) :=
    measurable_pi_iff.2 fun j ↦
      Int.measurable_floor.comp (measurable_const.mul (rp_coord_fst j))
  have h2 : Measurable (fun z : Z k m ↦ fun j : Fin m ↦ ⌊(2 : ℝ) ^ i * z.2 j⌋) :=
    measurable_pi_iff.2 fun j ↦
      Int.measurable_floor.comp (measurable_const.mul (rp_coord_snd j))
  have h : Measurable (fun z : Z k m ↦ cell i z) := h1.prodMk h2
  have e : ({x | cell i x = q} : Set (Z k m)) = (fun z : Z k m ↦ cell i z) ⁻¹' {q} := by
    ext x
    simp
  rw [e]
  exact h (measurableSet_singleton q)

private lemma rp_meas_PA (A : Mat k m) : Measurable (PA A : Z k m → E m) := by
  have h1 : Continuous (fun u : E k ↦ Matrix.toEuclideanLin A u) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin A)
  have h2 : Measurable (fun z : Z k m ↦ Matrix.toEuclideanLin A z.1) :=
    h1.measurable.comp measurable_fst
  have h3 : Measurable (fun z : Z k m ↦ z.2 - Matrix.toEuclideanLin A z.1) :=
    measurable_snd.sub h2
  exact h3

/-! ### Geometry of the cells -/

private lemma rp_floor (i : ℕ) (a b : ℝ) (h : ⌊(2 : ℝ) ^ i * a⌋ = ⌊(2 : ℝ) ^ i * b⌋) :
    |a - b| ≤ (2 : ℝ)⁻¹ ^ i := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos h2] at h1
  rw [inv_pow, ← one_div, le_div_iff₀ h2, mul_comm]
  exact h1.le

private lemma rp_floor_diff {x y t : ℝ} (h : |x - y| ≤ t) :
    ⌊x⌋ - ⌊y⌋ ∈ Finset.Icc (-(⌈t⌉ + 1)) (⌈t⌉ + 1) := by
  have h0 := abs_le.1 h
  have hx1 := Int.floor_le x
  have hx2 := Int.lt_floor_add_one x
  have hy1 := Int.floor_le y
  have hy2 := Int.lt_floor_add_one y
  have ht := Int.le_ceil t
  obtain ⟨h3, h4⟩ := h0
  generalize ⌊x⌋ = p at *
  generalize ⌊y⌋ = q at *
  generalize ⌈t⌉ = n at *
  rw [Finset.mem_Icc]
  constructor
  · have h5 : ((-(n + 1) : ℤ) : ℝ) ≤ ((p - q : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_le.1 h5
  · have h5 : ((p - q : ℤ) : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_le.1 h5

private lemma rp_floor_near (R : ℝ) (i : ℕ) (a b : ℝ) (h : |a - b| ≤ |R| * (2 : ℝ)⁻¹ ^ i) :
    ⌊(2 : ℝ) ^ i * a⌋ - ⌊(2 : ℝ) ^ i * b⌋ ∈ Finset.Icc (-(⌈|R|⌉ + 1)) (⌈|R|⌉ + 1) := by
  refine rp_floor_diff ?_
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos h2]
  calc (2 : ℝ) ^ i * |a - b| ≤ 2 ^ i * (|R| * (2 : ℝ)⁻¹ ^ i) :=
        mul_le_mul_of_nonneg_left h h2.le
    _ = |R| * (2 ^ i * ((2 : ℝ) ^ i)⁻¹) := by rw [inv_pow]; ring
    _ = |R| := by rw [mul_inv_cancel₀ h2.ne', mul_one]

private lemma rp_PA_apply (A : Mat k m) (z : Z k m) (c : Fin m) :
    (PA A z) c = z.2 c - ∑ j, A c j * z.1 j := by
  first
    | rfl
    | simp [PA, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma rp_PA_near (i : ℕ) (A : Mat k m) (b : ℝ) (hA : A ∈ box k m b) (x y : Z k m)
    (h : cell i x = cell i y) :
    ‖PA A x - PA A y‖ ≤ Real.sqrt m * ((1 + k * |b|) * (2 : ℝ)⁻¹ ^ i) := by
  have hA' : ∀ i j, |A i j| ≤ b := hA
  have h1 : ∀ j, |x.1 j - y.1 j| ≤ (2 : ℝ)⁻¹ ^ i := fun j ↦
    rp_floor i (x.1 j) (y.1 j) (congrFun (congrArg Prod.fst h) j)
  have h2 : ∀ j, |x.2 j - y.2 j| ≤ (2 : ℝ)⁻¹ ^ i := fun j ↦
    rp_floor i (x.2 j) (y.2 j) (congrFun (congrArg Prod.snd h) j)
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
  generalize (2 : ℝ)⁻¹ ^ i = r at h1 h2 hr ⊢
  have hc : ∀ c, |(PA A x - PA A y) c| ≤ (1 + k * |b|) * r := by
    intro c
    have hs0 : (PA A x - PA A y) c = (PA A x) c - (PA A y) c := rfl
    have e : (PA A x - PA A y) c =
        (x.2 c - y.2 c) - ∑ j, A c j * (x.1 j - y.1 j) := by
      rw [hs0, rp_PA_apply, rp_PA_apply]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hs : |∑ j, A c j * (x.1 j - y.1 j)| ≤ k * (|b| * r) := by
      calc |∑ j, A c j * (x.1 j - y.1 j)| ≤ ∑ j, |A c j * (x.1 j - y.1 j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, |b| * r := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul ((hA' c j).trans (le_abs_self b)) (h1 j) (abs_nonneg _)
              (abs_nonneg _)
        _ = k * (|b| * r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e2 : (1 + k * |b|) * r = r + k * (|b| * r) := by ring
    rw [e, e2]
    have h3 := abs_le.1 (h2 c)
    have h4 := abs_le.1 hs
    exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ c, ‖(PA A x - PA A y) c‖ ^ 2 ≤ ∑ _c : Fin m, ((1 + k * |b|) * r) ^ 2 := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc c) 2
    _ = (Real.sqrt m * ((1 + k * |b|) * r)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_pow (Real.sqrt m), Real.sq_sqrt (Nat.cast_nonneg m)]

private lemma rp_neighbours (k m : ℕ) (R : ℝ) :
    ∃ S : Finset ((Fin k → ℤ) × (Fin m → ℤ)), ∀ (i : ℕ) (x : Z k m),
      ∀ y ∈ Metric.closedBall x (R * (2 : ℝ)⁻¹ ^ i), cell i y - cell i x ∈ S := by
  refine ⟨(Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(⌈|R|⌉ + 1)) (⌈|R|⌉ + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(⌈|R|⌉ + 1)) (⌈|R|⌉ + 1)), ?_⟩
  intro i x y hy
  have hd : ‖y - x‖ ≤ |R| * (2 : ℝ)⁻¹ ^ i := by
    have h := Metric.mem_closedBall.1 hy
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self R) (by positivity))
  have hf : ‖y.1 - x.1‖ ≤ |R| * (2 : ℝ)⁻¹ ^ i := (norm_fst_le (y - x)).trans hd
  have hs : ‖y.2 - x.2‖ ≤ |R| * (2 : ℝ)⁻¹ ^ i := (norm_snd_le (y - x)).trans hd
  rw [Finset.mem_product]
  constructor
  · rw [Fintype.mem_piFinset]
    intro j
    have h1 : ‖(y.1 - x.1) j‖ ≤ ‖y.1 - x.1‖ := PiLp.norm_apply_le _ j
    have h2 : |y.1 j - x.1 j| ≤ |R| * (2 : ℝ)⁻¹ ^ i := h1.trans hf
    exact rp_floor_near R i (y.1 j) (x.1 j) h2
  · rw [Fintype.mem_piFinset]
    intro j
    have h1 : ‖(y.2 - x.2) j‖ ≤ ‖y.2 - x.2‖ := PiLp.norm_apply_le _ j
    have h2 : |y.2 j - x.2 j| ≤ |R| * (2 : ℝ)⁻¹ ^ i := h1.trans hs
    exact rp_floor_near R i (y.2 j) (x.2 j) h2

/-! ### The two theorems -/

/-- The ratio of source mass and test mass of the cube of `x`, times the projected test mass near
the image of `x`, has average at most a constant times the unnormalized pairing. -/
theorem ratio_pairing (k m : ℕ) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A ∈ box k m b,
    ∀ (μ ω : Measure (Z k m)) [IsFiniteMeasure μ] [IsFiniteMeasure ω] (i : ℕ),
      ∫⁻ x, ENNReal.ofReal (μ.real (cube i (cell i x)) / ω.real (cube i (cell i x)) *
        (ω.map (PA A)).real (Metric.closedBall (PA A x) (4 * (2 : ℝ)⁻¹ ^ i))) ∂ω ≤
        ENNReal.ofReal (C * gE ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (ω.map (PA A))) := by
  refine ⟨Real.exp ((4 + Real.sqrt m * (1 + k * |b|)) ^ 2 / 2), (Real.exp_pos _).le, ?_⟩
  intro A hA μ ω _ _ i
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
  have hfin : IsFiniteMeasure (ω.map (PA A)) := Measure.isFiniteMeasure_map ω (PA A)
  have hball : ∀ x y : Z k m, cell i x = cell i y →
      (ω.map (PA A)) (Metric.closedBall (PA A x) (4 * (2 : ℝ)⁻¹ ^ i)) ≤
        (ω.map (PA A)) (Metric.closedBall (PA A y)
          ((4 + Real.sqrt m * (1 + k * |b|)) * (2 : ℝ)⁻¹ ^ i)) := by
    intro x y hxy
    refine measure_mono (Metric.closedBall_subset_closedBall' ?_)
    rw [dist_eq_norm]
    have h := rp_PA_near i A b hA x y hxy
    calc 4 * (2 : ℝ)⁻¹ ^ i + ‖PA A x - PA A y‖
        ≤ 4 * (2 : ℝ)⁻¹ ^ i + Real.sqrt m * ((1 + k * |b|) * (2 : ℝ)⁻¹ ^ i) := by linarith
      _ = (4 + Real.sqrt m * (1 + k * |b|)) * (2 : ℝ)⁻¹ ^ i := by ring
  have h1 : ∫⁻ x, ENNReal.ofReal (μ.real (cube i (cell i x)) / ω.real (cube i (cell i x)) *
        (ω.map (PA A)).real (Metric.closedBall (PA A x) (4 * (2 : ℝ)⁻¹ ^ i))) ∂ω ≤
      ∫⁻ x, μ (cube i (cell i x)) / ω (cube i (cell i x)) *
        (ω.map (PA A)) (Metric.closedBall (PA A x) (4 * (2 : ℝ)⁻¹ ^ i)) ∂ω :=
    lintegral_mono fun x ↦ rp_div_mul μ ω (ω.map (PA A)) _ _ _
  have h2 : ∫⁻ x, μ (cube i (cell i x)) / ω (cube i (cell i x)) *
        (ω.map (PA A)) (Metric.closedBall (PA A x) (4 * (2 : ℝ)⁻¹ ^ i)) ∂ω ≤
      ∫⁻ y, (ω.map (PA A)) (Metric.closedBall (PA A y)
        ((4 + Real.sqrt m * (1 + k * |b|)) * (2 : ℝ)⁻¹ ^ i)) ∂μ :=
    rp_avg (fun z : Z k m ↦ cell i z) (rp_meas_cell i) μ ω
      (fun x ↦ (ω.map (PA A)) (Metric.closedBall (PA A x) (4 * (2 : ℝ)⁻¹ ^ i)))
      (fun y ↦ (ω.map (PA A)) (Metric.closedBall (PA A y)
        ((4 + Real.sqrt m * (1 + k * |b|)) * (2 : ℝ)⁻¹ ^ i))) hball
  have h3 := rp_pair (rp_meas_PA A) hr (4 + Real.sqrt m * (1 + k * |b|)) μ (ω.map (PA A))
  refine (h1.trans h2).trans ?_
  unfold gE
  exact h3

/-- The mass of an enlarged ball is on average comparable to the mass of the cube. -/
theorem ball_ratio (k m : ℕ) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Measure (Z k m)) [IsFiniteMeasure ω]
    (i : ℕ), ∫⁻ x, ENNReal.ofReal (ω.real (Metric.closedBall x (R * (2 : ℝ)⁻¹ ^ i)) /
      ω.real (cube i (cell i x))) ∂ω ≤ ENNReal.ofReal (C * ω.real univ) := by
  obtain ⟨S, hS⟩ := rp_neighbours k m R
  refine ⟨(S.card : ℝ), Nat.cast_nonneg _, ?_⟩
  intro ω _ i
  have h1 : ∫⁻ x, ENNReal.ofReal (ω.real (Metric.closedBall x (R * (2 : ℝ)⁻¹ ^ i)) /
        ω.real (cube i (cell i x))) ∂ω ≤
      ∫⁻ x, ω (Metric.closedBall x (R * (2 : ℝ)⁻¹ ^ i)) / ω (cube i (cell i x)) ∂ω :=
    lintegral_mono fun x ↦ rp_div ω ω _ _
  have h2 : ∫⁻ x, ω (Metric.closedBall x (R * (2 : ℝ)⁻¹ ^ i)) / ω (cube i (cell i x)) ∂ω ≤
      (S.card : ℝ≥0∞) * ω Set.univ :=
    rp_shift (fun z : Z k m ↦ cell i z) (rp_meas_cell i) ω S
      (fun x ↦ Metric.closedBall x (R * (2 : ℝ)⁻¹ ^ i)) (hS i)
  refine (h1.trans h2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ofReal_measureReal (measure_ne_top _ _)]

end KPlane
