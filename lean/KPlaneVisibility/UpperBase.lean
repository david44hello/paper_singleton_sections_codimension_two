-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LineDefs
public import KPlaneVisibility.Choose
public import KPlaneVisibility.CorrLower

/-!
# The base bound (8.2)

Restriction of the tests to points whose projected balls have nearly the smallest possible mass.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-- `σ'` is a restriction of the family `σ`. -/
def SubFamily {k : ℕ} (σ' σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)) : Prop := ∀ A, σ' A ≤ σ A

/-- The box of matrices has finite volume. -/
private theorem ub_box {k : ℕ} : (volume : Measure (Mat k m)) (box k m 1) < ∞ := by
  have h : IsCompact (Set.pi univ fun _ : Fin m ↦ Set.pi univ fun _ : Fin k ↦ Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h2 : (volume : Measure (Fin m → Fin k → ℝ))
      (Set.pi univ fun _ : Fin m ↦ Set.pi univ fun _ : Fin k ↦ Icc (-1 : ℝ) 1) < ∞ :=
    h.measure_lt_top
  have h3 : ({A : Fin m → Fin k → ℝ | ∀ i j, |A i j| ≤ 1}) ⊆
      Set.pi univ fun _ : Fin m ↦ Set.pi univ fun _ : Fin k ↦ Icc (-1 : ℝ) 1 := by
    intro A hA i _ j _
    exact abs_le.1 (hA i j)
  have h4 : (volume : Measure (Fin m → Fin k → ℝ))
      {A : Fin m → Fin k → ℝ | ∀ i j, |A i j| ≤ 1} < ∞ := lt_of_le_of_lt (measure_mono h3) h2
  exact h4

/-- The mean mass of a ball of radius `t` is bounded by the pairing with a kernel that is at least
`1 / c` near the diagonal. -/
private theorem ub_ball_gen {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] {g : X × X → ℝ}
    (hg : Continuous g) (h0 : ∀ q, 0 ≤ g q) (h1 : ∀ q, g q ≤ 1) {c t : ℝ} (hc : 0 ≤ c)
    (hb : ∀ x y : X, dist y x ≤ t → 1 ≤ c * g (x, y)) :
    ∫⁻ x, ν (Metric.closedBall x t) ∂ν ≤ ENNReal.ofReal (c * ∫ x, ∫ y, g (x, y) ∂ν ∂ν) := by
  have hi : ∀ x : X, Integrable (fun y : X ↦ g (x, y)) ν := by
    intro x
    have hcx : Continuous fun y : X ↦ g (x, y) := by
      first
        | fun_prop
        | exact hg.comp (continuous_const.prodMk continuous_id)
    refine Integrable.of_bound hcx.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (h0 (x, y))]
    exact h1 (x, y)
  have hG0 : ∀ x : X, 0 ≤ ∫ y, g (x, y) ∂ν := fun x ↦ integral_nonneg fun y ↦ h0 (x, y)
  have hGm : StronglyMeasurable fun x : X ↦ ∫ y, g (x, y) ∂ν :=
    hg.stronglyMeasurable.integral_prod_right'
  have hG : Integrable (fun x : X ↦ ∫ y, g (x, y) ∂ν) ν := by
    refine Integrable.of_bound hGm.aestronglyMeasurable (ν.real univ) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hG0 x)]
    calc ∫ y, g (x, y) ∂ν ≤ ∫ _y : X, (1 : ℝ) ∂ν :=
          integral_mono (hi x) (integrable_const 1) (fun y ↦ h1 (x, y))
      _ = ν.real univ := by simp
  have hpt : ∀ x : X, ν (Metric.closedBall x t) ≤
      ENNReal.ofReal (c * ∫ y, g (x, y) ∂ν) := by
    intro x
    have hB : MeasurableSet (Metric.closedBall x t) := Metric.isClosed_closedBall.measurableSet
    rw [← ofReal_measureReal (measure_ne_top ν (Metric.closedBall x t))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ∫ y, (Metric.closedBall x t).indicator (fun _ : X ↦ (1 : ℝ)) y ∂ν =
        ν.real (Metric.closedBall x t) := by
      rw [integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one]
    have e2 : ∫ y, c * g (x, y) ∂ν = c * ∫ y, g (x, y) ∂ν :=
      integral_const_mul c fun y ↦ g (x, y)
    rw [← e1, ← e2]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hB) ((hi x).const_mul c) fun y ↦ ?_
    show (Metric.closedBall x t).indicator (fun _ : X ↦ (1 : ℝ)) y ≤ c * g (x, y)
    by_cases hy : y ∈ Metric.closedBall x t
    · rw [indicator_of_mem hy]
      exact hb x y (Metric.mem_closedBall.1 hy)
    · rw [indicator_of_notMem hy]
      exact mul_nonneg hc (h0 (x, y))
  calc ∫⁻ x, ν (Metric.closedBall x t) ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal (c * ∫ y, g (x, y) ∂ν) ∂ν := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ x, c * ∫ y, g (x, y) ∂ν ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal (hG.const_mul c)
          (ae_of_all _ fun x ↦ mul_nonneg hc (hG0 x))).symm
    _ = ENNReal.ofReal (c * ∫ x, ∫ y, g (x, y) ∂ν ∂ν) := by
        rw [integral_const_mul]

private theorem ub_gauss_cont (t : ℝ) :
    Continuous fun q : E m × E m ↦ Real.exp (-‖q.1 - q.2‖ ^ 2 / (2 * t ^ 2)) :=
  Real.continuous_exp.comp
    ((((continuous_fst.sub continuous_snd).norm.pow 2).neg).div_const _)

private theorem ub_gauss_le (t : ℝ) (q : E m × E m) :
    Real.exp (-‖q.1 - q.2‖ ^ 2 / (2 * t ^ 2)) ≤ 1 := by
  refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  exact neg_nonpos.2 (by positivity)

private theorem ub_gauss_near {t : ℝ} (ht : 0 < t) (x y : E m) (h : dist y x ≤ t) :
    1 ≤ Real.exp 1 * Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) := by
  rw [← Real.exp_add]
  refine Real.one_le_exp ?_
  have h1 : ‖x - y‖ ≤ t := by
    rw [← dist_eq_norm, dist_comm]
    exact h
  have h2 : ‖x - y‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : ‖x - y‖ ^ 2 / (2 * t ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [sq_nonneg t]
  rw [neg_div]
  linarith

/-- The mean mass of a ball of radius `t` is bounded by the Gaussian self-pairing. -/
private theorem ub_ball_le_gE (ν : Measure (E m)) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ν (Metric.closedBall x t) ∂ν ≤ ENNReal.ofReal (Real.exp 1 * gE t ν ν) := by
  have h := ub_ball_gen ν (g := fun q : E m × E m ↦ Real.exp (-‖q.1 - q.2‖ ^ 2 / (2 * t ^ 2)))
    (c := Real.exp 1) (t := t) (ub_gauss_cont t) (fun q ↦ (Real.exp_pos _).le) (ub_gauss_le t)
    (Real.exp_pos 1).le (ub_gauss_near ht)
  unfold gE
  exact h

private theorem ub_tsum {a : ℕ → ℝ≥0∞} {C r : ℝ} (hC : 0 ≤ C) (h0 : 0 ≤ r) (h1 : r < 1)
    (h : ∀ j, a j ≤ ENNReal.ofReal (C * r ^ j)) : ∑' j, a j ≠ ∞ := by
  have hs : Summable fun j : ℕ ↦ C * r ^ j := (summable_geometric_of_lt_one h0 h1).mul_left C
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg hC (pow_nonneg h0 j)) hs]
  exact ENNReal.ofReal_ne_top

private theorem ub_pos {α : Type*} [MeasurableSpace α] {μ : Measure α} (h0 : μ ≠ 0)
    {T : ℕ → Set α} (h : ∀ᵐ z ∂μ, ∃ i, z ∈ T i) : ∃ i, μ (T i) ≠ 0 := by
  by_contra hc
  have hc' : ∀ i, μ (T i) = 0 := fun i ↦ by_contra fun hi ↦ hc ⟨i, hi⟩
  apply h0
  rw [← Measure.measure_univ_eq_zero]
  refine measure_mono_null (t := (⋃ i, T i) ∪ {z | ¬ ∃ i, z ∈ T i}) ?_
    (measure_union_null (measure_iUnion_null hc') (ae_iff.1 h))
  intro z _
  by_cases hz : ∃ i, z ∈ T i
  · exact Or.inl (mem_iUnion.2 hz)
  · exact Or.inr hz

private theorem ub_PA_eq {k : ℕ} (A : Mat k m) (z : Z k m) :
    PA A z = WithLp.toLp 2 fun i ↦ z.2 i - ∑ j, A i j * z.1 j := by
  ext i
  first
    | rfl
    | simp [PA, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem ub_meas_coord {n : ℕ} (i : Fin n) : Measurable fun x : E n ↦ x i :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))

private theorem ub_meas_entry {k : ℕ} (i : Fin m) (j : Fin k) :
    Measurable fun A : Mat k m ↦ A i j := by
  have h : Measurable fun A : Fin m → Fin k → ℝ ↦ A i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact h

private theorem ub_meas_PA {k : ℕ} : Measurable fun q : Mat k m × Z k m ↦ PA q.1 q.2 := by
  have h : (fun q : Mat k m × Z k m ↦ PA q.1 q.2) =
      fun q ↦ WithLp.toLp 2 (fun i ↦ q.2.2 i - ∑ j, q.1 i j * q.2.1 j) :=
    funext fun q ↦ ub_PA_eq q.1 q.2
  rw [h]
  refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (measurable_pi_iff.2 fun i ↦ ?_)
  refine ((ub_meas_coord i).comp (measurable_snd.comp measurable_snd)).sub
    (Finset.measurable_fun_sum _ fun j _ ↦ ?_)
  exact ((ub_meas_entry i j).comp measurable_fst).mul
    ((ub_meas_coord j).comp (measurable_fst.comp measurable_snd))

private theorem ub_meas_PA' {k : ℕ} (A : Mat k m) : Measurable (PA A : Z k m → E m) :=
  ub_meas_PA.comp (measurable_const.prodMk measurable_id)

private theorem ub_meas_cell {k : ℕ} (j : ℕ) :
    Measurable (cell j : Z k m → (Fin k → ℤ) × (Fin m → ℤ)) := by
  have h : Measurable fun z : Z k m ↦ ((fun i ↦ ⌊(2 : ℝ) ^ j * z.1 i⌋ : Fin k → ℤ),
      (fun i ↦ ⌊(2 : ℝ) ^ j * z.2 i⌋ : Fin m → ℤ)) := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_) (measurable_pi_iff.2 fun i ↦ ?_)
    · exact Int.measurable_floor.comp
        (measurable_const.mul ((ub_meas_coord i).comp measurable_fst))
    · exact Int.measurable_floor.comp
        (measurable_const.mul ((ub_meas_coord i).comp measurable_snd))
  exact h

private theorem ub_meas_cellset {k : ℕ} (j : ℕ) (S : Set ((Fin k → ℤ) × (Fin m → ℤ))) :
    MeasurableSet {z : Z k m | cell j z ∈ S} :=
  ub_meas_cell j (Set.to_countable S).measurableSet

private theorem ub_meas_cube {k : ℕ} (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube j q : Set (Z k m)) :=
  ub_meas_cellset j {q}

/-- The points all of whose small cubes from level `i` on are heavy. -/
private def ubT {k : ℕ} (μ : Measure (Z k m)) (p : ℝ) (i : ℕ) : Set (Z k m) :=
  {z | ∀ j : ℕ, i ≤ j → (2 : ℝ) ^ (-(j : ℝ) * p) ≤ μ.real (cube j (cell j z))}

private theorem ub_mem_T {k : ℕ} {μ : Measure (Z k m)} {p : ℝ} {i : ℕ} {z : Z k m} :
    z ∈ ubT μ p i ↔
      ∀ j : ℕ, i ≤ j → (2 : ℝ) ^ (-(j : ℝ) * p) ≤ μ.real (cube j (cell j z)) := Iff.rfl

private theorem ub_meas_T {k : ℕ} (μ : Measure (Z k m)) (p : ℝ) (i : ℕ) :
    MeasurableSet (ubT μ p i) := by
  have h : ubT μ p i = ⋂ j : ℕ, ⋂ _ : i ≤ j, {z : Z k m | cell j z ∈
      {q | (2 : ℝ) ^ (-(j : ℝ) * p) ≤ μ.real (cube j q)}} := by
    ext z
    constructor
    · intro h
      exact mem_iInter.2 fun j ↦ mem_iInter.2 fun hj ↦ ub_mem_T.1 h j hj
    · intro h
      exact ub_mem_T.2 fun j hj ↦ mem_iInter.1 (mem_iInter.1 h j) hj
  rw [h]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ub_meas_cellset j _

private theorem ub_floor (j R : ℕ) {x : ℝ} (hx : |x| ≤ R) :
    ⌊(2 : ℝ) ^ j * x⌋ ∈ Finset.Icc (-((2 ^ j * R : ℕ) : ℤ)) ((2 ^ j * R : ℕ) : ℤ) := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨h3, h4⟩ := abs_le.1 hx
  have h5 := mul_le_mul_of_nonneg_left h3 h2.le
  have h6 := mul_le_mul_of_nonneg_left h4 h2.le
  rw [Finset.mem_Icc, Int.le_floor, Int.floor_le_iff]
  push_cast
  constructor <;> linarith

private theorem ub_count {k : ℕ} {K : Set (Z k m)} (hK : IsCompact K) : ∃ R : ℕ, ∀ j : ℕ,
    ∃ P : Finset ((Fin k → ℤ) × (Fin m → ℤ)), (∀ z ∈ K, cell j z ∈ P) ∧
      (P.card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ (k + m) * ((2 : ℝ) ^ j) ^ (k + m) := by
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hrR⟩ := exists_nat_ge r
  refine ⟨R, fun j ↦ ?_⟩
  let I : Finset ℤ := Finset.Icc (-((2 ^ j * R : ℕ) : ℤ)) ((2 ^ j * R : ℕ) : ℤ)
  have hI : I.card = 2 * (2 ^ j * R) + 1 := by
    show (Finset.Icc (-((2 ^ j * R : ℕ) : ℤ)) ((2 ^ j * R : ℕ) : ℤ)).card = _
    rw [Int.card_Icc]
    generalize 2 ^ j * R = N
    omega
  refine ⟨(Fintype.piFinset fun _ : Fin k ↦ I) ×ˢ (Fintype.piFinset fun _ : Fin m ↦ I), ?_, ?_⟩
  · intro z hz
    have hz1 : ‖z‖ ≤ (R : ℝ) := (hr z hz).trans hrR
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_,
      Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    · refine ub_floor j R (x := z.1 i) ?_
      have h1 : ‖z.1 i‖ ≤ ‖z.1‖ := PiLp.norm_apply_le z.1 i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((norm_fst_le z).trans hz1)
    · refine ub_floor j R (x := z.2 i) ?_
      have h1 : ‖z.2 i‖ ≤ ‖z.2‖ := PiLp.norm_apply_le z.2 i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((norm_snd_le z).trans hz1)
  · rw [Finset.card_product, Fintype.card_piFinset_const, Fintype.card_piFinset_const, hI,
      ← pow_add, ← mul_pow]
    push_cast
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith

private theorem ub_pow1 (n j : ℕ) (a η : ℝ) (ha : a = n) :
    ((2 : ℝ) ^ j) ^ n * (2 : ℝ) ^ (-(j : ℝ) * (a + η)) = ((2 : ℝ) ^ (-η)) ^ j := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have e1 : ((2 : ℝ) ^ j) ^ n = (2 : ℝ) ^ ((j : ℝ) * n) := by
    rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (j * n), Nat.cast_mul]
  have e2 : ((2 : ℝ) ^ (-η)) ^ j = (2 : ℝ) ^ (-η * j) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-η)) j, ← Real.rpow_mul h2.le]
  rw [e1, e2, ← Real.rpow_add h2, ha]
  congr 1
  ring

/-- Almost every point has only heavy cubes from some level on. -/
private theorem ub_ae_T {k : ℕ} {K : Set (Z k m)} (hK : IsCompact K) {μ : Measure (Z k m)}
    [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ z ∂μ, ∃ i, z ∈ ubT μ ((k : ℝ) + m + η) i := by
  classical
  obtain ⟨R, hR⟩ := ub_count hK
  let S : ℕ → Set (Z k m) := fun j ↦
    {z | μ.real (cube j (cell j z)) < (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + η))}
  have hS : ∀ j, μ (S j) ≤
      ENNReal.ofReal ((2 * (R : ℝ) + 1) ^ (k + m) * ((2 : ℝ) ^ (-η)) ^ j) := by
    intro j
    obtain ⟨P, hP, hc⟩ := hR j
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + η)) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    obtain ⟨L, hL⟩ : ∃ L : Finset ((Fin k → ℤ) × (Fin m → ℤ)),
        L = P.filter (fun q ↦ μ.real (cube j q) < u) := ⟨_, rfl⟩
    have hsub : S j ⊆ Kᶜ ∪ ⋃ q ∈ L, cube j q := by
      intro z hz
      by_cases hzK : z ∈ K
      · right
        have hz' : μ.real (cube j (cell j z)) < u := by rw [hu]; exact hz
        have hzL : cell j z ∈ L := by
          rw [hL]
          exact Finset.mem_filter.2 ⟨hP z hzK, hz'⟩
        exact mem_iUnion₂.2 ⟨cell j z, hzL, rfl⟩
      · exact Or.inl hzK
    have hq : ∀ q ∈ L, μ (cube j q) ≤ ENNReal.ofReal u := by
      intro q hq
      rw [hL] at hq
      rw [← ofReal_measureReal (measure_ne_top μ (cube j q))]
      exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.1 hq).2.le
    have hcard : (L.card : ℝ) ≤ (P.card : ℝ) := by
      rw [hL]
      exact_mod_cast Finset.card_filter_le _ _
    calc μ (S j) ≤ μ (Kᶜ ∪ ⋃ q ∈ L, cube j q) := measure_mono hsub
      _ ≤ μ Kᶜ + μ (⋃ q ∈ L, cube j q) := measure_union_le _ _
      _ = μ (⋃ q ∈ L, cube j q) := by rw [hμK, zero_add]
      _ ≤ ∑ q ∈ L, μ (cube j q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ L, ENNReal.ofReal u := Finset.sum_le_sum hq
      _ = ENNReal.ofReal ((L.card : ℝ) * u) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((2 * (R : ℝ) + 1) ^ (k + m) * ((2 : ℝ) ^ (-η)) ^ j) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← ub_pow1 (k + m) j ((k : ℝ) + m) η (Nat.cast_add k m).symm, ← hu, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcard.trans hc) hu0
  have hr1 : (2 : ℝ) ^ (-η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum := ub_tsum (by positivity) (by positivity) hr1 hS
  filter_upwards [ae_eventually_notMem hsum] with z hz
  obtain ⟨i, hi⟩ := eventually_atTop.1 hz
  exact ⟨i, ub_mem_T.2 fun j hj ↦ not_lt.1 (hi j hj)⟩

private theorem ub_avg_apply {k : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    {S : Set (Z k m)} (hS : MeasurableSet S) :
    avg σ S = ∫⁻ A in box k m 1, σ A S :=
  Measure.bind_apply hS σ.measurable.aemeasurable

private theorem ub_avg_finite {k : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    (h : ∀ A, σ A univ ≤ 1) : IsFiniteMeasure (avg σ) := by
  refine ⟨?_⟩
  rw [ub_avg_apply σ MeasurableSet.univ]
  calc ∫⁻ A in box k m 1, σ A univ ≤ ∫⁻ _A in box k m 1, (1 : ℝ≥0∞) := lintegral_mono h
    _ = (volume : Measure (Mat k m)) (box k m 1) := by
        rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ < ∞ := ub_box

private theorem ub_avg_K {k : ℕ} {K : Set (Z k m)} (hK : IsCompact K) {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ) :
    avg σ Kᶜ = 0 := by
  rw [ub_avg_apply σ hK.isClosed.measurableSet.compl]
  have h : ∀ A, σ A Kᶜ = 0 := by
    intro A
    obtain ⟨F, _, hF, h0⟩ := hσ.carrier A
    exact measure_mono_null (compl_subset_compl.2 fun z hz ↦ (hF hz).1) h0
  simp [h]

private theorem ub_testFamily {k : ℕ} {K : Set (Z k m)} {s : ℝ}
    {σ σ' : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ)
    (h : ∀ A, σ' A ≤ σ A) : TestFamily K s σ' where
  mass_le A := (Measure.le_iff'.1 (h A) univ).trans (hσ.mass_le A)
  frost A := fun x r hr ↦ (Measure.le_iff'.1 (h A) _).trans (hσ.frost A x r hr)
  carrier A := by
    obtain ⟨F, h1, h2, h3⟩ := hσ.carrier A
    exact ⟨F, h1, h2, nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 (h A) _).trans h3.le)⟩
  chart A hA := by
    have h1 := Measure.le_iff'.1 (h A) univ
    rw [hσ.chart A hA] at h1
    exact Measure.measure_univ_eq_zero.1 (nonpos_iff_eq_zero.1 (h1.trans (by simp)))
/-- Restriction of a kernel to the sections of a measurable set. -/
private noncomputable def ubSec {k : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsFiniteKernel σ] {W : Set (Mat k m × Z k m)} (hW : MeasurableSet W) :
    ProbabilityTheory.Kernel (Mat k m) (Z k m) where
  toFun A := (σ A).restrict (Prod.mk A ⁻¹' W)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
    simp_rw [Measure.restrict_apply ht]
    exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := σ)
      ((measurable_snd ht).inter hW)

private theorem ub_sec_apply {k : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsFiniteKernel σ] {W : Set (Mat k m × Z k m)} (hW : MeasurableSet W)
    (A : Mat k m) : ubSec σ hW A = (σ A).restrict (Prod.mk A ⁻¹' W) := rfl

private theorem ub_pos_sec {k : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsFiniteKernel σ] (h1 : avg σ ≠ 0) {W : ℕ → Set (Mat k m × Z k m)}
    (hW : ∀ N, MeasurableSet (W N))
    (hae : ∀ᵐ A ∂((volume : Measure (Mat k m)).restrict (box k m 1)),
      ∀ᵐ z ∂σ A, ∃ N, (A, z) ∈ W N) :
    ∃ N, avg (ubSec σ (hW N)) ≠ 0 := by
  by_contra hc
  have hc' : ∀ N, avg (ubSec σ (hW N)) = 0 := fun N ↦ by_contra fun h ↦ hc ⟨N, h⟩
  have h2 : ∀ N, ∀ᵐ A ∂((volume : Measure (Mat k m)).restrict (box k m 1)),
      σ A (Prod.mk A ⁻¹' W N) = 0 := by
    intro N
    have h3 : ∫⁻ A in box k m 1, ubSec σ (hW N) A univ = 0 :=
      (ub_avg_apply (ubSec σ (hW N)) MeasurableSet.univ).symm.trans
        (Measure.measure_univ_eq_zero.2 (hc' N))
    rw [lintegral_eq_zero_iff ((ubSec σ (hW N)).measurable_coe MeasurableSet.univ)] at h3
    filter_upwards [h3] with A hA
    have hA' : ubSec σ (hW N) A univ = 0 := hA
    rwa [ub_sec_apply, Measure.restrict_apply_univ] at hA'
  apply h1
  rw [← Measure.measure_univ_eq_zero, ub_avg_apply σ MeasurableSet.univ,
    lintegral_eq_zero_iff (σ.measurable_coe MeasurableSet.univ)]
  filter_upwards [hae, ae_all_iff.2 h2] with A hA hB
  show σ A univ = 0
  by_contra hne
  obtain ⟨N, hN⟩ := ub_pos (μ := σ A) (T := fun N ↦ Prod.mk A ⁻¹' W N)
    (fun h ↦ hne (Measure.measure_univ_eq_zero.2 h)) hA
  exact hN (hB N)

/-- The pairs of a matrix and a point whose projected balls are small from level `N` on. -/
private def ubW {k : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)) (a : ℝ) (N : ℕ) :
    Set (Mat k m × Z k m) :=
  {q | ∀ j : ℕ, N ≤ j → σ q.1 {z' | dist (PA q.1 z') (PA q.1 q.2) ≤ (2 : ℝ)⁻¹ ^ j} ≤
    ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ a)}

private theorem ub_mem_W {k : ℕ} {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} {a : ℝ} {N : ℕ}
    {q : Mat k m × Z k m} : q ∈ ubW σ a N ↔
      ∀ j : ℕ, N ≤ j → σ q.1 {z' | dist (PA q.1 z') (PA q.1 q.2) ≤ (2 : ℝ)⁻¹ ^ j} ≤
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ a) := Iff.rfl

private theorem ub_meas_W {k : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsFiniteKernel σ] (a : ℝ) (N : ℕ) : MeasurableSet (ubW σ a N) := by
  have hF : ∀ r : ℝ, Measurable fun q : Mat k m × Z k m ↦
      σ q.1 {z' | dist (PA q.1 z') (PA q.1 q.2) ≤ r} := by
    intro r
    have ht : MeasurableSet {x : (Mat k m × Z k m) × Z k m |
        dist (PA x.1.1 x.2) (PA x.1.1 x.1.2) ≤ r} := by
      refine measurableSet_le (Measurable.dist ?_ ?_) measurable_const
      · exact ub_meas_PA.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      · exact ub_meas_PA.comp measurable_fst
    exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
      (κ := ProbabilityTheory.Kernel.comap σ (Prod.fst : Mat k m × Z k m → Mat k m)
        measurable_fst) ht
  have h : ubW σ a N = ⋂ j : ℕ, ⋂ _ : N ≤ j, {q : Mat k m × Z k m |
      σ q.1 {z' | dist (PA q.1 z') (PA q.1 q.2) ≤ (2 : ℝ)⁻¹ ^ j} ≤
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ a)} := by
    ext q
    constructor
    · intro h
      exact mem_iInter.2 fun j ↦ mem_iInter.2 fun hj ↦ ub_mem_W.1 h j hj
    · intro h
      exact ub_mem_W.2 fun j hj ↦ mem_iInter.1 (mem_iInter.1 h j) hj
  rw [h]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (hF _) measurable_const

/-- Markov's inequality for the masses of balls of one radius. -/
private theorem ub_markov (ν : Measure (E m)) [IsFiniteMeasure ν] {e a C' t : ℝ} (ht : 0 < t)
    (h : gE t ν ν ≤ C' * t ^ e) :
    ν {x | ENNReal.ofReal (t ^ a) ≤ ν (Metric.closedBall x t)} ≤
      ENNReal.ofReal ((Real.exp 1 * |C'|) * t ^ (e - a)) := by
  have hm : Measurable fun x : E m ↦ ν (Metric.closedBall x t) := by
    have hs : MeasurableSet {q : E m × E m | dist q.2 q.1 ≤ t} :=
      measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
    exact measurable_measure_prodMk_left hs
  have hu : 0 < t ^ a := Real.rpow_pos_of_pos ht a
  have hv : 0 < t ^ e := Real.rpow_pos_of_pos ht e
  obtain ⟨B, hB⟩ : ∃ B : Set (E m),
      B = {x | ENNReal.ofReal (t ^ a) ≤ ν (Metric.closedBall x t)} := ⟨_, rfl⟩
  have h1 : ENNReal.ofReal (t ^ a) * ν B ≤ ENNReal.ofReal (Real.exp 1 * gE t ν ν) := by
    rw [hB]
    exact (mul_meas_ge_le_lintegral hm (ENNReal.ofReal (t ^ a))).trans (ub_ball_le_gE ν ht)
  have h2 : Real.exp 1 * gE t ν ν ≤ Real.exp 1 * (|C'| * t ^ e) := by
    refine mul_le_mul_of_nonneg_left (h.trans ?_) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hv.le
  have h3 : ENNReal.ofReal (t ^ a * ν.real B) ≤
      ENNReal.ofReal (Real.exp 1 * (|C'| * t ^ e)) := by
    rw [ENNReal.ofReal_mul hu.le, ofReal_measureReal (measure_ne_top ν B)]
    exact h1.trans (ENNReal.ofReal_le_ofReal h2)
  have h4 : t ^ a * ν.real B ≤ Real.exp 1 * (|C'| * t ^ e) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [← hB, ← ofReal_measureReal (measure_ne_top ν B)]
  refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (h4.trans_eq ?_) hu)
  have e2 : t ^ e = t ^ a * t ^ (e - a) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [e2]
  ring

/-- Markov and Borel--Cantelli for the masses of dyadic balls. -/
private theorem ub_ae_ball (ν : Measure (E m)) [IsFiniteMeasure ν] {e a C' : ℝ} (hae : a < e)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → gE t ν ν ≤ C' * t ^ e) :
    ∀ᵐ x ∂ν, ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      ν (Metric.closedBall x ((2 : ℝ)⁻¹ ^ j)) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ a) := by
  let B : ℕ → Set (E m) := fun j ↦
    {x | ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ a) ≤ ν (Metric.closedBall x ((2 : ℝ)⁻¹ ^ j))}
  have hB : ∀ j, ν (B j) ≤
      ENNReal.ofReal ((Real.exp 1 * |C'|) * ((2 : ℝ)⁻¹ ^ (e - a)) ^ j) := by
    intro j
    have ht : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
    have ht1 : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e1 : ((2 : ℝ)⁻¹ ^ (e - a)) ^ j = ((2 : ℝ)⁻¹ ^ j) ^ (e - a) :=
      Real.rpow_pow_comm (by norm_num) _ _
    rw [e1]
    exact ub_markov ν ht (h _ ht ht1)
  have hr1 : (2 : ℝ)⁻¹ ^ (e - a) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hsum := ub_tsum (by positivity) (by positivity) hr1 hB
  filter_upwards [ae_eventually_notMem hsum] with x hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  exact ⟨N, fun j hj ↦ le_of_lt (not_le.1 (hN j hj))⟩

/-- One good matrix: almost every point has small projected balls from some level on. -/
private theorem ub_one {k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 100)
    {K : Set (Z k m)} (hK : IsCompact K) {s C : ℝ} (hs : (m : ℝ) + k / 2 - δ ≤ s)
    {μ : Measure (Z k m)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0)
    (hμ : Frost μ ((m : ℝ) + k - δ) C) {A : Mat k m}
    (hA : GoodSource (k + m) μ ((m : ℝ) + k - δ) A) {τ₀ : Measure (Z k m)} (h1 : τ₀ univ ≤ 1)
    (hf : Frost τ₀ s 1) (hcar : ∃ F, IsCompact F ∧ F ⊆ sing A K ∧ τ₀ Fᶜ = 0) (i : ℕ)
    {τ : Measure (Z k m)} (hτ : τ = τ₀.restrict (ubT μ ((k : ℝ) + m + δ / 100) i)) :
    ∀ᵐ z ∂τ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      τ {z' | dist (PA A z') (PA A z) ≤ (2 : ℝ)⁻¹ ^ j} ≤
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ ((m : ℝ) - 6 * δ)) := by
  by_cases h0 : τ = 0
  · rw [h0, ae_zero]
    exact Filter.eventually_bot
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  haveI : IsFiniteMeasure τ₀ := ⟨h1.trans_lt ENNReal.one_lt_top⟩
  haveI hfin : IsFiniteMeasure τ := by rw [hτ]; infer_instance
  have hle : ∀ S, τ S ≤ τ₀ S := by
    intro S
    rw [hτ]
    exact Measure.le_iff'.1 Measure.restrict_le_self S
  have hone : OneMatrix K μ τ A s ((m : ℝ) + k - δ) ((k : ℝ) + m + δ / 100) (δ / 100) C i :=
    { compact := hK
      finite_source := inferInstance
      source_carrier := hμK
      source_frost := hμ
      source_good := hA
      finite_test := hfin
      test_ne_zero := h0
      test_carrier := by
        obtain ⟨F, hF1, hF2, hF3⟩ := hcar
        exact ⟨F, hF1, hF2, nonpos_iff_eq_zero.1 ((hle _).trans hF3.le)⟩
      test_frost := fun x r hr ↦ (hle _).trans (hf x r hr)
      dim_le := by linarith
      all_scales := by
        intro j hj q hq
        by_contra hlt
        apply hq
        rw [hτ, Measure.restrict_apply (ub_meas_cube j q)]
        have he : cube j q ∩ ubT μ ((k : ℝ) + m + δ / 100) i = ∅ := by
          refine eq_empty_of_forall_notMem fun z hz ↦ hlt ?_
          have hc : cell j z = q := hz.1
          have h3 := ub_mem_T.1 hz.2 j hj
          rwa [hc] at h3
        rw [he, measure_empty]
      often := by
        rw [hτ]
        filter_upwards [ae_restrict_mem (ub_meas_T μ ((k : ℝ) + m + δ / 100) i)] with z hz
        have h3 : ∀ᶠ j : ℕ in atTop, z ∈ heavy μ j ((k : ℝ) + m + δ / 100) :=
          (eventually_ge_atTop i).mono fun j hj ↦ ub_mem_T.1 hz j hj
        exact h3.frequently }
  obtain ⟨C', hC'⟩ := corr_lower hk hm (by positivity) (by linarith) hone
  have hPA := ub_meas_PA' (k := k) A
  haveI : IsFiniteMeasure (τ.map (PA A)) := Measure.isFiniteMeasure_map τ (PA A)
  have hball := ub_ae_ball (τ.map (PA A)) (a := (m : ℝ) - 6 * δ) (by linarith) hC'
  filter_upwards [ae_of_ae_map hPA.aemeasurable hball] with z hz
  obtain ⟨N, hN⟩ := hz
  refine ⟨N, fun j hj ↦ ?_⟩
  have h3 := hN j hj
  rw [Measure.map_apply hPA Metric.isClosed_closedBall.measurableSet] at h3
  exact h3

/-- From dyadic balls centred at carrier points to all balls. -/
private theorem ub_uniform {k : ℕ} {A : Mat k m} {τ τ' : Measure (Z k m)}
    (hle : ∀ S, τ' S ≤ τ S) (h1 : τ univ ≤ 1) {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {N : ℕ}
    {S : Set (Z k m)} (hS : τ' Sᶜ = 0)
    (hW : ∀ z ∈ S, ∀ j : ℕ, N ≤ j → τ {z' | dist (PA A z') (PA A z) ≤ (2 : ℝ)⁻¹ ^ j} ≤
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ a)) (p : E m) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    τ' (PA A ⁻¹' Metric.closedBall p t) ≤
      ENNReal.ofReal (((4 : ℝ) ^ a + ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b)) * t ^ b) := by
  have htb : 0 < t ^ b := Real.rpow_pos_of_pos ht b
  have h4 : (0 : ℝ) < 4 ^ a := by positivity
  have hr0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (N + 1) := by positivity
  have hrb : 0 < ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b) := Real.rpow_pos_of_pos hr0 _
  by_cases hsmall : t ≤ (2 : ℝ)⁻¹ ^ (N + 1)
  swap
  · have hlt := not_le.1 hsmall
    have h5 : (1 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b) * t ^ b := by
      have h6 : ((2 : ℝ)⁻¹ ^ (N + 1)) ^ b ≤ t ^ b := Real.rpow_le_rpow hr0.le hlt.le hb.le
      have h7 : ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b) * ((2 : ℝ)⁻¹ ^ (N + 1)) ^ b = 1 := by
        rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
      calc (1 : ℝ) = ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b) * ((2 : ℝ)⁻¹ ^ (N + 1)) ^ b := h7.symm
        _ ≤ ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b) * t ^ b := mul_le_mul_of_nonneg_left h6 hrb.le
    have h6 : (1 : ℝ) ≤ ((4 : ℝ) ^ a + ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b)) * t ^ b :=
      h5.trans (mul_le_mul_of_nonneg_right (by linarith) htb.le)
    calc τ' (PA A ⁻¹' Metric.closedBall p t) ≤ τ (PA A ⁻¹' Metric.closedBall p t) := hle _
      _ ≤ τ univ := measure_mono (subset_univ _)
      _ ≤ 1 := h1
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (((4 : ℝ) ^ a + ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b)) * t ^ b) :=
          ENNReal.ofReal_le_ofReal h6
  by_cases hne : ∃ z ∈ S, PA A z ∈ Metric.closedBall p t
  swap
  · have hSc : PA A ⁻¹' Metric.closedBall p t ⊆ Sᶜ := by
      intro z hz
      exact mem_compl fun hzS ↦ hne ⟨z, hzS, hz⟩
    have h0 : τ' (PA A ⁻¹' Metric.closedBall p t) = 0 := measure_mono_null hSc hS
    rw [h0]
    simp
  obtain ⟨z, hzS, hz⟩ := hne
  have hz' : dist (PA A z) p ≤ t := Metric.mem_closedBall.1 hz
  have h2N : 2 * t ≤ (2 : ℝ)⁻¹ ^ N := by
    rw [pow_succ] at hsmall
    linarith
  have h21 : 2 * t ≤ 1 := h2N.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (y := (2 : ℝ)⁻¹)
    (by linarith : 0 < 2 * t) h21 (by norm_num) (by norm_num)
  have hNn : N ≤ n := by
    by_contra hlt
    have h8 : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hn4 : (2 : ℝ)⁻¹ ^ n ≤ 4 * t := by
    rw [pow_succ] at hn1
    linarith
  have hsub : PA A ⁻¹' Metric.closedBall p t ⊆
      {z' | dist (PA A z') (PA A z) ≤ (2 : ℝ)⁻¹ ^ n} := by
    intro w hw
    have hw' : dist (PA A w) p ≤ t := Metric.mem_closedBall.1 hw
    have h9 : dist (PA A w) (PA A z) ≤ dist (PA A w) p + dist (PA A z) p :=
      dist_triangle_right _ _ _
    show dist (PA A w) (PA A z) ≤ (2 : ℝ)⁻¹ ^ n
    linarith
  have hreal : ((2 : ℝ)⁻¹ ^ n) ^ a ≤
      ((4 : ℝ) ^ a + ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b)) * t ^ b := by
    have h10 : ((2 : ℝ)⁻¹ ^ n) ^ a ≤ (4 * t) ^ a :=
      Real.rpow_le_rpow (by positivity) hn4 (by linarith)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) ht.le] at h10
    have h11 : t ^ a ≤ t ^ b := Real.rpow_le_rpow_of_exponent_ge ht ht1 hab
    have h12 : (4 : ℝ) ^ a * t ^ a ≤ 4 ^ a * t ^ b := mul_le_mul_of_nonneg_left h11 h4.le
    have h13 : 0 ≤ ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b) * t ^ b := by positivity
    rw [add_mul]
    linarith
  calc τ' (PA A ⁻¹' Metric.closedBall p t) ≤ τ (PA A ⁻¹' Metric.closedBall p t) := hle _
    _ ≤ τ {z' | dist (PA A z') (PA A z) ≤ (2 : ℝ)⁻¹ ^ n} := measure_mono hsub
    _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ a) := hW z hzS n hNn
    _ ≤ ENNReal.ofReal (((4 : ℝ) ^ a + ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-b)) * t ^ b) :=
        ENNReal.ofReal_le_ofReal hreal

/-- (8.2): after a restriction the projected tests have a uniform ball exponent close to `m`. -/
theorem upper_base {k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 100)
    {K : Set (Z k m)} (hK : IsCompact K) {s C : ℝ} (hs : (m : ℝ) + k / 2 - δ ≤ s)
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ) (h0 : avg σ ≠ 0)
    (hμ : Frost (avg σ) ((m : ℝ) + k - δ) C) :
    ∃ (σ' : ProbabilityTheory.Kernel (Mat k m) (Z k m)) (C' : ℝ), SubFamily σ' σ ∧
      TestFamily K s σ' ∧ avg σ' ≠ 0 ∧ ∀ A, ∀ p : E m, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ((σ' A).map (PA A)) (Metric.closedBall p t) ≤ ENNReal.ofReal (C' * t ^ ((m : ℝ) - 7 * δ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  haveI : ProbabilityTheory.IsFiniteKernel σ := ⟨⟨1, ENNReal.one_lt_top, hσ.mass_le⟩⟩
  haveI := ub_avg_finite σ hσ.mass_le
  have hμK := ub_avg_K hK hσ
  obtain ⟨i, hi⟩ := ub_pos h0 (ub_ae_T hK hμK (by positivity : 0 < δ / 100))
  have hT := ub_meas_T (avg σ) ((k : ℝ) + m + δ / 100) i
  obtain ⟨σ₁, hσ₁f, hσ₁⟩ : ∃ σ₁ : ProbabilityTheory.Kernel (Mat k m) (Z k m),
      ProbabilityTheory.IsFiniteKernel σ₁ ∧
        ∀ A, σ₁ A = (σ A).restrict (ubT (avg σ) ((k : ℝ) + m + δ / 100) i) :=
    ⟨σ.restrict hT, inferInstance, fun A ↦ ProbabilityTheory.Kernel.restrict_apply σ hT A⟩
  haveI := hσ₁f
  have hσ₁le : ∀ A S, σ₁ A S ≤ σ A S := by
    intro A S
    rw [hσ₁ A]
    exact Measure.le_iff'.1 Measure.restrict_le_self S
  have h1 : avg σ₁ ≠ 0 := by
    intro h
    apply hi
    have h2 : avg σ₁ univ = 0 := Measure.measure_univ_eq_zero.2 h
    rw [ub_avg_apply σ₁ MeasurableSet.univ] at h2
    rw [ub_avg_apply σ hT]
    refine Eq.trans (lintegral_congr fun A ↦ ?_) h2
    rw [hσ₁ A, Measure.restrict_apply_univ]
  have hgood := ae_goodSource hk hm (by linarith : (m : ℝ) < (m : ℝ) + k - δ) hμ (k + m) (by omega)
  have hae : ∀ᵐ A ∂((volume : Measure (Mat k m)).restrict (box k m 1)),
      ∀ᵐ z ∂σ₁ A, ∃ N, (A, z) ∈ ubW σ₁ ((m : ℝ) - 6 * δ) N := by
    filter_upwards [ae_restrict_of_ae hgood] with A hA
    exact ub_one hk hm hδ hδ1 hK hs hμK hμ hA (hσ.mass_le A) (hσ.frost A) (hσ.carrier A) i (hσ₁ A)
  obtain ⟨N, hN⟩ := ub_pos_sec σ₁ h1 (fun N ↦ ub_meas_W σ₁ ((m : ℝ) - 6 * δ) N) hae
  have hWN := ub_meas_W σ₁ ((m : ℝ) - 6 * δ) N
  have hle' : ∀ A S, ubSec σ₁ hWN A S ≤ σ₁ A S := by
    intro A S
    rw [ub_sec_apply]
    exact Measure.le_iff'.1 Measure.restrict_le_self S
  have hsub : ∀ A, ubSec σ₁ hWN A ≤ σ A := fun A ↦
    Measure.le_iff'.2 fun S ↦ (hle' A S).trans (hσ₁le A S)
  refine ⟨ubSec σ₁ hWN,
    (4 : ℝ) ^ ((m : ℝ) - 6 * δ) + ((2 : ℝ)⁻¹ ^ (N + 1)) ^ (-((m : ℝ) - 7 * δ)),
    hsub, ub_testFamily hσ hsub, hN, ?_⟩
  intro A p t ht ht1
  rw [Measure.map_apply (ub_meas_PA' A) Metric.isClosed_closedBall.measurableSet]
  have hSm : MeasurableSet (Prod.mk A ⁻¹' ubW σ₁ ((m : ℝ) - 6 * δ) N) :=
    measurable_prodMk_left hWN
  refine ub_uniform (τ := σ₁ A) (S := Prod.mk A ⁻¹' ubW σ₁ ((m : ℝ) - 6 * δ) N) (hle' A)
    ((hσ₁le A univ).trans (hσ.mass_le A)) (by linarith) (by linarith) ?_ ?_ p ht ht1
  · rw [ub_sec_apply, Measure.restrict_apply hSm.compl, compl_inter_self, measure_empty]
  · intro z hz
    exact (ub_mem_W (q := (A, z))).1 hz

end KPlane
