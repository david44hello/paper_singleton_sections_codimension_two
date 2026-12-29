-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.HighStart
public import KPlaneVisibility.Pairing
public import KPlaneVisibility.RatioPairing
public import KPlaneVisibility.Cells
public import KPlaneVisibility.SelectionRel

/-!
# Projecting conditional averages along a line, near the top dimension

The bound from Theorem 7.1 that Section 8 uses, proved by iterating the pairing bound in the quotient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-! ### Powers of two -/

private lemma hp_rpow (j : ℕ) (x : ℝ) :
    ((2 : ℝ)⁻¹ ^ j) ^ x = (2 : ℝ) ^ (-(j : ℝ) * x) := by
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) j, ← Real.rpow_mul (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← neg_mul]

private lemma hp_geom (j : ℕ) (x : ℝ) :
    (2 : ℝ) ^ (-(j : ℝ) * x) = ((2 : ℝ) ^ (-x)) ^ j := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-x)) j, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma hp_mono (j : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (2 : ℝ) ^ (-(j : ℝ) * b) ≤ (2 : ℝ) ^ (-(j : ℝ) * a) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private lemma hp_add (j : ℕ) (a b : ℝ) :
    (2 : ℝ) ^ (-(j : ℝ) * a) * (2 : ℝ) ^ (-(j : ℝ) * b) = (2 : ℝ) ^ (-(j : ℝ) * (a + b)) := by
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

private lemma hp_pos (j : ℕ) (a : ℝ) : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ) * a) :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- A smaller exponent absorbs constants. -/
private lemma hp_absorb (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ i : ℕ in atTop, C * (2 : ℝ) ^ (-(i : ℝ) * b) ≤ (2 : ℝ) ^ (-(i : ℝ) * a) := by
  have h1 : Tendsto (fun i : ℕ ↦ C * ((2 : ℝ) ^ (-(b - a))) ^ i) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).const_mul C
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds (zero_lt_one' ℝ))] with i hi
  rw [← hp_geom] at hi
  have h2 := hp_add i a (b - a)
  rw [add_sub_cancel] at h2
  rw [← h2]
  nlinarith [hp_pos i a]

/-! ### Measurability -/

private lemma hp_meas_ball {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] (r : ℝ) :
    Measurable fun x : X ↦ ν (Metric.closedBall x r) := by
  have hs : MeasurableSet {p : X × X | dist p.2 p.1 ≤ r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact measurable_measure_prodMk_left hs

private lemma hp_meas_ev {X : Type*} [MeasurableSpace X] {P : ℕ → X → Prop}
    (h : ∀ i, MeasurableSet {x | P i x}) : MeasurableSet {x | ∀ᶠ i in atTop, P i x} := by
  have e : {x | ∀ᶠ i in atTop, P i x} = ⋃ n : ℕ, ⋂ i : ℕ, ⋂ _ : n ≤ i, {x | P i x} := by
    ext x
    simp [eventually_atTop]
  rw [e]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ h i

private lemma hp_cont_PA {k n : ℕ} (A : Mat k n) : Continuous (PA A : Z k n → E n) :=
  continuous_snd.sub
    ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)

/-! ### Points with a uniform ball bound -/

/-- The points where all dyadic balls satisfy the bound with exponent `a` and constant `n`. -/
private def hpT {N : ℕ} (ρ : Measure (E N)) (a : ℝ) (n : ℕ) : Set (E N) :=
  {y | ∀ i : ℕ, ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) ≤ n * (2 : ℝ) ^ (-(i : ℝ) * a)}

/-- Almost every point has local dimension at least `a`, with a constant. -/
private def hpH {N : ℕ} (ρ : Measure (E N)) (a : ℝ) : Prop := ∀ᵐ y ∂ρ, ∃ n, y ∈ hpT ρ a n

private lemma hpT_meas {N : ℕ} (ρ : Measure (E N)) [IsFiniteMeasure ρ] (a : ℝ) (n : ℕ) :
    MeasurableSet (hpT ρ a n) := by
  have e : hpT ρ a n = ⋂ i : ℕ,
      {y | ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) ≤ n * (2 : ℝ) ^ (-(i : ℝ) * a)} := by
    ext y
    simp [hpT]
  rw [e]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (hp_meas_ball ρ _).ennreal_toReal measurable_const

private lemma hpT_of_eventually {N : ℕ} (ρ : Measure (E N)) [IsFiniteMeasure ρ] {a D : ℝ} {y : E N}
    (h : ∀ᶠ i : ℕ in atTop,
      ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) ≤ D * (2 : ℝ) ^ (-(i : ℝ) * a)) :
    ∃ n, y ∈ hpT ρ a n := by
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 h
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i ∈ Finset.range i₀,
      ρ.real univ * ((2 : ℝ) ^ (-(i : ℝ) * a))⁻¹ := ⟨_, rfl⟩
  have hterm : ∀ i : ℕ, 0 ≤ ρ.real univ * ((2 : ℝ) ^ (-(i : ℝ) * a))⁻¹ := fun i ↦
    mul_nonneg measureReal_nonneg (inv_nonneg.2 (hp_pos i a).le)
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun i _ ↦ hterm i
  obtain ⟨n, hn⟩ := exists_nat_ge (|D| + S)
  refine ⟨n, fun i ↦ ?_⟩
  have hp := hp_pos i a
  rcases le_or_gt i₀ i with hi | hi
  · refine (hi₀ i hi).trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    linarith [le_abs_self D]
  · have h1 : ρ.real univ * ((2 : ℝ) ^ (-(i : ℝ) * a))⁻¹ ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun i : ℕ ↦ ρ.real univ * ((2 : ℝ) ^ (-(i : ℝ) * a))⁻¹)
        (fun i _ ↦ hterm i) (Finset.mem_range.2 hi)
    calc ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) ≤ ρ.real univ :=
          measureReal_mono (subset_univ _)
      _ = ρ.real univ * ((2 : ℝ) ^ (-(i : ℝ) * a))⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * a) := by
          rw [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
      _ ≤ n * (2 : ℝ) ^ (-(i : ℝ) * a) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D]) hp.le

private lemma hpH_zero {N : ℕ} (ρ : Measure (E N)) [IsFiniteMeasure ρ] : hpH ρ 0 := by
  refine Eventually.of_forall fun y ↦ hpT_of_eventually ρ (D := ρ.real univ)
    (Eventually.of_forall fun i ↦ ?_)
  rw [mul_zero, Real.rpow_zero, mul_one]
  exact measureReal_mono (subset_univ _)

private lemma hpH_mono {N : ℕ} {ρ : Measure (E N)} {a a' : ℝ} (h : a' ≤ a) (hH : hpH ρ a) :
    hpH ρ a' :=
  hH.mono fun _ ⟨n, hn⟩ ↦ ⟨n, fun i ↦ (hn i).trans
    (mul_le_mul_of_nonneg_left (hp_mono i h) (Nat.cast_nonneg n))⟩

/-- A measure below `ρ` that lives on `hpT ρ a n` has ball exponent `a` for all balls. -/
private lemma hp_ball {N : ℕ} {ρ ν : Measure (E N)} [IsFiniteMeasure ρ] (hνρ : ν ≤ ρ) {a : ℝ}
    (ha : 0 ≤ a) {n : ℕ} (hν : ν (hpT ρ a n)ᶜ = 0) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : E N, ∀ t : ℝ, 0 < t → ν (Metric.closedBall y t) ≤ ENNReal.ofReal (C * t ^ a) := by
  have hR : 0 ≤ ρ.real univ := measureReal_nonneg
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨(n + ρ.real univ) * (4 : ℝ) ^ a, by positivity, fun y t ht ↦ ?_⟩
  have h4 : (n + ρ.real univ) * (4 : ℝ) ^ a * t ^ a = (n + ρ.real univ) * (4 * t) ^ a := by
    rw [Real.mul_rpow (by norm_num) ht.le, mul_assoc]
  rw [h4]
  by_cases hne : (Metric.closedBall y t ∩ hpT ρ a n).Nonempty
  · obtain ⟨y₀, hy₀, hT⟩ := hne
    rcases le_or_gt (2 * t) 1 with h2 | h2
    · obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < 2 * t) h2
        (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
      have hsub : Metric.closedBall y t ⊆ Metric.closedBall y₀ ((2 : ℝ)⁻¹ ^ i) := by
        refine Metric.closedBall_subset_closedBall' ?_
        have := Metric.mem_closedBall'.1 hy₀
        linarith
      have h5 : (2 : ℝ)⁻¹ ^ i ≤ 4 * t := by
        rw [pow_succ] at hi1
        linarith
      calc ν (Metric.closedBall y t) ≤ ρ (Metric.closedBall y₀ ((2 : ℝ)⁻¹ ^ i)) :=
            (hνρ _).trans (measure_mono hsub)
        _ = ENNReal.ofReal (ρ.real (Metric.closedBall y₀ ((2 : ℝ)⁻¹ ^ i))) :=
            (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal ((n + ρ.real univ) * (4 * t) ^ a) := by
            refine ENNReal.ofReal_le_ofReal ((hT i).trans ?_)
            rw [← hp_rpow]
            exact mul_le_mul (by linarith) (Real.rpow_le_rpow (by positivity) h5 ha)
              (by positivity) (by positivity)
    · calc ν (Metric.closedBall y t) ≤ ρ univ := (hνρ _).trans (measure_mono (subset_univ _))
        _ = ENNReal.ofReal (ρ.real univ) := (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal ((n + ρ.real univ) * (4 * t) ^ a) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (1 : ℝ) ≤ (4 * t) ^ a := Real.one_le_rpow (by linarith) ha
            nlinarith
  · have hsub : Metric.closedBall y t ⊆ (hpT ρ a n)ᶜ := fun x hx hxT ↦ hne ⟨x, hx, hxT⟩
    rw [measure_mono_null hsub hν]
    exact zero_le

/-! ### The Gaussian energy -/

private lemma hp_gauss_int {m : ℕ} (ν : Measure (E m)) [IsFiniteMeasure ν] (t : ℝ) (x : E m) :
    Integrable (fun y : E m ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ν := by
  have hc : Continuous fun y : E m ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) :=
    Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private lemma hp_gauss_meas {m : ℕ} (ν : Measure (E m)) [IsFiniteMeasure ν] (t : ℝ) :
    StronglyMeasurable fun x : E m ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν := by
  have hc : Continuous fun p : E m × E m ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) :=
    Real.continuous_exp.comp
      (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _)
  exact hc.stronglyMeasurable.integral_prod_right

private lemma hp_gauss_le {m : ℕ} (ν : Measure (E m)) [IsFiniteMeasure ν] (t : ℝ) (x : E m) :
    ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν ≤ ν.real Set.univ := by
  calc ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν
      ≤ ∫ _ : E m, (1 : ℝ) ∂ν :=
        integral_mono (hp_gauss_int ν t x) (integrable_const 1) fun y ↦
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    _ = ν.real Set.univ := by simp

private lemma hp_summable (m : ℕ) {β : ℝ} (hβm : β ≤ m) :
    Summable fun L : ℕ ↦ Real.exp (-(L : ℝ) ^ 2 / 2) * ((L : ℝ) + 1) ^ β := by
  rw [← summable_nat_add_iff 1]
  set C_m : ℝ := (2 : ℝ) ^ m * ((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 2)
  have hdom : Summable fun k : ℕ ↦ C_m * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr h1).mul_left C_m
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hdom
  set x : ℝ := ((k + 1 : ℕ) : ℝ)
  have hx1 : 1 ≤ x := by dsimp only [x]; push_cast; linarith
  have hx0 : 0 < x := by linarith
  have h1 : (x + 1) ^ β ≤ (2 : ℝ) ^ m * x ^ m := by
    calc (x + 1) ^ β ≤ (x + 1) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hβm
      _ = (x + 1) ^ m := Real.rpow_natCast _ _
      _ ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = (2 : ℝ) ^ m * x ^ m := mul_pow _ _ _
  have h2 : Real.exp (-x ^ 2 / 2) ≤ ((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 2) / x ^ (m + 2) := by
    have hsq : x ≤ x ^ 2 := by nlinarith
    have hexp1 : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-x / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hfac : (x / 2) ^ (m + 2) / ((m + 2).factorial : ℝ) ≤ Real.exp (x / 2) :=
      Real.pow_div_factorial_le_exp (x / 2) (by positivity) (m + 2)
    have hinv : (Real.exp (x / 2))⁻¹ ≤ ((m + 2).factorial : ℝ) / (x / 2) ^ (m + 2) := by
      have h := inv_anti₀ (by positivity) hfac
      rwa [inv_div] at h
    have hrew : Real.exp (-x / 2) = (Real.exp (x / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have halg : ((m + 2).factorial : ℝ) / (x / 2) ^ (m + 2) =
        ((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 2) / x ^ (m + 2) := by
      rw [div_pow, div_div_eq_mul_div]
    linarith
  calc Real.exp (-x ^ 2 / 2) * (x + 1) ^ β
      ≤ (((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 2) / x ^ (m + 2)) * ((2 : ℝ) ^ m * x ^ m) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = C_m * (1 / x ^ 2) := by
        dsimp only [C_m]
        rw [pow_add x m 2]
        field_simp
        try ring

/-- A ball bound with exponent `β` gives the same exponent for the Gaussian energy. -/
private lemma hp_gE {m : ℕ} {ν : Measure (E m)} [IsFiniteMeasure ν] {β C₁ : ℝ} (hβm : β ≤ m)
    (hC₁ : 0 ≤ C₁) (hball : ∀ p : E m, ∀ r : ℝ, 0 < r →
      ν (Metric.closedBall p r) ≤ ENNReal.ofReal (C₁ * r ^ β)) :
    ∃ Cβ : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → gE t ν ν ≤ Cβ * t ^ β := by
  have hsum := hp_summable m hβm
  set S : ℝ := ∑' L : ℕ, Real.exp (-(L : ℝ) ^ 2 / 2) * ((L : ℝ) + 1) ^ β
  have hS0 : 0 ≤ S := tsum_nonneg fun L ↦ by positivity
  refine ⟨ν.real univ * (S * C₁), fun t ht _ ↦ ?_⟩
  have hinner : ∀ x : E m, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν ≤ S * C₁ * t ^ β := by
    intro x
    let g : E m → ℝ := fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))
    have hof : ENNReal.ofReal (∫ y, g y ∂ν) = ∫⁻ y, ENNReal.ofReal (g y) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal (hp_gauss_int ν t x)
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ S * C₁ * t ^ β), hof]
    let A : ℕ → Set (E m) := fun L ↦ {y | (L : ℝ) * t ≤ ‖x - y‖ ∧ ‖x - y‖ < ((L : ℝ) + 1) * t}
    have hcov : (⋃ L : ℕ, A L) = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      refine Set.mem_iUnion.mpr ⟨⌊‖x - y‖ / t⌋₊, ?_, ?_⟩
      · exact (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
      · exact (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
    calc ∫⁻ y, ENNReal.ofReal (g y) ∂ν
        = ∫⁻ y in ⋃ L : ℕ, A L, ENNReal.ofReal (g y) ∂ν := by rw [hcov, Measure.restrict_univ]
      _ ≤ ∑' L : ℕ, ∫⁻ y in A L, ENNReal.ofReal (g y) ∂ν := lintegral_iUnion_le A _
      _ ≤ ∑' L : ℕ, ENNReal.ofReal
            (Real.exp (-(L : ℝ) ^ 2 / 2) * ((L : ℝ) + 1) ^ β * (C₁ * t ^ β)) := by
          refine ENNReal.tsum_le_tsum fun L ↦ ?_
          have hALm : MeasurableSet (A L) :=
            (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet.inter
              (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
          have hg_le : ∀ y ∈ A L, ENNReal.ofReal (g y) ≤ ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2)) := by
            intro y hy
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.mpr
            have hsq : ((L : ℝ) * t) ^ 2 ≤ ‖x - y‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hy.1 2
            have heq : -((L : ℝ) * t) ^ 2 / (2 * t ^ 2) = -(L : ℝ) ^ 2 / 2 := by
              rw [mul_pow]; field_simp
            rw [← heq]
            exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
          have hAL_sub : A L ⊆ Metric.closedBall x (((L : ℝ) + 1) * t) := by
            intro y hy
            rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
            exact hy.2.le
          calc ∫⁻ y in A L, ENNReal.ofReal (g y) ∂ν
              ≤ ∫⁻ _ in A L, ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2)) ∂ν :=
                lintegral_mono_ae ((ae_restrict_mem hALm).mono hg_le)
            _ = ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2)) * ν (A L) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2)) *
                  ν (Metric.closedBall x (((L : ℝ) + 1) * t)) :=
                mul_le_mul_of_nonneg_left (measure_mono hAL_sub) zero_le
            _ ≤ ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2)) *
                  ENNReal.ofReal (C₁ * (((L : ℝ) + 1) * t) ^ β) :=
                mul_le_mul_of_nonneg_left (hball x (((L : ℝ) + 1) * t) (by positivity)) zero_le
            _ = ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2) * ((L : ℝ) + 1) ^ β * (C₁ * t ^ β)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), Real.mul_rpow (by positivity) ht.le]
                congr 1; ring
      _ = ENNReal.ofReal (S * C₁ * t ^ β) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun L ↦ by positivity) (hsum.mul_right (C₁ * t ^ β)),
            tsum_mul_right, mul_assoc]
  have hout_int : Integrable (fun x : E m ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) ν := by
    refine (integrable_const (ν.real Set.univ)).mono'
      (hp_gauss_meas ν t).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    exact hp_gauss_le ν t x
  calc gE t ν ν
      = ∫ x, (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) ∂ν := rfl
    _ ≤ ∫ _ : E m, (S * C₁ * t ^ β) ∂ν :=
        integral_mono hout_int (integrable_const _) hinner
    _ = ν.real univ * (S * C₁ * t ^ β) := by simp
    _ = ν.real univ * (S * C₁) * t ^ β := (mul_assoc _ _ _).symm

/-! ### Borel--Cantelli and densities -/

private lemma hp_bc {X : Type*} [MeasurableSpace X] (τ : Measure X) (f : ℕ → X → ℝ)
    (hf : ∀ i, Measurable (f i)) {C κ κ' : ℝ} (hκ : κ' < κ)
    (h : ∀ i, ∫⁻ x, ENNReal.ofReal (f i x) ∂τ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(i : ℝ) * κ))) :
    ∀ᵐ x ∂τ, ∀ᶠ i : ℕ in atTop, f i x ≤ (2 : ℝ) ^ (-(i : ℝ) * κ') := by
  let S : ℕ → Set X := fun i ↦
    {x | ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * κ')) ≤ ENNReal.ofReal (f i x)}
  have hS : ∀ i, τ (S i) ≤ ENNReal.ofReal (|C| * ((2 : ℝ) ^ (-(κ - κ'))) ^ i) := by
    intro i
    have h1 := (mul_meas_ge_le_lintegral (μ := τ) (hf i).ennreal_ofReal
      (ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * κ')))).trans (h i)
    have hq := hp_pos i κ'
    have h2 : C * (2 : ℝ) ^ (-(i : ℝ) * κ) ≤
        (2 : ℝ) ^ (-(i : ℝ) * κ') * (|C| * ((2 : ℝ) ^ (-(κ - κ'))) ^ i) := by
      rw [← hp_geom]
      have h3 := hp_add i κ' (κ - κ')
      rw [add_sub_cancel] at h3
      rw [mul_left_comm, h3]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (hp_pos i κ).le
    have h4 := h1.trans (ENNReal.ofReal_le_ofReal h2)
    rw [ENNReal.ofReal_mul hq.le] at h4
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top).1 h4
  have hsum : Summable fun i : ℕ ↦ |C| * ((2 : ℝ) ^ (-(κ - κ'))) ^ i :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left _
  have htsum : ∑' i : ℕ, τ (S i) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.tsum_le_tsum hS).trans
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm.le)
  refine (ae_eventually_notMem htsum).mono fun x hx ↦ hx.mono fun i hi ↦ ?_
  by_contra hcon
  exact hi (ENNReal.ofReal_le_ofReal (not_le.1 hcon).le)

/-- At almost every point of `ν` the balls of `ρ` are bounded by those of `ν`. -/
private lemma hp_density {N : ℕ} (ρ ν : Measure (E N)) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] :
    ∀ᵐ y ∂ν, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i : ℕ in atTop,
      ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) ≤
        D * ν.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ρ ν, Measure.rnDeriv_lt_top ρ ν] with y hy hlt
  have hr : Tendsto (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun i ↦ by
        show (0 : ℝ) < (2 : ℝ)⁻¹ ^ i
        positivity⟩
  obtain ⟨D, hD1, hD2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  refine ⟨D, D.2, ((hy.comp hr).eventually (gt_mem_nhds hD1)).mono fun i hi ↦ ?_⟩
  have hi' : ρ (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) / ν (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) <
      (D : ℝ≥0∞) := hi
  have h1 : ρ (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) ≤
      D * ν (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) := by
    by_cases h0 : ν (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) = 0
    · by_cases h0' : ρ (Metric.closedBall y ((2 : ℝ)⁻¹ ^ i)) = 0
      · rw [h0']
        exact zero_le
      · rw [h0, ENNReal.div_zero h0'] at hi'
        exact absurd hi' not_top_lt
    · exact (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl (measure_ne_top _ _))).1 hi'.le
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) h1
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h2

/-! ### One step of the iteration, for one matrix -/

private lemma hp_cube_pos {k n : ℕ} (τ : Measure (Z k n)) [IsFiniteMeasure τ] :
    ∀ᵐ z ∂τ, ∀ i : ℕ, 0 < τ.real (cube i (cell i z)) :=
  ae_all_iff.2 fun i ↦ cells_ae_cm_pos τ i

/-- Every matrix lies in some box. -/
private lemma hp_box {k n : ℕ} (A : Mat k n) : ∃ b : ℝ, A ∈ box k n b := by
  refine ⟨∑ i, ∑ j, |A i j|, fun i j ↦ ?_⟩
  exact (Finset.single_le_sum (f := fun j ↦ |A i j|) (fun j _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, |A i j|)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- Division by the source mass. -/
private lemma hp_alg {x t q u v w W : ℝ} (ht : 0 < t) (hu : 0 < u) (hq : 0 ≤ q) (huv : u ≤ x)
    (hv : t ≤ v) (hw0 : 0 ≤ w) (h : x / t * q ≤ w) (hW : w * v = W * u) : q ≤ W := by
  have h1 : x * q ≤ w * t := by
    have h2 := mul_le_mul_of_nonneg_right h ht.le
    have h3 : x / t * q * t = x * q := by
      field_simp
    rwa [h3] at h2
  have h4 : u * q ≤ W * u := by
    calc u * q ≤ x * q := mul_le_mul_of_nonneg_right huv hq
      _ ≤ w * t := h1
      _ ≤ w * v := mul_le_mul_of_nonneg_left hv hw0
      _ = W * u := hW
  nlinarith

/-- The pairing bound, summed up at almost every point of a test `τ` on a compact set. -/
private lemma hp_ratio {N : ℕ} (hN : 1 ≤ N) {K : Set (Z 1 N)} (hK : IsCompact K)
    {μ : Measure (Z 1 N)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {d Cμ : ℝ} (hd : (N : ℝ) < d)
    (hdn : d ≤ 1 + N) (hμ : Frost μ d Cμ) {M : Mat 1 N} (hM : GoodSource (1 + N) μ d M)
    {τ : Measure (Z 1 N)} [IsFiniteMeasure τ] {G : Set (Z 1 N)} (hG : IsCompact G)
    (hGs : G ⊆ sing M K) (hτ : τ Gᶜ = 0) {a Ca : ℝ} (ha0 : 0 ≤ a) (haN : a ≤ N) (hCa : 0 ≤ Ca)
    (hball : ∀ p : E N, ∀ r : ℝ, 0 < r →
      (τ.map (PA M)) (Metric.closedBall p r) ≤ ENNReal.ofReal (Ca * r ^ a))
    {κ : ℝ} (hκ : κ < (d + a) / 2) :
    ∀ᵐ z ∂τ, ∀ᶠ i : ℕ in atTop,
      μ.real (cube i (cell i z)) / τ.real (cube i (cell i z)) *
        (τ.map (PA M)).real (Metric.closedBall (PA M z) (4 * (2 : ℝ)⁻¹ ^ i)) ≤
      (2 : ℝ) ^ (-(i : ℝ) * κ) := by
  have hPA : Measurable (PA M : Z 1 N → E N) := (hp_cont_PA M).measurable
  haveI : IsFiniteMeasure (τ.map (PA M)) := Measure.isFiniteMeasure_map τ (PA M)
  obtain ⟨Cβ, hCβ⟩ := hp_gE haN hCa hball
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((d + a) / 2 - κ) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hd1 : d ≤ ((1 : ℕ) : ℝ) + N := by push_cast; exact hdn
  obtain ⟨CJ, hJ⟩ := pairing_bound (le_refl 1) hN hK hμK hd hd1 hμ (le_refl (1 + N)) hM hG hGs hτ
    ha0 haN hCβ hε0
  obtain ⟨b, hb⟩ := hp_box M
  obtain ⟨C, hC0, hC⟩ := ratio_pairing 1 N b
  have hmeas : ∀ i : ℕ, Measurable fun z : Z 1 N ↦
      μ.real (cube i (cell i z)) / τ.real (cube i (cell i z)) *
        (τ.map (PA M)).real (Metric.closedBall (PA M z) (4 * (2 : ℝ)⁻¹ ^ i)) := fun i ↦
    ((cells_measurable_mass μ i).ennreal_toReal.div
      (cells_measurable_mass τ i).ennreal_toReal).mul
      ((hp_meas_ball (τ.map (PA M)) _).ennreal_toReal.comp hPA)
  refine hp_bc τ _ hmeas (C := C * |CJ|) (κ := (d + a) / 2 - ε) (by rw [hε]; linarith) fun i ↦ ?_
  refine (hC M hb μ τ i).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have ht : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
  have h1 : gE ((2 : ℝ)⁻¹ ^ i) (μ.map (PA M)) (τ.map (PA M)) =
      ((2 : ℝ)⁻¹ ^ i) ^ (N : ℝ) * J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA M)) (τ.map (PA M)) := by
    rw [J, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [h1]
  calc ((2 : ℝ)⁻¹ ^ i) ^ (N : ℝ) * J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA M)) (τ.map (PA M))
      ≤ ((2 : ℝ)⁻¹ ^ i) ^ (N : ℝ) *
          (|CJ| * (2 : ℝ) ^ (-(i : ℝ) * ((d + a - 2 * N) / 2 - ε))) :=
        mul_le_mul_of_nonneg_left ((hJ i).trans
          (mul_le_mul_of_nonneg_right (le_abs_self CJ) (hp_pos _ _).le)) (by positivity)
    _ = |CJ| * (2 : ℝ) ^ (-(i : ℝ) * ((d + a) / 2 - ε)) := by
        rw [hp_rpow, mul_left_comm, hp_add]
        congr 3
        ring

/-- One step on a compact set of points with a uniform ball bound. -/
private lemma hp_step_compact {N : ℕ} (hN : 1 ≤ N) {K : Set (Z 1 N)} (hK : IsCompact K)
    {μ : Measure (Z 1 N)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {d Cμ : ℝ} (hd : (N : ℝ) < d)
    (hdn : d ≤ 1 + N) (hμ : Frost μ d Cμ) {M : Mat 1 N} (hM : GoodSource (1 + N) μ d M)
    {F : Measure (Z 1 N)} [IsFiniteMeasure F] {c e : ℝ}
    (hFc : ∀ᵐ z ∂F, ∀ᶠ i : ℕ in atTop, F.real (cube i (cell i z)) ≤ (2 : ℝ) ^ (-(i : ℝ) * c))
    (hμe : ∀ᵐ z ∂F, ∀ᶠ i : ℕ in atTop, (2 : ℝ) ^ (-(i : ℝ) * e) ≤ μ.real (cube i (cell i z)))
    {a a' : ℝ} (ha0 : 0 ≤ a) (haN : a ≤ N) (ha' : a' < c + (d + a) / 2 - e) {n : ℕ}
    {G : Set (Z 1 N)} (hG : IsCompact G) (hGs : G ⊆ sing M K)
    (hGT : ∀ z ∈ G, PA M z ∈ hpT (F.map (PA M)) a n) :
    ∀ᵐ z ∂F.restrict G, ∃ n', PA M z ∈ hpT (F.map (PA M)) a' n' := by
  have hPA : Measurable (PA M : Z 1 N → E N) := (hp_cont_PA M).measurable
  haveI : IsFiniteMeasure (F.map (PA M)) := Measure.isFiniteMeasure_map F (PA M)
  obtain ⟨τ, hτdef⟩ : ∃ τ : Measure (Z 1 N), τ = F.restrict G := ⟨_, rfl⟩
  rw [← hτdef]
  haveI : IsFiniteMeasure τ := by rw [hτdef]; infer_instance
  haveI : IsFiniteMeasure (τ.map (PA M)) := Measure.isFiniteMeasure_map τ (PA M)
  have hτF : τ ≤ F := by rw [hτdef]; exact Measure.restrict_le_self
  have hac : τ ≪ F := Measure.absolutelyContinuous_of_le hτF
  have hτG : τ Gᶜ = 0 := by
    rw [hτdef, Measure.restrict_apply hG.isClosed.measurableSet.compl]
    simp
  have hνρ : τ.map (PA M) ≤ F.map (PA M) := Measure.map_mono hτF hPA
  have hνT : (τ.map (PA M)) (hpT (F.map (PA M)) a n)ᶜ = 0 := by
    rw [Measure.map_apply hPA (hpT_meas _ _ _).compl]
    have hsub : PA M ⁻¹' (hpT (F.map (PA M)) a n)ᶜ ⊆ Gᶜ := fun z hz hzG ↦ hz (hGT z hzG)
    exact measure_mono_null hsub hτG
  obtain ⟨Ca, hCa, hball⟩ := hp_ball hνρ ha0 hνT
  have h1 := hp_ratio hN hK hμK hd hdn hμ hM hG hGs hτG ha0 haN hCa hball
    (κ := a' - c + e) (by linarith)
  have h2 : ∀ᵐ z ∂τ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i : ℕ in atTop,
      (F.map (PA M)).real (Metric.closedBall (PA M z) ((2 : ℝ)⁻¹ ^ i)) ≤
        D * (τ.map (PA M)).real (Metric.closedBall (PA M z) ((2 : ℝ)⁻¹ ^ i)) :=
    ae_of_ae_map hPA.aemeasurable (hp_density (F.map (PA M)) (τ.map (PA M)))
  filter_upwards [h1, h2, hp_cube_pos τ, hac.ae_le hFc, hac.ae_le hμe] with z h1 h2 h3 h4 h5
  obtain ⟨D, hD0, hD⟩ := h2
  refine hpT_of_eventually (F.map (PA M)) (D := D) ?_
  filter_upwards [h1, hD, h4, h5] with i h1 hD h4 h5
  refine hD.trans (mul_le_mul_of_nonneg_left ?_ hD0)
  have hsub : (τ.map (PA M)).real (Metric.closedBall (PA M z) ((2 : ℝ)⁻¹ ^ i)) ≤
      (τ.map (PA M)).real (Metric.closedBall (PA M z) (4 * (2 : ℝ)⁻¹ ^ i)) := by
    have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
    exact measureReal_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hτle : τ.real (cube i (cell i z)) ≤ (2 : ℝ) ^ (-(i : ℝ) * c) :=
    (ENNReal.toReal_mono (measure_ne_top F _) (hτF _)).trans h4
  refine hsub.trans (hp_alg (h3 i) (hp_pos i e) measureReal_nonneg h5 hτle (hp_pos _ _).le h1 ?_)
  rw [hp_add, hp_add]
  congr 2
  ring

/-- One step of the iteration. -/
private lemma hp_step {N : ℕ} (hN : 1 ≤ N) {K : Set (Z 1 N)} (hK : IsCompact K)
    {μ : Measure (Z 1 N)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {d Cμ : ℝ} (hd : (N : ℝ) < d)
    (hdn : d ≤ 1 + N) (hμ : Frost μ d Cμ) {M : Mat 1 N} (hM : GoodSource (1 + N) μ d M)
    {F : Measure (Z 1 N)} [IsFiniteMeasure F] {c e : ℝ}
    (hFc : ∀ᵐ z ∂F, ∀ᶠ i : ℕ in atTop, F.real (cube i (cell i z)) ≤ (2 : ℝ) ^ (-(i : ℝ) * c))
    (hμe : ∀ᵐ z ∂F, ∀ᶠ i : ℕ in atTop, (2 : ℝ) ^ (-(i : ℝ) * e) ≤ μ.real (cube i (cell i z)))
    (hsing : F (sing M K)ᶜ = 0)
    {a a' : ℝ} (ha0 : 0 ≤ a) (haN : a ≤ N) (ha' : a' < c + (d + a) / 2 - e)
    (hH : hpH (F.map (PA M)) a) : hpH (F.map (PA M)) a' := by
  have hPA : Measurable (PA M : Z 1 N → E N) := (hp_cont_PA M).measurable
  haveI : IsFiniteMeasure (F.map (PA M)) := Measure.isFiniteMeasure_map F (PA M)
  have hUm : ∀ b : ℝ, MeasurableSet {y | ∃ n, y ∈ hpT (F.map (PA M)) b n} := by
    intro b
    have e : {y | ∃ n, y ∈ hpT (F.map (PA M)) b n} = ⋃ n, hpT (F.map (PA M)) b n := by
      ext y
      simp
    rw [e]
    exact MeasurableSet.iUnion fun n ↦ hpT_meas _ _ _
  refine (ae_map_iff hPA.aemeasurable (hUm a')).2 ?_
  have hH' : ∀ᵐ z ∂F, ∃ n, PA M z ∈ hpT (F.map (PA M)) a n := ae_of_ae_map hPA.aemeasurable hH
  let Bad : ℕ → Set (Z 1 N) := fun n ↦
    (sing M K ∩ PA M ⁻¹' hpT (F.map (PA M)) a n) ∩
      (PA M ⁻¹' {y | ∃ n, y ∈ hpT (F.map (PA M)) a' n})ᶜ
  have hBad : ∀ n, F (Bad n) = 0 := by
    intro n
    by_contra hne
    have hm : MeasurableSet (Bad n) :=
      ((measurableSet_sing hK M).inter (hPA (hpT_meas _ _ _))).inter (hPA (hUm a')).compl
    obtain ⟨G, hGB, hG, hG0⟩ := hm.exists_lt_isCompact_of_ne_top (measure_ne_top F _)
      (pos_iff_ne_zero.2 hne)
    have h1 := hp_step_compact hN hK hμK hd hdn hμ hM hFc hμe ha0 haN ha' (n := n) hG
      (fun z hz ↦ (hGB hz).1.1) (fun z hz ↦ (hGB hz).1.2)
    have h2 : ∀ᵐ z ∂F.restrict G, z ∈ G := ae_restrict_mem hG.isClosed.measurableSet
    have h3 : ∀ᵐ z ∂F.restrict G, False := by
      filter_upwards [h1, h2] with z hz1 hz2
      exact (hGB hz2).2 hz1
    have h4 : F.restrict G univ = 0 := by
      have h5 := ae_iff.1 h3
      simpa using h5
    rw [Measure.restrict_apply_univ] at h4
    exact hG0.ne' h4
  have hsing' : ∀ᵐ z ∂F, z ∈ sing M K := hsing
  have hB' : ∀ᵐ z ∂F, ∀ n, z ∉ Bad n := ae_all_iff.2 fun n ↦ by
    rw [ae_iff]
    simpa using hBad n
  filter_upwards [hH', hsing', hB'] with z ⟨n, hn⟩ hz hb
  by_contra hcon
  exact hb n ⟨⟨hz, hn⟩, hcon⟩

/-- The iteration: the fixed point of the step is `2 c + d - 2 e`. -/
private lemma hp_core {N : ℕ} (hN : 1 ≤ N) {K : Set (Z 1 N)} (hK : IsCompact K)
    {μ : Measure (Z 1 N)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {d Cμ : ℝ} (hd : (N : ℝ) < d)
    (hdn : d ≤ 1 + N) (hμ : Frost μ d Cμ) {M : Mat 1 N} (hM : GoodSource (1 + N) μ d M)
    {F : Measure (Z 1 N)} [IsFiniteMeasure F] {c e : ℝ}
    (hFc : ∀ᵐ z ∂F, ∀ᶠ i : ℕ in atTop, F.real (cube i (cell i z)) ≤ (2 : ℝ) ^ (-(i : ℝ) * c))
    (hμe : ∀ᵐ z ∂F, ∀ᶠ i : ℕ in atTop, (2 : ℝ) ^ (-(i : ℝ) * e) ≤ μ.real (cube i (cell i z)))
    (hsing : F (sing M K)ᶜ = 0) (hN' : 2 * c + d - 2 * e ≤ N) {p : ℝ}
    (hp : p < 2 * c + d - 2 * e) : hpH (F.map (PA M)) p := by
  haveI : IsFiniteMeasure (F.map (PA M)) := Measure.isFiniteMeasure_map F (PA M)
  obtain ⟨b, hb1, hb2⟩ := exists_between hp
  rcases le_or_gt b 0 with hb0 | hb0
  · exact hpH_mono (by linarith) (hpH_zero _)
  have hx : ∀ j : ℕ, 0 ≤ b - b * (2 : ℝ)⁻¹ ^ j ∧ b - b * (2 : ℝ)⁻¹ ^ j ≤ b := by
    intro j
    have h1 : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
    constructor <;> nlinarith
  have hall : ∀ j : ℕ, hpH (F.map (PA M)) (b - b * (2 : ℝ)⁻¹ ^ j) := by
    intro j
    induction j with
    | zero => simpa using hpH_zero (F.map (PA M))
    | succ j ih =>
      refine hp_step hN hK hμK hd hdn hμ hM hFc hμe hsing (hx j).1
        ((hx j).2.trans (hb2.le.trans hN')) ?_ ih
      rw [pow_succ]
      linarith
  have ht : Tendsto (fun j : ℕ ↦ b - b * (2 : ℝ)⁻¹ ^ j) atTop (𝓝 (b - b * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul b).const_sub b
  rw [mul_zero, sub_zero] at ht
  obtain ⟨j, hj⟩ := (ht.eventually (lt_mem_nhds hb1)).exists
  exact hpH_mono hj.le (hall j)

/-! ### Regrouping the coordinates -/

private lemma hp_glue_l {a b : ℕ} (z : Z a b) (i : Fin a) :
    glue a b z (Fin.castAdd b i) = z.1 i := by
  show Fin.append (fun i ↦ z.1 i) (fun i ↦ z.2 i) (Fin.castAdd b i) = z.1 i
  rw [Fin.append_left]

private lemma hp_glue_r {a b : ℕ} (z : Z a b) (i : Fin b) :
    glue a b z (Fin.natAdd a i) = z.2 i := by
  show Fin.append (fun i ↦ z.1 i) (fun i ↦ z.2 i) (Fin.natAdd a i) = z.2 i
  rw [Fin.append_right]

private lemma hp_coord {n : ℕ} (i : Fin n) : Continuous fun x : E n ↦ x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma hp_coord_le {n : ℕ} (x : E n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

/-- The points without the first coordinate. -/
private noncomputable def hpTail (z : Z (l + 1) m) : Z l m :=
  (WithLp.toLp 2 fun i ↦ z.1 i.succ, z.2)

/-- The first coordinate on its own, the others together. -/
private noncomputable def hpR (l m : ℕ) (z : Z (l + 1) m) : Z 1 (l + m) :=
  (WithLp.toLp 2 fun _ ↦ z.1 0, glue l m (hpTail z))

/-- One column. -/
private noncomputable def hpCol {n : ℕ} (u : E n) : Mat 1 n := Matrix.of fun i _ ↦ u i

private lemma hpTail_cont : Continuous (hpTail : Z (l + 1) m → Z l m) := by
  refine Continuous.prodMk ?_ continuous_snd
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (hp_coord i.succ).comp continuous_fst)

private lemma hpR_cont : Continuous (hpR l m) := by
  refine Continuous.prodMk ?_ ((glue l m).continuous.comp hpTail_cont)
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ ↦ (hp_coord 0).comp continuous_fst)

private lemma hp_quot_eq (w : E l) (v : E m) (z : Z (l + 1) m) :
    quot w v z = hpTail z - z.1 0 • ((w, v) : Z l m) := by
  refine Prod.ext ?_ ?_
  · ext i
    simp [quot, hpTail]
  · ext i
    simp [quot, hpTail]

private lemma hp_quot_cont (w : E l) (v : E m) : Continuous (quot w v) := by
  have h : quot w v = fun z : Z (l + 1) m ↦ hpTail z - z.1 0 • ((w, v) : Z l m) :=
    funext fun z ↦ hp_quot_eq w v z
  rw [h]
  exact hpTail_cont.sub (((hp_coord 0).comp continuous_fst).smul continuous_const)

private lemma hp_PA_apply {k n : ℕ} (A : Mat k n) (z : Z k n) (i : Fin n) :
    (PA A z) i = z.2 i - ∑ j, A i j * z.1 j := by
  first
    | rfl
    | simp [PA, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The quotient by the line is the projection along the line in the new coordinates. -/
private lemma hpR_PA (w : E l) (v : E m) (z : Z (l + 1) m) :
    PA (hpCol (glue l m (w, v))) (hpR l m z) = glue l m (quot w v z) := by
  rw [hp_quot_eq, map_sub, map_smul]
  ext i
  rw [hp_PA_apply, Fin.sum_univ_one]
  show (glue l m (hpTail z)) i - (glue l m (w, v)) i * z.1 0 =
    (glue l m (hpTail z)) i - z.1 0 * (glue l m (w, v)) i
  ring

private lemma hp_cell_iff {a b : ℕ} (i : ℕ) (z z' : Z a b) : cell i z = cell i z' ↔
    (∀ j, ⌊(2 : ℝ) ^ i * z.1 j⌋ = ⌊(2 : ℝ) ^ i * z'.1 j⌋) ∧
      ∀ j, ⌊(2 : ℝ) ^ i * z.2 j⌋ = ⌊(2 : ℝ) ^ i * z'.2 j⌋ := by
  simp [cell, funext_iff]

/-- Cubes go to cubes. -/
private lemma hpR_cell (i : ℕ) (z z' : Z (l + 1) m) :
    cell i (hpR l m z) = cell i (hpR l m z') ↔ cell i z = cell i z' := by
  rw [hp_cell_iff, hp_cell_iff]
  have hl : ∀ (z : Z (l + 1) m) (j : Fin l), (hpR l m z).2 (Fin.castAdd m j) = z.1 j.succ :=
    fun z j ↦ hp_glue_l (hpTail z) j
  have hr : ∀ (z : Z (l + 1) m) (j : Fin m), (hpR l m z).2 (Fin.natAdd l j) = z.2 j :=
    fun z j ↦ hp_glue_r (hpTail z) j
  have h0 : ∀ (z : Z (l + 1) m) (j : Fin 1), (hpR l m z).1 j = z.1 0 := fun z j ↦ rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · have h := h1 0
        rwa [h0, h0] at h
      · have h := h2 (Fin.castAdd m j)
        rwa [hl, hl] at h
    · have h := h2 (Fin.natAdd l j)
      rwa [hr, hr] at h
  · rintro ⟨h1, h2⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [h0, h0]
      exact h1 0
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
      · rw [hl, hl]
        exact h1 j.succ
      · rw [hr, hr]
        exact h2 j

private lemma hpR_preimage (i : ℕ) (z : Z (l + 1) m) :
    hpR l m ⁻¹' cube i (cell i (hpR l m z)) = cube i (cell i z) := by
  ext z'
  exact hpR_cell i z' z

/-- The regrouping does not bring points much closer. -/
private lemma hpR_dist (z z' : Z (l + 1) m) :
    dist z z' ≤ ((l : ℝ) + m + 2) * dist (hpR l m z) (hpR l m z') := by
  have hD : 0 ≤ dist (hpR l m z) (hpR l m z') := dist_nonneg
  have h2 : ∀ j : Fin (l + m), |(hpR l m z).2 j - (hpR l m z').2 j| ≤
      dist (hpR l m z) (hpR l m z') := fun j ↦ by
    have h := hp_coord_le ((hpR l m z).2 - (hpR l m z').2) j
    rw [← dist_eq_norm] at h
    exact h.trans (le_max_right _ _)
  have h1 : |z.1 0 - z'.1 0| ≤ dist (hpR l m z) (hpR l m z') := by
    have h := hp_coord_le ((hpR l m z).1 - (hpR l m z').1) 0
    rw [← dist_eq_norm] at h
    exact h.trans (le_max_left _ _)
  have hl : ∀ (z : Z (l + 1) m) (j : Fin l), (hpR l m z).2 (Fin.castAdd m j) = z.1 j.succ :=
    fun z j ↦ hp_glue_l (hpTail z) j
  have hr : ∀ (z : Z (l + 1) m) (j : Fin m), (hpR l m z).2 (Fin.natAdd l j) = z.2 j :=
    fun z j ↦ hp_glue_r (hpTail z) j
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · refine (cells_dist_le_of z.1 z'.1 hD fun j ↦ ?_).trans
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) hD)
    refine Fin.cases h1 (fun j ↦ ?_) j
    have h := h2 (Fin.castAdd m j)
    rwa [hl, hl] at h
  · refine (cells_dist_le_of z.2 z'.2 hD fun j ↦ ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) hD)
    have h := h2 (Fin.natAdd l j)
    rwa [hr, hr] at h

private lemma hp_glue_dist (y y' : Z l m) : dist (glue l m y) (glue l m y') ≤ 2 * dist y y' := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  generalize y - y' = u
  have h1 : ‖glue l m u‖ ^ 2 = ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_add]
    simp only [hp_glue_l, hp_glue_r]
  have h2 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
  have h3 : ‖u.2‖ ≤ ‖u‖ := norm_snd_le u
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h1]
  nlinarith [norm_nonneg u.1, norm_nonneg u.2, norm_nonneg u]

/-- The ball exponent survives the regrouping. -/
private lemma hpR_frost {μ : Measure (Z (l + 1) m)} {d C : ℝ} (hμ : Frost μ d C) :
    ∃ C' : ℝ, Frost (μ.map (hpR l m)) d C' := by
  refine ⟨C * (2 * ((l : ℝ) + m + 2)) ^ d, fun x r hr ↦ ?_⟩
  rw [Measure.map_apply hpR_cont.measurable Metric.isClosed_closedBall.measurableSet]
  rcases (hpR l m ⁻¹' Metric.closedBall x r).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0, measure_empty]
    exact zero_le
  have hL : (0 : ℝ) < 2 * ((l : ℝ) + m + 2) := by positivity
  have hsub : hpR l m ⁻¹' Metric.closedBall x r ⊆
      Metric.closedBall z₀ (2 * ((l : ℝ) + m + 2) * r) := by
    intro z hz
    have h1 : dist (hpR l m z) x ≤ r := hz
    have h2 : dist (hpR l m z₀) x ≤ r := hz₀
    have h3 := dist_triangle_right (hpR l m z) (hpR l m z₀) x
    have h4 : (0 : ℝ) ≤ (l : ℝ) + m + 2 := by positivity
    rw [Metric.mem_closedBall]
    refine (hpR_dist z z₀).trans ?_
    calc ((l : ℝ) + m + 2) * dist (hpR l m z) (hpR l m z₀) ≤ ((l : ℝ) + m + 2) * (r + r) :=
          mul_le_mul_of_nonneg_left (by linarith) h4
      _ = 2 * ((l : ℝ) + m + 2) * r := by ring
  refine (measure_mono hsub).trans ((hμ z₀ _ (mul_pos hL hr)).trans (le_of_eq ?_))
  rw [Real.mul_rpow hL.le hr.le, mul_assoc]

/-! ### Null sets of directions and values -/

private def hpAp (a b : ℕ) (p : (Fin a → ℝ) × (Fin b → ℝ)) : Fin (a + b) → ℝ :=
  Fin.append p.1 p.2

private lemma hpAp_l {a b : ℕ} (p : (Fin a → ℝ) × (Fin b → ℝ)) (i : Fin a) :
    hpAp a b p (Fin.castAdd b i) = p.1 i := Fin.append_left p.1 p.2 i

private lemma hpAp_r {a b : ℕ} (p : (Fin a → ℝ) × (Fin b → ℝ)) (i : Fin b) :
    hpAp a b p (Fin.natAdd a i) = p.2 i := Fin.append_right p.1 p.2 i

private lemma hpAp_mp (a b : ℕ) :
    MeasurePreserving (hpAp a b) (volume : Measure ((Fin a → ℝ) × (Fin b → ℝ)))
      (volume : Measure (Fin (a + b) → ℝ)) := by
  have hm : Measurable (hpAp a b) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [hpAp_l]
      exact (measurable_pi_apply j).comp measurable_fst
    · simp only [hpAp_r]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : Fin (a + b) ↦ (volume : Measure ℝ)) fun s hs ↦ ?_).symm
  have hp : hpAp a b ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun i ↦ s (Fin.castAdd b i)) ×ˢ (Set.univ.pi fun i ↦ s (Fin.natAdd a i)) := by
    ext p
    rw [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Set.mem_univ_pi, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 := h (Fin.castAdd b i)
        rwa [hpAp_l] at h1
      · have h1 := h (Fin.natAdd a i)
        rwa [hpAp_r] at h1
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · rw [hpAp_l]; exact h1 j
      · rw [hpAp_r]; exact h2 j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hp]
  have e : (volume : Measure ((Fin a → ℝ) × (Fin b → ℝ)))
      ((Set.univ.pi fun i ↦ s (Fin.castAdd b i)) ×ˢ (Set.univ.pi fun i ↦ s (Fin.natAdd a i))) =
      (∏ i, volume (s (Fin.castAdd b i))) * ∏ i, volume (s (Fin.natAdd a i)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi]
  exact e.trans (Fin.prod_univ_add fun i ↦ volume (s i)).symm

private lemma hp_glue_mp (a b : ℕ) :
    MeasurePreserving (glue a b) (volume : Measure (E a × E b)) (volume : Measure (E (a + b))) := by
  have h0 : MeasurePreserving
      (Prod.map (@WithLp.ofLp 2 (Fin a → ℝ)) (@WithLp.ofLp 2 (Fin b → ℝ)))
      (volume : Measure (E a × E b)) (volume : Measure ((Fin a → ℝ) × (Fin b → ℝ))) :=
    (PiLp.volume_preserving_ofLp (Fin a)).prod (PiLp.volume_preserving_ofLp (Fin b))
  exact (PiLp.volume_preserving_toLp (Fin (a + b))).comp ((hpAp_mp a b).comp h0)

private lemma hp_const_mp :
    MeasurePreserving (fun (x : ℝ) (_ : Fin 1) ↦ x) (volume : Measure ℝ)
      (volume : Measure (Fin 1 → ℝ)) := by
  have hm : Measurable (fun (x : ℝ) (_ : Fin 1) ↦ x) := measurable_pi_iff.2 fun _ ↦ measurable_id
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : Fin 1 ↦ (volume : Measure ℝ)) fun s hs ↦ ?_).symm
  have hp : (fun (x : ℝ) (_ : Fin 1) ↦ x) ⁻¹' (Set.univ.pi s) = s 0 := by
    ext x
    rw [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h; exact h 0
    · intro h i
      rcases (Subsingleton.elim i 0 : i = 0) with rfl
      exact h
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hp]
  exact (Fin.prod_univ_one fun i ↦ volume (s i)).symm

private lemma hp_col_mp (n : ℕ) :
    MeasurePreserving (hpCol : E n → Mat 1 n) volume volume := by
  have h2 := volume_preserving_pi (fun _ : Fin n ↦ hp_const_mp)
  exact h2.comp (PiLp.volume_preserving_ofLp (Fin n))

/-- What holds for almost every column holds for almost every direction and value. -/
private lemma hp_ae_col {P : Mat 1 (l + m) → Prop} (hP : ∀ᵐ M, P M) :
    ∀ᵐ w : E l, ∀ᵐ v : E m, P (hpCol (glue l m (w, v))) := by
  have h1 : MeasurePreserving (fun p : E l × E m ↦ (hpCol (glue l m p) : Mat 1 (l + m)))
      volume volume := (hp_col_mp (l + m)).comp (hp_glue_mp l m)
  have h2 : ∀ᵐ p : E l × E m, P (hpCol (glue l m p)) := h1.quasiMeasurePreserving.ae hP
  exact Measure.ae_ae_of_ae_prod h2

/-! ### The average and the conditional averages -/

private lemma hp_meas_join (w : E l) (v : E m) : Measurable (joinA w v) :=
  measurable_joinA.comp
    ((measurable_const : Measurable fun _ : Mat l m ↦ (w, v)).prodMk measurable_id)

private lemma hp_fiber_apply (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m))
    (w : E l) (v : E m) {S : Set (Z (l + 1) m)} (hS : MeasurableSet S) :
    fiberM σ w v S = ∫⁻ B : Mat l m, σ (joinA w v B) S :=
  Measure.bind_apply hS (σ.measurable.comp (hp_meas_join w v)).aemeasurable

private lemma hp_fiber_finite {K : Set (Z (l + 1) m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (w : E l) (v : E m) : IsFiniteMeasure (fiberM σ w v) := by
  refine ⟨?_⟩
  rw [hp_fiber_apply σ w v .univ]
  have hle : ∀ B : Mat l m, σ (joinA w v B) univ ≤ (box l m 1).indicator (fun _ ↦ 1) B := by
    intro B
    by_cases hB : B ∈ box l m 1
    · rw [Set.indicator_of_mem hB]
      exact hσ.mass_le _
    · have hA : joinA w v B ∉ box (l + 1) m 1 := fun hmem ↦ hB fun i j ↦ by
        simpa [joinA] using hmem i j.succ
      rw [hσ.chart _ hA]
      simp
  refine lt_of_le_of_lt ((lintegral_mono hle).trans (lintegral_indicator_const_le _ _)) ?_
  rw [one_mul]
  exact cells_box_lt_top l m 1

private lemma hp_avg_apply {k n : ℕ} (σ : ProbabilityTheory.Kernel (Mat k n) (Z k n))
    {S : Set (Z k n)} (hS : MeasurableSet S) : avg σ S = ∫⁻ A in box k n 1, σ A S :=
  Measure.bind_apply hS σ.measurable.aemeasurable

private lemma hp_avg_K {k n : ℕ} {K : Set (Z k n)} (hK : IsCompact K) {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k n) (Z k n)} (hσ : TestFamily K s σ) :
    avg σ Kᶜ = 0 := by
  rw [hp_avg_apply σ hK.isClosed.measurableSet.compl]
  have h : ∀ A, σ A Kᶜ = 0 := by
    intro A
    obtain ⟨F, _, hF, h0⟩ := hσ.carrier A
    exact measure_mono_null (compl_subset_compl.2 fun z hz ↦ (hF hz).1) h0
  simp [h]

/-- What holds almost everywhere for the average holds for almost every conditional average. -/
private lemma hp_ae_fiber {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)}
    (hσ : ∀ A, A ∉ box (l + 1) m 1 → σ A = 0) {P : Z (l + 1) m → Prop}
    (hP : ∀ᵐ z ∂avg σ, P z) (w : E l) : ∀ᵐ v : E m, ∀ᵐ z ∂fiberM σ w v, P z := by
  obtain ⟨S, hsub, hS, hS0⟩ := exists_measurable_superset_of_null hP
  have hf : Measurable fun A : Mat (l + 1) m ↦ σ A S := σ.measurable_coe hS
  rw [hp_avg_apply σ hS, lintegral_eq_zero_iff hf] at hS0
  have h1 : ∀ᵐ A : Mat (l + 1) m, σ A S = 0 := by
    filter_upwards [ae_imp_of_ae_restrict hS0] with A hA
    by_cases hb : A ∈ box (l + 1) m 1
    · exact hA hb
    · rw [hσ A hb]
      simp
  have h2 : ∫⁻ A : Mat (l + 1) m, σ A S = 0 := (lintegral_eq_zero_iff hf).2 h1
  rw [← lintegral_joinA w _ hf] at h2
  have hm : Measurable fun v : E m ↦ ∫⁻ B : Mat l m, σ (joinA w v B) S := by
    have h3 : Measurable fun q : (E l × E m) × Mat l m ↦ σ (joinA q.1.1 q.1.2 q.2) S :=
      hf.comp measurable_joinA
    have h4 : Measurable fun p : E l × E m ↦ ∫⁻ B : Mat l m, σ (joinA p.1 p.2 B) S :=
      h3.lintegral_prod_right'
    exact h4.comp (measurable_const.prodMk measurable_id)
  filter_upwards [(lintegral_eq_zero_iff hm).1 h2] with v hv
  refine measure_mono_null hsub ?_
  rw [hp_fiber_apply σ w v hS]
  exact hv

/-! ### Cubes of small mass -/

private lemma hp_floor_mem {x B : ℝ} (h : |x| ≤ B) :
    ⌊x⌋ ∈ Finset.Icc (-((⌈B⌉₊ : ℤ) + 1)) ((⌈B⌉₊ : ℤ) + 1) := by
  rw [Finset.mem_Icc]
  have hab := abs_le.mp h
  have hceil : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
  refine ⟨Int.le_floor.mpr ?_, le_of_lt (Int.floor_lt.mpr ?_)⟩
  · push_cast; linarith
  · push_cast; linarith

private lemma hp_cubes {k m : ℕ} {K : Set (Z k m)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∃ Q : Finset ((Fin k → ℤ) × (Fin m → ℤ)),
      (∀ y ∈ K, cell j y ∈ Q) ∧ (Q.card : ℝ) ≤ C * (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Z k m)
  set R₀ : ℝ := max R 0
  have hR₀0 : 0 ≤ R₀ := le_max_right R 0
  refine ⟨(2 * R₀ + 5) ^ (k + m), by positivity, fun j ↦ ?_⟩
  let M : ℕ := ⌈(2 : ℝ) ^ j * R₀⌉₊ + 1
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let Q : Finset ((Fin k → ℤ) × (Fin m → ℤ)) :=
    Fintype.piFinset (fun _ : Fin k ↦ I) ×ˢ Fintype.piFinset (fun _ : Fin m ↦ I)
  refine ⟨Q, ?_, ?_⟩
  · intro y hy
    have hyn : ‖y‖ ≤ R₀ := by
      have hmem := hR hy
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R 0)
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · intro a
      have ha : |(2 : ℝ) ^ j * y.1 a| ≤ (2 : ℝ) ^ j * R₀ := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
        exact mul_le_mul_of_nonneg_left
          ((hp_coord_le y.1 a).trans ((norm_fst_le y).trans hyn)) (by positivity)
      simpa [cell, I, M] using hp_floor_mem ha
    · intro b
      have hb : |(2 : ℝ) ^ j * y.2 b| ≤ (2 : ℝ) ^ j * R₀ := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
        exact mul_le_mul_of_nonneg_left
          ((hp_coord_le y.2 b).trans ((norm_snd_le y).trans hyn)) (by positivity)
      simpa [cell, I, M] using hp_floor_mem hb
  · have hIcard : I.card = 2 * M + 1 := by
      have hsub : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by omega
      rw [show I = Finset.Icc (-(M : ℤ)) (M : ℤ) from rfl, Int.card_Icc, hsub, Int.toNat_natCast]
    have hQcard : Q.card = I.card ^ (k + m) := by
      simp [Q, Finset.card_product, Fintype.card_piFinset, pow_add]
    have hI_le : (I.card : ℝ) ≤ (2 * R₀ + 5) * (2 : ℝ) ^ j := by
      have hceil : (⌈(2 : ℝ) ^ j * R₀⌉₊ : ℝ) < (2 : ℝ) ^ j * R₀ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [hIcard]
      push_cast [M]
      nlinarith
    have hpow : ((2 : ℝ) ^ j) ^ (k + m) = (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [hQcard, Nat.cast_pow]
    calc (I.card : ℝ) ^ (k + m)
        ≤ ((2 * R₀ + 5) * (2 : ℝ) ^ j) ^ (k + m) := pow_le_pow_left₀ (by positivity) hI_le _
      _ = (2 * R₀ + 5) ^ (k + m) * ((2 : ℝ) ^ j) ^ (k + m) := mul_pow _ _ _
      _ = (2 * R₀ + 5) ^ (k + m) * (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) := by rw [hpow]

/-- Almost every point has cubes of mass at least `2^{-j(n + ε)}` at all small scales. -/
private lemma hp_cube_lower {k m : ℕ} {K : Set (Z k m)} (hK : IsCompact K)
    {μ : Measure (Z k m)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ y ∂μ, ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ)) ≤ μ.real (cube j (cell j y)) := by
  set N : ℝ := (k : ℝ) + m
  let Bad : ℕ → Set (Z k m) := fun j ↦
    {y | μ.real (cube j (cell j y)) < (2 : ℝ) ^ (-(j : ℝ) * (N + δ))}
  obtain ⟨C, hC0, hQ⟩ := hp_cubes hK
  have hBad_le : ∀ j : ℕ, μ (Bad j) ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (-δ)) ^ j) := by
    intro j
    obtain ⟨Q, hQcov, hQcard⟩ := hQ j
    let Qbad := Q.filter fun q ↦ μ.real (cube j q) < (2 : ℝ) ^ (-(j : ℝ) * (N + δ))
    have hsub : Bad j ⊆ Kᶜ ∪ ⋃ q ∈ Qbad, cube j q := by
      intro y hy
      by_cases hyK : y ∈ K
      · right
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hQcov y hyK, hy⟩) rfl
      · exact Or.inl hyK
    calc μ (Bad j)
        ≤ μ (Kᶜ ∪ ⋃ q ∈ Qbad, cube j q) := measure_mono hsub
      _ ≤ μ Kᶜ + μ (⋃ q ∈ Qbad, cube j q) := measure_union_le _ _
      _ = μ (⋃ q ∈ Qbad, cube j q) := by rw [hμK, zero_add]
      _ ≤ ∑ q ∈ Qbad, μ (cube j q) := measure_biUnion_finset_le _ _
      _ = ∑ q ∈ Qbad, ENNReal.ofReal (μ.real (cube j q)) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ ≤ ∑ _q ∈ Qbad, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (N + δ))) :=
          Finset.sum_le_sum fun q hq ↦ ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hq).2.le
      _ = (Qbad.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (N + δ))) := by simp
      _ ≤ (Q.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (N + δ))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) zero_le
      _ = ENNReal.ofReal ((Q.card : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * (N + δ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * N) * (2 : ℝ) ^ (-(j : ℝ) * (N + δ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hQcard (by positivity))
      _ = ENNReal.ofReal (C * ((2 : ℝ) ^ (-δ)) ^ j) := by
          congr 1
          rw [mul_assoc, ← Real.rpow_add (by positivity), ← hp_geom]
          congr 2
          ring
  have hsum : Summable fun j : ℕ ↦ C * ((2 : ℝ) ^ (-δ)) ^ j :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left C
  have htsum : ∑' j : ℕ, μ (Bad j) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.tsum_le_tsum hBad_le).trans
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm.le)
  exact (ae_eventually_notMem htsum).mono fun y hy ↦ hy.mono fun j hj ↦ not_lt.mp hj

/-! ### One line -/

/-- The conditional average lives on the singleton section of the regrouped set. -/
private lemma hp_carrier {K : Set (Z (l + 1) m)} (hK : IsCompact K) {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (w : E l) (v : E m) :
    ∀ᵐ z ∂fiberM σ w v, hpR l m z ∈ sing (hpCol (glue l m (w, v))) (hpR l m '' K) := by
  have hm : MeasurableSet (hpR l m ⁻¹' sing (hpCol (glue l m (w, v))) (hpR l m '' K)) :=
    hpR_cont.measurable (measurableSet_sing (hK.image hpR_cont) _)
  show fiberM σ w v (hpR l m ⁻¹' sing (hpCol (glue l m (w, v))) (hpR l m '' K))ᶜ = 0
  rw [hp_fiber_apply σ w v hm.compl]
  have h : ∀ B : Mat l m, σ (joinA w v B)
      (hpR l m ⁻¹' sing (hpCol (glue l m (w, v))) (hpR l m '' K))ᶜ = 0 := by
    intro B
    obtain ⟨F, _, hF, h0⟩ := hσ.carrier (joinA w v B)
    refine measure_mono_null (compl_subset_compl.2 fun z hz ↦ ?_) h0
    obtain ⟨hzK, huniq⟩ := hF hz
    refine ⟨⟨z, hzK, rfl⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩ hPA
    rw [hpR_PA, hpR_PA] at hPA
    have hq : quot w v z' = quot w v z := (glue l m).injective hPA
    rw [huniq z' hz' (by rw [← PA_quot, ← PA_quot, hq])]
  simp [h]

/-- From the regrouped projection back to the quotient. -/
private lemma hp_back {ρ : Measure (Z l m)} [IsFiniteMeasure ρ] {p p' : ℝ} (hpp : p < p')
    (h : hpH (ρ.map (glue l m)) p') : ∀ᵐ y ∂ρ, ∀ᶠ j : ℕ in atTop,
      ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ j)) ≤ (2 : ℝ) ^ (-(j : ℝ) * p) := by
  have hg : Measurable (glue l m) := (glue l m).continuous.measurable
  haveI : IsFiniteMeasure (ρ.map (glue l m)) := Measure.isFiniteMeasure_map ρ (glue l m)
  have h' : ∀ᵐ y ∂ρ, ∃ n, glue l m y ∈ hpT (ρ.map (glue l m)) p' n :=
    ae_of_ae_map hg.aemeasurable h
  filter_upwards [h'] with y ⟨n, hn⟩
  filter_upwards [hp_absorb (n * (2 : ℝ) ^ p') hpp, eventually_ge_atTop 1] with i hi hi1
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hsub : Metric.closedBall y ((2 : ℝ)⁻¹ ^ (j + 1)) ⊆
      glue l m ⁻¹' Metric.closedBall (glue l m y) ((2 : ℝ)⁻¹ ^ j) := by
    intro x hx
    have h1 : dist x y ≤ (2 : ℝ)⁻¹ ^ (j + 1) := hx
    have h2 := hp_glue_dist x y
    rw [pow_succ] at h1
    show dist (glue l m x) (glue l m y) ≤ (2 : ℝ)⁻¹ ^ j
    linarith
  have h3 : ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ (j + 1))) ≤
      (ρ.map (glue l m)).real (Metric.closedBall (glue l m y) ((2 : ℝ)⁻¹ ^ j)) := by
    rw [map_measureReal_apply hg Metric.isClosed_closedBall.measurableSet]
    exact measureReal_mono hsub
  refine (h3.trans ((hn j).trans (le_of_eq ?_))).trans hi
  rw [mul_assoc, ← Real.rpow_add (by norm_num)]
  congr 2
  push_cast
  ring

/-- The theorem for one line whose matrix is good. -/
private lemma hp_line (hlm : 1 ≤ l + m) {K : Set (Z (l + 1) m)} (hK : IsCompact K)
    {μ : Measure (Z (l + 1) m)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {d Cμ : ℝ}
    (hd : ((l + m : ℕ) : ℝ) < d) (hdn : d ≤ 1 + ((l + m : ℕ) : ℝ)) (hμ : Frost μ d Cμ)
    {w : E l} {v : E m}
    (hM : GoodSource (1 + (l + m)) (μ.map (hpR l m)) d (hpCol (glue l m (w, v))))
    {F : Measure (Z (l + 1) m)} [IsFiniteMeasure F] {c e : ℝ}
    (hFc : ∀ᵐ z ∂F, ∀ᶠ i : ℕ in atTop, cm i F z ≤ (2 : ℝ) ^ (-(i : ℝ) * c))
    (hμe : ∀ᵐ z ∂F, ∀ᶠ i : ℕ in atTop, (2 : ℝ) ^ (-(i : ℝ) * e) ≤ μ.real (cube i (cell i z)))
    (hF : ∀ᵐ z ∂F, hpR l m z ∈ sing (hpCol (glue l m (w, v))) (hpR l m '' K))
    (hN' : 2 * c + d - 2 * e ≤ ((l + m : ℕ) : ℝ)) {p p' : ℝ} (hpp : p < p')
    (hp' : p' < 2 * c + d - 2 * e) :
    ∀ᵐ y ∂F.map (quot w v), ∀ᶠ j : ℕ in atTop,
      (F.map (quot w v)).real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ j)) ≤
        (2 : ℝ) ^ (-(j : ℝ) * p) := by
  have hR : Measurable (hpR l m) := hpR_cont.measurable
  have hq : Measurable (quot w v) := (hp_quot_cont w v).measurable
  have hg : Measurable (glue l m) := (glue l m).continuous.measurable
  have hP : Measurable (PA (hpCol (glue l m (w, v))) : Z 1 (l + m) → E (l + m)) :=
    (hp_cont_PA _).measurable
  haveI : IsFiniteMeasure (μ.map (hpR l m)) := Measure.isFiniteMeasure_map μ _
  haveI : IsFiniteMeasure (F.map (hpR l m)) := Measure.isFiniteMeasure_map F _
  haveI : IsFiniteMeasure (F.map (quot w v)) := Measure.isFiniteMeasure_map F _
  have hK' : IsCompact (hpR l m '' K) := hK.image hpR_cont
  have hmass : ∀ (ω : Measure (Z (l + 1) m)) (i : ℕ) (z : Z (l + 1) m),
      (ω.map (hpR l m)).real (cube i (cell i (hpR l m z))) = ω.real (cube i (cell i z)) := by
    intro ω i z
    rw [map_measureReal_apply hR (cells_measurable_cube _ _), hpR_preimage]
  have hμK' : (μ.map (hpR l m)) (hpR l m '' K)ᶜ = 0 := by
    rw [Measure.map_apply hR hK'.isClosed.measurableSet.compl]
    have hsub : hpR l m ⁻¹' (hpR l m '' K)ᶜ ⊆ Kᶜ := fun z hz hzK ↦ hz ⟨z, hzK, rfl⟩
    exact measure_mono_null hsub hμK
  obtain ⟨C', hC'⟩ := hpR_frost hμ
  have h1 : ∀ᵐ y ∂F.map (hpR l m), ∀ᶠ i : ℕ in atTop,
      (F.map (hpR l m)).real (cube i (cell i y)) ≤ (2 : ℝ) ^ (-(i : ℝ) * c) := by
    refine (ae_map_iff hR.aemeasurable (hp_meas_ev fun i ↦
      measurableSet_le (cells_measurable_mass _ i).ennreal_toReal measurable_const)).2 ?_
    refine hFc.mono fun z hz ↦ hz.mono fun i hi ↦ ?_
    exact (hmass F i z).trans_le hi
  have h2 : ∀ᵐ y ∂F.map (hpR l m), ∀ᶠ i : ℕ in atTop,
      (2 : ℝ) ^ (-(i : ℝ) * e) ≤ (μ.map (hpR l m)).real (cube i (cell i y)) := by
    refine (ae_map_iff hR.aemeasurable (hp_meas_ev fun i ↦
      measurableSet_le measurable_const (cells_measurable_mass _ i).ennreal_toReal)).2 ?_
    refine hμe.mono fun z hz ↦ hz.mono fun i hi ↦ ?_
    exact hi.trans_eq (hmass μ i z).symm
  have h3 : (F.map (hpR l m)) (sing (hpCol (glue l m (w, v))) (hpR l m '' K))ᶜ = 0 := by
    rw [Measure.map_apply hR (measurableSet_sing hK' _).compl]
    exact hF
  have h4 := hp_core hlm hK' hμK' hd hdn hC' hM h1 h2 h3 hN' hp'
  have h5 : (F.map (hpR l m)).map (PA (hpCol (glue l m (w, v)))) =
      (F.map (quot w v)).map (glue l m) := by
    rw [Measure.map_map hP hR, Measure.map_map hg hq]
    congr 1
    funext z
    exact hpR_PA w v z
  rw [h5] at h4
  exact hp_back hpp h4

/-- Let `n = m + k` with `k = l + 1`, and `0 < δ < 1/100`. If the tests on the singleton sections have ball
exponent at least `m + k/2 - δ` and their average has ball exponent `n - δ`, then for almost every line the
conditional average projects to a measure whose local dimension is at least `n - 1 - 3δ`. -/
theorem high_projection (hl : 1 ≤ l) (hm : 1 ≤ m) {K : Set (Z (l + 1) m)} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 100) {s C : ℝ} (hs : (m : ℝ) + ((l : ℝ) + 1) / 2 - δ ≤ s)
    (hsd : s ≤ (m : ℝ) + l + 1 - δ)
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (hμ : Frost (avg σ) ((m : ℝ) + l + 1 - δ) C) {p : ℝ} (hp : p < (l : ℝ) + m - 3 * δ) :
    ∀ᵐ w ∂(volume.restrict (wbox l)), ∀ᵐ v : E m, ∀ᵐ y ∂quotM σ w v, ∀ᶠ j : ℕ in atTop,
      (quotM σ w v).real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ j)) ≤ (2 : ℝ) ^ (-(j : ℝ) * p) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((l : ℝ) + m - 3 * δ - p) / 8 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  haveI : IsFiniteMeasure (avg σ) := ⟨cells_avg_lt_top hσ.mass_le⟩
  haveI : IsFiniteMeasure ((avg σ).map (hpR l m)) := Measure.isFiniteMeasure_map _ _
  have hlm : 1 ≤ l + m := by omega
  have hd : ((l + m : ℕ) : ℝ) < (m : ℝ) + l + 1 - δ := by push_cast; linarith
  have hdn : (m : ℝ) + l + 1 - δ ≤ 1 + ((l + m : ℕ) : ℝ) := by push_cast; linarith
  have hc : (m : ℝ) + l + 1 / 2 - δ - ε <
      (l * ((m : ℝ) + l + 1 - δ) + s) / ((l : ℝ) + 1) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hhigh := high_start hl hm hK (by linarith) hsd hσ hμ hc
  obtain ⟨C', hC'⟩ := hpR_frost hμ
  have hgood : ∀ᵐ w : E l, ∀ᵐ v : E m, GoodSource (1 + (l + m)) ((avg σ).map (hpR l m))
      ((m : ℝ) + l + 1 - δ) (hpCol (glue l m (w, v))) :=
    hp_ae_col (ae_goodSource (le_refl 1) hlm hd hC' (1 + (l + m)) (by omega))
  have hlow := hp_cube_lower hK (hp_avg_K hK hσ) hε0
  filter_upwards [hhigh, ae_restrict_of_ae hgood] with w hw1 hw2
  filter_upwards [hw1, hw2, hp_ae_fiber hσ.chart hlow w] with v h1 h2 h3
  haveI : IsFiniteMeasure (fiberM σ w v) := hp_fiber_finite hσ w v
  exact hp_line hlm hK (hp_avg_K hK hσ) hd hdn hμ h2 h1 h3 (hp_carrier hK hσ w v)
    (by push_cast; linarith) (p' := p + ε) (by linarith) (by push_cast; linarith)

end KPlane
