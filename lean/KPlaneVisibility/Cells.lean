-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs

/-!
# Elementary facts on dyadic cubes and polynomial exceptions

Shared by the pieces of Section 9.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

theorem cells_coord_close {j : ℕ} {a b : ℝ} (h : ⌊(2 : ℝ) ^ j * a⌋ = ⌊(2 : ℝ) ^ j * b⌋) :
    |a - b| ≤ (1 / 2 : ℝ) ^ j := by
  have h1 := (Int.abs_sub_lt_one_of_floor_eq_floor h).le
  have hp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos hp] at h1
  have h2 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  calc |a - b| = (1 / 2 : ℝ) ^ j * ((2 : ℝ) ^ j * |a - b|) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ (1 / 2 : ℝ) ^ j * 1 := mul_le_mul_of_nonneg_left h1 h3.le
    _ = (1 / 2 : ℝ) ^ j := mul_one _

theorem cells_dist_le_of {n : ℕ} (x y : E n) {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |x i - y i| ≤ a) :
    dist x y ≤ ((n : ℝ) + 1) * a := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin n, a ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = (n : ℝ) * a ^ 2 := by simp
    _ ≤ (((n : ℝ) + 1) * a) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a)

theorem cells_cube_sub (j : ℕ) (z : Z k m) :
    cube j (cell j z) ⊆ Metric.closedBall z (((k : ℝ) + m + 1) * (1 / 2 : ℝ) ^ j) := by
  intro w hw
  have hw' : cell j w = cell j z := hw
  have h1 : ∀ i, ⌊(2 : ℝ) ^ j * w.1 i⌋ = ⌊(2 : ℝ) ^ j * z.1 i⌋ := fun i ↦
    congrFun (congrArg Prod.fst hw') i
  have h2 : ∀ i, ⌊(2 : ℝ) ^ j * w.2 i⌋ = ⌊(2 : ℝ) ^ j * z.2 i⌋ := fun i ↦
    congrFun (congrArg Prod.snd hw') i
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Metric.mem_closedBall, Prod.dist_eq]
  refine max_le ?_ ?_
  · exact (cells_dist_le_of _ _ h0 fun i ↦ cells_coord_close (h1 i)).trans
      (mul_le_mul_of_nonneg_right (by linarith) h0)
  · exact (cells_dist_le_of _ _ h0 fun i ↦ cells_coord_close (h2 i)).trans
      (mul_le_mul_of_nonneg_right (by linarith) h0)

theorem cells_preimage_cell (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    (cell j : Z k m → _) ⁻¹' {q} = cube j q := by
  ext z
  exact Iff.rfl

theorem cells_measurable_cell (j : ℕ) : Measurable (cell j : Z k m → _) := by
  have hc : ∀ (n : ℕ) (i : Fin n), Measurable fun x : E n ↦ x i := fun n i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  change Measurable fun z : Z k m ↦
    ((fun i ↦ ⌊(2 : ℝ) ^ j * z.1 i⌋ : Fin k → ℤ), (fun i ↦ ⌊(2 : ℝ) ^ j * z.2 i⌋ : Fin m → ℤ))
  refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_) (measurable_pi_iff.2 fun i ↦ ?_)
  · exact Int.measurable_floor.comp (((hc k i).comp measurable_fst).const_mul ((2 : ℝ) ^ j))
  · exact Int.measurable_floor.comp (((hc m i).comp measurable_snd).const_mul ((2 : ℝ) ^ j))

theorem cells_measurable_cube (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube j q : Set (Z k m)) := by
  rw [← cells_preimage_cell]
  exact cells_measurable_cell j (measurableSet_singleton q)

theorem cells_measurable_mass (μ : Measure (Z k m)) (j : ℕ) :
    Measurable fun z : Z k m ↦ μ (cube j (cell j z)) :=
  (measurable_of_countable fun q ↦ μ (cube j q)).comp (cells_measurable_cell j)

/-- Almost every point has a cube of positive mass. -/
theorem cells_ae_cm_pos (μ : Measure (Z k m)) [IsFiniteMeasure μ] (i : ℕ) :
    ∀ᵐ z ∂μ, 0 < cm i μ z := by
  have h : μ (⋃ q ∈ {q | μ (cube i q) = 0}, cube i q) = 0 :=
    (measure_biUnion_null_iff (Set.to_countable _)).mpr fun q hq ↦ hq
  refine measure_mono_null (fun z hz ↦ ?_) h
  have hz' : ¬ 0 < μ.real (cube i (cell i z)) := hz
  refine Set.mem_biUnion (x := cell i z) ?_ rfl
  have h0 : μ.real (cube i (cell i z)) = 0 := le_antisymm (not_lt.mp hz') measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0

/-- The box of matrices has finite volume. -/
theorem cells_box_lt_top (k m : ℕ) (b : ℝ) : (volume : Measure (Mat k m)) (box k m b) < ∞ := by
  have h : IsCompact (Set.pi univ fun _ : Fin m ↦ Set.pi univ fun _ : Fin k ↦ Icc (-b) b) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h2 : (volume : Measure (Fin m → Fin k → ℝ))
      (Set.pi univ fun _ : Fin m ↦ Set.pi univ fun _ : Fin k ↦ Icc (-b) b) < ∞ :=
    h.measure_lt_top
  have h3 : ({A : Fin m → Fin k → ℝ | ∀ i j, |A i j| ≤ b}) ⊆
      Set.pi univ fun _ : Fin m ↦ Set.pi univ fun _ : Fin k ↦ Icc (-b) b := by
    intro A hA i _ j _
    exact abs_le.1 (hA i j)
  exact lt_of_le_of_lt (measure_mono h3) h2

/-- The average of tests of mass at most one is finite. -/
theorem cells_avg_lt_top {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (h : ∀ A, σ A univ ≤ 1) :
    avg σ univ < ∞ := by
  unfold avg
  rw [Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono h) ?_
  rw [lintegral_one, Measure.restrict_apply_univ]
  exact cells_box_lt_top k m 1

/-- It is enough to bound the masses at small scales. -/
theorem PolyExc.of_eventually {P Q : ℕ → ℝ≥0∞} (hQ : PolyExc Q) {T : ℝ≥0∞} (hT : T < ∞)
    (hP : ∀ i, P i ≤ T) (h : ∀ᶠ i in atTop, P i ≤ Q i) : PolyExc P := by
  obtain ⟨κ, C, hκ, hC⟩ := hQ
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp h
  refine ⟨κ, max C (T.toReal * (2 : ℝ) ^ ((i₀ : ℝ) * κ)), hκ, fun i ↦ ?_⟩
  rcases le_or_gt i₀ i with hi | hi
  · exact (hi₀ i hi).trans ((hC i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
  · refine (hP i).trans ?_
    refine (ENNReal.ofReal_toReal hT.ne).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((i₀ : ℝ) * κ) * (2 : ℝ) ^ (-(i : ℝ) * κ) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.one_le_rpow (by norm_num) ?_
      have : (i : ℝ) ≤ i₀ := by exact_mod_cast hi.le
      nlinarith
    calc T.toReal = T.toReal * 1 := (mul_one _).symm
      _ ≤ T.toReal * ((2 : ℝ) ^ ((i₀ : ℝ) * κ) * (2 : ℝ) ^ (-(i : ℝ) * κ)) :=
        mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
      _ = T.toReal * (2 : ℝ) ^ ((i₀ : ℝ) * κ) * (2 : ℝ) ^ (-(i : ℝ) * κ) := by ring
      _ ≤ max C (T.toReal * (2 : ℝ) ^ ((i₀ : ℝ) * κ)) * (2 : ℝ) ^ (-(i : ℝ) * κ) :=
        mul_le_mul_of_nonneg_right (le_max_right C _) (by positivity)

theorem PolyExc.add {P Q : ℕ → ℝ≥0∞} (hP : PolyExc P) (hQ : PolyExc Q) :
    PolyExc fun i ↦ P i + Q i := by
  obtain ⟨κ₁, C₁, hκ₁, h₁⟩ := hP
  obtain ⟨κ₂, C₂, hκ₂, h₂⟩ := hQ
  refine ⟨min κ₁ κ₂, |C₁| + |C₂|, lt_min hκ₁ hκ₂, fun i ↦ ?_⟩
  have key : ∀ C κ : ℝ, min κ₁ κ₂ ≤ κ → ENNReal.ofReal (C * (2 : ℝ) ^ (-(i : ℝ) * κ)) ≤
      ENNReal.ofReal (|C| * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂)) := by
    intro C κ hκ
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add ((h₁ i).trans (key _ _ (min_le_left _ _))) ((h₂ i).trans (key _ _ (min_le_right _ _)))

end KPlane
