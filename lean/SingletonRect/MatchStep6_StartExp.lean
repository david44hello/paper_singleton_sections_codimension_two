-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep2_GWZCor
public import SingletonRect.MatchStep3_PositivePairing
public import SingletonRect.MatchStep5_GaussianEst

/-!
# Proposition 2.1 Step 6: Starting Exponent (`J ≥ s + 2` a.e.)

Proves the "Starting exponent" stage of Proposition 2.1 (`the companion singleton-rectangle paper §2`, without uniqueness):
1. Characterization of `α ≤ lowerDyadicExp v` via eventual dyadic power bounds `v j ≤ (2⁻¹^j)^β`,
   initial bound `J ≥ s`, and ratio upgrade `R ≥ r₀ → J ≥ s + r₀` a.e.
2. Generalized `cell_restoration_bound_general` for arbitrary measures `ν', ν` on a countable
   partition.
3. Fixed-record Gaussian positive pairing bound using `positive_comparison_fixed_A` (`MatchStep3`),
   `KPlane.J_eq_fourier`, `source_annulus_fourier_bound`, and `output_ball_fourier_bound`
   (`MatchStep5`), with Gaussian kernel `exp(-‖w‖² / (2 σ_r²))` and automatic tail decay for
   frequencies `‖ξ‖ ≥ 2 / r`.
4. Monotone rounded record decomposition (`card_monotone_fin_le`, `MatchStep1`), restoration,
   Markov's inequality, and Borel–Cantelli yielding `R ≥ min (j₀ / 2) 2` a.e. whenever `J ≥ j₀` a.e.
5. Two-step bootstrap (`j₀ = s → s + s/2 → s + 2 > 5`) via `prop21_bootstrap_arithmetic`
   (`MatchStep2`), establishing `J ≥ s + 2` at `jointLaw`-a.e. `(A, x)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SingletonRect.MatchHelpers

open KPlane

/-! ### Part 1: Measurability, dyadic cube bounds, and `lowerDyadicExp` calculus -/

lemma measurable_cell_match {k m : ℕ} (j : ℕ) : Measurable (cell (k := k) (m := m) j) := by
  unfold cell
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun i ↦ ?_
    exact Int.measurable_floor.comp
      (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable.comp measurable_fst))
  · refine Measurable.of_eval fun i ↦ ?_
    exact Int.measurable_floor.comp
      (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp measurable_snd))

lemma measurable_outputCell_match {m : ℕ} (j : ℕ) : Measurable (outputCell (m := m) j) := by
  unfold outputCell
  refine Measurable.of_eval fun i ↦ ?_
  exact Int.measurable_floor.comp (measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable)

lemma measurableSet_cube_match {k m : ℕ} (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube j q) :=
  measurable_cell_match j (measurableSet_singleton q)

lemma measurableSet_outputCube_match {m : ℕ} (j : ℕ) (r : Fin m → ℤ) :
    MeasurableSet (outputCube j r) :=
  measurable_outputCell_match j (measurableSet_singleton r)

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma measurable_PA_joint {k m : ℕ} : Measurable (fun p : Mat k m × Z k m ↦ PA p.1 p.2) := by
  have hc : Continuous fun p : Mat k m × Z k m ↦ PA p.1 p.2 := by
    have hmul : Continuous fun p : Mat k m × Z k m ↦ Matrix.toEuclideanLin p.1 p.2.1 := by
      change Continuous fun p : Mat k m × Z k m ↦
        WithLp.toLp 2 (fun i : Fin m ↦ ∑ l : Fin k, p.1 i l * p.2.1 l)
      refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp ?_
      rw [continuous_pi_iff]; intro i
      refine continuous_finset_sum_real _ _ fun l _ ↦ ?_
      exact (((continuous_apply l : Continuous fun r : Fin k → ℝ ↦ r l).comp
        ((continuous_apply i : Continuous fun A : Fin m → Fin k → ℝ ↦ A i).comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) l).comp (continuous_fst.comp continuous_snd)))
    exact (continuous_snd.comp continuous_snd).sub hmul
  exact hc.measurable

lemma measurable_massQ {k m : ℕ} (σ : Kernel (Mat k m) (Z k m)) (j : ℕ) :
    Measurable (massQ σ j) := by
  unfold massQ
  have h : Measurable (fun q : (Fin k → ℤ) × (Fin m → ℤ) ↦ (spatialAvg σ (cube j q)).toReal) :=
    measurable_of_countable _
  exact h.comp (measurable_cell_match j)

lemma measurable_massF {k m : ℕ} (σ : Kernel (Mat k m) (Z k m)) (j : ℕ) :
    Measurable (fun p : Mat k m × Z k m ↦ massF σ j p.1 p.2) := by
  have hEq : (fun p : Mat k m × Z k m ↦ massF σ j p.1 p.2) =
      fun p ↦ (∑' q : (Fin k → ℤ) × (Fin m → ℤ),
        (cube j q).indicator (fun _ ↦ σ p.1 (cube j q)) p.2).toReal := by
    ext ⟨A, x⟩
    unfold massF
    congr 1
    rw [tsum_eq_single (cell j x)]
    · rw [indicator_of_mem (show x ∈ cube j (cell j x) from rfl)]
    · intro q hq
      rw [indicator_of_notMem (show x ∉ cube j q from fun h ↦ hq h.symm)]
  rw [hEq]
  refine ENNReal.measurable_toReal.comp (Measurable.tsum fun q ↦ ?_)
  have h1 : Measurable fun p : Mat k m × Z k m ↦ σ p.1 (cube j q) :=
    (σ.measurable_coe (measurableSet_cube_match j q)).comp measurable_fst
  have hEq2 : (fun p : Mat k m × Z k m ↦ (cube j q).indicator (fun _ ↦ σ p.1 (cube j q)) p.2) =
      {p : Mat k m × Z k m | p.2 ∈ cube j q}.indicator (fun p ↦ σ p.1 (cube j q)) := by
    ext p; by_cases h : p.2 ∈ cube j q <;> simp [h]
  rw [hEq2]
  exact h1.indicator ((measurableSet_cube_match j q).preimage measurable_snd)

lemma measurable_massP {k m : ℕ} (σ : Kernel (Mat k m) (Z k m)) [IsSFiniteKernel σ] (j : ℕ) :
    Measurable (fun p : Mat k m × Z k m ↦ massP σ j p.1 p.2) := by
  have hEq : (fun p : Mat k m × Z k m ↦ massP σ j p.1 p.2) =
      fun p ↦ (∑' r : Fin m → ℤ,
        (outputCube j r).indicator (fun _ ↦ outputPush σ p.1 (outputCube j r)) (PA p.1 p.2)).toReal := by
    ext ⟨A, x⟩
    unfold massP
    congr 1
    rw [tsum_eq_single (outputCell j (PA A x))]
    · rw [indicator_of_mem (show PA A x ∈ outputCube j (outputCell j (PA A x)) from rfl)]
    · intro r hr
      rw [indicator_of_notMem (show PA A x ∉ outputCube j r from fun h ↦ hr h.symm)]
  rw [hEq]
  refine ENNReal.measurable_toReal.comp (Measurable.tsum fun r ↦ ?_)
  have h1 : Measurable fun A : Mat k m ↦ outputPush σ A (outputCube j r) := by
    have hPA_m : Measurable fun p : Mat k m × Z k m ↦ PA p.1 p.2 := measurable_PA_joint
    have hpre : MeasurableSet {p : Mat k m × Z k m | PA p.1 p.2 ∈ outputCube j r} :=
      (measurableSet_outputCube_match j r).preimage hPA_m
    have hker : Measurable fun A : Mat k m ↦ σ A (Prod.mk A ⁻¹' {p | PA p.1 p.2 ∈ outputCube j r}) :=
      Kernel.measurable_kernel_prodMk_left hpre
    have hEq_k : (fun A : Mat k m ↦ outputPush σ A (outputCube j r)) =
        fun A ↦ σ A (Prod.mk A ⁻¹' {p | PA p.1 p.2 ∈ outputCube j r}) := by
      ext A
      have hPA_A : Measurable (PA A) := hPA_m.comp (measurable_const.prodMk measurable_id)
      unfold outputPush
      rw [Measure.map_apply hPA_A (measurableSet_outputCube_match j r)]
      rfl
    rw [hEq_k]; exact hker
  have hEq2 : (fun p : Mat k m × Z k m ↦
      (outputCube j r).indicator (fun _ ↦ outputPush σ p.1 (outputCube j r)) (PA p.1 p.2)) =
      {p : Mat k m × Z k m | PA p.1 p.2 ∈ outputCube j r}.indicator
        (fun p ↦ outputPush σ p.1 (outputCube j r)) := by
    ext p; by_cases h : PA p.1 p.2 ∈ outputCube j r <;> simp [h]
  rw [hEq2]
  exact (h1.comp measurable_fst).indicator ((measurableSet_outputCube_match j r).preimage measurable_PA_joint)

private lemma floor_two_pow_eq_of_le {i j : ℕ} (hij : i ≤ j) {u v : ℝ}
    (h : ⌊(2 : ℝ) ^ j * u⌋ = ⌊(2 : ℝ) ^ j * v⌋) :
    ⌊(2 : ℝ) ^ i * u⌋ = ⌊(2 : ℝ) ^ i * v⌋ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h2 : (2 : ℝ) ^ (i + d) = (2 : ℝ) ^ d * (2 : ℝ) ^ i := by rw [pow_add, mul_comm]
  have hd_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hbounds : ∀ w : ℝ, ((⌊(2 : ℝ) ^ i * w⌋ : ℝ) * (2 : ℝ) ^ d) ≤ (⌊(2 : ℝ) ^ (i + d) * w⌋ : ℝ) ∧
      (⌊(2 : ℝ) ^ (i + d) * w⌋ : ℝ) < (((⌊(2 : ℝ) ^ i * w⌋ : ℝ) + 1) * (2 : ℝ) ^ d) := by
    intro w
    have hf1 := Int.floor_le ((2 : ℝ) ^ i * w)
    have hf2 := Int.lt_floor_add_one ((2 : ℝ) ^ i * w)
    have hlo : ((⌊(2 : ℝ) ^ i * w⌋ * (2 : ℤ) ^ d : ℤ) : ℝ) ≤ (2 : ℝ) ^ (i + d) * w := by
      push_cast; rw [h2, mul_assoc]; nlinarith
    have hlo_z : ⌊(2 : ℝ) ^ i * w⌋ * (2 : ℤ) ^ d ≤ ⌊(2 : ℝ) ^ (i + d) * w⌋ :=
      Int.le_floor.mpr hlo
    have hhi : (2 : ℝ) ^ (i + d) * w < (((⌊(2 : ℝ) ^ i * w⌋ + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) := by
      push_cast; rw [h2, mul_assoc]; nlinarith
    have hhi_z : ⌊(2 : ℝ) ^ (i + d) * w⌋ < (⌊(2 : ℝ) ^ i * w⌋ + 1) * (2 : ℤ) ^ d :=
      Int.floor_lt.mpr hhi
    exact ⟨by exact_mod_cast hlo_z, by exact_mod_cast hhi_z⟩
  obtain ⟨hu1, hu2⟩ := hbounds u
  obtain ⟨hv1, hv2⟩ := hbounds v
  rw [h] at hu1 hu2
  have h1 : (⌊(2 : ℝ) ^ i * u⌋ : ℝ) < (⌊(2 : ℝ) ^ i * v⌋ : ℝ) + 1 := by nlinarith
  have h2' : (⌊(2 : ℝ) ^ i * v⌋ : ℝ) < (⌊(2 : ℝ) ^ i * u⌋ : ℝ) + 1 := by nlinarith
  have h1z : ⌊(2 : ℝ) ^ i * u⌋ < ⌊(2 : ℝ) ^ i * v⌋ + 1 := by exact_mod_cast h1
  have h2z : ⌊(2 : ℝ) ^ i * v⌋ < ⌊(2 : ℝ) ^ i * u⌋ + 1 := by exact_mod_cast h2'
  omega

/-- Dyadic nesting: if `i ≤ j`, then `cube j (cell j x) ⊆ cube i (cell i x)`. -/
lemma cube_subset_cube_of_le {k m : ℕ} {i j : ℕ} (hij : i ≤ j) (x : Z k m) :
    cube j (cell j x) ⊆ cube i (cell i x) := by
  intro w hw
  change cell i w = cell i x
  ext a
  · exact floor_two_pow_eq_of_le hij (congrFun (congrArg Prod.fst hw) a)
  · exact floor_two_pow_eq_of_le hij (congrFun (congrArg Prod.snd hw) a)

/-- Dyadic output nesting: if `i ≤ j`, then `outputCube j (outputCell j y) ⊆ outputCube i (outputCell i y)`. -/
lemma outputCube_subset_outputCube_of_le {m : ℕ} {i j : ℕ} (hij : i ≤ j) (y : E m) :
    outputCube j (outputCell j y) ⊆ outputCube i (outputCell i y) := by
  intro w hw
  change outputCell i w = outputCell i y
  ext b
  exact floor_two_pow_eq_of_le hij (congrFun hw b)

/-- Every dyadic cube `cube j (cell j x)` lies inside `Metric.closedBall x (((max k m : ℝ) + 1) * 2⁻ʲ)`. -/
lemma cube_subset_closedBall_match {k m : ℕ} (j : ℕ) (x : Z k m) :
    cube j (cell j x) ⊆ Metric.closedBall x (((max k m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j) := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff]
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hfloor : ∀ u v : ℝ, ⌊(2 : ℝ) ^ j * u⌋ = ⌊(2 : ℝ) ^ j * v⌋ → |u - v| ≤ (2 : ℝ)⁻¹ ^ j := by
    intro u v heq
    have h1 := Int.floor_le ((2 : ℝ) ^ j * u)
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ j * u)
    have h3 := Int.floor_le ((2 : ℝ) ^ j * v)
    have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ j * v)
    rw [heq] at h1 h2
    have habs : |(2 : ℝ) ^ j * (u - v)| ≤ 1 := by rw [mul_sub, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos h2j] at habs
    rw [inv_pow, ← one_div, le_div_iff₀ h2j]; linarith
  have hnorm_le : ∀ {d : ℕ} (u : E d), (∀ a : Fin d, |u a| ≤ (2 : ℝ)⁻¹ ^ j) →
      ‖u‖ ≤ (d : ℝ) * (2 : ℝ)⁻¹ ^ j := by
    intro d u hu
    have hsq : ‖u‖ ^ 2 = ∑ a : Fin d, |u a| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hle : ∑ a : Fin d, |u a| ^ 2 ≤ ((d : ℝ) * (2 : ℝ)⁻¹ ^ j) ^ 2 := by
      calc ∑ a : Fin d, |u a| ^ 2
          ≤ ∑ _a : Fin d, ((2 : ℝ)⁻¹ ^ j) ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hu a) 2
        _ = (d : ℝ) * ((2 : ℝ)⁻¹ ^ j) ^ 2 := by simp
        _ ≤ (d : ℝ) ^ 2 * ((2 : ℝ)⁻¹ ^ j) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            rcases Nat.eq_zero_or_pos d with rfl | hdpos
            · simp
            · have : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
              nlinarith
        _ = ((d : ℝ) * (2 : ℝ)⁻¹ ^ j) ^ 2 := by ring
    exact le_of_sq_le_sq (by linarith) (by positivity)
  constructor
  · have h1 := hnorm_le (w.1 - x.1) fun a ↦ hfloor (w.1 a) (x.1 a) (congrFun (congrArg Prod.fst hw) a)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left (k : ℝ) (m : ℝ)]) (by positivity))
  · have h2 := hnorm_le (w.2 - x.2) fun b ↦ hfloor (w.2 b) (x.2 b) (congrFun (congrArg Prod.snd hw) b)
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_right (k : ℝ) (m : ℝ)]) (by positivity))

/-- Volume of `box k m b` is `ENNReal.ofReal ((2 * b) ^ (k * m))`. -/
lemma volume_box_match (k m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (volume : Measure (Mat k m)) (box k m b) = ENNReal.ofReal ((2 * b) ^ (k * m)) := by
  change Measure.pi (fun _ : Fin m ↦ (volume : Measure (Fin k → ℝ))) {A | ∀ i j, |A i j| ≤ b} = _
  have hEq : {A : Fin m → Fin k → ℝ | ∀ i j, |A i j| ≤ b} =
      Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin k ↦ Icc (-b) b := by
    ext A; simp only [mem_setOf_eq, mem_univ_pi, mem_Icc, ← abs_le]
  rw [hEq, Measure.pi_pi]
  have hrow : (volume : Measure (Fin k → ℝ)) (Set.pi Set.univ fun _ : Fin k ↦ Icc (-b) b) =
      ENNReal.ofReal ((2 * b) ^ k) := by
    change Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]
    congr 1; ring
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hrow,
    ← ENNReal.ofReal_pow (by positivity), ← pow_mul]

/-- Finiteness of `spatialAvg fam.σ` and `@jointLaw k 2 fam.σ fam.hSFin`. -/
lemma isFiniteMeasure_spatialAvg {k : ℕ} {s : ℝ} {K : Set (Z k 2)} (fam : SingletonFamily k s K) :
    IsFiniteMeasure (spatialAvg fam.σ) := by
  refine ⟨?_⟩
  unfold spatialAvg
  rw [Measure.bind_apply MeasurableSet.univ fam.σ.measurable.aemeasurable]
  have hsub : ∀ A : Mat k 2, fam.σ A univ ≤ (box k 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal fam.Cmass) A := by
    intro A
    by_cases hA : A ∈ box k 2 fam.b
    · rw [indicator_of_mem hA]; exact fam.hmass A
    · rw [indicator_of_notMem hA, fam.hzero A hA]; simp
  have hbox_meas : MeasurableSet (box k 2 fam.b) := by
    have hEq : box k 2 fam.b = ⋂ (i : Fin 2) (j : Fin k), {A : Mat k 2 | |A i j| ≤ fam.b} := by
      ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp ((continuous_apply j).comp (continuous_apply i)))
        continuous_const).measurableSet
  calc ∫⁻ A, fam.σ A univ ∂volume
      ≤ ∫⁻ A, (box k 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal fam.Cmass) A ∂volume := lintegral_mono hsub
    _ = ENNReal.ofReal fam.Cmass * (volume : Measure (Mat k 2)) (box k 2 fam.b) := by
        rw [lintegral_indicator hbox_meas, setLIntegral_const]
    _ = ENNReal.ofReal fam.Cmass * ENNReal.ofReal ((2 * fam.b) ^ (k * 2)) := by
        rw [volume_box_match k 2 fam.hb.le]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma isFiniteMeasure_jointLaw {k : ℕ} {s : ℝ} {K : Set (Z k 2)} (fam : SingletonFamily k s K) :
    IsFiniteMeasure (@jointLaw k 2 fam.σ fam.hSFin) := by
  letI : IsSFiniteKernel fam.σ := fam.hSFin
  haveI := isFiniteMeasure_spatialAvg fam
  refine ⟨?_⟩
  unfold jointLaw
  rw [Measure.compProd_apply MeasurableSet.univ]
  have h1 : (∫⁻ A, fam.σ A (Prod.mk A ⁻¹' univ) ∂volume) = spatialAvg fam.σ univ := by
    unfold spatialAvg
    rw [Measure.bind_apply MeasurableSet.univ fam.σ.measurable.aemeasurable]
    rfl
  rw [h1]
  exact measure_lt_top _ _

/-- Uniform Frostman upper bound on `massF` for all scales `j : ℕ`. -/
lemma massF_le_frost {k : ℕ} {s : ℝ} (hs : 0 < s) {K : Set (Z k 2)} (fam : SingletonFamily k s K) :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ (j : ℕ) (A : Mat k 2) (x : Z k 2),
      massF fam.σ j A x ≤ C_F * ((2 : ℝ)⁻¹ ^ j) ^ s := by
  set D : ℝ := (max k 2 : ℝ) + 1
  have hD : 1 ≤ D := by dsimp [D]; linarith [show (0 : ℝ) ≤ max (k : ℝ) 2 by positivity]
  set C_F : ℝ := max (fam.Cfrost * D ^ s) (fam.Cmass * D ^ s)
  have hCF : 0 < C_F := lt_max_of_lt_left (mul_pos fam.hCfrost (Real.rpow_pos_of_pos (by linarith) s))
  refine ⟨C_F, hCF, fun j A x ↦ ?_⟩
  unfold massF
  have hfin : fam.σ A (cube j (cell j x)) ≤ ENNReal.ofReal fam.Cmass :=
    (measure_mono (subset_univ _)).trans (fam.hmass A)
  have hrad_pos : 0 < D * (2 : ℝ)⁻¹ ^ j := by positivity
  by_cases hle1 : D * (2 : ℝ)⁻¹ ^ j ≤ 1
  · have hm : fam.σ A (cube j (cell j x)) ≤ ENNReal.ofReal (fam.Cfrost * (D * (2 : ℝ)⁻¹ ^ j) ^ s) :=
      (measure_mono (cube_subset_closedBall_match j x)).trans (fam.hfrost A x _ hrad_pos hle1)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    have hCf := fam.hCfrost
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    rw [Real.mul_rpow (by linarith) (by positivity)] at hto
    calc (fam.σ A (cube j (cell j x))).toReal
        ≤ fam.Cfrost * D ^ s * ((2 : ℝ)⁻¹ ^ j) ^ s := by linarith
      _ ≤ C_F * ((2 : ℝ)⁻¹ ^ j) ^ s :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hle1
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    rw [ENNReal.toReal_ofReal fam.hCmass.le] at hto
    have h1le : 1 ≤ D ^ s * ((2 : ℝ)⁻¹ ^ j) ^ s := by
      rw [← Real.mul_rpow (by linarith) (by positivity)]
      exact Real.one_le_rpow hle1.le hs.le
    calc (fam.σ A (cube j (cell j x))).toReal
        ≤ fam.Cmass * 1 := by linarith
      _ ≤ fam.Cmass * (D ^ s * ((2 : ℝ)⁻¹ ^ j) ^ s) :=
          mul_le_mul_of_nonneg_left h1le fam.hCmass.le
      _ = (fam.Cmass * D ^ s) * ((2 : ℝ)⁻¹ ^ j) ^ s := by ring
      _ ≤ C_F * ((2 : ℝ)⁻¹ ^ j) ^ s :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Uniform Frostman upper bound on `massQ` for all scales `j : ℕ`. -/
lemma massQ_le_frost {k : ℕ} {s : ℝ} (hs : 0 < s) {K : Set (Z k 2)} (fam : SingletonFamily k s K) :
    ∃ C_Q : ℝ, 0 < C_Q ∧ ∀ (j : ℕ) (x : Z k 2),
      massQ fam.σ j x ≤ C_Q * ((2 : ℝ)⁻¹ ^ j) ^ s := by
  obtain ⟨C_F, hCF, hF⟩ := massF_le_frost hs fam
  set Vbox : ℝ := (2 * fam.b) ^ (k * 2)
  have hVbox : 0 < Vbox := pow_pos (mul_pos two_pos fam.hb) _
  refine ⟨Vbox * C_F, mul_pos hVbox hCF, fun j x ↦ ?_⟩
  unfold massQ spatialAvg
  rw [Measure.bind_apply (measurableSet_cube_match j _) fam.σ.measurable.aemeasurable]
  have hbox_meas : MeasurableSet (box k 2 fam.b) := by
    have hEq : box k 2 fam.b = ⋂ (i : Fin 2) (l : Fin k), {A : Mat k 2 | |A i l| ≤ fam.b} := by
      ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      (isClosed_le (continuous_abs.comp ((continuous_apply l).comp (continuous_apply i)))
        continuous_const).measurableSet
  have hpw : ∀ A : Mat k 2,
      fam.σ A (cube j (cell j x)) ≤
      (box k 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal (C_F * ((2 : ℝ)⁻¹ ^ j) ^ s)) A := by
    intro A
    by_cases hA : A ∈ box k 2 fam.b
    · rw [indicator_of_mem hA]
      have hfin : fam.σ A (cube j (cell j x)) ≠ ⊤ :=
        ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top |>.ne
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (hF j A x)
    · rw [indicator_of_notMem hA, fam.hzero A hA]; simp
  have hle : ∫⁻ A, fam.σ A (cube j (cell j x)) ∂volume ≤
      ENNReal.ofReal (Vbox * C_F * ((2 : ℝ)⁻¹ ^ j) ^ s) := by
    calc ∫⁻ A, fam.σ A (cube j (cell j x)) ∂volume
        ≤ ∫⁻ A, (box k 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal (C_F * ((2 : ℝ)⁻¹ ^ j) ^ s)) A ∂volume :=
          lintegral_mono hpw
      _ = ENNReal.ofReal (C_F * ((2 : ℝ)⁻¹ ^ j) ^ s) * (volume : Measure (Mat k 2)) (box k 2 fam.b) := by
          rw [lintegral_indicator hbox_meas, setLIntegral_const]
      _ = ENNReal.ofReal (C_F * ((2 : ℝ)⁻¹ ^ j) ^ s) * ENNReal.ofReal Vbox := by
          rw [volume_box_match k 2 fam.hb.le]
      _ = ENNReal.ofReal (Vbox * C_F * ((2 : ℝ)⁻¹ ^ j) ^ s) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Uniform upper bound on `massP` by `fam.Cmass`. -/
lemma massP_le_Cmass {k : ℕ} {s : ℝ} {K : Set (Z k 2)} (fam : SingletonFamily k s K)
    (j : ℕ) (A : Mat k 2) (x : Z k 2) :
    massP fam.σ j A x ≤ fam.Cmass := by
  unfold massP outputPush
  have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hPA_m (measurableSet_outputCube_match j _)]
  have hle : fam.σ A (PA A ⁻¹' outputCube j (outputCell j (PA A x))) ≤ ENNReal.ofReal fam.Cmass :=
    (measure_mono (subset_univ _)).trans (fam.hmass A)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal fam.hCmass.le] at hto

/-- Monotonicity of `massQ` and `massP` in the dyadic scale `i ≤ j`. -/
lemma massQ_anti {k : ℕ} {s : ℝ} {K : Set (Z k 2)} (fam : SingletonFamily k s K)
    {i j : ℕ} (hij : i ≤ j) (x : Z k 2) :
    massQ fam.σ j x ≤ massQ fam.σ i x := by
  haveI := isFiniteMeasure_spatialAvg fam
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (cube_subset_cube_of_le hij x))

lemma massP_anti {k : ℕ} {s : ℝ} {K : Set (Z k 2)} (fam : SingletonFamily k s K)
    {i j : ℕ} (hij : i ≤ j) (A : Mat k 2) (x : Z k 2) :
    massP fam.σ j A x ≤ massP fam.σ i A x := by
  have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
  have hfin : outputPush fam.σ A (outputCube i (outputCell i (PA A x))) ≠ ⊤ := by
    unfold outputPush; rw [Measure.map_apply hPA_m (measurableSet_outputCube_match i _)]
    exact ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top |>.ne
  exact ENNReal.toReal_mono hfin (measure_mono (outputCube_subset_outputCube_of_le hij (PA A x)))

/-- Almost every `(A, x)` has `A ∈ box k 2 fam.b`, `x ∈ K`, and `0 < massF j A x` for all `j : ℕ`. -/
lemma ae_good_base {k : ℕ} {s : ℝ} {K : Set (Z k 2)} (fam : SingletonFamily k s K) :
    ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      p.1 ∈ box k 2 fam.b ∧ p.2 ∈ K ∧ ∀ j : ℕ, 0 < massF fam.σ j p.1 p.2 := by
  letI : IsSFiniteKernel fam.σ := fam.hSFin
  have h1 : ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin), p.1 ∈ box k 2 fam.b := by
    have hbox_meas : MeasurableSet (box k 2 fam.b) := by
      have hEq : box k 2 fam.b = ⋂ (i : Fin 2) (l : Fin k), {A : Mat k 2 | |A i l| ≤ fam.b} := by
        ext A; simp [box]
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
        (isClosed_le (continuous_abs.comp ((continuous_apply l).comp (continuous_apply i)))
          continuous_const).measurableSet
    rw [ae_iff]
    have hEq : {p : Mat k 2 × Z k 2 | ¬p.1 ∈ box k 2 fam.b} = (box k 2 fam.b)ᶜ ×ˢ univ := by
      ext p; simp
    rw [hEq, jointLaw, Measure.compProd_apply (hbox_meas.compl.prod MeasurableSet.univ)]
    refine lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hbox_meas.compl.prod MeasurableSet.univ)) |>.mpr ?_
    refine ae_of_all _ fun A ↦ ?_
    by_cases hA : A ∈ box k 2 fam.b
    · have hemp : Prod.mk A ⁻¹' ((box k 2 fam.b)ᶜ ×ˢ (univ : Set (Z k 2))) = ∅ := by
        ext x; simp [hA]
      dsimp only [Pi.zero_apply]; rw [hemp, measure_empty]
    · dsimp only [Pi.zero_apply]; rw [fam.hzero A hA]; simp
  have h2 : ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin), p.2 ∈ K := by
    rw [ae_iff]
    have hEq : {p : Mat k 2 × Z k 2 | ¬p.2 ∈ K} = univ ×ˢ Kᶜ := by ext p; simp
    rw [hEq, jointLaw, Measure.compProd_apply (MeasurableSet.univ.prod fam.hK.isClosed.measurableSet.compl)]
    refine (lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left (MeasurableSet.univ.prod fam.hK.isClosed.measurableSet.compl))).mpr ?_
    refine ae_of_all _ fun A ↦ ?_
    have hpre : Prod.mk A ⁻¹' ((univ : Set (Mat k 2)) ×ˢ Kᶜ) = Kᶜ := by ext x; simp
    dsimp only [Pi.zero_apply]; rw [hpre, fam.hsupp A]
  have h3 : ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin), ∀ j : ℕ, 0 < massF fam.σ j p.1 p.2 := by
    rw [ae_all_iff]; intro j
    rw [ae_iff]
    have hset_meas : MeasurableSet {p : Mat k 2 × Z k 2 | ¬0 < massF fam.σ j p.1 p.2} :=
      (measurableSet_lt measurable_const (measurable_massF fam.σ j)).compl
    rw [jointLaw, Measure.compProd_apply hset_meas]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hset_meas)).mpr ?_
    refine ae_of_all _ fun A ↦ ?_
    have hsub : Prod.mk A ⁻¹' {p : Mat k 2 × Z k 2 | ¬0 < massF fam.σ j p.1 p.2} ⊆
        ⋃ q : {q : (Fin k → ℤ) × (Fin 2 → ℤ) // fam.σ A (cube j q) = 0}, cube j q.1 := by
      intro x hx
      have hle0 : massF fam.σ j A x ≤ 0 := not_lt.mp hx
      have hfin : fam.σ A (cube j (cell j x)) ≠ ⊤ :=
        ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top |>.ne
      have hzero : fam.σ A (cube j (cell j x)) = 0 := by
        unfold massF at hle0
        exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle0 ENNReal.toReal_nonneg) |>.resolve_right hfin
      exact mem_iUnion.mpr ⟨⟨cell j x, hzero⟩, rfl⟩
    refine measure_mono_null hsub ?_
    exact measure_iUnion_null fun q ↦ q.2
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 using ⟨hp1, hp2, hp3⟩

/-- Characterization of `((α : ℝ) : EReal) ≤ lowerDyadicExp v`: it holds iff for all `β < α`,
`v j ≤ (2⁻¹^j)^β` eventually. -/
lemma le_lowerDyadicExp_of_forall_lt {v : ℕ → ℝ} {α : ℝ}
    (h : ∀ β : ℝ, β < α → ∀ᶠ j : ℕ in atTop, v j ≤ ((2 : ℝ)⁻¹ ^ j) ^ β) :
    ((α : ℝ) : EReal) ≤ lowerDyadicExp v := by
  have hβ : ∀ β : ℝ, β < α → ((β : ℝ) : EReal) ≤ lowerDyadicExp v := by
    intro β hβα
    unfold lowerDyadicExp
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h β hβα, Filter.eventually_ge_atTop (1 : ℕ)] with j hj hj1
    unfold dyadicLog
    split_ifs with hv0
    · exact le_top
    · push Not at hv0
      rw [EReal.coe_le_coe_iff]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      rw [le_div_iff₀ (mul_pos hj_pos hlog2)]
      have hlog_le : Real.log (v j) ≤ Real.log (((2 : ℝ)⁻¹ ^ j) ^ β) :=
        Real.log_le_log hv0 hj
      have hlog_rhs : Real.log (((2 : ℝ)⁻¹ ^ j) ^ β) = -(β * ((j : ℝ) * Real.log 2)) := by
        rw [Real.log_rpow (by positivity), Real.log_pow, Real.log_inv]; ring
      linarith
  by_contra hlt
  push Not at hlt
  cases hL : lowerDyadicExp v with
  | bot =>
    have := hβ (α - 1) (by linarith)
    rw [hL] at this; exact not_le_of_gt (EReal.bot_lt_coe _) this
  | top =>
    rw [hL] at hlt; exact not_lt_of_ge le_top hlt
  | coe r =>
    rw [hL, EReal.coe_lt_coe_iff] at hlt
    have := hβ ((r + α) / 2) (by linarith)
    rw [hL, EReal.coe_le_coe_iff] at this
    linarith

lemma eventually_le_of_lt_lowerDyadicExp {v : ℕ → ℝ} {α β : ℝ}
    (hα : ((α : ℝ) : EReal) ≤ lowerDyadicExp v) (hβα : β < α) :
    ∀ᶠ j : ℕ in atTop, v j ≤ ((2 : ℝ)⁻¹ ^ j) ^ β := by
  have hlt : ((β : ℝ) : EReal) < lowerDyadicExp v := lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hβα) hα
  have hev := Filter.eventually_lt_of_lt_liminf hlt (by isBoundedDefault)
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℕ)] with j hj hj1
  unfold dyadicLog at hj
  split_ifs at hj with hv0
  · exact hv0.trans (by positivity)
  · push Not at hv0
    rw [EReal.coe_lt_coe_iff] at hj
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    rw [lt_div_iff₀ (mul_pos hj_pos hlog2)] at hj
    have hlog_rhs : Real.log (((2 : ℝ)⁻¹ ^ j) ^ β) = -(β * ((j : ℝ) * Real.log 2)) := by
      rw [Real.log_rpow (by positivity), Real.log_pow, Real.log_inv]; ring
    have hlog_lt : Real.log (v j) < Real.log (((2 : ℝ)⁻¹ ^ j) ^ β) := by linarith
    exact (Real.log_lt_log_iff hv0 (by positivity)).mp hlog_lt |>.le

/-- Initial exponent: `J ≥ s` holds everywhere! -/
lemma initial_exponent_ge_s {k : ℕ} {s : ℝ} (hs : 0 < s) {K : Set (Z k 2)}
    (fam : SingletonFamily k s K) (p : Mat k 2 × Z k 2) :
    ((s : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) := by
  obtain ⟨C_Q, hCQ, hQ⟩ := massQ_le_frost hs fam
  refine le_lowerDyadicExp_of_forall_lt fun β hβs ↦ ?_
  have hdiff : 0 < s - β := sub_pos.mpr hβs
  have h2t : Tendsto (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ j) ^ (s - β)) atTop (𝓝 0) := by
    have hEq : (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ j) ^ (s - β)) = fun j ↦ ((2 : ℝ)⁻¹ ^ (s - β)) ^ j := by
      ext j
      rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) j, ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hEq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one (by positivity) (by norm_num) hdiff)
  have hsmall : ∀ᶠ j : ℕ in atTop, (C_Q * fam.Cmass) * ((2 : ℝ)⁻¹ ^ j) ^ (s - β) ≤ 1 := by
    have hlt := (tendsto_order.mp (h2t.const_mul (C_Q * fam.Cmass))).2 1 (by simp)
    filter_upwards [hlt] with j hj using hj.le
  filter_upwards [hsmall] with j hj
  have hq0 : 0 ≤ massQ fam.σ j p.2 := ENNReal.toReal_nonneg
  have hp0 : 0 ≤ massP fam.σ j p.1 p.2 := ENNReal.toReal_nonneg
  calc massQ fam.σ j p.2 * massP fam.σ j p.1 p.2
      ≤ (C_Q * ((2 : ℝ)⁻¹ ^ j) ^ s) * fam.Cmass :=
        mul_le_mul (hQ j p.2) (massP_le_Cmass fam j p.1 p.2) hp0 (by positivity)
    _ = ((C_Q * fam.Cmass) * ((2 : ℝ)⁻¹ ^ j) ^ (s - β)) * ((2 : ℝ)⁻¹ ^ j) ^ β := by
        have hadd : ((2 : ℝ)⁻¹ ^ j) ^ (s - β) * ((2 : ℝ)⁻¹ ^ j) ^ β = ((2 : ℝ)⁻¹ ^ j) ^ s := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        calc (C_Q * ((2 : ℝ)⁻¹ ^ j) ^ s) * fam.Cmass
            = (C_Q * fam.Cmass) * ((2 : ℝ)⁻¹ ^ j) ^ s := by ring
          _ = (C_Q * fam.Cmass) * (((2 : ℝ)⁻¹ ^ j) ^ (s - β) * ((2 : ℝ)⁻¹ ^ j) ^ β) := by rw [hadd]
          _ = _ := by ring
    _ ≤ 1 * ((2 : ℝ)⁻¹ ^ j) ^ β := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = ((2 : ℝ)⁻¹ ^ j) ^ β := one_mul _

/-- Ratio upgrade: if `R ≥ r₀` a.e., then `J ≥ s + r₀` a.e. -/
lemma upgrade_J_from_R {k : ℕ} {s : ℝ} (hs : 0 < s) {K : Set (Z k 2)}
    (fam : SingletonFamily k s K) {r₀ : ℝ}
    (hR : ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      ((r₀ : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
        massF fam.σ j p.1 p.2)) :
    ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      ((s + r₀ : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) := by
  obtain ⟨C_F, hCF, hF⟩ := massF_le_frost hs fam
  filter_upwards [ae_good_base fam, hR] with p ⟨_, _, hfpos⟩ hpR
  refine le_lowerDyadicExp_of_forall_lt fun β hβ ↦ ?_
  set δ : ℝ := (s + r₀ - β) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hev_R := eventually_le_of_lt_lowerDyadicExp hpR (β := r₀ - δ) (by linarith)
  have h2t : Tendsto (fun j : ℕ ↦ C_F * ((2 : ℝ)⁻¹ ^ j) ^ δ) atTop (𝓝 0) := by
    have hEq : (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ j) ^ δ) = fun j ↦ ((2 : ℝ)⁻¹ ^ δ) ^ j := by
      ext j
      rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) j, ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    have ht0 : Tendsto (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ j) ^ δ) atTop (𝓝 0) := by
      rw [hEq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one (by positivity) (by norm_num) hδ)
    simpa using ht0.const_mul C_F
  have hsmall : ∀ᶠ j : ℕ in atTop, C_F * ((2 : ℝ)⁻¹ ^ j) ^ δ ≤ 1 := by
    have hlt := (tendsto_order.mp h2t).2 1 (by simp)
    filter_upwards [hlt] with j hj using hj.le
  filter_upwards [hev_R, hsmall] with j hjR hjS
  have hf_ne : massF fam.σ j p.1 p.2 ≠ 0 := (hfpos j).ne'
  have hmul : massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 =
      (massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 / massF fam.σ j p.1 p.2) * massF fam.σ j p.1 p.2 :=
    (div_mul_cancel₀ _ hf_ne).symm
  rw [hmul]
  have hpow : ((2 : ℝ)⁻¹ ^ j) ^ (r₀ - δ) * ((2 : ℝ)⁻¹ ^ j) ^ s =
      ((2 : ℝ)⁻¹ ^ j) ^ δ * ((2 : ℝ)⁻¹ ^ j) ^ β := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    congr 1; dsimp [δ]; ring
  calc (massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 / massF fam.σ j p.1 p.2) * massF fam.σ j p.1 p.2
      ≤ ((2 : ℝ)⁻¹ ^ j) ^ (r₀ - δ) * (C_F * ((2 : ℝ)⁻¹ ^ j) ^ s) :=
        mul_le_mul hjR (hF j p.1 p.2) (hfpos j).le (by positivity)
    _ = (C_F * ((2 : ℝ)⁻¹ ^ j) ^ δ) * ((2 : ℝ)⁻¹ ^ j) ^ β := by
        calc ((2 : ℝ)⁻¹ ^ j) ^ (r₀ - δ) * (C_F * ((2 : ℝ)⁻¹ ^ j) ^ s)
            = C_F * (((2 : ℝ)⁻¹ ^ j) ^ (r₀ - δ) * ((2 : ℝ)⁻¹ ^ j) ^ s) := by ring
          _ = C_F * (((2 : ℝ)⁻¹ ^ j) ^ δ * ((2 : ℝ)⁻¹ ^ j) ^ β) := by rw [hpow]
          _ = _ := by ring
    _ ≤ 1 * ((2 : ℝ)⁻¹ ^ j) ^ β := mul_le_mul_of_nonneg_right hjS (by positivity)
    _ = ((2 : ℝ)⁻¹ ^ j) ^ β := one_mul _

/-! ### Part 2: General cell restoration bound -/

/-- Generalized cell restoration bound: for ANY two measures `ν', ν` on `X` and any countable
measurable partition `idx : X → ι`, the `ν'`-measure of dropped cells is at most `θ * ν univ`. -/
lemma cell_restoration_general {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (ν' ν : Measure X) (idx : X → ι) (hidx : ∀ q : ι, MeasurableSet (idx ⁻¹' {q}))
    (θ : ℝ≥0∞) :
    ν' {x | ν' (idx ⁻¹' {idx x}) < θ * ν (idx ⁻¹' {idx x})} ≤ θ * ν univ := by
  let bad : Set ι := {q | ν' (idx ⁻¹' {q}) < θ * ν (idx ⁻¹' {q})}
  have hset : {x | ν' (idx ⁻¹' {idx x}) < θ * ν (idx ⁻¹' {idx x})} =
      ⋃ q : ι, if q ∈ bad then idx ⁻¹' {q} else ∅ := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, bad]
    constructor
    · intro hx; exact ⟨idx x, by simp [hx]⟩
    · rintro ⟨q, hq⟩
      by_cases hqb : ν' (idx ⁻¹' {q}) < θ * ν (idx ⁻¹' {q})
      · simp only [hqb, ↓reduceIte] at hq
        have hqx : idx x = q := hq
        rw [hqx]; exact hqb
      · simp only [hqb, ↓reduceIte] at hq; exact False.elim hq
  rw [hset]
  calc ν' (⋃ q : ι, if q ∈ bad then idx ⁻¹' {q} else ∅)
      ≤ ∑' q : ι, ν' (if q ∈ bad then idx ⁻¹' {q} else ∅) := measure_iUnion_le _
    _ ≤ ∑' q : ι, θ * ν (idx ⁻¹' {q}) := by
        refine ENNReal.tsum_le_tsum fun q ↦ ?_
        by_cases hqb : q ∈ bad
        · simp only [hqb, ↓reduceIte]; exact hqb.le
        · simp only [hqb, ↓reduceIte, measure_empty]; exact zero_le
    _ = θ * ∑' q : ι, ν (idx ⁻¹' {q}) := ENNReal.tsum_mul_left
    _ = θ * ν (⋃ q : ι, idx ⁻¹' {q}) := by
        congr 1; symm
        refine measure_iUnion (fun q₁ q₂ hne ↦ ?_) hidx
        rw [Function.onFun, Set.disjoint_left]
        intro x hx1 hx2; exact hne (hx1.symm.trans hx2)
    _ = θ * ν univ := by congr 2; ext x; simp

/-! ### Part 3: Gaussian pairing bound on a single record -/

/-- Covering a compact set `K ⊆ Z k 2` by finitely many unit cubes `cube 0 q`, giving
`(μ' univ).toReal ≤ N_K * Q0` whenever `μ'` is supported on `K` and `∀ q, μ' (cube 0 q) ≤ ofReal Q0`. -/
lemma compact_unit_cube_cover {k : ℕ} {K : Set (Z k 2)} (hK : IsCompact K) :
    ∃ N_K : ℝ, 0 < N_K ∧ ∀ (μ' : Measure (Z k 2)), μ' Kᶜ = 0 →
      ∀ {Q0 : ℝ}, 0 ≤ Q0 → (∀ q, μ' (cube 0 q) ≤ ENNReal.ofReal Q0) →
      μ' univ ≤ ENNReal.ofReal (N_K * Q0) := by
  obtain ⟨R, hR_sub⟩ := hK.isBounded.subset_closedBall (0 : Z k 2)
  set R0 : ℝ := max R 1
  have hR0 : 0 < R0 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  obtain ⟨M, hM⟩ := exists_nat_gt R0
  let box1 : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)
  let box2 : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)
  let cubes : Finset ((Fin k → ℤ) × (Fin 2 → ℤ)) := box1 ×ˢ box2
  refine ⟨(cubes.card : ℝ) + 1, by positivity, fun μ' hsupp Q0 hQ0 hcube ↦ ?_⟩
  have hsub : K ⊆ ⋃ q ∈ cubes, cube 0 q := by
    intro w hw
    have hwR := hR_sub hw
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hwR
    refine mem_biUnion (x := cell 0 w) ?_ (show w ∈ cube 0 (cell 0 w) from rfl)
    rw [Finset.mem_coe, Finset.mem_product]
    have hfl : ∀ u : ℝ, |u| ≤ R → -(M : ℤ) - 1 ≤ ⌊(2 : ℝ) ^ 0 * u⌋ ∧ ⌊(2 : ℝ) ^ 0 * u⌋ ≤ (M : ℤ) + 1 := by
      intro u hu
      rw [pow_zero, one_mul]
      rw [abs_le] at hu
      have h1 := Int.floor_le u
      have h2 := Int.lt_floor_add_one u
      have hR_le : R ≤ R0 := le_max_left R 1
      constructor
      · have hlt : ((-(M : ℤ) - 2 : ℤ) : ℝ) < (⌊u⌋ : ℝ) := by push_cast; linarith
        have : -(M : ℤ) - 2 < ⌊u⌋ := by exact_mod_cast hlt
        omega
      · have hlt : (⌊u⌋ : ℝ) < (((M : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
        have : ⌊u⌋ < (M : ℤ) + 2 := by exact_mod_cast hlt
        omega
    constructor
    · rw [Fintype.mem_piFinset]; intro a; rw [Finset.mem_Icc]
      exact hfl (w.1 a) ((PiLp.norm_apply_le w.1 a).trans hwR.1)
    · rw [Fintype.mem_piFinset]; intro b; rw [Finset.mem_Icc]
      exact hfl (w.2 b) ((PiLp.norm_apply_le w.2 b).trans hwR.2)
  have huniv : μ' univ = μ' K := by
    have h1 := measure_union_add_inter (μ := μ') (s := univ) (t := K)
    rw [← measure_add_measure_compl (μ := μ') hK.isClosed.measurableSet, hsupp, add_zero]
  rw [huniv]
  calc μ' K ≤ μ' (⋃ q ∈ cubes, cube 0 q) := measure_mono hsub
    _ ≤ ∑ q ∈ cubes, μ' (cube 0 q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ cubes, ENNReal.ofReal Q0 := Finset.sum_le_sum fun q _ ↦ hcube q
    _ = ENNReal.ofReal ((cubes.card : ℝ) * Q0) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (((cubes.card : ℝ) + 1) * Q0) := by
        apply ENNReal.ofReal_le_ofReal; nlinarith

/-- Elementary Cauchy–Schwarz for `lintegral` of a product `f * g` on a product space `X × Y`:
`∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x y * g x y) ≤ √((∫⁻ f²).toReal) * √((∫⁻ g²).toReal)` (in `ENNReal`). -/
private lemma lintegral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hIf : ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ ≤ ENNReal.ofReal A)
    (hIg : ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ ≤ ENNReal.ofReal (Real.sqrt (A * B)) := by
  by_cases hA0 : A = 0
  · subst hA0
    rw [zero_mul, Real.sqrt_zero, ENNReal.ofReal_zero]
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hIf
    have hae : ∀ᵐ x ∂μ, ENNReal.ofReal ((f x) ^ 2) = 0 :=
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (hf.pow_const 2))).mp hIf
    have hzero : ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ = 0 := by
      refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (hf.mul hg))).mpr ?_
      filter_upwards [hae] with x hx
      rw [ENNReal.ofReal_eq_zero] at hx
      have hfx : f x = 0 := by nlinarith [hf0 x]
      dsimp only [Function.comp_def, Pi.mul_apply, Pi.zero_apply]
      rw [hfx, zero_mul, ENNReal.ofReal_zero]
    rw [hzero]
  by_cases hB0 : B = 0
  · subst hB0
    rw [mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero]
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hIg
    have hae : ∀ᵐ x ∂μ, ENNReal.ofReal ((g x) ^ 2) = 0 :=
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (hg.pow_const 2))).mp hIg
    have hzero : ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ = 0 := by
      refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (hf.mul hg))).mpr ?_
      filter_upwards [hae] with x hx
      rw [ENNReal.ofReal_eq_zero] at hx
      have hgx : g x = 0 := by nlinarith [hg0 x]
      dsimp only [Function.comp_def, Pi.mul_apply, Pi.zero_apply]
      rw [hgx, mul_zero, ENNReal.ofReal_zero]
    rw [hzero]
  have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  set t : ℝ := Real.sqrt (B / A)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
  -- Pointwise AM-GM: `f * g ≤ (t/2) * f² + (1/(2t)) * g²`!
  have hpw : ∀ x, ENNReal.ofReal (f x * g x) ≤
      ENNReal.ofReal (t / 2) * ENNReal.ofReal ((f x) ^ 2) +
      ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal ((g x) ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : 0 ≤ (t * f x - g x) ^ 2 := sq_nonneg _
    have h1 : 2 * t * (f x * g x) ≤ t ^ 2 * (f x) ^ 2 + (g x) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * t)
    have hEq1 : 2 * t * (f x * g x) / (2 * t) = f x * g x := by field_simp [ht_pos.ne']
    have hEq2 : (t ^ 2 * (f x) ^ 2 + (g x) ^ 2) / (2 * t) =
        t / 2 * (f x) ^ 2 + 1 / (2 * t) * (g x) ^ 2 := by field_simp [ht_pos.ne']
    linarith
  calc ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (t / 2) * ENNReal.ofReal ((f x) ^ 2) +
          ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal ((g x) ^ 2)) ∂μ := lintegral_mono hpw
    _ = ENNReal.ofReal (t / 2) * (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ) +
        ENNReal.ofReal (1 / (2 * t)) * (∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ) := by
        rw [lintegral_add_left (show Measurable fun x ↦ ENNReal.ofReal (t / 2) * ENNReal.ofReal ((f x) ^ 2) from
            measurable_const.mul (ENNReal.measurable_ofReal.comp (hf.pow_const 2))),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (t / 2) * ENNReal.ofReal A + ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal B :=
        add_le_add (mul_le_mul_right hIf _) (mul_le_mul_right hIg _)
    _ = ENNReal.ofReal (t / 2 * A + 1 / (2 * t) * B) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (Real.sqrt (A * B)) := by
        congr 1
        have h1 : t * A = Real.sqrt (A * B) := by
          dsimp [t]
          rw [Real.sqrt_div hB_pos.le, Real.sqrt_mul hA_pos.le]
          have hA_eq : A = Real.sqrt A * Real.sqrt A := (Real.mul_self_sqrt hA_pos.le).symm
          conv_lhs => rw [hA_eq]
          field_simp [(Real.sqrt_pos.mpr hA_pos).ne']
          rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
        have h2 : B / t = Real.sqrt (A * B) := by
          dsimp [t]
          rw [Real.sqrt_div hB_pos.le, Real.sqrt_mul hA_pos.le]
          have hB_eq : B = Real.sqrt B * Real.sqrt B := (Real.mul_self_sqrt hB_pos.le).symm
          conv_lhs => rw [hB_eq]
          field_simp [(Real.sqrt_pos.mpr hB_pos).ne']
          rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
        have hEq : t / 2 * A + 1 / (2 * t) * B = (t * A) / 2 + (B / t) / 2 := by ring
        rw [hEq, h1, h2]; ring

/-- Helper: split a `tsum` on `ℕ → ℝ≥0∞` at `N` (opaque to `whnf`). -/
private lemma ennreal_tsum_split (f : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑' i : ℕ, f i) = (∑ i ∈ Finset.range N, f i) + (∑' d : ℕ, f (d + N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : f N + (∑' d : ℕ, f (d + (N + 1))) = ∑' d : ℕ, f (d + N) := by
      have h0 : (∑' d : ℕ, f (d + N)) = f (0 + N) + ∑' d : ℕ, f (d + 1 + N) :=
        tsum_eq_zero_add' ENNReal.summable
      rw [zero_add] at h0
      rw [h0]
      congr 1
      exact tsum_congr fun d ↦ congrArg f (by omega)
    rw [hstep, ih]

set_option maxHeartbeats 600000 in
/-- **Fixed-record Gaussian positive pairing bound:**
Given any measurable subset `E ⊆ box k 2 fam.b ×ˢ K` with restricted measures `σ'_A`, `μ'`,
`m_tot = (μ' univ).toReal`, dyadic scale `n`, `r = 2⁻ⁿ`, and nonincreasing bin tops `Q_top, P_top`
satisfying the cube bounds on `0 ≤ i ≤ n` and `Q_top i * P_top i ≤ C_rec * r^(-2ε) * (2⁻ⁱ)^j_exp`,
the joint pairing integral satisfies:
`∫⁻ A in box k 2 b, ∫⁻ x, (μ'(cube n) * ν'_A(outputCube n)) / (fam.σ A (cube n)) ∂σ'_A ≤ ofReal (C_pair * √C_rec * m_tot * (n + 1) * r^(min (j_exp / 2) 2 - ε))`. -/
theorem gaussian_pairing_on_record {k : ℕ} (hk : 2 ≤ k) {s : ℝ} {K : Set (Z k 2)}
    (fam : SingletonFamily k s K) :
    ∃ C_pair : ℝ, 0 < C_pair ∧
      ∀ (S : Set (Mat k 2 × Z k 2)), MeasurableSet S →
        ∀ (n : ℕ) {j_exp ε C_rec : ℝ},
          0 < j_exp → 0 < ε → 0 < C_rec →
          ∀ (Q_top P_top : ℕ → ℝ),
            (∀ i ≤ n, 0 ≤ Q_top i ∧ 0 ≤ P_top i) →
            (let μ' : Measure (Z k 2) := ((@jointLaw k 2 fam.σ fam.hSFin).restrict S).map Prod.snd
             (∀ i ≤ n, ∀ q, μ' (cube i q) ≤ ENNReal.ofReal (Q_top i)) ∧
             (∀ A ∈ box k 2 fam.b, ∀ i ≤ n, ∀ r_out,
               ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A) (outputCube i r_out) ≤
                 ENNReal.ofReal (P_top i)) ∧
             (∀ i ≤ n, Q_top i * P_top i ≤ C_rec * ((2 : ℝ)⁻¹ ^ n) ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp)) →
            let μ' : Measure (Z k 2) := ((@jointLaw k 2 fam.σ fam.hSFin).restrict S).map Prod.snd
            ∫⁻ A in box k 2 fam.b,
              ∫⁻ x, μ' (cube n (cell n x)) *
                  (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) (outputCube n (outputCell n (PA A x))) /
                  fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' S)) ∂volume ≤
              ENNReal.ofReal (C_pair * Real.sqrt C_rec * (μ' univ).toReal * ((n : ℝ) + 1) *
                ((2 : ℝ)⁻¹ ^ n) ^ (min (j_exp / 2) 2 - ε)) := by
  letI : IsSFiniteKernel fam.σ := fam.hSFin
  obtain ⟨C_src, hC_src, hsrc⟩ := source_annulus_fourier_bound (k := k) (by omega) fam.hb
  obtain ⟨C_out, hC_out, hout⟩ := output_ball_fourier_bound
  obtain ⟨N_K, hN_K, hcov_K⟩ := compact_unit_cube_cover fam.hK
  set C_diam : ℝ := (2 + fam.b * (k : ℝ)) * (2 : ℝ) + 1
  have hC_diam : 1 ≤ C_diam := by dsimp [C_diam]; linarith [mul_nonneg fam.hb.le (Nat.cast_nonneg k)]
  set Vbox : ℝ := (2 * fam.b) ^ (k * 2)
  have hVbox : 0 < Vbox := pow_pos (mul_pos two_pos fam.hb) _
  -- Unit ball volume in `E 2` is bounded by `4` (inside `[-1, 1]^2`).
  have hvol_B1 : (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1) ≤ ENNReal.ofReal 4 := by
    have hsub : Metric.closedBall (0 : E 2) 1 ⊆ {ξ : E 2 | ∀ i : Fin 2, |ξ i| ≤ 1} := by
      intro ξ hξ i
      rw [Metric.mem_closedBall, dist_zero_right] at hξ
      exact (PiLp.norm_apply_le ξ i).trans hξ
    let e2 : E 2 ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
    have hmp : MeasurePreserving e2 (volume : Measure (E 2)) ((volume : Measure ℝ).prod volume) :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
    have hset : {ξ : E 2 | ∀ i : Fin 2, |ξ i| ≤ 1} = e2 ⁻¹' (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
      ext ξ; simp [e2, Fin.forall_fin_two, abs_le]; tauto
    calc (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) 1)
        ≤ (volume : Measure (E 2)) {ξ : E 2 | ∀ i : Fin 2, |ξ i| ≤ 1} := measure_mono hsub
      _ = ENNReal.ofReal 4 := by
          rw [hset, hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
            Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; norm_num
  set C_ball : ℝ := Real.sqrt ((Vbox * 4 * N_K) * C_out)
  set C_ann : ℝ := Real.sqrt (C_src * C_out)
  set C_pair : ℝ := Real.exp (1 / 2) * (C_diam ^ 2 / (2 * Real.pi)) * (C_ball + 4 * C_ann)
  have hC_pair : 0 < C_pair := by
    have h1 : 0 < C_ball + 4 * C_ann := by
      have : 0 < C_ann := Real.sqrt_pos.mpr (mul_pos hC_src hC_out)
      have : 0 ≤ C_ball := Real.sqrt_nonneg _
      linarith
    positivity
  refine ⟨C_pair, hC_pair, fun S hS n j_exp ε C_rec hj_exp hε hC_rec Q_top P_top hQP_nn ⟨hQ_bd, hP_bd, hQP_prod⟩ ↦ ?_⟩
  haveI := isFiniteMeasure_jointLaw fam
  set μ' : Measure (Z k 2) := ((@jointLaw k 2 fam.σ fam.hSFin).restrict S).map Prod.snd
  haveI : IsFiniteMeasure μ' := by
    refine ⟨?_⟩
    dsimp [μ']
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)
  set m_tot : ℝ := (μ' univ).toReal
  have hm_tot_nn : 0 ≤ m_tot := ENNReal.toReal_nonneg
  set r : ℝ := (2 : ℝ)⁻¹ ^ n
  have hr : 0 < r := by positivity
  set σ_r : ℝ := C_diam * r
  have hσ_r : 0 < σ_r := by positivity
  have hbox_meas : MeasurableSet (box k 2 fam.b) := by
    have hEq : box k 2 fam.b = ⋂ (i : Fin 2) (l : Fin k), {A : Mat k 2 | |A i l| ≤ fam.b} := by
      ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      (isClosed_le (continuous_abs.comp ((continuous_apply l).comp (continuous_apply i)))
        continuous_const).measurableSet
  -- 1. Mass identity: `∫⁻ A in box k 2 b, (ν'_A univ) = μ' univ`.
  have hmass_int : ∫⁻ A in box k 2 fam.b, ((fam.σ A).restrict (Prod.mk A ⁻¹' S)) univ ∂volume = μ' univ := by
    dsimp [μ']
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, jointLaw, Measure.compProd_apply hS, ← lintegral_indicator hbox_meas]
    refine lintegral_congr fun A ↦ ?_
    by_cases hA : A ∈ box k 2 fam.b
    · rw [indicator_of_mem hA, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    · rw [indicator_of_notMem hA, fam.hzero A hA]; simp
  have hμ'_supp : μ' Kᶜ = 0 := by
    dsimp [μ']
    rw [Measure.map_apply measurable_snd fam.hK.isClosed.measurableSet.compl,
      Measure.restrict_apply (fam.hK.isClosed.measurableSet.compl.preimage measurable_snd)]
    refine measure_mono_null Set.inter_subset_left ?_
    rw [jointLaw, Measure.compProd_apply (fam.hK.isClosed.measurableSet.compl.preimage measurable_snd)]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left
      (fam.hK.isClosed.measurableSet.compl.preimage measurable_snd))).mpr (ae_of_all _ fun A ↦ ?_)
    have hpre : Prod.mk A ⁻¹' (Prod.snd ⁻¹' Kᶜ) = Kᶜ := by ext x; simp
    dsimp only [Pi.zero_apply]; rw [hpre, fam.hsupp A]
  -- 2. Apply `positive_comparison_fixed_A` at each `A ∈ box k 2 b` with Gaussian kernel `exp(-‖w‖² / (2 σ_r²))`!
  have hpos_A : ∀ A ∈ box k 2 fam.b,
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) *
        ∫⁻ x, μ' (cube n (cell n x)) *
            (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) (outputCube n (outputCell n (PA A x))) /
            fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' S)) ≤
        ENNReal.ofReal (σ_r ^ 2 / (2 * Real.pi)) *
          ∫⁻ ξ : E 2,
            ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
              ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
              Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume := by
    intro A hA
    set σ'_A : Measure (Z k 2) := (fam.σ A).restrict (Prod.mk A ⁻¹' S)
    set ν'_A : Measure (E 2) := σ'_A.map (PA A)
    have hPA_c : Continuous (PA A) := by
      unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
    haveI : IsFiniteMeasure σ'_A := ⟨by
      dsimp [σ'_A]; rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact (measure_mono (subset_univ _)).trans_lt ((fam.hmass A).trans_lt ENNReal.ofReal_lt_top)⟩
    haveI : IsFiniteMeasure ν'_A := ⟨by
      dsimp [ν'_A]; rw [Measure.map_apply hPA_c.measurable MeasurableSet.univ]; exact measure_lt_top _ _⟩
    haveI : IsFiniteMeasure (μ'.map (PA A)) := ⟨by
      rw [Measure.map_apply hPA_c.measurable MeasurableSet.univ]; exact measure_lt_top _ _⟩
    have hK_lb : ∀ w : E 2, ‖w‖ ≤ C_diam * (2 : ℝ)⁻¹ ^ n →
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) ≤ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * σ_r ^ 2))) := by
      intro w hw
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hsq : ‖w‖ ^ 2 ≤ σ_r ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
      have hdiv : ‖w‖ ^ 2 / (2 * σ_r ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [neg_div]; linarith
    have hcomp := positive_comparison_fixed_A (k := k) (m := 2) fam.hb.le hA n μ' (fam.σ A) σ'_A
      Measure.restrict_le_self
      (fun w : E 2 ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * σ_r ^ 2))))
      (ENNReal.measurable_ofReal.comp (by fun_prop))
      hK_lb
    -- Rewrite RHS of `hcomp` as `ENNReal.ofReal (gE σ_r (μ'.map (PA A)) ν'_A)`.
    have hgE_eq : ∫⁻ x', ∫⁻ y, ENNReal.ofReal (Real.exp (-‖PA A x' - y‖ ^ 2 / (2 * σ_r ^ 2))) ∂ν'_A ∂μ' =
        ENNReal.ofReal (gE σ_r (μ'.map (PA A)) ν'_A) := by
      have hm_inner : Measurable fun z : E 2 ↦
          ∫⁻ y, ENNReal.ofReal (Real.exp (-‖z - y‖ ^ 2 / (2 * σ_r ^ 2))) ∂ν'_A :=
        (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun p : E 2 × E 2 ↦
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ_r ^ 2))).measurable).lintegral_prod_right'
      rw [← lintegral_map hm_inner hPA_c.measurable]
      have hker_int : Integrable (fun p : E 2 × E 2 ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ_r ^ 2)))
          ((μ'.map (PA A)).prod ν'_A) :=
        (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      unfold gE
      rw [ofReal_integral_eq_lintegral_ofReal hker_int.integral_prod_left
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)]
      congr 1; ext z
      have hi : Integrable (fun y : E 2 ↦ Real.exp (-‖z - y‖ ^ 2 / (2 * σ_r ^ 2))) ν'_A :=
        (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm
    -- Bound `gE σ_r (μ'.map (PA A)) ν'_A` via `KPlane.J_eq_fourier`!
    have hJf := J_eq_fourier (μ'.map (PA A)) ν'_A hσ_r
    have hJ_int : Integrable (fun ξ : E 2 ↦
        ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun ν'_A ξ‖ * Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) volume := by
      have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 2)
        (b := ((σ_r ^ 2 / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
      have hg_r : Integrable (fun ξ : E 2 ↦
          ((μ'.map (PA A)).real univ * ν'_A.real univ) * Real.exp (-(σ_r ^ 2 / 2 * ‖ξ‖ ^ 2))) volume := by
        refine (hg.const_mul ((μ'.map (PA A)).real univ * ν'_A.real univ)).congr (ae_of_all _ fun ξ ↦ ?_)
        have e : -((σ_r ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 +
            0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ) = ((-(σ_r ^ 2 / 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
        show _ * ‖Complex.exp _‖ = _
        rw [e, Complex.norm_exp, Complex.ofReal_re]
      refine hg_r.mono' (((measurable_charFun.norm.mul measurable_charFun.norm).mul (by fun_prop)).aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have he : -(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2 = -(σ_r ^ 2 / 2 * ‖ξ‖ ^ 2) := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (norm_charFun_le ξ) (norm_charFun_le ξ) (norm_nonneg _) (by positivity))
        (Real.exp_nonneg _)
    have hJ_le : gE σ_r (μ'.map (PA A)) ν'_A ≤
        (σ_r ^ 2 / (2 * Real.pi)) *
          ∫ ξ : E 2, ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun ν'_A ξ‖ *
            Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) ∂volume := by
      have hgE_J : gE σ_r (μ'.map (PA A)) ν'_A = σ_r ^ 2 * J σ_r (μ'.map (PA A)) ν'_A := by
        unfold J
        have h2 : σ_r ^ (-((2 : ℕ) : ℝ)) = (σ_r ^ 2)⁻¹ := by
          rw [Nat.cast_ofNat, Real.rpow_neg hσ_r.le, Real.rpow_two]
        rw [h2]; field_simp [hσ_r.ne']
      rw [hgE_J]
      have hJ_abs : J σ_r (μ'.map (PA A)) ν'_A ≤
          (2 * Real.pi)⁻¹ *
            ∫ ξ : E 2, ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun ν'_A ξ‖ *
              Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) ∂volume := by
        have hnorm : ‖((J σ_r (μ'.map (PA A)) ν'_A : ℝ) : ℂ)‖ = |J σ_r (μ'.map (PA A)) ν'_A| :=
          Complex.norm_real _
        have hpi : (2 * Real.pi) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
          rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
        have hnorm_rhs : ‖((J σ_r (μ'.map (PA A)) ν'_A : ℝ) : ℂ)‖ ≤
            (2 * Real.pi)⁻¹ *
              ∫ ξ : E 2, ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun ν'_A ξ‖ *
                Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) ∂volume := by
          rw [hJf, norm_mul, Complex.norm_real, show ((2 : ℕ) : ℝ) = 2 by norm_num, hpi,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)))
          dsimp only
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (le_abs_self _).trans (hnorm ▸ hnorm_rhs)
      calc σ_r ^ 2 * J σ_r (μ'.map (PA A)) ν'_A
          ≤ σ_r ^ 2 * ((2 * Real.pi)⁻¹ *
              ∫ ξ : E 2, ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun ν'_A ξ‖ *
                Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) ∂volume) :=
            mul_le_mul_of_nonneg_left hJ_abs (sq_nonneg _)
        _ = _ := by ring
    refine hcomp.trans ?_
    rw [hgE_eq]
    calc ENNReal.ofReal (gE σ_r (μ'.map (PA A)) ν'_A)
        ≤ ENNReal.ofReal ((σ_r ^ 2 / (2 * Real.pi)) *
            ∫ ξ : E 2, ‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun ν'_A ξ‖ *
              Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) ∂volume) := ENNReal.ofReal_le_ofReal hJ_le
      _ = ENNReal.ofReal (σ_r ^ 2 / (2 * Real.pi)) *
            ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ * ‖charFun ν'_A ξ‖ *
              Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume := by
          rw [ENNReal.ofReal_mul (by positivity),
            ofReal_integral_eq_lintegral_ofReal hJ_int (ae_of_all _ fun _ ↦ by positivity)]
  -- 3. Joint measurability of `‖charFun (μ'.map (PA A)) ξ‖` and `‖charFun ν'_A ξ‖` on `Mat k 2 × E 2`.
  have hcf_src_meas : Measurable fun p : Mat k 2 × E 2 ↦ ‖charFun (μ'.map (PA p.1)) p.2‖ := by
    have hEq : (fun p : Mat k 2 × E 2 ↦ charFun (μ'.map (PA p.1)) p.2) =
        fun p ↦ ∫ x : Z k 2, Complex.exp ((inner ℝ (PA p.1 x) p.2 : ℝ) * Complex.I) ∂μ' := by
      ext ⟨A, ξ⟩
      dsimp only
      have hPA_c : Continuous (PA A) := by
        unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
      rw [charFun_apply, integral_map hPA_c.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    have hsm : StronglyMeasurable fun p : Mat k 2 × E 2 ↦
        ∫ x : Z k 2, Complex.exp ((inner ℝ (PA p.1 x) p.2 : ℝ) * Complex.I) ∂μ' := by
      refine StronglyMeasurable.integral_prod_right ?_
      have hc : Continuous fun q : (Mat k 2 × E 2) × Z k 2 ↦
          Complex.exp ((inner ℝ (PA q.1.1 q.2) q.1.2 : ℝ) * Complex.I) := by
        have hPA_c : Continuous fun q : (Mat k 2 × E 2) × Z k 2 ↦ PA q.1.1 q.2 := by
          have hm : Continuous fun q : (Mat k 2 × E 2) × Z k 2 ↦ Matrix.toEuclideanLin q.1.1 q.2.1 := by
            change Continuous fun q : (Mat k 2 × E 2) × Z k 2 ↦
              WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ l : Fin k, q.1.1 i l * q.2.1 l)
            refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
            rw [continuous_pi_iff]; intro i
            exact continuous_finset_sum_real _ _ fun l _ ↦
              ((continuous_apply l : Continuous fun r : Fin k → ℝ ↦ r l).comp
                ((continuous_apply i : Continuous fun A : Fin 2 → Fin k → ℝ ↦ A i).comp (continuous_fst.comp continuous_fst))).mul
                ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) l).comp (continuous_fst.comp continuous_snd))
          exact (continuous_snd.comp continuous_snd).sub hm
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (Continuous.inner hPA_c (continuous_snd.comp continuous_fst))).mul continuous_const)
      exact hc.stronglyMeasurable
    rw [show (fun p : Mat k 2 × E 2 ↦ ‖charFun (μ'.map (PA p.1)) p.2‖) =
        fun p ↦ ‖∫ x : Z k 2, Complex.exp ((inner ℝ (PA p.1 x) p.2 : ℝ) * Complex.I) ∂μ'‖ from by
          ext p; rw [congrFun hEq p]]
    exact hsm.measurable.norm
  have hcf_out_meas : Measurable fun p : Mat k 2 × E 2 ↦
      ‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖ := by
    -- Express `charFun ν'_A ξ` as `∫ x, E.indicator (fun (A, x) ↦ cexp(i ⟨PA A x, ξ⟩)) ∂(fam.σ A)`!
    have hEq : (fun p : Mat k 2 × E 2 ↦
        charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2) =
        fun p ↦ ∫ x : Z k 2, S.indicator (fun q ↦ Complex.exp ((inner ℝ (PA q.1 q.2) p.2 : ℝ) * Complex.I))
          (p.1, x) ∂(fam.σ p.1) := by
      ext ⟨A, ξ⟩
      dsimp only
      have hPA_c : Continuous (PA A) := by
        unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
      have hS_A : MeasurableSet (Prod.mk A ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
      rw [charFun_apply, integral_map hPA_c.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)),
        ← integral_indicator hS_A]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      by_cases hx : (A, x) ∈ S
      · rw [indicator_of_mem (show x ∈ Prod.mk A ⁻¹' S from hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (show x ∉ Prod.mk A ⁻¹' S from hx), indicator_of_notMem hx]
    -- Use `StronglyMeasurable.integral_kernel_prod_right` via pullback kernel `κ(A, ξ) = fam.σ A`!
    let κ : Kernel (Mat k 2 × E 2) (Z k 2) := fam.σ.comap Prod.fst measurable_fst
    haveI : IsSFiniteKernel κ := inferInstance
    have hsm_f : StronglyMeasurable fun q : (Mat k 2 × E 2) × Z k 2 ↦
        S.indicator (fun r : Mat k 2 × Z k 2 ↦ Complex.exp ((inner ℝ (PA r.1 r.2) q.1.2 : ℝ) * Complex.I))
          (q.1.1, q.2) := by
      have hc : Continuous fun q : (Mat k 2 × E 2) × Z k 2 ↦
          Complex.exp ((inner ℝ (PA q.1.1 q.2) q.1.2 : ℝ) * Complex.I) := by
        have hPA_c : Continuous fun q : (Mat k 2 × E 2) × Z k 2 ↦ PA q.1.1 q.2 := by
          have hm : Continuous fun q : (Mat k 2 × E 2) × Z k 2 ↦ Matrix.toEuclideanLin q.1.1 q.2.1 := by
            change Continuous fun q : (Mat k 2 × E 2) × Z k 2 ↦
              WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ l : Fin k, q.1.1 i l * q.2.1 l)
            refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
            rw [continuous_pi_iff]; intro i
            exact continuous_finset_sum_real _ _ fun l _ ↦
              ((continuous_apply l : Continuous fun r : Fin k → ℝ ↦ r l).comp
                ((continuous_apply i : Continuous fun A : Fin 2 → Fin k → ℝ ↦ A i).comp (continuous_fst.comp continuous_fst))).mul
                ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) l).comp (continuous_fst.comp continuous_snd))
          exact (continuous_snd.comp continuous_snd).sub hm
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (Continuous.inner hPA_c (continuous_snd.comp continuous_fst))).mul continuous_const)
      have hpre : MeasurableSet {q : (Mat k 2 × E 2) × Z k 2 | (q.1.1, q.2) ∈ S} :=
        hS.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have hEqI : (fun q : (Mat k 2 × E 2) × Z k 2 ↦
          S.indicator (fun r : Mat k 2 × Z k 2 ↦ Complex.exp ((inner ℝ (PA r.1 r.2) q.1.2 : ℝ) * Complex.I))
            (q.1.1, q.2)) =
          {q : (Mat k 2 × E 2) × Z k 2 | (q.1.1, q.2) ∈ S}.indicator
            (fun q ↦ Complex.exp ((inner ℝ (PA q.1.1 q.2) q.1.2 : ℝ) * Complex.I)) := by
        ext q; by_cases h : (q.1.1, q.2) ∈ S <;> simp [h]
      rw [hEqI]
      exact hc.stronglyMeasurable.indicator hpre
    have hsm : StronglyMeasurable fun p : Mat k 2 × E 2 ↦
        ∫ x : Z k 2, S.indicator (fun r : Mat k 2 × Z k 2 ↦
          Complex.exp ((inner ℝ (PA r.1 r.2) p.2 : ℝ) * Complex.I)) (p.1, x) ∂(κ p) :=
      hsm_f.integral_kernel_prod_right
    have hEq2 : (fun p : Mat k 2 × E 2 ↦
        ‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖) =
        fun p ↦ ‖∫ x : Z k 2, S.indicator (fun r : Mat k 2 × Z k 2 ↦
          Complex.exp ((inner ℝ (PA r.1 r.2) p.2 : ℝ) * Complex.I)) (p.1, x) ∂(κ p)‖ := by
      ext p; rw [congrFun hEq p]; rfl
    rw [hEq2]
    exact hsm.measurable.norm
  -- 4. Bound the integrated frequency pairing over `box k 2 b × E 2` by splitting `E 2` into
  --    `B₀ = closedBall 0 1` and dyadic annuli `A_i = {2^i ≤ ‖ξ‖ < 2^(i+1)}` (`i : ℕ`)!
  let μ_prod : Measure (Mat k 2 × E 2) := (volume.restrict (box k 2 fam.b)).prod volume
  -- Bound on `B₀ = closedBall 0 1`:
  have hB0_bound :
      ∫⁻ A in box k 2 fam.b, ∫⁻ ξ in Metric.closedBall (0 : E 2) 1,
        ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
          Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume ≤
      ENNReal.ofReal (C_ball * Real.sqrt C_rec * m_tot * r ^ (-ε)) := by
    have hμ'_le_Q0 : m_tot ≤ N_K * Q_top 0 := by
      have hle := hcov_K μ' hμ'_supp (hQP_nn 0 (Nat.zero_le n)).1 (hQ_bd 0 (Nat.zero_le n))
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (mul_nonneg hN_K.le (hQP_nn 0 (Nat.zero_le n)).1)] at hto
    have hsrc0 : ∫⁻ p in box k 2 fam.b ×ˢ Metric.closedBall (0 : E 2) 1,
        ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2) ∂(volume.prod volume) ≤
        ENNReal.ofReal ((Vbox * 4 * N_K) * m_tot * Q_top 0) := by
      rw [← Measure.prod_restrict, lintegral_prod (f := fun p : Mat k 2 × E 2 ↦
        ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2))
        (ENNReal.measurable_ofReal.comp (hcf_src_meas.pow_const 2)).aemeasurable]
      have hpw : ∀ A : Mat k 2, ∀ ξ : E 2,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ ^ 2) ≤ ENNReal.ofReal (m_tot ^ 2) := by
        intro A ξ
        apply ENNReal.ofReal_le_ofReal
        have hPA_c : Continuous (PA A) := by
          unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
        have h1 : ‖charFun (μ'.map (PA A)) ξ‖ ≤ (μ'.map (PA A)).real univ := norm_charFun_le ξ
        have h2 : (μ'.map (PA A)).real univ = m_tot := by
          rw [Measure.real, Measure.map_apply hPA_c.measurable MeasurableSet.univ]; rfl
        rw [h2] at h1
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ∫⁻ A in box k 2 fam.b, ∫⁻ ξ in Metric.closedBall (0 : E 2) 1,
            ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ ^ 2) ∂volume ∂volume
          ≤ ∫⁻ _A in box k 2 fam.b, ∫⁻ _ξ in Metric.closedBall (0 : E 2) 1,
              ENNReal.ofReal (m_tot ^ 2) ∂volume ∂volume :=
            setLIntegral_mono' hbox_meas fun A _ ↦ setLIntegral_mono' measurableSet_closedBall fun ξ _ ↦ hpw A ξ
        _ = ENNReal.ofReal (m_tot ^ 2) * (volume (Metric.closedBall (0 : E 2) 1)) * (volume (box k 2 fam.b)) := by
            rw [setLIntegral_const, setLIntegral_const]
        _ ≤ ENNReal.ofReal (m_tot ^ 2) * ENNReal.ofReal 4 * ENNReal.ofReal Vbox := by
            rw [volume_box_match k 2 fam.hb.le]
            exact mul_le_mul_left (mul_le_mul_right hvol_B1 _) _
        _ = ENNReal.ofReal (Vbox * 4 * m_tot ^ 2) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal ((Vbox * 4 * N_K) * m_tot * Q_top 0) := by
            apply ENNReal.ofReal_le_ofReal
            have h1 : m_tot ^ 2 ≤ N_K * Q_top 0 * m_tot := by nlinarith
            nlinarith [mul_pos hVbox (by norm_num : (0 : ℝ) < 4)]
    have hout0 : ∫⁻ p in box k 2 fam.b ×ˢ Metric.closedBall (0 : E 2) 1,
        ENNReal.ofReal (‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖ ^ 2)
          ∂(volume.prod volume) ≤
        ENNReal.ofReal (C_out * m_tot * P_top 0) := by
      rw [← Measure.prod_restrict, lintegral_prod (f := fun p : Mat k 2 × E 2 ↦
        ENNReal.ofReal (‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖ ^ 2))
        (ENNReal.measurable_ofReal.comp (hcf_out_meas.pow_const 2)).aemeasurable]
      have hball_sub : Metric.closedBall (0 : E 2) 1 ⊆ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (0 + 1)) :=
        Metric.closedBall_subset_closedBall (by norm_num)
      have hpw_A : ∀ A ∈ box k 2 fam.b,
          ∫⁻ ξ in Metric.closedBall (0 : E 2) 1,
            ENNReal.ofReal (‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (C_out * P_top 0) * ((fam.σ A).restrict (Prod.mk A ⁻¹' S)) univ := by
        intro A hA
        set σ'_A := (fam.σ A).restrict (Prod.mk A ⁻¹' S)
        set ν'_A := σ'_A.map (PA A)
        have hPA_c : Continuous (PA A) := by
          unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
        haveI : IsFiniteMeasure σ'_A := ⟨by
          dsimp [σ'_A]; rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
          exact (measure_mono (subset_univ _)).trans_lt ((fam.hmass A).trans_lt ENNReal.ofReal_lt_top)⟩
        haveI : IsFiniteMeasure ν'_A := ⟨by
          dsimp [ν'_A]; rw [Measure.map_apply hPA_c.measurable MeasurableSet.univ]; exact measure_lt_top _ _⟩
        have h1 := (lintegral_mono_set hball_sub).trans
          (hout ν'_A 0 (hQP_nn 0 (Nat.zero_le n)).2 (hP_bd A hA 0 (Nat.zero_le n)))
        have hnu_eq : ν'_A univ = σ'_A univ := by
          dsimp [ν'_A]; rw [Measure.map_apply hPA_c.measurable MeasurableSet.univ]; rfl
        have hfin : σ'_A univ ≠ ⊤ := measure_ne_top _ _
        refine h1.trans (le_of_eq ?_)
        rw [hnu_eq, show ((2 : ℝ) ^ 0) ^ 2 = 1 by norm_num, mul_one]
        conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
        rw [← ENNReal.ofReal_mul (mul_nonneg hC_out.le (hQP_nn 0 (Nat.zero_le n)).2)]
        congr 1; ring
      calc ∫⁻ A in box k 2 fam.b, ∫⁻ ξ in Metric.closedBall (0 : E 2) 1,
            ENNReal.ofReal (‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ ^ 2) ∂volume ∂volume
          ≤ ∫⁻ A in box k 2 fam.b,
              ENNReal.ofReal (C_out * P_top 0) * ((fam.σ A).restrict (Prod.mk A ⁻¹' S)) univ ∂volume :=
            setLIntegral_mono' hbox_meas hpw_A
        _ = ENNReal.ofReal (C_out * P_top 0) * μ' univ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass_int]
        _ = ENNReal.ofReal (C_out * m_tot * P_top 0) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ' univ)]
            rw [← ENNReal.ofReal_mul (mul_nonneg hC_out.le (hQP_nn 0 (Nat.zero_le n)).2)]
            congr 1; ring
    have hcs := lintegral_mul_le_sqrt_mul_sqrt (μ := (volume.prod volume).restrict (box k 2 fam.b ×ˢ Metric.closedBall (0 : E 2) 1))
      hcf_src_meas hcf_out_meas (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (by exact mul_nonneg (mul_nonneg (by positivity) hm_tot_nn) (hQP_nn 0 (Nat.zero_le n)).1)
      (by exact mul_nonneg (mul_nonneg hC_out.le hm_tot_nn) (hQP_nn 0 (Nat.zero_le n)).2)
      hsrc0 hout0
    rw [← Measure.prod_restrict, lintegral_prod (f := fun p : Mat k 2 × E 2 ↦
      ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ *
        ‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖))
      (ENNReal.measurable_ofReal.comp (hcf_src_meas.mul hcf_out_meas)).aemeasurable] at hcs
    have hdrop_exp :
        ∫⁻ A in box k 2 fam.b, ∫⁻ ξ in Metric.closedBall (0 : E 2) 1,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
            ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
            Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume ≤
        ∫⁻ A in box k 2 fam.b, ∫⁻ ξ in Metric.closedBall (0 : E 2) 1,
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
            ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖) ∂volume ∂volume := by
      refine setLIntegral_mono' hbox_meas fun A _ ↦ setLIntegral_mono' measurableSet_closedBall fun ξ _ ↦ ?_
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg σ_r, sq_nonneg ‖ξ‖]) (by norm_num)))
    refine hdrop_exp.trans (hcs.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hprod0 := hQP_prod 0 (Nat.zero_le n)
    rw [pow_zero, Real.one_rpow, mul_one] at hprod0
    have hsq_le : (Vbox * 4 * N_K * m_tot * Q_top 0) * (C_out * m_tot * P_top 0) ≤
        ((Vbox * 4 * N_K) * C_out) * C_rec * m_tot ^ 2 * (r ^ (-ε)) ^ 2 := by
      have hr2 : r ^ (-2 * ε) = (r ^ (-ε)) ^ 2 := by
        rw [← Real.rpow_natCast (r ^ (-ε)) 2, ← Real.rpow_mul hr.le]; congr 1; ring
      rw [hr2] at hprod0
      calc (Vbox * 4 * N_K * m_tot * Q_top 0) * (C_out * m_tot * P_top 0)
          = ((Vbox * 4 * N_K) * C_out) * m_tot ^ 2 * (Q_top 0 * P_top 0) := by ring
        _ ≤ ((Vbox * 4 * N_K) * C_out) * m_tot ^ 2 * (C_rec * (r ^ (-ε)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod0 (by positivity)
        _ = _ := by ring
    calc Real.sqrt ((Vbox * 4 * N_K * m_tot * Q_top 0) * (C_out * m_tot * P_top 0))
        ≤ Real.sqrt (((Vbox * 4 * N_K) * C_out) * C_rec * m_tot ^ 2 * (r ^ (-ε)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = C_ball * Real.sqrt C_rec * m_tot * r ^ (-ε) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_sq hm_tot_nn, Real.sqrt_sq (by positivity)]
  -- Bound on a single dyadic annulus `A_i = {2^i ≤ ‖ξ‖ < 2^(i+1)}` (for ANY `i : ℕ`, with cube bounds `Qi, Pi`):
  have hann_bound : ∀ (i : ℕ) {Qi Pi : ℝ}, 0 ≤ Qi → 0 ≤ Pi →
      (∀ q, μ' (cube i q) ≤ ENNReal.ofReal Qi) →
      (∀ A ∈ box k 2 fam.b, ∀ r_out,
        ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A) (outputCube i r_out) ≤ ENNReal.ofReal Pi) →
      ∫⁻ A in box k 2 fam.b,
        ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
            ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖) ∂volume ∂volume ≤
      ENNReal.ofReal (C_ann * m_tot * ((2 : ℝ) ^ i) ^ 2 * Real.sqrt (Qi * Pi)) := by
    intro i Qi Pi hQi hPi hQi_bd hPi_bd
    let Ai : Set (E 2) := {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}
    have hsrc_i : ∫⁻ p in box k 2 fam.b ×ˢ Ai,
        ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2) ∂(volume.prod volume) ≤
        ENNReal.ofReal (C_src * m_tot * ((2 : ℝ) ^ i) ^ 2 * Qi) := by
      rw [← Measure.prod_restrict, lintegral_prod (f := fun p : Mat k 2 × E 2 ↦
        ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ ^ 2))
        (ENNReal.measurable_ofReal.comp (hcf_src_meas.pow_const 2)).aemeasurable]
      exact hsrc μ' i hQi hQi_bd
    have hout_i : ∫⁻ p in box k 2 fam.b ×ˢ Ai,
        ENNReal.ofReal (‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖ ^ 2)
          ∂(volume.prod volume) ≤
        ENNReal.ofReal (C_out * m_tot * ((2 : ℝ) ^ i) ^ 2 * Pi) := by
      rw [← Measure.prod_restrict, lintegral_prod (f := fun p : Mat k 2 × E 2 ↦
        ENNReal.ofReal (‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖ ^ 2))
        (ENNReal.measurable_ofReal.comp (hcf_out_meas.pow_const 2)).aemeasurable]
      have hAi_sub : Ai ⊆ Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (i + 1)) := by
        intro ξ hξ; rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2.le
      have hpw_A : ∀ A ∈ box k 2 fam.b,
          ∫⁻ ξ in Ai,
            ENNReal.ofReal (‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (C_out * ((2 : ℝ) ^ i) ^ 2 * Pi) * ((fam.σ A).restrict (Prod.mk A ⁻¹' S)) univ := by
        intro A hA
        set σ'_A := (fam.σ A).restrict (Prod.mk A ⁻¹' S)
        set ν'_A := σ'_A.map (PA A)
        have hPA_c : Continuous (PA A) := by
          unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
        haveI : IsFiniteMeasure σ'_A := ⟨by
          dsimp [σ'_A]; rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
          exact (measure_mono (subset_univ _)).trans_lt ((fam.hmass A).trans_lt ENNReal.ofReal_lt_top)⟩
        haveI : IsFiniteMeasure ν'_A := ⟨by
          dsimp [ν'_A]; rw [Measure.map_apply hPA_c.measurable MeasurableSet.univ]; exact measure_lt_top _ _⟩
        have h1 := (lintegral_mono_set hAi_sub).trans (hout ν'_A i hPi (hPi_bd A hA))
        have hnu_eq : ν'_A univ = σ'_A univ := by
          dsimp [ν'_A]; rw [Measure.map_apply hPA_c.measurable MeasurableSet.univ]; rfl
        refine h1.trans (le_of_eq ?_)
        rw [hnu_eq]
        conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top σ'_A univ)]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      calc ∫⁻ A in box k 2 fam.b, ∫⁻ ξ in Ai,
            ENNReal.ofReal (‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ ^ 2) ∂volume ∂volume
          ≤ ∫⁻ A in box k 2 fam.b,
              ENNReal.ofReal (C_out * ((2 : ℝ) ^ i) ^ 2 * Pi) * ((fam.σ A).restrict (Prod.mk A ⁻¹' S)) univ ∂volume :=
            setLIntegral_mono' hbox_meas hpw_A
        _ = ENNReal.ofReal (C_out * ((2 : ℝ) ^ i) ^ 2 * Pi) * μ' univ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass_int]
        _ = ENNReal.ofReal (C_out * m_tot * ((2 : ℝ) ^ i) ^ 2 * Pi) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ' univ)]
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hcs := lintegral_mul_le_sqrt_mul_sqrt (μ := (volume.prod volume).restrict (box k 2 fam.b ×ˢ Ai))
      hcf_src_meas hcf_out_meas (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (by positivity) (by positivity) hsrc_i hout_i
    rw [← Measure.prod_restrict, lintegral_prod (f := fun p : Mat k 2 × E 2 ↦
      ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ *
        ‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖))
      (ENNReal.measurable_ofReal.comp (hcf_src_meas.mul hcf_out_meas)).aemeasurable] at hcs
    refine hcs.trans (le_of_eq ?_)
    congr 1
    have hEq : (C_src * m_tot * ((2 : ℝ) ^ i) ^ 2 * Qi) * (C_out * m_tot * ((2 : ℝ) ^ i) ^ 2 * Pi) =
        (C_src * C_out) * (m_tot * ((2 : ℝ) ^ i) ^ 2) ^ 2 * (Qi * Pi) := by ring
    rw [hEq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    dsimp [C_ann]; ring
  -- 5. Combine `B₀`, low/mid annuli `0 ≤ i ≤ n`, and Gaussian-damped tail annuli `i > n`!
  have hfreq_split : ∀ A ∈ box k 2 fam.b,
      ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
        ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
        Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ≤
      (∫⁻ ξ in Metric.closedBall (0 : E 2) 1,
        ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
          Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume) +
      ∑' i : ℕ, ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
        ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
          Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume := by
    intro A _
    let F : E 2 → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
      ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
      Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2))
    have hF_meas : Measurable F :=
      ENNReal.measurable_ofReal.comp
        (((hcf_src_meas.comp (measurable_const.prodMk measurable_id)).mul
          (hcf_out_meas.comp (measurable_const.prodMk measurable_id))).mul (by fun_prop))
    have hAi_meas : ∀ i : ℕ, MeasurableSet {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)} :=
      fun i ↦ (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    have hpw : ∀ ξ : E 2, F ξ ≤ (Metric.closedBall (0 : E 2) 1).indicator F ξ +
        ∑' i : ℕ, ({ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}).indicator F ξ := by
      intro ξ
      by_cases h1 : ‖ξ‖ ≤ 1
      · refine le_trans ?_ le_self_add
        rw [indicator_of_mem (by rwa [Metric.mem_closedBall, dist_zero_right])]
      · push Not at h1
        refine le_trans ?_ le_add_self
        have hexp : ∃ i : ℕ, ‖ξ‖ < (2 : ℝ) ^ (i + 1) := by
          obtain ⟨m, hm⟩ := exists_nat_gt ‖ξ‖
          exact ⟨m, hm.trans_le (by exact_mod_cast (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))).le)⟩
        set i := Nat.find hexp with hi_def
        have hi_lt : ‖ξ‖ < (2 : ℝ) ^ (i + 1) := Nat.find_spec hexp
        have hi_ge : (2 : ℝ) ^ i ≤ ‖ξ‖ := by
          by_cases hi0 : i = 0
          · rw [hi0, pow_zero]; exact h1.le
          · have hprev := Nat.find_min hexp (Nat.sub_lt (Nat.pos_of_ne_zero hi0) zero_lt_one)
            push Not at hprev
            have h1eq : i - 1 + 1 = i := by omega
            rw [← hi_def, h1eq] at hprev; exact hprev
        refine le_trans ?_ (ENNReal.le_tsum i)
        rw [indicator_of_mem (show ξ ∈ {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)} from ⟨hi_ge, hi_lt⟩)]
    calc ∫⁻ ξ : E 2, F ξ ∂volume
        ≤ ∫⁻ ξ : E 2, ((Metric.closedBall (0 : E 2) 1).indicator F ξ +
            ∑' i : ℕ, ({ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}).indicator F ξ) ∂volume :=
          lintegral_mono hpw
      _ = (∫⁻ ξ in Metric.closedBall (0 : E 2) 1, F ξ ∂volume) +
          ∑' i : ℕ, ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)}, F ξ ∂volume := by
          rw [lintegral_add_left (hF_meas.indicator measurableSet_closedBall),
            lintegral_indicator measurableSet_closedBall,
            lintegral_tsum fun i ↦ (hF_meas.indicator (hAi_meas i)).aemeasurable]
          congr 1; exact tsum_congr fun i ↦ lintegral_indicator (hAi_meas i) _
  -- Bound each `i : ℕ` term after integrating over `A ∈ box k 2 b`!
  have hterm_i : ∀ i : ℕ,
      ∫⁻ A in box k 2 fam.b,
        ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
            ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
            Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume ≤
      ENNReal.ofReal (
        if i ≤ n then C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2)
        else 8 * (4 : ℝ)⁻¹ ^ (i - n) * (C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2))) := by
    intro i
    have hAi_meas : MeasurableSet {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)} :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    have hpow_min : ∀ u : ℕ, u ≤ n →
        ((2 : ℝ) ^ u) ^ 2 * (((2 : ℝ)⁻¹ ^ u) ^ j_exp) ^ ((1 : ℝ) / 2) ≤ r ^ (min (j_exp / 2) 2 - 2) := by
      intro u hu
      have hu_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ u := by positivity
      have hEq : ((2 : ℝ) ^ u) ^ 2 * (((2 : ℝ)⁻¹ ^ u) ^ j_exp) ^ ((1 : ℝ) / 2) =
          ((2 : ℝ)⁻¹ ^ u) ^ (j_exp / 2 - 2) := by
        rw [← Real.rpow_mul hu_pos.le,
          show ((2 : ℝ) ^ u) ^ 2 = ((2 : ℝ)⁻¹ ^ u) ^ (-(2 : ℝ)) by
            rw [Real.rpow_neg hu_pos.le, Real.rpow_two, inv_pow, inv_pow, inv_inv],
          ← Real.rpow_add hu_pos]
        congr 1; ring
      rw [hEq]
      have hru : r ≤ (2 : ℝ)⁻¹ ^ u := by
        dsimp [r]; rw [inv_pow, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hu)
      have hu1 : (2 : ℝ)⁻¹ ^ u ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      rcases le_total (j_exp / 2) 2 with hle2 | hge2
      · rw [min_eq_left hle2]
        exact Real.rpow_le_rpow_of_nonpos hr hru (by linarith)
      · rw [min_eq_right hge2, sub_self, Real.rpow_zero]
        exact Real.rpow_le_one hu_pos.le hu1 (by linarith)
    split_ifs with hin
    · -- `i ≤ n`: drop the Gaussian factor (`≤ 1`) and use `hann_bound` with `Q_top i, P_top i`!
      have hdrop :
          ∫⁻ A in box k 2 fam.b,
            ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
                ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
                Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume ≤
          ∫⁻ A in box k 2 fam.b,
            ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
                ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖) ∂volume ∂volume := by
        refine setLIntegral_mono' hbox_meas fun A _ ↦ setLIntegral_mono' hAi_meas fun ξ _ ↦ ?_
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg σ_r, sq_nonneg ‖ξ‖]) (by norm_num)))
      refine hdrop.trans ((hann_bound i (hQP_nn i hin).1 (hQP_nn i hin).2 (hQ_bd i hin) (fun A hA ↦ hP_bd A hA i hin)).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have hsqrt_prod : Real.sqrt (Q_top i * P_top i) ≤
          Real.sqrt C_rec * r ^ (-ε) * (((2 : ℝ)⁻¹ ^ i) ^ j_exp) ^ ((1 : ℝ) / 2) := by
        have h1 := Real.sqrt_le_sqrt (hQP_prod i hin)
        have hr2 : r ^ (-2 * ε) = (r ^ (-ε)) ^ 2 := by
          rw [← Real.rpow_natCast (r ^ (-ε)) 2, ← Real.rpow_mul hr.le]; congr 1; ring
        have h2 : Real.sqrt (C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) =
            Real.sqrt C_rec * r ^ (-ε) * (((2 : ℝ)⁻¹ ^ i) ^ j_exp) ^ ((1 : ℝ) / 2) := by
          rw [hr2, Real.sqrt_mul (mul_nonneg hC_rec.le (sq_nonneg _)), Real.sqrt_mul hC_rec.le,
            Real.sqrt_sq (Real.rpow_nonneg hr.le (-ε))]
          congr 1
          exact Real.sqrt_eq_rpow _
        exact h1.trans_eq h2
      calc C_ann * m_tot * ((2 : ℝ) ^ i) ^ 2 * Real.sqrt (Q_top i * P_top i)
          ≤ C_ann * m_tot * ((2 : ℝ) ^ i) ^ 2 *
              (Real.sqrt C_rec * r ^ (-ε) * (((2 : ℝ)⁻¹ ^ i) ^ j_exp) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hsqrt_prod (by positivity)
        _ = C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) *
              (((2 : ℝ) ^ i) ^ 2 * (((2 : ℝ)⁻¹ ^ i) ^ j_exp) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2) :=
            mul_le_mul_of_nonneg_left (hpow_min i hin) (by positivity)
    · -- `i > n`: pull out Gaussian damping `exp(-4^(i - n) / 2)`, use nesting `cube i ⊆ cube n`!
      have hni : n ≤ i := Nat.le_of_not_ge hin
      set d : ℕ := i - n
      have hi_eq : i = n + d := (Nat.add_sub_of_le hni).symm
      have hexp_le : ∀ ξ ∈ {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) ≤ Real.exp (-((4 : ℝ) ^ d) / 2) := by
        intro ξ hξ
        apply Real.exp_le_exp.mpr
        have h1 : (2 : ℝ) ^ d ≤ σ_r * ‖ξ‖ := by
          have h2i : (2 : ℝ) ^ i = (2 : ℝ) ^ n * (2 : ℝ) ^ d := by rw [hi_eq, pow_add]
          have hprod : r * (2 : ℝ) ^ i = (2 : ℝ) ^ d := by
            dsimp [r]; rw [h2i, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          calc (2 : ℝ) ^ d = 1 * (r * (2 : ℝ) ^ i) := by rw [hprod, one_mul]
            _ ≤ C_diam * (r * ‖ξ‖) := mul_le_mul hC_diam (mul_le_mul_of_nonneg_left hξ.1 hr.le) (by positivity) (by linarith)
            _ = σ_r * ‖ξ‖ := by dsimp [σ_r]; ring
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
        linarith
      have hpull :
          ∫⁻ A in box k 2 fam.b,
            ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
                ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
                Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume ≤
          ENNReal.ofReal (Real.exp (-((4 : ℝ) ^ d) / 2)) *
            ∫⁻ A in box k 2 fam.b,
              ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
                ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
                  ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖) ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hbox_meas fun A _ ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hAi_meas fun ξ hξ ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm (Real.exp _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hexp_le ξ hξ) (by positivity))
      -- Cube nesting: `cube i q ⊆ cube n q'` and `outputCube i r_out ⊆ outputCube n r_out'`!
      have hQi_nest : ∀ q, μ' (cube i q) ≤ ENNReal.ofReal (Q_top n) := by
        intro q
        by_cases hne : (cube i q).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          have hsub : cube i q ⊆ cube n (cell n x₀) := by
            have hq : q = cell i x₀ := hx₀.symm
            rw [hq]; exact cube_subset_cube_of_le hni x₀
          exact (measure_mono hsub).trans (hQ_bd n le_rfl (cell n x₀))
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
      have hPi_nest : ∀ A ∈ box k 2 fam.b, ∀ r_out,
          ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A) (outputCube i r_out) ≤ ENNReal.ofReal (P_top n) := by
        intro A hA r_out
        by_cases hne : (outputCube i r_out).Nonempty
        · obtain ⟨y₀, hy₀⟩ := hne
          have hsub : outputCube i r_out ⊆ outputCube n (outputCell n y₀) := by
            have hr0 : r_out = outputCell i y₀ := hy₀.symm
            rw [hr0]; exact outputCube_subset_outputCube_of_le hni y₀
          exact (measure_mono hsub).trans (hP_bd A hA n le_rfl (outputCell n y₀))
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
      refine hpull.trans ((mul_le_mul_right (hann_bound i (hQP_nn n le_rfl).1 (hQP_nn n le_rfl).2 hQi_nest hPi_nest) _).trans ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      -- Elementary decay: `exp(-4^d / 2) * 4^d ≤ 8 * (4⁻¹)^d` (since `e^x ≥ x² / 2` for `x = 4^d / 2 ≥ 0`)!
      have hdamp : Real.exp (-((4 : ℝ) ^ d) / 2) * (4 : ℝ) ^ d ≤ 8 * (4 : ℝ)⁻¹ ^ d := by
        have hpos : 0 < (4 : ℝ) ^ d := by positivity
        have h2 := Real.pow_div_factorial_le_exp ((4 : ℝ) ^ d / 2) (by positivity) 2
        rw [Nat.factorial_two, Nat.cast_two] at h2
        have hinv : Real.exp (-((4 : ℝ) ^ d) / 2) = (Real.exp ((4 : ℝ) ^ d / 2))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hinv, inv_pow, inv_mul_le_iff₀ (Real.exp_pos _)]
        have hEq : ((4 : ℝ) ^ d / 2) ^ 2 / 2 * (8 * ((4 : ℝ) ^ d)⁻¹) = (4 : ℝ) ^ d := by
          field_simp [hpos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 8 * ((4 : ℝ) ^ d)⁻¹)
        linarith
      have h2i_sq : ((2 : ℝ) ^ i) ^ 2 = (4 : ℝ) ^ d * ((2 : ℝ) ^ n) ^ 2 := by
        rw [hi_eq, pow_add, mul_pow, show ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d by
          rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num]
        ring
      have hsqrt_n : Real.sqrt (Q_top n * P_top n) ≤
          Real.sqrt C_rec * r ^ (-ε) * (((2 : ℝ)⁻¹ ^ n) ^ j_exp) ^ ((1 : ℝ) / 2) := by
        have h1 := Real.sqrt_le_sqrt (hQP_prod n le_rfl)
        have hr2 : r ^ (-2 * ε) = (r ^ (-ε)) ^ 2 := by
          rw [← Real.rpow_natCast (r ^ (-ε)) 2, ← Real.rpow_mul hr.le]; congr 1; ring
        have h2 : Real.sqrt (C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ n) ^ j_exp) =
            Real.sqrt C_rec * r ^ (-ε) * (((2 : ℝ)⁻¹ ^ n) ^ j_exp) ^ ((1 : ℝ) / 2) := by
          rw [hr2, Real.sqrt_mul (mul_nonneg hC_rec.le (sq_nonneg _)), Real.sqrt_mul hC_rec.le,
            Real.sqrt_sq (Real.rpow_nonneg hr.le (-ε))]
          congr 1
          exact Real.sqrt_eq_rpow _
        exact h1.trans_eq h2
      calc Real.exp (-((4 : ℝ) ^ d) / 2) * (C_ann * m_tot * ((2 : ℝ) ^ i) ^ 2 * Real.sqrt (Q_top n * P_top n))
          = (Real.exp (-((4 : ℝ) ^ d) / 2) * (4 : ℝ) ^ d) *
              (C_ann * m_tot * ((2 : ℝ) ^ n) ^ 2 * Real.sqrt (Q_top n * P_top n)) := by
            rw [h2i_sq]; ring
        _ ≤ (8 * (4 : ℝ)⁻¹ ^ d) *
              (C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) *
                (((2 : ℝ) ^ n) ^ 2 * (((2 : ℝ)⁻¹ ^ n) ^ j_exp) ^ ((1 : ℝ) / 2))) := by
            apply mul_le_mul hdamp _ (by positivity) (by positivity)
            calc C_ann * m_tot * ((2 : ℝ) ^ n) ^ 2 * Real.sqrt (Q_top n * P_top n)
                ≤ C_ann * m_tot * ((2 : ℝ) ^ n) ^ 2 *
                    (Real.sqrt C_rec * r ^ (-ε) * (((2 : ℝ)⁻¹ ^ n) ^ j_exp) ^ ((1 : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_left hsqrt_n (by positivity)
              _ = _ := by ring
        _ ≤ (8 * (4 : ℝ)⁻¹ ^ d) *
              (C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow_min n le_rfl) (by positivity)) (by positivity)
  -- 6. Sum over all `i : ℕ` and assemble the final pairing bound!
  set U_ann : ℝ := C_ann * Real.sqrt C_rec * m_tot * r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2)
  have hU_ann_nn : 0 ≤ U_ann := by dsimp [U_ann]; positivity
  have hsum_ann : (∑' i : ℕ, ENNReal.ofReal (if i ≤ n then U_ann else 8 * (4 : ℝ)⁻¹ ^ (i - n) * U_ann)) ≤
      ENNReal.ofReal (4 * ((n : ℝ) + 1) * U_ann) := by
    have hsplit : (∑' i : ℕ, ENNReal.ofReal (if i ≤ n then U_ann else 8 * (4 : ℝ)⁻¹ ^ (i - n) * U_ann)) =
        (∑ i ∈ Finset.range (n + 1), ENNReal.ofReal U_ann) +
        (∑' d : ℕ, ENNReal.ofReal (8 * (4 : ℝ)⁻¹ ^ (d + 1) * U_ann)) := by
      rw [ennreal_tsum_split _ (n + 1)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      · refine tsum_congr fun d ↦ ?_
        have hgt : ¬ (d + (n + 1) ≤ n) := by omega
        rw [if_neg hgt, show d + (n + 1) - n = d + 1 by omega]
    rw [hsplit]
    have h1 : (∑ _i ∈ Finset.range (n + 1), ENNReal.ofReal U_ann) = ENNReal.ofReal (((n : ℝ) + 1) * U_ann) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; push_cast; rfl
    have h2 : (∑' d : ℕ, ENNReal.ofReal (8 * (4 : ℝ)⁻¹ ^ (d + 1) * U_ann)) ≤ ENNReal.ofReal (3 * U_ann) := by
      have hsumm : Summable fun d : ℕ ↦ (4 : ℝ)⁻¹ ^ d :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      have htsum : ∑' d : ℕ, (4 : ℝ)⁻¹ ^ d = 4 / 3 := by
        rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
      have hEq : ∀ d : ℕ, ENNReal.ofReal (8 * (4 : ℝ)⁻¹ ^ (d + 1) * U_ann) =
          ENNReal.ofReal (2 * U_ann) * ENNReal.ofReal ((4 : ℝ)⁻¹ ^ d) := fun d ↦ by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [pow_succ]; ring
      simp_rw [hEq]
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm,
        htsum, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal; nlinarith
    rw [h1]
    refine (add_le_add_right h2 _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hB0_le : ENNReal.ofReal (C_ball * Real.sqrt C_rec * m_tot * r ^ (-ε)) ≤
      ENNReal.ofReal (C_ball * Real.sqrt C_rec * m_tot * ((n : ℝ) + 1) * r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2)) := by
    apply ENNReal.ofReal_le_ofReal
    have hr1 : r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hge1 : 1 ≤ r ^ (min (j_exp / 2) 2 - 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith [min_le_right (j_exp / 2) 2])
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hprod : 1 ≤ ((n : ℝ) + 1) * r ^ (min (j_exp / 2) 2 - 2) := by nlinarith
    have hnn : 0 ≤ C_ball * Real.sqrt C_rec * m_tot * r ^ (-ε) := by positivity
    calc C_ball * Real.sqrt C_rec * m_tot * r ^ (-ε)
        = (C_ball * Real.sqrt C_rec * m_tot * r ^ (-ε)) * 1 := (mul_one _).symm
      _ ≤ (C_ball * Real.sqrt C_rec * m_tot * r ^ (-ε)) * (((n : ℝ) + 1) * r ^ (min (j_exp / 2) 2 - 2)) :=
          mul_le_mul_of_nonneg_left hprod hnn
      _ = _ := by ring
  -- Combine `hpos_A`, `hfreq_split`, `hB0_bound`, and `hterm_i`!
  have hfreq_tot :
      ∫⁻ A in box k 2 fam.b,
        ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
          ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
          Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume ≤
      ENNReal.ofReal ((C_ball + 4 * C_ann) * Real.sqrt C_rec * m_tot * ((n : ℝ) + 1) *
        r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2)) := by
    have hm_joint : Measurable fun p : Mat k 2 × E 2 ↦
        ENNReal.ofReal (‖charFun (μ'.map (PA p.1)) p.2‖ *
          ‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖ *
          Real.exp (-(σ_r ^ 2 * ‖p.2‖ ^ 2) / 2)) :=
      ENNReal.measurable_ofReal.comp ((hcf_src_meas.mul hcf_out_meas).mul (by fun_prop))
    have hAi_meas : ∀ i : ℕ, MeasurableSet {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)} :=
      fun i ↦ (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    calc ∫⁻ A in box k 2 fam.b,
          ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
            ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
            Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume
        ≤ ∫⁻ A in box k 2 fam.b,
            ((∫⁻ ξ in Metric.closedBall (0 : E 2) 1,
              ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
                ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
                Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume) +
            ∑' i : ℕ, ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
                ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
                Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume) ∂volume :=
          setLIntegral_mono' hbox_meas hfreq_split
      _ = (∫⁻ A in box k 2 fam.b, ∫⁻ ξ in Metric.closedBall (0 : E 2) 1,
            ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
              ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
              Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume) +
          ∑' i : ℕ, ∫⁻ A in box k 2 fam.b,
            ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
                ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
                Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume := by
          rw [lintegral_add_left hm_joint.lintegral_prod_right',
            lintegral_tsum fun i ↦ hm_joint.lintegral_prod_right'.aemeasurable]
      _ ≤ ENNReal.ofReal (C_ball * Real.sqrt C_rec * m_tot * r ^ (-ε)) +
          ∑' i : ℕ, ENNReal.ofReal (if i ≤ n then U_ann else 8 * (4 : ℝ)⁻¹ ^ (i - n) * U_ann) :=
          add_le_add hB0_bound (ENNReal.tsum_le_tsum hterm_i)
      _ ≤ ENNReal.ofReal (C_ball * Real.sqrt C_rec * m_tot * ((n : ℝ) + 1) * r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2)) +
          ENNReal.ofReal (4 * ((n : ℝ) + 1) * U_ann) :=
          add_le_add hB0_le hsum_ann
      _ = ENNReal.ofReal ((C_ball + 4 * C_ann) * Real.sqrt C_rec * m_tot * ((n : ℝ) + 1) *
            r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp [U_ann]; ring
  -- Multiply by `exp(1/2)` and `σ_r² / (2π)`!
  have hstep_int :
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) *
        ∫⁻ A in box k 2 fam.b,
          ∫⁻ x, μ' (cube n (cell n x)) *
              (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) (outputCube n (outputCell n (PA A x))) /
              fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' S)) ∂volume ≤
      ENNReal.ofReal (σ_r ^ 2 / (2 * Real.pi)) *
        ENNReal.ofReal ((C_ball + 4 * C_ann) * Real.sqrt C_rec * m_tot * ((n : ℝ) + 1) *
          r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ A in box k 2 fam.b,
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) *
            ∫⁻ x, μ' (cube n (cell n x)) *
                (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) (outputCube n (outputCell n (PA A x))) /
                fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' S)) ∂volume
        ≤ ∫⁻ A in box k 2 fam.b,
            ENNReal.ofReal (σ_r ^ 2 / (2 * Real.pi)) *
              ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
                ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
                Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume :=
          setLIntegral_mono' hbox_meas hpos_A
      _ = ENNReal.ofReal (σ_r ^ 2 / (2 * Real.pi)) *
            ∫⁻ A in box k 2 fam.b,
              ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (μ'.map (PA A)) ξ‖ *
                ‖charFun (((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)) ξ‖ *
                Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_right hfreq_tot _
  have hexp_cancel : ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have hmul := mul_le_mul_right hstep_int (ENNReal.ofReal (Real.exp (1 / 2)))
  rw [← mul_assoc, hexp_cancel, one_mul] at hmul
  refine hmul.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  have hr_pow : r ^ 2 * (r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2)) = r ^ (min (j_exp / 2) 2 - ε) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  dsimp [C_pair, σ_r]
  calc Real.exp (1 / 2) * ((C_diam * r) ^ 2 / (2 * Real.pi) *
        ((C_ball + 4 * C_ann) * Real.sqrt C_rec * m_tot * ((n : ℝ) + 1) *
          r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2)))
      = (Real.exp (1 / 2) * (C_diam ^ 2 / (2 * Real.pi)) * (C_ball + 4 * C_ann)) *
          Real.sqrt C_rec * m_tot * ((n : ℝ) + 1) * (r ^ 2 * (r ^ (-ε) * r ^ (min (j_exp / 2) 2 - 2))) := by ring
    _ = _ := by rw [hr_pow]

/-! ### Part 4: Monotone record decomposition, Markov, Borel–Cantelli, and two-step bootstrap -/

/-- Summability of polynomial-times-exponential sequences `(n + 2)^d * (2⁻¹^ε)^n` for `ε > 0`. -/
lemma summable_poly_two_pow_neg {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 2) ^ d * ((2 : ℝ)⁻¹ ^ n) ^ ε := by
  set r : ℝ := (2 : ℝ)⁻¹ ^ ε
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hε
  set ρ : ℝ := Real.sqrt r
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hr_pos
  have hρ_lt1 : ρ < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hr_lt1
  have hEq : (fun n : ℕ ↦ ((n : ℝ) + 2) ^ d * ((2 : ℝ)⁻¹ ^ n) ^ ε) =
      fun n : ℕ ↦ ((n : ℝ) + 2) ^ d * r ^ n := by
    ext n; congr 1
    dsimp [r]
    rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) n, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [hEq]
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ d * ρ ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one d (r := ρ) hρ_pos.le hρ_lt1
    have h2 : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ d * ρ ^ (n + 2)) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 2)
    have h3 : Tendsto (fun n : ℕ ↦ (ρ ^ 2)⁻¹ * (((n + 2 : ℕ) : ℝ) ^ d * ρ ^ (n + 2))) atTop (𝓝 0) := by
      simpa using h2.const_mul (ρ ^ 2)⁻¹
    refine h3.congr fun n ↦ ?_
    have hp : ρ ^ (n + 2) = ρ ^ 2 * ρ ^ n := by rw [pow_add, mul_comm]
    rw [Nat.cast_add, Nat.cast_ofNat, hp]
    field_simp [(pow_pos hρ_pos 2).ne']
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hρ_pos.le hρ_lt1)
    (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ((n : ℝ) + 2) ^ d * ρ ^ n < 1 := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
  have hr_eq : r ^ n = ρ ^ n * ρ ^ n := by rw [← mul_pow, Real.mul_self_sqrt hr_pos.le]
  rw [hr_eq, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h1.le

set_option maxHeartbeats 800000 in
/-- **Core bootstrap step (Section 2, "Starting exponent"):**
If `J ≥ j₀` a.e. (`0 < j₀`), then `R ≥ min (j₀ / 2) 2` at `jointLaw`-a.e. `(A, x)`. -/
theorem bootstrap_step_startExp {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 < s)
    {K : Set (Z k 2)} (fam : SingletonFamily k s K) {j₀ : ℝ} (hj₀ : 0 < j₀)
    (hJ : ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      ((j₀ : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2)) :
    ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      ((min (j₀ / 2) 2 : ℝ) : EReal) ≤
        lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
          massF fam.σ j p.1 p.2) := by
  letI : IsSFiniteKernel fam.σ := fam.hSFin
  haveI := isFiniteMeasure_spatialAvg fam
  haveI := isFiniteMeasure_jointLaw fam
  obtain ⟨C_Q, hCQ, hQ_frost⟩ := massQ_le_frost hs fam
  obtain ⟨C_pair, hC_pair, hpair⟩ := gaussian_pairing_on_record hk fam
  -- Common upper bound `M₀ = 2 ^ M_int` for all `massQ i x` and `massP i A x`!
  obtain ⟨M_int, hM_int⟩ := exists_nat_gt (max C_Q fam.Cmass + 1)
  set M₀ : ℝ := (2 : ℝ) ^ M_int
  have hM₀_pos : 0 < M₀ := by positivity
  have hQ_le_M0 : ∀ i x, massQ fam.σ i x ≤ M₀ := fun i x ↦ by
    have h1 : ((2 : ℝ)⁻¹ ^ i) ^ s ≤ 1 := Real.rpow_le_one (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) hs.le
    have h2 : massQ fam.σ i x ≤ C_Q := (hQ_frost i x).trans (by nlinarith)
    have h3 : (M_int : ℝ) < M₀ := by dsimp [M₀]; exact_mod_cast Nat.lt_two_pow_self
    linarith [le_max_left C_Q fam.Cmass]
  have hP_le_M0 : ∀ i A x, massP fam.σ i A x ≤ M₀ := fun i A x ↦ by
    have h2 : massP fam.σ i A x ≤ fam.Cmass := massP_le_Cmass fam i A x
    have h3 : (M_int : ℝ) < M₀ := by dsimp [M₀]; exact_mod_cast Nat.lt_two_pow_self
    linarith [le_max_right C_Q fam.Cmass]
  -- Cube covering bounds on `K` and `PA A '' K` for omitting tiny masses `< r^(k+6)`.
  obtain ⟨RK, hRK⟩ := fam.hK.isBounded.subset_closedBall (0 : Z k 2)
  set R_src : ℝ := max RK 1
  have hR_src : 1 ≤ R_src := le_max_right RK 1
  set R_out : ℝ := R_src * (1 + (k : ℝ) * fam.b) + 1
  have hR_out : 1 ≤ R_out := by dsimp [R_out]; nlinarith [mul_nonneg (Nat.cast_nonneg k) fam.hb.le]
  have hbox_meas : MeasurableSet (box k 2 fam.b) := by
    have hEq : box k 2 fam.b = ⋂ (i : Fin 2) (l : Fin k), {A : Mat k 2 | |A i l| ≤ fam.b} := by
      ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      (isClosed_le (continuous_abs.comp ((continuous_apply l).comp (continuous_apply i)))
        continuous_const).measurableSet
  -- Main quantitative claim: for any `j_exp ∈ (0, j₀)`, `J_start : ℕ`, `ε ∈ (0, 1/10)`,
  -- on `E₀(j_exp, J_start)` we have `q_n p_n / f_n ≤ (2⁻¹^n)^(min (j_exp / 2) 2 - 5 ε)` eventually a.e.!
  have hmain_slice : ∀ (j_exp : ℝ) (J_start : ℕ) (ε : ℝ),
      0 < j_exp → j_exp < j₀ → 0 < ε → ε < 1 / 10 →
      ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
        (p.1 ∈ box k 2 fam.b ∧ p.2 ∈ K ∧
          (∀ i ≥ J_start, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp) ∧
          (∀ i : ℕ, 0 < massF fam.σ i p.1 p.2)) →
        ∀ᶠ n : ℕ in atTop,
          massQ fam.σ n p.2 * massP fam.σ n p.1 p.2 / massF fam.σ n p.1 p.2 ≤
            ((2 : ℝ)⁻¹ ^ n) ^ (min (j_exp / 2) 2 - 5 * ε) := by
    intro j_exp J_start ε hj_pos _ hε_pos _
    let E₀ : Set (Mat k 2 × Z k 2) :=
      {p | p.1 ∈ box k 2 fam.b ∧ p.2 ∈ K ∧
        (∀ i ≥ J_start, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp) ∧
        (∀ i : ℕ, 0 < massF fam.σ i p.1 p.2)}
    have hE₀_meas : MeasurableSet E₀ := by
      have h1 : MeasurableSet {p : Mat k 2 × Z k 2 | p.1 ∈ box k 2 fam.b} := hbox_meas.preimage measurable_fst
      have h2 : MeasurableSet {p : Mat k 2 × Z k 2 | p.2 ∈ K} := fam.hK.isClosed.measurableSet.preimage measurable_snd
      have h3 : MeasurableSet {p : Mat k 2 × Z k 2 | ∀ i ≥ J_start,
          massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp} := by
        have hEq : {p : Mat k 2 × Z k 2 | ∀ i ≥ J_start,
            massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp} =
            ⋂ (i : ℕ) (_ : i ≥ J_start),
              {p : Mat k 2 × Z k 2 | massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp} := by
          ext p; simp
        rw [hEq]
        exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le (((measurable_massQ fam.σ i).comp measurable_snd).mul (measurable_massP fam.σ i))
            measurable_const
      have h4 : MeasurableSet {p : Mat k 2 × Z k 2 | ∀ i : ℕ, 0 < massF fam.σ i p.1 p.2} := by
        have hEq : {p : Mat k 2 × Z k 2 | ∀ i : ℕ, 0 < massF fam.σ i p.1 p.2} =
            ⋂ i : ℕ, {p : Mat k 2 × Z k 2 | 0 < massF fam.σ i p.1 p.2} := by ext p; simp
        rw [hEq]
        exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_massF fam.σ i)
      exact h1.inter (h2.inter (h3.inter h4))
    -- Fixed bin count `B` independent of `n`!
    set B : ℕ := Nat.ceil (((k : ℝ) + 7 + (M_int : ℝ)) / ε) + 1
    set C_rec : ℝ := max 1 (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp)
    have hC_rec : 0 < C_rec := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set μ_tot : ℝ := (spatialAvg fam.σ univ).toReal
    have hμ_tot_nn : 0 ≤ μ_tot := ENNReal.toReal_nonneg
    set Vbox : ℝ := (2 * fam.b) ^ (k * 2)
    have hVbox : 0 < Vbox := pow_pos (mul_pos two_pos fam.hb) _
    -- Define the bad event `Bad n` at each scale `n` and bound its `jointLaw` measure by a summable sequence!
    let Bad : ℕ → Set (Mat k 2 × Z k 2) := fun n ↦
      {p ∈ E₀ | ((2 : ℝ)⁻¹ ^ n) ^ (min (j_exp / 2) 2 - 5 * ε) <
        massQ fam.σ n p.2 * massP fam.σ n p.1 p.2 / massF fam.σ n p.1 p.2}
    have hBad_bound : ∃ C_tot : ℝ, 0 < C_tot ∧ ∀ n : ℕ, max J_start 1 ≤ n →
        (@jointLaw k 2 fam.σ fam.hSFin) (Bad n) ≤
          ENNReal.ofReal (C_tot * ((n : ℝ) + 2) ^ (2 * B + 1) * ((2 : ℝ)⁻¹ ^ n) ^ ε) := by
      set C_tiny_Q : ℝ := (2 * R_src + 5) ^ (k + 2)
      set C_tiny_P : ℝ := Vbox * (2 * R_out + 5) ^ 2
      set C_tot : ℝ := C_tiny_Q + C_tiny_P + 2 * μ_tot + C_pair * Real.sqrt C_rec * μ_tot + 1
      refine ⟨C_tot, by positivity, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_of_max_le_right hn
      set r : ℝ := (2 : ℝ)⁻¹ ^ n
      have hr_pos : 0 < r := by positivity
      have hr_le_half : r ≤ 1 / 2 := by
        dsimp [r]; rw [inv_pow]
        have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn1
        rw [one_div]; exact inv_anti₀ (by norm_num) this
      set thresh : ℝ := r ^ (k + 6)
      -- Split `Bad n` into: (a) tiny `massQ < thresh`, (b) tiny `massP < thresh`, (c) non-tiny in some record!
      let TinyQ : Set (Mat k 2 × Z k 2) := {p ∈ E₀ | massQ fam.σ n p.2 < thresh}
      let TinyP : Set (Mat k 2 × Z k 2) := {p ∈ E₀ | massP fam.σ n p.1 p.2 < thresh}
      let GoodN : Set (Mat k 2 × Z k 2) :=
        {p ∈ E₀ | thresh ≤ massQ fam.σ n p.2 ∧ thresh ≤ massP fam.σ n p.1 p.2}
      -- (a) Bound `jointLaw TinyQ ≤ ofReal (C_tiny_Q * r^4)`!
      have hTinyQ : (@jointLaw k 2 fam.σ fam.hSFin) TinyQ ≤ ENNReal.ofReal (C_tiny_Q * r ^ 4) := by
        set Mq : ℤ := ⌈(2 : ℝ) ^ n * R_src⌉ + 1
        let box1 : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-Mq) Mq
        let box2 : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-Mq) Mq
        let cubes : Finset ((Fin k → ℤ) × (Fin 2 → ℤ)) := box1 ×ˢ box2
        let smallCubes := cubes.filter fun q ↦ (spatialAvg fam.σ (cube n q)).toReal < thresh
        have hsub_Q : TinyQ ⊆ univ ×ˢ ⋃ q ∈ smallCubes, cube n q := by
          intro ⟨A, x⟩ ⟨⟨_, hxK, _, _⟩, hlt⟩
          refine ⟨mem_univ A, mem_biUnion (x := cell n x) ?_ (show x ∈ cube n (cell n x) from rfl)⟩
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨?_, hlt⟩
          rw [Finset.mem_product]
          have hxR := hRK hxK
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hxR
          have hfl : ∀ u : ℝ, |u| ≤ RK → -Mq ≤ ⌊(2 : ℝ) ^ n * u⌋ ∧ ⌊(2 : ℝ) ^ n * u⌋ ≤ Mq := by
            intro u hu
            have hu' : |u| ≤ R_src := hu.trans (le_max_left RK 1)
            have hsc : |(2 : ℝ) ^ n * u| ≤ (2 : ℝ) ^ n * R_src := by
              rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left hu' (by positivity)
            rw [abs_le] at hsc
            have hf1 := Int.floor_le ((2 : ℝ) ^ n * u)
            have hf2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * u)
            have hceil := Int.le_ceil ((2 : ℝ) ^ n * R_src)
            have hMq : (Mq : ℝ) = (⌈(2 : ℝ) ^ n * R_src⌉ : ℝ) + 1 := by dsimp [Mq]; push_cast; rfl
            constructor
            · have h1 : ((-Mq - 1 : ℤ) : ℝ) < (⌊(2 : ℝ) ^ n * u⌋ : ℝ) := by push_cast; linarith
              have : -Mq - 1 < ⌊(2 : ℝ) ^ n * u⌋ := by exact_mod_cast h1
              omega
            · have h1 : (⌊(2 : ℝ) ^ n * u⌋ : ℝ) < ((Mq + 1 : ℤ) : ℝ) := by push_cast; linarith
              have : ⌊(2 : ℝ) ^ n * u⌋ < Mq + 1 := by exact_mod_cast h1
              omega
          constructor
          · rw [Fintype.mem_piFinset]; intro a; rw [Finset.mem_Icc]
            exact hfl (x.1 a) ((PiLp.norm_apply_le x.1 a).trans hxR.1)
          · rw [Fintype.mem_piFinset]; intro b; rw [Finset.mem_Icc]
            exact hfl (x.2 b) ((PiLp.norm_apply_le x.2 b).trans hxR.2)
        have hcard_le : (cubes.card : ℝ) ≤ C_tiny_Q * ((2 : ℝ) ^ n) ^ (k + 2) := by
          have hMq_nn : 0 ≤ Mq := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ n * R_src := by positivity
            have h1 : (0 : ℤ) ≤ ⌈(2 : ℝ) ^ n * R_src⌉ := Int.ceil_nonneg this
            dsimp [Mq]; omega
          have hIcc : ((Finset.Icc (-Mq) Mq).card : ℝ) ≤ (2 * R_src + 5) * (2 : ℝ) ^ n := by
            rw [Int.card_Icc]
            have hnn : 0 ≤ Mq + 1 - (-Mq) := by omega
            have hcast : ((Mq + 1 - -Mq).toNat : ℝ) = (2 * Mq + 1 : ℤ) := by
              have h1 : (Mq + 1 - -Mq).toNat = (2 * Mq + 1).toNat := by congr 1; omega
              rw [h1]; exact_mod_cast Int.toNat_of_nonneg (by omega)
            rw [hcast]
            have hceil_lt := Int.ceil_lt_add_one ((2 : ℝ) ^ n * R_src)
            have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            have hMq_r : (Mq : ℝ) = (⌈(2 : ℝ) ^ n * R_src⌉ : ℝ) + 1 := by dsimp [Mq]; push_cast; rfl
            push_cast; linarith
          have h1 : (box1.card : ℝ) = ((Finset.Icc (-Mq) Mq).card : ℝ) ^ k := by
            dsimp [box1]; rw [Fintype.card_piFinset]; simp
          have h2 : (box2.card : ℝ) = ((Finset.Icc (-Mq) Mq).card : ℝ) ^ 2 := by
            dsimp [box2]; rw [Fintype.card_piFinset]; simp
          dsimp [cubes, C_tiny_Q]
          rw [Finset.card_product, Nat.cast_mul, h1, h2, ← pow_add, ← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hIcc (k + 2)
        have hmeas_U : MeasurableSet (⋃ q ∈ smallCubes, cube n q) :=
          Finset.measurableSet_biUnion _ fun q _ ↦ measurableSet_cube_match n q
        have hjl_eq : (@jointLaw k 2 fam.σ fam.hSFin) (univ ×ˢ ⋃ q ∈ smallCubes, cube n q) =
            spatialAvg fam.σ (⋃ q ∈ smallCubes, cube n q) := by
          unfold jointLaw spatialAvg
          rw [Measure.compProd_apply (MeasurableSet.univ.prod hmeas_U),
            Measure.bind_apply hmeas_U fam.σ.measurable.aemeasurable]
          refine lintegral_congr fun A ↦ by congr 1; ext x; simp
        calc (@jointLaw k 2 fam.σ fam.hSFin) TinyQ
            ≤ spatialAvg fam.σ (⋃ q ∈ smallCubes, cube n q) := hjl_eq ▸ measure_mono hsub_Q
          _ ≤ ∑ q ∈ smallCubes, spatialAvg fam.σ (cube n q) := measure_biUnion_finset_le _ _
          _ ≤ ∑ _q ∈ smallCubes, ENNReal.ofReal thresh := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hlt : (spatialAvg fam.σ (cube n q)).toReal < thresh := (Finset.mem_filter.mp hq).2
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal hlt.le
          _ = ENNReal.ofReal ((smallCubes.card : ℝ) * thresh) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal (C_tiny_Q * r ^ 4) := by
              apply ENNReal.ofReal_le_ofReal
              have hsc : (smallCubes.card : ℝ) ≤ (cubes.card : ℝ) := by
                exact_mod_cast Finset.card_filter_le _ _
              have hprod : ((2 : ℝ) ^ n) ^ (k + 2) * thresh = r ^ 4 := by
                dsimp [thresh, r]
                have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
                rw [inv_pow, inv_pow, inv_pow, show k + 6 = (k + 2) + 4 by omega,
                  pow_add _ (k + 2) 4, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h2n), one_mul]
              calc (smallCubes.card : ℝ) * thresh
                  ≤ (C_tiny_Q * ((2 : ℝ) ^ n) ^ (k + 2)) * thresh :=
                    mul_le_mul_of_nonneg_right (hsc.trans hcard_le) (by positivity)
                _ = C_tiny_Q * (((2 : ℝ) ^ n) ^ (k + 2) * thresh) := by ring
                _ = C_tiny_Q * r ^ 4 := by rw [hprod]
      -- (b) Bound `jointLaw TinyP ≤ ofReal (C_tiny_P * r^4)`!
      have hTinyP : (@jointLaw k 2 fam.σ fam.hSFin) TinyP ≤ ENNReal.ofReal (C_tiny_P * r ^ 4) := by
        set Mp : ℤ := ⌈(2 : ℝ) ^ n * R_out⌉ + 1
        let ocubes : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-Mp) Mp
        have hcard_le : (ocubes.card : ℝ) ≤ (2 * R_out + 5) ^ 2 * ((2 : ℝ) ^ n) ^ 2 := by
          have hMp_nn : 0 ≤ Mp := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ n * R_out := by positivity
            have h1 : (0 : ℤ) ≤ ⌈(2 : ℝ) ^ n * R_out⌉ := Int.ceil_nonneg this
            dsimp [Mp]; omega
          have hIcc : ((Finset.Icc (-Mp) Mp).card : ℝ) ≤ (2 * R_out + 5) * (2 : ℝ) ^ n := by
            rw [Int.card_Icc]
            have hcast : ((Mp + 1 - -Mp).toNat : ℝ) = (2 * Mp + 1 : ℤ) := by
              have h1 : (Mp + 1 - -Mp).toNat = (2 * Mp + 1).toNat := by congr 1; omega
              rw [h1]; exact_mod_cast Int.toNat_of_nonneg (by omega)
            rw [hcast]
            have hceil_lt := Int.ceil_lt_add_one ((2 : ℝ) ^ n * R_out)
            have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            have hMp_r : (Mp : ℝ) = (⌈(2 : ℝ) ^ n * R_out⌉ : ℝ) + 1 := by dsimp [Mp]; push_cast; rfl
            push_cast; linarith
          dsimp [ocubes]; rw [Fintype.card_piFinset]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [Nat.cast_pow, ← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hIcc 2
        have hTinyP_meas : MeasurableSet TinyP :=
          hE₀_meas.inter (measurableSet_lt (measurable_massP fam.σ n) measurable_const)
        rw [jointLaw, Measure.compProd_apply hTinyP_meas]
        have hpw_A : ∀ A : Mat k 2,
            fam.σ A (Prod.mk A ⁻¹' TinyP) ≤
              (box k 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 4)) A := by
          intro A
          by_cases hA : A ∈ box k 2 fam.b
          · rw [indicator_of_mem hA]
            let smallOut := ocubes.filter fun r_out ↦ (outputPush fam.σ A (outputCube n r_out)).toReal < thresh
            have hsub_A : Prod.mk A ⁻¹' TinyP ⊆ PA A ⁻¹' ⋃ r_out ∈ smallOut, outputCube n r_out := by
              intro x ⟨⟨_, hxK, _, _⟩, hlt⟩
              refine mem_biUnion (x := outputCell n (PA A x)) ?_ (show PA A x ∈ outputCube n (outputCell n (PA A x)) from rfl)
              rw [Finset.mem_coe, Finset.mem_filter]
              refine ⟨?_, hlt⟩
              rw [Fintype.mem_piFinset]; intro b; rw [Finset.mem_Icc]
              have hxR := hRK hxK
              rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hxR
              have hPA_coord : |PA A x b| ≤ R_out := by
                have hPA_eq : PA A x b = x.2 b - ∑ l : Fin k, A b l * x.1 l := rfl
                rw [hPA_eq]
                have hx2 : |x.2 b| ≤ R_src := ((PiLp.norm_apply_le x.2 b).trans hxR.2).trans (le_max_left RK 1)
                have hsum : |∑ l : Fin k, A b l * x.1 l| ≤ (k : ℝ) * fam.b * R_src := by
                  calc |∑ l : Fin k, A b l * x.1 l|
                      ≤ ∑ l : Fin k, |A b l * x.1 l| := Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _l : Fin k, fam.b * R_src := by
                        refine Finset.sum_le_sum fun l _ ↦ ?_
                        rw [abs_mul]
                        exact mul_le_mul (hA b l) (((PiLp.norm_apply_le x.1 l).trans hxR.1).trans (le_max_left RK 1))
                          (abs_nonneg _) fam.hb.le
                    _ = (k : ℝ) * fam.b * R_src := by simp; ring
                have htri := abs_sub (x.2 b) (∑ l : Fin k, A b l * x.1 l)
                dsimp [R_out]; linarith
              have hsc : |(2 : ℝ) ^ n * PA A x b| ≤ (2 : ℝ) ^ n * R_out := by
                rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left hPA_coord (by positivity)
              rw [abs_le] at hsc
              have hf1 := Int.floor_le ((2 : ℝ) ^ n * PA A x b)
              have hf2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * PA A x b)
              have hceil := Int.le_ceil ((2 : ℝ) ^ n * R_out)
              have hMp : (Mp : ℝ) = (⌈(2 : ℝ) ^ n * R_out⌉ : ℝ) + 1 := by dsimp [Mp]; push_cast; rfl
              constructor
              · have h1 : ((-Mp - 1 : ℤ) : ℝ) < (⌊(2 : ℝ) ^ n * PA A x b⌋ : ℝ) := by push_cast; linarith
                have : -Mp - 1 < ⌊(2 : ℝ) ^ n * PA A x b⌋ := by exact_mod_cast h1
                change -Mp ≤ ⌊(2 : ℝ) ^ n * PA A x b⌋; omega
              · have h1 : (⌊(2 : ℝ) ^ n * PA A x b⌋ : ℝ) < ((Mp + 1 : ℤ) : ℝ) := by push_cast; linarith
                have : ⌊(2 : ℝ) ^ n * PA A x b⌋ < Mp + 1 := by exact_mod_cast h1
                change ⌊(2 : ℝ) ^ n * PA A x b⌋ ≤ Mp; omega
            have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
            have hU_m : MeasurableSet (⋃ r_out ∈ smallOut, outputCube n r_out) :=
              Finset.measurableSet_biUnion _ fun r_out _ ↦ measurableSet_outputCube_match n r_out
            have hfin_out : ∀ r_out, outputPush fam.σ A (outputCube n r_out) ≠ ⊤ := fun r_out ↦ by
              unfold outputPush; rw [Measure.map_apply hPA_m (measurableSet_outputCube_match n r_out)]
              exact ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top |>.ne
            calc fam.σ A (Prod.mk A ⁻¹' TinyP)
                ≤ fam.σ A (PA A ⁻¹' ⋃ r_out ∈ smallOut, outputCube n r_out) := measure_mono hsub_A
              _ = outputPush fam.σ A (⋃ r_out ∈ smallOut, outputCube n r_out) :=
                  (Measure.map_apply hPA_m hU_m).symm
              _ ≤ ∑ r_out ∈ smallOut, outputPush fam.σ A (outputCube n r_out) := measure_biUnion_finset_le _ _
              _ ≤ ∑ _r_out ∈ smallOut, ENNReal.ofReal thresh := by
                  refine Finset.sum_le_sum fun r_out hr_out ↦ ?_
                  rw [← ENNReal.ofReal_toReal (hfin_out r_out)]
                  exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hr_out).2.le
              _ = ENNReal.ofReal ((smallOut.card : ℝ) * thresh) := by
                  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              _ ≤ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 4) := by
                  apply ENNReal.ofReal_le_ofReal
                  have hsc : (smallOut.card : ℝ) ≤ (ocubes.card : ℝ) := by
                    exact_mod_cast Finset.card_filter_le _ _
                  have hprod : ((2 : ℝ) ^ n) ^ 2 * thresh ≤ r ^ 4 := by
                    dsimp [thresh, r]
                    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
                    have hpow : (k + 6 : ℕ) = 2 + (k + 4) := by omega
                    rw [hpow, pow_add, inv_pow, inv_pow, inv_pow, ← mul_assoc,
                      mul_inv_cancel₀ (pow_ne_zero 2 h2n), one_mul]
                    rw [← inv_pow]
                    exact pow_le_pow_of_le_one (a := ((2 : ℝ) ^ n)⁻¹) (by positivity)
                      (by rw [← inv_pow]; exact pow_le_one₀ (by norm_num) (by norm_num))
                      (show 4 ≤ k + 4 by omega)
                  calc (smallOut.card : ℝ) * thresh
                      ≤ ((2 * R_out + 5) ^ 2 * ((2 : ℝ) ^ n) ^ 2) * thresh :=
                        mul_le_mul_of_nonneg_right (hsc.trans hcard_le) (by positivity)
                    _ = (2 * R_out + 5) ^ 2 * (((2 : ℝ) ^ n) ^ 2 * thresh) := by ring
                    _ ≤ (2 * R_out + 5) ^ 2 * r ^ 4 := mul_le_mul_of_nonneg_left hprod (by positivity)
          · rw [indicator_of_notMem hA, fam.hzero A hA]; simp
        calc ∫⁻ A, fam.σ A (Prod.mk A ⁻¹' TinyP) ∂volume
            ≤ ∫⁻ A, (box k 2 fam.b).indicator (fun _ ↦ ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 4)) A ∂volume :=
              lintegral_mono hpw_A
          _ = ENNReal.ofReal ((2 * R_out + 5) ^ 2 * r ^ 4) * (volume : Measure (Mat k 2)) (box k 2 fam.b) := by
              rw [lintegral_indicator hbox_meas, setLIntegral_const]
          _ = ENNReal.ofReal (C_tiny_P * r ^ 4) := by
              rw [volume_box_match k 2 fam.hb.le, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp [C_tiny_P, Vbox]; ring
      -- (c) Partition `GoodN` into monotone rounded records `(recQ, recP)` of ratio `r^ε`!
      set ρ : ℝ := r ^ ε
      have hρ_pos : 0 < ρ := by positivity
      have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hr_pos.le (by linarith) hε_pos
      -- Verify `M₀ * ρ^B < thresh`!
      have hbin_cover : M₀ * ρ ^ B < thresh := by
        have hB_ge : ((k : ℝ) + 7 + (M_int : ℝ)) / ε ≤ (B : ℝ) := by
          dsimp [B]; push_cast; linarith [Nat.le_ceil (((k : ℝ) + 7 + (M_int : ℝ)) / ε)]
        have hεB : (k : ℝ) + 7 + (M_int : ℝ) ≤ ε * (B : ℝ) := by
          linarith [(div_le_iff₀ hε_pos).mp hB_ge]
        have hρB : ρ ^ B = r ^ (ε * (B : ℝ)) := by
          dsimp [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
        have h1 : r ^ (ε * (B : ℝ)) ≤ r ^ ((k : ℝ) + 7 + (M_int : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hr_pos (by linarith) hεB
        have hM_le : M₀ * r ^ (M_int : ℝ) ≤ 1 := by
          dsimp [M₀, r]
          rw [Real.rpow_natCast, ← mul_pow, inv_pow]
          have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn1
          have hmul : 2 * ((2 : ℝ) ^ n)⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact h2n
          exact pow_le_one₀ (by positivity) hmul
        have hsplit : r ^ ((k : ℝ) + 7 + (M_int : ℝ)) = r ^ (M_int : ℝ) * (r * thresh) := by
          dsimp [thresh]
          rw [← Real.rpow_natCast r (k + 6), ← Real.rpow_one_add' hr_pos.le (by positivity),
            ← Real.rpow_add hr_pos]
          congr 1; push_cast; ring
        have hr_lt1 : r < 1 := by linarith
        calc M₀ * ρ ^ B = M₀ * r ^ (ε * (B : ℝ)) := by rw [hρB]
          _ ≤ M₀ * r ^ ((k : ℝ) + 7 + (M_int : ℝ)) := mul_le_mul_of_nonneg_left h1 hM₀_pos.le
          _ = (M₀ * r ^ (M_int : ℝ)) * (r * thresh) := by rw [hsplit]; ring
          _ ≤ 1 * (r * thresh) := mul_le_mul_of_nonneg_right hM_le (by positivity)
          _ = r * thresh := one_mul _
          _ < 1 * thresh := mul_lt_mul_of_pos_right hr_lt1 (by positivity)
          _ = thresh := one_mul _
      -- Bin index function `binIdx v : Fin (B + 1)` = number of `b : Fin B` with `v ≤ M₀ * ρ^(b + 1)`!
      let binIdx : ℝ → Fin (B + 1) := fun v ↦
        ⟨(Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card,
         Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)))⟩
      have hbin_anti : ∀ u v : ℝ, u ≤ v → binIdx v ≤ binIdx u := by
        intro u v huv
        change (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card ≤
          (Finset.univ.filter fun b : Fin B ↦ u ≤ M₀ * ρ ^ (b.1 + 1)).card
        exact Finset.card_le_card fun b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; linarith
      have hbin_bounds : ∀ v : ℝ, thresh ≤ v → v ≤ M₀ →
          ρ * (M₀ * ρ ^ (binIdx v).1) < v ∧ v ≤ M₀ * ρ ^ (binIdx v).1 := by
        intro v hv_lo hv_hi
        set c := (binIdx v).1
        -- Because `b ↦ M₀ * ρ^(b+1)` is strictly decreasing, the filter is `{b | b.1 < c}`!
        have hlt_B : c < B := by
          by_contra hge
          have hEqB : (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card = B :=
            le_antisymm (by simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1))) (not_lt.mp hge)
          have hB_pos : 0 < B := Nat.succ_pos _
          have hall : Finset.univ.filter (fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using hEqB)
          have hmem : (⟨B - 1, Nat.sub_lt hB_pos zero_lt_one⟩ : Fin B) ∈
              Finset.univ.filter (fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)) := by rw [hall]; exact Finset.mem_univ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hB1 : B - 1 + 1 = B := by omega
          rw [hB1] at hmem
          linarith [hbin_cover]
        -- Since `v > M₀ * ρ^(c+1)` (else `c + 1` elements would be in the filter) and `v ≤ M₀ * ρ^c`:
        have hhi : v ≤ M₀ * ρ ^ c := by
          rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
          · rw [hc0, pow_zero, mul_one]; exact hv_hi
          · by_contra hgt; push Not at hgt
            have hsub : Finset.univ.filter (fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)) ⊆
                Finset.univ.filter (fun b : Fin B ↦ b.1 < c - 1) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              by_contra hge
              have hge' : c ≤ b.1 + 1 := by omega
              have hpow : ρ ^ (b.1 + 1) ≤ ρ ^ c := pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hge'
              linarith [mul_le_mul_of_nonneg_left hpow hM₀_pos.le]
            have hcard_lt : (Finset.univ.filter (fun b : Fin B ↦ b.1 < c - 1)).card ≤ c - 1 := by
              have hbij : (Finset.univ.filter (fun b : Fin B ↦ b.1 < c - 1)).card = (Finset.range (c - 1)).card := by
                refine Finset.card_bij (fun b _ ↦ b.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
                · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; simp [hb]
                · intro m hm; simp only [Finset.mem_range] at hm
                  exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
              rw [hbij, Finset.card_range]
            have := (Finset.card_le_card hsub).trans hcard_lt
            change c ≤ c - 1 at this
            omega
        have hlo : M₀ * ρ ^ (c + 1) < v := by
          by_contra hle; push Not at hle
          have hsub : Finset.univ.filter (fun b : Fin B ↦ b.1 ≤ c) ⊆
              Finset.univ.filter (fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)) := by
            intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            have hpow : ρ ^ (c + 1) ≤ ρ ^ (b.1 + 1) := pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)
            linarith [mul_le_mul_of_nonneg_left hpow hM₀_pos.le]
          have hcard_ge : c + 1 ≤ (Finset.univ.filter (fun b : Fin B ↦ b.1 ≤ c)).card := by
            have hbij : (Finset.univ.filter (fun b : Fin B ↦ b.1 ≤ c)).card = (Finset.range (c + 1)).card := by
              refine Finset.card_bij (fun b _ ↦ b.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
              · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; simp; omega
              · intro m hm; simp only [Finset.mem_range] at hm
                exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
            rw [hbij, Finset.card_range]
          have := hcard_ge.trans (Finset.card_le_card hsub)
          change c + 1 ≤ c at this
          omega
        exact ⟨by rw [pow_succ'] at hlo; linarith, hhi⟩
      -- Record type `Rec := {f : Fin (n + 1) → Fin (B + 1) // Monotone f} × {f : Fin (n + 1) → Fin (B + 1) // Monotone f}`!
      let Rec := {f : Fin (n + 1) → Fin (B + 1) // Monotone f} × {f : Fin (n + 1) → Fin (B + 1) // Monotone f}
      let Erec : Rec → Set (Mat k 2 × Z k 2) := fun rec ↦
        {p ∈ GoodN | (∀ i : Fin (n + 1), binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i) ∧
          (∀ i : Fin (n + 1), binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i)}
      have hErec_meas : ∀ rec : Rec, MeasurableSet (Erec rec) := by
        intro rec
        have hGoodN_meas : MeasurableSet GoodN :=
          hE₀_meas.inter ((measurableSet_le measurable_const ((measurable_massQ fam.σ n).comp measurable_snd)).inter
            (measurableSet_le measurable_const (measurable_massP fam.σ n)))
        have hbin_m : Measurable binIdx := by
          refine Measurable.of_discrete (f := id) |>.comp ?_
          -- `binIdx` is a monotone step function of `ℝ` into `Fin (B + 1)`!
          have hpre : ∀ c : Fin (B + 1), MeasurableSet (binIdx ⁻¹' {c}) := by
            intro c
            have hEq : binIdx ⁻¹' {c} = {v : ℝ | (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card = c.1} := by
              ext v; simp [binIdx, Fin.ext_iff]
            rw [hEq]
            have hfin_m : Measurable fun v : ℝ ↦
                ∑ b : Fin B, if v ≤ M₀ * ρ ^ (b.1 + 1) then (1 : ℕ) else 0 := by
              refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
              exact measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const
            have hcard_eq : (fun v : ℝ ↦ (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card) =
                fun v ↦ ∑ b : Fin B, if v ≤ M₀ * ρ ^ (b.1 + 1) then (1 : ℕ) else 0 := by
              ext v; simp [Finset.sum_boole]
            change MeasurableSet ((fun v : ℝ ↦ (Finset.univ.filter fun b : Fin B ↦ v ≤ M₀ * ρ ^ (b.1 + 1)).card) ⁻¹' {c.1})
            rw [hcard_eq]
            exact hfin_m (measurableSet_singleton c.1)
          exact measurable_to_countable' hpre
        have hQ_m : MeasurableSet {p : Mat k 2 × Z k 2 | ∀ i : Fin (n + 1), binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i} := by
          have hEq : {p : Mat k 2 × Z k 2 | ∀ i : Fin (n + 1), binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i} =
              ⋂ i : Fin (n + 1), {p | binIdx (massQ fam.σ i.1 p.2) = rec.1.1 i} := by ext p; simp
          rw [hEq]
          exact MeasurableSet.iInter fun i ↦
            (hbin_m.comp ((measurable_massQ fam.σ i.1).comp measurable_snd)) (measurableSet_singleton _)
        have hP_m : MeasurableSet {p : Mat k 2 × Z k 2 | ∀ i : Fin (n + 1), binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i} := by
          have hEq : {p : Mat k 2 × Z k 2 | ∀ i : Fin (n + 1), binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i} =
              ⋂ i : Fin (n + 1), {p | binIdx (massP fam.σ i.1 p.1 p.2) = rec.2.1 i} := by ext p; simp
          rw [hEq]
          exact MeasurableSet.iInter fun i ↦
            (hbin_m.comp (measurable_massP fam.σ i.1)) (measurableSet_singleton _)
        exact hGoodN_meas.inter (hQ_m.inter hP_m)
      have hGoodN_cov : GoodN ⊆ ⋃ rec : Rec, Erec rec := by
        intro p hp
        let recQ : {f : Fin (n + 1) → Fin (B + 1) // Monotone f} :=
          ⟨fun i ↦ binIdx (massQ fam.σ i.1 p.2), fun i j hij ↦ hbin_anti _ _ (massQ_anti fam hij p.2)⟩
        let recP : {f : Fin (n + 1) → Fin (B + 1) // Monotone f} :=
          ⟨fun i ↦ binIdx (massP fam.σ i.1 p.1 p.2), fun i j hij ↦ hbin_anti _ _ (massP_anti fam hij p.1 p.2)⟩
        exact mem_iUnion.mpr ⟨(recQ, recP), ⟨hp, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
      have hRec_disj : Pairwise (Function.onFun Disjoint Erec) := by
        intro r1 r2 hne
        rw [Function.onFun, Set.disjoint_left]
        intro p hp1 hp2
        apply hne
        ext i
        · exact congrArg Fin.val ((hp1.2.1 i).symm.trans (hp2.2.1 i))
        · exact congrArg Fin.val ((hp1.2.2 i).symm.trans (hp2.2.2 i))
      -- Bound `jointLaw (Bad n ∩ Erec rec)` on EACH record `rec` using restoration + `hpair` + Markov!
      have hrec_bound : ∀ rec : Rec,
          (@jointLaw k 2 fam.σ fam.hSFin) (Bad n ∩ Erec rec) ≤
            ENNReal.ofReal (2 * r ^ ε * μ_tot) +
            ENNReal.ofReal (C_pair * Real.sqrt C_rec * ((n : ℝ) + 1) * r ^ (2 * ε)) *
              (@jointLaw k 2 fam.σ fam.hSFin) (Erec rec) := by
        intro rec
        by_cases hemp : (Erec rec).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hemp
          let μ' : Measure (Z k 2) := ((@jointLaw k 2 fam.σ fam.hSFin).restrict (Erec rec)).map Prod.snd
          have hμ'_univ : μ' univ = (@jointLaw k 2 fam.σ fam.hSFin) (Erec rec) := by
            dsimp [μ']; rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
              Measure.restrict_apply MeasurableSet.univ, univ_inter]
          -- Bin tops `Q_top, P_top`:
          let Q_top : ℕ → ℝ := fun i ↦ if h : i ≤ n then M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le h⟩).1 else M₀
          let P_top : ℕ → ℝ := fun i ↦ if h : i ≤ n then M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le h⟩).1 else M₀
          have hQP_nn : ∀ i ≤ n, 0 ≤ Q_top i ∧ 0 ≤ P_top i := fun i hi ↦ by
            dsimp [Q_top, P_top]; rw [dif_pos hi, dif_pos hi]; constructor <;> positivity
          have hQ_bd : ∀ i ≤ n, ∀ q, μ' (cube i q) ≤ ENNReal.ofReal (Q_top i) := by
            intro i hi q
            by_cases hhit : ∃ p ∈ Erec rec, p.2 ∈ cube i q
            · obtain ⟨p, hp, hpx⟩ := hhit
              have hle_avg : μ' (cube i q) ≤ spatialAvg fam.σ (cube i q) := by
                dsimp [μ']
                rw [Measure.map_apply measurable_snd (measurableSet_cube_match i q),
                  Measure.restrict_apply ((measurableSet_cube_match i q).preimage measurable_snd)]
                have hsub : Prod.snd ⁻¹' cube i q ∩ Erec rec ⊆ univ ×ˢ cube i q := fun w hw ↦ ⟨mem_univ _, hw.1⟩
                calc (@jointLaw k 2 fam.σ fam.hSFin) (Prod.snd ⁻¹' cube i q ∩ Erec rec)
                    ≤ (@jointLaw k 2 fam.σ fam.hSFin) (univ ×ˢ cube i q) := measure_mono hsub
                  _ = spatialAvg fam.σ (cube i q) := by
                      unfold jointLaw spatialAvg
                      rw [Measure.compProd_apply (MeasurableSet.univ.prod (measurableSet_cube_match i q)),
                        Measure.bind_apply (measurableSet_cube_match i q) fam.σ.measurable.aemeasurable]
                      refine lintegral_congr fun A ↦ by congr 1; ext x; simp
              have hq_eq : q = cell i p.2 := hpx.symm
              rw [hq_eq] at hle_avg ⊢
              have hv_lo : thresh ≤ massQ fam.σ i p.2 := hp.1.2.1.trans (massQ_anti fam hi p.2)
              have hv_hi : massQ fam.σ i p.2 ≤ M₀ := hQ_le_M0 i p.2
              have hbd := (hbin_bounds _ hv_lo hv_hi).2
              rw [hp.2.1 ⟨i, Nat.lt_succ_of_le hi⟩] at hbd
              refine hle_avg.trans ?_
              rw [← ENNReal.ofReal_toReal (measure_ne_top (spatialAvg fam.σ) _)]
              apply ENNReal.ofReal_le_ofReal
              dsimp [Q_top]; rw [dif_pos hi]; exact hbd
            · have hzero : μ' (cube i q) = 0 := by
                dsimp [μ']
                rw [Measure.map_apply measurable_snd (measurableSet_cube_match i q),
                  Measure.restrict_apply ((measurableSet_cube_match i q).preimage measurable_snd)]
                have he : Prod.snd ⁻¹' cube i q ∩ Erec rec = ∅ := by
                  ext p; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
                  rintro ⟨h1, h2⟩; exact hhit ⟨p, h2, h1⟩
                rw [he, measure_empty]
              rw [hzero]; exact zero_le
          have hP_bd : ∀ A ∈ box k 2 fam.b, ∀ i ≤ n, ∀ r_out,
              ((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A) (outputCube i r_out) ≤
                ENNReal.ofReal (P_top i) := by
            intro A _ i hi r_out
            have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
            rw [Measure.map_apply hPA_m (measurableSet_outputCube_match i r_out),
              Measure.restrict_apply ((measurableSet_outputCube_match i r_out).preimage hPA_m)]
            by_cases hhit : ∃ x : Z k 2, (A, x) ∈ Erec rec ∧ PA A x ∈ outputCube i r_out
            · obtain ⟨x, hx, hxr⟩ := hhit
              have hr_eq : r_out = outputCell i (PA A x) := hxr.symm
              rw [hr_eq]
              have hle_out : fam.σ A (PA A ⁻¹' outputCube i (outputCell i (PA A x)) ∩ Prod.mk A ⁻¹' Erec rec) ≤
                  outputPush fam.σ A (outputCube i (outputCell i (PA A x))) := by
                unfold outputPush
                rw [Measure.map_apply hPA_m (measurableSet_outputCube_match i _)]
                exact measure_mono Set.inter_subset_left
              have hv_lo : thresh ≤ massP fam.σ i A x := hx.1.2.2.trans (massP_anti fam hi A x)
              have hv_hi : massP fam.σ i A x ≤ M₀ := hP_le_M0 i A x
              have hbd := (hbin_bounds _ hv_lo hv_hi).2
              rw [hx.2.2 ⟨i, Nat.lt_succ_of_le hi⟩] at hbd
              have hfin : outputPush fam.σ A (outputCube i (outputCell i (PA A x))) ≠ ⊤ := by
                unfold outputPush; rw [Measure.map_apply hPA_m (measurableSet_outputCube_match i _)]
                exact ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top |>.ne
              refine hle_out.trans ?_
              rw [← ENNReal.ofReal_toReal hfin]
              apply ENNReal.ofReal_le_ofReal
              dsimp [P_top]; rw [dif_pos hi]; exact hbd
            · have he : PA A ⁻¹' outputCube i r_out ∩ Prod.mk A ⁻¹' Erec rec = ∅ := by
                ext x; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
                rintro ⟨h1, h2⟩; exact hhit ⟨x, h2, h1⟩
              rw [he, measure_empty]; exact zero_le
          have hQP_prod : ∀ i ≤ n, Q_top i * P_top i ≤ C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp := by
            intro i hi
            dsimp [Q_top, P_top]; rw [dif_pos hi, dif_pos hi]
            by_cases hiJ : J_start ≤ i
            · have hq_lo := (hbin_bounds _ (hp₀.1.2.1.trans (massQ_anti fam hi p₀.2)) (hQ_le_M0 i p₀.2)).1
              have hp_lo := (hbin_bounds _ (hp₀.1.2.2.trans (massP_anti fam hi p₀.1 p₀.2)) (hP_le_M0 i p₀.1 p₀.2)).1
              rw [hp₀.2.1 ⟨i, Nat.lt_succ_of_le hi⟩] at hq_lo
              rw [hp₀.2.2 ⟨i, Nat.lt_succ_of_le hi⟩] at hp_lo
              have hprod_p₀ := hp₀.1.1.2.2.1 i hiJ
              have hmul_lo : (ρ * (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) *
                  (ρ * (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp :=
                (mul_le_mul hq_lo.le hp_lo.le (by positivity) ENNReal.toReal_nonneg).trans hprod_p₀
              have hρ2 : ρ * ρ * r ^ (-2 * ε) = 1 := by
                dsimp [ρ]; rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
                have : ε + ε + -2 * ε = 0 := by ring
                rw [this, Real.rpow_zero]
              have h1 : (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) *
                  (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) ≤
                  r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp := by
                have h := mul_le_mul_of_nonneg_left hmul_lo (by positivity : 0 ≤ r ^ (-2 * ε))
                calc (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) *
                      (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)
                    = (ρ * ρ * r ^ (-2 * ε)) * ((M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) *
                        (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) := by rw [hρ2, one_mul]
                  _ = r ^ (-2 * ε) * ((ρ * (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)) *
                        (ρ * (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1))) := by ring
                  _ ≤ _ := h
              calc (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) *
                    (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)
                  ≤ 1 * (r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) := by linarith
                _ ≤ C_rec * (r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
                _ = _ := by ring
            · push Not at hiJ
              have hle1 : ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1 ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
              have hle2 : ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1 ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
              have hr_ge1 : 1 ≤ r ^ (-2 * ε) :=
                Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos (by linarith) (by linarith)
              have hi_ge : ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp := by
                apply Real.rpow_le_rpow (by positivity) _ hj_pos.le
                rw [inv_pow, inv_pow]
                exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hiJ.le)
              have hcancel : ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp = 1 := by
                rw [← Real.mul_rpow (by positivity) (by positivity), inv_pow,
                  mul_inv_cancel₀ (by positivity), Real.one_rpow]
              calc (M₀ * ρ ^ (rec.1.1 ⟨i, Nat.lt_succ_of_le hi⟩).1) *
                    (M₀ * ρ ^ (rec.2.1 ⟨i, Nat.lt_succ_of_le hi⟩).1)
                  ≤ (M₀ * 1) * (M₀ * 1) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hle1 hM₀_pos.le)
                      (mul_le_mul_of_nonneg_left hle2 hM₀_pos.le) (by positivity) (by positivity)
                _ = M₀ ^ 2 * 1 * 1 := by ring
                _ = M₀ ^ 2 * 1 * (((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp) := by rw [hcancel]
                _ ≤ (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp) * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp := by
                    have h1 : M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ J_start) ^ j_exp ≤
                        M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ i) ^ j_exp :=
                      mul_le_mul_of_nonneg_left hi_ge (by positivity)
                    have h2 : M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp * ((2 : ℝ)⁻¹ ^ i) ^ j_exp ≤
                        (M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp) * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp := by
                      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_ge1
                        (show 0 ≤ M₀ ^ 2 * ((2 : ℝ) ^ J_start) ^ j_exp by positivity)) (by positivity : 0 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp)
                      linarith
                    linarith
                _ ≤ C_rec * r ^ (-2 * ε) * ((2 : ℝ)⁻¹ ^ i) ^ j_exp := by
                    gcongr; exact le_max_right _ _
          -- Apply `hpair` on `Erec rec`!
          have hpair_rec := hpair (Erec rec) (hErec_meas rec) n hj_pos hε_pos hC_rec Q_top P_top hQP_nn
            ⟨hQ_bd, hP_bd, hQP_prod⟩
          -- Define the two dropped-cell sets (spatial & output) with `θ = ENNReal.ofReal (r^ε)`:
          let DropQ : Set (Mat k 2 × Z k 2) :=
            {p ∈ Erec rec | μ' (cube n (cell n p.2)) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n p.2))}
          let DropP : Set (Mat k 2 × Z k 2) :=
            {p ∈ Erec rec | ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1)
                (outputCube n (outputCell n (PA p.1 p.2))) <
              ENNReal.ofReal (r ^ ε) * outputPush fam.σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))}
          let KeptBad : Set (Mat k 2 × Z k 2) := (Bad n ∩ Erec rec) \ (DropQ ∪ DropP)
          have hDropQ_le : (@jointLaw k 2 fam.σ fam.hSFin) DropQ ≤ ENNReal.ofReal (r ^ ε * μ_tot) := by
            let Bq : Set (Z k 2) := {x | μ' (cube n (cell n x)) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n x))}
            have hsub : DropQ ⊆ Prod.snd ⁻¹' Bq ∩ Erec rec := fun p hp ↦ ⟨hp.2, hp.1⟩
            have hBq_m : MeasurableSet Bq := by
              have hEq : Bq = ⋃ q : {q | μ' (cube n q) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n q)}, cube n q.1 := by
                ext x; simp [Bq, cube]
              rw [hEq]; exact MeasurableSet.iUnion fun q ↦ measurableSet_cube_match n q.1
            have hrest := cell_restoration_general μ' (spatialAvg fam.σ) (cell n) (measurableSet_cube_match n)
              (ENNReal.ofReal (r ^ ε))
            calc (@jointLaw k 2 fam.σ fam.hSFin) DropQ
                ≤ (@jointLaw k 2 fam.σ fam.hSFin) (Prod.snd ⁻¹' Bq ∩ Erec rec) := measure_mono hsub
              _ = μ' Bq := by
                  dsimp [μ']; rw [Measure.map_apply measurable_snd hBq_m,
                    Measure.restrict_apply (hBq_m.preimage measurable_snd)]
              _ ≤ ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ univ := hrest
              _ = ENNReal.ofReal (r ^ ε * μ_tot) := by
                  rw [← ENNReal.ofReal_toReal (measure_ne_top (spatialAvg fam.σ) univ),
                    ← ENNReal.ofReal_mul (by positivity)]
          have hDropP_meas : MeasurableSet DropP := by
            have h1 : Measurable fun p : Mat k 2 × Z k 2 ↦
                ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1)
                  (outputCube n (outputCell n (PA p.1 p.2))) := by
              have hEq : (fun p : Mat k 2 × Z k 2 ↦
                  ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1)
                    (outputCube n (outputCell n (PA p.1 p.2)))) =
                  fun p ↦ ∑' r_out : Fin 2 → ℤ,
                    (outputCube n r_out).indicator
                      (fun _ ↦ ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1) (outputCube n r_out))
                      (PA p.1 p.2) := by
                ext ⟨A, x⟩; rw [tsum_eq_single (outputCell n (PA A x))]
                · rw [indicator_of_mem (show PA A x ∈ outputCube n (outputCell n (PA A x)) from rfl)]
                · intro r_out hr_out; rw [indicator_of_notMem (show PA A x ∉ outputCube n r_out from fun h ↦ hr_out h.symm)]
              rw [hEq]
              refine Measurable.tsum fun r_out ↦ ?_
              have hmA : Measurable fun A : Mat k 2 ↦
                  ((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A) (outputCube n r_out) := by
                have hpre : MeasurableSet {q : Mat k 2 × Z k 2 | PA q.1 q.2 ∈ outputCube n r_out ∧ q ∈ Erec rec} :=
                  ((measurableSet_outputCube_match n r_out).preimage measurable_PA_joint).inter (hErec_meas rec)
                have hEqA : (fun A : Mat k 2 ↦
                    ((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A) (outputCube n r_out)) =
                    fun A ↦ fam.σ A (Prod.mk A ⁻¹' {q : Mat k 2 × Z k 2 | PA q.1 q.2 ∈ outputCube n r_out ∧ q ∈ Erec rec}) := by
                  ext A
                  have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
                  rw [Measure.map_apply hPA_m (measurableSet_outputCube_match n r_out),
                    Measure.restrict_apply ((measurableSet_outputCube_match n r_out).preimage hPA_m)]
                  rfl
                rw [hEqA]; exact Kernel.measurable_kernel_prodMk_left hpre
              have hEqI : (fun p : Mat k 2 × Z k 2 ↦
                  (outputCube n r_out).indicator
                    (fun _ ↦ ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1) (outputCube n r_out))
                    (PA p.1 p.2)) =
                  {p : Mat k 2 × Z k 2 | PA p.1 p.2 ∈ outputCube n r_out}.indicator
                    (fun p ↦ ((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' Erec rec)).map (PA p.1) (outputCube n r_out)) := by
                ext p; by_cases h : PA p.1 p.2 ∈ outputCube n r_out <;> simp [h]
              rw [hEqI]
              exact (hmA.comp measurable_fst).indicator ((measurableSet_outputCube_match n r_out).preimage measurable_PA_joint)
            have h2 : Measurable fun p : Mat k 2 × Z k 2 ↦
                outputPush fam.σ p.1 (outputCube n (outputCell n (PA p.1 p.2))) := by
              have hEq : (fun p : Mat k 2 × Z k 2 ↦
                  outputPush fam.σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))) =
                  fun p ↦ ∑' r_out : Fin 2 → ℤ,
                    (outputCube n r_out).indicator
                      (fun _ ↦ outputPush fam.σ p.1 (outputCube n r_out)) (PA p.1 p.2) := by
                ext ⟨A, x⟩; rw [tsum_eq_single (outputCell n (PA A x))]
                · rw [indicator_of_mem (show PA A x ∈ outputCube n (outputCell n (PA A x)) from rfl)]
                · intro r_out hr_out; rw [indicator_of_notMem (show PA A x ∉ outputCube n r_out from fun h ↦ hr_out h.symm)]
              rw [hEq]
              refine Measurable.tsum fun r_out ↦ ?_
              have hmA : Measurable fun A : Mat k 2 ↦ outputPush fam.σ A (outputCube n r_out) := by
                have hpre : MeasurableSet {q : Mat k 2 × Z k 2 | PA q.1 q.2 ∈ outputCube n r_out} :=
                  (measurableSet_outputCube_match n r_out).preimage measurable_PA_joint
                have hEqA : (fun A : Mat k 2 ↦ outputPush fam.σ A (outputCube n r_out)) =
                    fun A ↦ fam.σ A (Prod.mk A ⁻¹' {q : Mat k 2 × Z k 2 | PA q.1 q.2 ∈ outputCube n r_out}) := by
                  ext A
                  have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
                  unfold outputPush; rw [Measure.map_apply hPA_m (measurableSet_outputCube_match n r_out)]; rfl
                rw [hEqA]; exact Kernel.measurable_kernel_prodMk_left hpre
              have hEqI : (fun p : Mat k 2 × Z k 2 ↦
                  (outputCube n r_out).indicator
                    (fun _ ↦ outputPush fam.σ p.1 (outputCube n r_out)) (PA p.1 p.2)) =
                  {p : Mat k 2 × Z k 2 | PA p.1 p.2 ∈ outputCube n r_out}.indicator
                    (fun p ↦ outputPush fam.σ p.1 (outputCube n r_out)) := by
                ext p; by_cases h : PA p.1 p.2 ∈ outputCube n r_out <;> simp [h]
              rw [hEqI]
              exact (hmA.comp measurable_fst).indicator ((measurableSet_outputCube_match n r_out).preimage measurable_PA_joint)
            exact (hErec_meas rec).inter (measurableSet_lt h1 (measurable_const.mul h2))
          have hDropP_le : (@jointLaw k 2 fam.σ fam.hSFin) DropP ≤ ENNReal.ofReal (r ^ ε * μ_tot) := by
            rw [jointLaw, Measure.compProd_apply hDropP_meas]
            have hslice_A : ∀ A : Mat k 2,
                fam.σ A (Prod.mk A ⁻¹' DropP) ≤ ENNReal.ofReal (r ^ ε) * fam.σ A univ := by
              intro A
              set σ'_A := (fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)
              set ν'_A := σ'_A.map (PA A)
              have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
              let Bp : Set (E 2) := {y | ν'_A (outputCube n (outputCell n y)) <
                ENNReal.ofReal (r ^ ε) * outputPush fam.σ A (outputCube n (outputCell n y))}
              have hBp_m : MeasurableSet Bp := by
                have hEq : Bp = ⋃ r_out : {r_out | ν'_A (outputCube n r_out) <
                    ENNReal.ofReal (r ^ ε) * outputPush fam.σ A (outputCube n r_out)}, outputCube n r_out.1 := by
                  ext y; simp [Bp, outputCube]
                rw [hEq]; exact MeasurableSet.iUnion fun r_out ↦ measurableSet_outputCube_match n r_out.1
              have hsub : Prod.mk A ⁻¹' DropP ⊆ PA A ⁻¹' Bp ∩ Prod.mk A ⁻¹' Erec rec := fun x hx ↦ ⟨hx.2, hx.1⟩
              have hrest := cell_restoration_general ν'_A (outputPush fam.σ A) (outputCell n)
                (measurableSet_outputCube_match n) (ENNReal.ofReal (r ^ ε))
              calc fam.σ A (Prod.mk A ⁻¹' DropP)
                  ≤ fam.σ A (PA A ⁻¹' Bp ∩ Prod.mk A ⁻¹' Erec rec) := measure_mono hsub
                _ = ν'_A Bp := by
                    dsimp [ν'_A, σ'_A]; rw [Measure.map_apply hPA_m hBp_m, Measure.restrict_apply (hBp_m.preimage hPA_m)]
                _ ≤ ENNReal.ofReal (r ^ ε) * outputPush fam.σ A univ := hrest
                _ = ENNReal.ofReal (r ^ ε) * fam.σ A univ := by
                    unfold outputPush; rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ]
            calc ∫⁻ A, fam.σ A (Prod.mk A ⁻¹' DropP) ∂volume
                ≤ ∫⁻ A, ENNReal.ofReal (r ^ ε) * fam.σ A univ ∂volume := lintegral_mono hslice_A
              _ = ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ univ := by
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  unfold spatialAvg; rw [Measure.bind_apply MeasurableSet.univ fam.σ.measurable.aemeasurable]
              _ = ENNReal.ofReal (r ^ ε * μ_tot) := by
                  rw [← ENNReal.ofReal_toReal (measure_ne_top (spatialAvg fam.σ) univ),
                    ← ENNReal.ofReal_mul (by positivity)]
          -- Markov on `KeptBad`: on `KeptBad`, `r^(min(j_exp/2) 2 - 3ε) ≤ q'_n * p'_n / f_n`!
          have hKept_le : (@jointLaw k 2 fam.σ fam.hSFin) KeptBad ≤
              ENNReal.ofReal (C_pair * Real.sqrt C_rec * ((n : ℝ) + 1) * r ^ (2 * ε)) *
                (@jointLaw k 2 fam.σ fam.hSFin) (Erec rec) := by
            set thr : ℝ := r ^ (min (j_exp / 2) 2 - 3 * ε)
            have hthr_pos : 0 < thr := by positivity
            have hKept_meas : MeasurableSet KeptBad := by
              have hBad_m : MeasurableSet (Bad n) :=
                hE₀_meas.inter (measurableSet_lt measurable_const
                  ((((measurable_massQ fam.σ n).comp measurable_snd).mul (measurable_massP fam.σ n)).div
                    (measurable_massF fam.σ n)))
              have hDropQ_m : MeasurableSet DropQ := by
                let Bq : Set (Z k 2) := {x | μ' (cube n (cell n x)) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n x))}
                have hBq_m : MeasurableSet Bq := by
                  have hEq : Bq = ⋃ q : {q | μ' (cube n q) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n q)}, cube n q.1 := by
                    ext x; simp [Bq, cube]
                  rw [hEq]; exact MeasurableSet.iUnion fun q ↦ measurableSet_cube_match n q.1
                exact (hErec_meas rec).inter (hBq_m.preimage measurable_snd)
              exact (hBad_m.inter (hErec_meas rec)).diff (hDropQ_m.union hDropP_meas)
            -- Multiply by `ENNReal.ofReal thr`:
            have hmarkov : ENNReal.ofReal thr * (@jointLaw k 2 fam.σ fam.hSFin) KeptBad ≤
                ∫⁻ A in box k 2 fam.b,
                  ∫⁻ x, μ' (cube n (cell n x)) *
                      (((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A)) (outputCube n (outputCell n (PA A x))) /
                      fam.σ A (cube n (cell n x)) ∂((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)) ∂volume := by
              rw [jointLaw, Measure.compProd_apply hKept_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              have hsub_box : ∀ A ∉ box k 2 fam.b,
                  ENNReal.ofReal thr * fam.σ A (Prod.mk A ⁻¹' KeptBad) = 0 := fun A hA ↦ by
                rw [fam.hzero A hA]; simp
              have hrestrict_box : ∫⁻ A, ENNReal.ofReal thr * fam.σ A (Prod.mk A ⁻¹' KeptBad) ∂volume =
                  ∫⁻ A in box k 2 fam.b, ENNReal.ofReal thr * fam.σ A (Prod.mk A ⁻¹' KeptBad) ∂volume := by
                rw [← lintegral_indicator hbox_meas]
                congr 1; ext A
                by_cases hA : A ∈ box k 2 fam.b
                · rw [indicator_of_mem hA]
                · rw [indicator_of_notMem hA, hsub_box A hA]
              rw [hrestrict_box]
              refine setLIntegral_mono' hbox_meas fun A hA ↦ ?_
              have hKeptA_m : MeasurableSet (Prod.mk A ⁻¹' KeptBad) :=
                hKept_meas.preimage (measurable_const.prodMk measurable_id)
              have hKeptA_sub : Prod.mk A ⁻¹' KeptBad ⊆ Prod.mk A ⁻¹' Erec rec := fun x hx ↦ hx.1.2
              have h1 : ENNReal.ofReal thr * fam.σ A (Prod.mk A ⁻¹' KeptBad) =
                  ∫⁻ _x in Prod.mk A ⁻¹' KeptBad, ENNReal.ofReal thr ∂((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)) := by
                rw [setLIntegral_const, Measure.restrict_apply hKeptA_m, inter_eq_left.mpr hKeptA_sub]
              rw [h1]
              refine (setLIntegral_mono' hKeptA_m fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
              have hnotQ : ¬ (μ' (cube n (cell n x)) < ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n x))) :=
                fun h ↦ hx.2 (Or.inl ⟨hx.1.2, h⟩)
              have hnotP : ¬ (((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A)
                    (outputCube n (outputCell n (PA A x))) <
                  ENNReal.ofReal (r ^ ε) * outputPush fam.σ A (outputCube n (outputCell n (PA A x)))) :=
                fun h ↦ hx.2 (Or.inr ⟨hx.1.2, h⟩)
              push Not at hnotQ hnotP
              have hbad_gt : r ^ (min (j_exp / 2) 2 - 5 * ε) <
                  massQ fam.σ n x * massP fam.σ n A x / massF fam.σ n A x := hx.1.1.2
              have hf_pos : 0 < massF fam.σ n A x := hx.1.1.1.2.2.2 n
              have hf_fin : fam.σ A (cube n (cell n x)) ≠ ⊤ :=
                ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top |>.ne
              have hf_ne0 : fam.σ A (cube n (cell n x)) ≠ 0 := by
                intro hz; unfold massF at hf_pos; rw [hz, ENNReal.toReal_zero] at hf_pos; linarith
              have hp_fin : outputPush fam.σ A (outputCube n (outputCell n (PA A x))) ≠ ⊤ := by
                have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
                unfold outputPush; rw [Measure.map_apply hPA_m (measurableSet_outputCube_match n _)]
                exact ((measure_mono (subset_univ _)).trans (fam.hmass A)).trans_lt ENNReal.ofReal_lt_top |>.ne
              have hthr_eq : ENNReal.ofReal thr = ENNReal.ofReal (r ^ ε) * ENNReal.ofReal (r ^ ε) *
                  ENNReal.ofReal (r ^ (min (j_exp / 2) 2 - 5 * ε)) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1; dsimp [thr]
                rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
              have hdiv_enn : ENNReal.ofReal (massQ fam.σ n x * massP fam.σ n A x / massF fam.σ n A x) =
                  spatialAvg fam.σ (cube n (cell n x)) * outputPush fam.σ A (outputCube n (outputCell n (PA A x))) /
                    fam.σ A (cube n (cell n x)) := by
                rw [ENNReal.ofReal_div_of_pos hf_pos]
                unfold massQ massP massF
                rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                  ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal hp_fin,
                  ENNReal.ofReal_toReal hf_fin]
              calc ENNReal.ofReal thr
                  ≤ ENNReal.ofReal (r ^ ε) * ENNReal.ofReal (r ^ ε) *
                      ENNReal.ofReal (massQ fam.σ n x * massP fam.σ n A x / massF fam.σ n A x) := by
                    rw [hthr_eq]; gcongr
                _ = (ENNReal.ofReal (r ^ ε) * spatialAvg fam.σ (cube n (cell n x))) *
                      (ENNReal.ofReal (r ^ ε) * outputPush fam.σ A (outputCube n (outputCell n (PA A x)))) /
                      fam.σ A (cube n (cell n x)) := by
                    rw [hdiv_enn, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
                _ ≤ μ' (cube n (cell n x)) *
                      (((fam.σ A).restrict (Prod.mk A ⁻¹' Erec rec)).map (PA A))
                        (outputCube n (outputCell n (PA A x))) /
                      fam.σ A (cube n (cell n x)) := by
                    gcongr
            have hcomb := hmarkov.trans hpair_rec
            have hinv_cancel : ENNReal.ofReal (thr⁻¹) * ENNReal.ofReal thr = 1 := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hthr_pos.le), inv_mul_cancel₀ hthr_pos.ne', ENNReal.ofReal_one]
            have hmul := mul_le_mul_right hcomb (ENNReal.ofReal (thr⁻¹))
            rw [← mul_assoc, hinv_cancel, one_mul] at hmul
            refine hmul.trans (le_of_eq ?_)
            rw [← hμ'_univ]
            conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ' univ)]
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hthr_pos.le), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hr_pow : thr⁻¹ * r ^ (min (j_exp / 2) 2 - ε) = r ^ (2 * ε) := by
              dsimp [thr]
              rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]; congr 1; ring
            calc thr⁻¹ * (C_pair * Real.sqrt C_rec * (μ' univ).toReal * ((n : ℝ) + 1) * r ^ (min (j_exp / 2) 2 - ε))
                = C_pair * Real.sqrt C_rec * ((n : ℝ) + 1) * (thr⁻¹ * r ^ (min (j_exp / 2) 2 - ε)) * (μ' univ).toReal := by ring
              _ = _ := by rw [hr_pow]
          have hsub_tot : Bad n ∩ Erec rec ⊆ (DropQ ∪ DropP) ∪ KeptBad := fun p hp ↦ by
            by_cases h : p ∈ DropQ ∪ DropP
            · exact Or.inl h
            · exact Or.inr ⟨hp, h⟩
          calc (@jointLaw k 2 fam.σ fam.hSFin) (Bad n ∩ Erec rec)
              ≤ (@jointLaw k 2 fam.σ fam.hSFin) ((DropQ ∪ DropP) ∪ KeptBad) := measure_mono hsub_tot
            _ ≤ ((@jointLaw k 2 fam.σ fam.hSFin) DropQ + (@jointLaw k 2 fam.σ fam.hSFin) DropP) +
                  (@jointLaw k 2 fam.σ fam.hSFin) KeptBad := by
                refine (measure_union_le _ _).trans ?_
                gcongr
                exact measure_union_le _ _
            _ ≤ (ENNReal.ofReal (r ^ ε * μ_tot) + ENNReal.ofReal (r ^ ε * μ_tot)) +
                  ENNReal.ofReal (C_pair * Real.sqrt C_rec * ((n : ℝ) + 1) * r ^ (2 * ε)) *
                    (@jointLaw k 2 fam.σ fam.hSFin) (Erec rec) :=
                add_le_add (add_le_add hDropQ_le hDropP_le) hKept_le
            _ = ENNReal.ofReal (2 * r ^ ε * μ_tot) +
                  ENNReal.ofReal (C_pair * Real.sqrt C_rec * ((n : ℝ) + 1) * r ^ (2 * ε)) *
                    (@jointLaw k 2 fam.σ fam.hSFin) (Erec rec) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 2; ring
        · have he : Erec rec = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
          rw [he, inter_empty, measure_empty]; exact zero_le
      -- Sum `hrec_bound` over all `rec : Rec` using `card_monotone_fin_le`!
      have hGood_bad : (@jointLaw k 2 fam.σ fam.hSFin) (Bad n ∩ GoodN) ≤
          ENNReal.ofReal ((2 * μ_tot + C_pair * Real.sqrt C_rec * μ_tot) * ((n : ℝ) + 2) ^ (2 * B + 1) * r ^ ε) := by
        have hsub : Bad n ∩ GoodN ⊆ ⋃ rec ∈ (Finset.univ : Finset Rec), (Bad n ∩ Erec rec) := by
          intro p ⟨hpb, hpg⟩
          obtain ⟨rec, hrec⟩ := mem_iUnion.mp (hGoodN_cov hpg)
          exact mem_biUnion (Finset.mem_univ rec) ⟨hpb, hrec⟩
        have hcard_rec : (Fintype.card Rec : ℝ) ≤ ((n : ℝ) + 2) ^ (2 * B) := by
          dsimp [Rec]
          rw [Fintype.card_prod, Nat.cast_mul]
          have h1 : (Fintype.card {f : Fin (n + 1) → Fin (B + 1) // Monotone f} : ℝ) ≤ ((n : ℝ) + 2) ^ B := by
            have := card_monotone_fin_le (n + 1) B
            have hcast : (((n + 1 + 1) ^ B : ℕ) : ℝ) = ((n : ℝ) + 2) ^ B := by push_cast; ring
            rw [← hcast]; exact_mod_cast this
          calc (Fintype.card {f : Fin (n + 1) → Fin (B + 1) // Monotone f} : ℝ) *
                (Fintype.card {f : Fin (n + 1) → Fin (B + 1) // Monotone f} : ℝ)
              ≤ ((n : ℝ) + 2) ^ B * ((n : ℝ) + 2) ^ B := mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
            _ = ((n : ℝ) + 2) ^ (2 * B) := by rw [← pow_add, two_mul]
        have hsum_disj : ∑ rec : Rec, (@jointLaw k 2 fam.σ fam.hSFin) (Erec rec) ≤ spatialAvg fam.σ univ := by
          rw [← measure_biUnion_finset (s := Finset.univ)
            (fun r1 _ r2 _ hne ↦ hRec_disj hne) (fun r _ ↦ hErec_meas r)]
          calc (@jointLaw k 2 fam.σ fam.hSFin) (⋃ rec ∈ (Finset.univ : Finset Rec), Erec rec)
              ≤ (@jointLaw k 2 fam.σ fam.hSFin) univ := measure_mono (subset_univ _)
            _ = spatialAvg fam.σ univ := by
                unfold jointLaw spatialAvg
                rw [Measure.compProd_apply MeasurableSet.univ,
                  Measure.bind_apply MeasurableSet.univ fam.σ.measurable.aemeasurable]
                rfl
        calc (@jointLaw k 2 fam.σ fam.hSFin) (Bad n ∩ GoodN)
            ≤ (@jointLaw k 2 fam.σ fam.hSFin) (⋃ rec ∈ (Finset.univ : Finset Rec), (Bad n ∩ Erec rec)) :=
              measure_mono hsub
          _ ≤ ∑ rec : Rec, (@jointLaw k 2 fam.σ fam.hSFin) (Bad n ∩ Erec rec) := measure_biUnion_finset_le _ _
          _ ≤ ∑ rec : Rec, (ENNReal.ofReal (2 * r ^ ε * μ_tot) +
                ENNReal.ofReal (C_pair * Real.sqrt C_rec * ((n : ℝ) + 1) * r ^ (2 * ε)) *
                  (@jointLaw k 2 fam.σ fam.hSFin) (Erec rec)) :=
              Finset.sum_le_sum fun rec _ ↦ hrec_bound rec
          _ = ENNReal.ofReal ((Fintype.card Rec : ℝ) * (2 * r ^ ε * μ_tot)) +
                ENNReal.ofReal (C_pair * Real.sqrt C_rec * ((n : ℝ) + 1) * r ^ (2 * ε)) *
                  ∑ rec : Rec, (@jointLaw k 2 fam.σ fam.hSFin) (Erec rec) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← Finset.mul_sum]
          _ ≤ ENNReal.ofReal ((Fintype.card Rec : ℝ) * (2 * r ^ ε * μ_tot)) +
                ENNReal.ofReal (C_pair * Real.sqrt C_rec * ((n : ℝ) + 1) * r ^ (2 * ε)) * spatialAvg fam.σ univ := by
              gcongr
          _ ≤ ENNReal.ofReal ((2 * μ_tot + C_pair * Real.sqrt C_rec * μ_tot) * ((n : ℝ) + 2) ^ (2 * B + 1) * r ^ ε) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top (spatialAvg fam.σ) univ),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              have hpow1 : ((n : ℝ) + 2) ^ (2 * B) ≤ ((n : ℝ) + 2) ^ (2 * B + 1) := by
                rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 2) (2 * B)]
              have hpow2 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ (2 * B + 1) := by
                have h1 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
                have h2 : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ (2 * B + 1) := by
                  simpa using pow_le_pow_right₀ hn2 (Nat.succ_pos (2 * B))
                linarith
              have hr2e : r ^ (2 * ε) ≤ r ^ ε :=
                Real.rpow_le_rpow_of_exponent_ge hr_pos (by linarith) (by linarith)
              have ht1 : (Fintype.card Rec : ℝ) * (2 * r ^ ε * μ_tot) ≤
                  (2 * μ_tot) * ((n : ℝ) + 2) ^ (2 * B + 1) * r ^ ε := by
                have := mul_le_mul_of_nonneg_right (hcard_rec.trans hpow1) (show 0 ≤ 2 * r ^ ε * μ_tot by positivity)
                linarith
              have ht2 : C_pair * Real.sqrt C_rec * ((n : ℝ) + 1) * r ^ (2 * ε) * μ_tot ≤
                  (C_pair * Real.sqrt C_rec * μ_tot) * ((n : ℝ) + 2) ^ (2 * B + 1) * r ^ ε := by
                have h1 : ((n : ℝ) + 1) * r ^ (2 * ε) ≤ ((n : ℝ) + 2) ^ (2 * B + 1) * r ^ ε :=
                  mul_le_mul hpow2 hr2e (by positivity) (by positivity)
                have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_pair * Real.sqrt C_rec * μ_tot by positivity)
                linarith
              linarith
      -- Finally combine `TinyQ`, `TinyP`, and `Bad n ∩ GoodN`!
      have hBad_sub : Bad n ⊆ TinyQ ∪ TinyP ∪ (Bad n ∩ GoodN) := by
        intro p hp
        by_cases hq : massQ fam.σ n p.2 < thresh
        · exact Or.inl (Or.inl ⟨hp.1, hq⟩)
        · by_cases hp' : massP fam.σ n p.1 p.2 < thresh
          · exact Or.inl (Or.inr ⟨hp.1, hp'⟩)
          · exact Or.inr ⟨hp, hp.1, not_lt.mp hq, not_lt.mp hp'⟩
      calc (@jointLaw k 2 fam.σ fam.hSFin) (Bad n)
          ≤ (@jointLaw k 2 fam.σ fam.hSFin) TinyQ + (@jointLaw k 2 fam.σ fam.hSFin) TinyP +
              (@jointLaw k 2 fam.σ fam.hSFin) (Bad n ∩ GoodN) := by
            refine (measure_mono hBad_sub).trans ((measure_union_le _ _).trans ?_)
            gcongr
            exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (C_tiny_Q * r ^ 4) + ENNReal.ofReal (C_tiny_P * r ^ 4) +
              ENNReal.ofReal ((2 * μ_tot + C_pair * Real.sqrt C_rec * μ_tot) * ((n : ℝ) + 2) ^ (2 * B + 1) * r ^ ε) :=
            add_le_add (add_le_add hTinyQ hTinyP) hGood_bad
        _ ≤ ENNReal.ofReal (C_tot * ((n : ℝ) + 2) ^ (2 * B + 1) * r ^ ε) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hr4 : r ^ 4 ≤ r ^ ε := by
              rw [← Real.rpow_natCast r 4, Nat.cast_ofNat]
              exact Real.rpow_le_rpow_of_exponent_ge hr_pos (by linarith) (by linarith)
            have hn2_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (2 * B + 1) :=
              one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            have htiny_le : (C_tiny_Q + C_tiny_P) * r ^ 4 ≤
                (C_tiny_Q + C_tiny_P) * ((n : ℝ) + 2) ^ (2 * B + 1) * r ^ ε := by
              have h1 : r ^ 4 ≤ ((n : ℝ) + 2) ^ (2 * B + 1) * r ^ ε := by nlinarith
              have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_tiny_Q + C_tiny_P by positivity)
              linarith
            dsimp [C_tot]; nlinarith
    -- Apply Borel–Cantelli (`ae_eventually_notMem`)!
    obtain ⟨C_tot, hC_tot, hBad_le⟩ := hBad_bound
    have hsumm : (∑' n : ℕ, (@jointLaw k 2 fam.σ fam.hSFin) (Bad n)) ≠ ⊤ := by
      have hsumm_r : Summable fun n : ℕ ↦ C_tot * ((n : ℝ) + 2) ^ (2 * B + 1) * ((2 : ℝ)⁻¹ ^ n) ^ ε := by
        have h1 := (summable_poly_two_pow_neg hε_pos (2 * B + 1)).mul_left C_tot
        refine h1.congr fun n ↦ by ring
      have htail : (∑' n : ℕ, (@jointLaw k 2 fam.σ fam.hSFin) (Bad (n + max J_start 1))) < ⊤ := by
        calc ∑' n : ℕ, (@jointLaw k 2 fam.σ fam.hSFin) (Bad (n + max J_start 1))
            ≤ ∑' n : ℕ, ENNReal.ofReal (C_tot * (((n + max J_start 1 : ℕ) : ℝ) + 2) ^ (2 * B + 1) *
                ((2 : ℝ)⁻¹ ^ (n + max J_start 1)) ^ ε) :=
              ENNReal.tsum_le_tsum fun n ↦ hBad_le _ (Nat.le_add_left _ _)
          _ = ENNReal.ofReal (∑' n : ℕ, C_tot * (((n + max J_start 1 : ℕ) : ℝ) + 2) ^ (2 * B + 1) *
                ((2 : ℝ)⁻¹ ^ (n + max J_start 1)) ^ ε) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (mul_nonneg hC_tot.le
                (pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + max J_start 1)]) _))
                (Real.rpow_nonneg (by positivity) _))
                (hsumm_r.comp_injective (add_left_injective _))).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      rw [ennreal_tsum_split (fun n ↦ (@jointLaw k 2 fam.σ fam.hSFin) (Bad n)) (max J_start 1)]
      exact (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top _ _, htail⟩).ne
    have hae_bc := MeasureTheory.ae_eventually_notMem hsumm
    filter_upwards [hae_bc] with p hp hE₀p
    filter_upwards [hp] with n hn
    by_contra hlt; push Not at hlt
    exact hn ⟨hE₀p, hlt⟩
  -- Exhaust over countable rationals `j_exp = j₀ - 1/(q+1)`, `J_start : ℕ`, `ε = 1/(m+11)`!
  have hall : ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      ∀ (q : ℕ) (J_start : ℕ) (m : ℕ),
        let j_exp : ℝ := max (j₀ / 2) (j₀ - 1 / ((q : ℝ) + 1))
        let ε : ℝ := 1 / ((m : ℝ) + 11)
        (p.1 ∈ box k 2 fam.b ∧ p.2 ∈ K ∧
          (∀ i ≥ J_start, massQ fam.σ i p.2 * massP fam.σ i p.1 p.2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ j_exp) ∧
          (∀ i : ℕ, 0 < massF fam.σ i p.1 p.2)) →
        ∀ᶠ n : ℕ in atTop,
          massQ fam.σ n p.2 * massP fam.σ n p.1 p.2 / massF fam.σ n p.1 p.2 ≤
            ((2 : ℝ)⁻¹ ^ n) ^ (min (j_exp / 2) 2 - 5 * ε) := by
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro J_start
    rw [ae_all_iff]; intro m
    refine hmain_slice (max (j₀ / 2) (j₀ - 1 / ((q : ℝ) + 1))) J_start (1 / ((m : ℝ) + 11))
      (lt_of_lt_of_le (half_pos hj₀) (le_max_left _ _))
      (max_lt (half_lt_self hj₀) (by linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity]))
      (by positivity)
      (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) m])
  filter_upwards [ae_good_base fam, hJ, hall] with p ⟨hpb, hpK, hpf⟩ hpJ hpall
  refine le_lowerDyadicExp_of_forall_lt fun β hβ ↦ ?_
  set δ : ℝ := min (j₀ / 2) 2 - β
  have hδ : 0 < δ := sub_pos.mpr hβ
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < δ / 20 by positivity)
  set j_exp : ℝ := max (j₀ / 2) (j₀ - 1 / ((q : ℝ) + 1))
  set ε : ℝ := 1 / ((m : ℝ) + 11)
  have hj_lt : j_exp < j₀ := max_lt (half_lt_self hj₀) (by linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity])
  have hev_J := eventually_le_of_lt_lowerDyadicExp hpJ hj_lt
  rw [Filter.eventually_atTop] at hev_J
  obtain ⟨J_start, hJ_start⟩ := hev_J
  have hev_R := hpall q J_start m ⟨hpb, hpK, hJ_start, hpf⟩
  have hβ_le : β ≤ min (j_exp / 2) 2 - 5 * ε := by
    have hq' : j₀ - 1 / ((q : ℝ) + 1) ≤ j_exp := le_max_right _ _
    have hm' : ε ≤ 1 / ((m : ℝ) + 1) := by
      dsimp [ε]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmin_diff : min (j₀ / 2) 2 - min (j_exp / 2) 2 ≤ δ / 4 := by
      have : j₀ / 2 - j_exp / 2 ≤ δ / 4 := by linarith
      rcases le_total (j₀ / 2) 2 with h1 | h1 <;> rcases le_total (j_exp / 2) 2 with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]; linarith
      · rw [min_eq_left h1, min_eq_right h2]; linarith
      · rw [min_eq_right h1, min_eq_left h2]; linarith
      · rw [min_eq_right h1, min_eq_right h2]; linarith
    linarith
  filter_upwards [hev_R] with n hn
  refine hn.trans (Real.rpow_le_rpow_of_exponent_ge (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) hβ_le)

/-- **Starting exponent theorem (Section 2 of the companion singleton-rectangle paper):**
For `k ≥ 2`, `3 < s < 4`, and any `fam : SingletonFamily k s K`, at `jointLaw`-a.e. `(A, x)`:
`lowerDyadicExp (fun j ↦ massQ fam.σ j x * massP fam.σ j A x) ≥ s + 2` (without uniqueness). -/
theorem prop_2_1_starting_exponent {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    {K : Set (Z k 2)} (fam : SingletonFamily k s K) :
    ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      ((s + 2 : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) := by
  have hs0 : 0 < s := by linarith
  have h0 : ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      ((s : ℝ) : EReal) ≤ lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2) :=
    ae_of_all _ (initial_exponent_ge_s hs0 fam)
  have hR1 := bootstrap_step_startExp hk hs0 fam hs0 h0
  have h1 := upgrade_J_from_R hs0 fam hR1
  have h1_pos : 0 < s + min (s / 2) 2 := by
    have : 0 ≤ min (s / 2) 2 := le_min (by linarith) (by norm_num)
    linarith
  have hR2 := bootstrap_step_startExp hk hs0 fam h1_pos h1
  have h2 := upgrade_J_from_R hs0 fam hR2
  have hboot := (prop21_bootstrap_arithmetic (J := s) hs3 hs4).1
  simpa [hboot] using h2

end SingletonRect.MatchHelpers
