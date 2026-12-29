-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Tests
public import KPlaneVisibility.Stratum

/-!
# The choice of one good matrix

Fubini, Lemma 2.1's set of good directions, and the count of light cubes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

private lemma box_eq_pi (b : ℝ) :
    box k m b = Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-b) b)) := by
  ext A
  constructor
  · intro h i _ j _
    exact abs_le.mp (h i j)
  · intro h i j
    exact abs_le.mpr (h i (Set.mem_univ i) j (Set.mem_univ j))

private lemma volume_box_one_lt_top : (volume : Measure (Mat k m)) (box k m 1) < ⊤ := by
  change (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ))
    (box k m 1) < ⊤
  rw [box_eq_pi, Measure.pi_pi]
  simp only [Measure.pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 - -1),
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (1 - -1) ^ k)]
  exact ENNReal.ofReal_lt_top

private lemma continuous_eval_E {n : ℕ} (i : Fin n) : Continuous (fun x : E n ↦ x i) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  calc ‖y i - x i‖
      = ‖(y - x) i‖ := by rw [PiLp.sub_apply]
    _ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
    _ < ε := hy

private lemma continuous_coord_fst (i : Fin k) : Continuous (fun z : Z k m ↦ z.1 i) :=
  (continuous_eval_E i).comp continuous_fst

private lemma continuous_coord_snd (i : Fin m) : Continuous (fun z : Z k m ↦ z.2 i) :=
  (continuous_eval_E i).comp continuous_snd

private lemma cube_eq_inter (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    cube j q =
      (⋂ i : Fin k, (fun z : Z k m ↦ (2 : ℝ) ^ j * z.1 i) ⁻¹'
        Set.Ico (q.1 i : ℝ) ((q.1 i : ℝ) + 1)) ∩
      (⋂ i : Fin m, (fun z : Z k m ↦ (2 : ℝ) ^ j * z.2 i) ⁻¹'
        Set.Ico (q.2 i : ℝ) ((q.2 i : ℝ) + 1)) := by
  ext z
  simp [cube, cell, Prod.ext_iff, funext_iff, Int.floor_eq_iff]

private lemma measurableSet_cube (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube j q) := by
  rw [cube_eq_inter]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i ↦ ?_) (MeasurableSet.iInter fun i ↦ ?_)
  · exact (continuous_const.mul (continuous_coord_fst i)).measurable measurableSet_Ico
  · exact (continuous_const.mul (continuous_coord_snd i)).measurable measurableSet_Ico

private lemma isFiniteMeasure_avg {K : Set (Z k m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ) :
    IsFiniteMeasure (avg σ) := by
  constructor
  rw [avg, Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
  calc ∫⁻ A, σ A univ ∂(volume.restrict (box k m 1))
      ≤ ∫⁻ _A, (1 : ℝ≥0∞) ∂(volume.restrict (box k m 1)) :=
        lintegral_mono fun A ↦ hσ.mass_le A
    _ = (volume : Measure (Mat k m)) (box k m 1) := by
        simp [Measure.restrict_apply_univ]
    _ < ⊤ := volume_box_one_lt_top

private lemma avg_compl_eq_zero {K : Set (Z k m)} (hK : IsCompact K) {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ) :
    avg σ Kᶜ = 0 := by
  rw [avg, Measure.bind_apply hK.isClosed.measurableSet.compl σ.measurable.aemeasurable]
  have hzero : ∀ A, σ A Kᶜ = 0 := fun A ↦ by
    obtain ⟨F, _, hFsub, hF0⟩ := hσ.carrier A
    have hFK : F ⊆ K := fun z hz ↦ (hFsub hz).1
    exact measure_mono_null (Set.compl_subset_compl.mpr hFK) hF0
  simp [hzero]

private lemma ae_ae_of_ae_avg {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)}
    {p : Z k m → Prop} (hp : ∀ᵐ z ∂avg σ, p z) :
    ∀ᵐ A ∂(volume.restrict (box k m 1)), ∀ᵐ z ∂(σ A), p z := by
  let s := toMeasurable (avg σ) {z | ¬ p z}
  have hs_meas : MeasurableSet s := measurableSet_toMeasurable _ _
  have hs_zero : avg σ s = 0 := by
    rw [measure_toMeasurable, ae_iff.mp hp]
  rw [avg, Measure.bind_apply hs_meas σ.measurable.aemeasurable] at hs_zero
  have hmeas_eval : Measurable (fun A ↦ σ A s) :=
    (Measure.measurable_coe hs_meas).comp σ.measurable
  have hae : (fun A ↦ σ A s) =ᵐ[volume.restrict (box k m 1)] 0 :=
    (lintegral_eq_zero_iff hmeas_eval).mp hs_zero
  filter_upwards [hae] with A hA
  exact ae_iff.mpr (measure_mono_null (subset_toMeasurable _ _) hA)

private lemma exists_finset_cubes_cover {K : Set (Z k m)} (hK : IsCompact K) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ j : ℕ, ∃ F : Finset ((Fin k → ℤ) × (Fin m → ℤ)),
      (∀ z ∈ K, cell j z ∈ F) ∧
      (F.card : ℝ) ≤ C₁ * (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Z k m)
  let N : ℕ := max 1 ⌈R⌉₊
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hRN : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (Nat.cast_le.mpr (le_max_right 1 _))
  refine ⟨((3 * N : ℕ) : ℝ) ^ (k + m), by positivity, fun j ↦ ?_⟩
  let L : ℤ := (N : ℤ) * 2 ^ j
  have hL_cast : (L : ℝ) = (N : ℝ) * (2 : ℝ) ^ j := by
    simp only [L]
    push_cast
    rfl
  let S : Finset ℤ := Finset.Icc (-L) L
  let F : Finset ((Fin k → ℤ) × (Fin m → ℤ)) :=
    (Fintype.piFinset fun _ : Fin k ↦ S) ×ˢ (Fintype.piFinset fun _ : Fin m ↦ S)
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    have hznorm : ‖z‖ ≤ (N : ℝ) := by
      have h1 : dist z 0 ≤ R := Metric.mem_closedBall.mp (hR hz)
      rw [dist_zero_right] at h1
      exact h1.trans hRN
    have h2j : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
      Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    · have hi : |z.1 i| ≤ (N : ℝ) := by
        have h1 : ‖z.1 i‖ ≤ ‖z.1‖ := PiLp.norm_apply_le z.1 i
        rw [Real.norm_eq_abs] at h1
        exact h1.trans ((norm_fst_le z).trans hznorm)
      have hlo : -(N : ℝ) ≤ z.1 i := (abs_le.mp hi).1
      have hhi : z.1 i ≤ (N : ℝ) := (abs_le.mp hi).2
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · refine Int.le_floor.mpr ?_
        rw [Int.cast_neg, hL_cast]
        nlinarith
      · have hle : (⌊(2 : ℝ) ^ j * z.1 i⌋ : ℝ) ≤ (L : ℝ) := by
          refine (Int.floor_le _).trans ?_
          rw [hL_cast]
          nlinarith
        exact Int.cast_le.mp hle
    · have hi : |z.2 i| ≤ (N : ℝ) := by
        have h1 : ‖z.2 i‖ ≤ ‖z.2‖ := PiLp.norm_apply_le z.2 i
        rw [Real.norm_eq_abs] at h1
        exact h1.trans ((norm_snd_le z).trans hznorm)
      have hlo : -(N : ℝ) ≤ z.2 i := (abs_le.mp hi).1
      have hhi : z.2 i ≤ (N : ℝ) := (abs_le.mp hi).2
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · refine Int.le_floor.mpr ?_
        rw [Int.cast_neg, hL_cast]
        nlinarith
      · have hle : (⌊(2 : ℝ) ^ j * z.2 i⌋ : ℝ) ≤ (L : ℝ) := by
          refine (Int.floor_le _).trans ?_
          rw [hL_cast]
          nlinarith
        exact Int.cast_le.mp hle
  · have hScard : S.card ≤ 3 * N * 2 ^ j := by
      have hcard : S.card = (L + 1 - -L).toNat := Int.card_Icc (-L) L
      have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hNL : 1 ≤ N * 2 ^ j := by simpa using Nat.mul_le_mul hN1 h2j_pos
      have hEq : L + 1 - -L = ((2 * N * 2 ^ j + 1 : ℕ) : ℤ) := by
        simp only [L]
        push_cast
        ring
      rw [hcard, hEq, Int.toNat_natCast]
      calc 2 * N * 2 ^ j + 1
          ≤ 2 * N * 2 ^ j + N * 2 ^ j := Nat.add_le_add_left hNL _
        _ = 3 * N * 2 ^ j := by ring
    have hFcard : F.card ≤ (3 * N) ^ (k + m) * 2 ^ (j * (k + m)) := by
      have h1 : F.card = S.card ^ (k + m) := by
        simp [F, Finset.card_product, Fintype.card_piFinset, pow_add]
      rw [h1]
      calc S.card ^ (k + m)
          ≤ (3 * N * 2 ^ j) ^ (k + m) := Nat.pow_le_pow_left hScard (k + m)
        _ = (3 * N) ^ (k + m) * (2 ^ j) ^ (k + m) := mul_pow (3 * N) (2 ^ j) (k + m)
        _ = (3 * N) ^ (k + m) * 2 ^ (j * (k + m)) := by rw [← pow_mul]
    have hFcardR : (F.card : ℝ) ≤ ((3 * N : ℕ) : ℝ) ^ (k + m) * (2 : ℝ) ^ (j * (k + m)) := by
      exact_mod_cast hFcard
    refine hFcardR.trans_eq ?_
    congr 1
    rw [← Real.rpow_natCast (2 : ℝ) (j * (k + m))]
    congr 1
    push_cast
    ring

private lemma ae_eventually_lower_bound {K : Set (Z k m)} (hK : IsCompact K)
    {μ : Measure (Z k m)} [IsFiniteMeasure μ] (hKμ : μ Kᶜ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ z ∂μ, ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ)) ≤ μ.real (cube j (cell j z)) := by
  classical
  obtain ⟨C₁, hC₁, hcov⟩ := exists_finset_cubes_cover hK
  let bad : ℕ → Set (Z k m) := fun j ↦
    {z | μ.real (cube j (cell j z)) < (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ))}
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -δ < 0)
    simpa [r] using this
  have hbad_le : ∀ j : ℕ, μ (bad j) ≤ ENNReal.ofReal (C₁ * r ^ j) := fun j ↦ by
    obtain ⟨F, hFcov, hFcard⟩ := hcov j
    let B := F.filter (fun q ↦ μ.real (cube j q) < (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ)))
    have hsub : bad j ⊆ Kᶜ ∪ ⋃ q ∈ B, cube j q := by
      intro z hz
      by_cases hzK : z ∈ K
      · right
        refine Set.mem_iUnion₂.mpr ⟨cell j z, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨hFcov z hzK, hz⟩
      · exact Or.inl hzK
    have hμ_le : μ (bad j) ≤ ∑ q ∈ B, μ (cube j q) := by
      calc μ (bad j)
          ≤ μ (Kᶜ ∪ ⋃ q ∈ B, cube j q) := measure_mono hsub
        _ ≤ μ Kᶜ + μ (⋃ q ∈ B, cube j q) := measure_union_le _ _
        _ = μ (⋃ q ∈ B, cube j q) := by rw [hKμ, zero_add]
        _ ≤ ∑ q ∈ B, μ (cube j q) := measure_biUnion_finset_le B (cube j)
    have hterm : ∀ q ∈ B,
        μ (cube j q) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ))) := by
      intro q hq
      have hlt : μ.real (cube j q) < (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ)) :=
        (Finset.mem_filter.mp hq).2
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (cube j q))]
      exact ENNReal.ofReal_le_ofReal hlt.le
    calc μ (bad j)
        ≤ ∑ q ∈ B, μ (cube j q) := hμ_le
      _ ≤ ∑ _q ∈ B, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ))) :=
          Finset.sum_le_sum hterm
      _ = (B.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ))) := by
          simp
      _ = ENNReal.ofReal ((B.card : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ))) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) *
            (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ))) := by
          have hBcard : (B.card : ℝ) ≤ C₁ * (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) :=
            (Nat.cast_le.mpr (Finset.card_filter_le F _)).trans hFcard
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBcard (by positivity))
      _ = ENNReal.ofReal (C₁ * r ^ j) := by
          congr 1
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          rw [← Real.rpow_natCast r j]
          dsimp only [r]
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
  have hsum : Summable (fun j : ℕ ↦ C₁ * r ^ j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C₁
  have htsum_lt : ∑' j : ℕ, μ (bad j) < ⊤ := by
    calc ∑' j : ℕ, μ (bad j)
        ≤ ∑' j : ℕ, ENNReal.ofReal (C₁ * r ^ j) := ENNReal.tsum_le_tsum hbad_le
      _ = ENNReal.ofReal (∑' j : ℕ, C₁ * r ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg hC₁ (pow_nonneg hr0 j)) hsum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem htsum_lt.ne] with z hz
  exact hz.mono fun j hj ↦ not_lt.mp hj

private lemma cube_subset_closedBall {j : ℕ} {q : (Fin k → ℤ) × (Fin m → ℤ)}
    {x₀ : Z k m} (hx₀ : x₀ ∈ cube j q) :
    cube j q ⊆ Metric.closedBall x₀ (((k : ℝ) + m + 1) * (2 : ℝ) ^ (-(j : ℝ))) := by
  set r₀ : ℝ := (k : ℝ) + m + 1
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]
    positivity
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j_inv : (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hx₀' : cell j x₀ = q := hx₀
  intro z hz
  have hz' : cell j z = q := hz
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def]
  have h1 : ‖z.1 - x₀.1‖ ≤ r₀ * (2 : ℝ) ^ (-(j : ℝ)) := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    have hk_le : (k : ℝ) ≤ r₀ ^ 2 := by
      dsimp only [r₀]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
    have hcoord : ∀ i : Fin k, ‖(z.1 - x₀.1) i‖ ^ 2 ≤ ((2 : ℝ) ^ (-(j : ℝ))) ^ 2 := by
      intro i
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      have hfz : ⌊(2 : ℝ) ^ j * z.1 i⌋ = q.1 i := congr_fun (congr_arg Prod.fst hz') i
      have hfx : ⌊(2 : ℝ) ^ j * x₀.1 i⌋ = q.1 i := congr_fun (congr_arg Prod.fst hx₀') i
      have h1z := Int.floor_eq_iff.mp hfz
      have h1x := Int.floor_eq_iff.mp hfx
      have habs : |(2 : ℝ) ^ j * (z.1 i - x₀.1 i)| ≤ 1 := by
        rw [mul_sub, abs_le]
        constructor <;> linarith
      have habs' : |z.1 i - x₀.1 i| ≤ (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [abs_mul, abs_of_pos h2j_pos] at habs
        have hmul := mul_le_mul_of_nonneg_right habs
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℝ)))
        calc |z.1 i - x₀.1 i|
            = (2 : ℝ) ^ j * |z.1 i - x₀.1 i| * (2 : ℝ) ^ (-(j : ℝ)) := by
              rw [mul_right_comm, h2j_inv, one_mul]
          _ ≤ 1 * (2 : ℝ) ^ (-(j : ℝ)) := hmul
          _ = (2 : ℝ) ^ (-(j : ℝ)) := one_mul _
      nlinarith [abs_nonneg (z.1 i - x₀.1 i)]
    calc ∑ i : Fin k, ‖(z.1 - x₀.1) i‖ ^ 2
        ≤ ∑ _i : Fin k, ((2 : ℝ) ^ (-(j : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (k : ℝ) * ((2 : ℝ) ^ (-(j : ℝ))) ^ 2 := by simp
      _ ≤ (r₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)
  have h2 : ‖z.2 - x₀.2‖ ≤ r₀ * (2 : ℝ) ^ (-(j : ℝ)) := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    have hm_le : (m : ℝ) ≤ r₀ ^ 2 := by
      dsimp only [r₀]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
    have hcoord : ∀ i : Fin m, ‖(z.2 - x₀.2) i‖ ^ 2 ≤ ((2 : ℝ) ^ (-(j : ℝ))) ^ 2 := by
      intro i
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      have hfz : ⌊(2 : ℝ) ^ j * z.2 i⌋ = q.2 i := congr_fun (congr_arg Prod.snd hz') i
      have hfx : ⌊(2 : ℝ) ^ j * x₀.2 i⌋ = q.2 i := congr_fun (congr_arg Prod.snd hx₀') i
      have h1z := Int.floor_eq_iff.mp hfz
      have h1x := Int.floor_eq_iff.mp hfx
      have habs : |(2 : ℝ) ^ j * (z.2 i - x₀.2 i)| ≤ 1 := by
        rw [mul_sub, abs_le]
        constructor <;> linarith
      have habs' : |z.2 i - x₀.2 i| ≤ (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [abs_mul, abs_of_pos h2j_pos] at habs
        have hmul := mul_le_mul_of_nonneg_right habs
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℝ)))
        calc |z.2 i - x₀.2 i|
            = (2 : ℝ) ^ j * |z.2 i - x₀.2 i| * (2 : ℝ) ^ (-(j : ℝ)) := by
              rw [mul_right_comm, h2j_inv, one_mul]
          _ ≤ 1 * (2 : ℝ) ^ (-(j : ℝ)) := hmul
          _ = (2 : ℝ) ^ (-(j : ℝ)) := one_mul _
      nlinarith [abs_nonneg (z.2 i - x₀.2 i)]
    calc ∑ i : Fin m, ‖(z.2 - x₀.2) i‖ ^ 2
        ≤ ∑ _i : Fin m, ((2 : ℝ) ^ (-(j : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (m : ℝ) * ((2 : ℝ) ^ (-(j : ℝ))) ^ 2 := by simp
      _ ≤ (r₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
  exact max_le h1 h2

private lemma frost_exponent_le_dim {K : Set (Z k m)} (hK : IsCompact K)
    {μ : Measure (Z k m)} (hμ : μ ≠ 0) (hKμ : μ Kᶜ = 0)
    {α C : ℝ} (hF : Frost μ α C) :
    α ≤ (k : ℝ) + m := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨C₁, hC₁, hcov⟩ := exists_finset_cubes_cover hK
  let r₀ : ℝ := (k : ℝ) + m + 1
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]
    positivity
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  let M₀ : ℝ := C₁ * C₀ * r₀ ^ α
  let ρ : ℝ := (2 : ℝ) ^ (((k : ℝ) + m) - α)
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ1 : ρ < 1 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : ((k : ℝ) + m) - α < 0)
    simpa [ρ] using this
  have hμK_le : ∀ j : ℕ, μ K ≤ ENNReal.ofReal (M₀ * ρ ^ j) := fun j ↦ by
    obtain ⟨F, hFcov, hFcard⟩ := hcov j
    have hKsub : K ⊆ ⋃ q ∈ F, cube j q := fun z hz ↦
      Set.mem_iUnion₂.mpr ⟨cell j z, hFcov z hz, rfl⟩
    have hcube : ∀ q : (Fin k → ℤ) × (Fin m → ℤ),
        μ (cube j q) ≤ ENNReal.ofReal (C₀ * (r₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ α) := fun q ↦ by
      by_cases hne : (cube j q).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hr_pos : 0 < r₀ * (2 : ℝ) ^ (-(j : ℝ)) := by positivity
        calc μ (cube j q)
            ≤ μ (Metric.closedBall x₀ (r₀ * (2 : ℝ) ^ (-(j : ℝ)))) :=
              measure_mono (cube_subset_closedBall hx₀)
          _ ≤ ENNReal.ofReal (C * (r₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ α) :=
              hF x₀ _ hr_pos
          _ ≤ ENNReal.ofReal (C₀ * (r₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ α) :=
              ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hr_pos.le α))
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact zero_le
    calc μ K
        ≤ μ (⋃ q ∈ F, cube j q) := measure_mono hKsub
      _ ≤ ∑ q ∈ F, μ (cube j q) := measure_biUnion_finset_le F (cube j)
      _ ≤ ∑ _q ∈ F, ENNReal.ofReal (C₀ * (r₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ α) :=
          Finset.sum_le_sum fun q _ ↦ hcube q
      _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (C₀ * (r₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ α) := by
          simp
      _ = ENNReal.ofReal ((F.card : ℝ) * (C₀ * (r₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ α)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) *
            (C₀ * (r₀ * (2 : ℝ) ^ (-(j : ℝ))) ^ α)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hFcard ?_)
          exact mul_nonneg hC₀ (Real.rpow_nonneg (by positivity) α)
      _ = ENNReal.ofReal (M₀ * ρ ^ j) := by
          congr 1
          rw [Real.mul_rpow hr₀.le (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hexp : (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) * (2 : ℝ) ^ (-(j : ℝ) * α) = ρ ^ j := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast ρ j]
            dsimp only [ρ]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            ring
          dsimp only [M₀]
          calc C₁ * (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) *
                (C₀ * (r₀ ^ α * (2 : ℝ) ^ (-(j : ℝ) * α)))
              = (C₁ * C₀ * r₀ ^ α) *
                ((2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) * (2 : ℝ) ^ (-(j : ℝ) * α)) := by ring
            _ = C₁ * C₀ * r₀ ^ α * ρ ^ j := by rw [hexp]
  have htend : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (M₀ * ρ ^ j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ M₀ * ρ ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul M₀
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hμK0 : μ K = 0 :=
    le_antisymm (ge_of_tendsto' htend hμK_le) zero_le
  have hμuniv0 : μ univ = 0 := by
    refine le_antisymm ?_ zero_le
    calc μ univ
        ≤ μ (K ∪ Kᶜ) := measure_mono (fun z _ ↦ em (z ∈ K))
      _ ≤ μ K + μ Kᶜ := measure_union_le _ _
      _ = 0 := by rw [hμK0, hKμ, add_zero]
  exact hμ (Measure.measure_univ_eq_zero.mp hμuniv0)

/-- To exclude an exponent it is enough to rule out every single good matrix. -/
theorem excl_of_core (hk : 1 ≤ k) (hm : 1 ≤ m) {d : ℝ} (hd : (m : ℝ) + k / 2 ≤ d)
    (h : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∀ (K : Set (Z k m)) (μ σ : Measure (Z k m)) (A : Mat k m)
      (s C : ℝ) (j₀ : ℕ), (m : ℝ) + k / 2 - δ ≤ s →
        ¬ OneMatrix K μ σ A s (d - δ) (d + δ) δ C j₀) :
    Excl k m d := by
  obtain ⟨δ, hδ0, hδ4, hcore⟩ := h
  refine ⟨δ, hδ0, by linarith, fun K hK s C σ hs hσ hμ_ne hFrost h_often_ae ↦ ?_⟩
  haveI : IsFiniteMeasure (avg σ) := isFiniteMeasure_avg hσ
  have hKμ : avg σ Kᶜ = 0 := avg_compl_eq_zero hK hσ
  have hd' : (m : ℝ) < d - δ := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hM : k ≤ 4 * (k + m) := by omega
  have h_good_ae : ∀ᵐ A ∂(volume.restrict (box k m 1)), GoodSource (k + m) (avg σ) (d - δ) A :=
    ae_restrict_of_ae (ae_goodSource hk hm hd' hFrost (k + m) hM)
  have h_all_ae : ∀ᵐ z ∂avg σ, ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ)) ≤ (avg σ).real (cube j (cell j z)) :=
    ae_eventually_lower_bound hK hKμ hδ0
  have h_all_ae' : ∀ᵐ A ∂(volume.restrict (box k m 1)), ∀ᵐ z ∂(σ A), ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ)) ≤ (avg σ).real (cube j (cell j z)) :=
    ae_ae_of_ae_avg h_all_ae
  have h_often_ae' : ∀ᵐ A ∂(volume.restrict (box k m 1)), ∀ᵐ z ∂(σ A),
      ∃ᶠ j : ℕ in atTop, z ∈ heavy (avg σ) j (d + δ) :=
    ae_ae_of_ae_avg h_often_ae
  have h_exists_A : ∃ A : Mat k m, σ A ≠ 0 ∧
      GoodSource (k + m) (avg σ) (d - δ) A ∧
      (∀ᵐ z ∂(σ A), ∀ᶠ j : ℕ in atTop,
        (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ)) ≤ (avg σ).real (cube j (cell j z))) ∧
      (∀ᵐ z ∂(σ A), ∃ᶠ j : ℕ in atTop, z ∈ heavy (avg σ) j (d + δ)) := by
    by_contra hnone
    have hzero_ae : (fun A ↦ σ A univ) =ᵐ[volume.restrict (box k m 1)] 0 := by
      filter_upwards [h_good_ae, h_all_ae', h_often_ae'] with A h1 h2 h3
      have hσ0 : σ A = 0 := by
        by_contra hne
        exact hnone ⟨A, hne, h1, h2, h3⟩
      simp [hσ0]
    have hμ0 : avg σ univ = 0 := by
      rw [avg, Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
      rw [lintegral_congr_ae hzero_ae]
      simp
    exact hμ_ne (Measure.measure_univ_eq_zero.mp hμ0)
  obtain ⟨A, hσA_ne, hA_good, hA_all, hA_often⟩ := h_exists_A
  let T : ℕ → Set (Z k m) := fun i ↦
    {z | ∀ j : ℕ, i ≤ j →
      (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ)) ≤ (avg σ).real (cube j (cell j z))}
  have h_exists_j₀ : ∃ j₀ : ℕ, σ A (T j₀) ≠ 0 := by
    by_contra hnone
    have hzero : ∀ i : ℕ, σ A (T i) = 0 := fun i ↦ by
      by_contra hne
      exact hnone ⟨i, hne⟩
    have hU0 : σ A (⋃ i : ℕ, T i) = 0 := measure_iUnion_null hzero
    have hUc_eq : (⋃ i : ℕ, T i)ᶜ =
        {z | ¬ ∀ᶠ j : ℕ in atTop,
          (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ)) ≤ (avg σ).real (cube j (cell j z))} := by
      ext z
      simp [T, Filter.eventually_atTop]
    have hUc0 : σ A (⋃ i : ℕ, T i)ᶜ = 0 := by
      rw [hUc_eq]
      exact ae_iff.mp hA_all
    have huniv0 : σ A univ = 0 := by
      refine le_antisymm ?_ zero_le
      calc σ A univ
          ≤ σ A ((⋃ i : ℕ, T i) ∪ (⋃ i : ℕ, T i)ᶜ) :=
            measure_mono (fun z _ ↦ em (z ∈ ⋃ i : ℕ, T i))
        _ ≤ σ A (⋃ i : ℕ, T i) + σ A (⋃ i : ℕ, T i)ᶜ := measure_union_le _ _
        _ = 0 := by rw [hU0, hUc0, add_zero]
    exact hσA_ne (Measure.measure_univ_eq_zero.mp huniv0)
  obtain ⟨j₀, hj₀⟩ := h_exists_j₀
  refine hcore K (avg σ) ((σ A).restrict (T j₀)) A s C j₀ hs ?_
  refine
    { compact := hK
      finite_source := inferInstance
      source_carrier := hKμ
      source_frost := hFrost
      source_good := hA_good
      finite_test := ?_
      test_ne_zero := ?_
      test_carrier := ?_
      test_frost := ?_
      dim_le := by simpa using frost_exponent_le_dim hK hμ_ne hKμ hFrost
      all_scales := ?_
      often := ae_restrict_of_ae hA_often }
  · constructor
    calc (σ A).restrict (T j₀) univ
        = σ A (T j₀) := Measure.restrict_apply_univ (T j₀)
      _ ≤ σ A univ := measure_mono (subset_univ _)
      _ ≤ 1 := hσ.mass_le A
      _ < ⊤ := ENNReal.one_lt_top
  · intro h0
    apply hj₀
    rw [← Measure.restrict_apply_univ (T j₀), h0]
    simp
  · obtain ⟨F, hFc, hFsub, hF0⟩ := hσ.carrier A
    exact ⟨F, hFc, hFsub, le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hF0) zero_le⟩
  · intro x r hr
    exact (Measure.restrict_apply_le _ _).trans (hσ.frost A x r hr)
  · intro j hj q hq
    rw [Measure.restrict_apply (measurableSet_cube j q)] at hq
    have hne : (cube j q ∩ T j₀).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hq
      exact hq rfl
    obtain ⟨z, hz_cube, hz_T⟩ := hne
    have hcell : cell j z = q := hz_cube
    simpa [hcell] using hz_T j hj

end KPlane
