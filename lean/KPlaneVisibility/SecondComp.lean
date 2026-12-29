-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs
public import KPlaneVisibility.FibMeas
public import KPlaneVisibility.PairAvg
public import KPlaneVisibility.RatioPairing

/-!
# The second comparison (9.3)

The conditional averages in the quotient against the single tests.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {j l : ℕ} {Θ : Type} [MeasurableSpace Θ] {F : Fib j l Θ}
  {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {K : Set (Z 3 2)} {d b C : ℝ}

/-! ### Polynomial exceptions and real arithmetic -/

private lemma polyExc_mono {P Q : ℕ → ℝ≥0∞} (h : ∀ i, P i ≤ Q i) (hQ : PolyExc Q) :
    PolyExc P := by
  rcases hQ with ⟨κ, C₀, hκ, hbound⟩
  exact ⟨κ, C₀, hκ, fun i ↦ (h i).trans (hbound i)⟩

private lemma polyExc_add {P Q : ℕ → ℝ≥0∞} (hP : PolyExc P) (hQ : PolyExc Q) :
    PolyExc fun i ↦ P i + Q i := by
  rcases hP with ⟨κ₁, C₁, hκ₁, h1⟩
  rcases hQ with ⟨κ₂, C₂, hκ₂, h2⟩
  refine ⟨min κ₁ κ₂, max C₁ 0 + max C₂ 0, lt_min hκ₁ hκ₂, fun i ↦ ?_⟩
  have hle1 : (2 : ℝ) ^ (-(i : ℝ) * κ₁) ≤ (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [min_le_left κ₁ κ₂])
  have hle2 : (2 : ℝ) ^ (-(i : ℝ) * κ₂) ≤ (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [min_le_right κ₁ κ₂])
  calc
    P i + Q i ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(i : ℝ) * κ₁)) +
        ENNReal.ofReal (C₂ * (2 : ℝ) ^ (-(i : ℝ) * κ₂)) := add_le_add (h1 i) (h2 i)
    _ ≤ ENNReal.ofReal (max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂)) +
        ENNReal.ofReal (max C₂ 0 * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂)) := by
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
      · calc
          C₁ * (2 : ℝ) ^ (-(i : ℝ) * κ₁) ≤ max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ₁) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂) :=
            mul_le_mul_of_nonneg_left hle1 (le_max_right _ _)
      · calc
          C₂ * (2 : ℝ) ^ (-(i : ℝ) * κ₂) ≤ max C₂ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ₂) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ max C₂ 0 * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂) :=
            mul_le_mul_of_nonneg_left hle2 (le_max_right _ _)
    _ = ENNReal.ofReal ((max C₁ 0 + max C₂ 0) * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

private lemma polyExc_of_eventually {P : ℕ → ℝ≥0∞} {M κ C₀ : ℝ} {i₀ : ℕ}
    (hM : 0 ≤ M) (hbd : ∀ i, P i ≤ ENNReal.ofReal M) (hκ : 0 < κ)
    (h : ∀ i, i₀ ≤ i → P i ≤ ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-(i : ℝ) * κ))) :
    PolyExc P := by
  refine ⟨κ, max C₀ (M * (2 : ℝ) ^ ((i₀ : ℝ) * κ)), hκ, fun i ↦ ?_⟩
  by_cases hi : i₀ ≤ i
  · exact (h i hi).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hilt : (i : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast le_of_not_ge hi
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((i₀ : ℝ) * κ) * (2 : ℝ) ^ (-(i : ℝ) * κ) := by
      rw [← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by nlinarith)
    refine (hbd i).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      M = M * 1 := (mul_one M).symm
      _ ≤ M * ((2 : ℝ) ^ ((i₀ : ℝ) * κ) * (2 : ℝ) ^ (-(i : ℝ) * κ)) :=
        mul_le_mul_of_nonneg_left hpow hM
      _ = (M * (2 : ℝ) ^ ((i₀ : ℝ) * κ)) * (2 : ℝ) ^ (-(i : ℝ) * κ) := by ring
      _ ≤ max C₀ (M * (2 : ℝ) ^ ((i₀ : ℝ) * κ)) * (2 : ℝ) ^ (-(i : ℝ) * κ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma sq_mul_two_rpow_le {c : ℝ} (hc : 0 < c) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ i : ℕ, (i : ℝ) ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * c) ≤ C₀ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let α : ℝ := c * Real.log 2 / 2
  have hα : 0 < α := by positivity
  refine ⟨α⁻¹ ^ 2, by positivity, fun i ↦ ?_⟩
  let t : ℝ := (i : ℝ) * α
  have ht0 : 0 ≤ t := by positivity
  have htle : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hsq : t ^ 2 ≤ Real.exp (2 * t) := by
    calc
      t ^ 2 ≤ (Real.exp t) ^ 2 := by nlinarith
      _ = Real.exp t * Real.exp t := sq _
      _ = Real.exp (t + t) := (Real.exp_add t t).symm
      _ = Real.exp (2 * t) := by ring_nf
  have hexp : Real.exp (2 * t) = (2 : ℝ) ^ ((i : ℝ) * c) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp [t, α]
    ring
  have hprod : t ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * c) ≤ 1 := by
    calc
      t ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * c)
          ≤ (2 : ℝ) ^ ((i : ℝ) * c) * (2 : ℝ) ^ (-(i : ℝ) * c) :=
        mul_le_mul_of_nonneg_right (hexp ▸ hsq) (by positivity)
      _ = (2 : ℝ) ^ ((i : ℝ) * c + -(i : ℝ) * c) := (Real.rpow_add (by norm_num) _ _).symm
      _ = 1 := by simp
  have ht2 : (i : ℝ) ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * c) =
      α⁻¹ ^ 2 * (t ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * c)) := by
    dsimp [t]
    field_simp [ne_of_gt hα]
  rw [ht2]
  nlinarith [sq_nonneg α⁻¹]

private lemma sqrt_two_rpow (x : ℝ) : √((2 : ℝ) ^ x) = (2 : ℝ) ^ (x / 2) := by
  have h : (2 : ℝ) ^ x = ((2 : ℝ) ^ (x / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [h, Real.sqrt_sq (by positivity)]

private lemma inv_two_pow_rpow_sc (n : ℕ) (x : ℝ) :
    ((2 : ℝ)⁻¹ ^ n) ^ x = (2 : ℝ) ^ (-(n : ℝ) * x) := by
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
    ← Real.rpow_mul (by norm_num)]

private lemma inv_four_pow_eq (i : ℕ) : (4 : ℝ)⁻¹ ^ i = (2 : ℝ) ^ (-(i : ℝ) * 2) := by
  have h4 : (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private lemma exists_dyadic_bracket_sc {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) < r ∧ r ≤ (2 : ℝ)⁻¹ ^ m := by
  classical
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) < r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) n]
  let m := Nat.find hex
  refine ⟨m, Nat.find_spec hex, ?_⟩
  cases hm : m with
  | zero =>
    simp [le_of_lt hr1]
  | succ k =>
    have hmin := Nat.find_min hex (show k < m by omega)
    exact le_of_not_gt hmin

private lemma exists_layer_of_pos_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ n' : ℕ, (2 : ℝ) ^ (-(n' : ℝ) - 1) < x ∧ x ≤ (2 : ℝ) ^ (-(n' : ℝ)) := by
  classical
  have hex : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℝ) - 1) < x := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    have h1 : (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  let n' := Nat.find hex
  refine ⟨n', Nat.find_spec hex, ?_⟩
  cases hn : n' with
  | zero =>
    simpa using hx1
  | succ k =>
    have hmin := Nat.find_min hex (show k < n' by omega)
    have hle : x ≤ (2 : ℝ) ^ (-(k : ℝ) - 1) := le_of_not_gt hmin
    have hcast : -((k + 1 : ℕ) : ℝ) = -(k : ℝ) - 1 := by push_cast; ring
    rw [hcast]
    exact hle

/-! ### Continuity, boxes, dyadic cubes and squares -/

private lemma continuous_PA_prod {k m : ℕ} :
    Continuous (fun p : Mat k m × Z k m ↦ PA p.1 p.2) := by
  let L : (Fin m → Fin k → ℝ) →ₗ[ℝ] (E k →L[ℝ] E m) :=
    { toFun := fun A ↦ (Matrix.toEuclideanLin (Matrix.of A)).toContinuousLinearMap
      map_add' := fun A B ↦ by
        ext x
        simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        ext x
        simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] }
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have h1 : Continuous (fun p : (Fin m → Fin k → ℝ) × Z k m ↦ L p.1 p.2.1) :=
    (hL.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)
  exact (continuous_snd.comp continuous_snd).sub h1

private lemma continuous_PA_single {k m : ℕ} (A : Mat k m) : Continuous (PA A) :=
  continuous_PA_prod.comp (continuous_const.prodMk continuous_id)

private lemma continuous_quo (hF : IsFib F) (θ : Θ) : Continuous (F.quo θ) := by
  rcases hF.reg_equiv with ⟨e, he⟩
  have h : F.quo θ = fun z ↦ (glue l 2).symm (PA (F.mat θ) (e z)) := by
    funext z
    have hz : e z = F.reg z := congr_fun he z
    rw [hz, hF.PA_mat θ z]
    exact ((glue l 2).symm_apply_apply _).symm
  rw [h]
  exact (glue l 2).symm.continuous.comp ((continuous_PA_single (F.mat θ)).comp e.continuous)

private lemma box_eq_pi (k m : ℕ) (b : ℝ) :
    (box k m b : Set (Fin m → Fin k → ℝ)) =
      Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-b) b)) := by
  ext A
  exact ⟨fun h i _ j _ ↦ abs_le.mp (h i j),
    fun h i j ↦ abs_le.mpr (h i (Set.mem_univ i) j (Set.mem_univ j))⟩

private lemma isCompact_box (k m : ℕ) (b : ℝ) : IsCompact (box k m b) := by
  change IsCompact (box k m b : Set (Fin m → Fin k → ℝ))
  rw [box_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma measurableSet_box (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) :=
  (isCompact_box k m b).isClosed.measurableSet

private lemma volume_box_eq (k m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (volume : Measure (Mat k m)) (box k m b) = ENNReal.ofReal ((2 * b) ^ (k * m)) := by
  change (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ))
    (box k m b : Set (Fin m → Fin k → ℝ)) = _
  rw [box_eq_pi, Measure.pi_pi]
  simp_rw [Measure.pi_pi, Real.volume_Icc]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_neg_eq_add, ← two_mul]
  rw [← ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * b),
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ (2 * b) ^ k), ← pow_mul]

private lemma measurableSet_cube_sc {k m : ℕ} (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube (k := k) (m := m) i q) := by
  have h : cube (k := k) (m := m) i q =
      (⋂ a : Fin k, (fun z : Z k m ↦ (2 : ℝ) ^ i * z.1 a) ⁻¹'
        Set.Ico (q.1 a : ℝ) ((q.1 a : ℝ) + 1)) ∩
      (⋂ a : Fin m, (fun z : Z k m ↦ (2 : ℝ) ^ i * z.2 a) ⁻¹'
        Set.Ico (q.2 a : ℝ) ((q.2 a : ℝ) + 1)) := by
    ext z
    simp [cube, cell, Prod.ext_iff, funext_iff, Int.floor_eq_iff]
  rw [h]
  refine (MeasurableSet.iInter fun a ↦ ?_).inter (MeasurableSet.iInter fun a ↦ ?_)
  · exact measurableSet_Ico.preimage
      (continuous_const.mul ((EuclideanSpace.proj a).continuous.comp continuous_fst)).measurable
  · exact measurableSet_Ico.preimage
      (continuous_const.mul ((EuclideanSpace.proj a).continuous.comp continuous_snd)).measurable

private lemma measurable_cm_fixed {k m : ℕ} (i : ℕ) (ν : Measure (Z k m)) :
    Measurable (cm i ν) := by
  intro s _
  have h : cm i ν ⁻¹' s = ⋃ q ∈ {q | ν.real (cube i q) ∈ s}, cube (k := k) (m := m) i q := by
    ext z; simp [cm, cube]
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun q _ ↦ measurableSet_cube_sc i q

/-- The dyadic square index at level `i` in `ℝ²`. -/
private noncomputable def c2 (i : ℕ) (y : E 2) : Fin 2 → ℤ :=
  fun a ↦ ⌊(2 : ℝ) ^ i * y a⌋

/-- The dyadic square at level `i` with index `q` in `ℝ²`. -/
private def sq2 (i : ℕ) (q : Fin 2 → ℤ) : Set (E 2) :=
  {y | c2 i y = q}

private lemma measurableSet_sq2 (i : ℕ) (q : Fin 2 → ℤ) : MeasurableSet (sq2 i q) := by
  have h : sq2 i q =
      ⋂ a : Fin 2, (fun y : E 2 ↦ (2 : ℝ) ^ i * y a) ⁻¹'
        Set.Ico (q a : ℝ) ((q a : ℝ) + 1) := by
    ext y
    simp [sq2, c2, funext_iff, Int.floor_eq_iff]
  rw [h]
  exact MeasurableSet.iInter fun a ↦
    measurableSet_Ico.preimage (continuous_const.mul (EuclideanSpace.proj a).continuous).measurable

private lemma sq2_subset_closedBall_two (i : ℕ) (w : E 2) :
    sq2 i (c2 i w) ⊆ Metric.closedBall w (2 * (2 : ℝ)⁻¹ ^ i) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  have hcoord : ∀ a : Fin 2, ‖(x - w) a‖ ≤ (2 : ℝ)⁻¹ ^ i := by
    intro a
    have hfl : ⌊(2 : ℝ) ^ i * x a⌋ = ⌊(2 : ℝ) ^ i * w a⌋ := congr_fun hx a
    have h1 := Int.floor_le ((2 : ℝ) ^ i * x a)
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ i * x a)
    have h3 := Int.floor_le ((2 : ℝ) ^ i * w a)
    have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ i * w a)
    rw [hfl] at h1 h2
    have habs : |(2 : ℝ) ^ i * (x a - w a)| ≤ 1 := by
      rw [mul_sub, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)] at habs
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    have hinv : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) i]
  have hsum : ∑ a : Fin 2, ‖(x - w) a‖ ^ 2 ≤ (2 * (2 : ℝ)⁻¹ ^ i) ^ 2 := by
    calc
      ∑ a : Fin 2, ‖(x - w) a‖ ^ 2 ≤ ∑ _a : Fin 2, ((2 : ℝ)⁻¹ ^ i) ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ by
          have := hcoord a
          nlinarith [norm_nonneg ((x - w) a)]
      _ = 2 * ((2 : ℝ)⁻¹ ^ i) ^ 2 := by simp
      _ ≤ (2 * (2 : ℝ)⁻¹ ^ i) ^ 2 := by nlinarith [sq_nonneg ((2 : ℝ)⁻¹ ^ i)]
  calc
    √(∑ a : Fin 2, ‖(x - w) a‖ ^ 2) ≤ √((2 * (2 : ℝ)⁻¹ ^ i) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * (2 : ℝ)⁻¹ ^ i := Real.sqrt_sq (by positivity)

private lemma sq2_subset_closedBall_four (i : ℕ) (w : E 2) :
    sq2 i (c2 i w) ⊆ Metric.closedBall w (4 * (2 : ℝ)⁻¹ ^ i) :=
  (sq2_subset_closedBall_two i w).trans
    (Metric.closedBall_subset_closedBall (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) i]))

private lemma sq2_cover_closedBall {m i : ℕ} (hmi : m ≤ i) (p : E 2) :
    ∃ P : Finset (Fin 2 → ℤ), P.card ≤ 9 * 2 ^ (2 * (i - m)) ∧
      Metric.closedBall p ((2 : ℝ)⁻¹ ^ m) ⊆ ⋃ q ∈ P, sq2 i q := by
  let N : ℕ := 2 ^ (i - m)
  let P : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun a : Fin 2 ↦
      Finset.Icc (⌊(2 : ℝ) ^ i * p a⌋ - (N : ℤ)) (⌊(2 : ℝ) ^ i * p a⌋ + (N : ℤ))
  refine ⟨P, ?_, ?_⟩
  · have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
    have hcard : P.card = ∏ a : Fin 2,
        (Finset.Icc (⌊(2 : ℝ) ^ i * p a⌋ - (N : ℤ)) (⌊(2 : ℝ) ^ i * p a⌋ + (N : ℤ))).card :=
      Fintype.card_piFinset _
    rw [hcard]
    have hfac : ∀ a : Fin 2,
        (Finset.Icc (⌊(2 : ℝ) ^ i * p a⌋ - (N : ℤ)) (⌊(2 : ℝ) ^ i * p a⌋ + (N : ℤ))).card ≤
          3 * N := by
      intro a
      rw [Int.card_Icc]
      omega
    calc
      ∏ a : Fin 2,
          (Finset.Icc (⌊(2 : ℝ) ^ i * p a⌋ - (N : ℤ)) (⌊(2 : ℝ) ^ i * p a⌋ + (N : ℤ))).card
          ≤ ∏ _a : Fin 2, (3 * N) := Finset.prod_le_prod' fun a _ ↦ hfac a
      _ = (3 * N) ^ 2 := by simp
      _ = 9 * 2 ^ (2 * (i - m)) := by
        dsimp [N]
        rw [mul_pow, ← pow_mul, mul_comm (i - m) 2]
        ring
  · intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    refine Set.mem_iUnion₂.mpr ⟨c2 i x, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro a
    rw [Finset.mem_Icc]
    have hcoord : |x a - p a| ≤ (2 : ℝ)⁻¹ ^ m := by
      have h1 : ‖(x - p) a‖ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) a
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans hx
    have hpow : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ m = (N : ℝ) := by
      dsimp [N]
      have hi : i = (i - m) + m := by omega
      conv_lhs => rw [hi, pow_add, mul_assoc, ← mul_pow]
      norm_num
    have hmul : |(2 : ℝ) ^ i * x a - (2 : ℝ) ^ i * p a| ≤ (N : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)]
      calc
        (2 : ℝ) ^ i * |x a - p a| ≤ (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ m :=
          mul_le_mul_of_nonneg_left hcoord (by positivity)
        _ = (N : ℝ) := hpow
    rw [abs_sub_le_iff] at hmul
    constructor
    · have : ⌊(2 : ℝ) ^ i * p a - ((N : ℤ) : ℝ)⌋ ≤ ⌊(2 : ℝ) ^ i * x a⌋ :=
        Int.floor_mono (by push_cast; linarith)
      rwa [Int.floor_sub_intCast] at this
    · have : ⌊(2 : ℝ) ^ i * x a⌋ ≤ ⌊(2 : ℝ) ^ i * p a + ((N : ℤ) : ℝ)⌋ :=
        Int.floor_mono (by push_cast; linarith)
      rwa [Int.floor_add_intCast] at this

private lemma cube_cover_closedBall (hl : l ≤ 2) (m : ℕ) (y : Z l 2) :
    ∃ P : Finset ((Fin l → ℤ) × (Fin 2 → ℤ)), P.card ≤ 81 ∧
      Metric.closedBall y ((2 : ℝ)⁻¹ ^ m) ⊆ ⋃ q ∈ P, cube m q := by
  let P₁ : Finset (Fin l → ℤ) :=
    Fintype.piFinset fun a : Fin l ↦
      Finset.Icc (⌊(2 : ℝ) ^ m * y.1 a⌋ - 1) (⌊(2 : ℝ) ^ m * y.1 a⌋ + 1)
  let P₂ : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun a : Fin 2 ↦
      Finset.Icc (⌊(2 : ℝ) ^ m * y.2 a⌋ - 1) (⌊(2 : ℝ) ^ m * y.2 a⌋ + 1)
  refine ⟨P₁ ×ˢ P₂, ?_, ?_⟩
  · have hc1 : P₁.card = 3 ^ l := by
      rw [Fintype.card_piFinset]
      have : ∀ a : Fin l,
          (Finset.Icc (⌊(2 : ℝ) ^ m * y.1 a⌋ - 1) (⌊(2 : ℝ) ^ m * y.1 a⌋ + 1)).card = 3 := by
        intro a; rw [Int.card_Icc]; omega
      simp [this]
    have hc2 : P₂.card = 3 ^ 2 := by
      rw [Fintype.card_piFinset]
      have : ∀ a : Fin 2,
          (Finset.Icc (⌊(2 : ℝ) ^ m * y.2 a⌋ - 1) (⌊(2 : ℝ) ^ m * y.2 a⌋ + 1)).card = 3 := by
        intro a; rw [Int.card_Icc]; omega
      simp [this]
    rw [Finset.card_product, hc1, hc2, ← pow_add]
    calc
      3 ^ (l + 2) ≤ 3 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 81 := by norm_num
  · intro x hx
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hx
    refine Set.mem_iUnion₂.mpr ⟨cell m x, ?_, rfl⟩
    rw [Finset.mem_product]
    have hpow : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by rw [← mul_pow]; norm_num
    constructor
    · rw [Fintype.mem_piFinset]
      intro a
      rw [Finset.mem_Icc]
      have hcoord : |x.1 a - y.1 a| ≤ (2 : ℝ)⁻¹ ^ m := by
        have h1 : ‖(x.1 - y.1) a‖ ≤ ‖x.1 - y.1‖ := PiLp.norm_apply_le (x.1 - y.1) a
        rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
        exact h1.trans hx.1
      have hmul : |(2 : ℝ) ^ m * x.1 a - (2 : ℝ) ^ m * y.1 a| ≤ 1 := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
      rw [abs_sub_le_iff] at hmul
      constructor
      · have : ⌊(2 : ℝ) ^ m * y.1 a - ((1 : ℤ) : ℝ)⌋ ≤ ⌊(2 : ℝ) ^ m * x.1 a⌋ :=
          Int.floor_mono (by push_cast; linarith)
        rwa [Int.floor_sub_intCast] at this
      · have : ⌊(2 : ℝ) ^ m * x.1 a⌋ ≤ ⌊(2 : ℝ) ^ m * y.1 a + ((1 : ℤ) : ℝ)⌋ :=
          Int.floor_mono (by push_cast; linarith)
        rwa [Int.floor_add_intCast] at this
    · rw [Fintype.mem_piFinset]
      intro a
      rw [Finset.mem_Icc]
      have hcoord : |x.2 a - y.2 a| ≤ (2 : ℝ)⁻¹ ^ m := by
        have h1 : ‖(x.2 - y.2) a‖ ≤ ‖x.2 - y.2‖ := PiLp.norm_apply_le (x.2 - y.2) a
        rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
        exact h1.trans hx.2
      have hmul : |(2 : ℝ) ^ m * x.2 a - (2 : ℝ) ^ m * y.2 a| ≤ 1 := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
      rw [abs_sub_le_iff] at hmul
      constructor
      · have : ⌊(2 : ℝ) ^ m * y.2 a - ((1 : ℤ) : ℝ)⌋ ≤ ⌊(2 : ℝ) ^ m * x.2 a⌋ :=
          Int.floor_mono (by push_cast; linarith)
        rwa [Int.floor_sub_intCast] at this
      · have : ⌊(2 : ℝ) ^ m * x.2 a⌋ ≤ ⌊(2 : ℝ) ^ m * y.2 a + ((1 : ℤ) : ℝ)⌋ :=
          Int.floor_mono (by push_cast; linarith)
        rwa [Int.floor_add_intCast] at this

/-! ### Kernel measurability and restriction to bounded directions -/

private lemma measurable_comp_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : β → γ} {f : α → β} (hg : Measurable g) (hf : Measurable f) :
    Measurable fun x ↦ g (f x) :=
  hg.comp hf

private lemma measurable_comp_mk_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : α × β → γ} (hg : Measurable g) (a : α) :
    Measurable fun b : β ↦ g (a, b) := by
  have hmk : Measurable fun b : β ↦ (a, b) := measurable_const.prodMk measurable_id
  exact hg.comp hmk

private lemma measurable_comp_prod {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {g : β × γ → δ} (hg : Measurable g)
    {f₁ : α → β} {f₂ : α → γ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable fun x : α ↦ g (f₁ x, f₂ x) :=
  hg.comp (hf₁.prodMk hf₂)

private lemma measurableSet_and {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x ∧ Q x} :=
  hP.inter hQ

private lemma measurableSet_preimage_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {s : Set β} (hs : MeasurableSet s) (hf : Measurable f) :
    MeasurableSet {x | f x ∈ s} :=
  hs.preimage hf

private lemma prob_eq_out_pred (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    {P : Θ × Z l 2 → Prop} (hP : MeasurableSet {r : Θ × Z l 2 | P r}) :
    F.prob σ (fun θ _ z ↦ P (θ, F.quo θ z)) =
      ∫⁻ θ, F.out σ θ {y | P (θ, y)} ∂F.dir := by
  have hev : MeasurableSet {r : Θ × Z 3 2 | P (r.1, F.quo r.1 r.2)} :=
    hP.preimage (measurable_fst.prodMk hF.quo_meas)
  rw [prob_eq_fib hF hσ (Ev := fun θ z ↦ P (θ, F.quo θ z)) hev]
  congr 1; funext θ
  have hmk : Measurable fun y : Z l 2 ↦ (θ, y) := measurable_const.prodMk measurable_id
  have hsθ : MeasurableSet {y | P (θ, y)} := hP.preimage hmk
  exact (Measure.map_apply (continuous_quo hF θ).measurable hsθ).symm

private lemma measurable_sigma_join_set (hF : IsFib F)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : ∀ A, σ A univ ≤ 1)
    {s : Set ((Θ × Mat l 2) × Z 3 2)} (hs : MeasurableSet s) :
    Measurable fun p : Θ × Mat l 2 ↦ σ (F.join p.1 p.2) {z | (p, z) ∈ s} := by
  let κ : ProbabilityTheory.Kernel (Θ × Mat l 2) (Z 3 2) :=
    ⟨fun p ↦ σ (F.join p.1 p.2), σ.measurable.comp hF.join_meas⟩
  haveI : ProbabilityTheory.IsFiniteKernel κ :=
    ⟨⟨1, ENNReal.one_lt_top, fun p ↦ by simpa [κ] using hσ (F.join p.1 p.2)⟩⟩
  exact κ.measurable_kernel_prodMk_left hs

/-- Good directions whose matrix lies in `box j (l + 2) 4`. -/
private def Theta0 (F : Fib j l Θ) : Set Θ :=
  {θ | θ ∈ F.good ∧ F.mat θ ∈ box j (l + 2) 4}

private lemma measurableSet_Theta0 (hF : IsFib F) : MeasurableSet (Theta0 F) :=
  hF.good_meas.inter ((measurableSet_box j (l + 2) 4).preimage hF.mat_meas)

private lemma dir_Theta0_le (hF : IsFib F) : F.dir (Theta0 F) ≤ ENNReal.ofReal ((8 : ℝ) ^ 7) := by
  have hsub : Theta0 F ⊆ F.mat ⁻¹' box j (l + 2) 4 := fun _ h ↦ h.2
  have hmeas : MeasurableSet (box j (l + 2) 4) := measurableSet_box j (l + 2) 4
  have hind : Measurable ((box j (l + 2) 4).indicator (1 : Mat j (l + 2) → ℝ≥0∞)) :=
    measurable_const.indicator hmeas
  calc
    F.dir (Theta0 F) ≤ F.dir (F.mat ⁻¹' box j (l + 2) 4) := measure_mono hsub
    _ = ∫⁻ θ, (box j (l + 2) 4).indicator 1 (F.mat θ) ∂F.dir := by
      have heq : (fun θ ↦ (box j (l + 2) 4).indicator (1 : Mat j (l + 2) → ℝ≥0∞) (F.mat θ)) =
          (F.mat ⁻¹' box j (l + 2) 4).indicator 1 := by
        funext θ
        by_cases hθ : F.mat θ ∈ box j (l + 2) 4 <;> simp [hθ]
      rw [heq, lintegral_indicator_one (hmeas.preimage hF.mat_meas)]
    _ ≤ 8 * ∫⁻ M, (box j (l + 2) 4).indicator 1 M := hF.mat_le _ hind
    _ = 8 * (volume : Measure (Mat j (l + 2))) (box j (l + 2) 4) := by
      rw [lintegral_indicator_one hmeas]
    _ = ENNReal.ofReal 8 * ENNReal.ofReal ((8 : ℝ) ^ (j * (l + 2))) := by
      rw [volume_box_eq j (l + 2) (by norm_num)]
      norm_num
    _ = ENNReal.ofReal ((8 : ℝ) ^ (j * (l + 2) + 1)) := by
      rw [← ENNReal.ofReal_mul (by norm_num), pow_succ']
    _ ≤ ENNReal.ofReal ((8 : ℝ) ^ 7) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hdim : j * (l + 2) + 1 ≤ 7 := by
        have := hF.dims
        rcases show j = 1 ∨ j = 2 by omega with rfl | rfl <;> omega
      exact pow_le_pow_right₀ (by norm_num) hdim

private lemma prob_eq_Theta0_box (hF : IsFib F) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (Ev : Θ → Mat l 2 → Z 3 2 → Prop) :
    F.prob σ Ev =
      ∫⁻ θ in Theta0 F, (∫⁻ B in box l 2 1, σ (F.join θ B) {z | Ev θ B z}) ∂F.dir := by
  unfold Fib.prob
  have hae : (fun θ ↦ ∫⁻ B : Mat l 2, σ (F.join θ B) {z | Ev θ B z}) =ᵐ[F.dir]
      (Theta0 F).indicator (fun θ ↦ ∫⁻ B in box l 2 1, σ (F.join θ B) {z | Ev θ B z}) := by
    have hgood : ∀ᵐ θ ∂F.dir, θ ∈ F.good := ae_iff.mpr hF.dir_good
    filter_upwards [hgood] with θ hθ
    by_cases hmat : F.mat θ ∈ box j (l + 2) 4
    · have hθ0 : θ ∈ Theta0 F := ⟨hθ, hmat⟩
      rw [Set.indicator_of_mem hθ0]
      have hB : (fun B : Mat l 2 ↦ σ (F.join θ B) {z | Ev θ B z}) =
          (box l 2 1).indicator (fun B : Mat l 2 ↦ σ (F.join θ B) {z | Ev θ B z}) := by
        funext B
        by_cases hBb : B ∈ box l 2 1
        · simp [hBb]
        · have hnot : F.join θ B ∉ box 3 2 1 := fun hmem ↦ hBb (hF.bounded θ hθ B hmem).2
          simp [hBb, h0 _ hnot]
      conv_lhs => rw [hB]
      exact lintegral_indicator (measurableSet_box l 2 1) _
    · have hθ0 : θ ∉ Theta0 F := fun h ↦ hmat h.2
      rw [Set.indicator_of_notMem hθ0]
      have hzero : ∀ B : Mat l 2, σ (F.join θ B) {z | Ev θ B z} = 0 := by
        intro B
        have hnot : F.join θ B ∉ box 3 2 1 := fun hmem ↦ hmat (hF.bounded θ hθ B hmem).1
        simp [h0 _ hnot]
      simp [hzero]
  rw [lintegral_congr_ae hae, lintegral_indicator (measurableSet_Theta0 hF)]

private lemma volume_box_l2_le (hF : IsFib F) :
    (volume : Measure (Mat l 2)) (box l 2 1) ≤ ENNReal.ofReal 16 := by
  rw [volume_box_eq l 2 (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hl2 : l * 2 ≤ 4 := by have := hF.dims; omega
  calc
    (2 * 1 : ℝ) ^ (l * 2) = (2 : ℝ) ^ (l * 2) := by norm_num
    _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hl2
    _ = 16 := by norm_num

private lemma prob_le_const (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (Ev : Θ → Mat l 2 → Z 3 2 → Prop) :
    F.prob σ Ev ≤ ENNReal.ofReal ((8 : ℝ) ^ 7 * 16) := by
  rw [prob_eq_Theta0_box hF h0]
  calc
    ∫⁻ θ in Theta0 F, (∫⁻ B in box l 2 1, σ (F.join θ B) {z | Ev θ B z}) ∂F.dir
        ≤ ∫⁻ _θ in Theta0 F, (∫⁻ _B in box l 2 1, (1 : ℝ≥0∞)) ∂F.dir :=
      lintegral_mono fun θ ↦ lintegral_mono fun B ↦ (measure_mono (subset_univ _)).trans (hσ _)
    _ = (volume : Measure (Mat l 2)) (box l 2 1) * F.dir (Theta0 F) := by
      simp [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal 16 * ENNReal.ofReal ((8 : ℝ) ^ 7) :=
      mul_le_mul' (volume_box_l2_le hF) (dir_Theta0_le hF)
    _ = ENNReal.ofReal ((8 : ℝ) ^ 7 * 16) := by
      rw [← ENNReal.ofReal_mul (by norm_num), mul_comm]

private lemma out_univ_le_good (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) {θ : Θ} (hθ : θ ∈ F.good) :
    F.out σ θ univ ≤ ENNReal.ofReal 16 := by
  rw [Fib.out, Measure.map_apply (continuous_quo hF θ).measurable MeasurableSet.univ,
    Set.preimage_univ]
  have h16 := (fib_univ_le hF hσ h0 hθ).1
  simpa using h16

private lemma out_compl_image_K (hF : IsFib F) (hD : FiveData K σ d b C) (θ : Θ) :
    F.out σ θ (F.quo θ '' K)ᶜ = 0 := by
  have hK' : MeasurableSet (F.quo θ '' K) := (hD.compact.image (continuous_quo hF θ)).isClosed.measurableSet
  rw [Fib.out, Measure.map_apply (continuous_quo hF θ).measurable hK'.compl]
  have hsub : F.quo θ ⁻¹' (F.quo θ '' K)ᶜ ⊆ Kᶜ := fun z hz hzk ↦ hz ⟨z, hzk, rfl⟩
  refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
  have hmeas : AEMeasurable (fun B ↦ σ (F.join θ B)) volume :=
    (σ.measurable.comp (hF.join_cont θ).measurable).aemeasurable
  rw [Fib.fib, Measure.bind_apply hD.compact.isClosed.measurableSet.compl hmeas]
  have hzero : ∀ B : Mat l 2, σ (F.join θ B) Kᶜ = 0 := by
    intro B
    rcases hD.test.carrier (F.join θ B) with ⟨G, _, hGs, hG0⟩
    have hKG : Kᶜ ⊆ Gᶜ := fun z hzk hzG ↦ hzk (hGs hzG).1
    exact le_antisymm ((measure_mono hKG).trans hG0.le) zero_le
  simp [hzero]

/-! ### Step 1: Truncated source `ρ'` -/

/-- Points whose quotient cubes at all scales `m ≥ δ i` have mass at most `2^{-mp}`. -/
private def retSet (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (δ p : ℝ) (i : ℕ) (θ : Θ) : Set (Z l 2) :=
  {y | ∀ m : ℕ, ⌈δ * (i : ℝ)⌉₊ ≤ m → cm m (F.out σ θ) y ≤ (2 : ℝ) ^ (-(m : ℝ) * p)}

/-- The truncated source measure `ρ'`. -/
private noncomputable def rhoPrime (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (δ p : ℝ) (i : ℕ) (θ : Θ) : Measure (Z l 2) :=
  (F.out σ θ).restrict (retSet F σ δ p i θ)

private lemma measurableSet_retSet_prod (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (δ p : ℝ) (i : ℕ) :
    MeasurableSet {q : Θ × Z l 2 | q.2 ∈ retSet F σ δ p i q.1} := by
  have h : {q : Θ × Z l 2 | q.2 ∈ retSet F σ δ p i q.1} =
      ⋂ m : ℕ, ⋂ (_ : ⌈δ * (i : ℝ)⌉₊ ≤ m),
        {q : Θ × Z l 2 | cm m (F.out σ q.1) q.2 ≤ (2 : ℝ) ^ (-(m : ℝ) * p)} := by
    ext q; simp [retSet]
  rw [h]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (measurable_cm_out hF hσ h0 m) measurable_const

private lemma measurableSet_retSet (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (δ p : ℝ) (i : ℕ) (θ : Θ) :
    MeasurableSet (retSet F σ δ p i θ) :=
  (measurableSet_retSet_prod hF hσ h0 δ p i).preimage (measurable_const.prodMk measurable_id)

private lemma measurable_out_set_prod (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    {s : Set (Θ × Z l 2)} (hs : MeasurableSet s) :
    Measurable fun θ ↦ F.out σ θ {y | (θ, y) ∈ s} := by
  have heq : (fun θ ↦ F.out σ θ {y | (θ, y) ∈ s}) =
      fun θ ↦ ∫⁻ B : Mat l 2, σ (F.join θ B) {z | (θ, F.quo θ z) ∈ s} := by
    funext θ
    have hsθ : MeasurableSet {y | (θ, y) ∈ s} := hs.preimage (measurable_const.prodMk measurable_id)
    rw [Fib.out, Measure.map_apply (continuous_quo hF θ).measurable hsθ]
    have hpre : MeasurableSet (F.quo θ ⁻¹' {y | (θ, y) ∈ s}) :=
      hsθ.preimage (continuous_quo hF θ).measurable
    have hmeas : AEMeasurable (fun B ↦ σ (F.join θ B)) volume :=
      (σ.measurable.comp (hF.join_cont θ).measurable).aemeasurable
    rw [Fib.fib, Measure.bind_apply hpre hmeas]
    rfl
  rw [heq]
  have hs' : MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | (p.1.1, F.quo p.1.1 p.2) ∈ s} :=
    hs.preimage ((measurable_fst.comp measurable_fst).prodMk
      (hF.quo_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  exact (measurable_sigma_join_set hF hσ hs').lintegral_prod_right'

private lemma measurable_ennreal_tsum {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ ∑' i, f i x) := by
  classical
  have hfin : ∀ s : Finset ι, Measurable (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using measurable_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact Measurable.iSup hfin

private lemma ennreal_tsum_fin2 (u : Fin 2 → ℝ≥0∞) :
    ∑' i : Fin 2, u i = u 0 + u 1 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  have hle : (⨆ t : Finset (Fin 2), ∑ i ∈ t, u i) ≤ ∑ i ∈ (Finset.univ : Finset (Fin 2)), u i := by
    refine iSup_le fun t ↦ ?_
    calc
      ∑ i ∈ t, u i = ∑ i ∈ (Finset.univ : Finset (Fin 2)), (if i ∈ t then u i else 0) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin 2)), u i := Finset.sum_le_sum fun i _ ↦ by
        split_ifs
        · exact le_rfl
        · exact zero_le
  have hge : ∑ i ∈ (Finset.univ : Finset (Fin 2)), u i ≤ ⨆ t : Finset (Fin 2), ∑ i ∈ t, u i :=
    le_iSup (fun t : Finset (Fin 2) ↦ ∑ i ∈ t, u i) Finset.univ
  have heq : (⨆ t : Finset (Fin 2), ∑ i ∈ t, u i) = ∑ i : Fin 2, u i := le_antisymm hle hge
  rw [heq, Fin.sum_univ_two]

private lemma lintegral_add_meas {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ a, (f a + g a) ∂μ = ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ := by
  let h : Fin 2 → α → ℝ≥0∞ := fun i a ↦ if i = 0 then f a else g a
  have hsum : ∀ a, f a + g a = ∑' i : Fin 2, h i a := fun a ↦ by
    rw [ennreal_tsum_fin2]
    simp [h]
  simp_rw [hsum]
  rw [lintegral_tsum fun i ↦ by
    by_cases hi : i = 0
    · simpa [h, hi] using hf.aemeasurable
    · simpa [h, hi] using hg.aemeasurable]
  rw [ennreal_tsum_fin2]
  simp [h]

private lemma measurable_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {f : ι → α → ℝ≥0∞} :
    (∀ i ∈ s, Measurable (f i)) → Measurable fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simpa using measurable_const
  | insert i s hi ih =>
    intro hf
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert i s hi ih =>
    intro hf
    have hf_i : Measurable (f i) := hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, Measurable (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_meas hf_i (measurable_finset_sum s hf_s), ih hf_s]

private lemma measurable_cm_rhoPrime (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (δ p : ℝ) (i : ℕ) :
    Measurable fun q : Θ × Z l 2 ↦ cm i (rhoPrime F σ δ p i q.1) q.2 := by
  have heq : (fun q : Θ × Z l 2 ↦ cm i (rhoPrime F σ δ p i q.1) q.2) =
      fun q : Θ × Z l 2 ↦
        (∑' c : (Fin l → ℤ) × (Fin 2 → ℤ),
          (Set.univ ×ˢ cube i c).indicator
            (fun r : Θ × Z l 2 ↦ F.out σ r.1 (cube i c ∩ retSet F σ δ p i r.1)) q).toReal := by
    funext ⟨θ, y⟩
    unfold cm rhoPrime Measure.real
    rw [Measure.restrict_apply (measurableSet_cube_sc i (cell i y))]
    congr 1
    rw [tsum_eq_single (cell i y)]
    · simp [cube]
    · intro c hc
      have hy : (θ, y) ∉ Set.univ ×ˢ cube i c := by
        simp [cube, Ne.symm hc]
      simp [hy]
  rw [heq]
  refine Measurable.ennreal_toReal (measurable_ennreal_tsum fun c ↦ ?_)
  refine Measurable.indicator ?_ (MeasurableSet.univ.prod (measurableSet_cube_sc i c))
  have hs : MeasurableSet {r : Θ × Z l 2 | r.2 ∈ cube i c ∩ retSet F σ δ p i r.1} :=
    ((measurableSet_cube_sc i c).preimage measurable_snd).inter
      (measurableSet_retSet_prod hF hσ h0 δ p i)
  exact (measurable_out_set_prod hF hσ hs).comp measurable_fst

private lemma polyExc_discard (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) {a p δ : ℝ} (ha : F.Low σ a) (hpa : p < a) (hδ : 0 < δ) :
    PolyExc fun i ↦ ∫⁻ θ, F.out σ θ (retSet F σ δ p i θ)ᶜ ∂F.dir := by
  rcases ha p hpa with ⟨κ, C₁, hκ, hC₁⟩
  let C₁' : ℝ := max C₁ 0
  let q : ℝ := (2 : ℝ) ^ (-κ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  refine ⟨δ * κ, C₁' * (1 - q)⁻¹, by positivity, fun i ↦ ?_⟩
  let m₀ : ℕ := ⌈δ * (i : ℝ)⌉₊
  have hcompl : ∀ θ, (retSet F σ δ p i θ)ᶜ =
      ⋃ k : ℕ, {y : Z l 2 | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) < cm (m₀ + k) (F.out σ θ) y} := by
    intro θ
    ext y
    simp only [retSet, mem_compl_iff, mem_setOf_eq, not_forall, not_le, mem_iUnion]
    constructor
    · rintro ⟨m, hm, hlt⟩
      refine ⟨m - m₀, ?_⟩
      rwa [Nat.add_sub_of_le hm]
    · rintro ⟨k, hlt⟩
      exact ⟨m₀ + k, Nat.le_add_right m₀ k, hlt⟩
  have hstep1 : ∫⁻ θ, F.out σ θ (retSet F σ δ p i θ)ᶜ ∂F.dir ≤
      ∑' k : ℕ, ∫⁻ θ, F.out σ θ
        {y : Z l 2 | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) < cm (m₀ + k) (F.out σ θ) y} ∂F.dir := by
    calc
      ∫⁻ θ, F.out σ θ (retSet F σ δ p i θ)ᶜ ∂F.dir
          ≤ ∫⁻ θ, ∑' k : ℕ, F.out σ θ
            {y : Z l 2 | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) < cm (m₀ + k) (F.out σ θ) y} ∂F.dir := by
        refine lintegral_mono fun θ ↦ ?_
        rw [hcompl θ]
        exact measure_iUnion_le _
      _ = ∑' k : ℕ, ∫⁻ θ, F.out σ θ
            {y : Z l 2 | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) < cm (m₀ + k) (F.out σ θ) y} ∂F.dir := by
        refine lintegral_tsum fun k ↦ ?_
        have hs : MeasurableSet {r : Θ × Z l 2 |
            (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) < cm (m₀ + k) (F.out σ r.1) r.2} :=
          measurableSet_lt measurable_const (measurable_cm_out hF hσ h0 (m₀ + k))
        exact (measurable_out_set_prod hF hσ hs).aemeasurable
  have hterm : ∀ k : ℕ,
      ∫⁻ θ, F.out σ θ
          {y : Z l 2 | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) < cm (m₀ + k) (F.out σ θ) y} ∂F.dir ≤
        ENNReal.ofReal (C₁' * (2 : ℝ) ^ (-(m₀ : ℝ) * κ) * q ^ k) := by
    intro k
    let m := m₀ + k
    have hs : MeasurableSet {r : Θ × Z l 2 | (2 : ℝ) ^ (-(m : ℝ) * p) < cm m (F.out σ r.1) r.2} :=
      measurableSet_lt measurable_const (measurable_cm_out hF hσ h0 m)
    have hprob : ∫⁻ θ, F.out σ θ {y : Z l 2 | (2 : ℝ) ^ (-(m : ℝ) * p) < cm m (F.out σ θ) y} ∂F.dir =
        F.prob σ fun θ _ z ↦ (2 : ℝ) ^ (-(m : ℝ) * p) < cm m (F.out σ θ) (F.quo θ z) := by
      have hev : MeasurableSet {r : Θ × Z 3 2 |
          (2 : ℝ) ^ (-(m : ℝ) * p) < cm m (F.out σ r.1) (F.quo r.1 r.2)} :=
        hs.preimage (measurable_fst.prodMk hF.quo_meas)
      rw [prob_eq_fib hF hσ hev]
      congr 1; funext θ
      have hsθ : MeasurableSet {y : Z l 2 | (2 : ℝ) ^ (-(m : ℝ) * p) < cm m (F.out σ θ) y} :=
        hs.preimage (measurable_const.prodMk measurable_id)
      exact Measure.map_apply (continuous_quo hF θ).measurable hsθ
    rw [hprob]
    refine (hC₁ m).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (2 : ℝ) ^ (-(m : ℝ) * κ) = (2 : ℝ) ^ (-(m₀ : ℝ) * κ) * q ^ k := by
      dsimp [m, q]
      rw [Nat.cast_add, neg_add, add_mul, Real.rpow_add (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hsum : Summable fun k : ℕ ↦ C₁' * (2 : ℝ) ^ (-(m₀ : ℝ) * κ) * q ^ k :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  calc
    ∫⁻ θ, F.out σ θ (retSet F σ δ p i θ)ᶜ ∂F.dir
        ≤ ∑' k : ℕ, ENNReal.ofReal (C₁' * (2 : ℝ) ^ (-(m₀ : ℝ) * κ) * q ^ k) :=
      hstep1.trans (ENNReal.tsum_le_tsum hterm)
    _ = ENNReal.ofReal (∑' k : ℕ, C₁' * (2 : ℝ) ^ (-(m₀ : ℝ) * κ) * q ^ k) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum).symm
    _ = ENNReal.ofReal (C₁' * (2 : ℝ) ^ (-(m₀ : ℝ) * κ) * (1 - q)⁻¹) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ ≤ ENNReal.ofReal (C₁' * (1 - q)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (δ * κ))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hm0 : δ * (i : ℝ) ≤ (m₀ : ℝ) := Nat.le_ceil _
      have hpow : (2 : ℝ) ^ (-(m₀ : ℝ) * κ) ≤ (2 : ℝ) ^ (-(i : ℝ) * (δ * κ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      have h1q : 0 ≤ (1 - q)⁻¹ := by positivity
      calc
        C₁' * (2 : ℝ) ^ (-(m₀ : ℝ) * κ) * (1 - q)⁻¹
            = C₁' * (1 - q)⁻¹ * (2 : ℝ) ^ (-(m₀ : ℝ) * κ) := by ring
        _ ≤ C₁' * (1 - q)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (δ * κ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma bad_trunc_pointwise {k m : ℕ} (i : ℕ) (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    {R : Set (Z k m)} (hR : MeasurableSet R) :
    μ {y | cm i (μ.restrict R) y < (1 / 2 : ℝ) * cm i μ y} ≤ 2 * μ Rᶜ := by
  let B : Set (Z k m) := {y | cm i (μ.restrict R) y < (1 / 2 : ℝ) * cm i μ y}
  have hcov : B = ⋃ q : (Fin k → ℤ) × (Fin m → ℤ), B ∩ cube i q := by
    ext y; simp [cube]
  have hterm : ∀ q : (Fin k → ℤ) × (Fin m → ℤ), μ (B ∩ cube i q) ≤ 2 * μ (cube i q ∩ Rᶜ) := by
    intro q
    by_cases hq : (μ.restrict R).real (cube i q) < (1 / 2 : ℝ) * μ.real (cube i q)
    · have hsplit : μ (cube i q ∩ R) + μ (cube i q \ R) = μ (cube i q) :=
        measure_inter_add_diff (cube i q) hR
      have hsplitR : (μ.restrict R).real (cube i q) + μ.real (cube i q ∩ Rᶜ) = μ.real (cube i q) := by
        simp only [Measure.real]
        rw [Measure.restrict_apply (measurableSet_cube_sc i q), ← Set.diff_eq,
          ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hsplit]
      have hleR : μ.real (cube i q) ≤ 2 * μ.real (cube i q ∩ Rᶜ) := by linarith
      have hleE : μ (cube i q) ≤ 2 * μ (cube i q ∩ Rᶜ) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ (cube i q)),
          ← ENNReal.ofReal_toReal (measure_ne_top μ (cube i q ∩ Rᶜ))]
        calc
          ENNReal.ofReal (μ (cube i q)).toReal
              ≤ ENNReal.ofReal (2 * (μ (cube i q ∩ Rᶜ)).toReal) := ENNReal.ofReal_le_ofReal hleR
          _ = 2 * ENNReal.ofReal (μ (cube i q ∩ Rᶜ)).toReal := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      exact (measure_mono Set.inter_subset_right).trans hleE
    · have hemp : B ∩ cube i q = ∅ := by
        ext y
        simp only [B, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro hy hcy
        have hcell : cell i y = q := hcy
        rw [cm, cm, hcell] at hy
        exact hq hy
      simp [hemp]
  have hdisj : Pairwise (Function.onFun Disjoint fun q : (Fin k → ℤ) × (Fin m → ℤ) ↦
      cube (k := k) (m := m) i q ∩ Rᶜ) := by
    intro q₁ q₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y h1 h2
    exact hne ((Eq.symm h1.1).trans h2.1)
  have hunion : (⋃ q : (Fin k → ℤ) × (Fin m → ℤ), cube (k := k) (m := m) i q ∩ Rᶜ) = Rᶜ := by
    ext y; simp [cube]
  calc
    μ B ≤ ∑' q, μ (B ∩ cube i q) := by
      conv_lhs => rw [hcov]
      exact measure_iUnion_le _
    _ ≤ ∑' q, 2 * μ (cube i q ∩ Rᶜ) := ENNReal.tsum_le_tsum hterm
    _ = 2 * ∑' q, μ (cube i q ∩ Rᶜ) := ENNReal.tsum_mul_left
    _ = 2 * μ Rᶜ := by
      rw [← measure_iUnion hdisj fun q ↦ (measurableSet_cube_sc i q).inter hR.compl, hunion]

private lemma measurableSet_badTrunc_prod (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (δ p : ℝ) (i : ℕ) :
    MeasurableSet {r : Θ × Z l 2 |
      cm i (rhoPrime F σ δ p i r.1) r.2 < (1 / 2 : ℝ) * cm i (F.out σ r.1) r.2} :=
  measurableSet_lt (measurable_cm_rhoPrime hF hσ h0 δ p i)
    ((measurable_cm_out hF hσ h0 i).const_mul (1 / 2 : ℝ))

set_option maxHeartbeats 800000 in
private lemma polyExc_bad_trunc (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) {a p δ : ℝ} (ha : F.Low σ a) (hpa : p < a) (hδ : 0 < δ) :
    PolyExc fun i ↦ F.prob σ fun θ _ z ↦
      cm i (rhoPrime F σ δ p i θ) (F.quo θ z) < (1 / 2 : ℝ) * cm i (F.out σ θ) (F.quo θ z) := by
  rcases polyExc_discard hF hσ h0 ha hpa hδ with ⟨κ, C₀, hκ, hdisc⟩
  refine ⟨κ, 2 * max C₀ 0, hκ, fun i ↦ ?_⟩
  have hprob := prob_eq_out_pred hF hσ (measurableSet_badTrunc_prod hF hσ h0 δ p i)
  dsimp only at hprob ⊢
  rw [hprob]
  have hpt : ∀ᵐ θ ∂F.dir,
      F.out σ θ {y | cm i (rhoPrime F σ δ p i θ) y < (1 / 2 : ℝ) * cm i (F.out σ θ) y} ≤
        2 * F.out σ θ (retSet F σ δ p i θ)ᶜ := by
    have hgood : ∀ᵐ θ ∂F.dir, θ ∈ F.good := ae_iff.mpr hF.dir_good
    filter_upwards [hgood] with θ hθ
    haveI : IsFiniteMeasure (F.out σ θ) :=
      ⟨lt_of_le_of_lt (out_univ_le_good hF hσ h0 hθ) ENNReal.ofReal_lt_top⟩
    dsimp only [rhoPrime]
    exact bad_trunc_pointwise i (F.out σ θ) (measurableSet_retSet hF hσ h0 δ p i θ)
  calc
    ∫⁻ θ, F.out σ θ {y | cm i (rhoPrime F σ δ p i θ) y < (1 / 2 : ℝ) * cm i (F.out σ θ) y} ∂F.dir
        ≤ ∫⁻ θ, 2 * F.out σ θ (retSet F σ δ p i θ)ᶜ ∂F.dir := lintegral_mono_ae hpt
    _ = 2 * ∫⁻ θ, F.out σ θ (retSet F σ δ p i θ)ᶜ ∂F.dir :=
      lintegral_const_mul' 2 _ (by simp)
    _ ≤ 2 * ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-(i : ℝ) * κ)) :=
      mul_le_mul' le_rfl (hdisc i)
    _ ≤ ENNReal.ofReal (2 * max C₀ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ)) := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
        (by positivity : 0 ≤ (2 : ℝ) ^ (-(i : ℝ) * κ))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hle (by norm_num)

private lemma rhoPrime_ball_bound (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) {δ p : ℝ} (hδ : 0 < δ) (hp4 : p ≤ 4)
    {i : ℕ} {θ : Θ} (hθ : θ ∈ F.good) (m : ℕ) (y : Z l 2) :
    rhoPrime F σ δ p i θ (Metric.closedBall y ((2 : ℝ)⁻¹ ^ m)) ≤
      ENNReal.ofReal (81 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)) := by
  have hl2 : l ≤ 2 := by have := hF.dims; omega
  have hfin : IsFiniteMeasure (F.out σ θ) :=
    ⟨lt_of_le_of_lt (out_univ_le_good hF hσ h0 hθ) ENNReal.ofReal_lt_top⟩
  by_cases hm : ⌈δ * (i : ℝ)⌉₊ ≤ m
  · obtain ⟨P, hPcard, hPcov⟩ := cube_cover_closedBall hl2 m y
    have hcube : ∀ q ∈ P, rhoPrime F σ δ p i θ (cube m q) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * p)) := by
      intro q _
      by_cases hne : (cube m q ∩ retSet F σ δ p i θ).Nonempty
      · rcases hne with ⟨z, hzq, hzR⟩
        have hle : cm m (F.out σ θ) z ≤ (2 : ℝ) ^ (-(m : ℝ) * p) := hzR m hm
        have hcell : cell m z = q := hzq
        have hmu : F.out σ θ (cube m q) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * p)) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (F.out σ θ) (cube m q))]
          exact ENNReal.ofReal_le_ofReal (by simpa [cm, Measure.real, hcell] using hle)
        exact (Measure.restrict_le_self _).trans hmu
      · rw [rhoPrime, Measure.restrict_apply (measurableSet_cube_sc m q),
          Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact zero_le
    calc
      rhoPrime F σ δ p i θ (Metric.closedBall y ((2 : ℝ)⁻¹ ^ m))
          ≤ ∑ q ∈ P, rhoPrime F σ δ p i θ (cube m q) :=
        (measure_mono hPcov).trans (measure_biUnion_finset_le P _)
      _ ≤ ∑ _q ∈ P, ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * p)) := Finset.sum_le_sum hcube
      _ = (P.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * p)) := by simp
      _ ≤ ENNReal.ofReal 81 * ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * p)) := by
        refine mul_le_mul' ?_ le_rfl
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hPcard)
      _ ≤ ENNReal.ofReal (81 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * δ * (i : ℝ)) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have h2 : 0 ≤ (2 : ℝ) ^ (-(m : ℝ) * p) := by positivity
        nlinarith
  · have hmlt : (m : ℝ) < δ * (i : ℝ) := Nat.lt_ceil.mp (lt_of_not_ge hm)
    have hmp : (m : ℝ) * p ≤ 4 * δ * (i : ℝ) := by nlinarith
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p) := by
      rw [← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by linarith)
    calc
      rhoPrime F σ δ p i θ (Metric.closedBall y ((2 : ℝ)⁻¹ ^ m))
          ≤ F.out σ θ univ := (Measure.restrict_le_self _).trans (measure_mono (subset_univ _))
      _ ≤ ENNReal.ofReal 16 := out_univ_le_good hF hσ h0 hθ
      _ ≤ ENNReal.ofReal (81 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc]
        nlinarith

private lemma rhoPrime_frost (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) {δ p : ℝ} (hδ : 0 < δ) (hp0 : 0 < p) (hp4 : p ≤ 4)
    {i : ℕ} {θ : Θ} (hθ : θ ∈ F.good) :
    Frost (rhoPrime F σ δ p i θ) p (81 * 16 * (2 : ℝ) ^ (4 * δ * (i : ℝ))) := by
  intro y r hr
  by_cases hr1 : 1 ≤ r
  · have hrp : (1 : ℝ) ≤ r ^ p := Real.one_le_rpow hr1 (le_of_lt hp0)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * δ * (i : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    calc
      rhoPrime F σ δ p i θ (Metric.closedBall y r)
          ≤ F.out σ θ univ := (Measure.restrict_le_self _).trans (measure_mono (subset_univ _))
      _ ≤ ENNReal.ofReal 16 := out_univ_le_good hF hσ h0 hθ
      _ ≤ ENNReal.ofReal (81 * 16 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * r ^ p) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
  · obtain ⟨m, hm1, hm2⟩ := exists_dyadic_bracket_sc hr (lt_of_not_ge hr1)
    have hsub : Metric.closedBall y r ⊆ Metric.closedBall y ((2 : ℝ)⁻¹ ^ m) :=
      Metric.closedBall_subset_closedBall hm2
    refine (measure_mono hsub).trans ((rhoPrime_ball_bound hF hσ h0 hδ hp4 hθ m y).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have h2r : (2 : ℝ)⁻¹ ^ m ≤ 2 * r := by
      have : (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ m := pow_succ' _ _
      linarith
    have hpow : (2 : ℝ) ^ (-(m : ℝ) * p) ≤ 16 * r ^ p := by
      rw [← inv_two_pow_rpow_sc]
      calc
        ((2 : ℝ)⁻¹ ^ m) ^ p ≤ (2 * r) ^ p :=
          Real.rpow_le_rpow (by positivity) h2r (le_of_lt hp0)
        _ = (2 : ℝ) ^ p * r ^ p := Real.mul_rpow (by norm_num) (le_of_lt hr)
        _ ≤ (2 : ℝ) ^ (4 : ℝ) * r ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp4)
            (by positivity)
        _ = 16 * r ^ p := by norm_num
    have hpos : 0 ≤ 81 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) := by positivity
    calc
      81 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)
          ≤ 81 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * (16 * r ^ p) :=
        mul_le_mul_of_nonneg_left hpow hpos
      _ = 81 * 16 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * r ^ p := by ring

/-! ### Step 2: Layers of the projected test and small-cell event -/

/-- The projected test measure on `ℝ²`. -/
private noncomputable def nu (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (θ : Θ) (B : Mat l 2) : Measure (E 2) :=
  (σ (F.join θ B)).map (PA (F.join θ B))

private lemma measurable_nu_sq2 (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (i : ℕ) (q : Fin 2 → ℤ) :
    Measurable fun p : Θ × Mat l 2 ↦ nu F σ p.1 p.2 (sq2 i q) := by
  have heq : (fun p : Θ × Mat l 2 ↦ nu F σ p.1 p.2 (sq2 i q)) =
      fun p : Θ × Mat l 2 ↦ σ (F.join p.1 p.2) {z | PA (F.join p.1 p.2) z ∈ sq2 i q} := by
    funext ⟨θ, B⟩
    rw [nu, Measure.map_apply (continuous_PA_single _).measurable (measurableSet_sq2 i q)]
    rfl
  rw [heq]
  have hs : MeasurableSet {r : (Θ × Mat l 2) × Z 3 2 | PA (F.join r.1.1 r.1.2) r.2 ∈ sq2 i q} :=
    (measurableSet_sq2 i q).preimage
      (continuous_PA_prod.measurable.comp ((hF.join_meas.comp measurable_fst).prodMk measurable_snd))
  exact measurable_sigma_join_set hF hσ hs

/-- Whether a level-`i` square `q` falls in dyadic mass layer `n'`. -/
private def inLayer (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (i n' : ℕ) (θ : Θ) (B : Mat l 2) (q : Fin 2 → ℤ) : Prop :=
  ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ) - 1)) < nu F σ θ B (sq2 i q) ∧
    nu F σ θ B (sq2 i q) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ)))

/-- The union of level-`i` squares in layer `n'`. -/
private def layerSet (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (i n' : ℕ) (θ : Θ) (B : Mat l 2) : Set (E 2) :=
  {y | inLayer F σ i n' θ B (c2 i y)}

private lemma layerSet_eq_iUnion (i n' : ℕ) (θ : Θ) (B : Mat l 2) :
    layerSet F σ i n' θ B =
      ⋃ q : Fin 2 → ℤ, open scoped Classical in if inLayer F σ i n' θ B q then sq2 i q else ∅ := by
  classical
  ext y
  simp only [layerSet, mem_setOf_eq, mem_iUnion]
  constructor
  · intro hy
    exact ⟨c2 i y, by simp [hy, sq2]⟩
  · rintro ⟨q, hq⟩
    by_cases h : inLayer F σ i n' θ B q
    · simp only [h, ↓reduceIte, sq2, mem_setOf_eq] at hq
      rwa [hq]
    · simp [h] at hq

private lemma measurableSet_layerSet (i n' : ℕ) (θ : Θ) (B : Mat l 2) :
    MeasurableSet (layerSet F σ i n' θ B) := by
  classical
  rw [layerSet_eq_iUnion]
  refine MeasurableSet.iUnion fun q ↦ ?_
  split_ifs
  · exact measurableSet_sq2 i q
  · exact MeasurableSet.empty

private lemma measurableSet_small_cell (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (δ : ℝ) (i : ℕ) :
    MeasurableSet {r : (Θ × Mat l 2) × Z 3 2 |
      nu F σ r.1.1 r.1.2 (sq2 i (c2 i (PA (F.join r.1.1 r.1.2) r.2))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(2 + δ) * (i : ℝ)))} := by
  have heq : {r : (Θ × Mat l 2) × Z 3 2 |
      nu F σ r.1.1 r.1.2 (sq2 i (c2 i (PA (F.join r.1.1 r.1.2) r.2))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(2 + δ) * (i : ℝ)))} =
      ⋃ q : Fin 2 → ℤ,
        {r : (Θ × Mat l 2) × Z 3 2 | PA (F.join r.1.1 r.1.2) r.2 ∈ sq2 i q} ∩
        {r : (Θ × Mat l 2) × Z 3 2 |
          nu F σ r.1.1 r.1.2 (sq2 i q) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(2 + δ) * (i : ℝ)))} := by
    ext r
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, sq2]
    constructor
    · intro h
      exact ⟨c2 i (PA (F.join r.1.1 r.1.2) r.2), rfl, h⟩
    · rintro ⟨q, hq, hle⟩
      rwa [hq]
  rw [heq]
  refine MeasurableSet.iUnion fun q ↦ ?_
  refine ((measurableSet_sq2 i q).preimage ?_).inter
    (measurableSet_le ((measurable_nu_sq2 hF hσ i q).comp measurable_fst) measurable_const)
  exact continuous_PA_prod.measurable.comp ((hF.join_meas.comp measurable_fst).prodMk measurable_snd)

private lemma polyExc_small_cell (hF : IsFib F) (hD : FiveData K σ d b C)
    {δ : ℝ} (hδ : 0 < δ) :
    PolyExc fun i ↦ F.prob σ fun θ B z ↦
      nu F σ θ B (sq2 i (c2 i (PA (F.join θ B) z))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(2 + δ) * (i : ℝ))) := by
  have hcomp : IsCompact ((fun p : Mat 3 2 × Z 3 2 ↦ PA p.1 p.2) '' (box 3 2 1 ×ˢ K)) :=
    ((isCompact_box 3 2 1).prod hD.compact).image continuous_PA_prod
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  let M_R : ℕ := ⌈max R 1⌉₊
  have hMR1 : 1 ≤ M_R := by
    have h1 : (1 : ℝ) ≤ (M_R : ℝ) := (le_max_right R 1).trans (Nat.le_ceil (max R 1))
    exact_mod_cast h1
  refine ⟨δ, (8 : ℝ) ^ 7 * 16 * (9 * (M_R : ℝ) ^ 2), hδ, fun i ↦ ?_⟩
  dsimp only
  rw [prob_eq_Theta0_box hF hD.test.chart]
  let N : ℕ := 2 ^ i * M_R
  have hN1 : 1 ≤ N := Nat.mul_pos (Nat.two_pow_pos i) (by omega)
  let Q : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hQcard : (Q.card : ℝ) ≤ 9 * (M_R : ℝ) ^ 2 * (2 : ℝ) ^ ((i : ℝ) * 2) := by
    have hc : Q.card ≤ (3 * N) ^ 2 := by
      rw [Fintype.card_piFinset]
      have hfac : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card ≤ 3 * N := by
        rw [Int.card_Icc]; omega
      calc
        ∏ _a : Fin 2, (Finset.Icc (-(N : ℤ)) (N : ℤ)).card ≤ ∏ _a : Fin 2, (3 * N) :=
          Finset.prod_le_prod' fun _ _ ↦ hfac
        _ = (3 * N) ^ 2 := by simp
    have hcr : (Q.card : ℝ) ≤ (3 * (N : ℝ)) ^ 2 := by exact_mod_cast hc
    calc
      (Q.card : ℝ) ≤ (3 * ((2 ^ i * M_R : ℕ) : ℝ)) ^ 2 := hcr
      _ = 9 * (M_R : ℝ) ^ 2 * ((2 : ℝ) ^ i) ^ 2 := by push_cast; ring
      _ = 9 * (M_R : ℝ) ^ 2 * (2 : ℝ) ^ ((i : ℝ) * 2) := by
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by norm_num)]
        push_cast; rfl
  have hinner : ∀ θ B,
      σ (F.join θ B) {z | nu F σ θ B (sq2 i (c2 i (PA (F.join θ B) z))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(2 + δ) * (i : ℝ)))} ≤
        ENNReal.ofReal (9 * (M_R : ℝ) ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
    intro θ B
    let A := F.join θ B
    by_cases hA : A ∈ box 3 2 1
    · let t : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(2 + δ) * (i : ℝ)))
      have hsub : {z : Z 3 2 | nu F σ θ B (sq2 i (c2 i (PA A z))) ≤ t} ⊆
          Kᶜ ∪ ⋃ q ∈ Q, open scoped Classical in
            if nu F σ θ B (sq2 i q) ≤ t then PA A ⁻¹' sq2 i q else ∅ := by
        classical
        intro z hz
        by_cases hzk : z ∈ K
        · right
          refine Set.mem_iUnion₂.mpr ⟨c2 i (PA A z), ?_, ?_⟩
          · rw [Fintype.mem_piFinset]
            intro a
            rw [Finset.mem_Icc]
            have hmem : PA A z ∈ Metric.closedBall (0 : E 2) R := hR ⟨(A, z), ⟨hA, hzk⟩, rfl⟩
            rw [Metric.mem_closedBall, dist_zero_right] at hmem
            have hnorm : |PA A z a| ≤ (M_R : ℝ) := by
              have h1 : ‖PA A z a‖ ≤ ‖PA A z‖ := PiLp.norm_apply_le (PA A z) a
              rw [Real.norm_eq_abs] at h1
              exact h1.trans (hmem.trans ((le_max_left R 1).trans (Nat.le_ceil _)))
            have hmul : |(2 : ℝ) ^ i * PA A z a| ≤ (N : ℝ) := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)]
              have : (2 : ℝ) ^ i * (M_R : ℝ) = (N : ℝ) := by dsimp [N]; push_cast; ring
              rw [← this]
              exact mul_le_mul_of_nonneg_left hnorm (by positivity)
            rw [abs_le] at hmul
            constructor
            · exact Int.le_floor.mpr (by push_cast; linarith)
            · have : ⌊(2 : ℝ) ^ i * PA A z a⌋ ≤ ⌊((N : ℤ) : ℝ)⌋ :=
                Int.floor_mono (by push_cast; linarith)
              rwa [Int.floor_intCast] at this
          · change nu F σ θ B (sq2 i (c2 i (PA A z))) ≤ t at hz
            rw [if_pos hz]
            rfl
        · exact Or.inl hzk
      have hKc : σ A Kᶜ = 0 := by
        rcases hD.test.carrier A with ⟨G, _, hGs, hG0⟩
        have hKG : Kᶜ ⊆ Gᶜ := fun z hzk hzG ↦ hzk (hGs hzG).1
        exact le_antisymm ((measure_mono hKG).trans hG0.le) zero_le
      have hqle : ∀ q ∈ Q,
          σ A (open scoped Classical in if nu F σ θ B (sq2 i q) ≤ t then PA A ⁻¹' sq2 i q else ∅) ≤ t := by
        classical
        intro q _
        split_ifs with hle
        · rw [← Measure.map_apply (continuous_PA_single A).measurable (measurableSet_sq2 i q)]
          exact hle
        · simp
      calc
        σ A {z | nu F σ θ B (sq2 i (c2 i (PA A z))) ≤ t}
            ≤ σ A Kᶜ + ∑ q ∈ Q,
                σ A (open scoped Classical in if nu F σ θ B (sq2 i q) ≤ t then PA A ⁻¹' sq2 i q else ∅) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_biUnion_finset_le Q _)))
        _ ≤ 0 + ∑ _q ∈ Q, t := by rw [hKc]; exact add_le_add le_rfl (Finset.sum_le_sum hqle)
        _ = (Q.card : ℝ≥0∞) * t := by simp
        _ ≤ ENNReal.ofReal (9 * (M_R : ℝ) ^ 2 * (2 : ℝ) ^ ((i : ℝ) * 2)) * t := by
          refine mul_le_mul' ?_ le_rfl
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hQcard
        _ = ENNReal.ofReal (9 * (M_R : ℝ) ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
          dsimp [t]
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add (by norm_num)]
          have hexp : (i : ℝ) * 2 + -(2 + δ) * (i : ℝ) = -(i : ℝ) * δ := by ring
          rw [hexp]
    · simp [A, hD.test.chart A hA]
  calc
    ∫⁻ θ in Theta0 F, (∫⁻ B in box l 2 1,
        σ (F.join θ B) {z | nu F σ θ B (sq2 i (c2 i (PA (F.join θ B) z))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(2 + δ) * (i : ℝ)))}) ∂F.dir
        ≤ ∫⁻ _θ in Theta0 F, (∫⁻ _B in box l 2 1,
            ENNReal.ofReal (9 * (M_R : ℝ) ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * δ))) ∂F.dir :=
      lintegral_mono fun θ ↦ lintegral_mono fun B ↦ hinner θ B
    _ = ENNReal.ofReal (9 * (M_R : ℝ) ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * δ)) *
          (volume : Measure (Mat l 2)) (box l 2 1) * F.dir (Theta0 F) := by
      simp [lintegral_const, Measure.restrict_apply_univ, mul_assoc]
    _ ≤ ENNReal.ofReal (9 * (M_R : ℝ) ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * δ)) *
          ENNReal.ofReal 16 * ENNReal.ofReal ((8 : ℝ) ^ 7) :=
      mul_le_mul' (mul_le_mul' le_rfl (volume_box_l2_le hF)) (dir_Theta0_le hF)
    _ = ENNReal.ofReal ((8 : ℝ) ^ 7 * 16 * (9 * (M_R : ℝ) ^ 2) * (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

private lemma measurable_PA_join (hF : IsFib F) :
    Measurable fun r : (Θ × Mat l 2) × Z 3 2 ↦ PA (F.join r.1.1 r.1.2) r.2 :=
  continuous_PA_prod.measurable.comp ((hF.join_meas.comp measurable_fst).prodMk measurable_snd)

private lemma measurableSet_inLayer_B (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (θ : Θ) (i n' : ℕ) (q : Fin 2 → ℤ) :
    MeasurableSet {B : Mat l 2 | inLayer F σ i n' θ B q} := by
  have hnu : Measurable fun B : Mat l 2 ↦ nu F σ θ B (sq2 i q) :=
    measurable_comp_mk_left (measurable_nu_sq2 hF hσ i q) θ
  unfold inLayer
  exact measurableSet_and (measurableSet_lt measurable_const hnu) (measurableSet_le hnu measurable_const)

private lemma measurable_layer_piece (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (θ : Θ) (i : ℕ) {s : Set (Z l 2)} (hs : MeasurableSet s) (q : Fin 2 → ℤ) :
    Measurable fun B : Mat l 2 ↦
      σ (F.join θ B) {z | F.quo θ z ∈ s ∧ PA (F.join θ B) z ∈ sq2 i q} := by
  have hs' : MeasurableSet {r : (Θ × Mat l 2) × Z 3 2 |
      F.quo r.1.1 r.2 ∈ s ∧ PA (F.join r.1.1 r.1.2) r.2 ∈ sq2 i q} :=
    (hs.preimage (hF.quo_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).inter
      ((measurableSet_sq2 i q).preimage (measurable_PA_join hF))
  exact (measurable_sigma_join_set hF hσ hs').comp (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 800000 in
/-- The test measure restricted to layer `n'`, as a kernel in `B`. -/
private noncomputable def layerKernel (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (θ : Θ) (i n' : ℕ) : ProbabilityTheory.Kernel (Mat l 2) (Z l 2) :=
  ⟨fun B ↦ (F.psi σ θ B).restrict (PA B ⁻¹' layerSet F σ i n' θ B), by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun B : Mat l 2 ↦
        (F.psi σ θ B).restrict (PA B ⁻¹' layerSet F σ i n' θ B) s) =
        fun B : Mat l 2 ↦ ∑' q : Fin 2 → ℤ,
          if inLayer F σ i n' θ B q then
            σ (F.join θ B) {z | F.quo θ z ∈ s ∧ PA (F.join θ B) z ∈ sq2 i q}
          else 0 := by
      funext B
      rw [Measure.restrict_apply hs, layerSet_eq_iUnion, Set.preimage_iUnion, Set.inter_iUnion]
      have hdisj : Pairwise (Function.onFun Disjoint fun q : Fin 2 → ℤ ↦
          s ∩ PA B ⁻¹' (if inLayer F σ i n' θ B q then sq2 i q else ∅)) := by
        intro q₁ q₂ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro y hy1 hy2
        have h1 : PA B y ∈ if inLayer F σ i n' θ B q₁ then sq2 i q₁ else ∅ := hy1.2
        have h2 : PA B y ∈ if inLayer F σ i n' θ B q₂ then sq2 i q₂ else ∅ := hy2.2
        split_ifs at h1 h2 with h1' h2'
        · exact hne ((Eq.symm h1).trans h2)
        · exact h2
        · exact h1
        · exact h1
      have hm : ∀ q : Fin 2 → ℤ,
          MeasurableSet (s ∩ PA B ⁻¹' (if inLayer F σ i n' θ B q then sq2 i q else ∅)) := by
        intro q
        refine hs.inter (MeasurableSet.preimage ?_ (continuous_PA_single B).measurable)
        split_ifs
        · exact measurableSet_sq2 i q
        · exact MeasurableSet.empty
      rw [measure_iUnion hdisj hm]
      congr 1; funext q
      split_ifs with hq
      · rw [Fib.psi, Measure.map_apply (continuous_quo hF θ).measurable
          (hs.inter ((measurableSet_sq2 i q).preimage (continuous_PA_single B).measurable))]
        congr 1; ext z
        simp [hF.PA_quo θ B z]
      · simp
    rw [heq]
    exact measurable_ennreal_tsum fun q ↦
      Measurable.ite (measurableSet_inLayer_B hF hσ θ i n' q)
        (measurable_layer_piece hF hσ θ i hs q) measurable_const⟩

private lemma layerKernel_apply (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (θ : Θ) (i n' : ℕ) (B : Mat l 2) :
    layerKernel hF hσ θ i n' B =
      (F.psi σ θ B).restrict (PA B ⁻¹' layerSet F σ i n' θ B) := rfl

private lemma layerKernel_map_PA (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (θ : Θ) (i n' : ℕ) (B : Mat l 2) :
    (layerKernel hF hσ θ i n' B).map (PA B) =
      (nu F σ θ B).restrict (layerSet F σ i n' θ B) := by
  ext s hs
  have hL : MeasurableSet (layerSet F σ i n' θ B) := measurableSet_layerSet i n' θ B
  rw [layerKernel_apply, Measure.map_apply (continuous_PA_single B).measurable hs,
    Measure.restrict_apply (hs.preimage (continuous_PA_single B).measurable),
    Measure.restrict_apply hs, nu,
    Measure.map_apply (continuous_PA_single _).measurable (hs.inter hL),
    Fib.psi, Measure.map_apply (continuous_quo hF θ).measurable
      ((hs.preimage (continuous_PA_single B).measurable).inter
        (hL.preimage (continuous_PA_single B).measurable))]
  congr 1; ext z
  simp [hF.PA_quo θ B z]

private lemma layerKernel_carrier (hF : IsFib F) (hD : FiveData K σ d b C)
    (θ : Θ) (i n' : ℕ) (B : Mat l 2) :
    ∃ G : Set (Z l 2), IsCompact G ∧ G ⊆ sing B (F.quo θ '' K) ∧
      layerKernel hF hD.test.mass_le θ i n' B Gᶜ = 0 := by
  rcases hD.test.carrier (F.join θ B) with ⟨G₀, hG₀c, hG₀s, hG₀0⟩
  refine ⟨F.quo θ '' G₀, hG₀c.image (continuous_quo hF θ), ?_, ?_⟩
  · rintro y ⟨z, hzG₀, rfl⟩
    have hz := hG₀s hzG₀
    refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    rintro y' ⟨z', hz'K, rfl⟩ hPA
    have hPA' : PA (F.join θ B) z' = PA (F.join θ B) z := by
      simpa [hF.PA_quo] using hPA
    rw [hz.2 z' hz'K hPA']
  · have hGm : MeasurableSet (F.quo θ '' G₀) := (hG₀c.image (continuous_quo hF θ)).isClosed.measurableSet
    rw [layerKernel_apply]
    refine le_antisymm ((Measure.restrict_le_self _).trans ?_) zero_le
    rw [Fib.psi, Measure.map_apply (continuous_quo hF θ).measurable hGm.compl]
    have hsub : F.quo θ ⁻¹' (F.quo θ '' G₀)ᶜ ⊆ G₀ᶜ := fun z hz hz0 ↦ hz ⟨z, hz0, rfl⟩
    exact (measure_mono hsub).trans hG₀0.le

private lemma layerKernel_ball_bound (hF : IsFib F) (hD : FiveData K σ d b C)
    (θ : Θ) (i n' : ℕ) (B : Mat l 2) (m : ℕ) (p : E 2) :
    let C_O : ℝ := max (max C 1) 9
    ((layerKernel hF hD.test.mass_le θ i n' B).map (PA B)) (Metric.closedBall p ((2 : ℝ)⁻¹ ^ m)) ≤
      ENNReal.ofReal (if i ≤ m then
        C_O * min ((2 : ℝ) ^ (-(m : ℝ) * b)) ((2 : ℝ) ^ (-(n' : ℝ)))
      else
        C_O * (2 : ℝ) ^ (2 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ))) := by
  intro C_O
  rw [layerKernel_map_PA]
  have hCO_C : C ≤ C_O := (le_max_left C 1).trans (le_max_left _ 9)
  have hCO_9 : (9 : ℝ) ≤ C_O := le_max_right _ 9
  have hCO_pos : 0 ≤ C_O := by linarith
  have hsq_le : ∀ q : Fin 2 → ℤ,
      (nu F σ θ B).restrict (layerSet F σ i n' θ B) (sq2 i q) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ))) := by
    intro q
    rw [Measure.restrict_apply (measurableSet_sq2 i q)]
    by_cases hq : inLayer F σ i n' θ B q
    · exact (measure_mono Set.inter_subset_left).trans hq.2
    · have hemp : sq2 i q ∩ layerSet F σ i n' θ B = ∅ := by
        ext y
        simp only [mem_inter_iff, sq2, layerSet, mem_setOf_eq, mem_empty_iff_false, iff_false,
          not_and]
        intro hy hL
        exact hq (hy ▸ hL)
      simp [hemp]
  split_ifs with him
  · have h1 : (nu F σ θ B).restrict (layerSet F σ i n' θ B) (Metric.closedBall p ((2 : ℝ)⁻¹ ^ m)) ≤
        ENNReal.ofReal (C_O * (2 : ℝ) ^ (-(m : ℝ) * b)) := by
      refine (Measure.restrict_le_self _).trans ?_
      refine (hD.base (F.join θ B) p ((2 : ℝ)⁻¹ ^ m) (by positivity)).trans ?_
      rw [inv_two_pow_rpow_sc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCO_C (by positivity))
    have h2 : (nu F σ θ B).restrict (layerSet F σ i n' θ B) (Metric.closedBall p ((2 : ℝ)⁻¹ ^ m)) ≤
        ENNReal.ofReal (C_O * (2 : ℝ) ^ (-(n' : ℝ))) := by
      have hsub : Metric.closedBall p ((2 : ℝ)⁻¹ ^ m) ⊆ Metric.closedBall p ((2 : ℝ)⁻¹ ^ i) :=
        Metric.closedBall_subset_closedBall
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) him)
      obtain ⟨P, hPcard, hPcov⟩ := sq2_cover_closedBall (le_refl i) p
      have hP9 : P.card ≤ 9 := by simpa using hPcard
      calc
        (nu F σ θ B).restrict (layerSet F σ i n' θ B) (Metric.closedBall p ((2 : ℝ)⁻¹ ^ m))
            ≤ (nu F σ θ B).restrict (layerSet F σ i n' θ B) (Metric.closedBall p ((2 : ℝ)⁻¹ ^ i)) :=
          measure_mono hsub
        _ ≤ ∑ q ∈ P, (nu F σ θ B).restrict (layerSet F σ i n' θ B) (sq2 i q) :=
          (measure_mono hPcov).trans (measure_biUnion_finset_le P _)
        _ ≤ ∑ _q ∈ P, ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ))) := Finset.sum_le_sum fun q _ ↦ hsq_le q
        _ = (P.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ))) := by simp
        _ ≤ ENNReal.ofReal C_O * ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ))) := by
          refine mul_le_mul' ?_ le_rfl
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (le_trans (by exact_mod_cast hP9) hCO_9)
        _ = ENNReal.ofReal (C_O * (2 : ℝ) ^ (-(n' : ℝ))) := (ENNReal.ofReal_mul hCO_pos).symm
    rcases le_total ((2 : ℝ) ^ (-(m : ℝ) * b)) ((2 : ℝ) ^ (-(n' : ℝ))) with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  · have hmi : m ≤ i := Nat.le_of_not_ge him
    obtain ⟨P, hPcard, hPcov⟩ := sq2_cover_closedBall hmi p
    have hPcast : (P.card : ℝ) ≤ C_O * (2 : ℝ) ^ (2 * ((i - m : ℕ) : ℝ)) := by
      have h1 : (P.card : ℝ) ≤ 9 * (2 : ℝ) ^ (2 * (i - m)) := by exact_mod_cast hPcard
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hCO_9 (by positivity))
    calc
      (nu F σ θ B).restrict (layerSet F σ i n' θ B) (Metric.closedBall p ((2 : ℝ)⁻¹ ^ m))
          ≤ ∑ q ∈ P, (nu F σ θ B).restrict (layerSet F σ i n' θ B) (sq2 i q) :=
        (measure_mono hPcov).trans (measure_biUnion_finset_le P _)
      _ ≤ ∑ _q ∈ P, ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ))) := Finset.sum_le_sum fun q _ ↦ hsq_le q
      _ = (P.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ))) := by simp
      _ ≤ ENNReal.ofReal (C_O * (2 : ℝ) ^ (2 * ((i - m : ℕ) : ℝ))) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ))) := by
        refine mul_le_mul' ?_ le_rfl
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hPcast
      _ = ENNReal.ofReal (C_O * (2 : ℝ) ^ (2 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ))) :=
        (ENNReal.ofReal_mul (by positivity)).symm

private lemma layerSet_empty_of_small_n' (hD : FiveData K σ d b C) (hb0 : 0 ≤ b)
    (i n' : ℕ) (θ : Θ) (B : Mat l 2)
    (hsmall : max C 1 * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(i : ℝ) * b) < (2 : ℝ) ^ (-(n' : ℝ) - 1)) :
    layerSet F σ i n' θ B = ∅ := by
  ext y
  simp only [layerSet, mem_setOf_eq, mem_empty_iff_false, iff_false]
  intro hL
  have h1 : nu F σ θ B (sq2 i (c2 i y)) ≤
      ENNReal.ofReal (max C 1 * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(i : ℝ) * b)) := by
    calc
      nu F σ θ B (sq2 i (c2 i y))
          ≤ nu F σ θ B (Metric.closedBall y (2 * (2 : ℝ)⁻¹ ^ i)) :=
        measure_mono (sq2_subset_closedBall_two i y)
      _ ≤ ENNReal.ofReal (C * (2 * (2 : ℝ)⁻¹ ^ i) ^ b) :=
        hD.base (F.join θ B) y (2 * (2 : ℝ)⁻¹ ^ i) (by positivity)
      _ ≤ ENNReal.ofReal (max C 1 * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(i : ℝ) * b)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (by norm_num) (by positivity), inv_two_pow_rpow_sc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
  have hlt := lt_of_lt_of_le hL.1 h1
  have hgt : max C 1 * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(i : ℝ) * b) ≥ (2 : ℝ) ^ (-(n' : ℝ) - 1) := by
    by_contra hlt'
    push_neg at hlt'
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_lt hlt')) hlt
  linarith

/-! ### Step 3: Dyadic sum estimate for `pairing_avg` -/

private lemma pairing_sum_bound {δ b p C_b C_O : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hb : 19 / 10 ≤ b) (hb2 : b ≤ 2) (hp2 : 2 < p) (hp4 : p ≤ 4) (hpb : 4 < p + b)
    (hCb : 0 < C_b) (hCO : 0 < C_O) :
    ∃ C_sum : ℝ, 0 ≤ C_sum ∧ ∀ i n' : ℕ, 1 ≤ i →
      (n' : ℝ) < (2 + δ) * (i : ℝ) →
      (2 : ℝ) ^ (-(n' : ℝ) - 1) ≤ C_b * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(i : ℝ) * b) →
      let S : ℕ → ℝ := fun m ↦ 81 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)
      let O : ℕ → ℝ := fun m ↦
        if i ≤ m then C_O * min ((2 : ℝ) ^ (-(m : ℝ) * b)) ((2 : ℝ) ^ (-(n' : ℝ)))
        else C_O * (2 : ℝ) ^ (2 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ))
      Summable (fun m : ℕ ↦ (2 : ℝ) ^ (m * 2) * √(S m * O m)) ∧
      (∑' n : ℕ, (2 : ℝ) ^ ((i + n) * 2) * √(S (i + n) * O (i + n)) +
        ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * ((2 : ℝ) ^ (n * 2) * √(S n * O n)) +
        (4 : ℝ)⁻¹ ^ i) ≤
        C_sum * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * ((p + b - 4) / (2 * b))) := by
  let A₀ : ℝ := √(81 * C_O)
  have hA₀ : 0 ≤ A₀ := Real.sqrt_nonneg _
  let γ : ℝ := (p + b - 4) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let φ_p : ℝ := (p + b - 4) / (2 * b)
  have hφ_pos : 0 < φ_p := div_pos (by linarith) (by linarith)
  have hφ_le : φ_p ≤ 10 / 19 :=
    (div_le_iff₀ (by linarith : 0 < 2 * b)).mpr (by linarith)
  let q : ℝ := (2 : ℝ) ^ (-γ)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  let e : ℝ := (2 - p / 2) / b
  have he0 : 0 ≤ e := div_nonneg (by linarith) (by linarith)
  let C_head : ℝ := A₀ * (2 * C_b * (2 : ℝ) ^ b) ^ e
  let C_tail : ℝ := 4 * A₀ + A₀ * (1 - q)⁻¹
  refine ⟨C_tail + C_head + 1, by positivity, fun i n' hi hn'_hi hn'_lo ↦ ?_⟩
  intro S O
  let f : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (m * 2) * √(S m * O m)
  have hf_nonneg : ∀ m, 0 ≤ f m := fun m ↦ by positivity
  have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hf_ge_i : ∀ k : ℕ, i ≤ k →
      f k = A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * (2 - p / 2)) *
        min ((2 : ℝ) ^ (-(k : ℝ) * (b / 2))) ((2 : ℝ) ^ (-(n' : ℝ) / 2)) := by
    intro k hk
    dsimp [f, S, O, A₀]
    rw [if_pos hk]
    have hmul : 81 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * p) *
        (C_O * min ((2 : ℝ) ^ (-(k : ℝ) * b)) ((2 : ℝ) ^ (-(n' : ℝ)))) =
        (81 * C_O) * ((2 : ℝ) ^ (4 * δ * (i : ℝ)) * ((2 : ℝ) ^ (-(k : ℝ) * p) *
          min ((2 : ℝ) ^ (-(k : ℝ) * b)) ((2 : ℝ) ^ (-(n' : ℝ))))) := by ring
    rw [hmul, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 81 * C_O),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * δ * (i : ℝ))),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ) * p)),
      sqrt_two_rpow, sqrt_two_rpow]
    have hmin : √(min ((2 : ℝ) ^ (-(k : ℝ) * b)) ((2 : ℝ) ^ (-(n' : ℝ)))) =
        min ((2 : ℝ) ^ (-(k : ℝ) * (b / 2))) ((2 : ℝ) ^ (-(n' : ℝ) / 2)) := by
      rcases le_total ((2 : ℝ) ^ (-(k : ℝ) * b)) ((2 : ℝ) ^ (-(n' : ℝ))) with hle | hle
      · rw [min_eq_left hle, sqrt_two_rpow]
        have hle' : (2 : ℝ) ^ (-(k : ℝ) * (b / 2)) ≤ (2 : ℝ) ^ (-(n' : ℝ) / 2) := by
          have := Real.sqrt_le_sqrt hle
          rwa [sqrt_two_rpow, sqrt_two_rpow, show -(k : ℝ) * b / 2 = -(k : ℝ) * (b / 2) by ring] at this
        rw [min_eq_left hle']
        congr 1; ring
      · rw [min_eq_right hle, sqrt_two_rpow]
        have hle' : (2 : ℝ) ^ (-(n' : ℝ) / 2) ≤ (2 : ℝ) ^ (-(k : ℝ) * (b / 2)) := by
          have := Real.sqrt_le_sqrt hle
          rwa [sqrt_two_rpow, sqrt_two_rpow, show -(k : ℝ) * b / 2 = -(k : ℝ) * (b / 2) by ring] at this
        rw [min_eq_right hle']
    rw [hmin]
    have h2k : (2 : ℝ) ^ (k * 2) * (2 : ℝ) ^ (-(k : ℝ) * p / 2) =
        (2 : ℝ) ^ ((k : ℝ) * (2 - p / 2)) := by
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have h4 : 4 * δ * (i : ℝ) / 2 = 2 * δ * (i : ℝ) := by ring
    rw [h4]
    calc
      (2 : ℝ) ^ (k * 2) * (√(81 * C_O) * ((2 : ℝ) ^ (2 * δ * (i : ℝ)) *
          ((2 : ℝ) ^ (-(k : ℝ) * p / 2) *
            min ((2 : ℝ) ^ (-(k : ℝ) * (b / 2))) ((2 : ℝ) ^ (-(n' : ℝ) / 2)))))
          = √(81 * C_O) * (2 : ℝ) ^ (2 * δ * (i : ℝ)) *
            ((2 : ℝ) ^ (k * 2) * (2 : ℝ) ^ (-(k : ℝ) * p / 2)) *
            min ((2 : ℝ) ^ (-(k : ℝ) * (b / 2))) ((2 : ℝ) ^ (-(n' : ℝ) / 2)) := by ring
      _ = _ := by rw [h2k]
  have hf_geom : ∀ k : ℕ, i ≤ k → f k ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * q ^ k := by
    intro k hk
    rw [hf_ge_i k hk]
    calc
      A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * (2 - p / 2)) *
          min ((2 : ℝ) ^ (-(k : ℝ) * (b / 2))) ((2 : ℝ) ^ (-(n' : ℝ) / 2))
          ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * (2 - p / 2)) *
            (2 : ℝ) ^ (-(k : ℝ) * (b / 2)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * q ^ k := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 1
        dsimp [q, γ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
  have hf_flat : ∀ k : ℕ, i ≤ k →
      f k ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) *
        (2 : ℝ) ^ ((k : ℝ) * (2 - p / 2) - (n' : ℝ) / 2) := by
    intro k hk
    rw [hf_ge_i k hk]
    calc
      A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * (2 - p / 2)) *
          min ((2 : ℝ) ^ (-(k : ℝ) * (b / 2))) ((2 : ℝ) ^ (-(n' : ℝ) / 2))
          ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * (2 - p / 2)) *
            (2 : ℝ) ^ (-(n' : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) *
            (2 : ℝ) ^ ((k : ℝ) * (2 - p / 2) - (n' : ℝ) / 2) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2; ring
  have hsum_shift : Summable fun n : ℕ ↦ f (n + i) := by
    have hg : Summable fun n : ℕ ↦ (A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * q ^ i) * q ^ n :=
      (summable_geometric_of_lt_one (le_of_lt hq0) hq1).mul_left _
    refine hg.of_nonneg_of_le (fun n ↦ hf_nonneg _) (fun n ↦ ?_)
    calc
      f (n + i) ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * q ^ (n + i) := hf_geom _ (Nat.le_add_left i n)
      _ = (A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * q ^ i) * q ^ n := by rw [pow_add]; ring
  have hsum_f : Summable f := (summable_nat_add_iff i).1 hsum_shift
  have hsum_i : Summable fun n : ℕ ↦ f (i + n) := by
    simpa only [add_comm i] using hsum_shift
  refine ⟨hsum_f, ?_⟩
  have htail_bound : ∑' n : ℕ, f (i + n) ≤
      C_tail * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
    let M : ℕ := ⌈(n' : ℝ) / b⌉₊
    have hM_ge : (n' : ℝ) / b ≤ (M : ℝ) := Nat.le_ceil _
    have htail_from : ∀ m₀ : ℕ, i ≤ m₀ → (n' : ℝ) / b ≤ (m₀ : ℝ) →
        ∑' n : ℕ, f (m₀ + n) ≤
          A₀ * (1 - q)⁻¹ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
      intro m₀ hm₀i hm₀n
      have hsf : Summable fun n : ℕ ↦ f (m₀ + n) := by
        simpa only [add_comm m₀] using (summable_nat_add_iff m₀).2 hsum_f
      have hsg : Summable fun n : ℕ ↦ (A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * q ^ m₀) * q ^ n :=
        (summable_geometric_of_lt_one (le_of_lt hq0) hq1).mul_left _
      have hle1 : ∑' n : ℕ, f (m₀ + n) ≤
          ∑' n : ℕ, (A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * q ^ m₀) * q ^ n :=
        hasSum_le (fun n ↦ by
          calc
            f (m₀ + n) ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * q ^ (m₀ + n) :=
              hf_geom _ (le_trans hm₀i (Nat.le_add_right m₀ n))
            _ = (A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * q ^ m₀) * q ^ n := by rw [pow_add]; ring)
          hsf.hasSum hsg.hasSum
      rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hq0) hq1] at hle1
      have hqm : q ^ m₀ ≤ (2 : ℝ) ^ (-(n' : ℝ) * φ_p) := by
        dsimp [q, γ, φ_p]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h1 : -((m₀ : ℝ) * ((p + b - 4) / 2)) ≤ -((n' : ℝ) / b * ((p + b - 4) / 2)) :=
          neg_le_neg (mul_le_mul_of_nonneg_right hm₀n (by linarith))
        have h2 : -((n' : ℝ) / b * ((p + b - 4) / 2)) = -(n' : ℝ) * ((p + b - 4) / (2 * b)) := by
          field_simp [ne_of_gt (by linarith : 0 < b)]
        linarith
      calc
        ∑' n : ℕ, f (m₀ + n)
            ≤ A₀ * (1 - q)⁻¹ * ((2 : ℝ) ^ (2 * δ * (i : ℝ)) * q ^ m₀) := by linarith
        _ ≤ A₀ * (1 - q)⁻¹ * ((2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * φ_p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqm (by positivity))
            (mul_nonneg hA₀ (by positivity))
        _ = A₀ * (1 - q)⁻¹ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
          rw [← Real.rpow_add (by norm_num)]; congr 2; ring
    by_cases hMi : M ≤ i
    · have hin : (n' : ℝ) / b ≤ (i : ℝ) := hM_ge.trans (by exact_mod_cast hMi)
      calc
        ∑' n : ℕ, f (i + n)
            ≤ A₀ * (1 - q)⁻¹ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) :=
          htail_from i le_rfl hin
        _ ≤ C_tail * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C_tail]
          nlinarith [mul_nonneg hA₀ (show 0 ≤ (1 - q)⁻¹ by positivity)]
    · have hiM : i < M := lt_of_not_ge hMi
      let K_len : ℕ := M - i
      have hsplit : (∑ n ∈ Finset.range K_len, f (i + n)) + ∑' n : ℕ, f (i + (n + K_len)) =
          ∑' n : ℕ, f (i + n) := hsum_i.sum_add_tsum_nat_add K_len
      have hshift : (fun n : ℕ ↦ f (i + (n + K_len))) = fun n : ℕ ↦ f (M + n) := by
        funext n; congr 1; omega
      have hpart2 : ∑' n : ℕ, f (i + (n + K_len)) ≤
          A₀ * (1 - q)⁻¹ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
        rw [hshift]
        exact htail_from M (le_of_lt hiM) hM_ge
      have hpart1 : ∑ n ∈ Finset.range K_len, f (i + n) ≤
          4 * A₀ * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
        have hterm : ∀ n ∈ Finset.range K_len,
            f (i + n) ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
          intro n hn
          rw [Finset.mem_range] at hn
          have hltM : i + n < M := by omega
          have hltr : ((i + n : ℕ) : ℝ) < (n' : ℝ) / b := Nat.lt_ceil.mp hltM
          have hexp : ((i + n : ℕ) : ℝ) * (2 - p / 2) - (n' : ℝ) / 2 ≤ -(n' : ℝ) * φ_p := by
            have h1 : ((i + n : ℕ) : ℝ) * (2 - p / 2) ≤ (n' : ℝ) / b * (2 - p / 2) :=
              mul_le_mul_of_nonneg_right (le_of_lt hltr) (by linarith)
            have h2 : (n' : ℝ) / b * (2 - p / 2) - (n' : ℝ) / 2 = -(n' : ℝ) * φ_p := by
              dsimp [φ_p]; field_simp [ne_of_gt (by linarith : 0 < b)]; ring
            linarith
          calc
            f (i + n) ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) *
                (2 : ℝ) ^ (((i + n : ℕ) : ℝ) * (2 - p / 2) - (n' : ℝ) / 2) :=
              hf_flat _ (Nat.le_add_right i n)
            _ ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * φ_p) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)
            _ = A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
              rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
        have hK_le : (K_len : ℝ) ≤ 4 * (i : ℝ) := by
          have h1 : (K_len : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M i
          have h2 : (M : ℝ) < (n' : ℝ) / b + 1 := Nat.ceil_lt_add_one (by positivity)
          have h3 : (n' : ℝ) / b ≤ (n' : ℝ) := div_le_self (by positivity) (by linarith)
          have h4 : (n' : ℝ) < 3 * (i : ℝ) := by nlinarith
          linarith
        calc
          ∑ n ∈ Finset.range K_len, f (i + n)
              ≤ ∑ _n ∈ Finset.range K_len, A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) :=
            Finset.sum_le_sum hterm
          _ = (K_len : ℝ) * (A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p)) := by simp
          _ ≤ (4 * (i : ℝ)) * (A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p)) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
          _ = 4 * A₀ * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by ring
      rw [← hsplit]
      have hM : 0 ≤ A₀ * (1 - q)⁻¹ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by positivity
      have hpart2' : A₀ * (1 - q)⁻¹ * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) ≤
          A₀ * (1 - q)⁻¹ * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
        have := mul_le_mul_of_nonneg_left hi_r hM
        linarith
      dsimp [C_tail]
      linarith
  have hhead_bound : ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * f n ≤
      C_head * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
    let r : ℝ := (2 : ℝ) ^ (3 - p / 2)
    have hr2 : 2 ≤ r := by
      rw [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) by simp]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hterm : ∀ n ∈ Finset.range i,
        (4 : ℝ)⁻¹ ^ (i - n) * f n =
          (A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2) * (2 : ℝ) ^ (-(i : ℝ))) *
            r ^ n := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hni : ¬ i ≤ n := not_le.mpr hn
      dsimp [f, S, O, A₀]
      rw [if_neg hni, inv_four_pow_eq]
      have hmul : 81 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * p) *
          (C_O * (2 : ℝ) ^ (2 * ((i - n : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ))) =
          (81 * C_O) * ((2 : ℝ) ^ (4 * δ * (i : ℝ)) * ((2 : ℝ) ^ (-(n : ℝ) * p) *
            ((2 : ℝ) ^ (2 * ((i - n : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ))))) := by ring
      rw [hmul, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 81 * C_O),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * δ * (i : ℝ))),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * p)),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ((i - n : ℕ) : ℝ))),
        sqrt_two_rpow, sqrt_two_rpow, sqrt_two_rpow, sqrt_two_rpow]
      have hsub : ((i - n : ℕ) : ℝ) = (i : ℝ) - (n : ℝ) := Nat.cast_sub (le_of_lt hn)
      have hpow_comb :
          (2 : ℝ) ^ (-((i - n : ℕ) : ℝ) * 2) * (2 : ℝ) ^ (n * 2) *
            (2 : ℝ) ^ (-(n : ℝ) * p / 2) * (2 : ℝ) ^ (2 * ((i - n : ℕ) : ℝ) / 2) =
          (2 : ℝ) ^ (-(i : ℝ)) * r ^ n := by
        dsimp [r]
        rw [← Real.rpow_natCast (2 : ℝ) (n * 2), Nat.cast_mul, Nat.cast_ofNat,
          ← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), hsub]
        congr 1; ring
      have h4 : 4 * δ * (i : ℝ) / 2 = 2 * δ * (i : ℝ) := by ring
      rw [h4]
      calc
        (2 : ℝ) ^ (-((i - n : ℕ) : ℝ) * 2) *
            ((2 : ℝ) ^ (n * 2) * (√(81 * C_O) * ((2 : ℝ) ^ (2 * δ * (i : ℝ)) *
              ((2 : ℝ) ^ (-(n : ℝ) * p / 2) *
                ((2 : ℝ) ^ (2 * ((i - n : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (-(n' : ℝ) / 2))))))
            = √(81 * C_O) * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2) *
              ((2 : ℝ) ^ (-((i - n : ℕ) : ℝ) * 2) * (2 : ℝ) ^ (n * 2) *
                (2 : ℝ) ^ (-(n : ℝ) * p / 2) * (2 : ℝ) ^ (2 * ((i - n : ℕ) : ℝ) / 2)) := by ring
        _ = √(81 * C_O) * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2) *
              ((2 : ℝ) ^ (-(i : ℝ)) * r ^ n) := by rw [hpow_comb]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq (by linarith : r ≠ 1)]
    have hgeom_le : (r ^ i - 1) / (r - 1) ≤ r ^ i := by
      rw [div_le_iff₀ (by linarith : 0 < r - 1)]
      nlinarith [pow_nonneg (by linarith : 0 ≤ r) i]
    have hri : (2 : ℝ) ^ (-(i : ℝ)) * r ^ i = (2 : ℝ) ^ ((i : ℝ) * (2 - p / 2)) := by
      dsimp [r]
      rw [← Real.rpow_natCast _ i, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hlo_pow : (2 : ℝ) ^ ((i : ℝ) * b) ≤ (2 * C_b * (2 : ℝ) ^ b) * (2 : ℝ) ^ (n' : ℝ) := by
      have h1 : (2 : ℝ) ^ (-(n' : ℝ) - 1) * ((2 : ℝ) ^ ((i : ℝ) * b) * (2 : ℝ) ^ ((n' : ℝ) + 1)) ≤
          C_b * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(i : ℝ) * b) *
            ((2 : ℝ) ^ ((i : ℝ) * b) * (2 : ℝ) ^ ((n' : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hn'_lo (by positivity)
      have hL : (2 : ℝ) ^ (-(n' : ℝ) - 1) * ((2 : ℝ) ^ ((i : ℝ) * b) * (2 : ℝ) ^ ((n' : ℝ) + 1)) =
          (2 : ℝ) ^ ((i : ℝ) * b) := by
        rw [mul_left_comm, ← Real.rpow_add (by norm_num)]
        have : -(n' : ℝ) - 1 + ((n' : ℝ) + 1) = 0 := by ring
        rw [this, Real.rpow_zero, mul_one]
      have hR : C_b * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(i : ℝ) * b) *
            ((2 : ℝ) ^ ((i : ℝ) * b) * (2 : ℝ) ^ ((n' : ℝ) + 1)) =
          (2 * C_b * (2 : ℝ) ^ b) * (2 : ℝ) ^ (n' : ℝ) := by
        have hcancel : (2 : ℝ) ^ (-(i : ℝ) * b) * (2 : ℝ) ^ ((i : ℝ) * b) = 1 := by
          rw [← Real.rpow_add (by norm_num)]
          have : -(i : ℝ) * b + (i : ℝ) * b = 0 := by ring
          rw [this, Real.rpow_zero]
        have hnp1 : (2 : ℝ) ^ ((n' : ℝ) + 1) = 2 * (2 : ℝ) ^ (n' : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
        calc
          C_b * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(i : ℝ) * b) *
              ((2 : ℝ) ^ ((i : ℝ) * b) * (2 : ℝ) ^ ((n' : ℝ) + 1))
              = C_b * (2 : ℝ) ^ b * ((2 : ℝ) ^ (-(i : ℝ) * b) * (2 : ℝ) ^ ((i : ℝ) * b)) *
                (2 : ℝ) ^ ((n' : ℝ) + 1) := by ring
          _ = C_b * (2 : ℝ) ^ b * 1 * (2 * (2 : ℝ) ^ (n' : ℝ)) := by rw [hcancel, hnp1]
          _ = (2 * C_b * (2 : ℝ) ^ b) * (2 : ℝ) ^ (n' : ℝ) := by ring
      linarith
    have hpow_e : (2 : ℝ) ^ ((i : ℝ) * (2 - p / 2)) ≤
        (2 * C_b * (2 : ℝ) ^ b) ^ e * (2 : ℝ) ^ ((n' : ℝ) * e) := by
      have hl : (2 : ℝ) ^ ((i : ℝ) * (2 - p / 2)) = ((2 : ℝ) ^ ((i : ℝ) * b)) ^ e := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1; dsimp [e]; field_simp [ne_of_gt (by linarith : 0 < b)]
      rw [hl]
      calc
        ((2 : ℝ) ^ ((i : ℝ) * b)) ^ e
            ≤ ((2 * C_b * (2 : ℝ) ^ b) * (2 : ℝ) ^ (n' : ℝ)) ^ e :=
          Real.rpow_le_rpow (by positivity) hlo_pow he0
        _ = (2 * C_b * (2 : ℝ) ^ b) ^ e * ((2 : ℝ) ^ (n' : ℝ)) ^ e :=
          Real.mul_rpow (by positivity) (by positivity)
        _ = (2 * C_b * (2 : ℝ) ^ b) ^ e * (2 : ℝ) ^ ((n' : ℝ) * e) := by
          rw [← Real.rpow_mul (by norm_num)]
    have hcombine : (2 : ℝ) ^ (-(n' : ℝ) / 2) * (2 : ℝ) ^ ((n' : ℝ) * e) =
        (2 : ℝ) ^ (-(n' : ℝ) * φ_p) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; dsimp [e, φ_p]; field_simp [ne_of_gt (by linarith : 0 < b)]; ring
    calc
      A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2) * (2 : ℝ) ^ (-(i : ℝ)) *
          ((r ^ i - 1) / (r - 1))
          ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2) * (2 : ℝ) ^ (-(i : ℝ)) *
            r ^ i := mul_le_mul_of_nonneg_left hgeom_le (by positivity)
      _ = A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2) *
            ((2 : ℝ) ^ (-(i : ℝ)) * r ^ i) := by ring
      _ = A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2) *
            (2 : ℝ) ^ ((i : ℝ) * (2 - p / 2)) := by rw [hri]
      _ ≤ A₀ * (2 : ℝ) ^ (2 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2) *
            ((2 * C_b * (2 : ℝ) ^ b) ^ e * (2 : ℝ) ^ ((n' : ℝ) * e)) :=
        mul_le_mul_of_nonneg_left hpow_e (by positivity)
      _ = C_head * (2 : ℝ) ^ (2 * δ * (i : ℝ)) *
            ((2 : ℝ) ^ (-(n' : ℝ) / 2) * (2 : ℝ) ^ ((n' : ℝ) * e)) := by dsimp [C_head]; ring
      _ = C_head * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
        rw [hcombine, mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
      _ ≤ C_head * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
        have hCh0 : 0 ≤ C_head := by dsimp [C_head]; positivity
        have h1 : C_head ≤ C_head * (i : ℝ) := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hfour_bound : (4 : ℝ)⁻¹ ^ i ≤
      1 * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) := by
    rw [inv_four_pow_eq, one_mul]
    have hexp : -(i : ℝ) * 2 ≤ 2 * δ * (i : ℝ) - (n' : ℝ) * φ_p := by
      have h1 : (n' : ℝ) * φ_p ≤ (2 + δ) * (i : ℝ) * (10 / 19) :=
        mul_le_mul (le_of_lt hn'_hi) hφ_le (le_of_lt hφ_pos) (by positivity)
      nlinarith
    have hpow : (2 : ℝ) ^ (-(i : ℝ) * 2) ≤ (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) by positivity]
  change (∑' n : ℕ, f (i + n)) + (∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * f n) +
      (4 : ℝ)⁻¹ ^ i ≤ (C_tail + C_head + 1) * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p)
  linarith

/-! ### Step 4: Ratio pairing, Markov inequality, and summing over layers -/

private lemma omega_cm_zero_null {k m : ℕ} (i : ℕ) (ω : Measure (Z k m)) [IsFiniteMeasure ω] :
    ω {y | cm i ω y = 0} = 0 := by
  have hsub : {y : Z k m | cm i ω y = 0} ⊆
      ⋃ q : (Fin k → ℤ) × (Fin m → ℤ),
        open scoped Classical in if ω (cube i q) = 0 then cube i q else ∅ := by
    classical
    intro y hy
    have h0 : ω (cube i (cell i y)) = 0 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ω (cube i (cell i y)))]
      change ENNReal.ofReal (cm i ω y) = 0
      rw [hy, ENNReal.ofReal_zero]
    exact Set.mem_iUnion.mpr ⟨cell i y, by rw [if_pos h0]; rfl⟩
  refine le_antisymm ((measure_mono hsub).trans (le_of_eq (measure_iUnion_null fun q ↦ ?_))) zero_le
  classical
  split_ifs with hq
  · exact hq
  · exact measure_empty

/-- The bad event in layer `n'` (written in terms of `F.psi` and `rhoPrime`). -/
private def badLayerEv (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (δ p b : ℝ) (i n' : ℕ) (θ : Θ) (B : Mat l 2) (z : Z 3 2) : Prop :=
  PA (F.join θ B) z ∈ layerSet F σ i n' θ B ∧
    cm i (F.psi σ θ B) (F.quo θ z) *
      (2 : ℝ) ^ (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * ((p + b - 4) / (2 * b)) + (n' : ℝ)) <
      cm i (rhoPrime F σ δ p i θ) (F.quo θ z)

private lemma measurableSet_inLayer_triple (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (i n' : ℕ) :
    MeasurableSet {r : (Θ × Mat l 2) × Z 3 2 |
      PA (F.join r.1.1 r.1.2) r.2 ∈ layerSet F σ i n' r.1.1 r.1.2} := by
  have heq : {r : (Θ × Mat l 2) × Z 3 2 |
      PA (F.join r.1.1 r.1.2) r.2 ∈ layerSet F σ i n' r.1.1 r.1.2} =
      ⋃ q : Fin 2 → ℤ,
        {r : (Θ × Mat l 2) × Z 3 2 | PA (F.join r.1.1 r.1.2) r.2 ∈ sq2 i q} ∩
        {r : (Θ × Mat l 2) × Z 3 2 | inLayer F σ i n' r.1.1 r.1.2 q} := by
    ext r
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, layerSet, sq2]
    constructor
    · intro h; exact ⟨c2 i (PA (F.join r.1.1 r.1.2) r.2), rfl, h⟩
    · rintro ⟨q, hq, hL⟩; rwa [hq]
  rw [heq]
  refine MeasurableSet.iUnion fun q ↦ ?_
  have hnu : Measurable fun r : (Θ × Mat l 2) × Z 3 2 ↦ nu F σ r.1.1 r.1.2 (sq2 i q) :=
    (measurable_nu_sq2 hF hσ i q).comp measurable_fst
  exact ((measurableSet_sq2 i q).preimage (measurable_PA_join hF)).inter
    ((measurableSet_lt measurable_const hnu).inter (measurableSet_le hnu measurable_const))

set_option maxHeartbeats 800000 in
private lemma measurableSet_badLayerEv (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (δ p b : ℝ) (i n' : ℕ) :
    MeasurableSet {r : (Θ × Mat l 2) × Z 3 2 | badLayerEv F σ δ p b i n' r.1.1 r.1.2 r.2} := by
  have h1 := measurableSet_inLayer_triple hF hσ i n'
  have hθ : Measurable fun r : (Θ × Mat l 2) × Z 3 2 ↦ r.1.1 :=
    measurable_comp_apply measurable_fst measurable_fst
  have hquo : Measurable fun r : (Θ × Mat l 2) × Z 3 2 ↦ F.quo r.1.1 r.2 :=
    measurable_comp_prod hF.quo_meas hθ measurable_snd
  have hpsi : Measurable fun r : (Θ × Mat l 2) × Z 3 2 ↦
      cm i (F.psi σ r.1.1 r.1.2) (F.quo r.1.1 r.2) :=
    measurable_comp_prod (measurable_cm_psi hF hσ i) measurable_fst hquo
  have hrho : Measurable fun r : (Θ × Mat l 2) × Z 3 2 ↦
      cm i (rhoPrime F σ δ p i r.1.1) (F.quo r.1.1 r.2) :=
    measurable_comp_prod (measurable_cm_rhoPrime hF hσ h0 δ p i) hθ hquo
  unfold badLayerEv
  exact measurableSet_and h1 (measurableSet_lt
    (hpsi.mul_const ((2 : ℝ) ^ (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * ((p + b - 4) / (2 * b)) + (n' : ℝ))))
    hrho)

set_option maxHeartbeats 1600000 in
private lemma polyExc_bad_layer (hF : IsFib F) (hD : FiveData K σ d b C)
    (hb : 19 / 10 ≤ b) (hb2 : b ≤ 2) {δ p : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hp2 : 2 < p) (hpl : p ≤ (l : ℝ) + 2) (hpb : 4 < p + b) :
    PolyExc fun i ↦ F.prob σ fun θ B z ↦
      ∃ n' ∈ Finset.range ⌈(2 + δ) * (i : ℝ)⌉₊, badLayerEv F σ δ p b i n' θ B z := by
  have hl1 : 1 ≤ l := hF.dims.2.2
  have hl2 : l ≤ 2 := by have := hF.dims; omega
  have hp4 : p ≤ 4 := by
    have : (l : ℝ) ≤ 2 := by exact_mod_cast hl2
    linarith
  let C_b : ℝ := max C 1
  let C_O : ℝ := max C_b 9
  have hCb : 0 < C_b := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCO : 0 < C_O := lt_of_lt_of_le (by norm_num) (le_max_right C_b 9)
  obtain ⟨C_PA, hCPA0, hPA⟩ := pairing_avg hl1 (by omega : 1 ≤ 2) 1 16 (by norm_num) (by norm_num)
  obtain ⟨C_RP, hCRP0, hRP⟩ := ratio_pairing l 2 1
  obtain ⟨C_sum, hCsum0, hsum_bd⟩ :=
    pairing_sum_bound hδ hδ1 hb hb2 hp2 hp4 hpb hCb hCO
  obtain ⟨C_sq, hCsq0, hsq⟩ := sq_mul_two_rpow_le (show 0 < δ / 2 by linarith)
  let φ_p : ℝ := (p + b - 4) / (2 * b)
  let C_layer : ℝ := 2 * C_RP * C_PA * C_sum
  have hClayer0 : 0 ≤ C_layer := by dsimp [C_layer]; positivity
  let C_final : ℝ := 4 * (8 : ℝ) ^ 7 * C_layer * C_sq
  refine polyExc_of_eventually (i₀ := 1) (M := (8 : ℝ) ^ 7 * 16) (by positivity)
    (fun i ↦ prob_le_const hF hD.test.mass_le hD.test.chart _) (show 0 < δ / 2 by linarith)
    (C₀ := C_final) fun i hi ↦ ?_
  have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  let Rng : Finset ℕ := Finset.range ⌈(2 + δ) * (i : ℝ)⌉₊
  have hlayer_bound : ∀ θ ∈ Theta0 F, ∀ n' ∈ Rng,
      ∫⁻ B in box l 2 1, σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z} ≤
        ENNReal.ofReal (C_layer * (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
    intro θ hθ n' hn'
    have hn'_lt : (n' : ℝ) < (2 + δ) * (i : ℝ) := Nat.lt_ceil.mp (Finset.mem_range.mp hn')
    by_cases hsmall : C_b * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(i : ℝ) * b) < (2 : ℝ) ^ (-(n' : ℝ) - 1)
    · have hzero : ∀ B : Mat l 2, σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z} = 0 := by
        intro B
        have hemp : {z | badLayerEv F σ δ p b i n' θ B z} = ∅ := by
          ext z
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
          intro h
          have he := layerSet_empty_of_small_n' (F := F) hD (by linarith) i n' θ B hsmall
          have hmem := h.1
          rw [he] at hmem
          exact hmem
        simp [hemp]
      simp [hzero]
    · have hn'_lo : (2 : ℝ) ^ (-(n' : ℝ) - 1) ≤ C_b * (2 : ℝ) ^ b * (2 : ℝ) ^ (-(i : ℝ) * b) :=
        le_of_not_gt hsmall
      let μ : Measure (Z l 2) := rhoPrime F σ δ p i θ
      have hμ_univ : μ univ ≤ ENNReal.ofReal 16 :=
        (Measure.restrict_le_self _).trans (out_univ_le_good hF hD.test.mass_le hD.test.chart hθ.1)
      haveI : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ_univ ENNReal.ofReal_lt_top⟩
      let τ : ProbabilityTheory.Kernel (Mat l 2) (Z l 2) := layerKernel hF hD.test.mass_le θ i n'
      let S : ℕ → ℝ := fun m ↦ 81 * (2 : ℝ) ^ (4 * δ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)
      let O : ℕ → ℝ := fun m ↦
        if i ≤ m then C_O * min ((2 : ℝ) ^ (-(m : ℝ) * b)) ((2 : ℝ) ^ (-(n' : ℝ)))
        else C_O * (2 : ℝ) ^ (2 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ))
      obtain ⟨hSumm, hSumLe⟩ := hsum_bd i n' hi hn'_lt hn'_lo
      have hPA_app : ∫⁻ B in box l 2 1,
          ENNReal.ofReal (J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA B)) ((τ B).map (PA B))) ≤
          ENNReal.ofReal (C_PA * (C_sum * (i : ℝ) *
            (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p))) := by
        let lam : Measure (Mat l 2) := (volume : Measure (Mat l 2)).restrict (box l 2 1)
        have hlam_univ : lam univ ≤ ENNReal.ofReal 16 := by
          rw [Measure.restrict_apply_univ]
          exact volume_box_l2_le hF
        have hlam_le : ∀ f : Mat l 2 → ℝ≥0∞, Measurable f →
            ∫⁻ B, f B ∂lam ≤ 8 * ∫⁻ A in box l 2 1, f A := by
          intro f _
          calc
            ∫⁻ B, f B ∂lam = 1 * ∫⁻ A in box l 2 1, f A := (one_mul _).symm
            _ ≤ 8 * ∫⁻ A in box l 2 1, f A := mul_le_mul' (by norm_num) le_rfl
        have hK' : IsCompact (F.quo θ '' K) := hD.compact.image (continuous_quo hF θ)
        have hμK' : μ (F.quo θ '' K)ᶜ = 0 :=
          le_antisymm ((Measure.restrict_le_self _).trans (out_compl_image_K hF hD θ).le) zero_le
        have hτ_univ : ∀ B, τ B univ ≤ ENNReal.ofReal 16 := by
          intro B
          calc
            τ B univ ≤ F.psi σ θ B univ := by
              dsimp [τ]; rw [layerKernel_apply]; exact Measure.restrict_le_self _
            _ = σ (F.join θ B) univ := by
              rw [Fib.psi, Measure.map_apply (continuous_quo hF θ).measurable MeasurableSet.univ,
                Set.preimage_univ]
            _ ≤ 1 := hD.test.mass_le _
            _ ≤ ENNReal.ofReal 16 := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by norm_num)
        have hτ_car : ∀ B, ∃ G, IsCompact G ∧ G ⊆ sing B (F.quo θ '' K) ∧ τ B Gᶜ = 0 :=
          layerKernel_carrier hF hD θ i n'
        have hS_bd : ∀ n, 0 ≤ S n ∧ ∀ x, μ (Metric.closedBall x ((2 : ℝ)⁻¹ ^ n)) ≤ ENNReal.ofReal (S n) :=
          fun n ↦ ⟨by dsimp [S]; positivity, fun x ↦ rhoPrime_ball_bound hF hD.test.mass_le hD.test.chart hδ hp4 hθ.1 n x⟩
        have hO_bd : ∀ n, 0 ≤ O n ∧ ∀ B y, ((τ B).map (PA B)) (Metric.closedBall y ((2 : ℝ)⁻¹ ^ n)) ≤
            ENNReal.ofReal (O n) := fun n ↦ ⟨by
              dsimp [O]; split_ifs
              · exact mul_nonneg (le_of_lt hCO) (le_min (by positivity) (by positivity))
              · exact mul_nonneg (mul_nonneg (le_of_lt hCO) (by positivity)) (by positivity),
            fun B y ↦ layerKernel_ball_bound hF hD θ i n' B n y⟩
        have hFrost : ∃ d' β P : ℝ, ((2 : ℕ) : ℝ) < d' ∧ d' ≤ (l : ℝ) + ((2 : ℕ) : ℝ) ∧
            0 ≤ β ∧ β ≤ ((2 : ℕ) : ℝ) ∧ 2 * ((2 : ℕ) : ℝ) < d' + β ∧
            Frost μ d' P ∧ ∀ B, Frost ((τ B).map (PA B)) β P := by
          let P : ℝ := max C_b (81 * 16 * (2 : ℝ) ^ (4 * δ * (i : ℝ)))
          refine ⟨p, b, P, by push_cast; exact hp2, by push_cast; exact hpl,
            by linarith, by push_cast; exact hb2, by push_cast; linarith, ?_, ?_⟩
          · intro x r hr
            refine (rhoPrime_frost hF hD.test.mass_le hD.test.chart hδ (by linarith) hp4 hθ.1 x r hr).trans ?_
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          · intro B y r hr
            dsimp [τ]
            rw [layerKernel_map_PA]
            refine (Measure.restrict_le_self _).trans ?_
            refine (hD.base (F.join θ B) y r hr).trans ?_
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact (le_max_left C 1).trans (le_max_left _ _)
        have hmain := hPA (Mat l 2) lam id τ μ (F.quo θ '' K) S O hlam_univ measurable_id hlam_le
          hK' hμK' hμ_univ hτ_univ hτ_car hS_bd hO_bd hFrost hSumm i
        exact hmain.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hSumLe hCPA0))
      let T_thr : ℝ := (2 : ℝ) ^ (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p + (n' : ℝ))
      let lam_m : ℝ := (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p)
      have hlam_pos : 0 < lam_m := by dsimp [lam_m]; positivity
      have hT_mul : T_thr * (2 : ℝ) ^ (-(n' : ℝ) - 1) = lam_m := by
        dsimp [T_thr, lam_m]
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hpt_B : ∀ B ∈ box l 2 1,
          ENNReal.ofReal lam_m * σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z} ≤
            ENNReal.ofReal (C_RP * (2 : ℝ) ^ (-(i : ℝ) * 2)) *
              ENNReal.ofReal (J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA B)) ((τ B).map (PA B))) := by
        intro B hB
        let ω : Measure (Z l 2) := τ B
        have hpsi_univ : F.psi σ θ B univ ≤ 1 := by
          rw [Fib.psi, Measure.map_apply (continuous_quo hF θ).measurable MeasurableSet.univ,
            Set.preimage_univ]
          exact hD.test.mass_le _
        haveI : IsFiniteMeasure (F.psi σ θ B) :=
          ⟨lt_of_le_of_lt hpsi_univ ENNReal.one_lt_top⟩
        have hω_le_psi : ω ≤ F.psi σ θ B := by
          dsimp [ω, τ]; rw [layerKernel_apply]; exact Measure.restrict_le_self
        haveI : IsFiniteMeasure ω :=
          ⟨lt_of_le_of_lt (hω_le_psi univ) (measure_lt_top (F.psi σ θ B) univ)⟩
        let E_psi : Set (Z l 2) :=
          {y | PA B y ∈ layerSet F σ i n' θ B ∧ cm i (F.psi σ θ B) y * T_thr < cm i μ y}
        have hE_psi_meas : MeasurableSet E_psi :=
          measurableSet_and
            (measurableSet_preimage_mem (measurableSet_layerSet i n' θ B) (continuous_PA_single B).measurable)
            (measurableSet_lt ((measurable_cm_fixed i (F.psi σ θ B)).mul_const T_thr)
              (measurable_cm_fixed i μ))
        let E_good : Set (Z l 2) := E_psi \ {y | cm i ω y = 0}
        have hE_good_meas : MeasurableSet E_good :=
          hE_psi_meas.diff ((measurableSet_singleton (0 : ℝ)).preimage (measurable_cm_fixed i ω))
        have hmeas_eq : σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z} ≤ ω E_good := by
          have hpre : {z | badLayerEv F σ δ p b i n' θ B z} = F.quo θ ⁻¹' E_psi := by
            ext z
            simp [badLayerEv, E_psi, hF.PA_quo θ B z, T_thr, φ_p, μ]
          rw [hpre, ← Measure.map_apply (continuous_quo hF θ).measurable hE_psi_meas]
          have h1 : F.psi σ θ B E_psi = ω E_psi := by
            dsimp [ω, τ]
            rw [layerKernel_apply, Measure.restrict_apply hE_psi_meas]
            have hsub : E_psi ⊆ PA B ⁻¹' layerSet F σ i n' θ B := fun _ hy ↦ hy.1
            rw [Set.inter_eq_left.mpr hsub]
          rw [← Fib.psi, h1]
          have hcov : E_psi ⊆ E_good ∪ {y | cm i ω y = 0} := fun y hy ↦ by
            by_cases h0 : cm i ω y = 0
            · exact Or.inr h0
            · exact Or.inl ⟨hy, h0⟩
          calc
            ω E_psi ≤ ω E_good + ω {y | cm i ω y = 0} :=
              (measure_mono hcov).trans (measure_union_le _ _)
            _ = ω E_good := by rw [omega_cm_zero_null i ω, add_zero]
        have hlower : ∀ y ∈ E_good,
            lam_m ≤ μ.real (cube i (cell i y)) / ω.real (cube i (cell i y)) *
              (ω.map (PA B)).real (Metric.closedBall (PA B y) (4 * (2 : ℝ)⁻¹ ^ i)) := by
          intro y hy
          have hω_pos : 0 < cm i ω y :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy.2)
          have hω_le : cm i ω y ≤ cm i (F.psi σ θ B) y :=
            ENNReal.toReal_mono (measure_ne_top (F.psi σ θ B) _) (hω_le_psi _)
          have hrat : T_thr ≤ cm i μ y / cm i ω y := by
            rw [le_div_iff₀ hω_pos, mul_comm]
            have hlt : cm i (F.psi σ θ B) y * T_thr < cm i μ y := hy.1.2
            have hmul : cm i ω y * T_thr ≤ cm i (F.psi σ θ B) y * T_thr :=
              mul_le_mul_of_nonneg_right hω_le (by dsimp [T_thr]; positivity)
            linarith
          have hball : (2 : ℝ) ^ (-(n' : ℝ) - 1) ≤
              (ω.map (PA B)).real (Metric.closedBall (PA B y) (4 * (2 : ℝ)⁻¹ ^ i)) := by
            have hmap : ω.map (PA B) = (nu F σ θ B).restrict (layerSet F σ i n' θ B) :=
              layerKernel_map_PA hF hD.test.mass_le θ i n' B
            rw [hmap]
            haveI : IsFiniteMeasure (nu F σ θ B) := by
              refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
              rw [nu, Measure.map_apply (continuous_PA_single _).measurable MeasurableSet.univ,
                Set.preimage_univ]
              exact hD.test.mass_le _
            have hsq_sub_L : sq2 i (c2 i (PA B y)) ⊆ layerSet F σ i n' θ B := by
              intro x hx
              have hcy : c2 i x = c2 i (PA B y) := hx
              simpa [layerSet, hcy] using hy.1.1
            have hsq_sub_B : sq2 i (c2 i (PA B y)) ⊆ Metric.closedBall (PA B y) (4 * (2 : ℝ)⁻¹ ^ i) :=
              sq2_subset_closedBall_four i (PA B y)
            have hmeas_lt : ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ) - 1)) ≤
                (nu F σ θ B).restrict (layerSet F σ i n' θ B)
                  (Metric.closedBall (PA B y) (4 * (2 : ℝ)⁻¹ ^ i)) := by
              calc
                ENNReal.ofReal ((2 : ℝ) ^ (-(n' : ℝ) - 1))
                    ≤ nu F σ θ B (sq2 i (c2 i (PA B y))) := le_of_lt hy.1.1.1
                _ = (nu F σ θ B).restrict (layerSet F σ i n' θ B) (sq2 i (c2 i (PA B y))) := by
                  rw [Measure.restrict_apply (measurableSet_sq2 i _),
                    Set.inter_eq_left.mpr hsq_sub_L]
                _ ≤ (nu F σ θ B).restrict (layerSet F σ i n' θ B)
                      (Metric.closedBall (PA B y) (4 * (2 : ℝ)⁻¹ ^ i)) :=
                  measure_mono hsq_sub_B
            have hne : (nu F σ θ B).restrict (layerSet F σ i n' θ B)
                (Metric.closedBall (PA B y) (4 * (2 : ℝ)⁻¹ ^ i)) ≠ ⊤ :=
              measure_ne_top _ _
            rw [← ENNReal.ofReal_toReal hne] at hmeas_lt
            exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hmeas_lt
          calc
            lam_m = T_thr * (2 : ℝ) ^ (-(n' : ℝ) - 1) := hT_mul.symm
            _ ≤ (cm i μ y / cm i ω y) *
                (ω.map (PA B)).real (Metric.closedBall (PA B y) (4 * (2 : ℝ)⁻¹ ^ i)) :=
              mul_le_mul hrat hball (by positivity) (div_nonneg ENNReal.toReal_nonneg (le_of_lt hω_pos))
        have hgE_J : gE ((2 : ℝ)⁻¹ ^ i) (μ.map (PA B)) (ω.map (PA B)) =
            (2 : ℝ) ^ (-(i : ℝ) * 2) * J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA B)) (ω.map (PA B)) := by
          unfold J
          simp only [Nat.cast_ofNat]
          rw [← mul_assoc, inv_two_pow_rpow_sc, ← Real.rpow_add (by norm_num)]
          have hexp : -(i : ℝ) * 2 + -(i : ℝ) * -(2 : ℝ) = 0 := by ring
          rw [hexp, Real.rpow_zero, one_mul]
        calc
          ENNReal.ofReal lam_m * σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z}
              ≤ ENNReal.ofReal lam_m * ω E_good := mul_le_mul' le_rfl hmeas_eq
          _ = ∫⁻ _y in E_good, ENNReal.ofReal lam_m ∂ω := by
            rw [lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ∫⁻ y in E_good, ENNReal.ofReal (μ.real (cube i (cell i y)) / ω.real (cube i (cell i y)) *
                (ω.map (PA B)).real (Metric.closedBall (PA B y) (4 * (2 : ℝ)⁻¹ ^ i))) ∂ω :=
            lintegral_mono_ae ((ae_restrict_mem hE_good_meas).mono fun y hy ↦
              ENNReal.ofReal_le_ofReal (hlower y hy))
          _ ≤ ∫⁻ y, ENNReal.ofReal (μ.real (cube i (cell i y)) / ω.real (cube i (cell i y)) *
                (ω.map (PA B)).real (Metric.closedBall (PA B y) (4 * (2 : ℝ)⁻¹ ^ i))) ∂ω :=
            lintegral_mono' Measure.restrict_le_self le_rfl
          _ ≤ ENNReal.ofReal (C_RP * gE ((2 : ℝ)⁻¹ ^ i) (μ.map (PA B)) (ω.map (PA B))) :=
            hRP B hB μ ω i
          _ = ENNReal.ofReal (C_RP * (2 : ℝ) ^ (-(i : ℝ) * 2)) *
                ENNReal.ofReal (J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA B)) (ω.map (PA B))) := by
            rw [hgE_J, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      have hmul_int : ENNReal.ofReal lam_m *
          ∫⁻ B in box l 2 1, σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z} ≤
          ENNReal.ofReal (C_RP * C_PA * C_sum * (i : ℝ) *
            (2 : ℝ) ^ (-(i : ℝ) * (2 - 2 * δ) - (n' : ℝ) * φ_p)) := by
        calc
          ENNReal.ofReal lam_m *
              ∫⁻ B in box l 2 1, σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z}
              = ∫⁻ B in box l 2 1,
                ENNReal.ofReal lam_m * σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z} :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
          _ ≤ ∫⁻ B in box l 2 1,
                ENNReal.ofReal (C_RP * (2 : ℝ) ^ (-(i : ℝ) * 2)) *
                  ENNReal.ofReal (J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA B)) ((τ B).map (PA B))) :=
            lintegral_mono_ae ((ae_restrict_mem (measurableSet_box l 2 1)).mono hpt_B)
          _ = ENNReal.ofReal (C_RP * (2 : ℝ) ^ (-(i : ℝ) * 2)) *
                ∫⁻ B in box l 2 1,
                  ENNReal.ofReal (J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA B)) ((τ B).map (PA B))) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (C_RP * (2 : ℝ) ^ (-(i : ℝ) * 2)) *
                ENNReal.ofReal (C_PA * (C_sum * (i : ℝ) *
                  (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p))) :=
            mul_le_mul' le_rfl hPA_app
          _ = ENNReal.ofReal (C_RP * C_PA * C_sum * (i : ℝ) *
                (2 : ℝ) ^ (-(i : ℝ) * (2 - 2 * δ) - (n' : ℝ) * φ_p)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hexp : (2 : ℝ) ^ (-(i : ℝ) * 2) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p) =
                (2 : ℝ) ^ (-(i : ℝ) * (2 - 2 * δ) - (n' : ℝ) * φ_p) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            calc
              C_RP * (2 : ℝ) ^ (-(i : ℝ) * 2) *
                  (C_PA * (C_sum * (i : ℝ) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p)))
                  = C_RP * C_PA * C_sum * (i : ℝ) *
                    ((2 : ℝ) ^ (-(i : ℝ) * 2) * (2 : ℝ) ^ (2 * δ * (i : ℝ) - (n' : ℝ) * φ_p)) := by ring
              _ = _ := by rw [hexp]
      have hlam_ne0 : ENNReal.ofReal lam_m ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hlam_pos)
      have hdiv : lam_m⁻¹ * (C_RP * C_PA * C_sum * (i : ℝ) *
          (2 : ℝ) ^ (-(i : ℝ) * (2 - 2 * δ) - (n' : ℝ) * φ_p)) =
          C_layer * (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * δ) := by
        dsimp [lam_m, C_layer]
        rw [mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num)]
        have h1 : (2 : ℝ) ^ (-(-1 : ℝ)) = 2 := by norm_num
        have h2 : (2 : ℝ) ^ (-(-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p)) *
            (2 : ℝ) ^ (-(i : ℝ) * (2 - 2 * δ) - (n' : ℝ) * φ_p) =
            (2 : ℝ) ^ (-(i : ℝ) * δ) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        rw [h1]
        calc
          2 * (2 : ℝ) ^ (-(-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p)) *
              (C_RP * C_PA * C_sum * (i : ℝ) *
                (2 : ℝ) ^ (-(i : ℝ) * (2 - 2 * δ) - (n' : ℝ) * φ_p))
              = 2 * C_RP * C_PA * C_sum * (i : ℝ) *
                ((2 : ℝ) ^ (-(-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p)) *
                  (2 : ℝ) ^ (-(i : ℝ) * (2 - 2 * δ) - (n' : ℝ) * φ_p)) := by ring
          _ = _ := by rw [h2]
      calc
        ∫⁻ B in box l 2 1, σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z}
            = (ENNReal.ofReal lam_m)⁻¹ * (ENNReal.ofReal lam_m *
                ∫⁻ B in box l 2 1, σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hlam_ne0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal lam_m)⁻¹ *
              ENNReal.ofReal (C_RP * C_PA * C_sum * (i : ℝ) *
                (2 : ℝ) ^ (-(i : ℝ) * (2 - 2 * δ) - (n' : ℝ) * φ_p)) :=
          mul_le_mul' le_rfl hmul_int
        _ = ENNReal.ofReal (C_layer * (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
          rw [← ENNReal.ofReal_inv_of_pos hlam_pos, ← ENNReal.ofReal_mul (by positivity), hdiv]
  have hmeas_inner : ∀ n', Measurable fun r : Θ × Mat l 2 ↦
      σ (F.join r.1 r.2) {z | badLayerEv F σ δ p b i n' r.1 r.2 z} := fun n' ↦
    measurable_sigma_join_set hF hD.test.mass_le
      (measurableSet_badLayerEv hF hD.test.mass_le hD.test.chart δ p b i n')
  rw [prob_eq_Theta0_box hF hD.test.chart]
  have hRng_card : (Rng.card : ℝ) ≤ 4 * (i : ℝ) := by
    rw [Finset.card_range]
    have h1 : (⌈(2 + δ) * (i : ℝ)⌉₊ : ℝ) < (2 + δ) * (i : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith
  calc
    ∫⁻ θ in Theta0 F, (∫⁻ B in box l 2 1,
        σ (F.join θ B) {z | ∃ n' ∈ Rng, badLayerEv F σ δ p b i n' θ B z}) ∂F.dir
        ≤ ∫⁻ θ in Theta0 F, (∫⁻ B in box l 2 1,
            ∑ n' ∈ Rng, σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z}) ∂F.dir := by
      refine lintegral_mono fun θ ↦ lintegral_mono fun B ↦ ?_
      have hunion : {z | ∃ n' ∈ Rng, badLayerEv F σ δ p b i n' θ B z} =
          ⋃ n' ∈ Rng, {z | badLayerEv F σ δ p b i n' θ B z} := by
        ext z; simp
      rw [hunion]
      exact measure_biUnion_finset_le Rng _
    _ = ∫⁻ θ in Theta0 F, (∑ n' ∈ Rng,
          ∫⁻ B in box l 2 1, σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z}) ∂F.dir := by
      congr 1; funext θ
      exact lintegral_sum_finset Rng fun n' _ ↦
        measurable_comp_mk_left (hmeas_inner n') θ
    _ = ∑ n' ∈ Rng, ∫⁻ θ in Theta0 F,
          (∫⁻ B in box l 2 1, σ (F.join θ B) {z | badLayerEv F σ δ p b i n' θ B z}) ∂F.dir :=
      lintegral_sum_finset Rng fun n' _ ↦ (hmeas_inner n').lintegral_prod_right'
    _ ≤ ∑ _n' ∈ Rng, ∫⁻ _θ in Theta0 F,
          ENNReal.ofReal (C_layer * (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * δ)) ∂F.dir :=
      Finset.sum_le_sum fun n' hn' ↦
        lintegral_mono_ae ((ae_restrict_mem (measurableSet_Theta0 hF)).mono fun θ hθ ↦
          hlayer_bound θ hθ n' hn')
    _ = (Rng.card : ℝ≥0∞) * (ENNReal.ofReal (C_layer * (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * δ)) *
          F.dir (Theta0 F)) := by
      simp [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (4 * (i : ℝ)) *
          (ENNReal.ofReal (C_layer * (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * δ)) *
            ENNReal.ofReal ((8 : ℝ) ^ 7)) := by
      refine mul_le_mul' ?_ (mul_le_mul' le_rfl (dir_Theta0_le hF))
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hRng_card
    _ ≤ ENNReal.ofReal (C_final * (2 : ℝ) ^ (-(i : ℝ) * (δ / 2))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsplit : (2 : ℝ) ^ (-(i : ℝ) * δ) =
          (2 : ℝ) ^ (-(i : ℝ) * (δ / 2)) * (2 : ℝ) ^ (-(i : ℝ) * (δ / 2)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hsq_i : (i : ℝ) ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * (δ / 2)) ≤ C_sq := hsq i
      calc
        4 * (i : ℝ) * (C_layer * (i : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * δ) * (8 : ℝ) ^ 7)
            = 4 * (8 : ℝ) ^ 7 * C_layer *
              ((i : ℝ) ^ 2 * (2 : ℝ) ^ (-(i : ℝ) * (δ / 2))) *
              (2 : ℝ) ^ (-(i : ℝ) * (δ / 2)) := by rw [hsplit]; ring
        _ ≤ 4 * (8 : ℝ) ^ 7 * C_layer * C_sq * (2 : ℝ) ^ (-(i : ℝ) * (δ / 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_i (by positivity)) (by positivity)

/-! ### Step 5: Final assembly -/

set_option maxHeartbeats 800000 in
/-- Up to a loss `ε > 0` and polynomial exceptions, if `a + b > 4`:
`E + B ≥ s - l + (a+b)/2 + (B-b)(a+b-4)/(2b)` for the worst value `B = 2`:
the mass in the quotient is at most `r^{(a+b-4)/b}` times the mass of the single test. -/
theorem second_comparison (hF : IsFib F) (hD : FiveData K σ d b C) (hb : 19 / 10 ≤ b) (hb2 : b ≤ 2)
    {a : ℝ} (ha : F.Low σ a) (hal : a ≤ (l : ℝ) + 2) (hpos : 4 < a + b) {ε : ℝ} (hε : 0 < ε) :
    PolyExc fun i ↦ F.prob σ fun θ B z ↦
      cm i (F.psi σ θ B) (F.quo θ z) * (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε)) <
        cm i (F.out σ θ) (F.quo θ z) := by
  have hl2 : l ≤ 2 := by have := hF.dims; omega
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  let δ : ℝ := min (min ((a + b - 4) / 2) (1 / 10)) (ε / 10)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have hδ_ab : δ ≤ (a + b - 4) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_10 : δ ≤ 1 / 10 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_ε : δ ≤ ε / 10 := min_le_right _ _
  let p : ℝ := a - δ
  have hp_lt_a : p < a := by dsimp [p]; linarith
  have hpl : p ≤ (l : ℝ) + 2 := by dsimp [p]; linarith
  have hp4 : p ≤ 4 := by
    have : (l : ℝ) ≤ 2 := by exact_mod_cast hl2
    dsimp [p]; linarith
  have hpb : 4 < p + b := by dsimp [p]; linarith
  have hp2 : 2 < p := by dsimp [p]; linarith
  let φ_p : ℝ := (p + b - 4) / (2 * b)
  have hφ_pos : 0 < φ_p := div_pos (by linarith) (by linarith)
  have hφ_le_one : φ_p ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2 * b)).mpr (by linarith)
  let Ev1 : ℕ → Θ → Mat l 2 → Z 3 2 → Prop := fun i θ _ z ↦
    cm i (rhoPrime F σ δ p i θ) (F.quo θ z) < (1 / 2 : ℝ) * cm i (F.out σ θ) (F.quo θ z)
  let Ev2 : ℕ → Θ → Mat l 2 → Z 3 2 → Prop := fun i θ B z ↦
    nu F σ θ B (sq2 i (c2 i (PA (F.join θ B) z))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(2 + δ) * (i : ℝ)))
  let Ev3 : ℕ → Θ → Mat l 2 → Z 3 2 → Prop := fun i θ B z ↦
    ∃ n' ∈ Finset.range ⌈(2 + δ) * (i : ℝ)⌉₊, badLayerEv F σ δ p b i n' θ B z
  have hP1 : PolyExc fun i ↦ F.prob σ (Ev1 i) :=
    polyExc_bad_trunc hF hD.test.mass_le hD.test.chart ha hp_lt_a hδ
  have hP2 : PolyExc fun i ↦ F.prob σ (Ev2 i) :=
    polyExc_small_cell hF hD hδ
  have hP3 : PolyExc fun i ↦ F.prob σ (Ev3 i) :=
    polyExc_bad_layer hF hD hb hb2 hδ hδ_10 hp2 hpl hpb
  obtain ⟨κ, C_all, hκ, hall⟩ := polyExc_add hP1 (polyExc_add hP2 hP3)
  let i₀ : ℕ := max 1 ⌈2 / ε⌉₊
  refine polyExc_of_eventually (i₀ := i₀) (M := (8 : ℝ) ^ 7 * 16) (by positivity)
    (fun i ↦ prob_le_const hF hD.test.mass_le hD.test.chart _) hκ (C₀ := C_all) fun i hi ↦ ?_
  have hi_eps : 2 / ε ≤ (i : ℝ) := Nat.ceil_le.mp (le_trans (le_max_right _ _) hi)
  have h1_le_ieps : 1 ≤ (i : ℝ) * (ε / 2) := by
    have := mul_le_mul_of_nonneg_right hi_eps (show 0 ≤ ε / 2 by linarith)
    have hcancel : 2 / ε * (ε / 2) = 1 := by
      rw [div_mul_div_comm, mul_comm 2 ε, div_self (ne_of_gt (by positivity))]
    linarith
  have himp : ∀ θ B z,
      cm i (F.psi σ θ B) (F.quo θ z) * (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε)) <
        cm i (F.out σ θ) (F.quo θ z) →
      Ev1 i θ B z ∨ (Ev2 i θ B z ∨ Ev3 i θ B z) := by
    intro θ B z htarget
    by_contra hnot
    have h1 : ¬ Ev1 i θ B z := fun h ↦ hnot (Or.inl h)
    have h2 : ¬ Ev2 i θ B z := fun h ↦ hnot (Or.inr (Or.inl h))
    have h3 : ¬ Ev3 i θ B z := fun h ↦ hnot (Or.inr (Or.inr h))
    have h1' : (1 / 2 : ℝ) * cm i (F.out σ θ) (F.quo θ z) ≤
        cm i (rhoPrime F σ δ p i θ) (F.quo θ z) := le_of_not_gt h1
    have h2' : ENNReal.ofReal ((2 : ℝ) ^ (-(2 + δ) * (i : ℝ))) <
        nu F σ θ B (sq2 i (c2 i (PA (F.join θ B) z))) := lt_of_not_ge h2
    have hnu_le_one : nu F σ θ B (sq2 i (c2 i (PA (F.join θ B) z))) ≤ 1 := by
      calc
        nu F σ θ B (sq2 i (c2 i (PA (F.join θ B) z))) ≤ nu F σ θ B univ :=
          measure_mono (subset_univ _)
        _ = σ (F.join θ B) univ := by
          rw [nu, Measure.map_apply (continuous_PA_single _).measurable MeasurableSet.univ,
            Set.preimage_univ]
        _ ≤ 1 := hD.test.mass_le _
    have hnu_ne_top : nu F σ θ B (sq2 i (c2 i (PA (F.join θ B) z))) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hnu_le_one ENNReal.one_lt_top)
    let x : ℝ := (nu F σ θ B).real (sq2 i (c2 i (PA (F.join θ B) z)))
    have hx_le1 : x ≤ 1 := by
      have : ENNReal.ofReal x ≤ ENNReal.ofReal 1 := by
        simpa [x, Measure.real, ENNReal.ofReal_toReal hnu_ne_top] using hnu_le_one
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp this
    have hx_gt : (2 : ℝ) ^ (-(2 + δ) * (i : ℝ)) < x := by
      have hltE : ENNReal.ofReal ((2 : ℝ) ^ (-(2 + δ) * (i : ℝ))) < ENNReal.ofReal x := by
        simpa [x, Measure.real, ENNReal.ofReal_toReal hnu_ne_top] using h2'
      have hx_pos' : 0 < x := by
        by_contra hx0
        have hzero : ENNReal.ofReal x = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hx0)
        rw [hzero] at hltE
        exact not_lt_of_ge zero_le hltE
      exact (ENNReal.ofReal_lt_ofReal_iff hx_pos').mp hltE
    have hx_pos : 0 < x := lt_trans (by positivity) hx_gt
    obtain ⟨n', hn'_lo, hn'_hi⟩ := exists_layer_of_pos_le_one hx_pos hx_le1
    have hmem_layer : PA (F.join θ B) z ∈ layerSet F σ i n' θ B := by
      refine ⟨?_, ?_⟩
      · rw [← ENNReal.ofReal_toReal hnu_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr hn'_lo
      · rw [← ENNReal.ofReal_toReal hnu_ne_top]
        exact ENNReal.ofReal_le_ofReal hn'_hi
    have hn'_lt : (n' : ℝ) < (2 + δ) * (i : ℝ) := by
      have hpow_lt : (2 : ℝ) ^ (-(2 + δ) * (i : ℝ)) < (2 : ℝ) ^ (-(n' : ℝ)) :=
        lt_of_lt_of_le hx_gt hn'_hi
      have hexp_lt : -(2 + δ) * (i : ℝ) < -(n' : ℝ) :=
        (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
      linarith
    have hn'_mem : n' ∈ Finset.range ⌈(2 + δ) * (i : ℝ)⌉₊ :=
      Finset.mem_range.mpr (Nat.lt_ceil.mpr hn'_lt)
    have h3' : cm i (rhoPrime F σ δ p i θ) (F.quo θ z) ≤
        cm i (F.psi σ θ B) (F.quo θ z) *
          (2 : ℝ) ^ (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p + (n' : ℝ)) :=
      le_of_not_gt fun hlt ↦ h3 ⟨n', hn'_mem, hmem_layer, hlt⟩
    have hexp_final : 1 + (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p + (n' : ℝ)) ≤
        -(i : ℝ) * ((a + b - 4) / b - ε) := by
      have hterm1 : (n' : ℝ) * (1 - φ_p) ≤ (2 + δ) * (i : ℝ) * (1 - φ_p) :=
        mul_le_mul_of_nonneg_right (le_of_lt hn'_lt) (by linarith)
      have h2φ : 2 * φ_p = (a + b - 4) / b - δ / b := by
        dsimp [φ_p, p]
        rw [← sub_div, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      have hδb : δ / b ≤ δ := div_le_self (le_of_lt hδ) hb1
      have hδφ : 0 ≤ δ * φ_p := mul_nonneg (le_of_lt hδ) (le_of_lt hφ_pos)
      have hmid : -(i : ℝ) * (2 - 3 * δ) + (2 + δ) * (i : ℝ) * (1 - φ_p) ≤
          -(i : ℝ) * ((a + b - 4) / b - ε / 2) := by
        have hstep : -(2 - 3 * δ) + (2 + δ) * (1 - φ_p) ≤ -((a + b - 4) / b - ε / 2) := by
          have : -(2 - 3 * δ) + (2 + δ) * (1 - φ_p) = -2 * φ_p + 4 * δ - δ * φ_p := by ring
          linarith
        calc
          -(i : ℝ) * (2 - 3 * δ) + (2 + δ) * (i : ℝ) * (1 - φ_p)
              = (i : ℝ) * (-(2 - 3 * δ) + (2 + δ) * (1 - φ_p)) := by ring
          _ ≤ (i : ℝ) * (-((a + b - 4) / b - ε / 2)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg i)
          _ = -(i : ℝ) * ((a + b - 4) / b - ε / 2) := by ring
      have hl1 : -(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p + (n' : ℝ) =
          -(i : ℝ) * (2 - 3 * δ) + (n' : ℝ) * (1 - φ_p) := by ring
      have hr1 : -(i : ℝ) * ((a + b - 4) / b - ε) =
          -(i : ℝ) * ((a + b - 4) / b - ε / 2) + (i : ℝ) * (ε / 2) := by ring
      linarith
    have hpow_final : 2 * (2 : ℝ) ^ (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p + (n' : ℝ)) ≤
        (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε)) := by
      calc
        2 * (2 : ℝ) ^ (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p + (n' : ℝ))
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p + (n' : ℝ)) := by
          rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p + (n' : ℝ))) :=
          (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_final
    have hpsi_nonneg : 0 ≤ cm i (F.psi σ θ B) (F.quo θ z) := ENNReal.toReal_nonneg
    have hcontra : cm i (F.out σ θ) (F.quo θ z) ≤
        cm i (F.psi σ θ B) (F.quo θ z) * (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε)) := by
      calc
        cm i (F.out σ θ) (F.quo θ z) ≤ 2 * cm i (rhoPrime F σ δ p i θ) (F.quo θ z) := by linarith
        _ ≤ 2 * (cm i (F.psi σ θ B) (F.quo θ z) *
              (2 : ℝ) ^ (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p + (n' : ℝ))) := by linarith
        _ = cm i (F.psi σ θ B) (F.quo θ z) *
              (2 * (2 : ℝ) ^ (-(i : ℝ) * (2 - 3 * δ) - (n' : ℝ) * φ_p + (n' : ℝ))) := by ring
        _ ≤ cm i (F.psi σ θ B) (F.quo θ z) * (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε)) :=
          mul_le_mul_of_nonneg_left hpow_final hpsi_nonneg
    linarith
  have hEv1_meas : MeasurableSet {r : (Θ × Mat l 2) × Z 3 2 | Ev1 i r.1.1 r.1.2 r.2} := by
    have hθ : Measurable fun r : (Θ × Mat l 2) × Z 3 2 ↦ r.1.1 :=
      measurable_comp_apply measurable_fst measurable_fst
    have hquo : Measurable fun r : (Θ × Mat l 2) × Z 3 2 ↦ F.quo r.1.1 r.2 :=
      measurable_comp_prod hF.quo_meas hθ measurable_snd
    have hrho : Measurable fun r : (Θ × Mat l 2) × Z 3 2 ↦
        cm i (rhoPrime F σ δ p i r.1.1) (F.quo r.1.1 r.2) :=
      measurable_comp_prod (measurable_cm_rhoPrime hF hD.test.mass_le hD.test.chart δ p i) hθ hquo
    have hout : Measurable fun r : (Θ × Mat l 2) × Z 3 2 ↦
        cm i (F.out σ r.1.1) (F.quo r.1.1 r.2) :=
      measurable_comp_prod (measurable_cm_out hF hD.test.mass_le hD.test.chart i) hθ hquo
    dsimp only [Ev1]
    exact measurableSet_lt hrho (hout.const_mul (1 / 2 : ℝ))
  have hEv2_meas : MeasurableSet {r : (Θ × Mat l 2) × Z 3 2 | Ev2 i r.1.1 r.1.2 r.2} :=
    measurableSet_small_cell hF hD.test.mass_le δ i
  calc
    F.prob σ (fun θ B z ↦
        cm i (F.psi σ θ B) (F.quo θ z) * (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε)) <
          cm i (F.out σ θ) (F.quo θ z))
        ≤ F.prob σ (fun θ B z ↦ Ev1 i θ B z ∨ (Ev2 i θ B z ∨ Ev3 i θ B z)) :=
      prob_mono himp
    _ ≤ F.prob σ (Ev1 i) + F.prob σ (fun θ B z ↦ Ev2 i θ B z ∨ Ev3 i θ B z) :=
      prob_or hF hD.test.mass_le hEv1_meas
    _ ≤ F.prob σ (Ev1 i) + (F.prob σ (Ev2 i) + F.prob σ (Ev3 i)) :=
      add_le_add le_rfl (prob_or hF hD.test.mass_le hEv2_meas)
    _ ≤ ENNReal.ofReal (C_all * (2 : ℝ) ^ (-(i : ℝ) * κ)) := hall i

end KPlane
