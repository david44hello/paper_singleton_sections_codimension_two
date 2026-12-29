-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs
public import KPlaneVisibility.FibMeas
public import KPlaneVisibility.PairAvg
public import KPlaneVisibility.RatioPairing

/-!
# The first comparison (9.2)

The average against the conditional averages, with the gain from the observed mass.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {j l : ℕ} {Θ : Type} [MeasurableSpace Θ] {F : Fib j l Θ}
  {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {K : Set (Z 3 2)} {d b C : ℝ}

/-! ### Elementary real and `PolyExc` lemmas -/

private lemma fc_inv_two_pow (n : ℕ) : (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]

private lemma fc_inv_four_pow (n : ℕ) : (4 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private lemma fc_sqrt_two_rpow (x : ℝ) : √((2 : ℝ) ^ x) = (2 : ℝ) ^ (x / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private lemma fc_geom_sum_le {r : ℝ} (hr : 2 ≤ r) :
    ∀ n : ℕ, ∑ m ∈ Finset.range n, r ^ m ≤ r ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have h0 : 0 ≤ r ^ n := pow_nonneg (by linarith) n
    have ih := fc_geom_sum_le hr n
    nlinarith

private lemma fc_le_mul_two_rpow {α x : ℝ} (hα : 0 < α) (_hx : 0 ≤ x) :
    x ≤ (α * Real.log 2)⁻¹ * (2 : ℝ) ^ (x * α) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < α * Real.log 2 := mul_pos hα hlog
  have hexp : Real.log 2 * (x * α) + 1 ≤ (2 : ℝ) ^ (x * α) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.add_one_le_exp _
  have h1 : x * (α * Real.log 2) ≤ (2 : ℝ) ^ (x * α) := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  exact h1

private lemma fc_exists_dyadic_bracket {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) < r ∧ r ≤ (2 : ℝ)⁻¹ ^ m := by
  classical
  have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k < r :=
    exists_pow_lt_of_lt_one hr (by norm_num)
  let k := Nat.find hex
  have hk : (2 : ℝ)⁻¹ ^ k < r := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨m, by rw [hm] at hk; exact hk, ?_⟩
  have hmin : ¬ (2 : ℝ)⁻¹ ^ m < r := Nat.find_min hex (by omega)
  exact not_lt.mp hmin

private lemma fc_polyExc_mono {P Q : ℕ → ℝ≥0∞} (hQ : PolyExc Q) (h : ∀ i, P i ≤ Q i) :
    PolyExc P := by
  rcases hQ with ⟨κ, C₁, hκ, hbound⟩
  exact ⟨κ, C₁, hκ, fun i ↦ (h i).trans (hbound i)⟩

private lemma fc_polyExc_add {P Q : ℕ → ℝ≥0∞} (hP : PolyExc P) (hQ : PolyExc Q) :
    PolyExc fun i ↦ P i + Q i := by
  rcases hP with ⟨κ₁, C₁, hκ₁, h1⟩
  rcases hQ with ⟨κ₂, C₂, hκ₂, h2⟩
  refine ⟨min κ₁ κ₂, max C₁ 0 + max C₂ 0, lt_min hκ₁ hκ₂, fun i ↦ ?_⟩
  have he1 : (2 : ℝ) ^ (-(i : ℝ) * κ₁) ≤ (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hmin : min κ₁ κ₂ ≤ κ₁ := min_le_left _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have he2 : (2 : ℝ) ^ (-(i : ℝ) * κ₂) ≤ (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hmin : min κ₁ κ₂ ≤ κ₂ := min_le_right _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  calc P i + Q i
      ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(i : ℝ) * κ₁)) +
          ENNReal.ofReal (C₂ * (2 : ℝ) ^ (-(i : ℝ) * κ₂)) := add_le_add (h1 i) (h2 i)
    _ ≤ ENNReal.ofReal (max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂)) +
          ENNReal.ofReal (max C₂ 0 * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂)) := by
        refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
        · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left he1 (le_max_right _ _))
        · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left he2 (le_max_right _ _))
    _ = ENNReal.ofReal ((max C₁ 0 + max C₂ 0) * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

private lemma fc_polyExc_of_eventually {P : ℕ → ℝ≥0∞} {B : ℝ}
    (hB : ∀ i, P i ≤ ENNReal.ofReal B) {i₀ : ℕ} {κ C₁ : ℝ} (hκ : 0 < κ)
    (h : ∀ i, i₀ ≤ i → P i ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(i : ℝ) * κ))) :
    PolyExc P := by
  refine ⟨κ, max C₁ (max B 0 * (2 : ℝ) ^ ((i₀ : ℝ) * κ)), hκ, fun i ↦ ?_⟩
  by_cases hi : i₀ ≤ i
  · exact (h i hi).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hilt : (i : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast le_of_lt (not_le.mp hi)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((i₀ : ℝ) * κ) * (2 : ℝ) ^ (-(i : ℝ) * κ) := by
      rw [← Real.rpow_add (by norm_num)]
      have h0 : 0 ≤ (i₀ : ℝ) * κ + -(i : ℝ) * κ := by nlinarith
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h0
    calc P i ≤ ENNReal.ofReal B := hB i
      _ ≤ ENNReal.ofReal (max B 0) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ ≤ ENNReal.ofReal (max B 0 * ((2 : ℝ) ^ ((i₀ : ℝ) * κ) * (2 : ℝ) ^ (-(i : ℝ) * κ))) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [le_max_right B 0]
      _ = ENNReal.ofReal ((max B 0 * (2 : ℝ) ^ ((i₀ : ℝ) * κ)) * (2 : ℝ) ^ (-(i : ℝ) * κ)) := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal (max C₁ (max B 0 * (2 : ℝ) ^ ((i₀ : ℝ) * κ)) *
            (2 : ℝ) ^ (-(i : ℝ) * κ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### Measurability, boxes, cells, `glue`, and `PA` -/

private lemma fc_measurable_floor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have hs : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ n ∈ s, Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_Ico, exists_prop]
    constructor
    · intro hx; exact ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩
    · rintro ⟨n, hn, h1, h2⟩
      have : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨h1, h2⟩
      rwa [this]
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ ↦ measurableSet_Ico

private lemma fc_measurable_cell {k m : ℕ} (i : ℕ) : Measurable (cell (k := k) (m := m) i) := by
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.mpr fun a ↦ fc_measurable_floor.comp (measurable_const.mul ?_)
    have hc : Continuous fun z : Z k m ↦ z.1 a := by fun_prop
    exact hc.measurable
  · refine measurable_pi_iff.mpr fun a ↦ fc_measurable_floor.comp (measurable_const.mul ?_)
    have hc : Continuous fun z : Z k m ↦ z.2 a := by fun_prop
    exact hc.measurable

private lemma fc_measurableSet_cube {k m : ℕ} (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube (k := k) (m := m) i q) :=
  fc_measurable_cell i (measurableSet_singleton q)

private lemma fc_measurable_cm {k m : ℕ} (i : ℕ) (μ : Measure (Z k m)) :
    Measurable (cm i μ) :=
  (measurable_of_countable fun q ↦ μ.real (cube i q)).comp (fc_measurable_cell i)

private lemma fc_box_eq_pi (k m : ℕ) (b : ℝ) :
    box k m b = Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin k ↦ Set.Icc (-b) b := by
  ext A
  exact ⟨fun h i _ c _ ↦ abs_le.mp (h i c),
    fun h i c ↦ abs_le.mpr (h i (Set.mem_univ i) c (Set.mem_univ c))⟩

private lemma fc_isCompact_box (k m : ℕ) (b : ℝ) : IsCompact (box k m b) := by
  rw [fc_box_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma fc_measurableSet_box (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) :=
  (fc_isCompact_box k m b).isClosed.measurableSet

private lemma fc_volume_box (k m : ℕ) {b : ℝ} (_hb : 0 ≤ b) :
    (volume : Measure (Mat k m)) (box k m b) = ENNReal.ofReal (2 * b) ^ (m * k) := by
  rw [fc_box_eq_pi]
  change (Measure.pi fun _ : Fin m ↦ (volume : Measure (Fin k → ℝ))) _ = _
  rw [Measure.pi_pi]
  have hrow : ∀ _ : Fin m, (volume : Measure (Fin k → ℝ))
      (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-b) b) = ENNReal.ofReal (2 * b) ^ k := by
    intro _
    change (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    simp [Real.volume_Icc, two_mul, sub_neg_eq_add]
  rw [Finset.prod_congr rfl fun i _ ↦ hrow i]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm k m]

private lemma fc_continuous_sum {X ι Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s has ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert has
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma fc_mat_sum_apply {k m : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Mat k m) (i : Fin m) (c : Fin k) :
    (∑ a ∈ s, f a) i c = ∑ a ∈ s, f a i c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [Finset.sum_insert has]

private lemma fc_eucl_sum_apply {k : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → E k) (c : Fin k) :
    (∑ a ∈ s, f a) c = ∑ a ∈ s, f a c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [Finset.sum_insert has, ih]

private lemma fc_continuous_PA {k m : ℕ} :
    Continuous fun p : Mat k m × Z k m ↦ PA p.1 p.2 := by
  let E_ic : Fin m × Fin k → Mat k m := fun ic i' c' ↦
    if i' = ic.1 ∧ c' = ic.2 then (1 : ℝ) else 0
  let e_c : Fin k → E k := fun c ↦ WithLp.toLp 2 fun c' ↦ if c' = c then (1 : ℝ) else 0
  have hA_eq : ∀ A : Mat k m, A = ∑ ic : Fin m × Fin k, A ic.1 ic.2 • E_ic ic := by
    intro A
    funext i c
    rw [fc_mat_sum_apply, Finset.sum_eq_single (i, c)]
    · change A i c = A i c * (if i = i ∧ c = c then (1 : ℝ) else 0)
      simp
    · intro b _ hne
      have hnot : ¬ (i = b.1 ∧ c = b.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
      change A b.1 b.2 * (if i = b.1 ∧ c = b.2 then (1 : ℝ) else 0) = 0
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hz_eq : ∀ x : E k, x = ∑ c : Fin k, x c • e_c c := by
    intro x
    ext c
    rw [fc_eucl_sum_apply, Finset.sum_eq_single c]
    · simp [e_c]
    · intro b _ hne; simp [e_c, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPA_eq : (fun p : Mat k m × Z k m ↦ PA p.1 p.2) =
      fun p ↦ p.2.2 - ∑ ic : Fin m × Fin k, ∑ c : Fin k,
        (p.1 ic.1 ic.2 * p.2.1 c) • Matrix.toEuclideanLin (E_ic ic) (e_c c) := by
    funext p
    dsimp only [PA]
    congr 1
    calc Matrix.toEuclideanLin p.1 p.2.1
        = Matrix.toEuclideanLin (∑ ic : Fin m × Fin k, p.1 ic.1 ic.2 • E_ic ic) p.2.1 :=
          congrFun (congrArg (fun M ↦ ⇑(Matrix.toEuclideanLin M)) (hA_eq p.1)) p.2.1
      _ = ∑ ic : Fin m × Fin k, p.1 ic.1 ic.2 • Matrix.toEuclideanLin (E_ic ic) p.2.1 := by
          rw [map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun ic _ ↦ ?_
          rw [map_smul, LinearMap.smul_apply]
      _ = ∑ ic : Fin m × Fin k, ∑ c : Fin k,
            (p.1 ic.1 ic.2 * p.2.1 c) • Matrix.toEuclideanLin (E_ic ic) (e_c c) := by
          refine Finset.sum_congr rfl fun ic _ ↦ ?_
          calc p.1 ic.1 ic.2 • Matrix.toEuclideanLin (E_ic ic) p.2.1
              = p.1 ic.1 ic.2 • Matrix.toEuclideanLin (E_ic ic) (∑ c : Fin k, p.2.1 c • e_c c) :=
                congrArg (p.1 ic.1 ic.2 • Matrix.toEuclideanLin (E_ic ic) ·) (hz_eq p.2.1)
            _ = ∑ c : Fin k, (p.1 ic.1 ic.2 * p.2.1 c) • Matrix.toEuclideanLin (E_ic ic) (e_c c) := by
                rw [map_sum, Finset.smul_sum]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [map_smul, smul_smul]
  rw [hPA_eq]
  refine (continuous_snd.comp continuous_snd).sub (fc_continuous_sum _ _ fun ic _ ↦
    fc_continuous_sum _ _ fun c _ ↦ ?_)
  have hA1 : Continuous fun p : Mat k m × Z k m ↦ p.1 ic.1 :=
    (continuous_apply ic.1).comp continuous_fst
  have hA : Continuous fun p : Mat k m × Z k m ↦ p.1 ic.1 ic.2 := (continuous_apply ic.2).comp hA1
  have h1 : Continuous fun p : Mat k m × Z k m ↦ p.2.1 c := by fun_prop
  exact (hA.mul h1).smul continuous_const

private lemma fc_norm_glue_sq {k m : ℕ} (z : Z k m) :
    ‖glue k m z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, glue]

private lemma fc_norm_le_glue {k m : ℕ} (z : Z k m) : ‖z‖ ≤ ‖glue k m z‖ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact le_of_sq_le_sq (by rw [fc_norm_glue_sq]; linarith [sq_nonneg ‖z.2‖]) (norm_nonneg _)
  · exact le_of_sq_le_sq (by rw [fc_norm_glue_sq]; linarith [sq_nonneg ‖z.1‖]) (norm_nonneg _)

private lemma fc_abs_sub_le_of_floor_eq {i : ℕ} {u v : ℝ}
    (h : ⌊(2 : ℝ) ^ i * u⌋ = ⌊(2 : ℝ) ^ i * v⌋) : |u - v| ≤ (2 : ℝ)⁻¹ ^ i := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hu1 : (⌊(2 : ℝ) ^ i * u⌋ : ℝ) ≤ (2 : ℝ) ^ i * u := Int.floor_le _
  have hu2 : (2 : ℝ) ^ i * u < (⌊(2 : ℝ) ^ i * u⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hv1 : (⌊(2 : ℝ) ^ i * v⌋ : ℝ) ≤ (2 : ℝ) ^ i * v := Int.floor_le _
  have hv2 : (2 : ℝ) ^ i * v < (⌊(2 : ℝ) ^ i * v⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [h] at hu1 hu2
  have habs : |(2 : ℝ) ^ i * (u - v)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc |u - v| = (2 : ℝ)⁻¹ ^ i * |(2 : ℝ) ^ i * (u - v)| := by
        rw [abs_mul, abs_of_pos h2, ← mul_assoc, inv_pow, inv_mul_cancel₀ h2.ne', one_mul]
    _ ≤ (2 : ℝ)⁻¹ ^ i * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = (2 : ℝ)⁻¹ ^ i := mul_one _

private lemma fc_glue_cube_subset {l : ℕ} (hl : l ≤ 2) (i : ℕ) (y : Z l 2) :
    cube i (cell i y) ⊆ (glue l 2) ⁻¹' Metric.closedBall (glue l 2 y) (4 * (2 : ℝ)⁻¹ ^ i) := by
  intro w hw
  simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  rw [← map_sub]
  have h1 : ∀ c : Fin l, ⌊(2 : ℝ) ^ i * w.1 c⌋ = ⌊(2 : ℝ) ^ i * y.1 c⌋ := fun c ↦
    congr_fun (congr_arg Prod.fst hw) c
  have h2 : ∀ c : Fin 2, ⌊(2 : ℝ) ^ i * w.2 c⌋ = ⌊(2 : ℝ) ^ i * y.2 c⌋ := fun c ↦
    congr_fun (congr_arg Prod.snd hw) c
  have hsq1 : ‖w.1 - y.1‖ ^ 2 ≤ (l : ℝ) * ((2 : ℝ)⁻¹ ^ i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ c : Fin l, ‖(w.1 - y.1) c‖ ^ 2
        ≤ ∑ _c : Fin l, ((2 : ℝ)⁻¹ ^ i) ^ 2 := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hwc : ‖(w.1 - y.1) c‖ = |w.1 c - y.1 c| := by simp [Real.norm_eq_abs]
          rw [hwc]
          exact pow_le_pow_left₀ (abs_nonneg _) (fc_abs_sub_le_of_floor_eq (h1 c)) 2
      _ = (l : ℝ) * ((2 : ℝ)⁻¹ ^ i) ^ 2 := by simp
  have hsq2 : ‖w.2 - y.2‖ ^ 2 ≤ 2 * ((2 : ℝ)⁻¹ ^ i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ c : Fin 2, ‖(w.2 - y.2) c‖ ^ 2
        ≤ ∑ _c : Fin 2, ((2 : ℝ)⁻¹ ^ i) ^ 2 := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hwc : ‖(w.2 - y.2) c‖ = |w.2 c - y.2 c| := by simp [Real.norm_eq_abs]
          rw [hwc]
          exact pow_le_pow_left₀ (abs_nonneg _) (fc_abs_sub_le_of_floor_eq (h2 c)) 2
      _ = 2 * ((2 : ℝ)⁻¹ ^ i) ^ 2 := by simp
  have hsq : ‖glue l 2 (w - y)‖ ^ 2 ≤ (4 * (2 : ℝ)⁻¹ ^ i) ^ 2 := by
    rw [fc_norm_glue_sq, Prod.fst_sub, Prod.snd_sub]
    have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast hl
    have hnn : 0 ≤ ((2 : ℝ)⁻¹ ^ i) ^ 2 := by positivity
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma fc_floor_mem_Icc {x w : ℝ} {M : ℕ} (h : |w - x| ≤ (M : ℝ)) :
    ⌊w⌋ ∈ Finset.Icc (⌊x⌋ - (M : ℤ)) (⌊x⌋ + (M : ℤ)) := by
  rw [Finset.mem_Icc]
  have habs := abs_le.mp h
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le x]
  · have hlt : (⌊w⌋ : ℝ) < ((⌊x⌋ + (M : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_le w, Int.lt_floor_add_one x]
    have hlt' : ⌊w⌋ < ⌊x⌋ + (M : ℤ) + 1 := Int.cast_lt.mp hlt
    omega

private lemma fc_cells_ball {k m : ℕ} (y : Z k m) (i : ℕ) {R : ℝ} (M : ℕ)
    (hM : (2 : ℝ) ^ i * R ≤ (M : ℝ)) :
    ∃ P : Finset ((Fin k → ℤ) × (Fin m → ℤ)), P.card ≤ (2 * M + 1) ^ (k + m) ∧
      ∀ w ∈ Metric.closedBall y R, cell i w ∈ P := by
  let I₁ : Fin k → Finset ℤ := fun c ↦
    Finset.Icc (⌊(2 : ℝ) ^ i * y.1 c⌋ - (M : ℤ)) (⌊(2 : ℝ) ^ i * y.1 c⌋ + (M : ℤ))
  let I₂ : Fin m → Finset ℤ := fun c ↦
    Finset.Icc (⌊(2 : ℝ) ^ i * y.2 c⌋ - (M : ℤ)) (⌊(2 : ℝ) ^ i * y.2 c⌋ + (M : ℤ))
  refine ⟨Fintype.piFinset I₁ ×ˢ Fintype.piFinset I₂, ?_, ?_⟩
  · have hcard : ∀ z : ℤ, (Finset.Icc (z - (M : ℤ)) (z + (M : ℤ))).card = 2 * M + 1 := by
      intro z
      rw [Int.card_Icc]
      have : z + (M : ℤ) + 1 - (z - (M : ℤ)) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    simp [I₁, I₂, hcard, pow_add]
  · intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hw
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    constructor
    · intro c
      apply fc_floor_mem_Icc
      have hcoord : |w.1 c - y.1 c| ≤ R := by
        have hle : ‖(w.1 - y.1) c‖ ≤ ‖w.1 - y.1‖ := PiLp.norm_apply_le (w.1 - y.1) c
        have hwc : ‖(w.1 - y.1) c‖ = |w.1 c - y.1 c| := by simp [Real.norm_eq_abs]
        rw [← hwc]
        exact hle.trans (le_trans (le_max_left _ _) hw)
      calc |(2 : ℝ) ^ i * w.1 c - (2 : ℝ) ^ i * y.1 c|
          = (2 : ℝ) ^ i * |w.1 c - y.1 c| := by rw [← mul_sub, abs_mul, abs_of_pos h2]
        _ ≤ (2 : ℝ) ^ i * R := mul_le_mul_of_nonneg_left hcoord h2.le
        _ ≤ (M : ℝ) := hM
    · intro c
      apply fc_floor_mem_Icc
      have hcoord : |w.2 c - y.2 c| ≤ R := by
        have hle : ‖(w.2 - y.2) c‖ ≤ ‖w.2 - y.2‖ := PiLp.norm_apply_le (w.2 - y.2) c
        have hwc : ‖(w.2 - y.2) c‖ = |w.2 c - y.2 c| := by simp [Real.norm_eq_abs]
        rw [← hwc]
        exact hle.trans (le_trans (le_max_right _ _) hw)
      calc |(2 : ℝ) ^ i * w.2 c - (2 : ℝ) ^ i * y.2 c|
          = (2 : ℝ) ^ i * |w.2 c - y.2 c| := by rw [← mul_sub, abs_mul, abs_of_pos h2]
        _ ≤ (2 : ℝ) ^ i * R := mul_le_mul_of_nonneg_left hcoord h2.le
        _ ≤ (M : ℝ) := hM

/-! ### Measure and kernel helpers -/

private lemma fc_avg_univ_le {s : ℝ} (hσ : TestFamily K s σ) :
    avg σ univ ≤ ENNReal.ofReal 64 := by
  rw [avg, Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
  calc ∫⁻ A in box 3 2 1, σ A univ
      ≤ ∫⁻ _ in box 3 2 1, (1 : ℝ≥0∞) := lintegral_mono fun A ↦ hσ.mass_le A
    _ = (volume : Measure (Mat 3 2)) (box 3 2 1) := by simp
    _ = ENNReal.ofReal 64 := by
        rw [fc_volume_box 3 2 (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
        norm_num

private lemma fc_avg_compl_zero {s : ℝ} (hK : IsCompact K) (hσ : TestFamily K s σ) :
    avg σ Kᶜ = 0 := by
  rw [avg, Measure.bind_apply hK.isClosed.measurableSet.compl σ.measurable.aemeasurable]
  have h0 : ∀ A, σ A Kᶜ = 0 := fun A ↦ by
    obtain ⟨F', _, hF'sub, hF'0⟩ := hσ.carrier A
    have hsub : Kᶜ ⊆ F'ᶜ := compl_subset_compl.mpr (hF'sub.trans fun z hz ↦ hz.1)
    exact measure_mono_null hsub hF'0
  simp [h0]

private lemma fc_map_restrict_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {S : Set β} (hS : MeasurableSet S) :
    (μ.restrict (f ⁻¹' S)).map f = (μ.map f).restrict S := by
  ext A hA
  rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA),
    Measure.restrict_apply hA, Measure.map_apply hf (hA.inter hS), Set.preimage_inter]

private lemma fc_measurable_kernel_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsFiniteKernel κ]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable fun a ↦ κ a {b | (a, b) ∈ S} := by
  have heq : (fun a ↦ κ a {b | (a, b) ∈ S}) =
      fun a ↦ ∫⁻ b, S.indicator (1 : α × β → ℝ≥0∞) (a, b) ∂κ a := by
    ext a
    have h1 : (fun b ↦ S.indicator (1 : α × β → ℝ≥0∞) (a, b)) =
        ({b | (a, b) ∈ S}).indicator (1 : β → ℝ≥0∞) := by
      ext b; by_cases hb : (a, b) ∈ S <;> simp [hb]
    have hSa : MeasurableSet {b | (a, b) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    rw [h1, lintegral_indicator_one hSa]
  rw [heq]
  have hm : Measurable (Function.uncurry fun a b ↦ S.indicator (1 : α × β → ℝ≥0∞) (a, b)) :=
    measurable_const.indicator hS
  exact hm.lintegral_kernel_prod_right

private noncomputable def fc_restrict_map_kernel
    (κ : ProbabilityTheory.Kernel Θ (Z 3 2)) [ProbabilityTheory.IsFiniteKernel κ]
    {S : Set (Θ × Z 3 2)} (hS : MeasurableSet S)
    {f : Z 3 2 → Z j (l + 2)} (hf : Measurable f) : ProbabilityTheory.Kernel Θ (Z j (l + 2)) :=
  ⟨fun θ ↦ ((κ θ).restrict {z | (θ, z) ∈ S}).map f, by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have heq : (fun θ ↦ ((κ θ).restrict {z | (θ, z) ∈ S}).map f A) =
        fun θ ↦ κ θ {z | (θ, z) ∈ S ∩ (univ ×ˢ (f ⁻¹' A))} := by
      ext θ
      rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA)]
      congr 1; ext z; simp [and_comm]
    rw [heq]
    exact fc_measurable_kernel_section κ (hS.inter (MeasurableSet.univ.prod (hf hA)))⟩

/-- The conditional averages, set to zero for the parameters outside `T`. -/
private noncomputable def fc_cut (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) {T : Set Θ}
    (hT : MeasurableSet T) : ProbabilityTheory.Kernel Θ (Z 3 2) := by
  classical
  exact ⟨fun θ ↦ if θ ∈ T then F.fib σ θ else 0,
    Measurable.ite hT (measurable_fib hF hσ) measurable_const⟩

private lemma fc_cut_pos (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) {T : Set Θ}
    (hT : MeasurableSet T) {θ : Θ} (hθ : θ ∈ T) : fc_cut hF hσ hT θ = F.fib σ θ := by
  classical
  exact ite_eq_left hθ

private lemma fc_cut_neg (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) {T : Set Θ}
    (hT : MeasurableSet T) {θ : Θ} (hθ : θ ∉ T) : fc_cut hF hσ hT θ = 0 := by
  classical
  exact ite_eq_right hθ

private lemma fc_cut_finite (hF : IsFib F) (hD : FiveData K σ d b C) {T : Set Θ}
    (hT : MeasurableSet T) (hTg : T ⊆ F.good) :
    ProbabilityTheory.IsFiniteKernel (fc_cut hF hD.test.mass_le hT) :=
  ⟨⟨16, ENNReal.ofNat_lt_top, fun θ ↦ by
    by_cases hθ : θ ∈ T
    · rw [fc_cut_pos hF hD.test.mass_le hT hθ]
      exact (fib_univ_le hF hD.test.mass_le hD.test.chart (hTg hθ)).1
    · rw [fc_cut_neg hF hD.test.mass_le hT hθ]; simp⟩⟩

private lemma fc_measurable_closedBall_real {m : ℕ} (α : Measure (E m)) [IsFiniteMeasure α]
    (r : ℝ) : Measurable fun p : E m ↦ α.real (Metric.closedBall p r) := by
  have hS : MeasurableSet {pq : E m × E m | dist pq.2 pq.1 ≤ r} :=
    (isClosed_le (continuous_dist.comp (continuous_snd.prodMk continuous_fst))
      continuous_const).measurableSet
  have hS_ind : Measurable (Function.uncurry fun p q : E m ↦
      ({pq : E m × E m | dist pq.2 pq.1 ≤ r}).indicator (1 : E m × E m → ℝ≥0∞) (p, q)) :=
    measurable_const.indicator hS
  have hm : Measurable fun p : E m ↦
      ∫⁻ q, ({pq : E m × E m | dist pq.2 pq.1 ≤ r}).indicator (1 : E m × E m → ℝ≥0∞) (p, q) ∂α :=
    hS_ind.lintegral_prod_right
  have heq : (fun p : E m ↦ α.real (Metric.closedBall p r)) =
      fun p ↦ (∫⁻ q, ({pq : E m × E m | dist pq.2 pq.1 ≤ r}).indicator
        (1 : E m × E m → ℝ≥0∞) (p, q) ∂α).toReal := by
    ext p
    have h1 : (fun q ↦ ({pq : E m × E m | dist pq.2 pq.1 ≤ r}).indicator
        (1 : E m × E m → ℝ≥0∞) (p, q)) =
        (Metric.closedBall p r).indicator (1 : E m → ℝ≥0∞) := by
      ext q; by_cases hq : dist q p ≤ r <;> simp [Metric.mem_closedBall, hq]
    rw [h1, lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
    rfl
  rw [heq]
  exact ENNReal.measurable_toReal.comp hm

private lemma fc_gE_map_eq_lintegral {k m : ℕ} (t : ℝ) (A : Mat k m)
    (ν ω : Measure (Z k m)) [IsFiniteMeasure ν] [IsFiniteMeasure ω] :
    ENNReal.ofReal (gE t (ν.map (PA A)) (ω.map (PA A))) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖PA A x - PA A y‖ ^ 2 / (2 * t ^ 2))) ∂ω ∂ν := by
  let α := ν.map (PA A)
  let β := ω.map (PA A)
  have hPA : Measurable (PA A) :=
    (fc_continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have : IsFiniteMeasure α := ⟨by rw [Measure.map_apply hPA MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have : IsFiniteMeasure β := ⟨by rw [Measure.map_apply hPA MeasurableSet.univ]; exact measure_lt_top _ _⟩
  let K : E m × E m → ℝ := fun p ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))
  have hK_cont : Continuous K := by
    dsimp only [K]; fun_prop
  have hK_nn : ∀ x y, 0 ≤ K (x, y) := fun _ _ ↦ Real.exp_nonneg _
  have hK_le : ∀ x y, K (x, y) ≤ 1 := fun x y ↦
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  let I : E m → ℝ≥0∞ := fun x ↦ ∫⁻ y, ENNReal.ofReal (K (x, y)) ∂β
  have hK_unc : Measurable (Function.uncurry fun x y : E m ↦ ENNReal.ofReal (K (x, y))) :=
    ENNReal.measurable_ofReal.comp hK_cont.measurable
  have hI_meas : Measurable I := hK_unc.lintegral_prod_right
  have hI_le : ∀ x, I x ≤ β univ := fun x ↦ by
    calc I x ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂β :=
          lintegral_mono fun y ↦ (ENNReal.ofReal_le_ofReal (hK_le x y)).trans ENNReal.ofReal_one.le
      _ = β univ := by simp
  have hI_ne_top : ∀ x, I x ≠ ⊤ := fun x ↦ ne_top_of_le_ne_top (measure_ne_top β univ) (hI_le x)
  have hgE : gE t α β = (∫⁻ x, I x ∂α).toReal := by
    dsimp only [gE]
    have hinner : ∀ x, ∫ y, K (x, y) ∂β = (I x).toReal := fun x ↦
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦ hK_nn x y)
        (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    dsimp only [K] at hinner
    simp_rw [hinner]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (ENNReal.measurable_toReal.comp hI_meas).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ENNReal.ofReal_toReal (hI_ne_top x)
  have houter_ne_top : ∫⁻ x, I x ∂α ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top β univ) (measure_ne_top α univ)) ?_
    calc ∫⁻ x, I x ∂α ≤ ∫⁻ _, β univ ∂α := lintegral_mono hI_le
      _ = β univ * α univ := by simp
  rw [hgE, ENNReal.ofReal_toReal houter_ne_top]
  rw [lintegral_map hI_meas hPA]
  refine lintegral_congr fun x ↦ ?_
  exact lintegral_map
    (ENNReal.measurable_ofReal.comp (hK_cont.comp (continuous_const.prodMk continuous_id)).measurable) hPA

private lemma fc_measurable_J (hF_mat : Measurable F.mat) {t : ℝ} (ht : 0 < t)
    (ν : Measure (Z j (l + 2))) [IsFiniteMeasure ν]
    (τ : ProbabilityTheory.Kernel Θ (Z j (l + 2))) [ProbabilityTheory.IsFiniteKernel τ] :
    Measurable fun θ ↦
      ENNReal.ofReal (J t (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ)))) := by
  have heq : (fun θ ↦ ENNReal.ofReal (J t (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ))))) =
      fun θ ↦ ENNReal.ofReal (t ^ (-((l + 2 : ℕ) : ℝ))) *
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal
          (Real.exp (-‖PA (F.mat θ) x - PA (F.mat θ) y‖ ^ 2 / (2 * t ^ 2))) ∂(τ θ) ∂ν := by
    ext θ
    have : IsFiniteMeasure (τ θ) := by
      obtain ⟨Cτ, hCτ_lt, hCτ⟩ := ProbabilityTheory.IsFiniteKernel.exists_univ_le (κ := τ)
      exact ⟨lt_of_le_of_lt (hCτ θ) hCτ_lt⟩
    rw [J, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), fc_gE_map_eq_lintegral]
  rw [heq]
  let τ' : ProbabilityTheory.Kernel (Θ × Z j (l + 2)) (Z j (l + 2)) :=
    ⟨fun p ↦ τ p.1, τ.measurable.comp measurable_fst⟩
  have : ProbabilityTheory.IsFiniteKernel τ' := by
    obtain ⟨Cτ, hCτ_lt, hCτ⟩ := ProbabilityTheory.IsFiniteKernel.exists_univ_le (κ := τ)
    exact ⟨⟨Cτ, hCτ_lt, fun p ↦ hCτ p.1⟩⟩
  have hφ : Measurable (Function.uncurry fun (p : Θ × Z j (l + 2)) (y : Z j (l + 2)) ↦
      ENNReal.ofReal (Real.exp (-‖PA (F.mat p.1) p.2 - PA (F.mat p.1) y‖ ^ 2 / (2 * t ^ 2)))) := by
    have h1 : Measurable fun p : (Θ × Z j (l + 2)) × Z j (l + 2) ↦ PA (F.mat p.1.1) p.1.2 :=
      fc_continuous_PA.measurable.comp ((hF_mat.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
    have h2 : Measurable fun p : (Θ × Z j (l + 2)) × Z j (l + 2) ↦ PA (F.mat p.1.1) p.2 :=
      fc_continuous_PA.measurable.comp ((hF_mat.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((((h1.sub h2).norm.pow_const 2).neg).div_const (2 * t ^ 2)))
  have hinner : Measurable (Function.uncurry fun (θ : Θ) (x : Z j (l + 2)) ↦
      ∫⁻ y, ENNReal.ofReal
        (Real.exp (-‖PA (F.mat θ) x - PA (F.mat θ) y‖ ^ 2 / (2 * t ^ 2))) ∂(τ θ)) :=
    hφ.lintegral_kernel_prod_right (κ := τ')
  exact measurable_const.mul hinner.lintegral_prod_right

private lemma fc_lintegral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ b ∈ s, Measurable (f b)) :
    ∫⁻ a, ∑ b ∈ s, f b a ∂μ = ∑ b ∈ s, ∫⁻ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    have hb : Measurable (f b) := hf b (Finset.mem_insert_self b s)
    have hs : ∀ c ∈ s, Measurable (f c) := fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    simp_rw [Finset.sum_insert hbs]
    rw [lintegral_add_left hb, ih hs]

private lemma fc_measure_cm_zero {k m : ℕ} (i : ℕ) (ν : Measure (Z k m)) [IsFiniteMeasure ν] :
    ν {z | cm i ν z = 0} = 0 := by
  have hsub : {z | cm i ν z = 0} ⊆
      ⋃ q : {q : (Fin k → ℤ) × (Fin m → ℤ) // ν (cube i q) = 0}, cube i q.1 := by
    intro z hz
    simp only [mem_ofPred_eq, cm, Measure.real] at hz
    have hq : ν (cube i (cell i z)) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top ν _)
    exact mem_iUnion.mpr ⟨⟨cell i z, hq⟩, rfl⟩
  exact measure_mono_null hsub (measure_iUnion_null fun q ↦ q.2)

private lemma fc_half_out_le (i : ℕ) (α : Measure (Z l 2)) [IsFiniteMeasure α]
    {R : Set (Z l 2)} (hR : MeasurableSet R) :
    α {y | cm i (α.restrict R) y < (1 / 2) * cm i α y} ≤ 2 * α Rᶜ := by
  let Q := {q : (Fin l → ℤ) × (Fin 2 → ℤ) //
    (α.restrict R).real (cube i q) < (1 / 2) * α.real (cube i q)}
  have hsub : {y | cm i (α.restrict R) y < (1 / 2) * cm i α y} ⊆ ⋃ q : Q, cube i q.1 := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨cell i y, hy⟩, rfl⟩
  have hq_le : ∀ q : Q, α (cube i q.1) ≤ 2 * α (cube i q.1 ∩ Rᶜ) := fun q ↦ by
    have hadd : α (cube i q.1) = α (cube i q.1 ∩ R) + α (cube i q.1 \ R) :=
      (measure_inter_add_sdiff (cube i q.1) hR).symm
    have hreal : α.real (cube i q.1) =
        (α.restrict R).real (cube i q.1) + α.real (cube i q.1 ∩ Rᶜ) := by
      simp only [Measure.real]
      rw [Measure.restrict_apply (fc_measurableSet_cube i q.1), ← sdiff_eq,
        ← ENNReal.toReal_add (measure_ne_top α _) (measure_ne_top α _), ← hadd]
    have hle : α.real (cube i q.1) ≤ 2 * α.real (cube i q.1 ∩ Rᶜ) := by linarith [q.2]
    calc α (cube i q.1)
        = ENNReal.ofReal (α.real (cube i q.1)) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 * α.real (cube i q.1 ∩ Rᶜ)) := ENNReal.ofReal_le_ofReal hle
      _ = 2 * α (cube i q.1 ∩ Rᶜ) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          simp only [Measure.real]
          rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hdisj : Pairwise (Function.onFun Disjoint fun q : Q ↦ cube i q.1 ∩ Rᶜ) := by
    intro q₁ q₂ hne
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    exact Subtype.ext (hy₁.1.symm.trans hy₂.1)
  have hmeas : ∀ q : Q, MeasurableSet (cube i q.1 ∩ Rᶜ) := fun q ↦
    (fc_measurableSet_cube i q.1).inter hR.compl
  calc α {y | cm i (α.restrict R) y < (1 / 2) * cm i α y}
      ≤ α (⋃ q : Q, cube i q.1) := measure_mono hsub
    _ ≤ ∑' q : Q, α (cube i q.1) := measure_iUnion_le _
    _ ≤ ∑' q : Q, 2 * α (cube i q.1 ∩ Rᶜ) := tsum_le_tsum hq_le
    _ = 2 * ∑' q : Q, α (cube i q.1 ∩ Rᶜ) := ENNReal.tsum_mul_left
    _ = 2 * α (⋃ q : Q, cube i q.1 ∩ Rᶜ) := by rw [measure_iUnion hdisj hmeas]
    _ ≤ 2 * α Rᶜ := mul_le_mul_right (measure_mono (iUnion_subset fun _ ↦ inter_subset_right)) 2

/-! ### Stage 1 & 2: Truncation and light cubes -/

private lemma fc_ret_poly (hF : IsFib F) (hD : FiveData K σ d b C) {a p ϑ : ℝ}
    (ha : F.Low σ a) (hpa : p < a) (hϑ : 0 < ϑ) :
    let Ret : ℕ → Θ → Set (Z l 2) := fun i θ ↦
      {y | ∀ m : ℕ, ϑ * (i : ℝ) ≤ (m : ℝ) → cm m (F.out σ θ) y ≤ (2 : ℝ) ^ (-(m : ℝ) * p)}
    (∀ i, MeasurableSet {q : Θ × Z l 2 | q.2 ∈ Ret i q.1}) ∧
    PolyExc fun i ↦ ∫⁻ θ, F.out σ θ (Ret i θ)ᶜ ∂F.dir := by
  intro Ret
  have hRet_meas : ∀ i, MeasurableSet {q : Θ × Z l 2 | q.2 ∈ Ret i q.1} := fun i ↦ by
    have heq : {q : Θ × Z l 2 | q.2 ∈ Ret i q.1} =
        ⋂ (m : ℕ) (_ : ϑ * (i : ℝ) ≤ (m : ℝ)),
          {q : Θ × Z l 2 | cm m (F.out σ q.1) q.2 ≤ (2 : ℝ) ^ (-(m : ℝ) * p)} := by
      ext q; simp [Ret]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_cm_out hF hD.test.mass_le hD.test.chart m) measurable_const
  refine ⟨hRet_meas, ?_⟩
  rcases ha p hpa with ⟨κ₁, C₁, hκ₁, hha⟩
  have hlt1 : (2 : ℝ) ^ (-κ₁) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨ϑ * κ₁, max C₁ 0 * (1 - (2 : ℝ) ^ (-κ₁))⁻¹, mul_pos hϑ hκ₁, fun i ↦ ?_⟩
  let m₀ : ℕ := Nat.ceil (ϑ * (i : ℝ))
  let Θ₀ : Set Θ := F.good ∩ F.mat ⁻¹' box j (l + 2) 4
  have hΘ₀ : MeasurableSet Θ₀ :=
    hF.good_meas.inter (hF.mat_meas (fc_measurableSet_box j (l + 2) 4))
  classical
  obtain ⟨κ₀, hκ_fin, hκ_pos, hκ_neg⟩ : ∃ κ₀ : ProbabilityTheory.Kernel Θ (Z 3 2),
      ProbabilityTheory.IsFiniteKernel κ₀ ∧ (∀ θ ∈ Θ₀, κ₀ θ = F.fib σ θ) ∧
        ∀ θ, θ ∉ Θ₀ → κ₀ θ = 0 :=
    ⟨fc_cut hF hD.test.mass_le hΘ₀, fc_cut_finite hF hD hΘ₀ inter_subset_left,
      fun _ h ↦ fc_cut_pos hF hD.test.mass_le hΘ₀ h,
      fun _ h ↦ fc_cut_neg hF hD.test.mass_le hΘ₀ h⟩
  have hfib_ae : ∀ᵐ θ ∂F.dir, F.fib σ θ = κ₀ θ := by
    filter_upwards [ae_iff.mpr hF.dir_good] with θ hθ
    by_cases hmat : F.mat θ ∈ box j (l + 2) 4
    · have hmem : θ ∈ Θ₀ := ⟨hθ, hmat⟩
      rw [hκ_pos θ hmem]
    · have hnot : θ ∉ Θ₀ := fun h ↦ hmat h.2
      have h0 := (fib_univ_le hF hD.test.mass_le hD.test.chart hθ).2 hmat
      rw [hκ_neg θ hnot, h0]
  have hS_meas : ∀ m : ℕ, MeasurableSet
      {q : Θ × Z 3 2 | (2 : ℝ) ^ (-(m : ℝ) * p) < cm m (F.out σ q.1) (F.quo q.1 q.2)} := fun m ↦
    measurableSet_lt measurable_const
      ((measurable_cm_out hF hD.test.mass_le hD.test.chart m).comp
        (measurable_fst.prodMk hF.quo_meas))
  have hterm : ∀ m : ℕ,
      ∫⁻ θ, κ₀ θ {z | (2 : ℝ) ^ (-(m : ℝ) * p) < cm m (F.out σ θ) (F.quo θ z)} ∂F.dir ≤
        ENNReal.ofReal (max C₁ 0 * (2 : ℝ) ^ (-(m : ℝ) * κ₁)) := fun m ↦ by
    calc ∫⁻ θ, κ₀ θ {z | (2 : ℝ) ^ (-(m : ℝ) * p) < cm m (F.out σ θ) (F.quo θ z)} ∂F.dir
        = ∫⁻ θ, F.fib σ θ {z | (2 : ℝ) ^ (-(m : ℝ) * p) < cm m (F.out σ θ) (F.quo θ z)} ∂F.dir :=
          lintegral_congr_ae (hfib_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ])
      _ = F.prob σ fun θ _ z ↦ (2 : ℝ) ^ (-(m : ℝ) * p) < cm m (F.out σ θ) (F.quo θ z) :=
          (prob_eq_fib hF hD.test.mass_le (hS_meas m)).symm
      _ ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(m : ℝ) * κ₁)) := hha m
      _ ≤ ENNReal.ofReal (max C₁ 0 * (2 : ℝ) ^ (-(m : ℝ) * κ₁)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpt : ∀ᵐ θ ∂F.dir, F.out σ θ (Ret i θ)ᶜ ≤
      ∑' k : ℕ, κ₀ θ {z | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) <
        cm (m₀ + k) (F.out σ θ) (F.quo θ z)} := by
    filter_upwards [hfib_ae] with θ hθ
    have hcov : (Ret i θ)ᶜ ⊆ ⋃ k : ℕ,
        {y | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) < cm (m₀ + k) (F.out σ θ) y} := by
      intro y hy
      simp only [mem_compl_iff, Ret, mem_ofPred_eq, not_forall, not_le] at hy
      rcases hy with ⟨m, hm, hlt⟩
      have hm0 : m₀ ≤ m := Nat.ceil_le.mpr hm
      exact mem_iUnion.mpr ⟨m - m₀, by simpa [Nat.add_sub_of_le hm0] using hlt⟩
    calc F.out σ θ (Ret i θ)ᶜ
        ≤ F.out σ θ (⋃ k : ℕ, {y | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) <
            cm (m₀ + k) (F.out σ θ) y}) := measure_mono hcov
      _ ≤ ∑' k : ℕ, F.out σ θ {y | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) <
            cm (m₀ + k) (F.out σ θ) y} := measure_iUnion_le _
      _ = ∑' k : ℕ, κ₀ θ {z | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) <
            cm (m₀ + k) (F.out σ θ) (F.quo θ z)} := by
          refine tsum_congr fun k ↦ ?_
          have hquo_m : Measurable (F.quo θ) :=
            hF.quo_meas.comp (measurable_const.prodMk measurable_id)
          have hset_m : MeasurableSet
              {y | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) < cm (m₀ + k) (F.out σ θ) y} :=
            measurableSet_lt measurable_const (fc_measurable_cm (m₀ + k) (F.out σ θ))
          calc F.out σ θ {y | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) < cm (m₀ + k) (F.out σ θ) y}
              = F.fib σ θ {z | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) <
                  cm (m₀ + k) (F.out σ θ) (F.quo θ z)} := Measure.map_apply hquo_m hset_m
            _ = κ₀ θ {z | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) <
                  cm (m₀ + k) (F.out σ θ) (F.quo θ z)} := by rw [hθ]
  have hsum_real : Summable fun k : ℕ ↦ max C₁ 0 * (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * κ₁) := by
    have heq : (fun k : ℕ ↦ max C₁ 0 * (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * κ₁)) =
        fun k ↦ (max C₁ 0 * (2 : ℝ) ^ (-(m₀ : ℝ) * κ₁)) * ((2 : ℝ) ^ (-κ₁)) ^ k := by
      ext k
      rw [mul_assoc, ← Real.rpow_natCast ((2 : ℝ) ^ (-κ₁)),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 2; push_cast; ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
  calc ∫⁻ θ, F.out σ θ (Ret i θ)ᶜ ∂F.dir
      ≤ ∫⁻ θ, ∑' k : ℕ, κ₀ θ {z | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) <
          cm (m₀ + k) (F.out σ θ) (F.quo θ z)} ∂F.dir := lintegral_mono_ae hpt
    _ = ∑' k : ℕ, ∫⁻ θ, κ₀ θ {z | (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * p) <
          cm (m₀ + k) (F.out σ θ) (F.quo θ z)} ∂F.dir :=
        lintegral_tsum fun k ↦ (fc_measurable_kernel_section κ₀ (hS_meas (m₀ + k))).aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (max C₁ 0 * (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * κ₁)) :=
        tsum_le_tsum fun k ↦ hterm (m₀ + k)
    _ = ENNReal.ofReal (∑' k : ℕ, max C₁ 0 * (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * κ₁)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real).symm
    _ = ENNReal.ofReal ((max C₁ 0 * (2 : ℝ) ^ (-(m₀ : ℝ) * κ₁)) * (1 - (2 : ℝ) ^ (-κ₁))⁻¹) := by
        congr 1
        have heq : (fun k : ℕ ↦ max C₁ 0 * (2 : ℝ) ^ (-((m₀ + k : ℕ) : ℝ) * κ₁)) =
            fun k ↦ (max C₁ 0 * (2 : ℝ) ^ (-(m₀ : ℝ) * κ₁)) * ((2 : ℝ) ^ (-κ₁)) ^ k := by
          ext k
          rw [mul_assoc, ← Real.rpow_natCast ((2 : ℝ) ^ (-κ₁)),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 2; push_cast; ring
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1]
    _ ≤ ENNReal.ofReal (max C₁ 0 * (1 - (2 : ℝ) ^ (-κ₁))⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (ϑ * κ₁))) := by
        apply ENNReal.ofReal_le_ofReal
        have hm0 : ϑ * (i : ℝ) ≤ (m₀ : ℝ) := Nat.le_ceil _
        have hpow : (2 : ℝ) ^ (-(m₀ : ℝ) * κ₁) ≤ (2 : ℝ) ^ (-(i : ℝ) * (ϑ * κ₁)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
        have hinv : 0 ≤ (1 - (2 : ℝ) ^ (-κ₁))⁻¹ := inv_nonneg.mpr (by linarith)
        have hmul : max C₁ 0 * (2 : ℝ) ^ (-(m₀ : ℝ) * κ₁) * (1 - (2 : ℝ) ^ (-κ₁))⁻¹ ≤
            max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * (ϑ * κ₁)) * (1 - (2 : ℝ) ^ (-κ₁))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (le_max_right _ _)) hinv
        exact hmul.trans_eq (by ring)

private lemma fc_light_poly (hF : IsFib F) (hD : FiveData K σ d b C) {δ : ℝ} (hδ : 0 < δ) :
    PolyExc fun i ↦ ∫⁻ θ, F.fib σ θ {z | cm i (avg σ) z ≤ (2 : ℝ) ^ (-(i : ℝ) * (5 + δ))} ∂F.dir := by
  obtain ⟨R, hKR⟩ := hD.compact.isBounded.subset_closedBall (0 : Z 3 2)
  let R₀ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  have hKR₀ : K ⊆ Metric.closedBall (0 : Z 3 2) R₀ :=
    hKR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  obtain ⟨c, _, hc8, hprob_pt⟩ := prob_point hF hD.test.chart
  have : IsFiniteMeasure (avg σ) :=
    ⟨lt_of_le_of_lt (fc_avg_univ_le hD.test) ENNReal.ofReal_lt_top⟩
  classical
  refine ⟨δ, 8 * (2 * R₀ + 3) ^ 5, hδ, fun i ↦ ?_⟩
  dsimp only
  let E2 : Set (Z 3 2) := {z | cm i (avg σ) z ≤ (2 : ℝ) ^ (-(i : ℝ) * (5 + δ))}
  have hE2_meas : MeasurableSet E2 :=
    measurableSet_le (fc_measurable_cm i (avg σ)) measurable_const
  have hEq : ∫⁻ θ, F.fib σ θ E2 ∂F.dir = c * avg σ E2 := by
    rw [← prob_eq_fib hF hD.test.mass_le (hE2_meas.preimage measurable_snd)]
    exact hprob_pt E2 hE2_meas
  rw [hEq]
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ i * R₀)
  obtain ⟨P, hPcard, hPcov⟩ := fc_cells_ball (0 : Z 3 2) i M (Nat.le_ceil _)
  let P' := P.filter fun q ↦ (avg σ).real (cube i q) ≤ (2 : ℝ) ^ (-(i : ℝ) * (5 + δ))
  have hsub : E2 ∩ K ⊆ ⋃ q ∈ P', cube i q := by
    intro z ⟨hzE, hzK⟩
    refine mem_iUnion₂.mpr ⟨cell i z, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨hPcov z (hKR₀ hzK), hzE⟩
  have hμE2 : avg σ E2 ≤ ENNReal.ofReal ((2 * R₀ + 3) ^ 5 * (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
    have hK0 : avg σ Kᶜ = 0 := fc_avg_compl_zero hD.compact hD.test
    have hle1 : avg σ E2 ≤ avg σ (E2 ∩ K) := by
      calc avg σ E2 ≤ avg σ (E2 ∩ K ∪ Kᶜ) := measure_mono fun z hz ↦ by
              by_cases hzK : z ∈ K
              · exact Or.inl ⟨hz, hzK⟩
              · exact Or.inr hzK
        _ ≤ avg σ (E2 ∩ K) + avg σ Kᶜ := measure_union_le _ _
        _ = avg σ (E2 ∩ K) := by rw [hK0, add_zero]
    have hM_le : (2 * (M : ℝ) + 1) ≤ (2 * R₀ + 3) * (2 : ℝ) ^ i := by
      have hceil : (M : ℝ) < (2 : ℝ) ^ i * R₀ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    have hcard_le : (P'.card : ℝ) ≤ (2 * R₀ + 3) ^ 5 * (2 : ℝ) ^ ((i : ℝ) * 5) := by
      have h1 : (P'.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_filter_le P _
      have h2 : (P.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ 5 := by
        exact_mod_cast hPcard
      have h3 : (2 * (M : ℝ) + 1) ^ 5 ≤ ((2 * R₀ + 3) * (2 : ℝ) ^ i) ^ 5 :=
        pow_le_pow_left₀ (by positivity) hM_le 5
      have h4 : ((2 * R₀ + 3) * (2 : ℝ) ^ i) ^ 5 = (2 * R₀ + 3) ^ 5 * (2 : ℝ) ^ ((i : ℝ) * 5) := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast 2 (i * 5), Nat.cast_mul, Nat.cast_ofNat]
      exact h1.trans (h2.trans (h3.trans_eq h4))
    calc avg σ E2 ≤ avg σ (E2 ∩ K) := hle1
      _ ≤ avg σ (⋃ q ∈ P', cube i q) := measure_mono hsub
      _ ≤ ∑ q ∈ P', avg σ (cube i q) := measure_biUnion_finset_le P' _
      _ ≤ ∑ _q ∈ P', ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (5 + δ))) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top (avg σ) _)]
          exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hq).2
      _ = ENNReal.ofReal ((P'.card : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * (5 + δ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((2 * R₀ + 3) ^ 5 * (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
          apply ENNReal.ofReal_le_ofReal
          calc (P'.card : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * (5 + δ))
              ≤ ((2 * R₀ + 3) ^ 5 * (2 : ℝ) ^ ((i : ℝ) * 5)) * (2 : ℝ) ^ (-(i : ℝ) * (5 + δ)) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = (2 * R₀ + 3) ^ 5 * (2 : ℝ) ^ (-(i : ℝ) * δ) := by
                rw [mul_assoc, ← Real.rpow_add (by norm_num)]
                congr 2; ring
  calc c * avg σ E2
      ≤ 8 * ENNReal.ofReal ((2 * R₀ + 3) ^ 5 * (2 : ℝ) ^ (-(i : ℝ) * δ)) :=
        mul_le_mul' hc8 hμE2
    _ = ENNReal.ofReal (8 * (2 * R₀ + 3) ^ 5 * (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
        rw [mul_assoc (8 : ℝ), ENNReal.ofReal_mul (p := (8 : ℝ)) (by norm_num),
          ENNReal.ofReal_ofNat]

/-! ### Stage 3: Pairing sum arithmetic -/

private lemma fc_pairing_sum_bound {i n' N : ℕ} (hN3 : 3 ≤ N) (hN4 : N ≤ 4)
    {d p ϑ δ C_S C_O : ℝ} (hd : 49 / 10 ≤ d) (hd5 : d ≤ 5)
    (_hp0 : 0 ≤ p) (hpN : p ≤ (N : ℝ)) (hpos : 2 * (N : ℝ) < d + p)
    (hϑ : 0 < ϑ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hCS : 0 ≤ C_S) (hCO : 0 ≤ C_O)
    (hn' : (n' : ℝ) ≤ (5 + δ) * (i : ℝ) + 7) :
    let S : ℕ → ℝ := fun m ↦ C_S * min ((2 : ℝ) ^ (-(m : ℝ) * d))
      ((2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ)))
    let O : ℕ → ℝ := fun m ↦ C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)
    let fp : ℝ := (d + p - 2 * (N : ℝ)) / (2 * d)
    let γ : ℝ := (d + p - 2 * (N : ℝ)) / 2
    Summable (fun m : ℕ ↦ (2 : ℝ) ^ (m * N) * √(S m * O m)) ∧
    ∑' k : ℕ, (2 : ℝ) ^ ((i + k) * N) * √(S (i + k) * O (i + k)) +
      ∑ m ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - m) * ((2 : ℝ) ^ (m * N) * √(S m * O m)) +
      (4 : ℝ)⁻¹ ^ i ≤
      ((17 + (1 - (2 : ℝ) ^ (-γ))⁻¹) * √(C_S * C_O) + 4) *
        (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
  intro S O fp γ
  have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hN4' : (N : ℝ) ≤ 4 := by exact_mod_cast hN4
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  have hfp_pos : 0 < fp := div_pos (by linarith) (by linarith)
  have hfp_le : fp ≤ 10 / 49 := by
    dsimp only [fp]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlt1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hA : ∀ m : ℕ, (2 : ℝ) ^ (m * N) * √((C_S * (2 : ℝ) ^ (-(m : ℝ) * d)) * O m) =
      (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) * ((2 : ℝ) ^ (-γ)) ^ m := fun m ↦ by
    have hmul : (C_S * (2 : ℝ) ^ (-(m : ℝ) * d)) * O m =
        (C_S * C_O) * (2 : ℝ) ^ (4 * ϑ * (i : ℝ) - (m : ℝ) * (d + p)) := by
      dsimp only [O]
      rw [show (C_S * (2 : ℝ) ^ (-(m : ℝ) * d)) *
            (C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)) =
          (C_S * C_O) * ((2 : ℝ) ^ (4 * ϑ * (i : ℝ)) *
            ((2 : ℝ) ^ (-(m : ℝ) * d) * (2 : ℝ) ^ (-(m : ℝ) * p))) by ring]
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 2; ring
    rw [hmul, Real.sqrt_mul (by positivity), fc_sqrt_two_rpow,
      ← Real.rpow_natCast (2 : ℝ) (m * N), Nat.cast_mul,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) m, ← Real.rpow_mul (by norm_num)]
    rw [show (2 : ℝ) ^ ((m : ℝ) * (N : ℝ)) *
          (√(C_S * C_O) * (2 : ℝ) ^ ((4 * ϑ * (i : ℝ) - (m : ℝ) * (d + p)) / 2)) =
        √(C_S * C_O) * ((2 : ℝ) ^ ((m : ℝ) * (N : ℝ)) *
          (2 : ℝ) ^ ((4 * ϑ * (i : ℝ) - (m : ℝ) * (d + p)) / 2)) by ring]
    rw [mul_assoc √(C_S * C_O), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 2; dsimp only [γ]; ring
  have hS_dom : ∀ m : ℕ, (2 : ℝ) ^ (m * N) * √(S m * O m) ≤
      (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) * ((2 : ℝ) ^ (-γ)) ^ m := fun m ↦ by
    rw [← hA m]
    dsimp only [S]
    gcongr
    exact min_le_left _ _
  have hS_summ : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m * N) * √(S m * O m) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hS_dom
      ((summable_geometric_of_lt_one (by positivity) hlt1).mul_left _)
  refine ⟨hS_summ, ?_⟩
  -- Bound 1: tail sum m ≥ i
  let T' : ℕ → ℝ := fun m ↦
    (2 : ℝ) ^ (m * N) * √((C_S * min ((2 : ℝ) ^ (-(m : ℝ) * d)) ((2 : ℝ) ^ (-(n' : ℝ)))) * O m)
  have hT'_dom : ∀ m : ℕ, T' m ≤
      (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) * ((2 : ℝ) ^ (-γ)) ^ m := fun m ↦ by
    rw [← hA m]
    dsimp only [T']
    gcongr
    exact min_le_left _ _
  have hT'_summ : Summable T' :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hT'_dom
      ((summable_geometric_of_lt_one (by positivity) hlt1).mul_left _)
  have htail_eq : ∀ k : ℕ, (2 : ℝ) ^ ((i + k) * N) * √(S (i + k) * O (i + k)) = T' (i + k) :=
    fun k ↦ by
      have hsub : i - (i + k) = 0 := Nat.sub_eq_zero_of_le (Nat.le_add_right i k)
      simp [S, T', hsub]
  have htail_le_full : ∑' k : ℕ, (2 : ℝ) ^ ((i + k) * N) * √(S (i + k) * O (i + k)) ≤ ∑' m, T' m := by
    simp_rw [htail_eq]
    have hcomm : (fun k : ℕ ↦ T' (i + k)) = fun k ↦ T' (k + i) := by ext k; rw [add_comm]
    rw [hcomm]
    have hsplit := hT'_summ.sum_add_tsum_nat_add i
    have hnn : 0 ≤ ∑ k ∈ Finset.range i, T' k := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  let M₀ : ℕ := Nat.floor ((n' : ℝ) / d)
  have hM₀_le : (M₀ : ℝ) ≤ (n' : ℝ) / d := Nat.floor_le (by positivity)
  have hM₀_gt : (n' : ℝ) / d < ((M₀ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hT'_full : ∑' m, T' m ≤
      (16 + (1 - (2 : ℝ) ^ (-γ))⁻¹) * √(C_S * C_O) *
        (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
    rw [← hT'_summ.sum_add_tsum_nat_add (M₀ + 1)]
    -- Part A: m ≤ M₀
    have hPartA : ∑ m ∈ Finset.range (M₀ + 1), T' m ≤
        16 * √(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
      have htermA : ∀ m : ℕ, T' m ≤
          (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2)) *
            ((2 : ℝ) ^ ((N : ℝ) - p / 2)) ^ m := fun m ↦ by
        have hstep : T' m ≤ (2 : ℝ) ^ (m * N) *
            √((C_S * (2 : ℝ) ^ (-(n' : ℝ))) * O m) := by
          dsimp only [T']; gcongr; exact min_le_right _ _
        refine hstep.trans_eq ?_
        have hmul : (C_S * (2 : ℝ) ^ (-(n' : ℝ))) * O m =
            (C_S * C_O) * (2 : ℝ) ^ (4 * ϑ * (i : ℝ) - (n' : ℝ) - (m : ℝ) * p) := by
          dsimp only [O]
          rw [show (C_S * (2 : ℝ) ^ (-(n' : ℝ))) *
                (C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)) =
              (C_S * C_O) * ((2 : ℝ) ^ (4 * ϑ * (i : ℝ)) *
                ((2 : ℝ) ^ (-(n' : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p))) by ring]
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 2; ring
        rw [hmul, Real.sqrt_mul (by positivity), fc_sqrt_two_rpow,
          ← Real.rpow_natCast (2 : ℝ) (m * N), Nat.cast_mul,
          ← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) - p / 2)) m, ← Real.rpow_mul (by norm_num)]
        rw [show (2 : ℝ) ^ ((m : ℝ) * (N : ℝ)) *
              (√(C_S * C_O) * (2 : ℝ) ^ ((4 * ϑ * (i : ℝ) - (n' : ℝ) - (m : ℝ) * p) / 2)) =
            √(C_S * C_O) * ((2 : ℝ) ^ ((m : ℝ) * (N : ℝ)) *
              (2 : ℝ) ^ ((4 * ϑ * (i : ℝ) - (n' : ℝ) - (m : ℝ) * p) / 2)) by ring]
        rw [show √(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2) *
              (2 : ℝ) ^ (((N : ℝ) - p / 2) * (m : ℝ)) =
            √(C_S * C_O) * (((2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2)) *
              (2 : ℝ) ^ (((N : ℝ) - p / 2) * (m : ℝ))) by ring]
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 2; ring
      have hrA : (2 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) - p / 2) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((N : ℝ) - p / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hsumA := fc_geom_sum_le hrA (M₀ + 1)
      calc ∑ m ∈ Finset.range (M₀ + 1), T' m
          ≤ ∑ m ∈ Finset.range (M₀ + 1),
              (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2)) *
                ((2 : ℝ) ^ ((N : ℝ) - p / 2)) ^ m := Finset.sum_le_sum fun m _ ↦ htermA m
        _ = (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2)) *
              ∑ m ∈ Finset.range (M₀ + 1), ((2 : ℝ) ^ ((N : ℝ) - p / 2)) ^ m := by
            rw [← Finset.mul_sum]
        _ ≤ (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2)) *
              ((2 : ℝ) ^ ((N : ℝ) - p / 2)) ^ (M₀ + 1) :=
            mul_le_mul_of_nonneg_left hsumA (by positivity)
        _ ≤ 16 * √(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
            rw [pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) - p / 2)) M₀,
              ← Real.rpow_mul (by norm_num)]
            have h16 : (2 : ℝ) ^ ((N : ℝ) - p / 2) ≤ 16 := by
              calc (2 : ℝ) ^ ((N : ℝ) - p / 2) ≤ (2 : ℝ) ^ (4 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 16 := by norm_num
            have hexp : -(n' : ℝ) / 2 + ((N : ℝ) - p / 2) * (M₀ : ℝ) ≤ -(n' : ℝ) * fp := by
              have h1 : ((N : ℝ) - p / 2) * (M₀ : ℝ) ≤ ((N : ℝ) - p / 2) * ((n' : ℝ) / d) :=
                mul_le_mul_of_nonneg_left hM₀_le (by linarith)
              have h2 : -(n' : ℝ) / 2 + ((N : ℝ) - p / 2) * ((n' : ℝ) / d) = -(n' : ℝ) * fp := by
                dsimp only [fp]; field_simp; ring
              linarith
            have hpow : (2 : ℝ) ^ (-(n' : ℝ) / 2) * (2 : ℝ) ^ (((N : ℝ) - p / 2) * (M₀ : ℝ)) ≤
                (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
              rw [← Real.rpow_add (by norm_num)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            calc (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2)) *
                  ((2 : ℝ) ^ ((N : ℝ) - p / 2) * (2 : ℝ) ^ (((N : ℝ) - p / 2) * (M₀ : ℝ)))
                = (2 : ℝ) ^ ((N : ℝ) - p / 2) * (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) *
                    ((2 : ℝ) ^ (-(n' : ℝ) / 2) * (2 : ℝ) ^ (((N : ℝ) - p / 2) * (M₀ : ℝ))) := by
                    ring
              _ ≤ 16 * (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) *
                    (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
                  gcongr
              _ = 16 * √(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) *
                    (2 : ℝ) ^ (-(n' : ℝ) * fp) := by ring
    -- Part B: m ≥ M₀ + 1
    have hPartB : ∑' k, T' (k + (M₀ + 1)) ≤
        (1 - (2 : ℝ) ^ (-γ))⁻¹ * √(C_S * C_O) *
          (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
      have htermB : ∀ k : ℕ, T' (k + (M₀ + 1)) ≤
          (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * ((2 : ℝ) ^ (-γ)) ^ (M₀ + 1)) *
            ((2 : ℝ) ^ (-γ)) ^ k := fun k ↦ by
        calc T' (k + (M₀ + 1))
            ≤ (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) * ((2 : ℝ) ^ (-γ)) ^ (k + (M₀ + 1)) :=
              hT'_dom (k + (M₀ + 1))
          _ = (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * ((2 : ℝ) ^ (-γ)) ^ (M₀ + 1)) *
                ((2 : ℝ) ^ (-γ)) ^ k := by rw [pow_add]; ring
      have hsumm_shift : Summable fun k ↦ T' (k + (M₀ + 1)) :=
        (summable_nat_add_iff (M₀ + 1)).mpr hT'_summ
      have hsumm_rhs : Summable fun k : ℕ ↦
          (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * ((2 : ℝ) ^ (-γ)) ^ (M₀ + 1)) *
            ((2 : ℝ) ^ (-γ)) ^ k :=
        (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
      have hpowM : ((2 : ℝ) ^ (-γ)) ^ (M₀ + 1) ≤ (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)), ← Real.rpow_mul (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h1 : -γ * ((M₀ + 1 : ℕ) : ℝ) ≤ -γ * ((n' : ℝ) / d) := by nlinarith
        have h2 : -γ * ((n' : ℝ) / d) = -(n' : ℝ) * fp := by dsimp only [γ, fp]; field_simp
        linarith
      calc ∑' k, T' (k + (M₀ + 1))
          ≤ ∑' k, (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * ((2 : ℝ) ^ (-γ)) ^ (M₀ + 1)) *
              ((2 : ℝ) ^ (-γ)) ^ k := Summable.tsum_le_tsum htermB hsumm_shift hsumm_rhs
        _ = (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * ((2 : ℝ) ^ (-γ)) ^ (M₀ + 1)) *
              (1 - (2 : ℝ) ^ (-γ))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1]
        _ ≤ (1 - (2 : ℝ) ^ (-γ))⁻¹ * √(C_S * C_O) *
              (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
            have hinv : 0 ≤ (1 - (2 : ℝ) ^ (-γ))⁻¹ := inv_nonneg.mpr (by linarith)
            calc (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * ((2 : ℝ) ^ (-γ)) ^ (M₀ + 1)) *
                  (1 - (2 : ℝ) ^ (-γ))⁻¹
                = ((1 - (2 : ℝ) ^ (-γ))⁻¹ * √(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) *
                    ((2 : ℝ) ^ (-γ)) ^ (M₀ + 1) := by ring
              _ ≤ ((1 - (2 : ℝ) ^ (-γ))⁻¹ * √(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) *
                    (2 : ℝ) ^ (-(n' : ℝ) * fp) :=
                  mul_le_mul_of_nonneg_left hpowM (by positivity)
              _ = (1 - (2 : ℝ) ^ (-γ))⁻¹ * √(C_S * C_O) *
                    (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by ring
    linarith
  -- Bound 2: head sum m < i
  have hhead_le : ∑ m ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - m) *
      ((2 : ℝ) ^ (m * N) * √(S m * O m)) ≤
      √(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
    by_cases hid : (i : ℝ) * d ≤ (n' : ℝ)
    · -- Case 1: i * d ≤ n'
      have hterm1 : ∀ m ∈ Finset.range i,
          (4 : ℝ)⁻¹ ^ (i - m) * ((2 : ℝ) ^ (m * N) * √(S m * O m)) ≤
            (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2 + (i : ℝ) / 2)) *
              ((2 : ℝ) ^ ((N : ℝ) - p / 2 - 1 / 2)) ^ m := fun m hm ↦ by
        have hmi : m ≤ i := le_of_lt (Finset.mem_range.mp hm)
        have hcast : ((i - m : ℕ) : ℝ) = (i : ℝ) - (m : ℝ) := Nat.cast_sub hmi
        have hstep : (4 : ℝ)⁻¹ ^ (i - m) * ((2 : ℝ) ^ (m * N) * √(S m * O m)) ≤
            (4 : ℝ)⁻¹ ^ (i - m) * ((2 : ℝ) ^ (m * N) *
              √((C_S * ((2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ)))) * O m)) := by
          dsimp only [S]; gcongr; exact min_le_right _ _
        refine hstep.trans_eq ?_
        have hmul : (C_S * ((2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ)))) * O m =
            (C_S * C_O) * (2 : ℝ) ^ (4 * ϑ * (i : ℝ) + 5 * ((i : ℝ) - (m : ℝ)) - (n' : ℝ) -
              (m : ℝ) * p) := by
          dsimp only [O]
          rw [hcast, show (C_S * ((2 : ℝ) ^ (5 * ((i : ℝ) - (m : ℝ))) * (2 : ℝ) ^ (-(n' : ℝ)))) *
                (C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)) =
              (C_S * C_O) * ((2 : ℝ) ^ (4 * ϑ * (i : ℝ)) *
                ((2 : ℝ) ^ (5 * ((i : ℝ) - (m : ℝ))) *
                  ((2 : ℝ) ^ (-(n' : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)))) by ring]
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 2; ring
        rw [hmul, Real.sqrt_mul (by positivity), fc_sqrt_two_rpow, fc_inv_four_pow, hcast,
          ← Real.rpow_natCast (2 : ℝ) (m * N), Nat.cast_mul,
          ← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) - p / 2 - 1 / 2)) m,
          ← Real.rpow_mul (by norm_num)]
        rw [show (2 : ℝ) ^ (-(2 * ((i : ℝ) - (m : ℝ)))) * ((2 : ℝ) ^ ((m : ℝ) * (N : ℝ)) *
              (√(C_S * C_O) * (2 : ℝ) ^ ((4 * ϑ * (i : ℝ) + 5 * ((i : ℝ) - (m : ℝ)) -
                (n' : ℝ) - (m : ℝ) * p) / 2))) =
            √(C_S * C_O) * (((2 : ℝ) ^ (-(2 * ((i : ℝ) - (m : ℝ)))) *
              (2 : ℝ) ^ ((m : ℝ) * (N : ℝ))) *
              (2 : ℝ) ^ ((4 * ϑ * (i : ℝ) + 5 * ((i : ℝ) - (m : ℝ)) -
                (n' : ℝ) - (m : ℝ) * p) / 2)) by ring]
        rw [show √(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) *
              (2 : ℝ) ^ (-(n' : ℝ) / 2 + (i : ℝ) / 2) *
              (2 : ℝ) ^ (((N : ℝ) - p / 2 - 1 / 2) * (m : ℝ)) =
            √(C_S * C_O) * (((2 : ℝ) ^ (2 * ϑ * (i : ℝ)) *
              (2 : ℝ) ^ (-(n' : ℝ) / 2 + (i : ℝ) / 2)) *
              (2 : ℝ) ^ (((N : ℝ) - p / 2 - 1 / 2) * (m : ℝ))) by ring]
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2; ring
      have hr1 : (2 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) - p / 2 - 1 / 2) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((N : ℝ) - p / 2 - 1 / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc ∑ m ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - m) * ((2 : ℝ) ^ (m * N) * √(S m * O m))
          ≤ ∑ m ∈ Finset.range i,
              (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2 + (i : ℝ) / 2)) *
                ((2 : ℝ) ^ ((N : ℝ) - p / 2 - 1 / 2)) ^ m := Finset.sum_le_sum hterm1
        _ = (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2 + (i : ℝ) / 2)) *
              ∑ m ∈ Finset.range i, ((2 : ℝ) ^ ((N : ℝ) - p / 2 - 1 / 2)) ^ m := by
            rw [← Finset.mul_sum]
        _ ≤ (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) / 2 + (i : ℝ) / 2)) *
              ((2 : ℝ) ^ ((N : ℝ) - p / 2 - 1 / 2)) ^ i :=
            mul_le_mul_of_nonneg_left (fc_geom_sum_le hr1 i) (by positivity)
        _ ≤ √(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ ((N : ℝ) - p / 2 - 1 / 2)) i,
              ← Real.rpow_mul (by norm_num), mul_assoc (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))),
              ← Real.rpow_add (by norm_num)]
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
            have hi_le : (i : ℝ) ≤ (n' : ℝ) / d := (le_div_iff₀ (by linarith)).mpr hid
            have h1 : ((N : ℝ) - p / 2) * (i : ℝ) ≤ ((N : ℝ) - p / 2) * ((n' : ℝ) / d) :=
              mul_le_mul_of_nonneg_left hi_le (by linarith)
            have h2 : -(n' : ℝ) / 2 + ((N : ℝ) - p / 2) * ((n' : ℝ) / d) = -(n' : ℝ) * fp := by
              dsimp only [fp]; field_simp; ring
            linarith
    · -- Case 2: n' < i * d
      have hid' : (n' : ℝ) < (i : ℝ) * d := not_le.mp hid
      have hterm2 : ∀ m ∈ Finset.range i,
          (4 : ℝ)⁻¹ ^ (i - m) * ((2 : ℝ) ^ (m * N) * √(S m * O m)) ≤
            (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-2 * (i : ℝ))) *
              ((2 : ℝ) ^ (2 + (N : ℝ) - (d + p) / 2)) ^ m := fun m hm ↦ by
        have hmi : m ≤ i := le_of_lt (Finset.mem_range.mp hm)
        have hcast : ((i - m : ℕ) : ℝ) = (i : ℝ) - (m : ℝ) := Nat.cast_sub hmi
        calc (4 : ℝ)⁻¹ ^ (i - m) * ((2 : ℝ) ^ (m * N) * √(S m * O m))
            ≤ (4 : ℝ)⁻¹ ^ (i - m) *
                ((√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) * ((2 : ℝ) ^ (-γ)) ^ m) :=
              mul_le_mul_of_nonneg_left (hS_dom m) (by positivity)
          _ = (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-2 * (i : ℝ))) *
                ((2 : ℝ) ^ (2 + (N : ℝ) - (d + p) / 2)) ^ m := by
              rw [fc_inv_four_pow, hcast, ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) m,
                ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ (2 + (N : ℝ) - (d + p) / 2)) m,
                ← Real.rpow_mul (by norm_num)]
              rw [show (2 : ℝ) ^ (-(2 * ((i : ℝ) - (m : ℝ)))) *
                    (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-γ * (m : ℝ))) =
                  (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) *
                    ((2 : ℝ) ^ (-(2 * ((i : ℝ) - (m : ℝ)))) * (2 : ℝ) ^ (-γ * (m : ℝ))) by ring]
              rw [mul_assoc (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 2; dsimp only [γ]; ring
      have hr2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 + (N : ℝ) - (d + p) / 2) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (2 + (N : ℝ) - (d + p) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc ∑ m ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - m) * ((2 : ℝ) ^ (m * N) * √(S m * O m))
          ≤ ∑ m ∈ Finset.range i,
              (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-2 * (i : ℝ))) *
                ((2 : ℝ) ^ (2 + (N : ℝ) - (d + p) / 2)) ^ m := Finset.sum_le_sum hterm2
        _ = (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-2 * (i : ℝ))) *
              ∑ m ∈ Finset.range i, ((2 : ℝ) ^ (2 + (N : ℝ) - (d + p) / 2)) ^ m := by
            rw [← Finset.mul_sum]
        _ ≤ (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-2 * (i : ℝ))) *
              ((2 : ℝ) ^ (2 + (N : ℝ) - (d + p) / 2)) ^ i :=
            mul_le_mul_of_nonneg_left (fc_geom_sum_le hr2 i) (by positivity)
        _ ≤ √(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 + (N : ℝ) - (d + p) / 2)) i,
              ← Real.rpow_mul (by norm_num), mul_assoc (√(C_S * C_O) * (2 : ℝ) ^ (2 * ϑ * (i : ℝ))),
              ← Real.rpow_add (by norm_num)]
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
            have h1 : -2 * (i : ℝ) + (2 + (N : ℝ) - (d + p) / 2) * (i : ℝ) =
                -((i : ℝ) * d) * fp := by dsimp only [fp]; field_simp; ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right (by linarith) hfp_pos.le
  -- Bound 3: 4^{-i}
  have hfour_le : (4 : ℝ)⁻¹ ^ i ≤ 4 * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
    rw [fc_inv_four_pow]
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4eq, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hn'_bd : (n' : ℝ) ≤ (501 / 100 : ℝ) * (i : ℝ) + 7 := by nlinarith
    have hprod : (n' : ℝ) * fp ≤ ((501 / 100 : ℝ) * (i : ℝ) + 7) * (10 / 49) :=
      mul_le_mul hn'_bd hfp_le hfp_pos.le (by positivity)
    have hϑi : 0 ≤ 2 * ϑ * (i : ℝ) := by positivity
    linarith
  exact (add_le_add (add_le_add (htail_le_full.trans hT'_full) hhead_le) hfour_le).trans_eq (by ring)

/-! ### Stage 4: Carrier, ball bounds, and single-layer Markov bound -/

private lemma fc_carrier (hF : IsFib F) (hD : FiveData K σ d b C)
    (Θ₀ : Set Θ) (hΘ₀_sub : Θ₀ ⊆ F.good)
    (τ : ProbabilityTheory.Kernel Θ (Z j (l + 2)))
    (hτ0 : ∀ θ, θ ∉ Θ₀ → τ θ = 0)
    (hτ_le : ∀ θ ∈ Θ₀, τ θ ≤ (F.fib σ θ).map F.reg) :
    ∀ θ : Θ, ∃ G, IsCompact G ∧ G ⊆ sing (F.mat θ) (F.reg '' K) ∧ τ θ Gᶜ = 0 := by
  obtain ⟨e, he⟩ := hF.reg_equiv
  have hreg_cont : Continuous F.reg := he ▸ e.continuous
  have hreg_meas : Measurable F.reg := hreg_cont.measurable
  have hreg_inj : Function.Injective F.reg := he ▸ e.injective
  obtain ⟨Γ, hΓ_comp, hΓ_sing, hΓ_ae⟩ := hD.rel
  intro θ
  by_cases hθ : θ ∈ Θ₀
  · let Sθ : Set (Mat l 2 × Z 3 2) :=
      (fun p : Mat l 2 × Z 3 2 ↦ (F.join θ p.1, p.2)) ⁻¹' Γ ∩ (box l 2 1 ×ˢ univ)
    have hS_closed : IsClosed Sθ :=
      (hΓ_comp.isClosed.preimage (((hF.join_cont θ).comp continuous_fst).prodMk continuous_snd)).inter
        ((fc_isCompact_box l 2 1).isClosed.prod isClosed_univ)
    have hS_sub : Sθ ⊆ box l 2 1 ×ˢ (Prod.snd '' Γ) := by
      rintro ⟨B, z⟩ ⟨h1, h2, _⟩
      exact ⟨h2, ⟨(F.join θ B, z), h1, rfl⟩⟩
    have hS_comp : IsCompact Sθ :=
      IsCompact.of_isClosed_subset
        ((fc_isCompact_box l 2 1).prod (hΓ_comp.image continuous_snd)) hS_closed hS_sub
    let G₀ : Set (Z 3 2) := Prod.snd '' Sθ
    have hG₀_comp : IsCompact G₀ := hS_comp.image continuous_snd
    refine ⟨F.reg '' G₀, hG₀_comp.image hreg_cont, ?_, ?_⟩
    · rintro x ⟨z, ⟨⟨B, z'⟩, ⟨hΓz, hBbox, _⟩, rfl⟩, rfl⟩
      have hsing := hΓ_sing (F.join θ B, z') hΓz
      refine ⟨⟨z', hsing.1, rfl⟩, ?_⟩
      rintro y ⟨w, hwK, rfl⟩ hPA
      have hglue : glue l 2 (F.quo θ w) = glue l 2 (F.quo θ z') := by
        rw [← hF.PA_mat θ w, ← hF.PA_mat θ z', hPA]
      have hquo : F.quo θ w = F.quo θ z' := (glue l 2).injective hglue
      have hPAj : PA (F.join θ B) w = PA (F.join θ B) z' := by
        rw [← hF.PA_quo θ B w, ← hF.PA_quo θ B z', hquo]
      rw [hsing.2 w hwK hPAj]
    · have hG_meas : MeasurableSet (F.reg '' G₀)ᶜ :=
        (hG₀_comp.image hreg_cont).isClosed.measurableSet.compl
      have hG₀_meas : MeasurableSet G₀ᶜ := hG₀_comp.isClosed.measurableSet.compl
      have hpre : F.reg ⁻¹' (F.reg '' G₀)ᶜ = G₀ᶜ := by
        rw [Set.preimage_compl, Set.preimage_image_eq _ hreg_inj]
      have h0 : F.fib σ θ G₀ᶜ = 0 := by
        have hjoin_m : Measurable fun B ↦ σ (F.join θ B) :=
          σ.measurable.comp (hF.join_cont θ).measurable
        rw [Fib.fib, Measure.bind_apply hG₀_meas hjoin_m.aemeasurable]
        have hB0 : ∀ B : Mat l 2, σ (F.join θ B) G₀ᶜ = 0 := fun B ↦ by
          by_cases hB : B ∈ box l 2 1
          · have hsub : G₀ᶜ ⊆ {z | (F.join θ B, z) ∉ Γ} := fun z hz hmem ↦
              hz ⟨(B, z), ⟨hmem, hB, trivial⟩, rfl⟩
            exact measure_mono_null hsub (hΓ_ae (F.join θ B))
          · have hnot : F.join θ B ∉ box 3 2 1 := fun hmem ↦
              hB (hF.bounded θ (hΘ₀_sub hθ) B hmem).2
            rw [hD.test.chart _ hnot]; simp
        simp [hB0]
      exact le_antisymm
        ((Measure.le_iff.mp (hτ_le θ hθ) _ hG_meas).trans
          (by rw [Measure.map_apply hreg_meas hG_meas, hpre, h0]))
        (zero_le)
  · exact ⟨∅, isCompact_empty, empty_subset _, by rw [hτ0 θ hθ]; simp⟩

private lemma fc_layer_bound (hF : IsFib F) (hD : FiveData K σ d b C) (hd : 49 / 10 ≤ d)
    (hd5 : d ≤ 5) {p ϑ δ : ℝ} (hp0 : 0 ≤ p) (hpN : p ≤ (l : ℝ) + 2)
    (hpos : 2 * ((l : ℝ) + 2) < d + p) (hϑ : 0 < ϑ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    ∃ C_T : ℝ, 0 < C_T ∧
      ∀ (i n' : ℕ), (n' : ℝ) ≤ (5 + δ) * (i : ℝ) + 7 →
        let Θ₀ : Set Θ := F.good ∩ F.mat ⁻¹' box j (l + 2) 4
        let Ret : Θ → Set (Z l 2) := fun θ ↦
          {y | ∀ m : ℕ, ϑ * (i : ℝ) ≤ (m : ℝ) → cm m (F.out σ θ) y ≤ (2 : ℝ) ^ (-(m : ℝ) * p)}
        let fib' : Θ → Measure (Z 3 2) := fun θ ↦ (F.fib σ θ).restrict (F.quo θ ⁻¹' Ret θ)
        let out' : Θ → Measure (Z l 2) := fun θ ↦ (fib' θ).map (F.quo θ)
        let Layer : Set (Z 3 2) :=
          {z | 32 * (2 : ℝ) ^ (-(n' : ℝ)) < cm i (avg σ) z ∧
            cm i (avg σ) z ≤ 64 * (2 : ℝ) ^ (-(n' : ℝ))}
        let fp : ℝ := (d + p - 2 * ((l : ℝ) + 2)) / (2 * d)
        let Bad : Θ → Set (Z 3 2) := fun θ ↦
          {z | z ∈ Layer ∧ 0 < cm i (fib' θ) z ∧
            C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * ϑ - δ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) <
              (32 * (2 : ℝ) ^ (-(n' : ℝ))) / cm i (F.fib σ θ) z * cm i (out' θ) (F.quo θ z)}
        ∃ g : Θ → ℝ≥0∞, Measurable g ∧
          (∀ θ ∈ Θ₀, fib' θ (Bad θ) ≤ g θ) ∧
          ∫⁻ θ in Θ₀, g θ ∂F.dir ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * δ)) := by
  obtain ⟨hjl, hj1, hl1⟩ := hF.dims
  have hl2 : l ≤ 2 := by omega
  have hN1 : 1 ≤ l + 2 := by omega
  have hN3 : 3 ≤ l + 2 := by omega
  have hN4 : l + 2 ≤ 4 := by omega
  have hNcast : ((l + 2 : ℕ) : ℝ) = (l : ℝ) + 2 := by push_cast; ring
  have hW : (0 : ℝ) < (8 : ℝ) ^ 9 := by positivity
  obtain ⟨C_pair, hC_pair0, hpair⟩ := pairing_avg hj1 hN1 4 ((8 : ℝ) ^ 9) (by norm_num) hW
  obtain ⟨C_rat, hC_rat0, hrat⟩ := ratio_pairing j (l + 2) 4
  let C_S : ℝ := max ((3 : ℝ) ^ d * max C 0) ((7 : ℝ) ^ 5 * 64)
  let C_O : ℝ := (3 : ℝ) ^ 4 * 16
  let γ : ℝ := (d + p - 2 * ((l : ℝ) + 2)) / 2
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  let C_sum : ℝ := (17 + (1 - (2 : ℝ) ^ (-γ))⁻¹) * √(C_S * C_O) + 4
  let C_M : ℝ := max C_rat 1
  let C_P : ℝ := max C_pair 1
  let C_T : ℝ := C_M * (C_P * C_sum)
  have hCS_pos : 0 < C_S := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hCO_pos : 0 < C_O := by dsimp only [C_O]; positivity
  have hlt1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hCsum_pos : 0 < C_sum := by
    have hinv : 0 ≤ (1 - (2 : ℝ) ^ (-γ))⁻¹ := inv_nonneg.mpr (by linarith)
    dsimp only [C_sum]
    positivity
  have hCM_pos : 0 < C_M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hCP_pos : 0 < C_P := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hCT_pos : 0 < C_T := mul_pos hCM_pos (mul_pos hCP_pos hCsum_pos)
  refine ⟨C_T, hCT_pos, ?_⟩
  intro i n' hn' Θ₀ Ret fib' out' Layer fp Bad
  obtain ⟨e, he⟩ := hF.reg_equiv
  have hreg_cont : Continuous F.reg := he ▸ e.continuous
  have hreg_meas : Measurable F.reg := hreg_cont.measurable
  have hreg_inj : Function.Injective F.reg := he ▸ e.injective
  have hreg_pre_ball : ∀ (x : Z j (l + 2)) (r : ℝ),
      F.reg ⁻¹' Metric.closedBall x r ⊆ Metric.closedBall (e.symm x) (3 * r) := by
    intro x r z hz
    simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have h1 : F.reg (z - e.symm x) = F.reg z - x := by
      rw [← he, map_sub, e.apply_symm_apply]
    have h2 := (hF.reg_norm (z - e.symm x)).2
    rw [h1] at h2
    linarith
  have hΘ₀_meas : MeasurableSet Θ₀ :=
    hF.good_meas.inter (hF.mat_meas (fc_measurableSet_box j (l + 2) 4))
  have hRetSet_meas : MeasurableSet {q : Θ × Z l 2 | q.2 ∈ Ret q.1} := by
    have heq : {q : Θ × Z l 2 | q.2 ∈ Ret q.1} =
        ⋂ (m : ℕ) (_ : ϑ * (i : ℝ) ≤ (m : ℝ)),
          {q : Θ × Z l 2 | cm m (F.out σ q.1) q.2 ≤ (2 : ℝ) ^ (-(m : ℝ) * p)} := by
      ext q; simp [Ret]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_cm_out hF hD.test.mass_le hD.test.chart m) measurable_const
  have hSret_meas : MeasurableSet {q : Θ × Z 3 2 | F.quo q.1 q.2 ∈ Ret q.1} :=
    hRetSet_meas.preimage (measurable_fst.prodMk hF.quo_meas)
  have hRet_meas : ∀ θ, MeasurableSet (Ret θ) := fun θ ↦
    hRetSet_meas.preimage (measurable_const.prodMk measurable_id)
  have hLayer_meas : MeasurableSet Layer :=
    (measurableSet_lt measurable_const (fc_measurable_cm i (avg σ))).inter
      (measurableSet_le (fc_measurable_cm i (avg σ)) measurable_const)
  classical
  obtain ⟨κ₀, hκ_fin, hκ_pos, hκ_neg⟩ : ∃ κ₀ : ProbabilityTheory.Kernel Θ (Z 3 2),
      ProbabilityTheory.IsFiniteKernel κ₀ ∧ (∀ θ ∈ Θ₀, κ₀ θ = F.fib σ θ) ∧
        ∀ θ, θ ∉ Θ₀ → κ₀ θ = 0 :=
    ⟨fc_cut hF hD.test.mass_le hΘ₀_meas, fc_cut_finite hF hD hΘ₀_meas inter_subset_left,
      fun _ h ↦ fc_cut_pos hF hD.test.mass_le hΘ₀_meas h,
      fun _ h ↦ fc_cut_neg hF hD.test.mass_le hΘ₀_meas h⟩
  let τ : ProbabilityTheory.Kernel Θ (Z j (l + 2)) :=
    fc_restrict_map_kernel κ₀ hSret_meas hreg_meas
  have hτ_eq_pos : ∀ θ ∈ Θ₀, τ θ = (fib' θ).map F.reg := fun θ hθ ↦ by
    change ((κ₀ θ).restrict (F.quo θ ⁻¹' Ret θ)).map F.reg = _; rw [hκ_pos θ hθ]
  have hτ_eq_neg : ∀ θ, θ ∉ Θ₀ → τ θ = 0 := fun θ hθ ↦ by
    change ((κ₀ θ).restrict (F.quo θ ⁻¹' Ret θ)).map F.reg = _; rw [hκ_neg θ hθ]; simp
  have hτ_univ : ∀ θ, τ θ univ ≤ 16 := fun θ ↦ by
    by_cases hθ : θ ∈ Θ₀
    · rw [hτ_eq_pos θ hθ, Measure.map_apply hreg_meas MeasurableSet.univ, Set.preimage_univ]
      exact (Measure.restrict_apply_le _ _).trans
        (fib_univ_le hF hD.test.mass_le hD.test.chart hθ.1).1
    · rw [hτ_eq_neg θ hθ]; simp
  have : ProbabilityTheory.IsFiniteKernel τ := ⟨⟨16, ENNReal.ofNat_lt_top, fun θ ↦ hτ_univ θ⟩⟩
  have hτ_PA : ∀ θ ∈ Θ₀, (τ θ).map (PA (F.mat θ)) = (out' θ).map (glue l 2) := fun θ hθ ↦ by
    rw [hτ_eq_pos θ hθ]
    have hPA_m : Measurable (PA (F.mat θ)) :=
      (fc_continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
    have hquo_m : Measurable (F.quo θ) :=
      hF.quo_meas.comp (measurable_const.prodMk measurable_id)
    change _ = ((fib' θ).map (F.quo θ)).map (glue l 2)
    rw [Measure.map_map hPA_m hreg_meas, Measure.map_map (glue l 2).continuous.measurable hquo_m]
    congr 1; funext z; exact hF.PA_mat θ z
  have hout'_eq : ∀ θ ∈ Θ₀, out' θ = (F.out σ θ).restrict (Ret θ) := fun θ _ ↦
    fc_map_restrict_preimage (F.fib σ θ)
      (hF.quo_meas.comp (measurable_const.prodMk measurable_id)) (hRet_meas θ)
  let lam : Measure Θ := F.dir.restrict Θ₀
  have hlam_mat : ∀ f : Mat j (l + 2) → ℝ≥0∞, Measurable f →
      ∫⁻ θ, f (F.mat θ) ∂lam ≤ 8 * ∫⁻ A in box j (l + 2) 4, f A := fun f hf ↦ by
    calc ∫⁻ θ, f (F.mat θ) ∂lam
        = ∫⁻ θ in Θ₀, f (F.mat θ) ∂F.dir := rfl
      _ ≤ ∫⁻ θ in F.mat ⁻¹' box j (l + 2) 4, f (F.mat θ) ∂F.dir :=
          lintegral_mono_set inter_subset_right
      _ = ∫⁻ θ, (box j (l + 2) 4).indicator f (F.mat θ) ∂F.dir := by
          rw [← lintegral_indicator (hF.mat_meas (fc_measurableSet_box j (l + 2) 4))]
          congr 1
      _ ≤ 8 * ∫⁻ A, (box j (l + 2) 4).indicator f A :=
          hF.mat_le _ (hf.indicator (fc_measurableSet_box j (l + 2) 4))
      _ = 8 * ∫⁻ A in box j (l + 2) 4, f A := by
          rw [lintegral_indicator (fc_measurableSet_box j (l + 2) 4)]
  have hlam_univ : lam univ ≤ ENNReal.ofReal ((8 : ℝ) ^ 9) := by
    have h1 := hlam_mat (fun _ ↦ 1) measurable_const
    simp only [lintegral_const, one_mul] at h1
    have hdim : (l + 2) * j ≤ 8 := by
      have hj2 : j ≤ 2 := by omega
      exact Nat.mul_le_mul hN4 hj2
    calc lam univ ≤ 8 * (volume : Measure (Mat j (l + 2))) (box j (l + 2) 4) := by
            simpa using h1
      _ = 8 * ENNReal.ofReal 8 ^ ((l + 2) * j) := by
            rw [fc_volume_box j (l + 2) (by norm_num)]; norm_num
      _ ≤ 8 * ENNReal.ofReal 8 ^ 8 := by
            have h18 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 8 := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by norm_num)
            exact mul_le_mul_right (pow_le_pow_right₀ h18 hdim) 8
      _ = ENNReal.ofReal ((8 : ℝ) ^ 9) := by
            rw [← ENNReal.ofReal_pow (by norm_num),
              show (8 : ℝ≥0∞) = ENNReal.ofReal 8 from (ENNReal.ofReal_ofNat _).symm,
              ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
  have : IsFiniteMeasure (avg σ) :=
    ⟨lt_of_le_of_lt (fc_avg_univ_le hD.test) ENNReal.ofReal_lt_top⟩
  let ν : Measure (Z j (l + 2)) := ((avg σ).restrict Layer).map F.reg
  have hν_univ : ν univ ≤ ENNReal.ofReal ((8 : ℝ) ^ 9) := by
    rw [Measure.map_apply hreg_meas MeasurableSet.univ]
    calc (avg σ).restrict Layer univ
        ≤ avg σ univ := Measure.restrict_apply_le _ _
      _ ≤ ENNReal.ofReal 64 := fc_avg_univ_le hD.test
      _ ≤ ENNReal.ofReal ((8 : ℝ) ^ 9) := ENNReal.ofReal_le_ofReal (by norm_num)
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hν_univ ENNReal.ofReal_lt_top⟩
  have hν_compl : ν (F.reg '' K)ᶜ = 0 := by
    rw [Measure.map_apply hreg_meas (hD.compact.image hreg_cont).isClosed.measurableSet.compl,
      Set.preimage_compl, Set.preimage_image_eq _ hreg_inj]
    exact le_antisymm
      ((Measure.restrict_apply_le _ _).trans (fc_avg_compl_zero hD.compact hD.test).le)
      (zero_le)
  -- Ball bounds S and O
  let S : ℕ → ℝ := fun m ↦ C_S * min ((2 : ℝ) ^ (-(m : ℝ) * d))
    ((2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ)))
  let O : ℕ → ℝ := fun m ↦ C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)
  have hν_frost : ∀ (x : Z j (l + 2)) (r : ℝ), 0 < r →
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal (((3 : ℝ) ^ d * max C 0) * r ^ d) := fun x r hr ↦ by
    rw [Measure.map_apply hreg_meas Metric.isClosed_closedBall.measurableSet]
    calc (avg σ).restrict Layer (F.reg ⁻¹' Metric.closedBall x r)
        ≤ avg σ (Metric.closedBall (e.symm x) (3 * r)) :=
          (Measure.restrict_apply_le _ _).trans (measure_mono (hreg_pre_ball x r))
      _ ≤ ENNReal.ofReal (C * (3 * r) ^ d) := hD.source (e.symm x) (3 * r) (by linarith)
      _ ≤ ENNReal.ofReal (((3 : ℝ) ^ d * max C 0) * r ^ d) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow (by norm_num) hr.le]
          have : C * ((3 : ℝ) ^ d * r ^ d) ≤ max C 0 * ((3 : ℝ) ^ d * r ^ d) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          exact this.trans_eq (by ring)
  have hS_bound : ∀ m, 0 ≤ S m ∧
      ∀ x, ν (Metric.closedBall x ((2 : ℝ)⁻¹ ^ m)) ≤ ENNReal.ofReal (S m) := fun m ↦ by
    refine ⟨by dsimp only [S]; positivity, fun x ↦ ?_⟩
    have h1 : ν (Metric.closedBall x ((2 : ℝ)⁻¹ ^ m)) ≤
        ENNReal.ofReal (C_S * (2 : ℝ) ^ (-(m : ℝ) * d)) := by
      calc ν (Metric.closedBall x ((2 : ℝ)⁻¹ ^ m))
          ≤ ENNReal.ofReal (((3 : ℝ) ^ d * max C 0) * ((2 : ℝ)⁻¹ ^ m) ^ d) :=
            hν_frost x _ (by positivity)
        _ ≤ ENNReal.ofReal (C_S * (2 : ℝ) ^ (-(m : ℝ) * d)) := by
            apply ENNReal.ofReal_le_ofReal
            rw [fc_inv_two_pow, ← Real.rpow_mul (by norm_num)]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h2 : ν (Metric.closedBall x ((2 : ℝ)⁻¹ ^ m)) ≤
        ENNReal.ofReal (C_S * ((2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ)))) := by
      let M : ℕ := 3 * 2 ^ (i - m)
      have hM : (2 : ℝ) ^ i * (3 * (2 : ℝ)⁻¹ ^ m) ≤ (M : ℝ) := by
        dsimp only [M]
        push_cast
        by_cases hmi : m ≤ i
        · have h1' : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ m = (2 : ℝ) ^ (i - m) := by
            have hsplit : (2 : ℝ) ^ i = (2 : ℝ) ^ (i - m) * (2 : ℝ) ^ m := by
              rw [← pow_add, Nat.sub_add_cancel hmi]
            rw [hsplit, mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
          rw [show (2 : ℝ) ^ i * (3 * (2 : ℝ)⁻¹ ^ m) = 3 * ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ m) by ring, h1']
        · have hsub : i - m = 0 := Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hmi))
          rw [hsub, pow_zero, mul_one]
          have hpow : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ m ≤ 1 := by
            rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
            exact pow_le_pow_right₀ (by norm_num) (le_of_lt (not_le.mp hmi))
          rw [show (2 : ℝ) ^ i * (3 * (2 : ℝ)⁻¹ ^ m) = 3 * ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ m) by ring]
          linarith
      obtain ⟨P, hPcard, hPcov⟩ := fc_cells_ball (e.symm x) i M hM
      have hsub : Metric.closedBall (e.symm x) (3 * (2 : ℝ)⁻¹ ^ m) ⊆ ⋃ q ∈ P, cube i q :=
        fun w hw ↦ mem_iUnion₂.mpr ⟨cell i w, hPcov w hw, rfl⟩
      have hcube_le : ∀ q, ((avg σ).restrict Layer) (cube i q) ≤
          ENNReal.ofReal (64 * (2 : ℝ) ^ (-(n' : ℝ))) := fun q ↦ by
        rw [Measure.restrict_apply (fc_measurableSet_cube i q)]
        by_cases hne : (cube i q ∩ Layer).Nonempty
        · rcases hne with ⟨z₀, hz₀q, hz₀L⟩
          have hq : cell i z₀ = q := hz₀q
          calc avg σ (cube i q ∩ Layer)
              ≤ avg σ (cube i q) := measure_mono inter_subset_left
            _ = ENNReal.ofReal ((avg σ).real (cube i q)) :=
                (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
            _ = ENNReal.ofReal (cm i (avg σ) z₀) := by rw [cm, hq]
            _ ≤ ENNReal.ofReal (64 * (2 : ℝ) ^ (-(n' : ℝ))) := ENNReal.ofReal_le_ofReal hz₀L.2
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
      have hPcard_le : (P.card : ℝ) ≤ (7 : ℝ) ^ 5 * (2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) := by
        have h1' : (P.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ 5 := by exact_mod_cast hPcard
        have h2' : (2 * (M : ℝ) + 1) ≤ 7 * (2 : ℝ) ^ (i - m) := by
          dsimp only [M]; push_cast
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (i - m) := one_le_pow₀ (by norm_num)
          linarith
        have h3' : (2 * (M : ℝ) + 1) ^ 5 ≤ (7 * (2 : ℝ) ^ (i - m)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) h2' 5
        have h4' : (7 * (2 : ℝ) ^ (i - m)) ^ 5 = (7 : ℝ) ^ 5 * (2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) := by
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) ((i - m) * 5)]
          congr 2; push_cast; ring
        exact h1'.trans (h3'.trans_eq h4')
      rw [Measure.map_apply hreg_meas Metric.isClosed_closedBall.measurableSet]
      calc (avg σ).restrict Layer (F.reg ⁻¹' Metric.closedBall x ((2 : ℝ)⁻¹ ^ m))
          ≤ (avg σ).restrict Layer (Metric.closedBall (e.symm x) (3 * (2 : ℝ)⁻¹ ^ m)) :=
            measure_mono (hreg_pre_ball x _)
        _ ≤ (avg σ).restrict Layer (⋃ q ∈ P, cube i q) := measure_mono hsub
        _ ≤ ∑ q ∈ P, (avg σ).restrict Layer (cube i q) := measure_biUnion_finset_le P _
        _ ≤ ∑ _q ∈ P, ENNReal.ofReal (64 * (2 : ℝ) ^ (-(n' : ℝ))) :=
            Finset.sum_le_sum fun q _ ↦ hcube_le q
        _ = ENNReal.ofReal ((P.card : ℝ) * (64 * (2 : ℝ) ^ (-(n' : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (C_S * ((2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ)))) := by
            apply ENNReal.ofReal_le_ofReal
            have hCS' : (7 : ℝ) ^ 5 * 64 ≤ C_S := le_max_right _ _
            have h1'' : (P.card : ℝ) * (64 * (2 : ℝ) ^ (-(n' : ℝ))) ≤
                ((7 : ℝ) ^ 5 * (2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ))) *
                  (64 * (2 : ℝ) ^ (-(n' : ℝ))) :=
              mul_le_mul_of_nonneg_right hPcard_le (by positivity)
            have h2'' : ((7 : ℝ) ^ 5 * 64) *
                  ((2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ))) ≤
                C_S * ((2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ))) :=
              mul_le_mul_of_nonneg_right hCS' (by positivity)
            exact (h1''.trans_eq (by ring)).trans h2''
    dsimp only [S]
    rcases le_total ((2 : ℝ) ^ (-(m : ℝ) * d))
        ((2 : ℝ) ^ (5 * ((i - m : ℕ) : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ))) with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  have hO_bound : ∀ m, 0 ≤ O m ∧
      ∀ θ y, ((τ θ).map (PA (F.mat θ))) (Metric.closedBall y ((2 : ℝ)⁻¹ ^ m)) ≤
        ENNReal.ofReal (O m) := fun m ↦ by
    refine ⟨by dsimp only [O]; positivity, fun θ y ↦ ?_⟩
    by_cases hθ : θ ∈ Θ₀
    · rw [hτ_PA θ hθ, Measure.map_apply (glue l 2).continuous.measurable
        Metric.isClosed_closedBall.measurableSet]
      have hpre : (glue l 2) ⁻¹' Metric.closedBall y ((2 : ℝ)⁻¹ ^ m) ⊆
          Metric.closedBall ((glue l 2).symm y) ((2 : ℝ)⁻¹ ^ m) := by
        intro z hz
        simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hz ⊢
        have h1 : glue l 2 (z - (glue l 2).symm y) = glue l 2 z - y := by
          rw [map_sub, (glue l 2).apply_symm_apply]
        exact (fc_norm_le_glue _).trans (h1.symm ▸ hz)
      have hM : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m ≤ ((1 : ℕ) : ℝ) := by
        rw [inv_pow, mul_inv_cancel₀ (by positivity)]; norm_num
      obtain ⟨P, hPcard, hPcov⟩ := fc_cells_ball ((glue l 2).symm y) m 1 hM
      have hPcard4 : (P.card : ℝ) ≤ (3 : ℝ) ^ 4 := by
        have h1 : P.card ≤ 3 ^ (l + 2) := hPcard
        have h2 : 3 ^ (l + 2) ≤ 3 ^ 4 := Nat.pow_le_pow_right (by norm_num) hN4
        exact_mod_cast h1.trans h2
      have hcube_le : ∀ q, out' θ (cube m q) ≤
          ENNReal.ofReal (16 * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)) := fun q ↦ by
        rw [hout'_eq θ hθ, Measure.restrict_apply (fc_measurableSet_cube m q)]
        have hfib16 : F.out σ θ univ ≤ 16 := by
          have hquo_m : Measurable (F.quo θ) :=
            hF.quo_meas.comp (measurable_const.prodMk measurable_id)
          rw [Fib.out, Measure.map_apply hquo_m MeasurableSet.univ, Set.preimage_univ]
          exact (fib_univ_le hF hD.test.mass_le hD.test.chart hθ.1).1
        have : IsFiniteMeasure (F.out σ θ) :=
          ⟨lt_of_le_of_lt hfib16 ENNReal.ofNat_lt_top⟩
        by_cases hm : ϑ * (i : ℝ) ≤ (m : ℝ)
        · by_cases hne : (cube m q ∩ Ret θ).Nonempty
          · rcases hne with ⟨y₀, hy₀q, hy₀R⟩
            have hq : cell m y₀ = q := hy₀q
            calc F.out σ θ (cube m q ∩ Ret θ)
                ≤ F.out σ θ (cube m q) := measure_mono inter_subset_left
              _ = ENNReal.ofReal ((F.out σ θ).real (cube m q)) :=
                  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
              _ = ENNReal.ofReal (cm m (F.out σ θ) y₀) := by rw [cm, hq]
              _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * p)) :=
                  ENNReal.ofReal_le_ofReal (hy₀R m hm)
              _ ≤ ENNReal.ofReal (16 * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)) := by
                  apply ENNReal.ofReal_le_ofReal
                  have hge1 : (1 : ℝ) ≤ 16 * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) := by
                    have : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) :=
                      Real.one_le_rpow (by norm_num) (by positivity)
                    linarith
                  exact le_mul_of_one_le_left (by positivity) hge1
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
        · have hmlt : (m : ℝ) < ϑ * (i : ℝ) := not_le.mp hm
          have hp4 : p ≤ 4 := by linarith [show ((l : ℝ) + 2) ≤ 4 by exact_mod_cast hN4]
          have hge16 : (16 : ℝ) ≤ 16 * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p) := by
            rw [mul_assoc, ← Real.rpow_add (by norm_num)]
            have hexp : 0 ≤ 4 * ϑ * (i : ℝ) + -(m : ℝ) * p := by
              have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              nlinarith
            have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * ϑ * (i : ℝ) + -(m : ℝ) * p) :=
              Real.one_le_rpow (by norm_num) hexp
            linarith
          calc F.out σ θ (cube m q ∩ Ret θ)
              ≤ F.out σ θ univ := measure_mono (subset_univ _)
            _ ≤ ENNReal.ofReal 16 := by simpa using hfib16
            _ ≤ ENNReal.ofReal (16 * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)) :=
                ENNReal.ofReal_le_ofReal hge16
      have hsub : Metric.closedBall ((glue l 2).symm y) ((2 : ℝ)⁻¹ ^ m) ⊆ ⋃ q ∈ P, cube m q :=
        fun w hw ↦ mem_iUnion₂.mpr ⟨cell m w, hPcov w hw, rfl⟩
      calc out' θ ((glue l 2) ⁻¹' Metric.closedBall y ((2 : ℝ)⁻¹ ^ m))
          ≤ out' θ (⋃ q ∈ P, cube m q) := measure_mono (hpre.trans hsub)
        _ ≤ ∑ q ∈ P, out' θ (cube m q) := measure_biUnion_finset_le P _
        _ ≤ ∑ _q ∈ P, ENNReal.ofReal (16 * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) *
              (2 : ℝ) ^ (-(m : ℝ) * p)) := Finset.sum_le_sum fun q _ ↦ hcube_le q
        _ = ENNReal.ofReal ((P.card : ℝ) * (16 * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) *
              (2 : ℝ) ^ (-(m : ℝ) * p))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (O m) := by
            apply ENNReal.ofReal_le_ofReal
            dsimp only [O, C_O]
            have := mul_le_mul_of_nonneg_right hPcard4
              (show 0 ≤ 16 * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p) by positivity)
            exact this.trans_eq (by ring)
    · rw [hτ_eq_neg θ hθ, Measure.map_zero]; simp
  -- Frost condition for pairing_avg
  let P_fr : ℝ := max ((3 : ℝ) ^ d * max C 0) (16 * C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)))
  have hfrost_all : ∃ d' β P : ℝ, ((l + 2 : ℕ) : ℝ) < d' ∧ d' ≤ (j : ℝ) + ((l + 2 : ℕ) : ℝ) ∧
      0 ≤ β ∧ β ≤ ((l + 2 : ℕ) : ℝ) ∧ 2 * ((l + 2 : ℕ) : ℝ) < d' + β ∧
      Frost ν d' P ∧ ∀ θ, Frost ((τ θ).map (PA (F.mat θ))) β P := by
    refine ⟨d, p, P_fr, ?_, ?_, hp0, ?_, ?_, ?_, ?_⟩
    · rw [hNcast]; linarith [show ((l : ℝ) + 2) ≤ 4 by exact_mod_cast hN4]
    · have : (j : ℝ) + ((l + 2 : ℕ) : ℝ) = 5 := by exact_mod_cast (by omega : j + (l + 2) = 5)
      linarith
    · rw [hNcast]; exact hpN
    · rw [hNcast]; exact hpos
    · intro x r hr
      exact (hν_frost x r hr).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · intro θ y r hr
      have hCO_le : 16 * C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) ≤ P_fr := le_max_right _ _
      by_cases hr1 : r ≤ 1
      · obtain ⟨m, hm1, hm2⟩ := fc_exists_dyadic_bracket hr hr1
        have hp4 : p ≤ 4 := by linarith [show ((l : ℝ) + 2) ≤ 4 by exact_mod_cast hN4]
        calc ((τ θ).map (PA (F.mat θ))) (Metric.closedBall y r)
            ≤ ((τ θ).map (PA (F.mat θ))) (Metric.closedBall y ((2 : ℝ)⁻¹ ^ m)) :=
              measure_mono (Metric.closedBall_subset_closedBall hm2)
          _ ≤ ENNReal.ofReal (O m) := (hO_bound m).2 θ y
          _ ≤ ENNReal.ofReal (P_fr * r ^ p) := by
              apply ENNReal.ofReal_le_ofReal
              have hpow : (2 : ℝ) ^ (-(m : ℝ) * p) ≤ 16 * r ^ p := by
                have h1 : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * p) ≤ r ^ p := by
                  rw [Real.rpow_mul (by norm_num), ← fc_inv_two_pow]
                  exact Real.rpow_le_rpow (by positivity) hm1.le hp0
                have h2 : (2 : ℝ) ^ (-(m : ℝ) * p) =
                    (2 : ℝ) ^ p * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * p) := by
                  rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
                have h2p : (2 : ℝ) ^ p ≤ 16 := by
                  calc (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (4 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) hp4
                    _ = 16 := by norm_num
                rw [h2]
                exact mul_le_mul h2p h1 (by positivity) (by norm_num)
              dsimp only [O]
              calc C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * p)
                  ≤ C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) * (16 * r ^ p) :=
                    mul_le_mul_of_nonneg_left hpow (by positivity)
                _ = (16 * C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ))) * r ^ p := by ring
                _ ≤ P_fr * r ^ p := mul_le_mul_of_nonneg_right hCO_le (by positivity)
      · have hr1' : 1 ≤ r := le_of_lt (not_le.mp hr1)
        have hPA_m : Measurable (PA (F.mat θ)) :=
          (fc_continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
        calc ((τ θ).map (PA (F.mat θ))) (Metric.closedBall y r)
            ≤ ((τ θ).map (PA (F.mat θ))) univ := measure_mono (subset_univ _)
          _ = τ θ univ := Measure.map_apply hPA_m MeasurableSet.univ
          _ ≤ ENNReal.ofReal 16 := by simpa using hτ_univ θ
          _ ≤ ENNReal.ofReal (P_fr * r ^ p) := by
              apply ENNReal.ofReal_le_ofReal
              have hrp : 1 ≤ r ^ p := Real.one_le_rpow hr1' hp0
              have h16 : 16 ≤ 16 * C_O * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) := by
                have hCO1 : 1 ≤ C_O := by dsimp only [C_O]; norm_num
                have h2ge1 : 1 ≤ (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) :=
                  Real.one_le_rpow (by norm_num) (by positivity)
                calc (16 : ℝ) ≤ 16 * C_O := by linarith
                  _ ≤ (16 * C_O) * (2 : ℝ) ^ (4 * ϑ * (i : ℝ)) :=
                      le_mul_of_one_le_right (by linarith) h2ge1
              calc (16 : ℝ) ≤ P_fr := h16.trans hCO_le
                _ ≤ P_fr * r ^ p := le_mul_of_one_le_right (by linarith) hrp
  -- Apply pairing_avg + sum bound
  have hsum_all := fc_pairing_sum_bound (i := i) (n' := n') (N := l + 2) hN3 hN4 hd hd5 hp0
    (by rw [hNcast]; exact hpN) (by rw [hNcast]; exact hpos) hϑ hδ0 hδ1 hCS_pos.le hCO_pos.le hn'
  have hcarr := fc_carrier hF hD Θ₀ inter_subset_left τ hτ_eq_neg fun θ hθ ↦ by
    rw [hτ_eq_pos θ hθ]
    exact Measure.le_iff.mpr fun s hs ↦ by
      rw [Measure.map_apply hreg_meas hs, Measure.map_apply hreg_meas hs]
      exact Measure.restrict_apply_le _ _
  have hpair_i := hpair Θ lam F.mat τ ν (F.reg '' K) S O hlam_univ hF.mat_meas hlam_mat
    (hD.compact.image hreg_cont) hν_compl hν_univ
    (fun θ ↦ (hτ_univ θ).trans (by
      rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 from (ENNReal.ofReal_ofNat _).symm]
      exact ENNReal.ofReal_le_ofReal (by norm_num)))
    hcarr hS_bound hO_bound hfrost_all hsum_all.1 i
  have hJ_int : ∫⁻ θ in Θ₀,
      ENNReal.ofReal (J ((2 : ℝ)⁻¹ ^ i) (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ)))) ∂F.dir ≤
      ENNReal.ofReal (C_P * C_sum * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp)) := by
    refine hpair_i.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum_bd : ∑' k : ℕ, (2 : ℝ) ^ ((i + k) * (l + 2)) * √(S (i + k) * O (i + k)) +
        ∑ m ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - m) *
          ((2 : ℝ) ^ (m * (l + 2)) * √(S m * O m)) + (4 : ℝ)⁻¹ ^ i ≤
        C_sum * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by
      simpa only [C_sum, γ, fp, hNcast] using hsum_all.2
    calc C_pair * (∑' k : ℕ, (2 : ℝ) ^ ((i + k) * (l + 2)) * √(S (i + k) * O (i + k)) +
          ∑ m ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - m) *
            ((2 : ℝ) ^ (m * (l + 2)) * √(S m * O m)) + (4 : ℝ)⁻¹ ^ i)
        ≤ C_pair * (C_sum * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp)) :=
          mul_le_mul_of_nonneg_left hsum_bd hC_pair0
      _ ≤ C_P * (C_sum * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = C_P * C_sum * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) := by ring
  -- Define g via ratio_pairing and Markov
  let T : ℝ := C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * ϑ - δ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp)
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  let cscale : ℝ≥0∞ := (ENNReal.ofReal T)⁻¹ * ENNReal.ofReal (C_M * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2)))
  let g : Θ → ℝ≥0∞ := fun θ ↦
    cscale * ENNReal.ofReal (J ((2 : ℝ)⁻¹ ^ i) (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ))))
  refine ⟨g, measurable_const.mul (fc_measurable_J hF.mat_meas (by positivity) ν τ), ?_, ?_⟩
  · -- Pointwise Markov bound on Θ₀
    intro θ hθ
    have : IsFiniteMeasure (F.fib σ θ) :=
      ⟨lt_of_le_of_lt (fib_univ_le hF hD.test.mass_le hD.test.chart hθ.1).1 ENNReal.ofNat_lt_top⟩
    have : IsFiniteMeasure (fib' θ) := inferInstance
    have : IsFiniteMeasure (τ θ) :=
      ⟨lt_of_le_of_lt (hτ_univ θ) ENNReal.ofNat_lt_top⟩
    have hPA_m : Measurable (PA (F.mat θ)) :=
      (fc_continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
    have : IsFiniteMeasure ((τ θ).map (PA (F.mat θ))) :=
      ⟨by rw [Measure.map_apply hPA_m MeasurableSet.univ]; exact measure_lt_top _ _⟩
    let H : Z j (l + 2) → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (ν.real (cube i (cell i x)) / (τ θ).real (cube i (cell i x)) *
        ((τ θ).map (PA (F.mat θ))).real
          (Metric.closedBall (PA (F.mat θ) x) (4 * (2 : ℝ)⁻¹ ^ i)))
    have hH_meas : Measurable H :=
      ENNReal.measurable_ofReal.comp
        (((fc_measurable_cm i ν).div (fc_measurable_cm i (τ θ))).mul
          ((fc_measurable_closedBall_real _ _).comp hPA_m))
    have hBad_sub : Bad θ ⊆ {z | ENNReal.ofReal T ≤ H (F.reg z)} := by
      intro z ⟨hzL, hzfib_pos, hzlt⟩
      simp only [mem_ofPred_eq, H]
      apply ENNReal.ofReal_le_ofReal
      have hpre_cube : F.reg ⁻¹' cube i (cell i (F.reg z)) = cube i (cell i z) := by
        ext w; simp only [mem_preimage, cube, mem_ofPred_eq]; exact hF.reg_cell i w z
      have hcube_sub_L : cube i (cell i z) ⊆ Layer := fun w hw ↦ by
        have hcell : cell i w = cell i z := hw
        have hcm : cm i (avg σ) w = cm i (avg σ) z := by rw [cm, cm, hcell]
        simpa [Layer, hcm] using hzL
      have hν_eq : ν.real (cube i (cell i (F.reg z))) = cm i (avg σ) z := by
        simp only [Measure.real, ν, cm]
        rw [Measure.map_apply hreg_meas (fc_measurableSet_cube i _), hpre_cube,
          Measure.restrict_apply (fc_measurableSet_cube i _),
          Set.inter_eq_left.mpr hcube_sub_L]
      have hτ_eq : (τ θ).real (cube i (cell i (F.reg z))) = cm i (fib' θ) z := by
        simp only [Measure.real, cm]
        rw [hτ_eq_pos θ hθ, Measure.map_apply hreg_meas (fc_measurableSet_cube i _), hpre_cube]
      have hfib_le : cm i (fib' θ) z ≤ cm i (F.fib σ θ) z := by
        simp only [cm, Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)
      have hratio : (32 * (2 : ℝ) ^ (-(n' : ℝ))) / cm i (F.fib σ θ) z ≤
          ν.real (cube i (cell i (F.reg z))) / (τ θ).real (cube i (cell i (F.reg z))) := by
        rw [hν_eq, hτ_eq]
        exact div_le_div₀ ENNReal.toReal_nonneg hzL.1.le hzfib_pos hfib_le
      have hout_le : cm i (out' θ) (F.quo θ z) ≤
          ((τ θ).map (PA (F.mat θ))).real
            (Metric.closedBall (PA (F.mat θ) (F.reg z)) (4 * (2 : ℝ)⁻¹ ^ i)) := by
        have hquo_m : Measurable (F.quo θ) :=
          hF.quo_meas.comp (measurable_const.prodMk measurable_id)
        have : IsFiniteMeasure (out' θ) :=
          ⟨by
            change (fib' θ).map (F.quo θ) univ < ⊤
            rw [Measure.map_apply hquo_m MeasurableSet.univ]; exact measure_lt_top _ _⟩
        simp only [cm, Measure.real]
        rw [hτ_PA θ hθ, hF.PA_mat θ z,
          Measure.map_apply (glue l 2).continuous.measurable Metric.isClosed_closedBall.measurableSet]
        exact ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (fc_glue_cube_subset hl2 i (F.quo θ z)))
      have hprod : (32 * (2 : ℝ) ^ (-(n' : ℝ))) / cm i (F.fib σ θ) z *
            cm i (out' θ) (F.quo θ z) ≤
          ν.real (cube i (cell i (F.reg z))) / (τ θ).real (cube i (cell i (F.reg z))) *
            ((τ θ).map (PA (F.mat θ))).real
              (Metric.closedBall (PA (F.mat θ) (F.reg z)) (4 * (2 : ℝ)⁻¹ ^ i)) :=
        mul_le_mul hratio hout_le ENNReal.toReal_nonneg
          (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      exact le_of_lt (lt_of_lt_of_le hzlt hprod)
    have hs_meas : MeasurableSet {z | ENNReal.ofReal T ≤ H (F.reg z)} :=
      measurableSet_le measurable_const (hH_meas.comp hreg_meas)
    have hmarkov : ENNReal.ofReal T * fib' θ (Bad θ) ≤
        ENNReal.ofReal (C_M * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2))) *
          ENNReal.ofReal (J ((2 : ℝ)⁻¹ ^ i) (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ)))) := by
      have hgE_J : gE ((2 : ℝ)⁻¹ ^ i) (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ))) =
          (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2)) *
            J ((2 : ℝ)⁻¹ ^ i) (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ))) := by
        rw [J, ← mul_assoc, fc_inv_two_pow, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num), hNcast]
        have : -(i : ℝ) * ((l : ℝ) + 2) + -(i : ℝ) * -((l : ℝ) + 2) = 0 := by ring
        rw [this, Real.rpow_zero, one_mul]
      calc ENNReal.ofReal T * fib' θ (Bad θ)
          ≤ ENNReal.ofReal T * fib' θ {z | ENNReal.ofReal T ≤ H (F.reg z)} :=
            mul_le_mul_right (measure_mono hBad_sub) _
        _ = ∫⁻ _ in {z | ENNReal.ofReal T ≤ H (F.reg z)}, ENNReal.ofReal T ∂(fib' θ) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in {z | ENNReal.ofReal T ≤ H (F.reg z)}, H (F.reg z) ∂(fib' θ) :=
            lintegral_mono_ae ((ae_restrict_mem hs_meas).mono fun z hz ↦ hz)
        _ ≤ ∫⁻ z, H (F.reg z) ∂(fib' θ) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ x, H x ∂(τ θ) := by rw [hτ_eq_pos θ hθ, lintegral_map hH_meas hreg_meas]
        _ ≤ ENNReal.ofReal (C_rat * gE ((2 : ℝ)⁻¹ ^ i)
              (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ)))) := hrat (F.mat θ) hθ.2 ν (τ θ) i
        _ ≤ ENNReal.ofReal (C_M * gE ((2 : ℝ)⁻¹ ^ i)
              (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ)))) := by
            apply ENNReal.ofReal_le_ofReal
            have hgE_nn : 0 ≤ gE ((2 : ℝ)⁻¹ ^ i)
                (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ))) :=
              integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hgE_nn
        _ = ENNReal.ofReal (C_M * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2))) *
              ENNReal.ofReal (J ((2 : ℝ)⁻¹ ^ i)
                (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ)))) := by
            rw [hgE_J, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    have hT0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT_pos).ne'
    have hTt : ENNReal.ofReal T ≠ ⊤ := ENNReal.ofReal_ne_top
    calc fib' θ (Bad θ)
        = (ENNReal.ofReal T)⁻¹ * (ENNReal.ofReal T * fib' θ (Bad θ)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hT0 hTt, one_mul]
      _ ≤ g θ := by
          dsimp only [g, cscale]
          rw [mul_assoc]
          exact mul_le_mul_right hmarkov _
  · -- Integrated bound over Θ₀
    have hc_ne_top : cscale ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hT_pos).ne')
        ENNReal.ofReal_ne_top
    have hT0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT_pos).ne'
    have hTt : ENNReal.ofReal T ≠ ⊤ := ENNReal.ofReal_ne_top
    have hprod_eq : (C_M * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2))) *
        (C_P * C_sum * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp)) =
        T * (2 : ℝ) ^ (-(i : ℝ) * δ) := by
      dsimp only [T, C_T]
      rw [show C_M * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2)) *
            (C_P * C_sum * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp)) =
          (C_M * (C_P * C_sum)) * ((2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2)) *
            (2 : ℝ) ^ (2 * ϑ * (i : ℝ))) * (2 : ℝ) ^ (-(n' : ℝ) * fp) by ring]
      rw [show C_M * (C_P * C_sum) * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * ϑ - δ)) *
            (2 : ℝ) ^ (-(n' : ℝ) * fp) * (2 : ℝ) ^ (-(i : ℝ) * δ) =
          (C_M * (C_P * C_sum)) * ((2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * ϑ - δ)) *
            (2 : ℝ) ^ (-(i : ℝ) * δ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) by ring]
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 3; ring
    calc ∫⁻ θ in Θ₀, g θ ∂F.dir
        = cscale * ∫⁻ θ in Θ₀, ENNReal.ofReal
            (J ((2 : ℝ)⁻¹ ^ i) (ν.map (PA (F.mat θ))) ((τ θ).map (PA (F.mat θ)))) ∂F.dir :=
          lintegral_const_mul' cscale _ hc_ne_top
      _ ≤ cscale * ENNReal.ofReal
            (C_P * C_sum * (2 : ℝ) ^ (2 * ϑ * (i : ℝ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp)) :=
          mul_le_mul_right hJ_int _
      _ = (ENNReal.ofReal T)⁻¹ * (ENNReal.ofReal T * ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * δ))) := by
          dsimp only [cscale]
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), hprod_eq,
            ENNReal.ofReal_mul hT_pos.le]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * δ)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hT0 hTt, one_mul]

/-! ### Stage 5: Combine and main theorem -/

/-- Up to a loss `ε > 0` and polynomial exceptions, if `d + a > 2N`:
`D + E ≥ C + (d+a)/2 + f (D-d)` with `f = (d+a-2N)/(2d)` and `N = l + 2`. As `N + f d = (d+a)/2`,
this is `(1-f) D + E ≥ C + N`. -/
theorem first_comparison (hF : IsFib F) (hD : FiveData K σ d b C) (hd : 49 / 10 ≤ d) (hd5 : d ≤ 5)
    {a : ℝ} (ha : F.Low σ a) (hal : a ≤ (l : ℝ) + 2) (hpos : 2 * ((l : ℝ) + 2) < d + a) {ε : ℝ}
    (hε : 0 < ε) :
    PolyExc fun i ↦ F.prob σ fun θ _ z ↦
      cm i (F.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) <
        cm i (avg σ) z ^ (1 - (d + a - 2 * ((l : ℝ) + 2)) / (2 * d)) *
          cm i (F.out σ θ) (F.quo θ z) := by
  obtain ⟨hjl, hj1, hl1⟩ := hF.dims
  have hN3 : (3 : ℝ) ≤ (l : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ l + 2)
  have hN4 : (l : ℝ) + 2 ≤ 4 := by exact_mod_cast (by omega : l + 2 ≤ 4)
  -- Step 0: Constants
  let δ : ℝ := min (min ε (d + a - 2 * ((l : ℝ) + 2))) 1 / 100
  have hδ0 : 0 < δ := by
    dsimp only [δ]
    have h1 : 0 < d + a - 2 * ((l : ℝ) + 2) := by linarith
    positivity
  have hδ_eps : δ ≤ ε / 100 := by
    dsimp only [δ]
    exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_gap : δ ≤ (d + a - 2 * ((l : ℝ) + 2)) / 100 := by
    dsimp only [δ]
    exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hδ1 : δ ≤ 1 / 100 := by
    dsimp only [δ]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let p : ℝ := a - δ
  have hpa : p < a := by dsimp only [p]; linarith
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hpN : p ≤ (l : ℝ) + 2 := by dsimp only [p]; linarith
  have hpos_p : 2 * ((l : ℝ) + 2) < d + p := by dsimp only [p]; linarith
  let f : ℝ := (d + a - 2 * ((l : ℝ) + 2)) / (2 * d)
  let fp : ℝ := (d + p - 2 * ((l : ℝ) + 2)) / (2 * d)
  have hfp_pos : 0 < fp := div_pos (by linarith) (by linarith)
  have hf_sub : f - fp = δ / (2 * d) := by dsimp only [f, fp, p]; ring
  let Θ₀ : Set Θ := F.good ∩ F.mat ⁻¹' box j (l + 2) 4
  have hΘ₀_meas : MeasurableSet Θ₀ :=
    hF.good_meas.inter (hF.mat_meas (fc_measurableSet_box j (l + 2) 4))
  -- Collect Stage 1, 2, 4 bounds
  have hStage1 := fc_ret_poly hF hD ha hpa hδ0
  have hRetSet_meas := hStage1.1
  have hRet_poly := hStage1.2
  have hLight_poly := fc_light_poly hF hD hδ0
  obtain ⟨C_T, hCT_pos, hLayer_bd⟩ := fc_layer_bound hF hD hd hd5 hp0 hpN hpos_p hδ0 hδ0 hδ1
  -- Choose i₀ so that 4 * C_T * 2 ^ (-i * (ε - 4 * δ)) ≤ 1 for all i ≥ i₀
  have hgap : 0 < ε - 4 * δ := by linarith
  have hlt1 : (2 : ℝ) ^ (-(ε - 4 * δ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨i₀, hi₀⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (max (4 * C_T) 1)⁻¹ by positivity) hlt1
  have hscale_le : ∀ i : ℕ, i₀ ≤ i →
      4 * C_T * (2 : ℝ) ^ (-(i : ℝ) * (ε - 4 * δ)) ≤ 1 := fun i hi ↦ by
    have hpow : (2 : ℝ) ^ (-(i : ℝ) * (ε - 4 * δ)) ≤ (max (4 * C_T) 1)⁻¹ := by
      have h1 : (2 : ℝ) ^ (-(i : ℝ) * (ε - 4 * δ)) = ((2 : ℝ) ^ (-(ε - 4 * δ))) ^ i := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [h1]
      exact (pow_le_pow_of_le_one (by positivity) hlt1.le hi).trans hi₀.le
    calc 4 * C_T * (2 : ℝ) ^ (-(i : ℝ) * (ε - 4 * δ))
        ≤ max (4 * C_T) 1 * (2 : ℝ) ^ (-(i : ℝ) * (ε - 4 * δ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max (4 * C_T) 1 * (max (4 * C_T) 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  -- Uniform finite upper bound on F.prob σ for i < i₀
  obtain ⟨c_pt, _, hc_pt8, hprob_pt⟩ := prob_point hF hD.test.chart
  have hprob_univ : ∀ i, F.prob σ (fun θ _ z ↦
      cm i (F.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) <
        cm i (avg σ) z ^ (1 - f) * cm i (F.out σ θ) (F.quo θ z)) ≤ ENNReal.ofReal 512 := fun i ↦ by
    calc F.prob σ _ ≤ F.prob σ (fun _ _ z ↦ z ∈ univ) := prob_mono fun _ _ _ _ ↦ trivial
      _ = c_pt * avg σ univ := hprob_pt univ MeasurableSet.univ
      _ ≤ 8 * ENNReal.ofReal 64 := mul_le_mul' hc_pt8 (fc_avg_univ_le hD.test)
      _ = ENNReal.ofReal 512 := by
          rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 from (ENNReal.ofReal_ofNat _).symm,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  -- PolyExc for the sum over layers
  have hLayers_poly : PolyExc fun i ↦
      ENNReal.ofReal (((Nat.ceil ((5 + δ) * (i : ℝ)) + 7 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
    refine ⟨δ / 2, 6 * ((δ / 2) * Real.log 2)⁻¹ + 8, by linarith, fun i ↦ ?_⟩
    dsimp only
    apply ENNReal.ofReal_le_ofReal
    have hceil : (Nat.ceil ((5 + δ) * (i : ℝ)) : ℝ) < (5 + δ) * (i : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlin : ((Nat.ceil ((5 + δ) * (i : ℝ)) + 7 : ℕ) : ℝ) ≤ 6 * (i : ℝ) + 8 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have hi_bd : (i : ℝ) ≤ ((δ / 2) * Real.log 2)⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (δ / 2)) :=
      fc_le_mul_two_rpow (by linarith) (Nat.cast_nonneg i)
    have h1_bd : (1 : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) * (δ / 2)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hcomb : 6 * (i : ℝ) + 8 ≤
        (6 * ((δ / 2) * Real.log 2)⁻¹ + 8) * (2 : ℝ) ^ ((i : ℝ) * (δ / 2)) := by
      have h6 : 6 * (i : ℝ) ≤ 6 * (((δ / 2) * Real.log 2)⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (δ / 2))) :=
        mul_le_mul_of_nonneg_left hi_bd (by norm_num)
      have h8 : (8 : ℝ) ≤ 8 * (2 : ℝ) ^ ((i : ℝ) * (δ / 2)) := by linarith
      exact (add_le_add h6 h8).trans_eq (by ring)
    calc ((Nat.ceil ((5 + δ) * (i : ℝ)) + 7 : ℕ) : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * δ)
        ≤ (6 * (i : ℝ) + 8) * (2 : ℝ) ^ (-(i : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right hlin (by positivity)
      _ ≤ ((6 * ((δ / 2) * Real.log 2)⁻¹ + 8) * (2 : ℝ) ^ ((i : ℝ) * (δ / 2))) *
            (2 : ℝ) ^ (-(i : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = (6 * ((δ / 2) * Real.log 2)⁻¹ + 8) * (2 : ℝ) ^ (-(i : ℝ) * (δ / 2)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
  have hRet3_poly : PolyExc fun i ↦
      3 * ∫⁻ θ, F.out σ θ {y | ∀ m : ℕ, δ * (i : ℝ) ≤ (m : ℝ) →
        cm m (F.out σ θ) y ≤ (2 : ℝ) ^ (-(m : ℝ) * p)}ᶜ ∂F.dir := by
    rcases hRet_poly with ⟨κ, C₁, hκ, hbd⟩
    refine ⟨κ, 3 * max C₁ 0, hκ, fun i ↦ ?_⟩
    dsimp only
    calc 3 * _ ≤ 3 * ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(i : ℝ) * κ)) :=
            mul_le_mul_right (hbd i) 3
      _ ≤ 3 * ENNReal.ofReal (max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ)) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) 3
      _ = ENNReal.ofReal (3 * max C₁ 0 * (2 : ℝ) ^ (-(i : ℝ) * κ)) := by
            rw [mul_assoc (3 : ℝ), ENNReal.ofReal_mul (p := (3 : ℝ)) (by norm_num),
              ENNReal.ofReal_ofNat]
  have hTotal_poly := fc_polyExc_add (fc_polyExc_add hRet3_poly hLight_poly) hLayers_poly
  rcases hTotal_poly with ⟨κ_tot, C_tot, hκ_tot, hTot_bd⟩
  refine fc_polyExc_of_eventually (i₀ := i₀) (C₁ := C_tot) hprob_univ hκ_tot fun i hi ↦ ?_
  refine (le_trans ?_ (hTot_bd i))
  -- Now bound F.prob σ (Target i) for a fixed i ≥ i₀
  let Ret : Θ → Set (Z l 2) := fun θ ↦
    {y | ∀ m : ℕ, δ * (i : ℝ) ≤ (m : ℝ) → cm m (F.out σ θ) y ≤ (2 : ℝ) ^ (-(m : ℝ) * p)}
  let fib' : Θ → Measure (Z 3 2) := fun θ ↦ (F.fib σ θ).restrict (F.quo θ ⁻¹' Ret θ)
  let out' : Θ → Measure (Z l 2) := fun θ ↦ (fib' θ).map (F.quo θ)
  let E2 : Set (Z 3 2) := {z | cm i (avg σ) z ≤ (2 : ℝ) ^ (-(i : ℝ) * (5 + δ))}
  let M_i : ℕ := Nat.ceil ((5 + δ) * (i : ℝ)) + 6
  let Target : Θ → Z 3 2 → Prop := fun θ z ↦
    cm i (F.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) <
      cm i (avg σ) z ^ (1 - f) * cm i (F.out σ θ) (F.quo θ z)
  have hTarget_meas : MeasurableSet {q : Θ × Z 3 2 | Target q.1 q.2} := by
    have h1 : Measurable fun q : Θ × Z 3 2 ↦
        cm i (F.fib σ q.1) q.2 * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) :=
      (measurable_cm_fib hF hD.test.mass_le hD.test.chart i).mul measurable_const
    have h2 : Measurable fun q : Θ × Z 3 2 ↦
        cm i (avg σ) q.2 ^ (1 - f) * cm i (F.out σ q.1) (F.quo q.1 q.2) :=
      (((fc_measurable_cm i (avg σ)).comp measurable_snd).pow_const (1 - f)).mul
        ((measurable_cm_out hF hD.test.mass_le hD.test.chart i).comp
          (measurable_fst.prodMk hF.quo_meas))
    exact measurableSet_lt h1 h2
  change F.prob σ (fun θ _ z ↦ Target θ z) ≤ _
  rw [prob_eq_fib hF hD.test.mass_le hTarget_meas]
  have hdir_restrict : ∫⁻ θ, F.fib σ θ {z | Target θ z} ∂F.dir =
      ∫⁻ θ in Θ₀, F.fib σ θ {z | Target θ z} ∂F.dir := by
    rw [← lintegral_indicator hΘ₀_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr hF.dir_good] with θ hθ
    by_cases hmat : F.mat θ ∈ box j (l + 2) 4
    · have hmem : θ ∈ Θ₀ := ⟨hθ, hmat⟩
      simp [hmem]
    · have hnot : θ ∉ Θ₀ := fun h ↦ hmat h.2
      have h0 := (fib_univ_le hF hD.test.mass_le hD.test.chart hθ).2 hmat
      simp [hnot, h0]
  rw [hdir_restrict]
  -- Extract g_n' for each n' ∈ Finset.range (M_i + 1)
  have hn'_le : ∀ n' ∈ Finset.range (M_i + 1), (n' : ℝ) ≤ (5 + δ) * (i : ℝ) + 7 := fun n' hn' ↦ by
    have h1 : n' ≤ M_i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')
    have h2 : (n' : ℝ) ≤ (M_i : ℝ) := by exact_mod_cast h1
    have h3 : (Nat.ceil ((5 + δ) * (i : ℝ)) : ℝ) < (5 + δ) * (i : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp only [M_i] at h2
    push_cast at h2
    linarith
  have hG_exists : ∀ n' : ℕ, ∃ g : Θ → ℝ≥0∞, Measurable g ∧
      (n' ∈ Finset.range (M_i + 1) →
        (∀ θ ∈ Θ₀, fib' θ {z | (32 * (2 : ℝ) ^ (-(n' : ℝ)) < cm i (avg σ) z ∧
            cm i (avg σ) z ≤ 64 * (2 : ℝ) ^ (-(n' : ℝ))) ∧ 0 < cm i (fib' θ) z ∧
            C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * δ - δ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) <
              (32 * (2 : ℝ) ^ (-(n' : ℝ))) / cm i (F.fib σ θ) z *
                cm i (out' θ) (F.quo θ z)} ≤ g θ) ∧
        ∫⁻ θ in Θ₀, g θ ∂F.dir ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * δ))) := fun n' ↦ by
    by_cases hn' : n' ∈ Finset.range (M_i + 1)
    · obtain ⟨g, hg_m, hg_pt, hg_int⟩ := hLayer_bd i n' (hn'_le n' hn')
      exact ⟨g, hg_m, fun _ ↦ ⟨hg_pt, hg_int⟩⟩
    · exact ⟨fun _ ↦ 0, measurable_const, fun h ↦ absurd h hn'⟩
  choose g hg_meas hg_spec using hG_exists
  -- Build measurable dominating functions on Θ₀
  classical
  obtain ⟨κ₀, hκ_fin, hκ_pos, hκ_neg⟩ : ∃ κ₀ : ProbabilityTheory.Kernel Θ (Z 3 2),
      ProbabilityTheory.IsFiniteKernel κ₀ ∧ (∀ θ ∈ Θ₀, κ₀ θ = F.fib σ θ) ∧
        ∀ θ, θ ∉ Θ₀ → κ₀ θ = 0 :=
    ⟨fc_cut hF hD.test.mass_le hΘ₀_meas, fc_cut_finite hF hD hΘ₀_meas inter_subset_left,
      fun _ h ↦ fc_cut_pos hF hD.test.mass_le hΘ₀_meas h,
      fun _ h ↦ fc_cut_neg hF hD.test.mass_le hΘ₀_meas h⟩
  have hSret_compl : MeasurableSet {q : Θ × Z 3 2 | F.quo q.1 q.2 ∉ Ret q.1} :=
    ((hRetSet_meas i).preimage (measurable_fst.prodMk hF.quo_meas)).compl
  have hE2_meas : MeasurableSet E2 :=
    measurableSet_le (fc_measurable_cm i (avg σ)) measurable_const
  have : IsFiniteMeasure (avg σ) :=
    ⟨lt_of_le_of_lt (fc_avg_univ_le hD.test) ENNReal.ofReal_lt_top⟩
  -- Pointwise domination on Θ₀
  have hdom : ∀ θ ∈ Θ₀, F.fib σ θ {z | Target θ z} ≤
      3 * κ₀ θ {z | F.quo θ z ∉ Ret θ} + κ₀ θ E2 +
        ∑ n' ∈ Finset.range (M_i + 1), g n' θ := by
    intro θ hθ
    have hfib16 : F.fib σ θ univ ≤ 16 := (fib_univ_le hF hD.test.mass_le hD.test.chart hθ.1).1
    have : IsFiniteMeasure (F.fib σ θ) := ⟨lt_of_le_of_lt hfib16 ENNReal.ofNat_lt_top⟩
    have : IsFiniteMeasure (fib' θ) := inferInstance
    have hquo_m : Measurable (F.quo θ) :=
      hF.quo_meas.comp (measurable_const.prodMk measurable_id)
    have hRet_m : MeasurableSet (Ret θ) :=
      (hRetSet_meas i).preimage (measurable_const.prodMk measurable_id)
    have : IsFiniteMeasure (F.out σ θ) :=
      ⟨by rw [Fib.out, Measure.map_apply hquo_m MeasurableSet.univ]; exact measure_lt_top _ _⟩
    have hout'_eq : out' θ = (F.out σ θ).restrict (Ret θ) :=
      fc_map_restrict_preimage (F.fib σ θ) hquo_m hRet_m
    let E1 : Set (Z 3 2) := (F.quo θ ⁻¹' Ret θ)ᶜ
    let E3 : Set (Z 3 2) := {z | cm i (out' θ) (F.quo θ z) < (1 / 2) * cm i (F.out σ θ) (F.quo θ z)}
    let E4 : Set (Z 3 2) := {z | z ∈ F.quo θ ⁻¹' Ret θ ∧ cm i (fib' θ) z = 0}
    let BadSet : ℕ → Set (Z 3 2) := fun n' ↦
      {z | z ∈ F.quo θ ⁻¹' Ret θ ∧
        (32 * (2 : ℝ) ^ (-(n' : ℝ)) < cm i (avg σ) z ∧
          cm i (avg σ) z ≤ 64 * (2 : ℝ) ^ (-(n' : ℝ))) ∧
        0 < cm i (fib' θ) z ∧
        C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * δ - δ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) <
          (32 * (2 : ℝ) ^ (-(n' : ℝ))) / cm i (F.fib σ θ) z * cm i (out' θ) (F.quo θ z)}
    -- Step 5: Combine — prove Target θ z implies membership in E1 ∪ E2 ∪ E3 ∪ E4 ∪ ⋃ n', BadSet n'
    have hcover : {z | Target θ z} ⊆
        E1 ∪ E2 ∪ E3 ∪ E4 ∪ ⋃ n' ∈ Finset.range (M_i + 1), BadSet n' := by
      intro z hzT
      by_cases h1 : z ∈ E1
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      by_cases h2 : z ∈ E2
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      by_cases h3 : z ∈ E3
      · exact Or.inl (Or.inl (Or.inr h3))
      have hzRet : z ∈ F.quo θ ⁻¹' Ret θ := by simpa [E1] using h1
      by_cases h4 : cm i (fib' θ) z = 0
      · exact Or.inl (Or.inr ⟨hzRet, h4⟩)
      -- Now z is retained, not light, out' ≥ ½ out, fib' > 0: find its layer n'
      right
      have hμ_gt : (2 : ℝ) ^ (-(i : ℝ) * (5 + δ)) < cm i (avg σ) z := not_le.mp h2
      have hμ_pos : 0 < cm i (avg σ) z := lt_trans (by positivity) hμ_gt
      have hμ_le64 : cm i (avg σ) z ≤ 64 := by
        simp only [cm, Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
          ((measure_mono (subset_univ _)).trans (fc_avg_univ_le hD.test))
      have hfib'_pos : 0 < cm i (fib' θ) z :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h4)
      have hfib_pos : 0 < cm i (F.fib σ θ) z := by
        have hle : cm i (fib' θ) z ≤ cm i (F.fib σ θ) z := by
          simp only [cm, Measure.real]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)
        linarith
      have hout_half : (1 / 2) * cm i (F.out σ θ) (F.quo θ z) ≤ cm i (out' θ) (F.quo θ z) :=
        not_lt.mp h3
      -- Find minimal n' with 32 * 2 ^ (-n') < cm i (avg σ) z
      have hMi_lt : 32 * (2 : ℝ) ^ (-(M_i : ℝ)) < cm i (avg σ) z := by
        have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
        have hceil : (5 + δ) * (i : ℝ) ≤ (Nat.ceil ((5 + δ) * (i : ℝ)) : ℝ) := Nat.le_ceil _
        have hle : 32 * (2 : ℝ) ^ (-(M_i : ℝ)) ≤ (2 : ℝ) ^ (-(i : ℝ) * (5 + δ)) := by
          rw [h32, ← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          dsimp only [M_i]; push_cast; linarith
        linarith
      classical
      have hex : ∃ n' : ℕ, 32 * (2 : ℝ) ^ (-(n' : ℝ)) < cm i (avg σ) z := ⟨M_i, hMi_lt⟩
      let n' := Nat.find hex
      have hn'_le_Mi : n' ≤ M_i := Nat.find_min' hex hMi_lt
      have hn'_mem : n' ∈ Finset.range (M_i + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hn'_le_Mi)
      have hn'_gt : 32 * (2 : ℝ) ^ (-(n' : ℝ)) < cm i (avg σ) z := Nat.find_spec hex
      have hn'_le64 : cm i (avg σ) z ≤ 64 * (2 : ℝ) ^ (-(n' : ℝ)) := by
        by_cases h0 : n' = 0
        · rw [h0]; simpa using hμ_le64
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hmin : ¬ 32 * (2 : ℝ) ^ (-(k : ℝ)) < cm i (avg σ) z :=
            Nat.find_min hex (by omega)
          have hle := not_lt.mp hmin
          have heq : 32 * (2 : ℝ) ^ (-(k : ℝ)) = 64 * (2 : ℝ) ^ (-(n' : ℝ)) := by
            rw [hk]
            have h64 : (64 : ℝ) = 32 * (2 : ℝ) ^ (1 : ℝ) := by norm_num
            rw [h64, mul_assoc, ← Real.rpow_add (by norm_num)]
            congr 2; push_cast; ring
          exact hle.trans_eq heq
      refine mem_iUnion₂.mpr ⟨n', hn'_mem, hzRet, ⟨hn'_gt, hn'_le64⟩, hfib'_pos, ?_⟩
      -- By contradiction: if ¬ BadSet n', then ¬ Target θ z
      by_contra hnotBad
      have hbad_le : (32 * (2 : ℝ) ^ (-(n' : ℝ))) / cm i (F.fib σ θ) z *
            cm i (out' θ) (F.quo θ z) ≤
          C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * δ - δ)) * (2 : ℝ) ^ (-(n' : ℝ) * fp) :=
        not_lt.mp hnotBad
      have hmul_fib : 32 * (2 : ℝ) ^ (-(n' : ℝ)) * cm i (out' θ) (F.quo θ z) ≤
          cm i (F.fib σ θ) z *
            (C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * δ - δ)) *
              (2 : ℝ) ^ (-(n' : ℝ) * fp)) := by
        have h1 := mul_le_mul_of_nonneg_left hbad_le hfib_pos.le
        have hEq : cm i (F.fib σ θ) z *
            (32 * (2 : ℝ) ^ (-(n' : ℝ)) / cm i (F.fib σ θ) z * cm i (out' θ) (F.quo θ z)) =
            32 * (2 : ℝ) ^ (-(n' : ℝ)) * cm i (out' θ) (F.quo θ z) := by
          rw [← mul_assoc, mul_div_cancel₀ _ hfib_pos.ne']
        rwa [hEq] at h1
      have hstep1 : cm i (avg σ) z * cm i (F.out σ θ) (F.quo θ z) ≤
          4 * (32 * (2 : ℝ) ^ (-(n' : ℝ)) * cm i (out' θ) (F.quo θ z)) := by
        have h1 : cm i (F.out σ θ) (F.quo θ z) ≤ 2 * cm i (out' θ) (F.quo θ z) := by linarith
        have h2 : cm i (avg σ) z ≤ 2 * (32 * (2 : ℝ) ^ (-(n' : ℝ))) := by linarith
        have h3 := mul_le_mul h2 h1 ENNReal.toReal_nonneg (by positivity)
        exact h3.trans_eq (by ring)
      -- Bound 2 ^ (-n' * fp) ≤ cm i (avg σ) z ^ f * 2 ^ (i * δ)
      have hpow_fp : (2 : ℝ) ^ (-(n' : ℝ) * fp) ≤
          cm i (avg σ) z ^ f * (2 : ℝ) ^ ((i : ℝ) * δ) := by
        have h2n : (2 : ℝ) ^ (-(n' : ℝ)) ≤ cm i (avg σ) z := by
          have : 0 < (2 : ℝ) ^ (-(n' : ℝ)) := by positivity
          linarith
        have h1 : (2 : ℝ) ^ (-(n' : ℝ) * fp) ≤ cm i (avg σ) z ^ fp := by
          rw [Real.rpow_mul (by norm_num)]
          exact Real.rpow_le_rpow (by positivity) h2n hfp_pos.le
        have h2 : cm i (avg σ) z ^ fp = cm i (avg σ) z ^ f * cm i (avg σ) z ^ (-(δ / (2 * d))) := by
          rw [← Real.rpow_add hμ_pos]; congr 1; linarith
        have h3 : cm i (avg σ) z ^ (-(δ / (2 * d))) ≤ (2 : ℝ) ^ ((i : ℝ) * δ) := by
          have hneg : -(δ / (2 * d)) ≤ 0 := neg_nonpos.mpr (div_nonneg hδ0.le (by linarith))
          calc cm i (avg σ) z ^ (-(δ / (2 * d)))
              ≤ ((2 : ℝ) ^ (-(i : ℝ) * (5 + δ))) ^ (-(δ / (2 * d))) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hμ_gt.le hneg
            _ = (2 : ℝ) ^ (-(i : ℝ) * (5 + δ) * -(δ / (2 * d))) := by
                rw [← Real.rpow_mul (by norm_num)]
            _ ≤ (2 : ℝ) ^ ((i : ℝ) * δ) := by
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                have hfrac : (5 + δ) * δ / (2 * d) ≤ δ := by
                  rw [div_le_iff₀ (by linarith)]; nlinarith
                have heq : -(i : ℝ) * (5 + δ) * -(δ / (2 * d)) =
                    (i : ℝ) * ((5 + δ) * δ / (2 * d)) := by ring
                rw [heq]
                exact mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg i)
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hμ_pos.le f))
      -- Combine everything and cancel cm i (avg σ) z ^ f > 0
      have hcomb_all : cm i (avg σ) z * cm i (F.out σ θ) (F.quo θ z) ≤
          (cm i (F.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε))) *
            cm i (avg σ) z ^ f := by
        have h4CT : 4 * C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * δ - δ)) *
            (2 : ℝ) ^ ((i : ℝ) * δ) ≤ (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) := by
          have hre : 4 * C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * δ - δ)) *
                (2 : ℝ) ^ ((i : ℝ) * δ) =
              (4 * C_T * (2 : ℝ) ^ (-(i : ℝ) * (ε - 4 * δ))) *
                (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) := by
            rw [mul_assoc (4 * C_T), mul_assoc (4 * C_T),
              ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 2; ring
          rw [hre]
          calc (4 * C_T * (2 : ℝ) ^ (-(i : ℝ) * (ε - 4 * δ))) *
                (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε))
              ≤ 1 * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) :=
                mul_le_mul_of_nonneg_right (hscale_le i hi) (by positivity)
            _ = (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) := one_mul _
        calc cm i (avg σ) z * cm i (F.out σ θ) (F.quo θ z)
            ≤ 4 * (cm i (F.fib σ θ) z *
                (C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * δ - δ)) *
                  (2 : ℝ) ^ (-(n' : ℝ) * fp))) :=
              hstep1.trans (mul_le_mul_of_nonneg_left hmul_fib (by norm_num))
          _ ≤ 4 * (cm i (F.fib σ θ) z *
                (C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * δ - δ)) *
                  (cm i (avg σ) z ^ f * (2 : ℝ) ^ ((i : ℝ) * δ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow_fp (by positivity)) hfib_pos.le)
                (by norm_num)
          _ = cm i (F.fib σ θ) z *
                (4 * C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * δ - δ)) *
                  (2 : ℝ) ^ ((i : ℝ) * δ)) * cm i (avg σ) z ^ f := by ring
          _ ≤ cm i (F.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) *
                cm i (avg σ) z ^ f :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h4CT hfib_pos.le)
                (Real.rpow_nonneg hμ_pos.le f)
      have hlhs : (cm i (avg σ) z ^ (1 - f) * cm i (F.out σ θ) (F.quo θ z)) *
          cm i (avg σ) z ^ f = cm i (avg σ) z * cm i (F.out σ θ) (F.quo θ z) := by
        rw [show (cm i (avg σ) z ^ (1 - f) * cm i (F.out σ θ) (F.quo θ z)) * cm i (avg σ) z ^ f =
          (cm i (avg σ) z ^ (1 - f) * cm i (avg σ) z ^ f) * cm i (F.out σ θ) (F.quo θ z) by ring]
        rw [← Real.rpow_add hμ_pos, sub_add_cancel, Real.rpow_one]
      have hfinal : cm i (avg σ) z ^ (1 - f) * cm i (F.out σ θ) (F.quo θ z) ≤
          cm i (F.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) :=
        le_of_mul_le_mul_right (hlhs.symm ▸ hcomb_all) (Real.rpow_pos_of_pos hμ_pos f)
      exact not_lt.mpr hfinal hzT
    -- Bound each of the 5 pieces under F.fib σ θ
    have hE1 : F.fib σ θ E1 = κ₀ θ {z | F.quo θ z ∉ Ret θ} := by
      rw [hκ_pos θ hθ]; rfl
    have hE2 : F.fib σ θ E2 = κ₀ θ E2 := by rw [hκ_pos θ hθ]
    have hE3 : F.fib σ θ E3 ≤ 2 * κ₀ θ {z | F.quo θ z ∉ Ret θ} := by
      have hE3_meas : MeasurableSet {y | cm i (out' θ) y < (1 / 2) * cm i (F.out σ θ) y} :=
        measurableSet_lt (fc_measurable_cm i (out' θ))
          (measurable_const.mul (fc_measurable_cm i (F.out σ θ)))
      have h1 : F.fib σ θ E3 = F.out σ θ {y | cm i (out' θ) y < (1 / 2) * cm i (F.out σ θ) y} :=
        (Measure.map_apply hquo_m hE3_meas).symm
      have h2 : F.out σ θ (Ret θ)ᶜ = κ₀ θ {z | F.quo θ z ∉ Ret θ} := by
        rw [Fib.out, Measure.map_apply hquo_m hRet_m.compl]
        rw [hκ_pos θ hθ]; rfl
      rw [h1, ← h2, hout'_eq]
      exact fc_half_out_le i (F.out σ θ) hRet_m
    have hE4 : F.fib σ θ E4 = 0 := by
      have hsub : E4 ⊆ {z | cm i (fib' θ) z = 0} ∩ (F.quo θ ⁻¹' Ret θ) := fun z ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
      have hmeas0 : MeasurableSet {z | cm i (fib' θ) z = 0} :=
        measurableSet_eq_fun (fc_measurable_cm i (fib' θ)) measurable_const
      refine le_antisymm ?_ zero_le
      calc F.fib σ θ E4
          ≤ F.fib σ θ ({z | cm i (fib' θ) z = 0} ∩ (F.quo θ ⁻¹' Ret θ)) := measure_mono hsub
        _ = fib' θ {z | cm i (fib' θ) z = 0} := (Measure.restrict_apply hmeas0).symm
        _ = 0 := fc_measure_cm_zero i (fib' θ)
    have hE5 : F.fib σ θ (⋃ n' ∈ Finset.range (M_i + 1), BadSet n') ≤
        ∑ n' ∈ Finset.range (M_i + 1), g n' θ := by
      calc F.fib σ θ (⋃ n' ∈ Finset.range (M_i + 1), BadSet n')
          ≤ ∑ n' ∈ Finset.range (M_i + 1), F.fib σ θ (BadSet n') :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ n' ∈ Finset.range (M_i + 1), g n' θ := by
            refine Finset.sum_le_sum fun n' hn' ↦ ?_
            have hle_fib' : F.fib σ θ (BadSet n') ≤
                fib' θ {z | (32 * (2 : ℝ) ^ (-(n' : ℝ)) < cm i (avg σ) z ∧
                  cm i (avg σ) z ≤ 64 * (2 : ℝ) ^ (-(n' : ℝ))) ∧ 0 < cm i (fib' θ) z ∧
                  C_T * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - 2 * δ - δ)) *
                    (2 : ℝ) ^ (-(n' : ℝ) * fp) <
                    (32 * (2 : ℝ) ^ (-(n' : ℝ))) / cm i (F.fib σ θ) z *
                      cm i (out' θ) (F.quo θ z)} := by
              rw [Measure.restrict_apply' (hquo_m hRet_m)]
              refine measure_mono fun z hz ↦ ?_
              exact ⟨hz.2, hz.1⟩
            exact hle_fib'.trans ((hg_spec n' hn').1 θ hθ)
    calc F.fib σ θ {z | Target θ z}
        ≤ F.fib σ θ (E1 ∪ E2 ∪ E3 ∪ E4 ∪ ⋃ n' ∈ Finset.range (M_i + 1), BadSet n') :=
          measure_mono hcover
      _ ≤ F.fib σ θ E1 + F.fib σ θ E2 + F.fib σ θ E3 + F.fib σ θ E4 +
            F.fib σ θ (⋃ n' ∈ Finset.range (M_i + 1), BadSet n') := by
          calc F.fib σ θ (E1 ∪ E2 ∪ E3 ∪ E4 ∪ _)
              ≤ F.fib σ θ (E1 ∪ E2 ∪ E3 ∪ E4) + F.fib σ θ _ := measure_union_le _ _
            _ ≤ F.fib σ θ (E1 ∪ E2 ∪ E3) + F.fib σ θ E4 + F.fib σ θ _ := by
                gcongr; exact measure_union_le _ _
            _ ≤ F.fib σ θ (E1 ∪ E2) + F.fib σ θ E3 + F.fib σ θ E4 + F.fib σ θ _ := by
                gcongr; exact measure_union_le _ _
            _ ≤ F.fib σ θ E1 + F.fib σ θ E2 + F.fib σ θ E3 + F.fib σ θ E4 + F.fib σ θ _ := by
                gcongr; exact measure_union_le _ _
      _ ≤ κ₀ θ {z | F.quo θ z ∉ Ret θ} + κ₀ θ E2 + 2 * κ₀ θ {z | F.quo θ z ∉ Ret θ} + 0 +
            ∑ n' ∈ Finset.range (M_i + 1), g n' θ := by
          rw [hE1, hE2, hE4]
          gcongr
      _ = 3 * κ₀ θ {z | F.quo θ z ∉ Ret θ} + κ₀ θ E2 +
            ∑ n' ∈ Finset.range (M_i + 1), g n' θ := by
          rw [add_zero]
          have h12 : (3 : ℝ≥0∞) * κ₀ θ {z | F.quo θ z ∉ Ret θ} =
              κ₀ θ {z | F.quo θ z ∉ Ret θ} + 2 * κ₀ θ {z | F.quo θ z ∉ Ret θ} := by
            rw [show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul]
          rw [h12]; ac_rfl
  -- Integrate the domination bound over Θ₀
  have hm0 : Measurable fun θ ↦ κ₀ θ {z | F.quo θ z ∉ Ret θ} :=
    fc_measurable_kernel_section κ₀ hSret_compl
  have hm1 : Measurable fun θ ↦ 3 * κ₀ θ {z | F.quo θ z ∉ Ret θ} := measurable_const.mul hm0
  have hm2 : Measurable fun θ ↦ κ₀ θ E2 := κ₀.measurable_coe hE2_meas
  have hm12 : Measurable fun θ ↦ 3 * κ₀ θ {z | F.quo θ z ∉ Ret θ} + κ₀ θ E2 := hm1.add hm2
  have hint_ret : ∫⁻ θ in Θ₀, κ₀ θ {z | F.quo θ z ∉ Ret θ} ∂F.dir ≤
      ∫⁻ θ, F.out σ θ (Ret θ)ᶜ ∂F.dir := by
    calc ∫⁻ θ in Θ₀, κ₀ θ {z | F.quo θ z ∉ Ret θ} ∂F.dir
        = ∫⁻ θ in Θ₀, F.out σ θ (Ret θ)ᶜ ∂F.dir := by
          refine setLIntegral_congr_fun hΘ₀_meas fun θ hθ ↦ ?_
          have hquo_m : Measurable (F.quo θ) :=
            hF.quo_meas.comp (measurable_const.prodMk measurable_id)
          have hRet_m : MeasurableSet (Ret θ) :=
            (hRetSet_meas i).preimage (measurable_const.prodMk measurable_id)
          rw [Fib.out, Measure.map_apply hquo_m hRet_m.compl]
          rw [hκ_pos θ hθ]; rfl
      _ ≤ ∫⁻ θ, F.out σ θ (Ret θ)ᶜ ∂F.dir := setLIntegral_le_lintegral _ _
  have hint_E2 : ∫⁻ θ in Θ₀, κ₀ θ E2 ∂F.dir ≤ ∫⁻ θ, F.fib σ θ E2 ∂F.dir := by
    calc ∫⁻ θ in Θ₀, κ₀ θ E2 ∂F.dir
        = ∫⁻ θ in Θ₀, F.fib σ θ E2 ∂F.dir :=
          setLIntegral_congr_fun hΘ₀_meas fun θ hθ ↦ by rw [hκ_pos θ hθ]
      _ ≤ ∫⁻ θ, F.fib σ θ E2 ∂F.dir := setLIntegral_le_lintegral _ _
  have hint_layers : ∑ n' ∈ Finset.range (M_i + 1), ∫⁻ θ in Θ₀, g n' θ ∂F.dir ≤
      ENNReal.ofReal (((Nat.ceil ((5 + δ) * (i : ℝ)) + 7 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
    calc ∑ n' ∈ Finset.range (M_i + 1), ∫⁻ θ in Θ₀, g n' θ ∂F.dir
        ≤ ∑ _n' ∈ Finset.range (M_i + 1), ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * δ)) :=
          Finset.sum_le_sum fun n' hn' ↦ (hg_spec n' hn').2
      _ = ENNReal.ofReal (((Nat.ceil ((5 + δ) * (i : ℝ)) + 7 : ℕ) : ℝ) *
            (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
          have hcard : M_i + 1 = Nat.ceil ((5 + δ) * (i : ℝ)) + 7 := rfl
          rw [Finset.sum_const, Finset.card_range, hcard, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc ∫⁻ θ in Θ₀, F.fib σ θ {z | Target θ z} ∂F.dir
      ≤ ∫⁻ θ in Θ₀, (3 * κ₀ θ {z | F.quo θ z ∉ Ret θ} + κ₀ θ E2 +
          ∑ n' ∈ Finset.range (M_i + 1), g n' θ) ∂F.dir :=
        lintegral_mono_ae ((ae_restrict_mem hΘ₀_meas).mono hdom)
    _ = 3 * ∫⁻ θ in Θ₀, κ₀ θ {z | F.quo θ z ∉ Ret θ} ∂F.dir +
          ∫⁻ θ in Θ₀, κ₀ θ E2 ∂F.dir +
          ∑ n' ∈ Finset.range (M_i + 1), ∫⁻ θ in Θ₀, g n' θ ∂F.dir := by
        rw [lintegral_add_left hm12, lintegral_add_left hm1,
          lintegral_const_mul 3 hm0,
          fc_lintegral_finset_sum _ fun n' _ ↦ hg_meas n']
    _ ≤ 3 * ∫⁻ θ, F.out σ θ (Ret θ)ᶜ ∂F.dir + ∫⁻ θ, F.fib σ θ E2 ∂F.dir +
          ENNReal.ofReal (((Nat.ceil ((5 + δ) * (i : ℝ)) + 7 : ℕ) : ℝ) *
            (2 : ℝ) ^ (-(i : ℝ) * δ)) := by
        gcongr

end KPlane
