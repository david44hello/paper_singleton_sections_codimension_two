-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.CorrLower
public import KPlaneVisibility.Choose

/-!
# The lower end of the range when `k > 2m`

The pairing decays without any further gain. This includes `m = 1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

private lemma continuous_PA (A : Mat k m) : Continuous (PA A) :=
  continuous_snd.sub
    ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin A)).comp continuous_fst)

private lemma measurable_PA (A : Mat k m) : Measurable (PA A) :=
  (continuous_PA A).measurable

private lemma isFiniteMeasure_map_PA (A : Mat k m) (τ : Measure (Z k m)) [IsFiniteMeasure τ] :
    IsFiniteMeasure (τ.map (PA A)) := by
  constructor
  rw [Measure.map_apply (measurable_PA A) MeasurableSet.univ, preimage_univ]
  exact measure_lt_top τ univ

private lemma map_restrict_le_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (σ : Measure α) (S : Set α) {f : α → β} (hf : Measurable f) :
    (σ.restrict S).map f ≤ σ.map f :=
  Measure.le_iff.mpr fun t ht ↦ by
    rw [Measure.map_apply hf ht, Measure.map_apply hf ht]
    exact Measure.restrict_apply_le S (f ⁻¹' t)

private lemma gE_le_sq (t : ℝ) (ν : Measure (E m)) [IsFiniteMeasure ν] :
    gE t ν ν ≤ ν.real univ ^ 2 := by
  have hinner : ∀ x : E m,
      ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν ≤ ν.real univ := fun x ↦ by
    calc ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν
        ≤ ∫ _y, (1 : ℝ) ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all ν fun y ↦ Real.exp_nonneg _)
            (integrable_const (1 : ℝ)) (ae_of_all ν fun y ↦ ?_)
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      _ = ν.real univ := by simp [integral_const, Measure.real]
  calc gE t ν ν
      = ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν ∂ν := rfl
    _ ≤ ∫ _x, ν.real univ ∂ν := by
        refine integral_mono_of_nonneg
          (ae_of_all ν fun x ↦ integral_nonneg fun y ↦ Real.exp_nonneg _)
          (integrable_const (ν.real univ))
          (ae_of_all ν hinner)
    _ = ν.real univ ^ 2 := by simp [integral_const, Measure.real, sq]

private lemma inv_two_pow_eq_rpow (i : ℕ) : (2 : ℝ)⁻¹ ^ i = (2 : ℝ) ^ (-(i : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

private lemma inv_two_pow_rpow (i : ℕ) (x : ℝ) :
    ((2 : ℝ)⁻¹ ^ i) ^ x = (2 : ℝ) ^ (-(i : ℝ) * x) := by
  rw [inv_two_pow_eq_rpow, ← Real.rpow_mul (by norm_num)]

private lemma dist_eval_E_le {n : ℕ} (i : Fin n) (x y : E n) :
    dist (x i) (y i) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq]
  have heq : ‖x i - y i‖ = ‖(x - y) i‖ := by simp [Real.norm_eq_abs]
  rw [heq, ← Real.sqrt_sq (norm_nonneg ((x - y) i))]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun a _ ↦ sq_nonneg ‖(x - y) a‖) (Finset.mem_univ i))

private lemma continuous_eval_E {n : ℕ} (i : Fin n) : Continuous (fun x : E n ↦ x i) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hy ↦ lt_of_le_of_lt (dist_eval_E_le i _ _) hy⟩

private lemma continuous_coord_fst (i : Fin k) : Continuous (fun z : Z k m ↦ z.1 i) :=
  (continuous_eval_E i).comp continuous_fst

private lemma continuous_coord_snd (i : Fin m) : Continuous (fun z : Z k m ↦ z.2 i) :=
  (continuous_eval_E i).comp continuous_snd

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  intro S _
  have hS : Int.floor ⁻¹' S = ⋃ n ∈ S, Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_Ico, ← Int.floor_eq_iff, exists_prop]
    exact ⟨fun hx ↦ ⟨⌊x⌋, hx, rfl⟩, fun ⟨n, hn, hEq⟩ ↦ hEq ▸ hn⟩
  rw [hS]
  exact MeasurableSet.biUnion (Set.to_countable S) fun _ _ ↦ measurableSet_Ico

private lemma measurable_cell (j : ℕ) : Measurable (cell (k := k) (m := m) j) := by
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_lambda fun i ↦ ?_
    exact measurable_int_floor.comp
      (continuous_const.mul (continuous_coord_fst (k := k) (m := m) i)).measurable
  · refine measurable_pi_lambda fun i ↦ ?_
    exact measurable_int_floor.comp
      (continuous_const.mul (continuous_coord_snd (k := k) (m := m) i)).measurable

private lemma measurableSet_cube (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube j q) :=
  measurable_cell j (MeasurableSet.singleton q)

private lemma cube_subset_closedBall (hk : 1 ≤ k) (hm : 1 ≤ m) (i : ℕ)
    (q : (Fin k → ℤ) × (Fin m → ℤ)) {z₀ : Z k m} (hz₀ : z₀ ∈ cube i q) :
    cube i q ⊆ Metric.closedBall z₀ (((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i) := by
  intro z hz
  rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hinv : (2 : ℝ)⁻¹ ^ i * (2 : ℝ) ^ i = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have hcoord : ∀ a b : ℝ, ⌊(2 : ℝ) ^ i * a⌋ = ⌊(2 : ℝ) ^ i * b⌋ → |a - b| ≤ (2 : ℝ)⁻¹ ^ i := by
    intro a b hq
    have h1 := Int.floor_le ((2 : ℝ) ^ i * a)
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ i * a)
    have h3 := Int.floor_le ((2 : ℝ) ^ i * b)
    have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ i * b)
    rw [hq] at h1 h2
    have habs : |(2 : ℝ) ^ i * a - (2 : ℝ) ^ i * b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul : (2 : ℝ) ^ i * |a - b| ≤ 1 := by
      have : (2 : ℝ) ^ i * |a - b| = |(2 : ℝ) ^ i * a - (2 : ℝ) ^ i * b| := by
        rw [← mul_sub, abs_mul, abs_of_pos hpos]
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ i)
    nlinarith
  have hkm1 : (1 : ℝ) ≤ (k : ℝ) + (m : ℝ) := by
    exact_mod_cast (show 1 ≤ k + m by omega)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  refine max_le ?_ ?_
  · rw [EuclideanSpace.norm_eq]
    calc √(∑ a : Fin k, ‖(z.1 - z₀.1) a‖ ^ 2)
        ≤ √(∑ _a : Fin k, ((2 : ℝ)⁻¹ ^ i) ^ 2) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro a _
          have heq : ‖(z.1 - z₀.1) a‖ = |z.1 a - z₀.1 a| := by simp [Real.norm_eq_abs]
          rw [heq]
          have hq : ⌊(2 : ℝ) ^ i * z.1 a⌋ = ⌊(2 : ℝ) ^ i * z₀.1 a⌋ :=
            congr_arg (fun p ↦ p.1 a) (hz.trans hz₀.symm)
          have hle := hcoord (z.1 a) (z₀.1 a) hq
          nlinarith [abs_nonneg (z.1 a - z₀.1 a)]
      _ = √((k : ℝ) * ((2 : ℝ)⁻¹ ^ i) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ √((((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hk_le : (k : ℝ) ≤ ((k : ℝ) + (m : ℝ)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ((2 : ℝ)⁻¹ ^ i)]
      _ = ((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i := Real.sqrt_sq (by positivity)
  · rw [EuclideanSpace.norm_eq]
    calc √(∑ a : Fin m, ‖(z.2 - z₀.2) a‖ ^ 2)
        ≤ √(∑ _a : Fin m, ((2 : ℝ)⁻¹ ^ i) ^ 2) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro a _
          have heq : ‖(z.2 - z₀.2) a‖ = |z.2 a - z₀.2 a| := by simp [Real.norm_eq_abs]
          rw [heq]
          have hq : ⌊(2 : ℝ) ^ i * z.2 a⌋ = ⌊(2 : ℝ) ^ i * z₀.2 a⌋ :=
            congr_arg (fun p ↦ p.2 a) (hz.trans hz₀.symm)
          have hle := hcoord (z.2 a) (z₀.2 a) hq
          nlinarith [abs_nonneg (z.2 a - z₀.2 a)]
      _ = √((m : ℝ) * ((2 : ℝ)⁻¹ ^ i) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ √((((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hm_le : (m : ℝ) ≤ ((k : ℝ) + (m : ℝ)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ((2 : ℝ)⁻¹ ^ i)]
      _ = ((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i := Real.sqrt_sq (by positivity)

private lemma sigma_cube_le (hk : 1 ≤ k) (hm : 1 ≤ m) {σ : Measure (Z k m)}
    {s : ℝ} (hσ : Frost σ s 1) (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    σ.real (cube i q) ≤ ((k : ℝ) + (m : ℝ)) ^ s * (2 : ℝ) ^ (-(i : ℝ) * s) := by
  have hkm_pos : (0 : ℝ) < (k : ℝ) + (m : ℝ) := by
    exact_mod_cast (show 0 < k + m by omega)
  by_cases hne : (cube i q).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hr : (0 : ℝ) < ((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i := by positivity
    have hle : σ (cube i q) ≤ ENNReal.ofReal (1 * (((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i) ^ s) :=
      (measure_mono (cube_subset_closedBall hk hm i q hz₀)).trans (hσ z₀ _ hr)
    have hreal : σ.real (cube i q) ≤ 1 * (((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i) ^ s := by
      rw [Measure.real]
      calc (σ (cube i q)).toReal
          ≤ (ENNReal.ofReal (1 * (((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i) ^ s)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = 1 * (((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i) ^ s :=
            ENNReal.toReal_ofReal (mul_nonneg zero_le_one (Real.rpow_nonneg hr.le s))
    calc σ.real (cube i q)
        ≤ 1 * (((k : ℝ) + (m : ℝ)) * (2 : ℝ)⁻¹ ^ i) ^ s := hreal
      _ = ((k : ℝ) + (m : ℝ)) ^ s * ((2 : ℝ)⁻¹ ^ i) ^ s := by
          rw [one_mul, Real.mul_rpow hkm_pos.le (by positivity)]
      _ = ((k : ℝ) + (m : ℝ)) ^ s * (2 : ℝ) ^ (-(i : ℝ) * s) := by
          rw [inv_two_pow_rpow]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp only [Measure.real, measure_empty, ENNReal.toReal_zero]
    exact mul_nonneg (Real.rpow_nonneg hkm_pos.le s) (Real.rpow_nonneg (by norm_num) _)

/-- The exponent `m + k/2` is excluded when `2m < k`. -/
theorem excl_low_easy (hm : 1 ≤ m) (h : 2 * m < k) : Excl k m ((m : ℝ) + k / 2) := by
  have hk : 1 ≤ k := by omega
  let d : ℝ := (m : ℝ) + (k : ℝ) / 2
  let δ : ℝ := 1 / 32
  have hδ_pos : 0 < δ := by norm_num [δ]
  refine excl_of_core (d := d) hk hm le_rfl ⟨δ, hδ_pos, by norm_num [δ], ?_⟩
  intro K μ σ A s C j₀ hs hOM
  haveI : IsFiniteMeasure μ := hOM.finite_source
  haveI : IsFiniteMeasure σ := hOM.finite_test
  haveI : IsFiniteMeasure (μ.map (PA A)) := isFiniteMeasure_map_PA A μ
  haveI : IsFiniteMeasure (σ.map (PA A)) := isFiniteMeasure_map_PA A σ
  obtain ⟨F, hF, hFs, hσF⟩ := hOM.test_carrier
  have hk_gt : 2 * (m : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast (show 2 * m + 1 ≤ k by omega)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hdm : (m : ℝ) < d - δ := by
    dsimp only [d, δ]
    linarith
  have hβ_bound : ∀ t : ℝ, 0 < t → t ≤ 1 →
      gE t (σ.map (PA A)) (σ.map (PA A)) ≤ (σ.map (PA A)).real univ ^ 2 * t ^ (0 : ℝ) := by
    intro t _ _
    rw [Real.rpow_zero, mul_one]
    exact gE_le_sq t (σ.map (PA A))
  obtain ⟨C₁, hC₁⟩ := pairing_bound hk hm hOM.compact hOM.source_carrier hdm hOM.dim_le
    hOM.source_frost le_rfl hOM.source_good hF hFs hσF (le_rfl : (0 : ℝ) ≤ 0)
    (Nat.cast_nonneg m) hβ_bound hδ_pos
  let α : ℝ := (d - δ + 0 - 2 * m) / 2 - δ
  let C₁' : ℝ := max C₁ 0
  let τ : ℕ → Measure (Z k m) := fun i ↦ σ.restrict (heavy μ i (d + δ))
  have hkm_pos : (0 : ℝ) < (k : ℝ) + (m : ℝ) := by
    exact_mod_cast (show 0 < k + m by omega)
  let Ccube : ℝ := ((k : ℝ) + (m : ℝ)) ^ s
  have hCcube_pos : 0 < Ccube := Real.rpow_pos_of_pos hkm_pos s
  let κ : ℕ → ℝ := fun i ↦ Ccube⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s))
  have hκ_nonneg : ∀ i, 0 ≤ κ i := fun i ↦
    mul_nonneg (inv_nonneg.mpr hCcube_pos.le) (Real.rpow_nonneg (by norm_num) _)
  have hκ_cube : ∀ i q, κ i * (τ i).real (cube i q) ≤ μ.real (cube i q) := by
    intro i q
    by_cases hzero : (τ i) (cube i q) = 0
    · simp only [Measure.real, hzero, ENNReal.toReal_zero, mul_zero]
      exact ENNReal.toReal_nonneg
    · have hne : (cube i q ∩ heavy μ i (d + δ)).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        apply hzero
        change σ.restrict (heavy μ i (d + δ)) (cube i q) = 0
        rw [Measure.restrict_apply (measurableSet_cube i q), hemp, measure_empty]
      obtain ⟨z, hz_cube, hz_heavy⟩ := hne
      have hcell : cell i z = q := hz_cube
      have hμ_ge : (2 : ℝ) ^ (-(i : ℝ) * (d + δ)) ≤ μ.real (cube i q) := by
        have hhz : (2 : ℝ) ^ (-(i : ℝ) * (d + δ)) ≤ μ.real (cube i (cell i z)) := hz_heavy
        rwa [hcell] at hhz
      have hτ_le_σ : (τ i).real (cube i q) ≤ σ.real (cube i q) := by
        rw [Measure.real, Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top σ _) (Measure.restrict_apply_le _ _)
      have hσ_le : σ.real (cube i q) ≤ Ccube * (2 : ℝ) ^ (-(i : ℝ) * s) :=
        sigma_cube_le hk hm hOM.test_frost i q
      have hprod : κ i * (Ccube * (2 : ℝ) ^ (-(i : ℝ) * s)) = (2 : ℝ) ^ (-(i : ℝ) * (d + δ)) := by
        dsimp only [κ]
        calc Ccube⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s)) * (Ccube * (2 : ℝ) ^ (-(i : ℝ) * s))
            = (Ccube⁻¹ * Ccube) *
                ((2 : ℝ) ^ (-(i : ℝ) * (d + δ - s)) * (2 : ℝ) ^ (-(i : ℝ) * s)) := by ring
          _ = 1 * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s) + -(i : ℝ) * s) := by
              rw [inv_mul_cancel₀ hCcube_pos.ne', ← Real.rpow_add (by norm_num)]
          _ = (2 : ℝ) ^ (-(i : ℝ) * (d + δ)) := by
              rw [one_mul, show -(i : ℝ) * (d + δ - s) + -(i : ℝ) * s = -(i : ℝ) * (d + δ) by ring]
      calc κ i * (τ i).real (cube i q)
          ≤ κ i * (Ccube * (2 : ℝ) ^ (-(i : ℝ) * s)) :=
            mul_le_mul_of_nonneg_left (hτ_le_σ.trans hσ_le) (hκ_nonneg i)
        _ = (2 : ℝ) ^ (-(i : ℝ) * (d + δ)) := hprod
        _ ≤ μ.real (cube i q) := hμ_ge
  obtain ⟨c₁, hc₁, hcomp⟩ := comparison A
  obtain ⟨R, hFR⟩ := hF.isBounded.subset_closedBall (0 : Z k m)
  have hσ_ball : σ (Metric.closedBall 0 R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hFR) hσF
  have hτ_ball : ∀ i, τ i (Metric.closedBall 0 R)ᶜ = 0 := fun i ↦
    le_antisymm ((Measure.restrict_apply_le _ _).trans hσ_ball.le) zero_le
  obtain ⟨c₂, hc₂, hgE⟩ := gE_lower A R
  let c₃ : ℝ := c₁ * c₂ * Ccube⁻¹
  have hc₃_pos : 0 < c₃ := by positivity
  let β₁ : ℝ := α - (d + δ - s)
  have hβ₁_pos : 0 < β₁ := by
    dsimp only [β₁, α, d, δ] at hs ⊢
    linarith
  have hsq : ∀ i : ℕ, (τ i).real univ ^ 2 ≤ (C₁' * c₃⁻¹) * (2 : ℝ) ^ (-(i : ℝ) * β₁) := by
    intro i
    haveI : IsFiniteMeasure (τ i) :=
      ⟨lt_of_le_of_lt (Measure.restrict_apply_le _ _) (measure_lt_top σ univ)⟩
    haveI : IsFiniteMeasure ((τ i).map (PA A)) := isFiniteMeasure_map_PA A (τ i)
    have ht_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
    have ht_le : (2 : ℝ)⁻¹ ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 := hgE (τ i) (hτ_ball i) ((2 : ℝ)⁻¹ ^ i) ht_pos ht_le
    have h2 := hcomp μ (τ i) i (κ i) (hκ_nonneg i) (hκ_cube i)
    have h3 : J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) ((τ i).map (PA A)) ≤
        J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (σ.map (PA A)) :=
      J_mono_right ht_pos (μ.map (PA A))
        (map_restrict_le_map σ (heavy μ i (d + δ)) (measurable_PA A))
    have h4 : J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (σ.map (PA A)) ≤
        C₁' * (2 : ℝ) ^ (-(i : ℝ) * α) :=
      (hC₁ i).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
        (Real.rpow_nonneg (by norm_num) _))
    have hcancel : (2 : ℝ) ^ (i * m) * ((2 : ℝ)⁻¹ ^ i) ^ (m : ℝ) = 1 := by
      rw [Real.rpow_natCast, ← pow_mul, inv_pow, mul_inv_cancel₀ (by positivity)]
    have hcomb : c₃ * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s)) * (τ i).real univ ^ 2 ≤
        C₁' * (2 : ℝ) ^ (-(i : ℝ) * α) := by
      have hlhs : c₃ * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s)) * (τ i).real univ ^ 2 =
          c₁ * κ i * (2 : ℝ) ^ (i * m) *
            (c₂ * ((2 : ℝ)⁻¹ ^ i) ^ (m : ℝ) * (τ i).real univ ^ 2) := by
        dsimp only [c₃, κ]
        calc c₁ * c₂ * Ccube⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s)) * (τ i).real univ ^ 2
            = c₁ * c₂ * Ccube⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s)) *
                ((2 : ℝ) ^ (i * m) * ((2 : ℝ)⁻¹ ^ i) ^ (m : ℝ)) * (τ i).real univ ^ 2 := by
              rw [hcancel, mul_one]
          _ = c₁ * (Ccube⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s))) * (2 : ℝ) ^ (i * m) *
                (c₂ * ((2 : ℝ)⁻¹ ^ i) ^ (m : ℝ) * (τ i).real univ ^ 2) := by ring
      rw [hlhs]
      have hfac_nonneg : 0 ≤ c₁ * κ i * (2 : ℝ) ^ (i * m) :=
        mul_nonneg (mul_nonneg hc₁.le (hκ_nonneg i)) (by positivity)
      exact ((mul_le_mul_of_nonneg_left h1 hfac_nonneg).trans h2).trans (h3.trans h4)
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ ((i : ℝ) * (d + δ - s)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (mul_nonneg (inv_nonneg.mpr hc₃_pos.le) hpos_pow.le)
    have hlhs2 : c₃ * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s)) * (τ i).real univ ^ 2 *
        (c₃⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (d + δ - s))) = (τ i).real univ ^ 2 := by
      calc c₃ * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s)) * (τ i).real univ ^ 2 *
            (c₃⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (d + δ - s)))
          = (c₃ * c₃⁻¹) * ((2 : ℝ) ^ (-(i : ℝ) * (d + δ - s)) *
              (2 : ℝ) ^ ((i : ℝ) * (d + δ - s))) * (τ i).real univ ^ 2 := by ring
        _ = 1 * (2 : ℝ) ^ (-(i : ℝ) * (d + δ - s) + (i : ℝ) * (d + δ - s)) *
              (τ i).real univ ^ 2 := by
            rw [mul_inv_cancel₀ hc₃_pos.ne', ← Real.rpow_add (by norm_num)]
        _ = (τ i).real univ ^ 2 := by
            rw [show -(i : ℝ) * (d + δ - s) + (i : ℝ) * (d + δ - s) = 0 by ring,
              Real.rpow_zero, one_mul, one_mul]
    have hrhs2 : C₁' * (2 : ℝ) ^ (-(i : ℝ) * α) *
        (c₃⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (d + δ - s))) =
        (C₁' * c₃⁻¹) * (2 : ℝ) ^ (-(i : ℝ) * β₁) := by
      calc C₁' * (2 : ℝ) ^ (-(i : ℝ) * α) * (c₃⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (d + δ - s)))
          = (C₁' * c₃⁻¹) * ((2 : ℝ) ^ (-(i : ℝ) * α) * (2 : ℝ) ^ ((i : ℝ) * (d + δ - s))) := by
            ring
        _ = (C₁' * c₃⁻¹) * (2 : ℝ) ^ (-(i : ℝ) * α + (i : ℝ) * (d + δ - s)) := by
            rw [← Real.rpow_add (by norm_num)]
        _ = (C₁' * c₃⁻¹) * (2 : ℝ) ^ (-(i : ℝ) * β₁) := by
            rw [show -(i : ℝ) * α + (i : ℝ) * (d + δ - s) = -(i : ℝ) * β₁ by
              dsimp only [β₁]; ring]
    rw [hlhs2, hrhs2] at hmul
    exact hmul
  let M₀ : ℝ := √(C₁' * c₃⁻¹)
  let r₀ : ℝ := (2 : ℝ) ^ (-(β₁ / 2))
  have hM₀_nonneg : 0 ≤ M₀ := Real.sqrt_nonneg _
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hr₀_lt_one : r₀ < 1 := by
    dsimp only [r₀]
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : -(β₁ / 2) < 0)
    rwa [Real.rpow_zero] at hlt
  have hτ_bound : ∀ i : ℕ, (τ i).real univ ≤ M₀ * r₀ ^ i := by
    intro i
    have hsq_rhs : (M₀ * r₀ ^ i) ^ 2 = (C₁' * c₃⁻¹) * (2 : ℝ) ^ (-(i : ℝ) * β₁) := by
      dsimp only [M₀, r₀]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_max_right C₁ 0) (inv_nonneg.mpr hc₃_pos.le))]
      congr 1
      calc (((2 : ℝ) ^ (-(β₁ / 2))) ^ i) ^ 2
          = ((2 : ℝ) ^ (-(β₁ / 2))) ^ (i * 2) := by rw [← pow_mul]
        _ = ((2 : ℝ) ^ (-(β₁ / 2))) ^ ((i * 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
        _ = (2 : ℝ) ^ (-(β₁ / 2) * ((i * 2 : ℕ) : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (-(i : ℝ) * β₁) := by
            rw [show -(β₁ / 2) * ((i * 2 : ℕ) : ℝ) = -(i : ℝ) * β₁ by push_cast; ring]
    have hτ_nn : 0 ≤ (τ i).real univ := ENNReal.toReal_nonneg
    have hrhs_nn : 0 ≤ M₀ * r₀ ^ i := mul_nonneg hM₀_nonneg (pow_nonneg hr₀_pos.le i)
    have hle_sq : (τ i).real univ ^ 2 ≤ (M₀ * r₀ ^ i) ^ 2 := by
      rw [hsq_rhs]
      exact hsq i
    nlinarith
  have hσ_heavy_le : ∀ i : ℕ, σ (heavy μ i (d + δ)) ≤ ENNReal.ofReal (M₀ * r₀ ^ i) := by
    intro i
    haveI : IsFiniteMeasure (τ i) :=
      ⟨lt_of_le_of_lt (Measure.restrict_apply_le _ _) (measure_lt_top σ univ)⟩
    have h1 : σ (heavy μ i (d + δ)) = (τ i) univ := (Measure.restrict_apply_univ _).symm
    rw [h1, ← ENNReal.ofReal_toReal (measure_ne_top (τ i) univ)]
    exact ENNReal.ofReal_le_ofReal (hτ_bound i)
  let Eset : Set (Z k m) := {z | ∃ᶠ j : ℕ in atTop, z ∈ heavy μ j (d + δ)}
  have hσ_E_compl : σ Esetᶜ = 0 := ae_iff.mp hOM.often
  have huniv_le_E : σ univ ≤ σ Eset := by
    calc σ univ
        = σ (Eset ∪ Esetᶜ) := by rw [Set.union_compl_self]
      _ ≤ σ Eset + σ Esetᶜ := measure_union_le Eset Esetᶜ
      _ = σ Eset := by rw [hσ_E_compl, add_zero]
  have htail : ∀ N : ℕ, σ.real univ ≤ M₀ * r₀ ^ N * (1 - r₀)⁻¹ := by
    intro N
    have hsub : Eset ⊆ ⋃ n : ℕ, heavy μ (N + n) (d + δ) := by
      intro z hz
      obtain ⟨j, hjN, hzj⟩ := Filter.frequently_atTop.mp hz N
      refine mem_iUnion.mpr ⟨j - N, ?_⟩
      rwa [Nat.add_sub_cancel' hjN]
    have hhas : HasSum (fun n : ℕ ↦ M₀ * r₀ ^ (N + n)) (M₀ * r₀ ^ N * (1 - r₀)⁻¹) := by
      have h1 := (hasSum_geometric_of_lt_one hr₀_pos.le hr₀_lt_one).mul_left (M₀ * r₀ ^ N)
      convert h1 using 1
      ext n
      rw [pow_add, mul_assoc]
    have hle_enn : σ univ ≤ ENNReal.ofReal (M₀ * r₀ ^ N * (1 - r₀)⁻¹) := by
      calc σ univ
          ≤ σ Eset := huniv_le_E
        _ ≤ σ (⋃ n : ℕ, heavy μ (N + n) (d + δ)) := measure_mono hsub
        _ ≤ ∑' n : ℕ, σ (heavy μ (N + n) (d + δ)) := measure_iUnion_le _
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (M₀ * r₀ ^ (N + n)) :=
            ENNReal.tsum_le_tsum fun n ↦ hσ_heavy_le (N + n)
        _ = ENNReal.ofReal (∑' n : ℕ, M₀ * r₀ ^ (N + n)) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun n ↦ mul_nonneg hM₀_nonneg (pow_nonneg hr₀_pos.le _)) hhas.summable).symm
        _ = ENNReal.ofReal (M₀ * r₀ ^ N * (1 - r₀)⁻¹) := by rw [hhas.tsum_eq]
    rw [Measure.real]
    calc (σ univ).toReal
        ≤ (ENNReal.ofReal (M₀ * r₀ ^ N * (1 - r₀)⁻¹)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      _ = M₀ * r₀ ^ N * (1 - r₀)⁻¹ :=
          ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hM₀_nonneg (pow_nonneg hr₀_pos.le N))
            (inv_nonneg.mpr (by linarith)))
  have htend : Tendsto (fun N : ℕ ↦ M₀ * r₀ ^ N * (1 - r₀)⁻¹) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀_pos.le hr₀_lt_one
    simpa using (hpow.const_mul M₀).mul_const (1 - r₀)⁻¹
  have hσ_real_le : σ.real univ ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall htail)
  have hσ_real_eq : σ.real univ = 0 := le_antisymm hσ_real_le ENNReal.toReal_nonneg
  have hσ_univ : σ univ = 0 := by
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hσ_real_eq
    exact hσ_real_eq.resolve_right (measure_ne_top σ univ)
  exact hOM.test_ne_zero (Measure.measure_univ_eq_zero.mp hσ_univ)

end KPlane
