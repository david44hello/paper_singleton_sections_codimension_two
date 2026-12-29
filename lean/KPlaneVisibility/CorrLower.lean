-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Tests
public import KPlaneVisibility.Pairing
public import KPlaneVisibility.Comparison

/-!
# The projected correlation dimension

The first comparison of the pairing, at all small scales.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

private lemma measurable_PA (A : Mat k m) : Measurable (PA A) := by
  have hcont : Continuous (PA A) :=
    continuous_snd.sub
      ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
  exact hcont.measurable

private lemma isFiniteMeasure_map_PA (A : Mat k m) (τ : Measure (Z k m)) [IsFiniteMeasure τ] :
    IsFiniteMeasure (τ.map (PA A)) := by
  constructor
  rw [Measure.map_apply (measurable_PA A) MeasurableSet.univ]
  exact measure_lt_top τ _

private lemma integrable_gauss_inner (t : ℝ) (α : Measure (E m)) [IsFiniteMeasure α] (x : E m) :
    Integrable (fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) α := by
  have hcont : Continuous (fun y : E m ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) :=
    Real.continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private lemma gauss_inner_le (t : ℝ) (α : Measure (E m)) [IsFiniteMeasure α] (x : E m) :
    ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂α ≤ α.real univ := by
  calc ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂α
      ≤ ∫ _y, (1 : ℝ) ∂α := by
        refine integral_mono (integrable_gauss_inner t α x) (integrable_const 1) fun y ↦ ?_
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    _ = α.real univ := by
        rw [integral_const, smul_eq_mul, mul_one]

private lemma integrable_gauss_outer (t : ℝ) (α : Measure (E m)) [IsFiniteMeasure α] :
    Integrable (fun x ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂α) α := by
  have hbound : ∀ x : E m, ∀ᵐ y ∂α, ‖Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))‖ ≤ (1 : ℝ) := by
    intro x
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hcont : Continuous (fun x : E m ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂α) :=
    continuous_of_dominated
      (fun x ↦ (integrable_gauss_inner t α x).aestronglyMeasurable)
      hbound
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun y ↦
        Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const _))
  refine (integrable_const (α.real univ)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
  exact gauss_inner_le t α x

private lemma gE_nonneg (t : ℝ) (α β : Measure (E m)) : 0 ≤ gE t α β := by
  unfold gE
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _

private lemma gE_le_mass_sq (t : ℝ) (α : Measure (E m)) [IsFiniteMeasure α] :
    gE t α α ≤ α.real univ ^ 2 := by
  unfold gE
  calc ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂α ∂α
      ≤ ∫ _x, α.real univ ∂α :=
        integral_mono (integrable_gauss_outer t α) (integrable_const _) (gauss_inner_le t α)
    _ = α.real univ ^ 2 := by
        rw [integral_const, smul_eq_mul, sq]

private lemma gE_mono (α : Measure (E m)) [IsFiniteMeasure α] {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) : gE t₁ α α ≤ gE t₂ α α := by
  unfold gE
  refine integral_mono (integrable_gauss_outer t₁ α) (integrable_gauss_outer t₂ α) fun x ↦ ?_
  refine integral_mono (integrable_gauss_inner t₁ α x) (integrable_gauss_inner t₂ α x) fun y ↦ ?_
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  have h2t₁ : 0 < 2 * t₁ ^ 2 := by positivity
  have h2t : 2 * t₁ ^ 2 ≤ 2 * t₂ ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) h2t₁ h2t

private lemma dist_le_of_floor_eq {n : ℕ} (i : ℕ) {u v : E n}
    (h : ∀ a : Fin n, ⌊(2 : ℝ) ^ i * u a⌋ = ⌊(2 : ℝ) ^ i * v a⌋) :
    dist u v ≤ √(n : ℝ) * (2 : ℝ)⁻¹ ^ i := by
  have hcancel : (2 : ℝ)⁻¹ ^ i * (2 : ℝ) ^ i = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  have hsum : ∑ a : Fin n, ‖(u - v) a‖ ^ 2 ≤ ∑ _a : Fin n, ((2 : ℝ)⁻¹ ^ i) ^ 2 := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hu1 : (⌊(2 : ℝ) ^ i * u a⌋ : ℝ) ≤ (2 : ℝ) ^ i * u a := Int.floor_le _
    have hu2 : (2 : ℝ) ^ i * u a < (⌊(2 : ℝ) ^ i * u a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hv1 : (⌊(2 : ℝ) ^ i * v a⌋ : ℝ) ≤ (2 : ℝ) ^ i * v a := Int.floor_le _
    have hv2 : (2 : ℝ) ^ i * v a < (⌊(2 : ℝ) ^ i * v a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have heq : (⌊(2 : ℝ) ^ i * u a⌋ : ℝ) = (⌊(2 : ℝ) ^ i * v a⌋ : ℝ) := by exact_mod_cast h a
    have hle1 : (2 : ℝ) ^ i * (u a - v a) ≤ 1 := by linarith
    have hge1 : -1 ≤ (2 : ℝ) ^ i * (u a - v a) := by linarith
    have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ i := by positivity
    have h1 : u a - v a ≤ (2 : ℝ)⁻¹ ^ i := by
      have := mul_le_mul_of_nonneg_left hle1 hpos
      rwa [← mul_assoc, hcancel, one_mul, mul_one] at this
    have h2 : -((2 : ℝ)⁻¹ ^ i) ≤ u a - v a := by
      have := mul_le_mul_of_nonneg_left hge1 hpos
      rwa [← mul_assoc, hcancel, one_mul, mul_neg, mul_one] at this
    have habs : |u a - v a| ≤ (2 : ℝ)⁻¹ ^ i := abs_le.mpr ⟨h2, h1⟩
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    nlinarith [abs_nonneg (u a - v a)]
  calc dist u v
      = ‖u - v‖ := dist_eq_norm u v
    _ = √(∑ a : Fin n, ‖(u - v) a‖ ^ 2) := EuclideanSpace.norm_eq (u - v)
    _ ≤ √(∑ _a : Fin n, ((2 : ℝ)⁻¹ ^ i) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √((n : ℝ) * ((2 : ℝ)⁻¹ ^ i) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = √(n : ℝ) * (2 : ℝ)⁻¹ ^ i := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]

private lemma cube_subset_closedBall (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ))
    {z : Z k m} (hz : z ∈ cube i q) :
    cube i q ⊆ Metric.closedBall z (√((k : ℝ) + m) * (2 : ℝ)⁻¹ ^ i) := by
  intro w hw
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  have hcell : cell i w = cell i z := Eq.trans hw hz.symm
  have h1 : ∀ a : Fin k, ⌊(2 : ℝ) ^ i * w.1 a⌋ = ⌊(2 : ℝ) ^ i * z.1 a⌋ :=
    fun a ↦ congr_fun (congr_arg Prod.fst hcell) a
  have h2 : ∀ b : Fin m, ⌊(2 : ℝ) ^ i * w.2 b⌋ = ⌊(2 : ℝ) ^ i * z.2 b⌋ :=
    fun b ↦ congr_fun (congr_arg Prod.snd hcell) b
  constructor
  · exact (dist_le_of_floor_eq i h1).trans
      (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])) (by positivity))
  · exact (dist_le_of_floor_eq i h2).trans
      (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity))

private lemma cube_mass_ratio (hk : 1 ≤ k) {K : Set (Z k m)} {μ σ : Measure (Z k m)}
    {A : Mat k m} {s d p ε C : ℝ} {j₀ : ℕ} (h : OneMatrix K μ σ A s d p ε C j₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ i : ℕ, j₀ ≤ i → ∀ q,
      (c₁ * (2 : ℝ) ^ (-(i : ℝ) * (k + m + ε - s))) * σ.real (cube i q) ≤ μ.real (cube i q) := by
  have hD_pos : (0 : ℝ) < (k : ℝ) + m := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hR_pos : 0 < √((k : ℝ) + m) := Real.sqrt_pos.mpr hD_pos
  have hRs_pos : 0 < (√((k : ℝ) + m)) ^ s := Real.rpow_pos_of_pos hR_pos s
  refine ⟨((√((k : ℝ) + m)) ^ s)⁻¹, inv_pos.mpr hRs_pos, fun i hi q ↦ ?_⟩
  by_cases hσ0 : σ (cube i q) = 0
  · simp only [Measure.real_def, hσ0, ENNReal.toReal_zero, mul_zero]
    exact ENNReal.toReal_nonneg
  · have hne : (cube i q).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hσ0 (by rw [hemp, measure_empty])
    obtain ⟨z, hz⟩ := hne
    have hsub := cube_subset_closedBall i q hz
    set r : ℝ := √((k : ℝ) + m) * (2 : ℝ)⁻¹ ^ i
    have hr_pos : 0 < r := by positivity
    have hσ_le_enn : σ (cube i q) ≤ ENNReal.ofReal (1 * r ^ s) :=
      (measure_mono hsub).trans (h.test_frost z r hr_pos)
    have hσ_le : σ.real (cube i q) ≤ r ^ s := by
      rw [one_mul] at hσ_le_enn
      exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hr_pos.le s) hσ_le_enn
    have hpow2 : (2 : ℝ)⁻¹ ^ i = (2 : ℝ) ^ (-(i : ℝ)) := by
      rw [inv_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hr_pow : r ^ s = (√((k : ℝ) + m)) ^ s * (2 : ℝ) ^ (-(i : ℝ) * s) := by
      dsimp only [r]
      rw [Real.mul_rpow hR_pos.le (by positivity), hpow2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hκ_nonneg : 0 ≤ ((√((k : ℝ) + m)) ^ s)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (k + m + ε - s)) := by
      positivity
    calc (((√((k : ℝ) + m)) ^ s)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (k + m + ε - s))) * σ.real (cube i q)
        ≤ (((√((k : ℝ) + m)) ^ s)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) * (k + m + ε - s))) * r ^ s :=
          mul_le_mul_of_nonneg_left hσ_le hκ_nonneg
      _ = (((√((k : ℝ) + m)) ^ s)⁻¹ * (√((k : ℝ) + m)) ^ s) *
            ((2 : ℝ) ^ (-(i : ℝ) * (k + m + ε - s)) * (2 : ℝ) ^ (-(i : ℝ) * s)) := by
          rw [hr_pow]; ring
      _ = (2 : ℝ) ^ (-(i : ℝ) * (k + m + ε)) := by
          rw [inv_mul_cancel₀ hRs_pos.ne', one_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show -(i : ℝ) * (k + m + ε - s) + -(i : ℝ) * s = -(i : ℝ) * (k + m + ε) by ring]
      _ ≤ μ.real (cube i q) := h.all_scales i hi q hσ0

private lemma exists_dyadic_bracket {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) < t ∧ t ≤ (2 : ℝ)⁻¹ ^ i := by
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n < t := exists_pow_lt_of_lt_one ht (by norm_num)
  classical
  let n := Nat.find hex
  have hn : (2 : ℝ)⁻¹ ^ n < t := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hn
    linarith
  refine ⟨n - 1, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
  · by_contra hlt
    push_neg at hlt
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.one_pos) hlt

private lemma bootstrap_step (hk : 1 ≤ k) (hm : 1 ≤ m) {K : Set (Z k m)}
    {μ σ : Measure (Z k m)} {A : Mat k m} {s d p ε C : ℝ} {j₀ : ℕ}
    (hε : 0 < ε) (hd : (m : ℝ) < d) (h : OneMatrix K μ σ A s d p ε C j₀)
    {β Cβ : ℝ} (hβ0 : 0 ≤ β) (hβm : β ≤ m)
    (hβ : ∀ t : ℝ, 0 < t → t ≤ 1 → gE t (σ.map (PA A)) (σ.map (PA A)) ≤ Cβ * t ^ β) :
    ∃ C' : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      gE t (σ.map (PA A)) (σ.map (PA A)) ≤ C' * t ^ ((d + β) / 2 + s - (k + m) - 2 * ε) := by
  haveI := h.finite_source
  haveI := h.finite_test
  haveI : IsFiniteMeasure (σ.map (PA A)) := isFiniteMeasure_map_PA A σ
  haveI : IsFiniteMeasure (μ.map (PA A)) := isFiniteMeasure_map_PA A μ
  let ν := σ.map (PA A)
  obtain ⟨F, hF, hFs, hσF⟩ := h.test_carrier
  obtain ⟨c₁, hc₁, hcube⟩ := cube_mass_ratio hk h
  obtain ⟨c_comp, hc_comp, hcomp⟩ := comparison A
  obtain ⟨C_pair, hpair⟩ := pairing_bound hk hm h.compact h.source_carrier hd h.dim_le
    h.source_frost (le_rfl : k + m ≤ k + m) h.source_good hF hFs hσF hβ0 hβm hβ hε
  set β' : ℝ := (d + β) / 2 + s - (k + m) - 2 * ε
  have hge : ∀ i : ℕ, j₀ ≤ i →
      gE ((2 : ℝ)⁻¹ ^ i) ν ν ≤ (C_pair / (c_comp * c₁)) * (2 : ℝ) ^ (-(i : ℝ) * β') := by
    intro i hi
    have h1 := hcomp μ σ i (c₁ * (2 : ℝ) ^ (-(i : ℝ) * (k + m + ε - s))) (by positivity)
      (hcube i hi)
    have h2 := hpair i
    have h12 : c_comp * (c₁ * (2 : ℝ) ^ (-(i : ℝ) * (k + m + ε - s))) * (2 : ℝ) ^ (i * m) *
        gE ((2 : ℝ)⁻¹ ^ i) ν ν ≤
        C_pair * (2 : ℝ) ^ (-(i : ℝ) * ((d + β - 2 * m) / 2 - ε)) := h1.trans h2
    have h2im : (2 : ℝ) ^ (i * m) = (2 : ℝ) ^ ((i : ℝ) * (m : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_mul]
    have hcomb : (c_comp * c₁) * (2 : ℝ) ^ (-(i : ℝ) * (k + ε - s)) * gE ((2 : ℝ)⁻¹ ^ i) ν ν ≤
        C_pair * (2 : ℝ) ^ (-(i : ℝ) * ((d + β - 2 * m) / 2 - ε)) := by
      have hlhs : c_comp * (c₁ * (2 : ℝ) ^ (-(i : ℝ) * (k + m + ε - s))) * (2 : ℝ) ^ (i * m) =
          (c_comp * c₁) * (2 : ℝ) ^ (-(i : ℝ) * (k + ε - s)) := by
        rw [h2im]
        calc c_comp * (c₁ * (2 : ℝ) ^ (-(i : ℝ) * (k + m + ε - s))) * (2 : ℝ) ^ ((i : ℝ) * (m : ℝ))
            = (c_comp * c₁) *
                ((2 : ℝ) ^ (-(i : ℝ) * (k + m + ε - s)) * (2 : ℝ) ^ ((i : ℝ) * (m : ℝ))) := by ring
          _ = (c_comp * c₁) * (2 : ℝ) ^ (-(i : ℝ) * (k + ε - s)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                show -(i : ℝ) * (k + m + ε - s) + (i : ℝ) * (m : ℝ) = -(i : ℝ) * (k + ε - s) by ring]
      rwa [hlhs] at h12
    have hcc : 0 < c_comp * c₁ := mul_pos hc_comp hc₁
    have hfac_pos : 0 < (c_comp * c₁)⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (k + ε - s)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb hfac_pos.le
    have hlhs2 : ((c_comp * c₁)⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (k + ε - s))) *
        ((c_comp * c₁) * (2 : ℝ) ^ (-(i : ℝ) * (k + ε - s)) * gE ((2 : ℝ)⁻¹ ^ i) ν ν) =
        gE ((2 : ℝ)⁻¹ ^ i) ν ν := by
      calc ((c_comp * c₁)⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (k + ε - s))) *
            ((c_comp * c₁) * (2 : ℝ) ^ (-(i : ℝ) * (k + ε - s)) * gE ((2 : ℝ)⁻¹ ^ i) ν ν)
          = ((c_comp * c₁)⁻¹ * (c_comp * c₁)) *
              ((2 : ℝ) ^ ((i : ℝ) * (k + ε - s)) * (2 : ℝ) ^ (-(i : ℝ) * (k + ε - s))) *
              gE ((2 : ℝ)⁻¹ ^ i) ν ν := by ring
        _ = gE ((2 : ℝ)⁻¹ ^ i) ν ν := by
            rw [inv_mul_cancel₀ hcc.ne', one_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show (i : ℝ) * (k + ε - s) + -(i : ℝ) * (k + ε - s) = 0 by ring,
              Real.rpow_zero, one_mul]
    have hrhs2 : ((c_comp * c₁)⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (k + ε - s))) *
        (C_pair * (2 : ℝ) ^ (-(i : ℝ) * ((d + β - 2 * m) / 2 - ε))) =
        (C_pair / (c_comp * c₁)) * (2 : ℝ) ^ (-(i : ℝ) * β') := by
      calc ((c_comp * c₁)⁻¹ * (2 : ℝ) ^ ((i : ℝ) * (k + ε - s))) *
            (C_pair * (2 : ℝ) ^ (-(i : ℝ) * ((d + β - 2 * m) / 2 - ε)))
          = (C_pair / (c_comp * c₁)) *
              ((2 : ℝ) ^ ((i : ℝ) * (k + ε - s)) *
                (2 : ℝ) ^ (-(i : ℝ) * ((d + β - 2 * m) / 2 - ε))) := by
            rw [div_eq_mul_inv]; ring
        _ = (C_pair / (c_comp * c₁)) * (2 : ℝ) ^ (-(i : ℝ) * β') := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show (i : ℝ) * (k + ε - s) + -(i : ℝ) * ((d + β - 2 * m) / 2 - ε) = -(i : ℝ) * β' by
                dsimp only [β']; ring]
    rwa [hlhs2, hrhs2] at hmul
  let C₁ : ℝ := max (C_pair / (c_comp * c₁)) (ν.real univ ^ 2 * (2 : ℝ) ^ ((j₀ : ℝ) * |β'|))
  have hC₁_nonneg : 0 ≤ C₁ := le_trans (by positivity) (le_max_right _ _)
  have hdyadic : ∀ i : ℕ, gE ((2 : ℝ)⁻¹ ^ i) ν ν ≤ C₁ * (2 : ℝ) ^ (-(i : ℝ) * β') := by
    intro i
    by_cases hi : j₀ ≤ i
    · exact (hge i hi).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hij : (i : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast (le_of_not_ge hi)
      have hexp : (i : ℝ) * β' ≤ (j₀ : ℝ) * |β'| :=
        (mul_le_mul_of_nonneg_left (le_abs_self β') (Nat.cast_nonneg i)).trans
          (mul_le_mul_of_nonneg_right hij (abs_nonneg β'))
      have hpow_le : (2 : ℝ) ^ ((i : ℝ) * β') ≤ (2 : ℝ) ^ ((j₀ : ℝ) * |β'|) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      calc gE ((2 : ℝ)⁻¹ ^ i) ν ν
          ≤ ν.real univ ^ 2 := gE_le_mass_sq _ ν
        _ = ν.real univ ^ 2 * ((2 : ℝ) ^ ((i : ℝ) * β') * (2 : ℝ) ^ (-(i : ℝ) * β')) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show (i : ℝ) * β' + -(i : ℝ) * β' = 0 by ring, Real.rpow_zero, mul_one]
        _ = (ν.real univ ^ 2 * (2 : ℝ) ^ ((i : ℝ) * β')) * (2 : ℝ) ^ (-(i : ℝ) * β') := by ring
        _ ≤ (ν.real univ ^ 2 * (2 : ℝ) ^ ((j₀ : ℝ) * |β'|)) * (2 : ℝ) ^ (-(i : ℝ) * β') :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _))
              (by positivity)
        _ ≤ C₁ * (2 : ℝ) ^ (-(i : ℝ) * β') :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨C₁ * (2 : ℝ) ^ |β'|, fun t ht ht1 ↦ ?_⟩
  obtain ⟨i, hlt, hle⟩ := exists_dyadic_bracket ht ht1
  have hmono : gE t ν ν ≤ gE ((2 : ℝ)⁻¹ ^ i) ν ν := gE_mono ν ht hle
  have hpow_eq : (2 : ℝ) ^ (-(i : ℝ) * β') = ((2 : ℝ)⁻¹ ^ i) ^ β' := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast, ← inv_pow]
  have h2t : (2 : ℝ)⁻¹ ^ i ≤ 2 * t := by
    rw [pow_succ'] at hlt
    linarith
  have hrpow_le : ((2 : ℝ)⁻¹ ^ i) ^ β' ≤ (2 : ℝ) ^ |β'| * t ^ β' := by
    rcases le_total 0 β' with hβ' | hβ'
    · calc ((2 : ℝ)⁻¹ ^ i) ^ β'
          ≤ (2 * t) ^ β' := Real.rpow_le_rpow (by positivity) h2t hβ'
        _ = (2 : ℝ) ^ β' * t ^ β' := Real.mul_rpow (by norm_num) ht.le
        _ ≤ (2 : ℝ) ^ |β'| * t ^ β' :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (le_abs_self β'))
              (Real.rpow_nonneg ht.le β')
    · calc ((2 : ℝ)⁻¹ ^ i) ^ β'
          ≤ t ^ β' := Real.rpow_le_rpow_of_nonpos ht hle hβ'
        _ = 1 * t ^ β' := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ |β'| * t ^ β' := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le β')
            rw [← Real.rpow_zero (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (abs_nonneg β')
  calc gE t ν ν
      ≤ gE ((2 : ℝ)⁻¹ ^ i) ν ν := hmono
    _ ≤ C₁ * (2 : ℝ) ^ (-(i : ℝ) * β') := hdyadic i
    _ = C₁ * ((2 : ℝ)⁻¹ ^ i) ^ β' := by rw [hpow_eq]
    _ ≤ C₁ * ((2 : ℝ) ^ |β'| * t ^ β') := mul_le_mul_of_nonneg_left hrpow_le hC₁_nonneg
    _ = C₁ * (2 : ℝ) ^ |β'| * t ^ β' := by ring

private lemma exp_le_m {K : Set (Z k m)} {μ σ : Measure (Z k m)} {A : Mat k m}
    {s d p ε C : ℝ} {j₀ : ℕ} (h : OneMatrix K μ σ A s d p ε C j₀)
    {β' C' : ℝ}
    (hβ' : ∀ t : ℝ, 0 < t → t ≤ 1 → gE t (σ.map (PA A)) (σ.map (PA A)) ≤ C' * t ^ β') :
    β' ≤ m := by
  haveI := h.finite_test
  obtain ⟨F, hF, _, hσF⟩ := h.test_carrier
  obtain ⟨R, hFR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Z k m)).mp hF.isBounded
  have hσR : σ (Metric.closedBall 0 R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hFR) hσF
  obtain ⟨c_low, hc_low, hlow⟩ := gE_lower A R
  have hσ_pos : 0 < σ.real univ := by
    rw [Measure.real_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top σ univ)
    intro h0
    exact h.test_ne_zero (Measure.measure_univ_eq_zero.mp h0)
  set c_pos : ℝ := c_low * σ.real univ ^ 2
  have hc_pos : 0 < c_pos := by positivity
  by_contra hlt
  push_neg at hlt
  have hdiff : 0 < β' - m := sub_pos.mpr hlt
  have hle_all : ∀ t : ℝ, 0 < t → t ≤ 1 → c_pos ≤ C' * t ^ (β' - m) := by
    intro t ht ht1
    have h1 := hlow σ hσR t ht ht1
    have h2 := hβ' t ht ht1
    have h3 : c_pos * t ^ (m : ℝ) ≤ C' * t ^ β' := by
      have : c_pos * t ^ (m : ℝ) = c_low * t ^ (m : ℝ) * σ.real univ ^ 2 := by
        dsimp only [c_pos]; ring
      linarith
    have htm : 0 < t ^ (m : ℝ) := Real.rpow_pos_of_pos ht _
    have hdiv := div_le_div_of_nonneg_right h3 htm.le
    rw [mul_div_cancel_right₀ _ htm.ne', mul_div_assoc, ← Real.rpow_sub ht] at hdiv
    exact hdiv
  by_cases hC' : C' ≤ 0
  · have h1 := hle_all 1 zero_lt_one le_rfl
    rw [Real.one_rpow, mul_one] at h1
    linarith
  · push_neg at hC'
    set u : ℝ := min 1 (c_pos / (2 * C'))
    have hu_pos : 0 < u := lt_min zero_lt_one (by positivity)
    have hu_le1 : u ≤ 1 := min_le_left _ _
    have hu_le2 : u ≤ c_pos / (2 * C') := min_le_right _ _
    set t : ℝ := u ^ ((β' - m)⁻¹)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hu_pos _
    have ht_le1 : t ≤ 1 := Real.rpow_le_one hu_pos.le hu_le1 (by positivity)
    have htu : t ^ (β' - m) = u := by
      dsimp only [t]
      rw [← Real.rpow_mul hu_pos.le, inv_mul_cancel₀ hdiff.ne', Real.rpow_one]
    have h1 := hle_all t ht_pos ht_le1
    rw [htu] at h1
    have h2 : C' * u ≤ c_pos / 2 := by
      calc C' * u ≤ C' * (c_pos / (2 * C')) := mul_le_mul_of_nonneg_left hu_le2 hC'.le
        _ = c_pos / 2 := by have : C' ≠ 0 := hC'.ne'; field_simp
    linarith

/-- The projected test has lower correlation dimension at least `d + 2s - 2(k+m)`, up to `5ε`. -/
theorem corr_lower (hk : 1 ≤ k) (hm : 1 ≤ m) {K : Set (Z k m)} {μ σ : Measure (Z k m)} {A : Mat k m}
    {s d p ε C : ℝ} {j₀ : ℕ} (hε : 0 < ε) (hd : (m : ℝ) < d)
    (h : OneMatrix K μ σ A s d p ε C j₀) :
    ∃ C' : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      gE t (σ.map (PA A)) (σ.map (PA A)) ≤ C' * t ^ (d + 2 * s - 2 * (k + m) - 5 * ε) := by
  haveI := h.finite_test
  haveI : IsFiniteMeasure (σ.map (PA A)) := isFiniteMeasure_map_PA A σ
  let ν := σ.map (PA A)
  let B : Set ℝ := {β : ℝ | 0 ≤ β ∧ β ≤ m ∧
    ∃ Cβ : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → gE t ν ν ≤ Cβ * t ^ β}
  have h0B : (0 : ℝ) ∈ B := by
    refine ⟨le_rfl, Nat.cast_nonneg m, ν.real univ ^ 2, fun t _ _ ↦ ?_⟩
    rw [Real.rpow_zero, mul_one]
    exact gE_le_mass_sq t ν
  have hB_ne : B.Nonempty := ⟨0, h0B⟩
  have hB_bdd : BddAbove B := ⟨(m : ℝ), fun β hβ ↦ hβ.2.1⟩
  set βstar : ℝ := sSup B
  have hβstar_nonneg : 0 ≤ βstar := le_csSup hB_bdd h0B
  have hstep : ∀ β ∈ B, (d + β) / 2 + s - (k + m) - 2 * ε ≤ βstar := by
    intro β hβ
    obtain ⟨hβ0, hβm, Cβ, hCβ⟩ := hβ
    obtain ⟨C', hC'⟩ := bootstrap_step hk hm hε hd h hβ0 hβm hCβ
    have hle_m : (d + β) / 2 + s - (k + m) - 2 * ε ≤ m := exp_le_m h hC'
    by_cases hnonneg : 0 ≤ (d + β) / 2 + s - (k + m) - 2 * ε
    · exact le_csSup hB_bdd ⟨hnonneg, hle_m, C', hC'⟩
    · linarith
  have hβ_ub : ∀ β ∈ B, β ≤ 2 * βstar - d - 2 * s + 2 * (k + m) + 4 * ε := by
    intro β hβ
    linarith [hstep β hβ]
  have hβstar_le : βstar ≤ 2 * βstar - d - 2 * s + 2 * (k + m) + 4 * ε :=
    csSup_le hB_ne hβ_ub
  have he₀_lt : d + 2 * s - 2 * (k + m) - 5 * ε < βstar := by linarith
  obtain ⟨β, hβB, hltβ⟩ := exists_lt_of_lt_csSup hB_ne he₀_lt
  obtain ⟨_, _, Cβ, hCβ⟩ := hβB
  have hCβ_nonneg : 0 ≤ Cβ := by
    have h1 := hCβ 1 zero_lt_one le_rfl
    rw [Real.one_rpow, mul_one] at h1
    exact (gE_nonneg 1 ν ν).trans h1
  refine ⟨Cβ, fun t ht ht1 ↦ ?_⟩
  exact (hCβ t ht ht1).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 hltβ.le) hCβ_nonneg)

end KPlane
