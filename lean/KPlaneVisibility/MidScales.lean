-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LowPassTail
public import KPlaneVisibility.CorrLower

/-!
# Section 6: removal of the high frequencies

At infinitely many scales `r` a large part `η` of the projected test sees a small low pass at a coarser scale and a large mollified source at scale `r`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-! ### Basic dyadic and real-analytic helpers -/

private lemma inv_two_pow_pos (i : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity

private lemma inv_two_pow_le_one (i : ℕ) : (2 : ℝ)⁻¹ ^ i ≤ 1 :=
  pow_le_one₀ (by positivity) (by norm_num)

private lemma inv_two_pow_rpow (i : ℕ) (a : ℝ) :
    ((2 : ℝ)⁻¹ ^ i) ^ a = (2 : ℝ) ^ (-(i : ℝ) * a) := by
  have h : (2 : ℝ)⁻¹ ^ i = (2 : ℝ) ^ (-(i : ℝ)) := by
    rw [inv_pow, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [h, ← Real.rpow_mul (by positivity)]

private lemma rpow_le_rpow_of_inv_two_pow (i : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ((2 : ℝ)⁻¹ ^ i) ^ b ≤ ((2 : ℝ)⁻¹ ^ i) ^ a :=
  Real.rpow_le_rpow_of_exponent_ge (inv_two_pow_pos i) (inv_two_pow_le_one i) hab

private lemma inv_two_pow_rpow_eq_pow (i : ℕ) (a : ℝ) :
    ((2 : ℝ)⁻¹ ^ i) ^ a = ((2 : ℝ) ^ (-a)) ^ i := by
  rw [inv_two_pow_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (-a)) i,
      ← Real.rpow_mul (by positivity)]
  congr 1; ring

private lemma summable_inv_two_rpow {α : ℝ} (hα : 0 < α) :
    Summable (fun i : ℕ ↦ ((2 : ℝ)⁻¹ ^ i) ^ α) := by
  simp_rw [inv_two_pow_rpow_eq_pow]
  exact summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

private lemma pow_add_one_le_const_mul_two_pow (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ((i : ℝ) + 1) ^ n ≤ C * (2 : ℝ) ^ ((i : ℝ) * δ) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, fun i ↦ ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    set a : ℝ := δ * Real.log 2 / n with ha_def
    have ha : 0 < a := by positivity
    refine ⟨(a ^ n)⁻¹ * Real.exp (δ * Real.log 2), by positivity, fun i ↦ ?_⟩
    have hx_nonneg : 0 ≤ a * ((i : ℝ) + 1) := by positivity
    have hexp : a * ((i : ℝ) + 1) ≤ Real.exp (a * ((i : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp (a * ((i : ℝ) + 1))]
    have hpow : (a * ((i : ℝ) + 1)) ^ n ≤ Real.exp ((n : ℝ) * (a * ((i : ℝ) + 1))) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ hx_nonneg hexp n
    have hna : (n : ℝ) * (a * ((i : ℝ) + 1)) = δ * Real.log 2 + Real.log 2 * ((i : ℝ) * δ) := by
      rw [ha_def]; field_simp; ring
    rw [mul_pow, hna, Real.exp_add, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hpow
    have han : 0 < a ^ n := pow_pos ha n
    calc ((i : ℝ) + 1) ^ n = (a ^ n)⁻¹ * (a ^ n * ((i : ℝ) + 1) ^ n) := by field_simp
      _ ≤ (a ^ n)⁻¹ * (Real.exp (δ * Real.log 2) * (2 : ℝ) ^ ((i : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr han.le)
      _ = (a ^ n)⁻¹ * Real.exp (δ * Real.log 2) * (2 : ℝ) ^ ((i : ℝ) * δ) := by ring

private lemma gaussian_tail_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
      ((i : ℝ) + 1) ^ (m : ℝ) * Real.exp (-((i : ℝ) + 1) ^ 2 / 2) ≤
        C * ((2 : ℝ)⁻¹ ^ i) ^ (m : ℝ) := by
  set B : ℝ := (m : ℝ) * (1 + Real.log 2)
  refine ⟨Real.exp (B ^ 2 / 2), Real.exp_pos _, fun i ↦ ?_⟩
  set x : ℝ := (i : ℝ) + 1
  have hx0 : 0 ≤ x := by positivity
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hxm : x ^ (m : ℝ) ≤ Real.exp ((m : ℝ) * x) := by
    rw [Real.rpow_natCast, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hx0 (by linarith [Real.add_one_le_exp x]) m
  have hrpow : ((2 : ℝ)⁻¹ ^ i) ^ (m : ℝ) = Real.exp (-(Real.log 2 * ((i : ℝ) * (m : ℝ)))) := by
    rw [inv_two_pow_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hrpow]
  have h1 : x ^ (m : ℝ) * Real.exp (-x ^ 2 / 2) ≤ Real.exp ((m : ℝ) * x + (-x ^ 2 / 2)) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right hxm (Real.exp_pos _).le
  refine h1.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have him : Real.log 2 * ((i : ℝ) * (m : ℝ)) ≤ (m : ℝ) * Real.log 2 * x := by
    have hi : (i : ℝ) ≤ x := by simp [x]
    nlinarith [mul_nonneg (Nat.cast_nonneg m) hlog2]
  have hBx : (m : ℝ) * x + (m : ℝ) * Real.log 2 * x = B * x := by simp [B]; ring
  nlinarith [sq_nonneg (x - B)]

/-! ### Measure, projection, and dyadic cube helpers -/

private lemma isFiniteMeasure_of_le {X : Type*} [MeasurableSpace X]
    {η ν : Measure X} [IsFiniteMeasure ν] (h : η ≤ ν) : IsFiniteMeasure η :=
  ⟨lt_of_le_of_lt (h univ) (measure_lt_top ν univ)⟩

private lemma isFiniteMeasure_map_of_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y}
    (hf : Measurable f) : IsFiniteMeasure (μ.map f) := by
  constructor
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
  exact measure_lt_top μ univ

private lemma integral_le_of_measure_le {X : Type*} [MeasurableSpace X]
    {η ν : Measure X} (hη : η ≤ ν) {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f ν) :
    ∫ x, f x ∂η ≤ ∫ x, f x ∂ν := by
  have hf_int_η : Integrable f η := hf_int.mono_measure hη
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf_nn),
      ofReal_integral_eq_lintegral_ofReal hf_int_η (Eventually.of_forall hf_nn),
      ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)]
  exact lintegral_mono' hη le_rfl

private lemma measure_inter_eq_of_compl_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} (ht : μ tᶜ = 0) : μ (s ∩ t) = μ s := by
  apply le_antisymm (measure_mono Set.inter_subset_left)
  calc μ s ≤ μ (s ∩ t ∪ tᶜ) := measure_mono fun x hx ↦ by
        by_cases hxt : x ∈ t
        · exact Or.inl ⟨hx, hxt⟩
        · exact Or.inr hxt
    _ ≤ μ (s ∩ t) + μ tᶜ := measure_union_le _ _
    _ = μ (s ∩ t) := by rw [ht, add_zero]

private lemma measure_finset_sum_apply {X : Type*} [MeasurableSpace X] {ι : Type*}
    (S : Finset ι) (α : ι → Measure X) (s : Set X) :
    (∑ q ∈ S, α q) s = ∑ q ∈ S, α q s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

private lemma measure_real_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X) :
    0 ≤ μ.real s := by
  rw [Measure.real_def]
  exact ENNReal.toReal_nonneg

private lemma measure_real_le_of_le {X : Type*} [MeasurableSpace X] {η ν : Measure X}
    [IsFiniteMeasure ν] (h : η ≤ ν) (s : Set X) : η.real s ≤ ν.real s := by
  rw [Measure.real_def, Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top ν s) (h s)

private lemma integrable_finset_sum_aux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ q ∈ S, Integrable (f q) μ) :
    Integrable (fun x ↦ ∑ q ∈ S, f q x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq))

private lemma integral_finset_sum_aux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ q ∈ S, Integrable (f q) μ) :
    ∫ x, ∑ q ∈ S, f q x ∂μ = ∑ q ∈ S, ∫ x, f q x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a S))
        (integrable_finset_sum_aux S fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)),
      ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)]

private noncomputable def PA_clm (A : Mat k m) : Z k m →L[ℝ] E m :=
  ContinuousLinearMap.snd ℝ (E k) (E m) -
    (Matrix.toEuclideanLin A).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (E k) (E m))

private lemma PA_clm_apply (A : Mat k m) (z : Z k m) : PA_clm A z = PA A z := by
  simp [PA_clm, PA]

private lemma continuous_PA (A : Mat k m) : Continuous (PA A) := by
  have h : PA A = (PA_clm A : Z k m → E m) := funext fun z ↦ (PA_clm_apply A z).symm
  rw [h]
  exact (PA_clm A).continuous

private lemma measurable_PA (A : Mat k m) : Measurable (PA A) :=
  (continuous_PA A).measurable

private lemma dist_PA_le (A : Mat k m) (z w : Z k m) :
    ‖PA A z - PA A w‖ ≤ ‖PA_clm A‖ * ‖z - w‖ := by
  rw [← PA_clm_apply, ← PA_clm_apply, ← map_sub]
  exact (PA_clm A).le_opNorm (z - w)

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have hs : Int.floor ⁻¹' s = ⋃ n ∈ s, Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro hx
      exact ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩
    · rintro ⟨n, hn, h1, h2⟩
      rwa [Int.floor_eq_iff.mpr ⟨h1, h2⟩]
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) (fun _ _ ↦ measurableSet_Ico)

private lemma measurable_cell (j : ℕ) : Measurable (cell (k := k) (m := m) j) := by
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_lambda fun i ↦ ?_
    exact measurable_int_floor.comp
      ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).comp
        continuous_fst)).measurable)
  · refine measurable_pi_lambda fun i ↦ ?_
    exact measurable_int_floor.comp
      ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp
        continuous_snd)).measurable)

private lemma measurableSet_cube (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube (k := k) (m := m) j q) :=
  (measurable_cell j) (MeasurableSet.singleton q)

private lemma measurableSet_heavy (μ : Measure (Z k m)) (j : ℕ) (p : ℝ) :
    MeasurableSet (heavy μ j p) := by
  have h : heavy μ j p = cell j ⁻¹' {q | (2 : ℝ) ^ (-(j : ℝ) * p) ≤ μ.real (cube j q)} := rfl
  rw [h]
  exact (measurable_cell j) (Set.to_countable _).measurableSet

private lemma cube_disjoint (j : ℕ) :
    Pairwise (fun q₁ q₂ ↦ Disjoint (cube (k := k) (m := m) j q₁) (cube j q₂)) := by
  intro q₁ q₂ hne
  rw [Set.disjoint_left]
  intro z h1 h2
  exact hne (h1.symm.trans h2)

private lemma cube_subset_closedBall {j : ℕ} {q : (Fin k → ℤ) × (Fin m → ℤ)}
    {z₀ : Z k m} (hz₀ : z₀ ∈ cube j q) :
    cube j q ⊆ Metric.closedBall z₀ (√((k + m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hcoord : ∀ (u v : ℝ), ⌊(2 : ℝ) ^ j * u⌋ = ⌊(2 : ℝ) ^ j * v⌋ →
      |u - v| ≤ (2 : ℝ)⁻¹ ^ j := by
    intro u v heq
    have h1 : ((⌊(2 : ℝ) ^ j * u⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ j * u := Int.floor_le _
    have h2 : (2 : ℝ) ^ j * u < (⌊(2 : ℝ) ^ j * u⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : ((⌊(2 : ℝ) ^ j * v⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ j * v := Int.floor_le _
    have h4 : (2 : ℝ) ^ j * v < (⌊(2 : ℝ) ^ j * v⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [heq] at h1 h2
    have habs : |(2 : ℝ) ^ j * (u - v)| ≤ 1 := by
      rw [mul_sub, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos h2pos] at habs
    rw [inv_pow]
    calc |u - v| = ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j * |u - v|) := by field_simp
      _ ≤ ((2 : ℝ) ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = ((2 : ℝ) ^ j)⁻¹ := mul_one _
  refine max_le ?_ ?_
  · rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin k, ‖(z.1 - z₀.1) i‖ ^ 2 ≤
        ((k + m : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ j) ^ 2 := by
      calc ∑ i : Fin k, ‖(z.1 - z₀.1) i‖ ^ 2
          ≤ ∑ _i : Fin k, ((2 : ℝ)⁻¹ ^ j) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hi : ⌊(2 : ℝ) ^ j * z.1 i⌋ = ⌊(2 : ℝ) ^ j * z₀.1 i⌋ := by
              have := congr_fun (congr_arg Prod.fst (hz.trans hz₀.symm)) i
              simpa [cell] using this
            have hc := hcoord (z.1 i) (z₀.1 i) hi
            rw [Real.norm_eq_abs]
            have hsub : (z.1 - z₀.1) i = z.1 i - z₀.1 i := rfl
            rw [hsub]
            exact sq_le_sq' (by linarith [abs_nonneg (z.1 i - z₀.1 i)]) hc
        _ = (k : ℝ) * ((2 : ℝ)⁻¹ ^ j) ^ 2 := by simp
        _ ≤ ((k + m : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ j) ^ 2 := by
            push_cast; nlinarith [sq_nonneg ((2 : ℝ)⁻¹ ^ j)]
    calc √(∑ i : Fin k, ‖(z.1 - z₀.1) i‖ ^ 2)
        ≤ √(((k + m : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ j) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √((k + m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (inv_two_pow_pos j).le]
  · rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin m, ‖(z.2 - z₀.2) i‖ ^ 2 ≤
        ((k + m : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ j) ^ 2 := by
      calc ∑ i : Fin m, ‖(z.2 - z₀.2) i‖ ^ 2
          ≤ ∑ _i : Fin m, ((2 : ℝ)⁻¹ ^ j) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hi : ⌊(2 : ℝ) ^ j * z.2 i⌋ = ⌊(2 : ℝ) ^ j * z₀.2 i⌋ := by
              have := congr_fun (congr_arg Prod.snd (hz.trans hz₀.symm)) i
              simpa [cell] using this
            have hc := hcoord (z.2 i) (z₀.2 i) hi
            rw [Real.norm_eq_abs]
            have hsub : (z.2 - z₀.2) i = z.2 i - z₀.2 i := rfl
            rw [hsub]
            exact sq_le_sq' (by linarith [abs_nonneg (z.2 i - z₀.2 i)]) hc
        _ = (m : ℝ) * ((2 : ℝ)⁻¹ ^ j) ^ 2 := by simp
        _ ≤ ((k + m : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ j) ^ 2 := by
            push_cast; nlinarith [sq_nonneg ((2 : ℝ)⁻¹ ^ j)]
    calc √(∑ i : Fin m, ‖(z.2 - z₀.2) i‖ ^ 2)
        ≤ √(((k + m : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ j) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √((k + m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (inv_two_pow_pos j).le]

private lemma finite_cell_image_of_isCompact {K : Set (Z k m)} (hK : IsCompact K) (j : ℕ) :
    (cell (k := k) (m := m) j '' K).Finite := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Z k m)
  set M : ℝ := (2 : ℝ) ^ j * max R 0
  have hfin1 : (Set.univ.pi fun _ : Fin k ↦ Set.Icc ⌊-M⌋ ⌊M⌋).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  have hfin2 : (Set.univ.pi fun _ : Fin m ↦ Set.Icc ⌊-M⌋ ⌊M⌋).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine (hfin1.prod hfin2).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hzn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hzn' : ‖z‖ ≤ max R 0 := hzn.trans (le_max_left _ _)
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
  constructor
  · intro i _
    have hi : |z.1 i| ≤ max R 0 := by
      calc |z.1 i| = ‖z.1 i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z.1‖ := PiLp.norm_apply_le z.1 i
        _ ≤ ‖z‖ := le_max_left _ _
        _ ≤ max R 0 := hzn'
    have h1 : -M ≤ (2 : ℝ) ^ j * z.1 i := by
      have := (abs_le.mp hi).1; nlinarith
    have h2 : (2 : ℝ) ^ j * z.1 i ≤ M := by
      have := (abs_le.mp hi).2; nlinarith
    exact ⟨Int.floor_mono h1, Int.floor_mono h2⟩
  · intro i _
    have hi : |z.2 i| ≤ max R 0 := by
      calc |z.2 i| = ‖z.2 i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z.2‖ := PiLp.norm_apply_le z.2 i
        _ ≤ ‖z‖ := le_max_right _ _
        _ ≤ max R 0 := hzn'
    have h1 : -M ≤ (2 : ℝ) ^ j * z.2 i := by
      have := (abs_le.mp hi).1; nlinarith
    have h2 : (2 : ℝ) ^ j * z.2 i ≤ M := by
      have := (abs_le.mp hi).2; nlinarith
    exact ⟨Int.floor_mono h1, Int.floor_mono h2⟩

/-! ### Basic properties of `gE`, `J`, `cutoff`, and `bump` -/

private lemma gE_nonneg {t : ℝ} (α β : Measure (E m)) : 0 ≤ gE t α β :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma J_nonneg {t : ℝ} (ht : 0 < t) (α β : Measure (E m)) : 0 ≤ J t α β :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (gE_nonneg α β)

private lemma integrable_gauss_inner {t : ℝ} (β : Measure (E m)) [IsFiniteMeasure β] (x : E m) :
    Integrable (fun y : E m ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) β := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · exact (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))

private lemma integrable_gauss_outer {t : ℝ} (α β : Measure (E m))
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    Integrable (fun x : E m ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β) α := by
  have hcont : Continuous (fun p : E m × E m ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))) :=
    Real.continuous_exp.comp
      ((((continuous_fst.sub continuous_snd).norm.pow 2).neg).div_const _)
  refine (integrable_const (β.real univ)).mono'
    (hcont.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  calc ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β
      ≤ ∫ _y, (1 : ℝ) ∂β :=
        integral_mono (integrable_gauss_inner β x) (integrable_const 1) fun y ↦
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
    _ = β.real univ := by simp

private lemma gE_le_mul_mass {t : ℝ} (α β : Measure (E m))
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    gE t α β ≤ α.real univ * β.real univ := by
  calc gE t α β
      ≤ ∫ _x, β.real univ ∂α := by
        refine integral_mono (integrable_gauss_outer α β) (integrable_const _) fun x ↦ ?_
        calc ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β
            ≤ ∫ _y, (1 : ℝ) ∂β :=
              integral_mono (integrable_gauss_inner β x) (integrable_const 1) fun y ↦
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          _ = β.real univ := by simp
    _ = α.real univ * β.real univ := by simp

private lemma gE_mono_self {t : ℝ} {η ν : Measure (E m)} [IsFiniteMeasure ν] (hη : η ≤ ν) :
    gE t η η ≤ gE t ν ν := by
  haveI : IsFiniteMeasure η := isFiniteMeasure_of_le hη
  have h1 : gE t η η ≤ gE t η ν := by
    refine integral_mono (integrable_gauss_outer η η) (integrable_gauss_outer η ν) fun x ↦ ?_
    exact integral_le_of_measure_le hη (fun _ ↦ (Real.exp_pos _).le)
      (integrable_gauss_inner ν x)
  have h2 : gE t η ν ≤ gE t ν ν :=
    integral_le_of_measure_le hη (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (integrable_gauss_outer ν ν)
  exact h1.trans h2

private lemma gE_mono_scale {t r : ℝ} (ht : 0 < t) (htr : t ≤ r)
    (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    gE t α β ≤ gE r α β := by
  refine integral_mono (integrable_gauss_outer α β) (integrable_gauss_outer α β) fun x ↦ ?_
  refine integral_mono (integrable_gauss_inner β x) (integrable_gauss_inner β x) fun y ↦ ?_
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  have h1 : 0 < 2 * t ^ 2 := by positivity
  have h2 : 2 * t ^ 2 ≤ 2 * r ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) h1 h2

private lemma cutoff_nonneg (ξ : E m) : 0 ≤ cutoff ξ :=
  Real.smoothTransition.nonneg _

private lemma cutoff_le_one (ξ : E m) : cutoff ξ ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma cutoff_eq_one {ξ : E m} (hξ : ‖ξ‖ ≤ 1) : cutoff ξ = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg ξ])

private lemma cutoff_eq_zero {ξ : E m} (hξ : √2 ≤ ‖ξ‖) : cutoff ξ = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2])

private lemma continuous_cutoff : Continuous (cutoff (m := m)) :=
  (Real.smoothTransition.contDiff (n := 0)).continuous.comp
    (continuous_const.sub (continuous_norm.pow 2))

private lemma hasCompactSupport_cutoff : HasCompactSupport (cutoff (m := m)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E m) √2) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push_neg at hlt
  exact hξ (cutoff_eq_zero hlt.le)

private lemma integral_cutoff_pos (m : ℕ) : 0 < ∫ ξ : E m, cutoff ξ := by
  have hint : Integrable (cutoff (m := m)) :=
    continuous_cutoff.integrable_of_hasCompactSupport hasCompactSupport_cutoff
  have hball_int : Integrable (Set.indicator (Metric.closedBall (0 : E m) 1) (fun _ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hle : (volume : Measure (E m)).real (Metric.closedBall (0 : E m) 1) ≤ ∫ ξ : E m, cutoff ξ := by
    have h1 : ∫ ξ : E m, Set.indicator (Metric.closedBall (0 : E m) 1) (fun _ ↦ (1 : ℝ)) ξ =
        (volume : Measure (E m)).real (Metric.closedBall (0 : E m) 1) := by
      rw [integral_indicator_const (1 : ℝ) measurableSet_closedBall, smul_eq_mul, mul_one]
    rw [← h1]
    refine integral_mono hball_int hint fun ξ ↦ ?_
    by_cases hξ : ξ ∈ Metric.closedBall (0 : E m) 1
    · rw [Set.indicator_of_mem hξ, cutoff_eq_one (by simpa [Metric.mem_closedBall] using hξ)]
    · rw [Set.indicator_of_notMem hξ]
      exact cutoff_nonneg ξ
  have hpos : 0 < (volume : Measure (E m)).real (Metric.closedBall (0 : E m) 1) := by
    rw [Measure.real_def]
    refine ENNReal.toReal_pos ?_ measure_closedBall_lt_top.ne
    have hopen : 0 < (volume : Measure (E m)) (Metric.ball (0 : E m) 1) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
    exact ne_of_gt (lt_of_lt_of_le hopen (measure_mono Metric.ball_subset_closedBall))
  exact lt_of_lt_of_le hpos hle

private lemma bump_nonneg {r : ℝ} (hr : 0 < r) (y : E m) : 0 ≤ bump r y :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (cutoff_nonneg _)) (integral_cutoff_pos m).le

private lemma bump_le {r : ℝ} (hr : 0 < r) (y : E m) :
    bump r y ≤ r ^ (-(m : ℝ)) / ∫ ξ : E m, cutoff ξ := by
  unfold bump
  gcongr
  · exact (integral_cutoff_pos m).le
  · exact mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) (cutoff_le_one _)

private lemma bump_eq_of_norm_le {r : ℝ} (hr : 0 < r) {y : E m} (hy : ‖y‖ ≤ r) :
    bump r y = r ^ (-(m : ℝ)) / ∫ ξ : E m, cutoff ξ := by
  unfold bump
  have h1 : ‖r⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc r⁻¹ * ‖y‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  rw [cutoff_eq_one h1, mul_one]

private lemma bump_eq_zero_of_norm_ge {r : ℝ} (hr : 0 < r) {y : E m} (hy : √2 * r ≤ ‖y‖) :
    bump r y = 0 := by
  unfold bump
  have h1 : √2 ≤ ‖r⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc √2 = r⁻¹ * (√2 * r) := by field_simp
      _ ≤ r⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hr.le)
  rw [cutoff_eq_zero h1, mul_zero, zero_div]

private lemma continuous_bump {r : ℝ} : Continuous (bump (m := m) r) := by
  unfold bump
  refine Continuous.div_const ?_ _
  refine Continuous.mul continuous_const ?_
  exact continuous_cutoff.comp (continuous_const_smul r⁻¹)

private lemma hasCompactSupport_bump {r : ℝ} (hr : 0 < r) : HasCompactSupport (bump (m := m) r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E m) (√2 * r)) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push_neg at hlt
  exact hy (bump_eq_zero_of_norm_ge hr hlt.le)

/-! ### Step (1): Correlation dimension lower bound -/

private lemma step1_corr_bound (hk : 1 ≤ k) (hm : 1 ≤ m) {K : Set (Z k m)}
    {μ σ : Measure (Z k m)} {A : Mat k m} {s d p δ C : ℝ} {j₀ : ℕ}
    (hδ : 0 < δ) (hd : (m : ℝ) < d) (h : OneMatrix K μ σ A s d p δ C j₀) :
    let b₀ := d + 2 * s - 2 * (k + m) - 5 * δ
    let β := max 0 b₀
    0 ≤ β ∧ β ≤ m ∧ ∃ Cβ : ℝ, 0 < Cβ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      gE t (σ.map (PA A)) (σ.map (PA A)) ≤ Cβ * t ^ β := by
  intro b₀ β
  haveI := h.finite_test
  haveI : IsFiniteMeasure (σ.map (PA A)) := isFiniteMeasure_map_of_measurable σ (measurable_PA A)
  obtain ⟨C', hC'⟩ := corr_lower hk hm hδ hd h
  obtain ⟨F, hF, _, hσF⟩ := h.test_carrier
  obtain ⟨RF, hRF⟩ := hF.isBounded.subset_closedBall (0 : Z k m)
  have hσ_ball : σ (Metric.closedBall 0 RF)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hRF) hσF
  obtain ⟨c_low, hc_low, hgE_low⟩ := gE_lower A RF
  have hσ_pos : 0 < σ.real univ := by
    rw [Measure.real_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top σ univ)
    intro h0
    exact h.test_ne_zero (Measure.measure_univ_eq_zero.mp h0)
  have hb₀_le : b₀ ≤ m := by
    by_contra hlt
    push_neg at hlt
    set a : ℝ := c_low * σ.real univ ^ 2
    have ha : 0 < a := by positivity
    by_cases hC'0 : C' ≤ 0
    · have hlow1 := hgE_low σ hσ_ball 1 zero_lt_one le_rfl
      have hup1 := hC' 1 zero_lt_one le_rfl
      simp only [Real.one_rpow, mul_one] at hlow1 hup1
      linarith
    · push_neg at hC'0
      set M' : ℝ := a / (2 * C')
      have hM' : 0 < M' := by positivity
      set t : ℝ := min 1 (M' ^ ((b₀ - (m : ℝ))⁻¹))
      have ht_pos : 0 < t := lt_min zero_lt_one (Real.rpow_pos_of_pos hM' _)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have hlow := hgE_low σ hσ_ball t ht_pos ht_le1
      have hup := hC' t ht_pos ht_le1
      have htm_pos : 0 < t ^ (m : ℝ) := Real.rpow_pos_of_pos ht_pos _
      have ha_le : a ≤ C' * t ^ (b₀ - (m : ℝ)) := by
        have hcomb : a * t ^ (m : ℝ) ≤ C' * t ^ b₀ := by
          calc a * t ^ (m : ℝ) = c_low * t ^ (m : ℝ) * σ.real univ ^ 2 := by ring
            _ ≤ gE t (σ.map (PA A)) (σ.map (PA A)) := hlow
            _ ≤ C' * t ^ b₀ := hup
        have hsplit : t ^ b₀ = t ^ (b₀ - (m : ℝ)) * t ^ (m : ℝ) := by
          rw [← Real.rpow_add ht_pos]; congr 1; ring
        rw [hsplit] at hcomb
        nlinarith
      have ht_pow : t ^ (b₀ - (m : ℝ)) ≤ M' := by
        have h1 : t ≤ M' ^ ((b₀ - (m : ℝ))⁻¹) := min_le_right _ _
        have h2 : t ^ (b₀ - (m : ℝ)) ≤ (M' ^ ((b₀ - (m : ℝ))⁻¹)) ^ (b₀ - (m : ℝ)) :=
          Real.rpow_le_rpow ht_pos.le h1 (by linarith)
        rw [← Real.rpow_mul hM'.le, inv_mul_cancel₀ (by linarith), Real.rpow_one] at h2
        exact h2
      have hcontra : C' * t ^ (b₀ - (m : ℝ)) ≤ a / 2 := by
        calc C' * t ^ (b₀ - (m : ℝ)) ≤ C' * M' := mul_le_mul_of_nonneg_left ht_pow hC'0.le
          _ = a / 2 := by simp only [M']; field_simp
      linarith
  refine ⟨le_max_left _ _, max_le (Nat.cast_nonneg m) hb₀_le, ?_⟩
  set ν := σ.map (PA A)
  refine ⟨max (max C' (ν.real univ * ν.real univ)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun t ht ht1 ↦ ?_⟩
  by_cases hb0 : 0 ≤ b₀
  · have hβ_eq : β = b₀ := max_eq_right hb0
    rw [hβ_eq]
    calc gE t ν ν ≤ C' * t ^ b₀ := hC' t ht ht1
      _ ≤ max (max C' (ν.real univ * ν.real univ)) 1 * t ^ b₀ :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
            (Real.rpow_nonneg ht.le _)
  · push_neg at hb0
    have hβ_eq : β = 0 := max_eq_left hb0.le
    rw [hβ_eq, Real.rpow_zero, mul_one]
    calc gE t ν ν ≤ ν.real univ * ν.real univ := gE_le_mul_mass ν ν
      _ ≤ max (max C' (ν.real univ * ν.real univ)) 1 :=
          (le_max_right _ _).trans (le_max_left _ _)

/-! ### Step (2): Pairing bound and convergence to zero -/

private lemma step2_pairing_bound (hk : 1 ≤ k) (hm : 1 ≤ m) {K : Set (Z k m)}
    {μ σ : Measure (Z k m)} {A : Mat k m} {s d p δ C : ℝ} {j₀ : ℕ}
    (hδ : 0 < δ) (hd : (m : ℝ) < d) (h : OneMatrix K μ σ A s d p δ C j₀)
    {β Cβ : ℝ} (hβ0 : 0 ≤ β) (hβm : β ≤ m)
    (hβ : ∀ t : ℝ, 0 < t → t ≤ 1 → gE t (σ.map (PA A)) (σ.map (PA A)) ≤ Cβ * t ^ β) :
    ∃ C_J : ℝ, 0 < C_J ∧ ∀ i : ℕ,
      J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (σ.map (PA A)) ≤
        C_J * ((2 : ℝ)⁻¹ ^ i) ^ ((d + β - 2 * m) / 2 - δ) := by
  haveI := h.finite_source
  haveI := h.finite_test
  obtain ⟨F, hF, hFs, hσF⟩ := h.test_carrier
  obtain ⟨C_J, hCJ⟩ := pairing_bound hk hm h.compact h.source_carrier hd h.dim_le h.source_frost
    le_rfl h.source_good hF hFs hσF hβ0 hβm hβ hδ
  refine ⟨max C_J 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun i ↦ ?_⟩
  have hi := hCJ i
  rw [← inv_two_pow_rpow] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (inv_two_pow_pos i).le _))

private lemma step2_pairing_tendsto {α ν : Measure (E m)} {C_J a : ℝ} (ha : 0 < a)
    (hJ : ∀ i : ℕ, J ((2 : ℝ)⁻¹ ^ i) α ν ≤ C_J * ((2 : ℝ)⁻¹ ^ i) ^ a) :
    Tendsto (fun i : ℕ ↦ J ((2 : ℝ)⁻¹ ^ i) α ν) atTop (𝓝 0) := by
  refine squeeze_zero (fun i ↦ J_nonneg (inv_two_pow_pos i) α ν) hJ ?_
  have hgeom : Tendsto (fun i : ℕ ↦ ((2 : ℝ) ^ (-a)) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hmul := hgeom.const_mul C_J
  rw [mul_zero] at hmul
  simpa only [inv_two_pow_rpow_eq_pow] using hmul

/-! ### Step (3): Spectral energy of the full projected source and summability -/

private lemma charFun_finset_sum {ι : Type*} (S : Finset ι) (α : ι → Measure (E m))
    (hα : ∀ q ∈ S, IsFiniteMeasure (α q)) (ξ : E m) :
    charFun (∑ q ∈ S, α q) ξ = ∑ q ∈ S, charFun (α q) ξ := by
  classical
  have hcont_inner : Continuous (fun x : E m ↦ inner ℝ x ξ) :=
    continuous_id.inner (continuous_const : Continuous (fun _ : E m ↦ ξ))
  have hcont_mul : Continuous (fun x : E m ↦ (inner ℝ x ξ : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hcont_inner).mul
      (continuous_const : Continuous (fun _ : E m ↦ Complex.I))
  have hcont : Continuous (fun x : E m ↦ Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp hcont_mul
  have hint : ∀ (μ : Measure (E m)) [IsFiniteMeasure μ],
      Integrable (fun x : E m ↦ Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)) μ := fun μ _ ↦ by
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_exp]
    simp
  induction S using Finset.induction_on with
  | empty => simp [charFun_zero_measure]
  | insert a S ha ih =>
    haveI : IsFiniteMeasure (α a) := hα a (Finset.mem_insert_self a S)
    haveI : IsFiniteMeasure (∑ q ∈ S, α q) := by
      constructor
      rw [measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun q hq ↦
        (hα q (Finset.mem_insert_of_mem hq)).measure_univ_lt_top
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ← ih fun q hq ↦ hα q (Finset.mem_insert_of_mem hq),
        charFun_apply, charFun_apply, charFun_apply]
    exact integral_add_measure (hint (α a)) (hint (∑ q ∈ S, α q))

private lemma integrable_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : E m ↦ Real.exp (-b * ‖ξ‖ ^ 2)) := by
  have hcont_mul : Continuous (fun ξ : E m ↦ -b * ‖ξ‖ ^ 2) :=
    (continuous_const : Continuous (fun _ : E m ↦ -b)).mul (continuous_norm.pow 2)
  have hcont : Continuous (fun ξ : E m ↦ Real.exp (-b * ‖ξ‖ ^ 2)) :=
    Real.continuous_exp.comp hcont_mul
  refine ⟨hcont.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr ?_⟩
  have hvol : ∀ R : ℝ, 0 ≤ R →
      (volume : Measure (E m)) (Metric.closedBall (0 : E m) R) ≤ ENNReal.ofReal ((2 * R) ^ m) := by
    intro R hR
    set boxR : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Icc (-R) R
    have hsub : Metric.closedBall (0 : E m) R ⊆
        (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm ⁻¹' boxR := by
      intro ξ hξ i _
      have hξn : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
      have hi : |ξ i| ≤ R := by
        calc |ξ i| = ‖ξ i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
          _ ≤ R := hξn
      change -R ≤ ξ i ∧ ξ i ≤ R
      exact abs_le.mp hi
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
    have hbox_meas : MeasurableSet boxR := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hpre : (volume : Measure (E m)) ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm ⁻¹' boxR) =
        (volume : Measure (Fin m → ℝ)) boxR := by
      rw [← Measure.map_apply hmp.measurable hbox_meas, hmp.map_eq]
    have hbox_vol : (volume : Measure (Fin m → ℝ)) boxR = ENNReal.ofReal ((2 * R) ^ m) := by
      have hpi : (volume : Measure (Fin m → ℝ)) boxR =
          ∏ _ : Fin m, (volume : Measure ℝ) (Set.Icc (-R) R) :=
        Measure.pi_pi (fun _ : Fin m ↦ (volume : Measure ℝ)) (fun _ : Fin m ↦ Set.Icc (-R) R)
      rw [hpi]
      simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact (ENNReal.ofReal_pow (by positivity) m).symm
    calc (volume : Measure (E m)) (Metric.closedBall (0 : E m) R)
        ≤ (volume : Measure (E m)) ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm ⁻¹' boxR) :=
          measure_mono hsub
      _ = ENNReal.ofReal ((2 * R) ^ m) := hpre.trans hbox_vol
  have hpt : ∀ ξ : E m,
      ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)) ≤
        ∑' n : ℕ, Set.indicator (Metric.closedBall (0 : E m) ((n : ℝ) + 1))
          (fun _ ↦ ENNReal.ofReal (Real.exp (-b * (n : ℝ) ^ 2))) ξ := by
    intro ξ
    set n : ℕ := ⌊‖ξ‖⌋₊
    have hmem : ξ ∈ Metric.closedBall (0 : E m) ((n : ℝ) + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Nat.lt_floor_add_one ‖ξ‖).le
    have hle : Real.exp (-b * ‖ξ‖ ^ 2) ≤ Real.exp (-b * (n : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : (n : ℝ) ^ 2 ≤ ‖ξ‖ ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.floor_le (norm_nonneg ξ)) 2
      nlinarith
    calc ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2))
        ≤ ENNReal.ofReal (Real.exp (-b * (n : ℝ) ^ 2)) := ENNReal.ofReal_le_ofReal hle
      _ = Set.indicator (Metric.closedBall (0 : E m) ((n : ℝ) + 1))
            (fun _ ↦ ENNReal.ofReal (Real.exp (-b * (n : ℝ) ^ 2))) ξ := by
          rw [Set.indicator_of_mem hmem]
      _ ≤ ∑' k : ℕ, Set.indicator (Metric.closedBall (0 : E m) ((k : ℝ) + 1))
            (fun _ ↦ ENNReal.ofReal (Real.exp (-b * (k : ℝ) ^ 2))) ξ := by
          let g : ℕ → ENNReal := fun k ↦
            Set.indicator (Metric.closedBall (0 : E m) ((k : ℝ) + 1))
              (fun _ ↦ ENNReal.ofReal (Real.exp (-b * (k : ℝ) ^ 2))) ξ
          change g n ≤ ∑' k, g k
          exact ENNReal.le_tsum n
  have hlint_le : ∫⁻ ξ : E m, ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)) ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-b * (n : ℝ) ^ 2) * (2 * ((n : ℝ) + 1)) ^ m) := by
    calc ∫⁻ ξ : E m, ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2))
        ≤ ∫⁻ ξ : E m, ∑' n : ℕ, Set.indicator (Metric.closedBall (0 : E m) ((n : ℝ) + 1))
            (fun _ ↦ ENNReal.ofReal (Real.exp (-b * (n : ℝ) ^ 2))) ξ := lintegral_mono hpt
      _ = ∑' n : ℕ, ∫⁻ ξ : E m, Set.indicator (Metric.closedBall (0 : E m) ((n : ℝ) + 1))
            (fun _ ↦ ENNReal.ofReal (Real.exp (-b * (n : ℝ) ^ 2))) ξ :=
          lintegral_tsum fun n ↦ (measurable_const.indicator measurableSet_closedBall).aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-b * (n : ℝ) ^ 2)) *
            (volume : Measure (E m)) (Metric.closedBall (0 : E m) ((n : ℝ) + 1)) := by
          congr 1; ext n
          simp [lintegral_indicator, setLIntegral_const, measurableSet_closedBall]
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-b * (n : ℝ) ^ 2)) *
            ENNReal.ofReal ((2 * ((n : ℝ) + 1)) ^ m) :=
          ENNReal.tsum_le_tsum fun n ↦ by gcongr; exact hvol _ (by positivity)
      _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-b * (n : ℝ) ^ 2) * (2 * ((n : ℝ) + 1)) ^ m) := by
          congr 1; ext n
          exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : (0 : ℝ) < b / (2 * Real.log 2) := by positivity
  obtain ⟨C, hC, hpoly⟩ := pow_add_one_le_const_mul_two_pow m hδ
  have hsumm : Summable (fun n : ℕ ↦ Real.exp (-b * (n : ℝ) ^ 2) * (2 * ((n : ℝ) + 1)) ^ m) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith : -(b / 2) < 0))).mul_left ((2 : ℝ) ^ m * C))
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast Nat.le_mul_self n
    have hexp_sq : Real.exp (-b * (n : ℝ) ^ 2) ≤ Real.exp (-b * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have htwo_eq : (2 : ℝ) ^ ((n : ℝ) * (b / (2 * Real.log 2))) = Real.exp ((b / 2) * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      field_simp <;> ring
    have hpow_le : (2 * ((n : ℝ) + 1)) ^ m ≤ (2 : ℝ) ^ m * C * Real.exp ((b / 2) * (n : ℝ)) := by
      rw [mul_pow, ← htwo_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpoly n) (by positivity)
    calc Real.exp (-b * (n : ℝ) ^ 2) * (2 * ((n : ℝ) + 1)) ^ m
        ≤ Real.exp (-b * (n : ℝ)) * ((2 : ℝ) ^ m * C * Real.exp ((b / 2) * (n : ℝ))) :=
          mul_le_mul hexp_sq hpow_le (by positivity) (Real.exp_pos _).le
      _ = (2 : ℝ) ^ m * C * (Real.exp (-b * (n : ℝ)) * Real.exp ((b / 2) * (n : ℝ))) := by ring
      _ = (2 : ℝ) ^ m * C * Real.exp ((n : ℝ) * (-(b / 2))) := by
          congr 1; rw [← Real.exp_add]; congr 1; ring
      _ = (2 : ℝ) ^ m * C * (Real.exp (-(b / 2))) ^ n := by rw [Real.exp_nat_mul]
  have htsum_lt : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-b * (n : ℝ) ^ 2) * (2 * ((n : ℝ) + 1)) ^ m) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt hlint_le htsum_lt

private lemma integrable_SE_integrand (M : ℕ) {t : ℝ} (ht : 0 < t)
    (β : Measure (E m)) [IsFiniteMeasure β] :
    Integrable (fun ξ : E m ↦
      ‖charFun β ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
        Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
  set b : ℝ := (4 : ℝ)⁻¹ ^ M * t ^ 2 / 4
  have hb : 0 < b := by positivity
  set N : ℕ := 2 * M
  set c : ℝ := b / ((N : ℝ) + 1)
  have hc : 0 < c := by positivity
  set C_dom : ℝ := (β.real univ) ^ 2 * ((t ^ 2) ^ N * (c ^ N)⁻¹)
  have hsm_cf : StronglyMeasurable (charFun β) := stronglyMeasurable_charFun
  have hsm_poly : StronglyMeasurable (fun ξ : E m ↦ (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M)) :=
    (((continuous_const : Continuous (fun _ : E m ↦ t ^ 2)).mul (continuous_norm.pow 2)).pow
      (2 * M)).stronglyMeasurable
  have hsm_exp : StronglyMeasurable
      (fun ξ : E m ↦ Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) :=
    (Real.continuous_exp.comp
      (((continuous_const : Continuous (fun _ : E m ↦ -(4 : ℝ)⁻¹ ^ M)).mul
        ((continuous_const : Continuous (fun _ : E m ↦ t ^ 2)).mul
          (continuous_norm.pow 2))).div_const 2)).stronglyMeasurable
  have hsm : StronglyMeasurable (fun ξ : E m ↦
      ‖charFun β ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
        Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) :=
    ((hsm_cf.norm.pow 2).mul hsm_poly).mul hsm_exp
  refine ((integrable_exp_neg_mul_norm_sq hb).const_mul C_dom).mono' hsm.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  have hnn : 0 ≤ ‖charFun β ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
      Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hcf : ‖charFun β ξ‖ ^ 2 ≤ (β.real univ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2
  set u : ℝ := ‖ξ‖ ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hNc : (N : ℝ) * c ≤ b := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [show c = b / ((N : ℝ) + 1) from rfl, ← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith
  have hcu_exp : c ^ N * u ^ N ≤ Real.exp (b * u) := by
    calc c ^ N * u ^ N = (c * u) ^ N := (mul_pow c u N).symm
      _ ≤ (Real.exp (c * u)) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * u)]) N
      _ = Real.exp ((N : ℝ) * (c * u)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (b * u) := Real.exp_le_exp.mpr (by nlinarith)
  have hu_le : u ^ N ≤ (c ^ N)⁻¹ * Real.exp (b * u) := by
    have hcN : 0 < c ^ N := pow_pos hc N
    calc u ^ N = (c ^ N)⁻¹ * (c ^ N * u ^ N) := by field_simp
      _ ≤ (c ^ N)⁻¹ * Real.exp (b * u) := mul_le_mul_of_nonneg_left hcu_exp (by positivity)
  have hexp_eq : -(4 : ℝ)⁻¹ ^ M * (t ^ 2 * u) / 2 = -2 * b * u := by simp only [b]; ring
  have hpoly_exp : (t ^ 2 * u) ^ N * Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * u) / 2) ≤
      (t ^ 2) ^ N * (c ^ N)⁻¹ * Real.exp (-b * u) := by
    rw [hexp_eq, mul_pow]
    calc (t ^ 2) ^ N * u ^ N * Real.exp (-2 * b * u)
        ≤ (t ^ 2) ^ N * ((c ^ N)⁻¹ * Real.exp (b * u)) * Real.exp (-2 * b * u) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_le (by positivity)) (Real.exp_pos _).le
      _ = (t ^ 2) ^ N * (c ^ N)⁻¹ * (Real.exp (b * u) * Real.exp (-2 * b * u)) := by ring
      _ = (t ^ 2) ^ N * (c ^ N)⁻¹ * Real.exp (-b * u) := by
          congr 1; rw [← Real.exp_add]; congr 1; ring
  calc ‖charFun β ξ‖ ^ 2 * (t ^ 2 * u) ^ N * Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * u) / 2)
      = ‖charFun β ξ‖ ^ 2 * ((t ^ 2 * u) ^ N * Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * u) / 2)) := by
        ring
    _ ≤ (β.real univ) ^ 2 * ((t ^ 2) ^ N * (c ^ N)⁻¹ * Real.exp (-b * u)) :=
        mul_le_mul hcf hpoly_exp (by positivity) (sq_nonneg _)
    _ = C_dom * Real.exp (-b * u) := by simp only [C_dom]; ring

private lemma SE_nonneg (M : ℕ) (t : ℝ) (α : Measure (E m)) : 0 ≤ SE M t α :=
  integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _)) (Real.exp_pos _).le

private lemma SE_finset_sum_le {ι : Type*} (S : Finset ι) (α : ι → Measure (E m))
    (hα : ∀ q ∈ S, IsFiniteMeasure (α q)) (M : ℕ) {t : ℝ} (ht : 0 < t) :
    SE M t (∑ q ∈ S, α q) ≤ (S.card : ℝ) * ∑ q ∈ S, SE M t (α q) := by
  haveI : IsFiniteMeasure (∑ q ∈ S, α q) := by
    constructor
    rw [measure_finset_sum_apply]
    exact ENNReal.sum_lt_top.mpr fun q hq ↦ (hα q hq).measure_univ_lt_top
  unfold SE
  set w : E m → ℝ := fun ξ ↦
    (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) * Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
  have hw_nn : ∀ ξ, 0 ≤ w ξ := fun _ ↦ mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hint_sum : Integrable (fun ξ ↦ (S.card : ℝ) * ∑ q ∈ S, ‖charFun (α q) ξ‖ ^ 2 * w ξ) := by
    refine Integrable.const_mul ?_ _
    refine integrable_finset_sum_aux S fun q hq ↦ ?_
    haveI := hα q hq
    simpa only [mul_assoc] using integrable_SE_integrand M ht (α q)
  have hint_lhs : Integrable (fun ξ ↦ ‖charFun (∑ q ∈ S, α q) ξ‖ ^ 2 * w ξ) := by
    simpa only [mul_assoc] using integrable_SE_integrand M ht (∑ q ∈ S, α q)
  have hle : ∫ ξ, ‖charFun (∑ q ∈ S, α q) ξ‖ ^ 2 * w ξ ≤
      ∫ ξ, (S.card : ℝ) * ∑ q ∈ S, ‖charFun (α q) ξ‖ ^ 2 * w ξ := by
    refine integral_mono hint_lhs hint_sum fun ξ ↦ ?_
    rw [charFun_finset_sum S α hα ξ]
    have hcs : ‖∑ q ∈ S, charFun (α q) ξ‖ ^ 2 ≤ (S.card : ℝ) * ∑ q ∈ S, ‖charFun (α q) ξ‖ ^ 2 := by
      calc ‖∑ q ∈ S, charFun (α q) ξ‖ ^ 2
          ≤ (∑ q ∈ S, ‖charFun (α q) ξ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S _) 2
        _ ≤ (S.card : ℝ) * ∑ q ∈ S, ‖charFun (α q) ξ‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    calc ‖∑ q ∈ S, charFun (α q) ξ‖ ^ 2 * w ξ
        ≤ ((S.card : ℝ) * ∑ q ∈ S, ‖charFun (α q) ξ‖ ^ 2) * w ξ :=
          mul_le_mul_of_nonneg_right hcs (hw_nn ξ)
      _ = (S.card : ℝ) * ∑ q ∈ S, ‖charFun (α q) ξ‖ ^ 2 * w ξ := by
          rw [mul_assoc, Finset.sum_mul]
  calc ∫ ξ, ‖charFun (∑ q ∈ S, α q) ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
          Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
      = ∫ ξ, ‖charFun (∑ q ∈ S, α q) ξ‖ ^ 2 * w ξ := by simp only [w, mul_assoc]
    _ ≤ ∫ ξ, (S.card : ℝ) * ∑ q ∈ S, ‖charFun (α q) ξ‖ ^ 2 * w ξ := hle
    _ = (S.card : ℝ) * ∫ ξ, ∑ q ∈ S, ‖charFun (α q) ξ‖ ^ 2 * w ξ := integral_const_mul _ _
    _ = (S.card : ℝ) * ∑ q ∈ S, ∫ ξ, ‖charFun (α q) ξ‖ ^ 2 * w ξ := by
        congr 1
        refine integral_finset_sum_aux S fun q hq ↦ ?_
        haveI := hα q hq
        simpa only [mul_assoc] using integrable_SE_integrand M ht (α q)
    _ = (S.card : ℝ) * ∑ q ∈ S, ∫ ξ, ‖charFun (α q) ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
          Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
        simp only [w, mul_assoc]

private lemma step3_SE_bound {K : Set (Z k m)} {μ : Measure (Z k m)} [IsFiniteMeasure μ]
    (hK : IsCompact K) (hμK : μ Kᶜ = 0) {d : ℝ} {A : Mat k m}
    (hA : GoodSource (k + m) μ d A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_SE : ℝ, 0 < C_SE ∧ ∀ i : ℕ,
      SE (k + m) ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) ≤
        C_SE * ((2 : ℝ)⁻¹ ^ i) ^ (d - m - δ) := by
  classical
  obtain ⟨C₁, hC₁⟩ := hA δ hδ
  set S : Finset ((Fin k → ℤ) × (Fin m → ℤ)) := (finite_cell_image_of_isCompact hK 0).toFinset
  have hμ_eq : μ = ∑ q ∈ S, μ.restrict (cube 0 q) := by
    ext s hs
    rw [measure_finset_sum_apply]
    have hdisj : PairwiseDisjoint (S : Set _) (fun q ↦ s ∩ cube 0 q) := by
      intro q₁ _ q₂ _ hne
      exact (cube_disjoint 0 hne).mono Set.inter_subset_right Set.inter_subset_right
    have hmeas : ∀ q ∈ S, MeasurableSet (s ∩ cube 0 q) :=
      fun q _ ↦ hs.inter (measurableSet_cube 0 q)
    have hsum : ∑ q ∈ S, μ.restrict (cube 0 q) s = μ (⋃ q ∈ S, s ∩ cube 0 q) := by
      rw [measure_biUnion_finset hdisj hmeas]
      exact Finset.sum_congr rfl fun q _ ↦ Measure.restrict_apply hs
    rw [hsum, ← Set.inter_iUnion₂]
    have hK_sub : K ⊆ ⋃ q ∈ S, cube 0 q := by
      intro z hz
      exact Set.mem_biUnion ((Set.Finite.mem_toFinset _).mpr ⟨z, hz, rfl⟩) rfl
    have hcompl : μ (⋃ q ∈ S, cube 0 q)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hK_sub) hμK
    exact (measure_inter_eq_of_compl_eq_zero hcompl).symm
  have hmap_eq : μ.map (PA A) = ∑ q ∈ S, (μ.restrict (cube 0 q)).map (PA A) := by
    ext s hs
    rw [Measure.map_apply (measurable_PA A) hs, measure_finset_sum_apply]
    conv_lhs => rw [hμ_eq]
    rw [measure_finset_sum_apply]
    exact Finset.sum_congr rfl fun q _ ↦ (Measure.map_apply (measurable_PA A) hs).symm
  refine ⟨max (S.card : ℝ) 1 * max C₁ 1, by positivity, fun i ↦ ?_⟩
  have hfin : ∀ q ∈ S, IsFiniteMeasure ((μ.restrict (cube 0 q)).map (PA A)) := fun q _ ↦
    isFiniteMeasure_map_of_measurable (μ.restrict (cube 0 q)) (measurable_PA A)
  have hSE_le := SE_finset_sum_le S (fun q ↦ (μ.restrict (cube 0 q)).map (PA A)) hfin (k + m)
    (inv_two_pow_pos i)
  rw [← hmap_eq] at hSE_le
  have hgood := hC₁ i 0 (Nat.zero_le i)
  have hsum_le : ∑ q ∈ S, SE (k + m) ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube 0 q)).map (PA A)) ≤
      max C₁ 1 * ((2 : ℝ)⁻¹ ^ i) ^ (d - m - δ) := by
    have hrhs_nn : 0 ≤ max C₁ 1 * ((2 : ℝ)⁻¹ ^ i) ^ (d - m - δ) := by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn]
    rw [ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ SE_nonneg _ _ _)]
    calc ∑ q ∈ S, ENNReal.ofReal (SE (k + m) ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube 0 q)).map (PA A)))
        ≤ ∑' q, ENNReal.ofReal (SE (k + m) ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube 0 q)).map (PA A))) :=
          ENNReal.sum_le_tsum S
      _ ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(i : ℝ) * (d - m - δ))) := hgood
      _ = ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ i) ^ (d - m - δ)) := by rw [inv_two_pow_rpow]
      _ ≤ ENNReal.ofReal (max C₁ 1 * ((2 : ℝ)⁻¹ ^ i) ^ (d - m - δ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (inv_two_pow_pos i).le _))
  calc SE (k + m) ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A))
      ≤ (S.card : ℝ) * ∑ q ∈ S, SE (k + m) ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube 0 q)).map (PA A)) :=
        hSE_le
    _ ≤ max (S.card : ℝ) 1 * (max C₁ 1 * ((2 : ℝ)⁻¹ ^ i) ^ (d - m - δ)) :=
        mul_le_mul (le_max_left _ _) hsum_le
          (Finset.sum_nonneg fun q _ ↦ SE_nonneg _ _ _) (by positivity)
    _ = max (S.card : ℝ) 1 * max C₁ 1 * ((2 : ℝ)⁻¹ ^ i) ^ (d - m - δ) := by ring

private noncomputable def annPiece (M : ℕ) (α ζ : Measure (E m)) (l : ℕ) : ℝ :=
  √(SE M ((2 : ℝ)⁻¹ ^ l) α) *
    √(((2 : ℝ)⁻¹ ^ l) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) ζ ζ)

private lemma annPiece_nonneg (M : ℕ) (α ζ : Measure (E m)) (l : ℕ) :
    0 ≤ annPiece M α ζ l :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma annPiece_mono_right (M : ℕ) (α : Measure (E m)) {η ν : Measure (E m)}
    [IsFiniteMeasure ν] (hη : η ≤ ν) (l : ℕ) :
    annPiece M α η l ≤ annPiece M α ν l := by
  unfold annPiece
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (gE_mono_self hη) (Real.rpow_nonneg (inv_two_pow_pos l).le _)

private lemma step3_annPiece_bound {α ν : Measure (E m)} {M : ℕ}
    {C_SE Cβ d β δ e_exp : ℝ} (hCSE : 0 < C_SE) (hCβ : 0 < Cβ)
    (he_exp : e_exp ≤ (d - m - δ) / 2 + (β - m) / 2)
    (hSE : ∀ l : ℕ, SE M ((2 : ℝ)⁻¹ ^ l) α ≤ C_SE * ((2 : ℝ)⁻¹ ^ l) ^ (d - m - δ))
    (hβ : ∀ t : ℝ, 0 < t → t ≤ 1 → gE t ν ν ≤ Cβ * t ^ β) :
    ∀ l : ℕ, annPiece M α ν l ≤ √(C_SE * Cβ) * ((2 : ℝ)⁻¹ ^ l) ^ e_exp := by
  intro l
  set t := (2 : ℝ)⁻¹ ^ l
  have ht : 0 < t := inv_two_pow_pos l
  have ht1 : t ≤ 1 := inv_two_pow_le_one l
  have h1 : √(SE M t α) ≤ √C_SE * t ^ ((d - m - δ) / 2) := by
    calc √(SE M t α) ≤ √(C_SE * t ^ (d - m - δ)) := Real.sqrt_le_sqrt (hSE l)
      _ = √C_SE * √(t ^ (d - m - δ)) := Real.sqrt_mul hCSE.le _
      _ = √C_SE * t ^ ((d - m - δ) / 2) := by
          have hexp : (d - m - δ) * (1 / 2 : ℝ) = (d - m - δ) / 2 := by ring
          rw [Real.sqrt_eq_rpow (t ^ (d - m - δ)), ← Real.rpow_mul ht.le, hexp]
  have h2 : √(t ^ (-(m : ℝ)) * gE t ν ν) ≤ √Cβ * t ^ ((β - m) / 2) := by
    have hg : t ^ (-(m : ℝ)) * gE t ν ν ≤ Cβ * t ^ (β - m) := by
      calc t ^ (-(m : ℝ)) * gE t ν ν ≤ t ^ (-(m : ℝ)) * (Cβ * t ^ β) :=
            mul_le_mul_of_nonneg_left (hβ t ht ht1) (Real.rpow_nonneg ht.le _)
        _ = Cβ * (t ^ (-(m : ℝ)) * t ^ β) := by ring
        _ = Cβ * t ^ (β - m) := by congr 1; rw [← Real.rpow_add ht]; congr 1; ring
    calc √(t ^ (-(m : ℝ)) * gE t ν ν) ≤ √(Cβ * t ^ (β - m)) := Real.sqrt_le_sqrt hg
      _ = √Cβ * √(t ^ (β - m)) := Real.sqrt_mul hCβ.le _
      _ = √Cβ * t ^ ((β - m) / 2) := by
          have hexp : (β - m) * (1 / 2 : ℝ) = (β - m) / 2 := by ring
          rw [Real.sqrt_eq_rpow (t ^ (β - m)), ← Real.rpow_mul ht.le, hexp]
  calc annPiece M α ν l
      ≤ (√C_SE * t ^ ((d - m - δ) / 2)) * (√Cβ * t ^ ((β - m) / 2)) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = (√C_SE * √Cβ) * (t ^ ((d - m - δ) / 2) * t ^ ((β - m) / 2)) := by ring
    _ = √(C_SE * Cβ) * t ^ ((d - m - δ) / 2 + (β - m) / 2) := by
        rw [← Real.sqrt_mul hCSE.le, ← Real.rpow_add ht]
    _ ≤ √(C_SE * Cβ) * t ^ e_exp :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_inv_two_pow l he_exp) (Real.sqrt_nonneg _)

/-! ### Step (4): Scale selection via Borel--Cantelli -/

private lemma step4_frequently_heavy {K : Set (Z k m)} {μ σ : Measure (Z k m)} {A : Mat k m}
    {s d p δ C : ℝ} {j₀ : ℕ} (hδ : 0 < δ) (h : OneMatrix K μ σ A s d p δ C j₀) :
    ∃ᶠ i : ℕ in atTop,
      ((2 : ℝ)⁻¹ ^ i) ^ δ ≤ (σ.restrict (heavy μ i p)).real univ := by
  haveI := h.finite_test
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  rw [Filter.eventually_atTop] at hnot
  obtain ⟨N, hN⟩ := hnot
  have hsum_ne_top : ∑' i : ℕ, σ (heavy μ i p) ≠ ⊤ := by
    have hsplit : ∑' i : ℕ, σ (heavy μ i p) ≤
        (∑ i ∈ Finset.range N, σ (heavy μ i p)) + ∑' i : ℕ, σ (heavy μ (i + N) p) := by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not s (· < N)]
      refine add_le_add ?_ ?_
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ ↦ zero_le)
      · have hs2 : ∑ i ∈ s.filter (fun i ↦ ¬ i < N), σ (heavy μ i p) =
            ∑ j ∈ (s.filter (fun i ↦ ¬ i < N)).image (· - N), σ (heavy μ (j + N) p) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hNi : N ≤ i := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
            rw [Nat.sub_add_cancel hNi]
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
            dsimp only at hab
            omega
        rw [hs2]
        exact ENNReal.sum_le_tsum _
    have hhead_lt : ∑ i ∈ Finset.range N, σ (heavy μ i p) < ⊤ :=
      ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top σ _
    have htail_lt_top : ∑' i : ℕ, σ (heavy μ (i + N) p) < ⊤ := by
      have htail_le : ∑' i : ℕ, σ (heavy μ (i + N) p) ≤
          ∑' i : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (i + N)) ^ δ) := by
        refine ENNReal.tsum_le_tsum fun i ↦ ?_
        have hi : (σ.restrict (heavy μ (i + N) p)).real univ < ((2 : ℝ)⁻¹ ^ (i + N)) ^ δ :=
          lt_of_not_ge (hN (i + N) (Nat.le_add_left N i))
        rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hi
        rw [← ENNReal.ofReal_toReal (measure_ne_top σ (heavy μ (i + N) p))]
        exact ENNReal.ofReal_le_ofReal hi.le
      have hsum_real : Summable (fun i : ℕ ↦ ((2 : ℝ)⁻¹ ^ (i + N)) ^ δ) :=
        (summable_inv_two_rpow hδ).comp_injective (add_left_injective N)
      have htail_lt : ∑' i : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (i + N)) ^ δ) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (inv_two_pow_pos _).le _)
            hsum_real]
        exact ENNReal.ofReal_lt_top
      exact lt_of_le_of_lt htail_le htail_lt
    exact (lt_of_le_of_lt hsplit (ENNReal.add_lt_top.mpr ⟨hhead_lt, htail_lt_top⟩)).ne
  have hlim0 : σ (limsup (fun i ↦ heavy μ i p) atTop) = 0 :=
    measure_limsup_atTop_eq_zero hsum_ne_top
  have hlim_eq : limsup (fun i ↦ heavy μ i p) atTop = {z | ∃ᶠ i in atTop, z ∈ heavy μ i p} := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    ext z
    simp [Filter.frequently_atTop]
  have hcompl0 : σ {z | ∃ᶠ i in atTop, z ∈ heavy μ i p}ᶜ = 0 :=
    ae_iff.mp h.often
  have huniv0 : σ univ = 0 := by
    have hle : σ univ ≤ σ {z | ∃ᶠ i in atTop, z ∈ heavy μ i p} +
        σ {z | ∃ᶠ i in atTop, z ∈ heavy μ i p}ᶜ := by
      calc σ univ = σ ({z | ∃ᶠ i in atTop, z ∈ heavy μ i p} ∪
              {z | ∃ᶠ i in atTop, z ∈ heavy μ i p}ᶜ) := by rw [Set.union_compl_self]
        _ ≤ _ := measure_union_le _ _
    rw [hcompl0, ← hlim_eq, hlim0, add_zero] at hle
    exact le_antisymm hle zero_le
  exact h.test_ne_zero (Measure.measure_univ_eq_zero.mp huniv0)

/-! ### Step (5): Lower bound on the mollified source -/

private lemma step5_mollM_lower (hkm : 1 ≤ k + m) {K : Set (Z k m)}
    {μ σ : Measure (Z k m)} {A : Mat k m} {s d p δ C : ℝ} {j₀ : ℕ}
    (h : OneMatrix K μ σ A s d p δ C j₀)
    {F : Set (Z k m)} (hF : IsCompact F) (hσF : σ Fᶜ = 0)
    {R : ℝ} (hR : 1 + ‖PA_clm A‖ * √((k + m : ℕ) : ℝ) ≤ R) :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ (i : ℕ) (x₀ : E m),
      let r := (2 : ℝ)⁻¹ ^ i
      let η := (σ.restrict (heavy μ i p)).map (PA A)
      r ^ (p - s - m) * η.real (Metric.closedBall x₀ r) ≤
        C₅ * mollM (R * r) (μ.map (PA A)) x₀ := by
  classical
  haveI := h.finite_source
  haveI := h.finite_test
  have hR_pos : 0 < R := by
    have : 0 ≤ ‖PA_clm A‖ * √((k + m : ℕ) : ℝ) := by positivity
    linarith
  have hkm_pos : (0 : ℝ) < √((k + m : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))
  set I_c : ℝ := ∫ ξ : E m, cutoff ξ
  have hIc : 0 < I_c := integral_cutoff_pos m
  set C₅ : ℝ := (√((k + m : ℕ) : ℝ)) ^ s * (R ^ (m : ℝ) * I_c)
  refine ⟨C₅, by positivity, fun i x₀ ↦ ?_⟩
  intro r η
  set τ := σ.restrict (heavy μ i p)
  have hr : 0 < r := inv_two_pow_pos i
  have hRr : 0 < R * r := mul_pos hR_pos hr
  -- Per-cube mass comparison
  have hcube : ∀ q : (Fin k → ℤ) × (Fin m → ℤ),
      r ^ (p - s) * τ.real (cube i q) ≤ (√((k + m : ℕ) : ℝ)) ^ s * μ.real (cube i q) := by
    intro q
    by_cases hτq : τ (cube i q) = 0
    · simp only [Measure.real_def, hτq, ENNReal.toReal_zero, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg hkm_pos.le _) ENNReal.toReal_nonneg
    · have hne : (cube i q ∩ heavy μ i p).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        apply hτq
        rw [Measure.restrict_apply (measurableSet_cube i q), hempty, measure_empty]
      obtain ⟨z₀, hz₀_cube, hz₀_heavy⟩ := hne
      have hτ_le : τ.real (cube i q) ≤ (√((k + m : ℕ) : ℝ)) ^ s * r ^ s := by
        have h1 : τ (cube i q) ≤ ENNReal.ofReal (1 * (√((k + m : ℕ) : ℝ) * r) ^ s) := by
          calc τ (cube i q) ≤ σ (cube i q) := Measure.restrict_le_self _
            _ ≤ σ (Metric.closedBall z₀ (√((k + m : ℕ) : ℝ) * r)) :=
                measure_mono (cube_subset_closedBall hz₀_cube)
            _ ≤ ENNReal.ofReal (1 * (√((k + m : ℕ) : ℝ) * r) ^ s) :=
                h.test_frost z₀ (√((k + m : ℕ) : ℝ) * r) (mul_pos hkm_pos hr)
        rw [Measure.real_def]
        calc (τ (cube i q)).toReal
            ≤ (ENNReal.ofReal (1 * (√((k + m : ℕ) : ℝ) * r) ^ s)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          _ = (√((k + m : ℕ) : ℝ) * r) ^ s := by
              rw [one_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_pos hkm_pos hr).le _)]
          _ = (√((k + m : ℕ) : ℝ)) ^ s * r ^ s := Real.mul_rpow hkm_pos.le hr.le
      have hμ_ge : r ^ p ≤ μ.real (cube i q) := by
        have hcell : cell i z₀ = q := hz₀_cube
        have := hz₀_heavy
        simp only [heavy, Set.mem_setOf_eq, hcell] at this
        rwa [inv_two_pow_rpow]
      calc r ^ (p - s) * τ.real (cube i q)
          ≤ r ^ (p - s) * ((√((k + m : ℕ) : ℝ)) ^ s * r ^ s) :=
            mul_le_mul_of_nonneg_left hτ_le (Real.rpow_nonneg hr.le _)
        _ = (√((k + m : ℕ) : ℝ)) ^ s * (r ^ (p - s) * r ^ s) := by ring
        _ = (√((k + m : ℕ) : ℝ)) ^ s * r ^ p := by rw [← Real.rpow_add hr]; congr 2; ring
        _ ≤ (√((k + m : ℕ) : ℝ)) ^ s * μ.real (cube i q) :=
            mul_le_mul_of_nonneg_left hμ_ge (Real.rpow_nonneg hkm_pos.le _)
  -- Finite set of cubes meeting F and PA A ⁻¹' closedBall x₀ r
  set S : Finset ((Fin k → ℤ) × (Fin m → ℤ)) := (finite_cell_image_of_isCompact hF i).toFinset
  set S₀ : Finset ((Fin k → ℤ) × (Fin m → ℤ)) :=
    S.filter (fun q ↦ ∃ w ∈ cube i q, PA A w ∈ Metric.closedBall x₀ r)
  set U : Set (Z k m) := ⋃ q ∈ S₀, cube i q
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion S₀ fun q _ ↦ measurableSet_cube i q
  have hdisj : PairwiseDisjoint (S₀ : Set _) (fun q ↦ cube (k := k) (m := m) i q) :=
    fun _ _ _ _ hne ↦ cube_disjoint i hne
  have hη_le : η.real (Metric.closedBall x₀ r) ≤ ∑ q ∈ S₀, τ.real (cube i q) := by
    have hτF : τ Fᶜ = 0 := le_antisymm ((Measure.restrict_le_self Fᶜ).trans (le_of_eq hσF)) zero_le
    have hsub : (PA A ⁻¹' Metric.closedBall x₀ r) ∩ F ⊆ U := by
      intro w ⟨hw_ball, hw_F⟩
      have hqS : cell i w ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨w, hw_F, rfl⟩
      have hqS₀ : cell i w ∈ S₀ := Finset.mem_filter.mpr ⟨hqS, ⟨w, rfl, hw_ball⟩⟩
      exact Set.mem_biUnion hqS₀ rfl
    have hle_enn : η (Metric.closedBall x₀ r) ≤ ∑ q ∈ S₀, τ (cube i q) := by
      calc η (Metric.closedBall x₀ r)
          = τ (PA A ⁻¹' Metric.closedBall x₀ r) :=
            Measure.map_apply (measurable_PA A) measurableSet_closedBall
        _ = τ ((PA A ⁻¹' Metric.closedBall x₀ r) ∩ F) :=
            (measure_inter_eq_of_compl_eq_zero hτF).symm
        _ ≤ τ U := measure_mono hsub
        _ = ∑ q ∈ S₀, τ (cube i q) :=
            measure_biUnion_finset hdisj (fun q _ ↦ measurableSet_cube i q)
    rw [Measure.real_def]
    calc (η (Metric.closedBall x₀ r)).toReal
        ≤ (∑ q ∈ S₀, τ (cube i q)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun q _ ↦ measure_lt_top τ _).ne hle_enn
      _ = ∑ q ∈ S₀, τ.real (cube i q) := by
          rw [ENNReal.toReal_sum (fun q _ ↦ measure_ne_top τ _)]
          rfl
  -- Lower bound on mollM (R * r) (μ.map (PA A)) x₀
  have hmoll_ge : (R ^ (-(m : ℝ)) / I_c) * r ^ (-(m : ℝ)) * ∑ q ∈ S₀, μ.real (cube i q) ≤
      mollM (R * r) (μ.map (PA A)) x₀ := by
    unfold mollM
    have hcont : Continuous (fun y : E m ↦ bump (R * r) (x₀ - y)) :=
      continuous_bump.comp (continuous_const.sub continuous_id)
    rw [integral_map (measurable_PA A).aemeasurable hcont.aestronglyMeasurable]
    have hint : Integrable (fun z : Z k m ↦ bump (R * r) (x₀ - PA A z)) μ := by
      refine (integrable_const ((R * r) ^ (-(m : ℝ)) / I_c)).mono'
        ((hcont.comp (continuous_PA A)).aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (bump_nonneg hRr _)]
      exact bump_le hRr _
    have hset_le : ∫ z in U, bump (R * r) (x₀ - PA A z) ∂μ ≤
        ∫ z, bump (R * r) (x₀ - PA A z) ∂μ :=
      integral_le_of_measure_le Measure.restrict_le_self (fun _ ↦ bump_nonneg hRr _) hint
    have hconst_on_U : ∀ z ∈ U, bump (R * r) (x₀ - PA A z) =
        (R ^ (-(m : ℝ)) / I_c) * r ^ (-(m : ℝ)) := by
      intro z hz
      obtain ⟨q, hqS₀, hzq⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨_, w, hwq, hw_ball⟩ := Finset.mem_filter.mp hqS₀
      have hdist_zw : ‖z - w‖ ≤ √((k + m : ℕ) : ℝ) * r := by
        have h := cube_subset_closedBall hwq hzq
        rwa [Metric.mem_closedBall, dist_eq_norm] at h
      have hdist_PA : ‖PA A w - PA A z‖ ≤ ‖PA_clm A‖ * (√((k + m : ℕ) : ℝ) * r) := by
        rw [norm_sub_rev]
        exact (dist_PA_le A z w).trans (mul_le_mul_of_nonneg_left hdist_zw (norm_nonneg _))
      have hdist_x₀ : ‖x₀ - PA A w‖ ≤ r := by
        rw [norm_sub_rev]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw_ball
      have hdist_tot : ‖x₀ - PA A z‖ ≤ R * r := by
        calc ‖x₀ - PA A z‖ = ‖(x₀ - PA A w) + (PA A w - PA A z)‖ := by abel_nf
          _ ≤ ‖x₀ - PA A w‖ + ‖PA A w - PA A z‖ := norm_add_le _ _
          _ ≤ r + ‖PA_clm A‖ * (√((k + m : ℕ) : ℝ) * r) := add_le_add hdist_x₀ hdist_PA
          _ = (1 + ‖PA_clm A‖ * √((k + m : ℕ) : ℝ)) * r := by ring
          _ ≤ R * r := mul_le_mul_of_nonneg_right hR hr.le
      rw [bump_eq_of_norm_le hRr hdist_tot, Real.mul_rpow hR_pos.le hr.le]
      ring
    have hset_eq : ∫ z in U, bump (R * r) (x₀ - PA A z) ∂μ =
        (R ^ (-(m : ℝ)) / I_c) * r ^ (-(m : ℝ)) * ∑ q ∈ S₀, μ.real (cube i q) := by
      rw [setIntegral_congr_fun hU_meas hconst_on_U, setIntegral_const, smul_eq_mul]
      have hμU : μ.real U = ∑ q ∈ S₀, μ.real (cube i q) := by
        rw [Measure.real_def, measure_biUnion_finset hdisj (fun q _ ↦ measurableSet_cube i q),
            ENNReal.toReal_sum (fun q _ ↦ measure_ne_top μ _)]
        rfl
      rw [hμU]; ring
    linarith
  -- Combine
  have hC5_cancel : C₅ * (R ^ (-(m : ℝ)) / I_c) = (√((k + m : ℕ) : ℝ)) ^ s := by
    have hR_cancel : R ^ (m : ℝ) * R ^ (-(m : ℝ)) = 1 := by
      rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
    simp only [C₅]
    calc (√((k + m : ℕ) : ℝ)) ^ s * (R ^ (m : ℝ) * I_c) * (R ^ (-(m : ℝ)) / I_c)
        = (√((k + m : ℕ) : ℝ)) ^ s * (R ^ (m : ℝ) * R ^ (-(m : ℝ))) * (I_c / I_c) := by ring
      _ = (√((k + m : ℕ) : ℝ)) ^ s * 1 * 1 := by rw [hR_cancel, div_self hIc.ne']
      _ = (√((k + m : ℕ) : ℝ)) ^ s := by ring
  calc r ^ (p - s - m) * η.real (Metric.closedBall x₀ r)
      = r ^ (-(m : ℝ)) * (r ^ (p - s) * η.real (Metric.closedBall x₀ r)) := by
        rw [← mul_assoc, ← Real.rpow_add hr]; congr 2; ring
    _ ≤ r ^ (-(m : ℝ)) * (r ^ (p - s) * ∑ q ∈ S₀, τ.real (cube i q)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hη_le (Real.rpow_nonneg hr.le _))
          (Real.rpow_nonneg hr.le _)
    _ = r ^ (-(m : ℝ)) * ∑ q ∈ S₀, r ^ (p - s) * τ.real (cube i q) := by rw [Finset.mul_sum]
    _ ≤ r ^ (-(m : ℝ)) * ∑ q ∈ S₀, (√((k + m : ℕ) : ℝ)) ^ s * μ.real (cube i q) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hcube q)
          (Real.rpow_nonneg hr.le _)
    _ = C₅ * ((R ^ (-(m : ℝ)) / I_c) * r ^ (-(m : ℝ)) * ∑ q ∈ S₀, μ.real (cube i q)) := by
        rw [← Finset.mul_sum, ← hC5_cancel]; ring
    _ ≤ C₅ * mollM (R * r) (μ.map (PA A)) x₀ := mul_le_mul_of_nonneg_left hmoll_ge (by positivity)

/-! ### Step (6): Bounding `gE r η η` via `J` and `gE_doubling` -/

private lemma integrable_mollM {ρ : ℝ} (hρ : 0 < ρ) (α ν : Measure (E m))
    [IsFiniteMeasure α] [IsFiniteMeasure ν] :
    Integrable (mollM ρ α) ν := by
  set I_c : ℝ := ∫ ξ : E m, cutoff ξ
  have hIc : 0 < I_c := integral_cutoff_pos m
  have hcont : Continuous (fun p : E m × E m ↦ bump ρ (p.1 - p.2)) :=
    continuous_bump.comp (continuous_fst.sub continuous_snd)
  refine (integrable_const (ρ ^ (-(m : ℝ)) / I_c * α.real univ)).mono'
    (hcont.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  have hnn : 0 ≤ mollM ρ α p := integral_nonneg fun _ ↦ bump_nonneg hρ _
  rw [Real.norm_of_nonneg hnn]
  have hint : Integrable (fun x ↦ bump ρ (p - x)) α := by
    refine (integrable_const (ρ ^ (-(m : ℝ)) / I_c)).mono'
      ((continuous_bump.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (bump_nonneg hρ _)]
    exact bump_le hρ _
  calc ∫ x, bump ρ (p - x) ∂α
      ≤ ∫ _x, ρ ^ (-(m : ℝ)) / I_c ∂α :=
        integral_mono hint (integrable_const _) (fun x ↦ bump_le hρ _)
    _ = ρ ^ (-(m : ℝ)) / I_c * α.real univ := by simp [mul_comm]

private lemma step6a_integral_mollM_le_J (α ν : Measure (E m))
    [IsFiniteMeasure α] [IsFiniteMeasure ν]
    {R : ℝ} (hR : 1 ≤ R) {d_shift : ℕ} (hd_shift : R ≤ (2 : ℝ) ^ d_shift)
    {i : ℕ} (hi : d_shift ≤ i) :
    let r := (2 : ℝ)⁻¹ ^ i
    let t := (2 : ℝ)⁻¹ ^ (i - d_shift)
    ∫ p, mollM (R * r) α p ∂ν ≤
      ((2 : ℝ) ^ d_shift / R) ^ (m : ℝ) * Real.exp 1 / (∫ ξ : E m, cutoff ξ) * J t α ν := by
  intro r t
  have hr : 0 < r := inv_two_pow_pos i
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hRr : 0 < R * r := mul_pos hRpos hr
  have ht : 0 < t := inv_two_pow_pos (i - d_shift)
  set I_c : ℝ := ∫ ξ : E m, cutoff ξ
  have hIc : 0 < I_c := integral_cutoff_pos m
  set C_g : ℝ := ((2 : ℝ) ^ d_shift / R) ^ (m : ℝ) * Real.exp 1 / I_c
  have ht_eq : t = (2 : ℝ) ^ d_shift * r := by
    have hsub : i - d_shift + d_shift = i := Nat.sub_add_cancel hi
    have hpow : (2 : ℝ)⁻¹ ^ i = (2 : ℝ)⁻¹ ^ (i - d_shift) * (2 : ℝ)⁻¹ ^ d_shift := by
      rw [← pow_add, hsub]
    calc t = (2 : ℝ)⁻¹ ^ (i - d_shift) := rfl
      _ = (2 : ℝ) ^ d_shift * ((2 : ℝ)⁻¹ ^ (i - d_shift) * (2 : ℝ)⁻¹ ^ d_shift) := by
          rw [inv_pow (2 : ℝ) d_shift]; field_simp
      _ = (2 : ℝ) ^ d_shift * r := by rw [← hpow]
  have hRr_le_t : R * r ≤ t := by
    rw [ht_eq]; exact mul_le_mul_of_nonneg_right hd_shift hr.le
  have hbump_le : ∀ y : E m,
      bump (R * r) y ≤ C_g * t ^ (-(m : ℝ)) * Real.exp (-‖y‖ ^ 2 / (2 * t ^ 2)) := by
    intro y
    by_cases hy : √2 * (R * r) ≤ ‖y‖
    · rw [bump_eq_zero_of_norm_ge hRr hy]
      positivity
    · push_neg at hy
      have hy_t : ‖y‖ ≤ √2 * t := hy.le.trans (mul_le_mul_of_nonneg_left hRr_le_t (Real.sqrt_nonneg 2))
      have hsq : ‖y‖ ^ 2 ≤ 2 * t ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg y) hy_t 2
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
        exact this
      have hexp : 1 ≤ Real.exp 1 * Real.exp (-‖y‖ ^ 2 / (2 * t ^ 2)) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have : ‖y‖ ^ 2 / (2 * t ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hsq
        rw [neg_div]
        linarith
      have hrpow_eq : (R * r) ^ (-(m : ℝ)) =
          ((2 : ℝ) ^ d_shift / R) ^ (m : ℝ) * t ^ (-(m : ℝ)) := by
        have hratio : t = ((2 : ℝ) ^ d_shift / R) * (R * r) := by
          rw [ht_eq]; field_simp
        rw [hratio, Real.mul_rpow (by positivity) hRr.le, ← mul_assoc,
            ← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ d_shift / R),
            add_neg_cancel, Real.rpow_zero, one_mul]
      calc bump (R * r) y ≤ (R * r) ^ (-(m : ℝ)) / I_c := bump_le hRr y
        _ = ((2 : ℝ) ^ d_shift / R) ^ (m : ℝ) * t ^ (-(m : ℝ)) / I_c * 1 := by
            rw [hrpow_eq, mul_one]
        _ ≤ ((2 : ℝ) ^ d_shift / R) ^ (m : ℝ) * t ^ (-(m : ℝ)) / I_c *
              (Real.exp 1 * Real.exp (-‖y‖ ^ 2 / (2 * t ^ 2))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = C_g * t ^ (-(m : ℝ)) * Real.exp (-‖y‖ ^ 2 / (2 * t ^ 2)) := by
            simp only [C_g]; ring
  have h1 : ∫ p, mollM (R * r) α p ∂ν ≤
      C_g * t ^ (-(m : ℝ)) * ∫ p, ∫ x, Real.exp (-‖p - x‖ ^ 2 / (2 * t ^ 2)) ∂α ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_mollM hRr α ν)
      ((integrable_gauss_outer ν α).const_mul _) fun p ↦ ?_
    rw [← integral_const_mul]
    have hint_b : Integrable (fun x ↦ bump (R * r) (p - x)) α := by
      refine (integrable_const ((R * r) ^ (-(m : ℝ)) / I_c)).mono'
        ((continuous_bump.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (bump_nonneg hRr _)]
      exact bump_le hRr _
    refine integral_mono hint_b ((integrable_gauss_inner α p).const_mul _) fun x ↦ ?_
    simpa only [mul_assoc] using hbump_le (p - x)
  have hswap : ∫ p, ∫ x, Real.exp (-‖p - x‖ ^ 2 / (2 * t ^ 2)) ∂α ∂ν = gE t α ν := by
    have hint_prod : Integrable (Function.uncurry
        (fun p x : E m ↦ Real.exp (-‖p - x‖ ^ 2 / (2 * t ^ 2)))) (ν.prod α) := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun q ↦ ?_)
      · exact (Real.continuous_exp.comp
          (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _)).aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    rw [integral_integral_swap hint_prod]
    unfold gE
    refine integral_congr_ae (Eventually.of_forall fun x ↦
      integral_congr_ae (Eventually.of_forall fun p ↦ ?_))
    dsimp only
    rw [norm_sub_rev]
  rw [hswap] at h1
  simpa only [J, mul_assoc] using h1

private lemma integrable_measureReal_closedBall (η : Measure (E m)) [IsFiniteMeasure η] (r : ℝ) :
    Integrable (fun p : E m ↦ η.real (Metric.closedBall p r)) η := by
  have hclosed : IsClosed {q : E m × E m | ‖q.1 - q.2‖ ≤ r} :=
    isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const
  have hsm : StronglyMeasurable
      (fun q : E m × E m ↦ Set.indicator {z : E m × E m | ‖z.1 - z.2‖ ≤ r} (fun _ ↦ (1 : ℝ)) q) :=
    stronglyMeasurable_const.indicator hclosed.measurableSet
  have heq : (fun p : E m ↦ η.real (Metric.closedBall p r)) =
      fun p : E m ↦ ∫ y, Set.indicator {z : E m × E m | ‖z.1 - z.2‖ ≤ r} (fun _ ↦ (1 : ℝ)) (p, y) ∂η := by
    ext p
    have hind : (fun y ↦ Set.indicator {z : E m × E m | ‖z.1 - z.2‖ ≤ r} (fun _ ↦ (1 : ℝ)) (p, y)) =
        Set.indicator (Metric.closedBall p r) (fun _ ↦ (1 : ℝ)) := by
      ext y
      by_cases hy : y ∈ Metric.closedBall p r
      · have hy' : ‖p - y‖ ≤ r := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        simp [Set.indicator_of_mem hy, hy']
      · have hy' : ¬ ‖p - y‖ ≤ r := by
          rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        simp [Set.indicator_of_notMem hy, hy']
    rw [hind, integral_indicator_const (1 : ℝ) measurableSet_closedBall, smul_eq_mul, mul_one]
  rw [heq]
  refine (integrable_const (η.real univ)).mono'
    hsm.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [← congr_fun heq p, Measure.real_def, Measure.real_def,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (measure_ne_top η univ) (measure_mono (Set.subset_univ _))

private lemma step6b_gE_le_of_ball_integral (η : Measure (E m)) [IsFiniteMeasure η] (i : ℕ) :
    let r := (2 : ℝ)⁻¹ ^ i
    let N : ℝ := (i : ℝ) + 1
    gE r η η ≤ N ^ (m : ℝ) * (∫ p, η.real (Metric.closedBall p r) ∂η) +
      N ^ (m : ℝ) * Real.exp (-N ^ 2 / 2) * (η.real univ) ^ 2 := by
  intro r N
  have hr : 0 < r := inv_two_pow_pos i
  have hN1 : 1 ≤ N := by simp [N]
  have hN : 0 < N := by linarith
  have hdbl := gE_doubling η (t := r / N) (T := r) (by positivity) (div_le_self hr.le hN1)
  have hratio : r / (r / N) = N := by field_simp
  rw [hratio] at hdbl
  have hinner : ∀ p : E m,
      ∫ q, Real.exp (-‖p - q‖ ^ 2 / (2 * (r / N) ^ 2)) ∂η ≤
        η.real (Metric.closedBall p r) + Real.exp (-N ^ 2 / 2) * η.real univ := by
    intro p
    have hint_ind : Integrable (Set.indicator (Metric.closedBall p r) (fun _ ↦ (1 : ℝ))) η :=
      (integrable_const (1 : ℝ)).indicator measurableSet_closedBall
    have hpt : ∀ q : E m, Real.exp (-‖p - q‖ ^ 2 / (2 * (r / N) ^ 2)) ≤
        Set.indicator (Metric.closedBall p r) (fun _ ↦ (1 : ℝ)) q + Real.exp (-N ^ 2 / 2) := by
      intro q
      by_cases hq : q ∈ Metric.closedBall p r
      · rw [Set.indicator_of_mem hq]
        have h1 : Real.exp (-‖p - q‖ ^ 2 / (2 * (r / N) ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        linarith [Real.exp_pos (-N ^ 2 / 2)]
      · rw [Set.indicator_of_notMem hq, zero_add]
        apply Real.exp_le_exp.mpr
        have hgt : r < ‖p - q‖ := by
          rw [norm_sub_rev]
          simpa [Metric.mem_closedBall, dist_eq_norm] using hq
        have hsq : r ^ 2 ≤ ‖p - q‖ ^ 2 := sq_le_sq' (by linarith) hgt.le
        have hdiv : N ^ 2 / 2 ≤ ‖p - q‖ ^ 2 / (2 * (r / N) ^ 2) := by
          have heq : N ^ 2 / 2 = r ^ 2 / (2 * (r / N) ^ 2) := by field_simp
          rw [heq]
          exact div_le_div_of_nonneg_right hsq (by positivity)
        rw [neg_div, neg_div]
        linarith
    calc ∫ q, Real.exp (-‖p - q‖ ^ 2 / (2 * (r / N) ^ 2)) ∂η
        ≤ ∫ q, (Set.indicator (Metric.closedBall p r) (fun _ ↦ (1 : ℝ)) q +
            Real.exp (-N ^ 2 / 2)) ∂η :=
          integral_mono (integrable_gauss_inner η p) (hint_ind.add (integrable_const _)) hpt
      _ = (∫ q, Set.indicator (Metric.closedBall p r) (fun _ ↦ (1 : ℝ)) q ∂η) +
            ∫ _q, Real.exp (-N ^ 2 / 2) ∂η := integral_add hint_ind (integrable_const _)
      _ = η.real (Metric.closedBall p r) + Real.exp (-N ^ 2 / 2) * η.real univ := by
          rw [integral_indicator_const (1 : ℝ) measurableSet_closedBall, smul_eq_mul, mul_one,
              integral_const, smul_eq_mul, mul_comm]
  have houter : gE (r / N) η η ≤ (∫ p, η.real (Metric.closedBall p r) ∂η) +
      Real.exp (-N ^ 2 / 2) * (η.real univ) ^ 2 := by
    calc gE (r / N) η η
        ≤ ∫ p, (η.real (Metric.closedBall p r) + Real.exp (-N ^ 2 / 2) * η.real univ) ∂η :=
          integral_mono (integrable_gauss_outer η η)
            ((integrable_measureReal_closedBall η r).add (integrable_const _)) hinner
      _ = (∫ p, η.real (Metric.closedBall p r) ∂η) +
            ∫ _p, Real.exp (-N ^ 2 / 2) * η.real univ ∂η :=
          integral_add (integrable_measureReal_closedBall η r) (integrable_const _)
      _ = (∫ p, η.real (Metric.closedBall p r) ∂η) + Real.exp (-N ^ 2 / 2) * (η.real univ) ^ 2 := by
          rw [integral_const, smul_eq_mul]; ring
  calc gE r η η ≤ N ^ (m : ℝ) * gE (r / N) η η := hdbl
    _ ≤ N ^ (m : ℝ) * ((∫ p, η.real (Metric.closedBall p r) ∂η) +
          Real.exp (-N ^ 2 / 2) * (η.real univ) ^ 2) :=
        mul_le_mul_of_nonneg_left houter (Real.rpow_nonneg hN.le _)
    _ = N ^ (m : ℝ) * (∫ p, η.real (Metric.closedBall p r) ∂η) +
          N ^ (m : ℝ) * Real.exp (-N ^ 2 / 2) * (η.real univ) ^ 2 := by ring

/-! ### Step (7): Annular piece bound at all scales -/

private lemma step7_annPiece_bound {α η : Measure (E m)} [IsFiniteMeasure η]
    {M : ℕ} {Δ δ C_SE C₆ : ℝ} (hCSE : 0 < C_SE) (hC6 : 0 < C₆)
    {i l : ℕ}
    (hSE : SE M ((2 : ℝ)⁻¹ ^ l) α ≤ C_SE * ((2 : ℝ)⁻¹ ^ l) ^ (2 * (Δ - δ)))
    (hgE : gE ((2 : ℝ)⁻¹ ^ i) η η ≤ C₆ * ((2 : ℝ)⁻¹ ^ i) ^ ((m : ℝ) - 9 * δ)) :
    let r := (2 : ℝ)⁻¹ ^ i
    let t := (2 : ℝ)⁻¹ ^ l
    annPiece M α η l ≤
      √(C_SE * C₆) * t ^ (Δ - δ) * r ^ (-(9 / 2) * δ) *
        max 1 ((r / t) ^ ((m : ℝ) / 2)) := by
  intro r t
  have hr : 0 < r := inv_two_pow_pos i
  have ht : 0 < t := inv_two_pow_pos l
  have hSE_sqrt : √(SE M t α) ≤ √C_SE * t ^ (Δ - δ) := by
    calc √(SE M t α) ≤ √(C_SE * t ^ (2 * (Δ - δ))) := Real.sqrt_le_sqrt hSE
      _ = √C_SE * √(t ^ (2 * (Δ - δ))) := Real.sqrt_mul hCSE.le _
      _ = √C_SE * t ^ (Δ - δ) := by
          have hexp : 2 * (Δ - δ) * (1 / 2 : ℝ) = Δ - δ := by ring
          rw [Real.sqrt_eq_rpow (t ^ (2 * (Δ - δ))), ← Real.rpow_mul ht.le, hexp]
  have hgE_t : t ^ (-(m : ℝ)) * gE t η η ≤ C₆ * r ^ (-9 * δ) * max 1 ((r / t) ^ (m : ℝ)) := by
    rcases le_total t r with htr | hrt
    · have h1 : gE t η η ≤ gE r η η := gE_mono_scale ht htr η η
      calc t ^ (-(m : ℝ)) * gE t η η
          ≤ t ^ (-(m : ℝ)) * (C₆ * r ^ ((m : ℝ) - 9 * δ)) :=
            mul_le_mul_of_nonneg_left (h1.trans hgE) (Real.rpow_nonneg ht.le _)
        _ = C₆ * r ^ (-9 * δ) * (r / t) ^ (m : ℝ) := by
            rw [Real.div_rpow hr.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le,
                Real.rpow_sub hr, div_eq_mul_inv, ← Real.rpow_neg hr.le]
            ring
        _ ≤ C₆ * r ^ (-9 * δ) * max 1 ((r / t) ^ (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    · have h1 : gE t η η ≤ (t / r) ^ (m : ℝ) * gE r η η := gE_doubling η hr hrt
      calc t ^ (-(m : ℝ)) * gE t η η
          ≤ t ^ (-(m : ℝ)) * ((t / r) ^ (m : ℝ) * (C₆ * r ^ ((m : ℝ) - 9 * δ))) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left hgE (Real.rpow_nonneg (by positivity) _)))
              (Real.rpow_nonneg ht.le _)
        _ = C₆ * r ^ (-9 * δ) * 1 := by
            rw [Real.div_rpow ht.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le,
                Real.rpow_sub hr, div_eq_mul_inv, ← Real.rpow_neg hr.le]
            have htc : t ^ (-(m : ℝ)) * t ^ (m : ℝ) = 1 := by
              rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
            have hrc : r ^ (-(m : ℝ)) * r ^ (m : ℝ) = 1 := by
              rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
            calc t ^ (-(m : ℝ)) * (t ^ (m : ℝ) * r ^ (-(m : ℝ)) * (C₆ * (r ^ (m : ℝ) * r ^ (-(9 * δ)))))
                = C₆ * (t ^ (-(m : ℝ)) * t ^ (m : ℝ)) * (r ^ (-(m : ℝ)) * r ^ (m : ℝ)) *
                    r ^ (-(9 * δ)) := by ring
              _ = C₆ * r ^ (-9 * δ) * 1 := by rw [htc, hrc]; ring
        _ ≤ C₆ * r ^ (-9 * δ) * max 1 ((r / t) ^ (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hsqrt_max : √(max 1 ((r / t) ^ (m : ℝ))) = max 1 ((r / t) ^ ((m : ℝ) / 2)) := by
    rcases le_total 1 ((r / t) ^ (m : ℝ)) with hle | hge
    · rw [max_eq_right hle, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ r / t)]
      have hle' : 1 ≤ (r / t) ^ ((m : ℝ) * (1 / 2)) := by
        rw [Real.rpow_mul (by positivity : 0 ≤ r / t)]
        exact Real.one_le_rpow hle (by norm_num)
      rw [max_eq_right (by convert hle' using 2; ring)]
      congr 1; ring
    · rw [max_eq_left hge, Real.sqrt_one]
      have hge' : (r / t) ^ ((m : ℝ) / 2) ≤ 1 := by
        have h1 : ((r / t) ^ (m : ℝ)) ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hge (by norm_num)
        rw [Real.one_rpow, ← Real.rpow_mul (by positivity : 0 ≤ r / t)] at h1
        convert h1 using 2; ring
      rw [max_eq_left hge']
  have hgE_sqrt : √(t ^ (-(m : ℝ)) * gE t η η) ≤
      √C₆ * r ^ (-(9 / 2) * δ) * max 1 ((r / t) ^ ((m : ℝ) / 2)) := by
    calc √(t ^ (-(m : ℝ)) * gE t η η)
        ≤ √(C₆ * r ^ (-9 * δ) * max 1 ((r / t) ^ (m : ℝ))) := Real.sqrt_le_sqrt hgE_t
      _ = √(C₆ * r ^ (-9 * δ)) * √(max 1 ((r / t) ^ (m : ℝ))) :=
          Real.sqrt_mul (by positivity) _
      _ = √C₆ * √(r ^ (-9 * δ)) * max 1 ((r / t) ^ ((m : ℝ) / 2)) := by
          rw [Real.sqrt_mul hC6.le, hsqrt_max]
      _ = √C₆ * r ^ (-(9 / 2) * δ) * max 1 ((r / t) ^ ((m : ℝ) / 2)) := by
          have hexp : (-9 * δ) * (1 / 2 : ℝ) = -(9 / 2) * δ := by ring
          rw [Real.sqrt_eq_rpow (r ^ (-9 * δ)), ← Real.rpow_mul hr.le, hexp]
  calc annPiece M α η l
      ≤ (√C_SE * t ^ (Δ - δ)) * (√C₆ * r ^ (-(9 / 2) * δ) * max 1 ((r / t) ^ ((m : ℝ) / 2))) :=
        mul_le_mul hSE_sqrt hgE_sqrt (Real.sqrt_nonneg _) (by positivity)
    _ = (√C_SE * √C₆) * t ^ (Δ - δ) * r ^ (-(9 / 2) * δ) * max 1 ((r / t) ^ ((m : ℝ) / 2)) := by
        ring
    _ = √(C_SE * C₆) * t ^ (Δ - δ) * r ^ (-(9 / 2) * δ) * max 1 ((r / t) ^ ((m : ℝ) / 2)) := by
        rw [← Real.sqrt_mul hCSE.le]

/-! ### Step (8): Tail sum bound for the annular pieces -/

private lemma step8_tail_sum_bound {α ν : Measure (E m)} [IsFiniteMeasure ν]
    {j Δ c c' κ δ C_SE C₆ C_e : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hc' : 0 < c')
    (hδ : 0 < δ) (hΔδ : 0 < Δ - δ) (hjδ : 0 < j - 6 * δ)
    (hκ1 : j + κ ≤ (1 - c) * (Δ - δ) - (m : ℝ) * c' / 2 - 11 / 2 * δ)
    (hκ2 : j + κ ≤ (1 + c') * (j - 6 * δ))
    (hCSE : 0 < C_SE) (hC6 : 0 < C₆) (hCe : 0 < C_e)
    (hSE : ∀ l : ℕ, SE (k + m) ((2 : ℝ)⁻¹ ^ l) α ≤ C_SE * ((2 : ℝ)⁻¹ ^ l) ^ (2 * (Δ - δ)))
    (he : ∀ l : ℕ, annPiece (k + m) α ν l ≤ C_e * ((2 : ℝ)⁻¹ ^ l) ^ (j - 6 * δ)) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ (i : ℕ) (η : Measure (E m)), η ≤ ν →
      gE ((2 : ℝ)⁻¹ ^ i) η η ≤ C₆ * ((2 : ℝ)⁻¹ ^ i) ^ ((m : ℝ) - 9 * δ) →
      ∑' l : ℕ, annPiece (k + m) α η (⌊(1 - c) * i⌋₊ + l) ≤
        C_tail * ((2 : ℝ)⁻¹ ^ i) ^ (j + κ) := by
  obtain ⟨C_lin, hClin, hlin⟩ := pow_add_one_le_const_mul_two_pow 1 hδ
  have hq_lt : (2 : ℝ) ^ (-(j - 6 * δ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C_first : ℝ := (1 + c') * C_lin * (√(C_SE * C₆) * (2 : ℝ) ^ (Δ - δ))
  have hCfirst : 0 < C_first := by dsimp only [C_first]; positivity
  have h1q : 0 < 1 - (2 : ℝ) ^ (-(j - 6 * δ)) := sub_pos.mpr hq_lt
  set C_second : ℝ := C_e * (1 - (2 : ℝ) ^ (-(j - 6 * δ)))⁻¹
  have hCsecond : 0 < C_second := mul_pos hCe (inv_pos.mpr h1q)
  refine ⟨C_first + C_second, add_pos hCfirst hCsecond, fun i η hη hgE ↦ ?_⟩
  haveI : IsFiniteMeasure η := isFiniteMeasure_of_le hη
  set r := (2 : ℝ)⁻¹ ^ i
  have hr : 0 < r := inv_two_pow_pos i
  set i₀ : ℕ := ⌊(1 - c) * i⌋₊
  set i₁ : ℕ := ⌊(1 + c') * i⌋₊
  have hi₀_le_i₁ : i₀ ≤ i₁ :=
    Nat.floor_mono (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  set K_split : ℕ := i₁ + 1 - i₀
  have hsplit_eq : i₀ + K_split = i₁ + 1 := by omega
  have hsum_ν : Summable (fun l : ℕ ↦ annPiece (k + m) α ν l) :=
    Summable.of_nonneg_of_le (annPiece_nonneg _ _ _) he ((summable_inv_two_rpow hjδ).mul_left C_e)
  have hsum_η : Summable (fun l : ℕ ↦ annPiece (k + m) α η (i₀ + l)) :=
    Summable.of_nonneg_of_le (fun l ↦ annPiece_nonneg _ _ _ _)
      (fun l ↦ annPiece_mono_right (k + m) α hη (i₀ + l))
      (hsum_ν.comp_injective (add_right_injective i₀))
  rw [← hsum_η.sum_add_tsum_nat_add K_split]
  -- First part: l < K_split
  have hfirst : ∑ l ∈ Finset.range K_split, annPiece (k + m) α η (i₀ + l) ≤
      C_first * r ^ (j + κ) := by
    have hterm : ∀ l ∈ Finset.range K_split,
        annPiece (k + m) α η (i₀ + l) ≤
          √(C_SE * C₆) * (2 : ℝ) ^ (Δ - δ) *
            r ^ ((1 - c) * (Δ - δ) - (m : ℝ) * c' / 2 - 9 / 2 * δ) := by
      intro l hl
      have hl_lt : l < K_split := Finset.mem_range.mp hl
      set n : ℕ := i₀ + l
      have hn_ge : i₀ ≤ n := Nat.le_add_right i₀ l
      have hn_le : n ≤ i₁ := by omega
      set t := (2 : ℝ)⁻¹ ^ n
      have ht : 0 < t := inv_two_pow_pos n
      have hstep7 := step7_annPiece_bound hCSE hC6 (hSE n) hgE
      -- Upper bound on t
      have ht_le : t ≤ 2 * r ^ (1 - c) := by
        have h1 : (1 - c) * (i : ℝ) < (i₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (i₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
        have hexp : -(n : ℝ) ≤ 1 - (1 - c) * (i : ℝ) := by linarith
        calc t = (2 : ℝ) ^ (-(n : ℝ)) := by
              change (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ))
              rw [inv_pow, Real.rpow_neg (by positivity), Real.rpow_natCast]
          _ ≤ (2 : ℝ) ^ (1 - (1 - c) * (i : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 2 * (2 : ℝ) ^ (-(i : ℝ) * (1 - c)) := by
              rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
              congr 2; ring
          _ = 2 * r ^ (1 - c) := by
              rw [show r = (2 : ℝ)⁻¹ ^ i from rfl, inv_two_pow_rpow]
      have ht_pow : t ^ (Δ - δ) ≤ (2 : ℝ) ^ (Δ - δ) * r ^ ((1 - c) * (Δ - δ)) := by
        calc t ^ (Δ - δ) ≤ (2 * r ^ (1 - c)) ^ (Δ - δ) :=
              Real.rpow_le_rpow ht.le ht_le hΔδ.le
          _ = (2 : ℝ) ^ (Δ - δ) * (r ^ (1 - c)) ^ (Δ - δ) :=
              Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _)
          _ = (2 : ℝ) ^ (Δ - δ) * r ^ ((1 - c) * (Δ - δ)) := by
              rw [← Real.rpow_mul hr.le]
      -- Upper bound on r / t
      have hrt_le : r / t ≤ r ^ (-c') := by
        have h1 : (n : ℝ) ≤ (i₁ : ℝ) := Nat.cast_le.mpr hn_le
        have h2 : (i₁ : ℝ) ≤ (1 + c') * (i : ℝ) := Nat.floor_le (by positivity)
        have hexp : (n : ℝ) - (i : ℝ) ≤ c' * (i : ℝ) := by linarith
        have hrt_eq : r / t = (2 : ℝ) ^ ((n : ℝ) - (i : ℝ)) := by
          have hr_eq : r = (2 : ℝ) ^ (-(i : ℝ)) := by
            change (2 : ℝ)⁻¹ ^ i = (2 : ℝ) ^ (-(i : ℝ))
            rw [inv_pow, Real.rpow_neg (by positivity), Real.rpow_natCast]
          have ht_eq : t = (2 : ℝ) ^ (-(n : ℝ)) := by
            change (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ))
            rw [inv_pow, Real.rpow_neg (by positivity), Real.rpow_natCast]
          rw [hr_eq, ht_eq, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        rw [hrt_eq, show r = (2 : ℝ)⁻¹ ^ i from rfl, inv_two_pow_rpow]
        have heq : -(i : ℝ) * (-c') = c' * (i : ℝ) := by ring
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      have hmax_le : max 1 ((r / t) ^ ((m : ℝ) / 2)) ≤ r ^ (-(m : ℝ) * c' / 2) := by
        refine max_le ?_ ?_
        · rw [show r = (2 : ℝ)⁻¹ ^ i from rfl, inv_two_pow_rpow]
          exact Real.one_le_rpow (by norm_num) (by
            have : -(i : ℝ) * (-(m : ℝ) * c' / 2) = (i : ℝ) * ((m : ℝ) * c' / 2) := by ring
            rw [this]; positivity)
        · calc (r / t) ^ ((m : ℝ) / 2) ≤ (r ^ (-c')) ^ ((m : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) hrt_le (by positivity)
            _ = r ^ (-(m : ℝ) * c' / 2) := by
                rw [← Real.rpow_mul hr.le]; congr 1; ring
      calc annPiece (k + m) α η n
          ≤ √(C_SE * C₆) * t ^ (Δ - δ) * r ^ (-(9 / 2) * δ) * max 1 ((r / t) ^ ((m : ℝ) / 2)) :=
            hstep7
        _ ≤ √(C_SE * C₆) * ((2 : ℝ) ^ (Δ - δ) * r ^ ((1 - c) * (Δ - δ))) *
              r ^ (-(9 / 2) * δ) * r ^ (-(m : ℝ) * c' / 2) := by
            have h1 := mul_le_mul_of_nonneg_left ht_pow (Real.sqrt_nonneg (C_SE * C₆))
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr.le (-(9 / 2) * δ))
            exact mul_le_mul h2 hmax_le (le_trans zero_le_one (le_max_left _ _)) (by positivity)
        _ = √(C_SE * C₆) * (2 : ℝ) ^ (Δ - δ) *
              (r ^ ((1 - c) * (Δ - δ)) * r ^ (-(9 / 2) * δ) * r ^ (-(m : ℝ) * c' / 2)) := by ring
        _ = √(C_SE * C₆) * (2 : ℝ) ^ (Δ - δ) *
              r ^ ((1 - c) * (Δ - δ) - (m : ℝ) * c' / 2 - 9 / 2 * δ) := by
            congr 1; rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
    have hcard : (K_split : ℝ) ≤ (1 + c') * C_lin * r ^ (-δ) := by
      have hK_le : K_split ≤ i₁ + 1 := Nat.sub_le _ _
      have hi1_le : (i₁ : ℝ) ≤ (1 + c') * (i : ℝ) := Nat.floor_le (by positivity)
      have h1 : (K_split : ℝ) ≤ (1 + c') * ((i : ℝ) + 1) := by
        have : (K_split : ℝ) ≤ (i₁ : ℝ) + 1 := by exact_mod_cast hK_le
        nlinarith
      have h2 := hlin i
      simp only [pow_one] at h2
      have hr_neg : r ^ (-δ) = (2 : ℝ) ^ ((i : ℝ) * δ) := by
        rw [show r = (2 : ℝ)⁻¹ ^ i from rfl, inv_two_pow_rpow]; congr 1; ring
      rw [hr_neg]
      calc (K_split : ℝ) ≤ (1 + c') * ((i : ℝ) + 1) := h1
        _ ≤ (1 + c') * (C_lin * (2 : ℝ) ^ ((i : ℝ) * δ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 + c') * C_lin * (2 : ℝ) ^ ((i : ℝ) * δ) := by ring
    calc ∑ l ∈ Finset.range K_split, annPiece (k + m) α η (i₀ + l)
        ≤ ∑ _l ∈ Finset.range K_split,
            √(C_SE * C₆) * (2 : ℝ) ^ (Δ - δ) *
              r ^ ((1 - c) * (Δ - δ) - (m : ℝ) * c' / 2 - 9 / 2 * δ) :=
          Finset.sum_le_sum hterm
      _ = (K_split : ℝ) * (√(C_SE * C₆) * (2 : ℝ) ^ (Δ - δ) *
            r ^ ((1 - c) * (Δ - δ) - (m : ℝ) * c' / 2 - 9 / 2 * δ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((1 + c') * C_lin * r ^ (-δ)) * (√(C_SE * C₆) * (2 : ℝ) ^ (Δ - δ) *
            r ^ ((1 - c) * (Δ - δ) - (m : ℝ) * c' / 2 - 9 / 2 * δ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_first * (r ^ (-δ) * r ^ ((1 - c) * (Δ - δ) - (m : ℝ) * c' / 2 - 9 / 2 * δ)) := by
          simp only [C_first]; ring
      _ = C_first * r ^ ((1 - c) * (Δ - δ) - (m : ℝ) * c' / 2 - 11 / 2 * δ) := by
          congr 1; rw [← Real.rpow_add hr]; congr 1; ring
      _ ≤ C_first * r ^ (j + κ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_inv_two_pow i hκ1) hCfirst.le
  -- Second part: l ≥ K_split
  have hsecond : ∑' l : ℕ, annPiece (k + m) α η (i₀ + (l + K_split)) ≤ C_second * r ^ (j + κ) := by
    have hidx : ∀ l : ℕ, i₀ + (l + K_split) = (i₁ + 1) + l := fun l ↦ by omega
    simp_rw [hidx]
    have hdom : ∀ l : ℕ, annPiece (k + m) α η ((i₁ + 1) + l) ≤
        C_e * ((2 : ℝ)⁻¹ ^ (i₁ + 1)) ^ (j - 6 * δ) * ((2 : ℝ) ^ (-(j - 6 * δ))) ^ l := by
      intro l
      calc annPiece (k + m) α η ((i₁ + 1) + l)
          ≤ annPiece (k + m) α ν ((i₁ + 1) + l) := annPiece_mono_right _ _ hη _
        _ ≤ C_e * ((2 : ℝ)⁻¹ ^ ((i₁ + 1) + l)) ^ (j - 6 * δ) := he _
        _ = C_e * ((2 : ℝ)⁻¹ ^ (i₁ + 1)) ^ (j - 6 * δ) * ((2 : ℝ) ^ (-(j - 6 * δ))) ^ l := by
            rw [pow_add, Real.mul_rpow (inv_two_pow_pos _).le (inv_two_pow_pos _).le,
                inv_two_pow_rpow_eq_pow l, mul_assoc]
    have hsum_dom : Summable (fun l : ℕ ↦
        C_e * ((2 : ℝ)⁻¹ ^ (i₁ + 1)) ^ (j - 6 * δ) * ((2 : ℝ) ^ (-(j - 6 * δ))) ^ l) :=
      (summable_geometric_of_lt_one (by positivity) hq_lt).mul_left _
    have hsum_tail : Summable (fun l : ℕ ↦ annPiece (k + m) α η ((i₁ + 1) + l)) :=
      Summable.of_nonneg_of_le (fun _ ↦ annPiece_nonneg _ _ _ _) hdom hsum_dom
    have htsum_le : ∑' l : ℕ, annPiece (k + m) α η ((i₁ + 1) + l) ≤
        C_second * ((2 : ℝ)⁻¹ ^ (i₁ + 1)) ^ (j - 6 * δ) := by
      calc ∑' l : ℕ, annPiece (k + m) α η ((i₁ + 1) + l)
          ≤ ∑' l : ℕ, C_e * ((2 : ℝ)⁻¹ ^ (i₁ + 1)) ^ (j - 6 * δ) *
              ((2 : ℝ) ^ (-(j - 6 * δ))) ^ l :=
            hsum_tail.tsum_le_tsum hdom hsum_dom
        _ = C_e * ((2 : ℝ)⁻¹ ^ (i₁ + 1)) ^ (j - 6 * δ) *
              ∑' l : ℕ, ((2 : ℝ) ^ (-(j - 6 * δ))) ^ l := tsum_mul_left
        _ = C_e * ((2 : ℝ)⁻¹ ^ (i₁ + 1)) ^ (j - 6 * δ) *
              (1 - (2 : ℝ) ^ (-(j - 6 * δ)))⁻¹ := by
            rw [tsum_geometric_of_lt_one (by positivity) hq_lt]
        _ = C_second * ((2 : ℝ)⁻¹ ^ (i₁ + 1)) ^ (j - 6 * δ) := by simp only [C_second]; ring
    have hi1_pow : ((2 : ℝ)⁻¹ ^ (i₁ + 1)) ^ (j - 6 * δ) ≤ r ^ (j + κ) := by
      have hlt : (1 + c') * (i : ℝ) < (i₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hexp : -(((i₁ + 1 : ℕ) : ℝ)) * (j - 6 * δ) ≤ -(i : ℝ) * ((1 + c') * (j - 6 * δ)) := by
        push_cast; nlinarith
      calc ((2 : ℝ)⁻¹ ^ (i₁ + 1)) ^ (j - 6 * δ)
          = (2 : ℝ) ^ (-(((i₁ + 1 : ℕ) : ℝ)) * (j - 6 * δ)) := inv_two_pow_rpow _ _
        _ ≤ (2 : ℝ) ^ (-(i : ℝ) * ((1 + c') * (j - 6 * δ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = r ^ ((1 + c') * (j - 6 * δ)) := (inv_two_pow_rpow i _).symm
        _ ≤ r ^ (j + κ) := rpow_le_rpow_of_inv_two_pow i hκ2
    exact htsum_le.trans (mul_le_mul_of_nonneg_left hi1_pow hCsecond.le)
  calc (∑ l ∈ Finset.range K_split, annPiece (k + m) α η (i₀ + l)) +
        ∑' l : ℕ, annPiece (k + m) α η (i₀ + (l + K_split))
      ≤ C_first * r ^ (j + κ) + C_second * r ^ (j + κ) := add_le_add hfirst hsecond
    _ = (C_first + C_second) * r ^ (j + κ) := by ring

/-! ### Step (9): Mollified low-pass difference bound -/

private lemma integrable_bump_sub_mul {r : ℝ} (hr : 0 < r) (p : E m) {h : E m → ℝ}
    (hh : Continuous h) : Integrable (fun y : E m ↦ bump r (p - y) * h y) := by
  refine ((continuous_bump.comp (continuous_const.sub continuous_id)).mul hh).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (√2 * r)) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  by_contra hlt
  push_neg at hlt
  exact hy (by change bump r (p - y) * h y = 0; rw [bump_eq_zero_of_norm_ge hr hlt.le, zero_mul])

private lemma integrable_moll_of_continuous_bounded {ρ : ℝ} (hρ : 0 < ρ) {f : E m → ℝ}
    (hf_cont : Continuous f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B)
    (η : Measure (E m)) [IsFiniteMeasure η] :
    Integrable (moll ρ f) η := by
  have hcont_prod : Continuous (fun q : E m × E m ↦ bump ρ (q.1 - q.2) * f q.2) :=
    (continuous_bump.comp (continuous_fst.sub continuous_snd)).mul (hf_cont.comp continuous_snd)
  have hint_bump : Integrable (bump (m := m) ρ) :=
    continuous_bump.integrable_of_hasCompactSupport (hasCompactSupport_bump hρ)
  set I_b : ℝ := ∫ y : E m, bump ρ y
  refine (integrable_const (B * I_b)).mono'
    hcont_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  have hint_shift : Integrable (fun y : E m ↦ bump ρ (p - y)) :=
    hint_bump.comp_sub_left p
  calc ‖moll ρ f p‖
      ≤ ∫ y, ‖bump ρ (p - y) * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * bump ρ (p - y) := by
        refine integral_mono (integrable_bump_sub_mul hρ p hf_cont).norm (hint_shift.const_mul B)
          fun y ↦ ?_
        rw [norm_mul, Real.norm_of_nonneg (bump_nonneg hρ _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB y) (bump_nonneg hρ _)
    _ = B * ∫ y, bump ρ (p - y) := integral_const_mul _ _
    _ = B * I_b := by rw [integral_sub_left_eq_self (bump (m := m) ρ) volume p]

private lemma moll_sub_of_continuous {ρ : ℝ} (hρ : 0 < ρ) {f g : E m → ℝ}
    (hf : Continuous f) (hg : Continuous g) (p : E m) :
    moll ρ f p - moll ρ g p = moll ρ (fun q ↦ f q - g q) p := by
  unfold moll
  rw [← integral_sub (integrable_bump_sub_mul hρ p hf) (integrable_bump_sub_mul hρ p hg)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ (mul_sub _ _ _).symm)

private lemma step9_moll_diff_bound (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α ν η : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure ν], η ≤ ν →
        Summable (fun l : ℕ ↦ annPiece M α ν l) →
        ∀ (ρ : ℝ) (i₀ : ℕ), 0 < ρ →
          ∫ p, |mollM ρ α p - moll ρ (lowPass ((2 : ℝ)⁻¹ ^ i₀) α) p| ∂η ≤
            C * ∑' l : ℕ, annPiece M α η (i₀ + l) := by
  obtain ⟨C, hC0, hC⟩ := moll_lowPass_diff_integral m M
  obtain ⟨C_s, _, hCs⟩ := lowPass_smooth m 0
  refine ⟨C, hC0, fun α ν η _ _ hη hsum_ν ρ i₀ hρ ↦ ?_⟩
  haveI : IsFiniteMeasure η := isFiniteMeasure_of_le hη
  set L : ℕ → E m → ℝ := fun n ↦ lowPass ((2 : ℝ)⁻¹ ^ n) α
  set D : ℕ → E m → ℝ := fun n q ↦ L (n + 1) q - L n q
  have hL_smooth : ∀ n : ℕ, Continuous (L n) ∧
      ∃ B : ℝ, ∀ p : E m, ‖L n p‖ ≤ B := by
    intro n
    obtain ⟨hcd, hbd⟩ := hCs α ((2 : ℝ)⁻¹ ^ n) (inv_two_pow_pos n)
    refine ⟨hcd.continuous, C_s * ((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ) - (0 : ℕ)) * α.real univ, fun p ↦ ?_⟩
    simpa only [norm_iteratedFDeriv_zero] using hbd p
  have hmoll_L_int : ∀ n : ℕ, Integrable (moll ρ (L n)) η := fun n ↦ by
    obtain ⟨hcont, B, hB⟩ := hL_smooth n
    exact integrable_moll_of_continuous_bounded hρ hcont hB η
  have hmoll_D_int : ∀ n : ℕ, Integrable (fun p ↦ |moll ρ (D n) p|) η := fun n ↦ by
    have heq : (fun p ↦ |moll ρ (D n) p|) = fun p ↦ |moll ρ (L (n + 1)) p - moll ρ (L n) p| := by
      ext p
      rw [moll_sub_of_continuous hρ (hL_smooth (n + 1)).1 (hL_smooth n).1 p]
    rw [heq]
    exact ((hmoll_L_int (n + 1)).sub (hmoll_L_int n)).abs
  have hsum_η : Summable (fun l : ℕ ↦ annPiece M α η (i₀ + l)) :=
    Summable.of_nonneg_of_le (fun _ ↦ annPiece_nonneg _ _ _ _)
      (fun l ↦ annPiece_mono_right M α hη (i₀ + l))
      (hsum_ν.comp_injective (add_right_injective i₀))
  -- Telescoping bound at each finite stage N
  have hN_bound : ∀ N : ℕ,
      ∫⁻ p, ENNReal.ofReal |moll ρ (L (i₀ + N)) p - moll ρ (L i₀) p| ∂η ≤
        ENNReal.ofReal (C * ∑' l : ℕ, annPiece M α η (i₀ + l)) := by
    intro N
    have hpt : ∀ p : E m,
        |moll ρ (L (i₀ + N)) p - moll ρ (L i₀) p| ≤
          ∑ l ∈ Finset.range N, |moll ρ (D (i₀ + l)) p| := by
      intro p
      have htel : moll ρ (L (i₀ + N)) p - moll ρ (L i₀) p =
          ∑ l ∈ Finset.range N, moll ρ (D (i₀ + l)) p := by
        have h1 := Finset.sum_range_sub (fun l ↦ moll ρ (L (i₀ + l)) p) N
        simp only [add_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hadd : i₀ + (l + 1) = (i₀ + l) + 1 := by omega
        rw [hadd, moll_sub_of_continuous hρ (hL_smooth _).1 (hL_smooth _).1 p]
      rw [htel]
      exact Finset.abs_sum_le_sum_abs _ _
    have hint_lhs : Integrable (fun p ↦ |moll ρ (L (i₀ + N)) p - moll ρ (L i₀) p|) η :=
      ((hmoll_L_int (i₀ + N)).sub (hmoll_L_int i₀)).abs
    have hreal_le : ∫ p, |moll ρ (L (i₀ + N)) p - moll ρ (L i₀) p| ∂η ≤
        C * ∑' l : ℕ, annPiece M α η (i₀ + l) := by
      calc ∫ p, |moll ρ (L (i₀ + N)) p - moll ρ (L i₀) p| ∂η
          ≤ ∫ p, ∑ l ∈ Finset.range N, |moll ρ (D (i₀ + l)) p| ∂η :=
            integral_mono hint_lhs
              (integrable_finset_sum_aux (Finset.range N) fun l _ ↦ hmoll_D_int (i₀ + l)) hpt
        _ = ∑ l ∈ Finset.range N, ∫ p, |moll ρ (D (i₀ + l)) p| ∂η :=
            integral_finset_sum_aux (Finset.range N) fun l _ ↦ hmoll_D_int (i₀ + l)
        _ ≤ ∑ l ∈ Finset.range N, C * annPiece M α η (i₀ + l) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have hhalf : (2 : ℝ)⁻¹ ^ (i₀ + l + 1) = ((2 : ℝ)⁻¹ ^ (i₀ + l)) / 2 := by
              rw [pow_succ, div_eq_mul_inv]
            have hstep := hC α η ((2 : ℝ)⁻¹ ^ (i₀ + l)) ρ (inv_two_pow_pos _) hρ
            have hDeq : D (i₀ + l) = fun q ↦
                lowPass (((2 : ℝ)⁻¹ ^ (i₀ + l)) / 2) α q - lowPass ((2 : ℝ)⁻¹ ^ (i₀ + l)) α q := by
              ext q; simp only [D, L, hhalf]
            rw [hDeq]
            simpa only [annPiece, mul_assoc] using hstep
        _ = C * ∑ l ∈ Finset.range N, annPiece M α η (i₀ + l) := by rw [Finset.mul_sum]
        _ ≤ C * ∑' l : ℕ, annPiece M α η (i₀ + l) :=
            mul_le_mul_of_nonneg_left
              (hsum_η.sum_le_tsum (Finset.range N) fun l _ ↦ annPiece_nonneg _ _ _ _) hC0
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  -- Pass to the limit using Fatou's lemma
  have hlim_pt : ∀ p : E m,
      ENNReal.ofReal |mollM ρ α p - moll ρ (L i₀) p| =
        liminf (fun N : ℕ ↦ ENNReal.ofReal |moll ρ (L (i₀ + N)) p - moll ρ (L i₀) p|) atTop := by
    intro p
    have hadd : Tendsto (fun N : ℕ ↦ i₀ + N) atTop atTop := by
      convert tendsto_add_atTop_nat i₀ using 1
      ext N; exact add_comm i₀ N
    have ht1 : Tendsto (fun N : ℕ ↦ moll ρ (L (i₀ + N)) p) atTop (𝓝 (mollM ρ α p)) :=
      (moll_lowPass_tendsto α hρ p).comp hadd
    have ht2 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal |moll ρ (L (i₀ + N)) p - moll ρ (L i₀) p|)
        atTop (𝓝 (ENNReal.ofReal |mollM ρ α p - moll ρ (L i₀) p|)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_abs.continuousAt.tendsto).comp (ht1.sub tendsto_const_nhds))
    exact ht2.liminf_eq.symm
  have hfatou : ∫⁻ p, ENNReal.ofReal |mollM ρ α p - moll ρ (L i₀) p| ∂η ≤
      ENNReal.ofReal (C * ∑' l : ℕ, annPiece M α η (i₀ + l)) := by
    calc ∫⁻ p, ENNReal.ofReal |mollM ρ α p - moll ρ (L i₀) p| ∂η
        = ∫⁻ p, liminf (fun N : ℕ ↦
            ENNReal.ofReal |moll ρ (L (i₀ + N)) p - moll ρ (L i₀) p|) atTop ∂η := by
          simp_rw [hlim_pt]
      _ ≤ liminf (fun N : ℕ ↦
            ∫⁻ p, ENNReal.ofReal |moll ρ (L (i₀ + N)) p - moll ρ (L i₀) p| ∂η) atTop :=
          lintegral_liminf_le' fun N ↦
            ENNReal.measurable_ofReal.comp_aemeasurable
              ((hmoll_L_int (i₀ + N)).sub (hmoll_L_int i₀)).abs.aemeasurable
      _ ≤ ENNReal.ofReal (C * ∑' l : ℕ, annPiece M α η (i₀ + l)) :=
          Filter.liminf_le_of_frequently_le (Eventually.of_forall hN_bound).frequently
  have hint_diff : Integrable (fun p ↦ |mollM ρ α p - moll ρ (L i₀) p|) η :=
    ((integrable_mollM hρ α η).sub (hmoll_L_int i₀)).abs
  have hrhs_nn : 0 ≤ C * ∑' l : ℕ, annPiece M α η (i₀ + l) :=
    mul_nonneg hC0 (tsum_nonneg fun _ ↦ annPiece_nonneg _ _ _ _)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
      ofReal_integral_eq_lintegral_ofReal hint_diff (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact hfatou

/-! ### Main definitions and theorem -/

/-- The output of the first two parts of Section 6 at one scale `r = 2^{-i}`, with the coarser scale
`t₀ = 2^{-⌊(1-c) i⌋}`, `j = d₀ - m - k/2`, and loss `δ₁`. -/
def MidScale (α : Measure (E m)) (j c κ δ₁ R C₀ : ℝ) (i : ℕ) : Prop :=
  ∃ η : Measure (E m), IsFiniteMeasure η ∧ η (Metric.closedBall 0 R)ᶜ = 0 ∧
    ((2 : ℝ)⁻¹ ^ i) ^ δ₁ ≤ η.real univ ∧
    gE ((2 : ℝ)⁻¹ ^ i) η η ≤ C₀ * ((2 : ℝ)⁻¹ ^ i) ^ ((m : ℝ) - δ₁) ∧
    (∀ p, ((2 : ℝ)⁻¹ ^ i) ^ (j + δ₁ - m) * η.real (Metric.closedBall p ((2 : ℝ)⁻¹ ^ i)) ≤
      C₀ * mollM (R * (2 : ℝ)⁻¹ ^ i) α p) ∧
    ∫ p, |lowPass ((2 : ℝ)⁻¹ ^ ⌊(1 - c) * i⌋₊) α p| ∂η ≤ C₀ * ((2 : ℝ)⁻¹ ^ i) ^ (j + κ) ∧
    ∫ p, |mollM (R * (2 : ℝ)⁻¹ ^ i) α p -
        moll (R * (2 : ℝ)⁻¹ ^ i) (lowPass ((2 : ℝ)⁻¹ ^ ⌊(1 - c) * i⌋₊) α) p| ∂η ≤
      C₀ * ((2 : ℝ)⁻¹ ^ i) ^ (j + κ)

/-- For an intermediate exponent every good matrix has infinitely many such scales. -/
theorem mid_scales (hk : 1 ≤ k) (hm : 1 ≤ m) {d₀ : ℝ} (h1 : (m : ℝ) + k / 2 < d₀)
    (h2 : d₀ < m + k) :
    ∃ c κ : ℝ, 0 < c ∧ c < 1 / 2 ∧ 0 < κ ∧ ∀ δ₁ : ℝ, 0 < δ₁ → ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      ∀ (K : Set (Z k m)) (μ σ : Measure (Z k m)) (A : Mat k m) (s C : ℝ) (j₀ : ℕ),
        (m : ℝ) + k / 2 - δ ≤ s → OneMatrix K μ σ A s (d₀ - δ) (d₀ + δ) δ C j₀ →
        ∃ R C₀ : ℝ, 1 ≤ R ∧ ∃ᶠ i : ℕ in atTop,
          MidScale (μ.map (PA A)) (d₀ - m - k / 2) c κ δ₁ R C₀ i := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hkm : 1 ≤ k + m := by omega
  set j : ℝ := d₀ - m - k / 2
  set Δ : ℝ := (d₀ - m) / 2
  have hj : 0 < j := by simp only [j]; linarith
  have hΔj : 0 < Δ - j := by simp only [Δ, j]; linarith
  have hΔ : 0 < Δ := by linarith
  set c : ℝ := min (1 / 4) ((Δ - j) / (4 * Δ))
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_lt : c < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hc1 : c < 1 := by linarith
  have hcΔ : c * Δ ≤ (Δ - j) / 4 := by
    have hle : c ≤ (Δ - j) / (4 * Δ) := min_le_right _ _
    calc c * Δ ≤ (Δ - j) / (4 * Δ) * Δ := mul_le_mul_of_nonneg_right hle hΔ.le
      _ = (Δ - j) / 4 := by field_simp
  set c' : ℝ := (Δ - j) / (2 * (m : ℝ))
  have hc'0 : 0 < c' := by positivity
  have hmc' : (m : ℝ) * c' / 2 = (Δ - j) / 4 := by simp only [c']; field_simp; ring
  set κ : ℝ := min ((Δ - j) / 4) (c' * j / 2)
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  refine ⟨c, κ, hc0, hc_lt, hκ0, fun δ₁ hδ₁ ↦ ?_⟩
  set δ : ℝ := min (min (min (1 / 8) (δ₁ / 10)) (min (j / 12) ((Δ - j) / 32)))
    (c' * j / (16 * (1 + c')))
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (by positivity) (by positivity))) (by positivity)
  have hδ_18 : δ ≤ 1 / 8 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_lt14 : δ < 1 / 4 := by linarith
  have hδ_δ1 : δ ≤ δ₁ / 10 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_j12 : δ ≤ j / 12 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_Δj : δ ≤ (Δ - j) / 32 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ_c' : δ ≤ c' * j / (16 * (1 + c')) := min_le_right _ _
  have h9δ : 9 * δ ≤ δ₁ := by linarith
  have h2δ : 2 * δ ≤ δ₁ := by linarith
  have hδ_le_δ1 : δ ≤ δ₁ := by linarith
  have hj6δ : 0 < j - 6 * δ := by linarith
  have hΔδ : 0 < Δ - δ := by linarith
  have hd_gt_m : (m : ℝ) < d₀ - δ := by simp only [j] at hδ_j12; linarith
  have hκ1 : j + κ ≤ (1 - c) * (Δ - δ) - (m : ℝ) * c' / 2 - 11 / 2 * δ := by
    have hκ_le : κ ≤ (Δ - j) / 4 := min_le_left _ _
    have h1c : (1 - c) * Δ - (m : ℝ) * c' / 2 ≥ j + (Δ - j) / 2 := by
      have : (1 - c) * Δ = Δ - c * Δ := by ring
      linarith
    have hδ_term : (1 - c) * δ + 11 / 2 * δ ≤ 7 * δ := by nlinarith
    have h7δ : 7 * δ ≤ (Δ - j) / 4 := by linarith
    have hexp : (1 - c) * (Δ - δ) - (m : ℝ) * c' / 2 - 11 / 2 * δ =
        ((1 - c) * Δ - (m : ℝ) * c' / 2) - ((1 - c) * δ + 11 / 2 * δ) := by ring
    linarith
  have hκ2 : j + κ ≤ (1 + c') * (j - 6 * δ) := by
    have hκ_le : κ ≤ c' * j / 2 := min_le_right _ _
    have hmul : 6 * (1 + c') * δ ≤ c' * j / 2 := by
      have hpos : (0 : ℝ) < 1 + c' := by positivity
      calc 6 * (1 + c') * δ ≤ 6 * (1 + c') * (c' * j / (16 * (1 + c'))) :=
            mul_le_mul_of_nonneg_left hδ_c' (by positivity)
        _ = 6 / 16 * (c' * j) := by field_simp
        _ ≤ c' * j / 2 := by nlinarith [mul_pos hc'0 hj]
    nlinarith
  refine ⟨δ, hδ_pos, hδ_lt14, fun K μ σ A s C j₀ hs hOM ↦ ?_⟩
  haveI := hOM.finite_source
  haveI := hOM.finite_test
  set α := μ.map (PA A)
  set ν := σ.map (PA A)
  haveI : IsFiniteMeasure α := isFiniteMeasure_map_of_measurable μ (measurable_PA A)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_map_of_measurable σ (measurable_PA A)
  -- Step (1): correlation bound
  obtain ⟨hβ0, hβm, Cβ, hCβ, hβ⟩ := step1_corr_bound hk hm hδ_pos hd_gt_m hOM
  set b₀ : ℝ := (d₀ - δ) + 2 * s - 2 * (k + m) - 5 * δ
  set β : ℝ := max 0 b₀
  have hb₀_ge : d₀ - k - 8 * δ ≤ b₀ := by simp only [b₀]; linarith
  have hα_ge : j - 6 * δ ≤ ((d₀ - δ) + β - 2 * m) / 2 - δ := by
    have hle : b₀ ≤ β := le_max_right _ _
    simp only [j]
    linarith
  -- Step (2): pairing bound and tendsto 0
  obtain ⟨C_J, hCJ, hJ⟩ := step2_pairing_bound hk hm hδ_pos hd_gt_m hOM hβ0 hβm hβ
  have hJ_6δ : ∀ i : ℕ, J ((2 : ℝ)⁻¹ ^ i) α ν ≤ C_J * ((2 : ℝ)⁻¹ ^ i) ^ (j - 6 * δ) := fun i ↦
    (hJ i).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_inv_two_pow i hα_ge) hCJ.le)
  have hJ_tendsto : Tendsto (fun i : ℕ ↦ J ((2 : ℝ)⁻¹ ^ i) α ν) atTop (𝓝 0) :=
    step2_pairing_tendsto hj6δ hJ_6δ
  -- Step (3): SE bound and summability of annular pieces
  obtain ⟨C_SE, hCSE, hSE⟩ := step3_SE_bound hOM.compact hOM.source_carrier hOM.source_good hδ_pos
  have hSE_Δ : ∀ l : ℕ, SE (k + m) ((2 : ℝ)⁻¹ ^ l) α ≤
      C_SE * ((2 : ℝ)⁻¹ ^ l) ^ (2 * (Δ - δ)) := by
    intro l
    have hexp : (d₀ - δ) - m - δ = 2 * (Δ - δ) := by simp only [Δ]; ring
    simpa only [hexp] using hSE l
  have he_exp : j - 6 * δ ≤ ((d₀ - δ) - m - δ) / 2 + (β - m) / 2 := by
    have hle : b₀ ≤ β := le_max_right _ _
    simp only [j]
    linarith
  have he_bound : ∀ l : ℕ, annPiece (k + m) α ν l ≤
      √(C_SE * Cβ) * ((2 : ℝ)⁻¹ ^ l) ^ (j - 6 * δ) :=
    step3_annPiece_bound hCSE hCβ he_exp hSE hβ
  have hsum_ν : Summable (fun l : ℕ ↦ annPiece (k + m) α ν l) :=
    Summable.of_nonneg_of_le (annPiece_nonneg _ _ _) he_bound
      ((summable_inv_two_rpow hj6δ).mul_left _)
  -- Step (4): carrier ball and radius R
  obtain ⟨F, hF, _, hσF⟩ := hOM.test_carrier
  obtain ⟨R_F, hRF⟩ := (hF.image (continuous_PA A)).isBounded.subset_closedBall (0 : E m)
  set R : ℝ := max 1 (max R_F (1 + ‖PA_clm A‖ * √((k + m : ℕ) : ℝ)))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_RF : R_F ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_lip : 1 + ‖PA_clm A‖ * √((k + m : ℕ) : ℝ) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  -- Step (5): mollM lower bound
  obtain ⟨C₅, hC5, hmoll_low⟩ := step5_mollM_lower hkm hOM hF hσF hR_lip
  -- Step (6): gE bound via shift d_shift
  obtain ⟨d_shift, hd_shift_gt⟩ := exists_nat_gt R
  have hd_shift : R ≤ (2 : ℝ) ^ d_shift := by
    have hlt : (d_shift : ℝ) < (2 : ℝ) ^ d_shift := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  set I_c : ℝ := ∫ ξ : E m, cutoff ξ
  have hIc : 0 < I_c := integral_cutoff_pos m
  set C_g : ℝ := ((2 : ℝ) ^ d_shift / R) ^ (m : ℝ) * Real.exp 1 / I_c
  have hCg_pos : 0 < C_g := by
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    dsimp only [C_g]; positivity
  set C₆a : ℝ := C₅ * C_g * C_J * (2 : ℝ) ^ ((d_shift : ℝ) * (j - 6 * δ))
  obtain ⟨C_poly, hCpoly, hpoly⟩ := pow_add_one_le_const_mul_two_pow m hδ_pos
  obtain ⟨C_gtail, hCgtail, hgtail⟩ := gaussian_tail_bound m
  set C₆ : ℝ := C_poly * C₆a + C_gtail * (ν.real univ) ^ 2
  have hC6 : 0 < C₆ := by
    have : 0 < C_poly * C₆a := by positivity
    have : 0 ≤ C_gtail * (ν.real univ) ^ 2 := by positivity
    linarith
  -- Step (8): tail sum bound & lowPass_tail
  obtain ⟨C_tail, hCtail, htail⟩ := step8_tail_sum_bound hc0 hc1 hc'0 hδ_pos hΔδ hj6δ hκ1 hκ2
    hCSE hC6 (Real.sqrt_pos.mpr (mul_pos hCSE hCβ)) hSE_Δ he_bound
  obtain ⟨C_lp, hClp, hlp⟩ := lowPass_tail m (k + m)
  -- Step (9): mollified low-pass difference bound
  obtain ⟨C_md, hCmd, hmd⟩ := step9_moll_diff_bound (k + m)
  -- Final constant C₀
  set C₀ : ℝ := max (max C₆ C₅) (max (C_lp * C_tail) (C_md * C_tail))
  refine ⟨R, C₀, hR1, ?_⟩
  have hfreq := (step4_frequently_heavy hδ_pos hOM).and_eventually (eventually_ge_atTop d_shift)
  refine hfreq.mono fun i ⟨hheavy, hi_ge⟩ ↦ ?_
  set r := (2 : ℝ)⁻¹ ^ i
  have hr : 0 < r := inv_two_pow_pos i
  set τ := σ.restrict (heavy μ i (d₀ + δ))
  set η := τ.map (PA A)
  have hτ_le : τ ≤ σ := Measure.restrict_le_self
  have hη_le : η ≤ ν := Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.map_apply (measurable_PA A) hs, Measure.map_apply (measurable_PA A) hs]
    exact hτ_le _
  haveI : IsFiniteMeasure η := isFiniteMeasure_of_le hη_le
  -- Field 0: support in closedBall 0 R
  have hη_supp : η (Metric.closedBall 0 R)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_PA A) measurableSet_closedBall.compl]
    have hsub : PA A ⁻¹' (Metric.closedBall 0 R)ᶜ ⊆ Fᶜ := by
      intro z hz hzF
      apply hz
      have h1 : PA A z ∈ Metric.closedBall 0 R_F := hRF ⟨z, hzF, rfl⟩
      exact Metric.closedBall_subset_closedBall hR_RF h1
    exact le_antisymm ((hτ_le _).trans (le_of_eq (measure_mono_null hsub hσF))) zero_le
  -- Field 1: total mass lower bound
  have hη_mass : r ^ δ₁ ≤ η.real univ := by
    have heq : η.real univ = τ.real univ := by
      rw [Measure.real_def, Measure.real_def,
          Measure.map_apply (measurable_PA A) MeasurableSet.univ, Set.preimage_univ]
    rw [heq]
    exact (rpow_le_rpow_of_inv_two_pow i hδ_le_δ1).trans hheavy
  -- Field 3 (sharper exponent j + 2δ)
  have hps_le : (d₀ + δ) - s - m ≤ j + 2 * δ - m := by simp only [j]; linarith
  have hmoll_j2δ : ∀ p : E m,
      r ^ (j + 2 * δ - m) * η.real (Metric.closedBall p r) ≤ C₅ * mollM (R * r) α p := fun p ↦ by
    calc r ^ (j + 2 * δ - m) * η.real (Metric.closedBall p r)
        ≤ r ^ ((d₀ + δ) - s - m) * η.real (Metric.closedBall p r) :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow_of_inv_two_pow i hps_le)
            (measure_real_nonneg η _)
      _ ≤ C₅ * mollM (R * r) α p := hmoll_low i p
  have hfield3 : ∀ p : E m,
      r ^ (j + δ₁ - m) * η.real (Metric.closedBall p r) ≤ C₀ * mollM (R * r) α p := fun p ↦ by
    have hmoll_nn : 0 ≤ mollM (R * r) α p :=
      integral_nonneg fun _ ↦ bump_nonneg (mul_pos (lt_of_lt_of_le zero_lt_one hR1) hr) _
    calc r ^ (j + δ₁ - m) * η.real (Metric.closedBall p r)
        ≤ r ^ (j + 2 * δ - m) * η.real (Metric.closedBall p r) :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow_of_inv_two_pow i (by linarith))
            (measure_real_nonneg η _)
      _ ≤ C₅ * mollM (R * r) α p := hmoll_j2δ p
      _ ≤ C₀ * mollM (R * r) α p :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hmoll_nn
  -- Field 2: gE r η η bound
  have hball_int : ∫ p, η.real (Metric.closedBall p r) ∂η ≤ C₆a * r ^ ((m : ℝ) - 8 * δ) := by
    have hRr : 0 < R * r := mul_pos (lt_of_lt_of_le zero_lt_one hR1) hr
    have hint_moll : ∫ p, mollM (R * r) α p ∂η ≤ C_g * C_J * (2 : ℝ) ^ ((d_shift : ℝ) * (j - 6 * δ)) *
        r ^ (j - 6 * δ) := by
      have h1 : ∫ p, mollM (R * r) α p ∂η ≤ ∫ p, mollM (R * r) α p ∂ν :=
        integral_le_of_measure_le hη_le (fun _ ↦ integral_nonneg fun _ ↦ bump_nonneg hRr _)
          (integrable_mollM hRr α ν)
      have h2 := step6a_integral_mollM_le_J α ν hR1 hd_shift hi_ge
      have h3 := hJ_6δ (i - d_shift)
      have hpow_shift : ((2 : ℝ)⁻¹ ^ (i - d_shift)) ^ (j - 6 * δ) =
          (2 : ℝ) ^ ((d_shift : ℝ) * (j - 6 * δ)) * r ^ (j - 6 * δ) := by
        rw [inv_two_pow_rpow, show r = (2 : ℝ)⁻¹ ^ i from rfl, inv_two_pow_rpow,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        rw [Nat.cast_sub hi_ge]
        ring
      calc ∫ p, mollM (R * r) α p ∂η
          ≤ ∫ p, mollM (R * r) α p ∂ν := h1
        _ ≤ C_g * J ((2 : ℝ)⁻¹ ^ (i - d_shift)) α ν := h2
        _ ≤ C_g * (C_J * ((2 : ℝ)⁻¹ ^ (i - d_shift)) ^ (j - 6 * δ)) :=
            mul_le_mul_of_nonneg_left h3 hCg_pos.le
        _ = C_g * C_J * (2 : ℝ) ^ ((d_shift : ℝ) * (j - 6 * δ)) * r ^ (j - 6 * δ) := by
            rw [hpow_shift]; ring
    have hmul_le : r ^ (j + 2 * δ - m) * ∫ p, η.real (Metric.closedBall p r) ∂η ≤
        C₆a * r ^ (j - 6 * δ) := by
      rw [← integral_const_mul]
      calc ∫ p, r ^ (j + 2 * δ - m) * η.real (Metric.closedBall p r) ∂η
          ≤ ∫ p, C₅ * mollM (R * r) α p ∂η :=
            integral_mono ((integrable_measureReal_closedBall η r).const_mul _)
              ((integrable_mollM hRr α η).const_mul _) hmoll_j2δ
        _ = C₅ * ∫ p, mollM (R * r) α p ∂η := integral_const_mul _ _
        _ ≤ C₅ * (C_g * C_J * (2 : ℝ) ^ ((d_shift : ℝ) * (j - 6 * δ)) * r ^ (j - 6 * δ)) :=
            mul_le_mul_of_nonneg_left hint_moll hC5.le
        _ = C₆a * r ^ (j - 6 * δ) := by simp only [C₆a]; ring
    have hpos_pow : 0 < r ^ (j + 2 * δ - m) := Real.rpow_pos_of_pos hr _
    calc ∫ p, η.real (Metric.closedBall p r) ∂η
        = r ^ (-(j + 2 * δ - m)) * (r ^ (j + 2 * δ - m) *
            ∫ p, η.real (Metric.closedBall p r) ∂η) := by
          rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ r ^ (-(j + 2 * δ - m)) * (C₆a * r ^ (j - 6 * δ)) :=
          mul_le_mul_of_nonneg_left hmul_le (Real.rpow_nonneg hr.le _)
      _ = C₆a * (r ^ (-(j + 2 * δ - m)) * r ^ (j - 6 * δ)) := by ring
      _ = C₆a * r ^ ((m : ℝ) - 8 * δ) := by congr 1; rw [← Real.rpow_add hr]; congr 1; ring
  have hgE_9δ : gE r η η ≤ C₆ * r ^ ((m : ℝ) - 9 * δ) := by
    have h6b := step6b_gE_le_of_ball_integral η i
    have hpoly_i : ((i : ℝ) + 1) ^ (m : ℝ) ≤ C_poly * r ^ (-δ) := by
      rw [Real.rpow_natCast, show r = (2 : ℝ)⁻¹ ^ i from rfl, inv_two_pow_rpow]
      have heq : -(i : ℝ) * (-δ) = (i : ℝ) * δ := by ring
      rw [heq]
      exact hpoly i
    have hterm1 : ((i : ℝ) + 1) ^ (m : ℝ) * (∫ p, η.real (Metric.closedBall p r) ∂η) ≤
        C_poly * C₆a * r ^ ((m : ℝ) - 9 * δ) := by
      calc ((i : ℝ) + 1) ^ (m : ℝ) * (∫ p, η.real (Metric.closedBall p r) ∂η)
          ≤ (C_poly * r ^ (-δ)) * (C₆a * r ^ ((m : ℝ) - 8 * δ)) :=
            mul_le_mul hpoly_i hball_int (integral_nonneg fun _ ↦ measure_real_nonneg η _)
              (by positivity)
        _ = C_poly * C₆a * (r ^ (-δ) * r ^ ((m : ℝ) - 8 * δ)) := by ring
        _ = C_poly * C₆a * r ^ ((m : ℝ) - 9 * δ) := by
            congr 1; rw [← Real.rpow_add hr]; congr 1; ring
    have hmass_le : (η.real univ) ^ 2 ≤ (ν.real univ) ^ 2 :=
      pow_le_pow_left₀ (measure_real_nonneg η univ) (measure_real_le_of_le hη_le univ) 2
    have hterm2 : ((i : ℝ) + 1) ^ (m : ℝ) * Real.exp (-((i : ℝ) + 1) ^ 2 / 2) * (η.real univ) ^ 2 ≤
        C_gtail * (ν.real univ) ^ 2 * r ^ ((m : ℝ) - 9 * δ) := by
      calc ((i : ℝ) + 1) ^ (m : ℝ) * Real.exp (-((i : ℝ) + 1) ^ 2 / 2) * (η.real univ) ^ 2
          ≤ (C_gtail * r ^ (m : ℝ)) * (ν.real univ) ^ 2 :=
            mul_le_mul (hgtail i) hmass_le (sq_nonneg _) (by positivity)
        _ = C_gtail * (ν.real univ) ^ 2 * r ^ (m : ℝ) := by ring
        _ ≤ C_gtail * (ν.real univ) ^ 2 * r ^ ((m : ℝ) - 9 * δ) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_inv_two_pow i (by linarith)) (by positivity)
    calc gE r η η
        ≤ ((i : ℝ) + 1) ^ (m : ℝ) * (∫ p, η.real (Metric.closedBall p r) ∂η) +
            ((i : ℝ) + 1) ^ (m : ℝ) * Real.exp (-((i : ℝ) + 1) ^ 2 / 2) * (η.real univ) ^ 2 := h6b
      _ ≤ C_poly * C₆a * r ^ ((m : ℝ) - 9 * δ) +
            C_gtail * (ν.real univ) ^ 2 * r ^ ((m : ℝ) - 9 * δ) := add_le_add hterm1 hterm2
      _ = C₆ * r ^ ((m : ℝ) - 9 * δ) := by simp only [C₆]; ring
  have hfield2 : gE r η η ≤ C₀ * r ^ ((m : ℝ) - δ₁) := by
    calc gE r η η ≤ C₆ * r ^ ((m : ℝ) - 9 * δ) := hgE_9δ
      _ ≤ C₆ * r ^ ((m : ℝ) - δ₁) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_inv_two_pow i (by linarith)) hC6.le
      _ ≤ C₀ * r ^ ((m : ℝ) - δ₁) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
            (Real.rpow_nonneg hr.le _)
  -- Tail sum bound at scale i
  have htail_i := htail i η hη_le hgE_9δ
  -- Field 4: lowPass bound
  have hfield4 : ∫ p, |lowPass ((2 : ℝ)⁻¹ ^ ⌊(1 - c) * i⌋₊) α p| ∂η ≤ C₀ * r ^ (j + κ) := by
    calc ∫ p, |lowPass ((2 : ℝ)⁻¹ ^ ⌊(1 - c) * i⌋₊) α p| ∂η
        ≤ C_lp * ∑' l : ℕ, annPiece (k + m) α η (⌊(1 - c) * i⌋₊ + l) :=
          hlp α ν η hη_le hsum_ν hJ_tendsto ⌊(1 - c) * i⌋₊
      _ ≤ C_lp * (C_tail * r ^ (j + κ)) := mul_le_mul_of_nonneg_left htail_i hClp
      _ = (C_lp * C_tail) * r ^ (j + κ) := by ring
      _ ≤ C₀ * r ^ (j + κ) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg hr.le _)
  -- Field 5: mollified difference bound
  have hfield5 : ∫ p, |mollM (R * r) α p -
      moll (R * r) (lowPass ((2 : ℝ)⁻¹ ^ ⌊(1 - c) * i⌋₊) α) p| ∂η ≤ C₀ * r ^ (j + κ) := by
    have hRr : 0 < R * r := mul_pos (lt_of_lt_of_le zero_lt_one hR1) hr
    calc ∫ p, |mollM (R * r) α p -
            moll (R * r) (lowPass ((2 : ℝ)⁻¹ ^ ⌊(1 - c) * i⌋₊) α) p| ∂η
        ≤ C_md * ∑' l : ℕ, annPiece (k + m) α η (⌊(1 - c) * i⌋₊ + l) :=
          hmd α ν η hη_le hsum_ν (R * r) ⌊(1 - c) * i⌋₊ hRr
      _ ≤ C_md * (C_tail * r ^ (j + κ)) := mul_le_mul_of_nonneg_left htail_i hCmd
      _ = (C_md * C_tail) * r ^ (j + κ) := by ring
      _ ≤ C₀ * r ^ (j + κ) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (Real.rpow_nonneg hr.le _)
  exact ⟨η, inferInstance, hη_supp, hη_mass, hfield2, hfield3, hfield4, hfield5⟩

end KPlane
