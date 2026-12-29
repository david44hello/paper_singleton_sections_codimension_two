-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LowAnnulus
public import KPlaneVisibility.Tests
public import KPlaneVisibility.SeqBound
public import KPlaneVisibility.Comparison

/-!
# The lower end of the range when `k ≤ 2m`

The consequence of Theorem 5.1 that Section 4 uses, from the case `L = 0`: the exponent `m + k/2` is
excluded for `3 ≤ k ≤ 2m`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-! ### Real powers -/

private lemma t2 : (0 : ℝ) < 2 := by norm_num

private lemma el_four (x : ℝ) : (4 : ℝ) ^ x = (2 : ℝ) ^ (2 * x) := by
  rw [Real.rpow_mul t2.le]
  congr 1
  norm_num

private lemma el_two_pow (i : ℕ) (x : ℝ) :
    ((2 : ℝ)⁻¹ ^ i) ^ x = (2 : ℝ) ^ (-(i : ℝ) * x) := by
  rw [Real.rpow_mul t2.le (-(i : ℝ)) x, Real.rpow_neg t2.le, Real.rpow_natCast, inv_pow]

private lemma el_half_pos (i : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity

private lemma el_half_le (i : ℕ) : (2 : ℝ)⁻¹ ^ i ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-! ### Dyadic cells -/

private abbrev Ix (k m : ℕ) : Type := (Fin k → ℤ) × (Fin m → ℤ)

/-- The union of the cubes adjacent to the cube with index `q`. -/
private def nbr (r : ℕ) (q : Ix k m) : Set (Z k m) :=
  {z | (∀ i, |q.1 i - (cell r z).1 i| ≤ 1) ∧ ∀ i, |q.2 i - (cell r z).2 i| ≤ 1}

private lemma el_mem_nbr {r : ℕ} {q : Ix k m} {z : Z k m} : z ∈ nbr r q ↔
    (∀ i, |q.1 i - (cell r z).1 i| ≤ 1) ∧ ∀ i, |q.2 i - (cell r z).2 i| ≤ 1 := Iff.rfl

private lemma el_mem_cube {r : ℕ} {q : Ix k m} {z : Z k m} : z ∈ cube r q ↔ cell r z = q := Iff.rfl

private lemma el_cell_meas (r : ℕ) : Measurable (cell r : Z k m → Ix k m) := by
  have h : (cell r : Z k m → Ix k m) = fun z ↦
      ((fun i ↦ ⌊(2 : ℝ) ^ r * z.1 i⌋ : Fin k → ℤ), (fun i ↦ ⌊(2 : ℝ) ^ r * z.2 i⌋ : Fin m → ℤ)) := rfl
  rw [h]
  refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_) (measurable_pi_iff.2 fun i ↦ ?_)
  · have hc : Continuous fun z : Z k m ↦ (2 : ℝ) ^ r * z.1 i := by fun_prop
    exact hc.measurable.floor
  · have hc : Continuous fun z : Z k m ↦ (2 : ℝ) ^ r * z.2 i := by fun_prop
    exact hc.measurable.floor

private lemma el_pre (r : ℕ) (S : Set (Ix k m)) : MeasurableSet {z : Z k m | cell r z ∈ S} :=
  el_cell_meas r S.to_countable.measurableSet

private lemma el_cube_meas (r : ℕ) (q : Ix k m) : MeasurableSet (cube r q : Set (Z k m)) :=
  el_pre r {q}

private lemma el_nbr_meas (r : ℕ) (q : Ix k m) : MeasurableSet (nbr r q : Set (Z k m)) :=
  el_pre r {c | (∀ i, |q.1 i - c.1 i| ≤ 1) ∧ ∀ i, |q.2 i - c.2 i| ≤ 1}

private lemma el_fin_box (B : ℤ) :
    {q : Ix k m | (∀ i, |q.1 i| ≤ B) ∧ ∀ i, |q.2 i| ≤ B}.Finite := by
  refine (Set.finite_Icc (((fun _ ↦ -B), (fun _ ↦ -B)) : Ix k m)
    (((fun _ ↦ B), (fun _ ↦ B)) : Ix k m)).subset fun q hq ↦ ?_
  obtain ⟨h1, h2⟩ := hq
  exact Set.mem_Icc.2 ⟨Prod.le_def.2 ⟨fun i ↦ (abs_le.1 (h1 i)).1, fun i ↦ (abs_le.1 (h2 i)).1⟩,
    Prod.le_def.2 ⟨fun i ↦ (abs_le.1 (h1 i)).2, fun i ↦ (abs_le.1 (h2 i)).2⟩⟩

private lemma el_fl1 {x y : ℝ} (h : |⌊y⌋ - ⌊x⌋| ≤ 1) : |x - y| ≤ 2 := by
  have h' : |(⌊y⌋ : ℝ) - (⌊x⌋ : ℝ)| ≤ 1 := by exact_mod_cast h
  have a1 := Int.floor_le x
  have a2 := Int.lt_floor_add_one x
  have a3 := Int.floor_le y
  have a4 := Int.lt_floor_add_one y
  obtain ⟨b1, b2⟩ := abs_le.1 h'
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma el_fl2 {x y : ℝ} (h : |x - y| < 1) : |⌊y⌋ - ⌊x⌋| ≤ 1 := by
  have a1 := Int.floor_le x
  have a2 := Int.lt_floor_add_one x
  have a3 := Int.floor_le y
  have a4 := Int.lt_floor_add_one y
  obtain ⟨b1, b2⟩ := abs_lt.1 h
  have h1 : (⌊x⌋ : ℝ) < (⌊y⌋ : ℝ) + 2 := by linarith
  have h2 : (⌊y⌋ : ℝ) < (⌊x⌋ : ℝ) + 2 := by linarith
  have h1' : ⌊x⌋ < ⌊y⌋ + 2 := by exact_mod_cast h1
  have h2' : ⌊y⌋ < ⌊x⌋ + 2 := by exact_mod_cast h2
  exact abs_le.2 ⟨by omega, by omega⟩

private lemma el_scale (r : ℕ) {a b c : ℝ} (h : |(2 : ℝ) ^ r * a - (2 : ℝ) ^ r * b| ≤ c) :
    |a - b| ≤ c * (2 : ℝ)⁻¹ ^ r := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos hp] at h
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp]
  linarith

private lemma el_norm_le {n : ℕ} (x : E n) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) :
    ‖x‖ ≤ n * c := by
  have h1 : ‖x‖ ^ 2 ≤ ((n : ℝ) * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h2 : ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, c ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    have h3 : ∑ _i : Fin n, c ^ 2 = (n : ℝ) * c ^ 2 := by simp
    have h4 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    rw [mul_pow]
    exact (h2.trans h3.le).trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg c))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

private lemma el_coord {n : ℕ} (x : E n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have h := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at h

/-- The constant in the diameter of adjacent cubes. -/
private noncomputable def cc (k m : ℕ) : ℝ := 2 * ((k : ℝ) + m) + 1

private lemma cc_pos (k m : ℕ) : 0 < cc k m := by
  unfold cc
  positivity

private lemma el_near_dist {r : ℕ} {q : Ix k m} {z w : Z k m} (hz : z ∈ nbr r q)
    (hw : w ∈ cube r q) : ‖z - w‖ ≤ cc k m * (2 : ℝ)⁻¹ ^ r := by
  rw [el_mem_cube] at hw
  subst hw
  obtain ⟨h1, h2⟩ := hz
  have hp := el_half_pos r
  have a1 : ‖z.1 - w.1‖ ≤ (k : ℝ) * (2 * (2 : ℝ)⁻¹ ^ r) :=
    el_norm_le _ (by positivity) fun i ↦ el_scale r (a := z.1 i) (b := w.1 i) (el_fl1 (h1 i))
  have a2 : ‖z.2 - w.2‖ ≤ (m : ℝ) * (2 * (2 : ℝ)⁻¹ ^ r) :=
    el_norm_le _ (by positivity) fun i ↦ el_scale r (a := z.2 i) (b := w.2 i) (el_fl1 (h2 i))
  have hk0 : (0 : ℝ) ≤ k * (2 : ℝ)⁻¹ ^ r := by positivity
  have hm0 : (0 : ℝ) ≤ m * (2 : ℝ)⁻¹ ^ r := by positivity
  have e : cc k m * (2 : ℝ)⁻¹ ^ r =
      2 * (k * (2 : ℝ)⁻¹ ^ r) + 2 * (m * (2 : ℝ)⁻¹ ^ r) + (2 : ℝ)⁻¹ ^ r := by
    unfold cc
    ring
  rw [e]
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · change ‖z.1 - w.1‖ ≤ _
    linarith
  · change ‖z.2 - w.2‖ ≤ _
    linarith

private lemma el_self_nbr (r : ℕ) {q : Ix k m} {z : Z k m} (hz : z ∈ cube r q) : z ∈ nbr r q := by
  rw [el_mem_cube] at hz
  subst hz
  exact el_mem_nbr.2 ⟨fun i ↦ by simp, fun i ↦ by simp⟩

private lemma el_sep_dist {r : ℕ} {q : Ix k m} {z w : Z k m} (hz : z ∉ nbr r q)
    (hw : w ∈ cube r q) : (2 : ℝ)⁻¹ ^ r ≤ ‖z - w‖ := by
  rw [el_mem_cube] at hw
  subst hw
  by_contra hlt
  have hlt' : ‖z - w‖ < (2 : ℝ)⁻¹ ^ r := lt_of_not_ge hlt
  have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h1 : (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r = 1 := by
    rw [← mul_pow]
    norm_num
  have key : ∀ a b : ℝ, |a - b| ≤ ‖z - w‖ → |(2 : ℝ) ^ r * a - (2 : ℝ) ^ r * b| < 1 := by
    intro a b h
    rw [← mul_sub, abs_mul, abs_of_pos hp]
    calc (2 : ℝ) ^ r * |a - b| ≤ (2 : ℝ) ^ r * ‖z - w‖ := mul_le_mul_of_nonneg_left h hp.le
      _ < (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r := mul_lt_mul_of_pos_left hlt' hp
      _ = 1 := h1
  refine hz (el_mem_nbr.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩)
  · exact el_fl2 (key (z.1 i) (w.1 i) ((el_coord (z.1 - w.1) i).trans (norm_fst_le (z - w))))
  · exact el_fl2 (key (z.2 i) (w.2 i) ((el_coord (z.2 - w.2) i).trans (norm_snd_le (z - w))))

private lemma el_cover (r : ℕ) (R : ℝ) : ∃ (N : ℕ) (e : Fin N → Ix k m), Function.Injective e ∧
    ∀ z : Z k m, z ∈ Metric.closedBall (0 : Z k m) R → ∃ ι, cell r z = e ι := by
  obtain ⟨N, e, he, hr⟩ := (el_fin_box (k := k) (m := m) (⌈(2 : ℝ) ^ r * |R|⌉ + 1)).fin_param
  refine ⟨N, e, he, fun z hz ↦ ?_⟩
  have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hzR : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.1 hz).trans (le_abs_self R)
  have key : ∀ x : ℝ, |x| ≤ ‖z‖ → |⌊(2 : ℝ) ^ r * x⌋| ≤ ⌈(2 : ℝ) ^ r * |R|⌉ + 1 := by
    intro x hx
    have h1 : |(2 : ℝ) ^ r * x| ≤ (2 : ℝ) ^ r * |R| := by
      rw [abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (hx.trans hzR) hp.le
    obtain ⟨b1, b2⟩ := abs_le.1 h1
    have a1 := Int.floor_le ((2 : ℝ) ^ r * x)
    have a2 := Int.lt_floor_add_one ((2 : ℝ) ^ r * x)
    have a3 := Int.le_ceil ((2 : ℝ) ^ r * |R|)
    have c1 : (⌊(2 : ℝ) ^ r * x⌋ : ℝ) ≤ (⌈(2 : ℝ) ^ r * |R|⌉ : ℝ) := by linarith
    have c2 : -(⌈(2 : ℝ) ^ r * |R|⌉ : ℝ) < (⌊(2 : ℝ) ^ r * x⌋ : ℝ) + 1 := by linarith
    have c1' : ⌊(2 : ℝ) ^ r * x⌋ ≤ ⌈(2 : ℝ) ^ r * |R|⌉ := by exact_mod_cast c1
    have c2' : -⌈(2 : ℝ) ^ r * |R|⌉ < ⌊(2 : ℝ) ^ r * x⌋ + 1 := by exact_mod_cast c2
    exact abs_le.2 ⟨by omega, by omega⟩
  have hmem : cell r z ∈ range e := by
    rw [hr]
    exact ⟨fun i ↦ key _ ((el_coord z.1 i).trans (norm_fst_le z)),
      fun i ↦ key _ ((el_coord z.2 i).trans (norm_snd_le z))⟩
  obtain ⟨ι, hι⟩ := hmem
  exact ⟨ι, hι.symm⟩

/-! ### Measures and pieces -/

private lemma el_null {α : Type*} [MeasurableSpace α] {μ : Measure α} {S T : Set α}
    (h : μ T = 0) : μ.restrict S T = 0 :=
  le_antisymm ((Measure.le_iff'.1 Measure.restrict_le_self T).trans h.le) (by simp)

private lemma el_over {α : Type*} [MeasurableSpace α] (ν : Measure α) {N : ℕ} (S : Fin N → Set α)
    (hS : ∀ i, MeasurableSet (S i)) (L : ℕ)
    (h : ∀ z, ∃ s : Finset (Fin N), (∀ i, z ∈ S i → i ∈ s) ∧ s.card ≤ L) :
    ∑ i, ν.restrict (S i) ≤ (L : ℝ≥0∞) • ν := by
  refine Measure.le_iff.2 fun B hB ↦ ?_
  have h1 : ∀ i, ν.restrict (S i) B = ∫⁻ z in B, (S i).indicator 1 z ∂ν := by
    intro i
    rw [lintegral_indicator_one (hS i), Measure.restrict_apply hB, Measure.restrict_apply (hS i),
      inter_comm]
  have h2 : ∀ z, ∑ i, (S i).indicator (1 : α → ℝ≥0∞) z ≤ (L : ℝ≥0∞) := by
    intro z
    obtain ⟨s, hs, hc⟩ := h z
    calc ∑ i, (S i).indicator (1 : α → ℝ≥0∞) z = ∑ i ∈ s, (S i).indicator (1 : α → ℝ≥0∞) z := by
          refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_).symm
          exact Set.indicator_of_notMem (fun hz ↦ hi (hs i hz)) _
      _ ≤ ∑ _i ∈ s, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ by simp) z
      _ = (s.card : ℝ≥0∞) := by simp
      _ ≤ (L : ℝ≥0∞) := by exact_mod_cast hc
  rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ h1 i,
    ← lintegral_finsetSum _ fun i _ ↦ measurable_one.indicator (hS i)]
  calc ∫⁻ z in B, ∑ i, (S i).indicator (1 : α → ℝ≥0∞) z ∂ν ≤ ∫⁻ _z in B, (L : ℝ≥0∞) ∂ν :=
        lintegral_mono h2
    _ = ((L : ℝ≥0∞) • ν) B := by
        rw [lintegral_const, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul]

private lemma el_cube_over (ν : Measure (Z k m)) (r : ℕ) {N : ℕ} {e : Fin N → Ix k m}
    (he : Function.Injective e) : ∑ ι, ν.restrict (cube r (e ι)) ≤ ν := by
  classical
  have h := el_over ν (fun ι ↦ cube r (e ι)) (fun ι ↦ el_cube_meas r (e ι)) 1 fun z ↦
    ⟨Finset.univ.filter fun ι ↦ e ι = cell r z,
      fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (el_mem_cube.1 hi).symm⟩,
      Finset.card_le_one.2 fun a ha b hb ↦
        he ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)⟩
  simpa using h

private lemma el_cube_sum (ν : Measure (Z k m)) (r : ℕ) {N : ℕ} {e : Fin N → Ix k m}
    (he : Function.Injective e) : ∑ ι, ν.restrict (cube r (e ι)) univ ≤ ν univ := by
  have h := Measure.le_iff'.1 (el_cube_over ν r he) univ
  rwa [Measure.coe_finsetSum, Finset.sum_apply] at h

private lemma el_nbr_over (k m : ℕ) : ∃ L : ℕ, ∀ (μ : Measure (Z k m)) (r N : ℕ)
    (e : Fin N → Ix k m), Function.Injective e →
      ∑ ι, μ.restrict (nbr r (e ι)) ≤ (L : ℝ≥0∞) • μ := by
  classical
  refine ⟨(el_fin_box (k := k) (m := m) 1).toFinset.card, fun μ r N e he ↦ ?_⟩
  refine el_over μ (fun ι ↦ nbr r (e ι)) (fun ι ↦ el_nbr_meas r (e ι)) _ fun z ↦
    ⟨Finset.univ.filter fun ι ↦ z ∈ nbr r (e ι),
      fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, ?_⟩
  refine Finset.card_le_card_of_injOn (fun ι ↦ e ι - cell r z) (fun ι hι ↦ ?_) ?_
  · have h1 : z ∈ nbr r (e ι) := (Finset.mem_filter.1 (Finset.mem_coe.1 hι)).2
    exact Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 h1)
  · intro a _ b _ hab
    exact he (sub_left_injective hab)

private lemma el_frost_const {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {d C C' : ℝ} (h : Frost μ d C) (hC : C ≤ C') : Frost μ d C' := fun x r hr ↦
  (h x r hr).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le _)))

private lemma el_frost_mono {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ μ' : Measure X} {d C : ℝ} (h : Frost μ d C) (hle : μ' ≤ μ) : Frost μ' d C := fun x r hr ↦
  (Measure.le_iff'.1 hle _).trans (h x r hr)

private lemma el_frost_smul {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ μ' : Measure X} {d C : ℝ} (h : Frost μ d C) {L : ℕ} (hle : μ' ≤ (L : ℝ≥0∞) • μ) :
    Frost μ' d (L * C) := by
  intro x r hr
  refine (Measure.le_iff'.1 hle _).trans ?_
  rw [Measure.smul_apply, smul_eq_mul, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg L),
    ENNReal.ofReal_natCast]
  exact mul_le_mul' le_rfl (h x r hr)

/-! ### The pairing as an integral over the two measures -/

private lemma el_PA_eq (A : Mat k m) (z : Z k m) :
    PA A z = WithLp.toLp 2 (fun i ↦ z.2 i - ∑ l, A i l * z.1 l) := by
  ext i
  simp [PA, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma el_cont_PA : Continuous fun x : Mat k m × Z k m ↦ PA x.1 x.2 := by
  have h : (fun x : Mat k m × Z k m ↦ PA x.1 x.2) = fun x ↦
      WithLp.toLp 2 (fun i ↦ x.2.2 i - ∑ l, x.1 i l * x.2.1 l) := funext fun x ↦ el_PA_eq _ _
  have h2 : Continuous fun x : Mat k m × Z k m ↦
      (fun i ↦ x.2.2 i - ∑ l, x.1 i l * x.2.1 l : Fin m → ℝ) := by
    refine continuous_pi fun i ↦ Continuous.sub (by fun_prop) (continuous_finsetSum _ fun l _ ↦ ?_)
    have h3 : Continuous fun x : Mat k m × Z k m ↦ x.1 i l :=
      Continuous.matrix_elem continuous_fst i l
    have h4 : Continuous fun x : Mat k m × Z k m ↦ x.2.1 l := by fun_prop
    exact h3.mul h4
  rw [h]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp h2

private lemma el_cont_PA1 (A : Mat k m) : Continuous (PA A : Z k m → E m) :=
  el_cont_PA.comp (continuous_const.prodMk continuous_id : Continuous fun z : Z k m ↦ (A, z))

private lemma el_meas_PA (A : Mat k m) : Measurable (PA A : Z k m → E m) :=
  (el_cont_PA1 A).measurable

private noncomputable def kr (t : ℝ) (A : Mat k m) (z w : Z k m) : ℝ :=
  Real.exp (-‖PA A z - PA A w‖ ^ 2 / (2 * t ^ 2))

private noncomputable def II (t : ℝ) (A : Mat k m) (α β : Measure (Z k m)) : ℝ :=
  ∫ z, ∫ w, kr t A z w ∂β ∂α

private lemma kr_nonneg (t : ℝ) (A : Mat k m) (z w : Z k m) : 0 ≤ kr t A z w := (Real.exp_pos _).le

private lemma kr_le_one (t : ℝ) (A : Mat k m) (z w : Z k m) : kr t A z w ≤ 1 :=
  Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))

private lemma el_cont_kr (t : ℝ) :
    Continuous fun y : (Mat k m × Z k m) × Z k m ↦ kr t y.1.1 y.1.2 y.2 := by
  have h1 : Continuous fun y : (Mat k m × Z k m) × Z k m ↦ PA y.1.1 y.1.2 :=
    el_cont_PA.comp continuous_fst
  have h2 : Continuous fun y : (Mat k m × Z k m) × Z k m ↦ PA y.1.1 y.2 :=
    el_cont_PA.comp (continuous_fst.fst.prodMk continuous_snd)
  exact Real.continuous_exp.comp (((h1.sub h2).norm.pow 2).neg.div_const _)

private lemma el_cont_kr2 (t : ℝ) (A : Mat k m) :
    Continuous fun x : Z k m × Z k m ↦ kr t A x.1 x.2 :=
  have h1 : Continuous fun x : Z k m × Z k m ↦ PA A x.1 := (el_cont_PA1 A).comp continuous_fst
  have h2 : Continuous fun x : Z k m × Z k m ↦ PA A x.2 := (el_cont_PA1 A).comp continuous_snd
  Real.continuous_exp.comp (((h1.sub h2).norm.pow 2).neg.div_const _)

private lemma el_cont_kr1 (t : ℝ) (A : Mat k m) (z : Z k m) : Continuous fun w ↦ kr t A z w :=
  have h1 : Continuous fun _ : Z k m ↦ PA A z := continuous_const
  have h2 : Continuous fun w : Z k m ↦ PA A w := el_cont_PA1 A
  Real.continuous_exp.comp (((h1.sub h2).norm.pow 2).neg.div_const _)

private lemma el_int_inner (t : ℝ) (A : Mat k m) (z : Z k m) (β : Measure (Z k m))
    [IsFiniteMeasure β] : Integrable (fun w ↦ kr t A z w) β :=
  Integrable.of_bound (el_cont_kr1 t A z).stronglyMeasurable.aestronglyMeasurable 1
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (kr_nonneg t A z w)]
      exact kr_le_one t A z w)

private lemma el_int_outer (t : ℝ) (A : Mat k m) (α β : Measure (Z k m))
    [IsFiniteMeasure α] [IsFiniteMeasure β] : Integrable (fun z ↦ ∫ w, kr t A z w ∂β) α := by
  have h : StronglyMeasurable fun z ↦ ∫ w, kr t A z w ∂β :=
    StronglyMeasurable.integral_prod_right' (ν := β)
      (f := fun x : Z k m × Z k m ↦ kr t A x.1 x.2) (el_cont_kr2 t A).stronglyMeasurable
  refine Integrable.of_bound h.aestronglyMeasurable (1 * β.real univ) (ae_of_all _ fun z ↦ ?_)
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (kr_nonneg t A z w)]
  exact kr_le_one t A z w

private lemma el_II_le (t : ℝ) (A : Mat k m) (α β : Measure (Z k m)) [IsFiniteMeasure α]
    [IsFiniteMeasure β] {ε : ℝ} (h : ∀ᵐ z ∂α, ∀ᵐ w ∂β, kr t A z w ≤ ε) :
    |II t A α β| ≤ ε * β.real univ * α.real univ := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [h] with z hz
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [hz] with w hw
  rwa [Real.norm_eq_abs, abs_of_nonneg (kr_nonneg t A z w)]

set_option maxHeartbeats 1000000 in
private lemma el_J (t : ℝ) (A : Mat k m) (α β : Measure (Z k m)) [IsFiniteMeasure α]
    [IsFiniteMeasure β] :
    J t (α.map (PA A)) (β.map (PA A)) = t ^ (-(m : ℝ)) * II t A α β := by
  have hc : Continuous fun x : E m × E m ↦ Real.exp (-‖x.1 - x.2‖ ^ 2 / (2 * t ^ 2)) :=
    Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _)
  have h1 : StronglyMeasurable fun x : E m ↦
      ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂(β.map (PA A)) :=
    StronglyMeasurable.integral_prod_right' (ν := β.map (PA A))
      (f := fun x : E m × E m ↦ Real.exp (-‖x.1 - x.2‖ ^ 2 / (2 * t ^ 2))) hc.stronglyMeasurable
  have h2 : gE t (α.map (PA A)) (β.map (PA A)) = II t A α β := by
    refine (integral_map (el_meas_PA A).aemeasurable h1.aestronglyMeasurable).trans ?_
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hc2 : Continuous fun y : E m ↦ Real.exp (-‖PA A z - y‖ ^ 2 / (2 * t ^ 2)) :=
      have g1 : Continuous fun _ : E m ↦ PA A z := continuous_const
      have g2 : Continuous fun y : E m ↦ y := continuous_id
      Real.continuous_exp.comp (((g1.sub g2).norm.pow 2).neg.div_const _)
    have h5 := integral_map (μ := β) (φ := PA A)
      (f := fun y : E m ↦ Real.exp (-‖PA A z - y‖ ^ 2 / (2 * t ^ 2)))
      (el_meas_PA A).aemeasurable hc2.stronglyMeasurable.aestronglyMeasurable
    exact h5
  unfold J
  rw [h2]

private lemma el_measJ (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsFiniteKernel σ] (ρ : Measure (Z k m)) [IsFiniteMeasure ρ] (t : ℝ) :
    Measurable fun A ↦ J t (ρ.map (PA A)) ((σ A).map (PA A)) := by
  haveI : SecondCountableTopology (Mat k m) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))
  have h : StronglyMeasurable fun x : Mat k m × Z k m ↦ ∫ w, kr t x.1 x.2 w ∂(σ x.1) :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := σ.comap Prod.fst measurable_fst)
      (f := fun y : (Mat k m × Z k m) × Z k m ↦ kr t y.1.1 y.1.2 y.2)
      (el_cont_kr t).stronglyMeasurable
  have h2 : StronglyMeasurable fun A : Mat k m ↦ ∫ z, ∫ w, kr t A z w ∂(σ A) ∂ρ :=
    StronglyMeasurable.integral_prod_right' (ν := ρ)
      (f := fun x : Mat k m × Z k m ↦ ∫ w, kr t x.1 x.2 w ∂(σ x.1)) h
  have h3 : (fun A ↦ J t (ρ.map (PA A)) ((σ A).map (PA A))) =
      fun A ↦ t ^ (-(m : ℝ)) * ∫ z, ∫ w, kr t A z w ∂(σ A) ∂ρ :=
    funext fun A ↦ el_J t A ρ (σ A)
  rw [h3]
  exact h2.measurable.const_mul _
/-! ### Finite differences -/

private lemma el_dop_sum {N : ℕ} (f : Fin N → ℕ → ℝ) (M : ℕ) :
    ∀ i, dop M (fun p ↦ ∑ ι, f ι p) i = ∑ ι, dop M (f ι) i := by
  induction M with
  | zero => intro i; simp only [dop]
  | succ M ih =>
    intro i
    simp only [dop, ih, Finset.sum_sub_distrib, Finset.mul_sum]

private lemma el_dop_abs {N : ℕ} (f : Fin N → ℕ → ℝ) (M i : ℕ) :
    |dop M (fun p ↦ ∑ ι, f ι p) i| ≤ ∑ ι, |dop M (f ι) i| := by
  rw [el_dop_sum]
  exact Finset.abs_sum_le_sum_abs _ _

private lemma el_dop_meas {α : Type*} [MeasurableSpace α] (f : ℕ → α → ℝ)
    (hf : ∀ p, Measurable (f p)) (M : ℕ) : ∀ i, Measurable fun A ↦ dop M (fun p ↦ f p A) i := by
  induction M with
  | zero => intro i; simp only [dop]; exact hf i
  | succ M ih =>
    intro i
    simp only [dop]
    exact (ih (i + 1)).sub ((ih i).const_mul _)

/-! ### Splitting into near and separated pairs -/

private lemma el_split (t : ℝ) (A : Mat k m) {μ ν : Measure (Z k m)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {R : ℝ} (hν : ν (Metric.closedBall 0 R)ᶜ = 0) (r : ℕ) {N : ℕ}
    {e : Fin N → Ix k m} (he : Function.Injective e)
    (hcov : ∀ z : Z k m, z ∈ Metric.closedBall (0 : Z k m) R → ∃ ι, cell r z = e ι) :
    J t (μ.map (PA A)) (ν.map (PA A)) =
      ∑ ι, J t ((μ.restrict (nbr r (e ι))).map (PA A)) ((ν.restrict (cube r (e ι))).map (PA A)) +
      ∑ ι, J t ((μ.restrict (nbr r (e ι))ᶜ).map (PA A))
        ((ν.restrict (cube r (e ι))).map (PA A)) := by
  simp_rw [el_J]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  have h1 : ∀ ι, II t A (μ.restrict (nbr r (e ι))) (ν.restrict (cube r (e ι))) +
      II t A (μ.restrict (nbr r (e ι))ᶜ) (ν.restrict (cube r (e ι))) =
        II t A μ (ν.restrict (cube r (e ι))) := fun ι ↦
    integral_add_compl (el_nbr_meas r (e ι)) (el_int_outer t A μ (ν.restrict (cube r (e ι))))
  rw [Finset.sum_congr rfl fun ι _ ↦ h1 ι]
  have h2 := integral_finsetSum (μ := μ) Finset.univ
    (f := fun ι z ↦ ∫ w, kr t A z w ∂(ν.restrict (cube r (e ι))))
    fun ι _ ↦ el_int_outer t A μ (ν.restrict (cube r (e ι)))
  refine Eq.trans ?_ h2
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hd : Pairwise (Function.onFun Disjoint fun ι ↦ (cube r (e ι) : Set (Z k m))) := by
    intro a b hab
    change Disjoint (cube r (e a) : Set (Z k m)) (cube r (e b))
    exact Set.disjoint_left.2 fun x ha hb ↦
      hab (he ((el_mem_cube.1 ha).symm.trans (el_mem_cube.1 hb)))
  have hU : ν.restrict (⋃ ι, cube r (e ι)) = ν := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    have h4 : ∀ᵐ x ∂ν, x ∈ Metric.closedBall (0 : Z k m) R := mem_ae_iff.2 hν
    filter_upwards [h4] with x hx
    obtain ⟨ι, hι⟩ := hcov x hx
    exact mem_iUnion.2 ⟨ι, hι⟩
  have h3 := integral_iUnion_fintype (μ := ν) (f := fun w ↦ kr t A z w)
    (s := fun ι ↦ (cube r (e ι) : Set (Z k m))) (fun ι ↦ el_cube_meas r (e ι)) hd
    fun ι ↦ (el_int_inner t A z ν).integrableOn
  rw [hU] at h3
  exact h3

private lemma el_near {μ ν : Measure (Z k m)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {d C : ℝ}
    (hC : 0 ≤ C) (hμ : Frost μ d C) (hν : ν univ ≤ 1) (A : Mat k m) (r : ℕ) {N : ℕ}
    {e : Fin N → Ix k m} (he : Function.Injective e) {t : ℝ} (ht : 0 < t) :
    |∑ ι, J t ((μ.restrict (nbr r (e ι))).map (PA A))
      ((ν.restrict (cube r (e ι))).map (PA A))| ≤
        t ^ (-(m : ℝ)) * (C * (cc k m * (2 : ℝ)⁻¹ ^ r) ^ d) := by
  have hρ : 0 < cc k m * (2 : ℝ)⁻¹ ^ r := mul_pos (cc_pos k m) (el_half_pos r)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C * (cc k m * (2 : ℝ)⁻¹ ^ r) ^ d := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg hC (Real.rpow_nonneg hρ.le _)
  have hT : 0 < t ^ (-(m : ℝ)) := Real.rpow_pos_of_pos ht _
  rw [← hB]
  have h1 : ∀ ι, |J t ((μ.restrict (nbr r (e ι))).map (PA A))
      ((ν.restrict (cube r (e ι))).map (PA A))| ≤
        t ^ (-(m : ℝ)) * (B * (ν.restrict (cube r (e ι))).real univ) := by
    intro ι
    rw [el_J, abs_mul, abs_of_pos hT]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    have h2 := el_II_le t A (μ.restrict (nbr r (e ι))) (ν.restrict (cube r (e ι))) (ε := 1)
      (ae_of_all _ fun z ↦ ae_of_all _ fun w ↦ kr_le_one t A z w)
    rw [one_mul, mul_comm] at h2
    refine h2.trans ?_
    rcases (cube r (e ι) : Set (Z k m)).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
    · rw [h0]
      simp
    · refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      rw [measureReal_def, Measure.restrict_apply_univ]
      refine ENNReal.toReal_le_of_le_ofReal hB0 ?_
      rw [hB]
      refine (measure_mono fun z hz ↦ ?_).trans (hμ w _ hρ)
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact el_near_dist hz hw
  have h3 : ∑ ι, (ν.restrict (cube r (e ι))).real univ ≤ 1 := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum fun ι _ ↦ measure_ne_top _ _]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one]
    exact (el_cube_sum ν r he).trans hν
  calc |∑ ι, J t ((μ.restrict (nbr r (e ι))).map (PA A))
        ((ν.restrict (cube r (e ι))).map (PA A))|
      ≤ ∑ ι, |J t ((μ.restrict (nbr r (e ι))).map (PA A))
        ((ν.restrict (cube r (e ι))).map (PA A))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ι, t ^ (-(m : ℝ)) * (B * (ν.restrict (cube r (e ι))).real univ) :=
        Finset.sum_le_sum fun ι _ ↦ h1 ι
    _ = t ^ (-(m : ℝ)) * (B * ∑ ι, (ν.restrict (cube r (e ι))).real univ) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ t ^ (-(m : ℝ)) * (B * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hB0) hT.le
    _ = t ^ (-(m : ℝ)) * B := by rw [mul_one]

private lemma el_eta (A : Mat k m) {K F : Set (Z k m)} (hK : IsCompact K) (hF : IsCompact F)
    (hFs : F ⊆ sing A K) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K, ∀ w ∈ F, δ₀ ≤ ‖z - w‖ → η ≤ ‖PA A z - PA A w‖ := by
  have hcl : IsClosed {x : Z k m × Z k m | δ₀ ≤ ‖x.1 - x.2‖} :=
    isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm
  have hT : IsCompact ((K ×ˢ F) ∩ {x : Z k m × Z k m | δ₀ ≤ ‖x.1 - x.2‖}) :=
    (hK.prod hF).inter_right hcl
  have hc : Continuous fun x : Z k m × Z k m ↦ ‖PA A x.1 - PA A x.2‖ :=
    (((el_cont_PA1 A).comp continuous_fst).sub ((el_cont_PA1 A).comp continuous_snd)).norm
  rcases ((K ×ˢ F) ∩ {x : Z k m × Z k m | δ₀ ≤ ‖x.1 - x.2‖}).eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun z hz w hw h ↦ ?_⟩
    have hx : (z, w) ∈ (K ×ˢ F) ∩ {x : Z k m × Z k m | δ₀ ≤ ‖x.1 - x.2‖} := ⟨⟨hz, hw⟩, h⟩
    rw [h0] at hx
    exact absurd hx (Set.notMem_empty _)
  · obtain ⟨x, hx, hmin⟩ := hT.exists_isMinOn hne hc.continuousOn
    refine ⟨‖PA A x.1 - PA A x.2‖, norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ ?_), fun z hz w hw h ↦
      isMinOn_iff.1 hmin (z, w) ⟨⟨hz, hw⟩, h⟩⟩
    have h1 : x.1 = x.2 := (hFs hx.1.2).2 x.1 hx.1.1 h
    have h2 : δ₀ ≤ ‖x.1 - x.2‖ := hx.2
    rw [h1, sub_self, norm_zero] at h2
    linarith

private lemma el_far {μ ν : Measure (Z k m)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K F : Set (Z k m)} (hμ : μ Kᶜ = 0) (hν : ν Fᶜ = 0) (A : Mat k m) (r : ℕ) {η : ℝ} (hη : 0 < η)
    (h : ∀ z ∈ K, ∀ w ∈ F, (2 : ℝ)⁻¹ ^ r ≤ ‖z - w‖ → η ≤ ‖PA A z - PA A w‖) {N : ℕ}
    (e : Fin N → Ix k m) {t : ℝ} (ht : 0 < t) :
    |∑ ι, J t ((μ.restrict (nbr r (e ι))ᶜ).map (PA A))
      ((ν.restrict (cube r (e ι))).map (PA A))| ≤
        (N * (ν.real univ * μ.real univ)) *
          (t ^ (-(m : ℝ)) * Real.exp (-η ^ 2 / (2 * t ^ 2))) := by
  have hT : 0 < t ^ (-(m : ℝ)) := Real.rpow_pos_of_pos ht _
  have hE := Real.exp_pos (-η ^ 2 / (2 * t ^ 2))
  have hres : ∀ (ξ : Measure (Z k m)) [IsFiniteMeasure ξ] (S : Set (Z k m)),
      (ξ.restrict S).real univ ≤ ξ.real univ := by
    intro ξ _ S
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (Measure.le_iff'.1 Measure.restrict_le_self univ)
  have h1 : ∀ ι, |J t ((μ.restrict (nbr r (e ι))ᶜ).map (PA A))
      ((ν.restrict (cube r (e ι))).map (PA A))| ≤
        t ^ (-(m : ℝ)) * (Real.exp (-η ^ 2 / (2 * t ^ 2)) * ν.real univ * μ.real univ) := by
    intro ι
    rw [el_J, abs_mul, abs_of_pos hT]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    refine (el_II_le t A _ _ (ε := Real.exp (-η ^ 2 / (2 * t ^ 2))) ?_).trans ?_
    · have a1 : ∀ᵐ z ∂μ.restrict (nbr r (e ι))ᶜ, z ∈ K := ae_restrict_of_ae (mem_ae_iff.2 hμ)
      have a2 : ∀ᵐ w ∂ν.restrict (cube r (e ι)), w ∈ F := ae_restrict_of_ae (mem_ae_iff.2 hν)
      filter_upwards [a1, ae_restrict_mem (el_nbr_meas r (e ι)).compl] with z hz hz'
      filter_upwards [a2, ae_restrict_mem (el_cube_meas r (e ι))] with w hw hw'
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity))
      exact pow_le_pow_left₀ hη.le (h z hz w hw (el_sep_dist hz' hw')) 2
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hres ν _) hE.le) (hres μ _) measureReal_nonneg
        (mul_nonneg hE.le measureReal_nonneg)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ι _ ↦ h1 ι).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

private lemma el_tend (m : ℕ) {B η : ℝ} (hη : 0 < η) (sp : ℕ → ℝ)
    (h : ∀ i : ℕ, |sp i| ≤ B * (((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) *
      Real.exp (-η ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ i) ^ 2)))) (n : ℕ) :
    Tendsto (fun i : ℕ ↦ (4 : ℝ) ^ (n * i) * sp i) atTop (𝓝 0) := by
  have h0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) + m / 2) (η ^ 2 / 2)
    (by positivity)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))).const_mul B
  rw [mul_zero] at h0
  refine squeeze_zero_norm (fun i ↦ ?_) h0
  change ‖(4 : ℝ) ^ (n * i) * sp i‖ ≤
    B * (((4 : ℝ) ^ i) ^ ((n : ℝ) + m / 2) * Real.exp (-(η ^ 2 / 2) * (4 : ℝ) ^ i))
  have hp : (0 : ℝ) < (4 : ℝ) ^ (n * i) := by positivity
  have e1 : (4 : ℝ) ^ (n * i) * ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) =
      ((4 : ℝ) ^ i) ^ ((n : ℝ) + m / 2) := by
    rw [el_two_pow, ← Real.rpow_natCast 4 (n * i), ← Real.rpow_natCast 4 i,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), el_four, el_four, ← Real.rpow_add t2]
    congr 1
    push_cast
    ring
  have e3 : ((2 : ℝ)⁻¹ ^ i) ^ 2 = ((4 : ℝ) ^ i)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]
    norm_num
  have e2 : -η ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ i) ^ 2) = -(η ^ 2 / 2) * (4 : ℝ) ^ i := by
    rw [e3, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have h1 := h i
  rw [e2] at h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, ← e1]
  refine (mul_le_mul_of_nonneg_left h1 hp.le).trans (le_of_eq ?_)
  ring

/-! ### Borel--Cantelli for the sums over scales -/

private lemma el_ae {α : Type*} [MeasurableSpace α] {ν : Measure α} (G : ℕ → ℕ → α → ℝ≥0∞)
    (hG : ∀ r i, Measurable (G r i)) {C g : ℝ} (hg : 0 < g)
    (h : ∀ r i : ℕ, ∫⁻ A, G r i A ∂ν ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(i : ℝ) * (3 * g)))) :
    ∀ᵐ A ∂ν, ∃ S : ℝ, 0 ≤ S ∧ ∀ r i : ℕ, r ≤ i →
      G r i A ≤ ENNReal.ofReal (S * (2 : ℝ) ^ (-(i : ℝ) * (5 / 2 * g))) := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ i, b i = (2 : ℝ) ^ ((i : ℝ) * (5 / 2 * g)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hb0 : ∀ i, 0 < b i := fun i ↦ by
    rw [hb]
    exact Real.rpow_pos_of_pos t2 _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 : ℝ) ^ (-(g / 2)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.rpow_pos_of_pos t2 _
  have hq1 : q < 1 := by
    rw [hq]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq0]
  have hS : Summable fun i : ℕ ↦ |C| * ((i : ℝ) ^ 1 * q ^ i + q ^ i) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hqn).add
      (summable_geometric_of_lt_one hq0.le hq1)).mul_left _
  have hm : ∀ i : ℕ, Measurable fun A ↦ ENNReal.ofReal (b i) *
      ∑ r ∈ Finset.range (i + 1), G r i A := fun i ↦
    (Finset.measurable_fun_sum _ fun r _ ↦ hG r i).const_mul _
  have hterm : ∀ i : ℕ, ∫⁻ A, ENNReal.ofReal (b i) * ∑ r ∈ Finset.range (i + 1), G r i A ∂ν ≤
      ENNReal.ofReal (|C| * ((i : ℝ) ^ 1 * q ^ i + q ^ i)) := by
    intro i
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun r _ ↦ hG r i),
      lintegral_finsetSum _ fun r _ ↦ hG r i]
    have hX : 0 ≤ (2 : ℝ) ^ (-(i : ℝ) * (3 * g)) := Real.rpow_nonneg t2.le _
    have hn : ENNReal.ofReal ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
    have h1 : ∑ r ∈ Finset.range (i + 1), ∫⁻ A, G r i A ∂ν ≤
        ENNReal.ofReal (((i : ℝ) + 1) * (|C| * (2 : ℝ) ^ (-(i : ℝ) * (3 * g)))) := by
      refine (Finset.sum_le_sum (g := fun _ ↦
        ENNReal.ofReal (|C| * (2 : ℝ) ^ (-(i : ℝ) * (3 * g)))) fun r _ ↦ (h r i).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) hX))).trans ?_
      have hn0 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
      refine le_of_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul hn0, hn]
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [← ENNReal.ofReal_mul (hb0 i).le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h2 : b i * (2 : ℝ) ^ (-(i : ℝ) * (3 * g)) = q ^ i := by
      rw [hb, hq, ← Real.rpow_add t2, ← Real.rpow_mul_natCast t2.le]
      congr 1
      ring
    calc b i * (((i : ℝ) + 1) * (|C| * (2 : ℝ) ^ (-(i : ℝ) * (3 * g))))
        = |C| * (((i : ℝ) + 1) * (b i * (2 : ℝ) ^ (-(i : ℝ) * (3 * g)))) := by ring
      _ = |C| * ((i : ℝ) ^ 1 * q ^ i + q ^ i) := by
          rw [h2]
          ring
  have hfin : ∫⁻ A, ∑' i : ℕ, ENNReal.ofReal (b i) *
      ∑ r ∈ Finset.range (i + 1), G r i A ∂ν ≠ ∞ := by
    rw [lintegral_tsum fun i ↦ (hm i).aemeasurable]
    exact ne_top_of_le_ne_top hS.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hterm)
  have hmt : Measurable fun A ↦ ∑' i : ℕ, ENNReal.ofReal (b i) *
      ∑ r ∈ Finset.range (i + 1), G r i A := Measurable.tsum hm
  filter_upwards [ae_lt_top hmt hfin] with A hA
  obtain ⟨T, hT⟩ : ∃ T : ℝ≥0∞, T = ∑' i : ℕ, ENNReal.ofReal (b i) *
      ∑ r ∈ Finset.range (i + 1), G r i A := ⟨_, rfl⟩
  replace hA : T < ∞ := by
    rw [hT]
    exact hA
  refine ⟨T.toReal, ENNReal.toReal_nonneg, fun r i hri ↦ ?_⟩
  have h2 : ENNReal.ofReal (b i) * G r i A ≤ T := by
    have h3 : G r i A ≤ ∑ r ∈ Finset.range (i + 1), G r i A :=
      Finset.single_le_sum (f := fun r ↦ G r i A) (fun _ _ ↦ by simp)
        (Finset.mem_range.2 (by omega))
    rw [hT]
    exact (mul_le_mul' le_rfl h3).trans (ENNReal.le_tsum (f := fun i : ℕ ↦ ENNReal.ofReal (b i) *
      ∑ r ∈ Finset.range (i + 1), G r i A) i)
  have hbi : ENNReal.ofReal ((b i)⁻¹) * ENNReal.ofReal (b i) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (hb0 i).le), inv_mul_cancel₀ (hb0 i).ne',
      ENNReal.ofReal_one]
  have hbe : (2 : ℝ) ^ (-(i : ℝ) * (5 / 2 * g)) = (b i)⁻¹ := by
    rw [hb, ← Real.rpow_neg t2.le]
    congr 1
    ring
  calc G r i A = ENNReal.ofReal ((b i)⁻¹) * (ENNReal.ofReal (b i) * G r i A) := by
        rw [← mul_assoc, hbi, one_mul]
    _ ≤ ENNReal.ofReal ((b i)⁻¹) * T := mul_le_mul' le_rfl h2
    _ = ENNReal.ofReal (T.toReal * (2 : ℝ) ^ (-(i : ℝ) * (5 / 2 * g))) := by
        rw [hbe, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA.ne, mul_comm]

/-! ### The projected tests -/

private lemma el_lin {A : Mat k m} (hA : A ∈ box k m 1) (u : E k) :
    ‖Matrix.toEuclideanLin A u‖ ≤ m * (k * ‖u‖) := by
  refine el_norm_le _ (by positivity) fun i ↦ ?_
  have h1 : (Matrix.toEuclideanLin A u) i = ∑ l, A i l * u l := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∑ l, |A i l * u l| ≤ ∑ _l : Fin k, ‖u‖ := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [abs_mul]
    calc |A i l| * |u l| ≤ 1 * ‖u‖ :=
          mul_le_mul (hA i l) (el_coord u l) (abs_nonneg _) zero_le_one
      _ = ‖u‖ := one_mul _
  refine h2.trans (le_of_eq ?_)
  simp

private lemma el_cell_diam {A : Mat k m} (hA : A ∈ box k m 1) {p : E m} {ρ : ℝ} (hρ : 0 < ρ)
    {z w : Z k m} (hz : ‖PA A z - p‖ ≤ ρ) (hw : ‖PA A w - p‖ ≤ ρ)
    (h : ∀ i, ⌊z.1 i / ρ⌋ = ⌊w.1 i / ρ⌋) :
    ‖z - w‖ ≤ ((k : ℝ) + 2 + m * (k * k)) * ρ := by
  have h1 : ‖z.1 - w.1‖ ≤ k * ρ := by
    refine el_norm_le _ hρ.le fun i ↦ ?_
    change |z.1 i - w.1 i| ≤ ρ
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (h i)
    rw [← sub_div, abs_div, abs_of_pos hρ, div_lt_one hρ] at h2
    exact h2.le
  have h3 : z.2 - w.2 = (PA A z - p) - (PA A w - p) + Matrix.toEuclideanLin A (z.1 - w.1) := by
    simp only [PA, map_sub]
    abel
  have h4 : ‖Matrix.toEuclideanLin A (z.1 - w.1)‖ ≤ m * (k * (k * ρ)) :=
    (el_lin hA _).trans (by gcongr)
  have h5 : ‖z.2 - w.2‖ ≤ ρ + ρ + m * (k * (k * ρ)) := by
    rw [h3]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hz hw)) h4)
  have p1 : 0 ≤ (k : ℝ) * ρ := by positivity
  have p2 : 0 ≤ (m : ℝ) * (k * (k * ρ)) := by positivity
  have e : ((k : ℝ) + 2 + m * (k * k)) * ρ = k * ρ + (ρ + ρ) + m * (k * (k * ρ)) := by ring
  rw [e]
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · change ‖z.1 - w.1‖ ≤ _
    linarith
  · change ‖z.2 - w.2‖ ≤ _
    linarith

private lemma el_test_small {A : Mat k m} (hA : A ∈ box k m 1) {ν : Measure (Z k m)} {s R : ℝ}
    (hR0 : 0 ≤ R) (hν : Frost ν s 1) (hR : ν (Metric.closedBall 0 R)ᶜ = 0) (p : E m) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ν (PA A ⁻¹' Metric.closedBall p ρ) ≤
      ENNReal.ofReal (((2 * R + 3) / ρ) ^ k * (((k : ℝ) + 2 + m * (k * k)) * ρ) ^ s) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (k : ℝ) + 2 + m * (k * k) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  rw [← hc]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈R / ρ⌉₊ := ⟨_, rfl⟩
  have hn1 : R / ρ ≤ n := by
    rw [hn]
    exact Nat.le_ceil _
  have hn2 : (n : ℝ) < R / ρ + 1 := by
    rw [hn]
    exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin k → ℤ),
      T = Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(n : ℤ)) n := ⟨_, rfl⟩
  have hTc : T.card = (2 * n + 1) ^ k := by
    rw [hT, Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  obtain ⟨G, hG⟩ : ∃ G : (Fin k → ℤ) → Set (Z k m), ∀ q z, z ∈ G q ↔
      ‖PA A z - p‖ ≤ ρ ∧ ∀ i, ⌊z.1 i / ρ⌋ = q i :=
    ⟨fun q ↦ {z | ‖PA A z - p‖ ≤ ρ ∧ ∀ i, ⌊z.1 i / ρ⌋ = q i}, fun _ _ ↦ Iff.rfl⟩
  have h1 : PA A ⁻¹' Metric.closedBall p ρ ⊆ (Metric.closedBall (0 : Z k m) R)ᶜ ∪ ⋃ q ∈ T, G q := by
    intro z hz
    by_cases hzR : z ∈ Metric.closedBall (0 : Z k m) R
    · refine Or.inr (mem_iUnion₂.2 ⟨fun i ↦ ⌊z.1 i / ρ⌋, ?_, (hG _ _).2 ⟨?_, fun _ ↦ rfl⟩⟩)
      · rw [hT]
        refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ?_
        have a1 : |z.1 i| ≤ R :=
          ((el_coord z.1 i).trans (norm_fst_le z)).trans (mem_closedBall_zero_iff.1 hzR)
        have a2 : |z.1 i / ρ| ≤ n := by
          rw [abs_div, abs_of_pos hρ]
          exact (div_le_div_of_nonneg_right a1 hρ.le).trans hn1
        obtain ⟨a3, a4⟩ := abs_le.1 a2
        refine ⟨Int.le_floor.2 ?_, ?_⟩
        · push_cast
          exact a3
        · have a5 : ((⌊z.1 i / ρ⌋ : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by
            push_cast
            exact (Int.floor_le _).trans a4
          exact_mod_cast a5
      · have a6 : PA A z ∈ Metric.closedBall p ρ := hz
        rwa [Metric.mem_closedBall, dist_eq_norm] at a6
    · exact Or.inl hzR
  have h2 : ∀ q ∈ T, ν (G q) ≤ ENNReal.ofReal ((c * ρ) ^ s) := by
    intro q _
    rcases (G q).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
    · simp [h0]
    · have h3 := hν w (c * ρ) (mul_pos hc0 hρ)
      rw [one_mul] at h3
      refine (measure_mono fun z hz ↦ ?_).trans h3
      rw [Metric.mem_closedBall, dist_eq_norm, hc]
      obtain ⟨b1, b2⟩ := (hG _ _).1 hz
      obtain ⟨b3, b4⟩ := (hG _ _).1 hw
      exact el_cell_diam hA hρ b1 b3 fun i ↦ (b2 i).trans (b4 i).symm
  have hQ : 0 ≤ (c * ρ) ^ s := Real.rpow_nonneg (mul_pos hc0 hρ).le _
  calc ν (PA A ⁻¹' Metric.closedBall p ρ)
      ≤ ν (Metric.closedBall (0 : Z k m) R)ᶜ + ν (⋃ q ∈ T, G q) :=
        (measure_mono h1).trans (measure_union_le _ _)
    _ ≤ 0 + ∑ q ∈ T, ν (G q) := add_le_add hR.le (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _q ∈ T, ENNReal.ofReal ((c * ρ) ^ s) := by
        rw [zero_add]
        exact Finset.sum_le_sum h2
    _ = ENNReal.ofReal ((T.card : ℝ) * (c * ρ) ^ s) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((2 * R + 3) / ρ) ^ k * (c * ρ) ^ s) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hQ)
        rw [hTc]
        push_cast
        refine pow_le_pow_left₀ (by positivity) ?_ k
        have b1 : 1 ≤ 1 / ρ := by
          rw [le_div_iff₀ hρ]
          linarith
        have b2 : (2 * R + 3) / ρ = 2 * (R / ρ) + 3 * (1 / ρ) := by ring
        rw [b2]
        linarith

private lemma el_test {s d R : ℝ} (hR0 : 0 ≤ R) (hds : d ≤ s) : ∃ Ct : ℝ,
    ∀ A ∈ box k m 1, ∀ ν : Measure (Z k m), Frost ν s 1 → ν univ ≤ 1 →
      ν (Metric.closedBall 0 R)ᶜ = 0 → Frost (ν.map (PA A)) (max 0 (d - k)) Ct := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (k : ℝ) + 2 + m * (k * k) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  refine ⟨max 1 ((2 * R + 3) ^ k * c ^ s), fun A hA ν hν hν1 hR p ρ hρ ↦ ?_⟩
  rw [Measure.map_apply (el_meas_PA A) Metric.isClosed_closedBall.measurableSet]
  have hpow : 0 ≤ ρ ^ (max 0 (d - k)) := Real.rpow_nonneg hρ.le _
  by_cases hcase : 1 ≤ ρ ∨ d - k ≤ 0
  · refine ((measure_mono (subset_univ _)).trans hν1).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ ρ ^ (max 0 (d - k)) := by
      rcases hcase with h | h
      · exact Real.one_le_rpow h (le_max_left _ _)
      · rw [max_eq_left h, Real.rpow_zero]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul (le_max_left _ _) h1 zero_le_one (zero_le_one.trans (le_max_left _ _))
  · rw [not_or, not_le, not_le] at hcase
    obtain ⟨hρ1, hdk⟩ := hcase
    refine (el_test_small hA hR0 hν hR p hρ hρ1.le).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)
    rw [max_eq_right hdk.le, Real.mul_rpow hc0.le hρ.le, div_pow]
    have h2 : ρ ^ s ≤ ρ ^ (d - k) * ρ ^ k := by
      rw [← Real.rpow_natCast ρ k, ← Real.rpow_add hρ]
      exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
    have hρk : 0 < ρ ^ k := pow_pos hρ k
    have hcs : 0 < c ^ s := Real.rpow_pos_of_pos hc0 _
    have hRk : 0 < (2 * R + 3) ^ k := pow_pos (by linarith) k
    calc (2 * R + 3) ^ k / ρ ^ k * (c ^ s * ρ ^ s)
        ≤ (2 * R + 3) ^ k / ρ ^ k * (c ^ s * (ρ ^ (d - k) * ρ ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hcs.le) (div_pos hRk hρk).le
      _ = (2 * R + 3) ^ k * c ^ s * ρ ^ (d - k) * (ρ ^ k / ρ ^ k) := by ring
      _ = (2 * R + 3) ^ k * c ^ s * ρ ^ (d - k) := by rw [div_self hρk.ne', mul_one]
/-! ### Decay of the pairing for almost every matrix -/

private lemma el_gain (hk : 3 ≤ k) (hj : 1 ≤ j) : 0 < gain k j ∧ gain k j ≤ 1 / 4096 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (4096 : ℝ) ≤ 4096 * k * j := by nlinarith
  unfold gain
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h1⟩

private lemma el_near_num {m M r i : ℕ} {d β C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hd : 2 * β ≤ d - m) (hi : i ≤ r + M) :
    ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * (C * (c * (2 : ℝ)⁻¹ ^ r) ^ d) ≤
      ((2 : ℝ) ^ ((M : ℝ) * m) * (C * c ^ d)) * (4 : ℝ) ^ (-(r : ℝ) * β) := by
  rw [Real.mul_rpow hc.le (el_half_pos r).le, el_two_pow, el_two_pow, el_four]
  have h1 : (2 : ℝ) ^ (-(i : ℝ) * -(m : ℝ)) * (2 : ℝ) ^ (-(r : ℝ) * d) ≤
      (2 : ℝ) ^ ((M : ℝ) * m) * (2 : ℝ) ^ (2 * (-(r : ℝ) * β)) := by
    rw [← Real.rpow_add t2, ← Real.rpow_add t2]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hi' : (i : ℝ) ≤ r + M := by exact_mod_cast hi
    have a1 : (i : ℝ) * m ≤ (r + M) * m := mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg m)
    have a2 : (r : ℝ) * (2 * β) ≤ r * (d - m) := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg r)
    linarith
  have h2 : 0 ≤ C * c ^ d := mul_nonneg hC (Real.rpow_nonneg hc.le _)
  calc (2 : ℝ) ^ (-(i : ℝ) * -(m : ℝ)) * (C * (c ^ d * (2 : ℝ) ^ (-(r : ℝ) * d)))
      = C * c ^ d * ((2 : ℝ) ^ (-(i : ℝ) * -(m : ℝ)) * (2 : ℝ) ^ (-(r : ℝ) * d)) := by ring
    _ ≤ C * c ^ d * ((2 : ℝ) ^ ((M : ℝ) * m) * (2 : ℝ) ^ (2 * (-(r : ℝ) * β))) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

private lemma el_decay (hk : 3 ≤ k) (hj : 1 ≤ j) {K : Set (Z k (j + 1))} (hK : IsCompact K)
    {s d C δ : ℝ} {σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))}
    (hσ : TestFamily K s σ) {μ : Measure (Z k (j + 1))} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0)
    (hC : 0 ≤ C) (hμ : Frost μ d C) (hds : d ≤ s) (hδ0 : 0 < δ) (hδ : δ ≤ gain k j / 100)
    (hd : d = (j : ℝ) + 1 + k / 2 - δ) :
    ∀ᵐ A : Mat k (j + 1), ∃ C' : ℝ, ∀ i : ℕ,
      |J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) ((σ A).map (PA A))| ≤
        C' * (4 : ℝ) ^ (-(i : ℝ) * (5 / 4 * gain k j)) := by
  obtain ⟨hg0, hg1⟩ := el_gain hk hj
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : Z k (j + 1))
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max R₀ 0 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact le_max_right _ _
  have hKR : K ⊆ Metric.closedBall 0 R := by
    rw [hR]
    exact hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hμR : μ (Metric.closedBall 0 R)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hKR) hμK
  have hσR : ∀ A, σ A (Metric.closedBall 0 R)ᶜ = 0 := by
    intro A
    obtain ⟨F, -, hFs, hF0⟩ := hσ.carrier A
    exact measure_mono_null (compl_subset_compl.2 fun z hz ↦ hKR (hFs hz).1) hF0
  haveI : ProbabilityTheory.IsFiniteKernel σ := ⟨⟨1, ENNReal.one_lt_top, hσ.mass_le⟩⟩
  choose N e he hcov using fun r : ℕ ↦ el_cover (k := k) (m := j + 1) r R
  obtain ⟨L, hL⟩ := el_nbr_over k (j + 1)
  obtain ⟨Ct, hCt⟩ := el_test (k := k) (m := j + 1) hR0 hds
  obtain ⟨C1, hC1⟩ := low_annulus (k := k) (j := j) hk hj (M := k + j + 1) le_rfl
    (d := d) (h := max 0 (d - k)) (C := max (L * C) Ct) (R := R) (le_max_left _ _)
    (max_le (by linarith) (by linarith)) (by linarith)
    (by linarith [le_max_right (0 : ℝ) (d - k)])
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → Mat k (j + 1) → ℝ≥0∞, ∀ r i A, G r i A =
      ∑ ι : Fin (N r), ENNReal.ofReal |dop (k + j + 1) (fun p ↦ J ((2 : ℝ)⁻¹ ^ p)
        ((μ.restrict (nbr r (e r ι))).map (PA A))
        (((σ A).restrict (cube r (e r ι))).map (PA A))) i| := ⟨_, fun _ _ _ ↦ rfl⟩
  have hmeas : ∀ r i (ι : Fin (N r)), Measurable fun A : Mat k (j + 1) ↦
      ENNReal.ofReal |dop (k + j + 1) (fun p ↦ J ((2 : ℝ)⁻¹ ^ p)
        ((μ.restrict (nbr r (e r ι))).map (PA A))
        (((σ A).restrict (cube r (e r ι))).map (PA A))) i| := by
    intro r i ι
    have h1 := el_dop_meas (fun p (A : Mat k (j + 1)) ↦ J ((2 : ℝ)⁻¹ ^ p)
      ((μ.restrict (nbr r (e r ι))).map (PA A))
      (((σ A).restrict (cube r (e r ι))).map (PA A)))
      (fun p ↦ el_measJ (σ.restrict (el_cube_meas r (e r ι))) (μ.restrict (nbr r (e r ι)))
        ((2 : ℝ)⁻¹ ^ p)) (k + j + 1) i
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp h1)
  have hGm : ∀ r i, Measurable (G r i) := by
    intro r i
    have h1 : G r i = fun A ↦ ∑ ι : Fin (N r), ENNReal.ofReal |dop (k + j + 1)
        (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) ((μ.restrict (nbr r (e r ι))).map (PA A))
          (((σ A).restrict (cube r (e r ι))).map (PA A))) i| := funext (hG r i)
    rw [h1]
    exact Finset.measurable_fun_sum _ fun ι _ ↦ hmeas r i ι
  have hGi : ∀ r i : ℕ, ∫⁻ A, G r i A ≤
      ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(i : ℝ) * (3 * gain k j))) := by
    intro r i
    have F0 : Frost (∑ ι, μ.restrict (nbr r (e r ι))) d (max (L * C) Ct) :=
      el_frost_const (el_frost_smul hμ (hL μ r (N r) (e r) (he r))) (le_max_left _ _)
    have F2 : ∀ A, ∑ ι, (σ.restrict (el_cube_meas r (e r ι))) A univ ≤ 1 := by
      intro A
      simp only [ProbabilityTheory.Kernel.restrict_apply]
      exact (el_cube_sum (σ A) r (he r)).trans (hσ.mass_le A)
    have F3 : ∀ (ι : Fin (N r)) A,
        (σ.restrict (el_cube_meas r (e r ι))) A (Metric.closedBall 0 R)ᶜ = 0 := by
      intro ι A
      rw [ProbabilityTheory.Kernel.restrict_apply]
      exact el_null (hσR A)
    have F4 : ∀ (ι : Fin (N r)) A, A ∉ box k (j + 1) 1 →
        (σ.restrict (el_cube_meas r (e r ι))) A = 0 := by
      intro ι A hA
      rw [ProbabilityTheory.Kernel.restrict_apply, hσ.chart A hA, Measure.restrict_zero]
    have F5 : ∀ A, Frost ((∑ ι, (σ.restrict (el_cube_meas r (e r ι))) A).map (PA A))
        (max 0 (d - k)) (max (L * C) Ct) := by
      intro A
      simp only [ProbabilityTheory.Kernel.restrict_apply]
      have hle : (∑ ι, (σ A).restrict (cube r (e r ι))).map (PA A) ≤ (σ A).map (PA A) :=
        Measure.map_mono (el_cube_over (σ A) r (he r)) (el_meas_PA A)
      refine el_frost_mono ?_ hle
      by_cases hA : A ∈ box k (j + 1) 1
      · exact el_frost_const (hCt A hA (σ A) (hσ.frost A) (hσ.mass_le A) (hσR A)) (le_max_right _ _)
      · rw [hσ.chart A hA]
        intro x t _
        simp
    have h1 := hC1 (N r) (fun ι ↦ μ.restrict (nbr r (e r ι)))
      (fun ι ↦ σ.restrict (el_cube_meas r (e r ι))) (fun ι ↦ inferInstance) F0
      (fun ι ↦ el_null hμR) F2 F3 F4 F5 i
    simp only [ProbabilityTheory.Kernel.restrict_apply] at h1
    simp only [hG]
    rw [lintegral_finsetSum _ fun ι _ ↦ hmeas r i ι]
    exact h1
  filter_upwards [el_ae G hGm hg0 hGi] with A hA
  obtain ⟨S, hS0, hS⟩ := hA
  obtain ⟨F, hF, hFs, hF0⟩ := hσ.carrier A
  obtain ⟨Cn, hCn⟩ : ∃ Cn : ℝ, Cn = (2 : ℝ) ^ (((k + j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
      (C * cc k (j + 1) ^ d) := ⟨_, rfl⟩
  have hβ : ∀ n : ℕ, 5 / 4 * gain k j ≠ n := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero] at hn
      linarith
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      linarith
  have hβM : 5 / 4 * gain k j < ((k + j + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  refine seq_bound (k + j + 1) (5 / 4 * gain k j) (max S Cn) hβ hβM
    (fun i ↦ J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) ((σ A).map (PA A))) fun r ↦
    ⟨fun i ↦ ∑ ι, J ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (nbr r (e r ι))).map (PA A))
        (((σ A).restrict (cube r (e r ι))).map (PA A)),
      fun i ↦ ∑ ι, J ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (nbr r (e r ι))ᶜ).map (PA A))
        (((σ A).restrict (cube r (e r ι))).map (PA A)),
      fun i ↦ el_split _ A (hσR A) r (he r) (hcov r), ?_, ?_, ?_⟩
  · obtain ⟨η, hη, hsep⟩ := el_eta A hK hF hFs (el_half_pos r)
    exact el_tend (j + 1) hη _ fun i ↦ el_far hμK hF0 A r hη hsep (e r) (el_half_pos i)
  · intro i hi
    have h1 := hS r i hi
    rw [hG, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hS0 (Real.rpow_nonneg t2.le _))] at h1
    refine le_trans (el_dop_abs (fun ι p ↦ J ((2 : ℝ)⁻¹ ^ p)
      ((μ.restrict (nbr r (e r ι))).map (PA A))
      (((σ A).restrict (cube r (e r ι))).map (PA A))) (k + j + 1) i) (h1.trans ?_)
    have h2 : (4 : ℝ) ^ (-(i : ℝ) * (5 / 4 * gain k j)) =
        (2 : ℝ) ^ (-(i : ℝ) * (5 / 2 * gain k j)) := by
      rw [el_four]
      congr 1
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg t2.le _)
  · intro i _ hi
    have h1 := el_near hC hμ (hσ.mass_le A) A r (he r) (el_half_pos i)
    have h2 := el_near_num (m := j + 1) (β := 5 / 4 * gain k j) (d := d) hC (cc_pos k (j + 1))
      (by push_cast; linarith) hi
    rw [← hCn] at h2
    exact (h1.trans h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _))

/-! ### Heavy cubes -/

private lemma el_heavy_meas (μ : Measure (Z k m)) (i : ℕ) (p : ℝ) : MeasurableSet (heavy μ i p) :=
  el_pre i {q | (2 : ℝ) ^ (-(i : ℝ) * p) ≤ μ.real (cube i q)}

private lemma el_heavy_cube {μ ν : Measure (Z k m)} [IsFiniteMeasure ν] {s d p : ℝ}
    (hν : Frost ν s 1) (hds : d ≤ s) (i : ℕ) (q : Ix k m) :
    (2 : ℝ) ^ (-(i : ℝ) * (p - d)) / cc k m ^ s * (ν.restrict (heavy μ i p)).real (cube i q) ≤
      μ.real (cube i q) := by
  have hc := cc_pos k m
  have hcs : 0 < cc k m ^ s := Real.rpow_pos_of_pos hc _
  have hP : 0 < (2 : ℝ) ^ (-(i : ℝ) * (p - d)) := Real.rpow_pos_of_pos t2 _
  rw [measureReal_restrict_apply (el_cube_meas i q)]
  rcases (cube i q ∩ heavy μ i p : Set (Z k m)).eq_empty_or_nonempty with h0 | ⟨w, hw, hw'⟩
  · rw [h0, measureReal_empty, mul_zero]
    exact measureReal_nonneg
  · have h1 : (2 : ℝ) ^ (-(i : ℝ) * p) ≤ μ.real (cube i (cell i w)) := hw'
    rw [el_mem_cube.1 hw] at h1
    have hρ : 0 < cc k m * (2 : ℝ)⁻¹ ^ i := mul_pos hc (el_half_pos i)
    have h2 : ν.real (cube i q ∩ heavy μ i p) ≤ cc k m ^ s * (2 : ℝ) ^ (-(i : ℝ) * d) := by
      rw [measureReal_def]
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hcs.le (Real.rpow_nonneg t2.le _)) ?_
      refine (measure_mono fun z hz ↦ ?_).trans ((hν w _ hρ).trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact el_near_dist (el_self_nbr i hz.1) hw
      · rw [one_mul, Real.mul_rpow hc.le (el_half_pos i).le, el_two_pow]
        refine mul_le_mul_of_nonneg_left ?_ hcs.le
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have := mul_le_mul_of_nonneg_left hds (Nat.cast_nonneg (α := ℝ) i)
        linarith
    calc (2 : ℝ) ^ (-(i : ℝ) * (p - d)) / cc k m ^ s * ν.real (cube i q ∩ heavy μ i p)
        ≤ (2 : ℝ) ^ (-(i : ℝ) * (p - d)) / cc k m ^ s *
            (cc k m ^ s * (2 : ℝ) ^ (-(i : ℝ) * d)) :=
          mul_le_mul_of_nonneg_left h2 (div_pos hP hcs).le
      _ = (2 : ℝ) ^ (-(i : ℝ) * (p - d)) * (2 : ℝ) ^ (-(i : ℝ) * d) *
            (cc k m ^ s / cc k m ^ s) := by ring
      _ = (2 : ℝ) ^ (-(i : ℝ) * p) := by
          rw [div_self hcs.ne', mul_one, ← Real.rpow_add t2]
          congr 1
          ring
      _ ≤ μ.real (cube i q) := h1

private lemma el_heavy_sq (A : Mat k m) {μ ν : Measure (Z k m)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {s d p β C' R : ℝ} (hν : Frost ν s 1) (hds : d ≤ s)
    (hR : ν (Metric.closedBall 0 R)ᶜ = 0)
    (hJ : ∀ i : ℕ, |J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (ν.map (PA A))| ≤
      C' * (4 : ℝ) ^ (-(i : ℝ) * β)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i : ℕ, ν.real (heavy μ i p) ^ 2 ≤
      D * (2 : ℝ) ^ (-(i : ℝ) * (2 * β - (p - d))) := by
  obtain ⟨c, hc, h1⟩ := comparison A
  obtain ⟨c', hc', h2⟩ := gE_lower A R
  have hcs : 0 < cc k m ^ s := Real.rpow_pos_of_pos (cc_pos k m) _
  refine ⟨|C'| * cc k m ^ s / (c * c'),
    div_nonneg (mul_nonneg (abs_nonneg _) hcs.le) (mul_pos hc hc').le, fun i ↦ ?_⟩
  have hP : 0 < (2 : ℝ) ^ (-(i : ℝ) * (p - d)) := Real.rpow_pos_of_pos t2 _
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 : ℝ) ^ (-(i : ℝ) * (p - d)) / cc k m ^ s := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact div_pos hP hcs
  have e1 := h1 μ (ν.restrict (heavy μ i p)) i κ hκ0.le fun q ↦ by
    rw [hκ]
    exact el_heavy_cube hν hds i q
  have e2 := h2 (ν.restrict (heavy μ i p)) (el_null hR) ((2 : ℝ)⁻¹ ^ i) (el_half_pos i)
    (el_half_le i)
  have e3 := J_mono_right (el_half_pos i) (μ.map (PA A))
    (Measure.map_mono (Measure.restrict_le_self (μ := ν) (s := heavy μ i p)) (el_meas_PA A))
  have e4 : J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (ν.map (PA A)) ≤ |C'| * (4 : ℝ) ^ (-(i : ℝ) * β) :=
    ((le_abs_self _).trans (hJ i)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.rpow_nonneg (by norm_num) _))
  have hT : (ν.restrict (heavy μ i p)).real univ = ν.real (heavy μ i p) := by
    rw [measureReal_def, Measure.restrict_apply_univ, measureReal_def]
  rw [hT] at e2
  have tt : (2 : ℝ) ^ (i * m) * ((2 : ℝ)⁻¹ ^ i) ^ (m : ℝ) = 1 := by
    rw [Real.rpow_natCast, ← pow_mul, ← mul_pow]
    norm_num
  have hX : 0 < c * κ * (2 : ℝ) ^ (i * m) := by positivity
  have e5 : c * κ * c' * ν.real (heavy μ i p) ^ 2 ≤ |C'| * (4 : ℝ) ^ (-(i : ℝ) * β) := by
    calc c * κ * c' * ν.real (heavy μ i p) ^ 2
        = c * κ * c' * ν.real (heavy μ i p) ^ 2 *
            ((2 : ℝ) ^ (i * m) * ((2 : ℝ)⁻¹ ^ i) ^ (m : ℝ)) := by rw [tt, mul_one]
      _ = c * κ * (2 : ℝ) ^ (i * m) *
            (c' * ((2 : ℝ)⁻¹ ^ i) ^ (m : ℝ) * ν.real (heavy μ i p) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 hX.le
      _ ≤ _ := e1
      _ ≤ _ := e3
      _ ≤ _ := e4
  have hQ : (4 : ℝ) ^ (-(i : ℝ) * β) =
      (2 : ℝ) ^ (-(i : ℝ) * (2 * β - (p - d))) * (2 : ℝ) ^ (-(i : ℝ) * (p - d)) := by
    rw [el_four, ← Real.rpow_add t2]
    congr 1
    ring
  have hY : 0 < c * κ * c' := by positivity
  refine le_of_mul_le_mul_left (e5.trans (le_of_eq ?_)) hY
  rw [hQ, hκ]
  have hcc : c * c' ≠ 0 := (mul_pos hc hc').ne'
  symm
  calc c * ((2 : ℝ) ^ (-(i : ℝ) * (p - d)) / cc k m ^ s) * c' *
        (|C'| * cc k m ^ s / (c * c') * (2 : ℝ) ^ (-(i : ℝ) * (2 * β - (p - d))))
      = |C'| * ((2 : ℝ) ^ (-(i : ℝ) * (2 * β - (p - d))) * (2 : ℝ) ^ (-(i : ℝ) * (p - d))) *
          ((c * c') / (c * c')) * (cc k m ^ s / cc k m ^ s) := by ring
    _ = _ := by rw [div_self hcc, div_self hcs.ne', mul_one, mul_one]

private lemma el_heavy_null (A : Mat k m) {μ ν : Measure (Z k m)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {s d p β C' R : ℝ} (hν : Frost ν s 1) (hds : d ≤ s)
    (hR : ν (Metric.closedBall 0 R)ᶜ = 0)
    (hJ : ∀ i : ℕ, |J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (ν.map (PA A))| ≤
      C' * (4 : ℝ) ^ (-(i : ℝ) * β)) (hβ : p - d < 2 * β) :
    ν {z | ∃ᶠ i : ℕ in atTop, z ∈ heavy μ i p} = 0 := by
  obtain ⟨D, hD, h⟩ := el_heavy_sq (p := p) A hν hds hR hJ
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 : ℝ) ^ (-((2 * β - (p - d)) / 2)) := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact Real.rpow_pos_of_pos t2 _
  have hu1 : u < 1 := by
    rw [hu]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 : ∀ i : ℕ, ν.real (heavy μ i p) ≤ √D * u ^ i := by
    intro i
    have h2 : (√D * u ^ i) ^ 2 = D * (2 : ℝ) ^ (-(i : ℝ) * (2 * β - (p - d))) := by
      rw [mul_pow, Real.sq_sqrt hD, hu, ← Real.rpow_mul_natCast t2.le, sq, ← Real.rpow_add t2]
      congr 2
      ring
    refine (pow_le_pow_iff_left₀ measureReal_nonneg (by positivity) two_ne_zero).1 ?_
    rw [h2]
    exact h i
  have hS : Summable fun i : ℕ ↦ √D * u ^ i :=
    (summable_geometric_of_lt_one hu0.le hu1).mul_left _
  refine measure_setOfPred_frequently_eq_zero (p := fun i z ↦ z ∈ heavy μ i p) ?_
  refine ne_top_of_le_ne_top hS.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun i ↦ ?_)
  change ν (heavy μ i p) ≤ _
  rw [← ofReal_measureReal (measure_ne_top ν (heavy μ i p))]
  exact ENNReal.ofReal_le_ofReal (h1 i)

/-! ### The average -/

private lemma el_avg (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)) {S : Set (Z k m)}
    (hS : MeasurableSet S) : avg σ S = ∫⁻ A in box k m 1, σ A S :=
  Measure.bind_apply hS σ.measurable.aemeasurable

private lemma el_box (k m : ℕ) : volume (box k m 1) < ∞ := by
  change (volume : Measure (Fin m → Fin k → ℝ)) {A | ∀ i j, |A i j| ≤ 1} < ∞
  have hc : IsCompact (Set.pi univ fun _ : Fin m ↦ Set.pi univ fun _ : Fin k ↦
      Set.Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {A : Fin m → Fin k → ℝ | ∀ i j, |A i j| ≤ 1} ⊆
      Set.pi univ fun _ : Fin m ↦ Set.pi univ fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1 := fun A hA ↦
    Set.mem_univ_pi.2 fun i ↦ Set.mem_univ_pi.2 fun l ↦
      Set.mem_Icc.2 (abs_le.1 ((show ∀ i j, |A i j| ≤ 1 from hA) i l))
  exact (measure_mono hsub).trans_lt hc.measure_lt_top

private lemma el_avg_finite {K : Set (Z k m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ) :
    IsFiniteMeasure (avg σ) := by
  refine ⟨?_⟩
  rw [el_avg σ MeasurableSet.univ]
  refine (lintegral_mono (g := fun _ ↦ 1) hσ.mass_le).trans_lt ?_
  rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
  exact el_box k m

private lemma el_avg_carrier {K : Set (Z k m)} (hK : IsCompact K) {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ) :
    avg σ Kᶜ = 0 := by
  rw [el_avg σ hK.isClosed.measurableSet.compl]
  have h : ∀ A, σ A Kᶜ = 0 := by
    intro A
    obtain ⟨F, -, hFs, hF0⟩ := hσ.carrier A
    exact measure_mono_null (compl_subset_compl.2 fun z hz ↦ (hFs hz).1) hF0
  simp [h]

private lemma el_freq_meas (μ : Measure (Z k m)) (p : ℝ) :
    MeasurableSet {z | ∃ᶠ i : ℕ in atTop, z ∈ heavy μ i p} := by
  have h : {z | ∃ᶠ i : ℕ in atTop, z ∈ heavy μ i p} = limsup (fun i ↦ heavy μ i p) atTop := by
    ext z
    exact Filter.mem_limsup_iff_frequently_mem.symm
  rw [h]
  exact MeasurableSet.measurableSet_limsup fun i ↦ el_heavy_meas μ i p

/-- The exponent `m + k/2` is excluded for `k ≥ 3`, `m ≥ 2` and `k ≤ 2m`. -/
theorem excl_low_hard (hk : 3 ≤ k) (hm : 2 ≤ m) (h : k ≤ 2 * m) : Excl k m ((m : ℝ) + k / 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  obtain ⟨hg0, hg1⟩ := el_gain hk hj
  refine ⟨gain k j / 100, by linarith, by linarith, fun K hK s C σ hs hσ hne hfr hinf ↦ hne ?_⟩
  haveI := el_avg_finite hσ
  have hfr' := el_frost_const hfr (le_abs_self C)
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Z k (j + 1))
  have hae := el_decay hk hj hK hσ (el_avg_carrier hK hσ) (abs_nonneg C) hfr' hs
    (δ := gain k j / 100) (by linarith) le_rfl (by rw [Nat.cast_add, Nat.cast_one])
  have h0 : avg σ {z | ∃ᶠ i : ℕ in atTop,
      z ∈ heavy (avg σ) i (((j + 1 : ℕ) : ℝ) + k / 2 + gain k j / 100)} = 0 := by
    rw [el_avg σ (el_freq_meas (avg σ) _)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_of_ae hae] with A hA
    obtain ⟨C', hC'⟩ := hA
    haveI : IsFiniteMeasure (σ A) := ⟨(hσ.mass_le A).trans_lt ENNReal.one_lt_top⟩
    obtain ⟨F, -, hFs, hF0⟩ := hσ.carrier A
    have hR : σ A (Metric.closedBall 0 R)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 fun z hz ↦ hKR (hFs hz).1) hF0
    exact el_heavy_null A (hσ.frost A) hs hR hC' (by linarith)
  refine Measure.measure_univ_eq_zero.1 (measure_mono_null ?_ (measure_union_null h0 (ae_iff.1 hinf)))
  intro z _
  exact em _

end KPlane
