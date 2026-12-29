-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FibInst
public import KPlaneVisibility.ScaleDefs
public import KPlaneVisibility.FirstComp
public import KPlaneVisibility.FibUpper
public import KPlaneVisibility.RatioPairing

/-!
# Selecting a scale for the count with lines

Off the polynomial exceptions all masses have an exponent, and finitely many bins suffice.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-! ### Arithmetic and asymptotic helpers -/

private lemma inv_two_pow_rpow (i : ℕ) (x : ℝ) :
    ((2 : ℝ)⁻¹ ^ i) ^ x = (2 : ℝ) ^ (-(i : ℝ) * x) := by
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) i, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2⁻¹),
    Real.inv_rpow (by positivity : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)]
  ring_nf

private lemma eventually_const_le_two_rpow (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i : ℕ in atTop, A ≤ (2 : ℝ) ^ ((i : ℝ) * δ) := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht : Tendsto (fun i : ℕ ↦ ((2 : ℝ) ^ δ) ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h1
  filter_upwards [Filter.tendsto_atTop.mp ht A] with i hi
  have heq : ((2 : ℝ) ^ δ) ^ i = (2 : ℝ) ^ ((i : ℝ) * δ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ δ) i, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    ring_nf
  linarith

private lemma eventually_two_rpow_le (C : ℝ) {u v : ℝ} (huv : u < v) :
    ∀ᶠ i : ℕ in atTop, C * (2 : ℝ) ^ (-(i : ℝ) * v) ≤ (2 : ℝ) ^ (-(i : ℝ) * u) := by
  filter_upwards [eventually_const_le_two_rpow C (sub_pos.mpr huv)] with i hi
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℝ) * v) := Real.rpow_pos_of_pos (by norm_num) _
  calc C * (2 : ℝ) ^ (-(i : ℝ) * v)
      ≤ (2 : ℝ) ^ ((i : ℝ) * (v - u)) * (2 : ℝ) ^ (-(i : ℝ) * v) := by gcongr
    _ = (2 : ℝ) ^ ((i : ℝ) * (v - u) + -(i : ℝ) * v) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ = (2 : ℝ) ^ (-(i : ℝ) * u) := by ring_nf

private noncomputable def expVal (i : ℕ) (m : ℝ) : ℝ :=
  -Real.log m / ((i : ℝ) * Real.log 2)

private lemma two_rpow_expVal {i : ℕ} (hi : 1 ≤ i) {m : ℝ} (hm : 0 < m) :
    (2 : ℝ) ^ (-(i : ℝ) * expVal i m) = m := by
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp : Real.log 2 * (-(i : ℝ) * expVal i m) = Real.log m := by
    unfold expVal
    field_simp [hi', hlog2]
  rw [hexp, Real.exp_log hm]

private lemma expVal_le_iff {i : ℕ} (hi : 1 ≤ i) {m α : ℝ} (hm : 0 < m) :
    expVal i m ≤ α ↔ (2 : ℝ) ^ (-(i : ℝ) * α) ≤ m := by
  have hi' : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (2 : ℝ) ^ (-(i : ℝ) * α) ≤ (2 : ℝ) ^ (-(i : ℝ) * expVal i m) ↔
      -(i : ℝ) * α ≤ -(i : ℝ) * expVal i m :=
    Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)
  rw [two_rpow_expVal hi hm] at h1
  rw [h1]
  constructor <;> intro h <;> nlinarith

private lemma le_expVal_iff {i : ℕ} (hi : 1 ≤ i) {m α : ℝ} (hm : 0 < m) :
    α ≤ expVal i m ↔ m ≤ (2 : ℝ) ^ (-(i : ℝ) * α) := by
  have hi' : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (2 : ℝ) ^ (-(i : ℝ) * expVal i m) ≤ (2 : ℝ) ^ (-(i : ℝ) * α) ↔
      -(i : ℝ) * expVal i m ≤ -(i : ℝ) * α :=
    Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)
  rw [two_rpow_expVal hi hm] at h1
  rw [h1]
  constructor <;> intro h <;> nlinarith

private lemma expVal_lt_iff {i : ℕ} (hi : 1 ≤ i) {m α : ℝ} (hm : 0 < m) :
    expVal i m < α ↔ (2 : ℝ) ^ (-(i : ℝ) * α) < m := by
  have hi' : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (2 : ℝ) ^ (-(i : ℝ) * α) < (2 : ℝ) ^ (-(i : ℝ) * expVal i m) ↔
      -(i : ℝ) * α < -(i : ℝ) * expVal i m :=
    Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)
  rw [two_rpow_expVal hi hm] at h1
  rw [h1]
  constructor <;> intro h <;> nlinarith

private lemma abs_sub_le_of_floor_div_eq {x y δ : ℝ} (hδ : 0 < δ)
    (h : ⌊x / δ⌋ = ⌊y / δ⌋) : |x - y| ≤ δ := by
  have h1 := Int.floor_le (x / δ)
  have h2 := Int.lt_floor_add_one (x / δ)
  have h3 := Int.floor_le (y / δ)
  have h4 := Int.lt_floor_add_one (y / δ)
  rw [h] at h1 h2
  have hlo : -1 < (x - y) / δ := by rw [sub_div]; linarith
  have hhi : (x - y) / δ < 1 := by rw [sub_div]; linarith
  rw [lt_div_iff₀ hδ] at hlo
  rw [div_lt_iff₀ hδ] at hhi
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Dyadic cubes, centers, boxes, and coordinate geometry -/

private abbrev Ix (k m : ℕ) : Type := (Fin k → ℤ) × (Fin m → ℤ)

private noncomputable def center {k m : ℕ} (i : ℕ) (q : Ix k m) : Z k m :=
  (WithLp.toLp 2 fun j ↦ ((q.1 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i,
   WithLp.toLp 2 fun j ↦ ((q.2 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i)

private lemma cell_center {k m : ℕ} (i : ℕ) (q : Ix k m) : cell i (center i q) = q := by
  have h2 : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i = 1 := by
    rw [← mul_pow]; norm_num
  ext j
  · change ⌊(2 : ℝ) ^ i * (((q.1 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i)⌋ = q.1 j
    have heq : (2 : ℝ) ^ i * (((q.1 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i) = (q.1 j : ℝ) + 1 / 2 := by
      calc (2 : ℝ) ^ i * (((q.1 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i)
          = ((q.1 j : ℝ) + 1 / 2) * ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) := by ring
        _ = (q.1 j : ℝ) + 1 / 2 := by rw [h2, mul_one]
    rw [heq, Int.floor_eq_iff]
    norm_num
  · change ⌊(2 : ℝ) ^ i * (((q.2 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i)⌋ = q.2 j
    have heq : (2 : ℝ) ^ i * (((q.2 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i) = (q.2 j : ℝ) + 1 / 2 := by
      calc (2 : ℝ) ^ i * (((q.2 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i)
          = ((q.2 j : ℝ) + 1 / 2) * ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) := by ring
        _ = (q.2 j : ℝ) + 1 / 2 := by rw [h2, mul_one]
    rw [heq, Int.floor_eq_iff]
    norm_num

private lemma center_injective {k m : ℕ} (i : ℕ) :
    Function.Injective (center (k := k) (m := m) i) := fun q₁ q₂ h ↦ by
  have := congrArg (cell i) h
  rwa [cell_center, cell_center] at this

private lemma norm_le_of_coord_le {n : ℕ} (x : E n) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ j : Fin n, |x j| ≤ s) : ‖x‖ ≤ √(n : ℝ) * s := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin n, ‖x j‖ ^ 2 ≤ (n : ℝ) * s ^ 2 := by
    calc ∑ j : Fin n, ‖x j‖ ^ 2
        ≤ ∑ _j : Fin n, s ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (x j), h j]) (h j)
      _ = (n : ℝ) * s ^ 2 := by simp
  calc √(∑ j : Fin n, ‖x j‖ ^ 2)
      ≤ √((n : ℝ) * s ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(n : ℝ) * √(s ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = √(n : ℝ) * s := by rw [Real.sqrt_sq hs]

private lemma abs_coord_sub_center_le {i : ℕ} {a : ℝ} {q : ℤ} (h : ⌊(2 : ℝ) ^ i * a⌋ = q) :
    |a - ((q : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i| ≤ (1 / 2) * (2 : ℝ)⁻¹ ^ i := by
  have hlo : (q : ℝ) ≤ (2 : ℝ) ^ i * a := by rw [← h]; exact Int.floor_le _
  have hhi : (2 : ℝ) ^ i * a < (q : ℝ) + 1 := by rw [← h]; exact Int.lt_floor_add_one _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have h2inv : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
  have hmul : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i = 1 := by rw [← mul_pow]; norm_num
  have ha_eq : a = ((2 : ℝ) ^ i * a) * (2 : ℝ)⁻¹ ^ i := by
    calc a = a * ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) := by rw [hmul, mul_one]
      _ = ((2 : ℝ) ^ i * a) * (2 : ℝ)⁻¹ ^ i := by ring
  rw [abs_le]
  constructor <;> nlinarith

private lemma norm_sub_center_le {k m : ℕ} (hk : k ≤ 4) (hm : m ≤ 4) {i : ℕ} {q : Ix k m}
    {z : Z k m} (hz : z ∈ cube i q) : ‖z - center i q‖ ≤ (2 : ℝ)⁻¹ ^ i := by
  have hcell : cell i z = q := hz
  have h1 : ∀ j : Fin k, ⌊(2 : ℝ) ^ i * z.1 j⌋ = q.1 j := fun j ↦
    congrFun (congrArg Prod.fst hcell) j
  have h2 : ∀ j : Fin m, ⌊(2 : ℝ) ^ i * z.2 j⌋ = q.2 j := fun j ↦
    congrFun (congrArg Prod.snd hcell) j
  have hh : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ i := by positivity
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [Prod.fst_sub]
    have hle := norm_le_of_coord_le (z.1 - (center i q).1) (by positivity : (0 : ℝ) ≤ (1 / 2) * (2 : ℝ)⁻¹ ^ i)
      (fun j ↦ abs_coord_sub_center_le (h1 j))
    have hsq : √(k : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (k : ℝ) ≤ 4 := by exact_mod_cast hk
      linarith
    nlinarith
  · rw [Prod.snd_sub]
    have hle := norm_le_of_coord_le (z.2 - (center i q).2) (by positivity : (0 : ℝ) ≤ (1 / 2) * (2 : ℝ)⁻¹ ^ i)
      (fun j ↦ abs_coord_sub_center_le (h2 j))
    have hsq : √(m : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (m : ℝ) ≤ 4 := by exact_mod_cast hm
      linarith
    nlinarith

private lemma cube_subset_closedBall_two {k m : ℕ} (hk : k ≤ 4) (hm : m ≤ 4) {i : ℕ} {q : Ix k m}
    {z : Z k m} (hz : z ∈ cube i q) :
    cube i q ⊆ Metric.closedBall z (2 * (2 : ℝ)⁻¹ ^ i) := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc ‖w - z‖ = ‖(w - center i q) - (z - center i q)‖ := by abel_nf
    _ ≤ ‖w - center i q‖ + ‖z - center i q‖ := norm_sub_le _ _
    _ ≤ (2 : ℝ)⁻¹ ^ i + (2 : ℝ)⁻¹ ^ i :=
        add_le_add (norm_sub_center_le hk hm hw) (norm_sub_center_le hk hm hz)
    _ = 2 * (2 : ℝ)⁻¹ ^ i := by ring

private lemma norm_sub_le_two_of_cell_eq {i : ℕ} {z z' : Z 2 2} (h : cell i z = cell i z') :
    ‖z - z'‖ ≤ 2 * (2 : ℝ)⁻¹ ^ i := by
  have hz' : z' ∈ cube i (cell i z) := h.symm
  have := cube_subset_closedBall_two (k := 2) (m := 2) (by omega) (by omega)
    (show z ∈ cube i (cell i z) from rfl) hz'
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at this
  exact this

private lemma norm_center_sub_center_ge {k m : ℕ} {i : ℕ} {q q' : Ix k m} (hne : q ≠ q') :
    (2 : ℝ)⁻¹ ^ i ≤ ‖center i q - center i q'‖ := by
  have hh : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ i := by positivity
  by_cases h1 : q.1 ≠ q'.1
  · obtain ⟨j, hj⟩ : ∃ j : Fin k, q.1 j ≠ q'.1 j := by
      by_contra hall; push_neg at hall; exact h1 (funext hall)
    have hdiff : (1 : ℝ) ≤ |(q.1 j : ℝ) - (q'.1 j : ℝ)| := by
      have : (1 : ℤ) ≤ |q.1 j - q'.1 j| := Int.one_le_abs (sub_ne_zero.mpr hj)
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|q.1 j - q'.1 j| : ℤ) : ℝ) := by exact_mod_cast this
      simpa using hcast
    have hcoord : (2 : ℝ)⁻¹ ^ i ≤ |(center i q - center i q').1 j| := by
      change (2 : ℝ)⁻¹ ^ i ≤ |((q.1 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i -
        ((q'.1 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i|
      have : ((q.1 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i - ((q'.1 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i =
          ((q.1 j : ℝ) - (q'.1 j : ℝ)) * (2 : ℝ)⁻¹ ^ i := by ring
      rw [this, abs_mul, abs_of_nonneg hh]
      nlinarith
    calc (2 : ℝ)⁻¹ ^ i ≤ ‖(center i q - center i q').1 j‖ := by rwa [Real.norm_eq_abs]
      _ ≤ ‖(center i q - center i q').1‖ := PiLp.norm_apply_le _ j
      _ ≤ ‖center i q - center i q'‖ := norm_fst_le _
  · push_neg at h1
    have h2 : q.2 ≠ q'.2 := fun h2' ↦ hne (Prod.ext h1 h2')
    obtain ⟨j, hj⟩ : ∃ j : Fin m, q.2 j ≠ q'.2 j := by
      by_contra hall; push_neg at hall; exact h2 (funext hall)
    have hdiff : (1 : ℝ) ≤ |(q.2 j : ℝ) - (q'.2 j : ℝ)| := by
      have : (1 : ℤ) ≤ |q.2 j - q'.2 j| := Int.one_le_abs (sub_ne_zero.mpr hj)
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|q.2 j - q'.2 j| : ℤ) : ℝ) := by exact_mod_cast this
      simpa using hcast
    have hcoord : (2 : ℝ)⁻¹ ^ i ≤ |(center i q - center i q').2 j| := by
      change (2 : ℝ)⁻¹ ^ i ≤ |((q.2 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i -
        ((q'.2 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i|
      have : ((q.2 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i - ((q'.2 j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i =
          ((q.2 j : ℝ) - (q'.2 j : ℝ)) * (2 : ℝ)⁻¹ ^ i := by ring
      rw [this, abs_mul, abs_of_nonneg hh]
      nlinarith
    calc (2 : ℝ)⁻¹ ^ i ≤ ‖(center i q - center i q').2 j‖ := by rwa [Real.norm_eq_abs]
      _ ≤ ‖(center i q - center i q').2‖ := PiLp.norm_apply_le _ j
      _ ≤ ‖center i q - center i q'‖ := norm_snd_le _

private def cellBound (i M : ℕ) : Finset (Ix 3 2) :=
  Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-((M : ℤ) * (2 : ℤ) ^ i)) ((M : ℤ) * (2 : ℤ) ^ i)) ×ˢ
  Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Icc (-((M : ℤ) * (2 : ℤ) ^ i)) ((M : ℤ) * (2 : ℤ) ^ i))

private lemma cell_mem_cellBound {i M : ℕ} {z : Z 3 2} {M_K : ℝ} (hMK : M_K ≤ M)
    (hz : ‖z‖ ≤ M_K) : cell i z ∈ cellBound i M := by
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ i := by positivity
  simp only [cellBound, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro j
    have hj : |z.1 j| ≤ M := by
      have h1 : |z.1 j| ≤ ‖z.1‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le z.1 j
      exact h1.trans ((norm_fst_le z).trans (hz.trans hMK))
    have hlo : -((M : ℝ) * (2 : ℝ) ^ i) ≤ (2 : ℝ) ^ i * z.1 j := by
      have := (abs_le.mp hj).1; nlinarith
    have hhi : (2 : ℝ) ^ i * z.1 j ≤ (M : ℝ) * (2 : ℝ) ^ i := by
      have := (abs_le.mp hj).2; nlinarith
    constructor
    · exact Int.le_floor.mpr (by exact_mod_cast hlo)
    · exact Int.floor_le_iff.mpr (by
        have : ((M : ℤ) * (2 : ℤ) ^ i : ℝ) = (M : ℝ) * (2 : ℝ) ^ i := by push_cast; ring
        push_cast; linarith)
  · intro j
    have hj : |z.2 j| ≤ M := by
      have h1 : |z.2 j| ≤ ‖z.2‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le z.2 j
      exact h1.trans ((norm_snd_le z).trans (hz.trans hMK))
    have hlo : -((M : ℝ) * (2 : ℝ) ^ i) ≤ (2 : ℝ) ^ i * z.2 j := by
      have := (abs_le.mp hj).1; nlinarith
    have hhi : (2 : ℝ) ^ i * z.2 j ≤ (M : ℝ) * (2 : ℝ) ^ i := by
      have := (abs_le.mp hj).2; nlinarith
    constructor
    · exact Int.le_floor.mpr (by exact_mod_cast hlo)
    · exact Int.floor_le_iff.mpr (by
        have : ((M : ℤ) * (2 : ℤ) ^ i : ℝ) = (M : ℝ) * (2 : ℝ) ^ i := by push_cast; ring
        push_cast; linarith)

private lemma card_cellBound_le (i M : ℕ) (hM : 1 ≤ M) :
    ((cellBound i M).card : ℝ) ≤ (3 * (M : ℝ)) ^ 5 * (2 : ℝ) ^ ((i : ℝ) * 5) := by
  set N : ℤ := (M : ℤ) * (2 : ℤ) ^ i
  have hN1 : (1 : ℤ) ≤ N := by
    have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
    have h21 : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
    nlinarith
  have hIcc : ((Finset.Icc (-N) N).card : ℝ) ≤ 3 * (M : ℝ) * (2 : ℝ) ^ i := by
    rw [Int.card_Icc]
    have hnn : (0 : ℤ) ≤ N + 1 - (-N) := by omega
    have hcast : ((N + 1 - (-N)).toNat : ℝ) = (2 * N + 1 : ℤ) := by
      have : ((N + 1 - (-N)).toNat : ℤ) = 2 * N + 1 := by omega
      exact_mod_cast this
    rw [hcast]
    have hNR : (N : ℝ) = (M : ℝ) * (2 : ℝ) ^ i := by simp [N]
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    push_cast
    linarith
  have hcard : (cellBound i M).card = (Finset.Icc (-N) N).card ^ 5 := by
    simp only [cellBound, N, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  rw [hcard]
  push_cast
  calc ((Finset.Icc (-N) N).card : ℝ) ^ 5
      ≤ (3 * (M : ℝ) * (2 : ℝ) ^ i) ^ 5 := by gcongr
    _ = (3 * (M : ℝ)) ^ 5 * ((2 : ℝ) ^ i) ^ 5 := by ring
    _ = (3 * (M : ℝ)) ^ 5 * (2 : ℝ) ^ ((i : ℝ) * 5) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ i) 5, ← Real.rpow_natCast (2 : ℝ) i,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num

private lemma norm_center_le_of_mem_cellBound {i M : ℕ} {q : Ix 3 2} (hq : q ∈ cellBound i M) :
    ‖center i q‖ ≤ 2 * ((M : ℝ) + 1) := by
  simp only [cellBound, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hq
  have h2inv_le : (2 : ℝ)⁻¹ ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2inv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
  have hmul : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i = 1 := by rw [← mul_pow]; norm_num
  have hcoord : ∀ a : ℤ, -((M : ℤ) * (2 : ℤ) ^ i) ≤ a → a ≤ (M : ℤ) * (2 : ℤ) ^ i →
      |((a : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i| ≤ (M : ℝ) + 1 := by
    intro a hlo hhi
    have hloR : -((M : ℝ) * (2 : ℝ) ^ i) ≤ (a : ℝ) := by exact_mod_cast hlo
    have hhiR : (a : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ i := by exact_mod_cast hhi
    rw [abs_le]
    constructor
    · calc -((M : ℝ) + 1) ≤ -(M : ℝ) - (1 / 2) * (2 : ℝ)⁻¹ ^ i := by linarith
        _ = (-((M : ℝ) * (2 : ℝ) ^ i) - 1 / 2) * (2 : ℝ)⁻¹ ^ i := by
            calc -(M : ℝ) - (1 / 2) * (2 : ℝ)⁻¹ ^ i
                = -(M : ℝ) * ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) - (1 / 2) * (2 : ℝ)⁻¹ ^ i := by
                  rw [hmul, mul_one]
              _ = (-((M : ℝ) * (2 : ℝ) ^ i) - 1 / 2) * (2 : ℝ)⁻¹ ^ i := by ring
        _ ≤ ((a : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i := by nlinarith
    · calc ((a : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ i
          ≤ ((M : ℝ) * (2 : ℝ) ^ i + 1 / 2) * (2 : ℝ)⁻¹ ^ i := by nlinarith
        _ = (M : ℝ) * ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) + (1 / 2) * (2 : ℝ)⁻¹ ^ i := by ring
        _ = (M : ℝ) + (1 / 2) * (2 : ℝ)⁻¹ ^ i := by rw [hmul, mul_one]
        _ ≤ (M : ℝ) + 1 := by linarith
  rw [Prod.norm_def, max_le_iff]
  constructor
  · have hle := norm_le_of_coord_le (center i q).1 (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1)
      (fun j ↦ hcoord (q.1 j) (hq.1 j).1 (hq.1 j).2)
    simp only [Nat.cast_ofNat] at hle
    have hsq : √(3 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  · have hle := norm_le_of_coord_le (center i q).2 (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1)
      (fun j ↦ hcoord (q.2 j) (hq.2 j).1 (hq.2 j).2)
    simp only [Nat.cast_ofNat] at hle
    have hsq : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) M]

private lemma box_eq_pi (k m : ℕ) (b : ℝ) :
    box k m b = Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-b) b)) := by
  ext A
  change (∀ i j, |A i j| ≤ b) ↔ ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, A i j ∈ Set.Icc (-b) b
  simp [abs_le]

private lemma isCompact_box (k m : ℕ) (b : ℝ) : IsCompact (box k m b) := by
  rw [box_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma measurableSet_box (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) :=
  (isCompact_box k m b).isClosed.measurableSet

private lemma volume_box_lt_top (k m : ℕ) (b : ℝ) :
    (volume : Measure (Mat k m)) (box k m b) < ⊤ := by
  have hcomp : IsCompact (Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-b) b))) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hlt : (volume : Measure (Fin m → Fin k → ℝ))
      (Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-b) b))) < ⊤ :=
    hcomp.measure_lt_top
  rw [box_eq_pi]
  exact hlt

private lemma isClosed_wbox (l : ℕ) : IsClosed (wbox l) := by
  have heq : wbox l = ⋂ j : Fin l, {w : E l | |w j| ≤ 1} := by
    ext w; simp [wbox]
  rw [heq]
  exact isClosed_iInter fun j ↦
    isClosed_le (continuous_abs.comp (EuclideanSpace.proj j).continuous) continuous_const

private lemma measurableSet_wbox (l : ℕ) : MeasurableSet (wbox l) :=
  (isClosed_wbox l).measurableSet

private lemma tailC_joinA {l m : ℕ} (w : E l) (v : E m) (B : Mat l m) :
    tailC (joinA w v B) = B := by
  ext i j
  simp [tailC, joinA]

private lemma joinA_slope_tailC {l m : ℕ} (A : Mat (l + 1) m) (w : E l) :
    joinA w (slope A w) (tailC A) = A := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [joinA, slope, tailC]
  · simp [joinA, tailC]

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_slope {l m : ℕ} :
    Continuous fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Continuous.add ?_ (continuous_finset_sum' _ fun j _ ↦ ?_)
  · exact (continuous_apply (0 : Fin (l + 1))).comp ((continuous_apply i).comp continuous_fst)
  · exact Continuous.mul
      ((continuous_apply j.succ).comp ((continuous_apply i).comp continuous_fst))
      ((EuclideanSpace.proj j).continuous.comp continuous_snd)

private lemma continuous_tailC {l m : ℕ} :
    Continuous (tailC (l := l) (m := m)) := by
  refine continuous_pi fun i ↦ continuous_pi fun c ↦ ?_
  exact (continuous_apply c.succ).comp (continuous_apply i)

private lemma quot_sub (w v : E 2) (x y : Z 3 2) :
    quot w v (x - y) = quot w v x - quot w v y := by
  ext i
  · change (x - y).1 i.succ - (x - y).1 0 * w i = (x.1 i.succ - x.1 0 * w i) - (y.1 i.succ - y.1 0 * w i)
    simp only [Prod.fst_sub, PiLp.sub_apply]
    ring
  · change (x - y).2 i - (x - y).1 0 * v i = (x.2 i - x.1 0 * v i) - (y.2 i - y.1 0 * v i)
    simp only [Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply]
    ring

private lemma quot_add (w v : E 2) (x y : Z 3 2) :
    quot w v (x + y) = quot w v x + quot w v y := by
  ext i
  · change (x + y).1 i.succ - (x + y).1 0 * w i = (x.1 i.succ - x.1 0 * w i) + (y.1 i.succ - y.1 0 * w i)
    simp only [Prod.fst_add, PiLp.add_apply]
    ring
  · change (x + y).2 i - (x + y).1 0 * v i = (x.2 i - x.1 0 * v i) + (y.2 i - y.1 0 * v i)
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]
    ring

private lemma norm_quot_le {A : Mat 3 2} (hA : A ∈ box 3 2 1) {w : E 2} (hw : w ∈ wbox 2)
    (u : Z 3 2) : ‖quot w (slope A w) u‖ ≤ 6 * ‖u‖ := by
  have hu0 : |u.1 0| ≤ ‖u‖ := by
    calc |u.1 0| = ‖u.1 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u.1‖ := PiLp.norm_apply_le u.1 0
      _ ≤ ‖u‖ := norm_fst_le u
  have hu_succ : ∀ j : Fin 2, |u.1 j.succ| ≤ ‖u‖ := fun j ↦ by
    calc |u.1 j.succ| = ‖u.1 j.succ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u.1‖ := PiLp.norm_apply_le u.1 j.succ
      _ ≤ ‖u‖ := norm_fst_le u
  have hv_coord : ∀ i : Fin 2, |(slope A w) i| ≤ 3 := by
    intro i
    change |A i 0 + ∑ j : Fin 2, A i j.succ * w j| ≤ 3
    calc |A i 0 + ∑ j : Fin 2, A i j.succ * w j|
        ≤ |A i 0| + |∑ j : Fin 2, A i j.succ * w j| := abs_add_le _ _
      _ ≤ 1 + ∑ j : Fin 2, |A i j.succ * w j| :=
          add_le_add (hA i 0) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ 1 + ∑ _j : Fin 2, (1 : ℝ) := by
          gcongr with j
          rw [abs_mul]
          have h1 := hA i j.succ
          have h2 := hw j
          have h10 := abs_nonneg (A i j.succ)
          have h20 := abs_nonneg (w j)
          nlinarith
      _ = 3 := by norm_num
  have hv_norm : ‖slope A w‖ ≤ 5 := by
    have hle := norm_le_of_coord_le (slope A w) (by norm_num : (0 : ℝ) ≤ 3) hv_coord
    simp only [Nat.cast_ofNat] at hle
    have hsq : √(2 : ℝ) * 3 ≤ 5 := by
      have : √(2 : ℝ) ≤ 5 / 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    linarith
  rw [Prod.norm_def, max_le_iff]
  constructor
  · have h1_coord : ∀ j : Fin 2, |(quot w (slope A w) u).1 j| ≤ 2 * ‖u‖ := by
      intro j
      change |u.1 j.succ - u.1 0 * w j| ≤ 2 * ‖u‖
      calc |u.1 j.succ - u.1 0 * w j|
          ≤ |u.1 j.succ| + |u.1 0 * w j| := abs_sub _ _
        _ = |u.1 j.succ| + |u.1 0| * |w j| := by rw [abs_mul]
        _ ≤ ‖u‖ + ‖u‖ * 1 := by
            have := hw j
            have := abs_nonneg (u.1 0)
            have := abs_nonneg (w j)
            nlinarith [hu_succ j, hu0]
        _ = 2 * ‖u‖ := by ring
    have hle := norm_le_of_coord_le (quot w (slope A w) u).1 (by positivity) h1_coord
    simp only [Nat.cast_ofNat] at hle
    have hsq : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [norm_nonneg u]
  · change ‖u.2 - u.1 0 • slope A w‖ ≤ 6 * ‖u‖
    calc ‖u.2 - u.1 0 • slope A w‖
        ≤ ‖u.2‖ + ‖u.1 0 • slope A w‖ := norm_sub_le _ _
      _ = ‖u.2‖ + |u.1 0| * ‖slope A w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖u‖ + ‖u‖ * 5 := by
          have := norm_snd_le u
          have := norm_nonneg (slope A w)
          nlinarith [hu0, hv_norm, abs_nonneg (u.1 0)]
      _ = 6 * ‖u‖ := by ring

/-! ### Measurability, finite measures, and fiber integrals -/

private lemma measurable_cell {k m : ℕ} (i : ℕ) : Measurable (cell (k := k) (m := m) i) := by
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_pi_iff]; intro j
    exact Int.measurable_floor.comp
      (measurable_const.mul ((EuclideanSpace.proj j).continuous.measurable.comp measurable_fst))
  · rw [measurable_pi_iff]; intro j
    exact Int.measurable_floor.comp
      (measurable_const.mul ((EuclideanSpace.proj j).continuous.measurable.comp measurable_snd))

private lemma measurableSet_cube {k m : ℕ} (i : ℕ) (q : Ix k m) :
    MeasurableSet (cube (k := k) (m := m) i q) :=
  (measurableSet_singleton q).preimage (measurable_cell i)

private lemma measurable_cm_measure {k m : ℕ} (i : ℕ) (μ : Measure (Z k m)) :
    Measurable fun z : Z k m ↦ cm i μ z :=
  (measurable_of_countable fun q : Ix k m ↦ μ.real (cube i q)).comp (measurable_cell i)

private lemma sigma_compl_K_eq_zero {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (A : Mat 3 2) : σ A Kᶜ = 0 := by
  obtain ⟨F, _, hFs, hF0⟩ := hσ.carrier A
  have hsub : Kᶜ ⊆ Fᶜ := compl_subset_compl.mpr (hFs.trans fun z hz ↦ hz.1)
  exact measure_mono_null hsub hF0

private lemma avg_compl_K_eq_zero {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ) :
    avg σ Kᶜ = 0 := by
  unfold avg
  rw [Measure.bind_apply hK.isClosed.measurableSet.compl σ.measurable.aemeasurable]
  simp [sigma_compl_K_eq_zero hσ]

private lemma isFiniteMeasure_sigma {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (A : Mat 3 2) : IsFiniteMeasure (σ A) :=
  ⟨lt_of_le_of_lt (hσ.mass_le A) ENNReal.one_lt_top⟩

private lemma isFiniteMeasure_avg {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ) :
    IsFiniteMeasure (avg σ) := by
  refine ⟨?_⟩
  unfold avg
  rw [Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
  calc ∫⁻ A in box 3 2 1, σ A univ
      ≤ ∫⁻ _ in box 3 2 1, (1 : ℝ≥0∞) := lintegral_mono fun A ↦ hσ.mass_le A
    _ = volume (box 3 2 1) := by simp
    _ < ⊤ := volume_box_lt_top 3 2 1

private lemma ofReal_real_sigma {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (A : Mat 3 2) (S : Set (Z 3 2)) : ENNReal.ofReal ((σ A).real S) = σ A S := by
  haveI := isFiniteMeasure_sigma hσ A
  exact ENNReal.ofReal_toReal (measure_ne_top (σ A) S)

private lemma integral_cube_eq_cm_avg {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i : ℕ) (q : Ix 3 2) :
    ∫ A : Mat 3 2, (σ A).real (cube i q) = (avg σ).real (cube i q) := by
  have hmeas : Measurable fun A : Mat 3 2 ↦ ((σ A) (cube i q)).toReal :=
    ENNReal.measurable_toReal.comp (ProbabilityTheory.Kernel.measurable_coe σ (measurableSet_cube i q))
  unfold Measure.real
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hmeas.aestronglyMeasurable]
  congr 1
  have h1 : ∀ A : Mat 3 2, ENNReal.ofReal ((σ A) (cube i q)).toReal = σ A (cube i q) :=
    fun A ↦ ofReal_real_sigma hσ A (cube i q)
  simp_rw [h1]
  unfold avg
  rw [Measure.bind_apply (measurableSet_cube i q) σ.measurable.aemeasurable,
    ← lintegral_indicator (measurableSet_box 3 2 1)]
  refine lintegral_congr fun A ↦ ?_
  by_cases hA : A ∈ box 3 2 1
  · simp [hA]
  · simp [hA, hσ.chart A hA]

private lemma fib1_cube_eq_cm {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i : ℕ) (q : Ix 3 2) (w v : E 2) :
    fib1 (fun A ↦ (σ A).real (cube i q)) w v = (lineFib.fib σ (w, v)).real (cube i q) := by
  unfold fib1 Measure.real; dsimp only
  have hcont : Continuous fun B : Mat 2 2 ↦ joinA w v B := lineFib_isFib.join_cont (w, v)
  have hmeas : Measurable fun B : Mat 2 2 ↦ ((σ (joinA w v B)) (cube i q)).toReal :=
    ENNReal.measurable_toReal.comp
      ((ProbabilityTheory.Kernel.measurable_coe σ (measurableSet_cube i q)).comp hcont.measurable)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hmeas.aestronglyMeasurable]
  congr 1
  have h1 : ∀ B : Mat 2 2, ENNReal.ofReal ((σ (joinA w v B)) (cube i q)).toReal =
      σ (joinA w v B) (cube i q) := fun B ↦ ofReal_real_sigma hσ (joinA w v B) (cube i q)
  simp_rw [h1]
  unfold Fib.fib
  exact (Measure.bind_apply (measurableSet_cube i q)
    (σ.measurable.comp hcont.measurable).aemeasurable).symm

private lemma fib2_cube_eq_cm {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i : ℕ) (q : Ix 3 2) (w v : E 2) (q' : E 1) (v' : E 2) :
    fib2 (fun A ↦ (σ A).real (cube i q)) w v q' v' =
      (flagFib.fib σ ((w, v), (q', v'))).real (cube i q) := by
  unfold fib2 Measure.real; dsimp only
  have hcont : Continuous fun c : Mat 1 2 ↦ joinA w v (joinA q' v' c) :=
    flagFib_isFib.join_cont ((w, v), (q', v'))
  have hmeas : Measurable fun c : Mat 1 2 ↦ ((σ (joinA w v (joinA q' v' c))) (cube i q)).toReal :=
    ENNReal.measurable_toReal.comp
      ((ProbabilityTheory.Kernel.measurable_coe σ (measurableSet_cube i q)).comp hcont.measurable)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hmeas.aestronglyMeasurable]
  congr 1
  have h1 : ∀ c : Mat 1 2, ENNReal.ofReal ((σ (joinA w v (joinA q' v' c))) (cube i q)).toReal =
      σ (joinA w v (joinA q' v' c)) (cube i q) :=
    fun c ↦ ofReal_real_sigma hσ (joinA w v (joinA q' v' c)) (cube i q)
  simp_rw [h1]
  unfold Fib.fib
  exact (Measure.bind_apply (measurableSet_cube i q)
    (σ.measurable.comp hcont.measurable).aemeasurable).symm

private lemma sum_real_cube_eq {k m : ℕ} (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (i : ℕ) (s : Finset (Z k m)) (hinj : Set.InjOn (cell i) (s : Set (Z k m))) :
    ∑ y ∈ s, μ.real (cube i (cell i y)) = μ.real (⋃ y ∈ s, cube i (cell i y)) := by
  have hdisj : (s : Set (Z k m)).PairwiseDisjoint (fun y ↦ cube i (cell i y)) := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have hEq : cell i y₁ = cell i y₂ := by
      have h1 : cell i z = cell i y₁ := hz₁
      have h2 : cell i z = cell i y₂ := hz₂
      exact h1.symm.trans h2
    exact hne (hinj hy₁ hy₂ hEq)
  unfold Measure.real
  rw [measure_biUnion_finset hdisj (fun y _ ↦ measurableSet_cube i _),
    ENNReal.toReal_sum (fun y _ ↦ measure_ne_top μ _)]

private lemma measurable_ennreal_tsum {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ ∑' i, f i x) := by
  have heq : (fun x ↦ ∑' i, f i x) = fun x ↦ ⨆ s : Finset ι, ∑ i ∈ s, f i x := by
    funext x; exact ENNReal.tsum_eq_iSup_sum
  rw [heq]
  refine Measurable.iSup fun s ↦ ?_
  classical
  induction s using Finset.induction_on with
  | empty => simpa using measurable_const
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a).add ih

private lemma measurable_out_closedBall {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ) (r : ℝ) :
    Measurable fun x : (E 2 × E 2) × Z 2 2 ↦
      (Prod.fst ⁻¹' lineFib.good).indicator
        (fun x : (E 2 × E 2) × Z 2 2 ↦ (lineFib.out σ x.1).real (Metric.closedBall x.2 r)) x := by
  classical
  let approx : ℕ → (E 2 × E 2) × Z 2 2 → ℝ := fun n x ↦
    ((Prod.fst ⁻¹' lineFib.good).indicator
      (fun x : (E 2 × E 2) × Z 2 2 ↦
        ∑' q : Ix 2 2,
          if dist (center n q) x.2 ≤ r + (2 : ℝ)⁻¹ ^ n then
            ENNReal.ofReal (cm n (lineFib.out σ x.1) (center n q))
          else 0) x).toReal
  have hmeas_approx : ∀ n, Measurable (approx n) := by
    intro n
    dsimp only [approx]
    refine ENNReal.measurable_toReal.comp ?_
    refine Measurable.indicator ?_ (lineFib_isFib.good_meas.preimage measurable_fst)
    refine measurable_ennreal_tsum fun q ↦ ?_
    change Measurable fun x : (E 2 × E 2) × Z 2 2 ↦
      if x ∈ {x : (E 2 × E 2) × Z 2 2 | dist (center n q) x.2 ≤ r + (2 : ℝ)⁻¹ ^ n} then _ else 0
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (isClosed_le (continuous_const.dist continuous_snd) continuous_const).measurableSet
    · exact ENNReal.measurable_ofReal.comp
        ((measurable_cm_out lineFib_isFib hσ.mass_le hσ.chart n).comp
          (measurable_fst.prodMk measurable_const))
  have hlim : ∀ x : (E 2 × E 2) × Z 2 2, Tendsto (fun n ↦ approx n x) atTop
      (𝓝 ((Prod.fst ⁻¹' lineFib.good).indicator
        (fun x : (E 2 × E 2) × Z 2 2 ↦ (lineFib.out σ x.1).real (Metric.closedBall x.2 r)) x)) := by
    intro ⟨θ, p⟩
    by_cases hθ : θ ∈ lineFib.good
    · have hmem : (θ, p) ∈ Prod.fst ⁻¹' lineFib.good := hθ
      simp only [approx, Set.indicator_of_mem hmem]
      set ω : Measure (Z 2 2) := lineFib.out σ θ
      have hω_fin : IsFiniteMeasure ω := by
        refine ⟨?_⟩
        unfold ω Fib.out
        have hq : Measurable (lineFib.quo θ) :=
          lineFib_isFib.quo_meas.comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ]
        exact lt_of_le_of_lt (fib_univ_le lineFib_isFib hσ.mass_le hσ.chart hθ).1 (by norm_num)
      have hSn : ∀ n,
          (∑' q : Ix 2 2, if dist (center n q) p ≤ r + (2 : ℝ)⁻¹ ^ n then
            ENNReal.ofReal (cm n ω (center n q)) else 0) =
          ω (⋃ q : Ix 2 2, if dist (center n q) p ≤ r + (2 : ℝ)⁻¹ ^ n then cube n q else ∅) := by
        intro n
        have hdisj : Pairwise (Function.onFun Disjoint fun q : Ix 2 2 ↦
            if dist (center n q) p ≤ r + (2 : ℝ)⁻¹ ^ n then cube n q else ∅) := by
          intro q₁ q₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro z hz₁ hz₂
          split_ifs at hz₁ hz₂ with h1 h2
          · have e1 : cell n z = q₁ := hz₁
            have e2 : cell n z = q₂ := hz₂
            exact hne (e1.symm.trans e2)
          · exact hz₂.elim
          · exact hz₁.elim
          · exact hz₁.elim
        have hms : ∀ q : Ix 2 2, MeasurableSet
            (if dist (center n q) p ≤ r + (2 : ℝ)⁻¹ ^ n then cube n q else ∅) := by
          intro q; split_ifs; exact measurableSet_cube n q; exact MeasurableSet.empty
        rw [measure_iUnion hdisj hms]
        congr 1; funext q
        split_ifs
        · unfold cm Measure.real
          rw [cell_center, ENNReal.ofReal_toReal (measure_ne_top ω _)]
        · simp
      have hlo : ∀ n, ω (Metric.closedBall p r) ≤
          ω (⋃ q : Ix 2 2, if dist (center n q) p ≤ r + (2 : ℝ)⁻¹ ^ n then cube n q else ∅) := by
        intro n
        refine measure_mono fun z hz ↦ ?_
        rw [Set.mem_iUnion]
        refine ⟨cell n z, ?_⟩
        have hdz : dist (center n (cell n z)) z ≤ (2 : ℝ)⁻¹ ^ n := by
          rw [dist_eq_norm, norm_sub_rev]
          exact norm_sub_center_le (by omega) (by omega) rfl
        have hdp : dist (center n (cell n z)) p ≤ r + (2 : ℝ)⁻¹ ^ n := by
          have := dist_triangle (center n (cell n z)) z p
          have hzr : dist z p ≤ r := hz
          linarith
        rw [if_pos hdp]
        rfl
      have hhi : ∀ n,
          ω (⋃ q : Ix 2 2, if dist (center n q) p ≤ r + (2 : ℝ)⁻¹ ^ n then cube n q else ∅) ≤
          ω (Metric.closedBall p (r + 2 * (2 : ℝ)⁻¹ ^ n)) := by
        intro n
        refine measure_mono fun z hz ↦ ?_
        rw [Set.mem_iUnion] at hz
        obtain ⟨q, hq⟩ := hz
        split_ifs at hq with hdp
        · rw [Metric.mem_closedBall]
          have hdz : dist z (center n q) ≤ (2 : ℝ)⁻¹ ^ n := by
            rw [dist_eq_norm]
            exact norm_sub_center_le (by omega) (by omega) hq
          linarith [dist_triangle z (center n q) p]
        · exact hq.elim
      have hinter : (⋂ n : ℕ, Metric.closedBall p (r + 2 * (2 : ℝ)⁻¹ ^ n)) = Metric.closedBall p r := by
        ext z
        simp only [Set.mem_iInter, Metric.mem_closedBall]
        constructor
        · intro h
          have ht : Tendsto (fun n : ℕ ↦ r + 2 * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 (r + 2 * 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.mul
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
          rw [mul_zero, add_zero] at ht
          exact ge_of_tendsto' ht h
        · intro hz n
          have : (0 : ℝ) ≤ 2 * (2 : ℝ)⁻¹ ^ n := by positivity
          linarith
      have hanti : Antitone (fun n : ℕ ↦ Metric.closedBall p (r + 2 * (2 : ℝ)⁻¹ ^ n)) := by
        intro a b hab
        refine Metric.closedBall_subset_closedBall ?_
        have : (2 : ℝ)⁻¹ ^ b ≤ (2 : ℝ)⁻¹ ^ a := pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
        linarith
      have ht_hi : Tendsto (fun n ↦ ω (Metric.closedBall p (r + 2 * (2 : ℝ)⁻¹ ^ n)))
          atTop (𝓝 (ω (Metric.closedBall p r))) := by
        rw [← hinter]
        exact tendsto_measure_iInter_atTop (fun n ↦ measurableSet_closedBall.nullMeasurableSet)
          hanti ⟨0, measure_ne_top ω _⟩
      have ht_mid : Tendsto (fun n ↦ ∑' q : Ix 2 2,
          if dist (center n q) p ≤ r + (2 : ℝ)⁻¹ ^ n then
            ENNReal.ofReal (cm n ω (center n q)) else 0) atTop (𝓝 (ω (Metric.closedBall p r))) := by
        simp_rw [hSn]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_hi hlo hhi
      exact (ENNReal.continuousAt_toReal (measure_ne_top ω _)).tendsto.comp ht_mid
    · have hnmem : (θ, p) ∉ Prod.fst ⁻¹' lineFib.good := hθ
      simp only [approx, Set.indicator_of_notMem hnmem, ENNReal.toReal_zero]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr hlim)

/-! ### Finite union bound and polynomial exception lemmas -/

private lemma prob_finset_exists {j l : ℕ} {Θ : Type} [MeasurableSpace Θ] {F : Fib j l Θ}
    (hF : IsFib F) {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : ∀ A, σ A univ ≤ 1)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (Ev : ι → Θ → Mat l 2 → Z 3 2 → Prop)
    (hEv : ∀ b ∈ s, MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | Ev b p.1.1 p.1.2 p.2}) :
    F.prob σ (fun θ B z ↦ ∃ b ∈ s, Ev b θ B z) ≤ ∑ b ∈ s, F.prob σ (Ev b) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold Fib.prob
    simp
  | @insert a t ha ih =>
    have heq : (fun θ B z ↦ ∃ b ∈ insert a t, Ev b θ B z) =
        (fun θ B z ↦ Ev a θ B z ∨ ∃ b ∈ t, Ev b θ B z) := by
      funext θ B z; exact propext (by simp [Finset.mem_insert])
    rw [heq, Finset.sum_insert ha]
    exact (prob_or hF hσ (hEv a (Finset.mem_insert_self a t))).trans
      (add_le_add le_rfl (ih fun b hb ↦ hEv b (Finset.mem_insert_of_mem hb)))

private lemma polyExc_E5 {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    {d b C₀ : ℝ} (hD : FiveData K σ d b C₀) {ε' : ℝ} (hε' : 0 < ε') :
    PolyExc fun i ↦ lineFib.prob σ fun _ _ z ↦ cm i (avg σ) z < (2 : ℝ) ^ (-(i : ℝ) * (5 + ε')) := by
  obtain ⟨M_K0, hMK0⟩ := hD.compact.isBounded.subset_closedBall 0
  set M_K : ℝ := max 0 M_K0
  set M : ℕ := Nat.ceil M_K + 1
  have hM1 : 1 ≤ M := by omega
  have hMK_le : M_K ≤ M := by
    have : M_K ≤ (Nat.ceil M_K : ℝ) := Nat.le_ceil M_K
    have : (Nat.ceil M_K : ℝ) ≤ M := by exact_mod_cast (by omega : Nat.ceil M_K ≤ M)
    linarith
  have hK_bd : ∀ z ∈ K, ‖z‖ ≤ M_K := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hMK0 hz)).trans (le_max_right 0 M_K0)
  obtain ⟨c_pt, _, hc_le, hc_eq⟩ := prob_point lineFib_isFib hD.test.chart
  haveI := isFiniteMeasure_avg hD.test
  refine ⟨ε', 8 * (3 * (M : ℝ)) ^ 5, hε', fun i ↦ ?_⟩
  dsimp only
  set S : Set (Z 3 2) := {z | cm i (avg σ) z < (2 : ℝ) ^ (-(i : ℝ) * (5 + ε'))}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt (measurable_cm_measure i (avg σ)) measurable_const
  change lineFib.prob σ (fun _ _ z ↦ z ∈ S) ≤ _
  rw [hc_eq S hS_meas]
  have havg_SK : avg σ S ≤ avg σ (S ∩ K) := by
    have hsub : S ⊆ (S ∩ K) ∪ Kᶜ := fun z hz ↦ by
      by_cases h : z ∈ K
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr h
    calc avg σ S ≤ avg σ ((S ∩ K) ∪ Kᶜ) := measure_mono hsub
      _ ≤ avg σ (S ∩ K) + avg σ Kᶜ := measure_union_le _ _
      _ = avg σ (S ∩ K) := by rw [avg_compl_K_eq_zero hD.compact hD.test, add_zero]
  have hcov : S ∩ K ⊆ ⋃ q ∈ cellBound i M, (cube i q ∩ S) := by
    intro z ⟨hzS, hzK⟩
    exact Set.mem_biUnion (cell_mem_cellBound hMK_le (hK_bd z hzK)) ⟨rfl, hzS⟩
  have havg_le : avg σ (S ∩ K) ≤
      ((cellBound i M).card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (5 + ε'))) := by
    calc avg σ (S ∩ K)
        ≤ avg σ (⋃ q ∈ cellBound i M, (cube i q ∩ S)) := measure_mono hcov
      _ ≤ ∑ q ∈ cellBound i M, avg σ (cube i q ∩ S) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ cellBound i M, ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (5 + ε'))) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          by_cases hne : (cube i q ∩ S).Nonempty
          · obtain ⟨z, hzQ, hzS⟩ := hne
            have hcell : cell i z = q := hzQ
            calc avg σ (cube i q ∩ S)
                ≤ avg σ (cube i q) := measure_mono Set.inter_subset_left
              _ = ENNReal.ofReal ((avg σ).real (cube i q)) :=
                  (ENNReal.ofReal_toReal (measure_ne_top (avg σ) _)).symm
              _ = ENNReal.ofReal (cm i (avg σ) z) := by rw [cm, hcell]
              _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (5 + ε'))) :=
                  ENNReal.ofReal_le_ofReal (le_of_lt hzS)
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
            exact zero_le
      _ = ((cellBound i M).card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (5 + ε'))) := by
          simp
  have hcardR : ((cellBound i M).card : ℝ≥0∞) ≤
      ENNReal.ofReal ((3 * (M : ℝ)) ^ 5 * (2 : ℝ) ^ ((i : ℝ) * 5)) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (card_cellBound_le i M hM1)
  calc c_pt * avg σ S
      ≤ 8 * avg σ (S ∩ K) := mul_le_mul' hc_le havg_SK
    _ ≤ ENNReal.ofReal 8 * (ENNReal.ofReal ((3 * (M : ℝ)) ^ 5 * (2 : ℝ) ^ ((i : ℝ) * 5)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (5 + ε')))) := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
        exact mul_le_mul' le_rfl (havg_le.trans (mul_le_mul' hcardR le_rfl))
    _ = ENNReal.ofReal (8 * (3 * (M : ℝ)) ^ 5 * (2 : ℝ) ^ (-(i : ℝ) * ε')) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        have hexp : (2 : ℝ) ^ ((i : ℝ) * 5) * (2 : ℝ) ^ (-(i : ℝ) * (5 + ε')) =
            (2 : ℝ) ^ (-(i : ℝ) * ε') := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring_nf
        calc 8 * ((3 * (M : ℝ)) ^ 5 * (2 : ℝ) ^ ((i : ℝ) * 5) * (2 : ℝ) ^ (-(i : ℝ) * (5 + ε')))
            = 8 * (3 * (M : ℝ)) ^ 5 * ((2 : ℝ) ^ ((i : ℝ) * 5) * (2 : ℝ) ^ (-(i : ℝ) * (5 + ε'))) := by ring
          _ = 8 * (3 * (M : ℝ)) ^ 5 * (2 : ℝ) ^ (-(i : ℝ) * ε') := by rw [hexp]

private lemma polyExc_E6 {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    {d b C₀ : ℝ} (hD : FiveData K σ d b C₀) (R₁ : ℝ) {ε' : ℝ} (hε' : 0 < ε') :
    PolyExc fun i ↦ lineFib.prob σ fun θ _ z ↦
      θ ∈ lineFib.good ∧ (2 : ℝ) ^ ((i : ℝ) * ε') * cm i (lineFib.out σ θ) (lineFib.quo θ z) <
        (lineFib.out σ θ).real (Metric.closedBall (lineFib.quo θ z) (R₁ * (2 : ℝ)⁻¹ ^ i)) := by
  obtain ⟨C_br, hC_br0, hbr⟩ := ball_ratio 2 2 R₁
  set V_box : ℝ := ((volume : Measure (Mat 1 4)) (box 1 4 4)).toReal
  have hV_lt : (volume : Measure (Mat 1 4)) (box 1 4 4) < ⊤ := volume_box_lt_top 1 4 4
  have hV_eq : ENNReal.ofReal V_box = (volume : Measure (Mat 1 4)) (box 1 4 4) :=
    ENNReal.ofReal_toReal (ne_of_lt hV_lt)
  refine ⟨ε', C_br * 16 * 8 * V_box, hε', fun i ↦ ?_⟩
  dsimp only
  set r : ℝ := R₁ * (2 : ℝ)⁻¹ ^ i
  let Ev : (E 2 × E 2) → Z 3 2 → Prop := fun θ z ↦
    θ ∈ lineFib.good ∧ (2 : ℝ) ^ ((i : ℝ) * ε') * cm i (lineFib.out σ θ) (lineFib.quo θ z) <
      (lineFib.out σ θ).real (Metric.closedBall (lineFib.quo θ z) r)
  have hEv_meas : MeasurableSet {p : (E 2 × E 2) × Z 3 2 | Ev p.1 p.2} := by
    have h1 : MeasurableSet {p : (E 2 × E 2) × Z 3 2 | p.1 ∈ lineFib.good} :=
      lineFib_isFib.good_meas.preimage measurable_fst
    have h2 : Measurable fun p : (E 2 × E 2) × Z 3 2 ↦
        (2 : ℝ) ^ ((i : ℝ) * ε') * cm i (lineFib.out σ p.1) (lineFib.quo p.1 p.2) :=
      measurable_const.mul ((measurable_cm_out lineFib_isFib hD.test.mass_le hD.test.chart i).comp
        (measurable_fst.prodMk lineFib_isFib.quo_meas))
    have h3 : Measurable fun p : (E 2 × E 2) × Z 3 2 ↦
        (Prod.fst ⁻¹' lineFib.good).indicator
          (fun x : (E 2 × E 2) × Z 2 2 ↦ (lineFib.out σ x.1).real (Metric.closedBall x.2 r))
          (p.1, lineFib.quo p.1 p.2) :=
      (measurable_out_closedBall hD.test r).comp (measurable_fst.prodMk lineFib_isFib.quo_meas)
    have heq : {p : (E 2 × E 2) × Z 3 2 | Ev p.1 p.2} =
        {p | p.1 ∈ lineFib.good} ∩
          {p | (2 : ℝ) ^ ((i : ℝ) * ε') * cm i (lineFib.out σ p.1) (lineFib.quo p.1 p.2) <
            (Prod.fst ⁻¹' lineFib.good).indicator
              (fun x : (E 2 × E 2) × Z 2 2 ↦ (lineFib.out σ x.1).real (Metric.closedBall x.2 r))
              (p.1, lineFib.quo p.1 p.2)} := by
      ext p; simp only [Ev, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro ⟨hg, hlt⟩
        exact ⟨hg, by rwa [Set.indicator_of_mem (show (p.1, lineFib.quo p.1 p.2) ∈ Prod.fst ⁻¹' lineFib.good from hg)]⟩
      · intro ⟨hg, hlt⟩
        exact ⟨hg, by rwa [Set.indicator_of_mem (show (p.1, lineFib.quo p.1 p.2) ∈ Prod.fst ⁻¹' lineFib.good from hg)] at hlt⟩
    rw [heq]
    exact h1.inter (measurableSet_lt h2 h3)
  change lineFib.prob σ (fun θ _ z ↦ Ev θ z) ≤ _
  rw [prob_eq_fib lineFib_isFib hD.test.mass_le hEv_meas]
  have hpt : ∀ θ : E 2 × E 2,
      lineFib.fib σ θ {z | Ev θ z} ≤
        ENNReal.ofReal (C_br * 16 * (2 : ℝ) ^ (-(i : ℝ) * ε')) *
          (box 1 4 4).indicator 1 (lineFib.mat θ) := by
    intro θ
    by_cases hθ : θ ∈ lineFib.good
    · have hfu := fib_univ_le lineFib_isFib hD.test.mass_le hD.test.chart hθ
      by_cases hmat : lineFib.mat θ ∈ box 1 4 4
      · simp only [Set.indicator_of_mem hmat, Pi.one_apply, mul_one]
        set ω : Measure (Z 2 2) := lineFib.out σ θ
        have hquo : Measurable (lineFib.quo θ) :=
          lineFib_isFib.quo_meas.comp (measurable_const.prodMk measurable_id)
        have hω_fin : IsFiniteMeasure ω := by
          refine ⟨?_⟩
          unfold ω Fib.out
          rw [Measure.map_apply hquo MeasurableSet.univ, Set.preimage_univ]
          exact lt_of_le_of_lt hfu.1 (by norm_num)
        have hω_univ : ω.real univ ≤ 16 := by
          unfold Measure.real ω Fib.out
          rw [Measure.map_apply hquo MeasurableSet.univ, Set.preimage_univ]
          exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hfu.1)
        set S : Set (Z 2 2) := {p | (2 : ℝ) ^ ((i : ℝ) * ε') * cm i ω p < ω.real (Metric.closedBall p r)}
        set S₀ : Set (Z 2 2) := {p | cm i ω p = 0}
        set S₁ : Set (Z 2 2) := S \ S₀
        have hS_meas : MeasurableSet S := by
          have hm1 : Measurable fun p : Z 2 2 ↦ (2 : ℝ) ^ ((i : ℝ) * ε') * cm i ω p :=
            measurable_const.mul (measurable_cm_measure i ω)
          have hm2 : Measurable fun p : Z 2 2 ↦ ω.real (Metric.closedBall p r) := by
            have hcomp : Measurable fun p : Z 2 2 ↦
                (Prod.fst ⁻¹' lineFib.good).indicator
                  (fun x : (E 2 × E 2) × Z 2 2 ↦
                    (lineFib.out σ x.1).real (Metric.closedBall x.2 r)) (θ, p) :=
              (measurable_out_closedBall hD.test r).comp (measurable_const.prodMk measurable_id)
            have heq2 : (fun p : Z 2 2 ↦ ω.real (Metric.closedBall p r)) =
                (fun p : Z 2 2 ↦
                  (Prod.fst ⁻¹' lineFib.good).indicator
                    (fun x : (E 2 × E 2) × Z 2 2 ↦
                      (lineFib.out σ x.1).real (Metric.closedBall x.2 r)) (θ, p)) := by
              funext p
              rw [Set.indicator_of_mem (show (θ, p) ∈ Prod.fst ⁻¹' lineFib.good from hθ)]
            rwa [heq2]
          exact measurableSet_lt hm1 hm2
        have hS₀_meas : MeasurableSet S₀ :=
          (measurableSet_singleton (0 : ℝ)).preimage (measurable_cm_measure i ω)
        have hS₁_meas : MeasurableSet S₁ := hS_meas.diff hS₀_meas
        have hpre : {z | Ev θ z} = lineFib.quo θ ⁻¹' S := by
          ext z; simp [Ev, S, hθ, ω]
        have hfib_eq : lineFib.fib σ θ {z | Ev θ z} = ω S := by
          rw [hpre, ← Measure.map_apply hquo hS_meas]; rfl
        have hS₀_null : ω S₀ = 0 := by
          have hsub : S₀ ⊆ ⋃ q : {q : Ix 2 2 // ω (cube i q) = 0}, cube i q.1 := by
            intro p hp
            have h0 : ω (cube i (cell i p)) = 0 := by
              have htr : (ω (cube i (cell i p))).toReal = 0 := hp
              have h1 := ENNReal.ofReal_toReal (measure_ne_top ω (cube i (cell i p)))
              rw [htr, ENNReal.ofReal_zero] at h1
              exact h1.symm
            exact Set.mem_iUnion.mpr ⟨⟨cell i p, h0⟩, rfl⟩
          exact measure_mono_null hsub (measure_iUnion_null fun q ↦ q.2)
        have hωS_le : ω S ≤ ω S₁ := by
          calc ω S ≤ ω (S₁ ∪ S₀) := measure_mono (fun p hp ↦ by
                by_cases h0 : p ∈ S₀; exact Or.inr h0; exact Or.inl ⟨hp, h0⟩)
            _ ≤ ω S₁ + ω S₀ := measure_union_le _ _
            _ = ω S₁ := by rw [hS₀_null, add_zero]
        have hmarkov : ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * ε')) * ω S₁ ≤
            ENNReal.ofReal (C_br * ω.real univ) := by
          calc ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * ε')) * ω S₁
              = ∫⁻ p, S₁.indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * ε'))) p ∂ω := by
                rw [lintegral_indicator hS₁_meas, setLIntegral_const]
            _ ≤ ∫⁻ p, ENNReal.ofReal (ω.real (Metric.closedBall p r) / ω.real (cube i (cell i p))) ∂ω := by
                refine lintegral_mono fun p ↦ ?_
                by_cases hp : p ∈ S₁
                · rw [Set.indicator_of_mem hp]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hpos : 0 < cm i ω p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp.2)
                  exact (le_div_iff₀ hpos).mpr (le_of_lt hp.1)
                · rw [Set.indicator_of_notMem hp]; exact zero_le
            _ ≤ ENNReal.ofReal (C_br * ω.real univ) := hbr ω i
        have hneg_mul : ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε')) *
            ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * ε')) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
        rw [hfib_eq]
        calc ω S ≤ ω S₁ := hωS_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε')) *
                (ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * ε')) * ω S₁) := by
              rw [← mul_assoc, hneg_mul, one_mul]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε')) * ENNReal.ofReal (C_br * ω.real univ) :=
              mul_le_mul' le_rfl hmarkov
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε')) * ENNReal.ofReal (C_br * 16) := by
              refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
              exact mul_le_mul_of_nonneg_left hω_univ hC_br0
          _ = ENNReal.ofReal (C_br * 16 * (2 : ℝ) ^ (-(i : ℝ) * ε')) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      · rw [hfu.2 hmat]; simp
    · have hempty : {z | Ev θ z} = ∅ := by ext z; simp [Ev, hθ]
      rw [hempty, measure_empty]
      exact zero_le
  calc ∫⁻ θ, lineFib.fib σ θ {z | Ev θ z} ∂lineFib.dir
      ≤ ∫⁻ θ, ENNReal.ofReal (C_br * 16 * (2 : ℝ) ^ (-(i : ℝ) * ε')) *
          (box 1 4 4).indicator 1 (lineFib.mat θ) ∂lineFib.dir := lintegral_mono hpt
    _ = ENNReal.ofReal (C_br * 16 * (2 : ℝ) ^ (-(i : ℝ) * ε')) *
          ∫⁻ θ, (box 1 4 4).indicator 1 (lineFib.mat θ) ∂lineFib.dir :=
        lintegral_const_mul _ ((measurable_const.indicator (measurableSet_box 1 4 4)).comp
          lineFib_isFib.mat_meas)
    _ ≤ ENNReal.ofReal (C_br * 16 * (2 : ℝ) ^ (-(i : ℝ) * ε')) *
          (8 * ∫⁻ M, (box 1 4 4).indicator 1 M) :=
        mul_le_mul' le_rfl (lineFib_isFib.mat_le _ (measurable_const.indicator (measurableSet_box 1 4 4)))
    _ = ENNReal.ofReal (C_br * 16 * (2 : ℝ) ^ (-(i : ℝ) * ε')) *
          (ENNReal.ofReal 8 * ENNReal.ofReal V_box) := by
        rw [lintegral_indicator_one (measurableSet_box 1 4 4), ← hV_eq,
          show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
    _ = ENNReal.ofReal (C_br * 16 * 8 * V_box * (2 : ℝ) ^ (-(i : ℝ) * ε')) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma prob_null_good (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) :
    lineFib.prob σ (fun θ _ _ ↦ θ ∉ lineFib.good) = 0 := by
  unfold Fib.prob
  have h0 : ∀ᵐ θ ∂lineFib.dir, (∫⁻ B : Mat 2 2, σ (lineFib.join θ B) {z | θ ∉ lineFib.good}) = 0 := by
    filter_upwards [ae_iff.mpr lineFib_isFib.dir_good] with θ hθ
    have hθ' : θ ∈ lineFib.good := by simpa using hθ
    simp [hθ']
  exact lintegral_eq_zero_iff' (by exact (aemeasurable_const.congr (h0.mono fun θ h ↦ h.symm))) |>.mpr h0

private lemma prob_null_K {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    {s : ℝ} (hσ : TestFamily K s σ) :
    lineFib.prob σ (fun _ _ z ↦ z ∉ K) = 0 := by
  unfold Fib.prob
  have h1 : ∀ θ B, σ (lineFib.join θ B) {z | z ∉ K} = 0 := fun θ B ↦ sigma_compl_K_eq_zero hσ _
  simp [h1]

private lemma prob_null_box {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    {s : ℝ} (hσ : TestFamily K s σ) :
    lineFib.prob σ (fun θ B _ ↦ lineFib.join θ B ∉ box 3 2 1) = 0 := by
  unfold Fib.prob
  have h1 : ∀ θ B, σ (lineFib.join θ B) {z | lineFib.join θ B ∉ box 3 2 1} = 0 := by
    intro θ B
    by_cases h : lineFib.join θ B ∈ box 3 2 1
    · simp [h]
    · rw [hσ.chart _ h]; simp
  simp [h1]

/-! ### Integral transfers for `good_mass` and `exc` -/

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma good_mass_transfer {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i M : ℕ) {M_K : ℝ} (hMK : M_K ≤ M) (hK_bd : ∀ z ∈ K, ‖z‖ ≤ M_K)
    (X : Finset (Z 3 2)) (hX : X = (cellBound i M).image (center i))
    (f : Z 3 2 → Mat 3 2 → ℝ) (hf : ∀ x A, f x A = (σ A).real (cube i (cell i x)))
    (G : Z 3 2 → Set (Mat 3 2 × E 2)) (hG_meas : ∀ x ∈ X, MeasurableSet (G x))
    (GoodEv : (E 2 × E 2) → Mat 2 2 → Z 3 2 → Prop)
    (hGood_K : ∀ θ B z, GoodEv θ B z → z ∈ K)
    (hGood_G : ∀ θ B z, GoodEv θ B z → (joinA θ.1 θ.2 B, θ.1) ∈ G (center i (cell i z))) :
    lineFib.prob σ GoodEv ≤ ∑ x ∈ X, ∫⁻ A, ∫⁻ w,
      {p : Mat 3 2 × E 2 | p ∈ G x}.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w) := by
  let H : Z 3 2 → Mat 3 2 × E 2 → ℝ≥0∞ := fun x p ↦
    {p : Mat 3 2 × E 2 | p ∈ G x}.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) p
  have hH_meas : ∀ x ∈ X, Measurable (H x) := by
    intro x hx
    have hm : Measurable (f x) := by
      have hfun : f x = fun A ↦ (σ A).real (cube i (cell i x)) := funext (hf x)
      rw [hfun]
      exact ENNReal.measurable_toReal.comp
        (ProbabilityTheory.Kernel.measurable_coe σ (measurableSet_cube i _))
    exact (ENNReal.measurable_ofReal.comp (hm.comp measurable_fst)).indicator (hG_meas x hx)
  have hpt : ∀ θ : E 2 × E 2, ∀ B : Mat 2 2,
      σ (joinA θ.1 θ.2 B) {z | GoodEv θ B z} ≤ ∑ x ∈ X, H x (joinA θ.1 θ.2 B, θ.1) := by
    intro θ B
    have hcov : {z | GoodEv θ B z} ⊆ ⋃ x ∈ X, (cube i (cell i x) ∩ {z | GoodEv θ B z}) := by
      intro z hz
      have hcz : cell i z ∈ cellBound i M := cell_mem_cellBound hMK (hK_bd z (hGood_K θ B z hz))
      have hxX : center i (cell i z) ∈ X := by
        rw [hX]; exact Finset.mem_image_of_mem _ hcz
      refine Set.mem_biUnion hxX ⟨?_, hz⟩
      change cell i z = cell i (center i (cell i z))
      rw [cell_center]
    calc σ (joinA θ.1 θ.2 B) {z | GoodEv θ B z}
        ≤ σ (joinA θ.1 θ.2 B) (⋃ x ∈ X, (cube i (cell i x) ∩ {z | GoodEv θ B z})) :=
          measure_mono hcov
      _ ≤ ∑ x ∈ X, σ (joinA θ.1 θ.2 B) (cube i (cell i x) ∩ {z | GoodEv θ B z}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ x ∈ X, H x (joinA θ.1 θ.2 B, θ.1) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          by_cases hmem : (joinA θ.1 θ.2 B, θ.1) ∈ G x
          · simp only [H, Set.indicator_of_mem (show (joinA θ.1 θ.2 B, θ.1) ∈ {p | p ∈ G x} from hmem)]
            rw [hf, ofReal_real_sigma hσ]
            exact measure_mono Set.inter_subset_left
          · have hempty : cube i (cell i x) ∩ {z | GoodEv θ B z} = ∅ := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false,
                iff_false, not_and]
              intro hzQ hzG
              have hcell_eq : cell i z = cell i x := hzQ
              rw [hX] at hx
              obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
              have hx_eq : center i (cell i z) = center i q := by rw [hcell_eq, cell_center]
              have := hGood_G θ B z hzG
              rw [hx_eq] at this
              exact hmem this
            rw [hempty, measure_empty]
            exact zero_le
  have hjoin_meas : ∀ x ∈ X, Measurable fun p : (E 2 × E 2) × Mat 2 2 ↦
      H x (joinA p.1.1 p.1.2 p.2, p.1.1) := fun x hx ↦
    (hH_meas x hx).comp (measurable_joinA.prodMk (measurable_fst.comp measurable_fst))
  calc lineFib.prob σ GoodEv
      ≤ ∫⁻ θ, (∫⁻ B : Mat 2 2, ∑ x ∈ X, H x (joinA θ.1 θ.2 B, θ.1)) ∂lineFib.dir :=
        lintegral_mono fun θ ↦ lintegral_mono fun B ↦ hpt θ B
    _ = ∫⁻ θ, (∑ x ∈ X, ∫⁻ B : Mat 2 2, H x (joinA θ.1 θ.2 B, θ.1)) ∂lineFib.dir := by
        refine lintegral_congr fun θ ↦ lintegral_sum_finset X fun x hx ↦ ?_
        exact (hjoin_meas x hx).comp (measurable_const.prodMk measurable_id)
    _ = ∑ x ∈ X, ∫⁻ θ, (∫⁻ B : Mat 2 2, H x (joinA θ.1 θ.2 B, θ.1)) ∂lineFib.dir :=
        lintegral_sum_finset X fun x hx ↦ (hjoin_meas x hx).lintegral_prod_right
    _ = ∑ x ∈ X, ∫⁻ w in wbox 2, ∫⁻ v : E 2, ∫⁻ B : Mat 2 2, H x (joinA w v B, w) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact lintegral_prod _ (hjoin_meas x hx).lintegral_prod_right.aemeasurable
    _ = ∑ x ∈ X, ∫⁻ w in wbox 2, ∫⁻ A : Mat 3 2, H x (A, w) := by
        refine Finset.sum_congr rfl fun x hx ↦ lintegral_congr fun w ↦ ?_
        exact lintegral_joinA w (fun A ↦ H x (A, w))
          ((hH_meas x hx).comp (measurable_id.prodMk measurable_const))
    _ ≤ ∑ x ∈ X, ∫⁻ w : E 2, ∫⁻ A : Mat 3 2, H x (A, w) :=
        Finset.sum_le_sum fun x _ ↦ setLIntegral_le_lintegral (wbox 2) _
    _ = ∑ x ∈ X, ∫⁻ A : Mat 3 2, ∫⁻ w : E 2, H x (A, w) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact lintegral_lintegral_swap
          ((hH_meas x hx).comp (measurable_snd.prodMk measurable_fst)).aemeasurable

private lemma measurable_fib2_map {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i : ℕ) (x : Z 3 2) (fx : Mat 3 2 → ℝ) (hfx : ∀ A, fx A = (σ A).real (cube i (cell i x))) :
    Measurable fun p : Mat 3 2 × E 2 × E 1 ↦
      fib2 fx p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2) := by
  let φ : Mat 3 2 × E 2 × E 1 → ((E 2 × E 2) × (E 1 × E 2)) × Z 3 2 := fun p ↦
    (((p.2.1, slope p.1 p.2.1), (p.2.2, slope (tailC p.1) p.2.2)), x)
  have hφ : Measurable φ := by
    refine Measurable.prodMk ?_ measurable_const
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_fst.comp measurable_snd).prodMk
        (continuous_slope.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    · exact (measurable_snd.comp measurable_snd).prodMk
        (continuous_slope.measurable.comp
          ((continuous_tailC.measurable.comp measurable_fst).prodMk
            (measurable_snd.comp measurable_snd)))
  have hfib2_eq : (fun p : Mat 3 2 × E 2 × E 1 ↦
      fib2 fx p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)) =
      (fun q : ((E 2 × E 2) × (E 1 × E 2)) × Z 3 2 ↦ cm i (flagFib.fib σ q.1) q.2) ∘ φ := by
    funext p
    have hfun : fx = fun A ↦ (σ A).real (cube i (cell i x)) := funext hfx
    rw [Function.comp_apply, hfun, fib2_cube_eq_cm hσ]; rfl
  rw [hfib2_eq]
  exact (measurable_cm_fib flagFib_isFib hσ.mass_le hσ.chart i).comp hφ

private lemma lintegral_flag_eq (H : Mat 3 2 × E 2 × E 1 → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ A, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, H (A, w, q) =
      ∫⁻ θ, (∫⁻ c : Mat 1 2, H (flagFib.join θ c, θ.1.1, θ.2.1)) ∂flagFib.dir := by
  have h1 : ∫⁻ A, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, H (A, w, q) =
      ∫⁻ w in wbox 2, ∫⁻ A, ∫⁻ q in wbox 1, H (A, w, q) := by
    refine lintegral_lintegral_swap ?_
    have hm : Measurable fun p : (Mat 3 2 × E 2) × E 1 ↦ H (p.1.1, p.1.2, p.2) :=
      hH.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hm.lintegral_prod_right.aemeasurable
  have h2 : ∀ w : E 2, ∫⁻ A, ∫⁻ q in wbox 1, H (A, w, q) =
      ∫⁻ q in wbox 1, ∫⁻ A, H (A, w, q) := by
    intro w
    refine lintegral_lintegral_swap ?_
    exact (hH.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
  have h3 : ∀ (w : E 2) (q : E 1), ∫⁻ A, H (A, w, q) =
      ∫⁻ v : E 2, ∫⁻ v' : E 2, ∫⁻ c : Mat 1 2, H (joinA w v (joinA q v' c), w, q) := by
    intro w q
    rw [← lintegral_joinA w (fun A ↦ H (A, w, q))
      (hH.comp (measurable_id.prodMk measurable_const))]
    refine lintegral_congr fun v ↦ ?_
    exact (lintegral_joinA q (fun B ↦ H (joinA w v B, w, q))
      (hH.comp ((lineFib_isFib.join_cont (w, v)).measurable.prodMk measurable_const))).symm
  have h4 : ∀ w : E 2,
      ∫⁻ q in wbox 1, ∫⁻ v : E 2, ∫⁻ v' : E 2, ∫⁻ c : Mat 1 2,
        H (joinA w v (joinA q v' c), w, q) =
      ∫⁻ v : E 2, ∫⁻ q in wbox 1, ∫⁻ v' : E 2, ∫⁻ c : Mat 1 2,
        H (joinA w v (joinA q v' c), w, q) := by
    intro w
    refine lintegral_lintegral_swap ?_
    have hinner : Measurable fun p : ((E 1 × E 2) × E 2) × Mat 1 2 ↦
        joinA p.1.1.1 p.1.2 p.2 :=
      measurable_joinA.comp
        (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have houter : Measurable fun p : ((E 1 × E 2) × E 2) × Mat 1 2 ↦
        joinA w p.1.1.2 (joinA p.1.1.1 p.1.2 p.2) :=
      measurable_joinA.comp
        ((measurable_const.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
          hinner)
    have hm1 : Measurable fun p : ((E 1 × E 2) × E 2) × Mat 1 2 ↦
        H (joinA w p.1.1.2 (joinA p.1.1.1 p.1.2 p.2), w, p.1.1.1) :=
      hH.comp (houter.prodMk
        (measurable_const.prodMk (measurable_fst.comp (measurable_fst.comp measurable_fst))))
    exact hm1.lintegral_prod_right.lintegral_prod_right.aemeasurable
  have hjoin : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      H (flagFib.join p.1 p.2, p.1.1.1, p.1.2.1) :=
    hH.comp (flagFib_isFib.join_meas.prodMk
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  have h5 : ∫⁻ θ, (∫⁻ c : Mat 1 2, H (flagFib.join θ c, θ.1.1, θ.2.1)) ∂flagFib.dir =
      ∫⁻ w in wbox 2, ∫⁻ v : E 2, ∫⁻ q in wbox 1, ∫⁻ v' : E 2,
        ∫⁻ c : Mat 1 2, H (joinA w v (joinA q v' c), w, q) := by
    have hmF : Measurable fun θ : (E 2 × E 2) × (E 1 × E 2) ↦
        ∫⁻ c : Mat 1 2, H (flagFib.join θ c, θ.1.1, θ.2.1) :=
      hjoin.lintegral_prod_right
    change ∫⁻ θ, (∫⁻ c : Mat 1 2, H (flagFib.join θ c, θ.1.1, θ.2.1))
      ∂(((volume.restrict (wbox 2)).prod volume).prod ((volume.restrict (wbox 1)).prod volume)) = _
    rw [lintegral_prod _ hmF.aemeasurable]
    have hmOuter : Measurable fun p₁ : E 2 × E 2 ↦
        ∫⁻ p₂, (∫⁻ c : Mat 1 2, H (flagFib.join (p₁, p₂) c, p₁.1, p₂.1))
          ∂((volume.restrict (wbox 1)).prod volume) :=
      hmF.lintegral_prod_right
    rw [lintegral_prod _ hmOuter.aemeasurable]
    refine lintegral_congr fun w ↦ lintegral_congr fun v ↦ ?_
    exact lintegral_prod _ (hmF.comp (measurable_const.prodMk measurable_id)).aemeasurable
  calc ∫⁻ A, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, H (A, w, q)
      = ∫⁻ w in wbox 2, ∫⁻ A, ∫⁻ q in wbox 1, H (A, w, q) := h1
    _ = ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ A, H (A, w, q) := lintegral_congr h2
    _ = ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, ∫⁻ v : E 2, ∫⁻ v' : E 2, ∫⁻ c : Mat 1 2,
          H (joinA w v (joinA q v' c), w, q) :=
        lintegral_congr fun w ↦ lintegral_congr fun q ↦ h3 w q
    _ = ∫⁻ w in wbox 2, ∫⁻ v : E 2, ∫⁻ q in wbox 1, ∫⁻ v' : E 2, ∫⁻ c : Mat 1 2,
          H (joinA w v (joinA q v' c), w, q) := lintegral_congr h4
    _ = ∫⁻ θ, (∫⁻ c : Mat 1 2, H (flagFib.join θ c, θ.1.1, θ.2.1)) ∂flagFib.dir := h5.symm

private lemma exc_pointwise {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i : ℕ) (c₂ ε : ℝ) (X : Finset (Z 3 2)) (hinj : Set.InjOn (cell i) (X : Set (Z 3 2)))
    (f : Z 3 2 → Mat 3 2 → ℝ) (hf : ∀ x A, f x A = (σ A).real (cube i (cell i x)))
    (θ : (E 2 × E 2) × (E 1 × E 2)) (c : Mat 1 2) :
    ∑ x ∈ X,
      {p : Mat 3 2 × E 2 × E 1 | ((2 : ℝ)⁻¹ ^ i) ^ (c₂ - ε) <
        fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
        (fun p ↦ ENNReal.ofReal (f x p.1)) (flagFib.join θ c, θ.1.1, θ.2.1) ≤
      σ (flagFib.join θ c) {z | (2 : ℝ) ^ (-(i : ℝ) * (c₂ - ε)) < cm i (flagFib.fib σ θ) z} := by
  set A : Mat 3 2 := flagFib.join θ c
  set Ebad : Set (Z 3 2) := {z | (2 : ℝ) ^ (-(i : ℝ) * (c₂ - ε)) < cm i (flagFib.fib σ θ) z}
  have hE_meas : MeasurableSet Ebad :=
    measurableSet_lt measurable_const (measurable_cm_measure i (flagFib.fib σ θ))
  have hsl1 : slope A θ.1.1 = θ.1.2 := slope_joinA θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 c)
  have htc : tailC A = joinA θ.2.1 θ.2.2 c := tailC_joinA θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 c)
  have hsl2 : slope (tailC A) θ.2.1 = θ.2.2 := by rw [htc]; exact slope_joinA θ.2.1 θ.2.2 c
  have hterm : ∀ x ∈ X,
      {p : Mat 3 2 × E 2 × E 1 | ((2 : ℝ)⁻¹ ^ i) ^ (c₂ - ε) <
        fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
        (fun p ↦ ENNReal.ofReal (f x p.1)) (A, θ.1.1, θ.2.1) = σ A (cube i (cell i x) ∩ Ebad) := by
    intro x _
    let Sx : Set (Mat 3 2 × E 2 × E 1) :=
      {p | ((2 : ℝ)⁻¹ ^ i) ^ (c₂ - ε) <
        fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}
    have hfun : f x = fun M ↦ (σ M).real (cube i (cell i x)) := funext (hf x)
    have hfib2 : fib2 (f x) θ.1.1 (slope A θ.1.1) θ.2.1 (slope (tailC A) θ.2.1) =
        (flagFib.fib σ θ).real (cube i (cell i x)) := by
      rw [hsl1, hsl2, hfun, fib2_cube_eq_cm hσ]
    have hmem_iff : (A, θ.1.1, θ.2.1) ∈ Sx ↔
        (2 : ℝ) ^ (-(i : ℝ) * (c₂ - ε)) < (flagFib.fib σ θ).real (cube i (cell i x)) := by
      simp only [Sx, Set.mem_setOf_eq, hfib2, inv_two_pow_rpow]
    by_cases hcond : (2 : ℝ) ^ (-(i : ℝ) * (c₂ - ε)) < (flagFib.fib σ θ).real (cube i (cell i x))
    · have hmem : (A, θ.1.1, θ.2.1) ∈ Sx := hmem_iff.mpr hcond
      have hinter : cube i (cell i x) ∩ Ebad = cube i (cell i x) := by
        ext z; simp only [Set.mem_inter_iff, Ebad, Set.mem_setOf_eq, and_iff_left_iff_imp]
        intro hz
        have hcell : cell i z = cell i x := hz
        rwa [cm, hcell]
      change Sx.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, θ.1.1, θ.2.1) = _
      simp only [Set.indicator_of_mem hmem, hinter, hf, ofReal_real_sigma hσ]
    · have hmem : (A, θ.1.1, θ.2.1) ∉ Sx := fun h ↦ hcond (hmem_iff.mp h)
      have hinter : cube i (cell i x) ∩ Ebad = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Ebad, Set.mem_setOf_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hz hlt
        have hcell : cell i z = cell i x := hz
        rw [cm, hcell] at hlt
        exact hcond hlt
      change Sx.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, θ.1.1, θ.2.1) = _
      simp only [Set.indicator_of_notMem hmem, hinter, measure_empty]
  have hdisj : (X : Set (Z 3 2)).PairwiseDisjoint (fun x ↦ cube i (cell i x) ∩ Ebad) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have hEq : cell i x₁ = cell i x₂ := by
      have e1 : cell i z = cell i x₁ := hz₁.1
      have e2 : cell i z = cell i x₂ := hz₂.1
      exact e1.symm.trans e2
    exact hne (hinj hx₁ hx₂ hEq)
  calc ∑ x ∈ X,
        {p : Mat 3 2 × E 2 × E 1 | ((2 : ℝ)⁻¹ ^ i) ^ (c₂ - ε) <
          fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
          (fun p ↦ ENNReal.ofReal (f x p.1)) (A, θ.1.1, θ.2.1)
      = ∑ x ∈ X, σ A (cube i (cell i x) ∩ Ebad) := Finset.sum_congr rfl hterm
    _ = σ A (⋃ x ∈ X, (cube i (cell i x) ∩ Ebad)) :=
        (measure_biUnion_finset hdisj fun x _ ↦ (measurableSet_cube i _).inter hE_meas).symm
    _ ≤ σ A Ebad := measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)

private lemma sum_lintegral_flag_eq (X : Finset (Z 3 2)) (H : Z 3 2 → Mat 3 2 × E 2 × E 1 → ℝ≥0∞)
    (hH : ∀ x, Measurable (H x)) :
    ∑ x ∈ X, ∫⁻ A, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, H x (A, w, q) =
      ∫⁻ θ, (∫⁻ c : Mat 1 2, ∑ x ∈ X, H x (flagFib.join θ c, θ.1.1, θ.2.1)) ∂flagFib.dir := by
  have hjoin_meas : ∀ x, Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      H x (flagFib.join p.1 p.2, p.1.1.1, p.1.2.1) := fun x ↦
    (hH x).comp (flagFib_isFib.join_meas.prodMk
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  calc ∑ x ∈ X, ∫⁻ A, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1, H x (A, w, q)
      = ∑ x ∈ X, ∫⁻ θ, (∫⁻ c : Mat 1 2, H x (flagFib.join θ c, θ.1.1, θ.2.1)) ∂flagFib.dir :=
        Finset.sum_congr rfl fun x _ ↦ lintegral_flag_eq (H x) (hH x)
    _ = ∫⁻ θ, (∑ x ∈ X, ∫⁻ c : Mat 1 2, H x (flagFib.join θ c, θ.1.1, θ.2.1)) ∂flagFib.dir :=
        (lintegral_sum_finset X fun x _ ↦ (hjoin_meas x).lintegral_prod_right).symm
    _ = ∫⁻ θ, (∫⁻ c : Mat 1 2, ∑ x ∈ X, H x (flagFib.join θ c, θ.1.1, θ.2.1)) ∂flagFib.dir := by
        refine lintegral_congr fun θ ↦ (lintegral_sum_finset X fun x _ ↦ ?_).symm
        exact (hjoin_meas x).comp (measurable_const.prodMk measurable_id)

private lemma measurable_exc_indicator {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i : ℕ) (t : ℝ) (x : Z 3 2) (fx : Mat 3 2 → ℝ)
    (hfx : ∀ A, fx A = (σ A).real (cube i (cell i x))) :
    Measurable ({p : Mat 3 2 × E 2 × E 1 | t <
      fib2 fx p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
      (fun p ↦ ENNReal.ofReal (fx p.1))) := by
  have hS : MeasurableSet {p : Mat 3 2 × E 2 × E 1 | t <
      fib2 fx p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)} :=
    measurableSet_lt measurable_const (measurable_fib2_map hσ i x fx hfx)
  have hm : Measurable fx := by
    have hfun : fx = fun A ↦ (σ A).real (cube i (cell i x)) := funext hfx
    rw [hfun]
    exact ENNReal.measurable_toReal.comp
      (ProbabilityTheory.Kernel.measurable_coe σ (measurableSet_cube i _))
  exact (ENNReal.measurable_ofReal.comp (hm.comp measurable_fst)).indicator hS

private lemma exc_transfer {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i : ℕ) (c₂ ε : ℝ) (X : Finset (Z 3 2)) (hinj : Set.InjOn (cell i) (X : Set (Z 3 2)))
    (f : Z 3 2 → Mat 3 2 → ℝ) (hf : ∀ x A, f x A = (σ A).real (cube i (cell i x))) :
    ∑ x ∈ X, ∫⁻ A, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1,
      {p : Mat 3 2 × E 2 × E 1 | ((2 : ℝ)⁻¹ ^ i) ^ (c₂ - ε) <
        fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
        (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q) ≤
      flagFib.prob σ fun θ _ z ↦ (2 : ℝ) ^ (-(i : ℝ) * (c₂ - ε)) < cm i (flagFib.fib σ θ) z := by
  rw [sum_lintegral_flag_eq X
    (fun x ↦ {p : Mat 3 2 × E 2 × E 1 | ((2 : ℝ)⁻¹ ^ i) ^ (c₂ - ε) <
      fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
      (fun p ↦ ENNReal.ofReal (f x p.1)))
    (fun x ↦ measurable_exc_indicator hσ i _ x (f x) (hf x))]
  exact lintegral_mono fun θ ↦ lintegral_mono fun c ↦ exc_pointwise hσ i c₂ ε X hinj f hf θ c

/-! ### Selection helpers -/

private lemma cell_injOn_image_center (i : ℕ) (S : Finset (Ix 3 2)) :
    Set.InjOn (cell i) ((S.image (center i) : Finset (Z 3 2)) : Set (Z 3 2)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rw [Finset.mem_coe] at hx₁ hx₂
  obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hx₂
  rw [cell_center, cell_center] at heq
  rw [heq]

private lemma prob_le_of_union {j l : ℕ} {Θ : Type} [MeasurableSpace Θ] {F : Fib j l Θ}
    (hF : IsFib F) {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : ∀ A, σ A univ ≤ 1)
    {A B C : Θ → Mat l 2 → Z 3 2 → Prop}
    (hB : MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | B p.1.1 p.1.2 p.2})
    (hsub : ∀ θ B' z, A θ B' z → B θ B' z ∨ C θ B' z) :
    F.prob σ A ≤ F.prob σ B + F.prob σ C :=
  (prob_mono hsub).trans (prob_or hF hσ hB)

private lemma prob_strip_null {j l : ℕ} {Θ : Type} [MeasurableSpace Θ] {F : Fib j l Θ}
    (hF : IsFib F) {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : ∀ A, σ A univ ≤ 1)
    {A N C : Θ → Mat l 2 → Z 3 2 → Prop}
    (hN : MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | N p.1.1 p.1.2 p.2})
    (hN0 : F.prob σ N = 0)
    (hsub : ∀ θ B z, A θ B z → N θ B z ∨ C θ B z) :
    F.prob σ A ≤ F.prob σ C := by
  have := (prob_mono hsub).trans (prob_or hF hσ hN)
  rwa [hN0, zero_add] at this

private lemma cubeScale_of_test {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ)
    {i M : ℕ} (hi1 : 1 ≤ i) {R ε : ℝ} (hR10 : 10 ≤ R) (hRM : 2 * ((M : ℝ) + 1) ≤ R)
    (hi_ball : (2 : ℝ) ^ (3.492 : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) * ε)) :
    CubeScale ε R ((2 : ℝ)⁻¹ ^ i) ((cellBound i M).image (center i))
      (fun x A ↦ (σ A).real (cube i (cell i x))) := by
  set h : ℝ := (2 : ℝ)⁻¹ ^ i
  set X : Finset (Z 3 2) := (cellBound i M).image (center i)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hX_inj : Set.InjOn (cell i) (X : Set (Z 3 2)) := cell_injOn_image_center i (cellBound i M)
  exact {
    h_pos := hh_pos
    h_lt := hh_lt
    bounded := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact (norm_center_le_of_mem_cellBound hq).trans hRM
    separated := by
      intro x hx y hy hne
      obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hy
      have hqne : q₁ ≠ q₂ := fun heq ↦ hne (by rw [heq])
      have hge : h ≤ ‖center i q₁ - center i q₂‖ := norm_center_sub_center_ge (i := i) hqne
      have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [hh_pos]
    meas := fun x ↦ ENNReal.measurable_toReal.comp
      (ProbabilityTheory.Kernel.measurable_coe σ (measurableSet_cube i _))
    nonneg := fun _ _ ↦ ENNReal.toReal_nonneg
    chart := fun x A hA ↦ by simp [hσ.chart A hA]
    mass := by
      intro A
      haveI := isFiniteMeasure_sigma hσ A
      rw [sum_real_cube_eq (σ A) i X hX_inj]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
        ((measure_mono (subset_univ _)).trans (by simpa using hσ.mass_le A))
    ball_le := by
      intro x hx A ρ hρ_lo _
      haveI := isFiniteMeasure_sigma hσ A
      set S_ball : Finset (Z 3 2) := X.filter (fun y ↦ ‖x - y‖ ≤ ρ)
      have hsub : (⋃ y ∈ S_ball, cube i (cell i y)) ⊆ Metric.closedBall x (2 * ρ) := by
        refine Set.iUnion₂_subset fun y hy z hz ↦ ?_
        have hy_mem : y ∈ X ∧ ‖x - y‖ ≤ ρ := Finset.mem_filter.mp hy
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy_mem.1
        have hz_q : z ∈ cube i q := by simpa [cell_center] using hz
        have hzy : ‖z - center i q‖ ≤ h := norm_sub_center_le (by omega) (by omega) hz_q
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖z - x‖ = ‖(z - center i q) - (x - center i q)‖ := by abel_nf
          _ ≤ ‖z - center i q‖ + ‖x - center i q‖ := norm_sub_le _ _
          _ ≤ h + ρ := add_le_add hzy hy_mem.2
          _ ≤ 2 * ρ := by linarith
      have hinj_sub : Set.InjOn (cell i) (S_ball : Set (Z 3 2)) :=
        hX_inj.mono (fun y hy ↦ (Finset.mem_filter.mp hy).1)
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hh_pos hρ_lo
      have hfrost := hσ.frost A x (2 * ρ) (by positivity)
      calc (∑ y ∈ X with ‖x - y‖ ≤ ρ, (σ A).real (cube i (cell i y)))
          = (σ A).real (⋃ y ∈ S_ball, cube i (cell i y)) :=
            sum_real_cube_eq (σ A) i S_ball hinj_sub
        _ ≤ (σ A).real (Metric.closedBall x (2 * ρ)) :=
            ENNReal.toReal_mono (measure_ne_top (σ A) _) (measure_mono hsub)
        _ ≤ 1 * (2 * ρ) ^ (3.492 : ℝ) :=
            ENNReal.toReal_le_of_le_ofReal (by positivity) hfrost
        _ = (2 : ℝ) ^ (3.492 : ℝ) * ρ ^ (3.492 : ℝ) := by
            rw [one_mul, Real.mul_rpow (by norm_num) (le_of_lt hρ_pos)]
        _ ≤ h ^ (-ε) * ρ ^ (3.492 : ℝ) := by
            rw [inv_two_pow_rpow]
            have hexp : -(i : ℝ) * -ε = (i : ℝ) * ε := by ring
            rw [hexp]
            exact mul_le_mul_of_nonneg_right hi_ball (by positivity)
  }

private def lineG (a D C l ε R h : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
    (x : Z 3 2) : Set (Mat 3 2 × E 2) :=
  {p : Mat 3 2 × E 2 |
    p.2 ∈ wbox 2 ∧
    (h ^ (D + ε) ≤ ∫ A, f x A ∧ ∫ A, f x A ≤ h ^ (D - ε)) ∧
    h ^ (C + ε) ≤ fib1 (f x) p.2 (slope p.1 p.2) ∧
    (∑ y ∈ X with ‖quot p.2 (slope p.1 p.2) (y - x)‖ ≤ R * h,
      fib1 (f y) p.2 (slope p.1 p.2)) ≤ h ^ (a - ε) ∧
    h ^ (3.492 - l + ε) ≤
      ∑ y ∈ X with ‖quot p.2 (slope p.1 p.2) (y - x)‖ ≤ R * h, f y p.1}

private lemma measurable_fib1_map {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i : ℕ) (y : Z 3 2) :
    Measurable fun p : Mat 3 2 × E 2 ↦
      fib1 (fun A ↦ (σ A).real (cube i (cell i y))) p.2 (slope p.1 p.2) := by
  let φ : Mat 3 2 × E 2 → (E 2 × E 2) × Z 3 2 := fun p ↦ ((p.2, slope p.1 p.2), y)
  have hφ : Measurable φ :=
    (measurable_snd.prodMk continuous_slope.measurable).prodMk measurable_const
  have heq : (fun p : Mat 3 2 × E 2 ↦
        fib1 (fun A ↦ (σ A).real (cube i (cell i y))) p.2 (slope p.1 p.2)) =
      (fun q : (E 2 × E 2) × Z 3 2 ↦ cm i (lineFib.fib σ q.1) q.2) ∘ φ := by
    funext p
    rw [Function.comp_apply, fib1_cube_eq_cm hσ]; rfl
  rw [heq]
  exact (measurable_cm_fib lineFib_isFib hσ.mass_le hσ.chart i).comp hφ

private lemma measurableSet_lineG {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i : ℕ) (a D C l ε R h : ℝ) (X : Finset (Z 3 2)) (x : Z 3 2) :
    MeasurableSet (lineG a D C l ε R h X (fun y A ↦ (σ A).real (cube i (cell i y))) x) := by
  let f : Z 3 2 → Mat 3 2 → ℝ := fun y A ↦ (σ A).real (cube i (cell i y))
  have hf_meas : ∀ y, Measurable (f y) := fun y ↦
    ENNReal.measurable_toReal.comp
      (ProbabilityTheory.Kernel.measurable_coe σ (measurableSet_cube i _))
  have hm_wbox : MeasurableSet {p : Mat 3 2 × E 2 | p.2 ∈ wbox 2} :=
    (measurableSet_wbox 2).preimage measurable_snd
  have hm_cube : MeasurableSet {p : Mat 3 2 × E 2 | h ^ (D + ε) ≤ ∫ A, f x A ∧ ∫ A, f x A ≤ h ^ (D - ε)} :=
    MeasurableSet.const _
  have hm_quot_cond : ∀ y : Z 3 2, MeasurableSet
      {p : Mat 3 2 × E 2 | ‖quot p.2 (slope p.1 p.2) (y - x)‖ ≤ R * h} := by
    intro y
    have hm_q : Measurable fun p : Mat 3 2 × E 2 ↦ ‖quot p.2 (slope p.1 p.2) (y - x)‖ :=
      continuous_norm.measurable.comp
        (measurable_quot.comp
          ((measurable_snd.prodMk continuous_slope.measurable).prodMk measurable_const))
    exact measurableSet_le hm_q measurable_const
  have hm_gf : MeasurableSet {p : Mat 3 2 × E 2 | h ^ (C + ε) ≤ fib1 (f x) p.2 (slope p.1 p.2)} :=
    measurableSet_le measurable_const (measurable_fib1_map hσ i x)
  have hm_gb : MeasurableSet {p : Mat 3 2 × E 2 |
      (∑ y ∈ X with ‖quot p.2 (slope p.1 p.2) (y - x)‖ ≤ R * h,
        fib1 (f y) p.2 (slope p.1 p.2)) ≤ h ^ (a - ε)} := by
    simp_rw [Finset.sum_filter]
    refine measurableSet_le (Finset.measurable_sum X fun y _ ↦ ?_) measurable_const
    change Measurable fun p : Mat 3 2 × E 2 ↦
      if p ∈ {p : Mat 3 2 × E 2 | ‖quot p.2 (slope p.1 p.2) (y - x)‖ ≤ R * h} then
        fib1 (f y) p.2 (slope p.1 p.2)
      else 0
    exact Measurable.ite (hm_quot_cond y) (measurable_fib1_map hσ i y) measurable_const
  have hm_gt : MeasurableSet {p : Mat 3 2 × E 2 |
      h ^ (3.492 - l + ε) ≤
        ∑ y ∈ X with ‖quot p.2 (slope p.1 p.2) (y - x)‖ ≤ R * h, f y p.1} := by
    simp_rw [Finset.sum_filter]
    refine measurableSet_le measurable_const (Finset.measurable_sum X fun y _ ↦ ?_)
    change Measurable fun p : Mat 3 2 × E 2 ↦
      if p ∈ {p : Mat 3 2 × E 2 | ‖quot p.2 (slope p.1 p.2) (y - x)‖ ≤ R * h} then
        f y p.1
      else 0
    exact Measurable.ite (hm_quot_cond y) ((hf_meas y).comp measurable_fst) measurable_const
  exact hm_wbox.inter (hm_cube.inter (hm_gf.inter (hm_gb.inter hm_gt)))

private lemma good_base_bound {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    (i M : ℕ) (R R₁ a ε ε' : ℝ) (hε : 0 < ε) (hε' : ε' = ε / 10) (hR₁ : R₁ = R + 12)
    (θ : E 2 × E 2) (B : Mat 2 2) (z : Z 3 2)
    (hθ : θ ∈ lineFib.good) (hA_box : joinA θ.1 θ.2 B ∈ box 3 2 1)
    (hE3_neg : cm i (lineFib.out σ θ) (lineFib.quo θ z) ≤ (2 : ℝ) ^ (-(i : ℝ) * (a - ε')))
    (hE6_neg : (lineFib.out σ θ).real (Metric.closedBall (lineFib.quo θ z) (R₁ * (2 : ℝ)⁻¹ ^ i)) ≤
      (2 : ℝ) ^ ((i : ℝ) * ε') * cm i (lineFib.out σ θ) (lineFib.quo θ z)) :
    (∑ y ∈ (cellBound i M).image (center i) with
        ‖quot θ.1 (slope (joinA θ.1 θ.2 B) θ.1) (y - center i (cell i z))‖ ≤ R * (2 : ℝ)⁻¹ ^ i,
      fib1 (fun A ↦ (σ A).real (cube i (cell i y))) θ.1 (slope (joinA θ.1 θ.2 B) θ.1)) ≤
      ((2 : ℝ)⁻¹ ^ i) ^ (a - ε) := by
  set h : ℝ := (2 : ℝ)⁻¹ ^ i
  set X : Finset (Z 3 2) := (cellBound i M).image (center i)
  set x : Z 3 2 := center i (cell i z)
  set A : Mat 3 2 := joinA θ.1 θ.2 B
  have hsl : slope A θ.1 = θ.2 := slope_joinA θ.1 θ.2 B
  have hw_box : θ.1 ∈ wbox 2 := hθ
  have hX_inj : Set.InjOn (cell i) (X : Set (Z 3 2)) := cell_injOn_image_center i (cellBound i M)
  have hfib_fin : IsFiniteMeasure (lineFib.fib σ θ) :=
    ⟨lt_of_le_of_lt (fib_univ_le lineFib_isFib hσ.mass_le hσ.chart hθ).1 (by norm_num)⟩
  set S_base : Finset (Z 3 2) := X.filter (fun y ↦ ‖quot θ.1 (slope A θ.1) (y - x)‖ ≤ R * h)
  have hsub : (⋃ y ∈ S_base, cube i (cell i y)) ⊆
      (lineFib.quo θ) ⁻¹' (Metric.closedBall (lineFib.quo θ z) (R₁ * h)) := by
    refine Set.iUnion₂_subset fun y hy z' hz' ↦ ?_
    have hy_mem := Finset.mem_filter.mp hy
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy_mem.1
    have hz'_q : z' ∈ cube i q := by simpa [cell_center] using hz'
    have hz'y : ‖z' - center i q‖ ≤ h := norm_sub_center_le (by omega) (by omega) hz'_q
    have hxz : ‖x - z‖ ≤ h := by
      rw [norm_sub_rev]; exact norm_sub_center_le (by omega) (by omega) rfl
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    change ‖quot θ.1 θ.2 z' - quot θ.1 θ.2 z‖ ≤ R₁ * h
    rw [← hsl, ← quot_sub]
    have hdecomp : z' - z = (z' - center i q) + (center i q - x) + (x - z) := by abel
    rw [hdecomp, quot_add, quot_add]
    have h1 := norm_quot_le hA_box hw_box (z' - center i q)
    have h2 : ‖quot θ.1 (slope A θ.1) (center i q - x)‖ ≤ R * h := hy_mem.2
    have h3 := norm_quot_le hA_box hw_box (x - z)
    calc ‖quot θ.1 (slope A θ.1) (z' - center i q) +
            quot θ.1 (slope A θ.1) (center i q - x) +
            quot θ.1 (slope A θ.1) (x - z)‖
        ≤ ‖quot θ.1 (slope A θ.1) (z' - center i q) +
            quot θ.1 (slope A θ.1) (center i q - x)‖ +
            ‖quot θ.1 (slope A θ.1) (x - z)‖ := norm_add_le _ _
      _ ≤ ‖quot θ.1 (slope A θ.1) (z' - center i q)‖ +
            ‖quot θ.1 (slope A θ.1) (center i q - x)‖ +
            ‖quot θ.1 (slope A θ.1) (x - z)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 6 * h + R * h + 6 * h := by nlinarith
      _ = R₁ * h := by rw [hR₁]; ring
  have hinj_sub : Set.InjOn (cell i) (S_base : Set (Z 3 2)) :=
    hX_inj.mono (fun y hy ↦ (Finset.mem_filter.mp hy).1)
  have hquo_meas : Measurable (lineFib.quo θ) :=
    lineFib_isFib.quo_meas.comp (measurable_const.prodMk measurable_id)
  calc (∑ y ∈ S_base, fib1 (fun M ↦ (σ M).real (cube i (cell i y))) θ.1 (slope A θ.1))
      = ∑ y ∈ S_base, (lineFib.fib σ θ).real (cube i (cell i y)) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hsl]; exact fib1_cube_eq_cm hσ i (cell i y) θ.1 θ.2
    _ = (lineFib.fib σ θ).real (⋃ y ∈ S_base, cube i (cell i y)) :=
        sum_real_cube_eq (lineFib.fib σ θ) i S_base hinj_sub
    _ ≤ (lineFib.fib σ θ).real ((lineFib.quo θ) ⁻¹' (Metric.closedBall (lineFib.quo θ z) (R₁ * h))) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = (lineFib.out σ θ).real (Metric.closedBall (lineFib.quo θ z) (R₁ * h)) := by
        unfold Measure.real Fib.out
        rw [Measure.map_apply hquo_meas measurableSet_closedBall]
    _ ≤ (2 : ℝ) ^ ((i : ℝ) * ε') * cm i (lineFib.out σ θ) (lineFib.quo θ z) := hE6_neg
    _ ≤ (2 : ℝ) ^ ((i : ℝ) * ε') * (2 : ℝ) ^ (-(i : ℝ) * (a - ε')) :=
        mul_le_mul_of_nonneg_left hE3_neg (by positivity)
    _ = (2 : ℝ) ^ (-(i : ℝ) * (a - 2 * ε')) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
    _ ≤ h ^ (a - ε) := by
        rw [inv_two_pow_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by subst hε'; nlinarith [Nat.cast_nonneg (α := ℝ) i])

private lemma good_tube_bound {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ)
    {i M : ℕ} (hi1 : 1 ≤ i) {M_K : ℝ} (hMK : M_K ≤ M) (hK_bd : ∀ z ∈ K, ‖z‖ ≤ M_K)
    {R l ε : ℝ} (hR100 : 100 ≤ R) (hε : 0 < ε)
    (θ : E 2 × E 2) (B : Mat 2 2) (z : Z 3 2)
    (hθ : θ ∈ lineFib.good) (hA_box : joinA θ.1 θ.2 B ∈ box 3 2 1)
    (hpsi_pos : 0 < cm i (lineFib.psi σ θ B) (lineFib.quo θ z))
    (hl_close : |(3.492 - expVal i (cm i (lineFib.psi σ θ B) (lineFib.quo θ z))) - l| ≤ ε / 10) :
    ((2 : ℝ)⁻¹ ^ i) ^ (3.492 - l + ε) ≤
      ∑ y ∈ (cellBound i M).image (center i) with
        ‖quot θ.1 (slope (joinA θ.1 θ.2 B) θ.1) (y - center i (cell i z))‖ ≤ R * (2 : ℝ)⁻¹ ^ i,
      (σ (joinA θ.1 θ.2 B)).real (cube i (cell i y)) := by
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  set h : ℝ := (2 : ℝ)⁻¹ ^ i
  have hh_pos : 0 < h := by positivity
  set X : Finset (Z 3 2) := (cellBound i M).image (center i)
  set x : Z 3 2 := center i (cell i z)
  set A : Mat 3 2 := joinA θ.1 θ.2 B
  have hsl : slope A θ.1 = θ.2 := slope_joinA θ.1 θ.2 B
  have hw_box : θ.1 ∈ wbox 2 := hθ
  have hX_inj : Set.InjOn (cell i) (X : Set (Z 3 2)) := cell_injOn_image_center i (cellBound i M)
  haveI := isFiniteMeasure_sigma hσ A
  set S_tube : Finset (Z 3 2) := X.filter (fun y ↦ ‖quot θ.1 (slope A θ.1) (y - x)‖ ≤ R * h)
  set Q' : Set (Z 2 2) := cube i (cell i (lineFib.quo θ z))
  have hsub : K ∩ (lineFib.quo θ) ⁻¹' Q' ⊆ ⋃ y ∈ S_tube, cube i (cell i y) := by
    intro z' ⟨hz'K, hz'Q'⟩
    set y : Z 3 2 := center i (cell i z')
    have hyX : y ∈ X := Finset.mem_image_of_mem _ (cell_mem_cellBound hMK (hK_bd z' hz'K))
    have hyz' : ‖y - z'‖ ≤ h := by
      rw [norm_sub_rev]; exact norm_sub_center_le (by omega) (by omega) rfl
    have hzx : ‖z - x‖ ≤ h := norm_sub_center_le (by omega) (by omega) rfl
    have hq_zz' : ‖lineFib.quo θ z' - lineFib.quo θ z‖ ≤ 2 * h :=
      norm_sub_le_two_of_cell_eq hz'Q'
    have hy_dist : ‖quot θ.1 (slope A θ.1) (y - x)‖ ≤ R * h := by
      have hdecomp : y - x = (y - z') + (z' - z) + (z - x) := by abel
      rw [hdecomp, quot_add, quot_add]
      have h1 := norm_quot_le hA_box hw_box (y - z')
      have h2 : ‖quot θ.1 (slope A θ.1) (z' - z)‖ ≤ 2 * h := by
        rw [hsl, quot_sub]; exact hq_zz'
      have h3 := norm_quot_le hA_box hw_box (z - x)
      calc ‖quot θ.1 (slope A θ.1) (y - z') + quot θ.1 (slope A θ.1) (z' - z) +
              quot θ.1 (slope A θ.1) (z - x)‖
          ≤ ‖quot θ.1 (slope A θ.1) (y - z') + quot θ.1 (slope A θ.1) (z' - z)‖ +
              ‖quot θ.1 (slope A θ.1) (z - x)‖ := norm_add_le _ _
        _ ≤ ‖quot θ.1 (slope A θ.1) (y - z')‖ + ‖quot θ.1 (slope A θ.1) (z' - z)‖ +
              ‖quot θ.1 (slope A θ.1) (z - x)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 6 * h + 2 * h + 6 * h := by nlinarith
        _ ≤ R * h := by nlinarith
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨hyX, hy_dist⟩) ?_
    change cell i z' = cell i (center i (cell i z'))
    rw [cell_center]
  have hinj_sub : Set.InjOn (cell i) (S_tube : Set (Z 3 2)) :=
    hX_inj.mono (fun y hy ↦ (Finset.mem_filter.mp hy).1)
  have hquo_meas : Measurable (lineFib.quo θ) :=
    lineFib_isFib.quo_meas.comp (measurable_const.prodMk measurable_id)
  have hpsi_eq : cm i (lineFib.psi σ θ B) (lineFib.quo θ z) =
      (σ A).real (K ∩ (lineFib.quo θ) ⁻¹' Q') := by
    unfold cm Fib.psi Measure.real
    rw [Measure.map_apply hquo_meas (measurableSet_cube i _)]
    congr 1
    refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
    have hcov : (lineFib.quo θ) ⁻¹' Q' ⊆ (K ∩ (lineFib.quo θ) ⁻¹' Q') ∪ Kᶜ := fun w hw ↦ by
      by_cases hK : w ∈ K; exact Or.inl ⟨hK, hw⟩; exact Or.inr hK
    calc σ A ((lineFib.quo θ) ⁻¹' Q')
        ≤ σ A ((K ∩ (lineFib.quo θ) ⁻¹' Q') ∪ Kᶜ) := measure_mono hcov
      _ ≤ σ A (K ∩ (lineFib.quo θ) ⁻¹' Q') + σ A Kᶜ := measure_union_le _ _
      _ = σ A (K ∩ (lineFib.quo θ) ⁻¹' Q') := by
          rw [sigma_compl_K_eq_zero hσ A, add_zero]
  have hl_bounds := abs_le.mp hl_close
  calc h ^ (3.492 - l + ε)
      = (2 : ℝ) ^ (-(i : ℝ) * (3.492 - l + ε)) := inv_two_pow_rpow i _
    _ ≤ (2 : ℝ) ^ (-(i : ℝ) * expVal i (cm i (lineFib.psi σ θ B) (lineFib.quo θ z))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        nlinarith
    _ = cm i (lineFib.psi σ θ B) (lineFib.quo θ z) := two_rpow_expVal hi1 hpsi_pos
    _ = (σ A).real (K ∩ (lineFib.quo θ) ⁻¹' Q') := hpsi_eq
    _ ≤ (σ A).real (⋃ y ∈ S_tube, cube i (cell i y)) :=
        ENNReal.toReal_mono (measure_ne_top (σ A) _) (measure_mono hsub)
    _ = ∑ y ∈ S_tube, (σ A).real (cube i (cell i y)) :=
        (sum_real_cube_eq (σ A) i S_tube hinj_sub).symm

private lemma good_exponents {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀)
    {a ε' : ℝ} {i : ℕ} (hi1 : 1 ≤ i)
    (hi_frost : max 0 C₀ * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ ((i : ℝ) * ε'))
    (θ : E 2 × E 2) (B : Mat 2 2) (z : Z 3 2)
    (h0 : (2 : ℝ) ^ (-(i : ℝ) * (a + ε')) < cm i (lineFib.out σ θ) (lineFib.quo θ z))
    (h1 : cm i (avg σ) z ^ (1 - (d + a - 8) / (2 * d)) * cm i (lineFib.out σ θ) (lineFib.quo θ z) ≤
      cm i (lineFib.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * (4 - ε')))
    (h2 : cm i (lineFib.out σ θ) (lineFib.quo θ z) ≤
      cm i (lineFib.psi σ θ B) (lineFib.quo θ z) * (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε')))
    (h3 : cm i (lineFib.out σ θ) (lineFib.quo θ z) ≤ (2 : ℝ) ^ (-(i : ℝ) * (a - ε')))
    (h4' : cm i (lineFib.fib σ θ) z ≤ (2 : ℝ) ^ (-(i : ℝ) * 3))
    (h5 : (2 : ℝ) ^ (-(i : ℝ) * (5 + ε')) ≤ cm i (avg σ) z) :
    0 < cm i (avg σ) z ∧ 0 < cm i (lineFib.fib σ θ) z ∧
    0 < cm i (lineFib.out σ θ) (lineFib.quo θ z) ∧
    0 < cm i (lineFib.psi σ θ B) (lineFib.quo θ z) ∧
    d - ε' ≤ expVal i (cm i (avg σ) z) ∧ expVal i (cm i (avg σ) z) ≤ 5 + ε' ∧
    a - ε' ≤ expVal i (cm i (lineFib.out σ θ) (lineFib.quo θ z)) ∧
    expVal i (cm i (lineFib.out σ θ) (lineFib.quo θ z)) ≤ a + ε' ∧
    3 ≤ expVal i (cm i (lineFib.fib σ θ) z) ∧
    expVal i (cm i (lineFib.fib σ θ) z) ≤
      expVal i (cm i (avg σ) z) * (1 - (d + a - 8) / (2 * d)) + a - 4 + 2 * ε' ∧
    3.492 - a + (a + b - 4) / b - 2 * ε' ≤
      3.492 - expVal i (cm i (lineFib.psi σ θ B) (lineFib.quo θ z)) ∧
    3.492 - expVal i (cm i (lineFib.psi σ θ B) (lineFib.quo θ z)) ≤ 3.492 := by
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  set h : ℝ := (2 : ℝ)⁻¹ ^ i
  have hh_pos : 0 < h := by positivity
  set fexp : ℝ := (d + a - 8) / (2 * d)
  set C₀' : ℝ := max 0 C₀
  have hC₀' : 0 ≤ C₀' := le_max_left 0 C₀
  set Dv : ℝ := expVal i (cm i (avg σ) z)
  set Cv : ℝ := expVal i (cm i (lineFib.fib σ θ) z)
  set Ev : ℝ := expVal i (cm i (lineFib.out σ θ) (lineFib.quo θ z))
  set Lv : ℝ := expVal i (cm i (lineFib.psi σ θ B) (lineFib.quo θ z))
  have hout_pos : 0 < cm i (lineFib.out σ θ) (lineFib.quo θ z) :=
    lt_trans (Real.rpow_pos_of_pos (by norm_num) _) h0
  have havg_pos : 0 < cm i (avg σ) z :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) h5
  have hfib_pos : 0 < cm i (lineFib.fib σ θ) z := by
    have hprod_pos : 0 < cm i (avg σ) z ^ (1 - fexp) * cm i (lineFib.out σ θ) (lineFib.quo θ z) :=
      mul_pos (Real.rpow_pos_of_pos havg_pos _) hout_pos
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℝ) * (4 - ε')) :=
      Real.rpow_pos_of_pos (by norm_num) _
    nlinarith
  have hpsi_pos : 0 < cm i (lineFib.psi σ θ B) (lineFib.quo θ z) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε')) :=
      Real.rpow_pos_of_pos (by norm_num) _
    nlinarith
  have hD_hi : Dv ≤ 5 + ε' := (expVal_le_iff hi1 havg_pos).mpr h5
  have hD_lo : d - ε' ≤ Dv := by
    rw [le_expVal_iff hi1 havg_pos]
    have hsub := cube_subset_closedBall_two (k := 3) (m := 2) (by omega) (by omega)
      (show z ∈ cube i (cell i z) from rfl)
    have hball : avg σ (Metric.closedBall z (2 * h)) ≤ ENNReal.ofReal (C₀' * (2 * h) ^ d) :=
      (hD.source z (2 * h) (by positivity)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right 0 C₀) (by positivity)))
    have hcm_le : cm i (avg σ) z ≤ C₀' * (2 * h) ^ d := by
      unfold cm Measure.real
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hball)
    calc cm i (avg σ) z
        ≤ C₀' * (2 * h) ^ d := hcm_le
      _ = (C₀' * (2 : ℝ) ^ d) * (2 : ℝ) ^ (-(i : ℝ) * d) := by
          rw [Real.mul_rpow (by norm_num) (le_of_lt hh_pos), inv_two_pow_rpow]; ring
      _ ≤ (2 : ℝ) ^ ((i : ℝ) * ε') * (2 : ℝ) ^ (-(i : ℝ) * d) := by gcongr
      _ = (2 : ℝ) ^ (-(i : ℝ) * (d - ε')) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hE_hi : Ev ≤ a + ε' := le_of_lt ((expVal_lt_iff hi1 hout_pos).mpr h0)
  have hE_lo : a - ε' ≤ Ev := (le_expVal_iff hi1 hout_pos).mpr h3
  have hC_lo : 3 ≤ Cv := (le_expVal_iff hi1 hfib_pos).mpr h4'
  have hC_hi : Cv ≤ Dv * (1 - fexp) + a - 4 + 2 * ε' := by
    have h1' : (2 : ℝ) ^ (-(i : ℝ) * (Dv * (1 - fexp) + Ev)) ≤
        (2 : ℝ) ^ (-(i : ℝ) * (Cv + 4 - ε')) := by
      have hLHS : (2 : ℝ) ^ (-(i : ℝ) * (Dv * (1 - fexp) + Ev)) =
          cm i (avg σ) z ^ (1 - fexp) * cm i (lineFib.out σ θ) (lineFib.quo θ z) := by
        rw [← two_rpow_expVal hi1 havg_pos, ← two_rpow_expVal hi1 hout_pos,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; unfold Dv Ev; ring
      have hRHS : (2 : ℝ) ^ (-(i : ℝ) * (Cv + 4 - ε')) =
          cm i (lineFib.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * (4 - ε')) := by
        rw [← two_rpow_expVal hi1 hfib_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; unfold Cv; ring
      rw [hLHS, hRHS]; exact h1
    rw [Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at h1'
    nlinarith
  have hL_hi : Lv ≤ a - (a + b - 4) / b + 2 * ε' := by
    have h2' : (2 : ℝ) ^ (-(i : ℝ) * Ev) ≤
        (2 : ℝ) ^ (-(i : ℝ) * (Lv + (a + b - 4) / b - ε')) := by
      rw [two_rpow_expVal hi1 hout_pos]
      have hRHS : (2 : ℝ) ^ (-(i : ℝ) * (Lv + (a + b - 4) / b - ε')) =
          cm i (lineFib.psi σ θ B) (lineFib.quo θ z) *
            (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε')) := by
        rw [← two_rpow_expVal hi1 hpsi_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; unfold Lv; ring
      rw [hRHS]; exact h2
    rw [Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at h2'
    nlinarith
  have hL_lo : 0 ≤ Lv := by
    rw [le_expVal_iff hi1 hpsi_pos]
    have h1_le : cm i (lineFib.psi σ θ B) (lineFib.quo θ z) ≤ 1 := by
      unfold cm Fib.psi Measure.real
      have hq : Measurable (lineFib.quo θ) :=
        lineFib_isFib.quo_meas.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hq (measurableSet_cube i _)]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
        ((measure_mono (subset_univ _)).trans (by simpa using hD.test.mass_le _))
    simpa using h1_le
  exact ⟨havg_pos, hfib_pos, hout_pos, hpsi_pos, hD_lo, hD_hi, hE_lo, hE_hi, hC_lo, hC_hi,
    by linarith, by linarith⟩

/-! ### The good event at one scale -/

/-- The seven events that are removed, and the good event. -/
private def EvO (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) (p : ℝ)
    (θ : E 2 × E 2) (_ : Mat 2 2) (z : Z 3 2) : Prop :=
  (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (lineFib.out σ θ) (lineFib.quo θ z)

private def EvA (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) (g p : ℝ)
    (θ : E 2 × E 2) (_ : Mat 2 2) (z : Z 3 2) : Prop :=
  cm i (lineFib.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * p) <
    cm i (avg σ) z ^ g * cm i (lineFib.out σ θ) (lineFib.quo θ z)

private def EvB (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) (p : ℝ)
    (θ : E 2 × E 2) (B : Mat 2 2) (z : Z 3 2) : Prop :=
  cm i (lineFib.psi σ θ B) (lineFib.quo θ z) * (2 : ℝ) ^ (-(i : ℝ) * p) <
    cm i (lineFib.out σ θ) (lineFib.quo θ z)

private def EvF (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) (p : ℝ)
    (θ : E 2 × E 2) (_ : Mat 2 2) (z : Z 3 2) : Prop :=
  (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (lineFib.fib σ θ) z

private def EvM (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) (p : ℝ)
    (_ : E 2 × E 2) (_ : Mat 2 2) (z : Z 3 2) : Prop :=
  cm i (avg σ) z < (2 : ℝ) ^ (-(i : ℝ) * p)

private def EvR (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) (e R₁ : ℝ)
    (θ : E 2 × E 2) (_ : Mat 2 2) (z : Z 3 2) : Prop :=
  θ ∈ lineFib.good ∧ (2 : ℝ) ^ ((i : ℝ) * e) * cm i (lineFib.out σ θ) (lineFib.quo θ z) <
    (lineFib.out σ θ).real (Metric.closedBall (lineFib.quo θ z) (R₁ * (2 : ℝ)⁻¹ ^ i))

private structure LGood (K : Set (Z 3 2)) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (d a b e R₁ : ℝ) (i : ℕ) (θ : E 2 × E 2) (B : Mat 2 2) (z : Z 3 2) : Prop where
  e0 : EvO σ i (a + e) θ B z
  e1 : ¬ EvA σ i (1 - (d + a - 8) / (2 * d)) (4 - e) θ B z
  e2 : ¬ EvB σ i ((a + b - 4) / b - e) θ B z
  e3 : ¬ EvO σ i (a - e) θ B z
  e4 : ¬ EvF σ i 3 θ B z
  e5 : ¬ EvM σ i (5 + e) θ B z
  e6 : ¬ EvR σ i e R₁ θ B z
  dir : θ ∈ lineFib.good
  mem : z ∈ K
  chart : joinA θ.1 θ.2 B ∈ box 3 2 1

private lemma lm_quo : Measurable fun p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 ↦
    ((p.1.1, lineFib.quo p.1.1 p.2) : (E 2 × E 2) × Z 2 2) :=
  (measurable_fst.comp measurable_fst).prodMk
    (lineFib_isFib.quo_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

private lemma lm_out {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ}
    (hσ : TestFamily K s σ) (i : ℕ) : Measurable fun p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 ↦
      cm i (lineFib.out σ p.1.1) (lineFib.quo p.1.1 p.2) := by
  have h := measurable_cm_out lineFib_isFib hσ.mass_le hσ.chart i
  have h' := h.comp lm_quo
  exact h'

private lemma lm_fib {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ}
    (hσ : TestFamily K s σ) (i : ℕ) : Measurable fun p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 ↦
      cm i (lineFib.fib σ p.1.1) p.2 := by
  have h := measurable_cm_fib lineFib_isFib hσ.mass_le hσ.chart i
  have h2 : Measurable fun p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 ↦
      ((p.1.1, p.2) : (E 2 × E 2) × Z 3 2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h' := h.comp h2
  exact h'

private lemma lm_avg (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) :
    Measurable fun p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 ↦ cm i (avg σ) p.2 :=
  (measurable_cm_measure i (avg σ)).comp measurable_snd

private lemma lm_psi {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ}
    (hσ : TestFamily K s σ) (i : ℕ) : Measurable fun p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 ↦
      cm i (lineFib.psi σ p.1.1 p.1.2) (lineFib.quo p.1.1 p.2) := by
  have h := measurable_cm_psi lineFib_isFib hσ.mass_le i
  have h2 : Measurable fun p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 ↦
      ((p.1, lineFib.quo p.1.1 p.2) : ((E 2 × E 2) × Mat 2 2) × Z 2 2) :=
    measurable_fst.prodMk (measurable_snd.comp lm_quo)
  have h' := h.comp h2
  exact h'

section EventMeas

variable {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ}

private lemma meas_EvO (hσ : TestFamily K s σ) (i : ℕ) (p : ℝ) :
    MeasurableSet {x : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | EvO σ i p x.1.1 x.1.2 x.2} :=
  measurableSet_lt measurable_const (lm_out hσ i)

private lemma meas_EvA (hσ : TestFamily K s σ) (i : ℕ) (g p : ℝ) :
    MeasurableSet {x : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | EvA σ i g p x.1.1 x.1.2 x.2} :=
  measurableSet_lt ((lm_fib hσ i).mul measurable_const)
    (((lm_avg σ i).pow_const g).mul (lm_out hσ i))

private lemma meas_EvB (hσ : TestFamily K s σ) (i : ℕ) (p : ℝ) :
    MeasurableSet {x : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | EvB σ i p x.1.1 x.1.2 x.2} :=
  measurableSet_lt ((lm_psi hσ i).mul measurable_const) (lm_out hσ i)

private lemma meas_EvF (hσ : TestFamily K s σ) (i : ℕ) (p : ℝ) :
    MeasurableSet {x : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | EvF σ i p x.1.1 x.1.2 x.2} :=
  measurableSet_lt measurable_const (lm_fib hσ i)

private lemma meas_EvM (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) (p : ℝ) :
    MeasurableSet {x : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | EvM σ i p x.1.1 x.1.2 x.2} :=
  measurableSet_lt (lm_avg σ i) measurable_const

private lemma meas_good : MeasurableSet
    {x : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | x.1.1 ∈ lineFib.good} :=
  lineFib_isFib.good_meas.preimage (measurable_fst.comp measurable_fst)

private lemma meas_K (hK : IsCompact K) : MeasurableSet
    {x : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | x.2 ∈ K} :=
  hK.isClosed.measurableSet.preimage measurable_snd

private lemma meas_joinbox : MeasurableSet
    {x : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | joinA x.1.1.1 x.1.1.2 x.1.2 ∈ box 3 2 1} :=
  (measurableSet_box 3 2 1).preimage (measurable_joinA.comp measurable_fst)

private lemma meas_EvR (hσ : TestFamily K s σ) (i : ℕ) (e R₁ : ℝ) :
    MeasurableSet {x : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | EvR σ i e R₁ x.1.1 x.1.2 x.2} := by
  have h := (measurable_out_closedBall hσ (R₁ * (2 : ℝ)⁻¹ ^ i)).comp lm_quo
  have hlt := measurableSet_lt
    ((measurable_const (a := (2 : ℝ) ^ ((i : ℝ) * e))).mul (lm_out hσ i)) h
  refine (congrArg MeasurableSet (Set.ext fun x ↦ ?_)).mpr (meas_good.inter hlt)
  refine and_congr_right fun hg ↦ ?_
  have hmem : ((x.1.1, lineFib.quo x.1.1 x.2) : (E 2 × E 2) × Z 2 2) ∈
    Prod.fst ⁻¹' lineFib.good := hg
  have hind := Set.indicator_of_mem hmem (fun y : (E 2 × E 2) × Z 2 2 ↦
    (lineFib.out σ y.1).real (Metric.closedBall y.2 (R₁ * (2 : ℝ)⁻¹ ^ i)))
  exact iff_of_eq (congrArg (fun t : ℝ ↦ (2 : ℝ) ^ ((i : ℝ) * e) *
    cm i (lineFib.out σ x.1.1) (lineFib.quo x.1.1 x.2) < t) hind.symm)

private lemma meas_LGood (hσ : TestFamily K s σ) (hK : IsCompact K) (d a b e R₁ : ℝ) (i : ℕ) :
    MeasurableSet
      {x : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | LGood K σ d a b e R₁ i x.1.1 x.1.2 x.2} := by
  have h := (meas_EvO hσ i (a + e)).inter
    ((meas_EvA hσ i (1 - (d + a - 8) / (2 * d)) (4 - e)).compl.inter
    ((meas_EvB hσ i ((a + b - 4) / b - e)).compl.inter ((meas_EvO hσ i (a - e)).compl.inter
    ((meas_EvF hσ i 3).compl.inter ((meas_EvM σ i (5 + e)).compl.inter
    ((meas_EvR hσ i e R₁).compl.inter (meas_good.inter
    ((meas_K hK).inter meas_joinbox))))))))
  refine (congrArg MeasurableSet (Set.ext fun x ↦ ?_)).mpr h
  exact ⟨fun g ↦ ⟨g.e0, g.e1, g.e2, g.e3, g.e4, g.e5, g.e6, g.dir, g.mem, g.chart⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

end EventMeas

/-! ### Mass of the good event, with abstract events -/

private lemma prob_split_nine {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (hσ : ∀ A, σ A univ ≤ 1) {A E1 E2 E3 E4 E5 E6 N1 N2 N3 Good :
      E 2 × E 2 → Mat 2 2 → Z 3 2 → Prop}
    (m1 : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | E1 p.1.1 p.1.2 p.2})
    (m2 : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | E2 p.1.1 p.1.2 p.2})
    (m3 : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | E3 p.1.1 p.1.2 p.2})
    (m4 : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | E4 p.1.1 p.1.2 p.2})
    (m5 : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | E5 p.1.1 p.1.2 p.2})
    (m6 : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | E6 p.1.1 p.1.2 p.2})
    (n1 : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | N1 p.1.1 p.1.2 p.2})
    (n2 : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | N2 p.1.1 p.1.2 p.2})
    (n3 : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | N3 p.1.1 p.1.2 p.2})
    (z1 : lineFib.prob σ N1 = 0) (z2 : lineFib.prob σ N2 = 0) (z3 : lineFib.prob σ N3 = 0)
    (hsub : ∀ θ B z, A θ B z → E1 θ B z ∨ E2 θ B z ∨ E3 θ B z ∨ E4 θ B z ∨ E5 θ B z ∨ E6 θ B z ∨
      N1 θ B z ∨ N2 θ B z ∨ N3 θ B z ∨ Good θ B z) :
    lineFib.prob σ A ≤ lineFib.prob σ E1 + (lineFib.prob σ E2 + (lineFib.prob σ E3 +
      (lineFib.prob σ E4 + (lineFib.prob σ E5 + (lineFib.prob σ E6 + lineFib.prob σ Good))))) := by
  have hF := lineFib_isFib
  refine (prob_le_of_union hF hσ m1 hsub).trans (add_le_add le_rfl ?_)
  refine (prob_or hF hσ m2).trans (add_le_add le_rfl ?_)
  refine (prob_or hF hσ m3).trans (add_le_add le_rfl ?_)
  refine (prob_or hF hσ m4).trans (add_le_add le_rfl ?_)
  refine (prob_or hF hσ m5).trans (add_le_add le_rfl ?_)
  refine (prob_or hF hσ m6).trans (add_le_add le_rfl ?_)
  refine (prob_strip_null hF hσ n1 z1 fun _ _ _ h ↦ h).trans ?_
  refine (prob_strip_null hF hσ n2 z2 fun _ _ _ h ↦ h).trans ?_
  exact prob_strip_null hF hσ n3 z3 fun _ _ _ h ↦ h

private lemma bad_bound {i : ℕ} {κ κ' C : ℝ} {P : ℝ≥0∞} (hle : κ ≤ κ')
    (hP : P ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(i : ℝ) * κ'))) :
    P ≤ ENNReal.ofReal (max 0 C * (2 : ℝ) ^ (-(i : ℝ) * κ)) := by
  refine hP.trans (ENNReal.ofReal_le_ofReal ?_)
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hpow : (2 : ℝ) ^ (-(i : ℝ) * κ') ≤ (2 : ℝ) ^ (-(i : ℝ) * κ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  exact mul_le_mul (le_max_right 0 C) hpow (by positivity) (le_max_left 0 C)

private lemma good_half {P1 P2 P3 P4 P5 P6 G : ℝ≥0∞} {c1 c2 c3 c4 c5 c6 x t : ℝ} (hx : 0 ≤ x)
    (ht : 0 ≤ t) (h1 : P1 ≤ ENNReal.ofReal (max 0 c1 * x)) (h2 : P2 ≤ ENNReal.ofReal (max 0 c2 * x))
    (h3 : P3 ≤ ENNReal.ofReal (max 0 c3 * x)) (h4 : P4 ≤ ENNReal.ofReal (max 0 c4 * x))
    (h5 : P5 ≤ ENNReal.ofReal (max 0 c5 * x)) (h6 : P6 ≤ ENNReal.ofReal (max 0 c6 * x))
    (hbad : (2 * (max 0 c1 + (max 0 c2 + (max 0 c3 + (max 0 c4 + (max 0 c5 + max 0 c6)))))) * x ≤ t)
    (hall : ENNReal.ofReal t ≤ P1 + (P2 + (P3 + (P4 + (P5 + (P6 + G)))))) :
    ENNReal.ofReal (1 / 2 * t) ≤ G := by
  have p1 : 0 ≤ max 0 c1 * x := mul_nonneg (le_max_left _ _) hx
  have p2 : 0 ≤ max 0 c2 * x := mul_nonneg (le_max_left _ _) hx
  have p3 : 0 ≤ max 0 c3 * x := mul_nonneg (le_max_left _ _) hx
  have p4 : 0 ≤ max 0 c4 * x := mul_nonneg (le_max_left _ _) hx
  have p5 : 0 ≤ max 0 c5 * x := mul_nonneg (le_max_left _ _) hx
  have p6 : 0 ≤ max 0 c6 * x := mul_nonneg (le_max_left _ _) hx
  have hsum : P1 + (P2 + (P3 + (P4 + (P5 + P6)))) ≤ ENNReal.ofReal (1 / 2 * t) := by
    calc P1 + (P2 + (P3 + (P4 + (P5 + P6))))
        ≤ ENNReal.ofReal (max 0 c1 * x) + (ENNReal.ofReal (max 0 c2 * x) +
          (ENNReal.ofReal (max 0 c3 * x) + (ENNReal.ofReal (max 0 c4 * x) +
          (ENNReal.ofReal (max 0 c5 * x) + ENNReal.ofReal (max 0 c6 * x))))) :=
          add_le_add h1 (add_le_add h2 (add_le_add h3 (add_le_add h4 (add_le_add h5 h6))))
      _ = ENNReal.ofReal (max 0 c1 * x + (max 0 c2 * x + (max 0 c3 * x + (max 0 c4 * x +
          (max 0 c5 * x + max 0 c6 * x))))) := by
          rw [ENNReal.ofReal_add p1 (by linarith), ENNReal.ofReal_add p2 (by linarith),
            ENNReal.ofReal_add p3 (by linarith), ENNReal.ofReal_add p4 (by linarith),
            ENNReal.ofReal_add p5 p6]
      _ ≤ ENNReal.ofReal (1 / 2 * t) := ENNReal.ofReal_le_ofReal (by linarith)
  have hsplit : ENNReal.ofReal t = ENNReal.ofReal (1 / 2 * t) + ENNReal.ofReal (1 / 2 * t) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  have hle : ENNReal.ofReal (1 / 2 * t) + ENNReal.ofReal (1 / 2 * t) ≤
      ENNReal.ofReal (1 / 2 * t) + G := by
    rw [← hsplit]
    refine hall.trans (le_trans (le_of_eq ?_) (add_le_add hsum le_rfl))
    simp only [add_assoc]
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle

private lemma exists_bin {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (hσ : ∀ A, σ A univ ≤ 1) {ι : Type*} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {Good : E 2 × E 2 → Mat 2 2 → Z 3 2 → Prop}
    (hm : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 | Good p.1.1 p.1.2 p.2})
    {bin : E 2 × E 2 → Mat 2 2 → Z 3 2 → ι}
    (hb : Measurable fun p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 ↦ bin p.1.1 p.1.2 p.2)
    (Bins : Finset ι) (hne : Bins.Nonempty) (hin : ∀ θ B z, Good θ B z → bin θ B z ∈ Bins)
    {t u : ℝ} (ht : 0 < t) (hut : (2 * (Bins.card : ℝ)) * t ≤ u)
    (hG : ENNReal.ofReal (1 / 2 * u) ≤ lineFib.prob σ Good) :
    ∃ b, ENNReal.ofReal t ≤ lineFib.prob σ (fun θ B z ↦ Good θ B z ∧ bin θ B z = b) ∧
      ∃ θ B z, Good θ B z ∧ bin θ B z = b := by
  have hcard : (0 : ℝ) < (Bins.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hle : lineFib.prob σ Good ≤
      ∑ b ∈ Bins, lineFib.prob σ (fun θ B z ↦ Good θ B z ∧ bin θ B z = b) :=
    (prob_mono fun θ B z hg ↦ ⟨bin θ B z, hin θ B z hg, hg, rfl⟩).trans
      (prob_finset_exists lineFib_isFib hσ Bins (fun b θ B z ↦ Good θ B z ∧ bin θ B z = b)
        fun b _ ↦ hm.inter ((measurableSet_singleton b).preimage hb))
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image Bins
    (fun b ↦ lineFib.prob σ (fun θ B z ↦ Good θ B z ∧ bin θ B z = b)) hne
  have hmass : ENNReal.ofReal t ≤ lineFib.prob σ (fun θ B z ↦ Good θ B z ∧ bin θ B z = b) := by
    have h1 : (Bins.card : ℝ≥0∞) * ENNReal.ofReal t ≤
        (Bins.card : ℝ≥0∞) * lineFib.prob σ (fun θ B z ↦ Good θ B z ∧ bin θ B z = b) := by
      calc (Bins.card : ℝ≥0∞) * ENNReal.ofReal t
          = ENNReal.ofReal ((Bins.card : ℝ) * t) := by
            rw [ENNReal.ofReal_mul hcard.le, ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (1 / 2 * u) := ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ∑ b ∈ Bins, lineFib.prob σ (fun θ B z ↦ Good θ B z ∧ bin θ B z = b) := hG.trans hle
        _ ≤ ∑ _b ∈ Bins, lineFib.prob σ (fun θ B z ↦ Good θ B z ∧ bin θ B z = b) :=
            Finset.sum_le_sum hmax
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h0 : (Bins.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    exact (ENNReal.mul_le_mul_iff_right h0 (ENNReal.natCast_ne_top _)).mp h1
  refine ⟨b, hmass, ?_⟩
  by_contra hall
  push Not at hall
  have hzero : lineFib.prob σ (fun θ B z ↦ Good θ B z ∧ bin θ B z = b) ≤
      lineFib.prob σ (fun _ _ _ ↦ False) :=
    prob_mono fun θ B z hg ↦ hall θ B z hg.1 hg.2
  have hF : lineFib.prob σ (fun _ _ _ ↦ False) = 0 := by unfold Fib.prob; simp
  rw [hF] at hzero
  exact not_lt_of_ge (hmass.trans hzero) (ENNReal.ofReal_pos.mpr ht)

/-! ### The three exponents and their bins -/

private noncomputable def xD (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ)
    (z : Z 3 2) : ℝ := expVal i (cm i (avg σ) z)

private noncomputable def xC (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ)
    (θ : E 2 × E 2) (z : Z 3 2) : ℝ := expVal i (cm i (lineFib.fib σ θ) z)

private noncomputable def xl (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ)
    (θ : E 2 × E 2) (B : Mat 2 2) (z : Z 3 2) : ℝ :=
  3.492 - expVal i (cm i (lineFib.psi σ θ B) (lineFib.quo θ z))

private noncomputable def lbin (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) (e : ℝ)
    (θ : E 2 × E 2) (B : Mat 2 2) (z : Z 3 2) : ℤ × ℤ × ℤ :=
  (⌊xD σ i z / e⌋, ⌊xC σ i θ z / e⌋, ⌊(xl σ i θ B z + 2) / e⌋)

private noncomputable def lbins (e : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc 0 ⌊6 / e⌋ ×ˢ (Finset.Icc 0 ⌊10 / e⌋ ×ˢ Finset.Icc 0 ⌊6 / e⌋)

private lemma lbins_nonempty {e : ℝ} (he : 0 < e) : (lbins e).Nonempty := by
  refine ⟨(0, 0, 0), ?_⟩
  simp only [lbins, Finset.mem_product, Finset.mem_Icc, le_refl, true_and]
  exact ⟨Int.floor_nonneg.mpr (by positivity), Int.floor_nonneg.mpr (by positivity),
    Int.floor_nonneg.mpr (by positivity)⟩

private lemma floor_mem_Icc {e x B : ℝ} (he : 0 < e) (h0 : 0 ≤ x) (hB : x ≤ B) :
    ⌊x / e⌋ ∈ Finset.Icc (0 : ℤ) ⌊B / e⌋ :=
  Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg h0 he.le),
    Int.floor_mono (div_le_div_of_nonneg_right hB he.le)⟩

private lemma measurable_expVal (i : ℕ) : Measurable (expVal i) :=
  Real.measurable_log.neg.div_const _

private lemma measurable_lbin {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {s : ℝ} (hσ : TestFamily K s σ) (i : ℕ)
    (e : ℝ) : Measurable fun p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 ↦ lbin σ i e p.1.1 p.1.2 p.2 := by
  have hmD := (measurable_expVal i).comp (lm_avg σ i)
  have hmC := (measurable_expVal i).comp (lm_fib hσ i)
  have hml := (measurable_const (a := (3.492 : ℝ))).sub ((measurable_expVal i).comp (lm_psi hσ i))
  exact (Int.measurable_floor.comp (hmD.div_const e)).prodMk
    ((Int.measurable_floor.comp (hmC.div_const e)).prodMk
      (Int.measurable_floor.comp ((hml.add_const 2).div_const e)))

private lemma LGood.exps {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀)
    {a e R₁ : ℝ} {i : ℕ} (hi1 : 1 ≤ i)
    (hi_frost : max 0 C₀ * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ ((i : ℝ) * e))
    {θ : E 2 × E 2} {B : Mat 2 2} {z : Z 3 2} (hG : LGood K σ d a b e R₁ i θ B z) :
    (0 < cm i (avg σ) z ∧ 0 < cm i (lineFib.fib σ θ) z ∧
      0 < cm i (lineFib.psi σ θ B) (lineFib.quo θ z)) ∧
    (d - e ≤ xD σ i z ∧ xD σ i z ≤ 5 + e) ∧
    (3 ≤ xC σ i θ z ∧ xC σ i θ z ≤ xD σ i z * (1 - (d + a - 8) / (2 * d)) + a - 4 + 2 * e) ∧
    (3.492 - a + (a + b - 4) / b - 2 * e ≤ xl σ i θ B z ∧ xl σ i θ B z ≤ 3.492) := by
  obtain ⟨p1, p2, _, p4, q1, q2, _, _, q5, q6, q7, q8⟩ := good_exponents hD hi1 hi_frost θ B z hG.e0
    (not_lt.mp hG.e1) (not_lt.mp hG.e2) (not_lt.mp hG.e3) (not_lt.mp hG.e4) (not_lt.mp hG.e5)
  exact ⟨⟨p1, p2, p4⟩, ⟨q1, q2⟩, ⟨q5, q6⟩, ⟨q7, q8⟩⟩

private lemma lbin_mem {d a b e D C l : ℝ} (hd : 49 / 10 ≤ d) (hd5 : d ≤ 5) (hb : 19 / 10 ≤ b)
    (ha4 : a ≤ 4) (h8 : 8 < d + a) (h4 : 4 < a + b) (he : 0 < e) (he1 : e ≤ 1 / 10000)
    (h1 : d - e ≤ D ∧ D ≤ 5 + e)
    (h2 : 3 ≤ C ∧ C ≤ D * (1 - (d + a - 8) / (2 * d)) + a - 4 + 2 * e)
    (h3 : 3.492 - a + (a + b - 4) / b - 2 * e ≤ l ∧ l ≤ 3.492) :
    (⌊D / e⌋, ⌊C / e⌋, ⌊(l + 2) / e⌋) ∈ lbins e := by
  have hf : 0 < (d + a - 8) / (2 * d) := div_pos (by linarith) (by linarith)
  have hg : 0 < (a + b - 4) / b := div_pos (by linarith) (by linarith)
  have hD6 : D * (1 - (d + a - 8) / (2 * d)) ≤ 6 := by nlinarith [h1.1, h1.2]
  simp only [lbins, Finset.mem_product]
  exact ⟨floor_mem_Icc he (by linarith [h1.1]) (by linarith [h1.2]),
    floor_mem_Icc he (by linarith [h2.1]) (by linarith [h2.2]),
    floor_mem_Icc he (by linarith [h3.1]) (by linarith [h3.2])⟩

/-- Good points of the same bin satisfy the conditions in `lineG` with the exponents of the bin. -/
private lemma LGood.mem_lineG {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀)
    {a ε e R R₁ M_K D C l : ℝ} {i M : ℕ} (hi1 : 1 ≤ i) (hε : 0 < ε) (he : e = ε / 10)
    (hR₁ : R₁ = R + 12) (hR100 : 100 ≤ R) (hMK : M_K ≤ M) (hK_bd : ∀ z ∈ K, ‖z‖ ≤ M_K)
    (hi_frost : max 0 C₀ * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ ((i : ℝ) * e))
    {θ : E 2 × E 2} {B : Mat 2 2} {z : Z 3 2} (hG : LGood K σ d a b e R₁ i θ B z)
    (hDc : |xD σ i z - D| ≤ e) (hCc : |xC σ i θ z - C| ≤ e) (hlc : |xl σ i θ B z - l| ≤ e) :
    (joinA θ.1 θ.2 B, θ.1) ∈ lineG a D C l ε R ((2 : ℝ)⁻¹ ^ i) ((cellBound i M).image (center i))
      (fun x A ↦ (σ A).real (cube i (cell i x))) (center i (cell i z)) := by
  have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨⟨havg_pos, hfib_pos, hpsi_pos⟩, -, -, -⟩ := hG.exps hD hi1 hi_frost
  have hcell_x : cell i (center i (cell i z)) = cell i z := cell_center i (cell i z)
  have hsl : slope (joinA θ.1 θ.2 B) θ.1 = θ.2 := slope_joinA θ.1 θ.2 B
  have hDb := abs_le.mp hDc
  have hCb := abs_le.mp hCc
  have hint : ∫ A, (σ A).real (cube i (cell i (center i (cell i z)))) =
      (2 : ℝ) ^ (-(i : ℝ) * xD σ i z) := by
    rw [integral_cube_eq_cm_avg hD.test, hcell_x]; exact (two_rpow_expVal hi1 havg_pos).symm
  have hfib_eq : fib1 (fun A ↦ (σ A).real (cube i (cell i (center i (cell i z))))) θ.1
      (slope (joinA θ.1 θ.2 B) θ.1) = (2 : ℝ) ^ (-(i : ℝ) * xC σ i θ z) := by
    rw [hsl, fib1_cube_eq_cm hD.test, hcell_x]; exact (two_rpow_expVal hi1 hfib_pos).symm
  refine ⟨hG.dir, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine le_of_le_of_eq ?_ hint.symm
    rw [inv_two_pow_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hDb.1, hDb.2])
  · refine le_of_eq_of_le hint ?_
    rw [inv_two_pow_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hDb.1, hDb.2])
  · refine le_of_le_of_eq ?_ hfib_eq.symm
    rw [inv_two_pow_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hCb.1, hCb.2])
  · exact good_base_bound hD.test i M R R₁ a ε e hε he hR₁ θ B z hG.dir hG.chart
      (not_lt.mp hG.e3) (not_lt.mp fun h ↦ hG.e6 ⟨hG.dir, h⟩)
  · exact good_tube_bound hD.test hi1 hMK hK_bd hR100 hε θ B z hG.dir hG.chart hpsi_pos
      (he ▸ hlc)

/-- The data at one scale, from a good event of large mass in one bin. -/
private lemma lineScale_of_bin {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀)
    {a c₂ ε e η R R₁ M_K C₇ κ₇ : ℝ} {i M : ℕ} (hi1 : 1 ≤ i) (hε : 0 < ε) (he : e = ε / 10)
    (hR₁ : R₁ = R + 12) (hR100 : 100 ≤ R) (hRM : 2 * ((M : ℝ) + 1) ≤ R) (hMK : M_K ≤ M)
    (hK_bd : ∀ z ∈ K, ‖z‖ ≤ M_K)
    (hi_frost : max 0 C₀ * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ ((i : ℝ) * e))
    (hi_ball : (2 : ℝ) ^ (3.492 : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) * ε))
    (hexc : (flagFib.prob σ fun θ _ z ↦
      (2 : ℝ) ^ (-(i : ℝ) * (c₂ - ε)) < cm i (flagFib.fib σ θ) z) ≤
        ENNReal.ofReal (C₇ * (2 : ℝ) ^ (-(i : ℝ) * κ₇)))
    (hi_exc : max 0 C₇ * (2 : ℝ) ^ (-(i : ℝ) * κ₇) ≤ (2 : ℝ) ^ (-(i : ℝ) * (10 * η)))
    {θ₀ : E 2 × E 2} {B₀ : Mat 2 2} {z₀ : Z 3 2} {bb : ℤ × ℤ × ℤ} (hb₀ : lbin σ i e θ₀ B₀ z₀ = bb)
    (hmass : ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * η)) ≤ lineFib.prob σ
      (fun θ B z ↦ LGood K σ d a b e R₁ i θ B z ∧ lbin σ i e θ B z = bb)) :
    LineScale a (xD σ i z₀) (xC σ i θ₀ z₀) (xl σ i θ₀ B₀ z₀) c₂ ε η R ((2 : ℝ)⁻¹ ^ i)
      ((cellBound i M).image (center i)) (fun x A ↦ (σ A).real (cube i (cell i x)))
      (lineG a (xD σ i z₀) (xC σ i θ₀ z₀) (xl σ i θ₀ B₀ z₀) ε R ((2 : ℝ)⁻¹ ^ i)
        ((cellBound i M).image (center i)) (fun x A ↦ (σ A).real (cube i (cell i x)))) := by
  have he0 : 0 < e := by rw [he]; positivity
  have hmeas := fun x (_ : x ∈ (cellBound i M).image (center i)) ↦
    measurableSet_lineG hD.test i a (xD σ i z₀) (xC σ i θ₀ z₀) (xl σ i θ₀ B₀ z₀) ε R ((2 : ℝ)⁻¹ ^ i)
      ((cellBound i M).image (center i)) x
  refine
    { toCubeScale := cubeScale_of_test hD.test hi1 (by linarith) hRM hi_ball
      good_meas := hmeas
      good_dir := fun _ _ _ hp ↦ hp.1
      good_cube := fun _ _ _ hp ↦ hp.2.1
      good_fib := fun _ _ _ hp ↦ hp.2.2.1
      good_base := fun _ _ _ hp ↦ hp.2.2.2.1
      good_tube := fun _ _ _ hp ↦ hp.2.2.2.2
      good_mass := ?_
      exc := ?_ }
  · rw [inv_two_pow_rpow]
    refine hmass.trans (good_mass_transfer hD.test i M hMK hK_bd _ rfl _ (fun _ _ ↦ rfl) _ hmeas _
      (fun _ _ _ hG ↦ hG.1.mem) ?_)
    intro θ B z ⟨hG, hbin⟩
    have hbe := hbin.trans hb₀.symm
    refine hG.mem_lineG hD hi1 hε he hR₁ hR100 hMK hK_bd hi_frost
      (abs_sub_le_of_floor_div_eq he0 (congrArg Prod.fst hbe))
      (abs_sub_le_of_floor_div_eq he0 (congrArg (fun t ↦ t.2.1) hbe)) ?_
    have h1 := abs_sub_le_of_floor_div_eq he0 (congrArg (fun t ↦ t.2.2) hbe)
    rwa [add_sub_add_right_eq_sub] at h1
  · rw [inv_two_pow_rpow _ (10 * η)]
    refine (exc_transfer hD.test i c₂ ε _ (cell_injOn_image_center i (cellBound i M)) _
      (fun _ _ ↦ rfl)).trans (hexc.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hi_exc)))
    exact mul_le_mul_of_nonneg_right (le_max_right 0 C₇) (by positivity)

/-- The mass of the good event at one scale. -/
private lemma LGood.mass {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀)
    {a e R₁ κ C₁ C₂ C₃ C₄ C₅ C₆ κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ t : ℝ} {i : ℕ} (ht : 0 ≤ t)
    (hκ : κ ≤ κ₁ ∧ κ ≤ κ₂ ∧ κ ≤ κ₃ ∧ κ ≤ κ₄ ∧ κ ≤ κ₅ ∧ κ ≤ κ₆)
    (h1 : lineFib.prob σ (EvA σ i (1 - (d + a - 8) / (2 * d)) (4 - e)) ≤
      ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(i : ℝ) * κ₁)))
    (h2 : lineFib.prob σ (EvB σ i ((a + b - 4) / b - e)) ≤
      ENNReal.ofReal (C₂ * (2 : ℝ) ^ (-(i : ℝ) * κ₂)))
    (h3 : lineFib.prob σ (EvO σ i (a - e)) ≤ ENNReal.ofReal (C₃ * (2 : ℝ) ^ (-(i : ℝ) * κ₃)))
    (h4 : lineFib.prob σ (EvF σ i 3) ≤ ENNReal.ofReal (C₄ * (2 : ℝ) ^ (-(i : ℝ) * κ₄)))
    (h5 : lineFib.prob σ (EvM σ i (5 + e)) ≤ ENNReal.ofReal (C₅ * (2 : ℝ) ^ (-(i : ℝ) * κ₅)))
    (h6 : lineFib.prob σ (EvR σ i e R₁) ≤ ENNReal.ofReal (C₆ * (2 : ℝ) ^ (-(i : ℝ) * κ₆)))
    (hbad : (2 * (max 0 C₁ + (max 0 C₂ + (max 0 C₃ + (max 0 C₄ + (max 0 C₅ + max 0 C₆)))))) *
      (2 : ℝ) ^ (-(i : ℝ) * κ) ≤ t)
    (h0 : ENNReal.ofReal t ≤ lineFib.prob σ (EvO σ i (a + e))) :
    ENNReal.ofReal (1 / 2 * t) ≤ lineFib.prob σ (LGood K σ d a b e R₁ i) := by
  have hσ := hD.test
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hκ
  refine good_half (Real.rpow_nonneg (by norm_num) _) ht (bad_bound k1 h1) (bad_bound k2 h2)
    (bad_bound k3 h3) (bad_bound k4 h4) (bad_bound k5 h5) (bad_bound k6 h6) hbad (h0.trans ?_)
  refine prob_split_nine hσ.mass_le (meas_EvA hσ i _ _) (meas_EvB hσ i _) (meas_EvO hσ i _)
    (meas_EvF hσ i _) (meas_EvM σ i _) (meas_EvR hσ i _ _)
    (N1 := fun θ _ _ ↦ θ ∉ lineFib.good) (N2 := fun _ _ z ↦ z ∉ K)
    (N3 := fun θ B _ ↦ lineFib.join θ B ∉ box 3 2 1)
    meas_good.compl (meas_K hD.compact).compl meas_joinbox.compl
    (prob_null_good σ) (prob_null_K hσ) (prob_null_box hσ) fun θ B z g0 ↦ ?_
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hcon
  exact c10 ⟨g0, c1, c2, c3, c4, c5, c6, not_not.mp c7, not_not.mp c8, not_not.mp c9⟩

/-! ### Main selection theorem -/

/-- At arbitrarily small scales there are cells for the count with lines, with bounds for their exponents. -/
theorem line_select {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {d b C₀ : ℝ}
    (hD : FiveData K σ d b C₀) (hd : 49 / 10 ≤ d) (hd5 : d ≤ 5) (hb : 19 / 10 ≤ b) (hb2 : b ≤ 2)
    {a c₂ : ℝ} (ha : lineFib.Low σ a) (ho : lineFib.Often σ a) (ha4 : a ≤ 4) (h8 : 8 < d + a)
    (h4 : 4 < a + b) (hc : ∀ c < c₂, PolyExc fun i ↦ flagFib.prob σ fun θ _ z ↦
      (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (flagFib.fib σ θ) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ R η : ℝ, 10 ≤ R ∧ 0 < η ∧ η ≤ ε ∧ ∀ h₀ : ℝ, 0 < h₀ → ∃ (D C l h : ℝ) (X : Finset (Z 3 2))
      (f : Z 3 2 → Mat 3 2 → ℝ) (G : Z 3 2 → Set (Mat 3 2 × E 2)), h < h₀ ∧
        LineScale a D C l c₂ ε η R h X f G ∧ d - ε ≤ D ∧ D ≤ 5 + ε ∧ 0 ≤ C ∧
        C ≤ D * (1 - (d + a - 8) / (2 * d)) + a - 4 + 10 * ε ∧
        3.492 - a + (a + b - 4) / b - 10 * ε ≤ l ∧ l ≤ 5 := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ε / 10 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1 / 10000 := by linarith
  -- a ball that contains `K`
  obtain ⟨M_K, M, hMK, hK_bd⟩ : ∃ (M_K : ℝ) (M : ℕ), M_K ≤ M ∧ ∀ z ∈ K, ‖z‖ ≤ M_K := by
    obtain ⟨M_K, h⟩ := hD.compact.isBounded.subset_closedBall 0
    exact ⟨M_K, Nat.ceil M_K, Nat.le_ceil M_K, fun z hz ↦ mem_closedBall_zero_iff.mp (h hz)⟩
  obtain ⟨R, hR100, hRM⟩ : ∃ R : ℝ, 100 ≤ R ∧ 2 * ((M : ℝ) + 1) ≤ R :=
    ⟨max 100 (2 * ((M : ℝ) + 1)), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = R + 12 := ⟨_, rfl⟩
  -- the exceptional events
  have hE1 : PolyExc fun i ↦
      lineFib.prob σ (EvA σ i (1 - (d + a - 8) / (2 * d)) (4 - e)) := by
    have h := first_comparison lineFib_isFib hD hd hd5 ha (by norm_num; linarith)
      (by norm_num; linarith) he0
    have h1 : ((2 : ℕ) : ℝ) + 2 = 4 := by norm_num
    have h2 : 2 * (((2 : ℕ) : ℝ) + 2) = 8 := by norm_num
    rw [h2, h1] at h
    exact h
  have hE2 : PolyExc fun i ↦ lineFib.prob σ (EvB σ i ((a + b - 4) / b - e)) :=
    second_comparison lineFib_isFib hD hb hb2 ha (by norm_num; linarith) h4 he0
  have hE3 : PolyExc fun i ↦ lineFib.prob σ (EvO σ i (a - e)) := ha (a - e) (by linarith)
  have hE4 : PolyExc fun i ↦ lineFib.prob σ (EvF σ i 3) := by
    have hg : 0 < (a + b - 4) / b := div_pos (by linarith) (by linarith)
    exact fib_upper lineFib_isFib hD hb hb2 ha (by norm_num; linarith) h4 3 (by linarith)
  have hE5 : PolyExc fun i ↦ lineFib.prob σ (EvM σ i (5 + e)) := polyExc_E5 hD he0
  have hE6 : PolyExc fun i ↦ lineFib.prob σ (EvR σ i e R₁) := polyExc_E6 hD R₁ he0
  obtain ⟨κ₁, C₁, hκ₁, hP₁⟩ := hE1
  obtain ⟨κ₂, C₂, hκ₂, hP₂⟩ := hE2
  obtain ⟨κ₃, C₃, hκ₃, hP₃⟩ := hE3
  obtain ⟨κ₄, C₄, hκ₄, hP₄⟩ := hE4
  obtain ⟨κ₅, C₅, hκ₅, hP₅⟩ := hE5
  obtain ⟨κ₆, C₆, hκ₆, hP₆⟩ := hE6
  obtain ⟨κ₇, C₇, hκ₇, hP₇⟩ := hc (c₂ - ε) (by linarith)
  obtain ⟨κ, hκ0, hκ, hκ7⟩ : ∃ κ : ℝ, 0 < κ ∧
      (κ ≤ κ₁ ∧ κ ≤ κ₂ ∧ κ ≤ κ₃ ∧ κ ≤ κ₄ ∧ κ ≤ κ₅ ∧ κ ≤ κ₆) ∧ κ ≤ κ₇ := by
    refine ⟨min κ₁ (min κ₂ (min κ₃ (min κ₄ (min κ₅ (min κ₆ κ₇))))), ?_, ?_, ?_⟩
    · simp only [lt_min_iff]; exact ⟨hκ₁, hκ₂, hκ₃, hκ₄, hκ₅, hκ₆, hκ₇⟩
    · simp
    · simp
  obtain ⟨η, hη0, hηε, hηκ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ κ / 20 :=
    ⟨min ε (κ / 20), lt_min hε (by linarith), min_le_left _ _, min_le_right _ _⟩
  refine ⟨R, η, by linarith, hη0, hηε, fun h₀ hh₀ ↦ ?_⟩
  -- the scale
  have h_ev2 : ∀ᶠ i : ℕ in atTop, (2 : ℝ)⁻¹ ^ i < h₀ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds hh₀)
  obtain ⟨i, hi_mass, hi1, hi_h0, hi_ball, hi_frost, hi_bad, hi_bin, hi_exc⟩ :=
    ((ho (a + e) (by linarith) (η / 2) (by linarith)).and_eventually
      ((Filter.eventually_ge_atTop 1).and (h_ev2.and
      ((eventually_const_le_two_rpow ((2 : ℝ) ^ (3.492 : ℝ)) hε).and
      ((eventually_const_le_two_rpow (max 0 C₀ * (2 : ℝ) ^ d) he0).and
      ((eventually_two_rpow_le (2 * (max 0 C₁ + (max 0 C₂ + (max 0 C₃ + (max 0 C₄ +
        (max 0 C₅ + max 0 C₆)))))) (show η / 2 < κ by linarith)).and
      ((eventually_two_rpow_le (2 * ((lbins e).card : ℝ)) (show η / 2 < η by linarith)).and
      (eventually_two_rpow_le (max 0 C₇) (show 10 * η < κ₇ by linarith))))))))).exists
  have hGood := LGood.mass hD (Real.rpow_nonneg (by norm_num) _) hκ (hP₁ i) (hP₂ i) (hP₃ i) (hP₄ i)
    (hP₅ i) (hP₆ i) hi_bad hi_mass
  obtain ⟨bb, hmass, θ₀, B₀, z₀, hG₀, hb₀⟩ := exists_bin hD.test.mass_le
    (meas_LGood hD.test hD.compact d a b e R₁ i) (measurable_lbin hD.test i e) (lbins e)
    (lbins_nonempty he0) (fun θ B z hG ↦ by
      obtain ⟨-, x1, x2, x3⟩ := hG.exps hD hi1 hi_frost
      exact lbin_mem hd hd5 hb ha4 h8 h4 he0 he1 x1 x2 x3)
    (Real.rpow_pos_of_pos (by norm_num) _) hi_bin hGood
  obtain ⟨-, x1, x2, x3⟩ := hG₀.exps hD hi1 hi_frost
  exact ⟨xD σ i z₀, xC σ i θ₀ z₀, xl σ i θ₀ B₀ z₀, (2 : ℝ)⁻¹ ^ i, _, _, _, hi_h0,
    lineScale_of_bin hD hi1 hε he hR₁ hR100 hRM hMK hK_bd hi_frost hi_ball (hP₇ i) hi_exc hb₀ hmass,
    by linarith [x1.1], by linarith [x1.2], by linarith [x2.1], by linarith [x2.2],
    by linarith [x3.1], by linarith [x3.2]⟩

end KPlane
