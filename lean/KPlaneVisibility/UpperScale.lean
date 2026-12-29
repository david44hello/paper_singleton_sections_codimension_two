-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.UpperLine
public import KPlaneVisibility.UpperHeavy
public import KPlaneVisibility.OneScaleDefs
public import KPlaneVisibility.Sampling

/-!
# Selecting the directions at one scale (Section 8.2)

The slopes with a large conditional average, made robust by a mollification in the slope variable.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-! ### Dyadic scale `h = 2^(-j/2)` and asymptotic bounds -/

private noncomputable def hOf (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℝ) / 2)

private lemma hOf_pos (j : ℕ) : 0 < hOf j :=
  Real.rpow_pos_of_pos two_pos _

private lemma hOf_lt_one {j : ℕ} (hj : 1 ≤ j) : hOf j < 1 := by
  refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
  have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  linarith

private lemma hOf_sq (j : ℕ) : hOf j ^ 2 = (2 : ℝ)⁻¹ ^ j := by
  unfold hOf
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have h1 : -(j : ℝ) / 2 * (2 : ℕ) = -(j : ℝ) := by push_cast; ring
  rw [h1, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

private lemma hOf_rpow (j : ℕ) (a : ℝ) : hOf j ^ a = (2 : ℝ) ^ (-(j : ℝ) * (a / 2)) := by
  unfold hOf
  rw [← Real.rpow_mul (by positivity)]
  congr 1; ring

private lemma sq_rpow {h a : ℝ} (hh : 0 < h) : (h ^ 2) ^ a = h ^ (2 * a) := by
  rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
  push_cast; rfl

private lemma tendsto_hOf_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun j : ℕ => hOf j ^ a) atTop (𝓝 0) := by
  have h_eq : (fun j : ℕ => hOf j ^ a) = fun j : ℕ => ((2 : ℝ) ^ (-(a / 2))) ^ j := by
    ext j
    rw [hOf_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [h_eq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))

private lemma eventually_hOf_lt {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∀ᶠ j : ℕ in atTop, hOf j < h₀ := by
  have ht : Tendsto hOf atTop (𝓝 0) := by
    simpa [Real.rpow_one] using tendsto_hOf_rpow zero_lt_one
  exact ht.eventually (gt_mem_nhds hh₀)

private lemma eventually_const_mul_hOf_le {C a : ℝ} (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, C * hOf j ^ a ≤ 1 := by
  have ht : Tendsto (fun j : ℕ => C * hOf j ^ a) atTop (𝓝 0) := by
    simpa using (tendsto_hOf_rpow ha).const_mul C
  exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => le_of_lt h

private lemma eventually_const_mul_hOf_pow_le {C a b : ℝ} (hab : b < a) :
    ∀ᶠ j : ℕ in atTop, C * hOf j ^ a ≤ hOf j ^ b := by
  filter_upwards [eventually_const_mul_hOf_le (C := C) (a := a - b) (sub_pos.mpr hab)] with j hj
  have hpos : 0 < hOf j := hOf_pos j
  calc C * hOf j ^ a
      = (C * hOf j ^ (a - b)) * hOf j ^ b := by
        rw [mul_assoc, ← Real.rpow_add hpos, sub_add_cancel]
    _ ≤ 1 * hOf j ^ b := mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hpos.le b)
    _ = hOf j ^ b := one_mul _

private lemma real_le_of_le_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b) (h : μ s ≤ ENNReal.ofReal a) :
    μ.real s ≤ b := by
  calc μ.real s = (μ s).toReal := rfl
    _ ≤ (ENNReal.ofReal b).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans (ENNReal.ofReal_le_ofReal hab))
    _ = b := ENNReal.toReal_ofReal hb

/-! ### Norms, dyadic cubes, and corners -/

private abbrev Ix (k m : ℕ) : Type := (Fin k → ℤ) × (Fin m → ℤ)

private lemma abs_apply_le_norm {n : ℕ} (x : E n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma norm_le_card_mul {n : ℕ} (x : E n) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i, |x i| ≤ s) : ‖x‖ ≤ (n : ℝ) * s := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  calc ∑ i : Fin n, ‖x i‖ ^ 2
      ≤ ∑ _i : Fin n, s ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (x i), h i]) (h i)
    _ = (n : ℝ) * s ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * s ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
    _ = ((n : ℝ) * s) ^ 2 := by ring

private noncomputable def corner (j : ℕ) (q : Ix (l + 1) m) : Z (l + 1) m :=
  (WithLp.toLp 2 (fun i : Fin (l + 1) => (q.1 i : ℝ) * (2 : ℝ)⁻¹ ^ j),
   WithLp.toLp 2 (fun i : Fin m => (q.2 i : ℝ) * (2 : ℝ)⁻¹ ^ j))

private lemma cell_corner (j : ℕ) (q : Ix (l + 1) m) : cell j (corner j q) = q := by
  have hpow : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change ⌊(2 : ℝ) ^ j * ((q.1 i : ℝ) * (2 : ℝ)⁻¹ ^ j)⌋ = q.1 i
    have h1 : (2 : ℝ) ^ j * ((q.1 i : ℝ) * (2 : ℝ)⁻¹ ^ j) = (q.1 i : ℝ) := by
      rw [mul_left_comm, hpow, mul_one]
    rw [h1, Int.floor_intCast]
  · change ⌊(2 : ℝ) ^ j * ((q.2 i : ℝ) * (2 : ℝ)⁻¹ ^ j)⌋ = q.2 i
    have h1 : (2 : ℝ) ^ j * ((q.2 i : ℝ) * (2 : ℝ)⁻¹ ^ j) = (q.2 i : ℝ) := by
      rw [mul_left_comm, hpow, mul_one]
    rw [h1, Int.floor_intCast]

private lemma corner_injective (j : ℕ) : Function.Injective (corner (l := l) (m := m) j) :=
  fun q₁ q₂ h => by simpa [cell_corner] using congrArg (cell j) h

private lemma norm_sub_corner_le {j : ℕ} {q : Ix (l + 1) m} {z : Z (l + 1) m}
    (hz : z ∈ cube j q) : ‖z - corner j q‖ ≤ ((l : ℝ) + 1 + m) * (2 : ℝ)⁻¹ ^ j := by
  have hpow : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hr : 0 < (2 : ℝ)⁻¹ ^ j := by positivity
  have hcell : cell j z = q := hz
  have h1 : ‖(z - corner j q).1‖ ≤ ((l + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j := by
    refine norm_le_card_mul _ hr.le fun i => ?_
    have hqi : ⌊(2 : ℝ) ^ j * z.1 i⌋ = q.1 i := congrFun (congrArg Prod.fst hcell) i
    have hlo : (q.1 i : ℝ) ≤ (2 : ℝ) ^ j * z.1 i := hqi ▸ Int.floor_le _
    have hhi : (2 : ℝ) ^ j * z.1 i < (q.1 i : ℝ) + 1 := hqi ▸ Int.lt_floor_add_one _
    have hlo' : (q.1 i : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ z.1 i := by
      have := mul_le_mul_of_nonneg_right hlo hr.le
      rwa [mul_right_comm, hpow, one_mul] at this
    have hhi' : z.1 i < (q.1 i : ℝ) * (2 : ℝ)⁻¹ ^ j + (2 : ℝ)⁻¹ ^ j := by
      have := mul_lt_mul_of_pos_right hhi hr
      rw [mul_right_comm, hpow, one_mul, add_mul, one_mul] at this
      exact this
    rw [Prod.fst_sub, PiLp.sub_apply]
    change |z.1 i - (q.1 i : ℝ) * (2 : ℝ)⁻¹ ^ j| ≤ (2 : ℝ)⁻¹ ^ j
    rw [abs_le]
    constructor <;> linarith
  have h2 : ‖(z - corner j q).2‖ ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ j := by
    refine norm_le_card_mul _ hr.le fun i => ?_
    have hqi : ⌊(2 : ℝ) ^ j * z.2 i⌋ = q.2 i := congrFun (congrArg Prod.snd hcell) i
    have hlo : (q.2 i : ℝ) ≤ (2 : ℝ) ^ j * z.2 i := hqi ▸ Int.floor_le _
    have hhi : (2 : ℝ) ^ j * z.2 i < (q.2 i : ℝ) + 1 := hqi ▸ Int.lt_floor_add_one _
    have hlo' : (q.2 i : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ z.2 i := by
      have := mul_le_mul_of_nonneg_right hlo hr.le
      rwa [mul_right_comm, hpow, one_mul] at this
    have hhi' : z.2 i < (q.2 i : ℝ) * (2 : ℝ)⁻¹ ^ j + (2 : ℝ)⁻¹ ^ j := by
      have := mul_lt_mul_of_pos_right hhi hr
      rw [mul_right_comm, hpow, one_mul, add_mul, one_mul] at this
      exact this
    rw [Prod.snd_sub, PiLp.sub_apply]
    change |z.2 i - (q.2 i : ℝ) * (2 : ℝ)⁻¹ ^ j| ≤ (2 : ℝ)⁻¹ ^ j
    rw [abs_le]
    constructor <;> linarith
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ hr.le)
    push_cast; linarith
  · refine h2.trans (mul_le_mul_of_nonneg_right ?_ hr.le)
    linarith

private lemma corner_sep {j : ℕ} {q q' : Ix (l + 1) m} (hne : q ≠ q') :
    (2 : ℝ)⁻¹ ^ j ≤ ‖corner j q - corner j q'‖ := by
  have hr : 0 ≤ (2 : ℝ)⁻¹ ^ j := by positivity
  by_cases h1 : q.1 ≠ q'.1
  · have ⟨i, hi⟩ : ∃ i, q.1 i ≠ q'.1 i := Function.ne_iff.mp h1
    have habs : (1 : ℝ) ≤ |(q.1 i : ℝ) - (q'.1 i : ℝ)| := by
      have hne' : q.1 i - q'.1 i ≠ 0 := sub_ne_zero.mpr hi
      have h1' : (1 : ℤ) ≤ |q.1 i - q'.1 i| := Int.one_le_abs hne'
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast h1'
    calc (2 : ℝ)⁻¹ ^ j = 1 * (2 : ℝ)⁻¹ ^ j := (one_mul _).symm
      _ ≤ |(q.1 i : ℝ) - (q'.1 i : ℝ)| * (2 : ℝ)⁻¹ ^ j := mul_le_mul_of_nonneg_right habs hr
      _ = |((q.1 i : ℝ) - (q'.1 i : ℝ)) * (2 : ℝ)⁻¹ ^ j| := by
          rw [abs_mul, abs_of_nonneg hr]
      _ = |(corner j q - corner j q').1 i| := by
          rw [Prod.fst_sub, PiLp.sub_apply]
          change |((q.1 i : ℝ) - (q'.1 i : ℝ)) * (2 : ℝ)⁻¹ ^ j| =
            |(q.1 i : ℝ) * (2 : ℝ)⁻¹ ^ j - (q'.1 i : ℝ) * (2 : ℝ)⁻¹ ^ j|
          rw [sub_mul]
      _ ≤ ‖(corner j q - corner j q').1‖ := abs_apply_le_norm _ i
      _ ≤ ‖corner j q - corner j q'‖ := norm_fst_le _
  · push_neg at h1
    have h2 : q.2 ≠ q'.2 := fun h2 => hne (Prod.ext h1 h2)
    have ⟨i, hi⟩ : ∃ i, q.2 i ≠ q'.2 i := Function.ne_iff.mp h2
    have habs : (1 : ℝ) ≤ |(q.2 i : ℝ) - (q'.2 i : ℝ)| := by
      have hne' : q.2 i - q'.2 i ≠ 0 := sub_ne_zero.mpr hi
      have h1' : (1 : ℤ) ≤ |q.2 i - q'.2 i| := Int.one_le_abs hne'
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast h1'
    calc (2 : ℝ)⁻¹ ^ j = 1 * (2 : ℝ)⁻¹ ^ j := (one_mul _).symm
      _ ≤ |(q.2 i : ℝ) - (q'.2 i : ℝ)| * (2 : ℝ)⁻¹ ^ j := mul_le_mul_of_nonneg_right habs hr
      _ = |((q.2 i : ℝ) - (q'.2 i : ℝ)) * (2 : ℝ)⁻¹ ^ j| := by
          rw [abs_mul, abs_of_nonneg hr]
      _ = |(corner j q - corner j q').2 i| := by
          rw [Prod.snd_sub, PiLp.sub_apply]
          change |((q.2 i : ℝ) - (q'.2 i : ℝ)) * (2 : ℝ)⁻¹ ^ j| =
            |(q.2 i : ℝ) * (2 : ℝ)⁻¹ ^ j - (q'.2 i : ℝ) * (2 : ℝ)⁻¹ ^ j|
          rw [sub_mul]
      _ ≤ ‖(corner j q - corner j q').2‖ := abs_apply_le_norm _ i
      _ ≤ ‖corner j q - corner j q'‖ := norm_snd_le _

private lemma floor_mem_Icc_of_abs_le {x B : ℝ} (h : |x| ≤ B) :
    ⌊x⌋ ∈ Finset.Icc (-(⌈B⌉ + 1)) (⌈B⌉ + 1) := by
  rw [Finset.mem_Icc]
  have h1 : -B ≤ x := (abs_le.mp h).1
  have h2 : x ≤ B := (abs_le.mp h).2
  have hB : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
  constructor
  · refine Int.le_floor.mpr ?_
    push_cast; linarith
  · have hlt : (⌊x⌋ : ℝ) < (⌈B⌉ + 1 : ℤ) := by
      push_cast; linarith [Int.floor_le x]
    exact le_of_lt (Int.cast_lt.mp hlt)

open scoped Classical in
private noncomputable def activeCubes (K : Set (Z (l + 1) m)) (B : ℝ) (j : ℕ) :
    Finset (Ix (l + 1) m) :=
  let N : ℤ := ⌈(2 : ℝ) ^ j * B⌉ + 1
  (Fintype.piFinset (fun _ : Fin (l + 1) => Finset.Icc (-N) N) ×ˢ
    Fintype.piFinset (fun _ : Fin m => Finset.Icc (-N) N)).filter
      fun q => (cube j q ∩ K).Nonempty

open scoped Classical in
private lemma mem_activeCubes_of_mem {K : Set (Z (l + 1) m)} {B : ℝ} {j : ℕ}
    (hKB : ∀ z ∈ K, ‖z‖ ≤ B) {z : Z (l + 1) m} (hz : z ∈ K) :
    cell j z ∈ activeCubes K B j := by
  unfold activeCubes
  rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  refine ⟨⟨fun i => floor_mem_Icc_of_abs_le ?_, fun i => floor_mem_Icc_of_abs_le ?_⟩,
    ⟨z, rfl, hz⟩⟩
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((abs_apply_le_norm z.1 i).trans ((norm_fst_le z).trans (hKB z hz))) (by positivity)
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((abs_apply_le_norm z.2 i).trans ((norm_snd_le z).trans (hKB z hz))) (by positivity)

open scoped Classical in
private lemma activeCubes_nonempty_inter {K : Set (Z (l + 1) m)} {B : ℝ} {j : ℕ}
    {q : Ix (l + 1) m} (hq : q ∈ activeCubes K B j) : (cube j q ∩ K).Nonempty := by
  unfold activeCubes at hq
  exact (Finset.mem_filter.mp hq).2

private lemma norm_corner_le_of_mem_activeCubes {K : Set (Z (l + 1) m)} {B : ℝ} {j : ℕ}
    (hKB : ∀ z ∈ K, ‖z‖ ≤ B) {q : Ix (l + 1) m} (hq : q ∈ activeCubes K B j) :
    ‖corner j q‖ ≤ B + ((l : ℝ) + 1 + m) := by
  obtain ⟨z, hzq, hzK⟩ := activeCubes_nonempty_inter hq
  have hr1 : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  calc ‖corner j q‖ = ‖z - (z - corner j q)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖z‖ + ‖z - corner j q‖ := norm_sub_le _ _
    _ ≤ B + ((l : ℝ) + 1 + m) * (2 : ℝ)⁻¹ ^ j := add_le_add (hKB z hzK) (norm_sub_corner_le hzq)
    _ ≤ B + ((l : ℝ) + 1 + m) * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hr1 (by positivity))
    _ = B + ((l : ℝ) + 1 + m) := by rw [mul_one]

/-! ### Measurability of cubes and `wbox`, and sums of cube masses -/

private lemma measurable_cell_loc (j : ℕ) : Measurable (cell (k := l + 1) (m := m) j) := by
  unfold cell
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_) (measurable_pi_iff.mpr fun i => ?_)
  · exact Int.measurable_floor.comp
      (((continuous_apply i).comp ((EuclideanSpace.equiv (Fin (l + 1)) ℝ).continuous.comp
        continuous_fst)).measurable.const_mul _)
  · exact Int.measurable_floor.comp
      (((continuous_apply i).comp ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp
        continuous_snd)).measurable.const_mul _)

private lemma measurableSet_cube_loc (j : ℕ) (q : Ix (l + 1) m) :
    MeasurableSet (cube (k := l + 1) (m := m) j q) :=
  measurable_cell_loc j (measurableSet_singleton q)

private lemma measurableSet_wbox (l : ℕ) : MeasurableSet (wbox l) := by
  have h : wbox l = ⋂ i : Fin l, {w : E l | |w i| ≤ 1} := by
    ext w; simp [wbox]
  rw [h]
  refine (isClosed_iInter fun i => isClosed_le
    (continuous_abs.comp ((continuous_apply i).comp (EuclideanSpace.equiv (Fin l) ℝ).continuous))
    continuous_const).measurableSet

private lemma sum_measureReal_cube_eq {μ : Measure (Z (l + 1) m)} [IsFiniteMeasure μ]
    (j : ℕ) (F : Finset (Z (l + 1) m))
    (hinj : Set.InjOn (cell j) (F : Set (Z (l + 1) m))) :
    ∑ y ∈ F, μ.real (cube j (cell j y)) = μ.real (⋃ y ∈ F, cube j (cell j y)) := by
  have hdisj : (F : Set (Z (l + 1) m)).PairwiseDisjoint (fun y => cube j (cell j y)) := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne (hinj hy₁ hy₂ (hz₁.symm.trans hz₂))
  have hmeas : ∀ y ∈ F, MeasurableSet (cube j (cell j y)) := fun y _ =>
    measurableSet_cube_loc j (cell j y)
  rw [Measure.real, measure_biUnion_finset hdisj hmeas,
    ENNReal.toReal_sum (fun y _ => measure_ne_top μ _)]
  rfl

/-! ### Bounds on `PA`, `slope`, and `quot` -/

private lemma continuous_PA_loc (A : Mat (l + 1) m) : Continuous (PA A) :=
  continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)

private lemma PA_add (A : Mat (l + 1) m) (z w : Z (l + 1) m) :
    PA A (z + w) = PA A z + PA A w := by
  simp only [PA, Prod.snd_add, Prod.fst_add, map_add]
  abel

private lemma PA_sub (A : Mat (l + 1) m) (z w : Z (l + 1) m) :
    PA A (z - w) = PA A z - PA A w := by
  simp only [PA, Prod.snd_sub, Prod.fst_sub, map_sub]
  abel

private lemma toEuclideanLin_apply_eq (A : Mat (l + 1) m) (u : E (l + 1)) (i : Fin m) :
    (Matrix.toEuclideanLin A u) i = ∑ j : Fin (l + 1), A i j * u j := by
  let b₁ := (EuclideanSpace.basisFun (Fin (l + 1)) ℝ).toBasis
  let b₂ := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have h1 : ∀ j, b₁.equivFun u j = u j := fun j => by
    simp [b₁, Module.Basis.equivFun_apply]
  have h1' : ∀ j, b₁.repr u j = u j := fun j => by
    rw [← Module.Basis.equivFun_apply]; exact h1 j
  have h2 : ∀ y : E m, y i = b₂.equivFun y i := fun y => by
    simp [b₂, Module.Basis.equivFun_apply]
  have hlhs : b₂.equivFun (Matrix.toLin b₁ b₂ A u) i = Matrix.mulVec A (⇑(b₁.repr u)) i := by
    rw [Matrix.toLin_apply, map_sum, Finset.sum_apply]
    have hterm : ∀ j : Fin m,
        b₂.equivFun (Matrix.mulVec A (⇑(b₁.repr u)) j • b₂ j) i =
          if j = i then Matrix.mulVec A (⇑(b₁.repr u)) j else 0 := by
      intro j
      rw [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    simp_rw [hterm]
    simp
  rw [h2]
  change b₂.equivFun (Matrix.toLin b₁ b₂ A u) i = _
  rw [hlhs]
  simp only [Matrix.mulVec, dotProduct, h1']

private lemma norm_PA_le (A : Mat (l + 1) m) (hA : A ∈ box (l + 1) m 1) (z : Z (l + 1) m) :
    ‖PA A z‖ ≤ (1 + (m : ℝ) * ((l : ℝ) + 1)) * ‖z‖ := by
  have hlin : ‖Matrix.toEuclideanLin A z.1‖ ≤ (m : ℝ) * ((l : ℝ) + 1) * ‖z‖ := by
    rw [mul_assoc]
    refine norm_le_card_mul _ (by positivity) fun i => ?_
    rw [toEuclideanLin_apply_eq]
    calc |∑ j : Fin (l + 1), A i j * z.1 j|
        ≤ ∑ j : Fin (l + 1), |A i j * z.1 j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (l + 1), ‖z‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          calc |A i j| * |z.1 j| ≤ 1 * ‖z‖ :=
                mul_le_mul (hA i j) ((abs_apply_le_norm z.1 j).trans (norm_fst_le z))
                  (abs_nonneg _) zero_le_one
            _ = ‖z‖ := one_mul _
      _ = ((l : ℝ) + 1) * ‖z‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  calc ‖PA A z‖ = ‖z.2 - Matrix.toEuclideanLin A z.1‖ := rfl
    _ ≤ ‖z.2‖ + ‖Matrix.toEuclideanLin A z.1‖ := norm_sub_le _ _
    _ ≤ ‖z‖ + (m : ℝ) * ((l : ℝ) + 1) * ‖z‖ := add_le_add (norm_snd_le z) hlin
    _ = (1 + (m : ℝ) * ((l : ℝ) + 1)) * ‖z‖ := by ring

private lemma continuous_mat_entry {k m : ℕ} (i : Fin m) (j : Fin k) :
    Continuous (fun A : Mat k m => A i j) :=
  (continuous_apply j).comp (continuous_apply i : Continuous fun A : Mat k m => A i)

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_slope_loc : Continuous (fun p : Mat (l + 1) m × E l => slope p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  refine Continuous.add ((continuous_mat_entry i 0).comp continuous_fst)
    (continuous_sum_finset Finset.univ (fun (j : Fin l) (p : Mat (l + 1) m × E l) =>
      p.1 i j.succ * p.2 j) fun j _ => ?_)
  exact ((continuous_mat_entry i j.succ).comp continuous_fst).mul
    ((continuous_apply j).comp ((EuclideanSpace.equiv (Fin l) ℝ).continuous.comp continuous_snd))

private lemma abs_slope_apply_le {A : Mat (l + 1) m} (hA : A ∈ box (l + 1) m 1)
    {w : E l} (hw : w ∈ wbox l) (i : Fin m) : |slope A w i| ≤ (l : ℝ) + 1 := by
  change |A i 0 + ∑ j : Fin l, A i j.succ * w j| ≤ (l : ℝ) + 1
  calc |A i 0 + ∑ j : Fin l, A i j.succ * w j|
      ≤ |A i 0| + |∑ j : Fin l, A i j.succ * w j| := abs_add_le _ _
    _ ≤ 1 + ∑ j : Fin l, |A i j.succ * w j| :=
        add_le_add (hA i 0) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ 1 + ∑ _j : Fin l, (1 : ℝ) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        calc |A i j.succ| * |w j| ≤ 1 * 1 :=
              mul_le_mul (hA i j.succ) (hw j) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (l : ℝ) + 1 := by simp [Finset.sum_const]; ring

private lemma norm_slope_le {A : Mat (l + 1) m} (hA : A ∈ box (l + 1) m 1)
    {w : E l} (hw : w ∈ wbox l) : ‖slope A w‖ ≤ (m : ℝ) * ((l : ℝ) + 1) :=
  norm_le_card_mul _ (by positivity) (abs_slope_apply_le hA hw)

private lemma quot_add (w : E l) (v : E m) (z₁ z₂ : Z (l + 1) m) :
    quot w v (z₁ + z₂) = quot w v z₁ + quot w v z₂ := by
  refine Prod.ext ?_ ?_
  · ext i
    change (z₁ + z₂).1 i.succ - (z₁ + z₂).1 0 * w i =
      (quot w v z₁ + quot w v z₂).1 i
    rw [Prod.fst_add, Prod.fst_add, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply]
    change z₁.1 i.succ + z₂.1 i.succ - (z₁.1 0 + z₂.1 0) * w i =
      (z₁.1 i.succ - z₁.1 0 * w i) + (z₂.1 i.succ - z₂.1 0 * w i)
    ring
  · simp only [quot, Prod.snd_add, Prod.fst_add, PiLp.add_apply, add_smul]
    abel

private lemma norm_quot_le {w : E l} (hw : w ∈ wbox l) {v : E m} {Bv : ℝ} (hBv : 0 ≤ Bv)
    (hv : ‖v‖ ≤ Bv) (z : Z (l + 1) m) :
    ‖quot w v z‖ ≤ (2 * (l : ℝ) + 1 + Bv) * ‖z‖ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have h1 : ‖(quot w v z).1‖ ≤ (l : ℝ) * (2 * ‖z‖) := by
      refine norm_le_card_mul _ (by positivity) fun i => ?_
      change |z.1 i.succ - z.1 0 * w i| ≤ 2 * ‖z‖
      calc |z.1 i.succ - z.1 0 * w i|
          ≤ |z.1 i.succ| + |z.1 0 * w i| := abs_sub _ _
        _ = |z.1 i.succ| + |z.1 0| * |w i| := by rw [abs_mul]
        _ ≤ ‖z‖ + ‖z‖ * 1 := by
            refine add_le_add ((abs_apply_le_norm z.1 i.succ).trans (norm_fst_le z)) ?_
            exact mul_le_mul ((abs_apply_le_norm z.1 0).trans (norm_fst_le z)) (hw i)
              (abs_nonneg _) (norm_nonneg z)
        _ = 2 * ‖z‖ := by ring
    calc ‖(quot w v z).1‖ ≤ (2 * (l : ℝ)) * ‖z‖ := by linarith
      _ ≤ (2 * (l : ℝ) + 1 + Bv) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
  · have h2 : ‖(quot w v z).2‖ ≤ (1 + Bv) * ‖z‖ := by
      change ‖z.2 - z.1 0 • v‖ ≤ (1 + Bv) * ‖z‖
      calc ‖z.2 - z.1 0 • v‖
          ≤ ‖z.2‖ + ‖z.1 0 • v‖ := norm_sub_le _ _
        _ = ‖z.2‖ + |z.1 0| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖z‖ + ‖z‖ * Bv :=
            add_le_add (norm_snd_le z)
              (mul_le_mul ((abs_apply_le_norm z.1 0).trans (norm_fst_le z)) hv
                (norm_nonneg v) (norm_nonneg z))
        _ = (1 + Bv) * ‖z‖ := by ring
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))

private lemma lineTube_subset_cubes {K : Set (Z (l + 1) m)} {B R : ℝ} {j : ℕ}
    (hKB : ∀ z ∈ K, ‖z‖ ≤ B)
    (hR : (2 * (2 * (l : ℝ) + 1 + (m : ℝ) * ((l : ℝ) + 1)) + 1) * ((l : ℝ) + 1 + m) ≤ R)
    {A : Mat (l + 1) m} (hA : A ∈ box (l + 1) m 1) {w : E l} (hw : w ∈ wbox l)
    {q : Ix (l + 1) m} {z : Z (l + 1) m} (hz : z ∈ cube j q) :
    lineTube w (slope A w) z (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j) ∩ K ⊆
      ⋃ y ∈ ((activeCubes K B j).image (corner j)).filter
        (fun y => ‖quot w (slope A w) (y - corner j q)‖ ≤ R * (2 : ℝ)⁻¹ ^ j),
        cube j (cell j y) := by
  intro z' ⟨hz't, hz'K⟩
  let q' := cell j z'
  let y := corner j q'
  have hq' : q' ∈ activeCubes K B j := mem_activeCubes_of_mem hKB hz'K
  have hyX : y ∈ (activeCubes K B j).image (corner j) := Finset.mem_image_of_mem _ hq'
  have hcelly : cell j y = q' := cell_corner j q'
  have hr : 0 ≤ (2 : ℝ)⁻¹ ^ j := by positivity
  let Cq : ℝ := 2 * (l : ℝ) + 1 + (m : ℝ) * ((l : ℝ) + 1)
  have hCq : 0 ≤ Cq := by positivity
  have hv : ‖slope A w‖ ≤ (m : ℝ) * ((l : ℝ) + 1) := norm_slope_le hA hw
  have hdecomp : y - corner j q = (y - z') + (z' - z) + (z - corner j q) := by abel
  have hquot_bd : ‖quot w (slope A w) (y - corner j q)‖ ≤ R * (2 : ℝ)⁻¹ ^ j := by
    rw [hdecomp, quot_add, quot_add]
    have h1 : ‖quot w (slope A w) (y - z')‖ ≤ Cq * (((l : ℝ) + 1 + m) * (2 : ℝ)⁻¹ ^ j) := by
      refine (norm_quot_le hw (by positivity) hv (y - z')).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (norm_sub_corner_le (rfl : z' ∈ cube j q')) hCq
    have h2 : ‖quot w (slope A w) (z' - z)‖ ≤ ((l : ℝ) + 1 + m) * (2 : ℝ)⁻¹ ^ j := by
      have : ‖quot w (slope A w) (z' - z)‖ ≤ ((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j := hz't
      linarith
    have h3 : ‖quot w (slope A w) (z - corner j q)‖ ≤
        Cq * (((l : ℝ) + 1 + m) * (2 : ℝ)⁻¹ ^ j) :=
      (norm_quot_le hw (by positivity) hv (z - corner j q)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_corner_le hz) hCq)
    calc ‖quot w (slope A w) (y - z') + quot w (slope A w) (z' - z) +
            quot w (slope A w) (z - corner j q)‖
        ≤ ‖quot w (slope A w) (y - z') + quot w (slope A w) (z' - z)‖ +
            ‖quot w (slope A w) (z - corner j q)‖ := norm_add_le _ _
      _ ≤ ‖quot w (slope A w) (y - z')‖ + ‖quot w (slope A w) (z' - z)‖ +
            ‖quot w (slope A w) (z - corner j q)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (2 * Cq + 1) * ((l : ℝ) + 1 + m) * (2 : ℝ)⁻¹ ^ j := by linarith
      _ ≤ R * (2 : ℝ)⁻¹ ^ j := mul_le_mul_of_nonneg_right hR hr
  refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨hyX, hquot_bd⟩) ?_
  rw [hcelly]
  exact rfl

/-! ### Slope grid on `E m` -/

private noncomputable def sCorner (h : ℝ) (p : Fin m → ℤ) : E m :=
  WithLp.toLp 2 fun i : Fin m => (p i : ℝ) * (h / (m : ℝ))

private noncomputable def sCell (h : ℝ) (v : E m) : Fin m → ℤ :=
  fun i : Fin m => ⌊(m : ℝ) / h * v i⌋

private noncomputable def sGridBox (l m : ℕ) (h : ℝ) : Finset (Fin m → ℤ) :=
  let N : ℤ := ⌈((l : ℝ) + 3) * (m : ℝ) / h⌉ + 1
  Fintype.piFinset fun _ : Fin m => Finset.Icc (-N) N

private lemma norm_sub_sCorner_sCell_le (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h) (v : E m) :
    ‖v - sCorner h (sCell h v)‖ ≤ h := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ha : 0 < h / (m : ℝ) := div_pos hh hm0
  have hinv : (m : ℝ) / h * (h / (m : ℝ)) = 1 := by field_simp
  have hle : ‖v - sCorner h (sCell h v)‖ ≤ (m : ℝ) * (h / (m : ℝ)) := by
    refine norm_le_card_mul _ ha.le fun i => ?_
    have hlo : (sCell h v i : ℝ) ≤ (m : ℝ) / h * v i := Int.floor_le _
    have hhi : (m : ℝ) / h * v i < (sCell h v i : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo' : (sCell h v i : ℝ) * (h / (m : ℝ)) ≤ v i := by
      have := mul_le_mul_of_nonneg_right hlo ha.le
      rwa [mul_right_comm, hinv, one_mul] at this
    have hhi' : v i < (sCell h v i : ℝ) * (h / (m : ℝ)) + h / (m : ℝ) := by
      have := mul_lt_mul_of_pos_right hhi ha
      rw [mul_right_comm, hinv, one_mul, add_mul, one_mul] at this
      exact this
    rw [PiLp.sub_apply]
    change |v i - (sCell h v i : ℝ) * (h / (m : ℝ))| ≤ h / (m : ℝ)
    rw [abs_le]
    constructor <;> linarith
  have hmul : (m : ℝ) * (h / (m : ℝ)) = h := by field_simp
  linarith

private lemma sCorner_sep (hm : 1 ≤ m) {h R : ℝ} (hh : 0 < h) (hRm : (m : ℝ) ≤ R)
    {p p' : Fin m → ℤ} (hne : p ≠ p') :
    R⁻¹ * h ≤ ‖sCorner h p - sCorner h p'‖ := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ha : 0 < h / (m : ℝ) := div_pos hh hm0
  have ⟨i, hi⟩ : ∃ i, p i ≠ p' i := Function.ne_iff.mp hne
  have habs : (1 : ℝ) ≤ |(p i : ℝ) - (p' i : ℝ)| := by
    have hne' : p i - p' i ≠ 0 := sub_ne_zero.mpr hi
    have h1' : (1 : ℤ) ≤ |p i - p' i| := Int.one_le_abs hne'
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast h1'
  have hRm' : R⁻¹ * h ≤ h / (m : ℝ) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hm0 hRm) hh.le
  calc R⁻¹ * h ≤ h / (m : ℝ) := hRm'
    _ = 1 * (h / (m : ℝ)) := (one_mul _).symm
    _ ≤ |(p i : ℝ) - (p' i : ℝ)| * (h / (m : ℝ)) := mul_le_mul_of_nonneg_right habs ha.le
    _ = |((p i : ℝ) - (p' i : ℝ)) * (h / (m : ℝ))| := by
        rw [abs_mul, abs_of_nonneg ha.le]
    _ = |(sCorner h p - sCorner h p') i| := by
        rw [PiLp.sub_apply]
        change |((p i : ℝ) - (p' i : ℝ)) * (h / (m : ℝ))| =
          |(p i : ℝ) * (h / (m : ℝ)) - (p' i : ℝ) * (h / (m : ℝ))|
        rw [sub_mul]
    _ ≤ ‖sCorner h p - sCorner h p'‖ := abs_apply_le_norm _ i

private lemma sCorner_overlap_card (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h) (u : E m)
    (F : Finset (Fin m → ℤ)) :
    (F.filter (fun p => ‖u - sCorner h p‖ ≤ 2 * h)).card ≤ (4 * m + 1) ^ m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmh : 0 < (m : ℝ) / h := div_pos hm0 hh
  have hinv : (h / (m : ℝ)) * ((m : ℝ) / h) = 1 := by field_simp
  let B : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun i : Fin m =>
      Finset.Icc (⌊(m : ℝ) / h * u i⌋ - 2 * (m : ℤ)) (⌊(m : ℝ) / h * u i⌋ + 2 * (m : ℤ))
  have hsub : F.filter (fun p => ‖u - sCorner h p‖ ≤ 2 * h) ⊆ B := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi : |u i - (p i : ℝ) * (h / (m : ℝ))| ≤ 2 * h := by
      have := (abs_apply_le_norm (u - sCorner h p) i).trans hp.2
      rw [PiLp.sub_apply] at this
      exact this
    have hi' : |(m : ℝ) / h * u i - (p i : ℝ)| ≤ 2 * (m : ℝ) := by
      have h1 : |(u i - (p i : ℝ) * (h / (m : ℝ))) * ((m : ℝ) / h)| ≤ 2 * h * ((m : ℝ) / h) := by
        rw [abs_mul, abs_of_nonneg hmh.le]
        exact mul_le_mul_of_nonneg_right hi hmh.le
      have h2 : (u i - (p i : ℝ) * (h / (m : ℝ))) * ((m : ℝ) / h) =
          (m : ℝ) / h * u i - (p i : ℝ) := by
        rw [sub_mul, mul_assoc, hinv, mul_one, mul_comm (u i)]
      have h3 : 2 * h * ((m : ℝ) / h) = 2 * (m : ℝ) := by field_simp
      rwa [h2, h3] at h1
    have hlo_fl : (⌊(m : ℝ) / h * u i⌋ : ℝ) ≤ (m : ℝ) / h * u i := Int.floor_le _
    have hhi_fl : (m : ℝ) / h * u i < (⌊(m : ℝ) / h * u i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    constructor
    · have : ((⌊(m : ℝ) / h * u i⌋ - 2 * (m : ℤ) : ℤ) : ℝ) ≤ (p i : ℝ) := by
        push_cast; linarith [(abs_le.mp hi').2]
      exact Int.cast_le.mp this
    · have : (p i : ℝ) < ((⌊(m : ℝ) / h * u i⌋ + 2 * (m : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; linarith [(abs_le.mp hi').1]
      exact Int.lt_add_one_iff.mp (Int.cast_lt.mp this)
  calc (F.filter (fun p => ‖u - sCorner h p‖ ≤ 2 * h)).card
      ≤ B.card := Finset.card_le_card hsub
    _ = ∏ i : Fin m, (Finset.Icc (⌊(m : ℝ) / h * u i⌋ - 2 * (m : ℤ))
          (⌊(m : ℝ) / h * u i⌋ + 2 * (m : ℤ))).card := Fintype.card_piFinset _
    _ = ∏ _i : Fin m, (4 * m + 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Int.card_Icc]
        omega
    _ = (4 * m + 1) ^ m := by simp

/-! ### Constructions of `f`, `S`, and `G` -/

open scoped Classical in
private noncomputable def cubeMass (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m))
    (j : ℕ) (X : Finset (Z (l + 1) m)) (x : Z (l + 1) m) (A : Mat (l + 1) m) : ℝ :=
  if x ∈ X then (σ A).real (cube j (cell j x)) else 0

open scoped Classical in
private noncomputable def slopeIdx (l m : ℕ) (h thresh : ℝ) (f : Z (l + 1) m → Mat (l + 1) m → ℝ)
    (x : Z (l + 1) m) (w : E l) : Finset (Fin m → ℤ) :=
  if w ∈ wbox l then
    (sGridBox l m h).filter (fun p =>
      thresh ≤ ∫ B in {B : Mat (l + 1) m | ‖slope B w - sCorner h p‖ ≤ 2 * h}, f x B)
  else ∅

open scoped Classical in
private noncomputable def slopeSet (l m : ℕ) (h thresh : ℝ) (f : Z (l + 1) m → Mat (l + 1) m → ℝ)
    (x : Z (l + 1) m) (w : E l) : Finset (E m) :=
  (slopeIdx l m h thresh f x w).image (sCorner h)

private def goodSet (l m : ℕ) (R ε h : ℝ) (X : Finset (Z (l + 1) m))
    (f : Z (l + 1) m → Mat (l + 1) m → ℝ) (S : Z (l + 1) m → E l → Finset (E m))
    (x : Z (l + 1) m) : Set (Mat (l + 1) m × E l) :=
  {q : Mat (l + 1) m × E l |
    q.2 ∈ wbox l ∧
    (∃ c ∈ S x q.2, ‖slope q.1 q.2 - c‖ ≤ h) ∧
    h ^ ((l : ℝ) + 2 * m + ε) ≤
      ∑ y ∈ X with ‖quot q.2 (slope q.1 q.2) (y - x)‖ ≤ R * h ^ 2, f y q.1}

/-! ### Measure-theoretic and Schwartz-mollifier helper lemmas -/

private lemma box_eq_pi (k m : ℕ) (b : ℝ) :
    box k m b = Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin k => Set.Icc (-b) b := by
  ext A
  change (∀ i j, |A i j| ≤ b) ↔ ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, A i j ∈ Set.Icc (-b) b
  simp only [Set.mem_univ, forall_const, Set.mem_Icc, abs_le]

private lemma isCompact_box (k m : ℕ) (b : ℝ) : IsCompact (box k m b) := by
  rw [box_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

private lemma volume_box_lt_top (k m : ℕ) (b : ℝ) : volume (box k m b) < ⊤ := by
  haveI : IsFiniteMeasureOnCompacts (volume : Measure (Mat k m)) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin m → Fin k → ℝ)))
  exact (isCompact_box k m b).measure_lt_top

private lemma isCompact_wbox (l : ℕ) : IsCompact (wbox l) := by
  have h : wbox l = (EuclideanSpace.equiv (Fin l) ℝ).symm ''
      Set.univ.pi (fun _ : Fin l => Set.Icc (-1 : ℝ) 1) := by
    ext w
    simp only [wbox, mem_setOf_eq, mem_image, mem_univ_pi, mem_Icc, ← abs_le]
    constructor
    · intro hw
      exact ⟨EuclideanSpace.equiv (Fin l) ℝ w, hw,
        (EuclideanSpace.equiv (Fin l) ℝ).symm_apply_apply w⟩
    · rintro ⟨x, hx, rfl⟩ i
      simpa using hx i
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (EuclideanSpace.equiv (Fin l) ℝ).symm.continuous

private lemma volume_wbox_lt_top (l : ℕ) : volume (wbox l) < ⊤ :=
  (isCompact_wbox l).measure_lt_top

private lemma volume_wbox_pos (l : ℕ) : 0 < volume (wbox l) := by
  have hsub : Metric.ball (0 : E l) 1 ⊆ wbox l := fun w hw i => by
    have h1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact (abs_apply_le_norm w i).trans h1.le
  exact lt_of_lt_of_le
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one))
    (measure_mono hsub)

private lemma sCell_slope_mem_sGridBox (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h)
    {A : Mat (l + 1) m} (hA : A ∈ box (l + 1) m 1) {w : E l} (hw : w ∈ wbox l) :
    sCell h (slope A w) ∈ sGridBox l m h := by
  unfold sGridBox sCell
  rw [Fintype.mem_piFinset]
  intro i
  refine floor_mem_Icc_of_abs_le ?_
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [abs_mul, abs_of_nonneg (div_nonneg hm0.le hh.le)]
  calc (m : ℝ) / h * |slope A w i|
      ≤ (m : ℝ) / h * ((l : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (abs_slope_apply_le hA hw i) (div_nonneg hm0.le hh.le)
    _ ≤ (m : ℝ) / h * ((l : ℝ) + 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hm0.le hh.le)
    _ = ((l : ℝ) + 3) * (m : ℝ) / h := by ring

private lemma integrable_of_box_bound (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (hgb : ∃ B, ∀ A, g A ≤ B)
    (hgc : ∀ A, A ∉ box (l + 1) m 1 → g A = 0) :
    Integrable g := by
  obtain ⟨B, hB⟩ := hgb
  have hint_ind : Integrable ((box (l + 1) m 1).indicator fun _ => max B 0) :=
    (integrableOn_const (C := max B 0) (hs := (volume_box_lt_top (l + 1) m 1).ne)).integrable_indicator
      (isCompact_box (l + 1) m 1).measurableSet
  refine hint_ind.mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun A => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg0 A)]
  by_cases hA : A ∈ box (l + 1) m 1
  · simp only [Set.indicator, if_pos hA]
    exact (hB A).trans (le_max_left B 0)
  · simp [Set.indicator, hA, hgc A hA]

private lemma norm_iteratedFDeriv_comp_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) :
    ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (L : F →L[ℝ] G) (f : SchwartzMap E F) (x : E),
      ‖iteratedFDeriv ℝ n (fun y => L (f y)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n f x‖ := by
  induction n with
  | zero =>
    intro F G _ _ _ _ L f x
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero]
    exact L.le_opNorm (f x)
  | succ n ih =>
    intro F G _ _ _ _ L f x
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
    have hfderiv_eq : fderiv ℝ (fun y => L (f y)) =
        fun y => ContinuousLinearMap.compL ℝ E F G L (SchwartzMap.fderivCLM ℝ E F f y) := by
      funext y
      exact (L.hasFDerivAt.comp y (f.differentiable y).hasFDerivAt).fderiv
    rw [hfderiv_eq]
    have h1 := ih (ContinuousLinearMap.compL ℝ E F G L) (SchwartzMap.fderivCLM ℝ E F f) x
    have hnorm : ‖ContinuousLinearMap.compL ℝ E F G L‖ ≤ ‖L‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun T => L.opNorm_comp_le T
    exact h1.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

open scoped FourierTransform in
private lemma exists_mollifier (m : ℕ) :
    ∃ (ψ : SchwartzMap (E m) ℝ) (a : ℝ), 0 < a ∧
      ∀ τ : E m, ‖τ‖ ≤ a →
        ∫ v, Complex.exp (-(inner ℝ v τ : ℝ) * Complex.I) * (ψ v : ℂ) = 1 := by
  let b : ContDiffBump (0 : E m) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_supp : HasCompactSupport (fun x : E m => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let φ : SchwartzMap (E m) ℂ :=
    hb_supp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let ψℂ : SchwartzMap (E m) ℂ := 𝓕⁻ φ
  have hchar : ∀ (t : ℝ) (z : ℂ),
      Real.fourierChar t • z = Complex.exp (↑(2 * Real.pi * t) * Complex.I) * z := by
    intro t z
    have h1 : Real.fourierChar t • z = (Real.fourierChar t : ℂ) * z := by
      change (Real.fourierChar t : ℂ) • z = (Real.fourierChar t : ℂ) * z
      exact smul_eq_mul _ _
    rw [h1]
    congr 1
  have hψℂ_im : ∀ v : E m, (ψℂ v).im = 0 := by
    intro v
    have hval : ψℂ v =
        ∫ ξ : E m, Complex.exp (↑(2 * Real.pi * inner ℝ ξ v) * Complex.I) * (b ξ : ℂ) := by
      change (𝓕⁻ φ) v = _
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hchar]
      rfl
    rw [hval]
    have hint : Integrable (fun ξ : E m =>
        Complex.exp (↑(2 * Real.pi * inner ℝ ξ v) * Complex.I) * (b ξ : ℂ)) := by
      have hφ_int : Integrable (fun ξ : E m => ‖φ ξ‖) volume := φ.integrable.norm
      refine hφ_int.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
      · exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul
          (Complex.continuous_ofReal.comp (b.contDiff (n := 0)).continuous)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact le_rfl
    have him : (∫ ξ : E m,
        Complex.exp (↑(2 * Real.pi * inner ℝ ξ v) * Complex.I) * (b ξ : ℂ)).im =
        ∫ ξ : E m, (Complex.exp (↑(2 * Real.pi * inner ℝ ξ v) * Complex.I) * (b ξ : ℂ)).im :=
      (Complex.imCLM.integral_comp_comm hint).symm
    rw [him]
    have hpt : ∀ ξ : E m,
        (Complex.exp (↑(2 * Real.pi * inner ℝ ξ v) * Complex.I) * (b ξ : ℂ)).im =
        Real.sin (2 * Real.pi * inner ℝ ξ v) * b ξ := by
      intro ξ
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.exp_ofReal_mul_I_im]
    simp_rw [hpt]
    let g : E m → ℝ := fun ξ => Real.sin (2 * Real.pi * inner ℝ ξ v) * b ξ
    have hneg : ∫ ξ : E m, g (-ξ) = ∫ ξ : E m, g ξ :=
      MeasureTheory.integral_neg_eq_self g volume
    have hodd : ∀ ξ : E m, g (-ξ) = -g ξ := by
      intro ξ
      dsimp only [g]
      rw [inner_neg_left, mul_neg, Real.sin_neg, b.neg, neg_mul]
    have hneg2 : ∫ ξ : E m, g (-ξ) = -(∫ ξ : E m, g ξ) := by
      simp_rw [hodd]
      exact integral_neg g
    change ∫ ξ : E m, g ξ = 0
    linarith
  let ψ : SchwartzMap (E m) ℝ :=
    { toFun := fun x => Complex.reCLM (ψℂ x)
      smooth' := Complex.reCLM.contDiff.comp ψℂ.smooth'
      decay' := fun k n => by
        obtain ⟨C, hC⟩ := ψℂ.decay' k n
        refine ⟨‖Complex.reCLM‖ * C, fun x => ?_⟩
        have h1 := norm_iteratedFDeriv_comp_clm n Complex.reCLM ψℂ x
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => Complex.reCLM (ψℂ y)) x‖
            ≤ ‖x‖ ^ k * (‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ n ψℂ x‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ‖Complex.reCLM‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n ψℂ x‖) := by ring
          _ ≤ ‖Complex.reCLM‖ * C := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _) }
  refine ⟨ψ, 2 * Real.pi, by positivity, fun τ hτ => ?_⟩
  let ξ : E m := (2 * Real.pi)⁻¹ • τ
  have hξ_norm : ‖ξ‖ ≤ 1 := by
    dsimp only [ξ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
    calc (2 * Real.pi)⁻¹ * ‖τ‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left hτ (inv_nonneg.mpr (by positivity))
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hψ_eq : ∀ v : E m, (ψ v : ℂ) = ψℂ v := fun v => by
    apply Complex.ext
    · rfl
    · simp [hψℂ_im v]
  have hinv : 𝓕 ψℂ = φ := FourierInvPair.fourier_fourierInv_eq φ
  have hfour : (𝓕 ψℂ) ξ = φ ξ := congrArg (fun f => f ξ) hinv
  have hφξ : φ ξ = 1 := by
    change (b ξ : ℂ) = 1
    rw [b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ_norm)]
    simp
  have hint_eq : ∫ v : E m, Complex.exp (-(inner ℝ v τ : ℝ) * Complex.I) * (ψ v : ℂ) =
      (𝓕 ψℂ) ξ := by
    rw [SchwartzMap.fourier_coe]
    change _ = ∫ v : E m, Real.fourierChar (-inner ℝ v ξ) • ψℂ v
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [hchar, hψ_eq v]
    have hterm : Complex.exp (-(inner ℝ v τ : ℝ) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * -inner ℝ v ξ) * Complex.I) := by
      congr 1
      have hinner : 2 * Real.pi * -inner ℝ v ξ = -inner ℝ v τ := by
        dsimp only [ξ]
        rw [inner_smul_right]
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi]
      rw [hinner]
      push_cast
      ring
    rw [hterm]
  rw [hint_eq, hfour, hφξ]

private lemma schwartz_decay_bound (ψ : SchwartzMap (E m) ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E m, ‖u‖ ^ L * |ψ u| ≤ C := by
  obtain ⟨C, hC⟩ := ψ.decay' L 0
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun u => ?_⟩
  have hu := hC u
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hu
  exact hu.trans (le_max_left C 1)

private lemma measurable_slope_ball_integral (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (_hgb : ∃ B, ∀ A, g A ≤ B)
    (_hgc : ∀ A, A ∉ box (l + 1) m 1 → g A = 0) (c : E m) (ρ : ℝ) :
    Measurable (fun w : E l => ∫ B in {B : Mat (l + 1) m | ‖slope B w - c‖ ≤ ρ}, g B) := by
  let F : E l × Mat (l + 1) m → ℝ≥0∞ :=
    fun p => if ‖slope p.2 p.1 - c‖ ≤ ρ then ENNReal.ofReal (g p.2) else 0
  have hS : MeasurableSet {p : E l × Mat (l + 1) m | ‖slope p.2 p.1 - c‖ ≤ ρ} :=
    (isClosed_le (continuous_norm.comp
      ((continuous_slope_loc.comp (continuous_snd.prodMk continuous_fst)).sub continuous_const))
      continuous_const).measurableSet
  have hF : Measurable F :=
    Measurable.ite hS (ENNReal.measurable_ofReal.comp (hg.comp measurable_snd)) measurable_const
  have heq : (fun w : E l => ∫ B in {B : Mat (l + 1) m | ‖slope B w - c‖ ≤ ρ}, g B) =
      fun w => (∫⁻ B : Mat (l + 1) m, F (w, B)).toReal := by
    funext w
    have hSw : MeasurableSet {B : Mat (l + 1) m | ‖slope B w - c‖ ≤ ρ} :=
      (isClosed_le (continuous_norm.comp
        ((continuous_slope_loc.comp (continuous_id.prodMk continuous_const)).sub continuous_const))
        continuous_const).measurableSet
    rw [← integral_indicator hSw]
    have hpt : ({B : Mat (l + 1) m | ‖slope B w - c‖ ≤ ρ}).indicator g =
        fun B => (F (w, B)).toReal := by
      funext B
      by_cases hB : ‖slope B w - c‖ ≤ ρ
      · simp [F, Set.indicator, hB, ENNReal.toReal_ofReal (hg0 B)]
      · simp [F, Set.indicator, hB]
    rw [hpt]
    exact integral_toReal (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Filter.Eventually.of_forall fun B => by
        dsimp only [F]
        split_ifs
        · exact ENNReal.ofReal_lt_top
        · simp)
  rw [heq]
  exact ENNReal.measurable_toReal.comp hF.lintegral_prod_right'

private lemma setIntegral_slope_ball_mono (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (hgb : ∃ B, ∀ A, g A ≤ B)
    (hgc : ∀ A, A ∉ box (l + 1) m 1 → g A = 0) (w : E l) (c : E m) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ∫ B in {B : Mat (l + 1) m | ‖slope B w - c‖ ≤ r₁}, g B ≤
      ∫ B in {B : Mat (l + 1) m | ‖slope B w - c‖ ≤ r₂}, g B := by
  have hint : Integrable g := integrable_of_box_bound g hg hg0 hgb hgc
  refine setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall hg0) ?_
  exact Filter.Eventually.of_forall fun B hB => le_trans hB hr

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℝ μ
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma sum_slope_ball_le_card_mul (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h)
    (g : Mat (l + 1) m → ℝ) (hg : Measurable g) (hg0 : ∀ A, 0 ≤ g A)
    (hgb : ∃ B, ∀ A, g A ≤ B) (hgc : ∀ A, A ∉ box (l + 1) m 1 → g A = 0)
    (w : E l) (F : Finset (Fin m → ℤ)) :
    ∑ p ∈ F, ∫ B in {B : Mat (l + 1) m | ‖slope B w - sCorner h p‖ ≤ 2 * h}, g B ≤
      ((4 * m + 1 : ℝ) ^ m) * ∫ B, g B := by
  have hint : Integrable g := integrable_of_box_bound g hg hg0 hgb hgc
  have hS : ∀ p : Fin m → ℤ,
      MeasurableSet {B : Mat (l + 1) m | ‖slope B w - sCorner h p‖ ≤ 2 * h} := fun p =>
    (isClosed_le (continuous_norm.comp
      ((continuous_slope_loc.comp (continuous_id.prodMk continuous_const)).sub continuous_const))
      continuous_const).measurableSet
  have hpt : ∀ B : Mat (l + 1) m,
      ∑ p ∈ F, ({B' : Mat (l + 1) m | ‖slope B' w - sCorner h p‖ ≤ 2 * h}).indicator g B ≤
        ((4 * m + 1 : ℝ) ^ m) * g B := by
    intro B
    have heq : ∑ p ∈ F,
        ({B' : Mat (l + 1) m | ‖slope B' w - sCorner h p‖ ≤ 2 * h}).indicator g B =
        ((F.filter (fun p => ‖slope B w - sCorner h p‖ ≤ 2 * h)).card : ℝ) * g B := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
      simp only [Nat.cast_one, one_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : ‖slope B w - sCorner h p‖ ≤ 2 * h
      · simp [Set.indicator, hp]
      · simp [Set.indicator, hp]
    rw [heq]
    have hcard : ((F.filter (fun p => ‖slope B w - sCorner h p‖ ≤ 2 * h)).card : ℝ) ≤
        ((4 * m + 1 : ℝ) ^ m) := by
      exact_mod_cast sCorner_overlap_card hm hh (slope B w) F
    exact mul_le_mul_of_nonneg_right hcard (hg0 B)
  calc ∑ p ∈ F, ∫ B in {B : Mat (l + 1) m | ‖slope B w - sCorner h p‖ ≤ 2 * h}, g B
      = ∑ p ∈ F, ∫ B, ({B' : Mat (l + 1) m | ‖slope B' w - sCorner h p‖ ≤ 2 * h}).indicator g B :=
        Finset.sum_congr rfl fun p _ => (integral_indicator (hS p)).symm
    _ = ∫ B, ∑ p ∈ F, ({B' : Mat (l + 1) m | ‖slope B' w - sCorner h p‖ ≤ 2 * h}).indicator g B :=
        (integral_sum_finset F fun p _ => hint.indicator (hS p)).symm
    _ ≤ ∫ B, ((4 * m + 1 : ℝ) ^ m) * g B :=
        integral_mono (integrable_sum_finset F fun p _ => hint.indicator (hS p))
          (hint.const_mul _) hpt
    _ = ((4 * m + 1 : ℝ) ^ m) * ∫ B, g B := integral_const_mul _ _

private lemma integral_cube_eq_avg {K : Set (Z (l + 1) m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (j : ℕ) (q : Ix (l + 1) m) :
    ∫ A, (σ A).real (cube j q) = (avg σ).real (cube j q) := by
  have hq : MeasurableSet (cube j q) := measurableSet_cube_loc j q
  have havg : avg σ (cube j q) = ∫⁻ A, σ A (cube j q) := by
    rw [avg, Measure.bind_apply hq σ.measurable.aemeasurable,
      ← lintegral_indicator (isCompact_box (l + 1) m 1).measurableSet]
    refine lintegral_congr fun A => ?_
    by_cases hA : A ∈ box (l + 1) m 1
    · simp [Set.indicator, hA]
    · simp [Set.indicator, hA, hσ.chart A hA]
  rw [Measure.real, havg]
  exact integral_toReal (ProbabilityTheory.Kernel.measurable_coe σ hq).aemeasurable
    (Filter.Eventually.of_forall fun A =>
      lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (hσ.mass_le A)) ENNReal.one_lt_top)

private lemma measurable_kernel_slice {X : Type*} [MeasurableSpace X]
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : ∀ A, σ A univ ≤ 1)
    {S : Set ((Mat (l + 1) m × X) × Z (l + 1) m)} (hS : MeasurableSet S) :
    Measurable fun p : Mat (l + 1) m × X => σ p.1 {z | (p, z) ∈ S} := by
  have hfin : ∀ A, IsFiniteMeasure (σ A) := fun A =>
    ⟨lt_of_le_of_lt (hσ A) ENNReal.one_lt_top⟩
  change Measurable fun p : Mat (l + 1) m × X => σ p.1 (Prod.mk p ⁻¹' S)
  induction S, hS
    using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp only [preimage_empty, measure_empty, measurable_const]
  | basic t ht =>
    simp only [Set.mem_image2, Set.mem_ofPred_eq] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    classical
    simp_rw [mk_preimage_prod_right_eq_if]
    have h_eq_ite : (fun p : Mat (l + 1) m × X => σ p.1 (ite (p ∈ t₁) t₂ ∅)) =
        fun p => ite (p ∈ t₁) (σ p.1 t₂) 0 := by
      ext1 p
      split_ifs
      exacts [rfl, measure_empty]
    rw [h_eq_ite]
    exact Measurable.ite ht₁ ((ProbabilityTheory.Kernel.measurable_coe σ ht₂).comp measurable_fst)
      measurable_const
  | compl t htm iht =>
    have h_eq_sdiff : ∀ p : Mat (l + 1) m × X,
        Prod.mk p ⁻¹' tᶜ = Set.univ \ Prod.mk p ⁻¹' t := by
      intro p
      ext1 z
      simp only [mem_compl_iff, mem_preimage, Set.mem_sdiff, mem_univ, true_and]
    simp_rw [h_eq_sdiff]
    have h_eq_sub : (fun p : Mat (l + 1) m × X => σ p.1 (Set.univ \ Prod.mk p ⁻¹' t)) =
        fun p => σ p.1 Set.univ - σ p.1 (Prod.mk p ⁻¹' t) := by
      ext1 p
      haveI := hfin p.1
      rw [← Set.sdiff_inter_self_eq_sdiff, Set.inter_univ, measure_sdiff (Set.subset_univ _)]
      · exact (measurable_prodMk_left htm).nullMeasurableSet
      · exact measure_ne_top _ _
    rw [h_eq_sub]
    exact Measurable.sub
      ((ProbabilityTheory.Kernel.measurable_coe σ MeasurableSet.univ).comp measurable_fst) iht
  | iUnion f h_disj hf_meas hf =>
    have h_eq_tsum (p : Mat (l + 1) m × X) :
        σ p.1 (Prod.mk p ⁻¹' ⋃ i, f i) = ∑' i, σ p.1 (Prod.mk p ⁻¹' f i) := by
      rw [preimage_iUnion, measure_iUnion]
      · exact h_disj.mono fun _ _ => .preimage _
      · exact fun i => measurable_prodMk_left (hf_meas i)
    simpa only [h_eq_tsum] using Measurable.tsum hf

private lemma exists_scale_large_triples (hl : 2 ≤ l) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 / 100) {K : Set (Z (l + 1) m)} (hK : IsCompact K) {s C C' : ℝ}
    (hs : (m : ℝ) + ((l : ℝ) + 1) / 2 - δ ≤ s)
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (hσ0 : avg σ ≠ 0) (hμ : Frost (avg σ) ((m : ℝ) + l + 1 - δ) C)
    (hbase : ∀ A, ∀ p : E m, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ((σ A).map (PA A)) (Metric.closedBall p t) ≤ ENNReal.ofReal (C' * t ^ ((m : ℝ) - 7 * δ)))
    (j₀ : ℕ) :
    ∃ j : ℕ, j₀ ≤ j ∧
      ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) ≤
        ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
          σ A {z | z ∈ K ∧
            (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) ≤
              (σ A).real (lineTube w (slope A w) z (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j)) ∧
            z ∈ heavy (fiberM σ w (slope A w)) j ((l : ℝ) + 1 + m - 1 / 2 + δ)} := by
  let p_line : ℝ := ((l : ℝ) + 2 * m) / 2 + 10 * δ
  let p_heavy : ℝ := (l : ℝ) + 1 + m - 1 / 2 + δ
  let P_line_set : ℕ → Set ((Mat (l + 1) m × E l) × Z (l + 1) m) := fun j =>
    {p | (2 : ℝ) ^ (-(j : ℝ) * p_line) ≤
      (σ p.1.1).real (lineTube p.1.2 (slope p.1.1 p.1.2) p.2 (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j))}
  have hP_line_meas : ∀ j : ℕ, MeasurableSet (P_line_set j) := by
    intro j
    let T : Set ((Mat (l + 1) m × (E l × Z (l + 1) m)) × Z (l + 1) m) :=
      {q | ‖quot q.1.2.1 (slope q.1.1 q.1.2.1) (q.2 - q.1.2.2)‖ ≤
        ((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j}
    have hT_meas : MeasurableSet T := by
      have hq_meas : Measurable (fun q : (Mat (l + 1) m × (E l × Z (l + 1) m)) × Z (l + 1) m =>
          ‖quot q.1.2.1 (slope q.1.1 q.1.2.1) (q.2 - q.1.2.2)‖) := by
        have hslope : Measurable (fun q : (Mat (l + 1) m × (E l × Z (l + 1) m)) × Z (l + 1) m =>
            slope q.1.1 q.1.2.1) :=
          continuous_slope_loc.measurable.comp
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp (measurable_snd.comp measurable_fst)))
        have harg : Measurable (fun q : (Mat (l + 1) m × (E l × Z (l + 1) m)) × Z (l + 1) m =>
            ((q.1.2.1, slope q.1.1 q.1.2.1), q.2 - q.1.2.2)) :=
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk hslope).prodMk
            (measurable_snd.sub (measurable_snd.comp (measurable_snd.comp measurable_fst)))
        exact continuous_norm.measurable.comp (measurable_quot.comp harg)
      exact measurableSet_le hq_meas measurable_const
    have hker := measurable_kernel_slice hσ.mass_le hT_meas
    have hreassoc : Measurable (fun p : (Mat (l + 1) m × E l) × Z (l + 1) m =>
        (p.1.1, (p.1.2, p.2))) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hreal : Measurable (fun p : (Mat (l + 1) m × E l) × Z (l + 1) m =>
        (σ p.1.1).real (lineTube p.1.2 (slope p.1.1 p.1.2) p.2 (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j))) :=
      ENNReal.measurable_toReal.comp (hker.comp hreassoc)
    exact measurableSet_le measurable_const hreal
  let P_heavy_base : ℕ → Set ((E l × E m) × Z (l + 1) m) := fun j =>
    {p | p.2 ∈ heavy (fiberM σ p.1.1 p.1.2) j p_heavy}
  have hP_heavy_base_meas : ∀ j : ℕ, MeasurableSet (P_heavy_base j) := by
    intro j
    have heq : P_heavy_base j = ⋃ q : Ix (l + 1) m,
        {uv : E l × E m | (2 : ℝ) ^ (-(j : ℝ) * p_heavy) ≤ (fiberM σ uv.1 uv.2).real (cube j q)} ×ˢ
          cube j q := by
      ext ⟨⟨w, v⟩, z⟩
      simp only [P_heavy_base, heavy, mem_setOf_eq, mem_iUnion, mem_prod, cube]
      constructor
      · intro hz
        exact ⟨cell j z, hz, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact hq
    rw [heq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.prod ?_ (measurableSet_cube_loc j q)
    have hq_meas : MeasurableSet (cube j q) := measurableSet_cube_loc j q
    have hfib : Measurable (fun uv : E l × E m => fiberM σ uv.1 uv.2 (cube j q)) := by
      have hbind : (fun uv : E l × E m => fiberM σ uv.1 uv.2 (cube j q)) =
          fun uv => ∫⁻ B' : Mat l m, σ (joinA uv.1 uv.2 B') (cube j q) := by
        funext uv
        have hmeas_B : Measurable fun B' : Mat l m => σ (joinA uv.1 uv.2 B') :=
          σ.measurable.comp (measurable_joinA.comp (measurable_const.prodMk measurable_id))
        exact Measure.bind_apply hq_meas hmeas_B.aemeasurable
      rw [hbind]
      exact ((ProbabilityTheory.Kernel.measurable_coe σ hq_meas).comp
        measurable_joinA).lintegral_prod_right'
    exact measurableSet_le measurable_const (ENNReal.measurable_toReal.comp hfib)
  let P_heavy_set : ℕ → Set ((Mat (l + 1) m × E l) × Z (l + 1) m) := fun j =>
    {p | ((p.1.2, slope p.1.1 p.1.2), p.2) ∈ P_heavy_base j}
  have hmap_meas : Measurable (fun p : (Mat (l + 1) m × E l) × Z (l + 1) m =>
      ((p.1.2, slope p.1.1 p.1.2), p.2)) :=
    ((measurable_snd.comp measurable_fst).prodMk
      (continuous_slope_loc.measurable.comp measurable_fst)).prodMk measurable_snd
  have hP_heavy_meas : ∀ j : ℕ, MeasurableSet (P_heavy_set j) := fun j =>
    hmap_meas (hP_heavy_base_meas j)
  let Bad_line : Set ((Mat (l + 1) m × E l) × Z (l + 1) m) :=
    (⋃ j₁ : ℕ, ⋂ (j : ℕ) (_ : j₁ ≤ j), P_line_set j)ᶜ
  have hBad_line_meas : MeasurableSet Bad_line :=
    (MeasurableSet.iUnion fun j₁ => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => hP_line_meas j).compl
  let Bad_heavy_base : Set ((E l × E m) × Z (l + 1) m) :=
    (⋂ N : ℕ, ⋃ (j : ℕ) (_ : N ≤ j), P_heavy_base j)ᶜ
  have hBad_heavy_base_meas : MeasurableSet Bad_heavy_base :=
    (MeasurableSet.iInter fun N => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => hP_heavy_base_meas j).compl
  let Bad_heavy : Set ((Mat (l + 1) m × E l) × Z (l + 1) m) :=
    {p | ((p.1.2, slope p.1.1 p.1.2), p.2) ∈ Bad_heavy_base}
  have hBad_heavy_meas_set : MeasurableSet Bad_heavy := hmap_meas hBad_heavy_base_meas
  have hBad_heavy_meas : Measurable fun p : Mat (l + 1) m × E l => σ p.1 {z | (p, z) ∈ Bad_heavy} :=
    measurable_kernel_slice hσ.mass_le hBad_heavy_meas_set
  have hK_zero : ∀ A : Mat (l + 1) m, σ A Kᶜ = 0 := by
    intro A
    obtain ⟨F, _, hFsub, hF0⟩ := hσ.carrier A
    have hsub : Kᶜ ⊆ Fᶜ := compl_subset_compl.mpr (hFsub.trans fun _ hz => hz.1)
    exact le_antisymm ((measure_mono hsub).trans (le_of_eq hF0)) bot_le
  have hBad_line_zero :
      ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_line} = 0 := by
    have hline := upper_line hl hm hδ hδ1 hK hs hσ hμ hbase
    have hA_zero : ∀ᵐ A ∂(volume.restrict (box (l + 1) m 1)),
        ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_line} = 0 := by
      refine (ae_restrict_of_ae hline).mono fun A hA => ?_
      have hw_zero : ∀ᵐ w ∂(volume.restrict (wbox l)),
          σ A {z | ((A, w), z) ∈ Bad_line} = 0 := by
        refine hA.mono fun w hw => ?_
        have hset : {z | ((A, w), z) ∈ Bad_line} =
            {z | ¬ ∀ᶠ j : ℕ in atTop,
              (2 : ℝ) ^ (-(j : ℝ) * p_line) ≤
                (σ A).real (lineTube w (slope A w) z (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j))} := by
          ext z
          simp [Bad_line, P_line_set, Filter.eventually_atTop]
        rw [hset]
        exact ae_iff.mp hw
      calc ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_line}
          = ∫⁻ _w in wbox l, (0 : ℝ≥0∞) := lintegral_congr_ae hw_zero
        _ = 0 := lintegral_zero
    calc ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_line}
        = ∫⁻ _A in box (l + 1) m 1, (0 : ℝ≥0∞) := lintegral_congr_ae hA_zero
      _ = 0 := lintegral_zero
  have hBad_heavy_zero :
      ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_heavy} = 0 := by
    have hle : ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_heavy} ≤
        ∫⁻ A, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_heavy} := by
      calc ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_heavy}
          ≤ ∫⁻ A in Set.univ, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_heavy} :=
            lintegral_mono_set (subset_univ _)
        _ = ∫⁻ A, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_heavy} := by
            rw [Measure.restrict_univ]
    have hswap : ∫⁻ A, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_heavy} =
        ∫⁻ w in wbox l, ∫⁻ A, σ A {z | ((A, w), z) ∈ Bad_heavy} :=
      lintegral_lintegral_swap hBad_heavy_meas.aemeasurable
    have hw_zero : ∀ᵐ w ∂(volume.restrict (wbox l)),
        ∫⁻ A, σ A {z | ((A, w), z) ∈ Bad_heavy} = 0 := by
      refine (upper_heavy (by omega) hm hδ hK hσ).mono fun w hw => ?_
      rw [← lintegral_joinA w (fun A => σ A {z | ((A, w), z) ∈ Bad_heavy})
        (hBad_heavy_meas.comp (measurable_id.prodMk measurable_const))]
      have hcongr : ∀ᵐ v : E m,
          (∫⁻ B' : Mat l m, σ (joinA w v B') {z | ((joinA w v B', w), z) ∈ Bad_heavy}) = 0 := by
        refine hw.mono fun v hv => ?_
        have hset_eq : ∀ B' : Mat l m,
            {z | ((joinA w v B', w), z) ∈ Bad_heavy} = {z | ((w, v), z) ∈ Bad_heavy_base} := by
          intro B'; ext z; simp [Bad_heavy, slope_joinA]
        simp_rw [hset_eq]
        have hS_wv : MeasurableSet {z | ((w, v), z) ∈ Bad_heavy_base} :=
          (measurable_const.prodMk measurable_id) hBad_heavy_base_meas
        have hjoin_B : Measurable fun B' : Mat l m => joinA w v B' :=
          measurable_joinA.comp (measurable_const.prodMk measurable_id :
            Measurable fun B' : Mat l m => ((w, v), B'))
        have hmeas_B : Measurable fun B' : Mat l m => σ (joinA w v B') := σ.measurable.comp hjoin_B
        rw [← Measure.bind_apply hS_wv hmeas_B.aemeasurable]
        change fiberM σ w v {z | ((w, v), z) ∈ Bad_heavy_base} = 0
        have hset2 : {z | ((w, v), z) ∈ Bad_heavy_base} =
            {z | ¬ ∃ᶠ j : ℕ in atTop, z ∈ heavy (fiberM σ w v) j p_heavy} := by
          ext z; simp [Bad_heavy_base, P_heavy_base, Filter.frequently_atTop]
        rw [hset2]
        exact ae_iff.mp hv
      calc ∫⁻ v : E m, ∫⁻ B' : Mat l m, σ (joinA w v B') {z | ((joinA w v B', w), z) ∈ Bad_heavy}
          = ∫⁻ _v : E m, (0 : ℝ≥0∞) := lintegral_congr_ae hcongr
        _ = 0 := lintegral_zero
    have hfull_zero : ∫⁻ w in wbox l, ∫⁻ A, σ A {z | ((A, w), z) ∈ Bad_heavy} = 0 := by
      calc ∫⁻ w in wbox l, ∫⁻ A, σ A {z | ((A, w), z) ∈ Bad_heavy}
          = ∫⁻ _w in wbox l, (0 : ℝ≥0∞) := lintegral_congr_ae hw_zero
        _ = 0 := lintegral_zero
    rw [hswap, hfull_zero] at hle
    exact le_antisymm hle bot_le
  let M₀ : ℝ≥0∞ := ∫⁻ A in box (l + 1) m 1, ∫⁻ _w in wbox l, σ A univ
  have hM₀_eq : M₀ = avg σ univ * volume (wbox l) := by
    dsimp only [M₀]
    simp_rw [setLIntegral_const, mul_comm (σ _ univ) (volume (wbox l))]
    rw [lintegral_const_mul _ (ProbabilityTheory.Kernel.measurable_coe σ MeasurableSet.univ),
      mul_comm, avg, Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
  have havg_pos : 0 < avg σ univ :=
    pos_iff_ne_zero.mpr fun h => hσ0 (Measure.measure_univ_eq_zero.mp h)
  have havg_lt : avg σ univ < ⊤ := by
    rw [avg, Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
    calc ∫⁻ A in box (l + 1) m 1, σ A univ
        ≤ ∫⁻ _A in box (l + 1) m 1, (1 : ℝ≥0∞) := lintegral_mono fun A => hσ.mass_le A
      _ = volume (box (l + 1) m 1) := by simp
      _ < ⊤ := volume_box_lt_top (l + 1) m 1
  have hM₀_pos : 0 < M₀ := by
    rw [hM₀_eq]
    exact ENNReal.mul_pos havg_pos.ne' (volume_wbox_pos l).ne'
  have hM₀_lt : M₀ < ⊤ := by
    rw [hM₀_eq]
    exact ENNReal.mul_lt_top havg_lt (volume_wbox_lt_top l)
  let T_line : ℕ → Set ((Mat (l + 1) m × E l) × Z (l + 1) m) := fun j₁ =>
    {p | p.2 ∈ K} ∩ ((⋂ (j : ℕ) (_ : j₁ ≤ j), P_line_set j) ∩ Bad_heavyᶜ)
  have hT_meas_set : ∀ j₁ : ℕ, MeasurableSet (T_line j₁) := fun j₁ =>
    (measurable_snd hK.measurableSet).inter
      ((MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hP_line_meas j).inter
        hBad_heavy_meas_set.compl)
  have hT_mono : Monotone T_line := by
    intro j₁ j₂ hj p ⟨hp1, hp2, hp3⟩
    refine ⟨hp1, ?_, hp3⟩
    simp only [mem_iInter] at hp2 ⊢
    intro j hjj
    exact hp2 j (hj.trans hjj)
  let Good_all : Set ((Mat (l + 1) m × E l) × Z (l + 1) m) := ⋃ j₁ : ℕ, T_line j₁
  have hGood_meas_set : MeasurableSet Good_all := MeasurableSet.iUnion hT_meas_set
  have hGood_meas : Measurable fun p : Mat (l + 1) m × E l => σ p.1 {z | (p, z) ∈ Good_all} :=
    measurable_kernel_slice hσ.mass_le hGood_meas_set
  have hBad_line_meas_fn :
      Measurable fun p : Mat (l + 1) m × E l => σ p.1 {z | (p, z) ∈ Bad_line} :=
    measurable_kernel_slice hσ.mass_le hBad_line_meas
  have hM₀_le_Good : M₀ ≤ ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
      σ A {z | ((A, w), z) ∈ Good_all} := by
    have hpt : ∀ (A : Mat (l + 1) m) (w : E l),
        σ A univ ≤ σ A {z | ((A, w), z) ∈ Good_all} +
          (σ A {z | ((A, w), z) ∈ Bad_line} + σ A {z | ((A, w), z) ∈ Bad_heavy}) := by
      intro A w
      have hcov : (univ : Set (Z (l + 1) m)) ⊆
          {z | ((A, w), z) ∈ Good_all} ∪
            (Kᶜ ∪ ({z | ((A, w), z) ∈ Bad_line} ∪ {z | ((A, w), z) ∈ Bad_heavy})) := by
        intro z _
        by_cases hzK : z ∈ K
        · by_cases hbl : ((A, w), z) ∈ Bad_line
          · exact Or.inr (Or.inr (Or.inl hbl))
          · by_cases hbh : ((A, w), z) ∈ Bad_heavy
            · exact Or.inr (Or.inr (Or.inr hbh))
            · left
              simp only [Bad_line, mem_compl_iff, not_not, mem_iUnion] at hbl
              obtain ⟨j₁, hj₁⟩ := hbl
              exact Set.mem_iUnion.mpr ⟨j₁, ⟨hzK, hj₁, hbh⟩⟩
        · exact Or.inr (Or.inl hzK)
      calc σ A univ
          ≤ σ A ({z | ((A, w), z) ∈ Good_all} ∪
              (Kᶜ ∪ ({z | ((A, w), z) ∈ Bad_line} ∪ {z | ((A, w), z) ∈ Bad_heavy}))) :=
            measure_mono hcov
        _ ≤ σ A {z | ((A, w), z) ∈ Good_all} +
              σ A (Kᶜ ∪ ({z | ((A, w), z) ∈ Bad_line} ∪ {z | ((A, w), z) ∈ Bad_heavy})) :=
            measure_union_le _ _
        _ ≤ σ A {z | ((A, w), z) ∈ Good_all} +
              (σ A Kᶜ + σ A ({z | ((A, w), z) ∈ Bad_line} ∪ {z | ((A, w), z) ∈ Bad_heavy})) :=
            add_le_add le_rfl (measure_union_le _ _)
        _ ≤ σ A {z | ((A, w), z) ∈ Good_all} +
              (σ A Kᶜ + (σ A {z | ((A, w), z) ∈ Bad_line} + σ A {z | ((A, w), z) ∈ Bad_heavy})) :=
            add_le_add le_rfl (add_le_add le_rfl (measure_union_le _ _))
        _ = σ A {z | ((A, w), z) ∈ Good_all} +
              (σ A {z | ((A, w), z) ∈ Bad_line} + σ A {z | ((A, w), z) ∈ Bad_heavy}) := by
            rw [hK_zero A, zero_add]
    calc M₀ ≤ ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
            (σ A {z | ((A, w), z) ∈ Good_all} +
              (σ A {z | ((A, w), z) ∈ Bad_line} + σ A {z | ((A, w), z) ∈ Bad_heavy})) :=
          lintegral_mono fun A => lintegral_mono fun w => hpt A w
      _ = (∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Good_all}) +
          ((∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_line}) +
           (∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_heavy})) := by
          have h1 : ∀ A, ∫⁻ w in wbox l,
              (σ A {z | ((A, w), z) ∈ Good_all} +
                (σ A {z | ((A, w), z) ∈ Bad_line} + σ A {z | ((A, w), z) ∈ Bad_heavy})) =
              (∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Good_all}) +
              ((∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_line}) +
               (∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_heavy})) := by
            intro A
            have hGA : Measurable fun w : E l => σ A {z | ((A, w), z) ∈ Good_all} :=
              hGood_meas.comp (measurable_const.prodMk measurable_id)
            have hBLA : Measurable fun w : E l => σ A {z | ((A, w), z) ∈ Bad_line} :=
              hBad_line_meas_fn.comp (measurable_const.prodMk measurable_id)
            rw [lintegral_add_left hGA, lintegral_add_left hBLA]
          simp_rw [h1]
          have hG_out : Measurable fun A : Mat (l + 1) m =>
              ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Good_all} :=
            hGood_meas.lintegral_prod_right'
          have hBL_out : Measurable fun A : Mat (l + 1) m =>
              ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Bad_line} :=
            hBad_line_meas_fn.lintegral_prod_right'
          rw [lintegral_add_left hG_out, lintegral_add_left hBL_out]
      _ = ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Good_all} := by
          rw [hBad_line_zero, hBad_heavy_zero, add_zero, add_zero]
  have hGood_iSup :
      ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ Good_all} =
        ⨆ j₁ : ℕ, ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ T_line j₁} := by
    have hT_fn : ∀ j₁ : ℕ,
        Measurable fun p : Mat (l + 1) m × E l => σ p.1 {z | (p, z) ∈ T_line j₁} :=
      fun j₁ => measurable_kernel_slice hσ.mass_le (hT_meas_set j₁)
    have hstep1 : ∀ (A : Mat (l + 1) m) (w : E l),
        σ A {z | ((A, w), z) ∈ Good_all} = ⨆ j₁ : ℕ, σ A {z | ((A, w), z) ∈ T_line j₁} := by
      intro A w
      have hset : {z | ((A, w), z) ∈ Good_all} = ⋃ j₁ : ℕ, {z | ((A, w), z) ∈ T_line j₁} := by
        ext z; simp [Good_all]
      rw [hset]
      have hmon : Monotone (fun j₁ : ℕ => {z | ((A, w), z) ∈ T_line j₁}) :=
        fun a b hab z hz => hT_mono hab hz
      exact hmon.measure_iUnion
    simp_rw [hstep1]
    have hstep2 : ∀ A : Mat (l + 1) m,
        ∫⁻ w in wbox l, (⨆ j₁ : ℕ, σ A {z | ((A, w), z) ∈ T_line j₁}) =
          ⨆ j₁ : ℕ, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ T_line j₁} := fun A =>
      lintegral_iSup (fun j₁ => (hT_fn j₁).comp (measurable_const.prodMk measurable_id))
        (fun a b hab w => measure_mono fun z hz => hT_mono hab hz)
    simp_rw [hstep2]
    exact lintegral_iSup (fun j₁ => (hT_fn j₁).lintegral_prod_right')
      (fun a b hab A => lintegral_mono fun w => measure_mono fun z hz => hT_mono hab hz)
  have h_pos_iSup : 0 < ⨆ j₁ : ℕ,
      ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ T_line j₁} :=
    lt_of_lt_of_le hM₀_pos (hM₀_le_Good.trans_eq hGood_iSup)
  obtain ⟨j₁, hj₁_pos⟩ := lt_iSup_iff.mp h_pos_iSup
  let M₁ : ℝ≥0∞ := ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ T_line j₁}
  have hM₁_pos : 0 < M₁ := hj₁_pos
  have hM₁_lt : M₁ < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun A => lintegral_mono fun w => measure_mono (subset_univ _))
      hM₀_lt
  have hM₁_toReal_pos : 0 < M₁.toReal := ENNReal.toReal_pos hM₁_pos.ne' hM₁_lt.ne
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hpow_eq : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℝ) * δ) = r ^ n := by
    intro n
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1; ring
  have htend : Tendsto (fun j₃ : ℕ => r ^ j₃ * (1 - r)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const (1 - r)⁻¹
  have hev : ∀ᶠ j₃ : ℕ in atTop, max j₀ j₁ ≤ j₃ ∧ r ^ j₃ * (1 - r)⁻¹ < M₁.toReal :=
    (eventually_ge_atTop (max j₀ j₁)).and (htend.eventually (gt_mem_nhds hM₁_toReal_pos))
  obtain ⟨j₃, hj₃_ge, hj₃_lt⟩ := hev.exists
  have htail_lt : ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k + j₃ : ℕ) : ℝ) * δ)) < M₁ := by
    have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k + j₃ : ℕ) : ℝ) * δ)) =
        ENNReal.ofReal (r ^ j₃) * (ENNReal.ofReal r) ^ k := by
      intro k
      rw [hpow_eq, add_comm k j₃, pow_add, ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
      simp only [ENNReal.ofReal_pow hr0.le]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hr0.le, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr1),
      ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), ← ENNReal.ofReal_toReal hM₁_lt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM₁_toReal_pos).mpr hj₃_lt
  let E_set : ℕ → Set ((Mat (l + 1) m × E l) × Z (l + 1) m) := fun j =>
    {p | p.2 ∈ K} ∩ (P_line_set j ∩ P_heavy_set j)
  have hE_meas_set : ∀ j : ℕ, MeasurableSet (E_set j) := fun j =>
    (measurable_snd hK.measurableSet).inter ((hP_line_meas j).inter (hP_heavy_meas j))
  have hE_fn : ∀ j : ℕ,
      Measurable fun p : Mat (l + 1) m × E l => σ p.1 {z | (p, z) ∈ E_set j} := fun j =>
    measurable_kernel_slice hσ.mass_le (hE_meas_set j)
  by_contra hcon
  push_neg at hcon
  have hT_sub : ∀ (A : Mat (l + 1) m) (w : E l),
      {z | ((A, w), z) ∈ T_line j₁} ⊆ ⋃ k : ℕ, {z | ((A, w), z) ∈ E_set (k + j₃)} := by
    intro A w z hz
    have hbh : ((A, w), z) ∉ Bad_heavy := hz.2.2
    have hfreq : ∃ᶠ j : ℕ in atTop, ((w, slope A w), z) ∈ P_heavy_base j := by
      simp only [Bad_heavy, Bad_heavy_base, mem_setOf_eq, mem_compl_iff, not_not,
        mem_iInter, mem_iUnion] at hbh
      exact Filter.frequently_atTop.mpr fun a => let ⟨b, hab, hb⟩ := hbh a; ⟨b, hab, hb⟩
    obtain ⟨j, hjj₃, hjh⟩ := Filter.frequently_atTop.mp hfreq j₃
    refine Set.mem_iUnion.mpr ⟨j - j₃, ?_⟩
    have hkj : j - j₃ + j₃ = j := Nat.sub_add_cancel hjj₃
    rw [hkj]
    have hjj₁ : j₁ ≤ j := (le_max_right j₀ j₁).trans (hj₃_ge.trans hjj₃)
    have hjl : ((A, w), z) ∈ P_line_set j := by
      have := hz.2.1
      simp only [mem_iInter] at this
      exact this j hjj₁
    exact ⟨hz.1, hjl, hjh⟩
  have hle : M₁ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k + j₃ : ℕ) : ℝ) * δ)) := by
    calc M₁
        ≤ ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
            σ A (⋃ k : ℕ, {z | ((A, w), z) ∈ E_set (k + j₃)}) :=
          lintegral_mono fun A => lintegral_mono fun w => measure_mono (hT_sub A w)
      _ ≤ ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
            ∑' k : ℕ, σ A {z | ((A, w), z) ∈ E_set (k + j₃)} :=
          lintegral_mono fun A => lintegral_mono fun w => measure_iUnion_le _
      _ = ∑' k : ℕ, ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
            σ A {z | ((A, w), z) ∈ E_set (k + j₃)} := by
          have h1 : ∀ A : Mat (l + 1) m,
              ∫⁻ w in wbox l, ∑' k : ℕ, σ A {z | ((A, w), z) ∈ E_set (k + j₃)} =
                ∑' k : ℕ, ∫⁻ w in wbox l, σ A {z | ((A, w), z) ∈ E_set (k + j₃)} := fun A =>
            lintegral_tsum fun k =>
              ((hE_fn (k + j₃)).comp (measurable_const.prodMk measurable_id)).aemeasurable
          simp_rw [h1]
          exact lintegral_tsum fun k => (hE_fn (k + j₃)).lintegral_prod_right'.aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k + j₃ : ℕ) : ℝ) * δ)) :=
          ENNReal.tsum_le_tsum fun k => le_of_lt (hcon (k + j₃) ((le_max_left j₀ j₁).trans
            (hj₃_ge.trans (Nat.le_add_left j₃ k))))
  exact not_lt_of_ge hle htail_lt

private lemma lintegral_slope_fiber (g : Mat (l + 1) m → ℝ≥0∞) (hg : Measurable g)
    (w : E l) (U : Set (E m)) (hU : MeasurableSet U) :
    ∫⁻ v in U, ∫⁻ B' : Mat l m, g (joinA w v B') =
      ∫⁻ A in {A : Mat (l + 1) m | slope A w ∈ U}, g A := by
  have hS : MeasurableSet {A : Mat (l + 1) m | slope A w ∈ U} :=
    (continuous_slope_loc.comp (continuous_id.prodMk continuous_const)).measurable hU
  rw [← lintegral_indicator hU, ← lintegral_indicator hS, ← lintegral_joinA w _ (hg.indicator hS)]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ U
  · simp only [Set.indicator, if_pos hv]
    refine lintegral_congr fun B' => ?_
    have hmem : joinA w v B' ∈ {A : Mat (l + 1) m | slope A w ∈ U} := by
      simpa [slope_joinA] using hv
    simp [Set.indicator, hmem]
  · simp [Set.indicator, slope_joinA, hv]

private lemma measurable_slope_fiber_real (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (w : E l) :
    Measurable (fun v : E m => ∫ B' : Mat l m, g (joinA w v B')) := by
  have hF : Measurable fun p : E m × Mat l m => ENNReal.ofReal (g (joinA w p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp
      (hg.comp (measurable_joinA.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
  have heq : (fun v : E m => ∫ B' : Mat l m, g (joinA w v B')) =
      fun v => (∫⁻ B' : Mat l m, ENNReal.ofReal (g (joinA w v B'))).toReal := by
    funext v
    have hpt : (fun B' : Mat l m => g (joinA w v B')) =
        fun B' => (ENNReal.ofReal (g (joinA w v B'))).toReal := by
      funext B'; exact (ENNReal.toReal_ofReal (hg0 _)).symm
    rw [hpt]
    exact integral_toReal (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  rw [heq]
  exact ENNReal.measurable_toReal.comp hF.lintegral_prod_right'

private lemma measurable_slope_fiber_joint (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) :
    Measurable (fun p : E l × E m => ∫ B' : Mat l m, g (joinA p.1 p.2 B')) := by
  have hF : Measurable fun q : (E l × E m) × Mat l m => ENNReal.ofReal (g (joinA q.1.1 q.1.2 q.2)) :=
    ENNReal.measurable_ofReal.comp (hg.comp measurable_joinA)
  have heq : (fun p : E l × E m => ∫ B' : Mat l m, g (joinA p.1 p.2 B')) =
      fun p => (∫⁻ B' : Mat l m, ENNReal.ofReal (g (joinA p.1 p.2 B'))).toReal := by
    funext p
    have hpt : (fun B' : Mat l m => g (joinA p.1 p.2 B')) =
        fun B' => (ENNReal.ofReal (g (joinA p.1 p.2 B'))).toReal := by
      funext B'; exact (ENNReal.toReal_ofReal (hg0 _)).symm
    rw [hpt]
    exact integral_toReal (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  rw [heq]
  exact ENNReal.measurable_toReal.comp hF.lintegral_prod_right'

private lemma lintegral_ofReal_slope_fiber (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (hgb : ∃ B, ∀ A, g A ≤ B)
    (hgc : ∀ A, A ∉ box (l + 1) m 1 → g A = 0)
    (w : E l) (U : Set (E m)) (hU : MeasurableSet U) :
    ∫⁻ v in U, ENNReal.ofReal (∫ B' : Mat l m, g (joinA w v B')) =
      ∫⁻ A in {A : Mat (l + 1) m | slope A w ∈ U}, ENNReal.ofReal (g A) := by
  have hF : Measurable fun p : E m × Mat l m => ENNReal.ofReal (g (joinA w p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp
      (hg.comp (measurable_joinA.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
  have htot : ∫⁻ v : E m, ∫⁻ B' : Mat l m, ENNReal.ofReal (g (joinA w v B')) < ⊤ := by
    rw [lintegral_joinA w (fun A => ENNReal.ofReal (g A)) (ENNReal.measurable_ofReal.comp hg)]
    obtain ⟨B, hB⟩ := hgb
    have hle : ∫⁻ A, ENNReal.ofReal (g A) ≤ ∫⁻ _A in box (l + 1) m 1, ENNReal.ofReal (max B 0) := by
      rw [← lintegral_indicator (isCompact_box (l + 1) m 1).measurableSet]
      refine lintegral_mono fun A => ?_
      by_cases hA : A ∈ box (l + 1) m 1
      · simp only [Set.indicator, if_pos hA]
        exact ENNReal.ofReal_le_ofReal ((hB A).trans (le_max_left B 0))
      · simp [Set.indicator, hA, hgc A hA]
    refine lt_of_le_of_lt hle ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_box_lt_top (l + 1) m 1)
  have hae : ∀ᵐ v : E m, ∫⁻ B' : Mat l m, ENNReal.ofReal (g (joinA w v B')) < ⊤ :=
    ae_lt_top hF.lintegral_prod_right' htot.ne
  have hcongr : ∀ᵐ v ∂(volume.restrict U),
      ENNReal.ofReal (∫ B' : Mat l m, g (joinA w v B')) =
        ∫⁻ B' : Mat l m, ENNReal.ofReal (g (joinA w v B')) := by
    refine (ae_restrict_of_ae hae).mono fun v hv => ?_
    have heq : ∫ B' : Mat l m, g (joinA w v B') =
        (∫⁻ B' : Mat l m, ENNReal.ofReal (g (joinA w v B'))).toReal := by
      have hpt : (fun B' : Mat l m => g (joinA w v B')) =
          fun B' => (ENNReal.ofReal (g (joinA w v B'))).toReal := by
        funext B'; exact (ENNReal.toReal_ofReal (hg0 _)).symm
      rw [hpt]
      exact integral_toReal (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    rw [heq, ENNReal.ofReal_toReal hv.ne]
  rw [lintegral_congr_ae hcongr]
  exact lintegral_slope_fiber (fun A => ENNReal.ofReal (g A))
    (ENNReal.measurable_ofReal.comp hg) w U hU

private lemma integral_slope_fiber (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (hgb : ∃ B, ∀ A, g A ≤ B)
    (hgc : ∀ A, A ∉ box (l + 1) m 1 → g A = 0)
    (w : E l) (U : Set (E m)) (hU : MeasurableSet U) :
    ∫ v in U, (∫ B' : Mat l m, g (joinA w v B')) =
      ∫ A in {A : Mat (l + 1) m | slope A w ∈ U}, g A := by
  have hL : ∫ v in U, (∫ B' : Mat l m, g (joinA w v B')) =
      (∫⁻ v in U, ENNReal.ofReal (∫ B' : Mat l m, g (joinA w v B'))).toReal := by
    have hpt : (fun v : E m => ∫ B' : Mat l m, g (joinA w v B')) =
        fun v => (ENNReal.ofReal (∫ B' : Mat l m, g (joinA w v B'))).toReal := by
      funext v
      exact (ENNReal.toReal_ofReal (integral_nonneg fun B' => hg0 _)).symm
    rw [hpt]
    exact integral_toReal
      (ENNReal.measurable_ofReal.comp (measurable_slope_fiber_real g hg hg0 w)).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  have hR : ∫ A in {A : Mat (l + 1) m | slope A w ∈ U}, g A =
      (∫⁻ A in {A : Mat (l + 1) m | slope A w ∈ U}, ENNReal.ofReal (g A)).toReal := by
    have hpt : g = fun A => (ENNReal.ofReal (g A)).toReal := by
      funext A; exact (ENNReal.toReal_ofReal (hg0 A)).symm
    conv_lhs => rw [hpt]
    exact integral_toReal (ENNReal.measurable_ofReal.comp hg).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  rw [hL, hR, lintegral_ofReal_slope_fiber g hg hg0 hgb hgc w U hU]

private lemma integrable_slope_fiber (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (hgb : ∃ B, ∀ A, g A ≤ B)
    (hgc : ∀ A, A ∉ box (l + 1) m 1 → g A = 0) (w : E l) :
    Integrable (fun v : E m => ∫ B' : Mat l m, g (joinA w v B')) := by
  refine ⟨(measurable_slope_fiber_real g hg hg0 w).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq : (fun v : E m => ‖∫ B' : Mat l m, g (joinA w v B')‖ₑ) =
      fun v => ENNReal.ofReal (∫ B' : Mat l m, g (joinA w v B')) := by
    funext v
    exact Real.enorm_of_nonneg (integral_nonneg fun B' => hg0 _)
  rw [heq]
  have h1 := lintegral_ofReal_slope_fiber g hg hg0 hgb hgc w Set.univ MeasurableSet.univ
  simp only [Set.mem_univ, Set.setOf_true, Measure.restrict_univ] at h1
  rw [h1]
  obtain ⟨B, hB⟩ := hgb
  have hle : ∫⁻ A, ENNReal.ofReal (g A) ≤ ∫⁻ _A in box (l + 1) m 1, ENNReal.ofReal (max B 0) := by
    rw [← lintegral_indicator (isCompact_box (l + 1) m 1).measurableSet]
    refine lintegral_mono fun A => ?_
    by_cases hA : A ∈ box (l + 1) m 1
    · simp only [Set.indicator, if_pos hA]
      exact ENNReal.ofReal_le_ofReal ((hB A).trans (le_max_left B 0))
    · simp [Set.indicator, hA, hgc A hA]
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_box_lt_top (l + 1) m 1)

private lemma measurable_Mtilde (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (ψ : SchwartzMap (E m) ℝ) (ℓ : ℝ) :
    Measurable (fun p : E l × E m =>
      ∫ v' : E m, ℓ ^ (-(m : ℝ)) * ψ (ℓ⁻¹ • (p.2 - v')) *
        ∫ B' : Mat l m, g (joinA p.1 v' B')) := by
  let F : (E l × E m) × E m → ℝ := fun q =>
    ℓ ^ (-(m : ℝ)) * ψ (ℓ⁻¹ • (q.1.2 - q.2)) * ∫ B' : Mat l m, g (joinA q.1.1 q.2 B')
  have hF : Measurable F := by
    have h1 : Measurable fun q : (E l × E m) × E m =>
        ℓ ^ (-(m : ℝ)) * ψ (ℓ⁻¹ • (q.1.2 - q.2)) :=
      measurable_const.mul
        (ψ.continuous.comp
          (((continuous_snd.comp continuous_fst).sub continuous_snd).const_smul ℓ⁻¹)).measurable
    have h2 : Measurable fun q : (E l × E m) × E m =>
        ∫ B' : Mat l m, g (joinA q.1.1 q.2 B') :=
      (measurable_slope_fiber_joint g hg hg0).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact h1.mul h2
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurableSet_slopeSet_ball (h thresh : ℝ) (f : Z (l + 1) m → Mat (l + 1) m → ℝ)
    (x : Z (l + 1) m) (hf_meas : Measurable (f x)) (hf_nonneg : ∀ A, 0 ≤ f x A)
    (hf_bd : ∃ B, ∀ A, f x A ≤ B) (hf_chart : ∀ A, A ∉ box (l + 1) m 1 → f x A = 0) :
    MeasurableSet {q : E l × E m | ∃ c ∈ slopeSet l m h thresh f x q.1, ‖q.2 - c‖ ≤ h} := by
  have hset : {q : E l × E m | ∃ c ∈ slopeSet l m h thresh f x q.1, ‖q.2 - c‖ ≤ h} =
      ⋃ p ∈ sGridBox l m h,
        ({q : E l × E m | q.1 ∈ wbox l} ∩
         {q : E l × E m | thresh ≤
           ∫ B' in {B' : Mat (l + 1) m | ‖slope B' q.1 - sCorner h p‖ ≤ 2 * h}, f x B'} ∩
         {q : E l × E m | ‖q.2 - sCorner h p‖ ≤ h}) := by
    ext q
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, slopeSet, Finset.mem_image, slopeIdx]
    constructor
    · rintro ⟨c, ⟨p, hp, rfl⟩, hqc⟩
      by_cases hw : q.1 ∈ wbox l
      · rw [if_pos hw, Finset.mem_filter] at hp
        exact ⟨p, hp.1, ⟨hw, hp.2⟩, hqc⟩
      · rw [if_neg hw] at hp
        exact absurd hp (Finset.notMem_empty p)
    · rintro ⟨p, hp, ⟨hw, hint⟩, hqc⟩
      refine ⟨sCorner h p, ⟨p, ?_, rfl⟩, hqc⟩
      rw [if_pos hw, Finset.mem_filter]
      exact ⟨hp, hint⟩
  rw [hset]
  refine MeasurableSet.biUnion (sGridBox l m h).countable_toSet fun p _ => ?_
  refine ((measurable_fst (measurableSet_wbox l)).inter ?_).inter ?_
  · exact measurableSet_le measurable_const
      ((measurable_slope_ball_integral (f x) hf_meas hf_nonneg hf_bd
        hf_chart (sCorner h p) (2 * h)).comp measurable_fst)
  · exact (isClosed_le (continuous_norm.comp (continuous_snd.sub continuous_const))
      continuous_const).measurableSet

private lemma measurableSet_goodSet (R ε h thresh : ℝ) (X : Finset (Z (l + 1) m))
    (f : Z (l + 1) m → Mat (l + 1) m → ℝ)
    (hf_meas : ∀ x, Measurable (f x)) (hf_nonneg : ∀ x A, 0 ≤ f x A)
    (hf_bd : ∀ x, ∃ B, ∀ A, f x A ≤ B) (hf_chart : ∀ x A, A ∉ box (l + 1) m 1 → f x A = 0)
    (x : Z (l + 1) m) :
    MeasurableSet (goodSet l m R ε h X f (slopeSet l m h thresh f) x) := by
  have h1 : MeasurableSet {q : Mat (l + 1) m × E l | q.2 ∈ wbox l} :=
    measurable_snd (measurableSet_wbox l)
  have h2 : MeasurableSet
      {q : Mat (l + 1) m × E l | ∃ c ∈ slopeSet l m h thresh f x q.2, ‖slope q.1 q.2 - c‖ ≤ h} :=
    (measurable_snd.prodMk continuous_slope_loc.measurable)
      (measurableSet_slopeSet_ball h thresh f x (hf_meas x) (hf_nonneg x) (hf_bd x) (hf_chart x))
  have h3 : MeasurableSet {q : Mat (l + 1) m × E l |
      h ^ ((l : ℝ) + 2 * m + ε) ≤
        ∑ y ∈ X with ‖quot q.2 (slope q.1 q.2) (y - x)‖ ≤ R * h ^ 2, f y q.1} := by
    have hsum_meas : Measurable (fun q : Mat (l + 1) m × E l =>
        ∑ y ∈ X with ‖quot q.2 (slope q.1 q.2) (y - x)‖ ≤ R * h ^ 2, f y q.1) := by
      have heq : (fun q : Mat (l + 1) m × E l =>
          ∑ y ∈ X with ‖quot q.2 (slope q.1 q.2) (y - x)‖ ≤ R * h ^ 2, f y q.1) =
          fun q => ∑ y ∈ X,
            if ‖quot q.2 (slope q.1 q.2) (y - x)‖ ≤ R * h ^ 2 then f y q.1 else 0 := by
        funext q; exact Finset.sum_filter _ _
      rw [heq]
      refine Finset.measurable_sum X fun y _ => ?_
      have hq_meas : Measurable (fun q : Mat (l + 1) m × E l =>
          ‖quot q.2 (slope q.1 q.2) (y - x)‖) :=
        continuous_norm.measurable.comp
          (measurable_quot.comp
            ((measurable_snd.prodMk continuous_slope_loc.measurable).prodMk measurable_const))
      exact Measurable.ite (measurableSet_le hq_meas measurable_const)
        ((hf_meas y).comp measurable_fst) measurable_const
    exact measurableSet_le measurable_const hsum_meas
  exact h1.inter (h2.inter h3)

private lemma mollify_mem_slopeSet (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (ψ : SchwartzMap (E m) ℝ) {C₀ C_L : ℝ} {L : ℕ}
    (hC₀ : 0 < C₀) (hψ0 : ∀ u : E m, |ψ u| ≤ C₀)
    (hCL : 0 < C_L) (hψL : ∀ u : E m, ‖u‖ ^ L * |ψ u| ≤ C_L)
    {j : ℕ} (hj1 : 1 ≤ j)
    (htail : 4 * C_L * (volume (box (l + 1) m 1)).toReal *
        hOf j ^ (10 * δ * (L : ℝ) - (m : ℝ) * (1 + 10 * δ)) ≤
      hOf j ^ (2 * ((l : ℝ) + 1 + m) - 1 + 2 * δ))
    (f : Z (l + 1) m → Mat (l + 1) m → ℝ) (x : Z (l + 1) m)
    (hf_meas : Measurable (f x)) (hf_nonneg : ∀ A, 0 ≤ f x A) (hf_le_one : ∀ A, f x A ≤ 1)
    (hf_chart : ∀ A, A ∉ box (l + 1) m 1 → f x A = 0)
    {A : Mat (l + 1) m} (hA : A ∈ box (l + 1) m 1) {w : E l} (hw : w ∈ wbox l)
    (hMtilde : hOf j ^ (2 * ((l : ℝ) + 1 + m) - 1 + 2 * δ) / 2 ≤
      |∫ v' : E m, (hOf j ^ (1 + 10 * δ)) ^ (-(m : ℝ)) *
        ψ ((hOf j ^ (1 + 10 * δ))⁻¹ • (slope A w - v')) *
        ∫ B' : Mat l m, f x (joinA w v' B')|) :
    let h := hOf j
    let thresh := (h ^ (2 * ((l : ℝ) + 1 + m) - 1 + 2 * δ) / (4 * C₀)) *
      (h ^ (1 + 10 * δ)) ^ (m : ℝ)
    ∃ c ∈ slopeSet l m h thresh f x w, ‖slope A w - c‖ ≤ h := by
  intro h thresh
  have hh_pos : 0 < h := hOf_pos j
  let n : ℝ := (l : ℝ) + 1 + m
  let H : ℝ := h ^ (2 * n - 1 + 2 * δ)
  let ℓ : ℝ := h ^ (1 + 10 * δ)
  have hℓ_pos : 0 < ℓ := Real.rpow_pos_of_pos hh_pos _
  let v : E m := slope A w
  let p : Fin m → ℤ := sCell h v
  let c : E m := sCorner h p
  have hvc : ‖v - c‖ ≤ h := norm_sub_sCorner_sCell_le hm hh_pos v
  have hp_box : p ∈ sGridBox l m h := sCell_slope_mem_sGridBox hm hh_pos hA hw
  let M : E m → ℝ := fun v' => ∫ B' : Mat l m, f x (joinA w v' B')
  have hM0 : ∀ v', 0 ≤ M v' := fun v' => integral_nonneg fun B' => hf_nonneg _
  have hM_int : Integrable M := integrable_slope_fiber (f x) hf_meas hf_nonneg ⟨1, hf_le_one⟩ hf_chart w
  have hM_tot : ∫ v', M v' ≤ (volume (box (l + 1) m 1)).toReal := by
    have heq : ∫ v', M v' = ∫ A', f x A' := by
      have h1 := integral_slope_fiber (f x) hf_meas hf_nonneg ⟨1, hf_le_one⟩ hf_chart w
        Set.univ MeasurableSet.univ
      simpa using h1
    rw [heq]
    have hfx_ind : ∫ A', f x A' = ∫ A' in box (l + 1) m 1, f x A' := by
      rw [← integral_indicator (isCompact_box (l + 1) m 1).measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A' => ?_)
      by_cases hA' : A' ∈ box (l + 1) m 1
      · simp [Set.indicator, hA']
      · simp [Set.indicator, hA', hf_chart A' hA']
    rw [hfx_ind]
    have hint_f : Integrable (f x) :=
      integrable_of_box_bound (f x) hf_meas hf_nonneg ⟨1, hf_le_one⟩ hf_chart
    have hconst : IntegrableOn (fun _ : Mat (l + 1) m => (1 : ℝ)) (box (l + 1) m 1) :=
      integrableOn_const (C := (1 : ℝ)) (hs := (volume_box_lt_top (l + 1) m 1).ne)
    calc ∫ A' in box (l + 1) m 1, f x A'
        ≤ ∫ _A' in box (l + 1) m 1, (1 : ℝ) :=
          setIntegral_mono_on hint_f.integrableOn hconst
            (isCompact_box (l + 1) m 1).measurableSet fun A' _ => hf_le_one A'
      _ = (volume (box (l + 1) m 1)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
  let φ : E m → ℝ := fun v' => ℓ ^ (-(m : ℝ)) * |ψ (ℓ⁻¹ • (v - v'))| * M v'
  have hφ_meas : Measurable φ := by
    have hψ_cont : Continuous fun v' : E m => |ψ (ℓ⁻¹ • (v - v'))| :=
      continuous_abs.comp (ψ.continuous.comp ((continuous_const.sub continuous_id).const_smul ℓ⁻¹))
    exact (measurable_const.mul hψ_cont.measurable).mul (measurable_slope_fiber_real (f x) hf_meas hf_nonneg w)
  have hφ_int : Integrable φ := by
    refine (hM_int.const_mul (ℓ ^ (-(m : ℝ)) * C₀)).mono' hφ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v' => ?_)
    have hφ0 : 0 ≤ φ v' := mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (hM0 v')
    rw [Real.norm_eq_abs, abs_of_nonneg hφ0]
    have h1 : ℓ ^ (-(m : ℝ)) * |ψ (ℓ⁻¹ • (v - v'))| ≤ ℓ ^ (-(m : ℝ)) * C₀ :=
      mul_le_mul_of_nonneg_left (hψ0 _) (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (hM0 v')
  have hH_le : H / 2 ≤ ∫ v', φ v' := by
    calc H / 2
        ≤ |∫ v' : E m, ℓ ^ (-(m : ℝ)) * ψ (ℓ⁻¹ • (v - v')) * M v'| := hMtilde
      _ = ‖∫ v' : E m, ℓ ^ (-(m : ℝ)) * ψ (ℓ⁻¹ • (v - v')) * M v'‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ v' : E m, ‖ℓ ^ (-(m : ℝ)) * ψ (ℓ⁻¹ • (v - v')) * M v'‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ v' : E m, φ v' := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v' => ?_)
          dsimp only [φ]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (hM0 v')]
  let U₁ : Set (E m) := {v' : E m | ‖v - v'‖ ≤ h}
  have hU₁_meas : MeasurableSet U₁ :=
    (isClosed_le (continuous_norm.comp (continuous_const.sub continuous_id))
      continuous_const).measurableSet
  have hfar : ∫ v' in U₁ᶜ, φ v' ≤ H / 4 := by
    let Cfar : ℝ := C_L * h ^ (10 * δ * (L : ℝ) - (m : ℝ) * (1 + 10 * δ))
    have hpt_far : ∀ v' ∈ U₁ᶜ, φ v' ≤ Cfar * M v' := by
      intro v' hv'
      have hgt : h < ‖v - v'‖ := by
        simpa [U₁, mem_compl_iff, mem_setOf_eq, not_le] using hv'
      let u : E m := ℓ⁻¹ • (v - v')
      have hu_norm : ℓ⁻¹ * h < ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ_pos)]
        exact mul_lt_mul_of_pos_left hgt (inv_pos.mpr hℓ_pos)
      have hℓh_pos : 0 < ℓ⁻¹ * h := mul_pos (inv_pos.mpr hℓ_pos) hh_pos
      have hpow_le : (ℓ⁻¹ * h) ^ L ≤ ‖u‖ ^ L := pow_le_pow_left₀ hℓh_pos.le hu_norm.le L
      have hψ_le : |ψ u| ≤ C_L / (ℓ⁻¹ * h) ^ L := by
        rw [le_div_iff₀ (pow_pos hℓh_pos L)]
        calc |ψ u| * (ℓ⁻¹ * h) ^ L
            ≤ |ψ u| * ‖u‖ ^ L := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
          _ = ‖u‖ ^ L * |ψ u| := mul_comm _ _
          _ ≤ C_L := hψL u
      have hℓh_eq : (ℓ⁻¹ * h) ^ L = h ^ (-(10 * δ * (L : ℝ))) := by
        have h1 : ℓ⁻¹ * h = h ^ (-(10 * δ)) := by
          dsimp only [ℓ]
          rw [← Real.rpow_neg hh_pos.le]
          conv_lhs => rhs; rw [← Real.rpow_one h]
          rw [← Real.rpow_add hh_pos]
          congr 1; ring
        rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]
        congr 1; ring
      have hcoef : ℓ ^ (-(m : ℝ)) * (C_L / (ℓ⁻¹ * h) ^ L) = Cfar := by
        have hℓm : ℓ ^ (-(m : ℝ)) = h ^ (-(m : ℝ) * (1 + 10 * δ)) := by
          dsimp only [ℓ]
          rw [← Real.rpow_mul hh_pos.le]
          congr 1; ring
        rw [hℓm, hℓh_eq, div_eq_mul_inv, ← Real.rpow_neg hh_pos.le, neg_neg]
        dsimp only [Cfar]
        rw [mul_left_comm, ← Real.rpow_add hh_pos]
        congr 2; ring
      have hstep : ℓ ^ (-(m : ℝ)) * |ψ u| ≤ Cfar := by
        rw [← hcoef]
        exact mul_le_mul_of_nonneg_left hψ_le (by positivity)
      exact mul_le_mul_of_nonneg_right hstep (hM0 v')
    calc ∫ v' in U₁ᶜ, φ v'
        ≤ ∫ v' in U₁ᶜ, Cfar * M v' :=
          setIntegral_mono_on hφ_int.integrableOn (hM_int.const_mul Cfar).integrableOn
            hU₁_meas.compl hpt_far
      _ = Cfar * ∫ v' in U₁ᶜ, M v' := integral_const_mul _ _
      _ ≤ Cfar * ∫ v', M v' :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hM_int (Filter.Eventually.of_forall hM0))
            (by positivity)
      _ ≤ Cfar * (volume (box (l + 1) m 1)).toReal :=
          mul_le_mul_of_nonneg_left hM_tot (by positivity)
      _ ≤ H / 4 := by
          have : 4 * (Cfar * (volume (box (l + 1) m 1)).toReal) ≤ H := by
            simpa [Cfar, H, n, mul_assoc, mul_left_comm, mul_comm] using htail
          linarith
  have hnear : H / 4 ≤ ∫ v' in U₁, φ v' := by
    have hsplit := integral_add_compl hU₁_meas hφ_int
    linarith
  have hnear_ub : ∫ v' in U₁, φ v' ≤ (ℓ ^ (-(m : ℝ)) * C₀) * ∫ v' in U₁, M v' := by
    calc ∫ v' in U₁, φ v'
        ≤ ∫ v' in U₁, (ℓ ^ (-(m : ℝ)) * C₀) * M v' :=
          setIntegral_mono_on hφ_int.integrableOn
            (hM_int.const_mul (ℓ ^ (-(m : ℝ)) * C₀)).integrableOn hU₁_meas fun v' _ =>
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hψ0 _) (by positivity)) (hM0 v')
      _ = (ℓ ^ (-(m : ℝ)) * C₀) * ∫ v' in U₁, M v' := integral_const_mul _ _
  have hthresh_U₁ : thresh ≤ ∫ v' in U₁, M v' := by
    have h1 : H / 4 ≤ (ℓ ^ (-(m : ℝ)) * C₀) * ∫ v' in U₁, M v' := hnear.trans hnear_ub
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ℓ ^ (m : ℝ) / C₀ by positivity)
    have hcancel : (ℓ ^ (m : ℝ) / C₀) * (ℓ ^ (-(m : ℝ)) * C₀) = 1 := by
      have hℓ1 : ℓ ^ (m : ℝ) * ℓ ^ (-(m : ℝ)) = 1 := by
        rw [← Real.rpow_add hℓ_pos, add_neg_cancel, Real.rpow_zero]
      have hC₀ne : C₀ ≠ 0 := hC₀.ne'
      calc (ℓ ^ (m : ℝ) / C₀) * (ℓ ^ (-(m : ℝ)) * C₀)
          = (ℓ ^ (m : ℝ) * ℓ ^ (-(m : ℝ))) * (C₀ / C₀) := by ring
        _ = 1 * 1 := by rw [hℓ1, div_self hC₀ne]
        _ = 1 := one_mul 1
    have hlhs : (ℓ ^ (m : ℝ) / C₀) * (H / 4) = thresh := by
      dsimp only [thresh, H, ℓ, n]; ring
    rw [hlhs, ← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  let U₂ : Set (E m) := {v' : E m | ‖v' - c‖ ≤ 2 * h}
  have hU₂_meas : MeasurableSet U₂ :=
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hU₁_sub_U₂ : U₁ ⊆ U₂ := by
    intro v' hv'
    change ‖v' - c‖ ≤ 2 * h
    have hv'1 : ‖v' - v‖ ≤ h := by rw [norm_sub_rev]; exact hv'
    calc ‖v' - c‖ = ‖(v' - v) + (v - c)‖ := by abel_nf
      _ ≤ ‖v' - v‖ + ‖v - c‖ := norm_add_le _ _
      _ ≤ h + h := add_le_add hv'1 hvc
      _ = 2 * h := by ring
  have hthresh_B : thresh ≤
      ∫ B' in {B' : Mat (l + 1) m | ‖slope B' w - c‖ ≤ 2 * h}, f x B' := by
    calc thresh
        ≤ ∫ v' in U₁, M v' := hthresh_U₁
      _ ≤ ∫ v' in U₂, M v' :=
          setIntegral_mono_set hM_int.integrableOn (Filter.Eventually.of_forall hM0)
            (Filter.Eventually.of_forall hU₁_sub_U₂)
      _ = ∫ B' in {B' : Mat (l + 1) m | ‖slope B' w - c‖ ≤ 2 * h}, f x B' :=
          integral_slope_fiber (f x) hf_meas hf_nonneg ⟨1, hf_le_one⟩ hf_chart w U₂ hU₂_meas
  refine ⟨c, ?_, hvc⟩
  simp only [slopeSet, Finset.mem_image, slopeIdx, if_pos hw, Finset.mem_filter]
  exact ⟨p, ⟨hp_box, hthresh_B⟩, rfl⟩

private noncomputable def slopeAvg (g : Mat (l + 1) m → ℝ) (w : E l) (v : E m) : ℝ :=
  ∫ B' : Mat l m, g (joinA w v B')

private noncomputable def slopeMol (g : Mat (l + 1) m → ℝ) (ψ : SchwartzMap (E m) ℝ)
    (ℓ : ℝ) (w : E l) (v : E m) : ℝ :=
  ∫ v' : E m, ℓ ^ (-(m : ℝ)) * ψ (ℓ⁻¹ • (v - v')) * slopeAvg g w v'

private def badSlopeSet (g : Mat (l + 1) m → ℝ) (ψ : SchwartzMap (E m) ℝ) (H ℓ : ℝ) :
    Set (E l × E m) :=
  {p | H ≤ slopeAvg g p.1 p.2 ∧ |slopeMol g ψ ℓ p.1 p.2| < H / 2}

private def badMatSet (g : Mat (l + 1) m → ℝ) (ψ : SchwartzMap (E m) ℝ) (H ℓ : ℝ) :
    Set (Mat (l + 1) m × E l) :=
  {q | (q.2, slope q.1 q.2) ∈ badSlopeSet g ψ H ℓ}

private lemma measurable_slopeAvg (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) :
    Measurable (fun p : E l × E m => slopeAvg g p.1 p.2) :=
  measurable_slope_fiber_joint g hg hg0

private lemma measurable_slopeAvg_right (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (w : E l) :
    Measurable (fun v : E m => slopeAvg g w v) :=
  measurable_slope_fiber_real g hg hg0 w

private lemma measurable_slopeMol (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (ψ : SchwartzMap (E m) ℝ) (ℓ : ℝ) :
    Measurable (fun p : E l × E m => slopeMol g ψ ℓ p.1 p.2) :=
  measurable_Mtilde g hg hg0 ψ ℓ

private lemma measurable_curry_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α × β → γ} (hf : Measurable f) (a : α) :
    Measurable (fun b => f (a, b)) :=
  hf.comp (measurable_const.prodMk measurable_id : Measurable fun b : β => (a, b))

private lemma measurable_slopeMol_right (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (ψ : SchwartzMap (E m) ℝ) (ℓ : ℝ) (w : E l) :
    Measurable (fun v : E m => slopeMol g ψ ℓ w v) :=
  measurable_curry_right (f := fun p : E l × E m => slopeMol g ψ ℓ p.1 p.2)
    (measurable_slopeMol g hg hg0 ψ ℓ) w

private lemma measurableSet_badSlopeSet (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (ψ : SchwartzMap (E m) ℝ) (H ℓ : ℝ) :
    MeasurableSet (badSlopeSet g ψ H ℓ) :=
  (measurableSet_le measurable_const (measurable_slopeAvg g hg hg0)).inter
    (measurableSet_lt (continuous_abs.measurable.comp (measurable_slopeMol g hg hg0 ψ ℓ))
      measurable_const)

private lemma measurableSet_badMatSet (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (ψ : SchwartzMap (E m) ℝ) (H ℓ : ℝ) :
    MeasurableSet (badMatSet g ψ H ℓ) :=
  (measurable_snd.prodMk continuous_slope_loc.measurable)
    (measurableSet_badSlopeSet g hg hg0 ψ H ℓ)

private lemma bad_mol_pointwise {H x y : ℝ} (hH : 0 < H) (hx : H ≤ x) (hy : |y| < H / 2) :
    x ≤ (4 / H) * (x - y) ^ 2 := by
  have habs := abs_lt.mp hy
  have h1 : x / 2 ≤ x - y := by linarith
  have h2 : H / 2 ≤ x - y := by linarith
  have hprod : x * H ≤ 4 * (x - y) ^ 2 := by
    have hm1 := mul_le_mul h1 h2 (by linarith) (by linarith)
    linarith [sq (x - y)]
  calc x = (x * H) / H := (mul_div_cancel_right₀ x hH.ne').symm
    _ ≤ (4 * (x - y) ^ 2) / H := div_le_div_of_nonneg_right hprod hH.le
    _ = (4 / H) * (x - y) ^ 2 := by ring

private lemma bad_mol_term_le (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (hg1 : ∀ A, g A ≤ 1)
    (hgc : ∀ A, A ∉ box (l + 1) m 1 → g A = 0)
    (ψ : SchwartzMap (E m) ℝ) {C_mol H ℓ : ℝ} (hH_pos : 0 < H)
    (hmol : ∫⁻ w in wbox l, ∫⁻ v, ENNReal.ofReal ((slopeAvg g w v - slopeMol g ψ ℓ w v) ^ 2) ≤
        ENNReal.ofReal (C_mol * ℓ ^ (l : ℝ) * ∫ A, g A ^ 2)) :
    ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
      (badMatSet g ψ H ℓ).indicator
        (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) ≤
      ENNReal.ofReal ((4 / H) * C_mol * ℓ ^ (l : ℝ) * ∫ A, g A ^ 2) := by
  have hBadS_meas : MeasurableSet (badSlopeSet g ψ H ℓ) :=
    measurableSet_badSlopeSet g hg hg0 ψ H ℓ
  have hBadM_meas : MeasurableSet (badMatSet g ψ H ℓ) :=
    measurableSet_badMatSet g hg hg0 ψ H ℓ
  have hF_meas : Measurable (fun q : Mat (l + 1) m × E l =>
      (badMatSet g ψ H ℓ).indicator (fun q => ENNReal.ofReal (g q.1)) q) :=
    (ENNReal.measurable_ofReal.comp (hg.comp measurable_fst)).indicator hBadM_meas
  have hbox_eq :
      ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
        (badMatSet g ψ H ℓ).indicator
          (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) =
      ∫⁻ A, ∫⁻ w in wbox l,
        (badMatSet g ψ H ℓ).indicator
          (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) := by
    rw [← lintegral_indicator (isCompact_box (l + 1) m 1).measurableSet]
    refine lintegral_congr fun A => ?_
    by_cases hA : A ∈ box (l + 1) m 1
    · exact Set.indicator_of_mem hA _
    · simp [Set.indicator, hA, hgc A hA]
  have hswap :
      ∫⁻ A, ∫⁻ w in wbox l,
        (badMatSet g ψ H ℓ).indicator
          (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) =
      ∫⁻ w in wbox l, ∫⁻ A,
        (badMatSet g ψ H ℓ).indicator
          (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  have hinner : ∀ w : E l,
      ∫⁻ A, (badMatSet g ψ H ℓ).indicator
          (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) ≤
        ENNReal.ofReal (4 / H) *
          ∫⁻ v : E m, ENNReal.ofReal ((slopeAvg g w v - slopeMol g ψ ℓ w v) ^ 2) := by
    intro w
    let Uw : Set (E m) := {v | (w, v) ∈ badSlopeSet g ψ H ℓ}
    have hUw : MeasurableSet Uw := measurable_prodMk_left hBadS_meas
    have hSw : MeasurableSet {A : Mat (l + 1) m | slope A w ∈ Uw} :=
      (continuous_slope_loc.comp (continuous_id.prodMk continuous_const)).measurable hUw
    have h1 : ∫⁻ A, (badMatSet g ψ H ℓ).indicator
          (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) =
        ∫⁻ A in {A : Mat (l + 1) m | slope A w ∈ Uw}, ENNReal.ofReal (g A) := by
      rw [← lintegral_indicator hSw]
      refine lintegral_congr fun A => ?_
      by_cases hA : (w, slope A w) ∈ badSlopeSet g ψ H ℓ
      · have hA1 : (A, w) ∈ badMatSet g ψ H ℓ := hA
        have hA2 : A ∈ {A : Mat (l + 1) m | slope A w ∈ Uw} := hA
        rw [Set.indicator_of_mem hA1, Set.indicator_of_mem hA2]
      · have hA1 : (A, w) ∉ badMatSet g ψ H ℓ := hA
        have hA2 : A ∉ {A : Mat (l + 1) m | slope A w ∈ Uw} := hA
        simp [Set.indicator, hA1, hA2]
    rw [h1, ← lintegral_ofReal_slope_fiber g hg hg0 ⟨1, hg1⟩ hgc w Uw hUw,
      ← lintegral_indicator hUw]
    have hpt : ∀ v : E m,
        Uw.indicator (fun v => ENNReal.ofReal (slopeAvg g w v)) v ≤
          ENNReal.ofReal (4 / H) *
            ENNReal.ofReal ((slopeAvg g w v - slopeMol g ψ ℓ w v) ^ 2) := by
      intro v
      by_cases hv : v ∈ Uw
      · rw [Set.indicator_of_mem hv, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (bad_mol_pointwise hH_pos hv.1 hv.2)
      · simp [Set.indicator, hv]
    have hdiff_meas : Measurable fun v : E m =>
        ENNReal.ofReal ((slopeAvg g w v - slopeMol g ψ ℓ w v) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_slopeAvg_right g hg hg0 w).sub
          (measurable_slopeMol_right g hg hg0 ψ ℓ w)).pow_const 2)
    calc ∫⁻ v, Uw.indicator (fun v => ENNReal.ofReal (slopeAvg g w v)) v
        ≤ ∫⁻ v, ENNReal.ofReal (4 / H) *
            ENNReal.ofReal ((slopeAvg g w v - slopeMol g ψ ℓ w v) ^ 2) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (4 / H) *
            ∫⁻ v, ENNReal.ofReal ((slopeAvg g w v - slopeMol g ψ ℓ w v) ^ 2) :=
          lintegral_const_mul _ hdiff_meas
  have houter_meas : Measurable fun w : E l =>
      ∫⁻ v : E m, ENNReal.ofReal ((slopeAvg g w v - slopeMol g ψ ℓ w v) ^ 2) :=
    (ENNReal.measurable_ofReal.comp
      (((measurable_slopeAvg g hg hg0).sub
        (measurable_slopeMol g hg hg0 ψ ℓ)).pow_const 2)).lintegral_prod_right'
  calc ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
          (badMatSet g ψ H ℓ).indicator
            (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w)
      = ∫⁻ w in wbox l, ∫⁻ A,
          (badMatSet g ψ H ℓ).indicator
            (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) :=
        hbox_eq.trans hswap
    _ ≤ ∫⁻ w in wbox l,
          ENNReal.ofReal (4 / H) *
            ∫⁻ v : E m, ENNReal.ofReal ((slopeAvg g w v - slopeMol g ψ ℓ w v) ^ 2) :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (4 / H) *
          ∫⁻ w in wbox l,
            ∫⁻ v : E m, ENNReal.ofReal ((slopeAvg g w v - slopeMol g ψ ℓ w v) ^ 2) :=
        lintegral_const_mul _ houter_meas
    _ ≤ ENNReal.ofReal (4 / H) * ENNReal.ofReal (C_mol * ℓ ^ (l : ℝ) * ∫ A, g A ^ 2) := by
        first | exact mul_le_mul_of_nonneg_left hmol (zero_le _) | gcongr
    _ = ENNReal.ofReal ((4 / H) * C_mol * ℓ ^ (l : ℝ) * ∫ A, g A ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma bad_mol_sum_le (hl : 2 ≤ l) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {K : Set (Z (l + 1) m)} {B : ℝ} {s : ℝ} (hs : (m : ℝ) + ((l : ℝ) + 1) / 2 - δ ≤ s)
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (ψ : SchwartzMap (E m) ℝ) {C_mol : ℝ} (hCmol : 0 ≤ C_mol)
    (hmol : ∀ g : Mat (l + 1) m → ℝ, Measurable g → (∀ A, A ∉ box (l + 1) m 1 → g A = 0) →
      (∃ B', ∀ A, |g A| ≤ B') → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        ∫⁻ w in wbox l, ∫⁻ v, ENNReal.ofReal
          ((((∫ B' : Mat l m, g (joinA w v B')) - ∫ v' : E m, ρ ^ (-(m : ℝ)) * ψ (ρ⁻¹ • (v - v')) *
              ∫ B' : Mat l m, g (joinA w v' B'))) ^ 2) ≤
            ENNReal.ofReal (C_mol * ρ ^ (l : ℝ) * ∫ A, g A ^ 2))
    {j : ℕ} (hj1 : 1 ≤ j)
    (herr : 8 * C_mol * ((l : ℝ) + 1 + m) ^ s * (volume (box (l + 1) m 1)).toReal *
        hOf j ^ (10 * δ * (l : ℝ) - 4 * δ) ≤
      hOf j ^ (2 * δ)) :
    let h := hOf j
    let X := (activeCubes K B j).image (corner j)
    let f := cubeMass σ j X
    let H := h ^ (2 * ((l : ℝ) + 1 + m) - 1 + 2 * δ)
    let ℓ := h ^ (1 + 10 * δ)
    ∑ x ∈ X, ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
      (badMatSet (f x) ψ H ℓ).indicator
        (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w) ≤
      ENNReal.ofReal (h ^ (2 * δ) / 2) := by
  intro h X f H ℓ
  have hh_pos : 0 < h := hOf_pos j
  have hh_lt : h < 1 := hOf_lt_one hj1
  have hh_sq : h ^ 2 = (2 : ℝ)⁻¹ ^ j := hOf_sq j
  let n : ℝ := (l : ℝ) + 1 + m
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hh_pos _
  have hℓ_pos : 0 < ℓ := Real.rpow_pos_of_pos hh_pos _
  have hℓ_le : ℓ ≤ 1 := Real.rpow_le_one hh_pos.le hh_lt.le (by positivity)
  have hX_corner : ∀ x ∈ X, corner j (cell j x) = x := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    rw [cell_corner]
  have hX_inj : Set.InjOn (cell j) (X : Set (Z (l + 1) m)) := by
    intro x hx y hy hxy
    rw [← hX_corner x hx, ← hX_corner y hy, hxy]
  have hf_meas : ∀ x, Measurable (f x) := by
    intro x
    unfold f cubeMass
    by_cases hx : x ∈ X
    · simp only [if_pos hx]
      exact ENNReal.measurable_toReal.comp
        (ProbabilityTheory.Kernel.measurable_coe σ (measurableSet_cube_loc j (cell j x)))
    · simp only [if_neg hx]
      exact measurable_const
  have hf_nonneg : ∀ x A, 0 ≤ f x A := by
    intro x A; unfold f cubeMass; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl
  have hf_le_one : ∀ x A, f x A ≤ 1 := by
    intro x A; unfold f cubeMass; split_ifs
    · exact real_le_of_le_ofReal zero_le_one le_rfl
        ((measure_mono (subset_univ _)).trans (hσ.mass_le A) |>.trans (by simp))
    · exact zero_le_one
  have hf_chart : ∀ x A, A ∉ box (l + 1) m 1 → f x A = 0 := by
    intro x A hA; unfold f cubeMass; split_ifs; simp [hσ.chart A hA]; rfl
  have hterm_le : ∀ x ∈ X,
      ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
        (badMatSet (f x) ψ H ℓ).indicator
          (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w) ≤
        ENNReal.ofReal ((4 / H) * C_mol * ℓ ^ (l : ℝ) * ∫ A, f x A ^ 2) := by
    intro x _
    have hfx_abs : ∃ B', ∀ A, |f x A| ≤ B' :=
      ⟨1, fun A => by rw [abs_of_nonneg (hf_nonneg x A)]; exact hf_le_one x A⟩
    exact bad_mol_term_le (f x) (hf_meas x) (hf_nonneg x) (hf_le_one x) (hf_chart x)
      ψ hH_pos (hmol (f x) (hf_meas x) (hf_chart x) hfx_abs ℓ hℓ_pos hℓ_le)
  have hsum_sq : ∑ x ∈ X, ∫ A, f x A ^ 2 ≤
      (volume (box (l + 1) m 1)).toReal * (n * h ^ 2) ^ s := by
    have hcube_bd : ∀ x ∈ X, ∀ A, f x A ≤ (n * h ^ 2) ^ s := by
      intro x hx A
      have hsub : cube j (cell j x) ⊆ Metric.closedBall x (n * h ^ 2) := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm, ← hX_corner x hx, hh_sq]
        exact norm_sub_corner_le hz
      have hf_eq : f x A = (σ A).real (cube j (cell j x)) := by simp [f, cubeMass, hx]
      rw [hf_eq]
      have h1' := (measure_mono hsub).trans (hσ.frost A x (n * h ^ 2) (by positivity))
      rw [one_mul] at h1'
      exact real_le_of_le_ofReal (by positivity) le_rfl h1'
    have hmass_bd : ∀ A, ∑ x ∈ X, f x A ≤ 1 := by
      intro A
      haveI : IsFiniteMeasure (σ A) := ⟨lt_of_le_of_lt (hσ.mass_le A) ENNReal.one_lt_top⟩
      have hsum : ∑ x ∈ X, f x A = (σ A).real (⋃ x ∈ X, cube j (cell j x)) := by
        rw [← sum_measureReal_cube_eq j X hX_inj]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [f, cubeMass, hx]
      rw [hsum]
      exact real_le_of_le_ofReal zero_le_one le_rfl
        ((measure_mono (subset_univ _)).trans (hσ.mass_le A) |>.trans (by simp))
    have hint_sq : ∀ x ∈ X, Integrable (fun A => f x A ^ 2) := fun x _ =>
      integrable_of_box_bound (fun A => f x A ^ 2) ((hf_meas x).pow_const 2)
        (fun A => sq_nonneg _)
        ⟨1, fun A => by nlinarith [hf_nonneg x A, hf_le_one x A]⟩
        (fun A hA => by simp [hf_chart x A hA])
    rw [← integral_sum_finset X hint_sq]
    have hbox_sq : ∫ A, ∑ x ∈ X, f x A ^ 2 = ∫ A in box (l + 1) m 1, ∑ x ∈ X, f x A ^ 2 := by
      rw [← integral_indicator (isCompact_box (l + 1) m 1).measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
      by_cases hA : A ∈ box (l + 1) m 1
      · simp [Set.indicator, hA]
      · simp only [Set.indicator, if_neg hA]
        exact Finset.sum_eq_zero fun x _ => by rw [hf_chart x A hA]; norm_num
    rw [hbox_sq]
    have hpt_sq : ∀ A : Mat (l + 1) m, ∑ x ∈ X, f x A ^ 2 ≤ (n * h ^ 2) ^ s := by
      intro A
      calc ∑ x ∈ X, f x A ^ 2
          ≤ ∑ x ∈ X, (n * h ^ 2) ^ s * f x A := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hcube_bd x hx A) (hf_nonneg x A)
        _ = (n * h ^ 2) ^ s * ∑ x ∈ X, f x A := (Finset.mul_sum _ _ _).symm
        _ ≤ (n * h ^ 2) ^ s * 1 := mul_le_mul_of_nonneg_left (hmass_bd A) (by positivity)
        _ = (n * h ^ 2) ^ s := mul_one _
    have hconst : IntegrableOn (fun _ : Mat (l + 1) m => (n * h ^ 2) ^ s) (box (l + 1) m 1) :=
      integrableOn_const (C := (n * h ^ 2) ^ s) (hs := (volume_box_lt_top (l + 1) m 1).ne)
    calc ∫ A in box (l + 1) m 1, ∑ x ∈ X, f x A ^ 2
        ≤ ∫ _A in box (l + 1) m 1, (n * h ^ 2) ^ s :=
          setIntegral_mono_on (integrable_sum_finset X hint_sq).integrableOn hconst
            (isCompact_box (l + 1) m 1).measurableSet fun A _ => hpt_sq A
      _ = (volume (box (l + 1) m 1)).toReal * (n * h ^ 2) ^ s := by
          rw [setIntegral_const, smul_eq_mul]; rfl
  have hexp_le : ℓ ^ (l : ℝ) * (h ^ 2) ^ s / H ≤ h ^ (10 * δ * (l : ℝ) - 4 * δ) := by
    have hsq_le : h ^ 2 ≤ 1 := by nlinarith
    have hs_bd : (h ^ 2) ^ s ≤ h ^ (2 * (m : ℝ) + ((l : ℝ) + 1) - 2 * δ) := by
      calc (h ^ 2) ^ s
          ≤ (h ^ 2) ^ ((m : ℝ) + ((l : ℝ) + 1) / 2 - δ) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) hsq_le hs
        _ = h ^ (2 * ((m : ℝ) + ((l : ℝ) + 1) / 2 - δ)) := sq_rpow hh_pos
        _ = h ^ (2 * (m : ℝ) + ((l : ℝ) + 1) - 2 * δ) := by congr 1; ring
    have hℓl : ℓ ^ (l : ℝ) = h ^ ((1 + 10 * δ) * (l : ℝ)) := by
      dsimp only [ℓ]
      rw [← Real.rpow_mul hh_pos.le]
    calc ℓ ^ (l : ℝ) * (h ^ 2) ^ s / H
        ≤ h ^ ((1 + 10 * δ) * (l : ℝ)) * h ^ (2 * (m : ℝ) + ((l : ℝ) + 1) - 2 * δ) /
            h ^ (2 * n - 1 + 2 * δ) := by
          rw [hℓl]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs_bd (by positivity)) hH_pos.le
      _ = h ^ (((1 + 10 * δ) * (l : ℝ) + (2 * (m : ℝ) + ((l : ℝ) + 1) - 2 * δ)) -
            (2 * n - 1 + 2 * δ)) := by
          rw [← Real.rpow_add hh_pos, ← Real.rpow_sub hh_pos]
      _ = h ^ (10 * δ * (l : ℝ) - 4 * δ) := by
          congr 1; dsimp only [n]; ring
  calc ∑ x ∈ X, ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
          (badMatSet (f x) ψ H ℓ).indicator
            (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w)
      ≤ ∑ x ∈ X, ENNReal.ofReal ((4 / H) * C_mol * ℓ ^ (l : ℝ) * ∫ A, f x A ^ 2) :=
        Finset.sum_le_sum hterm_le
    _ = ENNReal.ofReal (∑ x ∈ X, (4 / H) * C_mol * ℓ ^ (l : ℝ) * ∫ A, f x A ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun x _ =>
          mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)).symm
    _ = ENNReal.ofReal ((4 / H) * C_mol * ℓ ^ (l : ℝ) * ∑ x ∈ X, ∫ A, f x A ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (h ^ (2 * δ) / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (4 / H) * C_mol * ℓ ^ (l : ℝ) * ∑ x ∈ X, ∫ A, f x A ^ 2
            ≤ (4 / H) * C_mol * ℓ ^ (l : ℝ) *
                ((volume (box (l + 1) m 1)).toReal * (n * h ^ 2) ^ s) :=
              mul_le_mul_of_nonneg_left hsum_sq (by positivity)
          _ = 4 * C_mol * n ^ s * (volume (box (l + 1) m 1)).toReal *
                (ℓ ^ (l : ℝ) * (h ^ 2) ^ s / H) := by
              rw [Real.mul_rpow (by positivity) (sq_nonneg h)]
              ring
          _ ≤ 4 * C_mol * n ^ s * (volume (box (l + 1) m 1)).toReal *
                h ^ (10 * δ * (l : ℝ) - 4 * δ) :=
              mul_le_mul_of_nonneg_left hexp_le
                (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCmol)
                  (Real.rpow_nonneg (by positivity) s)) ENNReal.toReal_nonneg)
          _ ≤ h ^ (2 * δ) / 2 := by
              have h8 : 2 * (4 * C_mol * n ^ s * (volume (box (l + 1) m 1)).toReal *
                  h ^ (10 * δ * (l : ℝ) - 4 * δ)) =
                  8 * C_mol * ((l : ℝ) + 1 + m) ^ s * (volume (box (l + 1) m 1)).toReal *
                  hOf j ^ (10 * δ * (l : ℝ) - 4 * δ) := by dsimp only [n, h]; ring
              linarith [herr]

private lemma lintegral_box_wbox_sum_split {α : Type*} (X : Finset α)
    (F : Mat (l + 1) m → E l → ℝ≥0∞)
    (a b : α → Mat (l + 1) m × E l → ℝ≥0∞)
    (ha : ∀ x, Measurable (a x)) (hb : ∀ x, Measurable (b x))
    (hpt : ∀ A ∈ box (l + 1) m 1, ∀ w ∈ wbox l,
      F A w ≤ (∑ x ∈ X, a x (A, w)) + (∑ x ∈ X, b x (A, w))) :
    ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, F A w ≤
      (∑ x ∈ X, ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, a x (A, w)) +
      (∑ x ∈ X, ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, b x (A, w)) := by
  have h1 : ∀ A ∈ box (l + 1) m 1,
      ∫⁻ w in wbox l, F A w ≤
        (∑ x ∈ X, ∫⁻ w in wbox l, a x (A, w)) + (∑ x ∈ X, ∫⁻ w in wbox l, b x (A, w)) := by
    intro A hA
    have haA : ∀ x, Measurable fun w : E l => a x (A, w) := fun x =>
      (ha x).comp measurable_prodMk_left
    have hbA : ∀ x, Measurable fun w : E l => b x (A, w) := fun x =>
      (hb x).comp measurable_prodMk_left
    calc ∫⁻ w in wbox l, F A w
        ≤ ∫⁻ w in wbox l, ((∑ x ∈ X, a x (A, w)) + (∑ x ∈ X, b x (A, w))) :=
          setLIntegral_mono' (measurableSet_wbox l) fun w hw => hpt A hA w hw
      _ = (∫⁻ w in wbox l, ∑ x ∈ X, a x (A, w)) + (∫⁻ w in wbox l, ∑ x ∈ X, b x (A, w)) :=
          lintegral_add_left (Finset.measurable_sum X fun x _ => haA x) _
      _ = (∑ x ∈ X, ∫⁻ w in wbox l, a x (A, w)) + (∑ x ∈ X, ∫⁻ w in wbox l, b x (A, w)) := by
          rw [lintegral_sum_finset X fun x _ => haA x, lintegral_sum_finset X fun x _ => hbA x]
  have ha_out : ∀ x, Measurable fun A : Mat (l + 1) m => ∫⁻ w in wbox l, a x (A, w) := fun x =>
    (ha x).lintegral_prod_right'
  have hb_out : ∀ x, Measurable fun A : Mat (l + 1) m => ∫⁻ w in wbox l, b x (A, w) := fun x =>
    (hb x).lintegral_prod_right'
  calc ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, F A w
      ≤ ∫⁻ A in box (l + 1) m 1,
          ((∑ x ∈ X, ∫⁻ w in wbox l, a x (A, w)) + (∑ x ∈ X, ∫⁻ w in wbox l, b x (A, w))) :=
        setLIntegral_mono' (isCompact_box (l + 1) m 1).measurableSet h1
    _ = (∫⁻ A in box (l + 1) m 1, ∑ x ∈ X, ∫⁻ w in wbox l, a x (A, w)) +
        (∫⁻ A in box (l + 1) m 1, ∑ x ∈ X, ∫⁻ w in wbox l, b x (A, w)) :=
        lintegral_add_left (Finset.measurable_sum X fun x _ => ha_out x) _
    _ = (∑ x ∈ X, ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, a x (A, w)) +
        (∑ x ∈ X, ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, b x (A, w)) := by
        rw [lintegral_sum_finset X fun x _ => ha_out x, lintegral_sum_finset X fun x _ => hb_out x]

private lemma lintegral_G_eq_ofReal (g : Mat (l + 1) m → ℝ) (hg : Measurable g)
    (hg0 : ∀ A, 0 ≤ g A) (hg1 : ∀ A, g A ≤ 1)
    (hgc : ∀ A, A ∉ box (l + 1) m 1 → g A = 0)
    (U : Set (Mat (l + 1) m × E l)) (hU : MeasurableSet U) :
    (∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
      U.indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w)) =
      ENNReal.ofReal (∫ q in U, g q.1 ∂(volume.prod (volume.restrict (wbox l)))) := by
  let μ := (volume : Measure (Mat (l + 1) m)).prod (volume.restrict (wbox l))
  have hlt : ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
      U.indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) < ⊤ := by
    have hle : ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
        U.indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) ≤
        ∫⁻ _A in box (l + 1) m 1, ∫⁻ _w in wbox l, (1 : ℝ≥0∞) := by
      refine lintegral_mono fun A => lintegral_mono fun w => ?_
      by_cases hAw : (A, w) ∈ U
      · simp only [Set.indicator, if_pos hAw]
        exact (ENNReal.ofReal_le_ofReal (hg1 A)).trans (by simp)
      · simp [Set.indicator, hAw]
    refine lt_of_le_of_lt hle ?_
    simp only [setLIntegral_const, one_mul]
    exact ENNReal.mul_lt_top (volume_wbox_lt_top l) (volume_box_lt_top (l + 1) m 1)
  have h1 : ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
      U.indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) =
      ∫⁻ q in U, ENNReal.ofReal (g q.1) ∂μ := by
    have hbox : ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
        U.indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) =
        ∫⁻ A, ∫⁻ w in wbox l,
          U.indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (g q.1)) (A, w) := by
      rw [← lintegral_indicator (isCompact_box (l + 1) m 1).measurableSet]
      refine lintegral_congr fun A => ?_
      by_cases hA : A ∈ box (l + 1) m 1
      · exact Set.indicator_of_mem hA _
      · simp [Set.indicator, hA, hgc A hA]
    rw [hbox, ← lintegral_prod (fun q : Mat (l + 1) m × E l =>
        U.indicator (fun q => ENNReal.ofReal (g q.1)) q)
        ((ENNReal.measurable_ofReal.comp (hg.comp measurable_fst)).indicator hU).aemeasurable,
      lintegral_indicator hU]
  have h2 : ∫ q in U, g q.1 ∂μ = (∫⁻ q in U, ENNReal.ofReal (g q.1) ∂μ).toReal := by
    have hpt : (fun q : Mat (l + 1) m × E l => g q.1) =
        fun q => (ENNReal.ofReal (g q.1)).toReal := by
      funext q; exact (ENNReal.toReal_ofReal (hg0 q.1)).symm
    rw [hpt]
    exact integral_toReal
      (ENNReal.measurable_ofReal.comp (hg.comp measurable_fst)).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  rw [h1, h2, ENNReal.ofReal_toReal (h1 ▸ hlt).ne]

private lemma good_mass_step (hl : 2 ≤ l) (hm : 1 ≤ m) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 100) (h20δ : 20 * δ < ε)
    {K : Set (Z (l + 1) m)} (hK : IsCompact K) {B R : ℝ} (hB : 0 ≤ B)
    (hKB : ∀ z ∈ K, ‖z‖ ≤ B) (hR2 : 2 ≤ R)
    (hRline : (2 * (2 * (l : ℝ) + 1 + (m : ℝ) * ((l : ℝ) + 1)) + 1) * ((l : ℝ) + 1 + m) ≤ R)
    {s : ℝ} (hs : (m : ℝ) + ((l : ℝ) + 1) / 2 - δ ≤ s)
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (ψ : SchwartzMap (E m) ℝ) {C₀ C_L C_mol : ℝ} {L : ℕ}
    (hC₀ : 0 < C₀) (hψ0 : ∀ u : E m, |ψ u| ≤ C₀)
    (hCL : 0 < C_L) (hψL : ∀ u : E m, ‖u‖ ^ L * |ψ u| ≤ C_L)
    (hCmol : 0 ≤ C_mol)
    (hmol : ∀ g : Mat (l + 1) m → ℝ, Measurable g → (∀ A, A ∉ box (l + 1) m 1 → g A = 0) →
      (∃ B', ∀ A, |g A| ≤ B') → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        ∫⁻ w in wbox l, ∫⁻ v, ENNReal.ofReal
          ((((∫ B' : Mat l m, g (joinA w v B')) - ∫ v' : E m, ρ ^ (-(m : ℝ)) * ψ (ρ⁻¹ • (v - v')) *
              ∫ B' : Mat l m, g (joinA w v' B'))) ^ 2) ≤
            ENNReal.ofReal (C_mol * ρ ^ (l : ℝ) * ∫ A, g A ^ 2))
    {j : ℕ} (hj1 : 1 ≤ j)
    (htail : 4 * C_L * (volume (box (l + 1) m 1)).toReal *
        hOf j ^ (10 * δ * (L : ℝ) - (m : ℝ) * (1 + 10 * δ)) ≤
      hOf j ^ (2 * ((l : ℝ) + 1 + m) - 1 + 2 * δ))
    (herr : 8 * C_mol * ((l : ℝ) + 1 + m) ^ s * (volume (box (l + 1) m 1)).toReal *
        hOf j ^ (10 * δ * (l : ℝ) - 4 * δ) ≤
      hOf j ^ (2 * δ))
    (hfinal : 2 * hOf j ^ ε ≤ hOf j ^ (2 * δ))
    (htriples : ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) ≤
      ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
        σ A {z | z ∈ K ∧
          (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) ≤
            (σ A).real (lineTube w (slope A w) z (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j)) ∧
          z ∈ heavy (fiberM σ w (slope A w)) j ((l : ℝ) + 1 + m - 1 / 2 + δ)}) :
    let h := hOf j
    let X := (activeCubes K B j).image (corner j)
    let f := cubeMass σ j X
    let thresh := (h ^ (2 * ((l : ℝ) + 1 + m) - 1 + 2 * δ) / (4 * C₀)) *
      (h ^ (1 + 10 * δ)) ^ (m : ℝ)
    let S := slopeSet l m h thresh f
    let G := goodSet l m R ε h X f S
    h ^ ε ≤ ∑ x ∈ X, ∫ q in G x, f x q.1 ∂(volume.prod (volume.restrict (wbox l))) := by
  intro h X f thresh S G
  have hh_pos : 0 < h := hOf_pos j
  have hh_lt : h < 1 := hOf_lt_one hj1
  have hh_sq : h ^ 2 = (2 : ℝ)⁻¹ ^ j := hOf_sq j
  let n : ℝ := (l : ℝ) + 1 + m
  let H : ℝ := h ^ (2 * n - 1 + 2 * δ)
  let ℓ : ℝ := h ^ (1 + 10 * δ)
  have hX_corner : ∀ x ∈ X, corner j (cell j x) = x := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    rw [cell_corner]
  have hX_inj : Set.InjOn (cell j) (X : Set (Z (l + 1) m)) := by
    intro x hx y hy hxy
    rw [← hX_corner x hx, ← hX_corner y hy, hxy]
  have hf_meas : ∀ x, Measurable (f x) := by
    intro x
    unfold f cubeMass
    by_cases hx : x ∈ X
    · simp only [if_pos hx]
      exact ENNReal.measurable_toReal.comp
        (ProbabilityTheory.Kernel.measurable_coe σ (measurableSet_cube_loc j (cell j x)))
    · simp only [if_neg hx]
      exact measurable_const
  have hf_nonneg : ∀ x A, 0 ≤ f x A := by
    intro x A; unfold f cubeMass; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl
  have hf_le_one : ∀ x A, f x A ≤ 1 := by
    intro x A; unfold f cubeMass; split_ifs
    · exact real_le_of_le_ofReal zero_le_one le_rfl
        ((measure_mono (subset_univ _)).trans (hσ.mass_le A) |>.trans (by simp))
    · exact zero_le_one
  have hf_chart : ∀ x A, A ∉ box (l + 1) m 1 → f x A = 0 := by
    intro x A hA; unfold f cubeMass; split_ifs; simp [hσ.chart A hA]; rfl
  have hG_meas : ∀ x, MeasurableSet (G x) := fun x =>
    measurableSet_goodSet R ε h thresh X f hf_meas hf_nonneg (fun y => ⟨1, hf_le_one y⟩) hf_chart x
  have hM_eq_fiber : ∀ x ∈ X, ∀ (w : E l) (v : E m),
      ∫ B' : Mat l m, f x (joinA w v B') = (fiberM σ w v).real (cube j (cell j x)) := by
    intro x hx w v
    have hq : MeasurableSet (cube j (cell j x)) := measurableSet_cube_loc j (cell j x)
    have hfx : ∀ B' : Mat l m, f x (joinA w v B') = (σ (joinA w v B') (cube j (cell j x))).toReal := by
      intro B'; simp [f, cubeMass, hx, Measure.real]
    simp_rw [hfx]
    have hjoin_B : Measurable fun B' : Mat l m => joinA w v B' :=
      measurable_joinA.comp (measurable_const.prodMk measurable_id :
        Measurable fun B' : Mat l m => ((w, v), B'))
    have hmeas_B : Measurable fun B' : Mat l m => σ (joinA w v B') := σ.measurable.comp hjoin_B
    have hbind : fiberM σ w v (cube j (cell j x)) =
        ∫⁻ B' : Mat l m, σ (joinA w v B') (cube j (cell j x)) :=
      Measure.bind_apply hq hmeas_B.aemeasurable
    rw [Measure.real, hbind]
    exact integral_toReal
      ((ProbabilityTheory.Kernel.measurable_coe σ hq).comp hjoin_B).aemeasurable
      (Filter.Eventually.of_forall fun B' =>
        lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (hσ.mass_le _)) ENNReal.one_lt_top)
  have hBad_meas : ∀ x, MeasurableSet (badMatSet (f x) ψ H ℓ) := fun x =>
    measurableSet_badMatSet (f x) (hf_meas x) (hf_nonneg x) ψ H ℓ
  have hK_zero : ∀ A : Mat (l + 1) m, σ A Kᶜ = 0 := by
    intro A
    obtain ⟨F, _, hFsub, hF0⟩ := hσ.carrier A
    have hsub : Kᶜ ⊆ Fᶜ := compl_subset_compl.mpr (hFsub.trans fun _ hz => hz.1)
    exact le_antisymm ((measure_mono hsub).trans (le_of_eq hF0)) bot_le
  let E_set : Mat (l + 1) m → E l → Set (Z (l + 1) m) := fun A w =>
    {z | z ∈ K ∧
      (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) ≤
        (σ A).real (lineTube w (slope A w) z (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j)) ∧
      z ∈ heavy (fiberM σ w (slope A w)) j ((l : ℝ) + 1 + m - 1 / 2 + δ)}
  have hpt_E : ∀ A ∈ box (l + 1) m 1, ∀ w ∈ wbox l,
      σ A (E_set A w) ≤
        (∑ x ∈ X, (G x).indicator
          (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w)) +
        (∑ x ∈ X, (badMatSet (f x) ψ H ℓ).indicator
          (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w)) := by
    intro A hA w hw
    classical
    let X₁ := X.filter fun x => (A, w) ∈ G x ∨ (A, w) ∈ badMatSet (f x) ψ H ℓ
    have hcov : E_set A w ⊆ ⋃ x ∈ X₁, cube j (cell j x) := by
      intro z ⟨hzK, hzline, hzheavy⟩
      let q := cell j z
      let x := corner j q
      have hq : q ∈ activeCubes K B j := mem_activeCubes_of_mem hKB hzK
      have hxX : x ∈ X := Finset.mem_image_of_mem _ hq
      have hcellx : cell j x = q := cell_corner j q
      have hH_eq : H = (2 : ℝ) ^ (-(j : ℝ) * ((l : ℝ) + 1 + m - 1 / 2 + δ)) := by
        dsimp only [H, n, h]
        rw [hOf_rpow]
        congr 1; ring
      have hM_ge : H ≤ slopeAvg (f x) w (slope A w) := by
        change H ≤ ∫ B' : Mat l m, f x (joinA w (slope A w) B')
        rw [hM_eq_fiber x hxX w (slope A w), hcellx, hH_eq]
        exact hzheavy
      have hx₁ : x ∈ X₁ := by
        rw [Finset.mem_filter]
        refine ⟨hxX, ?_⟩
        by_cases hmt : |slopeMol (f x) ψ ℓ w (slope A w)| < H / 2
        · exact Or.inr ⟨hM_ge, hmt⟩
        · push_neg at hmt
          left
          have hdir := mollify_mem_slopeSet hm hδ ψ hC₀ hψ0 hCL hψL hj1 htail f x
            (hf_meas x) (hf_nonneg x) (hf_le_one x) (hf_chart x) hA hw hmt
          have hline_sum : h ^ ((l : ℝ) + 2 * m + ε) ≤
              ∑ y ∈ X with ‖quot w (slope A w) (y - x)‖ ≤ R * h ^ 2, f y A := by
            haveI : IsFiniteMeasure (σ A) := ⟨lt_of_le_of_lt (hσ.mass_le A) ENNReal.one_lt_top⟩
            let T := lineTube w (slope A w) z (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j)
            have hT_le_TK : (σ A).real T ≤ (σ A).real (T ∩ K) := by
              have hsubK : T ⊆ (T ∩ K) ∪ Kᶜ := fun z' hz' => by
                by_cases h' : z' ∈ K
                · exact Or.inl ⟨hz', h'⟩
                · exact Or.inr h'
              have hle' : σ A T ≤ σ A (T ∩ K) :=
                calc σ A T ≤ σ A ((T ∩ K) ∪ Kᶜ) := measure_mono hsubK
                  _ ≤ σ A (T ∩ K) + σ A Kᶜ := measure_union_le _ _
                  _ = σ A (T ∩ K) := by rw [hK_zero A, add_zero]
              exact ENNReal.toReal_mono (measure_ne_top (σ A) _) hle'
            let Fy := X.filter (fun y => ‖quot w (slope A w) (y - x)‖ ≤ R * h ^ 2)
            have hsub_Fy : T ∩ K ⊆ ⋃ y ∈ Fy, cube j (cell j y) := by
              simpa [T, Fy, X, x, hh_sq] using
                lineTube_subset_cubes hKB hRline hA hw (rfl : z ∈ cube j q)
            have hFy_inj : Set.InjOn (cell j) (Fy : Set (Z (l + 1) m)) :=
              hX_inj.mono fun y hy => (Finset.mem_filter.mp hy).1
            have hsum_eq : ∑ y ∈ Fy, f y A = (σ A).real (⋃ y ∈ Fy, cube j (cell j y)) := by
              rw [← sum_measureReal_cube_eq j Fy hFy_inj]
              refine Finset.sum_congr rfl fun y hy => ?_
              have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
              simp [f, cubeMass, hyX]
            have hpow_le : h ^ ((l : ℝ) + 2 * m + ε) ≤
                (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) := by
              have h20 : h ^ ((l : ℝ) + 2 * m + 20 * δ) =
                  (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) := by
                dsimp only [h]
                rw [hOf_rpow]
                congr 1; ring
              rw [← h20]
              exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh_lt.le (by linarith)
            calc h ^ ((l : ℝ) + 2 * m + ε)
                ≤ (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) := hpow_le
              _ ≤ (σ A).real T := hzline
              _ ≤ (σ A).real (T ∩ K) := hT_le_TK
              _ ≤ (σ A).real (⋃ y ∈ Fy, cube j (cell j y)) :=
                  ENNReal.toReal_mono (measure_ne_top (σ A) _) (measure_mono hsub_Fy)
              _ = ∑ y ∈ Fy, f y A := hsum_eq.symm
          exact ⟨hw, hdir, hline_sum⟩
      refine Set.mem_biUnion hx₁ ?_
      rw [hcellx]
      exact rfl
    have hcube_eq : ∀ x ∈ X, σ A (cube j (cell j x)) = ENNReal.ofReal (f x A) := by
      intro x hx
      have hlt : σ A (cube j (cell j x)) < ⊤ :=
        lt_of_le_of_lt ((measure_mono (subset_univ _)).trans (hσ.mass_le A)) ENNReal.one_lt_top
      simp only [f, cubeMass, if_pos hx, Measure.real, ENNReal.ofReal_toReal hlt.ne]
    calc σ A (E_set A w)
        ≤ σ A (⋃ x ∈ X₁, cube j (cell j x)) := measure_mono hcov
      _ ≤ ∑ x ∈ X₁, σ A (cube j (cell j x)) := measure_biUnion_finset_le X₁ _
      _ = ∑ x ∈ X,
            if (A, w) ∈ G x ∨ (A, w) ∈ badMatSet (f x) ψ H ℓ then σ A (cube j (cell j x)) else 0 :=
          Finset.sum_filter _ _
      _ ≤ ∑ x ∈ X,
            ((G x).indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w) +
             (badMatSet (f x) ψ H ℓ).indicator
               (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [hcube_eq x hx]
          by_cases hg : (A, w) ∈ G x <;> by_cases hb : (A, w) ∈ badMatSet (f x) ψ H ℓ <;>
            simp [Set.indicator, hg, hb, le_self_add]
      _ = (∑ x ∈ X, (G x).indicator
            (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w)) +
          (∑ x ∈ X, (badMatSet (f x) ψ H ℓ).indicator
            (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w)) :=
          Finset.sum_add_distrib
  have hG_fn_meas : ∀ x, Measurable fun q : Mat (l + 1) m × E l =>
      (G x).indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) q := fun x =>
    (ENNReal.measurable_ofReal.comp ((hf_meas x).comp measurable_fst)).indicator (hG_meas x)
  have hB_fn_meas : ∀ x, Measurable fun q : Mat (l + 1) m × E l =>
      (badMatSet (f x) ψ H ℓ).indicator
        (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) q := fun x =>
    (ENNReal.measurable_ofReal.comp ((hf_meas x).comp measurable_fst)).indicator (hBad_meas x)
  have hint_split := lintegral_box_wbox_sum_split X (fun A w => σ A (E_set A w))
    (fun x q => (G x).indicator (fun q => ENNReal.ofReal (f x q.1)) q)
    (fun x q => (badMatSet (f x) ψ H ℓ).indicator (fun q => ENNReal.ofReal (f x q.1)) q)
    hG_fn_meas hB_fn_meas hpt_E
  have hG_term_eq : ∀ x ∈ X,
      (∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
        (G x).indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w)) =
        ENNReal.ofReal (∫ q in G x, f x q.1 ∂(volume.prod (volume.restrict (wbox l)))) :=
    fun x _ => lintegral_G_eq_ofReal (f x) (hf_meas x) (hf_nonneg x) (hf_le_one x) (hf_chart x)
      (G x) (hG_meas x)
  have hbad_le := bad_mol_sum_le (B := B) hl hm hδ hs hσ ψ hCmol hmol hj1 herr
  have h2δ_eq : (2 : ℝ) ^ (-(j : ℝ) * δ) = h ^ (2 * δ) := by
    dsimp only [h]
    rw [hOf_rpow]
    congr 1; ring
  have hS_nonneg : 0 ≤ ∑ x ∈ X, ∫ q in G x, f x q.1 ∂(volume.prod (volume.restrict (wbox l))) :=
    Finset.sum_nonneg fun x _ => integral_nonneg fun q => hf_nonneg x q.1
  have hcomb : ENNReal.ofReal (h ^ (2 * δ)) ≤
      ENNReal.ofReal ((∑ x ∈ X, ∫ q in G x, f x q.1 ∂(volume.prod (volume.restrict (wbox l)))) +
        h ^ (2 * δ) / 2) := by
    calc ENNReal.ofReal (h ^ (2 * δ))
        = ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) := by rw [h2δ_eq]
      _ ≤ ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l, σ A (E_set A w) := htriples
      _ ≤ (∑ x ∈ X, ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
            (G x).indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w)) +
          (∑ x ∈ X, ∫⁻ A in box (l + 1) m 1, ∫⁻ w in wbox l,
            (badMatSet (f x) ψ H ℓ).indicator
              (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w)) := hint_split
      _ ≤ (∑ x ∈ X, ENNReal.ofReal (∫ q in G x, f x q.1 ∂(volume.prod (volume.restrict (wbox l))))) +
          ENNReal.ofReal (h ^ (2 * δ) / 2) := by
          refine add_le_add ?_ hbad_le
          exact le_of_eq (Finset.sum_congr rfl hG_term_eq)
      _ = ENNReal.ofReal (∑ x ∈ X, ∫ q in G x, f x q.1 ∂(volume.prod (volume.restrict (wbox l)))) +
          ENNReal.ofReal (h ^ (2 * δ) / 2) := by
          congr 1
          exact (ENNReal.ofReal_sum_of_nonneg fun x _ =>
            integral_nonneg fun q => hf_nonneg x q.1).symm
      _ = ENNReal.ofReal ((∑ x ∈ X, ∫ q in G x, f x q.1 ∂(volume.prod (volume.restrict (wbox l)))) +
            h ^ (2 * δ) / 2) :=
          (ENNReal.ofReal_add hS_nonneg (by positivity)).symm
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hS_nonneg (by positivity))).mp hcomb
  have hfinal' : 2 * h ^ ε ≤ h ^ (2 * δ) := hfinal
  linarith

/-! ### Main theorem -/

/-- The counting data exist at arbitrarily small scales. -/
theorem upper_scale (hl : 2 ≤ l) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 100 ∧ ∀ (K : Set (Z (l + 1) m)), IsCompact K → ∀ (s C C' : ℝ)
      (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)),
      (m : ℝ) + ((l : ℝ) + 1) / 2 - δ ≤ s → TestFamily K s σ → avg σ ≠ 0 →
      Frost (avg σ) ((m : ℝ) + l + 1 - δ) C →
      (∀ A, ∀ p : E m, ∀ t : ℝ, 0 < t → t ≤ 1 →
        ((σ A).map (PA A)) (Metric.closedBall p t) ≤ ENNReal.ofReal (C' * t ^ ((m : ℝ) - 7 * δ))) →
      ∃ R : ℝ, 1 ≤ R ∧ ∀ h₀ : ℝ, 0 < h₀ → ∃ (h : ℝ) (X : Finset (Z (l + 1) m))
        (f : Z (l + 1) m → Mat (l + 1) m → ℝ) (S : Z (l + 1) m → E l → Finset (E m))
        (G : Z (l + 1) m → Set (Mat (l + 1) m × E l)), h < h₀ ∧ OneScale l m R ε h X f S G := by
  let δ : ℝ := min (ε / (1000 * ((l : ℝ) + m + 1))) (1 / 200)
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hδ1 : δ < 1 / 100 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_mul : 1000 * ((l : ℝ) + m + 1) * δ ≤ ε := by
    have h1 : δ ≤ ε / (1000 * ((l : ℝ) + m + 1)) := min_le_left _ _
    have hpos : 0 < 1000 * ((l : ℝ) + m + 1) := by positivity
    rw [le_div_iff₀ hpos] at h1
    linarith
  have hl_r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2δ : 2 * δ < ε := by nlinarith
  have h14δ : 14 * δ < ε := by nlinarith
  have h20δ : 20 * δ < ε := by nlinarith
  have hm10δ : (2 + 10 * (m : ℝ)) * δ < ε := by nlinarith
  have hm14δ : (4 + 10 * (m : ℝ)) * δ < ε := by nlinarith
  refine ⟨δ, hδ, hδ1, fun K hK s C C' σ hs hσ hσ0 hμ hbase => ?_⟩
  obtain ⟨B₀, hB₀⟩ := hK.isBounded.subset_closedBall (0 : Z (l + 1) m)
  let B : ℝ := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hKB : ∀ z ∈ K, ‖z‖ ≤ B := fun z hz => by
    have h1 : ‖z‖ ≤ B₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hB₀ hz
    exact h1.trans (le_max_left _ _)
  let Rline : ℝ := (2 * (2 * (l : ℝ) + 1 + (m : ℝ) * ((l : ℝ) + 1)) + 1) * ((l : ℝ) + 1 + m)
  let R : ℝ := max (max (max 2 (m : ℝ)) (B + ((l : ℝ) + 1 + m))) Rline
  have hR2 : 2 ≤ R :=
    ((le_max_left 2 (m : ℝ)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hR1 : 1 ≤ R := by linarith
  have hRm : (m : ℝ) ≤ R :=
    ((le_max_right 2 (m : ℝ)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hRB : B + ((l : ℝ) + 1 + m) ≤ R :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hRline : Rline ≤ R := le_max_right _ _
  refine ⟨R, hR1, fun h₀ hh₀ => ?_⟩
  obtain ⟨ψ, a, ha, hψ⟩ := exists_mollifier m
  obtain ⟨C_mol, hCmol, hmol⟩ := sampling_mollify l m (by omega) ψ a ha hψ
  obtain ⟨C₀, hC₀, hψ0'⟩ := schwartz_decay_bound ψ 0
  have hψ0 : ∀ u : E m, |ψ u| ≤ C₀ := fun u => by simpa using hψ0' u
  obtain ⟨L, hL⟩ := exists_nat_gt
    ((2 * ((l : ℝ) + 1 + m) + (m : ℝ) * (1 + 10 * δ) + 2 * δ) / (10 * δ))
  have hL_exp : 2 * ((l : ℝ) + 1 + m) - 1 + 2 * δ <
      10 * δ * (L : ℝ) - (m : ℝ) * (1 + 10 * δ) := by
    have h1 := (div_lt_iff₀ (show (0 : ℝ) < 10 * δ by positivity)).mp hL
    linarith
  obtain ⟨C_L, hCL, hψL⟩ := schwartz_decay_bound ψ L
  let n : ℝ := (l : ℝ) + 1 + m
  let C_base : ℝ := R + (1 + (m : ℝ) * ((l : ℝ) + 1)) * n
  have hCbase : 0 < C_base := by positivity
  let V_box : ℝ := (volume (box (l + 1) m 1)).toReal
  let C_card : ℝ := (4 * C₀) * ((4 * m + 1 : ℝ) ^ m) * (max C 0 * n ^ (n - δ))
  have h_ev : ∀ᶠ j : ℕ in atTop,
      1 ≤ j ∧
      hOf j < h₀ ∧
      n ^ s * hOf j ^ (2 * (m : ℝ) + (l + 1) - 2 * δ) ≤
        hOf j ^ (2 * (m : ℝ) + (l + 1) - ε) ∧
      ((l : ℝ) + 2 + m) ^ s * hOf j ^ (-2 * δ) ≤ hOf j ^ (-ε) ∧
      C_base * hOf j ^ (2 : ℝ) ≤ 1 ∧
      (max C' 0 * C_base ^ ((m : ℝ) - 7 * δ)) * hOf j ^ (2 * (m : ℝ) - 14 * δ) ≤
        hOf j ^ (2 * (m : ℝ) - ε) ∧
      (4 * C₀) * hOf j ^ (2 * n + (m : ℝ) - 1 + ε) ≤
        hOf j ^ (2 * n + (m : ℝ) - 1 + (2 + 10 * (m : ℝ)) * δ) ∧
      C_card * hOf j ^ (1 - (m : ℝ) - (4 + 10 * (m : ℝ)) * δ) ≤ hOf j ^ (1 - (m : ℝ) - ε) ∧
      4 * C_L * V_box * hOf j ^ (10 * δ * (L : ℝ) - (m : ℝ) * (1 + 10 * δ)) ≤
        hOf j ^ (2 * n - 1 + 2 * δ) ∧
      8 * C_mol * n ^ s * V_box * hOf j ^ (10 * δ * (l : ℝ) - 4 * δ) ≤
        hOf j ^ (2 * δ) ∧
      2 * hOf j ^ ε ≤ hOf j ^ (2 * δ) := by
    have h1 : ∀ᶠ j : ℕ in atTop, 1 ≤ j := eventually_ge_atTop 1
    have h2 : ∀ᶠ j : ℕ in atTop, hOf j < h₀ := eventually_hOf_lt hh₀
    have h3 : ∀ᶠ j : ℕ in atTop,
        n ^ s * hOf j ^ (2 * (m : ℝ) + (l + 1) - 2 * δ) ≤
          hOf j ^ (2 * (m : ℝ) + (l + 1) - ε) :=
      eventually_const_mul_hOf_pow_le (by linarith)
    have h4 : ∀ᶠ j : ℕ in atTop,
        ((l : ℝ) + 2 + m) ^ s * hOf j ^ (-2 * δ) ≤ hOf j ^ (-ε) :=
      eventually_const_mul_hOf_pow_le (by linarith)
    have h5 : ∀ᶠ j : ℕ in atTop, C_base * hOf j ^ (2 : ℝ) ≤ 1 :=
      eventually_const_mul_hOf_le zero_lt_two
    have h6 : ∀ᶠ j : ℕ in atTop,
        (max C' 0 * C_base ^ ((m : ℝ) - 7 * δ)) * hOf j ^ (2 * (m : ℝ) - 14 * δ) ≤
          hOf j ^ (2 * (m : ℝ) - ε) :=
      eventually_const_mul_hOf_pow_le (by linarith)
    have h7 : ∀ᶠ j : ℕ in atTop,
        (4 * C₀) * hOf j ^ (2 * n + (m : ℝ) - 1 + ε) ≤
          hOf j ^ (2 * n + (m : ℝ) - 1 + (2 + 10 * (m : ℝ)) * δ) :=
      eventually_const_mul_hOf_pow_le (by linarith)
    have h8 : ∀ᶠ j : ℕ in atTop,
        C_card * hOf j ^ (1 - (m : ℝ) - (4 + 10 * (m : ℝ)) * δ) ≤ hOf j ^ (1 - (m : ℝ) - ε) :=
      eventually_const_mul_hOf_pow_le (by linarith)
    have h9 : ∀ᶠ j : ℕ in atTop,
        4 * C_L * V_box * hOf j ^ (10 * δ * (L : ℝ) - (m : ℝ) * (1 + 10 * δ)) ≤
          hOf j ^ (2 * n - 1 + 2 * δ) :=
      eventually_const_mul_hOf_pow_le hL_exp
    have h10 : ∀ᶠ j : ℕ in atTop,
        8 * C_mol * n ^ s * V_box * hOf j ^ (10 * δ * (l : ℝ) - 4 * δ) ≤
          hOf j ^ (2 * δ) :=
      eventually_const_mul_hOf_pow_le (by nlinarith)
    have h11 : ∀ᶠ j : ℕ in atTop, 2 * hOf j ^ ε ≤ hOf j ^ (2 * δ) :=
      eventually_const_mul_hOf_pow_le h2δ
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] with
      j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8 hj9 hj10 hj11
    exact ⟨hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8, hj9, hj10, hj11⟩
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp h_ev
  obtain ⟨j, hjj₀, htriples⟩ :=
    exists_scale_large_triples hl hm hδ hδ1 hK hs hσ hσ0 hμ hbase j₀
  obtain ⟨hj1, hh_lt_h₀, h_cube_bd, h_ball_bd, h_base_t, h_base_bd, h_heavy_bd,
    h_card_bd, h_tail_bd, h_err_bd, h_final_bd⟩ := hj₀ j hjj₀
  let h : ℝ := hOf j
  have hh_pos : 0 < h := hOf_pos j
  have hh_lt : h < 1 := hOf_lt_one hj1
  have hh_sq : h ^ 2 = (2 : ℝ)⁻¹ ^ j := hOf_sq j
  let Q := activeCubes K B j
  let X := Q.image (corner j)
  let f := cubeMass σ j X
  let H : ℝ := h ^ (2 * n - 1 + 2 * δ)
  let ℓ : ℝ := h ^ (1 + 10 * δ)
  let thresh : ℝ := (H / (4 * C₀)) * ℓ ^ (m : ℝ)
  let S := slopeSet l m h thresh f
  let G := goodSet l m R ε h X f S
  have hthresh_eq : thresh = (4 * C₀)⁻¹ * h ^ (2 * n + (m : ℝ) - 1 + (2 + 10 * (m : ℝ)) * δ) := by
    have hℓm : ℓ ^ (m : ℝ) = h ^ ((m : ℝ) + 10 * (m : ℝ) * δ) := by
      change (h ^ (1 + 10 * δ)) ^ (m : ℝ) = _
      rw [← Real.rpow_mul hh_pos.le]
      congr 1; ring
    have hmul : H * ℓ ^ (m : ℝ) = h ^ (2 * n + (m : ℝ) - 1 + (2 + 10 * (m : ℝ)) * δ) := by
      rw [hℓm]
      change h ^ (2 * n - 1 + 2 * δ) * h ^ ((m : ℝ) + 10 * (m : ℝ) * δ) = _
      rw [← Real.rpow_add hh_pos]
      congr 1; ring
    calc thresh = (H / (4 * C₀)) * ℓ ^ (m : ℝ) := rfl
      _ = (4 * C₀)⁻¹ * (H * ℓ ^ (m : ℝ)) := by ring
      _ = (4 * C₀)⁻¹ * h ^ (2 * n + (m : ℝ) - 1 + (2 + 10 * (m : ℝ)) * δ) := by rw [hmul]
  have hthresh_pos : 0 < thresh := by
    rw [hthresh_eq]
    exact mul_pos (inv_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hh_pos _)
  have hX_corner : ∀ x ∈ X, corner j (cell j x) = x := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    rw [cell_corner]
  have hX_inj : Set.InjOn (cell j) (X : Set (Z (l + 1) m)) := by
    intro x hx y hy hxy
    rw [← hX_corner x hx, ← hX_corner y hy, hxy]
  have hf_meas : ∀ x, Measurable (f x) := by
    intro x
    unfold f cubeMass
    by_cases hx : x ∈ X
    · simp only [if_pos hx]
      exact ENNReal.measurable_toReal.comp
        (ProbabilityTheory.Kernel.measurable_coe σ (measurableSet_cube_loc j (cell j x)))
    · simp only [if_neg hx]
      exact measurable_const
  have hf_nonneg : ∀ x A, 0 ≤ f x A := by
    intro x A
    unfold f cubeMass
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hf_le_one : ∀ x A, f x A ≤ 1 := by
    intro x A
    unfold f cubeMass
    split_ifs
    · exact real_le_of_le_ofReal zero_le_one le_rfl
        ((measure_mono (subset_univ _)).trans (hσ.mass_le A) |>.trans (by simp))
    · exact zero_le_one
  have hf_chart : ∀ x A, A ∉ box (l + 1) m 1 → f x A = 0 := by
    intro x A hA
    unfold f cubeMass
    split_ifs
    · simp [hσ.chart A hA]
    · rfl
  have hslopes_meas : ∀ x ∈ X, MeasurableSet {q : E l × E m | ∃ c ∈ S x q.1, ‖q.2 - c‖ ≤ h} := by
    intro x _
    have hset : {q : E l × E m | ∃ c ∈ S x q.1, ‖q.2 - c‖ ≤ h} =
        ⋃ p ∈ sGridBox l m h,
          ({q : E l × E m | q.1 ∈ wbox l} ∩
           {q : E l × E m | thresh ≤
             ∫ B' in {B' : Mat (l + 1) m | ‖slope B' q.1 - sCorner h p‖ ≤ 2 * h}, f x B'} ∩
           {q : E l × E m | ‖q.2 - sCorner h p‖ ≤ h}) := by
      ext q
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, S, slopeSet, Finset.mem_image,
        slopeIdx]
      constructor
      · rintro ⟨c, ⟨p, hp, rfl⟩, hqc⟩
        by_cases hw : q.1 ∈ wbox l
        · rw [if_pos hw, Finset.mem_filter] at hp
          exact ⟨p, hp.1, ⟨hw, hp.2⟩, hqc⟩
        · rw [if_neg hw] at hp
          exact absurd hp (Finset.notMem_empty p)
      · rintro ⟨p, hp, ⟨hw, hint⟩, hqc⟩
        refine ⟨sCorner h p, ⟨p, ?_, rfl⟩, hqc⟩
        rw [if_pos hw, Finset.mem_filter]
        exact ⟨hp, hint⟩
    rw [hset]
    refine MeasurableSet.biUnion (sGridBox l m h).countable_toSet fun p _ => ?_
    refine ((measurable_fst (measurableSet_wbox l)).inter ?_).inter ?_
    · exact measurableSet_le measurable_const
        ((measurable_slope_ball_integral (f x) (hf_meas x) (hf_nonneg x) ⟨1, hf_le_one x⟩
          (hf_chart x) (sCorner h p) (2 * h)).comp measurable_fst)
    · exact (isClosed_le (continuous_norm.comp (continuous_snd.sub continuous_const))
        continuous_const).measurableSet
  refine ⟨h, X, f, S, G, hh_lt_h₀, ?_⟩
  refine
    { h_pos := hh_pos
      h_lt := hh_lt
      bounded := fun x hx => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
        exact (norm_corner_le_of_mem_activeCubes hKB hq).trans hRB
      separated := fun x hx y hy hne => by
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hy
        have hqne : q ≠ q' := fun hqq => hne (congrArg (corner j) hqq)
        calc R⁻¹ * h ^ 2 ≤ 1 * h ^ 2 :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hR1) (sq_nonneg h)
          _ = (2 : ℝ)⁻¹ ^ j := by rw [one_mul, hh_sq]
          _ ≤ ‖corner j q - corner j q'‖ := corner_sep hqne
      meas := hf_meas
      nonneg := hf_nonneg
      chart := hf_chart
      mass := fun A => by
        haveI : IsFiniteMeasure (σ A) := ⟨lt_of_le_of_lt (hσ.mass_le A) ENNReal.one_lt_top⟩
        have hsum : ∑ x ∈ X, f x A = (σ A).real (⋃ x ∈ X, cube j (cell j x)) := by
          rw [← sum_measureReal_cube_eq j X hX_inj]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [f, cubeMass, hx]
        rw [hsum]
        exact real_le_of_le_ofReal zero_le_one le_rfl
          ((measure_mono (subset_univ _)).trans (hσ.mass_le A) |>.trans (by simp))
      cube_le := fun x hx A => by
        have hsub : cube j (cell j x) ⊆ Metric.closedBall x (n * h ^ 2) := by
          intro z hz
          rw [Metric.mem_closedBall, dist_eq_norm, ← hX_corner x hx, hh_sq]
          exact norm_sub_corner_le hz
        have hf_eq : f x A = (σ A).real (cube j (cell j x)) := by simp [f, cubeMass, hx]
        rw [hf_eq]
        have h1 : (σ A).real (cube j (cell j x)) ≤ (n * h ^ 2) ^ s := by
          have h1' := (measure_mono hsub).trans (hσ.frost A x (n * h ^ 2) (by positivity))
          rw [one_mul] at h1'
          exact real_le_of_le_ofReal (by positivity) le_rfl h1'
        have hsq_le : h ^ 2 ≤ 1 := by nlinarith
        have h2 : (h ^ 2) ^ s ≤ h ^ (2 * (m : ℝ) + (l + 1) - 2 * δ) := by
          calc (h ^ 2) ^ s ≤ (h ^ 2) ^ ((m : ℝ) + ((l : ℝ) + 1) / 2 - δ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) hsq_le hs
            _ = h ^ (2 * ((m : ℝ) + ((l : ℝ) + 1) / 2 - δ)) := sq_rpow hh_pos
            _ = h ^ (2 * (m : ℝ) + (l + 1) - 2 * δ) := by congr 1; ring
        calc (σ A).real (cube j (cell j x))
            ≤ (n * h ^ 2) ^ s := h1
          _ = n ^ s * (h ^ 2) ^ s := Real.mul_rpow (by positivity) (by positivity)
          _ ≤ n ^ s * h ^ (2 * (m : ℝ) + (l + 1) - 2 * δ) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ h ^ (2 * (m : ℝ) + (l + 1) - ε) := h_cube_bd
      ball_le := fun x hx A ρ hρ1 hρ2 => by
        haveI : IsFiniteMeasure (σ A) := ⟨lt_of_le_of_lt (hσ.mass_le A) ENNReal.one_lt_top⟩
        have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ1
        let F := X.filter (fun y => ‖x - y‖ ≤ ρ)
        have hFinj : Set.InjOn (cell j) (F : Set (Z (l + 1) m)) :=
          hX_inj.mono (by intro y hy; exact (Finset.mem_filter.mp hy).1)
        have hsum : ∑ y ∈ F, f y A = (σ A).real (⋃ y ∈ F, cube j (cell j y)) := by
          rw [← sum_measureReal_cube_eq j F hFinj]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
          simp [f, cubeMass, hyX]
        have hsub : ⋃ y ∈ F, cube j (cell j y) ⊆ Metric.closedBall x (((l : ℝ) + 2 + m) * ρ) := by
          intro z hz
          obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz
          have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
          have hyρ : ‖x - y‖ ≤ ρ := (Finset.mem_filter.mp hy).2
          rw [Metric.mem_closedBall, dist_eq_norm]
          calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by abel_nf
            _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
            _ ≤ n * h ^ 2 + ρ := by
                refine add_le_add ?_ (by rwa [norm_sub_rev])
                rw [← hX_corner y hyX, hh_sq]
                exact norm_sub_corner_le hzy
            _ ≤ n * ρ + ρ := add_le_add (mul_le_mul_of_nonneg_left hρ1 (by positivity)) le_rfl
            _ = ((l : ℝ) + 2 + m) * ρ := by simp only [n]; ring
        have h1 : (σ A).real (⋃ y ∈ F, cube j (cell j y)) ≤ (((l : ℝ) + 2 + m) * ρ) ^ s := by
          have h1' := (measure_mono hsub).trans (hσ.frost A x (((l : ℝ) + 2 + m) * ρ) (by positivity))
          rw [one_mul] at h1'
          exact real_le_of_le_ofReal (by positivity) le_rfl h1'
        have h2 : ρ ^ s ≤ h ^ (-2 * δ) * ρ ^ ((m : ℝ) + (l + 1) / 2) := by
          have hρ_exp : ρ ^ s ≤ ρ ^ ((m : ℝ) + ((l : ℝ) + 1) / 2 - δ) :=
            Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ2 hs
          have hρ_split : ρ ^ ((m : ℝ) + ((l : ℝ) + 1) / 2 - δ) =
              ρ ^ (-δ) * ρ ^ ((m : ℝ) + (l + 1) / 2) := by
            rw [← Real.rpow_add hρ_pos]
            congr 1; ring
          have hρ_neg : ρ ^ (-δ) ≤ h ^ (-2 * δ) := by
            calc ρ ^ (-δ) ≤ (h ^ 2) ^ (-δ) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hρ1 (by linarith)
              _ = h ^ (2 * (-δ)) := sq_rpow hh_pos
              _ = h ^ (-2 * δ) := by congr 1; ring
          calc ρ ^ s ≤ ρ ^ (-δ) * ρ ^ ((m : ℝ) + (l + 1) / 2) := by rwa [← hρ_split]
            _ ≤ h ^ (-2 * δ) * ρ ^ ((m : ℝ) + (l + 1) / 2) :=
                mul_le_mul_of_nonneg_right hρ_neg (by positivity)
        change ∑ y ∈ F, f y A ≤ h ^ (-ε) * ρ ^ ((m : ℝ) + (l + 1) / 2)
        rw [hsum]
        calc (σ A).real (⋃ y ∈ F, cube j (cell j y))
            ≤ (((l : ℝ) + 2 + m) * ρ) ^ s := h1
          _ = ((l : ℝ) + 2 + m) ^ s * ρ ^ s := Real.mul_rpow (by positivity) hρ_pos.le
          _ ≤ ((l : ℝ) + 2 + m) ^ s * (h ^ (-2 * δ) * ρ ^ ((m : ℝ) + (l + 1) / 2)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (((l : ℝ) + 2 + m) ^ s * h ^ (-2 * δ)) * ρ ^ ((m : ℝ) + (l + 1) / 2) := by ring
          _ ≤ h ^ (-ε) * ρ ^ ((m : ℝ) + (l + 1) / 2) :=
              mul_le_mul_of_nonneg_right h_ball_bd (by positivity)
      base_le := fun x hx A => by
        by_cases hA : A ∈ box (l + 1) m 1
        · haveI : IsFiniteMeasure (σ A) := ⟨lt_of_le_of_lt (hσ.mass_le A) ENNReal.one_lt_top⟩
          let F := X.filter (fun y => ‖PA A (y - x)‖ ≤ R * h ^ 2)
          have hFinj : Set.InjOn (cell j) (F : Set (Z (l + 1) m)) :=
            hX_inj.mono (by intro y hy; exact (Finset.mem_filter.mp hy).1)
          have hsum : ∑ y ∈ F, f y A = (σ A).real (⋃ y ∈ F, cube j (cell j y)) := by
            rw [← sum_measureReal_cube_eq j F hFinj]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
            simp [f, cubeMass, hyX]
          have hsub : ⋃ y ∈ F, cube j (cell j y) ⊆
              PA A ⁻¹' Metric.closedBall (PA A x) (C_base * h ^ 2) := by
            intro z hz
            obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz
            have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
            have hyPA : ‖PA A (y - x)‖ ≤ R * h ^ 2 := (Finset.mem_filter.mp hy).2
            rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, ← PA_sub]
            have hdecomp : z - x = (z - y) + (y - x) := by abel
            rw [hdecomp, PA_add]
            calc ‖PA A (z - y) + PA A (y - x)‖
                ≤ ‖PA A (z - y)‖ + ‖PA A (y - x)‖ := norm_add_le _ _
              _ ≤ (1 + (m : ℝ) * ((l : ℝ) + 1)) * ‖z - y‖ + R * h ^ 2 :=
                  add_le_add (norm_PA_le A hA (z - y)) hyPA
              _ ≤ (1 + (m : ℝ) * ((l : ℝ) + 1)) * (n * h ^ 2) + R * h ^ 2 := by
                  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
                  rw [← hX_corner y hyX, hh_sq]
                  exact norm_sub_corner_le hzy
              _ = C_base * h ^ 2 := by simp only [C_base]; ring
          have ht_le : C_base * h ^ 2 ≤ 1 := by
            simpa [h, Real.rpow_two] using h_base_t
          have h1 : (σ A).real (⋃ y ∈ F, cube j (cell j y)) ≤
              max C' 0 * (C_base * h ^ 2) ^ ((m : ℝ) - 7 * δ) := by
            have h1' : σ A (⋃ y ∈ F, cube j (cell j y)) ≤
                ENNReal.ofReal (C' * (C_base * h ^ 2) ^ ((m : ℝ) - 7 * δ)) :=
              calc σ A (⋃ y ∈ F, cube j (cell j y))
                  ≤ σ A (PA A ⁻¹' Metric.closedBall (PA A x) (C_base * h ^ 2)) :=
                    measure_mono hsub
                _ = ((σ A).map (PA A)) (Metric.closedBall (PA A x) (C_base * h ^ 2)) :=
                    (Measure.map_apply (continuous_PA_loc A).measurable
                      measurableSet_closedBall).symm
                _ ≤ ENNReal.ofReal (C' * (C_base * h ^ 2) ^ ((m : ℝ) - 7 * δ)) :=
                    hbase A (PA A x) (C_base * h ^ 2) (by positivity) ht_le
            exact real_le_of_le_ofReal (by positivity)
              (mul_le_mul_of_nonneg_right (le_max_left C' 0) (by positivity)) h1'
          change ∑ y ∈ F, f y A ≤ h ^ (2 * (m : ℝ) - ε)
          rw [hsum]
          calc (σ A).real (⋃ y ∈ F, cube j (cell j y))
              ≤ max C' 0 * (C_base * h ^ 2) ^ ((m : ℝ) - 7 * δ) := h1
            _ = (max C' 0 * C_base ^ ((m : ℝ) - 7 * δ)) * (h ^ 2) ^ ((m : ℝ) - 7 * δ) := by
                rw [Real.mul_rpow hCbase.le (sq_nonneg h), mul_assoc]
            _ = (max C' 0 * C_base ^ ((m : ℝ) - 7 * δ)) * h ^ (2 * (m : ℝ) - 14 * δ) := by
                rw [sq_rpow hh_pos]; congr 2; ring
            _ ≤ h ^ (2 * (m : ℝ) - ε) := h_base_bd
        · have hzero : ∑ y ∈ X with ‖PA A (y - x)‖ ≤ R * h ^ 2, f y A = 0 := by
            refine Finset.sum_eq_zero fun y _ => hf_chart y A hA
          rw [hzero]
          exact Real.rpow_nonneg hh_pos.le _
      slopes_meas := hslopes_meas
      slopes_card := fun x hx w => by
        by_cases hw : w ∈ wbox l
        · have hcard_le : ((S x w).card : ℝ) ≤ ((slopeIdx l m h thresh f x w).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
          have hsum_ge : ((slopeIdx l m h thresh f x w).card : ℝ) * thresh ≤
              ∑ p ∈ slopeIdx l m h thresh f x w,
                ∫ B' in {B' : Mat (l + 1) m | ‖slope B' w - sCorner h p‖ ≤ 2 * h}, f x B' := by
            calc ((slopeIdx l m h thresh f x w).card : ℝ) * thresh
                = ∑ _p ∈ slopeIdx l m h thresh f x w, thresh := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ p ∈ slopeIdx l m h thresh f x w,
                    ∫ B' in {B' : Mat (l + 1) m | ‖slope B' w - sCorner h p‖ ≤ 2 * h}, f x B' := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  simp only [slopeIdx, if_pos hw, Finset.mem_filter] at hp
                  exact hp.2
          have hsum_le :
              ∑ p ∈ slopeIdx l m h thresh f x w,
                ∫ B' in {B' : Mat (l + 1) m | ‖slope B' w - sCorner h p‖ ≤ 2 * h}, f x B' ≤
              ((4 * m + 1 : ℝ) ^ m) * ∫ B', f x B' :=
            sum_slope_ball_le_card_mul hm hh_pos (f x) (hf_meas x) (hf_nonneg x)
              ⟨1, hf_le_one x⟩ (hf_chart x) w (slopeIdx l m h thresh f x w)
          have hint_eq : ∫ B', f x B' = (avg σ).real (cube j (cell j x)) := by
            have hfx : f x = fun A => (σ A).real (cube j (cell j x)) := by
              funext A; simp [f, cubeMass, hx]
            rw [hfx]
            exact integral_cube_eq_avg hσ j (cell j x)
          have hsub : cube j (cell j x) ⊆ Metric.closedBall x (n * h ^ 2) := by
            intro z hz
            rw [Metric.mem_closedBall, dist_eq_norm, ← hX_corner x hx, hh_sq]
            exact norm_sub_corner_le hz
          have havg_le : (avg σ).real (cube j (cell j x)) ≤
              (max C 0 * n ^ (n - δ)) * h ^ (2 * n - 2 * δ) := by
            have h1 : (avg σ).real (cube j (cell j x)) ≤
                max C 0 * (n * h ^ 2) ^ (n - δ) := by
              have hfr := hμ x (n * h ^ 2) (by positivity)
              have hexp : (m : ℝ) + l + 1 - δ = n - δ := by simp only [n]; ring
              rw [hexp] at hfr
              exact real_le_of_le_ofReal (by positivity)
                (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
                ((measure_mono hsub).trans hfr)
            calc (avg σ).real (cube j (cell j x))
                ≤ max C 0 * (n * h ^ 2) ^ (n - δ) := h1
              _ = (max C 0 * n ^ (n - δ)) * (h ^ 2) ^ (n - δ) := by
                  rw [Real.mul_rpow (by positivity) (sq_nonneg h), mul_assoc]
              _ = (max C 0 * n ^ (n - δ)) * h ^ (2 * n - 2 * δ) := by
                  rw [sq_rpow hh_pos]; congr 2; ring
          have hprod : ((S x w).card : ℝ) * thresh ≤
              ((4 * m + 1 : ℝ) ^ m) * ((max C 0 * n ^ (n - δ)) * h ^ (2 * n - 2 * δ)) := by
            calc ((S x w).card : ℝ) * thresh
                ≤ ((slopeIdx l m h thresh f x w).card : ℝ) * thresh :=
                  mul_le_mul_of_nonneg_right hcard_le hthresh_pos.le
              _ ≤ ((4 * m + 1 : ℝ) ^ m) * ∫ B', f x B' := hsum_ge.trans hsum_le
              _ = ((4 * m + 1 : ℝ) ^ m) * (avg σ).real (cube j (cell j x)) := by rw [hint_eq]
              _ ≤ ((4 * m + 1 : ℝ) ^ m) * ((max C 0 * n ^ (n - δ)) * h ^ (2 * n - 2 * δ)) :=
                  mul_le_mul_of_nonneg_left havg_le (by positivity)
          have hdiv : ((S x w).card : ℝ) ≤
              C_card * h ^ (1 - (m : ℝ) - (4 + 10 * (m : ℝ)) * δ) := by
            have hle := (le_div_iff₀ hthresh_pos).mpr hprod
            have hrhs : ((4 * m + 1 : ℝ) ^ m) * ((max C 0 * n ^ (n - δ)) * h ^ (2 * n - 2 * δ)) /
                thresh = C_card * h ^ (1 - (m : ℝ) - (4 + 10 * (m : ℝ)) * δ) := by
              rw [hthresh_eq]
              have hdiv_rpow : h ^ (2 * n - 2 * δ) /
                  h ^ (2 * n + (m : ℝ) - 1 + (2 + 10 * (m : ℝ)) * δ) =
                  h ^ (1 - (m : ℝ) - (4 + 10 * (m : ℝ)) * δ) := by
                rw [← Real.rpow_sub hh_pos]
                congr 1; ring
              rw [← hdiv_rpow]
              simp only [C_card, div_eq_mul_inv, mul_inv, inv_inv]
              ring
            exact hle.trans_eq hrhs
          exact hdiv.trans h_card_bd
        · have hempty : S x w = ∅ := by simp [S, slopeSet, slopeIdx, hw]
          rw [hempty]
          simpa using Real.rpow_nonneg hh_pos.le (1 - (m : ℝ) - ε)
      slopes_sep := fun x _ w c hc c' hc' hne => by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hc'
        have hpne : p ≠ p' := fun hpp => hne (congrArg (sCorner h) hpp)
        exact sCorner_sep hm hh_pos hRm hpne
      slopes_heavy := fun x _ w hw c hc => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
        simp only [slopeIdx, if_pos hw, Finset.mem_filter] at hp
        have h_th : h ^ (2 * n + (m : ℝ) - 1 + ε) ≤ thresh := by
          rw [hthresh_eq]
          have h4C : 0 < 4 * C₀ := by positivity
          calc h ^ (2 * n + (m : ℝ) - 1 + ε)
              = (4 * C₀)⁻¹ * ((4 * C₀) * h ^ (2 * n + (m : ℝ) - 1 + ε)) := by
                  rw [inv_mul_cancel_left₀ h4C.ne']
            _ ≤ (4 * C₀)⁻¹ * h ^ (2 * n + (m : ℝ) - 1 + (2 + 10 * (m : ℝ)) * δ) :=
                mul_le_mul_of_nonneg_left h_heavy_bd (by positivity)
        have h2R : 2 * h ≤ R * h := mul_le_mul_of_nonneg_right hR2 hh_pos.le
        exact h_th.trans (hp.2.trans
          (setIntegral_slope_ball_mono (f x) (hf_meas x) (hf_nonneg x) ⟨1, hf_le_one x⟩
            (hf_chart x) w (sCorner h p) h2R))
      good_meas := fun x hx => by
        have h1 : MeasurableSet {q : Mat (l + 1) m × E l | q.2 ∈ wbox l} :=
          measurable_snd (measurableSet_wbox l)
        have h2 : MeasurableSet
            {q : Mat (l + 1) m × E l | ∃ c ∈ S x q.2, ‖slope q.1 q.2 - c‖ ≤ h} :=
          (measurable_snd.prodMk continuous_slope_loc.measurable) (hslopes_meas x hx)
        have h3 : MeasurableSet {q : Mat (l + 1) m × E l |
            h ^ ((l : ℝ) + 2 * m + ε) ≤
              ∑ y ∈ X with ‖quot q.2 (slope q.1 q.2) (y - x)‖ ≤ R * h ^ 2, f y q.1} := by
          have hsum_meas : Measurable (fun q : Mat (l + 1) m × E l =>
              ∑ y ∈ X with ‖quot q.2 (slope q.1 q.2) (y - x)‖ ≤ R * h ^ 2, f y q.1) := by
            have heq : (fun q : Mat (l + 1) m × E l =>
                ∑ y ∈ X with ‖quot q.2 (slope q.1 q.2) (y - x)‖ ≤ R * h ^ 2, f y q.1) =
                fun q => ∑ y ∈ X,
                  if ‖quot q.2 (slope q.1 q.2) (y - x)‖ ≤ R * h ^ 2 then f y q.1 else 0 := by
              funext q; exact Finset.sum_filter _ _
            rw [heq]
            refine Finset.measurable_sum X fun y _ => ?_
            have hq_meas : Measurable (fun q : Mat (l + 1) m × E l =>
                ‖quot q.2 (slope q.1 q.2) (y - x)‖) :=
              continuous_norm.measurable.comp
                (measurable_quot.comp
                  ((measurable_snd.prodMk continuous_slope_loc.measurable).prodMk measurable_const))
            exact Measurable.ite (measurableSet_le hq_meas measurable_const)
              ((hf_meas y).comp measurable_fst) measurable_const
          exact measurableSet_le measurable_const hsum_meas
        exact h1.inter (h2.inter h3)
      good_dir := fun _ _ _ hq => ⟨hq.1, hq.2.1⟩
      good_line := fun _ _ _ hq => hq.2.2
      good_mass := good_mass_step hl hm hε hδ hδ1 h20δ hK hB hKB hR2 hRline hs hσ
        ψ hC₀ hψ0 hCL hψL hCmol hmol hj1 h_tail_bd h_err_bd h_final_bd htriples }

end KPlane
