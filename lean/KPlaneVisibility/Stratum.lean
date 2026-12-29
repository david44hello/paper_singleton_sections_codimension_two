-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Chart

/-!
# Restriction to a stratum of local dimension

The lower dyadic local dimension is made nearly constant on a set of positive measure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-! ### Powers of two in `ℝ≥0∞` -/

/-- The number `2 ^ a` in `ℝ≥0∞`. -/
private noncomputable def e2 (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ a)

private theorem e2_add (a b : ℝ) : e2 (a + b) = e2 a * e2 b := by
  unfold e2
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]

private theorem e2_mono {a b : ℝ} (h : a ≤ b) : e2 a ≤ e2 b :=
  ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h)

private theorem e2_sum {δ : ℝ} (hδ : 0 < δ) : ∑' j : ℕ, e2 (-(j : ℝ) * δ) ≠ ∞ := by
  have h1 : Summable fun j : ℕ ↦ ((2 : ℝ) ^ (-δ)) ^ j :=
    summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h2 : ∀ j : ℕ, e2 (-(j : ℝ) * δ) = ENNReal.ofReal (((2 : ℝ) ^ (-δ)) ^ j) := by
    intro j
    have h3 : -(j : ℝ) * δ = -δ * (j : ℝ) := by ring
    unfold e2
    rw [h3, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp_rw [h2]
  exact h1.tsum_ofReal_ne_top

private theorem e2_small {c : ℝ≥0∞} (hc : c ≠ ∞) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, c * e2 (-(j : ℝ) * δ) ≤ 1 := by
  have h := ENNReal.Tendsto.const_mul (a := c)
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (e2_sum hδ)) (Or.inr hc)
  rw [mul_zero] at h
  first
    | exact h.eventually_le_const zero_lt_one
    | exact h.eventually (Iic_mem_nhds zero_lt_one)

private theorem half_pow (j : ℕ) : (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]

/-! ### Fibers of a map with countable range -/

private theorem fib_le {X I : Type*} [MeasurableSpace X] [Countable I] (μ : Measure X)
    (f : X → I) (w : I → ℝ≥0∞) :
    μ {x | μ (f ⁻¹' {f x}) ≤ w (f x)} ≤ ∑' i, w i := by
  have h1 : {x | μ (f ⁻¹' {f x}) ≤ w (f x)} ⊆
      ⋃ i, ({x | μ (f ⁻¹' {f x}) ≤ w (f x)} ∩ f ⁻¹' {i}) :=
    fun x hx ↦ Set.mem_iUnion.2 ⟨f x, hx, rfl⟩
  refine (measure_mono h1).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i ↦ ?_))
  rcases ({x | μ (f ⁻¹' {f x}) ≤ w (f x)} ∩ f ⁻¹' {i}).eq_empty_or_nonempty with h | ⟨x, hx, hi⟩
  · rw [h, measure_empty]
    exact bot_le
  · have hi' : f x = i := hi
    subst hi'
    exact (measure_mono Set.inter_subset_right).trans hx

private theorem tsum_ite_finset {I : Type*} [DecidableEq I] (F : Finset I) (t : ℝ≥0∞) :
    ∑' q, (if q ∈ F then t else 0) = (F.card : ℝ≥0∞) * t := by
  have h : ∑' q, (if q ∈ F then t else 0) = ∑ q ∈ F, (if q ∈ F then t else 0) :=
    tsum_eq_sum fun q hq ↦ if_neg hq
  rw [h]
  simp [Finset.sum_ite_mem]

/-! ### Dyadic cubes -/

private theorem preimage_cell (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    (cell j : Z k m → _) ⁻¹' {q} = cube j q := by
  ext z
  exact Iff.rfl

private theorem measurable_cell (j : ℕ) : Measurable (cell j : Z k m → _) := by
  have hc : ∀ (n : ℕ) (i : Fin n), Measurable fun x : E n ↦ x i := fun n i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  change Measurable fun z : Z k m ↦
    ((fun i ↦ ⌊(2 : ℝ) ^ j * z.1 i⌋ : Fin k → ℤ), (fun i ↦ ⌊(2 : ℝ) ^ j * z.2 i⌋ : Fin m → ℤ))
  refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_) (measurable_pi_iff.2 fun i ↦ ?_)
  · exact Int.measurable_floor.comp (((hc k i).comp measurable_fst).const_mul ((2 : ℝ) ^ j))
  · exact Int.measurable_floor.comp (((hc m i).comp measurable_snd).const_mul ((2 : ℝ) ^ j))

private theorem measurable_cube (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube j q : Set (Z k m)) := by
  rw [← preimage_cell]
  exact measurable_cell j (measurableSet_singleton q)

private theorem measurable_mass (μ : Measure (Z k m)) (j : ℕ) :
    Measurable fun z : Z k m ↦ μ (cube j (cell j z)) :=
  (measurable_of_countable fun q ↦ μ (cube j q)).comp (measurable_cell j)

private theorem fib_cube (μ : Measure (Z k m)) (j : ℕ)
    (w : (Fin k → ℤ) × (Fin m → ℤ) → ℝ≥0∞) :
    μ {z | μ (cube j (cell j z)) ≤ w (cell j z)} ≤ ∑' q, w q := by
  simpa only [preimage_cell] using fib_le μ (cell j) w

private theorem tsum_cube (μ : Measure (Z k m)) (j : ℕ) :
    ∑' q, μ (cube j q) = μ univ := by
  have h : (⋃ q, cube j q) = (univ : Set (Z k m)) :=
    Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2 ⟨cell j z, rfl⟩
  have hd : Pairwise (Function.onFun Disjoint fun q ↦ (cube j q : Set (Z k m))) := by
    intro p q hpq
    refine Set.disjoint_left.2 fun z hp hq ↦ hpq ?_
    have hp' : cell j z = p := hp
    have hq' : cell j z = q := hq
    exact hp'.symm.trans hq'
  exact (measure_iUnion hd (measurable_cube j)).symm.trans (by rw [h])

/-- For a measure carried by `K`, almost every point lies in heavy cubes at all small scales. -/
private theorem heavy {K : Set (Z k m)} {D : ℝ} (hD : BoxCount K D) {δ : ℝ} (hδ : 0 < δ)
    (μ : Measure (Z k m)) (hK : μ Kᶜ = 0) :
    ∀ᵐ z ∂μ, ∀ᶠ j : ℕ in atTop, e2 (-(j : ℝ) * (D + δ)) < μ (cube j (cell j z)) := by
  classical
  obtain ⟨C, hC⟩ := hD
  have key : ∀ j : ℕ, μ (K ∩ {z | μ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * (D + δ))}) ≤
      ENNReal.ofReal C * e2 (-(j : ℝ) * δ) := by
    intro j
    obtain ⟨hfin, hcard⟩ := hC j
    have h1 : K ∩ {z | μ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * (D + δ))} ⊆
        {z | μ (cube j (cell j z)) ≤
          if cell j z ∈ hfin.toFinset then e2 (-(j : ℝ) * (D + δ)) else 0} := by
      rintro z ⟨hz, hz2⟩
      have h3 : cell j z ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨z, hz, rfl⟩
      rw [Set.mem_ofPred_eq, if_pos h3]
      exact hz2
    have h2 : μ {z | μ (cube j (cell j z)) ≤
          if cell j z ∈ hfin.toFinset then e2 (-(j : ℝ) * (D + δ)) else 0} ≤
        (hfin.toFinset.card : ℝ≥0∞) * e2 (-(j : ℝ) * (D + δ)) :=
      (fib_cube μ j fun q ↦ if q ∈ hfin.toFinset then e2 (-(j : ℝ) * (D + δ)) else 0).trans
        (le_of_eq (tsum_ite_finset hfin.toFinset (e2 (-(j : ℝ) * (D + δ)))))
    have h3 : (hfin.toFinset.card : ℝ≥0∞) ≤ ENNReal.ofReal C * e2 ((j : ℝ) * D) := by
      rw [← Set.ncard_eq_toFinset_card _ hfin, ← ENNReal.ofReal_natCast]
      refine (ENNReal.ofReal_le_ofReal hcard).trans (le_of_eq ?_)
      exact ENNReal.ofReal_mul' (Real.rpow_nonneg (by norm_num) _)
    have h4 : (j : ℝ) * D + -(j : ℝ) * (D + δ) = -(j : ℝ) * δ := by ring
    refine ((measure_mono h1).trans h2).trans ?_
    calc (hfin.toFinset.card : ℝ≥0∞) * e2 (-(j : ℝ) * (D + δ))
        ≤ ENNReal.ofReal C * e2 ((j : ℝ) * D) * e2 (-(j : ℝ) * (D + δ)) :=
          mul_le_mul' h3 le_rfl
      _ = ENNReal.ofReal C * e2 (-(j : ℝ) * δ) := by rw [mul_assoc, ← e2_add, h4]
  have hsum : ∑' j : ℕ, μ (K ∩ {z | μ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * (D + δ))}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum key)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (e2_sum hδ)
  have hK' : ∀ᵐ z ∂μ, z ∈ K := mem_ae_iff.2 hK
  filter_upwards [hK', ae_eventually_notMem hsum] with z hz h
  filter_upwards [h] with j hj
  exact not_le.1 fun hle ↦ hj ⟨hz, hle⟩

/-- Almost every point for `μ` lies in cubes that carry a good part of the mass of `μ₀`. -/
private theorem rel_heavy (μ μ₀ : Measure (Z k m)) [IsFiniteMeasure μ₀] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ z ∂μ, ∀ᶠ j : ℕ in atTop,
      e2 (-(j : ℝ) * δ) * μ₀ (cube j (cell j z)) < μ (cube j (cell j z)) := by
  have key : ∀ j : ℕ,
      μ {z | μ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * δ) * μ₀ (cube j (cell j z))} ≤
        e2 (-(j : ℝ) * δ) * μ₀ univ := by
    intro j
    have h : ∑' q, e2 (-(j : ℝ) * δ) * μ₀ (cube j q) = e2 (-(j : ℝ) * δ) * μ₀ univ := by
      rw [ENNReal.tsum_mul_left, tsum_cube]
    exact (fib_cube μ j fun q ↦ e2 (-(j : ℝ) * δ) * μ₀ (cube j q)).trans (le_of_eq h)
  have hsum : ∑' j : ℕ,
      μ {z | μ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * δ) * μ₀ (cube j (cell j z))} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum key)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (e2_sum hδ) (measure_ne_top _ _)
  filter_upwards [ae_eventually_notMem hsum] with z h
  filter_upwards [h] with j hj
  exact not_le.1 fun hle ↦ hj hle

/-! ### Cubes and balls -/

private theorem coord_close {j : ℕ} {a b : ℝ} (h : ⌊(2 : ℝ) ^ j * a⌋ = ⌊(2 : ℝ) ^ j * b⌋) :
    |a - b| ≤ (1 / 2 : ℝ) ^ j := by
  have h1 := (Int.abs_sub_lt_one_of_floor_eq_floor h).le
  have hp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos hp] at h1
  have h2 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  calc |a - b| = (1 / 2 : ℝ) ^ j * ((2 : ℝ) ^ j * |a - b|) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ (1 / 2 : ℝ) ^ j * 1 := mul_le_mul_of_nonneg_left h1 h3.le
    _ = (1 / 2 : ℝ) ^ j := mul_one _

private theorem dist_le_of {n : ℕ} (x y : E n) {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |x i - y i| ≤ a) :
    dist x y ≤ ((n : ℝ) + 1) * a := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin n, a ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = (n : ℝ) * a ^ 2 := by simp
    _ ≤ (((n : ℝ) + 1) * a) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a)

private theorem cube_sub (j : ℕ) (z : Z k m) :
    cube j (cell j z) ⊆ Metric.closedBall z (((k : ℝ) + m + 1) * (1 / 2 : ℝ) ^ j) := by
  intro w hw
  have hw' : cell j w = cell j z := hw
  have h1 : ∀ i, ⌊(2 : ℝ) ^ j * w.1 i⌋ = ⌊(2 : ℝ) ^ j * z.1 i⌋ := fun i ↦
    congrFun (congrArg Prod.fst hw') i
  have h2 : ∀ i, ⌊(2 : ℝ) ^ j * w.2 i⌋ = ⌊(2 : ℝ) ^ j * z.2 i⌋ := fun i ↦
    congrFun (congrArg Prod.snd hw') i
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Metric.mem_closedBall, Prod.dist_eq]
  refine max_le ?_ ?_
  · exact (dist_le_of _ _ h0 fun i ↦ coord_close (h1 i)).trans
      (mul_le_mul_of_nonneg_right (by linarith) h0)
  · exact (dist_le_of _ _ h0 fun i ↦ coord_close (h2 i)).trans
      (mul_le_mul_of_nonneg_right (by linarith) h0)

private theorem light_of_frost {μ₀ : Measure (Z k m)} {s C₀ : ℝ} (hF : Frost μ₀ s C₀) {p : ℝ}
    (hp : p < s) (z : Z k m) :
    ∀ᶠ j : ℕ in atTop, μ₀ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * p) := by
  have hR : (0 : ℝ) < (k : ℝ) + m + 1 := by positivity
  have hb : ∀ j : ℕ, μ₀ (cube j (cell j z)) ≤
      ENNReal.ofReal (C₀ * ((k : ℝ) + m + 1) ^ s) * e2 (-(j : ℝ) * s) := by
    intro j
    have h0 : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    refine (measure_mono (cube_sub j z)).trans ((hF z _ (mul_pos hR h0)).trans (le_of_eq ?_))
    have h1 : (((k : ℝ) + m + 1) * (1 / 2 : ℝ) ^ j) ^ s =
        ((k : ℝ) + m + 1) ^ s * (2 : ℝ) ^ (-(j : ℝ) * s) := by
      rw [Real.mul_rpow hR.le h0.le, half_pow j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h1, ← mul_assoc]
    exact ENNReal.ofReal_mul' (Real.rpow_nonneg (by norm_num) _)
  filter_upwards [e2_small (c := ENNReal.ofReal (C₀ * ((k : ℝ) + m + 1) ^ s))
    ENNReal.ofReal_ne_top (sub_pos.2 hp)] with j hj
  have h2 : -(j : ℝ) * s = -(j : ℝ) * (s - p) + -(j : ℝ) * p := by ring
  calc μ₀ (cube j (cell j z)) ≤
        ENNReal.ofReal (C₀ * ((k : ℝ) + m + 1) ^ s) * e2 (-(j : ℝ) * s) := hb j
    _ = ENNReal.ofReal (C₀ * ((k : ℝ) + m + 1) ^ s) * e2 (-(j : ℝ) * (s - p)) *
          e2 (-(j : ℝ) * p) := by rw [mul_assoc, ← e2_add, ← h2]
    _ ≤ 1 * e2 (-(j : ℝ) * p) := mul_le_mul' hj le_rfl
    _ = e2 (-(j : ℝ) * p) := one_mul _

private theorem floor_near {j : ℕ} {a b : ℝ} (h : |a - b| ≤ (1 / 2 : ℝ) ^ j) :
    ⌊(2 : ℝ) ^ j * a⌋ ∈ Finset.Icc (⌊(2 : ℝ) ^ j * b⌋ - 1) (⌊(2 : ℝ) ^ j * b⌋ + 1) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have h3 : |(2 : ℝ) ^ j * a - (2 : ℝ) ^ j * b| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left h hp.le).trans (le_of_eq h2)
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have h6 := Int.floor_le ((2 : ℝ) ^ j * b)
  have h7 := Int.lt_floor_add_one ((2 : ℝ) ^ j * b)
  have h8 : ⌊(2 : ℝ) ^ j * b⌋ - 1 ≤ ⌊(2 : ℝ) ^ j * a⌋ := by
    refine Int.le_floor.2 ?_
    push_cast
    linarith
  have h9 : ⌊(2 : ℝ) ^ j * a⌋ < ⌊(2 : ℝ) ^ j * b⌋ + 2 := by
    refine Int.floor_lt.2 ?_
    push_cast
    linarith
  exact Finset.mem_Icc.2 ⟨h8, by omega⟩

/-- A ball of radius at most `2⁻ʲ` meets at most `3 ^ (k + m)` cubes of level `j`. -/
private theorem cells_ball (x : Z k m) {r : ℝ} {j : ℕ} (hr : r ≤ (1 / 2 : ℝ) ^ j) :
    ∃ P : Finset ((Fin k → ℤ) × (Fin m → ℤ)), P.card ≤ 3 ^ (k + m) ∧
      ∀ w ∈ Metric.closedBall x r, cell j w ∈ P := by
  classical
  refine ⟨(Fintype.piFinset fun i ↦
      Finset.Icc (⌊(2 : ℝ) ^ j * x.1 i⌋ - 1) (⌊(2 : ℝ) ^ j * x.1 i⌋ + 1)) ×ˢ
    (Fintype.piFinset fun i ↦
      Finset.Icc (⌊(2 : ℝ) ^ j * x.2 i⌋ - 1) (⌊(2 : ℝ) ^ j * x.2 i⌋ + 1)), ?_, ?_⟩
  · have h : ∀ a : ℤ, (Finset.Icc (a - 1) (a + 1)).card = 3 := by
      intro a
      rw [Int.card_Icc]
      omega
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_add 3 k m).ge
  · intro w hw
    have h1 : dist w x ≤ r := hw
    have h2 : dist w.1 x.1 ≤ dist w x := le_max_left _ _
    have h3 : dist w.2 x.2 ≤ dist w x := le_max_right _ _
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_,
      Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    · refine floor_near ?_
      rw [← Real.dist_eq]
      exact (PiLp.dist_apply_le w.1 x.1 i).trans (h2.trans (h1.trans hr))
    · refine floor_near ?_
      rw [← Real.dist_eq]
      exact (PiLp.dist_apply_le w.2 x.2 i).trans (h3.trans (h1.trans hr))

/-- A bound for the cubes that meet `S`, at all small scales, gives a ball exponent. -/
private theorem frost_restrict (μ₀ : Measure (Z k m)) [IsFiniteMeasure μ₀] {S : Set (Z k m)}
    {d : ℝ} (hd : 0 < d) {n : ℕ}
    (hS : ∀ z ∈ S, ∀ j : ℕ, n ≤ j → μ₀ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * d)) :
    ∃ C : ℝ, Frost (μ₀.restrict S) d C := by
  refine ⟨3 ^ (k + m) * (2 : ℝ) ^ d + (μ₀ univ).toReal * (2 : ℝ) ^ ((n : ℝ) * d),
    fun x r hr ↦ ?_⟩
  have hrd : (0 : ℝ) ≤ r ^ d := Real.rpow_nonneg hr.le _
  have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ d := Real.rpow_nonneg (by norm_num) _
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * d) := Real.rpow_nonneg (by norm_num) _
  have hM : (0 : ℝ) ≤ (μ₀ univ).toReal := ENNReal.toReal_nonneg
  have h3 : (0 : ℝ) ≤ 3 ^ (k + m) := by positivity
  have hA : (0 : ℝ) ≤ 3 ^ (k + m) * (2 : ℝ) ^ d * r ^ d := mul_nonneg (mul_nonneg h3 h2d) hrd
  have hB : (0 : ℝ) ≤ (μ₀ univ).toReal * (2 : ℝ) ^ ((n : ℝ) * d) * r ^ d :=
    mul_nonneg (mul_nonneg hM h2n) hrd
  by_cases h : r ≤ (1 / 2 : ℝ) ^ n
  · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one hr
      (h.trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hjn : n ≤ j := by
      by_contra hlt
      have hlt' : j + 1 ≤ n := by omega
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hlt'
      linarith
    obtain ⟨P, hP, hmem⟩ := cells_ball x hj2
    have h1 : Metric.closedBall x r ⊆ ⋃ q ∈ P, cube j q := fun w hw ↦
      Set.mem_iUnion₂.2 ⟨cell j w, hmem w hw, rfl⟩
    have h2 : ∀ q, μ₀.restrict S (cube j q) ≤ e2 (-(j : ℝ) * d) := by
      intro q
      rw [Measure.restrict_apply (measurable_cube j q)]
      rcases (cube j q ∩ S).eq_empty_or_nonempty with h0 | ⟨z, hz, hzS⟩
      · rw [h0, measure_empty]
        exact bot_le
      · have hz' : cell j z = q := hz
        subst hz'
        exact (measure_mono Set.inter_subset_left).trans (hS z hzS j hjn)
    have hc : (P.card : ℝ≥0∞) ≤ ENNReal.ofReal (3 ^ (k + m)) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hP)
    have h4 : (2 : ℝ) ^ (-(j : ℝ) * d) ≤ (2 : ℝ) ^ d * r ^ d := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← half_pow j]
      refine Real.rpow_le_rpow (by positivity) ?_ hd.le
      rw [pow_succ] at hj1
      linarith
    have h5 : (3 : ℝ) ^ (k + m) * (2 : ℝ) ^ (-(j : ℝ) * d) ≤
        (3 ^ (k + m) * (2 : ℝ) ^ d + (μ₀ univ).toReal * (2 : ℝ) ^ ((n : ℝ) * d)) * r ^ d := by
      have h6 : (3 : ℝ) ^ (k + m) * (2 : ℝ) ^ (-(j : ℝ) * d) ≤
          3 ^ (k + m) * (2 : ℝ) ^ d * r ^ d :=
        (mul_le_mul_of_nonneg_left h4 h3).trans (le_of_eq (mul_assoc _ _ _).symm)
      rw [add_mul]
      linarith
    calc μ₀.restrict S (Metric.closedBall x r) ≤ μ₀.restrict S (⋃ q ∈ P, cube j q) :=
          measure_mono h1
      _ ≤ ∑ q ∈ P, μ₀.restrict S (cube j q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ P, e2 (-(j : ℝ) * d) := Finset.sum_le_sum fun q _ ↦ h2 q
      _ = (P.card : ℝ≥0∞) * e2 (-(j : ℝ) * d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (3 ^ (k + m)) * e2 (-(j : ℝ) * d) := mul_le_mul' hc le_rfl
      _ = ENNReal.ofReal (3 ^ (k + m) * (2 : ℝ) ^ (-(j : ℝ) * d)) := (ENNReal.ofReal_mul h3).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h5
  · have h' : (1 / 2 : ℝ) ^ n ≤ r := (not_le.1 h).le
    have h5 : ((1 / 2 : ℝ) ^ n) ^ d ≤ r ^ d := Real.rpow_le_rpow (by positivity) h' hd.le
    rw [half_pow n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h5
    have h6 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * d) * r ^ d := by
      have h7 : (n : ℝ) * d + -(n : ℝ) * d = 0 := by ring
      calc (1 : ℝ) = (2 : ℝ) ^ ((n : ℝ) * d) * (2 : ℝ) ^ (-(n : ℝ) * d) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), h7, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * d) * r ^ d := mul_le_mul_of_nonneg_left h5 h2n
    have h8 : (μ₀ univ).toReal ≤
        (3 ^ (k + m) * (2 : ℝ) ^ d + (μ₀ univ).toReal * (2 : ℝ) ^ ((n : ℝ) * d)) * r ^ d := by
      have h9 : (μ₀ univ).toReal * 1 ≤
          (μ₀ univ).toReal * ((2 : ℝ) ^ ((n : ℝ) * d) * r ^ d) :=
        mul_le_mul_of_nonneg_left h6 hM
      rw [mul_one, ← mul_assoc] at h9
      rw [add_mul]
      linarith
    calc μ₀.restrict S (Metric.closedBall x r) ≤ μ₀ univ :=
          (Measure.restrict_apply_le _ _).trans (measure_mono (Set.subset_univ _))
      _ = ENNReal.ofReal (μ₀ univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h8

/-! ### The stratum -/

/-- For almost every point the cubes have mass at most `2 ^ (-j p)` at all small scales. -/
private def Light (μ₀ : Measure (Z k m)) (p : ℝ) : Prop :=
  ∀ᵐ z ∂μ₀, ∀ᶠ j : ℕ in atTop, μ₀ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * p)

/-- The points with infinitely many cubes above `2 ^ (-j a)` and all cubes from level `n` on
below `2 ^ (-j d)`. -/
private def Str (μ₀ : Measure (Z k m)) (a d : ℝ) (n : ℕ) : Set (Z k m) :=
  {z | (∃ᶠ j : ℕ in atTop, e2 (-(j : ℝ) * a) < μ₀ (cube j (cell j z))) ∧
    ∀ j : ℕ, n ≤ j → μ₀ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * d)}

private theorem mem_Str {μ₀ : Measure (Z k m)} {a d : ℝ} {n : ℕ} {z : Z k m} :
    z ∈ Str μ₀ a d n ↔
      (∃ᶠ j : ℕ in atTop, e2 (-(j : ℝ) * a) < μ₀ (cube j (cell j z))) ∧
        ∀ j : ℕ, n ≤ j → μ₀ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * d) :=
  Iff.rfl

private theorem measurable_Str (μ₀ : Measure (Z k m)) (a d : ℝ) (n : ℕ) :
    MeasurableSet (Str μ₀ a d n) := by
  have h : Str μ₀ a d n =
      (⋂ i : ℕ, ⋃ j : ℕ, ⋃ _ : i ≤ j, {z | e2 (-(j : ℝ) * a) < μ₀ (cube j (cell j z))}) ∩
        ⋂ j : ℕ, ⋂ _ : n ≤ j, {z | μ₀ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * d)} := by
    ext z
    simp only [mem_Str, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      frequently_atTop, exists_prop]
  rw [h]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_lt measurable_const (measurable_mass μ₀ j)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_mass μ₀ j) measurable_const)

private theorem light_le {K : Set (Z k m)} {μ₀ : Measure (Z k m)} (hμ₀ : μ₀ ≠ 0)
    (hK : μ₀ Kᶜ = 0) {D : ℝ} (hD : BoxCount K D) {p : ℝ} (hp : Light μ₀ p) : p ≤ D := by
  by_contra hlt
  have hlt' : D < p := not_le.1 hlt
  have h1 := heavy hD (sub_pos.2 hlt') μ₀ hK
  have hp' : ∀ᵐ z ∂μ₀, ∀ᶠ j : ℕ in atTop, μ₀ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * p) := hp
  have h2 : ∀ᵐ z ∂μ₀, False := by
    filter_upwards [hp', h1] with z h3 h4
    obtain ⟨j, h5, h6⟩ := (h3.and h4).exists
    have h7 : D + (p - D) = p := by ring
    rw [h7] at h6
    exact absurd h5 (not_le.2 h6)
  exact hμ₀ (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h2))

private theorem exists_str {μ₀ : Measure (Z k m)} {a d : ℝ} (hd : Light μ₀ d)
    (ha : ¬ Light μ₀ a) : ∃ n : ℕ, μ₀ (Str μ₀ a d n) ≠ 0 := by
  by_contra hcon
  have h0 : ∀ n, μ₀ (Str μ₀ a d n) = 0 := fun n ↦ by_contra fun h ↦ hcon ⟨n, h⟩
  apply ha
  have h1 : ∀ᵐ z ∂μ₀, ∀ n, z ∉ Str μ₀ a d n :=
    ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (h0 n)
  have h2 : ∀ᵐ z ∂μ₀, ∀ᶠ j : ℕ in atTop, μ₀ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * d) := hd
  change ∀ᵐ z ∂μ₀, ∀ᶠ j : ℕ in atTop, μ₀ (cube j (cell j z)) ≤ e2 (-(j : ℝ) * a)
  filter_upwards [h1, h2] with z h3 h4
  obtain ⟨n, hn⟩ := eventually_atTop.1 h4
  by_contra h5
  exact h3 n (mem_Str.2
    ⟨(not_eventually.1 h5).mono fun j hj ↦ not_le.1 hj, fun j hj ↦ hn j hj⟩)

private theorem exists_exponent {K : Set (Z k m)} {μ₀ : Measure (Z k m)} (hμ₀ : μ₀ ≠ 0)
    (hK : μ₀ Kᶜ = 0) {s D C₀ : ℝ} (hF : Frost μ₀ s C₀) (hD : BoxCount K D) {ε : ℝ}
    (hε : 0 < ε) : ∃ d : ℝ, s - ε ≤ d ∧ Light μ₀ d ∧ ¬ Light μ₀ (d + ε) := by
  have h1 : Light μ₀ (s - ε) :=
    Filter.Eventually.of_forall fun z ↦ light_of_frost hF (by linarith) z
  have hne : {p : ℝ | Light μ₀ p}.Nonempty := ⟨s - ε, h1⟩
  have hbdd : BddAbove {p : ℝ | Light μ₀ p} := ⟨D, fun p hp ↦ light_le hμ₀ hK hD hp⟩
  obtain ⟨d', hd'G, hd'⟩ := exists_lt_of_lt_csSup hne
    (show sSup {p : ℝ | Light μ₀ p} - ε < sSup {p : ℝ | Light μ₀ p} by linarith)
  refine ⟨max d' (s - ε), le_max_right _ _, ?_, fun h ↦ ?_⟩
  · rcases max_choice d' (s - ε) with h | h
    · rw [h]
      exact hd'G
    · rw [h]
      exact h1
  · have h2 := le_csSup hbdd (show max d' (s - ε) + ε ∈ {p : ℝ | Light μ₀ p} from h)
    have h3 := le_max_left d' (s - ε)
    linarith

private theorem le_real_of_e2_le (μ : Measure (Z k m)) [IsFiniteMeasure μ] {a : ℝ}
    {A : Set (Z k m)} (h : e2 a ≤ μ A) : (2 : ℝ) ^ a ≤ μ.real A :=
  (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h

/-- A positive restriction of `μ₀` with ball exponent `d`, whose cubes are heavy infinitely often. -/
theorem stratum {K : Set (Z k m)} {μ₀ : Measure (Z k m)} [IsFiniteMeasure μ₀] (hμ₀ : μ₀ ≠ 0)
    (hK : μ₀ Kᶜ = 0) {s D C₀ : ℝ} (hs : 0 < s) (hF : Frost μ₀ s C₀) (hD : BoxCount K D) {ε : ℝ}
    (hε : 0 < ε) (hεs : ε < s) :
    ∃ (d C : ℝ) (S : Set (Z k m)), s - ε ≤ d ∧ d ≤ D ∧ MeasurableSet S ∧ μ₀ S ≠ 0 ∧
      Frost (μ₀.restrict S) d C ∧
      (∀ᵐ z ∂(μ₀.restrict S), ∀ᶠ j : ℕ in atTop,
        (2 : ℝ) ^ (-(j : ℝ) * (D + ε)) ≤ (μ₀.restrict S).real (cube j (cell j z))) ∧
      (∀ᵐ z ∂(μ₀.restrict S), ∃ᶠ j : ℕ in atTop,
        (2 : ℝ) ^ (-(j : ℝ) * (d + 3 * ε)) ≤ (μ₀.restrict S).real (cube j (cell j z))) := by
  obtain ⟨d, hsd, hd, hdε⟩ := exists_exponent hμ₀ hK hF hD hε
  have hd0 : 0 < d := by linarith
  obtain ⟨n, hn⟩ := exists_str hd hdε
  have hSm := measurable_Str μ₀ (d + ε) d n
  obtain ⟨C, hC⟩ := frost_restrict μ₀ hd0 (S := Str μ₀ (d + ε) d n) (n := n)
    fun z hz ↦ (mem_Str.1 hz).2
  have hμK : μ₀.restrict (Str μ₀ (d + ε) d n) Kᶜ = 0 :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self hK
  refine ⟨d, C, Str μ₀ (d + ε) d n, hsd, light_le hμ₀ hK hD hd, hSm, hn, hC, ?_, ?_⟩
  · filter_upwards [heavy hD hε _ hμK] with z hz
    filter_upwards [hz] with j hj
    exact le_real_of_e2_le _ hj.le
  · filter_upwards [rel_heavy (μ₀.restrict (Str μ₀ (d + ε) d n)) μ₀ hε, ae_restrict_mem hSm]
      with z h1 h2
    refine ((mem_Str.1 h2).1.and_eventually h1).mono fun j hj ↦ le_real_of_e2_le _ ?_
    obtain ⟨h3, h4⟩ := hj
    have h5 : (0 : ℝ) ≤ (j : ℝ) * ε := mul_nonneg (Nat.cast_nonneg j) hε.le
    calc e2 (-(j : ℝ) * (d + 3 * ε)) ≤ e2 (-(j : ℝ) * ε + -(j : ℝ) * (d + ε)) :=
          e2_mono (by nlinarith)
      _ = e2 (-(j : ℝ) * ε) * e2 (-(j : ℝ) * (d + ε)) := e2_add _ _
      _ ≤ e2 (-(j : ℝ) * ε) * μ₀ (cube j (cell j z)) := mul_le_mul' le_rfl h3.le
      _ ≤ μ₀.restrict (Str μ₀ (d + ε) d n) (cube j (cell j z)) := h4.le

end KPlane
