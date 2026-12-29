-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.HighProjection
public import KPlaneVisibility.Pairing
public import KPlaneVisibility.Comparison

/-!
# Many points project close together along a line (8.3)

The pairing estimate in the quotient by a line.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-- The points whose difference from `z` is within `ρ` of the line spanned by `((1, w), v)`. -/
def lineTube (w : E l) (v : E m) (z : Z (l + 1) m) (ρ : ℝ) : Set (Z (l + 1) m) :=
  {z' | ‖quot w v (z' - z)‖ ≤ ρ}

/-! ### Elementary algebra and coordinate estimates -/

private lemma inv_two_pow_rpow (j : ℕ) (x : ℝ) :
    ((2 : ℝ)⁻¹ ^ j) ^ x = (2 : ℝ) ^ (-(j : ℝ) * x) := by
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) j, ← Real.rpow_mul (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← neg_mul]

private lemma two_rpow_neg_mul_eq_pow (j : ℕ) (x : ℝ) :
    (2 : ℝ) ^ (-(j : ℝ) * x) = ((2 : ℝ) ^ (-x)) ^ j := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-x)) j, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma two_rpow_neg_mul_le (j : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (2 : ℝ) ^ (-(j : ℝ) * b) ≤ (2 : ℝ) ^ (-(j : ℝ) * a) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private lemma norm_le_dim_mul {n : ℕ} (v : E n) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, |v i| ≤ s) :
    ‖v‖ ≤ (n : ℝ) * s := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i : Fin n, ‖v i‖ ^ 2)
      ≤ √(∑ _i : Fin n, s ^ 2) := by
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (v i), h i]) (h i)
    _ = √((n : ℝ) * s ^ 2) := by simp
    _ ≤ √(((n : ℝ) * s) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) n
        nlinarith [sq_nonneg s]
    _ = (n : ℝ) * s := Real.sqrt_sq (by positivity)

private lemma abs_coord_le_norm {n : ℕ} (v : E n) (i : Fin n) : |v i| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : |v i| ^ 2 ≤ ∑ j : Fin n, ‖v j‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using
      Finset.single_le_sum (f := fun j : Fin n ↦ ‖v j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  calc |v i| = √(|v i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ √(∑ j : Fin n, ‖v j‖ ^ 2) := Real.sqrt_le_sqrt h1

private lemma abs_sub_le_inv_two_pow_of_floor_eq {j : ℕ} {x y : ℝ}
    (h : ⌊(2 : ℝ) ^ j * x⌋ = ⌊(2 : ℝ) ^ j * y⌋) : |x - y| ≤ (2 : ℝ)⁻¹ ^ j := by
  have hx1 : (⌊(2 : ℝ) ^ j * x⌋ : ℝ) ≤ (2 : ℝ) ^ j * x := Int.floor_le _
  have hx2 : (2 : ℝ) ^ j * x < (⌊(2 : ℝ) ^ j * x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hy1 : (⌊(2 : ℝ) ^ j * y⌋ : ℝ) ≤ (2 : ℝ) ^ j * y := Int.floor_le _
  have hy2 : (2 : ℝ) ^ j * y < (⌊(2 : ℝ) ^ j * y⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [h] at hx1 hx2
  have habs : |(2 : ℝ) ^ j * (x - y)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)] at habs
  have hmul : (2 : ℝ)⁻¹ ^ j * ((2 : ℝ) ^ j * |x - y|) ≤ (2 : ℝ)⁻¹ ^ j * 1 :=
    mul_le_mul_of_nonneg_left habs (by positivity)
  have hcancel : (2 : ℝ)⁻¹ ^ j * (2 : ℝ) ^ j = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have hlhs : (2 : ℝ)⁻¹ ^ j * ((2 : ℝ) ^ j * |x - y|) = |x - y| := by
    rw [← mul_assoc, hcancel, one_mul]
  linarith

private lemma norm_sub_le_of_cell_eq {k m : ℕ} {j : ℕ} {y z : Z k m}
    (h : cell j y = cell j z) : ‖y - z‖ ≤ ((k : ℝ) + m) * (2 : ℝ)⁻¹ ^ j := by
  have h1 : ∀ i : Fin k, |(y.1 - z.1) i| ≤ (2 : ℝ)⁻¹ ^ j := fun i ↦
    abs_sub_le_inv_two_pow_of_floor_eq (congr_fun (congr_arg Prod.fst h) i)
  have h2 : ∀ i : Fin m, |(y.2 - z.2) i| ≤ (2 : ℝ)⁻¹ ^ j := fun i ↦
    abs_sub_le_inv_two_pow_of_floor_eq (congr_fun (congr_arg Prod.snd h) i)
  have hn1 : ‖y.1 - z.1‖ ≤ ((k : ℝ) + m) * (2 : ℝ)⁻¹ ^ j :=
    (norm_le_dim_mul (y.1 - z.1) (by positivity) h1).trans
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))
  have hn2 : ‖y.2 - z.2‖ ≤ ((k : ℝ) + m) * (2 : ℝ)⁻¹ ^ j :=
    (norm_le_dim_mul (y.2 - z.2) (by positivity) h2).trans
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
  rw [Prod.norm_def]
  exact max_le hn1 hn2

private lemma floor_mem_Icc_of_abs_le {x B : ℝ} (hB : 0 ≤ B) (h : |x| ≤ B) :
    ⌊x⌋ ∈ Finset.Icc (-((⌈B⌉₊ : ℤ) + 1)) ((⌈B⌉₊ : ℤ) + 1) := by
  rw [Finset.mem_Icc]
  have hab := abs_le.mp h
  have hceil : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
  refine ⟨Int.le_floor.mpr ?_, le_of_lt (Int.floor_lt.mpr ?_)⟩
  · push_cast; linarith
  · push_cast; linarith

/-! ### Linearity, continuity, and measurability -/

private def coordLin (n : ℕ) (i : Fin n) : E n →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_coord (n : ℕ) (i : Fin n) : Continuous (fun x : E n ↦ x i) :=
  (coordLin n i).continuous_of_finiteDimensional

private def toLpLin (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] E n where
  toFun := WithLp.toLp 2
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private lemma continuous_toLp (n : ℕ) : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → E n) :=
  (toLpLin n).continuous_of_finiteDimensional

private noncomputable def PALin {k m : ℕ} (A : Mat k m) : Z k m →ₗ[ℝ] E m where
  toFun := PA A
  map_add' z w := by simp [PA, map_add]; abel
  map_smul' c z := by simp [PA, map_smul, smul_sub]

private lemma continuous_PA {k m : ℕ} (A : Mat k m) : Continuous (PA A) :=
  continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)

private lemma PA_sub {k m : ℕ} (A : Mat k m) (y z : Z k m) :
    PA A (y - z) = PA A y - PA A z :=
  (PALin A).map_sub y z

private lemma exists_lipschitz_PA {k m : ℕ} (A : Mat k m) :
    ∃ L : ℝ, 0 < L ∧ ∀ y z : Z k m, ‖PA A y - PA A z‖ ≤ L * ‖y - z‖ := by
  have h0 : ContinuousAt (PA A) 0 := (continuous_PA A).continuousAt
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp h0 1 zero_lt_one
  refine ⟨2 / δ, by positivity, fun y z ↦ ?_⟩
  rw [← PA_sub]
  set u : Z k m := y - z
  by_cases hu : ‖u‖ = 0
  · have hu0 : u = 0 := norm_eq_zero.mp hu
    have hPA0 : PA A 0 = 0 := (PALin A).map_zero
    simp [hu0, hPA0]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    set c : ℝ := δ / (2 * ‖u‖)
    have hc_pos : 0 < c := by positivity
    have hcu : c * ‖u‖ = δ / 2 := by
      apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      dsimp only [c]
      rw [mul_assoc, mul_comm ‖u‖ 2, div_mul_cancel₀ _ (by positivity),
        div_mul_cancel₀ _ (by norm_num)]
    have hdist : dist (c • u) 0 < δ := by
      rw [dist_zero_right, Prod.norm_def, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul,
        Real.norm_of_nonneg hc_pos.le]
      have h1 : c * ‖u.1‖ ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_left (norm_fst_le u) hc_pos.le).trans_eq hcu
      have h2 : c * ‖u.2‖ ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_left (norm_snd_le u) hc_pos.le).trans_eq hcu
      exact lt_of_le_of_lt (max_le h1 h2) (by linarith)
    have hlt := hδ_lt hdist
    have hPA0 : PA A 0 = 0 := (PALin A).map_zero
    rw [hPA0, dist_zero_right] at hlt
    have hsmul : PA A (c • u) = c • PA A u := (PALin A).map_smul c u
    rw [hsmul, norm_smul, Real.norm_of_nonneg hc_pos.le] at hlt
    have hle : c * ‖PA A u‖ ≤ 1 := hlt.le
    refine le_of_mul_le_mul_left (hle.trans_eq ?_) hc_pos
    calc (1 : ℝ) = (δ / 2) * (2 / δ) := by
          rw [div_mul_div_comm, mul_comm δ 2, div_self (by positivity)]
      _ = (c * ‖u‖) * (2 / δ) := by rw [hcu]
      _ = c * ((2 / δ) * ‖u‖) := by ring

private noncomputable def quotLin (w : E l) (v : E m) : Z (l + 1) m →ₗ[ℝ] Z l m where
  toFun := quot w v
  map_add' z z' := by
    apply Prod.ext
    · ext i; simp [quot, add_mul]; ring
    · simp [quot, add_smul]; abel
  map_smul' c z := by
    apply Prod.ext
    · ext i; simp [quot]; ring
    · simp [quot, mul_smul, smul_sub]

private lemma continuous_quot (w : E l) (v : E m) : Continuous (quot w v) := by
  refine Continuous.prodMk ?_ ?_
  · refine (continuous_toLp l).comp (continuous_pi fun i ↦ ?_)
    exact ((continuous_coord (l + 1) i.succ).comp continuous_fst).sub
      (((continuous_coord (l + 1) 0).comp continuous_fst).mul continuous_const)
  · exact continuous_snd.sub
      (((continuous_coord (l + 1) 0).comp continuous_fst).smul continuous_const)

private lemma quot_sub (w : E l) (v : E m) (z' z : Z (l + 1) m) :
    quot w v (z' - z) = quot w v z' - quot w v z :=
  (quotLin w v).map_sub z' z

private lemma continuous_mat_entry {k m : ℕ} (i : Fin m) (j : Fin k) :
    Continuous (fun A : Mat k m ↦ A i j) :=
  (continuous_apply j : Continuous fun r : Fin k → ℝ ↦ r j).comp
    (continuous_apply i : Continuous fun A : Mat k m ↦ A i)

private lemma continuous_slope :
    Continuous fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2 := by
  refine (continuous_toLp m).comp (continuous_pi fun i ↦ ?_)
  refine ((continuous_mat_entry i 0).comp continuous_fst).add ?_
  have hsum : ∀ s : Finset (Fin l),
      Continuous fun p : Mat (l + 1) m × E l ↦ ∑ j ∈ s, p.1 i j.succ * p.2 j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : Mat (l + 1) m × E l ↦ (0 : ℝ))
    | insert a s ha ih =>
      have heq : (fun p : Mat (l + 1) m × E l ↦ ∑ j ∈ insert a s, p.1 i j.succ * p.2 j) =
          fun p ↦ p.1 i a.succ * p.2 a + ∑ j ∈ s, p.1 i j.succ * p.2 j := by
        ext p; exact Finset.sum_insert ha
      rw [heq]
      exact (((continuous_mat_entry i a.succ).comp continuous_fst).mul
        ((continuous_coord l a).comp continuous_snd)).add ih
  exact hsum Finset.univ

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have heq : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ n ∈ s, Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro hx
      exact ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩
    · rintro ⟨n, hn, h1, h2⟩
      have hfn : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨h1, h2⟩
      rwa [hfn]
  rw [heq]
  exact MeasurableSet.biUnion s.to_countable fun _ _ ↦ measurableSet_Ico

private lemma measurable_cell {k m : ℕ} (j : ℕ) : Measurable (cell (k := k) (m := m) j) := by
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.mpr fun i ↦ ?_
    exact measurable_int_floor.comp
      (measurable_const.mul ((continuous_coord k i).measurable.comp measurable_fst))
  · refine measurable_pi_iff.mpr fun i ↦ ?_
    exact measurable_int_floor.comp
      (measurable_const.mul ((continuous_coord m i).measurable.comp measurable_snd))

private lemma measurableSet_cube {k m : ℕ} (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube (k := k) (m := m) j q) :=
  (measurableSet_singleton q).preimage (measurable_cell j)

private lemma measurable_tsum_ennreal {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) : Measurable fun a ↦ ∑' n, f n a := by
  have hsum : ∀ N : ℕ, Measurable fun a ↦ ∑ n ∈ Finset.range N, f n a := by
    intro N
    induction N with
    | zero => simpa using measurable_const
    | succ N ih =>
      have h' : (fun a ↦ ∑ n ∈ Finset.range (N + 1), f n a) =
          (fun a ↦ ∑ n ∈ Finset.range N, f n a) + f N := by
        ext a; exact Finset.sum_range_succ (fun n ↦ f n a) N
      rw [h']
      exact ih.add (hf N)
  have heq : (fun a ↦ ∑' n, f n a) = fun a ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n a := by
    ext a
    exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  refine measurable_of_Ioi fun c ↦ ?_
  have hpre : (fun a ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n a) ⁻¹' Set.Ioi c =
      ⋃ N : ℕ, (fun a ↦ ∑ n ∈ Finset.range N, f n a) ⁻¹' Set.Ioi c := by
    ext a
    simp [lt_iSup_iff]
  rw [hpre]
  exact MeasurableSet.iUnion fun N ↦ measurableSet_Ioi.preimage (hsum N)

private lemma measurable_kernel_prod_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) (hfin : ∀ a, κ a Set.univ ≠ ⊤)
    {s : Set (α × β)} (hs : MeasurableSet s) :
    Measurable fun a ↦ κ a (Prod.mk a ⁻¹' s) := by
  let C : Set (Set (α × β)) := Set.image2 (· ×ˢ ·) {u : Set α | MeasurableSet u}
    {v : Set β | MeasurableSet v}
  have h_eq : (inferInstance : MeasurableSpace (α × β)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨u, hu, Set.univ, .univ, by ext ⟨a, b⟩; simp⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, .univ, v, hv, by ext ⟨a, b⟩; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact hu.prod hv
  have h_pi : IsPiSystem C := by
    rintro _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, rfl⟩ _
    exact ⟨u₁ ∩ u₂, hu₁.inter hu₂, v₁ ∩ v₂, hv₁.inter hv₂, Set.prod_inter_prod.symm⟩
  refine MeasurableSpace.induction_on_inter h_eq h_pi ?_ ?_ ?_ ?_ s hs
  · simpa using measurable_const
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    have heq : (fun a ↦ κ a (Prod.mk a ⁻¹' (u ×ˢ v))) = u.indicator (fun a ↦ κ a v) := by
      ext a
      by_cases ha : a ∈ u
      · have hpre : Prod.mk a ⁻¹' (u ×ˢ v) = v := by ext b; simp [ha]
        rw [hpre, Set.indicator_of_mem ha]
      · have hpre : Prod.mk a ⁻¹' (u ×ˢ v) = ∅ := by ext b; simp [ha]
        rw [hpre, measure_empty, Set.indicator_of_notMem ha]
    rw [heq]
    exact (κ.measurable_coe hv).indicator hu
  · intro t ht htm
    have heq : (fun a ↦ κ a (Prod.mk a ⁻¹' tᶜ)) =
        fun a ↦ κ a Set.univ - κ a (Prod.mk a ⁻¹' t) := by
      ext a
      have ht' : MeasurableSet (Prod.mk a ⁻¹' t) :=
        ht.preimage (measurable_const.prodMk measurable_id)
      rw [Set.preimage_compl,
        measure_compl ht' (ne_top_of_le_ne_top (hfin a) (measure_mono (subset_univ _)))]
    rw [heq]
    exact (κ.measurable_coe .univ).sub htm
  · intro f hdisj hfm hmeas
    have heq : (fun a ↦ κ a (Prod.mk a ⁻¹' (⋃ i, f i))) =
        fun a ↦ ∑' i, κ a (Prod.mk a ⁻¹' f i) := by
      ext a
      rw [Set.preimage_iUnion, measure_iUnion]
      · intro i j hij
        exact (hdisj hij).preimage (Prod.mk a)
      · intro i
        exact (hfm i).preimage (measurable_const.prodMk measurable_id)
    rw [heq]
    exact measurable_tsum_ennreal hmeas

private lemma measurable_measure_closedBall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable fun x : X ↦ μ (Metric.closedBall x r) := by
  have hs : MeasurableSet {p : X × X | dist p.2 p.1 ≤ r} :=
    (isClosed_le (continuous_dist.comp (continuous_snd.prodMk continuous_fst))
      continuous_const).measurableSet
  have h := measurable_kernel_prod_apply (ProbabilityTheory.Kernel.const X μ)
    (fun _ ↦ measure_ne_top μ Set.univ) hs
  simpa [ProbabilityTheory.Kernel.const_apply, Metric.closedBall, Set.preimage] using h

private lemma ae_map_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {P : β → Prop}
    (hP : ∀ᵐ y ∂μ.map f, P y) : ∀ᵐ x ∂μ, P (f x) := by
  obtain ⟨E, hsub, hEm, hE0⟩ := exists_measurable_superset_of_null hP
  rw [Measure.map_apply hf hEm] at hE0
  exact measure_mono_null (fun x hx ↦ hsub hx) hE0

/-! ### Step 0 and Step 1: TestFamily monotonicity, finite `quotM`, and Frostman sets `Y_i` -/

private lemma testFamily_mono {k m : ℕ} {K : Set (Z k m)} {s s' : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)}
    (hσ : TestFamily K s σ) (hs' : 0 ≤ s') (hss : s' ≤ s) : TestFamily K s' σ where
  mass_le := hσ.mass_le
  carrier := hσ.carrier
  chart := hσ.chart
  frost := fun A x r hr ↦ by
    by_cases hr1 : r ≤ 1
    · refine (hσ.frost A x r hr).trans (ENNReal.ofReal_le_ofReal ?_)
      simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 hss
    · push_neg at hr1
      calc σ A (Metric.closedBall x r)
          ≤ σ A Set.univ := measure_mono (subset_univ _)
        _ ≤ 1 := hσ.mass_le A
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (1 * r ^ s') := by
            apply ENNReal.ofReal_le_ofReal
            rw [one_mul]
            exact Real.one_le_rpow hr1.le hs'

private lemma volume_box_lt_top (l m : ℕ) : (volume : Measure (Mat l m)) (box l m 1) < ⊤ := by
  have hbox_eq : box l m 1 =
      (Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin l ↦ Set.Icc (-1 : ℝ) 1) := by
    ext A
    constructor
    · intro h i _ j _
      exact abs_le.mp (h i j)
    · intro h i j
      exact abs_le.mpr (h i (Set.mem_univ i) j (Set.mem_univ j))
  show (volume : Measure (Fin m → Fin l → ℝ)) (box l m 1) < ⊤
  rw [hbox_eq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top

private lemma volume_wbox_lt_top (l : ℕ) : (volume : Measure (E l)) (wbox l) < ⊤ := by
  have hcl : IsClosed (wbox l) := by
    have heq : wbox l = ⋂ i : Fin l, {w : E l | |w i| ≤ 1} := by ext w; simp [wbox]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_coord l i).abs continuous_const
  have hbd : Bornology.IsBounded (wbox l) := by
    refine Metric.isBounded_closedBall (x := (0 : E l)) (r := (l : ℝ)) |>.subset ?_
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using norm_le_dim_mul w zero_le_one hw
  exact (Metric.isCompact_of_isClosed_isBounded hcl hbd).measure_lt_top

private lemma measurable_joinA_right (w : E l) (v : E m) : Measurable (joinA w v) :=
  measurable_joinA.comp
    ((measurable_const : Measurable fun _ : Mat l m ↦ (w, v)).prodMk measurable_id)

private lemma measurable_sigma_joinA
    (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)) (w : E l) (v : E m) :
    Measurable fun B : Mat l m ↦ σ (joinA w v B) :=
  σ.measurable.comp (measurable_joinA_right w v)

private lemma isFiniteMeasure_fiberM {K : Set (Z (l + 1) m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (w : E l) (v : E m) : IsFiniteMeasure (fiberM σ w v) := by
  refine ⟨?_⟩
  rw [fiberM, Measure.bind_apply .univ (measurable_sigma_joinA σ w v).aemeasurable]
  have hle : ∀ B : Mat l m, σ (joinA w v B) Set.univ ≤ (box l m 1).indicator 1 B := by
    intro B
    by_cases hB : B ∈ box l m 1
    · rw [Set.indicator_of_mem hB]
      exact hσ.mass_le _
    · rw [Set.indicator_of_notMem hB]
      have hA : joinA w v B ∉ box (l + 1) m 1 := by
        intro hmem
        apply hB
        intro i j
        simpa [joinA] using hmem i j.succ
      rw [hσ.chart _ hA]
      simp
  have hboxm : MeasurableSet (box l m 1) := by
    have heq : box l m 1 = ⋂ i : Fin m, ⋂ j : Fin l, {B : Mat l m | |B i j| ≤ 1} := by
      ext B; simp [box]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le ((continuous_apply j).comp (continuous_apply i)).abs
        continuous_const).measurableSet
  calc ∫⁻ B : Mat l m, σ (joinA w v B) Set.univ
      ≤ ∫⁻ B : Mat l m, (box l m 1).indicator 1 B := lintegral_mono hle
    _ = volume (box l m 1) := lintegral_indicator_one hboxm
    _ < ⊤ := volume_box_lt_top l m

private lemma isFiniteMeasure_quotM {K : Set (Z (l + 1) m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (w : E l) (v : E m) : IsFiniteMeasure (quotM σ w v) := by
  haveI := isFiniteMeasure_fiberM hσ w v
  exact ⟨by
    rw [quotM, Measure.map_apply (continuous_quot w v).measurable .univ]
    exact measure_lt_top (fiberM σ w v) _⟩

private lemma quotM_apply (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m))
    (w : E l) (v : E m) {S : Set (Z l m)} (hS : MeasurableSet S) :
    quotM σ w v S = ∫⁻ B : Mat l m, ((σ (joinA w v B)).map (quot w v)) S := by
  rw [quotM, Measure.map_apply (continuous_quot w v).measurable hS, fiberM,
    Measure.bind_apply (hS.preimage (continuous_quot w v).measurable)
      (measurable_sigma_joinA σ w v).aemeasurable]
  refine lintegral_congr fun B ↦ ?_
  rw [Measure.map_apply (continuous_quot w v).measurable hS]

private lemma ae_quotM_imp_ae_map (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m))
    (w : E l) (v : E m) {P : Z l m → Prop} (hP : ∀ᵐ y ∂quotM σ w v, P y) :
    ∀ᵐ B : Mat l m, ∀ᵐ y ∂(σ (joinA w v B)).map (quot w v), P y := by
  obtain ⟨E, hsub, hEm, hE0⟩ := exists_measurable_superset_of_null hP
  rw [quotM_apply σ w v hEm] at hE0
  have hmeas : Measurable fun B : Mat l m ↦ ((σ (joinA w v B)).map (quot w v)) E := by
    have heq : (fun B : Mat l m ↦ ((σ (joinA w v B)).map (quot w v)) E) =
        fun B ↦ σ (joinA w v B) (quot w v ⁻¹' E) := by
      ext B; rw [Measure.map_apply (continuous_quot w v).measurable hEm]
    rw [heq]
    exact (σ.measurable_coe (hEm.preimage (continuous_quot w v).measurable)).comp
      (measurable_joinA_right w v)
  have hB0 : ∀ᵐ B : Mat l m, ((σ (joinA w v B)).map (quot w v)) E = 0 :=
    (lintegral_eq_zero_iff hmeas).mp hE0
  exact hB0.mono fun B hB ↦ measure_mono_null hsub hB

private def goodSet (ρ : Measure (Z l m)) (p : ℝ) (i : ℕ) : Set (Z l m) :=
  {y | ∀ j : ℕ, i ≤ j →
    ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ j)) ≤ (2 : ℝ) ^ (-(j : ℝ) * p)}

private lemma measurableSet_goodSet (ρ : Measure (Z l m)) [IsFiniteMeasure ρ] (p : ℝ) (i : ℕ) :
    MeasurableSet (goodSet ρ p i) := by
  have heq : goodSet ρ p i = ⋂ j : ℕ, ⋂ (_ : i ≤ j),
      {y : Z l m | ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ j)) ≤ (2 : ℝ) ^ (-(j : ℝ) * p)} := by
    ext y; simp [goodSet]
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_Iic.preimage
    (measurable_measure_closedBall ρ ((2 : ℝ)⁻¹ ^ j)).ennreal_toReal

private lemma ae_mem_iUnion_goodSet {ρ : Measure (Z l m)} {p : ℝ}
    (hρ : ∀ᵐ y ∂ρ, ∀ᶠ j : ℕ in atTop,
      ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ j)) ≤ (2 : ℝ) ^ (-(j : ℝ) * p)) :
    ∀ᵐ y ∂ρ, y ∈ ⋃ i : ℕ, goodSet ρ p i :=
  hρ.mono fun y hy ↦ by
    rw [Filter.eventually_atTop] at hy
    simpa [goodSet] using hy

private lemma frost_restrict_goodSet (ρ : Measure (Z l m)) [IsFiniteMeasure ρ] {p : ℝ}
    (hp : 0 < p) (i : ℕ) :
    Frost (ρ.restrict (goodSet ρ p i)) p
      ((4 : ℝ) ^ p + ρ.real Set.univ * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * p)) := by
  intro x r hr
  rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
  set C_i : ℝ := (4 : ℝ) ^ p + ρ.real Set.univ * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * p)
  by_cases hne : (Metric.closedBall x r ∩ goodSet ρ p i).Nonempty
  · obtain ⟨y, hyx, hyi⟩ := hne
    by_cases h2r : 2 * r ≤ (2 : ℝ)⁻¹ ^ i
    · have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n < 2 * r := by
        have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)
        exact (htend.eventually (gt_mem_nhds (by positivity : 0 < 2 * r))).exists
      classical
      let n₀ := Nat.find hex
      have hn₀_spec : (2 : ℝ)⁻¹ ^ n₀ < 2 * r := Nat.find_spec hex
      have hi_lt : i < n₀ := by
        by_contra hle
        push_neg at hle
        have hpow : (2 : ℝ)⁻¹ ^ i ≤ (2 : ℝ)⁻¹ ^ n₀ :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hle
        linarith
      let j := n₀ - 1
      have hij : i ≤ j := by omega
      have hj1 : j + 1 = n₀ := by omega
      have hj_lo : (2 : ℝ)⁻¹ ^ (j + 1) < 2 * r := by rwa [hj1]
      have hj_hi : 2 * r ≤ (2 : ℝ)⁻¹ ^ j := by
        have hmin := Nat.find_min hex (show j < n₀ by omega)
        linarith
      have hsub : Metric.closedBall x r ⊆ Metric.closedBall y ((2 : ℝ)⁻¹ ^ j) := by
        intro z hz
        rw [Metric.mem_closedBall] at hz hyx ⊢
        calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
          _ = dist z x + dist y x := by rw [dist_comm x y]
          _ ≤ r + r := add_le_add hz hyx
          _ = 2 * r := by ring
          _ ≤ (2 : ℝ)⁻¹ ^ j := hj_hi
      have hmeas_le : ρ (Metric.closedBall x r ∩ goodSet ρ p i) ≤
          ρ (Metric.closedBall y ((2 : ℝ)⁻¹ ^ j)) :=
        measure_mono (inter_subset_left.trans hsub)
      rw [← ENNReal.ofReal_toReal (measure_ne_top ρ (Metric.closedBall y ((2 : ℝ)⁻¹ ^ j)))]
        at hmeas_le
      refine hmeas_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hstep1 : ρ.real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ j)) ≤ (2 : ℝ) ^ (-(j : ℝ) * p) :=
        hyi j hij
      have h4r : (2 : ℝ)⁻¹ ^ j < 4 * r := by
        have : (2 : ℝ)⁻¹ ^ (j + 1) = (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ := pow_succ _ _
        linarith
      have hstep2 : (2 : ℝ) ^ (-(j : ℝ) * p) ≤ (4 : ℝ) ^ p * r ^ p := by
        rw [← inv_two_pow_rpow, ← Real.mul_rpow (by positivity) hr.le]
        exact Real.rpow_le_rpow (by positivity) h4r.le hp.le
      have hstep3 : (4 : ℝ) ^ p * r ^ p ≤ C_i * r ^ p := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ ρ.real Set.univ * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * p) :=
          mul_nonneg ENNReal.toReal_nonneg (by positivity)
        linarith
      exact hstep1.trans (hstep2.trans hstep3)
    · push_neg at h2r
      have hsub : ρ (Metric.closedBall x r ∩ goodSet ρ p i) ≤ ρ Set.univ :=
        measure_mono (subset_univ _)
      rw [← ENNReal.ofReal_toReal (measure_ne_top ρ Set.univ)] at hsub
      refine hsub.trans (ENNReal.ofReal_le_ofReal ?_)
      have hr_gt : (2 : ℝ)⁻¹ ^ (i + 1) < r := by
        have : (2 : ℝ)⁻¹ ^ (i + 1) = (2 : ℝ)⁻¹ ^ i * (2 : ℝ)⁻¹ := pow_succ _ _
        linarith
      have h1_le : 1 ≤ (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * p) * r ^ p := by
        have hrpow : (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) * p) ≤ r ^ p := by
          rw [← inv_two_pow_rpow]
          exact Real.rpow_le_rpow (by positivity) hr_gt.le hp.le
        calc (1 : ℝ) = (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * p) * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) * p) := by
              rw [← Real.rpow_add (by positivity)]
              have : ((i + 1 : ℕ) : ℝ) * p + -((i + 1 : ℕ) : ℝ) * p = 0 := by ring
              rw [this, Real.rpow_zero]
          _ ≤ (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * p) * r ^ p :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
      have hstep1 : ρ.real Set.univ ≤
          ρ.real Set.univ * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * p) * r ^ p := by
        calc ρ.real Set.univ = ρ.real Set.univ * 1 := (mul_one _).symm
          _ ≤ ρ.real Set.univ * ((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * p) * r ^ p) :=
              mul_le_mul_of_nonneg_left h1_le ENNReal.toReal_nonneg
          _ = ρ.real Set.univ * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * p) * r ^ p := by ring
      have hstep2 : ρ.real Set.univ * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * p) * r ^ p ≤ C_i * r ^ p := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ p by positivity]
      exact hstep1.trans hstep2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact zero_le

/-! ### Step 3: Gaussian energy from the base ball bound -/

private lemma integrable_gauss_inner {m : ℕ} (ν : Measure (E m)) [IsFiniteMeasure ν] (t : ℝ)
    (x : E m) :
    Integrable (fun y : E m ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ν := by
  have hc : Continuous fun y : E m ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) :=
    Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private lemma stronglyMeasurable_gauss_outer {m : ℕ} (ν : Measure (E m)) [IsFiniteMeasure ν]
    (t : ℝ) :
    StronglyMeasurable fun x : E m ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν := by
  have hc : Continuous fun p : E m × E m ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) :=
    Real.continuous_exp.comp
      (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _)
  exact hc.stronglyMeasurable.integral_prod_right

private lemma gauss_outer_le {m : ℕ} (ν : Measure (E m)) [IsFiniteMeasure ν] (t : ℝ) (x : E m) :
    ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν ≤ ν.real Set.univ := by
  calc ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν
      ≤ ∫ _ : E m, (1 : ℝ) ∂ν :=
        integral_mono (integrable_gauss_inner ν t x) (integrable_const 1) fun y ↦
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    _ = ν.real Set.univ := by simp

private lemma summable_exp_mul_rpow (m : ℕ) {β : ℝ} (hβm : β ≤ m) :
    Summable fun L : ℕ ↦ Real.exp (-(L : ℝ) ^ 2 / 2) * ((L : ℝ) + 1) ^ β := by
  rw [← summable_nat_add_iff 1]
  set C_m : ℝ := (2 : ℝ) ^ m * ((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 2)
  have hdom : Summable fun k : ℕ ↦ C_m * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr h1).mul_left C_m
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hdom
  set x : ℝ := ((k + 1 : ℕ) : ℝ)
  have hx1 : 1 ≤ x := by dsimp only [x]; push_cast; linarith
  have hx0 : 0 < x := by linarith
  have h1 : (x + 1) ^ β ≤ (2 : ℝ) ^ m * x ^ m := by
    calc (x + 1) ^ β ≤ (x + 1) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hβm
      _ = (x + 1) ^ m := Real.rpow_natCast _ _
      _ ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = (2 : ℝ) ^ m * x ^ m := mul_pow _ _ _
  have h2 : Real.exp (-x ^ 2 / 2) ≤ ((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 2) / x ^ (m + 2) := by
    have hsq : x ≤ x ^ 2 := by nlinarith
    have hexp1 : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-x / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hfac : (x / 2) ^ (m + 2) / ((m + 2).factorial : ℝ) ≤ Real.exp (x / 2) :=
      Real.pow_div_factorial_le_exp (x / 2) (by positivity) (m + 2)
    have hinv : (Real.exp (x / 2))⁻¹ ≤ ((m + 2).factorial : ℝ) / (x / 2) ^ (m + 2) := by
      have h := inv_anti₀ (by positivity) hfac
      rwa [inv_div] at h
    have hrew : Real.exp (-x / 2) = (Real.exp (x / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have halg : ((m + 2).factorial : ℝ) / (x / 2) ^ (m + 2) =
        ((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 2) / x ^ (m + 2) := by
      rw [div_pow, div_div_eq_mul_div]
    linarith
  calc Real.exp (-x ^ 2 / 2) * (x + 1) ^ β
      ≤ (((m + 2).factorial : ℝ) * (2 : ℝ) ^ (m + 2) / x ^ (m + 2)) * ((2 : ℝ) ^ m * x ^ m) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = C_m * (1 / x ^ 2) := by
        dsimp only [C_m]
        rw [pow_add x m 2]
        field_simp
        try ring

private lemma gE_le_of_ball_bound {ν : Measure (E m)} (hν1 : ν Set.univ ≤ 1) {β C' : ℝ}
    (hβ0 : 0 ≤ β) (hβm : β ≤ m)
    (hball : ∀ p : E m, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ν (Metric.closedBall p t) ≤ ENNReal.ofReal (C' * t ^ β)) :
    ∃ Cβ : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → gE t ν ν ≤ Cβ * t ^ β := by
  haveI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hν1 ENNReal.one_lt_top⟩
  set C₁ : ℝ := max C' 0 + 1
  have hC₁_ge1 : 1 ≤ C₁ := by linarith [le_max_right C' 0]
  have hC₁_ge : C' ≤ C₁ := by linarith [le_max_left C' 0]
  have hC₁_pos : 0 < C₁ := by linarith
  have hball_all : ∀ p : E m, ∀ r : ℝ, 0 < r →
      ν (Metric.closedBall p r) ≤ ENNReal.ofReal (C₁ * r ^ β) := by
    intro p r hr
    by_cases hr1 : r ≤ 1
    · exact (hball p r hr hr1).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁_ge (by positivity)))
    · push_neg at hr1
      calc ν (Metric.closedBall p r)
          ≤ ν Set.univ := measure_mono (subset_univ _)
        _ ≤ 1 := hν1
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (C₁ * r ^ β) := by
            apply ENNReal.ofReal_le_ofReal
            have hrp : 1 ≤ r ^ β := Real.one_le_rpow hr1.le hβ0
            nlinarith
  have hsum := summable_exp_mul_rpow m hβm
  set S : ℝ := ∑' L : ℕ, Real.exp (-(L : ℝ) ^ 2 / 2) * ((L : ℝ) + 1) ^ β
  have hS0 : 0 ≤ S := tsum_nonneg fun L ↦ by positivity
  refine ⟨S * C₁, fun t ht ht1 ↦ ?_⟩
  have hinner : ∀ x : E m, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν ≤ S * C₁ * t ^ β := by
    intro x
    let g : E m → ℝ := fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))
    have hof : ENNReal.ofReal (∫ y, g y ∂ν) = ∫⁻ y, ENNReal.ofReal (g y) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal (integrable_gauss_inner ν t x)
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ S * C₁ * t ^ β), hof]
    let A : ℕ → Set (E m) := fun L ↦ {y | (L : ℝ) * t ≤ ‖x - y‖ ∧ ‖x - y‖ < ((L : ℝ) + 1) * t}
    have hcov : (Set.univ : Set (E m)) ⊆ ⋃ L : ℕ, A L := by
      intro y _
      refine Set.mem_iUnion.mpr ⟨⌊‖x - y‖ / t⌋₊, ?_, ?_⟩
      · exact (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
      · exact (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
    calc ∫⁻ y, ENNReal.ofReal (g y) ∂ν
        = ∫⁻ y in Set.univ, ENNReal.ofReal (g y) ∂ν := (Measure.restrict_univ (μ := ν)).symm ▸ rfl
      _ ≤ ∫⁻ y in ⋃ L : ℕ, A L, ENNReal.ofReal (g y) ∂ν := lintegral_mono_set hcov
      _ ≤ ∑' L : ℕ, ∫⁻ y in A L, ENNReal.ofReal (g y) ∂ν := lintegral_iUnion_le A _
      _ ≤ ∑' L : ℕ, ENNReal.ofReal
            (Real.exp (-(L : ℝ) ^ 2 / 2) * ((L : ℝ) + 1) ^ β * (C₁ * t ^ β)) := by
          refine ENNReal.tsum_le_tsum fun L ↦ ?_
          have hALm : MeasurableSet (A L) :=
            (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet.inter
              (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const).measurableSet
          have hg_le : ∀ y ∈ A L, ENNReal.ofReal (g y) ≤ ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2)) := by
            intro y hy
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.mpr
            have hsq : ((L : ℝ) * t) ^ 2 ≤ ‖x - y‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hy.1 2
            have heq : -((L : ℝ) * t) ^ 2 / (2 * t ^ 2) = -(L : ℝ) ^ 2 / 2 := by
              rw [mul_pow]; field_simp
            rw [← heq]
            exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
          have hAL_sub : A L ⊆ Metric.closedBall x (((L : ℝ) + 1) * t) := by
            intro y hy
            rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
            exact hy.2.le
          calc ∫⁻ y in A L, ENNReal.ofReal (g y) ∂ν
              ≤ ∫⁻ _ in A L, ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2)) ∂ν :=
                lintegral_mono_ae ((ae_restrict_mem hALm).mono hg_le)
            _ = ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2)) * ν (A L) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2)) *
                  ν (Metric.closedBall x (((L : ℝ) + 1) * t)) :=
                mul_le_mul_of_nonneg_left (measure_mono hAL_sub) zero_le
            _ ≤ ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2)) *
                  ENNReal.ofReal (C₁ * (((L : ℝ) + 1) * t) ^ β) :=
                mul_le_mul_of_nonneg_left (hball_all x (((L : ℝ) + 1) * t) (by positivity)) zero_le
            _ = ENNReal.ofReal (Real.exp (-(L : ℝ) ^ 2 / 2) * ((L : ℝ) + 1) ^ β * (C₁ * t ^ β)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), Real.mul_rpow (by positivity) ht.le]
                congr 1; ring
      _ = ENNReal.ofReal (S * C₁ * t ^ β) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun L ↦ by positivity) (hsum.mul_right (C₁ * t ^ β)),
            tsum_mul_right, mul_assoc]
  have hout_int : Integrable (fun x : E m ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) ν := by
    refine (integrable_const (ν.real Set.univ)).mono'
      (stronglyMeasurable_gauss_outer ν t).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    exact gauss_outer_le ν t x
  have hν_real_le : ν.real Set.univ ≤ 1 := by
    simpa [Measure.real_def] using ENNReal.toReal_mono ENNReal.one_ne_top hν1
  calc gE t ν ν
      = ∫ x, (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) ∂ν := rfl
    _ ≤ ∫ _ : E m, (S * C₁ * t ^ β) ∂ν :=
        integral_mono hout_int (integrable_const _) hinner
    _ = ν.real Set.univ * (S * C₁ * t ^ β) := by simp
    _ ≤ 1 * (S * C₁ * t ^ β) := mul_le_mul_of_nonneg_right hν_real_le (by positivity)
    _ = S * C₁ * t ^ β := one_mul _

/-! ### Steps 4 and 7: Counting light cubes and Borel--Cantelli -/

private lemma exists_finset_cubes_Z {k m : ℕ} {K : Set (Z k m)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∃ Q : Finset ((Fin k → ℤ) × (Fin m → ℤ)),
      (∀ y ∈ K, cell j y ∈ Q) ∧ (Q.card : ℝ) ≤ C * (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Z k m)
  set R₀ : ℝ := max R 0
  have hR₀0 : 0 ≤ R₀ := le_max_right R 0
  refine ⟨(2 * R₀ + 5) ^ (k + m), by positivity, fun j ↦ ?_⟩
  let M : ℕ := ⌈(2 : ℝ) ^ j * R₀⌉₊ + 1
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let Q : Finset ((Fin k → ℤ) × (Fin m → ℤ)) :=
    Fintype.piFinset (fun _ : Fin k ↦ I) ×ˢ Fintype.piFinset (fun _ : Fin m ↦ I)
  refine ⟨Q, ?_, ?_⟩
  · intro y hy
    have hyn : ‖y‖ ≤ R₀ := by
      have hmem := hR hy
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R 0)
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · intro a
      have ha : |(2 : ℝ) ^ j * y.1 a| ≤ (2 : ℝ) ^ j * R₀ := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
        exact mul_le_mul_of_nonneg_left
          ((abs_coord_le_norm y.1 a).trans ((norm_fst_le y).trans hyn)) (by positivity)
      simpa [cell, I, M] using floor_mem_Icc_of_abs_le (by positivity) ha
    · intro b
      have hb : |(2 : ℝ) ^ j * y.2 b| ≤ (2 : ℝ) ^ j * R₀ := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
        exact mul_le_mul_of_nonneg_left
          ((abs_coord_le_norm y.2 b).trans ((norm_snd_le y).trans hyn)) (by positivity)
      simpa [cell, I, M] using floor_mem_Icc_of_abs_le (by positivity) hb
  · have hIcard : I.card = 2 * M + 1 := by
      have hsub : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by omega
      rw [show I = Finset.Icc (-(M : ℤ)) (M : ℤ) from rfl, Int.card_Icc, hsub, Int.toNat_natCast]
    have hQcard : Q.card = I.card ^ (k + m) := by
      simp [Q, Finset.card_product, Fintype.card_piFinset, pow_add]
    have hI_le : (I.card : ℝ) ≤ (2 * R₀ + 5) * (2 : ℝ) ^ j := by
      have hceil : (⌈(2 : ℝ) ^ j * R₀⌉₊ : ℝ) < (2 : ℝ) ^ j * R₀ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [hIcard]
      push_cast [M]
      nlinarith
    have hpow : ((2 : ℝ) ^ j) ^ (k + m) = (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [hQcard, Nat.cast_pow]
    calc (I.card : ℝ) ^ (k + m)
        ≤ ((2 * R₀ + 5) * (2 : ℝ) ^ j) ^ (k + m) := pow_le_pow_left₀ (by positivity) hI_le _
      _ = (2 * R₀ + 5) ^ (k + m) * ((2 : ℝ) ^ j) ^ (k + m) := mul_pow _ _ _
      _ = (2 * R₀ + 5) ^ (k + m) * (2 : ℝ) ^ ((j : ℝ) * ((k : ℝ) + m)) := by rw [hpow]

private lemma ae_eventually_cube_lower {k m : ℕ} {K : Set (Z k m)} (hK : IsCompact K)
    {μ : Measure (Z k m)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ y ∂μ, ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * ((k : ℝ) + m + δ)) ≤ μ.real (cube j (cell j y)) := by
  set N : ℝ := (k : ℝ) + m
  let Bad : ℕ → Set (Z k m) := fun j ↦ {y | μ.real (cube j (cell j y)) < (2 : ℝ) ^ (-(j : ℝ) * (N + δ))}
  obtain ⟨C, hC0, hQ⟩ := exists_finset_cubes_Z hK
  have hBad_le : ∀ j : ℕ, μ (Bad j) ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (-δ)) ^ j) := by
    intro j
    obtain ⟨Q, hQcov, hQcard⟩ := hQ j
    let Qbad := Q.filter fun q ↦ μ.real (cube j q) < (2 : ℝ) ^ (-(j : ℝ) * (N + δ))
    have hsub : Bad j ⊆ Kᶜ ∪ ⋃ q ∈ Qbad, cube j q := by
      intro y hy
      by_cases hyK : y ∈ K
      · right
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hQcov y hyK, hy⟩) rfl
      · exact Or.inl hyK
    calc μ (Bad j)
        ≤ μ (Kᶜ ∪ ⋃ q ∈ Qbad, cube j q) := measure_mono hsub
      _ ≤ μ Kᶜ + μ (⋃ q ∈ Qbad, cube j q) := measure_union_le _ _
      _ = μ (⋃ q ∈ Qbad, cube j q) := by rw [hμK, zero_add]
      _ ≤ ∑ q ∈ Qbad, μ (cube j q) := measure_biUnion_finset_le _ _
      _ = ∑ q ∈ Qbad, ENNReal.ofReal (μ.real (cube j q)) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ ≤ ∑ _q ∈ Qbad, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (N + δ))) :=
          Finset.sum_le_sum fun q hq ↦ ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hq).2.le
      _ = (Qbad.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (N + δ))) := by simp
      _ ≤ (Q.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (N + δ))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) zero_le
      _ = ENNReal.ofReal ((Q.card : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * (N + δ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * N) * (2 : ℝ) ^ (-(j : ℝ) * (N + δ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hQcard (by positivity))
      _ = ENNReal.ofReal (C * ((2 : ℝ) ^ (-δ)) ^ j) := by
          congr 1
          rw [mul_assoc, ← Real.rpow_add (by positivity), ← two_rpow_neg_mul_eq_pow]
          congr 2
          ring
  have hsum : Summable fun j : ℕ ↦ C * ((2 : ℝ) ^ (-δ)) ^ j :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left C
  have htsum : ∑' j : ℕ, μ (Bad j) ≠ ⊤ := by
    have hle : ∑' j : ℕ, μ (Bad j) ≤ ENNReal.ofReal (∑' j : ℕ, C * ((2 : ℝ) ^ (-δ)) ^ j) := by
      calc ∑' j : ℕ, μ (Bad j)
          ≤ ∑' j : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ (-δ)) ^ j) := ENNReal.tsum_le_tsum hBad_le
        _ = ENNReal.ofReal (∑' j : ℕ, C * ((2 : ℝ) ^ (-δ)) ^ j) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact (ae_eventually_notMem htsum).mono fun y hy ↦ hy.mono fun j hj ↦ not_lt.mp hj

private lemma ae_eventually_ball_lower_E {m : ℕ} {K : Set (E m)} (hK : IsCompact K)
    {ν : Measure (E m)} [IsFiniteMeasure ν] (hνK : ν Kᶜ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂ν, ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ)) ≤ ν.real (Metric.closedBall x ((2 : ℝ)⁻¹ ^ j)) := by
  let ecell : ℕ → E m → (Fin m → ℤ) := fun j x a ↦ ⌊(2 : ℝ) ^ (j + m) * x a⌋
  let ecube : ℕ → (Fin m → ℤ) → Set (E m) := fun j q ↦ {x | ecell j x = q}
  have hecube_sub : ∀ j : ℕ, ∀ x : E m, ecube j (ecell j x) ⊆ Metric.closedBall x ((2 : ℝ)⁻¹ ^ j) := by
    intro j x x' hx'
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hcoord : ∀ a : Fin m, |(x' - x) a| ≤ (2 : ℝ)⁻¹ ^ (j + m) := fun a ↦
      abs_sub_le_inv_two_pow_of_floor_eq (congr_fun hx' a)
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hinv : (2 : ℝ)⁻¹ ^ (j + m) = (2 : ℝ)⁻¹ ^ j * ((2 : ℝ) ^ m)⁻¹ := by
      rw [pow_add, ← inv_pow (2 : ℝ) m]
    calc ‖x' - x‖ ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ (j + m) := norm_le_dim_mul (x' - x) (by positivity) hcoord
      _ = ((m : ℝ) * ((2 : ℝ) ^ m)⁻¹) * (2 : ℝ)⁻¹ ^ j := by rw [hinv]; ring
      _ ≤ 1 * (2 : ℝ)⁻¹ ^ j := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [mul_inv_le_iff₀ (by positivity), one_mul]
          exact hm_le
      _ = (2 : ℝ)⁻¹ ^ j := one_mul _
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E m)
  set R₀ : ℝ := max R 0
  have hR₀0 : 0 ≤ R₀ := le_max_right R 0
  set C : ℝ := ((2 * R₀ + 5) * (2 : ℝ) ^ m) ^ m
  have hC0 : 0 ≤ C := by positivity
  let Bad : ℕ → Set (E m) := fun j ↦ {x | ν.real (ecube j (ecell j x)) < (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ))}
  have hBad_le : ∀ j : ℕ, ν (Bad j) ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (-δ)) ^ j) := by
    intro j
    let M : ℕ := ⌈(2 : ℝ) ^ (j + m) * R₀⌉₊ + 1
    let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    let Q : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦ I
    have hQcov : ∀ x ∈ K, ecell j x ∈ Q := by
      intro x hx
      have hxn : ‖x‖ ≤ R₀ := by
        have hmem := hR hx
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_left R 0)
      rw [Fintype.mem_piFinset]
      intro a
      have ha : |(2 : ℝ) ^ (j + m) * x a| ≤ (2 : ℝ) ^ (j + m) * R₀ := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + m))]
        exact mul_le_mul_of_nonneg_left ((abs_coord_le_norm x a).trans hxn) (by positivity)
      simpa [ecell, I, M] using floor_mem_Icc_of_abs_le (by positivity) ha
    have hQcard : (Q.card : ℝ) ≤ C * (2 : ℝ) ^ ((j : ℝ) * (m : ℝ)) := by
      have hIcard : I.card = 2 * M + 1 := by
        have hsub : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by omega
        rw [show I = Finset.Icc (-(M : ℤ)) (M : ℤ) from rfl, Int.card_Icc, hsub, Int.toNat_natCast]
      have hQc : Q.card = I.card ^ m := by simp [Q, Fintype.card_piFinset]
      have hI_le : (I.card : ℝ) ≤ ((2 * R₀ + 5) * (2 : ℝ) ^ m) * (2 : ℝ) ^ j := by
        have hceil : (⌈(2 : ℝ) ^ (j + m) * R₀⌉₊ : ℝ) < (2 : ℝ) ^ (j + m) * R₀ + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (j + m) := one_le_pow₀ (by norm_num)
        rw [hIcard]
        push_cast [M]
        rw [pow_add] at hceil h1_le ⊢
        nlinarith
      have hpow : ((2 : ℝ) ^ j) ^ m = (2 : ℝ) ^ ((j : ℝ) * (m : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      rw [hQc, Nat.cast_pow]
      calc (I.card : ℝ) ^ m
          ≤ (((2 * R₀ + 5) * (2 : ℝ) ^ m) * (2 : ℝ) ^ j) ^ m :=
            pow_le_pow_left₀ (by positivity) hI_le _
        _ = C * ((2 : ℝ) ^ j) ^ m := mul_pow _ _ _
        _ = C * (2 : ℝ) ^ ((j : ℝ) * (m : ℝ)) := by rw [hpow]
    let Qbad := Q.filter fun q ↦ ν.real (ecube j q) < (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ))
    have hsub : Bad j ⊆ Kᶜ ∪ ⋃ q ∈ Qbad, ecube j q := by
      intro x hx
      by_cases hxK : x ∈ K
      · right; exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hQcov x hxK, hx⟩) rfl
      · exact Or.inl hxK
    calc ν (Bad j)
        ≤ ν (Kᶜ ∪ ⋃ q ∈ Qbad, ecube j q) := measure_mono hsub
      _ ≤ ν Kᶜ + ν (⋃ q ∈ Qbad, ecube j q) := measure_union_le _ _
      _ = ν (⋃ q ∈ Qbad, ecube j q) := by rw [hνK, zero_add]
      _ ≤ ∑ q ∈ Qbad, ν (ecube j q) := measure_biUnion_finset_le _ _
      _ = ∑ q ∈ Qbad, ENNReal.ofReal (ν.real (ecube j q)) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
      _ ≤ ∑ _q ∈ Qbad, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ))) :=
          Finset.sum_le_sum fun q hq ↦ ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hq).2.le
      _ = (Qbad.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ))) := by simp
      _ ≤ (Q.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) zero_le
      _ = ENNReal.ofReal ((Q.card : ℝ) * (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * (m : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hQcard (by positivity))
      _ = ENNReal.ofReal (C * ((2 : ℝ) ^ (-δ)) ^ j) := by
          congr 1
          rw [mul_assoc, ← Real.rpow_add (by positivity), ← two_rpow_neg_mul_eq_pow]
          congr 2
          ring
  have hsum : Summable fun j : ℕ ↦ C * ((2 : ℝ) ^ (-δ)) ^ j :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left C
  have htsum : ∑' j : ℕ, ν (Bad j) ≠ ⊤ := by
    have hle : ∑' j : ℕ, ν (Bad j) ≤ ENNReal.ofReal (∑' j : ℕ, C * ((2 : ℝ) ^ (-δ)) ^ j) := by
      calc ∑' j : ℕ, ν (Bad j)
          ≤ ∑' j : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ (-δ)) ^ j) := ENNReal.tsum_le_tsum hBad_le
        _ = ENNReal.ofReal (∑' j : ℕ, C * ((2 : ℝ) ^ (-δ)) ^ j) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine (ae_eventually_notMem htsum).mono fun x hx ↦ hx.mono fun j hj ↦ ?_
  have hle : (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ)) ≤ ν.real (ecube j (ecell j x)) := not_lt.mp hj
  exact hle.trans (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (hecube_sub j x)))

private lemma ae_pos_cube_measure {k m : ℕ} (τ : Measure (Z k m)) [IsFiniteMeasure τ] :
    ∀ᵐ y ∂τ, ∀ j : ℕ, 0 < τ.real (cube j (cell j y)) := by
  refine ae_all_iff.mpr fun j ↦ ?_
  have hsub : {y : Z k m | ¬ 0 < τ.real (cube j (cell j y))} ⊆
      ⋃ q : {q : (Fin k → ℤ) × (Fin m → ℤ) // τ (cube j q) = 0}, cube j q.1 := by
    intro y hy
    have h0 : τ.real (cube j (cell j y)) = 0 :=
      le_antisymm (not_lt.mp hy) ENNReal.toReal_nonneg
    have hm0 : τ (cube j (cell j y)) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
      · exact h
      · exact absurd h (measure_ne_top τ _)
    exact Set.mem_iUnion.mpr ⟨⟨cell j y, hm0⟩, rfl⟩
  exact measure_mono_null hsub (measure_iUnion_null fun q ↦ q.2)

/-! ### Step 6: Pointwise pairing bound via Markov and Borel--Cantelli -/

private lemma ae_pointwise_pairing {l m : ℕ} {K : Set (Z l m)} (hK : IsCompact K)
    (B : Mat l m) {μ τ : Measure (Z l m)} [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (hμK : μ Kᶜ = 0) (hτK : τ Kᶜ = 0)
    {C_pair e₀ δ : ℝ} (hδ : 0 < δ)
    (hJ : ∀ r : ℕ, J ((2 : ℝ)⁻¹ ^ r) (μ.map (PA B)) (τ.map (PA B)) ≤
      C_pair * (2 : ℝ) ^ (-(r : ℝ) * e₀)) :
    ∀ᵐ y ∂τ, ∀ᶠ j : ℕ in atTop,
      (μ.real (cube j (cell j y)) / τ.real (cube j (cell j y))) *
        (τ.map (PA B)).real (Metric.closedBall (PA B y) ((2 : ℝ)⁻¹ ^ j)) ≤
      (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + e₀ - δ / 2)) := by
  let ν : Measure (E m) := τ.map (PA B)
  haveI : IsFiniteMeasure ν := ⟨by
    rw [show ν = τ.map (PA B) from rfl, Measure.map_apply (continuous_PA B).measurable .univ]
    exact measure_lt_top τ _⟩
  let q_fun : ℕ → Z l m → ℝ := fun j y ↦ ν.real (Metric.closedBall (PA B y) ((2 : ℝ)⁻¹ ^ j))
  let f_fun : ℕ → Z l m → ℝ := fun j y ↦
    (μ.real (cube j (cell j y)) / τ.real (cube j (cell j y))) * q_fun j y
  let G_fun : ℕ → Z l m → ℝ := fun r z ↦
    ∫ x, Real.exp (-‖PA B z - x‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ r) ^ 2)) ∂ν
  obtain ⟨L_B, hLB0, hLB⟩ := exists_lipschitz_PA B
  set K_B : ℝ := L_B * ((l : ℝ) + m)
  let c_B : ℕ := ⌈1 + K_B⌉₊
  have hcB_le : 1 + K_B ≤ (2 : ℝ) ^ c_B :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := c_B)).le)
  obtain ⟨_, _, hQ_all⟩ := exists_finset_cubes_Z hK
  set C_tot : ℝ := Real.exp (1 / 2) * max C_pair 0 * (2 : ℝ) ^ ((c_B : ℝ) * ((m : ℝ) + e₀))
  have hCtot0 : 0 ≤ C_tot := by positivity
  have hmeas_q : ∀ j : ℕ, Measurable (q_fun j) := fun j ↦
    (measurable_measure_closedBall ν ((2 : ℝ)⁻¹ ^ j)).ennreal_toReal.comp (continuous_PA B).measurable
  have hmeas_f : ∀ j : ℕ, Measurable (f_fun j) := fun j ↦ by
    have hm1 : Measurable fun y : Z l m ↦ μ.real (cube j (cell j y)) :=
      (measurable_of_countable (f := fun q ↦ μ.real (cube j q))).comp (measurable_cell j)
    have hm2 : Measurable fun y : Z l m ↦ τ.real (cube j (cell j y)) :=
      (measurable_of_countable (f := fun q ↦ τ.real (cube j q))).comp (measurable_cell j)
    exact (hm1.div hm2).mul (hmeas_q j)
  have hint_q : ∀ j : ℕ, Integrable (q_fun j) τ := fun j ↦ by
    refine (integrable_const (ν.real Set.univ)).mono' (hmeas_q j).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [q_fun]
    rw [Measure.real_def, Measure.real_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (subset_univ _))
  have hint_G : ∀ r : ℕ, Integrable (G_fun r) μ := fun r ↦ by
    have hsm : StronglyMeasurable (G_fun r) :=
      (stronglyMeasurable_gauss_outer ν ((2 : ℝ)⁻¹ ^ r)).comp_measurable (continuous_PA B).measurable
    refine (integrable_const (ν.real Set.univ)).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    exact gauss_outer_le ν ((2 : ℝ)⁻¹ ^ r) (PA B z)
  have hint_f_and_bound : ∀ k : ℕ,
      Integrable (f_fun (k + c_B)) τ ∧
        ∫ y, f_fun (k + c_B) y ∂τ ≤ C_tot * (2 : ℝ) ^ (-((k + c_B : ℕ) : ℝ) * ((m : ℝ) + e₀)) := by
    intro k
    set j : ℕ := k + c_B
    have hrad : (1 + K_B) * (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ k := by
      have hpow : (2 : ℝ) ^ c_B * (2 : ℝ)⁻¹ ^ j = (2 : ℝ)⁻¹ ^ k := by
        change (2 : ℝ) ^ c_B * (2 : ℝ)⁻¹ ^ (k + c_B) = (2 : ℝ)⁻¹ ^ k
        rw [pow_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ c_B), mul_assoc,
          ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
      calc (1 + K_B) * (2 : ℝ)⁻¹ ^ j
          ≤ (2 : ℝ) ^ c_B * (2 : ℝ)⁻¹ ^ j := mul_le_mul_of_nonneg_right hcB_le (by positivity)
        _ = (2 : ℝ)⁻¹ ^ k := hpow
    have hpt : ∀ q, ∀ y ∈ cube j q, ∀ z ∈ cube j q, q_fun j y ≤ Real.exp (1 / 2) * G_fun k z := by
      intro q y hy z hz
      have hcell : cell j y = cell j z := hy.trans hz.symm
      have hdist_PA : ‖PA B y - PA B z‖ ≤ K_B * (2 : ℝ)⁻¹ ^ j := by
        calc ‖PA B y - PA B z‖ ≤ L_B * ‖y - z‖ := hLB y z
          _ ≤ L_B * (((l : ℝ) + m) * (2 : ℝ)⁻¹ ^ j) :=
              mul_le_mul_of_nonneg_left (norm_sub_le_of_cell_eq hcell) hLB0.le
          _ = K_B * (2 : ℝ)⁻¹ ^ j := by dsimp only [K_B]; ring
      have hball_sub : Metric.closedBall (PA B y) ((2 : ℝ)⁻¹ ^ j) ⊆
          Metric.closedBall (PA B z) ((2 : ℝ)⁻¹ ^ k) := by
        intro x hx
        rw [Metric.mem_closedBall] at hx ⊢
        calc dist x (PA B z) ≤ dist x (PA B y) + dist (PA B y) (PA B z) := dist_triangle _ _ _
          _ = dist x (PA B y) + ‖PA B y - PA B z‖ := by rw [dist_eq_norm (PA B y)]
          _ ≤ (2 : ℝ)⁻¹ ^ j + K_B * (2 : ℝ)⁻¹ ^ j := add_le_add hx hdist_PA
          _ = (1 + K_B) * (2 : ℝ)⁻¹ ^ j := by ring
          _ ≤ (2 : ℝ)⁻¹ ^ k := hrad
      set S : Set (E m) := Metric.closedBall (PA B z) ((2 : ℝ)⁻¹ ^ k)
      have hS_le : Real.exp (-1 / 2) * ν.real S ≤ G_fun k z := by
        calc Real.exp (-1 / 2) * ν.real S
            = ∫ _ in S, Real.exp (-1 / 2) ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in S, Real.exp (-‖PA B z - x‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ k) ^ 2)) ∂ν := by
              refine setIntegral_mono_on (integrable_const _).integrableOn
                (integrable_gauss_inner ν ((2 : ℝ)⁻¹ ^ k) (PA B z)).integrableOn
                Metric.isClosed_closedBall.measurableSet fun x hx ↦ ?_
              apply Real.exp_le_exp.mpr
              rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
              have hsq : ‖PA B z - x‖ ^ 2 ≤ ((2 : ℝ)⁻¹ ^ k) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hx 2
              have ht0 : (0 : ℝ) < ((2 : ℝ)⁻¹ ^ k) ^ 2 := by positivity
              have heq : -((2 : ℝ)⁻¹ ^ k) ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ k) ^ 2) = -1 / 2 := by
                field_simp
              rw [← heq]
              exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
          _ ≤ G_fun k z :=
              setIntegral_le_integral (integrable_gauss_inner ν ((2 : ℝ)⁻¹ ^ k) (PA B z))
                (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      have hνS_le : ν.real S ≤ Real.exp (1 / 2) * G_fun k z := by
        have hmul := mul_le_mul_of_nonneg_left hS_le (Real.exp_nonneg (1 / 2))
        have hcan : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        linarith [show Real.exp (1 / 2) * (Real.exp (-1 / 2) * ν.real S) = ν.real S by
          rw [← mul_assoc, hcan, one_mul]]
      exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hball_sub)).trans hνS_le
    have hcube_int : ∀ q, IntegrableOn (f_fun j) (cube j q) τ := fun q ↦ by
      have hbase : IntegrableOn
          (fun y ↦ (μ.real (cube j q) / τ.real (cube j q)) * q_fun j y) (cube j q) τ :=
        ((hint_q j).const_mul _).integrableOn
      refine hbase.congr ((ae_restrict_mem (measurableSet_cube j q)).mono fun y hy ↦ ?_)
      simp [f_fun, show cell j y = q from hy]
    have hcube_le : ∀ q,
        ∫ y in cube j q, f_fun j y ∂τ ≤ Real.exp (1 / 2) * ∫ z in cube j q, G_fun k z ∂μ := by
      intro q
      have hcongr : ∫ y in cube j q, f_fun j y ∂τ =
          (μ.real (cube j q) / τ.real (cube j q)) * ∫ y in cube j q, q_fun j y ∂τ := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun (measurableSet_cube j q) fun y hy ↦ by
          simp [f_fun, show cell j y = q from hy]
      rw [hcongr]
      by_cases hτq : τ.real (cube j q) = 0
      · rw [hτq, div_zero, zero_mul]
        exact mul_nonneg (Real.exp_nonneg _) (setIntegral_nonneg (measurableSet_cube j q) fun z _ ↦
          integral_nonneg fun _ ↦ Real.exp_nonneg _)
      · have hτq_pos : 0 < τ.real (cube j q) := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hτq)
        have havg_le : ∀ z ∈ cube j q,
            (∫ y in cube j q, q_fun j y ∂τ) / τ.real (cube j q) ≤ Real.exp (1 / 2) * G_fun k z := by
          intro z hz
          rw [div_le_iff₀ hτq_pos]
          calc ∫ y in cube j q, q_fun j y ∂τ
              ≤ ∫ _ in cube j q, (Real.exp (1 / 2) * G_fun k z) ∂τ :=
                setIntegral_mono_on (hint_q j).integrableOn (integrable_const _).integrableOn
                  (measurableSet_cube j q) (fun y hy ↦ hpt q y hy z hz)
            _ = Real.exp (1 / 2) * G_fun k z * τ.real (cube j q) := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
        calc (μ.real (cube j q) / τ.real (cube j q)) * ∫ y in cube j q, q_fun j y ∂τ
            = μ.real (cube j q) * ((∫ y in cube j q, q_fun j y ∂τ) / τ.real (cube j q)) := by ring
          _ = ∫ _ in cube j q, ((∫ y in cube j q, q_fun j y ∂τ) / τ.real (cube j q)) ∂μ := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ z in cube j q, (Real.exp (1 / 2) * G_fun k z) ∂μ :=
              setIntegral_mono_on (integrable_const _).integrableOn
                ((hint_G k).const_mul _).integrableOn (measurableSet_cube j q) havg_le
          _ = Real.exp (1 / 2) * ∫ z in cube j q, G_fun k z ∂μ := integral_const_mul _ _
    obtain ⟨Q, hQcov, _⟩ := hQ_all j
    let U : Set (Z l m) := ⋃ q ∈ Q, cube j q
    have hKU : K ⊆ U := fun y hy ↦ Set.mem_biUnion (hQcov y hy) rfl
    have hτU : τ.restrict U = τ :=
      Measure.restrict_eq_self_of_ae_mem (measure_mono_null (Set.compl_subset_compl.mpr hKU) hτK)
    have hμU : μ.restrict U = μ :=
      Measure.restrict_eq_self_of_ae_mem (measure_mono_null (Set.compl_subset_compl.mpr hKU) hμK)
    have hdisj :
        Set.Pairwise (Q : Set ((Fin l → ℤ) × (Fin m → ℤ))) (Function.onFun Disjoint (cube j)) := by
      intro q₁ _ q₂ _ hne
      exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
        hne ((show cell j z = q₁ from hz₁).symm.trans (show cell j z = q₂ from hz₂))
    have hint_fU : IntegrableOn (f_fun j) U τ :=
      integrableOn_finset_iUnion.mpr fun q _ ↦ hcube_int q
    have hint_fj : Integrable (f_fun j) τ := by
      simpa [IntegrableOn, hτU] using hint_fU
    refine ⟨hint_fj, ?_⟩
    have hG_gE : ∫ z, G_fun k z ∂μ = gE ((2 : ℝ)⁻¹ ^ k) (μ.map (PA B)) ν := by
      rw [gE, integral_map (continuous_PA B).aemeasurable
        (stronglyMeasurable_gauss_outer ν ((2 : ℝ)⁻¹ ^ k)).aestronglyMeasurable]
    have hgE_J : gE ((2 : ℝ)⁻¹ ^ k) (μ.map (PA B)) ν =
        ((2 : ℝ)⁻¹ ^ k) ^ (m : ℝ) * J ((2 : ℝ)⁻¹ ^ k) (μ.map (PA B)) ν := by
      rw [J, ← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
    calc ∫ y, f_fun j y ∂τ
        = ∫ y in U, f_fun j y ∂τ := by rw [hτU]
      _ = ∑ q ∈ Q, ∫ y in cube j q, f_fun j y ∂τ :=
          integral_biUnion_finset Q (fun q _ ↦ measurableSet_cube j q) hdisj (fun q _ ↦ hcube_int q)
      _ ≤ ∑ q ∈ Q, (Real.exp (1 / 2) * ∫ z in cube j q, G_fun k z ∂μ) :=
          Finset.sum_le_sum fun q _ ↦ hcube_le q
      _ = Real.exp (1 / 2) * ∑ q ∈ Q, ∫ z in cube j q, G_fun k z ∂μ := (Finset.mul_sum _ _ _).symm
      _ = Real.exp (1 / 2) * ∫ z in U, G_fun k z ∂μ := by
          congr 1
          exact (integral_biUnion_finset Q (fun q _ ↦ measurableSet_cube j q) hdisj
            (fun q _ ↦ (hint_G k).integrableOn)).symm
      _ = Real.exp (1 / 2) * ∫ z, G_fun k z ∂μ := by rw [hμU]
      _ = Real.exp (1 / 2) * (((2 : ℝ)⁻¹ ^ k) ^ (m : ℝ) * J ((2 : ℝ)⁻¹ ^ k) (μ.map (PA B)) ν) := by
          rw [hG_gE, hgE_J]
      _ ≤ Real.exp (1 / 2) *
            ((2 : ℝ) ^ (-(k : ℝ) * (m : ℝ)) * (max C_pair 0 * (2 : ℝ) ^ (-(k : ℝ) * e₀))) := by
          rw [inv_two_pow_rpow]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (Real.exp_nonneg _)
          exact (hJ k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ = C_tot * (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + e₀)) := by
          dsimp only [C_tot, j]
          have h1 : (2 : ℝ) ^ (-(k : ℝ) * (m : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * e₀) =
              (2 : ℝ) ^ ((c_B : ℝ) * ((m : ℝ) + e₀)) *
                (2 : ℝ) ^ (-((k + c_B : ℕ) : ℝ) * ((m : ℝ) + e₀)) := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
            congr 1; push_cast; ring
          calc Real.exp (1 / 2) * ((2 : ℝ) ^ (-(k : ℝ) * (m : ℝ)) *
                (max C_pair 0 * (2 : ℝ) ^ (-(k : ℝ) * e₀)))
              = Real.exp (1 / 2) * max C_pair 0 *
                  ((2 : ℝ) ^ (-(k : ℝ) * (m : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) * e₀)) := by ring
            _ = Real.exp (1 / 2) * max C_pair 0 *
                  ((2 : ℝ) ^ ((c_B : ℝ) * ((m : ℝ) + e₀)) *
                    (2 : ℝ) ^ (-((k + c_B : ℕ) : ℝ) * ((m : ℝ) + e₀))) := by rw [h1]
            _ = Real.exp (1 / 2) * max C_pair 0 * (2 : ℝ) ^ ((c_B : ℝ) * ((m : ℝ) + e₀)) *
                  (2 : ℝ) ^ (-((k + c_B : ℕ) : ℝ) * ((m : ℝ) + e₀)) := by ring
  let Bad : ℕ → Set (Z l m) := fun k ↦
    {y | (2 : ℝ) ^ (-((k + c_B : ℕ) : ℝ) * ((m : ℝ) + e₀ - δ / 2)) < f_fun (k + c_B) y}
  have hBad_le : ∀ k : ℕ, τ (Bad k) ≤ ENNReal.ofReal (C_tot * ((2 : ℝ) ^ (-(δ / 2))) ^ k) := by
    intro k
    set j : ℕ := k + c_B
    set ε : ℝ := (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + e₀ - δ / 2))
    have hε0 : 0 < ε := by positivity
    have hBm : MeasurableSet (Bad k) := measurableSet_Ioi.preimage (hmeas_f j)
    have hf0 : ∀ y, 0 ≤ f_fun j y := fun y ↦
      mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    have hmarkov : ε * τ.real (Bad k) ≤ C_tot * (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + e₀)) := by
      calc ε * τ.real (Bad k)
          = ∫ _ in Bad k, ε ∂τ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Bad k, f_fun j y ∂τ :=
            setIntegral_mono_on (integrable_const ε).integrableOn
              (hint_f_and_bound k).1.integrableOn hBm (fun y hy ↦ le_of_lt hy)
        _ ≤ ∫ y, f_fun j y ∂τ :=
            setIntegral_le_integral (hint_f_and_bound k).1 (Eventually.of_forall hf0)
        _ ≤ C_tot * (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + e₀)) := (hint_f_and_bound k).2
    have hreal : τ.real (Bad k) ≤ C_tot * ((2 : ℝ) ^ (-(δ / 2))) ^ k := by
      have hdiv : τ.real (Bad k) ≤ C_tot * (2 : ℝ) ^ (-(j : ℝ) * (δ / 2)) := by
        refine le_of_mul_le_mul_right ?_ hε0
        calc τ.real (Bad k) * ε = ε * τ.real (Bad k) := mul_comm _ _
          _ ≤ C_tot * (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + e₀)) := hmarkov
          _ = C_tot * (2 : ℝ) ^ (-(j : ℝ) * (δ / 2)) * ε := by
              have hexp : (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + e₀)) =
                  (2 : ℝ) ^ (-(j : ℝ) * (δ / 2)) * ε := by
                dsimp only [ε]
                rw [← Real.rpow_add (by positivity)]
                congr 1; ring
              rw [hexp, ← mul_assoc]
      have hpow_le : (2 : ℝ) ^ (-(j : ℝ) * (δ / 2)) ≤ ((2 : ℝ) ^ (-(δ / 2))) ^ k := by
        rw [← two_rpow_neg_mul_eq_pow]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have hkj : (k : ℝ) ≤ (j : ℝ) := by dsimp only [j]; exact_mod_cast Nat.le_add_right k c_B
        nlinarith
      exact hdiv.trans (mul_le_mul_of_nonneg_left hpow_le hCtot0)
    rw [← ENNReal.ofReal_toReal (measure_ne_top τ (Bad k))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsum : Summable fun k : ℕ ↦ C_tot * ((2 : ℝ) ^ (-(δ / 2))) ^ k :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left C_tot
  have htsum : ∑' k : ℕ, τ (Bad k) ≠ ⊤ := by
    have hle : ∑' k : ℕ, τ (Bad k) ≤
        ENNReal.ofReal (∑' k : ℕ, C_tot * ((2 : ℝ) ^ (-(δ / 2))) ^ k) := by
      calc ∑' k : ℕ, τ (Bad k)
          ≤ ∑' k : ℕ, ENNReal.ofReal (C_tot * ((2 : ℝ) ^ (-(δ / 2))) ^ k) :=
            ENNReal.tsum_le_tsum hBad_le
        _ = ENNReal.ofReal (∑' k : ℕ, C_tot * ((2 : ℝ) ^ (-(δ / 2))) ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine (ae_eventually_notMem htsum).mono fun y hy ↦ ?_
  rw [Filter.eventually_atTop] at hy ⊢
  obtain ⟨K₀, hK₀⟩ := hy
  refine ⟨K₀ + c_B, fun j hj ↦ ?_⟩
  have hnot : ¬ (2 : ℝ) ^ (-((j - c_B + c_B : ℕ) : ℝ) * ((m : ℝ) + e₀ - δ / 2)) <
      f_fun (j - c_B + c_B) y := hK₀ (j - c_B) (by omega)
  have hsub : j - c_B + c_B = j := by omega
  rw [hsub, not_lt] at hnot
  exact hnot

/-! ### Step 8 and Step 9: Line tube containment and Fubini/Tonelli swap -/

private lemma preimage_cube_subset_lineTube (w : E l) (v : E m) (z : Z (l + 1) m) (j : ℕ) :
    quot w v ⁻¹' cube j (cell j (quot w v z)) ⊆
      lineTube w v z (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j) := by
  intro z' hz'
  show ‖quot w v (z' - z)‖ ≤ ((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j
  rw [quot_sub]
  exact (norm_sub_le_of_cell_eq hz').trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private lemma restrict_apply_le_of_measurable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) {t : Set α} (ht : MeasurableSet t) : μ.restrict s t ≤ μ t := by
  rw [Measure.restrict_apply ht]
  exact measure_mono Set.inter_subset_left

private lemma ae_swap_joinA {l m : ℕ}
    (S : Set (Mat (l + 1) m × E l)) (hS : MeasurableSet S)
    (h : ∀ᵐ w ∂(volume.restrict (wbox l)), ∀ᵐ v : E m, ∀ᵐ B : Mat l m, (joinA w v B, w) ∈ S) :
    ∀ᵐ A : Mat (l + 1) m, ∀ᵐ w ∂(volume.restrict (wbox l)), (A, w) ∈ S := by
  set μw : Measure (E l) := volume.restrict (wbox l)
  haveI : IsFiniteMeasure μw := ⟨by
    dsimp only [μw]
    rw [Measure.restrict_apply .univ, Set.univ_inter]
    exact volume_wbox_lt_top l⟩
  let g : Mat (l + 1) m × E l → ℝ≥0∞ := Sᶜ.indicator 1
  have hg : Measurable g := measurable_const.indicator hS.compl
  have hw0 : ∀ᵐ w ∂μw, ∫⁻ A : Mat (l + 1) m, g (A, w) = 0 := by
    refine h.mono fun w hw ↦ ?_
    have hgw : Measurable fun A : Mat (l + 1) m ↦ g (A, w) :=
      hg.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Mat (l + 1) m ↦ w))
    rw [← lintegral_joinA w (fun A ↦ g (A, w)) hgw]
    have hv0 : ∀ᵐ v : E m, ∫⁻ B : Mat l m, g (joinA w v B, w) = 0 := by
      refine hw.mono fun v hv ↦ ?_
      have hB0 : (fun B : Mat l m ↦ g (joinA w v B, w)) =ᵐ[volume] fun _ ↦ 0 :=
        hv.mono fun B hB ↦
          Set.indicator_of_notMem (show (joinA w v B, w) ∉ Sᶜ from not_not.mpr hB) 1
      rw [lintegral_congr_ae hB0, lintegral_zero]
    rw [lintegral_congr_ae hv0, lintegral_zero]
  have htot0 : ∫⁻ w, (∫⁻ A : Mat (l + 1) m, g (A, w)) ∂μw = 0 := by
    rw [lintegral_congr_ae hw0, lintegral_zero]
  have hswap : ∫⁻ A : Mat (l + 1) m, (∫⁻ w, g (A, w) ∂μw) = 0 := by
    rw [← htot0]
    exact (lintegral_lintegral_swap (f := fun w A ↦ g (A, w))
      (hg.comp measurable_swap).aemeasurable).symm
  have hsec : ∀ A : Mat (l + 1) m, ∫⁻ w, g (A, w) ∂μw = μw (Prod.mk A ⁻¹' Sᶜ) := by
    intro A
    have heq : (fun w : E l ↦ g (A, w)) = (Prod.mk A ⁻¹' Sᶜ).indicator 1 := by
      ext w
      dsimp only [g]
      by_cases hw : (A, w) ∈ S <;> simp [Set.indicator, hw]
    rw [heq]
    exact lintegral_indicator_one
      (hS.compl.preimage ((measurable_const : Measurable fun _ : E l ↦ A).prodMk measurable_id))
  have hmeasA : Measurable fun A : Mat (l + 1) m ↦ μw (Prod.mk A ⁻¹' Sᶜ) := by
    simpa [ProbabilityTheory.Kernel.const_apply] using
      measurable_kernel_prod_apply (ProbabilityTheory.Kernel.const (Mat (l + 1) m) μw)
        (fun _ ↦ measure_ne_top μw Set.univ) hS.compl
  have hA0 : ∫⁻ A : Mat (l + 1) m, μw (Prod.mk A ⁻¹' Sᶜ) = 0 := by
    rw [← hswap]
    exact lintegral_congr fun A ↦ (hsec A).symm
  exact ((lintegral_eq_zero_iff hmeasA).mp hA0).mono fun A hA ↦ ae_iff.mpr hA

/-- (8.3): for almost every triple the tube about the line carries a large part of the test. -/
theorem upper_line (hl : 2 ≤ l) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 100)
    {K : Set (Z (l + 1) m)} (hK : IsCompact K) {s C C' : ℝ}
    (hs : (m : ℝ) + ((l : ℝ) + 1) / 2 - δ ≤ s)
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)} (hσ : TestFamily K s σ)
    (hμ : Frost (avg σ) ((m : ℝ) + l + 1 - δ) C)
    (hbase : ∀ A, ∀ p : E m, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ((σ A).map (PA A)) (Metric.closedBall p t) ≤ ENNReal.ofReal (C' * t ^ ((m : ℝ) - 7 * δ))) :
    ∀ᵐ A : Mat (l + 1) m, ∀ᵐ w ∂(volume.restrict (wbox l)), ∀ᵐ z ∂σ A, ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) ≤
        (σ A).real (lineTube w (slope A w) z (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j)) := by
  have hlR : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  -- Step 0: Lower s to s₀ = m + (l+1)/2 - δ
  set s₀ : ℝ := (m : ℝ) + ((l : ℝ) + 1) / 2 - δ
  set d : ℝ := (m : ℝ) + l + 1 - δ
  set p : ℝ := (l : ℝ) + m - 7 / 2 * δ
  set β : ℝ := (m : ℝ) - 7 * δ
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; linarith
  have hσ₀ : TestFamily K s₀ σ := testFamily_mono hσ hs₀_pos.le hs
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hp_gt_m : (m : ℝ) < p := by dsimp only [p]; linarith
  have hp_le : p ≤ (l : ℝ) + m := by dsimp only [p]; linarith
  have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
  have hβm : β ≤ (m : ℝ) := by dsimp only [β]; linarith
  -- Step 1: Apply high_projection
  have hcp : ∀ᵐ w ∂(volume.restrict (wbox l)), ∀ᵐ v : E m, ∀ᵐ y ∂quotM σ w v,
      ∀ᶠ j : ℕ in atTop,
        (quotM σ w v).real (Metric.closedBall y ((2 : ℝ)⁻¹ ^ j)) ≤ (2 : ℝ) ^ (-(j : ℝ) * p) := by
    exact high_projection (by omega) hm hK hδ hδ1 le_rfl (by linarith) hσ₀ hμ
      (by dsimp only [p]; linarith)
  -- Steps 1--8 for almost every (w, v, B)
  let E_good : Set ((Mat (l + 1) m × E l) × Z (l + 1) m) :=
    {q | ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) ≤
        (σ q.1.1).real (lineTube q.1.2 (slope q.1.1 q.1.2) q.2 (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j))}
  let S : Set (Mat (l + 1) m × E l) := {aw | ∀ᵐ z ∂σ aw.1, (aw, z) ∈ E_good}
  have hmain : ∀ᵐ w ∂(volume.restrict (wbox l)), ∀ᵐ v : E m, ∀ᵐ B : Mat l m,
      (joinA w v B, w) ∈ S := by
    refine hcp.mono fun w hw ↦ hw.mono fun v hρ ↦ ?_
    set ρ : Measure (Z l m) := quotM σ w v
    haveI : IsFiniteMeasure ρ := isFiniteMeasure_quotM hσ w v
    let K_W : Set (Z l m) := quot w v '' K
    have hKW : IsCompact K_W := hK.image (continuous_quot w v)
    let Y : ℕ → Set (Z l m) := goodSet ρ p
    let lam : ℕ → Measure (Z l m) := fun i ↦ ρ.restrict (Y i)
    have hcarrier_map : ∀ B : Mat l m,
        ∃ F', IsCompact F' ∧ F' ⊆ sing B K_W ∧ ((σ (joinA w v B)).map (quot w v)) F'ᶜ = 0 := by
      intro B
      obtain ⟨F, hFcomp, hFsing, hFnull⟩ := hσ.carrier (joinA w v B)
      refine ⟨quot w v '' F, hFcomp.image (continuous_quot w v), ?_, ?_⟩
      · rintro _ ⟨z, hzF, rfl⟩
        have hz := hFsing hzF
        refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
        rintro _ ⟨z', hz'K, rfl⟩ hPA
        rw [PA_quot, PA_quot] at hPA
        rw [hz.2 z' hz'K hPA]
      · rw [Measure.map_apply (continuous_quot w v).measurable
          (hFcomp.image (continuous_quot w v)).isClosed.measurableSet.compl]
        have hsub : quot w v ⁻¹' (quot w v '' F)ᶜ ⊆ Fᶜ := fun z hz hF ↦ hz ⟨z, hF, rfl⟩
        exact measure_mono_null hsub hFnull
    have hρ_KWc : ρ K_Wᶜ = 0 := by
      rw [show ρ = quotM σ w v from rfl, quotM_apply σ w v hKW.isClosed.measurableSet.compl]
      have h0 : ∀ B : Mat l m, ((σ (joinA w v B)).map (quot w v)) K_Wᶜ = 0 := by
        intro B
        obtain ⟨F', _, hF's, hF'0⟩ := hcarrier_map B
        have hF'K : F' ⊆ K_W := fun y hy ↦ (hF's hy).1
        exact measure_mono_null (Set.compl_subset_compl.mpr hF'K) hF'0
      simp [h0]
    haveI : ∀ i : ℕ, IsFiniteMeasure (lam i) := fun i ↦
      inferInstanceAs (IsFiniteMeasure (ρ.restrict (Y i)))
    have hlam_KWc : ∀ i : ℕ, lam i K_Wᶜ = 0 := fun i ↦
      le_antisymm ((restrict_apply_le_of_measurable ρ (Y i)
        hKW.isClosed.measurableSet.compl).trans hρ_KWc.le) zero_le
    -- Step 2: GoodSource for all i simultaneously
    have hgood_all : ∀ᵐ B : Mat l m, ∀ i : ℕ, GoodSource (l + m) (lam i) p B :=
      ae_all_iff.mpr fun i ↦
        ae_goodSource (by omega) hm hp_gt_m (frost_restrict_goodSet ρ hp_pos i) (l + m) (by omega)
    -- Step 4a: τ_B-a.e. y lies in ⋃ i, Y i
    have hUnion_ae : ∀ᵐ B : Mat l m, ∀ᵐ y ∂(σ (joinA w v B)).map (quot w v), y ∈ ⋃ i : ℕ, Y i :=
      ae_quotM_imp_ae_map σ w v (ae_mem_iUnion_goodSet hρ)
    -- Step 4b: Light cubes of lam i passed to τ_B.restrict (Y i)
    have hlight_all : ∀ᵐ B : Mat l m, ∀ i : ℕ,
        ∀ᵐ y ∂((σ (joinA w v B)).map (quot w v)).restrict (Y i), ∀ᶠ j : ℕ in atTop,
          (2 : ℝ) ^ (-(j : ℝ) * ((l : ℝ) + m + δ)) ≤ (lam i).real (cube j (cell j y)) := by
      refine ae_all_iff.mpr fun i ↦ ?_
      have hli : ∀ᵐ y ∂lam i, ∀ᶠ j : ℕ in atTop,
          (2 : ℝ) ^ (-(j : ℝ) * ((l : ℝ) + m + δ)) ≤ (lam i).real (cube j (cell j y)) :=
        ae_eventually_cube_lower hKW (hlam_KWc i) hδ
      have hρi : ∀ᵐ y ∂ρ, y ∈ Y i → ∀ᶠ j : ℕ in atTop,
          (2 : ℝ) ^ (-(j : ℝ) * ((l : ℝ) + m + δ)) ≤ (lam i).real (cube j (cell j y)) :=
        (ae_restrict_iff' (measurableSet_goodSet ρ p i)).mp hli
      exact (ae_quotM_imp_ae_map σ w v hρi).mono fun B hB ↦
        (ae_restrict_iff' (measurableSet_goodSet ρ p i)).mpr hB
    -- Combine for a.e. B
    refine (hgood_all.and (hUnion_ae.and hlight_all)).mono fun B ⟨hBgood, hBunion, hBlight⟩ ↦ ?_
    set A : Mat (l + 1) m := joinA w v B
    haveI : IsFiniteMeasure (σ A) := ⟨lt_of_le_of_lt (hσ.mass_le A) ENNReal.one_lt_top⟩
    set τ_B : Measure (Z l m) := (σ A).map (quot w v)
    haveI : IsFiniteMeasure τ_B := ⟨by
      rw [show τ_B = (σ A).map (quot w v) from rfl,
        Measure.map_apply (continuous_quot w v).measurable .univ]
      exact measure_lt_top (σ A) _⟩
    obtain ⟨F', hF'comp, hF'sing, hF'null⟩ := hcarrier_map B
    have hF'K : F' ⊆ K_W := fun y hy ↦ (hF'sing hy).1
    have hτB_base : τ_B.map (PA B) = (σ A).map (PA A) := by
      rw [show τ_B = (σ A).map (quot w v) from rfl,
        Measure.map_map (continuous_PA B).measurable (continuous_quot w v).measurable]
      congr 1
      funext z
      exact PA_quot w v B z
    -- Steps 5, 6, 7 for each i
    let P_target : Z l m → Prop := fun y ↦ ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) ≤ τ_B.real (cube j (cell j y))
    have hBi : ∀ i : ℕ, ∀ᵐ y ∂τ_B.restrict (Y i), P_target y := by
      intro i
      set τ' : Measure (Z l m) := τ_B.restrict (Y i)
      haveI : IsFiniteMeasure τ' := inferInstanceAs (IsFiniteMeasure (τ_B.restrict (Y i)))
      have hτ'_F'c : τ' F'ᶜ = 0 :=
        le_antisymm ((restrict_apply_le_of_measurable τ_B (Y i)
          hF'comp.isClosed.measurableSet.compl).trans hF'null.le) zero_le
      have hτ'_KWc : τ' K_Wᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr hF'K) hτ'_F'c
      have hτ'_univ1 : (τ'.map (PA B)) Set.univ ≤ 1 := by
        rw [Measure.map_apply (continuous_PA B).measurable .univ, Set.preimage_univ]
        calc τ' Set.univ ≤ τ_B Set.univ := restrict_apply_le_of_measurable τ_B (Y i) .univ
          _ = σ A Set.univ := by
              rw [show τ_B = (σ A).map (quot w v) from rfl,
                Measure.map_apply (continuous_quot w v).measurable .univ, Set.preimage_univ]
          _ ≤ 1 := hσ.mass_le A
      have hτ'_ball : ∀ q : E m, ∀ t : ℝ, 0 < t → t ≤ 1 →
          (τ'.map (PA B)) (Metric.closedBall q t) ≤ ENNReal.ofReal (C' * t ^ β) := by
        intro q t ht ht1
        calc (τ'.map (PA B)) (Metric.closedBall q t)
            = τ' (PA B ⁻¹' Metric.closedBall q t) :=
              Measure.map_apply (continuous_PA B).measurable Metric.isClosed_closedBall.measurableSet
          _ ≤ τ_B (PA B ⁻¹' Metric.closedBall q t) :=
              restrict_apply_le_of_measurable τ_B (Y i)
                (Metric.isClosed_closedBall.measurableSet.preimage (continuous_PA B).measurable)
          _ = (τ_B.map (PA B)) (Metric.closedBall q t) :=
              (Measure.map_apply (continuous_PA B).measurable Metric.isClosed_closedBall.measurableSet).symm
          _ = ((σ A).map (PA A)) (Metric.closedBall q t) := by rw [hτB_base]
          _ ≤ ENNReal.ofReal (C' * t ^ β) := hbase A q t ht ht1
      obtain ⟨Cβ, hCβ⟩ := gE_le_of_ball_bound hτ'_univ1 hβ0 hβm hτ'_ball
      -- Step 5: pairing_bound
      set e₀ : ℝ := (p + β - 2 * (m : ℝ)) / 2 - δ / 2
      obtain ⟨C_pair, hJ⟩ := pairing_bound (by omega) hm hKW (hlam_KWc i) hp_gt_m hp_le
        (frost_restrict_goodSet ρ hp_pos i) (le_refl (l + m)) (hBgood i) hF'comp hF'sing hτ'_F'c
        hβ0 hβm hCβ (by linarith : 0 < δ / 2)
      -- Step 6: pointwise pairing bound
      have ht_pair : ∀ᵐ y ∂τ', ∀ᶠ j : ℕ in atTop,
          ((lam i).real (cube j (cell j y)) / τ'.real (cube j (cell j y))) *
            (τ'.map (PA B)).real (Metric.closedBall (PA B y) ((2 : ℝ)⁻¹ ^ j)) ≤
          (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + e₀ - δ / 2)) :=
        ae_pointwise_pairing hKW B (hlam_KWc i) hτ'_KWc hδ hJ
      -- Step 7a: base light cells for τ'.map (PA B)
      haveI : IsFiniteMeasure (τ'.map (PA B)) := ⟨lt_of_le_of_lt hτ'_univ1 ENNReal.one_lt_top⟩
      have hbase_KWc : (τ'.map (PA B)) (PA B '' K_W)ᶜ = 0 := by
        rw [Measure.map_apply (continuous_PA B).measurable
          (hKW.image (continuous_PA B)).isClosed.measurableSet.compl]
        have hsub : PA B ⁻¹' (PA B '' K_W)ᶜ ⊆ K_Wᶜ := fun y hy hK_mem ↦ hy ⟨y, hK_mem, rfl⟩
        exact measure_mono_null hsub hτ'_KWc
      have ht_base : ∀ᵐ y ∂τ', ∀ᶠ j : ℕ in atTop,
          (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ)) ≤
            (τ'.map (PA B)).real (Metric.closedBall (PA B y) ((2 : ℝ)⁻¹ ^ j)) :=
        ae_map_of_ae (continuous_PA B).measurable
          (ae_eventually_ball_lower_E (hKW.image (continuous_PA B)) hbase_KWc hδ)
      -- Step 7b: positivity of τ'.real (cube j (cell j y))
      have ht_pos : ∀ᵐ y ∂τ', ∀ j : ℕ, 0 < τ'.real (cube j (cell j y)) :=
        ae_pos_cube_measure τ'
      -- Step 7c: combine the four a.e. bounds
      refine ((hBlight i).and (ht_base.and (ht_pair.and ht_pos))).mono
        fun y ⟨h1, h2, h3, hpos⟩ ↦ ?_
      refine (h1.and (h2.and h3)).mono fun j ⟨hj1, hj2, hj3⟩ ↦ ?_
      set a : ℝ := τ'.real (cube j (cell j y))
      set b : ℝ := (lam i).real (cube j (cell j y))
      set q : ℝ := (τ'.map (PA B)).real (Metric.closedBall (PA B y) ((2 : ℝ)⁻¹ ^ j))
      have ha : 0 < a := hpos j
      have hprod1 : (2 : ℝ) ^ (-(j : ℝ) * ((l : ℝ) + m + δ)) * (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ)) ≤
          b * q :=
        mul_le_mul hj1 hj2 (by positivity) ENNReal.toReal_nonneg
      have hprod2 : b * q ≤ (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + e₀ - δ / 2)) * a := by
        have hbq : b * q = (b / a * q) * a := by rw [mul_right_comm, div_mul_cancel₀ b ha.ne']
        rw [hbq]
        exact mul_le_mul_of_nonneg_right hj3 ha.le
      have hexp_le : (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) *
            (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + e₀ - δ / 2)) ≤
          (2 : ℝ) ^ (-(j : ℝ) * ((l : ℝ) + m + δ)) * (2 : ℝ) ^ (-(j : ℝ) * ((m : ℝ) + δ)) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have hcoef : ((l : ℝ) + m + δ) + ((m : ℝ) + δ) ≤
            (((l : ℝ) + 2 * m) / 2 + 10 * δ) + ((m : ℝ) + e₀ - δ / 2) := by
          dsimp only [e₀, p, β]
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have ha_ge : (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) ≤ a :=
        le_of_mul_le_mul_right
          ((hexp_le.trans (hprod1.trans hprod2)).trans_eq (mul_comm _ a)) (by positivity)
      exact ha_ge.trans (ENNReal.toReal_mono (measure_ne_top τ_B _)
        (restrict_apply_le_of_measurable τ_B (Y i) (measurableSet_cube j _)))
    -- Combine across all i : ℕ
    have hB_imp : ∀ᵐ y ∂τ_B, ∀ i : ℕ, y ∈ Y i → P_target y :=
      ae_all_iff.mpr fun i ↦ (ae_restrict_iff' (measurableSet_goodSet ρ p i)).mp (hBi i)
    have hB_target : ∀ᵐ y ∂τ_B, P_target y :=
      (hBunion.and hB_imp).mono fun y ⟨hyu, himp⟩ ↦
        let ⟨i, hyi⟩ := Set.mem_iUnion.mp hyu
        himp i hyi
    -- Step 8: Pull back along quot w v and compare cube with lineTube
    refine (ae_map_of_ae (continuous_quot w v).measurable hB_target).mono fun z hz ↦ ?_
    refine hz.mono fun j hj ↦ ?_
    change (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) ≤
      (σ A).real (lineTube w (slope A w) z (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j))
    rw [show slope A w = v from slope_joinA w v B]
    refine hj.trans ?_
    have hmap_eq : τ_B (cube j (cell j (quot w v z))) =
        σ A (quot w v ⁻¹' cube j (cell j (quot w v z))) :=
      Measure.map_apply (continuous_quot w v).measurable (measurableSet_cube j _)
    rw [Measure.real_def, Measure.real_def, hmap_eq]
    exact ENNReal.toReal_mono (measure_ne_top (σ A) _)
      (measure_mono (preimage_cube_subset_lineTube w v z j))
  -- Step 9: Measurability of E_good and S, then swap via lintegral_joinA and Tonelli
  have hE_good_m : MeasurableSet E_good := by
    have hmeas_tube : ∀ j : ℕ, Measurable fun q : (Mat (l + 1) m × E l) × Z (l + 1) m ↦
        (σ q.1.1).real
          (lineTube q.1.2 (slope q.1.1 q.1.2) q.2 (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j)) := by
      intro j
      let T : Set (((Mat (l + 1) m × E l) × Z (l + 1) m) × Z (l + 1) m) :=
        {r | ‖quot r.1.1.2 (slope r.1.1.1 r.1.1.2) (r.2 - r.1.2)‖ ≤
          ((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j}
      have hTm : MeasurableSet T := by
        have hmq : Measurable fun r : ((Mat (l + 1) m × E l) × Z (l + 1) m) × Z (l + 1) m ↦
            ‖quot r.1.1.2 (slope r.1.1.1 r.1.1.2) (r.2 - r.1.2)‖ := by
          have hsub : Measurable fun r : ((Mat (l + 1) m × E l) × Z (l + 1) m) × Z (l + 1) m ↦
              r.2 - r.1.2 := by
            have heq :
                (fun r : ((Mat (l + 1) m × E l) × Z (l + 1) m) × Z (l + 1) m ↦ r.2 - r.1.2) =
                fun r ↦ (r.2.1 - r.1.2.1, r.2.2 - r.1.2.2) := rfl
            rw [heq]
            exact ((measurable_fst.comp measurable_snd).sub
              (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
              ((measurable_snd.comp measurable_snd).sub
                (measurable_snd.comp (measurable_snd.comp measurable_fst)))
          have h1 : Measurable fun r : ((Mat (l + 1) m × E l) × Z (l + 1) m) × Z (l + 1) m ↦
              ((r.1.1.2, slope r.1.1.1 r.1.1.2), r.2 - r.1.2) :=
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
              (continuous_slope.measurable.comp (measurable_fst.comp measurable_fst))).prodMk hsub
          exact continuous_norm.measurable.comp (measurable_quot.comp h1)
        exact measurableSet_Iic.preimage hmq
      let κ₁ : ProbabilityTheory.Kernel ((Mat (l + 1) m × E l) × Z (l + 1) m) (Z (l + 1) m) :=
        σ.comap (fun q ↦ q.1.1) (measurable_fst.comp measurable_fst)
      have hfin₁ : ∀ q, κ₁ q Set.univ ≠ ⊤ := fun q ↦ by
        dsimp only [κ₁]
        rw [ProbabilityTheory.Kernel.comap_apply]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top (hσ.mass_le q.1.1)
      have hmk := measurable_kernel_prod_apply κ₁ hfin₁ hTm
      have hfun : (fun q : (Mat (l + 1) m × E l) × Z (l + 1) m ↦
          (σ q.1.1).real
            (lineTube q.1.2 (slope q.1.1 q.1.2) q.2 (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j))) =
          fun q ↦ (κ₁ q (Prod.mk q ⁻¹' T)).toReal := by
        ext q
        dsimp only [κ₁]
        rw [ProbabilityTheory.Kernel.comap_apply, Measure.real_def]
        rfl
      rw [hfun]
      exact hmk.ennreal_toReal
    have heq : E_good = ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j),
        {q : (Mat (l + 1) m × E l) × Z (l + 1) m |
          (2 : ℝ) ^ (-(j : ℝ) * (((l : ℝ) + 2 * m) / 2 + 10 * δ)) ≤
            (σ q.1.1).real
              (lineTube q.1.2 (slope q.1.1 q.1.2) q.2 (((l : ℝ) + m + 1) * (2 : ℝ)⁻¹ ^ j))} := by
      ext q; simp [E_good, Filter.eventually_atTop]
    rw [heq]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_Ici.preimage (hmeas_tube j)
  have hS_m : MeasurableSet S := by
    let κ₂ : ProbabilityTheory.Kernel (Mat (l + 1) m × E l) (Z (l + 1) m) :=
      σ.comap Prod.fst measurable_fst
    have hfin₂ : ∀ aw, κ₂ aw Set.univ ≠ ⊤ := fun aw ↦ by
      dsimp only [κ₂]
      rw [ProbabilityTheory.Kernel.comap_apply]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (hσ.mass_le aw.1)
    have hmk := measurable_kernel_prod_apply κ₂ hfin₂ hE_good_m.compl
    have heq : S = {aw : Mat (l + 1) m × E l | κ₂ aw (Prod.mk aw ⁻¹' E_goodᶜ) = 0} := by
      ext aw
      simp [S, κ₂, ProbabilityTheory.Kernel.comap_apply, ae_iff, Set.preimage]
    rw [heq]
    exact (measurableSet_singleton 0).preimage hmk
  exact ae_swap_joinA S hS_m hmain

end KPlane
