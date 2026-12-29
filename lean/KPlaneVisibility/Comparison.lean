-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Annulus

/-!
# Lower bounds for the pairing

One point of each projected pair is replaced by the points of its spatial cube.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-- The Gaussian weight as an extended nonnegative number. -/
private noncomputable def Ker (t : ℝ) (v : E m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-‖v‖ ^ 2 / (2 * t ^ 2)))

private lemma cmp_cells {X ι : Type*} [MeasurableSpace X] [Countable ι] (μ σ : Measure X)
    (c : X → ι) (hc : ∀ q, MeasurableSet {z | c z = q}) (κ : ℝ≥0∞)
    (h : ∀ q, κ * σ {z | c z = q} ≤ μ {z | c z = q}) (f g : X → ℝ≥0∞)
    (hfg : ∀ z z', c z = c z' → f z' ≤ g z) :
    κ * ∫⁻ z, f z ∂σ ≤ ∫⁻ z, g z ∂μ := by
  have hU : (⋃ q, {z | c z = q}) = (univ : Set X) := by
    ext z
    simp
  have hd : Pairwise (Function.onFun Disjoint fun q ↦ {z | c z = q}) := by
    intro p q hpq
    change Disjoint {z | c z = p} {z | c z = q}
    refine Set.disjoint_left.2 fun z hz hz' ↦ hpq ?_
    have h1 : c z = p := hz
    have h2 : c z = q := hz'
    exact h1.symm.trans h2
  have hsplit : ∀ (ν : Measure X) (F : X → ℝ≥0∞),
      ∫⁻ z, F z ∂ν = ∑' q, ∫⁻ z in {z | c z = q}, F z ∂ν := by
    intro ν F
    have h1 := lintegral_iUnion (μ := ν) hc hd F
    simpa only [hU, Measure.restrict_univ] using h1
  rw [hsplit σ f, hsplit μ g, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q ↦ ?_
  have h1 : ∫⁻ z in {z | c z = q}, f z ∂σ ≤
      (⨆ z' ∈ {z | c z = q}, f z') * σ {z | c z = q} := by
    calc ∫⁻ z in {z | c z = q}, f z ∂σ
        ≤ ∫⁻ _ in {z | c z = q}, (⨆ z' ∈ {z | c z = q}, f z') ∂σ :=
          setLIntegral_mono' (hc q) fun z hz ↦ le_iSup₂ (f := fun z' _ ↦ f z') z hz
      _ = _ := setLIntegral_const _ _
  have h2 : (⨆ z' ∈ {z | c z = q}, f z') * μ {z | c z = q} ≤
      ∫⁻ z in {z | c z = q}, g z ∂μ := by
    calc (⨆ z' ∈ {z | c z = q}, f z') * μ {z | c z = q}
        = ∫⁻ _ in {z | c z = q}, (⨆ z' ∈ {z | c z = q}, f z') ∂μ :=
          (setLIntegral_const _ _).symm
      _ ≤ _ := by
          refine setLIntegral_mono' (hc q) fun z hz ↦ iSup₂_le fun z' hz' ↦ hfg z z' ?_
          have h3 : c z = q := hz
          have h4 : c z' = q := hz'
          exact h3.trans h4.symm
  calc κ * ∫⁻ z in {z | c z = q}, f z ∂σ
      ≤ κ * ((⨆ z' ∈ {z | c z = q}, f z') * σ {z | c z = q}) := mul_le_mul' le_rfl h1
    _ = (⨆ z' ∈ {z | c z = q}, f z') * (κ * σ {z | c z = q}) := mul_left_comm _ _ _
    _ ≤ (⨆ z' ∈ {z | c z = q}, f z') * μ {z | c z = q} := mul_le_mul' le_rfl (h q)
    _ ≤ _ := h2

private lemma continuous_gauss (t : ℝ) :
    Continuous fun p : E m × E m ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) :=
  Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _)

private lemma measurable_Ker (t : ℝ) :
    Measurable fun p : E m × E m ↦ Ker t (p.1 - p.2) :=
  ENNReal.measurable_ofReal.comp (continuous_gauss t).measurable

private lemma continuous_gauss_right (t : ℝ) (x : E m) :
    Continuous fun y : E m ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) := by
  have h : Continuous fun y : E m ↦ ((x, y) : E m × E m) :=
    continuous_const.prodMk continuous_id
  have h2 : Continuous
      ((fun p : E m × E m ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))) ∘
        fun y : E m ↦ ((x, y) : E m × E m)) :=
    Continuous.comp (continuous_gauss t) h
  simpa only [Function.comp_def] using h2

private lemma measurable_Ker_right (t : ℝ) (x : E m) :
    Measurable fun y : E m ↦ Ker t (x - y) := by
  have h : Measurable fun y : E m ↦ ((x, y) : E m × E m) :=
    measurable_const.prodMk measurable_id
  have h2 : Measurable
      ((fun p : E m × E m ↦ Ker t (p.1 - p.2)) ∘ fun y : E m ↦ ((x, y) : E m × E m)) :=
    Measurable.comp (measurable_Ker t) h
  simpa only [Function.comp_def] using h2

private lemma measurable_Ker_int (t : ℝ) (β : Measure (E m)) [IsFiniteMeasure β] :
    Measurable fun x : E m ↦ ∫⁻ y, Ker t (x - y) ∂β :=
  (measurable_Ker t).lintegral_prod_right'

private lemma Ker_le_one (t : ℝ) (v : E m) : Ker t v ≤ 1 := by
  unfold Ker
  refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

private lemma Ker_int_le (t : ℝ) (β : Measure (E m)) (x : E m) :
    ∫⁻ y, Ker t (x - y) ∂β ≤ β univ := by
  calc ∫⁻ y, Ker t (x - y) ∂β ≤ ∫⁻ _, 1 ∂β := lintegral_mono fun y ↦ Ker_le_one t (x - y)
    _ = β univ := by rw [lintegral_const, one_mul]

set_option maxHeartbeats 800000 in
private lemma gauss_inner (t : ℝ) (β : Measure (E m)) [IsFiniteMeasure β] (x : E m) :
    ∫ y : E m, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β =
      (∫⁻ y, Ker t (x - y) ∂β).toReal := by
  have h := integral_eq_lintegral_of_nonneg_ae (μ := β)
    (f := fun y : E m ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)))
    (Filter.Eventually.of_forall fun y ↦ (Real.exp_pos _).le)
    (continuous_gauss_right t x).measurable.aestronglyMeasurable
  have e : ∀ y : E m, Ker t (x - y) =
      ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) := fun _ ↦ rfl
  simp only [e]
  exact h

private lemma Ker_int_int_ne_top (t : ℝ) (α β : Measure (E m)) [IsFiniteMeasure α]
    [IsFiniteMeasure β] : ∫⁻ x, ∫⁻ y, Ker t (x - y) ∂β ∂α ≠ ∞ := by
  refine ne_of_lt ?_
  calc ∫⁻ x, ∫⁻ y, Ker t (x - y) ∂β ∂α ≤ ∫⁻ _, β univ ∂α :=
        lintegral_mono fun x ↦ Ker_int_le t β x
    _ = β univ * α univ := lintegral_const _
    _ < ∞ := ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)

set_option maxHeartbeats 800000 in
/-- The pairing as an iterated lower integral. -/
private lemma gE_eq (t : ℝ) (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    gE t α β = (∫⁻ x, ∫⁻ y, Ker t (x - y) ∂β ∂α).toReal ∧
      ∫⁻ x, ∫⁻ y, Ker t (x - y) ∂β ∂α ≠ ∞ := by
  refine ⟨?_, Ker_int_int_ne_top t α β⟩
  have h2 : ∫ x : E m, ∫ y : E m, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β ∂α =
      ∫ x : E m, (∫⁻ y, Ker t (x - y) ∂β).toReal ∂α :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ gauss_inner t β x)
  have h3 : ∫ x : E m, (∫⁻ y, Ker t (x - y) ∂β).toReal ∂α =
      (∫⁻ x, ∫⁻ y, Ker t (x - y) ∂β ∂α).toReal :=
    integral_toReal (f := fun x : E m ↦ ∫⁻ y, Ker t (x - y) ∂β)
      (measurable_Ker_int t β).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ (Ker_int_le t β x).trans_lt (measure_lt_top _ _))
  unfold gE
  exact h2.trans h3

set_option maxHeartbeats 800000 in
/-- The pairing of two images as an iterated lower integral upstairs. -/
private lemma gE_map {X : Type*} [MeasurableSpace X] (t : ℝ) (μ σ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] {P : X → E m} (hP : Measurable P) :
    gE t (μ.map P) (σ.map P) = (∫⁻ z, ∫⁻ w, Ker t (P z - P w) ∂σ ∂μ).toReal ∧
      ∫⁻ z, ∫⁻ w, Ker t (P z - P w) ∂σ ∂μ ≠ ∞ := by
  have e : ∫⁻ x, ∫⁻ y, Ker t (x - y) ∂(σ.map P) ∂(μ.map P) =
      ∫⁻ z, ∫⁻ w, Ker t (P z - P w) ∂σ ∂μ :=
    (lintegral_map (f := fun x ↦ ∫⁻ y, Ker t (x - y) ∂(σ.map P))
      (measurable_Ker_int t (σ.map P)) hP).trans
      (lintegral_congr fun z ↦
        lintegral_map (f := fun y ↦ Ker t (P z - y)) (measurable_Ker_right t (P z)) hP)
  have h := gE_eq t (μ.map P) (σ.map P)
  rw [e] at h
  exact h

private lemma lin_bound {a b : ℕ} (T : E a →ₗ[ℝ] E b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖T x‖ ≤ L * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap T‖, norm_nonneg _,
    fun x ↦ (LinearMap.toContinuousLinearMap T).le_opNorm x⟩

private lemma measurable_PA (A : Mat k m) : Measurable (PA A) := by
  have hT : Continuous (Matrix.toEuclideanLin A) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin A)
  have h : Continuous fun z : Z k m ↦ z.2 - Matrix.toEuclideanLin A z.1 :=
    continuous_snd.sub (hT.comp continuous_fst)
  exact h.measurable

private lemma measurable_coord {n : ℕ} (j : Fin n) : Measurable fun x : E n ↦ x j :=
  (EuclideanSpace.proj j : E n →L[ℝ] ℝ).continuous.measurable

private lemma measurableSet_cell (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet {z : Z k m | cell i z = q} := by
  have h1 : Measurable fun z : Z k m ↦ (fun j ↦ ⌊(2 : ℝ) ^ i * z.1 j⌋ : Fin k → ℤ) :=
    measurable_pi_iff.2 fun j ↦
      Int.measurable_floor.comp (((measurable_coord j).comp measurable_fst).const_mul _)
  have h2 : Measurable fun z : Z k m ↦ (fun j ↦ ⌊(2 : ℝ) ^ i * z.2 j⌋ : Fin m → ℤ) :=
    measurable_pi_iff.2 fun j ↦
      Int.measurable_floor.comp (((measurable_coord j).comp measurable_snd).const_mul _)
  have h : Measurable (cell i : Z k m → (Fin k → ℤ) × (Fin m → ℤ)) := h1.prodMk h2
  exact h (measurableSet_singleton q)

private lemma floor_dist {i : ℕ} {a b : ℝ} (h : ⌊(2 : ℝ) ^ i * a⌋ = ⌊(2 : ℝ) ^ i * b⌋) :
    |a - b| ≤ (2 : ℝ)⁻¹ ^ i := by
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← mul_sub, abs_mul, abs_of_pos h2] at h1
  rw [inv_pow, ← one_div, le_div_iff₀ h2]
  linarith

private lemma sum_aux (n : ℕ) (t : ℝ) : (n : ℝ) * t ^ 2 ≤ (((n : ℝ) + 1) * t) ^ 2 := by
  have h : 0 ≤ ((n : ℝ) ^ 2 + n + 1) * t ^ 2 := by positivity
  nlinarith [h]

private lemma norm_le_coord {n : ℕ} (x : E n) {t : ℝ} (ht : 0 ≤ t) (h : ∀ j, |x j| ≤ t) :
    ‖x‖ ≤ ((n : ℝ) + 1) * t := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc ∑ j, ‖x j‖ ^ 2 ≤ ∑ _j : Fin n, t ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = (n : ℝ) * t ^ 2 := by simp
    _ ≤ _ := sum_aux n t

/-- Two points of one cube have close images. -/
private lemma PA_dist (A : Mat k m) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (i : ℕ) (z z' : Z k m),
    cell i z = cell i z' → ‖PA A z - PA A z'‖ ≤ L * (2 : ℝ)⁻¹ ^ i := by
  obtain ⟨L, hL, hT⟩ := lin_bound (Matrix.toEuclideanLin A)
  refine ⟨((m : ℝ) + 1) + L * ((k : ℝ) + 1), by positivity, fun i z z' h ↦ ?_⟩
  have ht : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ i := by positivity
  have h1 : ‖z.1 - z'.1‖ ≤ ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ i := by
    refine norm_le_coord _ ht fun j ↦ ?_
    have h3 : ⌊(2 : ℝ) ^ i * z.1 j⌋ = ⌊(2 : ℝ) ^ i * z'.1 j⌋ := congrFun (congrArg Prod.fst h) j
    exact floor_dist h3
  have h2 : ‖z.2 - z'.2‖ ≤ ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ i := by
    refine norm_le_coord _ ht fun j ↦ ?_
    have h3 : ⌊(2 : ℝ) ^ i * z.2 j⌋ = ⌊(2 : ℝ) ^ i * z'.2 j⌋ := congrFun (congrArg Prod.snd h) j
    exact floor_dist h3
  have e : PA A z - PA A z' = (z.2 - z'.2) - Matrix.toEuclideanLin A (z.1 - z'.1) := by
    unfold PA
    rw [map_sub]
    abel
  calc ‖PA A z - PA A z'‖ = ‖(z.2 - z'.2) - Matrix.toEuclideanLin A (z.1 - z'.1)‖ := by rw [e]
    _ ≤ ‖z.2 - z'.2‖ + ‖Matrix.toEuclideanLin A (z.1 - z'.1)‖ := norm_sub_le _ _
    _ ≤ ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ i + L * (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ i) :=
        add_le_add h2 ((hT _).trans (mul_le_mul_of_nonneg_left h1 hL))
    _ = _ := by ring

private lemma exponent_aux {a b L t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (h : a ≤ b + L * t) :
    -L ^ 2 + -b ^ 2 / t ^ 2 ≤ -a ^ 2 / (2 * t ^ 2) := by
  have h1 := pow_le_pow_left₀ ha h 2
  have h2 : a ^ 2 ≤ 2 * b ^ 2 + 2 * L ^ 2 * t ^ 2 := by
    nlinarith [sq_nonneg (b - L * t)]
  have ht2 : 0 < t ^ 2 := by positivity
  have e : -L ^ 2 + -b ^ 2 / t ^ 2 = -(2 * b ^ 2 + 2 * L ^ 2 * t ^ 2) / (2 * t ^ 2) := by
    rw [eq_div_iff (by positivity), add_mul,
      show -b ^ 2 / t ^ 2 * (2 * t ^ 2) = 2 * (-b ^ 2 / t ^ 2 * t ^ 2) by ring,
      div_mul_cancel₀ _ ht2.ne']
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (neg_le_neg h2) (by positivity)

private lemma Ker_compare {p p' : E m} {L t s : ℝ} (ht : 0 < t) (hs : 2 * s ^ 2 = t ^ 2)
    (h : ‖p - p'‖ ≤ L * t) :
    ENNReal.ofReal (Real.exp (-L ^ 2)) * Ker s p' ≤ Ker t p := by
  have h1 : ‖p‖ ≤ ‖p'‖ + L * t := by
    calc ‖p‖ = ‖p' + (p - p')‖ := by rw [add_sub_cancel]
      _ ≤ ‖p'‖ + ‖p - p'‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  unfold Ker
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hs]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (exponent_aux ht (norm_nonneg _) h1))

private lemma comparison_core (A : Mat k m) {L t s : ℝ} (ht : 0 < t) (hs : 2 * s ^ 2 = t ^ 2)
    (i : ℕ) (hL : ∀ z z' : Z k m, cell i z = cell i z' → ‖PA A z - PA A z'‖ ≤ L * t)
    (μ σ : Measure (Z k m)) [IsFiniteMeasure μ] [IsFiniteMeasure σ] {κ : ℝ} (hκ : 0 ≤ κ)
    (hq : ∀ q, κ * σ.real (cube i q) ≤ μ.real (cube i q)) :
    κ * (Real.exp (-L ^ 2) * gE s (σ.map (PA A)) (σ.map (PA A))) ≤
      gE t (μ.map (PA A)) (σ.map (PA A)) := by
  obtain ⟨e1, f1⟩ := gE_map t μ σ (measurable_PA A)
  obtain ⟨e2, -⟩ := gE_map s σ σ (measurable_PA A)
  have hq' : ∀ q, ENNReal.ofReal κ * σ {z | cell i z = q} ≤ μ {z | cell i z = q} := by
    intro q
    have h1 := ENNReal.ofReal_le_ofReal (hq q)
    rw [ENNReal.ofReal_mul hκ, ofReal_measureReal (measure_ne_top _ _),
      ofReal_measureReal (measure_ne_top _ _)] at h1
    exact h1
  have key : ENNReal.ofReal κ *
      ∫⁻ z, ENNReal.ofReal (Real.exp (-L ^ 2)) * ∫⁻ w, Ker s (PA A z - PA A w) ∂σ ∂σ ≤
        ∫⁻ z, ∫⁻ w, Ker t (PA A z - PA A w) ∂σ ∂μ := by
    refine cmp_cells μ σ (cell i) (measurableSet_cell i) _ hq'
      (fun z ↦ ENNReal.ofReal (Real.exp (-L ^ 2)) * ∫⁻ w, Ker s (PA A z - PA A w) ∂σ)
      (fun z ↦ ∫⁻ w, Ker t (PA A z - PA A w) ∂σ) fun z z' hz ↦ ?_
    change ENNReal.ofReal (Real.exp (-L ^ 2)) * ∫⁻ w, Ker s (PA A z' - PA A w) ∂σ ≤
      ∫⁻ w, Ker t (PA A z - PA A w) ∂σ
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ Ker_compare ht hs ?_
    rw [sub_sub_sub_cancel_right]
    exact hL z z' hz
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at key
  have key2 := ENNReal.toReal_mono f1 key
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← e1, ← e2] at key2
  exact key2

private lemma cancel_aux {r : ℝ} (hr : 0 < r) (e κ X G : ℝ) :
    e / r * κ * X * (r * G) = X * (κ * (e * G)) := by
  have h : e / r * r = e := div_mul_cancel₀ _ hr.ne'
  calc e / r * κ * X * (r * G) = (e / r * r) * (κ * X * G) := by ring
    _ = X * (κ * (e * G)) := by rw [h]; ring

private lemma pow_aux (i m : ℕ) :
    ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) = (2 : ℝ) ^ (i * m) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_pow, inv_inv, pow_mul]

/-- If every cube at level `i` has `μ`-mass at least `κ` times its `σ`-mass, the pairing of `μ`
and `σ` dominates the self-pairing of `σ`. -/
theorem comparison (A : Mat k m) : ∃ c : ℝ, 0 < c ∧
    ∀ (μ σ : Measure (Z k m)) [IsFiniteMeasure μ] [IsFiniteMeasure σ] (i : ℕ) (κ : ℝ), 0 ≤ κ →
      (∀ q, κ * σ.real (cube i q) ≤ μ.real (cube i q)) →
      c * κ * (2 : ℝ) ^ (i * m) * gE ((2 : ℝ)⁻¹ ^ i) (σ.map (PA A)) (σ.map (PA A)) ≤
        J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (σ.map (PA A)) := by
  obtain ⟨L, _, hP⟩ := PA_dist A
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
  have hr : 0 < √(2 : ℝ) ^ (m : ℝ) := Real.rpow_pos_of_pos h2 _
  refine ⟨Real.exp (-L ^ 2) / √(2 : ℝ) ^ (m : ℝ), div_pos (Real.exp_pos _) hr, ?_⟩
  intro μ σ _ _ i κ hκ hq
  have ht : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
  unfold J
  rw [pow_aux i m]
  have hL := hP i
  generalize (2 : ℝ)⁻¹ ^ i = t at ht hL ⊢
  have hs0 : 0 < t / √2 := div_pos ht h2
  have hs : 2 * (t / √2) ^ 2 = t ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hst : t / √2 ≤ t := div_le_self ht.le h1
  have hq2 : t / (t / √2) = √2 := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ ht.ne']
  have dbl := gE_doubling (σ.map (PA A)) hs0 hst
  rw [hq2] at dbl
  have key := comparison_core A ht hs i hL μ σ hκ hq
  have hX : (0 : ℝ) ≤ (2 : ℝ) ^ (i * m) := by positivity
  have hc : 0 ≤ Real.exp (-L ^ 2) / √(2 : ℝ) ^ (m : ℝ) * κ * (2 : ℝ) ^ (i * m) :=
    mul_nonneg (mul_nonneg (div_pos (Real.exp_pos _) hr).le hκ) hX
  refine (mul_le_mul_of_nonneg_left dbl hc).trans ?_
  rw [cancel_aux hr]
  exact mul_le_mul_of_nonneg_left key hX

private lemma Ker_lower {B : ℝ} {p : E m} (h : ‖p‖ ≤ 2 * B) :
    ENNReal.ofReal (Real.exp (-(2 * B) ^ 2 / 2)) ≤ Ker 1 p := by
  unfold Ker
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 := pow_le_pow_left₀ (norm_nonneg p) h 2
  rw [one_pow, mul_one]
  linarith

/-- The self-pairing at scale `t` is at least a constant times `t^m` times the squared mass. -/
theorem gE_lower (A : Mat k m) (R : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ (τ : Measure (Z k m)) [IsFiniteMeasure τ], τ (Metric.closedBall 0 R)ᶜ = 0 →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        c * t ^ (m : ℝ) * τ.real univ ^ 2 ≤ gE t (τ.map (PA A)) (τ.map (PA A)) := by
  obtain ⟨L, hL, hT⟩ := lin_bound (Matrix.toEuclideanLin A)
  have hB : ∀ z : Z k m, z ∈ Metric.closedBall (0 : Z k m) R → ‖PA A z‖ ≤ R + L * R := by
    intro z hz
    have hz' : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
    have h1 : ‖z.1‖ ≤ R := (norm_fst_le z).trans hz'
    have h2 : ‖z.2‖ ≤ R := (norm_snd_le z).trans hz'
    calc ‖PA A z‖ ≤ ‖z.2‖ + ‖Matrix.toEuclideanLin A z.1‖ :=
          norm_sub_le z.2 (Matrix.toEuclideanLin A z.1)
      _ ≤ R + L * R := add_le_add h2 ((hT _).trans (mul_le_mul_of_nonneg_left h1 hL))
  generalize R + L * R = B at hB
  refine ⟨Real.exp (-(2 * B) ^ 2 / 2), Real.exp_pos _, ?_⟩
  intro τ _ hτ t ht ht1
  have hae : ∀ᵐ z ∂τ, z ∈ Metric.closedBall (0 : Z k m) R := mem_ae_iff.2 hτ
  obtain ⟨e1, f1⟩ := gE_map 1 τ τ (measurable_PA A)
  have key : ENNReal.ofReal (Real.exp (-(2 * B) ^ 2 / 2)) * τ univ * τ univ ≤
      ∫⁻ z, ∫⁻ w, Ker 1 (PA A z - PA A w) ∂τ ∂τ := by
    calc ENNReal.ofReal (Real.exp (-(2 * B) ^ 2 / 2)) * τ univ * τ univ
        = ∫⁻ _, ∫⁻ _, ENNReal.ofReal (Real.exp (-(2 * B) ^ 2 / 2)) ∂τ ∂τ := by
          simp only [lintegral_const]
      _ ≤ _ := by
          refine lintegral_mono_ae (hae.mono fun z hz ↦ ?_)
          refine lintegral_mono_ae (hae.mono fun w hw ↦ ?_)
          refine Ker_lower ?_
          have h1 := norm_sub_le (PA A z) (PA A w)
          have h2 := hB z hz
          have h3 := hB w hw
          linarith
  have key2 := ENNReal.toReal_mono f1 key
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← e1, ← measureReal_def] at key2
  have dbl := gE_doubling (τ.map (PA A)) ht ht1
  have htm : 0 ≤ t ^ (m : ℝ) := Real.rpow_nonneg ht.le _
  have hone : t ^ (m : ℝ) * (1 / t) ^ (m : ℝ) = 1 := by
    rw [← Real.mul_rpow ht.le (one_div_pos.2 ht).le, mul_one_div_cancel ht.ne', Real.one_rpow]
  calc Real.exp (-(2 * B) ^ 2 / 2) * t ^ (m : ℝ) * τ.real univ ^ 2
      = t ^ (m : ℝ) * (Real.exp (-(2 * B) ^ 2 / 2) * τ.real univ * τ.real univ) := by ring
    _ ≤ t ^ (m : ℝ) * ((1 / t) ^ (m : ℝ) * gE t (τ.map (PA A)) (τ.map (PA A))) :=
        mul_le_mul_of_nonneg_left (key2.trans dbl) htm
    _ = gE t (τ.map (PA A)) (τ.map (PA A)) := by rw [← mul_assoc, hone, one_mul]

/-- The pairing is monotone in the test. -/
theorem J_mono_right {t : ℝ} (ht : 0 < t) (α : Measure (E m)) [IsFiniteMeasure α]
    {β β' : Measure (E m)} [IsFiniteMeasure β'] (h : β ≤ β') : J t α β ≤ J t α β' := by
  haveI : IsFiniteMeasure β := isFiniteMeasure_of_le β' h
  obtain ⟨e1, _⟩ := gE_eq t α β
  obtain ⟨e2, f2⟩ := gE_eq t α β'
  unfold J
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
  rw [e1, e2]
  exact ENNReal.toReal_mono f2 (lintegral_mono fun x ↦ lintegral_mono' h le_rfl)

end KPlane
