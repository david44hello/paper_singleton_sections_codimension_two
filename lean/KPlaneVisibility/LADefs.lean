-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Hyper
public import KPlaneVisibility.SourceAE

/-!
# The pieces of the annular estimate (Lemma 5.2)

Weights, dense rotations, and the bounds for source and tests at one scale.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-- The gain of Section 5. -/
noncomputable def gain (k j : ℕ) : ℝ := 1 / (4096 * k * j)

/-! ### Objects -/

/-- The orthogonal group as a type. -/
abbrev OO (j : ℕ) : Type := Matrix.orthogonalGroup (Fin (j + 1)) ℝ

instance instSCMat (k m : ℕ) : SecondCountableTopology (Mat k m) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

instance instSCOO (j : ℕ) : SecondCountableTopology (OO j) :=
  TopologicalSpace.secondCountableTopology_induced (OO j)
    (Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) Subtype.val

instance instProbHaarO (n : ℕ) : IsProbabilityMeasure (haarO n) :=
  ⟨by
    unfold haarO
    rw [← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin n) ℝ)]
    exact Measure.haarMeasure_self⟩

/-- The hypotheses of the theorem on the pieces. -/
structure LAData (d h C R : ℝ) {N : ℕ} (ρ : Fin N → Measure (Z k (j + 1)))
    (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))) : Prop where
  fin : ∀ i, IsFiniteMeasure (ρ i)
  frost : Frost (∑ i, ρ i) d C
  supp : ∀ i, ρ i (Metric.closedBall 0 R)ᶜ = 0
  mass : ∀ A, ∑ i, σ i A univ ≤ 1
  supp' : ∀ i A, σ i A (Metric.closedBall 0 R)ᶜ = 0
  inBox : ∀ i A, A ∉ box k (j + 1) 1 → σ i A = 0
  frost' : ∀ A, Frost ((∑ i, σ i A).map (PA A)) h C

/-- The inverse transform of `α` with the weight `g`. -/
noncomputable def Fwt (α : Measure (E m)) (g : E m → ℝ) (y : E m) : ℂ :=
  ∫ ξ : E m, charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) * ((g ξ : ℝ) : ℂ)

/-- The full weight at scale `r`. -/
noncomputable def gfull (M : ℕ) (r : ℝ) (ξ : E m) : ℝ := gM M (r ^ 2 * ‖ξ‖ ^ 2 / 2)

/-- The cutoff in the first rotated frequency. -/
noncomputable def slo (lam r : ℝ) (Q : OO j) (ξ : E (j + 1)) : ℝ :=
  Real.smoothTransition (2 - (r ^ (1 - lam) * (rot Q ξ) 0) ^ 2)

/-- The weight for small first rotated frequency. -/
noncomputable def glow (M : ℕ) (lam r : ℝ) (Q : OO j) (ξ : E (j + 1)) : ℝ :=
  gfull M r ξ * slo lam r Q ξ

/-- The weight for large first rotated frequency. -/
noncomputable def gtr (M : ℕ) (lam r : ℝ) (Q : OO j) (ξ : E (j + 1)) : ℝ :=
  gfull M r ξ * (1 - slo lam r Q ξ)

/-- The matrix with rotated rows `B`, `w`. -/
noncomputable def backMat (Q : OO j) (w : Mat k j) (B : E k) : Mat k (j + 1) :=
  rotMat Q⁻¹ (stack B w)

/-- The rows of a matrix after the first one. -/
def lowRows (A : Mat k (j + 1)) : Mat k j := Matrix.of fun i l ↦ A i.succ l

/-- The mass near `x` of the projected tests, integrated over the first rotated row. -/
noncomputable def slab (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (r : ℝ) (Q : OO j) (w : Mat k j) (x : E j) : ℝ≥0∞ :=
  ∫⁻ B in {B : E k | ∀ i, |B i| ≤ √((j : ℝ) + 1)},
    σ (backMat Q w B) {z | ‖tailE (rot Q (PA (backMat Q w B) z)) - x‖ ≤ r}

/-- The rotations for which the pair `p = (A, z)` is dense. -/
def denseQ (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (a r : ℝ) (p : Mat k (j + 1) × Z k (j + 1)) : Set (OO j) :=
  {Q | ENNReal.ofReal (r ^ a) ≤
    slab σ r Q (lowRows (rotMat Q p.1)) (tailE (rot Q (PA p.1 p.2)))}

/-- The pairs that are dense for many rotations. -/
def manyD (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (a r del : ℝ) : Set (Mat k (j + 1) × Z k (j + 1)) :=
  {p | ENNReal.ofReal (r ^ del) ≤ haarO (j + 1) (denseQ σ a r p)}

/-! ### Exponents (S5) -/

theorem la_exp (hk : 3 ≤ k) (hj : 1 ≤ j) {d h : ℝ} (h1 : h ≤ (j : ℝ) - 1 / 2)
    (hdh : 2 * ((j : ℝ) + 1) - 2 * gain k j ≤ d + h) :
    3 * gain k j ≤ (d + h - 2 * ((j : ℝ) + 1) + 1 / (64 * (k : ℝ))) / 2 - 1 / (256 * (k : ℝ)) ∧
    3 * gain k j ≤ (h + d - ((j : ℝ) + 1) - 1 - k * (1 / (64 * (k : ℝ))) -
      ((j : ℝ) + (h + 1 / 8)) / 2) / 2 - 1 / (256 * (k : ℝ)) ∧
    3 * gain k j ≤ (d + (h + 1 / 8) - 2 * ((j : ℝ) + 1)) / 2 ∧
    3 * gain k j ≤ (d + h - 2 * ((j : ℝ) + 1) + 1 / (256 * (k : ℝ)) * (1 - h / j)) / 2 := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk0 : (0 : ℝ) < k := by linarith
  have hj0 : (0 : ℝ) < j := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (k : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (j : ℝ)⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hy0 : 0 < y := by rw [hy]; positivity
  have hkx : (k : ℝ) * x = 1 := by rw [hx]; exact mul_inv_cancel₀ hk0.ne'
  have hjy : (j : ℝ) * y = 1 := by rw [hy]; exact mul_inv_cancel₀ hj0.ne'
  have hx3 : 3 * x ≤ 1 := by nlinarith
  have hy1 : y ≤ 1 := by nlinarith
  have hg : gain k j = x * y / 4096 := by
    rw [gain, hx, hy, one_div, mul_inv, mul_inv]; ring
  have e64 : 1 / (64 * (k : ℝ)) = x / 64 := by rw [hx, one_div, mul_inv]; ring
  have e256 : 1 / (256 * (k : ℝ)) = x / 256 := by rw [hx, one_div, mul_inv]; ring
  have ehj : h / j = h * y := by rw [hy, div_eq_mul_inv]
  have hxy0 : 0 < x * y := mul_pos hx0 hy0
  have hxy : x * y ≤ x := by nlinarith
  have hhy : h * y ≤ 1 - y / 2 := by nlinarith
  have h4 : x * y / 2 ≤ x * (1 - h * y) := by nlinarith
  have ek : (k : ℝ) * (x / 64) = 1 / 64 := by linear_combination hkx / 64
  have e4 : x / 256 * (1 - h * y) = x * (1 - h * y) / 256 := by ring
  rw [hg] at hdh ⊢
  rw [e64, e256, ehj, ek, e4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem la_term {r e t del : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (h : t ≤ e - del) (C : ℝ) :
    ENNReal.ofReal (r ^ (-del)) * ENNReal.ofReal (C * r ^ e) ≤ ENNReal.ofReal (|C| * r ^ t) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : r ^ (-del) * (C * r ^ e) = C * r ^ (e - del) := by
    rw [show e - del = -del + e by ring, Real.rpow_add hr]; ring
  rw [e1]
  have h2 : r ^ (e - del) ≤ r ^ t := Real.rpow_le_rpow_of_exponent_ge hr hr1 h
  have h3 : 0 ≤ r ^ (e - del) := Real.rpow_nonneg hr.le _
  calc C * r ^ (e - del) ≤ |C| * r ^ (e - del) := mul_le_mul_of_nonneg_right (le_abs_self C) h3
    _ ≤ |C| * r ^ t := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)

/-! ### Continuity -/

section Cont

variable {X : Type*} [TopologicalSpace X]

theorem la_cont_lin {n l : ℕ} {f : X → Matrix (Fin n) (Fin l) ℝ} {g : X → E l}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ Matrix.toEuclideanLin (f x) (g x) := by
  have h : Continuous fun x ↦ Matrix.mulVec (f x) (WithLp.ofLp (g x)) :=
    hf.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hg)
  exact (PiLp.continuous_toLp 2 _).comp h

theorem la_cont_PA {A : X → Mat k m} {z : X → Z k m} (hA : Continuous A)
    (hz : Continuous z) : Continuous fun x ↦ PA (A x) (z x) := by
  unfold PA
  exact (continuous_snd.comp hz).sub (la_cont_lin hA (continuous_fst.comp hz))

theorem la_cont_rot {Q : X → OO j} {y : X → E (j + 1)} (hQ : Continuous Q)
    (hy : Continuous y) : Continuous fun x ↦ rot (Q x) (y x) := by
  unfold rot
  exact la_cont_lin (continuous_subtype_val.comp hQ) hy

theorem la_cont_tail {y : X → E (j + 1)} (hy : Continuous y) :
    Continuous fun x ↦ tailE (y x) := by
  have h : Continuous fun x ↦ (fun i : Fin j ↦ (y x) i.succ) :=
    continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i.succ).comp hy
  exact (PiLp.continuous_toLp 2 _).comp h

theorem la_cont_rotMat {Q : X → OO j} {A : X → Mat k (j + 1)} (hQ : Continuous Q)
    (hA : Continuous A) : Continuous fun x ↦ rotMat (Q x) (A x) := by
  unfold rotMat
  exact (continuous_subtype_val.comp hQ).matrix_mul hA

theorem la_cont_stack {B : X → E k} {w : X → Mat k j} (hB : Continuous B)
    (hw : Continuous w) : Continuous fun x ↦ stack (B x) (w x) := by
  refine continuous_matrix fun i l ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact (PiLp.continuous_apply 2 _ l).comp hB
  · exact hw.matrix_elem i l

theorem la_cont_low {A : X → Mat k (j + 1)} (hA : Continuous A) :
    Continuous fun x ↦ lowRows (A x) :=
  continuous_matrix fun i l ↦ hA.matrix_elem i.succ l

theorem la_cont_gM (M : ℕ) : Continuous (gM M) := by
  obtain ⟨c, hc⟩ := gM_eq_sum M
  rw [show gM M = fun x ↦ ∑ p ∈ Finset.range (M + 1), c p * Real.exp (-(4 : ℝ)⁻¹ ^ p * x) from
    funext hc]
  exact continuous_finsetSum _ fun p _ ↦ by fun_prop

theorem la_cont_gfull (M : ℕ) (r : ℝ) : Continuous (gfull M r : E m → ℝ) := by
  unfold gfull
  exact (la_cont_gM M).comp (by fun_prop)

theorem la_cont_slo (lam r : ℝ) :
    Continuous fun q : OO j × E (j + 1) ↦ slo lam r q.1 q.2 := by
  unfold slo
  have h : Continuous fun q : OO j × E (j + 1) ↦ (rot q.1 q.2) 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (la_cont_rot continuous_fst continuous_snd)
  exact Real.smoothTransition.continuous.comp
    (continuous_const.sub ((continuous_const.mul h).pow 2))

end Cont

/-! ### Gaussian integrals and integrability of the weights -/

theorem la_gauss {b : ℝ} (hb : 0 < b) :
    Integrable fun ξ : E m ↦ Real.exp (-b * ‖ξ‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E m) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (ae_of_all _ fun ξ ↦ ?_)
  have e : (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E m) ξ : ℝ) : ℂ)) =
      ((-b * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  show ‖Complex.exp (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E m) ξ : ℝ) : ℂ))‖ = _
  rw [e, Complex.norm_exp, Complex.ofReal_re]

theorem la_int_gfull (M : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (gfull M r : E m → ℝ) := by
  obtain ⟨c, hc⟩ := gM_eq_sum M
  have e : (gfull M r : E m → ℝ) = fun ξ ↦ ∑ p ∈ Finset.range (M + 1),
      c p * Real.exp (-((4 : ℝ)⁻¹ ^ p * (r ^ 2 / 2)) * ‖ξ‖ ^ 2) := by
    funext ξ
    rw [gfull, hc]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    ring
  rw [e]
  exact integrable_finsetSum _ fun p _ ↦ (la_gauss (by positivity)).const_mul _

theorem la_norm_e (t : ℝ) : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem la_int_F (α : Measure (E m)) [IsFiniteMeasure α] {g : E m → ℝ}
    (hg : Integrable g) (hc : Continuous g) (y : E m) :
    Integrable fun ξ : E m ↦
      charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) * ((g ξ : ℝ) : ℂ) := by
  have m1 : StronglyMeasurable fun ξ : E m ↦ Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) :=
    Continuous.stronglyMeasurable (by fun_prop)
  have m2 : StronglyMeasurable fun ξ : E m ↦ ((g ξ : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp hc).stronglyMeasurable
  refine (hg.norm.const_mul (α.real univ)).mono'
    ((stronglyMeasurable_charFun.mul m1).mul m2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, la_norm_e, mul_one, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_charFun_le ξ) (norm_nonneg _)

theorem la_slo_mem (lam r : ℝ) (Q : OO j) (ξ : E (j + 1)) :
    0 ≤ slo lam r Q ξ ∧ slo lam r Q ξ ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem la_cont_slo' (lam r : ℝ) (Q : OO j) : Continuous (slo lam r Q) := by
  have h1 : Continuous fun ξ : E (j + 1) ↦ ((Q, ξ) : OO j × E (j + 1)) :=
    Continuous.prodMk continuous_const continuous_id
  have h2 := (la_cont_slo (j := j) lam r).comp h1
  exact h2

theorem la_int_glow (M : ℕ) (lam : ℝ) {r : ℝ} (hr : 0 < r) (Q : OO j) :
    Integrable (glow M lam r Q) ∧ Continuous (glow M lam r Q) := by
  have hc : Continuous (glow M lam r Q) := (la_cont_gfull M r).mul (la_cont_slo' lam r Q)
  refine ⟨(la_int_gfull M hr).norm.mono' hc.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_), hc⟩
  obtain ⟨h0, h1⟩ := la_slo_mem lam r Q ξ
  rw [glow, norm_mul, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_right (norm_nonneg _) h1

theorem la_int_gtr (M : ℕ) (lam : ℝ) {r : ℝ} (hr : 0 < r) (Q : OO j) :
    Integrable (gtr M lam r Q) ∧ Continuous (gtr M lam r Q) := by
  have hc : Continuous (gtr M lam r Q) :=
    (la_cont_gfull M r).mul (continuous_const.sub (la_cont_slo' lam r Q))
  refine ⟨(la_int_gfull M hr).norm.mono' hc.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_), hc⟩
  obtain ⟨h0, h1⟩ := la_slo_mem lam r Q ξ
  rw [gtr, norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - slo lam r Q ξ)]
  exact mul_le_of_le_one_right (norm_nonneg _) (by linarith)

theorem la_Fwt_split (α : Measure (E (j + 1))) [IsFiniteMeasure α] (M : ℕ) (lam : ℝ)
    {r : ℝ} (hr : 0 < r) (Q : OO j) (y : E (j + 1)) :
    Fwt α (gfull M r) y = Fwt α (glow M lam r Q) y + Fwt α (gtr M lam r Q) y := by
  unfold Fwt
  rw [← integral_add (la_int_F α (la_int_glow M lam hr Q).1 (la_int_glow M lam hr Q).2 y)
    (la_int_F α (la_int_gtr M lam hr Q).1 (la_int_gtr M lam hr Q).2 y)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [glow, gtr]
  push_cast
  ring

/-! ### Duality -/

theorem la_dual (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {g : E m → ℝ} (hg : Integrable g) (hc : Continuous g) :
    ∫ ξ : E m, charFun α ξ * (starRingEnd ℂ) (charFun β ξ) * ((g ξ : ℝ) : ℂ) =
      ∫ y, Fwt α g y ∂β := by
  have h1 : ∀ ξ : E m, (starRingEnd ℂ) (charFun β ξ) =
      ∫ y, Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) ∂β := by
    intro ξ
    rw [charFun_apply, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    show (starRingEnd ℂ) (Complex.exp ((inner ℝ y ξ : ℝ) * Complex.I)) =
      Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    ring
  have h2 : Integrable (Function.uncurry fun (ξ y : E m) ↦
      charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) * ((g ξ : ℝ) : ℂ))
      ((volume : Measure (E m)).prod β) := by
    have m0 : StronglyMeasurable fun q : E m × E m ↦ charFun α q.1 :=
      stronglyMeasurable_charFun.comp_measurable measurable_fst
    have m1 : StronglyMeasurable fun q : E m × E m ↦
        Complex.exp (-(inner ℝ q.2 q.1 : ℝ) * Complex.I) :=
      Continuous.stronglyMeasurable (by fun_prop)
    have m2 : StronglyMeasurable fun q : E m × E m ↦ ((g q.1 : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp (hc.comp continuous_fst)).stronglyMeasurable
    refine ((hg.norm.const_mul (α.real univ)).comp_fst β).mono'
      ((m0.mul m1).mul m2).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    show ‖charFun α q.1 * Complex.exp (-(inner ℝ q.2 q.1 : ℝ) * Complex.I) *
      ((g q.1 : ℝ) : ℂ)‖ ≤ α.real univ * ‖g q.1‖
    rw [norm_mul, norm_mul, la_norm_e, mul_one, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (norm_charFun_le q.1) (norm_nonneg _)
  calc ∫ ξ : E m, charFun α ξ * (starRingEnd ℂ) (charFun β ξ) * ((g ξ : ℝ) : ℂ)
      = ∫ ξ : E m, ∫ y, charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
          ((g ξ : ℝ) : ℂ) ∂β := by
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        show charFun α ξ * (starRingEnd ℂ) (charFun β ξ) * ((g ξ : ℝ) : ℂ) =
          ∫ y, charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) * ((g ξ : ℝ) : ℂ) ∂β
        rw [h1, ← integral_const_mul, ← integral_mul_const]
    _ = ∫ y, Fwt α g y ∂β := integral_integral_swap h2

theorem la_point (M : ℕ) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (τ : Measure (Z k (j + 1))) [IsFiniteMeasure τ] (A : Mat k (j + 1)) (i₀ : ℕ) :
    ENNReal.ofReal |dop M (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) (ρ.map (PA A)) (τ.map (PA A))) i₀| ≤
      ENNReal.ofReal ‖(((2 * Real.pi) ^ (-((j + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)‖ *
        ∫⁻ z, ‖Fwt (ρ.map (PA A)) (gfull M ((2 : ℝ)⁻¹ ^ i₀)) (PA A z)‖ₑ ∂τ := by
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i₀ := by positivity
  have hP : Continuous (PA A : Z k (j + 1) → E (j + 1)) :=
    la_cont_PA continuous_const continuous_id
  have e0 : ∀ x : ℝ, ENNReal.ofReal |x| = ‖((x : ℝ) : ℂ)‖ₑ := by
    intro x
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  rw [e0, dop_J_eq, enorm_mul, ofReal_norm]
  refine mul_le_mul le_rfl ?_ (by simp) (by simp)
  have h1 := la_dual (ρ.map (PA A)) (τ.map (PA A)) (la_int_gfull (m := j + 1) M hr)
    (la_cont_gfull M _)
  refine (le_of_eq (congrArg (fun z : ℂ ↦ ‖z‖ₑ) h1)).trans ?_
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_map_le _ hP.measurable.aemeasurable)

/-! ### Measurability -/

theorem la_meas_F {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure (Z k m)) [IsFiniteMeasure ρ]
    {A : X → Mat k m} {z : X → Z k m} {g : X × E m → ℝ} (hA : Continuous A) (hz : Continuous z)
    (hg : Continuous g) :
    Measurable fun x ↦ ‖Fwt (ρ.map (PA (A x))) (fun ξ ↦ g (x, ξ)) (PA (A x) (z x))‖ₑ := by
  have h1 : StronglyMeasurable fun q : X × E m ↦
      ∫ v, Complex.exp ((inner ℝ (PA (A q.1) v) q.2 : ℝ) * Complex.I) ∂ρ := by
    have hc : Continuous fun y : (X × E m) × Z k m ↦ PA (A y.1.1) y.2 :=
      la_cont_PA (hA.comp (continuous_fst.comp continuous_fst)) continuous_snd
    have hi : Continuous fun y : (X × E m) × Z k m ↦ (inner ℝ (PA (A y.1.1) y.2) y.1.2 : ℝ) :=
      Continuous.inner hc (continuous_snd.comp continuous_fst)
    have he : Continuous fun y : (X × E m) × Z k m ↦
        Complex.exp ((inner ℝ (PA (A y.1.1) y.2) y.1.2 : ℝ) * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hi).mul continuous_const)
    exact he.stronglyMeasurable.integral_prod_right'
  have h2 : ∀ x ξ, charFun (ρ.map (PA (A x))) ξ =
      ∫ v, Complex.exp ((inner ℝ (PA (A x) v) ξ : ℝ) * Complex.I) ∂ρ := by
    intro x ξ
    have hc : Continuous (PA (A x) : Z k m → E m) := la_cont_PA continuous_const continuous_id
    have hs : StronglyMeasurable fun y : E m ↦ Complex.exp ((inner ℝ y ξ : ℝ) * Complex.I) :=
      Continuous.stronglyMeasurable (by fun_prop)
    rw [charFun_apply, integral_map hc.measurable.aemeasurable hs.aestronglyMeasurable]
  have h3 : StronglyMeasurable fun q : X × E m ↦
      (∫ v, Complex.exp ((inner ℝ (PA (A q.1) v) q.2 : ℝ) * Complex.I) ∂ρ) *
        Complex.exp (-(inner ℝ (PA (A q.1) (z q.1)) q.2 : ℝ) * Complex.I) * ((g q : ℝ) : ℂ) := by
    have hc : Continuous fun q : X × E m ↦ PA (A q.1) (z q.1) :=
      la_cont_PA (hA.comp continuous_fst) (hz.comp continuous_fst)
    have hi : Continuous fun q : X × E m ↦ (inner ℝ (PA (A q.1) (z q.1)) q.2 : ℝ) :=
      Continuous.inner hc continuous_snd
    have he : Continuous fun q : X × E m ↦
        Complex.exp (-(inner ℝ (PA (A q.1) (z q.1)) q.2 : ℝ) * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hi).neg.mul continuous_const)
    exact (h1.mul he.stronglyMeasurable).mul (Complex.continuous_ofReal.comp hg).stronglyMeasurable
  have h4 : (fun x ↦ Fwt (ρ.map (PA (A x))) (fun ξ ↦ g (x, ξ)) (PA (A x) (z x))) = fun x ↦
      ∫ ξ, (∫ v, Complex.exp ((inner ℝ (PA (A x) v) ξ : ℝ) * Complex.I) ∂ρ) *
        Complex.exp (-(inner ℝ (PA (A x) (z x)) ξ : ℝ) * Complex.I) * ((g (x, ξ) : ℝ) : ℂ) := by
    funext x
    unfold Fwt
    simp only [h2]
  have h5 : StronglyMeasurable fun x ↦
      Fwt (ρ.map (PA (A x))) (fun ξ ↦ g (x, ξ)) (PA (A x) (z x)) := by
    rw [h4]
    exact h3.integral_prod_right'
  exact h5.measurable.enorm

theorem la_meas_dense (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (a r : ℝ) :
    MeasurableSet {q : (Mat k (j + 1) × Z k (j + 1)) × OO j | q.2 ∈ denseQ σ a r q.1} := by
  have hβ : Continuous fun x : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E k ↦
      backMat x.1.2 (lowRows (rotMat x.1.2 x.1.1.1)) x.2 := by
    have hQ : Continuous fun x : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E k ↦ x.1.2 :=
      continuous_snd.comp continuous_fst
    have hA : Continuous fun x : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E k ↦ x.1.1.1 :=
      continuous_fst.comp (continuous_fst.comp continuous_fst)
    exact la_cont_rotMat hQ.inv
      (la_cont_stack continuous_snd (la_cont_low (la_cont_rotMat hQ hA)))
  have hT : MeasurableSet {y : (((Mat k (j + 1) × Z k (j + 1)) × OO j) × E k) × Z k (j + 1) |
      ‖tailE (rot y.1.1.2 (PA (backMat y.1.1.2 (lowRows (rotMat y.1.1.2 y.1.1.1.1)) y.1.2) y.2)) -
        tailE (rot y.1.1.2 (PA y.1.1.1.1 y.1.1.1.2))‖ ≤ r} := by
    have hQ : Continuous fun y : (((Mat k (j + 1) × Z k (j + 1)) × OO j) × E k) × Z k (j + 1) ↦
        y.1.1.2 := continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hp : Continuous fun y : (((Mat k (j + 1) × Z k (j + 1)) × OO j) × E k) × Z k (j + 1) ↦
        y.1.1.1 := continuous_fst.comp (continuous_fst.comp continuous_fst)
    have c1 := la_cont_tail (la_cont_rot hQ (la_cont_PA (hβ.comp continuous_fst) continuous_snd))
    have c2 := la_cont_tail (la_cont_rot hQ
      (la_cont_PA (continuous_fst.comp hp) (continuous_snd.comp hp)))
    exact (isClosed_le (c1.sub c2).norm continuous_const).measurableSet
  have h1 := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (κ := σ.comap _ hβ.measurable) hT
  have h2 := h1.lintegral_prod_right'
    (ν := (volume : Measure (E k)).restrict {B : E k | ∀ i, |B i| ≤ √((j : ℝ) + 1)})
  exact measurableSet_le measurable_const h2

theorem la_meas_many (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (a r del : ℝ) : MeasurableSet (manyD σ a r del) :=
  measurableSet_le measurable_const (measurable_measure_prodMk_left (la_meas_dense σ a r))
/-! ### Gaussian sums, for the source bound (S1) -/

theorem la_poly {q : ℝ} (hq : 0 < q) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 ≤ u → u ^ n * Real.exp (-(q * u ^ 2)) ≤ B := by
  refine ⟨1 + (n.factorial : ℝ) / q ^ n, by positivity, fun u hu ↦ ?_⟩
  have hqn : 0 < q ^ n := pow_pos hq n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hv : 0 ≤ q * u ^ 2 := by positivity
  have e1 := (div_le_iff₀ hf).1 (Real.pow_div_factorial_le_exp _ hv n)
  have h1 : u ^ n ≤ 1 + (u ^ 2) ^ n := by
    rcases le_total u 1 with h | h
    · have := pow_le_one₀ (n := n) hu h
      have h' : 0 ≤ (u ^ 2) ^ n := by positivity
      linarith
    · have := pow_le_pow_left₀ hu (by nlinarith : u ≤ u ^ 2) n
      linarith
  have h2 : (u ^ 2) ^ n ≤ (n.factorial : ℝ) / q ^ n * Real.exp (q * u ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hqn]
    have : (u ^ 2) ^ n * q ^ n = (q * u ^ 2) ^ n := by rw [mul_pow q, mul_comm]
    rw [this]
    linarith
  have h3 : 1 ≤ Real.exp (q * u ^ 2) := Real.one_le_exp hv
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem la_gauss_frost {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {c : ℝ} (hc : 0 < c) (d C : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ μ : Measure X, Frost μ d C → ∀ (z : X) (t : ℝ), 0 < t →
      ∫⁻ w, ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / t ^ 2)) ∂μ ≤
        ENNReal.ofReal (G * t ^ d) := by
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, d ≤ n₀ := exists_nat_ge d
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun n : ℕ ↦
    Real.exp (-c * n) * (|C| * ((n : ℝ) + 1) ^ n₀) := ⟨_, rfl⟩
  have ha0 : ∀ n, 0 ≤ a n := by intro n; rw [ha]; positivity
  have hs : Summable a := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul n₀ hc)
    have e : a = fun n : ℕ ↦ Real.exp c * |C| *
        (((n + 1 : ℕ) : ℝ) ^ n₀ * Real.exp (-c * ((n + 1 : ℕ) : ℝ))) := by
      rw [ha]
      funext n
      have e2 : Real.exp (-c * n) = Real.exp c * Real.exp (-c * ((n : ℝ) + 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      push_cast
      rw [e2]
      ring
    rw [e]
    exact h.mul_left _
  refine ⟨∑' n, a n, tsum_nonneg ha0, fun μ hμ z t ht ↦ ?_⟩
  have hpt : ∀ w, ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / t ^ 2)) ≤
      ∑' n : ℕ, (Metric.closedBall z (((n : ℝ) + 1) * t)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-c * n))) w := by
    intro w
    have hD : 0 ≤ dist z w / t := div_nonneg dist_nonneg ht.le
    have hn1 := Nat.floor_le hD
    have hn2 := Nat.lt_floor_add_one (dist z w / t)
    have hmem : w ∈ Metric.closedBall z (((⌊dist z w / t⌋₊ : ℕ) + 1 : ℝ) * t) := by
      rw [Metric.mem_closedBall, dist_comm]
      exact ((div_lt_iff₀ ht).1 hn2).le
    refine le_trans ?_ (ENNReal.le_tsum ⌊dist z w / t⌋₊)
    rw [Set.indicator_of_mem hmem]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : ((⌊dist z w / t⌋₊ : ℕ) : ℝ) ≤ ((⌊dist z w / t⌋₊ : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn1 2
    have h3 : -c * dist z w ^ 2 / t ^ 2 = -(c * (dist z w / t) ^ 2) := by rw [div_pow]; ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hc.le
    linarith
  calc ∫⁻ w, ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / t ^ 2)) ∂μ
      ≤ ∫⁻ w, ∑' n : ℕ, (Metric.closedBall z (((n : ℝ) + 1) * t)).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (-c * n))) w ∂μ := lintegral_mono hpt
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * n)) *
          μ (Metric.closedBall z (((n : ℝ) + 1) * t)) := by
        rw [lintegral_tsum fun n ↦
          (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable]
        exact tsum_congr fun n ↦
          lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (a n * t ^ d) := by
        refine ENNReal.tsum_le_tsum fun n ↦ ?_
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have h1 : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ n₀ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hn₀
        have h2 : C * (((n : ℝ) + 1) * t) ^ d ≤ |C| * ((n : ℝ) + 1) ^ n₀ * t ^ d := by
          rw [Real.mul_rpow hn.le ht.le]
          have p1 : 0 ≤ ((n : ℝ) + 1) ^ d := Real.rpow_nonneg hn.le _
          have p2 : 0 ≤ t ^ d := Real.rpow_nonneg ht.le _
          calc C * (((n : ℝ) + 1) ^ d * t ^ d) ≤ |C| * (((n : ℝ) + 1) ^ d * t ^ d) :=
                mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg p1 p2)
            _ ≤ |C| * (((n : ℝ) + 1) ^ n₀ * t ^ d) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 p2) (abs_nonneg C)
            _ = _ := by ring
        have h3 := (hμ z _ (mul_pos hn ht)).trans (ENNReal.ofReal_le_ofReal h2)
        refine (mul_le_mul le_rfl h3 (by simp) (by simp)).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ha]
        congr 1
        ring
    _ = ENNReal.ofReal ((∑' n, a n) * t ^ d) := by
        rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ mul_nonneg (ha0 n) (Real.rpow_nonneg ht.le _)) (hs.mul_right _)]

theorem la_gZ_le {c t : ℝ} (μ : Measure (Z k m)) :
    ENNReal.ofReal (gZ c t μ) ≤
      ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / t ^ 2)) ∂μ ∂μ := by
  unfold gZ
  refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono fun z ↦ (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun w ↦ le_of_eq ?_)))
  rw [Real.enorm_eq_ofReal (Real.exp_nonneg _), dist_eq_norm]

theorem la_le_sum {X : Type*} [MeasurableSpace X] {N : ℕ} (μ : Fin N → Measure X)
    (i : Fin N) : μ i ≤ ∑ l, μ l := by
  refine Measure.le_iff.2 fun s _ ↦ ?_
  rw [Measure.finsetSum_apply]
  exact Finset.single_le_sum (f := fun l ↦ μ l s) (fun _ _ ↦ by simp) (Finset.mem_univ i)

theorem la_gZ_sum {c : ℝ} (hc : 0 < c) (d C R : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (N : ℕ) (ρ : Fin N → Measure (Z k m)), Frost (∑ i, ρ i) d C →
      (∀ i, ρ i (Metric.closedBall 0 R)ᶜ = 0) → ∀ t : ℝ, 0 < t →
        ∑ i, ENNReal.ofReal (gZ c t (ρ i)) ≤ ENNReal.ofReal (G * t ^ d) := by
  obtain ⟨G, hG, hGb⟩ := la_gauss_frost (X := Z k m) hc d C
  have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
  refine ⟨G * |C * max R 1 ^ d|, by positivity, fun N ρ hρ hs t ht ↦ ?_⟩
  have hm : (∑ i, ρ i) univ ≤ ENNReal.ofReal |C * max R 1 ^ d| := by
    have h0 : (∑ i, ρ i) (Metric.closedBall 0 R)ᶜ = 0 := by
      rw [Measure.finsetSum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ hs i
    calc (∑ i, ρ i) univ
        ≤ (∑ i, ρ i) (Metric.closedBall 0 (max R 1) ∪ (Metric.closedBall 0 R)ᶜ) := by
          refine measure_mono fun x _ ↦ ?_
          by_cases hx : x ∈ Metric.closedBall (0 : Z k m) R
          · exact Or.inl (Metric.closedBall_subset_closedBall (le_max_left _ _) hx)
          · exact Or.inr hx
      _ ≤ (∑ i, ρ i) (Metric.closedBall 0 (max R 1)) +
            (∑ i, ρ i) (Metric.closedBall 0 R)ᶜ := measure_union_le _ _
      _ = (∑ i, ρ i) (Metric.closedBall 0 (max R 1)) := by rw [h0, add_zero]
      _ ≤ _ := (hρ 0 _ hR).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hi : ∀ i, ENNReal.ofReal (gZ c t (ρ i)) ≤ ENNReal.ofReal (G * t ^ d) * ρ i univ := by
    intro i
    refine (la_gZ_le (ρ i)).trans ?_
    calc ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / t ^ 2)) ∂ρ i ∂ρ i
        ≤ ∫⁻ _, ENNReal.ofReal (G * t ^ d) ∂ρ i := lintegral_mono fun z ↦
          (lintegral_mono' (la_le_sum ρ i) le_rfl).trans (hGb _ hρ z t ht)
      _ = _ := lintegral_const _
  have hG' : 0 ≤ G * t ^ d := mul_nonneg hG (Real.rpow_nonneg ht.le _)
  calc ∑ i, ENNReal.ofReal (gZ c t (ρ i))
      ≤ ∑ i, ENNReal.ofReal (G * t ^ d) * ρ i univ := Finset.sum_le_sum fun i _ ↦ hi i
    _ = ENNReal.ofReal (G * t ^ d) * (∑ i, ρ i) univ := by
        rw [← Finset.mul_sum, Measure.finsetSum_apply]
    _ ≤ ENNReal.ofReal (G * t ^ d) * ENNReal.ofReal |C * max R 1 ^ d| :=
        mul_le_mul le_rfl hm (by simp) (by simp)
    _ = _ := by
        rw [← ENNReal.ofReal_mul hG']
        congr 1
        ring

/-! ### The open estimates -/

/-- The bounds at one scale `r`: the source has mass at most `C W` and ball bound `C L^D r^d` for the
radii `L r`, `L ≥ 1`. The tests are as before. -/
structure LAScale (d h D W C R r : ℝ) {N : ℕ} (ρ : Fin N → Measure (Z k (j + 1)))
    (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))) : Prop where
  fin : ∀ i, IsFiniteMeasure (ρ i)
  ball : ∀ x, ∀ L : ℝ, 1 ≤ L →
    (∑ i, ρ i) (Metric.closedBall x (L * r)) ≤ ENNReal.ofReal (C * L ^ D * r ^ d)
  total : (∑ i, ρ i) univ ≤ ENNReal.ofReal (C * W)
  supp : ∀ i, ρ i (Metric.closedBall 0 R)ᶜ = 0
  mass : ∀ A, ∑ i, σ i A univ ≤ 1
  supp' : ∀ i A, σ i A (Metric.closedBall 0 R)ᶜ = 0
  inBox : ∀ i A, A ∉ box k (j + 1) 1 → σ i A = 0
  frost' : ∀ A, Frost ((∑ i, σ i A).map (PA A)) h C

/-- A constant for all scales. -/
noncomputable def laC (d C R : ℝ) : ℝ := |C| * (max R 1) ^ d + |C|

theorem LAData.scale {d h C R : ℝ} {N : ℕ} {ρ : Fin N → Measure (Z k (j + 1))}
    {σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))} (hD : LAData d h C R ρ σ)
    {r : ℝ} (hr : 0 < r) : LAScale d h d 1 (laC d C R) R r ρ σ := by
  have h1 : (0 : ℝ) < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h2 : 0 ≤ |C| * (max R 1) ^ d := mul_nonneg (abs_nonneg C) (Real.rpow_nonneg h1.le _)
  have h3 : C ≤ laC d C R := by unfold laC; linarith [le_abs_self C]
  refine ⟨hD.fin, fun x L hL ↦ ?_, ?_, hD.supp, hD.mass, hD.supp', hD.inBox, fun A x t ht ↦ ?_⟩
  · have hL0 : 0 < L := by linarith
    refine (hD.frost x (L * r) (mul_pos hL0 hr)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow hL0.le hr.le, mul_assoc]
    exact mul_le_mul_of_nonneg_right h3
      (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hr.le _))
  · have h4 : (∑ i, ρ i) (Metric.closedBall 0 R)ᶜ = 0 := by
      rw [Measure.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ hD.supp i
    have h5 : (∑ i, ρ i) univ ≤ (∑ i, ρ i) (Metric.closedBall 0 (max R 1)) := by
      calc (∑ i, ρ i) univ ≤ (∑ i, ρ i) (Metric.closedBall 0 R) +
            (∑ i, ρ i) (Metric.closedBall 0 R)ᶜ := by
            rw [← Set.union_compl_self (Metric.closedBall (0 : Z k (j + 1)) R)]
            exact measure_union_le _ _
        _ = (∑ i, ρ i) (Metric.closedBall 0 R) := by rw [h4, add_zero]
        _ ≤ _ := measure_mono (Metric.closedBall_subset_closedBall (le_max_left _ _))
    refine h5.trans ((hD.frost 0 _ h1).trans (ENNReal.ofReal_le_ofReal ?_))
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg h1.le d)
    unfold laC
    linarith [abs_nonneg C]
  · exact (hD.frost' A x t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht.le _)))

end KPlane
