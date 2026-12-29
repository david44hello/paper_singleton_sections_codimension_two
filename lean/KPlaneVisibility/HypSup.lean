-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LADefs

/-!
# The supremum of the projected density

Three-planes in five-dimensional space: a Sobolev bound in one variable, and the change of variables to
polar coordinates.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-! ### The Fourier transform and its Gaussian energy -/

/-- The Fourier transform of a measure on `ℝᵏ × ℝᵐ`. -/
private noncomputable def sPhi (μ : Measure (Z k m)) (p : E k × E m) : ℂ :=
  ∫ z : Z k m, Complex.exp (((inner ℝ z.1 p.1 + inner ℝ z.2 p.2 : ℝ) : ℂ) * Complex.I) ∂μ

private lemma sa_gauss_int {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable fun v : E n => Real.exp (-a * ‖v‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (a : ℂ))
    (by simpa using ha) 0 (0 : E n)).norm
  refine h.congr (ae_of_all _ fun v => ?_)
  have e : -(a : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E n) v : ℝ) : ℂ) =
      ((-a * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  change ‖Complex.exp (-(a : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E n) v : ℝ) : ℂ))‖ =
    Real.exp (-a * ‖v‖ ^ 2)
  rw [e, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma sa_gauss_fourier {n : ℕ} {a : ℝ} (ha : 0 < a) (u : E n) :
    ∫ v : E n, Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ) =
      (((Real.pi / a) ^ ((n : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (a : ℂ))
    (by simpa using ha) Complex.I u
  rw [finrank_euclideanSpace_fin] at h
  have hpi := Real.pi_pos
  have e1 : ((Real.pi : ℂ) / (a : ℂ)) ^ ((n : ℂ) / 2) =
      (((Real.pi / a) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    simp
  have e2 : Complex.exp (Complex.I ^ 2 * ((‖u‖ : ℝ) : ℂ) ^ 2 / (4 * (a : ℂ))) =
      ((Real.exp (-‖u‖ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    rw [Complex.I_sq, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [e1, e2, ← Complex.ofReal_mul] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ) =
    Complex.exp (-(a : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2 + Complex.I * ((inner ℝ u v : ℝ) : ℂ))
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Gaussian weight on the frequency space. -/
private noncomputable def gw (a : ℝ) (p : E k × E m) : ℝ :=
  Real.exp (-a * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))

private lemma gw_eq (a : ℝ) (p : E k × E m) :
    gw a p = Real.exp (-a * ‖p.1‖ ^ 2) * Real.exp (-a * ‖p.2‖ ^ 2) := by
  unfold gw
  rw [← Real.exp_add]
  congr 1
  ring

private lemma gw_pos (a : ℝ) (p : E k × E m) : 0 < gw a p := Real.exp_pos _

private lemma continuous_gw (a : ℝ) : Continuous (gw (k := k) (m := m) a) := by
  unfold gw
  fun_prop

private lemma integrable_gw {a : ℝ} (ha : 0 < a) :
    Integrable (gw (k := k) (m := m) a) (volume.prod volume) :=
  ((sa_gauss_int (n := k) ha).mul_prod (sa_gauss_int (n := m) ha)).congr
    (ae_of_all _ fun p => (gw_eq a p).symm)

/-- The character of the difference of two points, with the Gaussian weight. -/
private noncomputable def gF (a : ℝ) (q : Z k m × Z k m) (p : E k × E m) : ℂ :=
  Complex.exp (((inner ℝ (q.1.1 - q.2.1) p.1 + inner ℝ (q.1.2 - q.2.2) p.2 : ℝ) : ℂ) *
    Complex.I) * ((gw a p : ℝ) : ℂ)

private lemma continuous_gF (a : ℝ) :
    Continuous (Function.uncurry (gF (k := k) (m := m) a)) := by
  have h1 : Continuous fun x : (Z k m × Z k m) × (E k × E m) =>
      Complex.exp (((inner ℝ (x.1.1.1 - x.1.2.1) x.2.1 +
        inner ℝ (x.1.1.2 - x.1.2.2) x.2.2 : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have h2 : Continuous fun x : (Z k m × Z k m) × (E k × E m) => ((gw a x.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_gw a).comp continuous_snd)
  exact h1.mul h2

private lemma norm_gF (a : ℝ) (q : Z k m × Z k m) (p : E k × E m) : ‖gF a q p‖ = gw a p := by
  unfold gF
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gw_pos a p)]

private lemma integrable_gF {a : ℝ} (ha : 0 < a) (ν : Measure (Z k m × Z k m))
    [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (gF (k := k) (m := m) a)) (ν.prod (volume.prod volume)) := by
  have h1 : Integrable (fun _ : Z k m × Z k m => (1 : ℝ)) ν := integrable_const _
  refine (h1.mul_prod (integrable_gw ha)).mono' (continuous_gF a).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  change ‖gF a x.1 x.2‖ ≤ 1 * gw a x.2
  rw [norm_gF, one_mul]

private lemma integral_gF {a : ℝ} (ha : 0 < a) (q : Z k m × Z k m) :
    ∫ p, gF a q p ∂((volume : Measure (E k)).prod (volume : Measure (E m))) =
      (((Real.pi / a) ^ ((k : ℝ) / 2) * (Real.pi / a) ^ ((m : ℝ) / 2) *
        Real.exp (-(‖q.1.1 - q.2.1‖ ^ 2 + ‖q.1.2 - q.2.2‖ ^ 2) / (4 * a)) : ℝ) : ℂ) := by
  have e : ∀ p : E k × E m, gF a q p =
      (Complex.exp (((inner ℝ (q.1.1 - q.2.1) p.1 : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-a * ‖p.1‖ ^ 2) : ℝ) : ℂ)) *
      (Complex.exp (((inner ℝ (q.1.2 - q.2.2) p.2 : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-a * ‖p.2‖ ^ 2) : ℝ) : ℂ)) := by
    intro p
    unfold gF
    rw [gw_eq, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  rw [integral_congr_ae (ae_of_all _ e)]
  rw [integral_prod_mul
    (fun v : E k => Complex.exp (((inner ℝ (q.1.1 - q.2.1) v : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ))
    (fun v : E m => Complex.exp (((inner ℝ (q.1.2 - q.2.2) v : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ)),
    sa_gauss_fourier ha, sa_gauss_fourier ha, ← Complex.ofReal_mul]
  congr 1
  have e3 : Real.exp (-(‖q.1.1 - q.2.1‖ ^ 2 + ‖q.1.2 - q.2.2‖ ^ 2) / (4 * a)) =
      Real.exp (-‖q.1.1 - q.2.1‖ ^ 2 / (4 * a)) * Real.exp (-‖q.1.2 - q.2.2‖ ^ 2 / (4 * a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e3]
  ring

private lemma sPhi_sq (μ : Measure (Z k m)) [IsFiniteMeasure μ] (a : ℝ) (p : E k × E m) :
    ((‖sPhi μ p‖ ^ 2 * gw a p : ℝ) : ℂ) = ∫ q, gF a q p ∂(μ.prod μ) := by
  have h1 : ((‖sPhi μ p‖ : ℝ) : ℂ) ^ 2 = sPhi μ p * (starRingEnd ℂ) (sPhi μ p) :=
    (Complex.mul_conj' _).symm
  have e : ∀ q : Z k m × Z k m, gF a q p =
      Complex.exp (((inner ℝ q.1.1 p.1 + inner ℝ q.1.2 p.2 : ℝ) : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp
          (((inner ℝ q.2.1 p.1 + inner ℝ q.2.2 p.2 : ℝ) : ℂ) * Complex.I)) *
        ((gw a p : ℝ) : ℂ) := by
    intro q
    unfold gF
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
      inner_sub_left, inner_sub_left]
    congr 2
    push_cast
    ring
  rw [Complex.ofReal_mul, Complex.ofReal_pow, h1, integral_congr_ae (ae_of_all _ e),
    integral_mul_const,
    integral_prod_mul
      (fun z : Z k m =>
        Complex.exp (((inner ℝ z.1 p.1 + inner ℝ z.2 p.2 : ℝ) : ℂ) * Complex.I))
      (fun z : Z k m => (starRingEnd ℂ) (Complex.exp
        (((inner ℝ z.1 p.1 + inner ℝ z.2 p.2 : ℝ) : ℂ) * Complex.I))),
    integral_conj]
  rfl

private lemma sa_energy (μ : Measure (Z k m)) [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a) :
    ∫⁻ p, ENNReal.ofReal (‖sPhi μ p‖ ^ 2 * gw a p)
        ∂((volume : Measure (E k)).prod (volume : Measure (E m))) =
      ENNReal.ofReal ((Real.pi / a) ^ ((k : ℝ) / 2) * (Real.pi / a) ^ ((m : ℝ) / 2) *
        ∫ q : Z k m × Z k m,
          Real.exp (-(‖q.1.1 - q.2.1‖ ^ 2 + ‖q.1.2 - q.2.2‖ ^ 2) / (4 * a)) ∂(μ.prod μ)) := by
  have hint := integrable_gF (k := k) (m := m) ha (μ.prod μ)
  have hI : Integrable (fun p : E k × E m => ((‖sPhi μ p‖ ^ 2 * gw a p : ℝ) : ℂ))
      ((volume : Measure (E k)).prod (volume : Measure (E m))) :=
    hint.integral_prod_right.congr (ae_of_all _ fun p => (sPhi_sq μ a p).symm)
  have hR : Integrable (fun p : E k × E m => ‖sPhi μ p‖ ^ 2 * gw a p)
      ((volume : Measure (E k)).prod (volume : Measure (E m))) := hI.re
  rw [← ofReal_integral_eq_lintegral_ofReal hR
    (ae_of_all _ fun p => mul_nonneg (sq_nonneg _) (gw_pos a p).le)]
  congr 1
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, integral_congr_ae (ae_of_all _ (sPhi_sq μ a)),
    ← integral_integral_swap hint, integral_congr_ae (ae_of_all _ (integral_gF ha)),
    integral_complex_ofReal, integral_const_mul]

private lemma sa_energy_le (μ : Measure (Z k m)) [IsFiniteMeasure μ] {a t : ℝ} (ha : 0 < a)
    (ht : 0 < t) :
    ∫ q : Z k m × Z k m, Real.exp (-(‖q.1.1 - q.2.1‖ ^ 2 + ‖q.1.2 - q.2.2‖ ^ 2) /
        (4 * (a * t ^ 2))) ∂(μ.prod μ) ≤ gZ (1 / (4 * a)) t μ := by
  have hi1 : Integrable (fun q : Z k m × Z k m =>
      Real.exp (-(‖q.1.1 - q.2.1‖ ^ 2 + ‖q.1.2 - q.2.2‖ ^ 2) / (4 * (a * t ^ 2))))
      (μ.prod μ) := by
    have hc : Continuous fun q : Z k m × Z k m =>
        Real.exp (-(‖q.1.1 - q.2.1‖ ^ 2 + ‖q.1.2 - q.2.2‖ ^ 2) / (4 * (a * t ^ 2))) :=
      Real.continuous_exp.comp (Continuous.div_const (by fun_prop) _)
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    exact neg_nonpos.2 (by positivity)
  have hi2 : Integrable (fun q : Z k m × Z k m =>
      Real.exp (-(1 / (4 * a)) * ‖q.1 - q.2‖ ^ 2 / t ^ 2)) (μ.prod μ) := by
    have hc : Continuous fun q : Z k m × Z k m =>
        Real.exp (-(1 / (4 * a)) * ‖q.1 - q.2‖ ^ 2 / t ^ 2) :=
      Real.continuous_exp.comp (Continuous.div_const (by fun_prop) _)
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    have h0 : 0 ≤ 1 / (4 * a) * ‖q.1 - q.2‖ ^ 2 := by positivity
    linarith
  unfold gZ
  rw [← integral_prod _ hi2]
  refine integral_mono hi1 hi2 fun q => ?_
  have hmax : ‖q.1 - q.2‖ ^ 2 ≤ ‖q.1.1 - q.2.1‖ ^ 2 + ‖q.1.2 - q.2.2‖ ^ 2 := by
    have e : ‖q.1 - q.2‖ = max ‖q.1.1 - q.2.1‖ ‖q.1.2 - q.2.2‖ := rfl
    rw [e]
    rcases max_choice ‖q.1.1 - q.2.1‖ ‖q.1.2 - q.2.2‖ with h | h <;> rw [h]
    · linarith [sq_nonneg ‖q.1.2 - q.2.2‖]
    · linarith [sq_nonneg ‖q.1.1 - q.2.1‖]
  refine Real.exp_le_exp.2 ?_
  have hc0 : 0 ≤ 1 / (4 * (a * t ^ 2)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hmax hc0
  have e1 : -(‖q.1.1 - q.2.1‖ ^ 2 + ‖q.1.2 - q.2.2‖ ^ 2) / (4 * (a * t ^ 2)) =
      -(1 / (4 * (a * t ^ 2)) * (‖q.1.1 - q.2.1‖ ^ 2 + ‖q.1.2 - q.2.2‖ ^ 2)) := by ring
  have e2 : -(1 / (4 * a)) * ‖q.1 - q.2‖ ^ 2 / t ^ 2 =
      -(1 / (4 * (a * t ^ 2)) * ‖q.1 - q.2‖ ^ 2) := by
    ring
  rw [e1, e2]
  exact neg_le_neg h1

private lemma sPhi_energy (ρ : Measure (Z 3 (1 + 1))) [IsFiniteMeasure ρ] {t : ℝ} (ht : 0 < t) :
    ∫⁻ p : E 3 × E (1 + 1),
        ENNReal.ofReal (‖sPhi ρ p‖ ^ 2 * Real.exp (-(t ^ 2) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))
        ∂((volume : Measure (E 3)).prod (volume : Measure (E (1 + 1)))) ≤
      ENNReal.ofReal (Real.pi ^ (5 / 2 : ℝ) * t ^ (-5 : ℝ)) * ENNReal.ofReal (gZ (1 / 4) t ρ) := by
  have hπ := Real.pi_pos
  have h := sa_energy ρ (a := t ^ 2) (by positivity)
  have h2 := sa_energy_le ρ (a := 1) one_pos ht
  rw [one_mul, mul_one] at h2
  refine h.trans_le ?_
  have hconst : (Real.pi / t ^ 2) ^ (((3 : ℕ) : ℝ) / 2) * (Real.pi / t ^ 2) ^ (((1 + 1 : ℕ) : ℝ) / 2) =
      Real.pi ^ (5 / 2 : ℝ) * t ^ (-5 : ℝ) := by
    rw [← Real.rpow_add (by positivity), Real.div_rpow hπ.le (by positivity),
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    norm_num
  rw [hconst, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma continuous_sPhi (μ : Measure (Z k m)) [IsFiniteMeasure μ] : Continuous (sPhi μ) := by
  unfold sPhi
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro p
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro p
    exact ae_of_all _ fun z ↦ (Complex.norm_exp_ofReal_mul_I _).le
  · exact ae_of_all _ fun z ↦ by fun_prop

private lemma norm_sPhi_le (μ : Measure (Z k m)) [IsFiniteMeasure μ] (p : E k × E m) :
    ‖sPhi μ p‖ ≤ μ.real univ := by
  unfold sPhi
  refine (norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun z ↦ (Complex.norm_exp_ofReal_mul_I _).le)).trans ?_
  rw [one_mul]

/-! ### The frequency attached to a line -/

/-- The first row of a matrix with one row. -/
private noncomputable def row (w : Mat 3 1) : E 3 := WithLp.toLp 2 (w 0)

/-- The vector with first coordinate zero. -/
private noncomputable def emb (v : E 1) : E (1 + 1) := WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ v i)

/-- The frequency in `ℝ³ × ℝ²` seen by the projected density at the frequency `v`. -/
private noncomputable def frq (Q : OO 1) (w : Mat 3 1) (v : E 1) : E 3 × E (1 + 1) :=
  (-(v 0 • row w), rot Q⁻¹ (emb v))

private lemma continuous_row : Continuous row :=
  (PiLp.continuous_toLp 2 _).comp (continuous_apply (0 : Fin 1))

private lemma continuous_emb : Continuous emb := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.cases continuous_const (fun i ↦ ?_) i
  exact PiLp.continuous_apply 2 _ i

private lemma continuous_frq (Q : OO 1) :
    Continuous fun p : Mat 3 1 × E 1 ↦ frq Q p.1 p.2 := by
  refine Continuous.prodMk ?_ ?_
  · exact (((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp continuous_snd).smul
      (continuous_row.comp continuous_fst)).neg
  · exact la_cont_rot continuous_const (continuous_emb.comp continuous_snd)

private lemma norm_E1 (v : E 1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]

private lemma norm_emb (v : E 1) : ‖emb v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  change ‖(0 : ℝ)‖ ^ 2 + ∑ i : Fin 1, ‖v i‖ ^ 2 = ∑ i : Fin 1, ‖v i‖ ^ 2
  simp

private lemma norm_rot (Q : OO 1) (y : E (1 + 1)) : ‖rot Q y‖ = ‖y‖ := (orthIso Q).norm_map y

private lemma rot_rot_inv (Q : OO 1) (y : E (1 + 1)) : rot Q (rot Q⁻¹ y) = y := by
  have h := Matrix.toLpLin_mul_same (p := 2) (Q : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)
    ((Q⁻¹ : OO 1) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)
  have h1 : (Q : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) *
      ((Q⁻¹ : OO 1) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) = 1 := by
    exact congrArg Subtype.val (mul_inv_cancel Q)
  rw [h1, Matrix.toLpLin_one] at h
  exact (LinearMap.congr_fun h y).symm

private lemma inner_frq (Q : OO 1) (w : Mat 3 1) (z : Z 3 (1 + 1)) (v : E 1) :
    inner ℝ (tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1) v =
      inner ℝ z.1 (frq Q w v).1 + inner ℝ z.2 (frq Q w v).2 := by
  have h1 : inner ℝ z.2 (rot Q⁻¹ (emb v)) = inner ℝ (tailE (rot Q z.2)) v := by
    have e := (orthIso Q).inner_map_map z.2 (rot Q⁻¹ (emb v))
    change inner ℝ (rot Q z.2) (rot Q (rot Q⁻¹ (emb v))) = _ at e
    rw [← e, rot_rot_inv, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
    have e0 : inner ℝ ((rot Q z.2) 0) ((emb v) 0) = 0 := by
      change inner ℝ ((rot Q z.2) 0) (0 : ℝ) = 0
      exact inner_zero_right _
    rw [e0, zero_add]
    rfl
  have h2 : inner ℝ z.1 (-(v 0 • row w)) = -inner ℝ (Matrix.toEuclideanLin w z.1) v := by
    rw [inner_neg_right, inner_smul_right, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_one]
    have e0 : (Matrix.toEuclideanLin w z.1) 0 = ∑ l, w 0 l * z.1 l := rfl
    rw [e0, RCLike.inner_apply, conj_trivial]
    congr 2
  unfold frq
  rw [inner_sub_left, h1, h2]
  ring

/-! ### The projected density against the Fourier transform -/

private lemma hypDensity_const {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    r ^ (-((1 : ℕ) : ℝ)) * ((Real.pi / (r ^ 2 / (4 * c))) ^ (((1 : ℕ) : ℝ) / 2))⁻¹ =
      1 / √(4 * Real.pi * c) := by
  have hπ := Real.pi_pos
  have e : Real.pi / (r ^ 2 / (4 * c)) = 4 * Real.pi * c / r ^ 2 := by field_simp
  rw [e, Nat.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le,
    Real.rpow_neg_one, inv_div]
  field_simp

private lemma hypDensity_le_fourier {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (Q : OO 1) (w : Mat 3 1)
    (ρ : Measure (Z 3 (1 + 1))) [IsFiniteMeasure ρ] (b : E 1) :
    ENNReal.ofReal (hypDensity c r Q w ρ b) ≤
      ENNReal.ofReal (1 / √(4 * Real.pi * c)) *
        ∫⁻ v : E 1, ENNReal.ofReal ‖sPhi ρ (frq Q w v)‖ := by
  have hπ := Real.pi_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = r ^ 2 / (4 * c) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨T, hT⟩ : ∃ T : Z 3 (1 + 1) → E 1,
      T = fun z ↦ tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1 := ⟨_, rfl⟩
  have hTc : Continuous T := by
    rw [hT]
    exact (la_cont_tail (la_cont_rot continuous_const continuous_snd)).sub
      (la_cont_lin continuous_const continuous_fst)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (Real.pi / a) ^ (((1 : ℕ) : ℝ) / 2) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  let G : Z 3 (1 + 1) → E 1 → ℂ := fun z v ↦
    Complex.exp (((inner ℝ (b - T z) v : ℝ) : ℂ) * Complex.I) * ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ)
  have hGc : Continuous (Function.uncurry G) := by
    have h1 : Continuous fun x : Z 3 (1 + 1) × E 1 ↦ b - T x.1 :=
      continuous_const.sub (hTc.comp continuous_fst)
    have h2 : Continuous fun x : Z 3 (1 + 1) × E 1 ↦ inner ℝ (b - T x.1) x.2 :=
      h1.inner continuous_snd
    have h3 : Continuous fun x : Z 3 (1 + 1) × E 1 ↦ Real.exp (-a * ‖x.2‖ ^ 2) := by fun_prop
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h2).mul
      continuous_const)).mul (Complex.continuous_ofReal.comp h3)
  have hGn : ∀ z v, ‖G z v‖ = Real.exp (-a * ‖v‖ ^ 2) := by
    intro z v
    change ‖Complex.exp _ * _‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hGi : Integrable (Function.uncurry G) (ρ.prod (volume : Measure (E 1))) := by
    have h1 : Integrable (fun _ : Z 3 (1 + 1) ↦ (1 : ℝ)) ρ := integrable_const _
    refine (h1.mul_prod (sa_gauss_int (n := 1) ha0)).mono' hGc.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    change ‖G x.1 x.2‖ ≤ 1 * Real.exp (-a * ‖x.2‖ ^ 2)
    rw [hGn, one_mul]
  have hker : ∀ z, ((Real.exp (-c * ‖b - T z‖ ^ 2 / r ^ 2) : ℝ) : ℂ) =
      ((P⁻¹ : ℝ) : ℂ) * ∫ v, G z v := by
    intro z
    have h := sa_gauss_fourier (n := 1) ha0 (b - T z)
    change ∫ v, G z v = _ at h
    rw [h, ← hP, ← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
    congr 2
    rw [ha]
    field_simp
  have hGz : ∀ v, ‖∫ z, G z v ∂ρ‖ ≤ ‖sPhi ρ (frq Q w v)‖ := by
    intro v
    have e : ∀ z, G z v = (Complex.exp (((inner ℝ b v : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ)) * (starRingEnd ℂ) (Complex.exp
          (((inner ℝ z.1 (frq Q w v).1 + inner ℝ z.2 (frq Q w v).2 : ℝ) : ℂ) * Complex.I)) := by
      intro z
      rw [← inner_frq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      change Complex.exp (((inner ℝ (b - T z) v : ℝ) : ℂ) * Complex.I) * _ = _
      rw [inner_sub_left, hT, mul_right_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, integral_conj, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), RCLike.norm_conj]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ a * ‖v‖ ^ 2 := by positivity
    linarith
  have hr0 : 0 ≤ r ^ (-((1 : ℕ) : ℝ)) := Real.rpow_nonneg hr.le _
  have hmain : ((hypDensity c r Q w ρ b : ℝ) : ℂ) =
      ((1 / √(4 * Real.pi * c) : ℝ) : ℂ) * ∫ v, ∫ z, G z v ∂ρ := by
    have e1 : hypDensity c r Q w ρ b = r ^ (-((1 : ℕ) : ℝ)) *
        ∫ z, Real.exp (-c * ‖b - T z‖ ^ 2 / r ^ 2) ∂ρ := by rw [hT]; rfl
    rw [e1, Complex.ofReal_mul, ← integral_complex_ofReal, integral_congr_ae (ae_of_all _ hker),
      integral_const_mul, integral_integral_swap hGi, ← mul_assoc, ← Complex.ofReal_mul,
      ← hypDensity_const hc hr, ← ha, ← hP]
  have hnn : 0 ≤ hypDensity c r Q w ρ b := by
    unfold hypDensity
    exact mul_nonneg hr0 (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hK : 0 ≤ 1 / √(4 * Real.pi * c) := by positivity
  calc ENNReal.ofReal (hypDensity c r Q w ρ b)
      = ‖((hypDensity c r Q w ρ b : ℝ) : ℂ)‖ₑ := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ = ENNReal.ofReal (1 / √(4 * Real.pi * c)) * ‖∫ v, ∫ z, G z v ∂ρ‖ₑ := by
        rw [hmain, enorm_mul]
        congr 1
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK]
    _ ≤ ENNReal.ofReal (1 / √(4 * Real.pi * c)) *
        ∫⁻ v : E 1, ENNReal.ofReal ‖sPhi ρ (frq Q w v)‖ := by
        refine mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans
          (lintegral_mono fun v ↦ ?_))
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hGz v)

/-! ### The change of variables in the box -/

private lemma measurableSet_box (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) := by
  have h : box k m b = ⋂ i : Fin m, ⋂ l : Fin k, {A : Mat k m | |A i l| ≤ b} := by
    ext A; simp [box]
  rw [h]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦ ?_
  exact (isClosed_le ((continuous_apply l).comp (continuous_apply i)).abs
    continuous_const).measurableSet

private lemma volume_box_ne_top (b : ℝ) : (volume : Measure (Mat 3 1)) (box 3 1 b) ≠ ⊤ := by
  have hsub : box 3 1 b ⊆
      Set.univ.pi (fun _ : Fin 1 ↦ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-b) b)) :=
    fun w hw i _ l _ ↦ abs_le.mp (hw i l)
  refine ((measure_mono hsub).trans_lt ?_).ne
  change (Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 1 ↦ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-b) b) < ⊤
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi, Real.volume_Icc]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma measurePreserving_row :
    MeasurePreserving row (volume : Measure (Mat 3 1)) (volume : Measure (E 3)) :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp (volume_preserving_funUnique (Fin 1) (Fin 3 → ℝ))

private lemma norm_row_le {b₀ : ℝ} (hb : 0 ≤ b₀) {w : Mat 3 1} (hw : w ∈ box 3 1 b₀) :
    ‖row w‖ ≤ √3 * b₀ := by
  have h : ‖row w‖ ^ 2 ≤ (√3 * b₀) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    calc ∑ l : Fin 3, ‖row w l‖ ^ 2 ≤ ∑ _l : Fin 3, b₀ ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw 0 l) 2
      _ = 3 * b₀ ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h

private lemma lintegral_comp_smul_E {n : ℕ} {c : ℝ} (hc : c ≠ 0) (f : E n → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ B : E n, f (c • B) = ENNReal.ofReal (|c| ^ (-(n : ℝ))) * ∫⁻ ζ : E n, f ζ := by
  have hm : Measurable fun B : E n ↦ c • B := measurable_const_smul c
  rw [← lintegral_map hf hm, Measure.map_addHaar_smul _ hc, lintegral_smul_measure, smul_eq_mul,
    finrank_euclideanSpace_fin]
  congr 2
  rw [abs_inv, abs_pow, Real.rpow_neg (abs_nonneg c), Real.rpow_natCast]

private lemma lintegral_box_row {b₀ : ℝ} (hb : 0 ≤ b₀) {s : ℝ} (hs : s ≠ 0) {G : E 3 → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ w in box 3 1 b₀, G (-(s • row w)) ≤
      ENNReal.ofReal (|s| ^ (-3 : ℝ)) *
        ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * |s|), G ζ := by
  obtain ⟨F, hF⟩ : ∃ F : E 3 → ℝ≥0∞,
      F = (Metric.closedBall (0 : E 3) (√3 * b₀ * |s|)).indicator G := ⟨_, rfl⟩
  have hFm : Measurable F := by rw [hF]; exact hG.indicator measurableSet_closedBall
  have h1 : ∫⁻ w in box 3 1 b₀, G (-(s • row w)) ≤ ∫⁻ w : Mat 3 1, F ((-s) • row w) := by
    refine (setLIntegral_mono' (measurableSet_box 3 1 b₀) fun w hw ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    have hmem : (-s) • row w ∈ Metric.closedBall (0 : E 3) (√3 * b₀ * |s|) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_row_le hb hw) (abs_nonneg s)
    rw [hF, Set.indicator_of_mem hmem, neg_smul]
  have h2 : ∫⁻ w : Mat 3 1, F ((-s) • row w) = ∫⁻ x : E 3, F ((-s) • x) :=
    measurePreserving_row.lintegral_comp (hFm.comp (measurable_const_smul (-s)))
  refine h1.trans (le_of_eq ?_)
  rw [h2, lintegral_comp_smul_E (neg_ne_zero.2 hs) F hFm, abs_neg, hF,
    lintegral_indicator measurableSet_closedBall]
  norm_num

/-! ### Dyadic shells -/

private lemma tsum_ofReal_geom_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∑' n : ℕ, ENNReal.ofReal (a ^ n) ≤ ENNReal.ofReal ((1 - a)⁻¹) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ pow_nonneg ha0 n)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← tsum_geometric_of_lt_one ha0 ha1]
  exact (summable_geometric_of_lt_one ha0 ha1).sum_le_tsum s (fun n _ ↦ pow_nonneg ha0 n)

private lemma exists_dyadic_shell {x : ℝ} (hx : 1 ≤ x) :
    ∃ n : ℕ, (2 : ℝ) ^ n ≤ x ∧ x < (2 : ℝ) ^ (n + 1) := by
  classical
  have hex : ∃ m : ℕ, x < (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt x
    refine ⟨m, hm.trans_le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  let m := Nat.find hex
  have hm : x < (2 : ℝ) ^ m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hm
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hlt : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos
    exact le_of_not_gt (Nat.find_min hex hlt)
  · rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]

/-- Dyadic shell estimate for `sPhi` when `Frost ρ 3.492 C` and `ρ univ ≤ ofReal C`. -/
private lemma lintegral_dyadic_sPhi {b₀ C : ℝ} (hb : 0 < b₀) (hC : 0 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ : Measure (Z 3 (1 + 1))) [IsFiniteMeasure ρ],
      Frost ρ (3.492 : ℝ) C → ρ univ ≤ ENNReal.ofReal C →
        ∫⁻ ξ in {ξ : E (1 + 1) | 1 ≤ ‖ξ‖},
          ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ)) *
            ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
              ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume ∂volume ≤
          ENNReal.ofReal K := by
  obtain ⟨G, hG0, hG⟩ := la_gauss_frost (X := Z 3 (1 + 1)) (by norm_num : (0 : ℝ) < 1 / 4) 3.492 C
  let Kb : ℝ := 4 * (3 * b₀ ^ 2 + 1)
  let q : ℝ := (2 : ℝ)⁻¹ ^ (0.492 : ℝ)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let K : ℝ := Real.exp Kb * Real.pi ^ (5 / 2 : ℝ) * (C * G) * (1 - q)⁻¹
  refine ⟨K, by positivity, fun ρ _ hF hmass ↦ ?_⟩
  let S : ℕ → Set (E (1 + 1)) := fun n ↦ {ξ : E (1 + 1) | (2 : ℝ) ^ n ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (n + 1)}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hcov : {ξ : E (1 + 1) | 1 ≤ ‖ξ‖} ⊆ ⋃ n : ℕ, S n := by
    intro ξ hξ
    obtain ⟨n, hn1, hn2⟩ := exists_dyadic_shell hξ
    exact mem_iUnion.mpr ⟨n, hn1, hn2⟩
  have hshell : ∀ n : ℕ,
      ∫⁻ ξ in S n, ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ)) *
          ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
            ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (Real.exp Kb * Real.pi ^ (5 / 2 : ℝ) * (C * G)) * ENNReal.ofReal (q ^ n) := by
    intro n
    let t : ℝ := (2 : ℝ)⁻¹ ^ n
    have ht : 0 < t := by positivity
    have hpt : ∀ ξ ∈ S n,
        ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ)) *
          ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
            ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (Real.exp Kb * t ^ 2) *
          ∫⁻ ζ : E 3, ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2 *
            Real.exp (-(t ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2))) ∂volume := by
      intro ξ hξ
      have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hξ.1
      have hinv : ‖ξ‖ ^ (-2 : ℝ) ≤ t ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hξ_pos.le,
          Real.rpow_natCast]
        have ht1 : t⁻¹ = (2 : ℝ) ^ n := by simp [t]
        have hξ1 : t⁻¹ ≤ ‖ξ‖ := by rw [ht1]; exact hξ.1
        have hsq : t⁻¹ ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hξ1 2
        have := inv_anti₀ (by positivity) hsq
        simpa [inv_pow] using this
      have hζ_le : ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
            ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (Real.exp Kb) *
            ∫⁻ ζ : E 3, ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2 *
              Real.exp (-(t ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2))) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' measurableSet_closedBall fun ζ hζ ↦ ?_).trans
          (setLIntegral_le_lintegral _ _)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hζ
        have hξ_bd : t * ‖ξ‖ ≤ 2 := by
          have : t * (2 : ℝ) ^ (n + 1) = 2 := by
            simp only [t, pow_succ, inv_pow]
            field_simp
          linarith [mul_le_mul_of_nonneg_left hξ.2.le ht.le]
        have hζ_bd : t * ‖ζ‖ ≤ 2 * √3 * b₀ := by
          have h1 : t * ‖ζ‖ ≤ √3 * b₀ * (t * ‖ξ‖) := by
            have := mul_le_mul_of_nonneg_left hζ ht.le
            linarith
          have h2 : √3 * b₀ * (t * ‖ξ‖) ≤ √3 * b₀ * 2 :=
            mul_le_mul_of_nonneg_left hξ_bd (by positivity)
          linarith
        have hexp_le : t ^ 2 * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2) ≤ Kb := by
          have hsq1 : (t * ‖ξ‖) ^ 2 ≤ 4 := by
            have := pow_le_pow_left₀ (by positivity) hξ_bd 2
            linarith
          have hsq2 : (t * ‖ζ‖) ^ 2 ≤ 4 * (3 * b₀ ^ 2) := by
            have := pow_le_pow_left₀ (by positivity) hζ_bd 2
            have h3 : (2 * √3 * b₀) ^ 2 = 4 * (3 * b₀ ^ 2) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
            linarith
          dsimp only [Kb]
          nlinarith [show (t * ‖ξ‖) ^ 2 = t ^ 2 * ‖ξ‖ ^ 2 by ring,
            show (t * ‖ζ‖) ^ 2 = t ^ 2 * ‖ζ‖ ^ 2 by ring]
        have h1 : 1 ≤ Real.exp Kb * Real.exp (-(t ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        calc ‖sPhi ρ (ζ, ξ)‖ ^ 2 = ‖sPhi ρ (ζ, ξ)‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ‖sPhi ρ (ζ, ξ)‖ ^ 2 * (Real.exp Kb * Real.exp (-(t ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = Real.exp Kb * (‖sPhi ρ (ζ, ξ)‖ ^ 2 * Real.exp (-(t ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2))) := by
            ring
      calc ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ)) *
              ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
                ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume
          ≤ ENNReal.ofReal (t ^ 2) * (ENNReal.ofReal (Real.exp Kb) *
              ∫⁻ ζ : E 3, ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2 *
                Real.exp (-(t ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2))) ∂volume) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) hζ_le
        _ = ENNReal.ofReal (Real.exp Kb * t ^ 2) *
              ∫⁻ ζ : E 3, ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2 *
                Real.exp (-(t ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2))) ∂volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm (t ^ 2)]
    have hmeas_g : Measurable fun p : E 3 × E (1 + 1) ↦
        ENNReal.ofReal (‖sPhi ρ p‖ ^ 2 * Real.exp (-(t ^ 2) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) := by
      have hcont : Continuous fun p : E 3 × E (1 + 1) ↦
          ‖sPhi ρ p‖ ^ 2 * Real.exp (-(t ^ 2) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) :=
        ((continuous_sPhi ρ).norm.pow 2).mul
          (Real.continuous_exp.comp
            (continuous_const.mul ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2))))
      exact (ENNReal.continuous_ofReal.comp hcont).measurable
    have hgZ_bd : ENNReal.ofReal (gZ (1 / 4) t ρ) ≤ ENNReal.ofReal (C * G * t ^ (3.492 : ℝ)) := by
      calc ENNReal.ofReal (gZ (1 / 4) t ρ)
          ≤ ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-(1 / 4) * dist z w ^ 2 / t ^ 2)) ∂ρ ∂ρ :=
            la_gZ_le ρ
        _ ≤ ∫⁻ _z, ENNReal.ofReal (G * t ^ (3.492 : ℝ)) ∂ρ :=
            lintegral_mono fun z ↦ hG ρ hF z t ht
        _ = ENNReal.ofReal (G * t ^ (3.492 : ℝ)) * ρ univ := lintegral_const _
        _ ≤ ENNReal.ofReal (G * t ^ (3.492 : ℝ)) * ENNReal.ofReal C :=
            mul_le_mul' le_rfl hmass
        _ = ENNReal.ofReal (C * G * t ^ (3.492 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hprod_eq :
        ∫⁻ ξ : E (1 + 1), ∫⁻ ζ : E 3,
            ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2 * Real.exp (-(t ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2)))
            ∂volume ∂volume =
          ∫⁻ p : E 3 × E (1 + 1),
            ENNReal.ofReal (‖sPhi ρ p‖ ^ 2 * Real.exp (-(t ^ 2) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))
            ∂(volume.prod volume) := by
      rw [lintegral_prod_symm _ hmeas_g.aemeasurable]
    calc ∫⁻ ξ in S n, ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ)) *
            ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
              ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume ∂volume
        ≤ ∫⁻ ξ in S n, ENNReal.ofReal (Real.exp Kb * t ^ 2) *
            ∫⁻ ζ : E 3, ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2 *
              Real.exp (-(t ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2))) ∂volume ∂volume :=
          setLIntegral_mono' (hS_meas n) hpt
      _ ≤ ∫⁻ ξ : E (1 + 1), ENNReal.ofReal (Real.exp Kb * t ^ 2) *
            ∫⁻ ζ : E 3, ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2 *
              Real.exp (-(t ^ 2) * (‖ζ‖ ^ 2 + ‖ξ‖ ^ 2))) ∂volume ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp Kb * t ^ 2) *
            ∫⁻ p : E 3 × E (1 + 1),
              ENNReal.ofReal (‖sPhi ρ p‖ ^ 2 * Real.exp (-(t ^ 2) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))
              ∂(volume.prod volume) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod_eq]
      _ ≤ ENNReal.ofReal (Real.exp Kb * t ^ 2) *
            (ENNReal.ofReal (Real.pi ^ (5 / 2 : ℝ) * t ^ (-5 : ℝ)) *
              ENNReal.ofReal (C * G * t ^ (3.492 : ℝ))) :=
          mul_le_mul' le_rfl ((sPhi_energy ρ ht).trans (mul_le_mul' le_rfl hgZ_bd))
      _ = ENNReal.ofReal (Real.exp Kb * Real.pi ^ (5 / 2 : ℝ) * (C * G)) * ENNReal.ofReal (q ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have ht_pow : t ^ 2 * t ^ (-5 : ℝ) * t ^ (3.492 : ℝ) = q ^ n := by
            rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_add ht, ← Real.rpow_add ht,
              show (2 : ℝ) + (-5 : ℝ) + (3.492 : ℝ) = (0.492 : ℝ) by norm_num]
            dsimp only [t, q]
            rw [← Real.rpow_natCast (2 : ℝ)⁻¹ n, ← Real.rpow_mul (by norm_num),
              mul_comm (n : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          calc Real.exp Kb * t ^ 2 * (Real.pi ^ (5 / 2 : ℝ) * t ^ (-5 : ℝ) * (C * G * t ^ (3.492 : ℝ)))
              = Real.exp Kb * Real.pi ^ (5 / 2 : ℝ) * (C * G) * (t ^ 2 * t ^ (-5 : ℝ) * t ^ (3.492 : ℝ)) := by
                ring
            _ = Real.exp Kb * Real.pi ^ (5 / 2 : ℝ) * (C * G) * q ^ n := by rw [ht_pow]
  calc ∫⁻ ξ in {ξ : E (1 + 1) | 1 ≤ ‖ξ‖},
          ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ)) *
            ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
              ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume ∂volume
      ≤ ∫⁻ ξ in ⋃ n : ℕ, S n,
          ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ)) *
            ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
              ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume ∂volume :=
        lintegral_mono_set hcov
    _ ≤ ∑' n : ℕ, ∫⁻ ξ in S n,
          ENNReal.ofReal (‖ξ‖ ^ (-2 : ℝ)) *
            ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
              ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume ∂volume :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp Kb * Real.pi ^ (5 / 2 : ℝ) * (C * G)) *
          ENNReal.ofReal (q ^ n) := ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal (Real.exp Kb * Real.pi ^ (5 / 2 : ℝ) * (C * G)) *
          ∑' n : ℕ, ENNReal.ofReal (q ^ n) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp Kb * Real.pi ^ (5 / 2 : ℝ) * (C * G)) *
          ENNReal.ofReal ((1 - q)⁻¹) := mul_le_mul' le_rfl (tsum_ofReal_geom_le hq0 hq1)
    _ = ENNReal.ofReal K := by
        rw [← ENNReal.ofReal_mul (by positivity)]

/-! ### Mass one -/

/-- The integral over the cone above a frequency `ξ`, with the weight `|ξ|⁻²`. -/
private noncomputable def cone (b₀ : ℝ) (ρ : Measure (Z 3 (1 + 1))) (ξ : E (1 + 1)) : ℝ≥0∞ :=
  ({ξ' : E (1 + 1) | 1 ≤ ‖ξ'‖}).indicator
    (fun ξ' ↦ ENNReal.ofReal (‖ξ'‖ ^ (-2 : ℝ)) *
      ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ'‖),
        ENNReal.ofReal (‖sPhi ρ (ζ, ξ')‖ ^ 2) ∂volume) ξ

private lemma measurable_cone (b₀ : ℝ) (ρ : Measure (Z 3 (1 + 1))) [IsFiniteMeasure ρ] :
    Measurable (cone b₀ ρ) := by
  have hphi : Measurable fun p : E (1 + 1) × E 3 ↦ ENNReal.ofReal (‖sPhi ρ (p.2, p.1)‖ ^ 2) :=
    (ENNReal.continuous_ofReal.comp
      (((continuous_sPhi ρ).comp (continuous_snd.prodMk continuous_fst)).norm.pow 2)).measurable
  have hs : MeasurableSet {p : E (1 + 1) × E 3 | ‖p.2‖ ≤ √3 * b₀ * ‖p.1‖} :=
    (isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)).measurableSet
  have hint : Measurable fun ξ : E (1 + 1) ↦
      ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
        ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume := by
    have hrew : (fun ξ : E (1 + 1) ↦
        ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖ξ‖),
          ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) ∂volume) =
        fun ξ : E (1 + 1) ↦
          ∫⁻ ζ : E 3, ({p : E (1 + 1) × E 3 | ‖p.2‖ ≤ √3 * b₀ * ‖p.1‖}).indicator
            (fun p ↦ ENNReal.ofReal (‖sPhi ρ (p.2, p.1)‖ ^ 2)) (ξ, ζ) ∂volume := by
      funext ξ
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr fun ζ ↦ ?_
      by_cases h : ‖ζ‖ ≤ √3 * b₀ * ‖ξ‖
      · rw [Set.indicator_of_mem (by simpa [Metric.mem_closedBall, dist_zero_right] using h),
          Set.indicator_of_mem (by exact h)]
      · rw [Set.indicator_of_notMem (by simpa [Metric.mem_closedBall, dist_zero_right] using h),
          Set.indicator_of_notMem (by exact h)]
    rw [hrew]
    exact (hphi.indicator hs).lintegral_prod_right'
  have hpow : Measurable fun ξ' : E (1 + 1) ↦ ENNReal.ofReal (‖ξ'‖ ^ (-2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_norm.pow_const (-2 : ℝ))
  exact (hpow.mul hint).indicator (isClosed_le continuous_const continuous_norm).measurableSet

/-- The part of the frequency side with `|v| ≥ 1`. -/
private noncomputable def big (ρ : Measure (Z 3 (1 + 1))) (Q : OO 1) (w : Mat 3 1) (v : E 1) : ℝ≥0∞ :=
  ({v' : E 1 | 1 ≤ ‖v'‖}).indicator
    (fun v' ↦ ENNReal.ofReal (‖v'‖ ^ 2) * ENNReal.ofReal (‖sPhi ρ (frq Q w v')‖ ^ 2)) v

private lemma measurable_big (ρ : Measure (Z 3 (1 + 1))) [IsFiniteMeasure ρ] (Q : OO 1) :
    Measurable (Function.uncurry (big ρ Q)) := by
  have h1 : Measurable fun p : Mat 3 1 × E 1 ↦
      ENNReal.ofReal (‖p.2‖ ^ 2) * ENNReal.ofReal (‖sPhi ρ (frq Q p.1 p.2)‖ ^ 2) :=
    (ENNReal.continuous_ofReal.comp (continuous_snd.norm.pow 2)).measurable.mul
      (ENNReal.continuous_ofReal.comp
        (((continuous_sPhi ρ).comp (continuous_frq Q)).norm.pow 2)).measurable
  have hs : MeasurableSet {p : Mat 3 1 × E 1 | 1 ≤ ‖p.2‖} :=
    (isClosed_le continuous_const continuous_snd.norm).measurableSet
  exact h1.indicator hs

private lemma lintegral_swap_box {b₀ : ℝ} (g : Mat 3 1 → E 1 → ℝ≥0∞)
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ w in box 3 1 b₀, ∫⁻ v, g w v = ∫⁻ v, ∫⁻ w in box 3 1 b₀, g w v :=
  lintegral_lintegral_swap hg.aemeasurable

private lemma norm_sPhi_split (ρ : Measure (Z 3 (1 + 1))) [IsFiniteMeasure ρ] {C : ℝ}
    (hC : ρ.real univ ≤ C) (Q : OO 1) (w : Mat 3 1) (v : E 1) :
    ENNReal.ofReal ‖sPhi ρ (frq Q w v)‖ ≤
      ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(2 : ℝ) / 2)) +
        (Metric.closedBall (0 : E 1) 1).indicator (fun _ ↦ ENNReal.ofReal (C ^ 2)) v +
        big ρ Q w v := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ‖sPhi ρ (frq Q w v)‖ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact norm_nonneg _
  have hxC : x ≤ C := by rw [hx]; exact (norm_sPhi_le ρ _).trans hC
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ‖v‖ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact norm_nonneg _
  have hp : (1 + s ^ 2) ^ (-(2 : ℝ) / 2) = (1 + s ^ 2)⁻¹ := by
    rw [neg_div, div_self two_ne_zero, Real.rpow_neg_one]
  have hq : 0 < 1 + s ^ 2 := by positivity
  have hq1 : (1 + s ^ 2) * (1 + s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  have hq2 : 0 < (1 + s ^ 2)⁻¹ := inv_pos.2 hq
  have hamgm : x ≤ (1 + s ^ 2)⁻¹ + (1 + s ^ 2) / 2 * x ^ 2 := by
    nlinarith [mul_nonneg hq2.le (sq_nonneg ((1 + s ^ 2) * x - 1)), sq_nonneg x]
  rw [← hx, ← hs, hp]
  rcases le_total s 1 with h | h
  · have hv : v ∈ Metric.closedBall (0 : E 1) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, ← hs]; exact h
    rw [Set.indicator_of_mem hv, ← ENNReal.ofReal_add hq2.le (sq_nonneg C)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
    have h1 : (1 + s ^ 2) / 2 ≤ 1 := by nlinarith
    have h2 : x ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hx0 hxC 2
    nlinarith [sq_nonneg x]
  · have hv : v ∈ {v' : E 1 | 1 ≤ ‖v'‖} := by change 1 ≤ ‖v‖; rw [← hs]; exact h
    have hb : big ρ Q w v = ENNReal.ofReal (s ^ 2 * x ^ 2) := by
      unfold big
      rw [Set.indicator_of_mem hv, ← hx, ← hs, ENNReal.ofReal_mul (sq_nonneg s)]
    rw [hb, add_right_comm, ← ENNReal.ofReal_add hq2.le (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
    have h1 : (1 + s ^ 2) / 2 ≤ s ^ 2 := by nlinarith
    nlinarith [sq_nonneg x]

private lemma lintegral_big_box {b₀ : ℝ} (hb : 0 ≤ b₀) (ρ : Measure (Z 3 (1 + 1)))
    [IsFiniteMeasure ρ] (Q : OO 1) (v : E 1) :
    ∫⁻ w in box 3 1 b₀, big ρ Q w v ≤
      ENNReal.ofReal ‖v‖ *
        cone b₀ ρ (rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ v i))) := by
  change _ ≤ ENNReal.ofReal ‖v‖ * cone b₀ ρ (rot Q⁻¹ (emb v))
  by_cases hv : 1 ≤ ‖v‖
  · have hv' : v ∈ {v' : E 1 | 1 ≤ ‖v'‖} := hv
    obtain ⟨ξ, hξ⟩ : ∃ ξ : E (1 + 1), ξ = rot Q⁻¹ (emb v) := ⟨_, rfl⟩
    have hn : ‖ξ‖ = ‖v‖ := by rw [hξ, norm_rot, norm_emb]
    have hξ' : ξ ∈ {ξ' : E (1 + 1) | 1 ≤ ‖ξ'‖} := by change 1 ≤ ‖ξ‖; rw [hn]; exact hv
    have h0 : 0 < ‖v‖ := by linarith
    have hs : v 0 ≠ 0 := by
      intro h
      rw [norm_E1, h, abs_zero] at h0
      exact lt_irrefl _ h0
    have hG : Measurable fun ζ : E 3 ↦ ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) :=
      (ENNReal.continuous_ofReal.comp
        (((continuous_sPhi ρ).comp (continuous_id.prodMk continuous_const)).norm.pow 2)).measurable
    have h1 := lintegral_box_row hb hs hG
    rw [← norm_E1] at h1
    have e : ∀ w, big ρ Q w v = ENNReal.ofReal (‖v‖ ^ 2) *
        ENNReal.ofReal (‖sPhi ρ (-(v 0 • row w), ξ)‖ ^ 2) := by
      intro w
      unfold big
      rw [Set.indicator_of_mem hv', hξ]
      rfl
    have hc : cone b₀ ρ ξ = ENNReal.ofReal (‖v‖ ^ (-2 : ℝ)) *
        ∫⁻ ζ in Metric.closedBall (0 : E 3) (√3 * b₀ * ‖v‖),
          ENNReal.ofReal (‖sPhi ρ (ζ, ξ)‖ ^ 2) := by
      unfold cone
      rw [Set.indicator_of_mem hξ', hn]
    rw [← hξ, hc, lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_add h0]
    nth_rewrite 2 [← Real.rpow_one ‖v‖]
    rw [← Real.rpow_add h0]
    norm_num
  · have hv' : v ∉ {v' : E 1 | 1 ≤ ‖v'‖} := hv
    have e : ∀ w, big ρ Q w v = 0 := fun w ↦ Set.indicator_of_notMem hv' _
    rw [lintegral_congr e, lintegral_zero]
    exact bot_le

private lemma lintegral_big_le {b₀ C : ℝ} (hb : 0 < b₀) (hC : 0 < C) :
    ∃ K : ℝ, ∀ (ρ : Measure (Z 3 (1 + 1))) [IsFiniteMeasure ρ],
      Frost ρ (3.492 : ℝ) C → ρ univ ≤ ENNReal.ofReal C →
        ∫⁻ Q, ∫⁻ w in box 3 1 b₀, ∫⁻ v, big ρ Q w v ∂volume ∂volume ∂haarO (1 + 1) ≤
          ENNReal.ofReal K := by
  obtain ⟨Cpol, hCpol, hpol⟩ := hyperplane_polar (j := 1) le_rfl
  obtain ⟨Kdy, hKdy0, hdy⟩ := lintegral_dyadic_sPhi hb hC
  refine ⟨Cpol * Kdy, fun ρ _ hF hmass ↦ ?_⟩
  have hswap : ∀ Q : OO 1,
      ∫⁻ w in box 3 1 b₀, ∫⁻ v, big ρ Q w v ∂volume ∂volume =
        ∫⁻ v, ∫⁻ w in box 3 1 b₀, big ρ Q w v ∂volume ∂volume := by
    intro Q
    exact lintegral_swap_box (big ρ Q) (measurable_big ρ Q)
  have hcone : ∫⁻ ξ, cone b₀ ρ ξ ≤ ENNReal.ofReal Kdy := by
    refine le_trans (le_of_eq ?_) (hdy ρ hF hmass)
    exact lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet _
  calc ∫⁻ Q, ∫⁻ w in box 3 1 b₀, ∫⁻ v, big ρ Q w v ∂volume ∂volume ∂haarO (1 + 1)
      = ∫⁻ Q, ∫⁻ v, ∫⁻ w in box 3 1 b₀, big ρ Q w v ∂volume ∂volume ∂haarO (1 + 1) :=
        lintegral_congr hswap
    _ ≤ ∫⁻ Q, ∫⁻ v : E 1, ENNReal.ofReal ‖v‖ *
          cone b₀ ρ (rot Q⁻¹ (WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ v i))) ∂volume
            ∂haarO (1 + 1) :=
        lintegral_mono fun Q ↦ lintegral_mono fun v ↦ lintegral_big_box hb.le ρ Q v
    _ = ENNReal.ofReal Cpol * ∫⁻ ξ, cone b₀ ρ ξ := hpol _ (measurable_cone b₀ ρ)
    _ ≤ ENNReal.ofReal Cpol * ENNReal.ofReal Kdy := mul_le_mul' le_rfl hcone
    _ = ENNReal.ofReal (Cpol * Kdy) := (ENNReal.ofReal_mul hCpol.le).symm

/-- The case `W = 1`. -/
private lemma hypDensity_sup_one {c b₀ C : ℝ} (hc : 0 < c) (hb : 0 < b₀) (hC : 0 < C) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (ρ : Measure (Z 3 (1 + 1))) [IsFiniteMeasure ρ],
      Frost ρ (3.492 : ℝ) C → ρ univ ≤ ENNReal.ofReal C → ∀ r : ℝ, 0 < r →
        ∫⁻ Q, ∫⁻ w in box 3 1 b₀, ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w ρ b) ∂volume
          ∂haarO (1 + 1) ≤ B := by
  obtain ⟨K, hK⟩ := lintegral_big_le hb hC
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0∞, S = (∫⁻ v : E 1, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(2 : ℝ) / 2))) +
      ∫⁻ v : E 1, (Metric.closedBall (0 : E 1) 1).indicator (fun _ ↦ ENNReal.ofReal (C ^ 2)) v :=
    ⟨_, rfl⟩
  have hS_top : S ≠ ⊤ := by
    rw [hS]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · have h := integrable_rpow_neg_one_add_norm_sq (E := E 1) (μ := volume) (r := 2)
        (by rw [finrank_euclideanSpace_fin]; norm_num)
      exact h.lintegral_lt_top.ne
    · rw [lintegral_indicator_const measurableSet_closedBall]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0∞, V = (volume : Measure (Mat 3 1)) (box 3 1 b₀) := ⟨_, rfl⟩
  have hV_top : V ≠ ⊤ := by rw [hV]; exact volume_box_ne_top b₀
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0∞, L = ENNReal.ofReal (1 / √(4 * Real.pi * c)) := ⟨_, rfl⟩
  have hL_top : L ≠ ⊤ := by rw [hL]; exact ENNReal.ofReal_ne_top
  refine ⟨L * (S * V + ENNReal.ofReal K), ENNReal.mul_ne_top hL_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hS_top hV_top, ENNReal.ofReal_ne_top⟩), fun ρ _ hF hmass r hr ↦ ?_⟩
  have hρ : ρ.real univ ≤ C := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    rwa [ENNReal.toReal_ofReal hC.le] at h
  have hsup : ∀ (Q : OO 1) (w : Mat 3 1),
      ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w ρ b) ≤ L * (S + ∫⁻ v, big ρ Q w v) := by
    intro Q w
    refine iSup_le fun b ↦ (hypDensity_le_fourier hc hr Q w ρ b).trans ?_
    rw [← hL]
    refine mul_le_mul' le_rfl ((lintegral_mono fun v ↦ norm_sPhi_split ρ hρ Q w v).trans ?_)
    have m1 : Measurable fun v : E 1 ↦ ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(2 : ℝ) / 2)) := by
      fun_prop
    have m2 : Measurable fun v : E 1 ↦
        (Metric.closedBall (0 : E 1) 1).indicator (fun _ ↦ ENNReal.ofReal (C ^ 2)) v :=
      measurable_const.indicator measurableSet_closedBall
    refine le_of_eq ((lintegral_add_left (m1.add m2) _).trans ?_)
    rw [hS]
    exact congrArg₂ (· + ·) (lintegral_add_left m1 _) rfl
  calc ∫⁻ Q, ∫⁻ w in box 3 1 b₀, ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w ρ b) ∂volume
          ∂haarO (1 + 1)
      ≤ ∫⁻ Q, ∫⁻ w in box 3 1 b₀, L * (S + ∫⁻ v, big ρ Q w v ∂volume) ∂volume ∂haarO (1 + 1) :=
        lintegral_mono fun Q ↦ lintegral_mono fun w ↦ hsup Q w
    _ = L * (S * V + ∫⁻ Q, ∫⁻ w in box 3 1 b₀, ∫⁻ v, big ρ Q w v ∂volume ∂volume
          ∂haarO (1 + 1)) := by
        have h1 : ∀ Q : OO 1, ∫⁻ w in box 3 1 b₀, L * (S + ∫⁻ v, big ρ Q w v ∂volume) ∂volume =
            L * (S * V + ∫⁻ w in box 3 1 b₀, ∫⁻ v, big ρ Q w v ∂volume ∂volume) := by
          intro Q
          rw [lintegral_const_mul' _ _ hL_top, lintegral_add_left measurable_const,
            setLIntegral_const, ← hV]
        rw [lintegral_congr h1, lintegral_const_mul' _ _ hL_top, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ L * (S * V + ENNReal.ofReal K) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (hK ρ hF hmass))

private lemma hypDensity_smul (c r : ℝ) (Q : OO 1) (w : Mat 3 1) (ρ : Measure (Z 3 (1 + 1)))
    {s : ℝ} (hs : 0 ≤ s) (b : E 1) :
    hypDensity c r Q w (ENNReal.ofReal s • ρ) b = s * hypDensity c r Q w ρ b := by
  unfold hypDensity
  rw [integral_smul_measure, ENNReal.toReal_ofReal hs, smul_eq_mul]
  ring

/-- The supremum of the projected density in dimension one is integrable, linearly in the mass. -/
theorem hypDensity_sup {c b₀ C R : ℝ} (hc : 0 < c) (hb : 0 < b₀) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (W : ℝ), 1 ≤ W → ∀ (ρ : Measure (Z 3 (1 + 1))) [IsFiniteMeasure ρ],
      Frost ρ (3.492 : ℝ) (C * W) → ρ univ ≤ ENNReal.ofReal (C * W) →
      ρ (Metric.closedBall 0 R)ᶜ = 0 → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∫⁻ Q, ∫⁻ w in box 3 1 b₀, ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w ρ b) ∂volume
          ∂haarO (1 + 1) ≤ ENNReal.ofReal (C' * W) := by
  by_cases hC : C ≤ 0
  · refine ⟨0, le_rfl, fun W hW ρ _ _ hmass _ r _ _ ↦ ?_⟩
    have hρ0 : ρ = 0 := by
      refine Measure.measure_univ_eq_zero.mp (le_antisymm (hmass.trans_eq ?_) bot_le)
      exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hC (by linarith))
    subst hρ0
    simp [hypDensity]
  · rw [not_le] at hC
    obtain ⟨B, hB, h1⟩ := hypDensity_sup_one hc hb hC
    refine ⟨B.toReal, ENNReal.toReal_nonneg, fun W hW ρ _ hF hmass _ r hr _ ↦ ?_⟩
    have hW0 : 0 < W := lt_of_lt_of_le zero_lt_one hW
    obtain ⟨μ, hμ⟩ : ∃ μ : Measure (Z 3 (1 + 1)), μ = ENNReal.ofReal W⁻¹ • ρ := ⟨_, rfl⟩
    have hμa : ∀ s, μ s = ENNReal.ofReal W⁻¹ * ρ s := fun s ↦ by
      rw [hμ, smul_apply, smul_eq_mul]
    have : IsFiniteMeasure μ :=
      ⟨by rw [hμa]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ univ)⟩
    have hFμ : Frost μ (3.492 : ℝ) C := by
      intro x t ht
      rw [hμa]
      refine (mul_le_mul' le_rfl (hF x t ht)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have hmassμ : μ univ ≤ ENNReal.ofReal C := by
      rw [hμa]
      refine (mul_le_mul' le_rfl hmass).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have hsup : ∀ (Q : OO 1) (w : Mat 3 1),
        ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w ρ b) ≤
          ENNReal.ofReal W * ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w μ b) := by
      intro Q w
      refine iSup_le fun b ↦ ?_
      have e : hypDensity c r Q w ρ b = W * hypDensity c r Q w μ b := by
        rw [hμ, hypDensity_smul c r Q w ρ (inv_nonneg.mpr hW0.le) b, ← mul_assoc,
          mul_inv_cancel₀ hW0.ne', one_mul]
      rw [e, ENNReal.ofReal_mul hW0.le]
      exact mul_le_mul' le_rfl (le_iSup (fun b' ↦ ENNReal.ofReal (hypDensity c r Q w μ b')) b)
    calc ∫⁻ Q, ∫⁻ w in box 3 1 b₀, ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w ρ b) ∂volume
            ∂haarO (1 + 1)
        ≤ ∫⁻ Q, ∫⁻ w in box 3 1 b₀, ENNReal.ofReal W *
            ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w μ b) ∂volume ∂haarO (1 + 1) :=
          lintegral_mono fun Q ↦ lintegral_mono fun w ↦ hsup Q w
      _ = ENNReal.ofReal W * ∫⁻ Q, ∫⁻ w in box 3 1 b₀,
            ⨆ b : E 1, ENNReal.ofReal (hypDensity c r Q w μ b) ∂volume ∂haarO (1 + 1) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun Q ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal W * B := mul_le_mul' le_rfl (h1 μ hFμ hmassμ r hr)
      _ = ENNReal.ofReal (B.toReal * W) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB, mul_comm]

end KPlane
