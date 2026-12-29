-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep6_StartExp
public import SingletonRect.MatchStep4_GWZSep
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Proposition 2.1 Step 7: 3-Plane Shear Flag, `L²` Density, Truncation, and Plancherel Bounds

Implements the 3-plane projection and truncation step of Section 2 of the companion singleton-rectangle paper (`refine:matching`):
1. **3-plane shear flag** (`splitZ`, `pack3`, `shearA`, `projC`, `liftC`) for `k = k' + 1 ≥ 2`:
   - `projC c (PA (pack3 r B2) (splitZ k' x)) = PA (shearA r c B2) x`.
   - `gZ c t (μ.map (splitZ k')) = gZ c t μ`.
   - For fixed `r : E k'`, `(c, B2) ↦ shearA r c B2` is measure-preserving on `E 2 × Mat k' 2 → Mat (k' + 1) 2`.
   - Frequency fiber averaging: `∫⁻ c in [-b, b]^2, F (liftC c ξ) ≤ ofReal (2 * b * √2 / ‖ξ‖) * ∫⁻ τ, F (τ, ξ₀, ξ₁)`.
2. **3D `L²` density & truncation Plancherel bounds `(2.4)`–`(2.5)`:**
   - Using `KPlane.lintegral_SE_le` at `m = 3` and `MeasureTheory.Lp.norm_fourier_eq`, builds the `L²`
     density `g_M` of `(μ'.map (splitZ k')).map (PA M)` and proves the truncation contraction
     Plancherel estimate for `h_M = min(g_M, M)` via cube-averaged translation differences.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators FourierTransform

namespace SingletonRect.MatchHelpers

open KPlane

/-! ### Part 1: Explicit 3-plane shear flag `A = [c | B2 - c rᵀ]` -/

/-- Canonical coordinate equivalence `Z (k' + 1) 2 ≃L[ℝ] Z k' 3` moving `y 0` to `u 0`. -/
def splitZ (k' : ℕ) : Z (k' + 1) 2 ≃L[ℝ] Z k' 3 where
  toFun x :=
    (WithLp.toLp 2 (fun j : Fin k' ↦ x.1 j.succ),
     WithLp.toLp 2 (Fin.cases (x.1 0) (fun i : Fin 2 ↦ x.2 i)))
  invFun p :=
    (WithLp.toLp 2 (Fin.cases (p.2 0) (fun j : Fin k' ↦ p.1 j)),
     WithLp.toLp 2 (fun i : Fin 2 ↦ p.2 i.succ))
  map_add' x y := by
    refine Prod.ext (by ext j; simp) (by ext i; refine Fin.cases ?_ (fun a ↦ ?_) i <;> simp)
  map_smul' c x := by
    refine Prod.ext (by ext j; simp) (by ext i; refine Fin.cases ?_ (fun a ↦ ?_) i <;> simp)
  left_inv x := by
    refine Prod.ext ?_ (by ext i; simp)
    ext j; refine Fin.cases ?_ (fun a ↦ ?_) j <;> simp
  right_inv p := by
    refine Prod.ext (by ext j; simp) ?_
    ext i; refine Fin.cases ?_ (fun a ↦ ?_) i <;> simp
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (PiLp.continuous_apply 2 _ j.succ).comp continuous_fst)
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      refine Fin.cases ?_ (fun a ↦ ?_) i
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      · exact (PiLp.continuous_apply 2 _ a).comp continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      refine Fin.cases ?_ (fun a ↦ ?_) j
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
      · exact (PiLp.continuous_apply 2 _ a).comp continuous_fst
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i.succ).comp continuous_snd)

/-- `splitZ k'` preserves the full Euclidean squared distance `‖x.1 - y.1‖² + ‖x.2 - y.2‖²`. -/
lemma splitZ_dist_sq (k' : ℕ) (x y : Z (k' + 1) 2) :
    ‖(splitZ k' x).1 - (splitZ k' y).1‖ ^ 2 + ‖(splitZ k' x).2 - (splitZ k' y).2‖ ^ 2 =
      ‖x.1 - y.1‖ ^ 2 + ‖x.2 - y.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [splitZ, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_succ (f := fun j : Fin (k' + 1) ↦ (x.1 j - y.1 j) ^ 2),
    Fin.sum_univ_succ (f := fun i : Fin 3 ↦ _)]
  simp only [Fin.cases_zero, Fin.cases_succ]
  ring

/-- `splitZ k'` satisfies `‖x - y‖ ^ 2 / 2 ≤ ‖splitZ k' x - splitZ k' y‖ ^ 2`. -/
lemma splitZ_dist_sq_ge (k' : ℕ) (x y : Z (k' + 1) 2) :
    ‖x - y‖ ^ 2 / 2 ≤ ‖splitZ k' x - splitZ k' y‖ ^ 2 := by
  have h1 : ‖x - y‖ ^ 2 ≤ ‖x.1 - y.1‖ ^ 2 + ‖x.2 - y.2‖ ^ 2 := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_def]
    split_ifs <;> linarith [sq_nonneg ‖x.1 - y.1‖, sq_nonneg ‖x.2 - y.2‖]
  have h2 : ‖(splitZ k' x).1 - (splitZ k' y).1‖ ^ 2 + ‖(splitZ k' x).2 - (splitZ k' y).2‖ ^ 2 ≤
      2 * ‖splitZ k' x - splitZ k' y‖ ^ 2 := by
    have ha : ‖(splitZ k' x).1 - (splitZ k' y).1‖ ≤ ‖splitZ k' x - splitZ k' y‖ := le_max_left _ _
    have hb : ‖(splitZ k' x).2 - (splitZ k' y).2‖ ≤ ‖splitZ k' x - splitZ k' y‖ := le_max_right _ _
    nlinarith [norm_nonneg ((splitZ k' x).1 - (splitZ k' y).1),
      norm_nonneg ((splitZ k' x).2 - (splitZ k' y).2), norm_nonneg (splitZ k' x - splitZ k' y)]
  linarith [splitZ_dist_sq k' x y]

/-- `gZ c t (μ.map (splitZ k')) ≤ gZ (c / 2) t μ` for `0 ≤ c`. -/
lemma gZ_map_splitZ_le (k' : ℕ) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) (μ : Measure (Z (k' + 1) 2))
    [IsFiniteMeasure μ] :
    gZ c t (μ.map (splitZ k')) ≤ gZ (c / 2) t μ := by
  unfold gZ
  have hm : Measurable (splitZ k') := (splitZ k').continuous.measurable
  haveI : IsFiniteMeasure (μ.map (splitZ k')) := Measure.isFiniteMeasure_map μ (splitZ k')
  have h1 : ∀ a : Z k' 3,
      ∫ b, Real.exp (-c * ‖a - b‖ ^ 2 / t ^ 2) ∂(μ.map (splitZ k')) =
      ∫ y, Real.exp (-c * ‖a - splitZ k' y‖ ^ 2 / t ^ 2) ∂μ := by
    intro a
    exact integral_map hm.aemeasurable (by fun_prop : Continuous fun b : Z k' 3 ↦
      Real.exp (-c * ‖a - b‖ ^ 2 / t ^ 2)).aestronglyMeasurable
  simp_rw [h1]
  have hc_outer : Continuous fun a : Z k' 3 ↦
      ∫ y, Real.exp (-c * ‖a - splitZ k' y‖ ^ 2 / t ^ 2) ∂μ := by
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · intro a; exact (by fun_prop : Continuous fun y : Z (k' + 1) 2 ↦
        Real.exp (-c * ‖a - splitZ k' y‖ ^ 2 / t ^ 2)).aestronglyMeasurable
    · intro a; refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)) (sq_nonneg t)
    · exact ae_of_all _ fun y ↦ by fun_prop
  rw [integral_map hm.aemeasurable hc_outer.aestronglyMeasurable]
  have hint_lhs : Integrable (fun x : Z (k' + 1) 2 ↦
      ∫ y, Real.exp (-c * ‖splitZ k' x - splitZ k' y‖ ^ 2 / t ^ 2) ∂μ) μ :=
    Integrable.of_bound (hc_outer.comp (splitZ k').continuous).aestronglyMeasurable (μ.real univ)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
        calc ∫ y, Real.exp (-c * ‖splitZ k' x - splitZ k' y‖ ^ 2 / t ^ 2) ∂μ
            ≤ ∫ _y, (1 : ℝ) ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
              (integrable_const 1) (ae_of_all _ fun y ↦ Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)) (sq_nonneg t)))
          _ = μ.real univ := by simp)
  have hc_rhs : Continuous fun x : Z (k' + 1) 2 ↦
      ∫ y, Real.exp (-(c / 2) * ‖x - y‖ ^ 2 / t ^ 2) ∂μ := by
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · intro x; exact (by fun_prop : Continuous fun y : Z (k' + 1) 2 ↦
        Real.exp (-(c / 2) * ‖x - y‖ ^ 2 / t ^ 2)).aestronglyMeasurable
    · intro x; refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg t)
    · exact ae_of_all _ fun y ↦ by fun_prop
  have hint_rhs : Integrable (fun x : Z (k' + 1) 2 ↦
      ∫ y, Real.exp (-(c / 2) * ‖x - y‖ ^ 2 / t ^ 2) ∂μ) μ :=
    Integrable.of_bound hc_rhs.aestronglyMeasurable (μ.real univ)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
        calc ∫ y, Real.exp (-(c / 2) * ‖x - y‖ ^ 2 / t ^ 2) ∂μ
            ≤ ∫ _y, (1 : ℝ) ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
              (integrable_const 1) (ae_of_all _ fun y ↦ Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg t)))
          _ = μ.real univ := by simp)
  refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) ?_ (ae_of_all _ fun y ↦ ?_)
  · exact Integrable.of_bound (by fun_prop : Continuous fun y : Z (k' + 1) 2 ↦
      Real.exp (-(c / 2) * ‖x - y‖ ^ 2 / t ^ 2)).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg t))
  · apply Real.exp_le_exp.mpr
    have hge := splitZ_dist_sq_ge k' x y
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg t)

/-- Pack row `r : E k'` and `B2 : Mat k' 2` into a `3 × k'` matrix `Mat k' 3`. -/
def pack3 {k' : ℕ} (r : E k') (B2 : Mat k' 2) : Mat k' 3 :=
  Matrix.of fun (i : Fin 3) (j : Fin k') ↦ Fin.cases (r j) (fun a : Fin 2 ↦ B2 a j) i

/-- Shear matrix `A = [c | B2 - c rᵀ] : Mat (k' + 1) 2`. -/
def shearA {k' : ℕ} (r : E k') (c : E 2) (B2 : Mat k' 2) : Mat (k' + 1) 2 :=
  Matrix.of fun (i : Fin 2) (j : Fin (k' + 1)) ↦
    Fin.cases (c i) (fun a : Fin k' ↦ B2 i a - c i * r a) j

/-- Projection `π_c : E 3 → E 2`, `(u₀, u₁, u₂) ↦ (u₁ - c₀ u₀, u₂ - c₁ u₀)`. -/
def projC (c : E 2) (u : E 3) : E 2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ u i.succ - c i * u 0

/-- Dual frequency lift `liftC c ξ = (-⟨c, ξ⟩, ξ₀, ξ₁) ∈ E 3`. -/
def liftC (c : E 2) (ξ : E 2) : E 3 :=
  WithLp.toLp 2 (Fin.cases (-(inner ℝ c ξ)) (fun i : Fin 2 ↦ ξ i))

lemma continuous_projC (c : E 2) : Continuous (projC c) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact (PiLp.continuous_apply 2 _ i.succ).sub (continuous_const.mul (PiLp.continuous_apply 2 _ 0))

lemma continuous_pack3 {k' : ℕ} : Continuous (fun p : E k' × Mat k' 2 ↦ pack3 p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  refine Fin.cases ?_ (fun a ↦ ?_) i
  · exact (PiLp.continuous_apply 2 _ j).comp continuous_fst
  · exact continuous_snd.matrix_elem a j

lemma continuous_shearA_fixed {k' : ℕ} (r : E k') :
    Continuous (fun p : E 2 × Mat k' 2 ↦ shearA r p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  refine Fin.cases ?_ (fun a ↦ ?_) j
  · exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
  · exact (continuous_snd.matrix_elem i a).sub
      (((PiLp.continuous_apply 2 _ i).comp continuous_fst).mul continuous_const)

/-- Exact factorization `π_c ∘ PA(pack3 r B2) ∘ splitZ = PA(shearA r c B2)`. -/
lemma projC_comp_PA_pack3 {k' : ℕ} (r : E k') (c : E 2) (B2 : Mat k' 2) (x : Z (k' + 1) 2) :
    projC c (PA (pack3 r B2) (splitZ k' x)) = PA (shearA r c B2) x := by
  ext i
  simp only [projC, PA, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, splitZ, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, pack3, shearA, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin k',
      B2 i j * x.1 j.succ - c i * (r j * x.1 j.succ) = (B2 i j - c i * r j) * x.1 j.succ :=
    fun j ↦ by ring
  simp_rw [← hterm]
  rw [Finset.sum_sub_distrib]
  have hmul : c i * ∑ j : Fin k', r j * x.1 j.succ = ∑ j : Fin k', c i * r j * x.1 j.succ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [mul_sub, hmul]; ring

/-- Dual inner-product identity: `⟨projC c u, ξ⟩ = ⟨u, liftC c ξ⟩`. -/
lemma inner_projC_eq {u : E 3} {c2 ξ : E 2} :
    inner ℝ (projC c2 u) ξ = inner ℝ u (liftC c2 ξ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
  simp only [projC, liftC, h1, h2, Fin.cases_zero, Fin.cases_succ, RCLike.inner_apply, conj_trivial,
    PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Fourier restriction identity for `projC c`: `charFun (ν.map (projC c)) ξ = charFun ν (liftC c ξ)`. -/
lemma charFun_map_projC (ν : Measure (E 3)) [IsFiniteMeasure ν] (c ξ : E 2) :
    charFun (ν.map (projC c)) ξ = charFun ν (liftC c ξ) := by
  rw [charFun_apply, charFun_apply, integral_map (continuous_projC c).measurable.aemeasurable
    (by fun_prop : Continuous fun w : E 2 ↦ Complex.exp ((inner ℝ w ξ : ℝ) * Complex.I)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [inner_projC_eq]

/-- Frequency norm equivalence: `‖ξ‖ ≤ ‖liftC c ξ‖ ≤ √(1 + 2 * b^2) * ‖ξ‖` for `c ∈ [-b, b]^2`. -/
lemma norm_liftC_bounds {b : ℝ} (hb : 0 ≤ b) {c : E 2} (hc : ∀ i, |c i| ≤ b) (ξ : E 2) :
    ‖ξ‖ ≤ ‖liftC c ξ‖ ∧ ‖liftC c ξ‖ ≤ Real.sqrt (1 + 2 * b ^ 2) * ‖ξ‖ := by
  have hsq : ‖liftC c ξ‖ ^ 2 = (inner ℝ c ξ) ^ 2 + ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [liftC, Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs, neg_sq]
  have hc_sq : ‖c‖ ^ 2 ≤ 2 * b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : (c 0) ^ 2 ≤ b ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hb]; exact hc 0)
    have h1 : (c 1) ^ 2 ≤ b ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hb]; exact hc 1)
    linarith
  have hcs : (inner ℝ c ξ) ^ 2 ≤ ‖c‖ ^ 2 * ‖ξ‖ ^ 2 := by
    have h := abs_real_inner_le_norm c ξ
    calc (inner ℝ c ξ) ^ 2 = |inner ℝ c ξ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖c‖ * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = ‖c‖ ^ 2 * ‖ξ‖ ^ 2 := mul_pow _ _ _
  constructor
  · exact le_of_sq_le_sq (by linarith [sq_nonneg (inner ℝ c ξ)]) (norm_nonneg _)
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), hsq]
    nlinarith [sq_nonneg ‖ξ‖]

/-- For fixed `r : E k'`, `(c, B2) ↦ shearA r c B2` preserves Lebesgue measure on
`E 2 × Mat k' 2 → Mat (k' + 1) 2`. -/
lemma measurePreserving_shearA {k' : ℕ} (r : E k') :
    MeasurePreserving (fun p : E 2 × Mat k' 2 ↦ shearA r p.1 p.2)
      (volume.prod volume) (volume : Measure (Mat (k' + 1) 2)) := by
  -- 1. Single-row shear `(c_i, row_i) ↦ Fin.cons c_i (row_i - c_i • r)` preserves `volume`.
  let eRow : (Fin (k' + 1) → ℝ) ≃ᵐ ℝ × (Fin k' → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ℝ) 0
  have heRow_mp : MeasurePreserving eRow.symm (volume.prod volume)
      (volume : Measure (Fin (k' + 1) → ℝ)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ℝ) 0).symm
  let sh1 : ℝ × (Fin k' → ℝ) → ℝ × (Fin k' → ℝ) := fun p ↦ (p.1, fun a ↦ p.2 a - p.1 * r a)
  have hsh1_meas : Measurable sh1 := by
    have hc : Continuous sh1 :=
      continuous_fst.prodMk (continuous_pi fun a ↦
        ((continuous_apply a).comp continuous_snd).sub (continuous_fst.mul continuous_const))
    exact hc.measurable
  have hsh1_mp : MeasurePreserving sh1 (volume.prod volume) (volume.prod volume) := by
    refine ⟨hsh1_meas, Measure.ext fun S hS ↦ ?_⟩
    rw [Measure.map_apply hsh1_meas hS, Measure.prod_apply (hsh1_meas hS), Measure.prod_apply hS]
    refine lintegral_congr fun t ↦ ?_
    let shift : Fin k' → ℝ := fun a ↦ t * r a
    have hpre : Prod.mk t ⁻¹' (sh1 ⁻¹' S) = (fun row : Fin k' → ℝ ↦ row - shift) ⁻¹' (Prod.mk t ⁻¹' S) := by
      ext row; rfl
    rw [hpre]
    exact (measurePreserving_sub_right (volume : Measure (Fin k' → ℝ)) shift).measure_preimage
      (hS.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
  have hrow_mp : MeasurePreserving (eRow.symm ∘ sh1) (volume.prod volume)
      (volume : Measure (Fin (k' + 1) → ℝ)) := heRow_mp.comp hsh1_mp
  -- 2. Split `E 2 × Mat k' 2` into `(ℝ × (Fin k' → ℝ)) × (ℝ × (Fin k' → ℝ))` via `finTwoArrow`.
  have hmp_c : MeasurePreserving (MeasurableEquiv.finTwoArrow ∘ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)
      (volume : Measure (E 2)) (volume.prod volume : Measure (ℝ × ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hmp_B : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := Fin k' → ℝ))
      (volume : Measure (Fin 2 → Fin k' → ℝ)) (volume.prod volume : Measure ((Fin k' → ℝ) × (Fin k' → ℝ))) :=
    volume_preserving_finTwoArrow (Fin k' → ℝ)
  have hmp_out : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := Fin (k' + 1) → ℝ)).symm
      (volume.prod volume : Measure ((Fin (k' + 1) → ℝ) × (Fin (k' + 1) → ℝ)))
      (volume : Measure (Fin 2 → Fin (k' + 1) → ℝ)) :=
    (volume_preserving_finTwoArrow (Fin (k' + 1) → ℝ)).symm
  let perm : (ℝ × ℝ) × ((Fin k' → ℝ) × (Fin k' → ℝ)) → (ℝ × (Fin k' → ℝ)) × (ℝ × (Fin k' → ℝ)) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hperm_mp : MeasurePreserving perm
      ((volume.prod volume).prod (volume.prod volume))
      ((volume.prod volume).prod (volume.prod volume)) := by
    let μR : Measure ℝ := volume
    let μK : Measure (Fin k' → ℝ) := volume
    have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := (Fin k' → ℝ) × (Fin k' → ℝ)))
        ((μR.prod μR).prod (μK.prod μK)) (μR.prod (μR.prod (μK.prod μK))) :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    have h2a : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin k' → ℝ) (γ := Fin k' → ℝ)).symm
        (μR.prod (μK.prod μK)) ((μR.prod μK).prod μK) :=
      (MeasurePreserving.mk MeasurableEquiv.prodAssoc.measurable Measure.prodAssoc_prod).symm
    have h2b : MeasurePreserving (Prod.map Prod.swap (id : (Fin k' → ℝ) → (Fin k' → ℝ)))
        ((μR.prod μK).prod μK) ((μK.prod μR).prod μK) :=
      (Measure.measurePreserving_swap (μ := μR) (ν := μK)).prod (MeasurePreserving.id μK)
    have h2c : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Fin k' → ℝ) (β := ℝ) (γ := Fin k' → ℝ))
        ((μK.prod μR).prod μK) (μK.prod (μR.prod μK)) :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    have h2 := (MeasurePreserving.id μR).prod (h2c.comp (h2b.comp h2a))
    have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin k' → ℝ) (γ := ℝ × (Fin k' → ℝ))).symm
        (μR.prod (μK.prod (μR.prod μK))) ((μR.prod μK).prod (μR.prod μK)) :=
      (MeasurePreserving.mk MeasurableEquiv.prodAssoc.measurable Measure.prodAssoc_prod).symm
    have hcomp := h3.comp (h2.comp h1)
    have hEq_p : perm = (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin k' → ℝ) (γ := ℝ × (Fin k' → ℝ))).symm ∘
        (Prod.map id ((MeasurableEquiv.prodAssoc (α := Fin k' → ℝ) (β := ℝ) (γ := Fin k' → ℝ)) ∘
          (Prod.map Prod.swap id) ∘ (MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin k' → ℝ) (γ := Fin k' → ℝ)).symm)) ∘
        (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := (Fin k' → ℝ) × (Fin k' → ℝ))) := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl
    rw [hEq_p]
    exact hcomp
  have hfull : MeasurePreserving
      ((MeasurableEquiv.finTwoArrow (α := Fin (k' + 1) → ℝ)).symm ∘
        (Prod.map (eRow.symm ∘ sh1) (eRow.symm ∘ sh1)) ∘ perm ∘
        (Prod.map (MeasurableEquiv.finTwoArrow ∘ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)
          (MeasurableEquiv.finTwoArrow (α := Fin k' → ℝ))))
      ((volume : Measure (E 2)).prod (volume : Measure (Fin 2 → Fin k' → ℝ)))
      (volume : Measure (Fin 2 → Fin (k' + 1) → ℝ)) :=
    hmp_out.comp ((hrow_mp.prod hrow_mp).comp (hperm_mp.comp (hmp_c.prod hmp_B)))
  have hEq : (fun p : E 2 × Mat k' 2 ↦ shearA r p.1 p.2) =
      (MeasurableEquiv.finTwoArrow (α := Fin (k' + 1) → ℝ)).symm ∘
        (Prod.map (eRow.symm ∘ sh1) (eRow.symm ∘ sh1)) ∘ perm ∘
        (Prod.map (MeasurableEquiv.finTwoArrow ∘ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm)
          (MeasurableEquiv.finTwoArrow (α := Fin k' → ℝ))) := by
    ext ⟨c, B2⟩ i j
    fin_cases i
    · refine Fin.cases ?_ (fun a ↦ ?_) j <;> rfl
    · refine Fin.cases ?_ (fun a ↦ ?_) j <;> rfl
  rw [hEq]
  exact hfull

/-- Frequency fiber averaging: integrating `F (liftC c ξ)` over `c ∈ [-b, b]^2` gives
at most `(2 * b * √2 / ‖ξ‖) * ∫⁻ τ, F (τ, ξ₀, ξ₁)`. -/
lemma lintegral_liftC_le {b : ℝ} (hb : 0 < b) {ξ : E 2} (hξ : ξ ≠ 0)
    {F : E 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ c in {c : E 2 | ∀ i, |c i| ≤ b}, F (liftC c ξ) ∂volume ≤
      ENNReal.ofReal (2 * b * Real.sqrt 2 / ‖ξ‖) *
        ∫⁻ τ : ℝ, F (WithLp.toLp 2 (Fin.cases τ (fun i : Fin 2 ↦ ξ i))) ∂volume := by
  let g : ℝ → ℝ≥0∞ := fun τ ↦ F (WithLp.toLp 2 (Fin.cases τ (fun i : Fin 2 ↦ ξ i)))
  have hg : Measurable g := by
    refine hF.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).measurable
    refine Fin.cases continuous_id (fun _ ↦ continuous_const) i
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hmax : ‖ξ‖ / Real.sqrt 2 ≤ max |ξ 0| |ξ 1| := by
    have hsq : ‖ξ‖ ^ 2 = |ξ 0| ^ 2 + |ξ 1| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hle : |ξ 0| ^ 2 + |ξ 1| ^ 2 ≤ 2 * (max |ξ 0| |ξ 1|) ^ 2 := by
      have h0 : |ξ 0| ^ 2 ≤ (max |ξ 0| |ξ 1|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have h1 : |ξ 1| ^ 2 ≤ (max |ξ 0| |ξ 1|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      linarith
    have hdiv : (‖ξ‖ / Real.sqrt 2) ^ 2 ≤ (max |ξ 0| |ξ 1|) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq]
      linarith
    exact le_of_sq_le_sq hdiv (le_max_of_le_left (abs_nonneg _))
  -- Transfer integral from `E 2` to `ℝ × ℝ` via `PiLp.volume_preserving_ofLp` and `finTwoArrowEquiv`.
  let e2 : E 2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he2_mp : MeasurePreserving e2 (volume : Measure (E 2)) (volume.prod volume) := by
    have h1 := PiLp.volume_preserving_ofLp (Fin 2)
    have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ))
        (volume : Measure (Fin 2 → ℝ)) (volume.prod volume) :=
      volume_preserving_finTwoArrow ℝ
    exact h2.comp h1
  have hS_eq : {c : E 2 | ∀ i, |c i| ≤ b} = e2 ⁻¹' (Icc (-b) b ×ˢ Icc (-b) b) := by
    ext c
    simp only [mem_setOf_eq, mem_preimage, mem_prod, mem_Icc, abs_le, e2, MeasurableEquiv.trans_apply,
      MeasurableEquiv.toLp_symm_apply, MeasurableEquiv.finTwoArrow_apply]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i; exact h.1; exact h.2⟩
  have hF_eq : ∀ c : E 2, F (liftC c ξ) = g (-(c 0 * ξ 0 + c 1 * ξ 1)) := by
    intro c; dsimp [g, liftC]
    congr 1; ext i; refine Fin.cases ?_ (fun a ↦ rfl) i
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hrew : ∫⁻ c in {c : E 2 | ∀ i, |c i| ≤ b}, F (liftC c ξ) ∂volume =
      ∫⁻ p in Icc (-b) b ×ˢ Icc (-b) b, g (-(p.1 * ξ 0 + p.2 * ξ 1)) ∂(volume.prod volume) := by
    rw [hS_eq, ← he2_mp.setLIntegral_comp_preimage_emb e2.measurableEmbedding
      (fun p : ℝ × ℝ ↦ g (-(p.1 * ξ 0 + p.2 * ξ 1))) _]
    refine setLIntegral_congr_fun (e2.measurable (measurableSet_Icc.prod measurableSet_Icc)) fun c _ ↦ ?_
    exact hF_eq c
  rw [hrew]
  -- Helper for 1D affine substitution `t ↦ -(a * t + d)` on `Icc (-b) b`:
  have h1d : ∀ (a d : ℝ), a ≠ 0 →
      ∫⁻ t in Icc (-b) b, g (-(a * t + d)) ∂volume ≤ ENNReal.ofReal (|a|⁻¹) * ∫⁻ τ : ℝ, g τ ∂volume := by
    intro a d ha
    have hna : (-a) ≠ 0 := neg_ne_zero.mpr ha
    have hmul : ∫⁻ t : ℝ, g ((-a) * t + (-d)) ∂volume = ENNReal.ofReal (|-a|⁻¹) * ∫⁻ τ : ℝ, g τ ∂volume := by
      have hmap : Measure.map (fun t : ℝ ↦ (-a) * t) (volume : Measure ℝ) =
          ENNReal.ofReal (|-a|⁻¹) • (volume : Measure ℝ) := by
        refine Measure.ext fun S hS ↦ ?_
        rw [Measure.map_apply (measurable_const_mul (-a)) hS, smul_apply, smul_eq_mul]
        have h1 := Measure.addHaar_preimage_smul (volume : Measure ℝ) hna S
        simpa [smul_eq_mul] using h1
      have h2 := lintegral_map (μ := (volume : Measure ℝ))
        (f := fun u : ℝ ↦ g (u + (-d))) (g := fun t : ℝ ↦ (-a) * t)
        (hg.comp (measurable_id.add_const (-d))) (measurable_const_mul (-a))
      rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_add_right_eq_self g (-d)] at h2
      exact h2.symm
    calc ∫⁻ t in Icc (-b) b, g (-(a * t + d)) ∂volume
        ≤ ∫⁻ t : ℝ, g (-(a * t + d)) ∂volume := setLIntegral_le_lintegral _ _
      _ = ∫⁻ t : ℝ, g ((-a) * t + (-d)) ∂volume := lintegral_congr fun t ↦ by congr 1; ring
      _ = ENNReal.ofReal (|-a|⁻¹) * ∫⁻ τ : ℝ, g τ ∂volume := hmul
      _ = ENNReal.ofReal (|a|⁻¹) * ∫⁻ τ : ℝ, g τ ∂volume := by rw [abs_neg]
  have hmeas_p : Measurable fun p : ℝ × ℝ ↦ g (-(p.1 * ξ 0 + p.2 * ξ 1)) :=
    hg.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ -(p.1 * ξ 0 + p.2 * ξ 1)).measurable
  rcases le_total |ξ 1| |ξ 0| with h01 | h10
  · have hξ0_ge : ‖ξ‖ / Real.sqrt 2 ≤ |ξ 0| := by rwa [max_eq_left h01] at hmax
    have hξ0_ne : ξ 0 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hξ0_ge)
    rw [← Measure.prod_restrict, lintegral_prod_symm _ hmeas_p.aemeasurable]
    calc ∫⁻ y in Icc (-b) b, ∫⁻ x in Icc (-b) b, g (-(x * ξ 0 + y * ξ 1)) ∂volume ∂volume
        ≤ ∫⁻ _y in Icc (-b) b, (ENNReal.ofReal (|ξ 0|⁻¹) * ∫⁻ τ : ℝ, g τ ∂volume) ∂volume := by
          refine setLIntegral_mono' measurableSet_Icc fun y _ ↦ ?_
          have heq : (fun x : ℝ ↦ g (-(x * ξ 0 + y * ξ 1))) = fun x ↦ g (-(ξ 0 * x + y * ξ 1)) := by
            ext x; congr 1; ring
          rw [heq]; exact h1d (ξ 0) (y * ξ 1) hξ0_ne
      _ = ENNReal.ofReal (|ξ 0|⁻¹) * (∫⁻ τ : ℝ, g τ ∂volume) * volume (Icc (-b) b) := setLIntegral_const _ _
      _ = ENNReal.ofReal (2 * b * |ξ 0|⁻¹) * ∫⁻ τ : ℝ, g τ ∂volume := by
          rw [Real.volume_Icc, show b - -b = 2 * b by ring, mul_comm _ (ENNReal.ofReal (2 * b)),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * b * Real.sqrt 2 / ‖ξ‖) * ∫⁻ τ : ℝ, g τ ∂volume := by
          gcongr
          have hinv : |ξ 0|⁻¹ ≤ Real.sqrt 2 / ‖ξ‖ := by
            rw [inv_eq_one_div, div_le_div_iff₀ (abs_pos.mpr hξ0_ne) hnorm_pos]
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at hξ0_ge
            linarith
          calc 2 * b * |ξ 0|⁻¹ ≤ 2 * b * (Real.sqrt 2 / ‖ξ‖) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 2 * b * Real.sqrt 2 / ‖ξ‖ := by ring
  · have hξ1_ge : ‖ξ‖ / Real.sqrt 2 ≤ |ξ 1| := by rwa [max_eq_right h10] at hmax
    have hξ1_ne : ξ 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hξ1_ge)
    rw [← Measure.prod_restrict, lintegral_prod _ hmeas_p.aemeasurable]
    calc ∫⁻ x in Icc (-b) b, ∫⁻ y in Icc (-b) b, g (-(x * ξ 0 + y * ξ 1)) ∂volume ∂volume
        ≤ ∫⁻ _x in Icc (-b) b, (ENNReal.ofReal (|ξ 1|⁻¹) * ∫⁻ τ : ℝ, g τ ∂volume) ∂volume := by
          refine setLIntegral_mono' measurableSet_Icc fun x _ ↦ ?_
          have heq : (fun y : ℝ ↦ g (-(x * ξ 0 + y * ξ 1))) = fun y ↦ g (-(ξ 1 * y + x * ξ 0)) := by
            ext y; congr 1; ring
          rw [heq]; exact h1d (ξ 1) (x * ξ 0) hξ1_ne
      _ = ENNReal.ofReal (|ξ 1|⁻¹) * (∫⁻ τ : ℝ, g τ ∂volume) * volume (Icc (-b) b) := setLIntegral_const _ _
      _ = ENNReal.ofReal (2 * b * |ξ 1|⁻¹) * ∫⁻ τ : ℝ, g τ ∂volume := by
          rw [Real.volume_Icc, show b - -b = 2 * b by ring, mul_comm _ (ENNReal.ofReal (2 * b)),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * b * Real.sqrt 2 / ‖ξ‖) * ∫⁻ τ : ℝ, g τ ∂volume := by
          gcongr
          have hinv : |ξ 1|⁻¹ ≤ Real.sqrt 2 / ‖ξ‖ := by
            rw [inv_eq_one_div, div_le_div_iff₀ (abs_pos.mpr hξ1_ne) hnorm_pos]
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at hξ1_ge
            linarith
          calc 2 * b * |ξ 1|⁻¹ ≤ 2 * b * (Real.sqrt 2 / ‖ξ‖) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 2 * b * Real.sqrt 2 / ‖ξ‖ := by ring

/-! ### Part 2: 3D Annular Fourier Bound & Cube-Averaged Translation Multiplier -/

/-- **3D Projected Spatial Source Annular Fourier Bound:**
If `μ` is a finite measure on `Z (k' + 1) 2` (`k' ≥ 1`) with `∀ q, μ (cube i q) ≤ ofReal Q`,
then averaging `PA M` over `M ∈ box k' 3 b'` gives
`∫⁻ M in box k' 3 b', ∫⁻ η in {2^i ≤ ‖η‖ < 2^(i+1)}, ofReal (‖charFun ((μ.map (splitZ k')).map (PA M)) η‖^2) ≤ ofReal (C3 * (μ univ).toReal * (2^i)^3 * Q)`. -/
theorem source_3d_annulus_fourier_bound {k' : ℕ} (hk' : 1 ≤ k') {b' : ℝ} (hb' : 0 < b') :
    ∃ C3 : ℝ, 0 < C3 ∧
      ∀ (μ : Measure (Z (k' + 1) 2)) [IsFiniteMeasure μ] (i : ℕ) {Q : ℝ},
        0 ≤ Q → (∀ q, μ (cube i q) ≤ ENNReal.ofReal Q) →
        ∫⁻ M in box k' 3 b',
          ∫⁻ η in {η : E 3 | (2 : ℝ) ^ i ≤ ‖η‖ ∧ ‖η‖ < (2 : ℝ) ^ (i + 1)},
            ENNReal.ofReal (‖charFun ((μ.map (splitZ k')).map (PA M)) η‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (C3 * (μ univ).toReal * ((2 : ℝ) ^ i) ^ 3 * Q) := by
  obtain ⟨C_SE, c_SE, hC_SE, hc_SE, hSE⟩ :=
    KPlane.lintegral_SE_le (k := k') (m := 3) hk' (by omega) k' (by omega) b' hb'
  obtain ⟨C_gZ, hC_gZ, hgZ⟩ :=
    gZ_le_of_cube_bound (k := k' + 1) (m := 2) (c := c_SE / 2) (by positivity)
  set w0 : ℝ := Real.exp (-(4 : ℝ)⁻¹ ^ k' * 4 / 2)
  have hw0_pos : 0 < w0 := Real.exp_pos _
  set C3 : ℝ := max 1 (w0⁻¹ * C_SE * C_gZ)
  have hC3_pos : 0 < C3 := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C3, hC3_pos, fun μ _ i Q hQ hcube ↦ ?_⟩
  set t : ℝ := (2 : ℝ)⁻¹ ^ i
  have ht_pos : 0 < t := by positivity
  have ht_inv : t ^ (-(3 : ℝ)) = ((2 : ℝ) ^ i) ^ 3 := by
    rw [Real.rpow_neg ht_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp [t]; rw [inv_pow, inv_pow, inv_inv]
  haveI : IsFiniteMeasure (μ.map (splitZ k')) := Measure.isFiniteMeasure_map μ (splitZ k')
  have hSE_bd := hSE (μ.map (splitZ k')) t ht_pos
  have hpoint : ∀ M : Mat k' 3,
      ∫⁻ η in {η : E 3 | (2 : ℝ) ^ i ≤ ‖η‖ ∧ ‖η‖ < (2 : ℝ) ^ (i + 1)},
        ENNReal.ofReal (‖charFun ((μ.map (splitZ k')).map (PA M)) η‖ ^ 2) ∂volume ≤
      ENNReal.ofReal w0⁻¹ * ENNReal.ofReal (SE k' t ((μ.map (splitZ k')).map (PA M))) := by
    intro M
    have hPA_m : Measurable (PA M) :=
      (continuous_snd.sub ((Matrix.toEuclideanLin M).continuous_of_finiteDimensional.comp continuous_fst)).measurable
    haveI : IsFiniteMeasure ((μ.map (splitZ k')).map (PA M)) := Measure.isFiniteMeasure_map _ _
    set ν := (μ.map (splitZ k')).map (PA M)
    have hle_wt : ∀ η ∈ {η : E 3 | (2 : ℝ) ^ i ≤ ‖η‖ ∧ ‖η‖ < (2 : ℝ) ^ (i + 1)},
        w0 * ‖charFun ν η‖ ^ 2 ≤
          ‖charFun ν η‖ ^ 2 * (t ^ 2 * ‖η‖ ^ 2) ^ (2 * k') *
            Real.exp (-(4 : ℝ)⁻¹ ^ k' * (t ^ 2 * ‖η‖ ^ 2) / 2) := by
      intro η ⟨hlo, hhi⟩
      have hlo1 : 1 ≤ t * ‖η‖ := by
        dsimp [t]; rw [inv_pow, inv_mul_eq_div, one_le_div (by positivity)]; exact hlo
      have hhi2 : t * ‖η‖ ≤ 2 := by
        dsimp [t]; rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        rw [pow_succ] at hhi; linarith
      have hsq_ge1 : 1 ≤ t ^ 2 * ‖η‖ ^ 2 := by nlinarith
      have hsq_le4 : t ^ 2 * ‖η‖ ^ 2 ≤ 4 := by nlinarith
      have hpow_ge1 : 1 ≤ (t ^ 2 * ‖η‖ ^ 2) ^ (2 * k') := one_le_pow₀ hsq_ge1
      have hexp_ge : w0 ≤ Real.exp (-(4 : ℝ)⁻¹ ^ k' * (t ^ 2 * ‖η‖ ^ 2) / 2) := by
        apply Real.exp_le_exp.mpr
        have h4k : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ k' := by positivity
        nlinarith
      calc w0 * ‖charFun ν η‖ ^ 2
          = ‖charFun ν η‖ ^ 2 * 1 * w0 := by ring
        _ ≤ ‖charFun ν η‖ ^ 2 * (t ^ 2 * ‖η‖ ^ 2) ^ (2 * k') *
              Real.exp (-(4 : ℝ)⁻¹ ^ k' * (t ^ 2 * ‖η‖ ^ 2) / 2) := by
            gcongr
    have hAi_m : MeasurableSet {η : E 3 | (2 : ℝ) ^ i ≤ ‖η‖ ∧ ‖η‖ < (2 : ℝ) ^ (i + 1)} :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    have hSE_int : Integrable (fun η : E 3 ↦ ‖charFun ν η‖ ^ 2 * (t ^ 2 * ‖η‖ ^ 2) ^ (2 * k') *
        Real.exp (-(4 : ℝ)⁻¹ ^ k' * (t ^ 2 * ‖η‖ ^ 2) / 2)) volume := by
      have hg : Integrable (fun η : E 3 ↦ Real.exp (-((4 : ℝ)⁻¹ ^ k' * t ^ 2 / 4) * ‖η‖ ^ 2)) volume := by
        have hb0 : 0 < (((4 : ℝ)⁻¹ ^ k' * t ^ 2 / 4 : ℝ) : ℂ).re := by
          rw [Complex.ofReal_re]; positivity
        refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 3) hb0 0 0).norm.congr
          (ae_of_all _ fun η ↦ ?_)
        have e : -(((4 : ℝ)⁻¹ ^ k' * t ^ 2 / 4 : ℝ) : ℂ) * (‖η‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 3) η : ℝ) : ℂ) =
            ((-((4 : ℝ)⁻¹ ^ k' * t ^ 2 / 4) * ‖η‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        show ‖Complex.exp (-(((4 : ℝ)⁻¹ ^ k' * t ^ 2 / 4 : ℝ) : ℂ) * (‖η‖ : ℂ) ^ 2 +
          0 * ((inner ℝ (0 : E 3) η : ℝ) : ℂ))‖ = _
        rw [e, Complex.norm_exp, Complex.ofReal_re]
      set a := (4 : ℝ)⁻¹ ^ k' / 4
      have ha : 0 < a := by positivity
      set K := ((2 * k').factorial : ℝ) * (1 / a) ^ (2 * k')
      refine (hg.const_mul (ν.real univ ^ 2 * K)).mono' ?_ (ae_of_all _ fun η ↦ ?_)
      · exact ((measurable_charFun.norm.pow_const 2).mul
          (Continuous.measurable (by fun_prop))).mul (Continuous.measurable (by fun_prop)) |>.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        set y := t ^ 2 * ‖η‖ ^ 2
        have hcf : ‖charFun ν η‖ ^ 2 ≤ ν.real univ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le η) 2
        have hpoly : y ^ (2 * k') * Real.exp (-(a * y)) ≤ K := by
          have h1 := Real.pow_div_factorial_le_exp (a * y) (by positivity) (2 * k')
          have hfac : (0 : ℝ) < (2 * k').factorial := by exact_mod_cast Nat.factorial_pos (2 * k')
          have h2 : (a * y) ^ (2 * k') ≤ Real.exp (a * y) * (2 * k').factorial :=
            (div_le_iff₀ hfac).mp h1
          rw [mul_pow] at h2
          have h3 : y ^ (2 * k') * Real.exp (-(a * y)) ≤ (2 * k').factorial / a ^ (2 * k') := by
            rw [le_div_iff₀ (by positivity), Real.exp_neg]
            calc y ^ (2 * k') * (Real.exp (a * y))⁻¹ * a ^ (2 * k')
                = (a ^ (2 * k') * y ^ (2 * k')) * (Real.exp (a * y))⁻¹ := by ring
              _ ≤ (Real.exp (a * y) * (2 * k').factorial) * (Real.exp (a * y))⁻¹ :=
                  mul_le_mul_of_nonneg_right h2 (by positivity)
              _ = (2 * k').factorial := by field_simp [(Real.exp_pos _).ne']
          refine h3.trans_eq ?_
          dsimp [K]; rw [one_div, inv_pow, div_eq_mul_inv]
        have hexp_split : Real.exp (-(4 : ℝ)⁻¹ ^ k' * y / 2) =
            Real.exp (-(a * y)) * Real.exp (-((4 : ℝ)⁻¹ ^ k' * t ^ 2 / 4) * ‖η‖ ^ 2) := by
          rw [← Real.exp_add]; congr 1; dsimp [a, y]; ring
        rw [hexp_split]
        calc ‖charFun ν η‖ ^ 2 * y ^ (2 * k') *
              (Real.exp (-(a * y)) * Real.exp (-((4 : ℝ)⁻¹ ^ k' * t ^ 2 / 4) * ‖η‖ ^ 2))
            = ‖charFun ν η‖ ^ 2 * (y ^ (2 * k') * Real.exp (-(a * y))) *
                Real.exp (-((4 : ℝ)⁻¹ ^ k' * t ^ 2 / 4) * ‖η‖ ^ 2) := by ring
          _ ≤ ν.real univ ^ 2 * K * Real.exp (-((4 : ℝ)⁻¹ ^ k' * t ^ 2 / 4) * ‖η‖ ^ 2) := by
              gcongr
    have hstep1 : ENNReal.ofReal w0 * ∫⁻ η in {η : E 3 | (2 : ℝ) ^ i ≤ ‖η‖ ∧ ‖η‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (‖charFun ν η‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (SE k' t ν) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ η in {η : E 3 | (2 : ℝ) ^ i ≤ ‖η‖ ∧ ‖η‖ < (2 : ℝ) ^ (i + 1)},
            ENNReal.ofReal w0 * ENNReal.ofReal (‖charFun ν η‖ ^ 2) ∂volume
          ≤ ∫⁻ η in {η : E 3 | (2 : ℝ) ^ i ≤ ‖η‖ ∧ ‖η‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (‖charFun ν η‖ ^ 2 * (t ^ 2 * ‖η‖ ^ 2) ^ (2 * k') *
                Real.exp (-(4 : ℝ)⁻¹ ^ k' * (t ^ 2 * ‖η‖ ^ 2) / 2)) ∂volume := by
            refine setLIntegral_mono' hAi_m fun η hη ↦ ?_
            rw [← ENNReal.ofReal_mul hw0_pos.le]
            exact ENNReal.ofReal_le_ofReal (hle_wt η hη)
        _ ≤ ∫⁻ η : E 3, ENNReal.ofReal (‖charFun ν η‖ ^ 2 * (t ^ 2 * ‖η‖ ^ 2) ^ (2 * k') *
              Real.exp (-(4 : ℝ)⁻¹ ^ k' * (t ^ 2 * ‖η‖ ^ 2) / 2)) ∂volume :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (SE k' t ν) :=
            (ofReal_integral_eq_lintegral_ofReal hSE_int (ae_of_all _ fun _ ↦ by positivity)).symm
    have hinv_mul : ENNReal.ofReal w0⁻¹ * ENNReal.ofReal w0 = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hw0_pos.ne', ENNReal.ofReal_one]
    calc ∫⁻ η in {η : E 3 | (2 : ℝ) ^ i ≤ ‖η‖ ∧ ‖η‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (‖charFun ν η‖ ^ 2) ∂volume
        = ENNReal.ofReal w0⁻¹ * (ENNReal.ofReal w0 *
            ∫⁻ η in {η : E 3 | (2 : ℝ) ^ i ≤ ‖η‖ ∧ ‖η‖ < (2 : ℝ) ^ (i + 1)},
              ENNReal.ofReal (‖charFun ν η‖ ^ 2) ∂volume) := by
          rw [← mul_assoc, hinv_mul, one_mul]
      _ ≤ ENNReal.ofReal w0⁻¹ * ENNReal.ofReal (SE k' t ν) := by gcongr
  have hbox_m : MeasurableSet (box k' 3 b') := by
    have hEq : box k' 3 b' = ⋂ (a : Fin 3) (j : Fin k'), {M : Mat k' 3 | |M a j| ≤ b'} := by
      ext M; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem a j)) continuous_const).measurableSet
  calc ∫⁻ M in box k' 3 b',
        ∫⁻ η in {η : E 3 | (2 : ℝ) ^ i ≤ ‖η‖ ∧ ‖η‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (‖charFun ((μ.map (splitZ k')).map (PA M)) η‖ ^ 2) ∂volume ∂volume
      ≤ ∫⁻ M in box k' 3 b',
          ENNReal.ofReal w0⁻¹ * ENNReal.ofReal (SE k' t ((μ.map (splitZ k')).map (PA M))) ∂volume :=
        setLIntegral_mono' hbox_m fun M _ ↦ hpoint M
    _ = ENNReal.ofReal w0⁻¹ * ∫⁻ M in box k' 3 b',
          ENNReal.ofReal (SE k' t ((μ.map (splitZ k')).map (PA M))) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal w0⁻¹ * ENNReal.ofReal (C_SE * t ^ (-(3 : ℝ)) * gZ c_SE t (μ.map (splitZ k'))) :=
        mul_le_mul' le_rfl hSE_bd
    _ = ENNReal.ofReal (w0⁻¹ * C_SE * ((2 : ℝ) ^ i) ^ 3 * gZ c_SE t (μ.map (splitZ k'))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ht_inv]; congr 1; ring
    _ ≤ ENNReal.ofReal (C3 * (μ univ).toReal * ((2 : ℝ) ^ i) ^ 3 * Q) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : gZ c_SE t (μ.map (splitZ k')) ≤ gZ (c_SE / 2) t μ :=
          gZ_map_splitZ_le k' hc_SE.le t μ
        have h2 : gZ (c_SE / 2) t μ ≤ C_gZ * (μ univ).toReal * Q := hgZ μ i hQ hcube
        have h3 : w0⁻¹ * C_SE * C_gZ ≤ C3 := le_max_right _ _
        have hμ0 : 0 ≤ (μ univ).toReal := ENNReal.toReal_nonneg
        have hpow0 : 0 ≤ ((2 : ℝ) ^ i) ^ 3 := by positivity
        calc w0⁻¹ * C_SE * ((2 : ℝ) ^ i) ^ 3 * gZ c_SE t (μ.map (splitZ k'))
            ≤ w0⁻¹ * C_SE * ((2 : ℝ) ^ i) ^ 3 * (C_gZ * (μ univ).toReal * Q) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
          _ = (w0⁻¹ * C_SE * C_gZ) * ((μ univ).toReal * ((2 : ℝ) ^ i) ^ 3 * Q) := by ring
          _ ≤ C3 * ((μ univ).toReal * ((2 : ℝ) ^ i) ^ 3 * Q) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = _ := by ring

/-- Cube-averaged translation-difference multiplier on `E 3` over `[-π t, π t]^3`:
`(2 π t)^(-3) ∫_{[-π t, π t]^3} ‖exp(-i ⟨y, η⟩) - 1‖^2 dy`. -/
def diffMult3 (t : ℝ) (η : E 3) : ℝ :=
  (2 * Real.pi * t) ^ (-3 : ℤ) *
    ∫ y in {y : E 3 | ∀ j : Fin 3, |y j| ≤ Real.pi * t},
      ‖Complex.exp (-((inner ℝ y η : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ∂volume

/-- Elementary complex-phase identity: `‖exp(-i θ) - 1‖^2 = 2 * (1 - cos θ)`. -/
lemma norm_cexp_neg_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (-(θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  have h1 : Complex.exp (-(θ : ℂ) * Complex.I) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((-(Real.sin θ) : ℝ) : ℂ) * Complex.I := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Elementary upper bound: `‖exp(-i θ) - 1‖^2 ≤ min 4 (θ ^ 2)`. -/
lemma norm_cexp_neg_I_sub_one_sq_le (θ : ℝ) :
    ‖Complex.exp (-(θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ min 4 (θ ^ 2) := by
  rw [norm_cexp_neg_I_sub_one_sq, le_min_iff]
  constructor
  · linarith [Real.neg_one_le_cos θ]
  · have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [hcos]
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      calc Real.sin (θ / 2) ^ 2 = |Real.sin (θ / 2)| ^ 2 := (sq_abs _).symm
        _ ≤ |θ / 2| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
        _ = (θ / 2) ^ 2 := sq_abs _
    nlinarith

/-- Upper bound on `diffMult3 t η`: for all `t > 0` and `η : E 3`,
`diffMult3 t η ≤ min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖η‖ ^ 2)`. -/
lemma diffMult3_le {t : ℝ} (ht : 0 < t) (η : E 3) :
    diffMult3 t η ≤ min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖η‖ ^ 2) := by
  unfold diffMult3
  let Q : Set (E 3) := {y : E 3 | ∀ j : Fin 3, |y j| ≤ Real.pi * t}
  have hQ_vol : (volume : Measure (E 3)) Q = ENNReal.ofReal ((2 * Real.pi * t) ^ 3) := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 3)
    have hpre : Q = WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 3 ↦ Icc (-(Real.pi * t)) (Real.pi * t)) := by
      ext y; simp [Q, abs_le, Pi.le_def, forall_and]
    rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi, Fin.prod_univ_three, Real.volume_Icc,
      show Real.pi * t - -(Real.pi * t) = 2 * Real.pi * t by ring,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hQ_fin : volume Q < ⊤ := hQ_vol ▸ ENNReal.ofReal_lt_top
  have hQ_meas : MeasurableSet Q := by
    have hEq : Q = ⋂ j : Fin 3, {y : E 3 | |y j| ≤ Real.pi * t} := by ext y; simp [Q]
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ j)) continuous_const).measurableSet
  have hpw : ∀ y ∈ Q, ‖Complex.exp (-((inner ℝ y η : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤
      min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖η‖ ^ 2) := by
    intro y hy
    refine (norm_cexp_neg_I_sub_one_sq_le _).trans (min_le_min le_rfl ?_)
    have hy_norm : ‖y‖ ≤ 3 * Real.pi * t := by
      have hsq : ‖y‖ ^ 2 ≤ (3 * Real.pi * t) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have h0 : ‖y 0‖ ^ 2 ≤ (Real.pi * t) ^ 2 := by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy 0) 2
        have h1 : ‖y 1‖ ^ 2 ≤ (Real.pi * t) ^ 2 := by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy 1) 2
        have h2 : ‖y 2‖ ^ 2 ≤ (Real.pi * t) ^ 2 := by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy 2) 2
        nlinarith [sq_nonneg (Real.pi * t)]
      exact le_of_sq_le_sq hsq (by positivity)
    have hin : |inner ℝ y η| ≤ 3 * Real.pi * t * ‖η‖ :=
      (abs_real_inner_le_norm y η).trans (mul_le_mul_of_nonneg_right hy_norm (norm_nonneg _))
    calc (inner ℝ y η) ^ 2 = |inner ℝ y η| ^ 2 := (sq_abs _).symm
      _ ≤ (3 * Real.pi * t * ‖η‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hin 2
      _ = 9 * Real.pi ^ 2 * t ^ 2 * ‖η‖ ^ 2 := by ring
  haveI : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  have hint_lhs : IntegrableOn (fun y : E 3 ↦
      ‖Complex.exp (-((inner ℝ y η : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2) Q volume := by
    refine Integrable.of_bound (by fun_prop : Continuous fun y : E 3 ↦
      ‖Complex.exp (-((inner ℝ y η : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2).aestronglyMeasurable 4
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (norm_cexp_neg_I_sub_one_sq_le _).trans (min_le_left _ _)
  have hint_rhs : IntegrableOn (fun _ : E 3 ↦ min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖η‖ ^ 2)) Q volume :=
    integrableOn_const hQ_fin.ne
  have hle := setIntegral_mono_on hint_lhs hint_rhs hQ_meas hpw
  rw [setIntegral_const, smul_eq_mul, Measure.real, hQ_vol, ENNReal.toReal_ofReal (by positivity)] at hle
  have hinv : (2 * Real.pi * t) ^ (-3 : ℤ) * (2 * Real.pi * t) ^ 3 = 1 := by
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  calc (2 * Real.pi * t) ^ (-3 : ℤ) * ∫ y in Q,
        ‖Complex.exp (-((inner ℝ y η : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ∂volume
      ≤ (2 * Real.pi * t) ^ (-3 : ℤ) * ((2 * Real.pi * t) ^ 3 * min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖η‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((2 * Real.pi * t) ^ (-3 : ℤ) * (2 * Real.pi * t) ^ 3) * min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖η‖ ^ 2) := by ring
    _ = min 4 (9 * Real.pi ^ 2 * t ^ 2 * ‖η‖ ^ 2) := by rw [hinv, one_mul]

/-- Lower bound on `diffMult3 t η` for high frequencies `t⁻¹ ≤ ‖η‖`: `1 / 2 ≤ diffMult3 t η`. -/
lemma half_le_diffMult3 {t : ℝ} (ht : 0 < t) {η : E 3} (hη : t⁻¹ ≤ ‖η‖) :
    (1 : ℝ) / 2 ≤ diffMult3 t η := by
  unfold diffMult3
  let a : ℝ := Real.pi * t
  have ha : 0 < a := by positivity
  let Q : Set (E 3) := {y : E 3 | ∀ j : Fin 3, |y j| ≤ a}
  have hQ_vol : (volume : Measure (E 3)) Q = ENNReal.ofReal ((2 * a) ^ 3) := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 3)
    have hpre : Q = WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 3 ↦ Icc (-a) a) := by
      ext y; simp [Q, abs_le, Pi.le_def, forall_and]
    rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi, Fin.prod_univ_three, Real.volume_Icc, show a - -a = 2 * a by ring,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  -- Evaluate `∫ y in Q, Complex.exp (i ⟨y, η⟩) = ∏ j : Fin 3, ∫ u in Icc (-a) a, exp(i u η_j)`.
  have h1d : ∀ ω : ℝ,
      ∫ u in Icc (-a) a, Complex.exp ((u * ω : ℝ) * Complex.I) ∂volume =
        ((if ω = 0 then 2 * a else 2 * Real.sin (a * ω) / ω : ℝ) : ℂ) := by
    intro ω
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    by_cases hω : ω = 0
    · subst hω; simp [show a - -a = 2 * a by ring]
    · rw [if_neg hω]
      have hderiv : ∀ u ∈ uIcc (-a) a,
          HasDerivAt (fun u : ℝ ↦ Complex.exp ((u * ω : ℝ) * Complex.I) / ((ω : ℂ) * Complex.I))
            (Complex.exp ((u * ω : ℝ) * Complex.I)) u := by
        intro u _
        have h1 : HasDerivAt (fun u : ℝ ↦ ((u * ω : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) u := by
          have h0 : HasDerivAt (fun u : ℝ ↦ u * ω) ω u := by
            simpa using (hasDerivAt_id u).mul_const ω
          simpa using (h0.ofReal_comp).mul_const Complex.I
        have h2 := h1.cexp.div_const ((ω : ℂ) * Complex.I)
        have hne : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
        simpa [mul_div_cancel_right₀ _ hne] using h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp ((u * ω : ℝ) * Complex.I)).intervalIntegrable (-a) a)]
      have hne : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
      rw [← sub_div]
      have hsin : Complex.exp ((a * ω : ℝ) * Complex.I) - Complex.exp ((-a * ω : ℝ) * Complex.I) =
          2 * Complex.I * ((Real.sin (a * ω) : ℝ) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          show -a * ω = -(a * ω) by ring, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hsin, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr hω, Complex.I_ne_zero]
  have h3d : ∫ y in Q, Complex.exp ((inner ℝ y η : ℝ) * Complex.I) ∂volume =
      ∏ j : Fin 3, ((if η j = 0 then 2 * a else 2 * Real.sin (a * η j) / η j : ℝ) : ℂ) := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 3)
    have hpre : Q = WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 3 ↦ Icc (-a) a) := by
      ext y; simp [Q, abs_le, Pi.le_def, forall_and]
    let g3 : (Fin 3 → ℝ) → ℂ := fun v ↦ ∏ j : Fin 3, Complex.exp ((v j * η j : ℝ) * Complex.I)
    have hEq_g : ∀ y : E 3, Complex.exp ((inner ℝ y η : ℝ) * Complex.I) = g3 y.ofLp := by
      intro y; dsimp [g3]
      rw [← Complex.exp_sum, PiLp.inner_apply]
      congr 1; simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
        Finset.sum_mul, mul_comm (η _)]
    simp_rw [hEq_g]
    rw [hpre, hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding g3 _]
    change ∫ v, g3 v ∂((Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).restrict (Set.pi univ fun _ : Fin 3 ↦ Icc (-a) a)) = _
    have hpi_res : (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).restrict (Set.pi univ fun _ : Fin 3 ↦ Icc (-a) a) =
        Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Icc (-a) a) := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
        Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Measure.restrict_apply (hs j)]
    rw [hpi_res]
    have hfact := MeasureTheory.integral_fintype_prod_eq_prod (ι := Fin 3)
      (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Icc (-a) a))
      (f := fun j u ↦ Complex.exp ((u * η j : ℝ) * Complex.I))
    change ∫ v : Fin 3 → ℝ, ∏ j : Fin 3, Complex.exp ((v j * η j : ℝ) * Complex.I) ∂_ = _
    rw [hfact]
    exact Finset.prod_congr rfl fun j _ ↦ h1d (η j)
  -- Compute real part `∫ y in Q, 2 * (1 - cos ⟨y, η⟩) = 2 * ((2 a)^3 - ∏ j, sinc_j * 2 a)`.
  have hQ_fin : volume Q ≠ ⊤ := hQ_vol ▸ ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin.lt_top⟩
  have hint_exp : IntegrableOn (fun y : E 3 ↦ Complex.exp ((inner ℝ y η : ℝ) * Complex.I)) Q volume := by
    refine Integrable.of_bound (by fun_prop : Continuous fun y : E 3 ↦
      Complex.exp ((inner ℝ y η : ℝ) * Complex.I)).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hcos_int : ∫ y in Q, Real.cos (inner ℝ y η) ∂volume =
      ∏ j : Fin 3, (if η j = 0 then 2 * a else 2 * Real.sin (a * η j) / η j) := by
    have hre := congrArg Complex.re h3d
    have hre_int : (∫ y in Q, Complex.exp ((inner ℝ y η : ℝ) * Complex.I) ∂volume).re =
        ∫ y in Q, (Complex.exp ((inner ℝ y η : ℝ) * Complex.I)).re ∂volume :=
      (Complex.reCLM.integral_comp_comm hint_exp).symm
    rw [hre_int] at hre
    have hre_lhs : ∀ y : E 3, (Complex.exp ((inner ℝ y η : ℝ) * Complex.I)).re = Real.cos (inner ℝ y η) := by
      intro y
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
      ring
    simp_rw [hre_lhs] at hre
    rw [hre, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hQ_meas : MeasurableSet Q := by
    have hEq : Q = ⋂ j : Fin 3, {y : E 3 | |y j| ≤ a} := by ext y; simp [Q]
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ j)) continuous_const).measurableSet
  have hmain_eq : ∫ y in Q, ‖Complex.exp (-((inner ℝ y η : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ∂volume =
      2 * ((2 * a) ^ 3 - ∏ j : Fin 3, (if η j = 0 then 2 * a else 2 * Real.sin (a * η j) / η j)) := by
    simp_rw [norm_cexp_neg_I_sub_one_sq]
    rw [integral_const_mul, integral_sub (integrableOn_const hQ_fin)
      (by refine Integrable.of_bound (by fun_prop : Continuous fun y : E 3 ↦ Real.cos (inner ℝ y η)).aestronglyMeasurable
            1 (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, hQ_vol, ENNReal.toReal_ofReal (by positivity),
      hcos_int]
  rw [hmain_eq]
  -- Let `s_j = (if η j = 0 then 1 else sin(a η j) / (a η j))`: `|s_j| ≤ 1`, and some `|s_j| ≤ 3/4`!
  let s_val : Fin 3 → ℝ := fun j ↦ if η j = 0 then 1 else Real.sin (a * η j) / (a * η j)
  have hprod_eq : (∏ j : Fin 3, (if η j = 0 then 2 * a else 2 * Real.sin (a * η j) / η j)) =
      (2 * a) ^ 3 * ∏ j : Fin 3, s_val j := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    have hterm : ∀ j : Fin 3, (if η j = 0 then 2 * a else 2 * Real.sin (a * η j) / η j) =
        (2 * a) * s_val j := fun j ↦ by
      dsimp [s_val]; split_ifs with h0
      · ring
      · field_simp [ha.ne', h0]
    rw [hterm 0, hterm 1, hterm 2]; ring
  rw [hprod_eq]
  have hs_le1 : ∀ j : Fin 3, |s_val j| ≤ 1 := fun j ↦ by
    dsimp [s_val]; split_ifs with h0
    · norm_num
    · rw [abs_div, div_le_one (abs_pos.mpr (mul_ne_zero ha.ne' h0))]
      exact Real.abs_sin_le_abs
  have hex_big : ∃ j0 : Fin 3, 1 / (Real.sqrt 3 * t) ≤ |η j0| := by
    by_contra hall; push Not at hall
    have hsq : ‖η‖ ^ 2 < (t⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hb : ∀ j : Fin 3, ‖η j‖ ^ 2 < (1 / (Real.sqrt 3 * t)) ^ 2 := fun j ↦ by
        rw [Real.norm_eq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (η j), hall j]) (hall j)
      have hsum : 3 * (1 / (Real.sqrt 3 * t)) ^ 2 = (t⁻¹) ^ 2 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp [ht.ne']
      linarith [hb 0, hb 1, hb 2]
    have hge : (t⁻¹) ^ 2 ≤ ‖η‖ ^ 2 := pow_le_pow_left₀ (by positivity) hη 2
    linarith
  obtain ⟨j0, hj0⟩ := hex_big
  have hs_j0 : |s_val j0| ≤ 3 / 4 := by
    have hne : η j0 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hj0)
    dsimp [s_val]; rw [if_neg hne, abs_div]
    have hden : (4 : ℝ) / 3 ≤ |a * η j0| := by
      rw [abs_mul, abs_of_pos ha]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsq3 : Real.sqrt 3 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h1 : Real.pi / Real.sqrt 3 ≤ a * |η j0| := by
        dsimp [a]
        calc Real.pi / Real.sqrt 3 = (Real.pi * t) * (1 / (Real.sqrt 3 * t)) := by field_simp [ht.ne']
          _ ≤ (Real.pi * t) * |η j0| := mul_le_mul_of_nonneg_left hj0 (by positivity)
      have h2 : (4 : ℝ) / 3 ≤ Real.pi / Real.sqrt 3 := by
        rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
      linarith
    calc |Real.sin (a * η j0)| / |a * η j0|
        ≤ 1 / ((4 : ℝ) / 3) := div_le_div₀ (by norm_num) (Real.abs_sin_le_one _) (by norm_num) hden
      _ = 3 / 4 := by norm_num
  have hprod_le : ∏ j : Fin 3, s_val j ≤ 3 / 4 := by
    have habs : |∏ j : Fin 3, s_val j| ≤ 3 / 4 := by
      rw [Fin.prod_univ_three, abs_mul, abs_mul]
      fin_cases j0
      · have hs0 : |s_val 0| ≤ 3 / 4 := hs_j0
        calc |s_val 0| * |s_val 1| * |s_val 2| ≤ (3 / 4) * 1 * 1 :=
              mul_le_mul (mul_le_mul hs0 (hs_le1 1) (abs_nonneg _) (by norm_num))
                (hs_le1 2) (abs_nonneg _) (by norm_num)
          _ = 3 / 4 := by ring
      · have hs1 : |s_val 1| ≤ 3 / 4 := hs_j0
        calc |s_val 0| * |s_val 1| * |s_val 2| ≤ 1 * (3 / 4) * 1 :=
              mul_le_mul (mul_le_mul (hs_le1 0) hs1 (abs_nonneg _) (by norm_num))
                (hs_le1 2) (abs_nonneg _) (by norm_num)
          _ = 3 / 4 := by ring
      · have hs2 : |s_val 2| ≤ 3 / 4 := hs_j0
        calc |s_val 0| * |s_val 1| * |s_val 2| ≤ 1 * 1 * (3 / 4) :=
              mul_le_mul (mul_le_mul (hs_le1 0) (hs_le1 1) (abs_nonneg _) (by norm_num))
                hs2 (abs_nonneg _) (by norm_num)
          _ = 3 / 4 := by ring
    exact (le_abs_self _).trans habs
  have hinv : (2 * Real.pi * t) ^ (-3 : ℤ) * (2 * a) ^ 3 = 1 := by
    dsimp [a]; rw [show 2 * (Real.pi * t) = 2 * Real.pi * t by ring,
      zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  have hrewrite : (2 * Real.pi * t) ^ (-3 : ℤ) * (2 * ((2 * a) ^ 3 - (2 * a) ^ 3 * ∏ j : Fin 3, s_val j)) =
      2 * (1 - ∏ j : Fin 3, s_val j) := by
    calc (2 * Real.pi * t) ^ (-3 : ℤ) * (2 * ((2 * a) ^ 3 - (2 * a) ^ 3 * ∏ j : Fin 3, s_val j))
        = 2 * ((2 * Real.pi * t) ^ (-3 : ℤ) * (2 * a) ^ 3) * (1 - ∏ j : Fin 3, s_val j) := by ring
      _ = 2 * (1 - ∏ j : Fin 3, s_val j) := by rw [hinv, mul_one]
  rw [hrewrite]; linarith

end SingletonRect.MatchHelpers
