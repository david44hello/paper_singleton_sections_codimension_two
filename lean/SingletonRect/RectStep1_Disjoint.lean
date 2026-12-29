-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.Defs

/-!
# Proposition 3.1 Building Blocks: Shear Decomposition, Singleton Disjointness, Strip Volume, and Multiplier Bound

Self-contained lemmas for Section 3 of the companion singleton-rectangle paper (`refine:rectsection`):
1. **Shear map & singleton disjointness:** Given `w ∈ ℝ³`, `B ∈ Mat 3 2`, `c ∈ ℝ²`,
   `A = B + c wᵀ`, and `T_{w,B}(y, z) = (⟨w, y⟩, z - B y)`:
   if `T_{w,B}(x) + u • (1, c) = T_{w,B}(x')` for `x, x' ∈ K` and `x ∈ sing A K`, then `u = 0`.
2. **Fourier multiplier bound for uniform translation on `[-a, a]`:**
   `D_a(v) = (1 / (2 a)) ∫_{-a}^a exp(i u v) du - 1` satisfies `|D_a(v)| ≤ min 2 (a * |v|)`.
3. **2D frequency strip volume bound:**
   For `b > 0`, `r > 0`, `R > 0`, `τ : ℝ`, and `ζ ∈ E 2` with `‖ζ‖ ≥ 1 / r`,
   the Lebesgue measure of `{c ∈ [-b, b]² : |τ + ⟨c, ζ⟩| ≤ 2 / R}` is at most `16 * b * r / R`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace SingletonRect.RectHelpers

open KPlane

/-- The rank-one outer product matrix `c wᵀ ∈ Mat 3 2` (`(c wᵀ)_{i,j} = c i * w j`). -/
def outerMat (c : E 2) (w : E 3) : Mat 3 2 :=
  Matrix.of fun i j ↦ c i * w j

/-- The shear map `T_{w,B}(y, z) = (⟨w, y⟩, z - B y)` from `Z 3 2` to `ℝ × E 2`. -/
def shearMap (w : E 3) (B : Mat 3 2) (x : Z 3 2) : ℝ × E 2 :=
  (inner ℝ w x.1, PA B x)

/-- **Lemma 3.A (Matrix decomposition identity).**
`PA (B + outerMat c w) x = PA B x - (inner ℝ w x.1) • c`. -/
theorem PA_add_outerMat (B : Mat 3 2) (c : E 2) (w : E 3) (x : Z 3 2) :
    PA (B + outerMat c w) x = PA B x - (inner ℝ w x.1) • c := by
  ext i
  change x.2 i - ((B + outerMat c w).mulVec x.1.ofLp) i =
    (x.2 i - (B.mulVec x.1.ofLp) i) - (inner ℝ w x.1) * c i
  rw [Matrix.add_mulVec, Pi.add_apply]
  have houter : ((outerMat c w).mulVec x.1.ofLp) i = (inner ℝ w x.1) * c i := by
    simp only [outerMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]
    congr 1; ext j; ring
  linarith [houter]

/-- **Lemma 3.B (Singleton disjointness under translation `u • (1, c)`).**
If `shearMap w B x + (u, u • c) = shearMap w B x'` with `x, x' ∈ K` and `x ∈ sing (B + outerMat c w) K`,
then `x' = x` and `u = 0`. -/
theorem shear_translate_forces_zero (w : E 3) (B : Mat 3 2) (c : E 2) {K : Set (Z 3 2)}
    {x x' : Z 3 2} {u : ℝ}
    (hx_sing : x ∈ sing (B + outerMat c w) K) (hx'K : x' ∈ K)
    (h1 : inner ℝ w x.1 + u = inner ℝ w x'.1)
    (h2 : PA B x + u • c = PA B x') :
    x' = x ∧ u = 0 := by
  have hPA : PA (B + outerMat c w) x' = PA (B + outerMat c w) x := by
    rw [PA_add_outerMat, PA_add_outerMat, ← h1, ← h2, add_smul]
    abel
  have hxx' : x' = x := hx_sing.2 x' hx'K hPA
  subst hxx'
  exact ⟨rfl, by linarith⟩

/-- Pointwise bound `‖exp(i t) - 1‖ ≤ min 2 |t|` for any real `t`. -/
private lemma norm_exp_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ min 2 |t| := by
  rw [le_min_iff]
  refine ⟨?_, ?_⟩
  · calc ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp ((t : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  · have hftc : Complex.exp ((t : ℂ) * Complex.I) - 1 =
        ∫ s in (0 : ℝ)..t, Complex.I * Complex.exp ((s : ℂ) * Complex.I) := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I))
            (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := by
        intro s _
        have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * Complex.I) Complex.I s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
        simpa [mul_comm] using h1.cexp
      have hint : IntervalIntegrable (fun s : ℝ ↦ Complex.I * Complex.exp ((s : ℂ) * Complex.I))
          volume 0 t := by
        exact (Continuous.intervalIntegrable (by fun_prop) 0 t)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    rw [hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (f := fun s : ℝ ↦ Complex.I * Complex.exp ((s : ℂ) * Complex.I)) (a := 0) (b := t)
      (fun s _ ↦ by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul])
    simpa [sub_zero, one_mul] using hle

/-- **Lemma 3.C (Fourier multiplier bound for uniform averaging on `[-a, a]`).**
For `a > 0` and `v : ℝ`,
`‖(1 / (2 * a) : ℂ) * (∫ u in (-a)..a, Complex.exp ((u * v : ℝ) * Complex.I)) - 1‖ ≤ min 2 (a * |v|)`. -/
theorem translation_multiplier_bound {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ‖((1 / (2 * a) : ℝ) : ℂ) *
        (∫ u in (-a)..a, Complex.exp (((u * v : ℝ) : ℂ) * Complex.I)) - 1‖ ≤
      min 2 (a * |v|) := by
  have h1 : (1 : ℂ) = ((1 / (2 * a) : ℝ) : ℂ) * (∫ _u in (-a)..a, (1 : ℂ)) := by
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
    have h2a : (2 * a : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 2 * a ≠ 0)
    push_cast
    field_simp [h2a]
    ring
  have hsub : ((1 / (2 * a) : ℝ) : ℂ) *
      (∫ u in (-a)..a, Complex.exp (((u * v : ℝ) : ℂ) * Complex.I)) - 1 =
      ((1 / (2 * a) : ℝ) : ℂ) *
        (∫ u in (-a)..a, (Complex.exp (((u * v : ℝ) : ℂ) * Complex.I) - 1)) := by
    nth_rw 1 [h1]
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) (-a) a)
      intervalIntegrable_const]
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_le : ‖∫ u in (-a)..a, (Complex.exp (((u * v : ℝ) : ℂ) * Complex.I) - 1)‖ ≤
      min 2 (a * |v|) * |a - (-a)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [uIoc_of_le (by linarith)] at hu
    have huv : |u * v| ≤ a * |v| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hu.1.le, hu.2⟩) (abs_nonneg v)
    exact (norm_exp_I_sub_one_le (u * v)).trans (min_le_min_left 2 huv)
  have habs : |a - (-a)| = 2 * a := by
    rw [sub_neg_eq_add, abs_of_pos (by linarith)]
    ring
  rw [habs] at hint_le
  calc (1 / (2 * a)) * ‖∫ u in (-a)..a, (Complex.exp (((u * v : ℝ) : ℂ) * Complex.I) - 1)‖
      ≤ (1 / (2 * a)) * (min 2 (a * |v|) * (2 * a)) := by gcongr
    _ = min 2 (a * |v|) := by field_simp [show (2 * a : ℝ) ≠ 0 by linarith]

/-- Helper: 1D Lebesgue measure of `{t ∈ [-b, b] : |α + t * β| ≤ L}` is at most `2 * L / |β|`. -/
private lemma volume_real_strip_1d {α β L : ℝ} (hβ : β ≠ 0) (hL : 0 ≤ L) :
    volume {t : ℝ | |α + t * β| ≤ L} ≤ ENNReal.ofReal (2 * L / |β|) := by
  have hsub : {t : ℝ | |α + t * β| ≤ L} ⊆ Icc ((-L - α) / β) ((L - α) / β) ∪
      Icc ((L - α) / β) ((-L - α) / β) := by
    intro t ht
    rw [mem_setOf_eq, abs_le] at ht
    rcases lt_or_gt_of_ne hβ with hneg | hpos
    · right
      exact ⟨(div_le_iff_of_neg hneg).mpr (by linarith),
        (le_div_iff_of_neg hneg).mpr (by linarith)⟩
    · left
      exact ⟨(div_le_iff₀ hpos).mpr (by linarith),
        (le_div_iff₀ hpos).mpr (by linarith)⟩
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · have hsub2 : {t : ℝ | |α + t * β| ≤ L} ⊆ Icc ((L - α) / β) ((-L - α) / β) := by
      intro t ht
      rw [mem_setOf_eq, abs_le] at ht
      exact ⟨(div_le_iff_of_neg hneg).mpr (by linarith),
        (le_div_iff_of_neg hneg).mpr (by linarith)⟩
    calc volume {t : ℝ | |α + t * β| ≤ L}
        ≤ volume (Icc ((L - α) / β) ((-L - α) / β)) := measure_mono hsub2
      _ = ENNReal.ofReal ((-L - α) / β - (L - α) / β) := Real.volume_Icc
      _ = ENNReal.ofReal (2 * L / |β|) := by
          congr 1
          rw [abs_of_neg hneg]
          field_simp [hβ]
          ring
  · have hsub2 : {t : ℝ | |α + t * β| ≤ L} ⊆ Icc ((-L - α) / β) ((L - α) / β) := by
      intro t ht
      rw [mem_setOf_eq, abs_le] at ht
      exact ⟨(div_le_iff₀ hpos).mpr (by linarith),
        (le_div_iff₀ hpos).mpr (by linarith)⟩
    calc volume {t : ℝ | |α + t * β| ≤ L}
        ≤ volume (Icc ((-L - α) / β) ((L - α) / β)) := measure_mono hsub2
      _ = ENNReal.ofReal ((L - α) / β - (-L - α) / β) := Real.volume_Icc
      _ = ENNReal.ofReal (2 * L / |β|) := by
          congr 1
          rw [abs_of_pos hpos]
          field_simp [hβ]
          ring

/-- **Lemma 3.D (2D frequency strip volume bound).**
For `b > 0`, `r > 0`, `R > 0`, `τ : ℝ`, and `ζ : E 2` with `1 / r ≤ ‖ζ‖`,
the Lebesgue measure of `{c : E 2 | (∀ i, |c i| ≤ b) ∧ |τ + inner ℝ c ζ| ≤ 2 / R}` is at most
`ENNReal.ofReal (16 * b * r / R)`. -/
theorem frequency_strip_volume_le {b r R : ℝ} (hb : 0 < b) (hr : 0 < r) (hR : 0 < R)
    (τ : ℝ) {ζ : E 2} (hζ : 1 / r ≤ ‖ζ‖) :
    volume {c : E 2 | (∀ i : Fin 2, |c i| ≤ b) ∧ |τ + inner ℝ c ζ| ≤ 2 / R} ≤
      ENNReal.ofReal (16 * b * r / R) := by
  have hnorm_le : ‖ζ‖ ≤ |ζ 0| + |ζ 1| := by
    have hsq : ‖ζ‖ ^ 2 = (ζ 0) ^ 2 + (ζ 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hnonneg : 0 ≤ |ζ 0| + |ζ 1| := by positivity
    nlinarith [sq_abs (ζ 0), sq_abs (ζ 1), abs_nonneg (ζ 0), abs_nonneg (ζ 1), norm_nonneg ζ]
  have hmax : 1 / (2 * r) ≤ |ζ 0| ∨ 1 / (2 * r) ≤ |ζ 1| := by
    by_contra h
    push Not at h
    have hsum : 1 / (2 * r) + 1 / (2 * r) = 1 / r := by field_simp [hr.ne']; ring
    linarith
  -- Transfer from `E 2` to `ℝ × ℝ` via `PiLp.volume_preserving_toLp` and `volume_preserving_finTwoArrow`.
  have hmp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have hmp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  let e : E 2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume := hmp2.comp hmp1.symm
  have hclosed_S : IsClosed
      {p : ℝ × ℝ | |p.1| ≤ b ∧ |p.2| ≤ b ∧ |τ + (ζ 0 * p.1 + ζ 1 * p.2)| ≤ 2 / R} := by
    have h1 : IsClosed {p : ℝ × ℝ | |p.1| ≤ b} :=
      isClosed_le (continuous_abs.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))) continuous_const
    have h2 : IsClosed {p : ℝ × ℝ | |p.2| ≤ b} :=
      isClosed_le (continuous_abs.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))) continuous_const
    have h3 : IsClosed {p : ℝ × ℝ | |τ + (ζ 0 * p.1 + ζ 1 * p.2)| ≤ 2 / R} := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ |τ + (ζ 0 * p.1 + ζ 1 * p.2)|) :=
        continuous_abs.comp (continuous_const.add
          ((continuous_const.mul (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).add
            (continuous_const.mul (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)))))
      exact isClosed_le hc continuous_const
    exact h1.inter (h2.inter h3)
  have hvol_eq : volume {c : E 2 | (∀ i : Fin 2, |c i| ≤ b) ∧ |τ + inner ℝ c ζ| ≤ 2 / R} =
      volume {p : ℝ × ℝ | |p.1| ≤ b ∧ |p.2| ≤ b ∧ |τ + (ζ 0 * p.1 + ζ 1 * p.2)| ≤ 2 / R} := by
    rw [← hmp.measure_preimage hclosed_S.measurableSet.nullMeasurableSet]
    congr 1; ext c
    simp only [mem_preimage, mem_setOf_eq, e, MeasurableEquiv.trans_apply,
      MeasurableEquiv.finTwoArrow_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, Fin.forall_fin_two]
    have hc0 : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm c) 0 = c 0 := rfl
    have hc1 : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm c) 1 = c 1 := rfl
    rw [hc0, hc1]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, by linarith [show ζ 0 * c 0 + ζ 1 * c 1 = c 0 * ζ 0 + c 1 * ζ 1 by ring]⟩
    · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, by linarith [show c 0 * ζ 0 + c 1 * ζ 1 = ζ 0 * c 0 + ζ 1 * c 1 by ring]⟩
  rw [hvol_eq]
  have hmeas_S : MeasurableSet
      {p : ℝ × ℝ | |p.1| ≤ b ∧ |p.2| ≤ b ∧ |τ + (ζ 0 * p.1 + ζ 1 * p.2)| ≤ 2 / R} :=
    hclosed_S.measurableSet
  rcases hmax with h0 | h1
  · -- Slice over `p.2 ∈ [-b, b]` and bound `p.1`-slice.
    have hζ0 : ζ 0 ≠ 0 := by
      intro hz; rw [hz, abs_zero] at h0; linarith [show (0 : ℝ) < 1 / (2 * r) by positivity]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply_symm hmeas_S]
    calc ∫⁻ y : ℝ, volume ((fun x : ℝ ↦ (x, y)) ⁻¹'
            {p : ℝ × ℝ | |p.1| ≤ b ∧ |p.2| ≤ b ∧ |τ + (ζ 0 * p.1 + ζ 1 * p.2)| ≤ 2 / R}) ∂volume
        ≤ ∫⁻ y : ℝ, (Icc (-b) b).indicator (fun _ ↦ ENNReal.ofReal (8 * r / R)) y ∂volume := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ Icc (-b) b
          · rw [indicator_of_mem hy]
            have hsub : ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | |p.1| ≤ b ∧ |p.2| ≤ b ∧ |τ + (ζ 0 * p.1 + ζ 1 * p.2)| ≤ 2 / R}) ⊆
                {x : ℝ | |(τ + ζ 1 * y) + x * ζ 0| ≤ 2 / R} := by
              intro x hx
              simp only [mem_preimage, mem_setOf_eq] at hx ⊢
              convert hx.2.2 using 2; ring
            refine (measure_mono hsub).trans ((volume_real_strip_1d hζ0 (by positivity)).trans ?_)
            apply ENNReal.ofReal_le_ofReal
            have habs_pos : 0 < |ζ 0| := abs_pos.mpr hζ0
            rw [div_le_div_iff₀ habs_pos hR]
            have hmul : 2 * (2 / R) * R = 4 := by field_simp [hR.ne']; norm_num
            nlinarith [show 0 < 8 * r by positivity, h0,
              show 1 / (2 * r) * (8 * r) = 4 by field_simp [hr.ne']; norm_num]
          · rw [indicator_of_notMem hy]
            have hemp : ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | |p.1| ≤ b ∧ |p.2| ≤ b ∧ |τ + (ζ 0 * p.1 + ζ 1 * p.2)| ≤ 2 / R}) = ∅ := by
              ext x; simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
              intro hx; exact hy (abs_le.mp hx.2.1)
            rw [hemp, measure_empty]
      _ = ENNReal.ofReal (8 * r / R) * volume (Icc (-b) b) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ = ENNReal.ofReal (16 * b * r / R) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  · -- Slice over `p.1 ∈ [-b, b]` and bound `p.2`-slice.
    have hζ1 : ζ 1 ≠ 0 := by
      intro hz; rw [hz, abs_zero] at h1; linarith [show (0 : ℝ) < 1 / (2 * r) by positivity]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply hmeas_S]
    calc ∫⁻ x : ℝ, volume (Prod.mk x ⁻¹'
            {p : ℝ × ℝ | |p.1| ≤ b ∧ |p.2| ≤ b ∧ |τ + (ζ 0 * p.1 + ζ 1 * p.2)| ≤ 2 / R}) ∂volume
        ≤ ∫⁻ x : ℝ, (Icc (-b) b).indicator (fun _ ↦ ENNReal.ofReal (8 * r / R)) x ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ Icc (-b) b
          · rw [indicator_of_mem hx]
            have hsub : (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1| ≤ b ∧ |p.2| ≤ b ∧ |τ + (ζ 0 * p.1 + ζ 1 * p.2)| ≤ 2 / R}) ⊆
                {y : ℝ | |(τ + ζ 0 * x) + y * ζ 1| ≤ 2 / R} := by
              intro y hy
              simp only [mem_preimage, mem_setOf_eq] at hy ⊢
              simpa [add_assoc, mul_comm] using hy.2.2
            refine (measure_mono hsub).trans ((volume_real_strip_1d hζ1 (by positivity)).trans ?_)
            apply ENNReal.ofReal_le_ofReal
            have habs_pos : 0 < |ζ 1| := abs_pos.mpr hζ1
            rw [div_le_div_iff₀ habs_pos hR]
            have hmul : 2 * (2 / R) * R = 4 := by field_simp [hR.ne']; norm_num
            nlinarith [show 0 < 8 * r by positivity, h1,
              show 1 / (2 * r) * (8 * r) = 4 by field_simp [hr.ne']; norm_num]
          · rw [indicator_of_notMem hx]
            have hemp : (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1| ≤ b ∧ |p.2| ≤ b ∧ |τ + (ζ 0 * p.1 + ζ 1 * p.2)| ≤ 2 / R}) = ∅ := by
              ext y; simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
              intro hy; exact hx (abs_le.mp hy.1)
            rw [hemp, measure_empty]
      _ = ENNReal.ofReal (8 * r / R) * volume (Icc (-b) b) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ = ENNReal.ofReal (16 * b * r / R) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

end SingletonRect.RectHelpers
