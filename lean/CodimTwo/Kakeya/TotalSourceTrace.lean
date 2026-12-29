-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.SlabDefs
import KPlaneVisibility.SourceAverage
import KPlaneVisibility.LADefs

/-!
# Total-source Fourier trace bound for scalar projection suprema

Formalizes the "Using the total source" bound of this paper (version 3)
(`singleton_sections_codimension_two_v3.tex`, lines 8009–8035):

- `projSupPA`: scalar projection supremum of a finite measure `ρ` along direction `Q` at `A`.
- `total_source_projSup_decomp`: decomposes `projSupPA t ρ Q A` uniformly in `Q ∈ O(2)` into a
  low-frequency term `C * m * D` plus a measurable `Q`-independent error `E_D A` with
  `∫⁻ A in box 4 2 b, E_D A ^ 2 ≤ C * m * D ^ (3 - s)`.
- `total_source_list_bound`: corollary over measurable matrix sets `S ⊆ box 4 2 b` and direction
  fibers `Qual A` of Haar measure at most `H`, via `D = (t ^ σ) ^ (-(1 / (s - 1)))` and
  Cauchy–Schwarz.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace CodimTwo.Kakeya

open KPlane CodimTwo

/-- Scalar projection supremum of a finite measure `ρ` along direction `Q` at matrix `A`. -/
def projSupPA (t : ℝ) (ρ : Measure (Z 4 2))
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) : ℝ≥0∞ :=
  ⨆ u : ℝ, ENNReal.ofReal (t⁻¹ * ∫ z, (1 + (((rot (j := 1) Q (PA A z)) 1 - u) / t) ^ 2)⁻¹ ∂ρ)

/-! ### Auxiliary inequalities: Cauchy–Schwarz in `ℝ≥0∞` and weighted `tsum` -/

private lemma ennreal_cs {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * (∫⁻ x, g x ^ 2 ∂μ) := by
  set A := ∫⁻ x, f x ^ 2 ∂μ
  set B := ∫⁻ x, g x ^ 2 ∂μ
  by_cases hA0 : A = 0
  · have hfae : ∀ᵐ x ∂μ, f x ^ 2 = 0 := (lintegral_eq_zero_iff (hf.pow_const 2)).mp hA0
    have hzero : ∫⁻ x, f x * g x ∂μ = 0 := by
      refine (lintegral_eq_zero_iff (hf.mul hg)).mpr ?_
      filter_upwards [hfae] with x hx
      have hfx : f x = 0 := by
        by_contra h
        exact absurd hx (pow_ne_zero 2 h)
      simp [hfx]
    simp [hzero]
  by_cases hB0 : B = 0
  · have hgae : ∀ᵐ x ∂μ, g x ^ 2 = 0 := (lintegral_eq_zero_iff (hg.pow_const 2)).mp hB0
    have hzero : ∫⁻ x, f x * g x ∂μ = 0 := by
      refine (lintegral_eq_zero_iff (hf.mul hg)).mpr ?_
      filter_upwards [hgae] with x hx
      have hgx : g x = 0 := by
        by_contra h
        exact absurd hx (pow_ne_zero 2 h)
      simp [hgx]
    simp [hzero]
  by_cases hAt : A = ∞
  · rw [hAt, ENNReal.top_mul hB0]; exact le_top
  by_cases hBt : B = ∞
  · rw [hBt, ENNReal.mul_top hA0]; exact le_top
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hA0 hAt
  have hBr : 0 < B.toReal := ENNReal.toReal_pos hB0 hBt
  let s : ℝ := Real.sqrt (B.toReal / A.toReal)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hBr hAr)
  have hpt : ∀ x, (2 : ℝ≥0∞) * (f x * g x) ≤
      ENNReal.ofReal s * f x ^ 2 + ENNReal.ofReal s⁻¹ * g x ^ 2 := by
    intro x
    by_cases hfx : f x = ∞
    · rw [hfx]; simp [(ENNReal.ofReal_pos.mpr hs).ne']
    by_cases hgx : g x = ∞
    · rw [hgx]; simp [(ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne']
    have hf' : ENNReal.ofReal (f x).toReal = f x := ENNReal.ofReal_toReal hfx
    have hg' : ENNReal.ofReal (g x).toReal = g x := ENNReal.ofReal_toReal hgx
    rw [← hf', ← hg', ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul hs.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : 0 ≤ (Real.sqrt s * (f x).toReal - (Real.sqrt s)⁻¹ * (g x).toReal) ^ 2 :=
      sq_nonneg _
    have hexp : (Real.sqrt s * (f x).toReal - (Real.sqrt s)⁻¹ * (g x).toReal) ^ 2 =
        Real.sqrt s ^ 2 * (f x).toReal ^ 2 -
          2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * ((f x).toReal * (g x).toReal) +
          (Real.sqrt s)⁻¹ ^ 2 * (g x).toReal ^ 2 := by ring
    rw [hexp, Real.sq_sqrt hs.le, inv_pow, Real.sq_sqrt hs.le,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne', mul_one] at hsq
    linarith
  have h2 : (2 : ℝ≥0∞) * ∫⁻ x, f x * g x ∂μ ≤
      ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B := by
    calc
      (2 : ℝ≥0∞) * ∫⁻ x, f x * g x ∂μ = ∫⁻ x, (2 : ℝ≥0∞) * (f x * g x) ∂μ :=
        (lintegral_const_mul _ (hf.mul hg)).symm
      _ ≤ ∫⁻ x, (ENNReal.ofReal s * f x ^ 2 + ENNReal.ofReal s⁻¹ * g x ^ 2) ∂μ :=
        lintegral_mono hpt
      _ = ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B := by
        rw [lintegral_add_left (f := fun x => ENNReal.ofReal s * f x ^ 2)
            (measurable_const.mul (hf.pow_const 2)),
          lintegral_const_mul _ (hf.pow_const 2),
          lintegral_const_mul _ (hg.pow_const 2)]
  have hsum : ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B =
      (2 : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal)) := by
    have h1 : s * A.toReal = Real.sqrt (A.toReal * B.toReal) := by
      unfold s
      calc Real.sqrt (B.toReal / A.toReal) * A.toReal
          = Real.sqrt (B.toReal / A.toReal) * Real.sqrt (A.toReal ^ 2) := by
            rw [Real.sqrt_sq hAr.le]
        _ = Real.sqrt (B.toReal / A.toReal * A.toReal ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (A.toReal * B.toReal) := by congr 1; field_simp
    have h2' : s⁻¹ * B.toReal = Real.sqrt (A.toReal * B.toReal) := by
      unfold s
      calc (Real.sqrt (B.toReal / A.toReal))⁻¹ * B.toReal
          = Real.sqrt (A.toReal / B.toReal) * Real.sqrt (B.toReal ^ 2) := by
            rw [← Real.sqrt_inv, inv_div, Real.sqrt_sq hBr.le]
        _ = Real.sqrt (A.toReal / B.toReal * B.toReal ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (A.toReal * B.toReal) := by congr 1; field_simp
    calc ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B
        = ENNReal.ofReal s * ENNReal.ofReal A.toReal +
            ENNReal.ofReal s⁻¹ * ENNReal.ofReal B.toReal := by
          rw [ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal hBt]
      _ = ENNReal.ofReal (s * A.toReal + s⁻¹ * B.toReal) := by
          rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (2 * Real.sqrt (A.toReal * B.toReal)) := by
          congr 1; linarith
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hsum] at h2
  have hfin_int : ∫⁻ x, f x * g x ∂μ ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top (by norm_num)] at h2
    exact absurd (top_le_iff.mp h2) (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  have hle : ∫⁻ x, f x * g x ∂μ ≤ ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal)) := by
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      show ((2 : ℝ≥0∞)).toReal = 2 by norm_num] at hr
    rw [← ENNReal.ofReal_toReal hfin_int]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal))) ^ 2 :=
      pow_le_pow_left hle 2
    _ = ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal) ^ 2) :=
      (ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2).symm
    _ = ENNReal.ofReal (A.toReal * B.toReal) := by
      rw [Real.sq_sqrt (by positivity)]
    _ = A * B := by
      rw [ENNReal.ofReal_mul hAr.le, ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal hBt]

private lemma ennreal_le_ofReal_sqrt_of_sq_le {x : ℝ≥0∞} {y : ℝ} (hy : 0 ≤ y)
    (h : x ^ 2 ≤ ENNReal.ofReal y) :
    x ≤ ENNReal.ofReal (Real.sqrt y) := by
  have hx : x ≠ ∞ := by
    intro htop
    rw [htop] at h
    have : (∞ : ℝ≥0∞) ^ 2 = ∞ := by simp
    rw [this] at h
    exact absurd (top_le_iff.mp h) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hx] at h ⊢
  rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg] at h
  have hreal : x.toReal ^ 2 ≤ y := by
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hy] at h'
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hreal)

private lemma ennreal_tsum_sq_le {r : ℝ} (hr : 0 < r) (a : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, a k) ^ 2 ≤
      (∑' k : ℕ, ENNReal.ofReal (r ^ k)) *
        (∑' k : ℕ, ENNReal.ofReal ((r⁻¹) ^ k) * a k ^ 2) := by
  let f : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.sqrt (r ^ k))
  let g : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.sqrt ((r⁻¹) ^ k)) * a k
  have hfg : ∀ k : ℕ, f k * g k = a k := by
    intro k
    dsimp only [f, g]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow,
      Real.sqrt_one, ENNReal.ofReal_one, one_mul]
  have hf2 : ∀ k : ℕ, f k ^ 2 = ENNReal.ofReal (r ^ k) := by
    intro k
    dsimp only [f]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hg2 : ∀ k : ℕ, g k ^ 2 = ENNReal.ofReal ((r⁻¹) ^ k) * a k ^ 2 := by
    intro k
    dsimp only [g]
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hcs := ennreal_cs (Measure.count : Measure ℕ) (f := f) (g := g)
    (measurable_of_countable f) (measurable_of_countable g)
  simp_rw [lintegral_count, hfg, hf2, hg2] at hcs
  exact hcs

/-! ### Graph spectral energy average from `KPlaneVisibility.SourceAverage` -/

private lemma graph_source_square {b K s : ℝ} (hb : 0 < b) (_hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        Frost ρ s K →
        ∀ t : ℝ, 0 < t →
          ∫⁻ A in box 4 2 b, ENNReal.ofReal (SE 1 t (ρ.map (PA A))) ∂volume ≤
            ENNReal.ofReal (C * (ρ univ).toReal * t ^ (s - 2)) := by
  obtain ⟨A, c, hA, hc, hSE⟩ :=
    lintegral_SE_le (k := 4) (m := 2) (by norm_num) (by norm_num) 1 (by norm_num) b hb
  obtain ⟨G, hG, hgf⟩ := la_gauss_frost (X := Z 4 2) hc s K
  refine ⟨(A + 1) * (G + 1), by positivity, fun ρ _ hfr t ht => ?_⟩
  have hgZ_enn : ENNReal.ofReal (gZ c t ρ) ≤ ENNReal.ofReal (G * (ρ univ).toReal * t ^ s) := by
    calc ENNReal.ofReal (gZ c t ρ)
        ≤ ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / t ^ 2)) ∂ρ ∂ρ :=
          la_gZ_le ρ
      _ ≤ ∫⁻ _z, ENNReal.ofReal (G * t ^ s) ∂ρ :=
          lintegral_mono fun z => hgf ρ hfr z t ht
      _ = ENNReal.ofReal (G * t ^ s) * ρ univ := lintegral_const _
      _ = ENNReal.ofReal (G * (ρ univ).toReal * t ^ s) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hgZ_nn : 0 ≤ gZ c t ρ := by
    unfold gZ
    exact integral_nonneg fun z => integral_nonneg fun w => (Real.exp_pos _).le
  have hgZ : gZ c t ρ ≤ G * (ρ univ).toReal * t ^ s := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgZ_enn
    rwa [ENNReal.toReal_ofReal hgZ_nn,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ G * (ρ univ).toReal * t ^ s)] at h
  have hpow : t ^ (-((2 : ℕ) : ℝ)) * t ^ s = t ^ (s - 2) := by
    rw [← Real.rpow_add ht]
    congr 1; norm_num; ring
  refine (hSE ρ t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  calc A * t ^ (-((2 : ℕ) : ℝ)) * gZ c t ρ
      ≤ A * t ^ (-((2 : ℕ) : ℝ)) * (G * (ρ univ).toReal * t ^ s) :=
        mul_le_mul_of_nonneg_left hgZ (by positivity)
    _ = A * G * (ρ univ).toReal * (t ^ (-((2 : ℕ) : ℝ)) * t ^ s) := by ring
    _ = A * G * (ρ univ).toReal * t ^ (s - 2) := by rw [hpow]
    _ ≤ (A + 1) * (G + 1) * (ρ univ).toReal * t ^ (s - 2) := by
        have hAG : A * G ≤ (A + 1) * (G + 1) := by nlinarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hAG ENNReal.toReal_nonneg) (by positivity)

/-! ### Support radius bound for `PA A z` -/

private lemma norm_PA_le_of_mem_box {R b : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b)
    {A : Mat 4 2} (hA : A ∈ box 4 2 b) {z : Z 4 2} (hz : z ∈ Metric.closedBall (0 : Z 4 2) R) :
    ‖PA A z‖ ≤ R * (1 + 6 * b) := by
  have hz_norm : ‖z‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz1 : ‖z.1‖ ≤ R := (le_max_left ‖z.1‖ ‖z.2‖).trans hz_norm
  have hz2 : ‖z.2‖ ≤ R := (le_max_right ‖z.1‖ ‖z.2‖).trans hz_norm
  have hlin_coord : ∀ i : Fin 2, |(Matrix.toEuclideanLin A z.1) i| ≤ 4 * b * R := by
    intro i
    change |∑ j : Fin 4, A i j * z.1 j| ≤ 4 * b * R
    calc |∑ j : Fin 4, A i j * z.1 j|
        ≤ ∑ j : Fin 4, |A i j * z.1 j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 4, b * R := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hzj : |z.1 j| ≤ R := by
            have h1 : ‖z.1 j‖ ≤ ‖z.1‖ := PiLp.norm_apply_le z.1 j
            rw [Real.norm_eq_abs] at h1
            exact h1.trans hz1
          exact mul_le_mul (hA i j) hzj (abs_nonneg _) hb
      _ = 4 * b * R := by simp [mul_assoc]
  have hlin_sq : ‖Matrix.toEuclideanLin A z.1‖ ^ 2 ≤ (6 * b * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 := hlin_coord 0
    have h1 := hlin_coord 1
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg ((Matrix.toEuclideanLin A z.1) 0),
      abs_nonneg ((Matrix.toEuclideanLin A z.1) 1)]
  have hlin : ‖Matrix.toEuclideanLin A z.1‖ ≤ 6 * b * R := by
    have h6 : 0 ≤ 6 * b * R := by positivity
    nlinarith [norm_nonneg (Matrix.toEuclideanLin A z.1), hlin_sq, h6]
  calc ‖PA A z‖ = ‖z.2 - Matrix.toEuclideanLin A z.1‖ := rfl
    _ ≤ ‖z.2‖ + ‖Matrix.toEuclideanLin A z.1‖ := norm_sub_le _ _
    _ ≤ R + 6 * b * R := add_le_add hz2 hlin
    _ = R * (1 + 6 * b) := by ring

/-! ### 1D Gaussian and Cauchy Fourier identities on `ℝ` -/

private lemma gauss_fourier_real {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ ξ : ℝ, ((Real.exp (-a * ξ ^ 2) : ℝ) : ℂ) *
        Complex.exp (((x * ξ : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-x ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  let e1 : E 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he1 : MeasurePreserving e1 volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  let u : E 1 := WithLp.toLp 2 (fun _ : Fin 1 => x)
  have hu_norm : ‖u‖ = |x| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, sq_abs]
    simp [u]
  set t : ℝ := Real.sqrt (2 * a)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hJ := J_eq_fourier (Measure.dirac u) (Measure.dirac (0 : E 1)) ht
  have hcf_u : ∀ ξ : E 1, charFun (Measure.dirac u) ξ =
      Complex.exp (((inner ℝ u ξ : ℝ) : ℂ) * Complex.I) := fun ξ => by simp [charFun]
  have hcf_0 : ∀ ξ : E 1, charFun (Measure.dirac (0 : E 1)) ξ = 1 := fun ξ => by simp [charFun]
  have hJval : J t (Measure.dirac u) (Measure.dirac (0 : E 1)) =
      t ^ (-(1 : ℝ)) * Real.exp (-x ^ 2 / (4 * a)) := by
    simp only [J, gE, integral_dirac, sub_zero, ht2, Nat.cast_one, hu_norm, sq_abs]
    congr 2; ring
  have hexp : ∀ ξ : E 1, -(t ^ 2 * ‖ξ‖ ^ 2) / 2 = -a * ‖ξ‖ ^ 2 := fun ξ => by rw [ht2]; ring
  simp_rw [hcf_u, hcf_0, map_one, mul_one, hexp] at hJ
  rw [hJval] at hJ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmul : (2 * Real.pi) ^ ((1 : ℝ) / 2) * t ^ (-(1 : ℝ)) = Real.sqrt (Real.pi / a) := by
    rw [← Real.sqrt_eq_rpow, Real.rpow_neg ht.le, Real.rpow_one, ← div_eq_mul_inv,
      show t = Real.sqrt (2 * a) from rfl, ← Real.sqrt_div (by positivity)]
    congr 1; field_simp
  have hcancel : (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add h2pi_pos]
    have : (1 : ℝ) / 2 + -((1 : ℕ) : ℝ) / 2 = 0 := by norm_num
    rw [this, Real.rpow_zero, Complex.ofReal_one]
  have hE1 : ∫ v : E 1, Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-x ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    calc ∫ v : E 1, Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ)
        = (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            ((((2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              ∫ v : E 1, Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
                ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ)) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ = (((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            ((t ^ (-(1 : ℝ)) * Real.exp (-x ^ 2 / (4 * a)) : ℝ) : ℂ) := by
          rw [← hJ]
      _ = ((Real.sqrt (Real.pi / a) * Real.exp (-x ^ 2 / (4 * a)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_assoc, hmul]
  have hcomp : ∫ v : E 1, ((Real.exp (-a * (e1 v) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((x * e1 v : ℝ) : ℂ) * Complex.I) =
      ∫ ξ : ℝ, ((Real.exp (-a * ξ ^ 2) : ℝ) : ℂ) *
        Complex.exp (((x * ξ : ℝ) : ℂ) * Complex.I) :=
    he1.integral_comp' (g := fun ξ : ℝ => ((Real.exp (-a * ξ ^ 2) : ℝ) : ℂ) *
      Complex.exp (((x * ξ : ℝ) : ℂ) * Complex.I))
  rw [← hcomp, ← hE1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  have hv_norm : ‖v‖ ^ 2 = (e1 v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    change ‖v 0‖ ^ 2 = (v 0) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  have hv_inner : inner ℝ u v = x * e1 v := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    change v 0 * x = x * v 0
    ring
  rw [hv_norm, hv_inner, mul_comm]

private lemma integrable_exp_neg_abs {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : ℝ => Real.exp (-t * |ξ|)) volume := by
  have hpos : IntegrableOn (fun ξ : ℝ => Real.exp (-t * |ξ|)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ => Real.exp (-t * ξ)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine h1.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    rw [abs_of_pos hξ]
  have hneg : IntegrableOn (fun ξ : ℝ => Real.exp (-t * |ξ|)) (Iic 0) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ => Real.exp (t * ξ)) (Iic 0) volume :=
      integrableOn_exp_mul_Iic ht 0
    refine h1.congr_fun (fun ξ hξ => ?_) measurableSet_Iic
    dsimp only
    rw [abs_of_nonpos hξ]
    congr 1; ring
  have hunion : (Iic (0 : ℝ) ∪ Ioi 0) = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hneg.union hpos

private lemma cauchy_fourier_real {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ ξ : ℝ, ((Real.exp (-t * |ξ|) : ℝ) : ℂ) *
        Complex.exp (((x * ξ : ℝ) : ℂ) * Complex.I) =
      ((2 * (t⁻¹ * (1 + (x / t) ^ 2)⁻¹) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun ξ =>
    ((Real.exp (-t * |ξ|) : ℝ) : ℂ) * Complex.exp (((x * ξ : ℝ) : ℂ) * Complex.I)
  have hf_int : Integrable f volume := by
    refine (integrable_exp_neg_abs ht).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const))).aestronglyMeasurable
    · simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : ‖Complex.exp (((x * ξ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        simpa using la_norm_e (-(x * ξ))
      rw [h1, mul_one]
  have hsplit : ∫ ξ : ℝ, f ξ = (∫ ξ in Iic (0 : ℝ), f ξ) + (∫ ξ in Ioi (0 : ℝ), f ξ) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi,
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn]
  have hIoi : ∫ ξ in Ioi (0 : ℝ), f ξ = (((t : ℂ) - (x : ℂ) * Complex.I)⁻¹) := by
    have hcongr : Set.EqOn f (fun ξ : ℝ => Complex.exp (((-(t : ℂ) + (x : ℂ) * Complex.I)) * ξ))
        (Ioi (0 : ℝ)) := by
      intro ξ hξ
      dsimp only [f]
      rw [abs_of_pos hξ, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hre : (-(t : ℂ) + (x : ℂ) * Complex.I).re < 0 := by simp [ht]
    rw [integral_exp_mul_complex_Ioi hre 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [neg_div, ← div_neg, one_div]
    congr 1; ring
  have hIic : ∫ ξ in Iic (0 : ℝ), f ξ = (((t : ℂ) + (x : ℂ) * Complex.I)⁻¹) := by
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)
    rw [neg_zero] at hneg
    rw [← hneg]
    have hcongr : Set.EqOn (fun ξ : ℝ => f (-ξ))
        (fun ξ : ℝ => Complex.exp (((-(t : ℂ) - (x : ℂ) * Complex.I)) * ξ)) (Ioi (0 : ℝ)) := by
      intro ξ hξ
      dsimp only [f]
      rw [abs_neg, abs_of_pos hξ, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hre : (-(t : ℂ) - (x : ℂ) * Complex.I).re < 0 := by simp [ht]
    rw [integral_exp_mul_complex_Ioi hre 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [neg_div, ← div_neg, one_div]
    congr 1; ring
  rw [hsplit, hIic, hIoi]
  have hne1 : (t : ℂ) + (x : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hne2 : (t : ℂ) - (x : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hdenom_pos : (0 : ℝ) < t ^ 2 + x ^ 2 := by positivity
  have hdenom_ne : ((t ^ 2 + x ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdenom_pos.ne'
  have hreal_eq : 2 * (t⁻¹ * (1 + (x / t) ^ 2)⁻¹) = 2 * t / (t ^ 2 + x ^ 2) := by
    field_simp
  rw [hreal_eq]
  push_cast
  have hprod : ((t : ℂ) + (x : ℂ) * Complex.I) * ((t : ℂ) - (x : ℂ) * Complex.I) =
      (t : ℂ) ^ 2 + (x : ℂ) ^ 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [inv_add_inv hne1 hne2, hprod]
  congr 1; ring

/-! ### Coordinate/rotation volume-preserving equivalence on `E 2` -/

private def rotCoordEquiv (Q : Matrix.orthogonalGroup (Fin 2) ℝ) : E 2 ≃ᵐ ℝ × ℝ :=
  (orthIso Q).toHomeomorph.toMeasurableEquiv.trans
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ)))

private lemma rotCoordEquiv_apply (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (ζ : E 2) :
    rotCoordEquiv Q ζ = ((rot (j := 1) Q ζ) 0, (rot (j := 1) Q ζ) 1) := rfl

private lemma measurePreserving_rotCoordEquiv (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    MeasurePreserving (rotCoordEquiv Q) volume volume :=
  ((MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))).comp
    (orthIso Q).measurePreserving

private lemma inner_eq_rot_coords (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (y ζ : E 2) :
    inner ℝ y ζ = (rot (j := 1) Q y) 0 * (rot (j := 1) Q ζ) 0 +
      (rot (j := 1) Q y) 1 * (rot (j := 1) Q ζ) 1 := by
  have h := (orthIso Q).inner_map_map y ζ
  change inner ℝ (rot (j := 1) Q y) (rot (j := 1) Q ζ) = inner ℝ y ζ at h
  rw [← h, PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-! ### Pointwise Fourier majorant for the Cauchy projection integral -/

private lemma cauchy_proj_le_lintegral {R b t : ℝ} (hR : 1 ≤ R) (hb : 0 < b) (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (hsupp : ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0)
    {A : Mat 4 2} (hA : A ∈ box 4 2 b)
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (u : ℝ) :
    let R₀ := R * (1 + 6 * b)
    ENNReal.ofReal (t⁻¹ * ∫ z, (1 + (((rot (j := 1) Q (PA A z)) 1 - u) / t) ^ 2)⁻¹ ∂ρ) ≤
      ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) *
        ∫⁻ ζ : E 2, ENNReal.ofReal
          (Real.exp (-R₀ ^ 2 * (rot (j := 1) Q ζ 0) ^ 2 / 2) *
            ‖charFun (ρ.map (PA A)) ζ‖) ∂volume := by
  intro R₀
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR₀2 : 0 < R₀ ^ 2 / 2 := by positivity
  -- Step 1: Bound the spatial integrand by `2 * exp(-(y 0)^2 / (2 R₀^2)) * (t⁻¹ * (1 + ...)^(-1))`.
  let G : Z 4 2 → ℝ := fun z =>
    t⁻¹ * (1 + (((rot (j := 1) Q (PA A z)) 1 - u) / t) ^ 2)⁻¹
  let H : Z 4 2 → ℝ := fun z =>
    2 * Real.exp (-((rot (j := 1) Q (PA A z)) 0) ^ 2 / (2 * R₀ ^ 2)) * G z
  have hG_nn : ∀ z, 0 ≤ G z := fun z => by dsimp only [G]; positivity
  have hG_le : ∀ z, G z ≤ t⁻¹ := fun z => by
    dsimp only [G]
    have h1 : (1 : ℝ) ≤ 1 + (((rot (j := 1) Q (PA A z)) 1 - u) / t) ^ 2 := by
      linarith [sq_nonneg (((rot (j := 1) Q (PA A z)) 1 - u) / t)]
    have h2 : (1 + (((rot (j := 1) Q (PA A z)) 1 - u) / t) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ h1
    simpa using mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht.le)
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun z : Z 4 2 => (rot (j := 1) Q (PA A z)) 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
        (la_cont_rot continuous_const (la_cont_PA continuous_const continuous_id))
    dsimp only [G]
    refine continuous_const.mul (Continuous.inv₀ ?_ fun z => by positivity)
    exact continuous_const.add (((h1.sub continuous_const).div_const t).pow 2)
  have hH_cont : Continuous H := by
    have h0 : Continuous (fun z : Z 4 2 => (rot (j := 1) Q (PA A z)) 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
        (la_cont_rot continuous_const (la_cont_PA continuous_const continuous_id))
    dsimp only [H]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (((h0.pow 2).neg).div_const _))).mul hG_cont
  have hG_int : Integrable G ρ := by
    refine (integrable_const t⁻¹).mono' hG_cont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hG_nn z)]; exact hG_le z
  have hH_int : Integrable H ρ := by
    refine (integrable_const (2 * t⁻¹)).mono' hH_cont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hnn : 0 ≤ H z := by dsimp only [H]; positivity
    rw [Real.norm_of_nonneg hnn]
    dsimp only [H]
    have hexp : Real.exp (-((rot (j := 1) Q (PA A z)) 0) ^ 2 / (2 * R₀ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc 2 * Real.exp (-((rot (j := 1) Q (PA A z)) 0) ^ 2 / (2 * R₀ ^ 2)) * G z
        ≤ 2 * 1 * t⁻¹ := by gcongr; exact hG_le z
      _ = 2 * t⁻¹ := by ring
  have hGH_ae : ∀ᵐ z ∂ρ, G z ≤ H z := by
    have hball : ∀ᵐ z ∂ρ, z ∈ Metric.closedBall (0 : Z 4 2) R := by
      rw [ae_iff]; exact hsupp
    filter_upwards [hball] with z hz
    have hPA : ‖PA A z‖ ≤ R₀ := norm_PA_le_of_mem_box (by linarith) hb.le hA hz
    have hy0 : |(rot (j := 1) Q (PA A z)) 0| ≤ R₀ := by
      have h1 : ‖(rot (j := 1) Q (PA A z)) 0‖ ≤ ‖rot (j := 1) Q (PA A z)‖ :=
        PiLp.norm_apply_le _ 0
      rw [Real.norm_eq_abs, show ‖rot (j := 1) Q (PA A z)‖ = ‖PA A z‖ from
        (orthIso Q).norm_map _] at h1
      exact h1.trans hPA
    have hsq : ((rot (j := 1) Q (PA A z)) 0) ^ 2 ≤ R₀ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy0 2
    have harg : -(1 / 2 : ℝ) ≤ -((rot (j := 1) Q (PA A z)) 0) ^ 2 / (2 * R₀ ^ 2) := by
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R₀ ^ 2)]
      nlinarith
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-((rot (j := 1) Q (PA A z)) 0) ^ 2 / (2 * R₀ ^ 2)) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      exact h1.trans (Real.exp_le_exp.mpr harg)
    dsimp only [H]
    have : 1 ≤ 2 * Real.exp (-((rot (j := 1) Q (PA A z)) 0) ^ 2 / (2 * R₀ ^ 2)) := by linarith
    calc G z = 1 * G z := (one_mul _).symm
      _ ≤ 2 * Real.exp (-((rot (j := 1) Q (PA A z)) 0) ^ 2 / (2 * R₀ ^ 2)) * G z :=
        mul_le_mul_of_nonneg_right this (hG_nn z)
  have hstep1 : t⁻¹ * ∫ z, (1 + (((rot (j := 1) Q (PA A z)) 1 - u) / t) ^ 2)⁻¹ ∂ρ ≤
      ∫ z, H z ∂ρ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hG_int hH_int hGH_ae
  -- Step 2: Express `H z` via the 2D product Fourier integral over `E 2`.
  let W : E 2 → ℝ := fun ζ =>
    Real.exp (-R₀ ^ 2 * (rot (j := 1) Q ζ 0) ^ 2 / 2) * Real.exp (-t * |rot (j := 1) Q ζ 1|)
  let K : Z 4 2 → E 2 → ℂ := fun z ζ =>
    ((W ζ : ℝ) : ℂ) *
      Complex.exp (((inner ℝ (PA A z) ζ - u * rot (j := 1) Q ζ 1 : ℝ) : ℂ) * Complex.I)
  have hW_int_prod : Integrable
      (fun p : ℝ × ℝ => Real.exp (-R₀ ^ 2 * p.1 ^ 2 / 2) * Real.exp (-t * |p.2|)) volume := by
    have h1 : Integrable (fun ξ₀ : ℝ => Real.exp (-(R₀ ^ 2 / 2) * ξ₀ ^ 2)) volume :=
      integrable_exp_neg_mul_sq hR₀2
    have h1' : Integrable (fun ξ₀ : ℝ => Real.exp (-R₀ ^ 2 * ξ₀ ^ 2 / 2)) volume :=
      h1.congr (ae_of_all _ fun ξ₀ => by dsimp only; congr 1; ring)
    exact h1'.mul_prod (integrable_exp_neg_abs ht)
  have hW_int : Integrable W volume := by
    have heq : W = (fun p : ℝ × ℝ => Real.exp (-R₀ ^ 2 * p.1 ^ 2 / 2) * Real.exp (-t * |p.2|)) ∘
        rotCoordEquiv Q := rfl
    rw [heq]
    exact ((measurePreserving_rotCoordEquiv Q).integrable_comp_emb
      (rotCoordEquiv Q).measurableEmbedding).mpr hW_int_prod
  have hW_nn : ∀ ζ, 0 ≤ W ζ := fun ζ => by dsimp only [W]; positivity
  have hK_cont : Continuous (Function.uncurry K) := by
    have hrot0 : Continuous (fun p : Z 4 2 × E 2 => rot (j := 1) Q p.2 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
        (la_cont_rot continuous_const continuous_snd)
    have hrot1 : Continuous (fun p : Z 4 2 × E 2 => rot (j := 1) Q p.2 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
        (la_cont_rot continuous_const continuous_snd)
    have hW_c : Continuous (fun p : Z 4 2 × E 2 => W p.2) :=
      (Real.continuous_exp.comp
        (((continuous_const.mul (hrot0.pow 2)).div_const 2))).mul
        (Real.continuous_exp.comp (continuous_const.mul hrot1.abs))
    have hinner_c : Continuous (fun p : Z 4 2 × E 2 => inner ℝ (PA A p.1) p.2) :=
      (la_cont_PA continuous_const continuous_fst).inner continuous_snd
    change Continuous (fun p : Z 4 2 × E 2 => ((W p.2 : ℝ) : ℂ) *
      Complex.exp (((inner ℝ (PA A p.1) p.2 - u * rot (j := 1) Q p.2 1 : ℝ) : ℂ) * Complex.I))
    exact (Complex.continuous_ofReal.comp hW_c).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hinner_c.sub (continuous_const.mul hrot1))).mul
          continuous_const))
  have hK_int : Integrable (Function.uncurry K) (ρ.prod volume) := by
    have hdom : Integrable (fun p : Z 4 2 × E 2 => W p.2) (ρ.prod volume) := by
      simpa using (integrable_const (1 : ℝ) (μ := ρ)).mul_prod hW_int
    refine hdom.mono' hK_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Function.uncurry_apply_pair]
    dsimp only [K]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn p.2)]
    have h1 : ‖Complex.exp
        (((inner ℝ (PA A p.1) p.2 - u * rot (j := 1) Q p.2 1 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      simpa using la_norm_e (-(inner ℝ (PA A p.1) p.2 - u * rot (j := 1) Q p.2 1))
    rw [h1, mul_one]
  -- Evaluate the inner `ζ`-integral for each fixed `z`.
  have hinner_zeta : ∀ z : Z 4 2,
      ∫ ζ : E 2, K z ζ ∂volume =
        ((Real.sqrt (2 * Real.pi) / R₀ * H z : ℝ) : ℂ) := by
    intro z
    set y0 : ℝ := (rot (j := 1) Q (PA A z)) 0
    set y1 : ℝ := (rot (j := 1) Q (PA A z)) 1 - u
    let g0 : ℝ → ℂ := fun ξ₀ =>
      ((Real.exp (-(R₀ ^ 2 / 2) * ξ₀ ^ 2) : ℝ) : ℂ) *
        Complex.exp (((y0 * ξ₀ : ℝ) : ℂ) * Complex.I)
    let g1 : ℝ → ℂ := fun ξ₁ =>
      ((Real.exp (-t * |ξ₁|) : ℝ) : ℂ) *
        Complex.exp (((y1 * ξ₁ : ℝ) : ℂ) * Complex.I)
    have hK_eq : ∀ ζ : E 2, K z ζ = g0 (rotCoordEquiv Q ζ).1 * g1 (rotCoordEquiv Q ζ).2 := by
      intro ζ
      dsimp only [K, W, g0, g1]
      rw [rotCoordEquiv_apply]
      have harg : inner ℝ (PA A z) ζ - u * rot (j := 1) Q ζ 1 =
          y0 * (rot (j := 1) Q ζ 0) + y1 * (rot (j := 1) Q ζ 1) := by
        rw [inner_eq_rot_coords Q (PA A z) ζ]
        dsimp only [y0, y1]; ring
      have hexp0 : -R₀ ^ 2 * (rot (j := 1) Q ζ 0) ^ 2 / 2 =
          -(R₀ ^ 2 / 2) * (rot (j := 1) Q ζ 0) ^ 2 := by ring
      rw [harg, hexp0, Complex.ofReal_mul]
      have hcexp : Complex.exp (((y0 * rot (j := 1) Q ζ 0 + y1 * rot (j := 1) Q ζ 1 : ℝ) : ℂ) *
            Complex.I) =
          Complex.exp (((y0 * rot (j := 1) Q ζ 0 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((y1 * rot (j := 1) Q ζ 1 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hcexp]; ring
    simp_rw [hK_eq]
    rw [(measurePreserving_rotCoordEquiv Q).integral_comp' (g := fun p : ℝ × ℝ => g0 p.1 * g1 p.2),
      Measure.volume_eq_prod, integral_prod_mul (f := g0) (g := g1)]
    have hg0 : ∫ ξ₀ : ℝ, g0 ξ₀ =
        ((Real.sqrt (Real.pi / (R₀ ^ 2 / 2)) * Real.exp (-y0 ^ 2 / (4 * (R₀ ^ 2 / 2))) : ℝ) : ℂ) :=
      gauss_fourier_real hR₀2 y0
    have hg1 : ∫ ξ₁ : ℝ, g1 ξ₁ = ((2 * (t⁻¹ * (1 + (y1 / t) ^ 2)⁻¹) : ℝ) : ℂ) :=
      cauchy_fourier_real ht y1
    rw [hg0, hg1, ← Complex.ofReal_mul]
    congr 1
    have hsqrt : Real.sqrt (Real.pi / (R₀ ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / R₀ := by
      have h1 : Real.pi / (R₀ ^ 2 / 2) = 2 * Real.pi / R₀ ^ 2 := by field_simp
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hR₀.le]
    have hexp_eq : -y0 ^ 2 / (4 * (R₀ ^ 2 / 2)) = -y0 ^ 2 / (2 * R₀ ^ 2) := by ring
    rw [hsqrt, hexp_eq]
    dsimp only [H, G, y0, y1]
    ring
  -- Evaluate the inner `z`-integral for each fixed `ζ`.
  have hinner_z : ∀ ζ : E 2,
      ∫ z : Z 4 2, K z ζ ∂ρ =
        ((W ζ : ℝ) : ℂ) * Complex.exp (-((u * rot (j := 1) Q ζ 1 : ℝ) : ℂ) * Complex.I) *
          charFun (ρ.map (PA A)) ζ := by
    intro ζ
    have hK_fac : ∀ z : Z 4 2, K z ζ =
        (((W ζ : ℝ) : ℂ) * Complex.exp (-((u * rot (j := 1) Q ζ 1 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((inner ℝ (PA A z) ζ : ℝ) : ℂ) * Complex.I) := by
      intro z
      dsimp only [K]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hK_fac]
    rw [integral_const_mul]
    congr 1
    have hPA_meas : Measurable (PA A) := (la_cont_PA continuous_const continuous_id).measurable
    have hexp_cont : Continuous (fun y : E 2 =>
        Complex.exp (((inner ℝ y ζ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
    rw [charFun, integral_map hPA_meas.aemeasurable hexp_cont.aestronglyMeasurable]
  -- Swap integrals via Fubini and take norms.
  have hswap := integral_integral_swap hK_int
  simp_rw [hinner_zeta, hinner_z] at hswap
  have hH_eq_re : Real.sqrt (2 * Real.pi) / R₀ * ∫ z, H z ∂ρ =
      (∫ ζ : E 2, ((W ζ : ℝ) : ℂ) *
        Complex.exp (-((u * rot (j := 1) Q ζ 1 : ℝ) : ℂ) * Complex.I) *
        charFun (ρ.map (PA A)) ζ ∂volume).re := by
    have hlhs : (∫ z : Z 4 2, ((Real.sqrt (2 * Real.pi) / R₀ * H z : ℝ) : ℂ) ∂ρ).re =
        Real.sqrt (2 * Real.pi) / R₀ * ∫ z, H z ∂ρ := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm (hH_int.const_mul (Real.sqrt (2 * Real.pi) / R₀))
      change (∫ z : Z 4 2, ((Real.sqrt (2 * Real.pi) / R₀ * H z : ℝ) : ℂ) ∂ρ) =
        ((∫ z : Z 4 2, Real.sqrt (2 * Real.pi) / R₀ * H z ∂ρ : ℝ) : ℂ) at hcomm
      rw [hcomm, Complex.ofReal_re, integral_const_mul]
    rw [← hlhs, hswap]
  have hbound_real : ∫ z, H z ∂ρ ≤
      R₀ / Real.sqrt (2 * Real.pi) *
        ∫ ζ : E 2, W ζ * ‖charFun (ρ.map (PA A)) ζ‖ ∂volume := by
    have hpos_fac : 0 < Real.sqrt (2 * Real.pi) / R₀ := by positivity
    have hle1 : Real.sqrt (2 * Real.pi) / R₀ * ∫ z, H z ∂ρ ≤
        ∫ ζ : E 2, W ζ * ‖charFun (ρ.map (PA A)) ζ‖ ∂volume := by
      rw [hH_eq_re]
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn ζ), la_norm_e, mul_one]
    have hmul := mul_le_mul_of_nonneg_left hle1 (show 0 ≤ R₀ / Real.sqrt (2 * Real.pi) by positivity)
    have hcancel : R₀ / Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) / R₀) = 1 := by
      field_simp
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  -- Step 3: Convert to `∫⁻` and drop `exp(-t * |rot Q ζ 1|) ≤ 1`.
  have hWcf_int : Integrable (fun ζ : E 2 => W ζ * ‖charFun (ρ.map (PA A)) ζ‖) volume := by
    have hcf_bd : ∀ ζ : E 2, ‖charFun (ρ.map (PA A)) ζ‖ ≤ (ρ univ).toReal := by
      intro ζ
      have h1 := norm_charFun_le (μ := ρ.map (PA A)) ζ
      have hPA_meas : Measurable (PA A) := (la_cont_PA continuous_const continuous_id).measurable
      have hmass : (ρ.map (PA A)).real univ = (ρ univ).toReal := by
        rw [Measure.real, Measure.map_apply hPA_meas MeasurableSet.univ, preimage_univ]
      rwa [hmass] at h1
    refine (hW_int.const_mul (ρ univ).toReal).mono' ?_ (ae_of_all _ fun ζ => ?_)
    · have hW_m : Continuous W :=
        (Real.continuous_exp.comp
          ((continuous_const.mul
            (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
              (la_cont_rot continuous_const continuous_id)).pow 2)).div_const 2)).mul
          (Real.continuous_exp.comp
            (continuous_const.mul
              (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
                (la_cont_rot continuous_const continuous_id)).abs)))
      exact (hW_m.mul (continuous_charFun (μ := ρ.map (PA A))).norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hW_nn ζ) (norm_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hcf_bd ζ) (hW_nn ζ)
  calc ENNReal.ofReal (t⁻¹ * ∫ z, (1 + (((rot (j := 1) Q (PA A z)) 1 - u) / t) ^ 2)⁻¹ ∂ρ)
      ≤ ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi) *
          ∫ ζ : E 2, W ζ * ‖charFun (ρ.map (PA A)) ζ‖ ∂volume) :=
        ENNReal.ofReal_le_ofReal (hstep1.trans hbound_real)
    _ = ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) *
          ENNReal.ofReal (∫ ζ : E 2, W ζ * ‖charFun (ρ.map (PA A)) ζ‖ ∂volume) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) *
          ∫⁻ ζ : E 2, ENNReal.ofReal (W ζ * ‖charFun (ρ.map (PA A)) ζ‖) ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hWcf_int
          (ae_of_all _ fun ζ => mul_nonneg (hW_nn ζ) (norm_nonneg _))]
    _ ≤ ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) *
          ∫⁻ ζ : E 2, ENNReal.ofReal
            (Real.exp (-R₀ ^ 2 * (rot (j := 1) Q ζ 0) ^ 2 / 2) *
              ‖charFun (ρ.map (PA A)) ζ‖) ∂volume := by
        gcongr with ζ
        dsimp only [W]
        have hexp1 : Real.exp (-t * |rot (j := 1) Q ζ 1|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (abs_nonneg _))
        exact mul_le_of_le_one_right (Real.exp_pos _).le hexp1

/-! ### Annulus decomposition, `SE 1` comparison, and measurability -/

private lemma lintegral_strip_gaussian {a L : ℝ} (ha : 0 < a) (_hL : 0 ≤ L)
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    ∫⁻ ζ in {ζ : E 2 | |rot (j := 1) Q ζ 1| ≤ L},
      ENNReal.ofReal (Real.exp (-a * (rot (j := 1) Q ζ 0) ^ 2)) ∂volume =
      ENNReal.ofReal (Real.sqrt (Real.pi / a) * (2 * L)) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| ≤ L}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const
  have hpre : {ζ : E 2 | |rot (j := 1) Q ζ 1| ≤ L} = rotCoordEquiv Q ⁻¹' S := rfl
  rw [hpre, ← lintegral_indicator (measurableSet_preimage (rotCoordEquiv Q).measurable hS_meas)]
  have hind : ∀ ζ : E 2,
      (rotCoordEquiv Q ⁻¹' S).indicator
        (fun ζ => ENNReal.ofReal (Real.exp (-a * (rot (j := 1) Q ζ 0) ^ 2))) ζ =
      S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-a * p.1 ^ 2))) (rotCoordEquiv Q ζ) := by
    intro ζ
    by_cases h : rotCoordEquiv Q ζ ∈ S
    · rw [Set.indicator_of_mem (show ζ ∈ rotCoordEquiv Q ⁻¹' S from h),
        Set.indicator_of_mem h, rotCoordEquiv_apply]
    · rw [Set.indicator_of_notMem (show ζ ∉ rotCoordEquiv Q ⁻¹' S from h),
        Set.indicator_of_notMem h]
  simp_rw [hind]
  rw [(measurePreserving_rotCoordEquiv Q).lintegral_comp_emb (rotCoordEquiv Q).measurableEmbedding]
  have hprod : ∀ p : ℝ × ℝ,
      S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-a * p.1 ^ 2))) p =
      ENNReal.ofReal (Real.exp (-a * p.1 ^ 2)) * (Icc (-L) L).indicator (fun _ => (1 : ℝ≥0∞)) p.2 := by
    intro p
    by_cases hp : |p.2| ≤ L
    · have hp' : p.2 ∈ Icc (-L) L := abs_le.mp hp
      simp [S, hp, hp']
    · have hp' : p.2 ∉ Icc (-L) L := fun h => hp (abs_le.mpr h)
      simp [S, hp, hp']
  simp_rw [hprod]
  have hf_meas : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-a * x ^ 2))) volume :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).measurable.aemeasurable
  have hg_meas : AEMeasurable ((Icc (-L) L).indicator (fun _ => (1 : ℝ≥0∞))) volume :=
    (measurable_const.indicator measurableSet_Icc).aemeasurable
  rw [Measure.volume_eq_prod, lintegral_prod_mul hf_meas hg_meas]
  have h1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-a * x ^ 2)) ∂volume =
      ENNReal.ofReal (Real.sqrt (Real.pi / a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ha)
      (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_gaussian a]
  have h2 : ∫⁻ y : ℝ, (Icc (-L) L).indicator (fun _ => (1 : ℝ≥0∞)) y ∂volume =
      ENNReal.ofReal (2 * L) := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
    congr 1; ring
  rw [h1, h2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

private lemma SE1_integrable (α : Measure (E 2)) [IsFiniteMeasure α] {r : ℝ} (hr : 0 < r) :
    Integrable (fun ξ : E 2 =>
      ‖charFun α ξ‖ ^ 2 * (r ^ 2 * ‖ξ‖ ^ 2) ^ (2 * 1) *
        Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (r ^ 2 * ‖ξ‖ ^ 2) / 2)) volume := by
  obtain ⟨B, hB, hpoly⟩ := la_poly (q := 1 / 16) (by norm_num) 4
  have hcont : Continuous (fun ξ : E 2 =>
      ‖charFun α ξ‖ ^ 2 * (r ^ 2 * ‖ξ‖ ^ 2) ^ (2 * 1) *
        Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (r ^ 2 * ‖ξ‖ ^ 2) / 2)) :=
    (((continuous_charFun (μ := α)).norm.pow 2).mul
      ((continuous_const.mul (continuous_norm.pow 2)).pow 2)).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.mul (continuous_norm.pow 2))).div_const 2))
  refine ((la_gauss (m := 2) (b := r ^ 2 / 16) (by positivity)).const_mul
    ((α.real univ) ^ 2 * B)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  have hnn : 0 ≤ ‖charFun α ξ‖ ^ 2 * (r ^ 2 * ‖ξ‖ ^ 2) ^ (2 * 1) *
      Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (r ^ 2 * ‖ξ‖ ^ 2) / 2) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hcf : ‖charFun α ξ‖ ^ 2 ≤ (α.real univ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2
  have hu := hpoly (r * ‖ξ‖) (by positivity)
  have hpow : (r ^ 2 * ‖ξ‖ ^ 2) ^ (2 * 1) = (r * ‖ξ‖) ^ 4 := by ring
  have hexp : Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (r ^ 2 * ‖ξ‖ ^ 2) / 2) =
      Real.exp (-((1 / 16 : ℝ) * (r * ‖ξ‖) ^ 2)) * Real.exp (-(r ^ 2 / 16) * ‖ξ‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hpow, hexp]
  calc ‖charFun α ξ‖ ^ 2 * (r * ‖ξ‖) ^ 4 *
        (Real.exp (-((1 / 16 : ℝ) * (r * ‖ξ‖) ^ 2)) * Real.exp (-(r ^ 2 / 16) * ‖ξ‖ ^ 2))
      = ‖charFun α ξ‖ ^ 2 * ((r * ‖ξ‖) ^ 4 * Real.exp (-((1 / 16 : ℝ) * (r * ‖ξ‖) ^ 2))) *
          Real.exp (-(r ^ 2 / 16) * ‖ξ‖ ^ 2) := by ring
    _ ≤ (α.real univ) ^ 2 * B * Real.exp (-(r ^ 2 / 16) * ‖ξ‖ ^ 2) := by
        gcongr

private lemma SE1_nonneg (α : Measure (E 2)) (r : ℝ) : 0 ≤ SE 1 r α := by
  unfold SE
  exact integral_nonneg fun _ => by positivity

private lemma measurable_SE1 (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] (r : ℝ) :
    Measurable (fun A : Mat 4 2 => SE 1 r (ρ.map (PA A))) := by
  have hPA_meas : ∀ A : Mat 4 2, Measurable (PA A) :=
    fun A => (la_cont_PA continuous_const continuous_id).measurable
  have hcf_eq : (fun q : Mat 4 2 × E 2 => charFun (ρ.map (PA q.1)) q.2) =
      fun q : Mat 4 2 × E 2 => ∫ z : Z 4 2,
        Complex.exp (((inner ℝ (PA q.1 z) q.2 : ℝ) : ℂ) * Complex.I) ∂ρ := by
    funext q
    rw [charFun]
    have hexp_cont : Continuous (fun y : E 2 =>
        Complex.exp (((inner ℝ y q.2 : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
    rw [integral_map (hPA_meas q.1).aemeasurable hexp_cont.aestronglyMeasurable]
  have hcf_sm : StronglyMeasurable (fun q : Mat 4 2 × E 2 => charFun (ρ.map (PA q.1)) q.2) := by
    rw [hcf_eq]
    have hcont : Continuous (fun p : (Mat 4 2 × E 2) × Z 4 2 =>
        Complex.exp (((inner ℝ (PA p.1.1 p.2) p.1.2 : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((la_cont_PA (continuous_fst.comp continuous_fst) continuous_snd).inner
            (continuous_snd.comp continuous_fst))).mul continuous_const)
    exact hcont.stronglyMeasurable.integral_prod_right
  have hint_sm : StronglyMeasurable (fun q : Mat 4 2 × E 2 =>
      ‖charFun (ρ.map (PA q.1)) q.2‖ ^ 2 * (r ^ 2 * ‖q.2‖ ^ 2) ^ (2 * 1) *
        Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (r ^ 2 * ‖q.2‖ ^ 2) / 2)) := by
    have hw1 : Continuous (fun q : Mat 4 2 × E 2 => (r ^ 2 * ‖q.2‖ ^ 2) ^ (2 * 1)) :=
      (continuous_const.mul (continuous_snd.norm.pow 2)).pow 2
    have hw2 : Continuous (fun q : Mat 4 2 × E 2 =>
        Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (r ^ 2 * ‖q.2‖ ^ 2) / 2)) :=
      Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.mul (continuous_snd.norm.pow 2))).div_const 2)
    exact ((hcf_sm.norm.pow 2).mul hw1.stronglyMeasurable).mul hw2.stronglyMeasurable
  exact hint_sm.integral_prod_right.measurable

private lemma lintegral_annulus_bound {R₀ D : ℝ} (hR₀ : 0 < R₀) (hD : 0 < D)
    (α : Measure (E 2)) [IsFiniteMeasure α]
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (k : ℕ) :
    let Ak : Set (E 2) := {ζ : E 2 | (2 : ℝ) ^ k * D < ‖ζ‖ ∧ ‖ζ‖ ≤ (2 : ℝ) ^ (k + 1) * D}
    let rk : ℝ := ((2 : ℝ) ^ k * D)⁻¹
    ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) *
      ∫⁻ ζ in Ak, ENNReal.ofReal
        (Real.exp (-R₀ ^ 2 * (rot (j := 1) Q ζ 0) ^ 2 / 2) * ‖charFun α ζ‖) ∂volume ≤
      ENNReal.ofReal (Real.sqrt (4 * R₀ * ((2 : ℝ) ^ k * D) * SE 1 rk α)) := by
  intro Ak rk
  have hrk : 0 < rk := by dsimp only [rk]; positivity
  let f : E 2 → ℝ≥0∞ := fun ζ => ENNReal.ofReal (Real.exp (-R₀ ^ 2 * (rot (j := 1) Q ζ 0) ^ 2 / 2))
  let g : E 2 → ℝ≥0∞ := fun ζ => ENNReal.ofReal ‖charFun α ζ‖
  have hf_m : Measurable f :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp
        ((continuous_const.mul
          (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
            (la_cont_rot continuous_const continuous_id)).pow 2)).div_const 2))).measurable
  have hg_m : Measurable g :=
    (ENNReal.continuous_ofReal.comp (continuous_charFun (μ := α)).norm).measurable
  have hfg : ∀ ζ, ENNReal.ofReal
      (Real.exp (-R₀ ^ 2 * (rot (j := 1) Q ζ 0) ^ 2 / 2) * ‖charFun α ζ‖) = f ζ * g ζ :=
    fun ζ => ENNReal.ofReal_mul (Real.exp_pos _).le
  simp_rw [hfg]
  have hcs := ennreal_cs (volume.restrict Ak) hf_m hg_m
  -- Bound factor 1: `∫⁻ ζ in Ak, f ζ ^ 2`.
  have hf2_le : ∫⁻ ζ in Ak, f ζ ^ 2 ∂volume ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / R₀ ^ 2) * (2 * ((2 : ℝ) ^ (k + 1) * D))) := by
    have hsub : Ak ⊆ {ζ : E 2 | |rot (j := 1) Q ζ 1| ≤ (2 : ℝ) ^ (k + 1) * D} := by
      intro ζ hζ
      have h1 : ‖(rot (j := 1) Q ζ) 1‖ ≤ ‖rot (j := 1) Q ζ‖ := PiLp.norm_apply_le _ 1
      rw [Real.norm_eq_abs, show ‖rot (j := 1) Q ζ‖ = ‖ζ‖ from (orthIso Q).norm_map _] at h1
      exact h1.trans hζ.2
    have hsq : ∀ ζ, f ζ ^ 2 = ENNReal.ofReal (Real.exp (-(R₀ ^ 2) * (rot (j := 1) Q ζ 0) ^ 2)) := by
      intro ζ
      dsimp only [f]
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
    simp_rw [hsq]
    exact (lintegral_mono_set hsub).trans_eq
      (lintegral_strip_gaussian (by positivity : 0 < R₀ ^ 2) (by positivity) Q)
  -- Bound factor 2: `∫⁻ ζ in Ak, g ζ ^ 2 ≤ ENNReal.ofReal (2 * SE 1 rk α)`.
  have hg2_le : ∫⁻ ζ in Ak, g ζ ^ 2 ∂volume ≤ ENNReal.ofReal (2 * SE 1 rk α) := by
    have hAk_meas : MeasurableSet Ak :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hpt : ∀ ζ ∈ Ak, g ζ ^ 2 ≤
        ENNReal.ofReal (2 * (‖charFun α ζ‖ ^ 2 * (rk ^ 2 * ‖ζ‖ ^ 2) ^ (2 * 1) *
          Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (rk ^ 2 * ‖ζ‖ ^ 2) / 2))) := by
      intro ζ hζ
      dsimp only [g]
      rw [← ENNReal.ofReal_pow (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hlo : 1 ≤ rk * ‖ζ‖ := by
        dsimp only [rk]
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        exact hζ.1.le
      have hhi : rk * ‖ζ‖ ≤ 2 := by
        dsimp only [rk]
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
        calc ‖ζ‖ ≤ (2 : ℝ) ^ (k + 1) * D := hζ.2
          _ = 2 * ((2 : ℝ) ^ k * D) := by rw [pow_succ]; ring
      have hsq_lo : 1 ≤ rk ^ 2 * ‖ζ‖ ^ 2 := by
        have : (1 : ℝ) ≤ (rk * ‖ζ‖) ^ 2 := by nlinarith
        linarith [mul_pow rk ‖ζ‖ 2]
      have hsq_hi : rk ^ 2 * ‖ζ‖ ^ 2 ≤ 4 := by
        have : (rk * ‖ζ‖) ^ 2 ≤ 4 := by nlinarith
        linarith [mul_pow rk ‖ζ‖ 2]
      have hpow2 : 1 ≤ (rk ^ 2 * ‖ζ‖ ^ 2) ^ (2 * 1) := by
        have : 1 ≤ (rk ^ 2 * ‖ζ‖ ^ 2) ^ 2 := by nlinarith
        simpa using this
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (rk ^ 2 * ‖ζ‖ ^ 2) / 2) := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        nlinarith
      have hfac : 1 ≤ 2 * ((rk ^ 2 * ‖ζ‖ ^ 2) ^ (2 * 1) *
          Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (rk ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
        nlinarith [mul_le_mul hpow2 hexp (by norm_num) (by positivity)]
      calc ‖charFun α ζ‖ ^ 2
          = ‖charFun α ζ‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖charFun α ζ‖ ^ 2 * (2 * ((rk ^ 2 * ‖ζ‖ ^ 2) ^ (2 * 1) *
              Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (rk ^ 2 * ‖ζ‖ ^ 2) / 2))) :=
            mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
        _ = _ := by ring
    calc ∫⁻ ζ in Ak, g ζ ^ 2 ∂volume
        ≤ ∫⁻ ζ in Ak, ENNReal.ofReal (2 * (‖charFun α ζ‖ ^ 2 * (rk ^ 2 * ‖ζ‖ ^ 2) ^ (2 * 1) *
            Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (rk ^ 2 * ‖ζ‖ ^ 2) / 2))) ∂volume :=
          setLIntegral_mono' hAk_meas hpt
      _ ≤ ∫⁻ ζ : E 2, ENNReal.ofReal (2 * (‖charFun α ζ‖ ^ 2 * (rk ^ 2 * ‖ζ‖ ^ 2) ^ (2 * 1) *
            Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (rk ^ 2 * ‖ζ‖ ^ 2) / 2))) ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ ζ : E 2, 2 * (‖charFun α ζ‖ ^ 2 * (rk ^ 2 * ‖ζ‖ ^ 2) ^ (2 * 1) *
            Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (rk ^ 2 * ‖ζ‖ ^ 2) / 2)) ∂volume) :=
          (ofReal_integral_eq_lintegral_ofReal ((SE1_integrable α hrk).const_mul 2)
            (ae_of_all _ fun _ => by positivity)).symm
      _ = ENNReal.ofReal (2 * SE 1 rk α) := by
          rw [integral_const_mul]; rfl
  -- Combine via `ennreal_le_ofReal_sqrt_of_sq_le`.
  have hsq_bound : (ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) *
      ∫⁻ ζ in Ak, f ζ * g ζ ∂volume) ^ 2 ≤
      ENNReal.ofReal (4 * R₀ * ((2 : ℝ) ^ k * D) * SE 1 rk α) := by
    have hSE_nn : 0 ≤ SE 1 rk α := SE1_nonneg α rk
    calc (ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) * ∫⁻ ζ in Ak, f ζ * g ζ ∂volume) ^ 2
        = ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) ^ 2 *
            (∫⁻ ζ in Ak, f ζ * g ζ ∂volume) ^ 2 := mul_pow _ _ 2
      _ ≤ ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) ^ 2 *
            ((∫⁻ ζ in Ak, f ζ ^ 2 ∂volume) * (∫⁻ ζ in Ak, g ζ ^ 2 ∂volume)) := by
          gcongr
      _ ≤ ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) ^ 2 *
            (ENNReal.ofReal (Real.sqrt (Real.pi / R₀ ^ 2) * (2 * ((2 : ℝ) ^ (k + 1) * D))) *
              ENNReal.ofReal (2 * SE 1 rk α)) := by
          gcongr
      _ = ENNReal.ofReal ((R₀ / Real.sqrt (2 * Real.pi)) ^ 2 *
            (Real.sqrt (Real.pi / R₀ ^ 2) * (2 * ((2 : ℝ) ^ (k + 1) * D)) * (2 * SE 1 rk α))) := by
          rw [← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (4 * R₀ * ((2 : ℝ) ^ k * D) * SE 1 rk α) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (R₀ / Real.sqrt (2 * Real.pi)) ^ 2 = R₀ ^ 2 / (2 * Real.pi) := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
          have h2 : Real.sqrt (Real.pi / R₀ ^ 2) = Real.sqrt Real.pi / R₀ := by
            rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hR₀.le]
          have h3 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
          have hpi_ge : (1 : ℝ) ≤ Real.sqrt Real.pi := by
            rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
            linarith [Real.pi_gt_three]
          have h4 : Real.sqrt Real.pi / Real.pi ≤ 1 := by
            rw [div_le_one Real.pi_pos]
            nlinarith [Real.sq_sqrt Real.pi_pos.le]
          rw [h1, h2, h3]
          have heq : R₀ ^ 2 / (2 * Real.pi) *
              (Real.sqrt Real.pi / R₀ * (2 * (2 * (2 : ℝ) ^ k * D)) * (2 * SE 1 rk α)) =
              (Real.sqrt Real.pi / Real.pi) * (4 * R₀ * ((2 : ℝ) ^ k * D) * SE 1 rk α) := by
            field_simp; ring
          rw [heq]
          exact mul_le_of_le_one_left (by positivity) h4
  exact ennreal_le_ofReal_sqrt_of_sq_le (by have := SE1_nonneg α rk; positivity) hsq_bound

/-! ### Main Theorem 1: Total-source decomposition of `projSupPA` -/

theorem total_source_projSup_decomp {R b K s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K → (ρ univ).toReal ≤ K →
        ∀ (t D : ℝ), 0 < t → t < 1 / 2 → 1 ≤ D →
          ∃ E_D : Mat 4 2 → ℝ≥0∞,
            Measurable E_D ∧
            (∀ A ∈ box 4 2 b, ∀ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
              projSupPA t ρ Q A ≤ ENNReal.ofReal (C * (ρ univ).toReal * D) + E_D A) ∧
            ∫⁻ A in box 4 2 b, E_D A ^ 2 ∂volume ≤
              ENNReal.ofReal (C * (ρ univ).toReal * D ^ (3 - s)) := by
  let R₀ : ℝ := R * (1 + 6 * b)
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  obtain ⟨C_SE, hC_SE, hSE⟩ := graph_source_square (b := b) (K := K) (s := s) hb hK
  let r₁ : ℝ := (2 : ℝ) ^ (-(0.1 : ℝ))
  let r₂ : ℝ := (2 : ℝ) ^ ((3.1 : ℝ) - s)
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; positivity
  have hr₁_lt : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; positivity
  have hr₂_lt : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C_geo : ℝ := (1 - r₁)⁻¹ * (1 - r₂)⁻¹
  have hC_geo : 0 < C_geo := by
    dsimp only [C_geo]
    exact mul_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith))
  let C : ℝ := max 2 (4 * R₀ * C_SE * C_geo)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  refine ⟨C, hC, fun ρ _ hsupp hfr _hm t D ht _ht_hi hD => ?_⟩
  have hD_pos : 0 < D := by linarith
  -- Define the `Q`-independent error `E_D A`.
  let term : ℕ → Mat 4 2 → ℝ≥0∞ := fun k A =>
    ENNReal.ofReal (Real.sqrt
      (4 * R₀ * ((2 : ℝ) ^ k * D) * SE 1 (((2 : ℝ) ^ k * D)⁻¹) (ρ.map (PA A))))
  let E_D : Mat 4 2 → ℝ≥0∞ := fun A => ∑' k : ℕ, term k A
  have hterm_meas : ∀ k : ℕ, Measurable (term k) := fun k =>
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))).measurable.comp
      (measurable_SE1 ρ (((2 : ℝ) ^ k * D)⁻¹))
  have hED_meas : Measurable E_D := Measurable.tsum hterm_meas
  refine ⟨E_D, hED_meas, ?_, ?_⟩
  · -- Pointwise bound for `projSupPA t ρ Q A`.
    intro A hA Q
    unfold projSupPA
    refine iSup_le fun u => ?_
    have h1 := cauchy_proj_le_lintegral hR hb ht ρ hsupp hA Q u
    dsimp only at h1
    let F : E 2 → ℝ≥0∞ := fun ζ =>
      ENNReal.ofReal (Real.exp (-R₀ ^ 2 * (rot (j := 1) Q ζ 0) ^ 2 / 2) *
        ‖charFun (ρ.map (PA A)) ζ‖)
    let B₀ : Set (E 2) := {ζ : E 2 | ‖ζ‖ ≤ D}
    let Ak : ℕ → Set (E 2) := fun k =>
      {ζ : E 2 | (2 : ℝ) ^ k * D < ‖ζ‖ ∧ ‖ζ‖ ≤ (2 : ℝ) ^ (k + 1) * D}
    have hB₀_meas : MeasurableSet B₀ := measurableSet_le continuous_norm.measurable measurable_const
    have hAk_meas : ∀ k : ℕ, MeasurableSet (Ak k) := fun k =>
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hdisj_Ak : Pairwise (Function.onFun Disjoint Ak) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro ζ hζi hζj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
        have : (2 : ℝ) ^ (i + 1) * D ≤ (2 : ℝ) ^ j * D :=
          mul_le_mul_of_nonneg_right hle hD_pos.le
        linarith [hζi.2, hζj.1]
      · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
        have : (2 : ℝ) ^ (j + 1) * D ≤ (2 : ℝ) ^ i * D :=
          mul_le_mul_of_nonneg_right hle hD_pos.le
        linarith [hζj.2, hζi.1]
    have huniv : (univ : Set (E 2)) = B₀ ∪ ⋃ k : ℕ, Ak k := by
      ext ζ
      simp only [mem_univ, mem_union, mem_iUnion, true_iff]
      by_cases hle : ‖ζ‖ ≤ D
      · exact Or.inl hle
      · right
        have hgt : D < ‖ζ‖ := lt_of_not_ge hle
        have hex : ∃ n : ℕ, ‖ζ‖ ≤ (2 : ℝ) ^ n * D := by
          obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖ζ‖ / D) (by norm_num : (1 : ℝ) < 2)
          exact ⟨n, ((div_lt_iff₀ hD_pos).mp hn).le⟩
        classical
        let n := Nat.find hex
        have hn_le : ‖ζ‖ ≤ (2 : ℝ) ^ n * D := Nat.find_spec hex
        have hn_pos : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
          rw [hn0, pow_zero, one_mul] at hn_le
          linarith
        refine ⟨n - 1, ?_, ?_⟩
        · have hlt : n - 1 < n := Nat.sub_lt hn_pos Nat.one_pos
          exact lt_of_not_ge (Nat.find_min hex hlt)
        · rwa [Nat.sub_add_cancel hn_pos]
    have hdisj_B₀ : Disjoint B₀ (⋃ k : ℕ, Ak k) := by
      rw [Set.disjoint_left]
      intro ζ hζB hζU
      rw [mem_iUnion] at hζU
      obtain ⟨k, hζk⟩ := hζU
      have hB : ‖ζ‖ ≤ D := hζB
      have hA_lo : (2 : ℝ) ^ k * D < ‖ζ‖ := hζk.1
      have h1 : D ≤ (2 : ℝ) ^ k * D :=
        le_mul_of_one_le_left hD_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      linarith
    have hsplit : ∫⁻ ζ : E 2, F ζ ∂volume =
        (∫⁻ ζ in B₀, F ζ ∂volume) + ∑' k : ℕ, ∫⁻ ζ in Ak k, F ζ ∂volume := by
      rw [← setLIntegral_univ, huniv,
        lintegral_union (MeasurableSet.iUnion hAk_meas) hdisj_B₀,
        lintegral_iUnion hAk_meas hdisj_Ak]
    -- Bound the `B₀` piece by `ENNReal.ofReal (2 * (ρ univ).toReal * D)`.
    have hB₀_bound : ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) *
        ∫⁻ ζ in B₀, F ζ ∂volume ≤ ENNReal.ofReal (2 * (ρ univ).toReal * D) := by
      have hsub : B₀ ⊆ {ζ : E 2 | |rot (j := 1) Q ζ 1| ≤ D} := by
        intro ζ hζ
        have h1 : ‖(rot (j := 1) Q ζ) 1‖ ≤ ‖rot (j := 1) Q ζ‖ := PiLp.norm_apply_le _ 1
        rw [Real.norm_eq_abs, show ‖rot (j := 1) Q ζ‖ = ‖ζ‖ from (orthIso Q).norm_map _] at h1
        exact h1.trans hζ
      have hcf_bd : ∀ ζ : E 2, ‖charFun (ρ.map (PA A)) ζ‖ ≤ (ρ univ).toReal := by
        intro ζ
        have hPA_meas : Measurable (PA A) := (la_cont_PA continuous_const continuous_id).measurable
        have hmass : (ρ.map (PA A)).real univ = (ρ univ).toReal := by
          rw [Measure.real, Measure.map_apply hPA_meas MeasurableSet.univ, preimage_univ]
        simpa [hmass] using norm_charFun_le (μ := ρ.map (PA A)) ζ
      have hpt : ∀ ζ : E 2, F ζ ≤
          ENNReal.ofReal (ρ univ).toReal *
            ENNReal.ofReal (Real.exp (-(R₀ ^ 2 / 2) * (rot (j := 1) Q ζ 0) ^ 2)) := by
        intro ζ
        dsimp only [F]
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        apply ENNReal.ofReal_le_ofReal
        have hexp : -R₀ ^ 2 * (rot (j := 1) Q ζ 0) ^ 2 / 2 =
            -(R₀ ^ 2 / 2) * (rot (j := 1) Q ζ 0) ^ 2 := by ring
        rw [hexp, mul_comm]
        exact mul_le_mul_of_nonneg_right (hcf_bd ζ) (Real.exp_pos _).le
      have hstrip := lintegral_strip_gaussian (by positivity : 0 < R₀ ^ 2 / 2) hD_pos.le Q
      have hmono : ∫⁻ ζ in B₀, F ζ ∂volume ≤
          ∫⁻ ζ in {ζ : E 2 | |rot (j := 1) Q ζ 1| ≤ D},
            ENNReal.ofReal (ρ univ).toReal *
              ENNReal.ofReal (Real.exp (-(R₀ ^ 2 / 2) * (rot (j := 1) Q ζ 0) ^ 2)) ∂volume :=
        (lintegral_mono hpt).trans (lintegral_mono_set hsub)
      calc ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) * ∫⁻ ζ in B₀, F ζ ∂volume
          ≤ ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) *
              ∫⁻ ζ in {ζ : E 2 | |rot (j := 1) Q ζ 1| ≤ D},
                ENNReal.ofReal (ρ univ).toReal *
                  ENNReal.ofReal (Real.exp (-(R₀ ^ 2 / 2) * (rot (j := 1) Q ζ 0) ^ 2)) ∂volume :=
            mul_le_mul_of_nonneg_left hmono zero_le
        _ = ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) *
              (ENNReal.ofReal (ρ univ).toReal *
                ENNReal.ofReal (Real.sqrt (Real.pi / (R₀ ^ 2 / 2)) * (2 * D))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hstrip]
        _ = ENNReal.ofReal (2 * (ρ univ).toReal * D) := by
            rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hsqrt : Real.sqrt (Real.pi / (R₀ ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / R₀ := by
              have h2 : Real.pi / (R₀ ^ 2 / 2) = 2 * Real.pi / R₀ ^ 2 := by field_simp
              rw [h2, Real.sqrt_div (by positivity), Real.sqrt_sq hR₀.le]
            rw [hsqrt]
            field_simp
    -- Bound each `Ak k` piece by `term k A`.
    have hAk_bound : ∀ k : ℕ,
        ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) * ∫⁻ ζ in Ak k, F ζ ∂volume ≤
          term k A := fun k => lintegral_annulus_bound hR₀ hD_pos (ρ.map (PA A)) Q k
    calc ENNReal.ofReal (t⁻¹ * ∫ z, (1 + (((rot (j := 1) Q (PA A z)) 1 - u) / t) ^ 2)⁻¹ ∂ρ)
        ≤ ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) * ∫⁻ ζ : E 2, F ζ ∂volume := h1
      _ = ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) * ∫⁻ ζ in B₀, F ζ ∂volume +
            ∑' k : ℕ, ENNReal.ofReal (R₀ / Real.sqrt (2 * Real.pi)) *
              ∫⁻ ζ in Ak k, F ζ ∂volume := by
          rw [hsplit, mul_add, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (2 * (ρ univ).toReal * D) + E_D A :=
          add_le_add hB₀_bound (tsum_le_tsum hAk_bound)
      _ ≤ ENNReal.ofReal (C * (ρ univ).toReal * D) + E_D A := by
          gcongr
          exact le_max_left _ _
  · -- `L²` bound of `E_D` on `box 4 2 b`.
    have hpt_sq : ∀ A : Mat 4 2, E_D A ^ 2 ≤
        (∑' k : ℕ, ENNReal.ofReal (r₁ ^ k)) *
          (∑' k : ℕ, ENNReal.ofReal ((r₁⁻¹) ^ k) * term k A ^ 2) :=
      fun A => ennreal_tsum_sq_le hr₁_pos (fun k => term k A)
    have hsum1 : (∑' k : ℕ, ENNReal.ofReal (r₁ ^ k)) = ENNReal.ofReal ((1 - r₁)⁻¹) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hr₁_pos.le k)
        (summable_geometric_of_lt_one hr₁_pos.le hr₁_lt),
        tsum_geometric_of_lt_one hr₁_pos.le hr₁_lt]
    have hterm_sq : ∀ (k : ℕ) (A : Mat 4 2),
        term k A ^ 2 = ENNReal.ofReal (4 * R₀ * ((2 : ℝ) ^ k * D)) *
          ENNReal.ofReal (SE 1 (((2 : ℝ) ^ k * D)⁻¹) (ρ.map (PA A))) := by
      intro k A
      dsimp only [term]
      have hSE_nn : 0 ≤ SE 1 (((2 : ℝ) ^ k * D)⁻¹) (ρ.map (PA A)) := SE1_nonneg _ _
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        ENNReal.ofReal_mul (by positivity)]
    have hterm_int : ∀ k : ℕ,
        ∫⁻ A in box 4 2 b, ENNReal.ofReal ((r₁⁻¹) ^ k) * term k A ^ 2 ∂volume ≤
          ENNReal.ofReal (4 * R₀ * C_SE * (ρ univ).toReal * D ^ (3 - s) * r₂ ^ k) := by
      intro k
      simp_rw [hterm_sq k, ← mul_assoc]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      have hrk_pos : 0 < ((2 : ℝ) ^ k * D)⁻¹ := by positivity
      have hSE_k := hSE ρ hfr (((2 : ℝ) ^ k * D)⁻¹) hrk_pos
      refine (mul_le_mul_right hSE_k _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow_inv : (((2 : ℝ) ^ k * D)⁻¹) ^ (s - 2) =
          ((2 : ℝ) ^ k * D) ^ (2 - s) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        congr 1; ring
      have hpow_prod : ((2 : ℝ) ^ k * D) * ((2 : ℝ) ^ k * D) ^ (2 - s) =
          ((2 : ℝ) ^ k * D) ^ (3 - s) := by
        conv_lhs => arg 1; rw [← Real.rpow_one ((2 : ℝ) ^ k * D)]
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      have hpow_mul : ((2 : ℝ) ^ k * D) ^ (3 - s) = ((2 : ℝ) ^ (3 - s)) ^ k * D ^ (3 - s) := by
        rw [Real.mul_rpow (by positivity) hD_pos.le, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (k : ℝ) (3 - s),
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have hr_prod : r₁⁻¹ * (2 : ℝ) ^ (3 - s) = r₂ := by
        dsimp only [r₁, r₂]
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      calc (r₁⁻¹) ^ k * (4 * R₀ * (2 : ℝ) ^ k * D) *
            (C_SE * (ρ univ).toReal * (((2 : ℝ) ^ k * D)⁻¹) ^ (s - 2))
          = 4 * R₀ * C_SE * (ρ univ).toReal * (r₁⁻¹) ^ k *
              (((2 : ℝ) ^ k * D) * ((2 : ℝ) ^ k * D) ^ (2 - s)) := by
            rw [hpow_inv]; ring
        _ = 4 * R₀ * C_SE * (ρ univ).toReal * D ^ (3 - s) *
              ((r₁⁻¹) ^ k * ((2 : ℝ) ^ (3 - s)) ^ k) := by
            rw [hpow_prod, hpow_mul]; ring
        _ = 4 * R₀ * C_SE * (ρ univ).toReal * D ^ (3 - s) * r₂ ^ k := by
            rw [← mul_pow, hr_prod]
    calc ∫⁻ A in box 4 2 b, E_D A ^ 2 ∂volume
        ≤ ∫⁻ A in box 4 2 b,
            ENNReal.ofReal ((1 - r₁)⁻¹) *
              (∑' k : ℕ, ENNReal.ofReal ((r₁⁻¹) ^ k) * term k A ^ 2) ∂volume := by
          refine lintegral_mono fun A => ?_
          rw [← hsum1]; exact hpt_sq A
      _ = ENNReal.ofReal ((1 - r₁)⁻¹) *
            ∑' k : ℕ, ∫⁻ A in box 4 2 b, ENNReal.ofReal ((r₁⁻¹) ^ k) * term k A ^ 2 ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_tsum (f := fun k A => ENNReal.ofReal ((r₁⁻¹) ^ k) * term k A ^ 2)
              fun k => (measurable_const.mul ((hterm_meas k).pow_const 2)).aemeasurable]
      _ ≤ ENNReal.ofReal ((1 - r₁)⁻¹) *
            ∑' k : ℕ, ENNReal.ofReal (4 * R₀ * C_SE * (ρ univ).toReal * D ^ (3 - s) * r₂ ^ k) := by
          gcongr with k
          exact hterm_int k
      _ = ENNReal.ofReal ((1 - r₁)⁻¹) *
            ENNReal.ofReal (4 * R₀ * C_SE * (ρ univ).toReal * D ^ (3 - s) * (1 - r₂)⁻¹) := by
          congr 1
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one hr₂_pos.le hr₂_lt).mul_left _),
            tsum_mul_left, tsum_geometric_of_lt_one hr₂_pos.le hr₂_lt]
      _ = ENNReal.ofReal (4 * R₀ * C_SE * C_geo * (ρ univ).toReal * D ^ (3 - s)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]
          congr 1; dsimp only [C_geo]; ring
      _ ≤ ENNReal.ofReal (C * (ρ univ).toReal * D ^ (3 - s)) := by
          apply ENNReal.ofReal_le_ofReal
          have hle : 4 * R₀ * C_SE * C_geo ≤ C := le_max_right _ _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg) (by positivity)

/-! ### Main Theorem 2: List / fiber-averaged bound from `total_source_projSup_decomp` -/

theorem total_source_list_bound {R b K s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K → (ρ univ).toReal ≤ K →
        ∀ (t σ H : ℝ), 0 < t → t < 1 / 2 → 0 ≤ σ → 0 < H → H ≤ 1 →
          ∀ (S : Set (Mat 4 2)) (p : ℝ)
            (Qual : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ)),
            MeasurableSet S → S ⊆ box 4 2 b →
            0 < p → p ≤ 1 →
            ENNReal.ofReal p * volume S ≤ ENNReal.ofReal ((ρ univ).toReal * t ^ σ) →
            MeasurableSet {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ | u.2 ∈ Qual u.1} →
            (∀ A ∈ S, haarO 2 (Qual A) ≤ ENNReal.ofReal H) →
            ∫⁻ A in S, ENNReal.ofReal p * ∫⁻ Q in Qual A, projSupPA t ρ Q A ∂haarO 2 ∂volume ≤
              ENNReal.ofReal (C * H * (ρ univ).toReal * (t ^ σ) ^ (0.599 : ℝ)) := by
  obtain ⟨C₁, hC₁, hdecomp⟩ := total_source_projSup_decomp hR hb hK hs_lo hs_hi
  refine ⟨C₁ * K + Real.sqrt C₁, by positivity, ?_⟩
  intro ρ _ hsupp hfr hm t σ H ht ht_hi hσ hH _hH1 S p Qual hS hS_sub hp hp1 hvol hQual_meas hQual_le
  set m : ℝ := (ρ univ).toReal
  have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
  have htσ_pos : 0 < t ^ σ := Real.rpow_pos_of_pos ht σ
  have htσ_le1 : t ^ σ ≤ 1 := Real.rpow_le_one ht.le (by linarith) hσ
  have hs1 : 0 < s - 1 := by linarith
  -- Choose `D = (t ^ σ) ^ (-(1 / (s - 1))) ≥ 1`.
  let D : ℝ := (t ^ σ) ^ (-(1 / (s - 1)))
  have hD_ge1 : 1 ≤ D := by
    dsimp only [D]
    rw [Real.rpow_neg htσ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos htσ_pos _)]
    exact Real.rpow_le_one htσ_pos.le htσ_le1 (by positivity)
  obtain ⟨E_D, hED_meas, hpt, hL2⟩ := hdecomp ρ hsupp hfr hm t D ht ht_hi hD_ge1
  -- Bound the inner `haarO 2` integral for each `A ∈ S`.
  have hinner : ∀ A ∈ S,
      ENNReal.ofReal p * ∫⁻ Q in Qual A, projSupPA t ρ Q A ∂haarO 2 ≤
        ENNReal.ofReal H *
          (ENNReal.ofReal (C₁ * m * D) * ENNReal.ofReal p + ENNReal.ofReal p * E_D A) := by
    intro A hA
    have hQA_meas : MeasurableSet (Qual A) :=
      (measurable_const.prodMk measurable_id) hQual_meas
    have hQ : ∫⁻ Q in Qual A, projSupPA t ρ Q A ∂haarO 2 ≤
        (ENNReal.ofReal (C₁ * m * D) + E_D A) * ENNReal.ofReal H := by
      calc ∫⁻ Q in Qual A, projSupPA t ρ Q A ∂haarO 2
          ≤ ∫⁻ _Q in Qual A, (ENNReal.ofReal (C₁ * m * D) + E_D A) ∂haarO 2 :=
            setLIntegral_mono' hQA_meas fun Q _ => hpt A (hS_sub hA) Q
        _ = (ENNReal.ofReal (C₁ * m * D) + E_D A) * haarO 2 (Qual A) :=
            setLIntegral_const (Qual A) _
        _ ≤ (ENNReal.ofReal (C₁ * m * D) + E_D A) * ENNReal.ofReal H := by
            gcongr
            exact hQual_le A hA
    calc ENNReal.ofReal p * ∫⁻ Q in Qual A, projSupPA t ρ Q A ∂haarO 2
        ≤ ENNReal.ofReal p * ((ENNReal.ofReal (C₁ * m * D) + E_D A) * ENNReal.ofReal H) := by
          gcongr
      _ = ENNReal.ofReal H *
            (ENNReal.ofReal (C₁ * m * D) * ENNReal.ofReal p + ENNReal.ofReal p * E_D A) := by
          ring
  -- Exponent comparison `(s - 2) / (s - 1) ≥ 0.599`.
  have hexp_ge : (0.599 : ℝ) ≤ (s - 2) / (s - 1) := by
    rw [le_div_iff₀ hs1]; linarith
  have hrpow_cmp : (t ^ σ) ^ ((s - 2) / (s - 1)) ≤ (t ^ σ) ^ (0.599 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge htσ_pos htσ_le1 hexp_ge
  -- Bound Term 1 (low-frequency contribution).
  have hterm1 : ENNReal.ofReal (C₁ * m * D) * (ENNReal.ofReal p * volume S) ≤
      ENNReal.ofReal (C₁ * K * m * (t ^ σ) ^ (0.599 : ℝ)) := by
    have hD_mul : D * t ^ σ = (t ^ σ) ^ ((s - 2) / (s - 1)) := by
      dsimp only [D]
      conv_lhs => arg 2; rw [← Real.rpow_one (t ^ σ)]
      rw [← Real.rpow_add htσ_pos]
      congr 1; field_simp; ring
    calc ENNReal.ofReal (C₁ * m * D) * (ENNReal.ofReal p * volume S)
        ≤ ENNReal.ofReal (C₁ * m * D) * ENNReal.ofReal (m * t ^ σ) := by
          gcongr
      _ = ENNReal.ofReal (C₁ * m * m * (D * t ^ σ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (C₁ * K * m * (t ^ σ) ^ (0.599 : ℝ)) := by
          rw [hD_mul]
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC₁.le) hm_nn)
            hrpow_cmp (by positivity) (by positivity)
  -- Bound Term 2 (high-frequency error via Cauchy–Schwarz).
  have hterm2 : ENNReal.ofReal p * ∫⁻ A in S, E_D A ∂volume ≤
      ENNReal.ofReal (Real.sqrt C₁ * m * (t ^ σ) ^ (0.599 : ℝ)) := by
    have hcs := ennreal_cs (volume.restrict S) (f := fun _ => (1 : ℝ≥0∞)) (g := E_D)
      measurable_const hED_meas
    simp only [one_mul, one_pow, lintegral_const, Measure.restrict_apply_univ] at hcs
    have hsq : (ENNReal.ofReal p * ∫⁻ A in S, E_D A ∂volume) ^ 2 ≤
        ENNReal.ofReal ((Real.sqrt C₁ * m * (t ^ σ) ^ (0.599 : ℝ)) ^ 2) := by
      have hp_le1 : ENNReal.ofReal p ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal hp1
      have hL2_S : ∫⁻ A in S, E_D A ^ 2 ∂volume ≤ ENNReal.ofReal (C₁ * m * D ^ (3 - s)) :=
        (lintegral_mono_set hS_sub).trans hL2
      have hD_pow : t ^ σ * D ^ (3 - s) = ((t ^ σ) ^ ((s - 2) / (s - 1))) ^ 2 := by
        dsimp only [D]
        rw [← Real.rpow_mul htσ_pos.le]
        conv_lhs => arg 1; rw [← Real.rpow_one (t ^ σ)]
        rw [← Real.rpow_add htσ_pos, ← Real.rpow_natCast ((t ^ σ) ^ ((s - 2) / (s - 1))) 2,
          ← Real.rpow_mul htσ_pos.le]
        congr 1; push_cast; field_simp; ring
      calc (ENNReal.ofReal p * ∫⁻ A in S, E_D A ∂volume) ^ 2
          = ENNReal.ofReal p * ENNReal.ofReal p * (∫⁻ A in S, E_D A ∂volume) ^ 2 := by ring
        _ ≤ 1 * ENNReal.ofReal p * (volume S * ∫⁻ A in S, E_D A ^ 2 ∂volume) := by
            gcongr
        _ = (ENNReal.ofReal p * volume S) * ∫⁻ A in S, E_D A ^ 2 ∂volume := by ring
        _ ≤ ENNReal.ofReal (m * t ^ σ) * ENNReal.ofReal (C₁ * m * D ^ (3 - s)) := by
            gcongr
        _ = ENNReal.ofReal (C₁ * m ^ 2 * (t ^ σ * D ^ (3 - s))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal ((Real.sqrt C₁ * m * (t ^ σ) ^ (0.599 : ℝ)) ^ 2) := by
            rw [hD_pow]
            apply ENNReal.ofReal_le_ofReal
            have hsq_eq : (Real.sqrt C₁ * m * (t ^ σ) ^ (0.599 : ℝ)) ^ 2 =
                C₁ * m ^ 2 * ((t ^ σ) ^ (0.599 : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hC₁.le]
            rw [hsq_eq]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hrpow_cmp 2) (by positivity)
    have hsqrt := ennreal_le_ofReal_sqrt_of_sq_le (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  -- Integrate over `A ∈ S` and combine both terms.
  calc ∫⁻ A in S, ENNReal.ofReal p * ∫⁻ Q in Qual A, projSupPA t ρ Q A ∂haarO 2 ∂volume
      ≤ ∫⁻ A in S, ENNReal.ofReal H *
          (ENNReal.ofReal (C₁ * m * D) * ENNReal.ofReal p + ENNReal.ofReal p * E_D A) ∂volume :=
        setLIntegral_mono' hS hinner
    _ = ENNReal.ofReal H *
          (ENNReal.ofReal (C₁ * m * D) * (ENNReal.ofReal p * volume S) +
            ENNReal.ofReal p * ∫⁻ A in S, E_D A ∂volume) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const,
          setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ ENNReal.ofReal H *
          (ENNReal.ofReal (C₁ * K * m * (t ^ σ) ^ (0.599 : ℝ)) +
            ENNReal.ofReal (Real.sqrt C₁ * m * (t ^ σ) ^ (0.599 : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal ((C₁ * K + Real.sqrt C₁) * H * m * (t ^ σ) ^ (0.599 : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hH.le]
        congr 1; ring

end CodimTwo.Kakeya
