-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.SlabDefs
import KPlaneVisibility.HypDensity
import KPlaneVisibility.LADefs
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.Inversion

/-!
# Part V §15.2: Two-direction transverse frequency split via 1D Fourier inversion

Decomposes `annularField t ρ A (z A)` on the high-angle-probability set `T` into dyadic
transverse-band fields `transverseField b_band t ρ Q A y`, constructs the scalar grid list
`Listed`, and reduces `graph_fourier_transverse` directly to the transverse source estimate
`kakang_transverse_source`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory FourierTransform
open scoped ENNReal NNReal BigOperators

namespace CodimTwo.Kakeya

open KPlane CodimTwo

/-! ### Section 1: Measurability helper and 1D smooth bump Fourier inversion -/

private lemma tas_comp_prodMk {X Y Z W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    {g : Y × Z → W} {f₁ : X → Y} {f₂ : X → Z}
    (hg : Measurable g) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun x => g (f₁ x, f₂ x)) :=
  hg.comp (hf₁.prodMk hf₂)

/-- Smooth 1D bump equal to `1` on `[-1/24, 1/24]` and `0` outside `(-1/16, 1/16)`. -/
def phiBump (s : ℝ) : ℝ :=
  bump1D (24 * s)

lemma phiBump_eq_one_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 24) : phiBump s = 1 := by
  unfold phiBump
  apply bump1D_eq_one_of_abs_le_one
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  linarith

lemma phiBump_eq_zero_of_abs_ge {s : ℝ} (hs : 1 / 16 ≤ |s|) : phiBump s = 0 := by
  unfold phiBump
  apply bump1D_eq_zero_of_sqrt_two_le_abs
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have hsq : Real.sqrt 2 ≤ 3 / 2 := by
    have h1 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at this
  linarith

lemma phiBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (phiBump s : ℂ)) := by
  have hreal : ContDiff ℝ (⊤ : ℕ∞) phiBump := by
    unfold phiBump bump1D
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => 2 - (24 * s) ^ 2) := by fun_prop
    exact Real.smoothTransition.contDiff.comp h1
  exact Complex.ofRealCLM.contDiff.comp hreal

lemma phiBump_hasCompactSupport : HasCompactSupport (fun s : ℝ => (phiBump s : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro s hs
  rw [Function.mem_support] at hs
  by_contra hnot
  have habs : 1 / 16 ≤ |s| := by
    rw [Set.mem_Icc] at hnot
    push Not at hnot
    by_cases h1 : -1 ≤ s
    · have h2 : 1 < s := hnot h1
      rw [abs_of_pos (by linarith)]
      linarith
    · push Not at h1
      rw [abs_of_neg (by linarith)]
      linarith
  exact hs (by simp [phiBump_eq_zero_of_abs_ge habs])

/-- `phiBump` viewed as a complex Schwartz function on `ℝ`. -/
def phiBumpSchwartz : SchwartzMap ℝ ℂ :=
  phiBump_hasCompactSupport.toSchwartzMap phiBump_contDiff

/-- Fourier transform of `phiBump` as a Schwartz function on `ℝ`. -/
def phiHatSchwartz : SchwartzMap ℝ ℂ :=
  SchwartzMap.fourierTransformCLM ℂ phiBumpSchwartz

/-- Integrability of `(1 + |u|) * ‖phiHatSchwartz u‖` on `ℝ`. -/
lemma phiHat_weighted_integrable :
    Integrable (fun u : ℝ => (1 + |u|) * ‖phiHatSchwartz u‖) volume := by
  have h0 : Integrable (fun u : ℝ => ‖phiHatSchwartz u‖) volume := by
    simpa using SchwartzMap.integrable_pow_mul volume phiHatSchwartz 0
  have h1 : Integrable (fun u : ℝ => |u| * ‖phiHatSchwartz u‖) volume := by
    simpa [Real.norm_eq_abs] using SchwartzMap.integrable_pow_mul volume phiHatSchwartz 1
  have hsum := h0.add h1
  refine hsum.congr (ae_of_all _ fun u => ?_)
  change ‖phiHatSchwartz u‖ + |u| * ‖phiHatSchwartz u‖ = (1 + |u|) * ‖phiHatSchwartz u‖
  ring

/-- 1D Fourier inversion identity for `phiBump`. -/
lemma phiBump_fourier_eq (s : ℝ) :
    (phiBump s : ℂ) =
      ∫ u : ℝ, Complex.exp ((2 * Real.pi * u * s : ℝ) * Complex.I) * phiHatSchwartz u ∂volume := by
  have hcont : Continuous (fun x : ℝ => (phiBump x : ℂ)) := phiBump_contDiff.continuous
  have hint : Integrable (fun x : ℝ => (phiBump x : ℂ)) volume := phiBumpSchwartz.integrable
  have hhat_eq : 𝓕 (fun x : ℝ => (phiBump x : ℂ)) = (phiHatSchwartz : ℝ → ℂ) := by
    ext u
    change 𝓕 (phiBumpSchwartz : ℝ → ℂ) u = (SchwartzMap.fourierTransformCLM ℂ phiBumpSchwartz) u
    rw [SchwartzMap.fourierTransformCLM_apply]
    rfl
  have hint_hat : Integrable (𝓕 (fun x : ℝ => (phiBump x : ℂ))) volume := by
    rw [hhat_eq]
    exact phiHatSchwartz.integrable
  have hinv := congrFun (hcont.fourierInv_fourier_eq hint hint_hat) s
  rw [hhat_eq] at hinv
  rw [← hinv, Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  congr 1
  ring

/-- Since `phiBump` is even, its Fourier transform `phiHatSchwartz` is purely real. -/
lemma phiHat_im_eq_zero (u : ℝ) : (phiHatSchwartz u).im = 0 := by
  have heq : phiHatSchwartz u = 𝓕 (fun x : ℝ => (phiBump x : ℂ)) u := by
    change (SchwartzMap.fourierTransformCLM ℂ phiBumpSchwartz) u = _
    rw [SchwartzMap.fourierTransformCLM_apply]
    rfl
  rw [heq, Real.fourier_eq]
  have hint : Integrable (fun x : ℝ => (Real.fourierChar (-(inner ℝ x u : ℝ))) • (phiBump x : ℂ)) volume := by
    refine phiBumpSchwartz.integrable.norm.mono' ?_ (ae_of_all _ fun x => ?_)
    · have hc : Continuous (fun x : ℝ => (Real.fourierChar (-(inner ℝ x u : ℝ)) : ℂ) * (phiBump x : ℂ)) := by
        have h1 : Continuous (fun x : ℝ => (Real.fourierChar (-(inner ℝ x u : ℝ)) : ℂ)) :=
          continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
        exact h1.mul phiBump_contDiff.continuous
      refine hc.aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
      change (Real.fourierChar (-(inner ℝ x u : ℝ)) : ℂ) * (phiBump x : ℂ) =
        (Real.fourierChar (-(inner ℝ x u : ℝ))) • (phiBump x : ℂ)
      rw [Circle.smul_def, smul_eq_mul]
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
      exact le_rfl
  change Complex.imCLM (∫ x : ℝ, (Real.fourierChar (-(inner ℝ x u : ℝ))) • (phiBump x : ℂ) ∂volume) = 0
  rw [← Complex.imCLM.integral_comp_comm hint]
  have hodd : ∀ x : ℝ,
      Complex.imCLM ((Real.fourierChar (-(inner ℝ (-x) u : ℝ))) • (phiBump (-x) : ℂ)) =
      -Complex.imCLM ((Real.fourierChar (-(inner ℝ x u : ℝ))) • (phiBump x : ℂ)) := by
    intro x
    have heven : phiBump (-x) = phiBump x := by unfold phiBump bump1D; ring_nf
    rw [heven]
    simp only [Complex.imCLM_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      RCLike.inner_apply, conj_trivial]
    have h1 : Complex.exp (↑(2 * Real.pi * -(u * -x)) * Complex.I) =
        Complex.exp (↑(-(2 * Real.pi * -(u * x))) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hneg : (∫ x : ℝ, Complex.imCLM ((Real.fourierChar (-(inner ℝ (-x) u : ℝ))) • (phiBump (-x) : ℂ))) =
      ∫ x : ℝ, Complex.imCLM ((Real.fourierChar (-(inner ℝ x u : ℝ))) • (phiBump x : ℂ)) := by
    simpa only [zero_sub] using MeasureTheory.integral_sub_left_eq_self
      (fun x : ℝ => Complex.imCLM ((Real.fourierChar (-(inner ℝ x u : ℝ))) • (phiBump x : ℂ)))
      (μ := volume) (0 : ℝ)
  simp_rw [hodd, integral_neg] at hneg
  linarith

/-! ### Section 2: Orthonormal frame geometry on `O(2)` -/

/-- First unit vector `e_Q = Q⁻¹ e₀` associated to `Q ∈ O(2)`. -/
def eQ (Q : Matrix.orthogonalGroup (Fin 2) ℝ) : E 2 :=
  rot (j := 1) Q⁻¹ (WithLp.toLp 2 ![1, 0])

/-- Second unit vector `θ_Q = Q⁻¹ e₁` associated to `Q ∈ O(2)`. -/
def thetaQ (Q : Matrix.orthogonalGroup (Fin 2) ℝ) : E 2 :=
  rot (j := 1) Q⁻¹ (WithLp.toLp 2 ![0, 1])

/-- Absolute sine between frames `Q` and `Q'` in `O(2)`. -/
def sinO (Q Q' : Matrix.orthogonalGroup (Fin 2) ℝ) : ℝ :=
  |inner ℝ (eQ Q) (thetaQ Q')|

private lemma tas_norm_rot (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (x : E 2) :
    ‖rot (j := 1) Q x‖ = ‖x‖ :=
  (orthIso Q).norm_map x

private lemma tas_rot_inv_cancel (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (x : E 2) :
    rot (j := 1) Q (rot (j := 1) Q⁻¹ x) = x := by
  have h := Matrix.toLpLin_mul_same (p := 2) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  have h1 : (Q : Matrix (Fin 2) (Fin 2) ℝ) *
      ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel Q)
  rw [h1, Matrix.toLpLin_one] at h
  exact (LinearMap.congr_fun h x).symm

private lemma tas_inner_rot (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (x y : E 2) :
    inner ℝ (rot (j := 1) Q x) (rot (j := 1) Q y) = inner ℝ x y :=
  (orthIso Q).inner_map_map x y

private lemma inner_eQ (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (ξ : E 2) :
    inner ℝ (eQ Q) ξ = rot (j := 1) Q ξ 0 := by
  rw [← tas_inner_rot Q (eQ Q) ξ]
  unfold eQ
  rw [tas_rot_inv_cancel, PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply]

private lemma inner_thetaQ (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (ξ : E 2) :
    inner ℝ (thetaQ Q) ξ = rot (j := 1) Q ξ 1 := by
  rw [← tas_inner_rot Q (thetaQ Q) ξ]
  unfold thetaQ
  rw [tas_rot_inv_cancel, PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply]

private lemma norm_eQ (Q : Matrix.orthogonalGroup (Fin 2) ℝ) : ‖eQ Q‖ = 1 := by
  rw [← tas_norm_rot Q (eQ Q)]
  unfold eQ
  rw [tas_rot_inv_cancel, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

private lemma inner_eQ_thetaQ_self (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    inner ℝ (eQ Q) (thetaQ Q) = 0 := by
  rw [← tas_inner_rot Q (eQ Q) (thetaQ Q)]
  unfold eQ thetaQ
  rw [tas_rot_inv_cancel, tas_rot_inv_cancel, PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply]

private lemma sinO_eq_tailE_norm (Q Q' : Matrix.orthogonalGroup (Fin 2) ℝ) :
    sinO Q Q' = ‖tailE (j := 1) (rot (j := 1) Q' (eQ Q))‖ := by
  unfold sinO
  rw [real_inner_comm, inner_thetaQ, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  rfl

private lemma sinO_symm (Q Q' : Matrix.orthogonalGroup (Fin 2) ℝ) :
    sinO Q Q' = sinO Q' Q := by
  have h1 : ‖rot (j := 1) Q' (eQ Q)‖ ^ 2 = 1 := by
    rw [tas_norm_rot, norm_eQ, one_pow]
  have h2 : ‖rot (j := 1) Q (eQ Q')‖ ^ 2 = 1 := by
    rw [tas_norm_rot, norm_eQ, one_pow]
  have heq1 : (inner ℝ (eQ Q') (eQ Q)) ^ 2 + (sinO Q Q') ^ 2 = 1 := by
    have hsq : ‖rot (j := 1) Q' (eQ Q)‖ ^ 2 =
        (rot (j := 1) Q' (eQ Q) 0) ^ 2 + (rot (j := 1) Q' (eQ Q) 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← h1, hsq, ← inner_eQ, ← inner_thetaQ]
    unfold sinO
    rw [sq_abs, real_inner_comm (eQ Q) (thetaQ Q')]
  have heq2 : (inner ℝ (eQ Q) (eQ Q')) ^ 2 + (sinO Q' Q) ^ 2 = 1 := by
    have hsq : ‖rot (j := 1) Q (eQ Q')‖ ^ 2 =
        (rot (j := 1) Q (eQ Q') 0) ^ 2 + (rot (j := 1) Q (eQ Q') 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← h2, hsq, ← inner_eQ, ← inner_thetaQ]
    unfold sinO
    rw [sq_abs, real_inner_comm (eQ Q') (thetaQ Q)]
  have hcomm : inner ℝ (eQ Q) (eQ Q') = inner ℝ (eQ Q') (eQ Q) := real_inner_comm _ _
  rw [hcomm] at heq2
  have hsq_eq : (sinO Q Q') ^ 2 = (sinO Q' Q) ^ 2 := by linarith
  have hnn1 : 0 ≤ sinO Q Q' := abs_nonneg _
  have hnn2 : 0 ≤ sinO Q' Q := abs_nonneg _
  nlinarith [sq_nonneg (sinO Q Q' - sinO Q' Q)]

private lemma transverse_of_small_first
    {Q Q' : Matrix.orthogonalGroup (Fin 2) ℝ} {t D : ℝ} {ξ : E 2}
    (ht : 0 < t) (hD0 : 0 < D) (hD1 : D ≤ 1)
    (hsin : D / 2 ≤ sinO Q Q')
    (hnorm : 1 / 2 ≤ t * ‖ξ‖)
    (hsmall : |t * (rot (j := 1) Q ξ 0)| ≤ D / 16) :
    D / 8 ≤ |t * (rot (j := 1) Q' ξ 0)| := by
  have hdecomp : ∀ v : E 2, v = (rot (j := 1) Q v 0) • eQ Q + (rot (j := 1) Q v 1) • thetaQ Q := by
    intro v
    have hrot_eq : rot (j := 1) Q v =
        (rot (j := 1) Q v 0) • (WithLp.toLp 2 ![1, 0] : E 2) +
          (rot (j := 1) Q v 1) • (WithLp.toLp 2 ![0, 1] : E 2) := by
      ext i; fin_cases i <;> simp
    have hinv := congrArg (rot (j := 1) Q⁻¹) hrot_eq
    have hcancel : rot (j := 1) Q⁻¹ (rot (j := 1) Q v) = v := by
      have := tas_rot_inv_cancel Q⁻¹ v
      simpa using this
    rw [hcancel] at hinv
    have hlin_add : ∀ a b : E 2, rot (j := 1) Q⁻¹ (a + b) = rot (j := 1) Q⁻¹ a + rot (j := 1) Q⁻¹ b :=
      fun a b => (orthIso Q⁻¹).map_add a b
    have hlin_smul : ∀ (c : ℝ) (a : E 2), rot (j := 1) Q⁻¹ (c • a) = c • rot (j := 1) Q⁻¹ a :=
      fun c a => (orthIso Q⁻¹).map_smul c a
    rw [hlin_add, hlin_smul, hlin_smul] at hinv
    exact hinv
  have hinner_exp : rot (j := 1) Q' ξ 0 =
      (rot (j := 1) Q ξ 0) * inner ℝ (eQ Q') (eQ Q) +
        (rot (j := 1) Q ξ 1) * inner ℝ (eQ Q') (thetaQ Q) := by
    rw [← inner_eQ Q' ξ]
    conv_lhs => rw [hdecomp ξ]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hc1 : |inner ℝ (eQ Q') (eQ Q)| ≤ 1 := by
    refine (abs_real_inner_le_norm (eQ Q') (eQ Q)).trans ?_
    rw [norm_eQ, norm_eQ, mul_one]
  have hc2 : D / 2 ≤ |inner ℝ (eQ Q') (thetaQ Q)| := by
    rw [sinO_symm] at hsin
    exact hsin
  have hnorm_rot : ‖rot (j := 1) Q ξ‖ = ‖ξ‖ := tas_norm_rot Q ξ
  have hpyth : (t * rot (j := 1) Q ξ 0) ^ 2 + (t * rot (j := 1) Q ξ 1) ^ 2 = (t * ‖ξ‖) ^ 2 := by
    have hsq : ‖rot (j := 1) Q ξ‖ ^ 2 =
        (rot (j := 1) Q ξ 0) ^ 2 + (rot (j := 1) Q ξ 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← hnorm_rot, mul_pow, mul_pow, mul_pow, hsq]
    ring
  have hxi1 : 7 / 16 ≤ |t * rot (j := 1) Q ξ 1| := by
    have h1 : (t * rot (j := 1) Q ξ 0) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]
      have : |t * rot (j := 1) Q ξ 0| ≤ 1 / 16 := hsmall.trans (by linarith)
      nlinarith [abs_nonneg (t * rot (j := 1) Q ξ 0)]
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ (t * ‖ξ‖) ^ 2 := by nlinarith
    have h3 : (7 / 16 : ℝ) ^ 2 ≤ |t * rot (j := 1) Q ξ 1| ^ 2 := by
      rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (t * rot (j := 1) Q ξ 1)]
  have htri :
      |t * rot (j := 1) Q ξ 1| * |inner ℝ (eQ Q') (thetaQ Q)| -
        |t * rot (j := 1) Q ξ 0| * |inner ℝ (eQ Q') (eQ Q)| ≤
      |t * rot (j := 1) Q' ξ 0| := by
    have heq : t * rot (j := 1) Q' ξ 0 =
        (t * rot (j := 1) Q ξ 1) * inner ℝ (eQ Q') (thetaQ Q) +
          (t * rot (j := 1) Q ξ 0) * inner ℝ (eQ Q') (eQ Q) := by
      rw [hinner_exp]; ring
    rw [heq]
    have hsub := abs_sub_abs_le_abs_sub
      ((t * rot (j := 1) Q ξ 1) * inner ℝ (eQ Q') (thetaQ Q))
      (-((t * rot (j := 1) Q ξ 0) * inner ℝ (eQ Q') (eQ Q)))
    rw [sub_neg_eq_add, abs_neg] at hsub
    simpa only [abs_mul] using hsub
  have hterm1 : (7 / 16 : ℝ) * (D / 2) ≤ |t * rot (j := 1) Q ξ 1| * |inner ℝ (eQ Q') (thetaQ Q)| :=
    mul_le_mul hxi1 hc2 (by positivity) (abs_nonneg _)
  have hterm2 : |t * rot (j := 1) Q ξ 0| * |inner ℝ (eQ Q') (eQ Q)| ≤ D / 16 := by
    calc |t * rot (j := 1) Q ξ 0| * |inner ℝ (eQ Q') (eQ Q)|
        ≤ (D / 16) * 1 := mul_le_mul hsmall hc1 (abs_nonneg _) (by positivity)
      _ = D / 16 := mul_one _
  linarith

/-! ### Section 3: Helper bounds and exact dyadic transverse-band decomposition -/

private lemma bandSymbol_continuous (b_band t : ℝ) (Qb : Matrix.orthogonalGroup (Fin 2) ℝ) :
    Continuous (fun ξ : E 2 => bandSymbol b_band t Qb ξ) := by
  unfold bandSymbol psiDyadic cutoff chiBand bump1D
  have hrot_c : Continuous (fun ξ : E 2 => rot (j := 1) Qb ξ 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (orthIso Qb).continuous
  have hc1 : Continuous (fun ξ : E 2 => Real.smoothTransition (2 - ‖t • ξ‖ ^ 2)) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have hc2 : Continuous (fun ξ : E 2 => Real.smoothTransition (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have hc3 : Continuous (fun ξ : E 2 =>
      Real.smoothTransition (2 - (t * rot (j := 1) Qb ξ 0 / b_band) ^ 2)) :=
    Real.smoothTransition.continuous.comp
      (continuous_const.sub (((continuous_const.mul hrot_c).div_const b_band).pow 2))
  have hc4 : Continuous (fun ξ : E 2 =>
      Real.smoothTransition (2 - (2 * (t * rot (j := 1) Qb ξ 0 / b_band)) ^ 2)) :=
    Real.smoothTransition.continuous.comp
      (continuous_const.sub
        ((continuous_const.mul ((continuous_const.mul hrot_c).div_const b_band)).pow 2))
  exact (hc1.sub hc2).mul (hc3.sub hc4)

private lemma bandSymbol_abs_le_one (b_band t : ℝ) (Qb : Matrix.orthogonalGroup (Fin 2) ℝ)
    (ξ : E 2) : |bandSymbol b_band t Qb ξ| ≤ 1 := by
  unfold bandSymbol psiDyadic cutoff chiBand bump1D
  have h1 : |Real.smoothTransition (2 - ‖t • ξ‖ ^ 2) -
      Real.smoothTransition (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (2 - ‖t • ξ‖ ^ 2),
      Real.smoothTransition.le_one (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)],
      by linarith [Real.smoothTransition.le_one (2 - ‖t • ξ‖ ^ 2),
        Real.smoothTransition.nonneg (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)]⟩
  have h2 : |Real.smoothTransition (2 - (t * rot (j := 1) Qb ξ 0 / b_band) ^ 2) -
      Real.smoothTransition (2 - (2 * (t * rot (j := 1) Qb ξ 0 / b_band)) ^ 2)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (2 - (t * rot (j := 1) Qb ξ 0 / b_band) ^ 2),
      Real.smoothTransition.le_one (2 - (2 * (t * rot (j := 1) Qb ξ 0 / b_band)) ^ 2)],
      by linarith [Real.smoothTransition.le_one (2 - (t * rot (j := 1) Qb ξ 0 / b_band) ^ 2),
        Real.smoothTransition.nonneg (2 - (2 * (t * rot (j := 1) Qb ξ 0 / b_band)) ^ 2)]⟩
  rw [abs_mul]
  nlinarith [abs_nonneg (Real.smoothTransition (2 - ‖t • ξ‖ ^ 2) -
    Real.smoothTransition (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)),
    abs_nonneg (Real.smoothTransition (2 - (t * rot (j := 1) Qb ξ 0 / b_band) ^ 2) -
    Real.smoothTransition (2 - (2 * (t * rot (j := 1) Qb ξ 0 / b_band)) ^ 2))]

private lemma bandSymbol_eq_zero_outside {b_band t : ℝ} (ht : 0 < t)
    (Qb : Matrix.orthogonalGroup (Fin 2) ℝ) {ξ : E 2}
    (hξ : ξ ∉ Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)) :
    bandSymbol b_band t Qb ξ = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hξ
  push Not at hξ
  have hzero : psiDyadic (t • ξ) = 0 := by
    apply psiDyadic_eq_zero_of_sqrt_two_le_norm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (div_le_iff₀' ht).mp hξ.le
  simp [bandSymbol, hzero]

private lemma bandSymbol_abs_integrable {b_band t : ℝ} (ht : 0 < t)
    (Qb : Matrix.orthogonalGroup (Fin 2) ℝ) :
    Integrable (fun ξ : E 2 => |bandSymbol b_band t Qb ξ|) volume := by
  refine (bandSymbol_continuous b_band t Qb).abs.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E 2) (Real.sqrt 2 / t)) fun ξ hξ => ?_
  by_contra hnot
  exact hξ (by simp [bandSymbol_eq_zero_outside ht Qb hnot])

private lemma norm_charFun_le_real_univ (α : Measure (E 2)) [IsFiniteMeasure α] (ξ : E 2) :
    ‖charFun α ξ‖ ≤ α.real univ := by
  unfold charFun
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_inner_I (y ξ : E 2) :
    ‖Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)‖ = 1 := by
  have h : -(inner ℝ y ξ : ℂ) * Complex.I = (((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma band_wave_integrable {b_band t : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (Qb : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (y' : E 2)
    (g : E 2 → ℝ) (hg : Continuous g) :
    Integrable (fun ξ : E 2 => g ξ * bandSymbol b_band t Qb ξ *
      (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re) volume := by
  have hwave_c : Continuous (fun ξ : E 2 =>
      (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re) :=
    Complex.continuous_re.comp (continuous_charFun.mul
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).neg).mul
          continuous_const)))
  refine ((hg.mul (bandSymbol_continuous b_band t Qb)).mul hwave_c).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E 2) (Real.sqrt 2 / t)) fun ξ hξ => ?_
  by_contra hnot
  exact hξ (by simp [bandSymbol_eq_zero_outside ht Qb hnot])

private lemma band_complex_integrable {b_band t : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (Qb : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (y' : E 2) :
    Integrable (fun ξ : E 2 =>
      ((bandSymbol b_band t Qb ξ : ℝ) : ℂ) * charFun (ρ.map (PA A)) ξ *
        Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)) volume := by
  have hc : Continuous (fun ξ : E 2 =>
      ((bandSymbol b_band t Qb ξ : ℝ) : ℂ) * charFun (ρ.map (PA A)) ξ *
        Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)) :=
    ((Complex.continuous_ofReal.comp (bandSymbol_continuous b_band t Qb)).mul continuous_charFun).mul
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).neg).mul
          continuous_const))
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E 2) (Real.sqrt 2 / t)) fun ξ hξ => ?_
  by_contra hnot
  exact hξ (by simp [bandSymbol_eq_zero_outside ht Qb hnot])

private lemma transverseField_abs_le {b_band t : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (Qb : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (y' : E 2) :
    |transverseField b_band t ρ Qb A y'| ≤
      (2 * Real.pi) ^ (-(2 : ℝ)) *
        ((ρ.map (PA A)).real univ * (volume (Metric.closedBall (0 : E 2) (Real.sqrt 2 / t))).toReal) := by
  unfold transverseField
  rw [abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdom_int : Integrable ((Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)).indicator
      (fun _ => (ρ.map (PA A)).real univ)) volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E 2) (Real.sqrt 2 / t))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact integrable_const _
  have hpt : ∀ ξ : E 2,
      ‖bandSymbol b_band t Qb ξ *
        (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re‖ ≤
      (Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)).indicator
        (fun _ => (ρ.map (PA A)).real univ) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)
    · rw [Set.indicator_of_mem hξ, Real.norm_eq_abs, abs_mul]
      have hb1 := bandSymbol_abs_le_one b_band t Qb ξ
      have hw1 : |(charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re| ≤
          (ρ.map (PA A)).real univ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_exp_neg_inner_I, mul_one]
        exact norm_charFun_le_real_univ _ _
      nlinarith [abs_nonneg (bandSymbol b_band t Qb ξ),
        abs_nonneg (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re]
    · rw [Set.indicator_of_notMem hξ, bandSymbol_eq_zero_outside ht Qb hξ]
      simp
  have hint : Integrable (fun ξ : E 2 =>
      ‖bandSymbol b_band t Qb ξ *
        (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re‖) volume := by
    simpa using (band_wave_integrable ht ρ Qb A y' (fun _ => 1) continuous_const).norm
  have hnorm_le : |∫ ξ : E 2, bandSymbol b_band t Qb ξ *
      (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re| ≤
      ∫ ξ : E 2, ‖bandSymbol b_band t Qb ξ *
        (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re‖ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun ξ : E 2 => bandSymbol b_band t Qb ξ *
        (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re)
  calc |∫ ξ : E 2, bandSymbol b_band t Qb ξ *
          (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re|
      ≤ ∫ ξ : E 2, ‖bandSymbol b_band t Qb ξ *
          (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re‖ := hnorm_le
    _ ≤ ∫ ξ : E 2, (Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)).indicator
          (fun _ => (ρ.map (PA A)).real univ) ξ := integral_mono hint hdom_int hpt
    _ = (ρ.map (PA A)).real univ * (volume (Metric.closedBall (0 : E 2) (Real.sqrt 2 / t))).toReal := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
          Measure.real, mul_comm]

private lemma transverseField_continuous_shift {b_band t D : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (Q Qb : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (y : E 2) :
    Continuous (fun u : ℝ =>
      transverseField b_band t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)) := by
  unfold transverseField
  refine continuous_const.mul ?_
  have hdom : Integrable ((Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)).indicator
      (fun _ => (ρ.map (PA A)).real univ)) volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E 2) (Real.sqrt 2 / t))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact integrable_const _
  refine continuous_of_dominated (bound :=
      (Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)).indicator
        (fun _ => (ρ.map (PA A)).real univ)) ?_ ?_ hdom ?_
  · intro u
    simpa using (band_wave_integrable ht ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)
      (fun _ => 1) continuous_const).aestronglyMeasurable
  · intro u
    refine ae_of_all _ fun ξ => ?_
    by_cases hξ : ξ ∈ Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)
    · rw [Set.indicator_of_mem hξ, Real.norm_eq_abs, abs_mul]
      have hb1 := bandSymbol_abs_le_one b_band t Qb ξ
      have hw1 : |(charFun (ρ.map (PA A)) ξ *
          Complex.exp (-(inner ℝ (y - (2 * Real.pi * u * t / D) • eQ Q) ξ : ℝ) * Complex.I)).re| ≤
          (ρ.map (PA A)).real univ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_exp_neg_inner_I, mul_one]
        exact norm_charFun_le_real_univ _ _
      nlinarith [abs_nonneg (bandSymbol b_band t Qb ξ),
        abs_nonneg (charFun (ρ.map (PA A)) ξ *
          Complex.exp (-(inner ℝ (y - (2 * Real.pi * u * t / D) • eQ Q) ξ : ℝ) * Complex.I)).re]
    · rw [Set.indicator_of_notMem hξ, bandSymbol_eq_zero_outside ht Qb hξ]
      simp
  · refine ae_of_all _ fun ξ => ?_
    have h1 : Continuous (fun u : ℝ => y - (2 * Real.pi * u * t / D) • eQ Q) :=
      continuous_const.sub (((by fun_prop : Continuous fun u : ℝ =>
        2 * Real.pi * u * t / D)).smul continuous_const)
    exact continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (h1.inner continuous_const)).neg).mul continuous_const))))

private lemma band_sum_eq_one_of_ge {t : ℝ} {N : ℕ} {Q : Matrix.orthogonalGroup (Fin 2) ℝ}
    {ξ : E 2} (ht : 0 < t)
    (hupper : t * ‖ξ‖ ≤ Real.sqrt 2)
    (hlower : (2 : ℝ)⁻¹ ^ (N - 2) ≤ |t * (rot (j := 1) Q ξ 0)|)
    (hN : 2 ≤ N) :
    ∑ k ∈ Finset.range N, chiBand (t * (rot (j := 1) Q ξ 0) / (2 * (2 : ℝ)⁻¹ ^ k)) = 1 := by
  have hrew : ∀ k : ℕ,
      t * (rot (j := 1) Q ξ 0) / (2 * (2 : ℝ)⁻¹ ^ k) =
        (2 : ℝ) ^ k * (t * (rot (j := 1) Q ξ 0) / 2) := by
    intro k
    rw [div_eq_mul_inv, mul_inv, inv_pow, inv_inv]
    ring
  simp_rw [hrew, sum_chiBand]
  have hsmall : |t * (rot (j := 1) Q ξ 0) / 2| ≤ 1 := by
    have hcoord : |rot (j := 1) Q ξ 0| ≤ ‖ξ‖ := by
      rw [← tas_norm_rot Q ξ]
      exact PiLp.norm_apply_le (rot (j := 1) Q ξ) 0
    have habs : |t * rot (j := 1) Q ξ 0| ≤ Real.sqrt 2 := by
      rw [abs_mul, abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left hcoord ht.le).trans hupper
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs2 : Real.sqrt 2 ≤ 2 := by
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
    linarith
  have hbig : Real.sqrt 2 ≤ |(2 : ℝ) ^ N * (t * (rot (j := 1) Q ξ 0) / 2)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpow : (2 : ℝ) ^ N * ((2 : ℝ)⁻¹ ^ (N - 2) / 2) = 2 := by
      have hN' : N = (N - 2) + 2 := (Nat.sub_add_cancel hN).symm
      conv_lhs => rw [hN', pow_add]
      rw [inv_pow]
      have hne : (2 : ℝ) ^ (N - 2) ≠ 0 := by positivity
      field_simp
      norm_num
    have hs2 : Real.sqrt 2 ≤ 2 := by
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
    have hmul : (2 : ℝ) ^ N * ((2 : ℝ)⁻¹ ^ (N - 2) / 2) ≤
        (2 : ℝ) ^ N * (|t * rot (j := 1) Q ξ 0| / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlower (by norm_num)) (by positivity)
    linarith
  rw [bump1D_eq_one_of_abs_le_one hsmall, bump1D_eq_zero_of_sqrt_two_le_abs hbig, sub_zero]

/-- Pointwise symbol decomposition on a dyadic sine bin `D = 2⁻¹ ^ j`. -/
lemma psiDyadic_two_angle_eq
    {Q Q' : Matrix.orthogonalGroup (Fin 2) ℝ} {t : ℝ} {j : ℕ} {ξ : E 2}
    (ht : 0 < t)
    (hsin : (2 : ℝ)⁻¹ ^ j / 2 ≤ sinO Q Q') :
    let D := (2 : ℝ)⁻¹ ^ j
    psiDyadic (t • ξ) =
      (1 - phiBump (t * (rot (j := 1) Q ξ 0) / D)) *
        (∑ k ∈ Finset.range (j + 7), bandSymbol (2 * (2 : ℝ)⁻¹ ^ k) t Q ξ) +
      phiBump (t * (rot (j := 1) Q ξ 0) / D) *
        (∑ k ∈ Finset.range (j + 5), bandSymbol (2 * (2 : ℝ)⁻¹ ^ k) t Q' ξ) := by
  intro D
  have hD0 : 0 < D := by unfold D; positivity
  have hD1 : D ≤ 1 := by unfold D; exact pow_le_one₀ (by norm_num) (by norm_num)
  by_cases hpsi : psiDyadic (t • ξ) = 0
  · simp [bandSymbol, hpsi]
  have hnorm_lo : 1 / 2 ≤ t * ‖ξ‖ := by
    by_contra hlt
    push Not at hlt
    apply hpsi
    apply psiDyadic_eq_zero_of_norm_le_half
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact hlt.le
  have hnorm_hi : t * ‖ξ‖ ≤ Real.sqrt 2 := by
    by_contra hgt
    push Not at hgt
    apply hpsi
    apply psiDyadic_eq_zero_of_sqrt_two_le_norm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact hgt.le
  have hsum1 :
      (1 - phiBump (t * (rot (j := 1) Q ξ 0) / D)) *
        (∑ k ∈ Finset.range (j + 7), chiBand (t * (rot (j := 1) Q ξ 0) / (2 * (2 : ℝ)⁻¹ ^ k))) =
      1 - phiBump (t * (rot (j := 1) Q ξ 0) / D) := by
    by_cases h1 : |t * (rot (j := 1) Q ξ 0)| ≤ D / 24
    · have hdiv : |t * (rot (j := 1) Q ξ 0) / D| ≤ 1 / 24 := by
        rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]; linarith
      rw [phiBump_eq_one_of_abs_le hdiv, sub_self, zero_mul]
    · push Not at h1
      have hlow : (2 : ℝ)⁻¹ ^ (j + 7 - 2) ≤ |t * (rot (j := 1) Q ξ 0)| := by
        have hpow : (2 : ℝ)⁻¹ ^ (j + 7 - 2) = D / 32 := by
          unfold D
          rw [show j + 7 - 2 = j + 5 by omega, pow_add]
          norm_num; ring
        rw [hpow]; linarith
      rw [band_sum_eq_one_of_ge ht hnorm_hi hlow (by omega), mul_one]
  have hsum2 :
      phiBump (t * (rot (j := 1) Q ξ 0) / D) *
        (∑ k ∈ Finset.range (j + 5), chiBand (t * (rot (j := 1) Q' ξ 0) / (2 * (2 : ℝ)⁻¹ ^ k))) =
      phiBump (t * (rot (j := 1) Q ξ 0) / D) := by
    by_cases h2 : D / 16 ≤ |t * (rot (j := 1) Q ξ 0)|
    · have hdiv : 1 / 16 ≤ |t * (rot (j := 1) Q ξ 0) / D| := by
        rw [abs_div, abs_of_pos hD0, le_div_iff₀ hD0]; linarith
      rw [phiBump_eq_zero_of_abs_ge hdiv, zero_mul]
    · push Not at h2
      have htr := transverse_of_small_first ht hD0 hD1 hsin hnorm_lo h2.le
      have hlow : (2 : ℝ)⁻¹ ^ (j + 5 - 2) ≤ |t * (rot (j := 1) Q' ξ 0)| := by
        have hpow : (2 : ℝ)⁻¹ ^ (j + 5 - 2) = D / 8 := by
          unfold D
          rw [show j + 5 - 2 = j + 3 by omega, pow_add]
          norm_num; ring
        rw [hpow]; exact htr
      rw [band_sum_eq_one_of_ge ht hnorm_hi hlow (by omega), mul_one]
  simp only [bandSymbol, ← Finset.mul_sum]
  calc psiDyadic (t • ξ)
      = psiDyadic (t • ξ) *
          ((1 - phiBump (t * (rot (j := 1) Q ξ 0) / D)) +
            phiBump (t * (rot (j := 1) Q ξ 0) / D)) := by ring
    _ = (1 - phiBump (t * (rot (j := 1) Q ξ 0) / D)) *
          (psiDyadic (t • ξ) * ∑ k ∈ Finset.range (j + 7),
            chiBand (t * (rot (j := 1) Q ξ 0) / (2 * (2 : ℝ)⁻¹ ^ k))) +
        phiBump (t * (rot (j := 1) Q ξ 0) / D) *
          (psiDyadic (t • ξ) * ∑ k ∈ Finset.range (j + 5),
            chiBand (t * (rot (j := 1) Q' ξ 0) / (2 * (2 : ℝ)⁻¹ ^ k))) := by
        rw [mul_add]
        congr 1
        · rw [← mul_assoc, mul_comm (1 - _), mul_assoc, hsum1, mul_comm]
        · rw [← mul_assoc, mul_comm (phiBump _), mul_assoc, hsum2, mul_comm]

/-- Key Fubini identity: multiplying a transverse-band integral by `phiBump (t (rot Q ξ 0) / D)`
equals integrating the shifted transverse field against `(phiHatSchwartz u).re`. -/
lemma phiBump_mul_transverse_eq
    {b_band t D : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (Q Q_band : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (y : E 2) :
    (2 * Real.pi) ^ (-(2 : ℝ)) *
      (∫ ξ : E 2, phiBump (t * (rot (j := 1) Q ξ 0) / D) * bandSymbol b_band t Q_band ξ *
        (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) =
    ∫ u : ℝ, (phiHatSchwartz u).re *
      transverseField b_band t ρ Q_band A (y - (2 * Real.pi * u * t / D) • eQ Q) := by
  let F : E 2 → ℝ → ℂ := fun ξ u =>
    ((bandSymbol b_band t Q_band ξ : ℝ) : ℂ) * phiHatSchwartz u *
      charFun (ρ.map (PA A)) ξ *
      Complex.exp (-(inner ℝ (y - (2 * Real.pi * u * t / D) • eQ Q) ξ : ℝ) * Complex.I)
  have hphase_eq : ∀ (ξ : E 2) (u : ℝ),
      Complex.exp ((2 * Real.pi * u * (t * (rot (j := 1) Q ξ 0) / D) : ℝ) * Complex.I) *
        phiHatSchwartz u * ((bandSymbol b_band t Q_band ξ : ℝ) : ℂ) *
        (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) = F ξ u := by
    intro ξ u
    dsimp only [F]
    have hinner :
        -(inner ℝ (y - (2 * Real.pi * u * t / D) • eQ Q) ξ : ℂ) * Complex.I =
        ((2 * Real.pi * u * (t * (rot (j := 1) Q ξ 0) / D) : ℝ) : ℂ) * Complex.I +
          (-(inner ℝ y ξ : ℂ) * Complex.I) := by
      have hr : -(inner ℝ (y - (2 * Real.pi * u * t / D) • eQ Q) ξ : ℝ) =
          (2 * Real.pi * u * (t * (rot (j := 1) Q ξ 0) / D)) - inner ℝ y ξ := by
        rw [inner_sub_left, inner_smul_left, inner_eQ]
        simp only [conj_trivial]
        ring
      have hc := congrArg (fun x : ℝ => (x : ℂ) * Complex.I) hr
      rw [Complex.ofReal_neg] at hc
      rw [hc]
      push_cast
      ring
    rw [hinner, Complex.exp_add]
    ring
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hF_cont : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F
      have hc_char : Continuous (fun p : E 2 × ℝ => charFun (ρ.map (PA A)) p.1) :=
        continuous_charFun.comp continuous_fst
      have hc_inner : Continuous (fun p : E 2 × ℝ =>
          inner ℝ (y - (2 * Real.pi * p.2 * t / D) • eQ Q) p.1) := by
        have h1 : Continuous (fun p : E 2 × ℝ => y - (2 * Real.pi * p.2 * t / D) • eQ Q) :=
          continuous_const.sub (((by fun_prop : Continuous fun p : E 2 × ℝ =>
            2 * Real.pi * p.2 * t / D)).smul continuous_const)
        exact h1.inner continuous_fst
      exact (((Complex.continuous_ofReal.comp ((bandSymbol_continuous b_band t Q_band).comp continuous_fst)).mul
        (phiHatSchwartz.continuous.comp continuous_snd)).mul hc_char).mul
        (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp hc_inner).neg).mul continuous_const))
    have hdom : Integrable (fun p : E 2 × ℝ =>
        (|bandSymbol b_band t Q_band p.1| * ((ρ.map (PA A)).real univ)) * ‖phiHatSchwartz p.2‖)
        (volume.prod volume) :=
      ((bandSymbol_abs_integrable ht Q_band).mul_const _).mul_prod phiHatSchwartz.integrable.norm
    refine hdom.mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_exp_neg_inner_I, mul_one]
    have hchar_le := norm_charFun_le_real_univ (ρ.map (PA A)) p.1
    have h1 : |bandSymbol b_band t Q_band p.1| * ‖phiHatSchwartz p.2‖ *
        ‖charFun (ρ.map (PA A)) p.1‖ ≤
        |bandSymbol b_band t Q_band p.1| * ‖phiHatSchwartz p.2‖ *
        ((ρ.map (PA A)).real univ) :=
      mul_le_mul_of_nonneg_left hchar_le (by positivity)
    linarith
  have hLHS_eq :
      (∫ ξ : E 2, phiBump (t * (rot (j := 1) Q ξ 0) / D) * bandSymbol b_band t Q_band ξ *
        (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) =
      (∫ ξ : E 2, ∫ u : ℝ, F ξ u).re := by
    have hre : ∀ ξ : E 2,
        phiBump (t * (rot (j := 1) Q ξ 0) / D) * bandSymbol b_band t Q_band ξ *
          (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re =
        (∫ u : ℝ, F ξ u).re := by
      intro ξ
      have hmul :
          ((phiBump (t * (rot (j := 1) Q ξ 0) / D) * bandSymbol b_band t Q_band ξ : ℝ) : ℂ) *
            (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) =
          ∫ u : ℝ, F ξ u := by
        rw [Complex.ofReal_mul, phiBump_fourier_eq]
        rw [← integral_mul_const, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun u => hphase_eq ξ u)
      have := congrArg Complex.re hmul
      simpa [Complex.mul_re] using this
    simp_rw [hre]
    exact Complex.reCLM.integral_comp_comm hF_int.integral_prod_left
  rw [hLHS_eq, integral_integral_swap hF_int]
  change (2 * Real.pi) ^ (-(2 : ℝ)) * Complex.reCLM (∫ u : ℝ, ∫ ξ : E 2, F ξ u) = _
  have hcomm := Complex.reCLM.integral_comp_comm hF_int.integral_prod_right
  dsimp only [Function.uncurry] at hcomm
  rw [← hcomm]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hre_u : phiHatSchwartz u = ((phiHatSchwartz u).re : ℂ) :=
    Complex.ext rfl (by simp [phiHat_im_eq_zero u])
  have hpull : (∫ ξ : E 2, F ξ u) =
      ((phiHatSchwartz u).re : ℂ) *
        ∫ ξ : E 2, ((bandSymbol b_band t Q_band ξ : ℝ) : ℂ) * charFun (ρ.map (PA A)) ξ *
          Complex.exp (-(inner ℝ (y - (2 * Real.pi * u * t / D) • eQ Q) ξ : ℝ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only [F]
    conv_lhs => rw [hre_u]
    ring
  dsimp only
  rw [Complex.reCLM_apply, hpull]
  have hint_c := band_complex_integrable (b_band := b_band) ht ρ Q_band A
    (y - (2 * Real.pi * u * t / D) • eQ Q)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre_int := Complex.reCLM.integral_comp_comm hint_c
  change (2 * Real.pi) ^ (-(2 : ℝ)) *
      ((phiHatSchwartz u).re * Complex.reCLM (∫ ξ : E 2,
        ((bandSymbol b_band t Q_band ξ : ℝ) : ℂ) * charFun (ρ.map (PA A)) ξ *
          Complex.exp (-(inner ℝ (y - (2 * Real.pi * u * t / D) • eQ Q) ξ : ℝ) * Complex.I))) = _
  rw [← hre_int]
  unfold transverseField
  have hring : (2 * Real.pi) ^ (-(2 : ℝ)) * ((phiHatSchwartz u).re *
      ∫ ξ : E 2, Complex.reCLM (((bandSymbol b_band t Q_band ξ : ℝ) : ℂ) *
        charFun (ρ.map (PA A)) ξ *
        Complex.exp (-(inner ℝ (y - (2 * Real.pi * u * t / D) • eQ Q) ξ : ℝ) * Complex.I))) =
      (phiHatSchwartz u).re * ((2 * Real.pi) ^ (-(2 : ℝ)) *
      ∫ ξ : E 2, Complex.reCLM (((bandSymbol b_band t Q_band ξ : ℝ) : ℂ) *
        charFun (ρ.map (PA A)) ξ *
        Complex.exp (-(inner ℝ (y - (2 * Real.pi * u * t / D) • eQ Q) ξ : ℝ) * Complex.I))) := by ring
  rw [hring]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [Complex.reCLM_apply, mul_assoc, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

set_option maxHeartbeats 400000 in
/-- Bound on `|annularField t ρ A y|` in terms of pure `transverseField` shifted along `eQ Q`. -/
lemma abs_annularField_two_angle_le
    {Q Q' : Matrix.orthogonalGroup (Fin 2) ℝ} {t : ℝ} {j : ℕ}
    (ht : 0 < t)
    (hsin : (2 : ℝ)⁻¹ ^ j / 2 ≤ sinO Q Q')
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] (A : Mat 4 2) (y : E 2) :
    let D := (2 : ℝ)⁻¹ ^ j
    |annularField t ρ A y| ≤
      (∑ k ∈ Finset.range (j + 7),
        |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y|) +
      (∫ u : ℝ, ‖phiHatSchwartz u‖ *
        (∑ k ∈ Finset.range (j + 7),
          |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)|)) +
      (∫ u : ℝ, ‖phiHatSchwartz u‖ *
        (∑ k ∈ Finset.range (j + 5),
          |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q)|)) := by
  intro D
  have hphi_cont : Continuous (fun ξ : E 2 => phiBump (t * rot (j := 1) Q ξ 0 / D)) := by
    have hrot_c : Continuous (fun ξ : E 2 => rot (j := 1) Q ξ 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (orthIso Q).continuous
    have hc : Continuous phiBump := by
      unfold phiBump bump1D
      exact Real.smoothTransition.continuous.comp (by fun_prop)
    exact hc.comp ((continuous_const.mul hrot_c).div_const D)
  have h_ann_eq : annularField t ρ A y =
      (∑ k ∈ Finset.range (j + 7), transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y) -
      (∑ k ∈ Finset.range (j + 7),
        ∫ u : ℝ, (phiHatSchwartz u).re *
          transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)) +
      (∑ k ∈ Finset.range (j + 5),
        ∫ u : ℝ, (phiHatSchwartz u).re *
          transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q)) := by
    unfold annularField
    have hpt : ∀ ξ : E 2,
        psiDyadic (t • ξ) *
          (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re =
        (∑ k ∈ Finset.range (j + 7),
          bandSymbol (2 * (2 : ℝ)⁻¹ ^ k) t Q ξ *
            (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) -
        (∑ k ∈ Finset.range (j + 7),
          phiBump (t * (rot (j := 1) Q ξ 0) / D) * bandSymbol (2 * (2 : ℝ)⁻¹ ^ k) t Q ξ *
            (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) +
        (∑ k ∈ Finset.range (j + 5),
          phiBump (t * (rot (j := 1) Q ξ 0) / D) * bandSymbol (2 * (2 : ℝ)⁻¹ ^ k) t Q' ξ *
            (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) := by
      intro ξ
      rw [psiDyadic_two_angle_eq ht hsin (ξ := ξ)]
      simp only [Finset.mul_sum]
      rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_; ring
    simp_rw [hpt]
    have hi1 : ∀ k ∈ Finset.range (j + 7), Integrable (fun ξ : E 2 =>
        bandSymbol (2 * (2 : ℝ)⁻¹ ^ k) t Q ξ *
          (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) volume := by
      intro k _
      simpa using band_wave_integrable ht ρ Q A y (fun _ => 1) continuous_const
    have hi2 : ∀ k ∈ Finset.range (j + 7), Integrable (fun ξ : E 2 =>
        phiBump (t * (rot (j := 1) Q ξ 0) / D) * bandSymbol (2 * (2 : ℝ)⁻¹ ^ k) t Q ξ *
          (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) volume :=
      fun k _ => band_wave_integrable ht ρ Q A y _ hphi_cont
    have hi3 : ∀ k ∈ Finset.range (j + 5), Integrable (fun ξ : E 2 =>
        phiBump (t * (rot (j := 1) Q ξ 0) / D) * bandSymbol (2 * (2 : ℝ)⁻¹ ^ k) t Q' ξ *
          (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) volume :=
      fun k _ => band_wave_integrable ht ρ Q' A y _ hphi_cont
    have hsum_int : ∀ {s : Finset ℕ} {f : ℕ → E 2 → ℝ},
        (∀ k ∈ s, Integrable (f k) volume) → Integrable (fun ξ => ∑ k ∈ s, f k ξ) volume := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simpa using integrable_zero (E 2) ℝ volume
      | insert a s ha ih =>
        have h1 : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
        have h2 : Integrable (fun ξ => ∑ k ∈ s, f k ξ) volume :=
          ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
        refine (h1.add h2).congr (ae_of_all _ fun ξ => ?_)
        change f a ξ + ∑ k ∈ s, f k ξ = ∑ k ∈ insert a s, f k ξ
        rw [Finset.sum_insert ha]
    have h12 : Integrable (fun ξ : E 2 =>
        (∑ k ∈ Finset.range (j + 7),
          bandSymbol (2 * (2 : ℝ)⁻¹ ^ k) t Q ξ *
            (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) -
        (∑ k ∈ Finset.range (j + 7),
          phiBump (t * (rot (j := 1) Q ξ 0) / D) * bandSymbol (2 * (2 : ℝ)⁻¹ ^ k) t Q ξ *
            (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re)) volume :=
      (hsum_int hi1).sub (hsum_int hi2)
    rw [integral_add h12 (hsum_int hi3),
      integral_sub (hsum_int hi1) (hsum_int hi2),
      integral_finsetSum _ hi1, integral_finsetSum _ hi2, integral_finsetSum _ hi3,
      mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ => phiBump_mul_transverse_eq ht ρ Q Q A y
    · refine Finset.sum_congr rfl fun k _ => phiBump_mul_transverse_eq ht ρ Q Q' A y
  have h_u_int : ∀ (b_band : ℝ) (Qb : Matrix.orthogonalGroup (Fin 2) ℝ),
      Integrable (fun u : ℝ => ‖phiHatSchwartz u‖ *
        |transverseField b_band t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)|) volume := by
    intro b_band Qb
    refine (phiHatSchwartz.integrable.norm.mul_const
        ((2 * Real.pi) ^ (-(2 : ℝ)) *
          ((ρ.map (PA A)).real univ *
            (volume (Metric.closedBall (0 : E 2) (Real.sqrt 2 / t))).toReal))).mono'
      (phiHatSchwartz.continuous.norm.mul
        (transverseField_continuous_shift ht ρ Q Qb A y).abs).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left (transverseField_abs_le ht ρ Qb A _) (norm_nonneg _)
  have hsum_abs_int : ∀ (M : ℕ) (Qb : Matrix.orthogonalGroup (Fin 2) ℝ),
      |∑ k ∈ Finset.range M, ∫ u : ℝ, (phiHatSchwartz u).re *
        transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)| ≤
      ∫ u : ℝ, ‖phiHatSchwartz u‖ *
        (∑ k ∈ Finset.range M,
          |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)|) := by
    intro M Qb
    calc |∑ k ∈ Finset.range M, ∫ u : ℝ, (phiHatSchwartz u).re *
            transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)|
        ≤ ∑ k ∈ Finset.range M, |∫ u : ℝ, (phiHatSchwartz u).re *
            transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range M, ∫ u : ℝ, ‖phiHatSchwartz u‖ *
            |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)| := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hnorm : |∫ u : ℝ, (phiHatSchwartz u).re *
              transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)| ≤
              ∫ u : ℝ, ‖(phiHatSchwartz u).re *
                transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)‖ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun u : ℝ => (phiHatSchwartz u).re *
                transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q))
          refine hnorm.trans ?_
          refine integral_mono ?_ (h_u_int (2 * (2 : ℝ)⁻¹ ^ k) Qb) fun u => ?_
          · refine (h_u_int (2 * (2 : ℝ)⁻¹ ^ k) Qb).mono'
              (((Complex.continuous_re.comp phiHatSchwartz.continuous).mul
                (transverseField_continuous_shift ht ρ Q Qb A y)).norm).aestronglyMeasurable
              (ae_of_all _ fun u => ?_)
            rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)
      _ = ∫ u : ℝ, ‖phiHatSchwartz u‖ *
            (∑ k ∈ Finset.range M,
              |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Qb A (y - (2 * Real.pi * u * t / D) • eQ Q)|) := by
          rw [← integral_finsetSum _ fun k _ => h_u_int (2 * (2 : ℝ)⁻¹ ^ k) Qb]
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          dsimp only
          rw [Finset.mul_sum]
  rw [h_ann_eq]
  calc |(∑ k ∈ Finset.range (j + 7), transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y) -
          (∑ k ∈ Finset.range (j + 7), ∫ u : ℝ, (phiHatSchwartz u).re *
            transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)) +
          (∑ k ∈ Finset.range (j + 5), ∫ u : ℝ, (phiHatSchwartz u).re *
            transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q))|
      ≤ |(∑ k ∈ Finset.range (j + 7), transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y) -
          (∑ k ∈ Finset.range (j + 7), ∫ u : ℝ, (phiHatSchwartz u).re *
            transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q))| +
        |∑ k ∈ Finset.range (j + 5), ∫ u : ℝ, (phiHatSchwartz u).re *
            transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q)| :=
        abs_add_le _ _
    _ ≤ (|∑ k ∈ Finset.range (j + 7), transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y| +
          |∑ k ∈ Finset.range (j + 7), ∫ u : ℝ, (phiHatSchwartz u).re *
            transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)|) +
        |∑ k ∈ Finset.range (j + 5), ∫ u : ℝ, (phiHatSchwartz u).re *
            transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q)| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (Finset.abs_sum_le_sum_abs _ _) (hsum_abs_int (j + 7) Q))
          (hsum_abs_int (j + 5) Q')

/-! ### Section 4: Shift weights, grid supremum field, list construction, and two-angle reduction -/

/-- The row `tailRow Q A` of `rotMat Q A` (row 1). -/
def tasTailRow (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) : Mat 4 1 :=
  Matrix.of fun (i : Fin 1) (j : Fin 4) => rotMat (j := 1) Q A i.succ j

/-- Reconstruction `backMat41 Q w B = Q⁻¹ (stack B w)`. -/
def tasBackMat41 (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B : E 4) : Mat 4 2 :=
  rotMat (j := 1) Q⁻¹ (stack B w)

/-- Shift weight for integer scalar-grid shift `r : ℤ` induced by `phiHatSchwartz`. -/
def wShift (r : ℤ) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, (if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) ∂volume

/-- Supremum of `|transverseField|` over the scalar strip `|(rot Q y) 1 - k * t| ≤ t`. -/
def supBandField (b_band t : ℝ) (ρ : Measure (Z 4 2))
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (k : ℤ) : ℝ≥0∞ :=
  ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
    ENNReal.ofReal |transverseField b_band t ρ Q A y|

lemma supBandField_sq_eq (b_band t : ℝ) (ρ : Measure (Z 4 2))
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (k : ℤ) :
    supBandField b_band t ρ Q A k ^ 2 =
      ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
        ENNReal.ofReal (transverseField b_band t ρ Q A y ^ 2) := by
  unfold supBandField
  apply le_antisymm
  · have hmono : ∀ a : ℝ≥0∞,
        (∀ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
          ENNReal.ofReal |transverseField b_band t ρ Q A y| ≤ a) →
        (⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
          ENNReal.ofReal |transverseField b_band t ρ Q A y|) ≤ a :=
      fun _ h => iSup₂_le h
    let S := ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
      ENNReal.ofReal (transverseField b_band t ρ Q A y ^ 2)
    have hle : (⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
        ENNReal.ofReal |transverseField b_band t ρ Q A y|) ≤ S ^ (1 / 2 : ℝ) := by
      refine hmono _ fun y hy => ?_
      have h1 : ENNReal.ofReal (transverseField b_band t ρ Q A y ^ 2) ≤ S :=
        le_iSup₂ (f := fun y _ => ENNReal.ofReal (transverseField b_band t ρ Q A y ^ 2)) y hy
      have h2 : ENNReal.ofReal (transverseField b_band t ρ Q A y ^ 2) ^ (1 / 2 : ℝ) ≤
          S ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine le_trans ?_ h2
      have heq : ENNReal.ofReal ((transverseField b_band t ρ Q A y ^ 2) ^ (1 / 2 : ℝ)) =
          ENNReal.ofReal (transverseField b_band t ρ Q A y ^ 2) ^ (1 / 2 : ℝ) :=
        (ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
      rw [← heq]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    calc (⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
            ENNReal.ofReal |transverseField b_band t ρ Q A y|) ^ 2
        ≤ (S ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left hle 2
      _ = S := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  · refine iSup₂_le fun y hy => ?_
    have hle : ENNReal.ofReal |transverseField b_band t ρ Q A y| ≤
        ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
          ENNReal.ofReal |transverseField b_band t ρ Q A y| :=
      le_iSup₂ (f := fun y _ => ENNReal.ofReal |transverseField b_band t ρ Q A y|) y hy
    calc ENNReal.ofReal (transverseField b_band t ρ Q A y ^ 2)
        = (ENNReal.ofReal |transverseField b_band t ρ Q A y|) ^ 2 := by
          rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ ≤ _ := pow_le_pow_left hle 2

/-- The shift weights `wShift r` have finite sum over `ℤ`. -/
lemma tsum_wShift_lt_top : ∑' r : ℤ, wShift r < ⊤ := by
  have hmeas : ∀ r : ℤ, Measurable (fun u : ℝ =>
      if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) := by
    intro r
    exact Measurable.ite
      (measurableSet_le measurable_const
        ((measurable_const.mul continuous_abs.measurable).add measurable_const))
      (ENNReal.measurable_ofReal.comp phiHatSchwartz.continuous.norm.measurable)
      measurable_const
  unfold wShift
  rw [← lintegral_tsum fun r => (hmeas r).aemeasurable]
  have hpt : ∀ u : ℝ,
      (∑' r : ℤ, if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) ≤
      ENNReal.ofReal (15 * ((1 + |u|) * ‖phiHatSchwartz u‖)) := by
    intro u
    let M : ℕ := Nat.floor (2 * Real.pi * |u| + 2)
    have hsub : ∀ r : ℤ, |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 → r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      intro r hr
      rw [Finset.mem_Icc]
      have h1 : (r.natAbs : ℝ) ≤ 2 * Real.pi * |u| + 2 := by
        have hcast : (r.natAbs : ℝ) = |(r : ℝ)| := by
          rcases Int.natAbs_eq r with h | h
          · have hr0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ r)
            rw [abs_of_nonneg hr0]
            have hpos : ((r.natAbs : ℤ) : ℝ) = (r : ℝ) := by exact_mod_cast (by omega : (r.natAbs : ℤ) = r)
            simpa using hpos
          · have hr0 : (r : ℝ) ≤ 0 := by exact_mod_cast (by omega : r ≤ 0)
            rw [abs_of_nonpos hr0]
            have hneg : ((r.natAbs : ℤ) : ℝ) = -(r : ℝ) := by exact_mod_cast (by omega : (r.natAbs : ℤ) = -r)
            simpa using hneg
        linarith
      have h2 : r.natAbs ≤ M := Nat.le_floor h1
      have h3 : -(M : ℤ) ≤ r ∧ r ≤ (M : ℤ) := by omega
      exact h3
    calc (∑' r : ℤ, if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then ENNReal.ofReal ‖phiHatSchwartz u‖ else 0)
        ≤ ∑' r : ℤ, if r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) then ENNReal.ofReal ‖phiHatSchwartz u‖ else 0 := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (hsub r h1) h2
          · exact bot_le
          · exact le_rfl
      _ = ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ENNReal.ofReal ‖phiHatSchwartz u‖ := by
          rw [tsum_eq_sum (s := Finset.Icc (-(M : ℤ)) (M : ℤ))]
          · refine Finset.sum_congr rfl fun r hr => by simp [hr]
          · intro r hr; simp [hr]
      _ = ENNReal.ofReal (((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) * ‖phiHatSchwartz u‖) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (15 * ((1 + |u|) * ‖phiHatSchwartz u‖)) := by
          apply ENNReal.ofReal_le_ofReal
          have hcard : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) = 2 * (M : ℝ) + 1 := by
            have hc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
              rw [Int.card_Icc]; omega
            rw [hc]; push_cast; ring
          have hM : (M : ℝ) ≤ 2 * Real.pi * |u| + 2 :=
            Nat.floor_le (by positivity)
          have hpi : Real.pi ≤ 3.5 := le_of_lt (Real.pi_lt_d2.trans (by norm_num))
          have hbound : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) ≤ 15 * (1 + |u|) := by
            rw [hcard]
            nlinarith [abs_nonneg u]
          have hmul := mul_le_mul_of_nonneg_right hbound (norm_nonneg (phiHatSchwartz u))
          linarith
  calc ∫⁻ u : ℝ, (∑' r : ℤ, if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then
          ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) ∂volume
      ≤ ∫⁻ u : ℝ, ENNReal.ofReal (15 * ((1 + |u|) * ‖phiHatSchwartz u‖)) ∂volume :=
        lintegral_mono hpt
    _ < ⊤ := by
        have hint := phiHat_weighted_integrable.const_mul (15 : ℝ)
        have hlt := hint.2
        refine lt_of_le_of_lt (lintegral_mono fun u => ?_) hlt
        change ENNReal.ofReal (15 * ((1 + |u|) * ‖phiHatSchwartz u‖)) ≤
          ‖15 * ((1 + |u|) * ‖phiHatSchwartz u‖)‖ₑ
        rw [Real.enorm_eq_ofReal (by positivity)]

private lemma tas_ofReal_integral_le {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u) :
    ENNReal.ofReal (∫ u : ℝ, f u ∂volume) ≤ ∫⁻ u : ℝ, ENNReal.ofReal (f u) ∂volume := by
  by_cases hi : Integrable f volume
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

/-- Pointwise ENNReal bound on `|annularField t ρ A y|` via `supBandField` and `wShift`. -/
lemma ofReal_annularField_two_angle_le_sup
    {Q Q' : Matrix.orthogonalGroup (Fin 2) ℝ} {t : ℝ} {j : ℕ}
    (ht : 0 < t)
    (hsin_lo : (2 : ℝ)⁻¹ ^ j / 2 ≤ sinO Q Q')
    (hsin_hi : sinO Q Q' ≤ (2 : ℝ)⁻¹ ^ j)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] (A : Mat 4 2) (y : E 2) :
    let kQ : ℤ := ⌊(rot (j := 1) Q y 1) / t⌋
    let kQ' : ℤ := ⌊(rot (j := 1) Q' y 1) / t⌋
    ENNReal.ofReal |annularField t ρ A y| ≤
      (1 + ∫⁻ u : ℝ, ENNReal.ofReal ‖phiHatSchwartz u‖ ∂volume) *
        (∑ k ∈ Finset.range (j + 7), supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A kQ) +
      ∑' r : ℤ, wShift r *
        (∑ k ∈ Finset.range (j + 5), supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (kQ' + r)) := by
  intro kQ kQ'
  let D : ℝ := (2 : ℝ)⁻¹ ^ j
  have hD0 : 0 < D := by unfold D; positivity
  have hbase := abs_annularField_two_angle_le ht hsin_lo ρ A y
  -- Helper: any `y'` with `|(rot Q y') 1 - k * t| ≤ t` is dominated by `supBandField`
  have hmem_kQ : ∀ u : ℝ,
      |(rot (j := 1) Q (y - (2 * Real.pi * u * t / D) • eQ Q)) 1 - (kQ : ℝ) * t| ≤ t := by
    intro u
    have hshift : (rot (j := 1) Q (y - (2 * Real.pi * u * t / D) • eQ Q)) 1 =
        (rot (j := 1) Q y) 1 := by
      rw [← inner_thetaQ, ← inner_thetaQ, inner_sub_right, inner_smul_right,
        real_inner_comm (eQ Q) (thetaQ Q), inner_eQ_thetaQ_self, mul_zero, sub_zero]
    rw [hshift]
    have hfl1 : (kQ : ℝ) ≤ (rot (j := 1) Q y 1) / t := Int.floor_le _
    have hfl2 : (rot (j := 1) Q y 1) / t < (kQ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (kQ : ℝ) * t ≤ rot (j := 1) Q y 1 := (le_div_iff₀ ht).mp hfl1
    have h2 : rot (j := 1) Q y 1 < ((kQ : ℝ) + 1) * t := (div_lt_iff₀ ht).mp hfl2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmem_kQ0 : |(rot (j := 1) Q y) 1 - (kQ : ℝ) * t| ≤ t := by
    simpa using hmem_kQ 0
  -- Term 1: unshifted Q sum
  have hT1 : ENNReal.ofReal (∑ k ∈ Finset.range (j + 7),
      |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y|) ≤
      ∑ k ∈ Finset.range (j + 7), supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A kQ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine Finset.sum_le_sum fun k _ => ?_
    exact le_iSup₂ (f := fun y' _ => ENNReal.ofReal |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y'|)
      y hmem_kQ0
  -- Term 2: shifted Q sum (zero shift in `thetaQ Q`)
  have hT2 : ENNReal.ofReal (∫ u : ℝ, ‖phiHatSchwartz u‖ *
      (∑ k ∈ Finset.range (j + 7),
        |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)|)) ≤
      (∫⁻ u : ℝ, ENNReal.ofReal ‖phiHatSchwartz u‖ ∂volume) *
        (∑ k ∈ Finset.range (j + 7), supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A kQ) := by
    have hnn : ∀ u : ℝ, 0 ≤ ‖phiHatSchwartz u‖ *
        (∑ k ∈ Finset.range (j + 7),
          |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)|) :=
      fun u => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc ENNReal.ofReal (∫ u : ℝ, ‖phiHatSchwartz u‖ *
            (∑ k ∈ Finset.range (j + 7),
              |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)|))
        ≤ ∫⁻ u : ℝ, ENNReal.ofReal (‖phiHatSchwartz u‖ *
            (∑ k ∈ Finset.range (j + 7),
              |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)|))
            ∂volume := tas_ofReal_integral_le hnn
      _ ≤ ∫⁻ u : ℝ, ENNReal.ofReal ‖phiHatSchwartz u‖ *
            (∑ k ∈ Finset.range (j + 7), supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A kQ) ∂volume := by
          refine lintegral_mono fun u => ?_
          rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
          refine mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _
          exact le_iSup₂ (f := fun y' _ =>
            ENNReal.ofReal |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y'|)
            (y - (2 * Real.pi * u * t / D) • eQ Q) (hmem_kQ u)
      _ = _ := lintegral_mul_const' _ _ (by
          refine ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ => ?_)
          unfold supBandField
          refine lt_of_le_of_lt (iSup₂_le fun y' _ =>
            ENNReal.ofReal_le_ofReal (transverseField_abs_le ht ρ Q A y')) ENNReal.ofReal_lt_top)
  -- Term 3: shifted Q' sum bounded via `wShift`
  have hT3 : ENNReal.ofReal (∫ u : ℝ, ‖phiHatSchwartz u‖ *
      (∑ k ∈ Finset.range (j + 5),
        |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q)|)) ≤
      ∑' r : ℤ, wShift r *
        (∑ k ∈ Finset.range (j + 5), supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (kQ' + r)) := by
    let S_r : ℤ → ℝ≥0∞ := fun r =>
      ∑ k ∈ Finset.range (j + 5), supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (kQ' + r)
    have hSr_ne_top : ∀ r : ℤ, S_r r ≠ ⊤ := fun r =>
      ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ => by
        unfold supBandField
        exact lt_of_le_of_lt (iSup₂_le fun y' _ =>
          ENNReal.ofReal_le_ofReal (transverseField_abs_le ht ρ Q' A y')) ENNReal.ofReal_lt_top)
    have hpt3 : ∀ u : ℝ,
        ENNReal.ofReal (‖phiHatSchwartz u‖ *
          (∑ k ∈ Finset.range (j + 5),
            |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q)|)) ≤
        ∑' r : ℤ, (if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) *
          S_r r := by
      intro u
      let y' : E 2 := y - (2 * Real.pi * u * t / D) • eQ Q
      let k' : ℤ := ⌊(rot (j := 1) Q' y' 1) / t⌋
      let r0 : ℤ := k' - kQ'
      have hshift' : |(rot (j := 1) Q' y') 1 - (rot (j := 1) Q' y) 1| ≤ 2 * Real.pi * |u| * t := by
        rw [← inner_thetaQ, ← inner_thetaQ, inner_sub_right, inner_smul_right,
          show inner ℝ (thetaQ Q') y - 2 * Real.pi * u * t / D * inner ℝ (thetaQ Q') (eQ Q) -
            inner ℝ (thetaQ Q') y = -(2 * Real.pi * u * t / D * inner ℝ (thetaQ Q') (eQ Q)) by ring,
          abs_neg, abs_mul]
        rw [real_inner_comm (eQ Q) (thetaQ Q')]
        change |2 * Real.pi * u * t / D| * sinO Q Q' ≤ 2 * Real.pi * |u| * t
        rw [abs_div, abs_of_pos hD0, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos ht]
        have h1 : 2 * Real.pi * |u| * t / D * sinO Q Q' ≤ 2 * Real.pi * |u| * t / D * D :=
          mul_le_mul_of_nonneg_left hsin_hi (by positivity)
        rwa [div_mul_cancel₀ _ hD0.ne'] at h1
      have hr0_le : |(r0 : ℝ)| ≤ 2 * Real.pi * |u| + 2 := by
        have h1 : (k' : ℝ) * t ≤ rot (j := 1) Q' y' 1 := (le_div_iff₀ ht).mp (Int.floor_le _)
        have h2 : rot (j := 1) Q' y' 1 < ((k' : ℝ) + 1) * t := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
        have h3 : (kQ' : ℝ) * t ≤ rot (j := 1) Q' y 1 := (le_div_iff₀ ht).mp (Int.floor_le _)
        have h4 : rot (j := 1) Q' y 1 < ((kQ' : ℝ) + 1) * t := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
        have hdiff_t : |(r0 : ℝ)| * t ≤ (2 * Real.pi * |u| + 2) * t := by
          have hr_cast : (r0 : ℝ) = (k' : ℝ) - (kQ' : ℝ) := by unfold r0; push_cast; ring
          rw [hr_cast]
          have hprod : |((k' : ℝ) - (kQ' : ℝ)) * t| = |(k' : ℝ) - (kQ' : ℝ)| * t := by
            rw [abs_mul, abs_of_pos ht]
          rw [← hprod, sub_mul]
          have htri := abs_le.mp hshift'
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact le_of_mul_le_mul_right hdiff_t ht
      have hmem' : |(rot (j := 1) Q' y') 1 - ((kQ' + r0 : ℤ) : ℝ) * t| ≤ t := by
        have hkr : kQ' + r0 = k' := by unfold r0; ring
        rw [hkr]
        have h1 : (k' : ℝ) * t ≤ rot (j := 1) Q' y' 1 := (le_div_iff₀ ht).mp (Int.floor_le _)
        have h2 : rot (j := 1) Q' y' 1 < ((k' : ℝ) + 1) * t := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc ENNReal.ofReal (‖phiHatSchwartz u‖ *
              (∑ k ∈ Finset.range (j + 5), |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A y'|))
          = ENNReal.ofReal ‖phiHatSchwartz u‖ *
              (∑ k ∈ Finset.range (j + 5),
                ENNReal.ofReal |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A y'|) := by
            rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
        _ ≤ ENNReal.ofReal ‖phiHatSchwartz u‖ * S_r r0 := by
            refine mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _
            exact le_iSup₂ (f := fun z _ =>
              ENNReal.ofReal |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A z|) y' hmem'
        _ = (if |(r0 : ℝ)| ≤ 2 * Real.pi * |u| + 2 then ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) *
              S_r r0 := by rw [if_pos hr0_le]
        _ ≤ ∑' r : ℤ, (if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) *
              S_r r := ENNReal.le_tsum (f := fun r : ℤ =>
                (if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) * S_r r) r0
    have hmeas3 : ∀ r : ℤ, Measurable (fun u : ℝ =>
        (if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) * S_r r) := by
      intro r
      exact (Measurable.ite
        (measurableSet_le measurable_const
          ((measurable_const.mul continuous_abs.measurable).add measurable_const))
        (ENNReal.measurable_ofReal.comp phiHatSchwartz.continuous.norm.measurable)
        measurable_const).mul measurable_const
    calc ENNReal.ofReal (∫ u : ℝ, ‖phiHatSchwartz u‖ *
            (∑ k ∈ Finset.range (j + 5),
              |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q)|))
        ≤ ∫⁻ u : ℝ, ENNReal.ofReal (‖phiHatSchwartz u‖ *
            (∑ k ∈ Finset.range (j + 5),
              |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q)|))
            ∂volume := tas_ofReal_integral_le (fun u =>
              mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      _ ≤ ∫⁻ u : ℝ, ∑' r : ℤ, (if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then
            ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) * S_r r ∂volume := lintegral_mono hpt3
      _ = ∑' r : ℤ, ∫⁻ u : ℝ, (if |(r : ℝ)| ≤ 2 * Real.pi * |u| + 2 then
            ENNReal.ofReal ‖phiHatSchwartz u‖ else 0) * S_r r ∂volume :=
          lintegral_tsum fun r => (hmeas3 r).aemeasurable
      _ = ∑' r : ℤ, wShift r * S_r r := by
          refine tsum_congr fun r => lintegral_mul_const' _ _ (hSr_ne_top r)
  -- Combine all 3 terms
  calc ENNReal.ofReal |annularField t ρ A y|
      ≤ ENNReal.ofReal
          ((∑ k ∈ Finset.range (j + 7), |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y|) +
           (∫ u : ℝ, ‖phiHatSchwartz u‖ *
             (∑ k ∈ Finset.range (j + 7),
               |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)|)) +
           (∫ u : ℝ, ‖phiHatSchwartz u‖ *
             (∑ k ∈ Finset.range (j + 5),
               |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q)|))) :=
        ENNReal.ofReal_le_ofReal hbase
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (j + 7), |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y|) +
        ENNReal.ofReal (∫ u : ℝ, ‖phiHatSchwartz u‖ *
          (∑ k ∈ Finset.range (j + 7),
            |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)|)) +
        ENNReal.ofReal (∫ u : ℝ, ‖phiHatSchwartz u‖ *
          (∑ k ∈ Finset.range (j + 5),
            |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (y - (2 * Real.pi * u * t / D) • eQ Q)|)) := by
        rw [ENNReal.ofReal_add (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
            (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
          ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
    _ ≤ _ := by
        have h12 : ENNReal.ofReal (∑ k ∈ Finset.range (j + 7), |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A y|) +
            ENNReal.ofReal (∫ u : ℝ, ‖phiHatSchwartz u‖ *
              (∑ k ∈ Finset.range (j + 7),
                |transverseField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (y - (2 * Real.pi * u * t / D) • eQ Q)|)) ≤
            (1 + ∫⁻ u : ℝ, ENNReal.ofReal ‖phiHatSchwartz u‖ ∂volume) *
              (∑ k ∈ Finset.range (j + 7), supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A kQ) := by
          rw [add_mul, one_mul]
          exact add_le_add hT1 hT2
        exact add_le_add h12 hT3

/-! ### Section 4b: Measurability, Haar averaging, list construction, and main reduction -/

open scoped Classical in
/-- Exact signature of `kakang_transverse_source` expected from `TransverseSource.lean`. -/
def HasTransverseSource (R b K s C_list C_dom : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
      ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
      Frost ρ s K → (ρ univ).toReal ≤ K →
      ∀ (t σ_exp L_list H b_band : ℝ),
        0 < t → t < 1 / 2 → 0 ≤ σ_exp →
        0 < L_list → L_list ≤ 1 →
        0 < H → H ≤ 1 →
        0 < b_band → b_band ≤ 2 →
        ∀ (S : Set (Mat 4 2)) (p : ℝ)
          (Qual : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ))
          (Listed : Matrix.orthogonalGroup (Fin 2) ℝ → Mat 4 1 → Set ℤ),
          MeasurableSet S → S ⊆ box 4 2 b →
          0 < p → p ≤ 1 →
          ENNReal.ofReal p * volume S ≤ ENNReal.ofReal ((ρ univ).toReal * t ^ σ_exp) →
          MeasurableSet {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ | u.2 ∈ Qual u.1} →
          (∀ A ∈ S, haarO 2 (Qual A) ≤ ENNReal.ofReal H) →
          (∀ k : ℤ, MeasurableSet {u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 | k ∈ Listed u.1 u.2}) →
          (∀ Q w, (Listed Q w).Finite) →
          (∀ Q w, ((Listed Q w).ncard : ℝ) ≤ C_list * L_list⁻¹) →
          (∀ (G : Matrix.orthogonalGroup (Fin 2) ℝ → Mat 4 1 → ℝ≥0∞),
            Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 => G u.1 u.2) →
            ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), ((Listed Q w).ncard : ℝ≥0∞) * G Q w ∂volume ∂haarO 2 ≤
              ENNReal.ofReal (C_dom * L_list⁻¹) *
                ∫⁻ A in S, ENNReal.ofReal p * ∫⁻ Q in Qual A, G Q (tasTailRow Q A) ∂haarO 2 ∂volume) →
          let Q_star := 2.98 + 2.77 * (s - 2)
          ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), ∫⁻ B in {B : E 4 | ∀ i, |B i| ≤ 2 * b},
            ∑' k : ℤ, (if k ∈ Listed Q w then
              ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
                ENNReal.ofReal (transverseField b_band t ρ Q (tasBackMat41 Q w B) y ^ 2)
            else 0) ∂volume ∂volume ∂haarO 2 ≤
          ENNReal.ofReal (C * b_band ^ (2 - s) * t ^ (s - 3) * L_list⁻¹ * H * (ρ univ).toReal *
            (t ^ σ_exp) ^ (0.444 : ℝ) * b_band ^ (1 - (s - 1) / Q_star) * H ^ (-(1 / Q_star)))

/-- Fiber matrix matching `CenteredScalar.lean`. -/
def tasFiberMatrix (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (B : E 4) : Mat 4 2 :=
  tasBackMat41 Q (tasTailRow Q A) B

/-- Graph window matching `CenteredScalar.lean`. -/
def tasGraphWindow (z : Mat 4 2 → E 2) (S : Set (Mat 4 2))
    (p r : ℝ) (A : Mat 4 2) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal p * volume {B : E 4 | tasFiberMatrix Q A B ∈ S ∧
    ‖tailE (j := 1) (rot (j := 1) Q (z A - z (tasFiberMatrix Q A B)))‖ ≤ r}

/-- Graph pairing matching `CenteredScalar.lean`. -/
def tasGraphPairing (ρ : Measure (Z 4 2)) (t p : ℝ)
    (z : Mat 4 2 → E 2) (T : Set (Mat 4 2)) : ℝ≥0∞ :=
  ENNReal.ofReal p * ∫⁻ A in T, ENNReal.ofReal |annularField t ρ A (z A)| ∂volume

/-- Graph band power matching `CenteredScalar.lean`. -/
def tasGraphBandPower (s σ δ β : ℝ) : ℝ :=
  (2 - s) * β + (s - 3 - (0.5 + 0.222 * σ - δ)) + δ +
    0.444 * σ + (1 - (s - 1) / (2.98 + 2.77 * (s - 2))) * β -
    (1 / (2.98 + 2.77 * (s - 2))) * δ - δ

private lemma tas_haar_prob : IsProbabilityMeasure (haarO 2) := by
  constructor
  unfold haarO
  rw [← TopologicalSpace.PositiveCompacts.coe_top (α := Matrix.orthogonalGroup (Fin 2) ℝ)]
  exact Measure.haarMeasure_self

private lemma tas_rotMat_inv_cancel (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) :
    rotMat (j := 1) Q (rotMat (j := 1) Q⁻¹ A) = A := by
  unfold rotMat
  rw [← Matrix.mul_assoc]
  have h1 : (Q : Matrix (Fin 2) (Fin 2) ℝ) *
      ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel Q)
  rw [h1, Matrix.one_mul]

private lemma tas_rotMat_cancel_inv (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) :
    rotMat (j := 1) Q⁻¹ (rotMat (j := 1) Q A) = A := by
  simpa using tas_rotMat_inv_cancel Q⁻¹ A

private lemma tas_tailRow_backMat41 (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B : E 4) :
    tasTailRow Q (tasBackMat41 Q w B) = w := by
  unfold tasTailRow tasBackMat41
  rw [tas_rotMat_inv_cancel]
  ext i j
  change stack B w i.succ j = w i j
  fin_cases i
  rfl

private lemma tas_fiberMatrix_backMat41 (Q : Matrix.orthogonalGroup (Fin 2) ℝ)
    (w : Mat 4 1) (B B' : E 4) :
    tasFiberMatrix Q (tasBackMat41 Q w B) B' = tasBackMat41 Q w B' := by
  unfold tasFiberMatrix
  rw [tas_tailRow_backMat41]

private lemma tas_rotMat_mem_box {b : ℝ} (Q : Matrix.orthogonalGroup (Fin 2) ℝ)
    {A : Mat 4 2} (hA : A ∈ box 4 2 b) : rotMat (j := 1) Q A ∈ box 4 2 (2 * b) := by
  intro i l
  have hq : ∀ k : Fin 2, |(Q : Matrix (Fin 2) (Fin 2) ℝ) i k| ≤ 1 := by
    intro k
    have hmul := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp Q.2) i) i
    have hsum : ∑ m : Fin 2, ((Q : Matrix (Fin 2) (Fin 2) ℝ) i m) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hmul
    have hle : ((Q : Matrix (Fin 2) (Fin 2) ℝ) i k) ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun m => ((Q : Matrix (Fin 2) (Fin 2) ℝ) i m) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  change |∑ k : Fin 2, (Q : Matrix (Fin 2) (Fin 2) ℝ) i k * A k l| ≤ 2 * b
  rw [Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h0 := mul_le_mul (hq 0) (hA 0 l) (abs_nonneg _) zero_le_one
  have h1 := mul_le_mul (hq 1) (hA 1 l) (abs_nonneg _) zero_le_one
  linarith

private lemma tas_backMat41_box_coords {b : ℝ} (Q : Matrix.orthogonalGroup (Fin 2) ℝ)
    {w : Mat 4 1} {B : E 4} (hA : tasBackMat41 Q w B ∈ box 4 2 b) :
    w ∈ box 4 1 (2 * b) ∧ (∀ i : Fin 4, |B i| ≤ 2 * b) := by
  have hst : stack B w ∈ box 4 2 (2 * b) := by
    have h := tas_rotMat_mem_box Q hA
    unfold tasBackMat41 at h
    rwa [tas_rotMat_inv_cancel] at h
  refine ⟨fun i l => ?_, fun l => ?_⟩
  · have h := hst i.succ l
    fin_cases i
    exact h
  · exact hst 0 l

private lemma tas_measurePreserving_backMat41 (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    MeasurePreserving (fun p : E 4 × Mat 4 1 => tasBackMat41 Q p.2 p.1)
      ((volume : Measure (E 4)).prod (volume : Measure (Mat 4 1)))
      (volume : Measure (Mat 4 2)) := by
  let rotEquiv : (Fin 2 → Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → Fin 4 → ℝ) :=
    { toFun := fun A => rotMat (j := 1) Q⁻¹ (Matrix.of A)
      invFun := fun A => rotMat (j := 1) Q (Matrix.of A)
      map_add' := fun A B => Matrix.mul_add _ (Matrix.of A) (Matrix.of B)
      map_smul' := fun c A => Matrix.mul_smul _ c (Matrix.of A)
      left_inv := fun A => tas_rotMat_inv_cancel Q (Matrix.of A)
      right_inv := fun A => tas_rotMat_cancel_inv Q (Matrix.of A) }
  have hrot : MeasurePreserving (fun A : Mat 4 2 => rotMat (j := 1) Q⁻¹ A) volume volume := by
    let L : (Fin 2 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → Fin 4 → ℝ) := rotEquiv.toLinearMap
    have hdet : LinearMap.det L ≠ 0 := (LinearEquiv.isUnit_det' rotEquiv).ne_zero
    let U : Set (Fin 2 → Fin 4 → ℝ) := {A | ∑ l : Fin 4, ∑ i : Fin 2, A i l ^ 2 < 1}
    have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hU0 : (volume : Measure (Fin 2 → Fin 4 → ℝ)) U ≠ 0 :=
      (hUo.measure_pos volume ⟨0, by simp [U]⟩).ne'
    have hUt : (volume : Measure (Fin 2 → Fin 4 → ℝ)) U ≠ ⊤ := by
      have hsub : U ⊆ Metric.closedBall 0 1 := by
        intro A hA
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro l
        have h1 : A i l ^ 2 ≤ ∑ i : Fin 2, A i l ^ 2 :=
          Finset.single_le_sum (f := fun i => A i l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have h2 : ∑ i : Fin 2, A i l ^ 2 ≤ ∑ l : Fin 4, ∑ i : Fin 2, A i l ^ 2 :=
          Finset.single_le_sum (f := fun l => ∑ i : Fin 2, A i l ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l)
        rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
        have hA' : ∑ l : Fin 4, ∑ i : Fin 2, A i l ^ 2 < 1 := hA
        linarith
      exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
    have hpre : L ⁻¹' U = U := by
      ext A
      have hsum : ∑ l : Fin 4, ∑ i : Fin 2, (L A) i l ^ 2 =
          ∑ l : Fin 4, ∑ i : Fin 2, A i l ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 := congrArg (fun x : ℝ => x ^ 2)
          (tas_norm_rot Q⁻¹ (WithLp.toLp 2 fun i => A i l))
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h1
        rw [← h1]
        rfl
      change ∑ l : Fin 4, ∑ i : Fin 2, (L A) i l ^ 2 < 1 ↔
        ∑ l : Fin 4, ∑ i : Fin 2, A i l ^ 2 < 1
      rw [hsum]
    have hone : ENNReal.ofReal |(LinearMap.det L)⁻¹| = 1 := by
      have h1 := Measure.addHaar_preimage_linearMap
        (volume : Measure (Fin 2 → Fin 4 → ℝ)) hdet U
      rw [hpre] at h1
      exact (ENNReal.mul_left_inj hU0 hUt).mp (h1.symm.trans (one_mul _).symm)
    have hmeas : Measurable (fun A : Mat 4 2 => rotMat (j := 1) Q⁻¹ A) :=
      rotEquiv.toLinearMap.continuous_of_finiteDimensional.measurable
    refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hmeas hs]
    have h1 := Measure.addHaar_preimage_linearMap
      (volume : Measure (Fin 2 → Fin 4 → ℝ)) hdet s
    rw [hone, one_mul] at h1
    exact h1
  have hstack : MeasurePreserving (fun p : E 4 × Mat 4 1 => stack p.1 p.2)
      ((volume : Measure (E 4)).prod (volume : Measure (Mat 4 1)))
      (volume : Measure (Mat 4 2)) := by
    have h1 : MeasurePreserving (Prod.map (WithLp.ofLp : E 4 → Fin 4 → ℝ) (id : Mat 4 1 → Mat 4 1))
        ((volume : Measure (E 4)).prod (volume : Measure (Mat 4 1)))
        ((volume : Measure (Fin 4 → ℝ)).prod (volume : Measure (Mat 4 1))) :=
      (PiLp.volume_preserving_ofLp (Fin 4)).prod (MeasurePreserving.id _)
    have h2 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Fin 4 → ℝ) 0).symm
        ((volume : Measure (Fin 4 → ℝ)).prod (volume : Measure (Mat 4 1)))
        (volume : Measure (Mat 4 2)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => Fin 4 → ℝ) 0).symm
    have h5 : (fun p : E 4 × Mat 4 1 => stack p.1 p.2) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Fin 4 → ℝ) 0).symm ∘
          Prod.map (WithLp.ofLp : E 4 → Fin 4 → ℝ) (id : Mat 4 1 → Mat 4 1) := by
      funext p i l
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, stack, Prod.map]
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, stack, Prod.map]
    rw [h5]
    exact h2.comp h1
  exact hrot.comp hstack

private lemma tas_ennreal_cs {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * (∫⁻ x, g x ^ 2 ∂μ) := by
  set A := ∫⁻ x, f x ^ 2 ∂μ
  set B := ∫⁻ x, g x ^ 2 ∂μ
  by_cases hA0 : A = 0
  · have hfz : ∀ᵐ x ∂μ, f x = 0 := by
      have := (lintegral_eq_zero_iff (hf.pow_const 2)).mp hA0
      filter_upwards [this] with x hx
      simpa using hx
    have hz : ∫⁻ x, f x * g x ∂μ = 0 := by
      refine (lintegral_eq_zero_iff (hf.mul hg)).mpr ?_
      filter_upwards [hfz] with x hx; simp [hx]
    simp [hz]
  by_cases hB0 : B = 0
  · have hgz : ∀ᵐ x ∂μ, g x = 0 := by
      have := (lintegral_eq_zero_iff (hg.pow_const 2)).mp hB0
      filter_upwards [this] with x hx
      simpa using hx
    have hz : ∫⁻ x, f x * g x ∂μ = 0 := by
      refine (lintegral_eq_zero_iff (hf.mul hg)).mpr ?_
      filter_upwards [hgz] with x hx; simp [hx]
    simp [hz]
  by_cases hAt : A = ⊤
  · rw [hAt, ENNReal.top_mul hB0]; exact le_top
  by_cases hBt : B = ⊤
  · rw [hBt, ENNReal.mul_top hA0]; exact le_top
  have hApos : 0 < A.toReal := ENNReal.toReal_pos hA0 hAt
  have hBpos : 0 < B.toReal := ENNReal.toReal_pos hB0 hBt
  let c : ℝ := Real.sqrt (B.toReal / A.toReal)
  have hc : 0 < c := by unfold c; positivity
  have h2 : (2 : ℝ≥0∞) * ∫⁻ x, f x * g x ∂μ ≤
      ENNReal.ofReal c * A + ENNReal.ofReal c⁻¹ * B := by
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left ((hf.pow_const 2).const_mul _)]
    refine lintegral_mono fun x => ?_
    by_cases hfx : f x = ⊤
    · rw [hfx, ENNReal.top_pow (by norm_num : 2 ≠ 0),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne', top_add]; exact le_top
    by_cases hgx : g x = ⊤
    · rw [hgx, ENNReal.top_pow (by norm_num : 2 ≠ 0),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne', add_top]; exact le_top
    rw [← ENNReal.ofReal_toReal hfx, ← ENNReal.ofReal_toReal hgx,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq := sq_nonneg (Real.sqrt c * (f x).toReal - Real.sqrt c⁻¹ * (g x).toReal)
    have h1 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have h2' : Real.sqrt c⁻¹ ^ 2 = c⁻¹ := Real.sq_sqrt (inv_pos.mpr hc).le
    have h3 : Real.sqrt c * Real.sqrt c⁻¹ = 1 := by
      rw [← Real.sqrt_mul hc.le, mul_inv_cancel₀ hc.ne', Real.sqrt_one]
    have hexp : (Real.sqrt c * (f x).toReal - Real.sqrt c⁻¹ * (g x).toReal) ^ 2 =
        Real.sqrt c ^ 2 * (f x).toReal ^ 2 -
          2 * ((Real.sqrt c * Real.sqrt c⁻¹) * ((f x).toReal * (g x).toReal)) +
        Real.sqrt c⁻¹ ^ 2 * (g x).toReal ^ 2 := by ring
    rw [h1, h2', h3, one_mul] at hexp
    linarith
  have hRHS : ENNReal.ofReal c * A + ENNReal.ofReal c⁻¹ * B =
      (2 : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal)) := by
    have h1 : c * A.toReal = Real.sqrt (A.toReal * B.toReal) := by
      unfold c
      rw [Real.sqrt_div hBpos.le, div_mul_eq_mul_div,
        show Real.sqrt B.toReal * A.toReal = Real.sqrt B.toReal * (Real.sqrt A.toReal * Real.sqrt A.toReal) by
          rw [Real.mul_self_sqrt hApos.le],
        mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hApos).ne',
        ← Real.sqrt_mul hBpos.le, mul_comm]
    have h2' : c⁻¹ * B.toReal = Real.sqrt (A.toReal * B.toReal) := by
      unfold c
      rw [← Real.sqrt_inv, inv_div, Real.sqrt_div hApos.le, div_mul_eq_mul_div,
        show Real.sqrt A.toReal * B.toReal = Real.sqrt A.toReal * (Real.sqrt B.toReal * Real.sqrt B.toReal) by
          rw [Real.mul_self_sqrt hBpos.le],
        mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hBpos).ne',
        ← Real.sqrt_mul hApos.le]
    conv_lhs => rw [← ENNReal.ofReal_toReal hAt, ← ENNReal.ofReal_toReal hBt]
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    linarith
  rw [hRHS] at h2
  have hI : ∫⁻ x, f x * g x ∂μ ≤ ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal)) :=
    (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp h2
  calc (∫⁻ x, f x * g x ∂μ) ^ 2
      ≤ ENNReal.ofReal (Real.sqrt (A.toReal * B.toReal)) ^ 2 := pow_le_pow_left hI 2
    _ = ENNReal.ofReal (A.toReal * B.toReal) := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    _ = A * B := by
        rw [ENNReal.ofReal_mul hApos.le, ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal hBt]

/-- Countable rational grid for the strip `|(rot Q y) 1 - k * t| ≤ t`. -/
private def stripGrid (t : ℝ) (k : ℤ) (q : ℚ × ℚ) : E 2 :=
  WithLp.toLp 2 ![(q.1 : ℝ), ((k : ℝ) + max (-1 : ℝ) (min 1 (q.2 : ℝ))) * t]

private lemma supBandField_eq_countable {b_band t : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (k : ℤ) :
    supBandField b_band t ρ Q A k =
      ⨆ q : ℚ × ℚ, ENNReal.ofReal |transverseField b_band t ρ Q A (rot (j := 1) Q⁻¹ (stripGrid t k q))| := by
  unfold supBandField
  apply le_antisymm
  · refine iSup₂_le fun y hy => ?_
    -- `y ↦ transverseField b_band t ρ Q A y` is continuous
    have hcont : Continuous (fun y' : E 2 => transverseField b_band t ρ Q A y') := by
      unfold transverseField
      refine continuous_const.mul ?_
      have hdom : Integrable ((Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)).indicator
          (fun _ => (ρ.map (PA A)).real univ)) volume := by
        rw [integrable_indicator_iff measurableSet_closedBall]
        have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E 2) (Real.sqrt 2 / t))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
        exact integrable_const _
      refine continuous_of_dominated (bound :=
          (Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)).indicator
            (fun _ => (ρ.map (PA A)).real univ)) ?_ ?_ hdom ?_
      · intro y'
        simpa using (band_wave_integrable ht ρ Q A y' (fun _ => 1) continuous_const).aestronglyMeasurable
      · intro y'
        refine ae_of_all _ fun ξ => ?_
        by_cases hξ : ξ ∈ Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)
        · rw [Set.indicator_of_mem hξ, Real.norm_eq_abs, abs_mul]
          have hb1 := bandSymbol_abs_le_one b_band t Q ξ
          have hw1 : |(charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re| ≤
              (ρ.map (PA A)).real univ := by
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, norm_exp_neg_inner_I, mul_one]
            exact norm_charFun_le_real_univ _ _
          nlinarith [abs_nonneg (bandSymbol b_band t Q ξ),
            abs_nonneg (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)).re]
        · rw [Set.indicator_of_notMem hξ, bandSymbol_eq_zero_outside ht Q hξ]; simp
      · refine ae_of_all _ fun ξ => ?_
        exact continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
          (Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg).mul
              continuous_const))))
    -- Approximate `rot Q y` by `stripGrid t k q`
    refine le_of_forall_pos_le_add fun ε hε => ?_
    -- Show every real threshold below `|transverseField ... y|` is achieved on `ℚ × ℚ`
    by_contra hgt
    push Not at hgt
    have hS_ne_top : (⨆ q : ℚ × ℚ, ENNReal.ofReal
        |transverseField b_band t ρ Q A (rot (j := 1) Q⁻¹ (stripGrid t k q))|) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (iSup_le fun q =>
        ENNReal.ofReal_le_ofReal (transverseField_abs_le ht ρ Q A _)) ENNReal.ofReal_lt_top)
    let M : ℝ := (⨆ q : ℚ × ℚ, ENNReal.ofReal
      |transverseField b_band t ρ Q A (rot (j := 1) Q⁻¹ (stripGrid t k q))|).toReal
    have hM_lt : M < |transverseField b_band t ρ Q A y| := by
      have h1 : (⨆ q : ℚ × ℚ, ENNReal.ofReal
          |transverseField b_band t ρ Q A (rot (j := 1) Q⁻¹ (stripGrid t k q))|) <
          ENNReal.ofReal |transverseField b_band t ρ Q A y| :=
        lt_of_le_of_lt le_self_add hgt
      have h2 := (ENNReal.toReal_lt_toReal hS_ne_top ENNReal.ofReal_ne_top).mpr h1
      rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
    have hcont_abs : ContinuousAt (fun y' : E 2 => |transverseField b_band t ρ Q A y'|) y :=
      hcont.abs.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_abs
      (|transverseField b_band t ρ Q A y| - M) (by linarith)
    let u0 : ℝ := rot (j := 1) Q y 0
    let u1 : ℝ := (rot (j := 1) Q y 1 - (k : ℝ) * t) / t
    have hu1 : |u1| ≤ 1 := by
      unfold u1
      rw [abs_div, abs_of_pos ht, div_le_one ht]
      exact hy
    obtain ⟨q1, hq1⟩ := Rat.denseRange_cast.exists_dist_lt u0 (show 0 < δ / 2 by positivity)
    obtain ⟨q2, hq2⟩ := Rat.denseRange_cast.exists_dist_lt u1 (show 0 < δ / (2 * t) by positivity)
    let yq : E 2 := rot (j := 1) Q⁻¹ (stripGrid t k (q1, q2))
    have hdist : dist yq y < δ := by
      have hrot_dist : dist yq y = ‖stripGrid t k (q1, q2) - rot (j := 1) Q y‖ := by
        have hsub : rot (j := 1) Q (yq - y) = rot (j := 1) Q yq - rot (j := 1) Q y :=
          (orthIso Q).map_sub yq y
        rw [dist_eq_norm, ← tas_norm_rot Q (yq - y), hsub]
        unfold yq
        rw [tas_rot_inv_cancel]
      rw [hrot_dist, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hd0 : ‖(stripGrid t k (q1, q2) - rot (j := 1) Q y) 0‖ < δ / 2 := by
        change |(q1 : ℝ) - u0| < δ / 2
        rw [abs_sub_comm]
        simpa [Real.dist_eq] using hq1
      have hd1 : ‖(stripGrid t k (q1, q2) - rot (j := 1) Q y) 1‖ < δ / 2 := by
        change |((k : ℝ) + max (-1 : ℝ) (min 1 (q2 : ℝ))) * t - rot (j := 1) Q y 1| < δ / 2
        have hclamp : |max (-1 : ℝ) (min 1 (q2 : ℝ)) - u1| ≤ |(q2 : ℝ) - u1| := by
          have hu := abs_le.mp hu1
          by_cases h1 : (q2 : ℝ) ≤ -1
          · rw [min_eq_right (by linarith), max_eq_left h1]
            exact abs_le.mpr ⟨by linarith [abs_le.mp (le_refl |(q2 : ℝ) - u1|)],
              by linarith [neg_abs_le ((q2 : ℝ) - u1), le_abs_self ((q2 : ℝ) - u1)]⟩
          · push Not at h1
            by_cases h2 : (q2 : ℝ) ≤ 1
            · rw [min_eq_right h2, max_eq_right h1.le]
            · push Not at h2
              rw [min_eq_left h2.le, max_eq_right (by norm_num)]
              exact abs_le.mpr ⟨by linarith [neg_abs_le ((q2 : ℝ) - u1), le_abs_self ((q2 : ℝ) - u1)],
                by linarith [neg_abs_le ((q2 : ℝ) - u1), le_abs_self ((q2 : ℝ) - u1)]⟩
        have hEq : ((k : ℝ) + max (-1 : ℝ) (min 1 (q2 : ℝ))) * t - rot (j := 1) Q y 1 =
            (max (-1 : ℝ) (min 1 (q2 : ℝ)) - u1) * t := by
          unfold u1; field_simp; ring
        rw [hEq, abs_mul, abs_of_pos ht]
        have hq2' : |(q2 : ℝ) - u1| < δ / (2 * t) := by
          rw [abs_sub_comm]; simpa [Real.dist_eq] using hq2
        have hlt : |(q2 : ℝ) - u1| * t < δ / 2 := by
          calc |(q2 : ℝ) - u1| * t < (δ / (2 * t)) * t := mul_lt_mul_of_pos_right hq2' ht
            _ = δ / 2 := by field_simp
        exact (mul_le_mul_of_nonneg_right hclamp ht.le).trans_lt hlt
      have hsq : ‖(stripGrid t k (q1, q2) - rot (j := 1) Q y) 0‖ ^ 2 +
          ‖(stripGrid t k (q1, q2) - rot (j := 1) Q y) 1‖ ^ 2 < δ ^ 2 := by
        nlinarith [norm_nonneg ((stripGrid t k (q1, q2) - rot (j := 1) Q y) 0),
          norm_nonneg ((stripGrid t k (q1, q2) - rot (j := 1) Q y) 1)]
      exact (Real.sqrt_lt' hδ).mpr hsq
    have hval := hball hdist
    rw [Real.dist_eq] at hval
    have hM_ge : |transverseField b_band t ρ Q A yq| ≤ M := by
      have hle : ENNReal.ofReal |transverseField b_band t ρ Q A yq| ≤
          ⨆ q : ℚ × ℚ, ENNReal.ofReal |transverseField b_band t ρ Q A (rot (j := 1) Q⁻¹ (stripGrid t k q))| :=
        le_iSup (fun q : ℚ × ℚ =>
          ENNReal.ofReal |transverseField b_band t ρ Q A (rot (j := 1) Q⁻¹ (stripGrid t k q))|) (q1, q2)
      have h2 := ENNReal.toReal_mono hS_ne_top hle
      rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
    linarith [abs_lt.mp hval]
  · refine iSup_le fun q => ?_
    refine le_iSup₂ (f := fun y' _ => ENNReal.ofReal |transverseField b_band t ρ Q A y'|)
      (rot (j := 1) Q⁻¹ (stripGrid t k q)) ?_
    change |(rot (j := 1) Q (rot (j := 1) Q⁻¹ (stripGrid t k q))) 1 - (k : ℝ) * t| ≤ t
    rw [tas_rot_inv_cancel]
    change |((k : ℝ) + max (-1 : ℝ) (min 1 (q.2 : ℝ))) * t - (k : ℝ) * t| ≤ t
    rw [show ((k : ℝ) + max (-1 : ℝ) (min 1 (q.2 : ℝ))) * t - (k : ℝ) * t =
      max (-1 : ℝ) (min 1 (q.2 : ℝ)) * t by ring, abs_mul, abs_of_pos ht]
    have hm : |max (-1 : ℝ) (min 1 (q.2 : ℝ))| ≤ 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    nlinarith

private lemma supBandField_measurable {b_band t : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] (k : ℤ) :
    Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2 =>
      supBandField b_band t ρ u.1 u.2 k) := by
  have heq : (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2 =>
      supBandField b_band t ρ u.1 u.2 k) =
      fun u => ⨆ q : ℚ × ℚ, ENNReal.ofReal
        |transverseField b_band t ρ u.1 u.2 (rot (j := 1) u.1⁻¹ (stripGrid t k q))| := by
    funext u; exact supBandField_eq_countable ht ρ u.1 u.2 k
  rw [heq]
  refine Measurable.iSup fun q => ?_
  refine ENNReal.measurable_ofReal.comp (Measurable.abs ?_)
  unfold transverseField
  refine measurable_const.mul ?_
  -- Integrand is jointly continuous in `((Q, A), ξ)`
  have hQ_cont : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
      (p.1.1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
  have hQinv_cont : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
      ((p.1.1⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) :=
    (continuous_subtypeVal.comp continuous_inv).comp (continuous_fst.comp continuous_fst)
  have hrot_xi0 : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
      rot (j := 1) p.1.1 p.2 0) := by
    change Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
      ∑ j : Fin 2, (p.1.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j * p.2 j)
    simp only [Fin.sum_univ_two]
    exact (((continuous_apply 0).comp ((continuous_apply 0).comp hQ_cont)).mul
      ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).add
      (((continuous_apply 1).comp ((continuous_apply 0).comp hQ_cont)).mul
      ((PiLp.continuous_apply 2 _ 1).comp continuous_snd))
  have hband_c : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
      bandSymbol b_band t p.1.1 p.2) := by
    unfold bandSymbol psiDyadic cutoff chiBand bump1D
    have hc1 : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
        Real.smoothTransition (2 - ‖t • p.2‖ ^ 2)) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    have hc2 : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
        Real.smoothTransition (2 - ‖(2 : ℝ) • (t • p.2)‖ ^ 2)) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    have hc3 : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
        Real.smoothTransition (2 - (t * rot (j := 1) p.1.1 p.2 0 / b_band) ^ 2)) :=
      Real.smoothTransition.continuous.comp
        (continuous_const.sub (((continuous_const.mul hrot_xi0).div_const b_band).pow 2))
    have hc4 : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
        Real.smoothTransition (2 - (2 * (t * rot (j := 1) p.1.1 p.2 0 / b_band)) ^ 2)) :=
      Real.smoothTransition.continuous.comp
        (continuous_const.sub
          ((continuous_const.mul ((continuous_const.mul hrot_xi0).div_const b_band)).pow 2))
    exact (hc1.sub hc2).mul (hc3.sub hc4)
  have hPA_c : Continuous (fun r : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2) × Z 4 2 =>
      PA r.1.1.2 r.2) := by
    change Continuous (fun r : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × (E 2)) × Z 4 2 =>
      r.2.2 - (WithLp.toLp 2 (fun i : Fin 2 =>
        ∑ j : Fin 4, (r.1.1.2 : Fin 2 → Fin 4 → ℝ) i j * r.2.1 j) : E 2))
    refine continuous_snd.snd.sub ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    simp only [Fin.sum_univ_four]
    have hcA : ∀ j : Fin 4, Continuous (fun r : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2) × Z 4 2 =>
        (r.1.1.2 : Fin 2 → Fin 4 → ℝ) i j * r.2.1 j) := fun j =>
      ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_snd.comp (continuous_fst.comp continuous_fst)))).mul
        ((PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd))
    exact (((hcA 0).add (hcA 1)).add (hcA 2)).add (hcA 3)
  have hchar_m : Measurable (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
      charFun (ρ.map (PA p.1.2)) p.2) := by
    have he : (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
        charFun (ρ.map (PA p.1.2)) p.2) =
        fun p => ∫ x, Complex.exp ((inner ℝ (PA p.1.2 x) p.2 : ℝ) * Complex.I) ∂ρ := by
      funext p; unfold charFun
      exact integral_map
        (continuous_snd.sub ((Matrix.toEuclideanLin p.1.2).continuous_of_finiteDimensional.comp
          continuous_fst)).measurable.aemeasurable
        (show Continuous (fun x : E 2 =>
          Complex.exp ((inner ℝ x p.2 : ℝ) * Complex.I)) by fun_prop).aestronglyMeasurable
    rw [he]
    have hc : Continuous (fun r : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2) × Z 4 2 =>
        Complex.exp ((inner ℝ (PA r.1.1.2 r.2) r.1.2 : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hPA_c.inner (continuous_snd.comp continuous_fst))).mul
          continuous_const)
    exact hc.stronglyMeasurable.integral_prod_right.measurable
  have hrot_inv_v : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
      rot (j := 1) p.1.1⁻¹ (stripGrid t k q)) := by
    change Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
      (WithLp.toLp 2 (fun i : Fin 2 =>
        ∑ j : Fin 2, ((p.1.1⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j *
          stripGrid t k q j) : E 2))
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    simp only [Fin.sum_univ_two]
    exact (((continuous_apply 0).comp ((continuous_apply i).comp hQinv_cont)).mul continuous_const).add
      (((continuous_apply 1).comp ((continuous_apply i).comp hQinv_cont)).mul continuous_const)
  have hphase_c : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
      Complex.exp (-(inner ℝ (rot (j := 1) p.1.1⁻¹ (stripGrid t k q)) p.2 : ℝ) * Complex.I)) :=
    Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (hrot_inv_v.inner continuous_snd)).neg).mul continuous_const)
  have htot : Measurable (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2) × E 2 =>
      bandSymbol b_band t p.1.1 p.2 *
        (charFun (ρ.map (PA p.1.2)) p.2 *
          Complex.exp (-(inner ℝ (rot (j := 1) p.1.1⁻¹ (stripGrid t k q)) p.2 : ℝ) * Complex.I)).re) :=
    hband_c.measurable.mul (Complex.continuous_re.measurable.comp (hchar_m.mul hphase_c.measurable))
  exact htot.stronglyMeasurable.integral_prod_right.measurable

private lemma haarO_small_sinO :
    ∃ C_cap : ℝ, 0 < C_cap ∧
      ∀ (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (r : ℝ), 0 < r →
        haarO 2 {Q' | sinO Q Q' ≤ r} ≤ ENNReal.ofReal (C_cap * r) := by
  obtain ⟨C_cap, hCcap, hcap⟩ := KPlane.haar_cap 1
  refine ⟨C_cap, hCcap, fun Q r hr => ?_⟩
  have heq : {Q' : Matrix.orthogonalGroup (Fin 2) ℝ | sinO Q Q' ≤ r} =
      {Q' : Matrix.orthogonalGroup (Fin 2) ℝ | ‖tailE (j := 1) (rot (j := 1) Q' (eQ Q))‖ ≤ r} := by
    ext Q'; simp [sinO_eq_tailE_norm]
  rw [heq]
  simpa using hcap (eQ Q) (norm_eQ Q) r

private lemma tas_orth_entry_meas (i j : Fin 2) :
    Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      (Q : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtypeVal)

private lemma tas_orth_inv_entry_meas (i j : Fin 2) :
    Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
  have h : (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j) =
      fun (Q : Matrix.orthogonalGroup (Fin 2) ℝ) => (Q : Matrix (Fin 2) (Fin 2) ℝ) j i := by
    funext Q; rfl
  rw [h]
  exact tas_orth_entry_meas j i

private lemma tas_mat_entry_meas (i : Fin 2) (j : Fin 4) :
    Measurable (fun A : Mat 4 2 => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma tas_backMat41_meas3 {X : Type*} [MeasurableSpace X]
    {fQ : X → Matrix.orthogonalGroup (Fin 2) ℝ} {fw : X → Mat 4 1} {fB : X → E 4}
    (hQ : Measurable fQ) (hw : Measurable fw) (hB : Measurable fB) :
    Measurable (fun x : X => tasBackMat41 (fQ x) (fw x) (fB x)) := by
  have hst : Measurable (fun x : X => stack (fB x) (fw x)) := by
    change Measurable (fun x : X => fun i : Fin 2 => fun j : Fin 4 => stack (fB x) (fw x) i j)
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · change Measurable (fun x : X => fB x j)
      exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).measurable.comp hB
    · change Measurable (fun x : X => fw x k j)
      exact ((measurable_pi_apply j).comp (measurable_pi_apply k)).comp hw
  change Measurable (fun x : X => fun i : Fin 2 => fun j : Fin 4 =>
    ∑ k : Fin 2, (((fQ x)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i k *
      stack (fB x) (fw x) k j)
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  simp only [Fin.sum_univ_two]
  exact (((tas_orth_inv_entry_meas i 0).comp hQ).mul ((tas_mat_entry_meas 0 j).comp hst)).add
    (((tas_orth_inv_entry_meas i 1).comp hQ).mul ((tas_mat_entry_meas 1 j).comp hst))

private lemma tas_backMat41_meas :
    Measurable (fun u : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
      tasBackMat41 u.1.1 u.1.2 u.2) :=
  tas_backMat41_meas3 (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) measurable_snd

private lemma tas_preimage_prodMk {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {V : Set (Y × Z)} {f : X → Y} {g : X → Z}
    (hV : MeasurableSet V) (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : X | (f x, g x) ∈ V} :=
  hV.preimage (hf.prodMk hg)

private lemma tas_rot1_meas :
    Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 =>
      (rot (j := 1) u.1 u.2) 1) := by
  change Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 =>
    ∑ j : Fin 2, (u.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j * u.2 j)
  simp only [Fin.sum_univ_two]
  have h0 : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 => u.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp measurable_snd
  have h1 : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 => u.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable.comp measurable_snd
  exact (((tas_orth_entry_meas 1 0).comp measurable_fst).mul h0).add
    (((tas_orth_entry_meas 1 1).comp measurable_fst).mul h1)

open MeasureTheory.Measure in
private lemma tas_section_meas {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {V : Set (X × Y)} (hV : MeasurableSet V) :
    Measurable (fun x : X => μ {y | (x, y) ∈ V}) := by
  change Measurable (fun x : X => μ (Prod.mk x ⁻¹' V))
  exact measurable_measure_prodMk_left (ν := μ) hV

private lemma tas_graphWindow_measurable {z : Mat 4 2 → E 2} {S : Set (Mat 4 2)}
    (hz : Measurable z) (hS : MeasurableSet S) (p r : ℝ) :
    Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
      tasGraphWindow z S p r u.1 u.2) := by
  have hQA : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      rotMat (j := 1) u.1.2 u.1.1) := by
    change Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      fun i : Fin 2 => fun j : Fin 4 =>
      ∑ k : Fin 2, (u.1.2 : Matrix (Fin 2) (Fin 2) ℝ) i k * u.1.1 k j)
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    simp only [Fin.sum_univ_two]
    exact (((tas_orth_entry_meas i 0).comp (measurable_snd.comp measurable_fst)).mul
      ((tas_mat_entry_meas 0 j).comp (measurable_fst.comp measurable_fst))).add
      (((tas_orth_entry_meas i 1).comp (measurable_snd.comp measurable_fst)).mul
      ((tas_mat_entry_meas 1 j).comp (measurable_fst.comp measurable_fst)))
  have hst : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      stack u.2 (tasTailRow u.1.2 u.1.1)) := by
    change Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      fun i : Fin 2 => fun j : Fin 4 =>
      stack u.2 (tasTailRow u.1.2 u.1.1) i j)
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · change Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 => u.2 j)
      exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).measurable.comp measurable_snd
    · change Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
        rotMat (j := 1) u.1.2 u.1.1 k.succ j)
      exact (tas_mat_entry_meas k.succ j).comp hQA
  have hfib : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      tasFiberMatrix u.1.2 u.1.1 u.2) := by
    change Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      fun i : Fin 2 => fun j : Fin 4 =>
      ∑ k : Fin 2, (((u.1.2⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i k) *
        stack u.2 (tasTailRow u.1.2 u.1.1) k j)
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    simp only [Fin.sum_univ_two]
    exact (((tas_orth_inv_entry_meas i 0).comp (measurable_snd.comp measurable_fst)).mul
      ((tas_mat_entry_meas 0 j).comp hst)).add
      (((tas_orth_inv_entry_meas i 1).comp (measurable_snd.comp measurable_fst)).mul
      ((tas_mat_entry_meas 1 j).comp hst))
  have htail : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 =>
      tailE (j := 1) (rot (j := 1) u.1 u.2)) := by
    change Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 =>
      (WithLp.toLp 2 (fun i : Fin 1 =>
        ∑ j : Fin 2, (u.1 : Matrix (Fin 2) (Fin 2) ℝ) i.succ j * u.2 j) : E 1))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    simp only [Fin.sum_univ_two]
    have h0 : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 => u.2 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp measurable_snd
    have h1 : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 => u.2 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable.comp measurable_snd
    exact (((tas_orth_entry_meas i.succ 0).comp measurable_fst).mul h0).add
      (((tas_orth_entry_meas i.succ 1).comp measurable_fst).mul h1)
  have hz1 : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 => z u.1.1) :=
    hz.comp (measurable_fst.comp measurable_fst)
  have hz2 : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      z (tasFiberMatrix u.1.2 u.1.1 u.2)) := hz.comp hfib
  have hsub : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      z u.1.1 - z (tasFiberMatrix u.1.2 u.1.1 u.2)) :=
    tas_comp_prodMk continuous_sub.measurable hz1 hz2
  have ht_m : Measurable (fun u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 =>
      tailE (j := 1) (rot (j := 1) u.1.2 (z u.1.1 - z (tasFiberMatrix u.1.2 u.1.1 u.2)))) :=
    tas_comp_prodMk htail (measurable_snd.comp measurable_fst) hsub
  let V := {u : (Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ) × E 4 |
    tasFiberMatrix u.1.2 u.1.1 u.2 ∈ S ∧
      ‖tailE (j := 1) (rot (j := 1) u.1.2 (z u.1.1 - z (tasFiberMatrix u.1.2 u.1.1 u.2)))‖ ≤ r}
  have hV : MeasurableSet V := (hfib hS).inter (measurableSet_le ht_m.norm measurable_const)
  change Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
    ENNReal.ofReal p * volume {B : E 4 | (u, B) ∈ V})
  exact measurable_const.mul (tas_section_meas (volume : Measure (E 4)) hV)

private lemma tas_lintegral_finset_sum {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma tas_measurable_ennreal_tsum {X : Type*} [MeasurableSpace X]
    {f : ℤ → X → ℝ≥0∞} (hf : ∀ m : ℤ, Measurable (f m)) :
    Measurable (fun x : X => ∑' m : ℤ, f m x) := by
  have heq : (fun x : X => ∑' m : ℤ, f m x) = fun x => ⨆ s : Finset ℤ, ∑ m ∈ s, f m x := by
    funext x; exact ENNReal.tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun m _ => hf m

private lemma tas_encard_toENNReal_eq_tsum (s : Set ℤ) :
    (s.encard : ℝ≥0∞) = ∑' k : ℤ, @ite _ (k ∈ s) (Classical.propDecidable _) (1 : ℝ≥0∞) 0 := by
  classical
  by_cases hfin : s.Finite
  · rw [tsum_eq_sum (s := hfin.toFinset)]
    · rw [Finset.sum_congr rfl fun k hk => if_pos (hfin.mem_toFinset.mp hk),
        Finset.sum_const, nsmul_eq_mul, mul_one, hfin.encard_eq_coe_toFinset_card]
      simp
    · intro k hk; exact if_neg (mt hfin.mem_toFinset.mpr hk)
  · have hinf : s.Infinite := hfin
    rw [hinf.encard_eq]
    change (⊤ : ℝ≥0∞) = _
    symm
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
    obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq n
    have hle : (n : ℝ≥0∞) ≤ ∑' k : ℤ, if k ∈ s then (1 : ℝ≥0∞) else 0 := by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine le_trans ?_ (le_iSup (fun u : Finset ℤ => ∑ k ∈ u, if k ∈ s then (1 : ℝ≥0∞) else 0) t)
      rw [Finset.sum_congr rfl fun k hk => if_pos (ht_sub hk), Finset.sum_const, ht_card, nsmul_eq_mul, mul_one]
    exact not_lt.mpr hle hn

private lemma tas_Wphi_lt_top :
    (1 + ∫⁻ u : ℝ, ENNReal.ofReal ‖phiHatSchwartz u‖ ∂volume) < ⊤ := by
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩
  have h0 := (phiHatSchwartz.integrable (μ := (volume : Measure ℝ))).norm.2
  refine lt_of_le_of_lt (lintegral_mono fun u => ?_) h0
  change ENNReal.ofReal ‖phiHatSchwartz u‖ ≤ ‖‖phiHatSchwartz u‖‖ₑ
  rw [Real.eNorm_eq_ofReal (norm_nonneg _)]

private lemma tas_vol_boxB {b : ℝ} (hb : 0 < b) :
    (volume : Measure (E 4)) {B : E 4 | ∀ i : Fin 4, |B i| ≤ 2 * b} =
      ENNReal.ofReal ((4 * b) ^ 4) := by
  have hpre : {B : E 4 | ∀ i : Fin 4, |B i| ≤ 2 * b} =
      (WithLp.ofLp : E 4 → Fin 4 → ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin 4 => Set.Icc (-(2 * b)) (2 * b)) := by
    ext B; simp only [mem_setOf_eq, mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
    exact ⟨fun h i => abs_le.mp (h i), fun h i => abs_le.mpr (h i)⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
  rw [← ENNReal.ofReal_pow (by linarith)]
  congr 1; ring

private def tasListed0 (z : Mat 4 2 → E 2) (S : Set (Mat 4 2))
    (Qual : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ))
    (p d L t : ℝ) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) : Set ℤ :=
  {k : ℤ | ENNReal.ofReal L < ENNReal.ofReal p *
    volume {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B) ∧
      |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t}}

private def tasListedR (z : Mat 4 2 → E 2) (S : Set (Mat 4 2))
    (Qual : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ))
    (p d L t : ℝ) (r : ℤ) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) : Set ℤ :=
  {k : ℤ | k - r ∈ tasListed0 z S Qual p d L t Q w}

private lemma tas_listed0_meas {z : Mat 4 2 → E 2} {S : Set (Mat 4 2)}
    {Qual : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ)}
    (hz : Measurable z) (hS : MeasurableSet S)
    (hQual_meas : MeasurableSet {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ | u.2 ∈ Qual u.1})
    (p d L t : ℝ) (k : ℤ) :
    MeasurableSet {u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 |
      k ∈ tasListed0 z S Qual p d L t u.1 u.2} := by
  have hbm := tas_backMat41_meas
  have hrot_z : Measurable (fun q : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
      (rot (j := 1) q.1.1 (z (tasBackMat41 q.1.1 q.1.2 q.2))) 1) :=
    tas_comp_prodMk tas_rot1_meas (measurable_fst.comp measurable_fst) (hz.comp hbm)
  let Vk := {q : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 |
    tasBackMat41 q.1.1 q.1.2 q.2 ∈ S ∧ q.1.1 ∈ Qual (tasBackMat41 q.1.1 q.1.2 q.2) ∧
      |(rot (j := 1) q.1.1 (z (tasBackMat41 q.1.1 q.1.2 q.2))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t}
  have hVk : MeasurableSet Vk :=
    (hbm hS).inter ((tas_preimage_prodMk hQual_meas hbm (measurable_fst.comp measurable_fst)).inter
      (measurableSet_le (hrot_z.sub measurable_const).abs measurable_const))
  have hm : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 =>
      ENNReal.ofReal p * volume {B : E 4 | (u, B) ∈ Vk}) :=
    measurable_const.mul (tas_section_meas (volume : Measure (E 4)) hVk)
  exact measurableSet_lt measurable_const hm

private lemma tas_mem_listed0 {z : Mat 4 2 → E 2} {S : Set (Mat 4 2)}
    {p d L t : ℝ} (ht : 0 < t)
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (B₀ : E 4)
    (hQE : ENNReal.ofReal L < tasGraphWindow z S p (d * t / 4) (tasBackMat41 Q w B₀) Q) :
    ⌊(rot (j := 1) Q (z (tasBackMat41 Q w B₀))) 1 / t⌋ ∈
      tasListed0 z S (fun A => {Q' | ENNReal.ofReal L < tasGraphWindow z S p (d * t) A Q'})
        p d L t Q w := by
  let A₀ := tasBackMat41 Q w B₀
  let k₀ : ℤ := ⌊(rot (j := 1) Q (z A₀)) 1 / t⌋
  have hwin_eq : ∀ B : E 4, tasFiberMatrix Q A₀ B = tasBackMat41 Q w B :=
    fun B => tas_fiberMatrix_backMat41 Q w B₀ B
  have hsub : {B : E 4 | tasFiberMatrix Q A₀ B ∈ S ∧
      ‖tailE (j := 1) (rot (j := 1) Q (z A₀ - z (tasFiberMatrix Q A₀ B)))‖ ≤ d * t / 4} ⊆
      {B : E 4 | tasBackMat41 Q w B ∈ S ∧
        ENNReal.ofReal L < tasGraphWindow z S p (d * t) (tasBackMat41 Q w B) Q ∧
        |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k₀ : ℝ) * t| ≤ (d / 4 + 1) * t} := by
    intro B hB
    have hBS : tasBackMat41 Q w B ∈ S := by rw [← hwin_eq B]; exact hB.1
    have hdistB : |(rot (j := 1) Q (z A₀)) 1 - (rot (j := 1) Q (z (tasBackMat41 Q w B))) 1| ≤ d * t / 4 := by
      have h1 := hB.2
      rw [hwin_eq B] at h1
      have hsub_rot : rot (j := 1) Q (z A₀ - z (tasBackMat41 Q w B)) =
          rot (j := 1) Q (z A₀) - rot (j := 1) Q (z (tasBackMat41 Q w B)) :=
        (orthIso Q).map_sub _ _
      rw [hsub_rot] at h1
      have hnorm1 : ‖tailE (j := 1) (rot (j := 1) Q (z A₀) - rot (j := 1) Q (z (tasBackMat41 Q w B)))‖ =
          |(rot (j := 1) Q (z A₀)) 1 - (rot (j := 1) Q (z (tasBackMat41 Q w B))) 1| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
        rfl
      rwa [hnorm1] at h1
    refine ⟨hBS, ?_, ?_⟩
    · have hsubQ : {B' : E 4 | tasFiberMatrix Q A₀ B' ∈ S ∧
          ‖tailE (j := 1) (rot (j := 1) Q (z A₀ - z (tasFiberMatrix Q A₀ B')))‖ ≤ d * t / 4} ⊆
          {B' : E 4 | tasFiberMatrix Q (tasBackMat41 Q w B) B' ∈ S ∧
            ‖tailE (j := 1) (rot (j := 1) Q (z (tasBackMat41 Q w B) -
              z (tasFiberMatrix Q (tasBackMat41 Q w B) B')))‖ ≤ d * t} := by
        intro B' hB'
        change tasFiberMatrix Q (tasBackMat41 Q w B) B' ∈ S ∧
          ‖tailE (j := 1) (rot (j := 1) Q (z (tasBackMat41 Q w B) -
            z (tasFiberMatrix Q (tasBackMat41 Q w B) B')))‖ ≤ d * t
        rw [tas_fiberMatrix_backMat41 Q w B B']
        have hB'S : tasBackMat41 Q w B' ∈ S := by rw [← hwin_eq B']; exact hB'.1
        refine ⟨hB'S, ?_⟩
        have hdistB' : |(rot (j := 1) Q (z A₀)) 1 - (rot (j := 1) Q (z (tasBackMat41 Q w B'))) 1| ≤ d * t / 4 := by
          have h1 := hB'.2
          rw [hwin_eq B'] at h1
          have hsub_rot' : rot (j := 1) Q (z A₀ - z (tasBackMat41 Q w B')) =
              rot (j := 1) Q (z A₀) - rot (j := 1) Q (z (tasBackMat41 Q w B')) :=
            (orthIso Q).map_sub _ _
          rw [hsub_rot'] at h1
          have hnorm1 : ‖tailE (j := 1) (rot (j := 1) Q (z A₀) - rot (j := 1) Q (z (tasBackMat41 Q w B')))‖ =
              |(rot (j := 1) Q (z A₀)) 1 - (rot (j := 1) Q (z (tasBackMat41 Q w B'))) 1| := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
            rfl
          rwa [hnorm1] at h1
        have hsub_rot2 : rot (j := 1) Q (z (tasBackMat41 Q w B) - z (tasBackMat41 Q w B')) =
            rot (j := 1) Q (z (tasBackMat41 Q w B)) - rot (j := 1) Q (z (tasBackMat41 Q w B')) :=
          (orthIso Q).map_sub _ _
        rw [hsub_rot2]
        have hnorm2 : ‖tailE (j := 1) (rot (j := 1) Q (z (tasBackMat41 Q w B)) -
            rot (j := 1) Q (z (tasBackMat41 Q w B')))‖ =
            |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (rot (j := 1) Q (z (tasBackMat41 Q w B'))) 1| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
          rfl
        rw [hnorm2]
        have htri := abs_le.mp hdistB
        have htri' := abs_le.mp hdistB'
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact lt_of_lt_of_le hQE (mul_le_mul_right (measure_mono hsubQ) _)
    · have hfl1 : (k₀ : ℝ) * t ≤ (rot (j := 1) Q (z A₀)) 1 := (le_div_iff₀ ht).mp (Int.floor_le _)
      have hfl2 : (rot (j := 1) Q (z A₀)) 1 < ((k₀ : ℝ) + 1) * t :=
        (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
      have htri := abs_le.mp hdistB
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact lt_of_lt_of_le hQE (mul_le_mul_right (measure_mono hsub) _)

private lemma tas_listed0_encard_le {z : Mat 4 2 → E 2} {S : Set (Mat 4 2)}
    {Qual : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ)}
    (hz : Measurable z) (hS : MeasurableSet S)
    (hQual_meas : MeasurableSet {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ | u.2 ∈ Qual u.1})
    (p d L t : ℝ) (hp : 0 < p) (ht : 0 < t)
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) :
    ENNReal.ofReal L * ((tasListed0 z S Qual p d L t Q w).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * (Nat.ceil (d / 4 + 1) : ℝ) + 3) * p) *
        volume {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)} := by
  classical
  let C_d : ℝ := 2 * (Nat.ceil (d / 4 + 1) : ℝ) + 3
  have hbm_Qw : Measurable (fun B : E 4 => tasBackMat41 Q w B) :=
    tas_backMat41_meas3 measurable_const measurable_const measurable_id
  have hrot_Qw : Measurable (fun B : E 4 => (rot (j := 1) Q (z (tasBackMat41 Q w B))) 1) :=
    tas_comp_prodMk tas_rot1_meas measurable_const (hz.comp hbm_Qw)
  have hBset_meas : ∀ k : ℤ, MeasurableSet {B : E 4 | tasBackMat41 Q w B ∈ S ∧
      Q ∈ Qual (tasBackMat41 Q w B) ∧
      |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t} := fun k =>
    (hbm_Qw hS).inter ((tas_preimage_prodMk hQual_meas hbm_Qw measurable_const).inter
      (measurableSet_le (hrot_Qw.sub measurable_const).abs measurable_const))
  have hsum_step : ENNReal.ofReal L * ((tasListed0 z S Qual p d L t Q w).encard : ℝ≥0∞) ≤
      ∑' k : ℤ, ENNReal.ofReal p * volume {B : E 4 | tasBackMat41 Q w B ∈ S ∧
        Q ∈ Qual (tasBackMat41 Q w B) ∧
        |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t} := by
    rw [tas_encard_toENNReal_eq_tsum, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases hk : k ∈ tasListed0 z S Qual p d L t Q w
    · rw [if_pos hk, mul_one]; exact le_of_lt hk
    · rw [if_neg hk, mul_zero]; exact bot_le
  refine hsum_step.trans ?_
  rw [ENNReal.tsum_mul_left]
  have hind : ∀ k : ℤ,
      volume {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B) ∧
        |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t} =
      ∫⁻ B : E 4, {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B) ∧
        |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t}.indicator
        (fun _ => (1 : ℝ≥0∞)) B ∂volume := fun k => by
    rw [lintegral_indicator (hBset_meas k), setLIntegral_const, one_mul]
  simp_rw [hind]
  rw [← lintegral_tsum fun k => (measurable_const.indicator (hBset_meas k)).aemeasurable]
  have hpt_count : ∀ B : E 4,
      (∑' k : ℤ, {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B) ∧
        |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t}.indicator
        (fun _ => (1 : ℝ≥0∞)) B) ≤
      ENNReal.ofReal C_d * {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)}.indicator
        (fun _ => (1 : ℝ≥0∞)) B := by
    intro B
    by_cases hB : tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)
    · rw [Set.indicator_of_mem hB, mul_one]
      let y0 : ℝ := (rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 / t
      let k0 : ℤ := ⌊y0⌋
      let M : ℕ := Nat.ceil (d / 4 + 1) + 1
      have hsub : ∀ k : ℤ, |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t →
          k ∈ Finset.Icc (k0 - (M : ℤ)) (k0 + (M : ℤ)) := by
        intro k hk
        rw [Finset.mem_Icc]
        have hdiv : |y0 - (k : ℝ)| ≤ d / 4 + 1 := by
          have h1 : |y0 - (k : ℝ)| * t ≤ (d / 4 + 1) * t := by
            calc |y0 - (k : ℝ)| * t = |(y0 - (k : ℝ)) * t| := by rw [abs_mul, abs_of_pos ht]
              _ = |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| := by
                  rw [sub_mul]; unfold y0; rw [div_mul_cancel₀ _ ht.ne']
              _ ≤ (d / 4 + 1) * t := hk
          exact le_of_mul_le_mul_right h1 ht
        have hfl1 : (k0 : ℝ) ≤ y0 := Int.floor_le y0
        have hfl2 : y0 < (k0 : ℝ) + 1 := Int.lt_floor_add_one y0
        have hM : d / 4 + 1 ≤ (Nat.ceil (d / 4 + 1) : ℝ) := Nat.le_ceil _
        have habs := abs_le.mp hdiv
        have hlo' : ((k0 - (M : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) := by
          push_cast; unfold M; push_cast; linarith
        have hhi' : (k : ℝ) ≤ ((k0 + (M : ℤ) : ℤ) : ℝ) := by
          push_cast; unfold M; push_cast; linarith
        exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
      calc (∑' k : ℤ, {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B) ∧
              |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t}.indicator
              (fun _ => (1 : ℝ≥0∞)) B)
          ≤ ∑' k : ℤ, if k ∈ Finset.Icc (k0 - (M : ℤ)) (k0 + (M : ℤ)) then (1 : ℝ≥0∞) else 0 := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            by_cases hk : |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t
            · rw [Set.indicator_of_mem (show B ∈ {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B) ∧
                  |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t} from ⟨hB.1, hB.2, hk⟩),
                if_pos (hsub k hk)]
            · rw [Set.indicator_of_notMem (show B ∉ {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B) ∧
                  |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t} from fun h => hk h.2.2)]
              exact bot_le
        _ = ∑ _k ∈ Finset.Icc (k0 - (M : ℤ)) (k0 + (M : ℤ)), (1 : ℝ≥0∞) := by
            rw [tsum_eq_sum (s := Finset.Icc (k0 - (M : ℤ)) (k0 + (M : ℤ)))]
            · refine Finset.sum_congr rfl fun k hk => by simp [hk]
            · intro k hk; simp [hk]
        _ = ENNReal.ofReal (((Finset.Icc (k0 - (M : ℤ)) (k0 + (M : ℤ))).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal C_d := by
            apply ENNReal.ofReal_le_ofReal
            have hc : (Finset.Icc (k0 - (M : ℤ)) (k0 + (M : ℤ))).card = 2 * M + 1 := by
              rw [Int.card_Icc]; omega
            rw [hc]; unfold M C_d; push_cast; linarith
    · rw [Set.indicator_of_notMem hB, mul_zero]
      have hz0 : ∀ k : ℤ, {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B) ∧
          |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t}.indicator
          (fun _ => (1 : ℝ≥0∞)) B = 0 := fun k =>
        Set.indicator_of_notMem (show B ∉ {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B) ∧
          |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t} from fun h => hB ⟨h.1, h.2.1⟩) _
      simp [hz0]
  have hSQ_meas : MeasurableSet {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)} :=
    (hbm_Qw hS).inter (tas_preimage_prodMk hQual_meas hbm_Qw measurable_const)
  calc ENNReal.ofReal p * ∫⁻ B : E 4, ∑' k : ℤ,
          {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B) ∧
            |(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 - (k : ℝ) * t| ≤ (d / 4 + 1) * t}.indicator
            (fun _ => (1 : ℝ≥0∞)) B ∂volume
      ≤ ENNReal.ofReal p * ∫⁻ B : E 4, ENNReal.ofReal C_d *
          {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)}.indicator
            (fun _ => (1 : ℝ≥0∞)) B ∂volume :=
        mul_le_mul_right (lintegral_mono hpt_count) _
    _ = ENNReal.ofReal (C_d * p) *
          volume {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)} := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hSQ_meas,
          setLIntegral_const, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_comm p C_d]

private lemma tas_listedR_fin_ncard {z : Mat 4 2 → E 2} {S : Set (Mat 4 2)}
    {Qual : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ)}
    {b p d L t : ℝ} (hb : 0 < b) (hp : 0 < p) (hp1 : p ≤ 1) (hL : 0 < L) (ht : 0 < t)
    (hz : Measurable z) (hS : MeasurableSet S) (hbox : S ⊆ box 4 2 b)
    (hQual_meas : MeasurableSet {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ | u.2 ∈ Qual u.1})
    (r : ℤ) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) :
    (tasListedR z S Qual p d L t r Q w).Finite ∧
      ((tasListedR z S Qual p d L t r Q w).ncard : ℝ) ≤
        ((2 * (Nat.ceil (d / 4 + 1) : ℝ) + 3) * (4 * b) ^ 4) * L⁻¹ := by
  let C_d : ℝ := 2 * (Nat.ceil (d / 4 + 1) : ℝ) + 3
  let volB : ℝ := (4 * b) ^ 4
  have hle := tas_listed0_encard_le hz hS hQual_meas p d L t hp ht Q w
  have hvol_le : volume {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)} ≤
      ENNReal.ofReal volB := by
    rw [← tas_vol_boxB hb]
    exact measure_mono fun B hB => (tas_backMat41_box_coords Q (hbox hB.1)).2
  have hfin0 : (tasListed0 z S Qual p d L t Q w).Finite := by
    have hlt : (tasListed0 z S Qual p d L t Q w).encard < ⊤ := by
      have h1 : ENNReal.ofReal L * ((tasListed0 z S Qual p d L t Q w).encard : ℝ≥0∞) < ⊤ :=
        lt_of_le_of_lt (hle.trans (mul_le_mul_right hvol_le _))
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have htop' : ((tasListed0 z S Qual p d L t Q w).encard : ℝ≥0∞) = ⊤ := by rw [htop]; rfl
      rw [htop', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hL).ne'] at h1
      exact lt_irrefl ⊤ h1
    exact Set.encard_lt_top_iff.mp hlt
  have hbij : tasListedR z S Qual p d L t r Q w =
      (fun k : ℤ => k + r) '' tasListed0 z S Qual p d L t Q w := by
    ext k; simp [tasListedR, sub_eq_add_neg]
  refine ⟨by rw [hbij]; exact hfin0.image _, ?_⟩
  rw [hbij, Set.ncard_image_of_injective _ (add_left_injective r)]
  have h1 : ENNReal.ofReal L * ENNReal.ofReal ((tasListed0 z S Qual p d L t Q w).ncard : ℝ) ≤
      ENNReal.ofReal (C_d * p * volB) := by
    have hcast : ENNReal.ofReal ((tasListed0 z S Qual p d L t Q w).ncard : ℝ) =
        ((tasListed0 z S Qual p d L t Q w).encard : ℝ≥0∞) := by
      rw [ENNReal.ofReal_natCast, ← hfin0.cast_ncard_eq]; simp
    rw [hcast]
    refine hle.trans ((mul_le_mul_right hvol_le _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_mul hL.le] at h1
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h2
  have hCd_pos : 0 < C_d := by unfold C_d; positivity
  have hvolB_pos : 0 < volB := by unfold volB; positivity
  have h3 : C_d * p * volB ≤ C_d * volB := by
    calc C_d * p * volB ≤ C_d * 1 * volB := by gcongr
      _ = C_d * volB := by ring
  exact (le_mul_inv_iff₀ hL).mpr (by linarith)

private lemma tas_listedR_dom {z : Mat 4 2 → E 2} {S : Set (Mat 4 2)}
    {Qual : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ)}
    {b p d L t : ℝ} (hb : 0 < b) (hp : 0 < p) (hp1 : p ≤ 1) (hL : 0 < L) (ht : 0 < t)
    (hz : Measurable z) (hS : MeasurableSet S) (hbox : S ⊆ box 4 2 b)
    (hQual_meas : MeasurableSet {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ | u.2 ∈ Qual u.1})
    (r : ℤ) (G : Matrix.orthogonalGroup (Fin 2) ℝ → Mat 4 1 → ℝ≥0∞)
    (hG : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 => G u.1 u.2)) :
    ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b),
      ((tasListedR z S Qual p d L t r Q w).ncard : ℝ≥0∞) * G Q w ∂volume ∂haarO 2 ≤
      ENNReal.ofReal ((2 * (Nat.ceil (d / 4 + 1) : ℝ) + 3) * L⁻¹) *
        ∫⁻ A in S, ENNReal.ofReal p * ∫⁻ Q in Qual A, G Q (tasTailRow Q A) ∂haarO 2 ∂volume := by
  let C_d : ℝ := 2 * (Nat.ceil (d / 4 + 1) : ℝ) + 3
  have hbij : ∀ Q w, ((tasListedR z S Qual p d L t r Q w).ncard : ℝ≥0∞) =
      ((tasListed0 z S Qual p d L t Q w).encard : ℝ≥0∞) := fun Q w => by
    have h1 : tasListedR z S Qual p d L t r Q w =
        (fun k : ℤ => k + r) '' tasListed0 z S Qual p d L t Q w := by ext k; simp [tasListedR, sub_eq_add_neg]
    have hfin0 : (tasListed0 z S Qual p d L t Q w).Finite := by
      have := (tas_listedR_fin_ncard (d := d) hb hp hp1 hL ht hz hS hbox hQual_meas 0 Q w).1
      simpa [tasListedR] using this
    rw [h1, Set.ncard_image_of_injective _ (add_left_injective r), ← hfin0.cast_ncard_eq]
    simp
  simp_rw [hbij]
  have hstepQ : ∀ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
      ∫⁻ w in box 4 1 (2 * b), ((tasListed0 z S Qual p d L t Q w).encard : ℝ≥0∞) * G Q w ∂volume ≤
        ENNReal.ofReal (C_d * L⁻¹) *
          ∫⁻ A in S, ENNReal.ofReal p * (Qual A).indicator (fun _ => G Q (tasTailRow Q A)) Q ∂volume := by
    intro Q
    have hL_inv : ∀ w, ((tasListed0 z S Qual p d L t Q w).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (C_d * L⁻¹) * (ENNReal.ofReal p *
          volume {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)}) := by
      intro w
      have h1 := tas_listed0_encard_le hz hS hQual_meas p d L t hp ht Q w
      have hmul := mul_le_mul_right h1 (ENNReal.ofReal L⁻¹)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),
        inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one, one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    have hpt : ∀ w, ((tasListed0 z S Qual p d L t Q w).encard : ℝ≥0∞) * G Q w ≤
        ENNReal.ofReal (C_d * L⁻¹) * (ENNReal.ofReal p *
          ∫⁻ B : E 4, {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)}.indicator
            (fun _ => G Q w) B ∂volume) := by
      intro w
      have hbm_Qw : Measurable (fun B : E 4 => tasBackMat41 Q w B) :=
        tas_backMat41_meas3 measurable_const measurable_const measurable_id
      have hSQ : MeasurableSet {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)} :=
        (hbm_Qw hS).inter (tas_preimage_prodMk hQual_meas hbm_Qw measurable_const)
      rw [lintegral_indicator hSQ, setLIntegral_const]
      calc ((tasListed0 z S Qual p d L t Q w).encard : ℝ≥0∞) * G Q w
          ≤ (ENNReal.ofReal (C_d * L⁻¹) * (ENNReal.ofReal p *
              volume {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)})) * G Q w :=
            mul_le_mul_left (hL_inv w) _
        _ = ENNReal.ofReal (C_d * L⁻¹) * (ENNReal.ofReal p *
              (G Q w * volume {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)})) := by
            ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    let fA : Mat 4 2 → ℝ≥0∞ :=
      S.indicator (fun A => ENNReal.ofReal p * (Qual A).indicator (fun _ => G Q (tasTailRow Q A)) Q)
    have htail_Q : Measurable (fun A : Mat 4 2 => tasTailRow Q A) := by
      change Measurable (fun A : Mat 4 2 => fun (i : Fin 1) (j : Fin 4) =>
        ∑ k : Fin 2, (Q : Matrix (Fin 2) (Fin 2) ℝ) i.succ k * A k j)
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      simp only [Fin.sum_univ_two]
      exact (measurable_const.mul (tas_mat_entry_meas 0 j)).add
        (measurable_const.mul (tas_mat_entry_meas 1 j))
    have hfA_meas : Measurable fA := by
      classical
      have hG_Q : Measurable (fun A : Mat 4 2 => G Q (tasTailRow Q A)) :=
        tas_comp_prodMk hG measurable_const htail_Q
      have hQ_A : MeasurableSet {A : Mat 4 2 | Q ∈ Qual A} :=
        tas_preimage_prodMk hQual_meas measurable_id measurable_const
      have hind_eq : (fun A : Mat 4 2 => (Qual A).indicator (fun _ => G Q (tasTailRow Q A)) Q) =
          fun A => if Q ∈ Qual A then G Q (tasTailRow Q A) else 0 := by
        funext A; by_cases hA : Q ∈ Qual A <;> simp [Set.indicator, hA]
      have hind_meas : Measurable (fun A : Mat 4 2 =>
          (Qual A).indicator (fun _ => G Q (tasTailRow Q A)) Q) := by
        rw [hind_eq]; exact Measurable.ite hQ_A hG_Q measurable_const
      exact (measurable_const.mul hind_meas).indicator hS
    have hmp := tas_measurePreserving_backMat41 Q
    calc ENNReal.ofReal p * ∫⁻ w in box 4 1 (2 * b), ∫⁻ B : E 4,
            {B : E 4 | tasBackMat41 Q w B ∈ S ∧ Q ∈ Qual (tasBackMat41 Q w B)}.indicator
              (fun _ => G Q w) B ∂volume ∂volume
        ≤ ∫⁻ w : Mat 4 1, ∫⁻ B : E 4, fA (tasBackMat41 Q w B) ∂volume ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono fun w => ?_)
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun B => ?_
          by_cases h1 : tasBackMat41 Q w B ∈ S
          · by_cases h2 : Q ∈ Qual (tasBackMat41 Q w B)
            · simp [fA, Set.indicator, h1, h2, tas_tailRow_backMat41]
            · simp [fA, Set.indicator, h1, h2]
          · simp [fA, Set.indicator, h1]
      _ = ∫⁻ q : E 4 × Mat 4 1, fA (tasBackMat41 Q q.2 q.1) ∂(volume.prod volume) := by
          have hmf : Measurable (fun q : E 4 × Mat 4 1 => fA (tasBackMat41 Q q.2 q.1)) :=
            hfA_meas.comp (tas_backMat41_meas3 measurable_const measurable_snd measurable_fst)
          exact (lintegral_prod_symm (fun q : E 4 × Mat 4 1 => fA (tasBackMat41 Q q.2 q.1))
            hmf.aemeasurable).symm
      _ = ∫⁻ A : Mat 4 2, fA A ∂volume := hmp.lintegral_comp hfA_meas
      _ = ∫⁻ A in S, ENNReal.ofReal p * (Qual A).indicator (fun _ => G Q (tasTailRow Q A)) Q ∂volume :=
          lintegral_indicator hS _
  refine (lintegral_mono hstepQ).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  have htail_joint : Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
      tasTailRow u.2 u.1) := by
    change Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
      fun (i : Fin 1) (j : Fin 4) =>
      ∑ k : Fin 2, (u.2 : Matrix (Fin 2) (Fin 2) ℝ) i.succ k * u.1 k j)
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    simp only [Fin.sum_univ_two]
    exact (((tas_orth_entry_meas i.succ 0).comp measurable_snd).mul
      ((tas_mat_entry_meas 0 j).comp measurable_fst)).add
      (((tas_orth_entry_meas i.succ 1).comp measurable_snd).mul
      ((tas_mat_entry_meas 1 j).comp measurable_fst))
  have hsw_meas : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2 =>
      ENNReal.ofReal p * (Qual u.2).indicator (fun _ => G u.1 (tasTailRow u.1 u.2)) u.1) := by
    classical
    have hG_m : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2 =>
        G u.1 (tasTailRow u.1 u.2)) :=
      tas_comp_prodMk hG measurable_fst (htail_joint.comp measurable_swap)
    have hind_eq : (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2 =>
        (Qual u.2).indicator (fun _ => G u.1 (tasTailRow u.1 u.2)) u.1) =
        fun u => if u.1 ∈ Qual u.2 then G u.1 (tasTailRow u.1 u.2) else 0 := by
      funext u; by_cases hu : u.1 ∈ Qual u.2 <;> simp [Set.indicator, hu]
    have hind_m : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 2 =>
        (Qual u.2).indicator (fun _ => G u.1 (tasTailRow u.1 u.2)) u.1) := by
      rw [hind_eq]
      exact Measurable.ite (tas_preimage_prodMk hQual_meas measurable_snd measurable_fst)
        hG_m measurable_const
    exact measurable_const.mul hind_m
  rw [lintegral_lintegral_swap hsw_meas.aemeasurable]
  refine le_of_eq (lintegral_congr fun A => ?_)
  have heq_ind : (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
      (Qual A).indicator (fun _ => G Q (tasTailRow Q A)) Q) =
      (Qual A).indicator (fun Q => G Q (tasTailRow Q A)) :=
    funext fun Q => by by_cases hQ : Q ∈ Qual A <;> simp [Set.indicator, hQ]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heq_ind,
    lintegral_indicator (show MeasurableSet (Qual A) from
      tas_preimage_prodMk hQual_meas measurable_const measurable_id)]

open Classical in
private lemma tas_band_cs {b t p d L n B_rhs : ℝ}
    (hb : 0 < b) (ht : 0 < t) (hp : 0 < p) (hp1 : p ≤ 1) (hB_nn : 0 ≤ B_rhs)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    {z : Mat 4 2 → E 2} {S T : Set (Mat 4 2)}
    (hz : Measurable z) (hS : MeasurableSet S) (hbox : S ⊆ box 4 2 b)
    (hT : MeasurableSet T) (hTS : T ⊆ S)
    (hmass : ENNReal.ofReal p * volume S ≤ ENNReal.ofReal n)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    {b_band : ℝ} (r : ℤ)
    (hlo : ∀ A ∈ T, ENNReal.ofReal (t ^ (δ + ε / 4)) <
      haarO 2 {Q | ENNReal.ofReal L < tasGraphWindow z S p (d * t / 4) A Q})
    (hsrc_bound :
      ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b),
        ∫⁻ B in {B : E 4 | ∀ i : Fin 4, |B i| ≤ 2 * b},
          ∑' k : ℤ, if k ∈ tasListedR z S
              (fun A => {Q' | ENNReal.ofReal L < tasGraphWindow z S p (d * t) A Q'})
              p d L t r Q w then
            ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
              ENNReal.ofReal (transverseField b_band t ρ Q (tasBackMat41 Q w B) y ^ 2)
          else 0 ∂volume ∂volume ∂haarO 2 ≤
        ENNReal.ofReal B_rhs) :
    let Eset := fun A => {Q | ENNReal.ofReal L < tasGraphWindow z S p (d * t / 4) A Q}
    (∫⁻ A in T, ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
      ∫⁻ Q in Eset A, supBandField b_band t ρ Q A (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r)
        ∂haarO 2 ∂volume) ^ 2 ≤
      ENNReal.ofReal (B_rhs * (n * t ^ (-(δ + ε / 4)))) := by
  intro Eset
  have hEset_meas : MeasurableSet {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ | u.2 ∈ Eset u.1} :=
    measurableSet_lt measurable_const (tas_graphWindow_measurable hz hS p (d * t / 4))
  have hEset_meas_A : ∀ A, MeasurableSet (Eset A) := fun A =>
    tas_preimage_prodMk hEset_meas measurable_const measurable_id
  have hμE_meas : Measurable (fun A : Mat 4 2 => haarO 2 (Eset A)) :=
    tas_section_meas (haarO 2) hEset_meas
  let μ := (volume.restrict T).prod (haarO 2)
  let f : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ → ℝ≥0∞ := fun u =>
    if u.2 ∈ Eset u.1 then ENNReal.ofReal (Real.sqrt p) * (haarO 2 (Eset u.1))⁻¹ else 0
  let g : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ → ℝ≥0∞ := fun u =>
    if u.2 ∈ Eset u.1 then
      ENNReal.ofReal (Real.sqrt p) *
        supBandField b_band t ρ u.2 u.1 (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ + r)
    else 0
  have hf_meas : Measurable f :=
    Measurable.ite hEset_meas
      (measurable_const.mul (hμE_meas.comp measurable_fst).inv) measurable_const
  have hidx_meas : Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
      (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ : ℤ) + r) := by
    have h1 : Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
        (rot (j := 1) u.2 (z u.1)) 1 / t) :=
      (tas_comp_prodMk tas_rot1_meas measurable_snd (hz.comp measurable_fst)).div_const t
    exact (Int.measurable_floor.comp h1).add measurable_const
  have hg_meas : Measurable g := by
    have hsup_idx : Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
        supBandField b_band t ρ u.2 u.1 (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ + r)) := by
      have heq : (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
          supBandField b_band t ρ u.2 u.1 (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ + r)) =
          fun u => ∑' m : ℤ, if (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ + r) = m then
            supBandField b_band t ρ u.2 u.1 m else 0 := by
        funext u
        rw [tsum_eq_single (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ + r)]
        · simp
        · intro m hm; simp [Ne.symm hm]
      rw [heq]
      refine tas_measurable_ennreal_tsum fun m =>
        Measurable.ite (hidx_meas (measurableSet_singleton m))
          (tas_comp_prodMk (supBandField_measurable ht ρ m) measurable_snd measurable_fst)
          measurable_const
    exact Measurable.ite hEset_meas (measurable_const.mul hsup_idx) measurable_const
  have hLHS_eq :
      ∫⁻ A in T, ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
        ∫⁻ Q in Eset A, supBandField b_band t ρ Q A (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r)
          ∂haarO 2 ∂volume =
      ∫⁻ u, f u * g u ∂μ := by
    have hfg : Measurable (fun u => f u * g u) := hf_meas.mul hg_meas
    rw [lintegral_prod (fun u => f u * g u) hfg.aemeasurable]
    refine setLIntegral_congr_fun hT fun A hA => ?_
    have hμA_pos : 0 < haarO 2 (Eset A) :=
      lt_of_le_of_lt bot_le (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (hlo A hA).le)
    have hinv_ne : (haarO 2 (Eset A))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμA_pos.ne'
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hinv_ne),
      ← lintegral_indicator (hEset_meas_A A)]
    refine lintegral_congr fun Q => ?_
    by_cases hQ : Q ∈ Eset A
    · simp only [Set.indicator_of_mem hQ, f, g, if_pos hQ]
      have hsq : ENNReal.ofReal (Real.sqrt p) * ENNReal.ofReal (Real.sqrt p) = ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hp.le]
      calc ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
            supBandField b_band t ρ Q A (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r)
          = (ENNReal.ofReal (Real.sqrt p) * ENNReal.ofReal (Real.sqrt p)) *
              (haarO 2 (Eset A))⁻¹ *
              supBandField b_band t ρ Q A (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) := by rw [hsq]
        _ = _ := by ring
    · simp [Set.indicator_of_notMem hQ, f, g, hQ]
  have hf_sq : ∫⁻ u, f u ^ 2 ∂μ ≤ ENNReal.ofReal (n * t ^ (-(δ + ε / 4))) := by
    rw [lintegral_prod _ (hf_meas.pow_const 2).aemeasurable]
    have hinner : ∀ A ∈ T, ∫⁻ Q, f (A, Q) ^ 2 ∂haarO 2 ≤
        ENNReal.ofReal p * ENNReal.ofReal (t ^ (-(δ + ε / 4))) := by
      intro A hA
      have hμA_lo : ENNReal.ofReal (t ^ (δ + ε / 4)) ≤ haarO 2 (Eset A) := (hlo A hA).le
      have hμA_pos : 0 < haarO 2 (Eset A) :=
        lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hμA_lo
      have hμA_ne_top : haarO 2 (Eset A) ≠ ⊤ :=
        ((measure_mono (subset_univ _)).trans_lt (by rw [tas_haar_prob.measure_univ]; exact ENNReal.one_lt_top)).ne
      have heqQ : ∀ Q, f (A, Q) ^ 2 = (Eset A).indicator
          (fun _ => ENNReal.ofReal p * ((haarO 2 (Eset A))⁻¹) ^ 2) Q := fun Q => by
        by_cases hQ : Q ∈ Eset A
        · simp only [f, if_pos hQ, Set.indicator_of_mem hQ, mul_pow,
            ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hp.le]
        · simp [f, hQ, Set.indicator_of_notMem hQ]
      simp_rw [heqQ]
      rw [lintegral_indicator (hEset_meas_A A), setLIntegral_const, sq, mul_assoc, mul_assoc,
        ENNReal.inv_mul_cancel hμA_pos.ne' hμA_ne_top, mul_one]
      refine mul_le_mul_right ?_ _
      have hinv_le : (haarO 2 (Eset A))⁻¹ ≤ (ENNReal.ofReal (t ^ (δ + ε / 4)))⁻¹ :=
        ENNReal.inv_le_inv.mpr hμA_lo
      refine hinv_le.trans_eq ?_
      rw [← ENNReal.ofReal_inv_of_pos (by positivity), Real.rpow_neg ht.le]
    calc ∫⁻ A in T, ∫⁻ Q, f (A, Q) ^ 2 ∂haarO 2 ∂volume
        ≤ ∫⁻ _A in T, ENNReal.ofReal p * ENNReal.ofReal (t ^ (-(δ + ε / 4))) ∂volume :=
          setLIntegral_mono_ae' hT (ae_of_all _ hinner)
      _ = ENNReal.ofReal (t ^ (-(δ + ε / 4))) * (ENNReal.ofReal p * volume T) := by
          rw [setLIntegral_const]; ring
      _ ≤ ENNReal.ofReal (t ^ (-(δ + ε / 4))) * ENNReal.ofReal n :=
          mul_le_mul_right ((mul_le_mul_right (measure_mono hTS) _).trans hmass) _
      _ = ENNReal.ofReal (n * t ^ (-(δ + ε / 4))) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hg_sq : ∫⁻ u, g u ^ 2 ∂μ ≤ ENNReal.ofReal B_rhs := by
    refine le_trans ?_ hsrc_bound
    rw [lintegral_prod _ (hg_meas.pow_const 2).aemeasurable,
      lintegral_lintegral_swap (hg_meas.pow_const 2).aemeasurable]
    refine lintegral_mono fun Q => ?_
    have hmp := tas_measurePreserving_backMat41 Q
    let hQ_A : Mat 4 2 → ℝ≥0∞ := T.indicator (fun A => g (A, Q) ^ 2)
    have hhQ_meas : Measurable hQ_A :=
      ((tas_comp_prodMk hg_meas measurable_id measurable_const).pow_const 2).indicator hT
    have hchange : ∫⁻ A in T, g (A, Q) ^ 2 ∂volume =
        ∫⁻ w : Mat 4 1, ∫⁻ B : E 4, hQ_A (tasBackMat41 Q w B) ∂volume ∂volume := by
      have hmf : Measurable (fun q : E 4 × Mat 4 1 => hQ_A (tasBackMat41 Q q.2 q.1)) :=
        hhQ_meas.comp (tas_backMat41_meas3 measurable_const measurable_snd measurable_fst)
      rw [← lintegral_indicator hT, ← hmp.lintegral_comp hhQ_meas,
        lintegral_prod_symm (fun q : E 4 × Mat 4 1 => hQ_A (tasBackMat41 Q q.2 q.1)) hmf.aemeasurable]
    rw [hchange]
    have hboxW_meas : MeasurableSet (box 4 1 (2 * b)) := by
      change MeasurableSet {w : Fin 1 → Fin 4 → ℝ | ∀ i j, |w i j| ≤ 2 * b}
      have he : {w : Fin 1 → Fin 4 → ℝ | ∀ i j, |w i j| ≤ 2 * b} =
          ⋂ i : Fin 1, ⋂ j : Fin 4, {w : Fin 1 → Fin 4 → ℝ | |w i j| ≤ 2 * b} := by
        ext w; simp
      rw [he]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        (isClosed_le (((continuous_apply j).comp (continuous_apply i)).abs) continuous_const).measurableSet
    let boxB : Set (E 4) := {B : E 4 | ∀ i : Fin 4, |B i| ≤ 2 * b}
    have hboxB_meas : MeasurableSet boxB := by
      have he : boxB = ⋂ i : Fin 4, {B : E 4 | |B i| ≤ 2 * b} := by ext B; simp [boxB]
      rw [he]
      exact MeasurableSet.iInter fun i =>
        (isClosed_le ((PiLp.continuous_apply 2 _ i).abs) continuous_const).measurableSet
    rw [← lintegral_indicator hboxW_meas]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ box 4 1 (2 * b)
    · rw [Set.indicator_of_mem hw, ← lintegral_indicator hboxB_meas]
      refine lintegral_mono fun B => ?_
      by_cases hB : B ∈ boxB
      · rw [Set.indicator_of_mem hB]
        by_cases hAT : tasBackMat41 Q w B ∈ T
        · by_cases hQE : Q ∈ Eset (tasBackMat41 Q w B)
          · simp only [hQ_A, Set.indicator_of_mem hAT, g, if_pos hQE, mul_pow,
              ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hp.le]
            have hp_le1 : ENNReal.ofReal p ≤ 1 := by
              simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1
            let k1 : ℤ := ⌊(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 / t⌋ + r
            have hk1 : k1 ∈ tasListedR z S
                (fun A => {Q' | ENNReal.ofReal L < tasGraphWindow z S p (d * t) A Q'})
                p d L t r Q w := by
              change k1 - r ∈ tasListed0 z S
                (fun A => {Q' | ENNReal.ofReal L < tasGraphWindow z S p (d * t) A Q'})
                p d L t Q w
              rw [show k1 - r = ⌊(rot (j := 1) Q (z (tasBackMat41 Q w B))) 1 / t⌋ by unfold k1; ring]
              exact tas_mem_listed0 ht Q w B hQE
            calc ENNReal.ofReal p * supBandField b_band t ρ Q (tasBackMat41 Q w B) k1 ^ 2
                ≤ 1 * supBandField b_band t ρ Q (tasBackMat41 Q w B) k1 ^ 2 :=
                  mul_le_mul_left hp_le1 _
              _ = if k1 ∈ tasListedR z S
                    (fun A => {Q' | ENNReal.ofReal L < tasGraphWindow z S p (d * t) A Q'})
                    p d L t r Q w then
                    ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k1 : ℝ) * t| ≤ t},
                      ENNReal.ofReal (transverseField b_band t ρ Q (tasBackMat41 Q w B) y ^ 2)
                  else 0 := by rw [one_mul, if_pos hk1, supBandField_sq_eq]
              _ ≤ ∑' k : ℤ, if k ∈ tasListedR z S
                    (fun A => {Q' | ENNReal.ofReal L < tasGraphWindow z S p (d * t) A Q'})
                    p d L t r Q w then
                    ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
                      ENNReal.ofReal (transverseField b_band t ρ Q (tasBackMat41 Q w B) y ^ 2)
                  else 0 := ENNReal.le_tsum (f := fun k : ℤ => if k ∈ tasListedR z S
                    (fun A => {Q' | ENNReal.ofReal L < tasGraphWindow z S p (d * t) A Q'})
                    p d L t r Q w then
                    ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
                      ENNReal.ofReal (transverseField b_band t ρ Q (tasBackMat41 Q w B) y ^ 2)
                  else 0) k1
          · simp [hQ_A, Set.indicator_of_mem hAT, g, hQE]
        · simp [hQ_A, Set.indicator_of_notMem hAT]
      · rw [Set.indicator_of_notMem hB]
        have hnotT : tasBackMat41 Q w B ∉ T := fun hAT =>
          hB (tas_backMat41_box_coords Q (hbox (hTS hAT))).2
        simp [hQ_A, Set.indicator_of_notMem hnotT]
    · rw [Set.indicator_of_notMem hw]
      have hzero : ∀ B : E 4, hQ_A (tasBackMat41 Q w B) = 0 := fun B => by
        have hnotT : tasBackMat41 Q w B ∉ T := fun hAT =>
          hw (tas_backMat41_box_coords Q (hbox (hTS hAT))).1
        simp [hQ_A, Set.indicator_of_notMem hnotT]
      simp [hzero]
  rw [hLHS_eq]
  refine (tas_ennreal_cs μ hf_meas hg_meas).trans ?_
  refine (mul_le_mul' hf_sq hg_sq).trans_eq ?_
  rw [mul_comm, ← ENNReal.ofReal_mul hB_nn]

private lemma tas_haar_avg {t C_cap c_sin : ℝ} (ht : 0 < t)
    (hCcap : 0 < C_cap) (hc_sin_def : c_sin = (2 * C_cap)⁻¹)
    (hsin_cap : ∀ (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (r : ℝ), 0 < r →
      haarO 2 {Q' | sinO Q Q' ≤ r} ≤ ENNReal.ofReal (C_cap * r))
    {ρ : Measure (Z 4 2)} [IsFiniteMeasure ρ]
    (A : Mat 4 2) (yA : E 2) (EA : Set (Matrix.orthogonalGroup (Fin 2) ℝ))
    (hEA_meas : MeasurableSet EA)
    {J_max : ℕ} (hJ_pos : 1 ≤ J_max)
    {δ ε : ℝ} (hμA_lo : ENNReal.ofReal (t ^ (δ + ε / 4)) < haarO 2 EA)
    (hJ_pow : (2 : ℝ)⁻¹ ^ J_max ≤ c_sin * t ^ (δ + ε / 4) / 2) :
    ENNReal.ofReal |annularField t ρ A yA| ≤
      ENNReal.ofReal (2 * (J_max : ℝ)) * (haarO 2 EA)⁻¹ *
        ((1 + ∫⁻ u : ℝ, ENNReal.ofReal ‖phiHatSchwartz u‖ ∂volume) *
          (∑ k ∈ Finset.range (J_max + 7),
            ∫⁻ Q in EA, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
              ⌊(rot (j := 1) Q yA) 1 / t⌋ ∂haarO 2) +
         ∑' r : ℤ, wShift r *
          (∑ k ∈ Finset.range (J_max + 7),
            ∫⁻ Q in EA, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
              (⌊(rot (j := 1) Q yA) 1 / t⌋ + r) ∂haarO 2)) := by
  have hcsin : 0 < c_sin := by rw [hc_sin_def]; positivity
  have hμA_pos : 0 < haarO 2 EA :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hμA_lo.le
  have hμA_ne_top : haarO 2 EA ≠ ⊤ :=
    ((measure_mono (subset_univ _)).trans_lt (by rw [tas_haar_prob.measure_univ]; exact ENNReal.one_lt_top)).ne
  let μA : ℝ := (haarO 2 EA).toReal
  have hμA_rpos : 0 < μA := ENNReal.toReal_pos hμA_pos.ne' hμA_ne_top
  have hμA_rgt : t ^ (δ + ε / 4) < μA := by
    have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hμA_ne_top).mpr hμA_lo
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hsin_meas : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Matrix.orthogonalGroup (Fin 2) ℝ =>
      sinO u.1 u.2) := by
    have heQ_c : ∀ k : Fin 2, Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => eQ Q k) := fun k => by
      change Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
        ∑ j : Fin 2, ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) k j *
        (WithLp.toLp 2 ![1, 0] : E 2) j)
      simp only [Fin.sum_univ_two]
      exact ((tas_orth_inv_entry_meas k 0).mul measurable_const).add
        ((tas_orth_inv_entry_meas k 1).mul measurable_const)
    have hth_c : ∀ k : Fin 2, Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => thetaQ Q k) := fun k => by
      change Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
        ∑ j : Fin 2, ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) k j *
        (WithLp.toLp 2 ![0, 1] : E 2) j)
      simp only [Fin.sum_univ_two]
      exact ((tas_orth_inv_entry_meas k 0).mul measurable_const).add
        ((tas_orth_inv_entry_meas k 1).mul measurable_const)
    unfold sinO
    have hinner : (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Matrix.orthogonalGroup (Fin 2) ℝ =>
        |inner ℝ (eQ u.1) (thetaQ u.2)|) =
        fun u => |eQ u.1 0 * thetaQ u.2 0 + eQ u.1 1 * thetaQ u.2 1| := by
      funext u; congr 1; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring
    rw [hinner]
    exact ((((heQ_c 0).comp measurable_fst).mul ((hth_c 0).comp measurable_snd)).add
      (((heQ_c 1).comp measurable_fst).mul ((hth_c 1).comp measurable_snd))).abs
  let GoodP : Set (Matrix.orthogonalGroup (Fin 2) ℝ × Matrix.orthogonalGroup (Fin 2) ℝ) :=
    {u | u.1 ∈ EA ∧ u.2 ∈ EA ∧ c_sin * μA < sinO u.1 u.2}
  have hGoodP_meas : MeasurableSet GoodP :=
    (hEA_meas.preimage measurable_fst).inter
      ((hEA_meas.preimage measurable_snd).inter (measurableSet_lt measurable_const hsin_meas))
  have hGoodP_lo : ENNReal.ofReal (1 / 2) * haarO 2 EA ^ 2 ≤
      ((haarO 2).prod (haarO 2)) GoodP := by
    rw [Measure.prod_apply hGoodP_meas]
    have hsec : ∀ Q ∈ EA, ENNReal.ofReal (1 / 2) * haarO 2 EA ≤
        haarO 2 (Prod.mk Q ⁻¹' GoodP) := by
      intro Q hQ
      have hbad : haarO 2 {Q' | sinO Q Q' ≤ c_sin * μA} ≤ ENNReal.ofReal (1 / 2) * haarO 2 EA := by
        refine (hsin_cap Q (c_sin * μA) (by positivity)).trans_eq ?_
        rw [← ENNReal.ofReal_toReal hμA_ne_top, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; rw [hc_sin_def]; unfold μA; field_simp
      have hcov : EA ⊆ (Prod.mk Q ⁻¹' GoodP) ∪ {Q' | sinO Q Q' ≤ c_sin * μA} := by
        intro Q' hQ'
        by_cases hgt : c_sin * μA < sinO Q Q'
        · exact Or.inl ⟨hQ, hQ', hgt⟩
        · exact Or.inr (le_of_not_gt hgt)
      have hsum := (measure_mono (μ := haarO 2) hcov).trans (measure_union_le _ _)
      have hhalf_eq : haarO 2 EA =
          ENNReal.ofReal (1 / 2) * haarO 2 EA + ENNReal.ofReal (1 / 2) * haarO 2 EA := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      have hfin_half : ENNReal.ofReal (1 / 2) * haarO 2 EA ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμA_ne_top
      have hle2 : ENNReal.ofReal (1 / 2) * haarO 2 EA + ENNReal.ofReal (1 / 2) * haarO 2 EA ≤
          haarO 2 (Prod.mk Q ⁻¹' GoodP) + ENNReal.ofReal (1 / 2) * haarO 2 EA := by
        rw [← hhalf_eq]; exact hsum.trans (add_le_add le_rfl hbad)
      exact (ENNReal.add_le_add_iff_right hfin_half).mp hle2
    calc ENNReal.ofReal (1 / 2) * haarO 2 EA ^ 2
        = ENNReal.ofReal (1 / 2) * haarO 2 EA * haarO 2 EA := by rw [sq, mul_assoc]
      _ = ∫⁻ _Q in EA, ENNReal.ofReal (1 / 2) * haarO 2 EA ∂haarO 2 :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ Q in EA, haarO 2 (Prod.mk Q ⁻¹' GoodP) ∂haarO 2 :=
          setLIntegral_mono_ae' hEA_meas (ae_of_all _ hsec)
      _ ≤ ∫⁻ Q, haarO 2 (Prod.mk Q ⁻¹' GoodP) ∂haarO 2 :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  let BinP : ℕ → Set (Matrix.orthogonalGroup (Fin 2) ℝ × Matrix.orthogonalGroup (Fin 2) ℝ) :=
    fun j => {u | u.1 ∈ EA ∧ u.2 ∈ EA ∧
      (2 : ℝ)⁻¹ ^ j / 2 ≤ sinO u.1 u.2 ∧ sinO u.1 u.2 ≤ (2 : ℝ)⁻¹ ^ j}
  have hBin_meas : ∀ j, MeasurableSet (BinP j) := fun j =>
    (hEA_meas.preimage measurable_fst).inter
      ((hEA_meas.preimage measurable_snd).inter
        ((measurableSet_le measurable_const hsin_meas).inter
          (measurableSet_le hsin_meas measurable_const)))
  have hGoodP_cov : GoodP ⊆ ⋃ j ∈ Finset.range J_max, BinP j := by
    intro u hu
    have hsin_le1 : sinO u.1 u.2 ≤ 1 := by
      unfold sinO
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_eQ]
      have hth : ‖thetaQ u.2‖ = 1 := by
        rw [← tas_norm_rot u.2 (thetaQ u.2)]
        unfold thetaQ; rw [tas_rot_inv_cancel, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
      rw [hth, mul_one]
    have hsin_gt : (2 : ℝ)⁻¹ ^ J_max < sinO u.1 u.2 := by
      have h1 : c_sin * t ^ (δ + ε / 4) / 2 < c_sin * μA := by nlinarith
      exact hJ_pow.trans_lt (h1.trans hu.2.2)
    have hex : ∃ j ∈ Finset.range J_max, (2 : ℝ)⁻¹ ^ j / 2 ≤ sinO u.1 u.2 ∧
        sinO u.1 u.2 ≤ (2 : ℝ)⁻¹ ^ j := by
      have hne : ∃ j < J_max, (2 : ℝ)⁻¹ ^ (j + 1) < sinO u.1 u.2 :=
        ⟨J_max - 1, by omega, by rwa [Nat.sub_add_cancel hJ_pos]⟩
      let j := Nat.find hne
      have hj : j < J_max ∧ (2 : ℝ)⁻¹ ^ (j + 1) < sinO u.1 u.2 := Nat.find_spec hne
      refine ⟨j, Finset.mem_range.mpr hj.1, ?_, ?_⟩
      · have hpow : (2 : ℝ)⁻¹ ^ (j + 1) = (2 : ℝ)⁻¹ ^ j / 2 := by rw [pow_succ]; ring
        linarith [hj.2]
      · cases hj_eq : j with
        | zero => simpa using hsin_le1
        | succ m =>
          have hmin := Nat.find_min hne (m := m) (by omega)
          push Not at hmin
          exact hmin (by omega)
    obtain ⟨j, hj, hlo', hhi'⟩ := hex
    exact Set.mem_biUnion hj ⟨hu.1, hu.2.1, hlo', hhi'⟩
  let S_all : ℝ≥0∞ :=
    (1 + ∫⁻ u : ℝ, ENNReal.ofReal ‖phiHatSchwartz u‖ ∂volume) *
      (∑ k ∈ Finset.range (J_max + 7),
        ∫⁻ Q in EA, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
          ⌊(rot (j := 1) Q yA) 1 / t⌋ ∂haarO 2) +
    ∑' r : ℤ, wShift r *
      (∑ k ∈ Finset.range (J_max + 7),
        ∫⁻ Q in EA, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
          (⌊(rot (j := 1) Q yA) 1 / t⌋ + r) ∂haarO 2)
  have hBin_bound : ∀ j ∈ Finset.range J_max,
      ((haarO 2).prod (haarO 2)) (BinP j) * ENNReal.ofReal |annularField t ρ A yA| ≤
        haarO 2 EA * S_all := by
    intro j hj
    have hj_lt : j < J_max := Finset.mem_range.mp hj
    have hLHS_int : ((haarO 2).prod (haarO 2)) (BinP j) * ENNReal.ofReal |annularField t ρ A yA| =
        ∫⁻ _u in BinP j, ENNReal.ofReal |annularField t ρ A yA| ∂((haarO 2).prod (haarO 2)) := by
      rw [setLIntegral_const, mul_comm]
    rw [hLHS_int]
    have hpt : ∀ u ∈ BinP j,
        ENNReal.ofReal |annularField t ρ A yA| ≤
          (1 + ∫⁻ v : ℝ, ENNReal.ofReal ‖phiHatSchwartz v‖ ∂volume) *
            (∑ k ∈ Finset.range (J_max + 7),
              supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.1 A ⌊(rot (j := 1) u.1 yA) 1 / t⌋) +
          ∑' r : ℤ, wShift r *
            (∑ k ∈ Finset.range (J_max + 7),
              supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.2 A (⌊(rot (j := 1) u.2 yA) 1 / t⌋ + r)) := by
      intro u hu
      refine (ofReal_annularField_two_angle_le_sup ht hu.2.2.1 hu.2.2.2 ρ A yA).trans ?_
      refine add_le_add (mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) _) ?_
      exact ENNReal.tsum_le_tsum fun r =>
        mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) _
    have hsub_prod : BinP j ⊆ EA ×ˢ EA := fun u hu => ⟨hu.1, hu.2.1⟩
    calc ∫⁻ _u in BinP j, ENNReal.ofReal |annularField t ρ A yA| ∂((haarO 2).prod (haarO 2))
        ≤ ∫⁻ u in BinP j,
            ((1 + ∫⁻ v : ℝ, ENNReal.ofReal ‖phiHatSchwartz v‖ ∂volume) *
              (∑ k ∈ Finset.range (J_max + 7),
                supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.1 A ⌊(rot (j := 1) u.1 yA) 1 / t⌋) +
             ∑' r : ℤ, wShift r *
              (∑ k ∈ Finset.range (J_max + 7),
                supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.2 A (⌊(rot (j := 1) u.2 yA) 1 / t⌋ + r)))
            ∂((haarO 2).prod (haarO 2)) :=
          setLIntegral_mono_ae' (hBin_meas j) (ae_of_all _ hpt)
      _ ≤ ∫⁻ u in EA ×ˢ EA,
            ((1 + ∫⁻ v : ℝ, ENNReal.ofReal ‖phiHatSchwartz v‖ ∂volume) *
              (∑ k ∈ Finset.range (J_max + 7),
                supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.1 A ⌊(rot (j := 1) u.1 yA) 1 / t⌋) +
             ∑' r : ℤ, wShift r *
              (∑ k ∈ Finset.range (J_max + 7),
                supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.2 A (⌊(rot (j := 1) u.2 yA) 1 / t⌋ + r)))
            ∂((haarO 2).prod (haarO 2)) :=
          lintegral_mono' (Measure.restrict_mono hsub_prod le_rfl) le_rfl
      _ = haarO 2 EA * S_all := by
          rw [← Measure.prod_restrict]
          have hmeas_sup_Q : ∀ (k : ℕ) (r : ℤ), Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
              supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (⌊(rot (j := 1) Q yA) 1 / t⌋ + r)) := by
            intro k r
            have hidx : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
                (⌊(rot (j := 1) Q yA) 1 / t⌋ : ℤ) + r) :=
              (Int.measurable_floor.comp ((tas_comp_prodMk tas_rot1_meas measurable_id measurable_const).div_const t)).add measurable_const
            have heq : (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
                supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A (⌊(rot (j := 1) Q yA) 1 / t⌋ + r)) =
                fun Q => ∑' m : ℤ, if (⌊(rot (j := 1) Q yA) 1 / t⌋ + r) = m then
                  supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A m else 0 := by
              funext Q; rw [tsum_eq_single (⌊(rot (j := 1) Q yA) 1 / t⌋ + r)]
              · simp
              · intro m hm; simp [Ne.symm hm]
            rw [heq]
            refine tas_measurable_ennreal_tsum fun m => Measurable.ite (hidx (measurableSet_singleton m))
              (tas_comp_prodMk (supBandField_measurable ht ρ m) measurable_id measurable_const) measurable_const
          have hm1 : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Matrix.orthogonalGroup (Fin 2) ℝ =>
              (1 + ∫⁻ v : ℝ, ENNReal.ofReal ‖phiHatSchwartz v‖ ∂volume) *
                ∑ k ∈ Finset.range (J_max + 7),
                  supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.1 A ⌊(rot (j := 1) u.1 yA) 1 / t⌋) :=
            measurable_const.mul (Finset.measurable_sum _ fun k _ => by
              have h0 : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
                  supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A ⌊(rot (j := 1) Q yA) 1 / t⌋) := by
                simpa using hmeas_sup_Q k 0
              exact h0.comp measurable_fst)
          have hm2 : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Matrix.orthogonalGroup (Fin 2) ℝ =>
              ∑' r : ℤ, wShift r * ∑ k ∈ Finset.range (J_max + 7),
                supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.2 A (⌊(rot (j := 1) u.2 yA) 1 / t⌋ + r)) :=
            tas_measurable_ennreal_tsum fun r => measurable_const.mul
              (Finset.measurable_sum _ fun k _ => (hmeas_sup_Q k r).comp measurable_snd)
          rw [lintegral_add_left hm1, lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
          have hI1 : ∫⁻ Q in EA, ∫⁻ _Q' in EA,
              (1 + ∫⁻ v : ℝ, ENNReal.ofReal ‖phiHatSchwartz v‖ ∂volume) *
                ∑ k ∈ Finset.range (J_max + 7),
                  supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A ⌊(rot (j := 1) Q yA) 1 / t⌋
              ∂haarO 2 ∂haarO 2 =
              haarO 2 EA * ((1 + ∫⁻ v : ℝ, ENNReal.ofReal ‖phiHatSchwartz v‖ ∂volume) *
                ∑ k ∈ Finset.range (J_max + 7),
                  ∫⁻ Q in EA, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
                    ⌊(rot (j := 1) Q yA) 1 / t⌋ ∂haarO 2) := by
            simp_rw [setLIntegral_const, lintegral_mul_const' _ _ hμA_ne_top,
              lintegral_const_mul' _ _ tas_Wphi_lt_top.ne]
            rw [tas_lintegral_finset_sum _ fun k _ => by simpa using hmeas_sup_Q k 0]
            ring
          have hI2 : ∫⁻ _Q in EA, ∫⁻ Q' in EA,
              ∑' r : ℤ, wShift r * ∑ k ∈ Finset.range (J_max + 7),
                supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (⌊(rot (j := 1) Q' yA) 1 / t⌋ + r)
              ∂haarO 2 ∂haarO 2 =
              haarO 2 EA * ∑' r : ℤ, wShift r *
                ∑ k ∈ Finset.range (J_max + 7),
                  ∫⁻ Q' in EA, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A
                    (⌊(rot (j := 1) Q' yA) 1 / t⌋ + r) ∂haarO 2 := by
            rw [setLIntegral_const, mul_comm]
            congr 1
            rw [lintegral_tsum (f := fun r Q' => wShift r * ∑ k ∈ Finset.range (J_max + 7),
              supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q' A (⌊(rot (j := 1) Q' yA) 1 / t⌋ + r))
              fun r => (measurable_const.mul
                (Finset.measurable_sum _ fun k _ => hmeas_sup_Q k r)).aemeasurable]
            refine tsum_congr fun r => ?_
            have hwr_ne : wShift r ≠ ⊤ :=
              ne_of_lt (lt_of_le_of_lt (ENNReal.le_tsum (f := wShift) r) tsum_wShift_lt_top)
            rw [lintegral_const_mul' _ _ hwr_ne,
              tas_lintegral_finset_sum _ fun k _ => hmeas_sup_Q k r]
          rw [hI1, hI2, mul_add]
  have hmul_bound : ENNReal.ofReal (1 / 2) * haarO 2 EA ^ 2 * ENNReal.ofReal |annularField t ρ A yA| ≤
      ENNReal.ofReal (J_max : ℝ) * haarO 2 EA * S_all := by
    calc ENNReal.ofReal (1 / 2) * haarO 2 EA ^ 2 * ENNReal.ofReal |annularField t ρ A yA|
        ≤ ((haarO 2).prod (haarO 2)) GoodP * ENNReal.ofReal |annularField t ρ A yA| :=
          mul_le_mul_left hGoodP_lo _
      _ ≤ ((haarO 2).prod (haarO 2)) (⋃ j ∈ Finset.range J_max, BinP j) *
            ENNReal.ofReal |annularField t ρ A yA| :=
          mul_le_mul_left (measure_mono hGoodP_cov) _
      _ ≤ (∑ j ∈ Finset.range J_max, ((haarO 2).prod (haarO 2)) (BinP j)) *
            ENNReal.ofReal |annularField t ρ A yA| :=
          mul_le_mul_left (measure_biUnion_finset_le _ _) _
      _ = ∑ j ∈ Finset.range J_max,
            ((haarO 2).prod (haarO 2)) (BinP j) * ENNReal.ofReal |annularField t ρ A yA| :=
          Finset.sum_mul ..
      _ ≤ ∑ _j ∈ Finset.range J_max, haarO 2 EA * S_all := Finset.sum_le_sum hBin_bound
      _ = ENNReal.ofReal (J_max : ℝ) * haarO 2 EA * S_all := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_natCast, mul_assoc]
  have hfactor : ENNReal.ofReal 2 * ((haarO 2 EA)⁻¹) ^ 2 *
      (ENNReal.ofReal (1 / 2) * haarO 2 EA ^ 2) = 1 := by
    have h2half : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hinv : ((haarO 2 EA)⁻¹) ^ 2 * haarO 2 EA ^ 2 = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel hμA_pos.ne' hμA_ne_top, one_pow]
    calc ENNReal.ofReal 2 * ((haarO 2 EA)⁻¹) ^ 2 *
          (ENNReal.ofReal (1 / 2) * haarO 2 EA ^ 2)
        = (ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2)) *
            (((haarO 2 EA)⁻¹) ^ 2 * haarO 2 EA ^ 2) := by ring
      _ = 1 := by rw [h2half, hinv, one_mul]
  have hmul2 := mul_le_mul_right hmul_bound (ENNReal.ofReal 2 * ((haarO 2 EA)⁻¹) ^ 2)
  rw [← mul_assoc, hfactor, one_mul] at hmul2
  refine hmul2.trans_eq ?_
  have hcancel1 : ((haarO 2 EA)⁻¹) ^ 2 * haarO 2 EA = (haarO 2 EA)⁻¹ := by
    rw [sq, mul_assoc, ENNReal.inv_mul_cancel hμA_pos.ne' hμA_ne_top, mul_one]
  have h2J : ENNReal.ofReal 2 * ENNReal.ofReal (J_max : ℝ) = ENNReal.ofReal (2 * (J_max : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
  calc ENNReal.ofReal 2 * ((haarO 2 EA)⁻¹) ^ 2 *
        (ENNReal.ofReal (J_max : ℝ) * haarO 2 EA * S_all)
      = (ENNReal.ofReal 2 * ENNReal.ofReal (J_max : ℝ)) *
          (((haarO 2 EA)⁻¹) ^ 2 * haarO 2 EA) * S_all := by ring
    _ = _ := by rw [h2J, hcancel1]

private lemma tas_polylog_and_bmin {c_sin c_low A_log C_log t δ ε : ℝ}
    (hcsin : 0 < c_sin) (hclow_def : c_low = min (1 / 64) (c_sin / 256))
    (hAlog_def : A_log = 20 / Real.log 2 + 20 * (|Real.log (2 / c_sin)| / Real.log 2 + 10))
    (hClog_def : C_log = (64 / ε) ^ 4 * A_log ^ 4)
    (ht : 0 < t) (ht2 : t < 1 / 2) (hδ : 0 ≤ δ) (hδ2 : δ < 2)
    (hε : 0 < ε) (hε' : ε ≤ 0.001) (k_max : ℕ)
    (hk_lt : k_max < (Nat.ceil (-(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2)) + 1) + 7) :
    let J_max : ℕ := Nat.ceil (-(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2)) + 1
    c_low * t ^ (δ + ε / 4) ≤ 2 * (2 : ℝ)⁻¹ ^ k_max ∧
      (2 * (J_max : ℝ) * ((J_max + 7 : ℕ) : ℝ)) ^ 2 ≤ 4 * C_log * t ^ (-ε / 4) := by
  intro J_max
  have hclow : 0 < c_low := by rw [hclow_def]; exact lt_min (by norm_num) (by positivity)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAlog : 0 < A_log := by rw [hAlog_def]; positivity
  refine ⟨?_, ?_⟩
  · have hpow_ge : (2 : ℝ)⁻¹ ^ (J_max + 6) ≤ (2 : ℝ)⁻¹ ^ k_max :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hJ6 : 2 * (2 : ℝ)⁻¹ ^ (J_max + 6) = (2 : ℝ)⁻¹ ^ J_max / 32 := by
      rw [pow_add]; norm_num; ring
    by_cases hbig : 1 ≤ c_sin * t ^ (δ + ε / 4) / 2
    · have hneg : -(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2) ≤ 0 := by
        have hln : 0 ≤ Real.log (c_sin * t ^ (δ + ε / 4) / 2) := Real.log_nonneg hbig
        have : 0 ≤ Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2 := div_nonneg hln hl2.le
        linarith
      have hJ1 : J_max = 1 := by unfold J_max; rw [Nat.ceil_eq_zero.mpr hneg]
      have ht_le1 : t ^ (δ + ε / 4) ≤ 1 :=
        Real.rpow_le_one ht.le (by linarith) (by positivity)
      calc c_low * t ^ (δ + ε / 4)
          ≤ (1 / 64 : ℝ) * 1 := by
            rw [hclow_def]
            exact mul_le_mul (min_le_left _ _) ht_le1 (by positivity) (by norm_num)
        _ = (2 : ℝ)⁻¹ ^ J_max / 32 := by rw [hJ1]; norm_num
        _ = 2 * (2 : ℝ)⁻¹ ^ (J_max + 6) := hJ6.symm
        _ ≤ 2 * (2 : ℝ)⁻¹ ^ k_max := by linarith
    · push Not at hbig
      have harg_pos : 0 < c_sin * t ^ (δ + ε / 4) / 2 := by positivity
      have hpos_x : 0 < -(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2) := by
        have : Real.log (c_sin * t ^ (δ + ε / 4) / 2) < 0 := Real.log_neg harg_pos hbig
        have : Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2 < 0 := div_neg_of_neg_of_pos this hl2
        linarith
      have hceil_lt : (J_max : ℝ) ≤ -(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2) + 2 := by
        unfold J_max; push_cast
        linarith [Nat.ceil_lt_add_one hpos_x.le]
      have hlog : Real.log (c_sin * t ^ (δ + ε / 4) / 8) ≤ Real.log ((2 : ℝ)⁻¹ ^ J_max) := by
        rw [Real.log_pow, Real.log_inv]
        have h1 : (J_max : ℝ) * Real.log 2 ≤ -Real.log (c_sin * t ^ (δ + ε / 4) / 2) + 2 * Real.log 2 := by
          have := mul_le_mul_of_nonneg_right hceil_lt hl2.le
          rw [add_mul, neg_mul, div_mul_cancel₀ _ hl2.ne'] at this
          exact this
        have h8 : Real.log (c_sin * t ^ (δ + ε / 4) / 8) =
            Real.log (c_sin * t ^ (δ + ε / 4) / 2) - 2 * Real.log 2 := by
          rw [show c_sin * t ^ (δ + ε / 4) / 8 = (c_sin * t ^ (δ + ε / 4) / 2) / 2 ^ 2 by ring,
            Real.log_div harg_pos.ne' (by positivity), Real.log_pow]
          push_cast; ring
        linarith
      have h8_le := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
      calc c_low * t ^ (δ + ε / 4)
          ≤ (c_sin / 256) * t ^ (δ + ε / 4) := by
            rw [hclow_def]
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (c_sin * t ^ (δ + ε / 4) / 8) / 32 := by ring
        _ ≤ (2 : ℝ)⁻¹ ^ J_max / 32 := by linarith
        _ = 2 * (2 : ℝ)⁻¹ ^ (J_max + 6) := hJ6.symm
        _ ≤ 2 * (2 : ℝ)⁻¹ ^ k_max := by linarith
  · have hlogt : Real.log 2 ≤ Real.log t⁻¹ := by
      rw [Real.log_inv]
      have : Real.log t < -Real.log 2 := by
        rw [← Real.log_inv]; exact Real.log_lt_log ht (by linarith)
      linarith
    have hlogt_pos : 0 < Real.log t⁻¹ := lt_of_lt_of_le hl2 hlogt
    have hJ_upper : (J_max : ℝ) + 7 ≤ A_log * Real.log t⁻¹ := by
      have harg_pos : 0 < c_sin * t ^ (δ + ε / 4) / 2 := by positivity
      have h1 : -(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2) ≤
          (δ + ε / 4) * Real.log t⁻¹ / Real.log 2 + |Real.log (2 / c_sin)| / Real.log 2 := by
        have hlog_eq : -Real.log (c_sin * t ^ (δ + ε / 4) / 2) =
            (δ + ε / 4) * Real.log t⁻¹ + Real.log (2 / c_sin) := by
          rw [show c_sin * t ^ (δ + ε / 4) / 2 = (2 / c_sin)⁻¹ * t ^ (δ + ε / 4) by field_simp,
            Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_rpow ht, Real.log_inv]
          ring
        rw [← neg_div, hlog_eq, add_div]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (le_abs_self _) hl2.le)
      have hceil_le : (J_max : ℝ) ≤ max 0 (-(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2)) + 2 := by
        unfold J_max; push_cast
        by_cases hnn : 0 ≤ -(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2)
        · rw [max_eq_right hnn]; linarith [Nat.ceil_lt_add_one hnn]
        · push Not at hnn; rw [max_eq_left hnn.le, Nat.ceil_eq_zero.mpr hnn.le]; norm_num
      have hδε : δ + ε / 4 ≤ 3 := by linarith
      have hmax_le : max 0 (-(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2)) ≤
          3 * Real.log t⁻¹ / Real.log 2 + |Real.log (2 / c_sin)| / Real.log 2 := by
        refine max_le (by positivity) (h1.trans (add_le_add ?_ le_rfl))
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hδε hlogt_pos.le) hl2.le
      have h1_le : (1 : ℝ) ≤ Real.log t⁻¹ / Real.log 2 := (one_le_div hl2).mpr hlogt
      have h2 : (J_max : ℝ) + 7 ≤ (3 / Real.log 2 + (|Real.log (2 / c_sin)| / Real.log 2 + 9) / Real.log 2) * Real.log t⁻¹ := by
        have hstep : (|Real.log (2 / c_sin)| / Real.log 2 + 9) * 1 ≤
            (|Real.log (2 / c_sin)| / Real.log 2 + 9) * (Real.log t⁻¹ / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
        have hstep2 : (J_max : ℝ) + 7 ≤ 3 * Real.log t⁻¹ / Real.log 2 + (|Real.log (2 / c_sin)| / Real.log 2 + 9) := by
          linarith
        calc (J_max : ℝ) + 7
            ≤ 3 * Real.log t⁻¹ / Real.log 2 + (|Real.log (2 / c_sin)| / Real.log 2 + 9) * (Real.log t⁻¹ / Real.log 2) := by
              linarith
          _ = (3 / Real.log 2 + (|Real.log (2 / c_sin)| / Real.log 2 + 9) / Real.log 2) * Real.log t⁻¹ := by ring
      have hl2_ge : 1 / 2 ≤ Real.log 2 := by have h1' := Real.log_two_gt_d9; linarith
      have hinv2 : (Real.log 2)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hl2 (by norm_num)]; linarith
      have hcoeff : 3 / Real.log 2 + (|Real.log (2 / c_sin)| / Real.log 2 + 9) / Real.log 2 ≤ A_log := by
        rw [hAlog_def]
        have hnn_log : 0 ≤ |Real.log (2 / c_sin)| / Real.log 2 := by positivity
        have hdiv : (|Real.log (2 / c_sin)| / Real.log 2 + 9) / Real.log 2 ≤
            2 * (|Real.log (2 / c_sin)| / Real.log 2 + 9) := by
          rw [div_eq_mul_inv, mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left hinv2 (by linarith)
        have h3 : 3 / Real.log 2 ≤ 20 / Real.log 2 :=
          div_le_div_of_nonneg_right (by norm_num) hl2.le
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right hcoeff hlogt_pos.le)
    have hexp_log : Real.log t⁻¹ ≤ (16 / ε) * Real.exp ((ε / 16) * Real.log t⁻¹) := by
      have hx := Real.add_one_le_exp ((ε / 16) * Real.log t⁻¹)
      have h1 : (ε / 16) * Real.log t⁻¹ ≤ Real.exp ((ε / 16) * Real.log t⁻¹) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16 / ε by positivity)
      have hcancel : (16 / ε) * ((ε / 16) * Real.log t⁻¹) = Real.log t⁻¹ := by field_simp
      linarith
    have hpow4 : (Real.log t⁻¹) ^ 4 ≤ (16 / ε) ^ 4 * t ^ (-ε / 4) := by
      have h1 := pow_le_pow_left₀ hlogt_pos.le hexp_log 4
      rw [mul_pow, ← Real.exp_natCast_mul] at h1
      refine h1.trans_eq ?_
      congr 1
      rw [Real.rpow_def_of_pos ht, Real.log_inv]
      congr 1; push_cast; ring
    have hJ4 : (2 * (J_max : ℝ) * ((J_max + 7 : ℕ) : ℝ)) ^ 2 ≤ 4 * ((J_max : ℝ) + 7) ^ 4 := by
      have hle : (J_max : ℝ) ≤ (J_max : ℝ) + 7 := by linarith
      have hcast : ((J_max + 7 : ℕ) : ℝ) = (J_max : ℝ) + 7 := by push_cast; ring
      rw [hcast]
      have hnn : 0 ≤ (J_max : ℝ) + 7 := by positivity
      have hsq : ((J_max : ℝ) * ((J_max : ℝ) + 7)) ^ 2 ≤ (((J_max : ℝ) + 7) ^ 2) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [sq]; exact mul_le_mul_of_nonneg_right hle hnn
      nlinarith
    calc (2 * (J_max : ℝ) * ((J_max + 7 : ℕ) : ℝ)) ^ 2
        ≤ 4 * ((J_max : ℝ) + 7) ^ 4 := hJ4
      _ ≤ 4 * (A_log * Real.log t⁻¹) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hJ_upper 4) (by norm_num)
      _ = 4 * A_log ^ 4 * (Real.log t⁻¹) ^ 4 := by ring
      _ ≤ 4 * A_log ^ 4 * ((16 / ε) ^ 4 * t ^ (-ε / 4)) :=
          mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ ≤ 4 * C_log * t ^ (-ε / 4) := by
          rw [hClog_def]
          have h16 : (16 / ε) ^ 4 ≤ (64 / ε) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε.le) 4
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16
            (show 0 ≤ 4 * A_log ^ 4 by positivity)) (by positivity : 0 ≤ t ^ (-ε / 4))
          linarith

/-- Main two-angle transverse reduction: proves `graph_fourier_transverse` directly from
`HasTransverseSource`. -/
theorem graph_fourier_transverse_of_source {R b K s ε : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hε : 0 < ε) (hε' : ε ≤ 0.001)
    (d D : ℝ) (hd : 1 ≤ d) (hD : 0 < D)
    (hSrc : ∀ (C_list C_dom : ℝ), 0 < C_list → 0 < C_dom →
      HasTransverseSource R b K s C_list C_dom) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K → (ρ univ).toReal ≤ K →
        ∀ t σ : ℝ, 0 < t → t < 1 / 2 → 0 ≤ σ → 0.389 * σ < 2 →
          K * t ^ 2 < (ρ univ).toReal * (t ^ σ) ^ (0.389 : ℝ) →
          ∀ (z : Mat 4 2 → E 2) (S T : Set (Mat 4 2)) (p δ : ℝ),
            Measurable z → (Set.range z).Finite →
            MeasurableSet S → S ⊆ box 4 2 b →
            MeasurableSet T → T ⊆ S →
            0 < p → p ≤ 1 → 0 ≤ δ →
            ENNReal.ofReal p * volume S ≤ ENNReal.ofReal ((ρ univ).toReal * t ^ σ) →
            let m := (ρ univ).toReal
            let n := m * t ^ σ
            let a := 0.5 + 0.222 * σ
            let L := t ^ (a - δ)
            let I := tasGraphPairing ρ t p z T
            L < 1 →
            (∀ A ∈ S, haarO 2 {Q | ENNReal.ofReal L <
              tasGraphWindow z S p (d * t) A Q} ≤ ENNReal.ofReal (D * t ^ δ)) →
            (∀ A ∈ T, ENNReal.ofReal (t ^ (δ + ε / 4)) <
              haarO 2 {Q | ENNReal.ofReal L <
                tasGraphWindow z S p (d * t / 4) A Q}) →
            ∃ β : ℝ, 0 ≤ β ∧ β ≤ δ + ε / 4 ∧
              I ^ 2 ≤ ENNReal.ofReal
                (C ^ 2 * (m * n) * t ^ (tasGraphBandPower s σ δ β - 1.5 * ε)) := by
  classical
  obtain ⟨C_cap, hCcap, hsin_cap⟩ := haarO_small_sinO
  let c_sin : ℝ := (2 * C_cap)⁻¹
  have hcsin : 0 < c_sin := by unfold c_sin; positivity
  let C_d : ℝ := 2 * (Nat.ceil (d / 4 + 1) : ℝ) + 3
  have hCd : 0 < C_d := by unfold C_d; positivity
  let volB : ℝ := (4 * b) ^ 4
  have hvolB : 0 < volB := by unfold volB; positivity
  obtain ⟨C_src, hCsrc, hSrc_app⟩ := hSrc (C_d * volB) C_d (by positivity) hCd
  let W_phi : ℝ := (1 + ∫⁻ u : ℝ, ENNReal.ofReal ‖phiHatSchwartz u‖ ∂volume).toReal
  let W_shift : ℝ := (∑' r : ℤ, wShift r).toReal
  have hWphi_lt := tas_Wphi_lt_top
  have hWphi_pos : 0 < W_phi := ENNReal.toReal_pos (by simp) hWphi_lt.ne
  have hWshift_nn : 0 ≤ W_shift := ENNReal.toReal_nonneg
  have hWshift_ne_top : (∑' r : ℤ, wShift r) ≠ ⊤ := tsum_wShift_lt_top.ne
  let A_log : ℝ := 20 / Real.log 2 + 20 * (|Real.log (2 / c_sin)| / Real.log 2 + 10)
  have hAlog : 0 < A_log := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold A_log; positivity
  let C_log : ℝ := (64 / ε) ^ 4 * A_log ^ 4
  have hClog : 0 < C_log := by unfold C_log; positivity
  let c_low : ℝ := min (1 / 64) (c_sin / 256)
  have hclow : 0 < c_low := lt_min (by norm_num) (by positivity)
  have hclow1 : c_low ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let Q_star : ℝ := 2.98 + 2.77 * (s - 2)
  have hQstar : 7.12 ≤ Q_star := by unfold Q_star; linarith
  have hQstar_pos : 0 < Q_star := by linarith
  let exp_b : ℝ := (2 - s) + (1 - (s - 1) / Q_star)
  have hexp_b_neg : exp_b < 0 := by
    unfold exp_b
    have h1 : (s - 1) / Q_star > 0 := div_pos (by linarith) hQstar_pos
    linarith
  have hexp_b_lo : -1 ≤ exp_b := by
    unfold exp_b
    have h1 : (s - 1) / Q_star ≤ 0.5 := by rw [div_le_iff₀ hQstar_pos]; linarith
    linarith
  let C_clamp : ℝ := max (2 ^ (1 : ℝ)) (c_low ^ (-1 : ℝ))
  have hCclamp : 0 < C_clamp := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_D : ℝ := max 1 (D ^ (1 - 1 / Q_star))
  have hCD_pos : 0 < C_D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_tot : ℝ := Real.sqrt (16 * (W_phi + W_shift) ^ 2 * C_log * C_src * C_D * C_clamp)
  have hCtot : 0 < C_tot := by unfold C_tot; positivity
  refine ⟨C_tot, hCtot, ?_⟩
  intro ρ _ hsupp hfr hm t σ ht ht2 hσ hσ' hreg z S T p δ hz hfin hS hbox hT hTS hp hp1 hδ hmass
  intro m n a L I hL_lt hup hlo
  have hL_pos : 0 < L := by unfold L; positivity
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hn0 : 0 ≤ n := by unfold n; positivity
  by_cases hm_zero : m = 0
  · refine ⟨0, le_rfl, by positivity, ?_⟩
    have hρ0 : ρ = 0 := by
      have hne : ρ univ ≠ ⊤ := measure_ne_top ρ univ
      have h0 : ρ univ = 0 := (ENNReal.toReal_eq_zero_iff _).mp hm_zero |>.resolve_right hne
      exact Measure.measure_univ_eq_zero.mp h0
    have hI0 : I = 0 := by
      unfold I tasGraphPairing
      have hann0 : ∀ A, annularField t ρ A (z A) = 0 := fun A => by
        unfold annularField charFun; simp [hρ0]
      simp [hann0]
    simp [hI0]
  have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm_zero)
  have hn_pos : 0 < n := by unfold n; positivity
  have hσ_lt6 : σ < 6 := by linarith
  have ha_lt2 : a < 2 := by unfold a; linarith
  have hδ_lt2 : δ < 2 := by
    by_contra hge
    push Not at hge
    have hle0 : a - δ ≤ 0 := by linarith
    have h1 : 1 ≤ L := by
      unfold L
      calc (1 : ℝ) = t ^ (0 : ℝ) := (Real.rpow_zero t).symm
        _ ≤ t ^ (a - δ) := Real.rpow_le_rpow_of_exponent_ge ht (by linarith) hle0
    linarith
  let Qual : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    fun A => {Q | ENNReal.ofReal L < tasGraphWindow z S p (d * t) A Q}
  let Eset : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    fun A => {Q | ENNReal.ofReal L < tasGraphWindow z S p (d * t / 4) A Q}
  have hQual_meas : MeasurableSet {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ | u.2 ∈ Qual u.1} :=
    measurableSet_lt measurable_const (tas_graphWindow_measurable hz hS p (d * t))
  have hEset_meas : MeasurableSet {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ | u.2 ∈ Eset u.1} :=
    measurableSet_lt measurable_const (tas_graphWindow_measurable hz hS p (d * t / 4))
  have hEset_meas_A : ∀ A, MeasurableSet (Eset A) := fun A =>
    tas_preimage_prodMk hEset_meas measurable_const measurable_id
  have hμE_meas : Measurable (fun A : Mat 4 2 => haarO 2 (Eset A)) :=
    tas_section_meas (haarO 2) hEset_meas
  let H_eff : ℝ := min 1 (D * t ^ δ)
  have hH_pos : 0 < H_eff := lt_min one_pos (by positivity)
  have hH_le1 : H_eff ≤ 1 := min_le_left _ _
  have hQual_H : ∀ A ∈ S, haarO 2 (Qual A) ≤ ENNReal.ofReal H_eff := fun A hA => by
    unfold H_eff
    by_cases h1 : 1 ≤ D * t ^ δ
    · rw [min_eq_left h1, ENNReal.ofReal_one, ← tas_haar_prob.measure_univ]
      exact measure_mono (subset_univ _)
    · push Not at h1
      rw [min_eq_right h1.le]
      exact hup A hA
  let J_max : ℕ := Nat.ceil (-(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2)) + 1
  have hJ_pos : 1 ≤ J_max := by unfold J_max; omega
  have hJ_pow : (2 : ℝ)⁻¹ ^ J_max ≤ c_sin * t ^ (δ + ε / 4) / 2 := by
    have harg_pos : 0 < c_sin * t ^ (δ + ε / 4) / 2 := by positivity
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hceil : -(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2) ≤ (J_max : ℝ) := by
      unfold J_max; push_cast
      linarith [Nat.le_ceil (-(Real.log (c_sin * t ^ (δ + ε / 4) / 2) / Real.log 2))]
    have hlog : Real.log ((2 : ℝ)⁻¹ ^ J_max) ≤ Real.log (c_sin * t ^ (δ + ε / 4) / 2) := by
      rw [Real.log_pow, Real.log_inv]
      have h1 : -(Real.log (c_sin * t ^ (δ + ε / 4) / 2)) ≤ (J_max : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hceil hl2.le
        rwa [neg_mul, div_mul_cancel₀ _ hl2.ne'] at this
      linarith
    exact (Real.log_le_log_iff (by positivity) harg_pos).mp hlog
  let B_val : ℕ → ℝ := fun k =>
    let b_band := 2 * (2 : ℝ)⁻¹ ^ k
    (C_src * b_band ^ (2 - s) * t ^ (s - 3) * L⁻¹ * H_eff * m *
      (t ^ σ) ^ (0.444 : ℝ) * b_band ^ (1 - (s - 1) / Q_star) * H_eff ^ (-(1 / Q_star))) *
      (n * t ^ (-(δ + ε / 4)))
  have hB_nn : ∀ k, 0 ≤ B_val k := fun k => by unfold B_val; positivity
  obtain ⟨k_max, hk_mem, hk_max⟩ := Finset.exists_max_image (Finset.range (J_max + 7)) B_val
    (Finset.nonempty_range_iff.mpr (by omega))
  have hB_single : ∀ (k : ℕ) (hk : k ∈ Finset.range (J_max + 7)) (r : ℤ),
      ∫⁻ A in T, ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
        ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
          (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) ∂haarO 2 ∂volume ≤
      ENNReal.ofReal (Real.sqrt (B_val k_max)) := by
    intro k hk r
    have hbb0 : 0 < 2 * (2 : ℝ)⁻¹ ^ k := by positivity
    have hbb2 : 2 * (2 : ℝ)⁻¹ ^ k ≤ 2 := by
      have : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hsrc_b := hSrc_app ρ hsupp hfr hm t σ L H_eff (2 * (2 : ℝ)⁻¹ ^ k) ht ht2 hσ hL_pos hL_lt.le
      hH_pos hH_le1 hbb0 hbb2 S p Qual (tasListedR z S Qual p d L t r) hS hbox hp hp1 hmass
      hQual_meas hQual_H
      (fun j => tas_listed0_meas hz hS hQual_meas p d L t (j - r))
      (fun Q w => (tas_listedR_fin_ncard hb hp hp1 hL_pos ht hz hS hbox hQual_meas r Q w).1)
      (fun Q w => (tas_listedR_fin_ncard hb hp hp1 hL_pos ht hz hS hbox hQual_meas r Q w).2)
      (fun G hG => tas_listedR_dom hb hp hp1 hL_pos ht hz hS hbox hQual_meas r G hG)
    have hsq0 := tas_band_cs hb ht hp hp1 (by positivity) ρ hz hS hbox hT hTS hmass hδ hε r hlo hsrc_b
    have hsq : (∫⁻ A in T, ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
        ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
          (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) ∂haarO 2 ∂volume) ^ 2 ≤
        ENNReal.ofReal (B_val k_max) :=
      hsq0.trans (ENNReal.ofReal_le_ofReal (hk_max k hk))
    have hne : (∫⁻ A in T, ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
        ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
          (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) ∂haarO 2 ∂volume) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.top_pow (by norm_num : 2 ≠ 0)] at hsq
      exact absurd (top_le_iff.mp hsq) ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hne] at hsq ⊢
    rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg] at hsq
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (hB_nn k_max)] at hreal
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hreal)
  have hI_le : I ≤ ENNReal.ofReal (2 * (J_max : ℝ) * ((J_max + 7 : ℕ) : ℝ) *
      (W_phi + W_shift) * Real.sqrt (B_val k_max)) := by
    unfold I tasGraphPairing
    have h1 : ENNReal.ofReal p * ∫⁻ A in T, ENNReal.ofReal |annularField t ρ A (z A)| ∂volume ≤
        ENNReal.ofReal (2 * (J_max : ℝ)) *
          ((1 + ∫⁻ v : ℝ, ENNReal.ofReal ‖phiHatSchwartz v‖ ∂volume) *
            (∑ k ∈ Finset.range (J_max + 7),
              ∫⁻ A in T, ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
                ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
                  (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + 0) ∂haarO 2 ∂volume) +
           ∑' r : ℤ, wShift r *
            (∑ k ∈ Finset.range (J_max + 7),
              ∫⁻ A in T, ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
                ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
                  (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) ∂haarO 2 ∂volume)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hstep1 : ∫⁻ A in T, ENNReal.ofReal p * ENNReal.ofReal |annularField t ρ A (z A)| ∂volume ≤
          ∫⁻ A in T, ENNReal.ofReal (2 * (J_max : ℝ)) *
            ((1 + ∫⁻ v : ℝ, ENNReal.ofReal ‖phiHatSchwartz v‖ ∂volume) *
              (∑ k ∈ Finset.range (J_max + 7),
                ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
                  ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
                    (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + 0) ∂haarO 2) +
             ∑' r : ℤ, wShift r *
              (∑ k ∈ Finset.range (J_max + 7),
                ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
                  ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
                    (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) ∂haarO 2)) ∂volume := by
        refine setLIntegral_mono_ae' hT (ae_of_all _ fun A hA => ?_)
        have havg := tas_haar_avg (ρ := ρ) ht hCcap rfl hsin_cap A (z A) (Eset A)
          (hEset_meas_A A) hJ_pos (hlo A hA) hJ_pow
        refine (mul_le_mul_right havg _).trans_eq ?_
        simp only [add_zero]
        let cA : ℝ≥0∞ := ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹
        have hcA : ENNReal.ofReal p * (ENNReal.ofReal (2 * (J_max : ℝ)) * (haarO 2 (Eset A))⁻¹) =
            ENNReal.ofReal (2 * (J_max : ℝ)) * cA := by unfold cA; ring
        rw [← mul_assoc, hcA, mul_assoc]
        congr 1
        rw [mul_add]
        congr 1
        · rw [mul_left_comm cA, Finset.mul_sum]
        · rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun r => ?_
          rw [mul_left_comm cA, Finset.mul_sum]
      refine hstep1.trans_eq ?_
      have hterm_meas : ∀ (k : ℕ) (r : ℤ), Measurable (fun A : Mat 4 2 =>
          ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
            ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
              (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) ∂haarO 2) := by
        intro k r
        have hidx : Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
            (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ : ℤ) + r) :=
          (Int.measurable_floor.comp ((tas_comp_prodMk tas_rot1_meas measurable_snd (hz.comp measurable_fst)).div_const t)).add measurable_const
        have hsup : Measurable (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
            if u.2 ∈ Eset u.1 then supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.2 u.1
              (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ + r) else 0) := by
          refine Measurable.ite hEset_meas ?_ measurable_const
          have heq : (fun u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ =>
              supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.2 u.1 (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ + r)) =
              fun u => ∑' m : ℤ, if (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ + r) = m then
                supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ u.2 u.1 m else 0 := by
            funext u; rw [tsum_eq_single (⌊(rot (j := 1) u.2 (z u.1)) 1 / t⌋ + r)]
            · simp
            · intro m hm; simp [Ne.symm hm]
          rw [heq]
          refine tas_measurable_ennreal_tsum fun m => Measurable.ite (hidx (measurableSet_singleton m))
            (tas_comp_prodMk (supBandField_measurable ht ρ m) measurable_snd measurable_fst) measurable_const
        have hintQ : Measurable (fun A : Mat 4 2 =>
            ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
              (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) ∂haarO 2) := by
          have heq : (fun A : Mat 4 2 => ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
              (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) ∂haarO 2) =
              fun A => ∫⁻ Q, (if Q ∈ Eset A then supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
                (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) else 0) ∂haarO 2 := by
            funext A; rw [← lintegral_indicator (hEset_meas_A A)]
            refine lintegral_congr fun Q => by by_cases hQ : Q ∈ Eset A <;> simp [Set.indicator, hQ]
          rw [heq]
          exact hsup.lintegral_prod_right'
        exact (measurable_const.mul hμE_meas.inv).mul hintQ
      rw [lintegral_const_mul' (ENNReal.ofReal (2 * (J_max : ℝ))) _ ENNReal.ofReal_ne_top]
      congr 1
      have hm_sum0 : Measurable (fun A : Mat 4 2 =>
          (1 + ∫⁻ v : ℝ, ENNReal.ofReal ‖phiHatSchwartz v‖ ∂volume) *
            ∑ k ∈ Finset.range (J_max + 7),
              ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
                ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
                  (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + 0) ∂haarO 2) :=
        measurable_const.mul (Finset.measurable_sum _ fun k _ => hterm_meas k 0)
      rw [lintegral_add_left hm_sum0,
        lintegral_const_mul' (1 + ∫⁻ v : ℝ, ENNReal.ofReal ‖phiHatSchwartz v‖ ∂volume) _ hWphi_lt.ne,
        tas_lintegral_finset_sum _ fun k _ => hterm_meas k 0,
        lintegral_tsum (f := fun r A => wShift r * ∑ k ∈ Finset.range (J_max + 7),
          ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
            ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
              (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) ∂haarO 2)
          fun r => (measurable_const.mul (Finset.measurable_sum _ fun k _ => hterm_meas k r)).aemeasurable]
      congr 1
      refine tsum_congr fun r => ?_
      have hwr_ne : wShift r ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (ENNReal.le_tsum (f := wShift) r) tsum_wShift_lt_top)
      rw [lintegral_const_mul' (wShift r) _ hwr_ne, tas_lintegral_finset_sum _ fun k _ => hterm_meas k r]
    refine h1.trans ?_
    have hsum1 : ∑ k ∈ Finset.range (J_max + 7),
        ∫⁻ A in T, ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
          ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
            (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + 0) ∂haarO 2 ∂volume ≤
        ENNReal.ofReal (((J_max + 7 : ℕ) : ℝ) * Real.sqrt (B_val k_max)) := by
      refine (Finset.sum_le_sum fun k hk => hB_single k hk 0).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hsum2 : ∑' r : ℤ, wShift r * ∑ k ∈ Finset.range (J_max + 7),
        ∫⁻ A in T, ENNReal.ofReal p * (haarO 2 (Eset A))⁻¹ *
          ∫⁻ Q in Eset A, supBandField (2 * (2 : ℝ)⁻¹ ^ k) t ρ Q A
            (⌊(rot (j := 1) Q (z A)) 1 / t⌋ + r) ∂haarO 2 ∂volume ≤
        (∑' r : ℤ, wShift r) * ENNReal.ofReal (((J_max + 7 : ℕ) : ℝ) * Real.sqrt (B_val k_max)) := by
      rw [← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun r => mul_le_mul_right ?_ _
      refine (Finset.sum_le_sum fun k hk => hB_single k hk r).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine (mul_le_mul_right (add_le_add (mul_le_mul_right hsum1 _) hsum2) _).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_toReal hWphi_lt.ne, ← ENNReal.ofReal_toReal hWshift_ne_top,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold W_phi W_shift; ring
  let b_max : ℝ := 2 * (2 : ℝ)⁻¹ ^ k_max
  have hbmax_pos : 0 < b_max := by unfold b_max; positivity
  have hbmax_le2 : b_max ≤ 2 := by
    unfold b_max
    have : (2 : ℝ)⁻¹ ^ k_max ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have ⟨hbmax_ge, hlog_bound⟩ := tas_polylog_and_bmin hcsin rfl rfl rfl ht ht2 hδ hδ_lt2 hε hε'
    k_max (Finset.mem_range.mp hk_mem)
  let β : ℝ := max 0 (min (δ + ε / 4) (Real.log b_max / Real.log t))
  have hβ0 : 0 ≤ β := le_max_left _ _
  have hβ1 : β ≤ δ + ε / 4 := max_le (by positivity) (min_le_left _ _)
  refine ⟨β, hβ0, hβ1, ?_⟩
  have hlt_neg : Real.log t < 0 := Real.log_neg ht (by linarith)
  have hclamp_pow : b_max ^ exp_b ≤ C_clamp * t ^ (exp_b * β) := by
    have htβ_eq : t ^ (Real.log b_max / Real.log t) = b_max := by
      rw [Real.rpow_def_of_pos ht, mul_div_cancel₀ _ hlt_neg.ne, Real.exp_log hbmax_pos]
    have hb_ge_tβ : c_low * t ^ β ≤ b_max := by
      by_cases h1 : 1 ≤ b_max
      · have hlog_le : Real.log b_max / Real.log t ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg h1) hlt_neg.le
        have hβ_eq : β = 0 := by
          unfold β
          rw [min_eq_right (hlog_le.trans (by positivity)), max_eq_left hlog_le]
        rw [hβ_eq, Real.rpow_zero, mul_one]
        exact hclow1.trans h1
      · push Not at h1
        have hlog_pos : 0 < Real.log b_max / Real.log t :=
          div_pos_of_neg_of_neg (Real.log_neg hbmax_pos h1) hlt_neg
        by_cases h2 : Real.log b_max / Real.log t ≤ δ + ε / 4
        · have hβ_eq : β = Real.log b_max / Real.log t := by
            unfold β; rw [min_eq_right h2, max_eq_right hlog_pos.le]
          rw [hβ_eq, htβ_eq]; nlinarith
        · push Not at h2
          have hβ_eq : β = δ + ε / 4 := by
            unfold β; rw [min_eq_left h2.le, max_eq_right (by positivity)]
          rw [hβ_eq]; exact hbmax_ge
    have hpow_le : b_max ^ exp_b ≤ (c_low * t ^ β) ^ exp_b :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb_ge_tβ hexp_b_neg.le
    rw [Real.mul_rpow hclow.le (by positivity), ← Real.rpow_mul ht.le, mul_comm β exp_b] at hpow_le
    refine hpow_le.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hc_le : c_low ^ exp_b ≤ c_low ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hclow hclow1 hexp_b_lo
    exact hc_le.trans (le_max_right _ _)
  have hH_pow : H_eff * H_eff ^ (-(1 / Q_star)) ≤ C_D * t ^ (δ - (1 / Q_star) * δ) := by
    have hexp_H : 0 < 1 - 1 / Q_star := by
      have : 1 / Q_star < 1 := (div_lt_one hQstar_pos).mpr (by linarith)
      linarith
    have hrew : H_eff * H_eff ^ (-(1 / Q_star)) = H_eff ^ (1 - 1 / Q_star) := by
      calc H_eff * H_eff ^ (-(1 / Q_star))
          = H_eff ^ (1 : ℝ) * H_eff ^ (-(1 / Q_star)) := by rw [Real.rpow_one]
        _ = H_eff ^ (1 + -(1 / Q_star)) := (Real.rpow_add hH_pos 1 _).symm
        _ = H_eff ^ (1 - 1 / Q_star) := by ring_nf
    rw [hrew]
    have hleD : H_eff ^ (1 - 1 / Q_star) ≤ (D * t ^ δ) ^ (1 - 1 / Q_star) :=
      Real.rpow_le_rpow hH_pos.le (min_le_right _ _) hexp_H.le
    rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul ht.le] at hleD
    refine hleD.trans ?_
    rw [show δ * (1 - 1 / Q_star) = δ - (1 / Q_star) * δ by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  calc I ^ 2
      ≤ ENNReal.ofReal (2 * (J_max : ℝ) * ((J_max + 7 : ℕ) : ℝ) *
          (W_phi + W_shift) * Real.sqrt (B_val k_max)) ^ 2 := pow_le_pow_left' hI_le 2
    _ = ENNReal.ofReal ((2 * (J_max : ℝ) * ((J_max + 7 : ℕ) : ℝ)) ^ 2 *
          (W_phi + W_shift) ^ 2 * B_val k_max) := by
        rw [← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [mul_pow, mul_pow, Real.sq_sqrt (hB_nn k_max)]
    _ ≤ ENNReal.ofReal (C_tot ^ 2 * (m * n) * t ^ (tasGraphBandPower s σ δ β - 1.5 * ε)) := by
        apply ENNReal.ofReal_le_ofReal
        have hB_le : B_val k_max ≤
            C_src * C_D * C_clamp * (m * n) * t ^ (tasGraphBandPower s σ δ β - ε / 4) := by
          unfold B_val
          have hb_comb : b_max ^ (2 - s) * b_max ^ (1 - (s - 1) / Q_star) = b_max ^ exp_b := by
            rw [← Real.rpow_add hbmax_pos]
          have hL_inv : L⁻¹ = t ^ (-(a - δ)) := by unfold L; rw [← Real.rpow_neg ht.le]
          have hσ_pow : (t ^ σ) ^ (0.444 : ℝ) = t ^ (0.444 * σ) := by
            rw [← Real.rpow_mul ht.le]; congr 1; ring
          have hexp_sum :
              t ^ (exp_b * β) * t ^ (s - 3) * t ^ (-(a - δ)) * t ^ (δ - (1 / Q_star) * δ) *
                t ^ (0.444 * σ) * t ^ (-(δ + ε / 4)) =
              t ^ (tasGraphBandPower s σ δ β - ε / 4) := by
            rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht,
              ← Real.rpow_add ht, ← Real.rpow_add ht]
            congr 1; unfold tasGraphBandPower exp_b Q_star a; ring
          calc (C_src * b_max ^ (2 - s) * t ^ (s - 3) * L⁻¹ * H_eff * m *
                (t ^ σ) ^ (0.444 : ℝ) * b_max ^ (1 - (s - 1) / Q_star) * H_eff ^ (-(1 / Q_star))) *
                (n * t ^ (-(δ + ε / 4)))
              = C_src * (b_max ^ (2 - s) * b_max ^ (1 - (s - 1) / Q_star)) *
                  (H_eff * H_eff ^ (-(1 / Q_star))) * (m * n) *
                  (t ^ (s - 3) * L⁻¹ * (t ^ σ) ^ (0.444 : ℝ) * t ^ (-(δ + ε / 4))) := by ring
            _ = C_src * b_max ^ exp_b * (H_eff * H_eff ^ (-(1 / Q_star))) * (m * n) *
                  (t ^ (s - 3) * t ^ (-(a - δ)) * t ^ (0.444 * σ) * t ^ (-(δ + ε / 4))) := by
                rw [hb_comb, hL_inv, hσ_pow]
            _ ≤ C_src * (C_clamp * t ^ (exp_b * β)) * (C_D * t ^ (δ - (1 / Q_star) * δ)) * (m * n) *
                  (t ^ (s - 3) * t ^ (-(a - δ)) * t ^ (0.444 * σ) * t ^ (-(δ + ε / 4))) := by
                have h1 := mul_le_mul hclamp_pow hH_pow (by positivity) (by positivity)
                have h2 := mul_le_mul_of_nonneg_left h1 hCsrc.le
                have h3 := mul_le_mul_of_nonneg_right h2
                  (show 0 ≤ (m * n) * (t ^ (s - 3) * t ^ (-(a - δ)) * t ^ (0.444 * σ) *
                    t ^ (-(δ + ε / 4))) by positivity)
                linarith
            _ = C_src * C_D * C_clamp * (m * n) *
                  (t ^ (exp_b * β) * t ^ (s - 3) * t ^ (-(a - δ)) * t ^ (δ - (1 / Q_star) * δ) *
                    t ^ (0.444 * σ) * t ^ (-(δ + ε / 4))) := by ring
            _ = C_src * C_D * C_clamp * (m * n) * t ^ (tasGraphBandPower s σ δ β - ε / 4) := by
                rw [hexp_sum]
        have hC_sq : C_tot ^ 2 = 16 * (W_phi + W_shift) ^ 2 * C_log * C_src * C_D * C_clamp := by
          unfold C_tot; exact Real.sq_sqrt (by positivity)
        have ht_eps : t ^ (-ε / 4) * t ^ (tasGraphBandPower s σ δ β - ε / 4) ≤
            t ^ (tasGraphBandPower s σ δ β - 1.5 * ε) := by
          rw [← Real.rpow_add ht]
          exact Real.rpow_le_rpow_of_exponent_ge ht (by linarith) (by linarith)
        calc (2 * (J_max : ℝ) * ((J_max + 7 : ℕ) : ℝ)) ^ 2 * (W_phi + W_shift) ^ 2 * B_val k_max
            ≤ (4 * C_log * t ^ (-ε / 4)) * (W_phi + W_shift) ^ 2 *
                (C_src * C_D * C_clamp * (m * n) * t ^ (tasGraphBandPower s σ δ β - ε / 4)) := by
              have h1 := mul_le_mul_of_nonneg_right hlog_bound (sq_nonneg (W_phi + W_shift))
              exact mul_le_mul h1 hB_le (hB_nn k_max) (by positivity)
          _ = (4 * (W_phi + W_shift) ^ 2 * C_log * C_src * C_D * C_clamp) * (m * n) *
                (t ^ (-ε / 4) * t ^ (tasGraphBandPower s σ δ β - ε / 4)) := by ring
          _ ≤ (16 * (W_phi + W_shift) ^ 2 * C_log * C_src * C_D * C_clamp) * (m * n) *
                t ^ (tasGraphBandPower s σ δ β - 1.5 * ε) := by
              have h4 : 4 * (W_phi + W_shift) ^ 2 * C_log * C_src * C_D * C_clamp ≤
                  16 * (W_phi + W_shift) ^ 2 * C_log * C_src * C_D * C_clamp := by
                have hnn : 0 ≤ (W_phi + W_shift) ^ 2 * C_log * C_src * C_D * C_clamp := by positivity
                linarith
              exact mul_le_mul (mul_le_mul_of_nonneg_right h4 (by positivity)) ht_eps
                (by positivity) (by positivity)
          _ = C_tot ^ 2 * (m * n) * t ^ (tasGraphBandPower s σ δ β - 1.5 * ε) := by rw [hC_sq]

end CodimTwo.Kakeya
