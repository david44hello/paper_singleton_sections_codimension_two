-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.CenteredScalar

/-!
# Part V Lemma `kakang:annulus`: Annular Fourier gain `A_t ≲ t^{0.0003}` from 3D Kakeya maximal

Formalizes Lemma `kakang:annulus` (`singleton_sections_codimension_two_v3.tex` lines 7811–7830 and
8244–8357), using `KakeyaMaximal3D` (`[kakeya, Theorem 1.1]`) and `kakang_positive`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace CodimTwo.Kakeya

open KPlane CodimTwo

set_option maxHeartbeats 4000000

private lemma ag_pow_le {t x y : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (h : y ≤ x) : t ^ x ≤ t ^ y :=
  Real.rpow_le_rpow_of_exponent_ge ht ht1 h

private lemma ag_weighted_power {t x y z C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hC : 0 ≤ C) (h : z ≤ x + y) :
    t ^ x * (C * t ^ y) ≤ C * t ^ z := by
  calc
    t ^ x * (C * t ^ y) = C * t ^ (x + y) := by
      rw [Real.rpow_add ht]
      ring
    _ ≤ C * t ^ z := mul_le_mul_of_nonneg_left (ag_pow_le ht ht1 h) hC

private lemma ag_mass_factor {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ) ≤ m + n := by
  by_cases hz : m + n = 0
  · rw [hz, Real.zero_rpow (by norm_num : (0.389 : ℝ) ≠ 0), mul_zero]
  have hp : 0 < m + n := lt_of_le_of_ne (add_nonneg hm hn) (Ne.symm hz)
  calc
    _ ≤ (m + n) ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ) := by
      apply mul_le_mul_of_nonneg_right
      · exact Real.rpow_le_rpow hn (by linarith) (by norm_num)
      · positivity
    _ = m + n := by
      rw [← Real.rpow_add hp, show (0.611 : ℝ) + 0.389 = 1 by norm_num,
        Real.rpow_one]

private lemma ag_box_finite {b : ℝ} (hb : 0 < b) :
    (volume : Measure (Mat 4 2)) (box 4 2 b) < ⊤ := by
  change (volume : Measure (Fin 2 → Fin 4 → ℝ))
    {A | ∀ i j, |A i j| ≤ b} < ⊤
  refine lt_of_le_of_lt (measure_mono ?_)
    (isCompact_closedBall (0 : Fin 2 → Fin 4 → ℝ) b).measure_lt_top
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hb.le]
  intro i
  rw [pi_norm_le_iff_of_nonneg hb.le]
  intro j
  rw [Real.norm_eq_abs]
  exact hA i j

private def agTestMass (b M : ℝ) : ℝ :=
  M * ((volume : Measure (Mat 4 2)) (box 4 2 b)).toReal

private lemma ag_test_mass_nonneg {b M : ℝ} (hM : 0 < M) :
    0 ≤ agTestMass b M := by
  unfold agTestMass
  positivity

private lemma ag_test_mass {ι : Type*} [Fintype ι] {b M : ℝ}
    (hb : 0 < b) (hM : 0 < M)
    (ν : ι → Kernel (Mat 4 2) (E 2))
    (hν : ∀ A, (∑ i, ν i A univ) ≤ ENNReal.ofReal M) :
    (∫⁻ A in box 4 2 b, ∑ i, ν i A univ ∂volume) ≤
      ENNReal.ofReal (agTestMass b M) := by
  calc
    _ ≤ ∫⁻ _A in box 4 2 b, ENNReal.ofReal M ∂volume :=
      lintegral_mono hν
    _ = ENNReal.ofReal (agTestMass b M) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      unfold agTestMass
      rw [ENNReal.ofReal_mul hM.le, ENNReal.ofReal_toReal (ag_box_finite hb).ne]

private def agDisk {ι : Type*} [Fintype ι] (b r : ℝ)
    (ρ : ι → Measure (Z 4 2)) (ν : ι → Kernel (Mat 4 2) (E 2)) : ℝ≥0∞ :=
  ∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
    ENNReal.ofReal (r ^ (-(2 : ℝ))) *
      ρ i {x : Z 4 2 | ‖PA A x - y‖ ≤ r} ∂(ν i A) ∂volume

private def agAnnulus {ι : Type*} [Fintype ι] (b t : ℝ)
    (ρ : ι → Measure (Z 4 2)) (ν : ι → Kernel (Mat 4 2) (E 2)) : ℝ≥0∞ :=
  ∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
    ENNReal.ofReal |annularField t (ρ i) A y| ∂(ν i A) ∂volume

private lemma ag_individual_ball {ι : Type*} [Fintype ι]
    (ρ : ι → Measure (Z 4 2)) {s C : ℝ}
    (h : HasBallBound (Measure.sum ρ) s C) (i : ι) :
    HasBallBound (ρ i) s C := by
  intro x r hr hr1
  refine le_trans ?_ (h x r hr hr1)
  rw [Measure.sum_apply _ (isCompact_closedBall x r).measurableSet, tsum_fintype]
  exact Finset.single_le_sum
    (fun j _ => (show 0 ≤ ρ j (Metric.closedBall x r) from bot_le))
    (Finset.mem_univ i)

private lemma ag_individual_test {ι : Type*} [Fintype ι]
    (ν : ι → Kernel (Mat 4 2) (E 2)) {M : ℝ}
    (h : ∀ A, (∑ i, ν i A univ) ≤ ENNReal.ofReal M) (i : ι) :
    ∀ A, ν i A univ ≤ ENNReal.ofReal M := by
  intro A
  exact le_trans
    (Finset.single_le_sum (fun j _ => (show 0 ≤ ν j A univ from bot_le))
      (Finset.mem_univ i))
    (h A)

private lemma ag_disk_bound {R b M_src C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hMs : 0 < M_src) (hCb : 0 < C_ball)
    (hMt : 0 < M_test) (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι]
        (ρ : ι → Measure (Z 4 2)) (ν : ι → Kernel (Mat 4 2) (E 2))
        [∀ i, IsFiniteMeasure (ρ i)] [∀ i, IsSFiniteKernel (ν i)],
        (∀ i, ρ i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        (Measure.sum ρ) univ ≤ ENNReal.ofReal M_src →
        HasBallBound (Measure.sum ρ) s C_ball →
        (∀ A, A ∉ box 4 2 b → ∀ i, ν i A = 0) →
        (∀ A, (∑ i, ν i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
          agDisk b (t ^ (0.99999 : ℝ)) ρ ν ≤
            ENNReal.ofReal (C * t ^ (-(0.00108 : ℝ))) := by
  obtain ⟨K, hK, hpos⟩ := kakang_positive hR hb hCb hMt hs_lo hs_hi
  have hN := ag_test_mass_nonneg (b := b) hMt
  refine ⟨K * (M_src + agTestMass b M_test), by positivity, ?_⟩
  intro ι _ ρ ν _ _ hsupp hmass hball hzero htest t ht ht1
  let r := t ^ (0.99999 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  let n : ι → ℝ≥0∞ := fun i => ∫⁻ A in box 4 2 b, ν i A univ ∂volume
  have hn : (∑ i, n i) ≤ ENNReal.ofReal (agTestMass b M_test) := by
    unfold n
    rw [← lintegral_finsetSum _ (fun i _ =>
      (ν i).measurable_coe MeasurableSet.univ)]
    exact ag_test_mass hb hMt ν htest
  have hm : (∑ i, ρ i univ) ≤ ENNReal.ofReal M_src := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype] at hmass
    exact hmass
  have hi (i : ι) :
      (∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
          ENNReal.ofReal (r ^ (-(2 : ℝ))) *
            ρ i {x : Z 4 2 | ‖PA A x - y‖ ≤ r} ∂(ν i A) ∂volume) ≤
        ENNReal.ofReal (K * r ^ (-(0.00108 : ℝ))) * (ρ i univ + n i) := by
    have h := hpos (ρ i) (ν i) (hsupp i) (ag_individual_ball ρ hball i)
      (fun A hA => hzero A hA i) (ag_individual_test ν htest i) r hr hr1
    dsimp only at h
    refine h.trans ?_
    have hmix := ag_mass_factor (m := (ρ i univ).toReal) (n := (n i).toReal)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    calc
      _ ≤ ENNReal.ofReal
          (K * r ^ (-(0.00108 : ℝ)) * ((ρ i univ).toReal + (n i).toReal)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc (K * r ^ (-(0.00108 : ℝ)))]
        exact mul_le_mul_of_nonneg_left hmix (by positivity)
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K * r ^ (-(0.00108 : ℝ))),
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left
          (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le) bot_le
  have hp : r ^ (-(0.00108 : ℝ)) ≤ t ^ (-(0.00108 : ℝ)) := by
    unfold r
    rw [← Real.rpow_mul ht.le]
    exact ag_pow_le ht ht1 (by norm_num)
  unfold agDisk
  calc
    _ ≤ ∑ i, ENNReal.ofReal (K * r ^ (-(0.00108 : ℝ))) *
        (ρ i univ + n i) := Finset.sum_le_sum (fun i _ => hi i)
    _ = ENNReal.ofReal (K * r ^ (-(0.00108 : ℝ))) *
        ((∑ i, ρ i univ) + ∑ i, n i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ENNReal.ofReal (K * r ^ (-(0.00108 : ℝ))) *
        (ENNReal.ofReal M_src + ENNReal.ofReal (agTestMass b M_test)) :=
      mul_le_mul_of_nonneg_left (add_le_add hm hn) bot_le
    _ = ENNReal.ofReal
        (K * r ^ (-(0.00108 : ℝ)) * (M_src + agTestMass b M_test)) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K * r ^ (-(0.00108 : ℝ))),
        ENNReal.ofReal_add hMs.le hN]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = K * (M_src + agTestMass b M_test) * r ^ (-(0.00108 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

private lemma ag_large_scales {R b M_src C_ball M_test s δ : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hMs : 0 < M_src) (hCb : 0 < C_ball)
    (hMt : 0 < M_test) (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι]
        (ρ : ι → Measure (Z 4 2)) (ν : ι → Kernel (Mat 4 2) (E 2))
        [∀ i, IsFiniteMeasure (ρ i)] [∀ i, IsSFiniteKernel (ν i)],
        (∀ i, ρ i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        (Measure.sum ρ) univ ≤ ENNReal.ofReal M_src →
        HasBallBound (Measure.sum ρ) s C_ball →
        (∀ A, A ∉ box 4 2 b → ∀ i, ν i A = 0) →
        (∀ A, (∑ i, ν i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 → δ ≤ t →
          agAnnulus b t ρ ν ≤ ENNReal.ofReal (C * t ^ (0.0003 : ℝ)) := by
  obtain ⟨K, hK, hw⟩ := kakang_weak hR hb hCb hMt hs_lo hs_hi
    (by norm_num : (0 : ℝ) < 0.0001)
  have hN := ag_test_mass_nonneg (b := b) hMt
  refine ⟨K * (M_src + agTestMass b M_test) * δ ^ (-(0.0014 : ℝ)),
    by positivity, ?_⟩
  intro ι _ ρ ν _ _ hsupp hmass hball hzero htest t ht ht1 hδt
  let m := ((Measure.sum ρ) univ).toReal
  let n := (∫⁻ A in box 4 2 b, ∑ i, ν i A univ ∂volume).toReal
  have hm : m ≤ M_src := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    rwa [ENNReal.toReal_ofReal hMs.le] at h
  have hn : n ≤ agTestMass b M_test := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (ag_test_mass hb hMt ν htest)
    rwa [ENNReal.toReal_ofReal hN] at h
  have hmix : n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ) ≤
      M_src + agTestMass b M_test :=
    (ag_mass_factor ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
      (add_le_add hm hn)
  have hscale :
      t ^ (-(3.5 - s) / 2 - (0.0001 : ℝ)) ≤
        δ ^ (-(0.0014 : ℝ)) * t ^ (0.0003 : ℝ) := by
    calc
      _ ≤ t ^ (-(0.0014 : ℝ) + 0.0003) :=
        ag_pow_le ht ht1 (by linarith)
      _ = t ^ (-(0.0014 : ℝ)) * t ^ (0.0003 : ℝ) :=
        Real.rpow_add ht _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hδ hδt (by norm_num)) (by positivity)
  have h := hw ρ ν hsupp hball hzero htest t ht ht1
  dsimp only at h
  unfold agAnnulus
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  change K * n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ) *
    t ^ (-(3.5 - s) / 2 - (0.0001 : ℝ)) ≤ _
  rw [mul_assoc K, mul_assoc (K * (M_src + agTestMass b M_test))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hmix hK.le) hscale
    (by positivity) (by positivity)

private def agHeightCoord (a : E 3) (x : Z 4 2) : ℝ :=
  x.1 0 + inner ℝ a (tailE x.1)

private def agDrop (x : Z 4 2) : Z 3 2 :=
  (tailE x.1, x.2)

private def agSlice (a : E 3) (t u : ℝ) (ρ : Measure (Z 4 2)) :
    Measure (Z 3 2) :=
  (ρ.restrict {x | |agHeightCoord a x - u| ≤ t ^ (1.0015 : ℝ)}).map agDrop

private def agMatrix (a : E 3) (B : Mat 3 2) (d : E 2) : Mat 4 2 :=
  Matrix.of fun i => Fin.cons (d i) (fun j => B i j + d i * a j)

private def agParam (R b : ℝ) : Measure (ℝ × Mat 3 2) :=
  (volume.restrict (Icc (-3 * R) (3 * R))).prod
    (volume.restrict (box 3 2 (2 * b)))

private def agSrc {ι : Type*} (ρ : ι → Measure (Z 4 2))
    (a : E 3) (t : ℝ) (p : ℝ × Mat 3 2) (i : ι) : Measure (E 2) :=
  (agSlice a t p.1 (ρ i)).map (PA p.2)

private def agTst {ι : Type*} (ν : ι → Kernel (Mat 4 2) (E 2))
    (a : E 3) (b : ℝ) (p : ℝ × Mat 3 2) (i : ι) : Measure (E 2) :=
  (volume.restrict (Metric.closedBall (0 : E 2) (2 * b))).bind
    (fun d => (ν i (agMatrix a p.2 d)).map (fun y => y + p.1 • d))

private def agDensity (b t : ℝ) (α : Measure (E 2)) (v : E 2) : ℝ :=
  t ^ (-(2 : ℝ)) *
    (α (Metric.closedBall v ((1 + 2 * b) * t ^ (0.99999 : ℝ)))).toReal

private def agGaussian (t : ℝ) (ζ : Measure (E 2)) (v : E 2) : ℝ :=
  (2 * t) ^ (-(2 : ℝ)) *
    ∫ w, Real.exp (-‖v - w‖ ^ 2 / (2 * (2 * t) ^ 2)) ∂ζ

private def agRoot {ι : Type*} [Fintype ι] (t : ℝ)
    (ζ : ι → Measure (E 2)) (v : E 2) : ℝ :=
  Real.sqrt (∑ i, agGaussian t (ζ i) v)

private def agLight {ι : Type*} [Fintype ι] (t : ℝ)
    (ζ : ι → Measure (E 2)) : Set (E 2) :=
  {v | agRoot t ζ v ≤ t ^ (-(0.495 : ℝ))}

private def agH {ι : Type*} [Fintype ι] (b t : ℝ)
    (α ζ : ι → Measure (E 2)) : ℝ :=
  ∑ i, ∫ v, agDensity b t (α i) v ^ 2 ∂(ζ i)

private def agD {ι : Type*} [Fintype ι] (t : ℝ)
    (ζ : ι → Measure (E 2)) : ℝ :=
  ∑ i, ∫ v, agRoot t ζ v ∂(ζ i)

private def agS {ι : Type*} [Fintype ι] (t : ℝ)
    (α : ι → Measure (E 2)) : ℝ :=
  ∑ i, SE 1 (2 * t) (α i)

private def agP {ι : Type*} [Fintype ι] (b t : ℝ)
    (α ζ : ι → Measure (E 2)) : ℝ :=
  ∑ i, ((∫ v in (agLight t ζ)ᶜ, agDensity b t (α i) v ∂(ζ i)) +
    ∫ v in agLight t ζ, |lowPass t (α i) v - lowPass (2 * t) (α i) v| ∂(ζ i))

private lemma ag_density_nonneg {b t : ℝ} (ht : 0 < t)
    (α : Measure (E 2)) (v : E 2) :
    0 ≤ agDensity b t α v := by
  unfold agDensity
  positivity

private lemma ag_gaussian_nonneg {t : ℝ} (ht : 0 < t)
    (ζ : Measure (E 2)) (v : E 2) :
    0 ≤ agGaussian t ζ v := by
  unfold agGaussian
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)

private lemma ag_root_nonneg {ι : Type*} [Fintype ι] (t : ℝ)
    (ζ : ι → Measure (E 2)) (v : E 2) :
    0 ≤ agRoot t ζ v :=
  Real.sqrt_nonneg _

private lemma ag_se_nonneg (t : ℝ) (α : Measure (E 2)) :
    0 ≤ SE 1 (2 * t) α := by
  unfold SE
  apply integral_nonneg
  intro ξ
  positivity

private lemma ag_p_nonneg {ι : Type*} [Fintype ι] {b t : ℝ}
    (ht : 0 < t) (α ζ : ι → Measure (E 2)) :
    0 ≤ agP b t α ζ := by
  unfold agP
  refine Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
  · exact integral_nonneg (ag_density_nonneg ht (α i))
  · exact integral_nonneg fun _ => abs_nonneg _

private lemma ag_gaussian_integrable (t : ℝ) (ζ : Measure (E 2))
    [IsFiniteMeasure ζ] (v : E 2) :
    Integrable (fun w : E 2 => Real.exp (-‖v - w‖ ^ 2 / (2 * (2 * t) ^ 2))) ζ := by
  have hc : Continuous
      (fun w : E 2 => Real.exp (-‖v - w‖ ^ 2 / (2 * (2 * t) ^ 2))) := by
    fun_prop
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity)

private lemma ag_gaussian_restrict {t : ℝ} (ht : 0 < t)
    (ζ : Measure (E 2)) [IsFiniteMeasure ζ] (V : Set (E 2)) (v : E 2) :
    agGaussian t (ζ.restrict V) v ≤ agGaussian t ζ v := by
  unfold agGaussian
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_le_integral (ag_gaussian_integrable t ζ v)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)

private lemma ag_light_gaussian {ι : Type*} [Fintype ι] {t : ℝ}
    (ht : 0 < t) (ζ : ι → Measure (E 2)) [∀ i, IsFiniteMeasure (ζ i)]
    (i : ι) (v : E 2) (hv : v ∈ agLight t ζ) :
    agGaussian t ((ζ i).restrict (agLight t ζ)) v ≤
      t ^ (-(0.495 : ℝ)) * agRoot t ζ v := by
  have hs : 0 ≤ ∑ j, agGaussian t (ζ j) v :=
    Finset.sum_nonneg fun j _ => ag_gaussian_nonneg ht (ζ j) v
  have he : agRoot t ζ v ^ 2 = ∑ j, agGaussian t (ζ j) v :=
    Real.sq_sqrt hs
  calc
    _ ≤ agGaussian t (ζ i) v :=
      ag_gaussian_restrict ht (ζ i) (agLight t ζ) v
    _ ≤ ∑ j, agGaussian t (ζ j) v :=
      Finset.single_le_sum (fun j _ => ag_gaussian_nonneg ht (ζ j) v)
        (Finset.mem_univ i)
    _ = agRoot t ζ v * agRoot t ζ v := by rw [← he, sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (ag_root_nonneg t ζ v)

private lemma ag_light_pairing {ι : Type*} [Fintype ι] {t : ℝ}
    (ht : 0 < t) (ζ : ι → Measure (E 2)) [∀ i, IsFiniteMeasure (ζ i)]
    (hV : MeasurableSet (agLight t ζ))
    (hD : ∀ i, Integrable (agRoot t ζ) (ζ i)) (i : ι) :
    J (2 * t) ((ζ i).restrict (agLight t ζ)) ((ζ i).restrict (agLight t ζ)) ≤
      t ^ (-(0.495 : ℝ)) * ∫ v, agRoot t ζ v ∂(ζ i) := by
  let V := agLight t ζ
  have hmain :
      (∫ v in V, agGaussian t ((ζ i).restrict V) v ∂(ζ i)) ≤
        ∫ v in V, t ^ (-(0.495 : ℝ)) * agRoot t ζ v ∂(ζ i) := by
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall (ag_gaussian_nonneg ht ((ζ i).restrict V)))
      ((hD i).restrict.const_mul _) ?_
    filter_upwards [ae_restrict_mem hV] with v hv
    exact ag_light_gaussian ht ζ i v hv
  calc
    _ = ∫ v in V, agGaussian t ((ζ i).restrict V) v ∂(ζ i) := by
      simp only [V, J, gE, agGaussian, integral_const_mul, Nat.cast_ofNat]
    _ ≤ ∫ v in V, t ^ (-(0.495 : ℝ)) * agRoot t ζ v ∂(ζ i) := hmain
    _ = t ^ (-(0.495 : ℝ)) * ∫ v in V, agRoot t ζ v ∂(ζ i) :=
      integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (hD i)
        (Filter.Eventually.of_forall (ag_root_nonneg t ζ))) (by positivity)

private lemma ag_heavy_scalar {t x d : ℝ} (ht : 0 < t)
    (hd : t ^ (-(0.495 : ℝ)) ≤ d) :
    x ≤ t ^ (-(0.507 : ℝ)) * x ^ 2 + t ^ (1.002 : ℝ) * d := by
  let a := t ^ (-(0.507 : ℝ))
  let c := t ^ (1.002 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hprod : 1 ≤ a * (c * d) := by
    calc
      (1 : ℝ) = a * (c * t ^ (-(0.495 : ℝ))) := by
        unfold a c
        rw [← Real.rpow_add ht, ← Real.rpow_add ht,
          show -(0.507 : ℝ) + (1.002 + -0.495) = 0 by norm_num,
          Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd hc.le) ha.le
  change x ≤ a * x ^ 2 + c * d
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [hprod, sq_nonneg (a * x - 1 / 2)]

private lemma ag_heavy_integral {ι : Type*} [Fintype ι] {b t : ℝ}
    (ht : 0 < t) (α ζ : ι → Measure (E 2))
    (hV : MeasurableSet (agLight t ζ))
    (hH : ∀ i, Integrable (fun v => agDensity b t (α i) v ^ 2) (ζ i))
    (hD : ∀ i, Integrable (agRoot t ζ) (ζ i)) (i : ι) :
    (∫ v in (agLight t ζ)ᶜ, agDensity b t (α i) v ∂(ζ i)) ≤
      t ^ (-(0.507 : ℝ)) * (∫ v, agDensity b t (α i) v ^ 2 ∂(ζ i)) +
      t ^ (1.002 : ℝ) * ∫ v, agRoot t ζ v ∂(ζ i) := by
  let F := fun v => t ^ (-(0.507 : ℝ)) * agDensity b t (α i) v ^ 2
  let G := fun v => t ^ (1.002 : ℝ) * agRoot t ζ v
  have hF : Integrable F (ζ i) := (hH i).const_mul _
  have hG : Integrable G (ζ i) := (hD i).const_mul _
  have hnn : ∀ v, 0 ≤ F v + G v := by
    intro v
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (by positivity) (ag_root_nonneg t ζ v))
  calc
    _ ≤ ∫ v in (agLight t ζ)ᶜ, F v + G v ∂(ζ i) := by
      refine integral_mono_of_nonneg
        (Filter.Eventually.of_forall (ag_density_nonneg ht (α i)))
        (hF.add hG).restrict ?_
      filter_upwards [ae_restrict_mem hV.compl] with v hv
      have hv' : ¬ agRoot t ζ v ≤ t ^ (-(0.495 : ℝ)) := hv
      exact ag_heavy_scalar ht (le_of_not_ge hv')
    _ ≤ ∫ v, F v + G v ∂(ζ i) :=
      setIntegral_le_integral (hF.add hG) (Filter.Eventually.of_forall hnn)
    _ = _ := by
      rw [integral_add hF hG]
      unfold F G
      rw [integral_const_mul, integral_const_mul]

private lemma ag_light_scalar {t x y d : ℝ} (ht : 0 < t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (h : y ≤ t ^ (-(0.495 : ℝ)) * d) :
    Real.sqrt x * Real.sqrt y ≤
      t ^ (-(1.497 : ℝ)) * x + t ^ (1.002 : ℝ) * d := by
  let a := t ^ (-(1.497 : ℝ))
  let c := t ^ (1.002 : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have he : a * c = t ^ (-(0.495 : ℝ)) := by
    unfold a c
    rw [← Real.rpow_add ht,
      show -(1.497 : ℝ) + 1.002 = -0.495 by norm_num]
  have hs : (Real.sqrt x * Real.sqrt y) ^ 2 ≤ (a * x) * (c * d) := by
    rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
    calc
      x * y ≤ x * (t ^ (-(0.495 : ℝ)) * d) :=
        mul_le_mul_of_nonneg_left h hx
      _ = (a * x) * (c * d) := by rw [← he]; ring
  change Real.sqrt x * Real.sqrt y ≤ a * x + c * d
  have hp := mul_nonneg (mul_nonneg ha hx) (mul_nonneg hc hd)
  have hn := add_nonneg (mul_nonneg ha hx) (mul_nonneg hc hd)
  nlinarith only [hs, hp, hn, sq_nonneg (a * x - c * d),
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private def agLowBound (L : ℝ) : Prop :=
  ∀ (α ζ : Measure (E 2)) [IsFiniteMeasure α] [IsFiniteMeasure ζ]
    (t : ℝ), 0 < t →
      (∫ v, |lowPass t α v - lowPass (2 * t) α v| ∂ζ) ≤
        L * Real.sqrt (SE 1 (2 * t) α) * Real.sqrt (J (2 * t) ζ ζ)

private lemma ag_low_bound : ∃ L : ℝ, 0 ≤ L ∧ agLowBound L := by
  obtain ⟨L, hL, h⟩ := lowPass_diff_integral 2 1
  refine ⟨L, hL, ?_⟩
  intro α ζ _ _ t ht
  have h' := h α ζ (2 * t) (by positivity)
  rw [show 2 * t / 2 = t by ring] at h'
  simpa only [J, Nat.cast_ofNat] using h'

private lemma ag_light_integral {ι : Type*} [Fintype ι] {t L : ℝ}
    (ht : 0 < t) (hL : 0 ≤ L) (hlow : agLowBound L)
    (α ζ : ι → Measure (E 2))
    [∀ i, IsFiniteMeasure (α i)] [∀ i, IsFiniteMeasure (ζ i)]
    (hV : MeasurableSet (agLight t ζ))
    (hD : ∀ i, Integrable (agRoot t ζ) (ζ i)) (i : ι) :
    (∫ v in agLight t ζ, |lowPass t (α i) v - lowPass (2 * t) (α i) v| ∂(ζ i)) ≤
      L * (t ^ (-(1.497 : ℝ)) * SE 1 (2 * t) (α i) +
        t ^ (1.002 : ℝ) * ∫ v, agRoot t ζ v ∂(ζ i)) := by
  let β := (ζ i).restrict (agLight t ζ)
  have hJ : 0 ≤ J (2 * t) β β := by
    unfold J gE
    exact mul_nonneg (by positivity)
      (integral_nonneg fun _ => integral_nonneg fun _ => (Real.exp_pos _).le)
  have hd : 0 ≤ ∫ v, agRoot t ζ v ∂(ζ i) :=
    integral_nonneg (ag_root_nonneg t ζ)
  have h := hlow (α i) β t ht
  rw [mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (ag_light_scalar ht (ag_se_nonneg t (α i)) hJ hd
      (ag_light_pairing ht ζ hV hD i)) hL)

private lemma ag_pointwise {ι : Type*} [Fintype ι] {b t L : ℝ}
    (ht : 0 < t) (hL : 0 ≤ L) (hlow : agLowBound L)
    (α ζ : ι → Measure (E 2))
    [∀ i, IsFiniteMeasure (α i)] [∀ i, IsFiniteMeasure (ζ i)]
    (hV : MeasurableSet (agLight t ζ))
    (hH : ∀ i, Integrable (fun v => agDensity b t (α i) v ^ 2) (ζ i))
    (hD : ∀ i, Integrable (agRoot t ζ) (ζ i)) :
    agP b t α ζ ≤
      (t ^ (-(0.507 : ℝ)) * agH b t α ζ + t ^ (1.002 : ℝ) * agD t ζ) +
      L * (t ^ (-(1.497 : ℝ)) * agS t α + t ^ (1.002 : ℝ) * agD t ζ) := by
  unfold agP agH agD agS
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    add_le_add (ag_heavy_integral ht α ζ hV hH hD i)
      (ag_light_integral ht hL hlow α ζ hV hD i)

private lemma ag_integrate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {t L H₀ D₀ S₀ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hL : 0 ≤ L) (hH₀ : 0 ≤ H₀) (hD₀ : 0 ≤ D₀) (hS₀ : 0 ≤ S₀)
    (P H D S : X → ℝ)
    (hP : ∀ p, 0 ≤ P p)
    (hpoint : ∀ p, P p ≤
      (t ^ (-(0.507 : ℝ)) * H p + t ^ (1.002 : ℝ) * D p) +
      L * (t ^ (-(1.497 : ℝ)) * S p + t ^ (1.002 : ℝ) * D p))
    (hHi : Integrable H μ) (hDi : Integrable D μ) (hSi : Integrable S μ)
    (hH : (∫ p, H p ∂μ) ≤ H₀ * t ^ (1.524 : ℝ))
    (hD : (∫ p, D p ∂μ) ≤ D₀ * t ^ (-(0.00001 : ℝ)))
    (hS : (∫ p, S p ∂μ) ≤ S₀ * t ^ (2.4995 : ℝ)) :
    (∫ p, P p ∂μ) ≤
      (H₀ + D₀ + L * (S₀ + D₀)) * t ^ (1.0018 : ℝ) := by
  have hHi' := hHi.const_mul (t ^ (-(0.507 : ℝ)))
  have hDi' := hDi.const_mul (t ^ (1.002 : ℝ))
  have hSi' := hSi.const_mul (t ^ (-(1.497 : ℝ)))
  have eH :
      t ^ (-(0.507 : ℝ)) * (∫ p, H p ∂μ) ≤ H₀ * t ^ (1.0018 : ℝ) :=
    (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ t ^ (-(0.507 : ℝ)))).trans
      (ag_weighted_power ht ht1 hH₀ (by norm_num))
  have eD :
      t ^ (1.002 : ℝ) * (∫ p, D p ∂μ) ≤ D₀ * t ^ (1.0018 : ℝ) :=
    (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ t ^ (1.002 : ℝ))).trans
      (ag_weighted_power ht ht1 hD₀ (by norm_num))
  have eS :
      t ^ (-(1.497 : ℝ)) * (∫ p, S p ∂μ) ≤ S₀ * t ^ (1.0018 : ℝ) :=
    (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ t ^ (-(1.497 : ℝ)))).trans
      (ag_weighted_power ht ht1 hS₀ (by norm_num))
  calc
    _ ≤ ∫ p, (t ^ (-(0.507 : ℝ)) * H p + t ^ (1.002 : ℝ) * D p) +
          L * (t ^ (-(1.497 : ℝ)) * S p + t ^ (1.002 : ℝ) * D p) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall hP)
        ((hHi'.add hDi').add ((hSi'.add hDi').const_mul L))
        (Filter.Eventually.of_forall hpoint)
    _ = (t ^ (-(0.507 : ℝ)) * (∫ p, H p ∂μ) +
          t ^ (1.002 : ℝ) * (∫ p, D p ∂μ)) +
        L * (t ^ (-(1.497 : ℝ)) * (∫ p, S p ∂μ) +
          t ^ (1.002 : ℝ) * (∫ p, D p ∂μ)) := by
      have hHD : Integrable
          (fun p => t ^ (-(0.507 : ℝ)) * H p + t ^ (1.002 : ℝ) * D p) μ :=
        hHi'.add hDi'
      have hSD : Integrable
          (fun p => t ^ (-(1.497 : ℝ)) * S p + t ^ (1.002 : ℝ) * D p) μ :=
        hSi'.add hDi'
      rw [integral_add hHD (hSD.const_mul L), integral_add hHi' hDi',
        integral_const_mul L, integral_add hSi' hDi']
      simp only [integral_const_mul]
    _ ≤ (H₀ * t ^ (1.0018 : ℝ) + D₀ * t ^ (1.0018 : ℝ)) +
        L * (S₀ * t ^ (1.0018 : ℝ) + D₀ * t ^ (1.0018 : ℝ)) :=
      add_le_add (add_le_add eH eD) (mul_le_mul_of_nonneg_left (add_le_add eS eD) hL)
    _ = _ := by ring

private lemma ag_enorm_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖x‖ₑ = ENNReal.ofReal x := by
  change (↑‖x‖₊ : ℝ≥0∞) = _
  rw [← ENNReal.ofReal_toReal (by simp : (↑‖x‖₊ : ℝ≥0∞) ≠ ⊤)]
  change ENNReal.ofReal ‖x‖ = _
  rw [Real.norm_eq_abs, abs_of_nonneg hx]

private lemma ag_integrable_of_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {C : ℝ}
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (hC : 0 ≤ C)
    (hb : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hi : Integrable f μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖f x‖ₑ ∂μ) < ⊤
    simp_rw [fun x => ag_enorm_nonneg (hn x)]
    exact lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
  exact hb

private lemma ag_gaussian_meas (t : ℝ) (ζ : Measure (E 2))
    [IsFiniteMeasure ζ] : Measurable (agGaussian t ζ) := by
  let F := fun p : E 2 × E 2 =>
    Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * (2 * t) ^ 2))
  have hF : Continuous F := by
    unfold F
    fun_prop
  exact measurable_const.mul
    (hF.measurable.stronglyMeasurable.integral_prod_right (ν := ζ)).measurable

private lemma ag_gaussian_le {t : ℝ} (ht : 0 < t)
    (ζ : Measure (E 2)) [IsFiniteMeasure ζ] (v : E 2) :
    agGaussian t ζ v ≤ (2 * t) ^ (-(2 : ℝ)) * (ζ univ).toReal := by
  unfold agGaussian
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∫ _w, (1 : ℝ) ∂ζ := by
      refine integral_mono (ag_gaussian_integrable t ζ v)
        (integrable_const _) fun w => ?_
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    _ = _ := by simp [Measure.real]

private lemma ag_root_meas {ι : Type*} [Fintype ι] (t : ℝ)
    (ζ : ι → Measure (E 2)) [∀ i, IsFiniteMeasure (ζ i)] :
    Measurable (agRoot t ζ) := by
  unfold agRoot
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ (fun i _ => ag_gaussian_meas t (ζ i)))

private lemma ag_light_meas {ι : Type*} [Fintype ι] (t : ℝ)
    (ζ : ι → Measure (E 2)) [∀ i, IsFiniteMeasure (ζ i)] :
    MeasurableSet (agLight t ζ) :=
  measurableSet_le (ag_root_meas t ζ) measurable_const

private lemma ag_root_integrable {ι : Type*} [Fintype ι] {t : ℝ}
    (ht : 0 < t) (ζ : ι → Measure (E 2))
    [∀ i, IsFiniteMeasure (ζ i)] (β : Measure (E 2)) [IsFiniteMeasure β] :
    Integrable (agRoot t ζ) β := by
  let C := Real.sqrt (∑ i, (2 * t) ^ (-(2 : ℝ)) * (ζ i univ).toReal)
  refine (integrable_const C).mono' (ag_root_meas t ζ).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (ag_root_nonneg t ζ v)]
  exact Real.sqrt_le_sqrt
    (Finset.sum_le_sum fun i _ => ag_gaussian_le ht (ζ i) v)

private lemma ag_ball_meas (α : Measure (E 2)) [IsFiniteMeasure α] (r : ℝ) :
    Measurable (fun v : E 2 => (α (Metric.closedBall v r)).toReal) := by
  let F := fun p : E 2 × E 2 =>
    (Metric.closedBall p.1 r).indicator (fun _ => (1 : ℝ)) p.2
  have hF : Measurable F := by
    have hs : MeasurableSet {p : E 2 × E 2 | dist p.2 p.1 ≤ r} :=
      measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
    exact measurable_const.indicator hs
  have he : (fun v : E 2 => (α (Metric.closedBall v r)).toReal) =
      (fun v => ∫ w, F (v, w) ∂α) := by
    funext v
    unfold F
    rw [integral_indicator (isCompact_closedBall v r).measurableSet,
      setIntegral_const]
    simp [Measure.real]
  rw [he]
  exact (hF.stronglyMeasurable.integral_prod_right (ν := α)).measurable

private lemma ag_density_sq_integrable {b t : ℝ} (ht : 0 < t)
    (α β : Measure (E 2)) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    Integrable (fun v => agDensity b t α v ^ 2) β := by
  let r := (1 + 2 * b) * t ^ (0.99999 : ℝ)
  have hm : Measurable (agDensity b t α) :=
    measurable_const.mul (ag_ball_meas α r)
  let C := (t ^ (-(2 : ℝ)) * (α univ).toReal) ^ 2
  refine (integrable_const C).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (ag_density_nonneg ht α v) _ 2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ENNReal.toReal_mono (measure_ne_top α univ)
    (measure_mono (Set.subset_univ _))

private def agRegular {X : Type*} [MeasurableSpace X]
    (κ : X → Measure (E 2)) (M : ℝ≥0∞) : Prop :=
  M < ⊤ ∧ (∀ x, κ x univ ≤ M) ∧
    ∀ s, MeasurableSet s → Measurable (fun x => κ x s)

private lemma ag_regular_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {κ : X → Measure (E 2)} {M : ℝ≥0∞} (hκ : agRegular κ M)
    {f : Y → X} (hf : Measurable f) :
    agRegular (fun y => κ (f y)) M :=
  ⟨hκ.1, fun y => hκ.2.1 (f y), fun s hs => (hκ.2.2 s hs).comp hf⟩

private lemma ag_expect_meas {X : Type*} [MeasurableSpace X]
    {κ : X → Measure (E 2)} {M : ℝ≥0∞} (hκ : agRegular κ M)
    {F : X × E 2 → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x => ∫⁻ y, F (x, y) ∂κ x) := by
  let K : Kernel X (E 2) :=
    ⟨κ, Measure.measurable_of_measurable_coe κ hκ.2.2⟩
  letI : IsFiniteKernel K := ⟨⟨M, hκ.1, hκ.2.1⟩⟩
  exact hF.lintegral_kernel_prod_right' (κ := K)

private lemma ag_real_expect_meas {X : Type*} [MeasurableSpace X]
    {κ : X → Measure (E 2)} {M : ℝ≥0∞} (hκ : agRegular κ M)
    {F : X × E 2 → ℝ} (hF : Measurable F)
    (hn : ∀ p, 0 ≤ F p)
    (hi : ∀ x, Integrable (fun y => F (x, y)) (κ x)) :
    Measurable (fun x => ∫ y, F (x, y) ∂κ x) := by
  have he : (fun x => ∫ y, F (x, y) ∂κ x) =
      (fun x => (∫⁻ y, ENNReal.ofReal (F (x, y)) ∂κ x).toReal) := by
    funext x
    rw [← ofReal_integral_eq_lintegral_ofReal (hi x)
      (Filter.Eventually.of_forall fun y => hn (x, y)),
      ENNReal.toReal_ofReal (integral_nonneg fun y => hn (x, y))]
  rw [he]
  exact (ag_expect_meas hκ hF.ennreal_ofReal).ennreal_toReal

private lemma ag_shift_meas {X : Type*} [MeasurableSpace X]
    {κ : X → Measure (E 2)} {M : ℝ≥0∞} (hκ : agRegular κ M)
    {w : X → E 2} (hw : Measurable w)
    (s : Set (E 2)) (hs : MeasurableSet s) :
    Measurable (fun x => κ x ((fun y => y + w x) ⁻¹' s)) := by
  let V := {p : X × E 2 | p.2 + w p.1 ∈ s}
  have hV : MeasurableSet V :=
    (measurable_snd.add (hw.comp measurable_fst)) hs
  let F := V.indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hV
  have he : (fun x => κ x ((fun y => y + w x) ⁻¹' s)) =
      (fun x => ∫⁻ y, F (x, y) ∂κ x) := by
    funext x
    change κ x ((fun y => y + w x) ⁻¹' s) =
      ∫⁻ y, ((fun y => y + w x) ⁻¹' s).indicator
        (fun _ => (1 : ℝ≥0∞)) y ∂κ x
    have hm : Measurable (fun y : E 2 => y + w x) :=
      measurable_id.add measurable_const
    rw [lintegral_indicator (hm hs), lintegral_const,
      Measure.restrict_apply_univ, one_mul]
  rw [he]
  exact ag_expect_meas hκ hF

private def agSlopes (b : ℝ) : Measure (E 2) :=
  volume.restrict (Metric.closedBall (0 : E 2) (2 * b))

private lemma ag_slopes_finite (b : ℝ) : IsFiniteMeasure (agSlopes b) := by
  constructor
  unfold agSlopes
  rw [Measure.restrict_apply_univ]
  exact (isCompact_closedBall (0 : E 2) (2 * b)).measure_lt_top

private def agLine (b u : ℝ) (κ : E 2 → Measure (E 2)) : Measure (E 2) :=
  (agSlopes b).bind (fun d => (κ d).map (fun y => y + u • d))

private lemma ag_line_map_meas {κ : E 2 → Measure (E 2)} {M : ℝ≥0∞}
    (hκ : agRegular κ M) (u : ℝ) :
    Measurable (fun d => (κ d).map (fun y => y + u • d)) := by
  have hw : Measurable (fun d : E 2 => u • d) := by fun_prop
  apply Measure.measurable_of_measurable_coe
  intro V hV
  have he : (fun d => (κ d).map (fun y => y + u • d) V) =
      (fun d => κ d ((fun y => y + u • d) ⁻¹' V)) := by
    funext d
    exact Measure.map_apply (measurable_id.add measurable_const) hV
  rw [he]
  exact ag_shift_meas hκ hw V hV

private lemma ag_line_apply {κ : E 2 → Measure (E 2)} {M : ℝ≥0∞}
    (hκ : agRegular κ M) (b u : ℝ) (s : Set (E 2)) (hs : MeasurableSet s) :
    agLine b u κ s =
      ∫⁻ d, κ d ((fun y => y + u • d) ⁻¹' s) ∂agSlopes b := by
  unfold agLine
  rw [Measure.bind_apply hs (ag_line_map_meas hκ u).aemeasurable]
  apply lintegral_congr
  intro d
  exact Measure.map_apply (measurable_id.add measurable_const) hs

open MeasureTheory.Measure in
private lemma ag_line_lintegral {κ : E 2 → Measure (E 2)} {M : ℝ≥0∞}
    (hκ : agRegular κ M) (b u : ℝ) {f : E 2 → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ v, f v ∂agLine b u κ) =
      ∫⁻ d, ∫⁻ y, f (y + u • d) ∂κ d ∂agSlopes b := by
  unfold agLine
  rw [lintegral_bind (ag_line_map_meas hκ u).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun d => ?_
  exact lintegral_map hf (measurable_id.add measurable_const)

private lemma ag_line_mass {κ : E 2 → Measure (E 2)} {M : ℝ≥0∞}
    (hκ : agRegular κ M) (b u : ℝ) :
    agLine b u κ univ ≤ M * agSlopes b univ := by
  rw [ag_line_apply hκ b u univ MeasurableSet.univ]
  calc
    _ ≤ ∫⁻ _d, M ∂agSlopes b := by
      refine lintegral_mono fun d => ?_
      simp only [Set.preimage_univ]
      exact hκ.2.1 d
    _ = _ := lintegral_const _

private lemma ag_line_regular {X : Type*} [MeasurableSpace X]
    {κ : X × E 2 → Measure (E 2)} {M : ℝ≥0∞} (hκ : agRegular κ M)
    (b : ℝ) {u : X → ℝ} (hu : Measurable u) :
    agRegular (fun x => agLine b (u x) (fun d => κ (x, d)))
      (M * agSlopes b univ) := by
  letI := ag_slopes_finite b
  have hsec (x : X) : agRegular (fun d => κ (x, d)) M :=
    ag_regular_comp hκ (measurable_const.prodMk measurable_id)
  refine ⟨ENNReal.mul_lt_top hκ.1 (measure_lt_top _ _),
    fun x => ag_line_mass (hsec x) b (u x), ?_⟩
  intro s hs
  let w := fun p : X × E 2 => u p.1 • p.2
  have hw : Measurable w := (hu.comp measurable_fst).smul measurable_snd
  have hF := ag_shift_meas hκ hw s hs
  have hconst : agRegular (fun _ : X => agSlopes b) (agSlopes b univ) :=
    ⟨measure_lt_top _ _, fun _ => le_rfl, fun _ _ => measurable_const⟩
  have he : (fun x => agLine b (u x) (fun d => κ (x, d)) s) =
      (fun x => ∫⁻ d, κ (x, d) ((fun y => y + w (x, d)) ⁻¹' s) ∂agSlopes b) := by
    funext x
    exact ag_line_apply (hsec x) b (u x) s hs
  rw [he]
  exact ag_expect_meas hconst hF

private lemma ag_joint_matrix_cont :
    Continuous (fun p : (E 3 × Mat 3 2) × E 2 =>
      agMatrix p.1.1 p.1.2 p.2) := by
  change Continuous (fun p : (E 3 × (Fin 2 → Fin 3 → ℝ)) × E 2 =>
    fun i : Fin 2 => (Fin.cons (p.2 i)
      (fun j : Fin 3 => p.1.2 i j + p.2 i * p.1.1 j) : Fin 4 → ℝ))
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [Fin.cons_zero]
    fun_prop
  · simp only [Fin.cons_succ]
    fun_prop

private lemma ag_matrix_cont (a : E 3) :
    Continuous (fun p : Mat 3 2 × E 2 => agMatrix a p.1 p.2) := by
  have hc : Continuous (fun _ : Mat 3 2 × E 2 => a) := continuous_const
  exact ag_joint_matrix_cont.comp
    ((hc.prodMk continuous_fst).prodMk continuous_snd)

private lemma ag_tst_regular {ι : Type*} [Fintype ι]
    (ν : ι → Kernel (Mat 4 2) (E 2)) {M : ℝ}
    (hm : ∀ A, (∑ i, ν i A univ) ≤ ENNReal.ofReal M)
    (a : E 3) (b : ℝ) (i : ι) :
    agRegular (fun p => agTst ν a b p i)
      (ENNReal.ofReal M * agSlopes b univ) := by
  let κ := fun q : (ℝ × Mat 3 2) × E 2 => ν i (agMatrix a q.1.2 q.2)
  have hκ : agRegular κ (ENNReal.ofReal M) := by
    refine ⟨ENNReal.ofReal_lt_top, fun q =>
      ag_individual_test ν hm i (agMatrix a q.1.2 q.2), ?_⟩
    intro s hs
    exact ((ν i).measurable_coe hs).comp
      ((ag_matrix_cont a).measurable.comp
        (measurable_fst.snd.prodMk measurable_snd))
  exact ag_line_regular hκ b measurable_fst

private lemma ag_tst_finite {ι : Type*} [Fintype ι]
    (ν : ι → Kernel (Mat 4 2) (E 2)) {M : ℝ}
    (hm : ∀ A, (∑ i, ν i A univ) ≤ ENNReal.ofReal M)
    (a : E 3) (b : ℝ) (p : ℝ × Mat 3 2) (i : ι) :
    IsFiniteMeasure (agTst ν a b p i) := by
  have h := ag_tst_regular ν hm a b i
  exact ⟨lt_of_le_of_lt (h.2.1 p) h.1⟩

private def agHeightPiece (b t : ℝ) (ρ : Measure (Z 4 2))
    (ν : Kernel (Mat 4 2) (E 2)) (q : E 3 × (ℝ × Mat 3 2)) : ℝ :=
  ∫ v, agDensity b t ((agSlice q.1 t q.2.1 ρ).map (PA q.2.2)) v ^ 2
    ∂agLine b q.2.1 (fun d => ν (agMatrix q.1 q.2.2 d))

private def agWindowDisk (b t : ℝ) (a : E 3) (u : ℝ)
    (A : Mat 4 2) (y : E 2) : Set (Z 4 2) :=
  {x | |agHeightCoord a x - u| ≤ t ^ (1.0015 : ℝ) ∧
    ‖PA A x - y‖ ≤ (1 + 4 * b) * t ^ (0.99999 : ℝ)}

private def agWindowMoment (b t : ℝ) (ρ : Measure (Z 4 2))
    (ν : Kernel (Mat 4 2) (E 2)) (a : E 3) (p : ℝ × Mat 3 2) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ y, ENNReal.ofReal
    ((t ^ (-(2 : ℝ)) *
      (ρ (agWindowDisk b t a p.1 (agMatrix a p.2 d) y)).toReal) ^ 2)
    ∂(ν (agMatrix a p.2 d)) ∂agSlopes b

private lemma ag_unpack_integral {X Y Z : Type}
    [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SigmaFinite (volume : Measure Z)]
    (e : X → Y × Z) (g : Y × Z → X)
    (he : MeasurePreserving e volume
      ((volume : Measure Y).prod (volume : Measure Z)))
    (hg : Measurable g) (hge : ∀ x, g (e x) = x)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ y, ∫⁻ z, f (g (y, z)) := by
  have hfg : Measurable (f ∘ g) := hf.comp hg
  calc
    _ = ∫⁻ x, (f ∘ g) (e x) := by
      exact lintegral_congr fun x => by simp only [Function.comp_apply, hge]
    _ = ∫⁻ p, (f ∘ g) p ∂((volume : Measure Y).prod (volume : Measure Z)) := by
      rw [← he.map_eq, lintegral_map hfg he.measurable]
    _ = _ := lintegral_prod _ hfg.aemeasurable

private lemma ag_pair_meas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => ![f x, g x]) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact hf
  · exact hg

private lemma ag_two_integral {X : Type} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)]
    {f : (Fin 2 → X) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ r : X, ∫⁻ s : X, f ![r, s] := by
  refine ag_unpack_integral (fun x : Fin 2 → X => (x 0, x 1))
    (fun p : X × X => ![p.1, p.2]) ?_
    (ag_pair_meas measurable_fst measurable_snd) ?_ hf
  · exact volume_preserving_piFinTwo (fun _ : Fin 2 => X)
  · intro x
    funext i
    fin_cases i <;> rfl

private def agCons (x : ℝ) (r : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons x r

private lemma ag_cons_meas {X : Type} [MeasurableSpace X]
    {f : X → ℝ} {g : X → Fin 3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => agCons (f x) (g x)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hf
  · exact (measurable_pi_apply j).comp hg

private lemma ag_row_integral {f : (Fin 4 → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r) = ∫⁻ x : ℝ, ∫⁻ s : Fin 3 → ℝ, f (agCons x s) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have he : MeasurePreserving e (volume : Measure (Fin 4 → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  refine ag_unpack_integral e (fun p : ℝ × (Fin 3 → ℝ) => agCons p.1 p.2)
    he (ag_cons_meas measurable_fst measurable_snd) ?_ hf
  intro r
  funext i
  fin_cases i <;> rfl

private def agPack (d : E 2) (B : Fin 2 → Fin 3 → ℝ) : Fin 2 → Fin 4 → ℝ :=
  fun i => agCons (d i) (B i)

private lemma ag_pack_meas :
    Measurable (fun p : E 2 × (Fin 2 → Fin 3 → ℝ) => agPack p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact ag_cons_meas
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable.comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd)

private lemma ag_matrix_integral {f : (Fin 2 → Fin 4 → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ A, f A) =
      ∫⁻ d : E 2, ∫⁻ B : Fin 2 → Fin 3 → ℝ, f (agPack d B) := by
  let G := fun d : E 2 => ∫⁻ B : Fin 2 → Fin 3 → ℝ, f (agPack d B)
  have hG : Measurable G := (hf.comp ag_pack_meas).lintegral_prod_right'
  have hG' : Measurable (fun v : Fin 2 → ℝ => G (WithLp.toLp 2 v)) :=
    hG.comp (PiLp.continuous_toLp 2 _).measurable
  have hpair : Measurable (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      f ![p.1, p.2]) :=
    hf.comp (ag_pair_meas measurable_fst measurable_snd)
  have hrow : Measurable (fun r : Fin 4 → ℝ =>
      ∫⁻ s : Fin 4 → ℝ, f ![r, s]) :=
    hpair.lintegral_prod_right'
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ r : Fin 3 → ℝ, ∫⁻ s : Fin 4 → ℝ,
        f ![agCons x r, s] := by
      rw [ag_two_integral hf, ag_row_integral hrow]
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, G (WithLp.toLp 2 ![x, y]) := by
      refine lintegral_congr fun x => ?_
      let F := fun (r : Fin 3 → ℝ) (y : ℝ) (s : Fin 3 → ℝ) =>
        f ![agCons x r, agCons y s]
      have hF : Measurable (fun p : ((Fin 3 → ℝ) × ℝ) × (Fin 3 → ℝ) =>
          F p.1.1 p.1.2 p.2) :=
        hf.comp (ag_pair_meas
          (ag_cons_meas measurable_const measurable_fst.fst)
          (ag_cons_meas measurable_fst.snd measurable_snd))
      have hswap : Measurable (Function.uncurry
          (fun (r : Fin 3 → ℝ) (y : ℝ) => ∫⁻ s : Fin 3 → ℝ, F r y s)) :=
        hF.lintegral_prod_right'
      calc
        _ = ∫⁻ r : Fin 3 → ℝ, ∫⁻ y : ℝ, ∫⁻ s : Fin 3 → ℝ, F r y s := by
          refine lintegral_congr fun r => ?_
          exact ag_row_integral
            (hf.comp (ag_pair_meas
              (measurable_const (a := agCons x r)) measurable_id))
        _ = ∫⁻ y : ℝ, ∫⁻ r : Fin 3 → ℝ, ∫⁻ s : Fin 3 → ℝ, F r y s :=
          lintegral_lintegral_swap hswap.aemeasurable
        _ = _ := by
          refine lintegral_congr fun y => ?_
          let d : E 2 := WithLp.toLp 2 ![x, y]
          have hm : Measurable (fun B : Fin 2 → Fin 3 → ℝ => f (agPack d B)) :=
            hf.comp (ag_pack_meas.comp (measurable_const.prodMk measurable_id))
          change _ = ∫⁻ B : Fin 2 → Fin 3 → ℝ, f (agPack d B)
          rw [ag_two_integral hm]
          refine lintegral_congr fun r => lintegral_congr fun s => ?_
          have he : agPack d ![r, s] = ![agCons x r, agCons y s] := by
            funext i
            fin_cases i <;> rfl
          rw [he]
    _ = ∫⁻ v : Fin 2 → ℝ, G (WithLp.toLp 2 v) :=
      (ag_two_integral hG').symm
    _ = ∫⁻ d : E 2, G d := by
      have hp := PiLp.volume_preserving_ofLp (Fin 2)
      rw [← hp.map_eq, lintegral_map hG' hp.measurable]
      <;> rfl

private lemma ag_shear_full (a : E 3) {f : Mat 4 2 → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ B : Mat 3 2, ∫⁻ d : E 2, f (agMatrix a B d)) =
      ∫⁻ A : Mat 4 2, f A := by
  have hm : Measurable (Function.uncurry
      (fun (B : Mat 3 2) (d : E 2) => f (agMatrix a B d))) :=
    hf.comp (ag_matrix_cont a).measurable
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hfull := ag_matrix_integral
    (f := (f : (Fin 2 → Fin 4 → ℝ) → ℝ≥0∞)) hf
  refine Eq.trans ?_ hfull.symm
  refine lintegral_congr fun d => ?_
  let D : Fin 2 → Fin 3 → ℝ := fun i j => d i * a j
  let g : (Fin 2 → Fin 3 → ℝ) → ℝ≥0∞ := fun B => f (agPack d B)
  change (∫⁻ B : Fin 2 → Fin 3 → ℝ, g (B + D)) =
    ∫⁻ B : Fin 2 → Fin 3 → ℝ, g B
  rw [lintegral_add_right_eq_self]

private def agHeightLaw : Measure (E 3 × ℝ) :=
  (volume.restrict (Metric.ball (0 : E 3) 1)).prod volume

private def agWinFn (b t : ℝ) (ρ : Measure (Z 4 2))
    (p : ((E 3 × ℝ) × Mat 4 2) × E 2) : ℝ≥0∞ :=
  ENNReal.ofReal ((t ^ (-(2 : ℝ)) *
    (ρ (agWindowDisk b t p.1.1.1 p.1.1.2 p.1.2 p.2)).toReal) ^ 2)

private def agProjectedDisk (b t : ℝ) (A : Mat 4 2) (y : E 2) :
    Set (Z 4 2) :=
  {x | ‖PA A x - y‖ ≤ (1 + 4 * b) * t ^ (0.99999 : ℝ)}

private def agHeightEnergy (t : ℝ) (μ : Measure (Z 4 2)) : ℝ≥0∞ :=
  ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
    ∫⁻ w : Z 4 2 × Z 4 2,
      ENNReal.ofReal ((t ^ (1.0015 : ℝ) + ‖w.1.1 - w.2.1‖)⁻¹) ∂(μ.prod μ)

private lemma ag_height_pick :
    ∃ A : ℝ, 0 < A ∧ ∀ (F : E 3 → ℝ≥0∞) (C : ℝ), 0 < C →
      (∫⁻ a in Metric.ball (0 : E 3) 1, F a) ≤ ENNReal.ofReal C →
      ∃ a : E 3, ‖a‖ ≤ 1 ∧ F a ≤ ENNReal.ofReal (A * C) := by
  let V := Metric.ball (0 : E 3) 1
  let m := (volume : Measure (E 3)) V
  have hm : m < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E 3) 1).measure_lt_top
  have hm0 : 0 < m :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hm' : 0 < m.toReal := ENNReal.toReal_pos hm0.ne' hm.ne
  let A := 2 / m.toReal
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  intro F C hC hbound
  by_contra hnone
  have hlow : ENNReal.ofReal (A * C) * m ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ _a in V, ENNReal.ofReal (A * C) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ a in V, F a := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (show MeasurableSet V from
          Metric.isOpen_ball.measurableSet)] with a ha
        have ha' : ‖a‖ ≤ 1 := by
          rw [Metric.mem_ball, dist_zero_right] at ha
          exact ha.le
        exact le_of_not_ge fun h => hnone ⟨a, ha', h⟩
      _ ≤ _ := hbound
  have he : ENNReal.ofReal (2 * C) ≤ ENNReal.ofReal C := by
    calc
      _ = ENNReal.ofReal (A * C * m.toReal) := by
        congr 1
        unfold A
        field_simp
      _ = ENNReal.ofReal (A * C) * m := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A * C),
          ENNReal.ofReal_toReal hm.ne]
      _ ≤ _ := hlow
  linarith [(ENNReal.ofReal_le_ofReal_iff hC.le).mp he]

private lemma ag_sum_apply {ι : Type*} (I : Finset ι)
    (μ : ι → Measure (E 2)) (s : Set (E 2)) :
    (∑ i ∈ I, μ i) s = ∑ i ∈ I, μ i s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.add_apply, ih]

private lemma ag_sum_finite {ι : Type*} [Fintype ι]
    (μ : ι → Measure (E 2)) [∀ i, IsFiniteMeasure (μ i)] :
    IsFiniteMeasure (∑ i, μ i) := by
  constructor
  rw [ag_sum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _

private lemma ag_integral_sum {ι : Type*} [Fintype ι]
    (μ : ι → Measure (E 2)) (f : E 2 → ℝ)
    (hi : ∀ i, Integrable f (μ i)) :
    (∫ x, f x ∂(∑ i, μ i)) = ∑ i, ∫ x, f x ∂μ i := by
  classical
  have aux (I : Finset ι) :
      Integrable f (∑ i ∈ I, μ i) ∧
      (∫ x, f x ∂(∑ i ∈ I, μ i)) = ∑ i ∈ I, ∫ x, f x ∂μ i := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hmem ih =>
      rw [Finset.sum_insert hmem, Finset.sum_insert hmem]
      refine ⟨(hi i).add_measure ih.1, ?_⟩
      rw [integral_add_measure (hi i) ih.1, ih.2]
  exact (aux Finset.univ).2

private def agTrace (t : ℝ) (μ : Measure (E 2)) : ℝ :=
  ∫ v, Real.sqrt (agGaussian t μ v) ∂μ

private lemma ag_trace_nonneg (t : ℝ) (μ : Measure (E 2)) :
    0 ≤ agTrace t μ :=
  integral_nonneg fun _ => Real.sqrt_nonneg _

private lemma ag_root_sum {ι : Type*} [Fintype ι] (t : ℝ)
    (ζ : ι → Measure (E 2)) [∀ i, IsFiniteMeasure (ζ i)] (v : E 2) :
    Real.sqrt (agGaussian t (∑ i, ζ i) v) = agRoot t ζ v := by
  unfold agRoot agGaussian
  rw [ag_integral_sum ζ _ (fun i => ag_gaussian_integrable t (ζ i) v),
    Finset.mul_sum]

private lemma ag_d_sum {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t)
    (ζ : ι → Measure (E 2)) [∀ i, IsFiniteMeasure (ζ i)] :
    agD t ζ = agTrace t (∑ i, ζ i) := by
  unfold agD agTrace
  simp_rw [ag_root_sum t ζ]
  exact (ag_integral_sum ζ (agRoot t ζ)
    (fun i => ag_root_integrable ht ζ (ζ i))).symm

private lemma ag_trace_meas {X : Type*} [MeasurableSpace X]
    {κ : X → Measure (E 2)} {M : ℝ≥0∞} (hκ : agRegular κ M)
    {t : ℝ} (ht : 0 < t) :
    Measurable (fun x => agTrace t (κ x)) := by
  have hfin (x : X) : IsFiniteMeasure (κ x) :=
    ⟨lt_of_le_of_lt (hκ.2.1 x) hκ.1⟩
  let F := fun q : (X × E 2) × E 2 =>
    Real.exp (-‖q.1.2 - q.2‖ ^ 2 / (2 * (2 * t) ^ 2))
  have hF : Measurable F := by
    unfold F
    fun_prop
  have hG : Measurable (fun p : X × E 2 => agGaussian t (κ p.1) p.2) := by
    have hreg : agRegular (fun p : X × E 2 => κ p.1) M :=
      ag_regular_comp hκ measurable_fst
    have hi (p : X × E 2) : Integrable (fun w => F (p, w)) (κ p.1) := by
      letI := hfin p.1
      exact ag_gaussian_integrable t (κ p.1) p.2
    exact measurable_const.mul
      (ag_real_expect_meas hreg hF (fun _ => (Real.exp_pos _).le) hi)
  have hs : Measurable (fun p : X × E 2 =>
      Real.sqrt (agGaussian t (κ p.1) p.2)) :=
    Real.continuous_sqrt.measurable.comp hG
  refine ag_real_expect_meas hκ hs (fun _ => Real.sqrt_nonneg _) ?_
  intro x
  letI := hfin x
  let C := Real.sqrt ((2 * t) ^ (-(2 : ℝ)) * (κ x univ).toReal)
  have hm : Measurable (fun v => Real.sqrt (agGaussian t (κ x) v)) :=
    Real.continuous_sqrt.measurable.comp (ag_gaussian_meas t (κ x))
  refine (integrable_const C).mono' hm.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (ag_gaussian_le ht (κ x) v)

private lemma ag_line_sum {ι : Type*} [Fintype ι]
    (κ : ι → E 2 → Measure (E 2)) {M : ℝ≥0∞}
    (hκ : ∀ i, agRegular (κ i) M)
    (hTotal : agRegular (fun d => ∑ i, κ i d) M)
    (b u : ℝ) :
    agLine b u (fun d => ∑ i, κ i d) =
      ∑ i, agLine b u (κ i) := by
  ext s hs
  rw [ag_line_apply hTotal b u s hs, ag_sum_apply]
  have hw : Measurable (fun d : E 2 => u • d) := by fun_prop
  have he (d : E 2) :
      (∑ i, κ i d) ((fun y => y + u • d) ⁻¹' s) =
        ∑ i, κ i d ((fun y => y + u • d) ⁻¹' s) :=
    ag_sum_apply _ _ _
  simp_rw [he]
  rw [lintegral_finsetSum Finset.univ
    (f := fun i d => κ i d ((fun y => y + u • d) ⁻¹' s))
    (fun i _ => ag_shift_meas (hκ i) hw s hs)]
  exact Finset.sum_congr rfl fun i _ => (ag_line_apply (hκ i) b u s hs).symm

private lemma ag_regular_sum {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] (κ : ι → X → Measure (E 2))
    {M : ℝ≥0∞} (hM : M < ⊤)
    (hm : ∀ x, (∑ i, κ i x univ) ≤ M)
    (hκ : ∀ i s, MeasurableSet s → Measurable (fun x => κ i x s)) :
    agRegular (fun x => ∑ i, κ i x) M := by
  refine ⟨hM, ?_, ?_⟩
  · intro x
    rw [ag_sum_apply]
    exact hm x
  · intro s hs
    simp_rw [ag_sum_apply]
    exact Finset.measurable_sum _ fun i _ => hκ i s hs

private lemma ag_box_three_finite {b : ℝ} (hb : 0 < b) :
    (volume : Measure (Mat 3 2)) (box 3 2 (2 * b)) < ⊤ := by
  change (volume : Measure (Fin 2 → Fin 3 → ℝ))
    {A | ∀ i j, |A i j| ≤ 2 * b} < ⊤
  refine lt_of_le_of_lt (measure_mono ?_)
    (isCompact_closedBall (0 : Fin 2 → Fin 3 → ℝ) (2 * b)).measure_lt_top
  intro A hA
  have hb' : 0 ≤ 2 * b := by positivity
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hb']
  intro i
  rw [pi_norm_le_iff_of_nonneg hb']
  intro j
  rw [Real.norm_eq_abs]
  exact hA i j

private def agMk3 (u : ℝ) (z : E 2) : E 3 :=
  WithLp.toLp 2 (Fin.cons u (fun i : Fin 2 => z i))

private def agTail3 (q : E 3) : E 2 :=
  WithLp.toLp 2 (fun i : Fin 2 => q i.succ)

private lemma ag_mk3_zero (u : ℝ) (z : E 2) : agMk3 u z 0 = u := rfl

private lemma ag_tail3_mk3 (u : ℝ) (z : E 2) : agTail3 (agMk3 u z) = z := by
  ext i
  simp [agTail3, agMk3]

private lemma ag_mk3_split3 (q : E 3) : agMk3 (q 0) (agTail3 q) = q := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [agMk3, agTail3]

private lemma ag_mk3_cont : Continuous (fun p : ℝ × E 2 => agMk3 p.1 p.2) := by
  unfold agMk3
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact continuous_fst
  · simp only [Fin.cons_succ]
    exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

private lemma ag_tail3_cont : Continuous agTail3 := by
  unfold agTail3
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact PiLp.continuous_apply 2 _ i.succ

private lemma ag_norm_sq_mk3 (u : ℝ) (z : E 2) :
    ‖agMk3 u z‖ ^ 2 = u ^ 2 + ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [agMk3, Real.norm_eq_abs]

private lemma ag_norm_sq_split3 (q : E 3) :
    ‖q‖ ^ 2 = (q 0) ^ 2 + ‖agTail3 q‖ ^ 2 := by
  conv_lhs => rw [← ag_mk3_split3 q]
  exact ag_norm_sq_mk3 _ _

private lemma ag_mk3_sub (u₁ u₂ : ℝ) (z₁ z₂ : E 2) :
    agMk3 u₁ z₁ - agMk3 u₂ z₂ = agMk3 (u₁ - u₂) (z₁ - z₂) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [agMk3]

private lemma ag_mk3_add (u₁ u₂ : ℝ) (z₁ z₂ : E 2) :
    agMk3 u₁ z₁ + agMk3 u₂ z₂ = agMk3 (u₁ + u₂) (z₁ + z₂) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [agMk3]

private lemma ag_mk3_smul (c u : ℝ) (z : E 2) :
    c • agMk3 u z = agMk3 (c * u) (c • z) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [agMk3]

private lemma ag_lintegral_e3 {f : E 3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q : E 3, f q) = ∫⁻ u : ℝ, ∫⁻ z : E 2, f (agMk3 u z) := by
  have hp3 := PiLp.volume_preserving_ofLp (Fin 3)
  have hf3 : Measurable (fun v : Fin 3 → ℝ => f (WithLp.toLp 2 v)) :=
    hf.comp (PiLp.continuous_toLp 2 _).measurable
  have h1 : (∫⁻ q : E 3, f q) = ∫⁻ v : Fin 3 → ℝ, f (WithLp.toLp 2 v) := by
    rw [← hp3.map_eq, lintegral_map hf3 hp3.measurable]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he : MeasurePreserving e (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hcons : Measurable (fun p : ℝ × (Fin 2 → ℝ) =>
      Fin.cons (α := fun _ : Fin 3 => ℝ) p.1 p.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have h2 : (∫⁻ v : Fin 3 → ℝ, f (WithLp.toLp 2 v)) =
      ∫⁻ u : ℝ, ∫⁻ w : Fin 2 → ℝ, f (WithLp.toLp 2 (Fin.cons (α := fun _ : Fin 3 => ℝ) u w)) := by
    refine ag_unpack_integral e
      (fun p : ℝ × (Fin 2 → ℝ) => Fin.cons (α := fun _ : Fin 3 => ℝ) p.1 p.2)
      he hcons ?_ hf3
    intro v
    funext i
    fin_cases i <;> rfl
  rw [h1, h2]
  refine lintegral_congr fun u => ?_
  have hp2 := PiLp.volume_preserving_ofLp (Fin 2)
  have hfu : Measurable (fun w : Fin 2 → ℝ =>
      f (WithLp.toLp 2 (Fin.cons (α := fun _ : Fin 3 => ℝ) u w))) :=
    hf3.comp (hcons.comp (measurable_const.prodMk measurable_id))
  rw [← hp2.map_eq, lintegral_map hfu hp2.measurable]
  rfl

private lemma ag_gauss2_lt_top :
    (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))) < ⊤ := by
  have hp2 := PiLp.volume_preserving_ofLp (Fin 2)
  let g : (Fin 2 → ℝ) → ℝ≥0∞ :=
    fun v => ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 v‖ ^ 2 / 32))
  have hg : Measurable g := by
    unfold g
    fun_prop
  have h1 : (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))) =
      ∫⁻ v : Fin 2 → ℝ, g v := by
    rw [← hp2.map_eq, lintegral_map hg hp2.measurable]
  rw [h1, ag_two_integral hg]
  have hsplit (x y : ℝ) :
      g ![x, y] = ENNReal.ofReal (Real.exp (-(1 / 32) * x ^ 2)) *
        ENNReal.ofReal (Real.exp (-(1 / 32) * y ^ 2)) := by
    unfold g
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
    ring
  simp_rw [hsplit]
  have h1d : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(1 / 32 : ℝ) * x ^ 2))) < ⊤ := by
    have hi := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 32)
    have hlt := hi.2
    change (∫⁻ x : ℝ, ‖Real.exp (-(1 / 32 : ℝ) * x ^ 2)‖ₑ) < ⊤ at hlt
    simpa [ag_enorm_nonneg (Real.exp_pos _).le] using hlt
  have hmy : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-(1 / 32 : ℝ) * y ^ 2))) := by
    fun_prop
  calc
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(1 / 32) * x ^ 2)) *
        ENNReal.ofReal (Real.exp (-(1 / 32) * y ^ 2)))
      = (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(1 / 32) * x ^ 2))) *
        (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(1 / 32) * y ^ 2))) := by
      simp_rw [lintegral_const_mul _ hmy]
      rw [lintegral_mul_const _ hmy]
    _ < ⊤ := ENNReal.mul_lt_top h1d h1d

private def agWide (t : ℝ) (μ : Measure (E 2)) (z : E 2) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
    ∫⁻ w, ENNReal.ofReal (Real.exp (-‖z - w‖ ^ 2 / (16 * t ^ 2))) ∂μ

private lemma ag_wide_meas (t : ℝ) (μ : Measure (E 2)) [IsFiniteMeasure μ] :
    Measurable (agWide t μ) := by
  unfold agWide
  have hF : Measurable (fun p : E 2 × E 2 =>
      ENNReal.ofReal (Real.exp (-‖p.1 - p.2‖ ^ 2 / (16 * t ^ 2)))) := by
    fun_prop
  exact measurable_const.mul hF.lintegral_prod_right'

private lemma ag_v2_pos :
    0 < ((volume : Measure (E 2)) (Metric.ball (0 : E 2) 1)).toReal := by
  have hp : 0 < (volume : Measure (E 2)) (Metric.ball (0 : E 2) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hf : (volume : Measure (E 2)) (Metric.ball (0 : E 2) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E 2) 1).measure_lt_top
  exact ENNReal.toReal_pos hp.ne' hf.ne

private lemma ag_v3_pos :
    0 < ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal := by
  have hp : 0 < (volume : Measure (E 3)) (Metric.ball (0 : E 3) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hf : (volume : Measure (E 3)) (Metric.ball (0 : E 3) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E 3) 1).measure_lt_top
  exact ENNReal.toReal_pos hp.ne' hf.ne

private lemma ag_trace_le_wide {t : ℝ} (ht : 0 < t)
    (μ : Measure (E 2)) [IsFiniteMeasure μ] :
    ENNReal.ofReal (agTrace t μ) ≤
      ENNReal.ofReal (4 * Real.exp (1 / 8) /
        ((volume : Measure (E 2)) (Metric.ball (0 : E 2) 1)).toReal) *
      ∫⁻ z : E 2, agWide t μ z ^ (3 / 2 : ℝ) := by
  let V₂ := ((volume : Measure (E 2)) (Metric.ball (0 : E 2) 1)).toReal
  have hV₂ : 0 < V₂ := ag_v2_pos
  have hV₂_lt : (volume : Measure (E 2)) (Metric.ball (0 : E 2) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E 2) 1).measure_lt_top
  have hball (v : E 2) :
      (volume : Measure (E 2)) (Metric.closedBall v t) =
        ENNReal.ofReal (t ^ 2 * V₂) := by
    rw [Measure.addHaar_closedBall volume v ht.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (sq_nonneg t), ENNReal.ofReal_toReal hV₂_lt.ne]
  have hpt (v z : E 2) (hz : z ∈ Metric.closedBall v t) :
      ENNReal.ofReal (Real.sqrt (agGaussian t μ v)) ≤
        ENNReal.ofReal (Real.exp (1 / 8)) *
        ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
        agWide t μ z ^ (1 / 2 : ℝ) := by
    have hzv : ‖z - v‖ ≤ t := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hG : ENNReal.ofReal (agGaussian t μ v) ≤
        ENNReal.ofReal (Real.exp (1 / 8)) * agWide t μ z := by
      unfold agGaussian agWide
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * t) ^ (-(2 : ℝ))),
        ofReal_integral_eq_lintegral_ofReal (ag_gaussian_integrable t μ v)
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
        mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [← lintegral_const_mul _ (by fun_prop : Measurable fun w : E 2 =>
        ENNReal.ofReal (Real.exp (-‖z - w‖ ^ 2 / (16 * t ^ 2))))]
      refine lintegral_mono fun w => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have htri : ‖z - w‖ ≤ ‖z - v‖ + ‖v - w‖ := norm_sub_le_norm_sub_add_norm_sub z v w
      have hsq : ‖z - w‖ ^ 2 ≤ 2 * t ^ 2 + 2 * ‖v - w‖ ^ 2 := by
        have h1 : ‖z - w‖ ^ 2 ≤ (‖z - v‖ + ‖v - w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : ‖z - v‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzv 2
        nlinarith [sq_nonneg (‖z - v‖ - ‖v - w‖)]
      have ht2 : 0 < 16 * t ^ 2 := by positivity
      rw [div_le_iff₀ (show 0 < 2 * (2 * t) ^ 2 by positivity)]
      have h3 : (1 / 8 + -‖z - w‖ ^ 2 / (16 * t ^ 2)) * (2 * (2 * t) ^ 2) =
          t ^ 2 - ‖z - w‖ ^ 2 / 2 := by
        field_simp
        ring
      rw [h3]
      linarith
    have hsqrt : ENNReal.ofReal (Real.sqrt (agGaussian t μ v)) ≤
        ENNReal.ofReal (Real.exp (1 / 16)) * agWide t μ z ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (ag_gaussian_nonneg ht μ v) (by norm_num)]
      calc
        ENNReal.ofReal (agGaussian t μ v) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (Real.exp (1 / 8)) * agWide t μ z) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hG (by norm_num)
        _ = ENNReal.ofReal (Real.exp (1 / 8)) ^ (1 / 2 : ℝ) * agWide t μ z ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = ENNReal.ofReal (Real.exp (1 / 16)) * agWide t μ z ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
            ← Real.exp_mul]
          norm_num
    have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (1 / 16)) *
        ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.one_le_exp_iff]
      have h2 : ‖z - v‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzv 2
      have : ‖z - v‖ ^ 2 / (16 * t ^ 2) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [neg_div]
      linarith
    calc
      ENNReal.ofReal (Real.sqrt (agGaussian t μ v))
        = 1 * ENNReal.ofReal (Real.sqrt (agGaussian t μ v)) := (one_mul _).symm
      _ ≤ (ENNReal.ofReal (Real.exp (1 / 16)) *
            ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2)))) *
          (ENNReal.ofReal (Real.exp (1 / 16)) * agWide t μ z ^ (1 / 2 : ℝ)) :=
        mul_le_mul' hexp hsqrt
      _ = (ENNReal.ofReal (Real.exp (1 / 16)) * ENNReal.ofReal (Real.exp (1 / 16))) *
          ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
          agWide t μ z ^ (1 / 2 : ℝ) := by ring
      _ = ENNReal.ofReal (Real.exp (1 / 8)) *
          ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
          agWide t μ z ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        norm_num
  have hv_bound (v : E 2) :
      ENNReal.ofReal (Real.sqrt (agGaussian t μ v)) ≤
        ENNReal.ofReal (4 * Real.exp (1 / 8) / V₂) *
        ∫⁻ z : E 2,
          ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
          ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
          agWide t μ z ^ (1 / 2 : ℝ) := by
    have hm_exp : Measurable (fun z : E 2 =>
        ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2)))) := by fun_prop
    have hm_prod : Measurable (fun z : E 2 =>
        ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
        agWide t μ z ^ (1 / 2 : ℝ)) :=
      hm_exp.mul ((ag_wide_meas t μ).pow_const _)
    have havg : ENNReal.ofReal (t ^ 2 * V₂) *
        ENNReal.ofReal (Real.sqrt (agGaussian t μ v)) ≤
        ENNReal.ofReal (Real.exp (1 / 8)) *
        ∫⁻ z : E 2,
          ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
          agWide t μ z ^ (1 / 2 : ℝ) := by
      calc
        ENNReal.ofReal (t ^ 2 * V₂) *
            ENNReal.ofReal (Real.sqrt (agGaussian t μ v))
          = ∫⁻ _z in Metric.closedBall v t,
              ENNReal.ofReal (Real.sqrt (agGaussian t μ v)) := by
            rw [lintegral_const, Measure.restrict_apply_univ, hball v, mul_comm]
        _ ≤ ∫⁻ z in Metric.closedBall v t,
              ENNReal.ofReal (Real.exp (1 / 8)) *
              ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
              agWide t μ z ^ (1 / 2 : ℝ) := by
            refine setLIntegral_mono_ae ?_ ?_
            · exact ((measurable_const.mul hm_exp).mul
                ((ag_wide_meas t μ).pow_const _)).aemeasurable
            · exact Filter.Eventually.of_forall fun z hz => hpt v z hz
        _ ≤ ∫⁻ z : E 2,
              ENNReal.ofReal (Real.exp (1 / 8)) *
              (ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
              agWide t μ z ^ (1 / 2 : ℝ)) := by
            simp_rw [mul_assoc]
            exact setLIntegral_le_lintegral _ _
        _ = _ := lintegral_const_mul _ hm_prod
    have hinv : ENNReal.ofReal ((t ^ 2 * V₂)⁻¹) * ENNReal.ofReal (t ^ 2 * V₂) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
        ENNReal.ofReal_one]
    have hcoeff : (t ^ 2 * V₂)⁻¹ * Real.exp (1 / 8) =
        (4 * Real.exp (1 / 8) / V₂) * (2 * t) ^ (-(2 : ℝ)) := by
      rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        zpow_neg, zpow_two]
      field_simp
      ring
    calc
      ENNReal.ofReal (Real.sqrt (agGaussian t μ v))
        = ENNReal.ofReal ((t ^ 2 * V₂)⁻¹) *
            (ENNReal.ofReal (t ^ 2 * V₂) *
              ENNReal.ofReal (Real.sqrt (agGaussian t μ v))) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ ENNReal.ofReal ((t ^ 2 * V₂)⁻¹) *
            (ENNReal.ofReal (Real.exp (1 / 8)) *
              ∫⁻ z : E 2,
                ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
                agWide t μ z ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left havg bot_le
      _ = ENNReal.ofReal (4 * Real.exp (1 / 8) / V₂) *
            (ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
              ∫⁻ z : E 2,
                ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
                agWide t μ z ^ (1 / 2 : ℝ)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hcoeff,
            ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ = _ := by
          congr 1
          rw [← lintegral_const_mul _ hm_prod]
          refine lintegral_congr fun z => by ring
  have htr_int : Integrable (fun v => Real.sqrt (agGaussian t μ v)) μ := by
    let C := Real.sqrt ((2 * t) ^ (-(2 : ℝ)) * (μ univ).toReal)
    have hm : Measurable (fun v => Real.sqrt (agGaussian t μ v)) :=
      Real.continuous_sqrt.measurable.comp (ag_gaussian_meas t μ)
    refine (integrable_const C).mono' hm.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (ag_gaussian_le ht μ v)
  have hF_meas : Measurable (Function.uncurry fun (v z : E 2) =>
      ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
      ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
      agWide t μ z ^ (1 / 2 : ℝ)) := by
    change Measurable (fun p : E 2 × E 2 =>
      ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
      ENNReal.ofReal (Real.exp (-‖p.2 - p.1‖ ^ 2 / (16 * t ^ 2))) *
      agWide t μ p.2 ^ (1 / 2 : ℝ))
    have hm1 : Measurable (fun p : E 2 × E 2 =>
        ENNReal.ofReal (Real.exp (-‖p.2 - p.1‖ ^ 2 / (16 * t ^ 2)))) := by fun_prop
    exact (measurable_const.mul hm1).mul
      (((ag_wide_meas t μ).comp measurable_snd).pow_const _)
  unfold agTrace
  rw [ofReal_integral_eq_lintegral_ofReal htr_int
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
  calc
    (∫⁻ v, ENNReal.ofReal (Real.sqrt (agGaussian t μ v)) ∂μ)
      ≤ ∫⁻ v, ENNReal.ofReal (4 * Real.exp (1 / 8) / V₂) *
          (∫⁻ z : E 2,
            ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
            agWide t μ z ^ (1 / 2 : ℝ)) ∂μ :=
        lintegral_mono hv_bound
    _ = ENNReal.ofReal (4 * Real.exp (1 / 8) / V₂) *
          ∫⁻ v, ∫⁻ z : E 2,
            ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
            agWide t μ z ^ (1 / 2 : ℝ) ∂volume ∂μ :=
        lintegral_const_mul _ hF_meas.lintegral_prod_right'
    _ = ENNReal.ofReal (4 * Real.exp (1 / 8) / V₂) *
          ∫⁻ z : E 2, ∫⁻ v,
            ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
            agWide t μ z ^ (1 / 2 : ℝ) ∂μ ∂volume := by
        rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    _ = ENNReal.ofReal (4 * Real.exp (1 / 8) / V₂) *
          ∫⁻ z : E 2, agWide t μ z ^ (3 / 2 : ℝ) := by
        congr 1
        refine lintegral_congr fun z => ?_
        have hmv : Measurable (fun v : E 2 =>
            ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2)))) := by fun_prop
        calc
          (∫⁻ v, ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
              ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) *
              agWide t μ z ^ (1 / 2 : ℝ) ∂μ)
            = (∫⁻ v, ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
                ENNReal.ofReal (Real.exp (-‖z - v‖ ^ 2 / (16 * t ^ 2))) ∂μ) *
              agWide t μ z ^ (1 / 2 : ℝ) :=
              lintegral_mul_const _ (measurable_const.mul hmv)
          _ = agWide t μ z * agWide t μ z ^ (1 / 2 : ℝ) := by
              unfold agWide
              rw [lintegral_const_mul _ hmv]
          _ = agWide t μ z ^ (3 / 2 : ℝ) := by
              rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
                ENNReal.rpow_add_of_nonneg (1 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
                ENNReal.rpow_one]

private lemma ag_tube_isOpen (δ : ℝ) (ω a : E 3) :
    IsOpen (kakeyaTube3D δ ω a) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

private lemma ag_tube_vol_pos {δ : ℝ} (hδ : 0 < δ) (ω a : E 3) :
    0 < volume (kakeyaTube3D δ ω a) := by
  have hsub : Metric.ball a δ ⊆ kakeyaTube3D δ ω a := by
    intro x hx
    refine mem_biUnion (show (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) by
      constructor <;> norm_num) ?_
    simpa using hx
  exact (Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.mpr hδ)).trans_le (measure_mono hsub)

private lemma ag_tube_vol_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ω : E 3} (hω : ‖ω‖ = 1) (a : E 3) :
    volume (kakeyaTube3D δ ω a) ≤
      ENNReal.ofReal (24 *
        ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal * δ ^ 2) := by
  let V₃ := ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal
  have hV₃ : 0 < V₃ := ag_v3_pos
  have hV₃_lt : (volume : Measure (E 3)) (Metric.ball (0 : E 3) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E 3) 1).measure_lt_top
  let K : ℕ := Nat.ceil (1 / δ) + 1
  let c : ℕ → ℝ := fun j => -(1 / 2 : ℝ) + (j : ℝ) * δ
  have hsub : kakeyaTube3D δ ω a ⊆
      ⋃ j ∈ Finset.range K, Metric.ball (a + c j • ω) (2 * δ) := by
    intro x hx
    simp only [kakeyaTube3D, mem_iUnion] at hx
    obtain ⟨τ, hτ, hxτ⟩ := hx
    let j : ℕ := Nat.floor ((τ + 1 / 2) / δ)
    have hnn : 0 ≤ (τ + 1 / 2) / δ := div_nonneg (by linarith [hτ.1]) hδ.le
    have hle : (τ + 1 / 2) / δ ≤ 1 / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      linarith [hτ.2]
    have hjK : j < K := by
      have h1 : (j : ℝ) ≤ (τ + 1 / 2) / δ := Nat.floor_le hnn
      have h2 : (τ + 1 / 2) / δ ≤ (Nat.ceil (1 / δ) : ℝ) :=
        hle.trans (Nat.le_ceil _)
      have h3 : (j : ℝ) < (K : ℝ) := by
        unfold K
        push_cast
        linarith
      exact_mod_cast h3
    refine mem_biUnion (Finset.mem_range.mpr hjK) ?_
    rw [Metric.mem_ball] at hxτ ⊢
    have hjl : (j : ℝ) * δ ≤ τ + 1 / 2 := (le_div_iff₀ hδ).mp (Nat.floor_le hnn)
    have hju : τ + 1 / 2 < ((j : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
    have hdiff : |τ - c j| ≤ δ := by
      unfold c
      rw [abs_le]
      constructor <;> linarith
    calc
      dist x (a + c j • ω)
        ≤ dist x (a + τ • ω) + dist (a + τ • ω) (a + c j • ω) := dist_triangle _ _ _
      _ = dist x (a + τ • ω) + |τ - c j| * ‖ω‖ := by
          congr 1
          rw [dist_eq_norm]
          have : a + τ • ω - (a + c j • ω) = (τ - c j) • ω := by
            rw [sub_smul]
            abel
          rw [this, norm_smul, Real.norm_eq_abs]
      _ < δ + δ * 1 := by
          rw [hω]
          linarith
      _ = 2 * δ := by ring
  have hK_le : (K : ℝ) ≤ 3 / δ := by
    have h1 : (Nat.ceil (1 / δ) : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have h3 : 3 / δ = 3 * (1 / δ) := by ring
    unfold K
    push_cast
    linarith
  calc
    volume (kakeyaTube3D δ ω a)
      ≤ volume (⋃ j ∈ Finset.range K, Metric.ball (a + c j • ω) (2 * δ)) :=
        measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range K, volume (Metric.ball (a + c j • ω) (2 * δ)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _j ∈ Finset.range K,
          ENNReal.ofReal ((2 * δ) ^ 3 * V₃) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Measure.addHaar_ball volume _ (by positivity : (0 : ℝ) ≤ 2 * δ),
          finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hV₃_lt.ne]
    _ = (K : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ 3 * V₃) := by
        simp [Finset.sum_const, Finset.card_range]
    _ = ENNReal.ofReal ((K : ℝ) * ((2 * δ) ^ 3 * V₃)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (24 * V₃ * δ ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          (K : ℝ) * ((2 * δ) ^ 3 * V₃)
            ≤ (3 / δ) * ((2 * δ) ^ 3 * V₃) :=
              mul_le_mul_of_nonneg_right hK_le (by positivity)
          _ = 24 * V₃ * δ ^ 2 := by
              field_simp
              ring

private lemma ag_lintegral_tube_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ω : E 3} (hω : ‖ω‖ = 1) (a : E 3) (f : E 3 → ℂ) :
    (∫⁻ x in kakeyaTube3D δ ω a, ‖f x‖ₑ) ≤
      ENNReal.ofReal (24 *
        ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal * δ ^ 2) *
      kakeyaMaximal3D δ f ω := by
  have hpos : volume (kakeyaTube3D δ ω a) ≠ 0 := (ag_tube_vol_pos hδ ω a).ne'
  have hle := ag_tube_vol_le hδ hδ1 hω a
  have htop : volume (kakeyaTube3D δ ω a) ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hsup : (∫⁻ x in kakeyaTube3D δ ω a, ‖f x‖ₑ) / volume (kakeyaTube3D δ ω a) ≤
      kakeyaMaximal3D δ f ω :=
    le_iSup (fun a' => (∫⁻ x in kakeyaTube3D δ ω a', ‖f x‖ₑ) /
      volume (kakeyaTube3D δ ω a')) a
  calc
    (∫⁻ x in kakeyaTube3D δ ω a, ‖f x‖ₑ)
      = volume (kakeyaTube3D δ ω a) *
          ((∫⁻ x in kakeyaTube3D δ ω a, ‖f x‖ₑ) / volume (kakeyaTube3D δ ω a)) := by
        rw [mul_comm, ENNReal.div_mul_cancel hpos htop]
    _ ≤ _ := mul_le_mul' hle hsup

private lemma ag_householder_iso {ω : E 3} (hω : ‖ω‖ = 1) :
    ∃ U : E 3 ≃ₗᵢ[ℝ] E 3, U (EuclideanSpace.single 0 1) = ω := by
  let e₀ : E 3 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by
    unfold e₀
    simp
  by_cases h : ω = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ (E 3), h.symm⟩
  let u : E 3 := e₀ - ω
  have hu : u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  let f : E 3 →ₗ[ℝ] E 3 :=
    { toFun := fun x => x - (2 * inner ℝ x u / ‖u‖ ^ 2) • u
      map_add' := fun x y => by
        rw [inner_add_left, mul_add, add_div, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]
        rw [show 2 * (c * inner ℝ x u) / ‖u‖ ^ 2 = c * (2 * inner ℝ x u / ‖u‖ ^ 2) by ring,
          mul_smul, ← smul_sub] }
  have hinv : Function.Involutive f := by
    intro x
    change (x - (2 * inner ℝ x u / ‖u‖ ^ 2) • u) -
      (2 * inner ℝ (x - (2 * inner ℝ x u / ‖u‖ ^ 2) • u) u / ‖u‖ ^ 2) • u = x
    have hi : inner ℝ (x - (2 * inner ℝ x u / ‖u‖ ^ 2) • u) u = -inner ℝ x u := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hu2.ne']
      ring
    rw [hi]
    have : 2 * -inner ℝ x u / ‖u‖ ^ 2 = -(2 * inner ℝ x u / ‖u‖ ^ 2) := by ring
    rw [this, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := by
    intro x
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      let c : ℝ := 2 * inner ℝ x u / ‖u‖ ^ 2
      change inner ℝ (x - c • u) (x - c • u) = inner ℝ x x
      have hexp : inner ℝ (x - c • u) (x - c • u) =
          inner ℝ x x - 2 * c * inner ℝ x u + c ^ 2 * ‖u‖ ^ 2 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_comm u x, real_inner_self_eq_norm_sq u]
        ring
      rw [hexp]
      unfold c
      field_simp [hu2.ne']
      ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  let U : E 3 ≃ₗᵢ[ℝ] E 3 :=
    { toLinearEquiv := LinearEquiv.ofInvolutive f hinv
      norm_map' := hnorm }
  refine ⟨U, ?_⟩
  change e₀ - (2 * inner ℝ e₀ u / ‖u‖ ^ 2) • u = ω
  have h2 : 2 * inner ℝ e₀ u = ‖u‖ ^ 2 := by
    have hsub : ‖u‖ ^ 2 = ‖e₀‖ ^ 2 - 2 * inner ℝ e₀ ω + ‖ω‖ ^ 2 := by
      unfold u
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm ω e₀]
      ring
    have he : inner ℝ e₀ u = ‖e₀‖ ^ 2 - inner ℝ e₀ ω := by
      unfold u
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [he₀, hω] at hsub
    rw [he₀] at he
    linarith
  rw [h2, div_self hu2.ne', one_smul]
  unfold u
  abel

private lemma ag_tube_vol_eq_const {δ : ℝ} {ω : E 3} (hω : ‖ω‖ = 1) (a : E 3) :
    volume (kakeyaTube3D δ ω a) =
      volume (kakeyaTube3D δ (EuclideanSpace.single 0 1) 0) := by
  obtain ⟨U, hU⟩ := ag_householder_iso hω
  let e₀ : E 3 := EuclideanSpace.single 0 1
  have himg : kakeyaTube3D δ ω a = (fun x => a + U x) '' kakeyaTube3D δ e₀ 0 := by
    ext y
    constructor
    · intro hy
      simp only [kakeyaTube3D, mem_iUnion] at hy
      obtain ⟨τ, hτ, hyτ⟩ := hy
      refine ⟨U.symm (y - a), ?_, by simp⟩
      simp only [kakeyaTube3D, mem_iUnion]
      refine ⟨τ, hτ, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hyτ ⊢
      have h1 : U (U.symm (y - a) - (0 + τ • e₀)) = y - (a + τ • ω) := by
        rw [zero_add, map_sub, U.apply_symm_apply, map_smul, hU]
        abel
      rw [← U.norm_map, h1]
      exact hyτ
    · rintro ⟨x, hx, rfl⟩
      simp only [kakeyaTube3D, mem_iUnion] at hx ⊢
      obtain ⟨τ, hτ, hxτ⟩ := hx
      refine ⟨τ, hτ, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hxτ ⊢
      have h1 : a + U x - (a + τ • ω) = U (x - (0 + τ • e₀)) := by
        rw [zero_add, map_sub, map_smul, hU]
        abel
      rw [h1, U.norm_map]
      exact hxτ
  have hmp : MeasurePreserving (fun x => a + U x) volume volume :=
    (measurePreserving_add_left volume a).comp U.measurePreserving
  have hmeas : MeasurableSet (kakeyaTube3D δ e₀ 0) := (ag_tube_isOpen δ e₀ 0).measurableSet
  have hpre : (fun x => a + U x) ⁻¹' kakeyaTube3D δ ω a = kakeyaTube3D δ e₀ 0 := by
    rw [himg, Set.preimage_image_eq]
    intro x₁ x₂ h
    exact U.injective (add_left_cancel h)
  rw [← hmp.measure_preimage (ag_tube_isOpen δ ω a).measurableSet.nullMeasurableSet, hpre]

private lemma ag_tube_integral_lsc {δ : ℝ} (hδ : 0 < δ)
    {f : E 3 → ℂ} (hf : Measurable f) (a : E 3) :
    LowerSemicontinuous (fun ω : E 3 => ∫⁻ x in kakeyaTube3D δ ω a, ‖f x‖ₑ) := by
  intro ω₀ y hy
  let r : ℕ → ℝ := fun n => δ * (1 - 1 / ((n : ℝ) + 2))
  have hr_pos (n : ℕ) : 0 < r n := by
    unfold r
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact mul_pos hδ (by linarith)
  have hr_mono : Monotone r := by
    intro m n hmn
    unfold r
    apply mul_le_mul_of_nonneg_left _ hδ.le
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    linarith
  have hunion : kakeyaTube3D δ ω₀ a = ⋃ n : ℕ, kakeyaTube3D (r n) ω₀ a := by
    ext x
    constructor
    · intro hx
      simp only [kakeyaTube3D, mem_iUnion] at hx ⊢
      obtain ⟨τ, hτ, hxτ⟩ := hx
      rw [Metric.mem_ball] at hxτ
      have hgap : 0 < δ - dist x (a + τ • ω₀) := sub_pos.mpr hxτ
      obtain ⟨n, hn⟩ := exists_nat_gt (δ / (δ - dist x (a + τ • ω₀)))
      refine ⟨n, τ, hτ, ?_⟩
      rw [Metric.mem_ball]
      have h1 : δ / ((n : ℝ) + 2) < δ - dist x (a + τ • ω₀) := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : δ < (n : ℝ) * (δ - dist x (a + τ • ω₀)) :=
          (div_lt_iff₀ hgap).mp hn
        nlinarith
      unfold r
      have : δ * (1 - 1 / ((n : ℝ) + 2)) = δ - δ / ((n : ℝ) + 2) := by ring
      linarith
    · intro hx
      simp only [kakeyaTube3D, mem_iUnion] at hx ⊢
      obtain ⟨n, τ, hτ, hxτ⟩ := hx
      refine ⟨τ, hτ, ?_⟩
      rw [Metric.mem_ball] at hxτ ⊢
      have hrle : r n ≤ δ := by
        unfold r
        have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
        nlinarith
      exact hxτ.trans_le hrle
  have hsup : (∫⁻ x in kakeyaTube3D δ ω₀ a, ‖f x‖ₑ) =
      ⨆ n : ℕ, ∫⁻ x in kakeyaTube3D (r n) ω₀ a, ‖f x‖ₑ := by
    have hmono : Monotone (fun n x =>
        (kakeyaTube3D (r n) ω₀ a).indicator (fun x => ‖f x‖ₑ) x) := by
      intro m n hmn x
      apply Set.indicator_le_indicator_of_subset _ (fun _ => bot_le)
      intro z hz
      simp only [kakeyaTube3D, mem_iUnion] at hz ⊢
      obtain ⟨τ, hτ, hzτ⟩ := hz
      exact ⟨τ, hτ, Metric.ball_subset_ball (hr_mono hmn) hzτ⟩
    have hpoint (x : E 3) :
        (kakeyaTube3D δ ω₀ a).indicator (fun x => ‖f x‖ₑ) x =
          ⨆ n : ℕ, (kakeyaTube3D (r n) ω₀ a).indicator (fun x => ‖f x‖ₑ) x := by
      by_cases hx : x ∈ kakeyaTube3D δ ω₀ a
      · rw [Set.indicator_of_mem hx]
        rw [hunion, mem_iUnion] at hx
        obtain ⟨n₀, hn₀⟩ := hx
        refine le_antisymm ?_ (iSup_le fun n => ?_)
        · exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
        · by_cases hxn : x ∈ kakeyaTube3D (r n) ω₀ a
          · rw [Set.indicator_of_mem hxn]
          · rw [Set.indicator_of_notMem hxn]; exact bot_le
      · rw [Set.indicator_of_notMem hx]
        symm
        rw [ENNReal.iSup_eq_zero]
        intro n
        have hxn : x ∉ kakeyaTube3D (r n) ω₀ a := by
          intro hmem
          apply hx
          rw [hunion, mem_iUnion]
          exact ⟨n, hmem⟩
        rw [Set.indicator_of_notMem hxn]
    rw [← lintegral_indicator (ag_tube_isOpen δ ω₀ a).measurableSet]
    simp_rw [← lintegral_indicator (ag_tube_isOpen (r _) ω₀ a).measurableSet]
    rw [← lintegral_iSup
      (fun n => hf.eNorm.indicator (ag_tube_isOpen (r n) ω₀ a).measurableSet) hmono]
    exact lintegral_congr hpoint
  change y < ∫⁻ x in kakeyaTube3D δ ω₀ a, ‖f x‖ₑ at hy
  rw [hsup, lt_iSup_iff] at hy
  obtain ⟨n, hn⟩ := hy
  let ε : ℝ := δ / ((n : ℝ) + 2)
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [Metric.ball_mem_nhds ω₀ (by positivity : 0 < 2 * ε)] with ω hω
  have hsub : kakeyaTube3D (r n) ω₀ a ⊆ kakeyaTube3D δ ω a := by
    intro x hx
    simp only [kakeyaTube3D, mem_iUnion] at hx ⊢
    obtain ⟨τ, hτ, hxτ⟩ := hx
    refine ⟨τ, hτ, ?_⟩
    rw [Metric.mem_ball] at hxτ hω ⊢
    have hτ_abs : |τ| ≤ 1 / 2 := abs_le.mpr hτ
    have hd : dist (a + τ • ω₀) (a + τ • ω) < ε := by
      rw [dist_eq_norm]
      have : a + τ • ω₀ - (a + τ • ω) = τ • (ω₀ - ω) := by
        rw [smul_sub]
        abel
      rw [this, norm_smul, Real.norm_eq_abs]
      have hdist : ‖ω₀ - ω‖ < 2 * ε := by
        rw [← dist_eq_norm, dist_comm]
        exact hω
      calc
        |τ| * ‖ω₀ - ω‖ ≤ (1 / 2) * ‖ω₀ - ω‖ :=
          mul_le_mul_of_nonneg_right hτ_abs (norm_nonneg _)
        _ < (1 / 2) * (2 * ε) := mul_lt_mul_of_pos_left hdist (by norm_num)
        _ = ε := by ring
    have hrε : r n + ε = δ := by
      unfold r ε
      ring
    linarith [dist_triangle x (a + τ • ω₀) (a + τ • ω)]
  exact hn.trans_le (lintegral_mono_set hsub)

private lemma ag_kakeya_eq_on_sphere {δ : ℝ} (f : E 3 → ℂ) {ω : E 3} (hω : ‖ω‖ = 1) :
    kakeyaMaximal3D δ f ω =
      (⨆ a : E 3, ∫⁻ x in kakeyaTube3D δ ω a, ‖f x‖ₑ) /
        volume (kakeyaTube3D δ (EuclideanSpace.single 0 1) 0) := by
  unfold kakeyaMaximal3D
  simp_rw [ag_tube_vol_eq_const hω]
  exact (ENNReal.iSup_div _ _).symm

private def agDir (d : E 2) : E 3 :=
  ‖agMk3 1 d‖⁻¹ • agMk3 1 d

private lemma ag_mk3_one_norm_ge (d : E 2) : 1 ≤ ‖agMk3 1 d‖ := by
  have h : 1 ≤ ‖agMk3 1 d‖ ^ 2 := by
    rw [ag_norm_sq_mk3]
    nlinarith [norm_nonneg d]
  nlinarith [norm_nonneg (agMk3 1 d)]

private lemma ag_mk3_one_norm_pos (d : E 2) : 0 < ‖agMk3 1 d‖ :=
  lt_of_lt_of_le zero_lt_one (ag_mk3_one_norm_ge d)

private lemma ag_dir_cont : Continuous agDir := by
  unfold agDir
  have h1 : Continuous (fun d : E 2 => agMk3 1 d) :=
    ag_mk3_cont.comp (continuous_const.prodMk continuous_id)
  exact (h1.norm.inv₀ fun d => (ag_mk3_one_norm_pos d).ne').smul h1

private lemma ag_dir_norm (d : E 2) : ‖agDir d‖ = 1 := by
  unfold agDir
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (ag_mk3_one_norm_pos d).ne']

private lemma ag_dir_mem_sphere (d : E 2) : agDir d ∈ Metric.sphere (0 : E 3) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact ag_dir_norm d

private lemma ag_haar_smul_e2 :
    ∃ c : ℝ, 0 < c ∧
      (volume : Measure (E 2)) =
        ENNReal.ofReal c • Measure.hausdorffMeasure (2 : ℝ) := by
  let η : Measure (E 2) := Measure.hausdorffMeasure (2 : ℝ)
  haveI : η.IsAddHaarMeasure := by
    unfold η
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
    infer_instance
  let K : TopologicalSpace.PositiveCompacts (E 2) :=
    ⟨⟨Metric.closedBall (0 : E 2) 1, isCompact_closedBall _ _⟩,
      ⟨0, mem_interior_iff_mem_nhds.mpr
        (Metric.closedBall_mem_nhds _ (by norm_num))⟩⟩
  have hK : ∀ (μ : Measure (E 2)) [μ.IsAddHaarMeasure],
      0 < μ (K : Set (E 2)) ∧ μ (K : Set (E 2)) ≠ ⊤ := by
    intro μ _
    change 0 < μ (Metric.closedBall (0 : E 2) 1) ∧
      μ (Metric.closedBall (0 : E 2) 1) ≠ ⊤
    have hp : 0 < μ (Metric.ball (0 : E 2) 1) :=
      Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨hp.trans_le (measure_mono Metric.ball_subset_closedBall),
      (isCompact_closedBall (0 : E 2) 1).measure_lt_top.ne⟩
  let a := (volume : Measure (E 2)) (K : Set (E 2))
  let b := η (K : Set (E 2))
  have ha := hK volume
  have hb := hK η
  have hμ : (volume : Measure (E 2)) = a • Measure.addHaarMeasure K :=
    Measure.addHaarMeasure_unique volume K
  have hν : η = b • Measure.addHaarMeasure K :=
    Measure.addHaarMeasure_unique η K
  refine ⟨a.toReal / b.toReal,
    div_pos (ENNReal.toReal_pos ha.1.ne' ha.2)
      (ENNReal.toReal_pos hb.1.ne' hb.2), ?_⟩
  have he : ENNReal.ofReal (a.toReal / b.toReal) * b = a := by
    rw [← ENNReal.toReal_div,
      ENNReal.ofReal_toReal (ENNReal.div_ne_top ha.2 hb.1.ne'),
      ENNReal.div_mul_cancel hb.1.ne' hb.2]
  calc
    (volume : Measure (E 2)) = a • Measure.addHaarMeasure K := hμ
    _ = ENNReal.ofReal (a.toReal / b.toReal) • (b • Measure.addHaarMeasure K) := by
      rw [smul_smul, he]
    _ = ENNReal.ofReal (a.toReal / b.toReal) • η :=
      congrArg (fun m : Measure (E 2) =>
        ENNReal.ofReal (a.toReal / b.toReal) • m) hν.symm

private lemma ag_dir_map_le {b : ℝ} (hb : 0 < b) :
    ∃ C_jac : ℝ, 0 < C_jac ∧
      (agSlopes b).map agDir ≤ ENNReal.ofReal C_jac • sphereMeasure3D := by
  obtain ⟨c_H, hc_H, hhaar⟩ := ag_haar_smul_e2
  let B : Set (E 2) := Metric.closedBall (0 : E 2) (2 * b)
  let S : Set (E 3) := agDir '' B
  let ψ : E 3 → E 2 := fun s => (s 0)⁻¹ • agTail3 s
  have hinv (d : E 2) : ψ (agDir d) = d := by
    unfold ψ agDir
    rw [ag_mk3_smul, ag_mk3_zero, mul_one, inv_inv, ag_tail3_mk3,
      smul_smul, mul_inv_cancel₀ (ag_mk3_one_norm_pos d).ne', one_smul]
  let c₀ : ℝ := (1 + 2 * b)⁻¹
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  have hs0 {s : E 3} (hs : s ∈ S) : c₀ ≤ s 0 ∧ ‖s‖ = 1 := by
    rcases hs with ⟨d, hd, rfl⟩
    refine ⟨?_, ag_dir_norm d⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hd
    have hnorm : ‖agMk3 1 d‖ ≤ 1 + 2 * b := by
      have hsq : ‖agMk3 1 d‖ ^ 2 ≤ (1 + 2 * b) ^ 2 := by
        rw [ag_norm_sq_mk3]
        have h1 : ‖d‖ ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd 2
        nlinarith
      nlinarith [norm_nonneg (agMk3 1 d)]
    unfold agDir c₀
    rw [ag_mk3_smul, ag_mk3_zero, mul_one]
    exact inv_anti₀ (ag_mk3_one_norm_pos d) hnorm
  let K_lip : ℝ≥0 := ⟨(1 + 2 * b) ^ 2 + (1 + 2 * b), by positivity⟩
  have hLip : LipschitzOnWith K_lip ψ S := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    have h1 := hs0 hs
    have h2 := hs0 hs'
    have hs0_pos : 0 < s 0 := hc₀.trans_le h1.1
    have hs'0_pos : 0 < s' 0 := hc₀.trans_le h2.1
    have hcoord : |s 0 - s' 0| ≤ ‖s - s'‖ := by
      have hsq : (s 0 - s' 0) ^ 2 ≤ ‖s - s'‖ ^ 2 := by
        have := ag_norm_sq_split3 (s - s')
        have h0 : (s - s') 0 = s 0 - s' 0 := rfl
        rw [h0] at this
        nlinarith [sq_nonneg ‖agTail3 (s - s')‖]
      nlinarith [abs_nonneg (s 0 - s' 0), norm_nonneg (s - s'), sq_abs (s 0 - s' 0)]
    have htail_diff : ‖agTail3 s - agTail3 s'‖ ≤ ‖s - s'‖ := by
      have hsub : agTail3 s - agTail3 s' = agTail3 (s - s') := by
        ext i; simp [agTail3]
      rw [hsub]
      have := ag_norm_sq_split3 (s - s')
      nlinarith [norm_nonneg (agTail3 (s - s')), norm_nonneg (s - s'),
        sq_nonneg ((s - s') 0)]
    have htail_le : ‖agTail3 s‖ ≤ 1 := by
      have := ag_norm_sq_split3 s
      rw [h1.2] at this
      nlinarith [norm_nonneg (agTail3 s), sq_nonneg (s 0)]
    have hinv_diff : |(s 0)⁻¹ - (s' 0)⁻¹| ≤ (1 + 2 * b) ^ 2 * ‖s - s'‖ := by
      rw [inv_sub_inv hs0_pos.ne' hs'0_pos.ne', abs_div, abs_sub_comm,
        abs_of_pos (mul_pos hs0_pos hs'0_pos)]
      have hprod : c₀ * c₀ ≤ s 0 * s' 0 := mul_le_mul h1.1 h2.1 hc₀.le hs0_pos.le
      calc
        |s 0 - s' 0| / (s 0 * s' 0)
          ≤ ‖s - s'‖ / (c₀ * c₀) :=
            div_le_div₀ (norm_nonneg _) hcoord (mul_pos hc₀ hc₀) hprod
        _ = (1 + 2 * b) ^ 2 * ‖s - s'‖ := by
            unfold c₀
            field_simp
    have hinv_le : (s' 0)⁻¹ ≤ 1 + 2 * b := by
      calc
        (s' 0)⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ h2.1
        _ = 1 + 2 * b := inv_inv _
    rw [dist_eq_norm, dist_eq_norm]
    have hdecomp : ψ s - ψ s' =
        ((s 0)⁻¹ - (s' 0)⁻¹) • agTail3 s + (s' 0)⁻¹ • (agTail3 s - agTail3 s') := by
      unfold ψ
      rw [sub_smul, smul_sub]
      abel
    rw [hdecomp]
    calc
      ‖((s 0)⁻¹ - (s' 0)⁻¹) • agTail3 s + (s' 0)⁻¹ • (agTail3 s - agTail3 s')‖
        ≤ ‖((s 0)⁻¹ - (s' 0)⁻¹) • agTail3 s‖ + ‖(s' 0)⁻¹ • (agTail3 s - agTail3 s')‖ :=
          norm_add_le _ _
      _ = |(s 0)⁻¹ - (s' 0)⁻¹| * ‖agTail3 s‖ + (s' 0)⁻¹ * ‖agTail3 s - agTail3 s'‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hs'0_pos.le)]
      _ ≤ ((1 + 2 * b) ^ 2 * ‖s - s'‖) * 1 + (1 + 2 * b) * ‖s - s'‖ :=
          add_le_add (mul_le_mul hinv_diff htail_le (norm_nonneg _) (by positivity))
            (mul_le_mul hinv_le htail_diff (norm_nonneg _) (by positivity))
      _ = (K_lip : ℝ) * ‖s - s'‖ := by
          change _ = ((1 + 2 * b) ^ 2 + (1 + 2 * b)) * ‖s - s'‖
          ring
  refine ⟨c_H * (K_lip : ℝ) ^ 2, by
    have : 0 < (K_lip : ℝ) := by change 0 < (1 + 2 * b) ^ 2 + (1 + 2 * b); positivity
    positivity, ?_⟩
  refine Measure.le_iff.mpr fun T hT => ?_
  rw [Measure.map_apply ag_dir_cont.measurable hT, agSlopes,
    Measure.restrict_apply (ag_dir_cont.measurable hT),
    Measure.smul_apply, smul_eq_mul, sphereMeasure3D, Measure.restrict_apply hT]
  have hsub : agDir ⁻¹' T ∩ B ⊆ ψ '' (S ∩ T) := by
    rintro d ⟨hdT, hdB⟩
    exact ⟨agDir d, ⟨⟨d, hdB, rfl⟩, hdT⟩, hinv d⟩
  have hST : S ∩ T ⊆ T ∩ Metric.sphere (0 : E 3) 1 := by
    rintro s ⟨⟨d, _, rfl⟩, hsT⟩
    exact ⟨hsT, ag_dir_mem_sphere d⟩
  calc
    volume (agDir ⁻¹' T ∩ B)
      = ENNReal.ofReal c_H * Measure.hausdorffMeasure (2 : ℝ) (agDir ⁻¹' T ∩ B) := by
        rw [hhaar, Measure.smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal c_H * Measure.hausdorffMeasure (2 : ℝ) (ψ '' (S ∩ T)) :=
        mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le
    _ ≤ ENNReal.ofReal c_H *
          ((K_lip : ℝ≥0∞) ^ (2 : ℝ) * Measure.hausdorffMeasure (2 : ℝ) (S ∩ T)) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        exact (hLip.mono Set.inter_subset_left).hausdorffMeasure_image_le (by norm_num)
    _ ≤ ENNReal.ofReal (c_H * (K_lip : ℝ) ^ 2) *
          Measure.hausdorffMeasure (2 : ℝ) (T ∩ Metric.sphere (0 : E 3) 1) := by
        rw [← mul_assoc]
        refine mul_le_mul' ?_ (measure_mono hST)
        rw [ENNReal.ofReal_mul hc_H.le,
          show (K_lip : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal ((K_lip : ℝ) ^ 2) by
            rw [← ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_rpow_of_nonneg K_lip.coe_nonneg (by norm_num),
              Real.rpow_two]]

private lemma ag_kakeya_slope_integral (hKM : KakeyaMaximal3D)
    {b : ℝ} (hb : 0 < b) :
    ∃ C_sl : ℝ, 0 < C_sl ∧
      ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (f : E 3 → ℂ), Measurable f → MemLp f 3 volume →
        (∫⁻ d, kakeyaMaximal3D r f (agDir d) ∂agSlopes b) ≤
          ENNReal.ofReal (C_sl * r ^ (-(0.000005 : ℝ))) * eLpNorm f 3 volume := by
  obtain ⟨C_KM, hC_KM, hkm⟩ := hKM 0.000005 (by norm_num)
  obtain ⟨C_jac, hC_jac, hmap⟩ := ag_dir_map_le hb
  letI := ag_slopes_finite b
  let S₂ := (agSlopes b univ).toReal
  have hS₂_pos : 0 < S₂ := by
    unfold S₂ agSlopes
    rw [Measure.restrict_apply_univ]
    have hp : 0 < (volume : Measure (E 2)) (Metric.ball (0 : E 2) (2 * b)) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by positivity))
    exact ENNReal.toReal_pos
      (hp.trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
      (isCompact_closedBall (0 : E 2) (2 * b)).measure_lt_top.ne
  let C_sl := S₂ ^ (2 / 3 : ℝ) * C_jac ^ (1 / 3 : ℝ) * C_KM
  refine ⟨C_sl, by unfold C_sl; positivity, ?_⟩
  intro r hr hr1 f hf_meas hf_lp
  let V_tube := volume (kakeyaTube3D r (EuclideanSpace.single 0 1) 0)
  let g₀ : E 3 → ℝ≥0∞ :=
    fun ω => (⨆ a : E 3, ∫⁻ x in kakeyaTube3D r ω a, ‖f x‖ₑ) / V_tube
  have hg₀_meas : Measurable g₀ := by
    unfold g₀
    exact (lowerSemicontinuous_iSup fun a => ag_tube_integral_lsc hr hf_meas a).measurable.div_const _
  have hg₀_eq : ∀ ω, ‖ω‖ = 1 → kakeyaMaximal3D r f ω = g₀ ω :=
    fun ω hω => ag_kakeya_eq_on_sphere f hω
  have hd_meas : Measurable (fun d : E 2 => kakeyaMaximal3D r f (agDir d)) := by
    have he : (fun d : E 2 => kakeyaMaximal3D r f (agDir d)) = g₀ ∘ agDir :=
      funext fun d => hg₀_eq (agDir d) (ag_dir_norm d)
    rw [he]
    exact hg₀_meas.comp ag_dir_cont.measurable
  have hS_meas : MeasurableSet (Metric.sphere (0 : E 3) 1) :=
    (isClosed_eq (continuous_id.dist continuous_const) continuous_const).measurableSet
  have hkm_aesm : AEStronglyMeasurable (kakeyaMaximal3D r f) sphereMeasure3D := by
    refine hg₀_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hS_meas] with ω hω
    rw [Metric.mem_sphere, dist_zero_right] at hω
    exact (hg₀_eq ω hω).symm
  have hholder :
      (∫⁻ d, kakeyaMaximal3D r f (agDir d) ∂agSlopes b) ≤
        (agSlopes b univ) ^ (2 / 3 : ℝ) *
        (∫⁻ d, (kakeyaMaximal3D r f (agDir d)) ^ (3 : ℝ) ∂agSlopes b) ^ (1 / 3 : ℝ) := by
    have hconj : (3 / 2 : ℝ).HolderConjugate 3 := by
      constructor <;> norm_num
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (agSlopes b) hconj
      (f := fun _ => (1 : ℝ≥0∞)) (g := fun d => kakeyaMaximal3D r f (agDir d))
      aemeasurable_const hd_meas.aemeasurable
    simpa [one_div] using h
  have hpush :
      (∫⁻ d, (kakeyaMaximal3D r f (agDir d)) ^ (3 : ℝ) ∂agSlopes b) ≤
        ENNReal.ofReal C_jac *
          ∫⁻ s, (kakeyaMaximal3D r f s) ^ (3 : ℝ) ∂sphereMeasure3D := by
    have he1 : (∫⁻ d, (kakeyaMaximal3D r f (agDir d)) ^ (3 : ℝ) ∂agSlopes b) =
        ∫⁻ d, (g₀ (agDir d)) ^ (3 : ℝ) ∂agSlopes b :=
      lintegral_congr fun d => by rw [hg₀_eq (agDir d) (ag_dir_norm d)]
    have he2 : (∫⁻ s, (g₀ s) ^ (3 : ℝ) ∂sphereMeasure3D) =
        ∫⁻ s, (kakeyaMaximal3D r f s) ^ (3 : ℝ) ∂sphereMeasure3D := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hS_meas] with s hs
      rw [Metric.mem_sphere, dist_zero_right] at hs
      rw [hg₀_eq s hs]
    rw [he1, ← lintegral_map (hg₀_meas.pow_const 3) ag_dir_cont.measurable]
    calc
      (∫⁻ s, (g₀ s) ^ (3 : ℝ) ∂(agSlopes b).map agDir)
        ≤ ∫⁻ s, (g₀ s) ^ (3 : ℝ) ∂(ENNReal.ofReal C_jac • sphereMeasure3D) :=
          lintegral_mono' hmap le_rfl
      _ = ENNReal.ofReal C_jac * ∫⁻ s, (g₀ s) ^ (3 : ℝ) ∂sphereMeasure3D := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = _ := by rw [he2]
  have help :
      (∫⁻ s, (kakeyaMaximal3D r f s) ^ (3 : ℝ) ∂sphereMeasure3D) ^ (1 / 3 : ℝ) =
        eLpNorm (kakeyaMaximal3D r f) 3 sphereMeasure3D := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hkm_aesm]
    simp
  calc
    (∫⁻ d, kakeyaMaximal3D r f (agDir d) ∂agSlopes b)
      ≤ (agSlopes b univ) ^ (2 / 3 : ℝ) *
          (ENNReal.ofReal C_jac *
            ∫⁻ s, (kakeyaMaximal3D r f s) ^ (3 : ℝ) ∂sphereMeasure3D) ^ (1 / 3 : ℝ) :=
        hholder.trans (mul_le_mul_of_nonneg_left
          (ENNReal.rpow_le_rpow hpush (by norm_num)) bot_le)
    _ = (agSlopes b univ) ^ (2 / 3 : ℝ) *
          (ENNReal.ofReal C_jac) ^ (1 / 3 : ℝ) *
          eLpNorm (kakeyaMaximal3D r f) 3 sphereMeasure3D := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), help, mul_assoc]
    _ ≤ (agSlopes b univ) ^ (2 / 3 : ℝ) *
          (ENNReal.ofReal C_jac) ^ (1 / 3 : ℝ) *
          (ENNReal.ofReal (C_KM * r ^ (-(0.000005 : ℝ))) * eLpNorm f 3 volume) :=
        mul_le_mul_of_nonneg_left (hkm r hr hr1 f hf_lp) bot_le
    _ = ENNReal.ofReal (C_sl * r ^ (-(0.000005 : ℝ))) * eLpNorm f 3 volume := by
        rw [← mul_assoc]
        congr 1
        have hS₂_eq : agSlopes b univ = ENNReal.ofReal S₂ :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        rw [hS₂_eq, ENNReal.ofReal_rpow_of_nonneg hS₂_pos.le (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hC_jac.le (by norm_num),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold C_sl
        ring

private lemma ag_dyadic_weight_sum (K : ℕ) :
    (∑ j ∈ Finset.range (K + 1),
      if j = 0 then (1 : ℝ) else 4 ^ j * Real.exp (-(4 : ℝ) ^ (j - 1) / 4)) ≤ 257 := by
  have hterm (k : ℕ) :
      4 ^ (k + 1) * Real.exp (-(4 : ℝ) ^ k / 4) ≤ 128 * (1 / 4 : ℝ) ^ k := by
    have hx : 0 ≤ (4 : ℝ) ^ k / 4 := by positivity
    have hexp : ((4 : ℝ) ^ k / 4) ^ 2 / 2 ≤ Real.exp ((4 : ℝ) ^ k / 4) := by
      have h := Real.sum_le_exp_of_nonneg hx 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        pow_zero, Nat.factorial, pow_one] at h
      linarith
    have hpos : 0 < ((4 : ℝ) ^ k / 4) ^ 2 / 2 := by positivity
    have hinv : Real.exp (-(4 : ℝ) ^ k / 4) ≤ (((4 : ℝ) ^ k / 4) ^ 2 / 2)⁻¹ := by
      rw [neg_div, Real.exp_neg]
      exact inv_anti₀ hpos hexp
    calc
      4 ^ (k + 1) * Real.exp (-(4 : ℝ) ^ k / 4)
        ≤ 4 ^ (k + 1) * (((4 : ℝ) ^ k / 4) ^ 2 / 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 128 * (1 / 4 : ℝ) ^ k := by
          have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
          rw [pow_succ, one_div, inv_pow]
          field_simp [h4k]
          ring
  have hgeom : (∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 4 : ℝ) ^ K := by positivity
    have hrew : ((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ K) := by ring
    rw [hrew]
    linarith
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel]
  calc
    (∑ k ∈ Finset.range K, 4 ^ (k + 1) * Real.exp (-(4 : ℝ) ^ k / 4)) + 1
      ≤ (∑ k ∈ Finset.range K, 128 * (1 / 4 : ℝ) ^ k) + 1 :=
        add_le_add (Finset.sum_le_sum fun k _ => hterm k) le_rfl
    _ = 128 * (∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k) + 1 := by
        rw [← Finset.mul_sum]
    _ ≤ 128 * 2 + 1 := by linarith
    _ = 257 := by norm_num

private lemma ag_line_kernel_bound
    {R b t : ℝ} (hR : 1 ≤ R) (hb : 0 < b) (ht : 0 < t) (ht4 : t ≤ 1 / 4)
    {K : ℕ} (hK_le : ∀ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j * (2 * t) ≤ 1)
    (hK_half : 1 / 2 < (2 : ℝ) ^ K * (2 * t))
    {f : E 3 → ℂ} (hf_meas : Measurable f) (hf_lp : MemLp f 3 volume)
    {d : E 2} (hd : d ∈ Metric.closedBall (0 : E 2) (2 * b)) (y : E 2) :
    ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
      (∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
        ENNReal.ofReal (Real.exp (-‖z - (y + u • d)‖ ^ 2 / (16 * t ^ 2))) *
        ‖f (agMk3 u z)‖ₑ) ≤
      (∑ j ∈ Finset.range (K + 1),
        ENNReal.ofReal
          (((Nat.ceil (6 * R * (1 + 2 * b)) + 1 : ℕ) : ℝ) *
            (24 * ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal) *
            (if j = 0 then (1 : ℝ) else 4 ^ j * Real.exp (-(4 : ℝ) ^ (j - 1) / 4))) *
        kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d)) +
      ENNReal.ofReal (32 * (6 * R *
        (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))).toReal) ^ (2 / 3 : ℝ)) *
        eLpNorm f 3 volume := by
  classical
  let δ : ℕ → ℝ := fun j => (2 : ℝ) ^ j * (2 * t)
  have hδ_bound : ∀ j ∈ Finset.range (K + 1), 0 < δ j ∧ δ j ≤ 1 := fun j hj =>
    ⟨by unfold δ; positivity, hK_le j hj⟩
  have hδK_half : 1 / 2 < δ K := hK_half
  let L_half : ℝ := 3 * R * (1 + 2 * b)
  let N_seg : ℕ := Nat.ceil (6 * R * (1 + 2 * b)) + 1
  let a_seg : ℕ → E 3 :=
    fun m => agMk3 0 y + (-L_half + (m : ℝ) + 1 / 2) • agDir d
  let W3 : Set (E 3) := {q : E 3 | q 0 ∈ Icc (-3 * R) (3 * R)}
  have hW3 : MeasurableSet W3 :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable
  let ρ : E 3 → ℝ := fun q => ‖agTail3 q - (y + q 0 • d)‖
  have hρ_meas : Measurable ρ := by
    unfold ρ
    exact (ag_tail3_cont.measurable.sub (measurable_const.add
      ((PiLp.continuous_apply 2 _ 0).measurable.smul measurable_const))).norm
  have hcover (r : ℝ) (q : E 3) (hqW : q ∈ W3) (hqr : ρ q < r) :
      q ∈ ⋃ m ∈ Finset.range N_seg, kakeyaTube3D r (agDir d) (a_seg m) := by
    have hd_norm : ‖d‖ ≤ 2 * b := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hd
    have hv_le : ‖agMk3 1 d‖ ≤ 1 + 2 * b := by
      have hsq : ‖agMk3 1 d‖ ^ 2 ≤ (1 + 2 * b) ^ 2 := by
        rw [ag_norm_sq_mk3]
        have h1 : ‖d‖ ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd_norm 2
        nlinarith
      nlinarith [norm_nonneg (agMk3 1 d)]
    let s : ℝ := q 0 * ‖agMk3 1 d‖
    have hs_abs : |s| ≤ L_half := by
      unfold s L_half
      rw [abs_mul, abs_of_pos (ag_mk3_one_norm_pos d)]
      have hq0 : |q 0| ≤ 3 * R := abs_le.mpr ⟨by linarith [hqW.1], hqW.2⟩
      exact mul_le_mul hq0 hv_le (norm_nonneg _) (by positivity)
    have hs_lo : -L_half ≤ s := (abs_le.mp hs_abs).1
    have hs_hi : s ≤ L_half := (abs_le.mp hs_abs).2
    let m : ℕ := Nat.floor (s + L_half)
    have hm_lt : m < N_seg := by
      have h1 : (m : ℝ) ≤ s + L_half := Nat.floor_le (by linarith)
      have h2 : s + L_half ≤ 6 * R * (1 + 2 * b) := by unfold L_half; linarith
      have h3 : (m : ℝ) < (N_seg : ℝ) := by
        unfold N_seg
        push_cast
        linarith [Nat.le_ceil (6 * R * (1 + 2 * b))]
      exact_mod_cast h3
    refine mem_biUnion (Finset.mem_range.mpr hm_lt) ?_
    let τ : ℝ := s - (-L_half + (m : ℝ) + 1 / 2)
    have hτ : τ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      have h1 : (m : ℝ) ≤ s + L_half := Nat.floor_le (by linarith)
      have h2 : s + L_half < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      unfold τ
      constructor <;> linarith
    refine mem_biUnion hτ ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hpt_eq : a_seg m + τ • agDir d = agMk3 (q 0) (y + q 0 • d) := by
      unfold a_seg τ
      rw [add_assoc, ← add_smul, show (-L_half + (m : ℝ) + 1 / 2) +
        (s - (-L_half + (m : ℝ) + 1 / 2)) = s by ring]
      unfold s agDir
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ag_mk3_one_norm_pos d).ne', mul_one,
        ag_mk3_smul, mul_one, ag_mk3_add, zero_add]
    rw [hpt_eq]
    have hdist_eq : ‖q - agMk3 (q 0) (y + q 0 • d)‖ = ρ q := by
      have hsub : q - agMk3 (q 0) (y + q 0 • d) = agMk3 0 (agTail3 q - (y + q 0 • d)) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [agMk3]
        · simp [agMk3, agTail3]
      have hsq : ‖q - agMk3 (q 0) (y + q 0 • d)‖ ^ 2 = (ρ q) ^ 2 := by
        rw [hsub, ag_norm_sq_mk3, zero_pow two_ne_zero, zero_add]
      nlinarith [norm_nonneg (q - agMk3 (q 0) (y + q 0 • d)), norm_nonneg (agTail3 q - (y + q 0 • d))]
    rw [hdist_eq]
    exact hqr
  let w : ℕ → ℝ :=
    fun j => if j = 0 then (1 : ℝ) else Real.exp (-(4 : ℝ) ^ (j - 1) / 4)
  let T : ℕ → Set (E 3) :=
    fun j => ⋃ m ∈ Finset.range N_seg, kakeyaTube3D (δ j) (agDir d) (a_seg m)
  have hT_meas (j : ℕ) : MeasurableSet (T j) :=
    Finset.measurableSet_biUnion (Finset.range N_seg) fun m _ =>
      (ag_tube_isOpen _ _ _).measurableSet
  have hpt_ineq (q : E 3) (hqW : q ∈ W3) :
      ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (16 * t ^ 2))) * ‖f q‖ₑ ≤
        (∑ j ∈ Finset.range (K + 1),
          ENNReal.ofReal (w j) * (T j).indicator (fun x => ‖f x‖ₑ) q) +
        ENNReal.ofReal (Real.exp (-1 / (128 * t ^ 2)) *
          Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ := by
    by_cases hfar : δ K ≤ ρ q
    · refine le_trans ?_ le_add_self
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hhalf : 1 / 2 ≤ ρ q := hδK_half.le.trans hfar
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ρ q ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
      have h1 : -1 / (128 * t ^ 2) + -ρ q ^ 2 / (32 * t ^ 2) =
          -(1 / 4 + ρ q ^ 2) / (32 * t ^ 2) := by
        field_simp
        ring
      have h2 : -ρ q ^ 2 / (16 * t ^ 2) = -(2 * ρ q ^ 2) / (32 * t ^ 2) := by
        field_simp
        ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · push_neg at hfar
      have hexj : ∃ j : ℕ, ρ q < δ j := ⟨K, hfar⟩
      let j₀ : ℕ := Nat.find hexj
      have hj₀_lt : ρ q < δ j₀ := Nat.find_spec hexj
      have hj₀_le : j₀ ≤ K := Nat.find_min' hexj hfar
      have hj₀_mem : j₀ ∈ Finset.range (K + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀_le)
      have hqT : q ∈ T j₀ := hcover (δ j₀) q hqW hj₀_lt
      have hexp_le : Real.exp (-ρ q ^ 2 / (16 * t ^ 2)) ≤ w j₀ := by
        by_cases hj0 : j₀ = 0
        · simp only [w, hj0, ↓reduceIte]
          apply Real.exp_le_one_iff.mpr
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        · simp only [w, hj0, ↓reduceIte]
          apply Real.exp_le_exp.mpr
          have hprev_lt : j₀ - 1 < j₀ := Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one
          have hge : δ (j₀ - 1) ≤ ρ q := le_of_not_gt (Nat.find_min hexj hprev_lt)
          have hsq : (δ (j₀ - 1)) ^ 2 ≤ ρ q ^ 2 :=
            pow_le_pow_left₀ (by unfold δ; positivity) hge 2
          have hcalc : (δ (j₀ - 1)) ^ 2 / (16 * t ^ 2) = (4 : ℝ) ^ (j₀ - 1) / 4 := by
            unfold δ
            rw [mul_pow, ← pow_mul, mul_comm (j₀ - 1) 2, pow_mul,
              show (2 : ℝ) ^ 2 = 4 by norm_num]
            field_simp
            ring
          rw [neg_div, neg_div, neg_le_neg_iff, ← hcalc]
          exact div_le_div_of_nonneg_right hsq (by positivity)
      refine le_trans ?_ le_self_add
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hj₀_mem)
      rw [Set.indicator_of_mem hqT]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hexp_le) bot_le
  have hrew :
      (∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
        ENNReal.ofReal (Real.exp (-‖z - (y + u • d)‖ ^ 2 / (16 * t ^ 2))) *
        ‖f (agMk3 u z)‖ₑ) =
      ∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (16 * t ^ 2))) * ‖f q‖ₑ := by
    have hF_meas : Measurable (fun q : E 3 =>
        W3.indicator (fun q => ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (16 * t ^ 2))) * ‖f q‖ₑ) q) :=
      ((by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (-r ^ 2 / (16 * t ^ 2)))).comp
        hρ_meas |>.mul hf_meas.enorm).indicator hW3
    rw [← lintegral_indicator hW3, ag_lintegral_e3 hF_meas, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Icc (-3 * R) (3 * R)
    · rw [Set.indicator_of_mem hu]
      refine lintegral_congr fun z => ?_
      have hmem : agMk3 u z ∈ W3 := by simpa [W3, ag_mk3_zero] using hu
      rw [Set.indicator_of_mem hmem]
      simp only [ρ, ag_tail3_mk3, ag_mk3_zero]
    · rw [Set.indicator_of_notMem hu]
      symm
      rw [lintegral_eq_zero_iff (by
        exact hF_meas.comp (ag_mk3_cont.measurable.comp (measurable_const.prodMk measurable_id)))]
      exact Filter.Eventually.of_forall fun z => by
        have hmem : agMk3 u z ∉ W3 := by simpa [W3, ag_mk3_zero] using hu
        exact Set.indicator_of_notMem hmem _
  rw [hrew]
  have hsum_bound :
      (∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (16 * t ^ 2))) * ‖f q‖ₑ) ≤
        (∑ j ∈ Finset.range (K + 1),
          ENNReal.ofReal (w j) * ∫⁻ q in T j, ‖f q‖ₑ) +
        ENNReal.ofReal (Real.exp (-1 / (128 * t ^ 2))) *
          ∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ := by
    have h1 :
        (∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (16 * t ^ 2))) * ‖f q‖ₑ) ≤
          ∫⁻ q in W3,
            ((∑ j ∈ Finset.range (K + 1),
              ENNReal.ofReal (w j) * (T j).indicator (fun x => ‖f x‖ₑ) q) +
            ENNReal.ofReal (Real.exp (-1 / (128 * t ^ 2)) *
              Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ) := by
      refine setLIntegral_mono_ae ?_ (Filter.Eventually.of_forall hpt_ineq)
      refine Measurable.aemeasurable ?_
      refine (Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (hf_meas.enorm.indicator (hT_meas j))).add ?_
      exact ((by fun_prop : Measurable fun r : ℝ =>
        ENNReal.ofReal (Real.exp (-1 / (128 * t ^ 2)) * Real.exp (-r ^ 2 / (32 * t ^ 2)))).comp
        hρ_meas).mul hf_meas.enorm
    have hsum_m : Measurable (fun q : E 3 =>
        ∑ j ∈ Finset.range (K + 1), ENNReal.ofReal (w j) * (T j).indicator (fun x => ‖f x‖ₑ) q) :=
      Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (hf_meas.eNorm.indicator (hT_meas j))
    refine h1.trans ?_
    rw [lintegral_add_left hsum_m]
    refine add_le_add ?_ ?_
    · rw [lintegral_finsetSum (Finset.range (K + 1))
        (f := fun j q => ENNReal.ofReal (w j) * (T j).indicator (fun x => ‖f x‖ₑ) q)
        (fun j _ => measurable_const.mul (hf_meas.eNorm.indicator (hT_meas j)))]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [lintegral_const_mul _ (hf_meas.eNorm.indicator (hT_meas j))]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [← lintegral_indicator (hT_meas j)]
      exact setLIntegral_le_lintegral W3 _
    · have he : ∀ q, ENNReal.ofReal (Real.exp (-1 / (128 * t ^ 2)) *
          Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ =
          ENNReal.ofReal (Real.exp (-1 / (128 * t ^ 2))) *
          (ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ) := fun q => by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      simp_rw [he]
      have hfar_m : Measurable (fun q : E 3 =>
          ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ) :=
        ((by fun_prop : Measurable fun r : ℝ =>
          ENNReal.ofReal (Real.exp (-r ^ 2 / (32 * t ^ 2)))).comp hρ_meas).mul hf_meas.eNorm
      rw [lintegral_const_mul _ hfar_m]
  have hT_bound (j : ℕ) (hj : j ∈ Finset.range (K + 1)) :
      ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
        (ENNReal.ofReal (w j) * ∫⁻ q in T j, ‖f q‖ₑ) ≤
      ENNReal.ofReal ((N_seg : ℝ) *
        (24 * ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal) *
        (if j = 0 then (1 : ℝ) else 4 ^ j * Real.exp (-(4 : ℝ) ^ (j - 1) / 4))) *
        kakeyaMaximal3D (δ j) f (agDir d) := by
    have hδj := hδ_bound j hj
    have hsub : (∫⁻ q in T j, ‖f q‖ₑ) ≤
        ∑ m ∈ Finset.range N_seg, ∫⁻ q in kakeyaTube3D (δ j) (agDir d) (a_seg m), ‖f q‖ₑ := by
      rw [← lintegral_indicator (hT_meas j)]
      simp_rw [← lintegral_indicator (ag_tube_isOpen _ _ _).measurableSet]
      rw [← lintegral_finsetSum _ fun m _ =>
        hf_meas.eNorm.indicator (ag_tube_isOpen _ _ _).measurableSet]
      refine lintegral_mono fun q => ?_
      by_cases hq : q ∈ T j
      · rw [Set.indicator_of_mem hq]
        simp only [T, mem_iUnion] at hq
        obtain ⟨m, hm, hqm⟩ := hq
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) hm)
        rw [Set.indicator_of_mem hqm]
      · rw [Set.indicator_of_notMem hq]
        exact bot_le
    have hTube :
        (∫⁻ q in T j, ‖f q‖ₑ) ≤
          (N_seg : ℝ≥0∞) *
            (ENNReal.ofReal (24 *
              ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal * (δ j) ^ 2) *
              kakeyaMaximal3D (δ j) f (agDir d)) := by
      calc
        (∫⁻ q in T j, ‖f q‖ₑ)
          ≤ ∑ _m ∈ Finset.range N_seg,
              ENNReal.ofReal (24 *
                ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal * (δ j) ^ 2) *
              kakeyaMaximal3D (δ j) f (agDir d) :=
            hsub.trans (Finset.sum_le_sum fun m _ =>
              ag_lintegral_tube_le hδj.1 hδj.2 (ag_dir_norm d) (a_seg m) f)
        _ = _ := by simp [Finset.sum_const, Finset.card_range]
    have hscale : (2 * t) ^ (-(2 : ℝ)) * (δ j) ^ 2 = (4 : ℝ) ^ j := by
      unfold δ
      rw [mul_pow, show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        zpow_neg, zpow_two]
      have ht_ne : 2 * t ≠ 0 := by positivity
      calc
        (2 * t * (2 * t))⁻¹ * (((2 : ℝ) ^ j) ^ 2 * (2 * t) ^ 2)
          = ((2 : ℝ) ^ j) ^ 2 := by field_simp [ht_ne]
        _ = (4 : ℝ) ^ j := by
            rw [← pow_mul, mul_comm j 2, pow_mul]
            norm_num
    have hw_nn : 0 ≤ w j := by
      unfold w
      split_ifs <;> positivity
    calc
      ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) * (ENNReal.ofReal (w j) * ∫⁻ q in T j, ‖f q‖ₑ)
        ≤ ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            (ENNReal.ofReal (w j) *
              ((N_seg : ℝ≥0∞) *
                (ENNReal.ofReal (24 *
                  ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal * (δ j) ^ 2) *
                kakeyaMaximal3D (δ j) f (agDir d)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTube bot_le) bot_le
      _ = ENNReal.ofReal ((N_seg : ℝ) *
            (24 * ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal) *
            ((4 : ℝ) ^ j * w j)) *
          kakeyaMaximal3D (δ j) f (agDir d) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_natCast N_seg,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc
            (2 * t) ^ (-(2 : ℝ)) * w j * (N_seg : ℝ) *
                (24 * ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal * (δ j) ^ 2)
              = (N_seg : ℝ) *
                (24 * ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal) *
                (((2 * t) ^ (-(2 : ℝ)) * (δ j) ^ 2) * w j) := by ring
            _ = _ := by rw [hscale]
      _ = _ := by
          congr 3
          unfold w
          by_cases hj0 : j = 0 <;> simp [hj0]
  have hfar_bound :
      ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
        (ENNReal.ofReal (Real.exp (-1 / (128 * t ^ 2))) *
          ∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ) ≤
      ENNReal.ofReal (32 * (6 * R *
        (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))).toReal) ^ (2 / 3 : ℝ)) *
        eLpNorm f 3 volume := by
    have hcoeff : (2 * t) ^ (-(2 : ℝ)) * Real.exp (-1 / (128 * t ^ 2)) ≤ 32 := by
      have hexp : 1 / (128 * t ^ 2) ≤ Real.exp (1 / (128 * t ^ 2)) := by
        linarith [Real.add_one_le_exp (1 / (128 * t ^ 2))]
      have hinv : Real.exp (-1 / (128 * t ^ 2)) ≤ 128 * t ^ 2 := by
        rw [neg_div, Real.exp_neg]
        calc
          (Real.exp (1 / (128 * t ^ 2)))⁻¹ ≤ (1 / (128 * t ^ 2))⁻¹ :=
            inv_anti₀ (by positivity) hexp
          _ = 128 * t ^ 2 := by field_simp
      calc
        (2 * t) ^ (-(2 : ℝ)) * Real.exp (-1 / (128 * t ^ 2))
          ≤ (2 * t) ^ (-(2 : ℝ)) * (128 * t ^ 2) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 32 := by
            rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
              zpow_neg, zpow_two]
            field_simp
            ring
    have hconj : (3 / 2 : ℝ).HolderConjugate 3 := by
      constructor <;> norm_num
    have hhold :
        (∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ) ≤
          (∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) ^ (3 / 2 : ℝ)) ^
            (2 / 3 : ℝ) *
          (∫⁻ q in W3, ‖f q‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict W3) hconj
        (f := fun q => ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))))
        (g := fun q => ‖f q‖ₑ)
        (((by fun_prop : Measurable fun r : ℝ =>
          ENNReal.ofReal (Real.exp (-r ^ 2 / (32 * t ^ 2)))).comp hρ_meas).aemeasurable)
        hf_meas.enorm.aemeasurable
      simpa [one_div] using h
    have hG_bound :
        (∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) ^ (3 / 2 : ℝ)) ≤
          ENNReal.ofReal (6 * R *
            (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))).toReal) := by
      have hle1 (q : E 3) :
          ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) ^ (3 / 2 : ℝ) ≤
            ENNReal.ofReal (Real.exp (-ρ q ^ 2 / 32)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
          ← Real.exp_mul]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have ht1 : t ^ 2 ≤ 1 := by nlinarith
        have h1 : ρ q ^ 2 / 32 ≤ ρ q ^ 2 / (32 * t ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
        have h2 : ρ q ^ 2 / (32 * t ^ 2) ≤ (ρ q ^ 2 / (32 * t ^ 2)) * (3 / 2) := by
          have : 0 ≤ ρ q ^ 2 / (32 * t ^ 2) := by positivity
          linarith
        rw [neg_div, neg_div]
        linarith
      have hmeas_ind : Measurable (fun q : E 3 =>
          W3.indicator (fun q => ENNReal.ofReal (Real.exp (-ρ q ^ 2 / 32))) q) :=
        ((by fun_prop : Measurable fun r : ℝ =>
          ENNReal.ofReal (Real.exp (-r ^ 2 / 32))).comp hρ_meas).indicator hW3
      calc
        (∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) ^ (3 / 2 : ℝ))
          ≤ ∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / 32)) :=
            lintegral_mono hle1
        _ = ∫⁻ q : E 3, W3.indicator (fun q => ENNReal.ofReal (Real.exp (-ρ q ^ 2 / 32))) q :=
            (lintegral_indicator hW3 _).symm
        _ = ∫⁻ u : ℝ, ∫⁻ z : E 2,
              W3.indicator (fun q => ENNReal.ofReal (Real.exp (-ρ q ^ 2 / 32))) (agMk3 u z) :=
            ag_lintegral_e3 hmeas_ind
        _ = ∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
              ENNReal.ofReal (Real.exp (-‖z - (y + u • d)‖ ^ 2 / 32)) := by
            rw [← lintegral_indicator measurableSet_Icc]
            refine lintegral_congr fun u => ?_
            by_cases hu : u ∈ Icc (-3 * R) (3 * R)
            · rw [Set.indicator_of_mem hu]
              refine lintegral_congr fun z => ?_
              have hmem : agMk3 u z ∈ W3 := by simpa [W3, ag_mk3_zero] using hu
              rw [Set.indicator_of_mem hmem]
              simp only [ρ, ag_tail3_mk3, ag_mk3_zero]
            · rw [Set.indicator_of_notMem hu]
              have hm_u : Measurable (fun z : E 2 =>
                  W3.indicator (fun q => ENNReal.ofReal (Real.exp (-ρ q ^ 2 / 32))) (agMk3 u z)) :=
                hmeas_ind.comp (ag_mk3_cont.measurable.comp (measurable_const.prodMk measurable_id))
              rw [lintegral_eq_zero_iff hm_u]
              exact Filter.Eventually.of_forall fun z => by
                have hmem : agMk3 u z ∉ W3 := by simpa [W3, ag_mk3_zero] using hu
                exact Set.indicator_of_notMem hmem _
        _ = ∫⁻ _u in Icc (-3 * R) (3 * R),
              ∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32)) := by
            refine lintegral_congr fun u => ?_
            exact lintegral_sub_right_eq_self
              (fun z : E 2 => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))) (y + u • d)
        _ = ENNReal.ofReal (6 * R *
              (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))).toReal) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
              show 3 * R - -3 * R = 6 * R by ring,
              ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * R),
              ENNReal.ofReal_toReal ag_gauss2_lt_top.ne, mul_comm]
    have hf_part : (∫⁻ q in W3, ‖f q‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ eLpNorm f 3 volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf_lp.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral W3 _) (by norm_num)
    calc
      ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
          (ENNReal.ofReal (Real.exp (-1 / (128 * t ^ 2))) *
            ∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ)
        ≤ ENNReal.ofReal 32 *
            (ENNReal.ofReal (6 * R *
              (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))).toReal) ^ (2 / 3 : ℝ) *
            eLpNorm f 3 volume) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff)
            (hhold.trans (mul_le_mul' (ENNReal.rpow_le_rpow hG_bound (by norm_num)) hf_part))
      _ = _ := by
          rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]
  calc
    ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
        (∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (16 * t ^ 2))) * ‖f q‖ₑ)
      ≤ ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
          ((∑ j ∈ Finset.range (K + 1), ENNReal.ofReal (w j) * ∫⁻ q in T j, ‖f q‖ₑ) +
          ENNReal.ofReal (Real.exp (-1 / (128 * t ^ 2))) *
            ∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ) :=
        mul_le_mul_of_nonneg_left hsum_bound bot_le
    _ = (∑ j ∈ Finset.range (K + 1),
          ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            (ENNReal.ofReal (w j) * ∫⁻ q in T j, ‖f q‖ₑ)) +
        ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
          (ENNReal.ofReal (Real.exp (-1 / (128 * t ^ 2))) *
            ∫⁻ q in W3, ENNReal.ofReal (Real.exp (-ρ q ^ 2 / (32 * t ^ 2))) * ‖f q‖ₑ) := by
        rw [mul_add, Finset.mul_sum]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun j hj => hT_bound j hj) hfar_bound

private lemma ag_dual_trace (hKM : KakeyaMaximal3D)
    {R b M : ℝ} (hR : 1 ≤ R) (hb : 0 < b) (hM : 0 < M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (κ : E 2 → Measure (E 2)), agRegular κ (ENNReal.ofReal M) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ δ →
        (∫⁻ u in Icc (-3 * R) (3 * R),
          ENNReal.ofReal (agTrace t (agLine b u κ)) ∂volume) ≤
            ENNReal.ofReal (C * t ^ (-(0.00001 : ℝ))) := by
  obtain ⟨C_sl, hC_sl, hsl⟩ := ag_kakeya_slope_integral hKM hb
  letI := ag_slopes_finite b
  let V₂ := ((volume : Measure (E 2)) (Metric.ball (0 : E 2) 1)).toReal
  let V₃ := ((volume : Measure (E 3)) (Metric.ball (0 : E 3) 1)).toReal
  let S₂ := (agSlopes b univ).toReal
  let G₂ := (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))).toReal
  have hV₂ : 0 < V₂ := ag_v2_pos
  have hV₃ : 0 < V₃ := ag_v3_pos
  have hS₂ : 0 < S₂ := by
    unfold S₂ agSlopes
    rw [Measure.restrict_apply_univ]
    have hp : 0 < (volume : Measure (E 2)) (Metric.ball (0 : E 2) (2 * b)) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by positivity))
    exact ENNReal.toReal_pos
      (hp.trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
      (isCompact_closedBall (0 : E 2) (2 * b)).measure_lt_top.ne
  have hG₂_nn : 0 ≤ G₂ := ENNReal.toReal_nonneg
  let N_seg : ℕ := Nat.ceil (6 * R * (1 + 2 * b)) + 1
  have hN_seg : 0 < (N_seg : ℝ) := by unfold N_seg; positivity
  let C₁ : ℝ := (N_seg : ℝ) * (24 * V₃)
  let C_far : ℝ := 32 * (6 * R * G₂) ^ (2 / 3 : ℝ)
  let C_tot : ℝ := M * (C₁ * 257 * C_sl + C_far * S₂)
  have hC_tot : 0 < C_tot := by
    unfold C_tot C₁ C_far
    positivity
  let C_out : ℝ := 4 * Real.exp (1 / 8) / V₂ * C_tot ^ (3 / 2 : ℝ)
  refine ⟨C_out, 1 / 4, by unfold C_out; positivity, by norm_num, ?_⟩
  intro κ hκ t ht ht1 ht4
  have hμ_fin (u : ℝ) : IsFiniteMeasure (agLine b u κ) :=
    ⟨lt_of_le_of_lt (ag_line_mass hκ b u)
      (ENNReal.mul_lt_top hκ.1 (measure_lt_top _ _))⟩
  let W3 : Set (E 3) := {q : E 3 | q 0 ∈ Icc (-3 * R) (3 * R)}
  have hW3 : MeasurableSet W3 :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable
  have hwide_eq (u : ℝ) (z : E 2) :
      agWide t (agLine b u κ) z =
        ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
          ∫⁻ d, ∫⁻ y,
            ENNReal.ofReal (Real.exp (-‖z - (y + u • d)‖ ^ 2 / (16 * t ^ 2)))
            ∂κ d ∂agSlopes b := by
    unfold agWide
    rw [ag_line_lintegral hκ b u (by fun_prop)]
  have hwide_joint_meas :
      Measurable (fun uz : ℝ × E 2 => agWide t (agLine b uz.1 κ) uz.2) := by
    simp_rw [hwide_eq]
    have hreg : agRegular (fun p : (ℝ × E 2) × E 2 => κ p.2) (ENNReal.ofReal M) :=
      ag_regular_comp hκ measurable_snd
    have hF : Measurable (fun p : ((ℝ × E 2) × E 2) × E 2 =>
        ENNReal.ofReal (Real.exp (-‖p.1.1.2 - (p.2 + p.1.1.1 • p.1.2)‖ ^ 2 / (16 * t ^ 2)))) := by
      fun_prop
    exact measurable_const.mul (ag_expect_meas hreg hF).lintegral_prod_right'
  let D3 : E 3 → ℝ≥0∞ :=
    W3.indicator (fun q => agWide t (agLine b (q 0) κ) (agTail3 q))
  have hD3_meas : Measurable D3 :=
    (hwide_joint_meas.comp
      ((PiLp.continuous_apply 2 _ 0).measurable.prodMk ag_tail3_cont.measurable)).indicator hW3
  let I : ℝ≥0∞ := ∫⁻ q : E 3, D3 q ^ (3 / 2 : ℝ)
  have hD3_le (q : E 3) :
      D3 q ≤ ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ)) * M * S₂) := by
    by_cases hq : q ∈ W3
    · unfold D3
      rw [Set.indicator_of_mem hq]
      unfold agWide
      have h1 : (∫⁻ w, ENNReal.ofReal (Real.exp (-‖agTail3 q - w‖ ^ 2 / (16 * t ^ 2)))
          ∂agLine b (q 0) κ) ≤ agLine b (q 0) κ univ := by
        calc
          _ ≤ ∫⁻ _w, (1 : ℝ≥0∞) ∂agLine b (q 0) κ := by
            refine lintegral_mono fun w => ?_
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_one_iff.mpr
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
          _ = _ := by simp
      calc
        ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            ∫⁻ w, ENNReal.ofReal (Real.exp (-‖agTail3 q - w‖ ^ 2 / (16 * t ^ 2)))
              ∂agLine b (q 0) κ
          ≤ ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) * (ENNReal.ofReal M * agSlopes b univ) :=
            mul_le_mul_of_nonneg_left (h1.trans (ag_line_mass hκ b (q 0))) bot_le
        _ = ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ)) * M * S₂) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top (agSlopes b) univ),
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
    · unfold D3
      rw [Set.indicator_of_notMem hq]
      exact bot_le
  have hD3_ne_top (q : E 3) : D3 q ≠ ⊤ :=
    ((hD3_le q).trans_lt ENNReal.ofReal_lt_top).ne
  have hD3_int_lt_top : (∫⁻ q : E 3, D3 q) < ⊤ := by
    have h1 : (∫⁻ q : E 3, D3 q) =
        ∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2, agWide t (agLine b u κ) z := by
      rw [ag_lintegral_e3 hD3_meas, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Icc (-3 * R) (3 * R)
      · rw [Set.indicator_of_mem hu]
        refine lintegral_congr fun z => ?_
        have hmem : agMk3 u z ∈ W3 := by simpa [W3, ag_mk3_zero] using hu
        unfold D3
        rw [Set.indicator_of_mem hmem, ag_mk3_zero, ag_tail3_mk3]
      · rw [Set.indicator_of_notMem hu]
        have hm_u : Measurable (fun z : E 2 => D3 (agMk3 u z)) :=
          hD3_meas.comp (ag_mk3_cont.measurable.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_eq_zero_iff hm_u]
        exact Filter.Eventually.of_forall fun z => by
          have hmem : agMk3 u z ∉ W3 := by simpa [W3, ag_mk3_zero] using hu
          exact Set.indicator_of_notMem hmem _
    rw [h1]
    have hsec (u : ℝ) :
        (∫⁻ z : E 2, agWide t (agLine b u κ) z) ≤
          ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            (ENNReal.ofReal M * agSlopes b univ) *
            ∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32)) := by
      letI := hμ_fin u
      unfold agWide
      rw [lintegral_const_mul _ (by
        have hF : Measurable (fun p : E 2 × E 2 =>
            ENNReal.ofReal (Real.exp (-‖p.1 - p.2‖ ^ 2 / (16 * t ^ 2)))) := by fun_prop
        exact hF.lintegral_prod_right')]
      rw [lintegral_lintegral_swap (by fun_prop : Measurable (Function.uncurry fun z w : E 2 =>
        ENNReal.ofReal (Real.exp (-‖z - w‖ ^ 2 / (16 * t ^ 2))))).aemeasurable]
      have hinner (w : E 2) :
          (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z - w‖ ^ 2 / (16 * t ^ 2)))) ≤
            ∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32)) := by
        rw [lintegral_sub_right_eq_self
          (fun z : E 2 => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / (16 * t ^ 2)))) w]
        refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have ht1' : 16 * t ^ 2 ≤ 32 := by nlinarith
        have : ‖z‖ ^ 2 / 32 ≤ ‖z‖ ^ 2 / (16 * t ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ht1'
        rw [neg_div, neg_div]
        linarith
      calc
        ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            ∫⁻ w, ∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z - w‖ ^ 2 / (16 * t ^ 2)))
              ∂volume ∂agLine b u κ
          ≤ ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
              ∫⁻ _w, (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32)))
                ∂agLine b u κ :=
            mul_le_mul_of_nonneg_left (lintegral_mono hinner) bot_le
        _ = ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
              (agLine b u κ univ *
                ∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))) := by
            rw [lintegral_const, mul_comm (agLine b u κ univ)]
        _ ≤ _ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ag_line_mass hκ b u) bot_le) bot_le
    calc
      (∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2, agWide t (agLine b u κ) z)
        ≤ ∫⁻ _u in Icc (-3 * R) (3 * R),
            (ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
              (ENNReal.ofReal M * agSlopes b univ) *
              ∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))) :=
          lintegral_mono hsec
      _ = ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            (ENNReal.ofReal M * agSlopes b univ) *
            (∫⁻ z : E 2, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 32))) *
            volume (Icc (-3 * R) (3 * R)) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ?_ (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
          refine ENNReal.mul_lt_top ?_ ag_gauss2_lt_top
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  have hI_lt_top : I < ⊤ := by
    let B_top := ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ)) * M * S₂)
    calc
      I = ∫⁻ q : E 3, D3 q ^ (1 / 2 : ℝ) * D3 q := by
            refine lintegral_congr fun q => ?_
            rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
              ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 : ℝ) (by norm_num) (by norm_num),
              ENNReal.rpow_one]
      _ ≤ ∫⁻ q : E 3, B_top ^ (1 / 2 : ℝ) * D3 q :=
            lintegral_mono fun q =>
              mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hD3_le q) (by norm_num)) bot_le
      _ = B_top ^ (1 / 2 : ℝ) * ∫⁻ q : E 3, D3 q := lintegral_const_mul _ hD3_meas
      _ < ⊤ := ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
            hD3_int_lt_top
  -- Step 1: reduce LHS to I
  have hstep1 :
      (∫⁻ u in Icc (-3 * R) (3 * R),
        ENNReal.ofReal (agTrace t (agLine b u κ))) ≤
      ENNReal.ofReal (4 * Real.exp (1 / 8) / V₂) * I := by
    have hI_eq : I = ∫⁻ u in Icc (-3 * R) (3 * R),
        ∫⁻ z : E 2, agWide t (agLine b u κ) z ^ (3 / 2 : ℝ) := by
      unfold I
      rw [ag_lintegral_e3 (hD3_meas.pow_const _), ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Icc (-3 * R) (3 * R)
      · rw [Set.indicator_of_mem hu]
        refine lintegral_congr fun z => ?_
        have hmem : agMk3 u z ∈ W3 := by simpa [W3, ag_mk3_zero] using hu
        unfold D3
        rw [Set.indicator_of_mem hmem, ag_mk3_zero, ag_tail3_mk3]
      · rw [Set.indicator_of_notMem hu]
        have hm_u : Measurable (fun z : E 2 => D3 (agMk3 u z) ^ (3 / 2 : ℝ)) :=
          (hD3_meas.pow_const _).comp
            (ag_mk3_cont.measurable.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_eq_zero_iff hm_u]
        exact Filter.Eventually.of_forall fun z => by
          dsimp only
          have hmem : agMk3 u z ∉ W3 := by simpa [W3, ag_mk3_zero] using hu
          unfold D3
          rw [Set.indicator_of_notMem hmem, ENNReal.zero_rpow_of_pos (by norm_num)]
          rfl
    rw [hI_eq, ← lintegral_const_mul _
      ((hwide_joint_meas.pow_const _).lintegral_prod_right')]
    refine lintegral_mono fun u => ?_
    letI := hμ_fin u
    exact ag_trace_le_wide ht (agLine b u κ)
  -- Step 2: test function f = D3^(1/2)
  let f : E 3 → ℂ := fun q => ((Real.sqrt (D3 q).toReal : ℝ) : ℂ)
  have hf_meas : Measurable f :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp hD3_meas.ennreal_toReal)
  have hf_enorm (q : E 3) : ‖f q‖ₑ = D3 q ^ (1 / 2 : ℝ) := by
    unfold f
    change (↑‖((Real.sqrt (D3 q).toReal : ℝ) : ℂ)‖₊ : ℝ≥0∞) = _
    rw [← ENNReal.ofReal_toReal (by simp : (↑‖((Real.sqrt (D3 q).toReal : ℝ) : ℂ)‖₊ : ℝ≥0∞) ≠ ⊤)]
    change ENNReal.ofReal ‖((Real.sqrt (D3 q).toReal : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal (hD3_ne_top q)]
  have hf_eLp : eLpNorm f 3 volume = I ^ (1 / 3 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1
    unfold I
    refine lintegral_congr fun q => ?_
    rw [hf_enorm q, ← ENNReal.rpow_mul]
    norm_num
  have hf_lp : MemLp f 3 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), hf_eLp]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hI_lt_top.ne
  -- Step 3: expand I via Tonelli and apply ag_line_kernel_bound
  let ν_uz : Measure (ℝ × E 2) :=
    (volume.restrict (Icc (-3 * R) (3 * R))).prod (volume : Measure (E 2))
  have hI_expand :
      I = ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
        ∫⁻ d, ∫⁻ y,
          (∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
            ENNReal.ofReal (Real.exp (-‖z - (y + u • d)‖ ^ 2 / (16 * t ^ 2))) *
            ‖f (agMk3 u z)‖ₑ)
          ∂κ d ∂agSlopes b := by
    have h1 : I = ∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
        agWide t (agLine b u κ) z * ‖f (agMk3 u z)‖ₑ := by
      unfold I
      have hpoint (q : E 3) : D3 q ^ (3 / 2 : ℝ) = D3 q * ‖f q‖ₑ := by
        rw [hf_enorm q, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          ENNReal.rpow_add_of_nonneg (1 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
          ENNReal.rpow_one]
      have hD3f_meas : Measurable (fun q : E 3 => D3 q * ‖f q‖ₑ) :=
        hD3_meas.mul hf_meas.eNorm
      simp_rw [hpoint]
      rw [ag_lintegral_e3 hD3f_meas, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Icc (-3 * R) (3 * R)
      · rw [Set.indicator_of_mem hu]
        refine lintegral_congr fun z => ?_
        have hmem : agMk3 u z ∈ W3 := by simpa [W3, ag_mk3_zero] using hu
        unfold D3
        rw [Set.indicator_of_mem hmem, ag_mk3_zero, ag_tail3_mk3]
      · rw [Set.indicator_of_notMem hu]
        have hm_u : Measurable (fun z : E 2 => D3 (agMk3 u z) * ‖f (agMk3 u z)‖ₑ) :=
          hD3f_meas.comp
            (ag_mk3_cont.measurable.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_eq_zero_iff hm_u]
        exact Filter.Eventually.of_forall fun z => by
          dsimp only
          have hmem : agMk3 u z ∉ W3 := by simpa [W3, ag_mk3_zero] using hu
          unfold D3
          rw [Set.indicator_of_notMem hmem, zero_mul]
          rfl
    let H₁ : (ℝ × E 2) × E 2 → ℝ≥0∞ := fun p =>
      ∫⁻ y, ENNReal.ofReal (Real.exp (-‖p.1.2 - (y + p.1.1 • p.2)‖ ^ 2 / (16 * t ^ 2))) *
        ‖f (agMk3 p.1.1 p.1.2)‖ₑ ∂κ p.2
    have hH₁_meas : Measurable H₁ := by
      have hreg : agRegular (fun p : (ℝ × E 2) × E 2 => κ p.2) (ENNReal.ofReal M) :=
        ag_regular_comp hκ measurable_snd
      have hm_exp : Measurable (fun q : ((ℝ × E 2) × E 2) × E 2 =>
          ENNReal.ofReal (Real.exp (-‖q.1.1.2 - (q.2 + q.1.1.1 • q.1.2)‖ ^ 2 / (16 * t ^ 2)))) := by
        fun_prop
      have hG : Measurable (fun q : ((ℝ × E 2) × E 2) × E 2 =>
          ENNReal.ofReal (Real.exp (-‖q.1.1.2 - (q.2 + q.1.1.1 • q.1.2)‖ ^ 2 / (16 * t ^ 2))) *
          ‖f (agMk3 q.1.1.1 q.1.1.2)‖ₑ) :=
        hm_exp.mul (hf_meas.eNorm.comp (ag_mk3_cont.measurable.comp measurable_fst.fst))
      exact ag_expect_meas hreg hG
    have hprod_eq (uz : ℝ × E 2) :
        agWide t (agLine b uz.1 κ) uz.2 * ‖f (agMk3 uz.1 uz.2)‖ₑ =
          ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) * ∫⁻ d, H₁ (uz, d) ∂agSlopes b := by
      rw [hwide_eq uz.1 uz.2, mul_assoc]
      congr 1
      rw [← lintegral_mul_const _ (by
        have hreg : agRegular (fun d : E 2 => κ d) (ENNReal.ofReal M) := hκ
        exact ag_expect_meas hreg (by fun_prop : Measurable fun p : E 2 × E 2 =>
          ENNReal.ofReal (Real.exp (-‖uz.2 - (p.2 + uz.1 • p.1)‖ ^ 2 / (16 * t ^ 2)))))]
      refine lintegral_congr fun d => ?_
      unfold H₁
      rw [lintegral_mul_const _ (by fun_prop : Measurable fun y : E 2 =>
        ENNReal.ofReal (Real.exp (-‖uz.2 - (y + uz.1 • d)‖ ^ 2 / (16 * t ^ 2))))]
    have hprod_meas : Measurable (fun uz : ℝ × E 2 =>
        agWide t (agLine b uz.1 κ) uz.2 * ‖f (agMk3 uz.1 uz.2)‖ₑ) :=
      hwide_joint_meas.mul (hf_meas.eNorm.comp ag_mk3_cont.measurable)
    rw [h1, ← lintegral_prod _ hprod_meas.aemeasurable]
    simp_rw [hprod_eq]
    rw [lintegral_const_mul _ hH₁_meas.lintegral_prod_right',
      lintegral_lintegral_swap hH₁_meas.aemeasurable]
    congr 1
    refine lintegral_congr fun d => ?_
    haveI : IsFiniteMeasure (κ d) := ⟨lt_of_le_of_lt (hκ.2.1 d) hκ.1⟩
    have hm_expd : Measurable (fun p : (ℝ × E 2) × E 2 =>
        ENNReal.ofReal (Real.exp (-‖p.1.2 - (p.2 + p.1.1 • d)‖ ^ 2 / (16 * t ^ 2)))) := by
      fun_prop
    have hGd : Measurable (fun p : (ℝ × E 2) × E 2 =>
        ENNReal.ofReal (Real.exp (-‖p.1.2 - (p.2 + p.1.1 • d)‖ ^ 2 / (16 * t ^ 2))) *
        ‖f (agMk3 p.1.1 p.1.2)‖ₑ) :=
      hm_expd.mul (hf_meas.eNorm.comp (ag_mk3_cont.measurable.comp measurable_fst))
    calc
      (∫⁻ uz, H₁ (uz, d) ∂ν_uz)
        = ∫⁻ y, ∫⁻ uz,
            ENNReal.ofReal (Real.exp (-‖uz.2 - (y + uz.1 • d)‖ ^ 2 / (16 * t ^ 2))) *
            ‖f (agMk3 uz.1 uz.2)‖ₑ ∂ν_uz ∂κ d := by
          dsimp only [H₁]
          exact lintegral_lintegral_swap hGd.aemeasurable
      _ = _ := by
          refine lintegral_congr fun y => ?_
          exact lintegral_prod _ (hGd.comp (measurable_id.prodMk measurable_const)).aemeasurable
  -- Obtain uniform K and bound I ≤ ofReal (C_tot * t^(-0.000005)) * I^(1/3)
  classical
  have hexK : ∃ n : ℕ, 1 < (2 : ℝ) ^ n * (2 * t) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * t))
    refine ⟨n, ?_⟩
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast this.le
    have h1 : 1 < (n : ℝ) * (2 * t) := (div_lt_iff₀ (by positivity)).mp hn
    nlinarith
  let N₀ : ℕ := Nat.find hexK
  have hN₀_gt : 1 < (2 : ℝ) ^ N₀ * (2 * t) := Nat.find_spec hexK
  have hN₀_ne : N₀ ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hN₀_gt
    linarith
  let K : ℕ := N₀ - 1
  have hK_succ : K + 1 = N₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hN₀_ne)
  have hK_le : ∀ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j * (2 * t) ≤ 1 := by
    intro j hj
    have hlt : j < N₀ := by
      rw [← hK_succ]
      exact Finset.mem_range.mp hj
    exact le_of_not_gt (Nat.find_min hexK hlt)
  have hK_half : 1 / 2 < (2 : ℝ) ^ K * (2 * t) := by
    have h1 : 1 < 2 * ((2 : ℝ) ^ K * (2 * t)) := by
      rw [← mul_assoc, ← pow_succ', hK_succ]
      exact hN₀_gt
    linarith
  let wK : ℕ → ℝ := fun j =>
    if j = 0 then (1 : ℝ) else 4 ^ j * Real.exp (-(4 : ℝ) ^ (j - 1) / 4)
  have hwK_nn (j : ℕ) : 0 ≤ wK j := by
    unfold wK
    split_ifs <;> positivity
  have hkm_meas (j : ℕ) :
      Measurable (fun d : E 2 => kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d)) := by
    have hr : 0 < (2 : ℝ) ^ j * (2 * t) := by positivity
    let V_tube := volume (kakeyaTube3D ((2 : ℝ) ^ j * (2 * t)) (EuclideanSpace.single 0 1) 0)
    let g₀ : E 3 → ℝ≥0∞ :=
      fun ω => (⨆ a : E 3, ∫⁻ x in kakeyaTube3D ((2 : ℝ) ^ j * (2 * t)) ω a, ‖f x‖ₑ) / V_tube
    have hg₀ : Measurable g₀ :=
      (lowerSemicontinuous_iSup fun a => ag_tube_integral_lsc hr hf_meas a).measurable.div_const _
    have he : (fun d : E 2 => kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d)) = g₀ ∘ agDir :=
      funext fun d => ag_kakeya_eq_on_sphere f (ag_dir_norm d)
    rw [he]
    exact hg₀.comp ag_dir_cont.measurable
  have hboot : I ≤ ENNReal.ofReal (C_tot * t ^ (-(0.000005 : ℝ))) * I ^ (1 / 3 : ℝ) := by
    have hd_bound : ∀ᵐ d ∂agSlopes b,
        ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
          (∫⁻ y, (∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
            ENNReal.ofReal (Real.exp (-‖z - (y + u • d)‖ ^ 2 / (16 * t ^ 2))) *
            ‖f (agMk3 u z)‖ₑ) ∂κ d) ≤
        ENNReal.ofReal M *
          ((∑ j ∈ Finset.range (K + 1),
            ENNReal.ofReal (C₁ * wK j) *
              kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d)) +
          ENNReal.ofReal C_far * I ^ (1 / 3 : ℝ)) := by
      filter_upwards [ae_restrict_mem (isCompact_closedBall (0 : E 2) (2 * b)).measurableSet]
        with d hd
      have hinner (y : E 2) :
          ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            (∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
              ENNReal.ofReal (Real.exp (-‖z - (y + u • d)‖ ^ 2 / (16 * t ^ 2))) *
              ‖f (agMk3 u z)‖ₑ) ≤
          (∑ j ∈ Finset.range (K + 1),
            ENNReal.ofReal (C₁ * wK j) *
              kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d)) +
          ENNReal.ofReal C_far * I ^ (1 / 3 : ℝ) := by
        have h := ag_line_kernel_bound hR hb ht ht4 hK_le hK_half hf_meas hf_lp hd y
        rwa [hf_eLp] at h
      have hprod_meas : Measurable (fun y : E 2 =>
          ∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
            ENNReal.ofReal (Real.exp (-‖z - (y + u • d)‖ ^ 2 / (16 * t ^ 2))) *
            ‖f (agMk3 u z)‖ₑ) := by
        have hm1 : Measurable (fun p : (E 2 × ℝ) × E 2 =>
            ENNReal.ofReal (Real.exp (-‖p.2 - (p.1.1 + p.1.2 • d)‖ ^ 2 / (16 * t ^ 2)))) := by
          fun_prop
        have h1 : Measurable (fun p : (E 2 × ℝ) × E 2 =>
            ENNReal.ofReal (Real.exp (-‖p.2 - (p.1.1 + p.1.2 • d)‖ ^ 2 / (16 * t ^ 2))) *
            ‖f (agMk3 p.1.2 p.2)‖ₑ) :=
          hm1.mul
            (hf_meas.eNorm.comp (ag_mk3_cont.measurable.comp (measurable_fst.snd.prodMk measurable_snd)))
        exact h1.lintegral_prod_right'.lintegral_prod_right'
      rw [← lintegral_const_mul _ hprod_meas]
      calc
        (∫⁻ y, ENNReal.ofReal ((2 * t) ^ (-(2 : ℝ))) *
            (∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
              ENNReal.ofReal (Real.exp (-‖z - (y + u • d)‖ ^ 2 / (16 * t ^ 2))) *
              ‖f (agMk3 u z)‖ₑ) ∂κ d)
          ≤ ∫⁻ _y, ((∑ j ∈ Finset.range (K + 1),
              ENNReal.ofReal (C₁ * wK j) *
                kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d)) +
              ENNReal.ofReal C_far * I ^ (1 / 3 : ℝ)) ∂κ d :=
            lintegral_mono hinner
        _ = ((∑ j ∈ Finset.range (K + 1),
              ENNReal.ofReal (C₁ * wK j) *
                kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d)) +
              ENNReal.ofReal C_far * I ^ (1 / 3 : ℝ)) * κ d univ :=
            lintegral_const _
        _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hκ.2.1 d) bot_le
    have hI_le1 :
        I ≤ ENNReal.ofReal M *
          ((∑ j ∈ Finset.range (K + 1),
            ENNReal.ofReal (C₁ * wK j) *
              ∫⁻ d, kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d) ∂agSlopes b) +
          ENNReal.ofReal (C_far * S₂) * I ^ (1 / 3 : ℝ)) := by
      have hmeas_d : Measurable (fun d : E 2 =>
          ∫⁻ y, (∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
            ENNReal.ofReal (Real.exp (-‖z - (y + u • d)‖ ^ 2 / (16 * t ^ 2))) *
            ‖f (agMk3 u z)‖ₑ) ∂κ d) := by
        have hm1 : Measurable (fun p : (E 2 × E 2) × (ℝ × E 2) =>
            ENNReal.ofReal (Real.exp (-‖p.2.2 - (p.1.2 + p.2.1 • p.1.1)‖ ^ 2 / (16 * t ^ 2)))) := by
          fun_prop
        have hinner_m : Measurable (fun p : (E 2 × E 2) × (ℝ × E 2) =>
            ENNReal.ofReal (Real.exp (-‖p.2.2 - (p.1.2 + p.2.1 • p.1.1)‖ ^ 2 / (16 * t ^ 2))) *
            ‖f (agMk3 p.2.1 p.2.2)‖ₑ) :=
          hm1.mul (hf_meas.eNorm.comp (ag_mk3_cont.measurable.comp measurable_snd))
        have hF : Measurable (fun p : E 2 × E 2 =>
            ∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
              ENNReal.ofReal (Real.exp (-‖z - (p.2 + u • p.1)‖ ^ 2 / (16 * t ^ 2))) *
              ‖f (agMk3 u z)‖ₑ) := by
          have he : (fun p : E 2 × E 2 =>
              ∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ z : E 2,
                ENNReal.ofReal (Real.exp (-‖z - (p.2 + u • p.1)‖ ^ 2 / (16 * t ^ 2))) *
                ‖f (agMk3 u z)‖ₑ) =
              fun p : E 2 × E 2 => ∫⁻ uz,
                ENNReal.ofReal (Real.exp (-‖uz.2 - (p.2 + uz.1 • p.1)‖ ^ 2 / (16 * t ^ 2))) *
                ‖f (agMk3 uz.1 uz.2)‖ₑ ∂ν_uz := by
            funext p
            exact (lintegral_prod _ (hinner_m.comp
              (measurable_const.prodMk measurable_id)).aemeasurable).symm
          rw [he]
          exact hinner_m.lintegral_prod_right'
        exact ag_expect_meas hκ hF
      have hsum_d_meas : Measurable (fun d : E 2 =>
          ∑ j ∈ Finset.range (K + 1),
            ENNReal.ofReal (C₁ * wK j) *
              kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d)) :=
        Finset.measurable_sum _ fun j _ => measurable_const.mul (hkm_meas j)
      have hrhs_d_meas : Measurable (fun d : E 2 =>
          (∑ j ∈ Finset.range (K + 1),
            ENNReal.ofReal (C₁ * wK j) *
              kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d)) +
          ENNReal.ofReal C_far * I ^ (1 / 3 : ℝ)) :=
        hsum_d_meas.add measurable_const
      conv_lhs => rw [hI_expand, ← lintegral_const_mul _ hmeas_d]
      refine (lintegral_mono_ae hd_bound).trans ?_
      rw [lintegral_const_mul _ hrhs_d_meas]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [lintegral_add_left hsum_d_meas,
        lintegral_finsetSum (Finset.range (K + 1))
          (f := fun j d => ENNReal.ofReal (C₁ * wK j) *
            kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d))
          (fun j _ => measurable_const.mul (hkm_meas j)),
        lintegral_const]
      refine add_le_add ?_ ?_
      · refine Finset.sum_le_sum fun j _ => ?_
        rw [lintegral_const_mul _ (hkm_meas j)]
      · rw [mul_right_comm, ← ENNReal.ofReal_toReal (measure_ne_top (agSlopes b) univ),
          ← ENNReal.ofReal_mul (by unfold C_far; positivity)]
    have hsum_km :
        (∑ j ∈ Finset.range (K + 1),
          ENNReal.ofReal (C₁ * wK j) *
            ∫⁻ d, kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d) ∂agSlopes b) ≤
        ENNReal.ofReal (C₁ * 257 * C_sl * t ^ (-(0.000005 : ℝ))) * I ^ (1 / 3 : ℝ) := by
      have hterm (j : ℕ) (hj : j ∈ Finset.range (K + 1)) :
          ENNReal.ofReal (C₁ * wK j) *
            (∫⁻ d, kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d) ∂agSlopes b) ≤
          ENNReal.ofReal (C₁ * wK j * C_sl * t ^ (-(0.000005 : ℝ))) * I ^ (1 / 3 : ℝ) := by
        have h1 := hsl ((2 : ℝ) ^ j * (2 * t)) (by positivity) (hK_le j hj) f hf_meas hf_lp
        rw [hf_eLp] at h1
        have hpow : ((2 : ℝ) ^ j * (2 * t)) ^ (-(0.000005 : ℝ)) ≤ t ^ (-(0.000005 : ℝ)) := by
          have hge : t ≤ (2 : ℝ) ^ j * (2 * t) := by
            have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            nlinarith
          exact Real.rpow_le_rpow_of_nonpos ht hge (by norm_num)
        calc
          ENNReal.ofReal (C₁ * wK j) *
              (∫⁻ d, kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d) ∂agSlopes b)
            ≤ ENNReal.ofReal (C₁ * wK j) *
                (ENNReal.ofReal (C_sl * ((2 : ℝ) ^ j * (2 * t)) ^ (-(0.000005 : ℝ))) *
                  I ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 bot_le
          _ = ENNReal.ofReal (C₁ * wK j * (C_sl * ((2 : ℝ) ^ j * (2 * t)) ^ (-(0.000005 : ℝ)))) *
                I ^ (1 / 3 : ℝ) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by unfold C₁; positivity) (hwK_nn j))]
          _ ≤ ENNReal.ofReal (C₁ * wK j * C_sl * t ^ (-(0.000005 : ℝ))) * I ^ (1 / 3 : ℝ) := by
              refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
              rw [mul_assoc (C₁ * wK j) C_sl]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow hC_sl.le)
                (mul_nonneg (by unfold C₁; positivity) (hwK_nn j))
      calc
        (∑ j ∈ Finset.range (K + 1),
            ENNReal.ofReal (C₁ * wK j) *
              ∫⁻ d, kakeyaMaximal3D ((2 : ℝ) ^ j * (2 * t)) f (agDir d) ∂agSlopes b)
          ≤ ∑ j ∈ Finset.range (K + 1),
              ENNReal.ofReal (C₁ * wK j * C_sl * t ^ (-(0.000005 : ℝ))) * I ^ (1 / 3 : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.range (K + 1),
              ENNReal.ofReal (C₁ * wK j * C_sl * t ^ (-(0.000005 : ℝ)))) * I ^ (1 / 3 : ℝ) := by
            rw [← Finset.sum_mul]
        _ = ENNReal.ofReal (∑ j ∈ Finset.range (K + 1),
              C₁ * wK j * C_sl * t ^ (-(0.000005 : ℝ))) * I ^ (1 / 3 : ℝ) := by
            rw [← ENNReal.ofReal_sum_of_nonneg]
            intro j _
            have := hwK_nn j
            unfold C₁
            positivity
        _ ≤ ENNReal.ofReal (C₁ * 257 * C_sl * t ^ (-(0.000005 : ℝ))) * I ^ (1 / 3 : ℝ) := by
            refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
            have hfact : (∑ j ∈ Finset.range (K + 1),
                C₁ * wK j * C_sl * t ^ (-(0.000005 : ℝ))) =
                C₁ * (∑ j ∈ Finset.range (K + 1), wK j) * C_sl * t ^ (-(0.000005 : ℝ)) := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            rw [hfact]
            have h257 := ag_dyadic_weight_sum K
            have hC1_nn : 0 ≤ C₁ := by unfold C₁; positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h257 hC1_nn) hC_sl.le)
              (by positivity)
    have h1_le_t : (1 : ℝ) ≤ t ^ (-(0.000005 : ℝ)) := by
      have := ag_pow_le ht ht1 (by norm_num : -(0.000005 : ℝ) ≤ 0)
      simpa using this
    calc
      I ≤ ENNReal.ofReal M *
            (ENNReal.ofReal (C₁ * 257 * C_sl * t ^ (-(0.000005 : ℝ))) * I ^ (1 / 3 : ℝ) +
            ENNReal.ofReal (C_far * S₂) * I ^ (1 / 3 : ℝ)) :=
          hI_le1.trans (mul_le_mul_of_nonneg_left (add_le_add hsum_km le_rfl) bot_le)
      _ = ENNReal.ofReal (M * (C₁ * 257 * C_sl * t ^ (-(0.000005 : ℝ)) + C_far * S₂)) *
            I ^ (1 / 3 : ℝ) := by
          rw [← add_mul, ← mul_assoc,
            ← ENNReal.ofReal_add (by unfold C₁; positivity) (by unfold C_far; positivity),
            ← ENNReal.ofReal_mul hM.le]
      _ ≤ ENNReal.ofReal (C_tot * t ^ (-(0.000005 : ℝ))) * I ^ (1 / 3 : ℝ) := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
          unfold C_tot
          have hfar_nn : 0 ≤ C_far * S₂ := by unfold C_far; positivity
          have : C_far * S₂ ≤ C_far * S₂ * t ^ (-(0.000005 : ℝ)) := by
            calc
              C_far * S₂ = C_far * S₂ * 1 := (mul_one _).symm
              _ ≤ C_far * S₂ * t ^ (-(0.000005 : ℝ)) :=
                mul_le_mul_of_nonneg_left h1_le_t hfar_nn
          nlinarith
  -- Solve I ≤ A * I^(1/3)
  have hI_bound : I ≤ ENNReal.ofReal (C_tot ^ (3 / 2 : ℝ) * t ^ (-(0.00001 : ℝ))) := by
    let rI : ℝ := I.toReal
    let A : ℝ := C_tot * t ^ (-(0.000005 : ℝ))
    have hA : 0 < A := by unfold A; positivity
    have hrI_nn : 0 ≤ rI := ENNReal.toReal_nonneg
    have hI_eq : I = ENNReal.ofReal rI := (ENNReal.ofReal_toReal hI_lt_top.ne).symm
    have hreal : rI ≤ A * rI ^ (1 / 3 : ℝ) := by
      have h1 : ENNReal.ofReal rI ≤ ENNReal.ofReal (A * rI ^ (1 / 3 : ℝ)) := by
        rw [ENNReal.ofReal_mul hA.le,
          ← ENNReal.ofReal_rpow_of_nonneg hrI_nn (by norm_num), ← hI_eq]
        exact hboot
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hrI_le : rI ≤ A ^ (3 / 2 : ℝ) := by
      by_cases hz : rI = 0
      · rw [hz]; positivity
      have hpos : 0 < rI := lt_of_le_of_ne hrI_nn (Ne.symm hz)
      have h23 : rI ^ (2 / 3 : ℝ) ≤ A := by
        have hmul : rI ^ (2 / 3 : ℝ) * rI ^ (1 / 3 : ℝ) ≤ A * rI ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hpos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
          exact hreal
        exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hpos _)
      calc
        rI = (rI ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_mul hpos.le]
          norm_num
        _ ≤ A ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h23 (by norm_num)
    rw [hI_eq]
    apply ENNReal.ofReal_le_ofReal
    calc
      rI ≤ A ^ (3 / 2 : ℝ) := hrI_le
      _ = C_tot ^ (3 / 2 : ℝ) * (t ^ (-(0.000005 : ℝ))) ^ (3 / 2 : ℝ) := by
          unfold A
          exact Real.mul_rpow hC_tot.le (by positivity)
      _ = C_tot ^ (3 / 2 : ℝ) * t ^ (-(0.0000075 : ℝ)) := by
          rw [← Real.rpow_mul ht.le]
          norm_num
      _ ≤ C_tot ^ (3 / 2 : ℝ) * t ^ (-(0.00001 : ℝ)) :=
          mul_le_mul_of_nonneg_left (ag_pow_le ht ht1 (by norm_num)) (by positivity)
  calc
    (∫⁻ u in Icc (-3 * R) (3 * R), ENNReal.ofReal (agTrace t (agLine b u κ)))
      ≤ ENNReal.ofReal (4 * Real.exp (1 / 8) / V₂) *
          ENNReal.ofReal (C_tot ^ (3 / 2 : ℝ) * t ^ (-(0.00001 : ℝ))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hI_bound bot_le)
    _ = ENNReal.ofReal (C_out * t ^ (-(0.00001 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold C_out
        ring

private lemma ag_dual_estimate (hKM : KakeyaMaximal3D)
    {R b M_test : ℝ} (hR : 1 ≤ R) (hb : 0 < b) (hMt : 0 < M_test) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ {ι : Type*} [Fintype ι]
        (ν : ι → Kernel (Mat 4 2) (E 2)) [∀ i, IsSFiniteKernel (ν i)],
        (∀ A, A ∉ box 4 2 b → ∀ i, ν i A = 0) →
        (∀ A, (∑ i, ν i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ δ →
        ∀ a : E 3, ‖a‖ ≤ 1 →
          (∀ p i, IsFiniteMeasure (agTst ν a b p i)) ∧
          (∀ p, MeasurableSet (agLight t (agTst ν a b p))) ∧
          (∀ p i, Integrable (agRoot t (agTst ν a b p)) (agTst ν a b p i)) ∧
          Integrable (fun p => agD t (agTst ν a b p)) (agParam R b) ∧
          (∫ p, agD t (agTst ν a b p) ∂agParam R b) ≤
            D * t ^ (-(0.00001 : ℝ)) := by
  obtain ⟨C, δ, hC, hδ, htrace⟩ := ag_dual_trace hKM hR hb hMt
  let V := (volume : Measure (Mat 3 2)) (box 3 2 (2 * b))
  have hV : V < ⊤ := ag_box_three_finite hb
  let D := C * (1 + V.toReal)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D, δ, hD, hδ, ?_⟩
  intro ι _ ν _ _hzero hm t ht ht1 hsmall a _ha
  let ζ := agTst ν a b
  have hfin (p : ℝ × Mat 3 2) (i : ι) : IsFiniteMeasure (ζ p i) :=
    ag_tst_finite ν hm a b p i
  refine ⟨hfin, ?_, ?_, ?_⟩
  · intro p
    letI : ∀ i, IsFiniteMeasure (ζ p i) := hfin p
    exact ag_light_meas t (ζ p)
  · intro p i
    letI : ∀ i, IsFiniteMeasure (ζ p i) := hfin p
    exact ag_root_integrable ht (ζ p) (ζ p i)
  let κ := fun (B : Mat 3 2) (i : ι) (d : E 2) => ν i (agMatrix a B d)
  have hκ (B : Mat 3 2) (i : ι) :
      agRegular (κ B i) (ENNReal.ofReal M_test) := by
    refine ⟨ENNReal.ofReal_lt_top, fun d =>
      ag_individual_test ν hm i (agMatrix a B d), ?_⟩
    intro s hs
    exact ((ν i).measurable_coe hs).comp
      ((ag_matrix_cont a).measurable.comp (measurable_const.prodMk measurable_id))
  have hTotal (B : Mat 3 2) :
      agRegular (fun d => ∑ i, κ B i d) (ENNReal.ofReal M_test) :=
    ag_regular_sum (κ B) ENNReal.ofReal_lt_top (fun d => hm (agMatrix a B d))
      (fun i => (hκ B i).2.2)
  let F := fun p : ℝ × Mat 3 2 => agD t (ζ p)
  have he (p : ℝ × Mat 3 2) :
      F p = agTrace t (agLine b p.1 (fun d => ∑ i, κ p.2 i d)) := by
    letI : ∀ i, IsFiniteMeasure (ζ p i) := hfin p
    rw [ag_line_sum (κ p.2) (hκ p.2) (hTotal p.2) b p.1]
    exact ag_d_sum ht (ζ p)
  have hn (p : ℝ × Mat 3 2) : 0 ≤ F p := by
    rw [he]
    exact ag_trace_nonneg _ _
  let K := fun q : (ℝ × Mat 3 2) × E 2 => ∑ i, ν i (agMatrix a q.1.2 q.2)
  have hK : agRegular K (ENNReal.ofReal M_test) := by
    refine ag_regular_sum
      (fun i (q : (ℝ × Mat 3 2) × E 2) => ν i (agMatrix a q.1.2 q.2))
      ENNReal.ofReal_lt_top (fun q => hm (agMatrix a q.1.2 q.2)) ?_
    intro i s hs
    exact ((ν i).measurable_coe hs).comp
      ((ag_matrix_cont a).measurable.comp
        (measurable_fst.snd.prodMk measurable_snd))
  have hFm : Measurable F := by
    rw [funext he]
    exact ag_trace_meas (ag_line_regular hK b measurable_fst) ht
  have hsec (B : Mat 3 2) :
      (∫⁻ u in Icc (-3 * R) (3 * R), ENNReal.ofReal (F (u, B)) ∂volume) ≤
        ENNReal.ofReal (C * t ^ (-(0.00001 : ℝ))) := by
    simp_rw [he]
    exact htrace _ (hTotal B) t ht ht1 hsmall
  have hbound :
      (∫⁻ p, ENNReal.ofReal (F p) ∂agParam R b) ≤
        ENNReal.ofReal (D * t ^ (-(0.00001 : ℝ))) := by
    unfold agParam
    rw [lintegral_prod_symm _ hFm.ennreal_ofReal.aemeasurable]
    calc
      _ ≤ ∫⁻ _B in box 3 2 (2 * b),
          ENNReal.ofReal (C * t ^ (-(0.00001 : ℝ))) ∂volume :=
        lintegral_mono hsec
      _ = ENNReal.ofReal (C * t ^ (-(0.00001 : ℝ)) * V.toReal) := by
        rw [lintegral_const, Measure.restrict_apply_univ,
          ENNReal.ofReal_mul (by positivity : 0 ≤ C * t ^ (-(0.00001 : ℝ))),
          ENNReal.ofReal_toReal hV.ne]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        unfold D
        calc
          _ = C * V.toReal * t ^ (-(0.00001 : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hC.le) (by positivity)
  exact ag_integrable_of_bound hFm hn (by positivity) hbound

private lemma ag_tail_cont : Continuous (fun x : E 4 => tailE (j := 3) x) := by
  unfold tailE
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fun_prop

private lemma ag_drop_cont : Continuous agDrop :=
  (ag_tail_cont.comp continuous_fst).prodMk continuous_snd

private lemma ag_height_cont (a : E 3) : Continuous (agHeightCoord a) := by
  unfold agHeightCoord
  have h : Continuous (fun x : Z 4 2 => tailE (j := 3) x.1) :=
    ag_tail_cont.comp continuous_fst
  fun_prop

private lemma ag_window_meas (a : E 3) (t u : ℝ) :
    MeasurableSet {x : Z 4 2 | |agHeightCoord a x - u| ≤ t ^ (1.0015 : ℝ)} :=
  measurableSet_le ((ag_height_cont a).measurable.sub measurable_const).abs
    measurable_const

private lemma ag_slice_univ (a : E 3) (t u : ℝ) (ρ : Measure (Z 4 2)) :
    agSlice a t u ρ univ =
      ρ {x : Z 4 2 | |agHeightCoord a x - u| ≤ t ^ (1.0015 : ℝ)} := by
  unfold agSlice
  rw [Measure.map_apply ag_drop_cont.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

private lemma ag_window_mass (a : E 3) {t : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] :
    (∫⁻ u : ℝ, ρ {x : Z 4 2 | |agHeightCoord a x - u| ≤ t ^ (1.0015 : ℝ)}) ≤
      ENNReal.ofReal (2 * t ^ (1.0015 : ℝ)) * ρ univ := by
  let l := t ^ (1.0015 : ℝ)
  let F : ℝ → Z 4 2 → ℝ≥0∞ := fun u =>
    {x : Z 4 2 | |agHeightCoord a x - u| ≤ l}.indicator (fun _ => 1)
  have hF : Measurable (Function.uncurry F) := by
    have hw : MeasurableSet
        {p : ℝ × Z 4 2 | |agHeightCoord a p.2 - p.1| ≤ l} :=
      measurableSet_le
        (((ag_height_cont a).measurable.comp measurable_snd).sub measurable_fst).abs
        measurable_const
    exact measurable_const.indicator hw
  have he (u : ℝ) :
      ρ {x : Z 4 2 | |agHeightCoord a x - u| ≤ t ^ (1.0015 : ℝ)} =
        ∫⁻ x, F u x ∂ρ := by
    unfold F l
    rw [lintegral_indicator (ag_window_meas a t u), lintegral_const,
      Measure.restrict_apply_univ, one_mul]
  simp_rw [he]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal (2 * l) ∂ρ := by
      refine lintegral_mono fun x => ?_
      let J := Icc (agHeightCoord a x - l) (agHeightCoord a x + l)
      calc
        _ ≤ ∫⁻ u : ℝ, J.indicator (fun _ => (1 : ℝ≥0∞)) u := by
          refine lintegral_mono fun u => ?_
          by_cases h : |agHeightCoord a x - u| ≤ l
          · have hu : u ∈ J := by
              obtain ⟨h₁, h₂⟩ := abs_le.mp h
              exact ⟨by linarith, by linarith⟩
            simp [F, h, hu]
          · simp [F, h]
        _ = ENNReal.ofReal (2 * l) := by
          unfold J
          rw [lintegral_indicator measurableSet_Icc, lintegral_const,
            Measure.restrict_apply_univ, one_mul, Real.volume_Icc]
          congr 1
          ring
    _ = _ := by rw [lintegral_const]

private lemma ag_slice_geometry {a : E 3} (ha : ‖a‖ ≤ 1)
    {t r : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (htr : t ≤ r)
    (u : ℝ) (z : Z 3 2) :
    ∃ w : Z 4 2,
      agDrop ⁻¹' Metric.closedBall z r ∩
        {x : Z 4 2 | |agHeightCoord a x - u| ≤ t ^ (1.0015 : ℝ)} ⊆
        Metric.closedBall w (3 * r) := by
  let v : E 4 := WithLp.toLp 2
    (Fin.cons (u - inner ℝ a z.1) (fun i : Fin 3 => z.1 i))
  refine ⟨(v, z.2), ?_⟩
  rintro x ⟨hx, hu⟩
  change agDrop x ∈ Metric.closedBall z r at hx
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at hx
  change ‖tailE x.1 - z.1‖ ≤ r ∧ ‖x.2 - z.2‖ ≤ r at hx
  have hr : 0 < r := ht.trans_le htr
  have hl : t ^ (1.0015 : ℝ) ≤ r := by
    calc
      _ ≤ t ^ (1 : ℝ) := ag_pow_le ht ht1 (by norm_num)
      _ = t := Real.rpow_one _
      _ ≤ r := htr
  have hi : |inner ℝ a (tailE x.1 - z.1)| ≤ r := by
    calc
      _ ≤ ‖a‖ * ‖tailE x.1 - z.1‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * r := mul_le_mul ha hx.1 (norm_nonneg _) zero_le_one
      _ = r := one_mul _
  change |agHeightCoord a x - u| ≤ t ^ (1.0015 : ℝ) at hu
  have h₀ : |x.1 0 - (u - inner ℝ a z.1)| ≤ 2 * r := by
    unfold agHeightCoord at hu
    rw [inner_sub_right] at hi
    obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
    obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : ‖x.1 - v‖ ^ 2 =
      |x.1 0 - (u - inner ℝ a z.1)| ^ 2 + ‖tailE x.1 - z.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
      EuclideanSpace.norm_sq_eq]
    simp [v, tailE, Real.norm_eq_abs]
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff]
  change ‖x.1 - v‖ ≤ 3 * r ∧ ‖x.2 - z.2‖ ≤ 3 * r
  refine ⟨?_, by linarith [hx.2]⟩
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hx.1 2
  nlinarith only [he, h₁, h₂, hr, norm_nonneg (x.1 - v), sq_nonneg r]

private lemma ag_slice_ball {a : E 3} (ha : ‖a‖ ≤ 1)
    {t s C M : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 ≤ s) (hC : 0 < C) (hM : 0 < M)
    (ρ : Measure (Z 4 2)) (hm : ρ univ ≤ ENNReal.ofReal M)
    (hball : HasBallBound ρ s C) (u : ℝ) (z : Z 3 2)
    (r : ℝ) (htr : t ≤ r) :
    (agSlice a t u ρ (Metric.closedBall z r)).toReal ≤
      ((C + M) * (3 : ℝ) ^ s) * r ^ s := by
  have hr : 0 < r := ht.trans_le htr
  obtain ⟨w, hw⟩ := ag_slice_geometry ha ht ht1 htr u z
  have hfull : ρ (Metric.closedBall w (3 * r)) ≤
      ENNReal.ofReal ((C + M) * (3 * r) ^ s) := by
    by_cases h : 3 * r ≤ 1
    · exact (hball w (3 * r) (by positivity) h).trans
        (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    · have hp : 1 ≤ (3 * r) ^ s :=
        Real.one_le_rpow (by linarith) hs
      refine (measure_mono (Set.subset_univ _)).trans (hm.trans ?_)
      apply ENNReal.ofReal_le_ofReal
      exact (show M ≤ C + M by linarith).trans
        (le_mul_of_one_le_right (by positivity) hp)
  have h : agSlice a t u ρ (Metric.closedBall z r) ≤
      ENNReal.ofReal ((C + M) * (3 * r) ^ s) := by
    unfold agSlice
    have hz := (isCompact_closedBall z r).measurableSet
    rw [Measure.map_apply ag_drop_cont.measurable hz,
      Measure.restrict_apply (ag_drop_cont.measurable hz)]
    exact (measure_mono hw).trans hfull
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le, ← mul_assoc] at hh
  exact hh

private def agG (c r : ℝ) (x y : Z 3 2) : ℝ :=
  Real.exp (-c * ‖x - y‖ ^ 2 / (2 * r) ^ 2)

private lemma ag_g_le_one {c : ℝ} (hc : 0 < c) (r : ℝ) (x y : Z 3 2) :
    agG c r x y ≤ 1 := by
  unfold agG
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)

private lemma ag_g_integrable {c : ℝ} (hc : 0 < c)
    (μ : Measure (Z 3 2)) [IsFiniteMeasure μ] (r : ℝ) (x : Z 3 2) :
    Integrable (agG c r x) μ := by
  have h : Continuous (agG c r x) := by
    unfold agG
    fun_prop
  refine (integrable_const (1 : ℝ)).mono' h.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < agG c r x y from Real.exp_pos _)]
  exact ag_g_le_one hc r x y

private lemma ag_g_far {c A r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hA : 0 < A) (hAc : 512 ≤ c * A ^ 2)
    (x y : Z 3 2) (hxy : A * r < ‖x - y‖) :
    agG c r x y ≤ 1 / 32 * agG c (2 * r) x y := by
  have h : 512 * r ^ 2 ≤ c * ‖x - y‖ ^ 2 := by
    calc
      _ ≤ c * A ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_right hAc (sq_nonneg _)
      _ = c * (A * r) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hxy.le 2) hc.le
  have he : Real.exp (-(96 : ℝ)) ≤ 1 / 32 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.add_one_le_exp (96 : ℝ)])
  unfold agG
  calc
    _ ≤ Real.exp (-96 + -c * ‖x - y‖ ^ 2 / (2 * (2 * r)) ^ 2) := by
      apply Real.exp_le_exp.mpr
      field_simp
      linarith only [h]
    _ = Real.exp (-96) * Real.exp (-c * ‖x - y‖ ^ 2 / (2 * (2 * r)) ^ 2) :=
      Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

private lemma ag_g_step {c A r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hA : 0 < A) (hAc : 512 ≤ c * A ^ 2)
    (μ : Measure (Z 3 2)) [IsFiniteMeasure μ] (x : Z 3 2) :
    (∫ y, agG c r x y ∂μ) ≤
      (μ (Metric.closedBall x (A * r))).toReal +
        1 / 32 * ∫ y, agG c (2 * r) x y ∂μ := by
  let V := Metric.closedBall x (A * r)
  have hV : MeasurableSet V := (isCompact_closedBall x (A * r)).measurableSet
  have hi : Integrable (V.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator hV
  have hg := ag_g_integrable hc μ (2 * r) x
  calc
    _ ≤ ∫ y, V.indicator (fun _ => (1 : ℝ)) y +
          1 / 32 * agG c (2 * r) x y ∂μ := by
      refine integral_mono (ag_g_integrable hc μ r x)
        (hi.add (hg.const_mul _)) fun y => ?_
      by_cases hy : y ∈ V
      · rw [Set.indicator_of_mem hy]
        exact (ag_g_le_one hc r x y).trans
          (le_add_of_nonneg_right
            (mul_nonneg (by norm_num) (show 0 ≤ agG c (2 * r) x y from
              (Real.exp_pos _).le)))
      · rw [Set.indicator_of_notMem hy, zero_add]
        have hxy : A * r < ‖x - y‖ := by
          unfold V at hy
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
          exact lt_of_not_ge hy
        exact ag_g_far hc hr hA hAc x y hxy
    _ = _ := by
      rw [integral_add hi (hg.const_mul _), integral_indicator hV,
        integral_const_mul, setIntegral_const]
      simp [V, Measure.real]

private lemma ag_gaussian_growth {c s C : ℝ} (hc : 0 < c)
    (hs : 0 ≤ s) (hs4 : s ≤ 4) (hC : 0 < C) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (t : ℝ), 0 < t →
      ∀ (μ : Measure (Z 3 2)) [IsFiniteMeasure μ],
        (μ univ).toReal ≤ C →
        (∀ x r, t ≤ r → (μ (Metric.closedBall x r)).toReal ≤ C * r ^ s) →
        gZ c (2 * t) μ ≤ Q * t ^ s * (μ univ).toReal := by
  let A := 1 + 512 / c
  have hA : 1 ≤ A := by
    unfold A
    exact le_add_of_nonneg_right (by positivity)
  have hA' : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hAc : 512 ≤ c * A ^ 2 := by
    calc
      (512 : ℝ) = c * (512 / c) := by field_simp
      _ ≤ c * A := mul_le_mul_of_nonneg_left (by unfold A; linarith) hc.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hc.le
  let Q := C + 2 * (C * A ^ s)
  have hQ : 0 < Q := by unfold Q; positivity
  have hCQ : C ≤ Q := by
    unfold Q
    exact le_add_of_nonneg_right (by positivity)
  have htwo : (2 : ℝ) ^ s ≤ 16 := by
    calc
      _ ≤ (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs4
      _ = 16 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
  refine ⟨Q, hQ, ?_⟩
  intro t ht μ _ hm hball
  have hiter (n : ℕ) :
      ∀ r : ℝ, t ≤ r → 1 ≤ (2 : ℝ) ^ n * r →
        ∀ x : Z 3 2, (∫ y, agG c r x y ∂μ) ≤ Q * r ^ s := by
    induction n with
    | zero =>
      intro r _ hr x
      rw [pow_zero, one_mul] at hr
      calc
        _ ≤ ∫ _y, (1 : ℝ) ∂μ :=
          integral_mono (ag_g_integrable hc μ r x) (integrable_const _)
            (ag_g_le_one hc r x)
        _ = (μ univ).toReal := by simp [Measure.real]
        _ ≤ Q := hm.trans hCQ
        _ ≤ _ := le_mul_of_one_le_right hQ.le (Real.one_le_rpow hr hs)
    | succ n ih =>
      intro r htr hn x
      have hr : 0 < r := ht.trans_le htr
      have htr' : t ≤ A * r :=
        htr.trans (le_mul_of_one_le_left hr.le hA)
      have hnext : 1 ≤ (2 : ℝ) ^ n * (2 * r) := by
        rw [pow_succ, mul_assoc] at hn
        exact hn
      have hrec := ih (2 * r) (by linarith) hnext x
      have hpow : (2 * r) ^ s ≤ 16 * r ^ s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
        exact mul_le_mul_of_nonneg_right htwo (by positivity)
      calc
        _ ≤ (μ (Metric.closedBall x (A * r))).toReal +
            1 / 32 * ∫ y, agG c (2 * r) x y ∂μ :=
          ag_g_step hc hr hA' hAc μ x
        _ ≤ C * (A * r) ^ s + 1 / 32 * (Q * (16 * r ^ s)) :=
          add_le_add (hball x _ htr')
            (mul_le_mul_of_nonneg_left
              (hrec.trans (mul_le_mul_of_nonneg_left hpow hQ.le)) (by norm_num))
        _ ≤ Q * r ^ s := by
          rw [Real.mul_rpow hA'.le hr.le]
          unfold Q
          nlinarith only [mul_nonneg hC.le (Real.rpow_nonneg hr.le s)]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / t) (by norm_num : (1 : ℝ) < 2)
  have hn' : 1 ≤ (2 : ℝ) ^ n * t := ((div_lt_iff₀ ht).mp hn).le
  calc
    gZ c (2 * t) μ ≤ ∫ _x, Q * t ^ s ∂μ := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · exact Filter.Eventually.of_forall fun _ =>
          integral_nonneg fun _ => (Real.exp_pos _).le
      · exact Filter.Eventually.of_forall (hiter n t le_rfl hn')
    _ = _ := by simp only [integral_const, smul_eq_mul, Measure.real, mul_comm]

private lemma ag_source_mass_bound {M_src C_ball s K c : ℝ}
    (hMs : 0 < M_src) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ S : ℝ, 0 < S ∧
      ∀ {ι : Type*} [Fintype ι]
        (ρ : ι → Measure (Z 4 2)) [∀ i, IsFiniteMeasure (ρ i)],
        (Measure.sum ρ) univ ≤ ENNReal.ofReal M_src →
        HasBallBound (Measure.sum ρ) s C_ball →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ a : E 3, ‖a‖ ≤ 1 → ∀ R : ℝ,
          (∫⁻ u in Icc (-3 * R) (3 * R), ∑ i,
            ENNReal.ofReal (K * (2 * t) ^ (-(2 : ℝ)) *
              gZ c (2 * t) (agSlice a t u (ρ i))) ∂volume) ≤
            ENNReal.ofReal (S * t ^ (2.4995 : ℝ)) := by
  have hs : 0 ≤ s := by linarith
  let C := (C_ball + M_src) * (3 : ℝ) ^ s
  have hC : 0 < C := by unfold C; positivity
  have hMC : M_src ≤ C := by
    exact (show M_src ≤ C_ball + M_src by linarith).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) hs))
  obtain ⟨Q, hQ, hgauss⟩ := ag_gaussian_growth hc hs (by linarith) hC
  refine ⟨1 + 2 * K * Q * M_src, by positivity, ?_⟩
  intro ι _ ρ _ hmass hball t ht ht1 a ha R
  let μ := Measure.sum ρ
  letI : IsFiniteMeasure μ :=
    ⟨lt_of_le_of_lt hmass ENNReal.ofReal_lt_top⟩
  have hm (i : ι) : ρ i univ ≤ ENNReal.ofReal M_src := by
    refine le_trans ?_ hmass
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact Finset.single_le_sum
      (fun j _ => (show 0 ≤ ρ j univ from bot_le)) (Finset.mem_univ i)
  let W := fun u : ℝ =>
    {x : Z 4 2 | |agHeightCoord a x - u| ≤ t ^ (1.0015 : ℝ)}
  let F := K * t ^ (-(2 : ℝ)) * (Q * t ^ s)
  have hF : 0 ≤ F := by unfold F; positivity
  have hpiece (u : ℝ) (i : ι) :
      ENNReal.ofReal (K * (2 * t) ^ (-(2 : ℝ)) *
        gZ c (2 * t) (agSlice a t u (ρ i))) ≤
        ENNReal.ofReal F * ρ i (W u) := by
    let β := agSlice a t u (ρ i)
    letI : IsFiniteMeasure β := by unfold β agSlice; infer_instance
    have he : β univ = ρ i (W u) := ag_slice_univ a t u (ρ i)
    have hmβ : (β univ).toReal ≤ C := by
      have hβ : β univ ≤ ENNReal.ofReal M_src := by
        rw [he]
        exact (measure_mono (Set.subset_univ _)).trans (hm i)
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hβ
      rw [ENNReal.toReal_ofReal hMs.le] at h
      exact h.trans hMC
    have hg := hgauss t ht β hmβ
      (ag_slice_ball ha ht ht1 hs hCb hMs (ρ i) (hm i)
        (ag_individual_ball ρ hball i) u)
    have hp : (2 * t) ^ (-(2 : ℝ)) ≤ t ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)
    calc
      _ ≤ ENNReal.ofReal
          (K * (2 * t) ^ (-(2 : ℝ)) * (Q * t ^ s * (β univ).toReal)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg (by positivity))
      _ ≤ ENNReal.ofReal
          (K * t ^ (-(2 : ℝ)) * (Q * t ^ s * (β univ).toReal)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp hK) (by positivity))
      _ = ENNReal.ofReal F * ρ i (W u) := by
        rw [← mul_assoc, ENNReal.ofReal_mul hF,
          ENNReal.ofReal_toReal (measure_ne_top β univ), he]
  have hsum (u : ℝ) :
      (∑ i, ENNReal.ofReal (K * (2 * t) ^ (-(2 : ℝ)) *
        gZ c (2 * t) (agSlice a t u (ρ i)))) ≤
        ENNReal.ofReal F * μ (W u) := by
    unfold μ
    rw [Measure.sum_apply _ (ag_window_meas a t u), tsum_fintype, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hpiece u i
  have hw : (∫⁻ u : ℝ, μ (W u)) ≤
      ENNReal.ofReal (2 * t ^ (1.0015 : ℝ)) * ENNReal.ofReal M_src :=
    (ag_window_mass a ht μ).trans (mul_le_mul_of_nonneg_left hmass bot_le)
  calc
    _ ≤ ∫⁻ u : ℝ, ENNReal.ofReal F * μ (W u) :=
      lintegral_mono' Measure.restrict_le_self hsum
    _ = ENNReal.ofReal F * ∫⁻ u : ℝ, μ (W u) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal F *
        (ENNReal.ofReal (2 * t ^ (1.0015 : ℝ)) * ENNReal.ofReal M_src) :=
      mul_le_mul_of_nonneg_left hw bot_le
    _ = ENNReal.ofReal
        (2 * K * Q * M_src * t ^ (-(2 : ℝ) + s + 1.0015)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * t ^ (1.0015 : ℝ)),
        ← ENNReal.ofReal_mul hF, Real.rpow_add ht, Real.rpow_add ht]
      unfold F
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul (by linarith)
        (ag_pow_le ht ht1 (by linarith)) (by positivity) (by positivity)

private lemma ag_pa_cont :
    Continuous (fun p : Mat 3 2 × Z 3 2 => PA p.1 p.2) := by
  change Continuous (fun p : (Fin 2 → Fin 3 → ℝ) × Z 3 2 =>
    p.2.2 - (WithLp.toLp 2 (fun i : Fin 2 =>
      ∑ j : Fin 3, p.1 i j * p.2.1 j) : E 2))
  refine continuous_snd.snd.sub ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fun_prop

private lemma ag_height_joint_cont :
    Continuous (fun q : E 3 × Z 4 2 => agHeightCoord q.1 q.2) := by
  have h : Continuous (fun q : E 3 × Z 4 2 => tailE (j := 3) q.2.1) :=
    ag_tail_cont.comp continuous_snd.fst
  unfold agHeightCoord
  fun_prop

private lemma ag_height_ball_meas (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (t r : ℝ) :
    Measurable (fun q : (E 3 × (ℝ × Mat 3 2)) × E 2 =>
      (((agSlice q.1.1 t q.1.2.1 ρ).map (PA q.1.2.2))
        (Metric.closedBall q.2 r)).toReal) := by
  let X := (E 3 × (ℝ × Mat 3 2)) × E 2
  let V := fun q : X =>
    agDrop ⁻¹' (PA q.1.2.2 ⁻¹' Metric.closedBall q.2 r) ∩
      {x : Z 4 2 | |agHeightCoord q.1.1 x - q.1.2.1| ≤ t ^ (1.0015 : ℝ)}
  have hPA (q : X) : Continuous (PA q.1.2.2) :=
    ag_pa_cont.comp (continuous_const.prodMk continuous_id)
  have hV (q : X) : MeasurableSet (V q) :=
    (ag_drop_cont.measurable ((hPA q).measurable
      (isCompact_closedBall q.2 r).measurableSet)).inter
        (ag_window_meas q.1.1 t q.1.2.1)
  let F := fun p : X × Z 4 2 =>
    (V p.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2
  have hF : Measurable F := by
    have hp : Measurable (fun p : X × Z 4 2 =>
        PA p.1.1.2.2 (agDrop p.2)) :=
      ag_pa_cont.measurable.comp
        (measurable_fst.fst.snd.snd.prodMk
          (ag_drop_cont.measurable.comp measurable_snd))
    have hh : Measurable (fun p : X × Z 4 2 =>
        agHeightCoord p.1.1.1 p.2) :=
      ag_height_joint_cont.measurable.comp
        (measurable_fst.fst.fst.prodMk measurable_snd)
    have h₁ : MeasurableSet {p : X × Z 4 2 |
        dist (PA p.1.1.2.2 (agDrop p.2)) p.1.2 ≤ r} :=
      measurableSet_le (hp.dist measurable_fst.snd) measurable_const
    have h₂ : MeasurableSet {p : X × Z 4 2 |
        |agHeightCoord p.1.1.1 p.2 - p.1.1.2.1| ≤ t ^ (1.0015 : ℝ)} :=
      measurableSet_le (hh.sub measurable_fst.fst.snd.fst).abs measurable_const
    exact measurable_const.indicator (h₁.inter h₂)
  have he : (fun q : X =>
      (((agSlice q.1.1 t q.1.2.1 ρ).map (PA q.1.2.2))
        (Metric.closedBall q.2 r)).toReal) =
      (fun q => (∫⁻ x, F (q, x) ∂ρ).toReal) := by
    funext q
    have hc := (isCompact_closedBall q.2 r).measurableSet
    unfold agSlice F
    rw [Measure.map_apply (hPA q).measurable hc,
      Measure.map_apply ag_drop_cont.measurable ((hPA q).measurable hc),
      Measure.restrict_apply
        (ag_drop_cont.measurable ((hPA q).measurable hc)),
      lintegral_indicator (hV q), lintegral_const,
      Measure.restrict_apply_univ, one_mul]
  rw [he]
  have hm : Measurable (fun q : X => ∫⁻ x, F (q, x) ∂ρ) :=
    hF.lintegral_prod_right'
  exact hm.ennreal_toReal

private lemma ag_height_line_regular (ν : Kernel (Mat 4 2) (E 2))
    {M : ℝ} (hm : ∀ A, ν A univ ≤ ENNReal.ofReal M) (b : ℝ) :
    agRegular (fun q : E 3 × (ℝ × Mat 3 2) =>
      agLine b q.2.1 (fun d => ν (agMatrix q.1 q.2.2 d)))
      (ENNReal.ofReal M * agSlopes b univ) := by
  have hk : agRegular (fun A => ν A) (ENNReal.ofReal M) :=
    ⟨ENNReal.ofReal_lt_top, hm, fun _ hs => ν.measurable_coe hs⟩
  have hf : Measurable (fun q : (E 3 × (ℝ × Mat 3 2)) × E 2 =>
      agMatrix q.1.1 q.1.2.2 q.2) :=
    ag_joint_matrix_cont.measurable.comp
      ((measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd)
  exact ag_line_regular (ag_regular_comp hk hf) b measurable_snd.fst

private lemma ag_height_piece_nonneg (b t : ℝ) (ρ : Measure (Z 4 2))
    (ν : Kernel (Mat 4 2) (E 2)) (q : E 3 × (ℝ × Mat 3 2)) :
    0 ≤ agHeightPiece b t ρ ν q :=
  integral_nonneg fun _ => sq_nonneg _

private lemma ag_height_piece_meas {b t M : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (ν : Kernel (Mat 4 2) (E 2))
    (hm : ∀ A, ν A univ ≤ ENNReal.ofReal M) :
    Measurable (agHeightPiece b t ρ ν) := by
  have hreg := ag_height_line_regular ν hm b
  let F := fun q : (E 3 × (ℝ × Mat 3 2)) × E 2 =>
    agDensity b t ((agSlice q.1.1 t q.1.2.1 ρ).map (PA q.1.2.2)) q.2
  have hF : Measurable F :=
    measurable_const.mul
      (ag_height_ball_meas ρ t ((1 + 2 * b) * t ^ (0.99999 : ℝ)))
  refine ag_real_expect_meas hreg (hF.pow_const (2 : ℕ))
    (fun _ => sq_nonneg _) ?_
  intro q
  letI : IsFiniteMeasure
      (agLine b q.2.1 (fun d => ν (agMatrix q.1 q.2.2 d))) :=
    ⟨lt_of_le_of_lt (hreg.2.1 q) hreg.1⟩
  letI : IsFiniteMeasure (agSlice q.1 t q.2.1 ρ) := by
    unfold agSlice
    infer_instance
  exact ag_density_sq_integrable ht
    ((agSlice q.1 t q.2.1 ρ).map (PA q.2.2))
    (agLine b q.2.1 (fun d => ν (agMatrix q.1 q.2.2 d)))

private lemma ag_shear_identity (a : E 3) (B : Mat 3 2) (d : E 2)
    (x : Z 4 2) (u : ℝ) (y : E 2) :
    PA (agMatrix a B d) x - y =
      (PA B (agDrop x) - (y + u • d)) +
        (u - agHeightCoord a x) • d := by
  have he : Matrix.toEuclideanLin (agMatrix a B d) x.1 =
      Matrix.toEuclideanLin B (tailE x.1) + agHeightCoord a x • d := by
    ext i
    change (∑ j : Fin 4, agMatrix a B d i j * x.1 j) =
      (∑ j : Fin 3, B i j * tailE x.1 j) + agHeightCoord a x * d i
    simp [agMatrix, agHeightCoord, tailE, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_succ] <;> ring
  unfold PA agDrop
  rw [he, sub_smul]
  dsimp only
  abel

private lemma ag_window_disk_le {b t : ℝ} (hb : 0 < b)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (a : E 3) (u : ℝ) (B : Mat 3 2) (d y : E 2) (hd : ‖d‖ ≤ 2 * b) :
    agDensity b t ((agSlice a t u ρ).map (PA B)) (y + u • d) ≤
      t ^ (-(2 : ℝ)) *
        (ρ (agWindowDisk b t a u (agMatrix a B d) y)).toReal := by
  let r := (1 + 2 * b) * t ^ (0.99999 : ℝ)
  have hPA : Continuous (PA B) :=
    ag_pa_cont.comp (continuous_const.prodMk continuous_id)
  have hV := (isCompact_closedBall (y + u • d) r).measurableSet
  unfold agDensity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  unfold agSlice
  rw [Measure.map_apply hPA.measurable hV,
    Measure.map_apply ag_drop_cont.measurable (hPA.measurable hV),
    Measure.restrict_apply (ag_drop_cont.measurable (hPA.measurable hV))]
  refine measure_mono ?_
  rintro x ⟨hx, hw⟩
  change |agHeightCoord a x - u| ≤ t ^ (1.0015 : ℝ) at hw
  have hx' : ‖PA B (agDrop x) - (y + u • d)‖ ≤ r := by
    rw [← dist_eq_norm]
    exact hx
  have hl : |u - agHeightCoord a x| ≤ t ^ (0.99999 : ℝ) := by
    rw [abs_sub_comm]
    exact hw.trans (ag_pow_le ht ht1 (by norm_num))
  refine ⟨hw, ?_⟩
  rw [ag_shear_identity]
  calc
    _ ≤ ‖PA B (agDrop x) - (y + u • d)‖ +
        ‖(u - agHeightCoord a x) • d‖ := norm_add_le _ _
    _ ≤ r + t ^ (0.99999 : ℝ) * (2 * b) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hx' (mul_le_mul hl hd (norm_nonneg _) (by positivity))
    _ = _ := by unfold r; ring

private lemma ag_height_piece_le {b t M : ℝ} (hb : 0 < b)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (ν : Kernel (Mat 4 2) (E 2))
    (hm : ∀ A, ν A univ ≤ ENNReal.ofReal M)
    (a : E 3) (p : ℝ × Mat 3 2) :
    ENNReal.ofReal (agHeightPiece b t ρ ν (a, p)) ≤
      agWindowMoment b t ρ ν a p := by
  let α := (agSlice a t p.1 ρ).map (PA p.2)
  let κ := fun d => ν (agMatrix a p.2 d)
  have hk : agRegular κ (ENNReal.ofReal M) := by
    refine ⟨ENNReal.ofReal_lt_top, fun d => hm (agMatrix a p.2 d), ?_⟩
    intro s hs
    exact (ν.measurable_coe hs).comp
      ((ag_matrix_cont a).measurable.comp (measurable_const.prodMk measurable_id))
  letI : IsFiniteMeasure α := by
    unfold α agSlice
    infer_instance
  have hreg := ag_height_line_regular ν hm b
  letI : IsFiniteMeasure (agLine b p.1 κ) :=
    ⟨lt_of_le_of_lt (hreg.2.1 (a, p)) hreg.1⟩
  have hD : Measurable (agDensity b t α) :=
    measurable_const.mul (ag_ball_meas α ((1 + 2 * b) * t ^ (0.99999 : ℝ)))
  have hi := ag_density_sq_integrable (b := b) ht α (agLine b p.1 κ)
  change ENNReal.ofReal
    (∫ v, agDensity b t α v ^ 2 ∂agLine b p.1 κ) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ag_line_lintegral hk b p.1 (hD.pow_const (2 : ℕ)).ennreal_ofReal]
  unfold agWindowMoment
  refine lintegral_mono_ae ?_
  have hd : ∀ᵐ d ∂agSlopes b, d ∈ Metric.closedBall (0 : E 2) (2 * b) :=
    ae_restrict_mem (isCompact_closedBall (0 : E 2) (2 * b)).measurableSet
  filter_upwards [hd] with d hd
  rw [Metric.mem_closedBall, dist_zero_right] at hd
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  exact pow_le_pow_left₀ (ag_density_nonneg ht α _)
    (ag_window_disk_le hb ht ht1 ρ a p.1 p.2 d y hd) 2

private lemma ag_pa_four_cont :
    Continuous (fun p : Mat 4 2 × Z 4 2 => PA p.1 p.2) := by
  change Continuous (fun p : (Fin 2 → Fin 4 → ℝ) × Z 4 2 =>
    p.2.2 - (WithLp.toLp 2 (fun i : Fin 2 =>
      ∑ j : Fin 4, p.1 i j * p.2.1 j) : E 2))
  refine continuous_snd.snd.sub ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fun_prop

private lemma ag_win_fn_meas (b t : ℝ) (ρ : Measure (Z 4 2))
    [IsFiniteMeasure ρ] : Measurable (agWinFn b t ρ) := by
  let X := ((E 3 × ℝ) × Mat 4 2) × E 2
  let W := fun p : X => agWindowDisk b t p.1.1.1 p.1.1.2 p.1.2 p.2
  let V := {q : X × Z 4 2 | q.2 ∈ W q.1}
  have hV : MeasurableSet V := by
    have hh : Measurable (fun q : X × Z 4 2 =>
        agHeightCoord q.1.1.1.1 q.2) :=
      ag_height_joint_cont.measurable.comp
        (measurable_fst.fst.fst.fst.prodMk measurable_snd)
    have hp : Measurable (fun q : X × Z 4 2 => PA q.1.1.2 q.2) :=
      ag_pa_four_cont.measurable.comp
        (measurable_fst.fst.snd.prodMk measurable_snd)
    have h₁ : MeasurableSet {q : X × Z 4 2 |
        |agHeightCoord q.1.1.1.1 q.2 - q.1.1.1.2| ≤ t ^ (1.0015 : ℝ)} :=
      measurableSet_le (hh.sub measurable_fst.fst.fst.snd).abs measurable_const
    have h₂ : MeasurableSet {q : X × Z 4 2 |
        ‖PA q.1.1.2 q.2 - q.1.2‖ ≤ (1 + 4 * b) * t ^ (0.99999 : ℝ)} :=
      measurableSet_le (hp.sub measurable_fst.snd).norm measurable_const
    exact h₁.inter h₂
  let F := V.indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hV
  have hW (p : X) : MeasurableSet (W p) :=
    (measurable_const.prodMk measurable_id :
      Measurable (fun x : Z 4 2 => (p, x))) hV
  have he : (fun p : X => ρ (W p)) =
      (fun p => ∫⁻ x, F (p, x) ∂ρ) := by
    funext p
    change ρ (W p) =
      ∫⁻ x, (W p).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ρ
    rw [lintegral_indicator (hW p), lintegral_const,
      Measure.restrict_apply_univ, one_mul]
  have hm : Measurable (fun p : X => ρ (W p)) := by
    rw [he]
    exact hF.lintegral_prod_right'
  exact ((measurable_const.mul hm.ennreal_toReal).pow_const
    (2 : ℕ)).ennreal_ofReal

private lemma ag_window_transfer {R b t M : ℝ}
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (ν : Kernel (Mat 4 2) (E 2))
    (hm : ∀ A, ν A univ ≤ ENNReal.ofReal M) :
    (∫⁻ a in Metric.ball (0 : E 3) 1,
      ∫⁻ p, agWindowMoment b t ρ ν a p ∂agParam R b) ≤
      ∫⁻ A : Mat 4 2, ∫⁻ y,
        ∫⁻ q, agWinFn b t ρ ((q, A), y) ∂agHeightLaw ∂ν A ∂volume := by
  letI : SFinite agHeightLaw := by
    unfold agHeightLaw
    infer_instance
  letI := ag_slopes_finite b
  let F := fun (q : E 3 × ℝ) (A : Mat 4 2) =>
    ∫⁻ y, agWinFn b t ρ ((q, A), y) ∂ν A
  have hk : agRegular (fun A => ν A) (ENNReal.ofReal M) :=
    ⟨ENNReal.ofReal_lt_top, hm, fun _ hs => ν.measurable_coe hs⟩
  have hF : Measurable (Function.uncurry F) :=
    ag_expect_meas (ag_regular_comp hk measurable_snd)
      (ag_win_fn_meas b t ρ)
  have hG : Measurable (fun q => ∫⁻ A : Mat 4 2, F q A) :=
    hF.lintegral_prod_right'
  have hsec (a : E 3) (u : ℝ) :
      Measurable (F (a, u)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hwm (a : E 3) : Measurable (agWindowMoment b t ρ ν a) := by
    have hmat : Measurable (fun p : (ℝ × Mat 3 2) × E 2 =>
        agMatrix a p.1.2 p.2) :=
      (ag_matrix_cont a).measurable.comp
        (measurable_fst.snd.prodMk measurable_snd)
    have h : Measurable (fun p : (ℝ × Mat 3 2) × E 2 =>
        F (a, p.1.1) (agMatrix a p.1.2 p.2)) :=
      hF.comp ((measurable_const.prodMk measurable_fst.fst).prodMk hmat)
    exact h.lintegral_prod_right'
  calc
    _ ≤ ∫⁻ q, ∫⁻ A : Mat 4 2, F q A ∂volume ∂agHeightLaw := by
      unfold agHeightLaw
      rw [lintegral_prod _ hG.aemeasurable]
      refine lintegral_mono fun a => ?_
      unfold agParam
      rw [lintegral_prod _ (hwm a).aemeasurable]
      refine lintegral_mono' Measure.restrict_le_self fun u => ?_
      rw [← ag_shear_full a (hsec a u)]
      refine lintegral_mono' Measure.restrict_le_self fun B => ?_
      exact lintegral_mono' Measure.restrict_le_self fun _ => le_rfl
    _ = ∫⁻ A : Mat 4 2, ∫⁻ q, F q A ∂agHeightLaw ∂volume :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      refine lintegral_congr fun A => ?_
      letI : IsFiniteMeasure (ν A) :=
        ⟨lt_of_le_of_lt (hm A) ENNReal.ofReal_lt_top⟩
      have h : Measurable (Function.uncurry (fun (q : E 3 × ℝ) (y : E 2) =>
          agWinFn b t ρ ((q, A), y))) :=
        (ag_win_fn_meas b t ρ).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      exact lintegral_lintegral_swap h.aemeasurable

private def agStrip (l c : ℝ) (z : E 3) : Set (E 3) :=
  Metric.ball (0 : E 3) 1 ∩ {a | |c + inner ℝ a z| ≤ 2 * l}

private lemma ag_strip_meas (l c : ℝ) (z : E 3) :
    MeasurableSet (agStrip l c z) := by
  have hc : Continuous (fun a : E 3 => |c + inner ℝ a z|) := by
    fun_prop
  exact Metric.isOpen_ball.measurableSet.inter
    (measurableSet_le hc.measurable measurable_const)

private def agStripVol : ℝ :=
  ((volume : Measure (E 3)) (Metric.closedBall (0 : E 3) 2)).toReal

private lemma ag_strip_vol_nonneg : 0 ≤ agStripVol :=
  ENNReal.toReal_nonneg

private lemma ag_strip_subset (l c : ℝ) (z : E 3) :
    agStrip l c z ⊆ Metric.closedBall (0 : E 3) 2 := by
  intro a ha
  have h := ha.1
  rw [Metric.mem_ball, dist_zero_right] at h
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

private lemma ag_strip_width {l : ℝ} (hl : 0 < l) (c : ℝ)
    (z : E 3) (hz : 0 < ‖z‖) :
    volume (agStrip l c z) ≤
      ENNReal.ofReal (4 * l / ‖z‖) *
        volume (Metric.closedBall (0 : E 3) 2) := by
  let w := ‖z‖⁻¹ • z
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz),
      inv_mul_cancel₀ hz.ne']
  have hwz : inner ℝ w z = ‖z‖ := by
    unfold w
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  let S := agStrip l c z
  let V := Metric.closedBall (0 : E 3) 2
  have hS : MeasurableSet S := ag_strip_meas l c z
  have hV : MeasurableSet V := (isCompact_closedBall (0 : E 3) 2).measurableSet
  let g := S.indicator (fun _ => (1 : ℝ≥0∞))
  let F := fun (s : ℝ) (a : E 3) => g (a + s • w)
  have hg : Measurable g := measurable_const.indicator hS
  have hF : Measurable (Function.uncurry F) := by
    have h : Continuous (fun p : ℝ × E 3 => p.2 + p.1 • w) := by fun_prop
    exact hg.comp h.measurable
  have htr (s : ℝ) : (∫⁻ a : E 3, F s a) = volume S := by
    change (∫⁻ a : E 3, g (a + s • w)) = volume S
    rw [lintegral_add_right_eq_self]
    unfold g
    rw [lintegral_indicator hS, lintegral_const,
      Measure.restrict_apply_univ, one_mul]
  have hsec (a : E 3) :
      (∫⁻ s in Icc (0 : ℝ) 1, F s a) ≤
        V.indicator (fun _ => ENNReal.ofReal (4 * l / ‖z‖)) a := by
    by_cases ha : a ∈ V
    · rw [Set.indicator_of_mem ha]
      let J := Icc ((-2 * l - (c + inner ℝ a z)) / ‖z‖)
        ((2 * l - (c + inner ℝ a z)) / ‖z‖)
      calc
        _ ≤ ∫⁻ s : ℝ, J.indicator (fun _ => (1 : ℝ≥0∞)) s := by
          refine lintegral_mono' Measure.restrict_le_self fun s => ?_
          change S.indicator (fun _ => (1 : ℝ≥0∞)) (a + s • w) ≤ _
          by_cases h : a + s • w ∈ S
          · have h' : |c + inner ℝ (a + s • w) z| ≤ 2 * l := h.2
            rw [inner_add_left, real_inner_smul_left, hwz] at h'
            obtain ⟨h₁, h₂⟩ := abs_le.mp h'
            have hs : s ∈ J :=
              ⟨(div_le_iff₀ hz).mpr (by linarith),
                (le_div_iff₀ hz).mpr (by linarith)⟩
            rw [Set.indicator_of_mem h, Set.indicator_of_mem hs]
          · rw [Set.indicator_of_notMem h]
            exact bot_le
        _ = _ := by
          unfold J
          rw [lintegral_indicator measurableSet_Icc, lintegral_const,
            Measure.restrict_apply_univ, one_mul, Real.volume_Icc]
          congr 1
          ring
    · rw [Set.indicator_of_notMem ha]
      refine le_trans (b := ∫⁻ _s in Icc (0 : ℝ) 1, (0 : ℝ≥0∞)) ?_ (by simp)
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hout : a + s • w ∉ S := by
        intro h
        have h₁ := h.1
        rw [Metric.mem_ball, dist_zero_right] at h₁
        apply ha
        unfold V
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖a‖ = ‖a + s • w - s • w‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖a + s • w‖ + ‖s • w‖ := norm_sub_le _ _
          _ ≤ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hw]
            linarith [hs.2]
      change S.indicator (fun _ => (1 : ℝ≥0∞)) (a + s • w) ≤ 0
      rw [Set.indicator_of_notMem hout]
  calc
    volume S = ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ a : E 3, F s a := by
      simp_rw [htr]
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      simp
    _ = ∫⁻ a : E 3, ∫⁻ s in Icc (0 : ℝ) 1, F s a :=
      lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ a : E 3,
        V.indicator (fun _ => ENNReal.ofReal (4 * l / ‖z‖)) a :=
      lintegral_mono hsec
    _ = _ := by
      rw [lintegral_indicator hV, lintegral_const, Measure.restrict_apply_univ]

private lemma ag_strip_mass {l : ℝ} (hl : 0 < l) (x y : Z 4 2) :
    volume (agStrip l (x.1 0 - y.1 0) (tailE x.1 - tailE y.1)) ≤
      ENNReal.ofReal (11 * l * agStripVol / (l + ‖x.1 - y.1‖)) := by
  let c := x.1 0 - y.1 0
  let z := tailE x.1 - tailE y.1
  let S := agStrip l c z
  have hV := ag_strip_vol_nonneg
  have hVfin : volume (Metric.closedBall (0 : E 3) 2) < ⊤ :=
    (isCompact_closedBall (0 : E 3) 2).measure_lt_top
  have hsub : volume S ≤ volume (Metric.closedBall (0 : E 3) 2) :=
    measure_mono (ag_strip_subset l c z)
  have hfin : volume S ≠ ⊤ := (lt_of_le_of_lt hsub hVfin).ne
  have hm : (volume S).toReal ≤ agStripVol :=
    ENNReal.toReal_mono hVfin.ne hsub
  have hm0 : 0 ≤ (volume S).toReal := ENNReal.toReal_nonneg
  have hwidth : ‖z‖ * (volume S).toReal ≤ 4 * l * agStripVol := by
    by_cases hz : 0 < ‖z‖
    · have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin.ne)
        (ag_strip_width hl c z hz)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
      calc
        _ ≤ ‖z‖ * (4 * l / ‖z‖ * agStripVol) :=
          mul_le_mul_of_nonneg_left h hz.le
        _ = _ := by field_simp
    · have hz' : ‖z‖ = 0 := le_antisymm (le_of_not_gt hz) (norm_nonneg _)
      rw [hz', zero_mul]
      positivity
  change volume S ≤ _
  rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
  · rw [hS, measure_empty]
    exact bot_le
  have ha' := ha.1
  rw [Metric.mem_ball, dist_zero_right] at ha'
  have hh : |c + inner ℝ a z| ≤ 2 * l := ha.2
  have hi : |inner ℝ a z| ≤ ‖z‖ := by
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right ha'.le (norm_nonneg _)).trans
        (by rw [one_mul]))
  have hc : |c| ≤ 2 * l + ‖z‖ := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hh
    obtain ⟨h₃, h₄⟩ := abs_le.mp hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : ‖x.1 - y.1‖ ^ 2 = |c| ^ 2 + ‖z‖ ^ 2 := by
    unfold c z
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
      EuclideanSpace.norm_sq_eq]
    simp [tailE, Real.norm_eq_abs]
  have hd : ‖x.1 - y.1‖ ≤ 2 * l + 2 * ‖z‖ := by
    have h : ‖x.1 - y.1‖ ≤ |c| + ‖z‖ := by
      nlinarith only [he, norm_nonneg (x.1 - y.1), abs_nonneg c,
        norm_nonneg z, mul_nonneg (abs_nonneg c) (norm_nonneg z)]
    linarith
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (by positivity : 0 < l + ‖x.1 - y.1‖)).mpr
  nlinarith only [hwidth, mul_le_mul_of_nonneg_right hd hm0,
    mul_le_mul_of_nonneg_left hm hl.le]

private def agPairWin (t : ℝ) (w : Z 4 2 × Z 4 2) : Set (E 3 × ℝ) :=
  {q | |agHeightCoord q.1 w.1 - q.2| ≤ t ^ (1.0015 : ℝ) ∧
       |agHeightCoord q.1 w.2 - q.2| ≤ t ^ (1.0015 : ℝ)}

private lemma ag_pair_win_meas (t : ℝ) (w : Z 4 2 × Z 4 2) :
    MeasurableSet (agPairWin t w) := by
  have h (x : Z 4 2) :
      MeasurableSet {q : E 3 × ℝ |
        |agHeightCoord q.1 x - q.2| ≤ t ^ (1.0015 : ℝ)} :=
    measurableSet_le
      ((ag_height_joint_cont.measurable.comp
        (measurable_fst.prodMk measurable_const)).sub measurable_snd).abs
      measurable_const
  exact (h w.1).inter (h w.2)

private lemma ag_pair_overlap {t : ℝ} (ht : 0 < t) (w : Z 4 2 × Z 4 2) :
    agHeightLaw (agPairWin t w) ≤
      ENNReal.ofReal (22 * agStripVol * t ^ (2.003 : ℝ)) *
        ENNReal.ofReal ((t ^ (1.0015 : ℝ) + ‖w.1.1 - w.2.1‖)⁻¹) := by
  let l := t ^ (1.0015 : ℝ)
  have hl : 0 < l := by unfold l; positivity
  let S := agStrip l (w.1.1 0 - w.2.1 0) (tailE w.1.1 - tailE w.2.1)
  have hS : MeasurableSet S := ag_strip_meas _ _ _
  let F := (agPairWin t w).indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F :=
    measurable_const.indicator (ag_pair_win_meas t w)
  have hsec (a : E 3) (ha : a ∈ Metric.ball (0 : E 3) 1) :
      (∫⁻ u : ℝ, F (a, u)) ≤
        S.indicator (fun _ => ENNReal.ofReal (2 * l)) a := by
    by_cases h : a ∈ S
    · rw [Set.indicator_of_mem h]
      let J := Icc (agHeightCoord a w.1 - l) (agHeightCoord a w.1 + l)
      calc
        _ ≤ ∫⁻ u : ℝ, J.indicator (fun _ => (1 : ℝ≥0∞)) u := by
          refine lintegral_mono fun u => ?_
          by_cases hu : (a, u) ∈ agPairWin t w
          · have hh : |agHeightCoord a w.1 - u| ≤ l := hu.1
            obtain ⟨h₁, h₂⟩ := abs_le.mp hh
            have hj : u ∈ J := ⟨by linarith, by linarith⟩
            unfold F
            rw [Set.indicator_of_mem hu, Set.indicator_of_mem hj]
          · unfold F
            rw [Set.indicator_of_notMem hu]
            exact bot_le
        _ = _ := by
          unfold J
          rw [lintegral_indicator measurableSet_Icc, lintegral_const,
            Measure.restrict_apply_univ, one_mul, Real.volume_Icc]
          congr 1
          ring
    · rw [Set.indicator_of_notMem h]
      have he (u : ℝ) : F (a, u) = 0 := by
        apply Set.indicator_of_notMem
        intro hu
        have h₁ : |agHeightCoord a w.1 - u| ≤ l := hu.1
        have h₂ : |agHeightCoord a w.2 - u| ≤ l := hu.2
        apply h
        refine ⟨ha, ?_⟩
        change |w.1.1 0 - w.2.1 0 +
          inner ℝ a (tailE w.1.1 - tailE w.2.1)| ≤ 2 * l
        rw [inner_sub_right]
        unfold agHeightCoord at h₁ h₂
        obtain ⟨h₃, h₄⟩ := abs_le.mp h₁
        obtain ⟨h₅, h₆⟩ := abs_le.mp h₂
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      simp_rw [he]
      simp
  have hV := ag_strip_vol_nonneg
  calc
    _ = ∫⁻ q, F q ∂agHeightLaw := by
      unfold F
      rw [lintegral_indicator (ag_pair_win_meas t w), lintegral_const,
        Measure.restrict_apply_univ, one_mul]
    _ ≤ ∫⁻ a in Metric.ball (0 : E 3) 1,
        S.indicator (fun _ => ENNReal.ofReal (2 * l)) a := by
      unfold agHeightLaw
      rw [lintegral_prod _ hF.aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with a ha
      exact hsec a ha
    _ ≤ ∫⁻ a : E 3, S.indicator (fun _ => ENNReal.ofReal (2 * l)) a :=
      lintegral_mono' Measure.restrict_le_self fun _ => le_rfl
    _ = ENNReal.ofReal (2 * l) * volume S := by
      rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (2 * l) *
        ENNReal.ofReal (11 * l * agStripVol / (l + ‖w.1.1 - w.2.1‖)) :=
      mul_le_mul_of_nonneg_left (ag_strip_mass hl w.1 w.2) bot_le
    _ = _ := by
      have hp : t ^ (2.003 : ℝ) = l * l := by
        unfold l
        rw [← Real.rpow_add ht]
        norm_num
      rw [hp, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * l),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 22 * agStripVol * (l * l))]
      change ENNReal.ofReal _ =
        ENNReal.ofReal (22 * agStripVol * (l * l) * (l + ‖w.1.1 - w.2.1‖)⁻¹)
      congr 1
      rw [div_eq_mul_inv]
      ring

private lemma ag_pair_window_integral {t : ℝ} (ht : 0 < t)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] :
    (∫⁻ q, ENNReal.ofReal ((t ^ (-(2 : ℝ)) *
        (μ {x | |agHeightCoord q.1 x - q.2| ≤ t ^ (1.0015 : ℝ)}).toReal) ^ 2)
        ∂agHeightLaw) ≤
      ENNReal.ofReal (22 * agStripVol * t ^ (2.003 : ℝ)) *
        agHeightEnergy t μ := by
  letI : SFinite agHeightLaw := by
    unfold agHeightLaw
    infer_instance
  let W := fun q : E 3 × ℝ =>
    {x : Z 4 2 | |agHeightCoord q.1 x - q.2| ≤ t ^ (1.0015 : ℝ)}
  let F := fun (q : E 3 × ℝ) (w : Z 4 2 × Z 4 2) =>
    (agPairWin t w).indicator (fun _ => (1 : ℝ≥0∞)) q
  have hF : Measurable (Function.uncurry F) := by
    have h₁ : MeasurableSet {p : (E 3 × ℝ) × (Z 4 2 × Z 4 2) |
        |agHeightCoord p.1.1 p.2.1 - p.1.2| ≤ t ^ (1.0015 : ℝ)} :=
      measurableSet_le
        ((ag_height_joint_cont.measurable.comp
          (measurable_fst.fst.prodMk measurable_snd.fst)).sub
            measurable_fst.snd).abs measurable_const
    have h₂ : MeasurableSet {p : (E 3 × ℝ) × (Z 4 2 × Z 4 2) |
        |agHeightCoord p.1.1 p.2.2 - p.1.2| ≤ t ^ (1.0015 : ℝ)} :=
      measurableSet_le
        ((ag_height_joint_cont.measurable.comp
          (measurable_fst.fst.prodMk measurable_snd.snd)).sub
            measurable_fst.snd).abs measurable_const
    exact measurable_const.indicator (h₁.inter h₂)
  have he (q : E 3 × ℝ) :
      ENNReal.ofReal ((t ^ (-(2 : ℝ)) * (μ (W q)).toReal) ^ 2) =
        ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
          ∫⁻ w, F q w ∂(μ.prod μ) := by
    have hW : MeasurableSet (W q) := ag_window_meas q.1 t q.2
    have hi : (∫⁻ w, F q w ∂(μ.prod μ)) = μ (W q) * μ (W q) := by
      change (∫⁻ w, (W q ×ˢ W q).indicator (fun _ => (1 : ℝ≥0∞)) w
        ∂(μ.prod μ)) = _
      rw [lintegral_indicator (hW.prod hW), lintegral_const,
        Measure.restrict_apply_univ, one_mul, Measure.prod_prod]
    rw [hi, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), sq (μ (W q)).toReal,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ (W q))]
  have hp (w : Z 4 2 × Z 4 2) :
      (∫⁻ q, F q w ∂agHeightLaw) ≤
        ENNReal.ofReal (22 * agStripVol * t ^ (2.003 : ℝ)) *
          ENNReal.ofReal ((t ^ (1.0015 : ℝ) + ‖w.1.1 - w.2.1‖)⁻¹) := by
    unfold F
    rw [lintegral_indicator (ag_pair_win_meas t w), lintegral_const,
      Measure.restrict_apply_univ, one_mul]
    exact ag_pair_overlap ht w
  let A := ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2)
  let B := ENNReal.ofReal (22 * agStripVol * t ^ (2.003 : ℝ))
  let g := fun w : Z 4 2 × Z 4 2 =>
    ENNReal.ofReal ((t ^ (1.0015 : ℝ) + ‖w.1.1 - w.2.1‖)⁻¹)
  calc
    _ = ∫⁻ q, A * (∫⁻ w, F q w ∂(μ.prod μ)) ∂agHeightLaw :=
      lintegral_congr he
    _ = A * ∫⁻ w, ∫⁻ q, F q w ∂agHeightLaw ∂(μ.prod μ) := by
      rw [lintegral_const_mul' _ _ (show A ≠ ⊤ from ENNReal.ofReal_ne_top),
        lintegral_lintegral_swap hF.aemeasurable]
    _ ≤ A * ∫⁻ w, B * g w ∂(μ.prod μ) :=
      mul_le_mul_of_nonneg_left (lintegral_mono hp) bot_le
    _ = _ := by
      rw [lintegral_const_mul' _ _ (show B ≠ ⊤ from ENNReal.ofReal_ne_top)]
      change A * (B * ∫⁻ w, g w ∂(μ.prod μ)) =
        B * (A * ∫⁻ w, g w ∂(μ.prod μ))
      rw [mul_left_comm]

private lemma ag_win_fn_bound {b t : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] (A : Mat 4 2) (y : E 2) :
    (∫⁻ q, agWinFn b t ρ ((q, A), y) ∂agHeightLaw) ≤
      ENNReal.ofReal (22 * agStripVol * t ^ (2.003 : ℝ)) *
        agHeightEnergy t (ρ.restrict (agProjectedDisk b t A y)) := by
  refine le_trans ?_ (ag_pair_window_integral ht
    (ρ.restrict (agProjectedDisk b t A y)))
  apply le_of_eq
  refine lintegral_congr fun q => ?_
  rw [Measure.restrict_apply (ag_window_meas q.1 t q.2)]
  rfl

private lemma ag_meas_snd_section {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X × Y → Z} (hf : Measurable f) (x : X) :
    Measurable (fun y => f (x, y)) :=
  hf.comp (measurable_const.prodMk measurable_id)

private lemma ag_matrix_norm_le {b : ℝ} (hb : 0 < b) {A : Mat 4 2}
    (hA : A ∈ box 4 2 b) (v : E 4) :
    ‖Matrix.toEuclideanLin A v‖ ≤ 6 * b * ‖v‖ := by
  have hcoord (i : Fin 2) : |(Matrix.toEuclideanLin A v) i| ≤ 4 * b * ‖v‖ := by
    change |∑ j : Fin 4, A i j * v j| ≤ 4 * b * ‖v‖
    calc
      |∑ j : Fin 4, A i j * v j| ≤ ∑ j : Fin 4, |A i j * v j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 4, |A i j| * |v j| := by simp_rw [abs_mul]
      _ ≤ ∑ _j : Fin 4, b * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul (hA i j)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
          (abs_nonneg _) hb.le
      _ = 4 * b * ‖v‖ := by simp [mul_assoc]
  have hsq : ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ (6 * b * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin 2, ‖(Matrix.toEuclideanLin A v) i‖ ^ 2
          ≤ ∑ _i : Fin 2, (4 * b * ‖v‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = 32 * (b * ‖v‖) ^ 2 := by simp; ring
      _ ≤ (6 * b * ‖v‖) ^ 2 := by nlinarith [sq_nonneg (b * ‖v‖)]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A v),
    mul_nonneg hb.le (norm_nonneg v)]

private lemma ag_proj_dist_le {b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T)
    {A : Mat 4 2} (hA : A ∈ box 4 2 b) {y : E 2} {x x' : Z 4 2}
    (hx : ‖PA A x - y‖ ≤ T) (hx' : ‖PA A x' - y‖ ≤ T) :
    ‖x - x'‖ ≤ 2 * T + (1 + 6 * b) * ‖x.1 - x'.1‖ := by
  have hpa : ‖PA A x - PA A x'‖ ≤ 2 * T := by
    calc
      ‖PA A x - PA A x'‖ = ‖(PA A x - y) - (PA A x' - y)‖ := by
        congr 1; abel
      _ ≤ ‖PA A x - y‖ + ‖PA A x' - y‖ := norm_sub_le _ _
      _ ≤ 2 * T := by linarith
  have hv : x.2 - x'.2 = (PA A x - PA A x') +
      Matrix.toEuclideanLin A (x.1 - x'.1) := by
    unfold PA
    rw [map_sub]
    abel
  have h2 : ‖x.2 - x'.2‖ ≤ 2 * T + (1 + 6 * b) * ‖x.1 - x'.1‖ := by
    rw [hv]
    calc
      ‖(PA A x - PA A x') + Matrix.toEuclideanLin A (x.1 - x'.1)‖
          ≤ ‖PA A x - PA A x'‖ + ‖Matrix.toEuclideanLin A (x.1 - x'.1)‖ :=
        norm_add_le _ _
      _ ≤ 2 * T + 6 * b * ‖x.1 - x'.1‖ :=
        add_le_add hpa (ag_matrix_norm_le hb hA (x.1 - x'.1))
      _ ≤ 2 * T + (1 + 6 * b) * ‖x.1 - x'.1‖ := by
        nlinarith [norm_nonneg (x.1 - x'.1)]
  have h1 : ‖x.1 - x'.1‖ ≤ 2 * T + (1 + 6 * b) * ‖x.1 - x'.1‖ := by
    nlinarith [norm_nonneg (x.1 - x'.1), hb]
  rw [Prod.norm_def]
  exact max_le h1 h2

private lemma ag_inv_kernel_bound {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hT4 : 4 * ((1 + 4 * b) * t ^ (0.99999 : ℝ)) ≤ 1)
    {N : ℕ} (hN : (2 : ℝ)⁻¹ ^ N ≤ 4 * ((1 + 4 * b) * t ^ (0.99999 : ℝ)))
    {A : Mat 4 2} (hA : A ∈ box 4 2 b) {y : E 2} {x x' : Z 4 2}
    (hx : x ∈ agProjectedDisk b t A y) (hx' : x' ∈ agProjectedDisk b t A y) :
    ENNReal.ofReal ((t ^ (1.0015 : ℝ) + ‖x.1 - x'.1‖)⁻¹) ≤
      ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
        ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤
          4 * ((1 + 4 * b) * t ^ (0.99999 : ℝ))}).indicator
          (fun _ => (1 : ℝ≥0∞)) (x, x') +
      ENNReal.ofReal (2 * (1 + 6 * b)) *
        ((∑ k ∈ (Finset.range N).filter
            (fun k => (1 + 4 * b) * t ^ (0.99999 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k),
            ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
              ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}).indicator
                (fun _ => (1 : ℝ≥0∞)) (x, x')) +
          (1 : ℝ≥0∞)) := by
  let T := (1 + 4 * b) * t ^ (0.99999 : ℝ)
  let l := t ^ (1.0015 : ℝ)
  have hT : 0 < T := by unfold T; positivity
  have hl : 0 < l := by unfold l; positivity
  by_cases hnear : ‖x - x'‖ ≤ 4 * T
  · refine le_trans ?_ le_self_add
    have hmem : (x, x') ∈ {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T} := hnear
    rw [Set.indicator_of_mem hmem, mul_one]
    exact ENNReal.ofReal_le_ofReal
      (inv_anti₀ hl (le_add_of_nonneg_right (norm_nonneg _)))
  · push_neg at hnear
    have hdist := ag_proj_dist_le hb hT.le hA hx hx'
    have hhoriz : ‖x - x'‖ ≤ 2 * (1 + 6 * b) * ‖x.1 - x'.1‖ := by linarith
    have hpos : 0 < ‖x - x'‖ := by linarith
    have hhpos : 0 < ‖x.1 - x'.1‖ := by nlinarith [hb]
    have hinv : (l + ‖x.1 - x'.1‖)⁻¹ ≤ 2 * (1 + 6 * b) * ‖x - x'‖⁻¹ := by
      calc
        (l + ‖x.1 - x'.1‖)⁻¹ ≤ ‖x.1 - x'.1‖⁻¹ :=
          inv_anti₀ hhpos (by linarith)
        _ ≤ 2 * (1 + 6 * b) * ‖x - x'‖⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_le_iff₀ hhpos]
          linarith
    refine le_trans (ENNReal.ofReal_le_ofReal hinv) ?_
    refine le_trans ?_ le_add_self
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (1 + 6 * b))]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    by_cases hbig : 1 < ‖x - x'‖
    · refine le_trans ?_ le_add_self
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hbig.le)
    · push_neg at hbig
      refine le_trans ?_ le_self_add
      have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < ‖x - x'‖ :=
        ⟨N, hN.trans_lt hnear⟩
      classical
      let m := Nat.find hex
      have hm_lt : (2 : ℝ)⁻¹ ^ m < ‖x - x'‖ := Nat.find_spec hex
      have hm_ne : m ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hm_lt
        linarith
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hk_le : ‖x - x'‖ ≤ (2 : ℝ)⁻¹ ^ k := by
        have hmin := Nat.find_min hex (show k < m by omega)
        exact le_of_not_gt hmin
      have hk_range : k < N := by
        have hm_le : m ≤ N := Nat.find_min' hex (hN.trans_lt hnear)
        omega
      have hk_T : T ≤ (2 : ℝ)⁻¹ ^ k := by linarith
      have hk_mem : k ∈ (Finset.range N).filter
          (fun k => T ≤ (2 : ℝ)⁻¹ ^ k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_range, hk_T⟩
      have hterm : ENNReal.ofReal (‖x - x'‖⁻¹) ≤
          ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
            ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}).indicator
              (fun _ => (1 : ℝ≥0∞)) (x, x') := by
        rw [Set.indicator_of_mem hk_le, mul_one]
        apply ENNReal.ofReal_le_ofReal
        rw [hk_eq, pow_succ] at hm_lt
        have hp : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
        calc
          ‖x - x'‖⁻¹ ≤ ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹)⁻¹ :=
            inv_anti₀ (by positivity) hm_lt.le
          _ = 2 / (2 : ℝ)⁻¹ ^ k := by field_simp
      exact hterm.trans (Finset.single_le_sum
        (f := fun k => ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
          ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}).indicator
            (fun _ => (1 : ℝ≥0∞)) (x, x'))
        (fun _ _ => bot_le) hk_mem)

private abbrev AgIdx := (Fin 4 → ℤ) × (Fin 2 → ℤ)

private def agGridBox (M : ℤ) : Finset AgIdx :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-M) M) ×ˢ
    (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-M) M)

private lemma ag_mem_gridBox {M : ℤ} {k : AgIdx} :
    k ∈ agGridBox M ↔
      (∀ j : Fin 4, -M ≤ k.1 j ∧ k.1 j ≤ M) ∧
      (∀ i : Fin 2, -M ≤ k.2 i ∧ k.2 i ≤ M) := by
  simp [agGridBox, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma ag_gridBox_one_card : (agGridBox 1).card = 729 := by
  unfold agGridBox
  rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp [Int.card_Icc]

private lemma ag_zero_mem_gridBox {M : ℤ} (hM : 0 ≤ M) :
    (0 : AgIdx) ∈ agGridBox M := by
  rw [ag_mem_gridBox]
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  exact ⟨fun _ => ⟨by omega, hM⟩, fun _ => ⟨by omega, hM⟩⟩

attribute [irreducible] agGridBox

private def agCube (r : ℝ) (k : AgIdx) : Set (Z 4 2) :=
  {x | (∀ j : Fin 4, (k.1 j : ℝ) * r ≤ x.1 j ∧
          x.1 j < ((k.1 j : ℝ) + 1) * r) ∧
       (∀ i : Fin 2, (k.2 i : ℝ) * r ≤ x.2 i ∧
          x.2 i < ((k.2 i : ℝ) + 1) * r)}

private def agCubeCenter (r : ℝ) (k : AgIdx) : Z 4 2 :=
  (WithLp.toLp 2 (fun j : Fin 4 => ((k.1 j : ℝ) + 1 / 2) * r),
   WithLp.toLp 2 (fun i : Fin 2 => ((k.2 i : ℝ) + 1 / 2) * r))

private def agCubeIdx (r : ℝ) (x : Z 4 2) : AgIdx :=
  (fun j => ⌊x.1 j / r⌋, fun i => ⌊x.2 i / r⌋)

private lemma ag_cube_meas (r : ℝ) (k : AgIdx) :
    MeasurableSet (agCube r k) := by
  have heq : agCube r k =
      (⋂ j : Fin 4, {x : Z 4 2 | (k.1 j : ℝ) * r ≤ x.1 j} ∩
        {x : Z 4 2 | x.1 j < ((k.1 j : ℝ) + 1) * r}) ∩
      (⋂ i : Fin 2, {x : Z 4 2 | (k.2 i : ℝ) * r ≤ x.2 i} ∩
        {x : Z 4 2 | x.2 i < ((k.2 i : ℝ) + 1) * r}) := by
    ext x
    simp [agCube]
  rw [heq]
  refine (MeasurableSet.iInter fun j => ?_).inter
    (MeasurableSet.iInter fun i => ?_)
  · have hm : Measurable (fun x : Z 4 2 => x.1 j) :=
      ((PiLp.continuous_apply 2 _ j).comp continuous_fst).measurable
    exact (measurableSet_le measurable_const hm).inter
      (measurableSet_lt hm measurable_const)
  · have hm : Measurable (fun x : Z 4 2 => x.2 i) :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd).measurable
    exact (measurableSet_le measurable_const hm).inter
      (measurableSet_lt hm measurable_const)

private lemma ag_mem_cube_iff {r : ℝ} (hr : 0 < r) (k : AgIdx) (x : Z 4 2) :
    x ∈ agCube r k ↔ k = agCubeIdx r x := by
  have h1 (m : ℤ) (a : ℝ) :
      ((m : ℝ) * r ≤ a ∧ a < ((m : ℝ) + 1) * r) ↔ m = ⌊a / r⌋ := by
    rw [eq_comm, Int.floor_eq_iff, le_div_iff₀ hr, div_lt_iff₀ hr]
  constructor
  · rintro ⟨hx1, hx2⟩
    ext j
    · exact (h1 (k.1 j) (x.1 j)).mp (hx1 j)
    · exact (h1 (k.2 j) (x.2 j)).mp (hx2 j)
  · intro hk
    subst hk
    exact ⟨fun j => (h1 _ _).mpr rfl, fun i => (h1 _ _).mpr rfl⟩

private lemma ag_cube_disjoint {r : ℝ} (hr : 0 < r) {k k' : AgIdx}
    (h : k ≠ k') : Disjoint (agCube r k) (agCube r k') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [ag_mem_cube_iff hr] at hx hx'
  exact h (hx.trans hx'.symm)

private lemma ag_cube_subset_ball {r : ℝ} (hr : 0 < r) (k : AgIdx) :
    agCube r k ⊆ Metric.closedBall (agCubeCenter r k) r := by
  rintro x ⟨hx1, hx2⟩
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff]
  constructor
  · change ‖x.1 - (agCubeCenter r k).1‖ ≤ r
    have hsq : ‖x.1 - (agCubeCenter r k).1‖ ^ 2 ≤ r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ j : Fin 4, ‖(x.1 - (agCubeCenter r k).1) j‖ ^ 2
            ≤ ∑ _j : Fin 4, (r / 2) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Real.norm_eq_abs]
          have hlo := (hx1 j).1
          have hhi := (hx1 j).2
          have habs : |x.1 j - ((k.1 j : ℝ) + 1 / 2) * r| ≤ r / 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = r ^ 2 := by simp; ring
    nlinarith [norm_nonneg (x.1 - (agCubeCenter r k).1), hr]
  · change ‖x.2 - (agCubeCenter r k).2‖ ≤ r
    have hsq : ‖x.2 - (agCubeCenter r k).2‖ ^ 2 ≤ r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin 2, ‖(x.2 - (agCubeCenter r k).2) i‖ ^ 2
            ≤ ∑ _i : Fin 2, (r / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          have hlo := (hx2 i).1
          have hhi := (hx2 i).2
          have habs : |x.2 i - ((k.2 i : ℝ) + 1 / 2) * r| ≤ r / 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = r ^ 2 / 2 := by simp; ring
        _ ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    nlinarith [norm_nonneg (x.2 - (agCubeCenter r k).2), hr]

private lemma ag_closedBall_subset_grid {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    Metric.closedBall (0 : Z 4 2) R ⊆
      ⋃ k ∈ agGridBox (⌈R / r⌉ + 1), agCube r k := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hx
  refine Set.mem_iUnion₂.mpr ⟨agCubeIdx r x, ?_, (ag_mem_cube_iff hr _ _).mpr rfl⟩
  have hcoord (a : ℝ) (ha : |a| ≤ R) :
      -(⌈R / r⌉ + 1) ≤ ⌊a / r⌋ ∧ ⌊a / r⌋ ≤ ⌈R / r⌉ + 1 := by
    have hdiv : |a / r| ≤ R / r := by
      rw [abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right ha hr.le
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdiv
    have hceil : R / r ≤ (⌈R / r⌉ : ℝ) := Int.le_ceil _
    constructor
    · have hlt : ((-(⌈R / r⌉ + 1) : ℤ) : ℝ) < (⌊a / r⌋ : ℝ) := by
        push_cast
        linarith [Int.sub_one_lt_floor (a / r)]
      exact (Int.cast_lt (R := ℝ)).mp hlt |>.le
    · have hle : (⌊a / r⌋ : ℝ) ≤ ((⌈R / r⌉ + 1 : ℤ) : ℝ) := by
        push_cast
        linarith [Int.floor_le (a / r)]
      exact (Int.cast_le (R := ℝ)).mp hle
  rw [ag_mem_gridBox]
  refine ⟨fun j => hcoord (x.1 j) ?_, fun i => hcoord (x.2 i) ?_⟩
  · have hj : |x.1 j| ≤ ‖x.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.1 j
    exact hj.trans hx.1
  · have hi : |x.2 i| ≤ ‖x.2‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.2 i
    exact hi.trans hx.2

private lemma ag_cube_neighbor {r : ℝ} (hr : 0 < r) {k k' : AgIdx}
    {x x' : Z 4 2} (hx : x ∈ agCube r k) (hx' : x' ∈ agCube r k')
    (hd : ‖x - x'‖ ≤ r) : k' - k ∈ agGridBox 1 := by
  rw [Prod.norm_def, max_le_iff] at hd
  have hdiff (m m' : ℤ) (a a' : ℝ)
      (ha : (m : ℝ) * r ≤ a ∧ a < ((m : ℝ) + 1) * r)
      (ha' : (m' : ℝ) * r ≤ a' ∧ a' < ((m' : ℝ) + 1) * r)
      (h : |a - a'| ≤ r) : -1 ≤ m' - m ∧ m' - m ≤ 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp h
    have hlt1 : ((m' - m : ℤ) : ℝ) * r < (2 : ℝ) * r := by
      push_cast; linarith
    have hlt2 : ((-2 : ℤ) : ℝ) * r < ((m' - m : ℤ) : ℝ) * r := by
      push_cast; linarith
    have hc1 : (m' - m : ℤ) < 2 := by
      have : ((m' - m : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
        simpa using lt_of_mul_lt_mul_right hlt1 hr.le
      exact (Int.cast_lt (R := ℝ)).mp this
    have hc2 : (-2 : ℤ) < m' - m := by
      have : ((-2 : ℤ) : ℝ) < ((m' - m : ℤ) : ℝ) :=
        lt_of_mul_lt_mul_right hlt2 hr.le
      exact (Int.cast_lt (R := ℝ)).mp this
    omega
  rw [ag_mem_gridBox]
  refine ⟨fun j => hdiff (k.1 j) (k'.1 j) (x.1 j) (x'.1 j) (hx.1 j) (hx'.1 j) ?_,
    fun i => hdiff (k.2 i) (k'.2 i) (x.2 i) (x'.2 i) (hx.2 i) (hx'.2 i) ?_⟩
  · have hj : |x.1 j - x'.1 j| ≤ ‖x.1 - x'.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x.1 - x'.1) j
    exact hj.trans hd.1
  · have hi : |x.2 i - x'.2 i| ≤ ‖x.2 - x'.2‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x.2 - x'.2) i
    exact hi.trans hd.2

private lemma ag_ennreal_two_mul_le_sq {a b : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    2 * (a * b) ≤ a * a + b * b := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a.toReal - b.toReal)])

private lemma ag_pair_near_le_sum_sq {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (hsupp : μ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) :
    (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} ≤
      ENNReal.ofReal (729 : ℝ) *
        ∑ k ∈ agGridBox (⌈R / r⌉ + 1), μ (agCube r k) * μ (agCube r k) := by
  classical
  let I := agGridBox (⌈R / r⌉ + 1)
  let Δ := agGridBox 1
  have hΔcard : (Δ.card : ℝ) = 729 := by
    unfold Δ; rw [ag_gridBox_one_card]; norm_num
  let B := Metric.closedBall (0 : Z 4 2) R
  have hprod_compl : (μ.prod μ) (B ×ˢ B)ᶜ = 0 := by
    have hsub : (B ×ˢ B)ᶜ ⊆ (Bᶜ ×ˢ univ) ∪ (univ ×ˢ Bᶜ) := by
      rintro ⟨x, y⟩ hxy
      by_cases hx : x ∈ B
      · right; exact ⟨trivial, fun hy => hxy ⟨hx, hy⟩⟩
      · left; exact ⟨hx, trivial⟩
    refine measure_mono_null hsub ?_
    refine le_antisymm ?_ bot_le
    refine (measure_union_le _ _).trans ?_
    rw [Measure.prod_prod, Measure.prod_prod, hsupp]
    simp
  have hcover : {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} ∩ (B ×ˢ B) ⊆
      ⋃ k ∈ I, ⋃ k' ∈ I.filter (fun k' => k' - k ∈ Δ),
        agCube r k ×ˢ agCube r k' := by
    rintro ⟨x, x'⟩ ⟨hd, hx, hx'⟩
    have hxI := ag_closedBall_subset_grid hR hr hx
    have hx'I := ag_closedBall_subset_grid hR hr hx'
    rcases Set.mem_iUnion₂.mp hxI with ⟨k, hkI, hxk⟩
    rcases Set.mem_iUnion₂.mp hx'I with ⟨k', hk'I, hx'k'⟩
    refine Set.mem_iUnion₂.mpr ⟨k, hkI, Set.mem_iUnion₂.mpr ⟨k', ?_, hxk, hx'k'⟩⟩
    exact Finset.mem_filter.mpr ⟨hk'I, ag_cube_neighbor hr hxk hx'k' hd⟩
  have hstep1 :
      (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} ≤
        ∑ k ∈ I, ∑ k' ∈ I.filter (fun k' => k' - k ∈ Δ),
          μ (agCube r k) * μ (agCube r k') := by
    calc
      (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}
          ≤ (μ.prod μ) ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} ∩ (B ×ˢ B)) +
            (μ.prod μ) (B ×ˢ B)ᶜ := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro w hw
        by_cases h : w ∈ B ×ˢ B
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr h
      _ = (μ.prod μ) ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} ∩ (B ×ˢ B)) := by
        rw [hprod_compl, add_zero]
      _ ≤ (μ.prod μ) (⋃ k ∈ I, ⋃ k' ∈ I.filter (fun k' => k' - k ∈ Δ),
            agCube r k ×ˢ agCube r k') := measure_mono hcover
      _ ≤ ∑ k ∈ I, (μ.prod μ) (⋃ k' ∈ I.filter (fun k' => k' - k ∈ Δ),
            agCube r k ×ˢ agCube r k') := measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ I, ∑ k' ∈ I.filter (fun k' => k' - k ∈ Δ),
            (μ.prod μ) (agCube r k ×ˢ agCube r k') :=
        Finset.sum_le_sum fun k _ => measure_biUnion_finset_le _ _
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
        exact Measure.prod_prod _ _
  let g : AgIdx → ℝ≥0∞ := fun k => μ (agCube r k)
  have hstep2 :
      2 * (∑ k ∈ I, ∑ k' ∈ I.filter (fun k' => k' - k ∈ Δ), g k * g k') ≤
        2 * (ENNReal.ofReal (Δ.card : ℝ) * ∑ k ∈ I, g k * g k) := by
    calc
      2 * (∑ k ∈ I, ∑ k' ∈ I.filter (fun k' => k' - k ∈ Δ), g k * g k')
          = ∑ k ∈ I, ∑ k' ∈ I.filter (fun k' => k' - k ∈ Δ),
              2 * (g k * g k') := by
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ I, ∑ k' ∈ I.filter (fun k' => k' - k ∈ Δ),
            (g k * g k + g k' * g k') :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ =>
          ag_ennreal_two_mul_le_sq (measure_ne_top μ _) (measure_ne_top μ _)
      _ = (∑ k ∈ I, ∑ _k' ∈ I.filter (fun k' => k' - k ∈ Δ), g k * g k) +
          (∑ k ∈ I, ∑ k' ∈ I.filter (fun k' => k' - k ∈ Δ), g k' * g k') := by
        simp_rw [Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal (Δ.card : ℝ) * (∑ k ∈ I, g k * g k) +
          ENNReal.ofReal (Δ.card : ℝ) * (∑ k' ∈ I, g k' * g k') := by
        refine add_le_add ?_ ?_
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
          exact_mod_cast Finset.card_le_card_of_injOn (fun k' => k' - k)
            (fun k' hk' => (Finset.mem_filter.mp hk').2)
            (fun a _ b _ hab => sub_left_inj.mp hab)
        · have hswap :
              (∑ k ∈ I, ∑ k' ∈ I.filter (fun k' => k' - k ∈ Δ), g k' * g k') =
                ∑ k' ∈ I, ∑ _k ∈ I.filter (fun k => k' - k ∈ Δ), g k' * g k' := by
            simp_rw [Finset.sum_filter]
            exact Finset.sum_comm
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_le_sum fun k' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
          exact_mod_cast Finset.card_le_card_of_injOn (fun k => k' - k)
            (fun k hk => (Finset.mem_filter.mp hk).2)
            (fun a _ b _ hab => sub_right_inj.mp hab)
      _ = 2 * (ENNReal.ofReal (Δ.card : ℝ) * ∑ k ∈ I, g k * g k) := by
        rw [two_mul]
  have h2cancel :
      (∑ k ∈ I, ∑ k' ∈ I.filter (fun k' => k' - k ∈ Δ), g k * g k') ≤
        ENNReal.ofReal (729 : ℝ) * ∑ k ∈ I, g k * g k := by
    rw [← hΔcard]
    have hmul := mul_le_mul_of_nonneg_left hstep2 (bot_le : 0 ≤ (2 : ℝ≥0∞)⁻¹)
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      one_mul, one_mul] at hmul
  exact hstep1.trans h2cancel

private lemma ag_sum_cubes_measure {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (ρ : Measure (Z 4 2)) (hsupp : ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0)
    {S : Set (Z 4 2)} (hS : MeasurableSet S) :
    (∑ k ∈ agGridBox (⌈R / r⌉ + 1), ρ (agCube r k ∩ S)) = ρ S := by
  let I := agGridBox (⌈R / r⌉ + 1)
  have hdisj : Set.PairwiseDisjoint (I : Set AgIdx) (fun k => agCube r k ∩ S) := by
    intro k _ k' _ hne
    exact (ag_cube_disjoint hr hne).mono inter_subset_left inter_subset_left
  rw [← measure_biUnion_finset hdisj (fun k _ => (ag_cube_meas r k).inter hS)]
  have heq : (⋃ k ∈ I, agCube r k ∩ S) = (⋃ k ∈ I, agCube r k) ∩ S := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hx1, hx2⟩
      exact ⟨Set.mem_iUnion₂.mpr ⟨k, hk, hx1⟩, hx2⟩
    · rintro ⟨hx1, hx2⟩
      rcases Set.mem_iUnion₂.mp hx1 with ⟨k, hk, hxk⟩
      exact Set.mem_iUnion₂.mpr ⟨k, hk, hxk, hx2⟩
  rw [heq]
  apply le_antisymm (measure_mono inter_subset_right)
  calc
    ρ S ≤ ρ ((⋃ k ∈ I, agCube r k) ∩ S) + ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro x hx
      by_cases h : x ∈ Metric.closedBall (0 : Z 4 2) R
      · exact Or.inl ⟨ag_closedBall_subset_grid hR hr h, hx⟩
      · exact Or.inr h
    _ = ρ ((⋃ k ∈ I, agCube r k) ∩ S) := by rw [hsupp, add_zero]

private lemma ag_proj_disk_meas_set (b t : ℝ) (A : Mat 4 2) (y : E 2) :
    MeasurableSet (agProjectedDisk b t A y) := by
  have h : Continuous (fun x : Z 4 2 => ‖PA A x - y‖) :=
    ((ag_pa_four_cont.comp (continuous_const.prodMk continuous_id)).sub
      continuous_const).norm
  exact measurableSet_le h.measurable measurable_const

private lemma ag_disk_meas_pair (b t : ℝ) (ρ : Measure (Z 4 2))
    [IsFiniteMeasure ρ] {Q : Set (Z 4 2)} (hQ : MeasurableSet Q) :
    Measurable (fun p : Mat 4 2 × E 2 =>
      ρ (Q ∩ agProjectedDisk b t p.1 p.2)) := by
  let V : Set ((Mat 4 2 × E 2) × Z 4 2) :=
    {q | q.2 ∈ Q ∧ ‖PA q.1.1 q.2 - q.1.2‖ ≤ (1 + 4 * b) * t ^ (0.99999 : ℝ)}
  have hV : MeasurableSet V := by
    have h1 : MeasurableSet {q : (Mat 4 2 × E 2) × Z 4 2 | q.2 ∈ Q} :=
      measurable_snd hQ
    have hp : Measurable (fun q : (Mat 4 2 × E 2) × Z 4 2 => PA q.1.1 q.2) :=
      ag_pa_four_cont.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    have h2 : MeasurableSet {q : (Mat 4 2 × E 2) × Z 4 2 |
        ‖PA q.1.1 q.2 - q.1.2‖ ≤ (1 + 4 * b) * t ^ (0.99999 : ℝ)} :=
      measurableSet_le (hp.sub measurable_fst.snd).norm measurable_const
    exact h1.inter h2
  have he : (fun p : Mat 4 2 × E 2 => ρ (Q ∩ agProjectedDisk b t p.1 p.2)) =
      (fun p => ∫⁻ x, V.indicator (fun _ => (1 : ℝ≥0∞)) (p, x) ∂ρ) := by
    funext p
    change ρ (Q ∩ agProjectedDisk b t p.1 p.2) =
      ∫⁻ x, (Q ∩ agProjectedDisk b t p.1 p.2).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ρ
    rw [lintegral_indicator (hQ.inter (ag_proj_disk_meas_set b t p.1 p.2)),
      lintegral_const, Measure.restrict_apply_univ, one_mul]
  rw [he]
  exact (measurable_const.indicator hV).lintegral_prod_right'

private lemma ag_pa_rescale {r : ℝ} (A : Mat 4 2)
    (c x : Z 4 2) (y : E 2) :
    PA A (r⁻¹ • (x - c)) - r⁻¹ • (y - PA A c) = r⁻¹ • (PA A x - y) := by
  unfold PA
  change (r⁻¹ • (x.2 - c.2) - Matrix.toEuclideanLin A (r⁻¹ • (x.1 - c.1))) -
    r⁻¹ • (y - (c.2 - Matrix.toEuclideanLin A c.1)) =
    r⁻¹ • ((x.2 - Matrix.toEuclideanLin A x.1) - y)
  rw [map_smul, map_sub, ← smul_sub, ← smul_sub]
  congr 1
  abel

private lemma ag_tau_factor {b t r : ℝ} (hb : 0 < b) (ht : 0 < t)
    (ht1 : t ≤ 1) (hTr : (1 + 4 * b) * t ^ (0.99999 : ℝ) ≤ r) (hr1 : r ≤ 1) :
    (((1 + 4 * b) * t ^ (0.99999 : ℝ)) / t) ^ (2 : ℝ) *
      (((1 + 4 * b) * t ^ (0.99999 : ℝ)) / r) ^ (-(0.00108 : ℝ)) ≤
      (1 + 4 * b) ^ (2 : ℝ) * t ^ (-(0.0011 : ℝ)) := by
  let T := (1 + 4 * b) * t ^ (0.99999 : ℝ)
  have hT : 0 < T := by unfold T; positivity
  have hr : 0 < r := hT.trans_le hTr
  have h1 : (T / t) ^ (2 : ℝ) =
      (1 + 4 * b) ^ (2 : ℝ) * t ^ (-(0.00002 : ℝ)) := by
    have hdiv : T / t = (1 + 4 * b) * t ^ (-(0.00001 : ℝ)) := by
      unfold T
      rw [mul_div_assoc, ← Real.rpow_sub_one ht.ne']
      congr 2; norm_num
    rw [hdiv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le]
    congr 2; norm_num
  have h2 : (T / r) ^ (-(0.00108 : ℝ)) ≤ t ^ (-(0.00108 : ℝ)) := by
    have hle : t ^ (0.99999 : ℝ) ≤ T / r := by
      have h1b : 1 ≤ 1 + 4 * b := by linarith
      calc
        t ^ (0.99999 : ℝ) ≤ (1 + 4 * b) * t ^ (0.99999 : ℝ) :=
          le_mul_of_one_le_left (by positivity) h1b
        _ ≤ T / r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hT.le hr1)
    calc
      (T / r) ^ (-(0.00108 : ℝ)) ≤ (t ^ (0.99999 : ℝ)) ^ (-(0.00108 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
      _ = t ^ (0.99999 * -(0.00108 : ℝ)) := (Real.rpow_mul ht.le _ _).symm
      _ ≤ t ^ (-(0.00108 : ℝ)) := ag_pow_le ht ht1 (by norm_num)
  calc
    (T / t) ^ (2 : ℝ) * (T / r) ^ (-(0.00108 : ℝ))
        ≤ (1 + 4 * b) ^ (2 : ℝ) * t ^ (-(0.00002 : ℝ)) * t ^ (-(0.00108 : ℝ)) := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 + 4 * b) ^ (2 : ℝ) * t ^ (-(0.0011 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add ht]
      congr 2; norm_num

private lemma ag_first_moment {R b C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 → (1 + 4 * b) * t ^ (0.99999 : ℝ) ≤ 1 →
          let m := (ρ univ).toReal
          let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
          (∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal (t ^ (-(2 : ℝ))) * ρ (agProjectedDisk b t A y)
              ∂(ν A) ∂volume) ≤
            ENNReal.ofReal (C * t ^ (-(0.0011 : ℝ)) * (m + n)) := by
  obtain ⟨K, hK, hpos⟩ := kakang_positive hR hb hCb hMt hs_lo hs_hi
  refine ⟨K * (1 + 4 * b) ^ (2 : ℝ), by positivity, ?_⟩
  intro ρ _ ν _ hsupp hball hzero htest t ht ht1 hT1
  let T := (1 + 4 * b) * t ^ (0.99999 : ℝ)
  have hT : 0 < T := by unfold T; positivity
  let m := (ρ univ).toReal
  let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
  have hp := hpos ρ ν hsupp hball hzero htest T hT hT1
  dsimp only at hp
  have hfac : ENNReal.ofReal ((T / t) ^ (2 : ℝ)) *
      ENNReal.ofReal (T ^ (-(2 : ℝ))) = ENNReal.ofReal (t ^ (-(2 : ℝ))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow hT.le ht.le, div_mul_eq_mul_div,
      ← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero, one_div,
      Real.rpow_neg ht.le]
  have hscale := ag_tau_factor hb ht ht1 hT1 le_rfl
  rw [div_one] at hscale
  calc
    (∫⁻ A in box 4 2 b, ∫⁻ y,
        ENNReal.ofReal (t ^ (-(2 : ℝ))) * ρ (agProjectedDisk b t A y)
          ∂(ν A) ∂volume)
        = ENNReal.ofReal ((T / t) ^ (2 : ℝ)) *
          ∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal (T ^ (-(2 : ℝ))) *
              ρ {x : Z 4 2 | ‖PA A x - y‖ ≤ T} ∂(ν A) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun A => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [← mul_assoc, hfac]
      rfl
    _ ≤ ENNReal.ofReal ((T / t) ^ (2 : ℝ)) *
        ENNReal.ofReal (K * T ^ (-(0.00108 : ℝ)) *
          n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ)) :=
      mul_le_mul_of_nonneg_left hp bot_le
    _ = ENNReal.ofReal ((T / t) ^ (2 : ℝ) *
        (K * T ^ (-(0.00108 : ℝ)) * n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (K * (1 + 4 * b) ^ (2 : ℝ) *
        t ^ (-(0.0011 : ℝ)) * (m + n)) := by
      apply ENNReal.ofReal_le_ofReal
      have hmn := ag_mass_factor (m := m) (n := n)
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      calc
        (T / t) ^ (2 : ℝ) *
            (K * T ^ (-(0.00108 : ℝ)) * n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ))
            = K * ((T / t) ^ (2 : ℝ) * T ^ (-(0.00108 : ℝ))) *
              (n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ)) := by ring
        _ ≤ K * ((1 + 4 * b) ^ (2 : ℝ) * t ^ (-(0.0011 : ℝ))) * (m + n) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hscale hK.le) hmn
            (by positivity) (by positivity)
        _ = _ := by ring

private lemma ag_near_ball_bound {R b C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ t r : ℝ, 0 < t → t ≤ 1 → (1 + 4 * b) * t ^ (0.99999 : ℝ) ≤ 1 →
          0 < r → r ≤ 1 →
          let m := (ρ univ).toReal
          let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
          (∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              ((ρ.restrict (agProjectedDisk b t A y)).prod
                (ρ.restrict (agProjectedDisk b t A y)))
                {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}
              ∂(ν A) ∂volume) ≤
            ENNReal.ofReal (C * t ^ (-(0.0011 : ℝ)) *
              t ^ (-(2 : ℝ)) * r ^ s * (m + n)) := by
  obtain ⟨C1, hC1, hfm⟩ := ag_first_moment hR hb hCb hMt hs_lo hs_hi
  refine ⟨C_ball * C1, by positivity, ?_⟩
  intro ρ _ ν _ hsupp hball hzero htest t r ht ht1 hT1 hr hr1
  let m := (ρ univ).toReal
  let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
  have hdiag (A : Mat 4 2) (y : E 2) :
      ((ρ.restrict (agProjectedDisk b t A y)).prod
          (ρ.restrict (agProjectedDisk b t A y)))
        {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} ≤
        ENNReal.ofReal (C_ball * r ^ s) * ρ (agProjectedDisk b t A y) := by
    let μ := ρ.restrict (agProjectedDisk b t A y)
    have hset : MeasurableSet {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} :=
      measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const
    have h1 : (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} =
        ∫⁻ x, μ (Metric.closedBall x r) ∂μ := by
      have h1a : (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} =
          ∫⁻ w, ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}).indicator
            (fun _ => (1 : ℝ≥0∞)) w ∂(μ.prod μ) := by
        rw [lintegral_indicator hset, lintegral_const,
          Measure.restrict_apply_univ, one_mul]
      rw [h1a, lintegral_prod _ (measurable_const.indicator hset).aemeasurable]
      refine lintegral_congr fun x => ?_
      have heq : (fun x' => ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}).indicator
          (fun _ => (1 : ℝ≥0∞)) (x, x')) =
          (Metric.closedBall x r).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext x'
        by_cases h : ‖x - x'‖ ≤ r
        · have h' : x' ∈ Metric.closedBall x r := by
            rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
        · have h' : x' ∉ Metric.closedBall x r := by
            rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
      rw [heq, lintegral_indicator (isCompact_closedBall x r).measurableSet,
        lintegral_const, Measure.restrict_apply_univ, one_mul]
    rw [h1]
    calc
      (∫⁻ x, μ (Metric.closedBall x r) ∂μ)
          ≤ ∫⁻ _x, ENNReal.ofReal (C_ball * r ^ s) ∂μ := by
        refine lintegral_mono fun x => ?_
        exact (Measure.restrict_le_self _).trans (hball x r hr hr1)
      _ = ENNReal.ofReal (C_ball * r ^ s) * ρ (agProjectedDisk b t A y) := by
        rw [lintegral_const]
        unfold μ
        rw [Measure.restrict_apply_univ]
  calc
    (∫⁻ A in box 4 2 b, ∫⁻ y,
        ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
          ((ρ.restrict (agProjectedDisk b t A y)).prod
            (ρ.restrict (agProjectedDisk b t A y)))
            {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}
          ∂(ν A) ∂volume)
        ≤ ∫⁻ A in box 4 2 b, ∫⁻ y,
          ENNReal.ofReal (C_ball * t ^ (-(2 : ℝ)) * r ^ s) *
            (ENNReal.ofReal (t ^ (-(2 : ℝ))) * ρ (agProjectedDisk b t A y))
          ∂(ν A) ∂volume := by
      refine lintegral_mono fun A => lintegral_mono fun y => ?_
      calc
        _ ≤ ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ENNReal.ofReal (C_ball * r ^ s) * ρ (agProjectedDisk b t A y)) :=
          mul_le_mul_of_nonneg_left (hdiag A y) bot_le
        _ = _ := by
          rw [← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_mul (by positivity :
              0 ≤ C_ball * t ^ (-(2 : ℝ)) * r ^ s)]
          congr 2
          ring
    _ = ENNReal.ofReal (C_ball * t ^ (-(2 : ℝ)) * r ^ s) *
        ∫⁻ A in box 4 2 b, ∫⁻ y,
          ENNReal.ofReal (t ^ (-(2 : ℝ))) * ρ (agProjectedDisk b t A y)
            ∂(ν A) ∂volume := by
      have hinner (A : Mat 4 2) :
          (∫⁻ y, ENNReal.ofReal (C_ball * t ^ (-(2 : ℝ)) * r ^ s) *
              (ENNReal.ofReal (t ^ (-(2 : ℝ))) * ρ (agProjectedDisk b t A y))
              ∂(ν A)) =
            ENNReal.ofReal (C_ball * t ^ (-(2 : ℝ)) * r ^ s) *
              ∫⁻ y, ENNReal.ofReal (t ^ (-(2 : ℝ))) *
                ρ (agProjectedDisk b t A y) ∂(ν A) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      simp_rw [hinner]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C_ball * t ^ (-(2 : ℝ)) * r ^ s) *
        ENNReal.ofReal (C1 * t ^ (-(0.0011 : ℝ)) * (m + n)) :=
      mul_le_mul_of_nonneg_left
        (hfm ρ ν hsupp hball hzero htest t ht ht1 hT1) bot_le
    _ = ENNReal.ofReal (C_ball * C1 * t ^ (-(0.0011 : ℝ)) *
        t ^ (-(2 : ℝ)) * r ^ s * (m + n)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

private lemma ag_cube_level_bound {b C_ball M_test s : ℝ}
    (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ t r : ℝ, 0 < t → t ≤ 1 →
          (1 + 4 * b) * t ^ (0.99999 : ℝ) ≤ r → r ≤ 1 →
          ∀ (k : AgIdx) (U : Set (Mat 4 2 × E 2)), MeasurableSet U →
            let mQ := r ^ (-s) * (ρ (agCube r k)).toReal
            let n' := (∫⁻ A in box 4 2 b, ν A {y | (A, y) ∈ U} ∂volume).toReal
            (∫⁻ A in box 4 2 b, ∫⁻ y in {y | (A, y) ∈ U},
              ENNReal.ofReal (t ^ (-(2 : ℝ))) *
                ρ (agCube r k ∩ agProjectedDisk b t A y) ∂(ν A) ∂volume) ≤
              ENNReal.ofReal (C * t ^ (-(0.0011 : ℝ)) * r ^ (s - 2) *
                n' ^ (0.611 : ℝ) * (mQ + n') ^ (0.389 : ℝ)) := by
  obtain ⟨K, hK, hpos⟩ := kakang_positive (R := 1) le_rfl hb hCb hMt hs_lo hs_hi
  refine ⟨K * (1 + 4 * b) ^ (2 : ℝ), by positivity, ?_⟩
  intro ρ _ ν _ hball hzero htest t r ht ht1 hTr hr1 k U hU
  let T := (1 + 4 * b) * t ^ (0.99999 : ℝ)
  have hT : 0 < T := by unfold T; positivity
  have hr : 0 < r := hT.trans_le hTr
  let Q := agCube r k
  have hQ : MeasurableSet Q := ag_cube_meas r k
  let c := agCubeCenter r k
  let φ : Z 4 2 → Z 4 2 := fun x => r⁻¹ • (x - c)
  have hφ : Continuous φ := by unfold φ; fun_prop
  let ρ' : Measure (Z 4 2) :=
    ENNReal.ofReal (r ^ (-s)) • (ρ.restrict Q).map φ
  have hρ'fin : IsFiniteMeasure ρ' := by
    unfold ρ'
    constructor
    rw [smul_apply, smul_eq_mul, Measure.map_apply hφ.measurable
      MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ Q)
  have hρ'supp : ρ' (Metric.closedBall (0 : Z 4 2) 1)ᶜ = 0 := by
    unfold ρ'
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply hφ.measurable
        (isCompact_closedBall (0 : Z 4 2) 1).measurableSet.compl,
      Measure.restrict_apply (hφ.measurable
        (isCompact_closedBall (0 : Z 4 2) 1).measurableSet.compl)]
    have hempty : φ ⁻¹' (Metric.closedBall (0 : Z 4 2) 1)ᶜ ∩ Q = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hnot hxQ
      apply hnot
      have hxb := ag_cube_subset_ball hr k hxQ
      rw [Metric.mem_closedBall, dist_eq_norm] at hxb
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖r⁻¹ • (x - c)‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact (inv_mul_le_one₀ hr).mpr hxb
    rw [hempty, measure_empty, mul_zero]
  have hρ'ball : HasBallBound ρ' s C_ball := by
    intro z u hu hu1
    unfold ρ'
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply hφ.measurable (isCompact_closedBall z u).measurableSet,
      Measure.restrict_apply (hφ.measurable
        (isCompact_closedBall z u).measurableSet)]
    have hpre : φ ⁻¹' Metric.closedBall z u ⊆
        Metric.closedBall (c + r • z) (r * u) := by
      intro x hx
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hx
      rw [Metric.mem_closedBall, dist_eq_norm]
      have heq : φ x - z = r⁻¹ • (x - (c + r • z)) := by
        unfold φ
        rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hr.ne']
        abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at hx
      exact (inv_mul_le_iff₀ hr).mp hx
    have hru1 : r * u ≤ 1 := by nlinarith
    calc
      ENNReal.ofReal (r ^ (-s)) * ρ (φ ⁻¹' Metric.closedBall z u ∩ Q)
          ≤ ENNReal.ofReal (r ^ (-s)) *
            ρ (Metric.closedBall (c + r • z) (r * u)) :=
        mul_le_mul_of_nonneg_left
          (measure_mono (inter_subset_left.trans hpre)) bot_le
      _ ≤ ENNReal.ofReal (r ^ (-s)) *
          ENNReal.ofReal (C_ball * (r * u) ^ s) :=
        mul_le_mul_of_nonneg_left (hball _ _ (by positivity) hru1) bot_le
      _ = ENNReal.ofReal (C_ball * u ^ s) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow hr.le hu.le]
        calc
          r ^ (-s) * (C_ball * (r ^ s * u ^ s))
              = C_ball * (r ^ (-s) * r ^ s) * u ^ s := by ring
          _ = C_ball * u ^ s := by
            rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
  let ψ : Mat 4 2 → E 2 → E 2 := fun A y => r⁻¹ • (y - PA A c)
  have hψ_cont : Continuous (fun p : Mat 4 2 × E 2 => ψ p.1 p.2) := by
    unfold ψ
    exact (continuous_snd.sub
      (ag_pa_four_cont.comp (continuous_fst.prodMk continuous_const))).const_smul r⁻¹
  have hψ_meas (A : Mat 4 2) : Measurable (ψ A) :=
    (hψ_cont.comp (continuous_const.prodMk continuous_id)).measurable
  let κ : Mat 4 2 → Measure (E 2) :=
    fun A => ((ν A).restrict {y | (A, y) ∈ U}).map (ψ A)
  have hk_reg : agRegular (fun A => ν A) (ENNReal.ofReal M_test) :=
    ⟨ENNReal.ofReal_lt_top, htest, fun _ hs => ν.measurable_coe hs⟩
  have hκ_meas : Measurable κ := by
    apply Measure.measurable_of_measurable_coe
    intro V hV
    let W : Set (Mat 4 2 × E 2) := U ∩ {p | ψ p.1 p.2 ∈ V}
    have hW : MeasurableSet W := hU.inter (hψ_cont.measurable hV)
    have he : (fun A => κ A V) =
        (fun A => ∫⁻ y, W.indicator (fun _ => (1 : ℝ≥0∞)) (A, y) ∂(ν A)) := by
      funext A
      unfold κ
      rw [Measure.map_apply (hψ_meas A) hV,
        Measure.restrict_apply ((hψ_meas A) hV)]
      have hsec : MeasurableSet ({y | (A, y) ∈ W}) :=
        (measurable_const.prodMk measurable_id) hW
      have hset : (ψ A) ⁻¹' V ∩ {y | (A, y) ∈ U} = {y | (A, y) ∈ W} := by
        ext y; simp [W, and_comm]
      rw [hset]
      change ν A {y | (A, y) ∈ W} =
        ∫⁻ y, ({y | (A, y) ∈ W}).indicator (fun _ => (1 : ℝ≥0∞)) y ∂(ν A)
      rw [lintegral_indicator hsec, lintegral_const,
        Measure.restrict_apply_univ, one_mul]
    rw [he]
    exact ag_expect_meas hk_reg (measurable_const.indicator hW)
  let ν' : Kernel (Mat 4 2) (E 2) := ⟨κ, hκ_meas⟩
  have hν'zero (A : Mat 4 2) (hA : A ∉ box 4 2 b) : ν' A = 0 := by
    change ((ν A).restrict {y | (A, y) ∈ U}).map (ψ A) = 0
    rw [hzero A hA]
    simp
  have hν'univ (A : Mat 4 2) : ν' A univ = ν A {y | (A, y) ∈ U} := by
    change ((ν A).restrict {y | (A, y) ∈ U}).map (ψ A) univ = _
    rw [Measure.map_apply (hψ_meas A) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
  have hν'test (A : Mat 4 2) : ν' A univ ≤ ENNReal.ofReal M_test := by
    rw [hν'univ]
    exact (measure_mono (Set.subset_univ _)).trans (htest A)
  have hν'sfin : IsSFiniteKernel ν' := by
    have : IsFiniteKernel ν' :=
      ⟨⟨ENNReal.ofReal M_test, ENNReal.ofReal_lt_top, hν'test⟩⟩
    infer_instance
  have hρ'univ : (ρ' univ).toReal = r ^ (-s) * (ρ Q).toReal := by
    unfold ρ'
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hpos' := hpos ρ' ν' hρ'supp hρ'ball hν'zero hν'test (T / r)
    (by positivity) ((div_le_one hr).mpr hTr)
  dsimp only at hpos'
  simp_rw [hρ'univ, hν'univ] at hpos'
  have hinner (A : Mat 4 2) :
      (∫⁻ y' : E 2, ENNReal.ofReal ((T / r) ^ (-(2 : ℝ))) *
          ρ' {x' : Z 4 2 | ‖PA A x' - y'‖ ≤ T / r} ∂(ν' A)) =
        ∫⁻ y in {y | (A, y) ∈ U},
          ENNReal.ofReal ((T / r) ^ (-(2 : ℝ)) * r ^ (-s)) *
            ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A) := by
    have hgm : Measurable (fun y' : E 2 =>
        ENNReal.ofReal ((T / r) ^ (-(2 : ℝ))) *
          ρ' {x' : Z 4 2 | ‖PA A x' - y'‖ ≤ T / r}) := by
      let W' : Set (E 2 × Z 4 2) := {p | ‖PA A p.2 - p.1‖ ≤ T / r}
      have hW' : MeasurableSet W' :=
        measurableSet_le
          ((ag_pa_four_cont.comp (continuous_const.prodMk continuous_snd)).sub
            continuous_fst).norm.measurable measurable_const
      have he' : (fun y' : E 2 => ρ' {x' : Z 4 2 | ‖PA A x' - y'‖ ≤ T / r}) =
          (fun y' => ∫⁻ x', W'.indicator (fun _ => (1 : ℝ≥0∞)) (y', x') ∂ρ') := by
        funext y'
        have hsec : MeasurableSet {x' : Z 4 2 | ‖PA A x' - y'‖ ≤ T / r} :=
          (measurable_const.prodMk measurable_id) hW'
        change ρ' {x' : Z 4 2 | ‖PA A x' - y'‖ ≤ T / r} =
          ∫⁻ x', ({x' : Z 4 2 | ‖PA A x' - y'‖ ≤ T / r}).indicator
            (fun _ => (1 : ℝ≥0∞)) x' ∂ρ'
        rw [lintegral_indicator hsec, lintegral_const,
          Measure.restrict_apply_univ, one_mul]
      exact measurable_const.mul (by rw [he']; exact
        (measurable_const.indicator hW').lintegral_prod_right')
    change (∫⁻ y' : E 2, _ ∂((ν A).restrict {y | (A, y) ∈ U}).map (ψ A)) = _
    rw [lintegral_map hgm (hψ_meas A)]
    refine lintegral_congr fun y => ?_
    have hdisk' : MeasurableSet {x' : Z 4 2 | ‖PA A x' - ψ A y‖ ≤ T / r} :=
      measurableSet_le
        ((ag_pa_four_cont.comp (continuous_const.prodMk continuous_id)).sub
          continuous_const).norm.measurable measurable_const
    unfold ρ'
    rw [smul_apply, smul_eq_mul, Measure.map_apply hφ.measurable hdisk',
      Measure.restrict_apply (hφ.measurable hdisk'), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpre : φ ⁻¹' {x' : Z 4 2 | ‖PA A x' - ψ A y‖ ≤ T / r} =
        agProjectedDisk b t A y := by
      ext x
      simp only [Set.mem_preimage, Set.mem_setOf_eq, agProjectedDisk]
      unfold φ ψ
      rw [ag_pa_rescale, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_div_cancel₀ _ hr.ne']
    rw [hpre, Set.inter_comm]
  simp_rw [hinner] at hpos'
  have hcoeff : ENNReal.ofReal ((T / t) ^ (2 : ℝ) * r ^ (s - 2)) *
      ENNReal.ofReal ((T / r) ^ (-(2 : ℝ)) * r ^ (-s)) =
      ENNReal.ofReal (t ^ (-(2 : ℝ))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow hT.le ht.le, Real.div_rpow hT.le hr.le]
    have hT2 : T ^ (2 : ℝ) * T ^ (-(2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero]
    have hr2 : r ^ (s - 2) * r ^ (-s) / r ^ (-(2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hr, ← Real.rpow_sub hr]
      have : s - 2 + -s - -(2 : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc
      T ^ (2 : ℝ) / t ^ (2 : ℝ) * r ^ (s - 2) *
          (T ^ (-(2 : ℝ)) / r ^ (-(2 : ℝ)) * r ^ (-s))
          = (T ^ (2 : ℝ) * T ^ (-(2 : ℝ))) *
            (r ^ (s - 2) * r ^ (-s) / r ^ (-(2 : ℝ))) *
            (t ^ (2 : ℝ))⁻¹ := by ring
      _ = (t ^ (2 : ℝ))⁻¹ := by rw [hT2, hr2, one_mul, one_mul]
      _ = t ^ (-(2 : ℝ)) := (Real.rpow_neg ht.le 2).symm
  let mQ := r ^ (-s) * (ρ Q).toReal
  let n' := (∫⁻ A in box 4 2 b, ν A {y | (A, y) ∈ U} ∂volume).toReal
  calc
    (∫⁻ A in box 4 2 b, ∫⁻ y in {y | (A, y) ∈ U},
        ENNReal.ofReal (t ^ (-(2 : ℝ))) *
          ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A) ∂volume)
        = ENNReal.ofReal ((T / t) ^ (2 : ℝ) * r ^ (s - 2)) *
          ∫⁻ A in box 4 2 b, ∫⁻ y in {y | (A, y) ∈ U},
            ENNReal.ofReal ((T / r) ^ (-(2 : ℝ)) * r ^ (-s)) *
              ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A) ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun A => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      rw [← mul_assoc, hcoeff]
    _ ≤ ENNReal.ofReal ((T / t) ^ (2 : ℝ) * r ^ (s - 2)) *
        ENNReal.ofReal (K * (T / r) ^ (-(0.00108 : ℝ)) *
          n' ^ (0.611 : ℝ) * (mQ + n') ^ (0.389 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpos' bot_le
    _ = ENNReal.ofReal (((T / t) ^ (2 : ℝ) * r ^ (s - 2)) *
        (K * (T / r) ^ (-(0.00108 : ℝ)) *
          n' ^ (0.611 : ℝ) * (mQ + n') ^ (0.389 : ℝ))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (K * (1 + 4 * b) ^ (2 : ℝ) *
        t ^ (-(0.0011 : ℝ)) * r ^ (s - 2) *
        n' ^ (0.611 : ℝ) * (mQ + n') ^ (0.389 : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      have hscale := ag_tau_factor hb ht ht1 hTr hr1
      calc
        ((T / t) ^ (2 : ℝ) * r ^ (s - 2)) *
            (K * (T / r) ^ (-(0.00108 : ℝ)) *
              n' ^ (0.611 : ℝ) * (mQ + n') ^ (0.389 : ℝ))
            = K * ((T / t) ^ (2 : ℝ) * (T / r) ^ (-(0.00108 : ℝ))) *
              (r ^ (s - 2) * n' ^ (0.611 : ℝ) * (mQ + n') ^ (0.389 : ℝ)) := by ring
        _ ≤ K * ((1 + 4 * b) ^ (2 : ℝ) * t ^ (-(0.0011 : ℝ))) *
              (r ^ (s - 2) * n' ^ (0.611 : ℝ) * (mQ + n') ^ (0.389 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hscale hK.le) (by positivity)
        _ = _ := by ring

private lemma ag_tail_algebra {A m n v : ℝ} (hA : 0 < A) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hv : 2 * A ≤ v)
    (h : v * n ≤ A * n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ)) :
    n ≤ 2 * m * (A / v) ^ ((0.389 : ℝ)⁻¹) := by
  have hvpos : 0 < v := by linarith
  by_cases hn0 : n = 0
  · rw [hn0]; positivity
  have hnpos : 0 < n := lt_of_le_of_ne hn (Ne.symm hn0)
  have hratio : v / A ≤ (1 + m / n) ^ (0.389 : ℝ) := by
    have h1 : v * n ≤ A * n * (1 + m / n) ^ (0.389 : ℝ) := by
      calc
        v * n ≤ A * n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ) := h
        _ = A * n ^ (0.611 : ℝ) * (n * (1 + m / n)) ^ (0.389 : ℝ) := by
          congr 2; field_simp; ring
        _ = A * (n ^ (0.611 : ℝ) * n ^ (0.389 : ℝ)) *
            (1 + m / n) ^ (0.389 : ℝ) := by
          rw [Real.mul_rpow hnpos.le (by positivity)]; ring
        _ = A * n * (1 + m / n) ^ (0.389 : ℝ) := by
          rw [← Real.rpow_add hnpos,
            show (0.611 : ℝ) + 0.389 = 1 by norm_num, Real.rpow_one]
    rw [div_le_iff₀ hA]
    exact le_of_mul_le_mul_right (by linarith) hnpos
  let p : ℝ := (0.389 : ℝ)⁻¹
  have hp1 : 1 ≤ p := by unfold p; norm_num
  have hp0 : 0 < p := by unfold p; norm_num
  have hpow : (v / A) ^ p ≤ 1 + m / n := by
    calc
      (v / A) ^ p ≤ ((1 + m / n) ^ (0.389 : ℝ)) ^ p :=
        Real.rpow_le_rpow (by positivity) hratio hp0.le
      _ = 1 + m / n := by
        rw [← Real.rpow_mul (by positivity)]
        unfold p
        rw [mul_inv_cancel₀ (by norm_num), Real.rpow_one]
  have hge2 : 2 ≤ (v / A) ^ p := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
      _ ≤ (v / A) ^ p := Real.rpow_le_rpow (by norm_num)
        ((le_div_iff₀ hA).mpr (by linarith)) hp0.le
  have hhalf : (1 / 2 : ℝ) * (v / A) ^ p ≤ m / n := by linarith
  have hinv : ((v / A) ^ p)⁻¹ = (A / v) ^ p := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [← hinv]
  have hvp : 0 < (v / A) ^ p := by positivity
  calc
    n = 2 * n * ((1 / 2 : ℝ) * (v / A) ^ p) * ((v / A) ^ p)⁻¹ := by
      field_simp
    _ ≤ 2 * n * (m / n) * ((v / A) ^ p)⁻¹ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hhalf (by positivity)) (by positivity)
    _ = 2 * m * ((v / A) ^ p)⁻¹ := by field_simp

private lemma ag_dyadic_sq_split {x v₀ : ℝ} (hx : 0 ≤ x) (hv : 0 < v₀) :
    ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (v₀ * x) +
      ∑' j : ℕ, ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
        (if (2 : ℝ) ^ j * v₀ < x then 1 else 0) := by
  by_cases hle : x ≤ v₀
  · refine le_trans ?_ le_self_add
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · push_neg at hle
    refine le_trans ?_ le_add_self
    have hex : ∃ n : ℕ, x ≤ (2 : ℝ) ^ n * v₀ := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / v₀) (by norm_num : (1 : ℝ) < 2)
      exact ⟨n, ((div_lt_iff₀ hv).mp hn).le⟩
    classical
    let m := Nat.find hex
    have hm_le : x ≤ (2 : ℝ) ^ m * v₀ := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0, pow_zero, one_mul] at hm_le
      linarith
    obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hj_lt : (2 : ℝ) ^ j * v₀ < x :=
      lt_of_not_ge (Nat.find_min hex (show j < m by omega))
    have hsq : x ^ 2 ≤ 4 * ((2 : ℝ) ^ j * v₀) ^ 2 := by
      rw [hj_eq, pow_succ] at hm_le
      have h1 : x ^ 2 ≤ ((2 : ℝ) ^ j * 2 * v₀) ^ 2 :=
        pow_le_pow_left₀ hx hm_le 2
      linarith [show ((2 : ℝ) ^ j * 2 * v₀) ^ 2 =
        4 * ((2 : ℝ) ^ j * v₀) ^ 2 by ring]
    calc
      ENNReal.ofReal (x ^ 2)
          ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
            (if (2 : ℝ) ^ j * v₀ < x then 1 else 0) := by
        simp only [hj_lt, ↓reduceIte, mul_one]
        exact ENNReal.ofReal_le_ofReal hsq
      _ ≤ _ := le_tsum
        (f := fun j : ℕ => ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
          (if (2 : ℝ) ^ j * v₀ < x then 1 else 0)) j

private lemma ag_grid_sq_sum {R b C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ t r : ℝ, 0 < t → t ≤ 1 →
          (1 + 4 * b) * t ^ (0.99999 : ℝ) ≤ r → r ≤ 1 →
          let m := (ρ univ).toReal
          let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
          (∑ k ∈ agGridBox (⌈R / r⌉ + 1),
            ∫⁻ A in box 4 2 b, ∫⁻ y,
              ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                (ρ (agCube r k ∩ agProjectedDisk b t A y) *
                  ρ (agCube r k ∩ agProjectedDisk b t A y))
              ∂(ν A) ∂volume) ≤
            ENNReal.ofReal (C * (t ^ (-(0.0011 : ℝ))) ^ 2 *
              r ^ (0.22 : ℝ) * (m + n)) := by
  obtain ⟨C1, hC1, hfm⟩ := ag_first_moment hR hb hCb hMt hs_lo hs_hi
  obtain ⟨C2, hC2, hlev⟩ := ag_cube_level_bound hb hCb hMt hs_lo hs_hi
  let p : ℝ := (0.389 : ℝ)⁻¹
  have hp0 : 0 < p := by unfold p; norm_num
  let q : ℝ := (2 : ℝ) ^ (2 - p)
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq1 : q < 1 := by
    unfold q p
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C_tail : ℝ := 8 * (1 - q)⁻¹ * (2 : ℝ) ^ (2 - p) * C2 ^ (2 : ℝ)
  have hCt : 0 < C_tail := by
    unfold C_tail
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    positivity
  refine ⟨2 * C2 * C1 + C_tail, by positivity, ?_⟩
  intro ρ _ ν _ hsupp hball hzero htest t r ht ht1 hTr hr1
  let T := (1 + 4 * b) * t ^ (0.99999 : ℝ)
  have hT : 0 < T := by unfold T; positivity
  have hT1 : T ≤ 1 := hTr.trans hr1
  have hr : 0 < r := hT.trans_le hTr
  let τ := t ^ (-(0.0011 : ℝ))
  have hτ : 0 < τ := by unfold τ; positivity
  let m := (ρ univ).toReal
  let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
  let I := agGridBox (⌈R / r⌉ + 1)
  let v₀ := 2 * C2 * τ * r ^ (0.22 : ℝ)
  have hv₀ : 0 < v₀ := by unfold v₀; positivity
  let A_Q := C2 * τ * r ^ (s - 2)
  have hAQ : 0 < A_Q := by unfold A_Q; positivity
  have h2AQ_le_v₀ : 2 * A_Q ≤ v₀ := by
    unfold A_Q v₀
    have hrpow : r ^ (s - 2) ≤ r ^ (0.22 : ℝ) :=
      ag_pow_le hr hr1 (by linarith)
    nlinarith [mul_nonneg hC2.le hτ.le]
  have hboxfin : (∫⁻ A in box 4 2 b, ν A univ ∂volume) < ⊤ := by
    calc
      (∫⁻ A in box 4 2 b, ν A univ ∂volume)
          ≤ ∫⁻ _A in box 4 2 b, ENNReal.ofReal M_test ∂volume :=
        lintegral_mono htest
      _ = ENNReal.ofReal M_test * volume (box 4 2 b) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ag_box_finite hb)
  have hcube (k : AgIdx) :
      (∫⁻ A in box 4 2 b, ∫⁻ y,
        ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
          (ρ (agCube r k ∩ agProjectedDisk b t A y) *
            ρ (agCube r k ∩ agProjectedDisk b t A y))
        ∂(ν A) ∂volume) ≤
        ENNReal.ofReal v₀ *
          (∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal (t ^ (-(2 : ℝ))) *
              ρ (agCube r k ∩ agProjectedDisk b t A y) ∂(ν A) ∂volume) +
        ENNReal.ofReal (8 * (1 - q)⁻¹ * (r ^ (-s) * (ρ (agCube r k)).toReal) *
          A_Q ^ p * v₀ ^ (2 - p)) := by
    let Q := agCube r k
    let f : Mat 4 2 × E 2 → ℝ := fun p =>
      t ^ (-(2 : ℝ)) * (ρ (Q ∩ agProjectedDisk b t p.1 p.2)).toReal
    have hf_meas : Measurable f :=
      measurable_const.mul (ag_disk_meas_pair b t ρ (ag_cube_meas r k)).ennreal_toReal
    have hf_nn (p : Mat 4 2 × E 2) : 0 ≤ f p := by unfold f; positivity
    have hsq_eq (A : Mat 4 2) (y : E 2) :
        ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
          (ρ (Q ∩ agProjectedDisk b t A y) * ρ (Q ∩ agProjectedDisk b t A y)) =
          ENNReal.ofReal (f (A, y) ^ 2) := by
      unfold f
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
        sq (ρ (Q ∩ agProjectedDisk b t A y)).toReal,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top ρ _)]
    have hlin_eq (A : Mat 4 2) (y : E 2) :
        ENNReal.ofReal (v₀ * f (A, y)) =
          ENNReal.ofReal v₀ *
            (ENNReal.ofReal (t ^ (-(2 : ℝ))) * ρ (Q ∩ agProjectedDisk b t A y)) := by
      dsimp only [f]
      rw [ENNReal.ofReal_mul hv₀.le,
        ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ (-(2 : ℝ))),
        ENNReal.ofReal_toReal (measure_ne_top ρ _)]
    let mQ := r ^ (-s) * (ρ Q).toReal
    have hmQ : 0 ≤ mQ := by unfold mQ; positivity
    have htail (j : ℕ) :
        (∫⁻ A in box 4 2 b, ν A {y | (2 : ℝ) ^ j * v₀ < f (A, y)} ∂volume) ≤
          ENNReal.ofReal (2 * mQ * (A_Q / ((2 : ℝ) ^ j * v₀)) ^ p) := by
      let vj := (2 : ℝ) ^ j * v₀
      have hvj : 0 < vj := by unfold vj; positivity
      have h2AQ_vj : 2 * A_Q ≤ vj := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        unfold vj
        nlinarith [hv₀]
      let U : Set (Mat 4 2 × E 2) := {p | vj < f p}
      have hU : MeasurableSet U := measurableSet_lt measurable_const hf_meas
      let muU := ∫⁻ A in box 4 2 b, ν A {y | (A, y) ∈ U} ∂volume
      have hmuU_fin : muU < ⊤ :=
        lt_of_le_of_lt
          (lintegral_mono fun A => measure_mono (Set.subset_univ _)) hboxfin
      have hlow : ENNReal.ofReal vj * muU ≤
          ∫⁻ A in box 4 2 b, ∫⁻ y in {y | (A, y) ∈ U},
            ENNReal.ofReal (t ^ (-(2 : ℝ))) *
              ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A) ∂volume := by
        unfold muU
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun A => ?_
        have hsec : MeasurableSet {y : E 2 | (A, y) ∈ U} :=
          (measurable_const.prodMk measurable_id) hU
        calc
          ENNReal.ofReal vj * ν A {y | (A, y) ∈ U}
              = ∫⁻ _y in {y | (A, y) ∈ U}, ENNReal.ofReal vj ∂(ν A) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ∫⁻ y in {y | (A, y) ∈ U},
                ENNReal.ofReal (t ^ (-(2 : ℝ))) *
                  ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hsec] with y hy
            have hy' : vj < f (A, y) := hy
            rw [← ENNReal.ofReal_toReal (measure_ne_top ρ _),
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hy'.le
      have hup := hlev ρ ν hball hzero htest t r ht ht1 hTr hr1 k U hU
      dsimp only at hup
      have hcomb : ENNReal.ofReal (vj * muU.toReal) ≤
          ENNReal.ofReal (A_Q * muU.toReal ^ (0.611 : ℝ) *
            (mQ + muU.toReal) ^ (0.389 : ℝ)) := by
        rw [ENNReal.ofReal_mul hvj.le, ENNReal.ofReal_toReal hmuU_fin.ne]
        exact hlow.trans hup
      have hreal : vj * muU.toReal ≤
          A_Q * muU.toReal ^ (0.611 : ℝ) * (mQ + muU.toReal) ^ (0.389 : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
      have halg := ag_tail_algebra hAQ hmQ ENNReal.toReal_nonneg h2AQ_vj hreal
      change muU ≤ ENNReal.ofReal (2 * mQ * (A_Q / vj) ^ p)
      rw [← ENNReal.ofReal_toReal hmuU_fin.ne]
      exact ENNReal.ofReal_le_ofReal halg
    have hterm_meas (j : ℕ) : Measurable (fun w : Mat 4 2 × E 2 =>
        ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
          (if (2 : ℝ) ^ j * v₀ < f w then (1 : ℝ≥0∞) else 0)) := by
      have hs : MeasurableSet {w : Mat 4 2 × E 2 | (2 : ℝ) ^ j * v₀ < f w} :=
        measurableSet_lt measurable_const hf_meas
      have h1 : Measurable (fun w : Mat 4 2 × E 2 =>
          if (2 : ℝ) ^ j * v₀ < f w then (1 : ℝ≥0∞) else 0) := by
        have heq : (fun w : Mat 4 2 × E 2 =>
            if (2 : ℝ) ^ j * v₀ < f w then (1 : ℝ≥0∞) else 0) =
            ({w : Mat 4 2 × E 2 | (2 : ℝ) ^ j * v₀ < f w}).indicator (fun _ => 1) := by
          funext w; by_cases h : (2 : ℝ) ^ j * v₀ < f w <;> simp [h]
        rw [heq]
        exact measurable_const.indicator hs
      exact measurable_const.mul h1
    have hinner_split (A : Mat 4 2) :
        (∫⁻ y, ENNReal.ofReal (f (A, y) ^ 2) ∂(ν A)) ≤
          ENNReal.ofReal v₀ * (∫⁻ y, ENNReal.ofReal (t ^ (-(2 : ℝ))) *
              ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A)) +
          ∑' j : ℕ, ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
            ν A {y | (2 : ℝ) ^ j * v₀ < f (A, y)} := by
      have hm1 : Measurable (fun y : E 2 => ENNReal.ofReal (v₀ * f (A, y))) :=
        (measurable_const.mul (hf_meas.comp
          (measurable_const.prodMk measurable_id))).ennreal_ofReal
      calc
        (∫⁻ y, ENNReal.ofReal (f (A, y) ^ 2) ∂(ν A))
            ≤ ∫⁻ y, (ENNReal.ofReal (v₀ * f (A, y)) +
              ∑' j : ℕ, ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
                (if (2 : ℝ) ^ j * v₀ < f (A, y) then 1 else 0)) ∂(ν A) :=
          lintegral_mono fun y => ag_dyadic_sq_split (hf_nn (A, y)) hv₀
        _ = (∫⁻ y, ENNReal.ofReal (v₀ * f (A, y)) ∂(ν A)) +
            ∫⁻ y, (∑' j : ℕ, ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
              (if (2 : ℝ) ^ j * v₀ < f (A, y) then 1 else 0)) ∂(ν A) :=
          lintegral_add_left hm1 _
        _ = ENNReal.ofReal v₀ * (∫⁻ y, ENNReal.ofReal (t ^ (-(2 : ℝ))) *
              ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A)) +
            ∑' j : ℕ, ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
              ν A {y | (2 : ℝ) ^ j * v₀ < f (A, y)} := by
          congr 1
          · simp_rw [hlin_eq]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          · have htm (j : ℕ) : Measurable (fun y : E 2 =>
                ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
                  (if (2 : ℝ) ^ j * v₀ < f (A, y) then (1 : ℝ≥0∞) else 0)) :=
              (hterm_meas j).comp (measurable_const.prodMk measurable_id)
            rw [lintegral_tsum (fun j => (htm j).aemeasurable)]
            refine tsum_congr fun j => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            have hsec : MeasurableSet {y : E 2 | (2 : ℝ) ^ j * v₀ < f (A, y)} :=
              measurableSet_lt measurable_const
                (hf_meas.comp (measurable_const.prodMk measurable_id))
            have heq : (fun y : E 2 =>
                if (2 : ℝ) ^ j * v₀ < f (A, y) then (1 : ℝ≥0∞) else 0) =
                ({y : E 2 | (2 : ℝ) ^ j * v₀ < f (A, y)}).indicator
                  (fun _ => 1) := by
              funext y; by_cases h : (2 : ℝ) ^ j * v₀ < f (A, y) <;> simp [h]
            rw [heq, lintegral_indicator hsec, lintegral_const,
              Measure.restrict_apply_univ, one_mul]
    have hreg : agRegular (fun A => ν A) (ENNReal.ofReal M_test) :=
      ⟨ENNReal.ofReal_lt_top, htest, fun _ hs => ν.measurable_coe hs⟩
    have hm_lin : Measurable (fun A : Mat 4 2 =>
        ENNReal.ofReal v₀ * ∫⁻ y, ENNReal.ofReal (t ^ (-(2 : ℝ))) *
          ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A)) :=
      measurable_const.mul (ag_expect_meas hreg
        (measurable_const.mul (ag_disk_meas_pair b t ρ (ag_cube_meas r k))))
    have hm_tail (j : ℕ) : Measurable (fun A : Mat 4 2 =>
        ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
          ν A {y | (2 : ℝ) ^ j * v₀ < f (A, y)}) := by
      have hs : MeasurableSet {w : Mat 4 2 × E 2 | (2 : ℝ) ^ j * v₀ < f w} :=
        measurableSet_lt measurable_const hf_meas
      have h1 : Measurable (fun A : Mat 4 2 =>
          ν A {y | (2 : ℝ) ^ j * v₀ < f (A, y)}) := by
        have heq : (fun A : Mat 4 2 => ν A {y | (2 : ℝ) ^ j * v₀ < f (A, y)}) =
            (fun A => ∫⁻ y, ({w : Mat 4 2 × E 2 | (2 : ℝ) ^ j * v₀ < f w}).indicator
              (fun _ => (1 : ℝ≥0∞)) (A, y) ∂(ν A)) := by
          funext A
          have hsec : MeasurableSet {y : E 2 | (2 : ℝ) ^ j * v₀ < f (A, y)} :=
            (measurable_const.prodMk measurable_id) hs
          change ν A {y | (2 : ℝ) ^ j * v₀ < f (A, y)} =
            ∫⁻ y, ({y : E 2 | (2 : ℝ) ^ j * v₀ < f (A, y)}).indicator
              (fun _ => (1 : ℝ≥0∞)) y ∂(ν A)
          rw [lintegral_indicator hsec, lintegral_const,
            Measure.restrict_apply_univ, one_mul]
        rw [heq]
        exact ag_expect_meas hreg (measurable_const.indicator hs)
      exact measurable_const.mul h1
    change (∫⁻ A in box 4 2 b, ∫⁻ y,
        ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
          (ρ (Q ∩ agProjectedDisk b t A y) * ρ (Q ∩ agProjectedDisk b t A y))
        ∂(ν A) ∂volume) ≤ _
    simp_rw [hsq_eq]
    calc
      (∫⁻ A in box 4 2 b, ∫⁻ y, ENNReal.ofReal (f (A, y) ^ 2) ∂(ν A) ∂volume)
          ≤ ∫⁻ A in box 4 2 b,
              (ENNReal.ofReal v₀ * (∫⁻ y, ENNReal.ofReal (t ^ (-(2 : ℝ))) *
                ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A)) +
              ∑' j : ℕ, ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
                ν A {y | (2 : ℝ) ^ j * v₀ < f (A, y)}) ∂volume :=
        lintegral_mono fun A => hinner_split A
      _ = ENNReal.ofReal v₀ * (∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal (t ^ (-(2 : ℝ))) *
              ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A) ∂volume) +
          ∑' j : ℕ, ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
            ∫⁻ A in box 4 2 b, ν A {y | (2 : ℝ) ^ j * v₀ < f (A, y)} ∂volume := by
        rw [lintegral_add_left hm_lin,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_tsum (fun j => (hm_tail j).aemeasurable)]
        congr 1
        refine tsum_congr fun j => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal v₀ * (∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal (t ^ (-(2 : ℝ))) *
              ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A) ∂volume) +
          ∑' j : ℕ, ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
            ENNReal.ofReal (2 * mQ * (A_Q / ((2 : ℝ) ^ j * v₀)) ^ p) :=
        add_le_add le_rfl (tsum_le_tsum fun j =>
          mul_le_mul_of_nonneg_left (htail j) bot_le)
      _ = ENNReal.ofReal v₀ * (∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal (t ^ (-(2 : ℝ))) *
              ρ (Q ∩ agProjectedDisk b t A y) ∂(ν A) ∂volume) +
          ENNReal.ofReal (8 * (1 - q)⁻¹ * mQ * A_Q ^ p * v₀ ^ (2 - p)) := by
        congr 1
        have hterm_eq (j : ℕ) :
            ENNReal.ofReal (4 * ((2 : ℝ) ^ j * v₀) ^ 2) *
              ENNReal.ofReal (2 * mQ * (A_Q / ((2 : ℝ) ^ j * v₀)) ^ p) =
              ENNReal.ofReal (8 * mQ * A_Q ^ p * v₀ ^ (2 - p)) *
                ENNReal.ofReal (q ^ j) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hv2 : v₀ ^ 2 * v₀ ^ (-p) = v₀ ^ (2 - p) := by
            rw [← Real.rpow_natCast v₀ 2, ← Real.rpow_add hv₀]
            congr 1
          have h2jp : ((2 : ℝ) ^ j) ^ 2 * ((2 : ℝ) ^ j) ^ (-p) = q ^ j := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ j) 2, ← Real.rpow_add h2j]
            unfold q
            rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (2 - p)) j,
              ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
          rw [Real.div_rpow hAQ.le (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity), Real.mul_rpow h2j.le hv₀.le]
          calc
            4 * ((2 : ℝ) ^ j * v₀) ^ 2 *
                (2 * mQ * (A_Q ^ p * (((2 : ℝ) ^ j) ^ (-p) * v₀ ^ (-p))))
                = 8 * mQ * A_Q ^ p * (v₀ ^ 2 * v₀ ^ (-p)) *
                  (((2 : ℝ) ^ j) ^ 2 * ((2 : ℝ) ^ j) ^ (-p)) := by ring
            _ = _ := by rw [hv2, h2jp]
        rw [tsum_congr hterm_eq, ENNReal.tsum_mul_left,
          ← ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hq0 j)
            (summable_geometric_of_lt_one hq0 hq1),
          tsum_geometric_of_lt_one hq0 hq1,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  have hsum_lin :
      (∑ k ∈ I, ∫⁻ A in box 4 2 b, ∫⁻ y,
        ENNReal.ofReal (t ^ (-(2 : ℝ))) *
          ρ (agCube r k ∩ agProjectedDisk b t A y) ∂(ν A) ∂volume) =
        ∫⁻ A in box 4 2 b, ∫⁻ y,
          ENNReal.ofReal (t ^ (-(2 : ℝ))) * ρ (agProjectedDisk b t A y)
            ∂(ν A) ∂volume := by
    have hreg : agRegular (fun A => ν A) (ENNReal.ofReal M_test) :=
      ⟨ENNReal.ofReal_lt_top, htest, fun _ hs => ν.measurable_coe hs⟩
    have hmA (k : AgIdx) : Measurable (fun A : Mat 4 2 =>
        ∫⁻ y, ENNReal.ofReal (t ^ (-(2 : ℝ))) *
          ρ (agCube r k ∩ agProjectedDisk b t A y) ∂(ν A)) :=
      ag_expect_meas hreg
        (measurable_const.mul (ag_disk_meas_pair b t ρ (ag_cube_meas r k)))
    rw [← lintegral_finsetSum I
      (f := fun k A => ∫⁻ y, ENNReal.ofReal (t ^ (-(2 : ℝ))) *
        ρ (agCube r k ∩ agProjectedDisk b t A y) ∂(ν A))
      (fun k _ => hmA k)]
    refine lintegral_congr fun A => ?_
    have hmY (k : AgIdx) : Measurable (fun y : E 2 =>
        ENNReal.ofReal (t ^ (-(2 : ℝ))) *
          ρ (agCube r k ∩ agProjectedDisk b t A y)) :=
      measurable_const.mul
        (ag_meas_snd_section (ag_disk_meas_pair b t ρ (ag_cube_meas r k)) A)
    rw [← lintegral_finsetSum I
      (f := fun k y => ENNReal.ofReal (t ^ (-(2 : ℝ))) *
        ρ (agCube r k ∩ agProjectedDisk b t A y))
      (fun k _ => hmY k)]
    refine lintegral_congr fun y => ?_
    rw [← Finset.mul_sum,
      ag_sum_cubes_measure (by linarith) hr ρ hsupp
        (ag_proj_disk_meas_set b t A y)]
  have hsum_m : (∑ k ∈ I, (ρ (agCube r k)).toReal) = m := by
    have hsum_e : (∑ k ∈ I, ρ (agCube r k)) = ρ univ := by
      have h := ag_sum_cubes_measure (by linarith) hr ρ hsupp MeasurableSet.univ
      simpa only [Set.inter_univ] using h
    rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top ρ _), hsum_e]
  have hterm2 :
      8 * (1 - q)⁻¹ * (r ^ (-s) * m) * A_Q ^ p * v₀ ^ (2 - p) ≤
        C_tail * τ ^ 2 * r ^ (0.22 : ℝ) * m := by
    have hexp : r ^ (-s) * (r ^ (s - 2)) ^ p * (r ^ (0.22 : ℝ)) ^ (2 - p) ≤
        r ^ (0.22 : ℝ) := by
      rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le,
        ← Real.rpow_add hr, ← Real.rpow_add hr]
      apply ag_pow_le hr hr1
      unfold p
      linarith
    have hτpow : τ ^ p * τ ^ (2 - p) = τ ^ 2 := by
      rw [← Real.rpow_add hτ, show p + (2 - p) = (2 : ℕ) by ring,
        Real.rpow_natCast]
    have hC2pow : C2 ^ p * C2 ^ (2 - p) = C2 ^ (2 : ℝ) := by
      rw [← Real.rpow_add hC2, show p + (2 - p) = 2 by ring]
    unfold A_Q v₀ C_tail
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC2.le hτ.le,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hτ.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC2.le]
    calc
      8 * (1 - q)⁻¹ * (r ^ (-s) * m) *
          (C2 ^ p * τ ^ p * (r ^ (s - 2)) ^ p) *
          ((2 : ℝ) ^ (2 - p) * C2 ^ (2 - p) * τ ^ (2 - p) *
            (r ^ (0.22 : ℝ)) ^ (2 - p))
          = (8 * (1 - q)⁻¹ * (2 : ℝ) ^ (2 - p) * (C2 ^ p * C2 ^ (2 - p))) *
            (τ ^ p * τ ^ (2 - p)) *
            (r ^ (-s) * (r ^ (s - 2)) ^ p * (r ^ (0.22 : ℝ)) ^ (2 - p)) * m := by
        ring
      _ = (8 * (1 - q)⁻¹ * (2 : ℝ) ^ (2 - p) * C2 ^ (2 : ℝ)) * τ ^ 2 *
            (r ^ (-s) * (r ^ (s - 2)) ^ p * (r ^ (0.22 : ℝ)) ^ (2 - p)) * m := by
        rw [hC2pow, hτpow]
      _ ≤ (8 * (1 - q)⁻¹ * (2 : ℝ) ^ (2 - p) * C2 ^ (2 : ℝ)) * τ ^ 2 *
            r ^ (0.22 : ℝ) * m := by
        have h1q : 0 < 1 - q := sub_pos.mpr hq1
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by positivity)) ENNReal.toReal_nonneg
  calc
    (∑ k ∈ I, ∫⁻ A in box 4 2 b, ∫⁻ y,
        ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
          (ρ (agCube r k ∩ agProjectedDisk b t A y) *
            ρ (agCube r k ∩ agProjectedDisk b t A y))
        ∂(ν A) ∂volume)
        ≤ ∑ k ∈ I, (ENNReal.ofReal v₀ *
            (∫⁻ A in box 4 2 b, ∫⁻ y,
              ENNReal.ofReal (t ^ (-(2 : ℝ))) *
                ρ (agCube r k ∩ agProjectedDisk b t A y) ∂(ν A) ∂volume) +
          ENNReal.ofReal (8 * (1 - q)⁻¹ * (r ^ (-s) * (ρ (agCube r k)).toReal) *
            A_Q ^ p * v₀ ^ (2 - p))) :=
      Finset.sum_le_sum fun k _ => hcube k
    _ = ENNReal.ofReal v₀ *
          (∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal (t ^ (-(2 : ℝ))) * ρ (agProjectedDisk b t A y)
              ∂(ν A) ∂volume) +
        ENNReal.ofReal (8 * (1 - q)⁻¹ * (r ^ (-s) * m) *
          A_Q ^ p * v₀ ^ (2 - p)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_lin]
      congr 1
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (by positivity) ENNReal.toReal_nonneg))
          (by positivity)) (by positivity))]
      congr 1
      calc
        ∑ k ∈ I, 8 * (1 - q)⁻¹ * (r ^ (-s) * (ρ (agCube r k)).toReal) *
            A_Q ^ p * v₀ ^ (2 - p)
            = 8 * (1 - q)⁻¹ * (r ^ (-s) * (∑ k ∈ I, (ρ (agCube r k)).toReal)) *
              A_Q ^ p * v₀ ^ (2 - p) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by rw [hsum_m]
    _ ≤ ENNReal.ofReal v₀ * ENNReal.ofReal (C1 * τ * (m + n)) +
        ENNReal.ofReal (C_tail * τ ^ 2 * r ^ (0.22 : ℝ) * m) :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (hfm ρ ν hsupp hball hzero htest t ht ht1 hT1) bot_le)
        (ENNReal.ofReal_le_ofReal hterm2)
    _ ≤ ENNReal.ofReal ((2 * C2 * C1 + C_tail) * τ ^ 2 *
        r ^ (0.22 : ℝ) * (m + n)) := by
      rw [← ENNReal.ofReal_mul hv₀.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold v₀
      nlinarith [ENNReal.toReal_nonneg (a := ∫⁻ A in box 4 2 b, ν A univ ∂volume),
        mul_nonneg (mul_nonneg hCt.le (sq_nonneg τ))
          (Real.rpow_nonneg hr.le (0.22 : ℝ))]

private lemma ag_near_cube_bound {R b C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ t r : ℝ, 0 < t → t ≤ 1 →
          (1 + 4 * b) * t ^ (0.99999 : ℝ) ≤ r → r ≤ 1 →
          let m := (ρ univ).toReal
          let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
          (∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              ((ρ.restrict (agProjectedDisk b t A y)).prod
                (ρ.restrict (agProjectedDisk b t A y)))
                {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}
              ∂(ν A) ∂volume) ≤
            ENNReal.ofReal (C * (t ^ (-(0.0011 : ℝ))) ^ 2 *
              r ^ (0.22 : ℝ) * (m + n)) := by
  obtain ⟨C, hC, hsq⟩ := ag_grid_sq_sum hR hb hCb hMt hs_lo hs_hi
  refine ⟨729 * C, by positivity, ?_⟩
  intro ρ _ ν _ hsupp hball hzero htest t r ht ht1 hTr hr1
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hTr
  let I := agGridBox (⌈R / r⌉ + 1)
  have hreg : agRegular (fun A => ν A) (ENNReal.ofReal M_test) :=
    ⟨ENNReal.ofReal_lt_top, htest, fun _ hs => ν.measurable_coe hs⟩
  have hterm_meas (k : AgIdx) : Measurable (fun p : Mat 4 2 × E 2 =>
      ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
        (ρ (agCube r k ∩ agProjectedDisk b t p.1 p.2) *
          ρ (agCube r k ∩ agProjectedDisk b t p.1 p.2))) :=
    measurable_const.mul ((ag_disk_meas_pair b t ρ (ag_cube_meas r k)).mul
      (ag_disk_meas_pair b t ρ (ag_cube_meas r k)))
  calc
    (∫⁻ A in box 4 2 b, ∫⁻ y,
        ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
          ((ρ.restrict (agProjectedDisk b t A y)).prod
            (ρ.restrict (agProjectedDisk b t A y)))
            {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}
          ∂(ν A) ∂volume)
        ≤ ∫⁻ A in box 4 2 b, ∫⁻ y,
          ENNReal.ofReal (729 : ℝ) *
            (∑ k ∈ I, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              (ρ (agCube r k ∩ agProjectedDisk b t A y) *
                ρ (agCube r k ∩ agProjectedDisk b t A y)))
          ∂(ν A) ∂volume := by
      refine lintegral_mono fun A => lintegral_mono fun y => ?_
      have hsupp' : (ρ.restrict (agProjectedDisk b t A y))
          (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 :=
        le_antisymm ((Measure.restrict_le_self _).trans hsupp.le) bot_le
      have hnear := ag_pair_near_le_sum_sq (by linarith) hr
        (ρ.restrict (agProjectedDisk b t A y)) hsupp'
      calc
        _ ≤ ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ENNReal.ofReal (729 : ℝ) *
              ∑ k ∈ I, (ρ.restrict (agProjectedDisk b t A y)) (agCube r k) *
                (ρ.restrict (agProjectedDisk b t A y)) (agCube r k)) :=
          mul_le_mul_of_nonneg_left hnear bot_le
        _ = ENNReal.ofReal (729 : ℝ) *
            (∑ k ∈ I, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              (ρ (agCube r k ∩ agProjectedDisk b t A y) *
                ρ (agCube r k ∩ agProjectedDisk b t A y))) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Measure.restrict_apply (ag_cube_meas r k)]
    _ = ENNReal.ofReal (729 : ℝ) *
        (∑ k ∈ I, ∫⁻ A in box 4 2 b, ∫⁻ y,
          ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ρ (agCube r k ∩ agProjectedDisk b t A y) *
              ρ (agCube r k ∩ agProjectedDisk b t A y))
          ∂(ν A) ∂volume) := by
      have hinner (A : Mat 4 2) :
          (∫⁻ y, ENNReal.ofReal (729 : ℝ) *
              (∑ k ∈ I, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                (ρ (agCube r k ∩ agProjectedDisk b t A y) *
                  ρ (agCube r k ∩ agProjectedDisk b t A y))) ∂(ν A)) =
            ENNReal.ofReal (729 : ℝ) *
              ∑ k ∈ I, ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                (ρ (agCube r k ∩ agProjectedDisk b t A y) *
                  ρ (agCube r k ∩ agProjectedDisk b t A y)) ∂(ν A) := by
        have hmY (k : AgIdx) : Measurable (fun y : E 2 =>
            ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              (ρ (agCube r k ∩ agProjectedDisk b t A y) *
                ρ (agCube r k ∩ agProjectedDisk b t A y))) :=
          ag_meas_snd_section (hterm_meas k) A
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum I
            (f := fun k y => ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              (ρ (agCube r k ∩ agProjectedDisk b t A y) *
                ρ (agCube r k ∩ agProjectedDisk b t A y)))
            (fun k _ => hmY k)]
      simp_rw [hinner]
      have hmA (k : AgIdx) : Measurable (fun A : Mat 4 2 =>
          ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ρ (agCube r k ∩ agProjectedDisk b t A y) *
              ρ (agCube r k ∩ agProjectedDisk b t A y)) ∂(ν A)) :=
        ag_expect_meas hreg (hterm_meas k)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum I
          (f := fun k A => ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ρ (agCube r k ∩ agProjectedDisk b t A y) *
              ρ (agCube r k ∩ agProjectedDisk b t A y)) ∂(ν A))
          (fun k _ => hmA k)]
    _ ≤ ENNReal.ofReal (729 : ℝ) *
        ENNReal.ofReal (C * (t ^ (-(0.0011 : ℝ))) ^ 2 * r ^ (0.22 : ℝ) *
          ((ρ univ).toReal + (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal)) :=
      mul_le_mul_of_nonneg_left
        (hsq ρ ν hsupp hball hzero htest t r ht ht1 hTr hr1) bot_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring

private lemma ag_total_sq_bound {R b C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 → (1 + 4 * b) * t ^ (0.99999 : ℝ) ≤ 1 →
          let m := (ρ univ).toReal
          let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
          (∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              (ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y))
              ∂(ν A) ∂volume) ≤
            ENNReal.ofReal (C * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n)) := by
  obtain ⟨C, hC, hsq⟩ := ag_grid_sq_sum hR hb hCb hMt hs_lo hs_hi
  let I := agGridBox (⌈R / 1⌉ + 1)
  have hcard : 0 < (I.card : ℝ) := by
    have hce : (0 : ℤ) ≤ ⌈R / 1⌉ + 1 := by
      have : (0 : ℝ) ≤ (⌈R / 1⌉ : ℝ) := by
        linarith [Int.le_ceil (R / 1)]
      have : (0 : ℤ) ≤ ⌈R / 1⌉ := (Int.cast_le (R := ℝ)).mp (by simpa)
      omega
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, ag_zero_mem_gridBox hce⟩)
  refine ⟨(I.card : ℝ) * C, mul_pos hcard hC, ?_⟩
  intro ρ _ ν _ hsupp hball hzero htest t ht ht1 hT1
  have hreg : agRegular (fun A => ν A) (ENNReal.ofReal M_test) :=
    ⟨ENNReal.ofReal_lt_top, htest, fun _ hs => ν.measurable_coe hs⟩
  have hterm_meas (k : AgIdx) : Measurable (fun p : Mat 4 2 × E 2 =>
      ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
        (ρ (agCube 1 k ∩ agProjectedDisk b t p.1 p.2) *
          ρ (agCube 1 k ∩ agProjectedDisk b t p.1 p.2))) :=
    measurable_const.mul ((ag_disk_meas_pair b t ρ (ag_cube_meas 1 k)).mul
      (ag_disk_meas_pair b t ρ (ag_cube_meas 1 k)))
  have hcs (A : Mat 4 2) (y : E 2) :
      ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y) ≤
        ENNReal.ofReal (I.card : ℝ) *
          ∑ k ∈ I, ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
            ρ (agCube 1 k ∩ agProjectedDisk b t A y) := by
    rw [← ag_sum_cubes_measure (by linarith) zero_lt_one ρ hsupp
      (ag_proj_disk_meas_set b t A y)]
    let a : AgIdx → ℝ := fun k => (ρ (agCube 1 k ∩ agProjectedDisk b t A y)).toReal
    have ha (k : AgIdx) : ENNReal.ofReal (a k) =
        ρ (agCube 1 k ∩ agProjectedDisk b t A y) :=
      ENNReal.ofReal_toReal (measure_ne_top ρ _)
    have hsum_eq : (∑ k ∈ I, ρ (agCube 1 k ∩ agProjectedDisk b t A y)) =
        ENNReal.ofReal (∑ k ∈ I, a k) := by
      simp_rw [← ha]
      exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).symm
    have hsq_eq : (∑ k ∈ I, ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
          ρ (agCube 1 k ∩ agProjectedDisk b t A y)) =
        ENNReal.ofReal (∑ k ∈ I, a k ^ 2) := by
      have h1 (k : AgIdx) : ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
          ρ (agCube 1 k ∩ agProjectedDisk b t A y) = ENNReal.ofReal (a k ^ 2) := by
        rw [← ha k, sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      simp_rw [h1]
      exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)).symm
    rw [hsum_eq, hsq_eq,
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul hcard.le]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq]
    simpa [one_mul, sq] using
      (sq_sum_le_card_mul_sum_sq (s := I) (f := a))
  calc
    (∫⁻ A in box 4 2 b, ∫⁻ y,
        ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
          (ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y))
          ∂(ν A) ∂volume)
        ≤ ∫⁻ A in box 4 2 b, ∫⁻ y,
          ENNReal.ofReal (I.card : ℝ) *
            ∑ k ∈ I, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              (ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
                ρ (agCube 1 k ∩ agProjectedDisk b t A y))
          ∂(ν A) ∂volume := by
      refine lintegral_mono fun A => lintegral_mono fun y => ?_
      calc
        _ ≤ ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ENNReal.ofReal (I.card : ℝ) *
              ∑ k ∈ I, ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
                ρ (agCube 1 k ∩ agProjectedDisk b t A y)) :=
          mul_le_mul_of_nonneg_left (hcs A y) bot_le
        _ = _ := by rw [mul_left_comm, Finset.mul_sum]
    _ = ENNReal.ofReal (I.card : ℝ) *
        ∑ k ∈ I, ∫⁻ A in box 4 2 b, ∫⁻ y,
          ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
              ρ (agCube 1 k ∩ agProjectedDisk b t A y))
          ∂(ν A) ∂volume := by
      have hinner (A : Mat 4 2) :
          (∫⁻ y, ENNReal.ofReal (I.card : ℝ) *
              ∑ k ∈ I, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                (ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
                  ρ (agCube 1 k ∩ agProjectedDisk b t A y)) ∂(ν A)) =
            ENNReal.ofReal (I.card : ℝ) *
              ∑ k ∈ I, ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                (ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
                  ρ (agCube 1 k ∩ agProjectedDisk b t A y)) ∂(ν A) := by
        have hmY (k : AgIdx) : Measurable (fun y : E 2 =>
            ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              (ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
                ρ (agCube 1 k ∩ agProjectedDisk b t A y))) :=
          ag_meas_snd_section (hterm_meas k) A
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum I
            (f := fun k y => ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              (ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
                ρ (agCube 1 k ∩ agProjectedDisk b t A y)))
            (fun k _ => hmY k)]
      simp_rw [hinner]
      have hmA (k : AgIdx) : Measurable (fun A : Mat 4 2 =>
          ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
              ρ (agCube 1 k ∩ agProjectedDisk b t A y)) ∂(ν A)) :=
        ag_expect_meas hreg (hterm_meas k)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum I
          (f := fun k A => ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ρ (agCube 1 k ∩ agProjectedDisk b t A y) *
              ρ (agCube 1 k ∩ agProjectedDisk b t A y)) ∂(ν A))
          (fun k _ => hmA k)]
    _ ≤ ENNReal.ofReal (I.card : ℝ) *
        ENNReal.ofReal (C * (t ^ (-(0.0011 : ℝ))) ^ 2 *
          (1 : ℝ) ^ (0.22 : ℝ) *
          ((ρ univ).toReal + (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal)) :=
      mul_le_mul_of_nonneg_left
        (hsq ρ ν hsupp hball hzero htest t 1 ht ht1 hT1 le_rfl) bot_le
    _ = _ := by
      rw [Real.one_rpow, mul_one, ← ENNReal.ofReal_mul hcard.le]
      congr 1; ring

private lemma ag_dyadic_min_sum {s t : ℝ} (hs_lo : 3.498 ≤ s)
    (ht : 0 < t) (ht1 : t ≤ 1) (N : ℕ) :
    (∑ k ∈ Finset.range N,
      min (((2 : ℝ)⁻¹ ^ k) ^ (-(0.78 : ℝ)))
          (t ^ (-(2 : ℝ)) * ((2 : ℝ)⁻¹ ^ k) ^ (s - 1))) ≤
      6 * t ^ (-(0.476 : ℝ)) := by
  have hs0 : 0 < s - 0.22 := by linarith
  let rstar := t ^ (2 / (s - 0.22))
  have hrstar : 0 < rstar := by unfold rstar; positivity
  have hrstar1 : rstar ≤ 1 := Real.rpow_le_one ht.le ht1 (by positivity)
  have hval1 : rstar ^ (-(0.78 : ℝ)) = t ^ (-(1.56 : ℝ) / (s - 0.22)) := by
    unfold rstar
    rw [← Real.rpow_mul ht.le]
    congr 1; ring
  have hval2 : t ^ (-(2 : ℝ)) * rstar ^ (s - 1) =
      t ^ (-(1.56 : ℝ) / (s - 0.22)) := by
    unfold rstar
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1
    have hne : s - 0.22 ≠ 0 := hs0.ne'
    field_simp
    ring
  have hexp_le : t ^ (-(1.56 : ℝ) / (s - 0.22)) ≤ t ^ (-(0.476 : ℝ)) := by
    apply ag_pow_le ht ht1
    rw [le_div_iff₀ hs0]
    linarith
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < rstar := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt rstar⁻¹ (by norm_num : (1 : ℝ) < 2)
    refine ⟨m, ?_⟩
    rw [inv_pow]
    exact (inv_lt_comm₀ hrstar (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hm
  classical
  let m := Nat.find hex
  have hm_lt : (2 : ℝ)⁻¹ ^ m < rstar := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hm_lt
    linarith
  obtain ⟨k0, hk0_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk0_ge : rstar ≤ (2 : ℝ)⁻¹ ^ k0 :=
    le_of_not_gt (Nat.find_min hex (show k0 < m by omega))
  have hk0_lt : (2 : ℝ)⁻¹ ^ (k0 + 1) < rstar := by
    rw [← Nat.succ_eq_add_one, ← hk0_eq]
    exact hm_lt
  have h2pow : (2 : ℝ) ^ (-(0.78 : ℝ)) ≤ 3 / 4 := by
    have h1 : (2 : ℝ) ^ (-(0.78 : ℝ)) ≤ (2 : ℝ) ^ (-(0.5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hsq : ((2 : ℝ) ^ (-(0.5 : ℝ))) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : (2 : ℝ) ^ (-(0.5 : ℝ)) ≤ 3 / 4 := by
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(0.5 : ℝ)), hsq]
    exact h1.trans h2
  have hgeom (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
      (∑ j ∈ Finset.range n, q ^ j) ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq1.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hne1 : q - 1 ≠ 0 := by linarith
    have hne2 : 1 - q ≠ 0 := h1q.ne'
    have heq : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
      field_simp; ring
    rw [heq, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) h1q.le
  let f : ℕ → ℝ := fun k =>
    min (((2 : ℝ)⁻¹ ^ k) ^ (-(0.78 : ℝ)))
        (t ^ (-(2 : ℝ)) * ((2 : ℝ)⁻¹ ^ k) ^ (s - 1))
  have hf_nn (k : ℕ) : 0 ≤ f k := le_min (by positivity) (by positivity)
  have hsplit : (∑ k ∈ Finset.range N, f k) =
      (∑ k ∈ (Finset.range N).filter (· ≤ k0), f k) +
      (∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ k0), f k) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range N) (· ≤ k0) f).symm
  have hpart1 :
      (∑ k ∈ (Finset.range N).filter (· ≤ k0), f k) ≤
        4 * rstar ^ (-(0.78 : ℝ)) := by
    have hsub : (Finset.range N).filter (· ≤ k0) ⊆ Finset.range (k0 + 1) := by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
    calc
      (∑ k ∈ (Finset.range N).filter (· ≤ k0), f k)
          ≤ ∑ k ∈ Finset.range (k0 + 1), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf_nn k)
      _ ≤ ∑ k ∈ Finset.range (k0 + 1),
            rstar ^ (-(0.78 : ℝ)) * (3 / 4 : ℝ) ^ (k0 - k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkk0 : k ≤ k0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow_ge : (2 : ℝ) ^ (k0 - k) * rstar ≤ (2 : ℝ)⁻¹ ^ k := by
          calc
            (2 : ℝ) ^ (k0 - k) * rstar
                ≤ (2 : ℝ) ^ (k0 - k) * (2 : ℝ)⁻¹ ^ k0 :=
              mul_le_mul_of_nonneg_left hk0_ge (by positivity)
            _ = (2 : ℝ)⁻¹ ^ k := by
              have hk0_split : (2 : ℝ)⁻¹ ^ k0 = (2 : ℝ)⁻¹ ^ (k0 - k) * (2 : ℝ)⁻¹ ^ k := by
                rw [← pow_add, Nat.sub_add_cancel hkk0]
              rw [hk0_split, ← mul_assoc, ← mul_pow,
                mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
        have hrpow_swap : ((2 : ℝ) ^ (k0 - k)) ^ (-(0.78 : ℝ)) =
            ((2 : ℝ) ^ (-(0.78 : ℝ))) ^ (k0 - k) := by
          rw [← Real.rpow_natCast (2 : ℝ) (k0 - k), ← Real.rpow_mul (by norm_num),
            mul_comm ((k0 - k : ℕ) : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
        refine (min_le_left _ _).trans ?_
        calc
          ((2 : ℝ)⁻¹ ^ k) ^ (-(0.78 : ℝ))
              ≤ ((2 : ℝ) ^ (k0 - k) * rstar) ^ (-(0.78 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hpow_ge (by norm_num)
          _ = rstar ^ (-(0.78 : ℝ)) *
              ((2 : ℝ) ^ (-(0.78 : ℝ))) ^ (k0 - k) := by
            rw [Real.mul_rpow (by positivity) hrstar.le, hrpow_swap, mul_comm]
          _ ≤ rstar ^ (-(0.78 : ℝ)) * (3 / 4 : ℝ) ^ (k0 - k) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h2pow _) (by positivity)
      _ = rstar ^ (-(0.78 : ℝ)) *
            ∑ k ∈ Finset.range (k0 + 1), (3 / 4 : ℝ) ^ (k0 - k) :=
        (Finset.mul_sum _ _ _).symm
      _ = rstar ^ (-(0.78 : ℝ)) *
            ∑ j ∈ Finset.range (k0 + 1), (3 / 4 : ℝ) ^ j := by
        congr 1
        simpa [Nat.succ_sub_succ_eq_sub] using
          (Finset.sum_range_reflect (fun j => (3 / 4 : ℝ) ^ j) (k0 + 1))
      _ ≤ rstar ^ (-(0.78 : ℝ)) * (1 - (3 / 4 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (hgeom (3 / 4) (by norm_num) (by norm_num) (k0 + 1)) (by positivity)
      _ = 4 * rstar ^ (-(0.78 : ℝ)) := by ring
  have hpart2 :
      (∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ k0), f k) ≤
        2 * (t ^ (-(2 : ℝ)) * rstar ^ (s - 1)) := by
    have hsub : (Finset.range N).filter (fun k => ¬ k ≤ k0) ⊆
        (Finset.range N).image (fun j => k0 + 1 + j) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkN, hkgt⟩
      have hklt : k < N := Finset.mem_range.mp hkN
      have hlt : k0 < k := lt_of_not_ge hkgt
      refine Finset.mem_image.mpr ⟨k - (k0 + 1), ?_, by omega⟩
      exact Finset.mem_range.mpr (by omega)
    calc
      (∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ k0), f k)
          ≤ ∑ k ∈ (Finset.range N).image (fun j => k0 + 1 + j), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf_nn k)
      _ = ∑ j ∈ Finset.range N, f (k0 + 1 + j) :=
        Finset.sum_image (fun a _ b _ hab => by omega)
      _ ≤ ∑ j ∈ Finset.range N,
            (t ^ (-(2 : ℝ)) * rstar ^ (s - 1)) * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (min_le_right _ _).trans ?_
        have hpow_le : (2 : ℝ)⁻¹ ^ (k0 + 1 + j) ≤ rstar * (2 : ℝ)⁻¹ ^ j := by
          rw [pow_add]
          exact mul_le_mul_of_nonneg_right hk0_lt.le (by positivity)
        have hhalf : ((2 : ℝ)⁻¹ : ℝ) ^ (s - 1) ≤ 1 / 2 := by
          calc
            ((2 : ℝ)⁻¹ : ℝ) ^ (s - 1) ≤ ((2 : ℝ)⁻¹ : ℝ) ^ (1 : ℝ) :=
              ag_pow_le (by norm_num) (by norm_num) (by linarith)
            _ = 1 / 2 := by rw [Real.rpow_one]; norm_num
        have hrpow_swap : ((2 : ℝ)⁻¹ ^ j) ^ (s - 1) =
            (((2 : ℝ)⁻¹ : ℝ) ^ (s - 1)) ^ j := by
          rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) j, ← Real.rpow_mul (by norm_num),
            mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
        calc
          t ^ (-(2 : ℝ)) * ((2 : ℝ)⁻¹ ^ (k0 + 1 + j)) ^ (s - 1)
              ≤ t ^ (-(2 : ℝ)) * (rstar * (2 : ℝ)⁻¹ ^ j) ^ (s - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hpow_le (by linarith))
              (by positivity)
          _ = (t ^ (-(2 : ℝ)) * rstar ^ (s - 1)) *
              (((2 : ℝ)⁻¹ : ℝ) ^ (s - 1)) ^ j := by
            rw [Real.mul_rpow hrstar.le (by positivity), hrpow_swap, mul_assoc]
          _ ≤ (t ^ (-(2 : ℝ)) * rstar ^ (s - 1)) * (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hhalf j) (by positivity)
      _ = (t ^ (-(2 : ℝ)) * rstar ^ (s - 1)) *
            ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (t ^ (-(2 : ℝ)) * rstar ^ (s - 1)) * (1 - (1 / 2 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (hgeom (1 / 2) (by norm_num) (by norm_num) N) (by positivity)
      _ = 2 * (t ^ (-(2 : ℝ)) * rstar ^ (s - 1)) := by ring
  calc
    (∑ k ∈ Finset.range N, f k)
        ≤ 4 * rstar ^ (-(0.78 : ℝ)) + 2 * (t ^ (-(2 : ℝ)) * rstar ^ (s - 1)) := by
      rw [hsplit]; exact add_le_add hpart1 hpart2
    _ = 6 * t ^ (-(1.56 : ℝ) / (s - 0.22)) := by
      rw [hval1, hval2]; ring
    _ ≤ 6 * t ^ (-(0.476 : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_le (by norm_num)

private lemma ag_prod_restrict {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    (μ.restrict s).prod (μ.restrict s) = (μ.prod μ).restrict (s ×ˢ s) := by
  ext t ht
  rw [Measure.prod_apply ht, Measure.restrict_apply ht,
    Measure.prod_apply (ht.inter (hs.prod hs)),
    ← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx,
      Measure.restrict_apply (measurable_prodMk_left ht)]
    congr 1
    ext y
    simp [hx]
  · rw [Set.indicator_of_notMem hx]
    have hempty : Prod.mk x ⁻¹' (t ∩ s ×ˢ s) = ∅ := by
      ext y; simp [hx]
    rw [hempty, measure_empty]

private lemma ag_height_energy_bound {R b M_src C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hMs : 0 < M_src) (hCb : 0 < C_ball)
    (hMt : 0 < M_test) (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        ρ univ ≤ ENNReal.ofReal M_src →
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
          (∫⁻ A : Mat 4 2, ∫⁻ y,
            agHeightEnergy t (ρ.restrict (agProjectedDisk b t A y))
              ∂ν A ∂volume) ≤
            ENNReal.ofReal (K * t ^ (-(0.479 : ℝ))) *
              (ρ univ + ∫⁻ A in box 4 2 b, ν A univ ∂volume) := by
  obtain ⟨CB, hCB, hball_near⟩ := ag_near_ball_bound hR hb hCb hMt hs_lo hs_hi
  obtain ⟨CQ, hCQ, hcube_near⟩ := ag_near_cube_bound hR hb hCb hMt hs_lo hs_hi
  obtain ⟨CT, hCT, htot_sq⟩ := ag_total_sq_bound hR hb hCb hMt hs_lo hs_hi
  let B := 4 * (1 + 4 * b)
  have hB : 0 < B := by unfold B; positivity
  let K_large := (B ^ 2) ^ 6 * M_src * agTestMass b M_test + 1
  have hKl : 0 < K_large := by
    unfold K_large
    have hN := ag_test_mass_nonneg (b := b) hMt
    positivity
  let C_near := max CB CQ
  have hCn : 0 < C_near := lt_of_lt_of_le hCB (le_max_left _ _)
  let K_small := CB * B ^ s + 2 * (1 + 6 * b) * (12 * C_near + CT)
  have hKs : 0 < K_small := by unfold K_small; positivity
  refine ⟨max K_large K_small, lt_of_lt_of_le hKl (le_max_left _ _), ?_⟩
  intro ρ _ ν _ hsupp hmass hball hzero htest t ht ht1
  have hbox_eq :
      (∫⁻ A : Mat 4 2, ∫⁻ y,
        agHeightEnergy t (ρ.restrict (agProjectedDisk b t A y))
          ∂ν A ∂volume) =
        ∫⁻ A in box 4 2 b, ∫⁻ y,
          agHeightEnergy t (ρ.restrict (agProjectedDisk b t A y))
            ∂ν A ∂volume := by
    have hbox_meas : MeasurableSet (box 4 2 b) := by
      have heq : box 4 2 b =
          ⋂ i : Fin 2, ⋂ j : Fin 4, {A : Mat 4 2 | |A i j| ≤ b} := by
        ext A; simp [box]
      rw [heq]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      exact measurableSet_le
        (((measurable_pi_apply j).comp (measurable_pi_apply i)).abs)
        measurable_const
    rw [← lintegral_indicator hbox_meas]
    refine lintegral_congr fun A => ?_
    by_cases hA : A ∈ box 4 2 b
    · rw [Set.indicator_of_mem hA]
    · rw [Set.indicator_of_notMem hA, hzero A hA, lintegral_zero_measure]
  rw [hbox_eq]
  have hnu_mass : (∫⁻ A in box 4 2 b, ν A univ ∂volume) ≤
      ENNReal.ofReal (agTestMass b M_test) := by
    calc
      (∫⁻ A in box 4 2 b, ν A univ ∂volume)
          ≤ ∫⁻ _A in box 4 2 b, ENNReal.ofReal M_test ∂volume :=
        lintegral_mono htest
      _ = ENNReal.ofReal (agTestMass b M_test) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        unfold agTestMass
        rw [ENNReal.ofReal_mul hMt.le,
          ENNReal.ofReal_toReal (ag_box_finite hb).ne]
  have hnu_fin : (∫⁻ A in box 4 2 b, ν A univ ∂volume) ≠ ⊤ :=
    (lt_of_le_of_lt hnu_mass ENNReal.ofReal_lt_top).ne
  let T := (1 + 4 * b) * t ^ (0.99999 : ℝ)
  have hT : 0 < T := by unfold T; positivity
  by_cases hT4 : 4 * T ≤ 1
  · have hT1 : T ≤ 1 := by linarith
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 : ℝ)⁻¹ ^ N ≤ 4 * T := by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 * T)⁻¹ (by norm_num : (1 : ℝ) < 2)
      refine ⟨N, ?_⟩
      rw [inv_pow]
      exact ((inv_lt_comm₀ (by positivity) (by positivity)).mp hN).le
    let S := (Finset.range N).filter (fun k => T ≤ (2 : ℝ)⁻¹ ^ k)
    let m := (ρ univ).toReal
    let n := (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal
    have hmn_eq : ENNReal.ofReal (m + n) =
        ρ univ + ∫⁻ A in box 4 2 b, ν A univ ∂volume := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top ρ _),
        ENNReal.ofReal_toReal hnu_fin]
    have hnear_meas (r : ℝ) : Measurable (fun p : Mat 4 2 × E 2 =>
        ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
          ((ρ.restrict (agProjectedDisk b t p.1 p.2)).prod
            (ρ.restrict (agProjectedDisk b t p.1 p.2)))
            {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}) := by
      let W : Set ((Mat 4 2 × E 2) × (Z 4 2 × Z 4 2)) :=
        {q | ‖q.2.1 - q.2.2‖ ≤ r ∧
             ‖PA q.1.1 q.2.1 - q.1.2‖ ≤ T ∧
             ‖PA q.1.1 q.2.2 - q.1.2‖ ≤ T}
      have hW : MeasurableSet W := by
        have h1 : MeasurableSet {q : (Mat 4 2 × E 2) × (Z 4 2 × Z 4 2) |
            ‖q.2.1 - q.2.2‖ ≤ r} :=
          measurableSet_le (measurable_snd.fst.sub measurable_snd.snd).norm
            measurable_const
        have hp1 : Measurable (fun q : (Mat 4 2 × E 2) × (Z 4 2 × Z 4 2) =>
            PA q.1.1 q.2.1) :=
          ag_pa_four_cont.measurable.comp
            (measurable_fst.fst.prodMk measurable_snd.fst)
        have hp2 : Measurable (fun q : (Mat 4 2 × E 2) × (Z 4 2 × Z 4 2) =>
            PA q.1.1 q.2.2) :=
          ag_pa_four_cont.measurable.comp
            (measurable_fst.fst.prodMk measurable_snd.snd)
        have h2 : MeasurableSet {q : (Mat 4 2 × E 2) × (Z 4 2 × Z 4 2) |
            ‖PA q.1.1 q.2.1 - q.1.2‖ ≤ T} :=
          measurableSet_le (hp1.sub measurable_fst.snd).norm measurable_const
        have h3 : MeasurableSet {q : (Mat 4 2 × E 2) × (Z 4 2 × Z 4 2) |
            ‖PA q.1.1 q.2.2 - q.1.2‖ ≤ T} :=
          measurableSet_le (hp2.sub measurable_fst.snd).norm measurable_const
        exact h1.inter (h2.inter h3)
      have he : (fun p : Mat 4 2 × E 2 =>
          ((ρ.restrict (agProjectedDisk b t p.1 p.2)).prod
            (ρ.restrict (agProjectedDisk b t p.1 p.2)))
            {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}) =
          (fun p => ∫⁻ w, W.indicator (fun _ => (1 : ℝ≥0∞)) (p, w) ∂(ρ.prod ρ)) := by
        funext p
        have hD := ag_proj_disk_meas_set b t p.1 p.2
        have hr_meas : MeasurableSet {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} :=
          measurableSet_le (measurable_fst.sub measurable_snd).norm
            measurable_const
        rw [ag_prod_restrict ρ hD, Measure.restrict_apply hr_meas]
        have hsec : {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} ∩
            (agProjectedDisk b t p.1 p.2 ×ˢ agProjectedDisk b t p.1 p.2) =
            {w | (p, w) ∈ W} := by
          ext ⟨x, x'⟩; simp [W, agProjectedDisk, T]
        have hsec_m : MeasurableSet {w : Z 4 2 × Z 4 2 | (p, w) ∈ W} :=
          (measurable_const.prodMk measurable_id) hW
        rw [hsec]
        change (ρ.prod ρ) {w | (p, w) ∈ W} =
          ∫⁻ w, ({w | (p, w) ∈ W}).indicator (fun _ => (1 : ℝ≥0∞)) w ∂(ρ.prod ρ)
        rw [lintegral_indicator hsec_m, lintegral_const,
          Measure.restrict_apply_univ, one_mul]
      have hm1 : Measurable (fun p : Mat 4 2 × E 2 =>
          ((ρ.restrict (agProjectedDisk b t p.1 p.2)).prod
            (ρ.restrict (agProjectedDisk b t p.1 p.2)))
            {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}) := by
        rw [he]
        exact (measurable_const.indicator hW).lintegral_prod_right'
      exact measurable_const.mul hm1
    have hpt (A : Mat 4 2) (hA : A ∈ box 4 2 b) (y : E 2) :
        agHeightEnergy t (ρ.restrict (agProjectedDisk b t A y)) ≤
          ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
            (ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              ((ρ.restrict (agProjectedDisk b t A y)).prod
                (ρ.restrict (agProjectedDisk b t A y)))
                {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T}) +
          ENNReal.ofReal (2 * (1 + 6 * b)) *
            ((∑ k ∈ S, ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                (ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                  ((ρ.restrict (agProjectedDisk b t A y)).prod
                    (ρ.restrict (agProjectedDisk b t A y)))
                    {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k})) +
              ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                (ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y))) := by
      let μ := ρ.restrict (agProjectedDisk b t A y)
      have hD := ag_proj_disk_meas_set b t A y
      have hae : ∀ᵐ w ∂(μ.prod μ),
          w.1 ∈ agProjectedDisk b t A y ∧ w.2 ∈ agProjectedDisk b t A y := by
        unfold μ
        rw [ag_prod_restrict ρ hD]
        exact ae_restrict_mem (hD.prod hD)
      have hset_meas (r : ℝ) :
          MeasurableSet {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} :=
        measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const
      have hInt :
          (∫⁻ w : Z 4 2 × Z 4 2,
            ENNReal.ofReal ((t ^ (1.0015 : ℝ) + ‖w.1.1 - w.2.1‖)⁻¹) ∂(μ.prod μ)) ≤
            ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
              (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T} +
            ENNReal.ofReal (2 * (1 + 6 * b)) *
              ((∑ k ∈ S, ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                  (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}) +
                ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y)) := by
        have hm_left : Measurable (fun w : Z 4 2 × Z 4 2 =>
            ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
              ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T}).indicator
                (fun _ => (1 : ℝ≥0∞)) w) :=
          measurable_const.mul (measurable_const.indicator (hset_meas (4 * T)))
        have hm_k (k : ℕ) : Measurable (fun w : Z 4 2 × Z 4 2 =>
            ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
              ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}).indicator
                (fun _ => (1 : ℝ≥0∞)) w) :=
          measurable_const.mul
            (measurable_const.indicator (hset_meas ((2 : ℝ)⁻¹ ^ k)))
        calc
          _ ≤ ∫⁻ w : Z 4 2 × Z 4 2,
                (ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
                  ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T}).indicator
                    (fun _ => (1 : ℝ≥0∞)) w +
                ENNReal.ofReal (2 * (1 + 6 * b)) *
                  ((∑ k ∈ S, ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                      ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}).indicator
                        (fun _ => (1 : ℝ≥0∞)) w) + (1 : ℝ≥0∞))) ∂(μ.prod μ) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with w hw
            exact ag_inv_kernel_bound hb ht hT4 hN hA hw.1 hw.2
          _ = ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
                (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T} +
              ENNReal.ofReal (2 * (1 + 6 * b)) *
                ((∑ k ∈ S, ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                    (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}) +
                  ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y)) := by
            rw [lintegral_add_left hm_left,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_indicator (hset_meas (4 * T)), lintegral_const,
              Measure.restrict_apply_univ, one_mul,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_right _ measurable_const,
              lintegral_finsetSum S
                (f := fun k w => ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                  ({w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}).indicator
                    (fun _ => (1 : ℝ≥0∞)) w)
                (fun k _ => hm_k k)]
            congr 1
            congr 1
            congr 1
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_indicator (hset_meas ((2 : ℝ)⁻¹ ^ k)), lintegral_const,
                Measure.restrict_apply_univ, one_mul]
            · rw [lintegral_const, one_mul, ← Set.univ_prod_univ,
                Measure.prod_prod]
              unfold μ
              rw [Measure.restrict_apply_univ]
      unfold agHeightEnergy
      calc
        _ ≤ ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
              (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T} +
            ENNReal.ofReal (2 * (1 + 6 * b)) *
              ((∑ k ∈ S, ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                  (μ.prod μ) {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}) +
                ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y))) :=
          mul_le_mul_of_nonneg_left hInt bot_le
        _ = _ := by
          rw [mul_add, mul_left_comm (ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2))
            (ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹)),
            mul_left_comm (ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2))
            (ENNReal.ofReal (2 * (1 + 6 * b)))]
          congr 2
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_left_comm]
    have hreg : agRegular (fun A => ν A) (ENNReal.ofReal M_test) :=
      ⟨ENNReal.ofReal_lt_top, htest, fun _ hs => ν.measurable_coe hs⟩
    have htot_meas : Measurable (fun p : Mat 4 2 × E 2 =>
        ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
          (ρ (agProjectedDisk b t p.1 p.2) * ρ (agProjectedDisk b t p.1 p.2))) := by
      have hm : Measurable (fun p : Mat 4 2 × E 2 =>
          ρ (agProjectedDisk b t p.1 p.2)) := by
        simpa only [Set.univ_inter] using ag_disk_meas_pair b t ρ MeasurableSet.univ
      exact measurable_const.mul (hm.mul hm)
    have hpiece1 :
        ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
          (∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              ((ρ.restrict (agProjectedDisk b t A y)).prod
                (ρ.restrict (agProjectedDisk b t A y)))
                {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T} ∂(ν A) ∂volume) ≤
          ENNReal.ofReal (CB * B ^ s * t ^ (-(0.479 : ℝ)) * (m + n)) := by
      calc
        _ ≤ ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
            ENNReal.ofReal (CB * t ^ (-(0.0011 : ℝ)) * t ^ (-(2 : ℝ)) *
              (4 * T) ^ s * (m + n)) :=
          mul_le_mul_of_nonneg_left
            (hball_near ρ ν hsupp hball hzero htest t (4 * T) ht ht1 hT1
              (by positivity) hT4) bot_le
        _ = ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹ *
            (CB * t ^ (-(0.0011 : ℝ)) * t ^ (-(2 : ℝ)) *
              (4 * T) ^ s * (m + n))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (CB * B ^ s * t ^ (-(0.479 : ℝ)) * (m + n)) := by
          apply ENNReal.ofReal_le_ofReal
          have h4T : (4 * T) ^ s = B ^ s * t ^ (0.99999 * s) := by
            have heq : 4 * T = B * t ^ (0.99999 : ℝ) := by unfold T B; ring
            rw [heq, Real.mul_rpow hB.le (by positivity), ← Real.rpow_mul ht.le]
          rw [h4T, ← Real.rpow_neg ht.le]
          have hpow : t ^ (-(1.0015 : ℝ)) * t ^ (-(0.0011 : ℝ)) *
              t ^ (-(2 : ℝ)) * t ^ (0.99999 * s) ≤ t ^ (-(0.479 : ℝ)) := by
            rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
            exact ag_pow_le ht ht1 (by linarith)
          calc
            t ^ (-(1.0015 : ℝ)) * (CB * t ^ (-(0.0011 : ℝ)) *
                t ^ (-(2 : ℝ)) * (B ^ s * t ^ (0.99999 * s)) * (m + n))
                = CB * B ^ s * (t ^ (-(1.0015 : ℝ)) * t ^ (-(0.0011 : ℝ)) *
                    t ^ (-(2 : ℝ)) * t ^ (0.99999 * s)) * (m + n) := by ring
            _ ≤ CB * B ^ s * t ^ (-(0.479 : ℝ)) * (m + n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (by positivity))
                (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hpiece2 :
        (∑ k ∈ S, ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
          ∫⁻ A in box 4 2 b, ∫⁻ y,
            ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
              ((ρ.restrict (agProjectedDisk b t A y)).prod
                (ρ.restrict (agProjectedDisk b t A y)))
                {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}
              ∂(ν A) ∂volume) ≤
          ENNReal.ofReal (12 * C_near * t ^ (-(0.479 : ℝ)) * (m + n)) := by
      have hk_bound (k : ℕ) (hk : k ∈ S) :
          ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
            (∫⁻ A in box 4 2 b, ∫⁻ y,
              ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                ((ρ.restrict (agProjectedDisk b t A y)).prod
                  (ρ.restrict (agProjectedDisk b t A y)))
                  {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}
                ∂(ν A) ∂volume) ≤
            ENNReal.ofReal (2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
              min (((2 : ℝ)⁻¹ ^ k) ^ (-(0.78 : ℝ)))
                  (t ^ (-(2 : ℝ)) * ((2 : ℝ)⁻¹ ^ k) ^ (s - 1))) := by
        have hkT : T ≤ (2 : ℝ)⁻¹ ^ k := (Finset.mem_filter.mp hk).2
        let rk := (2 : ℝ)⁻¹ ^ k
        have hrk : 0 < rk := by unfold rk; positivity
        have hrk1 : rk ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hτ1 : 1 ≤ t ^ (-(0.0011 : ℝ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
        have h1 := hcube_near ρ ν hsupp hball hzero htest t rk ht ht1 hkT hrk1
        have h2 := hball_near ρ ν hsupp hball hzero htest t rk ht ht1 hT1 hrk hrk1
        have hb1 : ENNReal.ofReal (2 / rk) *
            (∫⁻ A in box 4 2 b, ∫⁻ y,
              ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                ((ρ.restrict (agProjectedDisk b t A y)).prod
                  (ρ.restrict (agProjectedDisk b t A y)))
                  {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ rk} ∂(ν A) ∂volume) ≤
            ENNReal.ofReal (2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
              rk ^ (-(0.78 : ℝ))) := by
          refine (mul_le_mul_of_nonneg_left h1 bot_le).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hrpow : rk ^ (0.22 : ℝ) / rk = rk ^ (-(0.78 : ℝ)) := by
            rw [← Real.rpow_sub_one hrk.ne']
            congr 1; norm_num
          calc
            2 / rk * (CQ * (t ^ (-(0.0011 : ℝ))) ^ 2 * rk ^ (0.22 : ℝ) * (m + n))
                = 2 * CQ * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
                  (rk ^ (0.22 : ℝ) / rk) := by ring
            _ = 2 * CQ * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
                  rk ^ (-(0.78 : ℝ)) := by rw [hrpow]
            _ ≤ 2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
                  rk ^ (-(0.78 : ℝ)) := by
              have hmn0 : 0 ≤ m + n :=
                add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (le_max_right CB CQ) (by norm_num))
                    (sq_nonneg _)) hmn0) (by positivity)
        have hb2 : ENNReal.ofReal (2 / rk) *
            (∫⁻ A in box 4 2 b, ∫⁻ y,
              ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                ((ρ.restrict (agProjectedDisk b t A y)).prod
                  (ρ.restrict (agProjectedDisk b t A y)))
                  {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ rk} ∂(ν A) ∂volume) ≤
            ENNReal.ofReal (2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
              (t ^ (-(2 : ℝ)) * rk ^ (s - 1))) := by
          refine (mul_le_mul_of_nonneg_left h2 bot_le).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hrpow : rk ^ s / rk = rk ^ (s - 1) :=
            (Real.rpow_sub_one hrk.ne' s).symm
          have hτ2 : t ^ (-(0.0011 : ℝ)) ≤ (t ^ (-(0.0011 : ℝ))) ^ 2 := by
            nlinarith
          have hmn0 : 0 ≤ m + n :=
            add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          calc
            2 / rk * (CB * t ^ (-(0.0011 : ℝ)) * t ^ (-(2 : ℝ)) *
                rk ^ s * (m + n))
                = 2 * CB * t ^ (-(0.0011 : ℝ)) * (m + n) *
                  (t ^ (-(2 : ℝ)) * (rk ^ s / rk)) := by ring
            _ = 2 * CB * t ^ (-(0.0011 : ℝ)) * (m + n) *
                  (t ^ (-(2 : ℝ)) * rk ^ (s - 1)) := by rw [hrpow]
            _ ≤ 2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
                  (t ^ (-(2 : ℝ)) * rk ^ (s - 1)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left CB CQ)
                    (by norm_num)) hτ2 (by positivity) (by positivity)) hmn0)
                (by positivity)
        have hmin_eq :
            2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
              min (rk ^ (-(0.78 : ℝ))) (t ^ (-(2 : ℝ)) * rk ^ (s - 1)) =
              min (2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
                    rk ^ (-(0.78 : ℝ)))
                  (2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
                    (t ^ (-(2 : ℝ)) * rk ^ (s - 1))) :=
          mul_min_of_nonneg _ _ (mul_nonneg (by positivity)
            (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        rw [hmin_eq]
        rcases le_total
            (2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
              rk ^ (-(0.78 : ℝ)))
            (2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
              (t ^ (-(2 : ℝ)) * rk ^ (s - 1))) with hle | hle
        · rw [min_eq_left hle]; exact hb1
        · rw [min_eq_right hle]; exact hb2
      have hmn0 : 0 ≤ m + n :=
        add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      calc
        _ ≤ ∑ k ∈ S, ENNReal.ofReal (2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 *
              (m + n) * min (((2 : ℝ)⁻¹ ^ k) ^ (-(0.78 : ℝ)))
                (t ^ (-(2 : ℝ)) * ((2 : ℝ)⁻¹ ^ k) ^ (s - 1))) :=
          Finset.sum_le_sum hk_bound
        _ = ENNReal.ofReal (∑ k ∈ S, 2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 *
              (m + n) * min (((2 : ℝ)⁻¹ ^ k) ^ (-(0.78 : ℝ)))
                (t ^ (-(2 : ℝ)) * ((2 : ℝ)⁻¹ ^ k) ^ (s - 1))) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ =>
            mul_nonneg (mul_nonneg (by positivity) hmn0)
              (le_min (by positivity) (by positivity))).symm
        _ ≤ ENNReal.ofReal (12 * C_near * t ^ (-(0.479 : ℝ)) * (m + n)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.mul_sum]
          have hsub :
              (∑ k ∈ S, min (((2 : ℝ)⁻¹ ^ k) ^ (-(0.78 : ℝ)))
                (t ^ (-(2 : ℝ)) * ((2 : ℝ)⁻¹ ^ k) ^ (s - 1))) ≤
                6 * t ^ (-(0.476 : ℝ)) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => le_min (by positivity) (by positivity))).trans
              (ag_dyadic_min_sum hs_lo ht ht1 N)
          have hpow : (t ^ (-(0.0011 : ℝ))) ^ 2 * t ^ (-(0.476 : ℝ)) ≤
              t ^ (-(0.479 : ℝ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le,
              ← Real.rpow_add ht]
            exact ag_pow_le ht ht1 (by norm_num)
          calc
            2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
                ∑ k ∈ S, min (((2 : ℝ)⁻¹ ^ k) ^ (-(0.78 : ℝ)))
                  (t ^ (-(2 : ℝ)) * ((2 : ℝ)⁻¹ ^ k) ^ (s - 1))
                ≤ 2 * C_near * (t ^ (-(0.0011 : ℝ))) ^ 2 * (m + n) *
                  (6 * t ^ (-(0.476 : ℝ))) :=
              mul_le_mul_of_nonneg_left hsub (mul_nonneg (by positivity) hmn0)
            _ = 12 * C_near * ((t ^ (-(0.0011 : ℝ))) ^ 2 * t ^ (-(0.476 : ℝ))) *
                (m + n) := by ring
            _ ≤ 12 * C_near * t ^ (-(0.479 : ℝ)) * (m + n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (by positivity)) hmn0
    have hpiece3 :
        (∫⁻ A in box 4 2 b, ∫⁻ y,
          ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            (ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y))
            ∂(ν A) ∂volume) ≤
          ENNReal.ofReal (CT * t ^ (-(0.479 : ℝ)) * (m + n)) := by
      refine (htot_sq ρ ν hsupp hball hzero htest t ht ht1 hT1).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hpow : (t ^ (-(0.0011 : ℝ))) ^ 2 ≤ t ^ (-(0.479 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]
        exact ag_pow_le ht ht1 (by norm_num)
      have hmn0 : 0 ≤ m + n :=
        add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hCT.le) hmn0
    have hbox_meas : MeasurableSet (box 4 2 b) := by
      have heq : box 4 2 b =
          ⋂ i : Fin 2, ⋂ j : Fin 4, {A : Mat 4 2 | |A i j| ≤ b} := by
        ext A; simp [box]
      rw [heq]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      exact measurableSet_le
        (((measurable_pi_apply j).comp (measurable_pi_apply i)).abs)
        measurable_const
    have hsplit_int :
        (∫⁻ A in box 4 2 b, ∫⁻ y,
          agHeightEnergy t (ρ.restrict (agProjectedDisk b t A y))
            ∂ν A ∂volume) ≤
          ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
            (∫⁻ A in box 4 2 b, ∫⁻ y,
              ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                ((ρ.restrict (agProjectedDisk b t A y)).prod
                  (ρ.restrict (agProjectedDisk b t A y)))
                  {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T}
                ∂(ν A) ∂volume) +
          ENNReal.ofReal (2 * (1 + 6 * b)) *
            ((∑ k ∈ S, ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                ∫⁻ A in box 4 2 b, ∫⁻ y,
                  ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                    ((ρ.restrict (agProjectedDisk b t A y)).prod
                      (ρ.restrict (agProjectedDisk b t A y)))
                      {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}
                    ∂(ν A) ∂volume) +
              ∫⁻ A in box 4 2 b, ∫⁻ y,
                ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                  (ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y))
                  ∂(ν A) ∂volume) := by
      calc
        _ ≤ ∫⁻ A in box 4 2 b,
              (ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
                (∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                  ((ρ.restrict (agProjectedDisk b t A y)).prod
                    (ρ.restrict (agProjectedDisk b t A y)))
                    {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T} ∂(ν A)) +
              ENNReal.ofReal (2 * (1 + 6 * b)) *
                ((∑ k ∈ S, ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                    ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                      ((ρ.restrict (agProjectedDisk b t A y)).prod
                        (ρ.restrict (agProjectedDisk b t A y)))
                        {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}
                      ∂(ν A)) +
                  ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                    (ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y))
                    ∂(ν A))) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hbox_meas] with A hA
          have hmY_near (r : ℝ) : Measurable (fun y : E 2 =>
              ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                ((ρ.restrict (agProjectedDisk b t A y)).prod
                  (ρ.restrict (agProjectedDisk b t A y)))
                  {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r}) :=
            ag_meas_snd_section (hnear_meas r) A
          have hmY_left : Measurable (fun y : E 2 =>
              ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
                (ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                  ((ρ.restrict (agProjectedDisk b t A y)).prod
                    (ρ.restrict (agProjectedDisk b t A y)))
                    {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T})) :=
            measurable_const.mul (hmY_near (4 * T))
          have hmY_k (k : ℕ) : Measurable (fun y : E 2 =>
              ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                (ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                  ((ρ.restrict (agProjectedDisk b t A y)).prod
                    (ρ.restrict (agProjectedDisk b t A y)))
                    {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k})) :=
            measurable_const.mul (hmY_near ((2 : ℝ)⁻¹ ^ k))
          have hmY_tot : Measurable (fun y : E 2 =>
              ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                (ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y))) :=
            ag_meas_snd_section htot_meas A
          calc
            _ ≤ ∫⁻ y, (ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
                  (ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                    ((ρ.restrict (agProjectedDisk b t A y)).prod
                      (ρ.restrict (agProjectedDisk b t A y)))
                      {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T}) +
                ENNReal.ofReal (2 * (1 + 6 * b)) *
                  ((∑ k ∈ S, ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                      (ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                        ((ρ.restrict (agProjectedDisk b t A y)).prod
                          (ρ.restrict (agProjectedDisk b t A y)))
                          {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k})) +
                    ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                      (ρ (agProjectedDisk b t A y) *
                        ρ (agProjectedDisk b t A y)))) ∂(ν A) :=
              lintegral_mono fun y => hpt A hA y
            _ = _ := by
              rw [lintegral_add_left hmY_left]
              congr 1
              · exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
              · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                rw [lintegral_add_right _ hmY_tot,
                  lintegral_finsetSum S
                    (f := fun k y => ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                      (ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                        ((ρ.restrict (agProjectedDisk b t A y)).prod
                          (ρ.restrict (agProjectedDisk b t A y)))
                          {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k}))
                    (fun k _ => hmY_k k)]
                congr 1
                refine Finset.sum_congr rfl fun k _ => ?_
                exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = _ := by
          have hmA_near (r : ℝ) : Measurable (fun A : Mat 4 2 =>
              ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                ((ρ.restrict (agProjectedDisk b t A y)).prod
                  (ρ.restrict (agProjectedDisk b t A y)))
                  {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ r} ∂(ν A)) :=
            ag_expect_meas hreg (hnear_meas r)
          have hmA_left : Measurable (fun A : Mat 4 2 =>
              ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) *
                ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                  ((ρ.restrict (agProjectedDisk b t A y)).prod
                    (ρ.restrict (agProjectedDisk b t A y)))
                    {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ 4 * T} ∂(ν A)) :=
            measurable_const.mul (hmA_near (4 * T))
          have hmA_k (k : ℕ) : Measurable (fun A : Mat 4 2 =>
              ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                  ((ρ.restrict (agProjectedDisk b t A y)).prod
                    (ρ.restrict (agProjectedDisk b t A y)))
                    {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k} ∂(ν A)) :=
            measurable_const.mul (hmA_near ((2 : ℝ)⁻¹ ^ k))
          have hmA_tot : Measurable (fun A : Mat 4 2 =>
              ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                (ρ (agProjectedDisk b t A y) * ρ (agProjectedDisk b t A y)) ∂(ν A)) :=
            ag_expect_meas hreg htot_meas
          rw [lintegral_add_left hmA_left,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ hmA_tot,
            lintegral_finsetSum S
              (f := fun k A => ENNReal.ofReal (2 / (2 : ℝ)⁻¹ ^ k) *
                ∫⁻ y, ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
                  ((ρ.restrict (agProjectedDisk b t A y)).prod
                    (ρ.restrict (agProjectedDisk b t A y)))
                    {w : Z 4 2 × Z 4 2 | ‖w.1 - w.2‖ ≤ (2 : ℝ)⁻¹ ^ k} ∂(ν A))
              (fun k _ => hmA_k k)]
          congr 2
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hmn0 : 0 ≤ m + n :=
      add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    calc
      _ ≤ ENNReal.ofReal (CB * B ^ s * t ^ (-(0.479 : ℝ)) * (m + n)) +
          ENNReal.ofReal (2 * (1 + 6 * b)) *
            (ENNReal.ofReal (12 * C_near * t ^ (-(0.479 : ℝ)) * (m + n)) +
             ENNReal.ofReal (CT * t ^ (-(0.479 : ℝ)) * (m + n))) :=
        hsplit_int.trans (add_le_add hpiece1
          (mul_le_mul_of_nonneg_left (add_le_add hpiece2 hpiece3) bot_le))
      _ = ENNReal.ofReal (K_small * t ^ (-(0.479 : ℝ))) *
          ENNReal.ofReal (m + n) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold K_small
        ring
      _ ≤ ENNReal.ofReal (max K_large K_small * t ^ (-(0.479 : ℝ))) *
          (ρ univ + ∫⁻ A in box 4 2 b, ν A univ ∂volume) := by
        rw [hmn_eq]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (le_max_right _ _) (by positivity))) bot_le
  · push_neg at hT4
    have htsq : B⁻¹ < t ^ (0.5 : ℝ) := by
      have h1 : B⁻¹ < t ^ (0.99999 : ℝ) := by
        rw [inv_lt_iff_one_lt_mul₀ hB]
        unfold B T at *
        linarith
      exact h1.trans_le (ag_pow_le ht ht1 (by norm_num))
    have ht_inv : t⁻¹ ≤ B ^ 2 := by
      have h1 : (B⁻¹) ^ 2 ≤ (t ^ (0.5 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) htsq.le 2
      have h2 : (t ^ (0.5 : ℝ)) ^ 2 = t := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]
        norm_num
      rw [h2, inv_pow] at h1
      exact (inv_le_comm₀ (by positivity : (0 : ℝ) < B ^ 2) ht).mp h1
    have hpt (A : Mat 4 2) (y : E 2) :
        agHeightEnergy t (ρ.restrict (agProjectedDisk b t A y)) ≤
          ENNReal.ofReal ((B ^ 2) ^ 6) * (ρ univ * ρ univ) := by
      let μ := ρ.restrict (agProjectedDisk b t A y)
      have hcoeff : (t ^ (-(2 : ℝ))) ^ 2 * (t ^ (1.0015 : ℝ))⁻¹ ≤ (B ^ 2) ^ 6 := by
        have h1 : (t ^ (-(2 : ℝ))) ^ 2 = (t⁻¹) ^ 4 := by
          rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, ← inv_pow, ← pow_mul]
        have h2 : (t ^ (1.0015 : ℝ))⁻¹ ≤ (t⁻¹) ^ 2 := by
          rw [← Real.rpow_neg ht.le]
          calc
            t ^ (-(1.0015 : ℝ)) ≤ t ^ (-(2 : ℝ)) := ag_pow_le ht ht1 (by norm_num)
            _ = (t⁻¹) ^ 2 := by
              rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast, inv_pow]
        calc
          (t ^ (-(2 : ℝ))) ^ 2 * (t ^ (1.0015 : ℝ))⁻¹
              ≤ (t⁻¹) ^ 4 * (t⁻¹) ^ 2 := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (t⁻¹) ^ 6 := by ring
          _ ≤ (B ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) ht_inv 6
      unfold agHeightEnergy
      calc
        _ ≤ ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2) *
            ∫⁻ _w : Z 4 2 × Z 4 2,
              ENNReal.ofReal ((t ^ (1.0015 : ℝ))⁻¹) ∂(μ.prod μ) :=
          mul_le_mul_of_nonneg_left
            (lintegral_mono fun w => ENNReal.ofReal_le_ofReal
              (inv_anti₀ (by positivity) (le_add_of_nonneg_right (norm_nonneg _))))
            bot_le
        _ = ENNReal.ofReal ((t ^ (-(2 : ℝ))) ^ 2 * (t ^ (1.0015 : ℝ))⁻¹) *
            (μ univ * μ univ) := by
          rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod,
            ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
        _ ≤ ENNReal.ofReal ((B ^ 2) ^ 6) * (ρ univ * ρ univ) := by
          refine mul_le_mul (ENNReal.ofReal_le_ofReal hcoeff) ?_ bot_le bot_le
          have hμ : μ univ ≤ ρ univ := Measure.restrict_le_self univ
          exact mul_le_mul hμ hμ bot_le bot_le
    calc
      (∫⁻ A in box 4 2 b, ∫⁻ y,
          agHeightEnergy t (ρ.restrict (agProjectedDisk b t A y))
            ∂ν A ∂volume)
          ≤ ∫⁻ A in box 4 2 b, ∫⁻ _y,
              ENNReal.ofReal ((B ^ 2) ^ 6) * (ρ univ * ρ univ)
            ∂ν A ∂volume :=
        lintegral_mono fun A => lintegral_mono fun y => hpt A y
      _ = ENNReal.ofReal ((B ^ 2) ^ 6) * (ρ univ * ρ univ) *
          (∫⁻ A in box 4 2 b, ν A univ ∂volume) := by
        simp_rw [lintegral_const]
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (measure_ne_top ρ _) (measure_ne_top ρ _)))]
      _ ≤ ENNReal.ofReal ((B ^ 2) ^ 6) * (ENNReal.ofReal M_src * ρ univ) *
          ENNReal.ofReal (agTestMass b M_test) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmass bot_le) bot_le)
          hnu_mass bot_le bot_le
      _ = ENNReal.ofReal ((B ^ 2) ^ 6 * M_src * agTestMass b M_test) * ρ univ := by
        have hN := ag_test_mass_nonneg (b := b) hMt
        rw [mul_assoc (ENNReal.ofReal ((B ^ 2) ^ 6)),
          mul_right_comm _ (ρ univ), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (max K_large K_small * t ^ (-(0.479 : ℝ))) *
          (ρ univ + ∫⁻ A in box 4 2 b, ν A univ ∂volume) := by
        have h1t : 1 ≤ t ^ (-(0.479 : ℝ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
        refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_) le_self_add bot_le bot_le
        have hN := ag_test_mass_nonneg (b := b) hMt
        have hle1 : (B ^ 2) ^ 6 * M_src * agTestMass b M_test ≤ K_large := by
          unfold K_large; linarith
        exact (hle1.trans (le_max_left _ _)).trans
          (le_mul_of_one_le_right (le_trans hKl.le (le_max_left _ _)) h1t)

private lemma ag_height_window {R b M_src C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hMs : 0 < M_src) (hCb : 0 < C_ball)
    (hMt : 0 < M_test) (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
        (ν : Kernel (Mat 4 2) (E 2)) [IsSFiniteKernel ν],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        ρ univ ≤ ENNReal.ofReal M_src →
        HasBallBound ρ s C_ball →
        (∀ A, A ∉ box 4 2 b → ν A = 0) →
        (∀ A, ν A univ ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
          (∫⁻ a in Metric.ball (0 : E 3) 1,
            ∫⁻ p, agWindowMoment b t ρ ν a p ∂agParam R b) ≤
            ENNReal.ofReal (K * t ^ (1.524 : ℝ)) *
              (ρ univ + ∫⁻ A in box 4 2 b, ν A univ ∂volume) := by
  obtain ⟨K, hK, henergy⟩ :=
    ag_height_energy_bound hR hb hMs hCb hMt hs_lo hs_hi
  have hV := ag_strip_vol_nonneg
  refine ⟨1 + 22 * agStripVol * K, by positivity, ?_⟩
  intro ρ _ ν _ hsupp hmass hball hzero htest t ht ht1
  let C := 22 * agStripVol * t ^ (2.003 : ℝ)
  let N := ρ univ + ∫⁻ A in box 4 2 b, ν A univ ∂volume
  let G := fun (A : Mat 4 2) (y : E 2) =>
    agHeightEnergy t (ρ.restrict (agProjectedDisk b t A y))
  have hC : 0 ≤ C := by unfold C; positivity
  have he : (∫⁻ A : Mat 4 2, ∫⁻ y, G A y ∂ν A ∂volume) ≤
      ENNReal.ofReal (K * t ^ (-(0.479 : ℝ))) * N :=
    henergy ρ ν hsupp hmass hball hzero htest t ht ht1
  refine (ag_window_transfer (R := R) (b := b) (t := t) ρ ν htest).trans ?_
  calc
    _ ≤ ∫⁻ A : Mat 4 2, ∫⁻ y, ENNReal.ofReal C * G A y ∂ν A ∂volume :=
      lintegral_mono fun A => lintegral_mono fun y => ag_win_fn_bound ht ρ A y
    _ = ENNReal.ofReal C *
        (∫⁻ A : Mat 4 2, ∫⁻ y, G A y ∂ν A ∂volume) := by
      have hinner (A : Mat 4 2) :
          (∫⁻ y, ENNReal.ofReal C * G A y ∂ν A) =
            ENNReal.ofReal C * ∫⁻ y, G A y ∂ν A :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      simp_rw [hinner]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (K * t ^ (-(0.479 : ℝ))) * N) :=
      mul_le_mul_of_nonneg_left he bot_le
    _ = ENNReal.ofReal (22 * agStripVol * K * t ^ (1.524 : ℝ)) * N := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
      have hp : t ^ (1.524 : ℝ) = t ^ (2.003 : ℝ) * t ^ (-(0.479 : ℝ)) := by
        rw [← Real.rpow_add ht]
        norm_num
      rw [hp]
      unfold C
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma ag_height_estimate {R b M_src C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hMs : 0 < M_src) (hCb : 0 < C_ball)
    (hMt : 0 < M_test) (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ H : ℝ, 0 < H ∧
      ∀ {ι : Type*} [Fintype ι]
        (ρ : ι → Measure (Z 4 2)) (ν : ι → Kernel (Mat 4 2) (E 2))
        [∀ i, IsFiniteMeasure (ρ i)] [∀ i, IsSFiniteKernel (ν i)],
        (∀ i, ρ i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        (Measure.sum ρ) univ ≤ ENNReal.ofReal M_src →
        HasBallBound (Measure.sum ρ) s C_ball →
        (∀ A, A ∉ box 4 2 b → ∀ i, ν i A = 0) →
        (∀ A, (∑ i, ν i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
          ∃ a : E 3, ‖a‖ ≤ 1 ∧
            (∀ p i, Integrable
              (fun v => agDensity b t (agSrc ρ a t p i) v ^ 2)
              (agTst ν a b p i)) ∧
            Integrable (fun p => agH b t (agSrc ρ a t p) (agTst ν a b p))
              (agParam R b) ∧
            (∫ p, agH b t (agSrc ρ a t p) (agTst ν a b p) ∂agParam R b) ≤
              H * t ^ (1.524 : ℝ) := by
  obtain ⟨K, hK, hwindow⟩ :=
    ag_height_window hR hb hMs hCb hMt hs_lo hs_hi
  obtain ⟨A, hA, hpick⟩ := ag_height_pick
  have hN := ag_test_mass_nonneg (b := b) hMt
  let H := A * (K * (M_src + agTestMass b M_test))
  have hH : 0 < H := by unfold H; positivity
  refine ⟨H, hH, ?_⟩
  intro ι _ ρ ν _ _ hsupp hmass hball hzero htest t ht ht1
  letI : SFinite (agParam R b) := by
    unfold agParam
    infer_instance
  let G := fun i => agHeightPiece b t (ρ i) (ν i)
  have hG (i : ι) : Measurable (G i) :=
    ag_height_piece_meas ht (ρ i) (ν i) (ag_individual_test ν htest i)
  have hGn (i : ι) (q : E 3 × (ℝ × Mat 3 2)) : 0 ≤ G i q :=
    ag_height_piece_nonneg b t (ρ i) (ν i) q
  let F := fun a : E 3 =>
    ∫⁻ p, ENNReal.ofReal (∑ i, G i (a, p)) ∂agParam R b
  let J := fun (i : ι) (a : E 3) =>
    ∫⁻ p, ENNReal.ofReal (G i (a, p)) ∂agParam R b
  have hJ (i : ι) : Measurable (J i) :=
    (hG i).ennreal_ofReal.lintegral_prod_right'
  have hF (a : E 3) : F a = ∑ i, J i a := by
    have he (p : ℝ × Mat 3 2) :
        ENNReal.ofReal (∑ i, G i (a, p)) =
          ∑ i, ENNReal.ofReal (G i (a, p)) :=
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hGn i (a, p))
    unfold F J
    simp_rw [he]
    rw [lintegral_finsetSum Finset.univ
      (f := fun i (p : ℝ × Mat 3 2) => ENNReal.ofReal (G i (a, p)))
      (fun i _ => (hG i).ennreal_ofReal.comp
        (measurable_const.prodMk measurable_id))]
  let n := fun i => ∫⁻ B in box 4 2 b, ν i B univ ∂volume
  have hn : (∑ i, n i) ≤ ENNReal.ofReal (agTestMass b M_test) := by
    unfold n
    rw [← lintegral_finsetSum _ (fun i _ =>
      (ν i).measurable_coe MeasurableSet.univ)]
    exact ag_test_mass hb hMt ν htest
  have hm : (∑ i, ρ i univ) ≤ ENNReal.ofReal M_src := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype] at hmass
    exact hmass
  have hpiece (i : ι) :
      (∫⁻ a in Metric.ball (0 : E 3) 1, J i a) ≤
        ENNReal.ofReal (K * t ^ (1.524 : ℝ)) * (ρ i univ + n i) := by
    have hmi : ρ i univ ≤ ENNReal.ofReal M_src :=
      (Finset.single_le_sum
        (fun j _ => (show 0 ≤ ρ j univ from bot_le)) (Finset.mem_univ i)).trans hm
    refine le_trans ?_ (hwindow (ρ i) (ν i) (hsupp i) hmi
      (ag_individual_ball ρ hball i) (fun B hB => hzero B hB i)
      (ag_individual_test ν htest i) t ht ht1)
    refine lintegral_mono fun a => ?_
    exact lintegral_mono fun p =>
      ag_height_piece_le hb ht ht1 (ρ i) (ν i)
        (ag_individual_test ν htest i) a p
  have havg : (∫⁻ a in Metric.ball (0 : E 3) 1, F a) ≤
      ENNReal.ofReal
        (K * (M_src + agTestMass b M_test) * t ^ (1.524 : ℝ)) := by
    simp_rw [hF]
    rw [lintegral_finsetSum Finset.univ (f := J) (fun i _ => hJ i)]
    calc
      _ ≤ ∑ i, ENNReal.ofReal (K * t ^ (1.524 : ℝ)) *
          (ρ i univ + n i) :=
        Finset.sum_le_sum fun i _ => hpiece i
      _ = ENNReal.ofReal (K * t ^ (1.524 : ℝ)) *
          ((∑ i, ρ i univ) + ∑ i, n i) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal (K * t ^ (1.524 : ℝ)) *
          (ENNReal.ofReal M_src + ENNReal.ofReal (agTestMass b M_test)) :=
        mul_le_mul_of_nonneg_left (add_le_add hm hn) bot_le
      _ = _ := by
        rw [← ENNReal.ofReal_add hMs.le hN,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * t ^ (1.524 : ℝ))]
        congr 1
        ring
  obtain ⟨a, ha, hchoice⟩ := hpick F
    (K * (M_src + agTestMass b M_test) * t ^ (1.524 : ℝ))
    (by positivity) havg
  refine ⟨a, ha, ?_, ?_⟩
  · intro p i
    letI : IsFiniteMeasure (agTst ν a b p i) :=
      ag_tst_finite ν htest a b p i
    letI : IsFiniteMeasure (agSrc ρ a t p i) := by
      unfold agSrc agSlice
      infer_instance
    exact ag_density_sq_integrable ht (agSrc ρ a t p i) (agTst ν a b p i)
  have hmeas : Measurable (fun p : ℝ × Mat 3 2 => ∑ i, G i (a, p)) :=
    Finset.measurable_sum _ fun i _ =>
      (hG i).comp (measurable_const.prodMk measurable_id)
  have hnn (p : ℝ × Mat 3 2) : 0 ≤ ∑ i, G i (a, p) :=
    Finset.sum_nonneg fun i _ => hGn i (a, p)
  have hfinal : F a ≤ ENNReal.ofReal (H * t ^ (1.524 : ℝ)) := by
    refine hchoice.trans ?_
    unfold H
    rw [mul_assoc A]
  exact ag_integrable_of_bound hmeas hnn
    (by positivity : 0 ≤ H * t ^ (1.524 : ℝ)) hfinal

private lemma ag_se_meas {ι : Type*}
    (ρ : ι → Measure (Z 4 2)) [∀ i, IsFiniteMeasure (ρ i)]
    (a : E 3) (t : ℝ) (i : ι) :
    Measurable (fun p => SE 1 (2 * t) (agSrc ρ a t p i)) := by
  let Φ := fun (q : (ℝ × Mat 3 2) × E 2) (x : Z 4 2) =>
    Complex.exp (((inner ℝ (PA q.1.2 (agDrop x)) q.2 : ℝ) : ℂ) * Complex.I)
  let F := fun p : ((ℝ × Mat 3 2) × E 2) × Z 4 2 =>
    {x : Z 4 2 | |agHeightCoord a x - p.1.1.1| ≤ t ^ (1.0015 : ℝ)}.indicator
      (Φ p.1) p.2
  have hF : Measurable F := by
    have hw : MeasurableSet
        {p : ((ℝ × Mat 3 2) × E 2) × Z 4 2 |
          |agHeightCoord a p.2 - p.1.1.1| ≤ t ^ (1.0015 : ℝ)} :=
      measurableSet_le
        (((ag_height_cont a).measurable.comp measurable_snd).sub
          measurable_fst.fst.fst).abs measurable_const
    have hp : Continuous (fun p : ((ℝ × Mat 3 2) × E 2) × Z 4 2 =>
        PA p.1.1.2 (agDrop p.2)) :=
      ag_pa_cont.comp (continuous_fst.fst.snd.prodMk
        (ag_drop_cont.comp continuous_snd))
    have hΦ : Continuous (fun p : ((ℝ × Mat 3 2) × E 2) × Z 4 2 =>
        Φ p.1 p.2) := by
      unfold Φ
      fun_prop
    exact hΦ.measurable.indicator hw
  have hchar : Measurable (fun q : (ℝ × Mat 3 2) × E 2 =>
      charFun (agSrc ρ a t q.1 i) q.2) := by
    have he : (fun q : (ℝ × Mat 3 2) × E 2 =>
        charFun (agSrc ρ a t q.1 i) q.2) =
        (fun q => ∫ x, F (q, x) ∂(ρ i)) := by
      funext q
      have hPA : Continuous (PA q.1.2) :=
        ag_pa_cont.comp (continuous_const.prodMk continuous_id)
      have hd := ag_drop_cont
      change charFun (agSrc ρ a t q.1 i) q.2 =
        ∫ x, {x : Z 4 2 |
          |agHeightCoord a x - q.1.1| ≤ t ^ (1.0015 : ℝ)}.indicator (Φ q) x ∂(ρ i)
      rw [integral_indicator (ag_window_meas a t q.1.1)]
      unfold agSrc agSlice
      rw [charFun_apply, integral_map hPA.aemeasurable (by fun_prop),
        integral_map hd.aemeasurable (by fun_prop)]
    rw [he]
    exact (hF.stronglyMeasurable.integral_prod_right (ν := ρ i)).measurable
  let G := fun q : (ℝ × Mat 3 2) × E 2 =>
    ‖charFun (agSrc ρ a t q.1 i) q.2‖ ^ 2 *
      ((2 * t) ^ 2 * ‖q.2‖ ^ 2) ^ (2 * 1 : ℕ) *
      Real.exp (-(4 : ℝ)⁻¹ ^ (1 : ℕ) * ((2 * t) ^ 2 * ‖q.2‖ ^ 2) / 2)
  have hG : Measurable G := by
    unfold G
    fun_prop
  exact (hG.stronglyMeasurable.integral_prod_right
    (ν := (volume : Measure (E 2)))).measurable

private lemma ag_se_transfer {ι : Type*} [Fintype ι]
    {R b t K c : ℝ} (ht : 0 < t)
    (ρ : ι → Measure (Z 4 2)) [∀ i, IsFiniteMeasure (ρ i)] (a : E 3)
    (hm : ∀ i, Measurable (fun p =>
      ENNReal.ofReal (SE 1 (2 * t) (agSrc ρ a t p i))))
    (hse : ∀ (μ : Measure (Z 3 2)) [IsFiniteMeasure μ] (r : ℝ), 0 < r →
      (∫⁻ B in box 3 2 (2 * b), ENNReal.ofReal (SE 1 r (μ.map (PA B)))) ≤
        ENNReal.ofReal (K * r ^ (-((2 : ℕ) : ℝ)) * gZ c r μ)) :
    (∫⁻ p, ENNReal.ofReal (agS t (agSrc ρ a t p)) ∂agParam R b) ≤
      ∫⁻ u in Icc (-3 * R) (3 * R), ∑ i,
        ENNReal.ofReal (K * (2 * t) ^ (-(2 : ℝ)) *
          gZ c (2 * t) (agSlice a t u (ρ i))) ∂volume := by
  have he (p : ℝ × Mat 3 2) :
      ENNReal.ofReal (agS t (agSrc ρ a t p)) =
        ∑ i, ENNReal.ofReal (SE 1 (2 * t) (agSrc ρ a t p i)) := by
    unfold agS
    exact ENNReal.ofReal_sum_of_nonneg
      (fun i _ => ag_se_nonneg t (agSrc ρ a t p i))
  have hm' : Measurable (fun p : ℝ × Mat 3 2 =>
      ∑ i, ENNReal.ofReal (SE 1 (2 * t) (agSrc ρ a t p i))) :=
    Finset.measurable_sum _ (fun i _ => hm i)
  simp_rw [he]
  unfold agParam
  rw [lintegral_prod _ hm'.aemeasurable]
  refine lintegral_mono fun u => ?_
  have hsec (i : ι) : Measurable (fun B : Mat 3 2 =>
      ENNReal.ofReal (SE 1 (2 * t) (agSrc ρ a t (u, B) i))) :=
    (hm i).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_finsetSum Finset.univ
    (f := fun i (B : Mat 3 2) =>
      ENNReal.ofReal (SE 1 (2 * t) (agSrc ρ a t (u, B) i)))
    (fun i _ => hsec i)]
  refine Finset.sum_le_sum fun i _ => ?_
  letI : IsFiniteMeasure (agSlice a t u (ρ i)) := by
    unfold agSlice
    infer_instance
  simpa only [agSrc, Nat.cast_ofNat] using
    hse (agSlice a t u (ρ i)) (2 * t) (by positivity)

private lemma ag_source_gaussian {R b M_src C_ball s K c : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hMs : 0 < M_src) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ S : ℝ, 0 < S ∧
      ∀ {ι : Type*} [Fintype ι]
        (ρ : ι → Measure (Z 4 2)) [∀ i, IsFiniteMeasure (ρ i)],
        (∀ i, ρ i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        (Measure.sum ρ) univ ≤ ENNReal.ofReal M_src →
        HasBallBound (Measure.sum ρ) s C_ball →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ a : E 3, ‖a‖ ≤ 1 →
          Integrable (fun p => agS t (agSrc ρ a t p)) (agParam R b) ∧
          (∀ i, Measurable (fun p =>
            ENNReal.ofReal (SE 1 (2 * t) (agSrc ρ a t p i)))) ∧
          (∫⁻ u in Icc (-3 * R) (3 * R), ∑ i,
            ENNReal.ofReal (K * (2 * t) ^ (-(2 : ℝ)) *
              gZ c (2 * t) (agSlice a t u (ρ i))) ∂volume) ≤
            ENNReal.ofReal (S * t ^ (2.4995 : ℝ)) := by
  obtain ⟨S, hS, hbound⟩ :=
    ag_source_mass_bound hMs hCb hs_lo hs_hi hK hc
  obtain ⟨K', c', hK', hc', hse⟩ := lintegral_SE_le
    (k := 3) (m := 2) (by norm_num) (by norm_num) 1 (by norm_num)
    (2 * b) (by positivity)
  obtain ⟨S', hS', hbound'⟩ :=
    ag_source_mass_bound hMs hCb hs_lo hs_hi hK' hc'
  refine ⟨S, hS, ?_⟩
  intro ι _ ρ _ _hsupp hmass hball t ht ht1 a ha
  have hm (i : ι) : Measurable (fun p =>
      ENNReal.ofReal (SE 1 (2 * t) (agSrc ρ a t p i))) :=
    (ag_se_meas ρ a t i).ennreal_ofReal
  have hmeas : Measurable (fun p => agS t (agSrc ρ a t p)) := by
    unfold agS
    exact Finset.measurable_sum _ (fun i _ => ag_se_meas ρ a t i)
  have hfin :
      (∫⁻ p, ENNReal.ofReal (agS t (agSrc ρ a t p)) ∂agParam R b) < ⊤ :=
    lt_of_le_of_lt
      ((ag_se_transfer (R := R) ht ρ a hm hse).trans
        (hbound' ρ hmass hball t ht ht1 a ha R))
      ENNReal.ofReal_lt_top
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, hm,
    hbound ρ hmass hball t ht ht1 a ha R⟩
  have he (p : ℝ × Mat 3 2) :
      ‖agS t (agSrc ρ a t p)‖ₑ = ENNReal.ofReal (agS t (agSrc ρ a t p)) := by
    have hn : 0 ≤ agS t (agSrc ρ a t p) :=
      Finset.sum_nonneg fun i _ => ag_se_nonneg t (agSrc ρ a t p i)
    change (↑‖agS t (agSrc ρ a t p)‖₊ : ℝ≥0∞) = _
    rw [← ENNReal.ofReal_toReal
      (by simp : (↑‖agS t (agSrc ρ a t p)‖₊ : ℝ≥0∞) ≠ ⊤)]
    change ENNReal.ofReal ‖agS t (agSrc ρ a t p)‖ = _
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
  change (∫⁻ p, ‖agS t (agSrc ρ a t p)‖ₑ ∂agParam R b) < ⊤
  simp_rw [he]
  exact hfin

private lemma ag_source_estimate {R b M_src C_ball s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hMs : 0 < M_src) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ S : ℝ, 0 < S ∧
      ∀ {ι : Type*} [Fintype ι]
        (ρ : ι → Measure (Z 4 2)) [∀ i, IsFiniteMeasure (ρ i)],
        (∀ i, ρ i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        (Measure.sum ρ) univ ≤ ENNReal.ofReal M_src →
        HasBallBound (Measure.sum ρ) s C_ball →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ a : E 3, ‖a‖ ≤ 1 →
          Integrable (fun p => agS t (agSrc ρ a t p)) (agParam R b) ∧
          (∫ p, agS t (agSrc ρ a t p) ∂agParam R b) ≤
            S * t ^ (2.4995 : ℝ) := by
  obtain ⟨K, c, hK, hc, hse⟩ := lintegral_SE_le
    (k := 3) (m := 2) (by norm_num) (by norm_num) 1 (by norm_num)
    (2 * b) (by positivity)
  obtain ⟨S, hS, hg⟩ := ag_source_gaussian hR hb hMs hCb hs_lo hs_hi hK hc
  refine ⟨S, hS, ?_⟩
  intro ι _ ρ _ hsupp hmass hball t ht ht1 a ha
  obtain ⟨hi, hm, hbound⟩ := hg ρ hsupp hmass hball t ht ht1 a ha
  refine ⟨hi, ?_⟩
  have hnn (p : ℝ × Mat 3 2) : 0 ≤ agS t (agSrc ρ a t p) :=
    Finset.sum_nonneg fun i _ => ag_se_nonneg t (agSrc ρ a t p i)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ S * t ^ (2.4995 : ℝ))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)]
  exact (ag_se_transfer (R := R) ht ρ a hm hse).trans hbound

private lemma ag_pa4_cont : Continuous (fun p : Mat 4 2 × Z 4 2 => PA p.1 p.2) := by
  change Continuous (fun p : (Fin 2 → Fin 4 → ℝ) × Z 4 2 =>
    p.2.2 - (WithLp.toLp 2 (fun i : Fin 2 =>
      ∑ j : Fin 4, p.1 i j * p.2.1 j) : E 2))
  refine continuous_snd.snd.sub ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fun_prop

private lemma ag_pa4_fixed (A : Mat 4 2) : Continuous (PA A) :=
  ag_pa4_cont.comp (continuous_const.prodMk continuous_id)

private lemma ag_pa3_fixed (B : Mat 3 2) : Continuous (PA B) :=
  ag_pa_cont.comp (continuous_const.prodMk continuous_id)

private lemma ag_shear_lintegral (a : E 3) {f : Mat 4 2 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A : Mat 4 2, f A ∂volume) =
      ∫⁻ B : Mat 3 2, ∫⁻ d : E 2, f (agMatrix a B d) ∂volume ∂volume := by
  have h1 : (∫⁻ B : Mat 3 2, ∫⁻ d : E 2, f (agMatrix a B d) ∂volume ∂volume) =
      ∫⁻ d : E 2, ∫⁻ B : Mat 3 2, f (agMatrix a B d) ∂volume ∂volume :=
    lintegral_lintegral_swap (hf.comp (ag_matrix_cont a).measurable).aemeasurable
  rw [h1]
  have hcons_cont : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → Fin 3 → ℝ) =>
      (Matrix.of fun i => Fin.cons (p.1 i) (p.2 i) : Mat 4 2)) := by
    change Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → Fin 3 → ℝ) =>
      fun i : Fin 2 => (Fin.cons (p.1 i) (p.2 i) : Fin 4 → ℝ))
    refine continuous_pi fun i => continuous_pi fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.cons_zero]; fun_prop
    · simp only [Fin.cons_succ]; fun_prop
  have htrans (d : E 2) :
      (∫⁻ B : Mat 3 2, f (agMatrix a B d) ∂volume) =
        ∫⁻ B : Mat 3 2, f (Matrix.of fun i => Fin.cons (d i) (B i)) ∂volume := by
    let shift : Fin 2 → Fin 3 → ℝ := fun i j => d i * a j
    have hmp := measurePreserving_add_right (volume : Measure (Fin 2 → Fin 3 → ℝ)) shift
    have hm : Measurable (fun B : Fin 2 → Fin 3 → ℝ =>
        f (Matrix.of fun i => Fin.cons (d i) (B i))) :=
      (hf.comp hcons_cont.measurable).comp (measurable_const.prodMk measurable_id)
    have heq := hmp.lintegral_comp hm
    refine (lintegral_congr fun (B : Fin 2 → Fin 3 → ℝ) => ?_).trans heq
    change f (agMatrix a (Matrix.of B) d) = f (Matrix.of fun i => Fin.cons (d i) ((B + shift) i))
    have hmat : agMatrix a (Matrix.of B) d = Matrix.of (fun i => Fin.cons (d i) ((B + shift) i)) := by
      ext i j
      exact Fin.cases (by simp [agMatrix]) (fun k => by simp [agMatrix, shift]) j
    rw [hmat]
  simp_rw [htrans]
  have hlp : (∫⁻ d : E 2, ∫⁻ B : Mat 3 2, f (Matrix.of fun i => Fin.cons (d i) (B i)) ∂volume ∂volume) =
      ∫⁻ d : Fin 2 → ℝ, ∫⁻ B : Fin 2 → Fin 3 → ℝ,
        f (Matrix.of fun i => Fin.cons (d i) (B i)) ∂volume ∂volume := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 2)
    have hm : Measurable (fun d : Fin 2 → ℝ =>
        ∫⁻ B : Fin 2 → Fin 3 → ℝ, f (Matrix.of fun i => Fin.cons (d i) (B i)) ∂volume) :=
      (hf.comp hcons_cont.measurable).lintegral_prod_right'
    exact hmp.lintegral_comp hm
  rw [hlp]
  let e4 : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have he4 : MeasurePreserving e4 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  let e24 : (Fin 2 → Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    MeasurableEquiv.finTwoArrow
  have he24 : MeasurePreserving e24 volume volume :=
    volume_preserving_finTwoArrow (Fin 4 → ℝ)
  let e21 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he21 : MeasurePreserving e21 volume volume :=
    volume_preserving_finTwoArrow ℝ
  let e23 : (Fin 2 → Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    MeasurableEquiv.finTwoArrow
  have he23 : MeasurePreserving e23 volume volume :=
    volume_preserving_finTwoArrow (Fin 3 → ℝ)
  have hL : (∫⁻ A : Mat 4 2, f A ∂volume) =
      ∫⁻ d0 : ℝ, ∫⁻ b0 : Fin 3 → ℝ, ∫⁻ d1 : ℝ, ∫⁻ b1 : Fin 3 → ℝ,
        f (Matrix.of (e24.symm (e4.symm (d0, b0), e4.symm (d1, b1))))
        ∂volume ∂volume ∂volume ∂volume := by
    have hstep := (he24.symm.lintegral_comp hf).symm
    change (∫⁻ A : Fin 2 → Fin 4 → ℝ, f A ∂volume) = _
    rw [hstep, Measure.volume_eq_prod (Fin 4 → ℝ) (Fin 4 → ℝ)]
    have hm24 : Measurable (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => f (e24.symm p)) :=
      hf.comp e24.symm.measurable
    rw [MeasureTheory.lintegral_prod (fun p => f (e24.symm p)) hm24.aemeasurable]
    have hstep2 : (∫⁻ r0 : Fin 4 → ℝ, ∫⁻ r1 : Fin 4 → ℝ, f (e24.symm (r0, r1)) ∂volume ∂volume) =
        ∫⁻ p0 : ℝ × (Fin 3 → ℝ), ∫⁻ p1 : ℝ × (Fin 3 → ℝ),
          f (e24.symm (e4.symm p0, e4.symm p1)) ∂volume ∂volume := by
      have hm1 : Measurable (fun r0 : Fin 4 → ℝ => ∫⁻ r1 : Fin 4 → ℝ, f (e24.symm (r0, r1)) ∂volume) :=
        (hf.comp e24.symm.measurable).lintegral_prod_right'
      rw [← he4.symm.lintegral_comp hm1]
      refine lintegral_congr fun p0 => ?_
      have hm2 : Measurable (fun r1 : Fin 4 → ℝ => f (e24.symm (e4.symm p0, r1))) :=
        (hf.comp e24.symm.measurable).comp (measurable_const.prodMk measurable_id)
      exact (he4.symm.lintegral_comp hm2).symm
    rw [hstep2, Measure.volume_eq_prod ℝ (Fin 3 → ℝ)]
    have hm_outer : Measurable (fun p0 : ℝ × (Fin 3 → ℝ) =>
        ∫⁻ p1 : ℝ × (Fin 3 → ℝ), f (e24.symm (e4.symm p0, e4.symm p1))
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ)))) :=
      ((hf.comp e24.symm.measurable).comp
        (e4.symm.measurable.prodMap e4.symm.measurable)).lintegral_prod_right'
    rw [lintegral_prod _ hm_outer.aemeasurable]
    refine lintegral_congr fun d0 => lintegral_congr fun b0 => ?_
    exact lintegral_prod _ (((hf.comp e24.symm.measurable).comp
      (e4.symm.measurable.prodMap e4.symm.measurable)).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
  have hR : (∫⁻ d : Fin 2 → ℝ, ∫⁻ B : Fin 2 → Fin 3 → ℝ,
        f (Matrix.of fun i => Fin.cons (d i) (B i)) ∂volume ∂volume) =
      ∫⁻ d0 : ℝ, ∫⁻ d1 : ℝ, ∫⁻ b0 : Fin 3 → ℝ, ∫⁻ b1 : Fin 3 → ℝ,
        f (Matrix.of fun i => Fin.cons (e21.symm (d0, d1) i) (e23.symm (b0, b1) i))
        ∂volume ∂volume ∂volume ∂volume := by
    have hm1 : Measurable (fun d : Fin 2 → ℝ =>
        ∫⁻ B : Fin 2 → Fin 3 → ℝ, f (Matrix.of fun i => Fin.cons (d i) (B i)) ∂volume) :=
      (hf.comp hcons_cont.measurable).lintegral_prod_right'
    rw [← he21.symm.lintegral_comp hm1, Measure.volume_eq_prod ℝ ℝ]
    have hm1' : Measurable (fun p : ℝ × ℝ =>
        ∫⁻ B : Fin 2 → Fin 3 → ℝ, f (Matrix.of fun i => Fin.cons (e21.symm p i) (B i)) ∂volume) :=
      hm1.comp e21.symm.measurable
    rw [lintegral_prod _ hm1'.aemeasurable]
    refine lintegral_congr fun d0 => lintegral_congr fun d1 => ?_
    have hm2 : Measurable (fun B : Fin 2 → Fin 3 → ℝ =>
        f (Matrix.of fun i => Fin.cons (e21.symm (d0, d1) i) (B i))) :=
      (hf.comp hcons_cont.measurable).comp (measurable_const.prodMk measurable_id)
    rw [← he23.symm.lintegral_comp hm2, Measure.volume_eq_prod (Fin 3 → ℝ) (Fin 3 → ℝ)]
    exact lintegral_prod _ (hm2.comp e23.symm.measurable).aemeasurable
  rw [hL, hR]
  refine lintegral_congr fun d0 => ?_
  have hmeas_mid : Measurable (fun p : (Fin 3 → ℝ) × ℝ =>
      ∫⁻ b1 : Fin 3 → ℝ,
        f (Matrix.of (e24.symm (e4.symm (d0, p.1), e4.symm (p.2, b1)))) ∂volume) := by
    have hm_all : Measurable (fun q : ((Fin 3 → ℝ) × ℝ) × (Fin 3 → ℝ) =>
        f (Matrix.of (e24.symm (e4.symm (d0, q.1.1), e4.symm (q.1.2, q.2))))) :=
      (hf.comp e24.symm.measurable).comp
        ((e4.symm.measurable.comp (measurable_const.prodMk measurable_fst.fst)).prodMk
          (e4.symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd)))
    exact hm_all.lintegral_prod_right'
  rw [lintegral_lintegral_swap hmeas_mid.aemeasurable]
  refine lintegral_congr fun d1 => lintegral_congr fun b0 => lintegral_congr fun b1 => ?_
  congr 1
  ext i j
  fin_cases i <;> refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [e24, e4, e21, e23, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinSuccAbove]

private lemma ag_box_shear_mem {b : ℝ} (hb : 0 < b) {a : E 3} (ha : ‖a‖ ≤ 1)
    {A : Mat 4 2} (hA : A ∈ box 4 2 b) :
    let d : E 2 := WithLp.toLp 2 (fun i => A i 0)
    let B : Mat 3 2 := Matrix.of (fun i j => A i j.succ - A i 0 * a j)
    agMatrix a B d = A ∧ B ∈ box 3 2 (2 * b) ∧ d ∈ Metric.closedBall (0 : E 2) (2 * b) := by
  intro d B
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [agMatrix, d]
    · simp [agMatrix, B, d]
  · intro i j
    change |A i j.succ - A i 0 * a j| ≤ 2 * b
    have h1 : |A i j.succ| ≤ b := hA i j.succ
    have h2 : |A i 0| ≤ b := hA i 0
    have h3 : |a j| ≤ 1 := (PiLp.norm_apply_le a j).trans ha
    calc |A i j.succ - A i 0 * a j|
        ≤ |A i j.succ| + |A i 0 * a j| := abs_sub _ _
      _ = |A i j.succ| + |A i 0| * |a j| := by rw [abs_mul]
      _ ≤ b + b * 1 := add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) hb.le)
      _ = 2 * b := by ring
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖d‖ ^ 2 ≤ (2 * b) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : |A 0 0| ≤ b := hA 0 0
      have h1 : |A 1 0| ≤ b := hA 1 0
      have h0' : ‖d 0‖ ^ 2 ≤ b ^ 2 := by
        simpa [d, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
      have h1' : ‖d 1‖ ^ 2 ≤ b ^ 2 := by
        simpa [d, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith
    nlinarith [norm_nonneg d]

private lemma ag_shear_box_le {b : ℝ} (hb : 0 < b) {a : E 3} (ha : ‖a‖ ≤ 1)
    {f : Mat 4 2 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A in box 4 2 b, f A ∂volume) ≤
      ∫⁻ B in box 3 2 (2 * b), ∫⁻ d, f (agMatrix a B d) ∂agSlopes b ∂volume := by
  have hbox4 : MeasurableSet (box 4 2 b) := by
    have h : box 4 2 b = ⋂ i : Fin 2, ⋂ j : Fin 4, {A : Mat 4 2 | |A i j| ≤ b} := by
      ext A; simp [box]
    rw [h]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le (show Continuous (fun A : Mat 4 2 => A i j) by fun_prop).measurable.abs
        measurable_const
  have hbox3 : MeasurableSet (box 3 2 (2 * b)) := by
    have h : box 3 2 (2 * b) =
        ⋂ i : Fin 2, ⋂ j : Fin 3, {B : Mat 3 2 | |B i j| ≤ 2 * b} := by
      ext B; simp [box]
    rw [h]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le (show Continuous (fun B : Mat 3 2 => B i j) by fun_prop).measurable.abs
        measurable_const
  rw [← lintegral_indicator hbox4, ag_shear_lintegral a (hf.indicator hbox4)]
  rw [← lintegral_indicator hbox3]
  refine lintegral_mono fun B => ?_
  by_cases hB : B ∈ box 3 2 (2 * b)
  · rw [Set.indicator_of_mem hB]
    unfold agSlopes
    rw [← lintegral_indicator (isCompact_closedBall (0 : E 2) (2 * b)).measurableSet]
    refine lintegral_mono fun d => ?_
    by_cases hA : agMatrix a B d ∈ box 4 2 b
    · obtain ⟨heq, _, hd⟩ := ag_box_shear_mem hb ha hA
      have hd_eq : d = WithLp.toLp 2 (fun i => agMatrix a B d i 0) := by
        ext i; simp [agMatrix]
      rw [← hd_eq] at hd
      rw [Set.indicator_of_mem hA, Set.indicator_of_mem hd]
    · rw [Set.indicator_of_notMem hA]; exact bot_le
  · rw [Set.indicator_of_notMem hB]
    have hzero : ∀ d : E 2, (box 4 2 b).indicator f (agMatrix a B d) = 0 := by
      intro d
      refine Set.indicator_of_notMem ?_ _
      intro hA
      obtain ⟨_, hB', _⟩ := ag_box_shear_mem hb ha hA
      have hBeq : B = Matrix.of (fun i j => agMatrix a B d i j.succ - agMatrix a B d i 0 * a j) := by
        ext i j; simp [agMatrix]
      rw [← hBeq] at hB'
      exact hB hB'
    simp_rw [hzero, lintegral_zero]
    exact le_rfl

private def agAnnKernel (t : ℝ) (z : E 2) : ℝ :=
  (2 * Real.pi) ^ (-(2 : ℝ)) *
    ∫ ξ : E 2, psiDyadic (t • ξ) * Real.cos (inner ℝ z ξ)

private lemma ag_cutoff_cont : Continuous (cutoff : E 2 → ℝ) :=
  Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_norm.pow 2))

private lemma ag_psiDyadic_cont : Continuous (psiDyadic : E 2 → ℝ) :=
  ag_cutoff_cont.sub (ag_cutoff_cont.comp (continuous_const_smul (2 : ℝ)))

private lemma ag_psiDyadic_hcs : HasCompactSupport (psiDyadic : E 2 → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E 2) 2) fun x hx => ?_
  have hx' : Real.sqrt 2 ≤ ‖x‖ := by
    have h2 : 2 < ‖x‖ := by simpa using hx
    have hs : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  exact psiDyadic_eq_zero_of_sqrt_two_le_norm hx'

private lemma ag_psiDyadic_int {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E 2 => psiDyadic (t • ξ)) volume :=
  (ag_psiDyadic_cont.integrable_of_hasCompactSupport ag_psiDyadic_hcs).comp_smul ht.ne'

private lemma ag_psiDyadic_abs_int {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E 2 => |psiDyadic (t • ξ)|) volume :=
  (ag_psiDyadic_int ht).norm

private lemma ag_cutoff_int {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E 2 => cutoff (t • ξ)) volume := by
  have hcs : HasCompactSupport (cutoff : E 2 → ℝ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E 2) 2) fun x hx => ?_
    have h2 : 2 < ‖x‖ := by simpa using hx
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  exact (ag_cutoff_cont.integrable_of_hasCompactSupport hcs).comp_smul ht.ne'

private lemma ag_annKernel_cont (t : ℝ) (ht : 0 < t) : Continuous (agAnnKernel t) := by
  unfold agAnnKernel
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun ξ => |psiDyadic (t • ξ)|) ?_ ?_
    (ag_psiDyadic_abs_int ht) ?_
  · intro z
    exact ((ag_psiDyadic_cont.comp (continuous_const_smul t)).mul
      (Real.continuous_cos.comp (innerSL ℝ z).continuous)).aestronglyMeasurable
  · intro z
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · filter_upwards with ξ
    have hc : Continuous (fun z : E 2 => inner ℝ z ξ) := by
      have heq : (fun z : E 2 => inner ℝ z ξ) = fun z => inner ℝ ξ z :=
        funext fun z => real_inner_comm ξ z
      rw [heq]
      exact (innerSL ℝ ξ).continuous
    exact continuous_const.mul (Real.continuous_cos.comp hc)

private lemma ag_annKernel_bound :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ t : ℝ, 0 < t → ∀ z : E 2,
      |agAnnKernel t z| ≤ C0 * t ^ (-(2 : ℝ)) := by
  let I : ℝ := ∫ η : E 2, |psiDyadic η|
  refine ⟨(2 * Real.pi) ^ (-(2 : ℝ)) * (I + 1), by positivity, ?_⟩
  intro t ht z
  unfold agAnnKernel
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ (-(2 : ℝ)))]
  have h1 : |∫ ξ : E 2, psiDyadic (t • ξ) * Real.cos (inner ℝ z ξ)| ≤
      ∫ ξ : E 2, |psiDyadic (t • ξ)| := by
    calc |∫ ξ : E 2, psiDyadic (t • ξ) * Real.cos (inner ℝ z ξ)|
        ≤ ∫ ξ : E 2, |psiDyadic (t • ξ) * Real.cos (inner ℝ z ξ)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ξ : E 2, |psiDyadic (t • ξ)| := by
          refine integral_mono ?_ (ag_psiDyadic_abs_int ht) fun ξ => ?_
          · exact ((ag_psiDyadic_abs_int ht).mono'
              ((ag_psiDyadic_cont.comp (continuous_const_smul t)).mul
                (Real.continuous_cos.comp (innerSL ℝ z).continuous)).aestronglyMeasurable
              (ae_of_all _ fun ξ => by
                dsimp only [Function.comp_apply, Pi.mul_apply]
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))).abs
          · rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : (∫ ξ : E 2, |psiDyadic (t • ξ)|) = t ^ (-(2 : ℝ)) * I := by
    rw [Measure.integral_comp_smul_of_nonneg (μ := volume) (f := fun η : E 2 => |psiDyadic η|) t]
    · simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
        Real.rpow_neg ht.le, Real.rpow_two, I]
    · exact ht.le
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  calc (2 * Real.pi) ^ (-(2 : ℝ)) *
        |∫ ξ : E 2, psiDyadic (t • ξ) * Real.cos (inner ℝ z ξ)|
      ≤ (2 * Real.pi) ^ (-(2 : ℝ)) * (t ^ (-(2 : ℝ)) * I) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)
    _ ≤ (2 * Real.pi) ^ (-(2 : ℝ)) * (I + 1) * t ^ (-(2 : ℝ)) := by
        nlinarith [show (0 : ℝ) < (2 * Real.pi) ^ (-(2 : ℝ)) by positivity,
          show (0 : ℝ) < t ^ (-(2 : ℝ)) by positivity]

private lemma ag_annKernel_lip :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ t : ℝ, 0 < t → ∀ z z' : E 2,
      |agAnnKernel t z - agAnnKernel t z'| ≤ C1 * t ^ (-(3 : ℝ)) * ‖z - z'‖ := by
  let g : E 2 → ℝ := fun η => |psiDyadic η| * ‖η‖
  have hg_cont : Continuous g := (ag_psiDyadic_cont.abs).mul continuous_norm
  have hg_hcs : HasCompactSupport g := ag_psiDyadic_hcs.norm.mul_right
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_hcs
  let I : ℝ := ∫ η : E 2, g η
  refine ⟨(2 * Real.pi) ^ (-(2 : ℝ)) * (I + 1), by positivity, ?_⟩
  intro t ht z z'
  have hint (w : E 2) :
      Integrable (fun ξ : E 2 => psiDyadic (t • ξ) * Real.cos (inner ℝ w ξ)) volume :=
    (ag_psiDyadic_abs_int ht).mono'
      ((ag_psiDyadic_cont.comp (continuous_const_smul t)).mul
        (Real.continuous_cos.comp (innerSL ℝ w).continuous)).aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  unfold agAnnKernel
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ (-(2 : ℝ))),
    ← integral_sub (hint z) (hint z')]
  have hg_scale : Integrable (fun ξ : E 2 => g (t • ξ)) volume :=
    hg_int.comp_smul ht.ne'
  have h1 : |∫ ξ : E 2, (psiDyadic (t • ξ) * Real.cos (inner ℝ z ξ) -
      psiDyadic (t • ξ) * Real.cos (inner ℝ z' ξ))| ≤
      (t⁻¹ * ‖z - z'‖) * ∫ ξ : E 2, g (t • ξ) := by
    calc |∫ ξ : E 2, (psiDyadic (t • ξ) * Real.cos (inner ℝ z ξ) -
            psiDyadic (t • ξ) * Real.cos (inner ℝ z' ξ))|
        ≤ ∫ ξ : E 2, |psiDyadic (t • ξ) * Real.cos (inner ℝ z ξ) -
            psiDyadic (t • ξ) * Real.cos (inner ℝ z' ξ)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ξ : E 2, (t⁻¹ * ‖z - z'‖) * g (t • ξ) := by
          refine integral_mono ((hint z).sub (hint z')).abs (hg_scale.const_mul _) fun ξ => ?_
          rw [← mul_sub, abs_mul]
          have hcos : |Real.cos (inner ℝ z ξ) - Real.cos (inner ℝ z' ξ)| ≤
              ‖z - z'‖ * ‖ξ‖ := by
            calc |Real.cos (inner ℝ z ξ) - Real.cos (inner ℝ z' ξ)|
                ≤ |inner ℝ z ξ - inner ℝ z' ξ| := by
                  simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul _ _
              _ = |inner ℝ (z - z') ξ| := by rw [inner_sub_left]
              _ ≤ ‖z - z'‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
          have hnorm : ‖t • ξ‖ = t * ‖ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht.le]
          calc |psiDyadic (t • ξ)| * |Real.cos (inner ℝ z ξ) - Real.cos (inner ℝ z' ξ)|
              ≤ |psiDyadic (t • ξ)| * (‖z - z'‖ * ‖ξ‖) :=
                mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
            _ = (t⁻¹ * ‖z - z'‖) * (|psiDyadic (t • ξ)| * ‖t • ξ‖) := by
                rw [hnorm]; field_simp
      _ = (t⁻¹ * ‖z - z'‖) * ∫ ξ : E 2, g (t • ξ) := integral_const_mul _ _
  have h2 : (∫ ξ : E 2, g (t • ξ)) = t ^ (-(2 : ℝ)) * I := by
    rw [Measure.integral_comp_smul_of_nonneg (μ := volume) (f := g) t]
    · simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
        Real.rpow_neg ht.le, Real.rpow_two, I]
    · exact ht.le
  have hpow : t⁻¹ * t ^ (-(2 : ℝ)) = t ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
    norm_num
  have hI0 : 0 ≤ I := integral_nonneg fun _ => by unfold g; positivity
  calc (2 * Real.pi) ^ (-(2 : ℝ)) *
        |∫ ξ : E 2, (psiDyadic (t • ξ) * Real.cos (inner ℝ z ξ) -
          psiDyadic (t • ξ) * Real.cos (inner ℝ z' ξ))|
      ≤ (2 * Real.pi) ^ (-(2 : ℝ)) * ((t⁻¹ * ‖z - z'‖) * (t ^ (-(2 : ℝ)) * I)) :=
        mul_le_mul_of_nonneg_left (h1.trans (by rw [h2])) (by positivity)
    _ = (2 * Real.pi) ^ (-(2 : ℝ)) * I * (t⁻¹ * t ^ (-(2 : ℝ))) * ‖z - z'‖ := by ring
    _ = (2 * Real.pi) ^ (-(2 : ℝ)) * I * t ^ (-(3 : ℝ)) * ‖z - z'‖ := by rw [hpow]
    _ ≤ (2 * Real.pi) ^ (-(2 : ℝ)) * (I + 1) * t ^ (-(3 : ℝ)) * ‖z - z'‖ := by
        gcongr; linarith

private lemma ag_ibp_1d {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : ∀ u : ℝ, 3 / 2 < |u| → g u = 0) {a : ℝ} (ha : a ≠ 0) :
    ∫ u in (-2 : ℝ)..2, (g u : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) =
      (Complex.I * (a : ℂ))⁻¹ *
        ∫ u in (-2 : ℝ)..2, ((deriv g u : ℝ) : ℂ) *
          Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) := by
  let F : ℝ → ℂ := fun u => (g u : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)
  have hF_deriv : ∀ u ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt F (((deriv g u : ℝ) : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) +
        (g u : ℂ) * (-(Complex.I * (a : ℂ)) *
          Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (g x : ℂ)) ((deriv g u : ℝ) : ℂ) u :=
      ((hg.differentiable (by decide) u).hasDerivAt).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => -((a * x : ℝ) : ℂ) * Complex.I)
        (-(Complex.I * (a : ℂ))) u := by
      have hl : HasDerivAt (fun x : ℝ => -(Complex.I * (a : ℂ)) * (x : ℂ))
          (-(Complex.I * (a : ℂ)) * 1) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-(Complex.I * (a : ℂ)))
      have hEq : (fun x : ℝ => -((a * x : ℝ) : ℂ) * Complex.I) =
          fun x : ℝ => -(Complex.I * (a : ℂ)) * (x : ℂ) := by
        ext x; push_cast; ring
      rw [hEq]; simpa using hl
    exact h1.mul (h2.cexp.congr_deriv (by ring))
  have h1_int : IntervalIntegrable (fun u : ℝ => ((deriv g u : ℝ) : ℂ) *
      Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)) volume (-2) 2 :=
    ((Complex.continuous_ofReal.comp (hg.continuous_deriv le_rfl)).mul
      (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul
          continuous_const))).intervalIntegrable _ _
  have h2_int : IntervalIntegrable (fun u : ℝ => (g u : ℂ) *
      (-(Complex.I * (a : ℂ)) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I))) volume (-2) 2 :=
    ((Complex.continuous_ofReal.comp hg.continuous).mul
      (continuous_const.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul
          continuous_const)))).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (h1_int.add h2_int)
  have hF2 : F 2 = 0 := by dsimp [F]; rw [hsupp 2 (by norm_num)]; simp
  have hFm2 : F (-2) = 0 := by dsimp [F]; rw [hsupp (-2) (by norm_num)]; simp
  rw [hF2, hFm2, sub_self, intervalIntegral.integral_add h1_int h2_int] at hFTC
  have hrew : (∫ u in (-2 : ℝ)..2, (g u : ℂ) *
        (-(Complex.I * (a : ℂ)) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I))) =
      -(Complex.I * (a : ℂ)) * ∫ u in (-2 : ℝ)..2, (g u : ℂ) *
        Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [hrew] at hFTC
  have hia : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
  have hmul : (Complex.I * (a : ℂ)) *
      ∫ u in (-2 : ℝ)..2, (g u : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) =
      ∫ u in (-2 : ℝ)..2, ((deriv g u : ℝ) : ℂ) *
        Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I) := by
    linear_combination -hFTC
  rw [← hmul, inv_mul_cancel_left₀ hia]

private lemma ag_deriv_vanish {g : ℝ → ℝ} (hsupp : ∀ u : ℝ, 3 / 2 < |u| → g u = 0) :
    ∀ u : ℝ, 3 / 2 < |u| → deriv g u = 0 := by
  intro u hu
  have hopen : IsOpen {x : ℝ | 3 / 2 < |x|} := isOpen_lt continuous_const continuous_abs
  have hev : g =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := Filter.eventually_of_mem (hopen.mem_nhds hu) hsupp
  rw [hev.deriv_eq, deriv_const]

private lemma ag_ibp_n (N : ℕ) :
    ∀ {g : ℝ → ℝ}, ContDiff ℝ (N : ℕ) g →
      (∀ u : ℝ, 3 / 2 < |u| → g u = 0) →
      ∀ {a : ℝ}, a ≠ 0 →
        ‖∫ u in (-2 : ℝ)..2, (g u : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)‖ ≤
          (|a| ^ N)⁻¹ * ∫ u in (-2 : ℝ)..2, |(deriv^[N] g) u| := by
  induction N with
  | zero =>
    intro g _ _ a _
    simp only [pow_zero, inv_one, one_mul, Function.iterate_zero, id_eq]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -((a * u : ℝ) : ℂ) * Complex.I = ((-(a * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  | succ N ih =>
    intro g hg hsupp a ha
    have h1 := ag_ibp_1d (hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))) hsupp ha
    have hdg : ContDiff ℝ (N : ℕ) (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    have hrec := ih hdg (ag_deriv_vanish hsupp) ha
    rw [h1, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc |a|⁻¹ * ‖∫ u in (-2 : ℝ)..2, ((deriv g u : ℝ) : ℂ) *
            Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)‖
        ≤ |a|⁻¹ * ((|a| ^ N)⁻¹ * ∫ u in (-2 : ℝ)..2, |(deriv^[N] (deriv g)) u|) :=
          mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = (|a| ^ (N + 1))⁻¹ * ∫ u in (-2 : ℝ)..2, |(deriv^[N + 1] g) u| := by
          rw [Function.iterate_succ_apply, pow_succ', mul_inv, mul_assoc]

private lemma ag_cutoff_decay (N : ℕ) :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ {t : ℝ}, 0 < t → ∀ w : E 2, w ≠ 0 →
      ‖∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
          Complex.exp (-((inner ℝ w ξ : ℝ) : ℂ) * Complex.I) ∂volume‖ ≤
        C_N * t ^ ((N : ℝ) - 2) / ‖w‖ ^ N := by
  let g2 : ℝ → ℝ → ℝ := fun u v => Real.smoothTransition (2 - (u ^ 2 + v ^ 2))
  have hg2_eq : ∀ ξ : E 2, g2 (ξ 0) (ξ 1) = cutoff ξ := fun ξ => by
    dsimp [g2, cutoff]; congr 1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hg2_symm : ∀ u v, g2 u v = g2 v u := fun u v => by dsimp [g2]; ring_nf
  have hg2_supp : ∀ u v, 3 / 2 < |u| → g2 u v = 0 := fun u v hu => by
    dsimp [g2]
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs u, sq_nonneg v])
  let φ : ℝ × ℝ → ℝ := fun p => g2 p.1 p.2
  have hφ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
  have hD_cont : Continuous fun p : ℝ × ℝ => (deriv^[N] (fun u => g2 u p.2)) p.1 := by
    let e₁ : ℝ × ℝ := (1, 0)
    have hEq : (fun p : ℝ × ℝ => (deriv^[N] (fun u => g2 u p.2)) p.1) =
        fun p => iteratedFDeriv ℝ N φ p (fun _ => e₁) := by
      ext ⟨u, v⟩
      have hcomp : ∀ n : ℕ, (fun s : ℝ => iteratedFDeriv ℝ n φ (s, v) (fun _ => e₁)) =
          deriv^[n] (fun s : ℝ => g2 s v) := by
        intro n
        induction n with
        | zero => ext s; simp [φ]
        | succ n ih =>
          rw [Function.iterate_succ']
          ext s
          have hφ_it : ContDiff ℝ 1 (iteratedFDeriv ℝ n φ) :=
            hφ_cd.iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
          have hcd_n : ContDiff ℝ 1 (fun x : ℝ × ℝ => iteratedFDeriv ℝ n φ x (fun _ => e₁)) :=
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℝ
              (fun _ => e₁)).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp hφ_it
          have hcurve : HasDerivAt (fun r : ℝ => (r, v)) e₁ s := by
            simpa [e₁] using (hasDerivAt_id s).prodMk (hasDerivAt_const s v)
          have hfderiv := (hcd_n.differentiable (by decide) (s, v)).hasFDerivAt.comp_hasDerivAt s hcurve
          have hval : deriv (fun r : ℝ => iteratedFDeriv ℝ n φ (r, v) (fun _ => e₁)) s =
              fderiv ℝ (fun x : ℝ × ℝ => iteratedFDeriv ℝ n φ x (fun _ => e₁)) (s, v) e₁ :=
            hfderiv.deriv
          rw [Function.comp_apply, ← ih, hval]
          have hlin : fderiv ℝ (fun x : ℝ × ℝ => iteratedFDeriv ℝ n φ x (fun _ => e₁)) (s, v) e₁ =
              fderiv ℝ (iteratedFDeriv ℝ n φ) (s, v) e₁ (fun _ => e₁) := by
            let L : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
              ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℝ (fun _ => e₁)
            have h1 := L.hasFDerivAt.comp (s, v) (hφ_it.differentiable (by decide) (s, v)).hasFDerivAt
            have h2 : (fun x : ℝ × ℝ => iteratedFDeriv ℝ n φ x (fun _ => e₁)) =
                L ∘ iteratedFDeriv ℝ n φ := rfl
            rw [h2, h1.fderiv]; rfl
          rw [hlin]
          exact iteratedFDeriv_succ_apply_left (n := n) (f := φ) (x := (s, v)) (m := fun _ => e₁)
      exact (congrFun (hcomp N) u).symm
    rw [hEq]
    have h1 : Continuous (iteratedFDeriv ℝ N φ) :=
      (hφ_cd.iteratedFDeriv_right (m := 0) (WithTop.coe_le_coe.mpr le_top)).continuous
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => ℝ × ℝ) ℝ
      (fun _ => e₁)).continuous).comp h1
  have hbox : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hbox.exists_bound_of_continuousOn hD_cont.continuousOn
  let M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM'_le : ∀ u ∈ Icc (-2 : ℝ) 2, ∀ v ∈ Icc (-2 : ℝ) 2,
      |(deriv^[N] (fun s => g2 s v)) u| ≤ M' := fun u hu v hv => by
    have h := hM (u, v) ⟨hu, hv⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left M 1)
  have h1d : ∀ a b : ℝ, a ≠ 0 →
      ‖∫ p : ℝ × ℝ, (g2 p.1 p.2 : ℂ) *
          Complex.exp (-((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I) ∂volume‖ ≤
        16 * M' / |a| ^ N := by
    intro a b ha
    let H : ℝ × ℝ → ℂ := fun p =>
      (g2 p.1 p.2 : ℂ) * Complex.exp (-((a * p.1 + b * p.2 : ℝ) : ℂ) * Complex.I)
    have hH_int : Integrable H volume := by
      have hc : Continuous H :=
        (Complex.continuous_ofReal.comp hφ_cd.continuous).mul
          (Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_fst).add
                (continuous_const.mul continuous_snd))).neg).mul continuous_const))
      refine hc.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro hbox fun p hp => ?_
      have hfar : 2 < |p.1| ∨ 2 < |p.2| := by
        by_contra h
        push_neg at h
        exact hp ⟨abs_le.mp h.1, abs_le.mp h.2⟩
      dsimp [H]
      rcases hfar with h1 | h2
      · rw [hg2_supp p.1 p.2 (by linarith)]; simp
      · rw [hg2_symm, hg2_supp p.2 p.1 (by linarith)]; simp
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
      integral_prod_symm H hH_int]
    have houter : ∀ v : ℝ, v ∉ Icc (-2 : ℝ) 2 → ∫ u : ℝ, H (u, v) = 0 := by
      intro v hv
      have hzero : ∀ u : ℝ, H (u, v) = 0 := fun u => by
        have hv' : 2 < |v| := by
          by_contra h; push_neg at h; exact hv (abs_le.mp h)
        dsimp [H]; rw [hg2_symm, hg2_supp v u (by linarith)]; simp
      simp [hzero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houter]
    have hbound : ∀ v ∈ Icc (-2 : ℝ) 2, ‖∫ u : ℝ, H (u, v)‖ ≤ 4 * M' / |a| ^ N := by
      intro v hv
      have hinner_supp : ∀ u : ℝ, u ∉ Ioc (-2 : ℝ) 2 → H (u, v) = 0 := by
        intro u hu
        have hu' : 3 / 2 < |u| := by
          by_contra h; push_neg at h
          have ⟨h1, h2⟩ := abs_le.mp h
          exact hu ⟨by linarith, by linarith⟩
        dsimp [H]; rw [hg2_supp u v hu']; simp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hinner_supp,
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
      have hfac : ∀ u : ℝ, H (u, v) =
          Complex.exp (-((b * v : ℝ) : ℂ) * Complex.I) *
            ((g2 u v : ℂ) * Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)) := fun u => by
        dsimp [H]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hfac]
      rw [intervalIntegral.integral_const_mul, norm_mul,
        show -((b * v : ℝ) : ℂ) * Complex.I = ((-(b * v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      have hg_cd : ContDiff ℝ (N : ℕ) (fun u => g2 u v) :=
        (hφ_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by exact_mod_cast le_top)
      have hibp := ag_ibp_n N hg_cd (fun u hu => hg2_supp u v hu) ha
      have hint_le : (∫ u in (-2 : ℝ)..2, |(deriv^[N] (fun s => g2 s v)) u|) ≤ 4 * M' := by
        have hle := intervalIntegral.integral_mono_on (by norm_num : (-2 : ℝ) ≤ 2)
          ((hD_cont.comp (continuous_id.prodMk continuous_const)).abs.intervalIntegrable _ _)
          (intervalIntegrable_const (μ := (volume : Measure ℝ)) (c := M'))
          (fun u hu => hM'_le u hu v hv)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        exact hle.trans_eq (by ring)
      calc ‖∫ u in (-2 : ℝ)..2, (g2 u v : ℂ) *
              Complex.exp (-((a * u : ℝ) : ℂ) * Complex.I)‖
          ≤ (|a| ^ N)⁻¹ * ∫ u in (-2 : ℝ)..2, |(deriv^[N] (fun s => g2 s v)) u| := hibp
        _ ≤ (|a| ^ N)⁻¹ * (4 * M') := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 4 * M' / |a| ^ N := by ring
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-2 : ℝ) 2)) := by
      constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    calc ‖∫ v in Icc (-2 : ℝ) 2, ∫ u : ℝ, H (u, v) ∂volume ∂volume‖
        ≤ ∫ v in Icc (-2 : ℝ) 2, ‖∫ u : ℝ, H (u, v) ∂volume‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _v in Icc (-2 : ℝ) 2, (4 * M' / |a| ^ N) ∂volume := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const (4 * M' / |a| ^ N)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
          exact hbound v hv
      _ = 16 * M' / |a| ^ N := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
          ring
  refine ⟨16 * M' * (Real.sqrt 2) ^ N, by positivity, ?_⟩
  intro t ht w hw
  have hchg : (∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
        Complex.exp (-((inner ℝ w ξ : ℝ) : ℂ) * Complex.I) ∂volume) =
      (t ^ (-(2 : ℝ))) • ∫ η : E 2, (cutoff η : ℂ) *
        Complex.exp (-((inner ℝ (t⁻¹ • w) η : ℝ) : ℂ) * Complex.I) ∂volume := by
    let F : E 2 → ℂ := fun η =>
      (cutoff η : ℂ) * Complex.exp (-((inner ℝ (t⁻¹ • w) η : ℝ) : ℂ) * Complex.I)
    have hEq : (fun ξ : E 2 => (cutoff (t • ξ) : ℂ) *
        Complex.exp (-((inner ℝ w ξ : ℝ) : ℂ) * Complex.I)) = fun ξ => F (t • ξ) := by
      ext ξ
      dsimp [F]
      congr 2
      rw [inner_smul_left, inner_smul_right]
      simp [ht.ne']
    rw [hEq, Measure.integral_comp_smul_of_nonneg (μ := volume) (f := F) t]
    · simp only [finrank_euclideanSpace, Fintype.card_fin, Real.rpow_neg ht.le, Real.rpow_two,
        inv_pow]
      rfl
    · exact ht.le
  rw [hchg, norm_smul, Real.norm_of_nonneg (by positivity)]
  let u : E 2 := t⁻¹ • w
  have hu_norm : ‖u‖ = t⁻¹ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  let e : E 2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have h2d : (∫ η : E 2, (cutoff η : ℂ) *
        Complex.exp (-((inner ℝ u η : ℝ) : ℂ) * Complex.I) ∂volume) =
      ∫ p : ℝ × ℝ, (g2 p.1 p.2 : ℂ) *
        Complex.exp (-((u 0 * p.1 + u 1 * p.2 : ℝ) : ℂ) * Complex.I) ∂volume := by
    have hcomp := hmp.integral_comp' (g := fun p : ℝ × ℝ =>
      (g2 p.1 p.2 : ℂ) * Complex.exp (-((u 0 * p.1 + u 1 * p.2 : ℝ) : ℂ) * Complex.I))
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    dsimp only
    have he : e η = (η 0, η 1) := rfl
    rw [he, hg2_eq η]
    congr 2
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [h2d]
  have hmax : ‖u‖ / Real.sqrt 2 ≤ max |u 0| |u 1| := by
    have hsq : ‖u‖ ^ 2 = |u 0| ^ 2 + |u 1| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hm : |u 0| ^ 2 + |u 1| ^ 2 ≤ 2 * (max |u 0| |u 1|) ^ 2 := by
      have h0 : |u 0| ^ 2 ≤ (max |u 0| |u 1|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have h1 : |u 1| ^ 2 ≤ (max |u 0| |u 1|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      calc |u 0| ^ 2 + |u 1| ^ 2
          ≤ (max |u 0| |u 1|) ^ 2 + (max |u 0| |u 1|) ^ 2 := add_le_add h0 h1
        _ = 2 * (max |u 0| |u 1|) ^ 2 := by ring
    have hnonneg : 0 ≤ max |u 0| |u 1| := le_max_of_le_left (abs_nonneg _)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    by_contra hlt
    push_neg at hlt
    have hsqlt : (max |u 0| |u 1| * Real.sqrt 2) ^ 2 < ‖u‖ ^ 2 :=
      pow_lt_pow_left₀ hlt (mul_nonneg hnonneg (Real.sqrt_nonneg 2)) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsqlt
    linarith
  have hcore : ‖∫ p : ℝ × ℝ, (g2 p.1 p.2 : ℂ) *
        Complex.exp (-((u 0 * p.1 + u 1 * p.2 : ℝ) : ℂ) * Complex.I) ∂volume‖ ≤
      16 * M' * (Real.sqrt 2) ^ N / ‖u‖ ^ N := by
    have hu_pos : 0 < ‖u‖ := by
      rw [hu_norm]; exact mul_pos (inv_pos.mpr ht) (norm_pos_iff.mpr hw)
    rcases le_total |u 1| |u 0| with h01 | h10
    · have ha_lb : ‖u‖ / Real.sqrt 2 ≤ |u 0| := by rwa [max_eq_left h01] at hmax
      have ha0 : u 0 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (div_pos hu_pos (Real.sqrt_pos.mpr (by norm_num))) ha_lb)
      refine (h1d (u 0) (u 1) ha0).trans ?_
      have hpow_le : (‖u‖ / Real.sqrt 2) ^ N ≤ |u 0| ^ N :=
        pow_le_pow_left₀ (by positivity) ha_lb N
      rw [div_pow] at hpow_le
      rw [div_le_div_iff₀ (pow_pos (abs_pos.mpr ha0) N) (pow_pos hu_pos N)]
      have hsqrt_pos : 0 < (Real.sqrt 2) ^ N := by positivity
      have hmul := (div_le_iff₀ hsqrt_pos).mp hpow_le
      nlinarith [hM'_pos]
    · have hb_lb : ‖u‖ / Real.sqrt 2 ≤ |u 1| := by rwa [max_eq_right h10] at hmax
      have hb0 : u 1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (div_pos hu_pos (Real.sqrt_pos.mpr (by norm_num))) hb_lb)
      have hswap : (∫ p : ℝ × ℝ, (g2 p.1 p.2 : ℂ) *
            Complex.exp (-((u 0 * p.1 + u 1 * p.2 : ℝ) : ℂ) * Complex.I) ∂volume) =
          ∫ p : ℝ × ℝ, (g2 p.1 p.2 : ℂ) *
            Complex.exp (-((u 1 * p.1 + u 0 * p.2 : ℝ) : ℂ) * Complex.I) ∂volume := by
        have hmp_sw : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
            (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
          rw [Measure.volume_eq_prod ℝ ℝ]
          exact Measure.measurePreserving_swap
        have hs := hmp_sw.integral_comp' (g := fun p : ℝ × ℝ =>
            (g2 p.1 p.2 : ℂ) * Complex.exp (-((u 0 * p.1 + u 1 * p.2 : ℝ) : ℂ) * Complex.I))
        rw [← hs]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        change (g2 p.2 p.1 : ℂ) * Complex.exp (-((u 0 * p.2 + u 1 * p.1 : ℝ) : ℂ) * Complex.I) = _
        rw [hg2_symm p.2 p.1]
        congr 2; push_cast; ring
      rw [hswap]
      refine (h1d (u 1) (u 0) hb0).trans ?_
      have hpow_le : (‖u‖ / Real.sqrt 2) ^ N ≤ |u 1| ^ N :=
        pow_le_pow_left₀ (by positivity) hb_lb N
      rw [div_pow] at hpow_le
      rw [div_le_div_iff₀ (pow_pos (abs_pos.mpr hb0) N) (pow_pos hu_pos N)]
      have hsqrt_pos : 0 < (Real.sqrt 2) ^ N := by positivity
      have hmul := (div_le_iff₀ hsqrt_pos).mp hpow_le
      nlinarith [hM'_pos]
  calc t ^ (-(2 : ℝ)) * ‖∫ p : ℝ × ℝ, (g2 p.1 p.2 : ℂ) *
          Complex.exp (-((u 0 * p.1 + u 1 * p.2 : ℝ) : ℂ) * Complex.I) ∂volume‖
      ≤ t ^ (-(2 : ℝ)) * (16 * M' * (Real.sqrt 2) ^ N / ‖u‖ ^ N) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = 16 * M' * (Real.sqrt 2) ^ N * t ^ ((N : ℝ) - 2) / ‖w‖ ^ N := by
        have hpow : t ^ (-(2 : ℝ)) * t ^ N = t ^ ((N : ℝ) - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add ht]; congr 1; ring
        have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
        rw [hu_norm, mul_pow, inv_pow, ← hpow]
        field_simp [ht.ne', hw0]

private lemma ag_annKernel_tail :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ z : E 2, t ^ (0.99999 : ℝ) / 2 ≤ ‖z‖ →
        |agAnnKernel t z| ≤ C_tail * t ^ (2 : ℝ) := by
  let N : ℕ := 500000
  obtain ⟨C_N, hCN, hdec⟩ := ag_cutoff_decay N
  let C_tail := (2 * Real.pi) ^ (-(2 : ℝ)) * (C_N * (1 + (2 : ℝ) ^ ((N : ℝ) - 2)) * (2 : ℝ) ^ N)
  refine ⟨C_tail, by positivity, ?_⟩
  intro t ht ht1 z hz
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    have : 0 < t ^ (0.99999 : ℝ) / 2 := by positivity
    linarith
  have h1 := hdec ht z hz0
  have h2 := hdec (show 0 < 2 * t by positivity) z hz0
  have hre : (∫ ξ : E 2, psiDyadic (t • ξ) * Real.cos (inner ℝ z ξ)) =
      (∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
          Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume -
        ∫ ξ : E 2, (cutoff ((2 * t) • ξ) : ℂ) *
          Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume).re := by
    have hi (r : ℝ) (hr : 0 < r) :
        Integrable (fun ξ : E 2 => (cutoff (r • ξ) : ℂ) *
          Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)) volume := by
      refine (ag_cutoff_int hr).norm.mono' ?_ ?_
      · refine ((Complex.continuous_ofReal.comp
          (ag_cutoff_cont.comp (continuous_const_smul r))).mul
          (Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp (innerSL ℝ z).continuous).neg).mul
              continuous_const))).aestronglyMeasurable
      · filter_upwards with ξ
        rw [norm_mul, Complex.norm_real,
          show -((inner ℝ z ξ : ℝ) : ℂ) * Complex.I =
            ((-(inner ℝ z ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← integral_sub (hi t ht) (hi (2 * t) (by positivity))]
    have hcomm : (∫ ξ : E 2, ((cutoff (t • ξ) : ℂ) * Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) -
        (cutoff ((2 * t) • ξ) : ℂ) * Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I))).re =
        ∫ ξ : E 2, ((cutoff (t • ξ) : ℂ) * Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) -
          (cutoff ((2 * t) • ξ) : ℂ) * Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I)).re :=
      (Complex.reCLM.integral_comp_comm ((hi t ht).sub (hi (2 * t) (by positivity)))).symm
    rw [hcomm]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    have hsm : (2 * t) • ξ = (2 : ℝ) • (t • ξ) := by rw [smul_smul]
    rw [← sub_mul, hsm, ← Complex.ofReal_sub, ← psiDyadic, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero,
      show -((inner ℝ z ξ : ℝ) : ℂ) * Complex.I =
        ((-(inner ℝ z ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  unfold agAnnKernel
  rw [hre, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ (-(2 : ℝ)))]
  have hnorm : |(∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
        Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume -
      ∫ ξ : E 2, (cutoff ((2 * t) • ξ) : ℂ) *
        Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume).re| ≤
      C_N * (1 + (2 : ℝ) ^ ((N : ℝ) - 2)) * t ^ ((N : ℝ) - 2) / ‖z‖ ^ N := by
    calc |(∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
            Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume -
          ∫ ξ : E 2, (cutoff ((2 * t) • ξ) : ℂ) *
            Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume).re|
        ≤ ‖∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
            Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume -
          ∫ ξ : E 2, (cutoff ((2 * t) • ξ) : ℂ) *
            Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖∫ ξ : E 2, (cutoff (t • ξ) : ℂ) *
            Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume‖ +
          ‖∫ ξ : E 2, (cutoff ((2 * t) • ξ) : ℂ) *
            Complex.exp (-((inner ℝ z ξ : ℝ) : ℂ) * Complex.I) ∂volume‖ :=
          norm_sub_le _ _
      _ ≤ C_N * t ^ ((N : ℝ) - 2) / ‖z‖ ^ N +
          C_N * (2 * t) ^ ((N : ℝ) - 2) / ‖z‖ ^ N := add_le_add h1 h2
      _ = _ := by
          rw [Real.mul_rpow (by norm_num) ht.le]
          ring
  have hz_pow : (t ^ (0.99999 : ℝ) / 2) ^ N ≤ ‖z‖ ^ N :=
    pow_le_pow_left₀ (by positivity) hz N
  have hratio : t ^ ((N : ℝ) - 2) / ‖z‖ ^ N ≤ (2 : ℝ) ^ N * t ^ (2 : ℝ) := by
    have h1' : t ^ ((N : ℝ) - 2) / ‖z‖ ^ N ≤ t ^ ((N : ℝ) - 2) / (t ^ (0.99999 : ℝ) / 2) ^ N :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hz_pow
    refine h1'.trans ?_
    rw [div_pow, div_div_eq_mul_div, ← Real.rpow_natCast (t ^ (0.99999 : ℝ)),
      ← Real.rpow_mul ht.le, mul_comm (t ^ ((N : ℝ) - 2)), mul_div_assoc,
      ← Real.rpow_sub ht]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact ag_pow_le ht ht1 (by dsimp [N]; norm_num)
  calc (2 * Real.pi) ^ (-(2 : ℝ)) * _
      ≤ (2 * Real.pi) ^ (-(2 : ℝ)) *
          (C_N * (1 + (2 : ℝ) ^ ((N : ℝ) - 2)) * (t ^ ((N : ℝ) - 2) / ‖z‖ ^ N)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [mul_div_assoc] using hnorm
    _ ≤ (2 * Real.pi) ^ (-(2 : ℝ)) *
          (C_N * (1 + (2 : ℝ) ^ ((N : ℝ) - 2)) * ((2 : ℝ) ^ N * t ^ (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
    _ = C_tail * t ^ (2 : ℝ) := by unfold C_tail; ring

private lemma ag_lowPass_sub_eq_annKernel {t : ℝ} (ht : 0 < t)
    (α : Measure (E 2)) [IsFiniteMeasure α] (y : E 2) :
    lowPass t α y - lowPass (2 * t) α y = ∫ w, agAnnKernel t (w - y) ∂α := by
  have hint_lp (r : ℝ) (hr : 0 < r) :
      Integrable (fun ξ : E 2 => cutoff (r • ξ) *
        (charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) volume := by
    refine ((ag_cutoff_int hr).norm.const_mul (α univ).toReal).mono' ?_ ?_
    · have hc_cut : Continuous (fun ξ : E 2 => cutoff (r • ξ)) :=
        ag_cutoff_cont.comp (continuous_const_smul r)
      have hc_cf : Continuous (charFun α) := continuous_charFun
      have hc_exp : Continuous (fun ξ : E 2 => Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (innerSL ℝ y).continuous).neg).mul continuous_const)
      exact (hc_cut.mul (Complex.continuous_re.comp (hc_cf.mul hc_exp))).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, mul_comm (α univ).toReal]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |(charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re|
          ≤ ‖charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖charFun α ξ‖ * ‖Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)‖ := norm_mul _ _
        _ = ‖charFun α ξ‖ := by
            rw [show -(inner ℝ y ξ : ℝ) * Complex.I = ((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ (α univ).toReal := by
            rw [charFun_apply]
            refine (norm_integral_le_integral_norm _).trans ?_
            have h1 : ∀ w : E 2, ‖Complex.exp (((inner ℝ w ξ : ℝ) : ℂ) * Complex.I)‖ = 1 :=
              fun w => Complex.norm_exp_ofReal_mul_I _
            simp_rw [h1, integral_const, smul_eq_mul, mul_one, Measure.real_def]
            exact le_rfl
  unfold lowPass agAnnKernel
  rw [← mul_sub, ← integral_sub (hint_lp t ht) (hint_lp (2 * t) (by positivity))]
  rw [integral_const_mul]
  congr 1
  have hre_cf (ξ : E 2) :
      (charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re =
        ∫ w, Real.cos (inner ℝ (w - y) ξ) ∂α := by
    rw [charFun_apply, ← integral_mul_const]
    have hi : Integrable (fun w : E 2 =>
        Complex.exp (((inner ℝ w ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) α := by
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · fun_prop
      · filter_upwards with w
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I,
          show -(inner ℝ y ξ : ℝ) * Complex.I = ((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcomm : (∫ w, Complex.exp (((inner ℝ w ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) ∂α).re =
        ∫ w, (Complex.exp (((inner ℝ w ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re ∂α :=
      (Complex.reCLM.integral_comp_comm hi).symm
    change (∫ w, Complex.exp (((inner ℝ w ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) ∂α).re = _
    rw [hcomm]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← Complex.exp_add,
      show (((inner ℝ w ξ : ℝ) : ℂ) * Complex.I) + (-(inner ℝ y ξ : ℝ) * Complex.I) =
        ((inner ℝ (w - y) ξ : ℝ) : ℂ) * Complex.I by
        rw [inner_sub_left]; push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hstep : (∫ ξ : E 2, (cutoff (t • ξ) *
        (charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re -
      cutoff ((2 * t) • ξ) *
        (charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re)) =
      ∫ ξ : E 2, ∫ w : E 2, psiDyadic (t • ξ) * Real.cos (inner ℝ (w - y) ξ) ∂α := by
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    have hsm : (2 * t) • ξ = (2 : ℝ) • (t • ξ) := by rw [smul_smul]
    rw [← sub_mul, hsm, ← psiDyadic, hre_cf ξ, integral_const_mul]
  rw [hstep]
  have hprod : Integrable (Function.uncurry fun (ξ w : E 2) =>
      psiDyadic (t • ξ) * Real.cos (inner ℝ (w - y) ξ)) (volume.prod α) := by
    have hdom : Integrable (fun p : E 2 × E 2 => |psiDyadic (t • p.1)| * (1 : ℝ)) (volume.prod α) :=
      (ag_psiDyadic_abs_int ht).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' ?_ ?_
    · have hc1 : Continuous (fun p : E 2 × E 2 => psiDyadic (t • p.1)) :=
        ag_psiDyadic_cont.comp ((continuous_const_smul t).comp continuous_fst)
      have hc2 : Continuous (fun p : E 2 × E 2 => Real.cos (inner ℝ (p.2 - y) p.1)) :=
        Real.continuous_cos.comp
          (Continuous.inner (continuous_snd.sub continuous_const) continuous_fst)
      exact (hc1.mul hc2).aestronglyMeasurable
    · filter_upwards with p
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, mul_one]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  exact integral_integral_swap hprod

private lemma ag_annularField_eq_annKernel {t : ℝ} (ht : 0 < t)
    (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ] (A : Mat 4 2) (y : E 2) :
    annularField t ρ A y = ∫ x, agAnnKernel t (PA A x - y) ∂ρ := by
  have hPA : Continuous (PA A) := ag_pa4_fixed A
  have h1 : annularField t ρ A y =
      lowPass t (ρ.map (PA A)) y - lowPass (2 * t) (ρ.map (PA A)) y := by
    have hint_lp (r : ℝ) (hr : 0 < r) :
        Integrable (fun ξ : E 2 => cutoff (r • ξ) *
          (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) volume := by
      refine ((ag_cutoff_int hr).norm.const_mul ((ρ.map (PA A)) univ).toReal).mono' ?_ ?_
      · have hc_cut : Continuous (fun ξ : E 2 => cutoff (r • ξ)) :=
          ag_cutoff_cont.comp (continuous_const_smul r)
        have hc_exp : Continuous (fun ξ : E 2 => Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) :=
          Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp (innerSL ℝ y).continuous).neg).mul continuous_const)
        exact (hc_cut.mul (Complex.continuous_re.comp
          ((continuous_charFun (μ := ρ.map (PA A))).mul hc_exp))).aestronglyMeasurable
      · filter_upwards with ξ
        rw [Real.norm_eq_abs, abs_mul, mul_comm ((ρ.map (PA A)) univ).toReal]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |(charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re|
            ≤ ‖charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)‖ :=
              Complex.abs_re_le_norm _
          _ = ‖charFun (ρ.map (PA A)) ξ‖ := by
              rw [norm_mul, show -(inner ℝ y ξ : ℝ) * Complex.I =
                ((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
          _ ≤ ((ρ.map (PA A)) univ).toReal := by
              rw [charFun_apply]
              refine (norm_integral_le_integral_norm _).trans ?_
              have h1 : ∀ w : E 2, ‖Complex.exp (((inner ℝ w ξ : ℝ) : ℂ) * Complex.I)‖ = 1 :=
                fun w => Complex.norm_exp_ofReal_mul_I _
              simp_rw [h1, integral_const, smul_eq_mul, mul_one, Measure.real_def]
              exact le_rfl
    unfold annularField lowPass
    rw [← mul_sub, ← integral_sub (hint_lp t ht) (hint_lp (2 * t) (by positivity))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    have hsm : (2 * t) • ξ = (2 : ℝ) • (t • ξ) := by rw [smul_smul]
    rw [← sub_mul, hsm, ← psiDyadic]
  rw [h1, ag_lowPass_sub_eq_annKernel ht (ρ.map (PA A)) y]
  exact integral_map hPA.aemeasurable
    ((ag_annKernel_cont t ht).comp (continuous_id.sub continuous_const)).aestronglyMeasurable

private lemma ag_meas_pair_right {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {f : A × B → C} (hf : Measurable f) (a : A) :
    Measurable (fun b => f (a, b)) :=
  hf.comp (measurable_const.prodMk measurable_id)

private lemma ag_lintegral_three_add {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g1 g2 g3 : X → ℝ≥0∞} (hg1 : Measurable g1) (hg2 : Measurable g2) :
    (∫⁻ x, (g1 x + g2 x + g3 x) ∂μ) = (∫⁻ x, g1 x ∂μ) + (∫⁻ x, g2 x ∂μ) + (∫⁻ x, g3 x ∂μ) := by
  exact (lintegral_add_left (hg1.add hg2) g3).trans (congrArg (· + _) (lintegral_add_left hg1 g2))

private lemma ag_density_src_meas (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    (a : E 3) (b t : ℝ) :
    Measurable (fun q : (ℝ × Mat 3 2) × E 2 =>
      agDensity b t (((agSlice a t q.1.1 ρ).map (PA q.1.2))) q.2) := by
  let r := (1 + 2 * b) * t ^ (0.99999 : ℝ)
  let X := (ℝ × Mat 3 2) × E 2
  let V := fun q : X =>
    agDrop ⁻¹' (PA q.1.2 ⁻¹' Metric.closedBall q.2 r) ∩
      {x : Z 4 2 | |agHeightCoord a x - q.1.1| ≤ t ^ (1.0015 : ℝ)}
  have hPA (q : X) : Continuous (PA q.1.2) := ag_pa3_fixed q.1.2
  have hV (q : X) : MeasurableSet (V q) :=
    (ag_drop_cont.measurable ((hPA q).measurable
      (isCompact_closedBall q.2 r).measurableSet)).inter
        (ag_window_meas a t q.1.1)
  let F := fun p : X × Z 4 2 => (V p.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2
  have hF : Measurable F := by
    have hp : Measurable (fun p : X × Z 4 2 => PA p.1.1.2 (agDrop p.2)) :=
      ag_pa_cont.measurable.comp
        (measurable_fst.fst.snd.prodMk (ag_drop_cont.measurable.comp measurable_snd))
    have hh : Measurable (fun p : X × Z 4 2 => agHeightCoord a p.2) :=
      (ag_height_cont a).measurable.comp measurable_snd
    have h₁ : MeasurableSet {p : X × Z 4 2 | dist (PA p.1.1.2 (agDrop p.2)) p.1.2 ≤ r} :=
      measurableSet_le (hp.dist measurable_fst.snd) measurable_const
    have h₂ : MeasurableSet {p : X × Z 4 2 | |agHeightCoord a p.2 - p.1.1.1| ≤ t ^ (1.0015 : ℝ)} :=
      measurableSet_le (hh.sub measurable_fst.fst.fst).abs measurable_const
    exact measurable_const.indicator (h₁.inter h₂)
  have hmeas_ball : Measurable (fun q : X =>
      (((agSlice a t q.1.1 ρ).map (PA q.1.2)) (Metric.closedBall q.2 r)).toReal) := by
    have he : (fun q : X =>
        ((agSlice a t q.1.1 ρ).map (PA q.1.2)) (Metric.closedBall q.2 r)) =
        fun q => ∫⁻ x, F (q, x) ∂ρ := by
      funext q
      unfold agSlice
      have hb := (isCompact_closedBall q.2 r).measurableSet
      rw [Measure.map_apply (hPA q).measurable hb,
        Measure.map_apply ag_drop_cont.measurable ((hPA q).measurable hb),
        Measure.restrict_apply (ag_drop_cont.measurable ((hPA q).measurable hb))]
      change ρ (V q) = ∫⁻ x, (V q).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ρ
      rw [lintegral_indicator (hV q), lintegral_const, Measure.restrict_apply_univ, one_mul]
    exact (he ▸ hF.lintegral_prod_right').ennreal_toReal
  exact measurable_const.mul hmeas_ball

private lemma ag_spatial_split {R b M_src M_test : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hMs : 0 < M_src) (hMt : 0 < M_test) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type*} [Fintype ι]
        (ρ : ι → Measure (Z 4 2)) (ν : ι → Kernel (Mat 4 2) (E 2))
        [∀ i, IsFiniteMeasure (ρ i)] [∀ i, IsSFiniteKernel (ν i)],
        (∀ i, ρ i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        (Measure.sum ρ) univ ≤ ENNReal.ofReal M_src →
        (∀ A, A ∉ box 4 2 b → ∀ i, ν i A = 0) →
        (∀ A, (∑ i, ν i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ a : E 3, ‖a‖ ≤ 1 →
          ENNReal.ofReal (t ^ (1.0015 : ℝ)) * agAnnulus b t ρ ν ≤
            ENNReal.ofReal K * (ENNReal.ofReal (t ^ (2 : ℝ)) +
              ENNReal.ofReal (t ^ (1.00298 : ℝ)) *
                agDisk b (t ^ (0.99999 : ℝ)) ρ ν +
              ENNReal.ofReal
                (∫ p, agP b t (agSrc ρ a t p) (agTst ν a b p) ∂agParam R b)) := by
  obtain ⟨C0, hC0, hK0⟩ := ag_annKernel_bound
  obtain ⟨C1, hC1, hK1⟩ := ag_annKernel_lip
  obtain ⟨C_tail, hCt, hKt⟩ := ag_annKernel_tail
  let t0 : ℝ := min 1 ((4 * b + 1) ^ (-(1 / 0.00151 : ℝ)))
  have ht0 : 0 < t0 := lt_min zero_lt_one (by positivity)
  let N_box : ℝ := agTestMass b M_test
  have hN_nn : 0 ≤ N_box := ag_test_mass_nonneg hMt
  let V3 : ℝ := ((volume : Measure (Mat 3 2)) (box 3 2 (2 * b))).toReal
  have hV3_nn : 0 ≤ V3 := ENNReal.toReal_nonneg
  let S2 : ℝ := (agSlopes b univ).toReal
  have hS2_nn : 0 ≤ S2 := ENNReal.toReal_nonneg
  let K_large : ℝ := C0 * M_src * N_box * t0 ^ (-(3 : ℝ))
  let K_tail : ℝ := 18 * R * C_tail * M_src * (M_test * S2 * V3 + N_box + 1)
  let K_disk : ℝ := 2 * b * C1
  let K_p : ℝ := max 1 C0
  let K : ℝ := K_large + K_tail + K_disk + K_p + 1
  have hK : 0 < K := by unfold K K_large K_tail K_disk K_p; positivity
  refine ⟨K, hK, ?_⟩
  intro ι _ ρ ν _ _ hsupp hmass hzero htest t ht ht1 a ha
  have hrho_sum : (∑ i, ρ i univ) ≤ ENNReal.ofReal M_src := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype] at hmass
    exact hmass
  have hnu_sum : (∫⁻ A in box 4 2 b, ∑ i, ν i A univ ∂volume) ≤ ENNReal.ofReal N_box :=
    ag_test_mass hb hMt ν htest
  by_cases hbig : t ^ (0.99999 : ℝ) / 2 < 2 * b * t ^ (1.0015 : ℝ)
  · have ht_ge : t0 ≤ t := by
      have h1 : (4 * b + 1)⁻¹ < t ^ (0.00151 : ℝ) := by
        have hsub : t ^ (1.0015 : ℝ) / t ^ (0.99999 : ℝ) = t ^ (0.00151 : ℝ) := by
          rw [← Real.rpow_sub ht]; norm_num
        rw [← hsub]
        have h2 : t ^ (0.99999 : ℝ) < 4 * b * t ^ (1.0015 : ℝ) := by linarith
        have h3 : t ^ (0.99999 : ℝ) < (4 * b + 1) * t ^ (1.0015 : ℝ) := by
          nlinarith [show (0 : ℝ) < t ^ (1.0015 : ℝ) by positivity]
        rw [inv_lt_iff_one_lt_mul₀ (by positivity : (0 : ℝ) < 4 * b + 1),
          mul_comm, mul_div_assoc', one_lt_div (by positivity)]
        exact h3
      have h2 : ((4 * b + 1)⁻¹) ^ ((1 / 0.00151 : ℝ)) ≤ t := by
        have hp := Real.rpow_le_rpow (by positivity) h1.le (by positivity : (0 : ℝ) ≤ 1 / 0.00151)
        rw [← Real.rpow_mul ht.le, show (0.00151 : ℝ) * (1 / 0.00151) = 1 by norm_num,
          Real.rpow_one] at hp
        exact hp
      have h3 : ((4 * b + 1)⁻¹) ^ (1 / 0.00151 : ℝ) = (4 * b + 1) ^ (-(1 / 0.00151 : ℝ)) := by
        rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      exact (min_le_right _ _).trans (h3 ▸ h2)
    have hann_le : agAnnulus b t ρ ν ≤
        ENNReal.ofReal (C0 * t ^ (-(2 : ℝ)) * M_src * N_box) := by
      unfold agAnnulus
      have hpt (i : ι) (A : Mat 4 2) (y : E 2) :
          ENNReal.ofReal |annularField t (ρ i) A y| ≤
            ENNReal.ofReal (C0 * t ^ (-(2 : ℝ))) * ρ i univ := by
        rw [ag_annularField_eq_annKernel ht (ρ i) A y]
        have hbd : |∫ x, agAnnKernel t (PA A x - y) ∂(ρ i)| ≤
            C0 * t ^ (-(2 : ℝ)) * (ρ i univ).toReal := by
          calc |∫ x, agAnnKernel t (PA A x - y) ∂(ρ i)|
              ≤ ∫ x, |agAnnKernel t (PA A x - y)| ∂(ρ i) := abs_integral_le_integral_abs
            _ ≤ ∫ _x, C0 * t ^ (-(2 : ℝ)) ∂(ρ i) := by
                refine integral_mono ?_ (integrable_const _) (fun x => hK0 t ht _)
                refine (integrable_const (C0 * t ^ (-(2 : ℝ)))).mono' ?_ ?_
                · have hPA : Continuous (PA A) := ag_pa4_fixed A
                  exact ((ag_annKernel_cont t ht).comp
                    (hPA.sub continuous_const)).abs.aestronglyMeasurable
                · filter_upwards with x
                  rw [Real.norm_eq_abs, abs_abs]
                  exact hK0 t ht _
            _ = _ := by rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
        exact (ENNReal.ofReal_le_ofReal hbd).trans (by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)])
      calc ∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
              ENNReal.ofReal |annularField t (ρ i) A y| ∂(ν i A) ∂volume
          ≤ ∑ i, ∫⁻ A in box 4 2 b, ∫⁻ _y : E 2,
              ENNReal.ofReal (C0 * t ^ (-(2 : ℝ))) * ρ i univ ∂(ν i A) ∂volume :=
            Finset.sum_le_sum fun i _ => lintegral_mono fun A => lintegral_mono fun y => hpt i A y
        _ = ∑ i, ENNReal.ofReal (C0 * t ^ (-(2 : ℝ))) * ρ i univ *
              ∫⁻ A in box 4 2 b, ν i A univ ∂volume := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [lintegral_const, lintegral_const_mul _ ((ν i).measurable_coe MeasurableSet.univ)]
        _ ≤ ∑ i, ENNReal.ofReal (C0 * t ^ (-(2 : ℝ))) * ρ i univ * ENNReal.ofReal N_box := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ bot_le
            refine le_trans ?_ hnu_sum
            refine lintegral_mono fun A =>
              Finset.single_le_sum (f := fun j => ν j A univ) (fun j _ => bot_le) (Finset.mem_univ i)
        _ = ENNReal.ofReal (C0 * t ^ (-(2 : ℝ))) * (∑ i, ρ i univ) * ENNReal.ofReal N_box := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (C0 * t ^ (-(2 : ℝ))) * ENNReal.ofReal M_src * ENNReal.ofReal N_box :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho_sum bot_le) bot_le
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_of_nonneg_left hann_le bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right bot_le) bot_le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right bot_le) bot_le)
    rw [← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hpow : t ^ (1.0015 : ℝ) * t ^ (-(2 : ℝ)) ≤ t0 ^ (-(3 : ℝ)) * t ^ (2 : ℝ) := by
      have h1 : t ^ (1.0015 : ℝ) * t ^ (-(2 : ℝ)) = t ^ (-(0.9985 : ℝ)) := by
        rw [← Real.rpow_add ht]; norm_num
      rw [h1]
      have h2 : t ^ (-(0.9985 : ℝ)) ≤ t ^ (-(3 : ℝ) + 2) := ag_pow_le ht ht1 (by norm_num)
      rw [Real.rpow_add ht] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos ht0 ht_ge (by norm_num)) (by positivity))
    calc t ^ (1.0015 : ℝ) * (C0 * t ^ (-(2 : ℝ)) * M_src * N_box)
        = C0 * M_src * N_box * (t ^ (1.0015 : ℝ) * t ^ (-(2 : ℝ))) := by ring
      _ ≤ C0 * M_src * N_box * (t0 ^ (-(3 : ℝ)) * t ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = K_large * t ^ (2 : ℝ) := by unfold K_large; ring
      _ ≤ K * t ^ (2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold K K_large K_tail K_disk K_p
          have h1 : 0 ≤ K_tail := by unfold K_tail; positivity
          have h2 : 0 ≤ K_disk := by unfold K_disk; positivity
          have h3 : 0 ≤ K_p := by unfold K_p; positivity
          linarith
  -- Small scale case: 2 * b * t ^ 1.0015 ≤ t ^ 0.99999 / 2
  push_neg at hbig
  let l : ℝ := t ^ (1.0015 : ℝ)
  let T : ℝ := t ^ (0.99999 : ℝ)
  have hl : 0 < l := by unfold l; positivity
  have hl1 : l ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  have hT : 0 < T := by unfold T; positivity
  have hheight_len (x : Z 4 2) (hx : x ∈ Metric.closedBall (0 : Z 4 2) R) :
      ∫ u in Icc (-3 * R) (3 * R),
        ({y : Z 4 2 | |agHeightCoord a y - u| ≤ l}.indicator (fun _ => (1 : ℝ)) x) ∂volume =
      2 * l := by
    have hx1 : ‖x.1‖ ≤ R := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hx
      exact hx.1
    have hhx : |agHeightCoord a x| ≤ 2 * R := by
      unfold agHeightCoord
      have h0 : |x.1 0| ≤ R := (PiLp.norm_apply_le x.1 0).trans hx1
      have htail : ‖tailE x.1‖ ≤ R := by
        have hsq : ‖tailE x.1‖ ^ 2 ≤ ‖x.1‖ ^ 2 := by
          have h1 : ‖tailE x.1‖ ^ 2 = ∑ i : Fin 3, (x.1 i.succ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [tailE, Real.norm_eq_abs]
          have h2 : ‖x.1‖ ^ 2 = (x.1 0) ^ 2 + ∑ i : Fin 3, (x.1 i.succ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [Real.norm_eq_abs]
          linarith [sq_nonneg (x.1 0)]
        nlinarith [norm_nonneg (tailE x.1), norm_nonneg x.1]
      have hin : |inner ℝ a (tailE x.1)| ≤ R :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul ha htail (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      calc |x.1 0 + inner ℝ a (tailE x.1)| ≤ |x.1 0| + |inner ℝ a (tailE x.1)| := abs_add_le _ _
        _ ≤ R + R := add_le_add h0 hin
        _ = 2 * R := by ring
    let J := Icc (agHeightCoord a x - l) (agHeightCoord a x + l)
    have hsub : J ⊆ Icc (-3 * R) (3 * R) := by
      intro u hu
      obtain ⟨h1, h2⟩ := abs_le.mp hhx
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hcongr : ∀ u : ℝ,
        {y : Z 4 2 | |agHeightCoord a y - u| ≤ l}.indicator (fun _ => (1 : ℝ)) x =
          J.indicator (fun _ => (1 : ℝ)) u := by
      intro u
      by_cases h : |agHeightCoord a x - u| ≤ l
      · have hu : u ∈ J := by
          obtain ⟨h1, h2⟩ := abs_le.mp h
          exact ⟨by linarith, by linarith⟩
        simp [h, hu]
      · have hu : u ∉ J := by
          intro hu
          exact h (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        simp [h, hu]
    simp_rw [hcongr]
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  -- Pointwise integral bound for each i, B, d (with ‖d‖ ≤ 2b), y
  have hslice_bound (i : ι) (B : Mat 3 2) (d : E 2) (hd : ‖d‖ ≤ 2 * b) (y : E 2) :
      2 * l * |annularField t (ρ i) (agMatrix a B d) y| ≤
        ∫ u in Icc (-3 * R) (3 * R),
          (|lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
            lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)| +
          (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) *
            (ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
              {x | ‖PA (agMatrix a B d) x - y‖ ≤ T})).toReal +
          2 * C_tail * t ^ (2 : ℝ) *
            (ρ i {x | |agHeightCoord a x - u| ≤ l}).toReal) ∂volume := by
    let A := agMatrix a B d
    have hPA_A : Continuous (PA A) := ag_pa4_fixed A
    have hPA_B : Continuous (PA B) := ag_pa3_fixed B
    have hker_int : Integrable (fun p : ℝ × Z 4 2 =>
        {x : Z 4 2 | |agHeightCoord a x - p.1| ≤ l}.indicator
          (fun x => agAnnKernel t (PA A x - y)) p.2)
        ((volume.restrict (Icc (-3 * R) (3 * R))).prod (ρ i)) := by
      have hm : Measurable (fun p : ℝ × Z 4 2 =>
          {x : Z 4 2 | |agHeightCoord a x - p.1| ≤ l}.indicator
            (fun x => agAnnKernel t (PA A x - y)) p.2) := by
        have hw : MeasurableSet {p : ℝ × Z 4 2 | |agHeightCoord a p.2 - p.1| ≤ l} :=
          measurableSet_le (((ag_height_cont a).measurable.comp measurable_snd).sub
            measurable_fst).abs measurable_const
        exact ((ag_annKernel_cont t ht).comp
          ((hPA_A.comp continuous_snd).sub continuous_const)).measurable.indicator hw
      haveI : IsFiniteMeasure (volume.restrict (Icc (-3 * R) (3 * R))) := by
        constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      refine (integrable_const (C0 * t ^ (-(2 : ℝ)))).mono' hm.aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
      by_cases h : |agHeightCoord a p.2 - p.1| ≤ l
      · simp only [Set.mem_setOf_eq, h, Set.indicator_of_mem]
        exact hK0 t ht _
      · simp only [Set.mem_setOf_eq, h, not_false_eq_true, Set.indicator_of_notMem, abs_zero]
        positivity
    have hrep : 2 * l * annularField t (ρ i) A y =
        ∫ u in Icc (-3 * R) (3 * R),
          ∫ x in {x | |agHeightCoord a x - u| ≤ l},
            agAnnKernel t (PA A x - y) ∂(ρ i) ∂volume := by
      rw [ag_annularField_eq_annKernel ht (ρ i) A y, ← integral_const_mul]
      have hcongr : (∫ x, 2 * l * agAnnKernel t (PA A x - y) ∂(ρ i)) =
          ∫ x, (∫ u in Icc (-3 * R) (3 * R),
            {z : Z 4 2 | |agHeightCoord a z - u| ≤ l}.indicator
              (fun z => agAnnKernel t (PA A z - y)) x ∂volume) ∂(ρ i) := by
        refine integral_congr_ae ?_
        have hae : ∀ᵐ x ∂(ρ i), x ∈ Metric.closedBall (0 : Z 4 2) R := by
          rw [ae_iff]; exact hsupp i
        filter_upwards [hae] with x hx
        have hfac : ∀ u : ℝ,
            {z : Z 4 2 | |agHeightCoord a z - u| ≤ l}.indicator
              (fun z => agAnnKernel t (PA A z - y)) x =
            {z : Z 4 2 | |agHeightCoord a z - u| ≤ l}.indicator
              (fun _ => (1 : ℝ)) x * agAnnKernel t (PA A x - y) := fun u => by
          by_cases h : |agHeightCoord a x - u| ≤ l <;> simp [h]
        simp_rw [hfac, integral_mul_const, hheight_len x hx]
      rw [hcongr]
      have hswap_int : (∫ x, (∫ u in Icc (-3 * R) (3 * R),
            {z : Z 4 2 | |agHeightCoord a z - u| ≤ l}.indicator
              (fun z => agAnnKernel t (PA A z - y)) x ∂volume) ∂(ρ i)) =
          ∫ u in Icc (-3 * R) (3 * R),
            (∫ x, {z : Z 4 2 | |agHeightCoord a z - u| ≤ l}.indicator
              (fun z => agAnnKernel t (PA A z - y)) x ∂(ρ i)) ∂volume :=
        (integral_integral_swap hker_int).symm
      rw [hswap_int]
      refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      exact (integral_indicator (ag_window_meas a t u))
    have hpt (u : ℝ) :
        |∫ x in {x | |agHeightCoord a x - u| ≤ l}, agAnnKernel t (PA A x - y) ∂(ρ i)| ≤
          |lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
            lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)| +
          (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) *
            (ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
              {x | ‖PA A x - y‖ ≤ T})).toReal +
          2 * C_tail * t ^ (2 : ℝ) * (ρ i {x | |agHeightCoord a x - u| ≤ l}).toReal := by
      let W := {x : Z 4 2 | |agHeightCoord a x - u| ≤ l}
      have hW : MeasurableSet W := ag_window_meas a t u
      have hsrc : lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
            lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d) =
          ∫ x in W, agAnnKernel t (PA B (agDrop x) - (y + u • d)) ∂(ρ i) := by
        letI : IsFiniteMeasure (agSrc ρ a t (u, B) i) := by
          unfold agSrc agSlice; infer_instance
        rw [ag_lowPass_sub_eq_annKernel ht _ (y + u • d)]
        unfold agSrc agSlice
        have hm1 : AEStronglyMeasurable (fun w : E 2 => agAnnKernel t (w - (y + u • d)))
            (((ρ i).restrict W).map agDrop |>.map (PA B)) :=
          ((ag_annKernel_cont t ht).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun z : Z 3 2 => agAnnKernel t (PA B z - (y + u • d)))
            (((ρ i).restrict W).map agDrop) :=
          ((ag_annKernel_cont t ht).comp (hPA_B.sub continuous_const)).aestronglyMeasurable
        exact (integral_map hPA_B.aemeasurable hm1).trans (integral_map ag_drop_cont.aemeasurable hm2)
      have hint1 : Integrable (fun x => agAnnKernel t (PA A x - y)) ((ρ i).restrict W) :=
        (integrable_const (C0 * t ^ (-(2 : ℝ)))).mono'
          ((ag_annKernel_cont t ht).comp (hPA_A.sub continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hK0 t ht _)
      have hint2 : Integrable (fun x => agAnnKernel t (PA B (agDrop x) - (y + u • d)))
          ((ρ i).restrict W) :=
        (integrable_const (C0 * t ^ (-(2 : ℝ)))).mono'
          ((ag_annKernel_cont t ht).comp
            ((hPA_B.comp ag_drop_cont).sub continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hK0 t ht _)
      have hdiff_le :
          |∫ x in W, (agAnnKernel t (PA A x - y) -
              agAnnKernel t (PA B (agDrop x) - (y + u • d))) ∂(ρ i)| ≤
            (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) *
              (ρ i (W ∩ {x | ‖PA A x - y‖ ≤ T})).toReal +
            2 * C_tail * t ^ (2 : ℝ) * (ρ i W).toReal := by
        let D_set := {x : Z 4 2 | ‖PA A x - y‖ ≤ T}
        have hD_meas : MeasurableSet D_set :=
          measurableSet_le (hPA_A.sub continuous_const).norm.measurable measurable_const
        let g_dom : Z 4 2 → ℝ := fun x =>
          D_set.indicator (fun _ => (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ))) x +
            2 * C_tail * t ^ (2 : ℝ)
        have hg_int : Integrable g_dom ((ρ i).restrict W) :=
          ((integrable_const _).indicator hD_meas).add (integrable_const _)
        calc |∫ x in W, (agAnnKernel t (PA A x - y) -
                agAnnKernel t (PA B (agDrop x) - (y + u • d))) ∂(ρ i)|
            ≤ ∫ x in W, |agAnnKernel t (PA A x - y) -
                agAnnKernel t (PA B (agDrop x) - (y + u • d))| ∂(ρ i) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x in W, g_dom x ∂(ρ i) := by
              refine integral_mono_ae (hint1.sub hint2).abs hg_int ?_
              filter_upwards [ae_restrict_mem hW] with x hx
              have hshift : ‖(PA A x - y) - (PA B (agDrop x) - (y + u • d))‖ ≤ 2 * b * l := by
                have hid := ag_shear_identity a B d x u y
                change PA A x - y = (PA B (agDrop x) - (y + u • d)) + (u - agHeightCoord a x) • d at hid
                rw [hid, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_sub_comm]
                calc |agHeightCoord a x - u| * ‖d‖ ≤ l * (2 * b) :=
                      mul_le_mul hx hd (norm_nonneg _) hl.le
                  _ = 2 * b * l := by ring
              by_cases hD : ‖PA A x - y‖ ≤ T
              · have hmem : x ∈ D_set := hD
                dsimp only [g_dom]
                rw [Set.indicator_of_mem hmem]
                have hlip := hK1 t ht (PA A x - y) (PA B (agDrop x) - (y + u • d))
                have hpow : t ^ (-(3 : ℝ)) * l = t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) := by
                  unfold l T
                  rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
                  congr 1; norm_num
                calc |agAnnKernel t (PA A x - y) -
                        agAnnKernel t (PA B (agDrop x) - (y + u • d))|
                    ≤ C1 * t ^ (-(3 : ℝ)) * (2 * b * l) :=
                      hlip.trans (mul_le_mul_of_nonneg_left hshift (by positivity))
                  _ = (2 * b * C1) * (t ^ (-(3 : ℝ)) * l) := by ring
                  _ = (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) := by rw [hpow]; ring
                  _ ≤ _ := le_add_of_nonneg_right (by positivity)
              · push_neg at hD
                have hw1 : T / 2 ≤ ‖PA A x - y‖ := by linarith
                have hw2 : T / 2 ≤ ‖PA B (agDrop x) - (y + u • d)‖ := by
                  have htri := norm_sub_norm_le (PA A x - y)
                    ((PA A x - y) - (PA B (agDrop x) - (y + u • d)))
                  rw [sub_sub_cancel] at htri
                  have hbig' : 2 * b * l ≤ T / 2 := hbig
                  linarith
                dsimp only [g_dom]
                rw [Set.indicator_of_notMem (show x ∉ D_set from not_le.mpr hD), zero_add]
                calc |agAnnKernel t (PA A x - y) -
                        agAnnKernel t (PA B (agDrop x) - (y + u • d))|
                    ≤ |agAnnKernel t (PA A x - y)| +
                        |agAnnKernel t (PA B (agDrop x) - (y + u • d))| := abs_sub _ _
                  _ ≤ C_tail * t ^ (2 : ℝ) + C_tail * t ^ (2 : ℝ) :=
                      add_le_add (hKt t ht ht1 _ hw1) (hKt t ht ht1 _ hw2)
                  _ = 2 * C_tail * t ^ (2 : ℝ) := by ring
          _ = (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) *
                (ρ i (W ∩ D_set)).toReal + 2 * C_tail * t ^ (2 : ℝ) * (ρ i W).toReal := by
              rw [integral_add ((integrable_const _).indicator hD_meas) (integrable_const _),
                integral_indicator hD_meas, setIntegral_const, setIntegral_const,
                smul_eq_mul, smul_eq_mul, Measure.real_def, Measure.real_def,
                Measure.restrict_apply hD_meas, Set.inter_comm D_set W]
              ring
      calc |∫ x in W, agAnnKernel t (PA A x - y) ∂(ρ i)|
          = |(∫ x in W, agAnnKernel t (PA B (agDrop x) - (y + u • d)) ∂(ρ i)) +
              (∫ x in W, (agAnnKernel t (PA A x - y) -
                agAnnKernel t (PA B (agDrop x) - (y + u • d))) ∂(ρ i))| := by
            congr 1
            have hsub : Integrable (fun x => agAnnKernel t (PA A x - y) -
                agAnnKernel t (PA B (agDrop x) - (y + u • d))) ((ρ i).restrict W) :=
              hint1.sub hint2
            rw [← integral_add hint2 hsub]
            refine integral_congr_ae (ae_of_all _ fun x => by ring)
        _ ≤ |∫ x in W, agAnnKernel t (PA B (agDrop x) - (y + u • d)) ∂(ρ i)| +
              |∫ x in W, (agAnnKernel t (PA A x - y) -
                agAnnKernel t (PA B (agDrop x) - (y + u • d))) ∂(ρ i)| := abs_add_le _ _
        _ ≤ _ := by rw [← hsrc]; linarith
    have hRHS_int : Integrable (fun u : ℝ =>
        |lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
          lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)| +
        (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) *
          (ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
            {x | ‖PA A x - y‖ ≤ T})).toReal +
        2 * C_tail * t ^ (2 : ℝ) *
          (ρ i {x | |agHeightCoord a x - u| ≤ l}).toReal)
        (volume.restrict (Icc (-3 * R) (3 * R))) := by
      haveI : IsFiniteMeasure (volume.restrict (Icc (-3 * R) (3 * R))) := by
        constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have hm1 : Measurable (fun u : ℝ =>
          lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
            lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)) := by
        have hker : Measurable (fun p : ℝ × Z 4 2 =>
            {x : Z 4 2 | |agHeightCoord a x - p.1| ≤ l}.indicator
              (fun x => agAnnKernel t (PA B (agDrop x) - (y + p.1 • d))) p.2) := by
          have hw : MeasurableSet {p : ℝ × Z 4 2 | |agHeightCoord a p.2 - p.1| ≤ l} :=
            measurableSet_le (((ag_height_cont a).measurable.comp measurable_snd).sub
              measurable_fst).abs measurable_const
          exact ((ag_annKernel_cont t ht).comp
            ((hPA_B.comp (ag_drop_cont.comp continuous_snd)).sub
              (continuous_const.add (continuous_fst.smul continuous_const)))).measurable.indicator hw
        have heq : (fun u : ℝ =>
            lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
              lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)) =
            fun u => ∫ x, {z : Z 4 2 | |agHeightCoord a z - u| ≤ l}.indicator
              (fun z => agAnnKernel t (PA B (agDrop z) - (y + u • d))) x ∂(ρ i) := by
          funext u
          letI : IsFiniteMeasure (agSrc ρ a t (u, B) i) := by unfold agSrc agSlice; infer_instance
          rw [ag_lowPass_sub_eq_annKernel ht _ (y + u • d),
            integral_indicator (ag_window_meas a t u)]
          unfold agSrc agSlice
          have hm1 : AEStronglyMeasurable (fun w : E 2 => agAnnKernel t (w - (y + u • d)))
              ((((ρ i).restrict {x | |agHeightCoord a x - u| ≤ l}).map agDrop).map (PA B)) :=
            ((ag_annKernel_cont t ht).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
          have hm2 : AEStronglyMeasurable (fun z : Z 3 2 => agAnnKernel t (PA B z - (y + u • d)))
              (((ρ i).restrict {x | |agHeightCoord a x - u| ≤ l}).map agDrop) :=
            ((ag_annKernel_cont t ht).comp (hPA_B.sub continuous_const)).aestronglyMeasurable
          exact (integral_map hPA_B.aemeasurable hm1).trans (integral_map ag_drop_cont.aemeasurable hm2)
        rw [heq]
        exact (hker.stronglyMeasurable.integral_prod_right (ν := ρ i)).measurable
      have hm2 : Measurable (fun u : ℝ =>
          (ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩ {x | ‖PA A x - y‖ ≤ T})).toReal) := by
        let F : ℝ × Z 4 2 → ℝ := fun p =>
          {q : ℝ × Z 4 2 | |agHeightCoord a q.2 - q.1| ≤ l ∧ ‖PA A q.2 - y‖ ≤ T}.indicator
            (fun _ => (1 : ℝ)) p
        have hF : Measurable F :=
          measurable_const.indicator
            ((measurableSet_le (((ag_height_cont a).measurable.comp measurable_snd).sub
              measurable_fst).abs measurable_const).inter
              (measurableSet_le ((hPA_A.comp continuous_snd).sub continuous_const).norm.measurable
                measurable_const))
        have heq : (fun u : ℝ =>
            (ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩ {x | ‖PA A x - y‖ ≤ T})).toReal) =
            fun u => ∫ x, F (u, x) ∂(ρ i) := by
          funext u
          have hS : MeasurableSet ({x | |agHeightCoord a x - u| ≤ l} ∩
              {x | ‖PA A x - y‖ ≤ T}) :=
            (ag_window_meas a t u).inter
              (measurableSet_le (hPA_A.sub continuous_const).norm.measurable measurable_const)
          change (ρ i _).toReal = ∫ x, ({x | |agHeightCoord a x - u| ≤ l} ∩
              {x | ‖PA A x - y‖ ≤ T}).indicator (fun _ => (1 : ℝ)) x ∂(ρ i)
          rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
        rw [heq]
        exact (hF.stronglyMeasurable.integral_prod_right (ν := ρ i)).measurable
      have hm3 : Measurable (fun u : ℝ =>
          (ρ i {x | |agHeightCoord a x - u| ≤ l}).toReal) := by
        let F : ℝ × Z 4 2 → ℝ := fun p =>
          {q : ℝ × Z 4 2 | |agHeightCoord a q.2 - q.1| ≤ l}.indicator (fun _ => (1 : ℝ)) p
        have hF : Measurable F :=
          measurable_const.indicator (measurableSet_le
            (((ag_height_cont a).measurable.comp measurable_snd).sub measurable_fst).abs
            measurable_const)
        have heq : (fun u : ℝ => (ρ i {x | |agHeightCoord a x - u| ≤ l}).toReal) =
            fun u => ∫ x, F (u, x) ∂(ρ i) := by
          funext u
          change (ρ i _).toReal = ∫ x, {x | |agHeightCoord a x - u| ≤ l}.indicator
            (fun _ => (1 : ℝ)) x ∂(ρ i)
          rw [integral_indicator (ag_window_meas a t u), setIntegral_const,
            smul_eq_mul, mul_one, Measure.real_def]
        rw [heq]
        exact (hF.stronglyMeasurable.integral_prod_right (ν := ρ i)).measurable
      have htot : Measurable (fun u : ℝ =>
          |lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
            lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)| +
          (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) *
            (ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
              {x | ‖PA A x - y‖ ≤ T})).toReal +
          2 * C_tail * t ^ (2 : ℝ) *
            (ρ i {x | |agHeightCoord a x - u| ≤ l}).toReal) :=
        ((hm1.abs).add (measurable_const.mul hm2)).add (measurable_const.mul hm3)
      refine (integrable_const (C0 * t ^ (-(2 : ℝ)) * (ρ i univ).toReal +
          (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) * (ρ i univ).toReal +
          2 * C_tail * t ^ (2 : ℝ) * (ρ i univ).toReal)).mono' htot.aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hm_le (S : Set (Z 4 2)) : (ρ i S).toReal ≤ (ρ i univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
      have hlp_le : |lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
          lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)| ≤
          C0 * t ^ (-(2 : ℝ)) * (ρ i univ).toReal := by
        letI : IsFiniteMeasure (agSrc ρ a t (u, B) i) := by unfold agSrc agSlice; infer_instance
        rw [ag_lowPass_sub_eq_annKernel ht _ (y + u • d)]
        calc |∫ w, agAnnKernel t (w - (y + u • d)) ∂agSrc ρ a t (u, B) i|
            ≤ ∫ w, |agAnnKernel t (w - (y + u • d))| ∂agSrc ρ a t (u, B) i :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _w, C0 * t ^ (-(2 : ℝ)) ∂agSrc ρ a t (u, B) i := by
              refine integral_mono ?_ (integrable_const _) (fun w => hK0 t ht _)
              exact (integrable_const (C0 * t ^ (-(2 : ℝ)))).mono'
                ((ag_annKernel_cont t ht).comp (continuous_id.sub continuous_const)).abs.aestronglyMeasurable
                (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_abs]; exact hK0 t ht _)
          _ = C0 * t ^ (-(2 : ℝ)) * (agSrc ρ a t (u, B) i univ).toReal := by
              rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
          _ ≤ C0 * t ^ (-(2 : ℝ)) * (ρ i univ).toReal := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              unfold agSrc
              rw [Measure.map_apply hPA_B.measurable MeasurableSet.univ, Set.preimage_univ,
                ag_slice_univ]
              exact hm_le _
      exact add_le_add (add_le_add hlp_le (mul_le_mul_of_nonneg_left (hm_le _) (by positivity)))
        (mul_le_mul_of_nonneg_left (hm_le _) (by positivity))
    calc 2 * l * |annularField t (ρ i) A y|
        = |2 * l * annularField t (ρ i) A y| := by
            rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hl)]
      _ = |∫ u in Icc (-3 * R) (3 * R),
            ∫ x in {x | |agHeightCoord a x - u| ≤ l},
              agAnnKernel t (PA A x - y) ∂(ρ i) ∂volume| := by rw [hrep]
      _ ≤ ∫ u in Icc (-3 * R) (3 * R),
            |∫ x in {x | |agHeightCoord a x - u| ≤ l},
              agAnnKernel t (PA A x - y) ∂(ρ i)| ∂volume := abs_integral_le_integral_abs
      _ ≤ _ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hRHS_int
            (ae_of_all _ fun u => hpt u)
  -- Now upgrade `|lowPass t α v - lowPass (2t) α v|` to `agP` + tail outside `agLight`
  have hlight_bound (p : ℝ × Mat 3 2) (i : ι) (v : E 2) :
      |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v| ≤
        (agLight t (agTst ν a b p))ᶜ.indicator
          (fun w => C0 * agDensity b t (agSrc ρ a t p i) w +
            C_tail * t ^ (2 : ℝ) * (ρ i univ).toReal) v +
        (agLight t (agTst ν a b p)).indicator
          (fun w => |lowPass t (agSrc ρ a t p i) w -
            lowPass (2 * t) (agSrc ρ a t p i) w|) v := by
    by_cases hv : v ∈ agLight t (agTst ν a b p)
    · rw [Set.indicator_of_mem hv, Set.indicator_of_notMem (by simpa using hv), zero_add]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_mem hv, add_zero]
      let α := agSrc ρ a t p i
      letI : IsFiniteMeasure α := by unfold α agSrc agSlice; infer_instance
      let r_loc := (1 + 2 * b) * T
      let Ball := Metric.closedBall v r_loc
      have hBall : MeasurableSet Ball := (isCompact_closedBall v r_loc).measurableSet
      rw [ag_lowPass_sub_eq_annKernel ht α v]
      calc |∫ w, agAnnKernel t (w - v) ∂α|
          ≤ ∫ w, |agAnnKernel t (w - v)| ∂α := abs_integral_le_integral_abs
        _ ≤ ∫ w, (Ball.indicator (fun _ => C0 * t ^ (-(2 : ℝ))) w + C_tail * t ^ (2 : ℝ)) ∂α := by
            refine integral_mono ?_ (((integrable_const _).indicator hBall).add (integrable_const _))
              fun w => ?_
            · exact (integrable_const (C0 * t ^ (-(2 : ℝ)))).mono'
                ((ag_annKernel_cont t ht).comp (continuous_id.sub continuous_const)).abs.aestronglyMeasurable
                (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_abs]; exact hK0 t ht _)
            · by_cases hw : w ∈ Ball
              · rw [Set.indicator_of_mem hw]
                exact (hK0 t ht _).trans (le_add_of_nonneg_right (by positivity))
              · rw [Set.indicator_of_notMem hw, zero_add]
                have hgt : r_loc < ‖w - v‖ := by
                  rw [Metric.mem_closedBall, dist_eq_norm] at hw
                  exact lt_of_not_ge hw
                have hge : T / 2 ≤ ‖w - v‖ := by
                  unfold r_loc at hgt; nlinarith
                exact hKt t ht ht1 _ hge
        _ = C0 * agDensity b t α v + C_tail * t ^ (2 : ℝ) * (α univ).toReal := by
            rw [integral_add ((integrable_const _).indicator hBall) (integrable_const _),
              integral_indicator hBall, setIntegral_const, integral_const,
              smul_eq_mul, smul_eq_mul, Measure.real_def, Measure.real_def]
            unfold agDensity Ball r_loc T
            ring
        _ ≤ C0 * agDensity b t α v + C_tail * t ^ (2 : ℝ) * (ρ i univ).toReal := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have hPA_B : Continuous (PA p.2) :=
              ag_pa_cont.comp (continuous_const.prodMk continuous_id)
            unfold α agSrc
            rw [Measure.map_apply hPA_B.measurable MeasurableSet.univ, Set.preimage_univ,
              ag_slice_univ]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  -- Now integrate the pointwise bound using ENNReal lintegrals and Tonelli
  have hmain_i (i : ι) :
      ENNReal.ofReal (2 * l) *
        (∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
          ENNReal.ofReal |annularField t (ρ i) A y| ∂(ν i A) ∂volume) ≤
      ENNReal.ofReal K_p *
        (∫⁻ p, ENNReal.ofReal (
          (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p i) v
            ∂(agTst ν a b p i)) +
          (∫ v in agLight t (agTst ν a b p),
            |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
            ∂(agTst ν a b p i))) ∂agParam R b) +
      ENNReal.ofReal (4 * b * C1 * t ^ (1.00298 : ℝ)) *
        (∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
          ENNReal.ofReal (T ^ (-(2 : ℝ))) *
            ρ i {x : Z 4 2 | ‖PA A x - y‖ ≤ T} ∂(ν i A) ∂volume) +
      ENNReal.ofReal (18 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3) * ρ i univ := by
    have hPA_meas_ann : Measurable (fun A : Mat 4 2 =>
        ∫⁻ y : E 2, ENNReal.ofReal |annularField t (ρ i) A y| ∂(ν i A)) := by
      have hreg : agRegular (fun A : Mat 4 2 => ν i A) (ENNReal.ofReal M_test) :=
        ⟨ENNReal.ofReal_lt_top, ag_individual_test ν htest i,
          fun s hs => (ν i).measurable_coe hs⟩
      have hF : Measurable (fun q : Mat 4 2 × E 2 =>
          ENNReal.ofReal |annularField t (ρ i) q.1 q.2|) := by
        have hker : Measurable (fun r : (Mat 4 2 × E 2) × Z 4 2 =>
            agAnnKernel t (PA r.1.1 r.2 - r.1.2)) :=
          (ag_annKernel_cont t ht).measurable.comp
            ((ag_pa4_cont.comp (continuous_fst.fst.prodMk continuous_snd)).sub
              continuous_fst.snd).measurable
        have heq : ∀ q : Mat 4 2 × E 2, annularField t (ρ i) q.1 q.2 =
            ∫ x, agAnnKernel t (PA q.1 x - q.2) ∂(ρ i) :=
          fun q => ag_annularField_eq_annKernel ht (ρ i) q.1 q.2
        simp_rw [heq]
        exact ((hker.stronglyMeasurable.integral_prod_right (ν := ρ i)).measurable).abs.ennreal_ofReal
      exact ag_expect_meas hreg hF
    -- Step 1: shear box 4 2 b into box 3 2 (2b) × agSlopes b
    have hstep1 :
        ENNReal.ofReal (2 * l) *
          (∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
            ENNReal.ofReal |annularField t (ρ i) A y| ∂(ν i A) ∂volume) ≤
        ∫⁻ B in box 3 2 (2 * b), ∫⁻ d, ∫⁻ y : E 2,
          ENNReal.ofReal (2 * l * |annularField t (ρ i) (agMatrix a B d) y|)
          ∂(ν i (agMatrix a B d)) ∂agSlopes b ∂volume := by
      have hle := ag_shear_box_le hb ha hPA_meas_ann
      refine (mul_le_mul_of_nonneg_left hle bot_le).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun B => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun d => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two hl.le)]
    -- Step 2: apply hslice_bound and swap u-integral outside (B, d, y)
    have hstep2 :
        (∫⁻ B in box 3 2 (2 * b), ∫⁻ d, ∫⁻ y : E 2,
          ENNReal.ofReal (2 * l * |annularField t (ρ i) (agMatrix a B d) y|)
          ∂(ν i (agMatrix a B d)) ∂agSlopes b ∂volume) ≤
        (∫⁻ p, ∫⁻ d, ∫⁻ y : E 2,
          ENNReal.ofReal |lowPass t (agSrc ρ a t p i) (y + p.1 • d) -
            lowPass (2 * t) (agSrc ρ a t p i) (y + p.1 • d)|
          ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b ∂agParam R b) +
        (∫⁻ p, ∫⁻ d, ∫⁻ y : E 2,
          ENNReal.ofReal ((2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ))) *
            ρ i ({x | |agHeightCoord a x - p.1| ≤ l} ∩
              {x | ‖PA (agMatrix a p.2 d) x - y‖ ≤ T})
          ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b ∂agParam R b) +
        (∫⁻ p, ∫⁻ d, ∫⁻ _y : E 2,
          ENNReal.ofReal (2 * C_tail * t ^ (2 : ℝ)) *
            ρ i {x | |agHeightCoord a x - p.1| ≤ l}
          ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b ∂agParam R b) := by
      -- Bound inner integrand by lintegral over u, then Tonelli
      let f1 : (ℝ × Mat 3 2) → E 2 → E 2 → ℝ≥0∞ := fun p d y =>
        ENNReal.ofReal |lowPass t (agSrc ρ a t p i) (y + p.1 • d) -
          lowPass (2 * t) (agSrc ρ a t p i) (y + p.1 • d)|
      let f2 : (ℝ × Mat 3 2) → E 2 → E 2 → ℝ≥0∞ := fun p d y =>
        ENNReal.ofReal ((2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ))) *
          ρ i ({x | |agHeightCoord a x - p.1| ≤ l} ∩
            {x | ‖PA (agMatrix a p.2 d) x - y‖ ≤ T})
      let f3 : (ℝ × Mat 3 2) → E 2 → E 2 → ℝ≥0∞ := fun p _d _y =>
        ENNReal.ofReal (2 * C_tail * t ^ (2 : ℝ)) *
          ρ i {x | |agHeightCoord a x - p.1| ≤ l}
      have hf1_m : Measurable (fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
          f1 (q.1.1, q.1.2.1) q.1.2.2 q.2) := by
        have hker : Measurable (fun r : ((ℝ × Mat 3 2 × E 2) × E 2) × Z 4 2 =>
            {x : Z 4 2 | |agHeightCoord a x - r.1.1.1| ≤ l}.indicator
              (fun x => agAnnKernel t (PA r.1.1.2.1 (agDrop x) -
                (r.1.2 + r.1.1.1 • r.1.1.2.2))) r.2) := by
          have hw : MeasurableSet
              {r : ((ℝ × Mat 3 2 × E 2) × E 2) × Z 4 2 |
                |agHeightCoord a r.2 - r.1.1.1| ≤ l} :=
            measurableSet_le (((ag_height_cont a).measurable.comp measurable_snd).sub
              measurable_fst.fst.fst).abs measurable_const
          exact ((ag_annKernel_cont t ht).comp
            ((ag_pa_cont.comp (continuous_fst.fst.snd.fst.prodMk
              (ag_drop_cont.comp continuous_snd))).sub
              (continuous_fst.snd.add
                (continuous_fst.fst.fst.smul continuous_fst.fst.snd.snd)))).measurable.indicator hw
        have heq : ∀ q : (ℝ × Mat 3 2 × E 2) × E 2,
            lowPass t (agSrc ρ a t (q.1.1, q.1.2.1) i) (q.2 + q.1.1 • q.1.2.2) -
              lowPass (2 * t) (agSrc ρ a t (q.1.1, q.1.2.1) i) (q.2 + q.1.1 • q.1.2.2) =
            ∫ x, {z : Z 4 2 | |agHeightCoord a z - q.1.1| ≤ l}.indicator
              (fun z => agAnnKernel t (PA q.1.2.1 (agDrop z) -
                (q.2 + q.1.1 • q.1.2.2))) x ∂(ρ i) := by
          intro q
          letI : IsFiniteMeasure (agSrc ρ a t (q.1.1, q.1.2.1) i) := by
            unfold agSrc agSlice; infer_instance
          have hPA_B : Continuous (PA q.1.2.1) := ag_pa3_fixed q.1.2.1
          rw [ag_lowPass_sub_eq_annKernel ht _ (q.2 + q.1.1 • q.1.2.2),
            integral_indicator (ag_window_meas a t q.1.1)]
          unfold agSrc agSlice
          have hm1 : AEStronglyMeasurable (fun w : E 2 => agAnnKernel t (w - (q.2 + q.1.1 • q.1.2.2)))
              ((((ρ i).restrict {x | |agHeightCoord a x - q.1.1| ≤ l}).map agDrop).map (PA q.1.2.1)) :=
            ((ag_annKernel_cont t ht).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
          have hm2 : AEStronglyMeasurable (fun z : Z 3 2 => agAnnKernel t (PA q.1.2.1 z - (q.2 + q.1.1 • q.1.2.2)))
              (((ρ i).restrict {x | |agHeightCoord a x - q.1.1| ≤ l}).map agDrop) :=
            ((ag_annKernel_cont t ht).comp (hPA_B.sub continuous_const)).aestronglyMeasurable
          exact (integral_map hPA_B.aemeasurable hm1).trans (integral_map ag_drop_cont.aemeasurable hm2)
        change Measurable (fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
          ENNReal.ofReal |lowPass t (agSrc ρ a t (q.1.1, q.1.2.1) i) (q.2 + q.1.1 • q.1.2.2) -
            lowPass (2 * t) (agSrc ρ a t (q.1.1, q.1.2.1) i) (q.2 + q.1.1 • q.1.2.2)|)
        simp_rw [heq]
        exact ((hker.stronglyMeasurable.integral_prod_right (ν := ρ i)).measurable).abs.ennreal_ofReal
      have hf2_m : Measurable (fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
          f2 (q.1.1, q.1.2.1) q.1.2.2 q.2) := by
        have hS : MeasurableSet {r : ((ℝ × Mat 3 2 × E 2) × E 2) × Z 4 2 |
            |agHeightCoord a r.2 - r.1.1.1| ≤ l ∧
              ‖PA (agMatrix a r.1.1.2.1 r.1.1.2.2) r.2 - r.1.2‖ ≤ T} :=
          (measurableSet_le (((ag_height_cont a).measurable.comp measurable_snd).sub
            measurable_fst.fst.fst).abs measurable_const).inter
            (measurableSet_le (((ag_pa4_cont.comp
              (((ag_matrix_cont a).comp
                (continuous_fst.fst.snd.fst.prodMk continuous_fst.fst.snd.snd)).prodMk
                continuous_snd)).sub continuous_fst.snd).norm.measurable) measurable_const)
        have hm : Measurable (fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
            ρ i ({x | |agHeightCoord a x - q.1.1| ≤ l} ∩
              {x | ‖PA (agMatrix a q.1.2.1 q.1.2.2) x - q.2‖ ≤ T})) := by
          have heq : (fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
              ρ i ({x | |agHeightCoord a x - q.1.1| ≤ l} ∩
                {x | ‖PA (agMatrix a q.1.2.1 q.1.2.2) x - q.2‖ ≤ T})) =
              fun q => ∫⁻ x, {r : ((ℝ × Mat 3 2 × E 2) × E 2) × Z 4 2 |
                |agHeightCoord a r.2 - r.1.1.1| ≤ l ∧
                  ‖PA (agMatrix a r.1.1.2.1 r.1.1.2.2) r.2 - r.1.2‖ ≤ T}.indicator
                (fun _ => (1 : ℝ≥0∞)) (q, x) ∂(ρ i) := by
            funext q
            have hs : MeasurableSet ({x | |agHeightCoord a x - q.1.1| ≤ l} ∩
                {x | ‖PA (agMatrix a q.1.2.1 q.1.2.2) x - q.2‖ ≤ T}) :=
              (ag_window_meas a t q.1.1).inter
                (measurableSet_le ((ag_pa4_fixed (agMatrix a q.1.2.1 q.1.2.2)).sub
                  continuous_const).norm.measurable measurable_const)
            change ρ i _ = ∫⁻ x, ({x | |agHeightCoord a x - q.1.1| ≤ l} ∩
                {x | ‖PA (agMatrix a q.1.2.1 q.1.2.2) x - q.2‖ ≤ T}).indicator
              (fun _ => (1 : ℝ≥0∞)) x ∂(ρ i)
            rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, one_mul]
          rw [heq]
          exact (measurable_const.indicator hS).lintegral_prod_right'
        exact measurable_const.mul hm
      have hf3_m : Measurable (fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
          f3 (q.1.1, q.1.2.1) q.1.2.2 q.2) := by
        have hS : MeasurableSet {r : ((ℝ × Mat 3 2 × E 2) × E 2) × Z 4 2 |
            |agHeightCoord a r.2 - r.1.1.1| ≤ l} :=
          measurableSet_le (((ag_height_cont a).measurable.comp measurable_snd).sub
            measurable_fst.fst.fst).abs measurable_const
        have hm : Measurable (fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
            ρ i {x | |agHeightCoord a x - q.1.1| ≤ l}) := by
          have heq : (fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
              ρ i {x | |agHeightCoord a x - q.1.1| ≤ l}) =
              fun q => ∫⁻ x, {r : ((ℝ × Mat 3 2 × E 2) × E 2) × Z 4 2 |
                |agHeightCoord a r.2 - r.1.1.1| ≤ l}.indicator (fun _ => (1 : ℝ≥0∞)) (q, x) ∂(ρ i) := by
            funext q
            change ρ i _ = ∫⁻ x, {x | |agHeightCoord a x - q.1.1| ≤ l}.indicator
              (fun _ => (1 : ℝ≥0∞)) x ∂(ρ i)
            rw [lintegral_indicator (ag_window_meas a t q.1.1), lintegral_const,
              Measure.restrict_apply_univ, one_mul]
          rw [heq]
          exact (measurable_const.indicator hS).lintegral_prod_right'
        exact measurable_const.mul hm
      let F := fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
        f1 (q.1.1, q.1.2.1) q.1.2.2 q.2 + f2 (q.1.1, q.1.2.1) q.1.2.2 q.2 +
          f3 (q.1.1, q.1.2.1) q.1.2.2 q.2
      have hF_m : Measurable F := (hf1_m.add hf2_m).add hf3_m
      have hpt_enn (B : Mat 3 2) (d : E 2) (hd : ‖d‖ ≤ 2 * b) (y : E 2) :
          ENNReal.ofReal (2 * l * |annularField t (ρ i) (agMatrix a B d) y|) ≤
            ∫⁻ u in Icc (-3 * R) (3 * R), F ((u, B, d), y) ∂volume := by
        have hslice_nn (u : ℝ) : 0 ≤
            |lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
              lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)| +
            (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) *
              (ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
                {x | ‖PA (agMatrix a B d) x - y‖ ≤ T})).toReal +
            2 * C_tail * t ^ (2 : ℝ) *
              (ρ i {x | |agHeightCoord a x - u| ≤ l}).toReal := by
          refine add_nonneg (add_nonneg (abs_nonneg _) ?_) ?_
          · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
              ENNReal.toReal_nonneg
          · exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
        have hRHS_m : Measurable (fun u : ℝ => F ((u, B, d), y)) :=
          hF_m.comp ((measurable_id.prodMk (measurable_const.prodMk measurable_const)).prodMk measurable_const)
        refine (ENNReal.ofReal_le_ofReal (hslice_bound i B d hd y)).trans ?_
        have hF_ge (u : ℝ) :
            ENNReal.ofReal (|lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
              lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)| +
            (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) *
              (ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
                {x | ‖PA (agMatrix a B d) x - y‖ ≤ T})).toReal +
            2 * C_tail * t ^ (2 : ℝ) *
              (ρ i {x | |agHeightCoord a x - u| ≤ l}).toReal) ≤ F ((u, B, d), y) := by
          rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) ENNReal.toReal_nonneg))
            (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
            ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
          refine add_le_add (add_le_add le_rfl ?_) ?_
          · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]
          · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]
        have hint_ofReal :
            ENNReal.ofReal (∫ u in Icc (-3 * R) (3 * R),
              (|lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
                lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)| +
              (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) *
                (ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
                  {x | ‖PA (agMatrix a B d) x - y‖ ≤ T})).toReal +
              2 * C_tail * t ^ (2 : ℝ) *
                (ρ i {x | |agHeightCoord a x - u| ≤ l}).toReal) ∂volume) ≤
            ∫⁻ u in Icc (-3 * R) (3 * R), F ((u, B, d), y) ∂volume := by
          by_cases hint : Integrable (fun u : ℝ =>
              |lowPass t (agSrc ρ a t (u, B) i) (y + u • d) -
                lowPass (2 * t) (agSrc ρ a t (u, B) i) (y + u • d)| +
              (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) *
                (ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
                  {x | ‖PA (agMatrix a B d) x - y‖ ≤ T})).toReal +
              2 * C_tail * t ^ (2 : ℝ) *
                (ρ i {x | |agHeightCoord a x - u| ≤ l}).toReal)
              (volume.restrict (Icc (-3 * R) (3 * R)))
          · rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hslice_nn)]
            exact lintegral_mono hF_ge
          · rw [integral_undef hint, ENNReal.ofReal_zero]; exact bot_le
        exact hint_ofReal
      have hle_tot :
          (∫⁻ B in box 3 2 (2 * b), ∫⁻ d, ∫⁻ y : E 2,
            ENNReal.ofReal (2 * l * |annularField t (ρ i) (agMatrix a B d) y|)
            ∂(ν i (agMatrix a B d)) ∂agSlopes b ∂volume) ≤
          ∫⁻ p, ∫⁻ d, ∫⁻ y : E 2, F ((p.1, p.2, d), y)
            ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b ∂agParam R b := by
        have h1 : (∫⁻ B in box 3 2 (2 * b), ∫⁻ d, ∫⁻ y : E 2,
              ENNReal.ofReal (2 * l * |annularField t (ρ i) (agMatrix a B d) y|)
              ∂(ν i (agMatrix a B d)) ∂agSlopes b ∂volume) ≤
            ∫⁻ B in box 3 2 (2 * b), ∫⁻ d, ∫⁻ y : E 2,
              (∫⁻ u in Icc (-3 * R) (3 * R), F ((u, B, d), y) ∂volume)
              ∂(ν i (agMatrix a B d)) ∂agSlopes b ∂volume := by
          refine lintegral_mono fun B => lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (isCompact_closedBall (0 : E 2) (2 * b)).measurableSet]
            with d hd
          rw [Metric.mem_closedBall, dist_zero_right] at hd
          exact lintegral_mono fun y => hpt_enn B d hd y
        refine h1.trans (le_of_eq ?_)
        have hswap_y (B : Mat 3 2) (d : E 2) :
            (∫⁻ y : E 2, ∫⁻ u in Icc (-3 * R) (3 * R), F ((u, B, d), y) ∂volume
              ∂(ν i (agMatrix a B d))) =
            ∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ y : E 2, F ((u, B, d), y)
              ∂(ν i (agMatrix a B d)) ∂volume := by
          haveI : IsFiniteMeasure (ν i (agMatrix a B d)) :=
            ⟨lt_of_le_of_lt (ag_individual_test ν htest i _) ENNReal.ofReal_lt_top⟩
          haveI : SFinite (volume.restrict (Icc (-3 * R) (3 * R))) := inferInstance
          refine lintegral_lintegral_swap ?_
          exact (hF_m.comp ((measurable_snd.prodMk
            (measurable_const.prodMk measurable_const)).prodMk measurable_fst)).aemeasurable
        simp_rw [hswap_y]
        have hreg_u : agRegular (fun q : ℝ × Mat 3 2 × E 2 => ν i (agMatrix a q.2.1 q.2.2))
            (ENNReal.ofReal M_test) :=
          ⟨ENNReal.ofReal_lt_top, fun q => ag_individual_test ν htest i _,
            fun s hs => ((ν i).measurable_coe hs).comp
              ((ag_matrix_cont a).measurable.comp measurable_snd)⟩
        have hG_m : Measurable (fun q : ℝ × Mat 3 2 × E 2 =>
            ∫⁻ y : E 2, F (q, y) ∂(ν i (agMatrix a q.2.1 q.2.2))) :=
          ag_expect_meas hreg_u hF_m
        have hswap_d (B : Mat 3 2) :
            (∫⁻ d, ∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ y : E 2, F ((u, B, d), y)
              ∂(ν i (agMatrix a B d)) ∂volume ∂agSlopes b) =
            ∫⁻ u in Icc (-3 * R) (3 * R), ∫⁻ d, ∫⁻ y : E 2, F ((u, B, d), y)
              ∂(ν i (agMatrix a B d)) ∂agSlopes b ∂volume := by
          letI := ag_slopes_finite b
          refine lintegral_lintegral_swap ?_
          exact (hG_m.comp (measurable_snd.prodMk
            (measurable_const.prodMk measurable_fst))).aemeasurable
        simp_rw [hswap_d]
        have hconst_d : agRegular (fun _ : ℝ × Mat 3 2 => agSlopes b) (agSlopes b univ) := by
          letI := ag_slopes_finite b
          exact ⟨measure_lt_top _ _, fun _ => le_rfl, fun _ _ => measurable_const⟩
        have hH_m : Measurable (fun p : ℝ × Mat 3 2 =>
            ∫⁻ d, ∫⁻ y : E 2, F ((p.1, p.2, d), y)
              ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) := by
          have hG' : Measurable (fun r : (ℝ × Mat 3 2) × E 2 =>
              ∫⁻ y : E 2, F ((r.1.1, r.1.2, r.2), y) ∂(ν i (agMatrix a r.1.2 r.2))) :=
            hG_m.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
          exact ag_expect_meas hconst_d hG'
        unfold agParam
        rw [lintegral_prod_symm _ hH_m.aemeasurable]
      refine hle_tot.trans (le_of_eq ?_)
      have hreg_u : agRegular (fun q : ℝ × Mat 3 2 × E 2 => ν i (agMatrix a q.2.1 q.2.2))
          (ENNReal.ofReal M_test) :=
        ⟨ENNReal.ofReal_lt_top, fun q => ag_individual_test ν htest i _,
          fun s hs => ((ν i).measurable_coe hs).comp
            ((ag_matrix_cont a).measurable.comp measurable_snd)⟩
      have hconst_d : agRegular (fun _ : ℝ × Mat 3 2 => agSlopes b) (agSlopes b univ) := by
        letI := ag_slopes_finite b
        exact ⟨measure_lt_top _ _, fun _ => le_rfl, fun _ _ => measurable_const⟩
      have h_add_y (p : ℝ × Mat 3 2) (d : E 2) :
          (∫⁻ y : E 2, F ((p.1, p.2, d), y) ∂(ν i (agMatrix a p.2 d))) =
            (∫⁻ y : E 2, f1 p d y ∂(ν i (agMatrix a p.2 d))) +
            (∫⁻ y : E 2, f2 p d y ∂(ν i (agMatrix a p.2 d))) +
            (∫⁻ y : E 2, f3 p d y ∂(ν i (agMatrix a p.2 d))) :=
        ag_lintegral_three_add (ν i (agMatrix a p.2 d))
          (ag_meas_pair_right hf1_m (p.1, p.2, d))
          (ag_meas_pair_right hf2_m (p.1, p.2, d))
      have hG1 : Measurable (fun q : ℝ × Mat 3 2 × E 2 =>
          ∫⁻ y : E 2, f1 (q.1, q.2.1) q.2.2 y ∂(ν i (agMatrix a q.2.1 q.2.2))) :=
        ag_expect_meas hreg_u hf1_m
      have hG2 : Measurable (fun q : ℝ × Mat 3 2 × E 2 =>
          ∫⁻ y : E 2, f2 (q.1, q.2.1) q.2.2 y ∂(ν i (agMatrix a q.2.1 q.2.2))) :=
        ag_expect_meas hreg_u hf2_m
      have h_add_d (p : ℝ × Mat 3 2) :
          (∫⁻ d, ∫⁻ y : E 2, F ((p.1, p.2, d), y) ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) =
            (∫⁻ d, ∫⁻ y : E 2, f1 p d y ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) +
            (∫⁻ d, ∫⁻ y : E 2, f2 p d y ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) +
            (∫⁻ d, ∫⁻ y : E 2, f3 p d y ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) := by
        trans (∫⁻ d, ((∫⁻ y : E 2, f1 p d y ∂(ν i (agMatrix a p.2 d))) +
              (∫⁻ y : E 2, f2 p d y ∂(ν i (agMatrix a p.2 d))) +
              (∫⁻ y : E 2, f3 p d y ∂(ν i (agMatrix a p.2 d)))) ∂agSlopes b)
        · exact lintegral_congr fun d => h_add_y p d
        · have m1 : Measurable (fun d : E 2 => ∫⁻ y : E 2, f1 p d y ∂(ν i (agMatrix a p.2 d))) :=
            hG1.comp ((measurable_const (a := p.1)).prodMk ((measurable_const (a := p.2)).prodMk measurable_id))
          have m2 : Measurable (fun d : E 2 => ∫⁻ y : E 2, f2 p d y ∂(ν i (agMatrix a p.2 d))) :=
            hG2.comp ((measurable_const (a := p.1)).prodMk ((measurable_const (a := p.2)).prodMk measurable_id))
          exact ag_lintegral_three_add (agSlopes b) m1 m2
      have hH1 : Measurable (fun p : ℝ × Mat 3 2 =>
          ∫⁻ d, ∫⁻ y : E 2, f1 p d y ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) := by
        have hG1' : Measurable (fun r : (ℝ × Mat 3 2) × E 2 =>
            ∫⁻ y : E 2, f1 r.1 r.2 y ∂(ν i (agMatrix a r.1.2 r.2))) :=
          hG1.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
        exact ag_expect_meas hconst_d hG1'
      have hH2 : Measurable (fun p : ℝ × Mat 3 2 =>
          ∫⁻ d, ∫⁻ y : E 2, f2 p d y ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) := by
        have hG2' : Measurable (fun r : (ℝ × Mat 3 2) × E 2 =>
            ∫⁻ y : E 2, f2 r.1 r.2 y ∂(ν i (agMatrix a r.1.2 r.2))) :=
          hG2.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
        exact ag_expect_meas hconst_d hG2'
      trans (∫⁻ p, ((∫⁻ d, ∫⁻ y : E 2, f1 p d y ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) +
            (∫⁻ d, ∫⁻ y : E 2, f2 p d y ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) +
            (∫⁻ d, ∫⁻ y : E 2, f3 p d y ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b)) ∂agParam R b)
      · exact lintegral_congr fun p => h_add_d p
      · exact ag_lintegral_three_add (agParam R b) hH1 hH2
    -- Step 3: bound each of the three terms in hstep2
    have hterm1 :
        (∫⁻ p, ∫⁻ d, ∫⁻ y : E 2,
          ENNReal.ofReal |lowPass t (agSrc ρ a t p i) (y + p.1 • d) -
            lowPass (2 * t) (agSrc ρ a t p i) (y + p.1 • d)|
          ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b ∂agParam R b) ≤
        ENNReal.ofReal K_p *
          (∫⁻ p, ENNReal.ofReal (
            (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p i) v
              ∂(agTst ν a b p i)) +
            (∫ v in agLight t (agTst ν a b p),
              |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
              ∂(agTst ν a b p i))) ∂agParam R b) +
        ENNReal.ofReal (6 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3) * ρ i univ := by
      have hinner (p : ℝ × Mat 3 2) :
          (∫⁻ d, ∫⁻ y : E 2,
            ENNReal.ofReal |lowPass t (agSrc ρ a t p i) (y + p.1 • d) -
              lowPass (2 * t) (agSrc ρ a t p i) (y + p.1 • d)|
            ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) ≤
          ENNReal.ofReal K_p * ENNReal.ofReal (
            (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p i) v
              ∂(agTst ν a b p i)) +
            (∫ v in agLight t (agTst ν a b p),
              |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
              ∂(agTst ν a b p i))) +
          ENNReal.ofReal (C_tail * t ^ (2 : ℝ) * M_test * S2) * ρ i univ := by
        let κ := fun d : E 2 => ν i (agMatrix a p.2 d)
        have hκ : agRegular κ (ENNReal.ofReal M_test) :=
          ⟨ENNReal.ofReal_lt_top, fun d => ag_individual_test ν htest i _,
            fun s hs => ((ν i).measurable_coe hs).comp
              ((ag_matrix_cont a).measurable.comp (measurable_const.prodMk measurable_id))⟩
        letI : IsFiniteMeasure (agSrc ρ a t p i) := by unfold agSrc agSlice; infer_instance
        letI : ∀ j, IsFiniteMeasure (agTst ν a b p j) :=
          fun j => ag_tst_finite ν htest a b p j
        have hlp_m : Measurable (fun v : E 2 =>
            |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|) := by
          simp_rw [ag_lowPass_sub_eq_annKernel ht (agSrc ρ a t p i)]
          have hker_v : Measurable (fun q : E 2 × E 2 => agAnnKernel t (q.2 - q.1)) :=
            (ag_annKernel_cont t ht).measurable.comp (continuous_snd.sub continuous_fst).measurable
          exact (hker_v.stronglyMeasurable.integral_prod_right
              (ν := agSrc ρ a t p i)).measurable.abs
        have hline := ag_line_lintegral hκ b p.1 hlp_m.ennreal_ofReal
        change (∫⁻ d, ∫⁻ y : E 2, _ ∂κ d ∂agSlopes b) ≤ _
        rw [← hline]
        change (∫⁻ v, ENNReal.ofReal |lowPass t (agSrc ρ a t p i) v -
            lowPass (2 * t) (agSrc ρ a t p i) v| ∂(agTst ν a b p i)) ≤ _
        have hV : MeasurableSet (agLight t (agTst ν a b p)) :=
          ag_light_meas t (agTst ν a b p)
        have hD_m : Measurable (agDensity b t (agSrc ρ a t p i)) :=
          measurable_const.mul (ag_ball_meas _ ((1 + 2 * b) * T))
        have hD_int : Integrable (agDensity b t (agSrc ρ a t p i)) (agTst ν a b p i) := by
          let C := t ^ (-(2 : ℝ)) * (agSrc ρ a t p i univ).toReal
          refine (integrable_const C).mono' hD_m.aestronglyMeasurable ?_
          filter_upwards with v
          rw [Real.norm_eq_abs, abs_of_nonneg (ag_density_nonneg ht _ v)]
          exact mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _)))
            (by positivity)
        have hlp_int : Integrable (fun v => |lowPass t (agSrc ρ a t p i) v -
            lowPass (2 * t) (agSrc ρ a t p i) v|) (agTst ν a b p i) := by
          refine (integrable_const (C0 * t ^ (-(2 : ℝ)) * (agSrc ρ a t p i univ).toReal)).mono'
            hlp_m.aestronglyMeasurable ?_
          filter_upwards with v
          rw [Real.norm_eq_abs, abs_abs, ag_lowPass_sub_eq_annKernel ht _ v]
          calc |∫ w, agAnnKernel t (w - v) ∂agSrc ρ a t p i|
              ≤ ∫ w, |agAnnKernel t (w - v)| ∂agSrc ρ a t p i := abs_integral_le_integral_abs
            _ ≤ ∫ _w, C0 * t ^ (-(2 : ℝ)) ∂agSrc ρ a t p i := by
                refine integral_mono ?_ (integrable_const _) (fun w => hK0 t ht _)
                exact (integrable_const (C0 * t ^ (-(2 : ℝ)))).mono'
                  ((ag_annKernel_cont t ht).comp (continuous_id.sub continuous_const)).abs.aestronglyMeasurable
                  (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_abs]; exact hK0 t ht _)
            _ = _ := by rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
        rw [← ofReal_integral_eq_lintegral_ofReal hlp_int (ae_of_all _ fun _ => abs_nonneg _)]
        have hsplit_int :
            (∫ v, |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
              ∂(agTst ν a b p i)) ≤
            K_p * ((∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p i) v
                ∂(agTst ν a b p i)) +
              (∫ v in agLight t (agTst ν a b p),
                |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
                ∂(agTst ν a b p i))) +
            C_tail * t ^ (2 : ℝ) * (ρ i univ).toReal * (agTst ν a b p i univ).toReal := by
          have hi1 : Integrable ((agLight t (agTst ν a b p))ᶜ.indicator
              (fun w => C0 * agDensity b t (agSrc ρ a t p i) w +
                C_tail * t ^ (2 : ℝ) * (ρ i univ).toReal)) (agTst ν a b p i) :=
            ((hD_int.const_mul C0).add (integrable_const _)).indicator hV.compl
          have hi2 : Integrable ((agLight t (agTst ν a b p)).indicator
              (fun w => |lowPass t (agSrc ρ a t p i) w -
                lowPass (2 * t) (agSrc ρ a t p i) w|)) (agTst ν a b p i) :=
            hlp_int.indicator hV
          refine (integral_mono hlp_int (hi1.add hi2) (hlight_bound p i)).trans ?_
          simp only [Pi.add_apply]
          rw [integral_add hi1 hi2, integral_indicator hV.compl, integral_indicator hV,
            integral_add (hD_int.restrict.const_mul C0) (integrable_const _),
            integral_const_mul, integral_const, smul_eq_mul, Measure.real_def,
            Measure.restrict_apply_univ]
          have hKp1 : 1 ≤ K_p := le_max_left 1 C0
          have hKp0 : C0 ≤ K_p := le_max_right 1 C0
          have hm1 : 0 ≤ ∫ v in (agLight t (agTst ν a b p))ᶜ,
              agDensity b t (agSrc ρ a t p i) v ∂(agTst ν a b p i) :=
            integral_nonneg fun v => ag_density_nonneg ht _ v
          have hm2 : 0 ≤ ∫ v in agLight t (agTst ν a b p),
              |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
              ∂(agTst ν a b p i) := integral_nonneg fun _ => abs_nonneg _
          have hrest : (agTst ν a b p i (agLight t (agTst ν a b p))ᶜ).toReal ≤
              (agTst ν a b p i univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
          nlinarith [mul_le_mul_of_nonneg_right hrest (show 0 ≤ C_tail * t ^ (2 : ℝ) * (ρ i univ).toReal by positivity)]
        refine (ENNReal.ofReal_le_ofReal hsplit_int).trans ?_
        have hm_tst : (agTst ν a b p i univ).toReal ≤ M_test * S2 := by
          have h1 := ag_line_mass hκ b p.1
          change agTst ν a b p i univ ≤ ENNReal.ofReal M_test * agSlopes b univ at h1
          letI := ag_slopes_finite b
          have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMt.le] at h2
          exact h2
        have hnn_term : 0 ≤ K_p * ((∫ v in (agLight t (agTst ν a b p))ᶜ,
              agDensity b t (agSrc ρ a t p i) v ∂(agTst ν a b p i)) +
            (∫ v in agLight t (agTst ν a b p),
              |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
              ∂(agTst ν a b p i))) :=
          mul_nonneg (by unfold K_p; positivity)
            (add_nonneg (integral_nonneg fun v => ag_density_nonneg ht _ v)
              (integral_nonneg fun _ => abs_nonneg _))
        rw [ENNReal.ofReal_add hnn_term (by positivity),
          ENNReal.ofReal_mul (by unfold K_p; positivity)]
        refine add_le_add le_rfl ?_
        calc ENNReal.ofReal (C_tail * t ^ (2 : ℝ) * (ρ i univ).toReal * (agTst ν a b p i univ).toReal)
            ≤ ENNReal.ofReal (C_tail * t ^ (2 : ℝ) * M_test * S2 * (ρ i univ).toReal) := by
              apply ENNReal.ofReal_le_ofReal
              have := mul_le_mul_of_nonneg_left hm_tst
                (show 0 ≤ C_tail * t ^ (2 : ℝ) * (ρ i univ).toReal by positivity)
              linarith
          _ = ENNReal.ofReal (C_tail * t ^ (2 : ℝ) * M_test * S2) * ρ i univ := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]
      calc (∫⁻ p, ∫⁻ d, ∫⁻ y : E 2, _ ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b ∂agParam R b)
          ≤ ∫⁻ p, (ENNReal.ofReal K_p * ENNReal.ofReal (
              (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p i) v
                ∂(agTst ν a b p i)) +
              (∫ v in agLight t (agTst ν a b p),
                |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
                ∂(agTst ν a b p i))) +
            ENNReal.ofReal (C_tail * t ^ (2 : ℝ) * M_test * S2) * ρ i univ) ∂agParam R b :=
          lintegral_mono hinner
        _ = (∫⁻ p, ENNReal.ofReal K_p * ENNReal.ofReal (
              (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p i) v
                ∂(agTst ν a b p i)) +
              (∫ v in agLight t (agTst ν a b p),
                |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
                ∂(agTst ν a b p i))) ∂agParam R b) +
            (∫⁻ _p, ENNReal.ofReal (C_tail * t ^ (2 : ℝ) * M_test * S2) * ρ i univ ∂agParam R b) :=
          lintegral_add_right _ measurable_const
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]
            refine add_le_add le_rfl ?_
            have hparam : agParam R b univ = ENNReal.ofReal (6 * R * V3) := by
              unfold agParam
              rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
                Measure.restrict_apply_univ, Real.volume_Icc,
                show 3 * R - -3 * R = 6 * R by ring,
                ← ENNReal.ofReal_toReal (ag_box_three_finite hb).ne,
                ← ENNReal.ofReal_mul (by positivity)]
            rw [hparam, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)) bot_le
    -- Term 2: integrate u first (length ≤ 2l), then shear back to box 4 2 b!
    have hterm2 :
        (∫⁻ p, ∫⁻ d, ∫⁻ y : E 2,
          ENNReal.ofReal ((2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ))) *
            ρ i ({x | |agHeightCoord a x - p.1| ≤ l} ∩
              {x | ‖PA (agMatrix a p.2 d) x - y‖ ≤ T})
          ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b ∂agParam R b) ≤
        ENNReal.ofReal (4 * b * C1 * t ^ (1.00298 : ℝ)) *
          (∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
            ENNReal.ofReal (T ^ (-(2 : ℝ))) *
              ρ i {x : Z 4 2 | ‖PA A x - y‖ ≤ T} ∂(ν i A) ∂volume) := by
      -- For fixed B, d, y: ∫ u in [-3R,3R], ρ i ({|h-u|≤l} ∩ D) ≤ 2l * ρ i D
      have hu_slice (A : Mat 4 2) (y : E 2) :
          (∫⁻ u in Icc (-3 * R) (3 * R),
            ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩ {x | ‖PA A x - y‖ ≤ T}) ∂volume) ≤
          ENNReal.ofReal (2 * l) * ρ i {x | ‖PA A x - y‖ ≤ T} := by
        have hPA_A : Continuous (PA A) := ag_pa4_fixed A
        let D_set := {x : Z 4 2 | ‖PA A x - y‖ ≤ T}
        have hD : MeasurableSet D_set :=
          measurableSet_le (hPA_A.sub continuous_const).norm.measurable measurable_const
        have hle := ag_window_mass a ht ((ρ i).restrict D_set)
        have h1 : (∫⁻ u in Icc (-3 * R) (3 * R),
            ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩ D_set) ∂volume) ≤
            ∫⁻ u : ℝ, ((ρ i).restrict D_set) {x | |agHeightCoord a x - u| ≤ l} := by
          refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
          refine lintegral_congr fun u => ?_
          rw [Measure.restrict_apply (ag_window_meas a t u)]
        refine h1.trans (hle.trans (le_of_eq ?_))
        rw [Measure.restrict_apply_univ]
      -- Swap u inside (B, d, y) and apply shear equality using ν i A = 0 outside box 4 2 b
      let c_fac := ENNReal.ofReal ((2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)))
      have hmeas_y : Measurable (fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
          c_fac * ρ i ({x | |agHeightCoord a x - q.1.1| ≤ l} ∩
            {x | ‖PA (agMatrix a q.1.2.1 q.1.2.2) x - q.2‖ ≤ T})) := by
        have hS : MeasurableSet {r : ((ℝ × Mat 3 2 × E 2) × E 2) × Z 4 2 |
            |agHeightCoord a r.2 - r.1.1.1| ≤ l ∧
              ‖PA (agMatrix a r.1.1.2.1 r.1.1.2.2) r.2 - r.1.2‖ ≤ T} :=
          (measurableSet_le (((ag_height_cont a).measurable.comp measurable_snd).sub
            measurable_fst.fst.fst).abs measurable_const).inter
            (measurableSet_le (((ag_pa4_cont.comp
              (((ag_matrix_cont a).comp
                (continuous_fst.fst.snd.fst.prodMk continuous_fst.fst.snd.snd)).prodMk
                continuous_snd)).sub continuous_fst.snd).norm.measurable) measurable_const)
        refine measurable_const.mul ?_
        have heq : (fun q : (ℝ × Mat 3 2 × E 2) × E 2 =>
            ρ i ({x | |agHeightCoord a x - q.1.1| ≤ l} ∩
              {x | ‖PA (agMatrix a q.1.2.1 q.1.2.2) x - q.2‖ ≤ T})) =
            fun q => ∫⁻ x, {r : ((ℝ × Mat 3 2 × E 2) × E 2) × Z 4 2 |
              |agHeightCoord a r.2 - r.1.1.1| ≤ l ∧
                ‖PA (agMatrix a r.1.1.2.1 r.1.1.2.2) r.2 - r.1.2‖ ≤ T}.indicator
              (fun _ => (1 : ℝ≥0∞)) (q, x) ∂(ρ i) := by
          funext q
          have hs : MeasurableSet ({x | |agHeightCoord a x - q.1.1| ≤ l} ∩
              {x | ‖PA (agMatrix a q.1.2.1 q.1.2.2) x - q.2‖ ≤ T}) :=
            (ag_window_meas a t q.1.1).inter
              (measurableSet_le ((ag_pa4_fixed (agMatrix a q.1.2.1 q.1.2.2)).sub
                continuous_const).norm.measurable measurable_const)
          change ρ i _ = ∫⁻ x, ({x | |agHeightCoord a x - q.1.1| ≤ l} ∩
              {x | ‖PA (agMatrix a q.1.2.1 q.1.2.2) x - q.2‖ ≤ T}).indicator
            (fun _ => (1 : ℝ≥0∞)) x ∂(ρ i)
          rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, one_mul]
        rw [heq]
        exact (measurable_const.indicator hS).lintegral_prod_right'
      have hreg_u : agRegular (fun q : ℝ × Mat 3 2 × E 2 => ν i (agMatrix a q.2.1 q.2.2))
          (ENNReal.ofReal M_test) :=
        ⟨ENNReal.ofReal_lt_top, fun q => ag_individual_test ν htest i _,
          fun s hs => ((ν i).measurable_coe hs).comp
            ((ag_matrix_cont a).measurable.comp measurable_snd)⟩
      have hG_m := ag_expect_meas hreg_u hmeas_y
      have hconst_d : agRegular (fun _ : ℝ × Mat 3 2 => agSlopes b) (agSlopes b univ) := by
        letI := ag_slopes_finite b
        exact ⟨measure_lt_top _ _, fun _ => le_rfl, fun _ _ => measurable_const⟩
      have hH_m : Measurable (fun p : ℝ × Mat 3 2 =>
          ∫⁻ d, ∫⁻ y : E 2, c_fac *
            ρ i ({x | |agHeightCoord a x - p.1| ≤ l} ∩
              {x | ‖PA (agMatrix a p.2 d) x - y‖ ≤ T})
          ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b) :=
        ag_expect_meas hconst_d
          (hG_m.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
      have hswap_all :
          (∫⁻ p, ∫⁻ d, ∫⁻ y : E 2, c_fac *
            ρ i ({x | |agHeightCoord a x - p.1| ≤ l} ∩
              {x | ‖PA (agMatrix a p.2 d) x - y‖ ≤ T})
            ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b ∂agParam R b) =
          ∫⁻ B in box 3 2 (2 * b), ∫⁻ d, ∫⁻ y : E 2,
            (∫⁻ u in Icc (-3 * R) (3 * R), c_fac *
              ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
                {x | ‖PA (agMatrix a B d) x - y‖ ≤ T}) ∂volume)
            ∂(ν i (agMatrix a B d)) ∂agSlopes b ∂volume := by
        unfold agParam
        rw [lintegral_prod_symm _ hH_m.aemeasurable]
        refine lintegral_congr fun B => ?_
        letI := ag_slopes_finite b
        have hG_B : Measurable (fun q : ℝ × E 2 =>
            ∫⁻ y : E 2, c_fac * ρ i ({x | |agHeightCoord a x - q.1| ≤ l} ∩
              {x | ‖PA (agMatrix a B q.2) x - y‖ ≤ T}) ∂(ν i (agMatrix a B q.2))) :=
          hG_m.comp (measurable_fst.prodMk ((measurable_const (a := B)).prodMk measurable_snd))
        rw [lintegral_lintegral_swap hG_B.aemeasurable]
        refine lintegral_congr fun d => ?_
        haveI : IsFiniteMeasure (ν i (agMatrix a B d)) :=
          ⟨lt_of_le_of_lt (ag_individual_test ν htest i _) ENNReal.ofReal_lt_top⟩
        have hm_uy : Measurable (Function.uncurry fun (u : ℝ) (y : E 2) =>
            c_fac * ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
              {x | ‖PA (agMatrix a B d) x - y‖ ≤ T})) :=
          hmeas_y.comp ((measurable_fst.prodMk (measurable_const (a := (B, d)))).prodMk measurable_snd)
        exact lintegral_lintegral_swap
          (μ := (volume : Measure ℝ).restrict (Icc (-3 * R) (3 * R)))
          (ν := ν i (agMatrix a B d)) hm_uy.aemeasurable
      change (∫⁻ p, ∫⁻ d, ∫⁻ y : E 2, c_fac * _ ∂_ ∂_ ∂_) ≤ _
      rw [hswap_all]
      have hbd1 :
          (∫⁻ B in box 3 2 (2 * b), ∫⁻ d, ∫⁻ y : E 2,
            (∫⁻ u in Icc (-3 * R) (3 * R), c_fac *
              ρ i ({x | |agHeightCoord a x - u| ≤ l} ∩
                {x | ‖PA (agMatrix a B d) x - y‖ ≤ T}) ∂volume)
            ∂(ν i (agMatrix a B d)) ∂agSlopes b ∂volume) ≤
          ∫⁻ B : Mat 3 2, ∫⁻ d : E 2,
            (∫⁻ y : E 2, ENNReal.ofReal (4 * b * C1 * t ^ (1.00298 : ℝ)) *
              (ENNReal.ofReal (T ^ (-(2 : ℝ))) *
                ρ i {x | ‖PA (agMatrix a B d) x - y‖ ≤ T})
            ∂(ν i (agMatrix a B d))) ∂volume ∂volume := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun B => ?_)
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun d => ?_)
        refine lintegral_mono fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_of_nonneg_left (hu_slice (agMatrix a B d) y) bot_le).trans (le_of_eq ?_)
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : t ^ (0.00148 : ℝ) * l = t ^ (1.00298 : ℝ) := by
          unfold l; rw [← Real.rpow_add ht]; norm_num
        calc (2 * b * C1) * t ^ (0.00148 : ℝ) * T ^ (-(2 : ℝ)) * (2 * l)
            = 4 * b * C1 * (t ^ (0.00148 : ℝ) * l) * T ^ (-(2 : ℝ)) := by ring
          _ = 4 * b * C1 * t ^ (1.00298 : ℝ) * T ^ (-(2 : ℝ)) := by rw [hpow]
      refine hbd1.trans (le_of_eq ?_)
      have hm_disk : Measurable (fun A : Mat 4 2 =>
          ∫⁻ y : E 2, ENNReal.ofReal (4 * b * C1 * t ^ (1.00298 : ℝ)) *
            (ENNReal.ofReal (T ^ (-(2 : ℝ))) * ρ i {x | ‖PA A x - y‖ ≤ T}) ∂(ν i A)) := by
        have hreg : agRegular (fun A : Mat 4 2 => ν i A) (ENNReal.ofReal M_test) :=
          ⟨ENNReal.ofReal_lt_top, ag_individual_test ν htest i,
            fun s hs => (ν i).measurable_coe hs⟩
        have hS : MeasurableSet {r : (Mat 4 2 × E 2) × Z 4 2 |
            ‖PA r.1.1 r.2 - r.1.2‖ ≤ T} :=
          measurableSet_le ((ag_pa4_cont.comp (continuous_fst.fst.prodMk continuous_snd)).sub
            continuous_fst.snd).norm.measurable measurable_const
        have hm : Measurable (fun q : Mat 4 2 × E 2 =>
            ρ i {x | ‖PA q.1 x - q.2‖ ≤ T}) := by
          have heq : (fun q : Mat 4 2 × E 2 => ρ i {x | ‖PA q.1 x - q.2‖ ≤ T}) =
              fun q => ∫⁻ x, {r : (Mat 4 2 × E 2) × Z 4 2 |
                ‖PA r.1.1 r.2 - r.1.2‖ ≤ T}.indicator (fun _ => (1 : ℝ≥0∞)) (q, x) ∂(ρ i) := by
            funext q
            have hs : MeasurableSet {x | ‖PA q.1 x - q.2‖ ≤ T} :=
              measurableSet_le ((ag_pa4_fixed q.1).sub
                continuous_const).norm.measurable measurable_const
            change ρ i _ = ∫⁻ x, {x | ‖PA q.1 x - q.2‖ ≤ T}.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(ρ i)
            rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, one_mul]
          rw [heq]
          exact (measurable_const.indicator hS).lintegral_prod_right'
        exact ag_expect_meas hreg (measurable_const.mul (measurable_const.mul hm))
      rw [← ag_shear_lintegral a hm_disk]
      have hbox4 : MeasurableSet (box 4 2 b) := by
        have h : box 4 2 b = ⋂ r : Fin 2, ⋂ c : Fin 4, {A : Mat 4 2 | |A r c| ≤ b} := by
          ext A; simp [box]
        rw [h]
        exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun c =>
          measurableSet_le (show Continuous (fun A : Mat 4 2 => A r c) by fun_prop).measurable.abs
            measurable_const
      rw [← setLIntegral_eq_of_support_subset (s := box 4 2 b) (by
        intro A hA
        by_contra hnb
        simp only [Function.mem_support, ne_eq] at hA
        apply hA
        rw [hzero A hnb i, lintegral_zero_measure])]
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    -- Term 3: direct upper bound
    have hterm3 :
        (∫⁻ p, ∫⁻ d, ∫⁻ _y : E 2,
          ENNReal.ofReal (2 * C_tail * t ^ (2 : ℝ)) *
            ρ i {x | |agHeightCoord a x - p.1| ≤ l}
          ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b ∂agParam R b) ≤
        ENNReal.ofReal (12 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3) * ρ i univ := by
      calc (∫⁻ p, ∫⁻ d, ∫⁻ _y : E 2,
            ENNReal.ofReal (2 * C_tail * t ^ (2 : ℝ)) *
              ρ i {x | |agHeightCoord a x - p.1| ≤ l}
            ∂(ν i (agMatrix a p.2 d)) ∂agSlopes b ∂agParam R b)
          ≤ ∫⁻ _p, ∫⁻ _d, ENNReal.ofReal (2 * C_tail * t ^ (2 : ℝ)) * ρ i univ *
              ENNReal.ofReal M_test ∂agSlopes b ∂agParam R b := by
            refine lintegral_mono fun p => lintegral_mono fun d => ?_
            rw [lintegral_const]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _)) bot_le)
              (ag_individual_test ν htest i _) bot_le bot_le
        _ = ENNReal.ofReal (2 * C_tail * t ^ (2 : ℝ)) * ρ i univ * ENNReal.ofReal M_test *
              agSlopes b univ * agParam R b univ := by
            rw [lintegral_const, lintegral_const]
        _ = ENNReal.ofReal (12 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3) * ρ i univ := by
            letI := ag_slopes_finite b
            have hparam : agParam R b univ = ENNReal.ofReal (6 * R * V3) := by
              unfold agParam
              rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
                Measure.restrict_apply_univ, Real.volume_Icc,
                show 3 * R - -3 * R = 6 * R by ring,
                ← ENNReal.ofReal_toReal (ag_box_three_finite hb).ne,
                ← ENNReal.ofReal_mul (by positivity)]
            have hS2 : agSlopes b univ = ENNReal.ofReal S2 :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
            rw [hparam, hS2]
            have hrearr :
                ENNReal.ofReal (2 * C_tail * t ^ (2 : ℝ)) * ρ i univ * ENNReal.ofReal M_test *
                  ENNReal.ofReal S2 * ENNReal.ofReal (6 * R * V3) =
                (ENNReal.ofReal (2 * C_tail * t ^ (2 : ℝ)) * ENNReal.ofReal M_test *
                  ENNReal.ofReal S2 * ENNReal.ofReal (6 * R * V3)) * ρ i univ := by ring
            rw [hrearr, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    refine hstep1.trans (hstep2.trans ?_)
    have hcomb := add_le_add (add_le_add hterm1 hterm2) hterm3
    have hsum_tail :
        ENNReal.ofReal (6 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3) * ρ i univ +
        ENNReal.ofReal (12 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3) * ρ i univ =
        ENNReal.ofReal (18 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3) * ρ i univ := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2; ring
    calc _ ≤ _ := hcomb
      _ = _ := by
          rw [← hsum_tail]
          ac_rfl
  -- Sum hmain_i over i and divide by 2
  have hsum_all :
      ENNReal.ofReal (2 * l) * agAnnulus b t ρ ν ≤
        ENNReal.ofReal K_p * ENNReal.ofReal
          (∫ p, agP b t (agSrc ρ a t p) (agTst ν a b p) ∂agParam R b) +
        ENNReal.ofReal (4 * b * C1 * t ^ (1.00298 : ℝ)) * agDisk b T ρ ν +
        ENNReal.ofReal (18 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3 * M_src) := by
    have h1 : ENNReal.ofReal (2 * l) * agAnnulus b t ρ ν ≤
        (∑ i, ENNReal.ofReal K_p *
          (∫⁻ p, ENNReal.ofReal (
            (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p i) v
              ∂(agTst ν a b p i)) +
            (∫ v in agLight t (agTst ν a b p),
              |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
              ∂(agTst ν a b p i))) ∂agParam R b)) +
        (∑ i, ENNReal.ofReal (4 * b * C1 * t ^ (1.00298 : ℝ)) *
          (∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
            ENNReal.ofReal (T ^ (-(2 : ℝ))) *
              ρ i {x : Z 4 2 | ‖PA A x - y‖ ≤ T} ∂(ν i A) ∂volume)) +
        (∑ i, ENNReal.ofReal (18 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3) * ρ i univ) := by
      unfold agAnnulus
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hmain_i i
    refine h1.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hnn (p : ℝ × Mat 3 2) (i : ι) :
          0 ≤ (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p i) v
              ∂(agTst ν a b p i)) +
            (∫ v in agLight t (agTst ν a b p),
              |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
              ∂(agTst ν a b p i)) :=
        add_nonneg (integral_nonneg fun v => ag_density_nonneg ht _ v)
          (integral_nonneg fun _ => abs_nonneg _)
      have hsum_lint :
          (∑ i, ∫⁻ p, ENNReal.ofReal (
            (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p i) v
              ∂(agTst ν a b p i)) +
            (∫ v in agLight t (agTst ν a b p),
              |lowPass t (agSrc ρ a t p i) v - lowPass (2 * t) (agSrc ρ a t p i) v|
              ∂(agTst ν a b p i))) ∂agParam R b) ≤
          ENNReal.ofReal (∫ p, agP b t (agSrc ρ a t p) (agTst ν a b p) ∂agParam R b) := by
        haveI : IsFiniteMeasure (agParam R b) := by
          constructor
          unfold agParam
          rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
            Measure.restrict_apply_univ, Real.volume_Icc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ag_box_three_finite hb)
        have hgauss_m (j : ι) : Measurable (fun q : (ℝ × Mat 3 2) × E 2 =>
            agGaussian t (agTst ν a b q.1 j) q.2) := by
          have hreg_j := ag_tst_regular ν htest a b j
          have hreg_q : agRegular (fun q : (ℝ × Mat 3 2) × E 2 => agTst ν a b q.1 j)
              (ENNReal.ofReal M_test * agSlopes b univ) :=
            ag_regular_comp hreg_j measurable_fst
          let Fg : ((ℝ × Mat 3 2) × E 2) × E 2 → ℝ := fun r =>
            Real.exp (-‖r.1.2 - r.2‖ ^ 2 / (2 * (2 * t) ^ 2))
          have hFg : Measurable Fg := by unfold Fg; fun_prop
          have hgi (q : (ℝ × Mat 3 2) × E 2) :
              Integrable (fun w => Fg (q, w)) (agTst ν a b q.1 j) := by
            letI := ag_tst_finite ν htest a b q.1 j
            exact ag_gaussian_integrable t (agTst ν a b q.1 j) q.2
          exact measurable_const.mul
            (ag_real_expect_meas hreg_q hFg (fun _ => (Real.exp_pos _).le) hgi)
        have hlight_set : MeasurableSet
            {q : (ℝ × Mat 3 2) × E 2 | q.2 ∈ agLight t (agTst ν a b q.1)} := by
          have hroot_m : Measurable (fun q : (ℝ × Mat 3 2) × E 2 =>
              agRoot t (agTst ν a b q.1) q.2) :=
            Real.continuous_sqrt.measurable.comp
              (Finset.measurable_sum _ fun j _ => hgauss_m j)
          exact measurableSet_le hroot_m measurable_const
        have hgi_int (j : ι) : Integrable (fun p : ℝ × Mat 3 2 =>
            (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p j) v
              ∂(agTst ν a b p j)) +
            (∫ v in agLight t (agTst ν a b p),
              |lowPass t (agSrc ρ a t p j) v - lowPass (2 * t) (agSrc ρ a t p j) v|
              ∂(agTst ν a b p j))) (agParam R b) := by
          have hreg_j := ag_tst_regular ν htest a b j
          have hD_m : Measurable (fun q : (ℝ × Mat 3 2) × E 2 =>
              agDensity b t (agSrc ρ a t q.1 j) q.2) :=
            ag_density_src_meas (ρ j) a b t
          have hlp_m : Measurable (fun q : (ℝ × Mat 3 2) × E 2 =>
              |lowPass t (agSrc ρ a t q.1 j) q.2 -
                lowPass (2 * t) (agSrc ρ a t q.1 j) q.2|) := by
            have hker : Measurable (fun r : ((ℝ × Mat 3 2) × E 2) × Z 4 2 =>
                {x : Z 4 2 | |agHeightCoord a x - r.1.1.1| ≤ l}.indicator
                  (fun x => agAnnKernel t (PA r.1.1.2 (agDrop x) - r.1.2)) r.2) := by
              have hw : MeasurableSet {r : ((ℝ × Mat 3 2) × E 2) × Z 4 2 |
                  |agHeightCoord a r.2 - r.1.1.1| ≤ l} :=
                measurableSet_le (((ag_height_cont a).measurable.comp measurable_snd).sub
                  measurable_fst.fst.fst).abs measurable_const
              exact ((ag_annKernel_cont t ht).comp
                ((ag_pa_cont.comp (continuous_fst.fst.snd.prodMk
                  (ag_drop_cont.comp continuous_snd))).sub continuous_fst.snd)).measurable.indicator hw
            have heq : (fun q : (ℝ × Mat 3 2) × E 2 =>
                lowPass t (agSrc ρ a t q.1 j) q.2 - lowPass (2 * t) (agSrc ρ a t q.1 j) q.2) =
                fun q => ∫ x, {z : Z 4 2 | |agHeightCoord a z - q.1.1| ≤ l}.indicator
                  (fun z => agAnnKernel t (PA q.1.2 (agDrop z) - q.2)) x ∂(ρ j) := by
              funext q
              letI : IsFiniteMeasure (agSrc ρ a t q.1 j) := by unfold agSrc agSlice; infer_instance
              have hPA_B : Continuous (PA q.1.2) :=
                ag_pa_cont.comp (continuous_const.prodMk continuous_id)
              rw [ag_lowPass_sub_eq_annKernel ht _ q.2,
                integral_indicator (ag_window_meas a t q.1.1)]
              unfold agSrc agSlice
              have hm1 : AEStronglyMeasurable (fun w : E 2 => agAnnKernel t (w - q.2))
                  ((((ρ j).restrict {x | |agHeightCoord a x - q.1.1| ≤ l}).map agDrop).map (PA q.1.2)) :=
                ((ag_annKernel_cont t ht).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
              have hm2 : AEStronglyMeasurable (fun z : Z 3 2 => agAnnKernel t (PA q.1.2 z - q.2))
                  (((ρ j).restrict {x | |agHeightCoord a x - q.1.1| ≤ l}).map agDrop) :=
                ((ag_annKernel_cont t ht).comp (hPA_B.sub continuous_const)).aestronglyMeasurable
              exact (integral_map hPA_B.aemeasurable hm1).trans (integral_map ag_drop_cont.aemeasurable hm2)
            simp_rw [congrFun heq]
            exact ((hker.stronglyMeasurable.integral_prod_right (ν := ρ j)).measurable).abs
          have h1_m : Measurable (fun p : ℝ × Mat 3 2 =>
              ∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p j) v
                ∂(agTst ν a b p j)) := by
            have heq : (fun p : ℝ × Mat 3 2 =>
                ∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p j) v
                  ∂(agTst ν a b p j)) =
                fun p => ∫ v, ({q : (ℝ × Mat 3 2) × E 2 |
                  q.2 ∈ agLight t (agTst ν a b q.1)}ᶜ).indicator
                  (fun q => agDensity b t (agSrc ρ a t q.1 j) q.2) (p, v)
                  ∂(agTst ν a b p j) := by
              funext p
              letI : ∀ k, IsFiniteMeasure (agTst ν a b p k) :=
                fun k => ag_tst_finite ν htest a b p k
              rw [← integral_indicator (ag_light_meas t (agTst ν a b p)).compl]
              refine integral_congr_ae (ae_of_all _ fun v => ?_)
              by_cases hv : v ∈ agLight t (agTst ν a b p) <;> simp [hv]
            rw [heq]
            refine ag_real_expect_meas hreg_j (hD_m.indicator hlight_set.compl) (fun q => ?_) (fun p => ?_)
            · by_cases hq : q ∈ {q : (ℝ × Mat 3 2) × E 2 | q.2 ∈ agLight t (agTst ν a b q.1)}ᶜ
              · rw [Set.indicator_of_mem hq]; exact ag_density_nonneg ht _ _
              · rw [Set.indicator_of_notMem hq]
            · letI : ∀ k, IsFiniteMeasure (agTst ν a b p k) :=
                fun k => ag_tst_finite ν htest a b p k
              letI : IsFiniteMeasure (agSrc ρ a t p j) := by unfold agSrc agSlice; infer_instance
              have hm_v : Measurable (fun v => ({q : (ℝ × Mat 3 2) × E 2 |
                  q.2 ∈ agLight t (agTst ν a b q.1)}ᶜ).indicator
                  (fun q => agDensity b t (agSrc ρ a t q.1 j) q.2) (p, v)) :=
                (hD_m.indicator hlight_set.compl).comp (measurable_const.prodMk measurable_id)
              refine (integrable_const (t ^ (-(2 : ℝ)) * (ρ j univ).toReal)).mono'
                hm_v.aestronglyMeasurable (ae_of_all _ fun v => ?_)
              by_cases hv : (p, v) ∈ {q : (ℝ × Mat 3 2) × E 2 | q.2 ∈ agLight t (agTst ν a b q.1)}ᶜ
              · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_of_nonneg (ag_density_nonneg ht _ _)]
                unfold agDensity
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hPA_B : Continuous (PA p.2) := ag_pa_cont.comp (continuous_const.prodMk continuous_id)
                refine ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono (Set.subset_univ _)).trans ?_)
                unfold agSrc
                rw [Measure.map_apply hPA_B.measurable MeasurableSet.univ, Set.preimage_univ,
                  ag_slice_univ]
                exact measure_mono (Set.subset_univ _)
              · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
          have h2_m : Measurable (fun p : ℝ × Mat 3 2 =>
              ∫ v in agLight t (agTst ν a b p),
                |lowPass t (agSrc ρ a t p j) v - lowPass (2 * t) (agSrc ρ a t p j) v|
                ∂(agTst ν a b p j)) := by
            have heq : (fun p : ℝ × Mat 3 2 =>
                ∫ v in agLight t (agTst ν a b p),
                  |lowPass t (agSrc ρ a t p j) v - lowPass (2 * t) (agSrc ρ a t p j) v|
                  ∂(agTst ν a b p j)) =
                fun p => ∫ v, ({q : (ℝ × Mat 3 2) × E 2 |
                  q.2 ∈ agLight t (agTst ν a b q.1)}).indicator
                  (fun q => |lowPass t (agSrc ρ a t q.1 j) q.2 -
                    lowPass (2 * t) (agSrc ρ a t q.1 j) q.2|) (p, v)
                  ∂(agTst ν a b p j) := by
              funext p
              letI : ∀ k, IsFiniteMeasure (agTst ν a b p k) :=
                fun k => ag_tst_finite ν htest a b p k
              rw [← integral_indicator (ag_light_meas t (agTst ν a b p))]
              refine integral_congr_ae (ae_of_all _ fun v => ?_)
              by_cases hv : v ∈ agLight t (agTst ν a b p) <;> simp [hv]
            rw [heq]
            refine ag_real_expect_meas hreg_j (hlp_m.indicator hlight_set) (fun q => ?_) (fun p => ?_)
            · by_cases hq : q ∈ {q : (ℝ × Mat 3 2) × E 2 | q.2 ∈ agLight t (agTst ν a b q.1)}
              · rw [Set.indicator_of_mem hq]; exact abs_nonneg _
              · rw [Set.indicator_of_notMem hq]
            · letI : ∀ k, IsFiniteMeasure (agTst ν a b p k) :=
                fun k => ag_tst_finite ν htest a b p k
              letI : IsFiniteMeasure (agSrc ρ a t p j) := by unfold agSrc agSlice; infer_instance
              have hm_v : Measurable (fun v => ({q : (ℝ × Mat 3 2) × E 2 |
                  q.2 ∈ agLight t (agTst ν a b q.1)}).indicator
                  (fun q => |lowPass t (agSrc ρ a t q.1 j) q.2 -
                    lowPass (2 * t) (agSrc ρ a t q.1 j) q.2|) (p, v)) :=
                (hlp_m.indicator hlight_set).comp (measurable_const.prodMk measurable_id)
              refine (integrable_const (C0 * t ^ (-(2 : ℝ)) * (ρ j univ).toReal)).mono'
                hm_v.aestronglyMeasurable (ae_of_all _ fun v => ?_)
              by_cases hv : (p, v) ∈ {q : (ℝ × Mat 3 2) × E 2 | q.2 ∈ agLight t (agTst ν a b q.1)}
              · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_abs,
                  ag_lowPass_sub_eq_annKernel ht _ v]
                calc |∫ w, agAnnKernel t (w - v) ∂agSrc ρ a t p j|
                    ≤ ∫ w, |agAnnKernel t (w - v)| ∂agSrc ρ a t p j := abs_integral_le_integral_abs
                  _ ≤ ∫ _w, C0 * t ^ (-(2 : ℝ)) ∂agSrc ρ a t p j := by
                      refine integral_mono ?_ (integrable_const _) (fun w => hK0 t ht _)
                      exact (integrable_const (C0 * t ^ (-(2 : ℝ)))).mono'
                        ((ag_annKernel_cont t ht).comp (continuous_id.sub continuous_const)).abs.aestronglyMeasurable
                        (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_abs]; exact hK0 t ht _)
                  _ = C0 * t ^ (-(2 : ℝ)) * (agSrc ρ a t p j univ).toReal := by
                      rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
                  _ ≤ C0 * t ^ (-(2 : ℝ)) * (ρ j univ).toReal := by
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      have hPA_B : Continuous (PA p.2) := ag_pa_cont.comp (continuous_const.prodMk continuous_id)
                      unfold agSrc
                      rw [Measure.map_apply hPA_B.measurable MeasurableSet.univ, Set.preimage_univ,
                        ag_slice_univ]
                      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
              · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
          refine (integrable_const ((1 + C0) * t ^ (-(2 : ℝ)) * (ρ j univ).toReal * (M_test * S2))).mono'
            (h1_m.add h2_m).aestronglyMeasurable (ae_of_all _ fun p => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hnn p j)]
          letI : ∀ k, IsFiniteMeasure (agTst ν a b p k) := fun k => ag_tst_finite ν htest a b p k
          letI : IsFiniteMeasure (agSrc ρ a t p j) := by unfold agSrc agSlice; infer_instance
          have hm_tst : (agTst ν a b p j univ).toReal ≤ M_test * S2 := by
            letI := ag_slopes_finite b
            have h1 := hreg_j.2.1 p
            have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMt.le] at h2
            exact h2
          have h1_le : (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p j) v
              ∂(agTst ν a b p j)) ≤ t ^ (-(2 : ℝ)) * (ρ j univ).toReal * (M_test * S2) := by
            calc _ ≤ ∫ _v in (agLight t (agTst ν a b p))ᶜ, t ^ (-(2 : ℝ)) * (ρ j univ).toReal
                    ∂(agTst ν a b p j) := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun v => ag_density_nonneg ht _ v)
                    (integrable_const _) (ae_of_all _ fun v => ?_)
                  unfold agDensity
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  have hPA_B : Continuous (PA p.2) := ag_pa_cont.comp (continuous_const.prodMk continuous_id)
                  refine ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono (Set.subset_univ _)).trans ?_)
                  unfold agSrc
                  rw [Measure.map_apply hPA_B.measurable MeasurableSet.univ, Set.preimage_univ, ag_slice_univ]
                  exact measure_mono (Set.subset_univ _)
              _ = (agTst ν a b p j (agLight t (agTst ν a b p))ᶜ).toReal *
                    (t ^ (-(2 : ℝ)) * (ρ j univ).toReal) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
              _ ≤ (M_test * S2) * (t ^ (-(2 : ℝ)) * (ρ j univ).toReal) :=
                  mul_le_mul_of_nonneg_right
                    ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))).trans hm_tst)
                    (by positivity)
              _ = _ := by ring
          have h2_le : (∫ v in agLight t (agTst ν a b p),
              |lowPass t (agSrc ρ a t p j) v - lowPass (2 * t) (agSrc ρ a t p j) v|
              ∂(agTst ν a b p j)) ≤ C0 * t ^ (-(2 : ℝ)) * (ρ j univ).toReal * (M_test * S2) := by
            calc _ ≤ ∫ _v in agLight t (agTst ν a b p), C0 * t ^ (-(2 : ℝ)) * (ρ j univ).toReal
                    ∂(agTst ν a b p j) := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                    (integrable_const _) (ae_of_all _ fun v => ?_)
                  dsimp only
                  rw [ag_lowPass_sub_eq_annKernel ht _ v]
                  calc |∫ w, agAnnKernel t (w - v) ∂agSrc ρ a t p j|
                      ≤ ∫ w, |agAnnKernel t (w - v)| ∂agSrc ρ a t p j := abs_integral_le_integral_abs
                    _ ≤ ∫ _w, C0 * t ^ (-(2 : ℝ)) ∂agSrc ρ a t p j := by
                        refine integral_mono ?_ (integrable_const _) (fun w => hK0 t ht _)
                        exact (integrable_const (C0 * t ^ (-(2 : ℝ)))).mono'
                          ((ag_annKernel_cont t ht).comp (continuous_id.sub continuous_const)).abs.aestronglyMeasurable
                          (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_abs]; exact hK0 t ht _)
                    _ = C0 * t ^ (-(2 : ℝ)) * (agSrc ρ a t p j univ).toReal := by
                        rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
                    _ ≤ C0 * t ^ (-(2 : ℝ)) * (ρ j univ).toReal := by
                        apply mul_le_mul_of_nonneg_left _ (by positivity)
                        have hPA_B : Continuous (PA p.2) := ag_pa_cont.comp (continuous_const.prodMk continuous_id)
                        unfold agSrc
                        rw [Measure.map_apply hPA_B.measurable MeasurableSet.univ, Set.preimage_univ, ag_slice_univ]
                        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
              _ = (agTst ν a b p j (agLight t (agTst ν a b p))).toReal *
                    (C0 * t ^ (-(2 : ℝ)) * (ρ j univ).toReal) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
              _ ≤ (M_test * S2) * (C0 * t ^ (-(2 : ℝ)) * (ρ j univ).toReal) :=
                  mul_le_mul_of_nonneg_right
                    ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))).trans hm_tst)
                    (by positivity)
              _ = _ := by ring
          linarith
        have hrew (j : ι) :
            (∫⁻ p, ENNReal.ofReal (
              (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p j) v
                ∂(agTst ν a b p j)) +
              (∫ v in agLight t (agTst ν a b p),
                |lowPass t (agSrc ρ a t p j) v - lowPass (2 * t) (agSrc ρ a t p j) v|
                ∂(agTst ν a b p j))) ∂agParam R b) =
            ENNReal.ofReal (∫ p, (
              (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p j) v
                ∂(agTst ν a b p j)) +
              (∫ v in agLight t (agTst ν a b p),
                |lowPass t (agSrc ρ a t p j) v - lowPass (2 * t) (agSrc ρ a t p j) v|
                ∂(agTst ν a b p j))) ∂agParam R b) :=
          (ofReal_integral_eq_lintegral_ofReal (hgi_int j) (ae_of_all _ fun p => hnn p j)).symm
        simp_rw [hrew]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg fun p => hnn p j)]
        let gfn : ι → (ℝ × Mat 3 2) → ℝ := fun j p =>
          (∫ v in (agLight t (agTst ν a b p))ᶜ, agDensity b t (agSrc ρ a t p j) v
            ∂(agTst ν a b p j)) +
          (∫ v in agLight t (agTst ν a b p),
            |lowPass t (agSrc ρ a t p j) v - lowPass (2 * t) (agSrc ρ a t p j) v|
            ∂(agTst ν a b p j))
        have hsum_eq : ∀ s : Finset ι,
            (∑ j ∈ s, ∫ p, gfn j p ∂agParam R b) =
              ∫ p, (∑ j ∈ s, gfn j p) ∂agParam R b := by
          classical
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            rw [Finset.sum_insert hj, ih]
            have hs_int : Integrable (fun p => ∑ k ∈ s, gfn k p) (agParam R b) := by
              clear ih hj
              induction s using Finset.induction_on with
              | empty => simp
              | @insert k s' hk ih' =>
                have h1 : (fun p => ∑ m ∈ insert k s', gfn m p) =
                    fun p => gfn k p + ∑ m ∈ s', gfn m p :=
                  funext fun p => Finset.sum_insert hk
                rw [h1]
                exact (hgi_int k).add ih'
            rw [← integral_add (hgi_int j) hs_int]
            refine integral_congr_ae (ae_of_all _ fun p => ?_)
            change gfn j p + ∑ k ∈ s, gfn k p = ∑ k ∈ insert j s, gfn k p
            exact (Finset.sum_insert (f := fun k => gfn k p) hj).symm
        exact le_of_eq (congrArg ENNReal.ofReal (hsum_eq Finset.univ))
      exact hsum_lint
    · rw [← Finset.mul_sum]; rfl
    · rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hrho_sum bot_le).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
  -- Divide by 2 via multiplying by ofReal (1 / 2)!
  have hhalf_cancel : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (2 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hfinal :
      ENNReal.ofReal l * agAnnulus b t ρ ν ≤
        ENNReal.ofReal (K_p / 2) * ENNReal.ofReal
          (∫ p, agP b t (agSrc ρ a t p) (agTst ν a b p) ∂agParam R b) +
        ENNReal.ofReal (2 * b * C1 * t ^ (1.00298 : ℝ)) * agDisk b T ρ ν +
        ENNReal.ofReal (9 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3 * M_src) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_all (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2 : ℝ))
    rw [ENNReal.ofReal_mul zero_le_two, mul_assoc, ← mul_assoc (ENNReal.ofReal (1 / 2 : ℝ)),
      hhalf_cancel, one_mul] at hmul
    refine hmul.trans (le_of_eq ?_)
    have he1 : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal K_p = ENNReal.ofReal (K_p / 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have he2 : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (4 * b * C1 * t ^ (1.00298 : ℝ)) =
        ENNReal.ofReal (2 * b * C1 * t ^ (1.00298 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have he3 : ENNReal.ofReal (1 / 2 : ℝ) *
        ENNReal.ofReal (18 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3 * M_src) =
        ENNReal.ofReal (9 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3 * M_src) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, he1, he2, he3]
  refine hfinal.trans ?_
  rw [mul_add, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul hK.le,
    ← ENNReal.ofReal_mul hK.le]
  have hKl0 : 0 ≤ K_large := by unfold K_large; positivity
  have hKt0 : 0 ≤ K_tail := by unfold K_tail; positivity
  have hKd0 : 0 ≤ K_disk := by unfold K_disk; positivity
  have hKp0 : 0 ≤ K_p := by unfold K_p; positivity
  have hK1_le : K_p / 2 ≤ K := by unfold K; linarith
  have hK2_le : 2 * b * C1 ≤ K := by unfold K K_disk; linarith
  have hK3_le : 9 * R * C_tail * M_test * S2 * V3 * M_src ≤ K := by
    have h9 : 9 * R * C_tail * M_test * S2 * V3 * M_src ≤ K_tail := by
      unfold K_tail
      nlinarith [show (0 : ℝ) ≤ R * C_tail * M_src by positivity,
        show (0 : ℝ) ≤ M_test * S2 * V3 by positivity]
    unfold K; linarith
  calc ENNReal.ofReal (K_p / 2) * ENNReal.ofReal (∫ p, agP b t (agSrc ρ a t p) (agTst ν a b p) ∂agParam R b) +
        ENNReal.ofReal (2 * b * C1 * t ^ (1.00298 : ℝ)) * agDisk b T ρ ν +
        ENNReal.ofReal (9 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3 * M_src)
      = ENNReal.ofReal (9 * R * C_tail * M_test * S2 * V3 * M_src * t ^ (2 : ℝ)) +
        ENNReal.ofReal (2 * b * C1 * t ^ (1.00298 : ℝ)) * agDisk b T ρ ν +
        ENNReal.ofReal (K_p / 2) * ENNReal.ofReal (∫ p, agP b t (agSrc ρ a t p) (agTst ν a b p) ∂agParam R b) := by
        have : 9 * R * C_tail * t ^ (2 : ℝ) * M_test * S2 * V3 * M_src =
            9 * R * C_tail * M_test * S2 * V3 * M_src * t ^ (2 : ℝ) := by ring
        rw [this]; ac_rfl
    _ ≤ ENNReal.ofReal (K * t ^ (2 : ℝ)) +
        ENNReal.ofReal (K * t ^ (1.00298 : ℝ)) * agDisk b T ρ ν +
        ENNReal.ofReal (K * ∫ p, agP b t (agSrc ρ a t p) (agTst ν a b p) ∂agParam R b) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK3_le (by positivity))
        · exact mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK2_le (by positivity))) bot_le
        · rw [ENNReal.ofReal_mul hK.le]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hK1_le) bot_le
    _ = _ := by
        rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul hK.le]


private lemma ag_finish {t K C B : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hK : 0 < K) (hC : 0 < C) (hB : 0 ≤ B)
    {X Y : ℝ≥0∞} {P : ℝ}
    (hsplit : ENNReal.ofReal (t ^ (1.0015 : ℝ)) * X ≤
      ENNReal.ofReal K * (ENNReal.ofReal (t ^ (2 : ℝ)) +
        ENNReal.ofReal (t ^ (1.00298 : ℝ)) * Y + ENNReal.ofReal P))
    (hY : Y ≤ ENNReal.ofReal (C * t ^ (-(0.00108 : ℝ))))
    (hP : P ≤ B * t ^ (1.0018 : ℝ)) :
    X ≤ ENNReal.ofReal (K * (1 + C + B) * t ^ (0.0003 : ℝ)) := by
  have h1 : t ^ (2 : ℝ) ≤ t ^ (1.0018 : ℝ) :=
    ag_pow_le ht ht1 (by norm_num)
  have h2 :
      ENNReal.ofReal (t ^ (1.00298 : ℝ)) * Y ≤
        ENNReal.ofReal (C * t ^ (1.0018 : ℝ)) := by
    calc
      _ ≤ ENNReal.ofReal (t ^ (1.00298 : ℝ)) *
          ENNReal.ofReal (C * t ^ (-(0.00108 : ℝ))) :=
        mul_le_mul_of_nonneg_left hY bot_le
      _ = ENNReal.ofReal
          (t ^ (1.00298 : ℝ) * (C * t ^ (-(0.00108 : ℝ)))) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ (1.00298 : ℝ))]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (ag_weighted_power ht ht1 hC.le (by norm_num))
  have htotal :
      ENNReal.ofReal (t ^ (1.0015 : ℝ)) * X ≤
        ENNReal.ofReal (K * (1 + C + B) * t ^ (1.0018 : ℝ)) := by
    refine hsplit.trans ?_
    calc
      _ ≤ ENNReal.ofReal K *
          (ENNReal.ofReal (t ^ (1.0018 : ℝ)) +
            ENNReal.ofReal (C * t ^ (1.0018 : ℝ)) +
            ENNReal.ofReal (B * t ^ (1.0018 : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (ENNReal.ofReal_le_ofReal h1) h2) (ENNReal.ofReal_le_ofReal hP)) bot_le
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ t ^ (1.0018 : ℝ))
          (by positivity : 0 ≤ C * t ^ (1.0018 : ℝ))]
        rw [← ENNReal.ofReal_add (by positivity :
          0 ≤ t ^ (1.0018 : ℝ) + C * t ^ (1.0018 : ℝ))
          (by positivity : 0 ≤ B * t ^ (1.0018 : ℝ))]
        rw [← ENNReal.ofReal_mul hK.le]
        congr 1
        ring
  calc
    X = ENNReal.ofReal (t ^ (-(1.0015 : ℝ))) *
        (ENNReal.ofReal (t ^ (1.0015 : ℝ)) * X) := by
      rw [← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ (-(1.0015 : ℝ))),
        ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (t ^ (-(1.0015 : ℝ))) *
        ENNReal.ofReal (K * (1 + C + B) * t ^ (1.0018 : ℝ)) :=
      mul_le_mul_of_nonneg_left htotal bot_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ (-(1.0015 : ℝ)))]
      congr 1
      calc
        _ = K * (1 + C + B) *
            (t ^ (-(1.0015 : ℝ)) * t ^ (1.0018 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add ht,
            show -(1.0015 : ℝ) + 1.0018 = 0.0003 by norm_num]

/-- **Lemma `kakang:annulus` (Part V §15).**
For fixed support radius `R ≥ 1`, chart bound `b > 0`, uniform mass/ball bounds `M_src, C_ball, M_test`,
and `3.498 ≤ s < 3.5`, given `KakeyaMaximal3D` (`[kakeya, Theorem 1.1]`), there exists `C > 0`
such that for any finite decomposition `ρ = ∑ i, ρ_i` of mass `≤ M_src` supported in `closedBall 0 R`
with `HasBallBound (∑ i, ρ_i) s C_ball`, any measurable test kernels `ν_i` on `box 4 2 b` with
`∑ i, ν_i A univ ≤ M_test`, and any dyadic `t = 2⁻ʲ` (`j ≥ 1`):
`∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y, ofReal |annularField t (ρ_i) A y| ∂(ν_i A) ∂volume ≤ ofReal (C * t^0.0003)`. -/
theorem lemma_kakang_annulus (hKM : KakeyaMaximal3D)
    {R b M_src C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hMs : 0 < M_src) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι]
        (ρi : ι → Measure (Z 4 2))
        (νi : ι → Kernel (Mat 4 2) (E 2))
        [∀ i, IsFiniteMeasure (ρi i)]
        [∀ i, IsSFiniteKernel (νi i)],
        (∀ i, ρi i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        (Measure.sum ρi) univ ≤ ENNReal.ofReal M_src →
        HasBallBound (Measure.sum ρi) s C_ball →
        (∀ A, A ∉ box 4 2 b → ∀ i, νi i A = 0) →
        (∀ A, (∑ i, νi i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ j : ℕ, 1 ≤ j →
          let t : ℝ := (2 : ℝ)⁻¹ ^ j
          ∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
              ENNReal.ofReal |annularField t (ρi i) A y| ∂(νi i A) ∂volume ≤
            ENNReal.ofReal (C * t ^ (0.0003 : ℝ)) := by
  obtain ⟨L, hL, hlow⟩ := ag_low_bound
  obtain ⟨C, hC, hdisk⟩ := ag_disk_bound hR hb hMs hCb hMt hs_lo hs_hi
  obtain ⟨H, hH, hheight⟩ := ag_height_estimate hR hb hMs hCb hMt hs_lo hs_hi
  obtain ⟨D, δ, hD, hδ, hdual⟩ := ag_dual_estimate hKM hR hb hMt
  obtain ⟨S, hS, hsource⟩ := ag_source_estimate hR hb hMs hCb hs_lo hs_hi
  obtain ⟨K, hK, hsplit⟩ := ag_spatial_split hR hb hMs hMt
  obtain ⟨W, hW, hweak⟩ := ag_large_scales hR hb hMs hCb hMt hs_lo hs_hi hδ
  let B := H + D + L * (S + D)
  have hB : 0 ≤ B := by unfold B; positivity
  let U := K * (1 + C + B)
  have hU : 0 < U := by unfold U; positivity
  refine ⟨U + W, by positivity, ?_⟩
  intro ι _ ρ ν _ _ hsupp hmass hball hzero htest j _hj
  let t : ℝ := (2 : ℝ)⁻¹ ^ j
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := by
    unfold t
    exact pow_le_one₀ (by norm_num) (by norm_num)
  change agAnnulus b t ρ ν ≤ ENNReal.ofReal ((U + W) * t ^ (0.0003 : ℝ))
  by_cases hsmall : t ≤ δ
  · obtain ⟨a, ha, hHi, hHint, hHbound⟩ :=
      hheight ρ ν hsupp hmass hball hzero htest t ht ht1
    obtain ⟨hfinite, hV, hDi, hDint, hDbound⟩ :=
      hdual ν hzero htest t ht ht1 hsmall a ha
    obtain ⟨hSint, hSbound⟩ := hsource ρ hsupp hmass hball t ht ht1 a ha
    let α := agSrc ρ a t
    let ζ := agTst ν a b
    have hpoint (p : ℝ × Mat 3 2) :
        agP b t (α p) (ζ p) ≤
          (t ^ (-(0.507 : ℝ)) * agH b t (α p) (ζ p) +
            t ^ (1.002 : ℝ) * agD t (ζ p)) +
          L * (t ^ (-(1.497 : ℝ)) * agS t (α p) +
            t ^ (1.002 : ℝ) * agD t (ζ p)) := by
      letI : ∀ i, IsFiniteMeasure (ζ p i) := hfinite p
      letI : ∀ i, IsFiniteMeasure (α p i) := by
        intro i
        unfold α agSrc agSlice
        infer_instance
      exact ag_pointwise ht hL hlow (α p) (ζ p) (hV p) (hHi p) (hDi p)
    have hP :
        (∫ p, agP b t (α p) (ζ p) ∂agParam R b) ≤
          B * t ^ (1.0018 : ℝ) :=
      ag_integrate (agParam R b) ht ht1 hL hH.le hD.le hS.le
        (fun p => agP b t (α p) (ζ p))
        (fun p => agH b t (α p) (ζ p))
        (fun p => agD t (ζ p))
        (fun p => agS t (α p))
        (fun p => ag_p_nonneg ht (α p) (ζ p))
        hpoint hHint hDint hSint hHbound hDbound hSbound
    have hsmallbound : agAnnulus b t ρ ν ≤ ENNReal.ofReal (U * t ^ (0.0003 : ℝ)) :=
      ag_finish ht ht1 hK hC hB
        (hsplit ρ ν hsupp hmass hzero htest t ht ht1 a ha)
        (hdisk ρ ν hsupp hmass hball hzero htest t ht ht1) hP
    exact hsmallbound.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hW.le) (by positivity)))
  · have hlarge := hweak ρ ν hsupp hmass hball hzero htest t ht ht1
      (le_of_not_ge hsmall)
    exact hlarge.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU.le) (by positivity)))

end CodimTwo.Kakeya
