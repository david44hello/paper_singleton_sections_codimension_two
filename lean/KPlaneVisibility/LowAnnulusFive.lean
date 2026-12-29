-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LowAnnulus
public import KPlaneVisibility.LATrFive

/-!
# The annular estimate for three-planes in five dimensions

Section 9.2 with dense threshold `0.52`, transverse cutoff `0.089` and angular exponent `0.034`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

theorem laf_term {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {del e p C : ℝ} (hC : 0 ≤ C) (h : p ≤ e - del) :
    ENNReal.ofReal (r ^ (-del)) * ENNReal.ofReal (C * r ^ e) ≤ ENNReal.ofReal (C * r ^ p) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc r ^ (-del) * (C * r ^ e) = C * (r ^ (-del) * r ^ e) := by ring
    _ = C * r ^ (e - del) := by rw [← Real.rpow_add hr]; ring_nf
    _ ≤ C * r ^ p := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hr1 h) hC

/-- The four parts together, for the parameters `a = 0.52`, `lam = 0.089`, `del = 0.034`. -/
theorem laf_total {M : ℕ} (hM : 5 ≤ M) {C R : ℝ} :
    ∃ C' : ℝ, ∀ (W : ℝ), 1 ≤ W → ∀ (N : ℕ) (ρ : Fin N → Measure (Z 3 (1 + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat 3 (1 + 1)) (Z 3 (1 + 1))) (r : ℝ), 0 < r → r ≤ 1 →
      LAScale (3.492 : ℝ) (0.492 : ℝ) 5 W C R r ρ σ → Frost (∑ i, ρ i) (3.492 : ℝ) (C * W) →
        ∑ i, ∫⁻ p, ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) ≤ ENNReal.ofReal (C' * √W * r ^ (0.0006 : ℝ)) := by
  obtain ⟨C1, p1, hC1⟩ := la_low_scale (k := 3) (j := 1) (M := M) (d := 3.492) (h := 0.492) (D := 5)
    (C := C) (R := R) (lam := 0.089) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨C2, p2, hC2⟩ := la_tr_five (M := M) hM (C := C) (R := R) (lam := 0.089) 0.52 (by norm_num)
    (by norm_num)
  obtain ⟨C3, p3, hC3⟩ := la_few_scale (k := 3) (j := 1) (M := M) (d := 3.492) (h := 0.492) (D := 5)
    (C := C) (R := R) (del := 0.034) (by norm_num) (by norm_num) (by omega) 0.52 (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨C1 + C2 + (C3 + C3), fun W hW N ρ σ r hr hr1 hD hF ↦ ?_⟩
  have hs : 0 ≤ √W := Real.sqrt_nonneg W
  have hq : 0 ≤ r ^ (0.0006 : ℝ) := Real.rpow_nonneg hr.le _
  have hsplit : ∀ i, ∫⁻ p, ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
      ∂(Measure.compProd volume (σ i)) ≤
      ENNReal.ofReal (r ^ (-(0.034 : ℝ))) *
        (∫⁻ p, ∫⁻ Q, ‖Fwt ((ρ i).map (PA p.1)) (glow M 0.089 r Q) (PA p.1 p.2)‖ₑ ∂haarO (1 + 1)
            ∂(Measure.compProd volume (σ i)) +
          ∫⁻ p, ∫⁻ Q in denseQ (σ i) 0.52 r p,
            ‖Fwt ((ρ i).map (PA p.1)) (gtr M 0.089 r Q) (PA p.1 p.2)‖ₑ ∂haarO (1 + 1)
            ∂(Measure.compProd volume (σ i))) +
        ∫⁻ p in (manyD (σ i) 0.52 r 0.034)ᶜ,
          ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ ∂(Measure.compProd volume (σ i)) := by
    intro i
    haveI := hD.fin i
    haveI := la_finKer' hD.mass i
    have hu := lintegral_union_le (μ := Measure.compProd volume (σ i))
      (fun p ↦ ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ)
      (manyD (σ i) 0.52 r 0.034) (manyD (σ i) 0.52 r 0.034)ᶜ
    rw [Set.union_compl_self, Measure.restrict_univ] at hu
    exact hu.trans (add_le_add (la_many M _ _ _ hr (ρ i) (σ i)) le_rfl)
  refine (Finset.sum_le_sum fun i _ ↦ hsplit i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  have b1 := hC1 W hW N ρ σ r hr hr1 hD
  have b2 := hC2 W hW N ρ σ r hr hr1 hD hF
  have b3 := hC3 W hW N ρ σ r hr hr1 hD
  have c1 := laf_term hr hr1 (del := 0.034) (p := 0.0006)
    (e := (3.492 + 0.492 - 2 * (((1 : ℕ) : ℝ) + 1) + 0.089) / 2) (mul_nonneg p1 hs) (by norm_num)
  have c2 := laf_term hr hr1 (del := 0.034) (p := 0.0006)
    (e := (0.984 - 3 * 0.089 - 0.52) / 2) (mul_nonneg p2 hs) (by norm_num)
  have c3 : ENNReal.ofReal (C3 * √W * r ^ ((3.492 + 0.52 - 2 * (((1 : ℕ) : ℝ) + 1)) / 2)) ≤
      ENNReal.ofReal (C3 * √W * r ^ (0.0006 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)) (mul_nonneg p3 hs))
  have c4 : ENNReal.ofReal (C3 * √W * r ^ ((3.492 + 0.492 - 2 * (((1 : ℕ) : ℝ) + 1) +
      0.034 * (1 - 0.492 / ((1 : ℕ) : ℝ))) / 2)) ≤ ENNReal.ofReal (C3 * √W * r ^ (0.0006 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)) (mul_nonneg p3 hs))
  refine (add_le_add (mul_le_mul le_rfl (add_le_add b1 b2) (by simp) (by simp))
    (b3.trans (add_le_add c3 c4))).trans ?_
  rw [mul_add]
  refine (add_le_add (add_le_add c1 c2) le_rfl).trans (le_of_eq ?_)
  have n1 := mul_nonneg (mul_nonneg p1 hs) hq
  have n2 := mul_nonneg (mul_nonneg p2 hs) hq
  have n3 := mul_nonneg (mul_nonneg p3 hs) hq
  rw [← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add n3 n3,
    ← ENNReal.ofReal_add (add_nonneg n1 n2) (add_nonneg n3 n3)]
  congr 1
  ring

/-- (9.1): the annular estimate for a source of large mass `W` with ball exponent `3.492` at the
scale of the annulus. -/
theorem low_annulus_five {M : ℕ} (hM : 6 ≤ M) {C R : ℝ} :
    ∃ C' : ℝ, ∀ (W : ℝ), 1 ≤ W → ∀ (N : ℕ) (ρ : Fin N → Measure (Z 3 2))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i₀ : ℕ),
      (∀ i, IsFiniteMeasure (ρ i)) → Frost (∑ i, ρ i) (3.492 : ℝ) (C * W) →
      (∑ i, ρ i) univ ≤ ENNReal.ofReal (C * W) →
      (∀ x : Z 3 2, ∀ L : ℝ, 1 ≤ L → (∑ i, ρ i) (Metric.closedBall x (L * (2 : ℝ)⁻¹ ^ i₀)) ≤
        ENNReal.ofReal (C * L ^ (5 : ℝ) * ((2 : ℝ)⁻¹ ^ i₀) ^ (3.492 : ℝ))) →
      (∀ i, ρ i (Metric.closedBall 0 R)ᶜ = 0) → (∀ A, ∑ i, σ i A univ ≤ 1) →
      (∀ i A, σ i A (Metric.closedBall 0 R)ᶜ = 0) → (∀ i A, A ∉ box 3 2 1 → σ i A = 0) →
      (∀ A, Frost ((∑ i, σ i A).map (PA A)) (0.492 : ℝ) C) →
        ∑ i, ∫⁻ A, ENNReal.ofReal |dop M (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) ((ρ i).map (PA A))
          ((σ i A).map (PA A))) i₀| ≤
            ENNReal.ofReal (C' * √W * (2 : ℝ) ^ (-(i₀ : ℝ) * 0.0006)) := by
  obtain ⟨Ct, hCt⟩ := laf_total (M := M) (by omega) (C := C) (R := R)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ‖(((2 * Real.pi) ^ (-((1 + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact norm_nonneg _
  refine ⟨K * Ct, fun W hW N ρ σ i₀ a1 a2 a3 a4 a5 a6 a7 a8 a9 ↦ ?_⟩
  have hD : LAScale (k := 3) (j := 1) (3.492 : ℝ) (0.492 : ℝ) 5 W C R ((2 : ℝ)⁻¹ ^ i₀) ρ σ :=
    ⟨a1, a4, a3, a5, a6, a7, a8, a9⟩
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i₀ := by positivity
  have hr1 : (2 : ℝ)⁻¹ ^ i₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have er : ((2 : ℝ)⁻¹ ^ i₀) ^ (0.0006 : ℝ) = (2 : ℝ) ^ (-(i₀ : ℝ) * 0.0006) := by
    have e2 : (2 : ℝ)⁻¹ ^ i₀ = (2 : ℝ) ^ (-(i₀ : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    rw [e2, ← Real.rpow_mul (by norm_num)]
  have hi : ∀ i, ∫⁻ A, ENNReal.ofReal |dop M (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) ((ρ i).map (PA A))
      ((σ i A).map (PA A))) i₀| ≤ ENNReal.ofReal K *
        ∫⁻ p, ‖Fwt ((ρ i).map (PA p.1)) (gfull M ((2 : ℝ)⁻¹ ^ i₀)) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) := by
    intro i
    haveI := hD.fin i
    haveI := la_finKer' hD.mass i
    have hm : Measurable fun p : Mat 3 (1 + 1) × Z 3 (1 + 1) ↦
        ‖Fwt ((ρ i).map (PA p.1)) (gfull M ((2 : ℝ)⁻¹ ^ i₀)) (PA p.1 p.2)‖ₑ :=
      la_meas_F (ρ i) (g := fun q : (Mat 3 (1 + 1) × Z 3 (1 + 1)) × E (1 + 1) ↦
        gfull M ((2 : ℝ)⁻¹ ^ i₀) q.2) continuous_fst continuous_snd
        ((la_cont_gfull M _).comp continuous_snd)
    rw [Measure.lintegral_compProd hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun A ↦ ?_
    rw [hK]
    exact la_point (k := 3) (j := 1) M (ρ i) (σ i A) A i₀
  calc _ ≤ ∑ i, ENNReal.ofReal K *
        ∫⁻ p, ‖Fwt ((ρ i).map (PA p.1)) (gfull M ((2 : ℝ)⁻¹ ^ i₀)) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) := Finset.sum_le_sum fun i _ ↦ hi i
    _ = ENNReal.ofReal K * ∑ i,
        ∫⁻ p, ‖Fwt ((ρ i).map (PA p.1)) (gfull M ((2 : ℝ)⁻¹ ^ i₀)) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) := by rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (Ct * √W * ((2 : ℝ)⁻¹ ^ i₀) ^ (0.0006 : ℝ)) :=
        mul_le_mul le_rfl (hCt W hW N ρ σ _ hr hr1 hD a2) (by simp) (by simp)
    _ = _ := by rw [← ENNReal.ofReal_mul hK0, er]; congr 1; ring

end KPlane
