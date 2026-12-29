-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LineDefs

/-!
# Angular sampling

The slope transform of a function of matrices gains `(k-1)/2` derivatives on average over the directions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-- The integral of a function of matrices over the matrices that map `(1, w)` to `v`. -/
noncomputable def slopeInt (f : Mat (l + 1) m → ℂ) (w : E l) (v : E m) : ℂ :=
  ∫ B : Mat l m, f (joinA w v B)

/-! ### An abstract dual estimate -/

/-- Square function bound by duality: a Gaussian-type weight and a Schur test for the kernel. -/
private theorem sm_dual {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [SigmaFinite ν]
    (e : X → Y → ℂ) (he : Measurable fun z : X × Y ↦ e z.1 z.2) (he1 : ∀ x y, ‖e x y‖ = 1)
    (f : Y → ℂ) (hf : Measurable f) (hfi : Integrable f ν)
    (hf2 : Integrable (fun y ↦ ‖f y‖ ^ 2) ν)
    (γ : Y → ℝ) (hγ0 : ∀ y, 0 ≤ γ y) (hγi : Integrable γ ν)
    (hγ1 : ∀ y, f y ≠ 0 → 1 ≤ γ y)
    (K : X → X → ℝ) (hKm : Measurable fun z : X × X ↦ K z.1 z.2) (hK0 : ∀ x x', 0 ≤ K x x')
    (B : ℝ) (hB : ∀ x x', K x x' ≤ B) (hKs : ∀ x x', K x x' = K x' x)
    (hK : ∀ x x', ‖∫ y, (γ y : ℂ) * (e x y * starRingEnd ℂ (e x' y)) ∂ν‖ ≤ K x x')
    (D : ℝ) (hD : 0 < D) (hKD : ∀ x, ∫ x', K x x' ∂μ ≤ D) :
    ∫⁻ x, ENNReal.ofReal (‖∫ y, e x y * f y ∂ν‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (D * ∫ y, ‖f y‖ ^ 2 ∂ν) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ y, ‖f y‖ ∂ν := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact integral_nonneg fun y ↦ norm_nonneg _
  obtain ⟨h, hh⟩ : ∃ h : X → ℂ, ∀ x, h x = ∫ y, e x y * f y ∂ν := ⟨_, fun _ ↦ rfl⟩
  have hhm : Measurable h := by
    have h1 : StronglyMeasurable fun z : X × Y ↦ e z.1 z.2 * f z.2 :=
      (he.mul (hf.comp measurable_snd)).stronglyMeasurable
    have h2 : h = fun x ↦ ∫ y, e x y * f y ∂ν := funext hh
    rw [h2]
    exact h1.integral_prod_right'.measurable
  have hhA : ∀ x, ‖h x‖ ≤ A := by
    intro x
    rw [hh, hA]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    show ‖e x y * f y‖ = ‖f y‖
    rw [norm_mul, he1, one_mul]
  obtain ⟨p, hp⟩ : ∃ p : X → Y → ℂ, ∀ x y, p x y = starRingEnd ℂ (h x) * e x y :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hpm : Measurable fun z : X × Y ↦ p z.1 z.2 := by
    have h2 : (fun z : X × Y ↦ p z.1 z.2) = fun z ↦ starRingEnd ℂ (h z.1) * e z.1 z.2 :=
      funext fun z ↦ hp _ _
    rw [h2]
    exact (Complex.continuous_conj.measurable.comp (hhm.comp measurable_fst)).mul he
  have hpA : ∀ x y, ‖p x y‖ ≤ A := by
    intro x y
    rw [hp, norm_mul, he1, mul_one, RCLike.norm_conj]
    exact hhA x
  obtain ⟨G, hG⟩ : ∃ G : Y → ℂ, ∀ y, G y = ∫ x, p x y ∂μ := ⟨_, fun _ ↦ rfl⟩
  have hGm : Measurable G := by
    have h2 : G = fun y ↦ ∫ x, p x y ∂μ := funext hG
    rw [h2]
    exact hpm.stronglyMeasurable.integral_prod_left'.measurable
  have hGb : ∀ y, ‖G y‖ ≤ A * μ.real univ := by
    intro y
    rw [hG]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ hpA x y)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ x, ‖h x‖ ^ 2 ∂μ := ⟨_, rfl⟩
  have hhi : Integrable (fun x ↦ ‖h x‖ ^ 2) μ := by
    refine Integrable.of_bound (hhm.norm.pow_const 2).aestronglyMeasurable (A ^ 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    show ‖‖h x‖ ^ 2‖ ≤ A ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hhA x) 2
  -- the square integral as a pairing
  have e1 : ((N : ℝ) : ℂ) = ∫ y, f y * G y ∂ν := by
    have hint : Integrable (fun z : X × Y ↦ p z.1 z.2 * f z.2) (μ.prod ν) :=
      (hfi.comp_snd μ).bdd_mul (c := A) hpm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ hpA z.1 z.2)
    calc ((N : ℝ) : ℂ) = ∫ x, ((‖h x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
          rw [hN]; exact integral_complex_ofReal.symm
      _ = ∫ x, ∫ y, p x y * f y ∂ν ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          have h3 : ∫ y, p x y * f y ∂ν = starRingEnd ℂ (h x) * h x := by
            rw [hh x, ← integral_const_mul, ← hh x]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            show p x y * f y = starRingEnd ℂ (h x) * (e x y * f y)
            rw [hp, mul_assoc]
          show ((‖h x‖ ^ 2 : ℝ) : ℂ) = ∫ y, p x y * f y ∂ν
          rw [h3, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      _ = ∫ y, ∫ x, p x y * f y ∂μ ∂ν := integral_integral_swap hint
      _ = ∫ y, f y * G y ∂ν := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          show ∫ x, p x y * f y ∂μ = f y * G y
          rw [integral_mul_const, ← hG, mul_comm]
  have hGG : ∀ y, ((‖G y‖ ^ 2 : ℝ) : ℂ) =
      ∫ z : X × X, p z.1 y * starRingEnd ℂ (p z.2 y) ∂(μ.prod μ) := by
    intro y
    have h3 : ∫ z : X × X, p z.1 y * starRingEnd ℂ (p z.2 y) ∂(μ.prod μ) =
        (∫ x, p x y ∂μ) * ∫ x, starRingEnd ℂ (p x y) ∂μ :=
      integral_prod_mul (fun x ↦ p x y) (fun x ↦ starRingEnd ℂ (p x y))
    rw [h3, integral_conj, ← hG, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hγC : Integrable (fun y ↦ (γ y : ℂ)) ν := hγi.ofReal
  have j0 : ∫ x, ∫ x', ‖h x‖ ^ 2 * K x x' ∂μ ∂μ ≤ D * N := by
    have h3 : ∀ x, ∫ x', ‖h x‖ ^ 2 * K x x' ∂μ = ‖h x‖ ^ 2 * ∫ x', K x x' ∂μ :=
      fun x ↦ integral_const_mul _ _
    rw [hN, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ ?_) (hhi.const_mul D)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · show (0 : ℝ) ≤ ∫ x', ‖h x‖ ^ 2 * K x x' ∂μ
      exact integral_nonneg fun x' ↦ mul_nonneg (sq_nonneg _) (hK0 _ _)
    · show ∫ x', ‖h x‖ ^ 2 * K x x' ∂μ ≤ D * ‖h x‖ ^ 2
      rw [h3, mul_comm]
      exact mul_le_mul_of_nonneg_right (hKD x) (sq_nonneg _)
  have hbk : ∀ x x', ‖‖h x‖ ^ 2 * K x x'‖ ≤ A ^ 2 * B := by
    intro x x'
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hK0 _ _))]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hhA x) 2) (hB _ _) (hK0 _ _)
      (sq_nonneg _)
  have k1 : Integrable (fun z : X × X ↦ ‖h z.1‖ ^ 2 * K z.1 z.2) (μ.prod μ) := by
    refine Integrable.of_bound ?_ (A ^ 2 * B) (Filter.Eventually.of_forall fun z ↦ hbk z.1 z.2)
    exact (((hhm.comp measurable_fst).norm.pow_const 2).mul hKm).aestronglyMeasurable
  have k2 : Integrable (fun z : X × X ↦ ‖h z.2‖ ^ 2 * K z.2 z.1) (μ.prod μ) := by
    refine Integrable.of_bound ?_ (A ^ 2 * B) (Filter.Eventually.of_forall fun z ↦ hbk z.2 z.1)
    exact (((hhm.comp measurable_snd).norm.pow_const 2).mul
      (hKm.comp measurable_swap)).aestronglyMeasurable
  have e2 : ∫ y, γ y * ‖G y‖ ^ 2 ∂ν ≤ D * N := by
    have hint : Integrable (fun w : Y × (X × X) ↦
        (γ w.1 : ℂ) * (p w.2.1 w.1 * starRingEnd ℂ (p w.2.2 w.1))) (ν.prod (μ.prod μ)) := by
      refine (hγC.comp_fst (μ.prod μ)).mul_bdd (c := A * A) ?_
        (Filter.Eventually.of_forall fun w ↦ ?_)
      · have a1 : Measurable fun w : Y × (X × X) ↦ p w.2.1 w.1 :=
          hpm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
        have a2 : Measurable fun w : Y × (X × X) ↦ p w.2.2 w.1 :=
          hpm.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
        exact (a1.mul (Complex.continuous_conj.measurable.comp a2)).aestronglyMeasurable
      · show ‖p w.2.1 w.1 * starRingEnd ℂ (p w.2.2 w.1)‖ ≤ A * A
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hpA _ _) (hpA _ _) (norm_nonneg _) hA0
    have e3 : ((∫ y, γ y * ‖G y‖ ^ 2 ∂ν : ℝ) : ℂ) =
        ∫ z : X × X, (starRingEnd ℂ (h z.1) * h z.2) *
          ∫ y, (γ y : ℂ) * (e z.1 y * starRingEnd ℂ (e z.2 y)) ∂ν ∂(μ.prod μ) := by
      calc ((∫ y, γ y * ‖G y‖ ^ 2 ∂ν : ℝ) : ℂ)
          = ∫ y, ((γ y * ‖G y‖ ^ 2 : ℝ) : ℂ) ∂ν := integral_complex_ofReal.symm
        _ = ∫ y, ∫ z : X × X, (γ y : ℂ) * (p z.1 y * starRingEnd ℂ (p z.2 y))
              ∂(μ.prod μ) ∂ν := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            show ((γ y * ‖G y‖ ^ 2 : ℝ) : ℂ) =
              ∫ z : X × X, (γ y : ℂ) * (p z.1 y * starRingEnd ℂ (p z.2 y)) ∂(μ.prod μ)
            rw [integral_const_mul, ← hGG y, Complex.ofReal_mul]
        _ = ∫ z : X × X, ∫ y, (γ y : ℂ) * (p z.1 y * starRingEnd ℂ (p z.2 y)) ∂ν
              ∂(μ.prod μ) := integral_integral_swap hint
        _ = _ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
            show ∫ y, (γ y : ℂ) * (p z.1 y * starRingEnd ℂ (p z.2 y)) ∂ν =
              (starRingEnd ℂ (h z.1) * h z.2) *
                ∫ y, (γ y : ℂ) * (e z.1 y * starRingEnd ℂ (e z.2 y)) ∂ν
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            show (γ y : ℂ) * (p z.1 y * starRingEnd ℂ (p z.2 y)) =
              (starRingEnd ℂ (h z.1) * h z.2) *
                ((γ y : ℂ) * (e z.1 y * starRingEnd ℂ (e z.2 y)))
            rw [hp, hp, map_mul, Complex.conj_conj]
            ring
    have hpt : ∀ z : X × X, ‖(starRingEnd ℂ (h z.1) * h z.2) *
          ∫ y, (γ y : ℂ) * (e z.1 y * starRingEnd ℂ (e z.2 y)) ∂ν‖ ≤
        (‖h z.1‖ ^ 2 * K z.1 z.2 + ‖h z.2‖ ^ 2 * K z.2 z.1) / 2 := by
      intro z
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      have t1 : ‖h z.1‖ * ‖h z.2‖ *
          ‖∫ y, (γ y : ℂ) * (e z.1 y * starRingEnd ℂ (e z.2 y)) ∂ν‖ ≤
          ‖h z.1‖ * ‖h z.2‖ * K z.1 z.2 :=
        mul_le_mul_of_nonneg_left (hK _ _) (by positivity)
      have t2 := mul_nonneg (sq_nonneg (‖h z.1‖ - ‖h z.2‖)) (hK0 z.1 z.2)
      rw [← hKs z.1 z.2]
      nlinarith [t1, t2]
    calc ∫ y, γ y * ‖G y‖ ^ 2 ∂ν ≤ ‖((∫ y, γ y * ‖G y‖ ^ 2 ∂ν : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real]; exact Real.le_norm_self _
      _ ≤ ∫ z : X × X, (‖h z.1‖ ^ 2 * K z.1 z.2 + ‖h z.2‖ ^ 2 * K z.2 z.1) / 2 ∂(μ.prod μ) := by
          rw [e3]
          exact norm_integral_le_of_norm_le ((k1.add k2).div_const 2)
            (Filter.Eventually.of_forall hpt)
      _ ≤ D * N := by
          rw [integral_div, integral_add k1 k2, integral_prod _ k1, integral_prod_symm _ k2]
          have j1 : ∫ y, ∫ x, ‖h y‖ ^ 2 * K y x ∂μ ∂μ ≤ D * N := j0
          have j2 : ∫ x, ∫ x', ‖h x‖ ^ 2 * K x x' ∂μ ∂μ +
              ∫ y, ∫ x, ‖h y‖ ^ 2 * K y x ∂μ ∂μ ≤ D * N + D * N := add_le_add j0 j1
          have j3 : ∀ a b : ℝ, a ≤ b + b → a / 2 ≤ b := fun a b hab ↦ by linarith
          exact j3 _ _ j2
  have hGi : Integrable (fun y ↦ γ y * ‖G y‖ ^ 2) ν := by
    refine hγi.mul_bdd (c := (A * μ.real univ) ^ 2)
      (hGm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    show ‖‖G y‖ ^ 2‖ ≤ (A * μ.real univ) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGb y) 2
  have hpt2 : ∀ y, ‖f y * G y‖ ≤ (D * ‖f y‖ ^ 2 + D⁻¹ * (γ y * ‖G y‖ ^ 2)) / 2 := by
    intro y
    have hDi : 0 < D⁻¹ := inv_pos.2 hD
    by_cases h0 : f y = 0
    · have h1 := mul_nonneg (hγ0 y) (sq_nonneg ‖G y‖)
      rw [h0, zero_mul, norm_zero]
      have h2 := mul_nonneg hDi.le h1
      have h3 : 0 ≤ D * (0 : ℝ) ^ 2 := by positivity
      linarith
    · rw [norm_mul]
      have t1 : D⁻¹ * ‖G y‖ ^ 2 ≤ D⁻¹ * (γ y * ‖G y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) (hγ1 y h0)) hDi.le
      have t2 : 0 ≤ D * (‖f y‖ - D⁻¹ * ‖G y‖) ^ 2 := by positivity
      have t4 : D * D⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
      have t3 : D * (‖f y‖ - D⁻¹ * ‖G y‖) ^ 2 =
          D * ‖f y‖ ^ 2 - 2 * (‖f y‖ * ‖G y‖) + D⁻¹ * ‖G y‖ ^ 2 := by
        linear_combination (-2 * ‖f y‖ * ‖G y‖ + D⁻¹ * ‖G y‖ ^ 2) * t4
      linarith
  have hfin : N ≤ D * ∫ y, ‖f y‖ ^ 2 ∂ν := by
    have i1 : Integrable (fun y ↦ D * ‖f y‖ ^ 2) ν := hf2.const_mul D
    have i2 : Integrable (fun y ↦ D⁻¹ * (γ y * ‖G y‖ ^ 2)) ν := hGi.const_mul D⁻¹
    have e4 : N ≤ ∫ y, (D * ‖f y‖ ^ 2 + D⁻¹ * (γ y * ‖G y‖ ^ 2)) / 2 ∂ν := by
      calc N ≤ ‖((N : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact Real.le_norm_self _
        _ ≤ _ := by
          rw [e1]
          exact norm_integral_le_of_norm_le ((i1.add i2).div_const 2)
            (Filter.Eventually.of_forall hpt2)
    rw [integral_div, integral_add i1 i2, integral_const_mul, integral_const_mul] at e4
    have t : D⁻¹ * ∫ y, γ y * ‖G y‖ ^ 2 ∂ν ≤ N := by
      calc D⁻¹ * ∫ y, γ y * ‖G y‖ ^ 2 ∂ν ≤ D⁻¹ * (D * N) :=
            mul_le_mul_of_nonneg_left e2 (inv_pos.2 hD).le
        _ = N := by rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
    linarith
  have hlast : ∫⁻ x, ENNReal.ofReal (‖∫ y, e x y * f y ∂ν‖ ^ 2) ∂μ = ENNReal.ofReal N := by
    rw [hN, ofReal_integral_eq_lintegral_ofReal hhi
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by rw [hh x]
  rw [hlast]
  exact ENNReal.ofReal_le_ofReal hfin

/-! ### The frequencies `τ ⊗ (1, w)` -/

/-- The matrix `τ ⊗ (1, w)`. -/
private noncomputable def sm_M (p : E l × E m) (i : Fin m) (j : Fin (l + 1)) : ℝ :=
  p.2 i * (Fin.cases (motive := fun _ ↦ ℝ) 1 (fun j' : Fin l ↦ p.1 j') j)

private theorem sm_M_zero (p : E l × E m) (i : Fin m) : sm_M p i 0 = p.2 i := by
  simp [sm_M]

private theorem sm_M_succ (p : E l × E m) (i : Fin m) (j : Fin l) :
    sm_M p i j.succ = p.2 i * p.1 j := by
  simp [sm_M]

private theorem sm_M_zero' (w : E l) (τ : E m) (i : Fin m) : sm_M (w, τ) i 0 = τ i :=
  sm_M_zero (w, τ) i

private theorem sm_M_succ' (w : E l) (τ : E m) (i : Fin m) (j : Fin l) :
    sm_M (w, τ) i j.succ = τ i * w j :=
  sm_M_succ (w, τ) i j

/-- The pairing of a matrix with `τ ⊗ (1, w)`. -/
private noncomputable def sm_S (A : Mat (l + 1) m) (p : E l × E m) : ℝ :=
  ∑ i, ∑ j, A i j * sm_M p i j

/-- The character `A ↦ exp(-i A · (τ ⊗ (1, w)))`. -/
private noncomputable def sm_e (p : E l × E m) (A : Mat (l + 1) m) : ℂ :=
  Complex.exp (-(sm_S A p : ℂ) * Complex.I)

private theorem sm_norm_exp (x : ℝ) : ‖Complex.exp (-(x : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem sm_coord (n : ℕ) (i : Fin n) : Measurable fun x : E n ↦ x i :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.measurable

private theorem sm_entry (n k : ℕ) (i : Fin k) (j : Fin n) :
    Measurable fun A : Mat n k ↦ A i j := by
  have h : Measurable fun A : Fin k → Fin n → ℝ ↦ A i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact h

private theorem sm_M_meas (i : Fin m) (j : Fin (l + 1)) :
    Measurable fun p : E l × E m ↦ sm_M p i j := by
  induction j using Fin.cases with
  | zero =>
    simp only [sm_M_zero]
    exact (sm_coord m i).comp measurable_snd
  | succ j' =>
    simp only [sm_M_succ]
    exact ((sm_coord m i).comp measurable_snd).mul ((sm_coord l j').comp measurable_fst)

private theorem sm_e_meas :
    Measurable fun z : (E l × E m) × Mat (l + 1) m ↦ sm_e z.1 z.2 := by
  have h1 : Measurable fun z : (E l × E m) × Mat (l + 1) m ↦ sm_S z.2 z.1 := by
    unfold sm_S
    refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact ((sm_entry _ _ i j).comp measurable_snd).mul ((sm_M_meas i j).comp measurable_fst)
  exact Complex.measurable_exp.comp
    (((Complex.measurable_ofReal.comp h1).neg).mul_const Complex.I)

private theorem sm_inner (A : Mat (l + 1) m) (w : E l) (τ : E m) :
    (inner ℝ (slope A w) τ : ℝ) = sm_S A (w, τ) := by
  rw [PiLp.inner_apply]
  unfold sm_S
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have key : (slope A w) i = A i 0 + ∑ j : Fin l, A i j.succ * w j := rfl
  have h2 : ∑ j : Fin l, A i j.succ * sm_M (w, τ) i j.succ =
      (∑ j : Fin l, A i j.succ * w j) * τ i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sm_M_succ']
    ring
  rw [Fin.sum_univ_succ, h2, sm_M_zero', RCLike.inner_apply, conj_trivial, key]
  ring
/-! ### Gaussian integrals -/

private theorem sm_gi (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable fun v : E n ↦ Real.exp (-b * ‖v‖ ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have : 0 < Real.pi / b := div_pos Real.pi_pos hb
  exact (Real.rpow_pos_of_pos this _).ne'

private theorem sm_gpos (n : ℕ) {b : ℝ} (hb : 0 < b) :
    0 < ∫ v : E n, Real.exp (-b * ‖v‖ ^ 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _

private theorem sm_gscale (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∫ v : E n, Real.exp (-(R ^ 2 / 2) * ‖v‖ ^ 2) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) * R ^ (-(n : ℝ)) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace_fin]
  have h1 : Real.pi / (R ^ 2 / 2) = (2 * Real.pi) * R ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hR.le, Real.rpow_two, div_div_eq_mul_div]
    ring
  rw [h1, Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  congr 2
  ring

/-- The Fourier transform of the Gaussian on matrices. -/
private theorem sm_gauss (n k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ N : Fin k → Fin n → ℝ,
    ‖∫ A : Mat n k, Complex.exp (-(1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) ^ 2 +
        ∑ i, ∑ j, (-(N i j : ℂ) * Complex.I) * (A i j : ℂ))‖ ≤
      c * Real.exp (-(1 / 2) * ∑ i, ∑ j, N i j ^ 2) := by
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℂ, c1 = ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^
    ((Fintype.card (Fin n) : ℂ) / 2 : ℂ) := ⟨_, rfl⟩
  refine ⟨‖c1‖ ^ k + 1, by positivity, fun N ↦ ?_⟩
  have h1 : ∀ i, ∫ v : Fin n → ℝ, Complex.exp (-(1 / 2 : ℂ) * ∑ j, (v j : ℂ) ^ 2 +
      ∑ j, (-(N i j : ℂ) * Complex.I) * (v j : ℂ)) =
      c1 * Complex.exp ((-(1 / 2) * ∑ j, N i j ^ 2 : ℝ) : ℂ) := by
    intro i
    have hb : (0 : ℝ) < (1 / 2 : ℂ).re := by
      have hb1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hb1, Complex.ofReal_re]
      norm_num
    have h2 := GaussianFourier.integral_cexp_neg_mul_sum_add (b := (1 / 2 : ℂ)) hb
      (fun j ↦ -(N i j : ℂ) * Complex.I)
    refine h2.trans ?_
    rw [← hc1]
    congr 2
    have h3 : ∀ j, (-(N i j : ℂ) * Complex.I) ^ 2 = -((N i j : ℂ) ^ 2) := by
      intro j
      rw [mul_pow, Complex.I_sq]
      ring
    simp only [h3, Finset.sum_neg_distrib]
    push_cast
    ring
  have h4 : ∫ A : Fin k → Fin n → ℝ, Complex.exp (-(1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) ^ 2 +
        ∑ i, ∑ j, (-(N i j : ℂ) * Complex.I) * (A i j : ℂ)) =
      ∏ i, (c1 * Complex.exp ((-(1 / 2) * ∑ j, N i j ^ 2 : ℝ) : ℂ)) := by
    have h5 := integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (E := fun _ : Fin k ↦ Fin n → ℝ)
      (fun i (v : Fin n → ℝ) ↦ Complex.exp (-(1 / 2 : ℂ) * ∑ j, (v j : ℂ) ^ 2 +
        ∑ j, (-(N i j : ℂ) * Complex.I) * (v j : ℂ)))
    refine Eq.trans ?_ (h5.trans (Finset.prod_congr rfl fun i _ ↦ h1 i))
    refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    show Complex.exp (-(1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) ^ 2 +
        ∑ i, ∑ j, (-(N i j : ℂ) * Complex.I) * (A i j : ℂ)) =
      ∏ i, Complex.exp (-(1 / 2 : ℂ) * ∑ j, (A i j : ℂ) ^ 2 +
        ∑ j, (-(N i j : ℂ) * Complex.I) * (A i j : ℂ))
    rw [← Complex.exp_sum, Finset.sum_add_distrib, Finset.mul_sum]
  have h6 : ‖∏ i : Fin k, (c1 * Complex.exp ((-(1 / 2) * ∑ j, N i j ^ 2 : ℝ) : ℂ))‖ =
      ‖c1‖ ^ k * Real.exp (-(1 / 2) * ∑ i, ∑ j, N i j ^ 2) := by
    rw [norm_prod]
    simp_rw [norm_mul, Complex.norm_exp_ofReal]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
  have h7 : ‖∫ A : Fin k → Fin n → ℝ, Complex.exp (-(1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) ^ 2 +
        ∑ i, ∑ j, (-(N i j : ℂ) * Complex.I) * (A i j : ℂ))‖ ≤
      (‖c1‖ ^ k + 1) * Real.exp (-(1 / 2) * ∑ i, ∑ j, N i j ^ 2) := by
    rw [h4, h6]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  exact h7

/-- The Gaussian on matrices is integrable. -/
private theorem sm_gaussInt (n k : ℕ) :
    Integrable fun A : Mat n k ↦ Real.exp (-(1 / 2) * ∑ i, ∑ j, A i j ^ 2) := by
  have h1 : Integrable fun v : Fin n → ℝ ↦ ∏ j, Real.exp (-(1 / 2) * v j ^ 2) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (x : ℝ) ↦ Real.exp (-(1 / 2) * x ^ 2))
      fun _ ↦ integrable_exp_neg_mul_sq (by norm_num)
  have h2 : Integrable fun A : Fin k → Fin n → ℝ ↦
      ∏ i, ∏ j, Real.exp (-(1 / 2) * A i j ^ 2) :=
    Integrable.fintype_prod
      (f := fun (_ : Fin k) (v : Fin n → ℝ) ↦ ∏ j, Real.exp (-(1 / 2) * v j ^ 2)) fun _ ↦ h1
  have h3 : (fun A : Fin k → Fin n → ℝ ↦ ∏ i, ∏ j, Real.exp (-(1 / 2) * A i j ^ 2)) =
      fun A ↦ Real.exp (-(1 / 2) * ∑ i, ∑ j, A i j ^ 2) := by
    funext A
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Real.exp_sum]
  rw [h3] at h2
  exact h2

/-- The Gaussian weight that is at least one on the unit box. -/
private noncomputable def sm_w (A : Mat (l + 1) m) : ℝ :=
  Real.exp ((m : ℝ) * (l + 1 : ℕ) / 2) * Real.exp (-(1 / 2) * ∑ i, ∑ j, A i j ^ 2)

private theorem sm_w_nonneg (A : Mat (l + 1) m) : 0 ≤ sm_w A :=
  (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le

private theorem sm_w_int : Integrable (sm_w : Mat (l + 1) m → ℝ) :=
  (sm_gaussInt (l + 1) m).const_mul (Real.exp ((m : ℝ) * (l + 1 : ℕ) / 2))

private theorem sm_w_one {A : Mat (l + 1) m} (hA : A ∈ box (l + 1) m 1) : 1 ≤ sm_w A := by
  have h1 : ∑ i, ∑ j, A i j ^ 2 ≤ (m : ℝ) * (l + 1 : ℕ) := by
    calc ∑ i, ∑ j, A i j ^ 2 ≤ ∑ _i : Fin m, ∑ _j : Fin (l + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h2 : |A i j| ≤ 1 := hA i j
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) h2
      _ = (m : ℝ) * (l + 1 : ℕ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold sm_w
  rw [← Real.exp_add]
  have h3 := Real.add_one_le_exp ((m : ℝ) * (l + 1 : ℕ) / 2 + -(1 / 2) * ∑ i, ∑ j, A i j ^ 2)
  linarith

private theorem sm_ker (l m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ p p' : E l × E m,
    ‖∫ A : Mat (l + 1) m, (sm_w A : ℂ) * (sm_e p A * starRingEnd ℂ (sm_e p' A))‖ ≤
      c * Real.exp (-(1 / 2) * ∑ i, ∑ j, (sm_M p i j - sm_M p' i j) ^ 2) := by
  obtain ⟨c, hc, h⟩ := sm_gauss (l + 1) m
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp ((m : ℝ) * (l + 1 : ℕ) / 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  refine ⟨q * c, mul_pos hq0 hc, fun p p' ↦ ?_⟩
  have h1 : ∀ A : Mat (l + 1) m, (sm_w A : ℂ) * (sm_e p A * starRingEnd ℂ (sm_e p' A)) =
      (q : ℂ) * Complex.exp (-(1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) ^ 2 +
        ∑ i, ∑ j, (-((sm_M p i j - sm_M p' i j : ℝ) : ℂ) * Complex.I) * (A i j : ℂ)) := by
    intro A
    have h2 : starRingEnd ℂ (sm_e p' A) = Complex.exp ((sm_S A p' : ℂ) * Complex.I) := by
      unfold sm_e
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      ring
    have h3 : ∑ i, ∑ j, (-((sm_M p i j - sm_M p' i j : ℝ) : ℂ) * Complex.I) * (A i j : ℂ) =
        -(sm_S A p : ℂ) * Complex.I + (sm_S A p' : ℂ) * Complex.I := by
      have h4 : ∀ i j, (-((sm_M p i j - sm_M p' i j : ℝ) : ℂ) * Complex.I) * (A i j : ℂ) =
          ((A i j * sm_M p i j : ℝ) : ℂ) * (-Complex.I) +
            ((A i j * sm_M p' i j : ℝ) : ℂ) * Complex.I := by
        intro i j
        push_cast
        ring
      have h5 : ∀ p : E l × E m, ∀ t : ℂ,
          ∑ i, ∑ j, ((A i j * sm_M p i j : ℝ) : ℂ) * t = (sm_S A p : ℂ) * t := by
        intro p t
        unfold sm_S
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.ofReal_sum, Finset.sum_mul]
      calc _ = ∑ i, ∑ j, (((A i j * sm_M p i j : ℝ) : ℂ) * (-Complex.I) +
            ((A i j * sm_M p' i j : ℝ) : ℂ) * Complex.I) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h4 i j
        _ = (sm_S A p : ℂ) * (-Complex.I) + (sm_S A p' : ℂ) * Complex.I := by
            rw [← h5 p, ← h5 p', ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
        _ = _ := by ring
    have h6 : (sm_w A : ℂ) =
        (q : ℂ) * Complex.exp (-(1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) ^ 2) := by
      unfold sm_w
      have h7 : ((-(1 / 2) * ∑ i, ∑ j, A i j ^ 2 : ℝ) : ℂ) =
          -(1 / 2 : ℂ) * ∑ i, ∑ j, (A i j : ℂ) ^ 2 := by
        push_cast <;> ring
      rw [← hq, Complex.ofReal_mul, Complex.ofReal_exp, h7]
    rw [h2, h3, h6, Complex.exp_add, Complex.exp_add]
    unfold sm_e
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_const_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hq0.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h fun i j ↦ sm_M p i j - sm_M p' i j) hq0.le

/-! ### The Schur test -/

private theorem sm_cs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V)
    (t : ℝ) {R : ℝ} (hR : 0 < R) (hy : R ≤ ‖y‖) :
    R ^ 2 * (t - (inner ℝ x y : ℝ) / ‖y‖ ^ 2) ^ 2 ≤ ‖x - t • y‖ ^ 2 := by
  have hs : 0 < ‖y‖ := hR.trans_le hy
  have hs2 : 0 < ‖y‖ ^ 2 := pow_pos hs 2
  have h1 : (inner ℝ (x - t • y) y : ℝ) = (inner ℝ x y : ℝ) - t * ‖y‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h2 := abs_real_inner_le_norm (x - t • y) y
  have h3 : ((inner ℝ x y : ℝ) - t * ‖y‖ ^ 2) ^ 2 ≤ ‖x - t • y‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← h1, ← sq_abs (inner ℝ (x - t • y) y : ℝ), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h4 : ‖y‖ ^ 2 * (t - (inner ℝ x y : ℝ) / ‖y‖ ^ 2) ^ 2 ≤ ‖x - t • y‖ ^ 2 := by
    have h5 : ‖y‖ ^ 2 * (t - (inner ℝ x y : ℝ) / ‖y‖ ^ 2) ^ 2 =
        ((inner ℝ x y : ℝ) - t * ‖y‖ ^ 2) ^ 2 / ‖y‖ ^ 2 := by
      generalize (inner ℝ x y : ℝ) = I
      rw [eq_div_iff hs2.ne']
      have h6 : I / ‖y‖ ^ 2 * ‖y‖ ^ 2 = I := div_mul_cancel₀ _ hs2.ne'
      generalize I / ‖y‖ ^ 2 = q at h6 ⊢
      rw [← h6]
      ring
    rw [h5, div_le_iff₀ hs2]
    exact h3
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hy 2) (sq_nonneg _)).trans h4

private theorem sm_dist (w w' : E l) (τ τ' : E m) {R : ℝ} (hR : 0 < R) (hτ' : R ≤ ‖τ'‖) :
    ‖τ - τ'‖ ^ 2 + R ^ 2 * ‖w' - ((inner ℝ τ τ' : ℝ) / ‖τ'‖ ^ 2) • w‖ ^ 2 ≤
      ∑ i, ∑ j, (sm_M (w, τ) i j - sm_M (w', τ') i j) ^ 2 := by
  have h1 : ∑ i, ∑ j, (sm_M (w, τ) i j - sm_M (w', τ') i j) ^ 2 =
      ∑ i, (τ i - τ' i) ^ 2 + ∑ j, ∑ i, (w j * τ i - w' j * τ' i) ^ 2 := by
    rw [Finset.sum_comm (f := fun j i ↦ (w j * τ i - w' j * τ' i) ^ 2),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ, sm_M_zero', sm_M_zero']
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sm_M_succ', sm_M_succ']
    ring
  rw [h1, EuclideanSpace.real_norm_sq_eq (τ - τ'),
    EuclideanSpace.real_norm_sq_eq (w' - ((inner ℝ τ τ' : ℝ) / ‖τ'‖ ^ 2) • w), Finset.mul_sum]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    (Finset.sum_le_sum fun j _ ↦ ?_)
  · simp only [PiLp.sub_apply]
  · have h2 := sm_cs (w j • τ) τ' (w' j) hR hτ'
    have h3 : ‖w j • τ - w' j • τ'‖ ^ 2 = ∑ i, (w j * τ i - w' j * τ' i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have h4 : (w' - ((inner ℝ τ τ' : ℝ) / ‖τ'‖ ^ 2) • w) j =
        w' j - (inner ℝ (w j • τ) τ' : ℝ) / ‖τ'‖ ^ 2 := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left]
      ring
    rw [h4, ← h3]
    exact h2

private theorem sm_schur (c : ℝ) (hc : 0 < c) {R : ℝ} (hR : 0 < R) (T : Set (E m))
    (hT : MeasurableSet T) (hTR : ∀ τ ∈ T, R ≤ ‖τ‖) (p : E l × E m) :
    ∫ p', c * Real.exp (-(1 / 2) * ∑ i, ∑ j, (sm_M p i j - sm_M p' i j) ^ 2)
      ∂((volume.restrict (wbox l)).prod (volume.restrict T)) ≤
      c * ((∫ v : E m, Real.exp (-(1 / 2) * ‖v‖ ^ 2)) *
        ∫ v : E l, Real.exp (-(R ^ 2 / 2) * ‖v‖ ^ 2)) := by
  obtain ⟨w, τ⟩ := p
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ v : E m, Real.exp (-(1 / 2) * ‖v‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∫ v : E l, Real.exp (-(R ^ 2 / 2) * ‖v‖ ^ 2) := ⟨_, rfl⟩
  have hJ0 : 0 < J := by rw [hJ]; exact sm_gpos m (by norm_num)
  have hL0 : 0 < L := by rw [hL]; exact sm_gpos l (by positivity)
  rw [← hJ, ← hL]
  have hm : Measurable fun p' : E l × E m ↦
      c * Real.exp (-(1 / 2) * ∑ i, ∑ j, (sm_M (w, τ) i j - sm_M p' i j) ^ 2) := by
    have h0 : Measurable fun p' : E l × E m ↦
        ∑ i, ∑ j, (sm_M (w, τ) i j - sm_M p' i j) ^ 2 := by
      refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
      exact ((sm_M_meas i j).const_sub _).pow_const 2
    exact (Real.measurable_exp.comp (h0.const_mul (-(1 / 2)))).const_mul c
  have hnn : 0 ≤ᵐ[(volume.restrict (wbox l)).prod (volume.restrict T)] fun p' : E l × E m ↦
      c * Real.exp (-(1 / 2) * ∑ i, ∑ j, (sm_M (w, τ) i j - sm_M p' i j) ^ 2) :=
    Filter.Eventually.of_forall fun p' ↦ (mul_pos hc (Real.exp_pos _)).le
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [lintegral_prod_symm' _ hm.ennreal_ofReal]
  calc ∫⁻ τ' in T, ∫⁻ w' in wbox l, ENNReal.ofReal
        (c * Real.exp (-(1 / 2) * ∑ i, ∑ j, (sm_M (w, τ) i j - sm_M (w', τ') i j) ^ 2))
      ≤ ∫⁻ τ' in T, ENNReal.ofReal (c * Real.exp (-(1 / 2) * ‖τ - τ'‖ ^ 2) * L) := by
        refine setLIntegral_mono' hT fun τ' hτ' ↦ ?_
        obtain ⟨c0, hc0⟩ : ∃ c0 : E l, c0 = ((inner ℝ τ τ' : ℝ) / ‖τ'‖ ^ 2) • w := ⟨_, rfl⟩
        have i1 : Integrable fun w' : E l ↦
            c * Real.exp (-(1 / 2) * ‖τ - τ'‖ ^ 2) *
              Real.exp (-(R ^ 2 / 2) * ‖w' - c0‖ ^ 2) :=
          ((sm_gi l (b := R ^ 2 / 2) (by positivity)).comp_sub_right c0).const_mul _
        have i2 : ∫ w' : E l, c * Real.exp (-(1 / 2) * ‖τ - τ'‖ ^ 2) *
              Real.exp (-(R ^ 2 / 2) * ‖w' - c0‖ ^ 2) =
            c * Real.exp (-(1 / 2) * ‖τ - τ'‖ ^ 2) * L := by
          rw [integral_const_mul, hL]
          congr 1
          exact integral_sub_right_eq_self
            (fun v : E l ↦ Real.exp (-(R ^ 2 / 2) * ‖v‖ ^ 2)) c0
        rw [← i2, ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall fun w' ↦
          (mul_pos (mul_pos hc (Real.exp_pos _)) (Real.exp_pos _)).le)]
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun w' ↦ ?_)
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
        have h5 := sm_dist w w' τ τ' hR (hTR τ' hτ')
        rw [← hc0] at h5
        linarith
    _ ≤ ∫⁻ τ' : E m, ENNReal.ofReal (c * Real.exp (-(1 / 2) * ‖τ - τ'‖ ^ 2) * L) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (c * (J * L)) := by
        have i1 : Integrable fun τ' : E m ↦ c * Real.exp (-(1 / 2) * ‖τ - τ'‖ ^ 2) * L :=
          (((sm_gi m (b := 1 / 2) (by norm_num)).comp_sub_left τ).const_mul c).mul_const L
        rw [← ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall fun τ' ↦
          (mul_pos (mul_pos hc (Real.exp_pos _)) hL0).le)]
        congr 1
        have i2 : ∫ τ' : E m, Real.exp (-(1 / 2) * ‖τ - τ'‖ ^ 2) = J := by
          rw [hJ]
          exact integral_sub_left_eq_self
            (fun v : E m ↦ Real.exp (-(1 / 2) * ‖v‖ ^ 2)) volume τ
        rw [integral_mul_const, integral_const_mul, i2, mul_assoc]

/-! ### Finite boxes and integrability -/

private theorem sm_box_lt (n k : ℕ) : (volume : Measure (Mat n k)) (box n k 1) < ⊤ := by
  have h1 := (sm_gaussInt n k).measure_norm_ge_lt_top
    (Real.exp_pos (-(1 / 2) * ((k : ℝ) * (n : ℝ))))
  have hsub : box n k 1 ⊆ {A : Mat n k | Real.exp (-(1 / 2) * ((k : ℝ) * (n : ℝ))) ≤
      ‖Real.exp (-(1 / 2) * ∑ i, ∑ j, A i j ^ 2)‖} := by
    intro A hA
    have h2 : ∑ i, ∑ j, A i j ^ 2 ≤ (k : ℝ) * (n : ℝ) := by
      calc ∑ i, ∑ j, A i j ^ 2 ≤ ∑ _i : Fin k, ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have h3 : |A i j| ≤ 1 := hA i j
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) h3
        _ = (k : ℝ) * (n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one]
    show Real.exp (-(1 / 2) * ((k : ℝ) * (n : ℝ))) ≤
      ‖Real.exp (-(1 / 2) * ∑ i, ∑ j, A i j ^ 2)‖
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by linarith)
  exact (measure_mono hsub).trans_lt h1

private theorem sm_wbox_lt (l : ℕ) : (volume : Measure (E l)) (wbox l) < ⊤ := by
  have h2 : wbox l ⊆ Metric.closedBall (0 : E l) (l + 1) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    have h3 : ‖w‖ ^ 2 ≤ l := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, w i ^ 2 ≤ ∑ _i : Fin l, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h4 : |w i| ≤ 1 := hw i
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) h4
        _ = l := by simp
    have h5 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    by_contra h6
    have h7 : (l : ℝ) + 1 < ‖w‖ := not_le.1 h6
    nlinarith
  exact (measure_mono h2).trans_lt measure_closedBall_lt_top

private theorem sm_int {n k : ℕ} {F : Type*} [NormedAddCommGroup F] (f : Mat n k → F)
    (hf : AEStronglyMeasurable f volume) (h0 : ∀ A, A ∉ box n k 1 → f A = 0)
    (B : ℝ) (hB : ∀ A, ‖f A‖ ≤ B) : Integrable f := by
  have h1 : IntegrableOn f (box n k 1) volume :=
    IntegrableOn.of_bound (sm_box_lt n k) hf.restrict B (Filter.Eventually.of_forall hB)
  refine (integrableOn_iff_integrable_of_support_subset fun A hA ↦ ?_).1 h1
  by_contra h2
  exact Function.mem_support.1 hA (h0 A h2)

/-! ### The core estimate -/

private theorem sm_core (l m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : Mat (l + 1) m → ℂ, Measurable f → (∀ A, A ∉ box (l + 1) m 1 → f A = 0) →
      (∃ B, ∀ A, ‖f A‖ ≤ B) → ∀ R : ℝ, 0 < R → ∀ T : Set (E m), MeasurableSet T →
        (∀ τ ∈ T, R ≤ ‖τ‖) → volume T < ⊤ →
        ∫⁻ p, ENNReal.ofReal (‖∫ A, sm_e p A * f A‖ ^ 2)
          ∂((volume.restrict (wbox l)).prod (volume.restrict T)) ≤
            ENNReal.ofReal (C * R ^ (-(l : ℝ)) * ∫ A, ‖f A‖ ^ 2) := by
  obtain ⟨c, hc, hker⟩ := sm_ker l m
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ v : E m, Real.exp (-(1 / 2) * ‖v‖ ^ 2) := ⟨_, rfl⟩
  have hJ0 : 0 < J := by rw [hJ]; exact sm_gpos m (by norm_num)
  have hpi : 0 < (2 * Real.pi) ^ ((l : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  refine ⟨c * (J * (2 * Real.pi) ^ ((l : ℝ) / 2)), by positivity, ?_⟩
  intro f hf h0 ⟨B, hB⟩ R hR T hT hTR hTf
  haveI : IsFiniteMeasure ((volume : Measure (E l)).restrict (wbox l)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact sm_wbox_lt l⟩
  haveI : IsFiniteMeasure ((volume : Measure (E m)).restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hTf⟩
  have hRl : 0 < R ^ (-(l : ℝ)) := Real.rpow_pos_of_pos hR _
  have hfi : Integrable f := sm_int f hf.aestronglyMeasurable h0 B hB
  have hf2 : Integrable fun A ↦ ‖f A‖ ^ 2 := by
    refine sm_int _ (hf.norm.pow_const 2).aestronglyMeasurable (fun A hA ↦ ?_) (B ^ 2)
      fun A ↦ ?_
    · simp [h0 A hA]
    · show ‖‖f A‖ ^ 2‖ ≤ B ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB A) 2
  refine sm_dual _ volume sm_e sm_e_meas (fun p A ↦ sm_norm_exp _) f hf hfi hf2 sm_w
    sm_w_nonneg sm_w_int (fun A hA ↦ ?_)
    (fun p p' ↦ c * Real.exp (-(1 / 2) * ∑ i, ∑ j, (sm_M p i j - sm_M p' i j) ^ 2))
    ?_ (fun p p' ↦ (mul_pos hc (Real.exp_pos _)).le) c (fun p p' ↦ ?_) (fun p p' ↦ ?_)
    hker _ (by positivity) (fun p ↦ ?_)
  · by_contra h1
    exact hA (h0 A fun h2 ↦ h1 (sm_w_one h2))
  · have h1 : Measurable fun z : (E l × E m) × (E l × E m) ↦
        ∑ i, ∑ j, (sm_M z.1 i j - sm_M z.2 i j) ^ 2 := by
      refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
      exact (((sm_M_meas i j).comp measurable_fst).sub
        ((sm_M_meas i j).comp measurable_snd)).pow_const 2
    exact (Real.measurable_exp.comp (h1.const_mul (-(1 / 2)))).const_mul c
  · have h1 : 0 ≤ ∑ i, ∑ j, (sm_M p i j - sm_M p' i j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    exact mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.2 (by linarith))
  · have h1 : ∑ i, ∑ j, (sm_M p i j - sm_M p' i j) ^ 2 =
        ∑ i, ∑ j, (sm_M p' i j - sm_M p i j) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    show c * Real.exp (-(1 / 2) * ∑ i, ∑ j, (sm_M p i j - sm_M p' i j) ^ 2) =
      c * Real.exp (-(1 / 2) * ∑ i, ∑ j, (sm_M p' i j - sm_M p i j) ^ 2)
    rw [h1]
  · refine (sm_schur c hc hR T hT hTR p).trans (le_of_eq ?_)
    rw [← hJ, sm_gscale l hR]
    ring
/-! ### The slope integral -/

private theorem sm_join_meas (w : E l) :
    Measurable fun z : E m × Mat l m ↦ joinA w z.1 z.2 :=
  measurable_joinA.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private theorem sm_join_mp (w : E l) :
    MeasurePreserving (fun z : E m × Mat l m ↦ joinA w z.1 z.2)
      ((volume : Measure (E m)).prod (volume : Measure (Mat l m))) volume := by
  refine ⟨sm_join_meas w, Measure.ext_of_lintegral _ fun F hF ↦ ?_⟩
  have hJF : Measurable fun z : E m × Mat l m ↦ F (joinA w z.1 z.2) := hF.comp (sm_join_meas w)
  rw [lintegral_map hF (sm_join_meas w), lintegral_prod _ hJF.aemeasurable]
  exact lintegral_joinA w F hF

private theorem sm_join_int {F : Type*} [NormedAddCommGroup F] (w : E l)
    (f : Mat (l + 1) m → F) (hf : Integrable f) :
    Integrable (fun z : E m × Mat l m ↦ f (joinA w z.1 z.2))
      ((volume : Measure (E m)).prod (volume : Measure (Mat l m))) :=
  ((sm_join_mp w).integrable_comp hf.aestronglyMeasurable).2 hf

private theorem sm_e_meas_right (p : E l × E m) :
    Measurable fun A : Mat (l + 1) m ↦ sm_e p A := by
  have h1 : Measurable fun A : Mat (l + 1) m ↦ sm_S A p := by
    unfold sm_S
    refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact (sm_entry _ _ i j).mul_const (sm_M p i j)
  exact Complex.measurable_exp.comp
    (((Complex.measurable_ofReal.comp h1).neg).mul_const Complex.I)

/-- The Fourier transform in the slope is a Fourier transform on matrices. -/
private theorem sm_fourier (f : Mat (l + 1) m → ℂ) (hf : Measurable f)
    (h0 : ∀ A, A ∉ box (l + 1) m 1 → f A = 0) (B : ℝ) (hB : ∀ A, ‖f A‖ ≤ B)
    (w : E l) (τ : E m) :
    ∫ v, Complex.exp (-(inner ℝ v τ : ℝ) * Complex.I) * slopeInt f w v =
      ∫ A, sm_e (w, τ) A * f A := by
  have hem : Measurable fun A : Mat (l + 1) m ↦ sm_e (w, τ) A := sm_e_meas_right (w, τ)
  have hen : ∀ A : Mat (l + 1) m, ‖sm_e (w, τ) A‖ = 1 := fun A ↦ sm_norm_exp (sm_S A (w, τ))
  have hHm : Measurable fun A : Mat (l + 1) m ↦ sm_e (w, τ) A * f A := hem.mul hf
  have hH : Integrable fun A : Mat (l + 1) m ↦ sm_e (w, τ) A * f A :=
    (sm_int f hf.aestronglyMeasurable h0 B hB).bdd_mul (c := 1) hem.aestronglyMeasurable
      (Filter.Eventually.of_forall fun A ↦ (hen A).le)
  have h1 : ∫ A, sm_e (w, τ) A * f A =
      ∫ z : E m × Mat l m, sm_e (w, τ) (joinA w z.1 z.2) * f (joinA w z.1 z.2)
        ∂((volume : Measure (E m)).prod (volume : Measure (Mat l m))) := by
    have h2 := (sm_join_mp (m := m) w).map_eq
    have h4 := integral_map (μ := (volume : Measure (E m)).prod (volume : Measure (Mat l m)))
      (sm_join_meas (m := m) w).aemeasurable
      (f := fun A : Mat (l + 1) m ↦ sm_e (w, τ) A * f A) hHm.aestronglyMeasurable
    rw [h2] at h4
    exact h4
  have h3 : Integrable (fun z : E m × Mat l m ↦
      sm_e (w, τ) (joinA w z.1 z.2) * f (joinA w z.1 z.2))
      ((volume : Measure (E m)).prod (volume : Measure (Mat l m))) :=
    sm_join_int w (fun A ↦ sm_e (w, τ) A * f A) hH
  rw [h1, integral_prod _ h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show Complex.exp (-(inner ℝ v τ : ℝ) * Complex.I) * slopeInt f w v =
    ∫ C : Mat l m, sm_e (w, τ) (joinA w v C) * f (joinA w v C)
  unfold slopeInt
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun C ↦ ?_)
  show Complex.exp (-(inner ℝ v τ : ℝ) * Complex.I) * f (joinA w v C) =
    sm_e (w, τ) (joinA w v C) * f (joinA w v C)
  unfold sm_e
  rw [← sm_inner, slope_joinA]

private theorem sm_F_meas (f : Mat (l + 1) m → ℂ) (hf : Measurable f) :
    Measurable fun p : E l × E m ↦ ENNReal.ofReal (‖∫ A, sm_e p A * f A‖ ^ 2) := by
  have h1 : StronglyMeasurable fun z : (E l × E m) × Mat (l + 1) m ↦ sm_e z.1 z.2 * f z.2 :=
    (sm_e_meas.mul (hf.comp measurable_snd)).stronglyMeasurable
  exact (h1.integral_prod_right'.measurable.norm.pow_const 2).ennreal_ofReal

/-- The core estimate on all frequencies beyond `R`. -/
private theorem sm_tail (l m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : Mat (l + 1) m → ℂ, Measurable f → (∀ A, A ∉ box (l + 1) m 1 → f A = 0) →
      (∃ B, ∀ A, ‖f A‖ ≤ B) → ∀ R : ℝ, 0 < R →
        ∫⁻ w in wbox l, ∫⁻ τ in {τ : E m | R ≤ ‖τ‖},
          ENNReal.ofReal (‖∫ A, sm_e (w, τ) A * f A‖ ^ 2) ≤
            ENNReal.ofReal (C * R ^ (-(l : ℝ)) * ∫ A, ‖f A‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := sm_core l m
  refine ⟨C, hC, fun f hf h0 hB R hR ↦ ?_⟩
  have hF := sm_F_meas f hf
  have hsw := lintegral_lintegral_swap (μ := (volume : Measure (E l)).restrict (wbox l))
    (ν := (volume : Measure (E m)).restrict {τ : E m | R ≤ ‖τ‖})
    (f := fun (w : E l) (τ : E m) ↦ ENNReal.ofReal (‖∫ A, sm_e (w, τ) A * f A‖ ^ 2))
    hF.aemeasurable
  rw [hsw]
  have hU : {τ : E m | R ≤ ‖τ‖} = ⋃ n : ℕ, {τ : E m | R ≤ ‖τ‖ ∧ ‖τ‖ ≤ n} := by
    ext τ
    rw [mem_iUnion]
    constructor
    · intro hτ
      obtain ⟨n, hn⟩ := exists_nat_ge ‖τ‖
      exact ⟨n, hτ, hn⟩
    · rintro ⟨n, hτ, -⟩
      exact hτ
  have hd : Directed (· ⊆ ·) fun n : ℕ ↦ {τ : E m | R ≤ ‖τ‖ ∧ ‖τ‖ ≤ n} := by
    have hsub : ∀ a b : ℕ, a ≤ b → {τ : E m | R ≤ ‖τ‖ ∧ ‖τ‖ ≤ a} ⊆
        {τ : E m | R ≤ ‖τ‖ ∧ ‖τ‖ ≤ b} := by
      intro a b hab τ hτ
      exact ⟨hτ.1, hτ.2.trans (Nat.cast_le.2 hab)⟩
    exact fun a b ↦ ⟨max a b, hsub _ _ (le_max_left _ _), hsub _ _ (le_max_right _ _)⟩
  rw [hU, setLIntegral_iUnion_of_directed _ hd]
  refine iSup_le fun n ↦ ?_
  have hTm : MeasurableSet {τ : E m | R ≤ ‖τ‖ ∧ ‖τ‖ ≤ n} :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hTf : volume {τ : E m | R ≤ ‖τ‖ ∧ ‖τ‖ ≤ n} < ⊤ := by
    refine (measure_mono fun τ hτ ↦ ?_).trans_lt
      (measure_closedBall_lt_top (x := (0 : E m)) (r := (n : ℝ)))
    exact mem_closedBall_zero_iff.2 hτ.2
  have h1 := h f hf h0 hB R hR _ hTm (fun τ hτ ↦ hτ.1) hTf
  rw [lintegral_prod_symm' _ hF] at h1
  exact h1

/-! ### Plancherel for integrable, square integrable functions -/

open FourierTransform SchwartzMap in
private theorem sm_l2 {n : ℕ} (u : E n → ℂ) (hu : AEStronglyMeasurable u volume) :
    ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) = eLpNorm u 2 volume ^ 2 := by
  have h1 : ∀ x, ENNReal.ofReal (‖u x‖ ^ 2) = ‖u x‖ₑ ^ (2 : ℝ) := by
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu,
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ENNReal.toReal_ofNat, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  exact lintegral_congr h1

open FourierTransform SchwartzMap in
private theorem sm_fcont {n : ℕ} (D : E n → ℂ) (h1 : Integrable D) : Continuous (𝓕 D) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ (E n)) Real.continuous_fourierChar
    continuous_inner h1

open FourierTransform SchwartzMap in
private theorem sm_planch {n : ℕ} (D : E n → ℂ) (h1 : Integrable D)
    (h2 : MemLp D 2 volume) :
    ∫⁻ v, ENNReal.ofReal (‖D v‖ ^ 2) = ∫⁻ ξ, ENNReal.ofReal (‖𝓕 D ξ‖ ^ 2) := by
  obtain ⟨F, hF⟩ : ∃ F : Lp ℂ 2 (volume : Measure (E n)), F = h2.toLp D := ⟨_, rfl⟩
  have hFD : (F : E n → ℂ) =ᵐ[volume] D := by rw [hF]; exact h2.coeFn_toLp
  have hae : ((𝓕 F : Lp ℂ 2 (volume : Measure (E n))) : E n → ℂ) =ᵐ[volume] 𝓕 D := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (𝓕 F : Lp ℂ 2 (volume : Measure (E n)))).locallyIntegrable one_le_two)
      (sm_fcont D h1).locallyIntegrable ?_
    intro g hg hgs
    have hgs' : HasCompactSupport fun x ↦ (g x : ℂ) := hgs.comp_left Complex.ofReal_zero
    obtain ⟨φ, hφ⟩ : ∃ φ : 𝓢(E n, ℂ), ∀ x, φ x = (g x : ℂ) :=
      ⟨hgs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg), fun _ ↦ rfl⟩
    have a := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq F) φ
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply] at a
    have b : ∫ ξ, 𝓕 (φ : E n → ℂ) ξ • D ξ = ∫ x, φ x • 𝓕 D x := by
      have b0 := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (μ := (volume : Measure (E n))) (ν := (volume : Measure (E n)))
        (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (L := innerₗ (E n))
        Real.continuous_fourierChar continuous_inner φ.integrable h1
      rw [flip_innerₗ] at b0
      exact b0
    calc ∫ x, g x • (𝓕 F : Lp ℂ 2 (volume : Measure (E n))) x
        = ∫ x, φ x • (𝓕 F : Lp ℂ 2 (volume : Measure (E n))) x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [hφ, Complex.real_smul, smul_eq_mul]
      _ = ∫ x, (𝓕 φ) x • F x := a.symm
      _ = ∫ x, 𝓕 (φ : E n → ℂ) x • D x := by
          refine integral_congr_ae (hFD.mono fun x hx ↦ ?_)
          show (𝓕 φ) x • F x = 𝓕 (φ : E n → ℂ) x • D x
          rw [hx, SchwartzMap.fourier_coe]
      _ = ∫ x, φ x • 𝓕 D x := b
      _ = ∫ x, g x • 𝓕 D x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [hφ, Complex.real_smul, smul_eq_mul]
  have hn : eLpNorm ((𝓕 F : Lp ℂ 2 (volume : Measure (E n))) : E n → ℂ) 2 volume =
      eLpNorm (F : E n → ℂ) 2 volume := by
    refine (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).1 ?_
    rw [← Lp.norm_def, ← Lp.norm_def]
    exact Lp.norm_fourier_eq F
  rw [sm_l2 D h1.aestronglyMeasurable, sm_l2 (𝓕 D) (sm_fcont D h1).aestronglyMeasurable,
    ← eLpNorm_congr_ae hae, hn, eLpNorm_congr_ae hFD]

/-- The angular character. -/
private noncomputable def sm_c {n : ℕ} (v τ : E n) : ℂ :=
  Complex.exp (-((inner ℝ v τ : ℝ) : ℂ) * Complex.I)

private theorem sm_c_norm {n : ℕ} (v τ : E n) : ‖sm_c v τ‖ = 1 := sm_norm_exp _

private theorem sm_c_meas {n : ℕ} (τ : E n) : Measurable fun v : E n ↦ sm_c v τ := by
  have h : Continuous fun v : E n ↦ (inner ℝ v τ : ℝ) := by fun_prop
  exact (Complex.continuous_exp.comp
    (((Complex.continuous_ofReal.comp h).neg).mul continuous_const)).measurable

private theorem sm_c_add {n : ℕ} (u v τ : E n) : sm_c (u + v) τ = sm_c u τ * sm_c v τ := by
  unfold sm_c
  rw [← Complex.exp_add, inner_add_left]
  congr 1
  push_cast
  ring

open FourierTransform in
/-- Plancherel in the angular normalization. -/
private theorem sm_planch' (n : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ D : E n → ℂ, Integrable D →
    MemLp D 2 volume → ∫⁻ v, ENNReal.ofReal (‖D v‖ ^ 2) =
      ENNReal.ofReal κ * ∫⁻ τ, ENNReal.ofReal (‖∫ v, sm_c v τ * D v‖ ^ 2) := by
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨|((2 * Real.pi) ^ Module.finrank ℝ (E n))⁻¹|, abs_nonneg _, fun D h1 h2 ↦ ?_⟩
  have h3 : ∀ ξ : E n, 𝓕 D ξ = ∫ v, sm_c v ((2 * Real.pi) • ξ) * D v := by
    intro ξ
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    show Complex.exp _ • D v = sm_c v ((2 * Real.pi) • ξ) * D v
    unfold sm_c
    rw [smul_eq_mul, real_inner_smul_right]
    congr 2
    push_cast
    ring
  have h4 : ∀ τ : E n, ∫ v, sm_c v τ * D v = 𝓕 D ((2 * Real.pi)⁻¹ • τ) := by
    intro τ
    rw [h3, smul_inv_smul₀ h2π]
  have h5 : Measurable fun τ : E n ↦ ENNReal.ofReal (‖∫ v, sm_c v τ * D v‖ ^ 2) := by
    simp_rw [h4]
    exact (((sm_fcont D h1).comp (continuous_const_smul _)).measurable.norm.pow_const
      2).ennreal_ofReal
  rw [sm_planch D h1 h2]
  have h6 := lintegral_map (μ := (volume : Measure (E n))) h5
    (measurable_const_smul (2 * Real.pi))
  rw [Measure.map_addHaar_smul volume h2π, lintegral_smul_measure, smul_eq_mul] at h6
  rw [h6]
  exact lintegral_congr fun ξ ↦ by rw [h3]

/-! ### Mollification -/

private theorem sm_moll (n : ℕ) (ψ : SchwartzMap (E n) ℝ) (a : ℝ)
    (hψ : ∀ τ : E n, ‖τ‖ ≤ a → ∫ v, sm_c v τ * (ψ v : ℂ) = 1) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ g : E n → ℝ, Integrable g → (∃ B, ∀ v, |g v| ≤ B) →
      ∀ ρ : ℝ, 0 < ρ →
        ∫⁻ v, ENNReal.ofReal
          ((g v - ∫ v' : E n, ρ ^ (-(n : ℝ)) * ψ (ρ⁻¹ • (v - v')) * g v') ^ 2) ≤
        ENNReal.ofReal κ * ∫⁻ τ in {τ : E n | a / ρ ≤ ‖τ‖},
          ENNReal.ofReal (‖∫ v, sm_c v τ * (g v : ℂ)‖ ^ 2) := by
  obtain ⟨κ, hκ, hpl⟩ := sm_planch' n
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∫ v, ‖(ψ v : ℂ)‖ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨κ * (1 + P) ^ 2, by positivity, fun g hg ⟨B, hB⟩ ρ hρ ↦ ?_⟩
  -- the rescaled kernel
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : E n → ℝ, ∀ u, Ψ u = ρ ^ (-(n : ℝ)) * ψ (ρ⁻¹ • u) := ⟨_, fun _ ↦ rfl⟩
  have hΨi : Integrable Ψ := by
    have h1 : Ψ = fun u ↦ ρ ^ (-(n : ℝ)) * ψ (ρ⁻¹ • u) := funext hΨ
    rw [h1]
    exact (ψ.integrable.comp_smul (inv_ne_zero hρ.ne')).const_mul _
  obtain ⟨cv, hcv⟩ : ∃ cv : E n → ℝ, ∀ v, cv v = ∫ v', Ψ (v - v') * g v' := ⟨_, fun _ ↦ rfl⟩
  have hconv : Integrable (fun z : E n × E n ↦ Ψ (z.1 - z.2) * g z.2)
      ((volume : Measure (E n)).prod volume) := by
    have h1 := hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hΨi
    refine h1.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    show g z.2 * Ψ (z.1 - z.2) = Ψ (z.1 - z.2) * g z.2
    exact mul_comm _ _
  have hcvi : Integrable cv := by
    have h1 : cv = fun v ↦ ∫ v', Ψ (v - v') * g v' := funext hcv
    rw [h1]
    exact hconv.integral_prod_left
  have hcvb : ∀ v, ‖cv v‖ ≤ (∫ u, ‖Ψ u‖) * B := by
    intro v
    have h1 : ∫ v', ‖Ψ (v - v')‖ * B = (∫ u, ‖Ψ u‖) * B := by
      rw [integral_mul_const]
      congr 1
      exact integral_sub_left_eq_self (fun u ↦ ‖Ψ u‖) volume v
    rw [hcv, ← h1]
    refine norm_integral_le_of_norm_le ((hΨi.norm.comp_sub_left v).mul_const B)
      (Filter.Eventually.of_forall fun v' ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB v') (norm_nonneg _)
  -- the difference
  obtain ⟨D, hD⟩ : ∃ D : E n → ℂ, ∀ v, D v = (g v : ℂ) - (cv v : ℂ) := ⟨_, fun _ ↦ rfl⟩
  have hD' : D = fun v ↦ (g v : ℂ) - (cv v : ℂ) := funext hD
  have hgC : Integrable fun v ↦ (g v : ℂ) := hg.ofReal
  have hcC : Integrable fun v ↦ (cv v : ℂ) := hcvi.ofReal
  have hDi : Integrable D := by rw [hD']; exact hgC.sub hcC
  have hDb : ∀ v, ‖D v‖ ≤ B + (∫ u, ‖Ψ u‖) * B := by
    intro v
    rw [hD]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real]; exact hB v
    · rw [Complex.norm_real]; exact hcvb v
  have hD2 : MemLp D 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hDi.aestronglyMeasurable).2 ?_
    have h1 : Integrable fun v ↦ ‖D v‖ * ‖D v‖ :=
      hDi.norm.bdd_mul (c := B + (∫ u, ‖Ψ u‖) * B) hDi.aestronglyMeasurable.norm
        (Filter.Eventually.of_forall fun v ↦ by rw [norm_norm]; exact hDb v)
    refine h1.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    exact (sq ‖D v‖).symm
  -- its Fourier transform
  have hq : ∀ τ : E n, ∫ v, sm_c v τ * (Ψ v : ℂ) = ∫ v, sm_c v (ρ • τ) * (ψ v : ℂ) := by
    intro τ
    have h1 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E n))
      (fun u : E n ↦ sm_c u (ρ • τ) * (ψ u : ℂ)) hρ.le
    rw [finrank_euclideanSpace_fin] at h1
    have h2 : ∀ v : E n, sm_c v τ * (Ψ v : ℂ) =
        ((ρ ^ (-(n : ℝ)) : ℝ) : ℂ) * (sm_c (ρ⁻¹ • v) (ρ • τ) * (ψ (ρ⁻¹ • v) : ℂ)) := by
      intro v
      have h3 : sm_c (ρ⁻¹ • v) (ρ • τ) = sm_c v τ := by
        unfold sm_c
        rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hρ.ne']
      rw [h3, hΨ, Complex.ofReal_mul]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h2), integral_const_mul, h1,
      Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, Real.rpow_neg hρ.le, Real.rpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), Complex.ofReal_one, one_mul]
  have hcvF : ∀ τ : E n, ∫ v, sm_c v τ * (cv v : ℂ) =
      (∫ v, sm_c v (ρ • τ) * (ψ v : ℂ)) * ∫ v, sm_c v τ * (g v : ℂ) := by
    intro τ
    have h0 : Integrable (fun z : E n × E n ↦ ((Ψ (z.1 - z.2) * g z.2 : ℝ) : ℂ))
        ((volume : Measure (E n)).prod volume) := hconv.ofReal
    have h1 : Integrable (fun z : E n × E n ↦
        sm_c z.1 τ * ((Ψ (z.1 - z.2) * g z.2 : ℝ) : ℂ)) ((volume : Measure (E n)).prod volume) :=
      h0.bdd_mul (c := 1) ((sm_c_meas τ).comp measurable_fst).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ (sm_c_norm _ _).le)
    calc ∫ v, sm_c v τ * (cv v : ℂ)
        = ∫ v, ∫ v', sm_c v τ * ((Ψ (v - v') * g v' : ℝ) : ℂ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          show sm_c v τ * (cv v : ℂ) = ∫ v', sm_c v τ * ((Ψ (v - v') * g v' : ℝ) : ℂ)
          rw [integral_const_mul, integral_complex_ofReal, hcv]
      _ = ∫ v', ∫ v, sm_c v τ * ((Ψ (v - v') * g v' : ℝ) : ℂ) := integral_integral_swap h1
      _ = ∫ v', (∫ v, sm_c v (ρ • τ) * (ψ v : ℂ)) * (sm_c v' τ * (g v' : ℂ)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v' ↦ ?_)
          show ∫ v, sm_c v τ * ((Ψ (v - v') * g v' : ℝ) : ℂ) =
            (∫ v, sm_c v (ρ • τ) * (ψ v : ℂ)) * (sm_c v' τ * (g v' : ℂ))
          rw [← hq, ← integral_sub_right_eq_self (fun v ↦ sm_c v τ * (Ψ v : ℂ)) v',
            ← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          show sm_c v τ * ((Ψ (v - v') * g v' : ℝ) : ℂ) =
            sm_c (v - v') τ * (Ψ (v - v') : ℂ) * (sm_c v' τ * (g v' : ℂ))
          have h3 : sm_c v τ = sm_c (v - v') τ * sm_c v' τ := by
            rw [← sm_c_add, sub_add_cancel]
          rw [h3, Complex.ofReal_mul]
          ring
      _ = _ := integral_const_mul _ _
  have hDF : ∀ τ : E n, ∫ v, sm_c v τ * D v =
      (1 - ∫ v, sm_c v (ρ • τ) * (ψ v : ℂ)) * ∫ v, sm_c v τ * (g v : ℂ) := by
    intro τ
    have i1 : Integrable fun v ↦ sm_c v τ * (g v : ℂ) :=
      hgC.bdd_mul (c := 1) (sm_c_meas τ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ (sm_c_norm _ _).le)
    have i2 : Integrable fun v ↦ sm_c v τ * (cv v : ℂ) :=
      hcC.bdd_mul (c := 1) (sm_c_meas τ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ (sm_c_norm _ _).le)
    have h1 : ∀ v, sm_c v τ * D v = sm_c v τ * (g v : ℂ) - sm_c v τ * (cv v : ℂ) := by
      intro v
      rw [hD, mul_sub]
    rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_sub i1 i2, hcvF, sub_mul,
      one_mul]
  have hqb : ∀ τ : E n, ‖1 - ∫ v, sm_c v (ρ • τ) * (ψ v : ℂ)‖ ≤ 1 + P := by
    intro τ
    refine (norm_sub_le _ _).trans (add_le_add norm_one.le ?_)
    rw [hP]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    show ‖sm_c v (ρ • τ) * (ψ v : ℂ)‖ = ‖(ψ v : ℂ)‖
    rw [norm_mul, sm_c_norm, one_mul]
  have hSm : MeasurableSet {τ : E n | a / ρ ≤ ‖τ‖} :=
    measurableSet_le measurable_const measurable_norm
  have hleft : ∫⁻ v, ENNReal.ofReal
      ((g v - ∫ v' : E n, ρ ^ (-(n : ℝ)) * ψ (ρ⁻¹ • (v - v')) * g v') ^ 2) =
      ∫⁻ v, ENNReal.ofReal (‖D v‖ ^ 2) := by
    refine lintegral_congr fun v ↦ ?_
    have h1 : ∫ v' : E n, ρ ^ (-(n : ℝ)) * ψ (ρ⁻¹ • (v - v')) * g v' = cv v := by
      rw [hcv]
      exact integral_congr_ae (Filter.Eventually.of_forall fun v' ↦ by
        show ρ ^ (-(n : ℝ)) * ψ (ρ⁻¹ • (v - v')) * g v' = Ψ (v - v') * g v'
        rw [hΨ])
    rw [h1, hD, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hleft, hpl D hDi hD2, ENNReal.ofReal_mul hκ, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hSm]
  refine lintegral_mono fun τ ↦ ?_
  by_cases hτ : τ ∈ {τ : E n | a / ρ ≤ ‖τ‖}
  · rw [indicator_of_mem hτ, ← ENNReal.ofReal_mul (sq_nonneg (1 + P))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hDF, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hqb τ) 2)
      (sq_nonneg _)
  · have h1 : ‖τ‖ < a / ρ := not_le.1 hτ
    have h2 : ‖ρ • τ‖ ≤ a := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_comm]
      exact ((lt_div_iff₀ hρ).1 h1).le
    have h3 : ENNReal.ofReal (‖∫ v, sm_c v τ * D v‖ ^ 2) = 0 := by
      rw [hDF, hψ _ h2, sub_self, zero_mul, norm_zero]
      simp
    show ENNReal.ofReal (‖∫ v, sm_c v τ * D v‖ ^ 2) ≤ _
    rw [h3]
    exact bot_le

/-- The slope integral of a bounded function on the box is bounded. -/
private theorem sm_slope_bdd (f : Mat (l + 1) m → ℝ)
    (h0 : ∀ A, A ∉ box (l + 1) m 1 → f A = 0) (B : ℝ) (hB : ∀ A, |f A| ≤ B) (w : E l)
    (v : E m) :
    |∫ C : Mat l m, f (joinA w v C)| ≤ B * (volume : Measure (Mat l m)).real (box l m 1) := by
  have h1 : ∀ C : Mat l m, C ∉ box l m 1 → f (joinA w v C) = 0 := by
    intro C hC
    refine h0 _ fun h2 ↦ hC fun i j ↦ ?_
    have h3 : |joinA w v C i j.succ| ≤ 1 := h2 i j.succ
    exact h3
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (sm_box_lt l m) fun C _ ↦ hB _

/-- The angular sampling estimate (7.2) after Plancherel in the slope variable. -/
theorem sampling (l m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : Mat (l + 1) m → ℂ, Measurable f → (∀ A, A ∉ box (l + 1) m 1 → f A = 0) →
      (∃ B, ∀ A, ‖f A‖ ≤ B) → ∀ U : ℝ, 1 ≤ U →
        ∫⁻ w in wbox l, ∫⁻ τ in {τ : E m | U ≤ ‖τ‖ ∧ ‖τ‖ ≤ 2 * U},
          ENNReal.ofReal (‖∫ v, Complex.exp (-(inner ℝ v τ : ℝ) * Complex.I) * slopeInt f w v‖ ^ 2) ≤
            ENNReal.ofReal (C * U ^ (-(l : ℝ)) * ∫ A, ‖f A‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := sm_tail l m
  refine ⟨C, hC, fun f hf h0 hB U hU ↦ ?_⟩
  refine LE.le.trans ?_ (h f hf h0 hB U (zero_lt_one.trans_le hU))
  refine lintegral_mono fun w ↦ ?_
  obtain ⟨B, hB⟩ := hB
  have h1 : ∀ τ : E m, ENNReal.ofReal
      (‖∫ v, Complex.exp (-(inner ℝ v τ : ℝ) * Complex.I) * slopeInt f w v‖ ^ 2) =
      ENNReal.ofReal (‖∫ A, sm_e (w, τ) A * f A‖ ^ 2) := by
    intro τ
    rw [sm_fourier f hf h0 B hB w τ]
  refine le_trans (le_of_eq (lintegral_congr h1)) ?_
  exact lintegral_mono_set fun τ hτ ↦ hτ.1

/-- Consequence for a mollification in the slope variable at scale `ρ`, as in (8.4). The kernel is
any Schwartz function whose Fourier transform is one near zero. -/
theorem sampling_mollify (l m : ℕ) (hl : 1 ≤ l) (ψ : SchwartzMap (E m) ℝ) (a : ℝ) (ha : 0 < a)
    (hψ : ∀ τ : E m, ‖τ‖ ≤ a → ∫ v, Complex.exp (-(inner ℝ v τ : ℝ) * Complex.I) * (ψ v : ℂ) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : Mat (l + 1) m → ℝ, Measurable f → (∀ A, A ∉ box (l + 1) m 1 → f A = 0) →
      (∃ B, ∀ A, |f A| ≤ B) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        ∫⁻ w in wbox l, ∫⁻ v, ENNReal.ofReal
          ((((∫ B : Mat l m, f (joinA w v B)) - ∫ v' : E m, ρ ^ (-(m : ℝ)) * ψ (ρ⁻¹ • (v - v')) *
              ∫ B : Mat l m, f (joinA w v' B))) ^ 2) ≤
            ENNReal.ofReal (C * ρ ^ (l : ℝ) * ∫ A, f A ^ 2) := by
  obtain ⟨C, hC, h⟩ := sm_tail l m
  obtain ⟨κ, hκ, hmo⟩ := sm_moll m ψ a hψ
  have hal : 0 ≤ a ^ (-(l : ℝ)) := Real.rpow_nonneg ha.le _
  refine ⟨κ * (C * a ^ (-(l : ℝ))), by positivity, ?_⟩
  intro f hf h0 ⟨B, hB⟩ ρ hρ _
  have hfC : Measurable fun A ↦ (f A : ℂ) := Complex.measurable_ofReal.comp hf
  have h0C : ∀ A, A ∉ box (l + 1) m 1 → (f A : ℂ) = 0 := by
    intro A hA
    rw [h0 A hA, Complex.ofReal_zero]
  have hBC : ∀ A, ‖(f A : ℂ)‖ ≤ B := by
    intro A
    rw [Complex.norm_real]
    exact hB A
  have hfi : Integrable f := sm_int f hf.aestronglyMeasurable h0 B hB
  have h1 := h (fun A ↦ (f A : ℂ)) hfC h0C ⟨B, hBC⟩ (a / ρ) (div_pos ha hρ)
  have h2 : ∀ w : E l, ∫⁻ v, ENNReal.ofReal
          ((((∫ B : Mat l m, f (joinA w v B)) - ∫ v' : E m, ρ ^ (-(m : ℝ)) * ψ (ρ⁻¹ • (v - v')) *
              ∫ B : Mat l m, f (joinA w v' B))) ^ 2) ≤
      ENNReal.ofReal κ * ∫⁻ τ in {τ : E m | a / ρ ≤ ‖τ‖},
        ENNReal.ofReal (‖∫ A, sm_e (w, τ) A * (f A : ℂ)‖ ^ 2) := by
    intro w
    have h3 := hmo (fun v ↦ ∫ C : Mat l m, f (joinA w v C))
      (sm_join_int w f hfi).integral_prod_left
      ⟨_, fun v ↦ sm_slope_bdd f h0 B hB w v⟩ ρ hρ
    refine h3.trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun τ ↦ ?_
    refine Eq.trans ?_ (congrArg (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2))
      (sm_fourier (fun A ↦ (f A : ℂ)) hfC h0C B hBC w τ))
    refine congrArg (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)) ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    show sm_c v τ * ((∫ C : Mat l m, f (joinA w v C) : ℝ) : ℂ) =
      Complex.exp (-(inner ℝ v τ : ℝ) * Complex.I) * slopeInt (fun A ↦ (f A : ℂ)) w v
    have h9 : slopeInt (fun A ↦ (f A : ℂ)) w v =
        ((∫ C : Mat l m, f (joinA w v C) : ℝ) : ℂ) := integral_complex_ofReal
    rw [h9]
    rfl
  refine (lintegral_mono fun w ↦ h2 w).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hκ]
  congr 1
  have h4 : (a / ρ) ^ (-(l : ℝ)) = a ^ (-(l : ℝ)) * ρ ^ (l : ℝ) := by
    rw [Real.div_rpow ha.le hρ.le, Real.rpow_neg hρ.le, div_inv_eq_mul]
  have h5 : ∫ A, ‖(f A : ℂ)‖ ^ 2 = ∫ A, f A ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    show ‖(f A : ℂ)‖ ^ 2 = f A ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h4, h5]
  ring

end KPlane
