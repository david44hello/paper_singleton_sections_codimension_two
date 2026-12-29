-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Chart

/-!
# Averaging the source over matrices

For fixed frequency the matrix is integrated through its dot products with the frequency.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-! ### Scalar inequalities -/

private lemma sa_poly_exp (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y → y ^ n * Real.exp (-(ε * y ^ 2)) ≤ C := by
  refine ⟨1 + (n.factorial : ℝ) / ε ^ n, by positivity, fun y hy => ?_⟩
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have h0 : 0 ≤ ε * y ^ 2 := by positivity
  have h1 : y ^ n ≤ 1 + (y ^ 2) ^ n := by
    have e : (y ^ 2) ^ n = (y ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e]
    nlinarith [sq_nonneg (y ^ n - 1), sq_nonneg (y ^ n)]
  have h2 : (ε * y ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (ε * y ^ 2) :=
    Real.pow_div_factorial_le_exp _ h0 n
  have he := Real.exp_pos (ε * y ^ 2)
  have h3 : (y ^ 2) ^ n * Real.exp (-(ε * y ^ 2)) ≤ (n.factorial : ℝ) / ε ^ n := by
    have h4 : (ε * y ^ 2) ^ n ≤ Real.exp (ε * y ^ 2) * (n.factorial : ℝ) := (div_le_iff₀ hf).1 h2
    rw [le_div_iff₀ (by positivity), Real.exp_neg]
    calc (y ^ 2) ^ n * (Real.exp (ε * y ^ 2))⁻¹ * ε ^ n
        = (ε * y ^ 2) ^ n * (Real.exp (ε * y ^ 2))⁻¹ := by rw [mul_pow ε]; ring
      _ ≤ Real.exp (ε * y ^ 2) * (n.factorial : ℝ) * (Real.exp (ε * y ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right h4 (inv_nonneg.2 he.le)
      _ = (n.factorial : ℝ) := by field_simp
  have h5 : Real.exp (-(ε * y ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  calc y ^ n * Real.exp (-(ε * y ^ 2))
      ≤ (1 + (y ^ 2) ^ n) * Real.exp (-(ε * y ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(ε * y ^ 2)) + (y ^ 2) ^ n * Real.exp (-(ε * y ^ 2)) := by ring
    _ ≤ 1 + (n.factorial : ℝ) / ε ^ n := add_le_add h5 h3

private lemma sa_weight (k M : ℕ) (hM : k ≤ 4 * M) {δ D : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x u : ℝ, 0 ≤ t → 0 ≤ x → u ≤ D * x ^ 2 →
      (t ^ 2 * x ^ 2) ^ (2 * M) * Real.exp (-δ * (t ^ 2 * x ^ 2) / 2) ≤
        C * (t ^ k * x ^ k) * Real.exp (-(δ / (4 * (1 + D)) * t ^ 2) * (u + x ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := sa_poly_exp (4 * M - k) (ε := δ / 4) (by positivity)
  refine ⟨C, hC0, fun t x u ht hx hu => ?_⟩
  have e : (t ^ 2 * x ^ 2) ^ (2 * M) = (t * x) ^ (4 * M - k) * (t ^ k * x ^ k) := by
    rw [← mul_pow t x 2, ← mul_pow t x k, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hq : δ / (4 * (1 + D)) * (1 + D) = δ / 4 := by
    have : (1 + D) ≠ 0 := by positivity
    field_simp
  have hq0 : 0 ≤ δ / (4 * (1 + D)) := by positivity
  generalize δ / (4 * (1 + D)) = q at hq hq0 ⊢
  have h1 : q * t ^ 2 * (u + x ^ 2) ≤ δ / 4 * (t * x) ^ 2 := by
    calc q * t ^ 2 * (u + x ^ 2) ≤ q * t ^ 2 * ((1 + D) * x ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = q * (1 + D) * (t * x) ^ 2 := by ring
      _ = δ / 4 * (t * x) ^ 2 := by rw [hq]
  have h2 : Real.exp (-δ * (t ^ 2 * x ^ 2) / 2) ≤
      Real.exp (-(δ / 4 * (t * x) ^ 2)) * Real.exp (-(q * t ^ 2) * (u + x ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have e2 : t ^ 2 * x ^ 2 = (t * x) ^ 2 := by ring
    have e3 : -(q * t ^ 2) * (u + x ^ 2) = -(q * t ^ 2 * (u + x ^ 2)) := by ring
    rw [e2, e3]
    linarith
  have hy : 0 ≤ t * x := mul_nonneg ht hx
  have hp : 0 ≤ t ^ k * x ^ k := by positivity
  rw [e]
  calc (t * x) ^ (4 * M - k) * (t ^ k * x ^ k) * Real.exp (-δ * (t ^ 2 * x ^ 2) / 2)
      ≤ (t * x) ^ (4 * M - k) * (t ^ k * x ^ k) *
          (Real.exp (-(δ / 4 * (t * x) ^ 2)) * Real.exp (-(q * t ^ 2) * (u + x ^ 2))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (t * x) ^ (4 * M - k) * Real.exp (-(δ / 4 * (t * x) ^ 2)) *
          ((t ^ k * x ^ k) * Real.exp (-(q * t ^ 2) * (u + x ^ 2))) := by ring
    _ ≤ C * ((t ^ k * x ^ k) * Real.exp (-(q * t ^ 2) * (u + x ^ 2))) :=
        mul_le_mul_of_nonneg_right (hC _ hy) (mul_nonneg hp (Real.exp_pos _).le)
    _ = C * (t ^ k * x ^ k) * Real.exp (-(q * t ^ 2) * (u + x ^ 2)) := by ring

private lemma sa_ennreal {v x I R : ℝ≥0∞} (hv0 : v ≠ 0) (hvt : v ≠ ∞) (h : x * v * I ≤ R) :
    x * I ≤ v⁻¹ * R := by
  have hv : v⁻¹ * v = 1 := ENNReal.inv_mul_cancel hv0 hvt
  calc x * I = (v⁻¹ * v) * (x * I) := by rw [hv, one_mul]
    _ = v⁻¹ * (x * v * I) := by
        rw [mul_assoc, mul_comm x v, mul_assoc]
    _ ≤ v⁻¹ * R := mul_le_mul' le_rfl h

private lemma sa_scale (n : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (Real.pi / (a * t ^ 2)) ^ ((n : ℝ) / 2) =
      (Real.pi / a) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ)) := by
  have hpi := Real.pi_pos
  have e : Real.pi / (a * t ^ 2) = Real.pi / a * (t ^ 2)⁻¹ := by
    field_simp
  have e2 : ((t ^ 2 : ℝ)⁻¹) ^ ((n : ℝ) / 2) = t ^ (-(n : ℝ)) := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg ht.le, ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht.le]
    congr 2
    push_cast
    ring
  rw [e, Real.mul_rpow (by positivity) (by positivity), e2]

private lemma sa_coord {n : ℕ} (x : E n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have h : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq h (norm_nonneg _)

/-! ### The map `A ↦ -Aᵀ ξ` and the change of variables

The change of variables uses only translation invariance: moving `A` by a matrix `B a` with entries
at most one moves `-Aᵀ ξ` by `a`, for every `a` in the ball of radius `‖ξ‖`. -/

private noncomputable def lT (A : Fin m → Fin k → ℝ) (ξ : E m) : E k :=
  WithLp.toLp 2 (fun j => -∑ i, A i j * ξ i)

private lemma lT_apply (A : Fin m → Fin k → ℝ) (ξ : E m) (j : Fin k) :
    lT A ξ j = -∑ i, A i j * ξ i := rfl

private lemma continuous_lT :
    Continuous fun p : (Fin m → Fin k → ℝ) × E m => lT p.1 p.2 := by
  unfold lT
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  suffices h : Continuous fun p : (Fin m → Fin k → ℝ) × E m => ∑ i, p.1 i j * p.2 i from h.neg
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous fun p : (Fin m → Fin k → ℝ) × E m => p.1 i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have h2 : Continuous fun p : (Fin m → Fin k → ℝ) × E m => p.2 i :=
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  exact h1.mul h2

private lemma lT_norm_sq_le {b : ℝ} (hb : 0 ≤ b) {A : Fin m → Fin k → ℝ}
    (hA : A ∈ Metric.closedBall (0 : Fin m → Fin k → ℝ) b) (ξ : E m) :
    ‖lT A ξ‖ ^ 2 ≤ ((k : ℝ) * ((m : ℝ) * b) ^ 2) * ‖ξ‖ ^ 2 := by
  have hA' : ‖A‖ ≤ b := mem_closedBall_zero_iff.1 hA
  have hent : ∀ i j, |A i j| ≤ b := fun i j =>
    ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)).trans hA'
  have hc : ∀ j, (lT A ξ j) ^ 2 ≤ ((m : ℝ) * b * ‖ξ‖) ^ 2 := by
    intro j
    have h : |lT A ξ j| ≤ (m : ℝ) * b * ‖ξ‖ := by
      rw [lT_apply, abs_neg]
      calc |∑ i, A i j * ξ i| ≤ ∑ i, |A i j * ξ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, b * ‖ξ‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hent i j) (sa_coord ξ i) (abs_nonneg _) hb
        _ = (m : ℝ) * b * ‖ξ‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs] at h'
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ j, (lT A ξ j) ^ 2 ≤ ∑ _j : Fin k, ((m : ℝ) * b * ‖ξ‖) ^ 2 :=
        Finset.sum_le_sum fun j _ => hc j
    _ = ((k : ℝ) * ((m : ℝ) * b) ^ 2) * ‖ξ‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma sa_avg (b r : ℝ) (L : (Fin m → Fin k → ℝ) → E k) (hL : Measurable L)
    (B : E k → (Fin m → Fin k → ℝ)) (hLB : ∀ A a, L (A + B a) = L A + a)
    (hB : ∀ a ∈ Metric.closedBall (0 : E k) r, ‖B a‖ ≤ 1)
    (h : E k → ℝ≥0∞) (hh : Measurable h) :
    volume (Metric.closedBall (0 : E k) r) *
        ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b, h (L A) ≤
      volume (Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1)) * ∫⁻ η, h η := by
  have key : ∀ a ∈ Metric.closedBall (0 : E k) r,
      ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b, h (L A) ≤
        ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1), h (L A + a) := by
    intro a ha
    calc ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b, h (L A)
        = ∫⁻ A, (Metric.closedBall (0 : Fin m → Fin k → ℝ) b).indicator
            (fun A => h (L A)) A := (lintegral_indicator measurableSet_closedBall _).symm
      _ = ∫⁻ A, (Metric.closedBall (0 : Fin m → Fin k → ℝ) b).indicator
            (fun A => h (L A)) (A + B a) := (lintegral_add_right_eq_self _ (B a)).symm
      _ ≤ ∫⁻ A, (Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1)).indicator
            (fun A => h (L A + a)) A := by
          refine lintegral_mono fun A => ?_
          by_cases hA : A + B a ∈ Metric.closedBall (0 : Fin m → Fin k → ℝ) b
          · have hA' : A ∈ Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1) := by
              rw [mem_closedBall_zero_iff] at hA ⊢
              calc ‖A‖ = ‖(A + B a) - B a‖ := by rw [add_sub_cancel_right]
                _ ≤ ‖A + B a‖ + ‖B a‖ := norm_sub_le _ _
                _ ≤ b + 1 := add_le_add hA (hB a ha)
            have e1 : (Metric.closedBall (0 : Fin m → Fin k → ℝ) b).indicator
                (fun A => h (L A)) (A + B a) = h (L A + a) := by
              rw [Set.indicator_of_mem hA, hLB]
            have e2 : (Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1)).indicator
                (fun A => h (L A + a)) A = h (L A + a) := by
              rw [Set.indicator_of_mem hA']
            exact e1.le.trans e2.ge
          · have e1 : (Metric.closedBall (0 : Fin m → Fin k → ℝ) b).indicator
                (fun A => h (L A)) (A + B a) = 0 := Set.indicator_of_notMem hA _
            exact e1.le.trans bot_le
      _ = ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1), h (L A + a) :=
          lintegral_indicator measurableSet_closedBall _
  have hmeas : Measurable fun p : E k × (Fin m → Fin k → ℝ) => h (L p.2 + p.1) :=
    hh.comp ((hL.comp measurable_snd).add measurable_fst)
  calc volume (Metric.closedBall (0 : E k) r) *
        ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b, h (L A)
      = ∫⁻ _a in Metric.closedBall (0 : E k) r,
          ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b, h (L A) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ a in Metric.closedBall (0 : E k) r,
          ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1), h (L A + a) :=
        setLIntegral_mono' measurableSet_closedBall key
    _ ≤ ∫⁻ a, ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1), h (L A + a) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1), ∫⁻ a, h (L A + a) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ _A in Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1), ∫⁻ η, h η :=
        lintegral_congr fun A => lintegral_add_left_eq_self h (L A)
    _ = volume (Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1)) * ∫⁻ η, h η := by
        rw [setLIntegral_const, mul_comm]

private lemma sa_shift {ξ : E m} (hξ : ξ ≠ 0) (A : Fin m → Fin k → ℝ) (a : E k) :
    lT (A + fun i j => -(ξ i * a j / ‖ξ‖ ^ 2)) ξ = lT A ξ + a := by
  have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  have hs : ∑ i, (ξ i) ^ 2 = ‖ξ‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq ξ).symm
  ext j
  have e : ∑ i, (A i j + -(ξ i * a j / ‖ξ‖ ^ 2)) * ξ i =
      ∑ i, A i j * ξ i - a j / ‖ξ‖ ^ 2 * ∑ i, (ξ i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  change -∑ i, (A i j + -(ξ i * a j / ‖ξ‖ ^ 2)) * ξ i = -∑ i, A i j * ξ i + a j
  rw [e, hs, div_mul_cancel₀ _ hn]
  ring

private lemma sa_shift_norm {ξ : E m} (hξ : ξ ≠ 0) (a : E k)
    (ha : a ∈ Metric.closedBall (0 : E k) ‖ξ‖) :
    ‖(fun i j => -(ξ i * a j / ‖ξ‖ ^ 2) : Fin m → Fin k → ℝ)‖ ≤ 1 := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have ha' : ‖a‖ ≤ ‖ξ‖ := mem_closedBall_zero_iff.1 ha
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖ξ‖),
    div_le_one (by positivity), sq]
  exact mul_le_mul (sa_coord ξ i) ((sa_coord a j).trans ha') (abs_nonneg _) (norm_nonneg _)

private lemma sa_change (hk : 1 ≤ k) (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ξ : E m) (h : E k → ℝ≥0∞), Measurable h →
      ENNReal.ofReal (‖ξ‖ ^ k) *
          ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b, h (lT A ξ) ≤
        ENNReal.ofReal K * ∫⁻ η, h η := by
  have hv0 : volume (Metric.closedBall (0 : E k) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos volume (0 : E k) one_pos).ne'
  have hvt : volume (Metric.closedBall (0 : E k) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have hVt : volume (Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1)) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  refine ⟨((volume (Metric.closedBall (0 : E k) 1))⁻¹ *
    volume (Metric.closedBall (0 : Fin m → Fin k → ℝ) (b + 1))).toReal,
    ENNReal.toReal_nonneg, fun ξ h hh => ?_⟩
  rcases eq_or_ne ξ 0 with hξ | hξ
  · have h0 : ‖ξ‖ ^ k = 0 := by rw [hξ, norm_zero, zero_pow (by omega)]
    rw [h0, ENNReal.ofReal_zero, zero_mul]
    exact bot_le
  · have hLm : Measurable fun A : Fin m → Fin k → ℝ => lT A ξ :=
      (continuous_lT.comp (continuous_id.prodMk continuous_const)).measurable
    have h1 := sa_avg b ‖ξ‖ (fun A => lT A ξ) hLm (fun a i j => -(ξ i * a j / ‖ξ‖ ^ 2))
      (fun A a => sa_shift hξ A a) (fun a ha => sa_shift_norm hξ a ha) h hh
    rw [Measure.addHaar_closedBall' volume (0 : E k) (norm_nonneg ξ),
      finrank_euclideanSpace_fin] at h1
    rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hv0) hVt), mul_assoc]
    exact sa_ennreal hv0 hvt h1

/-! ### The joint Fourier transform and its Gaussian energy -/

private noncomputable def sPhi (μ : Measure (Z k m)) (p : E k × E m) : ℂ :=
  ∫ z : Z k m, Complex.exp (((inner ℝ z.1 p.1 + inner ℝ z.2 p.2 : ℝ) : ℂ) * Complex.I) ∂μ

private lemma sa_inner (A : Fin m → Fin k → ℝ) (z : Z k m) (ξ : E m) :
    inner ℝ (PA (k := k) (m := m) A z) ξ = inner ℝ z.1 (lT A ξ) + inner ℝ z.2 ξ := by
  have e1 : inner ℝ (Matrix.toEuclideanLin (A : Mat k m) z.1) ξ =
      ∑ i, (∑ j, A i j * z.1 j) * ξ i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  have e2 : inner ℝ z.1 (lT A ξ) = -∑ i, (∑ j, A i j * z.1 j) * ξ i := by
    rw [PiLp.inner_apply]
    have e3 : ∀ j, inner ℝ (z.1 j) (lT A ξ j) = -∑ i, A i j * z.1 j * ξ i := by
      intro j
      rw [RCLike.inner_apply, conj_trivial, lT_apply, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_congr rfl fun j _ => e3 j, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  unfold PA
  rw [inner_sub_left, e1, e2]
  ring

private lemma continuous_PA (A : Fin m → Fin k → ℝ) :
    Continuous (PA (k := k) (m := m) A) := by
  unfold PA
  exact continuous_snd.sub
    ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin (A : Mat k m))).comp
      continuous_fst)

private lemma charFun_PA (μ : Measure (Z k m)) (A : Fin m → Fin k → ℝ) (ξ : E m) :
    charFun (μ.map (PA (k := k) (m := m) A)) ξ = sPhi μ (lT A ξ, ξ) := by
  have hc : Continuous fun x : E m => Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  rw [charFun_apply, integral_map (continuous_PA A).measurable.aemeasurable
    hc.aestronglyMeasurable]
  unfold sPhi
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [sa_inner]

private lemma measurable_sPhi (μ : Measure (Z k m)) [IsFiniteMeasure μ] :
    Measurable (sPhi μ) := by
  have hc : Continuous fun q : (E k × E m) × Z k m =>
      Complex.exp (((inner ℝ q.2.1 q.1.1 + inner ℝ q.2.2 q.1.2 : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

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
    first
      | ring1
      | field_simp
  rw [e1, e2]
  exact neg_le_neg h1

/-! ### The estimate -/

private lemma sa_ofReal_integral_le {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  by_cases h : Integrable f ν
  · exact (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ hf)).le
  · rw [integral_undef h, ENNReal.ofReal_zero]
    exact bot_le

private lemma sa_final {C₁ K P Q t e g : ℝ} (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (ht : 0 < t) (heg : e ≤ g) :
    C₁ * t ^ k * (K * (P * t ^ (-(k : ℝ)) * (Q * t ^ (-(m : ℝ))) * e)) ≤
      C₁ * K * (P * Q) * t ^ (-(m : ℝ)) * g := by
  have h1 : t ^ k * t ^ (-(k : ℝ)) = 1 := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast]
    exact mul_inv_cancel₀ (pow_ne_zero _ ht.ne')
  have h2 : 0 ≤ t ^ (-(m : ℝ)) := Real.rpow_nonneg ht.le _
  calc C₁ * t ^ k * (K * (P * t ^ (-(k : ℝ)) * (Q * t ^ (-(m : ℝ))) * e))
      = (t ^ k * t ^ (-(k : ℝ))) * (C₁ * K * (P * Q) * t ^ (-(m : ℝ)) * e) := by ring
    _ = C₁ * K * (P * Q) * t ^ (-(m : ℝ)) * e := by rw [h1, one_mul]
    _ ≤ C₁ * K * (P * Q) * t ^ (-(m : ℝ)) * g :=
        mul_le_mul_of_nonneg_left heg (by positivity)

private lemma sa_main (hk : 1 ≤ k) (M : ℕ) (hM : k ≤ 4 * M) (b : ℝ) (hb : 0 < b) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (t : ℝ), 0 < t →
      ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b,
          ENNReal.ofReal (SE M t (μ.map (PA (k := k) (m := m) A))) ≤
        ENNReal.ofReal (C * t ^ (-(m : ℝ)) * gZ c t μ) := by
  have hpi := Real.pi_pos
  have hδ : (0 : ℝ) < (4 : ℝ)⁻¹ ^ M := by positivity
  have hD : (0 : ℝ) ≤ (k : ℝ) * ((m : ℝ) * b) ^ 2 := by positivity
  obtain ⟨C₁, hC₁, hw⟩ := sa_weight k M hM hδ hD
  obtain ⟨K, hK, hch⟩ := sa_change (k := k) (m := m) hk b
  have ha₀ : 0 < (4 : ℝ)⁻¹ ^ M / (4 * (1 + (k : ℝ) * ((m : ℝ) * b) ^ 2)) := by positivity
  generalize (4 : ℝ)⁻¹ ^ M / (4 * (1 + (k : ℝ) * ((m : ℝ) * b) ^ 2)) = a₀ at hw ha₀
  refine ⟨C₁ * K * ((Real.pi / a₀) ^ ((k : ℝ) / 2) * (Real.pi / a₀) ^ ((m : ℝ) / 2)),
    1 / (4 * a₀), by positivity, by positivity, fun μ _ t ht => ?_⟩
  have ha : 0 < a₀ * t ^ 2 := by positivity
  -- the weighted square of the joint transform
  obtain ⟨H, hH⟩ : ∃ H : E k × E m → ℝ≥0∞,
      ∀ p, H p = ENNReal.ofReal (‖sPhi μ p‖ ^ 2 * gw (a₀ * t ^ 2) p) := ⟨_, fun _ => rfl⟩
  have hHm : Measurable H := by
    rw [funext hH]
    exact (((measurable_sPhi μ).norm.pow_const 2).mul
      (continuous_gw _).measurable).ennreal_ofReal
  -- pointwise bound
  have hpt : ∀ A ∈ Metric.closedBall (0 : Fin m → Fin k → ℝ) b, ∀ ξ : E m,
      ENNReal.ofReal (‖charFun (μ.map (PA (k := k) (m := m) A)) ξ‖ ^ 2 *
          (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
          Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) ≤
        ENNReal.ofReal (C₁ * t ^ k) * (ENNReal.ofReal (‖ξ‖ ^ k) * H (lT A ξ, ξ)) := by
    intro A hA ξ
    rw [hH, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      charFun_PA]
    refine ENNReal.ofReal_le_ofReal ?_
    have w := hw t ‖ξ‖ (‖lT A ξ‖ ^ 2) ht.le (norm_nonneg _) (lT_norm_sq_le hb.le hA ξ)
    have w' := mul_le_mul_of_nonneg_left w (sq_nonneg ‖sPhi μ (lT A ξ, ξ)‖)
    have eg : gw (a₀ * t ^ 2) (lT A ξ, ξ) =
        Real.exp (-(a₀ * t ^ 2) * (‖lT A ξ‖ ^ 2 + ‖ξ‖ ^ 2)) := rfl
    rw [eg]
    calc _ = ‖sPhi μ (lT A ξ, ξ)‖ ^ 2 * ((t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
          Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by ring
      _ ≤ _ := w'
      _ = _ := by ring
  have hSE : ∀ A ∈ Metric.closedBall (0 : Fin m → Fin k → ℝ) b,
      ENNReal.ofReal (SE M t (μ.map (PA (k := k) (m := m) A))) ≤
        ∫⁻ ξ : E m, ENNReal.ofReal (C₁ * t ^ k) *
          (ENNReal.ofReal (‖ξ‖ ^ k) * H (lT A ξ, ξ)) := by
    intro A hA
    unfold SE
    refine (sa_ofReal_integral_le _ _ fun ξ => by positivity).trans ?_
    exact lintegral_mono fun ξ => hpt A hA ξ
  have hmeas : Measurable fun p : (Fin m → Fin k → ℝ) × E m =>
      ENNReal.ofReal (C₁ * t ^ k) * (ENNReal.ofReal (‖p.2‖ ^ k) * H (lT p.1 p.2, p.2)) :=
    ((measurable_snd.norm.pow_const k).ennreal_ofReal.mul
      (hHm.comp (continuous_lT.measurable.prodMk measurable_snd))).const_mul _
  calc ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b,
          ENNReal.ofReal (SE M t (μ.map (PA (k := k) (m := m) A)))
      ≤ ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b, ∫⁻ ξ : E m,
          ENNReal.ofReal (C₁ * t ^ k) * (ENNReal.ofReal (‖ξ‖ ^ k) * H (lT A ξ, ξ)) :=
        setLIntegral_mono' measurableSet_closedBall hSE
    _ = ∫⁻ ξ : E m, ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b,
          ENNReal.ofReal (C₁ * t ^ k) * (ENNReal.ofReal (‖ξ‖ ^ k) * H (lT A ξ, ξ)) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ ξ : E m, ENNReal.ofReal (C₁ * t ^ k) * (ENNReal.ofReal K * ∫⁻ η, H (η, ξ)) := by
        refine lintegral_mono fun ξ => ?_
        have e1 : ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b,
            ENNReal.ofReal (C₁ * t ^ k) * (ENNReal.ofReal (‖ξ‖ ^ k) * H (lT A ξ, ξ)) =
            ENNReal.ofReal (C₁ * t ^ k) * (ENNReal.ofReal (‖ξ‖ ^ k) *
              ∫⁻ A in Metric.closedBall (0 : Fin m → Fin k → ℝ) b, H (lT A ξ, ξ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine e1.le.trans (mul_le_mul' le_rfl ?_)
        exact hch ξ (fun η => H (η, ξ)) (hHm.comp (measurable_id.prodMk measurable_const))
    _ = ENNReal.ofReal (C₁ * t ^ k) * (ENNReal.ofReal K *
          ∫⁻ p, H p ∂((volume : Measure (E k)).prod (volume : Measure (E m)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_prod_symm _ hHm.aemeasurable]
    _ ≤ ENNReal.ofReal (C₁ * K * ((Real.pi / a₀) ^ ((k : ℝ) / 2) *
          (Real.pi / a₀) ^ ((m : ℝ) / 2)) * t ^ (-(m : ℝ)) * gZ (1 / (4 * a₀)) t μ) := by
        rw [lintegral_congr hH, sa_energy μ ha, ← ENNReal.ofReal_mul hK,
          ← ENNReal.ofReal_mul (by positivity), sa_scale k ha₀ ht, sa_scale m ha₀ ht]
        exact ENNReal.ofReal_le_ofReal
          (sa_final hC₁ hK (by positivity) (by positivity) ht (sa_energy_le μ ha₀ ht))

private lemma sa_box {b : ℝ} (hb : 0 ≤ b) :
    ({A | ∀ i j, |A i j| ≤ b} : Set (Fin m → Fin k → ℝ)) =
      Metric.closedBall (0 : Fin m → Fin k → ℝ) b := by
  ext A
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hb]
  change (∀ i j, |A i j| ≤ b) ↔ ∀ i, ‖A i‖ ≤ b
  constructor
  · intro h i
    refine (pi_norm_le_iff_of_nonneg hb).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact h i j
  · intro h i j
    have h2 := (pi_norm_le_iff_of_nonneg hb).1 (h i) j
    rwa [Real.norm_eq_abs] at h2

/-- The mean spectral energy of the projected source is bounded by its Gaussian pair energy. -/
theorem lintegral_SE_le (hk : 1 ≤ k) (hm : 1 ≤ m) (M : ℕ) (hM : k ≤ 4 * M) (b : ℝ) (hb : 0 < b) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (t : ℝ), 0 < t →
      ∫⁻ A in box k m b, ENNReal.ofReal (SE M t (μ.map (PA A))) ≤
        ENNReal.ofReal (C * t ^ (-(m : ℝ)) * gZ c t μ) := by
  obtain ⟨C, c, hC, hc, h⟩ := sa_main (k := k) (m := m) hk M hM b hb
  refine ⟨C, c, hC, hc, fun μ _ t ht => ?_⟩
  have h1 := h μ t ht
  rw [← sa_box hb.le] at h1
  exact h1

end KPlane
