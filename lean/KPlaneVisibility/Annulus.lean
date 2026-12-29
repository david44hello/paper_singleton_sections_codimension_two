-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Chart

/-!
# Gaussian pairings on the Fourier side

The Gaussian pairing is a Fourier integral, so finite differences over scales are bounded by Cauchy--Schwarz.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-! ### Finite differences -/

private lemma dop_shift (j : ℕ) : ∀ (a : ℕ → ℝ) (i : ℕ),
    dop j a i = dop j (fun l ↦ a (i + l)) 0 := by
  induction j with
  | zero => intro a i; simp [dop]
  | succ j ih =>
    intro a i
    simp only [dop]
    rw [ih a (i + 1), ih a i, ih (fun l ↦ a (i + l)) (0 + 1)]
    simp only [add_assoc, zero_add]

private lemma dop_sub (j : ℕ) (a b : ℕ → ℝ) : ∀ i : ℕ,
    dop j (fun l ↦ a l - b l) i = dop j a i - dop j b i := by
  induction j with
  | zero => intro i; simp [dop]
  | succ j ih => intro i; simp only [dop, ih]; ring

private lemma dop_const_mul (j : ℕ) (c : ℝ) (a : ℕ → ℝ) : ∀ i : ℕ,
    dop j (fun l ↦ c * a l) i = c * dop j a i := by
  induction j with
  | zero => intro i; simp [dop]
  | succ j ih => intro i; simp only [dop, ih]; ring

private lemma dop_sum (j : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) : ∀ i : ℕ,
    dop j (fun l ↦ ∑ n ∈ s, f n l) i = ∑ n ∈ s, dop j (fun l ↦ f n l) i := by
  induction j with
  | zero => intro i; simp [dop]
  | succ j ih =>
    intro i
    simp only [dop, ih, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma dop_geom (j : ℕ) (q : ℝ) : ∀ i : ℕ,
    dop j (fun l ↦ q ^ l) i = q ^ i * ∏ l ∈ Finset.range j, (q - (4 : ℝ)⁻¹ ^ l) := by
  induction j with
  | zero => intro i; simp [dop]
  | succ j ih =>
    intro i
    simp only [dop, ih, Finset.prod_range_succ]
    ring

private lemma quarter_pow (l : ℕ) : 0 ≤ (4 : ℝ)⁻¹ ^ l ∧ (4 : ℝ)⁻¹ ^ l ≤ 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

private lemma dop_bound (j : ℕ) (a : ℕ → ℝ) (B : ℝ) : ∀ i : ℕ,
    (∀ l, i ≤ l → l ≤ i + j → |a l| ≤ B) → |dop j a i| ≤ 2 ^ j * B := by
  induction j with
  | zero =>
    intro i h
    simpa [dop] using h i le_rfl le_rfl
  | succ j ih =>
    intro i h
    have h1 := ih (i + 1) (fun l hl hl' ↦ h l (by omega) (by omega))
    have h2 := ih i (fun l hl hl' ↦ h l hl (by omega))
    have hq := quarter_pow j
    have h3 : |(4 : ℝ)⁻¹ ^ j * dop j a i| ≤ 2 ^ j * B := by
      rw [abs_mul, abs_of_nonneg hq.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hq.2).trans h2
    have h4 := abs_sub (dop j a (i + 1)) ((4 : ℝ)⁻¹ ^ j * dop j a i)
    simp only [dop]
    rw [pow_succ]
    linarith

/-- The bound for the profile `g_M`. -/
private lemma dop_exp_bound (M : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x →
    |dop M (fun l ↦ Real.exp (-((4 : ℝ)⁻¹ ^ l * x))) 0| ≤
      K * x ^ M * Real.exp (-((4 : ℝ)⁻¹ ^ M * x)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨1, zero_le_one, fun x _ ↦ ?_⟩
    simp only [dop, pow_zero, one_mul]
    exact (abs_of_pos (Real.exp_pos _)).le
  set L : ℝ := (M.succ : ℝ) / (M.factorial * M) with hLdef
  have hL : 0 ≤ L := by rw [hLdef]; positivity
  refine ⟨2 ^ M * (1 + 3 * L), by positivity, fun x hx ↦ ?_⟩
  have hE := Real.exp_pos (-((4 : ℝ)⁻¹ ^ M * x))
  rcases le_total x 1 with h1 | h1
  · have hp : dop M (fun l ↦ ∑ n ∈ Finset.range M,
        (-((4 : ℝ)⁻¹ ^ l * x)) ^ n / (n.factorial : ℝ)) 0 = 0 := by
      have e : (fun l : ℕ ↦ ∑ n ∈ Finset.range M,
          (-((4 : ℝ)⁻¹ ^ l * x)) ^ n / (n.factorial : ℝ)) =
          fun l ↦ ∑ n ∈ Finset.range M, ((-x) ^ n / (n.factorial : ℝ)) * ((4 : ℝ)⁻¹ ^ n) ^ l := by
        funext l
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have e1 : ((4 : ℝ)⁻¹ ^ n) ^ l = ((4 : ℝ)⁻¹ ^ l) ^ n := by
          rw [← pow_mul, ← pow_mul, mul_comm n l]
        have e2 : -((4 : ℝ)⁻¹ ^ l * x) = (-x) * (4 : ℝ)⁻¹ ^ l := by ring
        rw [e1, e2, mul_pow]
        ring
      rw [e, dop_sum]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [dop_const_mul, dop_geom, Finset.prod_eq_zero hn (sub_self _), mul_zero, mul_zero]
    have hs := dop_sub M (fun l ↦ Real.exp (-((4 : ℝ)⁻¹ ^ l * x)))
      (fun l ↦ ∑ n ∈ Finset.range M, (-((4 : ℝ)⁻¹ ^ l * x)) ^ n / (n.factorial : ℝ)) 0
    rw [hp, sub_zero] at hs
    rw [← hs]
    have hb := dop_bound M (fun l ↦ Real.exp (-((4 : ℝ)⁻¹ ^ l * x)) -
      ∑ n ∈ Finset.range M, (-((4 : ℝ)⁻¹ ^ l * x)) ^ n / (n.factorial : ℝ)) (x ^ M * L) 0
      (fun l _ _ ↦ by
        have hq := quarter_pow l
        have h2 : |-((4 : ℝ)⁻¹ ^ l * x)| ≤ x := by
          rw [abs_neg, abs_of_nonneg (mul_nonneg hq.1 hx)]
          exact mul_le_of_le_one_left hx hq.2
        exact (Real.exp_bound (h2.trans h1) hM).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h2 M) hL))
    have h3 : (4 : ℝ)⁻¹ ^ M ≤ (4 : ℝ)⁻¹ :=
      pow_le_of_le_one (by norm_num) (by norm_num) hM.ne'
    have h4 := Real.add_one_le_exp (-((4 : ℝ)⁻¹ ^ M * x))
    have h5 : (4 : ℝ)⁻¹ ^ M * x ≤ (4 : ℝ)⁻¹ * 1 := mul_le_mul h3 h1 hx (by norm_num)
    have h6 : 0 ≤ 3 * Real.exp (-((4 : ℝ)⁻¹ ^ M * x)) - 1 := by
      norm_num at h5 h4 ⊢
      linarith
    have h7 : L ≤ (1 + 3 * L) * Real.exp (-((4 : ℝ)⁻¹ ^ M * x)) := by
      nlinarith [mul_nonneg hL h6]
    have hA : 0 ≤ 2 ^ M * x ^ M := by positivity
    calc _ ≤ 2 ^ M * (x ^ M * L) := hb
      _ = (2 ^ M * x ^ M) * L := by ring
      _ ≤ (2 ^ M * x ^ M) * ((1 + 3 * L) * Real.exp (-((4 : ℝ)⁻¹ ^ M * x))) :=
        mul_le_mul_of_nonneg_left h7 hA
      _ = _ := by ring
  · have hb := dop_bound M (fun l ↦ Real.exp (-((4 : ℝ)⁻¹ ^ l * x)))
      (Real.exp (-((4 : ℝ)⁻¹ ^ M * x))) 0 (fun l _ hl ↦ by
        have h2 : (4 : ℝ)⁻¹ ^ M ≤ (4 : ℝ)⁻¹ ^ l :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        show |Real.exp (-((4 : ℝ)⁻¹ ^ l * x))| ≤ _
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h2 hx)))
    have h3 : 1 ≤ x ^ M := one_le_pow₀ h1
    have h4 : 1 ≤ (1 + 3 * L) * x ^ M :=
      one_le_mul_of_one_le_of_one_le (by linarith) h3
    calc _ ≤ 2 ^ M * Real.exp (-((4 : ℝ)⁻¹ ^ M * x)) := hb
      _ ≤ 2 ^ M * (((1 + 3 * L) * x ^ M) * Real.exp (-((4 : ℝ)⁻¹ ^ M * x))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE.le h4) (by positivity)
      _ = _ := by ring

private lemma pow_exp_bound (n : ℕ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 ≤ s →
    s ^ n * Real.exp (-(r * s)) ≤ K * Real.exp (-(r / 2 * s)) := by
  refine ⟨(n.factorial : ℝ) * (2 / r) ^ n, by positivity, fun s hs ↦ ?_⟩
  have h := Real.pow_div_factorial_le_exp (x := r / 2 * s) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at h
  have e1 : (2 / r) ^ n * (r / 2 * s) ^ n = s ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  have e2 : Real.exp (-(r * s)) = Real.exp (-(r / 2 * s)) * Real.exp (-(r / 2 * s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp (r / 2 * s) * Real.exp (-(r / 2 * s)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE := Real.exp_pos (-(r / 2 * s))
  calc s ^ n * Real.exp (-(r * s))
      = ((2 / r) ^ n * (r / 2 * s) ^ n) *
          (Real.exp (-(r / 2 * s)) * Real.exp (-(r / 2 * s))) := by rw [e2, e1]
    _ ≤ ((2 / r) ^ n * (Real.exp (r / 2 * s) * (n.factorial : ℝ))) *
          (Real.exp (-(r / 2 * s)) * Real.exp (-(r / 2 * s))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = (n.factorial : ℝ) * (2 / r) ^ n * (Real.exp (r / 2 * s) * Real.exp (-(r / 2 * s))) *
          Real.exp (-(r / 2 * s)) := by ring
    _ = _ := by rw [e3, mul_one]

/-! ### General integration lemmas -/

private lemma dop_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (F : ℕ → X → ℝ)
    (hF : ∀ l, Integrable (F l) μ) (j : ℕ) : ∀ i : ℕ,
    Integrable (fun x ↦ dop j (fun l ↦ F l x) i) μ ∧
      dop j (fun l ↦ ∫ x, F l x ∂μ) i = ∫ x, dop j (fun l ↦ F l x) i ∂μ := by
  induction j with
  | zero => intro i; exact ⟨hF i, rfl⟩
  | succ j ih =>
    intro i
    have i1 := (ih (i + 1)).1
    have i2 : Integrable (fun x ↦ (4 : ℝ)⁻¹ ^ j * dop j (fun l ↦ F l x) i) μ :=
      (ih i).1.const_mul _
    refine ⟨i1.sub i2, ?_⟩
    simp only [dop]
    rw [(ih (i + 1)).2, (ih i).2, integral_sub i1 i2, integral_const_mul]

private lemma cs_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h : ∀ r : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (r * r) + (2 * ∫ x, f x * g x ∂μ) * r +
      ∫ x, g x ^ 2 ∂μ := by
    intro r
    have h1 : 0 ≤ ∫ x, (r * f x + g x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h2 : (fun x ↦ (r * f x + g x) ^ 2) =
        fun x ↦ (r * r) * f x ^ 2 + (2 * r) * (f x * g x) + g x ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x ↦ (r * r) * f x ^ 2) μ := hf.const_mul _
    have i2 : Integrable (fun x ↦ (2 * r) * (f x * g x)) μ := hfg.const_mul _
    have i3 : Integrable (fun x ↦ (r * r) * f x ^ 2 + (2 * r) * (f x * g x)) μ := i1.add i2
    rw [h2, integral_add i3 hg, integral_add i1 i2, integral_const_mul, integral_const_mul] at h1
    linarith
  have h3 := discrim_le_zero h
  unfold discrim at h3
  have h4 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  rw [← Real.sqrt_mul h4]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

/-! ### Gaussians and characteristic functions -/

private lemma gauss_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : E m ↦ Real.exp (-(b * ‖ξ‖ ^ 2))) := by
  have hb' : 0 < ((b : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hb
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E m) hb' 0 0).norm
  refine h.congr (ae_of_all _ fun ξ ↦ ?_)
  have e : -((b : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E m) ξ : ℝ) : ℂ) =
      ((-(b * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  show ‖Complex.exp (-((b : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 +
    0 * ((inner ℝ (0 : E m) ξ : ℝ) : ℂ))‖ = Real.exp (-(b * ‖ξ‖ ^ 2))
  rw [e, Complex.norm_exp, Complex.ofReal_re]

private lemma conj_cexp (a : ℝ) : (starRingEnd ℂ) (Complex.exp ((a : ℂ) * Complex.I)) =
    Complex.exp (-((a : ℂ) * Complex.I)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private lemma self_re (z : ℂ) : (z * (starRingEnd ℂ) z).re = ‖z‖ * ‖z‖ := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq]

private lemma charFun_pair (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (ξ : E m) : charFun α ξ * (starRingEnd ℂ) (charFun β ξ) =
      ∫ z : E m × E m, Complex.exp (((inner ℝ z.1 ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((inner ℝ z.2 ξ : ℝ) : ℂ) * Complex.I)) ∂(α.prod β) := by
  have h := integral_prod_mul (μ := α) (ν := β)
    (fun x : E m ↦ Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I))
    (fun y : E m ↦ Complex.exp (-(((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)))
  have hc : (starRingEnd ℂ) (charFun β ξ) =
      ∫ y : E m, Complex.exp (-(((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)) ∂β := by
    rw [charFun_apply, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun y ↦ conj_cexp _)
  rw [hc, charFun_apply]
  exact h.symm

private lemma gauss_pair {t : ℝ} (ht : 0 < t) (z : E m × E m) :
    ∫ ξ : E m, Complex.exp (((inner ℝ z.1 ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((inner ℝ z.2 ξ : ℝ) : ℂ) * Complex.I)) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ ((m : ℝ) / 2) * t ^ (-(m : ℝ)) *
        Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hb' : 0 < ((t ^ 2 / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E m) hb' Complex.I (z.1 - z.2)
  have e : (fun ξ : E m ↦ Complex.exp (((inner ℝ z.1 ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((inner ℝ z.2 ξ : ℝ) : ℂ) * Complex.I)) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) =
      fun ξ : E m ↦ Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 +
        Complex.I * ((inner ℝ (z.1 - z.2) ξ : ℝ) : ℂ)) := by
    funext ξ
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, inner_sub_left]
    congr 1
    push_cast
    ring
  have a1 : (Real.pi : ℂ) / ((t ^ 2 / 2 : ℝ) : ℂ) = ((Real.pi / (t ^ 2 / 2) : ℝ) : ℂ) :=
    (Complex.ofReal_div _ _).symm
  have a2 : (m : ℂ) / 2 = (((m : ℝ) / 2 : ℝ) : ℂ) := by simp
  have a3 : Real.pi / (t ^ 2 / 2) = (2 * Real.pi) * t ^ (-2 : ℝ) := by
    rw [Real.rpow_neg ht.le, Real.rpow_two]
    first
      | ring1
      | (field_simp; done)
      | (field_simp; ring)
  have a4 : (t ^ (-2 : ℝ)) ^ ((m : ℝ) / 2) = t ^ (-(m : ℝ)) := by
    rw [← Real.rpow_mul ht.le]
    congr 1
    ring
  have h1 : ((Real.pi : ℂ) / ((t ^ 2 / 2 : ℝ) : ℂ)) ^ ((m : ℂ) / 2) =
      (((2 * Real.pi) ^ ((m : ℝ) / 2) * t ^ (-(m : ℝ)) : ℝ) : ℂ) := by
    rw [a1, a2, ← Complex.ofReal_cpow (by positivity), a3,
      Real.mul_rpow (by positivity) (by positivity), a4]
  have h2 : Complex.exp (Complex.I ^ 2 * ((‖z.1 - z.2‖ : ℝ) : ℂ) ^ 2 /
      (4 * ((t ^ 2 / 2 : ℝ) : ℂ))) =
      ((Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.I_sq]
    congr 1
    push_cast
    ring
  rw [e, h, finrank_euclideanSpace_fin, h1, h2, ← Complex.ofReal_mul]

private lemma ker_int (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] (t : ℝ) :
    Integrable (fun z : E m × E m ↦ Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * t ^ 2))) (α.prod β) := by
  refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun z ↦ ?_)
  show ‖Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * t ^ 2))‖ ≤ (1 : ℝ)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

private lemma gE_eq_prod (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] (t : ℝ) :
    gE t α β = ∫ z : E m × E m, Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * t ^ 2)) ∂(α.prod β) := by
  unfold gE
  exact (integral_prod _ (ker_int α β t)).symm

private lemma gE_mono (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] {u t : ℝ}
    (hu : 0 < u) (hut : u ≤ t) : gE u α β ≤ gE t α β := by
  rw [gE_eq_prod, gE_eq_prod]
  refine integral_mono (ker_int α β u) (ker_int α β t) fun z ↦ ?_
  show Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * u ^ 2)) ≤ Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * t ^ 2))
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_div]
  refine neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
  have := pow_le_pow_left₀ hu.le hut 2
  linarith
/-- The Gaussian pairing as a Fourier integral. -/
theorem J_eq_fourier (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] {t : ℝ}
    (ht : 0 < t) :
    ((J t α β : ℝ) : ℂ) = ((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) *
      ∫ ξ : E m, charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
        (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) := by
  have hpi := Real.pi_pos
  have hF : Integrable (Function.uncurry fun (ξ : E m) (z : E m × E m) ↦
      Complex.exp (((inner ℝ z.1 ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((inner ℝ z.2 ξ : ℝ) : ℂ) * Complex.I)) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ))
      ((volume : Measure (E m)).prod (α.prod β)) := by
    have hg := (gauss_int (m := m) (b := t ^ 2 / 2) (by positivity)).comp_fst (α.prod β)
    refine hg.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ ?_)
    · show Continuous fun p : E m × (E m × E m) ↦
        Complex.exp (((inner ℝ p.2.1 p.1 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((inner ℝ p.2.2 p.1 : ℝ) : ℂ) * Complex.I)) *
        ((Real.exp (-(t ^ 2 * ‖p.1‖ ^ 2) / 2) : ℝ) : ℂ)
      fun_prop
    · rintro ⟨ξ, z⟩
      show ‖Complex.exp (((inner ℝ z.1 ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((inner ℝ z.2 ξ : ℝ) : ℂ) * Complex.I)) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)‖ ≤ Real.exp (-(t ^ 2 / 2 * ‖ξ‖ ^ 2))
      have e1 : -(((inner ℝ z.2 ξ : ℝ) : ℂ) * Complex.I) =
          ((-(inner ℝ z.2 ξ : ℝ) : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_neg, neg_mul]
      have e2 : -(t ^ 2 * ‖ξ‖ ^ 2) / 2 = -(t ^ 2 / 2 * ‖ξ‖ ^ 2) := by ring
      rw [e1, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), e2]
  have h1 : ∀ ξ : E m, charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) =
      ∫ z : E m × E m, Complex.exp (((inner ℝ z.1 ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((inner ℝ z.2 ξ : ℝ) : ℂ) * Complex.I)) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) ∂(α.prod β) := by
    intro ξ
    rw [charFun_pair, integral_mul_const]
  have h2 : (∫ ξ : E m, charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) =
      ∫ ξ : E m, ∫ z : E m × E m, Complex.exp (((inner ℝ z.1 ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((inner ℝ z.2 ξ : ℝ) : ℂ) * Complex.I)) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) ∂(α.prod β) :=
    integral_congr_ae (Filter.Eventually.of_forall h1)
  have h3 := integral_integral_swap hF
  have h4 : (∫ z : E m × E m, (∫ ξ : E m,
        Complex.exp (((inner ℝ z.1 ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((inner ℝ z.2 ξ : ℝ) : ℂ) * Complex.I)) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) ∂(α.prod β)) =
      ((∫ z : E m × E m, (2 * Real.pi) ^ ((m : ℝ) / 2) * t ^ (-(m : ℝ)) *
        Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * t ^ 2)) ∂(α.prod β) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ gauss_pair ht z)
  have hc : (2 * Real.pi) ^ (-(m : ℝ) / 2) * (2 * Real.pi) ^ ((m : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  rw [h2.trans (h3.trans h4), integral_const_mul, ← gE_eq_prod, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  unfold J
  rw [← mul_assoc, ← mul_assoc, hc, one_mul]

private lemma spec_int (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    Integrable (fun ξ : E m ↦ ‖charFun α ξ‖ * ‖charFun β ξ‖ *
      ((t ^ 2 * ‖ξ‖ ^ 2) ^ n * Real.exp (-(r * (t ^ 2 * ‖ξ‖ ^ 2))))) := by
  obtain ⟨K, hK, h⟩ := pow_exp_bound n hr
  have hg := (gauss_int (m := m) (b := r / 2 * t ^ 2) (by positivity)).const_mul
    (α.real Set.univ * β.real Set.univ * K)
  refine hg.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · have h1 : Continuous fun ξ : E m ↦
        (t ^ 2 * ‖ξ‖ ^ 2) ^ n * Real.exp (-(r * (t ^ 2 * ‖ξ‖ ^ 2))) := by fun_prop
    have h2 : Measurable (charFun α) := measurable_charFun
    have h3 : Measurable (charFun β) := measurable_charFun
    exact ((h2.norm.mul h3.norm).mul h1.measurable).aestronglyMeasurable
  · show ‖‖charFun α ξ‖ * ‖charFun β ξ‖ *
      ((t ^ 2 * ‖ξ‖ ^ 2) ^ n * Real.exp (-(r * (t ^ 2 * ‖ξ‖ ^ 2))))‖ ≤
      α.real Set.univ * β.real Set.univ * K * Real.exp (-(r / 2 * t ^ 2 * ‖ξ‖ ^ 2))
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 := h (t ^ 2 * ‖ξ‖ ^ 2) (by positivity)
    have e : -(r / 2 * (t ^ 2 * ‖ξ‖ ^ 2)) = -(r / 2 * t ^ 2 * ‖ξ‖ ^ 2) := by ring
    rw [e] at h2
    have hα : 0 ≤ α.real Set.univ := measureReal_nonneg
    have hβ : 0 ≤ β.real Set.univ := measureReal_nonneg
    calc _ ≤ (α.real Set.univ * β.real Set.univ) *
          (K * Real.exp (-(r / 2 * t ^ 2 * ‖ξ‖ ^ 2))) :=
        mul_le_mul (mul_le_mul (norm_charFun_le ξ) (norm_charFun_le ξ) (norm_nonneg _) hα) h2
          (by positivity) (mul_nonneg hα hβ)
      _ = _ := by ring

private lemma W_int (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] {t : ℝ}
    (ht : 0 < t) :
    Integrable (fun ξ : E m ↦ charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
      ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) := by
  refine (spec_int α β ht (r := 1 / 2) (by norm_num) 0).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
  · have h1 : Continuous fun ξ : E m ↦
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) := by fun_prop
    have h2 : Measurable (charFun α) := measurable_charFun
    have h3 : Measurable (charFun β) := measurable_charFun
    have h4 : Measurable fun ξ : E m ↦ (starRingEnd ℂ) (charFun β ξ) :=
      Complex.continuous_conj.measurable.comp h3
    exact ((h2.mul h4).mul h1.measurable).aestronglyMeasurable
  · show ‖charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
      ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)‖ ≤ ‖charFun α ξ‖ * ‖charFun β ξ‖ *
      ((t ^ 2 * ‖ξ‖ ^ 2) ^ 0 * Real.exp (-(1 / 2 * (t ^ 2 * ‖ξ‖ ^ 2))))
    have e : -(t ^ 2 * ‖ξ‖ ^ 2) / 2 = -(1 / 2 * (t ^ 2 * ‖ξ‖ ^ 2)) := by ring
    rw [e, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), pow_zero, one_mul]

private lemma re_int (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] {t : ℝ}
    (ht : 0 < t) :
    Integrable (fun ξ : E m ↦ (charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re *
      Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) :=
  (W_int α β ht).re.congr (ae_of_all _ fun _ ↦ Complex.re_mul_ofReal _ _)

/-- The real form of `J_eq_fourier`. -/
private lemma J_real (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] {t : ℝ}
    (ht : 0 < t) :
    J t α β = (2 * Real.pi) ^ (-(m : ℝ) / 2) *
      ∫ ξ : E m, (charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re *
        Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
  have h := congrArg Complex.re (J_eq_fourier α β ht)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
  have h2 : (∫ ξ : E m, (charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
      ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)).re) =
      (∫ ξ : E m, charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)).re := integral_re (W_int α β ht)
  rw [h, ← h2]
  simp only [Complex.re_mul_ofReal]

/-- The self-pairing grows at most like `T^m`. -/
theorem gE_doubling (α : Measure (E m)) [IsFiniteMeasure α] {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    gE T α α ≤ (T / t) ^ (m : ℝ) * gE t α α := by
  have hpi := Real.pi_pos
  have hT : 0 < T := ht.trans_le htT
  have key : J T α α ≤ J t α α := by
    rw [J_real α α hT, J_real α α ht]
    refine mul_le_mul_of_nonneg_left
      (integral_mono (re_int α α hT) (re_int α α ht) fun ξ ↦ ?_) (by positivity)
    show (charFun α ξ * (starRingEnd ℂ) (charFun α ξ)).re *
        Real.exp (-(T ^ 2 * ‖ξ‖ ^ 2) / 2) ≤
      (charFun α ξ * (starRingEnd ℂ) (charFun α ξ)).re * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)
    rw [self_re]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le htT 2) (sq_nonneg ‖ξ‖)
    linarith
  unfold J at key
  calc gE T α α = T ^ (m : ℝ) * (T ^ (-(m : ℝ)) * gE T α α) := by
        rw [← mul_assoc, ← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ T ^ (m : ℝ) * (t ^ (-(m : ℝ)) * gE t α α) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (T / t) ^ (m : ℝ) * gE t α α := by
        rw [Real.div_rpow hT.le ht.le, Real.rpow_neg ht.le]
        ring

/-- Finite differences of the pairing over scales are bounded by the two spectral energies. -/
theorem dop_J_le (m M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] (i : ℕ),
      |dop M (fun l ↦ J ((2 : ℝ)⁻¹ ^ l) α β) i| ≤
        C * √(SE M ((2 : ℝ)⁻¹ ^ i) α) *
          √(((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ i) β β) := by
  have hpi := Real.pi_pos
  obtain ⟨K, hK, hg⟩ := dop_exp_bound M
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * Real.pi) ^ (-(m : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((2 : ℝ)⁻¹ ^ M) ^ (-(m : ℝ)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hD0 : 0 < D := by rw [hD]; positivity
  refine ⟨c * K * √(c⁻¹ * D), by positivity, ?_⟩
  intro α β _ _ i
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (2 : ℝ)⁻¹ ^ i := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; positivity
  rw [← htdef]
  have hfour : ∀ l : ℕ, (4 : ℝ)⁻¹ ^ l = ((2 : ℝ)⁻¹ ^ l) ^ 2 := by
    intro l
    rw [← pow_mul, mul_comm l 2, pow_mul]
    congr 1
    norm_num
  have hexp : ∀ (l : ℕ) (ξ : E m), -(((2 : ℝ)⁻¹ ^ (i + l)) ^ 2 * ‖ξ‖ ^ 2) / 2 =
      -((4 : ℝ)⁻¹ ^ l * (t ^ 2 * ‖ξ‖ ^ 2 / 2)) := by
    intro l ξ
    rw [htdef, hfour, pow_add]
    ring
  have hF : ∀ l : ℕ, Integrable (fun ξ : E m ↦
      (charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re *
        Real.exp (-((4 : ℝ)⁻¹ ^ l * (t ^ 2 * ‖ξ‖ ^ 2 / 2)))) := by
    intro l
    have h := re_int α β (t := (2 : ℝ)⁻¹ ^ (i + l)) (by positivity)
    simp only [hexp] at h
    exact h
  have h1 : dop M (fun l ↦ J ((2 : ℝ)⁻¹ ^ l) α β) i =
      c * ∫ ξ : E m, (charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re *
        dop M (fun l ↦ Real.exp (-((4 : ℝ)⁻¹ ^ l * (t ^ 2 * ‖ξ‖ ^ 2 / 2)))) 0 := by
    refine (dop_shift M _ i).trans ?_
    show dop M (fun l ↦ J ((2 : ℝ)⁻¹ ^ (i + l)) α β) 0 = _
    have e : (fun l : ℕ ↦ J ((2 : ℝ)⁻¹ ^ (i + l)) α β) =
        fun l : ℕ ↦ c * ∫ ξ : E m, (charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re *
          Real.exp (-((4 : ℝ)⁻¹ ^ l * (t ^ 2 * ‖ξ‖ ^ 2 / 2))) := by
      funext l
      rw [J_real α β (t := (2 : ℝ)⁻¹ ^ (i + l)) (by positivity), ← hc]
      simp only [hexp]
    have h5 : dop M (fun l : ℕ ↦ ∫ ξ : E m,
          (charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re *
          Real.exp (-((4 : ℝ)⁻¹ ^ l * (t ^ 2 * ‖ξ‖ ^ 2 / 2)))) 0 =
        ∫ ξ : E m, dop M (fun l : ℕ ↦
          (charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re *
          Real.exp (-((4 : ℝ)⁻¹ ^ l * (t ^ 2 * ‖ξ‖ ^ 2 / 2)))) 0 :=
      (dop_integral (fun (l : ℕ) (ξ : E m) ↦
        (charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re *
          Real.exp (-((4 : ℝ)⁻¹ ^ l * (t ^ 2 * ‖ξ‖ ^ 2 / 2)))) hF M 0).2
    rw [e, dop_const_mul, h5]
    refine congrArg (c * ·) (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_))
    exact dop_const_mul M _ (fun l ↦ Real.exp (-((4 : ℝ)⁻¹ ^ l * (t ^ 2 * ‖ξ‖ ^ 2 / 2)))) 0
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (4 : ℝ)⁻¹ ^ M / 4 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hee : ∀ s : ℝ, Real.exp (-(q * s)) * Real.exp (-(q * s)) = Real.exp (-(2 * q * s)) := by
    intro s
    rw [← Real.exp_add]
    congr 1
    ring
  have i_f : Integrable (fun ξ : E m ↦ (‖charFun α ξ‖ *
      ((t ^ 2 * ‖ξ‖ ^ 2) ^ M * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) ^ 2) := by
    refine (spec_int α α ht (r := 2 * q) (by positivity) (2 * M)).congr (ae_of_all _ fun ξ ↦ ?_)
    show ‖charFun α ξ‖ * ‖charFun α ξ‖ * ((t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
      Real.exp (-(2 * q * (t ^ 2 * ‖ξ‖ ^ 2)))) = (‖charFun α ξ‖ *
      ((t ^ 2 * ‖ξ‖ ^ 2) ^ M * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) ^ 2
    rw [← hee]
    ring
  have i_g : Integrable (fun ξ : E m ↦ (‖charFun β ξ‖ *
      Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2)))) ^ 2) := by
    refine (spec_int β β ht (r := 2 * q) (by positivity) 0).congr (ae_of_all _ fun ξ ↦ ?_)
    show ‖charFun β ξ‖ * ‖charFun β ξ‖ * ((t ^ 2 * ‖ξ‖ ^ 2) ^ 0 *
      Real.exp (-(2 * q * (t ^ 2 * ‖ξ‖ ^ 2)))) = (‖charFun β ξ‖ *
      Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2)))) ^ 2
    rw [← hee]
    ring
  have i_fg : Integrable (fun ξ : E m ↦ (‖charFun α ξ‖ *
      ((t ^ 2 * ‖ξ‖ ^ 2) ^ M * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) *
      (‖charFun β ξ‖ * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) := by
    refine (spec_int α β ht (r := 2 * q) (by positivity) M).congr (ae_of_all _ fun ξ ↦ ?_)
    show ‖charFun α ξ‖ * ‖charFun β ξ‖ * ((t ^ 2 * ‖ξ‖ ^ 2) ^ M *
      Real.exp (-(2 * q * (t ^ 2 * ‖ξ‖ ^ 2)))) = (‖charFun α ξ‖ *
      ((t ^ 2 * ‖ξ‖ ^ 2) ^ M * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) *
      (‖charFun β ξ‖ * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))
    rw [← hee]
    ring
  have hcs := cs_int i_f i_g i_fg
  have hSE : (∫ ξ : E m, (‖charFun α ξ‖ *
      ((t ^ 2 * ‖ξ‖ ^ 2) ^ M * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) ^ 2) = SE M t α := by
    unfold SE
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    show (‖charFun α ξ‖ *
      ((t ^ 2 * ‖ξ‖ ^ 2) ^ M * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) ^ 2 =
      ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
        Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
    have e : Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2) =
        Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))) * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))) := by
      rw [hee, hq]
      congr 1
      ring
    rw [e]
    ring
  have hG : (∫ ξ : E m, (‖charFun β ξ‖ * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2)))) ^ 2) ≤
      c⁻¹ * D * (t ^ (-(m : ℝ)) * gE t β β) := by
    have hu : 0 < (2 : ℝ)⁻¹ ^ M * t := by positivity
    have hut : (2 : ℝ)⁻¹ ^ M * t ≤ t :=
      mul_le_of_le_one_left ht.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hJ := J_real β β hu
    rw [← hc] at hJ
    have e : (∫ ξ : E m, (‖charFun β ξ‖ * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2)))) ^ 2) =
        ∫ ξ : E m, (charFun β ξ * (starRingEnd ℂ) (charFun β ξ)).re *
          Real.exp (-(((2 : ℝ)⁻¹ ^ M * t) ^ 2 * ‖ξ‖ ^ 2) / 2) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      show (‖charFun β ξ‖ * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2)))) ^ 2 =
        (charFun β ξ * (starRingEnd ℂ) (charFun β ξ)).re *
          Real.exp (-(((2 : ℝ)⁻¹ ^ M * t) ^ 2 * ‖ξ‖ ^ 2) / 2)
      have e1 : Real.exp (-(((2 : ℝ)⁻¹ ^ M * t) ^ 2 * ‖ξ‖ ^ 2) / 2) =
          Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))) * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))) := by
        rw [hee, hq, hfour]
        congr 1
        ring
      rw [self_re, e1]
      ring
    have e2 : (∫ ξ : E m, (‖charFun β ξ‖ * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2)))) ^ 2) =
        c⁻¹ * J ((2 : ℝ)⁻¹ ^ M * t) β β := by
      rw [e, hJ, ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
    have e3 : J ((2 : ℝ)⁻¹ ^ M * t) β β =
        D * t ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ M * t) β β := by
      unfold J
      rw [Real.mul_rpow (by positivity) ht.le, ← hD]
    rw [e2, e3]
    calc c⁻¹ * (D * t ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ M * t) β β)
        ≤ c⁻¹ * (D * t ^ (-(m : ℝ)) * gE t β β) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (gE_mono β β hu hut) (by positivity)) (by positivity)
      _ = _ := by ring
  have hbound : |∫ ξ : E m, (charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re *
        dop M (fun l ↦ Real.exp (-((4 : ℝ)⁻¹ ^ l * (t ^ 2 * ‖ξ‖ ^ 2 / 2)))) 0| ≤
      ∫ ξ : E m, K * ((‖charFun α ξ‖ *
        ((t ^ 2 * ‖ξ‖ ^ 2) ^ M * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) *
        (‖charFun β ξ‖ * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i_fg.const_mul K) (ae_of_all _ fun ξ ↦ ?_)
    show ‖(charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re *
        dop M (fun l ↦ Real.exp (-((4 : ℝ)⁻¹ ^ l * (t ^ 2 * ‖ξ‖ ^ 2 / 2)))) 0‖ ≤
      K * ((‖charFun α ξ‖ *
        ((t ^ 2 * ‖ξ‖ ^ 2) ^ M * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) *
        (‖charFun β ξ‖ * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2)))))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hs : 0 ≤ t ^ 2 * ‖ξ‖ ^ 2 := by positivity
    have a1 : |(charFun α ξ * (starRingEnd ℂ) (charFun β ξ)).re| ≤
        ‖charFun α ξ‖ * ‖charFun β ξ‖ := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, RCLike.norm_conj]
    have a2 := hg (t ^ 2 * ‖ξ‖ ^ 2 / 2) (by positivity)
    have a3 : (t ^ 2 * ‖ξ‖ ^ 2 / 2) ^ M ≤ (t ^ 2 * ‖ξ‖ ^ 2) ^ M :=
      pow_le_pow_left₀ (by positivity) (by linarith) M
    have a4 : Real.exp (-((4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2 / 2))) =
        Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))) * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))) := by
      rw [hee, hq]
      congr 1
      ring
    rw [a4] at a2
    calc _ ≤ (‖charFun α ξ‖ * ‖charFun β ξ‖) * (K * (t ^ 2 * ‖ξ‖ ^ 2 / 2) ^ M *
          (Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))) * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ ≤ (‖charFun α ξ‖ * ‖charFun β ξ‖) * (K * (t ^ 2 * ‖ξ‖ ^ 2) ^ M *
          (Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))) * Real.exp (-(q * (t ^ 2 * ‖ξ‖ ^ 2))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3 hK) (by positivity))
            (by positivity)
      _ = _ := by ring
  rw [integral_const_mul] at hbound
  rw [hSE] at hcs
  have h7 := hcs.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (Real.sqrt_nonneg (SE M t α)))
  rw [Real.sqrt_mul (by positivity : 0 ≤ c⁻¹ * D)] at h7
  rw [h1, abs_mul, abs_of_pos hc0]
  calc _ ≤ c * (K * (√(SE M t α) * (√(c⁻¹ * D) * √(t ^ (-(m : ℝ)) * gE t β β)))) :=
        mul_le_mul_of_nonneg_left
          (hbound.trans (mul_le_mul_of_nonneg_left h7 hK)) hc0.le
    _ = _ := by ring

end KPlane
