-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Annulus

/-!
# The Fourier multiplier of the finite differences

`gM M` vanishes to order `M` at zero and decays like a Gaussian.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-- The multiplier of `dop M`, as a function of `t²|ξ|²/2`. -/
noncomputable def gM : ℕ → ℝ → ℝ
  | 0, x => Real.exp (-x)
  | p + 1, x => gM p (x / 4) - (4 : ℝ)⁻¹ ^ p * gM p x

/-- `gM M` is a combination of `M + 1` Gaussians. -/
theorem gM_eq_sum (M : ℕ) : ∃ c : ℕ → ℝ, ∀ x, gM M x =
    ∑ p ∈ Finset.range (M + 1), c p * Real.exp (-(4 : ℝ)⁻¹ ^ p * x) := by
  induction M with
  | zero =>
    refine ⟨fun _ ↦ 1, fun x ↦ ?_⟩
    simp [gM]
  | succ M ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun q ↦ (if q = 0 then 0 else c (q - 1)) -
        (if q < M + 1 then (4 : ℝ)⁻¹ ^ M * c q else 0), fun x ↦ ?_⟩
    have h1 : ∑ q ∈ Finset.range (M + 2),
        (if q = 0 then 0 else c (q - 1)) * Real.exp (-(4 : ℝ)⁻¹ ^ q * x) = gM M (x / 4) := by
      rw [Finset.sum_range_succ', hc (x / 4), if_pos rfl, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [if_neg (Nat.succ_ne_zero p), Nat.add_sub_cancel]
      have hexp : -(4 : ℝ)⁻¹ ^ (p + 1) * x = -(4 : ℝ)⁻¹ ^ p * (x / 4) := by
        rw [pow_succ, div_eq_mul_inv]
        ring
      rw [hexp]
    have h2 : ∑ q ∈ Finset.range (M + 2),
        (if q < M + 1 then (4 : ℝ)⁻¹ ^ M * c q else 0) * Real.exp (-(4 : ℝ)⁻¹ ^ q * x) =
        (4 : ℝ)⁻¹ ^ M * gM M x := by
      rw [Finset.sum_range_succ, hc x, Finset.mul_sum, if_neg (lt_irrefl _), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [if_pos (Finset.mem_range.mp hp), mul_assoc]
    change gM M (x / 4) - (4 : ℝ)⁻¹ ^ M * gM M x = _
    rw [← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring

private lemma inv_four_pow_le_one (n : ℕ) : (4 : ℝ)⁻¹ ^ n ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have h4 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ := by norm_num
    calc (4 : ℝ)⁻¹ ^ n * (4 : ℝ)⁻¹ ≤ 1 * (4 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right ih h4
      _ ≤ 1 := by norm_num

private lemma inv_four_pow_antitone {p M : ℕ} (h : p ≤ M) :
    (4 : ℝ)⁻¹ ^ M ≤ (4 : ℝ)⁻¹ ^ p := by
  rw [← Nat.add_sub_of_le h, pow_add]
  calc (4 : ℝ)⁻¹ ^ p * (4 : ℝ)⁻¹ ^ (M - p)
      ≤ (4 : ℝ)⁻¹ ^ p * 1 :=
        mul_le_mul_of_nonneg_left (inv_four_pow_le_one (M - p)) (by positivity)
    _ = (4 : ℝ)⁻¹ ^ p := mul_one _

private lemma one_le_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 1 ≤ x ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    nlinarith

private lemma pow_le_pow_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have ha' : 0 ≤ a ^ n := by positivity
    nlinarith

private lemma abs_gM_le_exp (M : ℕ) : ∃ S : ℝ, 0 ≤ S ∧
    ∀ x, 0 ≤ x → |gM M x| ≤ S * Real.exp (-(4 : ℝ)⁻¹ ^ M * x) := by
  obtain ⟨c, hc⟩ := gM_eq_sum M
  refine ⟨∑ p ∈ Finset.range (M + 1), |c p|,
    Finset.sum_nonneg fun p _ ↦ abs_nonneg _, fun x hx ↦ ?_⟩
  rw [hc x, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpM : p ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hpow : (4 : ℝ)⁻¹ ^ M ≤ (4 : ℝ)⁻¹ ^ p := inv_four_pow_antitone hpM
  have hexp : Real.exp (-(4 : ℝ)⁻¹ ^ p * x) ≤ Real.exp (-(4 : ℝ)⁻¹ ^ M * x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_left hexp (abs_nonneg _)

/-- The `k`-th derivative of `gM M`. -/
private noncomputable def gMD : ℕ → ℕ → ℝ → ℝ
  | 0 => fun k x ↦ (-1 : ℝ) ^ k * Real.exp (-x)
  | p + 1 => fun k x ↦ (4 : ℝ)⁻¹ ^ k * gMD p k (x / 4) - (4 : ℝ)⁻¹ ^ p * gMD p k x

private lemma gMD_zero_eq (M : ℕ) (x : ℝ) : gMD M 0 x = gM M x := by
  induction M generalizing x with
  | zero => simp [gMD, gM]
  | succ p ih =>
    change (4 : ℝ)⁻¹ ^ 0 * gMD p 0 (x / 4) - (4 : ℝ)⁻¹ ^ p * gMD p 0 x =
      gM p (x / 4) - (4 : ℝ)⁻¹ ^ p * gM p x
    rw [pow_zero, one_mul, ih (x / 4), ih x]

private lemma hasDerivAt_gMD (M k : ℕ) (x : ℝ) :
    HasDerivAt (gMD M k) (gMD M (k + 1) x) x := by
  induction M generalizing k x with
  | zero =>
    have h1 : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ k * Real.exp (-y))
        ((-1 : ℝ) ^ k * (Real.exp (-x) * (-1 : ℝ))) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).const_mul ((-1 : ℝ) ^ k)
    have hEq : (-1 : ℝ) ^ k * (Real.exp (-x) * (-1 : ℝ)) = gMD 0 (k + 1) x := by
      change _ = (-1 : ℝ) ^ (k + 1) * Real.exp (-x)
      rw [pow_succ]
      ring
    rw [hEq] at h1
    exact h1
  | succ p ih =>
    have h1 : HasDerivAt
        (fun y : ℝ ↦ (4 : ℝ)⁻¹ ^ k * gMD p k (y / 4) - (4 : ℝ)⁻¹ ^ p * gMD p k y)
        ((4 : ℝ)⁻¹ ^ k * (gMD p (k + 1) (x / 4) * (1 / 4)) -
          (4 : ℝ)⁻¹ ^ p * gMD p (k + 1) x) x :=
      (((ih k (x / 4)).comp x ((hasDerivAt_id x).div_const 4)).const_mul ((4 : ℝ)⁻¹ ^ k)).sub
        ((ih k x).const_mul ((4 : ℝ)⁻¹ ^ p))
    have hEq : (4 : ℝ)⁻¹ ^ k * (gMD p (k + 1) (x / 4) * (1 / 4)) -
        (4 : ℝ)⁻¹ ^ p * gMD p (k + 1) x = gMD (p + 1) (k + 1) x := by
      change _ = (4 : ℝ)⁻¹ ^ (k + 1) * gMD p (k + 1) (x / 4) -
        (4 : ℝ)⁻¹ ^ p * gMD p (k + 1) x
      rw [pow_succ, one_div]
      ring
    rw [hEq] at h1
    exact h1

private lemma gMD_at_zero_eq_zero {M k : ℕ} (hk : k < M) : gMD M k 0 = 0 := by
  induction M generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ p ih =>
    change (4 : ℝ)⁻¹ ^ k * gMD p k (0 / 4) - (4 : ℝ)⁻¹ ^ p * gMD p k 0 = 0
    rw [zero_div]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · rw [ih hlt]
      ring
    · ring

private lemma abs_gMD_le_two_pow (M k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |gMD M k x| ≤ (2 : ℝ) ^ M := by
  induction M generalizing x with
  | zero =>
    change |(-1 : ℝ) ^ k * Real.exp (-x)| ≤ (2 : ℝ) ^ 0
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _),
      pow_zero]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  | succ p ih =>
    change |(4 : ℝ)⁻¹ ^ k * gMD p k (x / 4) - (4 : ℝ)⁻¹ ^ p * gMD p k x| ≤ (2 : ℝ) ^ (p + 1)
    have h1 : |(4 : ℝ)⁻¹ ^ k * gMD p k (x / 4)| ≤ (2 : ℝ) ^ p := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (4 : ℝ)⁻¹ ^ k * |gMD p k (x / 4)|
          ≤ 1 * (2 : ℝ) ^ p :=
            mul_le_mul (inv_four_pow_le_one k) (ih (by linarith)) (abs_nonneg _) zero_le_one
        _ = (2 : ℝ) ^ p := one_mul _
    have h2 : |(4 : ℝ)⁻¹ ^ p * gMD p k x| ≤ (2 : ℝ) ^ p := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (4 : ℝ)⁻¹ ^ p * |gMD p k x|
          ≤ 1 * (2 : ℝ) ^ p :=
            mul_le_mul (inv_four_pow_le_one p) (ih hx) (abs_nonneg _) zero_le_one
        _ = (2 : ℝ) ^ p := one_mul _
    have htri : |(4 : ℝ)⁻¹ ^ k * gMD p k (x / 4) - (4 : ℝ)⁻¹ ^ p * gMD p k x| ≤
        |(4 : ℝ)⁻¹ ^ k * gMD p k (x / 4)| + |(4 : ℝ)⁻¹ ^ p * gMD p k x| :=
      abs_sub _ _
    rw [pow_succ]
    linarith

private lemma abs_gMD_sub_le (M : ℕ) : ∀ j ≤ M, ∀ {x : ℝ}, 0 ≤ x →
    |gMD M (M - j) x| ≤ (2 : ℝ) ^ M * x ^ j := by
  intro j hj
  induction j with
  | zero =>
    intro x hx
    rw [Nat.sub_zero, pow_zero, mul_one]
    exact abs_gMD_le_two_pow M M hx
  | succ j ih =>
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [gMD_at_zero_eq_zero (by omega), abs_zero]
      positivity
    · have hcont : ContinuousOn (gMD M (M - (j + 1))) (Set.Icc 0 x) :=
        (continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_gMD M (M - (j + 1)) t).continuousAt).continuousOn
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (gMD M (M - (j + 1)))
        (gMD M (M - (j + 1) + 1)) hx_pos hcont
        (fun t _ ↦ hasDerivAt_gMD M (M - (j + 1)) t)
      have h0 : gMD M (M - (j + 1)) 0 = 0 := gMD_at_zero_eq_zero (by omega)
      rw [h0, sub_zero, sub_zero] at hslope
      have hk : M - (j + 1) + 1 = M - j := by omega
      rw [hk] at hslope
      have hval : gMD M (M - (j + 1)) x = gMD M (M - j) c * x :=
        ((eq_div_iff (ne_of_gt hx_pos)).mp hslope).symm
      rw [hval, abs_mul, abs_of_pos hx_pos]
      have hih := ih (Nat.le_of_succ_le hj) hc.1.le
      have hpow : c ^ j ≤ x ^ j := pow_le_pow_of_nonneg hc.1.le hc.2.le j
      calc |gMD M (M - j) c| * x
          ≤ ((2 : ℝ) ^ M * c ^ j) * x :=
            mul_le_mul_of_nonneg_right hih hx_pos.le
        _ ≤ ((2 : ℝ) ^ M * x ^ j) * x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (by positivity)) hx_pos.le
        _ = (2 : ℝ) ^ M * x ^ (j + 1) := by rw [pow_succ]; ring

theorem abs_gM_le (M : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x, 0 ≤ x → |gM M x| ≤ C * x ^ M * Real.exp (-(4 : ℝ)⁻¹ ^ M * x) := by
  obtain ⟨S, hS, hExp⟩ := abs_gM_le_exp M
  refine ⟨(2 : ℝ) ^ M * Real.exp 1 + S, by positivity, fun x hx ↦ ?_⟩
  by_cases hx1 : x ≤ 1
  · have hsmall : |gM M x| ≤ (2 : ℝ) ^ M * x ^ M := by
      have h := abs_gMD_sub_le M M le_rfl hx
      rwa [Nat.sub_self, gMD_zero_eq] at h
    have harg : -1 ≤ -(4 : ℝ)⁻¹ ^ M * x := by
      have hmul : (4 : ℝ)⁻¹ ^ M * x ≤ 1 * 1 :=
        mul_le_mul (inv_four_pow_le_one M) hx1 hx zero_le_one
      linarith
    have hexp1 : Real.exp (-1) ≤ Real.exp (-(4 : ℝ)⁻¹ ^ M * x) := Real.exp_le_exp.mpr harg
    have hmul1 : (2 : ℝ) ^ M * x ^ M = ((2 : ℝ) ^ M * Real.exp 1) * x ^ M * Real.exp (-1) := by
      have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
      calc (2 : ℝ) ^ M * x ^ M = (2 : ℝ) ^ M * x ^ M * (Real.exp 1 * Real.exp (-1)) := by
            rw [he, mul_one]
        _ = ((2 : ℝ) ^ M * Real.exp 1) * x ^ M * Real.exp (-1) := by ring
    calc |gM M x|
        ≤ (2 : ℝ) ^ M * x ^ M := hsmall
      _ = ((2 : ℝ) ^ M * Real.exp 1) * x ^ M * Real.exp (-1) := hmul1
      _ ≤ ((2 : ℝ) ^ M * Real.exp 1) * x ^ M * Real.exp (-(4 : ℝ)⁻¹ ^ M * x) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ ((2 : ℝ) ^ M * Real.exp 1 + S) * x ^ M * Real.exp (-(4 : ℝ)⁻¹ ^ M * x) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hpow : 1 ≤ x ^ M := one_le_pow_of_one_le hx1' M
    have hcoeff : S ≤ ((2 : ℝ) ^ M * Real.exp 1 + S) * x ^ M := by
      have hC : S ≤ (2 : ℝ) ^ M * Real.exp 1 + S := by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ M * Real.exp 1 := by positivity
        linarith
      calc S = S * 1 := (mul_one S).symm
        _ ≤ ((2 : ℝ) ^ M * Real.exp 1 + S) * x ^ M :=
            mul_le_mul hC hpow zero_le_one (by positivity)
    calc |gM M x|
        ≤ S * Real.exp (-(4 : ℝ)⁻¹ ^ M * x) := hExp x hx
      _ ≤ ((2 : ℝ) ^ M * Real.exp 1 + S) * x ^ M * Real.exp (-(4 : ℝ)⁻¹ ^ M * x) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le

private lemma continuous_gM (M : ℕ) : Continuous (gM M) := by
  induction M with
  | zero =>
    change Continuous (fun x : ℝ ↦ Real.exp (-x))
    exact Real.continuous_exp.comp continuous_neg
  | succ p ih =>
    change Continuous (fun x : ℝ ↦ gM p (x / 4) - (4 : ℝ)⁻¹ ^ p * gM p x)
    exact (ih.comp (continuous_id.div_const 4)).sub (continuous_const.mul ih)

private lemma norm_charFun_le_univ (μ : Measure (E m)) [IsFiniteMeasure μ] (ξ : E m) :
    ‖charFun μ ξ‖ ≤ μ.real Set.univ := by
  rw [charFun_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [Complex.norm_exp]

private lemma integrable_exp_neg_mul_sq_norm (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : E m ↦ Real.exp (-a * ‖ξ‖ ^ 2)) := by
  let t : ℝ := Real.sqrt (2 * a)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = 2 * a := Real.sq_sqrt (by linarith)
  have hJ := J_eq_fourier (m := m) (Measure.dirac (0 : E m)) (Measure.dirac (0 : E m)) ht
  have hJ_val : J t (Measure.dirac (0 : E m)) (Measure.dirac (0 : E m)) = t ^ (-(m : ℝ)) := by
    rw [J, gE, integral_dirac, integral_dirac]
    simp
  have hJ_ne : ((J t (Measure.dirac (0 : E m)) (Measure.dirac (0 : E m)) : ℝ) : ℂ) ≠ 0 := by
    rw [hJ_val]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos ht _))
  have hcf : ∀ ξ : E m, charFun (Measure.dirac (0 : E m)) ξ = 1 := fun ξ ↦ by
    rw [charFun_apply, integral_dirac]
    simp
  have hfun : (fun ξ : E m ↦ charFun (Measure.dirac (0 : E m)) ξ *
      (starRingEnd ℂ) (charFun (Measure.dirac (0 : E m)) ξ) *
      (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)) =
      (fun ξ : E m ↦ ((Real.exp (-a * ‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
    funext ξ
    rw [hcf ξ, map_one, one_mul, one_mul]
    have hexp : -(t ^ 2 * ‖ξ‖ ^ 2) / 2 = -a * ‖ξ‖ ^ 2 := by
      rw [ht2]
      ring
    rw [hexp]
  rw [hfun] at hJ
  have hIntC : Integrable (fun ξ : E m ↦ ((Real.exp (-a * ‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
    by_contra hnot
    rw [integral_undef hnot, mul_zero] at hJ
    exact hJ_ne hJ
  have hIntR : Integrable (fun ξ : E m ↦ Complex.reCLM ((Real.exp (-a * ‖ξ‖ ^ 2) : ℝ) : ℂ)) :=
    Complex.reCLM.integrable_comp hIntC
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hIntR

private lemma integrable_charFun_mul_gM (M : ℕ) (α β : Measure (E m))
    [IsFiniteMeasure α] [IsFiniteMeasure β] {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E m ↦ charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
      (gM M (t ^ 2 * ‖ξ‖ ^ 2 / 2) : ℝ)) := by
  let a : ℝ := (4 : ℝ)⁻¹ ^ M * t ^ 2 / 2
  have ha : 0 < a := by positivity
  obtain ⟨S, hS, hgM⟩ := abs_gM_le_exp M
  have hInt : Integrable (fun ξ : E m ↦ Real.exp (-a * ‖ξ‖ ^ 2)) :=
    integrable_exp_neg_mul_sq_norm m ha
  have hα : Continuous (charFun α) := continuous_charFun
  have hβ : Continuous (charFun β) := continuous_charFun
  have hg : Continuous (fun ξ : E m ↦ ((gM M (t ^ 2 * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_gM M).comp ((continuous_const.mul (continuous_norm.pow 2)).div_const 2))
  have hmeas : AEStronglyMeasurable (fun ξ : E m ↦ charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
      (gM M (t ^ 2 * ‖ξ‖ ^ 2 / 2) : ℝ)) volume :=
    ((hα.mul (continuous_star.comp hβ)).mul hg).aestronglyMeasurable
  have hnorm : ∀ ξ : E m,
      ‖charFun α ξ * (starRingEnd ℂ) (charFun β ξ) * (gM M (t ^ 2 * ‖ξ‖ ^ 2 / 2) : ℝ)‖ ≤
        (α.real Set.univ * β.real Set.univ * S) * Real.exp (-a * ‖ξ‖ ^ 2) := by
    intro ξ
    have hnr : ‖((gM M (t ^ 2 * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ)‖ = |gM M (t ^ 2 * ‖ξ‖ ^ 2 / 2)| := by
      simp [Real.norm_eq_abs]
    rw [norm_mul, norm_mul, hnr, starRingEnd_apply, norm_star]
    have h1 : ‖charFun α ξ‖ ≤ α.real Set.univ := norm_charFun_le_univ α ξ
    have h2 : ‖charFun β ξ‖ ≤ β.real Set.univ := norm_charFun_le_univ β ξ
    have hα0 : 0 ≤ α.real Set.univ := (norm_nonneg _).trans h1
    have hβ0 : 0 ≤ β.real Set.univ := (norm_nonneg _).trans h2
    have h3 : |gM M (t ^ 2 * ‖ξ‖ ^ 2 / 2)| ≤ S * Real.exp (-a * ‖ξ‖ ^ 2) := by
      have h := hgM (t ^ 2 * ‖ξ‖ ^ 2 / 2) (by positivity)
      have heq : -(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2 / 2) = -a * ‖ξ‖ ^ 2 := by
        dsimp only [a]
        ring
      rwa [heq] at h
    have h12 : ‖charFun α ξ‖ * ‖charFun β ξ‖ ≤ α.real Set.univ * β.real Set.univ :=
      mul_le_mul h1 h2 (norm_nonneg _) hα0
    calc ‖charFun α ξ‖ * ‖charFun β ξ‖ * |gM M (t ^ 2 * ‖ξ‖ ^ 2 / 2)|
        ≤ (α.real Set.univ * β.real Set.univ) * (S * Real.exp (-a * ‖ξ‖ ^ 2)) :=
          mul_le_mul h12 h3 (abs_nonneg _) (mul_nonneg hα0 hβ0)
      _ = (α.real Set.univ * β.real Set.univ * S) * Real.exp (-a * ‖ξ‖ ^ 2) := by ring
  exact (hInt.const_mul (α.real Set.univ * β.real Set.univ * S)).mono' hmeas
    (Filter.Eventually.of_forall hnorm)

/-- The finite differences of the pairing as one Fourier integral. -/
theorem dop_J_eq (M : ℕ) (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] (i : ℕ) :
    ((dop M (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) α β) i : ℝ) : ℂ) = ((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) *
      ∫ ξ : E m, charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
        (gM M (((2 : ℝ)⁻¹ ^ i) ^ 2 * ‖ξ‖ ^ 2 / 2) : ℝ) := by
  induction M generalizing i with
  | zero =>
    change ((J ((2 : ℝ)⁻¹ ^ i) α β : ℝ) : ℂ) = _
    rw [J_eq_fourier α β (by positivity)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hexp : Real.exp (-(((2 : ℝ)⁻¹ ^ i) ^ 2 * ‖ξ‖ ^ 2) / 2) =
        gM 0 (((2 : ℝ)⁻¹ ^ i) ^ 2 * ‖ξ‖ ^ 2 / 2) := by
      change Real.exp _ = Real.exp _
      congr 1
      ring
    rw [hexp]
  | succ M ih =>
    change ((dop M (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) α β) (i + 1) -
      (4 : ℝ)⁻¹ ^ M * dop M (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) α β) i : ℝ) : ℂ) = _
    rw [Complex.ofReal_sub, Complex.ofReal_mul, ih (i + 1), ih i]
    have hInt1 := integrable_charFun_mul_gM M α β (t := (2 : ℝ)⁻¹ ^ (i + 1)) (by positivity)
    have hInt0 := integrable_charFun_mul_gM M α β (t := (2 : ℝ)⁻¹ ^ i) (by positivity)
    have hpull : ∀ (a b c d : ℂ), a * b - c * (a * d) = a * (b - c * d) :=
      fun a b c d ↦ by ring
    rw [hpull]
    congr 1
    rw [← integral_const_mul, ← integral_sub hInt1 (hInt0.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have harg : ((2 : ℝ)⁻¹ ^ (i + 1)) ^ 2 * ‖ξ‖ ^ 2 / 2 =
        (((2 : ℝ)⁻¹ ^ i) ^ 2 * ‖ξ‖ ^ 2 / 2) / 4 := by
      rw [pow_succ]
      ring
    rw [harg]
    have hgM : gM (M + 1) (((2 : ℝ)⁻¹ ^ i) ^ 2 * ‖ξ‖ ^ 2 / 2) =
        gM M ((((2 : ℝ)⁻¹ ^ i) ^ 2 * ‖ξ‖ ^ 2 / 2) / 4) -
        (4 : ℝ)⁻¹ ^ M * gM M (((2 : ℝ)⁻¹ ^ i) ^ 2 * ‖ξ‖ ^ 2 / 2) := rfl
    rw [hgM, Complex.ofReal_sub, Complex.ofReal_mul]
    ring

end KPlane
