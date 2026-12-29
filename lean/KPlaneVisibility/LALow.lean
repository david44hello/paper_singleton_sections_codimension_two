-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LADefs

/-!
# The annular estimate: small first rotated frequency

Cauchy--Schwarz over all rotations. Few rotations make the first frequency small.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-! ### Measurability -/

private theorem la_cont_slo2 {X : Type*} [TopologicalSpace X] {Q : X → OO j} {ξ : X → E (j + 1)}
    (lam r : ℝ) (hQ : Continuous Q) (hξ : Continuous ξ) :
    Continuous fun x ↦ slo lam r (Q x) (ξ x) := by
  have h := (la_cont_slo (j := j) lam r).comp (hQ.prodMk hξ)
  exact h

private theorem la_meas_glow (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (M : ℕ) (lam r : ℝ) :
    Measurable fun x : (Mat k (j + 1) × Z k (j + 1)) × OO j ↦
      ‖Fwt (ρ.map (PA x.1.1)) (glow M lam r x.2) (PA x.1.1 x.1.2)‖ₑ := by
  have h1 : Continuous fun q : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦
      gfull M r q.2 := (la_cont_gfull M r).comp continuous_snd
  have h2 : Continuous fun q : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦
      slo lam r q.1.2 q.2 :=
    la_cont_slo2 (Q := fun q : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦ q.1.2)
      (ξ := fun q ↦ q.2) lam r (continuous_snd.comp continuous_fst) continuous_snd
  have hg : Continuous fun q : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦
      glow M lam r q.1.2 q.2 := h1.mul h2
  exact la_meas_F ρ (A := fun x : (Mat k (j + 1) × Z k (j + 1)) × OO j ↦ x.1.1)
    (z := fun x ↦ x.1.2) (g := fun q ↦ glow M lam r q.1.2 q.2)
    (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) hg

/-! ### The weights of the source and of the tests -/

/-- The spectral weight of `SE` at scale `t`. -/
private noncomputable def wSE (M' : ℕ) (t : ℝ) (ξ : E m) : ℝ :=
  (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') * Real.exp (-(4 : ℝ)⁻¹ ^ M' * (t ^ 2 * ‖ξ‖ ^ 2) / 2)

private theorem la_wSE_nonneg (M' : ℕ) (t : ℝ) (ξ : E m) : 0 ≤ wSE M' t ξ := by
  unfold wSE
  exact mul_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) _) (Real.exp_nonneg _)

private theorem la_gfull_gauss (m M : ℕ) : ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧
    ∀ (r : ℝ) (ξ : E m), 0 < r →
      |gfull M r ξ| ≤ C * Real.exp (-(q * r ^ 2) * ‖ξ‖ ^ 2) := by
  obtain ⟨K, hK, hb⟩ := abs_gM_le M
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (4 : ℝ)⁻¹ ^ M / 4 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨B, hB, hBb⟩ := la_poly hq0 (2 * M)
  refine ⟨K * B, q, mul_nonneg hK.le hB, hq0, fun r ξ hr ↦ ?_⟩
  have hu : 0 ≤ r * ‖ξ‖ := mul_nonneg hr.le (norm_nonneg _)
  have hx : 0 ≤ r ^ 2 * ‖ξ‖ ^ 2 / 2 := by positivity
  have h1 := hb _ hx
  have h2 := hBb _ hu
  have e1 : (r ^ 2 * ‖ξ‖ ^ 2 / 2) ^ M ≤ (r * ‖ξ‖) ^ (2 * M) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ hx ?_ M
    rw [mul_pow]
    linarith
  have e2 : Real.exp (-(4 : ℝ)⁻¹ ^ M * (r ^ 2 * ‖ξ‖ ^ 2 / 2)) =
      Real.exp (-(q * (r * ‖ξ‖) ^ 2)) * Real.exp (-(q * r ^ 2) * ‖ξ‖ ^ 2) := by
    rw [← Real.exp_add, hq]
    congr 1
    ring
  calc |gfull M r ξ| ≤ K * (r ^ 2 * ‖ξ‖ ^ 2 / 2) ^ M *
        Real.exp (-(4 : ℝ)⁻¹ ^ M * (r ^ 2 * ‖ξ‖ ^ 2 / 2)) := h1
    _ ≤ K * (r * ‖ξ‖) ^ (2 * M) * Real.exp (-(4 : ℝ)⁻¹ ^ M * (r ^ 2 * ‖ξ‖ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hK.le) (Real.exp_nonneg _)
    _ = K * ((r * ‖ξ‖) ^ (2 * M) * Real.exp (-(q * (r * ‖ξ‖) ^ 2))) *
          Real.exp (-(q * r ^ 2) * ‖ξ‖ ^ 2) := by rw [e2]; ring
    _ ≤ K * B * Real.exp (-(q * r ^ 2) * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK.le) (Real.exp_nonneg _)

private theorem la_gfull_wSE (m : ℕ) {M M' : ℕ} (hM : 4 * M' + 1 ≤ 2 * M) :
    ∃ C s : ℝ, 0 ≤ C ∧ 0 < s ∧ ∀ (r : ℝ) (ξ : E m), 0 < r →
      |gfull M r ξ| ≤ C * (r * ‖ξ‖) * wSE M' (s * r) ξ := by
  obtain ⟨K, hK, hb⟩ := abs_gM_le M
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (4 : ℝ)⁻¹ ^ M := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √a / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact div_pos (Real.sqrt_pos.2 ha0) two_pos
  have hs2 : s ^ 2 = a / 4 := by
    rw [hs, div_pow, Real.sq_sqrt ha0.le]
    norm_num
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hM
  have hq0 : 0 < 3 / 8 * a := by positivity
  obtain ⟨B, hB, hBb⟩ := la_poly hq0 n
  have hS : 0 < s ^ (4 * M') := pow_pos hs0 _
  refine ⟨K * B / s ^ (4 * M'), s, div_nonneg (mul_nonneg hK.le hB) hS.le, hs0, fun r ξ hr ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = r * ‖ξ‖ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg hr.le (norm_nonneg _)
  have hx : r ^ 2 * ‖ξ‖ ^ 2 / 2 = u ^ 2 / 2 := by rw [hu, mul_pow]
  have hx0 : 0 ≤ u ^ 2 / 2 := by positivity
  have h1 := hb _ hx0
  have h2 := hBb _ hu0
  have e1 : (u ^ 2 / 2) ^ M ≤ u ^ (2 * M) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ hx0 ?_ M
    have := sq_nonneg u
    linarith
  have e2 : Real.exp (-(4 : ℝ)⁻¹ ^ M * (u ^ 2 / 2)) =
      Real.exp (-(3 / 8 * a * u ^ 2)) * Real.exp (-(a / 8 * u ^ 2)) := by
    rw [← Real.exp_add, ha]
    congr 1
    ring
  have hw : wSE M' (s * r) ξ = s ^ (4 * M') * u ^ (4 * M') *
      Real.exp (-(4 : ℝ)⁻¹ ^ M' * (a / 4 * u ^ 2) / 2) := by
    have e : (s * r) ^ 2 * ‖ξ‖ ^ 2 = (s * u) ^ 2 := by rw [hu]; ring
    have e' : (s * u) ^ 2 = a / 4 * u ^ 2 := by rw [mul_pow, hs2]
    have e'' : ((s * u) ^ 2) ^ (2 * M') = s ^ (4 * M') * u ^ (4 * M') := by
      rw [← pow_mul, ← mul_pow, show 2 * (2 * M') = 4 * M' by ring]
    unfold wSE
    rw [e, e'', e']
  have e3 : Real.exp (-(a / 8 * u ^ 2)) ≤
      Real.exp (-(4 : ℝ)⁻¹ ^ M' * (a / 4 * u ^ 2) / 2) := by
    refine Real.exp_le_exp.2 ?_
    have hp : (4 : ℝ)⁻¹ ^ M' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hY : 0 ≤ a / 4 * u ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_right hp hY
    linarith
  have hV : 0 ≤ u * u ^ (4 * M') := by positivity
  have hKB : 0 ≤ K * B := mul_nonneg hK.le hB
  rw [← hu]
  calc |gfull M r ξ| = |gM M (u ^ 2 / 2)| := by rw [gfull, hx]
    _ ≤ K * (u ^ 2 / 2) ^ M * Real.exp (-(4 : ℝ)⁻¹ ^ M * (u ^ 2 / 2)) := h1
    _ ≤ K * u ^ (2 * M) * Real.exp (-(4 : ℝ)⁻¹ ^ M * (u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hK.le) (Real.exp_nonneg _)
    _ = K * (u ^ n * Real.exp (-(3 / 8 * a * u ^ 2))) * (u * u ^ (4 * M')) *
          Real.exp (-(a / 8 * u ^ 2)) := by rw [e2, hn, pow_add, pow_add, pow_one]; ring
    _ ≤ K * B * (u * u ^ (4 * M')) * Real.exp (-(a / 8 * u ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 hK.le) hV) (Real.exp_nonneg _)
    _ ≤ K * B * (u * u ^ (4 * M')) * Real.exp (-(4 : ℝ)⁻¹ ^ M' * (a / 4 * u ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left e3 (mul_nonneg hKB hV)
    _ = K * B / s ^ (4 * M') * u * wSE M' (s * r) ξ := by
        rw [hw]
        have hc : s ^ (4 * M') / s ^ (4 * M') = 1 := div_self hS.ne'
        calc K * B * (u * u ^ (4 * M')) * Real.exp (-(4 : ℝ)⁻¹ ^ M' * (a / 4 * u ^ 2) / 2)
            = s ^ (4 * M') / s ^ (4 * M') * (K * B * (u * u ^ (4 * M')) *
                Real.exp (-(4 : ℝ)⁻¹ ^ M' * (a / 4 * u ^ 2) / 2)) := by rw [hc, one_mul]
          _ = _ := by
            generalize s ^ (4 * M') = S
            generalize Real.exp (-(4 : ℝ)⁻¹ ^ M' * (a / 4 * u ^ 2) / 2) = X
            generalize u ^ (4 * M') = V
            ring

private theorem la_int_wSE (m M' : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (wSE M' t : E m → ℝ) ∧ Continuous (wSE M' t : E m → ℝ) := by
  have hc : Continuous (wSE M' t : E m → ℝ) := by
    unfold wSE
    fun_prop
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (4 : ℝ)⁻¹ ^ M' / 4 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨B, hB, hBb⟩ := la_poly hq0 (4 * M')
  refine ⟨((la_gauss (m := m) (by positivity : 0 < q * t ^ 2)).const_mul B).mono'
    hc.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_), hc⟩
  rw [Real.norm_of_nonneg (la_wSE_nonneg _ _ _)]
  have hu : 0 ≤ t * ‖ξ‖ := mul_nonneg ht.le (norm_nonneg _)
  have e1 : (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') = (t * ‖ξ‖) ^ (4 * M') := by
    rw [← mul_pow, ← pow_mul, show 2 * (2 * M') = 4 * M' by ring]
  have e2 : Real.exp (-(4 : ℝ)⁻¹ ^ M' * (t ^ 2 * ‖ξ‖ ^ 2) / 2) =
      Real.exp (-(q * (t * ‖ξ‖) ^ 2)) * Real.exp (-(q * t ^ 2) * ‖ξ‖ ^ 2) := by
    rw [← Real.exp_add, hq]
    congr 1
    ring
  calc wSE M' t ξ = (t * ‖ξ‖) ^ (4 * M') * Real.exp (-(q * (t * ‖ξ‖) ^ 2)) *
        Real.exp (-(q * t ^ 2) * ‖ξ‖ ^ 2) := by rw [wSE, e1, e2, mul_assoc]
    _ ≤ B * Real.exp (-(q * t ^ 2) * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hBb _ hu) (Real.exp_nonneg _)

private theorem la_SE_eq (M' : ℕ) {t : ℝ} (ht : 0 < t) (α : Measure (E m)) [IsFiniteMeasure α] :
    ∫⁻ ξ : E m, ‖charFun α ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' t ξ) = ENNReal.ofReal (SE M' t α) := by
  obtain ⟨hi, hc⟩ := la_int_wSE m M' ht
  have e : SE M' t α = ∫ ξ : E m, ‖charFun α ξ‖ ^ 2 * wSE M' t ξ := by
    unfold SE wSE
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ mul_assoc _ _ _)
  have hs : StronglyMeasurable (charFun α) := stronglyMeasurable_charFun
  have hint : Integrable fun ξ : E m ↦ ‖charFun α ξ‖ ^ 2 * wSE M' t ξ := by
    refine (hi.const_mul (α.real univ ^ 2)).mono'
      ((hs.norm.pow 2).mul hc.stronglyMeasurable).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (la_wSE_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2)
      (la_wSE_nonneg _ _ _)
  rw [e, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ξ ↦
    mul_nonneg (sq_nonneg _) (la_wSE_nonneg _ _ _))]
  refine lintegral_congr fun ξ ↦ ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### (S1) The source bound at one scale -/

/-- The Gaussian mean of a measure with a polynomial ball bound at the radii `L r`, `L ≥ 1`. -/
private theorem la_gauss_ball_aux {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {q : ℝ} (hq : 0 < q) (d D C : ℝ) (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, f n = |C| * (Real.exp (-(q * (n : ℝ) ^ 2)) * ((n : ℝ) + 1) ^ D)) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (μ : Measure X) (r : ℝ), 0 < r →
      (∀ x, ∀ L : ℝ, 1 ≤ L →
        μ (Metric.closedBall x (L * r)) ≤ ENNReal.ofReal (C * L ^ D * r ^ d)) →
      ∀ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-(q * (dist z w / r) ^ 2))) ∂μ ≤
        ENNReal.ofReal (G * r ^ d) := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈D⌉₊ := ⟨_, rfl⟩
  have hDP : D ≤ (P : ℝ) := by rw [hP]; exact Nat.le_ceil D
  have hq2 : 0 < q / 2 := half_pos hq
  obtain ⟨B, hB, hBb⟩ := la_poly hq2 (P + 2)
  have hu0' : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ Nat.cast_add_one_pos n
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n
    rw [hf]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_nonneg _)
      (Real.rpow_nonneg (hu0' n).le _))
  have hfle : ∀ n : ℕ, f n ≤ |C| * (Real.exp q * B) * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (n : ℝ) + 1 := ⟨_, rfl⟩
    have hu1 : 1 ≤ u := by rw [hu]; linarith
    have hu0 : 0 < u := by linarith
    have h1 : u ^ D ≤ u ^ P := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 hDP
    have h2 : Real.exp (-(q * (n : ℝ) ^ 2)) ≤ Real.exp q * Real.exp (-(q / 2 * u ^ 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : u ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 2 := by
        rw [hu]
        nlinarith [sq_nonneg ((n : ℝ) - 1)]
      have h4 := mul_le_mul_of_nonneg_left h3 hq2.le
      linarith
    have h5 := hBb u hu0.le
    have hu2 : 0 < u ^ 2 := pow_pos hu0 2
    have h6 : Real.exp (-(q * (n : ℝ) ^ 2)) * u ^ D ≤ Real.exp q * B * (1 / u ^ 2) := by
      rw [mul_one_div, le_div_iff₀ hu2]
      calc Real.exp (-(q * (n : ℝ) ^ 2)) * u ^ D * u ^ 2
          ≤ Real.exp q * Real.exp (-(q / 2 * u ^ 2)) * u ^ P * u ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (Real.rpow_nonneg hu0.le _)
              (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))) hu2.le
        _ = Real.exp q * (u ^ (P + 2) * Real.exp (-(q / 2 * u ^ 2))) := by rw [pow_add]; ring
        _ ≤ Real.exp q * B := mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg _)
    rw [hf, ← hu]
    calc |C| * (Real.exp (-(q * (n : ℝ) ^ 2)) * u ^ D)
        ≤ |C| * (Real.exp q * B * (1 / u ^ 2)) := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
      _ = _ := by ring
  have hs : Summable f := by
    refine Summable.of_nonneg_of_le hf0 hfle (Summable.mul_left _ ?_)
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine h.congr fun n ↦ ?_
    push_cast
    rfl
  refine ⟨∑' n, f n, tsum_nonneg hf0, fun μ r hr hμ z ↦ ?_⟩
  have hrd : 0 ≤ r ^ d := Real.rpow_nonneg hr.le _
  have hpt : ∀ w, ENNReal.ofReal (Real.exp (-(q * (dist z w / r) ^ 2))) ≤
      ∑' n : ℕ, (Metric.closedBall z (((n : ℝ) + 1) * r)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-(q * (n : ℝ) ^ 2)))) w := by
    intro w
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = dist z w / r := ⟨_, rfl⟩
    have hv0 : 0 ≤ v := by rw [hv]; exact div_nonneg dist_nonneg hr.le
    have hw : w ∈ Metric.closedBall z (((⌊v⌋₊ : ℝ) + 1) * r) := by
      rw [Metric.mem_closedBall, dist_comm, ← div_le_iff₀ hr, ← hv]
      exact (Nat.lt_floor_add_one v).le
    have h1 := ENNReal.le_tsum (f := fun n : ℕ ↦
      (Metric.closedBall z (((n : ℝ) + 1) * r)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-(q * (n : ℝ) ^ 2)))) w) ⌊v⌋₊
    refine le_trans ?_ h1
    show _ ≤ (Metric.closedBall z (((⌊v⌋₊ : ℝ) + 1) * r)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-(q * (⌊v⌋₊ : ℝ) ^ 2)))) w
    rw [Set.indicator_of_mem hw, ← hv]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hv0) 2) hq.le
  have hbm : ∀ ρ : ℝ, MeasurableSet (Metric.closedBall z ρ) := fun ρ ↦
    Metric.isClosed_closedBall.measurableSet
  calc ∫⁻ w, ENNReal.ofReal (Real.exp (-(q * (dist z w / r) ^ 2))) ∂μ
      ≤ ∫⁻ w, ∑' n : ℕ, (Metric.closedBall z (((n : ℝ) + 1) * r)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-(q * (n : ℝ) ^ 2)))) w ∂μ :=
        lintegral_mono fun w ↦ hpt w
    _ = ∑' n : ℕ, ∫⁻ w, (Metric.closedBall z (((n : ℝ) + 1) * r)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-(q * (n : ℝ) ^ 2)))) w ∂μ :=
        lintegral_tsum fun n ↦ (measurable_const.indicator (hbm _)).aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (f n * r ^ d) := by
        refine ENNReal.tsum_le_tsum fun n ↦ ?_
        rw [lintegral_indicator_const (hbm _)]
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        have h1 := hμ z ((n : ℝ) + 1) (by linarith)
        refine (mul_le_mul le_rfl h1 (by simp) (by simp)).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), hf]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : C * (((n : ℝ) + 1) ^ D * r ^ d) ≤ |C| * (((n : ℝ) + 1) ^ D * r ^ d) :=
          mul_le_mul_of_nonneg_right (le_abs_self C)
            (mul_nonneg (Real.rpow_nonneg (hu0' n).le _) hrd)
        calc Real.exp (-(q * (n : ℝ) ^ 2)) * (C * ((n : ℝ) + 1) ^ D * r ^ d)
            = Real.exp (-(q * (n : ℝ) ^ 2)) * (C * (((n : ℝ) + 1) ^ D * r ^ d)) := by ring
          _ ≤ Real.exp (-(q * (n : ℝ) ^ 2)) * (|C| * (((n : ℝ) + 1) ^ D * r ^ d)) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
          _ = _ := by ring
    _ = ENNReal.ofReal ((∑' n, f n) * r ^ d) := by
        rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ mul_nonneg (hf0 n) hrd) (hs.mul_right _)]

/-- The Gaussian mean of a measure with a polynomial ball bound at the radii `L r`, `L ≥ 1`. -/
private theorem la_gauss_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {q : ℝ} (hq : 0 < q) (d D C : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (μ : Measure X) (r : ℝ), 0 < r →
      (∀ x, ∀ L : ℝ, 1 ≤ L →
        μ (Metric.closedBall x (L * r)) ≤ ENNReal.ofReal (C * L ^ D * r ^ d)) →
      ∀ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-(q * (dist z w / r) ^ 2))) ∂μ ≤
        ENNReal.ofReal (G * r ^ d) :=
  la_gauss_ball_aux hq d D C _ fun _ ↦ rfl

/-- (S1) The source bound, summed over the pieces, for a source of mass `C W`. -/
private theorem la_source (hk : 1 ≤ k) {M' : ℕ} (hM : k ≤ 4 * M') {s : ℝ} (hs : 0 < s)
    (d D C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1))),
      (∀ i, IsFiniteMeasure (ρ i)) → ∀ W r : ℝ, 1 ≤ W → 0 < r →
      (∀ x, ∀ L : ℝ, 1 ≤ L →
        (∑ i, ρ i) (Metric.closedBall x (L * r)) ≤ ENNReal.ofReal (C * L ^ D * r ^ d)) →
      (∑ i, ρ i) univ ≤ ENNReal.ofReal (C * W) →
        ∑ i, ∫⁻ A in box k (j + 1) 1, ∫⁻ ξ : E (j + 1),
          ‖charFun ((ρ i).map (PA A)) ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' (s * r) ξ) ≤
            ENNReal.ofReal (K * W * r ^ (d - ((j : ℝ) + 1))) := by
  obtain ⟨C₁, c, hC₁, hc, h1⟩ :=
    lintegral_SE_le (k := k) (m := j + 1) hk (Nat.succ_pos j) M' hM 1 one_pos
  have hq : 0 < c / s ^ 2 := div_pos hc (pow_pos hs 2)
  obtain ⟨G, hG, h2⟩ := la_gauss_ball (X := Z k (j + 1)) hq d D C
  have hsm : 0 ≤ s ^ (-((j + 1 : ℕ) : ℝ)) := Real.rpow_nonneg hs.le _
  refine ⟨C₁ * s ^ (-((j + 1 : ℕ) : ℝ)) * G * |C|,
    mul_nonneg (mul_nonneg (mul_nonneg hC₁ hsm) hG) (abs_nonneg _),
    fun N ρ hf W r hW hr hball htot ↦ ?_⟩
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have ht : 0 < s * r := mul_pos hs hr
  have hrd : 0 ≤ r ^ d := Real.rpow_nonneg hr.le _
  obtain ⟨p, hpe⟩ : ∃ p : ℝ, p = C₁ * (s * r) ^ (-((j + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hp : 0 ≤ p := by rw [hpe]; exact mul_nonneg hC₁ (Real.rpow_nonneg ht.le _)
  have hi : ∀ i, ∫⁻ A in box k (j + 1) 1, ∫⁻ ξ : E (j + 1),
      ‖charFun ((ρ i).map (PA A)) ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' (s * r) ξ) ≤
        ENNReal.ofReal p * ENNReal.ofReal (gZ c (s * r) (ρ i)) := by
    intro i
    haveI := hf i
    rw [← ENNReal.ofReal_mul hp, hpe]
    refine le_trans (le_of_eq ?_) (h1 (ρ i) (s * r) ht)
    exact lintegral_congr fun A ↦ la_SE_eq M' ht _
  have hg : ∀ i, ENNReal.ofReal (gZ c (s * r) (ρ i)) ≤
      ENNReal.ofReal (G * r ^ d) * ρ i univ := by
    intro i
    refine (la_gZ_le (c := c) (t := s * r) (ρ i)).trans ?_
    calc ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / (s * r) ^ 2)) ∂(ρ i) ∂(ρ i)
        ≤ ∫⁻ _, ENNReal.ofReal (G * r ^ d) ∂(ρ i) := by
          refine lintegral_mono fun z ↦ ?_
          refine le_trans (lintegral_mono' (la_le_sum ρ i) le_rfl)
            (le_trans (le_of_eq ?_) (h2 (∑ l, ρ l) r hr hball z))
          refine lintegral_congr fun w ↦ ?_
          have e : -c * dist z w ^ 2 / (s * r) ^ 2 = -(c / s ^ 2 * (dist z w / r) ^ 2) := by
            rw [mul_pow, div_pow, div_mul_div_comm, neg_mul, neg_div]
          rw [e]
      _ = _ := lintegral_const _
  have hsum : ∑ i, ENNReal.ofReal (gZ c (s * r) (ρ i)) ≤
      ENNReal.ofReal (G * r ^ d) * ENNReal.ofReal (|C| * W) := by
    refine (Finset.sum_le_sum fun i _ ↦ hg i).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul le_rfl ?_ (by simp) (by simp)
    have e : ∑ i, ρ i univ = (∑ i, ρ i) univ := by
      first
        | simp
        | exact (Measure.finsetSum_apply _ _ _).symm
    rw [e]
    exact htot.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) hW0))
  calc _ ≤ ∑ i, ENNReal.ofReal p * ENNReal.ofReal (gZ c (s * r) (ρ i)) :=
        Finset.sum_le_sum fun i _ ↦ hi i
    _ = ENNReal.ofReal p * ∑ i, ENNReal.ofReal (gZ c (s * r) (ρ i)) := by rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal p * (ENNReal.ofReal (G * r ^ d) * ENNReal.ofReal (|C| * W)) :=
        mul_le_mul le_rfl hsum (by simp) (by simp)
    _ = _ := by
        have e1 : r ^ (d - ((j : ℝ) + 1)) = r ^ (-((j + 1 : ℕ) : ℝ)) * r ^ d := by
          rw [← Real.rpow_add hr]
          congr 1
          push_cast
          ring
        rw [← ENNReal.ofReal_mul (mul_nonneg hG hrd), ← ENNReal.ofReal_mul hp, hpe, e1,
          Real.mul_rpow hs.le hr.le]
        congr 1
        ring

/-! ### The test bound (S2) -/

private theorem la_conj_e (t : ℝ) : (starRingEnd ℂ) (Complex.exp (-(t : ℂ) * Complex.I)) =
    Complex.exp ((t : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

private theorem la_test_pt (φ : E m → ℂ) (hφ1 : ∀ y, ‖φ y‖ ≤ 1) {b : ℝ} (hb : 0 < b)
    (y y' : E m) :
    ‖∫ ξ : E m, φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
      (starRingEnd ℂ) (φ y' * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)) *
      ((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ ≤
      (Real.pi / b) ^ ((m : ℝ) / 2) * Real.exp (-(dist y y' ^ 2 / (4 * b))) := by
  have hb' : 0 < ((b : ℂ)).re := by simpa using hb
  have g := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E m) hb' (-Complex.I) (y - y')
  have e : ∀ ξ : E m, φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
      (starRingEnd ℂ) (φ y' * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)) *
      ((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) = (φ y * (starRingEnd ℂ) (φ y')) *
        Complex.exp (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
          (-Complex.I) * ((inner ℝ (y - y') ξ : ℝ) : ℂ)) := by
    intro ξ
    have e1 : Complex.exp (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
        (-Complex.I) * ((inner ℝ (y - y') ξ : ℝ) : ℂ)) =
        Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
          Complex.exp ((inner ℝ y' ξ : ℝ) * Complex.I) *
            ((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, inner_sub_left]
      congr 1
      push_cast
      ring
    rw [e1, map_mul, la_conj_e]
    ring
  have e2 : ∫ ξ : E m, φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
      (starRingEnd ℂ) (φ y' * Complex.exp (-(inner ℝ y' ξ : ℝ) * Complex.I)) *
      ((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) = (φ y * (starRingEnd ℂ) (φ y')) *
        ∫ ξ : E m, Complex.exp (-(b : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
          (-Complex.I) * ((inner ℝ (y - y') ξ : ℝ) : ℂ)) :=
    (integral_congr_ae (ae_of_all _ e)).trans (integral_const_mul _ _)
  have n1 : ‖((Real.pi : ℂ) / (b : ℂ)) ^ ((Module.finrank ℝ (E m) : ℂ) / 2)‖ =
      (Real.pi / b) ^ ((m : ℝ) / 2) := by
    have e3 : ((Module.finrank ℝ (E m) : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) := by
      rw [finrank_euclideanSpace_fin]
      simp
    rw [e3, ← Complex.ofReal_div, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos Real.pi_pos hb),
      Complex.ofReal_re]
  have n2 : ‖Complex.exp ((-Complex.I) ^ 2 * (‖y - y'‖ : ℂ) ^ 2 / (4 * (b : ℂ)))‖ =
      Real.exp (-(dist y y' ^ 2 / (4 * b))) := by
    have e4 : (-Complex.I) ^ 2 * (‖y - y'‖ : ℂ) ^ 2 / (4 * (b : ℂ)) =
        ((-(‖y - y'‖ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
      rw [neg_sq, Complex.I_sq]
      push_cast
      ring
    rw [e4, Complex.norm_exp, Complex.ofReal_re, dist_eq_norm]
  have hp : 0 ≤ (Real.pi / b) ^ ((m : ℝ) / 2) * Real.exp (-(dist y y' ^ 2 / (4 * b))) :=
    mul_nonneg (Real.rpow_nonneg (div_pos Real.pi_pos hb).le _) (Real.exp_nonneg _)
  rw [e2, g, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, n1, n2]
  exact mul_le_of_le_one_left hp (mul_le_one₀ (hφ1 y) (norm_nonneg _) (hφ1 y'))

private theorem la_cont_e : Continuous fun q : E m × E m ↦
    Complex.exp (-(inner ℝ q.1 q.2 : ℝ) * Complex.I) := by fun_prop

private theorem la_test_aux (β : Measure (E m)) [IsFiniteMeasure β] {φ : E m → ℂ} (hφ : Measurable φ)
    (hφ1 : ∀ y, ‖φ y‖ ≤ 1) {b : ℝ} (hb : 0 < b)
    (Ψ : E m → ℂ) (hΨ : ∀ ξ, Ψ ξ =
      ∫ y, φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) ∂β)
    (H : E m → E m × E m → ℂ) (hH : ∀ ξ q, H ξ q =
      φ q.1 * Complex.exp (-(inner ℝ q.1 ξ : ℝ) * Complex.I) *
      (starRingEnd ℂ) (φ q.2 * Complex.exp (-(inner ℝ q.2 ξ : ℝ) * Complex.I)) *
      ((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ)) :
    ∫⁻ ξ : E m, ‖∫ y, φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) ∂β‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)) ≤
      ENNReal.ofReal ((Real.pi / b) ^ ((m : ℝ) / 2)) *
        ∫⁻ y, ∫⁻ y', ENNReal.ofReal (Real.exp (-(dist y y' ^ 2 / (4 * b)))) ∂β ∂β := by
  have hHn : ∀ ξ q, ‖H ξ q‖ ≤ Real.exp (-b * ‖ξ‖ ^ 2) := by
    intro ξ q
    rw [hH, norm_mul, norm_mul, RCLike.norm_conj, norm_mul (φ q.1), norm_mul (φ q.2), la_norm_e,
      la_norm_e, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (Real.exp_nonneg _)
      (mul_le_one₀ (hφ1 q.1) (norm_nonneg _) (hφ1 q.2))
  have hHm : Measurable (Function.uncurry H) := by
    have c1 : Continuous fun p : E m × (E m × E m) ↦
        Complex.exp (-(inner ℝ p.2.1 p.1 : ℝ) * Complex.I) := by fun_prop
    have c2 : Continuous fun p : E m × (E m × E m) ↦
        Complex.exp (-(inner ℝ p.2.2 p.1 : ℝ) * Complex.I) := by fun_prop
    have c3 : Continuous fun p : E m × (E m × E m) ↦ ((Real.exp (-b * ‖p.1‖ ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    have d1 : Measurable fun p : E m × (E m × E m) ↦ φ p.2.1 :=
      hφ.comp (measurable_fst.comp measurable_snd)
    have d2 : Measurable fun p : E m × (E m × E m) ↦ φ p.2.2 :=
      hφ.comp (measurable_snd.comp measurable_snd)
    have f1 := d1.mul c1.measurable
    have f2 := Complex.continuous_conj.measurable.comp (d2.mul c2.measurable)
    have e : Function.uncurry H = fun p : E m × (E m × E m) ↦
        φ p.2.1 * Complex.exp (-(inner ℝ p.2.1 p.1 : ℝ) * Complex.I) *
        (starRingEnd ℂ) (φ p.2.2 * Complex.exp (-(inner ℝ p.2.2 p.1 : ℝ) * Complex.I)) *
        ((Real.exp (-b * ‖p.1‖ ^ 2) : ℝ) : ℂ) := by
      funext p
      exact hH p.1 p.2
    rw [e]
    exact (f1.mul f2).mul c3.measurable
  have hHi : Integrable (Function.uncurry H) ((volume : Measure (E m)).prod (β.prod β)) :=
    ((la_gauss (m := m) hb).comp_fst (β.prod β)).mono' hHm.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun p ↦ hHn p.1 p.2)
  have h1 : ∀ ξ, ∫ q, H ξ q ∂(β.prod β) =
      ((‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    intro ξ
    have s1 : ∫ q, H ξ q ∂(β.prod β) =
        ∫ q : E m × E m, (φ q.1 * Complex.exp (-(inner ℝ q.1 ξ : ℝ) * Complex.I) *
          (starRingEnd ℂ) (φ q.2 * Complex.exp (-(inner ℝ q.2 ξ : ℝ) * Complex.I))) *
          ((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) ∂(β.prod β) :=
      integral_congr_ae (ae_of_all _ fun q ↦ hH ξ q)
    have s2 : ∫ q : E m × E m, φ q.1 * Complex.exp (-(inner ℝ q.1 ξ : ℝ) * Complex.I) *
          (starRingEnd ℂ) (φ q.2 * Complex.exp (-(inner ℝ q.2 ξ : ℝ) * Complex.I)) ∂(β.prod β) =
        (∫ y, φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) ∂β) *
          ∫ y, (starRingEnd ℂ) (φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) ∂β :=
      integral_prod_mul (μ := β) (ν := β)
        (fun y ↦ φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I))
        (fun y ↦ (starRingEnd ℂ) (φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)))
    rw [s1, integral_mul_const, s2, integral_conj, ← hΨ ξ, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  have hI : Integrable fun ξ : E m ↦ ‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2) := by
    refine hHi.integral_prod_left.norm.congr (ae_of_all _ fun ξ ↦ ?_)
    show ‖∫ q, H ξ q ∂(β.prod β)‖ = ‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2)
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
  have l1 : ∫⁻ ξ : E m, ‖∫ y, φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) ∂β‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)) =
        ENNReal.ofReal (∫ ξ : E m, ‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun ξ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hΨ]
  have l2 : ((∫ ξ : E m, ‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      ∫ q, (∫ ξ, H ξ q) ∂(β.prod β) := by
    have s1 : ((∫ ξ : E m, ‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
        ∫ ξ : E m, ((‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) :=
      integral_complex_ofReal.symm
    rw [s1]
    exact (integral_congr_ae (ae_of_all _ fun ξ ↦ (h1 ξ).symm)).trans
      (integral_integral_swap hHi)
  have hK : 0 ≤ (Real.pi / b) ^ ((m : ℝ) / 2) := Real.rpow_nonneg (div_pos Real.pi_pos hb).le _
  have h3 : ∀ q : E m × E m, ‖∫ ξ, H ξ q‖ₑ ≤ ENNReal.ofReal ((Real.pi / b) ^ ((m : ℝ) / 2)) *
      ENNReal.ofReal (Real.exp (-(dist q.1 q.2 ^ 2 / (4 * b)))) := by
    intro q
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hK]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ ξ, H ξ q = ∫ ξ : E m, φ q.1 * Complex.exp (-(inner ℝ q.1 ξ : ℝ) * Complex.I) *
      (starRingEnd ℂ) (φ q.2 * Complex.exp (-(inner ℝ q.2 ξ : ℝ) * Complex.I)) *
      ((Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ) := integral_congr_ae (ae_of_all _ fun ξ ↦ hH ξ q)
    rw [e]
    exact la_test_pt φ hφ1 hb q.1 q.2
  have hc : Continuous fun q : E m × E m ↦ Real.exp (-(dist q.1 q.2 ^ 2 / (4 * b))) :=
    Real.continuous_exp.comp (((continuous_fst.dist continuous_snd).pow 2).div_const _).neg
  have hm : Measurable fun q : E m × E m ↦
      ENNReal.ofReal (Real.exp (-(dist q.1 q.2 ^ 2 / (4 * b)))) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  rw [l1]
  calc ENNReal.ofReal (∫ ξ : E m, ‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2))
      ≤ ‖((∫ ξ : E m, ‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ₑ := by
        rw [← ofReal_norm, Complex.norm_real]
        exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
    _ = ‖∫ q, (∫ ξ, H ξ q) ∂(β.prod β)‖ₑ := by rw [l2]
    _ ≤ ∫⁻ q, ‖∫ ξ, H ξ q‖ₑ ∂(β.prod β) := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ q : E m × E m, ENNReal.ofReal ((Real.pi / b) ^ ((m : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp (-(dist q.1 q.2 ^ 2 / (4 * b)))) ∂(β.prod β) :=
        lintegral_mono fun q ↦ h3 q
    _ = ENNReal.ofReal ((Real.pi / b) ^ ((m : ℝ) / 2)) * ∫⁻ q : E m × E m,
          ENNReal.ofReal (Real.exp (-(dist q.1 q.2 ^ 2 / (4 * b)))) ∂(β.prod β) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun x ↦ ENNReal.ofReal ((Real.pi / b) ^ ((m : ℝ) / 2)) * x)
        (lintegral_prod _ hm.aemeasurable)

private theorem la_test (β : Measure (E m)) [IsFiniteMeasure β] {φ : E m → ℂ} (hφ : Measurable φ)
    (hφ1 : ∀ y, ‖φ y‖ ≤ 1) {b : ℝ} (hb : 0 < b) :
    ∫⁻ ξ : E m, ‖∫ y, φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) ∂β‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)) ≤
      ENNReal.ofReal ((Real.pi / b) ^ ((m : ℝ) / 2)) *
        ∫⁻ y, ∫⁻ y', ENNReal.ofReal (Real.exp (-(dist y y' ^ 2 / (4 * b)))) ∂β ∂β :=
  la_test_aux β hφ hφ1 hb _ (fun _ ↦ rfl) _ (fun _ _ ↦ rfl)

/-! ### Duality with free weights -/

private theorem la_amgm {ε x y : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ ε * x ^ 2 + ε⁻¹ * y ^ 2 := by
  have h1 : 0 ≤ ε⁻¹ * (ε * x - y) ^ 2 := mul_nonneg (inv_pos.2 hε).le (sq_nonneg _)
  have h3 : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
  have h2 : ε⁻¹ * (ε * x - y) ^ 2 = ε * x ^ 2 - 2 * (x * y) + ε⁻¹ * y ^ 2 := by
    calc ε⁻¹ * (ε * x - y) ^ 2
        = ε⁻¹ * ε * (ε * x ^ 2 - 2 * (x * y)) + ε⁻¹ * y ^ 2 := by ring
      _ = _ := by rw [h3, one_mul]
  rw [h2] at h1
  have h4 := mul_nonneg hx hy
  linarith

private theorem la_Fwt_meas (α : Measure (E m)) [IsFiniteMeasure α] {g : E m → ℝ}
    (hc : Continuous g) : StronglyMeasurable (Fwt α g) := by
  have m0 : StronglyMeasurable fun q : E m × E m ↦ charFun α q.2 :=
    stronglyMeasurable_charFun.comp_measurable measurable_snd
  have m1 : StronglyMeasurable fun q : E m × E m ↦
      Complex.exp (-(inner ℝ q.1 q.2 : ℝ) * Complex.I) := (la_cont_e (m := m)).stronglyMeasurable
  have m2 : StronglyMeasurable fun q : E m × E m ↦ ((g q.2 : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp (hc.comp continuous_snd)).stronglyMeasurable
  have h : StronglyMeasurable fun q : E m × E m ↦
      charFun α q.2 * Complex.exp (-(inner ℝ q.1 q.2 : ℝ) * Complex.I) * ((g q.2 : ℝ) : ℂ) :=
    (m0.mul m1).mul m2
  have h' := h.integral_prod_right' (ν := (volume : Measure (E m)))
  exact h'

private theorem la_core (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {g : E m → ℝ} (hg : Integrable g) (hc : Continuous g) {B b : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (hgb : ∀ ξ, |g ξ| ≤ B * Real.exp (-b * ‖ξ‖ ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y, ‖Fwt α g y‖ₑ ∂β ≤
      ENNReal.ofReal ε * (∫⁻ ξ : E m, ‖charFun α ξ‖ₑ ^ 2 * ‖g ξ‖ₑ) +
      ENNReal.ofReal (ε⁻¹ * B) * (ENNReal.ofReal ((Real.pi / b) ^ ((m : ℝ) / 2)) *
        ∫⁻ y, ∫⁻ y', ENNReal.ofReal (Real.exp (-(dist y y' ^ 2 / (4 * b)))) ∂β ∂β) := by
  have hF := la_Fwt_meas α hc
  obtain ⟨F, hFe⟩ : ∃ F : E m → ℂ, F = Fwt α g := ⟨_, rfl⟩
  rw [← hFe] at hF ⊢
  obtain ⟨φ, hφ⟩ : ∃ φ : E m → ℂ, ∀ y, φ y = (starRingEnd ℂ) (F y) / ((‖F y‖ : ℝ) : ℂ) :=
    ⟨fun y ↦ (starRingEnd ℂ) (F y) / ((‖F y‖ : ℝ) : ℂ), fun _ ↦ rfl⟩
  have hφm : Measurable φ := by
    rw [show φ = fun y ↦ (starRingEnd ℂ) (F y) / ((‖F y‖ : ℝ) : ℂ) from funext hφ]
    exact (Complex.continuous_conj.measurable.comp hF.measurable).div
      (Complex.measurable_ofReal.comp hF.measurable.norm)
  have hφ1 : ∀ y, ‖φ y‖ ≤ 1 := by
    intro y
    rw [hφ, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  have hφF : ∀ y, F y * φ y = ((‖F y‖ : ℝ) : ℂ) := by
    intro y
    rw [hφ, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div,
      pow_two, mul_self_div_self]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : E m → ℂ, ∀ ξ, Ψ ξ =
      ∫ y, φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) ∂β :=
    ⟨fun ξ ↦ ∫ y, φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) ∂β, fun _ ↦ rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : E m → E m → ℂ, ∀ ξ y, K ξ y = charFun α ξ *
      Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) * ((g ξ : ℝ) : ℂ) * φ y :=
    ⟨fun ξ y ↦ charFun α ξ *
      Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) * ((g ξ : ℝ) : ℂ) * φ y, fun _ _ ↦ rfl⟩
  have hKi : Integrable (Function.uncurry K) ((volume : Measure (E m)).prod β) := by
    have m0 : StronglyMeasurable fun q : E m × E m ↦ charFun α q.1 :=
      stronglyMeasurable_charFun.comp_measurable measurable_fst
    have m1 : StronglyMeasurable fun q : E m × E m ↦
        Complex.exp (-(inner ℝ q.2 q.1 : ℝ) * Complex.I) :=
      Continuous.stronglyMeasurable (by fun_prop)
    have m2 : StronglyMeasurable fun q : E m × E m ↦ ((g q.1 : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp (hc.comp continuous_fst)).stronglyMeasurable
    have m3 : StronglyMeasurable fun q : E m × E m ↦ φ q.2 :=
      (hφm.comp measurable_snd).stronglyMeasurable
    have e : Function.uncurry K = fun q : E m × E m ↦ charFun α q.1 *
        Complex.exp (-(inner ℝ q.2 q.1 : ℝ) * Complex.I) * ((g q.1 : ℝ) : ℂ) * φ q.2 := by
      funext q
      exact hK q.1 q.2
    rw [e]
    refine ((hg.norm.const_mul (α.real univ)).comp_fst β).mono'
      (((m0.mul m1).mul m2).mul m3).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    show ‖charFun α q.1 * Complex.exp (-(inner ℝ q.2 q.1 : ℝ) * Complex.I) *
      ((g q.1 : ℝ) : ℂ) * φ q.2‖ ≤ α.real univ * ‖g q.1‖
    rw [norm_mul, norm_mul, norm_mul, la_norm_e, mul_one, Complex.norm_real]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hφ1 q.2)).trans
      (mul_le_mul_of_nonneg_right (norm_charFun_le q.1) (norm_nonneg _))
  have hy : ∀ y, ∫ ξ, K ξ y = ((‖F y‖ : ℝ) : ℂ) := by
    intro y
    have s1 : ∫ ξ, K ξ y = ∫ ξ : E m, charFun α ξ *
        Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) * ((g ξ : ℝ) : ℂ) * φ y :=
      integral_congr_ae (ae_of_all _ fun ξ ↦ hK ξ y)
    have s2 : F y = ∫ ξ : E m, charFun α ξ *
        Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) * ((g ξ : ℝ) : ℂ) := by rw [hFe]; rfl
    rw [← hφF y, s1, integral_mul_const, ← s2]
  have hξ : ∀ ξ, ∫ y, K ξ y ∂β = charFun α ξ * ((g ξ : ℝ) : ℂ) * Ψ ξ := by
    intro ξ
    have s1 : ∀ y, K ξ y = charFun α ξ * ((g ξ : ℝ) : ℂ) *
        (φ y * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) := by
      intro y
      rw [hK]
      ring
    rw [hΨ]
    exact (integral_congr_ae (ae_of_all _ s1)).trans (integral_const_mul _ _)
  have hn : Integrable (fun y ↦ ‖F y‖) β := by
    refine hKi.integral_prod_right.norm.congr (ae_of_all _ fun y ↦ ?_)
    show ‖∫ ξ, K ξ y‖ = ‖F y‖
    rw [hy, Complex.norm_real, norm_norm]
  have l1 : ((∫ y, ‖F y‖ ∂β : ℝ) : ℂ) = ∫ ξ : E m, charFun α ξ * ((g ξ : ℝ) : ℂ) * Ψ ξ := by
    have s1 : ((∫ y, ‖F y‖ ∂β : ℝ) : ℂ) = ∫ y, ((‖F y‖ : ℝ) : ℂ) ∂β :=
      integral_complex_ofReal.symm
    rw [s1]
    exact ((integral_congr_ae (ae_of_all _ fun y ↦ (hy y).symm)).trans
      (integral_integral_swap hKi).symm).trans (integral_congr_ae (ae_of_all _ hξ))
  have hp : ∀ ξ, ‖charFun α ξ * ((g ξ : ℝ) : ℂ) * Ψ ξ‖ₑ ≤
      ENNReal.ofReal ε * (‖charFun α ξ‖ₑ ^ 2 * ‖g ξ‖ₑ) + ENNReal.ofReal (ε⁻¹ * B) *
        (‖Ψ ξ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2))) := by
    intro ξ
    have hε' : 0 ≤ ε⁻¹ := (inv_pos.2 hε).le
    have a0 : ‖g ξ‖ ≤ B * Real.exp (-b * ‖ξ‖ ^ 2) := by
      rw [Real.norm_eq_abs]
      exact hgb ξ
    have a1 := mul_le_mul_of_nonneg_right
      (la_amgm hε (norm_nonneg (charFun α ξ)) (norm_nonneg (Ψ ξ))) (norm_nonneg (g ξ))
    have a2 := mul_le_mul_of_nonneg_left a0 (mul_nonneg hε' (sq_nonneg ‖Ψ ξ‖))
    have a3 : ‖charFun α ξ‖ * ‖g ξ‖ * ‖Ψ ξ‖ ≤ ε * (‖charFun α ξ‖ ^ 2 * ‖g ξ‖) +
        ε⁻¹ * B * (‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2)) := by
      calc ‖charFun α ξ‖ * ‖g ξ‖ * ‖Ψ ξ‖ = ‖charFun α ξ‖ * ‖Ψ ξ‖ * ‖g ξ‖ := by ring
        _ ≤ (ε * ‖charFun α ξ‖ ^ 2 + ε⁻¹ * ‖Ψ ξ‖ ^ 2) * ‖g ξ‖ := a1
        _ = ε * (‖charFun α ξ‖ ^ 2 * ‖g ξ‖) + ε⁻¹ * ‖Ψ ξ‖ ^ 2 * ‖g ξ‖ := by ring
        _ ≤ ε * (‖charFun α ξ‖ ^ 2 * ‖g ξ‖) +
            ε⁻¹ * ‖Ψ ξ‖ ^ 2 * (B * Real.exp (-b * ‖ξ‖ ^ 2)) := add_le_add le_rfl a2
        _ = _ := by ring
    have t1 : ENNReal.ofReal (ε * (‖charFun α ξ‖ ^ 2 * ‖g ξ‖)) =
        ENNReal.ofReal ε * (‖charFun α ξ‖ₑ ^ 2 * ‖g ξ‖ₑ) := by
      rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
    have t2 : ENNReal.ofReal (ε⁻¹ * B * (‖Ψ ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2))) =
        ENNReal.ofReal (ε⁻¹ * B) * (‖Ψ ξ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hε' hB), ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [← t1, ← t2, ← ENNReal.ofReal_add
      (mul_nonneg hε.le (mul_nonneg (sq_nonneg _) (norm_nonneg _)))
      (mul_nonneg (mul_nonneg hε' hB) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))),
      ← ofReal_norm, norm_mul, norm_mul, Complex.norm_real]
    exact ENNReal.ofReal_le_ofReal a3
  have hm1 : Measurable fun ξ : E m ↦ ENNReal.ofReal ε * (‖charFun α ξ‖ₑ ^ 2 * ‖g ξ‖ₑ) :=
    ((((measurable_charFun (μ := α)).enorm).pow_const 2).mul hc.measurable.enorm).const_mul _
  have ht : ∫⁻ ξ : E m, ‖Ψ ξ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)) ≤
      ENNReal.ofReal ((Real.pi / b) ^ ((m : ℝ) / 2)) *
        ∫⁻ y, ∫⁻ y', ENNReal.ofReal (Real.exp (-(dist y y' ^ 2 / (4 * b)))) ∂β ∂β := by
    refine le_trans (le_of_eq ?_) (la_test β hφm hφ1 hb)
    exact lintegral_congr fun ξ ↦ by rw [hΨ]
  calc ∫⁻ y, ‖F y‖ₑ ∂β = ENNReal.ofReal (∫ y, ‖F y‖ ∂β) := by
        rw [ofReal_integral_eq_lintegral_ofReal hn (ae_of_all _ fun y ↦ norm_nonneg _)]
        exact lintegral_congr fun y ↦ (ofReal_norm _).symm
    _ ≤ ‖((∫ y, ‖F y‖ ∂β : ℝ) : ℂ)‖ₑ := by
        rw [← ofReal_norm, Complex.norm_real]
        exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
    _ = ‖∫ ξ : E m, charFun α ξ * ((g ξ : ℝ) : ℂ) * Ψ ξ‖ₑ := by rw [l1]
    _ ≤ ∫⁻ ξ : E m, ‖charFun α ξ * ((g ξ : ℝ) : ℂ) * Ψ ξ‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ ξ : E m, (ENNReal.ofReal ε * (‖charFun α ξ‖ₑ ^ 2 * ‖g ξ‖ₑ) + ENNReal.ofReal (ε⁻¹ * B) *
        (‖Ψ ξ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)))) := lintegral_mono fun ξ ↦ hp ξ
    _ = ENNReal.ofReal ε * (∫⁻ ξ : E m, ‖charFun α ξ‖ₑ ^ 2 * ‖g ξ‖ₑ) + ENNReal.ofReal (ε⁻¹ * B) *
        ∫⁻ ξ : E m, ‖Ψ ξ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖ξ‖ ^ 2)) := by
        rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul le_rfl ht (by simp) (by simp))

/-! ### Rotations -/

private theorem la_rot_iso (Q : OO j) (y : E (j + 1)) : rot Q y = orthIso Q y := rfl

private theorem la_rot_mul (Q R : OO j) (y : E (j + 1)) : rot (Q * R) y = rot Q (rot R y) := by
  have h := Matrix.toLpLin_mul_same (p := 2) (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)
    (R : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ)
  exact LinearMap.congr_fun h y

private theorem la_rot_smul (Q : OO j) (t : ℝ) (y : E (j + 1)) : rot Q (t • y) = t • rot Q y := by
  unfold rot
  exact map_smul _ t y

private theorem la_exists_rot {u v : E (j + 1)} (h : ‖u‖ = ‖v‖) : ∃ R : OO j, rot R u = v := by
  obtain ⟨f, hf⟩ : ∃ f : E (j + 1) ≃ₗᵢ[ℝ] E (j + 1), f u = v :=
    ⟨Submodule.reflection (Submodule.span ℝ {u - v})ᗮ, Submodule.reflection_sub h⟩
  have hmem := LinearIsometryEquiv.toMatrix_mem_unitaryGroup f
    (EuclideanSpace.basisFun (Fin (j + 1)) ℝ) (EuclideanSpace.basisFun (Fin (j + 1)) ℝ)
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [← hf]
  unfold rot
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.congr_fun (Matrix.toLin_toMatrix _ _ _) u

private theorem la_exists_rot' {u x : E (j + 1)} (h : ‖x‖ ≤ ‖u‖) :
    ∃ R : OO j, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = t • rot R u := by
  by_cases hx : x = 0
  · exact ⟨1, 0, le_rfl, zero_le_one, by rw [hx, zero_smul]⟩
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu0 : 0 < ‖u‖ := hx0.trans_le h
    have hn : ‖u‖ = ‖(‖u‖ / ‖x‖) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hu0 hx0).le, div_mul_cancel₀ _ hx0.ne']
    obtain ⟨R, hR⟩ := la_exists_rot hn
    refine ⟨R, ‖x‖ / ‖u‖, (div_pos hx0 hu0).le, (div_le_one hu0).2 h, ?_⟩
    rw [hR, smul_smul, div_mul_div_cancel₀ hu0.ne', div_self hx0.ne', one_smul]

private theorem la_haar_right (R : OO j) {S : Set (OO j)} (hS : MeasurableSet S) :
    haarO (j + 1) ((fun Q ↦ Q * R) ⁻¹' S) = haarO (j + 1) S := by
  haveI hH : (haarO (j + 1)).IsHaarMeasure := by
    unfold haarO
    infer_instance
  have hm : Measurable fun Q : OO j ↦ Q * R := (continuous_id.mul continuous_const).measurable
  haveI : IsProbabilityMeasure ((haarO (j + 1)).map fun Q : OO j ↦ Q * R) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  haveI : ((haarO (j + 1)).map fun Q : OO j ↦ Q * R).IsHaarMeasure :=
    Measure.isHaarMeasure_map_mul_right (haarO (j + 1)) R
  have e : (haarO (j + 1)).map (fun Q : OO j ↦ Q * R) = haarO (j + 1) :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  rw [← Measure.map_apply hm hS, e]

private theorem la_slab_vol (ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) :
    (volume : Measure (E (j + 1))) {y | ‖y‖ ≤ ρ ∧ |y 0| ≤ s} ≤
      ENNReal.ofReal (2 * s * (2 * ρ) ^ j) := by
  obtain ⟨b, hb⟩ : ∃ b : Fin (j + 1) → ℝ, b = Fin.cons s fun _ ↦ ρ := ⟨_, rfl⟩
  have hsub : {y : E (j + 1) | ‖y‖ ≤ ρ ∧ |y 0| ≤ s} ⊆
      (WithLp.ofLp : E (j + 1) → Fin (j + 1) → ℝ) ⁻¹' Set.Icc (fun i ↦ -b i) b := by
    rintro y ⟨h1, h2⟩
    have h3 : ∀ i, |y i| ≤ b i := by
      intro i
      rw [hb]
      refine Fin.cases ?_ (fun l ↦ ?_) i
      · exact h2
      · have h4 := PiLp.norm_apply_le y l.succ
        rw [Real.norm_eq_abs] at h4
        exact h4.trans h1
    show (fun i ↦ -b i) ≤ WithLp.ofLp y ∧ WithLp.ofLp y ≤ b
    exact ⟨fun i ↦ (abs_le.1 (h3 i)).1, fun i ↦ (abs_le.1 (h3 i)).2⟩
  refine (measure_mono hsub).trans ?_
  rw [(PiLp.volume_preserving_ofLp (Fin (j + 1))).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_succ]
  have e0 : b 0 - -b 0 = 2 * s := by rw [hb, Fin.cons_zero]; ring
  have e1 : ∀ l : Fin j, b l.succ - -b l.succ = 2 * ρ := by
    intro l
    rw [hb, Fin.cons_succ]
    ring
  simp only [e0, e1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine le_of_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two hs),
    ENNReal.ofReal_pow (mul_nonneg zero_le_two hρ)]

/-- The first rotated coordinate is small only for few rotations. -/
private theorem la_haar_slab (j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ξ : E (j + 1)) (s : ℝ), 0 < s →
    ENNReal.ofReal ‖ξ‖ * haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ s} ≤ ENNReal.ofReal (K * s) := by
  have hv0 : 0 < (volume : Measure (E (j + 1))) (Metric.closedBall 0 1) :=
    Metric.measure_closedBall_pos _ _ one_pos
  have hv1 : (volume : Measure (E (j + 1))) (Metric.closedBall 0 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ((volume : Measure (E (j + 1))) (Metric.closedBall 0 1)).toReal :=
    ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hV]; exact ENNReal.toReal_pos hv0.ne' hv1
  have hVe : (volume : Measure (E (j + 1))) (Metric.closedBall 0 1) = ENNReal.ofReal V := by
    rw [hV, ENNReal.ofReal_toReal hv1]
  refine ⟨2 * 2 ^ j / V, by positivity, fun ξ s hs ↦ ?_⟩
  have hcr : Continuous fun q : E (j + 1) × OO j ↦ (rot q.2 q.1) 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (la_cont_rot continuous_snd continuous_fst)
  have hTm : ∀ x : E (j + 1), MeasurableSet {Q : OO j | |(rot Q x) 0| ≤ s} := by
    intro x
    have h : Continuous fun Q : OO j ↦ (rot Q x) 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (la_cont_rot continuous_id continuous_const)
    exact (isClosed_le h.abs continuous_const).measurableSet
  rcases (norm_nonneg ξ).eq_or_lt with h0 | h0
  · rw [← h0, ENNReal.ofReal_zero, zero_mul]
    simp
  have ha : ∀ x ∈ Metric.closedBall (0 : E (j + 1)) ‖ξ‖,
      haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ s} ≤
        haarO (j + 1) {Q : OO j | |(rot Q x) 0| ≤ s} := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    obtain ⟨R, t, ht0, ht1, hxt⟩ := la_exists_rot' hx
    rw [← la_haar_right R (hTm ξ)]
    refine measure_mono fun Q hQ ↦ ?_
    have hQ' : |(rot (Q * R) ξ) 0| ≤ s := hQ
    rw [la_rot_mul] at hQ'
    show |(rot Q x) 0| ≤ s
    rw [hxt, la_rot_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans hQ'
  obtain ⟨S, hSe⟩ : ∃ S : Set (E (j + 1) × OO j), S = {q | ‖q.1‖ ≤ ‖ξ‖ ∧ |(rot q.2 q.1) 0| ≤ s} :=
    ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    rw [hSe]
    have c1 : IsClosed {q : E (j + 1) × OO j | ‖q.1‖ ≤ ‖ξ‖} :=
      isClosed_le continuous_fst.norm continuous_const
    have c2 : IsClosed {q : E (j + 1) × OO j | |(rot q.2 q.1) 0| ≤ s} :=
      isClosed_le hcr.abs continuous_const
    exact c1.measurableSet.inter c2.measurableSet
  have hb1 : haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ s} *
      (volume : Measure (E (j + 1))) (Metric.closedBall 0 ‖ξ‖) ≤
        ((volume : Measure (E (j + 1))).prod (haarO (j + 1))) S := by
    have hle : ∀ x ∈ Metric.closedBall (0 : E (j + 1)) ‖ξ‖,
        haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ s} ≤ haarO (j + 1) (Prod.mk x ⁻¹' S) := by
      intro x hx
      refine (ha x hx).trans (measure_mono fun Q hQ ↦ ?_)
      rw [mem_closedBall_zero_iff] at hx
      show (x, Q) ∈ S
      rw [hSe]
      show ‖x‖ ≤ ‖ξ‖ ∧ |(rot Q x) 0| ≤ s
      exact ⟨hx, hQ⟩
    calc haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ s} *
          (volume : Measure (E (j + 1))) (Metric.closedBall 0 ‖ξ‖)
        = ∫⁻ _ in Metric.closedBall (0 : E (j + 1)) ‖ξ‖,
            haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ s} := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Metric.closedBall (0 : E (j + 1)) ‖ξ‖, haarO (j + 1) (Prod.mk x ⁻¹' S) :=
          setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hle
      _ ≤ ∫⁻ x : E (j + 1), haarO (j + 1) (Prod.mk x ⁻¹' S) := setLIntegral_le_lintegral _ _
      _ = _ := (Measure.prod_apply hSm).symm
  have hb2 : ((volume : Measure (E (j + 1))).prod (haarO (j + 1))) S ≤
      ENNReal.ofReal (2 * s * (2 * ‖ξ‖) ^ j) := by
    rw [Measure.prod_apply_symm hSm]
    calc ∫⁻ Q, volume ((fun x : E (j + 1) ↦ (x, Q)) ⁻¹' S) ∂haarO (j + 1)
        ≤ ∫⁻ _ : OO j, ENNReal.ofReal (2 * s * (2 * ‖ξ‖) ^ j) ∂haarO (j + 1) := by
          refine lintegral_mono fun Q ↦ ?_
          have c0 : Continuous fun y : E (j + 1) ↦ y 0 := PiLp.continuous_apply 2 _ 0
          have c1 : IsClosed {y : E (j + 1) | ‖y‖ ≤ ‖ξ‖} :=
            isClosed_le continuous_norm continuous_const
          have c2 : IsClosed {y : E (j + 1) | |y 0| ≤ s} := isClosed_le c0.abs continuous_const
          have hD : MeasurableSet {y : E (j + 1) | ‖y‖ ≤ ‖ξ‖ ∧ |y 0| ≤ s} :=
            c1.measurableSet.inter c2.measurableSet
          have e : (fun x : E (j + 1) ↦ (x, Q)) ⁻¹' S =
              (orthIso Q) ⁻¹' {y : E (j + 1) | ‖y‖ ≤ ‖ξ‖ ∧ |y 0| ≤ s} := by
            rw [hSe]
            ext x
            show (‖x‖ ≤ ‖ξ‖ ∧ |(rot Q x) 0| ≤ s) ↔
              (‖orthIso Q x‖ ≤ ‖ξ‖ ∧ |(orthIso Q x) 0| ≤ s)
            rw [LinearIsometryEquiv.norm_map, la_rot_iso]
          show volume ((fun x : E (j + 1) ↦ (x, Q)) ⁻¹' S) ≤ _
          rw [e, (orthIso Q).measurePreserving.measure_preimage hD.nullMeasurableSet]
          exact la_slab_vol _ _ (norm_nonneg _) hs.le
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hb3 := hb1.trans hb2
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ s}).toReal := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact ENNReal.toReal_nonneg
  have hpe : haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ s} = ENNReal.ofReal p := by
    rw [hp, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hr : (0 : ℝ) < ‖ξ‖ ^ j := pow_pos h0 j
  have hnn : 0 ≤ 2 * s * (2 * ‖ξ‖) ^ j :=
    mul_nonneg (mul_nonneg zero_le_two hs.le) (pow_nonneg (mul_nonneg zero_le_two h0.le) _)
  rw [hpe, Measure.addHaar_closedBall' _ _ (norm_nonneg ξ), finrank_euclideanSpace_fin, hVe,
    ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg ξ) _), ← ENNReal.ofReal_mul hp0,
    ENNReal.ofReal_le_ofReal_iff hnn] at hb3
  rw [hpe, ← ENNReal.ofReal_mul (norm_nonneg ξ)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : ‖ξ‖ ^ j * (‖ξ‖ * p * V) ≤ ‖ξ‖ ^ j * (2 * 2 ^ j * s) := by
    calc ‖ξ‖ ^ j * (‖ξ‖ * p * V) = p * (‖ξ‖ ^ (j + 1) * V) := by rw [pow_succ]; ring
      _ ≤ 2 * s * (2 * ‖ξ‖) ^ j := hb3
      _ = ‖ξ‖ ^ j * (2 * 2 ^ j * s) := by rw [mul_pow]; ring
  have h6 := le_of_mul_le_mul_left h5 hr
  rw [div_mul_eq_mul_div, le_div_iff₀ hV0]
  exact h6

/-! ### (S3), low part -/

private theorem la_glow_haar (M : ℕ) {M' : ℕ} {C₁ s K lam r : ℝ} (hC₁ : 0 ≤ C₁)
    (hr : 0 < r) (ξ : E (j + 1))
    (h1 : |gfull M r ξ| ≤ C₁ * (r * ‖ξ‖) * wSE M' (s * r) ξ)
    (h2 : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal ‖ξ‖ * haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ t} ≤ ENNReal.ofReal (K * t)) :
    ∫⁻ Q, ‖glow M lam r Q ξ‖ₑ ∂haarO (j + 1) ≤
      ENNReal.ofReal (2 * C₁ * K * r ^ lam) * ENNReal.ofReal (wSE M' (s * r) ξ) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * r ^ (lam - 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact mul_pos two_pos (Real.rpow_pos_of_pos hr _)
  have hTm : MeasurableSet {Q : OO j | |(rot Q ξ) 0| ≤ t} := by
    have h : Continuous fun Q : OO j ↦ (rot Q ξ) 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (la_cont_rot continuous_id continuous_const)
    exact (isClosed_le h.abs continuous_const).measurableSet
  have hw := la_wSE_nonneg M' (s * r) ξ
  have hq : 0 < r ^ (1 - lam) := Real.rpow_pos_of_pos hr _
  have hqt : r ^ (1 - lam) * t = 2 := by
    have e : r ^ (1 - lam) * r ^ (lam - 1) = 1 := by
      rw [← Real.rpow_add hr, show 1 - lam + (lam - 1) = 0 by ring, Real.rpow_zero]
    rw [ht]
    linear_combination 2 * e
  have hpt : ∀ Q : OO j, ‖glow M lam r Q ξ‖ₑ ≤
      ({Q : OO j | |(rot Q ξ) 0| ≤ t}).indicator (fun _ ↦ ‖gfull M r ξ‖ₑ) Q := by
    intro Q
    by_cases hQ : Q ∈ {Q : OO j | |(rot Q ξ) 0| ≤ t}
    · rw [Set.indicator_of_mem hQ, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨s0, s1⟩ := la_slo_mem lam r Q ξ
      rw [glow, norm_mul, Real.norm_of_nonneg s0]
      exact mul_le_of_le_one_right (norm_nonneg _) s1
    · rw [Set.indicator_of_notMem hQ]
      have hQ' : t < |(rot Q ξ) 0| := lt_of_not_ge hQ
      have h3 : 2 < r ^ (1 - lam) * |(rot Q ξ) 0| := by
        rw [← hqt]
        exact mul_lt_mul_of_pos_left hQ' hq
      have h4 : (r ^ (1 - lam) * (rot Q ξ) 0) ^ 2 = (r ^ (1 - lam) * |(rot Q ξ) 0|) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
      have h5 : 2 - (r ^ (1 - lam) * (rot Q ξ) 0) ^ 2 ≤ 0 := by
        rw [h4]
        nlinarith
      have h6 : slo lam r Q ξ = 0 := Real.smoothTransition.zero_of_nonpos h5
      have h7 : glow M lam r Q ξ = 0 := by rw [glow, h6, mul_zero]
      refine le_of_eq ?_
      rw [h7, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  have hP : 0 ≤ C₁ * r * wSE M' (s * r) ξ := mul_nonneg (mul_nonneg hC₁ hr.le) hw
  calc ∫⁻ Q, ‖glow M lam r Q ξ‖ₑ ∂haarO (j + 1)
      ≤ ∫⁻ Q, ({Q : OO j | |(rot Q ξ) 0| ≤ t}).indicator (fun _ ↦ ‖gfull M r ξ‖ₑ) Q
          ∂haarO (j + 1) := lintegral_mono fun Q ↦ hpt Q
    _ = ‖gfull M r ξ‖ₑ * haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ t} :=
        lintegral_indicator_const hTm _
    _ ≤ ENNReal.ofReal (C₁ * r * wSE M' (s * r) ξ) * ENNReal.ofReal ‖ξ‖ *
          haarO (j + 1) {Q : OO j | |(rot Q ξ) 0| ≤ t} := by
        refine mul_le_mul ?_ le_rfl (by simp) (by simp)
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hP, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq (by ring)))
    _ ≤ ENNReal.ofReal (C₁ * r * wSE M' (s * r) ξ) * ENNReal.ofReal (K * t) := by
        rw [mul_assoc]
        exact mul_le_mul le_rfl (h2 t ht0) (by simp) (by simp)
    _ = _ := by
        have e : r * r ^ (lam - 1) = r ^ lam := by
          have h := Real.rpow_add hr 1 (lam - 1)
          rw [Real.rpow_one, show 1 + (lam - 1) = lam by ring] at h
          exact h.symm
        rw [← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_mul' hw, ← e, ht]
        congr 1
        ring

private theorem la_piq (m : ℕ) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    (Real.pi / (q * r ^ 2)) ^ ((m : ℝ) / 2) =
      (Real.pi / q) ^ ((m : ℝ) / 2) * r ^ (-(m : ℝ)) := by
  have e : Real.pi / (q * r ^ 2) = Real.pi / q * r ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hr.le, Real.rpow_two, ← div_eq_mul_inv, div_div]
  rw [e, Real.mul_rpow (div_pos Real.pi_pos hq).le (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le, show -(2 : ℝ) * ((m : ℝ) / 2) = -(m : ℝ) by ring]

private theorem la_low_pt (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M) (h C lam : ℝ) :
    ∃ (M' : ℕ) (D₁ D₂ s : ℝ), k ≤ 4 * M' ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ 0 < s ∧
      ∀ (α β ν : Measure (E (j + 1))) [IsFiniteMeasure α] [IsFiniteMeasure β], β ≤ ν →
        Frost ν h C → ∀ r ε : ℝ, 0 < r → 0 < ε →
          ∫⁻ Q, ∫⁻ y, ‖Fwt α (glow M lam r Q) y‖ₑ ∂β ∂haarO (j + 1) ≤
            ENNReal.ofReal (ε * (D₁ * r ^ lam)) *
              (∫⁻ ξ : E (j + 1), ‖charFun α ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' (s * r) ξ)) +
            ENNReal.ofReal (ε⁻¹ * (D₂ * r ^ (h - ((j : ℝ) + 1)))) * β univ := by
  obtain ⟨M', hM'⟩ : ∃ M' : ℕ, M' = (k + 3) / 4 := ⟨_, rfl⟩
  have hk4 : k ≤ 4 * M' := by omega
  have hM2 : 4 * M' + 1 ≤ 2 * M := by omega
  obtain ⟨C₁, s, hC₁, hs, h1⟩ := la_gfull_wSE (j + 1) hM2
  obtain ⟨C₂, q, hC₂, hq, h2⟩ := la_gfull_gauss (j + 1) M
  obtain ⟨K, hK, h3⟩ := la_haar_slab j
  have hc : 0 < 1 / (4 * q) := by positivity
  obtain ⟨G, hG, h4⟩ := la_gauss_frost (X := E (j + 1)) hc h C
  have hPi : 0 ≤ (Real.pi / q) ^ (((j + 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_nonneg (div_pos Real.pi_pos hq).le _
  refine ⟨M', 2 * C₁ * K, C₂ * (Real.pi / q) ^ (((j + 1 : ℕ) : ℝ) / 2) * G, s, hk4,
    mul_nonneg (mul_nonneg zero_le_two hC₁) hK, mul_nonneg (mul_nonneg hC₂ hPi) hG, hs,
    fun α β ν _ _ hβν hν r ε hr hε ↦ ?_⟩
  have hb : 0 < q * r ^ 2 := by positivity
  have hε' : 0 ≤ ε⁻¹ := (inv_pos.2 hε).le
  have hpair : ∫⁻ y, ∫⁻ y', ENNReal.ofReal (Real.exp (-(dist y y' ^ 2 / (4 * (q * r ^ 2))))) ∂β ∂β ≤
      ENNReal.ofReal (G * r ^ h) * β univ := by
    calc ∫⁻ y, ∫⁻ y',
          ENNReal.ofReal (Real.exp (-(dist y y' ^ 2 / (4 * (q * r ^ 2))))) ∂β ∂β
        ≤ ∫⁻ _, ENNReal.ofReal (G * r ^ h) ∂β := by
          refine lintegral_mono fun y ↦ ?_
          refine le_trans (lintegral_mono' hβν le_rfl) (le_trans (le_of_eq ?_) (h4 ν hν y r hr))
          refine lintegral_congr fun y' ↦ ?_
          congr 2
          ring
      _ = _ := lintegral_const _
  have hT : ENNReal.ofReal (ε⁻¹ * C₂) *
      (ENNReal.ofReal ((Real.pi / (q * r ^ 2)) ^ (((j + 1 : ℕ) : ℝ) / 2)) *
        ∫⁻ y, ∫⁻ y', ENNReal.ofReal (Real.exp (-(dist y y' ^ 2 / (4 * (q * r ^ 2))))) ∂β ∂β) ≤
      ENNReal.ofReal (ε⁻¹ * (C₂ * (Real.pi / q) ^ (((j + 1 : ℕ) : ℝ) / 2) * G *
        r ^ (h - ((j : ℝ) + 1)))) * β univ := by
    have hX : 0 ≤ (Real.pi / (q * r ^ 2)) ^ (((j + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_nonneg (div_pos Real.pi_pos hb).le _
    refine (mul_le_mul le_rfl (mul_le_mul le_rfl hpair (by simp) (by simp))
      (by simp) (by simp)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hε' hC₂),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hε' hC₂) hX), la_piq (j + 1) hq hr]
    have e : r ^ (h - ((j : ℝ) + 1)) = r ^ (-((j + 1 : ℕ) : ℝ)) * r ^ h := by
      rw [← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    rw [e]
    congr 2
    ring
  have hQ : ∀ Q : OO j, ∫⁻ y, ‖Fwt α (glow M lam r Q) y‖ₑ ∂β ≤
      ENNReal.ofReal ε * (∫⁻ ξ : E (j + 1), ‖charFun α ξ‖ₑ ^ 2 * ‖glow M lam r Q ξ‖ₑ) +
      ENNReal.ofReal (ε⁻¹ * (C₂ * (Real.pi / q) ^ (((j + 1 : ℕ) : ℝ) / 2) * G *
        r ^ (h - ((j : ℝ) + 1)))) * β univ := by
    intro Q
    obtain ⟨hgi, hgc⟩ := la_int_glow M lam hr Q
    have hgb : ∀ ξ, |glow M lam r Q ξ| ≤ C₂ * Real.exp (-(q * r ^ 2) * ‖ξ‖ ^ 2) := by
      intro ξ
      obtain ⟨s0, s1⟩ := la_slo_mem lam r Q ξ
      rw [glow, abs_mul, abs_of_nonneg s0]
      exact (mul_le_of_le_one_right (abs_nonneg _) s1).trans (h2 r ξ hr)
    exact (la_core α β hgi hgc hb hC₂ hgb hε).trans (add_le_add le_rfl hT)
  have hmeas : Measurable fun x : OO j × E (j + 1) ↦
      ‖charFun α x.2‖ₑ ^ 2 * ‖glow M lam r x.1 x.2‖ₑ := by
    have c1 : Continuous fun x : OO j × E (j + 1) ↦ glow M lam r x.1 x.2 := by
      unfold glow
      exact ((la_cont_gfull M r).comp continuous_snd).mul
        (la_cont_slo2 (Q := fun x : OO j × E (j + 1) ↦ x.1) (ξ := fun x ↦ x.2) lam r
          continuous_fst continuous_snd)
    have c2 : Measurable fun x : OO j × E (j + 1) ↦ charFun α x.2 :=
      (measurable_charFun (μ := α)).comp measurable_snd
    exact (c2.enorm.pow_const 2).mul c1.measurable.enorm
  have hswap : ∫⁻ Q, (∫⁻ ξ : E (j + 1), ‖charFun α ξ‖ₑ ^ 2 * ‖glow M lam r Q ξ‖ₑ) ∂haarO (j + 1) ≤
      ENNReal.ofReal (2 * C₁ * K * r ^ lam) *
        ∫⁻ ξ : E (j + 1), ‖charFun α ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' (s * r) ξ) := by
    have sw := lintegral_lintegral_swap (μ := haarO (j + 1)) (ν := (volume : Measure (E (j + 1))))
      (f := fun (Q : OO j) (ξ : E (j + 1)) ↦ ‖charFun α ξ‖ₑ ^ 2 * ‖glow M lam r Q ξ‖ₑ)
      hmeas.aemeasurable
    have hle : ∀ ξ : E (j + 1), ∫⁻ Q, ‖charFun α ξ‖ₑ ^ 2 * ‖glow M lam r Q ξ‖ₑ ∂haarO (j + 1) ≤
        ENNReal.ofReal (2 * C₁ * K * r ^ lam) *
          (‖charFun α ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' (s * r) ξ)) := by
      intro ξ
      have hne : ‖charFun α ξ‖ₑ ^ 2 ≠ ⊤ := by
        rw [← ofReal_norm]
        exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      calc ∫⁻ Q, ‖charFun α ξ‖ₑ ^ 2 * ‖glow M lam r Q ξ‖ₑ ∂haarO (j + 1)
          = ‖charFun α ξ‖ₑ ^ 2 * ∫⁻ Q, ‖glow M lam r Q ξ‖ₑ ∂haarO (j + 1) :=
            lintegral_const_mul' _ _ hne
        _ ≤ ‖charFun α ξ‖ₑ ^ 2 * (ENNReal.ofReal (2 * C₁ * K * r ^ lam) *
              ENNReal.ofReal (wSE M' (s * r) ξ)) :=
            mul_le_mul le_rfl (la_glow_haar M hC₁ hr ξ (h1 r ξ hr) fun t ht ↦ h3 ξ t ht)
              (by simp) (by simp)
        _ = _ := by ring
    refine (le_of_eq sw).trans ((lintegral_mono fun ξ ↦ hle ξ).trans (le_of_eq ?_))
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ∫⁻ Q, ∫⁻ y, ‖Fwt α (glow M lam r Q) y‖ₑ ∂β ∂haarO (j + 1)
      ≤ ∫⁻ Q, (ENNReal.ofReal ε * (∫⁻ ξ : E (j + 1), ‖charFun α ξ‖ₑ ^ 2 * ‖glow M lam r Q ξ‖ₑ) +
          ENNReal.ofReal (ε⁻¹ * (C₂ * (Real.pi / q) ^ (((j + 1 : ℕ) : ℝ) / 2) * G *
            r ^ (h - ((j : ℝ) + 1)))) * β univ) ∂haarO (j + 1) := lintegral_mono fun Q ↦ hQ Q
    _ = ENNReal.ofReal ε * (∫⁻ Q, (∫⁻ ξ : E (j + 1), ‖charFun α ξ‖ₑ ^ 2 * ‖glow M lam r Q ξ‖ₑ)
          ∂haarO (j + 1)) +
          ENNReal.ofReal (ε⁻¹ * (C₂ * (Real.pi / q) ^ (((j + 1 : ℕ) : ℝ) / 2) * G *
            r ^ (h - ((j : ℝ) + 1)))) * β univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const,
          measure_univ (μ := haarO (j + 1)), mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ε * (ENNReal.ofReal (2 * C₁ * K * r ^ lam) *
          ∫⁻ ξ : E (j + 1), ‖charFun α ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' (s * r) ξ)) +
          ENNReal.ofReal (ε⁻¹ * (C₂ * (Real.pi / q) ^ (((j + 1 : ℕ) : ℝ) / 2) * G *
            r ^ (h - ((j : ℝ) + 1)))) * β univ :=
        add_le_add (mul_le_mul le_rfl hswap (by simp) (by simp)) le_rfl
    _ = _ := by rw [← mul_assoc (ENNReal.ofReal ε), ← ENNReal.ofReal_mul hε.le]

private theorem la_box (k m : ℕ) : MeasurableSet (box k m 1) ∧
    ∃ V : ℝ, 0 ≤ V ∧ (volume : Measure (Mat k m)) (box k m 1) ≤ ENNReal.ofReal V := by
  constructor
  · have e : box k m 1 = ⋂ i : Fin m, ⋂ l : Fin k, {A : Mat k m | |A i l| ≤ 1} := by
      ext A
      rw [Set.mem_iInter]
      refine ⟨fun hA i ↦ Set.mem_iInter.2 fun l ↦ hA i l, fun hA i l ↦ Set.mem_iInter.1 (hA i) l⟩
    rw [e]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦ ?_
    have hc : Continuous fun A : Mat k m ↦ A i l := continuous_id.matrix_elem i l
    exact (isClosed_le hc.abs continuous_const).measurableSet
  · have h : (volume : Measure (Fin m → Fin k → ℝ)) {A | ∀ i l, |A i l| ≤ 1} < ⊤ := by
      refine (measure_mono fun A hA ↦ ?_).trans_lt
        (measure_closedBall_lt_top (x := (0 : Fin m → Fin k → ℝ)) (r := 1))
      have hA' : ∀ i l, |A i l| ≤ 1 := hA
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro l
      rw [Real.norm_eq_abs]
      exact hA' i l
    refine ⟨((volume : Measure (Fin m → Fin k → ℝ)) {A | ∀ i l, |A i l| ≤ 1}).toReal,
      ENNReal.toReal_nonneg, ?_⟩
    have h' : (volume : Measure (Mat k m)) (box k m 1) ≤
        (volume : Measure (Fin m → Fin k → ℝ)) {A | ∀ i l, |A i l| ≤ 1} := le_rfl
    exact h'.trans (le_of_eq (ENNReal.ofReal_toReal h.ne).symm)

/-- (S3), low part, at one scale and for a source of mass `W`. -/
theorem la_low_scale (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M) {d h D C R lam : ℝ}
    (h0 : 0 ≤ h) (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (W : ℝ), 1 ≤ W → ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))) (r : ℝ), 0 < r → r ≤ 1 →
      LAScale d h D W C R r ρ σ →
        ∑ i, ∫⁻ p, ∫⁻ Q, ‖Fwt ((ρ i).map (PA p.1)) (glow M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1)
          ∂(Measure.compProd volume (σ i)) ≤
            ENNReal.ofReal (C' * √W * r ^ ((d + h - 2 * ((j : ℝ) + 1) + lam) / 2)) := by
  obtain ⟨M', D₁, D₂, s, hk4, hD₁, hD₂, hs, h1⟩ := la_low_pt (j := j) hk hj hM h C lam
  obtain ⟨K, hK, h2⟩ := la_source (k := k) (j := j) (by omega) hk4 hs d D C
  obtain ⟨hbm, V, hV, hbV⟩ := la_box k (j + 1)
  refine ⟨D₁ * K + D₂ * V, add_nonneg (mul_nonneg hD₁ hK) (mul_nonneg hD₂ hV),
    fun W hW N ρ σ r hr hr1 hD ↦ ?_⟩
  have hW0 : 0 < W := one_pos.trans_le hW
  obtain ⟨w, hwe⟩ : ∃ w : ℝ, w = √W := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwe]; exact Real.sqrt_pos.2 hW0
  have hww : W = w * w := by rw [hwe]; exact (Real.mul_self_sqrt hW0.le).symm
  obtain ⟨ε, hεe⟩ : ∃ ε : ℝ, ε = r ^ ((h - d - lam) / 2) * w⁻¹ := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεe]; exact mul_pos (Real.rpow_pos_of_pos hr _) (inv_pos.2 hw0)
  have hε' : 0 ≤ ε⁻¹ := (inv_pos.2 hε).le
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ε * (D₁ * r ^ lam) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ε⁻¹ * (D₂ * r ^ (h - ((j : ℝ) + 1))) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact mul_nonneg hε.le (mul_nonneg hD₁ (Real.rpow_nonneg hr.le _))
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg hε' (mul_nonneg hD₂ (Real.rpow_nonneg hr.le _))
  have hPm : ∀ A : Mat k (j + 1), Measurable (PA A) := by
    intro A
    have hP : Continuous (PA A : Z k (j + 1) → E (j + 1)) :=
      la_cont_PA continuous_const continuous_id
    exact hP.measurable
  have hi : ∀ i, ∫⁻ p, ∫⁻ Q, ‖Fwt ((ρ i).map (PA p.1)) (glow M lam r Q) (PA p.1 p.2)‖ₑ
      ∂haarO (j + 1) ∂(Measure.compProd volume (σ i)) ≤
        ENNReal.ofReal a * (∫⁻ A in box k (j + 1) 1, ∫⁻ ξ : E (j + 1),
          ‖charFun ((ρ i).map (PA A)) ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' (s * r) ξ)) +
        ENNReal.ofReal b * ∫⁻ A in box k (j + 1) 1, σ i A univ := by
    intro i
    haveI := hD.fin i
    haveI : ProbabilityTheory.IsFiniteKernel (σ i) :=
      ⟨⟨1, ENNReal.one_lt_top, fun A ↦ (Finset.single_le_sum (f := fun l ↦ σ l A univ)
        (fun _ _ ↦ by simp) (Finset.mem_univ i)).trans (hD.mass A)⟩⟩
    have hlo := la_meas_glow (j := j) (ρ i) M lam r
    have hlo2 : Measurable fun p : Mat k (j + 1) × Z k (j + 1) ↦
        ∫⁻ Q, ‖Fwt ((ρ i).map (PA p.1)) (glow M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1) :=
      hlo.lintegral_prod_right' (ν := haarO (j + 1))
    have hA : ∀ A : Mat k (j + 1), ∫⁻ z, ∫⁻ Q,
        ‖Fwt ((ρ i).map (PA A)) (glow M lam r Q) (PA A z)‖ₑ ∂haarO (j + 1) ∂(σ i A) ≤
        (box k (j + 1) 1).indicator (fun A ↦ ENNReal.ofReal a * (∫⁻ ξ : E (j + 1),
          ‖charFun ((ρ i).map (PA A)) ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' (s * r) ξ)) +
          ENNReal.ofReal b * σ i A univ) A := by
      intro A
      by_cases hAb : A ∈ box k (j + 1) 1
      · rw [Set.indicator_of_mem hAb]
        have hm2 : Measurable fun x : Z k (j + 1) × OO j ↦
            ‖Fwt ((ρ i).map (PA A)) (glow M lam r x.2) (PA A x.1)‖ₑ := by
          have hc : Measurable fun x : Z k (j + 1) × OO j ↦ ((A, x.1), x.2) :=
            (measurable_const.prodMk measurable_fst).prodMk measurable_snd
          have h := hlo.comp hc
          exact h
        have hle : (σ i A).map (PA A) ≤ (∑ l, σ l A).map (PA A) :=
          Measure.map_mono (la_le_sum (fun l ↦ σ l A) i) (hPm A)
        have hu : (σ i A).map (PA A) univ = σ i A univ := by
          rw [Measure.map_apply (hPm A) MeasurableSet.univ, Set.preimage_univ]
        have h3 := h1 ((ρ i).map (PA A)) ((σ i A).map (PA A)) ((∑ l, σ l A).map (PA A)) hle
          (hD.frost' A) r ε hr hε
        rw [hu, ← ha, ← hb] at h3
        refine le_trans (le_of_eq ?_) h3
        refine (lintegral_lintegral_swap (μ := σ i A) (ν := haarO (j + 1))
          (f := fun (z : Z k (j + 1)) (Q : OO j) ↦
            ‖Fwt ((ρ i).map (PA A)) (glow M lam r Q) (PA A z)‖ₑ) hm2.aemeasurable).trans ?_
        refine lintegral_congr fun Q ↦ ?_
        have hFm := (la_Fwt_meas ((ρ i).map (PA A)) (la_int_glow M lam hr Q).2).measurable.enorm
        exact (lintegral_map hFm (hPm A)).symm
      · have h0 := hD.inBox i A hAb
        rw [h0, lintegral_zero_measure]
        simp
    rw [Measure.lintegral_compProd hlo2]
    calc _ ≤ ∫⁻ A, (box k (j + 1) 1).indicator (fun A ↦ ENNReal.ofReal a * (∫⁻ ξ : E (j + 1),
          ‖charFun ((ρ i).map (PA A)) ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' (s * r) ξ)) +
          ENNReal.ofReal b * σ i A univ) A := lintegral_mono fun A ↦ hA A
      _ = ∫⁻ A in box k (j + 1) 1, (ENNReal.ofReal a * (∫⁻ ξ : E (j + 1),
          ‖charFun ((ρ i).map (PA A)) ξ‖ₑ ^ 2 * ENNReal.ofReal (wSE M' (s * r) ξ)) +
          ENNReal.ofReal b * σ i A univ) := lintegral_indicator hbm _
      _ = _ := by
          rw [lintegral_add_right _
            (((σ i).measurable_coe MeasurableSet.univ).const_mul (ENNReal.ofReal b)),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmass : ∑ i, ∫⁻ A in box k (j + 1) 1, σ i A univ ≤ ENNReal.ofReal V := by
    refine (le_of_eq (lintegral_finsetSum (f := fun i (A : Mat k (j + 1)) ↦ σ i A univ)
      Finset.univ fun i _ ↦ (σ i).measurable_coe MeasurableSet.univ).symm).trans ?_
    calc ∫⁻ A in box k (j + 1) 1, ∑ i, σ i A univ
        ≤ ∫⁻ _ in box k (j + 1) 1, 1 := lintegral_mono fun A ↦ hD.mass A
      _ = volume (box k (j + 1) 1) := setLIntegral_one _
      _ ≤ _ := hbV
  have hq : 0 ≤ r ^ ((d + h - 2 * ((j : ℝ) + 1) + lam) / 2) := Real.rpow_nonneg hr.le _
  have ea : a * (K * W * r ^ (d - ((j : ℝ) + 1))) =
      D₁ * K * (w * r ^ ((d + h - 2 * ((j : ℝ) + 1) + lam) / 2)) := by
    have e : r ^ ((d + h - 2 * ((j : ℝ) + 1) + lam) / 2) =
        r ^ ((h - d - lam) / 2) * r ^ lam * r ^ (d - ((j : ℝ) + 1)) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    have e2 : w⁻¹ * w = 1 := inv_mul_cancel₀ hw0.ne'
    rw [e, ha, hεe, hww]
    linear_combination (D₁ * K * w * (r ^ ((h - d - lam) / 2) * r ^ lam *
      r ^ (d - ((j : ℝ) + 1)))) * e2
  have eb : b * V = D₂ * V * (w * r ^ ((d + h - 2 * ((j : ℝ) + 1) + lam) / 2)) := by
    have e : r ^ ((d + h - 2 * ((j : ℝ) + 1) + lam) / 2) =
        r ^ (-((h - d - lam) / 2)) * r ^ (h - ((j : ℝ) + 1)) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    rw [e, hb, hεe, mul_inv, inv_inv, ← Real.rpow_neg hr.le]
    ring
  refine (Finset.sum_le_sum fun i _ ↦ hi i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hwq := mul_nonneg hw0.le hq
  calc _ ≤ ENNReal.ofReal a * ENNReal.ofReal (K * W * r ^ (d - ((j : ℝ) + 1))) +
        ENNReal.ofReal b * ENNReal.ofReal V :=
        add_le_add (mul_le_mul le_rfl (h2 N ρ hD.fin W r hW hr hD.ball hD.total)
          (by simp) (by simp)) (mul_le_mul le_rfl hmass (by simp) (by simp))
    _ = _ := by
        rw [← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul hb0, ea, eb,
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hD₁ hK) hwq)
            (mul_nonneg (mul_nonneg hD₂ hV) hwq), ← hwe]
        congr 1
        ring

end KPlane
