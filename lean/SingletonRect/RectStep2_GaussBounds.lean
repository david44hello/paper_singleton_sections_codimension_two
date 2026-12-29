-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.RectStep1_Disjoint
public import KPlaneVisibility.Annulus

/-!
# Proposition 3.1 Step 2: Reduction to Uniform Bad Family & Gaussian Fourier Bounds

1. Reduces failure of Proposition 3.1 on a set of positive `jointLaw` measure to a restricted
   family `RectBadFamily` with positive total mass, uniform rectangle upper bound
   `rectMass σ A x r R ≤ Crect * r^(1+ε) * R^2` for all `(A, x) ∈ E` and `0 < r ≤ R ≤ 1`,
   `σ A E_Aᶜ = 0`, compact support `K`, Frostman ball bound `Cfrost * r^s`, and singleton a.e.
2. Proves the three spatial Gaussian integral bounds (`rect`, `proj`, `frost`) and their
   corresponding Fourier `L^2` bounds for `gFourier σ A η ζ`:
   - `fourier_rect_bound`: `O(r^(ε - 1) * R⁻¹)` on `‖η‖ ≤ 2/R, ‖ζ‖ ≤ 2/r` (`0 < r ≤ R ≤ 1`).
   - `fourier_proj_bound`: `O(r^(ε - 1))` on `‖ζ‖ ≤ 2/r` at any fixed `η` (`0 < r ≤ 1`).
   - `fourier_frost_bound`: `O(R^(s - 5))` on `‖η‖ ≤ 2/R, ‖ζ‖ ≤ 2/R` (`0 < R ≤ 1`, `s < 4`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SingletonRect.RectHelpers

open KPlane

/-! ### Part 1: Reduction to a uniform restricted family -/

/-- A restricted family of Frostman singleton measures witnessing failure of Proposition 3.1
with uniform rectangle upper bound across all real scales `0 < r ≤ R ≤ 1`. -/
structure RectBadFamily (s : ℝ) (K : Set (Z 3 2)) where
  b : ℝ
  hb : 0 < b
  Cmass : ℝ
  hCmass : 0 < Cmass
  Cfrost : ℝ
  hCfrost : 0 < Cfrost
  Crect : ℝ
  hCrect : 0 < Crect
  ε : ℝ
  hε_pos : 0 < ε
  hε_lt : ε < 1
  hK : IsCompact K
  σ : Kernel (Mat 3 2) (Z 3 2)
  hSFin : IsSFiniteKernel σ
  E : Set (Mat 3 2 × Z 3 2)
  hE_meas : MeasurableSet E
  hsupp_K : ∀ A, σ A Kᶜ = 0
  hsupp_E : ∀ A, σ A {x | (A, x) ∉ E} = 0
  hmass : ∀ A, σ A univ ≤ ENNReal.ofReal Cmass
  hzero : ∀ A, A ∉ box 3 2 b → σ A = 0
  hfrost : ∀ A x r, 0 < r → r ≤ 1 →
    σ A (Metric.closedBall x r) ≤ ENNReal.ofReal (Cfrost * r ^ s)
  hrect : ∀ A x r R, (A, x) ∈ E → 0 < r → r ≤ R → R ≤ 1 →
    rectMass σ A x r R ≤ ENNReal.ofReal (Crect * r ^ (1 + ε) * R ^ 2)
  hsing : ∀ᵐ p ∂(@jointLaw 3 2 σ hSFin), p.2 ∈ sing p.1 K
  hmass_pos : 0 < ∫⁻ A : Mat 3 2, σ A univ ∂volume

/-- Measurability of `(A, x) ↦ rectMass σ A x r R`. -/
lemma measurable_rectMass (σ : Kernel (Mat 3 2) (Z 3 2)) [IsSFiniteKernel σ] (r R : ℝ) :
    Measurable fun p : Mat 3 2 × Z 3 2 ↦ rectMass σ p.1 p.2 r R := by
  let S : Set ((Mat 3 2 × Z 3 2) × Z 3 2) :=
    {q | ‖q.2.1 - q.1.2.1‖ ≤ R ∧ ‖PA q.1.1 (q.2 - q.1.2)‖ ≤ r}
  have hS_closed : IsClosed S := by
    have h1 : Continuous fun q : (Mat 3 2 × Z 3 2) × Z 3 2 ↦ ‖q.2.1 - q.1.2.1‖ := by fun_prop
    have h2 : Continuous fun q : (Mat 3 2 × Z 3 2) × Z 3 2 ↦ ‖PA q.1.1 (q.2 - q.1.2)‖ := by
      unfold PA
      have hlin : Continuous fun q : (Mat 3 2 × Z 3 2) × Z 3 2 ↦
          Matrix.toEuclideanLin q.1.1 (q.2 - q.1.2).1 := by
        have hpi : Continuous fun q : (Mat 3 2 × Z 3 2) × Z 3 2 ↦
            fun i : Fin 2 ↦ ∑ j : Fin 3, q.1.1 i j * (q.2.1 j - q.1.2.1 j) := by
          rw [continuous_pi_iff]
          intro i
          fun_prop
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi
      exact Continuous.norm ((continuous_snd.comp continuous_snd |>.sub
        (continuous_snd.comp (continuous_snd.comp continuous_fst))).sub hlin)
    exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)
  have hker : Measurable fun p : Mat 3 2 × Z 3 2 ↦
      ∫⁻ x' : Z 3 2, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, x') ∂(σ p.1) := by
    have hprod : Measurable (Function.uncurry fun (p : Mat 3 2 × Z 3 2) (x' : Z 3 2) ↦
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, x')) :=
      measurable_const.indicator hS_closed.measurableSet
    have hcomp := Measurable.lintegral_kernel_prod_right
      (κ := Kernel.comap σ Prod.fst measurable_fst) hprod
    simpa [Kernel.comap_apply] using hcomp
  have hEq : (fun p : Mat 3 2 × Z 3 2 ↦ rectMass σ p.1 p.2 r R) =
      fun p ↦ ∫⁻ x' : Z 3 2, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, x') ∂(σ p.1) := by
    ext p
    have hset : {x' : Z 3 2 | (p, x') ∈ S} = rectSet p.1 p.2 r R := rfl
    have hmeas_rect : MeasurableSet (rectSet p.1 p.2 r R) := by
      rw [← hset]
      exact hS_closed.measurableSet.preimage (measurable_const.prodMk measurable_id)
    symm
    calc ∫⁻ x' : Z 3 2, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, x') ∂(σ p.1)
        = ∫⁻ x' : Z 3 2, (rectSet p.1 p.2 r R).indicator (fun _ ↦ (1 : ℝ≥0∞)) x' ∂(σ p.1) :=
          lintegral_congr fun x' ↦ by
            by_cases hx : x' ∈ rectSet p.1 p.2 r R
            · rw [indicator_of_mem hx, indicator_of_mem (show (p, x') ∈ S from hx)]
            · rw [indicator_of_notMem hx, indicator_of_notMem (show (p, x') ∉ S from hx)]
      _ = σ p.1 (rectSet p.1 p.2 r R) := by
          rw [lintegral_indicator hmeas_rect, setLIntegral_one]
  rw [hEq]
  exact hker

/-- Restrict a kernel `σ` to the fiber `{x | (A, x) ∈ E}` of a measurable product set `E`. -/
def restrictKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (σ : Kernel α β) [IsSFiniteKernel σ] (E : Set (α × β)) (hE : MeasurableSet E) :
    Kernel α β where
  toFun A := (σ A).restrict {x | (A, x) ∈ E}
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hEq : (fun A ↦ (σ A).restrict {x | (A, x) ∈ E} s) =
        fun A ↦ ∫⁻ x, (E ∩ univ ×ˢ s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, x) ∂(σ A) := by
      ext A
      have hEA : MeasurableSet {x | (A, x) ∈ E} := hE.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.restrict_apply hs]
      have hset : {x | (A, x) ∈ E ∩ univ ×ˢ s} = s ∩ {x | (A, x) ∈ E} := by
        ext x; simp [and_comm]
      have hEqInd : (fun x ↦ (E ∩ univ ×ˢ s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, x)) =
          (s ∩ {x | (A, x) ∈ E}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x
        by_cases hx : x ∈ s ∩ {x | (A, x) ∈ E}
        · rw [indicator_of_mem hx, indicator_of_mem (by rw [← hset] at hx; exact hx)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (by rw [← hset] at hx; exact hx)]
      rw [hEqInd, lintegral_indicator (hs.inter hEA), setLIntegral_one]
    rw [hEq]
    exact Measurable.lintegral_kernel_prod_right (κ := σ)
      (measurable_const.indicator (hE.inter (MeasurableSet.univ.prod hs)))

lemma restrictKernel_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (σ : Kernel α β) [IsSFiniteKernel σ] (E : Set (α × β)) (hE : MeasurableSet E) (A : α) :
    restrictKernel σ E hE A ≤ σ A :=
  Measure.restrict_le_self

/-- Find a dyadic scale `2⁻ᵏ` with `r ≤ 2⁻ᵏ < 2 * r` for `0 < r ≤ 1`. -/
private lemma exists_dyadic_ge_lt_two {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ k : ℕ, r ≤ (2 : ℝ)⁻¹ ^ k ∧ (2 : ℝ)⁻¹ ^ k < 2 * r := by
  have h1 : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.mpr hr1
  have hlog_nn : 0 ≤ Real.log r⁻¹ / Real.log 2 :=
    div_nonneg (Real.log_nonneg h1) (Real.log_pos (by norm_num)).le
  refine ⟨⌊Real.log r⁻¹ / Real.log 2⌋₊, ?_, ?_⟩
  · have hle : (⌊Real.log r⁻¹ / Real.log 2⌋₊ : ℝ) ≤ Real.log r⁻¹ / Real.log 2 :=
      Nat.floor_le hlog_nn
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : (⌊Real.log r⁻¹ / Real.log 2⌋₊ : ℝ) * Real.log 2 ≤ Real.log r⁻¹ :=
      (le_div_iff₀ hlog2).mp hle
    have hexp : (2 : ℝ) ^ (⌊Real.log r⁻¹ / Real.log 2⌋₊ : ℕ) ≤ r⁻¹ := by
      have h2 := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (inv_pos.mpr hr)] at h2
      have hpow : Real.exp ((⌊Real.log r⁻¹ / Real.log 2⌋₊ : ℝ) * Real.log 2) =
          (2 : ℝ) ^ (⌊Real.log r⁻¹ / Real.log 2⌋₊ : ℕ) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      rwa [hpow] at h2
    rw [inv_pow]
    exact (le_inv_comm₀ hr (by positivity)).mpr hexp
  · have hlt : Real.log r⁻¹ / Real.log 2 < (⌊Real.log r⁻¹ / Real.log 2⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : Real.log r⁻¹ < ((⌊Real.log r⁻¹ / Real.log 2⌋₊ : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp hlt
    have hexp : r⁻¹ < (2 : ℝ) ^ (⌊Real.log r⁻¹ / Real.log 2⌋₊ + 1) := by
      have h2 := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log (inv_pos.mpr hr)] at h2
      have hpow : Real.exp (((⌊Real.log r⁻¹ / Real.log 2⌋₊ : ℝ) + 1) * Real.log 2) =
          (2 : ℝ) ^ (⌊Real.log r⁻¹ / Real.log 2⌋₊ + 1) := by
        rw [← Nat.cast_succ, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      rwa [hpow] at h2
    rw [pow_succ] at hexp
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by positivity)]
    have hinv_eq : (2 * r)⁻¹ = r⁻¹ * 2⁻¹ := by rw [mul_inv, mul_comm]
    rw [hinv_eq]
    nlinarith [show (0 : ℝ) < 2⁻¹ by norm_num]

/-- If Proposition 3.1 fails for `fam`, there exists a `RectBadFamily s K`. -/
theorem exists_rectBadFamily_of_not_prop31 {s : ℝ} {K : Set (Z 3 2)}
    (fam : SingletonFamily 3 s K)
    (hfail : ¬ ∀ᵐ p ∂(@jointLaw 3 2 fam.σ fam.hSFin),
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∃ i : ℕ, i ≤ j ∧
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2) <
          rectMass fam.σ p.1 p.2 ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i)) :
    Nonempty (RectBadFamily s K) := by
  letI : IsSFiniteKernel fam.σ := fam.hSFin
  let badSet : ℕ → ℕ → Set (Mat 3 2 × Z 3 2) := fun n N ↦
    {p | ∀ j : ℕ, N ≤ j → ∀ i : ℕ, i ≤ j →
      rectMass fam.σ p.1 p.2 ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i) ≤
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (1 + (1 : ℝ) / ((n : ℝ) + 2)) * ((2 : ℝ)⁻¹ ^ i) ^ 2)}
  have hbad_meas : ∀ n N, MeasurableSet (badSet n N) := by
    intro n N
    have hEq : badSet n N = ⋂ (j : ℕ) (_ : N ≤ j) (i : ℕ) (_ : i ≤ j),
        {p : Mat 3 2 × Z 3 2 | rectMass fam.σ p.1 p.2 ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i) ≤
          ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (1 + (1 : ℝ) / ((n : ℝ) + 2)) *
            ((2 : ℝ)⁻¹ ^ i) ^ 2)} := by
      ext p; simp [badSet]
    rw [hEq]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (measurable_rectMass fam.σ _ _) measurable_const
  have hex : ∃ n N : ℕ, 0 < @jointLaw 3 2 fam.σ fam.hSFin (badSet n N) := by
    by_contra hall
    push Not at hall
    have hzero : ∀ n N : ℕ, @jointLaw 3 2 fam.σ fam.hSFin (badSet n N) = 0 :=
      fun n N ↦ le_antisymm (hall n N) (bot_le)
    have hae_all : ∀ᵐ p ∂(@jointLaw 3 2 fam.σ fam.hSFin), ∀ n N : ℕ, p ∉ badSet n N := by
      rw [ae_all_iff]
      intro n
      rw [ae_all_iff]
      intro N
      exact (ae_iff.mpr (by simpa using hzero n N))
    apply hfail
    filter_upwards [hae_all] with p hp ε hε N
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hε' : (1 : ℝ) / ((n : ℝ) + 2) ≤ ε := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [div_le_iff₀ hpos]
      have h1 : 1 / ε < (n : ℝ) + 2 := by linarith
      exact ((div_lt_iff₀ hε).mp h1).le.trans_eq (mul_comm _ _)
    have hnot := hp n N
    simp only [badSet, mem_setOf_eq, not_forall, not_le] at hnot
    obtain ⟨j, hjN, i, hij, hlt⟩ := hnot
    refine ⟨j, hjN, i, hij, lt_of_le_of_lt ?_ hlt⟩
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (pow_le_one₀ (by positivity) (by norm_num)) (by linarith)
  obtain ⟨n, N, hpos⟩ := hex
  set ε : ℝ := 1 / ((n : ℝ) + 2) with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hε_lt : ε < 1 := by
    rw [hε_def, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  set E : Set (Mat 3 2 × Z 3 2) := badSet n N
  have hE_meas : MeasurableSet E := hbad_meas n N
  let σ' : Kernel (Mat 3 2) (Z 3 2) := restrictKernel fam.σ E hE_meas
  have hle : ∀ A, σ' A ≤ fam.σ A := restrictKernel_le fam.σ E hE_meas
  have hFinK : IsFiniteKernel σ' :=
    ⟨⟨ENNReal.ofReal fam.Cmass, ENNReal.ofReal_lt_top, fun A ↦ (hle A univ).trans (fam.hmass A)⟩⟩
  have hSFin' : IsSFiniteKernel σ' := inferInstance
  set C0 : ℝ := max 1 (fam.Cmass * (2 : ℝ) ^ (N * 4)) with hC0_def
  have hC0_pos : 0 < C0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set Crect : ℝ := 16 * C0 with hCrect_def
  have hCrect_pos : 0 < Crect := by positivity
  refine ⟨⟨fam.b, fam.hb, fam.Cmass, fam.hCmass, fam.Cfrost, fam.hCfrost,
    Crect, hCrect_pos, ε, hε_pos, hε_lt, fam.hK, σ', hSFin', E, hE_meas,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro A; exact le_antisymm ((hle A Kᶜ).trans_eq (fam.hsupp A)) bot_le
  · intro A
    show (fam.σ A).restrict {x | (A, x) ∈ E} {x | (A, x) ∉ E} = 0
    have hEA : MeasurableSet {x : Z 3 2 | (A, x) ∈ E} :=
      hE_meas.preimage (measurable_const.prodMk measurable_id)
    have hEc : {x : Z 3 2 | (A, x) ∉ E} = {x : Z 3 2 | (A, x) ∈ E}ᶜ := rfl
    rw [hEc, Measure.restrict_apply hEA.compl, compl_inter_self, measure_empty]
  · intro A; exact (hle A univ).trans (fam.hmass A)
  · intro A hA
    have h0 := fam.hzero A hA
    exact le_antisymm ((hle A).trans_eq h0) (Measure.zero_le _)
  · intro A x r hr hr1
    exact (hle A _).trans (fam.hfrost A x r hr hr1)
  · intro A x r R hxE hr hrR hR1
    obtain ⟨j, hr_le, hj_lt⟩ := exists_dyadic_ge_lt_two hr (hrR.trans hR1)
    obtain ⟨i, hR_le, hi_lt⟩ := exists_dyadic_ge_lt_two (hr.trans_le hrR) hR1
    -- Ensure `i ≤ j` by replacing `i` with `min i j` if needed.
    -- Actually if `r ≤ R` and `r ≤ 2⁻ʲ < 2r`, `R ≤ 2⁻ⁱ < 2R`, then `2⁻ʲ < 2r ≤ 2R ≤ 2 * 2⁻ⁱ`,
    -- so `2⁻ʲ < 2^{-(i-1)}`, hence `i - 1 < j`, i.e., `i ≤ j`!
    have hij : i ≤ j := by
      by_contra hlt
      push Not at hlt
      have hji : j + 1 ≤ i := hlt
      have hpow : (2 : ℝ)⁻¹ ^ i ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hji
      rw [pow_succ] at hpow
      linarith
    have hsub : rectSet A x r R ⊆ rectSet A x ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i) := by
      intro x' hx'
      exact ⟨hx'.1.trans hR_le, hx'.2.trans hr_le⟩
    have hdyad : rectMass σ' A x ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i) ≤
        ENNReal.ofReal (C0 * ((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2) := by
      by_cases hjN : N ≤ j
      · have hb1 := hxE j hjN i hij
        calc rectMass σ' A x ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i)
            ≤ rectMass fam.σ A x ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i) := hle A _
          _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2) := hb1
          _ ≤ ENNReal.ofReal (C0 * ((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2) := by
              apply ENNReal.ofReal_le_ofReal
              rw [mul_assoc]
              exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
      · push Not at hjN
        calc rectMass σ' A x ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i)
            ≤ σ' A univ := measure_mono (subset_univ _)
          _ ≤ ENNReal.ofReal fam.Cmass := (hle A univ).trans (fam.hmass A)
          _ ≤ ENNReal.ofReal (C0 * ((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2) := by
              apply ENNReal.ofReal_le_ofReal
              have hj_ge : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ j :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) hjN.le
              have hi_ge : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ i :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (hij.trans hjN.le)
              have h1 : ((2 : ℝ)⁻¹ ^ N) ^ (2 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) := by
                calc ((2 : ℝ)⁻¹ ^ N) ^ (2 : ℝ)
                    ≤ ((2 : ℝ)⁻¹ ^ N) ^ (1 + ε) :=
                      Real.rpow_le_rpow_of_exponent_ge (by positivity)
                        (pow_le_one₀ (by positivity) (by norm_num)) (by linarith)
                  _ ≤ ((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) :=
                      Real.rpow_le_rpow (by positivity) hj_ge (by linarith)
              have h2 : ((2 : ℝ)⁻¹ ^ N) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ i) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hi_ge 2
              have hprod : (2 : ℝ)⁻¹ ^ (N * 4) ≤
                  ((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2 := by
                have hEq : (2 : ℝ)⁻¹ ^ (N * 4) =
                    ((2 : ℝ)⁻¹ ^ N) ^ (2 : ℝ) * ((2 : ℝ)⁻¹ ^ N) ^ 2 := by
                  rw [Real.rpow_two, ← pow_mul, ← pow_add]
                  congr 1; omega
                rw [hEq]
                exact mul_le_mul h1 h2 (by positivity) (by positivity)
              have hC0 : fam.Cmass * (2 : ℝ) ^ (N * 4) ≤ C0 := le_max_right _ _
              have hinv : (2 : ℝ) ^ (N * 4) * (2 : ℝ)⁻¹ ^ (N * 4) = 1 := by
                rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
              calc fam.Cmass = (fam.Cmass * (2 : ℝ) ^ (N * 4)) * (2 : ℝ)⁻¹ ^ (N * 4) := by
                    rw [mul_assoc, hinv, mul_one]
                _ ≤ C0 * (((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2) :=
                    mul_le_mul hC0 hprod (by positivity) hC0_pos.le
                _ = C0 * ((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2 := by ring
    calc rectMass σ' A x r R
        ≤ rectMass σ' A x ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i) := measure_mono hsub
      _ ≤ ENNReal.ofReal (C0 * ((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2) := hdyad
      _ ≤ ENNReal.ofReal (Crect * r ^ (1 + ε) * R ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hr_pow : ((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) ≤ 4 * r ^ (1 + ε) := by
            calc ((2 : ℝ)⁻¹ ^ j) ^ (1 + ε)
                ≤ (2 * r) ^ (1 + ε) := Real.rpow_le_rpow (by positivity) hj_lt.le (by linarith)
              _ = (2 : ℝ) ^ (1 + ε) * r ^ (1 + ε) := Real.mul_rpow (by norm_num) hr.le
              _ ≤ (2 : ℝ) ^ (2 : ℝ) * r ^ (1 + ε) := by
                  exact mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
              _ = 4 * r ^ (1 + ε) := by rw [Real.rpow_two]; norm_num
          have hR_pow : ((2 : ℝ)⁻¹ ^ i) ^ 2 ≤ 4 * R ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hi_lt.le 2
            nlinarith
          have hmul := mul_le_mul hr_pow hR_pow (by positivity) (by positivity)
          rw [hCrect_def]
          nlinarith
  · have hcomp_le : @jointLaw 3 2 σ' hSFin' ≤ @jointLaw 3 2 fam.σ fam.hSFin := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      unfold jointLaw
      rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
      exact lintegral_mono fun A ↦ hle A _
    exact ae_iff.mpr (le_antisymm ((hcomp_le _).trans_eq (ae_iff.mp fam.hsing)) bot_le)
  · have hEq : ∫⁻ A : Mat 3 2, σ' A univ ∂volume = @jointLaw 3 2 fam.σ fam.hSFin E := by
      unfold jointLaw
      rw [Measure.compProd_apply hE_meas]
      congr 1; ext A
      show (fam.σ A).restrict {x | (A, x) ∈ E} univ = fam.σ A (Prod.mk A ⁻¹' E)
      rw [Measure.restrict_apply_univ]
      rfl
    rw [hEq]
    exact hpos

/-! ### Part 2: Elementary Gaussian decay & spatial kernel bounds -/

/-- Super-polynomial decay of `exp(-(2^n)^2 / 8)` for `n ≥ 1` (and `1` at `n = 0`). -/
private lemma exp_dyadic_decay (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (if n = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (n - 1)) ^ 2 / 2))) ≤
        K * ((2 : ℝ)⁻¹ ^ n) ^ k := by
  refine ⟨max 1 ((k.factorial : ℝ) * (16 : ℝ) ^ k), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro n
  split_ifs with hn
  · subst hn; simp
  · have h2n : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n / 2 := by
      cases n with
      | zero => contradiction
      | succ m => simp [pow_succ]
    have hexp_eq : -(((2 : ℝ) ^ (n - 1)) ^ 2 / 2) = -(((2 : ℝ) ^ n) ^ 2 / 8) := by
      rw [h2n]; ring
    rw [hexp_eq]
    set u : ℝ := (2 : ℝ) ^ n with hu_def
    have hu1 : (1 : ℝ) ≤ u := one_le_pow₀ (by norm_num)
    have hpow_le : (u / 8) ^ k / (k.factorial : ℝ) ≤ Real.exp (u / 8) :=
      Real.pow_div_factorial_le_exp (u / 8) (by positivity) k
    have hu_sq : u / 8 ≤ u ^ 2 / 8 := by nlinarith
    have hle_exp : (u / 8) ^ k / (k.factorial : ℝ) ≤ Real.exp (u ^ 2 / 8) :=
      hpow_le.trans (Real.exp_le_exp.mpr hu_sq)
    have hinv : Real.exp (-(u ^ 2 / 8)) = (Real.exp (u ^ 2 / 8))⁻¹ := Real.exp_neg _
    rw [hinv]
    have hpos_e : 0 < Real.exp (u ^ 2 / 8) := Real.exp_pos _
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hbound : (Real.exp (u ^ 2 / 8))⁻¹ ≤ (k.factorial : ℝ) * (8 : ℝ) ^ k * (u ^ k)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hpos_e]
      have h1 : (u / 8) ^ k ≤ Real.exp (u ^ 2 / 8) * (k.factorial : ℝ) :=
        (div_le_iff₀ hfac_pos).mp hle_exp
      have h2 : (u / 8) ^ k = u ^ k / (8 : ℝ) ^ k := div_pow u 8 k
      rw [h2, div_le_iff₀ (by positivity)] at h1
      have h3 : (k.factorial : ℝ) * (8 : ℝ) ^ k * (u ^ k)⁻¹ * Real.exp (u ^ 2 / 8) =
          (Real.exp (u ^ 2 / 8) * (k.factorial : ℝ) * (8 : ℝ) ^ k) * (u ^ k)⁻¹ := by ring
      rw [h3, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact h1
    have h8_le_16 : (8 : ℝ) ^ k ≤ (16 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hu_inv : (u ^ k)⁻¹ = ((2 : ℝ)⁻¹ ^ n) ^ k := by
      rw [hu_def, inv_pow, ← inv_pow]
    calc (Real.exp (u ^ 2 / 8))⁻¹
        ≤ (k.factorial : ℝ) * (8 : ℝ) ^ k * (u ^ k)⁻¹ := hbound
      _ ≤ (k.factorial : ℝ) * (16 : ℝ) ^ k * (u ^ k)⁻¹ := by gcongr
      _ ≤ max 1 ((k.factorial : ℝ) * (16 : ℝ) ^ k) * (u ^ k)⁻¹ := by
          gcongr; exact le_max_right _ _
      _ = max 1 ((k.factorial : ℝ) * (16 : ℝ) ^ k) * ((2 : ℝ)⁻¹ ^ n) ^ k := by rw [hu_inv]

/-- Variant with an extra scale constant `c > 0` in the exponent: `exp(-c * (2^(n-1))^2 / 2)`. -/
private lemma exp_dyadic_decay_scaled {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (if n = 0 then (1 : ℝ) else Real.exp (-c * ((2 : ℝ) ^ (n - 1)) ^ 2 / 2)) ≤
        K * ((2 : ℝ)⁻¹ ^ n) ^ k := by
  refine ⟨max 1 ((k.factorial : ℝ) * (8 / c) ^ k), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro n
  split_ifs with hn
  · subst hn; simp
  · have h2n : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n / 2 := by
      cases n with
      | zero => contradiction
      | succ m => simp [pow_succ]
    have hexp_eq : -c * ((2 : ℝ) ^ (n - 1)) ^ 2 / 2 = -(c * ((2 : ℝ) ^ n) ^ 2 / 8) := by
      rw [h2n]; ring
    rw [hexp_eq]
    set u : ℝ := (2 : ℝ) ^ n with hu_def
    have hu1 : (1 : ℝ) ≤ u := one_le_pow₀ (by norm_num)
    have hpow_le : (c * u / 8) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * u / 8) :=
      Real.pow_div_factorial_le_exp (c * u / 8) (by positivity) k
    have hu_sq : c * u / 8 ≤ c * u ^ 2 / 8 := by
      have : u ≤ u ^ 2 := by nlinarith
      have : c * u ≤ c * u ^ 2 := mul_le_mul_of_nonneg_left this hc.le
      linarith
    have hle_exp : (c * u / 8) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * u ^ 2 / 8) :=
      hpow_le.trans (Real.exp_le_exp.mpr hu_sq)
    have hinv : Real.exp (-(c * u ^ 2 / 8)) = (Real.exp (c * u ^ 2 / 8))⁻¹ := Real.exp_neg _
    rw [hinv]
    have hpos_e : 0 < Real.exp (c * u ^ 2 / 8) := Real.exp_pos _
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hbound : (Real.exp (c * u ^ 2 / 8))⁻¹ ≤ (k.factorial : ℝ) * (8 / c) ^ k * (u ^ k)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hpos_e]
      have h1 : (c * u / 8) ^ k ≤ Real.exp (c * u ^ 2 / 8) * (k.factorial : ℝ) :=
        (div_le_iff₀ hfac_pos).mp hle_exp
      have h2 : (c * u / 8) ^ k = u ^ k / (8 / c) ^ k := by
        rw [← div_pow]; congr 1; field_simp [hc.ne']
      rw [h2, div_le_iff₀ (by positivity)] at h1
      have h3 : (k.factorial : ℝ) * (8 / c) ^ k * (u ^ k)⁻¹ * Real.exp (c * u ^ 2 / 8) =
          (Real.exp (c * u ^ 2 / 8) * (k.factorial : ℝ) * (8 / c) ^ k) * (u ^ k)⁻¹ := by ring
      rw [h3, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact h1
    have hu_inv : (u ^ k)⁻¹ = ((2 : ℝ)⁻¹ ^ n) ^ k := by
      rw [hu_def, inv_pow, ← inv_pow]
    calc (Real.exp (c * u ^ 2 / 8))⁻¹
        ≤ (k.factorial : ℝ) * (8 / c) ^ k * (u ^ k)⁻¹ := hbound
      _ ≤ max 1 ((k.factorial : ℝ) * (8 / c) ^ k) * (u ^ k)⁻¹ := by gcongr; exact le_max_right _ _
      _ = max 1 ((k.factorial : ℝ) * (8 / c) ^ k) * ((2 : ℝ)⁻¹ ^ n) ^ k := by rw [hu_inv]

/-- Finite cover of `Prod.fst '' K ⊆ E 3` by closed balls of radius `1/2`. -/
private lemma exists_finset_cover_fst {K : Set (Z 3 2)} (hK : IsCompact K) :
    ∃ centers : Finset (E 3), ∀ x ∈ K, ∃ y ∈ centers, ‖x.1 - y‖ ≤ (1 : ℝ) / 2 := by
  have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  obtain ⟨t, ht⟩ := hK1.elim_nhds_subcover (fun y ↦ Metric.ball y (1 / 2))
    (fun y _ ↦ Metric.ball_mem_nhds y (by norm_num))
  refine ⟨t, fun x hx ↦ ?_⟩
  have hmem : x.1 ∈ ⋃ y ∈ t, Metric.ball y (1 / 2) := ht.2 (mem_image_of_mem Prod.fst hx)
  simp only [mem_iUnion, Metric.mem_ball, dist_eq_norm] at hmem
  obtain ⟨y, hy, hlt⟩ := hmem
  exact ⟨y, hy, hlt.le⟩

/-- **Spatial Gaussian rectangle bound:**
`∫ x, ∫ x', exp(-‖x'.1 - x.1‖²/(2R²)) * exp(-‖PA A (x'-x)‖²/(2r²)) dσ_A(x') dσ_A(x) ≤ C * r^(1+ε) * R^2`
for all `A : Mat 3 2` and `0 < r ≤ R ≤ 1`. -/
theorem gauss_rect_bound {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat 3 2, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
      ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
          Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂(bad.σ A) ∂(bad.σ A) ≤
        ENNReal.ofReal (C * r ^ (1 + bad.ε) * R ^ 2) := by
  obtain ⟨centers, hcenters⟩ := exists_finset_cover_fst bad.hK
  obtain ⟨K1, hK1, hdec1⟩ := exp_dyadic_decay 1
  obtain ⟨K3, hK3, hdec3⟩ := exp_dyadic_decay 3
  obtain ⟨K5, hK5, hdec5⟩ := exp_dyadic_decay 5
  obtain ⟨K7, hK7, hdec7⟩ := exp_dyadic_decay 7
  set NK : ℝ := (centers.card : ℝ)
  set C1 : ℝ := bad.Cmass * K1 * K7 * 64 + 4 * NK * bad.Crect * K3 * K3 + bad.Crect * K3 * K5
  have hC1_pos : 0 < C1 := by
    have h1 : 0 < bad.Cmass * K1 * K7 * 64 := by have := bad.hCmass; positivity
    have h2 : 0 ≤ 4 * NK * bad.Crect * K3 * K3 := by have := bad.hCrect; positivity
    have h3 : 0 < bad.Crect * K3 * K5 := by have := bad.hCrect; positivity
    linarith
  refine ⟨4 * C1 * bad.Cmass, by have := bad.hCmass; positivity, ?_⟩
  intro A r R hr hrR hR1
  -- Inner bound for every `x` with `(A, x) ∈ bad.E`.
  have hinner : ∀ x : Z 3 2, (A, x) ∈ bad.E →
      ∫⁻ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
          Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂(bad.σ A) ≤
        ENNReal.ofReal (4 * C1 * r ^ (1 + bad.ε) * R ^ 2) := by
    intro x hxE
    let Ap : ℕ → Set (Z 3 2) := fun p ↦
      if p = 0 then {x' | ‖x'.1 - x.1‖ ≤ R}
      else {x' | (2 : ℝ) ^ (p - 1) * R < ‖x'.1 - x.1‖ ∧ ‖x'.1 - x.1‖ ≤ (2 : ℝ) ^ p * R}
    let Cq : ℕ → Set (Z 3 2) := fun q ↦
      if q = 0 then {x' | ‖PA A (x' - x)‖ ≤ r}
      else {x' | (2 : ℝ) ^ (q - 1) * r < ‖PA A (x' - x)‖ ∧ ‖PA A (x' - x)‖ ≤ (2 : ℝ) ^ q * r}
    have hcovA : ∀ x' : Z 3 2, ∃ p : ℕ, x' ∈ Ap p := by
      intro x'
      by_cases h0 : ‖x'.1 - x.1‖ ≤ R
      · exact ⟨0, by simp [Ap, h0]⟩
      · push Not at h0
        have hgt : 1 < ‖x'.1 - x.1‖ / R := (one_lt_div (hr.trans_le hrR)).mpr h0
        have hexp : ∃ m : ℕ, ‖x'.1 - x.1‖ / R ≤ (2 : ℝ) ^ m := by
          obtain ⟨m, hm⟩ := exists_nat_gt (‖x'.1 - x.1‖ / R)
          exact ⟨m, hm.le.trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)⟩
        let p := Nat.find hexp
        have hp_spec : ‖x'.1 - x.1‖ / R ≤ (2 : ℝ) ^ p := Nat.find_spec hexp
        have hp_ne : p ≠ 0 := by
          intro hz; rw [hz, pow_zero] at hp_spec; linarith
        have hp_prev : ¬ ‖x'.1 - x.1‖ / R ≤ (2 : ℝ) ^ (p - 1) :=
          Nat.find_min hexp (Nat.sub_lt (Nat.pos_of_ne_zero hp_ne) zero_lt_one)
        push Not at hp_prev
        refine ⟨p, ?_⟩
        simp only [Ap, if_neg hp_ne, mem_setOf_eq]
        exact ⟨(lt_div_iff₀ (hr.trans_le hrR)).mp hp_prev, (div_le_iff₀ (hr.trans_le hrR)).mp hp_spec⟩
    have hcovC : ∀ x' : Z 3 2, ∃ q : ℕ, x' ∈ Cq q := by
      intro x'
      by_cases h0 : ‖PA A (x' - x)‖ ≤ r
      · exact ⟨0, by simp [Cq, h0]⟩
      · push Not at h0
        have hgt : 1 < ‖PA A (x' - x)‖ / r := (one_lt_div hr).mpr h0
        have hexp : ∃ m : ℕ, ‖PA A (x' - x)‖ / r ≤ (2 : ℝ) ^ m := by
          obtain ⟨m, hm⟩ := exists_nat_gt (‖PA A (x' - x)‖ / r)
          exact ⟨m, hm.le.trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)⟩
        let q := Nat.find hexp
        have hq_spec : ‖PA A (x' - x)‖ / r ≤ (2 : ℝ) ^ q := Nat.find_spec hexp
        have hq_ne : q ≠ 0 := by
          intro hz; rw [hz, pow_zero] at hq_spec; linarith
        have hq_prev : ¬ ‖PA A (x' - x)‖ / r ≤ (2 : ℝ) ^ (q - 1) :=
          Nat.find_min hexp (Nat.sub_lt (Nat.pos_of_ne_zero hq_ne) zero_lt_one)
        push Not at hq_prev
        refine ⟨q, ?_⟩
        simp only [Cq, if_neg hq_ne, mem_setOf_eq]
        exact ⟨(lt_div_iff₀ hr).mp hq_prev, (div_le_iff₀ hr).mp hq_spec⟩
    have hdom : ∀ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
          Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ≤
        ∑' pq : ℕ × ℕ, (Ap pq.1 ∩ Cq pq.2).indicator
          (fun _ ↦ ENNReal.ofReal
            ((if pq.1 = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (pq.1 - 1)) ^ 2 / 2))) *
             (if pq.2 = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (pq.2 - 1)) ^ 2 / 2))))) x' := by
      intro x'
      obtain ⟨p, hp⟩ := hcovA x'
      obtain ⟨q, hq⟩ := hcovC x'
      refine le_trans ?_ (ENNReal.le_tsum (p, q))
      dsimp only
      rw [indicator_of_mem (show x' ∈ Ap p ∩ Cq q from ⟨hp, hq⟩)]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul
      · split_ifs with hp0
        · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        · simp only [Ap, if_neg hp0, mem_setOf_eq] at hp
          apply Real.exp_le_exp.mpr
          have hR_pos : 0 < R := hr.trans_le hrR
          have hsq : ((2 : ℝ) ^ (p - 1) * R) ^ 2 ≤ ‖x'.1 - x.1‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hp.1.le 2
          have hdiv : ((2 : ℝ) ^ (p - 1)) ^ 2 / 2 ≤ ‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
          rw [neg_div]; linarith
      · split_ifs with hq0
        · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        · simp only [Cq, if_neg hq0, mem_setOf_eq] at hq
          apply Real.exp_le_exp.mpr
          have hsq : ((2 : ℝ) ^ (q - 1) * r) ^ 2 ≤ ‖PA A (x' - x)‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hq.1.le 2
          have hdiv : ((2 : ℝ) ^ (q - 1)) ^ 2 / 2 ≤ ‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
          rw [neg_div]; linarith
      · exact Real.exp_nonneg _
      · split_ifs <;> positivity
    have hmeas_Ap : ∀ p, MeasurableSet (Ap p) := by
      intro p; unfold Ap
      have hc : Continuous fun x' : Z 3 2 ↦ ‖x'.1 - x.1‖ := by fun_prop
      split_ifs
      · exact isClosed_le hc continuous_const |>.measurableSet
      · exact (isOpen_lt continuous_const hc).measurableSet.inter
          (isClosed_le hc continuous_const).measurableSet
    have hmeas_Cq : ∀ q, MeasurableSet (Cq q) := by
      intro q; unfold Cq
      have hc : Continuous fun x' : Z 3 2 ↦ ‖PA A (x' - x)‖ := by
        unfold PA
        have hlin : Continuous fun x' : Z 3 2 ↦ Matrix.toEuclideanLin A (x' - x).1 :=
          (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
            (continuous_fst.comp (continuous_id.sub continuous_const))
        exact Continuous.norm ((continuous_snd.comp (continuous_id.sub continuous_const)).sub hlin)
      split_ifs
      · exact isClosed_le hc continuous_const |>.measurableSet
      · exact (isOpen_lt continuous_const hc).measurableSet.inter
          (isClosed_le hc continuous_const).measurableSet
    -- Bound each `(p, q)` term by `C1 * r^(1+ε) * R^2 * 2⁻¹^p * 2⁻¹^q`.
    have hterm : ∀ p q : ℕ,
        ENNReal.ofReal
          ((if p = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (p - 1)) ^ 2 / 2))) *
           (if q = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (q - 1)) ^ 2 / 2)))) *
          bad.σ A (Ap p ∩ Cq q) ≤
        ENNReal.ofReal (C1 * r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ q) := by
      intro p q
      set ep : ℝ := if p = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (p - 1)) ^ 2 / 2))
      set eq : ℝ := if q = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (q - 1)) ^ 2 / 2))
      have hep_nn : 0 ≤ ep := by dsimp [ep]; split_ifs <;> positivity
      have heq_nn : 0 ≤ eq := by dsimp [eq]; split_ifs <;> positivity
      have hAp_sub : Ap p ⊆ {x' | ‖x'.1 - x.1‖ ≤ (2 : ℝ) ^ p * R} := by
        intro x' hx'; dsimp [Ap] at hx'; split_ifs at hx' with hp0
        · subst hp0; simpa using hx'
        · exact hx'.2
      have hCq_sub : Cq q ⊆ {x' | ‖PA A (x' - x)‖ ≤ (2 : ℝ) ^ q * r} := by
        intro x' hx'; dsimp [Cq] at hx'; split_ifs at hx' with hq0
        · subst hq0; simpa using hx'
        · exact hx'.2
      by_cases hq_big : (1 : ℝ) / 2 < (2 : ℝ) ^ q * r
      · -- Case 1: `2^q * r > 1/2`
        have hmass : bad.σ A (Ap p ∩ Cq q) ≤ ENNReal.ofReal bad.Cmass :=
          (measure_mono (subset_univ _)).trans (bad.hmass A)
        refine (mul_le_mul_right hmass _).trans ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg hep_nn heq_nn)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : ep ≤ K1 * (2 : ℝ)⁻¹ ^ p := by simpa using hdec1 p
        have h7 : eq ≤ K7 * ((2 : ℝ)⁻¹ ^ q) ^ 7 := hdec7 q
        have hinv_lt : (2 : ℝ)⁻¹ ^ q < 2 * r := by
          rw [inv_pow, inv_lt_comm₀ (by positivity) (by positivity)]
          have : (2 * r)⁻¹ < (2 : ℝ) ^ q := by
            rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
            linarith
          exact this
        have hpow6 : ((2 : ℝ)⁻¹ ^ q) ^ 6 ≤ 64 * (r ^ (1 + bad.ε) * R ^ 2) := by
          have hle1 : ((2 : ℝ)⁻¹ ^ q) ^ 6 ≤ (2 * r) ^ 6 :=
            pow_le_pow_left₀ (by positivity) hinv_lt.le 6
          have hr_pow : r ^ 6 ≤ r ^ (1 + bad.ε) * R ^ 2 := by
            have hr1 : r ≤ 1 := hrR.trans hR1
            have hr_exp : r ^ (4 : ℝ) ≤ r ^ (1 + bad.ε) :=
              Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [bad.hε_lt])
            have hr_sq : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
            have h6 : r ^ 6 = r ^ (4 : ℝ) * r ^ 2 := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
            rw [h6]
            exact mul_le_mul hr_exp hr_sq (by positivity) (by positivity)
          have h26 : (2 * r) ^ 6 = 64 * r ^ 6 := by ring
          linarith
        have hq7_eq : ((2 : ℝ)⁻¹ ^ q) ^ 7 = ((2 : ℝ)⁻¹ ^ q) ^ 6 * (2 : ℝ)⁻¹ ^ q := by ring
        have hmul : ep * eq ≤ K1 * (2 : ℝ)⁻¹ ^ p * (K7 * (64 * (r ^ (1 + bad.ε) * R ^ 2) * (2 : ℝ)⁻¹ ^ q)) := by
          refine mul_le_mul h1 ?_ heq_nn (by positivity)
          exact h7.trans (by rw [hq7_eq]; gcongr)
        have hC1_ge : bad.Cmass * K1 * K7 * 64 ≤ C1 := by
          have h2 : 0 ≤ 4 * NK * bad.Crect * K3 * K3 := by have := bad.hCrect; positivity
          have h3 : 0 ≤ bad.Crect * K3 * K5 := by have := bad.hCrect; positivity
          dsimp [C1]; linarith
        have hfinal : ep * eq * bad.Cmass ≤
            (bad.Cmass * K1 * K7 * 64) * r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ q := by
          have := mul_le_mul_of_nonneg_right hmul bad.hCmass.le
          linarith
        refine hfinal.trans ?_
        have hpos_rhs : 0 ≤ r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ q := by positivity
        nlinarith
      · push Not at hq_big
        by_cases hp_big : (1 : ℝ) < (2 : ℝ) ^ p * R
        · -- Case 2: `2^q * r ≤ 1/2` and `2^p * R > 1`
          have hmeas_bound : bad.σ A (Ap p ∩ Cq q) ≤
              ENNReal.ofReal (4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := by
            let goodSet : Set (Z 3 2) := {x' | (A, x') ∈ bad.E ∧ x' ∈ K ∧ ‖PA A (x' - x)‖ ≤ (2 : ℝ) ^ q * r}
            have hdiff_null : bad.σ A ((Ap p ∩ Cq q) \ goodSet) = 0 := by
              have hsub : (Ap p ∩ Cq q) \ goodSet ⊆ {x' | (A, x') ∉ bad.E} ∪ Kᶜ := by
                intro x' ⟨⟨_, hq'⟩, hng⟩
                by_cases h1 : (A, x') ∈ bad.E
                · by_cases h2 : x' ∈ K
                  · exact (hng ⟨h1, h2, hCq_sub hq'⟩).elim
                  · exact Or.inr h2
                · exact Or.inl h1
              exact measure_mono_null hsub (measure_union_null (bad.hsupp_E A) (bad.hsupp_K A))
            have hcov : goodSet ⊆ ⋃ y ∈ centers,
                (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2}) := by
              intro x' hx'
              obtain ⟨y, hy, hny⟩ := hcenters x' hx'.2.1
              exact mem_biUnion hy ⟨hx', hny⟩
            have hle_sum : bad.σ A (Ap p ∩ Cq q) ≤
                ∑ y ∈ centers, bad.σ A (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2}) := by
              calc bad.σ A (Ap p ∩ Cq q)
                  ≤ bad.σ A (goodSet ∪ ((Ap p ∩ Cq q) \ goodSet)) :=
                    measure_mono fun x' hx' ↦ by by_cases hg : x' ∈ goodSet <;> tauto
                _ ≤ bad.σ A goodSet + bad.σ A ((Ap p ∩ Cq q) \ goodSet) := measure_union_le _ _
                _ = bad.σ A goodSet := by rw [hdiff_null, add_zero]
                _ ≤ bad.σ A (⋃ y ∈ centers, (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2})) :=
                    measure_mono hcov
                _ ≤ ∑ y ∈ centers, bad.σ A (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2}) :=
                    measure_biUnion_finset_le _ _
            have hpiece : ∀ y ∈ centers,
                bad.σ A (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2}) ≤
                ENNReal.ofReal (4 * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := by
              intro y _
              by_cases hne : (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2}).Nonempty
              · obtain ⟨x0, hx0g, hx0y⟩ := hne
                have hsub_rect : goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2} ⊆
                    rectSet A x0 (2 * ((2 : ℝ) ^ q * r)) 1 := by
                  intro x' ⟨hx'g, hx'y⟩
                  refine ⟨?_, ?_⟩
                  · have htri : x'.1 - x0.1 = (x'.1 - y) - (x0.1 - y) := by abel
                    rw [htri]
                    calc ‖(x'.1 - y) - (x0.1 - y)‖
                        ≤ ‖x'.1 - y‖ + ‖x0.1 - y‖ := norm_sub_le _ _
                      _ ≤ 1 / 2 + 1 / 2 := add_le_add hx'y hx0y
                      _ = 1 := by norm_num
                  · have hPA_lin : PA A (x' - x0) = PA A (x' - x) - PA A (x0 - x) := by
                      ext i; simp only [PA, PiLp.sub_apply, Prod.fst_sub, Prod.snd_sub,
                        map_sub]; ring
                    rw [hPA_lin]
                    calc ‖PA A (x' - x) - PA A (x0 - x)‖
                        ≤ ‖PA A (x' - x)‖ + ‖PA A (x0 - x)‖ := norm_sub_le _ _
                      _ ≤ (2 : ℝ) ^ q * r + (2 : ℝ) ^ q * r := add_le_add hx'g.2.2 hx0g.2.2
                      _ = 2 * ((2 : ℝ) ^ q * r) := by ring
                have h2qr_le : 2 * ((2 : ℝ) ^ q * r) ≤ 1 := by linarith
                calc bad.σ A (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2})
                    ≤ rectMass bad.σ A x0 (2 * ((2 : ℝ) ^ q * r)) 1 := measure_mono hsub_rect
                  _ ≤ ENNReal.ofReal (bad.Crect * (2 * ((2 : ℝ) ^ q * r)) ^ (1 + bad.ε) * 1 ^ 2) :=
                      bad.hrect A x0 _ 1 hx0g.1 (by positivity) h2qr_le le_rfl
                  _ ≤ ENNReal.ofReal (4 * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := by
                      apply ENNReal.ofReal_le_ofReal
                      rw [one_pow, mul_one, ← mul_assoc, Real.mul_rpow (by positivity) hr.le]
                      have h2q : (2 * (2 : ℝ) ^ q) ^ (1 + bad.ε) ≤ 4 * ((2 : ℝ) ^ q) ^ 2 := by
                        have hge1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ q := by
                          have : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
                          linarith
                        calc (2 * (2 : ℝ) ^ q) ^ (1 + bad.ε)
                            ≤ (2 * (2 : ℝ) ^ q) ^ (2 : ℝ) :=
                              Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [bad.hε_lt])
                          _ = 4 * ((2 : ℝ) ^ q) ^ 2 := by rw [Real.rpow_two]; ring
                      have hC : 0 ≤ bad.Crect := bad.hCrect.le
                      have hrp : 0 ≤ r ^ (1 + bad.ε) := by positivity
                      calc bad.Crect * ((2 * (2 : ℝ) ^ q) ^ (1 + bad.ε) * r ^ (1 + bad.ε))
                          ≤ bad.Crect * (4 * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := by gcongr
                        _ = 4 * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε) := by ring
              · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
                exact bot_le
            calc bad.σ A (Ap p ∩ Cq q)
                ≤ ∑ y ∈ centers, ENNReal.ofReal (4 * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) :=
                  hle_sum.trans (Finset.sum_le_sum hpiece)
              _ = ENNReal.ofReal (4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                  congr 1; dsimp [NK]; ring
          refine (mul_le_mul_right hmeas_bound _).trans ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg hep_nn heq_nn)]
          apply ENNReal.ofReal_le_ofReal
          have hp3 := hdec3 p
          have hq3 := hdec3 q
          have hp_inv : (2 : ℝ)⁻¹ ^ p < R := by
            rw [inv_pow, inv_lt_comm₀ (by positivity) (hr.trans_le hrR)]
            exact (inv_lt_iff_one_lt_mul₀ (hr.trans_le hrR)).mpr (by linarith)
          have hp3_bound : ((2 : ℝ)⁻¹ ^ p) ^ 3 ≤ R ^ 2 * (2 : ℝ)⁻¹ ^ p := by
            have : ((2 : ℝ)⁻¹ ^ p) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hp_inv.le 2
            have h3 : ((2 : ℝ)⁻¹ ^ p) ^ 3 = ((2 : ℝ)⁻¹ ^ p) ^ 2 * (2 : ℝ)⁻¹ ^ p := by ring
            rw [h3]; gcongr
          have hq_cancel : ((2 : ℝ)⁻¹ ^ q) ^ 3 * ((2 : ℝ) ^ q) ^ 2 = (2 : ℝ)⁻¹ ^ q := by
            have hmul1 : (2 : ℝ)⁻¹ ^ q * (2 : ℝ) ^ q = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
            calc ((2 : ℝ)⁻¹ ^ q) ^ 3 * ((2 : ℝ) ^ q) ^ 2
                = ((2 : ℝ)⁻¹ ^ q * (2 : ℝ) ^ q) ^ 2 * (2 : ℝ)⁻¹ ^ q := by ring
              _ = (2 : ℝ)⁻¹ ^ q := by rw [hmul1, one_pow, one_mul]
          have hC1_ge : 4 * NK * bad.Crect * K3 * K3 ≤ C1 := by
            have h1 : 0 ≤ bad.Cmass * K1 * K7 * 64 := by have := bad.hCmass; positivity
            have h3 : 0 ≤ bad.Crect * K3 * K5 := by have := bad.hCrect; positivity
            dsimp [C1]; linarith
          have hmul : ep * eq * (4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) ≤
              (4 * NK * bad.Crect * K3 * K3) * r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ q := by
            have hstep1 : ep * eq ≤ (K3 * (R ^ 2 * (2 : ℝ)⁻¹ ^ p)) * (K3 * ((2 : ℝ)⁻¹ ^ q) ^ 3) :=
              mul_le_mul (hp3.trans (by gcongr)) hq3 heq_nn (by positivity)
            have hstep2 := mul_le_mul_of_nonneg_right hstep1
              (show 0 ≤ 4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε) by
                have := bad.hCrect; positivity)
            calc ep * eq * (4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε))
                ≤ (K3 * (R ^ 2 * (2 : ℝ)⁻¹ ^ p)) * (K3 * ((2 : ℝ)⁻¹ ^ q) ^ 3) *
                    (4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := hstep2
              _ = (4 * NK * bad.Crect * K3 * K3) * r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ p *
                    (((2 : ℝ)⁻¹ ^ q) ^ 3 * ((2 : ℝ) ^ q) ^ 2) := by ring
              _ = _ := by rw [hq_cancel]
          refine hmul.trans ?_
          have hpos_rhs : 0 ≤ r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ q := by positivity
          nlinarith
        · -- Case 3: `2^q * r ≤ 1/2` and `2^p * R ≤ 1`
          push Not at hp_big
          set R' : ℝ := max ((2 : ℝ) ^ q * r) ((2 : ℝ) ^ p * R)
          have hR'_le1 : R' ≤ 1 := max_le (by linarith) hp_big
          have hsub_rect : Ap p ∩ Cq q ⊆ rectSet A x ((2 : ℝ) ^ q * r) R' := by
            intro x' ⟨hp', hq'⟩
            exact ⟨(hAp_sub hp').trans (le_max_right _ _), hCq_sub hq'⟩
          have hmeas_bound : bad.σ A (Ap p ∩ Cq q) ≤
              ENNReal.ofReal (bad.Crect * ((2 : ℝ) ^ q) ^ 4 * ((2 : ℝ) ^ p) ^ 2 *
                r ^ (1 + bad.ε) * R ^ 2) := by
            calc bad.σ A (Ap p ∩ Cq q)
                ≤ rectMass bad.σ A x ((2 : ℝ) ^ q * r) R' := measure_mono hsub_rect
              _ ≤ ENNReal.ofReal (bad.Crect * ((2 : ℝ) ^ q * r) ^ (1 + bad.ε) * R' ^ 2) :=
                  bad.hrect A x _ R' hxE (by positivity) (le_max_left _ _) hR'_le1
              _ ≤ ENNReal.ofReal (bad.Crect * ((2 : ℝ) ^ q) ^ 4 * ((2 : ℝ) ^ p) ^ 2 *
                    r ^ (1 + bad.ε) * R ^ 2) := by
                  apply ENNReal.ofReal_le_ofReal
                  rw [Real.mul_rpow (by positivity) hr.le]
                  have h2q1 : ((2 : ℝ) ^ q) ^ (1 + bad.ε) ≤ ((2 : ℝ) ^ q) ^ 2 := by
                    calc ((2 : ℝ) ^ q) ^ (1 + bad.ε)
                        ≤ ((2 : ℝ) ^ q) ^ (2 : ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
                            (by linarith [bad.hε_lt])
                      _ = ((2 : ℝ) ^ q) ^ 2 := Real.rpow_two _
                  have hR'_le : R' ≤ ((2 : ℝ) ^ q * (2 : ℝ) ^ p) * R := by
                    have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
                    have h1q : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
                    apply max_le
                    · calc (2 : ℝ) ^ q * r ≤ (2 : ℝ) ^ q * R := by gcongr
                        _ ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ p * R) := by gcongr; exact le_mul_of_one_le_left (hr.le.trans hrR) h1p
                        _ = ((2 : ℝ) ^ q * (2 : ℝ) ^ p) * R := by ring
                    · calc (2 : ℝ) ^ p * R = 1 * ((2 : ℝ) ^ p * R) := (one_mul _).symm
                        _ ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ p * R) :=
                            mul_le_mul_of_nonneg_right h1q (mul_nonneg (by positivity) (hr.le.trans hrR))
                        _ = ((2 : ℝ) ^ q * (2 : ℝ) ^ p) * R := by ring
                  have hR'_sq : R' ^ 2 ≤ ((2 : ℝ) ^ q) ^ 2 * ((2 : ℝ) ^ p) ^ 2 * R ^ 2 := by
                    calc R' ^ 2 ≤ (((2 : ℝ) ^ q * (2 : ℝ) ^ p) * R) ^ 2 :=
                          pow_le_pow_left₀ (le_trans (by positivity) (le_max_left _ _)) hR'_le 2
                      _ = ((2 : ℝ) ^ q) ^ 2 * ((2 : ℝ) ^ p) ^ 2 * R ^ 2 := by ring
                  have hmul := mul_le_mul h2q1 hR'_sq (by positivity) (by positivity)
                  have hC : 0 ≤ bad.Crect := bad.hCrect.le
                  have hrp : 0 ≤ r ^ (1 + bad.ε) := by positivity
                  calc bad.Crect * (((2 : ℝ) ^ q) ^ (1 + bad.ε) * r ^ (1 + bad.ε)) * R' ^ 2
                      = bad.Crect * r ^ (1 + bad.ε) * (((2 : ℝ) ^ q) ^ (1 + bad.ε) * R' ^ 2) := by ring
                    _ ≤ bad.Crect * r ^ (1 + bad.ε) * (((2 : ℝ) ^ q) ^ 2 * (((2 : ℝ) ^ q) ^ 2 * ((2 : ℝ) ^ p) ^ 2 * R ^ 2)) := by
                        exact mul_le_mul_of_nonneg_left hmul (mul_nonneg hC hrp)
                    _ = _ := by ring
          refine (mul_le_mul_right hmeas_bound _).trans ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg hep_nn heq_nn)]
          apply ENNReal.ofReal_le_ofReal
          have hp3 := hdec3 p
          have hq5 := hdec5 q
          have hp_cancel : ((2 : ℝ)⁻¹ ^ p) ^ 3 * ((2 : ℝ) ^ p) ^ 2 = (2 : ℝ)⁻¹ ^ p := by
            have hmul1 : (2 : ℝ)⁻¹ ^ p * (2 : ℝ) ^ p = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
            calc ((2 : ℝ)⁻¹ ^ p) ^ 3 * ((2 : ℝ) ^ p) ^ 2
                = ((2 : ℝ)⁻¹ ^ p * (2 : ℝ) ^ p) ^ 2 * (2 : ℝ)⁻¹ ^ p := by ring
              _ = (2 : ℝ)⁻¹ ^ p := by rw [hmul1, one_pow, one_mul]
          have hq_cancel : ((2 : ℝ)⁻¹ ^ q) ^ 5 * ((2 : ℝ) ^ q) ^ 4 = (2 : ℝ)⁻¹ ^ q := by
            have hmul1 : (2 : ℝ)⁻¹ ^ q * (2 : ℝ) ^ q = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
            calc ((2 : ℝ)⁻¹ ^ q) ^ 5 * ((2 : ℝ) ^ q) ^ 4
                = ((2 : ℝ)⁻¹ ^ q * (2 : ℝ) ^ q) ^ 4 * (2 : ℝ)⁻¹ ^ q := by ring
              _ = (2 : ℝ)⁻¹ ^ q := by rw [hmul1, one_pow, one_mul]
          have hC1_ge : bad.Crect * K3 * K5 ≤ C1 := by
            have h1 : 0 ≤ bad.Cmass * K1 * K7 * 64 := by have := bad.hCmass; positivity
            have h2 : 0 ≤ 4 * NK * bad.Crect * K3 * K3 := by have := bad.hCrect; positivity
            dsimp [C1]; linarith
          have hmul : ep * eq * (bad.Crect * ((2 : ℝ) ^ q) ^ 4 * ((2 : ℝ) ^ p) ^ 2 *
                r ^ (1 + bad.ε) * R ^ 2) ≤
              (bad.Crect * K3 * K5) * r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ q := by
            have hstep1 := mul_le_mul hp3 hq5 heq_nn (by positivity)
            have hstep2 := mul_le_mul_of_nonneg_right hstep1
              (show 0 ≤ bad.Crect * ((2 : ℝ) ^ q) ^ 4 * ((2 : ℝ) ^ p) ^ 2 *
                r ^ (1 + bad.ε) * R ^ 2 by have := bad.hCrect; positivity)
            calc _ ≤ (K3 * ((2 : ℝ)⁻¹ ^ p) ^ 3) * (K5 * ((2 : ℝ)⁻¹ ^ q) ^ 5) *
                    (bad.Crect * ((2 : ℝ) ^ q) ^ 4 * ((2 : ℝ) ^ p) ^ 2 *
                      r ^ (1 + bad.ε) * R ^ 2) := hstep2
              _ = (bad.Crect * K3 * K5) * r ^ (1 + bad.ε) * R ^ 2 *
                    (((2 : ℝ)⁻¹ ^ p) ^ 3 * ((2 : ℝ) ^ p) ^ 2) *
                    (((2 : ℝ)⁻¹ ^ q) ^ 5 * ((2 : ℝ) ^ q) ^ 4) := by ring
              _ = _ := by rw [hp_cancel, hq_cancel]
          refine hmul.trans ?_
          have hpos_rhs : 0 ≤ r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ q := by positivity
          nlinarith
    have hgeom : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)) = ENNReal.ofReal 2 := by
      have hsumm : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹ : ℝ) ^ n :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
      simp_rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      rw [tsum_geometric_two]
    calc ∫⁻ x' : Z 3 2,
          ENNReal.ofReal (Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
            Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂(bad.σ A)
        ≤ ∫⁻ x' : Z 3 2, ∑' pq : ℕ × ℕ, (Ap pq.1 ∩ Cq pq.2).indicator
            (fun _ ↦ ENNReal.ofReal
              ((if pq.1 = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (pq.1 - 1)) ^ 2 / 2))) *
               (if pq.2 = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (pq.2 - 1)) ^ 2 / 2))))) x' ∂(bad.σ A) :=
          lintegral_mono hdom
      _ = ∑' pq : ℕ × ℕ,
            ENNReal.ofReal
              ((if pq.1 = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (pq.1 - 1)) ^ 2 / 2))) *
               (if pq.2 = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (pq.2 - 1)) ^ 2 / 2)))) *
              bad.σ A (Ap pq.1 ∩ Cq pq.2) := by
          rw [lintegral_tsum]
          · congr 1; ext pq
            rw [lintegral_indicator ((hmeas_Ap pq.1).inter (hmeas_Cq pq.2)), setLIntegral_const]
          · intro pq; exact (measurable_const.indicator ((hmeas_Ap pq.1).inter (hmeas_Cq pq.2))).aemeasurable
      _ ≤ ∑' pq : ℕ × ℕ,
            ENNReal.ofReal (C1 * r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ pq.1 * (2 : ℝ)⁻¹ ^ pq.2) :=
          ENNReal.tsum_le_tsum fun pq ↦ hterm pq.1 pq.2
      _ = ∑' p : ℕ, ∑' q : ℕ,
            ENNReal.ofReal (C1 * r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ q) :=
          ENNReal.tsum_prod' (f := fun pq : ℕ × ℕ ↦
            ENNReal.ofReal (C1 * r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ pq.1 * (2 : ℝ)⁻¹ ^ pq.2))
      _ = ENNReal.ofReal (C1 * r ^ (1 + bad.ε) * R ^ 2) *
            (∑' p : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ p)) *
            (∑' q : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ q)) := by
          have h1 : ∀ p q : ℕ,
              ENNReal.ofReal (C1 * r ^ (1 + bad.ε) * R ^ 2 * (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ q) =
              ENNReal.ofReal (C1 * r ^ (1 + bad.ε) * R ^ 2) *
                ENNReal.ofReal ((2 : ℝ)⁻¹ ^ p) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ q) := by
            intro p q
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (4 * C1 * r ^ (1 + bad.ε) * R ^ 2) := by
          rw [hgeom, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- Integrate over `x` using `bad.hsupp_E` and `bad.hmass`.
  have hae_E : ∀ᵐ x ∂(bad.σ A), (A, x) ∈ bad.E := by
    rw [ae_iff]; exact bad.hsupp_E A
  calc ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
          Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂(bad.σ A) ∂(bad.σ A)
      ≤ ∫⁻ _x : Z 3 2, ENNReal.ofReal (4 * C1 * r ^ (1 + bad.ε) * R ^ 2) ∂(bad.σ A) :=
        lintegral_mono_ae (hae_E.mono fun x hx ↦ hinner x hx)
    _ = ENNReal.ofReal (4 * C1 * r ^ (1 + bad.ε) * R ^ 2) * bad.σ A univ := lintegral_const _
    _ ≤ ENNReal.ofReal (4 * C1 * r ^ (1 + bad.ε) * R ^ 2) * ENNReal.ofReal bad.Cmass :=
        mul_le_mul_right (bad.hmass A) _
    _ = ENNReal.ofReal (4 * C1 * bad.Cmass * r ^ (1 + bad.ε) * R ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **Spatial Gaussian projection-only bound (`R = 1` case):**
`∫ x, ∫ x', exp(-‖PA A (x'-x)‖²/(2r²)) dσ_A(x') dσ_A(x) ≤ C * r^(1+ε)`
for all `A : Mat 3 2` and `0 < r ≤ 1`. -/
theorem gauss_proj_bound {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat 3 2, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂(bad.σ A) ∂(bad.σ A) ≤
        ENNReal.ofReal (C * r ^ (1 + bad.ε)) := by
  obtain ⟨centers, hcenters⟩ := exists_finset_cover_fst bad.hK
  obtain ⟨K3, hK3, hdec3⟩ := exp_dyadic_decay 3
  set NK : ℝ := (centers.card : ℝ)
  set C1 : ℝ := bad.Cmass * K3 * 4 + 4 * NK * bad.Crect * K3
  have hC1_pos : 0 < C1 := by
    have h1 : 0 < bad.Cmass * K3 * 4 := by have := bad.hCmass; positivity
    have h2 : 0 ≤ 4 * NK * bad.Crect * K3 := by have := bad.hCrect; positivity
    linarith
  refine ⟨2 * C1 * bad.Cmass, by have := bad.hCmass; positivity, ?_⟩
  intro A r hr hr1
  have hinner : ∀ x : Z 3 2, (A, x) ∈ bad.E →
      ∫⁻ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂(bad.σ A) ≤
        ENNReal.ofReal (2 * C1 * r ^ (1 + bad.ε)) := by
    intro x _
    let Cq : ℕ → Set (Z 3 2) := fun q ↦
      if q = 0 then {x' | ‖PA A (x' - x)‖ ≤ r}
      else {x' | (2 : ℝ) ^ (q - 1) * r < ‖PA A (x' - x)‖ ∧ ‖PA A (x' - x)‖ ≤ (2 : ℝ) ^ q * r}
    have hcovC : ∀ x' : Z 3 2, ∃ q : ℕ, x' ∈ Cq q := by
      intro x'
      by_cases h0 : ‖PA A (x' - x)‖ ≤ r
      · exact ⟨0, by simp [Cq, h0]⟩
      · push Not at h0
        have hgt : 1 < ‖PA A (x' - x)‖ / r := (one_lt_div hr).mpr h0
        have hexp : ∃ m : ℕ, ‖PA A (x' - x)‖ / r ≤ (2 : ℝ) ^ m := by
          obtain ⟨m, hm⟩ := exists_nat_gt (‖PA A (x' - x)‖ / r)
          exact ⟨m, hm.le.trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)⟩
        let q := Nat.find hexp
        have hq_spec : ‖PA A (x' - x)‖ / r ≤ (2 : ℝ) ^ q := Nat.find_spec hexp
        have hq_ne : q ≠ 0 := by intro hz; rw [hz, pow_zero] at hq_spec; linarith
        have hq_prev : ¬ ‖PA A (x' - x)‖ / r ≤ (2 : ℝ) ^ (q - 1) :=
          Nat.find_min hexp (Nat.sub_lt (Nat.pos_of_ne_zero hq_ne) zero_lt_one)
        push Not at hq_prev
        refine ⟨q, ?_⟩
        simp only [Cq, if_neg hq_ne, mem_setOf_eq]
        exact ⟨(lt_div_iff₀ hr).mp hq_prev, (div_le_iff₀ hr).mp hq_spec⟩
    have hmeas_Cq : ∀ q, MeasurableSet (Cq q) := by
      intro q; unfold Cq
      have hc : Continuous fun x' : Z 3 2 ↦ ‖PA A (x' - x)‖ := by
        unfold PA
        have hlin : Continuous fun x' : Z 3 2 ↦ Matrix.toEuclideanLin A (x' - x).1 :=
          (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
            (continuous_fst.comp (continuous_id.sub continuous_const))
        exact Continuous.norm ((continuous_snd.comp (continuous_id.sub continuous_const)).sub hlin)
      split_ifs
      · exact isClosed_le hc continuous_const |>.measurableSet
      · exact (isOpen_lt continuous_const hc).measurableSet.inter
          (isClosed_le hc continuous_const).measurableSet
    have hdom : ∀ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ≤
        ∑' q : ℕ, (Cq q).indicator
          (fun _ ↦ ENNReal.ofReal
            (if q = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (q - 1)) ^ 2 / 2)))) x' := by
      intro x'
      obtain ⟨q, hq⟩ := hcovC x'
      refine le_trans ?_ (ENNReal.le_tsum q)
      rw [indicator_of_mem hq]
      apply ENNReal.ofReal_le_ofReal
      split_ifs with hq0
      · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      · simp only [Cq, if_neg hq0, mem_setOf_eq] at hq
        apply Real.exp_le_exp.mpr
        have hsq : ((2 : ℝ) ^ (q - 1) * r) ^ 2 ≤ ‖PA A (x' - x)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hq.1.le 2
        have hdiv : ((2 : ℝ) ^ (q - 1)) ^ 2 / 2 ≤ ‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        rw [neg_div]
        linarith
    have hterm : ∀ q : ℕ,
        ENNReal.ofReal (if q = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (q - 1)) ^ 2 / 2))) *
          bad.σ A (Cq q) ≤
        ENNReal.ofReal (C1 * r ^ (1 + bad.ε) * (2 : ℝ)⁻¹ ^ q) := by
      intro q
      set eq : ℝ := if q = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (q - 1)) ^ 2 / 2))
      have heq_nn : 0 ≤ eq := by dsimp [eq]; split_ifs <;> positivity
      have hCq_sub : Cq q ⊆ {x' | ‖PA A (x' - x)‖ ≤ (2 : ℝ) ^ q * r} := by
        intro x' hx'; dsimp [Cq] at hx'; split_ifs at hx' with hq0
        · subst hq0; simpa using hx'
        · exact hx'.2
      by_cases hq_big : (1 : ℝ) / 2 < (2 : ℝ) ^ q * r
      · refine (mul_le_mul_right ((measure_mono (subset_univ _)).trans (bad.hmass A)) _).trans ?_
        rw [← ENNReal.ofReal_mul heq_nn]
        apply ENNReal.ofReal_le_ofReal
        have h3 := hdec3 q
        have hinv_lt : (2 : ℝ)⁻¹ ^ q < 2 * r := by
          rw [inv_pow, inv_lt_comm₀ (by positivity) (by positivity)]
          exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by linarith)
        have hpow2 : ((2 : ℝ)⁻¹ ^ q) ^ 2 ≤ 4 * r ^ (1 + bad.ε) := by
          have h1 : ((2 : ℝ)⁻¹ ^ q) ^ 2 ≤ (2 * r) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hinv_lt.le 2
          have hr2 : r ^ 2 ≤ r ^ (1 + bad.ε) := by
            rw [← Real.rpow_two]
            exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [bad.hε_lt])
          nlinarith
        have hq3_eq : ((2 : ℝ)⁻¹ ^ q) ^ 3 = ((2 : ℝ)⁻¹ ^ q) ^ 2 * (2 : ℝ)⁻¹ ^ q := by ring
        have hC1_ge : bad.Cmass * K3 * 4 ≤ C1 := by
          have h2 : 0 ≤ 4 * NK * bad.Crect * K3 := by have := bad.hCrect; positivity
          dsimp [C1]; linarith
        have h1 : eq * bad.Cmass ≤ (bad.Cmass * K3 * 4) * r ^ (1 + bad.ε) * (2 : ℝ)⁻¹ ^ q := by
          have hle : eq ≤ K3 * (4 * r ^ (1 + bad.ε) * (2 : ℝ)⁻¹ ^ q) :=
            h3.trans (by rw [hq3_eq]; gcongr)
          have := mul_le_mul_of_nonneg_right hle bad.hCmass.le
          linarith
        have hpos_rhs : 0 ≤ r ^ (1 + bad.ε) * (2 : ℝ)⁻¹ ^ q := by positivity
        nlinarith
      · push Not at hq_big
        let goodSet : Set (Z 3 2) := {x' | (A, x') ∈ bad.E ∧ x' ∈ K ∧ ‖PA A (x' - x)‖ ≤ (2 : ℝ) ^ q * r}
        have hdiff_null : bad.σ A (Cq q \ goodSet) = 0 := by
          have hsub : Cq q \ goodSet ⊆ {x' | (A, x') ∉ bad.E} ∪ Kᶜ := by
            intro x' ⟨hq', hng⟩
            by_cases h1 : (A, x') ∈ bad.E
            · by_cases h2 : x' ∈ K
              · exact (hng ⟨h1, h2, hCq_sub hq'⟩).elim
              · exact Or.inr h2
            · exact Or.inl h1
          exact measure_mono_null hsub (measure_union_null (bad.hsupp_E A) (bad.hsupp_K A))
        have hcov : goodSet ⊆ ⋃ y ∈ centers, (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2}) := by
          intro x' hx'
          obtain ⟨y, hy, hny⟩ := hcenters x' hx'.2.1
          exact mem_biUnion hy ⟨hx', hny⟩
        have hmeas_bound : bad.σ A (Cq q) ≤
            ENNReal.ofReal (4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := by
          have hle_sum : bad.σ A (Cq q) ≤
              ∑ y ∈ centers, bad.σ A (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2}) := by
            calc bad.σ A (Cq q)
                ≤ bad.σ A (goodSet ∪ (Cq q \ goodSet)) :=
                  measure_mono fun x' hx' ↦ by by_cases hg : x' ∈ goodSet <;> tauto
              _ ≤ bad.σ A goodSet + bad.σ A (Cq q \ goodSet) := measure_union_le _ _
              _ = bad.σ A goodSet := by rw [hdiff_null, add_zero]
              _ ≤ bad.σ A (⋃ y ∈ centers, (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2})) :=
                  measure_mono hcov
              _ ≤ ∑ y ∈ centers, bad.σ A (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2}) :=
                  measure_biUnion_finset_le _ _
          have hpiece : ∀ y ∈ centers,
              bad.σ A (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2}) ≤
              ENNReal.ofReal (4 * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := by
            intro y _
            by_cases hne : (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2}).Nonempty
            · obtain ⟨x0, hx0g, hx0y⟩ := hne
              have hsub_rect : goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2} ⊆
                  rectSet A x0 (2 * ((2 : ℝ) ^ q * r)) 1 := by
                intro x' ⟨hx'g, hx'y⟩
                refine ⟨?_, ?_⟩
                · have htri : x'.1 - x0.1 = (x'.1 - y) - (x0.1 - y) := by abel
                  rw [htri]
                  calc ‖(x'.1 - y) - (x0.1 - y)‖ ≤ ‖x'.1 - y‖ + ‖x0.1 - y‖ := norm_sub_le _ _
                    _ ≤ 1 / 2 + 1 / 2 := add_le_add hx'y hx0y
                    _ = 1 := by norm_num
                · have hPA_lin : PA A (x' - x0) = PA A (x' - x) - PA A (x0 - x) := by
                    ext i; simp only [PA, PiLp.sub_apply, Prod.fst_sub, Prod.snd_sub,
                      map_sub]; ring
                  rw [hPA_lin]
                  calc ‖PA A (x' - x) - PA A (x0 - x)‖
                      ≤ ‖PA A (x' - x)‖ + ‖PA A (x0 - x)‖ := norm_sub_le _ _
                    _ ≤ (2 : ℝ) ^ q * r + (2 : ℝ) ^ q * r := add_le_add hx'g.2.2 hx0g.2.2
                    _ = 2 * ((2 : ℝ) ^ q * r) := by ring
              calc bad.σ A (goodSet ∩ {x' | ‖x'.1 - y‖ ≤ (1 : ℝ) / 2})
                  ≤ rectMass bad.σ A x0 (2 * ((2 : ℝ) ^ q * r)) 1 := measure_mono hsub_rect
                _ ≤ ENNReal.ofReal (bad.Crect * (2 * ((2 : ℝ) ^ q * r)) ^ (1 + bad.ε) * 1 ^ 2) :=
                    bad.hrect A x0 _ 1 hx0g.1 (by positivity) (by linarith) le_rfl
                _ ≤ ENNReal.ofReal (4 * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := by
                    apply ENNReal.ofReal_le_ofReal
                    rw [one_pow, mul_one, ← mul_assoc, Real.mul_rpow (by positivity) hr.le]
                    have h2q : (2 * (2 : ℝ) ^ q) ^ (1 + bad.ε) ≤ 4 * ((2 : ℝ) ^ q) ^ 2 := by
                      have hge1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ q := by
                        have : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num); linarith
                      calc (2 * (2 : ℝ) ^ q) ^ (1 + bad.ε)
                          ≤ (2 * (2 : ℝ) ^ q) ^ (2 : ℝ) :=
                            Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [bad.hε_lt])
                        _ = 4 * ((2 : ℝ) ^ q) ^ 2 := by rw [Real.rpow_two]; ring
                    have hC : 0 ≤ bad.Crect := bad.hCrect.le
                    have hrp : 0 ≤ r ^ (1 + bad.ε) := by positivity
                    calc bad.Crect * ((2 * (2 : ℝ) ^ q) ^ (1 + bad.ε) * r ^ (1 + bad.ε))
                        ≤ bad.Crect * (4 * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := by gcongr
                      _ = 4 * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε) := by ring
            · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
          calc bad.σ A (Cq q)
              ≤ ∑ y ∈ centers, ENNReal.ofReal (4 * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) :=
                hle_sum.trans (Finset.sum_le_sum hpiece)
            _ = ENNReal.ofReal (4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                congr 1; dsimp [NK]; ring
        refine (mul_le_mul_right hmeas_bound _).trans ?_
        rw [← ENNReal.ofReal_mul heq_nn]
        apply ENNReal.ofReal_le_ofReal
        have hq3 := hdec3 q
        have hq_cancel : ((2 : ℝ)⁻¹ ^ q) ^ 3 * ((2 : ℝ) ^ q) ^ 2 = (2 : ℝ)⁻¹ ^ q := by
          have hmul1 : (2 : ℝ)⁻¹ ^ q * (2 : ℝ) ^ q = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
          calc ((2 : ℝ)⁻¹ ^ q) ^ 3 * ((2 : ℝ) ^ q) ^ 2
              = ((2 : ℝ)⁻¹ ^ q * (2 : ℝ) ^ q) ^ 2 * (2 : ℝ)⁻¹ ^ q := by ring
            _ = (2 : ℝ)⁻¹ ^ q := by rw [hmul1, one_pow, one_mul]
        have hC1_ge : 4 * NK * bad.Crect * K3 ≤ C1 := by
          have h1 : 0 ≤ bad.Cmass * K3 * 4 := by have := bad.hCmass; positivity
          dsimp [C1]; linarith
        have h1 : eq * (4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) ≤
            (4 * NK * bad.Crect * K3) * r ^ (1 + bad.ε) * (2 : ℝ)⁻¹ ^ q := by
          have hstep := mul_le_mul_of_nonneg_right hq3
            (show 0 ≤ 4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε) by
              have := bad.hCrect; positivity)
          calc _ ≤ (K3 * ((2 : ℝ)⁻¹ ^ q) ^ 3) *
                  (4 * NK * bad.Crect * ((2 : ℝ) ^ q) ^ 2 * r ^ (1 + bad.ε)) := hstep
            _ = (4 * NK * bad.Crect * K3) * r ^ (1 + bad.ε) *
                  (((2 : ℝ)⁻¹ ^ q) ^ 3 * ((2 : ℝ) ^ q) ^ 2) := by ring
            _ = _ := by rw [hq_cancel]
        have hpos_rhs : 0 ≤ r ^ (1 + bad.ε) * (2 : ℝ)⁻¹ ^ q := by positivity
        nlinarith
    have hgeom : (∑' q : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ q)) = ENNReal.ofReal 2 := by
      have hsumm : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹ : ℝ) ^ n :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
      simp_rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      rw [tsum_geometric_two]
    calc ∫⁻ x' : Z 3 2, ENNReal.ofReal (Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂(bad.σ A)
        ≤ ∫⁻ x' : Z 3 2, ∑' q : ℕ, (Cq q).indicator
            (fun _ ↦ ENNReal.ofReal
              (if q = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (q - 1)) ^ 2 / 2)))) x' ∂(bad.σ A) :=
          lintegral_mono hdom
      _ = ∑' q : ℕ, ENNReal.ofReal
            (if q = 0 then (1 : ℝ) else Real.exp (-(((2 : ℝ) ^ (q - 1)) ^ 2 / 2))) *
            bad.σ A (Cq q) := by
          rw [lintegral_tsum]
          · congr 1; ext q
            rw [lintegral_indicator (hmeas_Cq q), setLIntegral_const]
          · intro q; exact (measurable_const.indicator (hmeas_Cq q)).aemeasurable
      _ ≤ ∑' q : ℕ, ENNReal.ofReal (C1 * r ^ (1 + bad.ε) * (2 : ℝ)⁻¹ ^ q) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (C1 * r ^ (1 + bad.ε)) * ∑' q : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ q) := by
          simp_rw [ENNReal.ofReal_mul (show 0 ≤ C1 * r ^ (1 + bad.ε) by positivity),
            ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (2 * C1 * r ^ (1 + bad.ε)) := by
          rw [hgeom, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hae_E : ∀ᵐ x ∂(bad.σ A), (A, x) ∈ bad.E := by
    rw [ae_iff]; exact bad.hsupp_E A
  calc ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂(bad.σ A) ∂(bad.σ A)
      ≤ ∫⁻ _x : Z 3 2, ENNReal.ofReal (2 * C1 * r ^ (1 + bad.ε)) ∂(bad.σ A) :=
        lintegral_mono_ae (hae_E.mono fun x hx ↦ hinner x hx)
    _ = ENNReal.ofReal (2 * C1 * r ^ (1 + bad.ε)) * bad.σ A univ := lintegral_const _
    _ ≤ ENNReal.ofReal (2 * C1 * r ^ (1 + bad.ε)) * ENNReal.ofReal bad.Cmass :=
        mul_le_mul_right (bad.hmass A) _
    _ = ENNReal.ofReal (2 * C1 * bad.Cmass * r ^ (1 + bad.ε)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Bi-Lipschitz comparison on `box 3 2 b`: `‖x‖² ≤ C_b * (‖x.1‖² + ‖PA A x‖²)`. -/
private lemma norm_sq_le_shear_coord {b : ℝ} (hb : 0 < b) {A : Mat 3 2} (hA : A ∈ box 3 2 b)
    (x : Z 3 2) :
    ‖x‖ ^ 2 ≤ (2 + 12 * b ^ 2) * (‖x.1‖ ^ 2 + ‖PA A x‖ ^ 2) := by
  have hAx : ‖Matrix.toEuclideanLin A x.1‖ ^ 2 ≤ 6 * b ^ 2 * ‖x.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin 2, ‖Matrix.toEuclideanLin A x.1 i‖ ^ 2 ≤
        3 * b ^ 2 * ∑ j : Fin 3, ‖x.1 j‖ ^ 2 := by
      intro i
      change |∑ j : Fin 3, A i j * x.1 j| ^ 2 ≤ _
      have h1 : |∑ j : Fin 3, A i j * x.1 j| ≤ ∑ j : Fin 3, b * |x.1 j| := by
        calc |∑ j : Fin 3, A i j * x.1 j|
            ≤ ∑ j : Fin 3, |A i j * x.1 j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin 3, |A i j| * |x.1 j| := by simp_rw [abs_mul]
          _ ≤ ∑ j : Fin 3, b * |x.1 j| := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
      have h2 : (∑ j : Fin 3, b * |x.1 j|) ^ 2 ≤ 3 * b ^ 2 * ∑ j : Fin 3, |x.1 j| ^ 2 := by
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (b * |x.1 0| - b * |x.1 1|), sq_nonneg (b * |x.1 1| - b * |x.1 2|),
          sq_nonneg (b * |x.1 0| - b * |x.1 2|)]
      calc |∑ j : Fin 3, A i j * x.1 j| ^ 2
          ≤ (∑ j : Fin 3, b * |x.1 j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ ≤ 3 * b ^ 2 * ∑ j : Fin 3, |x.1 j| ^ 2 := h2
        _ = 3 * b ^ 2 * ∑ j : Fin 3, ‖x.1 j‖ ^ 2 := by simp_rw [Real.norm_eq_abs]
    calc ∑ i : Fin 2, ‖Matrix.toEuclideanLin A x.1 i‖ ^ 2
        ≤ ∑ _i : Fin 2, (3 * b ^ 2 * ∑ j : Fin 3, ‖x.1 j‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = 6 * b ^ 2 * ∑ j : Fin 3, ‖x.1 j‖ ^ 2 := by simp [Fin.sum_univ_two]; ring
  have hx2 : ‖x.2‖ ^ 2 ≤ 2 * ‖PA A x‖ ^ 2 + 2 * ‖Matrix.toEuclideanLin A x.1‖ ^ 2 := by
    have hEq : x.2 = PA A x + Matrix.toEuclideanLin A x.1 := by unfold PA; abel
    have htri : ‖x.2‖ ≤ ‖PA A x‖ + ‖Matrix.toEuclideanLin A x.1‖ := by
      rw [hEq]; exact norm_add_le _ _
    have hsq : ‖x.2‖ ^ 2 ≤ (‖PA A x‖ + ‖Matrix.toEuclideanLin A x.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖PA A x‖ - ‖Matrix.toEuclideanLin A x.1‖)]
  have hmax : ‖x‖ ^ 2 ≤ max (‖x.1‖ ^ 2) (‖x.2‖ ^ 2) := by
    rw [Prod.norm_def]
    rcases le_total ‖x.1‖ ‖x.2‖ with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  refine hmax.trans (max_le ?_ ?_)
  · nlinarith [sq_nonneg b, sq_nonneg ‖x.1‖, sq_nonneg ‖PA A x‖]
  · nlinarith [sq_nonneg b, sq_nonneg ‖x.1‖, sq_nonneg ‖PA A x‖]

/-- **Spatial Gaussian Frostman bound (`F_low` case):**
`∫ x, ∫ x', exp(-(‖x'.1 - x.1‖² + ‖PA A (x'-x)‖²)/(2R²)) dσ_A(x') dσ_A(x) ≤ C * R^s`
for all `A : Mat 3 2` and `0 < R ≤ 1` (assuming `0 ≤ s < 4`). -/
theorem gauss_frost_bound {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s < 4) {K : Set (Z 3 2)}
    (bad : RectBadFamily s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat 3 2, ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2)))
          ∂(bad.σ A) ∂(bad.σ A) ≤
        ENNReal.ofReal (C * R ^ s) := by
  set c : ℝ := (2 + 12 * bad.b ^ 2)⁻¹
  have hc : 0 < c := by positivity
  obtain ⟨K5, hK5, hdec5⟩ := exp_dyadic_decay_scaled hc 5
  set C1 : ℝ := (bad.Cfrost + bad.Cmass) * K5
  have hC1_pos : 0 < C1 := by have := bad.hCfrost; have := bad.hCmass; positivity
  refine ⟨2 * C1 * bad.Cmass, by have := bad.hCmass; positivity, ?_⟩
  intro A R hR hR1
  by_cases hA : A ∈ box 3 2 bad.b
  · have hinner : ∀ x : Z 3 2,
        ∫⁻ x' : Z 3 2,
          ENNReal.ofReal (Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2)))
            ∂(bad.σ A) ≤
          ENNReal.ofReal (2 * C1 * R ^ s) := by
      intro x
      let Bp : ℕ → Set (Z 3 2) := fun p ↦
        if p = 0 then Metric.closedBall x R
        else {x' | (2 : ℝ) ^ (p - 1) * R < ‖x' - x‖ ∧ ‖x' - x‖ ≤ (2 : ℝ) ^ p * R}
      have hcov : ∀ x' : Z 3 2, ∃ p : ℕ, x' ∈ Bp p := by
        intro x'
        by_cases h0 : ‖x' - x‖ ≤ R
        · exact ⟨0, by simp [Bp, Metric.mem_closedBall, dist_eq_norm, h0]⟩
        · push Not at h0
          have hgt : 1 < ‖x' - x‖ / R := (one_lt_div hR).mpr h0
          have hexp : ∃ m : ℕ, ‖x' - x‖ / R ≤ (2 : ℝ) ^ m := by
            obtain ⟨m, hm⟩ := exists_nat_gt (‖x' - x‖ / R)
            exact ⟨m, hm.le.trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)⟩
          let p := Nat.find hexp
          have hp_spec : ‖x' - x‖ / R ≤ (2 : ℝ) ^ p := Nat.find_spec hexp
          have hp_ne : p ≠ 0 := by intro hz; rw [hz, pow_zero] at hp_spec; linarith
          have hp_prev : ¬ ‖x' - x‖ / R ≤ (2 : ℝ) ^ (p - 1) :=
            Nat.find_min hexp (Nat.sub_lt (Nat.pos_of_ne_zero hp_ne) zero_lt_one)
          push Not at hp_prev
          refine ⟨p, ?_⟩
          simp only [Bp, if_neg hp_ne, mem_setOf_eq]
          exact ⟨(lt_div_iff₀ hR).mp hp_prev, (div_le_iff₀ hR).mp hp_spec⟩
      have hmeas_Bp : ∀ p, MeasurableSet (Bp p) := by
        intro p; unfold Bp
        have hc : Continuous fun x' : Z 3 2 ↦ ‖x' - x‖ := by fun_prop
        split_ifs
        · exact measurableSet_closedBall
        · exact (isOpen_lt continuous_const hc).measurableSet.inter
            (isClosed_le hc continuous_const).measurableSet
      have hdom : ∀ x' : Z 3 2,
          ENNReal.ofReal (Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2))) ≤
          ∑' p : ℕ, (Bp p).indicator
            (fun _ ↦ ENNReal.ofReal
              (if p = 0 then (1 : ℝ) else Real.exp (-c * ((2 : ℝ) ^ (p - 1)) ^ 2 / 2))) x' := by
        intro x'
        obtain ⟨p, hp⟩ := hcov x'
        refine le_trans ?_ (ENNReal.le_tsum p)
        rw [indicator_of_mem hp]
        apply ENNReal.ofReal_le_ofReal
        split_ifs with hp0
        · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
        · simp only [Bp, if_neg hp0, mem_setOf_eq] at hp
          apply Real.exp_le_exp.mpr
          have hbilip := norm_sq_le_shear_coord bad.hb hA (x' - x)
          have hlow : c * ‖x' - x‖ ^ 2 ≤ ‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2 := by
            dsimp [c]
            rw [inv_mul_le_iff₀ (by positivity)]
            exact hbilip
          have hsq : ((2 : ℝ) ^ (p - 1) * R) ^ 2 ≤ ‖x' - x‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hp.1.le 2
          have hdiv : c * ((2 : ℝ) ^ (p - 1)) ^ 2 / 2 ≤
              (‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have : c * ((2 : ℝ) ^ (p - 1) * R) ^ 2 ≤ ‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2 :=
              (mul_le_mul_of_nonneg_left hsq hc.le).trans hlow
            nlinarith
          rw [neg_div, neg_mul, neg_div]
          linarith
      have hterm : ∀ p : ℕ,
          ENNReal.ofReal (if p = 0 then (1 : ℝ) else Real.exp (-c * ((2 : ℝ) ^ (p - 1)) ^ 2 / 2)) *
            bad.σ A (Bp p) ≤
          ENNReal.ofReal (C1 * R ^ s * (2 : ℝ)⁻¹ ^ p) := by
        intro p
        set ep : ℝ := if p = 0 then (1 : ℝ) else Real.exp (-c * ((2 : ℝ) ^ (p - 1)) ^ 2 / 2)
        have hep_nn : 0 ≤ ep := by dsimp [ep]; split_ifs <;> positivity
        have hp5 := hdec5 p
        have hBp_sub : Bp p ⊆ Metric.closedBall x ((2 : ℝ) ^ p * R) := by
          intro x' hx'; dsimp [Bp] at hx'; split_ifs at hx' with hp0
          · subst hp0; simpa using hx'
          · simpa [Metric.mem_closedBall, dist_eq_norm] using hx'.2
        by_cases hp_le : (2 : ℝ) ^ p * R ≤ 1
        · have hf : bad.σ A (Bp p) ≤ ENNReal.ofReal (bad.Cfrost * ((2 : ℝ) ^ p * R) ^ s) :=
            (measure_mono hBp_sub).trans (bad.hfrost A x _ (by positivity) hp_le)
          refine (mul_le_mul_right hf _).trans ?_
          rw [← ENNReal.ofReal_mul hep_nn]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow (by positivity) hR.le]
          have h2ps : ((2 : ℝ) ^ p) ^ s ≤ ((2 : ℝ) ^ p) ^ 4 := by
            calc ((2 : ℝ) ^ p) ^ s
                ≤ ((2 : ℝ) ^ p) ^ (4 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hs4.le
              _ = ((2 : ℝ) ^ p) ^ 4 := by
                  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hp_cancel : ((2 : ℝ)⁻¹ ^ p) ^ 5 * ((2 : ℝ) ^ p) ^ 4 = (2 : ℝ)⁻¹ ^ p := by
            have hmul1 : (2 : ℝ)⁻¹ ^ p * (2 : ℝ) ^ p = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
            calc ((2 : ℝ)⁻¹ ^ p) ^ 5 * ((2 : ℝ) ^ p) ^ 4
                = ((2 : ℝ)⁻¹ ^ p * (2 : ℝ) ^ p) ^ 4 * (2 : ℝ)⁻¹ ^ p := by ring
              _ = (2 : ℝ)⁻¹ ^ p := by rw [hmul1, one_pow, one_mul]
          have hCf_le : bad.Cfrost * K5 ≤ C1 := by
            have := bad.hCmass; dsimp [C1]; nlinarith
          have h1 : ep * (bad.Cfrost * (((2 : ℝ) ^ p) ^ s * R ^ s)) ≤
              (bad.Cfrost * K5) * R ^ s * (2 : ℝ)⁻¹ ^ p := by
            have hCf_nn : 0 ≤ bad.Cfrost := bad.hCfrost.le
            calc ep * (bad.Cfrost * (((2 : ℝ) ^ p) ^ s * R ^ s))
                ≤ (K5 * ((2 : ℝ)⁻¹ ^ p) ^ 5) * (bad.Cfrost * (((2 : ℝ) ^ p) ^ 4 * R ^ s)) := by
                  gcongr
              _ = (bad.Cfrost * K5) * R ^ s * (((2 : ℝ)⁻¹ ^ p) ^ 5 * ((2 : ℝ) ^ p) ^ 4) := by ring
              _ = _ := by rw [hp_cancel]
          have hpos_rhs : 0 ≤ R ^ s * (2 : ℝ)⁻¹ ^ p := by positivity
          nlinarith
        · push Not at hp_le
          have hm : bad.σ A (Bp p) ≤ ENNReal.ofReal bad.Cmass :=
            (measure_mono (subset_univ _)).trans (bad.hmass A)
          refine (mul_le_mul_right hm _).trans ?_
          rw [← ENNReal.ofReal_mul hep_nn]
          apply ENNReal.ofReal_le_ofReal
          have hp_inv : (2 : ℝ)⁻¹ ^ p < R := by
            rw [inv_pow, inv_lt_comm₀ (by positivity) hR]
            exact (inv_lt_iff_one_lt_mul₀ hR).mpr (by linarith)
          have hp4 : ((2 : ℝ)⁻¹ ^ p) ^ 4 ≤ R ^ s := by
            calc ((2 : ℝ)⁻¹ ^ p) ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (by positivity) hp_inv.le 4
              _ = R ^ (4 : ℝ) := by
                  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              _ ≤ R ^ s := Real.rpow_le_rpow_of_exponent_ge hR hR1 hs4.le
          have hp5_eq : ((2 : ℝ)⁻¹ ^ p) ^ 5 = ((2 : ℝ)⁻¹ ^ p) ^ 4 * (2 : ℝ)⁻¹ ^ p := by ring
          have hCm_le : bad.Cmass * K5 ≤ C1 := by
            have := bad.hCfrost; dsimp [C1]; nlinarith
          have h1 : ep * bad.Cmass ≤ (bad.Cmass * K5) * R ^ s * (2 : ℝ)⁻¹ ^ p := by
            have hle : ep ≤ K5 * (R ^ s * (2 : ℝ)⁻¹ ^ p) :=
              hp5.trans (by rw [hp5_eq]; gcongr)
            have := mul_le_mul_of_nonneg_right hle bad.hCmass.le
            linarith
          have hpos_rhs : 0 ≤ R ^ s * (2 : ℝ)⁻¹ ^ p := by positivity
          nlinarith
      have hgeom : (∑' p : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ p)) = ENNReal.ofReal 2 := by
        have hsumm : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹ : ℝ) ^ n :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
        simp_rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
        rw [tsum_geometric_two]
      calc ∫⁻ x' : Z 3 2,
            ENNReal.ofReal (Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2)))
              ∂(bad.σ A)
          ≤ ∫⁻ x' : Z 3 2, ∑' p : ℕ, (Bp p).indicator
              (fun _ ↦ ENNReal.ofReal
                (if p = 0 then (1 : ℝ) else Real.exp (-c * ((2 : ℝ) ^ (p - 1)) ^ 2 / 2))) x' ∂(bad.σ A) :=
            lintegral_mono hdom
        _ = ∑' p : ℕ, ENNReal.ofReal
              (if p = 0 then (1 : ℝ) else Real.exp (-c * ((2 : ℝ) ^ (p - 1)) ^ 2 / 2)) *
              bad.σ A (Bp p) := by
            rw [lintegral_tsum]
            · congr 1; ext p
              rw [lintegral_indicator (hmeas_Bp p), setLIntegral_const]
            · intro p; exact (measurable_const.indicator (hmeas_Bp p)).aemeasurable
        _ ≤ ∑' p : ℕ, ENNReal.ofReal (C1 * R ^ s * (2 : ℝ)⁻¹ ^ p) := ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal (C1 * R ^ s) * ∑' p : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ p) := by
            simp_rw [ENNReal.ofReal_mul (show 0 ≤ C1 * R ^ s by positivity),
              ENNReal.tsum_mul_left]
        _ = ENNReal.ofReal (2 * C1 * R ^ s) := by
            rw [hgeom, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    calc ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
          ENNReal.ofReal (Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2)))
            ∂(bad.σ A) ∂(bad.σ A)
        ≤ ∫⁻ _x : Z 3 2, ENNReal.ofReal (2 * C1 * R ^ s) ∂(bad.σ A) := lintegral_mono hinner
      _ = ENNReal.ofReal (2 * C1 * R ^ s) * bad.σ A univ := lintegral_const _
      _ ≤ ENNReal.ofReal (2 * C1 * R ^ s) * ENNReal.ofReal bad.Cmass :=
          mul_le_mul_right (bad.hmass A) _
      _ = ENNReal.ofReal (2 * C1 * bad.Cmass * R ^ s) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · rw [bad.hzero A hA]
    simp

/-! ### Part 3: Fourier transform `g_A(η, ζ)` and the three Fourier inversion bounds -/

/-- The Fourier transform of `σ_A` in `(y, P_A x)` coordinates:
`g_A(η, ζ) = ∫ x, exp(i (⟨x.1, η⟩ + ⟨P_A x, ζ⟩)) dσ_A(x)`. -/
def gFourier (σ : Kernel (Mat 3 2) (Z 3 2)) (A : Mat 3 2) (η : E 3) (ζ : E 2) : ℂ :=
  ∫ x : Z 3 2, Complex.exp (((inner ℝ x.1 η + inner ℝ (PA A x) ζ : ℝ) : ℂ) * Complex.I) ∂(σ A)

/-- Measurability of `(A, η, ζ) ↦ gFourier σ A η ζ` when `σ A univ ≤ Cmass`. -/
lemma measurable_gFourier {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) :
    Measurable fun q : (Mat 3 2 × E 3) × E 2 ↦ gFourier bad.σ q.1.1 q.1.2 q.2 := by
  letI : IsSFiniteKernel bad.σ := bad.hSFin
  have hfin : ∀ A, IsFiniteMeasure (bad.σ A) := fun A ↦
    ⟨lt_of_le_of_lt (bad.hmass A) ENNReal.ofReal_lt_top⟩
  have hcont : Continuous fun p : ((Mat 3 2 × E 3) × E 2) × Z 3 2 ↦
      Complex.exp (((inner ℝ p.2.1 p.1.1.2 + inner ℝ (PA p.1.1.1 p.2) p.1.2 : ℝ) : ℂ) * Complex.I) := by
    have hPA : Continuous fun p : ((Mat 3 2 × E 3) × E 2) × Z 3 2 ↦ PA p.1.1.1 p.2 := by
      unfold PA
      have hlin : Continuous fun p : ((Mat 3 2 × E 3) × E 2) × Z 3 2 ↦
          Matrix.toEuclideanLin p.1.1.1 p.2.1 := by
        have hpi : Continuous fun p : ((Mat 3 2 × E 3) × E 2) × Z 3 2 ↦
            fun i : Fin 2 ↦ ∑ j : Fin 3, p.1.1.1 i j * p.2.1 j := by
          rw [continuous_pi_iff]; intro i; fun_prop
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi
      exact (continuous_snd.comp continuous_snd).sub hlin
    have hin1 : Continuous fun p : ((Mat 3 2 × E 3) × E 2) × Z 3 2 ↦ inner ℝ p.2.1 p.1.1.2 :=
      Continuous.inner (continuous_fst.comp continuous_snd) (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have hin2 : Continuous fun p : ((Mat 3 2 × E 3) × E 2) × Z 3 2 ↦ inner ℝ (PA p.1.1.1 p.2) p.1.2 :=
      Continuous.inner hPA (continuous_snd.comp continuous_fst)
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (hin1.add hin2)).mul continuous_const)
  have hmeas_prod : StronglyMeasurable (Function.uncurry fun (q : (Mat 3 2 × E 3) × E 2) (x : Z 3 2) ↦
      Complex.exp (((inner ℝ x.1 q.1.2 + inner ℝ (PA q.1.1 x) q.2 : ℝ) : ℂ) * Complex.I)) :=
    hcont.stronglyMeasurable
  exact (StronglyMeasurable.integral_kernel_prod_right
    (κ := Kernel.comap bad.σ (fun q : (Mat 3 2 × E 3) × E 2 ↦ q.1.1)
      (measurable_fst.comp measurable_fst)) hmeas_prod).measurable

/-- Uniform norm bound `‖gFourier bad.σ A η ζ‖ ≤ bad.Cmass`. -/
lemma norm_gFourier_le {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    (A : Mat 3 2) (η : E 3) (ζ : E 2) :
    ‖gFourier bad.σ A η ζ‖ ≤ bad.Cmass := by
  haveI : IsFiniteMeasure (bad.σ A) := ⟨lt_of_le_of_lt (bad.hmass A) ENNReal.ofReal_lt_top⟩
  unfold gFourier
  calc ‖∫ x : Z 3 2, Complex.exp (((inner ℝ x.1 η + inner ℝ (PA A x) ζ : ℝ) : ℂ) * Complex.I) ∂(bad.σ A)‖
      ≤ ∫ x : Z 3 2, ‖Complex.exp (((inner ℝ x.1 η + inner ℝ (PA A x) ζ : ℝ) : ℂ) * Complex.I)‖ ∂(bad.σ A) :=
        norm_integral_le_integral_norm _
    _ = ∫ _x : Z 3 2, (1 : ℝ) ∂(bad.σ A) := by
        congr 1; ext x; exact Complex.norm_exp_ofReal_mul_I _
    _ = (bad.σ A).real univ := by simp [Measure.real]
    _ ≤ bad.Cmass := by
        rw [Measure.real, ← ENNReal.toReal_ofReal bad.hCmass.le]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (bad.hmass A)

/-- Standard `d`-dimensional Gaussian Fourier integral identity. -/
private lemma gauss_fourier_eval {d : ℕ} {t : ℝ} (ht : 0 < t) (v : E d) :
    ∫ ξ : E d, Complex.exp (((inner ℝ v ξ : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ)) *
        Real.exp (-‖v‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hb' : 0 < ((t ^ 2 / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E d) hb' Complex.I v
  have e : (fun ξ : E d ↦ Complex.exp (((inner ℝ v ξ : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) =
      fun ξ : E d ↦ Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 +
        Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)) := by
    funext ξ
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have a1 : (Real.pi : ℂ) / ((t ^ 2 / 2 : ℝ) : ℂ) = ((Real.pi / (t ^ 2 / 2) : ℝ) : ℂ) :=
    (Complex.ofReal_div _ _).symm
  have a2 : (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) := by simp
  have a3 : Real.pi / (t ^ 2 / 2) = (2 * Real.pi) * t ^ (-2 : ℝ) := by
    rw [Real.rpow_neg ht.le, Real.rpow_two]; field_simp
  have a4 : (t ^ (-2 : ℝ)) ^ ((d : ℝ) / 2) = t ^ (-(d : ℝ)) := by
    rw [← Real.rpow_mul ht.le]; congr 1; ring
  have h1 : ((Real.pi : ℂ) / ((t ^ 2 / 2 : ℝ) : ℂ)) ^ ((d : ℂ) / 2) =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ)) : ℝ) : ℂ) := by
    rw [a1, a2, ← Complex.ofReal_cpow (by positivity), a3,
      Real.mul_rpow (by positivity) (by positivity), a4]
  have h2 : Complex.exp (Complex.I ^ 2 * ((‖v‖ : ℝ) : ℂ) ^ 2 /
      (4 * ((t ^ 2 / 2 : ℝ) : ℂ))) =
      ((Real.exp (-‖v‖ ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.I_sq]; congr 1; push_cast; ring
  rw [e, h, finrank_euclideanSpace_fin, h1, h2, ← Complex.ofReal_mul]

/-- Integrability of `ξ ↦ exp(-b ‖ξ‖²)` on `E d`. -/
private lemma integrable_gauss_E {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : E d ↦ Real.exp (-(b * ‖ξ‖ ^ 2))) := by
  have hb' : 0 < ((b : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hb
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E d) hb' 0 0).norm
  refine h.congr (ae_of_all _ fun ξ ↦ ?_)
  have e : -((b : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E d) ξ : ℝ) : ℂ) =
      ((-(b * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  show ‖Complex.exp (-((b : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 +
    0 * ((inner ℝ (0 : E d) ξ : ℝ) : ℂ))‖ = Real.exp (-(b * ‖ξ‖ ^ 2))
  rw [e, Complex.norm_exp, Complex.ofReal_re]

/-- Exact Gaussian Fourier identity for `‖gFourier σ A η ζ‖²` at scales `(R, r)`. -/
private lemma gauss_fourier_rect_identity {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    (A : Mat 3 2) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∫ η : E 3, ∫ ζ : E 2,
      ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) =
    (2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * r ^ (-(2 : ℝ)) *
      ∫ x : Z 3 2, ∫ x' : Z 3 2,
        Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
        Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2)) ∂(bad.σ A) ∂(bad.σ A) := by
  haveI : IsFiniteMeasure (bad.σ A) := ⟨lt_of_le_of_lt (bad.hmass A) ENNReal.ofReal_lt_top⟩
  set μ : Measure (Z 3 2) := bad.σ A
  -- Rewrite `‖gFourier‖²` as a double integral over `μ × μ`.
  have hnorm_sq : ∀ (η : E 3) (ζ : E 2),
      ((‖gFourier bad.σ A η ζ‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : Z 3 2 × Z 3 2,
        Complex.exp (((inner ℝ (p.2.1 - p.1.1) η : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((inner ℝ (PA A (p.2 - p.1)) ζ : ℝ) : ℂ) * Complex.I) ∂(μ.prod μ) := by
    intro η ζ
    have hconj : (starRingEnd ℂ) (gFourier bad.σ A η ζ) =
        ∫ x : Z 3 2, Complex.exp (-(((inner ℝ x.1 η + inner ℝ (PA A x) ζ : ℝ) : ℂ) * Complex.I)) ∂μ := by
      unfold gFourier
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have hmul : ((‖gFourier bad.σ A η ζ‖ ^ 2 : ℝ) : ℂ) =
        (starRingEnd ℂ) (gFourier bad.σ A η ζ) * gFourier bad.σ A η ζ := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, hconj]
    unfold gFourier
    rw [← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hPA_sub : PA A (p.2 - p.1) = PA A p.2 - PA A p.1 := by
      ext i; simp [PA, map_sub]; ring
    rw [hPA_sub, inner_sub_left, inner_sub_left]
    push_cast; ring
  -- Apply Fubini to the complex integral over `(η, ζ)` and `μ × μ`.
  let F : (E 3 × E 2) × (Z 3 2 × Z 3 2) → ℂ := fun q ↦
    Complex.exp (((inner ℝ (q.2.2.1 - q.2.1.1) q.1.1 : ℝ) : ℂ) * Complex.I) *
    ((Real.exp (-(R ^ 2 * ‖q.1.1‖ ^ 2) / 2) : ℝ) : ℂ) *
    (Complex.exp (((inner ℝ (PA A (q.2.2 - q.2.1)) q.1.2 : ℝ) : ℂ) * Complex.I) *
    ((Real.exp (-(r ^ 2 * ‖q.1.2‖ ^ 2) / 2) : ℝ) : ℂ))
  have hF_int : Integrable F (((volume : Measure (E 3)).prod (volume : Measure (E 2))).prod (μ.prod μ)) := by
    have hg3 := integrable_gauss_E (d := 3) (b := R ^ 2 / 2) (by positivity)
    have hg2 := integrable_gauss_E (d := 2) (b := r ^ 2 / 2) (by positivity)
    have hprod_g : Integrable (fun q : E 3 × E 2 ↦
        Real.exp (-(R ^ 2 / 2 * ‖q.1‖ ^ 2)) * Real.exp (-(r ^ 2 / 2 * ‖q.2‖ ^ 2)))
        ((volume : Measure (E 3)).prod (volume : Measure (E 2))) := hg3.mul_prod hg2
    have hdom := hprod_g.comp_fst (μ.prod μ)
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun q ↦ ?_)
    · dsimp [F]
      have hPA : Continuous fun p : Z 3 2 × Z 3 2 ↦ PA A (p.2 - p.1) := by
        unfold PA
        have hlin : Continuous fun p : Z 3 2 × Z 3 2 ↦ Matrix.toEuclideanLin A (p.2 - p.1).1 :=
          (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
            (continuous_fst.comp (continuous_snd.sub continuous_fst))
        exact (continuous_snd.comp (continuous_snd.sub continuous_fst)).sub hlin
      have hc1 : Continuous fun q : (E 3 × E 2) × (Z 3 2 × Z 3 2) ↦
          inner ℝ (q.2.2.1 - q.2.1.1) q.1.1 :=
        Continuous.inner ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
          (continuous_fst.comp (continuous_fst.comp continuous_snd)))
          (continuous_fst.comp continuous_fst)
      have hc2 : Continuous fun q : (E 3 × E 2) × (Z 3 2 × Z 3 2) ↦
          inner ℝ (PA A (q.2.2 - q.2.1)) q.1.2 :=
        Continuous.inner (hPA.comp continuous_snd) (continuous_snd.comp continuous_fst)
      have he1 : Continuous fun q : (E 3 × E 2) × (Z 3 2 × Z 3 2) ↦
          ((Real.exp (-(R ^ 2 * ‖q.1.1‖ ^ 2) / 2) : ℝ) : ℂ) := by fun_prop
      have he2 : Continuous fun q : (E 3 × E 2) × (Z 3 2 × Z 3 2) ↦
          ((Real.exp (-(r ^ 2 * ‖q.1.2‖ ^ 2) / 2) : ℝ) : ℂ) := by fun_prop
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc1).mul continuous_const)).mul he1).mul
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc2).mul continuous_const)).mul he2)
    · dsimp [F]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        one_mul, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact le_of_eq (by congr 1 <;> congr 1 <;> ring)
  -- Compare real parts of both sides of the complex Fubini identity.
  have hLHS : ((∫ η : E 3, ∫ ζ : E 2,
      ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) : ℝ) : ℂ) =
      ∫ q : E 3 × E 2, ∫ p : Z 3 2 × Z 3 2, F (q, p) ∂(μ.prod μ) := by
    have hreal_int : Integrable (fun q : E 3 × E 2 ↦
        ‖gFourier bad.σ A q.1 q.2‖ ^ 2 * Real.exp (-(R ^ 2 * ‖q.1‖ ^ 2) / 2) *
          Real.exp (-(r ^ 2 * ‖q.2‖ ^ 2) / 2))
        ((volume : Measure (E 3)).prod (volume : Measure (E 2))) := by
      have hg3 := integrable_gauss_E (d := 3) (b := R ^ 2 / 2) (by positivity)
      have hg2 := integrable_gauss_E (d := 2) (b := r ^ 2 / 2) (by positivity)
      refine ((hg3.mul_prod hg2).const_mul (bad.Cmass ^ 2)).mono' ?_ (ae_of_all _ fun q ↦ ?_)
      · have hmg : Measurable fun q : E 3 × E 2 ↦ gFourier bad.σ A q.1 q.2 :=
          (measurable_gFourier bad).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        exact (((hmg.norm.pow_const 2).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hg_le : ‖gFourier bad.σ A q.1 q.2‖ ^ 2 ≤ bad.Cmass ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_gFourier_le bad A q.1 q.2) 2
        have hEq1 : -(R ^ 2 * ‖q.1‖ ^ 2) / 2 = -(R ^ 2 / 2 * ‖q.1‖ ^ 2) := by ring
        have hEq2 : -(r ^ 2 * ‖q.2‖ ^ 2) / 2 = -(r ^ 2 / 2 * ‖q.2‖ ^ 2) := by ring
        rw [hEq1, hEq2, mul_assoc]
        exact mul_le_mul_of_nonneg_right hg_le (by positivity)
    rw [← integral_prod _ hreal_int, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hnorm_sq q.1 q.2, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp [F]; ring
  have hRHS : ∫ p : Z 3 2 × Z 3 2, (∫ q : E 3 × E 2, F (q, p)) ∂(μ.prod μ) =
      (((2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * r ^ (-(2 : ℝ)) *
        ∫ x : Z 3 2, ∫ x' : Z 3 2,
          Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
          Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2)) ∂μ ∂μ : ℝ) : ℂ) := by
    have hinner_q : ∀ p : Z 3 2 × Z 3 2,
        ∫ q : E 3 × E 2, F (q, p) =
        (((2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * r ^ (-(2 : ℝ)) *
          (Real.exp (-‖p.2.1 - p.1.1‖ ^ 2 / (2 * R ^ 2)) *
           Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2))) : ℝ) : ℂ) := by
      intro p
      have hprod := integral_prod_mul (μ := (volume : Measure (E 3))) (ν := (volume : Measure (E 2)))
        (fun η : E 3 ↦ Complex.exp (((inner ℝ (p.2.1 - p.1.1) η : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) : ℝ) : ℂ))
        (fun ζ : E 2 ↦ Complex.exp (((inner ℝ (PA A (p.2 - p.1)) ζ : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) : ℝ) : ℂ))
      have hFeq : (∫ q : E 3 × E 2, F (q, p)) =
          (∫ η : E 3, Complex.exp (((inner ℝ (p.2.1 - p.1.1) η : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) : ℝ) : ℂ)) *
          (∫ ζ : E 2, Complex.exp (((inner ℝ (PA A (p.2 - p.1)) ζ : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) : ℝ) : ℂ)) := hprod
      rw [hFeq, gauss_fourier_eval hR, gauss_fourier_eval hr, ← Complex.ofReal_mul]
      refine congrArg Complex.ofReal ?_
      have hpi_pow : (2 * Real.pi) ^ ((3 : ℝ) / 2) * (2 * Real.pi) ^ ((2 : ℝ) / 2) =
          (2 * Real.pi) ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h3, h2]
      calc ((2 * Real.pi) ^ ((3 : ℝ) / 2) * R ^ (-(3 : ℝ)) *
              Real.exp (-‖p.2.1 - p.1.1‖ ^ 2 / (2 * R ^ 2))) *
            ((2 * Real.pi) ^ ((2 : ℝ) / 2) * r ^ (-(2 : ℝ)) *
              Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2)))
          = ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (2 * Real.pi) ^ ((2 : ℝ) / 2)) *
              R ^ (-(3 : ℝ)) * r ^ (-(2 : ℝ)) *
              (Real.exp (-‖p.2.1 - p.1.1‖ ^ 2 / (2 * R ^ 2)) *
               Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2))) := by ring
        _ = _ := by rw [hpi_pow]
    simp_rw [hinner_q]
    rw [integral_complex_ofReal, integral_const_mul]
    congr 1; congr 1
    have hker_int : Integrable (fun p : Z 3 2 × Z 3 2 ↦
        Real.exp (-‖p.2.1 - p.1.1‖ ^ 2 / (2 * R ^ 2)) *
        Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2))) (μ.prod μ) := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · have hPA : Continuous fun p : Z 3 2 × Z 3 2 ↦ PA A (p.2 - p.1) := by
          unfold PA
          have hlin : Continuous fun p : Z 3 2 × Z 3 2 ↦ Matrix.toEuclideanLin A (p.2 - p.1).1 :=
            (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
              (continuous_fst.comp (continuous_snd.sub continuous_fst))
          exact (continuous_snd.comp (continuous_snd.sub continuous_fst)).sub hlin
        exact Continuous.aestronglyMeasurable
          ((Real.continuous_exp.comp (((continuous_fst.comp continuous_snd).sub
            (continuous_fst.comp continuous_fst)).norm.pow 2 |>.neg.div_const _)).mul
          (Real.continuous_exp.comp ((hPA.norm.pow 2).neg.div_const _)))
      · rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_one₀
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
          (Real.exp_nonneg _)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    exact integral_prod _ hker_int
  exact Complex.ofReal_injective (hLHS.trans ((integral_integral_swap hF_int).trans hRHS))

/-- **Fourier rectangle `L²` bound:**
`∫_{‖η‖ ≤ 2/R} ∫_{‖ζ‖ ≤ 2/r} ‖gFourier bad.σ A η ζ‖² dζ dη ≤ C * r^(ε - 1) * R⁻¹`
for all `A : Mat 3 2` and `0 < r ≤ R ≤ 1`. -/
theorem fourier_rect_bound {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat 3 2, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 →
      ∫⁻ η in Metric.closedBall (0 : E 3) (2 / R),
        ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / r),
          ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (C * r ^ (bad.ε - 1) * R⁻¹) := by
  obtain ⟨Cg, hCg, hgauss⟩ := gauss_rect_bound bad
  set C : ℝ := Real.exp 4 * (2 * Real.pi) ^ ((5 : ℝ) / 2) * Cg
  refine ⟨C, by positivity, fun A r R hr hrR hR1 ↦ ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  haveI : IsFiniteMeasure (bad.σ A) := ⟨lt_of_le_of_lt (bad.hmass A) ENNReal.ofReal_lt_top⟩
  have h1 : ∫⁻ η in Metric.closedBall (0 : E 3) (2 / R),
      ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / r),
        ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (Real.exp 4) *
        ∫⁻ η : E 3, ∫⁻ ζ : E 2,
          ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2 *
            Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
            Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) ∂volume ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_closedBall fun η hη ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_closedBall fun ζ hζ ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Metric.mem_closedBall, dist_zero_right] at hη hζ
    have hRη : R * ‖η‖ ≤ 2 := (le_div_iff₀' hR).mp hη
    have hrζ : r * ‖ζ‖ ≤ 2 := (le_div_iff₀' hr).mp hζ
    have hsq1 : R ^ 2 * ‖η‖ ^ 2 / 2 ≤ 2 := by
      have : (R * ‖η‖) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hRη 2
      nlinarith
    have hsq2 : r ^ 2 * ‖ζ‖ ^ 2 / 2 ≤ 2 := by
      have : (r * ‖ζ‖) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hrζ 2
      nlinarith
    have hexp_ge : (1 : ℝ) ≤ Real.exp 4 * (Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
      linarith
    calc ‖gFourier bad.σ A η ζ‖ ^ 2
        = ‖gFourier bad.σ A η ζ‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖gFourier bad.σ A η ζ‖ ^ 2 * (Real.exp 4 * (Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
            Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2))) :=
          mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _)
      _ = Real.exp 4 * (‖gFourier bad.σ A η ζ‖ ^ 2 *
            Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) := by ring
  -- Convert the RHS `lintegral` to Bochner `integral`, apply `gauss_fourier_rect_identity`, then convert back.
  have hinner_int : ∀ η : E 3, Integrable (fun ζ : E 2 ↦
      ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
    intro η
    have hg2 := integrable_gauss_E (d := 2) (b := r ^ 2 / 2) (by positivity)
    refine (hg2.const_mul (bad.Cmass ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2))).mono' ?_ (ae_of_all _ fun ζ ↦ ?_)
    · have hmg : Measurable fun ζ : E 2 ↦ gFourier bad.σ A η ζ :=
        (measurable_gFourier bad).comp ((measurable_const (a := (A, η))).prodMk measurable_id)
      exact (((hmg.norm.pow_const 2).mul measurable_const).mul (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hg_le : ‖gFourier bad.σ A η ζ‖ ^ 2 ≤ bad.Cmass ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_gFourier_le bad A η ζ) 2
      have hEq : -(r ^ 2 * ‖ζ‖ ^ 2) / 2 = -(r ^ 2 / 2 * ‖ζ‖ ^ 2) := by ring
      rw [hEq]
      have h1 : ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) ≤
          bad.Cmass ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right hg_le (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  have houter_int : Integrable (fun η : E 3 ↦ ∫ ζ : E 2,
      ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
    have hg3 := integrable_gauss_E (d := 3) (b := R ^ 2 / 2) (by positivity)
    have hg2 := integrable_gauss_E (d := 2) (b := r ^ 2 / 2) (by positivity)
    have hprod_int : Integrable (fun q : E 3 × E 2 ↦
        ‖gFourier bad.σ A q.1 q.2‖ ^ 2 * Real.exp (-(R ^ 2 * ‖q.1‖ ^ 2) / 2) *
          Real.exp (-(r ^ 2 * ‖q.2‖ ^ 2) / 2))
        ((volume : Measure (E 3)).prod (volume : Measure (E 2))) := by
      refine ((hg3.mul_prod hg2).const_mul (bad.Cmass ^ 2)).mono' ?_ (ae_of_all _ fun q ↦ ?_)
      · have hmg : Measurable fun q : E 3 × E 2 ↦ gFourier bad.σ A q.1 q.2 :=
          (measurable_gFourier bad).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        exact (((hmg.norm.pow_const 2).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hg_le : ‖gFourier bad.σ A q.1 q.2‖ ^ 2 ≤ bad.Cmass ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_gFourier_le bad A q.1 q.2) 2
        have hEq1 : -(R ^ 2 * ‖q.1‖ ^ 2) / 2 = -(R ^ 2 / 2 * ‖q.1‖ ^ 2) := by ring
        have hEq2 : -(r ^ 2 * ‖q.2‖ ^ 2) / 2 = -(r ^ 2 / 2 * ‖q.2‖ ^ 2) := by ring
        rw [hEq1, hEq2, mul_assoc]
        exact mul_le_mul_of_nonneg_right hg_le (by positivity)
    exact hprod_int.integral_prod_left
  have h2 : ∫⁻ η : E 3, ∫⁻ ζ : E 2,
      ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2 *
        Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) ∂volume ∂volume =
      ENNReal.ofReal (∫ η : E 3, ∫ ζ : E 2,
        ‖gFourier bad.σ A η ζ‖ ^ 2 *
        Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
    have hinner_eq : ∀ η : E 3,
        ∫⁻ ζ : E 2, ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2 *
          Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) =
        ENNReal.ofReal (∫ ζ : E 2, ‖gFourier bad.σ A η ζ‖ ^ 2 *
          Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) := fun η ↦
      (ofReal_integral_eq_lintegral_ofReal (hinner_int η) (ae_of_all _ fun _ ↦ by positivity)).symm
    simp_rw [hinner_eq]
    exact (ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_of_all _ fun η ↦ integral_nonneg fun _ ↦ by positivity)).symm
  have hker_eq : ENNReal.ofReal (∫ x : Z 3 2, ∫ x' : Z 3 2,
        Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
        Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2)) ∂(bad.σ A) ∂(bad.σ A)) =
      ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
        Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂(bad.σ A) ∂(bad.σ A) := by
    have hPA_c : ∀ x : Z 3 2, Continuous fun x' : Z 3 2 ↦ PA A (x' - x) := by
      intro x; unfold PA
      have hlin : Continuous fun x' : Z 3 2 ↦ Matrix.toEuclideanLin A (x' - x).1 :=
        (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
          (continuous_fst.comp (continuous_id.sub continuous_const))
      exact (continuous_snd.comp (continuous_id.sub continuous_const)).sub hlin
    have hinner_k : ∀ x : Z 3 2, Integrable (fun x' : Z 3 2 ↦
        Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
        Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) (bad.σ A) := by
      intro x
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun x' ↦ ?_)
      · exact Continuous.aestronglyMeasurable
          ((Real.continuous_exp.comp (((continuous_fst.sub continuous_const).norm.pow 2).neg.div_const _)).mul
           (Real.continuous_exp.comp (((hPA_c x).norm.pow 2).neg.div_const _)))
      · rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_one₀
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
          (Real.exp_nonneg _)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have houter_k : Integrable (fun x : Z 3 2 ↦ ∫ x' : Z 3 2,
        Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
        Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2)) ∂(bad.σ A)) (bad.σ A) := by
      have hPA_p : Continuous fun p : Z 3 2 × Z 3 2 ↦ PA A (p.2 - p.1) := by
        unfold PA
        have hlin : Continuous fun p : Z 3 2 × Z 3 2 ↦ Matrix.toEuclideanLin A (p.2 - p.1).1 :=
          (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
            (continuous_fst.comp (continuous_snd.sub continuous_fst))
        exact (continuous_snd.comp (continuous_snd.sub continuous_fst)).sub hlin
      have hp_int : Integrable (fun p : Z 3 2 × Z 3 2 ↦
          Real.exp (-‖p.2.1 - p.1.1‖ ^ 2 / (2 * R ^ 2)) *
          Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2))) ((bad.σ A).prod (bad.σ A)) := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
        · exact Continuous.aestronglyMeasurable
            ((Real.continuous_exp.comp ((((continuous_fst.comp continuous_snd).sub
              (continuous_fst.comp continuous_fst)).norm.pow 2).neg.div_const _)).mul
             (Real.continuous_exp.comp ((hPA_p.norm.pow 2).neg.div_const _)))
        · change ‖Real.exp (-‖p.2.1 - p.1.1‖ ^ 2 / (2 * R ^ 2)) *
              Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2))‖ ≤ 1
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_one₀
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
            (Real.exp_nonneg _)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      exact hp_int.integral_prod_left
    rw [ofReal_integral_eq_lintegral_ofReal houter_k
      (ae_of_all _ fun x ↦ integral_nonneg fun _ ↦ by positivity)]
    congr 1; ext x
    exact ofReal_integral_eq_lintegral_ofReal (hinner_k x) (ae_of_all _ fun _ ↦ by positivity)
  calc ∫⁻ η in Metric.closedBall (0 : E 3) (2 / R),
        ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / r),
          ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume ∂volume
      ≤ ENNReal.ofReal (Real.exp 4) *
          ENNReal.ofReal (∫ η : E 3, ∫ ζ : E 2,
            ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
              Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) := by rw [← h2]; exact h1
    _ = ENNReal.ofReal (Real.exp 4) *
          ENNReal.ofReal ((2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * r ^ (-(2 : ℝ)) *
            ∫ x : Z 3 2, ∫ x' : Z 3 2,
              Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
              Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2)) ∂(bad.σ A) ∂(bad.σ A)) := by
        rw [gauss_fourier_rect_identity bad A hr hR]
    _ = ENNReal.ofReal (Real.exp 4 * ((2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * r ^ (-(2 : ℝ)))) *
          ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
            ENNReal.ofReal (Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
            Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂(bad.σ A) ∂(bad.σ A) := by
        rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hker_eq]
    _ ≤ ENNReal.ofReal (Real.exp 4 * ((2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * r ^ (-(2 : ℝ)))) *
          ENNReal.ofReal (Cg * r ^ (1 + bad.ε) * R ^ 2) :=
        mul_le_mul_right (hgauss A r R hr hrR hR1) _
    _ = ENNReal.ofReal (C * r ^ (bad.ε - 1) * R⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hr_pow : r ^ (-(2 : ℝ)) * r ^ (1 + bad.ε) = r ^ (bad.ε - 1) := by
          rw [← Real.rpow_add hr]; congr 1; ring
        have hR_pow : R ^ (-(3 : ℝ)) * R ^ 2 = R⁻¹ := by
          rw [show R ^ 2 = R ^ (2 : ℝ) from (Real.rpow_two R).symm,
            ← Real.rpow_add hR, show -(3 : ℝ) + 2 = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
        calc Real.exp 4 * ((2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * r ^ (-(2 : ℝ))) *
              (Cg * r ^ (1 + bad.ε) * R ^ 2)
            = (Real.exp 4 * (2 * Real.pi) ^ ((5 : ℝ) / 2) * Cg) *
                (r ^ (-(2 : ℝ)) * r ^ (1 + bad.ε)) * (R ^ (-(3 : ℝ)) * R ^ 2) := by ring
          _ = C * r ^ (bad.ε - 1) * R⁻¹ := by rw [hr_pow, hR_pow]

/-- **Fourier projection-only `L²` bound (`R = 1` case):**
`∫_{‖ζ‖ ≤ 2/r} ‖gFourier bad.σ A η ζ‖² dζ ≤ C * r^(ε - 1)`
for all `A : Mat 3 2`, `η : E 3`, and `0 < r ≤ 1`. -/
theorem fourier_proj_bound {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat 3 2, ∀ η : E 3, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / r),
        ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (C * r ^ (bad.ε - 1)) := by
  obtain ⟨Cg, hCg, hgauss⟩ := gauss_proj_bound bad
  set C : ℝ := Real.exp 2 * (2 * Real.pi) * Cg
  refine ⟨C, by positivity, fun A η r hr hr1 ↦ ?_⟩
  haveI : IsFiniteMeasure (bad.σ A) := ⟨lt_of_le_of_lt (bad.hmass A) ENNReal.ofReal_lt_top⟩
  set μ : Measure (Z 3 2) := bad.σ A
  -- 2D Gaussian Fourier identity in `ζ` at fixed `η`.
  have h2d_le : ∫ ζ : E 2, ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) ≤
      (2 * Real.pi) * r ^ (-(2 : ℝ)) *
        ∫ x : Z 3 2, ∫ x' : Z 3 2, Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2)) ∂μ ∂μ := by
    let F : E 2 × (Z 3 2 × Z 3 2) → ℂ := fun q ↦
      Complex.exp (((inner ℝ (q.2.2.1 - q.2.1.1) η : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((inner ℝ (PA A (q.2.2 - q.2.1)) q.1 : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(r ^ 2 * ‖q.1‖ ^ 2) / 2) : ℝ) : ℂ))
    have hF_int : Integrable F ((volume : Measure (E 2)).prod (μ.prod μ)) := by
      have hg2 := integrable_gauss_E (d := 2) (b := r ^ 2 / 2) (by positivity)
      refine (hg2.comp_fst (μ.prod μ)).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun q ↦ ?_)
      · dsimp [F]
        have hPA : Continuous fun p : Z 3 2 × Z 3 2 ↦ PA A (p.2 - p.1) := by
          unfold PA
          have hlin : Continuous fun p : Z 3 2 × Z 3 2 ↦ Matrix.toEuclideanLin A (p.2 - p.1).1 :=
            (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
              (continuous_fst.comp (continuous_snd.sub continuous_fst))
          exact (continuous_snd.comp (continuous_snd.sub continuous_fst)).sub hlin
        have hc1 : Continuous fun q : E 2 × (Z 3 2 × Z 3 2) ↦ inner ℝ (q.2.2.1 - q.2.1.1) η :=
          Continuous.inner ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
            (continuous_fst.comp (continuous_fst.comp continuous_snd))) continuous_const
        have hc2 : Continuous fun q : E 2 × (Z 3 2 × Z 3 2) ↦ inner ℝ (PA A (q.2.2 - q.2.1)) q.1 :=
          Continuous.inner (hPA.comp continuous_snd) continuous_fst
        have he2 : Continuous fun q : E 2 × (Z 3 2 × Z 3 2) ↦
            ((Real.exp (-(r ^ 2 * ‖q.1‖ ^ 2) / 2) : ℝ) : ℂ) := by fun_prop
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc1).mul continuous_const)).mul
          ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc2).mul continuous_const)).mul he2)
      · dsimp [F]
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
          one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact le_of_eq (by congr 1; ring)
    have hnorm_sq : ∀ ζ : E 2,
        ((‖gFourier bad.σ A η ζ‖ ^ 2 : ℝ) : ℂ) * ((Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) : ℝ) : ℂ) =
        ∫ p : Z 3 2 × Z 3 2, F (ζ, p) ∂(μ.prod μ) := by
      intro ζ
      have hconj : (starRingEnd ℂ) (gFourier bad.σ A η ζ) =
          ∫ x : Z 3 2, Complex.exp (-(((inner ℝ x.1 η + inner ℝ (PA A x) ζ : ℝ) : ℂ) * Complex.I)) ∂μ := by
        unfold gFourier
        rw [← integral_conj]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      have hmul : ((‖gFourier bad.σ A η ζ‖ ^ 2 : ℝ) : ℂ) =
          (starRingEnd ℂ) (gFourier bad.σ A η ζ) * gFourier bad.σ A η ζ := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, hconj]
      unfold gFourier
      rw [← integral_prod_mul, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only [F]
      have hPA_sub : PA A (p.2 - p.1) = PA A p.2 - PA A p.1 := by
        ext i; simp [PA, map_sub]; ring
      rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; congr 1
      rw [hPA_sub, inner_sub_left, inner_sub_left]
      push_cast; ring
    have hLHS : ((∫ ζ : E 2, ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) : ℝ) : ℂ) =
        ∫ p : Z 3 2 × Z 3 2, (∫ ζ : E 2, F (ζ, p)) ∂(μ.prod μ) := by
      rw [← integral_complex_ofReal]
      have h1 : (∫ ζ : E 2, ((‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) : ℝ) : ℂ)) =
          ∫ ζ : E 2, ∫ p : Z 3 2 × Z 3 2, F (ζ, p) ∂(μ.prod μ) :=
        integral_congr_ae (ae_of_all _ fun ζ ↦ by dsimp only; rw [Complex.ofReal_mul]; exact hnorm_sq ζ)
      exact h1.trans (integral_integral_swap hF_int)
    have hinner_eval : ∀ p : Z 3 2 × Z 3 2,
        ∫ ζ : E 2, F (ζ, p) =
        Complex.exp (((inner ℝ (p.2.1 - p.1.1) η : ℝ) : ℂ) * Complex.I) *
          (((2 * Real.pi) * r ^ (-(2 : ℝ)) * Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2)) : ℝ) : ℂ) := by
      intro p
      dsimp [F]
      rw [integral_const_mul, gauss_fourier_eval hr]
      congr 1; congr 1
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have hEq_norm : ∫ ζ : E 2, ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) =
        ‖((∫ ζ : E 2, ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
    have hker_int : Integrable (fun p : Z 3 2 × Z 3 2 ↦
        Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2))) (μ.prod μ) := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · have hPA : Continuous fun p : Z 3 2 × Z 3 2 ↦ PA A (p.2 - p.1) := by
          unfold PA
          have hlin : Continuous fun p : Z 3 2 × Z 3 2 ↦ Matrix.toEuclideanLin A (p.2 - p.1).1 :=
            (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
              (continuous_fst.comp (continuous_snd.sub continuous_fst))
          exact (continuous_snd.comp (continuous_snd.sub continuous_fst)).sub hlin
        exact Continuous.aestronglyMeasurable
          (Real.continuous_exp.comp ((hPA.norm.pow 2).neg.div_const _))
      · change ‖Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2))‖ ≤ 1
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc ∫ ζ : E 2, ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)
        = ‖∫ p : Z 3 2 × Z 3 2, (∫ ζ : E 2, F (ζ, p)) ∂(μ.prod μ)‖ := by rw [hEq_norm, hLHS]
      _ ≤ ∫ p : Z 3 2 × Z 3 2, ‖∫ ζ : E 2, F (ζ, p)‖ ∂(μ.prod μ) := norm_integral_le_integral_norm _
      _ = ∫ p : Z 3 2 × Z 3 2,
            ((2 * Real.pi) * r ^ (-(2 : ℝ)) * Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2))) ∂(μ.prod μ) := by
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          dsimp only
          rw [hinner_eval p, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = (2 * Real.pi) * r ^ (-(2 : ℝ)) *
            ∫ x : Z 3 2, ∫ x' : Z 3 2, Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2)) ∂μ ∂μ := by
          rw [integral_const_mul, integral_prod _ hker_int]
  -- Bound the ball integral by `exp 2` times the Gaussian integral.
  have hball_le : ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / r),
      ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (Real.exp 2) *
        ∫⁻ ζ : E 2, ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2 *
          Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_closedBall fun ζ hζ ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    have hrζ : r * ‖ζ‖ ≤ 2 := (le_div_iff₀' hr).mp hζ
    have hsq : r ^ 2 * ‖ζ‖ ^ 2 / 2 ≤ 2 := by
      have : (r * ‖ζ‖) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hrζ 2
      nlinarith
    have hexp_ge : (1 : ℝ) ≤ Real.exp 2 * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
    calc ‖gFourier bad.σ A η ζ‖ ^ 2
        = ‖gFourier bad.σ A η ζ‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖gFourier bad.σ A η ζ‖ ^ 2 * (Real.exp 2 * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _)
      _ = Real.exp 2 * (‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) := by ring
  have hζ_int : Integrable (fun ζ : E 2 ↦
      ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
    have hg2 := integrable_gauss_E (d := 2) (b := r ^ 2 / 2) (by positivity)
    refine (hg2.const_mul (bad.Cmass ^ 2)).mono' ?_ (ae_of_all _ fun ζ ↦ ?_)
    · have hmg : Measurable fun ζ : E 2 ↦ gFourier bad.σ A η ζ :=
        (measurable_gFourier bad).comp ((measurable_const (a := (A, η))).prodMk measurable_id)
      exact ((hmg.norm.pow_const 2).mul (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hg_le : ‖gFourier bad.σ A η ζ‖ ^ 2 ≤ bad.Cmass ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_gFourier_le bad A η ζ) 2
      have hEq : -(r ^ 2 * ‖ζ‖ ^ 2) / 2 = -(r ^ 2 / 2 * ‖ζ‖ ^ 2) := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hg_le (Real.exp_nonneg _)
  have hker_eq : ENNReal.ofReal (∫ x : Z 3 2, ∫ x' : Z 3 2,
        Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2)) ∂μ ∂μ) =
      ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂μ ∂μ := by
    have hPA_c : ∀ x : Z 3 2, Continuous fun x' : Z 3 2 ↦ PA A (x' - x) := by
      intro x; unfold PA
      have hlin : Continuous fun x' : Z 3 2 ↦ Matrix.toEuclideanLin A (x' - x).1 :=
        (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
          (continuous_fst.comp (continuous_id.sub continuous_const))
      exact (continuous_snd.comp (continuous_id.sub continuous_const)).sub hlin
    have hinner_k : ∀ x : Z 3 2, Integrable (fun x' : Z 3 2 ↦
        Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) μ := fun x ↦
      (integrable_const (1 : ℝ)).mono'
        (Continuous.aestronglyMeasurable (Real.continuous_exp.comp (((hPA_c x).norm.pow 2).neg.div_const _)))
        (ae_of_all _ fun x' ↦ by
          change ‖Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))‖ ≤ 1
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hPA_p : Continuous fun p : Z 3 2 × Z 3 2 ↦ PA A (p.2 - p.1) := by
      unfold PA
      have hlin : Continuous fun p : Z 3 2 × Z 3 2 ↦ Matrix.toEuclideanLin A (p.2 - p.1).1 :=
        (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
          (continuous_fst.comp (continuous_snd.sub continuous_fst))
      exact (continuous_snd.comp (continuous_snd.sub continuous_fst)).sub hlin
    have houter_k : Integrable (fun x : Z 3 2 ↦ ∫ x' : Z 3 2,
        Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2)) ∂μ) μ :=
      ((integrable_const (1 : ℝ)).mono'
        (Continuous.aestronglyMeasurable (Real.continuous_exp.comp ((hPA_p.norm.pow 2).neg.div_const _)))
        (ae_of_all _ fun p ↦ by
          change ‖Real.exp (-‖PA A (p.2 - p.1)‖ ^ 2 / (2 * r ^ 2))‖ ≤ 1
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).integral_prod_left
    rw [ofReal_integral_eq_lintegral_ofReal houter_k
      (ae_of_all _ fun x ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    congr 1; ext x
    exact ofReal_integral_eq_lintegral_ofReal (hinner_k x) (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  calc ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / r),
        ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume
      ≤ ENNReal.ofReal (Real.exp 2) *
          ENNReal.ofReal (∫ ζ : E 2, ‖gFourier bad.σ A η ζ‖ ^ 2 *
            Real.exp (-(r ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hζ_int (ae_of_all _ fun _ ↦ by positivity)]
        exact hball_le
    _ ≤ ENNReal.ofReal (Real.exp 2) *
          ENNReal.ofReal ((2 * Real.pi) * r ^ (-(2 : ℝ)) *
            ∫ x : Z 3 2, ∫ x' : Z 3 2, Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2)) ∂μ ∂μ) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal h2d_le) _
    _ = ENNReal.ofReal (Real.exp 2 * ((2 * Real.pi) * r ^ (-(2 : ℝ)))) *
          ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
            ENNReal.ofReal (Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * r ^ 2))) ∂μ ∂μ := by
        rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hker_eq]
    _ ≤ ENNReal.ofReal (Real.exp 2 * ((2 * Real.pi) * r ^ (-(2 : ℝ)))) *
          ENNReal.ofReal (Cg * r ^ (1 + bad.ε)) :=
        mul_le_mul_right (hgauss A r hr hr1) _
    _ = ENNReal.ofReal (C * r ^ (bad.ε - 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hr_pow : r ^ (-(2 : ℝ)) * r ^ (1 + bad.ε) = r ^ (bad.ε - 1) := by
          rw [← Real.rpow_add hr]; congr 1; ring
        calc Real.exp 2 * ((2 * Real.pi) * r ^ (-(2 : ℝ))) * (Cg * r ^ (1 + bad.ε))
            = (Real.exp 2 * (2 * Real.pi) * Cg) * (r ^ (-(2 : ℝ)) * r ^ (1 + bad.ε)) := by ring
          _ = C * r ^ (bad.ε - 1) := by rw [hr_pow]

/-- **Fourier Frostman `L²` bound (`F_low` case):**
`∫_{‖η‖ ≤ 2/R} ∫_{‖ζ‖ ≤ 2/R} ‖gFourier bad.σ A η ζ‖² dζ dη ≤ C * R^(s - 5)`
for all `A : Mat 3 2` and `0 < R ≤ 1` (assuming `0 ≤ s < 4`). -/
theorem fourier_frost_bound {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s < 4) {K : Set (Z 3 2)}
    (bad : RectBadFamily s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat 3 2, ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∫⁻ η in Metric.closedBall (0 : E 3) (2 / R),
        ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / R),
          ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (C * R ^ (s - 5)) := by
  obtain ⟨Cg, hCg, hgauss⟩ := gauss_frost_bound hs0 hs4 bad
  set C : ℝ := Real.exp 4 * (2 * Real.pi) ^ ((5 : ℝ) / 2) * Cg
  refine ⟨C, by positivity, fun A R hR hR1 ↦ ?_⟩
  haveI : IsFiniteMeasure (bad.σ A) := ⟨lt_of_le_of_lt (bad.hmass A) ENNReal.ofReal_lt_top⟩
  have h1 : ∫⁻ η in Metric.closedBall (0 : E 3) (2 / R),
      ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / R),
        ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume ∂volume ≤
      ENNReal.ofReal (Real.exp 4) *
        ∫⁻ η : E 3, ∫⁻ ζ : E 2,
          ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2 *
            Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
            Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2)) ∂volume ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_closedBall fun η hη ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_closedBall fun ζ hζ ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Metric.mem_closedBall, dist_zero_right] at hη hζ
    have hRη : R * ‖η‖ ≤ 2 := (le_div_iff₀' hR).mp hη
    have hRζ : R * ‖ζ‖ ≤ 2 := (le_div_iff₀' hR).mp hζ
    have hsq1 : R ^ 2 * ‖η‖ ^ 2 / 2 ≤ 2 := by
      have : (R * ‖η‖) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hRη 2
      nlinarith
    have hsq2 : R ^ 2 * ‖ζ‖ ^ 2 / 2 ≤ 2 := by
      have : (R * ‖ζ‖) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hRζ 2
      nlinarith
    have hexp_ge : (1 : ℝ) ≤ Real.exp 4 * (Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
      linarith
    calc ‖gFourier bad.σ A η ζ‖ ^ 2
        = ‖gFourier bad.σ A η ζ‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖gFourier bad.σ A η ζ‖ ^ 2 * (Real.exp 4 * (Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
            Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2))) :=
          mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _)
      _ = Real.exp 4 * (‖gFourier bad.σ A η ζ‖ ^ 2 *
            Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) * Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2)) := by ring
  have hinner_int : ∀ η : E 3, Integrable (fun ζ : E 2 ↦
      ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
    intro η
    have hg2 := integrable_gauss_E (d := 2) (b := R ^ 2 / 2) (by positivity)
    refine (hg2.const_mul (bad.Cmass ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2))).mono' ?_ (ae_of_all _ fun ζ ↦ ?_)
    · have hmg : Measurable fun ζ : E 2 ↦ gFourier bad.σ A η ζ :=
        (measurable_gFourier bad).comp ((measurable_const (a := (A, η))).prodMk measurable_id)
      exact (((hmg.norm.pow_const 2).mul measurable_const).mul (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hg_le : ‖gFourier bad.σ A η ζ‖ ^ 2 ≤ bad.Cmass ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_gFourier_le bad A η ζ) 2
      have hEq : -(R ^ 2 * ‖ζ‖ ^ 2) / 2 = -(R ^ 2 / 2 * ‖ζ‖ ^ 2) := by ring
      rw [hEq]
      have h1 : ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) ≤
          bad.Cmass ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right hg_le (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  have houter_int : Integrable (fun η : E 3 ↦ ∫ ζ : E 2,
      ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
    have hg3 := integrable_gauss_E (d := 3) (b := R ^ 2 / 2) (by positivity)
    have hg2 := integrable_gauss_E (d := 2) (b := R ^ 2 / 2) (by positivity)
    have hprod_int : Integrable (fun q : E 3 × E 2 ↦
        ‖gFourier bad.σ A q.1 q.2‖ ^ 2 * Real.exp (-(R ^ 2 * ‖q.1‖ ^ 2) / 2) *
          Real.exp (-(R ^ 2 * ‖q.2‖ ^ 2) / 2))
        ((volume : Measure (E 3)).prod (volume : Measure (E 2))) := by
      refine ((hg3.mul_prod hg2).const_mul (bad.Cmass ^ 2)).mono' ?_ (ae_of_all _ fun q ↦ ?_)
      · have hmg : Measurable fun q : E 3 × E 2 ↦ gFourier bad.σ A q.1 q.2 :=
          (measurable_gFourier bad).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        exact (((hmg.norm.pow_const 2).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hg_le : ‖gFourier bad.σ A q.1 q.2‖ ^ 2 ≤ bad.Cmass ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_gFourier_le bad A q.1 q.2) 2
        have hEq1 : -(R ^ 2 * ‖q.1‖ ^ 2) / 2 = -(R ^ 2 / 2 * ‖q.1‖ ^ 2) := by ring
        have hEq2 : -(R ^ 2 * ‖q.2‖ ^ 2) / 2 = -(R ^ 2 / 2 * ‖q.2‖ ^ 2) := by ring
        rw [hEq1, hEq2, mul_assoc]
        exact mul_le_mul_of_nonneg_right hg_le (by positivity)
    exact hprod_int.integral_prod_left
  have h2 : ∫⁻ η : E 3, ∫⁻ ζ : E 2,
      ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2 *
        Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2)) ∂volume ∂volume =
      ENNReal.ofReal (∫ η : E 3, ∫ ζ : E 2,
        ‖gFourier bad.σ A η ζ‖ ^ 2 *
        Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
        Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2)) := by
    have hinner_eq : ∀ η : E 3,
        ∫⁻ ζ : E 2, ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2 *
          Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) * Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2)) =
        ENNReal.ofReal (∫ ζ : E 2, ‖gFourier bad.σ A η ζ‖ ^ 2 *
          Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) * Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2)) := fun η ↦
      (ofReal_integral_eq_lintegral_ofReal (hinner_int η) (ae_of_all _ fun _ ↦ by positivity)).symm
    simp_rw [hinner_eq]
    exact (ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_of_all _ fun η ↦ integral_nonneg fun _ ↦ by positivity)).symm
  have hker_eq : ENNReal.ofReal (∫ x : Z 3 2, ∫ x' : Z 3 2,
        Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
        Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * R ^ 2)) ∂(bad.σ A) ∂(bad.σ A)) =
      ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
        ENNReal.ofReal (Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2)))
          ∂(bad.σ A) ∂(bad.σ A) := by
    have hcomb : ∀ x x' : Z 3 2,
        Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
        Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * R ^ 2)) =
        Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2)) := by
      intro x x'; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hcomb]
    have hPA_c : ∀ x : Z 3 2, Continuous fun x' : Z 3 2 ↦ PA A (x' - x) := by
      intro x; unfold PA
      have hlin : Continuous fun x' : Z 3 2 ↦ Matrix.toEuclideanLin A (x' - x).1 :=
        (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
          (continuous_fst.comp (continuous_id.sub continuous_const))
      exact (continuous_snd.comp (continuous_id.sub continuous_const)).sub hlin
    have hinner_k : ∀ x : Z 3 2, Integrable (fun x' : Z 3 2 ↦
        Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2))) (bad.σ A) := fun x ↦
      (integrable_const (1 : ℝ)).mono'
        (Continuous.aestronglyMeasurable
          (Real.continuous_exp.comp (((((continuous_fst.sub continuous_const).norm.pow 2).add
            ((hPA_c x).norm.pow 2)).neg).div_const _)))
        (ae_of_all _ fun x' ↦ by
          change ‖Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2))‖ ≤ 1
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)))
    have hPA_p : Continuous fun p : Z 3 2 × Z 3 2 ↦ PA A (p.2 - p.1) := by
      unfold PA
      have hlin : Continuous fun p : Z 3 2 × Z 3 2 ↦ Matrix.toEuclideanLin A (p.2 - p.1).1 :=
        (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
          (continuous_fst.comp (continuous_snd.sub continuous_fst))
      exact (continuous_snd.comp (continuous_snd.sub continuous_fst)).sub hlin
    have houter_k : Integrable (fun x : Z 3 2 ↦ ∫ x' : Z 3 2,
        Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2)) ∂(bad.σ A)) (bad.σ A) :=
      ((integrable_const (1 : ℝ)).mono'
        (Continuous.aestronglyMeasurable
          (Real.continuous_exp.comp ((((((continuous_fst.comp continuous_snd).sub
            (continuous_fst.comp continuous_fst)).norm.pow 2).add
            (hPA_p.norm.pow 2)).neg).div_const _)))
        (ae_of_all _ fun p ↦ by
          change ‖Real.exp (-(‖p.2.1 - p.1.1‖ ^ 2 + ‖PA A (p.2 - p.1)‖ ^ 2) / (2 * R ^ 2))‖ ≤ 1
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)))).integral_prod_left
    rw [ofReal_integral_eq_lintegral_ofReal houter_k
      (ae_of_all _ fun x ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    congr 1; ext x
    exact ofReal_integral_eq_lintegral_ofReal (hinner_k x) (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  calc ∫⁻ η in Metric.closedBall (0 : E 3) (2 / R),
        ∫⁻ ζ in Metric.closedBall (0 : E 2) (2 / R),
          ENNReal.ofReal (‖gFourier bad.σ A η ζ‖ ^ 2) ∂volume ∂volume
      ≤ ENNReal.ofReal (Real.exp 4) *
          ENNReal.ofReal (∫ η : E 3, ∫ ζ : E 2,
            ‖gFourier bad.σ A η ζ‖ ^ 2 * Real.exp (-(R ^ 2 * ‖η‖ ^ 2) / 2) *
              Real.exp (-(R ^ 2 * ‖ζ‖ ^ 2) / 2)) := by rw [← h2]; exact h1
    _ = ENNReal.ofReal (Real.exp 4) *
          ENNReal.ofReal ((2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * R ^ (-(2 : ℝ)) *
            ∫ x : Z 3 2, ∫ x' : Z 3 2,
              Real.exp (-‖x'.1 - x.1‖ ^ 2 / (2 * R ^ 2)) *
              Real.exp (-‖PA A (x' - x)‖ ^ 2 / (2 * R ^ 2)) ∂(bad.σ A) ∂(bad.σ A)) := by
        rw [gauss_fourier_rect_identity bad A hR hR]
    _ = ENNReal.ofReal (Real.exp 4 * ((2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * R ^ (-(2 : ℝ)))) *
          ∫⁻ x : Z 3 2, ∫⁻ x' : Z 3 2,
            ENNReal.ofReal (Real.exp (-(‖x'.1 - x.1‖ ^ 2 + ‖PA A (x' - x)‖ ^ 2) / (2 * R ^ 2)))
              ∂(bad.σ A) ∂(bad.σ A) := by
        rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hker_eq]
    _ ≤ ENNReal.ofReal (Real.exp 4 * ((2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * R ^ (-(2 : ℝ)))) *
          ENNReal.ofReal (Cg * R ^ s) :=
        mul_le_mul_right (hgauss A R hR hR1) _
    _ = ENNReal.ofReal (C * R ^ (s - 5)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hR_pow : R ^ (-(3 : ℝ)) * R ^ (-(2 : ℝ)) * R ^ s = R ^ (s - 5) := by
          rw [← Real.rpow_add hR, ← Real.rpow_add hR]; congr 1; ring
        calc Real.exp 4 * ((2 * Real.pi) ^ ((5 : ℝ) / 2) * R ^ (-(3 : ℝ)) * R ^ (-(2 : ℝ))) *
              (Cg * R ^ s)
            = (Real.exp 4 * (2 * Real.pi) ^ ((5 : ℝ) / 2) * Cg) *
                (R ^ (-(3 : ℝ)) * R ^ (-(2 : ℝ)) * R ^ s) := by ring
          _ = C * R ^ (s - 5) := by rw [hR_pow]

end SingletonRect.RectHelpers
