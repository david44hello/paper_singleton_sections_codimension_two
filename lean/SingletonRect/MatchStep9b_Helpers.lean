-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep9a_VanishPairing

/-!
# Proposition 2.1 Step 9b Helpers: Child Comparison, Measurability, and Master Shear Decomposition

Modular building blocks for `SingletonRect.MatchStep9b_Prop21Final`:
1. Elementary Cauchy–Schwarz, exponential difference, dyadic partition, and geometric sum helpers.
2. `child_comparison_bad_le` (2D child-comparison lemma).
3. Joint measurability helpers for `supFiberL1`, `charFun`, `liftC`, `Δ_mult`.
4. `master_shearM_decomposition` and `pos_gE_and_shearM_reduction_9b`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical

namespace SingletonRect.MatchHelpers

open KPlane

/-- Cauchy–Schwarz for `lintegral` of nonnegative real functions. -/
lemma lintegral_mul_le_sqrt_mul_sqrt_9b {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hIf : ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ ≤ ENNReal.ofReal A)
    (hIg : ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ ≤ ENNReal.ofReal (Real.sqrt (A * B)) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp
    (ENNReal.measurable_ofReal.comp hf).aemeasurable
    (ENNReal.measurable_ofReal.comp hg).aemeasurable
  have hsq : ∀ (u : α → ℝ), (∀ x, 0 ≤ u x) →
      (fun x ↦ (ENNReal.ofReal ∘ u) x ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal ((u x) ^ 2) := fun u hu ↦ by
    ext x
    simp only [Function.comp_apply]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq,
      ← ENNReal.ofReal_mul (hu x), sq]
  have hprod : (fun x ↦ ENNReal.ofReal (f x * g x)) = fun x ↦ (ENNReal.ofReal ∘ f * ENNReal.ofReal ∘ g) x := by
    ext x; simp only [Pi.mul_apply, Function.comp_apply]; exact ENNReal.ofReal_mul (hf0 x)
  rw [hprod]
  refine hcs.trans ?_
  rw [show (fun a ↦ (ENNReal.ofReal ∘ f) a ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal ((f x) ^ 2) from hsq f hf0,
      show (fun a ↦ (ENNReal.ofReal ∘ g) a ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal ((g x) ^ 2) from hsq g hg0]
  have h1 : (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ) ^ ((1 : ℝ) / 2) ≤ (ENNReal.ofReal A) ^ ((1 : ℝ) / 2) :=
    ENNReal.rpow_le_rpow hIf (by norm_num)
  have h2 : (∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ) ^ ((1 : ℝ) / 2) ≤ (ENNReal.ofReal B) ^ ((1 : ℝ) / 2) :=
    ENNReal.rpow_le_rpow hIg (by norm_num)
  refine (mul_le_mul' h1 h2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg hA (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg hB (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _),
    ← Real.mul_rpow hA hB, Real.sqrt_eq_rpow]

/-- Elementary bound `|exp(-a) - exp(-b)| ≤ min 1 (max a b)` for `0 ≤ a, b`. -/
lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ min 1 (max a b) := by
  have hea0 : 0 ≤ Real.exp (-a) := Real.exp_nonneg _
  have heb0 : 0 ≤ Real.exp (-b) := Real.exp_nonneg _
  have hea1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heb1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hea_lb : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have heb_lb : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
  refine le_min ?_ ?_
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor
    · linarith [le_max_left a b]
    · linarith [le_max_right a b]

/-- Joint measurability of `(M, c) ↦ supFiberL1 c (hBand (ν_h M) t)` for jointly measurable bounded
compactly supported `h : Mat k' 3 → E 3 → ℝ`. -/
lemma measurable_supFiberL1_hBand {k' : ℕ} {h : Mat k' 3 → E 3 → ℝ}
    (hh_m : Measurable (Function.uncurry h)) {R₀ M_tr t : ℝ} (hR₀ : 1 ≤ R₀) (hM_tr : 0 < M_tr)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hh0 : ∀ M x, 0 ≤ h M x) (hhM : ∀ M x, h M x ≤ M_tr)
    (hh_supp : ∀ M x, x ∉ Metric.closedBall (0 : E 3) R₀ → h M x = 0) :
    Measurable fun p : Mat k' 3 × E 2 ↦
      supFiberL1 p.2 (hBand (volume.withDensity (fun w ↦ ENNReal.ofReal (h p.1 w))) t) := by
  let ν_h : Mat k' 3 → Measure (E 3) := fun M ↦ volume.withDensity (fun w ↦ ENNReal.ofReal (h M w))
  change Measurable fun p : Mat k' 3 × E 2 ↦ supFiberL1 p.2 (hBand (ν_h p.1) t)
  have hgMoll_m : ∀ (s : ℝ), 0 < s → Measurable fun q : Mat k' 3 × E 3 ↦ gMoll (ν_h q.1) s q.2 := by
    intro s hs
    have hEq : (fun q : Mat k' 3 × E 3 ↦ gMoll (ν_h q.1) s q.2) =
        fun q ↦ (2 * Real.pi * s ^ 2) ^ (-(3 : ℝ) / 2) *
          ∫ w : E 3, h q.1 w * Real.exp (-‖q.2 - w‖ ^ 2 / (2 * s ^ 2)) ∂volume := by
      ext ⟨M, x⟩; unfold gMoll; congr 1
      have hmM : Measurable fun w : E 3 ↦ ENNReal.ofReal (h M w) :=
        ENNReal.measurable_ofReal.comp (hh_m.comp (measurable_const.prodMk measurable_id))
      rw [integral_withDensity_eq_integral_toReal_smul hmM (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (hh0 M w), smul_eq_mul]
    rw [hEq]
    refine measurable_const.mul (StronglyMeasurable.integral_prod_right ?_).measurable
    have hm_ker : Measurable fun q : (Mat k' 3 × E 3) × E 3 ↦
        h q.1.1 q.2 * Real.exp (-‖q.1.2 - q.2‖ ^ 2 / (2 * s ^ 2)) :=
      (hh_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (Real.continuous_exp.measurable.comp
          ((((measurable_snd.comp measurable_fst).sub measurable_snd).norm.pow_const 2).neg.div_const _))
    exact hm_ker.stronglyMeasurable
  have hhBand_m : Measurable fun q : Mat k' 3 × E 3 ↦ hBand (ν_h q.1) t q.2 :=
    (hgMoll_m (t / 2) (by positivity)).sub (hgMoll_m t ht0)
  have hline_m : ∀ y : E 2, Measurable fun p : Mat k' 3 × E 2 ↦
      ENNReal.ofReal (∫ u : ℝ, |hBand (ν_h p.1) t
        (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + p.2 i * u)))| ∂volume) := by
    intro y
    refine ENNReal.measurable_ofReal.comp (StronglyMeasurable.integral_prod_right ?_).measurable
    have hmap_m : Measurable fun q : (Mat k' 3 × E 2) × ℝ ↦
        (q.1.1, (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) q.2
          (fun i : Fin 2 ↦ y i + q.1.2 i * q.2)) : E 3)) := by
      refine (measurable_fst.comp measurable_fst).prodMk
        ((PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i : Fin 3 ↦ ?_))
      refine Fin.cases measurable_snd (fun a ↦ ?_) i
      exact measurable_const.add (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) a).measurable.comp
        (measurable_snd.comp measurable_fst)).mul measurable_snd)
    exact (hhBand_m.comp hmap_m).abs.stronglyMeasurable
  have hcont_y : ∀ (M : Mat k' 3) (c : E 2), Continuous fun y : E 2 ↦
      ENNReal.ofReal (∫ u : ℝ, |hBand (ν_h M) t
        (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u)))| ∂volume) := by
    intro M c
    have hhM_m : Measurable (h M) := hh_m.comp (measurable_const.prodMk measurable_id)
    have hhM_int : Integrable (h M) volume := by
      have hdom : Integrable ((Metric.closedBall (0 : E 3) R₀).indicator fun _ : E 3 ↦ M_tr) volume :=
        (integrableOn_const (s := Metric.closedBall (0 : E 3) R₀) (C := M_tr)
          (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
      refine hdom.mono' hhM_m.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hh0 M x)]
      by_cases hx : x ∈ Metric.closedBall (0 : E 3) R₀
      · rw [indicator_of_mem hx]; exact hhM M x
      · rw [indicator_of_notMem hx, hh_supp M x hx]
    have hfinM : IsFiniteMeasure (ν_h M) := ⟨by
      dsimp [ν_h]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hhM_int (ae_of_all _ (hh0 M))]
      exact ENNReal.ofReal_lt_top⟩
    have hc_hB : Continuous (hBand (ν_h M) t) :=
      (continuous_gMoll (ν_h M) (by positivity)).sub (continuous_gMoll (ν_h M) ht0)
    set C_tail : ℝ := 256 * volume.real (Metric.closedBall (0 : E 3) R₀) * M_tr * t + M_tr * Real.exp ((2 * R₀) ^ 2 / 16)
    refine ENNReal.continuous_ofReal.comp (continuous_of_dominated
      (bound := fun u : ℝ ↦ C_tail * Real.exp (-(1 / 16 : ℝ) * u ^ 2)) ?_ ?_
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 16)).const_mul C_tail) ?_)
    · intro y
      have hc : Continuous fun u : ℝ ↦
          (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u)) : E 3) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          Fin.cases continuous_id (fun a ↦ continuous_const.add (continuous_const.mul continuous_id)) i)
      exact (hc_hB.comp hc).abs.aestronglyMeasurable
    · intro y; refine ae_of_all _ fun u ↦ ?_
      set x : E 3 := WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u))
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hu_sq : u ^ 2 ≤ ‖x‖ ^ 2 := by
        have h0 : |u| ≤ ‖x‖ := by simpa [x, Real.norm_eq_abs] using PiLp.norm_apply_le x 0
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) h0 2
      have hexp_u : Real.exp (-‖x‖ ^ 2 / 16) ≤ Real.exp (-(1 / 16 : ℝ) * u ^ 2) := by
        apply Real.exp_le_exp.mpr; linarith
      by_cases hx : 2 * R₀ ≤ ‖x‖
      · have ht_le := abs_hBand_tail_le hhM_m hR₀ hM_tr.le ht0 ht1 (hh0 M) (hhM M) (hh_supp M) hx
        have hC1 : 256 * volume.real (Metric.closedBall (0 : E 3) R₀) * M_tr * t ≤ C_tail := by
          dsimp [C_tail]; linarith [show (0 : ℝ) ≤ M_tr * Real.exp ((2 * R₀) ^ 2 / 16) by positivity]
        calc |hBand (ν_h M) t x| ≤ 256 * volume.real (Metric.closedBall (0 : E 3) R₀) * M_tr * t *
              Real.exp (-‖x‖ ^ 2 / 16) := ht_le
          _ ≤ C_tail * Real.exp (-(1 / 16 : ℝ) * u ^ 2) :=
              mul_le_mul hC1 hexp_u (Real.exp_nonneg _) (by positivity)
      · push Not at hx
        have hle := abs_hBand_le hhM_m hM_tr.le ht0 (hh0 M) (hhM M) hhM_int x
        have hexp1 : 1 ≤ Real.exp ((2 * R₀) ^ 2 / 16) * Real.exp (-‖x‖ ^ 2 / 16) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have hsq : ‖x‖ ^ 2 ≤ (2 * R₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx.le 2
          linarith
        have hC2 : M_tr * Real.exp ((2 * R₀) ^ 2 / 16) ≤ C_tail := by
          dsimp [C_tail]; linarith [show (0 : ℝ) ≤ 256 * volume.real (Metric.closedBall (0 : E 3) R₀) * M_tr * t by positivity]
        calc |hBand (ν_h M) t x| ≤ M_tr := hle
          _ ≤ (M_tr * Real.exp ((2 * R₀) ^ 2 / 16)) * Real.exp (-‖x‖ ^ 2 / 16) := by
              have := le_mul_of_one_le_right hM_tr.le hexp1; linarith
          _ ≤ C_tail * Real.exp (-(1 / 16 : ℝ) * u ^ 2) :=
              mul_le_mul hC2 hexp_u (Real.exp_nonneg _) (by positivity)
    · refine ae_of_all _ fun u ↦ ?_
      have hc : Continuous fun y : E 2 ↦
          (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u)) : E 3) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          Fin.cases continuous_const (fun a ↦ (PiLp.continuous_apply 2 _ a).add continuous_const) i)
      exact (hc_hB.comp hc).abs
  have hEq_sup : (fun p : Mat k' 3 × E 2 ↦ supFiberL1 p.2 (hBand (ν_h p.1) t)) =
      fun p ↦ ⨆ k : ℕ, ENNReal.ofReal (∫ u : ℝ, |hBand (ν_h p.1) t
        (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u
          (fun i : Fin 2 ↦ (TopologicalSpace.denseSeq (E 2) k) i + p.2 i * u)))| ∂volume) := by
    ext ⟨M, c⟩
    let F : E 2 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (∫ u : ℝ, |hBand (ν_h M) t
      (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u)))| ∂volume)
    refine le_antisymm ?_ (iSup_le fun k ↦ le_iSup F (TopologicalSpace.denseSeq (E 2) k))
    refine iSup_le fun y ↦ ?_
    have hdense := TopologicalSpace.denseRange_denseSeq (E 2)
    have hcl : y ∈ closure (range (TopologicalSpace.denseSeq (E 2))) := hdense y
    have hle_cl : F y ∈ closure (F '' range (TopologicalSpace.denseSeq (E 2))) :=
      image_closure_subset_closure_image (hcont_y M c) (mem_image_of_mem F hcl)
    refine IsClosed.closure_subset_iff isClosed_Iic |>.mpr ?_ hle_cl
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact le_iSup (fun k ↦ F (TopologicalSpace.denseSeq (E 2) k)) k
  rw [hEq_sup]
  exact Measurable.iSup fun k ↦ hline_m (TopologicalSpace.denseSeq (E 2) k)

/-- **2D Child-Comparison Lemma (`child_comparison_bad_le`):**
For any finite measure `ν` on `E 2`, scales `k ≤ i`, and `θ > 0`, the set of points whose `2⁻ⁱ`-cell
has `ν`-measure less than `θ * 2^{-2(i-k)}` times its `2⁻ᵏ`-parent has `ν`-measure at most `θ * ν(univ)`. -/
lemma child_comparison_bad_le (ν : Measure (E 2)) [IsFiniteMeasure ν] {k i : ℕ} (hki : k ≤ i)
    {θ : ℝ} (hθ : 0 < θ) :
    ν {y : E 2 | ν (outputCube i (outputCell i y)) <
        ENNReal.ofReal (θ * ((2 : ℝ) ^ (i - k))⁻¹ ^ 2) * ν (outputCube k (outputCell k y))} ≤
      ENNReal.ofReal θ * ν univ := by
  set d : ℕ := i - k
  have hi_eq : i = k + d := (Nat.add_sub_of_le hki).symm
  let Bad : Set (E 2) := {y : E 2 | ν (outputCube i (outputCell i y)) <
    ENNReal.ofReal (θ * ((2 : ℝ) ^ d)⁻¹ ^ 2) * ν (outputCube k (outputCell k y))}
  have hunion : (⋃ q : Fin 2 → ℤ, outputCube k q) = univ := by ext y; simp [outputCube]
  have hdisj : Pairwise (Function.onFun Disjoint fun q : Fin 2 → ℤ ↦ outputCube k q) := by
    intro q₁ q₂ hne; rw [Function.onFun, Set.disjoint_left]
    intro y h1 h2; exact hne (h1.symm.trans h2)
  have hsub : Bad ⊆ ⋃ q : Fin 2 → ℤ, (Bad ∩ outputCube k q) := by
    intro y hy; exact mem_iUnion.mpr ⟨outputCell k y, hy, rfl⟩
  have hslice : ∀ q : Fin 2 → ℤ,
      ν (Bad ∩ outputCube k q) ≤ ENNReal.ofReal θ * ν (outputCube k q) := by
    intro q
    let ch : Finset (Fin 2 → ℤ) :=
      Fintype.piFinset fun a : Fin 2 ↦ Finset.Ico ((2 : ℤ) ^ d * q a) ((2 : ℤ) ^ d * (q a + 1))
    let badCh : Finset (Fin 2 → ℤ) :=
      ch.filter fun r ↦ ν (outputCube i r) < ENNReal.ofReal (θ * ((2 : ℝ) ^ d)⁻¹ ^ 2) * ν (outputCube k q)
    have hsub_q : Bad ∩ outputCube k q ⊆ ⋃ r ∈ badCh, outputCube i r := by
      intro y ⟨hyBad, hyq⟩
      refine mem_biUnion (x := outputCell i y) ?_ (show y ∈ outputCube i (outputCell i y) from rfl)
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]; intro a; rw [Finset.mem_Ico]
        have hqa : ⌊(2 : ℝ) ^ k * y a⌋ = q a := congrFun hyq a
        have hlo : (q a : ℝ) ≤ (2 : ℝ) ^ k * y a := hqa ▸ Int.floor_le _
        have hhi : (2 : ℝ) ^ k * y a < (q a : ℝ) + 1 := hqa ▸ Int.lt_floor_add_one _
        have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        have hpow_i : (2 : ℝ) ^ i * y a = (2 : ℝ) ^ d * ((2 : ℝ) ^ k * y a) := by
          rw [hi_eq, pow_add]; ring
        have hlo' : (((2 : ℤ) ^ d * q a : ℤ) : ℝ) ≤ (2 : ℝ) ^ i * y a := by
          rw [hpow_i]; push_cast; exact mul_le_mul_of_nonneg_left hlo h2d_pos.le
        have hhi' : (2 : ℝ) ^ i * y a < (((2 : ℤ) ^ d * (q a + 1) : ℤ) : ℝ) := by
          rw [hpow_i]; push_cast; exact mul_lt_mul_of_pos_left hhi h2d_pos
        exact ⟨Int.le_floor.mpr hlo', Int.floor_lt.mpr hhi'⟩
      · have hq_eq : outputCell k y = q := hyq
        simpa [Bad, hq_eq] using hyBad
    have hcard : (ch.card : ℝ) = ((2 : ℝ) ^ d) ^ 2 := by
      dsimp [ch]
      rw [Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Ico, Int.card_Ico]
      have hlen : ∀ m : ℤ, ((2 : ℤ) ^ d * (m + 1) - (2 : ℤ) ^ d * m).toNat = 2 ^ d := fun m ↦ by
        have h1 : (2 : ℤ) ^ d * (m + 1) - (2 : ℤ) ^ d * m = ((2 ^ d : ℕ) : ℤ) := by push_cast; ring
        rw [h1, Int.toNat_natCast]
      rw [hlen, hlen]; push_cast; ring
    calc ν (Bad ∩ outputCube k q)
        ≤ ν (⋃ r ∈ badCh, outputCube i r) := measure_mono hsub_q
      _ ≤ ∑ r ∈ badCh, ν (outputCube i r) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ badCh, (ENNReal.ofReal (θ * ((2 : ℝ) ^ d)⁻¹ ^ 2) * ν (outputCube k q)) :=
          Finset.sum_le_sum fun r hr ↦ (Finset.mem_filter.mp hr).2.le
      _ = (badCh.card : ℝ≥0∞) * ENNReal.ofReal (θ * ((2 : ℝ) ^ d)⁻¹ ^ 2) * ν (outputCube k q) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (ch.card : ℝ≥0∞) * ENNReal.ofReal (θ * ((2 : ℝ) ^ d)⁻¹ ^ 2) * ν (outputCube k q) := by
          gcongr; exact Finset.filter_subset _ _
      _ = ENNReal.ofReal θ * ν (outputCube k q) := by
          congr 1
          rw [← ENNReal.ofReal_natCast, hcard, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2d : ((2 : ℝ) ^ d) ^ 2 ≠ 0 := by positivity
          rw [inv_pow]; field_simp [h2d]
  calc ν Bad ≤ ν (⋃ q : Fin 2 → ℤ, Bad ∩ outputCube k q) := measure_mono hsub
    _ ≤ ∑' q : Fin 2 → ℤ, ν (Bad ∩ outputCube k q) := measure_iUnion_le _
    _ ≤ ∑' q : Fin 2 → ℤ, ENNReal.ofReal θ * ν (outputCube k q) :=
        tsum_le_tsum hslice
    _ = ENNReal.ofReal θ * ∑' q : Fin 2 → ℤ, ν (outputCube k q) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal θ * ν (⋃ q : Fin 2 → ℤ, outputCube k q) := by
        rw [measure_iUnion hdisj (measurableSet_outputCube_match k)]
    _ = ENNReal.ofReal θ * ν univ := by rw [hunion]

/-- Helper: split a `tsum` over `ℕ` in `ℝ≥0∞` at `N`. -/
lemma ennreal_tsum_split_9b (f : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑' i : ℕ, f i) = (∑ i ∈ Finset.range N, f i) + ∑' d : ℕ, f (N + d) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc, ih]
    congr 1
    have hstep := tsum_eq_zero_add' (f := fun d ↦ f (k + d)) CompleteLattice.summable
    rw [add_zero] at hstep; rw [hstep]; congr 1
    exact tsum_congr fun d ↦ congrArg f (by omega)

/-- Frequency fiber lifting integrated over an annulus `{2^k ≤ ‖ξ‖ < 2^(k+1)}` in `E 2`. -/
lemma lintegral_annulus_liftC_le {b : ℝ} (hb : 0 < b) (k : ℕ)
    {F : E 3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1)},
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, F (liftC c ξ) ∂volume ∂volume ≤
      ENNReal.ofReal (2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k) *
        ∫⁻ η in {η : E 3 | (2 : ℝ) ^ k ≤ ‖η‖}, F η ∂volume := by
  let Ak : Set (E 2) := {ξ : E 2 | (2 : ℝ) ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (k + 1)}
  have hAk_m : MeasurableSet Ak :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hTail_m : MeasurableSet {η : E 3 | (2 : ℝ) ^ k ≤ ‖η‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have h1 : ∀ ξ ∈ Ak,
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, F (liftC c ξ) ∂volume ≤
      ENNReal.ofReal (2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k) *
        ∫⁻ τ : ℝ, ({η : E 3 | (2 : ℝ) ^ k ≤ ‖η‖}).indicator F
          (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) τ (fun i : Fin 2 ↦ ξ i))) ∂volume := by
    intro ξ hξ
    have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hξ.1
    have hlc := lintegral_liftC_le hb (norm_ne_zero_iff.mp hξ_pos.ne') hF
    refine hlc.trans ?_
    refine mul_le_mul' ?_ (lintegral_mono fun τ ↦ ?_)
    · apply ENNReal.ofReal_le_ofReal
      rw [div_eq_mul_inv, inv_pow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hξ.1) (by positivity)
    · have hnorm_ge : (2 : ℝ) ^ k ≤ ‖(WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) τ (fun i : Fin 2 ↦ ξ i)) : E 3)‖ := by
        refine hξ.1.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
        have hf1 : (1 : Fin 3) = Fin.succ 0 := rfl
        have hf2 : (2 : Fin 3) = Fin.succ 1 := rfl
        rw [hf1, hf2]; simp only [Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg τ]
      rw [indicator_of_mem hnorm_ge]
  have hmp_split : MeasurePreserving (fiberShear 0)
      ((volume : Measure ℝ).prod (volume : Measure (E 2))) (volume : Measure (E 3)) :=
    measurePreserving_fiberShear 0
  have hfib0 : ∀ (τ : ℝ) (ξ : E 2),
      fiberShear 0 (τ, ξ) = WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) τ (fun i : Fin 2 ↦ ξ i)) := by
    intro τ ξ; ext i; refine Fin.cases rfl (fun a ↦ by simp [fiberShear]) i
  calc ∫⁻ ξ in Ak, ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, F (liftC c ξ) ∂volume ∂volume
      ≤ ∫⁻ ξ in Ak, ENNReal.ofReal (2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k) *
          ∫⁻ τ : ℝ, ({η : E 3 | (2 : ℝ) ^ k ≤ ‖η‖}).indicator F
            (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) τ (fun i : Fin 2 ↦ ξ i))) ∂volume ∂volume :=
        setLIntegral_mono' hAk_m h1
    _ ≤ ∫⁻ ξ : E 2, ENNReal.ofReal (2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k) *
          ∫⁻ τ : ℝ, ({η : E 3 | (2 : ℝ) ^ k ≤ ‖η‖}).indicator F (fiberShear 0 (τ, ξ)) ∂volume ∂volume := by
        refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
        congr 1; ext ξ; congr 1; congr 1; ext τ; rw [hfib0]
    _ = ENNReal.ofReal (2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k) *
          ∫⁻ ξ : E 2, ∫⁻ τ : ℝ, ({η : E 3 | (2 : ℝ) ^ k ≤ ‖η‖}).indicator F (fiberShear 0 (τ, ξ)) ∂volume ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 * b * Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k) *
          ∫⁻ η in {η : E 3 | (2 : ℝ) ^ k ≤ ‖η‖}, F η ∂volume := by
        congr 1
        have hm0 : Measurable fun p : ℝ × E 2 ↦
            ({η : E 3 | (2 : ℝ) ^ k ≤ ‖η‖}).indicator F (fiberShear 0 p) :=
          (hF.indicator hTail_m).comp (fiberShear 0).measurable
        rw [← lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure (E 2))) _ hm0.aemeasurable,
          hmp_split.lintegral_comp (hF.indicator hTail_m), lintegral_indicator hTail_m]

/-- Basic `liftC` inner-product identity: `charFun (ν_M M) (liftC c ξ) = charFun (μ'.map (PA (shearM M c))) ξ`. -/
lemma charFun_proj3_liftC {k' : ℕ} (μ' : Measure (Z (k' + 1) 2)) [IsFiniteMeasure μ']
    (M : Mat k' 3) (c ξ : E 2) :
    charFun ((μ'.map (splitZ k')).map (PA M)) (liftC c ξ) =
      charFun (μ'.map (PA (shearM M c))) ξ := by
  have hPA_M : Continuous (PA M) := by
    unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin M).continuous_of_finiteDimensional.comp continuous_fst)
  have hPA_A : Continuous (PA (shearM M c)) := by
    unfold PA; exact continuous_snd.sub
      ((Matrix.toEuclideanLin (shearM M c)).continuous_of_finiteDimensional.comp continuous_fst)
  have hinner : ∀ z : E 3, inner ℝ z (liftC c ξ) = inner ℝ (projC c z) ξ := by
    intro z
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_three, Fin.sum_univ_two]
    have h0 : liftC c ξ 0 = -(inner ℝ c ξ) := rfl
    have h1 : liftC c ξ 1 = ξ 0 := rfl
    have h2 : liftC c ξ 2 = ξ 1 := rfl
    have hc : inner ℝ c ξ = c 0 * ξ 0 + c 1 * ξ 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, mul_comm]
    have hp0 : projC c z 0 = z 1 - z 0 * c 0 := by simp [projC, mul_comm]
    have hp1 : projC c z 1 = z 2 - z 0 * c 1 := by simp [projC, mul_comm]
    rw [h0, h1, h2, hc, hp0, hp1]; ring
  rw [charFun_apply, charFun_apply,
    integral_map hPA_M.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map (splitZ k').continuous.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map hPA_A.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [hinner, projC_comp_PA_M]

/-- Norm-squared bound `‖ξ‖ ≤ ‖liftC c ξ‖` and `‖liftC c ξ‖ ^ 2 ≤ (1 + 2 * b ^ 2) * ‖ξ‖ ^ 2` for `|c i| ≤ b`. -/
lemma norm_liftC_bounds_9b {b : ℝ} {c ξ : E 2} (hc : ∀ i : Fin 2, |c i| ≤ b) :
    ‖ξ‖ ≤ ‖liftC c ξ‖ ∧ ‖liftC c ξ‖ ^ 2 ≤ (1 + 2 * b ^ 2) * ‖ξ‖ ^ 2 := by
  have hsq : ‖liftC c ξ‖ ^ 2 = (inner ℝ c ξ) ^ 2 + ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    have h0 : liftC c ξ 0 = -(inner ℝ c ξ) := rfl
    have h1 : liftC c ξ 1 = ξ 0 := rfl
    have h2 : liftC c ξ 2 = ξ 1 := rfl
    rw [h0, h1, h2]; simp only [Real.norm_eq_abs, abs_neg, sq_abs]; ring
  constructor
  · exact le_of_sq_le_sq (by linarith [sq_nonneg (inner ℝ c ξ)]) (norm_nonneg _)
  · have hc_sq : ‖c‖ ^ 2 ≤ 2 * b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : |c 0| ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
      have h1 : |c 1| ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
      simp only [Real.norm_eq_abs]; linarith
    have hcs : (inner ℝ c ξ) ^ 2 ≤ ‖c‖ ^ 2 * ‖ξ‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm c ξ
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [sq_abs, mul_pow] using h2
    nlinarith [sq_nonneg ‖ξ‖]

/-- Volume of a 2D closed ball `{‖ξ‖ ≤ R}` is at most `4 * R ^ 2`. -/
lemma volume_closedBall_E2_le {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) R) ≤ ENNReal.ofReal (4 * R ^ 2) := by
  have hsub : Metric.closedBall (0 : E 2) R ⊆ {ξ : E 2 | ∀ i : Fin 2, |ξ i| ≤ R} := by
    intro ξ hξ i; rw [Metric.mem_closedBall, dist_zero_right] at hξ
    exact (PiLp.norm_apply_le ξ i).trans hξ
  let e2 : E 2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp : MeasurePreserving e2 (volume : Measure (E 2)) ((volume : Measure ℝ).prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hset : {ξ : E 2 | ∀ i : Fin 2, |ξ i| ≤ R} = e2 ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R) := by
    ext ξ; simp [e2, Fin.forall_fin_two, abs_le]; tauto
  calc (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) R)
      ≤ (volume : Measure (E 2)) {ξ : E 2 | ∀ i : Fin 2, |ξ i| ≤ R} := measure_mono hsub
    _ = ENNReal.ofReal (4 * R ^ 2) := by
        rw [hset, hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
          Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

/-- Geometric sum bound in `ℝ≥0∞`: `∑' d : ℕ, ofReal (q ^ d) ≤ ofReal (1 / (1 - q))` for `0 ≤ q < 1`. -/
lemma tsum_ofReal_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' d : ℕ, ENNReal.ofReal (q ^ d)) ≤ ENNReal.ofReal (1 / (1 - q)) := by
  have hsum : Summable (fun d : ℕ ↦ q ^ d) := summable_geometric_of_lt_one hq0 hq1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ pow_nonneg hq0 d) hsum, tsum_geometric_of_lt_one hq0 hq1,
    one_div]

/-- Finite geometric sum `∑ i ∈ range n, (2^i)^α ≤ (2^n)^α * (1 / (1 - 2^(-α)))` for `α > 0`. -/
lemma sum_two_pow_rpow_le {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i) ^ α ≤ ((2 : ℝ) ^ n) ^ α * (1 / (1 - (2 : ℝ) ^ (-α))) := by
  have hq0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hq1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum : ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i) ^ α ≤
      ((2 : ℝ) ^ n) ^ α * ∑ d ∈ Finset.range n, ((2 : ℝ) ^ (-α)) ^ d := by
    rw [Finset.mul_sum]
    have hbij : ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i) ^ α =
        ∑ d ∈ Finset.range n, ((2 : ℝ) ^ (n - 1 - d)) ^ α := by
      rw [← Finset.sum_range_reflect (fun i ↦ ((2 : ℝ) ^ i) ^ α) n]
    rw [hbij]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_lt : d < n := Finset.mem_range.mp hd
    have h1 : ((2 : ℝ) ^ (n - 1 - d)) ^ α = ((2 : ℝ) ^ n) ^ α * ((2 : ℝ) ^ (-α)) ^ (d + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (n - 1 - d), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) (d + 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      have hcast : ((n - 1 - d : ℕ) : ℝ) = (n : ℝ) - 1 - (d : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; push_cast; ring
    rw [h1, pow_succ]
    have hle : ((2 : ℝ) ^ (-α)) ^ d * (2 : ℝ) ^ (-α) ≤ ((2 : ℝ) ^ (-α)) ^ d * 1 :=
      mul_le_mul_of_nonneg_left hq1.le (by positivity)
    nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ α by positivity]
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hgeom := (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range n) (fun d _ ↦ pow_nonneg hq0 d)
  rwa [tsum_geometric_of_lt_one hq0 hq1, ← one_div] at hgeom

/-- Elementary decay `2 * exp(-4^d / 2) * (2^d)^(1/2) ≤ 4 * (2⁻¹)^d`. -/
lemma uh_decay_9b (d : ℕ) :
    2 * Real.exp (-((4 : ℝ) ^ d) / 2) * ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2) ≤ 4 * (2 : ℝ)⁻¹ ^ d := by
  by_cases hd0 : d = 0
  · subst hd0; simp only [pow_zero, Real.one_rpow, mul_one]
    have : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have h4ge : 2 * (d : ℝ) ≤ (4 : ℝ) ^ d / 2 := by
      clear hd0
      induction d, hd1 using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        push_cast; rw [pow_succ]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
    have hexp_ge : (2 : ℝ) ^ (2 * d) ≤ Real.exp ((4 : ℝ) ^ d / 2) := by
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 2
        rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; exact h2
      calc (2 : ℝ) ^ (2 * d) = (4 : ℝ) ^ d := by rw [pow_mul]; norm_num
        _ ≤ (Real.exp 2) ^ d := pow_le_pow_left₀ (by norm_num) he2 d
        _ = Real.exp (2 * (d : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
        _ ≤ Real.exp ((4 : ℝ) ^ d / 2) := Real.exp_le_exp.mpr h4ge
    have hinv_exp : Real.exp (-((4 : ℝ) ^ d) / 2) ≤ ((2 : ℝ) ^ (2 * d))⁻¹ := by
      rw [neg_div, Real.exp_neg]; exact inv_anti₀ (by positivity) hexp_ge
    have hsqrt_le : ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ d := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      calc ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2) ≤ ((2 : ℝ) ^ d) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = (2 : ℝ) ^ d := Real.rpow_one _
    have hprod : ((2 : ℝ) ^ (2 * d))⁻¹ * (2 : ℝ) ^ d = (2 : ℝ)⁻¹ ^ d := by
      rw [two_mul, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, inv_pow]
    calc 2 * Real.exp (-((4 : ℝ) ^ d) / 2) * ((2 : ℝ) ^ d) ^ ((1 : ℝ) / 2)
        ≤ 2 * ((2 : ℝ) ^ (2 * d))⁻¹ * (2 : ℝ) ^ d :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_exp (by norm_num)) hsqrt_le (by positivity) (by positivity)
      _ = 2 * (((2 : ℝ) ^ (2 * d))⁻¹ * (2 : ℝ) ^ d) := by ring
      _ = 2 * (2 : ℝ)⁻¹ ^ d := by rw [hprod]
      _ ≤ 4 * (2 : ℝ)⁻¹ ^ d := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d by positivity]

/-! ### Joint Measurability Helpers -/

lemma meas_liftC_9b : Measurable fun q : E 2 × E 2 ↦ liftC q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i : Fin 3 ↦ ?_)
  refine Fin.cases ?_ (fun a ↦ ?_) i
  · exact (continuous_inner.measurable.comp (measurable_fst.prodMk measurable_snd)).neg
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) a).measurable.comp measurable_snd

lemma meas_charFun_nh_9b {k' : ℕ} {g : Mat k' 3 → E 3 → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ M x, 0 ≤ g M x)
    {M_tr : ℝ} (hM_tr : 0 < M_tr) :
    Measurable fun q : Mat k' 3 × E 3 ↦
      ‖charFun (volume.withDensity (fun x ↦ ENNReal.ofReal (min (g q.1 x) M_tr))) q.2‖ := by
  have hEq : (fun q : Mat k' 3 × E 3 ↦
      charFun (volume.withDensity (fun x ↦ ENNReal.ofReal (min (g q.1 x) M_tr))) q.2) =
      fun q ↦ ∫ x : E 3, ((min (g q.1 x) M_tr : ℝ) : ℂ) * Complex.exp ((inner ℝ x q.2 : ℝ) * Complex.I) ∂volume := by
    ext ⟨M, η⟩
    exact charFun_withDensity_eq_fHat3 (hg_meas.comp (measurable_const.prodMk measurable_id) |>.min measurable_const)
      (fun x ↦ le_min (hg_nn M x) hM_tr.le) η
  have hsm : StronglyMeasurable fun q : Mat k' 3 × E 3 ↦
      ∫ x : E 3, ((min (g q.1 x) M_tr : ℝ) : ℂ) * Complex.exp ((inner ℝ x q.2 : ℝ) * Complex.I) ∂volume := by
    refine StronglyMeasurable.integral_prod_right ?_
    have hm1 : Measurable fun p : (Mat k' 3 × E 3) × E 3 ↦ min (g p.1.1 p.2) M_tr :=
      (hg_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).min measurable_const
    have hm2 : Continuous fun p : (Mat k' 3 × E 3) × E 3 ↦
        Complex.exp ((inner ℝ p.2 p.1.2 : ℝ) * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (Continuous.inner continuous_snd (continuous_snd.comp continuous_fst))).mul continuous_const)
    exact ((Complex.continuous_ofReal.measurable.comp hm1).mul hm2.measurable).stronglyMeasurable
  rw [show (fun q : Mat k' 3 × E 3 ↦
      ‖charFun (volume.withDensity (fun x ↦ ENNReal.ofReal (min (g q.1 x) M_tr))) q.2‖) =
      fun q ↦ ‖∫ x : E 3, ((min (g q.1 x) M_tr : ℝ) : ℂ) * Complex.exp ((inner ℝ x q.2 : ℝ) * Complex.I) ∂volume‖ from by
        ext q; rw [congrFun hEq q]]
  exact hsm.measurable.norm

lemma meas_charFun_src_9b {k' : ℕ} (μ' : Measure (Z (k' + 1) 2)) [IsFiniteMeasure μ'] :
    Measurable fun p : Mat (k' + 1) 2 × E 2 ↦ ‖charFun (μ'.map (PA p.1)) p.2‖ := by
  have hEq : (fun p : Mat (k' + 1) 2 × E 2 ↦ charFun (μ'.map (PA p.1)) p.2) =
      fun p ↦ ∫ x : Z (k' + 1) 2, Complex.exp ((inner ℝ (PA p.1 x) p.2 : ℝ) * Complex.I) ∂μ' := by
    ext ⟨A, ξ⟩
    have hPA_c : Continuous (PA A) := by
      unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
    rw [charFun_apply, integral_map hPA_c.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have hsm : StronglyMeasurable fun p : Mat (k' + 1) 2 × E 2 ↦
      ∫ x : Z (k' + 1) 2, Complex.exp ((inner ℝ (PA p.1 x) p.2 : ℝ) * Complex.I) ∂μ' := by
    refine StronglyMeasurable.integral_prod_right ?_
    exact (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      (continuous_inner.measurable.comp ((measurable_PA_joint.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)))).mul measurable_const)).stronglyMeasurable
  rw [show (fun p : Mat (k' + 1) 2 × E 2 ↦ ‖charFun (μ'.map (PA p.1)) p.2‖) =
      fun p ↦ ‖∫ x : Z (k' + 1) 2, Complex.exp ((inner ℝ (PA p.1 x) p.2 : ℝ) * Complex.I) ∂μ'‖ from by
        ext p; rw [congrFun hEq p]]
  exact hsm.measurable.norm

lemma meas_charFun_out_9b {k' : ℕ} {s : ℝ} {K : Set (Z (k' + 1) 2)}
    (fam : SingletonFamily (k' + 1) s K) {S : Set (Mat (k' + 1) 2 × Z (k' + 1) 2)} (hS : MeasurableSet S) :
    Measurable fun p : Mat (k' + 1) 2 × E 2 ↦
      ‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖ := by
  let _ : IsSFiniteKernel fam.σ := fam.hSFin
  have hEq : (fun p : Mat (k' + 1) 2 × E 2 ↦
      charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2) =
      fun p ↦ ∫ x : Z (k' + 1) 2, S.indicator (fun q ↦ Complex.exp ((inner ℝ (PA q.1 q.2) p.2 : ℝ) * Complex.I))
        (p.1, x) ∂(fam.σ p.1) := by
    ext ⟨A, ξ⟩
    dsimp only
    have hPA_c : Continuous (PA A) := by
      unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
    have hpreA : MeasurableSet (Prod.mk A ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
    rw [charFun_apply, integral_map hPA_c.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      ← integral_indicator hpreA]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : (A, x) ∈ S
    · rw [indicator_of_mem (show x ∈ Prod.mk A ⁻¹' S from hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (show x ∉ Prod.mk A ⁻¹' S from hx), indicator_of_notMem hx]
  let κ_cf : Kernel (Mat (k' + 1) 2 × E 2) (Z (k' + 1) 2) := fam.σ.comap Prod.fst measurable_fst
  have hpreS : MeasurableSet {q : (Mat (k' + 1) 2 × E 2) × Z (k' + 1) 2 | (q.1.1, q.2) ∈ S} :=
    hS.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let fn : (Mat (k' + 1) 2 × E 2) → Z (k' + 1) 2 → ℂ := fun p x ↦
    {r : (Mat (k' + 1) 2 × E 2) × Z (k' + 1) 2 | (r.1.1, r.2) ∈ S}.indicator
      (fun r ↦ Complex.exp ((inner ℝ (PA r.1.1 r.2) r.1.2 : ℝ) * Complex.I)) (p, x)
  have hsm_f : StronglyMeasurable (Function.uncurry fn) :=
    ((Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      (continuous_inner.measurable.comp ((measurable_PA_joint.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)))).mul measurable_const)).stronglyMeasurable).indicator hpreS
  have hsm := hsm_f.integral_kernel_prod_right (κ := κ_cf)
  have hfun_eq : (fun p : Mat (k' + 1) 2 × E 2 ↦
      ‖charFun (((fam.σ p.1).restrict (Prod.mk p.1 ⁻¹' S)).map (PA p.1)) p.2‖) =
      fun p ↦ ‖∫ x : Z (k' + 1) 2, fn p x ∂(κ_cf p)‖ := by
    ext ⟨A, ξ⟩; rw [congrFun hEq (A, ξ)]
    refine congrArg norm (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only [fn]; by_cases hx : (A, x) ∈ S <;> simp [hx]
  rw [hfun_eq]
  exact hsm.measurable.norm

lemma meas_Delta_9b (σ_r t_H : ℝ) :
    Measurable fun q : E 2 × E 2 ↦
      |Real.exp (-(σ_r ^ 2 * ‖q.2‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC q.1 q.2‖ ^ 2) / 2)| :=
  ((Real.continuous_exp.measurable.comp
    (((measurable_const.mul (measurable_snd.norm.pow_const 2)).neg).div_const 2)).sub
    (Real.continuous_exp.measurable.comp
      (((measurable_const.mul (meas_liftC_9b.norm.pow_const 2)).neg).div_const 2))).abs

lemma box2_vol_9b {b : ℝ} (hb : 0 < b) :
    (volume : Measure (E 2)) {c : E 2 | ∀ i : Fin 2, |c i| ≤ b} = ENNReal.ofReal ((2 * b) ^ (2 : ℕ)) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 2)
  have hset : {c : E 2 | ∀ i : Fin 2, |c i| ≤ b} =
      (WithLp.ofLp : E 2 → Fin 2 → ℝ) ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Icc (-b) b) := by
    ext c; simp only [mem_setOf_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
  rw [hset, hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) (Set.univ.pi fun _ : Fin 2 ↦ Icc (-b) b) = _
  rw [Measure.pi_pi, Real.volume_Icc]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ b - -b)]
  congr 2; ring

/-! ### Step 1 & Step 2A: Positive Comparison and Master Shear Decomposition -/

/-- Step 1 reduction: passes from the pairing integral over `box (k'+1) 2 b` to the
`(M, c)` shear integral of `(2π σ_r^2)⁻¹ * gE σ_r`. -/
lemma pos_gE_and_shearM_reduction_9b {k' : ℕ} {s : ℝ}
    {K : Set (Z (k' + 1) 2)} (fam : SingletonFamily (k' + 1) s K)
    {S : Set (Mat (k' + 1) 2 × Z (k' + 1) 2)} (hS : MeasurableSet S) (n : ℕ) :
    let b : ℝ := fam.b
    let b' : ℝ := b + b ^ 2
    let r : ℝ := (2 : ℝ)⁻¹ ^ n
    let C_diam : ℝ := (2 + b * ((k' + 1 : ℕ) : ℝ)) * (2 : ℝ) + 1
    let σ_r : ℝ := C_diam * r
    let C_pref : ℝ := Real.exp (1 / 2) * ((2 * b) ^ k')⁻¹ * (2 * Real.pi * C_diam ^ 2)
    let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
    let σ'_A : Mat (k' + 1) 2 → Measure (Z (k' + 1) 2) := fun A ↦ (fam.σ A).restrict (Prod.mk A ⁻¹' S)
    let ν'_A : Mat (k' + 1) 2 → Measure (E 2) := fun A ↦ (σ'_A A).map (PA A)
    ∫⁻ A in box (k' + 1) 2 b,
      ∫⁻ x, μ' (cube n (cell n x)) * ν'_A A (outputCube n (outputCell n (PA A x))) /
        fam.σ A (cube n (cell n x)) ∂(σ'_A A) ∂volume ≤
    ENNReal.ofReal (C_pref * r ^ 2) *
      ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA (shearM M c))) (ν'_A (shearM M c))) ∂volume ∂volume := by
  letI : IsSFiniteKernel fam.σ := fam.hSFin
  haveI := isFiniteMeasure_jointLaw fam
  intro b b' r C_diam σ_r C_pref μ' σ'_A ν'_A
  have hb : 0 < b := fam.hb
  have hC_diam1 : 1 ≤ C_diam := by dsimp [C_diam]; linarith [mul_nonneg hb.le (Nat.cast_nonneg (k' + 1))]
  have hr_pos : 0 < r := by positivity
  have hσ_r : 0 < σ_r := by positivity
  haveI : IsFiniteMeasure μ' := ⟨by
    dsimp [μ']
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  haveI : ∀ A, IsFiniteMeasure (σ'_A A) := fun A ↦ ⟨by
    dsimp [σ'_A]; rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans_lt ((fam.hmass A).trans_lt ENNReal.ofReal_lt_top)⟩
  haveI : ∀ A, IsFiniteMeasure (ν'_A A) := fun A ↦ Measure.isFiniteMeasure_map _ _
  have hboxA_meas : MeasurableSet (box (k' + 1) 2 b) := by
    have hEq : box (k' + 1) 2 b = ⋂ (i : Fin 2) (j : Fin (k' + 1)), {A : Mat (k' + 1) 2 | |A i j| ≤ b} := by
      ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const).measurableSet
  have hpos_gE : ∀ A ∈ box (k' + 1) 2 b,
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) *
        ∫⁻ x, μ' (cube n (cell n x)) * ν'_A A (outputCube n (outputCell n (PA A x))) /
          fam.σ A (cube n (cell n x)) ∂(σ'_A A) ≤
      ENNReal.ofReal (gE σ_r (μ'.map (PA A)) (ν'_A A)) := by
    intro A hA
    have hK_lb : ∀ w : E 2, ‖w‖ ≤ C_diam * r →
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) ≤ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * σ_r ^ 2))) := by
      intro w hw
      apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
      have hsq : ‖w‖ ^ 2 ≤ σ_r ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
      have hdiv : ‖w‖ ^ 2 / (2 * σ_r ^ 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [neg_div]; linarith
    have hcomp := positive_comparison_fixed_A (k := k' + 1) (m := 2) hb.le hA n μ' (fam.σ A) (σ'_A A)
      Measure.restrict_le_self (fun w : E 2 ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / (2 * σ_r ^ 2))))
      (ENNReal.measurable_ofReal.comp (by fun_prop)) hK_lb
    refine hcomp.trans (le_of_eq ?_)
    have hPA_c : Continuous (PA A) := by
      unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
    have hm_inner : Measurable fun z : E 2 ↦
        ∫⁻ y, ENNReal.ofReal (Real.exp (-‖z - y‖ ^ 2 / (2 * σ_r ^ 2))) ∂(ν'_A A) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun p : E 2 × E 2 ↦
        Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ_r ^ 2))).measurable).lintegral_prod_right'
    rw [← lintegral_map hm_inner hPA_c.measurable]
    haveI : IsFiniteMeasure (μ'.map (PA A)) := Measure.isFiniteMeasure_map _ _
    have hker_int : Integrable (fun p : E 2 × E 2 ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ_r ^ 2)))
        ((μ'.map (PA A)).prod (ν'_A A)) :=
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    unfold gE
    rw [ofReal_integral_eq_lintegral_ofReal hker_int.integral_prod_left
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    congr 1; ext z
    have hi : Integrable (fun y : E 2 ↦ Real.exp (-‖z - y‖ ^ 2 / (2 * σ_r ^ 2))) (ν'_A A) :=
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).symm
  have hgE_meas : Measurable fun A : Mat (k' + 1) 2 ↦
      ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A)) := by
    have hEq : (fun A : Mat (k' + 1) 2 ↦
        ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A))) =
        fun A ↦ ENNReal.ofReal (2 * Real.pi * σ_r ^ 2)⁻¹ *
          ∫⁻ x' : Z (k' + 1) 2, ∫⁻ x : Z (k' + 1) 2,
            S.indicator (fun q ↦ ENNReal.ofReal (Real.exp (-‖PA A x' - PA q.1 q.2‖ ^ 2 / (2 * σ_r ^ 2)))) (A, x)
              ∂(fam.σ A) ∂μ' := by
      ext A; rw [ENNReal.ofReal_mul (by positivity)]; congr 1
      have hPA_c : Continuous (PA A) := by
        unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
      haveI : IsFiniteMeasure (μ'.map (PA A)) := Measure.isFiniteMeasure_map _ _
      have hker_int : Integrable (fun p : E 2 × E 2 ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ_r ^ 2)))
          ((μ'.map (PA A)).prod (ν'_A A)) :=
        (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      unfold gE
      rw [ofReal_integral_eq_lintegral_ofReal hker_int.integral_prod_left
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)]
      have hm_in : Measurable fun z : E 2 ↦
          ENNReal.ofReal (∫ y : E 2, Real.exp (-‖z - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂(ν'_A A)) :=
        ENNReal.measurable_ofReal.comp ((StronglyMeasurable.integral_prod_right
          (by fun_prop : Continuous fun p : E 2 × E 2 ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * σ_r ^ 2))).stronglyMeasurable).measurable)
      rw [lintegral_map hm_in hPA_c.measurable]
      refine lintegral_congr fun x' ↦ ?_
      have hi : Integrable (fun y : E 2 ↦ Real.exp (-‖PA A x' - y‖ ^ 2 / (2 * σ_r ^ 2))) (ν'_A A) :=
        (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
      dsimp [ν'_A, σ'_A]
      have hker_y_m : Measurable fun y : E 2 ↦
          ENNReal.ofReal (Real.exp (-‖PA A x' - y‖ ^ 2 / (2 * σ_r ^ 2))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _).measurable))
      have hpreA : MeasurableSet (Prod.mk A ⁻¹' S) := hS.preimage (measurable_const.prodMk measurable_id)
      rw [lintegral_map hker_y_m hPA_c.measurable, ← lintegral_indicator hpreA]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : (A, x) ∈ S
      · rw [indicator_of_mem (show x ∈ Prod.mk A ⁻¹' S from hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (show x ∉ Prod.mk A ⁻¹' S from hx), indicator_of_notMem hx]
    rw [hEq]
    refine measurable_const.mul (Measurable.lintegral_prod_right ?_)
    let κ_ker : Kernel (Mat (k' + 1) 2 × Z (k' + 1) 2) (Z (k' + 1) 2) := fam.σ.comap Prod.fst measurable_fst
    have hpreS : MeasurableSet {q : (Mat (k' + 1) 2 × Z (k' + 1) 2) × Z (k' + 1) 2 | (q.1.1, q.2) ∈ S} :=
      hS.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    let fn : (Mat (k' + 1) 2 × Z (k' + 1) 2) → Z (k' + 1) 2 → ℝ≥0∞ := fun p x ↦
      {r : (Mat (k' + 1) 2 × Z (k' + 1) 2) × Z (k' + 1) 2 | (r.1.1, r.2) ∈ S}.indicator
        (fun r ↦ ENNReal.ofReal (Real.exp (-‖PA r.1.1 r.1.2 - PA r.1.1 r.2‖ ^ 2 / (2 * σ_r ^ 2)))) (p, x)
    have hfn_m : Measurable (Function.uncurry fn) :=
      Measurable.indicator (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((((measurable_PA_joint.comp measurable_fst).sub
          (measurable_PA_joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).norm.pow_const 2).neg.div_const _)))
        hpreS
    have hker_m : Measurable fun p : Mat (k' + 1) 2 × Z (k' + 1) 2 ↦ ∫⁻ x, fn p x ∂(κ_ker p) :=
      Measurable.lintegral_kernel_prod_right' (κ := κ_ker) hfn_m
    have hfun_eq : (Function.uncurry fun (A : Mat (k' + 1) 2) (x' : Z (k' + 1) 2) ↦ ∫⁻ x : Z (k' + 1) 2,
        S.indicator (fun q ↦ ENNReal.ofReal (Real.exp (-‖PA A x' - PA q.1 q.2‖ ^ 2 / (2 * σ_r ^ 2)))) (A, x)
          ∂(fam.σ A)) =
        fun p ↦ ∫⁻ x, fn p x ∂(κ_ker p) := by
      ext ⟨A, x'⟩; refine lintegral_congr fun x ↦ ?_
      dsimp only [Function.uncurry, fn, κ_ker, Kernel.comap_apply]; by_cases hx : (A, x) ∈ S <;> simp [hx]
    exact hfun_eq.symm ▸ hker_m
  have h1 : ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) *
      ∫⁻ A in box (k' + 1) 2 b,
        ∫⁻ x, μ' (cube n (cell n x)) * ν'_A A (outputCube n (outputCell n (PA A x))) /
          fam.σ A (cube n (cell n x)) ∂(σ'_A A) ∂volume ≤
      ∫⁻ A in box (k' + 1) 2 b, ENNReal.ofReal (gE σ_r (μ'.map (PA A)) (ν'_A A)) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' hboxA_meas hpos_gE
  have h2 : ∫⁻ A in box (k' + 1) 2 b, ENNReal.ofReal (gE σ_r (μ'.map (PA A)) (ν'_A A)) ∂volume =
      ENNReal.ofReal (2 * Real.pi * σ_r ^ 2) *
        ∫⁻ A in box (k' + 1) 2 b,
          ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A)) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hboxA_meas fun A _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h3 := lintegral_box_le_shearM (k' := k') hb hgE_meas
  have hcancel : ENNReal.ofReal (C_pref * r ^ 2) * ENNReal.ofReal ((2 * b) ^ k') =
      ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (2 * Real.pi * σ_r ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [C_pref, σ_r]
    have h2bk : (2 * b) ^ k' ≠ 0 := by positivity
    field_simp [h2bk]
  have hexp_inv : ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]; norm_num
  calc ∫⁻ A in box (k' + 1) 2 b,
          ∫⁻ x, μ' (cube n (cell n x)) * ν'_A A (outputCube n (outputCell n (PA A x))) /
            fam.σ A (cube n (cell n x)) ∂(σ'_A A) ∂volume
      = ENNReal.ofReal (Real.exp (1 / 2)) * (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ))) *
          ∫⁻ A in box (k' + 1) 2 b,
            ∫⁻ x, μ' (cube n (cell n x)) * ν'_A A (outputCube n (outputCell n (PA A x))) /
              fam.σ A (cube n (cell n x)) ∂(σ'_A A) ∂volume) := by
        rw [← mul_assoc, hexp_inv, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (1 / 2)) *
          ∫⁻ A in box (k' + 1) 2 b, ENNReal.ofReal (gE σ_r (μ'.map (PA A)) (ν'_A A)) ∂volume :=
        mul_le_mul_right h1 _
    _ = ENNReal.ofReal (C_pref * r ^ 2) * (ENNReal.ofReal ((2 * b) ^ k') *
          ∫⁻ A in box (k' + 1) 2 b,
            ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA A)) (ν'_A A)) ∂volume) := by
        rw [h2, ← mul_assoc, ← hcancel, mul_assoc]
    _ ≤ ENNReal.ofReal (C_pref * r ^ 2) *
          ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
            ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA (shearM M c))) (ν'_A (shearM M c))) ∂volume ∂volume :=
        mul_le_mul_right h3 _

private lemma measurable_tsum_ennreal_9b {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) : Measurable fun x ↦ ∑' n, f n x := by
  have hEq : (fun x ↦ ∑' n, f n x) = fun x ↦ ⨆ s : Finset ℕ, ∑ n ∈ s, f n x :=
    funext fun x ↦ ENNReal.tsum_eq_iSup_sum
  rw [hEq]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun n _ ↦ hf n

private lemma measurable_comp_prodMk_left_9b {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α × β → γ} (hf : Measurable f) (a : α) :
    Measurable fun b : β ↦ f (a, b) :=
  hf.comp (measurable_const.prodMk measurable_id)

/-- Helper: lift `hsing` to a.e. `(M, c) ∈ box k' 3 (b + b²) × box2 b`. -/
private lemma ae_sing_shearM_9b {k' : ℕ} {s : ℝ} {K : Set (Z (k' + 1) 2)}
    (fam : SingletonFamily (k' + 1) s K) :
    ∀ᵐ M ∂(volume.restrict (box k' 3 (fam.b + fam.b ^ 2))),
      ∀ᵐ c ∂(volume.restrict {c : E 2 | ∀ i : Fin 2, |c i| ≤ fam.b}),
        fam.σ (shearM M c) (sing (shearM M c) K)ᶜ = 0 := by
  letI : IsSFiniteKernel fam.σ := fam.hSFin
  have hb' : 0 < fam.b + fam.b ^ 2 := by have := fam.hb; positivity
  have hae_sing_A : ∀ᵐ A : Mat (k' + 1) 2 ∂volume, fam.σ A (sing A K)ᶜ = 0 := by
    let BadSing : Set (Mat (k' + 1) 2 × Z (k' + 1) 2) := {p | p.2 ∉ sing p.1 K}
    have h0 : (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) BadSing = 0 := by
      simpa [BadSing, ae_iff] using fam.hsing
    obtain ⟨U, hsubU, hUm, hU0⟩ := exists_measurable_superset_of_null h0
    have hcp : ∫⁻ A : Mat (k' + 1) 2, fam.σ A (Prod.mk A ⁻¹' U) ∂volume = 0 := by
      simpa [jointLaw, Measure.compProd_apply hUm] using hU0
    have haeU := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hUm)).mp hcp
    filter_upwards [haeU] with A hA
    have hsubA : (sing A K)ᶜ ⊆ Prod.mk A ⁻¹' U := fun x hx ↦ hsubU (show (A, x) ∈ BadSing from hx)
    exact measure_mono_null hsubA hA
  have hN0 : (volume : Measure (Mat (k' + 1) 2)) {A | fam.σ A (sing A K)ᶜ ≠ 0} = 0 := by
    simpa [ae_iff] using hae_sing_A
  obtain ⟨V, hsubV, hVm, hV0⟩ := exists_measurable_superset_of_null hN0
  have hPsi_m : Measurable (V.indicator fun _ : Mat (k' + 1) 2 ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator hVm
  have hint0 : ∫⁻ M in box k' 3 (fam.b + fam.b ^ 2), ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ fam.b},
      V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (shearM M c) ∂volume ∂volume = 0 := by
    refine le_antisymm ?_ zero_le
    have hsh := lintegral_shearM_le_box (k' := k') (b := fam.b) (b' := fam.b + fam.b ^ 2) hb' hPsi_m
    refine hsh.trans ?_
    rw [lintegral_indicator hVm, setLIntegral_one, hV0, mul_zero]
  have hm_in : Measurable fun M : Mat k' 3 ↦ ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ fam.b},
      V.indicator (fun _ ↦ (1 : ℝ≥0∞)) (shearM M c) ∂volume :=
    (hPsi_m.comp continuous_shearM.measurable).lintegral_prod_right'
  have haeM := (lintegral_eq_zero_iff hm_in).mp hint0
  filter_upwards [haeM] with M hM
  have haec := (lintegral_eq_zero_iff (measurable_comp_prodMk_left_9b (hPsi_m.comp continuous_shearM.measurable) M)).mp hM
  filter_upwards [haec] with c hc
  by_contra hne
  have hmem : shearM M c ∈ V := hsubV hne
  dsimp only [Function.comp_apply] at hc
  rw [indicator_of_mem hmem] at hc
  exact one_ne_zero hc

set_option maxHeartbeats 600000 in
/-- Step 2A: Master shear-and-tail decomposition for a record subset `S` and `L²` density `g`. -/
lemma master_shearM_decomposition {k' : ℕ} {s : ℝ}
    {K : Set (Z (k' + 1) 2)} (fam : SingletonFamily (k' + 1) s K)
    {S : Set (Mat (k' + 1) 2 × Z (k' + 1) 2)} (hS : MeasurableSet S)
    {R₀ M_tr σ_r : ℝ} (hR₀ : 1 ≤ R₀) (hM_tr : 0 < M_tr) (hσ_r : 0 < σ_r)
    (N₀ : ℕ) {g : Mat k' 3 → E 3 → ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (hg_nn : ∀ M x, 0 ≤ g M x)
    (hg_supp : ∀ M x, x ∉ Metric.closedBall (0 : E 3) R₀ → g M x = 0)
    (hae_g : ∀ᵐ M ∂(volume.restrict (box k' 3 (fam.b + fam.b ^ 2))),
      let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
      Integrable (g M) volume ∧
      (∀ ξ : E 3, fHat3 (g M) ξ = charFun ((μ'.map (splitZ k')).map (PA M)) ξ)) :
    let b : ℝ := fam.b
    let b' : ℝ := b + b ^ 2
    let μ' : Measure (Z (k' + 1) 2) := ((@jointLaw (k' + 1) 2 fam.σ fam.hSFin).restrict S).map Prod.snd
    let h_tr : Mat k' 3 → E 3 → ℝ := fun M x ↦ min (g M x) M_tr
    let ν_h : Mat k' 3 → Measure (E 3) := fun M ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (h_tr M x))
    let ν'_A : Mat (k' + 1) 2 → Measure (E 2) := fun A ↦ ((fam.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A)
    let t_H : ℝ := (2 : ℝ)⁻¹ ^ N₀
    let Δ_mult : E 2 → E 2 → ℝ := fun c ξ ↦
      |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)|
    ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
      ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA (shearM M c))) (ν'_A (shearM M c))) ∂volume ∂volume ≤
    ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * fam.Cmass * (2 * b) ^ (2 : ℕ)) *
      ∫⁻ M in box k' 3 b', ∫⁻ x : E 3, ENNReal.ofReal (g M x - h_tr M x) ∂volume ∂volume +
    ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
      ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
          Δ_mult c ξ) ∂volume ∂volume ∂volume +
    ENNReal.ofReal fam.Cmass *
      ∑' d : ℕ, ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        supFiberL1 c (hBand (ν_h M) ((2 : ℝ)⁻¹ ^ (N₀ + d))) ∂volume ∂volume := by
  letI : IsSFiniteKernel fam.σ := fam.hSFin
  haveI := isFiniteMeasure_spatialAvg fam
  haveI := isFiniteMeasure_jointLaw fam
  intro b b' μ' h_tr ν_h ν'_A t_H Δ_mult
  have hb : 0 < b := fam.hb
  have hb' : 0 < b' := by dsimp [b']; positivity
  haveI : IsFiniteMeasure μ' := ⟨by
    dsimp [μ']
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ]
    exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top _ _)⟩
  let ν_M : Mat k' 3 → Measure (E 3) := fun M ↦ (μ'.map (splitZ k')).map (PA M)
  haveI : ∀ M, IsFiniteMeasure (ν_M M) := fun M ↦ Measure.isFiniteMeasure_map _ _
  haveI : ∀ A, IsFiniteMeasure ((fam.σ A).restrict (Prod.mk A ⁻¹' S)) := fun A ↦ ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans_lt ((fam.hmass A).trans_lt ENNReal.ofReal_lt_top)⟩
  haveI : ∀ A, IsFiniteMeasure (ν'_A A) := fun A ↦ Measure.isFiniteMeasure_map _ _
  have hμ'_le_avg : ∀ E : Set (Z (k' + 1) 2), MeasurableSet E → μ' E ≤ spatialAvg fam.σ E := by
    intro E hE; dsimp [μ']
    rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (hE.preimage measurable_snd)]
    calc (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (Prod.snd ⁻¹' E ∩ S)
        ≤ (@jointLaw (k' + 1) 2 fam.σ fam.hSFin) (univ ×ˢ E) := measure_mono fun p hp ↦ ⟨mem_univ _, hp.1⟩
      _ = spatialAvg fam.σ E := by
          unfold jointLaw spatialAvg
          rw [Measure.compProd_apply (MeasurableSet.univ.prod hE),
            Measure.bind_apply hE fam.σ.measurable.aemeasurable]
          refine lintegral_congr fun A ↦ by congr 1; ext x; simp
  have hμ'_suppK : μ' Kᶜ = 0 := by
    refine le_antisymm ((hμ'_le_avg Kᶜ fam.hK.isClosed.measurableSet.compl).trans ?_) zero_le
    unfold spatialAvg
    rw [Measure.bind_apply fam.hK.isClosed.measurableSet.compl fam.σ.measurable.aemeasurable]
    exact le_of_eq ((lintegral_eq_zero_iff (Kernel.measurable_coe fam.σ fam.hK.isClosed.measurableSet.compl)).mpr
      (ae_of_all _ fun A ↦ fam.hsupp A))
  have hν'_mass : ∀ A, ν'_A A univ ≤ ENNReal.ofReal fam.Cmass := fun A ↦ by
    dsimp [ν'_A]
    have hPA_m : Measurable (PA A) := measurable_PA_joint.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hPA_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono (subset_univ _)).trans (fam.hmass A)
  have hae_sing_Mc := ae_sing_shearM_9b fam
  have hcf_nh_meas := meas_charFun_nh_9b hg_meas hg_nn hM_tr
  have hcf_out_meas := meas_charFun_out_9b fam hS
  have hlift_joint_m := meas_liftC_9b
  have hΔ_meas := meas_Delta_9b σ_r t_H
  have hm_d_all : ∀ d : ℕ, Measurable fun p : Mat k' 3 × E 2 ↦
      supFiberL1 p.2 (hBand (ν_h p.1) ((2 : ℝ)⁻¹ ^ (N₀ + d))) := fun d ↦
    measurable_supFiberL1_hBand (h := h_tr) (hg_meas.min measurable_const) hR₀ hM_tr
      (t := (2 : ℝ)⁻¹ ^ (N₀ + d)) (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
      (fun M' x ↦ le_min (hg_nn M' x) hM_tr.le) (fun _ _ ↦ min_le_right _ _)
      (fun M' x hx ↦ by dsimp [h_tr]; rw [hg_supp M' x hx, min_eq_left hM_tr.le])
  have hae_step : ∀ᵐ M ∂(volume.restrict (box k' 3 b')),
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA (shearM M c))) (ν'_A (shearM M c))) ∂volume ≤
      ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * fam.Cmass * (2 * b) ^ (2 : ℕ)) *
        ∫⁻ x : E 3, ENNReal.ofReal (g M x - h_tr M x) ∂volume +
      ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
        ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume +
      ENNReal.ofReal fam.Cmass *
        ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∑' d : ℕ, supFiberL1 c (hBand (ν_h M) ((2 : ℝ)⁻¹ ^ (N₀ + d))) ∂volume := by
    filter_upwards [hae_g, hae_sing_Mc] with M ⟨hg1, hfHat⟩ hae_c
    have hPA_M_c : Continuous (PA M) := by
      unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin M).continuous_of_finiteDimensional.comp continuous_fst)
    let K_M : Set (E 3) := PA M '' (splitZ k' '' K)
    have hKM : IsCompact K_M := (fam.hK.image (splitZ k').continuous).image hPA_M_c
    have hνM_KM : ν_M M K_Mᶜ = 0 := by
      dsimp [ν_M]
      rw [Measure.map_apply hPA_M_c.measurable hKM.isClosed.measurableSet.compl,
        Measure.map_apply (splitZ k').continuous.measurable (hPA_M_c.measurable hKM.isClosed.measurableSet.compl)]
      exact measure_mono_null (show (splitZ k') ⁻¹' (PA M ⁻¹' K_Mᶜ) ⊆ Kᶜ from
        fun x hx hxK ↦ hx ⟨splitZ k' x, ⟨x, hxK, rfl⟩, rfl⟩) hμ'_suppK
    have hae_pw : ∀ᵐ c ∂(volume.restrict {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}),
        ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (μ'.map (PA (shearM M c))) (ν'_A (shearM M c))) ≤
        ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * fam.Cmass) *
          ∫⁻ x : E 3, ENNReal.ofReal (g M x - h_tr M x) ∂volume +
        ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
          ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume +
        ENNReal.ofReal fam.Cmass *
          ∑' d : ℕ, supFiberL1 c (hBand (ν_h M) ((2 : ℝ)⁻¹ ^ (N₀ + d))) := by
      filter_upwards [hae_c] with c hsing_c
      have hmap_eq : (ν_M M).map (projC c) = μ'.map (PA (shearM M c)) := by
        dsimp [ν_M]
        rw [Measure.map_map (continuous_projC c).measurable hPA_M_c.measurable,
          Measure.map_map ((continuous_projC c).measurable.comp hPA_M_c.measurable) (splitZ k').continuous.measurable]
        congr 1; funext x; exact projC_comp_PA_M M c x
      have hν'_sing : ν'_A (shearM M c)
          {y : E 2 | ∃ z₀ ∈ K_M, projC c z₀ = y ∧ ∀ z ∈ K_M, projC c z = y → z = z₀}ᶜ = 0 := by
        let A : Mat (k' + 1) 2 := shearM M c
        have hPA_A_c : Continuous (PA A) := by
          unfold PA; exact continuous_snd.sub
            ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
        have hsub_y : ∀ x ∈ sing A K,
            PA A x ∈ {y : E 2 | ∃ z₀ ∈ K_M, projC c z₀ = y ∧ ∀ z ∈ K_M, projC c z = y → z = z₀} := by
          intro x ⟨hxK, hx_sing⟩
          refine ⟨PA M (splitZ k' x), ⟨splitZ k' x, ⟨x, hxK, rfl⟩, rfl⟩, projC_comp_PA_M M c x, ?_⟩
          rintro _ ⟨_, ⟨w, hwK, rfl⟩, rfl⟩ hproj_eq
          rw [projC_comp_PA_M M c w] at hproj_eq
          rw [hx_sing w hwK hproj_eq]
        let S_sing : Set (E 2) :=
          {y : E 2 | ∃ z₀ ∈ K_M, projC c z₀ = y ∧ ∀ z ∈ K_M, projC c z = y → z = z₀}
        let BadPair (n : ℕ) : Set (Z (k' + 1) 2) :=
          Prod.fst '' ((K ×ˢ K) ∩ {p : Z (k' + 1) 2 × Z (k' + 1) 2 |
            (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖p.1 - p.2‖ ∧ PA A p.1 = PA A p.2})
        have hBad_comp : ∀ n : ℕ, IsCompact (BadPair n) := by
          intro n
          have hclosed : IsClosed {p : Z (k' + 1) 2 × Z (k' + 1) 2 |
              (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖p.1 - p.2‖ ∧ PA A p.1 = PA A p.2} :=
            (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm).inter
              (isClosed_eq (hPA_A_c.comp continuous_fst) (hPA_A_c.comp continuous_snd))
          exact ((fam.hK.prod fam.hK).inter_right hclosed).image continuous_fst
        let T_bad : Set (E 2) := (PA A '' K)ᶜ ∪ ⋃ n : ℕ, PA A '' BadPair n
        have hT_meas : MeasurableSet T_bad :=
          (fam.hK.image hPA_A_c).isClosed.measurableSet.compl.union
            (MeasurableSet.iUnion fun n ↦ ((hBad_comp n).image hPA_A_c).isClosed.measurableSet)
        have hS_compl_sub : S_singᶜ ⊆ T_bad := by
          intro y hy
          by_cases hyK : y ∈ PA A '' K
          · right
            rcases hyK with ⟨x, hxK, rfl⟩
            have hx_notsing : x ∉ sing A K := fun hs ↦ hy (hsub_y x hs)
            have hex : ∃ w ∈ K, PA A w = PA A x ∧ w ≠ x := by
              by_contra hall; push Not at hall
              exact hx_notsing ⟨hxK, fun w hwK hpw ↦ hall w hwK hpw⟩
            rcases hex with ⟨w, hwK, hpw, hne⟩
            have hpos : 0 < ‖x - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
            exact mem_iUnion.mpr ⟨n, x, ⟨(x, w), ⟨⟨hxK, hwK⟩, hn.le, hpw.symm⟩, rfl⟩, rfl⟩
          · exact Or.inl hyK
        have hpre_sub : PA A ⁻¹' T_bad ⊆ (sing A K)ᶜ := by
          rintro x (hxK | hxU) hxs
          · exact hxK ⟨x, hxs.1, rfl⟩
          · rcases mem_iUnion.mp hxU with ⟨n, u, ⟨⟨u', w⟩, ⟨⟨huK, hwK⟩, hdist, hpuw⟩, rfl⟩, hpxu⟩
            have hu_eq : u' = x := hxs.2 u' huK hpxu
            have hw_eq : w = x := hxs.2 w hwK (hpuw.symm.trans hpxu)
            rw [hu_eq, hw_eq, sub_self, norm_zero] at hdist
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
        have hmap_null : ν'_A A S_singᶜ ≤ fam.σ A (sing A K)ᶜ := by
          calc ν'_A A S_singᶜ ≤ ν'_A A T_bad := measure_mono hS_compl_sub
            _ ≤ (fam.σ A).map (PA A) T_bad := Measure.map_mono Measure.restrict_le_self hPA_A_c.measurable T_bad
            _ = fam.σ A (PA A ⁻¹' T_bad) := Measure.map_apply hPA_A_c.measurable hT_meas
            _ ≤ fam.σ A (sing A K)ᶜ := measure_mono hpre_sub
        exact le_antisymm (hmap_null.trans hsing_c.le) zero_le
      have hstep := gE_le_fourier_diff_add_tail (hg_meas.comp (measurable_const.prodMk measurable_id))
        (hg_nn M) hg1 hfHat hR₀ hM_tr (hg_supp M) hKM hνM_KM c (ν'_A (shearM M c)) hν'_sing hσ_r N₀
      rw [hmap_eq] at hstep
      refine hstep.trans (add_le_add (add_le_add ?_ le_rfl) ?_)
      · rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_left (mul_le_mul_right (hν'_mass _) _) _
      · exact mul_le_mul_left (hν'_mass _) _
    have hm_f2 : Measurable fun c : E 2 ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
          ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume := by
      refine measurable_const.mul (Measurable.lintegral_prod_right ?_)
      refine ENNReal.measurable_ofReal.comp (((hcf_nh_meas.comp (measurable_const.prodMk hlift_joint_m)).mul
        (hcf_out_meas.comp ((continuous_shearM.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))).mul
        hΔ_meas)
    have hm_f3 : Measurable fun c : E 2 ↦
        ENNReal.ofReal fam.Cmass * ∑' d : ℕ, supFiberL1 c (hBand (ν_h M) ((2 : ℝ)⁻¹ ^ (N₀ + d))) :=
      measurable_const.mul (measurable_tsum_ennreal_9b fun d ↦
        measurable_comp_prodMk_left_9b (hm_d_all d) M)
    have hstep1 := lintegral_mono_ae hae_pw
    have hadd1 := lintegral_add_right (μ := volume.restrict {c : E 2 | ∀ i : Fin 2, |c i| ≤ b})
      (fun c : E 2 ↦ ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * fam.Cmass) *
          ∫⁻ x : E 3, ENNReal.ofReal (g M x - h_tr M x) ∂volume +
        ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
          ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume) hm_f3
    have hadd2 := lintegral_add_right (μ := volume.restrict {c : E 2 | ∀ i : Fin 2, |c i| ≤ b})
      (fun _ : E 2 ↦ ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * fam.Cmass) *
          ∫⁻ x : E 3, ENNReal.ofReal (g M x - h_tr M x) ∂volume) hm_f2
    refine hstep1.trans ?_
    rw [hadd1, hadd2, setLIntegral_const, box2_vol_9b hb,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add (add_le_add (le_of_eq ?_) le_rfl) le_rfl
    rw [mul_right_comm, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) fam.hCmass.le)]
  have hm_M2 : Measurable fun M : Mat k' 3 ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
        ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (ν_h M) (liftC c ξ)‖ * ‖charFun (ν'_A (shearM M c)) ξ‖ *
            Δ_mult c ξ) ∂volume ∂volume := by
    have hm_inner : Measurable fun p : Mat k' 3 × E 2 ↦
        ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun (ν_h p.1) (liftC p.2 ξ)‖ * ‖charFun (ν'_A (shearM p.1 p.2)) ξ‖ *
          Δ_mult p.2 ξ) ∂volume :=
      Measurable.lintegral_prod_right' (ν := (volume : Measure (E 2)))
        (ENNReal.measurable_ofReal.comp
          (((hcf_nh_meas.comp ((measurable_fst.comp measurable_fst).prodMk
              (hlift_joint_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).mul
            (hcf_out_meas.comp ((continuous_shearM.measurable.comp measurable_fst).prodMk measurable_snd))).mul
            (hΔ_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    exact measurable_const.mul (hm_inner.lintegral_prod_right' (ν := (volume : Measure (E 2)).restrict {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}))
  have hm_M3 : Measurable fun M : Mat k' 3 ↦
      ENNReal.ofReal fam.Cmass *
        ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∑' d : ℕ, supFiberL1 c (hBand (ν_h M) ((2 : ℝ)⁻¹ ^ (N₀ + d))) ∂volume :=
    measurable_const.mul (Measurable.lintegral_prod_right' (measurable_tsum_ennreal_9b hm_d_all))
  refine (lintegral_mono_ae hae_step).trans ?_
  rw [lintegral_add_right _ hm_M3, lintegral_add_right _ hm_M2,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine add_le_add (add_le_add le_rfl le_rfl) (mul_le_mul_right (le_of_eq ?_) _)
  calc ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          ∑' d : ℕ, supFiberL1 c (hBand (ν_h M) ((2 : ℝ)⁻¹ ^ (N₀ + d))) ∂volume ∂volume
      = ∫⁻ M in box k' 3 b', ∑' d : ℕ, ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          supFiberL1 c (hBand (ν_h M) ((2 : ℝ)⁻¹ ^ (N₀ + d))) ∂volume ∂volume := by
        congr 1; ext M
        exact lintegral_tsum fun d ↦ ((hm_d_all d).comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∑' d : ℕ, ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          supFiberL1 c (hBand (ν_h M) ((2 : ℝ)⁻¹ ^ (N₀ + d))) ∂volume ∂volume :=
        lintegral_tsum fun d ↦ (hm_d_all d).lintegral_prod_right'.aemeasurable

end SingletonRect.MatchHelpers
