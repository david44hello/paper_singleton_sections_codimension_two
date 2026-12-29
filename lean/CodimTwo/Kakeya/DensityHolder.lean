-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.AnnulusGain
public import KPlaneVisibility.PermTransfer

/-!
# Proof of Theorem 1.3 (`kak:density`): Hölder projection density and fiber dimension in `ℝ⁶`

Formalizes the proof of Theorem 1.3 (`singleton_sections_codimension_two_v3.tex` lines 8955–9028)
from `lemma_kakang_annulus` and `kakang_weak`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace CodimTwo.Kakeya

open KPlane CodimTwo

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

private def dy (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

private lemma dy_pos (j : ℕ) : 0 < dy j := by
  unfold dy
  positivity

private lemma dy_le_one (j : ℕ) : dy j ≤ 1 := by
  unfold dy
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma dy_succ (j : ℕ) : dy (j + 1) = dy j / 2 := by
  unfold dy
  rw [pow_succ, div_eq_mul_inv]

private lemma dy_rpow (j : ℕ) (p : ℝ) :
    dy j ^ p = ((2 : ℝ)⁻¹ ^ p) ^ j := by
  unfold dy
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    mul_comm, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]

private lemma summable_dy {p : ℝ} (hp : 0 < p) :
    Summable (fun j : ℕ ↦ dy j ^ p) := by
  simp_rw [dy_rpow]
  exact summable_geometric_of_lt_one
    (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hp)

private def WeightedSummable (p : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → q < p → Summable (fun j ↦ dy j ^ (-q) * a j)

private lemma weightedSummable_zero {p : ℝ} {a : ℕ → ℝ}
    (hp : 0 < p) (ha : WeightedSummable p a) :
    Summable a := by
  simpa using ha 0 le_rfl hp

private lemma weightedSummable_bound {p : ℝ} {a : ℕ → ℝ}
    (ha : WeightedSummable p a) (ha0 : ∀ j, 0 ≤ a j)
    {q : ℝ} (hq : 0 ≤ q) (hqp : q < p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j, a j ≤ D * dy j ^ q := by
  have hs := ha q hq hqp
  have hn : ∀ j, 0 ≤ dy j ^ (-q) * a j :=
    fun j ↦ mul_nonneg (Real.rpow_nonneg (dy_pos j).le _) (ha0 j)
  refine ⟨∑' j, dy j ^ (-q) * a j, tsum_nonneg hn, ?_⟩
  intro j
  have h := hs.le_tsum j (fun i _ ↦ hn i)
  have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (dy_pos j).le q)
  calc
    a j = dy j ^ (-q) * a j * dy j ^ q := by
      rw [mul_right_comm, ← Real.rpow_add (dy_pos j)]
      simp
    _ ≤ _ := h'

private lemma ae_weightedSummable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : ℕ → Ω → ℝ) (ha : ∀ j, Measurable (a j))
    (ha0 : ∀ j x, 0 ≤ a j x)
    {p D : ℝ} (hp : 0 < p) (hD : 0 ≤ D)
    (hint : ∀ j, ∫⁻ x, ENNReal.ofReal (a j x) ∂μ ≤
      ENNReal.ofReal (D * dy j ^ p)) :
    ∀ᵐ x ∂μ, WeightedSummable p (fun j ↦ a j x) := by
  have hrat : ∀ q : ℚ, ∀ᵐ x ∂μ,
      0 ≤ (q : ℝ) → (q : ℝ) < p →
        Summable (fun j ↦ dy j ^ (-(q : ℝ)) * a j x) := by
    intro q
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) < p
    · let w : ℕ → Ω → ℝ≥0∞ := fun j x ↦
        ENNReal.ofReal (dy j ^ (-(q : ℝ)) * a j x)
      have hw : ∀ j, Measurable (w j) := by
        intro j
        exact (measurable_const.mul (ha j)).ennreal_ofReal
      have hwi : ∀ j, ∫⁻ x, w j x ∂μ ≤
          ENNReal.ofReal (D * dy j ^ (p - (q : ℝ))) := by
        intro j
        have hc : 0 ≤ dy j ^ (-(q : ℝ)) :=
          Real.rpow_nonneg (dy_pos j).le _
        have he : ∀ x, w j x =
            ENNReal.ofReal (dy j ^ (-(q : ℝ))) * ENNReal.ofReal (a j x) := by
          intro x
          exact ENNReal.ofReal_mul hc
        simp_rw [he]
        rw [lintegral_const_mul _ (ha j).ennreal_ofReal]
        refine (mul_le_mul_right (hint j) _).trans ?_
        rw [← ENNReal.ofReal_mul hc]
        apply le_of_eq
        congr 1
        rw [sub_eq_add_neg, Real.rpow_add (dy_pos j)]
        ring
      have hs : Summable (fun j ↦ D * dy j ^ (p - (q : ℝ))) :=
        (summable_dy (sub_pos.mpr hq.2)).mul_left D
      have hnt : (∫⁻ x, ∑' j, w j x ∂μ) ≠ ⊤ := by
        have hle : (∫⁻ x, ∑' j, w j x ∂μ) ≤
            ∑' j, ENNReal.ofReal (D * dy j ^ (p - (q : ℝ))) := by
          rw [lintegral_tsum (fun j ↦ (hw j).aemeasurable)]
          exact ENNReal.tsum_le_tsum hwi
        have hn : ∀ j, 0 ≤ D * dy j ^ (p - (q : ℝ)) :=
          fun j ↦ mul_nonneg hD (Real.rpow_nonneg (dy_pos j).le _)
        rw [← ENNReal.ofReal_tsum_of_nonneg hn hs] at hle
        exact ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
      have hmeas : Measurable (fun x ↦ ∑' j, w j x) := by
        simp_rw [ENNReal.tsum_eq_iSup_sum]
        apply Measurable.iSup
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using (measurable_const : Measurable (fun _ : Ω ↦ (0 : ℝ≥0∞)))
        | @insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          exact (hw i).add ih
      filter_upwards [ae_lt_top hmeas hnt] with x hx
      intro _ _
      have hn : ∀ j, 0 ≤ dy j ^ (-(q : ℝ)) * a j x :=
        fun j ↦ mul_nonneg (Real.rpow_nonneg (dy_pos j).le _) (ha0 j x)
      refine summable_of_sum_le hn (c := (∑' j, w j x).toReal) ?_
      intro n
      have hle : ∑ j ∈ n, w j x ≤ ∑' j, w j x :=
        ENNReal.sum_le_tsum n
      have hreal := ENNReal.toReal_mono hx.ne hle
      unfold w at hreal
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hn j),
        ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j _ ↦ hn j))] at hreal
      exact hreal
    · exact Eventually.of_forall fun _ h₁ h₂ ↦ False.elim (hq ⟨h₁, h₂⟩)
  filter_upwards [ae_all_iff.2 hrat] with x hx
  intro q hq hqp
  obtain ⟨r, hqr, hrp⟩ := exists_rat_btwn hqp
  have hs := hx r (hq.trans hqr.le) hrp
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (dy_pos j).le _) (ha0 j x)) ?_ hs
  intro j
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (dy_pos j) (dy_le_one j)
      (neg_le_neg hqr.le)) (ha0 j x)

private def Regular {X : Type*} [MetricSpace X] (f : X → ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 0.0003 →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y, |f x - f y| ≤ D * dist x y ^ γ

private lemma regular_continuous {X : Type*} [MetricSpace X] {f : X → ℝ}
    (hf : Regular f) : Continuous f := by
  obtain ⟨D, _, hD⟩ := hf 0.0001 (by norm_num) (by norm_num)
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hc : Continuous (fun y : X ↦ D * dist y x ^ (0.0001 : ℝ)) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
      (fun _ ↦ Or.inr (by norm_num)))
  have hzero : D * dist x x ^ (0.0001 : ℝ) < ε := by
    simpa [Real.zero_rpow (by norm_num : (0.0001 : ℝ) ≠ 0)] using hε
  have ho : IsOpen {y : X | D * dist y x ^ (0.0001 : ℝ) < ε} :=
    isOpen_lt hc continuous_const
  filter_upwards [ho.mem_nhds hzero] with y hy
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hD y x) hy

private lemma regular_holder {X : Type*} [MetricSpace X] {f : X → ℝ}
    (hf : Regular f) (γ : ℝ≥0) (hγ : 0 < (γ : ℝ))
    (hγ' : (γ : ℝ) < 0.0003) :
    ∃ D : ℝ≥0, HolderWith D γ f := by
  obtain ⟨D, hD, h⟩ := hf γ hγ hγ'
  let d : ℝ≥0 := ⟨D, hD⟩
  refine ⟨d, ?_⟩
  intro x y
  have he := ENNReal.ofReal_le_ofReal (h x y)
  rw [ENNReal.ofReal_mul hD,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ.le] at he
  have hd : ENNReal.ofReal D = (d : ℝ≥0∞) := by
    change ENNReal.ofReal (d : ℝ) = (d : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  rw [hd] at he
  rw [edist_dist, edist_dist, Real.dist_eq]
  exact he

private lemma regular_comp_mul
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : Y → ℝ} (hf : Regular f)
    (g : X → Y) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x y, dist (g x) (g y) ≤ L * dist x y)
    {c : ℝ} (hc : 0 ≤ c) :
    Regular (fun x ↦ c * f (g x)) := by
  intro γ hγ hγ'
  obtain ⟨D, hD, h⟩ := hf γ hγ hγ'
  refine ⟨c * D * L ^ γ, by positivity, ?_⟩
  intro x y
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  calc
    c * |f (g x) - f (g y)| ≤ c * (D * dist (g x) (g y) ^ γ) :=
      mul_le_mul_of_nonneg_left (h _ _) hc
    _ ≤ c * (D * (L * dist x y) ^ γ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (hg x y) hγ.le) hD) hc
    _ = c * D * L ^ γ * dist x y ^ γ := by
      rw [Real.mul_rpow hL dist_nonneg]
      ring

private lemma continuous_PA_dh (A : Mat 4 2) : Continuous (PA A) := by
  unfold PA
  exact continuous_snd.sub
    ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)

private lemma pass_integrable (α : Measure (E 2)) [IsFiniteMeasure α]
    {t : ℝ} (ht : 0 < t) (y : E 2) :
    Integrable (fun ξ : E 2 ↦ cutoff (t • ξ) *
      (charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) := by
  have hcont : Continuous (fun ξ : E 2 ↦ cutoff (t • ξ) *
      (charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re) := by
    have hc : Continuous (charFun α) := by fun_prop
    have hcut : Continuous (cutoff : E 2 → ℝ) := by
      unfold cutoff
      exact Real.smoothTransition.continuous.comp (by fun_prop)
    have hscale : Continuous (fun ξ : E 2 ↦ t • ξ) := by fun_prop
    have hexp : Continuous (fun ξ : E 2 ↦
        Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) := by
      fun_prop
    exact (hcut.comp hscale).mul (hc.mul hexp).re
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E 2) (2 / t))
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  have htξ : 2 < t * ‖ξ‖ := by
    rw [mul_comm]
    exact (div_lt_iff₀ ht).mp h
  have hz : cutoff (t • ξ) = 0 := by
    unfold cutoff
    apply Real.smoothTransition.zero_of_nonpos
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  change cutoff (t • ξ) *
    (charFun α ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re ≠ 0 at hξ
  exact hξ (by rw [hz, zero_mul])

private lemma pass_step (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (A : Mat 4 2) (j : ℕ) (y : E 2) :
    lowPass (dy (j + 1)) (μ.map (PA A)) y -
      lowPass (dy j) (μ.map (PA A)) y =
        annularField (dy (j + 1)) μ A y := by
  have he : ∀ ξ : E 2, (2 : ℝ) • (dy (j + 1) • ξ) = dy j • ξ := by
    intro ξ
    rw [smul_smul, dy_succ, show (2 : ℝ) * (dy j / 2) = dy j by ring]
  unfold lowPass annularField
  norm_num only [Nat.cast_ofNat]
  rw [← mul_sub, ← integral_sub
    (pass_integrable _ (dy_pos (j + 1)) y)
    (pass_integrable _ (dy_pos j) y)]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [psiDyadic, he, sub_mul]

private lemma pass_sum (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (A : Mat 4 2) (N : ℕ) (y : E 2) :
    lowPass (dy N) (μ.map (PA A)) y =
      lowPass 1 (μ.map (PA A)) y +
        ∑ j ∈ Finset.range N, annularField (dy (j + 1)) μ A y := by
  induction N with
  | zero => simp [dy]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    linarith [pass_step μ A N y]

private def AnnularEstimate (R b M B D : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι]
    (μi : ι → Measure (Z 4 2))
    (νi : ι → Kernel (Mat 4 2) (E 2))
    [∀ i, IsFiniteMeasure (μi i)]
    [∀ i, IsSFiniteKernel (νi i)],
    (∀ i, μi i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
    (Measure.sum μi) univ ≤ ENNReal.ofReal M →
    HasBallBound (Measure.sum μi) 3.498 B →
    (∀ A, A ∉ box 4 2 b → ∀ i, νi i A = 0) →
    (∀ A, (∑ i, νi i A univ) ≤ ENNReal.ofReal 1) →
    ∀ j : ℕ, 1 ≤ j →
      ∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
        ENNReal.ofReal |annularField (dy j) (μi i) A y| ∂(νi i A) ∂volume ≤
          ENNReal.ofReal (D * dy j ^ (0.0003 : ℝ))

private def WeakEstimate (b B D : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι]
    (μi : ι → Measure (Z 4 2))
    (νi : ι → Kernel (Mat 4 2) (E 2))
    [∀ i, IsFiniteMeasure (μi i)]
    [∀ i, IsSFiniteKernel (νi i)],
    (∀ i, μi i (Metric.closedBall (0 : Z 4 2) 1)ᶜ = 0) →
    HasBallBound (Measure.sum μi) 3.498 B →
    (∀ A, A ∉ box 4 2 b → ∀ i, νi i A = 0) →
    (∀ A, (∑ i, νi i A univ) ≤ ENNReal.ofReal 1) →
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      let m : ℝ := ((Measure.sum μi) univ).toReal
      let n : ℝ := (∫⁻ A in box 4 2 b, ∑ i, νi i A univ ∂volume).toReal
      ∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
        ENNReal.ofReal |annularField t (μi i) A y| ∂(νi i A) ∂volume ≤
          ENNReal.ofReal (D * n ^ (0.611 : ℝ) * (m + n) ^ (0.389 : ℝ) *
            t ^ (-(3.5 - (3.498 : ℝ)) / 2 - 0.00004))

private lemma obtain_estimates (hKM : KakeyaMaximal3D)
    {R b M B : ℝ} (hR : 1 ≤ R) (hb : 0 < b) (hM : 0 < M) (hB : 0 < B) :
    ∃ D W : ℝ, 0 < D ∧ 0 < W ∧
      AnnularEstimate R b M B D ∧ WeakEstimate b B W := by
  obtain ⟨D, hD, hAnn⟩ := lemma_kakang_annulus hKM hR hb hM hB
    (show (0 : ℝ) < 1 by norm_num)
    (show (3.498 : ℝ) ≤ 3.498 by norm_num)
    (show (3.498 : ℝ) < 3.5 by norm_num)
  obtain ⟨W, hW, hWeak⟩ := kakang_weak
    (show (1 : ℝ) ≤ 1 by norm_num) hb hB
    (show (0 : ℝ) < 1 by norm_num)
    (show (3.498 : ℝ) ≤ 3.498 by norm_num)
    (show (3.498 : ℝ) < 3.5 by norm_num)
    (show (0 : ℝ) < 0.00004 by norm_num)
  exact ⟨D, W, hD, hW, hAnn, hWeak⟩

private lemma measurableSet_box_dh (b : ℝ) : MeasurableSet (box 4 2 b) := by
  have he : box 4 2 b =
      ⋂ i : Fin 2, ⋂ j : Fin 4, {A : Mat 4 2 | |A i j| ≤ b} := by
    ext A
    simp only [box, mem_setOf_eq, mem_iInter]
  rw [he]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_le (by fun_prop) continuous_const).measurableSet

private def runningMax {X : Type*} (G : ℕ → X → ℝ≥0∞) :
    ℕ → X → ℝ≥0∞
  | 0 => G 0
  | n + 1 => fun x ↦ max (runningMax G n x) (G (n + 1) x)

private lemma runningMax_mono {X : Type*} (G : ℕ → X → ℝ≥0∞) :
    Monotone (runningMax G) := by
  apply monotone_nat_of_le_succ
  intro n x
  exact le_max_left _ _

private lemma runningMax_le_iSup {X : Type*} (G : ℕ → X → ℝ≥0∞)
    (n : ℕ) (x : X) :
    G n x ≤ ⨆ i, runningMax G i x := by
  refine le_iSup_of_le n ?_
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

private lemma dense_test_bound
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (F : X → E 2 → ℝ)
    (hcont : ∀ x, Continuous (F x))
    (hmeas : ∀ y, Measurable (fun x ↦ F x y))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (htest : ∀ g : X → E 2, Measurable g →
      (∫⁻ x, ENNReal.ofReal |F x (g x)| ∂ν) ≤ C) :
    ∃ a : X → ℝ, Measurable a ∧ (∀ x, 0 ≤ a x) ∧
      (∫⁻ x, ENNReal.ofReal (a x) ∂ν) ≤ C ∧
      ∀ᵐ x ∂ν, ∀ y, |F x y| ≤ a x := by
  classical
  let u := TopologicalSpace.denseSeq (E 2)
  let G : ℕ → X → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal |F x (u n)|
  have hG : ∀ n, Measurable (G n) :=
    fun n ↦ (hmeas (u n)).abs.ennreal_ofReal
  have hsel : ∀ n, Measurable (runningMax G n) ∧
      ∃ g : X → E 2, Measurable g ∧
        ∀ x, runningMax G n x = ENNReal.ofReal |F x (g x)| := by
    intro n
    induction n with
    | zero =>
      exact ⟨hG 0, fun _ ↦ u 0, measurable_const, fun _ ↦ rfl⟩
    | succ n ih =>
      obtain ⟨hm, g, hg, he⟩ := ih
      let S := {x | runningMax G n x ≤ G (n + 1) x}
      have hS : MeasurableSet S := measurableSet_le hm (hG _)
      refine ⟨hm.max (hG _), S.piecewise (fun _ ↦ u (n + 1)) g,
        measurable_const.piecewise hS hg, ?_⟩
      intro x
      by_cases hx : x ∈ S
      · have hx' : runningMax G n x ≤ G (n + 1) x := hx
        change max (runningMax G n x) (G (n + 1) x) = _
        rw [max_eq_right hx']
        simp only [Set.piecewise, if_pos hx, G]
      · have hx' : G (n + 1) x ≤ runningMax G n x := le_of_not_ge hx
        change max (runningMax G n x) (G (n + 1) x) = _
        rw [max_eq_left hx']
        simpa only [Set.piecewise, if_neg hx] using he x
  let H : X → ℝ≥0∞ := fun x ↦ ⨆ n, runningMax G n x
  have hH : Measurable H := Measurable.iSup fun n ↦ (hsel n).1
  have hI : (∫⁻ x, H x ∂ν) ≤ C := by
    unfold H
    rw [lintegral_iSup (fun n ↦ (hsel n).1) (runningMax_mono G)]
    apply iSup_le
    intro n
    obtain ⟨g, hg, he⟩ := (hsel n).2
    simp_rw [he]
    exact htest g hg
  have hfin : ∀ᵐ x ∂ν, H x < ⊤ :=
    ae_lt_top hH (ne_of_lt (lt_of_le_of_lt hI (lt_top_iff_ne_top.mpr hC)))
  refine ⟨fun x ↦ (H x).toReal, hH.ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg, ?_, ?_⟩
  · refine (lintegral_mono ?_).trans hI
    intro x
    exact ENNReal.ofReal_toReal_le
  · filter_upwards [hfin] with x hx
    have hsub : range u ⊆ {y | |F x y| ≤ (H x).toReal} := by
      rintro _ ⟨n, rfl⟩
      have hle : ENNReal.ofReal |F x (u n)| ≤ H x :=
        runningMax_le_iSup G n x
      have hr := ENNReal.toReal_mono hx.ne hle
      rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hr
      exact hr
    have hclosed : IsClosed {y | |F x y| ≤ (H x).toReal} :=
      isClosed_le (hcont x).abs continuous_const
    intro y
    exact closure_minimal hsub hclosed
      (TopologicalSpace.denseRange_denseSeq (E 2) y)

private lemma continuous_annular_point
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] (A : Mat 4 2) (j : ℕ) :
    Continuous (annularField (dy (j + 1)) μ A) := by
  obtain ⟨_, _, hs⟩ := lowPass_smooth 2 0
  have he : annularField (dy (j + 1)) μ A =
      fun y ↦ lowPass (dy (j + 1)) (μ.map (PA A)) y -
        lowPass (dy j) (μ.map (PA A)) y :=
    funext fun y ↦ (pass_step μ A j y).symm
  rw [he]
  exact (hs _ _ (dy_pos _)).1.continuous.sub
    (hs _ _ (dy_pos _)).1.continuous

private lemma continuous_PA_joint_dh :
    Continuous (fun p : Mat 4 2 × Z 4 2 ↦ PA p.1 p.2) := by
  unfold PA
  refine continuous_snd.snd.sub ?_
  change Continuous (fun p : Mat 4 2 × Z 4 2 ↦
    (WithLp.toLp 2 (fun i : Fin 2 ↦
      ∑ j : Fin 4, p.1 i j * p.2.1 j) : E 2))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fun_prop

private lemma measurable_charFun_PA_dh
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] :
    Measurable (fun p : Mat 4 2 × E 2 ↦
      charFun (μ.map (PA p.1)) p.2) := by
  let χ : E 2 × E 2 → ℂ := fun q ↦
    Complex.exp ((inner ℝ q.1 q.2 : ℝ) * Complex.I)
  have hχ : Continuous χ := by
    unfold χ
    fun_prop
  let G : (Mat 4 2 × E 2) × Z 4 2 → ℂ :=
    fun q ↦ χ (PA q.1.1 q.2, q.1.2)
  have hG : Continuous G :=
    hχ.comp ((continuous_PA_joint_dh.comp
      (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)
  have he : (fun p : Mat 4 2 × E 2 ↦ charFun (μ.map (PA p.1)) p.2) =
      fun p ↦ ∫ z, G (p, z) ∂μ := by
    funext p
    have hc : Continuous (fun x : E 2 ↦ χ (x, p.2)) :=
      hχ.comp (continuous_id.prodMk continuous_const)
    exact integral_map (continuous_PA_dh p.1).aemeasurable
      hc.aestronglyMeasurable
  rw [he]
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

private lemma measurable_annular_point
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] (t : ℝ) (y : E 2) :
    Measurable (fun A : Mat 4 2 ↦ annularField t μ A y) := by
  have hc : Continuous (cutoff : E 2 → ℝ) := by
    unfold cutoff
    exact Real.smoothTransition.continuous.comp (by fun_prop)
  have hψ : Continuous (fun p : Mat 4 2 × E 2 ↦ psiDyadic (t • p.2)) := by
    unfold psiDyadic
    exact (hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))
  have he : Continuous (fun p : Mat 4 2 × E 2 ↦
      Complex.exp (-(inner ℝ y p.2 : ℝ) * Complex.I)) := by
    fun_prop
  let G : Mat 4 2 × E 2 → ℝ := fun p ↦ psiDyadic (t • p.2) *
    (charFun (μ.map (PA p.1)) p.2 *
      Complex.exp (-(inner ℝ y p.2 : ℝ) * Complex.I)).re
  have hG : Measurable G :=
    hψ.measurable.mul ((measurable_charFun_PA_dh μ).mul he.measurable).re
  exact measurable_const.mul
    (hG.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (E 2)))).measurable

private lemma annular_single_test
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    {R b M B D : ℝ} (hAnn : AnnularEstimate R b M B D)
    (hsupp : μ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0)
    (hmass : μ univ ≤ ENNReal.ofReal M)
    (hball : HasBallBound μ 3.498 B)
    (j : ℕ) (g : Mat 4 2 → E 2) (hg : Measurable g) :
    (∫⁻ A in box 4 2 b, ENNReal.ofReal
      |annularField (dy (j + 1)) μ A (g A)|) ≤
        ENNReal.ofReal (D * dy (j + 1) ^ (0.0003 : ℝ)) := by
  classical
  let S := box 4 2 b
  have hS : MeasurableSet S := measurableSet_box_dh b
  let κ := Kernel.deterministic g hg
  let ν : Kernel (Mat 4 2) (E 2) :=
    ⟨S.piecewise (fun A ↦ κ A) (fun _ ↦ 0),
      κ.measurable.piecewise hS measurable_const⟩
  have hνin : ∀ A ∈ S, ν A = Measure.dirac (g A) := by
    intro A hA
    change (if A ∈ S then κ A else 0) = κ A
    exact if_pos hA
  have hνout : ∀ A ∉ S, ν A = 0 := by
    intro A hA
    change (if A ∈ S then κ A else 0) = 0
    exact if_neg hA
  have hνmass : ∀ A, ν A univ ≤ 1 := by
    intro A
    by_cases hA : A ∈ S
    · rw [hνin A hA]
      simp
    · rw [hνout A hA]
      simp
  letI : IsFiniteKernel ν := by
    constructor
    exact ⟨1, by simp, hνmass⟩
  have hsum : Measure.sum (fun _ : Unit ↦ μ) = μ := by
    ext s hs
    rw [Measure.sum_apply _ hs]
    simp
  have hh := hAnn (fun _ : Unit ↦ μ) (fun _ : Unit ↦ ν)
    (fun _ ↦ hsupp) (by rw [hsum]; exact hmass)
    (by rw [hsum]; exact hball)
    (fun A hA _ ↦ hνout A hA)
    (fun A ↦ by simpa using hνmass A)
    (j + 1) (by omega)
  simp only [Fintype.sum_unique] at hh
  refine le_trans ?_ hh
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with A hA
  rw [hνin A hA, lintegral_dirac]

private lemma annular_maximal
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    {R b M B D : ℝ} (hR : 1 ≤ R) (hb : 0 < b)
    (hD : 0 < D) (hAnn : AnnularEstimate R b M B D)
    (hsupp : μ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0)
    (hmass : μ univ ≤ ENNReal.ofReal M)
    (hball : HasBallBound μ 3.498 B) :
    ∃ a : ℕ → Mat 4 2 → ℝ,
      (∀ j, Measurable (a j)) ∧
      (∀ j A, 0 ≤ a j A) ∧
      (∀ j, ∫⁻ A in box 4 2 b, ENNReal.ofReal (a j A) ≤
        ENNReal.ofReal (D * dy j ^ (0.0003 : ℝ))) ∧
      (∀ᵐ A ∂volume.restrict (box 4 2 b),
        ∀ j y, |annularField (dy (j + 1)) μ A y| ≤ a j A) := by
  have hsingle : ∀ j : ℕ, ∃ a : Mat 4 2 → ℝ,
      Measurable a ∧ (∀ A, 0 ≤ a A) ∧
      (∫⁻ A in box 4 2 b, ENNReal.ofReal (a A)) ≤
        ENNReal.ofReal (D * dy j ^ (0.0003 : ℝ)) ∧
      ∀ᵐ A ∂volume.restrict (box 4 2 b),
        ∀ y, |annularField (dy (j + 1)) μ A y| ≤ a A := by
    intro j
    refine dense_test_bound (volume.restrict (box 4 2 b))
      (fun A y ↦ annularField (dy (j + 1)) μ A y)
      (fun A ↦ continuous_annular_point μ A j)
      (fun y ↦ measurable_annular_point μ _ y) ENNReal.ofReal_ne_top ?_
    intro g hg
    refine (annular_single_test μ hAnn hsupp hmass hball j g hg).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Real.rpow_le_rpow (dy_pos _).le _ (by norm_num)
    rw [dy_succ]
    linarith [dy_pos j]
  choose a ha ha0 hint hmax using hsingle
  exact ⟨a, ha, ha0, hint, ae_all_iff.2 hmax⟩

private def dhDelta (v : E 2) (f : E 2 → ℝ) (x : E 2) : ℝ :=
  f x - (f (x + v) + f (x - v)) / 2

private def dhControl (t : ℝ) (f : E 2 → ℝ) : Prop :=
  ∃ C : ℝ, ∀ v : E 2, ‖v‖ ≤ t / 4 →
    ∃ g : ℕ → E 2 → ℝ, g 0 = f ∧
      (∀ n, g (n + 1) = dhDelta v (g n)) ∧
      ∀ n x, |g n x| ≤ C

private lemma dh_convex_drop (s : ℕ → ℝ) (C : ℝ)
    (hb : ∀ n, s n ≤ C)
    (hc : ∀ n, 2 * s (n + 1) ≤ s n + s (n + 2)) :
    s 2 ≤ s 1 := by
  by_contra! h
  have hd : ∀ n : ℕ, s 2 - s 1 ≤ s (n + 2) - s (n + 1) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hh := hc (n + 1)
      change 2 * s (n + 2) ≤ s (n + 1) + s (n + 3) at hh
      change s 2 - s 1 ≤ s (n + 3) - s (n + 2)
      linarith
  have hl : ∀ n : ℕ, s 1 + (n : ℝ) * (s 2 - s 1) ≤ s (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      change s 1 + ((n : ℝ) + 1) * (s 2 - s 1) ≤ s (n + 2)
      linarith [hd n]
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - s 1) / (s 2 - s 1))
  have hp := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  linarith [hl n, hb (n + 1)]

private lemma dh_delta_bound {f : E 2 → ℝ} {a : ℝ}
    (hf : ∀ x, |f x| ≤ a) (v x : E 2) :
    |dhDelta v f x| ≤ 2 * a := by
  unfold dhDelta
  have h₁ := abs_le.mp (hf x)
  have h₂ := abs_le.mp (hf (x + v))
  have h₃ := abs_le.mp (hf (x - v))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma dh_delta_contract {t : ℝ} {f : E 2 → ℝ}
    (hf : dhControl t f) (v : E 2) (hv : ‖v‖ ≤ t / 4)
    {b : ℝ} (hb : ∀ x, |dhDelta (v + v) f x| ≤ b) :
    ∀ x, |dhDelta v f x| ≤ b / 2 := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨g, hg, hrec, hbd⟩ := hC v hv
  let s : ℕ → ℝ := fun n ↦ sSup (range (fun x ↦ |g n x|))
  have hs : ∀ n x, |g n x| ≤ s n := by
    intro n x
    exact le_csSup (show BddAbove (range (fun y ↦ |g n y|)) from
      ⟨C, by rintro _ ⟨y, rfl⟩; exact hbd n y⟩) ⟨x, rfl⟩
  have hsC : ∀ n, s n ≤ C := by
    intro n
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x, rfl⟩
    exact hbd n x
  have hid : ∀ n x, 2 * g (n + 1) x =
      dhDelta (v + v) (g n) x / 2 + g (n + 2) x := by
    intro n x
    change 2 * g (n + 1) x =
      dhDelta (v + v) (g n) x / 2 + g (n + 1 + 1) x
    rw [hrec (n + 1), hrec n]
    simp only [dhDelta, add_sub_cancel_right, sub_add_cancel,
      show x + v + v = x + (v + v) by abel,
      show x - v - v = x - (v + v) by abel]
    ring
  have hstep : ∀ n d, (∀ x, |dhDelta (v + v) (g n) x| ≤ d) →
      2 * s (n + 1) ≤ d / 2 + s (n + 2) := by
    intro n d hd
    have hle : s (n + 1) ≤ (d / 2 + s (n + 2)) / 2 := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨x, rfl⟩
      have h₁ := abs_le.mp (hd x)
      have h₂ := abs_le.mp (hs (n + 2) x)
      have h₃ := hid n x
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hconv : ∀ n, 2 * s (n + 1) ≤ s n + s (n + 2) := by
    intro n
    have h := hstep n (2 * s n) (dh_delta_bound (hs n) (v + v))
    linarith
  have hdrop := dh_convex_drop s C hsC hconv
  have hfirst := hstep 0 b (by rw [hg]; exact hb)
  have h1 : s 1 ≤ b / 2 := by
    change 2 * s 1 ≤ b / 2 + s 2 at hfirst
    linarith
  intro x
  have h := (hs 1 x).trans h1
  change |g (0 + 1) x| ≤ b / 2 at h
  rwa [hrec 0, hg] at h

private lemma dh_control_holder {t : ℝ} (ht : 0 < t)
    {f : E 2 → ℝ} (hf : dhControl t f)
    {a : ℝ} (ha : 0 ≤ a) (hfa : ∀ x, |f x| ≤ a)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2) :
    ∀ x y, |f x - f y| ≤ 64 * (t ^ (-γ) * a) * dist x y ^ γ := by
  let r : E 2 → ℝ := fun v ↦ (‖v‖ / t) ^ γ
  have hr : ∀ v, 0 ≤ r v :=
    fun v ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) ht.le) _
  have hpow : (2 : ℝ) ^ γ ≤ 3 / 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (show γ + γ ≤ 1 by linarith)
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at h
    nlinarith
  have hlarge : ∀ v : E 2, t / 4 ≤ ‖v‖ →
      (∀ x, |dhDelta v f x| ≤ 8 * (a * r v)) ∧
      (∀ x, |f (x + v) - f x| ≤ 64 * (a * r v)) := by
    intro v hv
    have hl : 1 / 4 ≤ r v := by
      calc
        (1 : ℝ) / 4 = (1 / 4 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ (1 / 4 : ℝ) ^ γ :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
            (by linarith)
        _ ≤ _ := Real.rpow_le_rpow (by norm_num)
          ((le_div_iff₀ ht).mpr (by linarith)) hγ.le
    have hmul := mul_le_mul_of_nonneg_left hl ha
    constructor
    · intro x
      exact (dh_delta_bound hfa v x).trans (by linarith)
    · intro x
      have h₁ := abs_le.mp (hfa (x + v))
      have h₂ := abs_le.mp (hfa x)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmain : ∀ n : ℕ, ∀ v : E 2, t / 4 ≤ (2 : ℝ) ^ n * ‖v‖ →
      (∀ x, |dhDelta v f x| ≤ 8 * (a * r v)) ∧
      (∀ x, |f (x + v) - f x| ≤ 64 * (a * r v)) := by
    intro n
    induction n with
    | zero =>
      intro v h
      exact hlarge v (by simpa using h)
    | succ n ih =>
      intro v h
      rcases le_total (t / 4) ‖v‖ with hv | hv
      · exact hlarge v hv
      have he : ‖v + v‖ = 2 * ‖v‖ := by
        rw [← two_smul ℝ v, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [pow_succ, mul_assoc, ← he] at h
      obtain ⟨h₂, h₁⟩ := ih (v + v) h
      have hr2 : r (v + v) ≤ 3 / 2 * r v := by
        unfold r
        rw [he, mul_div_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (div_nonneg (norm_nonneg _) ht.le)]
        exact mul_le_mul_of_nonneg_right hpow (hr v)
      have hm := mul_le_mul_of_nonneg_left hr2 ha
      have hn := mul_nonneg ha (hr v)
      have hd : ∀ x, |dhDelta v f x| ≤ 8 * (a * r v) := by
        intro x
        exact (dh_delta_contract hf v hv h₂ x).trans (by linarith)
      refine ⟨hd, ?_⟩
      intro x
      have hid : f (x + v) - f x =
          (f (x + (v + v)) - f x) / 2 + dhDelta v f (x + v) := by
        unfold dhDelta
        rw [add_sub_cancel_right, add_assoc]
        ring
      have hu := abs_le.mp (h₁ x)
      have hw := abs_le.mp (hd (x + v))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hγ.ne']
  have hv : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / 4 / ‖x - y‖)
    (by norm_num : (1 : ℝ) < 2)
  have hh := (hmain n (x - y) ((div_lt_iff₀ hv).mp hn).le).2 y
  rw [show y + (x - y) = x by abel] at hh
  refine hh.trans (le_of_eq ?_)
  unfold r
  rw [dist_eq_norm, Real.div_rpow (norm_nonneg _) ht.le,
    Real.rpow_neg ht.le, div_eq_mul_inv]
  ring

private def dhOsc (x ξ : E 2) : ℂ :=
  Complex.exp (-(inner ℝ x ξ : ℝ) * Complex.I)

private lemma dh_osc_delta (z : ℂ) (x v ξ : E 2) :
    (1 - Real.cos (inner ℝ v ξ)) * (z * dhOsc x ξ).re =
      (z * dhOsc x ξ).re -
        ((z * dhOsc (x + v) ξ).re + (z * dhOsc (x - v) ξ).re) / 2 := by
  have ha : dhOsc (x + v) ξ = dhOsc x ξ *
      Complex.exp (-(inner ℝ v ξ : ℝ) * Complex.I) := by
    unfold dhOsc
    rw [← Complex.exp_add, inner_add_left]
    congr 1
    push_cast
    ring
  have hs : dhOsc (x - v) ξ = dhOsc x ξ *
      Complex.exp ((inner ℝ v ξ : ℝ) * Complex.I) := by
    unfold dhOsc
    rw [← Complex.exp_add, inner_sub_left]
    congr 1
    push_cast
    ring
  rw [ha, hs, ← mul_assoc z, ← mul_assoc z]
  simp only [Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma dh_symbol_control
    (α : Measure (E 2)) [IsFiniteMeasure α]
    {t : ℝ} (ht : 0 < t) (m : E 2 → ℝ) (hm : Continuous m)
    (hs : ∀ ξ, 4 < t * ‖ξ‖ → m ξ = 0) (c : ℝ) :
    dhControl t (fun x ↦ c * ∫ ξ : E 2, m ξ *
      (charFun α ξ * dhOsc x ξ).re) := by
  let w : E 2 → ℂ := fun ξ ↦ ((c * m ξ : ℝ) : ℂ) * charFun α ξ
  have hw : Continuous w := by
    unfold w
    fun_prop
  have hwz : ∀ ξ, 4 < t * ‖ξ‖ → w ξ = 0 := by
    intro ξ hξ
    simp [w, hs ξ hξ]
  have hwi : Integrable w := by
    apply hw.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E 2) (4 / t))
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    apply hξ
    apply hwz
    rw [mul_comm]
    exact (div_lt_iff₀ ht).mp h
  refine ⟨∫ ξ, ‖w ξ‖, ?_⟩
  intro v hv
  let q : E 2 → ℝ := fun ξ ↦ 1 - Real.cos (inner ℝ v ξ)
  let G : ℕ → E 2 → E 2 → ℝ := fun n x ξ ↦
    q ξ ^ n * (w ξ * dhOsc x ξ).re
  let g : ℕ → E 2 → ℝ := fun n x ↦ ∫ ξ, G n x ξ
  have hG : ∀ n x ξ, ‖G n x ξ‖ ≤ ‖w ξ‖ := by
    intro n x ξ
    by_cases hz : w ξ = 0
    · simp [G, hz]
    have hξ : t * ‖ξ‖ ≤ 4 := le_of_not_gt (fun h ↦ hz (hwz ξ h))
    have hi : |inner ℝ v ξ| ≤ 1 := by
      refine (abs_real_inner_le_norm v ξ).trans ?_
      have h := mul_le_mul_of_nonneg_right hv (norm_nonneg ξ)
      linarith
    have hc : 0 ≤ Real.cos (inner ℝ v ξ) := by
      apply Real.cos_nonneg_of_mem_Icc
      have h := abs_le.mp hi
      constructor <;> linarith [Real.pi_gt_three]
    have hq0 : 0 ≤ q ξ := sub_nonneg.mpr (Real.cos_le_one _)
    have hq1 : q ξ ≤ 1 := sub_le_self _ hc
    have ho : ‖dhOsc x ξ‖ = 1 := by
      simp [dhOsc, Complex.norm_exp]
    unfold G
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 n)]
    calc
      _ ≤ 1 * ‖w ξ * dhOsc x ξ‖ :=
        mul_le_mul (pow_le_one₀ hq0 hq1) (Complex.abs_re_le_norm _)
          (abs_nonneg _) zero_le_one
      _ = ‖w ξ‖ := by rw [norm_mul, ho, mul_one, one_mul]
  have hI : ∀ n x, Integrable (G n x) := by
    intro n x
    have hc : Continuous (G n x) := by
      unfold G q dhOsc
      fun_prop
    exact hwi.norm.mono' hc.aestronglyMeasurable
      (Eventually.of_forall (hG n x))
  refine ⟨g, ?_, ?_, ?_⟩
  · funext x
    unfold g
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [G, pow_zero, one_mul, w, mul_assoc, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · intro n
    funext x
    unfold dhDelta g
    have havg_int : Integrable (fun ξ : E 2 ↦ (G n (x + v) ξ + G n (x - v) ξ) / 2) :=
      ((hI n (x + v)).add (hI n (x - v))).div_const 2
    rw [← integral_add (hI n (x + v)) (hI n (x - v)),
      ← integral_div, ← integral_sub (hI n x) havg_int]
    apply integral_congr_ae
    filter_upwards with ξ
    have he : q ξ * (w ξ * dhOsc x ξ).re =
        (w ξ * dhOsc x ξ).re -
          ((w ξ * dhOsc (x + v) ξ).re + (w ξ * dhOsc (x - v) ξ).re) / 2 :=
      dh_osc_delta (w ξ) x v ξ
    unfold G
    rw [pow_succ, mul_assoc, he]
    ring
  · intro n x
    unfold g
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (hI n x).norm hwi.norm (hG n x))

private lemma dh_pass_control (α : Measure (E 2)) [IsFiniteMeasure α]
    {t : ℝ} (ht : 0 < t) : dhControl t (lowPass t α) := by
  have hc : Continuous (cutoff : E 2 → ℝ) := by
    unfold cutoff
    exact Real.smoothTransition.continuous.comp (by fun_prop)
  have hs : ∀ ξ : E 2, 4 < t * ‖ξ‖ → cutoff (t • ξ) = 0 := by
    intro ξ hξ
    unfold cutoff
    apply Real.smoothTransition.zero_of_nonpos
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  exact dh_symbol_control α ht (fun ξ ↦ cutoff (t • ξ))
    (hc.comp (by fun_prop)) hs ((2 * Real.pi) ^ (-((2 : ℕ) : ℝ)))

private lemma dh_annular_control
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] (A : Mat 4 2) (j : ℕ) :
    dhControl (dy j) (annularField (dy (j + 1)) μ A) := by
  have hc : Continuous (cutoff : E 2 → ℝ) := by
    unfold cutoff
    exact Real.smoothTransition.continuous.comp (by fun_prop)
  have hm : Continuous (fun ξ : E 2 ↦ psiDyadic (dy (j + 1) • ξ)) := by
    unfold psiDyadic
    exact (hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))
  have hs : ∀ ξ : E 2, 4 < dy j * ‖ξ‖ →
      psiDyadic (dy (j + 1) • ξ) = 0 := by
    intro ξ hξ
    apply psiDyadic_eq_zero_of_sqrt_two_le_norm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (dy_pos _), dy_succ]
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  exact dh_symbol_control (μ.map (PA A)) (dy_pos j)
    (fun ξ ↦ psiDyadic (dy (j + 1) • ξ)) hm hs
    ((2 * Real.pi) ^ (-(2 : ℝ)))

private lemma bernstein_annular
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] (A : Mat 4 2)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 0.0003) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ x y, |lowPass 1 (μ.map (PA A)) x - lowPass 1 (μ.map (PA A)) y| ≤
        L * dist x y ^ γ) ∧
      ∀ (j : ℕ) (a : ℝ), 0 ≤ a →
        (∀ y, |annularField (dy (j + 1)) μ A y| ≤ a) →
        ∀ x y,
          |annularField (dy (j + 1)) μ A x - annularField (dy (j + 1)) μ A y| ≤
            L * (dy j ^ (-γ) * a) * dist x y ^ γ := by
  let α := μ.map (PA A)
  have hp := dh_pass_control α (show (0 : ℝ) < 1 by norm_num)
  have hhalf : γ ≤ 1 / 2 := by linarith
  have hbd : ∃ a : ℝ, 0 ≤ a ∧ ∀ x, |lowPass 1 α x| ≤ a := by
    obtain ⟨C, hC⟩ := hp
    obtain ⟨g, hg, _, hbound⟩ := hC 0 (by norm_num)
    have h : ∀ x, |lowPass 1 α x| ≤ C := by
      intro x
      rw [← hg]
      exact hbound 0 x
    exact ⟨C, (abs_nonneg _).trans (h 0), h⟩
  obtain ⟨a, ha, hfa⟩ := hbd
  refine ⟨64 * (a + 1), by positivity, ?_, ?_⟩
  · intro x y
    have h := dh_control_holder (by norm_num : (0 : ℝ) < 1) hp ha hfa
      hγ hhalf x y
    rw [Real.one_rpow, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg dist_nonneg _))
  · intro j b hb hfb x y
    have h := dh_control_holder (dy_pos j) (dh_annular_control μ A j)
      hb hfb hγ hhalf x y
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (Real.rpow_nonneg (dy_pos j).le _) hb))
      (Real.rpow_nonneg dist_nonneg _)

private lemma dh_continuous_cutoff : Continuous (cutoff : E 2 → ℝ) := by
  unfold cutoff
  exact Real.smoothTransition.continuous.comp (by fun_prop)

private lemma dh_cutoff_zero (x : E 2) (hx : 2 < ‖x‖) : cutoff x = 0 := by
  unfold cutoff
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

private lemma dh_cutoff_zero_point : cutoff (0 : E 2) = 1 := by
  unfold cutoff
  apply Real.smoothTransition.one_of_one_le
  norm_num

private lemma dh_cutoff_integrable : Integrable (cutoff : E 2 → ℝ) := by
  apply dh_continuous_cutoff.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E 2) 2)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (dh_cutoff_zero x h)

private lemma dh_integral_pos {g : E 2 → ℝ}
    (hc : Continuous g) (hi : Integrable g)
    (hn : ∀ x, 0 ≤ g x) (y : E 2) (hy : 0 < g y) :
    0 < ∫ x, g x := by
  rw [integral_pos_iff_support_of_nonneg hn hi]
  have ho : IsOpen (Function.support g) :=
    isOpen_ne_fun hc continuous_const
  exact ho.measure_pos volume ⟨y, hy.ne'⟩

private lemma dh_cutoff_integral_pos : 0 < ∫ x : E 2, cutoff x := by
  refine dh_integral_pos dh_continuous_cutoff dh_cutoff_integrable
    (fun x ↦ ?_) 0 ?_
  · unfold cutoff
    apply Real.smoothTransition.nonneg
  · rw [dh_cutoff_zero_point]
    norm_num

private lemma dh_bump_continuous (r : ℝ) : Continuous (bump r : E 2 → ℝ) := by
  unfold bump
  exact (continuous_const.mul
    (dh_continuous_cutoff.comp (by fun_prop))).div_const _

private lemma dh_bump_nonneg {r : ℝ} (hr : 0 < r) (x : E 2) :
    0 ≤ bump r x := by
  unfold bump
  have h : 0 ≤ cutoff (r⁻¹ • x) := by
    unfold cutoff
    apply Real.smoothTransition.nonneg
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) h)
    dh_cutoff_integral_pos.le

private lemma dh_bump_pos {r : ℝ} (hr : 0 < r) :
    0 < bump r (0 : E 2) := by
  unfold bump
  rw [smul_zero, dh_cutoff_zero_point, mul_one]
  exact div_pos (Real.rpow_pos_of_pos hr _) dh_cutoff_integral_pos

private lemma dh_bump_zero {r : ℝ} (hr : 0 < r)
    {x : E 2} (hx : 2 * r < ‖x‖) : bump r x = 0 := by
  have hz : cutoff (r⁻¹ • x) = 0 := by
    apply dh_cutoff_zero
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_eq_div]
    exact (lt_div_iff₀ hr).mpr hx
  unfold bump
  rw [hz, mul_zero, zero_div]

private lemma dh_bump_mul_integrable {r : ℝ} (hr : 0 < r)
    (y : E 2) {g : E 2 → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ bump r (y - x) * g x) := by
  have hc : Continuous (fun x : E 2 ↦ bump r (y - x) * g x) :=
    ((dh_bump_continuous r).comp (continuous_const.sub continuous_id)).mul hg
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall y (2 * r))
  intro x hx
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  by_contra! h
  change bump r (y - x) * g x ≠ 0 at hx
  exact hx (by rw [dh_bump_zero hr h, zero_mul])

private lemma dh_moll_limit
    (α : Measure (E 2)) [IsFiniteMeasure α]
    (f : E 2 → ℝ)
    (hlim : ∀ y, Tendsto (fun N : ℕ ↦ lowPass (dy N) α y) atTop (𝓝 (f y)))
    (hbd : ∃ D : ℝ, ∀ N y, |lowPass (dy N) α y - lowPass 1 α y| ≤ D)
    {r : ℝ} (hr : 0 < r) (y : E 2) :
    Tendsto (fun N : ℕ ↦ moll r (lowPass (dy N) α) y)
      atTop (𝓝 (moll r f y)) := by
  obtain ⟨D, hD⟩ := hbd
  obtain ⟨_, _, hs⟩ := lowPass_smooth 2 0
  have hc : ∀ t : ℝ, 0 < t → Continuous (lowPass t α) :=
    fun t ht ↦ (hs α t ht).1.continuous
  have hb : Continuous (fun x : E 2 ↦ bump r (y - x)) :=
    (dh_bump_continuous r).comp (continuous_const.sub continuous_id)
  unfold moll
  apply tendsto_integral_of_dominated_convergence
    (fun x : E 2 ↦ bump r (y - x) * (D + |lowPass 1 α x|))
  · intro N
    exact (hb.mul (hc _ (dy_pos N))).aestronglyMeasurable
  · exact dh_bump_mul_integrable hr y
      (continuous_const.add (hc 1 (by norm_num)).abs)
  · intro N
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dh_bump_nonneg hr _)]
    apply mul_le_mul_of_nonneg_left _ (dh_bump_nonneg hr _)
    calc
      |lowPass (dy N) α x| =
          |lowPass (dy N) α x - lowPass 1 α x + lowPass 1 α x| := by
        rw [sub_add_cancel]
      _ ≤ |lowPass (dy N) α x - lowPass 1 α x| + |lowPass 1 α x| :=
        abs_add_le _ _
      _ ≤ _ := add_le_add (hD N x) le_rfl
  · filter_upwards with x
    exact tendsto_const_nhds.mul (hlim x)

private lemma dh_nonneg_of_moll
    (α : Measure (E 2)) (f : E 2 → ℝ) (hf : Continuous f)
    (he : ∀ r : ℝ, 0 < r → ∀ y, moll r f y = mollM r α y) :
    ∀ y, 0 ≤ f y := by
  intro y
  by_contra! hy
  have ho : IsOpen {x | f x < 0} := isOpen_lt hf continuous_const
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hy)
  let r := ε / 4
  have hr : 0 < r := by unfold r; positivity
  have hrε : 2 * r < ε := by unfold r; linarith
  let g : E 2 → ℝ := fun x ↦ bump r (y - x) * (-f x)
  have hg : Continuous g :=
    ((dh_bump_continuous r).comp (continuous_const.sub continuous_id)).mul hf.neg
  have hn : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : 2 * r < ‖y - x‖
    · simp [g, dh_bump_zero hr hx]
    · have hxy : x ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]
        exact lt_of_le_of_lt (le_of_not_gt hx) hrε
      have hfx : f x < 0 := hsub hxy
      exact mul_nonneg (dh_bump_nonneg hr _) (neg_nonneg.mpr hfx.le)
  have hgy : 0 < g y := by
    unfold g
    rw [sub_self]
    exact mul_pos (dh_bump_pos hr) (neg_pos.mpr hy)
  have hp := dh_integral_pos hg (dh_bump_mul_integrable hr y hf.neg) hn y hgy
  have hneg : 0 < -moll r f y := by
    unfold moll
    rw [← integral_neg]
    simpa only [g, mul_neg] using hp
  have hm : 0 ≤ mollM r α y :=
    integral_nonneg (fun x ↦ dh_bump_nonneg hr (y - x))
  rw [he r hr y] at hneg
  linarith

open MeasureTheory.Measure in
private lemma dh_bump_mass {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧
      ∀ x : E 2, (∫⁻ y : E 2, ENNReal.ofReal (bump r (y - x))) = c := by
  have hi : Integrable (bump r : E 2 → ℝ) := by
    apply (dh_bump_continuous r).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E 2) (2 * r))
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (dh_bump_zero hr h)
  have hp := dh_integral_pos (dh_bump_continuous r) hi
    (dh_bump_nonneg hr) 0 (dh_bump_pos hr)
  refine ⟨ENNReal.ofReal (∫ x : E 2, bump r x),
    ENNReal.ofReal_pos.mpr hp, ENNReal.ofReal_ne_top, ?_⟩
  intro x
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (dh_bump_nonneg hr))]
  have h := lintegral_map (μ := (volume : Measure (E 2)))
    (dh_bump_continuous r).measurable.ennreal_ofReal
    (show Measurable (fun y : E 2 ↦ -x + y) by fun_prop)
  rw [map_add_left_eq_self] at h
  simpa only [sub_eq_add_neg, add_comm] using h.symm

private lemma dh_open_le_of_bump
    (μ ν : Measure (E 2)) [SFinite μ] [SFinite ν]
    (he : ∀ r : ℝ, 0 < r → ∀ y : E 2,
      (∫⁻ x, ENNReal.ofReal (bump r (y - x)) ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal (bump r (y - x)) ∂ν)
    (U : Set (E 2)) (hU : IsOpen U) :
    μ U ≤ ν U := by
  let V : ℕ → Set (E 2) := fun n ↦
    {x | Metric.ball x (6 * dy n) ⊆ U}
  have hmono : Monotone V := by
    apply monotone_nat_of_le_succ
    intro n x hx
    exact (Metric.ball_subset_ball
      (show 6 * dy (n + 1) ≤ 6 * dy n by
        rw [dy_succ]
        linarith [dy_pos n])).trans hx
  have hcov : U = ⋃ n, V n := by
    ext x
    constructor
    · intro hx
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
      have ht : Tendsto dy atTop (𝓝 0) := by
        unfold dy
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨n, hn⟩ := (ht.eventually
        (gt_mem_nhds (show (0 : ℝ) < ε / 6 by positivity))).exists
      exact mem_iUnion.mpr ⟨n,
        (Metric.ball_subset_ball (show 6 * dy n ≤ ε by linarith)).trans hsub⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn (Metric.mem_ball_self (mul_pos (by norm_num) (dy_pos n)))
  have hle : ∀ n, μ (V n) ≤ ν U := by
    intro n
    let t := dy n
    have ht : 0 < t := dy_pos n
    let V' := ⋃ x ∈ V n, Metric.ball x t
    let W := ⋃ x ∈ V n, Metric.ball x (4 * t)
    have hV' : IsOpen V' :=
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hW : IsOpen W :=
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hsub : V n ⊆ V' := by
      intro x hx
      exact mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self ht⟩
    let K : E 2 → E 2 → ℝ≥0∞ :=
      fun y x ↦ ENNReal.ofReal (bump t (y - x))
    have hK : Measurable (Function.uncurry K) :=
      ((dh_bump_continuous t).comp
        (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
    have hK' : Measurable (Function.uncurry (fun x y ↦ K y x)) :=
      ((dh_bump_continuous t).comp
        (continuous_snd.sub continuous_fst)).measurable.ennreal_ofReal
    obtain ⟨c, hc, hc', hmass⟩ := dh_bump_mass ht
    have hfull : ∀ x ∈ V', (∫⁻ y in W, K y x) = c := by
      intro x hx
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
      rw [← hmass x, ← lintegral_indicator hW.measurableSet]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ W
      · rw [Set.indicator_of_mem hy]
      · have hfar : 2 * t < ‖y - x‖ := by
          by_contra! h
          apply hy
          refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
          rw [Metric.mem_ball]
          rw [Metric.mem_ball] at hxz
          rw [← dist_eq_norm] at h
          linarith [dist_triangle y x z]
        rw [Set.indicator_of_notMem hy, dh_bump_zero ht hfar,
          ENNReal.ofReal_zero]
    have hupper : ∀ x, (∫⁻ y in W, K y x) ≤ U.indicator (fun _ ↦ c) x := by
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, ← hmass x]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
      · rw [Set.indicator_of_notMem hx]
        refine le_of_eq ?_
        rw [← lintegral_zero (μ := volume.restrict W)]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hW.measurableSet] with y hy
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
        have hfar : 2 * t < ‖y - x‖ := by
          by_contra! h
          apply hx
          apply hz
          rw [Metric.mem_ball]
          rw [Metric.mem_ball] at hyz
          rw [← dist_eq_norm, dist_comm] at h
          change dist x z < 6 * t
          linarith [dist_triangle x y z]
        simp only [K, dh_bump_zero ht hfar, ENNReal.ofReal_zero, Pi.zero_apply]
    have hmul : c * μ (V n) ≤ c * ν U := by
      calc
        c * μ (V n) ≤ c * μ V' := mul_le_mul_right (measure_mono hsub) _
        _ = ∫⁻ _ in V', c ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in V', ∫⁻ y in W, K y x ∂volume ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hV'.measurableSet] with x hx
          exact (hfull x hx).ge
        _ ≤ ∫⁻ x, ∫⁻ y in W, K y x ∂volume ∂μ :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ∫⁻ y in W, ∫⁻ x, K y x ∂μ ∂volume :=
          lintegral_lintegral_swap hK'.aemeasurable
        _ ≤ ∫⁻ y in W, ∫⁻ x, K y x ∂ν ∂volume :=
          lintegral_mono fun y ↦ he t ht y
        _ = ∫⁻ x, ∫⁻ y in W, K y x ∂volume ∂ν :=
          lintegral_lintegral_swap hK.aemeasurable
        _ ≤ ∫⁻ x, U.indicator (fun _ ↦ c) x ∂ν :=
          lintegral_mono hupper
        _ = c * ν U := by
          rw [lintegral_indicator hU.measurableSet, setLIntegral_const]
    have hh := mul_le_mul_right hmul c⁻¹
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc.ne' hc',
      one_mul, one_mul] at hh
  calc
    μ U = μ (⋃ n, V n) := congrArg μ hcov
    _ ≤ ν U := le_of_tendsto (tendsto_measure_iUnion_atTop hmono)
      (Eventually.of_forall hle)

private lemma dh_measure_of_moll_eq
    (α : Measure (E 2)) [IsFiniteMeasure α]
    (f : E 2 → ℝ) (hf : Continuous f) (hn : ∀ y, 0 ≤ f y)
    (he : ∀ r : ℝ, 0 < r → ∀ y, moll r f y = mollM r α y) :
    α = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
  let ν : Measure (E 2) := volume.withDensity (fun y ↦ ENNReal.ofReal (f y))
  haveI : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro S hS
    have hi : IntegrableOn f S := hf.continuousOn.integrableOn_compact hS
    unfold ν
    rw [withDensity_apply _ hS.isClosed.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_lt_top
  have hconv : ∀ r : ℝ, 0 < r → ∀ y : E 2,
      (∫⁻ x, ENNReal.ofReal (bump r (y - x)) ∂α) =
        ∫⁻ x, ENNReal.ofReal (bump r (y - x)) ∂ν := by
    intro r hr y
    have hc : Continuous (fun x : E 2 ↦ bump r (y - x)) :=
      (dh_bump_continuous r).comp (continuous_const.sub continuous_id)
    have hi : Integrable (fun x : E 2 ↦ bump r (y - x)) α := by
      apply hc.integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall y (2 * r))
      intro x hx
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      by_contra! h
      exact hx (dh_bump_zero hr h)
    have hnn : ∀ x : E 2, 0 ≤ bump r (y - x) * f x :=
      fun x ↦ mul_nonneg (dh_bump_nonneg hr _) (hn x)
    calc
      (∫⁻ x, ENNReal.ofReal (bump r (y - x)) ∂α) =
          ENNReal.ofReal (mollM r α y) :=
        (ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun x ↦ dh_bump_nonneg hr (y - x))).symm
      _ = ENNReal.ofReal (moll r f y) := by rw [he r hr y]
      _ = ∫⁻ x, ENNReal.ofReal (bump r (y - x) * f x) :=
        ofReal_integral_eq_lintegral_ofReal
          (dh_bump_mul_integrable hr y hf) (Eventually.of_forall hnn)
      _ = ∫⁻ x, ENNReal.ofReal (bump r (y - x)) ∂ν := by
        unfold ν
        rw [lintegral_withDensity_eq_lintegral_mul _
          hf.measurable.ennreal_ofReal hc.measurable.ennreal_ofReal]
        apply lintegral_congr
        intro x
        rw [ENNReal.ofReal_mul (dh_bump_nonneg hr _), mul_comm, Pi.mul_apply]
  have hopen : ∀ U : Set (E 2), IsOpen U → α U = ν U := by
    intro U hU
    exact le_antisymm (dh_open_le_of_bump α ν (fun r hr y ↦ (hconv r hr y).le) U hU)
      (dh_open_le_of_bump ν α (fun r hr y ↦ (hconv r hr y).ge) U hU)
  have huniv := hopen univ isOpen_univ
  haveI : IsFiniteMeasure ν := ⟨by
    rw [← huniv]
    exact measure_lt_top α univ⟩
  have hπ : IsPiSystem {S : Set (E 2) | IsOpen S} := by
    intro S hS T hT _
    change IsOpen S at hS
    change IsOpen T at hT
    exact hS.inter hT
  change α = ν
  apply Measure.ext
  intro S hS
  induction S, hS using MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq (α := E 2)) hπ with
  | empty => simp
  | basic S hS => exact hopen S hS
  | compl S hS ih =>
    rw [measure_compl hS (measure_ne_top α S),
      measure_compl hS (measure_ne_top ν S), huniv, ih]
  | iUnion f hdisj hmeas ih =>
    rw [measure_iUnion hdisj hmeas, measure_iUnion hdisj hmeas]
    exact tsum_congr ih

private lemma identify_lowPass_limit
    (α : Measure (E 2)) [IsFiniteMeasure α]
    (f : E 2 → ℝ) (hf : Continuous f)
    (hlim : ∀ y, Tendsto (fun N : ℕ ↦ lowPass (dy N) α y) atTop (𝓝 (f y)))
    (hbd : ∃ D : ℝ, ∀ N y, |lowPass (dy N) α y - lowPass 1 α y| ≤ D)
    (hmoll : ∀ (r : ℝ), 0 < r → ∀ y,
      Tendsto (fun N : ℕ ↦ moll r (lowPass (dy N) α) y)
        atTop (𝓝 (mollM r α y))) :
    (∀ y, 0 ≤ f y) ∧
      α = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
  have he : ∀ r : ℝ, 0 < r → ∀ y, moll r f y = mollM r α y := by
    intro r hr y
    exact tendsto_nhds_unique (dh_moll_limit α f hlim hbd hr y)
      (hmoll r hr y)
  have hn := dh_nonneg_of_moll α f hf he
  exact ⟨hn, dh_measure_of_moll_eq α f hf hn he⟩

private lemma density_of_summable_bands
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] (A : Mat 4 2)
    (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (ha : WeightedSummable 0.0003 a)
    (hmax : ∀ j y, |annularField (dy (j + 1)) μ A y| ≤ a j) :
    ∃ f : E 2 → ℝ, (∀ y, 0 ≤ f y) ∧
      μ.map (PA A) = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
      Regular f := by
  let α := μ.map (PA A)
  let u : ℕ → E 2 → ℝ := fun j y ↦ annularField (dy (j + 1)) μ A y
  let f : E 2 → ℝ := fun y ↦ lowPass 1 α y + ∑' j, u j y
  have hs : Summable a := weightedSummable_zero (by norm_num) ha
  have hu : ∀ y, Summable (fun j ↦ u j y) := by
    intro y
    apply Summable.of_norm_bounded hs
    intro j
    rw [Real.norm_eq_abs]
    exact hmax j y
  have hlim : ∀ y, Tendsto (fun N : ℕ ↦ lowPass (dy N) α y) atTop (𝓝 (f y)) := by
    intro y
    have ht : Tendsto (fun N : ℕ ↦ lowPass 1 α y + ∑ j ∈ Finset.range N, u j y)
        atTop (𝓝 (f y)) :=
      tendsto_const_nhds.add (hu y).hasSum.tendsto_sum_nat
    exact ht.congr' (Eventually.of_forall fun N ↦ (pass_sum μ A N y).symm)
  have hbd : ∃ D : ℝ, ∀ N y, |lowPass (dy N) α y - lowPass 1 α y| ≤ D := by
    refine ⟨∑' j, a j, ?_⟩
    intro N y
    change |lowPass (dy N) (μ.map (PA A)) y -
      lowPass 1 (μ.map (PA A)) y| ≤ _
    rw [pass_sum, add_sub_cancel_left]
    calc
      _ ≤ ∑ j ∈ Finset.range N, |annularField (dy (j + 1)) μ A y| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N, a j :=
        Finset.sum_le_sum (fun j _ ↦ hmax j y)
      _ ≤ ∑' j, a j := hs.sum_le_tsum _ (fun j _ ↦ ha0 j)
  have hreg : Regular f := by
    intro γ hγ hγ'
    obtain ⟨L, hL, hbase, hband⟩ := bernstein_annular μ A hγ hγ'
    let w : ℕ → ℝ := fun j ↦ dy j ^ (-γ) * a j
    have hw : Summable w := ha γ hγ.le hγ'
    have hw0 : ∀ j, 0 ≤ w j :=
      fun j ↦ mul_nonneg (Real.rpow_nonneg (dy_pos j).le _) (ha0 j)
    have hw0' : 0 ≤ ∑' j, w j := tsum_nonneg hw0
    refine ⟨L + L * ∑' j, w j, by positivity, ?_⟩
    intro x y
    have hd : 0 ≤ dist x y ^ γ := Real.rpow_nonneg dist_nonneg _
    refine le_of_tendsto ((hlim x).sub (hlim y)).abs ?_
    filter_upwards with N
    change |lowPass (dy N) (μ.map (PA A)) x -
      lowPass (dy N) (μ.map (PA A)) y| ≤ _
    rw [pass_sum, pass_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
    calc
      _ ≤ |lowPass 1 (μ.map (PA A)) x - lowPass 1 (μ.map (PA A)) y| +
          |∑ j ∈ Finset.range N,
            (annularField (dy (j + 1)) μ A x -
              annularField (dy (j + 1)) μ A y)| := abs_add_le _ _
      _ ≤ L * dist x y ^ γ +
          ∑ j ∈ Finset.range N,
            |annularField (dy (j + 1)) μ A x -
              annularField (dy (j + 1)) μ A y| :=
        add_le_add (hbase x y) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ L * dist x y ^ γ +
          ∑ j ∈ Finset.range N, L * w j * dist x y ^ γ := by
        apply add_le_add_right
        exact Finset.sum_le_sum fun j _ ↦ hband j (a j) (ha0 j) (hmax j) x y
      _ = L * dist x y ^ γ +
          L * (∑ j ∈ Finset.range N, w j) * dist x y ^ γ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ L * dist x y ^ γ + L * (∑' j, w j) * dist x y ^ γ := by
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (hw.sum_le_tsum _ (fun j _ ↦ hw0 j)) hL) hd)
      _ = (L + L * ∑' j, w j) * dist x y ^ γ := by ring
  have hmoll : ∀ (r : ℝ), 0 < r → ∀ y,
      Tendsto (fun N : ℕ ↦ moll r (lowPass (dy N) α) y)
        atTop (𝓝 (mollM r α y)) :=
    fun _ hr y ↦ moll_lowPass_tendsto α hr y
  obtain ⟨hn, he⟩ := identify_lowPass_limit α f (regular_continuous hreg)
    hlim hbd hmoll
  exact ⟨f, hn, he, hreg⟩

private lemma ae_density
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    {R b M B D : ℝ} (hR : 1 ≤ R) (hb : 0 < b)
    (hD : 0 < D) (hAnn : AnnularEstimate R b M B D)
    (hsupp : μ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0)
    (hmass : μ univ ≤ ENNReal.ofReal M)
    (hball : HasBallBound μ 3.498 B) :
    ∀ᵐ A ∂volume.restrict (box 4 2 b),
      ∃ f : E 2 → ℝ, (∀ y, 0 ≤ f y) ∧
        μ.map (PA A) = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
        Regular f := by
  obtain ⟨a, ha, ha0, hint, hmax⟩ :=
    annular_maximal μ hR hb hD hAnn hsupp hmass hball
  have hw := ae_weightedSummable (volume.restrict (box 4 2 b)) a ha ha0
    (show (0 : ℝ) < 0.0003 by norm_num) hD.le hint
  filter_upwards [hw, hmax] with A hwA hmA
  exact density_of_summable_bands μ A (fun j ↦ a j A)
    (fun j ↦ ha0 j A) hwA hmA

private def LocalBound (μ : Measure (Z 4 2)) (A : Mat 4 2) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 0.03 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (x : Z 4 2),
      (μ.restrict (Metric.ball x (dy k))).map (PA A) ≤
        ENNReal.ofReal (C * dy k ^ δ) • volume

private lemma dh_bump_integral_one {r : ℝ} (hr : 0 < r) :
    ∫ x : E 2, bump r x = 1 := by
  have hi : Integrable (fun x : E 2 ↦ cutoff (r⁻¹ • x)) :=
    dh_cutoff_integrable.comp_smul (inv_ne_zero hr.ne')
  unfold bump
  rw [integral_div, integral_const_mul]
  have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E 2))
    (cutoff : E 2 → ℝ) hr.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hs
  rw [hs, Real.rpow_neg hr.le, Real.rpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos hr 2).ne', one_mul,
    div_self dh_cutoff_integral_pos.ne']

private lemma dh_measure_le_smul_of_lowPass_le
    (α : Measure (E 2)) [IsFiniteMeasure α] {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ y : E 2, lowPass (dy N) α y ≤ c) :
    α ≤ ENNReal.ofReal c • (volume : Measure (E 2)) := by
  obtain ⟨N₀, hN₀⟩ := hbound
  have hmoll : ∀ r : ℝ, 0 < r → ∀ y : E 2,
      (∫⁻ x, ENNReal.ofReal (bump r (y - x)) ∂α) ≤
        ∫⁻ x, ENNReal.ofReal (bump r (y - x)) ∂(ENNReal.ofReal c • (volume : Measure (E 2))) := by
    intro r hr y
    have hbc : Continuous (fun x : E 2 ↦ bump r (y - x)) :=
      (dh_bump_continuous r).comp (continuous_const.sub continuous_id)
    have hbi : Integrable (fun x : E 2 ↦ bump r (y - x)) α := by
      apply hbc.integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (2 * r))
      intro x hx
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      by_contra! h
      exact hx (dh_bump_zero hr h)
    have hbi_v : Integrable (fun x : E 2 ↦ bump r (y - x)) volume := by
      apply hbc.integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (2 * r))
      intro x hx
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      by_contra! h
      exact hx (dh_bump_zero hr h)
    have hvol1 : ∫ x : E 2, bump r (y - x) = 1 := by
      have h1 := integral_sub_left_eq_self (bump r) (volume : Measure (E 2)) y
      rw [h1, dh_bump_integral_one hr]
    have hle_m : mollM r α y ≤ c := by
      refine le_of_tendsto (moll_lowPass_tendsto α hr y) ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      obtain ⟨_, _, hs⟩ := lowPass_smooth 2 0
      have hcont : Continuous (lowPass (dy N) α) := (hs α (dy N) (dy_pos N)).1.continuous
      unfold moll
      calc ∫ x : E 2, bump r (y - x) * lowPass (dy N) α x
          ≤ ∫ x : E 2, bump r (y - x) * c :=
            integral_mono (dh_bump_mul_integrable hr y hcont) (hbi_v.mul_const c)
              fun x ↦ mul_le_mul_of_nonneg_left (hN₀ N hN x) (dh_bump_nonneg hr _)
        _ = (∫ x : E 2, bump r (y - x)) * c := integral_mul_const c _
        _ = c := by rw [hvol1, one_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hbi (ae_of_all _ fun x ↦ dh_bump_nonneg hr _),
      lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal hbi_v (ae_of_all _ fun x ↦ dh_bump_nonneg hr _),
      hvol1, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_le_ofReal hle_m
  have hopen : ∀ U : Set (E 2), IsOpen U → α U ≤ (ENNReal.ofReal c • (volume : Measure (E 2))) U :=
    fun U hU ↦ dh_open_le_of_bump α (ENNReal.ofReal c • volume) hmoll U hU
  have hmeas_le : ∀ S : Set (E 2), MeasurableSet S → α S ≤ (ENNReal.ofReal c • (volume : Measure (E 2))) S := by
    intro S hS
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · have hz : α univ ≤ 0 := by simpa using hopen univ isOpen_univ
      exact ((measure_mono (subset_univ S)).trans hz).trans bot_le
    · rw [Measure.smul_apply, smul_eq_mul]
      by_contra! hlt
      obtain ⟨r, hr1, hr2⟩ := exists_between hlt
      have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
      have hct : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      have hv_lt : volume S < r / ENNReal.ofReal c := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct), mul_comm]
        exact hr1
      obtain ⟨U, hSU, hUo, hUr⟩ := Measure.OuterRegular.outerRegular hS (r / ENNReal.ofReal c) hv_lt
      have hUr' : ENNReal.ofReal c * volume U < r := by
        rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct), mul_comm] at hUr
      have hle : α S ≤ r :=
        ((measure_mono hSU).trans (by simpa [Measure.smul_apply, smul_eq_mul] using hopen U hUo)).trans hUr'.le
      exact not_lt_of_ge hle hr2
  intro S
  calc α S ≤ α (toMeasurable (volume : Measure (E 2)) S) := measure_mono (subset_toMeasurable _ S)
    _ ≤ (ENNReal.ofReal c • (volume : Measure (E 2))) (toMeasurable (volume : Measure (E 2)) S) :=
        hmeas_le _ (measurableSet_toMeasurable _ S)
    _ = (ENNReal.ofReal c • (volume : Measure (E 2))) S := by
        simp only [Measure.smul_apply, smul_eq_mul, measure_toMeasurable]

private def dhCell (k : ℕ) (z : Z 4 2) : (Fin 4 → ℤ) × (Fin 2 → ℤ) :=
  (fun i ↦ ⌊(2 : ℝ) ^ k * z.1 i⌋, fun i ↦ ⌊(2 : ℝ) ^ k * z.2 i⌋)

private def dhCube (k : ℕ) (q : (Fin 4 → ℤ) × (Fin 2 → ℤ)) : Set (Z 4 2) :=
  {z | dhCell k z = q}

private def dhCenter (k : ℕ) (q : (Fin 4 → ℤ) × (Fin 2 → ℤ)) : Z 4 2 :=
  (WithLp.toLp 2 fun i ↦ ((q.1 i : ℝ) + 1 / 2) * dy k,
   WithLp.toLp 2 fun i ↦ ((q.2 i : ℝ) + 1 / 2) * dy k)

private lemma measurableSet_dhCube (k : ℕ) (q : (Fin 4 → ℤ) × (Fin 2 → ℤ)) :
    MeasurableSet (dhCube k q) := by
  have hm : Measurable (dhCell k) := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun i ↦
        (show Measurable fun z : Z 4 2 ↦ (2 : ℝ) ^ k * z.1 i from
          ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).comp continuous_fst).measurable.const_mul _).floor
    · exact measurable_pi_iff.mpr fun i ↦
        (show Measurable fun z : Z 4 2 ↦ (2 : ℝ) ^ k * z.2 i from
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_snd).measurable.const_mul _).floor
  exact hm (MeasurableSet.singleton q)

private lemma dhCube_subset_closedBall (k : ℕ) (q : (Fin 4 → ℤ) × (Fin 2 → ℤ)) :
    dhCube k q ⊆ Metric.closedBall (dhCenter k q) (dy k) := by
  intro z hz
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_mul : (2 : ℝ) ^ k * dy k = 1 := by
    unfold dy; rw [inv_pow, mul_inv_cancel₀ h2k_pos.ne']
  have hcoord : ∀ (u : ℝ) (m : ℤ), ⌊(2 : ℝ) ^ k * u⌋ = m →
      |u - ((m : ℝ) + 1 / 2) * dy k| ≤ dy k / 2 := by
    intro u m hm
    have h1 : (m : ℝ) ≤ (2 : ℝ) ^ k * u := hm ▸ Int.floor_le _
    have h2 : (2 : ℝ) ^ k * u < (m : ℝ) + 1 := hm ▸ Int.lt_floor_add_one _
    have h3 : (m : ℝ) * dy k ≤ u := by
      have := mul_le_mul_of_nonneg_right h1 (dy_pos k).le
      rwa [mul_assoc, mul_comm u, ← mul_assoc, h2k_mul, one_mul] at this
    have h4 : u ≤ ((m : ℝ) + 1) * dy k := by
      have := mul_le_mul_of_nonneg_right h2.le (dy_pos k).le
      rwa [mul_assoc, mul_comm u, ← mul_assoc, h2k_mul, one_mul] at this
    rw [abs_le]; constructor <;> linarith
  have h1 : ‖z.1 - (dhCenter k q).1‖ ≤ dy k := by
    have hsq : ‖z.1 - (dhCenter k q).1‖ ^ 2 ≤ (dy k) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin 4, ((z.1 - (dhCenter k q).1) i) ^ 2
          ≤ ∑ _i : Fin 4, (dy k / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hc := hcoord (z.1 i) (q.1 i) (congrFun (congrArg Prod.fst hz) i)
            have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
            simpa [dhCenter, sq_abs] using h
        _ = 4 * (dy k / 2) ^ 2 := by simp
        _ = (dy k) ^ 2 := by ring
    nlinarith [norm_nonneg (z.1 - (dhCenter k q).1), dy_pos k]
  have h2 : ‖z.2 - (dhCenter k q).2‖ ≤ dy k := by
    have hsq : ‖z.2 - (dhCenter k q).2‖ ^ 2 ≤ (dy k) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin 2, ((z.2 - (dhCenter k q).2) i) ^ 2
          ≤ ∑ _i : Fin 2, (dy k / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hc := hcoord (z.2 i) (q.2 i) (congrFun (congrArg Prod.snd hz) i)
            have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
            simpa [dhCenter, sq_abs] using h
        _ = 2 * (dy k / 2) ^ 2 := by simp
        _ ≤ (dy k) ^ 2 := by nlinarith [sq_nonneg (dy k)]
    nlinarith [norm_nonneg (z.2 - (dhCenter k q).2), dy_pos k]
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def]
  exact max_le h1 h2

private def dhGrid (k : ℕ) (R : ℝ) : Finset ((Fin 4 → ℤ) × (Fin 2 → ℤ)) :=
  let M : ℤ := ⌈(2 : ℝ) ^ k * R⌉ + 1
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-M) M) ×ˢ
    (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-M) M)

private lemma dhGrid_covers {k : ℕ} {R : ℝ} (hR : 0 ≤ R) {z : Z 4 2}
    (hz : z ∈ Metric.closedBall (0 : Z 4 2) R) :
    dhCell k z ∈ dhGrid k R := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hz
  have hfl : ∀ u : ℝ, |u| ≤ R →
      -(⌈(2 : ℝ) ^ k * R⌉ + 1) ≤ ⌊(2 : ℝ) ^ k * u⌋ ∧
      ⌊(2 : ℝ) ^ k * u⌋ ≤ ⌈(2 : ℝ) ^ k * R⌉ + 1 := by
    intro u hu
    have hsc : |(2 : ℝ) ^ k * u| ≤ (2 : ℝ) ^ k * R := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    rw [abs_le] at hsc
    have hf1 := Int.floor_le ((2 : ℝ) ^ k * u)
    have hf2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * u)
    have hc := Int.le_ceil ((2 : ℝ) ^ k * R)
    constructor
    · have h1 : ((-(⌈(2 : ℝ) ^ k * R⌉ + 1) - 1 : ℤ) : ℝ) < (⌊(2 : ℝ) ^ k * u⌋ : ℝ) := by
        push_cast; linarith
      have : -(⌈(2 : ℝ) ^ k * R⌉ + 1) - 1 < ⌊(2 : ℝ) ^ k * u⌋ := by exact_mod_cast h1
      omega
    · have h1 : (⌊(2 : ℝ) ^ k * u⌋ : ℝ) < (((⌈(2 : ℝ) ^ k * R⌉ + 1) + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have : ⌊(2 : ℝ) ^ k * u⌋ < (⌈(2 : ℝ) ^ k * R⌉ + 1) + 1 := by exact_mod_cast h1
      omega
  unfold dhGrid
  rw [Finset.mem_product]
  constructor
  · rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
    exact hfl (z.1 i) ((PiLp.norm_apply_le z.1 i).trans hz.1)
  · rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
    exact hfl (z.2 i) ((PiLp.norm_apply_le z.2 i).trans hz.2)

private def dhNear (k : ℕ) (x : Z 4 2) : Finset ((Fin 4 → ℤ) × (Fin 2 → ℤ)) :=
  (Fintype.piFinset fun i : Fin 4 ↦ Finset.Icc (⌊(2 : ℝ) ^ k * x.1 i⌋ - 1) (⌊(2 : ℝ) ^ k * x.1 i⌋ + 1)) ×ˢ
    (Fintype.piFinset fun i : Fin 2 ↦ Finset.Icc (⌊(2 : ℝ) ^ k * x.2 i⌋ - 1) (⌊(2 : ℝ) ^ k * x.2 i⌋ + 1))

private lemma dhNear_card (k : ℕ) (x : Z 4 2) : (dhNear k x).card = 729 := by
  unfold dhNear
  rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  have hIcc : ∀ m : ℤ, (Finset.Icc (m - 1) (m + 1)).card = 3 := fun m ↦ by
    rw [Int.card_Icc]; omega
  simp [hIcc]

private lemma dhNear_covers (k : ℕ) (x z : Z 4 2) (hz : z ∈ Metric.ball x (dy k)) :
    dhCell k z ∈ dhNear k x := by
  rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hz
  have hfl : ∀ u v : ℝ, |u - v| < dy k →
      ⌊(2 : ℝ) ^ k * v⌋ - 1 ≤ ⌊(2 : ℝ) ^ k * u⌋ ∧
      ⌊(2 : ℝ) ^ k * u⌋ ≤ ⌊(2 : ℝ) ^ k * v⌋ + 1 := by
    intro u v huv
    have h2k_mul : (2 : ℝ) ^ k * dy k = 1 := by
      unfold dy; rw [inv_pow, mul_inv_cancel₀ (by positivity)]
    have hsc : |(2 : ℝ) ^ k * u - (2 : ℝ) ^ k * v| < 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      calc (2 : ℝ) ^ k * |u - v| < (2 : ℝ) ^ k * dy k := mul_lt_mul_of_pos_left huv (by positivity)
        _ = 1 := h2k_mul
    rw [abs_lt] at hsc
    have hf1 := Int.floor_le ((2 : ℝ) ^ k * u)
    have hf2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * u)
    have hg1 := Int.floor_le ((2 : ℝ) ^ k * v)
    have hg2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * v)
    constructor
    · have h1 : ((⌊(2 : ℝ) ^ k * v⌋ - 2 : ℤ) : ℝ) < (⌊(2 : ℝ) ^ k * u⌋ : ℝ) := by push_cast; linarith
      have : ⌊(2 : ℝ) ^ k * v⌋ - 2 < ⌊(2 : ℝ) ^ k * u⌋ := by exact_mod_cast h1
      omega
    · have h1 : (⌊(2 : ℝ) ^ k * u⌋ : ℝ) < ((⌊(2 : ℝ) ^ k * v⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
      have : ⌊(2 : ℝ) ^ k * u⌋ < ⌊(2 : ℝ) ^ k * v⌋ + 2 := by exact_mod_cast h1
      omega
  unfold dhNear
  rw [Finset.mem_product]
  constructor
  · rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
    have h1 : |z.1 i - x.1 i| ≤ ‖z.1 - x.1‖ := PiLp.norm_apply_le (z.1 - x.1) i
    exact hfl (z.1 i) (x.1 i) (h1.trans_lt hz.1)
  · rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
    have h2 : |z.2 i - x.2 i| ≤ ‖z.2 - x.2‖ := PiLp.norm_apply_le (z.2 - x.2) i
    exact hfl (z.2 i) (x.2 i) (h2.trans_lt hz.2)

private lemma dense_test_bound_fin
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (F : ι → X → E 2 → ℝ)
    (hcont : ∀ i x, Continuous (F i x))
    (hmeas : ∀ i y, Measurable (fun x ↦ F i x y))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (htest : ∀ (idx : X → ι) (g : X → E 2),
      (∀ i, MeasurableSet {x | idx x = i}) → Measurable g →
      (∫⁻ x, ENNReal.ofReal |F (idx x) x (g x)| ∂ν) ≤ C) :
    ∃ a : X → ℝ, Measurable a ∧ (∀ x, 0 ≤ a x) ∧
      (∫⁻ x, ENNReal.ofReal (a x) ∂ν) ≤ C ∧
      ∀ᵐ x ∂ν, ∀ i y, |F i x y| ≤ a x := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  let u := TopologicalSpace.denseSeq (E 2)
  let seqI : ℕ → ι := fun m ↦ e.symm ⟨m % Fintype.card ι, Nat.mod_lt m hcard⟩
  let seqY : ℕ → E 2 := fun m ↦ u (m / Fintype.card ι)
  let G : ℕ → X → ℝ≥0∞ := fun m x ↦ ENNReal.ofReal |F (seqI m) x (seqY m)|
  have hG : ∀ m, Measurable (G m) :=
    fun m ↦ (hmeas (seqI m) (seqY m)).abs.ennreal_ofReal
  have hsel : ∀ m, Measurable (runningMax G m) ∧
      ∃ (idx : X → ι) (g : X → E 2),
        (∀ i, MeasurableSet {x | idx x = i}) ∧ Measurable g ∧
        ∀ x, runningMax G m x = ENNReal.ofReal |F (idx x) x (g x)| := by
    intro m
    induction m with
    | zero =>
      refine ⟨hG 0, fun _ ↦ seqI 0, fun _ ↦ seqY 0, ?_, measurable_const, fun _ ↦ rfl⟩
      intro i
      by_cases h : seqI 0 = i
      · have : {x : X | seqI 0 = i} = Set.univ := by ext x; simp [h]
        rw [this]; exact MeasurableSet.univ
      · have : {x : X | seqI 0 = i} = ∅ := by ext x; simp [h]
        rw [this]; exact MeasurableSet.empty
    | succ m ih =>
      obtain ⟨hm, idx, g, hidx, hg, he⟩ := ih
      let S := {x | runningMax G m x ≤ G (m + 1) x}
      have hS : MeasurableSet S := measurableSet_le hm (hG _)
      refine ⟨hm.max (hG _), S.piecewise (fun _ ↦ seqI (m + 1)) idx,
        S.piecewise (fun _ ↦ seqY (m + 1)) g, ?_,
        measurable_const.piecewise hS hg, ?_⟩
      · intro i
        have hEq : {x | S.piecewise (fun _ ↦ seqI (m + 1)) idx x = i} =
            (if seqI (m + 1) = i then S else ∅) ∪ (Sᶜ ∩ {x | idx x = i}) := by
          ext x
          by_cases hx : x ∈ S
          · simp only [Set.mem_setOf_eq, Set.piecewise, if_pos hx, Set.mem_union,
              Set.mem_inter_iff, Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
            split_ifs with h
            · simp [h, hx]
            · simp [h, hx]
          · simp only [Set.mem_setOf_eq, Set.piecewise, if_neg hx, Set.mem_union,
              Set.mem_inter_iff, Set.mem_compl_iff, not_false_eq_true, true_and]
            split_ifs <;> simp [hx]
        rw [hEq]
        refine MeasurableSet.union ?_ (hS.compl.inter (hidx i))
        split_ifs
        · exact hS
        · exact MeasurableSet.empty
      · intro x
        by_cases hx : x ∈ S
        · have hx' : runningMax G m x ≤ G (m + 1) x := hx
          change max (runningMax G m x) (G (m + 1) x) = _
          rw [max_eq_right hx']
          simp only [Set.piecewise, if_pos hx, G]
        · have hx' : G (m + 1) x ≤ runningMax G m x := le_of_not_ge hx
          change max (runningMax G m x) (G (m + 1) x) = _
          rw [max_eq_left hx']
          simpa only [Set.piecewise, if_neg hx] using he x
  let H : X → ℝ≥0∞ := fun x ↦ ⨆ m, runningMax G m x
  have hH : Measurable H := Measurable.iSup fun m ↦ (hsel m).1
  have hI : (∫⁻ x, H x ∂ν) ≤ C := by
    unfold H
    rw [lintegral_iSup (fun m ↦ (hsel m).1) (runningMax_mono G)]
    apply iSup_le
    intro m
    obtain ⟨idx, g, hidx, hg, he⟩ := (hsel m).2
    simp_rw [he]
    exact htest idx g hidx hg
  have hfin : ∀ᵐ x ∂ν, H x < ⊤ :=
    ae_lt_top hH (ne_of_lt (lt_of_le_of_lt hI (lt_top_iff_ne_top.mpr hC)))
  refine ⟨fun x ↦ (H x).toReal, hH.ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg, ?_, ?_⟩
  · refine (lintegral_mono ?_).trans hI
    intro x
    exact ENNReal.ofReal_toReal_le
  · filter_upwards [hfin] with x hx
    intro i y
    have hsub : range u ⊆ {z | |F i x z| ≤ (H x).toReal} := by
      rintro _ ⟨n, rfl⟩
      let m := n * Fintype.card ι + (e i).1
      have hmi : seqI m = i := by
        unfold seqI m
        have hmod : (n * Fintype.card ι + (e i).1) % Fintype.card ι = (e i).1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (e i).2]
        simp [hmod]
      have hmy : seqY m = u n := by
        unfold seqY m
        have hdiv : (n * Fintype.card ι + (e i).1) / Fintype.card ι = n := by
          rw [mul_comm n, Nat.mul_add_div hcard, Nat.div_eq_of_lt (e i).2, add_zero]
        simp [hdiv]
      have hle : ENNReal.ofReal |F i x (u n)| ≤ H x := by
        rw [← hmi, ← hmy]
        exact runningMax_le_iSup G m x
      have hr := ENNReal.toReal_mono hx.ne hle
      rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hr
    have hclosed : IsClosed {z | |F i x z| ≤ (H x).toReal} :=
      isClosed_le (hcont i x).abs continuous_const
    exact closure_minimal hsub hclosed
      (TopologicalSpace.denseRange_denseSeq (E 2) y)

private lemma dh_weighted_holder {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i ^ (0.611 : ℝ) * b i ^ (0.389 : ℝ) ≤
      (∑ i ∈ s, a i) ^ (0.611 : ℝ) * (∑ i ∈ s, b i) ^ (0.389 : ℝ) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hB : 0 ≤ B := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have ha0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    have hsum0 : ∑ i ∈ s, a i ^ (0.611 : ℝ) * b i ^ (0.389 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [ha0 i hi, Real.zero_rpow (by norm_num), zero_mul]
    rw [hsum0]; positivity
  · rcases eq_or_lt_of_le hB with hB0 | hBpos
    · have hb0 : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0.symm
      have hsum0 : ∑ i ∈ s, a i ^ (0.611 : ℝ) * b i ^ (0.389 : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hb0 i hi, Real.zero_rpow (by norm_num), mul_zero]
      rw [hsum0]; positivity
    · have hterm : ∀ i ∈ s, (a i / A) ^ (0.611 : ℝ) * (b i / B) ^ (0.389 : ℝ) ≤
          0.611 * (a i / A) + 0.389 * (b i / B) := fun i hi ↦
        Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num)
          (div_nonneg (ha i hi) hApos.le) (div_nonneg (hb i hi) hBpos.le) (by norm_num)
      have hsum1 : ∑ i ∈ s, (a i / A) ^ (0.611 : ℝ) * (b i / B) ^ (0.389 : ℝ) ≤ 1 := by
        calc ∑ i ∈ s, (a i / A) ^ (0.611 : ℝ) * (b i / B) ^ (0.389 : ℝ)
            ≤ ∑ i ∈ s, (0.611 * (a i / A) + 0.389 * (b i / B)) := Finset.sum_le_sum hterm
          _ = 0.611 * (∑ i ∈ s, a i) / A + 0.389 * (∑ i ∈ s, b i) / B := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.sum_div, ← Finset.sum_div, mul_div_assoc, mul_div_assoc]
          _ = 1 := by
              change 0.611 * A / A + 0.389 * B / B = 1
              rw [mul_div_cancel_right₀ _ hApos.ne', mul_div_cancel_right₀ _ hBpos.ne']; norm_num
      have hAB : 0 < A ^ (0.611 : ℝ) * B ^ (0.389 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum1 hAB.le
      rw [mul_one, Finset.mul_sum] at hmul
      refine le_trans (le_of_eq ?_) hmul
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.div_rpow (ha i hi) hApos.le, Real.div_rpow (hb i hi) hBpos.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hApos _), ne_of_gt (Real.rpow_pos_of_pos hBpos _)]

private lemma dh_annularField_rescale
    (μ₀ : Measure (Z 4 2)) [IsFiniteMeasure μ₀]
    (z₀ : Z 4 2) {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (A : Mat 4 2) (y : E 2) :
    let T : Z 4 2 → Z 4 2 := fun z ↦ l⁻¹ • (z - z₀)
    let μ' : Measure (Z 4 2) := ENNReal.ofReal (l ^ (-(3.498 : ℝ))) • (μ₀.map T)
    annularField t μ₀ A y =
      l ^ (1.498 : ℝ) * annularField (t / l) μ' A (l⁻¹ • (y - PA A z₀)) := by
  intro T μ'
  have hT_cont : Continuous T := (continuous_id.sub continuous_const).const_smul l⁻¹
  have hPA_lin : ∀ z : Z 4 2, PA A (T z) = l⁻¹ • (PA A z - PA A z₀) := fun z ↦ by
    change l⁻¹ • (z.2 - z₀.2) - Matrix.toEuclideanLin A (l⁻¹ • (z.1 - z₀.1)) =
      l⁻¹ • ((z.2 - Matrix.toEuclideanLin A z.1) - (z₀.2 - Matrix.toEuclideanLin A z₀.1))
    simp only [map_smul, map_sub, smul_sub]
    abel
  have hcf : ∀ η : E 2,
      charFun (μ'.map (PA A)) η =
        ((l ^ (-(3.498 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-((inner ℝ (l⁻¹ • PA A z₀) η : ℝ) : ℂ) * Complex.I) *
          charFun (μ₀.map (PA A)) (l⁻¹ • η) := fun η ↦ by
    have hmap : μ'.map (PA A) = ENNReal.ofReal (l ^ (-(3.498 : ℝ))) • (μ₀.map (PA A ∘ T)) := by
      ext s hs
      dsimp only [μ']
      rw [Measure.map_apply (continuous_PA_dh A).measurable hs, Measure.smul_apply,
        Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.map_apply hT_cont.measurable ((continuous_PA_dh A).measurable hs),
        Measure.map_apply ((continuous_PA_dh A).comp hT_cont).measurable hs]
      rfl
    rw [hmap, charFun_apply, charFun_apply]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    rw [integral_map ((continuous_PA_dh A).comp hT_cont).aemeasurable (by fun_prop),
      integral_map (continuous_PA_dh A).aemeasurable (by fun_prop)]
    rw [mul_assoc, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hPA_lin, ← mul_assoc, mul_assoc ((l ^ (-(3.498 : ℝ)) : ℝ) : ℂ), ← Complex.exp_add]
    congr 2
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
    push_cast; ring
  have hphase : ∀ η : E 2,
      charFun (μ'.map (PA A)) η *
        Complex.exp (-((inner ℝ (l⁻¹ • (y - PA A z₀)) η : ℝ) : ℂ) * Complex.I) =
      ((l ^ (-(3.498 : ℝ)) : ℝ) : ℂ) *
        (charFun (μ₀.map (PA A)) (l⁻¹ • η) *
          Complex.exp (-((inner ℝ y (l⁻¹ • η) : ℝ) : ℂ) * Complex.I)) := fun η ↦ by
    have hexp : -((inner ℝ (l⁻¹ • PA A z₀) η : ℝ) : ℂ) * Complex.I +
        -((inner ℝ (l⁻¹ • (y - PA A z₀)) η : ℝ) : ℂ) * Complex.I =
        -((inner ℝ y (l⁻¹ • η) : ℝ) : ℂ) * Complex.I := by
      rw [real_inner_smul_left, real_inner_smul_left, inner_sub_left, real_inner_smul_right]
      push_cast; ring
    rw [hcf η]
    calc ((l ^ (-(3.498 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-((inner ℝ (l⁻¹ • PA A z₀) η : ℝ) : ℂ) * Complex.I) *
            charFun (μ₀.map (PA A)) (l⁻¹ • η) *
            Complex.exp (-((inner ℝ (l⁻¹ • (y - PA A z₀)) η : ℝ) : ℂ) * Complex.I)
        = ((l ^ (-(3.498 : ℝ)) : ℝ) : ℂ) * (charFun (μ₀.map (PA A)) (l⁻¹ • η) *
            (Complex.exp (-((inner ℝ (l⁻¹ • PA A z₀) η : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((inner ℝ (l⁻¹ • (y - PA A z₀)) η : ℝ) : ℂ) * Complex.I))) := by ring
      _ = ((l ^ (-(3.498 : ℝ)) : ℝ) : ℂ) * (charFun (μ₀.map (PA A)) (l⁻¹ • η) *
            Complex.exp (-((inner ℝ y (l⁻¹ • η) : ℝ) : ℂ) * Complex.I)) := by
            rw [← Complex.exp_add, hexp]
  have hscale : ∀ η : E 2,
      psiDyadic ((t / l) • η) *
        (charFun (μ'.map (PA A)) η *
          Complex.exp (-((inner ℝ (l⁻¹ • (y - PA A z₀)) η : ℝ) : ℂ) * Complex.I)).re =
      l ^ (-(3.498 : ℝ)) * (fun ξ : E 2 ↦ psiDyadic (t • ξ) *
        (charFun (μ₀.map (PA A)) ξ *
          Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re) (l⁻¹ • η) := fun η ↦ by
    rw [hphase η, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have htl : (t / l) • η = t • (l⁻¹ • η) := by
      rw [smul_smul, div_eq_mul_inv]
    rw [htl]; ring
  unfold annularField
  simp_rw [hscale]
  rw [integral_const_mul]
  have hchg := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E 2))
    (fun ξ : E 2 ↦ psiDyadic (t • ξ) *
      (charFun (μ₀.map (PA A)) ξ *
        Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re) hl.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hchg
  rw [hchg]
  have hpow : l ^ (1.498 : ℝ) * (l ^ (-(3.498 : ℝ)) * l ^ 2) = 1 := by
    rw [← Real.rpow_two l, ← Real.rpow_add hl, ← Real.rpow_add hl]
    norm_num
  calc (2 * Real.pi) ^ (-(2 : ℝ)) *
        ∫ ξ : E 2, psiDyadic (t • ξ) *
          (charFun (μ₀.map (PA A)) ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re
      = (l ^ (1.498 : ℝ) * (l ^ (-(3.498 : ℝ)) * l ^ 2)) *
          ((2 * Real.pi) ^ (-(2 : ℝ)) *
            ∫ ξ : E 2, psiDyadic (t • ξ) *
              (charFun (μ₀.map (PA A)) ξ * Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re) := by
        rw [hpow, one_mul]
    _ = _ := by ring

private lemma dh_lowPass_cube_bound
    (μ₀ : Measure (Z 4 2)) [IsFiniteMeasure μ₀]
    (A : Mat 4 2) {l : ℝ} (hl : 0 < l) (y : E 2) :
    |lowPass l (μ₀.map (PA A)) y| ≤
      ((2 * Real.pi) ^ (-(2 : ℝ)) * ∫ u : E 2, cutoff u) * l ^ (-(2 : ℝ)) * (μ₀ univ).toReal := by
  have hI : Integrable (fun ξ : E 2 ↦ cutoff (l • ξ)) :=
    dh_cutoff_integrable.comp_smul hl.ne'
  have hI_val : ∫ ξ : E 2, cutoff (l • ξ) = l ^ (-(2 : ℝ)) * ∫ u : E 2, cutoff u := by
    have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure (E 2))
      (cutoff : E 2 → ℝ) l (hR := hl.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hs
    rw [hs, Real.rpow_neg hl.le, Real.rpow_two]
  have hbd : ∀ ξ : E 2,
      ‖cutoff (l • ξ) * (charFun (μ₀.map (PA A)) ξ *
        Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re‖ ≤
      (μ₀ univ).toReal * cutoff (l • ξ) := fun ξ ↦ by
    have hc_nn : 0 ≤ cutoff (l • ξ) := Real.smoothTransition.nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
    have hre : |(charFun (μ₀.map (PA A)) ξ *
        Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)).re| ≤ (μ₀ univ).toReal := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,
        show -((inner ℝ y ξ : ℝ) : ℂ) * Complex.I = ((-(inner ℝ y ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 := norm_charFun_le (μ := μ₀.map (PA A)) ξ
      rwa [Measure.real_def, Measure.map_apply (continuous_PA_dh A).measurable MeasurableSet.univ,
        preimage_univ] at h1
    nlinarith
  unfold lowPass
  norm_num only [Nat.cast_ofNat]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(2 : ℝ)))]
  have hint := (norm_integral_le_integral_norm _).trans
    (integral_mono (pass_integrable (μ₀.map (PA A)) hl y).norm (hI.const_mul _) hbd)
  rw [integral_const_mul, hI_val] at hint
  have h1 := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(2 : ℝ)))
  rw [Real.norm_eq_abs] at h1
  linarith

private lemma dh_lintegral_finset_sum {X ι : Type*} [MeasurableSpace X]
    (ν : Measure X) (s : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂ν) = ∑ i ∈ s, ∫⁻ x, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

set_option maxHeartbeats 1600000 in
private lemma local_maximal
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    {R b M B D W : ℝ} (hR : 1 ≤ R) (hb : 0 < b)
    (hM : 0 < M) (hB : 0 < B) (hD : 0 < D) (hW : 0 < W)
    (hAnn : AnnularEstimate R b M B D) (hWeak : WeakEstimate b B W)
    (hsupp : μ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0)
    (hmass : μ univ ≤ ENNReal.ofReal M)
    (hball : HasBallBound μ 3.498 B) :
    ∃ (H : ℝ) (a : ℕ → Mat 4 2 → ℝ), 0 ≤ H ∧
      (∀ k, Measurable (a k)) ∧
      (∀ k A, 0 ≤ a k A) ∧
      (∀ k, ∫⁻ A in box 4 2 b, ENNReal.ofReal (a k A) ≤
        ENNReal.ofReal (H * dy k ^ (0.03 : ℝ))) ∧
      (∀ᵐ A ∂volume.restrict (box 4 2 b),
        ∀ (k : ℕ) (x : Z 4 2),
          (μ.restrict (Metric.ball x (dy k))).map (PA A) ≤
            ENNReal.ofReal (a k A) • volume) := by
  classical
  have hbox_m : MeasurableSet (box 4 2 b) := measurableSet_box_dh b
  have hVbox_fin : (volume : Measure (Mat 4 2)) (box 4 2 b) ≠ ⊤ := by
    have hEq : box 4 2 b = Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin 4 ↦ Set.Icc (-b) b := by
      ext A
      change (∀ i j, |A i j| ≤ b) ↔ ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, A i j ∈ Set.Icc (-b) b
      simp [abs_le]
    have hvol : (volume : Measure (Mat 4 2)) (box 4 2 b) = ENNReal.ofReal ((2 * b) ^ (8 : ℕ)) := by
      change (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 4 ↦ (volume : Measure ℝ)) (box 4 2 b) = _
      rw [hEq, Measure.pi_pi]
      simp only [Measure.pi_pi, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, ENNReal.ofReal_pow (by positivity)]
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  set Vbox : ℝ := ((volume : Measure (Mat 4 2)) (box 4 2 b)).toReal
  have hVbox_nn : 0 ≤ Vbox := ENNReal.toReal_nonneg
  have hVbox_eq : ENNReal.ofReal Vbox = (volume : Measure (Mat 4 2)) (box 4 2 b) :=
    ENNReal.ofReal_toReal hVbox_fin
  set C_lp : ℝ := ((2 * Real.pi) ^ (-(2 : ℝ)) * ∫ u : E 2, cutoff u) * B
  have hC_lp_nn : 0 ≤ C_lp := mul_nonneg (mul_nonneg (by positivity) dh_cutoff_integral_pos.le) hB.le
  set G_tail : ℝ := 1 / (1 - (2 : ℝ)⁻¹ ^ (0.0003 : ℝ))
  have hq_tail : (2 : ℝ)⁻¹ ^ (0.0003 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hG_tail_pos : 0 < G_tail := div_pos zero_lt_one (sub_pos.mpr hq_tail)
  -- Uniform bound on `(99 * k) * dy k ^ 0.003278` via `1 + u ≤ exp u`:
  set c_exp : ℝ := 0.003278 * Real.log 2
  have hc_exp : 0 < c_exp := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  set C_poly : ℝ := 99 / c_exp
  have hC_poly_pos : 0 < C_poly := div_pos (by norm_num) hc_exp
  have hK_poly : ∀ k : ℕ, (99 * (k : ℝ)) * dy k ^ (0.003278 : ℝ) ≤ C_poly := fun k ↦ by
    have hpow : dy k ^ (0.003278 : ℝ) = Real.exp (-((k : ℝ) * c_exp)) := by
      unfold dy
      rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), Real.log_pow]
      congr 1; dsimp [c_exp]; ring
    rw [hpow]
    have h1 : (k : ℝ) * c_exp ≤ Real.exp ((k : ℝ) * c_exp) :=
      le_trans (by linarith) (Real.add_one_le_exp ((k : ℝ) * c_exp))
    have h2 : (k : ℝ) * c_exp * Real.exp (-((k : ℝ) * c_exp)) ≤ 1 := by
      calc (k : ℝ) * c_exp * Real.exp (-((k : ℝ) * c_exp))
          ≤ Real.exp ((k : ℝ) * c_exp) * Real.exp (-((k : ℝ) * c_exp)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : (k : ℝ) * Real.exp (-((k : ℝ) * c_exp)) ≤ 1 / c_exp := by
      rw [le_div_iff₀ hc_exp]; linarith
    calc (99 * (k : ℝ)) * Real.exp (-((k : ℝ) * c_exp))
        = 99 * ((k : ℝ) * Real.exp (-((k : ℝ) * c_exp))) := by ring
      _ ≤ 99 * (1 / c_exp) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = C_poly := by dsimp [C_poly]; ring
  set C_mid_const : ℝ := W * Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) * C_poly
  have hC_mid_nn : 0 ≤ C_mid_const := by dsimp [C_mid_const]; positivity
  set H_one : ℝ := C_lp * Vbox + C_mid_const + D * G_tail
  have hH_one_nn : 0 ≤ H_one := by dsimp [H_one]; positivity
  -- For each `k : ℕ`, construct the simultaneous grid maximal bound `b_k A`:
  have hper_k : ∀ k : ℕ, ∃ bk : Mat 4 2 → ℝ,
      Measurable bk ∧ (∀ A, 0 ≤ bk A) ∧
      (∫⁻ A in box 4 2 b, ENNReal.ofReal (bk A)) ≤ ENNReal.ofReal (H_one * dy k ^ (0.03 : ℝ)) ∧
      (∀ᵐ A ∂volume.restrict (box 4 2 b), ∀ q ∈ dhGrid k R,
        (μ.restrict (dhCube k q)).map (PA A) ≤ ENNReal.ofReal (bk A) • volume) := by
    intro k
    set l : ℝ := dy k
    have hl : 0 < l := dy_pos k
    have hl1 : l ≤ 1 := dy_le_one k
    let Q := dhGrid k R
    have hQ_ne : Q.Nonempty := ⟨dhCell k 0, dhGrid_covers (by linarith) (Metric.mem_closedBall_self (by linarith))⟩
    letI : Nonempty {q // q ∈ Q} := ⟨⟨hQ_ne.choose, hQ_ne.choose_spec⟩⟩
    let μq : {q // q ∈ Q} → Measure (Z 4 2) := fun q ↦ μ.restrict (dhCube k q.1)
    haveI : ∀ q : {q // q ∈ Q}, IsFiniteMeasure (μq q) := fun _ ↦ inferInstance
    have hsum_le_μ : Measure.sum μq ≤ μ := by
      refine Measure.le_iff.mpr fun S hS ↦ ?_
      rw [Measure.sum_apply _ hS]
      have hdisj : Pairwise (Function.onFun Disjoint fun q : {q // q ∈ Q} ↦ S ∩ dhCube k q.1) := fun q1 q2 hne ↦ by
        rw [Function.onFun, Set.disjoint_left]
        intro z hz1 hz2
        exact hne (Subtype.ext (hz1.2.symm.trans hz2.2))
      have hmeas_int : ∀ q : {q // q ∈ Q}, MeasurableSet (S ∩ dhCube k q.1) :=
        fun q ↦ hS.inter (measurableSet_dhCube k q.1)
      have hrew : ∀ q : {q // q ∈ Q}, μq q S = μ (S ∩ dhCube k q.1) :=
        fun q ↦ Measure.restrict_apply hS
      simp_rw [hrew]
      rw [← measure_iUnion hdisj hmeas_int]
      exact measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
    have hμq_supp : ∀ q : {q // q ∈ Q}, μq q (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 :=
      fun q ↦ measure_mono_null (subset_refl _) (le_antisymm ((Measure.restrict_le_self _).trans hsupp.le) bot_le)
    have hμq_mass : (Measure.sum μq) univ ≤ ENNReal.ofReal M :=
      (hsum_le_μ univ).trans hmass
    have hμq_ball : HasBallBound (Measure.sum μq) 3.498 B :=
      fun x r hr hr1 ↦ (hsum_le_μ _).trans (hball x r hr hr1)
    -- (1) Tail `j ≥ 100 * k`: simultaneous supremum over `q ∈ Q, y ∈ E 2` via `hAnn`:
    have htail_j : ∀ d : ℕ, ∃ a_d : Mat 4 2 → ℝ,
        Measurable a_d ∧ (∀ A, 0 ≤ a_d A) ∧
        (∫⁻ A in box 4 2 b, ENNReal.ofReal (a_d A)) ≤
          ENNReal.ofReal (D * dy (100 * k + d + 1) ^ (0.0003 : ℝ)) ∧
        ∀ᵐ A ∂volume.restrict (box 4 2 b), ∀ (q : {q // q ∈ Q}) (y : E 2),
          |annularField (dy (100 * k + d + 1)) (μq q) A y| ≤ a_d A := by
      intro d
      refine dense_test_bound_fin (volume.restrict (box 4 2 b))
        (fun q A y ↦ annularField (dy (100 * k + d + 1)) (μq q) A y)
        (fun q A ↦ continuous_annular_point (μq q) A (100 * k + d))
        (fun q y ↦ measurable_annular_point (μq q) _ y) ENNReal.ofReal_ne_top ?_
      intro idx g hidx hg
      let νq : {q // q ∈ Q} → Kernel (Mat 4 2) (E 2) := fun q ↦
        let Sq := box 4 2 b ∩ {A | idx A = q}
        have hSq : MeasurableSet Sq := hbox_m.inter (hidx q)
        let κ := Kernel.deterministic g hg
        ⟨Sq.piecewise (fun A ↦ κ A) (fun _ ↦ 0), κ.measurable.piecewise hSq measurable_const⟩
      have hν_in : ∀ q A, A ∈ box 4 2 b → idx A = q → νq q A = Measure.dirac (g A) := by
        intro q A hA hq
        change (if A ∈ box 4 2 b ∩ {A | idx A = q} then Kernel.deterministic g hg A else 0) = _
        rw [if_pos ⟨hA, hq⟩]; rfl
      have hν_out : ∀ q A, ¬ (A ∈ box 4 2 b ∧ idx A = q) → νq q A = 0 := by
        intro q A hno
        change (if A ∈ box 4 2 b ∩ {A | idx A = q} then Kernel.deterministic g hg A else 0) = 0
        exact if_neg (show A ∉ box 4 2 b ∩ {A | idx A = q} from fun h ↦ hno h)
      haveI : ∀ q, IsFiniteKernel (νq q) := fun q ↦ ⟨⟨1, by simp, fun A ↦ by
        by_cases h : A ∈ box 4 2 b ∧ idx A = q
        · rw [hν_in q A h.1 h.2]; simp
        · rw [hν_out q A h]; simp⟩⟩
      have hν_sum : ∀ A, (∑ q : {q // q ∈ Q}, νq q A univ) ≤ ENNReal.ofReal 1 := fun A ↦ by
        by_cases hA : A ∈ box 4 2 b
        · rw [Finset.sum_eq_single (idx A) (fun q _ hne ↦ by rw [hν_out q A (fun h ↦ hne h.2.symm)]; simp)
            (fun h ↦ absurd (Finset.mem_univ _) h), hν_in (idx A) A hA rfl]
          simp
        · simp [hν_out _ A (fun h ↦ hA h.1)]
      have hh := hAnn μq νq hμq_supp hμq_mass hμq_ball
        (fun A hA q ↦ hν_out q A (fun h ↦ hA h.1)) hν_sum (100 * k + d + 1) (by omega)
      refine le_trans (le_of_eq ?_) hh
      have hpw : ∀ A ∈ box 4 2 b,
          ENNReal.ofReal |annularField (dy (100 * k + d + 1)) (μq (idx A)) A (g A)| =
          ∑ q : {q // q ∈ Q}, ∫⁻ y : E 2,
            ENNReal.ofReal |annularField (dy (100 * k + d + 1)) (μq q) A y| ∂(νq q A) := fun A hA ↦ by
        rw [Finset.sum_eq_single (idx A)
          (fun q _ hne ↦ by rw [hν_out q A (fun h ↦ hne h.2.symm)]; simp)
          (fun h ↦ absurd (Finset.mem_univ _) h), hν_in (idx A) A hA rfl, lintegral_dirac]
      calc ∫⁻ A in box 4 2 b, ENNReal.ofReal |annularField (dy (100 * k + d + 1)) (μq (idx A)) A (g A)|
          = ∫⁻ A in box 4 2 b, ∑ q : {q // q ∈ Q}, ∫⁻ y : E 2,
              ENNReal.ofReal |annularField (dy (100 * k + d + 1)) (μq q) A y| ∂(νq q A) :=
            setLIntegral_congr_fun hbox_m hpw
        _ = ∑ q : {q // q ∈ Q}, ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
              ENNReal.ofReal |annularField (dy (100 * k + d + 1)) (μq q) A y| ∂(νq q A) := by
            refine dh_lintegral_finset_sum _ _ _ fun q _ ↦ ?_
            have hEq : (fun A : Mat 4 2 ↦ ∫⁻ y : E 2,
                ENNReal.ofReal |annularField (dy (100 * k + d + 1)) (μq q) A y| ∂(νq q A)) =
                (box 4 2 b ∩ {A | idx A = q}).indicator (fun A ↦
                  ENNReal.ofReal |annularField (dy (100 * k + d + 1)) (μq q) A (g A)|) := by
              ext A; by_cases h : A ∈ box 4 2 b ∧ idx A = q
              · rw [Set.indicator_of_mem h, hν_in q A h.1 h.2, lintegral_dirac]
              · rw [Set.indicator_of_notMem h, hν_out q A h, lintegral_zero_measure]
            rw [hEq]
            have hjoint : Measurable fun p : Mat 4 2 × E 2 ↦
                annularField (dy (100 * k + d + 1)) (μq q) p.1 p.2 := by
              have hc : Continuous (cutoff : E 2 → ℝ) := dh_continuous_cutoff
              have hψ : Continuous fun p : (Mat 4 2 × E 2) × E 2 ↦ psiDyadic (dy (100 * k + d + 1) • p.2) := by
                unfold psiDyadic; exact (hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))
              have he : Continuous fun p : (Mat 4 2 × E 2) × E 2 ↦
                  Complex.exp (-((inner ℝ p.1.2 p.2 : ℝ) : ℂ) * Complex.I) := by fun_prop
              let G : (Mat 4 2 × E 2) × E 2 → ℝ := fun p ↦ psiDyadic (dy (100 * k + d + 1) • p.2) *
                (charFun ((μq q).map (PA p.1.1)) p.2 *
                  Complex.exp (-((inner ℝ p.1.2 p.2 : ℝ) : ℂ) * Complex.I)).re
              have hG : Measurable G :=
                hψ.measurable.mul (((measurable_charFun_PA_dh (μq q)).comp
                  (measurable_fst.fst.prodMk measurable_snd)).mul he.measurable).re
              exact measurable_const.mul (hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (E 2)))).measurable
            exact ((hjoint.comp (measurable_id.prodMk hg)).abs.ennreal_ofReal).indicator (hbox_m.inter (hidx q))
    choose a_tail ha_tail_m ha_tail_nn ha_tail_int ha_tail_ae using htail_j
    -- Sum tail functions over `d : ℕ`:
    let T_sum : Mat 4 2 → ℝ≥0∞ := fun A ↦ ∑' d : ℕ, ENNReal.ofReal (a_tail d A)
    have hT_meas : Measurable T_sum := by
      unfold T_sum; simp_rw [tsum_eq_iSup_sum]
      exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun d _ ↦ (ha_tail_m d).ennreal_ofReal
    have hT_int : ∫⁻ A in box 4 2 b, T_sum A ≤ ENNReal.ofReal (D * G_tail * dy k ^ (0.03 : ℝ)) := by
      unfold T_sum
      rw [lintegral_tsum fun d ↦ (ha_tail_m d).ennreal_ofReal.aemeasurable]
      calc ∑' d : ℕ, ∫⁻ A in box 4 2 b, ENNReal.ofReal (a_tail d A)
          ≤ ∑' d : ℕ, ENNReal.ofReal (D * dy (100 * k + d + 1) ^ (0.0003 : ℝ)) := tsum_le_tsum ha_tail_int
        _ ≤ ∑' d : ℕ, ENNReal.ofReal (D * dy k ^ (0.03 : ℝ)) *
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (0.0003 : ℝ)) ^ d) := by
            refine tsum_le_tsum fun d ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h1 : dy (100 * k + d + 1) ^ (0.0003 : ℝ) ≤ dy (100 * k + d) ^ (0.0003 : ℝ) := by
              refine Real.rpow_le_rpow (dy_pos _).le ?_ (by norm_num)
              rw [dy_succ]; linarith [dy_pos (100 * k + d)]
            have h2 : dy (100 * k + d) ^ (0.0003 : ℝ) = dy k ^ (0.03 : ℝ) * ((2 : ℝ)⁻¹ ^ (0.0003 : ℝ)) ^ d := by
              rw [dy_rpow, pow_add, ← dy_rpow, ← dy_rpow]
              congr 1
              unfold dy
              rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) (100 * k), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ)⁻¹) k, ← Real.rpow_mul (by norm_num)]
              congr 1; push_cast; ring
            rw [mul_assoc, ← h2]; exact mul_le_mul_of_nonneg_left h1 hD.le
        _ = ENNReal.ofReal (D * dy k ^ (0.03 : ℝ)) *
              ∑' d : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (0.0003 : ℝ)) ^ d) := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (D * dy k ^ (0.03 : ℝ)) * ENNReal.ofReal G_tail := by
            have hs : Summable fun d : ℕ ↦ ((2 : ℝ)⁻¹ ^ (0.0003 : ℝ)) ^ d :=
              summable_geometric_of_lt_one (by positivity) hq_tail
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs,
              tsum_geometric_of_lt_one (by positivity) hq_tail, ← one_div]
        _ = ENNReal.ofReal (D * G_tail * dy k ^ (0.03 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hT_fin : ∀ᵐ A ∂volume.restrict (box 4 2 b), T_sum A < ⊤ :=
      ae_lt_top hT_meas (hT_int.trans_lt ENNReal.ofReal_lt_top).ne
    -- (2) Middle bands `k ≤ j < 100 * k`: simultaneous supremum via rescaled `hWeak` + Hölder:
    have hmid_j : ∀ j ∈ Finset.Ico k (100 * k), ∃ a_j : Mat 4 2 → ℝ,
        Measurable a_j ∧ (∀ A, 0 ≤ a_j A) ∧
        (∫⁻ A in box 4 2 b, ENNReal.ofReal (a_j A)) ≤
          ENNReal.ofReal (W * Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) * dy k ^ (0.033278 : ℝ)) ∧
        ∀ᵐ A ∂volume.restrict (box 4 2 b), ∀ (q : {q // q ∈ Q}) (y : E 2),
          |annularField (dy (j + 1)) (μq q) A y| ≤ a_j A := by
      intro j hj
      have hjk : k ≤ j := (Finset.mem_Ico.mp hj).1
      have hj100 : j < 100 * k := (Finset.mem_Ico.mp hj).2
      refine dense_test_bound_fin (volume.restrict (box 4 2 b))
        (fun q A y ↦ annularField (dy (j + 1)) (μq q) A y)
        (fun q A ↦ continuous_annular_point (μq q) A j)
        (fun q y ↦ measurable_annular_point (μq q) _ y) ENNReal.ofReal_ne_top ?_
      intro idx g hidx hg
      -- Split integral over `box 4 2 b` into disjoint slices `E_q = box ∩ {idx = q}`:
      have hslice_q : ∀ q : {q // q ∈ Q},
          let Eq := box 4 2 b ∩ {A | idx A = q}
          let mq := l ^ (-(3.498 : ℝ)) * (μq q univ).toReal
          let nq := ((volume : Measure (Mat 4 2)) Eq).toReal
          ∫⁻ A in Eq, ENNReal.ofReal |annularField (dy (j + 1)) (μq q) A (g A)| ≤
            ENNReal.ofReal (W * l ^ (1.498 : ℝ) * nq ^ (0.611 : ℝ) * (mq + nq) ^ (0.389 : ℝ) *
              (dy (j + 1) / l) ^ (-(3.5 - (3.498 : ℝ)) / 2 - 0.00004)) := by
        intro q Eq mq nq
        have hEq_m : MeasurableSet Eq := hbox_m.inter (hidx q)
        let z₀ := dhCenter k q.1
        let T : Z 4 2 → Z 4 2 := fun z ↦ l⁻¹ • (z - z₀)
        have hT_cont : Continuous T := (continuous_id.sub continuous_const).const_smul l⁻¹
        let μtilde : Measure (Z 4 2) := ENNReal.ofReal (l ^ (-(3.498 : ℝ))) • ((μq q).map T)
        haveI : IsFiniteMeasure μtilde := ⟨by
          unfold μtilde
          rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hT_cont.measurable MeasurableSet.univ, preimage_univ]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
        have hμt_supp : μtilde (Metric.closedBall (0 : Z 4 2) 1)ᶜ = 0 := by
          unfold μtilde
          rw [Measure.smul_apply, smul_eq_mul,
            Measure.map_apply hT_cont.measurable measurableSet_closedBall.compl]
          have hsub : T ⁻¹' (Metric.closedBall (0 : Z 4 2) 1)ᶜ ⊆ (dhCube k q.1)ᶜ := fun z hz hzc ↦ by
            apply hz
            have hballz := dhCube_subset_closedBall k q.1 hzc
            rw [Metric.mem_closedBall, dist_eq_norm] at hballz
            rw [Metric.mem_closedBall, dist_zero_right]
            change ‖l⁻¹ • (z - z₀)‖ ≤ 1
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le)]
            exact (mul_le_mul_of_nonneg_left hballz (inv_nonneg.mpr hl.le)).trans_eq (inv_mul_cancel₀ hl.ne')
          have hzero : μq q (T ⁻¹' (Metric.closedBall (0 : Z 4 2) 1)ᶜ) = 0 := by
            refine measure_mono_null hsub ?_
            dsimp only [μq]
            rw [Measure.restrict_apply (measurableSet_dhCube k q.1).compl, compl_inter_self, measure_empty]
          rw [hzero, mul_zero]
        have hμt_ball : HasBallBound μtilde 3.498 B := by
          intro x r hr hr1
          unfold μtilde
          rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hT_cont.measurable measurableSet_closedBall]
          have hpre : T ⁻¹' Metric.closedBall x r ⊆ Metric.closedBall (z₀ + l • x) (l * r) := by
            intro z hz
            rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hz
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hEqz : z - (z₀ + l • x) = l • (T z - x) := by
              dsimp only [T]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]; abel
            rw [hEqz, norm_smul, Real.norm_of_nonneg hl.le]
            exact mul_le_mul_of_nonneg_left hz hl.le
          have hlr1 : l * r ≤ 1 := mul_le_one₀ hl1 hr.le hr1
          have hb : μq q (T ⁻¹' Metric.closedBall x r) ≤ ENNReal.ofReal (B * (l * r) ^ (3.498 : ℝ)) :=
            (measure_mono hpre).trans ((Measure.restrict_le_self (s := dhCube k q.1) _).trans
              (hball (z₀ + l • x) (l * r) (mul_pos hl hr) hlr1))
          refine (mul_le_mul_right hb _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [Real.mul_rpow hl.le hr.le]
          have hcanc : l ^ (-(3.498 : ℝ)) * l ^ (3.498 : ℝ) = 1 := by
            rw [← Real.rpow_add hl, neg_add_cancel, Real.rpow_zero]
          calc l ^ (-(3.498 : ℝ)) * (B * (l ^ (3.498 : ℝ) * r ^ (3.498 : ℝ)))
              = B * (l ^ (-(3.498 : ℝ)) * l ^ (3.498 : ℝ)) * r ^ (3.498 : ℝ) := by ring
            _ = B * r ^ (3.498 : ℝ) := by rw [hcanc, mul_one]
        have hμt_mass : (μtilde univ).toReal = mq := by
          unfold μtilde
          rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hT_cont.measurable MeasurableSet.univ,
            preimage_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        let g' : Mat 4 2 → E 2 := fun A ↦ l⁻¹ • (g A - PA A z₀)
        have hg' : Measurable g' :=
          (hg.sub (continuous_PA_joint_dh.measurable.comp (measurable_id.prodMk measurable_const))).const_smul l⁻¹
        let κ := Kernel.deterministic g' hg'
        let ν : Kernel (Mat 4 2) (E 2) := ⟨Eq.piecewise (fun A ↦ κ A) (fun _ ↦ 0), κ.measurable.piecewise hEq_m measurable_const⟩
        have hν_in : ∀ A ∈ Eq, ν A = Measure.dirac (g' A) := fun A hA ↦ if_pos hA
        have hν_out : ∀ A ∉ Eq, ν A = 0 := fun A hA ↦ if_neg hA
        haveI : IsFiniteKernel ν := ⟨⟨1, by simp, fun A ↦ by
          by_cases h : A ∈ Eq
          · rw [hν_in A h]; simp
          · rw [hν_out A h]; simp⟩⟩
        have hsum_μ : Measure.sum (fun _ : Unit ↦ μtilde) = μtilde := by
          ext s hs; rw [Measure.sum_apply _ hs]; simp
        have htl_pos : 0 < dy (j + 1) / l := div_pos (dy_pos _) hl
        have htl_le1 : dy (j + 1) / l ≤ 1 := by
          rw [div_le_one hl]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hw := hWeak (fun _ : Unit ↦ μtilde) (fun _ : Unit ↦ ν)
          (fun _ ↦ hμt_supp) (by rw [hsum_μ]; exact hμt_ball)
          (fun A hA _ ↦ hν_out A (fun h ↦ hA h.1))
          (fun A ↦ by
            simp only [Fintype.sum_unique]
            by_cases h : A ∈ Eq
            · rw [hν_in A h]; simp
            · rw [hν_out A h]; simp)
          (dy (j + 1) / l) htl_pos htl_le1
        simp only [Fintype.sum_unique, hsum_μ, hμt_mass] at hw
        have hn_eq : (∫⁻ A in box 4 2 b, ν A univ ∂volume).toReal = nq := by
          have h1 : ∫⁻ A in box 4 2 b, ν A univ ∂volume = (volume : Measure (Mat 4 2)) Eq := by
            have hpw : ∀ A ∈ box 4 2 b, ν A univ = Eq.indicator (fun _ ↦ 1) A := fun A hA ↦ by
              by_cases h : A ∈ Eq
              · rw [Set.indicator_of_mem h, hν_in A h]; simp
              · rw [Set.indicator_of_notMem h, hν_out A h]; simp
            rw [setLIntegral_congr_fun hbox_m hpw, lintegral_indicator hEq_m, setLIntegral_const, one_mul,
              Measure.restrict_apply hEq_m, Set.inter_eq_left.mpr inter_subset_left]
          rw [h1]
        rw [hn_eq] at hw
        have hscale_int : ∫⁻ A in Eq, ENNReal.ofReal |annularField (dy (j + 1)) (μq q) A (g A)| =
            ENNReal.ofReal (l ^ (1.498 : ℝ)) *
              ∫⁻ A in box 4 2 b, ∫⁻ y : E 2, ENNReal.ofReal |annularField (dy (j + 1) / l) μtilde A y| ∂(ν A) ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rw [← lintegral_indicator hEq_m, ← lintegral_indicator hbox_m]
          refine lintegral_congr fun A ↦ ?_
          by_cases hA : A ∈ Eq
          · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA.1, hν_in A hA, lintegral_dirac,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hres := dh_annularField_rescale (μq q) z₀ hl (dy_pos (j + 1)) A (g A)
            rw [hres, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl _)]
          · rw [Set.indicator_of_notMem hA]
            by_cases hB' : A ∈ box 4 2 b
            · rw [Set.indicator_of_mem hB', hν_out A hA, lintegral_zero_measure, mul_zero]
            · rw [Set.indicator_of_notMem hB']
        rw [hscale_int]
        refine (mul_le_mul_right hw _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      -- Combine slices `Eq` over `q : {q // q ∈ Q}` and apply weighted Hölder:
      have hcov_box : ∫⁻ A in box 4 2 b, ENNReal.ofReal |annularField (dy (j + 1)) (μq (idx A)) A (g A)| ≤
          ∑ q : {q // q ∈ Q}, ∫⁻ A in (box 4 2 b ∩ {A | idx A = q}),
            ENNReal.ofReal |annularField (dy (j + 1)) (μq q) A (g A)| := by
        have hsub : box 4 2 b ⊆ ⋃ q ∈ (Finset.univ : Finset {q // q ∈ Q}), (box 4 2 b ∩ {A | idx A = q}) :=
          fun A hA ↦ mem_biUnion (Finset.mem_univ (idx A)) ⟨hA, rfl⟩
        have hstep1 : ∫⁻ A in box 4 2 b, ENNReal.ofReal |annularField (dy (j + 1)) (μq (idx A)) A (g A)| ≤
            ∑ q : {q // q ∈ Q}, ∫⁻ A in (box 4 2 b ∩ {A | idx A = q}),
              ENNReal.ofReal |annularField (dy (j + 1)) (μq (idx A)) A (g A)| := by
          refine (lintegral_mono_set hsub).trans ?_
          have hfin : ∀ s : Finset {q // q ∈ Q},
              ∫⁻ A in ⋃ q ∈ s, (box 4 2 b ∩ {A | idx A = q}),
                ENNReal.ofReal |annularField (dy (j + 1)) (μq (idx A)) A (g A)| ≤
              ∑ q ∈ s, ∫⁻ A in (box 4 2 b ∩ {A | idx A = q}),
                ENNReal.ofReal |annularField (dy (j + 1)) (μq (idx A)) A (g A)| := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert q s hq ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert hq]
              exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
          exact hfin Finset.univ
        refine hstep1.trans (le_of_eq (Finset.sum_congr rfl fun q _ ↦ ?_))
        exact setLIntegral_congr_fun (hbox_m.inter (hidx q)) fun A hA ↦ by rw [hA.2]
      refine hcov_box.trans ((Finset.sum_le_sum fun q _ ↦ hslice_q q).trans ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hW.le (by positivity)) (by positivity)) (by positivity)) (Real.rpow_nonneg (div_nonneg (dy_pos _).le hl.le) _))]
      apply ENNReal.ofReal_le_ofReal
      set nq_f : {q // q ∈ Q} → ℝ := fun q ↦ ((volume : Measure (Mat 4 2)) (box 4 2 b ∩ {A | idx A = q})).toReal
      set mq_f : {q // q ∈ Q} → ℝ := fun q ↦ l ^ (-(3.498 : ℝ)) * (μq q univ).toReal
      have hsum_nq : ∑ q : {q // q ∈ Q}, nq_f q ≤ Vbox := by
        have hdisj : Pairwise (Function.onFun Disjoint fun q : {q // q ∈ Q} ↦ box 4 2 b ∩ {A | idx A = q}) :=
          fun q1 q2 hne ↦ by
            rw [Function.onFun, Set.disjoint_left]; intro A h1 h2; exact hne (h1.2.symm.trans h2.2)
        have hm_q : ∀ q : {q // q ∈ Q}, MeasurableSet (box 4 2 b ∩ {A | idx A = q}) :=
          fun q ↦ hbox_m.inter (hidx q)
        have hfin_q : ∀ q : {q // q ∈ Q}, (volume : Measure (Mat 4 2)) (box 4 2 b ∩ {A | idx A = q}) ≠ ⊤ :=
          fun q ↦ ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hVbox_fin)).ne
        have hle : ∑ q : {q // q ∈ Q}, (volume : Measure (Mat 4 2)) (box 4 2 b ∩ {A | idx A = q}) ≤
            (volume : Measure (Mat 4 2)) (box 4 2 b) := by
          rw [← measure_biUnion_finset (fun q1 _ q2 _ hne ↦ hdisj hne) (fun q _ ↦ hm_q q)]
          exact measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)
        have hr := ENNReal.toReal_mono hVbox_fin hle
        rw [ENNReal.toReal_sum fun q _ ↦ hfin_q q] at hr
        exact hr
      have hsum_mq : ∑ q : {q // q ∈ Q}, mq_f q ≤ l ^ (-(3.498 : ℝ)) * M := by
        dsimp only [mq_f]
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle : ∑ q : {q // q ∈ Q}, μq q univ ≤ ENNReal.ofReal M := by
          calc ∑ q : {q // q ∈ Q}, μq q univ = ∑' q : {q // q ∈ Q}, μq q univ := (tsum_fintype _).symm
            _ = (Measure.sum μq) univ := (Measure.sum_apply _ MeasurableSet.univ).symm
            _ ≤ ENNReal.ofReal M := hμq_mass
        have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rw [ENNReal.toReal_sum fun q _ ↦ measure_ne_top _ _, ENNReal.toReal_ofReal hM.le] at hr
        exact hr
      have hhold := dh_weighted_holder Finset.univ nq_f (fun q ↦ mq_f q + nq_f q)
        (fun q _ ↦ ENNReal.toReal_nonneg) (fun q _ ↦ by dsimp [mq_f, nq_f]; positivity)
      have hsum_mn : ∑ q : {q // q ∈ Q}, (mq_f q + nq_f q) ≤ l ^ (-(3.498 : ℝ)) * (M + Vbox) := by
        rw [Finset.sum_add_distrib]
        have h1 : 1 ≤ l ^ (-(3.498 : ℝ)) := by
          rw [Real.rpow_neg hl.le]; exact one_le_inv₀ (Real.rpow_pos_of_pos hl _) |>.mpr (Real.rpow_le_one hl.le hl1 (by norm_num))
        nlinarith [hsum_mq, hsum_nq, hVbox_nn]
      have hhold2 : ∑ q : {q // q ∈ Q}, nq_f q ^ (0.611 : ℝ) * (mq_f q + nq_f q) ^ (0.389 : ℝ) ≤
          Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) * l ^ (-(3.498 * 0.389 : ℝ)) := by
        calc ∑ q : {q // q ∈ Q}, nq_f q ^ (0.611 : ℝ) * (mq_f q + nq_f q) ^ (0.389 : ℝ)
            ≤ (∑ q : {q // q ∈ Q}, nq_f q) ^ (0.611 : ℝ) *
                (∑ q : {q // q ∈ Q}, (mq_f q + nq_f q)) ^ (0.389 : ℝ) := hhold
          _ ≤ Vbox ^ (0.611 : ℝ) * (l ^ (-(3.498 : ℝ)) * (M + Vbox)) ^ (0.389 : ℝ) := by
              refine mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hsum_nq (by norm_num))
                (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by dsimp [mq_f, nq_f]; positivity) hsum_mn (by norm_num))
                (by positivity) (by positivity)
          _ = Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) * l ^ (-(3.498 * 0.389 : ℝ)) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hl.le]
              ring_nf
      have htl_bd : (dy (j + 1) / l) ^ (-(3.5 - (3.498 : ℝ)) / 2 - 0.00004) ≤ l ^ (-(0.104 : ℝ)) := by
        have hexp : -(3.5 - (3.498 : ℝ)) / 2 - 0.00004 = -(0.00104 : ℝ) := by norm_num
        rw [hexp]
        have hlo : dy (100 * k) ≤ dy (j + 1) / l := by
          have h1 : dy (100 * k) * l = dy (101 * k) := by
            dsimp only [l]; unfold dy; rw [← pow_add]; congr 1; omega
          rw [le_div_iff₀ hl, h1]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hl100 : dy (100 * k) ^ (-(0.00104 : ℝ)) = l ^ (-(0.104 : ℝ)) := by
          dsimp only [l]; unfold dy
          rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) (100 * k), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ)⁻¹) k, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [← hl100]
        exact Real.rpow_le_rpow_of_nonpos (dy_pos _) hlo (by norm_num)
      have hfact : ∑ q : {q // q ∈ Q},
          W * l ^ (1.498 : ℝ) * nq_f q ^ (0.611 : ℝ) * (mq_f q + nq_f q) ^ (0.389 : ℝ) *
            (dy (j + 1) / l) ^ (-(3.5 - (3.498 : ℝ)) / 2 - 0.00004) =
          W * l ^ (1.498 : ℝ) * (dy (j + 1) / l) ^ (-(3.5 - (3.498 : ℝ)) / 2 - 0.00004) *
            ∑ q : {q // q ∈ Q}, nq_f q ^ (0.611 : ℝ) * (mq_f q + nq_f q) ^ (0.389 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hfact]
      calc W * l ^ (1.498 : ℝ) * (dy (j + 1) / l) ^ (-(3.5 - (3.498 : ℝ)) / 2 - 0.00004) *
            ∑ q : {q // q ∈ Q}, nq_f q ^ (0.611 : ℝ) * (mq_f q + nq_f q) ^ (0.389 : ℝ)
          ≤ W * l ^ (1.498 : ℝ) * l ^ (-(0.104 : ℝ)) *
              (Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) * l ^ (-(3.498 * 0.389 : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left htl_bd (by positivity)) hhold2
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = W * Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) *
              (l ^ (1.498 : ℝ) * l ^ (-(0.104 : ℝ)) * l ^ (-(3.498 * 0.389 : ℝ))) := by ring
        _ = W * Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) * dy k ^ (0.033278 : ℝ) := by
            dsimp only [l]
            rw [← Real.rpow_add hl, ← Real.rpow_add hl]; congr 2; norm_num
    -- Assemble `bk A = C_lp * dy k ^ 0.03 + (∑ j ∈ Ico k (100 * k), a_mid j A) + (T_sum A).toReal`:
    let a_mid : ℕ → Mat 4 2 → ℝ := fun j ↦
      if hj : j ∈ Finset.Ico k (100 * k) then (hmid_j j hj).choose else fun _ ↦ 0
    have ha_mid_m : ∀ j, Measurable (a_mid j) := fun j ↦ by
      dsimp only [a_mid]; split_ifs with hj
      · exact (hmid_j j hj).choose_spec.1
      · exact measurable_const
    have ha_mid_nn : ∀ j A, 0 ≤ a_mid j A := fun j A ↦ by
      dsimp only [a_mid]; split_ifs with hj
      · exact (hmid_j j hj).choose_spec.2.1 A
      · exact le_rfl
    let bk : Mat 4 2 → ℝ := fun A ↦
      C_lp * dy k ^ (0.03 : ℝ) + (∑ j ∈ Finset.Ico k (100 * k), a_mid j A) + (T_sum A).toReal
    have hbk_m : Measurable bk :=
      (measurable_const.add (Finset.measurable_sum _ fun j _ ↦ ha_mid_m j)).add hT_meas.ennreal_toReal
    have hbk_nn : ∀ A, 0 ≤ bk A := fun A ↦
      add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ha_mid_nn j A)) ENNReal.toReal_nonneg
    have hbk_int : ∫⁻ A in box 4 2 b, ENNReal.ofReal (bk A) ≤ ENNReal.ofReal (H_one * dy k ^ (0.03 : ℝ)) := by
      have h1 : ∀ A, ENNReal.ofReal (bk A) ≤
          ENNReal.ofReal (C_lp * dy k ^ (0.03 : ℝ)) +
          (∑ j ∈ Finset.Ico k (100 * k), ENNReal.ofReal (a_mid j A)) + T_sum A := fun A ↦ by
        dsimp only [bk]
        rw [ENNReal.ofReal_add (add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ha_mid_nn j A)) ENNReal.toReal_nonneg,
          ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun j _ ↦ ha_mid_nn j A),
          ENNReal.ofReal_sum_of_nonneg fun j _ ↦ ha_mid_nn j A]
        exact add_le_add le_rfl ENNReal.ofReal_toReal_le
      calc ∫⁻ A in box 4 2 b, ENNReal.ofReal (bk A)
          ≤ ∫⁻ A in box 4 2 b, (ENNReal.ofReal (C_lp * dy k ^ (0.03 : ℝ)) +
              (∑ j ∈ Finset.Ico k (100 * k), ENNReal.ofReal (a_mid j A)) + T_sum A) :=
            lintegral_mono h1
        _ = ENNReal.ofReal (C_lp * dy k ^ (0.03 : ℝ)) * (volume : Measure (Mat 4 2)) (box 4 2 b) +
              (∑ j ∈ Finset.Ico k (100 * k), ∫⁻ A in box 4 2 b, ENNReal.ofReal (a_mid j A)) +
              ∫⁻ A in box 4 2 b, T_sum A := by
            rw [lintegral_add_right _ hT_meas,
              lintegral_add_right _ (Finset.measurable_sum _ fun j _ ↦ (ha_mid_m j).ennreal_ofReal),
              setLIntegral_const, dh_lintegral_finset_sum _ _ _ fun j _ ↦ (ha_mid_m j).ennreal_ofReal]
        _ ≤ ENNReal.ofReal (C_lp * Vbox * dy k ^ (0.03 : ℝ)) +
              ENNReal.ofReal (C_mid_const * dy k ^ (0.03 : ℝ)) +
              ENNReal.ofReal (D * G_tail * dy k ^ (0.03 : ℝ)) := by
            refine add_le_add (add_le_add ?_ ?_) hT_int
            · rw [← hVbox_eq, ← ENNReal.ofReal_mul (by positivity)]
              exact le_of_eq (by congr 1; ring)
            · calc ∑ j ∈ Finset.Ico k (100 * k), ∫⁻ A in box 4 2 b, ENNReal.ofReal (a_mid j A)
                  ≤ ∑ _j ∈ Finset.Ico k (100 * k),
                      ENNReal.ofReal (W * Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) * dy k ^ (0.033278 : ℝ)) :=
                    Finset.sum_le_sum fun j hj ↦ by
                      dsimp only [a_mid]; rw [dif_pos hj]; exact (hmid_j j hj).choose_spec.2.2.1
                _ = ((Finset.Ico k (100 * k)).card : ℝ≥0∞) *
                      ENNReal.ofReal (W * Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) * dy k ^ (0.033278 : ℝ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ENNReal.ofReal (C_mid_const * dy k ^ (0.03 : ℝ)) := by
                    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                    apply ENNReal.ofReal_le_ofReal
                    have hcard : ((Finset.Ico k (100 * k)).card : ℝ) = 99 * (k : ℝ) := by
                      rw [Nat.card_Ico, show 100 * k - k = 99 * k by omega]; push_cast; ring
                    rw [hcard]
                    have hsplit : dy k ^ (0.033278 : ℝ) = dy k ^ (0.003278 : ℝ) * dy k ^ (0.03 : ℝ) := by
                      rw [← Real.rpow_add (dy_pos k)]; congr 1; norm_num
                    rw [hsplit]
                    calc 99 * (k : ℝ) * (W * Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) *
                            (dy k ^ (0.003278 : ℝ) * dy k ^ (0.03 : ℝ)))
                        = W * Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) *
                            ((99 * (k : ℝ)) * dy k ^ (0.003278 : ℝ)) * dy k ^ (0.03 : ℝ) := by ring
                      _ ≤ W * Vbox ^ (0.611 : ℝ) * (M + Vbox) ^ (0.389 : ℝ) * C_poly * dy k ^ (0.03 : ℝ) := by
                          gcongr; exact hK_poly k
        _ = ENNReal.ofReal (H_one * dy k ^ (0.03 : ℝ)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp [H_one]; ring
    have hae_mid : ∀ᵐ A ∂volume.restrict (box 4 2 b), ∀ j ∈ Finset.Ico k (100 * k),
        ∀ (q : {q // q ∈ Q}) (y : E 2), |annularField (dy (j + 1)) (μq q) A y| ≤ a_mid j A := by
      have hall : ∀ j : ℕ, ∀ᵐ A ∂volume.restrict (box 4 2 b), j ∈ Finset.Ico k (100 * k) →
          ∀ (q : {q // q ∈ Q}) (y : E 2), |annularField (dy (j + 1)) (μq q) A y| ≤ a_mid j A := fun j ↦ by
        by_cases hj : j ∈ Finset.Ico k (100 * k)
        · filter_upwards [(hmid_j j hj).choose_spec.2.2.2] with A hA _ q y
          dsimp only [a_mid]; rw [dif_pos hj]; exact hA q y
        · exact Eventually.of_forall fun _ h ↦ absurd h hj
      exact ae_all_iff.mpr hall
    refine ⟨bk, hbk_m, hbk_nn, hbk_int, ?_⟩
    filter_upwards [ae_all_iff.mpr ha_tail_ae, hae_mid, hT_fin] with A hAt hAm hAfin
    intro q hqQ
    let q' : {q // q ∈ Q} := ⟨q, hqQ⟩
    refine dh_measure_le_smul_of_lowPass_le ((μq q').map (PA A)) (hbk_nn A) ⟨100 * k, fun N hN y ↦ ?_⟩
    -- Telescope `lowPass (dy N) = lowPass (dy k) + ∑_{j=k}^{N-1} annularField (dy (j+1))`:
    have htele : lowPass (dy N) ((μq q').map (PA A)) y =
        lowPass (dy k) ((μq q').map (PA A)) y +
        ∑ j ∈ Finset.Ico k N, annularField (dy (j + 1)) (μq q') A y := by
      have hN' := pass_sum (μq q') A N y
      have hk' := pass_sum (μq q') A k y
      have hsplit : ∑ j ∈ Finset.range N, annularField (dy (j + 1)) (μq q') A y =
          (∑ j ∈ Finset.range k, annularField (dy (j + 1)) (μq q') A y) +
          ∑ j ∈ Finset.Ico k N, annularField (dy (j + 1)) (μq q') A y := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.sum_Ico_consecutive _ (Nat.zero_le k) ((Nat.le_mul_of_pos_left k (by norm_num)).trans hN)]
      linarith
    have hlp_bd : |lowPass (dy k) ((μq q').map (PA A)) y| ≤ C_lp * dy k ^ (0.03 : ℝ) := by
      have h1 := dh_lowPass_cube_bound (μq q') A hl y
      have hm_le : (μq q' univ).toReal ≤ B * l ^ (3.498 : ℝ) := by
        have hsub_b : μq q' univ ≤ ENNReal.ofReal (B * l ^ (3.498 : ℝ)) := by
          dsimp only [μq]
          rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
          exact (measure_mono (dhCube_subset_closedBall k q)).trans (hball (dhCenter k q) l hl hl1)
        have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub_b
        rwa [ENNReal.toReal_ofReal (by positivity)] at hr
      calc |lowPass (dy k) ((μq q').map (PA A)) y|
          ≤ ((2 * Real.pi) ^ (-(2 : ℝ)) * ∫ u : E 2, cutoff u) * l ^ (-(2 : ℝ)) * (B * l ^ (3.498 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left hm_le
              (mul_nonneg (mul_nonneg (by positivity) dh_cutoff_integral_pos.le) (by positivity)))
        _ = C_lp * (l ^ (-(2 : ℝ)) * l ^ (3.498 : ℝ)) := by dsimp [C_lp]; ring
        _ = C_lp * l ^ (1.498 : ℝ) := by rw [← Real.rpow_add hl]; norm_num
        _ ≤ C_lp * dy k ^ (0.03 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by norm_num)) hC_lp_nn
    have hsum_split : ∑ j ∈ Finset.Ico k N, annularField (dy (j + 1)) (μq q') A y =
        (∑ j ∈ Finset.Ico k (100 * k), annularField (dy (j + 1)) (μq q') A y) +
        ∑ j ∈ Finset.Ico (100 * k) N, annularField (dy (j + 1)) (μq q') A y :=
      (Finset.sum_Ico_consecutive _ (by omega) hN).symm
    have hmid_bd : ∑ j ∈ Finset.Ico k (100 * k), annularField (dy (j + 1)) (μq q') A y ≤
        ∑ j ∈ Finset.Ico k (100 * k), a_mid j A :=
      Finset.sum_le_sum fun j hj ↦ (le_abs_self _).trans (hAm j hj q' y)
    have htail_bd : ∑ j ∈ Finset.Ico (100 * k) N, annularField (dy (j + 1)) (μq q') A y ≤ (T_sum A).toReal := by
      have hshift : ∑ j ∈ Finset.Ico (100 * k) N, annularField (dy (j + 1)) (μq q') A y ≤
          ∑ d ∈ Finset.range (N - 100 * k), a_tail d A := by
        have hrew : ∑ j ∈ Finset.Ico (100 * k) N, annularField (dy (j + 1)) (μq q') A y =
            ∑ d ∈ Finset.range (N - 100 * k), annularField (dy (100 * k + d + 1)) (μq q') A y := by
          refine Finset.sum_nbij (fun j ↦ j - 100 * k) (fun j hj ↦ ?_) (fun j1 h1 j2 h2 h ↦ ?_)
            (fun d hd ↦ ?_) (fun j hj ↦ ?_)
          · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
          · simp only [Finset.mem_coe, Finset.mem_Ico] at h1 h2; dsimp only at h; omega
          · simp only [Finset.mem_coe, Finset.mem_range] at hd
            exact ⟨100 * k + d, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
          · rw [Finset.mem_Ico] at hj; congr 2; omega
        rw [hrew]
        exact Finset.sum_le_sum fun d _ ↦ (le_abs_self _).trans (hAt d q' y)
      refine hshift.trans ?_
      have hle_enn : ENNReal.ofReal (∑ d ∈ Finset.range (N - 100 * k), a_tail d A) ≤ T_sum A := by
        rw [ENNReal.ofReal_sum_of_nonneg fun d _ ↦ ha_tail_nn d A]
        exact ENNReal.sum_le_tsum _
      have hr := ENNReal.toReal_mono hAfin.ne hle_enn
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun d _ ↦ ha_tail_nn d A)] at hr
    have hlp_le := (le_abs_self _).trans hlp_bd
    dsimp only [bk]; linarith
  choose bk hbk_m hbk_nn hbk_int hbk_ae using hper_k
  refine ⟨729 * H_one, fun k A ↦ 729 * bk k A, by positivity,
    fun k ↦ measurable_const.mul (hbk_m k),
    fun k A ↦ mul_nonneg (by norm_num) (hbk_nn k A),
    fun k ↦ ?_, ?_⟩
  · calc ∫⁻ A in box 4 2 b, ENNReal.ofReal (729 * bk k A)
        = ENNReal.ofReal 729 * ∫⁻ A in box 4 2 b, ENNReal.ofReal (bk k A) := by
          simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 729)]
          exact lintegral_const_mul _ (hbk_m k).ennreal_ofReal
      _ ≤ ENNReal.ofReal 729 * ENNReal.ofReal (H_one * dy k ^ (0.03 : ℝ)) :=
          mul_le_mul_right (hbk_int k) _
      _ = ENNReal.ofReal (729 * H_one * dy k ^ (0.03 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  · filter_upwards [ae_all_iff.mpr hbk_ae] with A hA
    intro k x S
    by_cases hS : MeasurableSet S
    · rw [Measure.map_apply (continuous_PA_dh A).measurable hS,
        Measure.restrict_apply ((continuous_PA_dh A).measurable hS),
        Measure.smul_apply, smul_eq_mul]
      have hsub : PA A ⁻¹' S ∩ Metric.ball x (dy k) ⊆
          (Metric.closedBall (0 : Z 4 2) R)ᶜ ∪
            ⋃ q ∈ (dhNear k x ∩ dhGrid k R), (PA A ⁻¹' S ∩ dhCube k q) := fun z ⟨hzS, hzb⟩ ↦ by
        by_cases hzR : z ∈ Metric.closedBall (0 : Z 4 2) R
        · exact Or.inr (mem_biUnion (Finset.mem_inter.mpr ⟨dhNear_covers k x z hzb, dhGrid_covers (by linarith) hzR⟩)
            ⟨hzS, rfl⟩)
        · exact Or.inl hzR
      calc μ (PA A ⁻¹' S ∩ Metric.ball x (dy k))
          ≤ μ ((Metric.closedBall (0 : Z 4 2) R)ᶜ ∪
              ⋃ q ∈ (dhNear k x ∩ dhGrid k R), (PA A ⁻¹' S ∩ dhCube k q)) := measure_mono hsub
        _ ≤ μ (Metric.closedBall (0 : Z 4 2) R)ᶜ +
              μ (⋃ q ∈ (dhNear k x ∩ dhGrid k R), (PA A ⁻¹' S ∩ dhCube k q)) := measure_union_le _ _
        _ = μ (⋃ q ∈ (dhNear k x ∩ dhGrid k R), (PA A ⁻¹' S ∩ dhCube k q)) := by rw [hsupp, zero_add]
        _ ≤ ∑ q ∈ (dhNear k x ∩ dhGrid k R), μ (PA A ⁻¹' S ∩ dhCube k q) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _q ∈ (dhNear k x ∩ dhGrid k R), (ENNReal.ofReal (bk k A) * volume S) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have h1 := hA k q (Finset.mem_inter.mp hq).2 S
            rwa [Measure.map_apply (continuous_PA_dh A).measurable hS,
              Measure.restrict_apply ((continuous_PA_dh A).measurable hS),
              Measure.smul_apply, smul_eq_mul] at h1
        _ = ((dhNear k x ∩ dhGrid k R).card : ℝ≥0∞) * (ENNReal.ofReal (bk k A) * volume S) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (729 : ℝ≥0∞) * (ENNReal.ofReal (bk k A) * volume S) := by
            gcongr
            exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans (dhNear_card k x).le
        _ = ENNReal.ofReal (729 * bk k A) * volume S := by
            rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    · have hmS : MeasurableSet (toMeasurable (volume : Measure (E 2)) S) :=
        measurableSet_toMeasurable _ S
      calc ((μ.restrict (Metric.ball x (dy k))).map (PA A)) S
          ≤ ((μ.restrict (Metric.ball x (dy k))).map (PA A)) (toMeasurable (volume : Measure (E 2)) S) :=
            measure_mono (subset_toMeasurable _ S)
        _ ≤ (ENNReal.ofReal (729 * bk k A) • volume) (toMeasurable (volume : Measure (E 2)) S) := by
            rw [Measure.map_apply (continuous_PA_dh A).measurable hmS,
              Measure.restrict_apply ((continuous_PA_dh A).measurable hmS),
              Measure.smul_apply, smul_eq_mul]
            have hsub : PA A ⁻¹' toMeasurable volume S ∩ Metric.ball x (dy k) ⊆
                (Metric.closedBall (0 : Z 4 2) R)ᶜ ∪
                  ⋃ q ∈ (dhNear k x ∩ dhGrid k R), (PA A ⁻¹' toMeasurable volume S ∩ dhCube k q) :=
              fun z ⟨hzS, hzb⟩ ↦ by
                by_cases hzR : z ∈ Metric.closedBall (0 : Z 4 2) R
                · exact Or.inr (mem_biUnion (Finset.mem_inter.mpr ⟨dhNear_covers k x z hzb, dhGrid_covers (by linarith) hzR⟩)
                    ⟨hzS, rfl⟩)
                · exact Or.inl hzR
            calc μ (PA A ⁻¹' toMeasurable volume S ∩ Metric.ball x (dy k))
                ≤ μ ((Metric.closedBall (0 : Z 4 2) R)ᶜ ∪
                    ⋃ q ∈ (dhNear k x ∩ dhGrid k R), (PA A ⁻¹' toMeasurable volume S ∩ dhCube k q)) := measure_mono hsub
              _ ≤ μ (Metric.closedBall (0 : Z 4 2) R)ᶜ +
                    μ (⋃ q ∈ (dhNear k x ∩ dhGrid k R), (PA A ⁻¹' toMeasurable volume S ∩ dhCube k q)) := measure_union_le _ _
              _ = μ (⋃ q ∈ (dhNear k x ∩ dhGrid k R), (PA A ⁻¹' toMeasurable volume S ∩ dhCube k q)) := by rw [hsupp, zero_add]
              _ ≤ ∑ q ∈ (dhNear k x ∩ dhGrid k R), μ (PA A ⁻¹' toMeasurable volume S ∩ dhCube k q) := measure_biUnion_finset_le _ _
              _ ≤ ∑ _q ∈ (dhNear k x ∩ dhGrid k R), (ENNReal.ofReal (bk k A) * volume (toMeasurable volume S)) := by
                  refine Finset.sum_le_sum fun q hq ↦ ?_
                  have h1 := hA k q (Finset.mem_inter.mp hq).2 (toMeasurable volume S)
                  rwa [Measure.map_apply (continuous_PA_dh A).measurable hmS,
                    Measure.restrict_apply ((continuous_PA_dh A).measurable hmS),
                    Measure.smul_apply, smul_eq_mul] at h1
              _ = ((dhNear k x ∩ dhGrid k R).card : ℝ≥0∞) * (ENNReal.ofReal (bk k A) * volume (toMeasurable volume S)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (729 : ℝ≥0∞) * (ENNReal.ofReal (bk k A) * volume (toMeasurable volume S)) := by
                  gcongr
                  exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans (dhNear_card k x).le
              _ = ENNReal.ofReal (729 * bk k A) * volume (toMeasurable volume S) := by
                  rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ = (ENNReal.ofReal (729 * bk k A) • volume) S := by
            simp only [Measure.smul_apply, smul_eq_mul, measure_toMeasurable]

private lemma ae_localBound
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    {R b M B D W : ℝ} (hR : 1 ≤ R) (hb : 0 < b)
    (hM : 0 < M) (hB : 0 < B) (hD : 0 < D) (hW : 0 < W)
    (hAnn : AnnularEstimate R b M B D) (hWeak : WeakEstimate b B W)
    (hsupp : μ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0)
    (hmass : μ univ ≤ ENNReal.ofReal M)
    (hball : HasBallBound μ 3.498 B) :
    ∀ᵐ A ∂volume.restrict (box 4 2 b), LocalBound μ A := by
  obtain ⟨H, a, hH, ha, ha0, hint, hmax⟩ :=
    local_maximal μ hR hb hM hB hD hW hAnn hWeak hsupp hmass hball
  have hw := ae_weightedSummable (volume.restrict (box 4 2 b)) a ha ha0
    (show (0 : ℝ) < 0.03 by norm_num) hH hint
  filter_upwards [hw, hmax] with A hwA hmA
  intro δ hδ hδ'
  obtain ⟨C, hC, hbound⟩ :=
    weightedSummable_bound hwA (fun j ↦ ha0 j A) hδ.le hδ'
  refine ⟨C, hC, ?_⟩
  intro k x
  refine (hmA k x).trans ?_
  intro S
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbound k)) _

private lemma dh_dyadic_radius {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ k : ℕ, r ≤ dy k ∧ dy k ≤ 2 * r := by
  classical
  have ht : Tendsto dy atTop (𝓝 0) := by
    unfold dy
    exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
  have hex : ∃ n : ℕ, dy n ≤ r := by
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
    exact ⟨n, le_of_lt hn⟩
  have hmin := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    rw [h] at hmin
    have hzero : dy 0 = 1 := by simp [dy]
    rw [hzero] at hmin
    exact False.elim (hr'.not_ge hmin)
  | succ k =>
    have hprev : ¬ dy k ≤ r :=
      Nat.find_min hex (show k < Nat.find hex by omega)
    rw [h, dy_succ] at hmin
    exact ⟨k, le_of_not_ge hprev, by linarith⟩

private lemma dh_ball_cover_of_null {S : Set (Z 4 2)}
    {δ : ℝ} (hδ : 0 < δ)
    (hnull : Measure.hausdorffMeasure δ S = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : ℕ → Z 4 2) (r : ℕ → ℝ),
      (∀ i, 0 < r i ∧ r i < 1) ∧
      S ⊆ ⋃ i, Metric.ball (x i) (r i) ∧
      ∀ s : Finset ℕ, ∑ i ∈ s, r i ^ δ < ε := by
  classical
  let b := ENNReal.ofReal (1 / 2 : ℝ)
  have hb : 0 < b := ENNReal.ofReal_pos.mpr (by norm_num)
  have hbt : b ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [Measure.hausdorffMeasure_apply] at hnull
  have hsmall := (iSup_le_iff.mp (iSup_le_iff.mp hnull.le b) hb).trans_lt
    (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < ε / 4 by positivity))
  rw [iInf_lt_iff] at hsmall
  obtain ⟨t, hsmall⟩ := hsmall
  rw [iInf_lt_iff] at hsmall
  obtain ⟨hcov, hsmall⟩ := hsmall
  rw [iInf_lt_iff] at hsmall
  obtain ⟨hdiam, hsum⟩ := hsmall
  let d : ℕ → ℝ := fun i ↦ (Metric.ediam (t i)).toReal
  have hd0 : ∀ i, 0 ≤ d i := fun _ ↦ ENNReal.toReal_nonneg
  have hfin : ∀ i, Metric.ediam (t i) ≠ ⊤ :=
    fun i ↦ ne_of_lt ((hdiam i).trans_lt (lt_top_iff_ne_top.mpr hbt))
  have hd : ∀ i, d i ≤ 1 / 2 := by
    intro i
    have h := ENNReal.toReal_mono hbt (hdiam i)
    unfold b at h
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    exact h
  have hcost : ∀ i,
      ENNReal.ofReal (d i ^ δ) ≤
        ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ δ := by
    intro i
    rcases (t i).eq_empty_or_nonempty with hi | hi
    · simp [d, hi, Real.zero_rpow hδ.ne']
    · refine le_iSup_of_le hi ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (hd0 i) hδ.le]
      unfold d
      rw [ENNReal.ofReal_toReal (hfin i)]
  have hdsum : ∀ s : Finset ℕ, ∑ i ∈ s, d i ^ δ ≤ ε / 4 := by
    intro s
    have hle : (∑ i ∈ s, ENNReal.ofReal (d i ^ δ)) ≤
        ENNReal.ofReal (ε / 4) := by
      refine (Finset.sum_le_sum (fun i _ ↦ hcost i)).trans ?_
      exact (ENNReal.sum_le_tsum s).trans hsum.le
    have hn : ∀ i, 0 ≤ d i ^ δ :=
      fun i ↦ Real.rpow_nonneg (hd0 i) _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hn i)] at hle
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hn i),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 4)] at h
    exact h
  have hpick : ∀ i : ℕ, ∃ (x : Z 4 2) (r : ℝ),
      (0 < r ∧ r < 1) ∧ t i ⊆ Metric.ball x r ∧
        r ^ δ ≤ d i ^ δ + ε / 4 * dy i := by
    intro i
    have hpos : 0 < ε / 4 * dy i := mul_pos (by positivity) (dy_pos i)
    have hc : Continuous (fun r : ℝ ↦ r ^ δ) :=
      continuous_id.rpow_const (fun _ ↦ Or.inr hδ.le)
    have ho : IsOpen {r : ℝ | r < 1 ∧ r ^ δ < d i ^ δ + ε / 4 * dy i} :=
      isOpen_lt continuous_id continuous_const |>.inter
        (isOpen_lt hc continuous_const)
    have hmem : d i ∈ {r : ℝ | r < 1 ∧ r ^ δ < d i ^ δ + ε / 4 * dy i} :=
      ⟨by linarith [hd i], by linarith⟩
    have hev : ∀ᶠ r in 𝓝[>] (d i),
        r < 1 ∧ r ^ δ < d i ^ δ + ε / 4 * dy i :=
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hmem)
    obtain ⟨r, ⟨hr1, hrc⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
    have hdr : d i < r := hr
    have hr0 := (hd0 i).trans_lt hdr
    rcases (t i).eq_empty_or_nonempty with hi | ⟨x, hx⟩
    · exact ⟨0, r, ⟨hr0, hr1⟩, by simp [hi], hrc.le⟩
    · refine ⟨x, r, ⟨hr0, hr1⟩, ?_, hrc.le⟩
      intro y hy
      rw [Metric.mem_ball, dist_edist]
      exact (ENNReal.toReal_mono (hfin i)
        (Metric.edist_le_ediam_of_mem hy hx)).trans_lt hdr
  choose x r hr hsub hrc using hpick
  refine ⟨x, r, hr, hcov.trans (iUnion_mono hsub), ?_⟩
  intro s
  have hdy : ∑ i ∈ s, dy i ≤ 2 := by
    have hs : Summable dy :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (hs.sum_le_tsum s (fun i _ ↦ (dy_pos i).le)).trans ?_
    unfold dy
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)]
    norm_num
  calc
    ∑ i ∈ s, r i ^ δ ≤ ∑ i ∈ s, (d i ^ δ + ε / 4 * dy i) :=
      Finset.sum_le_sum (fun i _ ↦ hrc i)
    _ = (∑ i ∈ s, d i ^ δ) + ε / 4 * ∑ i ∈ s, dy i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ε / 4 + ε / 4 * 2 :=
      add_le_add (hdsum s) (mul_le_mul_of_nonneg_left hdy (by positivity))
    _ < ε := by linarith

private lemma small_dyadic_cover {S : Set (Z 4 2)} (hS : IsCompact S)
    (hdim : dimH S < ENNReal.ofReal 0.03) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 0.03 ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (s : Finset ℕ) (x : ℕ → Z 4 2) (k : ℕ → ℕ),
          S ⊆ ⋃ i ∈ s, Metric.ball (x i) (dy (k i)) ∧
          ∑ i ∈ s, dy (k i) ^ δ < ε := by
  obtain ⟨δ, hdimδ, hδb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
  have hδ0 : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) :=
    lt_of_le_of_lt bot_le hdimδ
  have hδ : 0 < (δ : ℝ) := by
    exact_mod_cast hδ0
  have hδ' : (δ : ℝ) < 0.03 := by
    by_contra! h
    have hh := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_coe_nnreal] at hh
    exact hδb.not_ge hh
  have hnull := hausdorffMeasure_of_dimH_lt hdimδ
  refine ⟨δ, hδ, hδ', ?_⟩
  intro ε hε
  have hp : 0 < (2 : ℝ) ^ (δ : ℝ) := by positivity
  obtain ⟨x, r, hr, hcover, hsum⟩ :=
    dh_ball_cover_of_null hδ hnull (div_pos hε hp)
  choose k hk hk' using fun i ↦ dh_dyadic_radius (hr i).1 (hr i).2
  have hcover' : S ⊆ ⋃ i, Metric.ball (x i) (dy (k i)) := by
    refine hcover.trans (iUnion_mono fun i ↦ ?_)
    exact Metric.ball_subset_ball (hk i)
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover
    (fun i ↦ Metric.ball (x i) (dy (k i)))
    (fun _ ↦ Metric.isOpen_ball) hcover'
  refine ⟨s, x, k, hs, ?_⟩
  calc
    ∑ i ∈ s, dy (k i) ^ (δ : ℝ) ≤
        ∑ i ∈ s, (2 : ℝ) ^ (δ : ℝ) * r i ^ (δ : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hr i).1.le]
      exact Real.rpow_le_rpow (dy_pos _).le (hk' i) hδ.le
    _ = (2 : ℝ) ^ (δ : ℝ) * ∑ i ∈ s, r i ^ (δ : ℝ) := by
      rw [Finset.mul_sum]
    _ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hp).mp (hsum s)

private lemma fiber_cover_bound
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (K : Set (Z 4 2)) (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    (A : Mat 4 2) (f : E 2 → ℝ) (hf : Continuous f)
    (he : μ.map (PA A) = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (y : E 2) (s : Finset ℕ) (x : ℕ → Z 4 2) (k : ℕ → ℕ)
    (hcover : K ∩ PA A ⁻¹' {y} ⊆ ⋃ i ∈ s, Metric.ball (x i) (dy (k i)))
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hlocal : ∀ i ∈ s,
      (μ.restrict (Metric.ball (x i) (dy (k i)))).map (PA A) ≤
        ENNReal.ofReal (d i) • volume) :
    f y ≤ ∑ i ∈ s, d i := by
  by_contra! hlt
  obtain ⟨a, ha, hay⟩ := exists_between hlt
  let U : Set (Z 4 2) := ⋃ i ∈ s, Metric.ball (x i) (dy (k i))
  have hU : IsOpen U :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hT := continuous_PA_dh A
  have hclosed : IsClosed (PA A '' (K ∩ Uᶜ)) :=
    ((hK.inter_right hU.isClosed_compl).image hT).isClosed
  have hy : y ∉ PA A '' (K ∩ Uᶜ) := by
    rintro ⟨z, ⟨hzK, hzU⟩, hzy⟩
    exact hzU (hcover ⟨hzK, hzy⟩)
  let V : Set (E 2) :=
    (PA A '' (K ∩ Uᶜ))ᶜ ∩ {z | a < f z} ∩ Metric.ball y 1
  have hV : IsOpen V :=
    (hclosed.isOpen_compl.inter (isOpen_lt continuous_const hf)).inter
      Metric.isOpen_ball
  have hyV : y ∈ V := ⟨⟨hy, hay⟩, Metric.mem_ball_self (by norm_num)⟩
  have hVpos : 0 < volume V := hV.measure_pos volume ⟨y, hyV⟩
  have hVfin : volume V ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono ?_)
      (isCompact_closedBall y 1).measure_lt_top
    exact fun z hz ↦ Metric.ball_subset_closedBall hz.2
  have hlow : ENNReal.ofReal a * volume V ≤ (μ.map (PA A)) V := by
    rw [he, withDensity_apply _ hV.measurableSet, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (le_of_lt hz.1.2)
  have hpre : MeasurableSet (PA A ⁻¹' V) := hT.measurable hV.measurableSet
  have hsub : PA A ⁻¹' V ⊆
      Kᶜ ∪ ⋃ i ∈ s, (PA A ⁻¹' V ∩ Metric.ball (x i) (dy (k i))) := by
    intro z hz
    by_cases hzK : z ∈ K
    · right
      have hzU : z ∈ U := by
        by_contra h
        exact hz.1.1 ⟨z, ⟨hzK, h⟩, rfl⟩
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hzU
      exact mem_iUnion₂.mpr ⟨i, hi, hz, hzi⟩
    · exact Or.inl hzK
  have hupper : (μ.map (PA A)) V ≤
      ENNReal.ofReal (∑ i ∈ s, d i) * volume V := by
    rw [Measure.map_apply hT.measurable hV.measurableSet]
    calc
      _ ≤ μ (Kᶜ ∪ ⋃ i ∈ s,
          (PA A ⁻¹' V ∩ Metric.ball (x i) (dy (k i)))) := measure_mono hsub
      _ ≤ μ Kᶜ + μ (⋃ i ∈ s,
          (PA A ⁻¹' V ∩ Metric.ball (x i) (dy (k i)))) :=
        measure_union_le _ _
      _ = μ (⋃ i ∈ s, (PA A ⁻¹' V ∩ Metric.ball (x i) (dy (k i)))) := by
        rw [hsupp, zero_add]
      _ ≤ ∑ i ∈ s, μ (PA A ⁻¹' V ∩ Metric.ball (x i) (dy (k i))) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ s, ENNReal.ofReal (d i) * volume V := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hh := hlocal i hi V
        rw [Measure.map_apply hT.measurable hV.measurableSet,
          Measure.restrict_apply hpre, Measure.smul_apply, smul_eq_mul] at hh
        exact hh
      _ = _ := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hd i)]
  have hsum : 0 ≤ ∑ i ∈ s, d i := Finset.sum_nonneg (fun i _ ↦ hd i)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) (hlow.trans hupper)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hsum.trans ha.le),
    ENNReal.toReal_ofReal hsum] at hreal
  exact (mul_lt_mul_of_pos_right ha
    (ENNReal.toReal_pos hVpos.ne' hVfin)).not_ge hreal

private lemma fiber_dimension
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (K : Set (Z 4 2)) (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    (A : Mat 4 2) (f : E 2 → ℝ) (hf : Continuous f)
    (he : μ.map (PA A) = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hloc : LocalBound μ A) (y : E 2) (hy : 0 < f y) :
    ENNReal.ofReal 0.03 ≤ dimH (K ∩ PA A ⁻¹' {y}) := by
  by_contra! hdim
  have hcompact : IsCompact (K ∩ PA A ⁻¹' {y}) :=
    hK.inter_right (isClosed_singleton.preimage (continuous_PA_dh A))
  obtain ⟨δ, hδ, hδ', hcov⟩ := small_dyadic_cover hcompact hdim
  obtain ⟨C, hC, hC'⟩ := hloc δ hδ hδ'
  have hp : 0 < C + 1 := by linarith
  obtain ⟨s, x, k, hcover, hsum⟩ := hcov (f y / (C + 1)) (div_pos hy hp)
  have hn : ∀ i, 0 ≤ C * dy (k i) ^ δ :=
    fun i ↦ mul_nonneg hC (Real.rpow_nonneg (dy_pos _).le _)
  have hle := fiber_cover_bound μ K hK hsupp A f hf he y s x k hcover
    (fun i ↦ C * dy (k i) ^ δ) hn (fun i _ ↦ hC' (k i) (x i))
  rw [← Finset.mul_sum] at hle
  have hsum' := (lt_div_iff₀ hp).mp hsum
  have hnn : 0 ≤ ∑ i ∈ s, dy (k i) ^ δ :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (dy_pos _).le _
  nlinarith

private def ChartGood (μ : Measure (Z 4 2)) (K : Set (Z 4 2))
    (A : Mat 4 2) : Prop :=
  ∃ f : E 2 → ℝ, (∀ y, 0 ≤ f y) ∧
    μ.map (PA A) = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
    Regular f ∧
    ∀ y, 0 < f y → ENNReal.ofReal 0.03 ≤ dimH (K ∩ PA A ⁻¹' {y})

private lemma chart_bounded (hKM : KakeyaMaximal3D)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (K : Set (Z 4 2)) (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    {B b : ℝ} (hB : 0 < B) (hb : 0 < b)
    (hball : HasBallBound μ 3.498 B) :
    ∀ᵐ A ∂volume.restrict (box 4 2 b), ChartGood μ K A := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Z 4 2)
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  have hKR : K ⊆ Metric.closedBall (0 : Z 4 2) R :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  have hs : μ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hKR) hsupp
  let M := (μ univ).toReal + 1
  have hM : 0 < M := by
    unfold M
    positivity
  have hm : μ univ ≤ ENNReal.ofReal M := by
    have hfin : μ univ ≠ ⊤ := measure_ne_top μ univ
    calc
      μ univ = ENNReal.ofReal (μ univ).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by unfold M; linarith)
  obtain ⟨D, W, hD, hW, hAnn, hWeak⟩ :=
    obtain_estimates hKM hR hb hM hB
  have hdens := ae_density μ hR hb hD hAnn hs hm hball
  have hloc := ae_localBound μ hR hb hM hB hD hW hAnn hWeak hs hm hball
  filter_upwards [hdens, hloc] with A hd hl
  obtain ⟨f, hn, he, hf⟩ := hd
  exact ⟨f, hn, he, hf, fiber_dimension μ K hK hsupp A f
    (regular_continuous hf) he hl⟩

private lemma mem_some_box (A : Mat 4 2) :
    ∃ n : ℕ, A ∈ box 4 2 ((n : ℝ) + 1) := by
  let g : Fin 2 × Fin 4 → ℝ := fun p ↦ |A p.1 p.2|
  obtain ⟨r, hr⟩ := (Set.finite_range g).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine ⟨n, ?_⟩
  intro i j
  have hij : |A i j| ≤ r := hr ⟨(i, j), rfl⟩
  linarith

private lemma chart_all (hKM : KakeyaMaximal3D)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (K : Set (Z 4 2)) (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    {B : ℝ} (hB : 0 < B) (hball : HasBallBound μ 3.498 B) :
    ∀ᵐ A : Mat 4 2, ChartGood μ K A := by
  have h : ∀ n : ℕ, ∀ᵐ A : Mat 4 2,
      A ∈ box 4 2 ((n : ℝ) + 1) → ChartGood μ K A := by
    intro n
    exact (ae_restrict_iff' (measurableSet_box_dh _)).mp
      (chart_bounded hKM μ K hK hsupp hB (by positivity) hball)
  filter_upwards [ae_all_iff.2 h] with A hA
  obtain ⟨n, hn⟩ := mem_some_box A
  exact hA n hn

private def splitSix : E 6 ≃L[ℝ] Z 4 2 :=
  (glue 2 4).symm.trans (ContinuousLinearEquiv.prodComm ℝ (E 2) (E 4))

private def outputLinear (A : Mat 4 2) : Z 4 2 →ₗ[ℝ] E 2 where
  toFun := PA A
  map_add' x y := by
    simp only [PA, Prod.snd_add, Prod.fst_add, map_add]
    abel
  map_smul' c x := by
    simp [PA, smul_sub]

private def outputSix (A : Mat 4 2) : E 6 →L[ℝ] E 2 :=
  (outputLinear A).toContinuousLinearMap.comp splitSix.toContinuousLinearMap

private lemma outputSix_apply (A : Mat 4 2) (x : E 6) :
    outputSix A x = PA A (splitSix x) := rfl

private lemma map_ball_bound
    (ρ : Measure (E 6)) [IsFiniteMeasure ρ]
    (C : ℝ) (hC : 0 < C)
    (hball : ∀ (x : E 6) (r : ℝ), 0 < r → r ≤ 1 →
      ρ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ (3.498 : ℝ))) :
    ∃ B : ℝ, 0 < B ∧ HasBallBound (ρ.map splitSix) 3.498 B := by
  let L := ‖splitSix.symm.toContinuousLinearMap‖ + 1
  let M := (ρ univ).toReal + 1
  have hL : 0 < L := by unfold L; positivity
  have hM : 0 < M := by unfold M; positivity
  have hm : ρ univ ≤ ENNReal.ofReal M := by
    calc
      ρ univ = ENNReal.ofReal (ρ univ).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top ρ univ)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by unfold M; linarith)
  refine ⟨(C + M) * L ^ (3.498 : ℝ), by positivity, ?_⟩
  intro z r hr _
  rw [Measure.map_apply splitSix.continuous.measurable measurableSet_closedBall]
  have hsub : splitSix ⁻¹' Metric.closedBall z r ⊆
      Metric.closedBall (splitSix.symm z) (L * r) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hx' : ‖splitSix x - z‖ ≤ r := by
      simpa only [mem_preimage, Metric.mem_closedBall, dist_eq_norm] using hx
    have hopp := splitSix.symm.toContinuousLinearMap.le_opNorm (splitSix x - z)
    change ‖splitSix.symm (splitSix x - z)‖ ≤
      ‖splitSix.symm.toContinuousLinearMap‖ * ‖splitSix x - z‖ at hopp
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply] at hopp
    exact hopp.trans (mul_le_mul
      (show ‖splitSix.symm.toContinuousLinearMap‖ ≤ L by unfold L; linarith)
      hx' (norm_nonneg _) hL.le)
  have he : (C + M) * L ^ (3.498 : ℝ) * r ^ (3.498 : ℝ) =
      (C + M) * (L * r) ^ (3.498 : ℝ) := by
    rw [Real.mul_rpow hL.le hr.le, mul_assoc]
  rw [he]
  by_cases hsmall : L * r ≤ 1
  · refine (measure_mono hsub).trans
      ((hball _ _ (mul_pos hL hr) hsmall).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (mul_pos hL hr).le _)
  · refine (measure_mono (subset_univ _)).trans (hm.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hone : 1 ≤ (L * r) ^ (3.498 : ℝ) :=
      Real.one_le_rpow (le_of_not_ge hsmall) (by norm_num)
    calc
      M ≤ C + M := by linarith
      _ ≤ (C + M) * (L * r) ^ (3.498 : ℝ) :=
        le_mul_of_one_le_right (by positivity) hone

private lemma split_supp (ρ : Measure (E 6))
    (F : Set (E 6)) (hF : IsCompact F) (hsupp : ρ Fᶜ = 0) :
    (ρ.map splitSix) (splitSix '' F)ᶜ = 0 := by
  rw [Measure.map_apply splitSix.continuous.measurable
    (hF.image splitSix.continuous).isClosed.measurableSet.compl]
  apply measure_mono_null _ hsupp
  intro x hx hxF
  exact hx ⟨x, hxF, rfl⟩

open MeasureTheory.Measure in
private lemma dh_map_haar
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃L[ℝ] Y) (μ : Measure X) [μ.IsAddHaarMeasure] :
    (μ.map e).IsAddHaarMeasure := by
  haveI : IsFiniteMeasureOnCompacts (μ.map e) := by
    constructor
    intro K hK
    rw [Measure.map_apply e.continuous.measurable hK.isClosed.measurableSet]
    have hpre : e ⁻¹' K = e.symm '' K := by
      ext x
      constructor
      · intro hx
        exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
    rw [hpre]
    exact (hK.image e.symm.continuous).measure_lt_top
  haveI : Measure.IsOpenPosMeasure (μ.map e) := by
    constructor
    intro U hU hne
    rw [Measure.map_apply e.continuous.measurable hU.measurableSet]
    obtain ⟨y, hy⟩ := hne
    exact ((hU.preimage e.continuous).measure_pos μ
      ⟨e.symm y, by simpa using hy⟩).ne'
  haveI : Measure.IsAddLeftInvariant (μ.map e) := by
    constructor
    intro y
    have he : (fun z : Y ↦ y + z) ∘ e =
        e ∘ (fun x : X ↦ e.symm y + x) := by
      funext x
      simp
    rw [Measure.map_map (by fun_prop) e.continuous.measurable, he,
      ← Measure.map_map e.continuous.measurable (by fun_prop),
      map_add_left_eq_self]
  constructor <;> infer_instance

private lemma dh_haar_smul
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν := by
  let K : TopologicalSpace.PositiveCompacts X :=
    ⟨⟨Metric.closedBall (0 : X) 1, isCompact_closedBall _ _⟩,
      ⟨0, mem_interior_iff_mem_nhds.mpr
        (Metric.closedBall_mem_nhds _ (by norm_num))⟩⟩
  have hK : ∀ (η : Measure X) [η.IsAddHaarMeasure],
      0 < η (K : Set X) ∧ η (K : Set X) ≠ ⊤ := by
    intro η _
    change 0 < η (Metric.closedBall (0 : X) 1) ∧
      η (Metric.closedBall (0 : X) 1) ≠ ⊤
    have hp : 0 < η (Metric.ball (0 : X) 1) :=
      Metric.isOpen_ball.measure_pos η ⟨0, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨hp.trans_le (measure_mono Metric.ball_subset_closedBall),
      (isCompact_closedBall (0 : X) 1).measure_lt_top.ne⟩
  let a := μ (K : Set X)
  let b := ν (K : Set X)
  have ha : 0 < a ∧ a ≠ ⊤ := hK μ
  have hb : 0 < b ∧ b ≠ ⊤ := hK ν
  have hμ : μ = a • Measure.addHaarMeasure K :=
    Measure.addHaarMeasure_unique μ K
  have hν : ν = b • Measure.addHaarMeasure K :=
    Measure.addHaarMeasure_unique ν K
  refine ⟨a.toReal / b.toReal,
    div_pos (ENNReal.toReal_pos ha.1.ne' ha.2)
      (ENNReal.toReal_pos hb.1.ne' hb.2), ?_⟩
  have he : ENNReal.ofReal (a.toReal / b.toReal) * b = a := by
    rw [← ENNReal.toReal_div,
      ENNReal.ofReal_toReal (ENNReal.div_ne_top ha.2 hb.1.ne'),
      ENNReal.div_mul_cancel hb.1.ne' hb.2]
  calc
    μ = a • Measure.addHaarMeasure K := hμ
    _ = ENNReal.ofReal (a.toReal / b.toReal) •
        (b • Measure.addHaarMeasure K) := by
      rw [smul_smul, he]
    _ = ENNReal.ofReal (a.toReal / b.toReal) • ν :=
      congrArg (fun η : Measure X ↦
        ENNReal.ofReal (a.toReal / b.toReal) • η) hν.symm

private lemma ae_neg_transpose {p : Mat 4 2 → Prop}
    (hp : ∀ᵐ A : Mat 4 2, p A) :
    ∀ᵐ B : Mat 2 4, p (-B.transpose) := by
  let e : (Fin 4 → Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → Fin 4 → ℝ) :=
    { toFun := fun B i j ↦ -B j i
      invFun := fun A i j ↦ -A j i
      left_inv := by
        intro B
        funext i j
        exact neg_neg _
      right_inv := by
        intro A
        funext i j
        exact neg_neg _
      map_add' := by
        intro B C
        funext i j
        simp [add_comm]
      map_smul' := by
        intro c B
        funext i j
        simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  haveI : ((volume : Measure (Fin 4 → Fin 2 → ℝ)).map e).IsAddHaarMeasure :=
    dh_map_haar e volume
  obtain ⟨c, _, he⟩ := dh_haar_smul
    ((volume : Measure (Fin 4 → Fin 2 → ℝ)).map e)
    (volume : Measure (Fin 2 → Fin 4 → ℝ))
  let q : (Fin 2 → Fin 4 → ℝ) → Prop := fun A ↦ p (Matrix.of A)
  have hq : ∀ᵐ A : Fin 2 → Fin 4 → ℝ, q A := hp
  have hp' : ∀ᵐ A ∂(volume : Measure (Fin 4 → Fin 2 → ℝ)).map e, q A := by
    rw [he, ae_iff, Measure.smul_apply, smul_eq_mul]
    have hnull : (volume : Measure (Fin 2 → Fin 4 → ℝ)) {A | ¬ q A} = 0 :=
      ae_iff.mp hq
    rw [hnull, mul_zero]
  have hpre : ∀ᵐ B : Fin 4 → Fin 2 → ℝ, q (e B) :=
    ae_of_ae_map e.continuous.aemeasurable hp'
  exact hpre

private lemma glue_inner_dh (a b : Z 2 4) :
    inner ℝ (glue 2 4 a) (glue 2 4 b) =
      inner ℝ a.1 b.1 + inner ℝ a.2 b.2 := by
  change (∑ i : Fin (2 + 4), inner ℝ
    (Fin.append (fun j ↦ a.1 j) (fun j ↦ a.2 j) i)
    (Fin.append (fun j ↦ b.1 j) (fun j ↦ b.2 j) i)) =
      (∑ i : Fin 2, inner ℝ (a.1 i) (b.1 i)) +
        ∑ i : Fin 4, inner ℝ (a.2 i) (b.2 i)
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private lemma splitSix_glue (z : Z 2 4) :
    splitSix (glue 2 4 z) = (z.2, z.1) := by
  change (((glue 2 4).symm (glue 2 4 z)).2,
    ((glue 2 4).symm (glue 2 4 z)).1) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

private lemma graph_inner_dh (B : Mat 2 4) (x : E 6) (u : E 2) :
    inner ℝ x (glue 2 4 (u, Matrix.toEuclideanLin B u)) =
      inner ℝ (outputSix (-B.transpose) x) u := by
  obtain ⟨z, rfl⟩ := (glue 2 4).surjective x
  rw [glue_inner_dh, outputSix_apply, splitSix_glue]
  change inner ℝ z.1 u + inner ℝ z.2 (Matrix.toEuclideanLin B u) =
    inner ℝ (z.1 - Matrix.toEuclideanLin (-B.transpose) z.2) u
  have htr : Matrix.conjTranspose B = B.transpose := by
    ext i j
    simp
  have hadj : Matrix.toEuclideanLin B.transpose =
      (Matrix.toEuclideanLin B).adjoint := by
    rw [← htr]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
  rw [map_neg, LinearMap.neg_apply, sub_neg_eq_add, inner_add_left,
    hadj, LinearMap.adjoint_inner_left]

private lemma graph_area_dh
    (P : Gr 6 2) (T : E 6 →L[ℝ] E 2) (J : E 2 →L[ℝ] E 6)
    (hTJ : ∀ u, T (J u) = u)
    (hproj : ∀ x, J (T x) = orthoProj P x)
    (hfix : ∀ y ∈ (P.1 : Set (E 6)), J (T y) = y) :
    ∃ c : ℝ, 0 < c ∧
      (volume : Measure (E 2)).map J = ENNReal.ofReal c • areaOnPlane P := by
  have hmem : ∀ u, J u ∈ P.1 := by
    intro u
    have h := P.1.starProjection_apply_mem (J u)
    change orthoProj P (J u) ∈ P.1 at h
    rwa [← hproj, hTJ] at h
  let e : E 2 ≃L[ℝ] P.1 :=
    { toFun := fun u ↦ ⟨J u, hmem u⟩
      invFun := fun y ↦ T (y : E 6)
      left_inv := hTJ
      right_inv := fun y ↦ Subtype.ext (hfix y y.2)
      map_add' := fun u v ↦ Subtype.ext (map_add J u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul J c u)
      continuous_toFun := J.continuous.subtype_mk hmem
      continuous_invFun := T.continuous.comp continuous_subtype_val }
  let ηP : Measure P.1 := Measure.hausdorffMeasure (2 : ℝ)
  haveI : ηP.IsAddHaarMeasure := by
    let b : OrthonormalBasis (Fin 2) ℝ P.1 :=
      (stdOrthonormalBasis ℝ P.1).reindex (finCongr P.2)
    let u : E 2 ≃ₗᵢ[ℝ] P.1 := b.repr.symm
    let η : Measure (E 2) := Measure.hausdorffMeasure (2 : ℝ)
    haveI : η.IsAddHaarMeasure := by
      unfold η
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
      infer_instance
    have hu : η.map u = ηP := by
      unfold η ηP
      rw [u.isometry.map_hausdorffMeasure (Or.inr u.surjective),
        u.surjective.range_eq, Measure.restrict_univ]
    have hm : (η.map u).IsAddHaarMeasure :=
      dh_map_haar u.toContinuousLinearEquiv η
    rwa [hu] at hm
  haveI : ((volume : Measure (E 2)).map e).IsAddHaarMeasure :=
    dh_map_haar e volume
  obtain ⟨c, hc, he⟩ :=
    dh_haar_smul ((volume : Measure (E 2)).map e) ηP
  let ι : P.1 → E 6 := Subtype.val
  have hi : Isometry ι := isometry_subtype_coe
  have hrange : range ι = (P.1 : Set (E 6)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
  have harea : ηP.map ι = areaOnPlane P := by
    unfold ηP areaOnPlane
    rw [hi.map_hausdorffMeasure (Or.inl (by norm_num : (0 : ℝ) ≤ 2)),
      hrange]
  have hmap : (volume : Measure (E 2)).map J =
      ((volume : Measure (E 2)).map e).map ι := by
    rw [Measure.map_map hi.continuous.measurable e.continuous.measurable]
    rfl
  refine ⟨c, hc, ?_⟩
  rw [hmap, he, Measure.map_smul, harea]
  exact hi.continuous.aemeasurable

private lemma graph_coordinates
    (P : Gr 6 2) (B : Mat 2 4)
    (hgraph : ∀ z : Z 2 4,
      glue 2 4 z ∈ P.1 ↔ z.2 = Matrix.toEuclideanLin B z.1) :
    ∃ (J : E 2 →L[ℝ] E 6) (c : ℝ), 0 < c ∧
      (∀ u, outputSix (-B.transpose) (J u) = u) ∧
      (∀ x, J (outputSix (-B.transpose) x) = orthoProj P x) ∧
      (∀ y ∈ (P.1 : Set (E 6)), J (outputSix (-B.transpose) y) = y) ∧
      (volume : Measure (E 2)).map J = ENNReal.ofReal c • areaOnPlane P := by
  let T := outputSix (-B.transpose)
  let L : E 2 →L[ℝ] E 6 :=
    (glue 2 4).toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (E 2) (E 4))
  let J : E 2 →L[ℝ] E 6 := (orthoProj P).comp L
  have hL : ∀ u, T (L u) = u := by
    intro u
    change outputSix (-B.transpose) (glue 2 4 (u, 0)) = u
    rw [outputSix_apply, splitSix_glue]
    simp [PA]
  have hzero : ∀ x, T x = 0 → orthoProj P x = 0 := by
    intro x hx
    change P.1.starProjection x = (0 : E 6)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K := P.1) (P.1.zero_mem) ?_
    intro w hw
    obtain ⟨z, rfl⟩ := (glue 2 4).surjective w
    have hz := (hgraph z).mp hw
    have he : z = (z.1, Matrix.toEuclideanLin B z.1) :=
      Prod.ext rfl hz
    rw [sub_zero, he, graph_inner_dh]
    change inner ℝ (T x) z.1 = 0
    rw [hx, inner_zero_left]
  have hTproj : ∀ x, T (orthoProj P x) = T x := by
    intro x
    have horth : ∀ u : E 2, inner ℝ (T (x - orthoProj P x)) u = 0 := by
      intro u
      change inner ℝ (outputSix (-B.transpose) (x - orthoProj P x)) u = 0
      rw [← graph_inner_dh]
      exact P.1.starProjection_inner_eq_zero x _
        ((hgraph (u, Matrix.toEuclideanLin B u)).mpr rfl)
    have hz := inner_self_eq_zero.mp (horth (T (x - orthoProj P x)))
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  have hTJ : ∀ u, T (J u) = u := by
    intro u
    change T (orthoProj P (L u)) = u
    rw [hTproj, hL]
  have hproj : ∀ x, J (T x) = orthoProj P x := by
    intro x
    have hz := hzero (L (T x) - x) (by rw [map_sub, hL, sub_self])
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  have hfix : ∀ y ∈ (P.1 : Set (E 6)), J (T y) = y := by
    intro y hy
    rw [hproj]
    change P.1.starProjection y = y
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K := P.1) hy ?_
    intro w hw
    simp
  obtain ⟨c, hc, harea⟩ := graph_area_dh P T J hTJ hproj hfix
  exact ⟨J, c, hc, hTJ, hproj, hfix, harea⟩

private lemma transport_density
    (P : Gr 6 2) (T : E 6 →L[ℝ] E 2) (J : E 2 →L[ℝ] E 6)
    {c : ℝ} (hc : 0 < c)
    (hTJ : ∀ u, T (J u) = u)
    (harea : (volume : Measure (E 2)).map J = ENNReal.ofReal c • areaOnPlane P)
    (f : E 2 → ℝ) (hf : Continuous f) :
    (volume.withDensity (fun u ↦ ENNReal.ofReal (f u))).map J =
      (areaOnPlane P).withDensity (fun y ↦ ENNReal.ofReal (c * f (T y))) := by
  let g : E 6 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (f (T y))
  have hg : Measurable g := (hf.comp T.continuous).measurable.ennreal_ofReal
  have hJ := J.continuous.measurable
  have hmap : (volume.withDensity (fun u ↦ ENNReal.ofReal (f u))).map J =
      ((volume : Measure (E 2)).map J).withDensity g := by
    ext S hS
    rw [Measure.map_apply hJ hS, withDensity_apply _ (hJ hS),
      withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_map (hg.indicator hS) hJ, ← lintegral_indicator (hJ hS)]
    apply lintegral_congr
    intro u
    by_cases hu : J u ∈ S
    · simp [Set.indicator_of_mem, hu, g, hTJ]
    · simp [Set.indicator_of_notMem, hu]
  rw [hmap, harea]
  ext S hS
  rw [withDensity_apply _ hS, withDensity_apply _ hS,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  simp_rw [ENNReal.ofReal_mul hc.le]
  rw [lintegral_const_mul _ hg]

private lemma split_fiber_dimension
    (F : Set (E 6)) (A : Mat 4 2)
    (P : Gr 6 2) (J : E 2 →L[ℝ] E 6)
    (hproj : ∀ x, J (outputSix A x) = orthoProj P x)
    (y : E 6) (hy : J (outputSix A y) = y) :
    dimH ((splitSix '' F) ∩ PA A ⁻¹' {outputSix A y}) ≤
      dimH (F ∩ orthoProj P ⁻¹' {y}) := by
  have hsub : (splitSix '' F) ∩ PA A ⁻¹' {outputSix A y} ⊆
      splitSix '' (F ∩ orthoProj P ⁻¹' {y}) := by
    rintro z ⟨⟨x, hx, rfl⟩, hz⟩
    have he : outputSix A x = outputSix A y := hz
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    change orthoProj P x = y
    rw [← hproj, he, hy]
  exact (dimH_mono hsub).trans
    (splitSix.toContinuousLinearMap.lipschitz.dimH_image_le _)

private lemma plane_of_chart
    (ρ : Measure (E 6)) [IsFiniteMeasure ρ]
    (F : Set (E 6)) (P : Gr 6 2) (B : Mat 2 4)
    (hgraph : ∀ z : Z 2 4,
      glue 2 4 z ∈ P.1 ↔ z.2 = Matrix.toEuclideanLin B z.1)
    (hgood : ChartGood (ρ.map splitSix) (splitSix '' F) (-B.transpose)) :
    ∃ f : E 6 → ℝ,
      (∀ y, 0 ≤ f y) ∧
      ρ.map (orthoProj P) = (areaOnPlane P).withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
      (∀ γ : ℝ≥0, 0 < (γ : ℝ) → (γ : ℝ) < 0.0003 →
        ∃ C_h : ℝ≥0, HolderWith C_h γ (fun y : P.1 ↦ f (y : E 6))) ∧
      (∀ y ∈ (P.1 : Set (E 6)), 0 < f y →
        ENNReal.ofReal 0.03 ≤ dimH (F ∩ orthoProj P ⁻¹' {y})) := by
  obtain ⟨J, c, hc, hTJ, hproj, hfix, harea⟩ := graph_coordinates P B hgraph
  obtain ⟨f, hfn, hfe, hfr, hfd⟩ := hgood
  let A : Mat 4 2 := -B.transpose
  let T := outputSix A
  refine ⟨fun y ↦ c * f (T y), fun y ↦ mul_nonneg hc.le (hfn _), ?_, ?_, ?_⟩
  · have hm : ρ.map T = volume.withDensity (fun u ↦ ENNReal.ofReal (f u)) := by
      rw [← hfe, Measure.map_map (continuous_PA_dh _).measurable
        splitSix.continuous.measurable]
      rfl
    calc
      ρ.map (orthoProj P) = (ρ.map T).map J := by
        rw [Measure.map_map J.continuous.measurable T.continuous.measurable]
        congr 1
        exact funext fun x ↦ (hproj x).symm
      _ = (volume.withDensity (fun u ↦ ENNReal.ofReal (f u))).map J := by rw [hm]
      _ = _ := transport_density P T J hc hTJ harea f (regular_continuous hfr)
  · have hdist : ∀ x y : P.1,
        dist (T (x : E 6)) (T (y : E 6)) ≤ ‖T‖ * dist x y := by
      intro x y
      change dist (T (x : E 6)) (T (y : E 6)) ≤
        ‖T‖ * dist (x : E 6) (y : E 6)
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact T.le_opNorm _
    have hr := regular_comp_mul hfr (fun x : P.1 ↦ T (x : E 6))
      (norm_nonneg T) hdist hc.le
    exact regular_holder hr
  · intro y hy hpos
    have hfpos : 0 < f (T y) := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hc.le h)) hpos
    exact (hfd (T y) hfpos).trans
      (split_fiber_dimension F A P J hproj y (hfix y hy))

/-- **Theorem 1.3 (`kak:density`) proved from `lemma_kakang_annulus` and `kakang_weak`.** -/
theorem theorem_1_3_proved (hKM : KakeyaMaximal3D)
    (ρ : Measure (E 6)) [IsFiniteMeasure ρ]
    (F : Set (E 6)) (hF : IsCompact F) (hsupp : ρ Fᶜ = 0)
    (C : ℝ) (hC : 0 < C)
    (hball : ∀ (x : E 6) (r : ℝ), 0 < r → r ≤ 1 →
      ρ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ (3.498 : ℝ))) :
    ∀ᵐ P ∂grassmannian 6 2 (by decide),
      ∃ f : E 6 → ℝ,
        (∀ y, 0 ≤ f y) ∧
        ρ.map (orthoProj P) = (areaOnPlane P).withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
        (∀ γ : ℝ≥0, 0 < (γ : ℝ) → (γ : ℝ) < 0.0003 →
          ∃ C_h : ℝ≥0, HolderWith C_h γ (fun y : P.1 ↦ f (y : E 6))) ∧
        (∀ y ∈ (P.1 : Set (E 6)), 0 < f y →
          ENNReal.ofReal 0.03 ≤ dimH (F ∩ orthoProj P ⁻¹' {y})) := by
  obtain ⟨B, hB, hball'⟩ := map_ball_bound ρ C hC hball
  have hchart := chart_all hKM (ρ.map splitSix) (splitSix '' F)
    (hF.image splitSix.continuous) (split_supp ρ F hF hsupp) hB hball'
  have htrans := ae_neg_transpose hchart
  let N : Set (Mat 2 4) :=
    {A | ¬ ChartGood (ρ.map splitSix) (splitSix '' F) (-A.transpose)}
  have hN : volume N = 0 := ae_iff.mp htrans
  have hg := ae_graph 2 4 hN
  filter_upwards [hg] with P hP
  obtain ⟨A, hA, hgraph⟩ := hP
  have hgood : ChartGood (ρ.map splitSix) (splitSix '' F) (-A.transpose) := by
    by_contra h
    exact hA h
  exact plane_of_chart ρ F P A hgraph hgood

end CodimTwo.Kakeya
