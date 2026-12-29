-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.SlabDefs
import Mathlib.Analysis.Fourier.Inversion

/-!
# Part V: Centered Scalar Slab Tail & Angular Union Estimates (Zero Sorry)

Proves the centered scalar slab tail bound (`kakang_slab_bound_of_inv`, exponent `-3.98`),
angular union bound (`kakang_angle_union_of_inv`, exponent `-2.77`), and their scale-invariant
rescaled versions (`kakang_slab_bound_rescaled_of_inv`, `kakang_angle_union_rescaled_of_inv`),
conditional on `HasInverseMoment0994`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators FourierTransform

namespace CodimTwo.Kakeya

open KPlane CodimTwo

/-- Hypothesis encapsulating the 4-volume inverse moment bound at exponent `-0.994`. -/
def HasInverseMoment0994 (R C_ball s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
      σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
      HasBallBound σ s C_ball →
      ∀ r0 : ℝ, 0 < r0 →
        (∫⁻ x, ∫⁻ q, ENNReal.ofReal
          ((max (vol4 x q) (r0 ^ 4)) ^ (-(0.994 : ℝ)))
            ∂((σ.prod σ).prod (σ.prod σ)) ∂σ) ≤
          ENNReal.ofReal (C * (σ univ).toReal)

private abbrev PSPoint := ℝ × E 4 × Z 4 2

private def psAngles : Set ℝ := Set.Icc 0 (2 * Real.pi)

private def psLaw (B : ℝ) (σ : Measure (Z 4 2)) : Measure PSPoint :=
  (volume.restrict psAngles).prod
    ((volume.restrict (Metric.closedBall (0 : E 4) B)).prod σ)

private def psForm (p : PSPoint) (y : Z 4 2) : ℝ :=
  slabDot p.1 p.2.1 (y - p.2.2)

private def psValue (σ : Measure (Z 4 2)) (f : Z 4 2 → ℝ) (t : ℝ) : ℝ :=
  (∫ y, Real.exp (1 - |f y| / t) ∂σ) / t

private def psField (σ : Measure (Z 4 2)) (t : ℝ) (p : PSPoint) : ℝ :=
  psValue σ (psForm p) t

private def psOsc (σ : Measure (Z 4 2)) (L t : ℝ) (p : PSPoint) : ℝ :=
  (psField σ t p - psField σ (16 * t) p) ^ 2 /
    (L + psField σ (16 * t) p)

private lemma ps_unit_cont : Continuous unitDir2 := by
  unfold unitDir2
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> simp <;> fun_prop

private lemma ps_form_cont :
    Continuous (fun z : PSPoint × Z 4 2 ↦ psForm z.1 z.2) := by
  unfold psForm slabDot
  have hu := ps_unit_cont
  fun_prop

set_option maxHeartbeats 800000 in
private lemma ps_form_cont_right (p : PSPoint) : Continuous (psForm p) := by
  unfold psForm slabDot
  fun_prop

private lemma ps_field_meas (σ : Measure (Z 4 2)) [IsFiniteMeasure σ] (t : ℝ) :
    Measurable (psField σ t) := by
  have hc : Continuous (fun z : PSPoint × Z 4 2 ↦
      Real.exp (1 - |psForm z.1 z.2| / t)) := by
    exact (continuous_const.sub (ps_form_cont.abs.div_const t)).rexp
  have hi : Measurable (fun p : PSPoint ↦
      ∫ y, Real.exp (1 - |psForm p y| / t) ∂σ) := by
    first
    | exact (hc.stronglyMeasurable.integral_prod_right).measurable
    | exact (hc.stronglyMeasurable.integral_prod_right').measurable
  exact hi.div_const t

private lemma ps_osc_meas (σ : Measure (Z 4 2)) [IsFiniteMeasure σ] (L t : ℝ) :
    Measurable (psOsc σ L t) := by
  unfold psOsc
  exact (((ps_field_meas σ t).sub (ps_field_meas σ (16 * t))).pow_const 2).div
    (measurable_const.add (ps_field_meas σ (16 * t)))

private lemma ps_value_nonneg (σ : Measure (Z 4 2)) (f : Z 4 2 → ℝ)
    {t : ℝ} (ht : 0 < t) : 0 ≤ psValue σ f t := by
  unfold psValue
  exact div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) ht.le

private lemma ps_exp_int (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {f : Z 4 2 → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ Real.exp (1 - |f y| / t)) σ := by
  refine (integrable_const (μ := σ) (Real.exp 1)).mono'
    (by exact (continuous_const.sub (hf.abs.div_const t)).rexp.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (abs_nonneg _) ht.le))

private lemma ps_value_of_slab (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {f : Z 4 2 → ℝ} (hf : Continuous f) {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (h : ENNReal.ofReal (L * t) < σ {y | |f y| ≤ t}) :
    L ≤ psValue σ f t := by
  let S : Set (Z 4 2) := {y | |f y| ≤ t}
  have hm : MeasurableSet S := (isClosed_le hf.abs continuous_const).measurableSet
  have hmass : L * t < (σ S).toReal := by
    have h' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (measure_ne_top σ S)).mpr h
    simpa [ENNReal.toReal_ofReal (mul_nonneg hL.le ht.le)] using h'
  have hle : (σ S).toReal ≤ ∫ y, Real.exp (1 - |f y| / t) ∂σ := by
    calc
      (σ S).toReal = ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y ∂σ := by
        rw [integral_indicator hm, setIntegral_const]
        simp [Measure.real]
      _ ≤ ∫ y, Real.exp (1 - |f y| / t) ∂σ := by
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hm)
          (ps_exp_int σ hf ht) ?_
        intro y
        by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem hy]
          have hy' : |f y| ≤ t := hy
          exact Real.one_le_exp_iff.mpr
            (sub_nonneg.mpr ((div_le_one ht).mpr hy'))
        · rw [Set.indicator_of_notMem hy]
          exact (Real.exp_pos _).le
  exact (le_div_iff₀ ht).mpr (hmass.le.trans hle)

private lemma ps_move (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {f g : Z 4 2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    {δ t : ℝ} (ht : 0 < t)
    (hfg : ∀ᵐ y ∂σ, |f y - g y| ≤ δ * t) :
    (1 - δ) * psValue σ f t ≤ psValue σ g t := by
  unfold psValue
  rw [← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right
    (integral_mono_ae ((ps_exp_int σ hf ht).const_mul _) (ps_exp_int σ hg ht) ?_) ht.le
  filter_upwards [hfg] with y hy
  have ha : |g y| ≤ |f y| + δ * t := by
    calc
      |g y| = |f y + (g y - f y)| := by ring_nf
      _ ≤ |f y| + |g y - f y| := abs_add_le _ _
      _ ≤ |f y| + δ * t := by rw [abs_sub_comm]; gcongr
  have hb : |g y| / t ≤ |f y| / t + δ := by
    rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    exact ha
  calc
    (1 - δ) * Real.exp (1 - |f y| / t) ≤
        Real.exp (-δ) * Real.exp (1 - |f y| / t) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (-δ)]
    _ ≤ Real.exp (1 - |g y| / t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

private def psScale (T : ℝ) (n : ℕ) : ℝ := T * (1 / 16 : ℝ) ^ n

private def psCut (n : ℕ) : ℝ := 1 / 2 - (1 / 2 : ℝ) ^ n / 4

private def psDelta (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / 64

private lemma ps_scale_pos {T : ℝ} (hT : 0 < T) (n : ℕ) :
    0 < psScale T n := by
  unfold psScale
  positivity

private lemma ps_scale_succ (T : ℝ) (n : ℕ) :
    16 * psScale T (n + 1) = psScale T n := by
  unfold psScale
  rw [pow_succ]
  ring

private lemma ps_scale_le {T : ℝ} (hT : 0 < T) (n : ℕ) :
    psScale T (n + 1) ≤ psScale T n := by
  have hp := ps_scale_pos hT (n + 1)
  linarith [ps_scale_succ T n]

private lemma ps_half_pow (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n ∧ (1 / 2 : ℝ) ^ n ≤ 1 := by
  exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

private lemma ps_cut_bounds (n : ℕ) :
    1 / 4 ≤ psCut n ∧ psCut n ≤ 1 / 2 := by
  obtain ⟨hp, hq⟩ := ps_half_pow n
  unfold psCut
  constructor <;> linarith

private lemma ps_delta_bounds (n : ℕ) :
    0 < psDelta n ∧ psDelta n ≤ 1 / 64 := by
  obtain ⟨hp, hq⟩ := ps_half_pow n
  unfold psDelta
  constructor <;> linarith

private lemma ps_cut_succ (n : ℕ) :
    psCut (n + 1) = psCut n + 8 * psDelta n := by
  unfold psCut psDelta
  rw [pow_succ]
  ring

private lemma ps_delta_succ (n : ℕ) :
    psDelta (n + 1) ≤ psDelta n := by
  unfold psDelta
  rw [pow_succ]
  have hp := (ps_half_pow n).1
  linarith

private lemma ps_scale_choice {H h : ℝ} (hH : 0 < H) (hh : 0 < h) :
    ∃ (T : ℝ) (N : ℕ), H ≤ T ∧
      (N ≠ 0 → T / 16 ≤ H) ∧ psScale T N = h := by
  have hex : ∃ n : ℕ, H ≤ h * 16 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (H / h) (show (1 : ℝ) < 16 by norm_num)
    exact ⟨n, by
      have h' := (div_lt_iff₀ hh).mp hn
      rw [mul_comm] at h'
      exact h'.le⟩
  let N := Nat.find hex
  refine ⟨h * 16 ^ N, N, Nat.find_spec hex, ?_, ?_⟩
  · intro hn
    have hmin : ¬ H ≤ h * 16 ^ (N - 1) :=
      Nat.find_min hex (show N - 1 < Nat.find hex by
        change N - 1 < N
        omega)
    have he : h * 16 ^ N / 16 = h * 16 ^ (N - 1) := by
      have hn' : N - 1 + 1 = N := by omega
      calc
        h * 16 ^ N / 16 = h * 16 ^ (N - 1 + 1) / 16 := by rw [hn']
        _ = _ := by rw [pow_succ]; ring
    rw [he]
    exact (lt_of_not_ge hmin).le
  · unfold psScale
    rw [mul_assoc, ← mul_pow]
    norm_num

private lemma ps_tolerance {H T : ℝ} (hH : 0 < H) (hHT : H ≤ T) (n : ℕ) :
    H / (64 * (32 : ℝ) ^ n) ≤ psDelta n * psScale T n := by
  calc
    H / (64 * (32 : ℝ) ^ n) ≤ T / (64 * (32 : ℝ) ^ n) := by
      exact div_le_div_of_nonneg_right hHT (by positivity)
    _ = psDelta n * psScale T n := by
      unfold psDelta psScale
      have he : (1 / 2 : ℝ) ^ n * (1 / 16 : ℝ) ^ n = (1 / 32 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num
      calc
        T / (64 * (32 : ℝ) ^ n) = T / 64 * (1 / 32 : ℝ) ^ n := by
          rw [div_pow, one_pow]
          ring
        _ = _ := by rw [← he]; ring

private lemma ps_move_lower {a δ L X Y : ℝ}
    (ha : a ≤ 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hL : 0 ≤ L)
    (hx : a * L ≤ X) (hxy : (1 - δ) * X ≤ Y) :
    (a - δ) * L ≤ Y := by
  calc
    (a - δ) * L ≤ (1 - δ) * (a * L) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hL
      nlinarith
    _ ≤ (1 - δ) * X := mul_le_mul_of_nonneg_left hx (by linarith)
    _ ≤ Y := hxy

private lemma ps_move_upper {a δ L X Y : ℝ}
    (ha : a ≤ 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 2) (hL : 0 ≤ L)
    (hx : X ≤ a * L) (hyx : (1 - δ) * Y ≤ X) :
    Y ≤ (a + 2 * δ) * L := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 - δ by linarith)
  calc
    (1 - δ) * Y ≤ a * L := hyx.trans hx
    _ ≤ (1 - δ) * ((a + 2 * δ) * L) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hL
      nlinarith [mul_nonneg hd (show 0 ≤ 1 - 2 * δ by linarith),
        mul_nonneg hd (show 0 ≤ 1 - a by linarith)]

private def csBaseSet (σ : Measure (Z 4 2)) (L T : ℝ) : Set PSPoint :=
  {p | L / 8 ≤ psField σ T p}

private lemma cs_base_set_meas (σ : Measure (Z 4 2)) [IsFiniteMeasure σ] (L T : ℝ) :
    MeasurableSet (csBaseSet σ L T) :=
  measurableSet_le measurable_const (ps_field_meas σ T)

private def psPiece (σ : Measure (Z 4 2)) (L T : ℝ) : ℕ → PSPoint → ℝ≥0∞
  | 0 => (csBaseSet σ L T).indicator (fun _ ↦ (1 : ℝ≥0∞))
  | n + 1 => fun p ↦ ENNReal.ofReal (393216 * (128 : ℝ) ^ n / L) *
      ENNReal.ofReal (psOsc σ L (psScale T (n + 1)) p)

private def psPot (σ : Measure (Z 4 2)) (L T : ℝ) : ℕ → PSPoint → ℝ≥0∞
  | 0 => psPiece σ L T 0
  | n + 1 => fun p ↦ psPot σ L T n p + psPiece σ L T (n + 1) p

private lemma ps_piece_meas (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (L T : ℝ) (n : ℕ) : Measurable (psPiece σ L T n) := by
  cases n with
  | zero =>
    exact measurable_const.indicator (cs_base_set_meas σ L T)
  | succ n =>
    exact measurable_const.mul (ps_osc_meas σ L (psScale T (n + 1))).ennreal_ofReal

private lemma ps_pot_meas (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (L T : ℝ) (n : ℕ) : Measurable (psPot σ L T n) := by
  induction n with
  | zero => exact ps_piece_meas σ L T 0
  | succ n ih => exact ih.add (ps_piece_meas σ L T (n + 1))

private lemma ps_piece_le (σ : Measure (Z 4 2)) (L T : ℝ) (p : PSPoint)
    {n N : ℕ} (hn : n ≤ N) :
    psPiece σ L T n p ≤ psPot σ L T N p := by
  induction N with
  | zero =>
    have : n = 0 := by omega
    subst n
    exact le_rfl
  | succ N ih =>
    rw [psPot]
    by_cases h : n = N + 1
    · subst n
      exact le_add_self
    · exact (ih (by omega)).trans le_self_add

private lemma ps_gap_weight {L X Y : ℝ} (n : ℕ) (hL : 0 < L)
    (hy : 0 ≤ Y) (hy' : Y ≤ 2 * L) (hgap : psDelta n * L ≤ X - Y) :
    ENNReal.ofReal ((32 : ℝ) ^ (n + 1)) ≤
      ENNReal.ofReal (393216 * (128 : ℝ) ^ n / L) *
        ENNReal.ofReal ((X - Y) ^ 2 / (L + Y)) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hd := (ps_delta_bounds n).1
  have hp : (128 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ 2 = (32 : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    norm_num
  calc
    (32 : ℝ) ^ (n + 1) =
        (393216 * (128 : ℝ) ^ n / L) * ((psDelta n * L) ^ 2 / (3 * L)) := by
      rw [pow_succ, ← hp]
      unfold psDelta
      field_simp
      <;> ring
    _ ≤ (393216 * (128 : ℝ) ^ n / L) * ((X - Y) ^ 2 / (3 * L)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hd.le hL.le) hgap 2) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

private lemma ps_witness (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {L H T : ℝ} {N : ℕ} (hL : 0 < L) (hH : 0 < H) (hHT : H ≤ T)
    {f : Z 4 2 → ℝ} (hf : Continuous f)
    (hlarge : L ≤ psValue σ f (psScale T N)) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ p : PSPoint,
      (∀ᵐ y ∂σ, |f y - psForm p y| ≤ H / (64 * W)) →
      ENNReal.ofReal W ≤ psPot σ L T N p := by
  have hT := hH.trans_le hHT
  have hex : ∃ n : ℕ, n ≤ N ∧ psCut n * L ≤ psValue σ f (psScale T n) := by
    refine ⟨N, le_rfl, le_trans ?_ hlarge⟩
    have hc := (ps_cut_bounds N).2
    nlinarith
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ,
      (n ≤ N ∧ psCut n * L ≤ psValue σ f (psScale T n)) ∧
      ∀ j < n, ¬ (j ≤ N ∧ psCut j * L ≤ psValue σ f (psScale T j)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
  refine ⟨(32 : ℝ) ^ n, one_le_pow₀ (by norm_num), ?_⟩
  intro p hp
  have hmove : ∀ᵐ y ∂σ, |f y - psForm p y| ≤ psDelta n * psScale T n := by
    filter_upwards [hp] with y hy
    exact hy.trans (ps_tolerance hH hHT n)
  have hc := ps_cut_bounds n
  have hd := ps_delta_bounds n
  have hlo : (psCut n - psDelta n) * L ≤ psField σ (psScale T n) p :=
    ps_move_lower (by linarith) hd.1.le (by linarith) hL.le hn.2
      (ps_move σ hf (ps_form_cont_right p) (ps_scale_pos hT n) hmove)
  apply le_trans _ (ps_piece_le σ L T p hn.1)
  cases n with
  | zero =>
    have hbase : L / 8 ≤ psField σ T p := by
      simp only [psScale, pow_zero, mul_one] at hlo
      apply le_trans _ hlo
      have h' : (1 : ℝ) / 8 ≤ psCut 0 - psDelta 0 := by
        norm_num [psCut, psDelta]
      nlinarith
    simp only [pow_zero, ENNReal.ofReal_one, psPiece]
    rw [Set.indicator_of_mem hbase]
  | succ k =>
    have hprev : psValue σ f (psScale T k) ≤ psCut k * L := by
      apply le_of_not_ge
      intro hbad
      exact hmin k (by omega) ⟨by omega, hbad⟩
    have hm : ∀ᵐ y ∂σ, |psForm p y - f y| ≤ psDelta k * psScale T k := by
      filter_upwards [hmove] with y hy
      rw [abs_sub_comm]
      exact hy.trans (mul_le_mul (ps_delta_succ k) (ps_scale_le hT k)
        (ps_scale_pos hT (k + 1)).le (ps_delta_bounds k).1.le)
    have hd' := ps_delta_bounds k
    have hc' := ps_cut_bounds k
    have hupper : psField σ (psScale T k) p ≤ (psCut k + 2 * psDelta k) * L :=
      ps_move_upper (by linarith) hd'.1.le (by linarith) hL.le hprev
        (ps_move σ (ps_form_cont_right p) hf (ps_scale_pos hT k) hm)
    have hu : psField σ (psScale T k) p ≤ 2 * L := by
      refine hupper.trans (mul_le_mul_of_nonneg_right ?_ hL.le)
      linarith
    have hgap : psDelta k * L ≤
        psField σ (psScale T (k + 1)) p - psField σ (psScale T k) p := by
      rw [ps_cut_succ] at hlo
      have hdle := ps_delta_succ k
      have hcmp : psDelta k ≤
          psCut k + 8 * psDelta k - psDelta (k + 1) - (psCut k + 2 * psDelta k) := by
        linarith
      have hcmp' := mul_le_mul_of_nonneg_right hcmp hL.le
      linarith
    simp only [psPiece, psOsc, ps_scale_succ]
    exact ps_gap_weight k hL
      (ps_value_nonneg σ (psForm p) (ps_scale_pos hT k)) hu hgap

private abbrev PSQuad := (Z 4 2 × Z 4 2) × (Z 4 2 × Z 4 2)

private def psQuadLaw (σ : Measure (Z 4 2)) : Measure PSQuad :=
  (σ.prod σ).prod (σ.prod σ)

private def psNormal (B : ℝ) : Measure (ℝ × E 4) :=
  (volume.restrict psAngles).prod
    (volume.restrict (Metric.closedBall (0 : E 4) B))
private def psHeight (x : Z 4 2) (q : PSQuad) (z : ℝ × E 4) : ℝ :=
  |psForm (z.1, z.2, x) q.1.1| + |psForm (z.1, z.2, x) q.1.2| +
    (|psForm (z.1, z.2, x) q.2.1| + |psForm (z.1, z.2, x) q.2.2|)

private def psKernel (t : ℝ) (p : PSPoint) (y : Z 4 2) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (1 - |psForm p y| / t))

private def psQuartic (t : ℝ) (p : PSPoint) (q : PSQuad) : ℝ≥0∞ :=
  (psKernel t p q.1.1 * psKernel t p q.1.2) *
    (psKernel t p q.2.1 * psKernel t p q.2.2)

private lemma ps_height_nonneg (x : Z 4 2) (q : PSQuad) (z : ℝ × E 4) :
    0 ≤ psHeight x q z := by
  unfold psHeight
  positivity

set_option maxHeartbeats 800000 in
private lemma ps_height_cont (x : Z 4 2) (q : PSQuad) :
    Continuous (psHeight x q) := by
  have h (y : Z 4 2) :
      Continuous (fun z : ℝ × E 4 ↦ |psForm (z.1, z.2, x) y|) := by
    have hc : Continuous (fun z : ℝ × E 4 ↦ ((z.1, z.2, x), y)) := by
      fun_prop
    exact (ps_form_cont.comp hc).abs
  exact ((h q.1.1).add (h q.1.2)).add ((h q.2.1).add (h q.2.2))

private lemma ps_kernel_joint (t : ℝ) :
    Measurable (fun a : PSPoint × Z 4 2 ↦ psKernel t a.1 a.2) := by
  unfold psKernel
  exact (continuous_const.sub (ps_form_cont.abs.div_const t)).rexp.measurable.ennreal_ofReal

private lemma ps_pull_right {X Y U V : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    {f : X × Y → V} (hf : Measurable f) {g : U → Y} (hg : Measurable g) :
    Measurable (fun a : X × U ↦ f (a.1, g a.2)) := by
  have hm : Measurable (fun a : X × U ↦ (a.1, g a.2)) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  exact hf.comp hm

private lemma ps_pull_left {X Y U V : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    {f : X × Y → V} (hf : Measurable f) {g : U → X} (hg : Measurable g) :
    Measurable (fun a : U × Y ↦ f (g a.1, a.2)) := by
  have hm : Measurable (fun a : U × Y ↦ (g a.1, a.2)) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  exact hf.comp hm

set_option maxHeartbeats 1600000 in
private lemma ps_quartic_meas (t : ℝ) :
    Measurable (fun a : PSPoint × PSQuad ↦ psQuartic t a.1 a.2) := by
  have h (π : PSQuad → Z 4 2) (hπ : Measurable π) :
      Measurable (fun a : PSPoint × PSQuad ↦ psKernel t a.1 (π a.2)) :=
    ps_pull_right (ps_kernel_joint t) hπ
  have h₁ := h (fun q ↦ q.1.1) (measurable_fst.comp measurable_fst)
  have h₂ := h (fun q ↦ q.1.2) (measurable_snd.comp measurable_fst)
  have h₃ := h (fun q ↦ q.2.1) (measurable_fst.comp measurable_snd)
  have h₄ := h (fun q ↦ q.2.2) (measurable_snd.comp measurable_snd)
  exact (h₁.mul h₂).mul (h₃.mul h₄)

private lemma ps_quartic_exp (t : ℝ) (x : Z 4 2) (q : PSQuad) (z : ℝ × E 4) :
    psQuartic t (z.1, z.2, x) q =
      ENNReal.ofReal (Real.exp (4 - psHeight x q z / t)) := by
  unfold psQuartic psKernel psHeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private lemma ps_product_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) ^ 2 =
      ∫⁻ z : X × X, f z.1 * f z.2 ∂(μ.prod μ) := by
  have hm : Measurable (fun z : X × X ↦ f z.1 * f z.2) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [pow_two, lintegral_prod _ hm.aemeasurable]
  calc
    (∫⁻ x, f x ∂μ) * (∫⁻ x, f x ∂μ) =
        ∫⁻ x, (∫⁻ y, f y ∂μ) * f x ∂μ :=
      (lintegral_const_mul _ hf).symm
    _ = _ := by
      apply lintegral_congr
      intro x
      change (∫⁻ y, f y ∂μ) * f x = ∫⁻ y, f x * f y ∂μ
      rw [mul_comm, lintegral_const_mul _ hf]

private lemma ps_field_fourth (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {t : ℝ} (ht : 0 < t) (p : PSPoint) :
    ENNReal.ofReal (psField σ t p ^ 4) =
      ENNReal.ofReal ((t⁻¹) ^ 4) *
        ∫⁻ q, psQuartic t p q ∂psQuadLaw σ := by
  have hk : Measurable (psKernel t p) :=
    (continuous_const.sub ((ps_form_cont_right p).abs.div_const t)).rexp.measurable.ennreal_ofReal
  have hval : ENNReal.ofReal (psField σ t p) =
      ENNReal.ofReal t⁻¹ * ∫⁻ y, psKernel t p y ∂σ := by
    unfold psField psValue psKernel
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal (ps_exp_int σ (ps_form_cont_right p) ht)
        (ae_of_all σ fun y ↦ (Real.exp_pos _).le)]
  have hpair : Measurable (fun z : Z 4 2 × Z 4 2 ↦
      psKernel t p z.1 * psKernel t p z.2) :=
    (hk.comp measurable_fst).mul (hk.comp measurable_snd)
  have hnn : 0 ≤ psField σ t p := ps_value_nonneg σ _ ht
  rw [ENNReal.ofReal_pow hnn, hval, mul_pow,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr ht.le)]
  have he : (∫⁻ y, psKernel t p y ∂σ) ^ 4 =
      ((∫⁻ y, psKernel t p y ∂σ) ^ 2) ^ 2 := by ring
  rw [he, ps_product_square σ hk, ps_product_square (σ.prod σ) hpair]
  rfl

set_option maxHeartbeats 800000 in
private lemma ps_law_swap (B : ℝ) (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {g : PSPoint → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g p ∂psLaw B σ) =
      ∫⁻ x, ∫⁻ z, g (z.1, z.2, x) ∂psNormal B ∂σ := by
  let F : (ℝ × E 4) → Z 4 2 → ℝ≥0∞ :=
    fun z x ↦ g (z.1, z.2, x)
  have hm : Measurable (Function.uncurry F) :=
    hg.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hi : Measurable (fun z ↦ ∫⁻ x, F z x ∂σ) :=
    hm.lintegral_prod_right'
  haveI : SFinite (psNormal B) := by
    unfold psNormal
    infer_instance
  calc
    (∫⁻ p, g p ∂psLaw B σ) =
        ∫⁻ z, ∫⁻ x, F z x ∂σ ∂psNormal B := by
      unfold psLaw psNormal
      rw [lintegral_prod _ hg.aemeasurable, lintegral_prod _ hi.aemeasurable]
      apply lintegral_congr
      intro φ
      have hφ : Measurable (fun a : E 4 × Z 4 2 ↦ g (φ, a)) :=
        hg.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hφ.aemeasurable] <;> rfl
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

private lemma ps_insert_meas (x : Z 4 2) :
    Measurable (fun z : ℝ × E 4 ↦ (z.1, z.2, x)) :=
  measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

set_option maxHeartbeats 1600000 in
private lemma ps_fourth_expand (B : ℝ) (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ p, ENNReal.ofReal (psField σ t p ^ 4) ∂psLaw B σ) =
      ∫⁻ x, ∫⁻ q, ENNReal.ofReal ((t⁻¹) ^ 4) *
        (∫⁻ z, ENNReal.ofReal (Real.exp (4 - psHeight x q z / t)) ∂psNormal B)
          ∂psQuadLaw σ ∂σ := by
  haveI : SFinite (psNormal B) := by
    unfold psNormal
    infer_instance
  haveI : SFinite (psQuadLaw σ) := by
    unfold psQuadLaw
    infer_instance
  rw [ps_law_swap B σ ((ps_field_meas σ t).pow_const 4).ennreal_ofReal]
  apply lintegral_congr
  intro x
  have hm := ps_pull_left (ps_quartic_meas t) (ps_insert_meas x)
  calc
    (∫⁻ z, ENNReal.ofReal (psField σ t (z.1, z.2, x) ^ 4) ∂psNormal B) =
        ENNReal.ofReal ((t⁻¹) ^ 4) *
          ∫⁻ z, ∫⁻ q, psQuartic t (z.1, z.2, x) q ∂psQuadLaw σ ∂psNormal B := by
      simp_rw [ps_field_fourth σ ht]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((t⁻¹) ^ 4) *
          ∫⁻ q, ∫⁻ z, psQuartic t (z.1, z.2, x) q ∂psNormal B ∂psQuadLaw σ := by
      congr 1
      exact lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      simp_rw [ps_quartic_exp]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma ps_shell_weight (n : ℕ) :
    Real.exp (4 - (n : ℝ)) * ((n : ℝ) + 1) ^ 4 ≤
      (8 ^ 4 * Real.exp 4) * Real.exp (-(1 / 2 : ℝ)) ^ n := by
  have hn : (n : ℝ) + 1 ≤ 8 * Real.exp ((n : ℝ) / 8) := by
    linarith [Real.add_one_le_exp ((n : ℝ) / 8)]
  calc
    Real.exp (4 - (n : ℝ)) * ((n : ℝ) + 1) ^ 4 ≤
        Real.exp (4 - (n : ℝ)) * (8 * Real.exp ((n : ℝ) / 8)) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 4)
        (Real.exp_pos _).le
    _ = 8 ^ 4 * (Real.exp (4 - (n : ℝ)) * Real.exp ((n : ℝ) / 8) ^ 4) := by
      ring
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc,
        ← Real.exp_add, ← Real.exp_add]
      push_cast
      congr 2
      ring

private lemma ps_shell_series :
    ∃ K : ℝ, 0 < K ∧
      (∑' n : ℕ, ENNReal.ofReal (Real.exp (4 - (n : ℝ)) * ((n : ℝ) + 1) ^ 4)) ≤
        ENNReal.ofReal K := by
  let r := Real.exp (-(1 / 2 : ℝ))
  let D := (8 : ℝ) ^ 4 * Real.exp 4
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hD : 0 < D := by unfold D; positivity
  have hs : Summable (fun n : ℕ ↦ D * r ^ n) :=
    (summable_geometric_of_lt_one hr.le hr').mul_left D
  have hn : 0 ≤ ∑' n : ℕ, D * r ^ n := tsum_nonneg fun n ↦ by positivity
  refine ⟨(∑' n : ℕ, D * r ^ n) + 1, by positivity, ?_⟩
  calc
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (4 - (n : ℝ)) * ((n : ℝ) + 1) ^ 4)) ≤
        ∑' n : ℕ, ENNReal.ofReal (D * r ^ n) :=
      ENNReal.tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (ps_shell_weight n)
    _ = ENNReal.ofReal (∑' n : ℕ, D * r ^ n) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

private lemma ps_shell_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {t A K : ℝ} (ht : 0 < t) (hA : 0 ≤ A)
    (hK : (∑' n : ℕ, ENNReal.ofReal
      (Real.exp (4 - (n : ℝ)) * ((n : ℝ) + 1) ^ 4)) ≤ ENNReal.ofReal K)
    (hsub : ∀ n : ℕ, μ {x | f x ≤ ((n : ℝ) + 1) * t} ≤
      ENNReal.ofReal (A * ((n : ℝ) + 1) ^ 4)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (4 - f x / t)) ∂μ) ≤
      ENNReal.ofReal (A * K) := by
  let S : ℕ → Set X := fun n ↦ {x | f x ≤ ((n : ℝ) + 1) * t}
  let F : ℕ → X → ℝ≥0∞ := fun n ↦
    (S n).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (4 - (n : ℝ))))
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le hf measurable_const
  have hF (n : ℕ) : Measurable (F n) := measurable_const.indicator (hS n)
  have hpt (x : X) :
      ENNReal.ofReal (Real.exp (4 - f x / t)) ≤ ∑' n : ℕ, F n x := by
    let n : ℕ := ⌊f x / t⌋₊
    have hn₀ : (n : ℝ) ≤ f x / t :=
      Nat.floor_le (div_nonneg (hn x) ht.le)
    have hx : x ∈ S n :=
      ((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (f x / t))).le
    calc
      ENNReal.ofReal (Real.exp (4 - f x / t)) ≤
          ENNReal.ofReal (Real.exp (4 - (n : ℝ))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
      _ = F n x := by
        unfold F
        rw [Set.indicator_of_mem hx]
      _ ≤ _ := ENNReal.le_tsum (f := fun j ↦ F j x) n
  calc
    (∫⁻ x, ENNReal.ofReal (Real.exp (4 - f x / t)) ∂μ) ≤
        ∫⁻ x, ∑' n : ℕ, F n x ∂μ := lintegral_mono hpt
    _ = ∑' n : ℕ, ∫⁻ x, F n x ∂μ :=
      lintegral_tsum fun n ↦ (hF n).aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal A *
        ENNReal.ofReal (Real.exp (4 - (n : ℝ)) * ((n : ℝ) + 1) ^ 4) := by
      refine ENNReal.tsum_le_tsum fun n ↦ ?_
      unfold F
      rw [lintegral_indicator (hS n), setLIntegral_const]
      refine le_trans (mul_le_mul' le_rfl (hsub n)) ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hA]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    _ = ENNReal.ofReal A * ∑' n : ℕ,
        ENNReal.ofReal (Real.exp (4 - (n : ℝ)) * ((n : ℝ) + 1) ^ 4) := by
      rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (A * K) := by
      rw [ENNReal.ofReal_mul hA]
      exact mul_le_mul' le_rfl hK

private abbrev PSFull := (ℝ × ℝ) × E 4

private abbrev PSRows := Fin 4 → ℝ

private def psPack : PSFull ≃ₗ[ℝ] Z 4 2 where
  toFun z := (z.2, WithLp.toLp 2 ![z.1.1, z.1.2])
  invFun z := ((z.2 0, z.2 1), z.1)
  map_add' a b := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl
  map_smul' c a := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl
  left_inv a := by rfl
  right_inv a := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
private def psFlat : PSFull ≃L[ℝ] E 6 :=
  (psPack.trans (glue 4 2).toLinearEquiv).toContinuousLinearEquiv

private lemma ps_flat_apply (a : PSFull) :
    psFlat a = glue 4 2 (a.2, WithLp.toLp 2 ![a.1.1, a.1.2]) := by
  rfl

private def psLinear (x : Z 4 2) (q : PSQuad) (z : PSFull) : PSRows :=
  fun i ↦ inner ℝ (psFlat z) (edge4 x q i)

private lemma ps_linear_cont (x : Z 4 2) (q : PSQuad) :
    Continuous (psLinear x q) := by
  apply continuous_pi
  intro i
  exact psFlat.continuous.inner continuous_const

private lemma ps_glue_inner (a b : Z 4 2) :
    inner ℝ (glue 4 2 a) (glue 4 2 b) =
      inner ℝ a.1 b.1 + inner ℝ a.2 b.2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  simp [glue, PiLp.inner_apply]

private lemma ps_radial_inner (φ r : ℝ) (w : E 4) (a : Z 4 2) :
    inner ℝ
      (psFlat ((r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)), r • w))
      (glue 4 2 a) =
      -r * slabDot φ w a := by
  rw [ps_flat_apply, ps_glue_inner]
  simp only [slabDot, real_inner_smul_left]
  simp [PiLp.inner_apply, Real.inner_apply, unitDir2, Fin.sum_univ_two,
    Real.cos_sub, Real.sin_sub]
  <;> ring

private lemma ps_height_edge {x : Z 4 2} {q : PSQuad} {z : ℝ × E 4} {u : ℝ}
    (h : psHeight x q z ≤ u) (i : Fin 4) :
    ∃ y : Z 4 2, edge4 x q i = glue 4 2 (y - x) ∧
      |psForm (z.1, z.2, x) y| ≤ u := by
  unfold psHeight at h
  have h₁ := abs_nonneg (psForm (z.1, z.2, x) q.1.1)
  have h₂ := abs_nonneg (psForm (z.1, z.2, x) q.1.2)
  have h₃ := abs_nonneg (psForm (z.1, z.2, x) q.2.1)
  have h₄ := abs_nonneg (psForm (z.1, z.2, x) q.2.2)
  fin_cases i
  · exact ⟨q.1.1, rfl, by linarith⟩
  · exact ⟨q.1.2, rfl, by linarith⟩
  · exact ⟨q.2.1, rfl, by linarith⟩
  · exact ⟨q.2.2, rfl, by linarith⟩

private lemma ps_radial_bound {B u : ℝ} (hB : 0 < B) (hu : 0 < u)
    (x : Z 4 2) (q : PSQuad) {φ r : ℝ} {w : E 4}
    (hr : r ∈ Set.Icc (1 : ℝ) 2)
    (hw : w ∈ Metric.closedBall (0 : E 4) B)
    (hh : psHeight x q (φ, w) ≤ u) :
    let z : PSFull :=
      ((r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)), r • w)
    ‖z‖ ≤ 2 + 2 * B ∧ ‖psLinear x q z‖ ≤ 2 * u := by
  intro z
  have hr₀ : 0 ≤ r := by linarith [hr.1]
  have hr₂ : r ≤ 2 := hr.2
  have hw' : ‖w‖ ≤ B := mem_closedBall_zero_iff.mp hw
  constructor
  · have hc : |r * Real.cos (φ - Real.pi)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hr₀]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hr₀).trans
        (by linarith)
    have hs : |r * Real.sin (φ - Real.pi)| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hr₀]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hr₀).trans
        (by linarith)
    have hw₂ : ‖r • w‖ ≤ 2 * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₀]
      exact mul_le_mul hr₂ hw' (norm_nonneg _) (by norm_num)
    change max (max ‖r * Real.cos (φ - Real.pi)‖
      ‖r * Real.sin (φ - Real.pi)‖) ‖r • w‖ ≤ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * u)).mpr
    intro i
    obtain ⟨y, hy, hy'⟩ := ps_height_edge hh i
    change ‖inner ℝ (psFlat z) (edge4 x q i)‖ ≤ _
    rw [hy, Real.norm_eq_abs]
    unfold z
    rw [ps_radial_inner, abs_mul, abs_neg, abs_of_nonneg hr₀]
    exact mul_le_mul hr₂ hy' (abs_nonneg _) (by norm_num)

private lemma ps_normal_finite (B : ℝ) :
    psNormal B univ ≠ ⊤ := by
  unfold psNormal psAngles
  have h₁ : volume (Set.Icc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ :=
    isCompact_Icc.measure_lt_top.ne
  have h₂ : volume (Metric.closedBall (0 : E 4) B) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  rw [← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top h₁ h₂

private lemma ps_section_meas {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {S : Set (X × Y)} (hS : MeasurableSet S) :
    Measurable (fun x : X ↦ ν (Prod.mk x ⁻¹' S)) := by
  let f := S.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  have he (x : X) :
      ν (Prod.mk x ⁻¹' S) = ∫⁻ y, f (x, y) ∂ν := by
    have hm : MeasurableSet (Prod.mk x ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have hfun : (fun y ↦ f (x, y)) =
        (Prod.mk x ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : (x, y) ∈ S
      · have hy' : y ∈ Prod.mk x ⁻¹' S := hy
        simp only [f, Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      · have hy' : y ∉ Prod.mk x ⁻¹' S := hy
        simp only [f, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    rw [hfun, lintegral_indicator hm, setLIntegral_const, one_mul]
  simp_rw [he]
  exact hf.lintegral_prod_right'

private lemma ps_translate_measure {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [μ.IsAddHaarMeasure] (a : X)
    (S : Set X) (hS : MeasurableSet S) :
    μ ((fun x ↦ a + x) ⁻¹' S) = μ S := by
  have hp : MeasurePreserving (fun x ↦ a + x) μ μ :=
    measurePreserving_add_left μ a
  rw [← Measure.map_apply hp.measurable hS, hp.map_eq]

private lemma ps_angle_translate (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ φ in psAngles, g φ) =
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g (Real.pi + θ) := by
  let I := Set.Ioo (0 : ℝ) (2 * Real.pi)
  let J := Set.Ioo (-Real.pi) Real.pi
  have hI : MeasurableSet I := measurableSet_Ioo
  have hJ : MeasurableSet J := measurableSet_Ioo
  have he : psAngles =ᵐ[volume] I := by
    have h₀ : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
    have h₁ : ∀ᵐ x : ℝ ∂volume, x ≠ 2 * Real.pi := ae_iff.mpr (by simp)
    filter_upwards [h₀, h₁] with x hx hx'
    change (0 ≤ x ∧ x ≤ 2 * Real.pi) ↔ (0 < x ∧ x < 2 * Real.pi)
    constructor
    · rintro ⟨a, b⟩
      exact ⟨lt_of_le_of_ne a (Ne.symm hx), lt_of_le_of_ne b hx'⟩
    · rintro ⟨a, b⟩
      exact ⟨a.le, b.le⟩
  have hp : MeasurePreserving (fun θ : ℝ ↦ Real.pi + θ) volume volume :=
    measurePreserving_add_left volume Real.pi
  calc
    (∫⁻ φ in psAngles, g φ) = ∫⁻ φ in I, g φ := setLIntegral_congr he
    _ = ∫⁻ φ, I.indicator g φ := (lintegral_indicator hI g).symm
    _ = ∫⁻ θ : ℝ, I.indicator g (Real.pi + θ) := by
      rw [← lintegral_map (hg.indicator hI) hp.measurable, hp.map_eq]
    _ = ∫⁻ θ : ℝ, J.indicator (fun θ ↦ g (Real.pi + θ)) θ := by
      apply lintegral_congr
      intro θ
      have hiff : Real.pi + θ ∈ I ↔ θ ∈ J := by
        change (0 < Real.pi + θ ∧ Real.pi + θ < 2 * Real.pi) ↔
          (-Real.pi < θ ∧ θ < Real.pi)
        constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
      by_cases hθ : θ ∈ J
      · rw [Set.indicator_of_mem (hiff.mpr hθ), Set.indicator_of_mem hθ]
      · rw [Set.indicator_of_notMem (mt hiff.mp hθ), Set.indicator_of_notMem hθ]
    _ = _ := lintegral_indicator hJ _

open Real in
set_option maxHeartbeats 800000 in
private lemma ps_polar_strip (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (F : ℝ × ℝ → ℝ≥0∞)
    (hfg : ∀ φ ∈ psAngles, ∀ r ∈ Set.Icc (1 : ℝ) 2,
      g φ ≤ F (r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi))) :
    (∫⁻ φ in psAngles, g φ) ≤ ∫⁻ p, F p := by
  let I := Set.Icc (1 : ℝ) 2
  let J := Set.Ioo (-Real.pi) Real.pi
  have hI : MeasurableSet I := measurableSet_Icc
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hsub : I ×ˢ J ⊆ polarCoord.target := by
    intro p hp
    have hr : 1 ≤ p.1 := hp.1.1
    exact ⟨show 0 < p.1 by linarith, hp.2⟩
  have hm : Measurable (fun p : ℝ × ℝ ↦ g (Real.pi + p.2)) :=
    hg.comp (measurable_const.add measurable_snd)
  calc
    (∫⁻ φ in psAngles, g φ) =
        ∫⁻ _r in I, ∫⁻ θ in J, g (Real.pi + θ) := by
      rw [ps_angle_translate g hg, setLIntegral_const]
      have hvol : volume I = 1 := by
        unfold I
        rw [Real.volume_Icc]
        norm_num
      rw [hvol, mul_one]
    _ = ∫⁻ p in I ×ˢ J, g (Real.pi + p.2) := by
      change _ = ∫⁻ p, g (Real.pi + p.2)
        ∂(((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (I ×ˢ J))
      rw [← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
    _ ≤ ∫⁻ p in I ×ˢ J, ENNReal.ofReal p.1 • F (polarCoord.symm p) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hI.prod hJ)] with p hp
      have hφ : Real.pi + p.2 ∈ psAngles := by
        have ha : -Real.pi < p.2 := hp.2.1
        have hb : p.2 < Real.pi := hp.2.2
        exact ⟨by linarith, by linarith⟩
      have h := hfg (Real.pi + p.2) hφ p.1 hp.1
      rw [add_sub_cancel_left] at h
      have hr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p.1 := by
        simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (show 1 ≤ p.1 from hp.1.1)
      change g (Real.pi + p.2) ≤ ENNReal.ofReal p.1 *
        F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
      refine h.trans ?_
      simpa only [one_mul] using
        (mul_le_mul' hr (le_refl (F (p.1 * Real.cos p.2, p.1 * Real.sin p.2))))
    _ ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • F (polarCoord.symm p) :=
      lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ = ∫⁻ p, F p := lintegral_comp_polarCoord_symm F

private lemma ps_expand_image {r : ℝ} (hr : 1 ≤ r)
    (S T : Set (E 4)) (h : ∀ w ∈ S, r • w ∈ T) :
    volume S ≤ volume T := by
  let f : E 4 →ₗ[ℝ] E 4 := r • LinearMap.id
  have hd : 1 ≤ |LinearMap.det f| := by
    unfold f
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact (one_le_pow₀ hr).trans (le_abs_self _)
  have hd' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal |LinearMap.det f| := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hd
  have hs : f '' S ⊆ T := by
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw
  calc
    volume S = 1 * volume S := (one_mul _).symm
    _ ≤ ENNReal.ofReal |LinearMap.det f| * volume S :=
      mul_le_mul' hd' le_rfl
    _ = volume (f '' S) := (Measure.addHaar_image_linearMap volume f S).symm
    _ ≤ volume T := measure_mono hs

set_option maxHeartbeats 1200000 in
private lemma ps_radial_thickening {B : ℝ} (hB : 0 < B)
    (S : Set (ℝ × E 4)) (hS : MeasurableSet S)
    (T : Set PSFull) (hT : MeasurableSet T)
    (htransfer : ∀ φ ∈ psAngles, ∀ w ∈ Metric.closedBall (0 : E 4) B,
      (φ, w) ∈ S → ∀ r ∈ Set.Icc (1 : ℝ) 2,
        ((r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)), r • w) ∈ T) :
    psNormal B S ≤ volume T := by
  let U := Metric.closedBall (0 : E 4) B
  let ν := (volume : Measure (E 4)).restrict U
  let g : ℝ → ℝ≥0∞ := fun φ ↦ ν (Prod.mk φ ⁻¹' S)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ volume (Prod.mk p ⁻¹' T)
  have hg : Measurable g := ps_section_meas ν hS
  have hfg (φ : ℝ) (hφ : φ ∈ psAngles) (r : ℝ) (hr : r ∈ Set.Icc (1 : ℝ) 2) :
      g φ ≤ F (r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)) := by
    have hm : MeasurableSet (Prod.mk φ ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    unfold g ν F
    rw [Measure.restrict_apply hm]
    refine ps_expand_image hr.1 _ _ ?_
    intro w hw
    exact htransfer φ hφ w hw.2 hw.1 r hr
  calc
    psNormal B S = ∫⁻ φ in psAngles, g φ := by
      unfold psNormal
      exact Measure.prod_apply hS
    _ ≤ ∫⁻ p, F p := ps_polar_strip g hg F hfg
    _ = volume T := by
      change _ = ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (E 4))) T
      exact (Measure.prod_apply hT).symm

private lemma ps_rows_norm {a : PSRows} (ha : ‖a‖ ≤ 1) :
    ‖(WithLp.toLp 2 a : E 4)‖ ≤ 2 := by
  have hc (i : Fin 4) : |a i| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)).mp ha i
  have hs : ‖(WithLp.toLp 2 a : E 4)‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ i, (a i) ^ 2 ≤ _
    calc
      ∑ i, (a i) ^ 2 ≤ ∑ _i : Fin 4, (1 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
        rwa [sq_abs] at h
      _ = _ := by norm_num
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hs (by norm_num))

private def psLiftRadius : ℝ :=
  ‖psFlat.symm.toContinuousLinearMap‖ * 2

private lemma ps_lift_radius_nonneg : 0 ≤ psLiftRadius := by
  unfold psLiftRadius
  positivity

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2400000 in
private lemma ps_edge_coordinates (x : Z 4 2) (q : PSQuad)
    (hv : 0 < vol4 x q) :
    ∃ f : PSRows →ₗ[ℝ] PSRows, |LinearMap.det f| = vol4 x q ∧
      ∀ a : PSRows, ‖a‖ ≤ 1 →
        ∃ w : PSFull, ‖w‖ ≤ psLiftRadius ∧
          ∀ z : PSFull, psLinear x q (-w + z) + f a = psLinear x q z := by
  let v := edge4 x q
  have hdet : (Matrix.gram ℝ v).det ≠ 0 := by
    intro he
    change 0 < Real.sqrt (Matrix.gram ℝ v).det at hv
    rw [he, Real.sqrt_zero] at hv
    exact lt_irrefl _ hv
  have hli : LinearIndependent ℝ v :=
    Matrix.linearIndependent_of_det_gram_ne_zero hdet
  let U := Submodule.span ℝ (Set.range v)
  have hu : Module.finrank ℝ U = 4 :=
    (finrank_span_eq_card hli).trans (Fintype.card_fin 4)
  let b : OrthonormalBasis (Fin 4) ℝ U :=
    (stdOrthonormalBasis ℝ U).reindex (finCongr hu)
  let V : Fin 4 → U := fun i ↦
    ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ b.repr (V i) j
  have hgram : Matrix.gram ℝ v = M * M.transpose := by
    ext i j
    change inner ℝ (V i) (V j) = (M * M.transpose) i j
    rw [← b.repr.inner_map_map, PiLp.inner_apply, Matrix.mul_apply]
    simp [M, Real.inner_apply, mul_comm]
  let f : PSRows →ₗ[ℝ] PSRows := Matrix.toLin' M
  have hfdet : LinearMap.det f = M.det := by
    unfold f
    exact LinearMap.det_toLin' M
  have hvol : |LinearMap.det f| = vol4 x q := by
    change |LinearMap.det f| = Real.sqrt (Matrix.gram ℝ v).det
    rw [hfdet, hgram, Matrix.det_mul, Matrix.det_transpose,
      ← sq, Real.sqrt_sq_eq_abs]
  refine ⟨f, hvol, ?_⟩
  intro a ha
  let y : U := b.repr.symm (WithLp.toLp 2 a)
  let w := psFlat.symm (y : E 6)
  have hy : ‖(y : E 6)‖ ≤ 2 := by
    change ‖b.repr.symm (WithLp.toLp 2 a)‖ ≤ 2
    rw [LinearIsometryEquiv.norm_map]
    exact ps_rows_norm ha
  have hw : ‖w‖ ≤ psLiftRadius := by
    calc
      ‖w‖ ≤ ‖psFlat.symm.toContinuousLinearMap‖ * ‖(y : E 6)‖ :=
        psFlat.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ psLiftRadius :=
        mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hinner (i : Fin 4) : inner ℝ (y : E 6) (v i) = f a i := by
    change inner ℝ (b.repr.symm (WithLp.toLp 2 a)) (V i) =
      ∑ j, b.repr (V i) j * a j
    rw [← b.repr.inner_map_map, b.repr.apply_symm_apply, PiLp.inner_apply]
    simp [Real.inner_apply, mul_comm]
  refine ⟨w, hw, ?_⟩
  intro z
  funext i
  change inner ℝ (psFlat (-w + z)) (v i) + f a i =
    inner ℝ (psFlat z) (v i)
  have hw' : psFlat w = (y : E 6) := psFlat.apply_symm_apply _
  rw [map_add, map_neg, hw', inner_add_left, inner_neg_left, hinner]
  ring

private lemma ps_rows_ball (c : PSRows) {u : ℝ} (hu : 0 < u) :
    volume (Metric.closedBall c u) =
      ENNReal.ofReal (u ^ 4) * volume (Metric.ball (0 : PSRows) 1) := by
  have hd : Module.finrank ℝ PSRows = 4 := by simp [PSRows]
  first
  | rw [Measure.addHaar_closedBall volume c hu.le, hd]
  | rw [Measure.addHaar_closedBall volume c u hu.le, hd]
  | rw [Measure.addHaar_closedBall volume c u, hd]

set_option maxHeartbeats 1200000 in
private lemma ps_average_linear {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [μ.IsAddHaarMeasure] [SigmaFinite μ]
    (g : X → PSRows) (hg : Continuous g)
    (f : PSRows →ₗ[ℝ] PSRows) (hf : LinearMap.det f ≠ 0)
    (D A u : ℝ) (hu : 0 < u)
    (hlift : ∀ a : PSRows, ‖a‖ ≤ 1 → ∃ w : X, ‖w‖ ≤ A ∧
      ∀ z : X, g (-w + z) + f a = g z) :
    volume (Metric.ball (0 : PSRows) 1) *
        μ {z | ‖z‖ ≤ D ∧ ‖g z‖ ≤ u} ≤
      (ENNReal.ofReal |(LinearMap.det f)⁻¹| *
        (ENNReal.ofReal (u ^ 4) * volume (Metric.ball (0 : PSRows) 1))) *
          μ (Metric.closedBall (0 : X) (D + A)) := by
  let U := Metric.ball (0 : PSRows) 1
  let Q := Metric.closedBall (0 : X) (D + A)
  let S := {z : X | ‖z‖ ≤ D ∧ ‖g z‖ ≤ u}
  let W := {p : PSRows × X | ‖g p.2 + f p.1‖ ≤ u}
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  have hfc : Continuous f := f.continuous_of_finiteDimensional
  have hW : MeasurableSet W :=
    (isClosed_le ((hg.comp continuous_snd).add
      (hfc.comp continuous_fst)).norm continuous_const).measurableSet
  have hshift (a : PSRows) (ha : a ∈ U) :
      μ S ≤ (μ.restrict Q) (Prod.mk a ⁻¹' W) := by
    have ha' : ‖a‖ ≤ 1 :=
      (mem_ball_zero_iff.mp ha).le
    obtain ⟨w, hw, he⟩ := hlift a ha'
    have hm : MeasurableSet (Prod.mk a ⁻¹' W) :=
      hW.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.restrict_apply hm]
    calc
      μ S ≤ μ ((fun z ↦ -w + z) ⁻¹' ((Prod.mk a ⁻¹' W) ∩ Q)) := by
        apply measure_mono
        intro z hz
        have hz₁ : ‖z‖ ≤ D := hz.1
        have hz₂ : ‖g z‖ ≤ u := hz.2
        constructor
        · change ‖g (-w + z) + f a‖ ≤ u
          rw [he]
          exact hz₂
        · apply mem_closedBall_zero_iff.mpr
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg]
          linarith
      _ = μ ((Prod.mk a ⁻¹' W) ∩ Q) :=
        ps_translate_measure μ (-w) _ (hm.inter hQ)
  have hslice (z : X) :
      ((volume : Measure PSRows).restrict U) ((fun a ↦ (a, z)) ⁻¹' W) ≤
        ENNReal.ofReal |(LinearMap.det f)⁻¹| *
          (ENNReal.ofReal (u ^ 4) * volume U) := by
    have he : (fun a ↦ (a, z)) ⁻¹' W =
        f ⁻¹' Metric.closedBall (-g z) u := by
      ext a
      change ‖g z + f a‖ ≤ u ↔ f a ∈ Metric.closedBall (-g z) u
      rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]
    rw [he]
    calc
      ((volume : Measure PSRows).restrict U) (f ⁻¹' Metric.closedBall (-g z) u) ≤
          volume (f ⁻¹' Metric.closedBall (-g z) u) := Measure.restrict_le_self _
      _ = _ := by
        rw [Measure.addHaar_preimage_linearMap volume hf, ps_rows_ball _ hu]
  calc
    volume U * μ S = ∫⁻ _a in U, μ S := by
      rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ a in U, (μ.restrict Q) (Prod.mk a ⁻¹' W) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with a ha
      exact hshift a ha
    _ = (((volume : Measure PSRows).restrict U).prod (μ.restrict Q)) W :=
      (Measure.prod_apply hW).symm
    _ = ∫⁻ z in Q, ((volume : Measure PSRows).restrict U)
          ((fun a ↦ (a, z)) ⁻¹' W) ∂μ :=
      Measure.prod_apply_symm hW
    _ ≤ ∫⁻ _z in Q, ENNReal.ofReal |(LinearMap.det f)⁻¹| *
          (ENNReal.ofReal (u ^ 4) * volume U) ∂μ :=
      lintegral_mono hslice
    _ = _ := by rw [setLIntegral_const]

private lemma ps_cancel_linear {V M S : ℝ≥0∞} {d u : ℝ}
    (hv : V ≠ 0) (hvt : V ≠ ⊤) (hd : 0 < d)
    (h : V * S ≤ (ENNReal.ofReal d⁻¹ * (ENNReal.ofReal (u ^ 4) * V)) * M) :
    ENNReal.ofReal d * S ≤ M * ENNReal.ofReal (u ^ 4) := by
  have hd' : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.mpr hd).ne'
  calc
    ENNReal.ofReal d * S =
        V⁻¹ * (ENNReal.ofReal d * (V * S)) := by
      rw [mul_left_comm (ENNReal.ofReal d) V, ← mul_assoc,
        ENNReal.inv_mul_cancel hv hvt, one_mul]
    _ ≤ V⁻¹ * (ENNReal.ofReal d *
        ((ENNReal.ofReal d⁻¹ * (ENNReal.ofReal (u ^ 4) * V)) * M)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
    _ = (V⁻¹ * V) * (ENNReal.ofReal d * (ENNReal.ofReal d)⁻¹) *
        (M * ENNReal.ofReal (u ^ 4)) := by
      rw [ENNReal.ofReal_inv_of_pos hd]
      ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hv hvt,
        ENNReal.mul_inv_cancel hd' ENNReal.ofReal_ne_top, one_mul, one_mul]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
private lemma ps_linear_volume (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Z 4 2) (q : PSQuad) (u : ℝ), 0 < u →
      0 < vol4 x q →
      ENNReal.ofReal (vol4 x q) *
        volume {z : PSFull | ‖z‖ ≤ D ∧ ‖psLinear x q z‖ ≤ u} ≤
          ENNReal.ofReal (C * u ^ 4) := by
  letI : (volume : Measure PSFull).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let Q := Metric.closedBall (0 : PSFull) (D + psLiftRadius)
  let V := volume (Metric.ball (0 : PSRows) 1)
  have hv : V ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : PSRows) one_pos).ne'
  have hvt : V ≠ ⊤ := by
    have hle : V ≤ volume (Metric.closedBall (0 : PSRows) 1) :=
      measure_mono Metric.ball_subset_closedBall
    exact ne_of_lt (lt_of_le_of_lt hle (isCompact_closedBall _ _).measure_lt_top)
  have hqt : volume Q ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  let C := (volume Q).toReal + 1
  have hC : 0 < C := by unfold C; positivity
  have hq : volume Q ≤ ENNReal.ofReal C := by
    calc
      volume Q = ENNReal.ofReal (volume Q).toReal :=
        (ENNReal.ofReal_toReal hqt).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by unfold C; linarith)
  refine ⟨C, hC, ?_⟩
  intro x q u hu hvol
  obtain ⟨f, hf, hlift⟩ := ps_edge_coordinates x q hvol
  have hdet : LinearMap.det f ≠ 0 := by
    intro he
    rw [he, abs_zero] at hf
    exact hvol.ne' hf.symm
  have h := ps_average_linear (volume : Measure PSFull)
    (psLinear x q) (ps_linear_cont x q) f hdet D psLiftRadius u hu hlift
  rw [abs_inv, hf] at h
  have hc := ps_cancel_linear hv hvt hvol h
  calc
    ENNReal.ofReal (vol4 x q) *
        volume {z : PSFull | ‖z‖ ≤ D ∧ ‖psLinear x q z‖ ≤ u} ≤
        volume Q * ENNReal.ofReal (u ^ 4) := hc
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (u ^ 4) :=
      mul_le_mul' hq le_rfl
    _ = _ := (ENNReal.ofReal_mul hC.le).symm

private lemma ps_slab_volume {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Z 4 2) (q : PSQuad) (u : ℝ), 0 < u →
      psNormal B {z | psHeight x q z ≤ u} ≤
        ENNReal.ofReal (C * u ^ 4 / max (vol4 x q) (u ^ 4)) := by
  let M := (psNormal B univ).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨K, hK, hlin⟩ := ps_linear_volume (2 + 2 * B) (by positivity)
  refine ⟨M + 16 * K, by positivity, ?_⟩
  intro x q u hu
  let S : Set (ℝ × E 4) := {z | psHeight x q z ≤ u}
  have hS : MeasurableSet S :=
    (isClosed_le (ps_height_cont x q) continuous_const).measurableSet
  have hu4 : 0 < u ^ 4 := by positivity
  by_cases hv : vol4 x q ≤ u ^ 4
  · rw [max_eq_right hv, mul_div_cancel_right₀ _ hu4.ne']
    calc
      psNormal B S ≤ psNormal B univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal M := (ENNReal.ofReal_toReal (ps_normal_finite B)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  · have hv' : 0 < vol4 x q := hu4.trans (lt_of_not_ge hv)
    rw [max_eq_left (le_of_not_ge hv)]
    let T : Set PSFull :=
      {z | ‖z‖ ≤ 2 + 2 * B ∧ ‖psLinear x q z‖ ≤ 2 * u}
    have hT : MeasurableSet T :=
      (isClosed_le continuous_norm continuous_const).measurableSet.inter
        (isClosed_le (ps_linear_cont x q).norm continuous_const).measurableSet
    have hthick : psNormal B S ≤ volume T := by
      refine ps_radial_thickening hB S hS T hT ?_
      intro φ _ w hw hs r hr
      exact ps_radial_bound hB hu x q hr hw hs
    have hbound : ENNReal.ofReal (vol4 x q) * psNormal B S ≤
        ENNReal.ofReal (K * (2 * u) ^ 4) :=
      (mul_le_mul' le_rfl hthick).trans
        (hlin x q (2 * u) (by positivity) hv')
    have hn : ENNReal.ofReal (vol4 x q) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hv').ne'
    calc
      psNormal B S = (ENNReal.ofReal (vol4 x q))⁻¹ *
          (ENNReal.ofReal (vol4 x q) * psNormal B S) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (vol4 x q))⁻¹ *
          ENNReal.ofReal (K * (2 * u) ^ 4) := mul_le_mul' le_rfl hbound
      _ = ENNReal.ofReal (16 * K * u ^ 4 / vol4 x q) := by
        rw [← ENNReal.ofReal_inv_of_pos hv', ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hu4.le) hv'.le


private lemma cs_glue_norm_sq (z : Z 4 2) :
    ‖glue 4 2 z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ps_glue_inner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma cs_norm_le_glue (z : Z 4 2) : ‖z‖ ≤ ‖glue 4 2 z‖ := by
  have hsq := cs_glue_norm_sq z
  have h1 : ‖z.1‖ ≤ ‖glue 4 2 z‖ := by
    have h : ‖z.1‖ ^ 2 ≤ ‖glue 4 2 z‖ ^ 2 := by linarith [sq_nonneg ‖z.2‖]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h (norm_nonneg _))
  have h2 : ‖z.2‖ ≤ ‖glue 4 2 z‖ := by
    have h : ‖z.2‖ ^ 2 ≤ ‖glue 4 2 z‖ ^ 2 := by linarith [sq_nonneg ‖z.1‖]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h (norm_nonneg _))
  exact max_le h1 h2

private lemma cs_glue_norm_le (z : Z 4 2) : ‖glue 4 2 z‖ ≤ 2 * ‖z‖ := by
  have h1 : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have h2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  have hsq : ‖glue 4 2 z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
    rw [cs_glue_norm_sq]
    nlinarith [norm_nonneg z.1, norm_nonneg z.2, norm_nonneg z]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))

private lemma cs_vol4_meas_right (x : Z 4 2) :
    Measurable (fun q : PSQuad ↦ vol4 x q) := by
  have hglue : Measurable (glue 4 2) := (glue 4 2).continuous.measurable
  have hedge (i : Fin 4) : Measurable (fun q : PSQuad ↦ edge4 x q i) := by
    fin_cases i
    · exact hglue.comp ((measurable_fst.comp measurable_fst).sub measurable_const)
    · exact hglue.comp ((measurable_snd.comp measurable_fst).sub measurable_const)
    · exact hglue.comp ((measurable_fst.comp measurable_snd).sub measurable_const)
    · exact hglue.comp ((measurable_snd.comp measurable_snd).sub measurable_const)
  have hentry (i j : Fin 4) :
      Measurable (fun q : PSQuad ↦ inner ℝ (edge4 x q i) (edge4 x q j)) :=
    (hedge i).inner (hedge j)
  have hdet : Measurable (fun q : PSQuad ↦
      (Matrix.of fun i j : Fin 4 ↦ inner ℝ (edge4 x q i) (edge4 x q j)).det) := by
    simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ ↦ ?_
    exact (Finset.measurable_prod _ fun i _ ↦ hentry (σ i) i).const_smul (Equiv.Perm.sign σ)
  exact Real.continuous_sqrt.measurable.comp hdet

private def csOrthoDist (W : Submodule ℝ (E 6)) (v : E 6) : ℝ :=
  ‖v - W.starProjection v‖

private def csTube (x : Z 4 2) (W : Submodule ℝ (E 6)) (r0 : ℝ) : Set (Z 4 2) :=
  {y : Z 4 2 | csOrthoDist W (glue 4 2 (y - x)) < r0}

private lemma cs_tube_meas (x : Z 4 2) (W : Submodule ℝ (E 6)) (r0 : ℝ) :
    MeasurableSet (csTube x W r0) := by
  have hc : Continuous (fun y : Z 4 2 ↦ csOrthoDist W (glue 4 2 (y - x))) := by
    unfold csOrthoDist
    have hg : Continuous (fun y : Z 4 2 ↦ glue 4 2 (y - x)) :=
      (glue 4 2).continuous.comp (continuous_id.sub continuous_const)
    exact (hg.sub (W.starProjection.continuous.comp hg)).norm
  exact (isOpen_lt hc continuous_const).measurableSet

private lemma cs_gram_schmidt_vol4 (x y₁ y₂ y₃ y₄ : Z 4 2) {r0 : ℝ} (hr0 : 0 < r0)
    (h0 : r0 ≤ csOrthoDist (⊥ : Submodule ℝ (E 6)) (glue 4 2 (y₁ - x)))
    (h1 : r0 ≤ csOrthoDist (Submodule.span ℝ {glue 4 2 (y₁ - x)}) (glue 4 2 (y₂ - x)))
    (h2 : r0 ≤ csOrthoDist (Submodule.span ℝ {glue 4 2 (y₁ - x), glue 4 2 (y₂ - x)})
      (glue 4 2 (y₃ - x)))
    (h3 : r0 ≤ csOrthoDist (Submodule.span ℝ {glue 4 2 (y₁ - x), glue 4 2 (y₂ - x), glue 4 2 (y₃ - x)})
      (glue 4 2 (y₄ - x))) :
    r0 ^ 4 ≤ vol4 x ((y₁, y₂), (y₃, y₄)) := by
  let q : PSQuad := ((y₁, y₂), (y₃, y₄))
  let e : Fin 4 → E 6 := edge4 x q
  have he0 : e 0 = glue 4 2 (y₁ - x) := rfl
  have he1 : e 1 = glue 4 2 (y₂ - x) := rfl
  have he2 : e 2 = glue 4 2 (y₃ - x) := rfl
  have he3 : e 3 = glue 4 2 (y₄ - x) := rfl
  let W : Fin 4 → Submodule ℝ (E 6) := fun i ↦
    Submodule.span ℝ (e '' {j : Fin 4 | j < i})
  let u : Fin 4 → E 6 := fun i ↦ e i - (W i).starProjection (e i)
  have hW0 : W 0 = ⊥ := by
    have hs : e '' {j : Fin 4 | j < 0} = ∅ := by
      ext v; simp
    simp [W, hs]
  have hW1 : W 1 = Submodule.span ℝ {e 0} := by
    have hs : e '' {j : Fin 4 | j < 1} = {e 0} := by
      ext v; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have : j = 0 := by omega
        subst this; rfl
      · rintro rfl; exact ⟨0, by decide, rfl⟩
    simp [W, hs]
  have hW2 : W 2 = Submodule.span ℝ {e 0, e 1} := by
    have hs : e '' {j : Fin 4 | j < 2} = {e 0, e 1} := by
      ext v; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        fin_cases j
        · left; rfl
        · right; rfl
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
    simp [W, hs]
  have hW3 : W 3 = Submodule.span ℝ {e 0, e 1, e 2} := by
    have hs : e '' {j : Fin 4 | j < 3} = {e 0, e 1, e 2} := by
      ext v; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        fin_cases j
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · exact absurd hj (by decide)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    simp [W, hs]
  have hu_ge : ∀ i : Fin 4, r0 ≤ ‖u i‖ := by
    intro i
    fin_cases i
    · change r0 ≤ csOrthoDist (W 0) (e 0); rw [hW0, he0]; exact h0
    · change r0 ≤ csOrthoDist (W 1) (e 1); rw [hW1, he0, he1]; exact h1
    · change r0 ≤ csOrthoDist (W 2) (e 2); rw [hW2, he0, he1, he2]; exact h2
    · change r0 ≤ csOrthoDist (W 3) (e 3); rw [hW3, he0, he1, he2, he3]; exact h3
  have hu_pos : ∀ i : Fin 4, 0 < ‖u i‖ := fun i ↦ lt_of_lt_of_le hr0 (hu_ge i)
  have hu_orth : ∀ i : Fin 4, u i ∈ (W i)ᗮ := fun i ↦
    Submodule.sub_starProjection_mem_orthogonal (e i)
  have hW_mono : ∀ {j i : Fin 4}, j ≤ i → W j ≤ W i := by
    intro j i hji
    apply Submodule.span_mono
    apply Set.image_mono
    intro k hk
    exact lt_of_lt_of_le hk hji
  have he_mem : ∀ {j i : Fin 4}, j < i → e j ∈ W i := by
    intro j i hji
    exact Submodule.subset_span ⟨j, hji, rfl⟩
  have hu_mem : ∀ {j i : Fin 4}, j < i → u j ∈ W i := by
    intro j i hji
    have hp : (W j).starProjection (e j) ∈ W j :=
      (W j).orthogonalProjectionOnto (e j) |>.2
    exact Submodule.sub_mem _ (he_mem hji) (hW_mono hji.le hp)
  have hu_inner_zero : ∀ {i j : Fin 4}, i ≠ j → inner ℝ (u i) (u j) = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Submodule.inner_right_of_mem_orthogonal (hu_mem hlt) (hu_orth j)
    · rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (hu_mem hgt) (hu_orth i)
  have hW_eq_span_u : ∀ i : Fin 4, W i ≤ Submodule.span ℝ (u '' {j : Fin 4 | j < i}) := by
    intro i
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hji, rfl⟩
    have haux : ∀ k : ℕ, ∀ j : Fin 4, j.val = k →
        e j ∈ Submodule.span ℝ (u '' {m : Fin 4 | m ≤ j}) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro j hjk
        have hp : (W j).starProjection (e j) ∈ W j :=
          ((W j).orthogonalProjectionOnto (e j)).2
        have hp' : (W j).starProjection (e j) ∈ Submodule.span ℝ (u '' {m : Fin 4 | m ≤ j}) := by
          refine (Submodule.span_le.mpr ?_) hp
          rintro _ ⟨m, hmj, rfl⟩
          have hmval : m.val < k := hjk ▸ hmj
          have hm := ih m.val hmval m rfl
          refine Submodule.span_mono (Set.image_mono fun t ht ↦ Set.mem_setOf.mpr (le_trans ht hmj.le)) hm
        have hu_j : u j ∈ Submodule.span ℝ (u '' {m : Fin 4 | m ≤ j}) :=
          Submodule.subset_span ⟨j, Set.mem_setOf.mpr le_rfl, rfl⟩
        have heq : e j = u j + (W j).starProjection (e j) := by
          simp [u]
        rw [heq]
        exact Submodule.add_mem _ hu_j hp'
    have hj := haux j.val j rfl
    exact Submodule.span_mono (Set.image_mono fun m hm ↦ Set.mem_setOf.mpr (lt_of_le_of_lt hm hji)) hj
  let L : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i = j then 1
    else if j < i then inner ℝ (e i) (u j) / ‖u j‖ ^ 2
    else 0
  have he_repr : ∀ i : Fin 4, e i = ∑ j : Fin 4, L i j • u j := by
    intro i
    have hpi_mem : (W i).starProjection (e i) ∈ Submodule.span ℝ (u '' {j : Fin 4 | j < i}) :=
      hW_eq_span_u i ((W i).orthogonalProjectionOnto (e i)).2
    have hdiff_mem : (W i).starProjection (e i) -
        ∑ j : Fin 4, (if j < i then inner ℝ (e i) (u j) / ‖u j‖ ^ 2 else 0) • u j ∈
        Submodule.span ℝ (u '' {j : Fin 4 | j < i}) := by
      refine Submodule.sub_mem _ hpi_mem (Submodule.sum_mem _ fun j _ ↦ ?_)
      by_cases hji : j < i
      · rw [if_pos hji]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hji, rfl⟩)
      · rw [if_neg hji, zero_smul]
        exact Submodule.zero_mem _
    have hdiff_orth : ∀ k : Fin 4, k < i →
        inner ℝ ((W i).starProjection (e i) -
          ∑ j : Fin 4, (if j < i then inner ℝ (e i) (u j) / ‖u j‖ ^ 2 else 0) • u j) (u k) = 0 := by
      intro k hki
      rw [inner_sub_left, sum_inner]
      have h1 : inner ℝ ((W i).starProjection (e i)) (u k) = inner ℝ (e i) (u k) := by
        have horth : inner ℝ (u i) (u k) = 0 := hu_inner_zero (ne_of_gt hki)
        have : inner ℝ (e i - (W i).starProjection (e i)) (u k) = 0 := horth
        rw [inner_sub_left] at this
        linarith
      have h2 : ∑ j : Fin 4, inner ℝ ((if j < i then inner ℝ (e i) (u j) / ‖u j‖ ^ 2 else 0) • u j) (u k) =
          inner ℝ (e i) (u k) := by
        rw [Finset.sum_eq_single k]
        · rw [if_pos hki, real_inner_smul_left, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ (pow_ne_zero 2 (hu_pos k).ne')]
        · intro j _ hjk
          rw [real_inner_smul_left, hu_inner_zero hjk, mul_zero]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [h1, h2, sub_self]
    have hdiff_zero : (W i).starProjection (e i) -
        ∑ j : Fin 4, (if j < i then inner ℝ (e i) (u j) / ‖u j‖ ^ 2 else 0) • u j = 0 := by
      set d := (W i).starProjection (e i) -
        ∑ j : Fin 4, (if j < i then inner ℝ (e i) (u j) / ‖u j‖ ^ 2 else 0) • u j
      have hd_orth : d ∈ (Submodule.span ℝ (u '' {j : Fin 4 | j < i}))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
        rintro _ ⟨k, hki, rfl⟩
        rw [real_inner_comm]
        exact hdiff_orth k hki
      have hself : inner ℝ d d = 0 := Submodule.inner_right_of_mem_orthogonal hdiff_mem hd_orth
      exact inner_self_eq_zero.mp hself
    have hproj : (W i).starProjection (e i) =
        ∑ j : Fin 4, (if j < i then inner ℝ (e i) (u j) / ‖u j‖ ^ 2 else 0) • u j :=
      sub_eq_zero.mp hdiff_zero
    have heq : e i = u i + (W i).starProjection (e i) := by simp [u]
    rw [heq, hproj]
    have hui : u i = ∑ j : Fin 4, (if i = j then (1 : ℝ) else 0) • u j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hui, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul]
    congr 1
    simp only [L, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg hij, zero_add]
  have hgram : (Matrix.of fun i j : Fin 4 ↦ inner ℝ (e i) (e j)) =
      L * Matrix.diagonal (fun k : Fin 4 ↦ ‖u k‖ ^ 2) * L.transpose := by
    ext i j
    rw [Matrix.of_apply, he_repr i, he_repr j, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
    have hsum : ∑ k : Fin 4, ∑ l : Fin 4, L i k * (L j l * inner ℝ (u k) (u l)) =
        ∑ k : Fin 4, L i k * (‖u k‖ ^ 2 * L j k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · rw [real_inner_self_eq_norm_sq]; ring
      · intro l _ hlk; rw [hu_inner_zero (Ne.symm hlk), mul_zero, mul_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hsum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hdetL : L.det = 1 := by
    have htri : L.transpose.BlockTriangular id := by
      intro i j hji
      have hji' : j < i := hji
      simp only [Matrix.transpose_apply, L, Matrix.of_apply]
      rw [if_neg (ne_of_lt hji'), if_neg (not_lt.mpr hji'.le)]
    rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [L]
  have hdet : (Matrix.of fun i j : Fin 4 ↦ inner ℝ (e i) (e j)).det =
      (∏ k : Fin 4, ‖u k‖) ^ 2 := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetL,
      Matrix.det_diagonal, one_mul, mul_one, Finset.prod_pow]
  change r0 ^ 4 ≤ Real.sqrt (Matrix.of fun i j : Fin 4 ↦ inner ℝ (e i) (e j)).det
  rw [hdet, Real.sqrt_sq (Finset.prod_nonneg fun k _ ↦ norm_nonneg _), Fin.prod_univ_four]
  have h0' := hu_ge 0
  have h1' := hu_ge 1
  have h2' := hu_ge 2
  have h3' := hu_ge 3
  have h01 : r0 * r0 ≤ ‖u 0‖ * ‖u 1‖ := mul_le_mul h0' h1' hr0.le (norm_nonneg _)
  have h23 : r0 * r0 ≤ ‖u 2‖ * ‖u 3‖ := mul_le_mul h2' h3' hr0.le (norm_nonneg _)
  have h0123 := mul_le_mul h01 h23 (by positivity) (by positivity)
  linarith [show r0 ^ 4 = (r0 * r0) * (r0 * r0) by ring,
    show ‖u 0‖ * ‖u 1‖ * ‖u 2‖ * ‖u 3‖ = (‖u 0‖ * ‖u 1‖) * (‖u 2‖ * ‖u 3‖) by ring]

private lemma cs_tube_cover {R C_ball s : ℝ}
    (hR : 1 ≤ R) (hCb : 0 < C_ball) (hs : 3 < s) (hs' : s ≤ 4) :
    ∃ C_cov : ℝ, 0 < C_cov ∧
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound σ s C_ball →
        ∀ (x : Z 4 2), x ∈ Metric.closedBall (0 : Z 4 2) R →
          ∀ (W : Submodule ℝ (E 6)), Module.finrank ℝ W ≤ 3 →
            ∀ r0 : ℝ, 0 < r0 → r0 ≤ 1 / 4 →
              σ (csTube x W r0) ≤ ENNReal.ofReal (C_cov * r0 ^ (s - 3)) := by
  classical
  let C_cov := (12 : ℝ) ^ 3 * 3 ^ 4 * R ^ 3 * C_ball
  refine ⟨C_cov, by positivity, ?_⟩
  intro σ _ hsupp hball x hx W hW r0 hr0 hr0_le
  let d := Module.finrank ℝ W
  let b : OrthonormalBasis (Fin d) ℝ W := stdOrthonormalBasis ℝ W
  let M : ℕ := Nat.ceil (4 * R / r0)
  let I : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let center : (Fin d → ℤ) → Z 4 2 := fun k ↦
    x + (glue 4 2).symm (b.repr.symm (WithLp.toLp 2 fun i ↦ (k i : ℝ) * r0) : E 6)
  have hcov : csTube x W r0 ∩ Metric.closedBall (0 : Z 4 2) R ⊆
      ⋃ k ∈ I, Metric.closedBall (center k) (3 * r0) := by
    intro y ⟨hy_tube, hy_ball⟩
    let v : E 6 := glue 4 2 (y - x)
    let w : W := W.orthogonalProjectionOnto v
    have hv_norm : ‖v‖ ≤ 4 * R := by
      have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
      have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy_ball
      have hsub : ‖y - x‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
      exact (cs_glue_norm_le (y - x)).trans (by linarith)
    have hw_norm : ‖w‖ ≤ 4 * R := by
      have h1 : ‖w‖ ≤ ‖W.orthogonalProjectionOnto‖ * ‖v‖ :=
        W.orthogonalProjectionOnto.le_opNorm v
      have h2 : ‖W.orthogonalProjectionOnto‖ ≤ 1 :=
        Submodule.orthogonalProjectionOnto_norm_le W
      nlinarith [norm_nonneg v]
    let c : Fin d → ℝ := fun i ↦ b.repr w i
    have hc_le : ∀ i : Fin d, |c i| ≤ 4 * R := by
      intro i
      have hsq : (c i) ^ 2 ≤ ‖b.repr w‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (f := fun j ↦ (b.repr w j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [LinearIsometryEquiv.norm_map] at hsq
      exact (abs_le_of_sq_le_sq hsq (norm_nonneg _)).trans hw_norm
    let k : Fin d → ℤ := fun i ↦ ⌊c i / r0⌋
    have hk_mem : k ∈ I := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hci := abs_le.mp (hc_le i)
      have hM : 4 * R / r0 ≤ (M : ℝ) := Nat.le_ceil _
      constructor
      · exact Int.le_floor.mpr (by
          push_cast
          have : -(4 * R / r0) ≤ c i / r0 := by
            rw [← neg_div]
            exact div_le_div_of_nonneg_right hci.1 hr0.le
          linarith)
      · exact Int.floor_le_iff.mpr (by
          push_cast
          have : c i / r0 ≤ 4 * R / r0 := div_le_div_of_nonneg_right hci.2 hr0.le
          linarith)
    refine Set.mem_biUnion hk_mem ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    let wk : W := b.repr.symm (WithLp.toLp 2 fun i ↦ (k i : ℝ) * r0)
    have hwk_diff : ‖(w : E 6) - (wk : E 6)‖ ≤ 2 * r0 := by
      have hnorm : ‖(w : E 6) - (wk : E 6)‖ = ‖b.repr (w - wk)‖ := by
        rw [LinearIsometryEquiv.norm_map]
        rfl
      rw [hnorm]
      have hsq : ‖b.repr (w - wk)‖ ^ 2 ≤ (2 * r0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hterm (i : Fin d) : (b.repr (w - wk) i) ^ 2 ≤ r0 ^ 2 := by
          have heq : b.repr (w - wk) i = c i - (k i : ℝ) * r0 := by
            simp [map_sub, c, wk]
          rw [heq]
          have hfl1 : (k i : ℝ) ≤ c i / r0 := Int.floor_le _
          have hfl2 : c i / r0 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
          have h1 : 0 ≤ c i - (k i : ℝ) * r0 := by
            have := (le_div_iff₀ hr0).mp hfl1; linarith
          have h2 : c i - (k i : ℝ) * r0 ≤ r0 := by
            have := (div_lt_iff₀ hr0).mp hfl2; linarith
          nlinarith
        calc
          ∑ i : Fin d, (b.repr (w - wk) i) ^ 2 ≤ ∑ _i : Fin d, r0 ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (d : ℝ) * r0 ^ 2 := by simp
          _ ≤ 3 * r0 ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact_mod_cast hW
          _ ≤ (2 * r0) ^ 2 := by nlinarith [sq_nonneg r0]
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))
    have hglue_diff : glue 4 2 (y - center k) = v - (wk : E 6) := by
      unfold center v
      rw [sub_add_eq_sub_sub, map_sub, ContinuousLinearEquiv.apply_symm_apply]
    have htri : ‖v - (wk : E 6)‖ ≤ 3 * r0 := by
      have hv_tube : ‖v - (w : E 6)‖ < r0 := hy_tube
      have hsplit : v - (wk : E 6) = (v - (w : E 6)) + ((w : E 6) - (wk : E 6)) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    calc
      ‖y - center k‖ ≤ ‖glue 4 2 (y - center k)‖ := cs_norm_le_glue _
      _ = ‖v - (wk : E 6)‖ := by rw [hglue_diff]
      _ ≤ 3 * r0 := htri
  have hcard : (I.card : ℝ) ≤ (12 * R / r0) ^ 3 := by
    have hIcard : I.card = (2 * M + 1) ^ d := by
      unfold I
      rw [Fintype.card_piFinset]
      simp [Int.card_Icc, Finset.prod_const]
      congr 1
      omega
    have hM_le : (M : ℝ) ≤ 4 * R / r0 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : (1 : ℝ) ≤ R / r0 := by
      rw [le_div_iff₀ hr0]
      linarith
    have hbase : (2 * M + 1 : ℝ) ≤ 12 * R / r0 := by
      have h8 : 2 * (4 * R / r0) = 8 * R / r0 := by ring
      have h11 : 8 * R / r0 + 3 * (R / r0) = 11 * R / r0 := by ring
      have hpos : 0 ≤ R / r0 := by positivity
      have h12 : 11 * R / r0 ≤ 12 * R / r0 := by
        have : 12 * R / r0 - 11 * R / r0 = R / r0 := by ring
        linarith
      linarith
    have hpow : ((2 * M + 1 : ℝ)) ^ d ≤ ((2 * M + 1 : ℝ)) ^ 3 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) M]) hW
    rw [hIcard]
    push_cast
    exact hpow.trans (pow_le_pow_left₀ (by positivity) hbase 3)
  have h3r0_le : 3 * r0 ≤ 1 := by linarith
  have h3s : (3 : ℝ) ^ s ≤ 3 ^ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hs'
    have he : (3 : ℝ) ^ (4 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_cast
    rwa [he] at h
  have hae : ∀ᵐ y ∂σ, y ∈ Metric.closedBall (0 : Z 4 2) R := ae_iff.mpr hsupp
  calc
    σ (csTube x W r0) ≤ σ (csTube x W r0 ∩ Metric.closedBall (0 : Z 4 2) R) := by
      apply measure_mono_ae
      filter_upwards [hae] with y hy hyt
      exact ⟨hyt, hy⟩
    _ ≤ σ (⋃ k ∈ I, Metric.closedBall (center k) (3 * r0)) := measure_mono hcov
    _ ≤ ∑ k ∈ I, σ (Metric.closedBall (center k) (3 * r0)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ I, ENNReal.ofReal (C_ball * (3 * r0) ^ s) :=
      Finset.sum_le_sum fun k _ ↦ hball (center k) (3 * r0) (by positivity) h3r0_le
    _ = ENNReal.ofReal ((I.card : ℝ) * (C_ball * (3 * r0) ^ s)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C_cov * r0 ^ (s - 3)) := by
      apply ENNReal.ofReal_le_ofReal
      have hmul : (3 * r0) ^ s = (3 : ℝ) ^ s * r0 ^ s :=
        Real.mul_rpow (by norm_num) hr0.le
      have hr0_pow : (r0 ^ (3 : ℕ))⁻¹ * r0 ^ s = r0 ^ (s - 3) := by
        rw [Real.rpow_sub hr0]
        have h3 : r0 ^ (3 : ℝ) = r0 ^ (3 : ℕ) := by norm_cast
        rw [h3, div_eq_inv_mul]
      calc
        (I.card : ℝ) * (C_ball * (3 * r0) ^ s) ≤
            (12 * R / r0) ^ 3 * (C_ball * (3 * r0) ^ s) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (12 : ℝ) ^ 3 * R ^ 3 * C_ball * (3 : ℝ) ^ s *
              ((r0 ^ (3 : ℕ))⁻¹ * r0 ^ s) := by
          rw [hmul, div_pow, div_eq_mul_inv]
          ring
        _ = (12 : ℝ) ^ 3 * R ^ 3 * C_ball * (3 : ℝ) ^ s * r0 ^ (s - 3) := by
          rw [hr0_pow]
        _ ≤ C_cov * r0 ^ (s - 3) := by
          unfold C_cov
          have := mul_le_mul_of_nonneg_right h3s (by positivity : 0 ≤ (12 : ℝ) ^ 3 * R ^ 3 * C_ball * r0 ^ (s - 3))
          linarith

private lemma cs_compl_kernel_lower (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {L T r0 C_cov s : ℝ} (hL : 0 < L) (hT : 0 < T) (hr0 : 0 < r0)
    (p : PSPoint) (hp : L / 8 ≤ psField σ T p)
    (W : Submodule ℝ (E 6))
    (htube : σ (csTube p.2.2 W r0) ≤ ENNReal.ofReal (C_cov * r0 ^ (s - 3)))
    (hsmall : Real.exp 1 * (C_cov * r0 ^ (s - 3)) ≤ L * T / 16) :
    ENNReal.ofReal (L * T / 16) ≤
      ∫⁻ y in (csTube p.2.2 W r0)ᶜ, psKernel T p y ∂σ := by
  let B := csTube p.2.2 W r0
  have hB : MeasurableSet B := cs_tube_meas p.2.2 W r0
  have htotal : ENNReal.ofReal (L * T / 8) ≤ ∫⁻ y, psKernel T p y ∂σ := by
    have hval : ENNReal.ofReal (psField σ T p) =
        ENNReal.ofReal T⁻¹ * ∫⁻ y, psKernel T p y ∂σ := by
      unfold psField psValue psKernel
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal (ps_exp_int σ (ps_form_cont_right p) hT)
          (ae_of_all σ fun y ↦ (Real.exp_pos _).le)]
    have h1 : ENNReal.ofReal (L / 8) ≤ ENNReal.ofReal T⁻¹ * ∫⁻ y, psKernel T p y ∂σ :=
      (ENNReal.ofReal_le_ofReal hp).trans_eq hval
    have hmul := mul_le_mul' (le_refl (ENNReal.ofReal T)) h1
    rw [← ENNReal.ofReal_mul hT.le, ← mul_assoc, ← ENNReal.ofReal_mul hT.le,
      mul_inv_cancel₀ hT.ne', ENNReal.ofReal_one, one_mul] at hmul
    convert hmul using 2
    ring
  have hbad : (∫⁻ y in B, psKernel T p y ∂σ) ≤ ENNReal.ofReal (L * T / 16) := by
    calc
      (∫⁻ y in B, psKernel T p y ∂σ) ≤
          ∫⁻ _y in B, ENNReal.ofReal (Real.exp 1) ∂σ := by
        apply lintegral_mono
        intro y
        apply ENNReal.ofReal_le_ofReal
        exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (abs_nonneg _) hT.le))
      _ = ENNReal.ofReal (Real.exp 1) * σ B := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (C_cov * r0 ^ (s - 3)) :=
        mul_le_mul' le_rfl htube
      _ = ENNReal.ofReal (Real.exp 1 * (C_cov * r0 ^ (s - 3))) :=
        (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ ≤ ENNReal.ofReal (L * T / 16) := ENNReal.ofReal_le_ofReal hsmall
  have hsplit : (∫⁻ y in B, psKernel T p y ∂σ) + (∫⁻ y in Bᶜ, psKernel T p y ∂σ) =
      ∫⁻ y, psKernel T p y ∂σ :=
    lintegral_add_compl _ hB
  have hsum : ENNReal.ofReal (L * T / 16) + ENNReal.ofReal (L * T / 16) ≤
      ENNReal.ofReal (L * T / 16) + ∫⁻ y in Bᶜ, psKernel T p y ∂σ := by
    calc
      ENNReal.ofReal (L * T / 16) + ENNReal.ofReal (L * T / 16) =
          ENNReal.ofReal (L * T / 8) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      _ ≤ ∫⁻ y, psKernel T p y ∂σ := htotal
      _ = (∫⁻ y in B, psKernel T p y ∂σ) + (∫⁻ y in Bᶜ, psKernel T p y ∂σ) := hsplit.symm
      _ ≤ ENNReal.ofReal (L * T / 16) + ∫⁻ y in Bᶜ, psKernel T p y ∂σ :=
        add_le_add hbad le_rfl
  exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top hsum

private lemma cs_finrank_span_le_three_1 (v₁ : E 6) :
    Module.finrank ℝ (Submodule.span ℝ ({v₁} : Set (E 6))) ≤ 3 :=
  (finrank_span_le_card (R := ℝ) ({v₁} : Set (E 6))).trans (by simp)

private lemma cs_finrank_span_le_three_2 (v₁ v₂ : E 6) :
    Module.finrank ℝ (Submodule.span ℝ ({v₁, v₂} : Set (E 6))) ≤ 3 := by
  have h := finrank_span_le_card (R := ℝ) ({v₁, v₂} : Set (E 6))
  have hc : ({v₁, v₂} : Set (E 6)).toFinset.card ≤ 2 := by
    simpa using (Finset.card_insert_le v₁ {v₂})
  have : Fintype.card ({v₁, v₂} : Set (E 6)) ≤ 2 := by
    rw [← Set.toFinset_card]
    exact hc
  omega

private lemma cs_finrank_span_le_three_3 (v₁ v₂ v₃ : E 6) :
    Module.finrank ℝ (Submodule.span ℝ ({v₁, v₂, v₃} : Set (E 6))) ≤ 3 := by
  have h := finrank_span_le_card (R := ℝ) ({v₁, v₂, v₃} : Set (E 6))
  have hc : ({v₁, v₂, v₃} : Set (E 6)).toFinset.card ≤ 3 := by
    have h1 := Finset.card_insert_le v₁ ({v₂, v₃} : Finset (E 6))
    have h2 := Finset.card_insert_le v₂ ({v₃} : Finset (E 6))
    simpa using le_trans h1 (Nat.add_le_add_right h2 1)
  have : Fintype.card ({v₁, v₂, v₃} : Set (E 6)) ≤ 3 := by
    rw [← Set.toFinset_card]
    exact hc
  omega

private lemma cs_quad_iter (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {F : PSQuad → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂psQuadLaw σ) =
      ∫⁻ y₁, ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, F ((y₁, y₂), (y₃, y₄)) ∂σ ∂σ ∂σ ∂σ := by
  unfold psQuadLaw
  rw [lintegral_prod _ hF.aemeasurable]
  have h12 : Measurable (fun a : Z 4 2 × Z 4 2 ↦
      ∫⁻ b : Z 4 2 × Z 4 2, F (a, b) ∂(σ.prod σ)) :=
    hF.lintegral_prod_right'
  rw [lintegral_prod _ h12.aemeasurable]
  refine lintegral_congr fun y₁ ↦ lintegral_congr fun y₂ ↦ ?_
  have h34 : Measurable (fun b : Z 4 2 × Z 4 2 ↦ F ((y₁, y₂), b)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ h34.aemeasurable]

set_option maxHeartbeats 2400000 in
private lemma cs_quartic_cut (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {L T r0 C_cov s : ℝ} (hL : 0 < L) (hT : 0 < T) (hr0 : 0 < r0)
    (p : PSPoint) (hp : L / 8 ≤ psField σ T p)
    (htube : ∀ W : Submodule ℝ (E 6), Module.finrank ℝ W ≤ 3 →
      σ (csTube p.2.2 W r0) ≤ ENNReal.ofReal (C_cov * r0 ^ (s - 3)))
    (hsmall : Real.exp 1 * (C_cov * r0 ^ (s - 3)) ≤ L * T / 16) :
    ENNReal.ofReal ((L * T / 16) ^ 4) ≤
      ∫⁻ q, ({q : PSQuad | r0 ^ 4 ≤ vol4 p.2.2 q}).indicator
        (psQuartic T p) q ∂psQuadLaw σ := by
  set x := p.2.2
  set G : Set PSQuad := {q | r0 ^ 4 ≤ vol4 x q}
  set F : PSQuad → ℝ≥0∞ := G.indicator (psQuartic T p)
  have hk_meas : Measurable (psKernel T p) :=
    (continuous_const.sub ((ps_form_cont_right p).abs.div_const T)).rexp.measurable.ennreal_ofReal
  have hG : MeasurableSet G :=
    measurableSet_le measurable_const (cs_vol4_meas_right x)
  have hF : Measurable F := by
    have hq : Measurable (psQuartic T p) := by
      unfold psQuartic
      exact ((hk_meas.comp (measurable_fst.comp measurable_fst)).mul
        (hk_meas.comp (measurable_snd.comp measurable_fst))).mul
        ((hk_meas.comp (measurable_fst.comp measurable_snd)).mul
        (hk_meas.comp (measurable_snd.comp measurable_snd)))
    exact hq.indicator hG
  rw [cs_quad_iter σ hF]
  set c := ENNReal.ofReal (L * T / 16)
  have hc4 : ENNReal.ofReal ((L * T / 16) ^ 4) = c * (c * (c * c)) := by
    rw [ENNReal.ofReal_pow (by positivity)]
    have hpow4 : ∀ z : ℝ≥0∞, z ^ 4 = z * (z * (z * z)) := fun z ↦ by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact hpow4 c
  rw [hc4]
  have hstep (W : Submodule ℝ (E 6)) (hW : Module.finrank ℝ W ≤ 3) :
      c ≤ ∫⁻ y in (csTube x W r0)ᶜ, psKernel T p y ∂σ :=
    cs_compl_kernel_lower σ hL hT hr0 p hp W (htube W hW) hsmall
  have hdim0 : Module.finrank ℝ (⊥ : Submodule ℝ (E 6)) ≤ 3 := by simp
  have hcompl_le' (W : Submodule ℝ (E 6)) (hW : Module.finrank ℝ W ≤ 3)
      {g : Z 4 2 → ℝ≥0∞} {M : ℝ≥0∞}
      (hA : ∀ y ∈ (csTube x W r0)ᶜ, psKernel T p y * M ≤ g y) :
      c * M ≤ ∫⁻ y, g y ∂σ := by
    have hAm : MeasurableSet (csTube x W r0)ᶜ := (cs_tube_meas x W r0).compl
    calc
      c * M ≤ (∫⁻ y in (csTube x W r0)ᶜ, psKernel T p y ∂σ) * M :=
        mul_le_mul' (hstep W hW) le_rfl
      _ = ∫⁻ y in (csTube x W r0)ᶜ, psKernel T p y * M ∂σ := by
        rw [lintegral_mul_const _ hk_meas]
      _ ≤ ∫⁻ y in (csTube x W r0)ᶜ, g y ∂σ := setLIntegral_mono' hAm hA
      _ ≤ ∫⁻ y, g y ∂σ := lintegral_mono' Measure.restrict_le_self le_rfl
  refine hcompl_le' ⊥ hdim0 fun y₁ hy₁ ↦ ?_
  have h1_ge : r0 ≤ csOrthoDist (⊥ : Submodule ℝ (E 6)) (glue 4 2 (y₁ - x)) :=
    not_lt.mp hy₁
  have hinner1 :
      psKernel T p y₁ * (c * (c * c)) ≤
        ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, F ((y₁, y₂), (y₃, y₄)) ∂σ ∂σ ∂σ := by
    let W₁ := Submodule.span ℝ ({glue 4 2 (y₁ - x)} : Set (E 6))
    have hstep2 :
        c * (psKernel T p y₁ * (c * c)) ≤
          ∫⁻ y₂, ∫⁻ y₃, ∫⁻ y₄, F ((y₁, y₂), (y₃, y₄)) ∂σ ∂σ ∂σ := by
      refine hcompl_le' W₁ (cs_finrank_span_le_three_1 _) fun y₂ hy₂ ↦ ?_
      have h2_ge : r0 ≤ csOrthoDist W₁ (glue 4 2 (y₂ - x)) := not_lt.mp hy₂
      let W₂ := Submodule.span ℝ ({glue 4 2 (y₁ - x), glue 4 2 (y₂ - x)} : Set (E 6))
      have hstep3 :
          c * ((psKernel T p y₁ * psKernel T p y₂) * c) ≤
            ∫⁻ y₃, ∫⁻ y₄, F ((y₁, y₂), (y₃, y₄)) ∂σ ∂σ := by
        refine hcompl_le' W₂ (cs_finrank_span_le_three_2 _ _) fun y₃ hy₃ ↦ ?_
        have h3_ge : r0 ≤ csOrthoDist W₂ (glue 4 2 (y₃ - x)) := not_lt.mp hy₃
        let W₃ := Submodule.span ℝ ({glue 4 2 (y₁ - x), glue 4 2 (y₂ - x), glue 4 2 (y₃ - x)} : Set (E 6))
        have hstep4 :
            c * ((psKernel T p y₁ * psKernel T p y₂) * psKernel T p y₃) ≤
              ∫⁻ y₄, F ((y₁, y₂), (y₃, y₄)) ∂σ := by
          refine hcompl_le' W₃ (cs_finrank_span_le_three_3 _ _ _) fun y₄ hy₄ ↦ ?_
          have h4_ge : r0 ≤ csOrthoDist W₃ (glue 4 2 (y₄ - x)) := not_lt.mp hy₄
          have hmem : ((y₁, y₂), (y₃, y₄)) ∈ G :=
            cs_gram_schmidt_vol4 x y₁ y₂ y₃ y₄ hr0 h1_ge h2_ge h3_ge h4_ge
          change psKernel T p y₄ * (psKernel T p y₁ * psKernel T p y₂ * psKernel T p y₃) ≤
            G.indicator (psQuartic T p) ((y₁, y₂), (y₃, y₄))
          rw [Set.indicator_of_mem hmem]
          unfold psQuartic
          exact le_of_eq (by dsimp only; ac_rfl)
        exact le_trans (le_of_eq (by ac_rfl)) hstep4
      exact le_trans (le_of_eq (by ac_rfl)) hstep3
    exact le_trans (le_of_eq (by ac_rfl)) hstep2
  exact hinner1

private lemma cs_volume_loss_cut {r0 T v : ℝ} (hr0 : 0 < r0) (hT : 0 < T) (hv : r0 ^ 4 ≤ v) :
    (max v (T ^ 4))⁻¹ ≤
      r0 ^ (-(0.024 : ℝ)) * (max v (r0 ^ 4)) ^ (-(0.994 : ℝ)) := by
  have hr4 : 0 < r0 ^ 4 := by positivity
  have hvpos : 0 < v := lt_of_lt_of_le hr4 hv
  have hmax : max v (r0 ^ 4) = v := max_eq_left hv
  have hpow : (r0 ^ 4) ^ (-(0.006 : ℝ)) = r0 ^ (-(0.024 : ℝ)) := by
    have he : r0 ^ (4 : ℕ) = r0 ^ (4 : ℝ) := by norm_cast
    rw [he, ← Real.rpow_mul hr0.le]
    norm_num
  calc
    (max v (T ^ 4))⁻¹ ≤ v⁻¹ :=
      inv_anti₀ hvpos (le_max_left _ _)
    _ = v ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hvpos.le, Real.rpow_one]
    _ = v ^ (-(0.006 : ℝ)) * v ^ (-(0.994 : ℝ)) := by
      rw [← Real.rpow_add hvpos]
      norm_num
    _ ≤ (r0 ^ 4) ^ (-(0.006 : ℝ)) * v ^ (-(0.994 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hr4 hv (by norm_num)
    _ = r0 ^ (-(0.024 : ℝ)) * (max v (r0 ^ 4)) ^ (-(0.994 : ℝ)) := by
      rw [hpow, hmax]

set_option maxHeartbeats 1200000 in
private lemma cs_normal_quartic_cut {B C K T r0 : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hT : 0 < T) (hr0 : 0 < r0)
    (hseries : (∑' n : ℕ, ENNReal.ofReal
      (Real.exp (4 - (n : ℝ)) * ((n : ℝ) + 1) ^ 4)) ≤ ENNReal.ofReal K)
    (hsub : ∀ (x : Z 4 2) (q : PSQuad) (u : ℝ), 0 < u →
      psNormal B {z | psHeight x q z ≤ u} ≤
        ENNReal.ofReal (C * u ^ 4 / max (vol4 x q) (u ^ 4)))
    (x : Z 4 2) (q : PSQuad) (hq : r0 ^ 4 ≤ vol4 x q) :
    ENNReal.ofReal ((T⁻¹) ^ 4) *
      (∫⁻ z, ENNReal.ofReal (Real.exp (4 - psHeight x q z / T)) ∂psNormal B) ≤
      ENNReal.ofReal (C * K * r0 ^ (-(0.024 : ℝ))) *
        ENNReal.ofReal ((max (vol4 x q) (r0 ^ 4)) ^ (-(0.994 : ℝ))) := by
  let v := vol4 x q
  let A := C * T ^ 4 / max v (T ^ 4)
  have hm : 0 < max v (T ^ 4) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hA : 0 ≤ A := by unfold A; positivity
  have hs (n : ℕ) :
      psNormal B {z | psHeight x q z ≤ ((n : ℝ) + 1) * T} ≤
        ENNReal.ofReal (A * ((n : ℝ) + 1) ^ 4) := by
    refine (hsub x q _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hu : T ≤ ((n : ℝ) + 1) * T := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hT.le]
    have hd : max v (T ^ 4) ≤ max v ((((n : ℝ) + 1) * T) ^ 4) :=
      max_le_max le_rfl (pow_le_pow_left₀ hT.le hu 4)
    calc
      C * (((n : ℝ) + 1) * T) ^ 4 / max v ((((n : ℝ) + 1) * T) ^ 4) ≤
          C * (((n : ℝ) + 1) * T) ^ 4 / max v (T ^ 4) :=
        div_le_div_of_nonneg_left (by positivity) hm hd
      _ = A * ((n : ℝ) + 1) ^ 4 := by
        unfold A; ring
  have he := ps_shell_integral (psNormal B) (ps_height_cont x q).measurable
    (ps_height_nonneg x q) hT hA hseries hs
  refine le_trans (mul_le_mul' le_rfl he) ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (T⁻¹) ^ 4 * (A * K) = C * K * (max v (T ^ 4))⁻¹ := by
      unfold A; field_simp
    _ ≤ C * K * (r0 ^ (-(0.024 : ℝ)) * (max v (r0 ^ 4)) ^ (-(0.994 : ℝ))) :=
      mul_le_mul_of_nonneg_left (cs_volume_loss_cut hr0 hT hq) (by positivity)
    _ = _ := by unfold v; ring

set_option maxHeartbeats 1600000 in
private lemma cs_base_bound {R B C_ball s : ℝ}
    (hR : 1 ≤ R) (hB : 0 < B) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hinv : HasInverseMoment0994 R C_ball s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound σ s C_ball →
        ∀ L T : ℝ, 1 ≤ L → L ^ (-(1.2 : ℝ)) ≤ T →
          psLaw B σ (csBaseSet σ L T) ≤
            ENNReal.ofReal (C₀ * (σ univ).toReal * L ^ (-(3.98 : ℝ))) := by
  obtain ⟨C, hC, hsub⟩ := ps_slab_volume hB
  obtain ⟨K, hK, hseries⟩ := ps_shell_series
  obtain ⟨D, hD, hinv'⟩ := hinv
  obtain ⟨C_cov, hC_cov, hcov⟩ := cs_tube_cover (s := s) hR hCb (by linarith) (by linarith)
  have hs3 : 0 < s - 3 := by linarith
  let c : ℝ := min (1 / 4) ((1 / (16 * Real.exp 1 * C_cov)) ^ (1 / (s - 3)))
  have hc_pos : 0 < c := by
    unfold c
    apply lt_min (by norm_num)
    positivity
  have hc_le : c ≤ 1 / 4 := min_le_left _ _
  have hc_pow : c ^ (s - 3) ≤ 1 / (16 * Real.exp 1 * C_cov) := by
    have h1 : c ≤ (1 / (16 * Real.exp 1 * C_cov)) ^ (1 / (s - 3)) := min_le_right _ _
    calc
      c ^ (s - 3) ≤ ((1 / (16 * Real.exp 1 * C_cov)) ^ (1 / (s - 3))) ^ (s - 3) :=
        Real.rpow_le_rpow hc_pos.le h1 hs3.le
      _ = 1 / (16 * Real.exp 1 * C_cov) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs3.ne', Real.rpow_one]
  refine ⟨65536 * C * K * D * c ^ (-(0.024 : ℝ)), by positivity, ?_⟩
  intro σ _ hsupp hball L T hL hT_ge
  have hLp : 0 < L := by linarith
  have hTp : 0 < T := lt_of_lt_of_le (by positivity) hT_ge
  let u : ℝ := min (L * T) 1
  have hu_pos : 0 < u := lt_min (by positivity) one_pos
  have hu_le1 : u ≤ 1 := min_le_right _ _
  have hu_leLT : u ≤ L * T := min_le_left _ _
  let r0 : ℝ := c * u ^ (1 / (s - 3))
  have hr0_pos : 0 < r0 := by unfold r0; positivity
  have hr0_le : r0 ≤ 1 / 4 := by
    have hu_pow : u ^ (1 / (s - 3)) ≤ 1 :=
      Real.rpow_le_one hu_pos.le hu_le1 (by positivity)
    calc
      r0 = c * u ^ (1 / (s - 3)) := rfl
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hu_pow hc_pos.le
      _ ≤ 1 / 4 := by linarith
  have hsmall : Real.exp 1 * (C_cov * r0 ^ (s - 3)) ≤ L * T / 16 := by
    have hr0_pow : r0 ^ (s - 3) = c ^ (s - 3) * u := by
      unfold r0
      rw [Real.mul_rpow hc_pos.le (by positivity),
        ← Real.rpow_mul hu_pos.le, one_div_mul_cancel hs3.ne', Real.rpow_one]
    rw [hr0_pow]
    have h1 : Real.exp 1 * (C_cov * c ^ (s - 3)) ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_left hc_pow (show 0 ≤ Real.exp 1 * C_cov by positivity)
      calc
        Real.exp 1 * (C_cov * c ^ (s - 3)) = (Real.exp 1 * C_cov) * c ^ (s - 3) := by ring
        _ ≤ (Real.exp 1 * C_cov) * (1 / (16 * Real.exp 1 * C_cov)) := this
        _ = 1 / 16 := by field_simp
    calc
      Real.exp 1 * (C_cov * (c ^ (s - 3) * u)) =
          (Real.exp 1 * (C_cov * c ^ (s - 3))) * u := by ring
      _ ≤ (1 / 16) * (L * T) :=
        mul_le_mul h1 hu_leLT hu_pos.le (by norm_num)
      _ = L * T / 16 := by ring
  have hrate : 65536 * L ^ (-(4 : ℝ)) * r0 ^ (-(0.024 : ℝ)) ≤
      65536 * c ^ (-(0.024 : ℝ)) * L ^ (-(3.98 : ℝ)) := by
    have hLT_ge : L ^ (-(0.2 : ℝ)) ≤ L * T := by
      calc
        L ^ (-(0.2 : ℝ)) = L * L ^ (-(1.2 : ℝ)) := by
          rw [← Real.rpow_one_add' hLp.le (by norm_num)]; norm_num
        _ ≤ L * T := mul_le_mul_of_nonneg_left hT_ge hLp.le
    have hu_ge : L ^ (-(0.2 : ℝ)) ≤ u :=
      le_min hLT_ge (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))
    have hr0_ge : c * L ^ (-(0.2 : ℝ) / (s - 3)) ≤ r0 := by
      unfold r0
      apply mul_le_mul_of_nonneg_left _ hc_pos.le
      calc
        L ^ (-(0.2 : ℝ) / (s - 3)) = (L ^ (-(0.2 : ℝ))) ^ (1 / (s - 3)) := by
          rw [← Real.rpow_mul hLp.le]; ring_nf
        _ ≤ u ^ (1 / (s - 3)) :=
          Real.rpow_le_rpow (by positivity) hu_ge (by positivity)
    have hr0_neg : r0 ^ (-(0.024 : ℝ)) ≤
        c ^ (-(0.024 : ℝ)) * L ^ ((0.0048 : ℝ) / (s - 3)) := by
      calc
        r0 ^ (-(0.024 : ℝ)) ≤
            (c * L ^ (-(0.2 : ℝ) / (s - 3))) ^ (-(0.024 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hr0_ge (by norm_num)
        _ = c ^ (-(0.024 : ℝ)) * (L ^ (-(0.2 : ℝ) / (s - 3))) ^ (-(0.024 : ℝ)) :=
          Real.mul_rpow hc_pos.le (by positivity)
        _ = c ^ (-(0.024 : ℝ)) * L ^ ((0.0048 : ℝ) / (s - 3)) := by
          rw [← Real.rpow_mul hLp.le]
          congr 2
          ring
    have hexp : -(4 : ℝ) + (0.0048 : ℝ) / (s - 3) ≤ -(3.98 : ℝ) := by
      have hdiv : (0.0048 : ℝ) / (s - 3) ≤ (0.0048 : ℝ) / (0.498 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith [show (0.0048 : ℝ) / (0.498 : ℝ) ≤ (0.02 : ℝ) by norm_num]
    calc
      65536 * L ^ (-(4 : ℝ)) * r0 ^ (-(0.024 : ℝ)) ≤
          65536 * L ^ (-(4 : ℝ)) *
            (c ^ (-(0.024 : ℝ)) * L ^ ((0.0048 : ℝ) / (s - 3))) :=
        mul_le_mul_of_nonneg_left hr0_neg (by positivity)
      _ = 65536 * c ^ (-(0.024 : ℝ)) *
            (L ^ (-(4 : ℝ)) * L ^ ((0.0048 : ℝ) / (s - 3))) := by ring
      _ = 65536 * c ^ (-(0.024 : ℝ)) *
            L ^ (-(4 : ℝ) + (0.0048 : ℝ) / (s - 3)) := by
        rw [← Real.rpow_add hLp]
      _ ≤ 65536 * c ^ (-(0.024 : ℝ)) * L ^ (-(3.98 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL hexp) (by positivity)
  haveI : SFinite (psNormal B) := by unfold psNormal; infer_instance
  haveI : SFinite (psQuadLaw σ) := by unfold psQuadLaw; infer_instance
  let indBase := (csBaseSet σ L T).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hindBase_meas : Measurable indBase :=
    measurable_const.indicator (cs_base_set_meas σ L T)
  have hae : ∀ᵐ x ∂σ, x ∈ Metric.closedBall (0 : Z 4 2) R := ae_iff.mpr hsupp
  calc
    psLaw B σ (csBaseSet σ L T) = ∫⁻ p, indBase p ∂psLaw B σ := by
      unfold indBase
      rw [lintegral_indicator (cs_base_set_meas σ L T), setLIntegral_const, one_mul]
    _ = ∫⁻ x, ∫⁻ z, indBase (z.1, z.2, x) ∂psNormal B ∂σ :=
      ps_law_swap B σ hindBase_meas
    _ ≤ ∫⁻ x, ENNReal.ofReal (65536 * L ^ (-(4 : ℝ))) *
          (∫⁻ q, ({q : PSQuad | r0 ^ 4 ≤ vol4 x q}).indicator
            (fun q ↦ ENNReal.ofReal ((T⁻¹) ^ 4) *
              ∫⁻ z, ENNReal.ofReal (Real.exp (4 - psHeight x q z / T)) ∂psNormal B) q
            ∂psQuadLaw σ) ∂σ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with x hx
      let Gx : Set PSQuad := {q | r0 ^ 4 ≤ vol4 x q}
      have hGx : MeasurableSet Gx :=
        measurableSet_le measurable_const (cs_vol4_meas_right x)
      have hpoint (z : ℝ × E 4) :
          indBase (z.1, z.2, x) ≤
            ENNReal.ofReal (65536 * L ^ (-(4 : ℝ))) * ENNReal.ofReal ((T⁻¹) ^ 4) *
              ∫⁻ q, Gx.indicator (psQuartic T (z.1, z.2, x)) q ∂psQuadLaw σ := by
        unfold indBase
        by_cases hp : (z.1, z.2, x) ∈ csBaseSet σ L T
        · rw [Set.indicator_of_mem hp]
          have hcut := cs_quartic_cut σ hLp hTp hr0_pos (z.1, z.2, x) hp
            (fun W hW ↦ hcov σ hsupp hball x hx W hW r0 hr0_pos hr0_le) hsmall
          have hmul : ENNReal.ofReal (65536 * L ^ (-(4 : ℝ))) * ENNReal.ofReal ((T⁻¹) ^ 4) *
              ENNReal.ofReal ((L * T / 16) ^ 4) = 1 := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            have he : L ^ (4 : ℝ) = L ^ (4 : ℕ) := by norm_cast
            have h1 : 65536 * L ^ (-(4 : ℝ)) * (T⁻¹) ^ 4 * (L * T / 16) ^ 4 = 1 := by
              rw [Real.rpow_neg hLp.le, he]
              field_simp; ring
            rw [h1, ENNReal.ofReal_one]
          rw [← hmul]
          exact mul_le_mul' le_rfl hcut
        · rw [Set.indicator_of_notMem hp]
          exact bot_le
      have hswap_meas : Measurable (fun a : (ℝ × E 4) × PSQuad ↦
          Gx.indicator (psQuartic T (a.1.1, a.1.2, x)) a.2) := by
        have hm := ps_pull_left (ps_quartic_meas T) (ps_insert_meas x)
        have hGx_prod : MeasurableSet (Set.univ ×ˢ Gx : Set ((ℝ × E 4) × PSQuad)) :=
          MeasurableSet.univ.prod hGx
        have heq : (fun a : (ℝ × E 4) × PSQuad ↦
            Gx.indicator (psQuartic T (a.1.1, a.1.2, x)) a.2) =
            (Set.univ ×ˢ Gx).indicator (fun a ↦ psQuartic T (a.1.1, a.1.2, x) a.2) := by
          funext a
          by_cases ha : a.2 ∈ Gx
          · simp [ha]
          · simp [ha]
        rw [heq]
        exact hm.indicator hGx_prod
      calc
        (∫⁻ z, indBase (z.1, z.2, x) ∂psNormal B) ≤
            ∫⁻ z, ENNReal.ofReal (65536 * L ^ (-(4 : ℝ))) * ENNReal.ofReal ((T⁻¹) ^ 4) *
              (∫⁻ q, Gx.indicator (psQuartic T (z.1, z.2, x)) q ∂psQuadLaw σ) ∂psNormal B :=
          lintegral_mono hpoint
        _ = ENNReal.ofReal (65536 * L ^ (-(4 : ℝ))) *
              (ENNReal.ofReal ((T⁻¹) ^ 4) *
                ∫⁻ z, ∫⁻ q, Gx.indicator (psQuartic T (z.1, z.2, x)) q ∂psQuadLaw σ ∂psNormal B) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
            mul_assoc]
        _ = ENNReal.ofReal (65536 * L ^ (-(4 : ℝ))) *
              (ENNReal.ofReal ((T⁻¹) ^ 4) *
                ∫⁻ q, ∫⁻ z, Gx.indicator (psQuartic T (z.1, z.2, x)) q ∂psNormal B ∂psQuadLaw σ) := by
          congr 2
          exact lintegral_lintegral_swap hswap_meas.aemeasurable
        _ = ENNReal.ofReal (65536 * L ^ (-(4 : ℝ))) *
              ∫⁻ q, Gx.indicator (fun q ↦ ENNReal.ofReal ((T⁻¹) ^ 4) *
                ∫⁻ z, ENNReal.ofReal (Real.exp (4 - psHeight x q z / T)) ∂psNormal B) q
                ∂psQuadLaw σ := by
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun q ↦ ?_
          by_cases hq : q ∈ Gx
          · simp only [Set.indicator_of_mem hq, ps_quartic_exp]
          · simp [Set.indicator_of_notMem hq]
    _ ≤ ∫⁻ x, ENNReal.ofReal (65536 * L ^ (-(4 : ℝ))) *
          (∫⁻ q, ENNReal.ofReal (C * K * r0 ^ (-(0.024 : ℝ))) *
            ENNReal.ofReal ((max (vol4 x q) (r0 ^ 4)) ^ (-(0.994 : ℝ))) ∂psQuadLaw σ) ∂σ := by
      refine lintegral_mono fun x ↦ mul_le_mul' le_rfl (lintegral_mono fun q ↦ ?_)
      by_cases hq : r0 ^ 4 ≤ vol4 x q
      · rw [Set.indicator_of_mem hq]
        exact cs_normal_quartic_cut hC hK hTp hr0_pos hseries hsub x q hq
      · rw [Set.indicator_of_notMem hq]
        exact bot_le
    _ = ENNReal.ofReal (65536 * L ^ (-(4 : ℝ))) *
          ENNReal.ofReal (C * K * r0 ^ (-(0.024 : ℝ))) *
            (∫⁻ x, ∫⁻ q, ENNReal.ofReal
              ((max (vol4 x q) (r0 ^ 4)) ^ (-(0.994 : ℝ))) ∂psQuadLaw σ ∂σ) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
    _ ≤ ENNReal.ofReal (65536 * L ^ (-(4 : ℝ))) *
          ENNReal.ofReal (C * K * r0 ^ (-(0.024 : ℝ))) *
            ENNReal.ofReal (D * (σ univ).toReal) :=
      mul_le_mul' le_rfl (hinv' σ hsupp hball r0 hr0_pos)
    _ ≤ ENNReal.ofReal (65536 * C * K * D * c ^ (-(0.024 : ℝ)) *
          (σ univ).toReal * L ^ (-(3.98 : ℝ))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        65536 * L ^ (-(4 : ℝ)) * (C * K * r0 ^ (-(0.024 : ℝ))) * (D * (σ univ).toReal) =
            (65536 * L ^ (-(4 : ℝ)) * r0 ^ (-(0.024 : ℝ))) * (C * K * D * (σ univ).toReal) := by
          ring
        _ ≤ (65536 * c ^ (-(0.024 : ℝ)) * L ^ (-(3.98 : ℝ))) *
              (C * K * D * (σ univ).toReal) :=
          mul_le_mul_of_nonneg_right hrate (by positivity)
        _ = _ := by ring

private def psProj (z : ℝ × E 4) (x : Z 4 2) : ℝ :=
  slabDot z.1 z.2 x

private lemma ps_proj_cont (z : ℝ × E 4) : Continuous (psProj z) := by
  unfold psProj slabDot
  fun_prop

private lemma ps_proj_sub (z : ℝ × E 4) (x y : Z 4 2) :
    psForm (z.1, z.2, x) y = psProj z y - psProj z x := by
  unfold psForm psProj slabDot
  simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_right]
  ring

private def psSignal (σ : Measure (Z 4 2)) (z : ℝ × E 4) (t u : ℝ) : ℝ :=
  psValue σ (fun y ↦ psProj z y - u) t -
    psValue σ (fun y ↦ psProj z y - u) (16 * t)

private lemma ps_signal_at (σ : Measure (Z 4 2)) (z : ℝ × E 4)
    (t : ℝ) (x : Z 4 2) :
    psSignal σ z t (psProj z x) =
      psField σ t (z.1, z.2, x) - psField σ (16 * t) (z.1, z.2, x) := by
  have he : psForm (z.1, z.2, x) = fun y ↦ psProj z y - psProj z x :=
    funext (ps_proj_sub z x)
  unfold psField psSignal
  rw [he]

private lemma ps_signal_meas (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) (t : ℝ) : Measurable (psSignal σ z t) := by
  have h (r : ℝ) :
      Measurable (fun u : ℝ ↦ psValue σ (fun y ↦ psProj z y - u) r) := by
    have hc : Continuous (fun p : ℝ × Z 4 2 ↦
        Real.exp (1 - |psProj z p.2 - p.1| / r)) := by
      exact (continuous_const.sub
        ((((ps_proj_cont z).comp continuous_snd).sub continuous_fst).abs.div_const r)).rexp
    have hi : Measurable (fun u : ℝ ↦
        ∫ y, Real.exp (1 - |psProj z y - u| / r) ∂σ) := by
      first
      | exact hc.stronglyMeasurable.integral_prod_right.measurable
      | exact hc.stronglyMeasurable.integral_prod_right'.measurable
    exact hi.div_const r
  exact (h t).sub (h (16 * t))

private lemma ps_value_bound (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {f : Z 4 2 → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 < t) :
    psValue σ f t ≤ (σ univ).toReal * Real.exp 1 / t := by
  unfold psValue
  apply div_le_div_of_nonneg_right _ ht.le
  calc
    (∫ y, Real.exp (1 - |f y| / t) ∂σ) ≤ ∫ _y, Real.exp 1 ∂σ := by
      refine integral_mono (ps_exp_int σ hf ht) (integrable_const _) ?_
      intro y
      exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (abs_nonneg _) ht.le))
    _ = _ := by simp [integral_const, Measure.real]

private lemma ps_signal_sq_int (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    IntegrableOn (fun u ↦ psSignal σ z t u ^ 2) (Set.Ioc a b) := by
  let M := (σ univ).toReal * Real.exp 1
  have hM : 0 ≤ M := by unfold M; positivity
  have h16 : 0 < 16 * t := by positivity
  refine (integrable_const (μ := volume.restrict (Set.Ioc a b))
    ((M / t + M / (16 * t)) ^ 2)).mono'
    ((ps_signal_meas σ z t).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with u
  have hf : Continuous (fun y ↦ psProj z y - u) :=
    (ps_proj_cont z).sub continuous_const
  have h₁ := ps_value_bound σ hf ht
  have h₂ := ps_value_bound σ hf h16
  have hn₁ := ps_value_nonneg σ (fun y ↦ psProj z y - u) ht
  have hn₂ := ps_value_nonneg σ (fun y ↦ psProj z y - u) h16
  have ha : |psSignal σ z t u| ≤ M / t + M / (16 * t) := by
    unfold psSignal M
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ha 2

private lemma ps_interval_square {F H : ℝ → ℝ} {a b t : ℝ}
    (ht : 0 < t) (hab : a ≤ b) (hbt : b ≤ a + t)
    (hi : IntegrableOn H (Set.Ioc a b))
    (hi₂ : IntegrableOn (fun u ↦ H u ^ 2) (Set.Ioc a (a + t)))
    (he : (∫ u in Set.Ioc a b, H u) = F b - F a) :
    (F b - F a) ^ 2 ≤ t * ∫ u in Set.Ioc a (a + t), H u ^ 2 := by
  let m := F b - F a
  have hsub : Set.Ioc a b ⊆ Set.Ioc a (a + t) :=
    Set.Ioc_subset_Ioc le_rfl hbt
  have hi₂' := hi₂.mono_set hsub
  have hc :
      (∫ u in Set.Ioc a b, 2 * t * m * H u) ≤
        ∫ u in Set.Ioc a b, m ^ 2 + t ^ 2 * H u ^ 2 := by
    refine integral_mono (hi.const_mul _) ((integrable_const _).add
      (hi₂'.const_mul _)) ?_
    intro u
    nlinarith [sq_nonneg (m - t * H u)]
  rw [integral_const_mul, he, integral_add (integrable_const _)
    (hi₂'.const_mul _), setIntegral_const, integral_const_mul,
    smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hc
  have hmono :
      (∫ u in Set.Ioc a b, H u ^ 2) ≤
        ∫ u in Set.Ioc a (a + t), H u ^ 2 := by
    exact setIntegral_mono_set hi₂ (ae_of_all _ fun _ ↦ sq_nonneg _)
      (ae_of_all _ fun _ h ↦ hsub h)
  have hm : (b - a) * m ^ 2 ≤ t * m ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hm' := mul_le_mul_of_nonneg_left hmono (sq_nonneg t)
  apply le_of_mul_le_mul_left _ ht
  unfold m at hc hm
  nlinarith

private lemma ps_local_square {F H : ℝ → ℝ} {a t : ℝ}
    (ht : 0 < t)
    (hiF : IntegrableOn (fun u ↦ F u ^ 2) (Set.Ioc a (a + t)))
    (hiH : IntegrableOn (fun u ↦ H u ^ 2) (Set.Ioc a (a + t)))
    (hprim : ∀ b ∈ Set.Ioc a (a + t),
      IntegrableOn H (Set.Ioc a b) ∧
      (∫ u in Set.Ioc a b, H u) = F b - F a) :
    t * F a ^ 2 ≤
      2 * ∫ u in Set.Ioc a (a + t), F u ^ 2 + t ^ 2 * H u ^ 2 := by
  let I := Set.Ioc a (a + t)
  let J := ∫ u in I, H u ^ 2
  have hc : (∫ _u in I, F a ^ 2) ≤
      ∫ u in I, 2 * F u ^ 2 + 2 * t * J := by
    refine integral_mono_ae (integrable_const _)
      ((hiF.const_mul _).add (integrable_const _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨hi, he⟩ := hprim u hu
    have hd : (F u - F a) ^ 2 ≤ t * J :=
      ps_interval_square ht hu.1.le hu.2 hi hiH he
    nlinarith [sq_nonneg (2 * F u - F a)]
  have hvol : volume.real I = t := by
    unfold I Measure.real
    rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal ht.le]
  rw [setIntegral_const, integral_add (hiF.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, hvol, smul_eq_mul, smul_eq_mul] at hc
  rw [integral_add hiF (hiH.const_mul _), integral_const_mul]
  unfold J I at hc
  linarith

private def psDerivative (σ : Measure (Z 4 2)) (z : ℝ × E 4) (t u : ℝ) : ℝ :=
  ∫ y, (if u ≤ psProj z y then (1 : ℝ) else -1) *
    (Real.exp (1 - |psProj z y - u| / t) / t ^ 2 -
      Real.exp (1 - |psProj z y - u| / (16 * t)) / (16 * t) ^ 2) ∂σ

private def psTraceEnergy (σ : Measure (Z 4 2)) (z : ℝ × E 4) (t u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (psSignal σ z t u ^ 2 + t ^ 2 * psDerivative σ z t u ^ 2)

private lemma ps_derivative_meas (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) (t : ℝ) : Measurable (psDerivative σ z t) := by
  have hp : Measurable (fun p : ℝ × Z 4 2 ↦ psProj z p.2) :=
    (ps_proj_cont z).measurable.comp measurable_snd
  have hs : Measurable (fun p : ℝ × Z 4 2 ↦
      if p.1 ≤ psProj z p.2 then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_le measurable_fst hp) measurable_const measurable_const
  have he (r : ℝ) : Measurable (fun p : ℝ × Z 4 2 ↦
      Real.exp (1 - |psProj z p.2 - p.1| / r) / r ^ 2) :=
    (measurable_const.sub ((hp.sub measurable_fst).abs.div_const r)).exp.div_const _
  have hm := (hs.mul ((he t).sub (he (16 * t)))).stronglyMeasurable
  unfold psDerivative
  first
  | exact hm.integral_prod_right.measurable
  | exact hm.integral_prod_right'.measurable

private lemma ps_trace_meas (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) (t : ℝ) : Measurable (psTraceEnergy σ z t) := by
  exact (((ps_signal_meas σ z t).pow_const 2).add
    (measurable_const.mul ((ps_derivative_meas σ z t).pow_const 2))).ennreal_ofReal

private def psPulse (t v u : ℝ) : ℝ :=
  Real.exp (1 - |v - u| / t) / t

private def psSlope (t v u : ℝ) : ℝ :=
  (if u ≤ v then (1 : ℝ) else -1) * (Real.exp (1 - |v - u| / t) / t ^ 2)

private lemma ps_slope_bound {t : ℝ} (ht : 0 < t) (v u : ℝ) :
    ‖psSlope t v u‖ ≤ Real.exp 1 / t ^ 2 := by
  have he : Real.exp (1 - |v - u| / t) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (abs_nonneg _) ht.le))
  have hn : 0 ≤ Real.exp (1 - |v - u| / t) / t ^ 2 := by positivity
  unfold psSlope
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
  have hs : |if u ≤ v then (1 : ℝ) else -1| = 1 := by
    split <;> norm_num
  rw [hs, one_mul]
  exact div_le_div_of_nonneg_right he (sq_nonneg _)

private lemma ps_slope_int {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t)
    (v u : X → ℝ) (hv : Measurable v) (hu : Measurable u) :
    Integrable (fun x ↦ psSlope t (v x) (u x)) μ := by
  have hs : Measurable (fun x ↦ if u x ≤ v x then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_le hu hv) measurable_const measurable_const
  have he : Measurable (fun x ↦ Real.exp (1 - |v x - u x| / t) / t ^ 2) :=
    (measurable_const.sub ((hv.sub hu).abs.div_const t)).exp.div_const _
  exact (integrable_const (μ := μ) (Real.exp 1 / t ^ 2)).mono'
    (hs.mul he).aestronglyMeasurable
    (ae_of_all μ fun x ↦ ps_slope_bound ht (v x) (u x))

private lemma ps_slope_branch (t v c a b : ℝ) (hab : a ≤ b)
    (hc : ∀ u ∈ Set.Icc a b, |v - u| = c * (v - u))
    (hs : ∀ u ∈ Set.Ioc a b, (if u ≤ v then (1 : ℝ) else -1) = c) :
    (∫ u in Set.Ioc a b, psSlope t v u) = psPulse t v b - psPulse t v a := by
  let P : ℝ → ℝ := fun u ↦ Real.exp (1 - c * (v - u) / t) / t
  let D : ℝ → ℝ := fun u ↦ c * (Real.exp (1 - c * (v - u) / t) / t ^ 2)
  have hd (u : ℝ) : HasDerivAt P (D u) u := by
    have h := (((hasDerivAt_const u (1 : ℝ)).sub
      ((((hasDerivAt_const u v).sub (hasDerivAt_id' u)).const_mul c).div_const t)).exp).div_const t
    unfold P D
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  have hD : Continuous D := by
    unfold D
    fun_prop
  calc
    (∫ u in Set.Ioc a b, psSlope t v u) = ∫ u in Set.Ioc a b, D u := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      unfold psSlope D
      rw [hs u hu, hc u ⟨hu.1.le, hu.2⟩]
    _ = P b - P a := by
      rw [← intervalIntegral.integral_of_le hab]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hd u) (hD.intervalIntegrable _ _)
    _ = psPulse t v b - psPulse t v a := by
      unfold P psPulse
      rw [hc b ⟨hab, le_rfl⟩, hc a ⟨le_rfl, hab⟩]

private lemma ps_slope_primitive {t : ℝ} (ht : 0 < t) (v a b : ℝ) (hab : a ≤ b) :
    (∫ u in Set.Ioc a b, psSlope t v u) = psPulse t v b - psPulse t v a := by
  have hleft (l r : ℝ) (hlr : l ≤ r) (hr : r ≤ v) :
      (∫ u in Set.Ioc l r, psSlope t v u) = psPulse t v r - psPulse t v l := by
    refine ps_slope_branch t v 1 l r hlr ?_ ?_
    · intro u hu
      rw [abs_of_nonneg (sub_nonneg.mpr (hu.2.trans hr)), one_mul]
    · intro u hu
      exact if_pos (hu.2.trans hr)
  have hright (l r : ℝ) (hlr : l ≤ r) (hl : v ≤ l) :
      (∫ u in Set.Ioc l r, psSlope t v u) = psPulse t v r - psPulse t v l := by
    refine ps_slope_branch t v (-1) l r hlr ?_ ?_
    · intro u hu
      rw [abs_of_nonpos (sub_nonpos.mpr (hl.trans hu.1))]
      ring
    · intro u hu
      exact if_neg (not_le.mpr (hl.trans_lt hu.1))
  by_cases hb : b ≤ v
  · exact hleft a b hab hb
  by_cases ha : v ≤ a
  · exact hright a b hab ha
  have hav := (lt_of_not_ge ha).le
  have hvb := (lt_of_not_ge hb).le
  have hi (l r : ℝ) (hlr : l ≤ r) :
      IntervalIntegrable (psSlope t v) volume l r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr]
    exact ps_slope_int (volume.restrict (Set.Ioc l r)) ht
      (fun _ ↦ v) (fun u ↦ u) measurable_const measurable_id
  rw [← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_add_adjacent_intervals (hi a v hav) (hi v b hvb),
    intervalIntegral.integral_of_le hav, intervalIntegral.integral_of_le hvb,
    hleft a v hav le_rfl, hright v b hvb le_rfl]
  ring

private lemma ps_pulse_int (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Integrable (fun y ↦ psPulse t (psProj z y) u) σ := by
  exact (ps_exp_int σ (f := fun y ↦ psProj z y - u)
    ((ps_proj_cont z).sub continuous_const) ht).div_const t

private lemma ps_signal_pulse (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∫ y, psPulse t (psProj z y) u - psPulse (16 * t) (psProj z y) u ∂σ) =
      psSignal σ z t u := by
  rw [integral_sub (ps_pulse_int σ z ht u)
    (ps_pulse_int σ z (show 0 < 16 * t by positivity) u)]
  unfold psSignal psValue psPulse
  simp only [div_eq_mul_inv, integral_mul_const]

set_option maxHeartbeats 1200000 in
private lemma ps_derivative_primitive (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) {t : ℝ} (ht : 0 < t) (a b : ℝ) (hab : a ≤ b) :
    IntegrableOn (psDerivative σ z t) (Set.Ioc a b) ∧
    IntegrableOn (fun u ↦ psDerivative σ z t u ^ 2) (Set.Ioc a b) ∧
    (∫ u in Set.Ioc a b, psDerivative σ z t u) =
      psSignal σ z t b - psSignal σ z t a := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioc a b)
  let D : ℝ → Z 4 2 → ℝ := fun u y ↦
    psSlope t (psProj z y) u - psSlope (16 * t) (psProj z y) u
  let M := Real.exp 1 / t ^ 2 + Real.exp 1 / (16 * t) ^ 2
  have ht' : 0 < 16 * t := by positivity
  have hp := (ps_proj_cont z).measurable
  have he (u : ℝ) : psDerivative σ z t u = ∫ y, D u y ∂σ := by
    simp only [psDerivative, D, psSlope, mul_sub]
  have hi (u : ℝ) : Integrable (D u) σ :=
    (ps_slope_int σ ht (psProj z) (fun _ ↦ u) hp measurable_const).sub
      (ps_slope_int σ ht' (psProj z) (fun _ ↦ u) hp measurable_const)
  have hprod : Integrable (Function.uncurry D) (ν.prod σ) := by
    have hm : Measurable (fun p : ℝ × Z 4 2 ↦ psProj z p.2) :=
      hp.comp measurable_snd
    exact (ps_slope_int (ν.prod σ) ht (fun p ↦ psProj z p.2)
      Prod.fst hm measurable_fst).sub
        (ps_slope_int (ν.prod σ) ht' (fun p ↦ psProj z p.2)
          Prod.fst hm measurable_fst)
  have hb (u : ℝ) : ‖psDerivative σ z t u‖ ≤ σ.real univ * M := by
    rw [he]
    calc
      ‖∫ y, D u y ∂σ‖ ≤ ∫ y, ‖D u y‖ ∂σ := norm_integral_le_integral_norm _
      _ ≤ ∫ _y, M ∂σ := by
        refine integral_mono (hi u).norm (integrable_const _) ?_
        intro y
        exact (norm_sub_le _ _).trans
          (add_le_add (ps_slope_bound ht _ _) (ps_slope_bound ht' _ _))
      _ = _ := by rw [integral_const, smul_eq_mul]
  have hd := ps_derivative_meas σ z t
  refine ⟨?_, ?_, ?_⟩
  · exact (integrable_const (μ := ν) (σ.real univ * M)).mono'
      hd.aestronglyMeasurable (ae_of_all ν hb)
  · refine (integrable_const (μ := ν) ((σ.real univ * M) ^ 2)).mono'
      (hd.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb u) 2
  · have hs (r : ℝ) (hr : 0 < r) (y : Z 4 2) :
        Integrable (fun u ↦ psSlope r (psProj z y) u) ν :=
      ps_slope_int ν hr (fun _ ↦ psProj z y) (fun u ↦ u)
        measurable_const measurable_id
    have hpi (u : ℝ) :
        Integrable (fun y ↦ psPulse t (psProj z y) u -
          psPulse (16 * t) (psProj z y) u) σ :=
      (ps_pulse_int σ z ht u).sub (ps_pulse_int σ z ht' u)
    calc
      (∫ u in Set.Ioc a b, psDerivative σ z t u) =
          ∫ u, ∫ y, D u y ∂σ ∂ν := by
        simp_rw [he]
        rfl
      _ = ∫ y, ∫ u, D u y ∂ν ∂σ := by
        apply integral_integral_swap
        exact hprod
      _ = ∫ y, (psPulse t (psProj z y) b - psPulse (16 * t) (psProj z y) b) -
          (psPulse t (psProj z y) a - psPulse (16 * t) (psProj z y) a) ∂σ := by
        apply integral_congr_ae
        filter_upwards with y
        unfold D
        rw [integral_sub (hs t ht y) (hs (16 * t) ht' y)]
        unfold ν
        rw [ps_slope_primitive ht _ _ _ hab, ps_slope_primitive ht' _ _ _ hab]
        ring
      _ = _ := by
        rw [integral_sub (hpi b) (hpi a),
          ps_signal_pulse σ z ht b, ps_signal_pulse σ z ht a]

private lemma ps_trace_local (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ENNReal.ofReal (t * psSignal σ z t a ^ 2) ≤
      ENNReal.ofReal 2 * ∫⁻ u in Set.Ioc a (a + t), psTraceEnergy σ z t u := by
  have hiF := ps_signal_sq_int σ z ht a (a + t)
  have hiH := (ps_derivative_primitive σ z ht a (a + t) (by linarith)).2.1
  have hc := ps_local_square (F := psSignal σ z t) (H := psDerivative σ z t)
    ht hiF hiH (by
      intro b hb
      obtain ⟨hi, _, he⟩ := ps_derivative_primitive σ z ht a b hb.1.le
      exact ⟨hi, he⟩)
  have hi : IntegrableOn (fun u ↦ psSignal σ z t u ^ 2 +
      t ^ 2 * psDerivative σ z t u ^ 2) (Set.Ioc a (a + t)) :=
    hiF.add (hiH.const_mul (t ^ 2))
  have hn : ∀ᵐ u ∂(volume.restrict (Set.Ioc a (a + t))),
      0 ≤ psSignal σ z t u ^ 2 + t ^ 2 * psDerivative σ z t u ^ 2 :=
    ae_of_all _ fun _ ↦ by positivity
  refine (ENNReal.ofReal_le_ofReal hc).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  exact congrArg (fun q : ℝ≥0∞ ↦ ENNReal.ofReal 2 * q)
    (ofReal_integral_eq_lintegral_ofReal hi hn)

private lemma ps_trace_slice {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f g : X → ℝ)
    (hf : Measurable f) (t u : ℝ) (ht : 0 < t)
    (hg : ∀ x, 0 < g x)
    (hden : ∀ x, u ∈ Set.Ioc (f x) (f x + t) →
      (μ {y | u ∈ Set.Ioc (f y) (f y + t)}).toReal ≤ 16 * (t * g x)) :
    (∫⁻ x, {x | u ∈ Set.Ioc (f x) (f x + t)}.indicator
      (fun x ↦ ENNReal.ofReal (2 / (t * g x))) x ∂μ) ≤
        ENNReal.ofReal 32 := by
  let S := {x | u ∈ Set.Ioc (f x) (f x + t)}
  have hS : MeasurableSet S :=
    (measurableSet_lt hf measurable_const).inter
      (measurableSet_le measurable_const (hf.add measurable_const))
  rw [lintegral_indicator hS]
  by_cases hm : μ S = 0
  · rw [Measure.restrict_eq_zero.mpr hm]
    simp
  have hm' : 0 < (μ S).toReal :=
    ENNReal.toReal_pos hm (measure_ne_top μ S)
  calc
    (∫⁻ x in S, ENNReal.ofReal (2 / (t * g x)) ∂μ) ≤
        ∫⁻ _x in S, ENNReal.ofReal (32 / (μ S).toReal) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_div_iff₀ (mul_pos ht (hg x)) hm']
      have h : (μ S).toReal ≤ 16 * (t * g x) := hden x hx
      linarith
    _ = _ := by
      rw [setLIntegral_const]
      calc
        ENNReal.ofReal (32 / (μ S).toReal) * μ S =
            ENNReal.ofReal (32 / (μ S).toReal) *
              ENNReal.ofReal (μ S).toReal := by
          rw [ENNReal.ofReal_toReal (measure_ne_top μ S)]
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hm'.ne']

set_option maxHeartbeats 1200000 in
private lemma ps_trace_transfer {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f g : X → ℝ)
    (hf : Measurable f) (hgm : Measurable g) (hg : ∀ x, 0 < g x)
    {t : ℝ} (ht : 0 < t)
    (F : ℝ → ℝ) (E₀ : ℝ → ℝ≥0∞) (hE : Measurable E₀)
    (hloc : ∀ a, ENNReal.ofReal (t * F a ^ 2) ≤
      ENNReal.ofReal 2 * ∫⁻ u in Set.Ioc a (a + t), E₀ u)
    (hden : ∀ u x, u ∈ Set.Ioc (f x) (f x + t) →
      (μ {y | u ∈ Set.Ioc (f y) (f y + t)}).toReal ≤ 16 * (t * g x)) :
    (∫⁻ x, ENNReal.ofReal (F (f x) ^ 2 / g x) ∂μ) ≤
      ENNReal.ofReal 32 * ∫⁻ u, E₀ u := by
  let S := {p : X × ℝ | p.2 ∈ Set.Ioc (f p.1) (f p.1 + t)}
  let J : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 / (t * g x))
  let W : X × ℝ → ℝ≥0∞ := S.indicator (fun p ↦ J p.1 * E₀ p.2)
  have hS : MeasurableSet S :=
    (measurableSet_lt (hf.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd
        ((hf.comp measurable_fst).add measurable_const))
  have hJ : Measurable J :=
    (measurable_const.div (measurable_const.mul hgm)).ennreal_ofReal
  have hW : Measurable W :=
    ((hJ.comp measurable_fst).mul (hE.comp measurable_snd)).indicator hS
  have hrow (x : X) :
      ENNReal.ofReal (F (f x) ^ 2 / g x) ≤ ∫⁻ u, W (x, u) := by
    have hx := hg x
    have he : (fun u ↦ W (x, u)) =
        (Set.Ioc (f x) (f x + t)).indicator (fun u ↦ J x * E₀ u) := by
      funext u
      by_cases hu : u ∈ Set.Ioc (f x) (f x + t)
      · have hp : (x, u) ∈ S := hu
        simp only [W, Set.indicator_of_mem hp, Set.indicator_of_mem hu]
      · have hp : (x, u) ∉ S := hu
        simp only [W, Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
    rw [he, lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ hE]
    calc
      ENNReal.ofReal (F (f x) ^ 2 / g x) =
          ENNReal.ofReal (1 / (t * g x)) *
            ENNReal.ofReal (t * F (f x) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      _ ≤ ENNReal.ofReal (1 / (t * g x)) *
          (ENNReal.ofReal 2 * ∫⁻ u in Set.Ioc (f x) (f x + t), E₀ u) :=
        mul_le_mul' le_rfl (hloc _)
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        unfold J
        congr 2
        ring
  have hcol (u : ℝ) :
      (∫⁻ x, W (x, u) ∂μ) ≤ ENNReal.ofReal 32 * E₀ u := by
    let T := {x | u ∈ Set.Ioc (f x) (f x + t)}
    have hT : MeasurableSet T :=
      (measurableSet_lt hf measurable_const).inter
        (measurableSet_le measurable_const (hf.add measurable_const))
    have he : (fun x ↦ W (x, u)) = fun x ↦ T.indicator J x * E₀ u := by
      funext x
      by_cases hx : x ∈ T
      · have hp : (x, u) ∈ S := hx
        simp only [W, Set.indicator_of_mem hp, Set.indicator_of_mem hx]
      · have hp : (x, u) ∉ S := hx
        simp only [W, Set.indicator_of_notMem hp, Set.indicator_of_notMem hx, zero_mul]
    rw [he, lintegral_mul_const _ (hJ.indicator hT)]
    exact mul_le_mul' (ps_trace_slice μ f g hf t u ht hg (hden u)) le_rfl
  calc
    (∫⁻ x, ENNReal.ofReal (F (f x) ^ 2 / g x) ∂μ) ≤
        ∫⁻ x, ∫⁻ u, W (x, u) ∂volume ∂μ := lintegral_mono hrow
    _ = ∫⁻ u, ∫⁻ x, W (x, u) ∂μ ∂volume := by
      apply lintegral_lintegral_swap
      exact hW.aemeasurable
    _ ≤ ∫⁻ u, ENNReal.ofReal 32 * E₀ u := lintegral_mono hcol
    _ = _ := lintegral_const_mul _ hE

private lemma ps_trace_denominator (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (u : ℝ) (x : Z 4 2) (hx : u ∈ Set.Ioc (psProj z x) (psProj z x + t)) :
    (σ {y | u ∈ Set.Ioc (psProj z y) (psProj z y + t)}).toReal ≤
      16 * (t * (L + psField σ (16 * t) (z.1, z.2, x))) := by
  let S := {y | u ∈ Set.Ioc (psProj z y) (psProj z y + t)}
  let f := psForm (z.1, z.2, x)
  let M := L + psField σ (16 * t) (z.1, z.2, x)
  have ht' : 0 < 16 * t := by positivity
  have hn : 0 ≤ psField σ (16 * t) (z.1, z.2, x) :=
    ps_value_nonneg σ _ ht'
  have hM : 0 < M := by unfold M; linarith
  have hsub : S ⊆ {y | |f y| ≤ 16 * t} := by
    intro y hy
    change |psForm (z.1, z.2, x) y| ≤ 16 * t
    rw [ps_proj_sub]
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hb : σ S ≤ ENNReal.ofReal (M * (16 * t)) := by
    by_contra! h
    have h' := ps_value_of_slab σ (ps_form_cont_right (z.1, z.2, x))
      hM ht' (h.trans_le (measure_mono hsub))
    change M ≤ psField σ (16 * t) (z.1, z.2, x) at h'
    unfold M at h'
    linarith
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (mul_nonneg hM.le ht'.le)] at hc
  change (σ S).toReal ≤ 16 * (t * M)
  exact hc.trans_eq (by ring)

set_option maxHeartbeats 800000 in
private lemma ps_osc_trace (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (psOsc σ L t (z.1, z.2, x)) ∂σ) ≤
      ENNReal.ofReal 32 * ∫⁻ u, psTraceEnergy σ z t u := by
  let g : Z 4 2 → ℝ := fun x ↦ L + psField σ (16 * t) (z.1, z.2, x)
  have hm : Measurable g :=
    measurable_const.add ((ps_field_meas σ (16 * t)).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hp (x : Z 4 2) : 0 < g x :=
    add_pos_of_pos_of_nonneg hL (ps_value_nonneg σ _ (by positivity))
  have h := ps_trace_transfer σ (psProj z) g (ps_proj_cont z).measurable hm hp ht
    (psSignal σ z t) (psTraceEnergy σ z t) (ps_trace_meas σ z t)
    (ps_trace_local σ z ht) (ps_trace_denominator σ z hL ht)
  simp_rw [ps_signal_at] at h
  exact h

private lemma ps_global_frost {R C_ball s : ℝ}
    (hCb : 0 < C_ball) (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound σ s C_ball →
        (σ univ).toReal ≤ M ∧ Frost σ s M := by
  classical
  let K := Metric.closedBall (0 : Z 4 2) R
  have hk : IsCompact K := isCompact_closedBall _ _
  have hcov : K ⊆ ⋃ x : Z 4 2, Metric.ball x 1 := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self one_pos⟩
  obtain ⟨F, hF⟩ := hk.elim_finite_subcover
    (fun x : Z 4 2 ↦ Metric.ball x 1) (fun _ ↦ Metric.isOpen_ball) hcov
  let M := C_ball + (F.card : ℝ) * C_ball
  have hM : 0 < M := by unfold M; positivity
  have hCM : C_ball ≤ M := by
    unfold M
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨M, hM, ?_⟩
  intro σ _ hsupp hball
  have hae : ∀ᵐ x ∂σ, x ∈ K := ae_iff.mpr hsupp
  have hmass : σ univ ≤ ENNReal.ofReal M := by
    calc
      σ univ ≤ σ K := by
        apply measure_mono_ae
        filter_upwards [hae] with x hx _
        exact hx
      _ ≤ σ (⋃ x ∈ F, Metric.ball x 1) := measure_mono hF
      _ ≤ ∑ x ∈ F, σ (Metric.ball x 1) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _x ∈ F, ENNReal.ofReal C_ball := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        refine (measure_mono Metric.ball_subset_closedBall).trans ?_
        simpa only [Real.one_rpow, mul_one] using
          hball x 1 one_pos le_rfl
      _ = ENNReal.ofReal ((F.card : ℝ) * C_ball) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left hCb.le)
  constructor
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    rwa [ENNReal.toReal_ofReal hM.le] at h
  · intro x r hr
    by_cases h : r ≤ 1
    · exact (hball x r hr h).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCM (by positivity)))
    · have hp : 1 ≤ r ^ s := Real.one_le_rpow (le_of_not_ge h) hs.le
      exact (measure_mono (Set.subset_univ _)).trans
        (hmass.trans (ENNReal.ofReal_le_ofReal
          (le_mul_of_one_le_right hM.le hp)))

private def psPair (σ : Measure (Z 4 2)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal
    (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂σ ∂σ

private lemma ps_gaussian_shell {t d : ℝ} (ht : 0 < t) :
    Real.exp (-d ^ 2 / (2 * t ^ 2)) ≤ Real.exp (4 - d / t) := by
  apply Real.exp_le_exp.mpr
  field_simp
  <;> nlinarith [sq_nonneg (d - t), sq_nonneg t]

private lemma ps_pair_bound {s M : ℝ} (hM : 0 < M) (hs : s ≤ 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
      Frost σ s M → ∀ t : ℝ, 0 < t →
        psPair σ t ≤ ENNReal.ofReal (D * (σ univ).toReal * t ^ s) := by
  obtain ⟨K, hK, hseries⟩ := ps_shell_series
  refine ⟨M * K, by positivity, ?_⟩
  intro σ _ hσ t ht
  have hinner (x : Z 4 2) :
      (∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂σ) ≤
        ENNReal.ofReal (M * t ^ s * K) := by
    have hf : Measurable (fun y : Z 4 2 ↦ ‖x - y‖) :=
      (continuous_const.sub continuous_id).norm.measurable
    have hsub (n : ℕ) :
        σ {y | ‖x - y‖ ≤ ((n : ℝ) + 1) * t} ≤
          ENNReal.ofReal (M * t ^ s * ((n : ℝ) + 1) ^ 4) := by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hp : ((n : ℝ) + 1) ^ s ≤ ((n : ℝ) + 1) ^ (4 : ℕ) := by
        have h := Real.rpow_le_rpow_of_exponent_le hn hs
        have he : ((n : ℝ) + 1) ^ (4 : ℝ) =
            ((n : ℝ) + 1) ^ (4 : ℕ) := by norm_cast
        rwa [he] at h
      calc
        σ {y | ‖x - y‖ ≤ ((n : ℝ) + 1) * t} ≤
            σ (Metric.closedBall x (((n : ℝ) + 1) * t)) := by
          apply measure_mono
          intro y hy
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
          exact hy
        _ ≤ ENNReal.ofReal (M * (((n : ℝ) + 1) * t) ^ s) :=
          hσ x _ (by positivity)
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow (by positivity) ht.le]
          calc
            M * (((n : ℝ) + 1) ^ s * t ^ s) =
                M * t ^ s * ((n : ℝ) + 1) ^ s := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    calc
      (∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂σ) ≤
          ∫⁻ y, ENNReal.ofReal (Real.exp (4 - ‖x - y‖ / t)) ∂σ :=
        lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (ps_gaussian_shell ht)
      _ ≤ _ := ps_shell_integral σ hf (fun _ ↦ norm_nonneg _) ht
        (show 0 ≤ M * t ^ s by positivity) hseries hsub
  unfold psPair
  calc
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal
        (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂σ ∂σ) ≤
        ∫⁻ _x, ENNReal.ofReal (M * t ^ s * K) ∂σ :=
      lintegral_mono hinner
    _ = ENNReal.ofReal (M * t ^ s * K) * ENNReal.ofReal (σ univ).toReal := by
      rw [lintegral_const, ENNReal.ofReal_toReal (measure_ne_top σ univ)]
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

private def psPairSeries (σ : Measure (Z 4 2)) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ n) ^ (3.4975 : ℝ)) *
    psPair σ ((2 : ℝ)⁻¹ ^ n)

private lemma ps_pair_scale (s : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ n) ^ (3.4975 : ℝ) * ((2 : ℝ)⁻¹ ^ n) ^ s =
      ((2 : ℝ) ^ (3.4975 - s)) ^ n := by
  rw [inv_pow, Real.inv_rpow (by positivity), ← div_eq_mul_inv,
    ← Real.rpow_sub (by positivity)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm (n : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma ps_pair_series_bound {s M : ℝ} (hM : 0 < M)
    (hs : 3.4975 < s) (hs' : s ≤ 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
      Frost σ s M →
        psPairSeries σ ≤ ENNReal.ofReal (D * (σ univ).toReal) := by
  obtain ⟨C, hC, hpair⟩ := ps_pair_bound hM hs'
  let r := (2 : ℝ) ^ (3.4975 - s)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by
    unfold r
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show 3.4975 - s < 0 by linarith)).trans_eq (Real.rpow_zero _)
  have hsum : Summable (fun n : ℕ ↦ r ^ n) :=
    summable_geometric_of_lt_one hr.le hr'
  let S := ∑' n : ℕ, r ^ n
  have hS : 0 ≤ S := tsum_nonneg fun n ↦ by positivity
  refine ⟨C * (S + 1), by positivity, ?_⟩
  intro σ _ hσ
  let m := (σ univ).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hterm (n : ℕ) :
      ENNReal.ofReal (((2 : ℝ) ^ n) ^ (3.4975 : ℝ)) *
          psPair σ ((2 : ℝ)⁻¹ ^ n) ≤
        ENNReal.ofReal (C * m) * ENNReal.ofReal (r ^ n) := by
    refine le_trans (mul_le_mul' le_rfl
      (hpair σ hσ ((2 : ℝ)⁻¹ ^ n) (by positivity))) ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold m r
    rw [← ps_pair_scale s n]
    exact le_of_eq (by ring)
  unfold psPairSeries
  calc
    (∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ n) ^ (3.4975 : ℝ)) *
        psPair σ ((2 : ℝ)⁻¹ ^ n)) ≤
        ∑' n : ℕ, ENNReal.ofReal (C * m) * ENNReal.ofReal (r ^ n) :=
      ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (C * m) * ENNReal.ofReal S := by
      rw [ENNReal.tsum_mul_left]
      unfold S
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change C * m * S ≤ C * (S + 1) * m
      nlinarith [mul_nonneg hC.le hm]


private def csWeight (u : ℝ) : ℝ :=
  4 * Real.exp 2 * 255 ^ 2 * u ^ 4 / ((1 + u ^ 2) * (1 + 256 * u ^ 2) ^ 2)

private lemma cs_weight_nonneg (u : ℝ) : 0 ≤ csWeight u := by
  unfold csWeight; positivity

private lemma cs_weight_cont : Continuous csWeight := by
  unfold csWeight
  exact Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)

private lemma cs_weight_even (u : ℝ) : csWeight (-u) = csWeight u := by
  unfold csWeight; ring

private lemma cs_weight_le_inv_sq (u : ℝ) :
    csWeight u ≤ 4 * Real.exp 2 * 255 ^ 2 / (1 + u ^ 2) := by
  unfold csWeight
  have h1 : 0 < 1 + u ^ 2 := by positivity
  have h2 : u ^ 4 ≤ (1 + 256 * u ^ 2) ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  rw [div_le_div_iff₀ (by positivity) h1]
  have : 4 * Real.exp 2 * 255 ^ 2 * u ^ 4 * (1 + u ^ 2) ≤
      4 * Real.exp 2 * 255 ^ 2 * ((1 + u ^ 2) * (1 + 256 * u ^ 2) ^ 2) := by
    have hpos : 0 ≤ 4 * Real.exp 2 * 255 ^ 2 * (1 + u ^ 2) := by positivity
    nlinarith
  exact this

private lemma cs_weight_le_rpow {u : ℝ} (hu : 0 ≤ u) :
    csWeight u ≤ 4 * Real.exp 2 * 255 ^ 2 * u ^ (2.4975 : ℝ) := by
  unfold csWeight
  by_cases h1 : u ≤ 1
  · have hden : 1 ≤ (1 + u ^ 2) * (1 + 256 * u ^ 2) ^ 2 := by
      nlinarith [sq_nonneg u, sq_nonneg (1 + 256 * u ^ 2)]
    have hpow : u ^ (4 : ℕ) ≤ u ^ (2.4975 : ℝ) := by
      by_cases hu0 : u = 0
      · subst hu0; norm_num
      · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        have h := Real.rpow_le_rpow_of_exponent_ge hup h1 (by norm_num : (2.4975 : ℝ) ≤ 4)
        have he : u ^ (4 : ℝ) = u ^ (4 : ℕ) := by norm_cast
        rwa [he] at h
    calc
      4 * Real.exp 2 * 255 ^ 2 * u ^ 4 / ((1 + u ^ 2) * (1 + 256 * u ^ 2) ^ 2) ≤
          4 * Real.exp 2 * 255 ^ 2 * u ^ 4 / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = 4 * Real.exp 2 * 255 ^ 2 * u ^ 4 := div_one _
      _ ≤ 4 * Real.exp 2 * 255 ^ 2 * u ^ (2.4975 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  · have hu1 : 1 ≤ u := le_of_not_ge h1
    have hpow : 1 ≤ u ^ (2.4975 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have hle1 : u ^ 4 / ((1 + u ^ 2) * (1 + 256 * u ^ 2) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
    calc
      4 * Real.exp 2 * 255 ^ 2 * u ^ 4 / ((1 + u ^ 2) * (1 + 256 * u ^ 2) ^ 2) =
          4 * Real.exp 2 * 255 ^ 2 * (u ^ 4 / ((1 + u ^ 2) * (1 + 256 * u ^ 2) ^ 2)) := by
        ring
      _ ≤ 4 * Real.exp 2 * 255 ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ ≤ 4 * Real.exp 2 * 255 ^ 2 * u ^ (2.4975 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma cs_integrable_inv_one_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : ℝ ↦ (1 + (c * ξ) ^ 2)⁻¹) := by
  have h1 : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 := h1.comp_mul_left' hc.ne'
  simpa only [Function.comp_def] using h2

private lemma cs_cexp_half_line {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (∫ v in Set.Ioi (0 : ℝ), Complex.exp ((-(a : ℂ) - Complex.I * (ω : ℂ)) * (v : ℂ))) =
      1 / ((a : ℂ) + Complex.I * (ω : ℂ)) := by
  let c : ℂ := -(a : ℂ) - Complex.I * (ω : ℂ)
  have hc_re : c.re = -a := by simp [c]
  have hc_ne : c ≠ 0 := by
    intro h
    have : c.re = 0 := by rw [h]; simp
    linarith
  let F : ℝ → ℂ := fun v ↦ Complex.exp (c * (v : ℂ)) / c
  have hderiv : ∀ v ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (c * (v : ℂ))) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul c
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) (Complex.exp (c * (v : ℂ)) * c) v :=
      h1.cexp
    simpa [F, mul_div_cancel_right₀ _ hc_ne] using h2.div_const c
  have hint_real : IntegrableOn (fun v : ℝ ↦ Real.exp (-a * v)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint : IntegrableOn (fun v : ℝ ↦ Complex.exp (c * (v : ℂ))) (Set.Ioi 0) := by
    refine hint_real.mono' ?_ ?_
    · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    · filter_upwards with v
      rw [Complex.norm_exp]
      have hre : (c * (v : ℂ)).re = -a * v := by simp [c]
      rw [hre]
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun v : ℝ ↦ ‖F v‖) = fun v : ℝ ↦ Real.exp (-a * v) / ‖c‖ := by
      funext v
      unfold F
      rw [norm_div, Complex.norm_exp]
      have hre : (c * (v : ℂ)).re = -a * v := by simp [c]
      rw [hre]
    rw [hnorm]
    have h1 : Tendsto (fun v : ℝ ↦ -a * v) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have h2 : Tendsto (fun v : ℝ ↦ Real.exp (-a * v)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa [zero_div] using h2.div_const ‖c‖
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [h]
  simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub]
  rw [← div_neg, div_eq_div_iff (neg_ne_zero.mpr hc_ne) (by
    intro heq
    have : ((a : ℂ) + Complex.I * (ω : ℂ)).re = 0 := by rw [heq]; simp
    simp at this; linarith)]
  simp only [c]; ring

private lemma cs_split_real_integral {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ v : ℝ, f v) = (∫ v in Set.Ioi (0 : ℝ), f v) + ∫ v in Set.Ioi (0 : ℝ), f (-v) := by
  have h1 : (∫ v : ℝ, f v) = (∫ v in Set.Iic (0 : ℝ), f v) + ∫ v in Set.Ioi (0 : ℝ), f v := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have h2 : (∫ v in Set.Iic (0 : ℝ), f v) = ∫ v in Set.Iio (0 : ℝ), f v :=
    setIntegral_congr_set Iio_ae_eq_Iic.symm
  have h3 : (∫ v in Set.Iio (0 : ℝ), f v) = ∫ v in Set.Ioi (0 : ℝ), f (-v) := by
    have hneg : (fun v : ℝ ↦ -v) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext v; simp
    have hmp : MeasurePreserving (fun v : ℝ ↦ -v) volume volume := Measure.measurePreserving_neg volume
    have heq : (∫ v in Set.Iio (0 : ℝ), f v) =
        ∫ v in (fun v : ℝ ↦ -v) ⁻¹' Set.Iio (0 : ℝ), f (-v) := by
      rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Iio 0)]
    rw [heq, hneg]
  rw [h1, h2, h3, add_comm]

private lemma cs_exp_abs_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ ↦ Real.exp (-a * |v|)) := by
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := (Set.Iic_union_Ioi).symm
  rw [huniv]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun v : ℝ ↦ Real.exp (a * v)) (Set.Iic 0) :=
      integrableOn_exp_mul_Iic ha 0
    refine h1.congr_fun (fun v hv ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hv]; ring_nf
  · have h1 : IntegrableOn (fun v : ℝ ↦ Real.exp (-a * v)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine h1.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hv]

private lemma cs_pulse_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun v : ℝ ↦ psPulse r v 0) := by
  have heq : (fun v : ℝ ↦ psPulse r v 0) =
      fun v : ℝ ↦ (Real.exp 1 / r) * Real.exp (-(1 / r) * |v|) := by
    funext v
    unfold psPulse
    rw [sub_zero, sub_eq_add_neg, Real.exp_add]
    ring_nf
  rw [heq]
  exact (cs_exp_abs_integrable (by positivity : 0 < 1 / r)).const_mul _

private lemma cs_slope_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun v : ℝ ↦ psSlope r v 0) := by
  have hmeas : Measurable (fun v : ℝ ↦ psSlope r v 0) := by
    unfold psSlope
    exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const).mul
      ((measurable_const.sub ((measurable_id.sub measurable_const).abs.div_const r)).exp.div_const _)
  refine ((cs_exp_abs_integrable (by positivity : 0 < 1 / r)).const_mul
    (Real.exp 1 / r ^ 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with v
  unfold psSlope
  rw [Real.norm_eq_abs, abs_mul, sub_zero]
  have hs : |if (0 : ℝ) ≤ v then (1 : ℝ) else -1| = 1 := by split <;> norm_num
  rw [hs, one_mul, abs_of_nonneg (by positivity), sub_eq_add_neg, Real.exp_add]
  exact le_of_eq (by ring)

private lemma cs_fourier_pulse {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    𝓕 (fun v : ℝ ↦ (psPulse r v 0 : ℂ)) ξ =
      ((2 * Real.exp 1 / (1 + (2 * Real.pi * r * ξ) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have hint : Integrable (fun v : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • (psPulse r v 0 : ℂ)) := by
    refine ((cs_pulse_integrable hr).norm).mono' ?_ ?_
    · have hc : Continuous (fun v : ℝ ↦ psPulse r v 0) := by
        unfold psPulse; fun_prop
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).smul
        (Complex.continuous_ofReal.comp hc)).aestronglyMeasurable
    · filter_upwards with v
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  rw [cs_split_real_integral hint]
  let ω := 2 * Real.pi * ξ
  have hpos : (∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • (psPulse r v 0 : ℂ)) =
      ((Real.exp 1 / r : ℝ) : ℂ) * (1 / (((1 / r : ℝ) : ℂ) + Complex.I * (ω : ℂ))) := by
    rw [← cs_cexp_half_line (by positivity : 0 < 1 / r) ω, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    unfold psPulse
    rw [sub_zero, abs_of_pos hv, sub_eq_add_neg, Real.exp_add, smul_eq_mul,
      Real.inner_apply]
    push_cast
    have harg : (-2 * (Real.pi : ℂ) * ((v : ℂ) * (ξ : ℂ)) * Complex.I) + (-((v : ℂ) / (r : ℂ))) =
        (-(1 / (r : ℂ)) - Complex.I * (ω : ℂ)) * (v : ℂ) := by
      unfold ω; push_cast; ring
    calc
      Complex.exp (-2 * ↑Real.pi * (↑v * ↑ξ) * Complex.I) *
          (Complex.exp 1 * Complex.exp (-(↑v / ↑r)) / ↑r) =
          Complex.exp 1 / ↑r *
            (Complex.exp (-2 * ↑Real.pi * (↑v * ↑ξ) * Complex.I) * Complex.exp (-(↑v / ↑r))) := by
        ring
      _ = Complex.exp 1 / ↑r * Complex.exp ((-(1 / ↑r) - Complex.I * ↑ω) * ↑v) := by
        rw [← Complex.exp_add, harg]
  have hneg : (∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * inner ℝ (-v) ξ) * Complex.I) • (psPulse r (-v) 0 : ℂ)) =
      ((Real.exp 1 / r : ℝ) : ℂ) * (1 / (((1 / r : ℝ) : ℂ) + Complex.I * ((-ω : ℝ) : ℂ))) := by
    rw [← cs_cexp_half_line (by positivity : 0 < 1 / r) (-ω), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    unfold psPulse
    rw [sub_zero, abs_neg, abs_of_pos hv, sub_eq_add_neg, Real.exp_add, smul_eq_mul,
      Real.inner_apply]
    push_cast
    have harg : (-2 * (Real.pi : ℂ) * (-(v : ℂ) * (ξ : ℂ)) * Complex.I) + (-((v : ℂ) / (r : ℂ))) =
        (-(1 / (r : ℂ)) - Complex.I * -(ω : ℂ)) * (v : ℂ) := by
      unfold ω; push_cast; ring
    calc
      Complex.exp (-2 * ↑Real.pi * (-↑v * ↑ξ) * Complex.I) *
          (Complex.exp 1 * Complex.exp (-(↑v / ↑r)) / ↑r) =
          Complex.exp 1 / ↑r *
            (Complex.exp (-2 * ↑Real.pi * (-↑v * ↑ξ) * Complex.I) * Complex.exp (-(↑v / ↑r))) := by
        ring
      _ = Complex.exp 1 / ↑r * Complex.exp ((-(1 / ↑r) - Complex.I * -↑ω) * ↑v) := by
        rw [← Complex.exp_add, harg]
  rw [hpos, hneg]
  have hd1 : ((1 / r : ℝ) : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [show (0 : ℝ) < r⁻¹ by positivity]
  have hd2 : ((1 / r : ℝ) : ℂ) + Complex.I * ((-ω : ℝ) : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [show (0 : ℝ) < r⁻¹ by positivity]
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← mul_add, div_add_div _ _ hd1 hd2]
  have hnum : (1 : ℂ) * (((1 / r : ℝ) : ℂ) + Complex.I * ((-ω : ℝ) : ℂ)) +
      (((1 / r : ℝ) : ℂ) + Complex.I * (ω : ℂ)) * 1 = 2 / (r : ℂ) := by
    push_cast; ring
  have hden : (((1 / r : ℝ) : ℂ) + Complex.I * (ω : ℂ)) *
      (((1 / r : ℝ) : ℂ) + Complex.I * ((-ω : ℝ) : ℂ)) =
      (1 + ((2 * Real.pi * r * ξ : ℝ) : ℂ) ^ 2) / (r : ℂ) ^ 2 := by
    dsimp only [ω]; push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hrc]
    linear_combination -((r : ℂ) ^ 2 * (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2) * hI
  rw [hnum, hden]
  have hd3 : (1 + ((2 * Real.pi * r * ξ : ℝ) : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + (2 * Real.pi * r * ξ) ^ 2 by positivity).ne'
  push_cast
  field_simp [hrc, hd3]

private lemma cs_fourier_slope {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    𝓕 (fun v : ℝ ↦ (psSlope r v 0 : ℂ)) ξ =
      ((-2 * Real.exp 1 * (2 * Real.pi * ξ) / (1 + (2 * Real.pi * r * ξ) ^ 2) : ℝ) : ℂ) *
        Complex.I := by
  rw [Real.fourier_eq']
  have hint : Integrable (fun v : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • (psSlope r v 0 : ℂ)) := by
    refine ((cs_slope_integrable hr).norm).mono' ?_ ?_
    · have hm : Measurable (fun v : ℝ ↦ psSlope r v 0) := by
        unfold psSlope
        exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
          measurable_const measurable_const).mul
          ((measurable_const.sub ((measurable_id.sub measurable_const).abs.div_const r)).exp.div_const _)
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).measurable.smul
        (Complex.continuous_ofReal.measurable.comp hm)).aestronglyMeasurable
    · filter_upwards with v
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  rw [cs_split_real_integral hint]
  let ω := 2 * Real.pi * ξ
  have hpos : (∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • (psSlope r v 0 : ℂ)) =
      ((Real.exp 1 / r ^ 2 : ℝ) : ℂ) * (1 / (((1 / r : ℝ) : ℂ) + Complex.I * (ω : ℂ))) := by
    rw [← cs_cexp_half_line (by positivity : 0 < 1 / r) ω, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv' : (0 : ℝ) ≤ v := hv.le
    unfold psSlope
    rw [if_pos hv', one_mul, sub_zero, abs_of_pos hv, sub_eq_add_neg, Real.exp_add,
      smul_eq_mul, Real.inner_apply]
    push_cast
    have harg : (-2 * (Real.pi : ℂ) * ((v : ℂ) * (ξ : ℂ)) * Complex.I) + (-((v : ℂ) / (r : ℂ))) =
        (-(1 / (r : ℂ)) - Complex.I * (ω : ℂ)) * (v : ℂ) := by
      unfold ω; push_cast; ring
    calc
      Complex.exp (-2 * ↑Real.pi * (↑v * ↑ξ) * Complex.I) *
          (Complex.exp 1 * Complex.exp (-(↑v / ↑r)) / ↑r ^ 2) =
          Complex.exp 1 / ↑r ^ 2 *
            (Complex.exp (-2 * ↑Real.pi * (↑v * ↑ξ) * Complex.I) * Complex.exp (-(↑v / ↑r))) := by
        ring
      _ = Complex.exp 1 / ↑r ^ 2 * Complex.exp ((-(1 / ↑r) - Complex.I * ↑ω) * ↑v) := by
        rw [← Complex.exp_add, harg]
  have hneg : (∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (↑(-2 * Real.pi * inner ℝ (-v) ξ) * Complex.I) • (psSlope r (-v) 0 : ℂ)) =
      -((Real.exp 1 / r ^ 2 : ℝ) : ℂ) * (1 / (((1 / r : ℝ) : ℂ) + Complex.I * ((-ω : ℝ) : ℂ))) := by
    rw [← cs_cexp_half_line (by positivity : 0 < 1 / r) (-ω), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : (0 : ℝ) < v := hv
    have hv' : ¬ ((0 : ℝ) ≤ -v) := by linarith
    unfold psSlope
    rw [if_neg hv', sub_zero, abs_neg, abs_of_pos hv, sub_eq_add_neg, Real.exp_add,
      smul_eq_mul, Real.inner_apply]
    push_cast
    have harg : (-2 * (Real.pi : ℂ) * (-(v : ℂ) * (ξ : ℂ)) * Complex.I) + (-((v : ℂ) / (r : ℂ))) =
        (-(1 / (r : ℂ)) - Complex.I * -(ω : ℂ)) * (v : ℂ) := by
      unfold ω; push_cast; ring
    calc
      Complex.exp (-2 * ↑Real.pi * (-↑v * ↑ξ) * Complex.I) *
          (-1 * (Complex.exp 1 * Complex.exp (-(↑v / ↑r)) / ↑r ^ 2)) =
          -(Complex.exp 1 / ↑r ^ 2) *
            (Complex.exp (-2 * ↑Real.pi * (-↑v * ↑ξ) * Complex.I) * Complex.exp (-(↑v / ↑r))) := by
        ring
      _ = -(Complex.exp 1 / ↑r ^ 2) * Complex.exp ((-(1 / ↑r) - Complex.I * -↑ω) * ↑v) := by
        rw [← Complex.exp_add, harg]
  rw [hpos, hneg]
  have hd1 : ((1 / r : ℝ) : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [show (0 : ℝ) < r⁻¹ by positivity]
  have hd2 : ((1 / r : ℝ) : ℂ) + Complex.I * ((-ω : ℝ) : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [show (0 : ℝ) < r⁻¹ by positivity]
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, div_sub_div _ _ hd1 hd2]
  have hnum : (1 : ℂ) * (((1 / r : ℝ) : ℂ) + Complex.I * ((-ω : ℝ) : ℂ)) -
      (((1 / r : ℝ) : ℂ) + Complex.I * (ω : ℂ)) * 1 = -2 * Complex.I * (ω : ℂ) := by
    push_cast; ring
  have hden : (((1 / r : ℝ) : ℂ) + Complex.I * (ω : ℂ)) *
      (((1 / r : ℝ) : ℂ) + Complex.I * ((-ω : ℝ) : ℂ)) =
      (1 + ((2 * Real.pi * r * ξ : ℝ) : ℂ) ^ 2) / (r : ℂ) ^ 2 := by
    dsimp only [ω]; push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hrc]
    linear_combination -((r : ℂ) ^ 2 * (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2) * hI
  rw [hnum, hden]
  have hd3 : (1 + ((2 * Real.pi * r * ξ : ℝ) : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + (2 * Real.pi * r * ξ) ^ 2 by positivity).ne'
  dsimp only [ω]
  push_cast
  field_simp [hrc, hd3]

private def csK (t v : ℝ) : ℝ := psPulse t v 0 - psPulse (16 * t) v 0

private def csD (t v : ℝ) : ℝ := t * (psSlope t v 0 - psSlope (16 * t) v 0)

private lemma cs_fourier_K_D_sq {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    ‖𝓕 (fun v : ℝ ↦ (csK t v : ℂ)) ξ‖ ^ 2 + ‖𝓕 (fun v : ℝ ↦ (csD t v : ℂ)) ξ‖ ^ 2 =
      csWeight (2 * Real.pi * t * ξ) := by
  have ht16 : 0 < 16 * t := by positivity
  have hint_exp (f : ℝ → ℝ) (hf : Integrable f) :
      Integrable (fun v : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • (f v : ℂ)) := by
    refine hf.norm.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.smul
        hf.ofReal.aestronglyMeasurable)
    · filter_upwards with v
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hK : 𝓕 (fun v : ℝ ↦ (csK t v : ℂ)) ξ =
      𝓕 (fun v : ℝ ↦ (psPulse t v 0 : ℂ)) ξ - 𝓕 (fun v : ℝ ↦ (psPulse (16 * t) v 0 : ℂ)) ξ := by
    simp only [csK, Complex.ofReal_sub, Real.fourier_eq']
    simp_rw [smul_sub]
    exact integral_sub (hint_exp _ (cs_pulse_integrable ht)) (hint_exp _ (cs_pulse_integrable ht16))
  have hD : 𝓕 (fun v : ℝ ↦ (csD t v : ℂ)) ξ =
      (t : ℂ) * (𝓕 (fun v : ℝ ↦ (psSlope t v 0 : ℂ)) ξ -
        𝓕 (fun v : ℝ ↦ (psSlope (16 * t) v 0 : ℂ)) ξ) := by
    have heq : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • (csD t v : ℂ)) =
        fun v : ℝ ↦ (t : ℂ) *
          (Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • (psSlope t v 0 : ℂ) -
           Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • (psSlope (16 * t) v 0 : ℂ)) := by
      funext v
      simp only [csD, Complex.ofReal_mul, Complex.ofReal_sub, smul_eq_mul]
      ring
    simp only [Real.fourier_eq']
    rw [heq, integral_const_mul,
      integral_sub (hint_exp _ (cs_slope_integrable ht)) (hint_exp _ (cs_slope_integrable ht16))]
  rw [hK, hD, cs_fourier_pulse ht, cs_fourier_pulse ht16, cs_fourier_slope ht, cs_fourier_slope ht16]
  let u := 2 * Real.pi * t * ξ
  have hu16 : 2 * Real.pi * (16 * t) * ξ = 16 * u := by unfold u; ring
  have hKval : ((2 * Real.exp 1 / (1 + (2 * Real.pi * t * ξ) ^ 2) : ℝ) : ℂ) -
      ((2 * Real.exp 1 / (1 + (2 * Real.pi * (16 * t) * ξ) ^ 2) : ℝ) : ℂ) =
      ((2 * Real.exp 1 * 255 * u ^ 2 / ((1 + u ^ 2) * (1 + 256 * u ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub]
    congr 1
    rw [hu16]
    have h1 : 1 + u ^ 2 ≠ 0 := by positivity
    have h2 : 1 + (16 * u) ^ 2 ≠ 0 := by positivity
    have h3 : 1 + 256 * u ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    ring
  have hDval : (t : ℂ) * (((-2 * Real.exp 1 * (2 * Real.pi * ξ) /
        (1 + (2 * Real.pi * t * ξ) ^ 2) : ℝ) : ℂ) * Complex.I -
      ((-2 * Real.exp 1 * (2 * Real.pi * ξ) /
        (1 + (2 * Real.pi * (16 * t) * ξ) ^ 2) : ℝ) : ℂ) * Complex.I) =
      ((-2 * Real.exp 1 * 255 * u ^ 3 / ((1 + u ^ 2) * (1 + 256 * u ^ 2)) : ℝ) : ℂ) *
        Complex.I := by
    rw [← sub_mul, ← mul_assoc, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 2
    rw [hu16]
    have h1 : 1 + u ^ 2 ≠ 0 := by positivity
    have h2 : 1 + (16 * u) ^ 2 ≠ 0 := by positivity
    have h3 : 1 + 256 * u ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    unfold u; ring
  rw [hKval, hDval, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  unfold csWeight
  have h1 : 1 + u ^ 2 ≠ 0 := by positivity
  have h2 : 1 + 256 * u ^ 2 ≠ 0 := by positivity
  have hexp : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  field_simp [h1, h2]
  rw [← hexp]
  ring

set_option maxHeartbeats 1200000 in
private lemma cs_autocorr_fourier {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_int : Integrable g) (hg_bd : ∀ v, |g v| ≤ M)
    (hg_cont : ContinuousOn g ({0}ᶜ))
    (hF_int : Integrable (fun ξ : ℝ ↦ ‖𝓕 (fun v : ℝ ↦ (g v : ℂ)) ξ‖ ^ 2)) :
    ∀ d : ℝ,
      (∫ v : ℝ, g (v + d) * g v) =
        ∫ ξ : ℝ, ‖𝓕 (fun v : ℝ ↦ (g v : ℂ)) ξ‖ ^ 2 * Real.cos (2 * Real.pi * d * ξ) := by
  let gc : ℝ → ℂ := fun v ↦ (g v : ℂ)
  let h : ℝ → ℂ := fun d ↦ ∫ v : ℝ, gc (v + d) * gc v
  have hgc_int : Integrable gc := hg_int.ofReal
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ gc (p.2 + p.1) * gc p.2) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.2 + p.1, p.2))
        (volume.prod volume) (volume.prod volume) := by
      have hswap : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.2, p.1))
          (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
      have hsh : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2))
          (volume.prod volume) (volume.prod volume) :=
        MeasurePreserving.skew_product (MeasurePreserving.id _)
          (measurable_fst.add measurable_snd)
          (ae_of_all _ fun y ↦ (measurePreserving_add_left volume y).map_eq)
      simpa [Function.comp_def] using hswap.comp (hsh.comp hswap)
    have hfg : Integrable (fun p : ℝ × ℝ ↦ gc p.1 * gc p.2) (volume.prod volume) :=
      hgc_int.mul_prod hgc_int
    exact hmp.integrable_comp_emb (MeasurableEquiv.mk
      { toFun := fun p : ℝ × ℝ ↦ (p.2 + p.1, p.2)
        invFun := fun p : ℝ × ℝ ↦ (p.1 - p.2, p.2)
        left_inv := fun ⟨d, v⟩ ↦ by simp
        right_inv := fun ⟨w, v⟩ ↦ by simp }
      ((measurable_snd.add measurable_fst).prodMk measurable_snd)
      ((measurable_fst.sub measurable_snd).prodMk measurable_snd)).measurableEmbedding |>.mpr hfg
  have hh_int : Integrable h := hprod_int.integral_prod_left
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro d₀
    refine continuousAt_of_dominated (bound := fun v ↦ M * |g v|) ?_ ?_
      (hg_int.norm.const_mul M) ?_
    · filter_upwards with d
      have h1 : AEStronglyMeasurable (fun v : ℝ ↦ gc (v + d)) volume :=
        hgc_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume d).quasiMeasurePreserving
      exact h1.mul hgc_int.aestronglyMeasurable
    · filter_upwards with d
      filter_upwards with v
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hg_bd _) (abs_nonneg _)
    · have hae : ∀ᵐ v : ℝ ∂volume, v ≠ -d₀ := ae_iff.mpr (by simp)
      filter_upwards [hae] with v hv
      have hne : v + d₀ ≠ 0 := by intro heq; apply hv; linarith
      have hc1 : ContinuousAt g (v + d₀) :=
        hg_cont.continuousAt (isOpen_ne.mem_nhds hne)
      have hc2 : ContinuousAt (fun d ↦ gc (v + d)) d₀ :=
        Complex.continuous_ofReal.continuousAt.comp
          (hc1.comp (continuousAt_const.add continuousAt_id))
      exact hc2.mul continuousAt_const
  have hh_fourier : ∀ ξ : ℝ, 𝓕 h ξ = ((‖𝓕 gc ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [Real.fourier_eq']
    have hswap : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (↑(-2 * Real.pi * inner ℝ p.1 ξ) * Complex.I) * (gc (p.2 + p.1) * gc p.2)) := by
      refine hprod_int.norm.mono' ?_ ?_
      · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.mul
          hprod_int.aestronglyMeasurable)
      · filter_upwards with p
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc
      (∫ d : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ d ξ) * Complex.I) • h d) =
          ∫ d : ℝ, ∫ v : ℝ,
            Complex.exp (↑(-2 * Real.pi * inner ℝ d ξ) * Complex.I) *
              (gc (v + d) * gc v) := by
        refine integral_congr_ae (ae_of_all _ fun d ↦ ?_)
        simp only [smul_eq_mul, h, integral_const_mul]
      _ = ∫ v : ℝ, ∫ d : ℝ,
            Complex.exp (↑(-2 * Real.pi * inner ℝ d ξ) * Complex.I) *
              (gc (v + d) * gc v) := integral_integral_swap hswap
      _ = ∫ v : ℝ, (Complex.exp (↑(2 * Real.pi * (v * ξ)) * Complex.I) * gc v) * 𝓕 gc ξ := by
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        dsimp only
        have hshift := integral_add_left_eq_self (μ := volume)
          (fun w : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ (w - v) ξ) * Complex.I) * (gc w * gc v))
          v
        have heq : (fun d : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ d ξ) * Complex.I) *
            (gc (v + d) * gc v)) =
            fun d : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ ((v + d) - v) ξ) * Complex.I) *
              (gc (v + d) * gc v) := by
          funext d; simp
        rw [heq, hshift]
        have hfac : (fun w : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ (w - v) ξ) * Complex.I) *
            (gc w * gc v)) =
            fun w : ℝ ↦ (Complex.exp (↑(2 * Real.pi * (v * ξ)) * Complex.I) * gc v) *
              (Complex.exp (↑(-2 * Real.pi * inner ℝ w ξ) * Complex.I) * gc w) := by
          funext w
          have hexp : Complex.exp (↑(-2 * Real.pi * inner ℝ (w - v) ξ) * Complex.I) =
              Complex.exp (↑(2 * Real.pi * (v * ξ)) * Complex.I) *
                Complex.exp (↑(-2 * Real.pi * inner ℝ w ξ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            simp only [Real.inner_apply]
            push_cast; ring
          rw [hexp]; ring
        rw [hfac, integral_const_mul, Real.fourier_eq']
        simp only [smul_eq_mul]
      _ = (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * (v * ξ)) * Complex.I) * gc v) * 𝓕 gc ξ :=
        integral_mul_const _ _
      _ = starRingEnd ℂ (𝓕 gc ξ) * 𝓕 gc ξ := by
        congr 1
        rw [Real.fourier_eq', ← integral_conj]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        dsimp only
        simp only [smul_eq_mul, map_mul, gc, Complex.conj_ofReal, Real.inner_apply]
        rw [← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_neg, map_ofNat]
        congr 2; push_cast; ring
      _ = ((‖𝓕 gc ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hh_fint : Integrable (𝓕 h) := by
    have heq : 𝓕 h = fun ξ ↦ ((‖𝓕 gc ξ‖ ^ 2 : ℝ) : ℂ) := funext hh_fourier
    rw [heq]
    exact hF_int.ofReal
  have hinv := hh_cont.fourierInv_fourier_eq hh_int hh_fint
  intro d
  have hd := congrFun hinv d
  have hd_re := congrArg Complex.re hd
  have hlhs : (h d).re = ∫ v : ℝ, g (v + d) * g v := by
    unfold h gc
    have hi : Integrable (fun v : ℝ ↦ (g (v + d) : ℂ) * (g v : ℂ)) := by
      refine (hg_int.norm.const_mul M).mono' ?_ ?_
      · exact ((hgc_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume d).quasiMeasurePreserving).mul
          hgc_int.aestronglyMeasurable)
      · filter_upwards with v
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bd _) (abs_nonneg _)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hi]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp [Complex.reCLM_apply]
  have hrhs : (𝓕⁻ (𝓕 h) d).re =
      ∫ ξ : ℝ, ‖𝓕 gc ξ‖ ^ 2 * Real.cos (2 * Real.pi * d * ξ) := by
    have hf : 𝓕⁻ (𝓕 h) d =
        ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ d) * Complex.I) *
          ((‖𝓕 gc ξ‖ ^ 2 : ℝ) : ℂ) := by
      change VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) (𝓕 h) d = _
      simp_rw [VectorFourier.fourierIntegral, Circle.smul_def, Real.fourierChar_apply,
        LinearMap.neg_apply, neg_neg, hh_fourier, smul_eq_mul]
      rfl
    rw [hf, ← Complex.reCLM_apply]
    have hint_inv : Integrable (fun ξ : ℝ ↦
        Complex.exp (↑(2 * Real.pi * inner ℝ ξ d) * Complex.I) * ((‖𝓕 gc ξ‖ ^ 2 : ℝ) : ℂ)) := by
      refine hF_int.mono' ?_ ?_
      · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable.mul
          hF_int.ofReal.aestronglyMeasurable)
      · filter_upwards with ξ
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_inv]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.inner_apply]
    ring
  rw [← hlhs, ← hd_re, hrhs]

private def csChar (σ : Measure (Z 4 2)) (z : ℝ × E 4) (ξ : ℝ) : ℂ :=
  ∫ x, Complex.exp (↑(2 * Real.pi * ξ * psProj z x) * Complex.I) ∂σ

private lemma cs_char_meas (σ : Measure (Z 4 2)) [IsFiniteMeasure σ] (z : ℝ × E 4) :
    Measurable (csChar σ z) := by
  have hc : Continuous (fun p : ℝ × Z 4 2 ↦
      Complex.exp (↑(2 * Real.pi * p.1 * psProj z p.2) * Complex.I)) := by
    have h1 : Continuous (fun p : ℝ × Z 4 2 ↦ 2 * Real.pi * p.1 * psProj z p.2) :=
      (continuous_const.mul continuous_fst).mul ((ps_proj_cont z).comp continuous_snd)
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  first
  | exact hc.stronglyMeasurable.integral_prod_right.measurable
  | exact hc.stronglyMeasurable.integral_prod_right'.measurable

private lemma cs_char_norm_le (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) (ξ : ℝ) :
    ‖csChar σ z ξ‖ ≤ (σ univ).toReal := by
  unfold csChar
  calc
    ‖∫ x, Complex.exp (↑(2 * Real.pi * ξ * psProj z x) * Complex.I) ∂σ‖ ≤
        ∫ x, ‖Complex.exp (↑(2 * Real.pi * ξ * psProj z x) * Complex.I)‖ ∂σ :=
      norm_integral_le_integral_norm _
    _ = ∫ _x, (1 : ℝ) ∂σ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ Complex.norm_exp_ofReal_mul_I _)
    _ = (σ univ).toReal := by simp [Measure.real]

private lemma cs_char_norm_neg (σ : Measure (Z 4 2)) (z : ℝ × E 4) (ξ : ℝ) :
    ‖csChar σ z (-ξ)‖ = ‖csChar σ z ξ‖ := by
  have hconj : csChar σ z (-ξ) = starRingEnd ℂ (csChar σ z ξ) := by
    unfold csChar
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  rw [hconj, RCLike.norm_conj]

private lemma cs_char_norm_sq_eq (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) (ξ : ℝ) :
    ‖csChar σ z ξ‖ ^ 2 =
      ∫ x, ∫ y, Real.cos (2 * Real.pi * (psProj z x - psProj z y) * ξ) ∂σ ∂σ := by
  have hint (a : ℝ) : Integrable (fun x : Z 4 2 ↦
      Complex.exp (↑(a * psProj z x) * Complex.I)) σ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (ps_proj_cont z))).mul continuous_const)).aestronglyMeasurable
    · filter_upwards with x
      rw [Complex.norm_exp_ofReal_mul_I]
  have hprod : ((‖csChar σ z ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ x, ∫ y, Complex.exp (↑(2 * Real.pi * (psProj z x - psProj z y) * ξ) * Complex.I) ∂σ ∂σ := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold csChar
    rw [← integral_conj]
    have h1 : (∫ x, Complex.exp (↑(2 * Real.pi * ξ * psProj z x) * Complex.I) ∂σ) *
        (∫ y, (starRingEnd ℂ) (Complex.exp (↑(2 * Real.pi * ξ * psProj z y) * Complex.I)) ∂σ) =
        ∫ x, Complex.exp (↑(2 * Real.pi * ξ * psProj z x) * Complex.I) *
          (∫ y, (starRingEnd ℂ) (Complex.exp (↑(2 * Real.pi * ξ * psProj z y) * Complex.I)) ∂σ) ∂σ :=
      (integral_mul_const _ _).symm
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  have hre := congrArg Complex.re hprod
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hint_xy : Integrable (fun p : Z 4 2 × Z 4 2 ↦
      Complex.exp (↑(2 * Real.pi * (psProj z p.1 - psProj z p.2) * ξ) * Complex.I)) (σ.prod σ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const.mul (((ps_proj_cont z).comp continuous_fst).sub
          ((ps_proj_cont z).comp continuous_snd))).mul continuous_const)).mul continuous_const)).aestronglyMeasurable
    · filter_upwards with p; rw [Complex.norm_exp_ofReal_mul_I]
  rw [← integral_prod _ hint_xy, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_xy]
  have hre_int : Integrable (fun p : Z 4 2 × Z 4 2 ↦
      Real.cos (2 * Real.pi * (psProj z p.1 - psProj z p.2) * ξ)) (σ.prod σ) := by
    simpa only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re] using
      Complex.reCLM.integrable_comp hint_xy
  simp_rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
  exact integral_prod _ hre_int

set_option maxHeartbeats 1200000 in
private lemma cs_plancherel_kernel (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_meas : Measurable g)
    (hg_int : Integrable g) (hg_bd : ∀ v, |g v| ≤ M)
    (hg_cont : ContinuousOn g ({0}ᶜ))
    (hF_int : Integrable (fun ξ : ℝ ↦ ‖𝓕 (fun v : ℝ ↦ (g v : ℂ)) ξ‖ ^ 2)) :
    (∫ u : ℝ, (∫ y, g (psProj z y - u) ∂σ) ^ 2) =
      ∫ ξ : ℝ, ‖𝓕 (fun v : ℝ ↦ (g v : ℂ)) ξ‖ ^ 2 * ‖csChar σ z ξ‖ ^ 2 := by
  have htrip : Integrable (fun p : ℝ × (Z 4 2 × Z 4 2) ↦
      g (psProj z p.2.1 - p.1) * g (psProj z p.2.2 - p.1))
      (volume.prod (σ.prod σ)) := by
    rw [integrable_prod_iff']
    · constructor
      · filter_upwards with p
        have h1 : Integrable (fun u : ℝ ↦ g (psProj z p.1 - u)) :=
          hg_int.comp_sub_left (psProj z p.1)
        refine (h1.norm.const_mul M).mono' ?_ ?_
        · exact ((hg_meas.comp (measurable_const.sub measurable_id)).mul
            (hg_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        · filter_upwards with u
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hg_bd _) (abs_nonneg _)
      · refine (integrable_const (M * ∫ v : ℝ, |g v|)).mono' ?_ ?_
        · have hm : Measurable (fun p : ℝ × (Z 4 2 × Z 4 2) ↦
              ‖g (psProj z p.2.1 - p.1) * g (psProj z p.2.2 - p.1)‖) :=
            ((hg_meas.comp (((ps_proj_cont z).measurable.comp
                (measurable_fst.comp measurable_snd)).sub measurable_fst)).mul
              (hg_meas.comp (((ps_proj_cont z).measurable.comp
                (measurable_snd.comp measurable_snd)).sub measurable_fst))).norm
          exact hm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
        · filter_upwards with p
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          calc
            (∫ u : ℝ, ‖g (psProj z p.1 - u) * g (psProj z p.2 - u)‖) ≤
                ∫ u : ℝ, M * |g (psProj z p.1 - u)| := by
              refine integral_mono ?_ ((hg_int.comp_sub_left (psProj z p.1)).abs.const_mul M) fun u ↦ ?_
              · exact (((hg_int.comp_sub_left (psProj z p.1)).norm.const_mul M).mono'
                  (((hg_meas.comp (measurable_const.sub measurable_id)).mul
                    (hg_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
                  (ae_of_all _ fun v ↦ by
                    simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
                    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
                    exact mul_le_mul_of_nonneg_right (hg_bd _) (abs_nonneg _))).norm
              · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
                exact mul_le_mul_of_nonneg_right (hg_bd _) (abs_nonneg _)
            _ = M * ∫ u : ℝ, |g (psProj z p.1 - u)| := integral_const_mul _ _
            _ = M * ∫ v : ℝ, |g v| := by
              rw [integral_sub_left_eq_self (fun v ↦ |g v|) volume (psProj z p.1)]
    · exact ((hg_meas.comp (((ps_proj_cont z).measurable.comp
          (measurable_fst.comp measurable_snd)).sub measurable_fst)).mul
        (hg_meas.comp (((ps_proj_cont z).measurable.comp
          (measurable_snd.comp measurable_snd)).sub measurable_fst))).aestronglyMeasurable
  have hlhs_eq : (∫ u : ℝ, (∫ y, g (psProj z y - u) ∂σ) ^ 2) =
      ∫ p : Z 4 2 × Z 4 2, (∫ u : ℝ, g (psProj z p.1 - u) * g (psProj z p.2 - u)) ∂(σ.prod σ) := by
    have hsq (u : ℝ) : (∫ y, g (psProj z y - u) ∂σ) ^ 2 =
        ∫ p : Z 4 2 × Z 4 2, g (psProj z p.1 - u) * g (psProj z p.2 - u) ∂(σ.prod σ) := by
      rw [pow_two, ← integral_prod_mul (μ := σ) (ν := σ)
        (fun y ↦ g (psProj z y - u)) (fun y ↦ g (psProj z y - u))]
    simp_rw [hsq]
    exact integral_integral_swap (f := fun u (p : Z 4 2 × Z 4 2) ↦
      g (psProj z p.1 - u) * g (psProj z p.2 - u)) htrip
  rw [hlhs_eq]
  have hinner (p : Z 4 2 × Z 4 2) :
      (∫ u : ℝ, g (psProj z p.1 - u) * g (psProj z p.2 - u)) =
        ∫ ξ : ℝ, ‖𝓕 (fun v : ℝ ↦ (g v : ℂ)) ξ‖ ^ 2 *
          Real.cos (2 * Real.pi * (psProj z p.1 - psProj z p.2) * ξ) := by
    have hsub : (∫ u : ℝ, g (psProj z p.1 - u) * g (psProj z p.2 - u)) =
        ∫ v : ℝ, g (v + (psProj z p.1 - psProj z p.2)) * g v := by
      have := integral_sub_left_eq_self
        (fun v : ℝ ↦ g (v + (psProj z p.1 - psProj z p.2)) * g v) volume (psProj z p.2)
      rw [← this]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      congr 2; ring
    rw [hsub]
    exact cs_autocorr_fourier hM hg_int hg_bd hg_cont hF_int _
  simp_rw [hinner]
  have htrip2 : Integrable (fun q : (Z 4 2 × Z 4 2) × ℝ ↦
      ‖𝓕 (fun v : ℝ ↦ (g v : ℂ)) q.2‖ ^ 2 *
        Real.cos (2 * Real.pi * (psProj z q.1.1 - psProj z q.1.2) * q.2))
      ((σ.prod σ).prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hF_int).mono' ?_ ?_
    · exact ((hF_int.aestronglyMeasurable.comp_snd).mul
        (Real.continuous_cos.comp
          ((continuous_const.mul (((ps_proj_cont z).comp (continuous_fst.comp continuous_fst)).sub
            ((ps_proj_cont z).comp (continuous_snd.comp continuous_fst)))).mul continuous_snd)).aestronglyMeasurable)
    · filter_upwards with q
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  rw [integral_integral_swap htrip2]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [integral_const_mul, cs_char_norm_sq_eq σ z ξ]
  congr 1
  have hcos_int : Integrable (fun p : Z 4 2 × Z 4 2 ↦
      Real.cos (2 * Real.pi * (psProj z p.1 - psProj z p.2) * ξ)) (σ.prod σ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Real.continuous_cos.comp ((continuous_const.mul
        (((ps_proj_cont z).comp continuous_fst).sub ((ps_proj_cont z).comp continuous_snd))).mul
        continuous_const)).aestronglyMeasurable
    · filter_upwards with p; rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  exact integral_prod _ hcos_int

private lemma cs_trace_fourier (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (z : ℝ × E 4) {t : ℝ} (ht : 0 < t) :
    (∫⁻ u : ℝ, psTraceEnergy σ z t u) =
      ∫⁻ ξ : ℝ, ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2) := by
  have ht16 : 0 < 16 * t := by positivity
  have hK_int : Integrable (csK t) := (cs_pulse_integrable ht).sub (cs_pulse_integrable ht16)
  have hD_int : Integrable (csD t) :=
    ((cs_slope_integrable ht).sub (cs_slope_integrable ht16)).const_mul t
  have hK_bd : ∀ v, |csK t v| ≤ Real.exp 1 / t + Real.exp 1 / (16 * t) := by
    intro v
    have hb (r : ℝ) (hr : 0 < r) : |psPulse r v 0| ≤ Real.exp 1 / r := by
      unfold psPulse
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (abs_nonneg _) hr.le))) hr.le
    exact (abs_sub _ _).trans (add_le_add (hb t ht) (hb (16 * t) ht16))
  have hD_bd : ∀ v, |csD t v| ≤ t * (Real.exp 1 / t ^ 2 + Real.exp 1 / (16 * t) ^ 2) := by
    intro v
    unfold csD
    rw [abs_mul, abs_of_pos ht]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact (abs_sub _ _).trans (add_le_add (ps_slope_bound ht v 0) (ps_slope_bound ht16 v 0))
  have hK_cont : ContinuousOn (csK t) ({0}ᶜ) := by
    unfold csK psPulse
    exact Continuous.continuousOn (by fun_prop)
  have hD_cont : ContinuousOn (csD t) ({0}ᶜ) := by
    intro v hv
    have hv' : v ≠ 0 := hv
    have hcont_slope (r : ℝ) : ContinuousAt (fun x : ℝ ↦ psSlope r x 0) v := by
      unfold psSlope
      have hite : ContinuousAt (fun x : ℝ ↦ if (0 : ℝ) ≤ x then (1 : ℝ) else -1) v := by
        rcases lt_or_gt_of_ne hv' with hlt | hgt
        · exact continuousAt_const.congr
            (Filter.eventually_of_mem (isOpen_gt' (0 : ℝ) |>.mem_nhds hlt) fun x hx ↦
              (if_neg (not_le.mpr hx)).symm)
        · exact continuousAt_const.congr
            (Filter.eventually_of_mem (isOpen_lt' (0 : ℝ) |>.mem_nhds hgt) fun x hx ↦
              (if_pos hx.le).symm)
      exact hite.mul (by fun_prop)
    exact (continuousAt_const.mul ((hcont_slope t).sub (hcont_slope (16 * t)))).continuousWithinAt
  have hK_meas : Measurable (csK t) := by
    have hc : Continuous (csK t) := by unfold csK psPulse; fun_prop
    exact hc.measurable
  have hD_meas : Measurable (csD t) := by
    unfold csD psSlope
    exact measurable_const.mul
      (((Measurable.ite (measurableSet_le measurable_const measurable_id)
          measurable_const measurable_const).mul
        ((measurable_const.sub ((measurable_id.sub measurable_const).abs.div_const t)).exp.div_const _)).sub
      ((Measurable.ite (measurableSet_le measurable_const measurable_id)
          measurable_const measurable_const).mul
        ((measurable_const.sub ((measurable_id.sub measurable_const).abs.div_const (16 * t))).exp.div_const _)))
  have hW_int : Integrable (fun ξ : ℝ ↦ csWeight (2 * Real.pi * t * ξ)) := by
    have hdom : Integrable (fun ξ : ℝ ↦ 4 * Real.exp 2 * 255 ^ 2 * (1 + (2 * Real.pi * t * ξ) ^ 2)⁻¹) :=
      (cs_integrable_inv_one_add_sq (by positivity : 0 < 2 * Real.pi * t)).const_mul _
    refine hdom.mono' ?_ ?_
    · exact (cs_weight_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (cs_weight_nonneg _), ← div_eq_mul_inv]
      exact cs_weight_le_inv_sq _
  have hFK_int : Integrable (fun ξ : ℝ ↦ ‖𝓕 (fun v : ℝ ↦ (csK t v : ℂ)) ξ‖ ^ 2) := by
    refine hW_int.mono' ?_ ?_
    · have hcont : Continuous (fun ξ : ℝ ↦ 𝓕 (fun v : ℝ ↦ (csK t v : ℂ)) ξ) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hK_int.ofReal
      exact (hcont.norm.pow 2).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← cs_fourier_K_D_sq ht ξ]
      linarith [sq_nonneg ‖𝓕 (fun v : ℝ ↦ (csD t v : ℂ)) ξ‖]
  have hFD_int : Integrable (fun ξ : ℝ ↦ ‖𝓕 (fun v : ℝ ↦ (csD t v : ℂ)) ξ‖ ^ 2) := by
    refine hW_int.mono' ?_ ?_
    · have hcont : Continuous (fun ξ : ℝ ↦ 𝓕 (fun v : ℝ ↦ (csD t v : ℂ)) ξ) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hD_int.ofReal
      exact (hcont.norm.pow 2).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← cs_fourier_K_D_sq ht ξ]
      linarith [sq_nonneg ‖𝓕 (fun v : ℝ ↦ (csK t v : ℂ)) ξ‖]
  have hsig_eq (u : ℝ) : psSignal σ z t u = ∫ y, csK t (psProj z y - u) ∂σ := by
    rw [← ps_signal_pulse σ z ht u]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    unfold csK psPulse; simp
  have hder_eq (u : ℝ) : t * psDerivative σ z t u = ∫ y, csD t (psProj z y - u) ∂σ := by
    unfold psDerivative
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    unfold csD psSlope
    have hiff : (u ≤ psProj z y) ↔ (0 ≤ psProj z y - u) := sub_nonneg.symm
    simp only [hiff, sub_zero]
    ring
  have h1 := cs_plancherel_kernel σ z (by positivity) hK_meas hK_int hK_bd hK_cont hFK_int
  have h2 := cs_plancherel_kernel σ z (by positivity) hD_meas hD_int hD_bd hD_cont hFD_int
  have hsig_int : Integrable (fun u : ℝ ↦ psSignal σ z t u ^ 2) := by
    have hbd (u : ℝ) : psSignal σ z t u ^ 2 ≤
        (σ univ).toReal * (Real.exp 1 / t + Real.exp 1 / (16 * t)) *
          ∫ y, |csK t (psProj z y - u)| ∂σ := by
      rw [hsig_eq u, pow_two]
      have hle1 : |∫ y, csK t (psProj z y - u) ∂σ| ≤ ∫ y, |csK t (psProj z y - u)| ∂σ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ csK t (psProj z y - u))
      have hle2 : |∫ y, csK t (psProj z y - u) ∂σ| ≤
          (σ univ).toReal * (Real.exp 1 / t + Real.exp 1 / (16 * t)) := by
        calc
          |∫ y, csK t (psProj z y - u) ∂σ| ≤ ∫ y, |csK t (psProj z y - u)| ∂σ := hle1
          _ ≤ ∫ _y, (Real.exp 1 / t + Real.exp 1 / (16 * t)) ∂σ := by
            refine integral_mono ?_ (integrable_const _) fun y ↦ hK_bd _
            exact ((integrable_const _).mono'
              (hK_meas.comp ((ps_proj_cont z).measurable.sub measurable_const)).abs.aestronglyMeasurable
              (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hK_bd _))
          _ = _ := by simp [Measure.real]
      rw [← abs_mul_abs_self]
      exact mul_le_mul hle2 hle1 (abs_nonneg _) (by positivity)
    have hint_abs : Integrable (fun u : ℝ ↦ ∫ y, |csK t (psProj z y - u)| ∂σ) := by
      have hp : Integrable (fun q : ℝ × Z 4 2 ↦ |csK t (psProj z q.2 - q.1)|) (volume.prod σ) := by
        rw [integrable_prod_iff']
        · constructor
          · filter_upwards with y
            exact (hK_int.abs).comp_sub_left (psProj z y)
          · have heq : (fun y : Z 4 2 ↦ ∫ u : ℝ, ‖|csK t (psProj z y - u)|‖) =
                fun _ ↦ ∫ v : ℝ, |csK t v| := by
              funext y
              simp_rw [Real.norm_eq_abs, abs_abs]
              exact integral_sub_left_eq_self (fun v ↦ |csK t v|) volume (psProj z y)
            rw [heq]; exact integrable_const _
        · exact (hK_meas.comp
            (((ps_proj_cont z).measurable.comp measurable_snd).sub measurable_fst)).abs.aestronglyMeasurable
      exact hp.integral_prod_left
    refine (hint_abs.const_mul ((σ univ).toReal * (Real.exp 1 / t + Real.exp 1 / (16 * t)))).mono'
      ((ps_signal_meas σ z t).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbd u
  have hder_int : Integrable (fun u : ℝ ↦ t ^ 2 * psDerivative σ z t u ^ 2) := by
    let MD := t * (Real.exp 1 / t ^ 2 + Real.exp 1 / (16 * t) ^ 2)
    have hbd (u : ℝ) : t ^ 2 * psDerivative σ z t u ^ 2 ≤
        (σ univ).toReal * MD * ∫ y, |csD t (psProj z y - u)| ∂σ := by
      have heq : t ^ 2 * psDerivative σ z t u ^ 2 = (t * psDerivative σ z t u) ^ 2 := by ring
      rw [heq, hder_eq u, pow_two]
      have hle1 : |∫ y, csD t (psProj z y - u) ∂σ| ≤ ∫ y, |csD t (psProj z y - u)| ∂σ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ csD t (psProj z y - u))
      have hle2 : |∫ y, csD t (psProj z y - u) ∂σ| ≤ (σ univ).toReal * MD := by
        calc
          |∫ y, csD t (psProj z y - u) ∂σ| ≤ ∫ y, |csD t (psProj z y - u)| ∂σ := hle1
          _ ≤ ∫ _y, MD ∂σ := by
            refine integral_mono ?_ (integrable_const _) fun y ↦ hD_bd _
            exact ((integrable_const MD).mono'
              (hD_meas.comp ((ps_proj_cont z).measurable.sub measurable_const)).abs.aestronglyMeasurable
              (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hD_bd _))
          _ = _ := by simp [Measure.real]
      rw [← abs_mul_abs_self]
      exact mul_le_mul hle2 hle1 (abs_nonneg _) (by positivity)
    have hint_abs : Integrable (fun u : ℝ ↦ ∫ y, |csD t (psProj z y - u)| ∂σ) := by
      have hp : Integrable (fun q : ℝ × Z 4 2 ↦ |csD t (psProj z q.2 - q.1)|) (volume.prod σ) := by
        rw [integrable_prod_iff']
        · constructor
          · filter_upwards with y
            exact (hD_int.abs).comp_sub_left (psProj z y)
          · have heq : (fun y : Z 4 2 ↦ ∫ u : ℝ, ‖|csD t (psProj z y - u)|‖) =
                fun _ ↦ ∫ v : ℝ, |csD t v| := by
              funext y
              simp_rw [Real.norm_eq_abs, abs_abs]
              exact integral_sub_left_eq_self (fun v ↦ |csD t v|) volume (psProj z y)
            rw [heq]; exact integrable_const _
        · exact (hD_meas.comp (((ps_proj_cont z).measurable.comp measurable_snd).sub measurable_fst)).abs.aestronglyMeasurable
      exact hp.integral_prod_left
    refine (hint_abs.const_mul ((σ univ).toReal * MD)).mono'
      (measurable_const.mul ((ps_derivative_meas σ z t).pow_const 2)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hbd u
  have hrhs_int : Integrable (fun ξ : ℝ ↦ csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2) := by
    refine (hW_int.const_mul ((σ univ).toReal ^ 2)).mono' ?_ ?_
    · exact (((cs_weight_cont.comp (continuous_const.mul continuous_id)).measurable).mul
        ((cs_char_meas σ z).norm.pow_const 2)).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cs_weight_nonneg _) (sq_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (cs_char_norm_le σ z ξ) 2) (cs_weight_nonneg _)
  have hFK_char : Integrable (fun ξ : ℝ ↦ ‖𝓕 (fun v : ℝ ↦ (csK t v : ℂ)) ξ‖ ^ 2 * ‖csChar σ z ξ‖ ^ 2) := by
    refine hrhs_int.mono' ?_ ?_
    · exact (hFK_int.aestronglyMeasurable.mul ((cs_char_meas σ z).norm.pow_const 2).aestronglyMeasurable)
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← cs_fourier_K_D_sq ht ξ]
      nlinarith [sq_nonneg ‖𝓕 (fun v : ℝ ↦ (csD t v : ℂ)) ξ‖, sq_nonneg ‖csChar σ z ξ‖]
  have hFD_char : Integrable (fun ξ : ℝ ↦ ‖𝓕 (fun v : ℝ ↦ (csD t v : ℂ)) ξ‖ ^ 2 * ‖csChar σ z ξ‖ ^ 2) := by
    refine hrhs_int.mono' ?_ ?_
    · exact (hFD_int.aestronglyMeasurable.mul ((cs_char_meas σ z).norm.pow_const 2).aestronglyMeasurable)
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← cs_fourier_K_D_sq ht ξ]
      nlinarith [sq_nonneg ‖𝓕 (fun v : ℝ ↦ (csK t v : ℂ)) ξ‖, sq_nonneg ‖csChar σ z ξ‖]
  have hsum_int : Integrable (fun u : ℝ ↦ psSignal σ z t u ^ 2 + t ^ 2 * psDerivative σ z t u ^ 2) :=
    hsig_int.add hder_int
  unfold psTraceEnergy
  rw [← ofReal_integral_eq_lintegral_ofReal hsum_int (ae_of_all _ fun _ ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hrhs_int
      (ae_of_all _ fun _ ↦ mul_nonneg (cs_weight_nonneg _) (sq_nonneg _))]
  congr 1
  rw [integral_add hsig_int hder_int]
  have h1' : (∫ u : ℝ, psSignal σ z t u ^ 2) =
      ∫ ξ : ℝ, ‖𝓕 (fun v : ℝ ↦ (csK t v : ℂ)) ξ‖ ^ 2 * ‖csChar σ z ξ‖ ^ 2 := by
    simpa only [hsig_eq] using h1
  have h2' : (∫ u : ℝ, t ^ 2 * psDerivative σ z t u ^ 2) =
      ∫ ξ : ℝ, ‖𝓕 (fun v : ℝ ↦ (csD t v : ℂ)) ξ‖ ^ 2 * ‖csChar σ z ξ‖ ^ 2 := by
    have heq : (fun u : ℝ ↦ t ^ 2 * psDerivative σ z t u ^ 2) =
        fun u ↦ (∫ y, csD t (psProj z y - u) ∂σ) ^ 2 := by
      funext u; rw [← hder_eq u]; ring
    rw [heq]; exact h2
  rw [h1', h2', ← integral_add hFK_char hFD_char]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [← add_mul, cs_fourier_K_D_sq ht ξ]

private lemma cs_even_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (heven : ∀ x, f (-x) = f x) :
    (∫⁻ x : ℝ, f x) = ENNReal.ofReal 2 * ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
  have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := Set.Iic_union_Ioi.symm
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := Set.Iic_disjoint_Ioi le_rfl
  have hsplit : (∫⁻ x : ℝ, f x) =
      (∫⁻ x in Set.Iic (0 : ℝ), f x) + ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
    rw [← setLIntegral_univ, huniv, lintegral_union measurableSet_Ioi hdisj]
  have h1 : (∫⁻ x in Set.Iic (0 : ℝ), f x) = ∫⁻ x in Set.Iio (0 : ℝ), f x :=
    setLIntegral_congr Iio_ae_eq_Iic.symm
  have h2 : (∫⁻ x in Set.Iio (0 : ℝ), f x) = ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
    have hmp : MeasurePreserving (fun v : ℝ ↦ -v) volume volume := Measure.measurePreserving_neg volume
    have hpre : (fun v : ℝ ↦ -v) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext v; simp
    calc
      (∫⁻ x in Set.Iio (0 : ℝ), f x) =
          ∫⁻ x in (fun v : ℝ ↦ -v) ⁻¹' Set.Iio (0 : ℝ), f (-x) := by
        rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Iio 0)]
      _ = ∫⁻ x in Set.Ioi (0 : ℝ), f x := by
        rw [hpre]
        exact lintegral_congr fun x ↦ heven x
  rw [hsplit, h1, h2, ← two_mul]
  norm_num

private lemma cs_dyadic_cover_Ioi :
    Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 1 ∪ ⋃ n : ℕ, Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) := by
  intro ξ hξ
  by_cases h1 : ξ ≤ 1
  · exact Or.inl ⟨hξ, h1⟩
  · right
    have hgt : 1 < ξ := lt_of_not_ge h1
    have hex : ∃ m : ℕ, ξ ≤ (2 : ℝ) ^ m := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ξ (by norm_num : (1 : ℝ) < 2)
      exact ⟨m, hm.le⟩
    let m := Nat.find hex
    have hm_le : ξ ≤ (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hm_le
      linarith
    have hmin : ¬ (ξ ≤ (2 : ℝ) ^ (m - 1)) := Nat.find_min hex (by omega)
    refine Set.mem_iUnion.mpr ⟨m - 1, lt_of_not_ge hmin, ?_⟩
    have : m - 1 + 1 = m := by omega
    rwa [this]

private lemma cs_psFull_gaussian (a : ℝ) (ha : 0 < a) (v : Z 4 2) :
    (∫ q : PSFull, Complex.exp (-(a : ℂ) * (‖psFlat q‖ ^ 2 : ℝ) +
        (inner ℝ (psFlat q) (glue 4 2 v) : ℝ) * Complex.I)) =
      ((Real.pi / a) ^ 3 * Real.exp (-‖glue 4 2 v‖ ^ 2 / (4 * a)) : ℝ) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have hnorm_split (q : PSFull) :
      ‖psFlat q‖ ^ 2 = q.1.1 ^ 2 + q.1.2 ^ 2 + ‖q.2‖ ^ 2 := by
    rw [ps_flat_apply, cs_glue_norm_sq]
    have h2 : ‖(WithLp.toLp 2 ![q.1.1, q.1.2] : E 2)‖ ^ 2 = q.1.1 ^ 2 + q.1.2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp
    change ‖q.2‖ ^ 2 + ‖(WithLp.toLp 2 ![q.1.1, q.1.2] : E 2)‖ ^ 2 = _
    rw [h2]; ring
  have hinner_split (q : PSFull) :
      inner ℝ (psFlat q) (glue 4 2 v) =
        q.1.1 * v.2 0 + q.1.2 * v.2 1 + inner ℝ q.2 v.1 := by
    rw [ps_flat_apply, ps_glue_inner]
    have h2 : inner ℝ (WithLp.toLp 2 ![q.1.1, q.1.2] : E 2) v.2 =
        q.1.1 * v.2 0 + q.1.2 * v.2 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [Real.inner_apply, mul_comm]
    change inner ℝ q.2 v.1 + inner ℝ (WithLp.toLp 2 ![q.1.1, q.1.2] : E 2) v.2 = _
    rw [h2]; ring
  let f1 : ℝ → ℂ := fun x ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + Complex.I * ((v.2 0 * x : ℝ) : ℂ))
  let f2 : ℝ → ℂ := fun y ↦ Complex.exp (-(a : ℂ) * (y : ℂ) ^ 2 + Complex.I * ((v.2 1 * y : ℝ) : ℂ))
  let f3 : E 4 → ℂ := fun w ↦ Complex.exp (-(a : ℂ) * (‖w‖ ^ 2 : ℝ) + Complex.I * ((inner ℝ v.1 w : ℝ) : ℂ))
  have hfac (q : PSFull) :
      Complex.exp (-(a : ℂ) * (‖psFlat q‖ ^ 2 : ℝ) +
        (inner ℝ (psFlat q) (glue 4 2 v) : ℝ) * Complex.I) =
      (f1 q.1.1 * f2 q.1.2) * f3 q.2 := by
    unfold f1 f2 f3
    rw [← Complex.exp_add, ← Complex.exp_add, hnorm_split q, hinner_split q, real_inner_comm q.2 v.1]
    congr 1
    push_cast
    ring
  have hf1_int : Integrable f1 := by
    refine (integrable_exp_neg_mul_sq ha).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards with x
      rw [Complex.norm_exp]
      have hre : (-(a : ℂ) * (x : ℂ) ^ 2 + Complex.I * ((v.2 0 * x : ℝ) : ℂ)).re = -a * x ^ 2 := by
        simp [sq]
      rw [hre]
  have hf2_int : Integrable f2 := by
    refine (integrable_exp_neg_mul_sq ha).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards with y
      rw [Complex.norm_exp]
      have hre : (-(a : ℂ) * (y : ℂ) ^ 2 + Complex.I * ((v.2 1 * y : ℝ) : ℂ)).re = -a * y ^ 2 := by
        simp [sq]
      rw [hre]
  have hf3_int : Integrable f3 := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 4) haC Complex.I v.1
    convert h using 1
    funext w
    unfold f3
    congr 1; push_cast; ring
  simp_rw [hfac]
  change (∫ q : (ℝ × ℝ) × E 4, (f1 q.1.1 * f2 q.1.2) * f3 q.2
      ∂(((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure (E 4)))) = _
  rw [integral_prod_mul (f := fun p : ℝ × ℝ ↦ f1 p.1 * f2 p.2) (g := f3),
    integral_prod_mul (f := f1) (g := f2)]
  have hi1 : ∫ x : ℝ, f1 x =
      ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(v.2 0 ^ 2 / (4 * a) : ℝ)) := by
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℝ) haC Complex.I (v.2 0)
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [hfin] at h
    convert h using 1
    · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      unfold f1; congr 1
      simp only [Real.norm_eq_abs, Real.inner_apply, ← Complex.ofReal_pow, sq_abs]
    · simp only [Complex.I_sq, neg_one_mul, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
      push_cast; ring
  have hi2 : ∫ y : ℝ, f2 y =
      ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(v.2 1 ^ 2 / (4 * a) : ℝ)) := by
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℝ) haC Complex.I (v.2 1)
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [hfin] at h
    convert h using 1
    · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      unfold f2; congr 1
      simp only [Real.norm_eq_abs, Real.inner_apply, ← Complex.ofReal_pow, sq_abs]
    · simp only [Complex.I_sq, neg_one_mul, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
      push_cast; ring
  have hi3 : ∫ w : E 4, f3 w =
      ((Real.pi : ℂ) / (a : ℂ)) ^ (2 : ℕ) * Complex.exp (-(‖v.1‖ ^ 2 / (4 * a) : ℝ)) := by
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E 4) haC Complex.I v.1
    have hfin : Module.finrank ℝ (E 4) = 4 := by simp
    rw [hfin] at h
    convert h using 1
    · refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      unfold f3; congr 1; push_cast; ring
    · have h42 : ((4 : ℕ) : ℂ) / 2 = (2 : ℕ) := by norm_num
      rw [h42, Complex.cpow_natCast, Complex.I_sq, neg_one_mul]
      push_cast; ring
  rw [hi1, hi2, hi3]
  have hpi_pos : 0 < Real.pi / a := by positivity
  have hhalf : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) / (a : ℂ) := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hpi_pos.ne')]
    norm_num
  have hpow3 : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / (a : ℂ)) ^ (2 : ℕ) =
      (((Real.pi / a) ^ 3 : ℝ) : ℂ) := by
    rw [hhalf]; push_cast; ring
  have hexp_all : Complex.exp (-(v.2 0 ^ 2 / (4 * a) : ℝ)) *
      Complex.exp (-(v.2 1 ^ 2 / (4 * a) : ℝ)) *
      Complex.exp (-(‖v.1‖ ^ 2 / (4 * a) : ℝ)) =
      Complex.exp ((-‖glue 4 2 v‖ ^ 2 / (4 * a) : ℝ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, cs_glue_norm_sq v]
    have hv2 : ‖v.2‖ ^ 2 = v.2 0 ^ 2 + v.2 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hv2]
    congr 1; push_cast; ring
  rw [Complex.ofReal_mul, Complex.ofReal_exp, ← hpow3, ← hexp_all]
  ring

set_option maxHeartbeats 1200000 in
private lemma cs_gaussian_pair_energy (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ q : PSFull, ENNReal.ofReal
      (Real.exp (-a * ‖psFlat q‖ ^ 2) *
        ‖∫ x, Complex.exp ((inner ℝ (psFlat q) (glue 4 2 x) : ℝ) * Complex.I) ∂σ‖ ^ 2)) ≤
      ENNReal.ofReal ((Real.pi / a) ^ 3) *
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (4 * a))) ∂σ ∂σ := by
  let G : PSFull → ℝ := fun q ↦
    ‖∫ x, Complex.exp ((inner ℝ (psFlat q) (glue 4 2 x) : ℝ) * Complex.I) ∂σ‖ ^ 2
  have hgauss_int : Integrable (fun q : PSFull ↦ Real.exp (-a * ‖psFlat q‖ ^ 2)) := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) := integrable_exp_neg_mul_sq ha
    have h3 : Integrable (fun w : E 4 ↦ Real.exp (-a * ‖w‖ ^ 2)) := by
      have haC : 0 < (a : ℂ).re := by simpa using ha
      have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 4) haC 0 0).norm
      convert h using 1
      funext w
      rw [Complex.norm_exp]
      have hre : (-(a : ℂ) * (‖w‖ : ℂ) ^ 2 + 0 * (inner ℝ (0 : E 4) w : ℂ)).re = -a * ‖w‖ ^ 2 := by
        rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [hre]
    have hprod := (h1.mul_prod h1).mul_prod h3
    convert hprod using 1
    funext q
    have h2 : ‖(WithLp.toLp 2 ![q.1.1, q.1.2] : E 2)‖ ^ 2 = q.1.1 ^ 2 + q.1.2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    rw [ps_flat_apply, cs_glue_norm_sq]
    change Real.exp (-a * (‖q.2‖ ^ 2 + ‖(WithLp.toLp 2 ![q.1.1, q.1.2] : E 2)‖ ^ 2)) = _
    rw [h2, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hG_bd (q : PSFull) : G q ≤ (σ univ).toReal ^ 2 := by
    have h1 : ‖∫ x, Complex.exp ((inner ℝ (psFlat q) (glue 4 2 x) : ℝ) * Complex.I) ∂σ‖ ≤
        (σ univ).toReal := by
      calc
        ‖∫ x, Complex.exp ((inner ℝ (psFlat q) (glue 4 2 x) : ℝ) * Complex.I) ∂σ‖ ≤
            ∫ x, ‖Complex.exp ((inner ℝ (psFlat q) (glue 4 2 x) : ℝ) * Complex.I)‖ ∂σ :=
          norm_integral_le_integral_norm _
        _ = (σ univ).toReal := by
          simp_rw [Complex.norm_exp_ofReal_mul_I]
          simp [Measure.real]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hG_meas : Measurable G := by
    have hc : Continuous (fun p : PSFull × Z 4 2 ↦
        Complex.exp ((inner ℝ (psFlat p.1) (glue 4 2 p.2) : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((psFlat.continuous.comp continuous_fst).inner
          ((glue 4 2).continuous.comp continuous_snd))).mul continuous_const)
    have hi : Measurable (fun q : PSFull ↦
        ∫ x, Complex.exp ((inner ℝ (psFlat q) (glue 4 2 x) : ℝ) * Complex.I) ∂σ) := by
      first
      | exact hc.stronglyMeasurable.integral_prod_right.measurable
      | exact hc.stronglyMeasurable.integral_prod_right'.measurable
    exact hi.norm.pow_const 2
  have hlhs_int : Integrable (fun q : PSFull ↦ Real.exp (-a * ‖psFlat q‖ ^ 2) * G q) := by
    refine (hgauss_int.const_mul ((σ univ).toReal ^ 2)).mono' ?_ ?_
    · exact (((continuous_const.mul (psFlat.continuous.norm.pow 2)).rexp.measurable.mul
        hG_meas)).aestronglyMeasurable
    · filter_upwards with q
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hG_bd q) (Real.exp_pos _).le
  have hG_eq (q : PSFull) :
      G q = ∫ p : Z 4 2 × Z 4 2,
        Real.cos (inner ℝ (psFlat q) (glue 4 2 (p.1 - p.2))) ∂(σ.prod σ) := by
    have hprod : ((G q : ℝ) : ℂ) =
        ∫ x, ∫ y, Complex.exp ((inner ℝ (psFlat q) (glue 4 2 (x - y)) : ℝ) * Complex.I) ∂σ ∂σ := by
      unfold G
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← integral_conj]
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_sub, inner_sub_right]
      congr 1; push_cast; ring
    have hre := congrArg Complex.re hprod
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    have hint_xy : Integrable (fun p : Z 4 2 × Z 4 2 ↦
        Complex.exp ((inner ℝ (psFlat q) (glue 4 2 (p.1 - p.2)) : ℝ) * Complex.I)) (σ.prod σ) := by
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.inner ((glue 4 2).continuous.comp
            (continuous_fst.sub continuous_snd)))).mul continuous_const)).aestronglyMeasurable
      · filter_upwards with p; rw [Complex.norm_exp_ofReal_mul_I]
    rw [← integral_prod _ hint_xy, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_xy]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
  have htrip : Integrable (fun z : PSFull × (Z 4 2 × Z 4 2) ↦
      Real.exp (-a * ‖psFlat z.1‖ ^ 2) *
        Real.cos (inner ℝ (psFlat z.1) (glue 4 2 (z.2.1 - z.2.2))))
      (volume.prod (σ.prod σ)) := by
    refine (hgauss_int.mul_prod (integrable_const (1 : ℝ))).mono' ?_ ?_
    · exact (((continuous_const.mul ((psFlat.continuous.comp continuous_fst).norm.pow 2)).rexp).mul
        (Real.continuous_cos.comp ((psFlat.continuous.comp continuous_fst).inner
          ((glue 4 2).continuous.comp
            ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))))).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_one]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hval : (∫ q : PSFull, Real.exp (-a * ‖psFlat q‖ ^ 2) * G q) =
      (Real.pi / a) ^ 3 *
        ∫ p : Z 4 2 × Z 4 2, Real.exp (-‖glue 4 2 (p.1 - p.2)‖ ^ 2 / (4 * a)) ∂(σ.prod σ) := by
    calc
      (∫ q : PSFull, Real.exp (-a * ‖psFlat q‖ ^ 2) * G q) =
          ∫ q : PSFull, ∫ p : Z 4 2 × Z 4 2,
            Real.exp (-a * ‖psFlat q‖ ^ 2) *
              Real.cos (inner ℝ (psFlat q) (glue 4 2 (p.1 - p.2))) ∂(σ.prod σ) := by
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only
        rw [hG_eq q, integral_const_mul]
      _ = ∫ p : Z 4 2 × Z 4 2, (∫ q : PSFull,
            Real.exp (-a * ‖psFlat q‖ ^ 2) *
              Real.cos (inner ℝ (psFlat q) (glue 4 2 (p.1 - p.2)))) ∂(σ.prod σ) :=
        integral_integral_swap (f := fun (q : PSFull) (p : Z 4 2 × Z 4 2) ↦
          Real.exp (-a * ‖psFlat q‖ ^ 2) *
            Real.cos (inner ℝ (psFlat q) (glue 4 2 (p.1 - p.2)))) htrip
      _ = ∫ p : Z 4 2 × Z 4 2,
            (Real.pi / a) ^ 3 * Real.exp (-‖glue 4 2 (p.1 - p.2)‖ ^ 2 / (4 * a)) ∂(σ.prod σ) := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only
        have hg := congrArg Complex.re (cs_psFull_gaussian a ha (p.1 - p.2))
        simp only [Complex.ofReal_re] at hg
        rw [← hg, ← Complex.reCLM_apply]
        have hintC : Integrable (fun q : PSFull ↦
            Complex.exp (-(a : ℂ) * (‖psFlat q‖ ^ 2 : ℝ) +
              (inner ℝ (psFlat q) (glue 4 2 (p.1 - p.2)) : ℝ) * Complex.I)) := by
          refine hgauss_int.mono' ?_ ?_
          · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
          · filter_upwards with q
            rw [Complex.norm_exp]
            have hre : (-(a : ℂ) * (‖psFlat q‖ ^ 2 : ℝ) +
                (inner ℝ (psFlat q) (glue 4 2 (p.1 - p.2)) : ℝ) * Complex.I).re =
                -a * ‖psFlat q‖ ^ 2 := by
              simp [← Complex.ofReal_pow]
            rw [hre]
        rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hintC]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only
        rw [Complex.reCLM_apply, Complex.exp_add, Complex.mul_re]
        have hre1 : (Complex.exp (-(a : ℂ) * (‖psFlat q‖ ^ 2 : ℝ))).re =
            Real.exp (-a * ‖psFlat q‖ ^ 2) := by
          have : -(a : ℂ) * (‖psFlat q‖ ^ 2 : ℝ) = ((-a * ‖psFlat q‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
        have him1 : (Complex.exp (-(a : ℂ) * (‖psFlat q‖ ^ 2 : ℝ))).im = 0 := by
          have : -(a : ℂ) * (‖psFlat q‖ ^ 2 : ℝ) = ((-a * ‖psFlat q‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, ← Complex.ofReal_exp, Complex.ofReal_im]
        rw [hre1, him1, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
      _ = _ := integral_const_mul _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int
      (ae_of_all _ fun q ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
    hval, ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' le_rfl
  have hint_rhs : Integrable (fun p : Z 4 2 × Z 4 2 ↦
      Real.exp (-‖glue 4 2 (p.1 - p.2)‖ ^ 2 / (4 * a))) (σ.prod σ) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (((((glue 4 2).continuous.comp
        (continuous_fst.sub continuous_snd)).norm.pow 2).neg.div_const (4 * a)).rexp).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hm : Measurable (fun p : Z 4 2 × Z 4 2 ↦
      ENNReal.ofReal (Real.exp (-‖glue 4 2 (p.1 - p.2)‖ ^ 2 / (4 * a)))) :=
    (((((glue 4 2).continuous.comp
      (continuous_fst.sub continuous_snd)).norm.pow 2).neg.div_const (4 * a)).rexp).measurable.ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hle := pow_le_pow_left₀ (norm_nonneg _) (cs_norm_le_glue (x - y)) 2
  linarith

open Real in
set_option maxHeartbeats 1200000 in
private lemma cs_dyadic_shell_bound {B : ℝ} (hB : 0 < B)
    (σ : Measure (Z 4 2)) [IsFiniteMeasure σ] (n : ℕ) :
    (∫⁻ z, (∫⁻ ξ in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
      ENNReal.ofReal (‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) ≤
      ENNReal.ofReal (Real.exp (8 * Real.pi ^ 2 * (1 + B ^ 2)) *
        (2 * Real.pi) ^ (-(3 : ℝ)) * (2 : ℝ) ^ n) *
          psPair σ ((2 : ℝ)⁻¹ ^ n) := by
  let a : ℝ := ((2 : ℝ)⁻¹ ^ n) ^ 2 / 2
  have ha : 0 < a := by unfold a; positivity
  let G : PSFull → ℝ := fun q ↦
    ‖∫ x, Complex.exp ((inner ℝ (psFlat q) (glue 4 2 x) : ℝ) * Complex.I) ∂σ‖ ^ 2
  let H : PSFull → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (Real.exp (-a * ‖psFlat q‖ ^ 2) * G q)
  have hG_meas : Measurable G := by
    have hc : Continuous (fun p : PSFull × Z 4 2 ↦
        Complex.exp ((inner ℝ (psFlat p.1) (glue 4 2 p.2) : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((psFlat.continuous.comp continuous_fst).inner
          ((glue 4 2).continuous.comp continuous_snd))).mul continuous_const)
    have hi : Measurable (fun q : PSFull ↦
        ∫ x, Complex.exp ((inner ℝ (psFlat q) (glue 4 2 x) : ℝ) * Complex.I) ∂σ) := by
      first
      | exact hc.stronglyMeasurable.integral_prod_right.measurable
      | exact hc.stronglyMeasurable.integral_prod_right'.measurable
    exact hi.norm.pow_const 2
  have hH_meas : Measurable H :=
    (((continuous_const.mul (psFlat.continuous.norm.pow 2)).rexp.measurable).mul
      hG_meas).ennreal_ofReal
  let C_B : ℝ := Real.exp (8 * Real.pi ^ 2 * (1 + B ^ 2))
  have hchar_eq (φ : ℝ) (w : E 4) (ξ : ℝ) :
      ‖csChar σ (φ, w) ξ‖ ^ 2 =
        G (((2 * Real.pi * ξ) * Real.cos (φ - Real.pi),
            (2 * Real.pi * ξ) * Real.sin (φ - Real.pi)),
            (2 * Real.pi * ξ) • w) := by
    let r := 2 * Real.pi * ξ
    have hconj : (∫ x, Complex.exp ((inner ℝ (psFlat ((r * Real.cos (φ - Real.pi),
        r * Real.sin (φ - Real.pi)), r • w)) (glue 4 2 x) : ℝ) * Complex.I) ∂σ) =
        starRingEnd ℂ (csChar σ (φ, w) ξ) := by
      unfold csChar
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ps_radial_inner, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, psProj]
      congr 1; unfold r; push_cast; ring
    unfold G
    rw [hconj, RCLike.norm_conj]
  have hgauss_dom (φ : ℝ) {w : E 4} (hw : w ∈ Metric.closedBall (0 : E 4) B)
      {ξ : ℝ} (hξ : ξ ∈ Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) :
      ENNReal.ofReal (‖csChar σ (φ, w) ξ‖ ^ 2) ≤
        ENNReal.ofReal C_B *
          H (((2 * Real.pi * ξ) * Real.cos (φ - Real.pi),
              (2 * Real.pi * ξ) * Real.sin (φ - Real.pi)),
              (2 * Real.pi * ξ) • w) := by
    rw [hchar_eq φ w ξ]
    unfold H
    rw [← ENNReal.ofReal_mul (by unfold C_B; positivity)]
    apply ENNReal.ofReal_le_ofReal
    let r := 2 * Real.pi * ξ
    let q : PSFull := ((r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)), r • w)
    have hr_pos : 0 < r := by
      have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      unfold r; have := lt_trans this hξ.1; positivity
    have hr_le : r ≤ 4 * Real.pi * (2 : ℝ) ^ n := by
      unfold r
      have h2 : ξ ≤ 2 * (2 : ℝ) ^ n := by rw [pow_succ'] at hξ; exact hξ.2
      nlinarith [Real.pi_pos]
    have hw' : ‖w‖ ≤ B := mem_closedBall_zero_iff.mp hw
    have hq_norm : ‖psFlat q‖ ^ 2 ≤ (4 * Real.pi * (2 : ℝ) ^ n) ^ 2 * (1 + B ^ 2) := by
      rw [ps_flat_apply, cs_glue_norm_sq]
      have h1 : ‖r • w‖ ^ 2 ≤ r ^ 2 * B ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' 2) (sq_nonneg _)
      have h2 : ‖(WithLp.toLp 2 ![r * Real.cos (φ - Real.pi),
          r * Real.sin (φ - Real.pi)] : E 2)‖ ^ 2 = r ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (r * Real.cos (φ - Real.pi)) ^ 2 + (r * Real.sin (φ - Real.pi)) ^ 2 = r ^ 2
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (φ - Real.pi)
      rw [h2]
      have hr2 : r ^ 2 ≤ (4 * Real.pi * (2 : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ hr_pos.le hr_le 2
      nlinarith [sq_nonneg B]
    have hexp_le : a * ‖psFlat q‖ ^ 2 ≤ 8 * Real.pi ^ 2 * (1 + B ^ 2) := by
      have h2n : ((2 : ℝ)⁻¹ ^ n) ^ 2 * ((2 : ℝ) ^ n) ^ 2 = 1 := by
        rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_pow]
      calc
        a * ‖psFlat q‖ ^ 2 ≤ a * ((4 * Real.pi * (2 : ℝ) ^ n) ^ 2 * (1 + B ^ 2)) :=
          mul_le_mul_of_nonneg_left hq_norm ha.le
        _ = 8 * Real.pi ^ 2 * (1 + B ^ 2) * (((2 : ℝ)⁻¹ ^ n) ^ 2 * ((2 : ℝ) ^ n) ^ 2) := by
          unfold a; ring
        _ = 8 * Real.pi ^ 2 * (1 + B ^ 2) := by rw [h2n, mul_one]
    have h1 : 1 ≤ C_B * Real.exp (-a * ‖psFlat q‖ ^ 2) := by
      unfold C_B
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc
      G q = 1 * G q := (one_mul _).symm
      _ ≤ (C_B * Real.exp (-a * ‖psFlat q‖ ^ 2)) * G q :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = C_B * (Real.exp (-a * ‖psFlat q‖ ^ 2) * G q) := by ring
  let I : Set ℝ := Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))
  let Ir : Set ℝ := Set.Ioc (2 * Real.pi * (2 : ℝ) ^ n) (2 * Real.pi * (2 : ℝ) ^ (n + 1))
  let J : Set ℝ := Set.Ioo (-Real.pi) Real.pi
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ∫⁻ v : E 4, H (p, v)
  have hF_meas : Measurable F := hH_meas.lintegral_prod_right'
  have hstep1 :
      (∫⁻ z, (∫⁻ ξ in I, ENNReal.ofReal (‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) ≤
        ENNReal.ofReal C_B *
          (∫⁻ φ in psAngles, ∫⁻ ξ in I,
            ENNReal.ofReal ((2 * Real.pi * ξ) ^ (-(4 : ℝ))) *
              F ((2 * Real.pi * ξ) * Real.cos (φ - Real.pi),
                 (2 * Real.pi * ξ) * Real.sin (φ - Real.pi))) := by
    unfold psNormal
    have hinner_meas : Measurable (fun z : ℝ × E 4 ↦
        ∫⁻ ξ in I, ENNReal.ofReal (‖csChar σ z ξ‖ ^ 2)) := by
      have hm : Measurable (fun p : (ℝ × E 4) × ℝ ↦
          ENNReal.ofReal (‖csChar σ p.1 p.2‖ ^ 2)) := by
        have hc : Continuous (fun q : ((ℝ × E 4) × ℝ) × Z 4 2 ↦
            Complex.exp (↑(2 * Real.pi * q.1.2 * psProj q.1.1 q.2) * Complex.I)) := by
          have hp : Continuous (fun q : (ℝ × E 4) × Z 4 2 ↦ psProj q.1 q.2) := by
            unfold psProj slabDot
            have hu := ps_unit_cont
            fun_prop
          exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            ((continuous_const.mul (continuous_snd.comp continuous_fst)).mul
              (hp.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))).mul
            continuous_const)
        have hi : Measurable (fun p : (ℝ × E 4) × ℝ ↦ csChar σ p.1 p.2) := by
          first
          | exact hc.stronglyMeasurable.integral_prod_right.measurable
          | exact hc.stronglyMeasurable.integral_prod_right'.measurable
        exact (hi.norm.pow_const 2).ennreal_ofReal
      exact hm.lintegral_prod_right'
    rw [lintegral_prod _ hinner_meas.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun φ ↦ ?_
    have hφ_meas : Measurable (fun q : E 4 × ℝ ↦
        ENNReal.ofReal (‖csChar σ (φ, q.1) q.2‖ ^ 2)) := by
      have hc : Continuous (fun q : (E 4 × ℝ) × Z 4 2 ↦
          Complex.exp (↑(2 * Real.pi * q.1.2 * psProj (φ, q.1.1) q.2) * Complex.I)) := by
        have hp : Continuous (fun q : E 4 × Z 4 2 ↦ psProj (φ, q.1) q.2) := by
          unfold psProj slabDot
          have hu := ps_unit_cont
          fun_prop
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_snd.comp continuous_fst)).mul
            (hp.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))).mul
          continuous_const)
      have hi : Measurable (fun q : E 4 × ℝ ↦ csChar σ (φ, q.1) q.2) := by
        first
        | exact hc.stronglyMeasurable.integral_prod_right.measurable
        | exact hc.stronglyMeasurable.integral_prod_right'.measurable
      exact (hi.norm.pow_const 2).ennreal_ofReal
    rw [lintegral_lintegral_swap hφ_meas.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioc ?_
    filter_upwards with ξ hξ
    let r := 2 * Real.pi * ξ
    have hr : 0 < r := by
      have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      unfold r; have := lt_trans this hξ.1; positivity
    have hsmul : (∫⁻ w : E 4, H ((r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)), r • w)) =
        ENNReal.ofReal (r ^ (-(4 : ℝ))) * F (r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)) := by
      let f : E 4 → ℝ≥0∞ := fun v ↦ H ((r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)), v)
      have hf : Measurable f := hH_meas.comp (measurable_const.prodMk measurable_id)
      have hmap : Measure.map (fun w : E 4 ↦ r • w) volume =
          ENNReal.ofReal |(r ^ Module.finrank ℝ (E 4))⁻¹| • (volume : Measure (E 4)) := by
        rw [Measure.map_addHaar_smul volume hr.ne']
      have hfin : Module.finrank ℝ (E 4) = 4 := by simp
      calc
        (∫⁻ w : E 4, f (r • w)) = ∫⁻ v : E 4, f v ∂(Measure.map (fun w : E 4 ↦ r • w) volume) :=
          (lintegral_map hf (measurable_const_smul r)).symm
        _ = ENNReal.ofReal |(r ^ Module.finrank ℝ (E 4))⁻¹| * ∫⁻ v : E 4, f v := by
          rw [hmap, lintegral_smul_measure]; rfl
        _ = ENNReal.ofReal (r ^ (-(4 : ℝ))) * F (r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)) := by
          rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos hr 4)), Real.rpow_neg hr.le]
          have he : r ^ (4 : ℝ) = r ^ (4 : ℕ) := by norm_cast
          rw [he]
    calc
      (∫⁻ w in Metric.closedBall (0 : E 4) B, ENNReal.ofReal (‖csChar σ (φ, w) ξ‖ ^ 2)) ≤
          ∫⁻ w in Metric.closedBall (0 : E 4) B,
            ENNReal.ofReal C_B * H ((r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)), r • w) := by
        refine setLIntegral_mono_ae' Metric.isClosed_closedBall.measurableSet ?_
        filter_upwards with w hw
        exact hgauss_dom φ hw hξ
      _ = ENNReal.ofReal C_B *
            ∫⁻ w in Metric.closedBall (0 : E 4) B,
              H ((r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)), r • w) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C_B *
            ∫⁻ w : E 4, H ((r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi)), r • w) :=
        mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
      _ = ENNReal.ofReal C_B *
            (ENNReal.ofReal (r ^ (-(4 : ℝ))) *
              F (r * Real.cos (φ - Real.pi), r * Real.sin (φ - Real.pi))) := by
        rw [hsmul]
  have hstep2 :
      (∫⁻ φ in psAngles, ∫⁻ ξ in I,
        ENNReal.ofReal ((2 * Real.pi * ξ) ^ (-(4 : ℝ))) *
          F ((2 * Real.pi * ξ) * Real.cos (φ - Real.pi),
             (2 * Real.pi * ξ) * Real.sin (φ - Real.pi))) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (-(6 : ℝ)) * ((2 : ℝ) ^ n) ^ (-(5 : ℝ))) *
          ∫⁻ p : ℝ × ℝ, F p := by
    have hsub : Ir ×ˢ J ⊆ polarCoord.target := by
      intro p hp
      have hr : 0 < p.1 := lt_trans (by positivity) hp.1.1
      exact ⟨hr, hp.2⟩
    have hm1 : Measurable (fun φ : ℝ ↦ ∫⁻ ξ in I,
        ENNReal.ofReal ((2 * Real.pi * ξ) ^ (-(4 : ℝ))) *
          F ((2 * Real.pi * ξ) * Real.cos (φ - Real.pi),
             (2 * Real.pi * ξ) * Real.sin (φ - Real.pi))) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦
          ENNReal.ofReal ((2 * Real.pi * q.2) ^ (-(4 : ℝ))) *
            F ((2 * Real.pi * q.2) * Real.cos (q.1 - Real.pi),
               (2 * Real.pi * q.2) * Real.sin (q.1 - Real.pi))) := by
        refine (((measurable_const.mul measurable_snd).pow_const _).ennreal_ofReal).mul ?_
        exact hF_meas.comp (((measurable_const.mul measurable_snd).mul
          (Real.continuous_cos.measurable.comp (measurable_fst.sub measurable_const))).prodMk
          ((measurable_const.mul measurable_snd).mul
            (Real.continuous_sin.measurable.comp (measurable_fst.sub measurable_const))))
      exact hm.lintegral_prod_right'
    rw [ps_angle_translate _ hm1]
    have hshift_ξ (θ : ℝ) :
        (∫⁻ ξ in I, ENNReal.ofReal ((2 * Real.pi * ξ) ^ (-(4 : ℝ))) *
          F ((2 * Real.pi * ξ) * Real.cos θ, (2 * Real.pi * ξ) * Real.sin θ)) =
          ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            ∫⁻ r in Ir, ENNReal.ofReal (r ^ (-(4 : ℝ))) * F (r * Real.cos θ, r * Real.sin θ) := by
      let ψ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (-(4 : ℝ))) * F (r * Real.cos θ, r * Real.sin θ)
      have hψ : Measurable ψ :=
        ((measurable_id.pow_const _).ennreal_ofReal).mul
          (hF_meas.comp ((measurable_id.mul measurable_const).prodMk
            (measurable_id.mul measurable_const)))
      have hpre : (fun ξ : ℝ ↦ (2 * Real.pi) • ξ) ⁻¹' Ir = I := by
        ext ξ
        simp only [Set.mem_preimage, smul_eq_mul, Ir, I, Set.mem_Ioc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
          nlinarith [Real.pi_pos]
      have hmap : Measure.map (fun ξ : ℝ ↦ (2 * Real.pi) • ξ) volume =
          ENNReal.ofReal ((2 * Real.pi)⁻¹) • (volume : Measure ℝ) := by
        rw [Measure.map_addHaar_smul volume (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
        simp [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
      calc
        (∫⁻ ξ in I, ψ (2 * Real.pi * ξ)) =
            ∫⁻ ξ, Ir.indicator ψ ((2 * Real.pi) • ξ) := by
          rw [← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun ξ ↦ ?_
          have hiff : ξ ∈ I ↔ (2 * Real.pi) • ξ ∈ Ir := by rw [← hpre]; rfl
          by_cases h : ξ ∈ I
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]; rfl
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
        _ = ∫⁻ r, Ir.indicator ψ r ∂(Measure.map (fun ξ : ℝ ↦ (2 * Real.pi) • ξ) volume) :=
          (lintegral_map (hψ.indicator measurableSet_Ioc) (measurable_const_smul _)).symm
        _ = ENNReal.ofReal ((2 * Real.pi)⁻¹) * ∫⁻ r in Ir, ψ r := by
          rw [hmap, lintegral_smul_measure, lintegral_indicator measurableSet_Ioc]; rfl
    simp_rw [add_sub_cancel_left, hshift_ξ]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 ^ (-(4 : ℝ))) * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) :=
      ((measurable_fst.pow_const _).ennreal_ofReal).mul
        (hF_meas.comp ((measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
          (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))))
    have hswap : (∫⁻ θ in J, ∫⁻ r in Ir,
        ENNReal.ofReal (r ^ (-(4 : ℝ))) * F (r * Real.cos θ, r * Real.sin θ)) =
        ∫⁻ p in Ir ×ˢ J,
          ENNReal.ofReal (p.1 ^ (-(4 : ℝ))) * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
      rw [lintegral_lintegral_swap (f := fun θ r ↦
        ENNReal.ofReal (r ^ (-(4 : ℝ))) * F (r * Real.cos θ, r * Real.sin θ))
        (hm_prod.comp measurable_swap).aemeasurable]
      change _ = ∫⁻ p, _ ∂(((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ir ×ˢ J))
      rw [← Measure.prod_restrict, lintegral_prod _ hm_prod.aemeasurable]
    rw [hswap]
    have hle_polar :
        (∫⁻ p in Ir ×ˢ J,
          ENNReal.ofReal (p.1 ^ (-(4 : ℝ))) * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) ≤
          ENNReal.ofReal ((2 * Real.pi * (2 : ℝ) ^ n) ^ (-(5 : ℝ))) *
            ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • F (polarCoord.symm p) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
      refine setLIntegral_mono_ae' (measurableSet_Ioc.prod measurableSet_Ioo) ?_
      filter_upwards with p hp
      have hr_lo : 2 * Real.pi * (2 : ℝ) ^ n ≤ p.1 := hp.1.1.le
      have hr_pos : 0 < p.1 := lt_of_lt_of_le (by positivity) hr_lo
      change ENNReal.ofReal (p.1 ^ (-(4 : ℝ))) * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ≤
        ENNReal.ofReal ((2 * Real.pi * (2 : ℝ) ^ n) ^ (-(5 : ℝ))) *
          (ENNReal.ofReal p.1 * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have h1 : p.1 ^ (-(5 : ℝ)) ≤ (2 * Real.pi * (2 : ℝ) ^ n) ^ (-(5 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hr_lo (by norm_num)
      calc
        p.1 ^ (-(4 : ℝ)) = p.1 ^ (-(5 : ℝ)) * p.1 := by
          rw [← Real.rpow_add_one hr_pos.ne']; norm_num
        _ ≤ (2 * Real.pi * (2 : ℝ) ^ n) ^ (-(5 : ℝ)) * p.1 :=
          mul_le_mul_of_nonneg_right h1 hr_pos.le
    refine le_trans (mul_le_mul' le_rfl hle_polar) ?_
    rw [lintegral_comp_polarCoord_symm F, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have h6 : (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (-(5 : ℝ)) = (2 * Real.pi) ^ (-(6 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; norm_num
    rw [← mul_assoc, h6]
  have hF_int : (∫⁻ p : ℝ × ℝ, F p) = ∫⁻ q : PSFull, H q := by
    unfold F
    exact (lintegral_prod H hH_meas.aemeasurable).symm
  refine le_trans hstep1 (le_trans (mul_le_mul' le_rfl hstep2) ?_)
  rw [hF_int, ← mul_assoc, ← ENNReal.ofReal_mul (by unfold C_B; positivity)]
  refine le_trans (mul_le_mul' le_rfl (cs_gaussian_pair_energy σ ha)) ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hpair_eq : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (4 * a))) ∂σ ∂σ) =
      psPair σ ((2 : ℝ)⁻¹ ^ n) := by
    unfold psPair a
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    congr 2; ring
  rw [hpair_eq]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
  have hpi_a : (Real.pi / a) ^ 3 = (2 * Real.pi) ^ 3 * ((2 : ℝ) ^ n) ^ 6 := by
    unfold a
    rw [inv_pow]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n]
  have hpi_comb : (2 * Real.pi) ^ (-(6 : ℝ)) * (2 * Real.pi) ^ (3 : ℕ) =
      (2 * Real.pi) ^ (-(3 : ℝ)) := by
    have h3 : (2 * Real.pi) ^ (3 : ℕ) = (2 * Real.pi) ^ (3 : ℝ) := by norm_cast
    rw [h3, ← Real.rpow_add (by positivity)]; norm_num
  have h2_comb : ((2 : ℝ) ^ n) ^ (-(5 : ℝ)) * ((2 : ℝ) ^ n) ^ (6 : ℕ) = (2 : ℝ) ^ n := by
    have h6 : ((2 : ℝ) ^ n) ^ (6 : ℕ) = ((2 : ℝ) ^ n) ^ (6 : ℝ) := by norm_cast
    rw [h6, ← Real.rpow_add (by positivity)]
    norm_num
  rw [hpi_a]
  calc
    C_B * ((2 * Real.pi) ^ (-(6 : ℝ)) * ((2 : ℝ) ^ n) ^ (-(5 : ℝ))) *
        ((2 * Real.pi) ^ 3 * ((2 : ℝ) ^ n) ^ 6) =
        C_B * ((2 * Real.pi) ^ (-(6 : ℝ)) * (2 * Real.pi) ^ 3) *
          (((2 : ℝ) ^ n) ^ (-(5 : ℝ)) * ((2 : ℝ) ^ n) ^ 6) := by ring
    _ = C_B * (2 * Real.pi) ^ (-(3 : ℝ)) * (2 : ℝ) ^ n := by
      rw [hpi_comb, h2_comb]

set_option maxHeartbeats 1200000 in
private lemma cs_dyadic_trace {B : ℝ} (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        ∀ t : ℝ, 0 < t → t ≤ 1 →
          (∫⁻ z, ∫⁻ u, psTraceEnergy σ z t u ∂volume ∂psNormal B) ≤
            ENNReal.ofReal (A * t ^ (2.4975 : ℝ)) *
              (ENNReal.ofReal ((σ univ).toReal ^ 2) + psPairSeries σ) := by
  let C_W : ℝ := 4 * Real.exp 2 * 255 ^ 2
  let M_B : ℝ := (psNormal B univ).toReal
  let C_B : ℝ := Real.exp (8 * Real.pi ^ 2 * (1 + B ^ 2)) * (2 * Real.pi) ^ (-(3 : ℝ))
  let A_low : ℝ := 2 * M_B * C_W * (2 * Real.pi) ^ (2.4975 : ℝ)
  let A_hi : ℝ := 2 * C_W * (4 * Real.pi) ^ (2.4975 : ℝ) * C_B
  refine ⟨A_low + A_hi + 1, by positivity, ?_⟩
  intro σ _ t ht ht1
  have htrace (z : ℝ × E 4) :
      (∫⁻ u, psTraceEnergy σ z t u) =
        ENNReal.ofReal 2 *
          ∫⁻ ξ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2) := by
    rw [cs_trace_fourier σ z ht]
    refine cs_even_lintegral ?_ ?_
    · exact (((cs_weight_cont.comp (continuous_const.mul continuous_id)).measurable).mul
        ((cs_char_meas σ z).norm.pow_const 2)).ennreal_ofReal
    · intro ξ
      have he1 : csWeight (2 * Real.pi * t * -ξ) = csWeight (2 * Real.pi * t * ξ) := by
        have : 2 * Real.pi * t * -ξ = -(2 * Real.pi * t * ξ) := by ring
        rw [this, cs_weight_even]
      rw [he1, cs_char_norm_neg]
  simp_rw [htrace]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsplit (z : ℝ × E 4) :
      (∫⁻ ξ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ≤
        (∫⁻ ξ in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) +
        ∑' n : ℕ, ∫⁻ ξ in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
          ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2) := by
    let g : ℝ → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)
    calc
      (∫⁻ ξ in Set.Ioi (0 : ℝ), g ξ) ≤
          ∫⁻ ξ in Set.Ioc 0 1 ∪ ⋃ n : ℕ, Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), g ξ :=
        lintegral_mono' (Measure.restrict_mono cs_dyadic_cover_Ioi le_rfl) le_rfl
      _ ≤ (∫⁻ ξ in Set.Ioc 0 1, g ξ) +
            ∫⁻ ξ in ⋃ n : ℕ, Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), g ξ :=
        lintegral_union_le _ _ _
      _ ≤ (∫⁻ ξ in Set.Ioc 0 1, g ξ) +
            ∑' n : ℕ, ∫⁻ ξ in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), g ξ :=
        add_le_add le_rfl (lintegral_iUnion_le _ _)
  have hmeas_shell (S : Set ℝ) :
      Measurable (fun z : ℝ × E 4 ↦
        ∫⁻ ξ in S, ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) := by
    have hc : Continuous (fun q : ((ℝ × E 4) × ℝ) × Z 4 2 ↦
        Complex.exp (↑(2 * Real.pi * q.1.2 * psProj q.1.1 q.2) * Complex.I)) := by
      have hp : Continuous (fun q : (ℝ × E 4) × Z 4 2 ↦ psProj q.1 q.2) := by
        unfold psProj slabDot
        have hu := ps_unit_cont
        fun_prop
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_snd.comp continuous_fst)).mul
          (hp.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))).mul
        continuous_const)
    have hi : Measurable (fun p : (ℝ × E 4) × ℝ ↦ csChar σ p.1 p.2) := by
      first
      | exact hc.stronglyMeasurable.integral_prod_right.measurable
      | exact hc.stronglyMeasurable.integral_prod_right'.measurable
    have hm : Measurable (fun p : (ℝ × E 4) × ℝ ↦
        ENNReal.ofReal (csWeight (2 * Real.pi * t * p.2) * ‖csChar σ p.1 p.2‖ ^ 2)) :=
      (((cs_weight_cont.comp (continuous_const.mul continuous_id)).measurable.comp measurable_snd).mul
        (hi.norm.pow_const 2)).ennreal_ofReal
    exact hm.lintegral_prod_right'
  have hlow :
      ENNReal.ofReal 2 * (∫⁻ z, (∫⁻ ξ in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) ≤
        ENNReal.ofReal (A_low * t ^ (2.4975 : ℝ)) * ENNReal.ofReal ((σ univ).toReal ^ 2) := by
    have hpt (z : ℝ × E 4) :
        (∫⁻ ξ in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ≤
          ENNReal.ofReal (C_W * (2 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) *
            (σ univ).toReal ^ 2) := by
      calc
        (∫⁻ ξ in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ≤
            ∫⁻ _ξ in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal (C_W * (2 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) *
                (σ univ).toReal ^ 2) := by
          refine setLIntegral_mono_ae' measurableSet_Ioc ?_
          filter_upwards with ξ hξ
          apply ENNReal.ofReal_le_ofReal
          have hξ0 : 0 < ξ := hξ.1
          have hpt : 0 ≤ 2 * Real.pi * t := by positivity
          have hu_le : 2 * Real.pi * t * ξ ≤ 2 * Real.pi * t := by
            nlinarith [hξ.2, hpt]
          have hw : csWeight (2 * Real.pi * t * ξ) ≤
              C_W * (2 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) := by
            calc
              csWeight (2 * Real.pi * t * ξ) ≤ C_W * (2 * Real.pi * t * ξ) ^ (2.4975 : ℝ) :=
                cs_weight_le_rpow (by positivity)
              _ ≤ C_W * (2 * Real.pi * t) ^ (2.4975 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) hu_le (by norm_num)) (by positivity)
              _ = C_W * (2 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) := by
                rw [Real.mul_rpow (by positivity) ht.le]; ring
          exact mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) (cs_char_norm_le σ z ξ) 2)
            (sq_nonneg _) (by positivity)
        _ = ENNReal.ofReal (C_W * (2 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) *
              (σ univ).toReal ^ 2) := by
          rw [setLIntegral_const, Real.volume_Ioc]
          norm_num
    calc
      ENNReal.ofReal 2 * (∫⁻ z, (∫⁻ ξ in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) ≤
          ENNReal.ofReal 2 * (∫⁻ _z,
            ENNReal.ofReal (C_W * (2 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) *
              (σ univ).toReal ^ 2) ∂psNormal B) :=
        mul_le_mul' le_rfl (lintegral_mono hpt)
      _ = ENNReal.ofReal 2 *
            (ENNReal.ofReal (C_W * (2 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) *
              (σ univ).toReal ^ 2) * ENNReal.ofReal M_B) := by
        rw [lintegral_const, ENNReal.ofReal_toReal (ps_normal_finite B)]
      _ = ENNReal.ofReal (A_low * t ^ (2.4975 : ℝ)) * ENNReal.ofReal ((σ univ).toReal ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold A_low; ring
  have hhi :
      ENNReal.ofReal 2 * (∑' n : ℕ, ∫⁻ z,
        (∫⁻ ξ in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
          ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) ≤
        ENNReal.ofReal (A_hi * t ^ (2.4975 : ℝ)) * psPairSeries σ := by
    rw [← ENNReal.tsum_mul_left]
    unfold psPairSeries
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    have hw_shell (z : ℝ × E 4) :
        (∫⁻ ξ in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
          ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ≤
          ENNReal.ofReal (C_W * (4 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) *
            ((2 : ℝ) ^ n) ^ (2.4975 : ℝ)) *
            ∫⁻ ξ in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
              ENNReal.ofReal (‖csChar σ z ξ‖ ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ioc ?_
      filter_upwards with ξ hξ
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hξ_pos : 0 < ξ := lt_trans (by positivity) hξ.1
      have hu_le : 2 * Real.pi * t * ξ ≤ 4 * Real.pi * t * (2 : ℝ) ^ n := by
        have h2 : ξ ≤ 2 * (2 : ℝ) ^ n := by rw [pow_succ'] at hξ; exact hξ.2
        have hpt : 0 ≤ 2 * Real.pi * t := by positivity
        nlinarith [h2, hpt]
      calc
        csWeight (2 * Real.pi * t * ξ) ≤ C_W * (2 * Real.pi * t * ξ) ^ (2.4975 : ℝ) :=
          cs_weight_le_rpow (by positivity)
        _ ≤ C_W * (4 * Real.pi * t * (2 : ℝ) ^ n) ^ (2.4975 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hu_le (by norm_num)) (by positivity)
        _ = C_W * (4 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) *
              ((2 : ℝ) ^ n) ^ (2.4975 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) ht.le]
          ring
    calc
      ENNReal.ofReal 2 * (∫⁻ z,
          (∫⁻ ξ in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
            ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) ≤
          ENNReal.ofReal 2 *
            (ENNReal.ofReal (C_W * (4 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) *
              ((2 : ℝ) ^ n) ^ (2.4975 : ℝ)) *
              ∫⁻ z, (∫⁻ ξ in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
                ENNReal.ofReal (‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) := by
        refine mul_le_mul' le_rfl ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono hw_shell
      _ ≤ ENNReal.ofReal 2 *
            (ENNReal.ofReal (C_W * (4 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) *
              ((2 : ℝ) ^ n) ^ (2.4975 : ℝ)) *
              (ENNReal.ofReal (C_B * (2 : ℝ) ^ n) * psPair σ ((2 : ℝ)⁻¹ ^ n))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (cs_dyadic_shell_bound hB σ n))
      _ = ENNReal.ofReal (A_hi * t ^ (2.4975 : ℝ)) *
            (ENNReal.ofReal (((2 : ℝ) ^ n) ^ (3.4975 : ℝ)) * psPair σ ((2 : ℝ)⁻¹ ^ n)) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h2pow : ((2 : ℝ) ^ n) ^ (2.4975 : ℝ) * (2 : ℝ) ^ n =
            ((2 : ℝ) ^ n) ^ (3.4975 : ℝ) := by
          rw [← Real.rpow_add_one (by positivity : (2 : ℝ) ^ n ≠ 0)]
          norm_num
        unfold A_hi
        calc
          2 * (C_W * (4 * Real.pi) ^ (2.4975 : ℝ) * t ^ (2.4975 : ℝ) *
              ((2 : ℝ) ^ n) ^ (2.4975 : ℝ)) * (C_B * (2 : ℝ) ^ n) =
              2 * C_W * (4 * Real.pi) ^ (2.4975 : ℝ) * C_B * t ^ (2.4975 : ℝ) *
                (((2 : ℝ) ^ n) ^ (2.4975 : ℝ) * (2 : ℝ) ^ n) := by ring
          _ = _ := by rw [h2pow]
  calc
    ENNReal.ofReal 2 * (∫⁻ z, (∫⁻ ξ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) ≤
        ENNReal.ofReal 2 * (∫⁻ z,
          ((∫⁻ ξ in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) +
          ∑' n : ℕ, ∫⁻ ξ in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
            ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) :=
      mul_le_mul' le_rfl (lintegral_mono hsplit)
    _ = ENNReal.ofReal 2 * (∫⁻ z, (∫⁻ ξ in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) +
        ENNReal.ofReal 2 * (∑' n : ℕ, ∫⁻ z,
          (∫⁻ ξ in Set.Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
            ENNReal.ofReal (csWeight (2 * Real.pi * t * ξ) * ‖csChar σ z ξ‖ ^ 2)) ∂psNormal B) := by
      rw [lintegral_add_left (hmeas_shell _), lintegral_tsum fun n ↦ (hmeas_shell _).aemeasurable,
        mul_add]
    _ ≤ ENNReal.ofReal (A_low * t ^ (2.4975 : ℝ)) * ENNReal.ofReal ((σ univ).toReal ^ 2) +
          ENNReal.ofReal (A_hi * t ^ (2.4975 : ℝ)) * psPairSeries σ :=
      add_le_add hlow hhi
    _ ≤ ENNReal.ofReal ((A_low + A_hi + 1) * t ^ (2.4975 : ℝ)) *
          ENNReal.ofReal ((σ univ).toReal ^ 2) +
        ENNReal.ofReal ((A_low + A_hi + 1) * t ^ (2.4975 : ℝ)) * psPairSeries σ := by
      have h1 : A_low * t ^ (2.4975 : ℝ) ≤ (A_low + A_hi + 1) * t ^ (2.4975 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ A_hi by positivity]) (by positivity)
      have h2 : A_hi * t ^ (2.4975 : ℝ) ≤ (A_low + A_hi + 1) * t ^ (2.4975 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ A_low by positivity]) (by positivity)
      exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal h1) le_rfl)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal h2) le_rfl)
    _ = _ := (mul_add _ _ _).symm


private lemma ps_unweighted_energy {R B C_ball s : ℝ}
    (hR : 1 ≤ R) (hB : 0 < B) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound σ s C_ball →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
          (∫⁻ z, ∫⁻ u, psTraceEnergy σ z t u ∂volume ∂psNormal B) ≤
            ENNReal.ofReal (C * (σ univ).toReal * t ^ (2.4975 : ℝ)) := by
  obtain ⟨M, hM, hfrost⟩ :=
    ps_global_frost (R := R) (s := s) hCb (by linarith)
  obtain ⟨D, hD, hseries⟩ :=
    ps_pair_series_bound (s := s) hM (by linarith) (by linarith)
  obtain ⟨A, hA, htrace⟩ := cs_dyadic_trace hB
  refine ⟨A * (M + D), by positivity, ?_⟩
  intro σ _ hsupp hball t ht ht'
  obtain ⟨hmass, hσ⟩ := hfrost σ hsupp hball
  let m := (σ univ).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hm₂ : m ^ 2 ≤ M * m := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hmass hm
  refine (htrace σ t ht ht').trans ?_
  calc
    ENNReal.ofReal (A * t ^ (2.4975 : ℝ)) *
        (ENNReal.ofReal (m ^ 2) + psPairSeries σ) ≤
        ENNReal.ofReal (A * t ^ (2.4975 : ℝ)) *
          (ENNReal.ofReal (M * m) + ENNReal.ofReal (D * m)) :=
      mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal hm₂) (hseries σ hσ))
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold m
      ring

private lemma ps_increment_energy {R B C_ball s : ℝ}
    (hR : 1 ≤ R) (hB : 0 < B) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound σ s C_ball →
        ∀ L t : ℝ, 1 ≤ L → 0 < t → t ≤ 1 →
          (∫⁻ p, ENNReal.ofReal (psOsc σ L t p) ∂psLaw B σ) ≤
            ENNReal.ofReal (C * (σ univ).toReal * t ^ (2.4975 : ℝ)) := by
  obtain ⟨C, hC, henergy⟩ := ps_unweighted_energy hR hB hCb hs_lo hs_hi
  refine ⟨32 * C, by positivity, ?_⟩
  intro σ _ hsupp hball L t hL ht ht'
  have hLp : 0 < L := by linarith
  have hm := (ps_osc_meas σ L t).ennreal_ofReal
  have hmeas : Measurable (fun p : (ℝ × E 4) × Z 4 2 ↦
      ENNReal.ofReal (psOsc σ L t (p.1.1, p.1.2, p.2))) :=
    hm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  haveI : SFinite (psNormal B) := by
    unfold psNormal
    infer_instance
  rw [ps_law_swap B σ hm]
  calc
    (∫⁻ x, ∫⁻ z, ENNReal.ofReal (psOsc σ L t (z.1, z.2, x))
        ∂psNormal B ∂σ) =
        ∫⁻ z, ∫⁻ x, ENNReal.ofReal (psOsc σ L t (z.1, z.2, x))
          ∂σ ∂psNormal B := by
      symm
      apply lintegral_lintegral_swap
      exact hmeas.aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal 32 *
        (∫⁻ u, psTraceEnergy σ z t u) ∂psNormal B :=
      lintegral_mono fun z ↦ ps_osc_trace σ z hLp ht
    _ = ENNReal.ofReal 32 *
        (∫⁻ z, ∫⁻ u, psTraceEnergy σ z t u ∂volume ∂psNormal B) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 32 *
        ENNReal.ofReal (C * (σ univ).toReal * t ^ (2.4975 : ℝ)) :=
      mul_le_mul' le_rfl (henergy σ hsupp hball t ht ht')
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

private lemma ps_high_scale {L T : ℝ} (hL : 1 ≤ L) (hT : 0 < T)
    (hTH : T / 16 ≤ L ^ (-(1.2 : ℝ))) (n : ℕ) :
    psScale T (n + 1) ≤ 1 ∧
    psScale T (n + 1) ^ (2.4975 : ℝ) ≤
      L ^ (-(2.997 : ℝ)) * (1 / 256 : ℝ) ^ n := by
  have hLp : 0 < L := by linarith
  have hH : L ^ (-(1.2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hp : (1 / 16 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : psScale T (n + 1) = T / 16 * (1 / 16 : ℝ) ^ n := by
    unfold psScale
    rw [pow_succ]
    ring
  have hle : psScale T (n + 1) ≤ L ^ (-(1.2 : ℝ)) * (1 / 16 : ℝ) ^ n := by
    rw [he]
    exact mul_le_mul_of_nonneg_right hTH (by positivity)
  constructor
  · exact hle.trans (mul_le_one₀ hH (by positivity) hp)
  · calc
      psScale T (n + 1) ^ (2.4975 : ℝ) ≤
          (L ^ (-(1.2 : ℝ)) * (1 / 16 : ℝ) ^ n) ^ (2.4975 : ℝ) :=
        Real.rpow_le_rpow (ps_scale_pos hT _).le hle (by norm_num)
      _ = L ^ (-(2.997 : ℝ)) * ((1 / 16 : ℝ) ^ n) ^ (2.4975 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hLp.le]
        norm_num
      _ ≤ L ^ (-(2.997 : ℝ)) * ((1 / 16 : ℝ) ^ n) ^ (2 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hp (by norm_num)
      _ = _ := by
        have h2 : ((1 / 16 : ℝ) ^ n) ^ (2 : ℝ) =
            ((1 / 16 : ℝ) ^ n) ^ (2 : ℕ) := by norm_cast
        rw [h2, ← pow_mul, Nat.mul_comm, pow_mul]
        norm_num

private lemma ps_high_rate {L T C m : ℝ} (hL : 1 ≤ L) (hT : 0 < T)
    (hTH : T / 16 ≤ L ^ (-(1.2 : ℝ))) (hC : 0 ≤ C) (hm : 0 ≤ m) (n : ℕ) :
    (393216 * (128 : ℝ) ^ n / L) *
        (C * m * psScale T (n + 1) ^ (2.4975 : ℝ)) ≤
      (393216 * C * m * L ^ (-(3.98 : ℝ))) * (1 / 2 : ℝ) ^ n := by
  have hLp : 0 < L := by linarith
  have hscale := (ps_high_scale hL hT hTH n).2
  have hpow : L ^ (-(2.997 : ℝ)) / L ≤ L ^ (-(3.98 : ℝ)) := by
    calc
      L ^ (-(2.997 : ℝ)) / L = L ^ (-(2.997 : ℝ) - 1) := by
        rw [Real.rpow_sub hLp, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  calc
    (393216 * (128 : ℝ) ^ n / L) *
        (C * m * psScale T (n + 1) ^ (2.4975 : ℝ)) ≤
        (393216 * (128 : ℝ) ^ n / L) *
          (C * m * (L ^ (-(2.997 : ℝ)) * (1 / 256 : ℝ) ^ n)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hscale (by positivity)) (by positivity)
    _ = (393216 * C * m * (L ^ (-(2.997 : ℝ)) / L)) *
        ((128 : ℝ) ^ n * (1 / 256 : ℝ) ^ n) := by ring
    _ = (393216 * C * m * (L ^ (-(2.997 : ℝ)) / L)) * (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

private lemma ps_pot_integral {B L T C₀ C₁ : ℝ} {N : ℕ}
    (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (hL : 1 ≤ L) (hT : L ^ (-(1.2 : ℝ)) ≤ T)
    (hTH : N ≠ 0 → T / 16 ≤ L ^ (-(1.2 : ℝ)))
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hbase_bd : psLaw B σ (csBaseSet σ L T) ≤
      ENNReal.ofReal (C₀ * (σ univ).toReal * L ^ (-(3.98 : ℝ))))
    (hinc : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫⁻ p, ENNReal.ofReal (psOsc σ L t p) ∂psLaw B σ) ≤
        ENNReal.ofReal (C₁ * (σ univ).toReal * t ^ (2.4975 : ℝ))) :
    (∫⁻ p, psPot σ L T N p ∂psLaw B σ) ≤
      ENNReal.ofReal ((C₀ + 786432 * C₁) *
        (σ univ).toReal * L ^ (-(3.98 : ℝ))) := by
  have hLp : 0 < L := by linarith
  have hTp : 0 < T := lt_of_lt_of_le (by positivity) hT
  let m := (σ univ).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let D₀ := C₀ * m * L ^ (-(3.98 : ℝ))
  let D₁ := 393216 * C₁ * m * L ^ (-(3.98 : ℝ))
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hD₁ : 0 ≤ D₁ := by unfold D₁; positivity
  have hbase : (∫⁻ p, psPiece σ L T 0 p ∂psLaw B σ) ≤ ENNReal.ofReal D₀ := by
    simp only [psPiece]
    rw [lintegral_indicator (cs_base_set_meas σ L T), setLIntegral_const, one_mul]
    exact hbase_bd
  have hstep (n : ℕ) (hn : n + 1 ≤ N) :
      (∫⁻ p, psPiece σ L T (n + 1) p ∂psLaw B σ) ≤
        ENNReal.ofReal (D₁ * (1 / 2 : ℝ) ^ n) := by
    have ht := hTH (by omega)
    have hs := (ps_high_scale hL hTp ht n).1
    simp only [psPiece]
    rw [lintegral_const_mul _ (ps_osc_meas σ L (psScale T (n + 1))).ennreal_ofReal]
    refine le_trans (mul_le_mul' le_rfl (hinc _ (ps_scale_pos hTp _) hs)) ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (ps_high_rate hL hTp ht hC₁.le hm n)
  have hind (n : ℕ) (hn : n ≤ N) :
      (∫⁻ p, psPot σ L T n p ∂psLaw B σ) ≤
        ENNReal.ofReal (D₀ + 2 * D₁ * (1 - (1 / 2 : ℝ) ^ n)) := by
    induction n with
    | zero =>
      simpa only [psPot, pow_zero, sub_self, mul_zero, add_zero] using hbase
    | succ n ih =>
      simp only [psPot]
      rw [lintegral_add_left (ps_pot_meas σ L T n)]
      refine le_trans (add_le_add (ih (by omega)) (hstep n hn)) ?_
      have hq := (ps_half_pow n).2
      have hn' : 0 ≤ 1 - (1 / 2 : ℝ) ^ n := sub_nonneg.mpr hq
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ]
      exact le_of_eq (by ring)
  refine le_trans (hind N le_rfl) (ENNReal.ofReal_le_ofReal ?_)
  calc
    D₀ + 2 * D₁ * (1 - (1 / 2 : ℝ) ^ N) ≤ D₀ + 2 * D₁ := by
      have hp := (ps_half_pow N).1
      nlinarith [mul_nonneg hD₁ hp.le]
    _ = (C₀ + 786432 * C₁) * (σ univ).toReal * L ^ (-(3.98 : ℝ)) := by
      unfold D₀ D₁ m
      ring

private lemma ps_majorant {R B C_ball s : ℝ}
    (hR : 1 ≤ R) (hB : 0 < B) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hinv : HasInverseMoment0994 R C_ball s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound σ s C_ball →
        ∀ L h : ℝ, 1 ≤ L → 0 < h →
          ∃ g : PSPoint → ℝ≥0∞, Measurable g ∧
            (∫⁻ p, g p ∂psLaw B σ) ≤
              ENNReal.ofReal (C * (σ univ).toReal * L ^ (-(3.98 : ℝ))) ∧
            ∀ f : Z 4 2 → ℝ, Continuous f →
              ENNReal.ofReal (L * h) < σ {y | |f y| ≤ h} →
              ∃ W : ℝ, 1 ≤ W ∧ ∀ p : PSPoint,
                (∀ᵐ y ∂σ, |f y - psForm p y| ≤ L ^ (-(1.2 : ℝ)) / (64 * W)) →
                ENNReal.ofReal W ≤ g p := by
  obtain ⟨C₀, hC₀, hbase⟩ := cs_base_bound hR hB hCb hs_lo hs_hi hinv
  obtain ⟨C₁, hC₁, hinc⟩ := ps_increment_energy hR hB hCb hs_lo hs_hi
  refine ⟨C₀ + 786432 * C₁, by positivity, ?_⟩
  intro σ _ hsupp hball L h hL hh
  have hLp : 0 < L := by linarith
  have hH : 0 < L ^ (-(1.2 : ℝ)) := by positivity
  obtain ⟨T, N, hT, hTH, he⟩ := ps_scale_choice hH hh
  refine ⟨psPot σ L T N, ps_pot_meas σ L T N, ?_, ?_⟩
  · exact ps_pot_integral σ hL hT hTH hC₀ hC₁
      (hbase σ hsupp hball L T hL hT)
      (fun t ht ht' ↦ hinc σ hsupp hball L t hL ht ht')
  · intro f hf hbad
    apply ps_witness σ hLp hH hT hf
    rw [he]
    exact ps_value_of_slab σ hf hLp hh hbad

private lemma ps_measure_dom {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (c : ℝ≥0∞) {g : X → ℝ≥0∞}
    (hg : Measurable g) (h : ∀ᵐ x ∂μ, x ∈ S → c ≤ g x) :
    c * μ S ≤ ∫⁻ x, g x ∂μ := by
  let T := {x | c ≤ g x}
  have hT : MeasurableSet T := measurableSet_le measurable_const hg
  have hST : S ≤ᵐ[μ] T := by
    filter_upwards [h] with x hx
    exact hx
  calc
    c * μ S ≤ c * μ T := mul_le_mul' le_rfl (measure_mono_ae hST)
    _ = ∫⁻ x, T.indicator (fun _ ↦ c) x ∂μ := by
      rw [lintegral_indicator hT, setLIntegral_const]
    _ ≤ ∫⁻ x, g x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem hx]
        exact hx
      · rw [Set.indicator_of_notMem hx]
        exact bot_le

/-- Centered scalar slab tail bound (exponent `-3.98`), conditional on `HasInverseMoment0994`. -/
theorem kakang_slab_bound_of_inv {R B C_ball s : ℝ}
    (hR : 1 ≤ R) (hB : 0 < B) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hinv : HasInverseMoment0994 R C_ball s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound σ s C_ball →
        ∀ L h : ℝ, 1 ≤ L → 0 < h →
          ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
            ∫⁻ w in Metric.closedBall (0 : E 4) B,
              σ {x : Z 4 2 | ENNReal.ofReal (L * h) <
                σ {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} ∂volume ∂volume ≤
          ENNReal.ofReal (C * (σ univ).toReal * L ^ (-(3.98 : ℝ))) := by
  obtain ⟨C, hC, hmaj⟩ := ps_majorant hR hB hCb hs_lo hs_hi hinv
  refine ⟨C, hC, ?_⟩
  intro σ _ hsupp hball L h hL hh
  obtain ⟨g, hg, hint, hw⟩ := hmaj σ hsupp hball L h hL hh
  refine le_trans ?_ hint
  unfold psLaw
  rw [lintegral_prod _ hg.aemeasurable]
  apply lintegral_mono
  intro φ
  have hgφ : Measurable (fun z : E 4 × Z 4 2 ↦ g (φ, z)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [lintegral_prod _ hgφ.aemeasurable]
  apply lintegral_mono
  intro w
  dsimp only
  have hgφw : Measurable (fun x : Z 4 2 ↦ g (φ, w, x)) :=
    hgφ.comp (measurable_const.prodMk measurable_id)
  rw [← one_mul (σ _)]
  refine ps_measure_dom σ _ 1 hgφw ?_
  filter_upwards with x hx
  obtain ⟨W, hW, hbound⟩ := hw (psForm (φ, w, x)) (ps_form_cont_right _) hx
  have hLp : 0 < L := by linarith
  have hWp : 0 < W := by linarith
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal W := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hW
  refine h1.trans (hbound (φ, w, x) ?_)
  filter_upwards with y
  rw [sub_self, abs_zero]
  positivity

private lemma ps_angle_interval {φ r : ℝ} (hφ : φ ∈ psAngles)
    (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ a b : ℝ, Set.Icc a b ⊆ psAngles ∧ b - a = r ∧
      ∀ ψ ∈ Set.Icc a b, |ψ - φ| ≤ r := by
  have hφ₀ : 0 ≤ φ := hφ.1
  have hφ₁ : φ ≤ 2 * Real.pi := hφ.2
  by_cases h : φ + r ≤ 2 * Real.pi
  · refine ⟨φ, φ + r, Set.Icc_subset_Icc hφ₀ h, by ring, ?_⟩
    intro ψ hψ
    exact abs_le.mpr ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  · have hleft : 0 ≤ φ - r := by linarith [Real.pi_gt_three]
    refine ⟨φ - r, φ, Set.Icc_subset_Icc hleft hφ₁, by ring, ?_⟩
    intro ψ hψ
    exact abs_le.mpr ⟨by linarith [hψ.1], by linarith [hψ.2]⟩

private lemma ps_arc_integral {H D W φ : ℝ} (hH : 0 < H) (hH' : H ≤ 1)
    (hD : 1 ≤ D) (hW : 1 ≤ W) (hφ : φ ∈ psAngles)
    (g : ℝ → ℝ≥0∞)
    (hg : ∀ ψ ∈ psAngles, |ψ - φ| ≤ H / (64 * D * W) → ENNReal.ofReal W ≤ g ψ) :
    ENNReal.ofReal (H / (64 * D)) ≤ ∫⁻ ψ in psAngles, g ψ := by
  have hDp : 0 < D := by linarith
  have hWp : 0 < W := by linarith
  have hr : 0 < H / (64 * D * W) := by positivity
  have hr' : H / (64 * D * W) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have hdw : 1 ≤ D * W := one_le_mul_of_one_le_of_one_le hD hW
    nlinarith
  obtain ⟨a, b, hab, he, hclose⟩ := ps_angle_interval hφ hr hr'
  calc
    ENNReal.ofReal (H / (64 * D)) =
        ∫⁻ _ψ in Set.Icc a b, ENNReal.ofReal W := by
      rw [setLIntegral_const, Real.volume_Icc, he, ← ENNReal.ofReal_mul hWp.le]
      congr 1
      field_simp
    _ ≤ ∫⁻ ψ in Set.Icc a b, g ψ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ψ hψ
      exact hg ψ (hab hψ) (hclose ψ hψ)
    _ ≤ ∫⁻ ψ in psAngles, g ψ :=
      lintegral_mono' (Measure.restrict_mono hab le_rfl) le_rfl

private abbrev PSMat := Fin 2 → Fin 4 → ℝ

private def psW (A : PSMat) (φ : ℝ) : E 4 :=
  WithLp.toLp 2 fun j ↦ A 0 j * Real.cos φ + A 1 j * Real.sin φ

private lemma ps_w_apply (A : PSMat) (φ : ℝ) (j : Fin 4) :
    psW A φ j = A 0 j * Real.cos φ + A 1 j * Real.sin φ := rfl

private lemma ps_w_cont :
    Continuous (fun q : PSMat × ℝ ↦ psW q.1 q.2) := by
  unfold psW
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have hc (i : Fin 2) : Continuous (fun q : PSMat × ℝ ↦ q.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  exact ((hc 0).mul (Real.continuous_cos.comp continuous_snd)).add
    ((hc 1).mul (Real.continuous_sin.comp continuous_snd))

private lemma ps_w_meas_left (φ : ℝ) :
    Measurable (fun A : PSMat ↦ psW A φ) := by
  have hc : Continuous (fun A : PSMat ↦ (A, φ)) :=
    continuous_id.prodMk continuous_const
  exact (ps_w_cont.comp hc).measurable

private lemma ps_w_meas_right (A : PSMat) :
    Measurable (psW A) := by
  have hc : Continuous (fun φ : ℝ ↦ (A, φ)) :=
    continuous_const.prodMk continuous_id
  exact (ps_w_cont.comp hc).measurable

private lemma ps_coord {n : ℕ} (v : E n) (i : Fin n) :
    |v i| ≤ ‖v‖ := by
  have h : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j ↦ (v j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq h (norm_nonneg _)

private lemma ps_box_ball {b : ℝ} (hb : 0 ≤ b) :
    {A : PSMat | ∀ i j, |A i j| ≤ b} = Metric.closedBall (0 : PSMat) b := by
  ext A
  simp only [Set.mem_setOf_eq, mem_closedBall_zero_iff,
    pi_norm_le_iff_of_nonneg hb, Real.norm_eq_abs]

private lemma ps_w_bound {b : ℝ} (hb : 0 ≤ b) {A : PSMat}
    (hA : A ∈ Metric.closedBall (0 : PSMat) b) (φ : ℝ) :
    psW A φ ∈ Metric.closedBall (0 : E 4) (4 * b) := by
  have ha : ∀ i j, |A i j| ≤ b := by
    rw [← ps_box_ball hb] at hA
    exact hA
  have hc (j : Fin 4) : |psW A φ j| ≤ 2 * b := by
    rw [ps_w_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₀ := mul_le_mul (ha 0 j) (Real.abs_cos_le_one φ) (abs_nonneg _) hb
    have h₁ := mul_le_mul (ha 1 j) (Real.abs_sin_le_one φ) (abs_nonneg _) hb
    linarith
  have hs : ‖psW A φ‖ ^ 2 ≤ (4 * b) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ j, (psW A φ j) ^ 2 ≤ ∑ _j : Fin 4, (2 * b) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h := pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
        rwa [sq_abs] at h
      _ = (4 * b) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        <;> ring
  exact mem_closedBall_zero_iff.mpr
    ((le_abs_self _).trans (abs_le_of_sq_le_sq hs (by positivity)))

private lemma ps_dir_eval (φ : ℝ) (v : E 2) :
    inner ℝ (unitDir2 φ) v = Real.cos φ * v 0 + Real.sin φ * v 1 := by
  simp [PiLp.inner_apply, Real.inner_apply, unitDir2, Fin.sum_univ_two]
  <;> ring

private lemma ps_mat_eval (A : Mat 4 2) (v : E 4) (i : Fin 2) :
    Matrix.toEuclideanLin A v i = ∑ j, A i j * v j := rfl

private lemma ps_transpose_inner (A : Mat 4 2) (φ : ℝ) (v : E 4) :
    inner ℝ (unitDir2 φ) (Matrix.toEuclideanLin A v) =
      inner ℝ (psW A φ) v := by
  rw [ps_dir_eval, ps_mat_eval, ps_mat_eval, PiLp.inner_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.inner_apply]
  change Real.cos φ * (A 0 j * v j) + Real.sin φ * (A 1 j * v j) =
    (A 0 j * Real.cos φ + A 1 j * Real.sin φ) * v j
  ring

private lemma ps_form_PA (A : Mat 4 2) (φ : ℝ) (x y : Z 4 2) :
    psForm (φ, psW A φ, x) y = inner ℝ (unitDir2 φ) (PA A (y - x)) := by
  change inner ℝ (unitDir2 φ) (y - x).2 -
    inner ℝ (psW A φ) (y - x).1 =
      inner ℝ (unitDir2 φ) ((y - x).2 - Matrix.toEuclideanLin A (y - x).1)
  rw [inner_sub_right, ps_transpose_inner]

private lemma ps_PA_coord {R b : ℝ} (hR : 1 ≤ R) (hb : 0 < b)
    {A : Mat 4 2} (hA : A ∈ box 4 2 b)
    {x y : Z 4 2} (hx : x ∈ Metric.closedBall (0 : Z 4 2) R)
    (hy : y ∈ Metric.closedBall (0 : Z 4 2) R) (i : Fin 2) :
    |PA A (y - x) i| ≤ 2 * R + 4 * (b * (2 * R)) := by
  have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
  have hz : ‖y - x‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  have hz' : max ‖(y - x).1‖ ‖(y - x).2‖ ≤ 2 * R := hz
  have h₁ : ‖(y - x).1‖ ≤ 2 * R := (le_max_left _ _).trans hz'
  have h₂ : ‖(y - x).2‖ ≤ 2 * R := (le_max_right _ _).trans hz'
  have hm : |Matrix.toEuclideanLin A (y - x).1 i| ≤ 4 * (b * (2 * R)) := by
    rw [ps_mat_eval]
    calc
      |∑ j, A i j * (y - x).1 j| ≤ ∑ j, |A i j * (y - x).1 j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 4, b * (2 * R) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hA i j) ((ps_coord _ j).trans h₁) (abs_nonneg _) hb.le
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  change |(y - x).2 i - Matrix.toEuclideanLin A (y - x).1 i| ≤ _
  exact (abs_sub _ _).trans (add_le_add ((ps_coord _ i).trans h₂) hm)

private lemma ps_cos_dist (φ ψ : ℝ) :
    |Real.cos φ - Real.cos ψ| ≤ |φ - ψ| := by
  first
  | exact Real.abs_cos_sub_cos_le φ ψ
  | simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul φ ψ
  | rw [Real.cos_sub_cos]
    simp only [abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h := Real.abs_sin_le_abs ((φ - ψ) / 2)
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
    have h' := mul_le_mul (Real.abs_sin_le_one ((φ + ψ) / 2)) h
      (abs_nonneg _) zero_le_one
    nlinarith

private lemma ps_sin_dist (φ ψ : ℝ) :
    |Real.sin φ - Real.sin ψ| ≤ |φ - ψ| := by
  first
  | exact Real.abs_sin_sub_sin_le φ ψ
  | simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul φ ψ
  | rw [Real.sin_sub_sin]
    simp only [abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h := Real.abs_sin_le_abs ((φ - ψ) / 2)
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
    have h' := mul_le_mul (Real.abs_cos_le_one ((φ + ψ) / 2)) h
      (abs_nonneg _) zero_le_one
    nlinarith

private lemma ps_chart_close {R b : ℝ} (hR : 1 ≤ R) (hb : 0 < b)
    {A : Mat 4 2} (hA : A ∈ box 4 2 b) (φ ψ : ℝ)
    {x y : Z 4 2} (hx : x ∈ Metric.closedBall (0 : Z 4 2) R)
    (hy : y ∈ Metric.closedBall (0 : Z 4 2) R) :
    |inner ℝ (unitDir2 φ) (PA A (y - x)) - psForm (ψ, psW A ψ, x) y| ≤
      2 * (2 * R + 4 * (b * (2 * R))) * |ψ - φ| := by
  rw [ps_form_PA, ps_dir_eval, ps_dir_eval]
  let v := PA A (y - x)
  let M := 2 * R + 4 * (b * (2 * R))
  have hv (i : Fin 2) : |v i| ≤ M := ps_PA_coord hR hb hA hx hy i
  have h₀ := mul_le_mul (ps_cos_dist φ ψ) (hv 0) (abs_nonneg _) (abs_nonneg _)
  have h₁ := mul_le_mul (ps_sin_dist φ ψ) (hv 1) (abs_nonneg _) (abs_nonneg _)
  calc
    |Real.cos φ * v 0 + Real.sin φ * v 1 -
        (Real.cos ψ * v 0 + Real.sin ψ * v 1)| =
        |(Real.cos φ - Real.cos ψ) * v 0 + (Real.sin φ - Real.sin ψ) * v 1| := by
      congr 1
      ring
    _ ≤ |(Real.cos φ - Real.cos ψ) * v 0| +
        |(Real.sin φ - Real.sin ψ) * v 1| := abs_add_le _ _
    _ ≤ |φ - ψ| * M + |φ - ψ| * M := by
      rw [abs_mul, abs_mul]
      exact add_le_add h₀ h₁
    _ = 2 * (2 * R + 4 * (b * (2 * R))) * |ψ - φ| := by
      rw [abs_sub_comm]
      unfold M
      ring

private def psLift (φ : ℝ) (u : E 4) : PSMat :=
  fun i j ↦ if i = 0 then Real.cos φ * u j else Real.sin φ * u j

private lemma ps_lift_bound (φ : ℝ) {u : E 4}
    (hu : u ∈ Metric.closedBall (0 : E 4) 1) :
    ‖psLift φ u‖ ≤ 1 := by
  have hu' : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  apply mem_closedBall_zero_iff.mp
  rw [← ps_box_ball zero_le_one]
  intro i j
  have hj := (ps_coord u j).trans hu'
  unfold psLift
  split
  · rw [abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one φ) (abs_nonneg _) hj
  · rw [abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one φ) (abs_nonneg _) hj

private lemma ps_lift_shift (φ : ℝ) (A : PSMat) (u : E 4) :
    psW (-psLift φ u + A) φ + u = psW A φ := by
  ext j
  change (-(Real.cos φ * u j) + A 0 j) * Real.cos φ +
    (-(Real.sin φ * u j) + A 1 j) * Real.sin φ + u j =
      A 0 j * Real.cos φ + A 1 j * Real.sin φ
  linear_combination -(u j) * Real.sin_sq_add_cos_sq φ

private lemma ps_add_integral {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [μ.IsAddHaarMeasure] (a : X)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (a + x) ∂μ) = ∫⁻ x, f x ∂μ := by
  first
  | exact lintegral_add_left_eq_self f a
  | exact lintegral_add_left_eq_self f a μ
  | exact lintegral_add_left_eq_self μ f a
  | have hp : MeasurePreserving (fun x ↦ a + x) μ μ :=
      measurePreserving_add_left μ a
    rw [← lintegral_map hf hp.measurable, hp.map_eq]

private lemma ps_shift_integral (b φ : ℝ) (f : E 4 → ℝ≥0∞)
    (hf : Measurable f) {u : E 4}
    (hu : u ∈ Metric.closedBall (0 : E 4) 1) :
    (∫⁻ A in Metric.closedBall (0 : PSMat) b, f (psW A φ)) ≤
      ∫⁻ A in Metric.closedBall (0 : PSMat) (b + 1), f (psW A φ + u) := by
  let S := Metric.closedBall (0 : PSMat) b
  let Q := Metric.closedBall (0 : PSMat) (b + 1)
  let F : PSMat → ℝ≥0∞ := fun A ↦ f (psW A φ + u)
  have hS : MeasurableSet S := (isCompact_closedBall _ _).measurableSet
  have hQ : MeasurableSet Q := (isCompact_closedBall _ _).measurableSet
  have hF : Measurable F :=
    hf.comp ((ps_w_meas_left φ).add measurable_const)
  calc
    (∫⁻ A in S, f (psW A φ)) =
        ∫⁻ A, S.indicator (fun A ↦ f (psW A φ)) A := by
      rw [lintegral_indicator hS]
    _ ≤ ∫⁻ A, Q.indicator F (-psLift φ u + A) := by
      apply lintegral_mono
      intro A
      by_cases hA : A ∈ S
      · have hA' : ‖A‖ ≤ b := mem_closedBall_zero_iff.mp hA
        have hmem : -psLift φ u + A ∈ Q := by
          apply mem_closedBall_zero_iff.mpr
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg]
          linarith [ps_lift_bound φ hu]
        have e₁ : S.indicator (fun A ↦ f (psW A φ)) A = f (psW A φ) :=
          Set.indicator_of_mem hA _
        have e₂ : Q.indicator F (-psLift φ u + A) = f (psW A φ) := by
          rw [Set.indicator_of_mem hmem]
          unfold F
          rw [ps_lift_shift]
        exact e₁.le.trans e₂.ge
      · rw [Set.indicator_of_notMem hA]
        exact bot_le
    _ = ∫⁻ A, Q.indicator F A :=
      ps_add_integral volume _ _ (hF.indicator hQ)
    _ = ∫⁻ A in Q, F A := lintegral_indicator hQ F

private lemma ps_average_aux (b φ : ℝ) (f : E 4 → ℝ≥0∞)
    (hf : Measurable f) :
    volume (Metric.closedBall (0 : E 4) 1) *
        (∫⁻ A in Metric.closedBall (0 : PSMat) b, f (psW A φ)) ≤
      volume (Metric.closedBall (0 : PSMat) (b + 1)) *
        ∫⁻ u, f u := by
  let U := Metric.closedBall (0 : E 4) 1
  let S := Metric.closedBall (0 : PSMat) b
  let Q := Metric.closedBall (0 : PSMat) (b + 1)
  have hU : MeasurableSet U := (isCompact_closedBall _ _).measurableSet
  have hm : Measurable (fun q : E 4 × PSMat ↦ f (psW q.2 φ + q.1)) :=
    hf.comp (((ps_w_meas_left φ).comp measurable_snd).add measurable_fst)
  calc
    volume U * (∫⁻ A in S, f (psW A φ)) =
        ∫⁻ _u in U, ∫⁻ A in S, f (psW A φ) := by
      rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ u in U, ∫⁻ A in Q, f (psW A φ + u) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with u hu
      exact ps_shift_integral b φ f hf hu
    _ = ∫⁻ A in Q, ∫⁻ u in U, f (psW A φ + u) := by
      apply lintegral_lintegral_swap
      exact hm.aemeasurable
    _ ≤ ∫⁻ _A in Q, ∫⁻ u, f u := by
      apply lintegral_mono
      intro A
      calc
        (∫⁻ u in U, f (psW A φ + u)) ≤ ∫⁻ u, f (psW A φ + u) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ∫⁻ u, f u := ps_add_integral volume _ f hf
    _ = volume Q * ∫⁻ u, f u := by
      rw [setLIntegral_const, mul_comm]

private lemma ps_average {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (φ : ℝ) (f : E 4 → ℝ≥0∞), Measurable f →
      (∫⁻ A in Metric.closedBall (0 : PSMat) b, f (psW A φ)) ≤
        ENNReal.ofReal K * ∫⁻ w in Metric.closedBall (0 : E 4) (4 * b), f w := by
  let V := volume (Metric.closedBall (0 : E 4) 1)
  let M := volume (Metric.closedBall (0 : PSMat) (b + 1))
  have hv0 : V ≠ 0 :=
    (Metric.measure_closedBall_pos volume (0 : E 4) one_pos).ne'
  have hvt : V ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hmt : M ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hkt : V⁻¹ * M ≠ ⊤ :=
    ENNReal.mul_ne_top (by simpa using hv0) hmt
  refine ⟨(V⁻¹ * M).toReal + 1, by positivity, ?_⟩
  intro φ f hf
  let S := Metric.closedBall (0 : PSMat) b
  let T := Metric.closedBall (0 : E 4) (4 * b)
  let F := T.indicator f
  have hS : MeasurableSet S := (isCompact_closedBall _ _).measurableSet
  have hT : MeasurableSet T := (isCompact_closedBall _ _).measurableSet
  have hF : Measurable F := hf.indicator hT
  have he : (∫⁻ A in S, f (psW A φ)) = ∫⁻ A in S, F (psW A φ) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hS] with A hA
    exact (Set.indicator_of_mem (ps_w_bound hb.le hA φ) f).symm
  have hk : V⁻¹ * M ≤ ENNReal.ofReal ((V⁻¹ * M).toReal + 1) := by
    calc
      V⁻¹ * M = ENNReal.ofReal (V⁻¹ * M).toReal :=
        (ENNReal.ofReal_toReal hkt).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  calc
    (∫⁻ A in S, f (psW A φ)) = ∫⁻ A in S, F (psW A φ) := he
    _ = V⁻¹ * (V * ∫⁻ A in S, F (psW A φ)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hv0 hvt, one_mul]
    _ ≤ V⁻¹ * (M * ∫⁻ w, F w) :=
      mul_le_mul' le_rfl (ps_average_aux b φ F hF)
    _ = V⁻¹ * M * ∫⁻ w in T, f w := by
      unfold F
      rw [lintegral_indicator hT, mul_assoc]
    _ ≤ _ := mul_le_mul' hk le_rfl

set_option maxHeartbeats 800000 in
private lemma ps_chart {R b : ℝ} (hR : 1 ≤ R) (hb : 0 < b) :
    ∃ B D K : ℝ, 0 < B ∧ 1 ≤ D ∧ 0 < K ∧
      ∃ w : Mat 4 2 → ℝ → E 4,
        (∀ A, Measurable (w A)) ∧
        (∀ A ∈ box 4 2 b, ∀ φ ψ : ℝ,
          ∀ x ∈ Metric.closedBall (0 : Z 4 2) R,
          ∀ y ∈ Metric.closedBall (0 : Z 4 2) R,
            |inner ℝ (unitDir2 φ) (PA A (y - x)) -
              psForm (ψ, w A ψ, x) y| ≤ D * |ψ - φ|) ∧
        (∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ] (g : PSPoint → ℝ≥0∞),
          Measurable g →
          (∫⁻ A in box 4 2 b, ∫⁻ x, ∫⁻ ψ in psAngles,
            g (ψ, w A ψ, x) ∂volume ∂σ ∂volume) ≤
            ENNReal.ofReal K * ∫⁻ p, g p ∂psLaw B σ) := by
  obtain ⟨K, hK, havg⟩ := ps_average hb
  have hRp : 0 < R := by linarith
  have hD : 1 ≤ 2 * (2 * R + 4 * (b * (2 * R))) := by
    have h : 0 < b * (2 * R) := by positivity
    linarith
  refine ⟨4 * b, 2 * (2 * R + 4 * (b * (2 * R))), K,
    by positivity, hD, hK, fun A ↦ psW A, ?_, ?_, ?_⟩
  · intro A
    exact ps_w_meas_right A
  · intro A hA φ ψ x hx y hy
    exact ps_chart_close hR hb hA φ ψ hx hy
  · intro σ _ g hg
    let F : ℝ × E 4 → ℝ≥0∞ := fun q ↦ ∫⁻ x, g (q.1, q.2, x) ∂σ
    have hF : Measurable F := by
      have hm : Measurable (fun q : (ℝ × E 4) × Z 4 2 ↦
          g (q.1.1, q.1.2, q.2)) :=
        hg.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact hm.lintegral_prod_right'
    have hm : Measurable (fun q : PSMat × ℝ ↦ F (q.2, psW q.1 q.2)) :=
      hF.comp (measurable_snd.prodMk ps_w_cont.measurable)
    change (∫⁻ A in {A : PSMat | ∀ i j, |A i j| ≤ b},
        ∫⁻ x, ∫⁻ ψ in psAngles, g (ψ, psW A ψ, x) ∂volume ∂σ ∂volume) ≤ _
    rw [ps_box_ball hb.le]
    let S := Metric.closedBall (0 : PSMat) b
    calc
      (∫⁻ A in S, ∫⁻ x, ∫⁻ ψ in psAngles,
          g (ψ, psW A ψ, x) ∂volume ∂σ ∂volume) =
          ∫⁻ A in S, ∫⁻ ψ in psAngles, F (ψ, psW A ψ) := by
        apply lintegral_congr_ae
        filter_upwards with A
        have hA : Measurable (fun q : Z 4 2 × ℝ ↦ g (q.2, psW A q.2, q.1)) :=
          hg.comp (measurable_snd.prodMk
            (((ps_w_meas_right A).comp measurable_snd).prodMk measurable_fst))
        unfold F
        apply lintegral_lintegral_swap
        exact hA.aemeasurable
      _ = ∫⁻ ψ in psAngles, ∫⁻ A in S, F (ψ, psW A ψ) := by
        apply lintegral_lintegral_swap
        exact hm.aemeasurable
      _ ≤ ENNReal.ofReal K * ∫⁻ p, g p ∂psLaw (4 * b) σ := by
        unfold psLaw
        rw [lintegral_prod _ hg.aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro ψ
        dsimp only
        have hgψ : Measurable (fun z : E 4 × Z 4 2 ↦ g (ψ, z)) :=
          hg.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_prod _ hgψ.aemeasurable]
        exact havg ψ (fun w ↦ F (ψ, w))
          (hF.comp (measurable_const.prodMk measurable_id))

private lemma ps_box_meas (b : ℝ) : MeasurableSet (box 4 2 b) := by
  change MeasurableSet {A : Fin 2 → Fin 4 → ℝ | ∀ i j, |A i j| ≤ b}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    (isClosed_le (((continuous_apply j).comp (continuous_apply i)).abs)
      continuous_const).measurableSet

private lemma ps_PA_cont (A : Mat 4 2) (φ : ℝ) (x : Z 4 2) :
    Continuous (fun y : Z 4 2 ↦ inner ℝ (unitDir2 φ) (PA A (y - x))) := by
  have hlin : Continuous (Matrix.toEuclideanLin A) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  unfold PA
  fun_prop


private lemma ps_union_rate {D K C m L : ℝ}
    (hD : 1 ≤ D) (hK : 0 < K) (hC : 0 < C) (hm : 0 ≤ m) (hL : 1 ≤ L) :
    (64 * D / L ^ (-(1.2 : ℝ))) *
        (K * (C * m * L ^ (-(3.98 : ℝ)))) ≤
      (64 * D * K * C) * m * L ^ (-(2.77 : ℝ)) := by
  have hLp : 0 < L := by linarith
  have hDp : 0 < D := by linarith
  calc
    (64 * D / L ^ (-(1.2 : ℝ))) *
        (K * (C * m * L ^ (-(3.98 : ℝ)))) =
        (64 * D * K * C) * m *
          (L ^ (-(3.98 : ℝ)) / L ^ (-(1.2 : ℝ))) := by ring
    _ = (64 * D * K * C) * m *
          L ^ (-(3.98 : ℝ) - -(1.2 : ℝ)) := by
      rw [Real.rpow_sub hLp]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

/-- Centered angular union bound (exponent `-2.77`), conditional on `HasInverseMoment0994`. -/
theorem kakang_angle_union_of_inv {R b C_ball s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hCb : 0 < C_ball)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hinv : HasInverseMoment0994 R C_ball s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
        σ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        HasBallBound σ s C_ball →
        ∀ L h : ℝ, 1 ≤ L → 0 < h →
          ∫⁻ A in box 4 2 b,
            σ {x : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (L * h) <
                σ {y : Z 4 2 | |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h}} ∂volume ≤
          ENNReal.ofReal (C * (σ univ).toReal * L ^ (-(2.77 : ℝ))) := by
  obtain ⟨B, D, K, hB, hD, hK, w, hw, hclose, havg⟩ := ps_chart hR hb
  obtain ⟨C, hC, hmaj⟩ := ps_majorant hR hB hCb hs_lo hs_hi hinv
  have hDp : 0 < D := by linarith
  refine ⟨64 * D * K * C, by positivity, ?_⟩
  intro σ _ hsupp hball L h hL hh
  obtain ⟨g, hg, hint, hwit⟩ := hmaj σ hsupp hball L h hL hh
  have hLp : 0 < L := by linarith
  let H := L ^ (-(1.2 : ℝ))
  have hH : 0 < H := by unfold H; positivity
  have hH' : H ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have haes : ∀ᵐ x ∂σ, x ∈ Metric.closedBall (0 : Z 4 2) R := by
    exact ae_iff.mpr hsupp
  let S : Mat 4 2 → Set (Z 4 2) := fun A ↦
    {x | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (L * h) <
        σ {y | |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h}}
  have hpoint (A : Mat 4 2) (hA : A ∈ box 4 2 b) :
      ENNReal.ofReal (H / (64 * D)) * σ (S A) ≤
        ∫⁻ x, ∫⁻ ψ in psAngles, g (ψ, w A ψ, x) ∂volume ∂σ := by
    have hm : Measurable (fun z : Z 4 2 × ℝ ↦ g (z.2, w A z.2, z.1)) :=
      hg.comp (measurable_snd.prodMk (((hw A).comp measurable_snd).prodMk measurable_fst))
    have hm' : Measurable (fun x : Z 4 2 ↦
        ∫⁻ ψ in psAngles, g (ψ, w A ψ, x) ∂volume) := by
      first
      | exact hm.lintegral_prod_right
      | exact hm.lintegral_prod_right'
    refine ps_measure_dom σ (S A) _ hm' ?_
    filter_upwards [haes] with x hx
    rintro ⟨φ, hφ, hbad⟩
    obtain ⟨W, hW, hbound⟩ := hwit
      (fun y ↦ inner ℝ (unitDir2 φ) (PA A (y - x))) (ps_PA_cont A φ x) hbad
    have hWp : 0 < W := by linarith
    refine ps_arc_integral hH hH' hD hW hφ (fun ψ ↦ g (ψ, w A ψ, x)) ?_
    intro ψ _ hψ
    refine hbound (ψ, w A ψ, x) ?_
    filter_upwards [haes] with y hy
    calc
      |inner ℝ (unitDir2 φ) (PA A (y - x)) - psForm (ψ, w A ψ, x) y| ≤
          D * |ψ - φ| := hclose A hA φ ψ x hx y hy
      _ ≤ D * (H / (64 * D * W)) := mul_le_mul_of_nonneg_left hψ hDp.le
      _ = H / (64 * W) := by field_simp
  have htotal :
      (∫⁻ A in box 4 2 b, σ (S A)) ≤
        ENNReal.ofReal (64 * D / H) *
          (∫⁻ A in box 4 2 b, ∫⁻ x, ∫⁻ ψ in psAngles,
            g (ψ, w A ψ, x) ∂volume ∂σ ∂volume) := by
    have hc : ENNReal.ofReal (64 * D / H) * ENNReal.ofReal (H / (64 * D)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have he : 64 * D / H * (H / (64 * D)) = 1 := by field_simp
      rw [he, ENNReal.ofReal_one]
    have haux :
        (∫⁻ A in box 4 2 b, σ (S A)) ≤
          ∫⁻ A in box 4 2 b, ENNReal.ofReal (64 * D / H) *
            (∫⁻ x, ∫⁻ ψ in psAngles, g (ψ, w A ψ, x) ∂volume ∂σ) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (ps_box_meas b)] with A hA
      calc
        σ (S A) = ENNReal.ofReal (64 * D / H) *
            (ENNReal.ofReal (H / (64 * D)) * σ (S A)) := by
          rw [← mul_assoc, hc, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl (hpoint A hA)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at haux
    exact haux
  change (∫⁻ A in box 4 2 b, σ (S A)) ≤ _
  refine le_trans htotal ?_
  refine le_trans (mul_le_mul' le_rfl (havg σ g hg)) ?_
  refine le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hint)) ?_
  rw [← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (ps_union_rate hD hK hC ENNReal.toReal_nonneg hL)

/-! ### Rescaled scale-invariant versions -/

private def csRescaleEquiv (x₀ : Z 4 2) {l : ℝ} (hl : 0 < l) : Z 4 2 ≃ᵐ Z 4 2 where
  toFun y := l⁻¹ • (y - x₀)
  invFun y' := x₀ + l • y'
  left_inv y := by simp [smul_smul, mul_inv_cancel₀ hl.ne']
  right_inv y' := by simp [smul_smul, inv_mul_cancel₀ hl.ne']
  measurable_toFun := by
    change Measurable (fun y : E 4 × E 2 ↦ (l⁻¹ • (y.1 - x₀.1), l⁻¹ • (y.2 - x₀.2)))
    have h1 : Continuous (fun y : E 4 × E 2 ↦ l⁻¹ • (y.1 - x₀.1)) :=
      (continuous_fst.sub continuous_const).const_smul l⁻¹
    have h2 : Continuous (fun y : E 4 × E 2 ↦ l⁻¹ • (y.2 - x₀.2)) :=
      (continuous_snd.sub continuous_const).const_smul l⁻¹
    exact (h1.prodMk h2).measurable
  measurable_invFun := by
    change Measurable (fun y' : E 4 × E 2 ↦ (x₀.1 + l • y'.1, x₀.2 + l • y'.2))
    have h1 : Continuous (fun y' : E 4 × E 2 ↦ x₀.1 + l • y'.1) :=
      continuous_const.add (continuous_fst.const_smul l)
    have h2 : Continuous (fun y' : E 4 × E 2 ↦ x₀.2 + l • y'.2) :=
      continuous_const.add (continuous_snd.const_smul l)
    exact (h1.prodMk h2).measurable

private lemma cs_map_equiv_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (e : X ≃ᵐ Y) (S : Set Y) :
    μ.map e S = μ (e ⁻¹' S) := by
  have h1 : μ.map e S = μ.map e (toMeasurable (μ.map e) S) :=
    (measure_toMeasurable S).symm
  have hle1 : μ (e ⁻¹' S) ≤ μ.map e S := by
    rw [h1, Measure.map_apply e.measurable (measurableSet_toMeasurable _ _)]
    exact measure_mono (Set.preimage_mono (subset_toMeasurable _ _))
  have hle2 : μ.map e S ≤ μ (e ⁻¹' S) := by
    let T := e.symm ⁻¹' (toMeasurable μ (e ⁻¹' S))
    have hT : MeasurableSet T := (measurableSet_toMeasurable _ _).preimage e.symm.measurable
    have hST : S ⊆ T := by
      intro y hy
      change e.symm y ∈ toMeasurable μ (e ⁻¹' S)
      exact subset_toMeasurable _ _ (by simp [hy])
    have hpre : e ⁻¹' T = toMeasurable μ (e ⁻¹' S) := by
      ext x; simp [T]
    calc
      μ.map e S ≤ μ.map e T := measure_mono hST
      _ = μ (e ⁻¹' T) := Measure.map_apply e.measurable hT
      _ = μ (toMeasurable μ (e ⁻¹' S)) := by rw [hpre]
      _ = μ (e ⁻¹' S) := measure_toMeasurable _
  exact le_antisymm hle2 hle1

private lemma cs_rescaled_measure_props (x₀ : Z 4 2) {l s K : ℝ} (hl : 0 < l)
    (σ : Measure (Z 4 2)) [IsFiniteMeasure σ]
    (hsupp : σ (Metric.closedBall x₀ l)ᶜ = 0) (hfrost : Frost σ s K) :
    let e := csRescaleEquiv x₀ hl
    let σ' : Measure (Z 4 2) := ENNReal.ofReal (l ^ (-s)) • σ.map e
    IsFiniteMeasure σ' ∧
    σ' (Metric.closedBall (0 : Z 4 2) 1)ᶜ = 0 ∧
    HasBallBound σ' s K ∧
    (σ' univ).toReal = l ^ (-s) * (σ univ).toReal := by
  intro e σ'
  have hls_pos : 0 < l ^ (-s) := Real.rpow_pos_of_pos hl _
  have hfin : IsFiniteMeasure σ' := by
    constructor
    change ENNReal.ofReal (l ^ (-s)) * σ.map e univ < ⊤
    rw [cs_map_equiv_apply, Set.preimage_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ univ)
  have hsupp' : σ' (Metric.closedBall (0 : Z 4 2) 1)ᶜ = 0 := by
    change ENNReal.ofReal (l ^ (-s)) * σ.map e (Metric.closedBall (0 : Z 4 2) 1)ᶜ = 0
    rw [cs_map_equiv_apply]
    have hpre : e ⁻¹' (Metric.closedBall (0 : Z 4 2) 1)ᶜ = (Metric.closedBall x₀ l)ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff, mem_closedBall_zero_iff,
        Metric.mem_closedBall, dist_eq_norm, sub_zero, e, csRescaleEquiv, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
      rw [inv_mul_le_iff₀ hl, mul_one]
    rw [hpre, hsupp, mul_zero]
  have hball' : HasBallBound σ' s K := by
    intro x' r hr _
    change ENNReal.ofReal (l ^ (-s)) * σ.map e (Metric.closedBall x' r) ≤
      ENNReal.ofReal (K * r ^ s)
    rw [cs_map_equiv_apply]
    have hpre : e ⁻¹' Metric.closedBall x' r = Metric.closedBall (x₀ + l • x') (l * r) := by
      ext y
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, e, csRescaleEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      have hdiff : l⁻¹ • (y - x₀) - x' = l⁻¹ • (y - (x₀ + l • x')) := by
        rw [sub_add_eq_sub_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
        rw [smul_sub]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl), inv_mul_le_iff₀ hl]
    rw [hpre]
    refine le_trans (mul_le_mul' le_rfl (hfrost (x₀ + l • x') (l * r) (mul_pos hl hr))) ?_
    rw [← ENNReal.ofReal_mul hls_pos.le, Real.mul_rpow hl.le hr.le]
    apply ENNReal.ofReal_le_ofReal
    have hcancel : l ^ (-s) * l ^ s = 1 := by
      rw [← Real.rpow_add hl, neg_add_cancel, Real.rpow_zero]
    exact le_of_eq (calc
      l ^ (-s) * (K * (l ^ s * r ^ s)) = (l ^ (-s) * l ^ s) * (K * r ^ s) := by ring
      _ = K * r ^ s := by rw [hcancel, one_mul])
  have hmass' : (σ' univ).toReal = l ^ (-s) * (σ univ).toReal := by
    change (ENNReal.ofReal (l ^ (-s)) * σ.map e univ).toReal = _
    rw [cs_map_equiv_apply, Set.preimage_univ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hls_pos.le]
  exact ⟨hfin, hsupp', hball', hmass'⟩

/-- Scale-invariant rescaled centered scalar slab tail bound (exponent `-3.98`). -/
theorem kakang_slab_bound_rescaled_of_inv {B K s : ℝ}
    (hB : 0 < B) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hinv : HasInverseMoment0994 1 K s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Z 4 2) (l : ℝ), 0 < l →
        ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
          σ (Metric.closedBall x₀ l)ᶜ = 0 →
          Frost σ s K →
          ∀ L h : ℝ, 1 ≤ L → 0 < h →
            ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ∫⁻ w in Metric.closedBall (0 : E 4) B,
                σ {x : Z 4 2 | ENNReal.ofReal (L * l ^ (s - 1) * h) <
                  σ {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} ∂volume ∂volume ≤
            ENNReal.ofReal (C * (σ univ).toReal * L ^ (-(3.98 : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := kakang_slab_bound_of_inv le_rfl hB hK hs_lo hs_hi hinv
  refine ⟨C, hC, ?_⟩
  intro x₀ l hl σ _ hsupp hfrost L h hL hh
  let e := csRescaleEquiv x₀ hl
  let σ' : Measure (Z 4 2) := ENNReal.ofReal (l ^ (-s)) • σ.map e
  obtain ⟨hfin, hsupp', hball', hmass'⟩ := cs_rescaled_measure_props x₀ hl σ hsupp hfrost
  haveI : IsFiniteMeasure σ' := hfin
  have h1 := hbound σ' hsupp' hball' L (h / l) hL (div_pos hh hl)
  have hls_pos : 0 < l ^ s := Real.rpow_pos_of_pos hl s
  have hls_neg : 0 < l ^ (-s) := Real.rpow_pos_of_pos hl (-s)
  have hmul_cancel : ENNReal.ofReal (l ^ s) * ENNReal.ofReal (l ^ (-s)) = 1 := by
    rw [← ENNReal.ofReal_mul hls_pos.le, ← Real.rpow_add hl, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hmul_eq (φ : ℝ) (w : E 4) :
      σ {x : Z 4 2 | ENNReal.ofReal (L * l ^ (s - 1) * h) <
        σ {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} =
      ENNReal.ofReal (l ^ s) *
        σ' {x' : Z 4 2 | ENNReal.ofReal (L * (h / l)) <
          σ' {y' : Z 4 2 | |slabDot φ w (y' - x')| ≤ h / l}} := by
    change _ = ENNReal.ofReal (l ^ s) * (ENNReal.ofReal (l ^ (-s)) * σ.map e _)
    rw [← mul_assoc, hmul_cancel, one_mul, cs_map_equiv_apply]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    have hinner :
        σ' {y' : Z 4 2 | |slabDot φ w (y' - e x)| ≤ h / l} =
          ENNReal.ofReal (l ^ (-s)) * σ {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h} := by
      change ENNReal.ofReal (l ^ (-s)) * σ.map e _ = _
      rw [cs_map_equiv_apply]
      congr 2
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, e, csRescaleEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      have hsub : l⁻¹ • (y - x₀) - l⁻¹ • (x - x₀) = l⁻¹ • (y - x) := by
        rw [← smul_sub, sub_sub_sub_cancel_right]
      have hdot : slabDot φ w (l⁻¹ • (y - x)) = l⁻¹ * slabDot φ w (y - x) := by
        unfold slabDot
        simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right]
        ring
      rw [hsub, hdot, abs_mul, abs_of_pos (inv_pos.mpr hl), div_eq_inv_mul,
        mul_le_mul_iff_right₀ (inv_pos.mpr hl)]
    rw [hinner]
    have hthresh : ENNReal.ofReal (L * (h / l)) =
        ENNReal.ofReal (l ^ (-s)) * ENNReal.ofReal (L * l ^ (s - 1) * h) := by
      rw [← ENNReal.ofReal_mul hls_neg.le]
      congr 1
      have hpow : l ^ (-s) * l ^ (s - 1) = l⁻¹ := by
        rw [← Real.rpow_add hl]
        have : -s + (s - 1) = -(1 : ℝ) := by ring
        rw [this, Real.rpow_neg_one]
      calc
        L * (h / l) = l⁻¹ * (L * h) := by ring
        _ = (l ^ (-s) * l ^ (s - 1)) * (L * h) := by rw [hpow]
        _ = l ^ (-s) * (L * l ^ (s - 1) * h) := by ring
    rw [hthresh]
    constructor
    · intro hlt
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hls_neg).ne'
        ENNReal.ofReal_ne_top hlt
    · intro hlt
      have hmul := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hls_pos).ne'
        ENNReal.ofReal_ne_top hlt
      rwa [← mul_assoc, ← mul_assoc, hmul_cancel, one_mul, one_mul] at hmul
  simp_rw [hmul_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (mul_le_mul' le_rfl h1) ?_
  rw [hmass', ← ENNReal.ofReal_mul hls_pos.le]
  apply ENNReal.ofReal_le_ofReal
  have hcancel : l ^ s * l ^ (-s) = 1 := by
    rw [← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero]
  exact le_of_eq (calc
    l ^ s * (C * (l ^ (-s) * (σ univ).toReal) * L ^ (-(3.98 : ℝ))) =
        (l ^ s * l ^ (-s)) * (C * (σ univ).toReal * L ^ (-(3.98 : ℝ))) := by ring
    _ = C * (σ univ).toReal * L ^ (-(3.98 : ℝ)) := by rw [hcancel, one_mul])

/-- Scale-invariant rescaled centered angular union bound (exponent `-2.77`). -/
theorem kakang_angle_union_rescaled_of_inv {b K s : ℝ}
    (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hinv : HasInverseMoment0994 1 K s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Z 4 2) (l : ℝ), 0 < l →
        ∀ (σ : Measure (Z 4 2)) [IsFiniteMeasure σ],
          σ (Metric.closedBall x₀ l)ᶜ = 0 →
          Frost σ s K →
          ∀ L h : ℝ, 1 ≤ L → 0 < h →
            ∫⁻ A in box 4 2 b,
              σ {x : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (L * l ^ (s - 1) * h) <
                  σ {y : Z 4 2 | |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h}} ∂volume ≤
            ENNReal.ofReal (C * (σ univ).toReal * L ^ (-(2.77 : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := kakang_angle_union_of_inv le_rfl hb hK hs_lo hs_hi hinv
  refine ⟨C, hC, ?_⟩
  intro x₀ l hl σ _ hsupp hfrost L h hL hh
  let e := csRescaleEquiv x₀ hl
  let σ' : Measure (Z 4 2) := ENNReal.ofReal (l ^ (-s)) • σ.map e
  obtain ⟨hfin, hsupp', hball', hmass'⟩ := cs_rescaled_measure_props x₀ hl σ hsupp hfrost
  haveI : IsFiniteMeasure σ' := hfin
  have h1 := hbound σ' hsupp' hball' L (h / l) hL (div_pos hh hl)
  have hls_pos : 0 < l ^ s := Real.rpow_pos_of_pos hl s
  have hls_neg : 0 < l ^ (-s) := Real.rpow_pos_of_pos hl (-s)
  have hmul_cancel : ENNReal.ofReal (l ^ s) * ENNReal.ofReal (l ^ (-s)) = 1 := by
    rw [← ENNReal.ofReal_mul hls_pos.le, ← Real.rpow_add hl, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hmul_eq (A : Mat 4 2) :
      σ {x : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (L * l ^ (s - 1) * h) <
          σ {y : Z 4 2 | |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h}} =
      ENNReal.ofReal (l ^ s) *
        σ' {x' : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (L * (h / l)) <
            σ' {y' : Z 4 2 | |inner ℝ (unitDir2 φ) (PA A (y' - x'))| ≤ h / l}} := by
    change _ = ENNReal.ofReal (l ^ s) * (ENNReal.ofReal (l ^ (-s)) * σ.map e _)
    rw [← mul_assoc, hmul_cancel, one_mul, cs_map_equiv_apply]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    refine exists_congr fun φ ↦ and_congr_right fun _ ↦ ?_
    have hinner :
        σ' {y' : Z 4 2 | |inner ℝ (unitDir2 φ) (PA A (y' - e x))| ≤ h / l} =
          ENNReal.ofReal (l ^ (-s)) *
            σ {y : Z 4 2 | |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h} := by
      change ENNReal.ofReal (l ^ (-s)) * σ.map e _ = _
      rw [cs_map_equiv_apply]
      congr 2
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, e, csRescaleEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      have hsub : l⁻¹ • (y - x₀) - l⁻¹ • (x - x₀) = l⁻¹ • (y - x) := by
        rw [← smul_sub, sub_sub_sub_cancel_right]
      have hpa : PA A (l⁻¹ • (y - x)) = l⁻¹ • PA A (y - x) := by
        unfold PA
        rw [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub]
      rw [hsub, hpa, real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hl),
        div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hl)]
    rw [hinner]
    have hthresh : ENNReal.ofReal (L * (h / l)) =
        ENNReal.ofReal (l ^ (-s)) * ENNReal.ofReal (L * l ^ (s - 1) * h) := by
      rw [← ENNReal.ofReal_mul hls_neg.le]
      congr 1
      have hpow : l ^ (-s) * l ^ (s - 1) = l⁻¹ := by
        rw [← Real.rpow_add hl]
        have : -s + (s - 1) = -(1 : ℝ) := by ring
        rw [this, Real.rpow_neg_one]
      calc
        L * (h / l) = l⁻¹ * (L * h) := by ring
        _ = (l ^ (-s) * l ^ (s - 1)) * (L * h) := by rw [hpow]
        _ = l ^ (-s) * (L * l ^ (s - 1) * h) := by ring
    rw [hthresh]
    constructor
    · intro hlt
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hls_neg).ne'
        ENNReal.ofReal_ne_top hlt
    · intro hlt
      have hmul := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hls_pos).ne'
        ENNReal.ofReal_ne_top hlt
      rwa [← mul_assoc, ← mul_assoc, hmul_cancel, one_mul, one_mul] at hmul
  simp_rw [hmul_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (mul_le_mul' le_rfl h1) ?_
  rw [hmass', ← ENNReal.ofReal_mul hls_pos.le]
  apply ENNReal.ofReal_le_ofReal
  have hcancel : l ^ s * l ^ (-s) = 1 := by
    rw [← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero]
  exact le_of_eq (calc
    l ^ s * (C * (l ^ (-s) * (σ univ).toReal) * L ^ (-(2.77 : ℝ))) =
        (l ^ s * l ^ (-s)) * (C * (σ univ).toReal * L ^ (-(2.77 : ℝ))) := by ring
    _ = C * (σ univ).toReal * L ^ (-(2.77 : ℝ)) := by rw [hcancel, one_mul])

end CodimTwo.Kakeya
