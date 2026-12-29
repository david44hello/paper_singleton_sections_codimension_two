-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.CountPairs

/-!
# Replacing the matrix by a new one (8.10)

For fixed directions the old matrices and the new ones are compared on one cube of slopes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-- The necessary conditions on a pair and its first direction that do not involve the matrix. -/
def Adm (l m : ℕ) (R' η h : ℝ) (S : Z (l + 1) m → E l → Finset (E m)) (x y : Z (l + 1) m) (w : E l) :
    Prop :=
  h ^ (1 + η) ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ h ^ (1 - η) ∧ h ^ (1 + η) ≤ |(y - x).1 0| ∧
    (∀ i : Fin l, |(y - x).1 i.succ - (y - x).1 0 * w i| ≤ R' * h ^ 2) ∧
    ∃ c ∈ S x w, ‖(y - x).2 - (y - x).1 0 • c‖ ≤ R' * h ^ (2 - η)

/-- The sum over admissible pairs, tested by the slope of a new matrix over a second direction. -/
noncomputable def freshSum (l m : ℕ) (R' η h : ℝ) (X : Finset (Z (l + 1) m))
    (f : Z (l + 1) m → Mat (l + 1) m → ℝ) (S : Z (l + 1) m → E l → Finset (E m)) : ℝ≥0∞ :=
  ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w in wbox l, ∫⁻ B : Mat (l + 1) m, ∫⁻ w' in wbox l,
    {q : E l × Mat (l + 1) m × E l | Adm l m R' η h S x y q.1 ∧
      ∃ c ∈ S y q.2.2, ‖slope q.2.1 q.2.2 - c‖ ≤ R' * h}.indicator
      (fun q ↦ ENNReal.ofReal (f x q.2.1)) (w, B, w')

/-! ### Basic Euclidean, continuity, and measure helpers -/

private lemma abs_apply_le_norm {k : ℕ} (u : E k) (i : Fin k) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i

private lemma norm_le_sum_abs {k : ℕ} (u : E k) : ‖u‖ ≤ ∑ i : Fin k, |u i| := by
  have hsum_nn : 0 ≤ ∑ i : Fin k, |u i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i)
  have h1 : ‖u‖ ^ 2 ≤ (∑ i : Fin k, |u i|) * (∑ i : Fin k, |u i|) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j)) hi)
      (abs_nonneg _)
  nlinarith [norm_nonneg u]

private lemma ennreal_mul_le_left {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by
  gcongr

private lemma ennreal_mul_le_right {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by
  gcongr

private lemma lintegral_finset_sum_aux {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ≥0∞) (hf : ∀ b ∈ s, Measurable (f b)) :
    ∫⁻ a, ∑ b ∈ s, f b a ∂μ = ∑ b ∈ s, ∫⁻ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    have hf_b : Measurable (f b) := hf b (Finset.mem_insert_self b s)
    have hf_s : ∀ b' ∈ s, Measurable (f b') := fun b' hb' ↦ hf b' (Finset.mem_insert_of_mem hb')
    simp_rw [Finset.sum_insert hb]
    rw [lintegral_add_left hf_b, ih hf_s]

private lemma continuous_slope :
    Continuous (fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2) := by
  unfold slope
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hentry : ∀ j : Fin (l + 1), Continuous (fun p : Mat (l + 1) m × E l ↦ p.1 i j) := fun j ↦
    ((continuous_apply j).comp (continuous_apply i : Continuous fun A : Mat (l + 1) m ↦ A i)).comp
      continuous_fst
  have hsum : ∀ s : Finset (Fin l),
      Continuous (fun p : Mat (l + 1) m × E l ↦ ∑ j ∈ s, p.1 i j.succ * p.2 j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hentry a.succ).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin l ↦ ℝ) a).comp continuous_snd)).add ih
  exact (hentry 0).add (hsum Finset.univ)

private lemma measurable_slope :
    Measurable (fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2) :=
  continuous_slope.measurable

private lemma norm_slope_le {A : Mat (l + 1) m} {w : E l}
    (hA : A ∈ box (l + 1) m 1) (hw : w ∈ wbox l) :
    ‖slope A w‖ ≤ (m : ℝ) * ((l : ℝ) + 1) := by
  calc
    ‖slope A w‖ ≤ ∑ i : Fin m, |(slope A w) i| := norm_le_sum_abs _
    _ ≤ ∑ _i : Fin m, ((l : ℝ) + 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change |A i 0 + ∑ j : Fin l, A i j.succ * w j| ≤ (l : ℝ) + 1
      calc
        |A i 0 + ∑ j : Fin l, A i j.succ * w j|
            ≤ |A i 0| + |∑ j : Fin l, A i j.succ * w j| := abs_add_le _ _
        _ ≤ 1 + ∑ j : Fin l, |A i j.succ * w j| :=
            add_le_add (hA i 0) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ 1 + ∑ _j : Fin l, (1 : ℝ) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
          calc
            |A i j.succ| * |w j| ≤ 1 * 1 :=
              mul_le_mul (hA i j.succ) (hw j) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        _ = (l : ℝ) + 1 := by simp [add_comm]
    _ = (m : ℝ) * ((l : ℝ) + 1) := by simp; ring

private lemma volume_E_eq_pi {k : ℕ} (s : Set (E k)) :
    volume s = volume ((WithLp.toLp 2 : (Fin k → ℝ) → E k) ⁻¹' s) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm.measure_preimage_equiv s).symm

private lemma measurableSet_wbox (k : ℕ) : MeasurableSet (wbox k) := by
  have h : wbox k = ⋂ i : Fin k, {w : E k | |w i| ≤ 1} := by
    ext w; simp [wbox]
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i))
      continuous_const).measurableSet

private lemma measurableSet_box (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) := by
  have h : box k m b = ⋂ i : Fin m, ⋂ j : Fin k, {A : Mat k m | |A i j| ≤ b} := by
    ext A; simp [box]
  rw [h]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  exact (isClosed_le (continuous_abs.comp ((continuous_apply j).comp (continuous_apply i)))
    continuous_const).measurableSet

private lemma volume_wbox (k : ℕ) : volume (wbox k) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  rw [volume_E_eq_pi]
  have hpre : (WithLp.toLp 2 : (Fin k → ℝ) → E k) ⁻¹' wbox k =
      Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x; simp [wbox, abs_le, Pi.le_def, forall_and]
  rw [hpre]
  change (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]

private lemma volume_box (k m : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    volume (box k m b) = ENNReal.ofReal ((2 * b) ^ (m * k)) := by
  have hset : box k m b =
      Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-b) b)) := by
    ext A
    constructor
    · intro h i _ j _
      exact abs_le.mp (h i j)
    · intro h i j
      exact abs_le.mpr (h i (Set.mem_univ i) j (Set.mem_univ j))
  rw [hset]
  change (Measure.pi fun _ : Fin m ↦ (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)))
    (Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin k ↦ Set.Icc (-b) b) = _
  rw [Measure.pi_pi]
  simp only [Measure.pi_pi, Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm k m]
  rw [ENNReal.ofReal_pow (by linarith)]

private lemma integrable_of_oneScale {R ε h : ℝ} {X : Finset (Z (l + 1) m)}
    {f : Z (l + 1) m → Mat (l + 1) m → ℝ} {S : Z (l + 1) m → E l → Finset (E m)}
    {G : Z (l + 1) m → Set (Mat (l + 1) m × E l)}
    (hOS : OneScale l m R ε h X f S G) {x : Z (l + 1) m} (hx : x ∈ X) :
    Integrable (f x) volume := by
  refine ⟨(hOS.meas x).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let M : ℝ := h ^ (2 * (m : ℝ) + ((l : ℝ) + 1) - ε)
  have hM : 0 ≤ M := Real.rpow_nonneg hOS.h_pos.le _
  have hle : ∫⁻ A, ‖f x A‖ₑ ≤
      ∫⁻ A, (box (l + 1) m 1).indicator (fun _ ↦ ENNReal.ofReal M) A := by
    refine lintegral_mono fun A ↦ ?_
    by_cases hA : A ∈ box (l + 1) m 1
    · rw [Set.indicator_of_mem hA, Real.enorm_eq_ofReal (hOS.nonneg x A)]
      exact ENNReal.ofReal_le_ofReal (hOS.cube_le x hx A)
    · rw [Set.indicator_of_notMem hA, hOS.chart x A hA, enorm_zero]
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_indicator_const (measurableSet_box (l + 1) m 1),
    volume_box (l + 1) m 1 zero_le_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma exists_pos_rpow_le (A α : ℝ) (hA : 0 < A) (hα : 0 < α) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → A * h ^ α ≤ 1 := by
  refine ⟨(A⁻¹) ^ (α⁻¹), Real.rpow_pos_of_pos (inv_pos.mpr hA) _, fun h hh hlt ↦ ?_⟩
  have h1 : h ^ α ≤ ((A⁻¹) ^ (α⁻¹)) ^ α :=
    Real.rpow_le_rpow hh.le hlt.le hα.le
  rw [← Real.rpow_mul (inv_pos.mpr hA).le, inv_mul_cancel₀ hα.ne', Real.rpow_one] at h1
  calc
    A * h ^ α ≤ A * A⁻¹ := mul_le_mul_of_nonneg_left h1 hA.le
    _ = 1 := mul_inv_cancel₀ hA.ne'

/-! ### Step 2: Geometric consequences of pairSum conditions -/

private lemma pair_implies_adm_and_slope_ball
    (hm : 1 ≤ m) {R₀ R' η₀ η h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    (hR₀ : 1 ≤ R₀) (hR' : R₀ + 1 ≤ R') (hη : η₀ ≤ η)
    (h_small1 : ((l : ℝ) + 1) * R₀ * h ^ (1 - η₀) ≤ 1 / 2)
    (h_small2 : 2 * (m : ℝ) * ((l : ℝ) + 1) * h ^ (η - η₀) ≤ 1)
    {S : Z (l + 1) m → E l → Finset (E m)} {x y : Z (l + 1) m}
    {A : Mat (l + 1) m} {w : E l}
    (hA : A ∈ box (l + 1) m 1) (hw : w ∈ wbox l)
    (h_quot : ‖quot w (slope A w) (y - x)‖ ≤ R₀ * h ^ 2)
    (h_lo : h ^ (1 + η₀) ≤ ‖y - x‖) (h_hi : ‖y - x‖ ≤ h ^ (1 - η₀))
    (h_c : ∃ c ∈ S x w, ‖slope A w - c‖ ≤ h) :
    Adm l m R' η h S x y w ∧
      (2 * (m : ℝ) * ((l : ℝ) + 1))⁻¹ * h ^ (1 + η₀) ≤ |(y - x).1 0| ∧
      ‖slope A w - ((y - x).1 0)⁻¹ • (y - x).2‖ ≤
        (2 * (m : ℝ) * ((l : ℝ) + 1) * R₀) * h ^ (1 - η₀) := by
  set Δ := y - x
  set t := Δ.1 0
  have hq1 : ‖(quot w (slope A w) Δ).1‖ ≤ R₀ * h ^ 2 :=
    (le_max_left _ _).trans h_quot
  have hq2 : ‖Δ.2 - t • slope A w‖ ≤ R₀ * h ^ 2 :=
    (le_max_right _ _).trans h_quot
  have hcoord : ∀ i : Fin l, |Δ.1 i.succ - t * w i| ≤ R₀ * h ^ 2 := fun i ↦ by
    have hi := abs_apply_le_norm (quot w (slope A w) Δ).1 i
    exact hi.trans hq1
  have hΔ1 : ‖Δ.1‖ ≤ ((l : ℝ) + 1) * |t| + (l : ℝ) * (R₀ * h ^ 2) := by
    calc
      ‖Δ.1‖ ≤ ∑ i : Fin (l + 1), |Δ.1 i| := norm_le_sum_abs Δ.1
      _ = |t| + ∑ i : Fin l, |Δ.1 i.succ| := Fin.sum_univ_succ _
      _ ≤ |t| + ∑ i : Fin l, (|t| + R₀ * h ^ 2) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
        have htri : |Δ.1 i.succ| ≤ |Δ.1 i.succ - t * w i| + |t * w i| := by
          simpa [sub_add_cancel] using abs_add_le (Δ.1 i.succ - t * w i) (t * w i)
        have htw : |t * w i| ≤ |t| := by
          rw [abs_mul]
          calc
            |t| * |w i| ≤ |t| * 1 := mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
            _ = |t| := mul_one _
        linarith [hcoord i]
      _ = ((l : ℝ) + 1) * |t| + (l : ℝ) * (R₀ * h ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hΔ2 : ‖Δ.2‖ ≤ (m : ℝ) * ((l : ℝ) + 1) * |t| + R₀ * h ^ 2 := by
    have htri : ‖Δ.2‖ ≤ ‖Δ.2 - t • slope A w‖ + ‖t • slope A w‖ := by
      simpa [sub_add_cancel] using norm_add_le (Δ.2 - t • slope A w) (t • slope A w)
    have hsl : ‖t • slope A w‖ ≤ (m : ℝ) * ((l : ℝ) + 1) * |t| := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |t| * ‖slope A w‖ ≤ |t| * ((m : ℝ) * ((l : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (norm_slope_le hA hw) (abs_nonneg _)
        _ = (m : ℝ) * ((l : ℝ) + 1) * |t| := mul_comm _ _
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hΔ_le : ‖Δ‖ ≤ (m : ℝ) * ((l : ℝ) + 1) * |t| + ((l : ℝ) + 1) * R₀ * h ^ 2 := by
    refine max_le ?_ ?_
    · have h1 : ((l : ℝ) + 1) * |t| ≤ (m : ℝ) * ((l : ℝ) + 1) * |t| := by
        have hnn : 0 ≤ ((l : ℝ) + 1) * |t| := by positivity
        nlinarith
      have h2 : (l : ℝ) * (R₀ * h ^ 2) ≤ ((l : ℝ) + 1) * R₀ * h ^ 2 := by
        have hnn : 0 ≤ R₀ * h ^ 2 := by positivity
        linarith
      linarith
    · have h2 : R₀ * h ^ 2 ≤ ((l : ℝ) + 1) * R₀ * h ^ 2 := by
        have hnn : 0 ≤ (l : ℝ) * (R₀ * h ^ 2) := by positivity
        linarith
      linarith
  have h_err : ((l : ℝ) + 1) * R₀ * h ^ 2 ≤ (1 / 2 : ℝ) * h ^ (1 + η₀) := by
    have hpow : h ^ (2 : ℕ) = h ^ (1 - η₀) * h ^ (1 + η₀) := by
      rw [← Real.rpow_add hh, show (1 - η₀) + (1 + η₀) = (2 : ℝ) by ring,
        ← Real.rpow_natCast h 2]
      norm_num
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h_small1 (Real.rpow_nonneg hh.le _)
  have hCpos : (0 : ℝ) < 2 * (m : ℝ) * ((l : ℝ) + 1) := by positivity
  have ht_lo : (2 * (m : ℝ) * ((l : ℝ) + 1))⁻¹ * h ^ (1 + η₀) ≤ |t| := by
    have h1 : (1 / 2 : ℝ) * h ^ (1 + η₀) ≤ (m : ℝ) * ((l : ℝ) + 1) * |t| := by linarith
    rw [inv_mul_le_iff₀ hCpos]
    linarith
  have ht_pos : 0 < |t| := lt_of_lt_of_le
    (mul_pos (inv_pos.mpr hCpos) (Real.rpow_pos_of_pos hh _)) ht_lo
  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
  have ht_adm : h ^ (1 + η) ≤ |t| := by
    have hpow : h ^ (1 + η) = h ^ (η - η₀) * h ^ (1 + η₀) := by
      rw [← Real.rpow_add hh]
      congr 1; ring
    rw [hpow]
    have hinv : h ^ (η - η₀) ≤ (2 * (m : ℝ) * ((l : ℝ) + 1))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hCpos]
      simpa [mul_comm] using h_small2
    exact (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hh.le _)).trans ht_lo
  have h_slope_ball :
      ‖slope A w - t⁻¹ • Δ.2‖ ≤ (2 * (m : ℝ) * ((l : ℝ) + 1) * R₀) * h ^ (1 - η₀) := by
    have hrew : slope A w - t⁻¹ • Δ.2 = (-t⁻¹) • (Δ.2 - t • slope A w) := by
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ ht_ne, neg_one_smul, sub_neg_eq_add,
        neg_smul]
      abel
    rw [hrew, norm_smul, norm_neg, Real.norm_eq_abs, abs_inv]
    have hinv_t : |t|⁻¹ ≤ (2 * (m : ℝ) * ((l : ℝ) + 1)) * (h ^ (1 + η₀))⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ ht_pos]
      have h1 := mul_le_mul_of_nonneg_left ht_lo (by positivity : 0 ≤ 2 * (m : ℝ) * ((l : ℝ) + 1) * (h ^ (1 + η₀))⁻¹)
      have hsimp : 2 * (m : ℝ) * ((l : ℝ) + 1) * (h ^ (1 + η₀))⁻¹ *
          ((2 * (m : ℝ) * ((l : ℝ) + 1))⁻¹ * h ^ (1 + η₀)) = 1 := by
        have hp : h ^ (1 + η₀) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
        field_simp [hCpos.ne', hp]
      linarith
    have hpow : (h ^ (1 + η₀))⁻¹ * h ^ (2 : ℕ) = h ^ (1 - η₀) := by
      rw [← Real.rpow_neg hh.le, ← Real.rpow_natCast h 2, ← Real.rpow_add hh]
      congr 1; norm_num; ring
    calc
      |t|⁻¹ * ‖Δ.2 - t • slope A w‖
          ≤ (2 * (m : ℝ) * ((l : ℝ) + 1) * (h ^ (1 + η₀))⁻¹) * (R₀ * h ^ 2) :=
        mul_le_mul hinv_t hq2 (norm_nonneg _) (by positivity)
      _ = (2 * (m : ℝ) * ((l : ℝ) + 1) * R₀) * ((h ^ (1 + η₀))⁻¹ * h ^ 2) := by ring
      _ = (2 * (m : ℝ) * ((l : ℝ) + 1) * R₀) * h ^ (1 - η₀) := by rw [hpow]
  have h_adm : Adm l m R' η h S x y w := by
    refine ⟨?_, ?_, ht_adm, ?_, ?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)).trans h_lo
    · exact h_hi.trans (Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith))
    · intro i
      exact (hcoord i).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h))
    · rcases h_c with ⟨c, hcS, hc_dist⟩
      refine ⟨c, hcS, ?_⟩
      have ht_hi : |t| ≤ h ^ (1 - η₀) :=
        (abs_apply_le_norm Δ.1 0).trans ((le_max_left _ _).trans h_hi)
      have htri : ‖Δ.2 - t • c‖ ≤ ‖Δ.2 - t • slope A w‖ + ‖t • (slope A w - c)‖ := by
        have heq : Δ.2 - t • c = (Δ.2 - t • slope A w) + t • (slope A w - c) := by
          rw [smul_sub]; abel
        rw [heq]
        exact norm_add_le _ _
      have h2 : ‖t • (slope A w - c)‖ ≤ h ^ (2 - η₀) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hpow : h ^ (1 - η₀) * h = h ^ (2 - η₀) := by
          conv_lhs => rhs; rw [← Real.rpow_one h]
          rw [← Real.rpow_add hh]
          congr 1; ring
        calc
          |t| * ‖slope A w - c‖ ≤ h ^ (1 - η₀) * h :=
            mul_le_mul ht_hi hc_dist (norm_nonneg _) (Real.rpow_nonneg hh.le _)
          _ = h ^ (2 - η₀) := hpow
      have hsq : h ^ (2 : ℕ) ≤ h ^ (2 - η) := by
        rw [← Real.rpow_natCast h 2]
        refine Real.rpow_le_rpow_of_exponent_ge hh hh1.le ?_
        have hη0_nonneg : 0 ≤ η₀ := by
          -- the two bounds on `|t|` force `1 - η₀ ≤ 1 + η₀`
          have h12 : h ^ (1 + η₀) ≤ h ^ (1 - η₀) := h_lo.trans h_hi
          by_contra hneg
          push_neg at hneg
          have hlt : h ^ (1 - η₀) < h ^ (1 + η₀) :=
            Real.rpow_lt_rpow_of_exponent_gt hh hh1 (by linarith)
          linarith
        norm_num; linarith
      have h2η : h ^ (2 - η₀) ≤ h ^ (2 - η) :=
        Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)
      calc
        ‖Δ.2 - t • c‖ ≤ R₀ * h ^ 2 + h ^ (2 - η₀) := by linarith
        _ ≤ R₀ * h ^ (2 - η) + h ^ (2 - η) :=
          add_le_add (mul_le_mul_of_nonneg_left hsq (by linarith)) h2η
        _ = (R₀ + 1) * h ^ (2 - η) := by ring
        _ ≤ R' * h ^ (2 - η) := mul_le_mul_of_nonneg_right hR' (Real.rpow_nonneg hh.le _)
  exact ⟨h_adm, ht_lo, h_slope_ball⟩

/-! ### Step 3a: Linear algebra of direction matrices and Gram determinants -/

private noncomputable def dirMat {k : ℕ} (v : Fin (k + 1) → E k) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun s r ↦ Fin.cases (1 : ℝ) (fun j ↦ (v r) j) s

private noncomputable def diffMat {k : ℕ} (v : Fin (k + 1) → E k) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun s r ↦ (v r.succ - v 0) s

private noncomputable def gramMat {k r : ℕ} (z : Fin r → E k) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (z i) (z j)

private noncomputable def gramDet {k r : ℕ} (z : Fin r → E k) : ℝ :=
  (gramMat z).det

private lemma continuous_gramDet {k r : ℕ} :
    Continuous (fun z : Fin r → E k ↦ gramDet z) := by
  unfold gramDet gramMat
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  exact (continuous_apply i : Continuous fun z : Fin r → E k ↦ z i).inner
    (continuous_apply j : Continuous fun z : Fin r → E k ↦ z j)

private lemma mul_dirMat_apply {k : ℕ} (A : Mat (k + 1) m) (v : Fin (k + 1) → E k)
    (i : Fin m) (r : Fin (k + 1)) :
    (A * dirMat v) i r = (slope A (v r)) i := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [dirMat, slope]

private lemma det_dirMat_eq_det_diffMat {k : ℕ} (v : Fin (k + 1) → E k) :
    (dirMat v).det = (diffMat v).det := by
  let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ (-1 : ℝ)) j)
        (fun i' ↦ Fin.cases (0 : ℝ) (fun j' ↦ if i' = j' then 1 else 0) j) i
  have hC_tri : C.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · intro hij; exact (Fin.not_lt_zero j hij).elim
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro _; simp [C]
      · intro hij
        simp only [C, Matrix.of_apply, Fin.cases_succ, ite_eq_right_iff]
        intro heq
        subst heq
        exact (lt_irrefl _ hij).elim
  have hC_det : C.det = 1 := by
    rw [Matrix.det_of_upperTriangular hC_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [C]
  have hmul_zero : ∀ j : Fin (k + 1), (dirMat v * C) 0 j = if j = 0 then 1 else 0 := by
    intro j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [dirMat, C]
    · simp [dirMat, C, Fin.succ_ne_zero]
  have hmul_succ : ∀ s r : Fin k, (dirMat v * C) s.succ r.succ = (diffMat v) s r := by
    intro s r
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [dirMat, C, diffMat, sub_eq_neg_add]
  have hdet : (dirMat v * C).det = (diffMat v).det := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp only [hmul_zero, ↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      congr 1
      ext s r
      exact hmul_succ s r
    · intro j _ hj
      simp [hmul_zero j, hj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [← hdet, Matrix.det_mul, hC_det, mul_one]

private lemma gramDet_eq_det_dirMat_sq {k : ℕ} (v : Fin (k + 1) → E k) :
    gramDet (fun r : Fin k ↦ v r.succ - v 0) = (dirMat v).det ^ 2 := by
  have hgram : gramMat (fun r : Fin k ↦ v r.succ - v 0) = (diffMat v).transpose * diffMat v := by
    ext r₁ r₂
    rw [gramMat, Matrix.of_apply, Matrix.mul_apply]
    simp [PiLp.inner_apply, diffMat, mul_comm]
  unfold gramDet
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, ← sq, det_dirMat_eq_det_diffMat]

private lemma gramDet_snoc {k r : ℕ} (z : Fin r → E k) (y : E k) :
    gramDet (Fin.snoc z y) =
      gramDet z * ‖y - (Submodule.span ℝ (Set.range z)).starProjection y‖ ^ 2 := by
  set V : Submodule ℝ (E k) := Submodule.span ℝ (Set.range z)
  set p : E k := V.starProjection y
  set q : E k := y - p
  have hp_mem : p ∈ V := Submodule.starProjection_apply_mem V y
  have hq_orth : q ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal y
  have hp_comb : ∃ a : Fin r → ℝ, ∑ i : Fin r, a i • z i = p := by
    refine Submodule.span_induction (p := fun x _ ↦ ∃ a : Fin r → ℝ, ∑ i : Fin r, a i • z i = x)
      ?_ ?_ ?_ ?_ hp_mem
    · rintro _ ⟨i, rfl⟩
      refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
      simp
    · exact ⟨0, by simp⟩
    · rintro x₁ x₂ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro c x₁ _ ⟨a, rfl⟩
      exact ⟨c • a, by simp [mul_smul, Finset.smul_sum]⟩
  obtain ⟨a, ha⟩ := hp_comb
  have hzq : ∀ i : Fin r, inner ℝ (z i) q = 0 := fun i ↦
    hq_orth (z i) (Submodule.subset_span (Set.mem_range_self i))
  have hqz : ∀ i : Fin r, inner ℝ q (z i) = 0 := fun i ↦ by
    rw [real_inner_comm]; exact hzq i
  have hqy : inner ℝ q y = ‖q‖ ^ 2 := by
    have hpq : inner ℝ q p = 0 := by
      rw [← ha, inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_right, hqz i, mul_zero]
    have hy : y = q + p := by simp [q]
    rw [hy, inner_add_right, hpq, add_zero, real_inner_self_eq_norm_sq]
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases (1 : ℝ) (fun j' ↦ -a j') j)
        (fun i' ↦ if i'.castSucc = j then 1 else 0) i
  have hUt_tri : U.transpose.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    revert hij
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro hij; exact (not_lt_of_ge (Fin.le_last i) hij).elim
    · intro hij
      simp only [Matrix.transpose_apply, U, Matrix.of_apply, Fin.lastCases_castSucc,
        ite_eq_right_iff]
      intro heq
      exact (ne_of_lt hij heq).elim
  have hU_det : U.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hUt_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [U]
  set G' := gramMat (Fin.snoc z y)
  have hUG_cast : ∀ (i' : Fin r) (j : Fin (r + 1)),
      (U * G') i'.castSucc j = G' i'.castSucc j := by
    intro i' j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i'.castSucc]
    · simp [U]
    · intro k _ hk; simp [U, hk.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hUG_last : ∀ j : Fin (r + 1),
      (U * G') (Fin.last r) j = inner ℝ q ((Fin.snoc z y : Fin (r + 1) → E k) j) := by
    intro j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [U, G', gramMat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      Fin.snoc_last, Fin.snoc_castSucc, one_mul, neg_mul, Finset.sum_neg_distrib]
    have hq_eq : q = y - ∑ i : Fin r, a i • z i := by simp [q, ← ha]
    rw [hq_eq, inner_sub_left, sum_inner]
    simp only [inner_smul_left, conj_trivial]
    ring
  set G₂ := U * G' * U.transpose
  have hG₂_cc : ∀ i' j' : Fin r, G₂ i'.castSucc j'.castSucc = gramMat z i' j' := by
    intro i' j'
    dsimp only [G₂]
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j'.castSucc]
    · rw [hUG_cast]
      simp [U, G', gramMat]
    · intro k _ hk; simp [U, hk.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hG₂_lc : ∀ j' : Fin r, G₂ (Fin.last r) j'.castSucc = 0 := by
    intro j'
    dsimp only [G₂]
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j'.castSucc]
    · simp [hUG_last, U, hqz j']
    · intro k _ hk; simp [U, hk.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hG₂_ll : G₂ (Fin.last r) (Fin.last r) = ‖q‖ ^ 2 := by
    dsimp only [G₂]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Matrix.transpose_apply, U, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, hUG_last, Fin.snoc_last, Fin.snoc_castSucc, hqz, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, mul_one, hqy]
  have hG₂_det : G₂.det = gramDet z * ‖q‖ ^ 2 := by
    rw [Matrix.det_succ_row G₂ (Fin.last r)]
    rw [Finset.sum_eq_single (Fin.last r)]
    · have hsign : (-1 : ℝ) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul, hG₂_ll]
      have hsub : G₂.submatrix (Fin.last r).succAbove (Fin.last r).succAbove = gramMat z := by
        ext i' j'
        simp only [Matrix.submatrix_apply, Fin.succAbove_last]
        exact hG₂_cc i' j'
      rw [hsub, mul_comm]; rfl
    · intro j _ hj
      revert hj
      refine Fin.lastCases ?_ (fun j' _ ↦ ?_) j
      · intro h; exact (h rfl).elim
      · simp [hG₂_lc j']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hdet_eq : G₂.det = gramDet (Fin.snoc z y) := by
    simp [G₂, Matrix.det_mul, Matrix.det_transpose, hU_det, G', gramDet]
  rw [← hdet_eq, hG₂_det]

private lemma gramDet_nonneg {k : ℕ} : ∀ {r : ℕ} (z : Fin r → E k), 0 ≤ gramDet z
  | 0, z => by
    unfold gramDet gramMat
    simp
  | r + 1, z => by
    have hz : z = Fin.snoc (fun i : Fin r ↦ z i.castSucc) (z (Fin.last r)) := by
      ext i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp
    rw [hz, gramDet_snoc]
    exact mul_nonneg (gramDet_nonneg _) (sq_nonneg _)

private lemma volume_slope_balls_le {k : ℕ} (v : Fin (k + 1) → E k)
    (δ_det : ℝ) (hδ_pos : 0 < δ_det) (hdet : δ_det ≤ |(dirMat v).det|)
    (center : Fin (k + 1) → E m) (rad : Fin (k + 1) → ℝ) (hrad : ∀ r, 0 ≤ rad r) :
    volume {A : Mat (k + 1) m | ∀ r : Fin (k + 1), ‖slope A (v r) - center r‖ ≤ rad r} ≤
      (ENNReal.ofReal δ_det⁻¹ * ∏ r : Fin (k + 1), ENNReal.ofReal (2 * rad r)) ^ m := by
  let T : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) := Matrix.toLin' (dirMat v).transpose
  have hT_det : T.det = (dirMat v).det := by
    change (Matrix.toLin' (dirMat v).transpose).det = (dirMat v).det
    rw [LinearMap.det_toLin', Matrix.det_transpose]
  have hT_ne : T.det ≠ 0 := by
    rw [hT_det]
    exact abs_pos.mp (lt_of_lt_of_le hδ_pos hdet)
  let B : Fin m → Set (Fin (k + 1) → ℝ) := fun i ↦
    Set.univ.pi fun r : Fin (k + 1) ↦ Set.Icc ((center r) i - rad r) ((center r) i + rad r)
  have hsub : {A : Mat (k + 1) m | ∀ r : Fin (k + 1), ‖slope A (v r) - center r‖ ≤ rad r} ⊆
      Set.univ.pi (fun i : Fin m ↦ T ⁻¹' B i) := by
    intro A hA i _ r _
    have hTA : T (A i) r = (slope A (v r)) i := by
      change ((dirMat v).transpose.mulVec (A i)) r = (slope A (v r)) i
      rw [← mul_dirMat_apply A v i r, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [Matrix.transpose_apply, mul_comm]
    rw [hTA, Set.mem_Icc]
    have hle : |(slope A (v r)) i - (center r) i| ≤ rad r :=
      (abs_apply_le_norm (slope A (v r) - center r) i).trans (hA r)
    rw [abs_le] at hle
    constructor <;> linarith
  refine (measure_mono hsub).trans ?_
  change (Measure.pi fun _ : Fin m ↦ (volume : Measure (Fin (k + 1) → ℝ)))
    (Set.univ.pi fun i : Fin m ↦ T ⁻¹' B i) ≤ _
  rw [Measure.pi_pi]
  have hrow : ∀ i : Fin m,
      volume (T ⁻¹' B i) ≤ ENNReal.ofReal δ_det⁻¹ * ∏ r : Fin (k + 1), ENNReal.ofReal (2 * rad r) := by
    intro i
    rw [Measure.addHaar_preimage_linearMap volume hT_ne (B i), hT_det]
    have hBi : volume (B i) = ∏ r : Fin (k + 1), ENNReal.ofReal (2 * rad r) := by
      change (Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) (B i) = _
      rw [Measure.pi_pi]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Real.volume_Icc]
      congr 1; ring
    rw [hBi]
    refine ennreal_mul_le_right ?_ _
    rw [abs_inv]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ_pos hdet)
  calc
    ∏ i : Fin m, volume (T ⁻¹' B i)
        ≤ ∏ _i : Fin m, (ENNReal.ofReal δ_det⁻¹ * ∏ r : Fin (k + 1), ENNReal.ofReal (2 * rad r)) :=
      Finset.prod_le_prod' fun i _ ↦ hrow i
    _ = (ENNReal.ofReal δ_det⁻¹ * ∏ r : Fin (k + 1), ENNReal.ofReal (2 * rad r)) ^ m := by
      simp [Finset.prod_const]

/-! ### Step 3b: Hyperplane slab volume and multi-direction tuple volume -/

private lemma exists_coord_ge_inv_dim {k : ℕ} (hk : 1 ≤ k) (e : E k) (he : ‖e‖ = 1) :
    ∃ i₀ : Fin k, ((k : ℝ)⁻¹) ≤ |e i₀| := by
  by_contra h
  push_neg at h
  have hsum_le : (1 : ℝ) ≤ ∑ i : Fin k, |e i| := by
    have hsq : ∑ i : Fin k, (e i) ^ 2 = 1 := by
      have h1 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rw [← hsq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle1 : |e i| ≤ 1 := by
      have := abs_apply_le_norm e i; linarith
    rw [← sq_abs]
    nlinarith [abs_nonneg (e i)]
  have hsum_lt : ∑ i : Fin k, |e i| < 1 := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
      haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty
    calc
      ∑ i : Fin k, |e i| < ∑ _i : Fin k, ((k : ℝ)⁻¹) :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ h i
      _ = (k : ℝ) * (k : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ (by positivity)
  linarith

private lemma volume_slab_in_wbox_le {d : ℕ} (e : E (d + 1)) (he : ‖e‖ = 1) (c δ : ℝ)
    (hδ : 0 < δ) :
    volume {u : E (d + 1) | u ∈ wbox (d + 1) ∧ |inner ℝ e u - c| < δ} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) * δ) := by
  obtain ⟨i₀, hi₀⟩ := exists_coord_ge_inv_dim (by omega : 1 ≤ d + 1) e he
  have hi₀_pos : 0 < |e i₀| := lt_of_lt_of_le (by positivity) hi₀
  have hi₀_ne : e i₀ ≠ 0 := abs_pos.mp hi₀_pos
  rw [volume_E_eq_pi]
  set S : Set (Fin (d + 1) → ℝ) :=
    (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → E (d + 1)) ⁻¹'
      {u : E (d + 1) | u ∈ wbox (d + 1) ∧ |inner ℝ e u - c| < δ}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun u : E (d + 1) ↦ |inner ℝ e u - c|) :=
      continuous_abs.comp ((continuous_const.inner continuous_id).sub continuous_const)
    have h1 : MeasurableSet {u : E (d + 1) | u ∈ wbox (d + 1) ∧ |inner ℝ e u - c| < δ} :=
      (measurableSet_wbox (d + 1)).inter
        (isOpen_lt hcont (continuous_const : Continuous fun _ : E (d + 1) ↦ δ)).measurableSet
    exact h1.preimage (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).measurable
  let φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i₀
  have hmp : MeasurePreserving φ volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i₀
  have hvol : volume S = ∫⁻ y : Fin d → ℝ, ∫⁻ t : ℝ,
      S.indicator 1 (i₀.insertNth t y) := by
    rw [← hmp.symm.measure_preimage_equiv S, ← lintegral_indicator_one (hS_meas.preimage φ.symm.measurable)]
    rw [lintegral_prod_symm ((φ.symm ⁻¹' S).indicator 1)
      (measurable_const.indicator (hS_meas.preimage φ.symm.measurable)).aemeasurable]
    rfl
  rw [hvol]
  let B : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have h_inner : ∀ y : Fin d → ℝ,
      ∫⁻ t : ℝ, S.indicator 1 (i₀.insertNth t y) ≤
        B.indicator (fun _ ↦ ENNReal.ofReal (2 * ((d : ℝ) + 1) * δ)) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      let rest : ℝ := (∑ j : Fin d, e (i₀.succAbove j) * y j) - c
      let a : ℝ := -rest / e i₀ - δ / |e i₀|
      let b : ℝ := -rest / e i₀ + δ / |e i₀|
      have hsub_t : ∀ t : ℝ, S.indicator (1 : (Fin (d + 1) → ℝ) → ℝ≥0∞) (i₀.insertNth t y) ≤
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) t := by
        intro t
        by_cases ht : i₀.insertNth t y ∈ S
        · rw [Set.indicator_of_mem ht]
          have hcond : |inner ℝ e (WithLp.toLp 2 (i₀.insertNth t y)) - c| < δ := ht.2
          have hlin : inner ℝ e (WithLp.toLp 2 (i₀.insertNth t y)) - c = e i₀ * t + rest := by
            have hsum : inner ℝ e (WithLp.toLp 2 (i₀.insertNth t y)) =
                ∑ i : Fin (d + 1), e i * (i₀.insertNth t y : Fin (d + 1) → ℝ) i := by
              rw [PiLp.inner_apply]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp]
              ring
            rw [hsum, Fin.sum_univ_succAbove _ i₀]
            simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, rest]
            ring
          rw [hlin] at hcond
          have hdist : |t - (-rest / e i₀)| < δ / |e i₀| := by
            rw [lt_div_iff₀ hi₀_pos, ← abs_mul]
            have heq : (t - -rest / e i₀) * e i₀ = e i₀ * t + rest := by
              field_simp [hi₀_ne]; ring
            rwa [heq]
          have ht_mem : t ∈ Set.Icc a b := by
            rw [Set.mem_Icc]
            dsimp only [a, b]
            have hle := abs_lt.mp hdist
            constructor <;> linarith [hle.1, hle.2]
          rw [Set.indicator_of_mem ht_mem]
          exact le_rfl
        · rw [Set.indicator_of_notMem ht]; exact zero_le
      calc
        ∫⁻ t : ℝ, S.indicator 1 (i₀.insertNth t y)
            ≤ ∫⁻ t : ℝ, (Set.Icc a b).indicator 1 t := lintegral_mono hsub_t
        _ = volume (Set.Icc a b) := lintegral_indicator_one measurableSet_Icc
        _ = ENNReal.ofReal (b - a) := Real.volume_Icc
        _ ≤ ENNReal.ofReal (2 * ((d : ℝ) + 1) * δ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hba : b - a = 2 * δ / |e i₀| := by simp [a, b]; ring
          rw [hba, div_le_iff₀ hi₀_pos]
          have hi₀' : ((d : ℝ) + 1)⁻¹ ≤ |e i₀| := by exact_mod_cast hi₀
          have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
          calc
            2 * δ = 2 * ((d : ℝ) + 1) * δ * ((d : ℝ) + 1)⁻¹ := by field_simp [hdpos.ne']
            _ ≤ 2 * ((d : ℝ) + 1) * δ * |e i₀| :=
              mul_le_mul_of_nonneg_left hi₀' (by positivity)
    · rw [Set.indicator_of_notMem hy]
      have hzero : ∀ t : ℝ,
          S.indicator (1 : (Fin (d + 1) → ℝ) → ℝ≥0∞) (i₀.insertNth t y) = 0 := fun t ↦ by
        refine Set.indicator_of_notMem ?_ _
        intro ht
        apply hy
        intro j _
        have hmem := ht.1 (i₀.succAbove j)
        simpa [Fin.insertNth_apply_succAbove, abs_le] using hmem
      simp_rw [hzero]; simp
  calc
    ∫⁻ y : Fin d → ℝ, ∫⁻ t : ℝ, S.indicator 1 (i₀.insertNth t y)
        ≤ ∫⁻ y : Fin d → ℝ, B.indicator (fun _ ↦ ENNReal.ofReal (2 * ((d : ℝ) + 1) * δ)) y :=
      lintegral_mono h_inner
    _ = ENNReal.ofReal (2 * ((d : ℝ) + 1) * δ) * volume B :=
      lintegral_indicator_const hB_meas _
    _ = ENNReal.ofReal (2 * ((d : ℝ) + 1) * δ) * ENNReal.ofReal ((2 : ℝ) ^ d) := by
      congr 1
      change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) B = _
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) * δ) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

private lemma exists_unit_orthogonal {k r : ℕ} (hr : r < k) (z : Fin r → E k) :
    ∃ e : E k, ‖e‖ = 1 ∧
      ∀ x : E k, |inner ℝ e x| ≤ ‖x - (Submodule.span ℝ (Set.range z)).starProjection x‖ := by
  set V : Submodule ℝ (E k) := Submodule.span ℝ (Set.range z)
  have hfinV : Module.finrank ℝ V ≤ r := by
    calc
      Module.finrank ℝ V ≤ (Set.range z).toFinset.card := finrank_span_le_card (Set.range z)
      _ = (Finset.univ.image z).card := by rw [Set.toFinset_range]
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = r := by simp
  have hfinE : Module.finrank ℝ (E k) = k := finrank_euclideanSpace_fin
  have hsum : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = Module.finrank ℝ (E k) :=
    Submodule.finrank_add_finrank_orthogonal V
  have horth_pos : 0 < Module.finrank ℝ Vᗮ := by omega
  have horth_ne : Vᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth_pos
    exact lt_irrefl 0 horth_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  refine ⟨‖v‖⁻¹ • v, ?_, fun x ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  · have he_mem : ‖v‖⁻¹ • v ∈ Vᗮ := Vᗮ.smul_mem _ hv_mem
    have he_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hproj : inner ℝ (‖v‖⁻¹ • v) (V.starProjection x) = 0 := by
      rw [real_inner_comm]
      exact he_mem (V.starProjection x) (Submodule.starProjection_apply_mem V x)
    have hsub : inner ℝ (‖v‖⁻¹ • v) x = inner ℝ (‖v‖⁻¹ • v) (x - V.starProjection x) := by
      rw [inner_sub_right, hproj, sub_zero]
    rw [hsub]
    calc
      |inner ℝ (‖v‖⁻¹ • v) (x - V.starProjection x)|
          ≤ ‖‖v‖⁻¹ • v‖ * ‖x - V.starProjection x‖ := abs_real_inner_le_norm _ _
      _ = ‖x - V.starProjection x‖ := by rw [he_norm, one_mul]

private def appendShift {k : ℕ} (r : ℕ) (w : E k) (z : Fin r → E k) :
    ∀ {j : ℕ}, (Fin j → E k) → (Fin (r + j) → E k)
  | 0, _ => z
  | j + 1, u => Fin.snoc (appendShift r w z (fun i ↦ u i.castSucc)) (u (Fin.last j) - w)

private lemma continuous_appendShift {k r : ℕ} (w : E k) (z : Fin r → E k) :
    ∀ {j : ℕ}, Continuous (fun u : Fin j → E k ↦ appendShift r w z u)
  | 0 => continuous_const
  | j + 1 => by
    have h1 : Continuous (fun u : Fin (j + 1) → E k ↦
        appendShift r w z (fun i : Fin j ↦ u i.castSucc)) :=
      (continuous_appendShift w z (j := j)).comp
        (continuous_pi fun i ↦ continuous_apply i.castSucc)
    have h2 : Continuous (fun u : Fin (j + 1) → E k ↦ u (Fin.last j) - w) :=
      (continuous_apply (Fin.last j)).sub continuous_const
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · convert h2 using 1
      funext u; simp [appendShift]
    · convert (continuous_apply i').comp h1 using 1
      funext u; simp [appendShift]

private lemma appendShift_apply {k r : ℕ} (w : E k) (z : Fin r → E k) :
    ∀ {j : ℕ} (u : Fin j → E k) (i : Fin (r + j)),
      appendShift r w z u i =
        if h : i.1 < r then z ⟨i.1, h⟩ else u ⟨i.1 - r, by omega⟩ - w
  | 0, u, i => by
    have hi : i.1 < r := i.2
    simp [appendShift, hi]
  | j + 1, u, i => by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have hnot : ¬ (r.add j < r) := by change ¬ (r + j < r); omega
      simp only [appendShift, Fin.snoc_last, Fin.val_last, hnot, ↓reduceDIte]
      have hsub : r.add j - r = j := by change r + j - r = j; omega
      congr 1
      apply congrArg u
      apply Fin.ext
      exact hsub.symm
    · simp only [appendShift, Fin.snoc_castSucc, Fin.val_castSucc]
      rw [appendShift_apply w z (fun m ↦ u m.castSucc) i']
      split_ifs with h
      · rfl
      · rfl

private lemma volume_good_tuples_ge {d : ℕ} (w : E (d + 1)) (E_A : Set (E (d + 1)))
    (hE_meas : MeasurableSet E_A) (hE_sub : E_A ⊆ wbox (d + 1))
    (μ₀ δ : ℝ) (hμ₀ : 0 < μ₀) (hδ : 0 < δ)
    (hvol : ENNReal.ofReal μ₀ ≤ volume E_A)
    (hslab : (2 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) * δ ≤ μ₀ / 2) :
    ∀ (k r : ℕ), r + k ≤ d + 1 → ∀ (z : Fin r → E (d + 1)) (d₀ : ℝ),
      0 ≤ d₀ → d₀ ≤ gramDet z →
      ENNReal.ofReal ((μ₀ / 2) ^ k) ≤
        volume {u : Fin k → E (d + 1) |
          (∀ j : Fin k, u j ∈ E_A) ∧ d₀ * (δ ^ 2) ^ k ≤ gramDet (appendShift r w z u)} := by
  intro k
  induction k with
  | zero =>
    intro r _ z d₀ _ hd₀
    have huniv : {u : Fin 0 → E (d + 1) |
        (∀ j : Fin 0, u j ∈ E_A) ∧ d₀ * (δ ^ 2) ^ 0 ≤ gramDet (appendShift r w z u)} = Set.univ := by
      ext u
      simp [appendShift, hd₀]
    rw [huniv]
    simp only [pow_zero, ENNReal.ofReal_one]
    change 1 ≤ (Measure.pi fun _ : Fin 0 ↦ (volume : Measure (E (d + 1)))) Set.univ
    rw [← Set.pi_univ, Measure.pi_pi]
    simp
  | succ k ih =>
    intro r hrk z d₀ hd₀_nn hd₀
    set S_next : Set (Fin (k + 1) → E (d + 1)) :=
      {u | (∀ j : Fin (k + 1), u j ∈ E_A) ∧
        d₀ * (δ ^ 2) ^ (k + 1) ≤ gramDet (appendShift r w z u)}
    set S_prev : Set (Fin k → E (d + 1)) :=
      {u | (∀ j : Fin k, u j ∈ E_A) ∧
        d₀ * (δ ^ 2) ^ k ≤ gramDet (appendShift r w z u)}
    have hS_next_meas : MeasurableSet S_next := by
      have hEq : S_next =
          (⋂ j : Fin (k + 1), (fun u : Fin (k + 1) → E (d + 1) ↦ u j) ⁻¹' E_A) ∩
            {u | d₀ * (δ ^ 2) ^ (k + 1) ≤ gramDet (appendShift r w z u)} := by
        ext u; simp [S_next]
      rw [hEq]
      refine (MeasurableSet.iInter fun j : Fin (k + 1) ↦
        hE_meas.preimage (continuous_apply j).measurable).inter ?_
      exact (isClosed_le
        (continuous_const : Continuous fun _ : Fin (k + 1) → E (d + 1) ↦ d₀ * (δ ^ 2) ^ (k + 1))
        (continuous_gramDet.comp (continuous_appendShift w z))).measurableSet
    have hS_prev_meas : MeasurableSet S_prev := by
      have hEq : S_prev =
          (⋂ j : Fin k, (fun u : Fin k → E (d + 1) ↦ u j) ⁻¹' E_A) ∩
            {u | d₀ * (δ ^ 2) ^ k ≤ gramDet (appendShift r w z u)} := by
        ext u; simp [S_prev]
      rw [hEq]
      refine (MeasurableSet.iInter fun j : Fin k ↦
        hE_meas.preimage (continuous_apply j).measurable).inter ?_
      exact (isClosed_le
        (continuous_const : Continuous fun _ : Fin k → E (d + 1) ↦ d₀ * (δ ^ 2) ^ k)
        (continuous_gramDet.comp (continuous_appendShift w z))).measurableSet
    let φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E (d + 1)) (Fin.last k)
    have hmp : MeasurePreserving φ volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ E (d + 1)) (Fin.last k)
    have hvol_eq : volume S_next =
        ∫⁻ u_init : Fin k → E (d + 1),
          ∫⁻ u_last : E (d + 1), S_next.indicator 1 ((Fin.last k).insertNth u_last u_init) := by
      rw [← hmp.symm.measure_preimage_equiv S_next,
        ← lintegral_indicator_one (hS_next_meas.preimage φ.symm.measurable),
        lintegral_prod_symm ((φ.symm ⁻¹' S_next).indicator 1)
          (measurable_const.indicator (hS_next_meas.preimage φ.symm.measurable)).aemeasurable]
      rfl
    rw [hvol_eq]
    have h_slice : ∀ u_init : Fin k → E (d + 1),
        S_prev.indicator (fun _ ↦ ENNReal.ofReal (μ₀ / 2)) u_init ≤
          ∫⁻ u_last : E (d + 1), S_next.indicator 1 ((Fin.last k).insertNth u_last u_init) := by
      intro u_init
      by_cases hu : u_init ∈ S_prev
      · rw [Set.indicator_of_mem hu]
        set z_ext : Fin (r + k) → E (d + 1) := appendShift r w z u_init
        obtain ⟨e, he_norm, he_orth⟩ := exists_unit_orthogonal (by omega : r + k < d + 1) z_ext
        let Bad : Set (E (d + 1)) := {u : E (d + 1) | u ∈ wbox (d + 1) ∧ |inner ℝ e u - inner ℝ e w| < δ}
        let Good : Set (E (d + 1)) := E_A \ Bad
        have hBad_meas : MeasurableSet Bad := by
          have hcont : Continuous (fun u : E (d + 1) ↦ |inner ℝ e u - inner ℝ e w|) :=
            continuous_abs.comp ((continuous_const.inner continuous_id).sub continuous_const)
          exact (measurableSet_wbox (d + 1)).inter
            (isOpen_lt hcont (continuous_const : Continuous fun _ : E (d + 1) ↦ δ)).measurableSet
        have hGood_meas : MeasurableSet Good := hE_meas.diff hBad_meas
        have hGood_sub : ∀ u_last ∈ Good, (Fin.last k).insertNth u_last u_init ∈ S_next := by
          intro u_last ⟨hu_E, hu_not_bad⟩
          refine ⟨?_, ?_⟩
          · intro j
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simpa using hu_E
            · rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
              exact hu.1 j'
          · have happ : appendShift r w z ((Fin.last k).insertNth u_last u_init) =
                Fin.snoc z_ext (u_last - w) := by
              dsimp only [appendShift]
              have hcast : (fun i : Fin k ↦
                  ((Fin.last k).insertNth u_last u_init : Fin (k + 1) → E (d + 1)) i.castSucc) =
                  u_init := by
                ext i; rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
              rw [hcast, Fin.insertNth_apply_same]
            rw [happ, gramDet_snoc]
            have hge_δ : δ ≤ |inner ℝ e (u_last - w)| := by
              rw [inner_sub_right]
              by_contra hlt
              push_neg at hlt
              exact hu_not_bad ⟨hE_sub hu_E, hlt⟩
            have hdist : δ ≤ ‖(u_last - w) -
                (Submodule.span ℝ (Set.range z_ext)).starProjection (u_last - w)‖ :=
              hge_δ.trans (he_orth (u_last - w))
            have hsq : δ ^ 2 ≤ ‖(u_last - w) -
                (Submodule.span ℝ (Set.range z_ext)).starProjection (u_last - w)‖ ^ 2 := by
              nlinarith
            calc
              d₀ * (δ ^ 2) ^ (k + 1) = (d₀ * (δ ^ 2) ^ k) * δ ^ 2 := by ring
              _ ≤ gramDet z_ext *
                  ‖(u_last - w) - (Submodule.span ℝ (Set.range z_ext)).starProjection (u_last - w)‖ ^ 2 :=
                mul_le_mul hu.2 hsq (sq_nonneg δ) (gramDet_nonneg z_ext)
        have hvol_good : ENNReal.ofReal (μ₀ / 2) ≤ volume Good := by
          have hBad_le : volume Bad ≤ ENNReal.ofReal (μ₀ / 2) :=
            (volume_slab_in_wbox_le e he_norm (inner ℝ e w) δ hδ).trans
              (ENNReal.ofReal_le_ofReal hslab)
          have hunion : E_A ⊆ Good ∪ Bad := fun x hx ↦ by
            by_cases hxb : x ∈ Bad
            · exact Or.inr hxb
            · exact Or.inl ⟨hx, hxb⟩
          have hadd : ENNReal.ofReal μ₀ ≤ volume Good + ENNReal.ofReal (μ₀ / 2) := by
            calc
              ENNReal.ofReal μ₀ ≤ volume E_A := hvol
              _ ≤ volume (Good ∪ Bad) := measure_mono hunion
              _ ≤ volume Good + volume Bad := measure_union_le Good Bad
              _ ≤ volume Good + ENNReal.ofReal (μ₀ / 2) := add_le_add le_rfl hBad_le
          have hsplit : ENNReal.ofReal μ₀ = ENNReal.ofReal (μ₀ / 2) + ENNReal.ofReal (μ₀ / 2) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1; ring
          rw [hsplit] at hadd
          exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd
        calc
          ENNReal.ofReal (μ₀ / 2) ≤ volume Good := hvol_good
          _ = ∫⁻ u_last : E (d + 1), Good.indicator 1 u_last :=
            (lintegral_indicator_one hGood_meas).symm
          _ ≤ ∫⁻ u_last : E (d + 1), S_next.indicator 1 ((Fin.last k).insertNth u_last u_init) := by
            refine lintegral_mono fun u_last ↦ ?_
            by_cases hmem : u_last ∈ Good
            · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hGood_sub u_last hmem)]
              exact le_rfl
            · rw [Set.indicator_of_notMem hmem]; exact zero_le
      · rw [Set.indicator_of_notMem hu]; exact zero_le
    calc
      ENNReal.ofReal ((μ₀ / 2) ^ (k + 1))
          = ENNReal.ofReal (μ₀ / 2) * ENNReal.ofReal ((μ₀ / 2) ^ k) := by
        rw [pow_succ', ENNReal.ofReal_mul (by linarith)]
      _ ≤ ENNReal.ofReal (μ₀ / 2) * volume S_prev :=
        ennreal_mul_le_left (ih r (by omega) z d₀ hd₀_nn hd₀) _
      _ = ∫⁻ u_init : Fin k → E (d + 1),
            S_prev.indicator (fun _ ↦ ENNReal.ofReal (μ₀ / 2)) u_init :=
        (lintegral_indicator_const hS_prev_meas _).symm
      _ ≤ ∫⁻ u_init : Fin k → E (d + 1),
            ∫⁻ u_last : E (d + 1), S_next.indicator 1 ((Fin.last k).insertNth u_last u_init) :=
        lintegral_mono h_slice

private def makeDirVec {d : ℕ} (w w' : E (d + 1)) (u : Fin d → E (d + 1)) :
    Fin (d + 2) → E (d + 1) :=
  Fin.cons w (Fin.cons w' u)

private lemma continuous_makeDirVec {d : ℕ} (w w' : E (d + 1)) :
    Continuous (fun u : Fin d → E (d + 1) ↦ makeDirVec w w' u) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp only [makeDirVec, Fin.cons_zero]; exact continuous_const
  · refine Fin.cases ?_ (fun j ↦ ?_) i'
    · simp only [makeDirVec, Fin.cons_succ, Fin.cons_zero]; exact continuous_const
    · simp only [makeDirVec, Fin.cons_succ]; exact continuous_apply j

private lemma gramDet_appendShift_eq_det_sq {d : ℕ} (w w' : E (d + 1)) (u : Fin d → E (d + 1)) :
    gramDet (appendShift 1 w (fun _ ↦ w' - w) u) = (dirMat (makeDirVec w w' u)).det ^ 2 := by
  rw [← gramDet_eq_det_dirMat_sq (makeDirVec w w' u)]
  let e : Fin (d + 1) ≃ Fin (1 + d) := finCongr (Nat.add_comm d 1)
  have hre : gramMat (fun r : Fin (d + 1) ↦ makeDirVec w w' u r.succ - makeDirVec w w' u 0) =
      (gramMat (appendShift 1 w (fun _ ↦ w' - w) u)).submatrix e e := by
    ext i j
    simp only [gramMat, Matrix.of_apply, Matrix.submatrix_apply]
    have hvec : ∀ r : Fin (d + 1),
        appendShift 1 w (fun _ ↦ w' - w) u (e r) = makeDirVec w w' u r.succ - makeDirVec w w' u 0 := by
      intro r
      rw [appendShift_apply]
      refine Fin.cases ?_ (fun r' ↦ ?_) r
      · simp [e, makeDirVec]
      · have hnot : ¬ (r'.1 + 1 < 1) := by omega
        simp [e, makeDirVec, hnot]
    rw [hvec i, hvec j]
  unfold gramDet
  rw [hre]
  have hdet := Matrix.det_reindex_self e.symm (gramMat (appendShift 1 w (fun _ ↦ w' - w) u))
  simpa [Matrix.reindex_apply] using hdet.symm

private lemma volume_good_u_ge {d : ℕ} (w w' : E (d + 1))
    (E_A : Set (E (d + 1))) (hE_meas : MeasurableSet E_A) (hE_sub : E_A ⊆ wbox (d + 1))
    (μ₀ δ : ℝ) (hμ₀ : 0 < μ₀) (hδ : 0 < δ)
    (hsep : μ₀ ≤ ‖w - w'‖)
    (hvol : ENNReal.ofReal μ₀ ≤ volume E_A)
    (hslab : (2 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) * δ ≤ μ₀ / 2) :
    ENNReal.ofReal ((μ₀ / 2) ^ d) ≤
      volume {u : Fin d → E (d + 1) |
        (∀ j : Fin d, u j ∈ E_A) ∧ μ₀ * δ ^ d ≤ |(dirMat (makeDirVec w w' u)).det|} := by
  have hgram0 : μ₀ ^ 2 ≤ gramDet (fun _ : Fin 1 ↦ w' - w) := by
    unfold gramDet gramMat
    rw [Matrix.det_fin_one]
    simp only [Matrix.of_apply, real_inner_self_eq_norm_sq]
    rw [norm_sub_rev]
    nlinarith
  have hbase := volume_good_tuples_ge w E_A hE_meas hE_sub μ₀ δ hμ₀ hδ hvol hslab
    d 1 (by omega) (fun _ : Fin 1 ↦ w' - w) (μ₀ ^ 2) (sq_nonneg _) hgram0
  refine hbase.trans (measure_mono fun u hu ↦ ⟨hu.1, ?_⟩)
  have hsq : (μ₀ * δ ^ d) ^ 2 ≤ (dirMat (makeDirVec w w' u)).det ^ 2 := by
    rw [← gramDet_appendShift_eq_det_sq w w' u]
    have heq : (μ₀ * δ ^ d) ^ 2 = μ₀ ^ 2 * (δ ^ 2) ^ d := by ring
    rw [heq]
    exact hu.2
  have hnn : 0 ≤ μ₀ * δ ^ d := by positivity
  rw [← sq_abs (dirMat (makeDirVec w w' u)).det] at hsq
  nlinarith [abs_nonneg (dirMat (makeDirVec w w' u)).det]

/-! ### Step 3c: Bounding `a(c')` for fixed `x, y, w, w', c'` -/

private lemma bound_a_cprime {d : ℕ} (hm : 1 ≤ m)
    {R R₀ ε η₀ h : ℝ} {X : Finset (Z (d + 2) m)}
    {f : Z (d + 2) m → Mat (d + 2) m → ℝ} {S : Z (d + 2) m → E (d + 1) → Finset (E m)}
    {G : Z (d + 2) m → Set (Mat (d + 2) m × E (d + 1))}
    {D : Z (d + 2) m → Set (Mat (d + 2) m × E (d + 1))}
    (hOS : OneScale (d + 1) m R ε h X f S G)
    (hε : 0 < ε) (hR₀ : 1 ≤ R₀)
    (h_slab : (2 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) * h ^ (η₀ + ε) ≤ h ^ η₀ / 2)
    {x : Z (d + 2) m} (hx : x ∈ X)
    (hD_sub : D x ⊆ G x) (hD_meas : MeasurableSet (D x))
    (hD_vol : ∀ A w, (A, w) ∈ D x → ENNReal.ofReal (h ^ η₀) ≤ volume {u | (A, u) ∈ D x})
    (w w' : E (d + 1)) (hsep : h ^ η₀ ≤ ‖w - w'‖)
    (v₀ c' : E m) :
    let ρ₁ : ℝ := (2 * (m : ℝ) * ((d : ℝ) + 2) * R₀) * h ^ (1 - η₀)
    let C_total : ℝ :=
      ((2 : ℝ) ^ (d + 2) * (2 * (m : ℝ) * ((d : ℝ) + 2) * R₀)) ^ m *
        (2 : ℝ) ^ ((d + 1) * d) * (2 : ℝ) ^ d
    let K₁ : ℝ := ((d : ℝ) + 1) * (1 : ℝ) + (m : ℝ) * (d : ℝ)
    let K₂ : ℝ := (m : ℝ) * ((d : ℝ) + 2) + (d : ℝ)
    ∫⁻ A : Mat (d + 2) m,
      {A : Mat (d + 2) m | ‖slope A w - v₀‖ ≤ ρ₁ ∧ ‖slope A w' - c'‖ ≤ h ∧
        (A, w) ∈ D x ∧ (A, w') ∈ D x}.indicator (fun A ↦ ENNReal.ofReal (f x A)) A ≤
      ENNReal.ofReal (C_total * h ^ (2 * ((d : ℝ) + 1) + 4 * (m : ℝ) - K₁ * ε - K₂ * η₀)) := by
  intro ρ₁ C_total K₁ K₂
  have hh : 0 < h := hOS.h_pos
  set δ : ℝ := h ^ (η₀ + ε)
  set μ₀ : ℝ := h ^ η₀
  set δ_det : ℝ := μ₀ * δ ^ d
  have hμ₀ : 0 < μ₀ := Real.rpow_pos_of_pos hh _
  have hδ : 0 < δ := Real.rpow_pos_of_pos hh _
  have hδ_det : 0 < δ_det := mul_pos hμ₀ (pow_pos hδ d)
  have hρ₁_nn : 0 ≤ ρ₁ := by positivity
  set P_A : Set (Mat (d + 2) m) :=
    {A | ‖slope A w - v₀‖ ≤ ρ₁ ∧ ‖slope A w' - c'‖ ≤ h ∧ (A, w) ∈ D x ∧ (A, w') ∈ D x}
  have hPA_meas : MeasurableSet P_A := by
    have hcont1 : Continuous (fun A : Mat (d + 2) m ↦ ‖slope A w - v₀‖) :=
      ((continuous_slope.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm
    have hcont2 : Continuous (fun A : Mat (d + 2) m ↦ ‖slope A w' - c'‖) :=
      ((continuous_slope.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm
    have hm1 : Measurable (fun A : Mat (d + 2) m ↦ (A, w)) :=
      measurable_id.prodMk measurable_const
    have hm2 : Measurable (fun A : Mat (d + 2) m ↦ (A, w')) :=
      measurable_id.prodMk measurable_const
    have hPA_eq : P_A =
        {A : Mat (d + 2) m | ‖slope A w - v₀‖ ≤ ρ₁} ∩
        ({A : Mat (d + 2) m | ‖slope A w' - c'‖ ≤ h} ∩
          ((fun A : Mat (d + 2) m ↦ (A, w)) ⁻¹' D x ∩
            (fun A : Mat (d + 2) m ↦ (A, w')) ⁻¹' D x)) := by
      ext A; rfl
    rw [hPA_eq]
    refine (isClosed_le hcont1 (continuous_const : Continuous fun _ : Mat (d + 2) m ↦ ρ₁)).measurableSet.inter ?_
    refine (isClosed_le hcont2 (continuous_const : Continuous fun _ : Mat (d + 2) m ↦ h)).measurableSet.inter ?_
    exact (hD_meas.preimage hm1).inter (hD_meas.preimage hm2)
  set Q : Set (Mat (d + 2) m × (Fin d → E (d + 1))) :=
    {p | p.1 ∈ P_A ∧ (∀ j : Fin d, (p.1, p.2 j) ∈ D x) ∧
      δ_det ≤ |(dirMat (makeDirVec w w' p.2)).det|}
  have hdet_cont : Continuous (fun u : Fin d → E (d + 1) ↦ (dirMat (makeDirVec w w' u)).det) := by
    refine Continuous.matrix_det (continuous_pi fun s ↦ continuous_pi fun r ↦ ?_)
    refine Fin.cases ?_ (fun j ↦ ?_) s
    · convert (continuous_const : Continuous fun _ : Fin d → E (d + 1) ↦ (1 : ℝ)) using 1
      funext u; simp [dirMat]
    · convert (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) j).comp
        ((continuous_apply r).comp (continuous_makeDirVec w w')) using 1
      funext u; simp [dirMat]
  have hQ_meas : MeasurableSet Q := by
    have hQ_eq : Q = (Prod.fst ⁻¹' P_A) ∩
        ((⋂ j : Fin d, (fun p : Mat (d + 2) m × (Fin d → E (d + 1)) ↦ (p.1, p.2 j)) ⁻¹' D x) ∩
          {p : Mat (d + 2) m × (Fin d → E (d + 1)) | δ_det ≤ |(dirMat (makeDirVec w w' p.2)).det|}) := by
      ext p; simp [Q]
    rw [hQ_eq]
    refine (hPA_meas.preimage measurable_fst).inter ?_
    refine (MeasurableSet.iInter fun j : Fin d ↦
      hD_meas.preimage (show Measurable (fun p : Mat (d + 2) m × (Fin d → E (d + 1)) ↦ (p.1, p.2 j))
        from measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).inter ?_
    have hdet_abs : Continuous (fun p : Mat (d + 2) m × (Fin d → E (d + 1)) ↦
        |(dirMat (makeDirVec w w' p.2)).det|) :=
      continuous_abs.comp (hdet_cont.comp continuous_snd)
    exact (isClosed_le (continuous_const : Continuous fun _ : Mat (d + 2) m × (Fin d → E (d + 1)) ↦ δ_det)
      hdet_abs).measurableSet
  -- Step A: multiply by (μ₀ / 2) ^ d and insert u
  have h_stepA :
      ENNReal.ofReal ((μ₀ / 2) ^ d) * ∫⁻ A, P_A.indicator (fun A ↦ ENNReal.ofReal (f x A)) A ≤
        ∫⁻ u : Fin d → E (d + 1), ∫⁻ A : Mat (d + 2) m,
          Q.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, u) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h_inner_A : ∀ A : Mat (d + 2) m,
        ENNReal.ofReal ((μ₀ / 2) ^ d) * P_A.indicator (fun A ↦ ENNReal.ofReal (f x A)) A ≤
          ∫⁻ u : Fin d → E (d + 1), Q.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, u) := by
      intro A
      by_cases hA : A ∈ P_A
      · rw [Set.indicator_of_mem hA]
        set E_A : Set (E (d + 1)) := {u | (A, u) ∈ D x}
        have hEA_meas : MeasurableSet E_A :=
          hD_meas.preimage (show Measurable (fun u : E (d + 1) ↦ (A, u)) from
            measurable_const.prodMk measurable_id)
        have hEA_sub : E_A ⊆ wbox (d + 1) := fun u hu ↦ (hOS.good_dir x hx (A, u) (hD_sub hu)).1
        have hEA_vol : ENNReal.ofReal μ₀ ≤ volume E_A := hD_vol A w hA.2.2.1
        set U_A : Set (Fin d → E (d + 1)) :=
          {u | (∀ j : Fin d, u j ∈ E_A) ∧ δ_det ≤ |(dirMat (makeDirVec w w' u)).det|}
        have hUA_meas : MeasurableSet U_A := by
          have hUA_eq : U_A =
              (⋂ j : Fin d, (fun u : Fin d → E (d + 1) ↦ u j) ⁻¹' E_A) ∩
                {u : Fin d → E (d + 1) | δ_det ≤ |(dirMat (makeDirVec w w' u)).det|} := by
            ext u; simp [U_A]
          rw [hUA_eq]
          refine (MeasurableSet.iInter fun j : Fin d ↦
            hEA_meas.preimage (continuous_apply j).measurable).inter ?_
          exact (isClosed_le (continuous_const : Continuous fun _ : Fin d → E (d + 1) ↦ δ_det)
            (continuous_abs.comp hdet_cont)).measurableSet
        have hUA_vol : ENNReal.ofReal ((μ₀ / 2) ^ d) ≤ volume U_A :=
          volume_good_u_ge w w' E_A hEA_meas hEA_sub μ₀ δ hμ₀ hδ hsep hEA_vol h_slab
        have hQ_eq : ∀ u : Fin d → E (d + 1),
            Q.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, u) =
              U_A.indicator (fun _ ↦ ENNReal.ofReal (f x A)) u := by
          intro u
          by_cases hu : u ∈ U_A
          · have hq : (A, u) ∈ Q := ⟨hA, hu.1, hu.2⟩
            rw [Set.indicator_of_mem hu, Set.indicator_of_mem hq]
          · have hnq : (A, u) ∉ Q := fun hq ↦ hu ⟨hq.2.1, hq.2.2⟩
            rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnq]
        simp_rw [hQ_eq]
        rw [lintegral_indicator_const hUA_meas, mul_comm]
        exact ennreal_mul_le_left hUA_vol _
      · rw [Set.indicator_of_notMem hA, mul_zero]; exact zero_le
    calc
      ∫⁻ A, ENNReal.ofReal ((μ₀ / 2) ^ d) * P_A.indicator (fun A ↦ ENNReal.ofReal (f x A)) A
          ≤ ∫⁻ A, ∫⁻ u : Fin d → E (d + 1),
              Q.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, u) := lintegral_mono h_inner_A
      _ = ∫⁻ u : Fin d → E (d + 1), ∫⁻ A : Mat (d + 2) m,
            Q.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, u) := by
        refine lintegral_lintegral_swap ?_
        exact ((ENNReal.measurable_ofReal.comp ((hOS.meas x).comp measurable_fst)).indicator
          hQ_meas).aemeasurable
  -- Step B: for each fixed u, bound the integral over A
  let W_u : Set (Fin d → E (d + 1)) := Set.univ.pi fun _ : Fin d ↦ wbox (d + 1)
  have hWu_meas : MeasurableSet W_u := MeasurableSet.univ_pi fun _ ↦ measurableSet_wbox (d + 1)
  let M_u : ℝ :=
    h ^ (2 * (m : ℝ) + ((d : ℝ) + 2) - ε) *
      (h ^ (1 - (m : ℝ) - ε)) ^ d *
      (δ_det⁻¹ * ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1))) ^ m
  have hMu_nn : 0 ≤ M_u := by positivity
  have h_stepB : ∀ u : Fin d → E (d + 1),
      ∫⁻ A : Mat (d + 2) m, Q.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, u) ≤
        W_u.indicator (fun _ ↦ ENNReal.ofReal M_u) u := by
    intro u
    by_cases hu : u ∈ W_u ∧ δ_det ≤ |(dirMat (makeDirVec w w' u)).det|
    · rw [Set.indicator_of_mem hu.1]
      let P_c : Finset (Fin d → E m) := Fintype.piFinset fun j : Fin d ↦ S x (u j)
      let radVec : Fin (d + 2) → ℝ := Fin.cons ρ₁ (Fin.cons h (fun _ : Fin d ↦ h))
      let cenVec : (Fin d → E m) → (Fin (d + 2) → E m) := fun ct ↦ Fin.cons v₀ (Fin.cons c' ct)
      let E_c : (Fin d → E m) → Set (Mat (d + 2) m) := fun ct ↦
        {A | ∀ r : Fin (d + 2), ‖slope A (makeDirVec w w' u r) - cenVec ct r‖ ≤ radVec r}
      let U_c : Set (Mat (d + 2) m) := ⋃ ct ∈ P_c, E_c ct
      have hEc_meas : ∀ ct, MeasurableSet (E_c ct) := fun ct ↦ by
        have hEq : E_c ct = ⋂ r : Fin (d + 2),
            {A : Mat (d + 2) m | ‖slope A (makeDirVec w w' u r) - cenVec ct r‖ ≤ radVec r} := by
          ext A; simp [E_c]
        rw [hEq]
        refine MeasurableSet.iInter fun r : Fin (d + 2) ↦ ?_
        have hcont : Continuous (fun A : Mat (d + 2) m ↦
            ‖slope A (makeDirVec w w' u r) - cenVec ct r‖) :=
          ((continuous_slope.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm
        exact (isClosed_le hcont
          (continuous_const : Continuous fun _ : Mat (d + 2) m ↦ radVec r)).measurableSet
      have hUc_meas : MeasurableSet U_c :=
        MeasurableSet.biUnion P_c.countable_toSet fun ct _ ↦ hEc_meas ct
      have hQ_sub : ∀ A, (A, u) ∈ Q → A ∈ U_c := by
        intro A hAu
        have hex : ∀ j : Fin d, ∃ c ∈ S x (u j), ‖slope A (u j) - c‖ ≤ h :=
          fun j ↦ (hOS.good_dir x hx (A, u j) (hD_sub (hAu.2.1 j))).2
        choose ct hct_mem hct_dist using hex
        refine Set.mem_iUnion₂.mpr ⟨ct, Fintype.mem_piFinset.mpr hct_mem, fun r ↦ ?_⟩
        refine Fin.cases ?_ (fun r' ↦ ?_) r
        · simpa [makeDirVec, cenVec, radVec] using hAu.1.1
        · refine Fin.cases ?_ (fun j ↦ ?_) r'
          · simpa [makeDirVec, cenVec, radVec] using hAu.1.2.1
          · simpa [makeDirVec, cenVec, radVec] using hct_dist j
      have hf_bound : ∀ A : Mat (d + 2) m,
          Q.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, u) ≤
            U_c.indicator (fun _ ↦ ENNReal.ofReal (h ^ (2 * (m : ℝ) + ((d : ℝ) + 2) - ε))) A := by
        intro A
        by_cases hAu : (A, u) ∈ Q
        · rw [Set.indicator_of_mem hAu, Set.indicator_of_mem (hQ_sub A hAu)]
          refine ENNReal.ofReal_le_ofReal ((hOS.cube_le x hx A).trans (le_of_eq ?_))
          congr 1; push_cast; ring
        · rw [Set.indicator_of_notMem hAu]; exact zero_le
      have hEc_vol : ∀ ct : Fin d → E m,
          volume (E_c ct) ≤
            ENNReal.ofReal ((δ_det⁻¹ * ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1))) ^ m) := by
        intro ct
        have hrad_nn : ∀ r : Fin (d + 2), 0 ≤ radVec r := by
          intro r
          refine Fin.cases hρ₁_nn (fun r' ↦ ?_) r
          refine Fin.cases hh.le (fun _ ↦ hh.le) r'
        have hv := volume_slope_balls_le (makeDirVec w w' u) δ_det hδ_det hu.2
          (cenVec ct) radVec hrad_nn
        refine hv.trans (le_of_eq ?_)
        have hprod : ∏ r : Fin (d + 2), ENNReal.ofReal (2 * radVec r) =
            ENNReal.ofReal ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1)) := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          simp only [radVec, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * h),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [hprod, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_det.le),
          ← ENNReal.ofReal_pow (by positivity)]
      have hPc_card : (P_c.card : ℝ) ≤ (h ^ (1 - (m : ℝ) - ε)) ^ d := by
        rw [Fintype.card_piFinset, Nat.cast_prod]
        calc
          ∏ j : Fin d, ((S x (u j)).card : ℝ)
              ≤ ∏ _j : Fin d, h ^ (1 - (m : ℝ) - ε) := by
            have hle : ∀ s : Finset (Fin d),
                ∏ j ∈ s, ((S x (u j)).card : ℝ) ≤ ∏ _j ∈ s, h ^ (1 - (m : ℝ) - ε) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (hOS.slopes_card x hx (u a)) ih
                  (Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg _)
                  (Real.rpow_nonneg hh.le _)
            exact hle Finset.univ
          _ = (h ^ (1 - (m : ℝ) - ε)) ^ d := by simp [Finset.prod_const]
      have hUc_vol : volume U_c ≤
          ENNReal.ofReal ((h ^ (1 - (m : ℝ) - ε)) ^ d *
            (δ_det⁻¹ * ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1))) ^ m) := by
        calc
          volume U_c ≤ ∑ ct ∈ P_c, volume (E_c ct) := measure_biUnion_finset_le P_c E_c
          _ ≤ ∑ _ct ∈ P_c,
                ENNReal.ofReal ((δ_det⁻¹ * ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1))) ^ m) :=
            Finset.sum_le_sum fun ct _ ↦ hEc_vol ct
          _ = (P_c.card : ℝ≥0∞) *
                ENNReal.ofReal ((δ_det⁻¹ * ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1))) ^ m) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ = ENNReal.ofReal (P_c.card : ℝ) *
                ENNReal.ofReal ((δ_det⁻¹ * ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1))) ^ m) := by
            rw [ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal ((h ^ (1 - (m : ℝ) - ε)) ^ d) *
                ENNReal.ofReal ((δ_det⁻¹ * ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1))) ^ m) :=
            ennreal_mul_le_right (ENNReal.ofReal_le_ofReal hPc_card) _
          _ = ENNReal.ofReal ((h ^ (1 - (m : ℝ) - ε)) ^ d *
                (δ_det⁻¹ * ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1))) ^ m) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
      calc
        ∫⁻ A, Q.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, u)
            ≤ ∫⁻ A, U_c.indicator
                (fun _ ↦ ENNReal.ofReal (h ^ (2 * (m : ℝ) + ((d : ℝ) + 2) - ε))) A :=
          lintegral_mono hf_bound
        _ = ENNReal.ofReal (h ^ (2 * (m : ℝ) + ((d : ℝ) + 2) - ε)) * volume U_c :=
          lintegral_indicator_const hUc_meas _
        _ ≤ ENNReal.ofReal (h ^ (2 * (m : ℝ) + ((d : ℝ) + 2) - ε)) *
              ENNReal.ofReal ((h ^ (1 - (m : ℝ) - ε)) ^ d *
                (δ_det⁻¹ * ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1))) ^ m) :=
          ennreal_mul_le_left hUc_vol _
        _ = ENNReal.ofReal M_u := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [M_u]; ring
    · have hzero : ∀ A : Mat (d + 2) m,
          Q.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, u) = 0 := fun A ↦ by
        refine Set.indicator_of_notMem ?_ _
        intro hAu
        apply hu
        refine ⟨fun j _ ↦ (hOS.good_dir x hx (A, u j) (hD_sub (hAu.2.1 j))).1, hAu.2.2⟩
      simp_rw [hzero]; simp
  -- Combine Step A and Step B
  have hWu_vol : volume W_u = ENNReal.ofReal ((2 : ℝ) ^ ((d + 1) * d)) := by
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure (E (d + 1)))) W_u = _
    rw [Measure.pi_pi]
    simp only [volume_wbox, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul]
  have hcomb :
      ENNReal.ofReal ((μ₀ / 2) ^ d) *
          ∫⁻ A, P_A.indicator (fun A ↦ ENNReal.ofReal (f x A)) A ≤
        ENNReal.ofReal (M_u * (2 : ℝ) ^ ((d + 1) * d)) := by
    calc
      ENNReal.ofReal ((μ₀ / 2) ^ d) * ∫⁻ A, P_A.indicator (fun A ↦ ENNReal.ofReal (f x A)) A
          ≤ ∫⁻ u : Fin d → E (d + 1), ∫⁻ A : Mat (d + 2) m,
              Q.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, u) := h_stepA
      _ ≤ ∫⁻ u : Fin d → E (d + 1), W_u.indicator (fun _ ↦ ENNReal.ofReal M_u) u :=
        lintegral_mono h_stepB
      _ = ENNReal.ofReal M_u * volume W_u := lintegral_indicator_const hWu_meas _
      _ = ENNReal.ofReal (M_u * (2 : ℝ) ^ ((d + 1) * d)) := by
        rw [hWu_vol, ← ENNReal.ofReal_mul hMu_nn]
  -- Cancel ENNReal.ofReal ((μ₀ / 2) ^ d) and simplify exponent
  have hpos_lhs : 0 < (μ₀ / 2) ^ d := pow_pos (by positivity) d
  have h_alg :
      ((μ₀ / 2) ^ d)⁻¹ * (M_u * (2 : ℝ) ^ ((d + 1) * d)) =
        C_total * h ^ (2 * ((d : ℝ) + 1) + 4 * (m : ℝ) - K₁ * ε - K₂ * η₀) := by
    have hpow_nat : ∀ (x : ℝ) (n : ℕ), (h ^ x) ^ n = h ^ ((n : ℝ) * x) := fun x n ↦ by
      rw [← Real.rpow_natCast (h ^ x) n, ← Real.rpow_mul hh.le, mul_comm]
    have hδ_det_eq : δ_det = h ^ (((d : ℝ) + 1) * η₀ + (d : ℝ) * ε) := by
      simp only [δ_det, μ₀, δ]
      rw [hpow_nat, ← Real.rpow_add hh]
      congr 1; ring
    have hinv_det : (δ_det⁻¹) ^ m = h ^ (-(m : ℝ) * (((d : ℝ) + 1) * η₀ + (d : ℝ) * ε)) := by
      rw [hδ_det_eq, ← Real.rpow_neg hh.le, hpow_nat]
      congr 1; ring
    have hinv_μ : ((μ₀ / 2) ^ d)⁻¹ = (2 : ℝ) ^ d * h ^ (-(d : ℝ) * η₀) := by
      rw [div_pow, inv_div, div_eq_mul_inv]
      dsimp only [μ₀]
      rw [hpow_nat, ← Real.rpow_neg hh.le, ← neg_mul]
    have hρ_prod : ((2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1)) ^ m =
        ((2 : ℝ) ^ (d + 2) * (2 * (m : ℝ) * ((d : ℝ) + 2) * R₀)) ^ m *
          h ^ ((m : ℝ) * ((d : ℝ) + 2 - η₀)) := by
      have h1 : (2 : ℝ) ^ (d + 2) * ρ₁ * h ^ (d + 1) =
          ((2 : ℝ) ^ (d + 2) * (2 * (m : ℝ) * ((d : ℝ) + 2) * R₀)) *
            h ^ ((d : ℝ) + 2 - η₀) := by
        simp only [ρ₁]
        have hp : h ^ (1 - η₀) * h ^ (d + 1) = h ^ ((d : ℝ) + 2 - η₀) := by
          rw [← Real.rpow_natCast h (d + 1), ← Real.rpow_add hh]
          congr 1; push_cast; ring
        calc
          (2 : ℝ) ^ (d + 2) * (2 * (m : ℝ) * ((d : ℝ) + 2) * R₀ * h ^ (1 - η₀)) * h ^ (d + 1)
              = ((2 : ℝ) ^ (d + 2) * (2 * (m : ℝ) * ((d : ℝ) + 2) * R₀)) *
                  (h ^ (1 - η₀) * h ^ (d + 1)) := by ring
          _ = _ := by rw [hp]
      rw [h1, mul_pow, hpow_nat]
    rw [hinv_μ]
    simp only [M_u]
    rw [mul_pow, hinv_det, hρ_prod, hpow_nat]
    have hexp_combine :
        h ^ (-(d : ℝ) * η₀) *
          (h ^ (2 * (m : ℝ) + ((d : ℝ) + 2) - ε) * h ^ ((d : ℝ) * (1 - (m : ℝ) - ε)) *
            (h ^ (-(m : ℝ) * (((d : ℝ) + 1) * η₀ + (d : ℝ) * ε)) *
              h ^ ((m : ℝ) * ((d : ℝ) + 2 - η₀)))) =
          h ^ (2 * ((d : ℝ) + 1) + 4 * (m : ℝ) - K₁ * ε - K₂ * η₀) := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hh]
      congr 1; simp only [K₁, K₂]; ring
    calc
      (2 : ℝ) ^ d * h ^ (-(d : ℝ) * η₀) *
          (h ^ (2 * (m : ℝ) + ((d : ℝ) + 2) - ε) * h ^ ((d : ℝ) * (1 - (m : ℝ) - ε)) *
              (h ^ (-(m : ℝ) * (((d : ℝ) + 1) * η₀ + (d : ℝ) * ε)) *
                (((2 : ℝ) ^ (d + 2) * (2 * (m : ℝ) * ((d : ℝ) + 2) * R₀)) ^ m *
                  h ^ ((m : ℝ) * ((d : ℝ) + 2 - η₀)))) *
            (2 : ℝ) ^ ((d + 1) * d))
          = C_total *
            (h ^ (-(d : ℝ) * η₀) *
              (h ^ (2 * (m : ℝ) + ((d : ℝ) + 2) - ε) * h ^ ((d : ℝ) * (1 - (m : ℝ) - ε)) *
                (h ^ (-(m : ℝ) * (((d : ℝ) + 1) * η₀ + (d : ℝ) * ε)) *
                  h ^ ((m : ℝ) * ((d : ℝ) + 2 - η₀))))) := by
        simp only [C_total]; ring
      _ = C_total * h ^ (2 * ((d : ℝ) + 1) + 4 * (m : ℝ) - K₁ * ε - K₂ * η₀) := by
        rw [hexp_combine]
  have hmul := ennreal_mul_le_left hcomb (ENNReal.ofReal ((μ₀ / 2) ^ d))⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos_lhs).ne' ENNReal.ofReal_ne_top,
    one_mul] at hmul
  refine hmul.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos hpos_lhs, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_lhs.le), h_alg]

/-! ### Step 4 & 5: Measurable thickening, overlap count, and assembly -/

private lemma exists_measurable_thickening {k : ℕ} (S_y : E k → Finset (E m))
    (h r : ℝ) (hh : 0 < h) (hr : 0 ≤ r)
    (hU : MeasurableSet {p : E k × E m | ∃ c ∈ S_y p.1, ‖p.2 - c‖ ≤ h}) :
    ∃ V : Set (E k × E m), MeasurableSet V ∧
      ({p : E k × E m | ∃ c ∈ S_y p.1, ‖p.2 - c‖ ≤ r} ⊆ V) ∧
      (V ⊆ {p : E k × E m | ∃ c ∈ S_y p.1, ‖p.2 - c‖ ≤ r + h}) := by
  have hcov : Metric.closedBall (0 : E m) r ⊆
      ⋃ t ∈ Metric.closedBall (0 : E m) r, Metric.ball t h :=
    fun u hu ↦ Set.mem_biUnion hu (Metric.mem_ball_self hh)
  obtain ⟨T, hT_sub, hT_fin, hT_cov⟩ := (isCompact_closedBall (0 : E m) r).elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) hcov
  set U : Set (E k × E m) := {p | ∃ c ∈ S_y p.1, ‖p.2 - c‖ ≤ h}
  refine ⟨⋃ t ∈ T, (fun p : E k × E m ↦ (p.1, p.2 - t)) ⁻¹' U, ?_, ?_, ?_⟩
  · refine MeasurableSet.biUnion hT_fin.countable fun t _ ↦ ?_
    exact hU.preimage (continuous_fst.prodMk (continuous_snd.sub continuous_const)).measurable
  · intro p ⟨c, hcS, hdist⟩
    have hmem : p.2 - c ∈ Metric.closedBall (0 : E m) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hdist
    obtain ⟨t, htT, ht_ball⟩ := Set.mem_iUnion₂.mp (hT_cov hmem)
    refine Set.mem_iUnion₂.mpr ⟨t, htT, c, hcS, ?_⟩
    have hlt : ‖(p.2 - c) - t‖ < h := by simpa [dist_eq_norm] using ht_ball
    have heq : p.2 - t - c = (p.2 - c) - t := by abel
    rw [heq]; exact hlt.le
  · intro p hp
    obtain ⟨t, htT, c, hcS, hdist⟩ := Set.mem_iUnion₂.mp hp
    have ht_norm : ‖t‖ ≤ r := by
      have ht_mem : t ∈ Metric.closedBall (0 : E m) r := hT_sub htT
      simpa [Metric.mem_closedBall, dist_zero_right] using ht_mem
    refine ⟨c, hcS, ?_⟩
    have heq : p.2 - c = (p.2 - t - c) + t := by abel
    rw [heq]
    calc
      ‖(p.2 - t - c) + t‖ ≤ ‖p.2 - t - c‖ + ‖t‖ := norm_add_le _ _
      _ ≤ h + r := add_le_add hdist ht_norm
      _ = r + h := add_comm h r

private lemma overlap_count_le (hm : 1 ≤ m) {R h : ℝ} (hR : 1 ≤ R) (hh : 0 < h)
    (F : Finset (E m))
    (hsep : ∀ c ∈ F, ∀ c' ∈ F, c ≠ c' → R⁻¹ * h ≤ ‖c - c'‖)
    (v : E m) :
    (((F.filter fun c' ↦ ‖v - c'‖ ≤ (R + 2) * h).card : ℝ)) ≤
      (2 * (m : ℝ) * R * (R + 3)) ^ m := by
  set N := F.filter fun c' ↦ ‖v - c'‖ ≤ (R + 2) * h
  set ρ : ℝ := R⁻¹ * h / (2 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρ_pos : 0 < ρ := by positivity
  let Q : E m → Set (E m) := fun c' ↦ {z : E m | ∀ i : Fin m, |z i - c' i| < ρ}
  let Big : Set (E m) := {z : E m | ∀ i : Fin m, |z i - v i| ≤ (R + 3) * h}
  have hQ_meas : ∀ c', MeasurableSet (Q c') := fun c' ↦ by
    have hq : Q c' = ⋂ i : Fin m, {z : E m | |z i - c' i| < ρ} := by ext z; simp [Q]
    rw [hq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hcont : Continuous (fun z : E m ↦ |z i - c' i|) :=
      continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).sub continuous_const)
    exact (isOpen_lt hcont (continuous_const : Continuous fun _ : E m ↦ ρ)).measurableSet
  have hQ_disj : Set.PairwiseDisjoint (N : Set (E m)) Q := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (Q c₁) (Q c₂)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have h1 : c₁ ∈ F := (Finset.mem_filter.mp hc₁).1
    have h2 : c₂ ∈ F := (Finset.mem_filter.mp hc₂).1
    have hlt : ‖c₁ - c₂‖ < R⁻¹ * h := by
      calc
        ‖c₁ - c₂‖ ≤ ∑ i : Fin m, |(c₁ - c₂) i| := norm_le_sum_abs _
        _ < ∑ _i : Fin m, (2 * ρ) := by
          haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
          have htri : |c₁ i - c₂ i| ≤ |c₁ i - z i| + |z i - c₂ i| := by
            simpa [sub_add_sub_cancel] using abs_add_le (c₁ i - z i) (z i - c₂ i)
          have h1' : |c₁ i - z i| < ρ := by simpa [abs_sub_comm] using hz₁ i
          have h2' : |z i - c₂ i| < ρ := hz₂ i
          change |c₁ i - c₂ i| < 2 * ρ
          linarith
        _ = (m : ℝ) * (2 * ρ) := by simp
        _ = R⁻¹ * h := by simp only [ρ]; field_simp [hm_pos.ne']
    linarith [hsep c₁ h1 c₂ h2 hne]
  have hQ_sub : ∀ c' ∈ N, Q c' ⊆ Big := by
    intro c' hc' z hz i
    have hc_dist : ‖v - c'‖ ≤ (R + 2) * h := (Finset.mem_filter.mp hc').2
    have hci : |c' i - v i| ≤ (R + 2) * h := by
      have := abs_apply_le_norm (v - c') i
      simpa [abs_sub_comm] using this.trans hc_dist
    have hρ_le : ρ ≤ h := by
      simp only [ρ]
      have h1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h2 : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
      calc
        R⁻¹ * h / (2 * (m : ℝ)) ≤ 1 * h / 1 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 hh.le) zero_lt_one h2
        _ = h := by ring
    have htri : |z i - v i| ≤ |z i - c' i| + |c' i - v i| := by
      simpa [sub_add_sub_cancel] using abs_add_le (z i - c' i) (c' i - v i)
    linarith [hz i]
  have hQ_vol : ∀ c', volume (Q c') = ENNReal.ofReal ((2 * ρ) ^ m) := fun c' ↦ by
    rw [volume_E_eq_pi]
    have hpre : (WithLp.toLp 2 : (Fin m → ℝ) → E m) ⁻¹' Q c' =
        Set.univ.pi fun i : Fin m ↦ Set.Ioo (c' i - ρ) (c' i + ρ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo, Set.mem_setOf_eq, Q, abs_lt,
        WithLp.ofLp_toLp]
      constructor <;> intro hx i <;> constructor <;> linarith [(hx i).1, (hx i).2]
    rw [hpre]
    change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    have hlen : ∀ i : Fin m, volume (Set.Ioo (c' i - ρ) (c' i + ρ)) = ENNReal.ofReal (2 * ρ) :=
      fun i ↦ by rw [Real.volume_Ioo]; congr 1; ring
    simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  have hBig_vol : volume Big = ENNReal.ofReal ((2 * (R + 3) * h) ^ m) := by
    rw [volume_E_eq_pi]
    have hpre : (WithLp.toLp 2 : (Fin m → ℝ) → E m) ⁻¹' Big =
        Set.univ.pi fun i : Fin m ↦ Set.Icc (v i - (R + 3) * h) (v i + (R + 3) * h) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Set.mem_setOf_eq, Big, abs_le,
        WithLp.ofLp_toLp]
      constructor <;> intro hx i <;> constructor <;> linarith [(hx i).1, (hx i).2]
    rw [hpre]
    change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    have hlen : ∀ i : Fin m,
        volume (Set.Icc (v i - (R + 3) * h) (v i + (R + 3) * h)) =
          ENNReal.ofReal (2 * (R + 3) * h) :=
      fun i ↦ by rw [Real.volume_Icc]; congr 1; ring
    simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  have hvol_ineq :
      ENNReal.ofReal ((N.card : ℝ) * (2 * ρ) ^ m) ≤ ENNReal.ofReal ((2 * (R + 3) * h) ^ m) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← hBig_vol]
    calc
      (N.card : ℝ≥0∞) * ENNReal.ofReal ((2 * ρ) ^ m)
          = ∑ c' ∈ N, volume (Q c') := by simp [hQ_vol, nsmul_eq_mul]
      _ = volume (⋃ c' ∈ N, Q c') :=
        (measure_biUnion_finset hQ_disj (fun c' _ ↦ hQ_meas c')).symm
      _ ≤ volume Big := measure_mono (Set.iUnion₂_subset hQ_sub)
  have hreal : (N.card : ℝ) * (2 * ρ) ^ m ≤ (2 * (R + 3) * h) ^ m :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_ineq
  have h2ρ_pos : 0 < (2 * ρ) ^ m := pow_pos (by positivity) m
  have hdiv : (2 * (R + 3) * h) ^ m / (2 * ρ) ^ m = (2 * (m : ℝ) * R * (R + 3)) ^ m := by
    rw [← div_pow]
    congr 1
    simp only [ρ]
    field_simp [hm_pos.ne', hh.ne', (by linarith : (0 : ℝ) < R).ne']
  rw [← hdiv, le_div_iff₀ h2ρ_pos]
  exact hreal

/-! ### Main theorem (8.10) -/

/-- (8.10): the lower bound with a new matrix. -/
theorem count_fresh (hl : 2 ≤ l) (hm : 1 ≤ m) : ∃ c : ℝ, 1 ≤ c ∧ ∀ ε : ℝ, 0 < ε → c * ε ≤ 1 / 100 →
    ∀ R : ℝ, 1 ≤ R → ∃ R' h₀ : ℝ, 1 ≤ R' ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (X : Finset (Z (l + 1) m)) (f : Z (l + 1) m → Mat (l + 1) m → ℝ)
        (S : Z (l + 1) m → E l → Finset (E m)) (G : Z (l + 1) m → Set (Mat (l + 1) m × E l)),
        h < h₀ → OneScale l m R ε h X f S G →
          ENNReal.ofReal (h ^ (-(m : ℝ) + c * ε)) ≤ freshSum l m R' (c * ε) h X f S := by
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 1 := ⟨l - 1, by omega⟩
  obtain ⟨c₀, hc₀, hcp⟩ := count_pairs (l := d + 1) (m := m) hl hm
  let K₁ : ℝ := ((d : ℝ) + 1) * (1 : ℝ) + (m : ℝ) * (d : ℝ)
  let K₂ : ℝ := (m : ℝ) * ((d : ℝ) + 2) + (d : ℝ)
  let c : ℝ := c₀ + K₁ + K₂ * c₀ + 3
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hc_ge_1 : 1 ≤ c := by
    have : 0 ≤ K₂ * c₀ := by positivity
    linarith
  have hc_ge_c₀ : c₀ ≤ c := by
    have : 0 ≤ K₂ * c₀ := by positivity
    linarith
  have hc_ge_c₀_add : c₀ + 1 ≤ c := by
    have : 0 ≤ K₂ * c₀ := by positivity
    linarith
  refine ⟨c, hc_ge_1, fun ε hε hcε R hR ↦ ?_⟩
  have hc₀ε : c₀ * ε ≤ 1 / 100 := by nlinarith
  obtain ⟨R₀, h₀_pairs, hR₀, hh₀_pairs, h_pairs⟩ := hcp ε hε hc₀ε R hR
  let R' : ℝ := max (R₀ + 1) (R + 3)
  have hR'_ge_1 : 1 ≤ R' := le_trans (by linarith) (le_max_left _ _)
  have hR'_ge_R₀ : R₀ + 1 ≤ R' := le_max_left _ _
  have hR'_ge_R : R + 3 ≤ R' := le_max_right _ _
  let η₀ : ℝ := c₀ * ε
  let η : ℝ := c * ε
  have hη₀_le_η : η₀ ≤ η := by nlinarith
  have hη_sub : ε ≤ η - η₀ := by nlinarith
  let C_total : ℝ :=
    ((2 : ℝ) ^ (d + 2) * (2 * (m : ℝ) * ((d : ℝ) + 2) * R₀)) ^ m *
      (2 : ℝ) ^ ((d + 1) * d) * (2 : ℝ) ^ d
  let C_ov : ℝ := (2 * (m : ℝ) * R * (R + 3)) ^ m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hC_total_pos : 0 < C_total := by positivity
  have hC_ov_pos : 0 < C_ov := by positivity
  -- Choose h₀ small enough to absorb all constants
  obtain ⟨h₁, hh₁, h_bound1⟩ :=
    exists_pos_rpow_le (2 * ((d : ℝ) + 2) * R₀) (1 - η₀) (by positivity) (by linarith)
  obtain ⟨h₂, hh₂, h_bound2⟩ :=
    exists_pos_rpow_le (2 * (m : ℝ) * ((d : ℝ) + 2)) ε (by positivity) hε
  obtain ⟨h₃, hh₃, h_bound3⟩ :=
    exists_pos_rpow_le ((2 : ℝ) ^ (d + 2) * ((d : ℝ) + 1)) ε (by positivity) hε
  obtain ⟨h₄, hh₄, h_bound4⟩ :=
    exists_pos_rpow_le (C_total * C_ov) ε (by positivity) hε
  let h₀ : ℝ := min h₀_pairs (min 1 (min h₁ (min h₂ (min h₃ h₄))))
  have hh₀ : 0 < h₀ :=
    lt_min hh₀_pairs (lt_min zero_lt_one (lt_min hh₁ (lt_min hh₂ (lt_min hh₃ hh₄))))
  refine ⟨R', h₀, hR'_ge_1, hh₀, fun h X f S G hh_lt hOS ↦ ?_⟩
  have hh : 0 < h := hOS.h_pos
  have hh1 : h < 1 := hOS.h_lt
  have hh_pairs : h < h₀_pairs := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_h1 : h < h₁ :=
    lt_of_lt_of_le hh_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_h2 : h < h₂ :=
    lt_of_lt_of_le hh_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hh_h3 : h < h₃ :=
    lt_of_lt_of_le hh_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hh_h4 : h < h₄ :=
    lt_of_lt_of_le hh_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have h_small1 : (((d + 1 : ℕ) : ℝ) + 1) * R₀ * h ^ (1 - η₀) ≤ 1 / 2 := by
    have hb := h_bound1 h hh hh_h1
    have hcast : (((d + 1 : ℕ) : ℝ) + 1) = (d : ℝ) + 2 := by push_cast; ring
    rw [hcast]; linarith
  have h_small2 : 2 * (m : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) * h ^ (η - η₀) ≤ 1 := by
    have hb := h_bound2 h hh hh_h2
    have hpow : h ^ (η - η₀) ≤ h ^ ε :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1.le hη_sub
    have hcast : (((d + 1 : ℕ) : ℝ) + 1) = (d : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hb
  have h_slab : (2 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) * h ^ (η₀ + ε) ≤ h ^ η₀ / 2 := by
    have hb := h_bound3 h hh hh_h3
    rw [Real.rpow_add hh]
    have h2 : (2 : ℝ) ^ (d + 2) = 2 * (2 : ℝ) ^ (d + 1) := by ring
    rw [h2] at hb
    have hmul := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hh.le η₀)
    have hrew : (2 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) * (h ^ η₀ * h ^ ε) =
        (1 / 2 : ℝ) * (h ^ η₀ * (2 * (2 : ℝ) ^ (d + 1) * ((d : ℝ) + 1) * h ^ ε)) := by ring
    linarith
  have h_absorb : C_total * C_ov * h ^ ε ≤ 1 := h_bound4 h hh hh_h4
  -- Obtain D from count_pairs
  obtain ⟨D, hD_spec, hD_vol, hpair_lo⟩ := h_pairs h X f S G hh_pairs hOS
  -- Define the pair predicate and T₁
  let P_pair (x y : Z (d + 2) m) : Set (Mat (d + 2) m × E (d + 1) × E (d + 1)) :=
    {q | ‖quot q.2.1 (slope q.1 q.2.1) (y - x)‖ ≤ R₀ * h ^ 2 ∧
      h ^ (1 + η₀) ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ h ^ (1 - η₀) ∧ h ^ η₀ ≤ ‖q.2.1 - q.2.2‖ ∧
      (q.1, q.2.1) ∈ D x ∧ (q.1, q.2.2) ∈ D x ∧ (q.1, q.2.1) ∈ D y ∧ (q.1, q.2.2) ∈ D y}
  have hP_meas : ∀ x ∈ X, ∀ y ∈ X, MeasurableSet (P_pair x y) := by
    intro x hx y hy
    have hq_meas : Measurable (fun q : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦
        quot q.2.1 (slope q.1 q.2.1) (y - x)) := by
      have h1 : Measurable (fun q : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦
          ((q.2.1, slope q.1 q.2.1), y - x)) :=
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_slope.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).prodMk
          measurable_const
      exact measurable_quot.comp h1
    have hsep_cont : Continuous (fun q : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦
        ‖q.2.1 - q.2.2‖) :=
      ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).norm
    have hP_eq : P_pair x y =
        {q : Mat (d + 2) m × E (d + 1) × E (d + 1) |
          ‖quot q.2.1 (slope q.1 q.2.1) (y - x)‖ ≤ R₀ * h ^ 2} ∩
        ({q | h ^ (1 + η₀) ≤ ‖y - x‖} ∩
          ({q | ‖y - x‖ ≤ h ^ (1 - η₀)} ∩
            ({q | h ^ η₀ ≤ ‖q.2.1 - q.2.2‖} ∩
              (((fun q : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦ (q.1, q.2.1)) ⁻¹' D x) ∩
                (((fun q : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦ (q.1, q.2.2)) ⁻¹' D x) ∩
                  (((fun q : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦ (q.1, q.2.1)) ⁻¹' D y) ∩
                    ((fun q : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦ (q.1, q.2.2)) ⁻¹' D y))))))) := by
      ext q; rfl
    rw [hP_eq]
    refine (measurableSet_le hq_meas.norm
      (measurable_const : Measurable fun _ : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦ R₀ * h ^ 2)).inter ?_
    refine (MeasurableSet.const _).inter ?_
    refine (MeasurableSet.const _).inter ?_
    refine (isClosed_le
      (continuous_const : Continuous fun _ : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦ h ^ η₀)
      hsep_cont).measurableSet.inter ?_
    have hm_fst : Measurable (fun q : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦ (q.1, q.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hm_snd : Measurable (fun q : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦ (q.1, q.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    refine ((hD_spec x hx).2.preimage hm_fst).inter ?_
    refine ((hD_spec x hx).2.preimage hm_snd).inter ?_
    refine ((hD_spec y hy).2.preimage hm_fst).inter ?_
    exact (hD_spec y hy).2.preimage hm_snd
  let T₁ : ℝ≥0∞ :=
    ∑ x ∈ X, ∑ y ∈ X, ∫⁻ A : Mat (d + 2) m, ∫⁻ w in wbox (d + 1), ∫⁻ w' in wbox (d + 1),
      (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w')
  -- Step 1: lower bound T₁ from count_pairs and cube_le
  have hpair_le_T1 :
      pairSum (d + 1) m R₀ η₀ h X f D ≤
        ENNReal.ofReal (h ^ (2 * (m : ℝ) + ((d + 1 : ℕ) + 1) - ε)) * T₁ := by
    simp only [pairSum, T₁, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun A ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w' ↦ ?_
    by_cases hmem : (A, w, w') ∈ P_pair x y
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm (f x A) (f y A)]
      exact mul_le_mul_of_nonneg_right (hOS.cube_le y hy A) (hOS.nonneg x A)
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
  have hT1_lo : ENNReal.ofReal (h ^ (-1 + η₀ + ε)) ≤ T₁ := by
    have hcomb := hpair_lo.trans hpair_le_T1
    have hpos : 0 < h ^ (2 * (m : ℝ) + ((d + 1 : ℕ) + 1) - ε) := Real.rpow_pos_of_pos hh _
    have hmul := ennreal_mul_le_left hcomb (ENNReal.ofReal (h ^ (2 * (m : ℝ) + ((d + 1 : ℕ) + 1) - ε)))⁻¹
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,
      one_mul] at hmul
    refine le_trans ?_ hmul
    rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    congr 1; simp only [η₀]; push_cast; ring
  -- Step 4 & 5: upper bound T₁ by const * freshSum
  let factor : ℝ := C_total * C_ov * h ^ ((m : ℝ) - 1 - (K₁ + 1) * ε - K₂ * η₀)
  have hfactor_nn : 0 ≤ factor := by positivity
  have hT1_le : T₁ ≤ ENNReal.ofReal factor * freshSum (d + 1) m R' η h X f S := by
    simp only [T₁, freshSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
    -- Swap A inside w and w' on the T₁ side
    have hF_meas : Measurable (fun q : Mat (d + 2) m × E (d + 1) × E (d + 1) ↦
        (P_pair x y).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) q) :=
      (ENNReal.measurable_ofReal.comp ((hOS.meas x).comp measurable_fst)).indicator (hP_meas x hx y hy)
    have hswap1 :
        (∫⁻ A : Mat (d + 2) m, ∫⁻ w in wbox (d + 1), ∫⁻ w' in wbox (d + 1),
          (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w')) =
        ∫⁻ w in wbox (d + 1), ∫⁻ w' in wbox (d + 1), ∫⁻ A : Mat (d + 2) m,
          (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w') := by
      have h1 : ∀ A : Mat (d + 2) m,
          (∫⁻ w in wbox (d + 1), ∫⁻ w' in wbox (d + 1),
            (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w')) =
          ∫⁻ p : E (d + 1) × E (d + 1),
            (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, p)
              ∂((volume.restrict (wbox (d + 1))).prod (volume.restrict (wbox (d + 1)))) := fun A ↦ by
        rw [lintegral_prod]
        exact (hF_meas.comp (show Measurable (fun p : E (d + 1) × E (d + 1) ↦ (A, p)) from
          measurable_const.prodMk measurable_id)).aemeasurable
      simp_rw [h1]
      rw [lintegral_lintegral_swap hF_meas.aemeasurable]
      rw [lintegral_prod]
      exact hF_meas.lintegral_prod_left'.aemeasurable
    rw [hswap1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    -- Build measurable thickening V_y of S y
    obtain ⟨V_y, hVy_meas, hVy_lo, hVy_hi⟩ :=
      exists_measurable_thickening (S y) h ((R + 2) * h) hh (by positivity) (hOS.slopes_meas y hy)
    -- Bound for each fixed w ∈ wbox (d + 1)
    refine setLIntegral_mono' (measurableSet_wbox (d + 1)) fun w hw ↦ ?_
    by_cases hadm : Adm (d + 1) m R' η h S x y w
    · -- Case 1: Adm holds at w
      set W_y : Set (Mat (d + 2) m × E (d + 1)) := {p | (p.2, slope p.1 p.2) ∈ V_y}
      have hWy_meas : MeasurableSet W_y :=
        hVy_meas.preimage (measurable_snd.prodMk measurable_slope)
      have h_for_w' : ∀ w' ∈ wbox (d + 1),
          (∫⁻ A : Mat (d + 2) m,
            (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w')) ≤
          ENNReal.ofReal factor *
            ∫⁻ B : Mat (d + 2) m, W_y.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (B, w') := by
        intro w' hw'
        by_cases hsep_w : h ^ η₀ ≤ ‖w - w'‖
        · set ρ₁ : ℝ := (2 * (m : ℝ) * ((d : ℝ) + 2) * R₀) * h ^ (1 - η₀)
          set v₀ : E m := ((y - x).1 0)⁻¹ • (y - x).2
          let P_c (c' : E m) : Set (Mat (d + 2) m) :=
            {A | ‖slope A w - v₀‖ ≤ ρ₁ ∧ ‖slope A w' - c'‖ ≤ h ∧ (A, w) ∈ D x ∧ (A, w') ∈ D x}
          have hPc_meas : ∀ c', MeasurableSet (P_c c') := fun c' ↦ by
            have hc1 : Continuous (fun A : Mat (d + 2) m ↦ ‖slope A w - v₀‖) :=
              ((continuous_slope.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm
            have hc2 : Continuous (fun A : Mat (d + 2) m ↦ ‖slope A w' - c'‖) :=
              ((continuous_slope.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm
            have hm1 : Measurable (fun A : Mat (d + 2) m ↦ (A, w)) :=
              measurable_id.prodMk measurable_const
            have hm2 : Measurable (fun A : Mat (d + 2) m ↦ (A, w')) :=
              measurable_id.prodMk measurable_const
            have hPc_eq : P_c c' =
                {A : Mat (d + 2) m | ‖slope A w - v₀‖ ≤ ρ₁} ∩
                ({A : Mat (d + 2) m | ‖slope A w' - c'‖ ≤ h} ∩
                  ((fun A : Mat (d + 2) m ↦ (A, w)) ⁻¹' D x ∩
                    (fun A : Mat (d + 2) m ↦ (A, w')) ⁻¹' D x)) := by
              ext A; rfl
            rw [hPc_eq]
            refine (isClosed_le hc1 (continuous_const : Continuous fun _ : Mat (d + 2) m ↦ ρ₁)).measurableSet.inter ?_
            refine (isClosed_le hc2 (continuous_const : Continuous fun _ : Mat (d + 2) m ↦ h)).measurableSet.inter ?_
            exact ((hD_spec x hx).2.preimage hm1).inter ((hD_spec x hx).2.preimage hm2)
          -- Pointwise cover by sum over c' ∈ S y w'
          have h_cov_A : ∀ A : Mat (d + 2) m,
              (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w') ≤
                ∑ c' ∈ S y w', (P_c c').indicator (fun A ↦ ENNReal.ofReal (f x A)) A := by
            intro A
            by_cases hA_pair : (A, w, w') ∈ P_pair x y
            · by_cases hA_box : A ∈ box (d + 2) m 1
              · rw [Set.indicator_of_mem hA_pair]
                obtain ⟨c', hc'S, hc'_dist⟩ :=
                  (hOS.good_dir y hy (A, w') ((hD_spec y hy).1 hA_pair.2.2.2.2.2.2.2)).2
                have hcx := (hOS.good_dir x hx (A, w) ((hD_spec x hx).1 hA_pair.2.2.2.2.1)).2
                have hgeom := pair_implies_adm_and_slope_ball hm hh hh1 hR₀ hR'_ge_R₀ hη₀_le_η
                  h_small1 h_small2 hA_box hw hA_pair.1 hA_pair.2.1 hA_pair.2.2.1 hcx
                have hA_Pc : A ∈ P_c c' := by
                  refine ⟨?_, hc'_dist, hA_pair.2.2.2.2.1, hA_pair.2.2.2.2.2.1⟩
                  have hcast : (((d + 1 : ℕ) : ℝ) + 1) = (d : ℝ) + 2 := by push_cast; ring
                  simpa only [ρ₁, v₀, hcast] using hgeom.2.2
                have hle_term := Finset.single_le_sum (f := fun c' ↦
                    (P_c c').indicator (fun A ↦ ENNReal.ofReal (f x A)) A)
                  (fun _ _ ↦ zero_le) hc'S
                rwa [Set.indicator_of_mem hA_Pc] at hle_term
              · rw [Set.indicator_of_mem hA_pair, hOS.chart x A hA_box, ENNReal.ofReal_zero]
                exact zero_le
            · rw [Set.indicator_of_notMem hA_pair]; exact zero_le
          -- Bound each term a(c') by const * integral over B near c'
          have h_each_c' : ∀ c' ∈ S y w',
              (∫⁻ A : Mat (d + 2) m, (P_c c').indicator (fun A ↦ ENNReal.ofReal (f x A)) A) ≤
                ENNReal.ofReal (C_total * h ^ ((m : ℝ) - 1 - (K₁ + 1) * ε - K₂ * η₀)) *
                  ∫⁻ B : Mat (d + 2) m,
                    {B : Mat (d + 2) m | ‖slope B w' - c'‖ ≤ (R + 2) * h}.indicator
                      (fun B ↦ ENNReal.ofReal (f x B)) B := by
            intro c' hc'S
            by_cases hne : (P_c c').Nonempty
            · obtain ⟨A₀, hA₀⟩ := hne
              obtain ⟨c, hcS, hc_dist⟩ :=
                (hOS.good_dir x hx (A₀, w') ((hD_spec x hx).1 hA₀.2.2.2)).2
              have hcc' : ‖c - c'‖ ≤ 2 * h := by
                have htri : ‖c - c'‖ ≤ ‖c - slope A₀ w'‖ + ‖slope A₀ w' - c'‖ := by
                  simpa [sub_add_sub_cancel] using norm_add_le (c - slope A₀ w') (slope A₀ w' - c')
                rw [norm_sub_rev c (slope A₀ w')] at htri
                linarith [hA₀.2.1]
              have hsub_B : {B : Mat (d + 2) m | ‖slope B w' - c‖ ≤ R * h} ⊆
                  {B : Mat (d + 2) m | ‖slope B w' - c'‖ ≤ (R + 2) * h} := fun B hB ↦ by
                have hB' : ‖slope B w' - c‖ ≤ R * h := hB
                have htri : ‖slope B w' - c'‖ ≤ ‖slope B w' - c‖ + ‖c - c'‖ := by
                  simpa [sub_add_sub_cancel] using norm_add_le (slope B w' - c) (c - c')
                show ‖slope B w' - c'‖ ≤ (R + 2) * h
                linarith
              have hheavy :
                  ENNReal.ofReal (h ^ (2 * ((d : ℝ) + 1) + 3 * (m : ℝ) + 1 + ε)) ≤
                    ∫⁻ B : Mat (d + 2) m,
                      {B : Mat (d + 2) m | ‖slope B w' - c'‖ ≤ (R + 2) * h}.indicator
                        (fun B ↦ ENNReal.ofReal (f x B)) B := by
                have hsh := hOS.slopes_heavy x hx w' hw' c hcS
                have hcast_exp : 2 * (((d + 1 : ℕ) : ℝ) + 1 + (m : ℝ)) + (m : ℝ) - 1 + ε =
                    2 * ((d : ℝ) + 1) + 3 * (m : ℝ) + 1 + ε := by push_cast; ring
                rw [hcast_exp] at hsh
                have hs_meas : MeasurableSet {B : Mat (d + 2) m | ‖slope B w' - c‖ ≤ R * h} := by
                  have hc : Continuous (fun B : Mat (d + 2) m ↦ ‖slope B w' - c‖) :=
                    ((continuous_slope.comp (continuous_id.prodMk continuous_const)).sub
                      continuous_const).norm
                  exact (isClosed_le hc
                    (continuous_const : Continuous fun _ : Mat (d + 2) m ↦ R * h)).measurableSet
                have hint_eq :
                    ENNReal.ofReal (∫ B in {B : Mat (d + 2) m | ‖slope B w' - c‖ ≤ R * h}, f x B) =
                      ∫⁻ B in {B : Mat (d + 2) m | ‖slope B w' - c‖ ≤ R * h},
                        ENNReal.ofReal (f x B) :=
                  ofReal_integral_eq_lintegral_ofReal (integrable_of_oneScale hOS hx).integrableOn
                    (ae_of_all _ fun B ↦ hOS.nonneg x B)
                calc
                  ENNReal.ofReal (h ^ (2 * ((d : ℝ) + 1) + 3 * (m : ℝ) + 1 + ε))
                      ≤ ENNReal.ofReal (∫ B in {B : Mat (d + 2) m | ‖slope B w' - c‖ ≤ R * h}, f x B) :=
                    ENNReal.ofReal_le_ofReal hsh
                  _ = ∫⁻ B in {B : Mat (d + 2) m | ‖slope B w' - c‖ ≤ R * h},
                        ENNReal.ofReal (f x B) := hint_eq
                  _ = ∫⁻ B, {B : Mat (d + 2) m | ‖slope B w' - c‖ ≤ R * h}.indicator
                        (fun B ↦ ENNReal.ofReal (f x B)) B :=
                    (lintegral_indicator hs_meas _).symm
                  _ ≤ ∫⁻ B, {B : Mat (d + 2) m | ‖slope B w' - c'‖ ≤ (R + 2) * h}.indicator
                        (fun B ↦ ENNReal.ofReal (f x B)) B := by
                    refine lintegral_mono fun B ↦ ?_
                    by_cases hB : B ∈ {B : Mat (d + 2) m | ‖slope B w' - c‖ ≤ R * h}
                    · rw [Set.indicator_of_mem hB, Set.indicator_of_mem (hsub_B hB)]
                    · rw [Set.indicator_of_notMem hB]; exact zero_le
              have ha_ub := bound_a_cprime hm hOS hε hR₀ h_slab hx (hD_spec x hx).1 (hD_spec x hx).2
                (hD_vol x hx) w w' hsep_w v₀ c'
              refine ha_ub.trans ?_
              have hexp_eq :
                  C_total * h ^ (2 * ((d : ℝ) + 1) + 4 * (m : ℝ) - K₁ * ε - K₂ * η₀) =
                    (C_total * h ^ ((m : ℝ) - 1 - (K₁ + 1) * ε - K₂ * η₀)) *
                      h ^ (2 * ((d : ℝ) + 1) + 3 * (m : ℝ) + 1 + ε) := by
                rw [mul_assoc C_total, ← Real.rpow_add hh]
                congr 2; ring
              change ENNReal.ofReal
                (C_total * h ^ (2 * ((d : ℝ) + 1) + 4 * (m : ℝ) - K₁ * ε - K₂ * η₀)) ≤ _
              rw [hexp_eq, ENNReal.ofReal_mul (by positivity)]
              exact ennreal_mul_le_left hheavy _
            · rw [Set.not_nonempty_iff_eq_empty] at hne
              simp [hne]
          -- Sum over c' ∈ S y w' and apply overlap bound
          calc
            ∫⁻ A : Mat (d + 2) m,
                (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w')
                ≤ ∫⁻ A : Mat (d + 2) m,
                    ∑ c' ∈ S y w', (P_c c').indicator (fun A ↦ ENNReal.ofReal (f x A)) A :=
              lintegral_mono h_cov_A
            _ = ∑ c' ∈ S y w',
                  ∫⁻ A : Mat (d + 2) m, (P_c c').indicator (fun A ↦ ENNReal.ofReal (f x A)) A :=
              lintegral_finset_sum_aux (S y w')
                (fun c' A ↦ (P_c c').indicator (fun A ↦ ENNReal.ofReal (f x A)) A)
                fun c' _ ↦
                  (ENNReal.measurable_ofReal.comp (hOS.meas x)).indicator (hPc_meas c')
            _ ≤ ∑ c' ∈ S y w',
                  ENNReal.ofReal (C_total * h ^ ((m : ℝ) - 1 - (K₁ + 1) * ε - K₂ * η₀)) *
                    ∫⁻ B : Mat (d + 2) m,
                      {B : Mat (d + 2) m | ‖slope B w' - c'‖ ≤ (R + 2) * h}.indicator
                        (fun B ↦ ENNReal.ofReal (f x B)) B :=
              Finset.sum_le_sum h_each_c'
            _ = ENNReal.ofReal (C_total * h ^ ((m : ℝ) - 1 - (K₁ + 1) * ε - K₂ * η₀)) *
                  ∑ c' ∈ S y w', ∫⁻ B : Mat (d + 2) m,
                    {B : Mat (d + 2) m | ‖slope B w' - c'‖ ≤ (R + 2) * h}.indicator
                      (fun B ↦ ENNReal.ofReal (f x B)) B :=
              (Finset.mul_sum _ _ _).symm
            _ = ENNReal.ofReal (C_total * h ^ ((m : ℝ) - 1 - (K₁ + 1) * ε - K₂ * η₀)) *
                  ∫⁻ B : Mat (d + 2) m, ∑ c' ∈ S y w',
                    {B : Mat (d + 2) m | ‖slope B w' - c'‖ ≤ (R + 2) * h}.indicator
                      (fun B ↦ ENNReal.ofReal (f x B)) B := by
              congr 1
              refine (lintegral_finset_sum_aux (S y w')
                (fun c' B ↦ {B : Mat (d + 2) m | ‖slope B w' - c'‖ ≤ (R + 2) * h}.indicator
                  (fun B ↦ ENNReal.ofReal (f x B)) B)
                fun c' _ ↦ ?_).symm
              refine (ENNReal.measurable_ofReal.comp (hOS.meas x)).indicator ?_
              have hc : Continuous (fun B : Mat (d + 2) m ↦ ‖slope B w' - c'‖) :=
                ((continuous_slope.comp (continuous_id.prodMk continuous_const)).sub
                  continuous_const).norm
              exact (isClosed_le hc
                (continuous_const : Continuous fun _ : Mat (d + 2) m ↦ (R + 2) * h)).measurableSet
            _ ≤ ENNReal.ofReal (C_total * h ^ ((m : ℝ) - 1 - (K₁ + 1) * ε - K₂ * η₀)) *
                  ∫⁻ B : Mat (d + 2) m,
                    ENNReal.ofReal C_ov * W_y.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (B, w') := by
              refine ennreal_mul_le_left (lintegral_mono fun B ↦ ?_) _
              set N_B := (S y w').filter fun c' ↦ ‖slope B w' - c'‖ ≤ (R + 2) * h
              have hsum_eq :
                  ∑ c' ∈ S y w',
                    {B : Mat (d + 2) m | ‖slope B w' - c'‖ ≤ (R + 2) * h}.indicator
                      (fun B ↦ ENNReal.ofReal (f x B)) B =
                  (N_B.card : ℝ≥0∞) * ENNReal.ofReal (f x B) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
                refine Finset.sum_congr rfl fun c' _ ↦ ?_
                by_cases hcond : ‖slope B w' - c'‖ ≤ (R + 2) * h
                · simp [hcond]
                · simp [hcond]
              rw [hsum_eq]
              by_cases hne : N_B.Nonempty
              · obtain ⟨c', hc'⟩ := hne
                have hmem_W : (B, w') ∈ W_y := by
                  exact hVy_lo ⟨c', (Finset.mem_filter.mp hc').1, (Finset.mem_filter.mp hc').2⟩
                rw [Set.indicator_of_mem hmem_W]
                refine ennreal_mul_le_right ?_ _
                rw [← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal
                  (overlap_count_le hm hR hh (S y w') (hOS.slopes_sep y hy w') (slope B w'))
              · rw [Finset.not_nonempty_iff_eq_empty] at hne
                simp [hne]
            _ = ENNReal.ofReal factor *
                  ∫⁻ B : Mat (d + 2) m, W_y.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (B, w') := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
                ← ENNReal.ofReal_mul (by positivity)]
              rw [show C_total * h ^ ((m : ℝ) - 1 - (K₁ + 1) * ε - K₂ * η₀) * C_ov = factor by
                simp only [factor]; ring]
        · -- If ‖w - w'‖ < h ^ η₀, the indicator is identically 0
          have hzero : ∀ A : Mat (d + 2) m,
              (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w') = 0 := fun A ↦ by
            have hnq : (A, w, w') ∉ P_pair x y := fun hq ↦ hsep_w hq.2.2.2.1
            exact Set.indicator_of_notMem hnq _
          simp_rw [hzero]; simp
      calc
        ∫⁻ w' in wbox (d + 1), ∫⁻ A : Mat (d + 2) m,
            (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w')
            ≤ ∫⁻ w' in wbox (d + 1),
                ENNReal.ofReal factor *
                  ∫⁻ B : Mat (d + 2) m,
                    W_y.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (B, w') :=
          setLIntegral_mono' (measurableSet_wbox (d + 1)) h_for_w'
        _ = ENNReal.ofReal factor *
              ∫⁻ w' in wbox (d + 1), ∫⁻ B : Mat (d + 2) m,
                W_y.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (B, w') :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal factor *
              ∫⁻ B : Mat (d + 2) m, ∫⁻ w' in wbox (d + 1),
                W_y.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (B, w') := by
          congr 1
          refine lintegral_lintegral_swap ?_
          have hmeas_swap : Measurable (fun p : E (d + 1) × Mat (d + 2) m ↦
              W_y.indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (p.2, p.1)) :=
            ((ENNReal.measurable_ofReal.comp ((hOS.meas x).comp measurable_fst)).indicator
              hWy_meas).comp (measurable_snd.prodMk measurable_fst)
          exact hmeas_swap.aemeasurable
        _ ≤ ENNReal.ofReal factor *
              ∫⁻ B : Mat (d + 2) m, ∫⁻ w' in wbox (d + 1),
                {q : E (d + 1) × Mat (d + 2) m × E (d + 1) |
                  Adm (d + 1) m R' η h S x y q.1 ∧
                  ∃ c ∈ S y q.2.2, ‖slope q.2.1 q.2.2 - c‖ ≤ R' * h}.indicator
                  (fun q ↦ ENNReal.ofReal (f x q.2.1)) (w, B, w') := by
          refine ennreal_mul_le_left (lintegral_mono fun B ↦ lintegral_mono fun w' ↦ ?_) _
          by_cases hmem : (B, w') ∈ W_y
          · rw [Set.indicator_of_mem hmem]
            obtain ⟨c, hcS, hdist⟩ := hVy_hi hmem
            have hdist' : ‖slope B w' - c‖ ≤ R' * h := by
              have h1 : (R + 2) * h + h = (R + 3) * h := by ring
              rw [h1] at hdist
              exact hdist.trans (mul_le_mul_of_nonneg_right hR'_ge_R hh.le)
            have hq_mem : (w, B, w') ∈ {q : E (d + 1) × Mat (d + 2) m × E (d + 1) |
                Adm (d + 1) m R' η h S x y q.1 ∧
                ∃ c ∈ S y q.2.2, ‖slope q.2.1 q.2.2 - c‖ ≤ R' * h} := ⟨hadm, c, hcS, hdist'⟩
            rw [Set.indicator_of_mem hq_mem]
          · rw [Set.indicator_of_notMem hmem]; exact zero_le
    · -- Case 2: ¬ Adm at w, so P_pair indicator is 0 for all A, w'
      have hzero : ∀ w' : E (d + 1), ∀ A : Mat (d + 2) m,
          (P_pair x y).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w') = 0 := by
        intro w' A
        by_cases hA_pair : (A, w, w') ∈ P_pair x y
        · by_cases hA_box : A ∈ box (d + 2) m 1
          · exfalso
            have hcx := (hOS.good_dir x hx (A, w) ((hD_spec x hx).1 hA_pair.2.2.2.2.1)).2
            have hgeom := pair_implies_adm_and_slope_ball hm hh hh1 hR₀ hR'_ge_R₀ hη₀_le_η
              h_small1 h_small2 hA_box hw hA_pair.1 hA_pair.2.1 hA_pair.2.2.1 hcx
            exact hadm hgeom.1
          · rw [Set.indicator_of_mem hA_pair, hOS.chart x A hA_box, ENNReal.ofReal_zero]
        · exact Set.indicator_of_notMem hA_pair _
      simp_rw [hzero]; simp
  -- Final assembly: absorb C_total * C_ov into h ^ (-ε) and divide
  have hfactor_le : factor ≤ h ^ ((m : ℝ) - 1 - (K₁ + 2) * ε - K₂ * η₀) := by
    simp only [factor]
    have hmul_le := mul_le_mul_of_nonneg_right h_absorb
      (Real.rpow_nonneg hh.le ((m : ℝ) - 1 - (K₁ + 2) * ε - K₂ * η₀))
    have hpow : h ^ ε * h ^ ((m : ℝ) - 1 - (K₁ + 2) * ε - K₂ * η₀) =
        h ^ ((m : ℝ) - 1 - (K₁ + 1) * ε - K₂ * η₀) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [one_mul, mul_assoc (C_total * C_ov), hpow] at hmul_le
    exact hmul_le
  have hchain :
      ENNReal.ofReal (h ^ (-1 + η₀ + ε)) ≤
        ENNReal.ofReal (h ^ ((m : ℝ) - 1 - (K₁ + 2) * ε - K₂ * η₀)) *
          freshSum (d + 1) m R' η h X f S :=
    hT1_lo.trans (hT1_le.trans (ennreal_mul_le_right (ENNReal.ofReal_le_ofReal hfactor_le) _))
  set D_div : ℝ := h ^ ((m : ℝ) - 1 - (K₁ + 2) * ε - K₂ * η₀)
  have hpos_div : 0 < D_div := Real.rpow_pos_of_pos hh _
  have hdiv := ennreal_mul_le_left hchain (ENNReal.ofReal D_div)⁻¹
  rw [← mul_assoc (ENNReal.ofReal D_div)⁻¹,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos_div).ne' ENNReal.ofReal_ne_top,
    one_mul] at hdiv
  refine le_trans ?_ hdiv
  rw [← ENNReal.ofReal_inv_of_pos hpos_div, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_div.le)]
  dsimp only [D_div]
  rw [← Real.rpow_neg hh.le, ← Real.rpow_add hh]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  congr 1
  simp only [c, η₀]
  ring

end KPlane
