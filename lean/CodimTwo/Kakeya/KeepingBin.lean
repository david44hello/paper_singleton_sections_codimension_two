-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.SlabDefs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Matrix FourierTransform

namespace CodimTwo.Kakeya

open KPlane CodimTwo

/-!
# Keeping-the-bin bound `(kakang:alt)` and τ-optimization for this paper

Proves:
1. `keeping_bin_alt_bound`: the low/high frequency keeping-the-bin estimate `(kakang:alt)`
   combining `KBHasRescaledUnion277` (low frequencies) and 6D sheared Gaussian Parseval +
   layer-cake double-tail integration of `KBHasRescaledSlab398` (high frequencies).
2. `optimize_tau_combine`: the optimization in `τ` and dyadic summation over `j : ℕ`
   combining the full-source bound and `(kakang:alt)` to yield the exact RHS of
   `HasTransverseSource`.
-/

/-! ### Section 1: Public API definitions -/

/-- The single row of `w : Mat 4 1` viewed as a vector in `E 4`. -/
def kbWRow (w : Mat 4 1) : E 4 :=
  WithLp.toLp 2 (fun j : Fin 4 => w 0 j)

/-- Row `1` of an orthogonal matrix `Q ∈ O(2)` viewed as a unit vector in `E 2`. -/
def kbRow1 (Q : Matrix.orthogonalGroup (Fin 2) ℝ) : E 2 :=
  WithLp.toLp 2 (fun j : Fin 2 => (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 j)

/-- Scalar hyperplane projection `(rot Q z.2) 1 - ⟨kbWRow w, z.1⟩`. -/
def kbSlabProj (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (z : Z 4 2) : ℝ :=
  (rot (j := 1) Q z.2) 1 - inner ℝ (kbWRow w) z.1

/-- Supremum of the Cauchy-smoothed 1D projected mass per unit length at scale `t`. -/
def kbProjSup (t : ℝ) (μ : Measure (Z 4 2))
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) : ℝ≥0∞ :=
  ⨆ u : ℝ, ENNReal.ofReal (t⁻¹ * ∫ z, (1 + ((kbSlabProj Q w z - u) / t) ^ 2)⁻¹ ∂μ)

/-- Row `1` of `rotMat Q A` viewed as a `1 × 4` matrix. -/
def kbTailRow (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) : Mat 4 1 :=
  Matrix.of fun (i : Fin 1) (j : Fin 4) => rotMat (j := 1) Q A i.succ j

/-- Rescaled centered scalar slab tail bound (exponent `-3.98`). -/
def KBHasRescaledSlab398 (B K s : ℝ) : Prop :=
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
          ENNReal.ofReal (C * (σ univ).toReal * L ^ (-(3.98 : ℝ)))

/-- Rescaled centered angular union tail bound (exponent `-2.77`). -/
def KBHasRescaledUnion277 (b K s : ℝ) : Prop :=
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
          ENNReal.ofReal (C * (σ univ).toReal * L ^ (-(2.77 : ℝ)))

/-! ### Section 2: Coordinate helpers, `O(2)` Haar parameterization, and Fourier bound for `kbProjSup` -/

private lemma kb_meas_comp_prodMk {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W]
    {g : Y × Z → W} {f₁ : X → Y} {f₂ : X → Z}
    (hg : Measurable g) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun x => g (f₁ x, f₂ x)) :=
  hg.comp (hf₁.prodMk hf₂)

private lemma kb_cont_comp_prodMk {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]
    {g : Y × Z → W} {f₁ : X → Y} {f₂ : X → Z}
    (hg : Continuous g) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (fun x => g (f₁ x, f₂ x)) :=
  hg.comp (hf₁.prodMk hf₂)

private lemma kb_lintegral_finset_sum {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma kb_measurableSet_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S : Set (α × β)} (hS : MeasurableSet S) (a : α) :
    MeasurableSet {b : β | (a, b) ∈ S} :=
  hS.preimage (measurable_const.prodMk measurable_id)

private lemma kb_measurable_slice_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure β) [SFinite μ] {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable (fun a : α => μ {b : β | (a, b) ∈ S}) := by
  have heq : (fun a : α => μ {b : β | (a, b) ∈ S}) =
      fun a => ∫⁻ b, S.indicator (fun _ => (1 : ℝ≥0∞)) (a, b) ∂μ := by
    funext a
    rw [← lintegral_indicator_one (kb_measurableSet_slice hS a)]
    refine lintegral_congr fun b => ?_
    by_cases h : (a, b) ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show b ∈ {b | (a, b) ∈ S} from h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show b ∉ {b | (a, b) ∈ S} from h)]
  rw [heq]
  exact (measurable_const.indicator hS).lintegral_prod_right'

private lemma kb_tsum_finset_sum {κ : Type*} (s : Finset κ) (f : κ → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, ∑' n : ℕ, f i n = ∑' n : ℕ, ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ih, ENNReal.tsum_add]

private lemma kb_tsum_shift_ite (j₀ : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, if j₀ ≤ j then f (j - j₀) else 0) = ∑' k : ℕ, f k := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun K => ?_)
  · refine le_iSup_of_le N ?_
    by_cases hN : j₀ ≤ N
    · rw [show N = j₀ + (N - j₀) by omega, Finset.sum_range_add]
      have h0 : ∑ j ∈ Finset.range j₀, (if j₀ ≤ j then f (j - j₀) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => if_neg (not_le.mpr (Finset.mem_range.mp hj))
      rw [h0, zero_add]
      have hsimp : ∑ k ∈ Finset.range (N - j₀), (if j₀ ≤ j₀ + k then f (j₀ + k - j₀) else 0) =
          ∑ k ∈ Finset.range (N - j₀), f k :=
        Finset.sum_congr rfl fun k _ => by simp
      rw [hsimp]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    · rw [Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.mp hj; omega)]
      exact zero_le
  · refine le_iSup_of_le (j₀ + K) ?_
    rw [Finset.sum_range_add]
    have h0 : ∑ j ∈ Finset.range j₀, (if j₀ ≤ j then f (j - j₀) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => if_neg (not_le.mpr (Finset.mem_range.mp hj))
    rw [h0, zero_add]
    exact le_of_eq (Finset.sum_congr rfl fun k _ => by simp)

private lemma kb_lintegral_finset_sum_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {κ : Type*} (s : Finset κ) (F : κ → X → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, F i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, F i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc (∫⁻ x, F a x ∂μ) + ∑ i ∈ s, ∫⁻ x, F i x ∂μ
        ≤ (∫⁻ x, F a x ∂μ) + ∫⁻ x, ∑ i ∈ s, F i x ∂μ := add_le_add le_rfl ih
      _ ≤ ∫⁻ x, (F a x + ∑ i ∈ s, F i x) ∂μ := le_lintegral_add _ _
      _ = ∫⁻ x, ∑ i ∈ insert a s, F i x ∂μ :=
          lintegral_congr fun x => (Finset.sum_insert (f := fun i => F i x) ha).symm

private lemma kb_nat_le_two_pow (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith

private def kbRowMat (v : E 4) : Mat 4 1 :=
  Matrix.of fun (_ : Fin 1) (j : Fin 4) => v j

private lemma kbWRow_kbRowMat (v : E 4) : kbWRow (kbRowMat v) = v := by
  ext j; rfl

private lemma kbRowMat_kbWRow (w : Mat 4 1) : kbRowMat (kbWRow w) = w := by
  ext i j; fin_cases i; rfl

private lemma continuous_kbWRow : Continuous kbWRow := by
  unfold kbWRow
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp ?_
  exact continuous_pi fun j => (continuous_apply j).comp (continuous_apply (0 : Fin 1))

private lemma continuous_kbRowMat : Continuous kbRowMat := by
  unfold kbRowMat
  exact continuous_pi fun _ => continuous_pi fun j =>
    (continuous_apply j).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous

private lemma measurePreserving_kbWRow :
    MeasurePreserving kbWRow (volume : Measure (Mat 4 1)) (volume : Measure (E 4)) :=
  (PiLp.volume_preserving_toLp (Fin 4)).comp (volume_preserving_funUnique (Fin 1) (Fin 4 → ℝ))

private def kbWRowEquiv : Mat 4 1 ≃ᵐ E 4 :=
  { toFun := kbWRow
    invFun := kbRowMat
    left_inv := kbRowMat_kbWRow
    right_inv := kbWRow_kbRowMat
    measurable_toFun := continuous_kbWRow.measurable
    measurable_invFun := continuous_kbRowMat.measurable }

private lemma toEuclideanLin_coord_kb {k m : ℕ} (A : Mat k m) (u : E k) (i : Fin m) :
    (Matrix.toEuclideanLin A u) i = ∑ j : Fin k, A i j * u j := rfl

private lemma rot_one_eq_inner_kbRow1 (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (v : E 2) :
    (rot (j := 1) Q v) 1 = inner ℝ (kbRow1 Q) v := by
  rw [rot, toEuclideanLin_coord_kb, Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct]
  simp [kbRow1, dotProduct, Fin.sum_univ_two]
  ring

private lemma kbSlabProj_eq_inner (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (z : Z 4 2) :
    kbSlabProj Q w z = inner ℝ (kbRow1 Q) z.2 - inner ℝ (kbWRow w) z.1 := by
  unfold kbSlabProj
  rw [rot_one_eq_inner_kbRow1]

private lemma continuous_kbRow1 : Continuous kbRow1 := by
  unfold kbRow1
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  exact continuous_pi fun j =>
    (continuous_apply j).comp ((continuous_apply (1 : Fin 2)).comp continuous_subtypeVal)

private lemma continuous_kbSlabProj_z (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) :
    Continuous (kbSlabProj Q w) := by
  have hfn : kbSlabProj Q w = fun z : Z 4 2 => inner ℝ (kbRow1 Q) z.2 - inner ℝ (kbWRow w) z.1 :=
    funext (kbSlabProj_eq_inner Q w)
  rw [hfn]
  exact (continuous_const.inner continuous_snd).sub (continuous_const.inner continuous_fst)

private lemma continuous_kbSlabProj :
    Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2 =>
      kbSlabProj p.1.1 p.1.2 p.2) := by
  have hfn : (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2 =>
      kbSlabProj p.1.1 p.1.2 p.2) =
      fun p => inner ℝ (kbRow1 p.1.1) p.2.2 - inner ℝ (kbWRow p.1.2) p.2.1 :=
    funext fun p => kbSlabProj_eq_inner p.1.1 p.1.2 p.2
  rw [hfn]
  exact ((continuous_kbRow1.comp (continuous_fst.comp continuous_fst)).inner
    (continuous_snd.comp continuous_snd)).sub
    ((continuous_kbWRow.comp (continuous_snd.comp continuous_fst)).inner
      (continuous_fst.comp continuous_snd))

private lemma kbSlabProj_kbTailRow (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (z : Z 4 2) :
    kbSlabProj Q (kbTailRow Q A) z = inner ℝ (kbRow1 Q) (PA A z) := by
  rw [← rot_one_eq_inner_kbRow1]
  unfold kbSlabProj kbTailRow kbWRow PA rot rotMat
  have hlin : (Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ)
      (z.2 - Matrix.toEuclideanLin A z.1)) 1 =
      (Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ) z.2) 1 -
      (Matrix.toEuclideanLin ((Q : Matrix (Fin 2) (Fin 2) ℝ) * A) z.1) 1 := by
    rw [map_sub]
    change (Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ) z.2) 1 -
        ((Q : Matrix (Fin 2) (Fin 2) ℝ).mulVec (A.mulVec z.1.ofLp)) 1 =
      (Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ) z.2) 1 -
        (((Q : Matrix (Fin 2) (Fin 2) ℝ) * A).mulVec z.1.ofLp) 1
    rw [Matrix.mulVec_mulVec]
  rw [hlin]
  congr 1
  rw [toEuclideanLin_coord_kb, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma norm_kbWRow_le_of_mem_box {b : ℝ} (hb : 0 ≤ b) {w : Mat 4 1}
    (hw : w ∈ box 4 1 (2 * b)) : ‖kbWRow w‖ ≤ 4 * b := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  have hsum : ∑ j : Fin 4, ‖(kbWRow w) j‖ ^ 2 ≤ ∑ _j : Fin 4, (2 * b) ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hj : |w 0 j| ≤ 2 * b := hw 0 j
    change (w 0 j) ^ 2 ≤ (2 * b) ^ 2
    nlinarith [abs_nonneg (w 0 j), sq_abs (w 0 j)]
  calc ∑ j : Fin 4, ‖(kbWRow w) j‖ ^ 2 ≤ ∑ _j : Fin 4, (2 * b) ^ 2 := hsum
    _ = 4 * (2 * b) ^ 2 := by simp
    _ = (4 * b) ^ 2 := by ring

private lemma norm_unitDir2_kb (φ : ℝ) : ‖unitDir2 φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [unitDir2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, one_pow]
  linarith [Real.sin_sq_add_cos_sq φ]

private lemma kbRow1_eq_unitDir2 (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), kbRow1 Q = unitDir2 φ := by
  have hQ : (Q : Matrix (Fin 2) (Fin 2) ℝ) * (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 :=
    (Unitary.mem_iff.mp Q.2).2
  have hnorm : (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 = 1 := by
    have h11 := congrFun (congrFun hQ 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h11
  set z : ℂ := ⟨(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simpa [z, sq] using hnorm
  set a : ℝ := z.arg
  set φ : ℝ := if 0 ≤ a then a else a + 2 * Real.pi
  have ha_lo : -Real.pi < a := Complex.neg_pi_lt_arg z
  have ha_hi : a ≤ Real.pi := Complex.arg_le_pi z
  have hφ_mem : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp only [φ]
    split_ifs with h
    · exact ⟨h, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos φ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
    have hca : Real.cos a = z.re := by
      have := Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hznorm; norm_num at hznorm)
      rw [hznorm, div_one] at this; exact this
    dsimp only [φ]
    split_ifs with h
    · exact hca
    · rw [Real.cos_add_two_pi]; exact hca
  have hsin : Real.sin φ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    have hsa : Real.sin a = z.im := by
      have := Complex.sin_arg z
      rw [hznorm, div_one] at this; exact this
    dsimp only [φ]
    split_ifs with h
    · exact hsa
    · rw [Real.sin_add_two_pi]; exact hsa
  refine ⟨φ, hφ_mem, ?_⟩
  ext j; fin_cases j <;> simp [kbRow1, unitDir2, hcos, hsin]

/-! #### Polar parameterization of `O(2)` and `haarO 2` -/

private def kbRot2LMat (ε : Bool) (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ε then Matrix.of ![![Real.cos φ, Real.sin φ], ![Real.sin φ, -Real.cos φ]]
  else Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]]

private lemma kbRot2LMat_mem_O2 (ε : Bool) (φ : ℝ) :
    kbRot2LMat ε φ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  cases ε <;> fin_cases i <;> fin_cases j <;> simp [kbRot2LMat]
  all_goals nlinarith [Real.sin_sq_add_cos_sq φ]

private def kbRot2L (ε : Bool) (φ : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨kbRot2LMat ε φ, kbRot2LMat_mem_O2 ε φ⟩

private def kbSwapO2Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

private def kbSwapO2 : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨kbSwapO2Mat, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [kbSwapO2Mat]⟩

private def kbRot2 (ε : Bool) (φ : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  kbSwapO2 * (kbRot2L ε φ)⁻¹

private lemma continuous_kbRot2L : Continuous (fun p : Bool × ℝ => kbRot2L p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous (fun φ : ℝ => kbRot2LMat true φ i j) := by
    fin_cases i <;> fin_cases j <;> simp [kbRot2LMat] <;> fun_prop
  have h0 : Continuous (fun φ : ℝ => kbRot2LMat false φ i j) := by
    fin_cases i <;> fin_cases j <;> simp [kbRot2LMat] <;> fun_prop
  rw [continuous_iff_continuousAt]
  intro ⟨b, φ⟩
  have hopen : IsOpen ({b} ×ˢ (univ : Set ℝ)) := (isOpen_discrete _).prod isOpen_univ
  have hmem : (b, φ) ∈ {b} ×ˢ (univ : Set ℝ) := ⟨rfl, trivial⟩
  cases b
  · exact (h0.comp continuous_snd).continuousAt.congr
      (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp => by
        have : p.1 = false := hp.1; simp [this])
  · exact (h1.comp continuous_snd).continuousAt.congr
      (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp => by
        have : p.1 = true := hp.1; simp [this])

private lemma continuous_kbRot2 : Continuous (fun p : Bool × ℝ => kbRot2 p.1 p.2) :=
  continuous_const.mul continuous_kbRot2L.inv

private lemma kbRow1_kbRot2 (ε : Bool) (φ : ℝ) : kbRow1 (kbRot2 ε φ) = unitDir2 φ := by
  have hinv : (((kbRot2L ε φ)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (kbRot2LMat ε φ)ᵀ := rfl
  ext j; fin_cases j
  · change (kbSwapO2Mat * (((kbRot2L ε φ)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = Real.cos φ
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]; cases ε <;> simp [kbSwapO2Mat, kbRot2LMat]
  · change (kbSwapO2Mat * (((kbRot2L ε φ)⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 = Real.sin φ
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]; cases ε <;> simp [kbSwapO2Mat, kbRot2LMat]

private lemma kbSlabProj_kbRot2 (ε : Bool) (φ : ℝ) (w : Mat 4 1) (z : Z 4 2) :
    kbSlabProj (kbRot2 ε φ) w z = slabDot φ (kbWRow w) z := by
  rw [kbSlabProj_eq_inner, kbRow1_kbRot2]; rfl

private lemma kbRot2L_mul_left_rot (θ : ℝ) (ε : Bool) (φ : ℝ) :
    kbRot2L false θ * kbRot2L ε φ = kbRot2L ε (θ + φ) := by
  apply Subtype.ext; ext i j
  change (kbRot2LMat false θ * kbRot2LMat ε φ) i j = kbRot2LMat ε (θ + φ) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  cases ε <;> fin_cases i <;> fin_cases j <;>
    simp [kbRot2LMat, Real.cos_add, Real.sin_add] <;> ring

private def kbDiagReflO2 : Matrix.orthogonalGroup (Fin 2) ℝ := kbRot2L true 0

private lemma kbRot2L_mul_left_refl (ε : Bool) (φ : ℝ) :
    kbDiagReflO2 * kbRot2L ε φ = kbRot2L (!ε) (-φ) := by
  apply Subtype.ext; ext i j
  change (kbRot2LMat true 0 * kbRot2LMat ε φ) i j = kbRot2LMat (!ε) (-φ) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  cases ε <;> fin_cases i <;> fin_cases j <;> simp [kbRot2LMat]

private lemma kbRot2L_surj (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    ∃ (ε : Bool) (φ : ℝ), kbRot2L ε φ = Q := by
  have hQ : (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (Q : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    (Unitary.mem_iff.mp Q.2).1
  have h00 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hQ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
  have h11 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hQ 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
  have h01 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by
    have h := congrFun (congrFun hQ 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  set z : ℂ := ⟨(Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩
  have hznorm : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simpa [z, sq] using h00
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hznorm; norm_num at hznorm
  set φ : ℝ := z.arg
  have hcos : Real.cos φ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
    have := Complex.cos_arg hz0; rw [hznorm, div_one] at this; exact this
  have hsin : Real.sin φ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
    have := Complex.sin_arg z; rw [hznorm, div_one] at this; exact this
  have hdet_sq : ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 = 1 := by
    nlinarith [sq_nonneg ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1)]
  rcases sq_eq_one_iff.mp hdet_sq with hdet | hdet
  · have hq01 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
      calc (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1
          = ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) *
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by rw [h00, one_mul]
        _ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1) -
            (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by ring
        _ = -(Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by rw [h01, hdet]; ring
    have hq11 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
      calc (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1
          = ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) *
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by rw [h00, one_mul]
        _ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1) +
            (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by ring
        _ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by rw [h01, hdet]; ring
    refine ⟨false, φ, ?_⟩
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [kbRot2L, kbRot2LMat, hcos, hsin, hq01, hq11]
  · have hq01 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
      calc (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1
          = ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) *
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by rw [h00, one_mul]
        _ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1) -
            (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by ring
        _ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by rw [h01, hdet]; ring
    have hq11 : (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -(Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
      calc (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1
          = ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) *
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by rw [h00, one_mul]
        _ = (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1) +
            (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * ((Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
              (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by ring
        _ = -(Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by rw [h01, hdet]; ring
    refine ⟨true, φ, ?_⟩
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [kbRot2L, kbRot2LMat, hcos, hsin, hq01, hq11]

private def kbUnifAngle : Measure (Bool × ℝ) :=
  (Measure.count : Measure Bool).prod
    (ENNReal.ofReal (4 * Real.pi)⁻¹ • (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))))

private lemma kbUnifAngle_univ : kbUnifAngle univ = 1 := by
  unfold kbUnifAngle
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  have hcount : (Measure.count : Measure Bool) univ = 2 := by rw [Measure.count_univ]; norm_num
  have hvol : (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  rw [hcount, smul_apply, hvol, smul_eq_mul, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have h1 : (2 : ℝ) * ((4 * Real.pi)⁻¹ * (2 * Real.pi)) = 1 := by field_simp; ring
  rw [h1, ENNReal.ofReal_one]

private lemma kb_lintegral_Ico_two_pi_add (θ : ℝ) (f : ℝ → ℝ≥0∞)
    (hper : ∀ φ, f (φ + 2 * Real.pi) = f φ) :
    ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (θ + φ) ∂volume =
      ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f φ ∂volume := by
  have hT : 0 < 2 * Real.pi := by positivity
  have hper_z : ∀ (k : ℤ) (φ : ℝ), f (φ + k * (2 * Real.pi)) = f φ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro φ; simp
    | succ n ih =>
      intro φ
      have h1 : φ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (φ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, hper, ih]
    | pred n ih =>
      intro φ
      have h1 : (φ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          φ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hper, h1, ih]
  set k : ℤ := ⌊θ / (2 * Real.pi)⌋
  set θ₀ : ℝ := θ - k * (2 * Real.pi)
  have hθ₀_nn : 0 ≤ θ₀ := by
    have hk := Int.floor_le (θ / (2 * Real.pi))
    have := mul_le_mul_of_nonneg_right hk hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
  have hθ₀_lt : θ₀ < 2 * Real.pi := by
    have hk := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have := mul_lt_mul_of_pos_right hk hT
    rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
  have hshift : ∀ φ, f (θ + φ) = f (θ₀ + φ) := fun φ => by
    have : θ + φ = (θ₀ + φ) + k * (2 * Real.pi) := by ring
    rw [this, hper_z]
  simp_rw [hshift]
  set c : ℝ := 2 * Real.pi - θ₀
  have hc_nn : 0 ≤ c := by linarith
  have hc_le : c ≤ 2 * Real.pi := by linarith
  have hunion : Set.Ico 0 (2 * Real.pi) = Set.Ico 0 c ∪ Set.Ico c (2 * Real.pi) :=
    (Set.Ico_union_Ico_eq_Ico hc_nn hc_le).symm
  have hdisj : Disjoint (Set.Ico 0 c) (Set.Ico c (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
  rw [hunion, lintegral_union measurableSet_Ico hdisj]
  have h1 : ∫⁻ φ in Set.Ico 0 c, f (θ₀ + φ) ∂volume = ∫⁻ u in Set.Ico θ₀ (2 * Real.pi), f u ∂volume := by
    have := lintegral_add_left_eq_self (μ := volume) (fun u => (Set.Ico θ₀ (2 * Real.pi)).indicator f u) θ₀
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico, ← this]
    refine lintegral_congr fun φ => ?_
    by_cases hφ : φ ∈ Set.Ico 0 c
    · rw [Set.indicator_of_mem hφ, Set.indicator_of_mem (show θ₀ + φ ∈ Set.Ico θ₀ (2 * Real.pi) from
        ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)]
    · rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem (fun h => hφ ⟨by linarith [h.1], by linarith [h.2]⟩)]
  have h2 : ∫⁻ φ in Set.Ico c (2 * Real.pi), f (θ₀ + φ) ∂volume = ∫⁻ u in Set.Ico 0 θ₀, f u ∂volume := by
    have h2' : ∀ φ, f (θ₀ + φ) = f (-c + φ) := fun φ => by
      have : θ₀ + φ = (-c + φ) + 2 * Real.pi := by simp [c]; ring
      rw [this, hper]
    simp_rw [h2']
    have := lintegral_add_left_eq_self (μ := volume) (fun u => (Set.Ico 0 θ₀).indicator f u) (-c)
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico, ← this]
    refine lintegral_congr fun φ => ?_
    by_cases hφ : φ ∈ Set.Ico c (2 * Real.pi)
    · rw [Set.indicator_of_mem hφ, Set.indicator_of_mem (show -c + φ ∈ Set.Ico 0 θ₀ from
        ⟨by linarith [hφ.1], by simp [c]; linarith [hφ.2]⟩)]
    · rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem (fun h =>
        hφ ⟨by linarith [h.1], by simp [c] at h; linarith [h.2]⟩)]
  have hdisj2 : Disjoint (Set.Ico 0 θ₀) (Set.Ico θ₀ (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
  rw [h1, h2, add_comm, ← lintegral_union measurableSet_Ico hdisj2,
    Set.Ico_union_Ico_eq_Ico hθ₀_nn hθ₀_lt.le, hunion]

private lemma kb_lintegral_Ico_two_pi_neg (f : ℝ → ℝ≥0∞)
    (hper : ∀ φ, f (φ + 2 * Real.pi) = f φ) :
    ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (-φ) ∂volume =
      ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f φ ∂volume := by
  have hshift : ∀ φ, f (-φ) = f (2 * Real.pi - φ) := fun φ => by
    have : 2 * Real.pi - φ = (-φ) + 2 * Real.pi := by ring
    rw [this, hper]
  simp_rw [hshift]
  have hsub := lintegral_sub_left_eq_self (μ := volume) (fun u => (Set.Ioc 0 (2 * Real.pi)).indicator f u) (2 * Real.pi)
  have hIoc_eq : ∫⁻ u in Set.Ioc 0 (2 * Real.pi), f u ∂volume =
      ∫⁻ u in Set.Ico 0 (2 * Real.pi), f u ∂volume := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  rw [← hIoc_eq, ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ioc, ← hsub]
  refine lintegral_congr fun φ => ?_
  by_cases hφ : φ ∈ Set.Ico 0 (2 * Real.pi)
  · rw [Set.indicator_of_mem hφ, Set.indicator_of_mem (show 2 * Real.pi - φ ∈ Set.Ioc 0 (2 * Real.pi) from
      ⟨by linarith [hφ.2], by linarith [hφ.1]⟩)]
  · rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem (fun h => hφ ⟨by linarith [h.2], by linarith [h.1]⟩)]

private lemma kb_lintegral_Ico_eq_Ioo_neg_pi (f : ℝ → ℝ≥0∞)
    (hper : ∀ φ, f (φ + 2 * Real.pi) = f φ) :
    ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f φ ∂volume =
      ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, f φ ∂volume := by
  rw [← kb_lintegral_Ico_two_pi_add (-Real.pi) f hper]
  have hIoo : ∫⁻ u in Set.Ioo (-Real.pi) Real.pi, f u ∂volume =
      ∫⁻ u in Set.Ico (-Real.pi) Real.pi, f u ∂volume := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]
  rw [hIoo, ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
    ← lintegral_add_left_eq_self (μ := volume) (fun u => (Set.Ico (-Real.pi) Real.pi).indicator f u) (-Real.pi)]
  refine lintegral_congr fun φ => ?_
  by_cases hφ : φ ∈ Set.Ico 0 (2 * Real.pi)
  · rw [Set.indicator_of_mem hφ, Set.indicator_of_mem (show -Real.pi + φ ∈ Set.Ico (-Real.pi) Real.pi from
      ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)]
  · rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem (fun h =>
      hφ ⟨by linarith [h.1], by linarith [h.2]⟩)]

private lemma kb_map_rot2L_unifAngle_eq_haarO :
    kbUnifAngle.map (fun p : Bool × ℝ => kbRot2L p.1 p.2) = haarO 2 := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    (⟨rfl⟩ : Topology.IsInducing
      (Subtype.val : Matrix.orthogonalGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).secondCountableTopology
  set ν : Measure (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    kbUnifAngle.map (fun p : Bool × ℝ => kbRot2L p.1 p.2)
  have hmeas : Measurable (fun p : Bool × ℝ => kbRot2L p.1 p.2) := continuous_kbRot2L.measurable
  have : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, kbUnifAngle_univ]⟩
  have hlin : ∀ t : Set (Bool × ℝ), MeasurableSet t →
      kbUnifAngle t = ENNReal.ofReal (4 * Real.pi)⁻¹ *
        ((∫⁻ φ in Set.Ico 0 (2 * Real.pi), t.indicator 1 (false, φ) ∂volume) +
         (∫⁻ φ in Set.Ico 0 (2 * Real.pi), t.indicator 1 (true, φ) ∂volume)) := by
    intro t ht
    rw [← lintegral_indicator_one ht]
    unfold kbUnifAngle
    rw [lintegral_prod _ (measurable_one.indicator ht).aemeasurable, lintegral_count]
    simp only [tsum_bool, lintegral_smul_measure, smul_eq_mul]
    rw [← mul_add, add_comm]
  have h_rot_inv : ∀ θ : ℝ, ν.map (kbRot2L false θ * ·) = ν := fun θ => by
    ext s hs
    have hcontL : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => kbRot2L false θ * Q) :=
      continuous_const.mul continuous_id
    rw [Measure.map_apply hcontL.measurable hs]
    dsimp only [ν]
    rw [Measure.map_apply hmeas (hcontL.measurable hs), Measure.map_apply hmeas hs,
      hlin _ (hmeas (hcontL.measurable hs)), hlin _ (hmeas hs)]
    congr 1
    have heq_branch : ∀ ε : Bool,
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi),
          ((fun p : Bool × ℝ => kbRot2L p.1 p.2) ⁻¹' ((kbRot2L false θ * ·) ⁻¹' s)).indicator 1 (ε, φ) ∂volume =
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi),
          ((fun p : Bool × ℝ => kbRot2L p.1 p.2) ⁻¹' s).indicator 1 (ε, φ) ∂volume := fun ε => by
      let f : ℝ → ℝ≥0∞ := fun φ => s.indicator 1 (kbRot2L ε φ)
      have hf_per : ∀ φ, f (φ + 2 * Real.pi) = f φ := fun φ => by
        dsimp only [f]
        have hper : kbRot2L ε (φ + 2 * Real.pi) = kbRot2L ε φ := by
          apply Subtype.ext; ext i j; cases ε <;> fin_cases i <;> fin_cases j <;>
            simp [kbRot2L, kbRot2LMat, Real.cos_add_two_pi, Real.sin_add_two_pi]
        rw [hper]
      have hL : ∀ φ, ((fun p : Bool × ℝ => kbRot2L p.1 p.2) ⁻¹' ((kbRot2L false θ * ·) ⁻¹' s)).indicator 1 (ε, φ) =
          f (θ + φ) := fun φ => by
        dsimp only [f]; rw [← kbRot2L_mul_left_rot θ ε φ]
        by_cases h : kbRot2L false θ * kbRot2L ε φ ∈ s
        · rw [Set.indicator_of_mem (show (ε, φ) ∈ _ from h), Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem (show (ε, φ) ∉ _ from h), Set.indicator_of_notMem h]
      have hR : ∀ φ, ((fun p : Bool × ℝ => kbRot2L p.1 p.2) ⁻¹' s).indicator 1 (ε, φ) = f φ := fun φ => by
        dsimp only [f]
        by_cases h : kbRot2L ε φ ∈ s
        · rw [Set.indicator_of_mem (show (ε, φ) ∈ _ from h), Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem (show (ε, φ) ∉ _ from h), Set.indicator_of_notMem h]
      simp_rw [hL, hR]
      exact kb_lintegral_Ico_two_pi_add θ f hf_per
    rw [heq_branch false, heq_branch true]
  have h_refl_inv : ν.map (kbDiagReflO2 * ·) = ν := by
    ext s hs
    have hcontL : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => kbDiagReflO2 * Q) :=
      continuous_const.mul continuous_id
    rw [Measure.map_apply hcontL.measurable hs]
    dsimp only [ν]
    rw [Measure.map_apply hmeas (hcontL.measurable hs), Measure.map_apply hmeas hs,
      hlin _ (hmeas (hcontL.measurable hs)), hlin _ (hmeas hs)]
    congr 1
    have hswap : ∀ ε : Bool,
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi),
          ((fun p : Bool × ℝ => kbRot2L p.1 p.2) ⁻¹' ((kbDiagReflO2 * ·) ⁻¹' s)).indicator 1 (ε, φ) ∂volume =
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi),
          ((fun p : Bool × ℝ => kbRot2L p.1 p.2) ⁻¹' s).indicator 1 (!ε, φ) ∂volume := fun ε => by
      let f : ℝ → ℝ≥0∞ := fun φ => s.indicator 1 (kbRot2L (!ε) φ)
      have hf_per : ∀ φ, f (φ + 2 * Real.pi) = f φ := fun φ => by
        dsimp only [f]
        have hper : kbRot2L (!ε) (φ + 2 * Real.pi) = kbRot2L (!ε) φ := by
          apply Subtype.ext; ext i j; cases ε <;> fin_cases i <;> fin_cases j <;>
            simp [kbRot2L, kbRot2LMat, Real.cos_add_two_pi, Real.sin_add_two_pi]
        rw [hper]
      have hL : ∀ φ, ((fun p : Bool × ℝ => kbRot2L p.1 p.2) ⁻¹' ((kbDiagReflO2 * ·) ⁻¹' s)).indicator 1 (ε, φ) =
          f (-φ) := fun φ => by
        dsimp only [f]; rw [← kbRot2L_mul_left_refl ε φ]
        by_cases h : kbDiagReflO2 * kbRot2L ε φ ∈ s
        · rw [Set.indicator_of_mem (show (ε, φ) ∈ _ from h), Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem (show (ε, φ) ∉ _ from h), Set.indicator_of_notMem h]
      have hR : ∀ φ, ((fun p : Bool × ℝ => kbRot2L p.1 p.2) ⁻¹' s).indicator 1 (!ε, φ) = f φ := fun φ => by
        dsimp only [f]
        by_cases h : kbRot2L (!ε) φ ∈ s
        · rw [Set.indicator_of_mem (show (!ε, φ) ∈ _ from h), Set.indicator_of_mem h]; rfl
        · rw [Set.indicator_of_notMem (show (!ε, φ) ∉ _ from h), Set.indicator_of_notMem h]
      simp_rw [hL, hR]
      exact kb_lintegral_Ico_two_pi_neg f hf_per
    rw [hswap false, hswap true]; simp [add_comm]
  have : Measure.IsMulLeftInvariant ν := ⟨fun g => by
    obtain ⟨δ, θ, rfl⟩ := kbRot2L_surj g
    cases δ
    · exact h_rot_inv θ
    · have hdecomp : kbRot2L true θ = kbRot2L false θ * kbDiagReflO2 := by
        simpa [kbDiagReflO2] using (kbRot2L_mul_left_rot θ true 0).symm
      rw [hdecomp]
      have hcomp : (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => (kbRot2L false θ * kbDiagReflO2) * Q) =
          (fun Q => kbRot2L false θ * Q) ∘ (fun Q => kbDiagReflO2 * Q) := by
        funext Q; simp [mul_assoc]
      have hm1 : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => kbRot2L false θ * Q) :=
        (continuous_const.mul continuous_id).measurable
      have hm2 : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => kbDiagReflO2 * Q) :=
        (continuous_const.mul continuous_id).measurable
      rw [hcomp, ← Measure.map_map hm1 hm2, h_refl_inv, h_rot_inv θ]⟩
  have : Measure.IsOpenPosMeasure ν := ⟨fun U hU hne => by
    dsimp only [ν]
    rw [Measure.map_apply hmeas hU.measurableSet]
    rcases hne with ⟨Q, hQ⟩
    obtain ⟨ε, φ₀, hφ₀⟩ := kbRot2L_surj Q
    have hT : 0 < 2 * Real.pi := by positivity
    set k : ℤ := ⌊φ₀ / (2 * Real.pi)⌋
    set φ : ℝ := φ₀ - k * (2 * Real.pi)
    have hper : kbRot2L ε φ = kbRot2L ε φ₀ := by
      apply Subtype.ext
      have hcos : Real.cos φ = Real.cos φ₀ := by
        have : φ₀ = φ + k * (2 * Real.pi) := by ring
        rw [this, Real.cos_add_int_mul_two_pi]
      have hsin : Real.sin φ = Real.sin φ₀ := by
        have : φ₀ = φ + k * (2 * Real.pi) := by ring
        rw [this, Real.sin_add_int_mul_two_pi]
      ext i j; cases ε <;> fin_cases i <;> fin_cases j <;> simp [kbRot2L, kbRot2LMat, hcos, hsin]
    have hopen_pre : IsOpen ((fun t : ℝ => kbRot2L ε t) ⁻¹' U) :=
      hU.preimage (continuous_kbRot2L.comp (continuous_const.prodMk continuous_id))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pre φ (by show kbRot2L ε φ ∈ U; rw [hper, hφ₀]; exact hQ)
    have hφ_nn : 0 ≤ φ := by
      have := mul_le_mul_of_nonneg_right (Int.floor_le (φ₀ / (2 * Real.pi))) hT.le
      rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
    have hφ_lt : φ < 2 * Real.pi := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (φ₀ / (2 * Real.pi))) hT
      rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
    set δ : ℝ := min (r / 2) ((2 * Real.pi - φ) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hsub : ({ε} : Set Bool) ×ˢ Set.Ioo φ (φ + δ) ⊆
        (fun p : Bool × ℝ => kbRot2L p.1 p.2) ⁻¹' U := by
      rintro ⟨b, t⟩ ⟨hb, ht1, ht2⟩
      rw [Set.mem_singleton_iff] at hb; subst hb
      exact hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (r / 2) ((2 * Real.pi - φ) / 2)])
    have hpos : 0 < kbUnifAngle (({ε} : Set Bool) ×ˢ Set.Ioo φ (φ + δ)) := by
      unfold kbUnifAngle
      rw [Measure.prod_prod, Measure.count_singleton ε, smul_apply, smul_eq_mul, one_mul]
      have hIoo_sub : Set.Ioo φ (φ + δ) ⊆ Set.Ico 0 (2 * Real.pi) := fun t ⟨ht1, ht2⟩ =>
        ⟨by linarith, by linarith [min_le_right (r / 2) ((2 * Real.pi - φ) / 2)]⟩
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
      exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (by rw [add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hδ_pos).ne'))
    exact (hpos.trans_le (measure_mono hsub)).ne'⟩
  have : Measure.IsHaarMeasure ν := {}
  have huniq := Measure.haarMeasure_unique (μ := ν)
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ))
  have htop : ν (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top]; exact measure_univ
  rw [htop, one_smul] at huniq; exact huniq

private lemma kb_haarO_two_map_inv :
    (haarO 2).map (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q⁻¹) = haarO 2 := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    (⟨rfl⟩ : Topology.IsInducing
      (Subtype.val : Matrix.orthogonalGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).secondCountableTopology
  have : Measure.IsHaarMeasure (haarO 2) := Measure.isHaarMeasure_haarMeasure _
  have : IsProbabilityMeasure (haarO 2) := ⟨by
    unfold haarO
    rw [← TopologicalSpace.PositiveCompacts.coe_top (α := Matrix.orthogonalGroup (Fin 2) ℝ)]
    exact Measure.haarMeasure_self⟩
  have hright : ∀ R : Matrix.orthogonalGroup (Fin 2) ℝ, (haarO 2).map (· * R) = haarO 2 := fun R => by
    set μ := (haarO 2).map (· * R)
    have hcontR : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q * R) :=
      continuous_id.mul continuous_const
    have : IsProbabilityMeasure μ := ⟨by
      dsimp only [μ]
      rw [Measure.map_apply hcontR.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : Measure.IsMulLeftInvariant μ := ⟨fun g => by
      have hcontg : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => g * Q) :=
        continuous_const.mul continuous_id
      dsimp only [μ]
      rw [Measure.map_map hcontg.measurable hcontR.measurable]
      have hcomp : ((fun Q => g * Q) ∘ (fun Q => Q * R)) = ((fun Q => Q * R) ∘ (fun Q => g * Q)) := by
        funext Q; simp [mul_assoc]
      rw [hcomp, ← Measure.map_map hcontR.measurable hcontg.measurable,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
    have : Measure.IsOpenPosMeasure μ := ⟨fun U hU hne => by
      dsimp only [μ]
      rw [Measure.map_apply hcontR.measurable hU.measurableSet]
      rcases hne with ⟨x, hx⟩
      exact Measure.IsOpenPosMeasure.open_pos _ (hU.preimage hcontR) ⟨x * R⁻¹, by simpa using hx⟩⟩
    have : Measure.IsHaarMeasure μ := {}
    have huniq := Measure.haarMeasure_unique (μ := μ)
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ))
    have htop : μ (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ)) = 1 := by
      rw [TopologicalSpace.PositiveCompacts.coe_top]; exact measure_univ
    rw [htop, one_smul] at huniq; exact huniq
  set ν := (haarO 2).map (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q⁻¹)
  have : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant ν := ⟨fun g => by
    have hcontg : Continuous (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => g * Q) :=
      continuous_const.mul continuous_id
    dsimp only [ν]
    rw [Measure.map_map hcontg.measurable continuous_inv.measurable]
    have hcomp : ((fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => g * Q) ∘ (fun Q => Q⁻¹)) =
        (fun Q => Q⁻¹) ∘ (fun Q => Q * g⁻¹) := by funext Q; simp [mul_inv_rev]
    have hm1 : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q⁻¹) := continuous_inv.measurable
    have hm2 : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q * g⁻¹) :=
      (continuous_id.mul continuous_const).measurable
    rw [hcomp, ← Measure.map_map hm1 hm2, hright g⁻¹]⟩
  have : Measure.IsOpenPosMeasure ν := ⟨fun U hU hne => by
    dsimp only [ν]
    rw [Measure.map_apply continuous_inv.measurable hU.measurableSet]
    rcases hne with ⟨x, hx⟩
    exact Measure.IsOpenPosMeasure.open_pos _ (hU.preimage continuous_inv) ⟨x⁻¹, by simpa using hx⟩⟩
  have : Measure.IsHaarMeasure ν := {}
  have huniq := Measure.haarMeasure_unique (μ := ν)
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ))
  have htop : ν (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 2) ℝ)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top]; exact measure_univ
  rw [htop, one_smul] at huniq; exact huniq

private lemma kb_map_rot2_unifAngle_eq_haarO :
    kbUnifAngle.map (fun p : Bool × ℝ => kbRot2 p.1 p.2) = haarO 2 := by
  have hcomp : (fun p : Bool × ℝ => kbRot2 p.1 p.2) =
      (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => kbSwapO2 * Q) ∘
        ((fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q⁻¹) ∘
          (fun p : Bool × ℝ => kbRot2L p.1 p.2)) := rfl
  have hinv_m : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => Q⁻¹) := continuous_inv.measurable
  have hmul_m : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ => kbSwapO2 * Q) :=
    (continuous_const.mul continuous_id).measurable
  rw [hcomp, ← Measure.map_map hmul_m (hinv_m.comp continuous_kbRot2L.measurable),
    ← Measure.map_map hinv_m continuous_kbRot2L.measurable,
    kb_map_rot2L_unifAngle_eq_haarO, kb_haarO_two_map_inv]
  have : Measure.IsHaarMeasure (haarO 2) := Measure.isHaarMeasure_haarMeasure _
  exact Measure.IsMulLeftInvariant.map_mul_left_eq_self kbSwapO2

private lemma kb_lintegral_haarO_two (f : Matrix.orthogonalGroup (Fin 2) ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ Q, f Q ∂haarO 2 =
      ENNReal.ofReal (4 * Real.pi)⁻¹ *
        ((∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (kbRot2 false φ) ∂volume) +
         (∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (kbRot2 true φ) ∂volume)) := by
  rw [← kb_map_rot2_unifAngle_eq_haarO, lintegral_map hf continuous_kbRot2.measurable]
  unfold kbUnifAngle
  rw [lintegral_prod (fun p : Bool × ℝ => f (kbRot2 p.1 p.2)) (hf.comp continuous_kbRot2.measurable).aemeasurable,
    lintegral_count]
  simp only [tsum_bool, lintegral_smul_measure, smul_eq_mul]
  rw [← mul_add, add_comm]

/-! #### 1D Laplace–Cauchy identity and low/high frequency split of `kbProjSup` -/

private lemma kb_integral_exp_neg_abs_mul_cos {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∫ ξ : ℝ, Real.exp (-t * |ξ|) * Real.cos (a * ξ) =
      2 * t⁻¹ * (1 + (a / t) ^ 2)⁻¹ := by
  have hden : 0 < t ^ 2 + a ^ 2 := by positivity
  let F : ℝ → ℝ := fun ξ =>
    -Real.exp (-t * ξ) * (t * Real.cos (a * ξ) - a * Real.sin (a * ξ)) / (t ^ 2 + a ^ 2)
  have hderiv : ∀ ξ : ℝ, HasDerivAt F (Real.exp (-t * ξ) * Real.cos (a * ξ)) ξ := fun ξ => by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-t * u)) (-t * Real.exp (-t * ξ)) ξ := by
      have := ((hasDerivAt_id ξ).const_mul (-t)).exp
      simpa [mul_comm, mul_one] using this
    have h2 : HasDerivAt (fun u : ℝ => t * Real.cos (a * u) - a * Real.sin (a * u))
        (t * (-Real.sin (a * ξ) * a) - a * (Real.cos (a * ξ) * a)) ξ := by
      have hc : HasDerivAt (fun u : ℝ => t * Real.cos (a * u)) (t * (-Real.sin (a * ξ) * a)) ξ := by
        simpa [mul_one] using (((hasDerivAt_id ξ).const_mul a).cos).const_mul t
      have hs : HasDerivAt (fun u : ℝ => a * Real.sin (a * u)) (a * (Real.cos (a * ξ) * a)) ξ := by
        simpa [mul_one] using (((hasDerivAt_id ξ).const_mul a).sin).const_mul a
      exact hc.sub hs
    have h3 := (h1.neg.mul h2).div_const (t ^ 2 + a ^ 2)
    convert h3 using 1
    dsimp only [Pi.neg_apply, Pi.mul_apply]
    field_simp [hden.ne']; ring
  have hint_pos : IntegrableOn (fun ξ : ℝ => Real.exp (-t * ξ) * Real.cos (a * ξ)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (a := -t) (by linarith) 0).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hle : ∀ ξ : ℝ, ‖F ξ‖ ≤ Real.exp (-t * ξ) * ((t + |a|) / (t ^ 2 + a ^ 2)) := fun ξ => by
      rw [Real.norm_eq_abs]; dsimp only [F]
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hden, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hden.le) (Real.exp_pos _).le
      calc |t * Real.cos (a * ξ) - a * Real.sin (a * ξ)|
          ≤ |t * Real.cos (a * ξ)| + |a * Real.sin (a * ξ)| := abs_sub _ _
        _ = t * |Real.cos (a * ξ)| + |a| * |Real.sin (a * ξ)| := by rw [abs_mul, abs_mul, abs_of_pos ht]
        _ ≤ t * 1 + |a| * 1 := by gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
        _ = t + |a| := by ring
    have h0 : Tendsto (fun ξ : ℝ => Real.exp (-t * ξ) * ((t + |a|) / (t ^ 2 + a ^ 2))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun ξ : ℝ => Real.exp (-t * ξ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa using hexp.mul_const ((t + |a|) / (t ^ 2 + a ^ 2))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hle h0)
  have hIoi : ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ) * Real.cos (a * ξ) = t / (t ^ 2 + a ^ 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun ξ _ => hderiv ξ) hint_pos hlim]
    simp [F]; ring
  have hint_full : Integrable (fun ξ : ℝ => Real.exp (-t * |ξ|) * Real.cos (a * ξ)) volume := by
    have hIic : IntegrableOn (fun ξ : ℝ => Real.exp (-t * |ξ|) * Real.cos (a * ξ)) (Set.Iic 0) volume := by
      refine (integrableOn_exp_mul_Iic ht 0).mono' (by fun_prop)
        (ae_restrict_of_forall_mem measurableSet_Iic fun ξ hξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        show -t * |ξ| = t * ξ by rw [abs_of_nonpos hξ]; ring]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hIoi' : IntegrableOn (fun ξ : ℝ => Real.exp (-t * |ξ|) * Real.cos (a * ξ)) (Set.Ioi 0) volume :=
      hint_pos.congr_fun (fun ξ hξ => by rw [abs_of_pos hξ]) measurableSet_Ioi
    simpa [Set.Iic_union_Ioi] using hIic.union hIoi'
  have hsplit : ∫ ξ : ℝ, Real.exp (-t * |ξ|) * Real.cos (a * ξ) =
      (∫ ξ in Set.Iic (0 : ℝ), Real.exp (-t * |ξ|) * Real.cos (a * ξ)) +
      (∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * |ξ|) * Real.cos (a * ξ)) := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1 h2)
      measurableSet_Ioi hint_full.integrableOn hint_full.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hpart1 : ∫ ξ in Set.Iic (0 : ℝ), Real.exp (-t * |ξ|) * Real.cos (a * ξ) =
      ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ) * Real.cos (a * ξ) := by
    have hsub := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun ξ : ℝ => Real.exp (-t * |ξ|) * Real.cos (a * ξ))
    simp only [neg_zero] at hsub
    rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    rw [abs_neg, abs_of_pos hξ, mul_neg, Real.cos_neg]
  have hpart2 : ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * |ξ|) * Real.cos (a * ξ) =
      ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ) * Real.cos (a * ξ) :=
    setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => by rw [abs_of_pos hξ]
  rw [hsplit, hpart1, hpart2, hIoi]
  field_simp [ht.ne', hden.ne']; ring

private lemma kbProjSup_le_low_add_high {t L_cut : ℝ} (ht : 0 < t) (hL : 0 < L_cut)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) :
    kbProjSup t μ Q w ≤
      ENNReal.ofReal L_cut * μ univ +
      ENNReal.ofReal (1 / 2) *
        ∫⁻ ξ in {ξ : ℝ | L_cut < |ξ|}, ENNReal.ofReal ‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ∂volume := by
  have hmeas_sp : Measurable (kbSlabProj Q w) := (continuous_kbSlabProj_z Q w).measurable
  have hcf : ∀ ξ : ℝ, charFun (μ.map (kbSlabProj Q w)) ξ =
      ∫ z, Complex.exp (((kbSlabProj Q w z * ξ : ℝ) : ℂ) * Complex.I) ∂μ := fun ξ => by
    have hc : Continuous (fun x : ℝ => Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
    rw [charFun_apply, integral_map hmeas_sp.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hcf_bd : ∀ ξ : ℝ, ‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ≤ (μ univ).toReal := fun ξ => by
    rw [hcf ξ]
    calc ‖∫ z, Complex.exp (((kbSlabProj Q w z * ξ : ℝ) : ℂ) * Complex.I) ∂μ‖
        ≤ ∫ z, ‖Complex.exp (((kbSlabProj Q w z * ξ : ℝ) : ℂ) * Complex.I)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = (μ univ).toReal := by
          simp_rw [Complex.norm_exp_ofReal_mul_I]; simp [Measure.real]
  have hint_exp : Integrable (fun ξ : ℝ => Real.exp (-t * |ξ|)) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ => Real.exp (-t * |ξ|)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -t) (by linarith) 0).congr_fun
        (fun ξ hξ => by rw [abs_of_pos hξ]) measurableSet_Ioi
    have h2 : IntegrableOn (fun ξ : ℝ => Real.exp (-t * |ξ|)) (Set.Iic 0) volume :=
      (integrableOn_exp_mul_Iic (a := t) ht 0).congr_fun
        (fun ξ hξ => by dsimp only; congr 1; rw [abs_of_nonpos hξ]; ring) measurableSet_Iic
    simpa [Set.Iic_union_Ioi] using h2.union h1
  have hint_rhs : Integrable (fun ξ : ℝ =>
      Real.exp (-t * |ξ|) * ‖charFun (μ.map (kbSlabProj Q w)) ξ‖) volume := by
    refine (hint_exp.mul_const (μ univ).toReal).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · have hc : Continuous (fun ξ : ℝ => charFun (μ.map (kbSlabProj Q w)) ξ) := by
        have : IsFiniteMeasure (μ.map (kbSlabProj Q w)) := Measure.isFiniteMeasure_map μ _
        exact continuous_charFun
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul hc.norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hcf_bd ξ) (Real.exp_pos _).le
  have hfour : kbProjSup t μ Q w ≤
      ENNReal.ofReal (1 / 2) *
        ∫⁻ ξ : ℝ, ENNReal.ofReal (Real.exp (-t * |ξ|) * ‖charFun (μ.map (kbSlabProj Q w)) ξ‖) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun _ => by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    refine iSup_le fun u => ENNReal.ofReal_le_ofReal ?_
    have hint_prod : Integrable (fun p : ℝ × Z 4 2 =>
        Real.exp (-t * |p.1|) * Real.cos ((kbSlabProj Q w p.2 - u) * p.1)) (volume.prod μ) := by
      refine (hint_exp.comp_fst (ν := μ)).mono' ?_ (ae_of_all _ fun p => ?_)
      · have hsp : Continuous (fun p : ℝ × Z 4 2 => kbSlabProj Q w p.2) :=
          (continuous_kbSlabProj_z Q w).comp continuous_snd
        exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp continuous_fst))).mul
          (Real.continuous_cos.comp ((hsp.sub continuous_const).mul continuous_fst))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hlhs_eq : t⁻¹ * ∫ z, (1 + ((kbSlabProj Q w z - u) / t) ^ 2)⁻¹ ∂μ =
        (1 / 2) * ∫ ξ : ℝ, Real.exp (-t * |ξ|) *
          (charFun (μ.map (kbSlabProj Q w)) ξ * Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)).re := by
      have hpt : ∀ z : Z 4 2,
          t⁻¹ * (1 + ((kbSlabProj Q w z - u) / t) ^ 2)⁻¹ =
            (1 / 2) * ∫ ξ : ℝ, Real.exp (-t * |ξ|) * Real.cos ((kbSlabProj Q w z - u) * ξ) := fun z => by
        rw [kb_integral_exp_neg_abs_mul_cos ht (kbSlabProj Q w z - u)]; ring
      rw [← integral_const_mul]; simp_rw [hpt, integral_const_mul]; congr 1
      rw [← integral_integral_swap hint_prod]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only; rw [integral_const_mul]; congr 1
      rw [hcf ξ, ← integral_mul_const]
      have hre : (∫ z, Complex.exp (((kbSlabProj Q w z * ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I) ∂μ).re =
          ∫ z, (Complex.exp (((kbSlabProj Q w z * ξ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)).re ∂μ := by
        have hint_c : Integrable (fun z : Z 4 2 =>
            Complex.exp (((kbSlabProj Q w z * ξ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)) μ := by
          refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
          · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              ((continuous_kbSlabProj_z Q w).mul continuous_const)).mul continuous_const)).mul
              continuous_const).aestronglyMeasurable
          · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (Complex.reCLM.integral_comp_comm hint_c).symm
      rw [hre]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only; rw [← Complex.exp_add]
      have harg : (((kbSlabProj Q w z * ξ : ℝ) : ℂ) * Complex.I +
          ((-u * ξ : ℝ) : ℂ) * Complex.I) =
          (((kbSlabProj Q w z - u) * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [hlhs_eq]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae ?_ hint_rhs (ae_of_all _ fun ξ => ?_)) (by norm_num)
    · refine hint_rhs.mono' ?_ (ae_of_all _ fun ξ => ?_)
      · have hc : Continuous (fun ξ : ℝ => charFun (μ.map (kbSlabProj Q w)) ξ) := by
          have : IsFiniteMeasure (μ.map (kbSlabProj Q w)) := Measure.isFiniteMeasure_map μ _
          exact continuous_charFun
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
          (Complex.continuous_re.comp (hc.mul (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc |(charFun (μ.map (kbSlabProj Q w)) ξ * Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)).re|
            ≤ ‖charFun (μ.map (kbSlabProj Q w)) ξ * Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)‖ :=
              Complex.abs_re_le_norm _
          _ = ‖charFun (μ.map (kbSlabProj Q w)) ξ‖ := by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc (charFun (μ.map (kbSlabProj Q w)) ξ * Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)).re
          ≤ ‖charFun (μ.map (kbSlabProj Q w)) ξ * Complex.exp (((-u * ξ : ℝ) : ℂ) * Complex.I)‖ :=
            Complex.re_le_norm _
        _ = ‖charFun (μ.map (kbSlabProj Q w)) ξ‖ := by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine hfour.trans ?_
  have hSlo_meas : MeasurableSet {ξ : ℝ | |ξ| ≤ L_cut} := measurableSet_le continuous_abs.measurable measurable_const
  have hShi_meas : MeasurableSet {ξ : ℝ | L_cut < |ξ|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hunion : ({ξ : ℝ | |ξ| ≤ L_cut} ∪ {ξ : ℝ | L_cut < |ξ|}) = univ := by
    ext ξ; simp [le_or_gt]
  have hdisj : Disjoint {ξ : ℝ | |ξ| ≤ L_cut} {ξ : ℝ | L_cut < |ξ|} :=
    Set.disjoint_left.mpr fun ξ h1 h2 => not_lt_of_ge (show |ξ| ≤ L_cut from h1) (show L_cut < |ξ| from h2)
  rw [← setLIntegral_univ, ← hunion, lintegral_union hShi_meas hdisj, mul_add]
  refine add_le_add ?_ ?_
  · have hvol : volume {ξ : ℝ | |ξ| ≤ L_cut} = ENNReal.ofReal (2 * L_cut) := by
      have heq : {ξ : ℝ | |ξ| ≤ L_cut} = Set.Icc (-L_cut) L_cut := by ext ξ; simp [abs_le]
      rw [heq, Real.volume_Icc]; congr 1; ring
    have hlow : ∫⁻ ξ in {ξ : ℝ | |ξ| ≤ L_cut},
        ENNReal.ofReal (Real.exp (-t * |ξ|) * ‖charFun (μ.map (kbSlabProj Q w)) ξ‖) ≤
        ENNReal.ofReal (μ univ).toReal * ENNReal.ofReal (2 * L_cut) := by
      calc _ ≤ ∫⁻ _ξ in {ξ : ℝ | |ξ| ≤ L_cut}, ENNReal.ofReal (μ univ).toReal := by
              refine setLIntegral_mono_ae' hSlo_meas (ae_of_all _ fun ξ _ => ENNReal.ofReal_le_ofReal ?_)
              have hexp1 : Real.exp (-t * |ξ|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ξ])
              calc Real.exp (-t * |ξ|) * ‖charFun (μ.map (kbSlabProj Q w)) ξ‖
                  ≤ 1 * (μ univ).toReal := mul_le_mul hexp1 (hcf_bd ξ) (norm_nonneg _) zero_le_one
                _ = (μ univ).toReal := one_mul _
        _ = ENNReal.ofReal (μ univ).toReal * ENNReal.ofReal (2 * L_cut) := by
              rw [setLIntegral_const, hvol]
    calc ENNReal.ofReal (1 / 2) * ∫⁻ ξ in {ξ : ℝ | |ξ| ≤ L_cut}, _
        ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (μ univ).toReal * ENNReal.ofReal (2 * L_cut)) :=
          mul_le_mul_of_nonneg_left hlow zero_le
      _ = ENNReal.ofReal L_cut * μ univ := by
          rw [ENNReal.ofReal_toReal (measure_ne_top μ univ),
            show ENNReal.ofReal (1 / 2) * (μ univ * ENNReal.ofReal (2 * L_cut)) =
              (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * L_cut)) * μ univ by ring,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 2; ring
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine setLIntegral_mono_ae' hShi_meas (ae_of_all _ fun ξ _ => ENNReal.ofReal_le_ofReal ?_)
    have hexp1 : Real.exp (-t * |ξ|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ξ])
    calc Real.exp (-t * |ξ|) * ‖charFun (μ.map (kbSlabProj Q w)) ξ‖
        ≤ 1 * ‖charFun (μ.map (kbSlabProj Q w)) ξ‖ := by gcongr
      _ = ‖charFun (μ.map (kbSlabProj Q w)) ξ‖ := one_mul _

/-! ### Section 3: Spatial cube grid covering and localized scale-invariant tail bounds -/

private abbrev KBCubeIdx := (Fin 4 → ℤ) × (Fin 2 → ℤ)

private def kbCubeSet (D : ℝ) (c : KBCubeIdx) : Set (Z 4 2) :=
  {z | (∀ i : Fin 4, (c.1 i : ℝ) * D ≤ z.1 i ∧ z.1 i < ((c.1 i : ℝ) + 1) * D) ∧
       (∀ j : Fin 2, (c.2 j : ℝ) * D ≤ z.2 j ∧ z.2 j < ((c.2 j : ℝ) + 1) * D)}

private def kbCubeCenter (D : ℝ) (c : KBCubeIdx) : Z 4 2 :=
  (WithLp.toLp 2 (fun i : Fin 4 => ((c.1 i : ℝ) + 1 / 2) * D),
   WithLp.toLp 2 (fun j : Fin 2 => ((c.2 j : ℝ) + 1 / 2) * D))

private lemma measurableSet_kbCubeSet (D : ℝ) (c : KBCubeIdx) : MeasurableSet (kbCubeSet D c) := by
  unfold kbCubeSet
  have h1 : MeasurableSet {z : Z 4 2 | ∀ i : Fin 4, (c.1 i : ℝ) * D ≤ z.1 i ∧ z.1 i < ((c.1 i : ℝ) + 1) * D} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have hm : Measurable (fun z : Z 4 2 => z.1 i) :=
      ((continuous_apply i).comp ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_fst)).measurable
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have h2 : MeasurableSet {z : Z 4 2 | ∀ j : Fin 2, (c.2 j : ℝ) * D ≤ z.2 j ∧ z.2 j < ((c.2 j : ℝ) + 1) * D} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    have hm : Measurable (fun z : Z 4 2 => z.2 j) :=
      ((continuous_apply j).comp ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_snd)).measurable
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  exact h1.inter h2

private lemma kbCubeSet_subset_closedBall {D : ℝ} (hD : 0 < D) (c : KBCubeIdx) :
    kbCubeSet D c ⊆ Metric.closedBall (kbCubeCenter D c) D := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff]
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) hD.le, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 4, ‖(z.1 - (kbCubeCenter D c).1) i‖ ^ 2 ≤ ∑ _i : Fin 4, (D / 2) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hi := hz.1 i
      have habs : |z.1 i - ((c.1 i : ℝ) + 1 / 2) * D| ≤ D / 2 := by
        rw [abs_le]; constructor <;> linarith [hi.1, hi.2]
      change (z.1 i - ((c.1 i : ℝ) + 1 / 2) * D) ^ 2 ≤ (D / 2) ^ 2
      nlinarith [abs_nonneg (z.1 i - ((c.1 i : ℝ) + 1 / 2) * D), sq_abs (z.1 i - ((c.1 i : ℝ) + 1 / 2) * D)]
    calc _ ≤ ∑ _i : Fin 4, (D / 2) ^ 2 := hsum
      _ = D ^ 2 := by simp; ring
  · rw [← sq_le_sq₀ (norm_nonneg _) hD.le, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : Fin 2, ‖(z.2 - (kbCubeCenter D c).2) j‖ ^ 2 ≤ ∑ _j : Fin 2, (D / 2) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hj := hz.2 j
      have habs : |z.2 j - ((c.2 j : ℝ) + 1 / 2) * D| ≤ D / 2 := by
        rw [abs_le]; constructor <;> linarith [hj.1, hj.2]
      change (z.2 j - ((c.2 j : ℝ) + 1 / 2) * D) ^ 2 ≤ (D / 2) ^ 2
      nlinarith [abs_nonneg (z.2 j - ((c.2 j : ℝ) + 1 / 2) * D), sq_abs (z.2 j - ((c.2 j : ℝ) + 1 / 2) * D)]
    calc _ ≤ ∑ _j : Fin 2, (D / 2) ^ 2 := hsum
      _ = D ^ 2 / 2 := by simp; ring
      _ ≤ D ^ 2 := by nlinarith [sq_nonneg D]

private def kbActiveCubes (R D : ℝ) : Finset KBCubeIdx :=
  let N : ℤ := (⌈R / D⌉₊ : ℤ) + 1
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-N) N) ×ˢ
  (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-N) N)

private lemma kb_closedBall_subset_biUnion_activeCubes {R D : ℝ} (hD : 0 < D) :
    Metric.closedBall (0 : Z 4 2) R ⊆ ⋃ c ∈ kbActiveCubes R D, kbCubeSet D c := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hz
  set c : KBCubeIdx := (fun i => ⌊z.1 i / D⌋, fun j => ⌊z.2 j / D⌋)
  refine Set.mem_biUnion (x := c) ?_ ?_
  · simp only [kbActiveCubes, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    have hcoord_bd : ∀ x : ℝ, |x| ≤ R →
        -((⌈R / D⌉₊ : ℤ) + 1) ≤ ⌊x / D⌋ ∧ ⌊x / D⌋ ≤ (⌈R / D⌉₊ : ℤ) + 1 := fun x hx => by
      have hdiv : |x / D| ≤ R / D := by rw [abs_div, abs_of_pos hD]; exact div_le_div_of_nonneg_right hx hD.le
      have hceil : R / D ≤ (⌈R / D⌉₊ : ℝ) := Nat.le_ceil _
      have h1 : -((⌈R / D⌉₊ : ℝ) + 1) ≤ (⌊x / D⌋ : ℝ) := by
        have := Int.lt_floor_add_one (x / D); linarith [(abs_le.mp hdiv).1]
      have h2 : (⌊x / D⌋ : ℝ) ≤ (⌈R / D⌉₊ : ℝ) + 1 := by
        have := Int.floor_le (x / D); linarith [(abs_le.mp hdiv).2]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    exact ⟨fun i => hcoord_bd (z.1 i) ((PiLp.norm_apply_le z.1 i).trans hz.1),
      fun j => hcoord_bd (z.2 j) ((PiLp.norm_apply_le z.2 j).trans hz.2)⟩
  · exact ⟨fun i => ⟨(le_div_iff₀ hD).mp (Int.floor_le _), (div_lt_iff₀ hD).mp (Int.lt_floor_add_one _)⟩,
      fun j => ⟨(le_div_iff₀ hD).mp (Int.floor_le _), (div_lt_iff₀ hD).mp (Int.lt_floor_add_one _)⟩⟩

/-- Every point of `Z 4 2` belongs to at most `7^6` enlarged balls `closedBall (kbCubeCenter D c) (2 * D)`. -/
private lemma kb_sum_enlarged_ball_measure_le {R D : ℝ} (hD : 0 < D)
    (ρ : Measure (Z 4 2)) :
    ∑ c ∈ kbActiveCubes R D, ρ (Metric.closedBall (kbCubeCenter D c) (2 * D)) ≤
      ENNReal.ofReal ((7 : ℝ) ^ 6) * ρ univ := by
  have hind : ∀ c : KBCubeIdx,
      ρ (Metric.closedBall (kbCubeCenter D c) (2 * D)) =
        ∫⁻ z, (Metric.closedBall (kbCubeCenter D c) (2 * D)).indicator (1 : Z 4 2 → ℝ≥0∞) z ∂ρ := fun c =>
    (lintegral_indicator_one measurableSet_closedBall).symm
  simp_rw [hind]
  rw [← kb_lintegral_finset_sum _ (fun c _ => measurable_one.indicator measurableSet_closedBall)]
  have hpt : ∀ z : Z 4 2,
      ∑ c ∈ kbActiveCubes R D,
        (Metric.closedBall (kbCubeCenter D c) (2 * D)).indicator (1 : Z 4 2 → ℝ≥0∞) z ≤
      ENNReal.ofReal ((7 : ℝ) ^ 6) := fun z => by
    classical
    let hitSet : Finset KBCubeIdx :=
      (Fintype.piFinset fun i : Fin 4 => Finset.Icc (⌊z.1 i / D⌋ - 3) (⌊z.1 i / D⌋ + 3)) ×ˢ
      (Fintype.piFinset fun j : Fin 2 => Finset.Icc (⌊z.2 j / D⌋ - 3) (⌊z.2 j / D⌋ + 3))
    have hcard : hitSet.card = 7 ^ 6 := by
      have hIcc : ∀ a : ℤ, (Finset.Icc (a - 3) (a + 3)).card = 7 := fun a => by
        rw [Int.card_Icc]; omega
      simp only [hitSet, Finset.card_product, Fintype.card_piFinset, hIcc, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      norm_num
    have hsub : ∀ c ∈ kbActiveCubes R D,
        z ∈ Metric.closedBall (kbCubeCenter D c) (2 * D) → c ∈ hitSet := fun c _ hmem => by
      rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at hmem
      simp only [hitSet, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
      have hbd : ∀ (x : ℝ) (k : ℤ), |x - ((k : ℝ) + 1 / 2) * D| ≤ 2 * D →
          ⌊x / D⌋ - 3 ≤ k ∧ k ≤ ⌊x / D⌋ + 3 := fun x k hk => by
        have h1 : |x / D - ((k : ℝ) + 1 / 2)| ≤ 2 := by
          have : (x - ((k : ℝ) + 1 / 2) * D) / D = x / D - ((k : ℝ) + 1 / 2) := by
            field_simp [hD.ne']
          rw [← this, abs_div, abs_of_pos hD, div_le_iff₀ hD]; exact hk
        have hlo := (abs_le.mp h1).1
        have hhi := (abs_le.mp h1).2
        have hf1 := Int.floor_le (x / D)
        have hf2 := Int.lt_floor_add_one (x / D)
        have hk1 : (⌊x / D⌋ : ℝ) - 3 ≤ (k : ℝ) := by linarith
        have hk2 : (k : ℝ) ≤ (⌊x / D⌋ : ℝ) + 3 := by linarith
        exact ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
      exact ⟨fun i => hbd (z.1 i) (c.1 i) ((PiLp.norm_apply_le (z.1 - (kbCubeCenter D c).1) i).trans hmem.1),
        fun j => hbd (z.2 j) (c.2 j) ((PiLp.norm_apply_le (z.2 - (kbCubeCenter D c).2) j).trans hmem.2)⟩
    calc ∑ c ∈ kbActiveCubes R D,
            (Metric.closedBall (kbCubeCenter D c) (2 * D)).indicator (1 : Z 4 2 → ℝ≥0∞) z
        = ∑ c ∈ (kbActiveCubes R D).filter (fun c => z ∈ Metric.closedBall (kbCubeCenter D c) (2 * D)), 1 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases h : z ∈ Metric.closedBall (kbCubeCenter D c) (2 * D)
            · simp [Set.indicator_of_mem h, h]
            · simp [Set.indicator_of_notMem h, h]
      _ = (((kbActiveCubes R D).filter (fun c => z ∈ Metric.closedBall (kbCubeCenter D c) (2 * D))).card : ℝ≥0∞) := by
            simp
      _ ≤ (hitSet.card : ℝ≥0∞) := by
            exact_mod_cast Finset.card_le_card fun c hc => by
              rw [Finset.mem_filter] at hc; exact hsub c hc.1 hc.2
      _ = ENNReal.ofReal ((7 : ℝ) ^ 6) := by
            rw [hcard]; norm_num
  calc ∫⁻ z, ∑ c ∈ kbActiveCubes R D,
          (Metric.closedBall (kbCubeCenter D c) (2 * D)).indicator (1 : Z 4 2 → ℝ≥0∞) z ∂ρ
      ≤ ∫⁻ _z, ENNReal.ofReal ((7 : ℝ) ^ 6) ∂ρ := lintegral_mono hpt
    _ = ENNReal.ofReal ((7 : ℝ) ^ 6) * ρ univ := by rw [lintegral_const]

/-- Scale-invariant localized slab tail bound valid for ALL `D > 0`, `h > 0`, and ALL `L > 0`. -/
private lemma kb_localized_slab_tail {R B K s : ℝ}
    (hB : 0 < B) (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hSlab : KBHasRescaledSlab398 B K s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K →
        ∀ (D L h : ℝ), 0 < D → 0 < L → 0 < h →
          ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
            ∫⁻ w in Metric.closedBall (0 : E 4) B,
              ρ {x : Z 4 2 | ENNReal.ofReal (L * D ^ (s - 1) * h) <
                ρ {y : Z 4 2 | ‖y - x‖ ≤ D ∧ |slabDot φ w (y - x)| ≤ h}} ∂volume ∂volume ≤
          ENNReal.ofReal (C * (ρ univ).toReal * L ^ (-(3.98 : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hbound⟩ := hSlab
  set V_B : ℝ := (volume (Metric.closedBall (0 : E 4) B)).toReal
  have hVB_ne : volume (Metric.closedBall (0 : E 4) B) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hVB_nn : 0 ≤ V_B := ENNReal.toReal_nonneg
  set C_triv : ℝ := (2 * Real.pi) * (V_B + 1) * ((2 : ℝ) ^ (s - 1)) ^ (3.98 : ℝ)
  set C_big : ℝ := (7 : ℝ) ^ 6 * C₀ * ((2 : ℝ) ^ (s - 1)) ^ (3.98 : ℝ)
  set C_tot : ℝ := max C_triv C_big
  refine ⟨C_tot, lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro ρ _ hsupp hfrost D L h hD hL hh
  set α : ℝ := (2 : ℝ) ^ (s - 1)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  by_cases hL_ge : α ≤ L
  · -- Apply rescaled slab bound on each enlarged cube ball with `L' = L / α ≥ 1`
    set L' : ℝ := L / α
    have hL'_ge1 : 1 ≤ L' := (one_le_div hα_pos).mpr hL_ge
    have hthresh : L' * (2 * D) ^ (s - 1) * h = L * D ^ (s - 1) * h := by
      dsimp only [L', α]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hD.le]
      field_simp [hα_pos.ne']
    have hpt : ∀ (φ : ℝ) (w : E 4),
        ρ {x : Z 4 2 | ENNReal.ofReal (L * D ^ (s - 1) * h) <
            ρ {y : Z 4 2 | ‖y - x‖ ≤ D ∧ |slabDot φ w (y - x)| ≤ h}} ≤
        ∑ c ∈ kbActiveCubes R D,
          (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
            {x : Z 4 2 | ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
              (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} := fun φ w => by
      set S_bad : Set (Z 4 2) := {x : Z 4 2 | ENNReal.ofReal (L * D ^ (s - 1) * h) <
          ρ {y : Z 4 2 | ‖y - x‖ ≤ D ∧ |slabDot φ w (y - x)| ≤ h}}
      have hcov : S_bad ⊆ (Metric.closedBall (0 : Z 4 2) R)ᶜ ∪
          ⋃ c ∈ kbActiveCubes R D, (kbCubeSet D c ∩ S_bad) := fun x hx => by
        by_cases hxB : x ∈ Metric.closedBall (0 : Z 4 2) R
        · right
          obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (kb_closedBall_subset_biUnion_activeCubes hD hxB)
          exact Set.mem_iUnion₂.mpr ⟨c, hc, hxc, hx⟩
        · left; exact hxB
      calc ρ S_bad
          ≤ ρ ((Metric.closedBall (0 : Z 4 2) R)ᶜ ∪ ⋃ c ∈ kbActiveCubes R D, (kbCubeSet D c ∩ S_bad)) :=
            measure_mono hcov
        _ ≤ ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ +
              ρ (⋃ c ∈ kbActiveCubes R D, (kbCubeSet D c ∩ S_bad)) := measure_union_le _ _
        _ = ρ (⋃ c ∈ kbActiveCubes R D, (kbCubeSet D c ∩ S_bad)) := by rw [hsupp, zero_add]
        _ ≤ ∑ c ∈ kbActiveCubes R D, ρ (kbCubeSet D c ∩ S_bad) := measure_biUnion_finset_le _ _
        _ ≤ _ := by
            refine Finset.sum_le_sum fun c _ => ?_
            set B_c : Set (Z 4 2) := Metric.closedBall (kbCubeCenter D c) (2 * D)
            have hsub_c : kbCubeSet D c ∩ S_bad ⊆
                B_c ∩ {x : Z 4 2 | ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
                  (ρ.restrict B_c) {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} := by
              rintro x ⟨hxc, hxbad⟩
              have hx_ball : ‖x - kbCubeCenter D c‖ ≤ D := by
                have := kbCubeSet_subset_closedBall hD c hxc
                rwa [Metric.mem_closedBall, dist_eq_norm] at this
              refine ⟨?_, ?_⟩
              · rw [Metric.mem_closedBall, dist_eq_norm]; linarith
              · simp only [Set.mem_setOf_eq, hthresh]
                refine lt_of_lt_of_le hxbad ?_
                rw [Measure.restrict_apply']
                · refine measure_mono fun y ⟨hy1, hy2⟩ => ⟨hy2, ?_⟩
                  rw [Metric.mem_closedBall, dist_eq_norm]
                  calc ‖y - kbCubeCenter D c‖ = ‖(y - x) + (x - kbCubeCenter D c)‖ := by congr 1; abel
                    _ ≤ ‖y - x‖ + ‖x - kbCubeCenter D c‖ := norm_add_le _ _
                    _ ≤ D + D := add_le_add hy1 hx_ball
                    _ = 2 * D := by ring
                · exact measurableSet_closedBall
            calc ρ (kbCubeSet D c ∩ S_bad)
                ≤ ρ (B_c ∩ {x : Z 4 2 | ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
                    (ρ.restrict B_c) {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}}) := measure_mono hsub_c
              _ = (ρ.restrict B_c) {x : Z 4 2 | ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
                    (ρ.restrict B_c) {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} := by
                  rw [Measure.restrict_apply' measurableSet_closedBall, Set.inter_comm]
    -- Check measurability of each summand for swapping `Finset.sum` out of `∫⁻`
    have hm_cube : ∀ c : KBCubeIdx,
        Measurable (fun p : ℝ × E 4 =>
          (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
            {x : Z 4 2 | ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
              (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                {y : Z 4 2 | |slabDot p.1 p.2 (y - x)| ≤ h}}) := fun c => by
      set σ_c := ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D))
      have hsd_cont : Continuous (fun q : ((ℝ × E 4) × Z 4 2) × Z 4 2 =>
          |slabDot q.1.1.1 q.1.1.2 (q.2 - q.1.2)|) := by
        unfold slabDot
        have h1 : Continuous (fun q : ((ℝ × E 4) × Z 4 2) × Z 4 2 => unitDir2 q.1.1.1) := by
          unfold unitDir2
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact Real.continuous_cos.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
          · exact Real.continuous_sin.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
        have hsub : Continuous (fun q : ((ℝ × E 4) × Z 4 2) × Z 4 2 => q.2 - q.1.2) :=
          continuous_snd.sub (continuous_snd.comp continuous_fst)
        exact ((h1.inner (continuous_snd.comp hsub)).sub
          ((continuous_snd.comp (continuous_fst.comp continuous_fst)).inner
            (continuous_fst.comp hsub))).abs
      have hS_meas : MeasurableSet {q : ((ℝ × E 4) × Z 4 2) × Z 4 2 |
          |slabDot q.1.1.1 q.1.1.2 (q.2 - q.1.2)| ≤ h} :=
        measurableSet_le hsd_cont.measurable measurable_const
      have hinner_meas : Measurable (fun r : (ℝ × E 4) × Z 4 2 =>
          σ_c {y : Z 4 2 | |slabDot r.1.1 r.1.2 (y - r.2)| ≤ h}) :=
        kb_measurable_slice_measure σ_c hS_meas
      have hT_meas : MeasurableSet {r : (ℝ × E 4) × Z 4 2 |
          ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
            σ_c {y : Z 4 2 | |slabDot r.1.1 r.1.2 (y - r.2)| ≤ h}} :=
        measurableSet_lt measurable_const hinner_meas
      exact kb_measurable_slice_measure σ_c hT_meas
    have hstep1 : ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫⁻ w in Metric.closedBall (0 : E 4) B,
          ρ {x : Z 4 2 | ENNReal.ofReal (L * D ^ (s - 1) * h) <
            ρ {y : Z 4 2 | ‖y - x‖ ≤ D ∧ |slabDot φ w (y - x)| ≤ h}} ∂volume ∂volume ≤
        ∑ c ∈ kbActiveCubes R D,
          ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
            ∫⁻ w in Metric.closedBall (0 : E 4) B,
              (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                {x : Z 4 2 | ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
                  (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                    {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} ∂volume ∂volume := by
      calc _ ≤ ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ∫⁻ w in Metric.closedBall (0 : E 4) B,
                ∑ c ∈ kbActiveCubes R D,
                  (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                    {x : Z 4 2 | ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
                      (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                        {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} ∂volume ∂volume :=
            lintegral_mono fun φ => lintegral_mono fun w => hpt φ w
        _ = _ := by
            have hin : ∀ φ : ℝ, ∫⁻ w in Metric.closedBall (0 : E 4) B,
                ∑ c ∈ kbActiveCubes R D,
                  (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                    {x : Z 4 2 | ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
                      (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                        {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} ∂volume =
                ∑ c ∈ kbActiveCubes R D, ∫⁻ w in Metric.closedBall (0 : E 4) B,
                  (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                    {x : Z 4 2 | ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
                      (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                        {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} ∂volume := fun φ =>
              kb_lintegral_finset_sum _ fun c _ => kb_meas_comp_prodMk (hm_cube c) measurable_const measurable_id
            simp_rw [hin]
            exact kb_lintegral_finset_sum _ fun c _ => (hm_cube c).lintegral_prod_right'
    refine hstep1.trans ?_
    have hterm : ∀ c ∈ kbActiveCubes R D,
        ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
          ∫⁻ w in Metric.closedBall (0 : E 4) B,
            (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
              {x : Z 4 2 | ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * h) <
                (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
                  {y : Z 4 2 | |slabDot φ w (y - x)| ≤ h}} ∂volume ∂volume ≤
        ENNReal.ofReal (C₀ * L' ^ (-(3.98 : ℝ))) *
          ρ (Metric.closedBall (kbCubeCenter D c) (2 * D)) := fun c _ => by
      set σ_c := ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D))
      have hsupp_c : σ_c (Metric.closedBall (kbCubeCenter D c) (2 * D))ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self, measure_empty]
      have hfrost_c : Frost σ_c s K := fun z r hr =>
        (Measure.restrict_le_self _).trans (hfrost z r hr)
      have h1 := hbound (kbCubeCenter D c) (2 * D) (by positivity) σ_c hsupp_c hfrost_c L' h hL'_ge1 hh
      refine h1.trans (le_of_eq ?_)
      have hmass_c : σ_c univ = ρ (Metric.closedBall (kbCubeCenter D c) (2 * D)) :=
        Measure.restrict_apply_univ _
      rw [show C₀ * (σ_c univ).toReal * L' ^ (-(3.98 : ℝ)) =
          (C₀ * L' ^ (-(3.98 : ℝ))) * (σ_c univ).toReal by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top σ_c univ), hmass_c]
    calc ∑ c ∈ kbActiveCubes R D, _
        ≤ ∑ c ∈ kbActiveCubes R D,
            ENNReal.ofReal (C₀ * L' ^ (-(3.98 : ℝ))) *
              ρ (Metric.closedBall (kbCubeCenter D c) (2 * D)) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (C₀ * L' ^ (-(3.98 : ℝ))) *
            ∑ c ∈ kbActiveCubes R D, ρ (Metric.closedBall (kbCubeCenter D c) (2 * D)) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (C₀ * L' ^ (-(3.98 : ℝ))) * (ENNReal.ofReal ((7 : ℝ) ^ 6) * ρ univ) :=
          mul_le_mul_of_nonneg_left (kb_sum_enlarged_ball_measure_le hD ρ) zero_le
      _ ≤ ENNReal.ofReal (C_tot * (ρ univ).toReal * L ^ (-(3.98 : ℝ))) := by
          have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
          nth_rw 1 [← ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hL'_pow : L' ^ (-(3.98 : ℝ)) = α ^ (3.98 : ℝ) * L ^ (-(3.98 : ℝ)) := by
            dsimp only [L']
            rw [Real.div_rpow hL.le hα_pos.le, Real.rpow_neg hα_pos.le, div_inv_eq_mul, mul_comm]
          rw [hL'_pow]
          have hbig : C_big ≤ C_tot := le_max_right _ _
          calc C₀ * (α ^ (3.98 : ℝ) * L ^ (-(3.98 : ℝ))) * (7 : ℝ) ^ 6 * (ρ univ).toReal
              = C_big * (ρ univ).toReal * L ^ (-(3.98 : ℝ)) := by dsimp only [C_big, α]; ring
            _ ≤ C_tot * (ρ univ).toReal * L ^ (-(3.98 : ℝ)) := by gcongr
  · -- Trivial bound for `0 < L < α`: since `L / α < 1`, `(L / α)^(-3.98) > 1`
    push Not at hL_ge
    have htriv : ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫⁻ w in Metric.closedBall (0 : E 4) B,
          ρ {x : Z 4 2 | ENNReal.ofReal (L * D ^ (s - 1) * h) <
            ρ {y : Z 4 2 | ‖y - x‖ ≤ D ∧ |slabDot φ w (y - x)| ≤ h}} ∂volume ∂volume ≤
        ENNReal.ofReal (2 * Real.pi) * volume (Metric.closedBall (0 : E 4) B) * ρ univ := by
      calc _ ≤ ∫⁻ _φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ∫⁻ _w in Metric.closedBall (0 : E 4) B, ρ univ ∂volume ∂volume :=
            lintegral_mono fun _ => lintegral_mono fun _ => measure_mono (Set.subset_univ _)
        _ = ENNReal.ofReal (2 * Real.pi) * volume (Metric.closedBall (0 : E 4) B) * ρ univ := by
            simp only [setLIntegral_const, Real.volume_Icc, sub_zero]; ring
    refine htriv.trans ?_
    have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hVB_ne]
    nth_rw 1 [← ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1_le : 1 ≤ (L / α) ^ (-(3.98 : ℝ)) := by
      rw [Real.rpow_neg (div_nonneg hL.le hα_pos.le)]
      refine one_le_inv₀ (Real.rpow_pos_of_pos (div_pos hL hα_pos) _) |>.mpr ?_
      exact Real.rpow_le_one (div_nonneg hL.le hα_pos.le) ((div_le_one hα_pos).mpr hL_ge.le) (by norm_num)
    have hpow_eq : (L / α) ^ (-(3.98 : ℝ)) = α ^ (3.98 : ℝ) * L ^ (-(3.98 : ℝ)) := by
      rw [Real.div_rpow hL.le hα_pos.le, Real.rpow_neg hα_pos.le, div_inv_eq_mul, mul_comm]
    rw [hpow_eq] at h1_le
    have htriv_le : C_triv ≤ C_tot := le_max_left _ _
    calc 2 * Real.pi * V_B * (ρ univ).toReal
        ≤ 2 * Real.pi * (V_B + 1) * (ρ univ).toReal * (α ^ (3.98 : ℝ) * L ^ (-(3.98 : ℝ))) := by
          have hstep : 2 * Real.pi * V_B * (ρ univ).toReal ≤ 2 * Real.pi * (V_B + 1) * (ρ univ).toReal := by
            have : 0 ≤ 2 * Real.pi * (ρ univ).toReal := by positivity
            nlinarith
          calc 2 * Real.pi * V_B * (ρ univ).toReal
              ≤ 2 * Real.pi * (V_B + 1) * (ρ univ).toReal * 1 := by linarith
            _ ≤ 2 * Real.pi * (V_B + 1) * (ρ univ).toReal * (α ^ (3.98 : ℝ) * L ^ (-(3.98 : ℝ))) :=
                mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = C_triv * (ρ univ).toReal * L ^ (-(3.98 : ℝ)) := by dsimp only [C_triv, α]; ring
      _ ≤ C_tot * (ρ univ).toReal * L ^ (-(3.98 : ℝ)) := by gcongr

/-- Scale-invariant localized angular union tail bound valid for ALL `D > 0`, `h > 0`, and ALL `L > 0`. -/
private lemma kb_localized_union_tail {R b K s : ℝ}
    (hb : 0 < b) (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hUnion : KBHasRescaledUnion277 b K s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K →
        ∀ (D L h : ℝ), 0 < D → 0 < L → 0 < h →
          ∫⁻ A in box 4 2 b,
            ρ {x : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (L * D ^ (s - 1) * h) <
                ρ {y : Z 4 2 | ‖y - x‖ ≤ D ∧ |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h}} ∂volume ≤
          ENNReal.ofReal (C * (ρ univ).toReal * L ^ (-(2.77 : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hbound⟩ := hUnion
  set V_box : ℝ := (volume (box 4 2 b)).toReal
  have hVbox_ne : volume (box 4 2 b) ≠ ⊤ := by
    have hsub : box 4 2 b ⊆ (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 4 => Set.Icc (-b) b : Set (Mat 4 2)) := by
      intro A hA i _ j _; exact abs_le.mp (hA i j)
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    change (volume : Measure (Fin 2 → Fin 4 → ℝ)) (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 4 => Set.Icc (-b) b) ≠ ⊤
    rw [MeasureTheory.volume_pi_pi]
    refine ENNReal.prod_ne_top fun i _ => ?_
    rw [MeasureTheory.volume_pi_pi]
    refine ENNReal.prod_ne_top fun j _ => ?_
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hVbox_nn : 0 ≤ V_box := ENNReal.toReal_nonneg
  set α : ℝ := 2 * (2 : ℝ) ^ (s - 1)
  have hα_pos : 0 < α := by positivity
  set C_triv : ℝ := (V_box + 1) * α ^ (2.77 : ℝ)
  set C_big : ℝ := (7 : ℝ) ^ 6 * C₀ * α ^ (2.77 : ℝ)
  set C_tot : ℝ := max C_triv C_big
  refine ⟨C_tot, lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro ρ _ hsupp hfrost D L h hD hL hh
  by_cases hL_ge : α ≤ L
  · set L' : ℝ := L / α
    have hL'_ge1 : 1 ≤ L' := (one_le_div hα_pos).mpr hL_ge
    have hthresh : L' * (2 * D) ^ (s - 1) * (2 * h) = L * D ^ (s - 1) * h := by
      dsimp only [L', α]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hD.le]
      have h2s : (2 : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [h2s]
    -- Rational reduction: for `A ∈ box 4 2 b` and `x, y ∈ closedBall (kbCubeCenter D c) (2 * D)`,
    -- enlarging `h` to `2 * h` lets us replace `∃ φ ∈ [0, 2π]` by `∃ q : ℚ` with `(q : ℝ) ∈ [0, 2π]`.
    have hunit_lip : ∀ φ₁ φ₂ : ℝ, ‖unitDir2 φ₁ - unitDir2 φ₂‖ ≤ 2 * |φ₁ - φ₂| := fun φ₁ φ₂ => by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, unitDir2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      have hc : |Real.cos φ₁ - Real.cos φ₂| ≤ |φ₁ - φ₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul φ₁ φ₂
      have hs : |Real.sin φ₁ - Real.sin φ₂| ≤ |φ₁ - φ₂| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul φ₁ φ₂
      have hc2 : (Real.cos φ₁ - Real.cos φ₂) ^ 2 ≤ (φ₁ - φ₂) ^ 2 := by
        rw [← sq_abs (Real.cos φ₁ - Real.cos φ₂), ← sq_abs (φ₁ - φ₂)]
        nlinarith [abs_nonneg (Real.cos φ₁ - Real.cos φ₂), abs_nonneg (φ₁ - φ₂)]
      have hs2 : (Real.sin φ₁ - Real.sin φ₂) ^ 2 ≤ (φ₁ - φ₂) ^ 2 := by
        rw [← sq_abs (Real.sin φ₁ - Real.sin φ₂), ← sq_abs (φ₁ - φ₂)]
        nlinarith [abs_nonneg (Real.sin φ₁ - Real.sin φ₂), abs_nonneg (φ₁ - φ₂)]
      nlinarith [sq_abs (φ₁ - φ₂)]
    have hPA_bd : ∀ {A : Mat 4 2}, A ∈ box 4 2 b → ∀ z : Z 4 2,
        ‖PA A z‖ ≤ (1 + 4 * b) * ‖z‖ := fun {A} hA z => by
      unfold PA
      have hAz : ‖Matrix.toEuclideanLin A z.1‖ ≤ 4 * b * ‖z.1‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
        have hrow : ∀ i : Fin 2, |(Matrix.toEuclideanLin A z.1) i| ≤ 2 * b * ‖z.1‖ := fun i => by
          rw [toEuclideanLin_coord_kb]
          have h1 : |∑ j : Fin 4, A i j * z.1 j| ≤ ∑ j : Fin 4, b * ‖z.1‖ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (hA i j) (PiLp.norm_apply_le z.1 j) (abs_nonneg _) hb.le
          have hsum4 : ∑ _j : Fin 4, b * ‖z.1‖ = 4 * b * ‖z.1‖ := by simp; ring
          -- Actually 4 * b * ‖z.1‖ per row gives 4√2 b ≤ 8 b; wait: use Cauchy-Schwarz for 2 b!
          have hcs : |∑ j : Fin 4, A i j * z.1 j| ≤
              ‖WithLp.toLp 2 (fun j : Fin 4 => A i j)‖ * ‖z.1‖ := by
            have heq : ∑ j : Fin 4, A i j * z.1 j =
                inner ℝ (WithLp.toLp 2 (fun j : Fin 4 => A i j)) z.1 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct]
              simp [dotProduct, mul_comm]
            rw [heq]; exact abs_real_inner_le_norm _ _
          have hAnorm : ‖WithLp.toLp 2 (fun j : Fin 4 => A i j)‖ ≤ 2 * b := by
            rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
            have : ∑ j : Fin 4, ‖A i j‖ ^ 2 ≤ ∑ _j : Fin 4, b ^ 2 :=
              Finset.sum_le_sum fun j _ => by
                rw [Real.norm_eq_abs, sq_abs]
                have := hA i j
                nlinarith [abs_nonneg (A i j), sq_abs (A i j)]
            calc _ ≤ ∑ _j : Fin 4, b ^ 2 := this
              _ = (2 * b) ^ 2 := by simp; ring
          exact hcs.trans (mul_le_mul_of_nonneg_right hAnorm (norm_nonneg _))
        calc ∑ i : Fin 2, ‖(Matrix.toEuclideanLin A z.1) i‖ ^ 2
            ≤ ∑ _i : Fin 2, (2 * b * ‖z.1‖) ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [Real.norm_eq_abs, sq_abs]
              have := hrow i
              nlinarith [abs_nonneg ((Matrix.toEuclideanLin A z.1) i), sq_abs ((Matrix.toEuclideanLin A z.1) i)]
          _ = 8 * b ^ 2 * ‖z.1‖ ^ 2 := by simp; ring
          _ ≤ (4 * b * ‖z.1‖) ^ 2 := by nlinarith [sq_nonneg (b * ‖z.1‖)]
      calc ‖z.2 - Matrix.toEuclideanLin A z.1‖
          ≤ ‖z.2‖ + ‖Matrix.toEuclideanLin A z.1‖ := norm_sub_le _ _
        _ ≤ ‖z‖ + 4 * b * ‖z.1‖ := add_le_add (le_max_right _ _) hAz
        _ ≤ ‖z‖ + 4 * b * ‖z‖ := by gcongr; exact le_max_left _ _
        _ = (1 + 4 * b) * ‖z‖ := by ring
    let ratSet (c : KBCubeIdx) (A : Mat 4 2) : Set (Z 4 2) :=
      {x : Z 4 2 | ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
        ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * (2 * h)) <
          (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D)))
            {y : Z 4 2 | |inner ℝ (unitDir2 (q : ℝ)) (PA A (y - x))| ≤ 2 * h}}
    have hpt : ∀ A ∈ box 4 2 b,
        ρ {x : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (L * D ^ (s - 1) * h) <
              ρ {y : Z 4 2 | ‖y - x‖ ≤ D ∧ |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h}} ≤
        ∑ c ∈ kbActiveCubes R D,
          (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D))) (ratSet c A) := fun A hA => by
      set S_bad : Set (Z 4 2) := {x : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (L * D ^ (s - 1) * h) <
            ρ {y : Z 4 2 | ‖y - x‖ ≤ D ∧ |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h}}
      have hcov : S_bad ⊆ (Metric.closedBall (0 : Z 4 2) R)ᶜ ∪
          ⋃ c ∈ kbActiveCubes R D, (kbCubeSet D c ∩ S_bad) := fun x hx => by
        by_cases hxB : x ∈ Metric.closedBall (0 : Z 4 2) R
        · right
          obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (kb_closedBall_subset_biUnion_activeCubes hD hxB)
          exact Set.mem_iUnion₂.mpr ⟨c, hc, hxc, hx⟩
        · left; exact hxB
      calc ρ S_bad
          ≤ ρ ((Metric.closedBall (0 : Z 4 2) R)ᶜ ∪ ⋃ c ∈ kbActiveCubes R D, (kbCubeSet D c ∩ S_bad)) :=
            measure_mono hcov
        _ ≤ ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ +
              ρ (⋃ c ∈ kbActiveCubes R D, (kbCubeSet D c ∩ S_bad)) := measure_union_le _ _
        _ = ρ (⋃ c ∈ kbActiveCubes R D, (kbCubeSet D c ∩ S_bad)) := by rw [hsupp, zero_add]
        _ ≤ ∑ c ∈ kbActiveCubes R D, ρ (kbCubeSet D c ∩ S_bad) := measure_biUnion_finset_le _ _
        _ ≤ _ := by
            refine Finset.sum_le_sum fun c _ => ?_
            set B_c : Set (Z 4 2) := Metric.closedBall (kbCubeCenter D c) (2 * D)
            have hsub_c : kbCubeSet D c ∩ S_bad ⊆ B_c ∩ ratSet c A := by
              rintro x ⟨hxc, φ, hφ, hxbad⟩
              have hx_ball : ‖x - kbCubeCenter D c‖ ≤ D := by
                have := kbCubeSet_subset_closedBall hD c hxc
                rwa [Metric.mem_closedBall, dist_eq_norm] at this
              refine ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; linarith, ?_⟩
              -- Find a rational `q ∈ [0, 2π]` close to `φ`
              set δ : ℝ := min (Real.pi) (h / (8 * (1 + 4 * b) * D + 1))
              have hδ_pos : 0 < δ := lt_min Real.pi_pos (by positivity)
              have hex_q : ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ |(q : ℝ) - φ| ≤ δ := by
                by_cases hφ_lo : φ ≤ Real.pi
                · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show φ < φ + δ by linarith)
                  refine ⟨q, ⟨by linarith [hφ.1], by linarith [min_le_left Real.pi (h / (8 * (1 + 4 * b) * D + 1))]⟩, ?_⟩
                  rw [abs_of_pos (by linarith)]; linarith
                · push Not at hφ_lo
                  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show φ - δ < φ by linarith)
                  refine ⟨q, ⟨by linarith [min_le_left Real.pi (h / (8 * (1 + 4 * b) * D + 1))], by linarith [hφ.2]⟩, ?_⟩
                  rw [abs_of_neg (by linarith)]; linarith
              obtain ⟨q, hq_mem, hq_dist⟩ := hex_q
              refine ⟨q, hq_mem, ?_⟩
              rw [hthresh]
              refine lt_of_lt_of_le hxbad ?_
              rw [Measure.restrict_apply' measurableSet_closedBall]
              refine measure_mono fun y ⟨hy1, hy2⟩ => ⟨?_, ?_⟩
              · have hPAy : ‖PA A (y - x)‖ ≤ (1 + 4 * b) * D :=
                  (hPA_bd hA (y - x)).trans (mul_le_mul_of_nonneg_left hy1 (by positivity))
                have hdiff : |inner ℝ (unitDir2 (q : ℝ)) (PA A (y - x)) -
                    inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h := by
                  rw [← inner_sub_left]
                  calc |inner ℝ (unitDir2 (q : ℝ) - unitDir2 φ) (PA A (y - x))|
                      ≤ ‖unitDir2 (q : ℝ) - unitDir2 φ‖ * ‖PA A (y - x)‖ := abs_real_inner_le_norm _ _
                    _ ≤ (2 * |(q : ℝ) - φ|) * ((1 + 4 * b) * D) :=
                        mul_le_mul (hunit_lip (q : ℝ) φ) hPAy (norm_nonneg _) (by positivity)
                    _ ≤ (2 * (h / (8 * (1 + 4 * b) * D + 1))) * ((1 + 4 * b) * D) := by
                        gcongr; exact hq_dist.trans (min_le_right _ _)
                    _ ≤ h := by
                        have hden : 0 < 8 * (1 + 4 * b) * D + 1 := by positivity
                        rw [show 2 * (h / (8 * (1 + 4 * b) * D + 1)) * ((1 + 4 * b) * D) =
                          h * (2 * (1 + 4 * b) * D / (8 * (1 + 4 * b) * D + 1)) by ring]
                        refine mul_le_of_le_one_right hh.le ((div_le_one hden).mpr ?_)
                        nlinarith
                calc |inner ℝ (unitDir2 (q : ℝ)) (PA A (y - x))|
                    = |(inner ℝ (unitDir2 (q : ℝ)) (PA A (y - x)) - inner ℝ (unitDir2 φ) (PA A (y - x))) +
                        inner ℝ (unitDir2 φ) (PA A (y - x))| := by ring_nf
                  _ ≤ |inner ℝ (unitDir2 (q : ℝ)) (PA A (y - x)) - inner ℝ (unitDir2 φ) (PA A (y - x))| +
                        |inner ℝ (unitDir2 φ) (PA A (y - x))| := abs_add_le _ _
                  _ ≤ h + h := add_le_add hdiff hy2
                  _ = 2 * h := by ring
              · rw [Metric.mem_closedBall, dist_eq_norm]
                calc ‖y - kbCubeCenter D c‖ = ‖(y - x) + (x - kbCubeCenter D c)‖ := by congr 1; abel
                  _ ≤ ‖y - x‖ + ‖x - kbCubeCenter D c‖ := norm_add_le _ _
                  _ ≤ D + D := add_le_add hy1 hx_ball
                  _ = 2 * D := by ring
            calc ρ (kbCubeSet D c ∩ S_bad)
                ≤ ρ (B_c ∩ ratSet c A) := measure_mono hsub_c
              _ = (ρ.restrict B_c) (ratSet c A) := by
                  rw [Measure.restrict_apply' measurableSet_closedBall, Set.inter_comm]
    -- Each `A ↦ σ_c (ratSet c A)` is measurable since `ratSet` is a countable union over `q : ℚ`
    have hm_rat : ∀ c : KBCubeIdx,
        Measurable (fun A : Mat 4 2 =>
          (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D))) (ratSet c A)) := fun c => by
      set σ_c := ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D))
      have hPA_cont : Continuous (fun p : (Mat 4 2 × Z 4 2) × Z 4 2 => PA p.1.1 (p.2 - p.1.2)) := by
        unfold PA
        have hsub : Continuous (fun p : (Mat 4 2 × Z 4 2) × Z 4 2 => p.2 - p.1.2) :=
          continuous_snd.sub (continuous_snd.comp continuous_fst)
        have hlin : Continuous (fun p : (Mat 4 2 × Z 4 2) × Z 4 2 =>
            Matrix.toEuclideanLin p.1.1 (p.2 - p.1.2).1) := by
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
          have heq : (fun p : (Mat 4 2 × Z 4 2) × Z 4 2 => (Matrix.toEuclideanLin p.1.1 (p.2 - p.1.2).1) i) =
              fun p => ∑ j : Fin 4, p.1.1 i j * (p.2 - p.1.2).1 j := by
            funext p; exact toEuclideanLin_coord_kb p.1.1 (p.2 - p.1.2).1 i
          change Continuous (fun p : (Mat 4 2 × Z 4 2) × Z 4 2 => (Matrix.toEuclideanLin p.1.1 (p.2 - p.1.2).1) i)
          rw [heq]
          simp_rw [Fin.sum_univ_four]
          have hterm : ∀ j : Fin 4, Continuous (fun p : (Mat 4 2 × Z 4 2) × Z 4 2 =>
              p.1.1 i j * (p.2 - p.1.2).1 j) := fun j =>
            (((continuous_apply j).comp ((continuous_apply i).comp
              (continuous_fst.comp continuous_fst))).mul
              ((continuous_apply j).comp ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp
                (continuous_fst.comp hsub))))
          exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
        exact (continuous_snd.comp hsub).sub hlin
      have hS_meas : ∀ q : ℚ, MeasurableSet {r : Mat 4 2 × Z 4 2 |
          (q : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
          ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * (2 * h)) <
            σ_c {y : Z 4 2 | |inner ℝ (unitDir2 (q : ℝ)) (PA r.1 (y - r.2))| ≤ 2 * h}} := fun q => by
        have hSetY : MeasurableSet {p : (Mat 4 2 × Z 4 2) × Z 4 2 |
            |inner ℝ (unitDir2 (q : ℝ)) (PA p.1.1 (p.2 - p.1.2))| ≤ 2 * h} :=
          measurableSet_le ((continuous_const.inner hPA_cont).abs).measurable measurable_const
        have hinner : Measurable (fun r : Mat 4 2 × Z 4 2 =>
            σ_c {y : Z 4 2 | |inner ℝ (unitDir2 (q : ℝ)) (PA r.1 (y - r.2))| ≤ 2 * h}) :=
          kb_measurable_slice_measure σ_c hSetY
        by_cases hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi)
        · simp only [hq, true_and]; exact measurableSet_lt measurable_const hinner
        · simp only [hq, false_and, Set.setOf_false, MeasurableSet.empty]
      have hU_meas : MeasurableSet {r : Mat 4 2 × Z 4 2 | r.2 ∈ ratSet c r.1} := by
        have heq : {r : Mat 4 2 × Z 4 2 | r.2 ∈ ratSet c r.1} =
            ⋃ q : ℚ, {r : Mat 4 2 × Z 4 2 | (q : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
              ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * (2 * h)) <
                σ_c {y : Z 4 2 | |inner ℝ (unitDir2 (q : ℝ)) (PA r.1 (y - r.2))| ≤ 2 * h}} := by
          ext r; simp only [Set.mem_setOf_eq, Set.mem_iUnion, ratSet, σ_c]
        rw [heq]; exact MeasurableSet.iUnion hS_meas
      exact kb_measurable_slice_measure σ_c hU_meas
    have hbox_meas : MeasurableSet (box 4 2 b) := by
      unfold box
      have heq : {A : Mat 4 2 | ∀ i j, |A i j| ≤ b} =
          ⋂ i : Fin 2, ⋂ j : Fin 4, {A : Mat 4 2 | |A i j| ≤ b} := by ext A; simp
      rw [heq]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      have hAij : Continuous (fun A : Mat 4 2 => A i j) := (continuous_apply j).comp (continuous_apply i)
      exact measurableSet_le hAij.abs.measurable measurable_const
    have hstep1 : ∫⁻ A in box 4 2 b,
        ρ {x : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (L * D ^ (s - 1) * h) <
            ρ {y : Z 4 2 | ‖y - x‖ ≤ D ∧ |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h}} ∂volume ≤
        ∑ c ∈ kbActiveCubes R D,
          ∫⁻ A in box 4 2 b,
            (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D))) (ratSet c A) ∂volume := by
      calc _ ≤ ∫⁻ A in box 4 2 b, ∑ c ∈ kbActiveCubes R D,
              (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D))) (ratSet c A) ∂volume :=
            setLIntegral_mono_ae' hbox_meas (ae_of_all _ hpt)
        _ = _ := kb_lintegral_finset_sum _ fun c _ => hm_rat c
    refine hstep1.trans ?_
    have hterm : ∀ c ∈ kbActiveCubes R D,
        ∫⁻ A in box 4 2 b,
          (ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D))) (ratSet c A) ∂volume ≤
        ENNReal.ofReal (C₀ * L' ^ (-(2.77 : ℝ))) *
          ρ (Metric.closedBall (kbCubeCenter D c) (2 * D)) := fun c _ => by
      set σ_c := ρ.restrict (Metric.closedBall (kbCubeCenter D c) (2 * D))
      have hsupp_c : σ_c (Metric.closedBall (kbCubeCenter D c) (2 * D))ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self, measure_empty]
      have hfrost_c : Frost σ_c s K := fun z r hr => (Measure.restrict_le_self _).trans (hfrost z r hr)
      have hsub_rat : ∀ A : Mat 4 2, ratSet c A ⊆
          {x : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (L' * (2 * D) ^ (s - 1) * (2 * h)) <
              σ_c {y : Z 4 2 | |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ 2 * h}} := fun A x ⟨q, hq1, hq2⟩ =>
        ⟨(q : ℝ), hq1, hq2⟩
      have h1 := (lintegral_mono fun A => measure_mono (hsub_rat A)).trans
        (hbound (kbCubeCenter D c) (2 * D) (by positivity) σ_c hsupp_c hfrost_c L' (2 * h) hL'_ge1 (by positivity))
      refine h1.trans (le_of_eq ?_)
      have hmass_c : σ_c univ = ρ (Metric.closedBall (kbCubeCenter D c) (2 * D)) :=
        Measure.restrict_apply_univ _
      rw [show C₀ * (σ_c univ).toReal * L' ^ (-(2.77 : ℝ)) =
          (C₀ * L' ^ (-(2.77 : ℝ))) * (σ_c univ).toReal by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top σ_c univ), hmass_c]
    calc ∑ c ∈ kbActiveCubes R D, _
        ≤ ∑ c ∈ kbActiveCubes R D,
            ENNReal.ofReal (C₀ * L' ^ (-(2.77 : ℝ))) *
              ρ (Metric.closedBall (kbCubeCenter D c) (2 * D)) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (C₀ * L' ^ (-(2.77 : ℝ))) *
            ∑ c ∈ kbActiveCubes R D, ρ (Metric.closedBall (kbCubeCenter D c) (2 * D)) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (C₀ * L' ^ (-(2.77 : ℝ))) * (ENNReal.ofReal ((7 : ℝ) ^ 6) * ρ univ) :=
          mul_le_mul_of_nonneg_left (kb_sum_enlarged_ball_measure_le hD ρ) zero_le
      _ ≤ ENNReal.ofReal (C_tot * (ρ univ).toReal * L ^ (-(2.77 : ℝ))) := by
          have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
          nth_rw 1 [← ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hL'_pow : L' ^ (-(2.77 : ℝ)) = α ^ (2.77 : ℝ) * L ^ (-(2.77 : ℝ)) := by
            dsimp only [L']
            rw [Real.div_rpow hL.le hα_pos.le, Real.rpow_neg hα_pos.le, div_inv_eq_mul, mul_comm]
          rw [hL'_pow]
          have hbig : C_big ≤ C_tot := le_max_right _ _
          calc C₀ * (α ^ (2.77 : ℝ) * L ^ (-(2.77 : ℝ))) * (7 : ℝ) ^ 6 * (ρ univ).toReal
              = C_big * (ρ univ).toReal * L ^ (-(2.77 : ℝ)) := by dsimp only [C_big]; ring
            _ ≤ C_tot * (ρ univ).toReal * L ^ (-(2.77 : ℝ)) := by gcongr
  · push Not at hL_ge
    have htriv : ∫⁻ A in box 4 2 b,
        ρ {x : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (L * D ^ (s - 1) * h) <
            ρ {y : Z 4 2 | ‖y - x‖ ≤ D ∧ |inner ℝ (unitDir2 φ) (PA A (y - x))| ≤ h}} ∂volume ≤
        volume (box 4 2 b) * ρ univ := by
      calc _ ≤ ∫⁻ _A in box 4 2 b, ρ univ ∂volume :=
            lintegral_mono fun _ => measure_mono (Set.subset_univ _)
        _ = volume (box 4 2 b) * ρ univ := by rw [setLIntegral_const, mul_comm]
    refine htriv.trans ?_
    have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hVbox_ne]
    nth_rw 1 [← ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1_le : 1 ≤ (L / α) ^ (-(2.77 : ℝ)) := by
      rw [Real.rpow_neg (div_nonneg hL.le hα_pos.le)]
      refine (one_le_inv₀ (Real.rpow_pos_of_pos (div_pos hL hα_pos) _)).mpr ?_
      exact Real.rpow_le_one (div_nonneg hL.le hα_pos.le) ((div_le_one hα_pos).mpr hL_ge.le) (by norm_num)
    have hpow_eq : (L / α) ^ (-(2.77 : ℝ)) = α ^ (2.77 : ℝ) * L ^ (-(2.77 : ℝ)) := by
      rw [Real.div_rpow hL.le hα_pos.le, Real.rpow_neg hα_pos.le, div_inv_eq_mul, mul_comm]
    rw [hpow_eq] at h1_le
    have htriv_le : C_triv ≤ C_tot := le_max_left _ _
    calc V_box * (ρ univ).toReal
        ≤ (V_box + 1) * (ρ univ).toReal * (α ^ (2.77 : ℝ) * L ^ (-(2.77 : ℝ))) := by
          calc V_box * (ρ univ).toReal
              ≤ (V_box + 1) * (ρ univ).toReal * 1 := by nlinarith
            _ ≤ (V_box + 1) * (ρ univ).toReal * (α ^ (2.77 : ℝ) * L ^ (-(2.77 : ℝ))) :=
                mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = C_triv * (ρ univ).toReal * L ^ (-(2.77 : ℝ)) := by dsimp only [C_triv]; ring
      _ ≤ C_tot * (ρ univ).toReal * L ^ (-(2.77 : ℝ)) := by gcongr

/-! ### Section 4: 6D Sheared Gaussian Parseval bound on a parameter box & dyadic shell -/

private lemma kb_integrable_exp_neg_mul_norm_sq {n : ℕ} {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : E n => Real.exp (-α * ‖x‖ ^ 2)) volume := by
  have hpi : Integrable (fun f : Fin n → ℝ => ∏ i : Fin n, Real.exp (-α * f i ^ 2)) volume :=
    Integrable.fintype_prod (f := fun _ : Fin n => fun t : ℝ => Real.exp (-α * t ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hα)
  have hmp := PiLp.volume_preserving_ofLp (Fin n)
  have hcomp := (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding).mpr hpi
  refine hcomp.congr (ae_of_all _ fun x => ?_)
  dsimp only [Function.comp_def]
  rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma kb_integral_cexp_inner_mul_exp_neg_sq {n : ℕ} {α : ℝ} (hα : 0 < α) (v : E n) :
    ∫ η : E n, Complex.exp (((inner ℝ v η : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-α * ‖η‖ ^ 2) : ℝ) : ℂ) =
    (((Real.pi / α) ^ ((n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * α)) : ℝ) : ℂ) := by
  set t : ℝ := √(2 * α)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
  have hJ := J_eq_fourier (Measure.dirac v) (Measure.dirac (0 : E n)) ht
  have hcf_v : ∀ ξ : E n,
      charFun (Measure.dirac v) ξ = Complex.exp (((inner ℝ v ξ : ℝ) : ℂ) * Complex.I) := fun ξ => by
    rw [charFun_apply, integral_dirac]
  have hcf_0 : ∀ ξ : E n, charFun (Measure.dirac (0 : E n)) ξ = 1 := fun ξ => by
    rw [charFun_apply, integral_dirac]; simp
  have hLHS : J t (Measure.dirac v) (Measure.dirac (0 : E n)) =
      (2 * α) ^ (-(n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * α)) := by
    simp only [J, gE, integral_dirac, sub_zero]
    rw [ht2]
    have ht_pow : t ^ (-(n : ℝ)) = (2 * α) ^ (-(n : ℝ) / 2) := by
      simp only [t, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * α)]
      congr 1; ring
    rw [ht_pow, show 2 * (2 * α) = 4 * α by ring]
  have hRHS : ∫ ξ : E n, charFun (Measure.dirac v) ξ *
      (starRingEnd ℂ) (charFun (Measure.dirac (0 : E n)) ξ) *
      (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) =
      ∫ η : E n, Complex.exp (((inner ℝ v η : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-α * ‖η‖ ^ 2) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    beta_reduce
    rw [hcf_v ξ, hcf_0 ξ, map_one, mul_one, ht2]
    have hexp : -(2 * α * ‖ξ‖ ^ 2) / 2 = -α * ‖ξ‖ ^ 2 := by ring
    rw [hexp]
  rw [hLHS, hRHS] at hJ
  have hinv : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_div,
      add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  have hmul := congrArg (fun z : ℂ => (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * z) hJ
  rw [← mul_assoc, hinv, one_mul] at hmul
  rw [← hmul, ← Complex.ofReal_mul]
  congr 1
  have hfac : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * α) ^ (-(n : ℝ) / 2) =
      (Real.pi / α) ^ ((n : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  rw [← mul_assoc, hfac]

private lemma kb_integral_cexp_mul_exp_neg_sq_real {α : ℝ} (hα : 0 < α) (a : ℝ) :
    ∫ t : ℝ, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-α * t ^ 2) : ℝ) : ℂ) =
    (((Real.pi / α) ^ ((1 : ℝ) / 2) * Real.exp (-a ^ 2 / (4 * α)) : ℝ) : ℂ) := by
  let e1 : E 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp1 : MeasurePreserving e1 volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  let v : E 1 := WithLp.toLp 2 (fun _ : Fin 1 => a)
  have hnorm_v : ‖v‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, sq_abs]
  have h1 := kb_integral_cexp_inner_mul_exp_neg_sq (n := 1) hα v
  rw [Nat.cast_one, hnorm_v] at h1
  rw [← h1, ← hmp1.integral_comp' (g := fun t : ℝ =>
      Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) * ((Real.exp (-α * t ^ 2) : ℝ) : ℂ))]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have hinner : inner ℝ v η = a * e1 η := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, e1, dotProduct, mul_comm]
  have hnorm_η : ‖η‖ ^ 2 = (e1 η) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e1, Real.norm_eq_abs, sq_abs]
  dsimp only
  rw [hinner, hnorm_η]

private lemma kb_lintegral_comp_smul_E {n : ℕ} {c : ℝ} (hc : c ≠ 0) (f : E n → ℝ≥0∞) :
    ∫⁻ B : E n, f (c • B) = ENNReal.ofReal (|c| ^ (-(n : ℝ))) * ∫⁻ ζ : E n, f ζ := by
  let e : E n ≃ᵐ E n :=
    { toFun := fun B => c • B
      invFun := fun ζ => c⁻¹ • ζ
      left_inv := fun B => inv_smul_smul₀ hc B
      right_inv := fun ζ => smul_inv_smul₀ hc ζ
      measurable_toFun := (continuous_const.smul continuous_id).measurable
      measurable_invFun := (continuous_const.smul continuous_id).measurable }
  have hdim : Module.finrank ℝ (E n) = n := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, Fintype.card_fin]
  have hmap : Measure.map e (volume : Measure (E n)) =
      ENNReal.ofReal (|c| ^ (-(n : ℝ))) • (volume : Measure (E n)) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = (fun x : E n => c • x) ⁻¹' s := rfl
    rw [hpre, Measure.addHaar_preimage_smul _ hc, hdim]
    congr 2
    rw [abs_inv, abs_pow, Real.rpow_neg (abs_nonneg c), Real.rpow_natCast]
  calc ∫⁻ B : E n, f (c • B)
      = ∫⁻ ζ : E n, f ζ ∂(Measure.map e volume) := (lintegral_map_equiv f e).symm
    _ = ∫⁻ ζ : E n, f ζ ∂(ENNReal.ofReal (|c| ^ (-(n : ℝ))) • volume) := by rw [hmap]
    _ = ENNReal.ofReal (|c| ^ (-(n : ℝ))) * ∫⁻ ζ : E n, f ζ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- Orthogonal rotation `E 2 ≃ₗᵢ[ℝ] E 2` sending `η₂ ↦ (⟨η₂, unitDir2 φ₀⟩, ⟨η₂, unitDir2 (φ₀ + π/2)⟩)`. -/
private def kbRotFrameIsom (φ₀ : ℝ) : E 2 ≃ₗᵢ[ℝ] E 2 :=
  let Q := kbRot2L false (-φ₀)
  { toLinearMap := Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ)
    invFun := Matrix.toEuclideanLin ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    left_inv := fun v => by
      change Matrix.toEuclideanLin ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ) v) = v
      have h1 : ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          (Q : Matrix (Fin 2) (Fin 2) ℝ) = 1 := congrArg Subtype.val (inv_mul_cancel Q)
      ext i
      change ((((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).mulVec
        ((Q : Matrix (Fin 2) (Fin 2) ℝ).mulVec v.ofLp)) i = v i
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    right_inv := fun v => by
      change Matrix.toEuclideanLin (Q : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.toEuclideanLin ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) v) = v
      have h1 : (Q : Matrix (Fin 2) (Fin 2) ℝ) *
          ((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
        congrArg Subtype.val (mul_inv_cancel Q)
      ext i
      change (((Q : Matrix (Fin 2) (Fin 2) ℝ)).mulVec
        ((((Q⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).mulVec v.ofLp)) i = v i
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    norm_map' := fun v => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change (∑ j : Fin 2, (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 j * v j) ^ 2 +
          (∑ j : Fin 2, (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 j * v j) ^ 2 = v 0 ^ 2 + v 1 ^ 2
      simp [Q, kbRot2L, kbRot2LMat, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
      nlinarith [Real.sin_sq_add_cos_sq φ₀] }

private lemma kbRotFrameIsom_coords (φ₀ : ℝ) (η₂ : E 2) :
    (kbRotFrameIsom φ₀ η₂) 0 = inner ℝ η₂ (unitDir2 φ₀) ∧
    (kbRotFrameIsom φ₀ η₂) 1 = inner ℝ η₂ (unitDir2 (φ₀ + Real.pi / 2)) := by
  constructor
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ j : Fin 2, (kbRot2L false (-φ₀) : Matrix (Fin 2) (Fin 2) ℝ) 0 j * η₂ j = _
    simp [kbRot2L, kbRot2LMat, unitDir2, dotProduct, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ j : Fin 2, (kbRot2L false (-φ₀) : Matrix (Fin 2) (Fin 2) ℝ) 1 j * η₂ j = _
    simp [kbRot2L, kbRot2LMat, unitDir2, dotProduct, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma kbRotFrameIsom_symm_eq (φ₀ : ℝ) (u v : ℝ) :
    (kbRotFrameIsom φ₀).symm (WithLp.toLp 2 ![u, v]) =
      u • unitDir2 φ₀ + v • unitDir2 (φ₀ + Real.pi / 2) := by
  ext i; fin_cases i
  · change ∑ j : Fin 2, (((kbRot2L false (-φ₀))⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 j *
        (WithLp.toLp 2 ![u, v] : E 2) j = _
    have hinv : (((kbRot2L false (-φ₀))⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        (kbRot2LMat false (-φ₀))ᵀ := rfl
    rw [hinv]
    simp [kbRot2LMat, unitDir2, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  · change ∑ j : Fin 2, (((kbRot2L false (-φ₀))⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 j *
        (WithLp.toLp 2 ![u, v] : E 2) j = _
    have hinv : (((kbRot2L false (-φ₀))⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        (kbRot2LMat false (-φ₀))ᵀ := rfl
    rw [hinv]
    simp [kbRot2LMat, unitDir2, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring

/-- Exact 6D sheared Gaussian Parseval inequality on `E 4 × E 2`. -/
private lemma kb_sheared_gauss_parseval (μ : Measure (Z 4 2)) [IsFiniteMeasure μ]
    (φ₀ : ℝ) (w₀ : E 4) {α_q α_u α_v : ℝ} (hq : 0 < α_q) (hu : 0 < α_u) (hv : 0 < α_v) :
    ∫⁻ η₁ : E 4, ∫⁻ η₂ : E 2,
      ENNReal.ofReal (‖∫ z, Complex.exp (((inner ℝ η₁ z.1 + inner ℝ η₂ z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
        Real.exp (-α_q * ‖η₁ + (inner ℝ η₂ (unitDir2 φ₀)) • w₀‖ ^ 2 -
          α_u * (inner ℝ η₂ (unitDir2 φ₀)) ^ 2 -
          α_v * (inner ℝ η₂ (unitDir2 (φ₀ + Real.pi / 2))) ^ 2)) ∂volume ∂volume ≤
    ENNReal.ofReal ((Real.pi / α_q) ^ 2 * (Real.pi / α_u) ^ ((1 : ℝ) / 2) * (Real.pi / α_v) ^ ((1 : ℝ) / 2)) *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (
        -‖(y - x).1‖ ^ 2 / (4 * α_q) -
        (slabDot φ₀ w₀ (y - x)) ^ 2 / (4 * α_u) -
        (inner ℝ (unitDir2 (φ₀ + Real.pi / 2)) (y - x).2) ^ 2 / (4 * α_v))) ∂μ ∂μ := by
  let e0 : E 2 := unitDir2 φ₀
  let e1 : E 2 := unitDir2 (φ₀ + Real.pi / 2)
  let Φ (q : E 4) (u v : ℝ) : ℝ :=
    ‖∫ z, Complex.exp (((inner ℝ q z.1 + u * slabDot φ₀ w₀ z + v * inner ℝ e1 z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
      Real.exp (-α_q * ‖q‖ ^ 2) * Real.exp (-α_u * u ^ 2) * Real.exp (-α_v * v ^ 2)
  have hΦ_nn : ∀ q u v, 0 ≤ Φ q u v := fun _ _ _ => by dsimp only [Φ]; positivity
  -- Continuity of the characteristic integral in (q, u, v)
  have hchar_cont : Continuous (fun p : E 4 × (ℝ × ℝ) =>
      ∫ z, Complex.exp (((inner ℝ p.1 z.1 + p.2.1 * slabDot φ₀ w₀ z + p.2.2 * inner ℝ e1 z.2 : ℝ) : ℂ) * Complex.I) ∂μ) := by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro p
      have hc : Continuous (fun z : Z 4 2 =>
          Complex.exp (((inner ℝ p.1 z.1 + p.2.1 * slabDot φ₀ w₀ z + p.2.2 * inner ℝ e1 z.2 : ℝ) : ℂ) * Complex.I)) := by
        unfold slabDot
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (((continuous_const.inner continuous_fst).add
            (continuous_const.mul ((continuous_const.inner continuous_snd).sub
              (continuous_const.inner continuous_fst)))).add
            (continuous_const.mul (continuous_const.inner continuous_snd)))).mul continuous_const)
      exact hc.aestronglyMeasurable
    · intro p; filter_upwards with z; rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards with z
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (((continuous_fst.inner continuous_const).add
          ((continuous_fst.comp continuous_snd).mul continuous_const)).add
          ((continuous_snd.comp continuous_snd).mul continuous_const))).mul continuous_const)
  have hΦ_cont : Continuous (fun p : E 4 × (ℝ × ℝ) => Φ p.1 p.2.1 p.2.2) := by
    dsimp only [Φ]
    exact ((hchar_cont.norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.norm.pow 2)))).mul
      (Real.continuous_exp.comp (continuous_const.mul ((continuous_fst.comp continuous_snd).pow 2))) |>.mul
      (Real.continuous_exp.comp (continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2)))
  -- Step 1: Change variables `(η₁, η₂) ↦ (q, (u, v))` preserving Lebesgue measure
  let e2 : E 2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp2 : MeasurePreserving e2 volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hmp_rot : MeasurePreserving ((kbRotFrameIsom φ₀).toHomeomorph.toMeasurableEquiv.trans e2) volume volume :=
    hmp2.comp (kbRotFrameIsom φ₀).measurePreserving
  have hLHS_eq :
      ∫⁻ η₁ : E 4, ∫⁻ η₂ : E 2,
        ENNReal.ofReal (‖∫ z, Complex.exp (((inner ℝ η₁ z.1 + inner ℝ η₂ z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
          Real.exp (-α_q * ‖η₁ + (inner ℝ η₂ e0) • w₀‖ ^ 2 -
            α_u * (inner ℝ η₂ e0) ^ 2 - α_v * (inner ℝ η₂ e1) ^ 2)) ∂volume ∂volume =
      ∫⁻ q : E 4, ∫⁻ uv : ℝ × ℝ, ENNReal.ofReal (Φ q uv.1 uv.2) ∂volume ∂volume := by
    have hrot_inner : ∀ η₁ : E 4,
        ∫⁻ η₂ : E 2,
          ENNReal.ofReal (‖∫ z, Complex.exp (((inner ℝ η₁ z.1 + inner ℝ η₂ z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
            Real.exp (-α_q * ‖η₁ + (inner ℝ η₂ e0) • w₀‖ ^ 2 -
              α_u * (inner ℝ η₂ e0) ^ 2 - α_v * (inner ℝ η₂ e1) ^ 2)) ∂volume =
        ∫⁻ uv : ℝ × ℝ, ENNReal.ofReal (Φ (η₁ + uv.1 • w₀) uv.1 uv.2) ∂volume := fun η₁ => by
      let equiv2 := (kbRotFrameIsom φ₀).toHomeomorph.toMeasurableEquiv.trans e2
      have hmp : MeasurePreserving equiv2 volume volume := hmp_rot
      rw [← hmp.lintegral_comp_emb equiv2.measurableEmbedding]
      refine lintegral_congr fun η₂ => ?_
      have hcoords := kbRotFrameIsom_coords φ₀ η₂
      have heq_uv : equiv2 η₂ = (inner ℝ η₂ e0, inner ℝ η₂ e1) := by
        ext
        · change (kbRotFrameIsom φ₀ η₂) 0 = _; exact hcoords.1
        · change (kbRotFrameIsom φ₀ η₂) 1 = _; exact hcoords.2
      rw [heq_uv]
      have hη₂_decomp : η₂ = (inner ℝ η₂ e0) • e0 + (inner ℝ η₂ e1) • e1 := by
        have h1 : (kbRotFrameIsom φ₀).symm (kbRotFrameIsom φ₀ η₂) = η₂ := (kbRotFrameIsom φ₀).symm_apply_apply η₂
        have h2 : kbRotFrameIsom φ₀ η₂ = WithLp.toLp 2 ![inner ℝ η₂ e0, inner ℝ η₂ e1] := by
          ext i; fin_cases i <;> [exact hcoords.1; exact hcoords.2]
        rw [h2, kbRotFrameIsom_symm_eq] at h1; exact h1.symm
      dsimp only [Φ]
      congr 1
      have hexp_eq : Real.exp (-α_q * ‖η₁ + (inner ℝ η₂ e0) • w₀‖ ^ 2 -
          α_u * (inner ℝ η₂ e0) ^ 2 - α_v * (inner ℝ η₂ e1) ^ 2) =
          Real.exp (-α_q * ‖η₁ + (inner ℝ η₂ e0) • w₀‖ ^ 2) *
          Real.exp (-α_u * (inner ℝ η₂ e0) ^ 2) * Real.exp (-α_v * (inner ℝ η₂ e1) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have harg_eq : ∀ z : Z 4 2,
          inner ℝ η₁ z.1 + inner ℝ η₂ z.2 =
          inner ℝ (η₁ + (inner ℝ η₂ e0) • w₀) z.1 +
          (inner ℝ η₂ e0) * slabDot φ₀ w₀ z + (inner ℝ η₂ e1) * inner ℝ e1 z.2 := fun z => by
        nth_rw 1 [hη₂_decomp]
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_add_left, inner_smul_left]
        simp only [conj_trivial, slabDot, e0, e1]
        ring
      simp_rw [harg_eq, hexp_eq]; ring
    simp_rw [hrot_inner]
    have hm_shear : Measurable (fun p : E 4 × (ℝ × ℝ) => ENNReal.ofReal (Φ (p.1 + p.2.1 • w₀) p.2.1 p.2.2)) := by
      have hc : Continuous (fun p : E 4 × (ℝ × ℝ) => (p.1 + p.2.1 • w₀, p.2)) :=
        (continuous_fst.add ((continuous_fst.comp continuous_snd).smul continuous_const)).prodMk continuous_snd
      exact (ENNReal.continuous_ofReal.comp (hΦ_cont.comp hc)).measurable
    rw [lintegral_lintegral_swap hm_shear.aemeasurable]
    have hshift : ∀ uv : ℝ × ℝ, ∫⁻ η₁ : E 4, ENNReal.ofReal (Φ (η₁ + uv.1 • w₀) uv.1 uv.2) ∂volume =
        ∫⁻ q : E 4, ENNReal.ofReal (Φ q uv.1 uv.2) ∂volume := fun uv =>
      lintegral_add_right_eq_self (fun q : E 4 => ENNReal.ofReal (Φ q uv.1 uv.2)) (uv.1 • w₀)
    simp_rw [hshift]
    have hm_Φ : Measurable (Function.uncurry fun (q : E 4) (uv : ℝ × ℝ) => ENNReal.ofReal (Φ q uv.1 uv.2)) :=
      (ENNReal.continuous_ofReal.comp hΦ_cont).measurable
    exact (lintegral_lintegral_swap (f := fun (q : E 4) (uv : ℝ × ℝ) => ENNReal.ofReal (Φ q uv.1 uv.2)) hm_Φ.aemeasurable).symm
  rw [hLHS_eq]
  -- Step 2: Evaluate the 6D Gaussian integral via Fubini and exact 4D/1D/1D Fourier transforms
  have hΦ_int : Integrable (fun p : E 4 × (ℝ × ℝ) => Φ p.1 p.2.1 p.2.2) volume := by
    have hdom_q : Integrable (fun q : E 4 => Real.exp (-α_q * ‖q‖ ^ 2)) volume :=
      kb_integrable_exp_neg_mul_norm_sq hq
    have hdom_uv : Integrable (fun uv : ℝ × ℝ => Real.exp (-α_u * uv.1 ^ 2) * Real.exp (-α_v * uv.2 ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hu).mul_prod (integrable_exp_neg_mul_sq hv)
    have hdom : Integrable (fun p : E 4 × (ℝ × ℝ) =>
        ((μ univ).toReal ^ 2) * (Real.exp (-α_q * ‖p.1‖ ^ 2) *
          (Real.exp (-α_u * p.2.1 ^ 2) * Real.exp (-α_v * p.2.2 ^ 2)))) volume :=
      (hdom_q.mul_prod hdom_uv).const_mul _
    refine hdom.mono' hΦ_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hΦ_nn p.1 p.2.1 p.2.2)]
    dsimp only [Φ]
    have hbd : ‖∫ z, Complex.exp (((inner ℝ p.1 z.1 + p.2.1 * slabDot φ₀ w₀ z + p.2.2 * inner ℝ e1 z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ≤
        (μ univ).toReal := by
      calc _ ≤ ∫ z, ‖Complex.exp (((inner ℝ p.1 z.1 + p.2.1 * slabDot φ₀ w₀ z + p.2.2 * inner ℝ e1 z.2 : ℝ) : ℂ) * Complex.I)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ = (μ univ).toReal := by simp_rw [Complex.norm_exp_ofReal_mul_I]; simp [Measure.real]
    have hbd2 : ‖∫ z, Complex.exp (((inner ℝ p.1 z.1 + p.2.1 * slabDot φ₀ w₀ z + p.2.2 * inner ℝ e1 z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 ≤
        (μ univ).toReal ^ 2 := by nlinarith [norm_nonneg (∫ z, Complex.exp (((inner ℝ p.1 z.1 + p.2.1 * slabDot φ₀ w₀ z + p.2.2 * inner ℝ e1 z.2 : ℝ) : ℂ) * Complex.I) ∂μ)]
    have hmul_assoc : (μ univ).toReal ^ 2 * (Real.exp (-α_q * ‖p.1‖ ^ 2) *
        (Real.exp (-α_u * p.2.1 ^ 2) * Real.exp (-α_v * p.2.2 ^ 2))) =
        (μ univ).toReal ^ 2 * Real.exp (-α_q * ‖p.1‖ ^ 2) *
          Real.exp (-α_u * p.2.1 ^ 2) * Real.exp (-α_v * p.2.2 ^ 2) := by ring
    rw [hmul_assoc]; gcongr
  have hlint_eq_int :
      ∫⁻ q : E 4, ∫⁻ uv : ℝ × ℝ, ENNReal.ofReal (Φ q uv.1 uv.2) ∂volume ∂volume =
      ENNReal.ofReal (∫ p : E 4 × (ℝ × ℝ), Φ p.1 p.2.1 p.2.2 ∂volume) := by
    have hm_Φ : Measurable (fun p : E 4 × (ℝ × ℝ) => ENNReal.ofReal (Φ p.1 p.2.1 p.2.2)) :=
      (ENNReal.continuous_ofReal.comp hΦ_cont).measurable
    rw [← lintegral_prod (fun p : E 4 × (ℝ × ℝ) => ENNReal.ofReal (Φ p.1 p.2.1 p.2.2)) hm_Φ.aemeasurable,
      Measure.volume_eq_prod]
    exact (ofReal_integral_eq_lintegral_ofReal hΦ_int (ae_of_all _ fun p => hΦ_nn p.1 p.2.1 p.2.2)).symm
  rw [hlint_eq_int]
  -- Evaluate the Bochner integral of Φ via Fubini against μ × μ
  let phase (p : E 4 × (ℝ × ℝ)) (z : Z 4 2) : ℝ :=
    inner ℝ p.1 z.1 + p.2.1 * slabDot φ₀ w₀ z + p.2.2 * inner ℝ e1 z.2
  have hnorm_sq_eq : ∀ p : E 4 × (ℝ × ℝ),
      ((‖∫ z, Complex.exp (((phase p z : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 : ℝ) : ℂ) =
      ∫ xy : Z 4 2 × Z 4 2, Complex.exp (((phase p (xy.2 - xy.1) : ℝ) : ℂ) * Complex.I) ∂(μ.prod μ) := fun p => by
    have hint_z : Integrable (fun z : Z 4 2 => Complex.exp (((phase p z : ℝ) : ℂ) * Complex.I)) μ := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => by rw [Complex.norm_exp_ofReal_mul_I])
      unfold phase slabDot
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (((continuous_const.inner continuous_fst).add
          (continuous_const.mul ((continuous_const.inner continuous_snd).sub
            (continuous_const.inner continuous_fst)))).add
          (continuous_const.mul (continuous_const.inner continuous_snd)))).mul continuous_const)).aestronglyMeasurable
    have h1 : ((‖∫ z, Complex.exp (((phase p z : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (∫ x, Complex.exp (((phase p x : ℝ) : ℂ) * Complex.I) ∂μ) *
          (∫ y, Complex.exp (((phase p y : ℝ) : ℂ) * Complex.I) ∂μ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [h1, ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun xy => ?_)
    dsimp only
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [← Complex.exp_add]
    congr 1
    have hsub_phase : phase p (xy.2 - xy.1) = phase p xy.2 - phase p xy.1 := by
      unfold phase slabDot
      rw [Prod.fst_sub, Prod.snd_sub, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right]
      ring
    rw [hsub_phase]; push_cast; ring
  have hint_joint : Integrable (fun r : (E 4 × (ℝ × ℝ)) × (Z 4 2 × Z 4 2) =>
      Complex.exp (((phase r.1 (r.2.2 - r.2.1) : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-α_q * ‖r.1.1‖ ^ 2) * Real.exp (-α_u * r.1.2.1 ^ 2) * Real.exp (-α_v * r.1.2.2 ^ 2) : ℝ) : ℂ))
      ((volume : Measure (E 4 × (ℝ × ℝ))).prod (μ.prod μ)) := by
    have hdom_p : Integrable (fun p : E 4 × (ℝ × ℝ) =>
        Real.exp (-α_q * ‖p.1‖ ^ 2) * Real.exp (-α_u * p.2.1 ^ 2) * Real.exp (-α_v * p.2.2 ^ 2)) volume := by
      have h := (kb_integrable_exp_neg_mul_norm_sq (n := 4) hq).mul_prod
        ((integrable_exp_neg_mul_sq hu).mul_prod (integrable_exp_neg_mul_sq hv))
      exact h.congr (ae_of_all _ fun p => by dsimp only; ring)
    refine (hdom_p.comp_fst (ν := μ.prod μ)).mono' ?_ (ae_of_all _ fun r => ?_)
    · have hph_cont : Continuous (fun r : (E 4 × (ℝ × ℝ)) × (Z 4 2 × Z 4 2) =>
          phase r.1 (r.2.2 - r.2.1)) := by
        unfold phase slabDot
        have hsub : Continuous (fun r : (E 4 × (ℝ × ℝ)) × (Z 4 2 × Z 4 2) => r.2.2 - r.2.1) :=
          (continuous_snd.comp continuous_snd).sub (continuous_fst.comp continuous_snd)
        exact (((continuous_fst.comp continuous_fst).inner (continuous_fst.comp hsub)).add
          ((continuous_fst.comp (continuous_snd.comp continuous_fst)).mul
            ((continuous_const.inner (continuous_snd.comp hsub)).sub
              (continuous_const.inner (continuous_fst.comp hsub))))).add
          ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul
            (continuous_const.inner (continuous_snd.comp hsub)))
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hph_cont).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp
          (((Real.continuous_exp.comp (continuous_const.mul ((continuous_fst.comp continuous_fst).norm.pow 2))).mul
            (Real.continuous_exp.comp (continuous_const.mul ((continuous_fst.comp (continuous_snd.comp continuous_fst)).pow 2)))).mul
            (Real.continuous_exp.comp (continuous_const.mul ((continuous_snd.comp (continuous_snd.comp continuous_fst)).pow 2)))))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
  have hker_cont : Continuous (fun xy : Z 4 2 × Z 4 2 =>
      Real.exp (-‖(xy.2 - xy.1).1‖ ^ 2 / (4 * α_q) -
        (slabDot φ₀ w₀ (xy.2 - xy.1)) ^ 2 / (4 * α_u) -
        (inner ℝ e1 (xy.2 - xy.1).2) ^ 2 / (4 * α_v))) := by
    have hsub : Continuous (fun xy : Z 4 2 × Z 4 2 => xy.2 - xy.1) := continuous_snd.sub continuous_fst
    unfold slabDot
    exact Real.continuous_exp.comp (((((continuous_fst.comp hsub).norm.pow 2).neg.div_const _).sub
      ((((continuous_const.inner (continuous_snd.comp hsub)).sub
        (continuous_const.inner (continuous_fst.comp hsub))).pow 2).div_const _)).sub
      (((continuous_const.inner (continuous_snd.comp hsub)).pow 2).div_const _))
  have hker_int : Integrable (fun xy : Z 4 2 × Z 4 2 =>
      Real.exp (-‖(xy.2 - xy.1).1‖ ^ 2 / (4 * α_q) -
        (slabDot φ₀ w₀ (xy.2 - xy.1)) ^ 2 / (4 * α_u) -
        (inner ℝ e1 (xy.2 - xy.1).2) ^ 2 / (4 * α_v))) (μ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' hker_cont.aestronglyMeasurable (ae_of_all _ fun xy => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_div]
    have h1 : 0 ≤ ‖(xy.2 - xy.1).1‖ ^ 2 / (4 * α_q) := by positivity
    have h2 : 0 ≤ (slabDot φ₀ w₀ (xy.2 - xy.1)) ^ 2 / (4 * α_u) := by positivity
    have h3 : 0 ≤ (inner ℝ e1 (xy.2 - xy.1).2) ^ 2 / (4 * α_v) := by positivity
    linarith
  have hreal_eq : ∫ p : E 4 × (ℝ × ℝ), Φ p.1 p.2.1 p.2.2 ∂volume =
      (Real.pi / α_q) ^ 2 * (Real.pi / α_u) ^ ((1 : ℝ) / 2) * (Real.pi / α_v) ^ ((1 : ℝ) / 2) *
      ∫ xy : Z 4 2 × Z 4 2, Real.exp (
        -‖(xy.2 - xy.1).1‖ ^ 2 / (4 * α_q) -
        (slabDot φ₀ w₀ (xy.2 - xy.1)) ^ 2 / (4 * α_u) -
        (inner ℝ e1 (xy.2 - xy.1).2) ^ 2 / (4 * α_v)) ∂(μ.prod μ) := by
    have hc_eq : ((∫ p : E 4 × (ℝ × ℝ), Φ p.1 p.2.1 p.2.2 ∂volume : ℝ) : ℂ) =
        ∫ xy : Z 4 2 × Z 4 2,
          (((Real.pi / α_q) ^ 2 * (Real.pi / α_u) ^ ((1 : ℝ) / 2) * (Real.pi / α_v) ^ ((1 : ℝ) / 2) *
            Real.exp (-‖(xy.2 - xy.1).1‖ ^ 2 / (4 * α_q) -
              (slabDot φ₀ w₀ (xy.2 - xy.1)) ^ 2 / (4 * α_u) -
              (inner ℝ e1 (xy.2 - xy.1).2) ^ 2 / (4 * α_v)) : ℝ) : ℂ) ∂(μ.prod μ) := by
      have hlhs_c : ((∫ p : E 4 × (ℝ × ℝ), Φ p.1 p.2.1 p.2.2 ∂volume : ℝ) : ℂ) =
          ∫ p : E 4 × (ℝ × ℝ), ((Φ p.1 p.2.1 p.2.2 : ℝ) : ℂ) ∂volume :=
        (Complex.ofRealCLM.integral_comp_comm hΦ_int).symm
      rw [hlhs_c]
      have hrewrite : ∫ p : E 4 × (ℝ × ℝ), ((Φ p.1 p.2.1 p.2.2 : ℝ) : ℂ) ∂volume =
          ∫ p : E 4 × (ℝ × ℝ), ∫ xy : Z 4 2 × Z 4 2,
            Complex.exp (((phase p (xy.2 - xy.1) : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-α_q * ‖p.1‖ ^ 2) * Real.exp (-α_u * p.2.1 ^ 2) * Real.exp (-α_v * p.2.2 ^ 2) : ℝ) : ℂ)
            ∂(μ.prod μ) ∂volume := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only [Φ]
        rw [show ((‖∫ z, Complex.exp (((phase p z : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
            Real.exp (-α_q * ‖p.1‖ ^ 2) * Real.exp (-α_u * p.2.1 ^ 2) * Real.exp (-α_v * p.2.2 ^ 2) : ℝ) : ℂ) =
            ((‖∫ z, Complex.exp (((phase p z : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 : ℝ) : ℂ) *
            ((Real.exp (-α_q * ‖p.1‖ ^ 2) * Real.exp (-α_u * p.2.1 ^ 2) * Real.exp (-α_v * p.2.2 ^ 2) : ℝ) : ℂ) by
          push_cast; ring, hnorm_sq_eq p, ← integral_mul_const]
      rw [hrewrite, integral_integral_swap hint_joint]
      refine integral_congr_ae (ae_of_all _ fun xy => ?_)
      set d : Z 4 2 := xy.2 - xy.1
      let fq (q : E 4) : ℂ :=
        Complex.exp (((inner ℝ d.1 q : ℝ) : ℂ) * Complex.I) * ((Real.exp (-α_q * ‖q‖ ^ 2) : ℝ) : ℂ)
      let fu (u : ℝ) : ℂ :=
        Complex.exp (((slabDot φ₀ w₀ d * u : ℝ) : ℂ) * Complex.I) * ((Real.exp (-α_u * u ^ 2) : ℝ) : ℂ)
      let fv (v : ℝ) : ℂ :=
        Complex.exp (((inner ℝ e1 d.2 * v : ℝ) : ℂ) * Complex.I) * ((Real.exp (-α_v * v ^ 2) : ℝ) : ℂ)
      have hsplit_p : (fun p : E 4 × (ℝ × ℝ) =>
          Complex.exp (((phase p d : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-α_q * ‖p.1‖ ^ 2) * Real.exp (-α_u * p.2.1 ^ 2) * Real.exp (-α_v * p.2.2 ^ 2) : ℝ) : ℂ)) =
          fun p => fq p.1 * (fu p.2.1 * fv p.2.2) := by
        funext p
        unfold phase fq fu fv
        rw [real_inner_comm d.1 p.1, mul_comm p.2.1 (slabDot φ₀ w₀ d), mul_comm p.2.2 (inner ℝ e1 d.2)]
        have hexp_sum : Complex.exp (((inner ℝ d.1 p.1 + slabDot φ₀ w₀ d * p.2.1 + inner ℝ e1 d.2 * p.2.2 : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((inner ℝ d.1 p.1 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((slabDot φ₀ w₀ d * p.2.1 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((inner ℝ e1 d.2 * p.2.2 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp_sum]; push_cast; ring
      dsimp only
      rw [hsplit_p, Measure.volume_eq_prod,
        integral_prod_mul (f := fq) (g := fun uv : ℝ × ℝ => fu uv.1 * fv uv.2),
        Measure.volume_eq_prod, integral_prod_mul (f := fu) (g := fv)]
      dsimp only [fq, fu, fv]
      rw [kb_integral_cexp_inner_mul_exp_neg_sq hq d.1,
        kb_integral_cexp_mul_exp_neg_sq_real hu (slabDot φ₀ w₀ d),
        kb_integral_cexp_mul_exp_neg_sq_real hv (inner ℝ e1 d.2)]
      have h4div2 : ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) := by norm_num
      rw [h4div2, Real.rpow_natCast]
      push_cast
      have hexp_c : Complex.exp (-((‖d.1‖ : ℂ) ^ 2) / (4 * (α_q : ℂ))) *
          Complex.exp (-((slabDot φ₀ w₀ d : ℂ) ^ 2) / (4 * (α_u : ℂ))) *
          Complex.exp (-((inner ℝ e1 d.2 : ℂ) ^ 2) / (4 * (α_v : ℂ))) =
          Complex.exp (-((‖d.1‖ : ℂ) ^ 2) / (4 * (α_q : ℂ)) -
            (slabDot φ₀ w₀ d : ℂ) ^ 2 / (4 * (α_u : ℂ)) -
            (inner ℝ e1 d.2 : ℂ) ^ 2 / (4 * (α_v : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc ((Real.pi : ℂ) / (α_q : ℂ)) ^ 2 * Complex.exp (-((‖d.1‖ : ℂ) ^ 2) / (4 * (α_q : ℂ))) *
            ((((Real.pi / α_u) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-((slabDot φ₀ w₀ d : ℂ) ^ 2) / (4 * (α_u : ℂ))) *
             ((((Real.pi / α_v) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-((inner ℝ e1 d.2 : ℂ) ^ 2) / (4 * (α_v : ℂ)))))
          = ((Real.pi : ℂ) / (α_q : ℂ)) ^ 2 * (((Real.pi / α_u) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
              (((Real.pi / α_v) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (-((‖d.1‖ : ℂ) ^ 2) / (4 * (α_q : ℂ))) *
             Complex.exp (-((slabDot φ₀ w₀ d : ℂ) ^ 2) / (4 * (α_u : ℂ))) *
             Complex.exp (-((inner ℝ e1 d.2 : ℂ) ^ 2) / (4 * (α_v : ℂ)))) := by ring
        _ = _ := by rw [hexp_c]
    have hc_rhs : ∫ xy : Z 4 2 × Z 4 2,
          (((Real.pi / α_q) ^ 2 * (Real.pi / α_u) ^ ((1 : ℝ) / 2) * (Real.pi / α_v) ^ ((1 : ℝ) / 2) *
            Real.exp (-‖(xy.2 - xy.1).1‖ ^ 2 / (4 * α_q) -
              (slabDot φ₀ w₀ (xy.2 - xy.1)) ^ 2 / (4 * α_u) -
              (inner ℝ e1 (xy.2 - xy.1).2) ^ 2 / (4 * α_v)) : ℝ) : ℂ) ∂(μ.prod μ) =
        ((∫ xy : Z 4 2 × Z 4 2,
            (Real.pi / α_q) ^ 2 * (Real.pi / α_u) ^ ((1 : ℝ) / 2) * (Real.pi / α_v) ^ ((1 : ℝ) / 2) *
            Real.exp (-‖(xy.2 - xy.1).1‖ ^ 2 / (4 * α_q) -
              (slabDot φ₀ w₀ (xy.2 - xy.1)) ^ 2 / (4 * α_u) -
              (inner ℝ e1 (xy.2 - xy.1).2) ^ 2 / (4 * α_v)) ∂(μ.prod μ) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm
        (hker_int.const_mul ((Real.pi / α_q) ^ 2 * (Real.pi / α_u) ^ ((1 : ℝ) / 2) * (Real.pi / α_v) ^ ((1 : ℝ) / 2)))
    rw [hc_rhs, integral_const_mul] at hc_eq
    exact Complex.ofReal_injective hc_eq
  rw [hreal_eq, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hker_meas : Measurable (fun xy : Z 4 2 × Z 4 2 =>
      ENNReal.ofReal (Real.exp (-‖(xy.2 - xy.1).1‖ ^ 2 / (4 * α_q) -
        (slabDot φ₀ w₀ (xy.2 - xy.1)) ^ 2 / (4 * α_u) -
        (inner ℝ e1 (xy.2 - xy.1).2) ^ 2 / (4 * α_v)))) :=
    (ENNReal.continuous_ofReal.comp hker_cont).measurable
  rw [ofReal_integral_eq_lintegral_ofReal hker_int (ae_of_all _ fun _ => (Real.exp_pos _).le),
    lintegral_prod (fun xy : Z 4 2 × Z 4 2 => ENNReal.ofReal (Real.exp (-‖(xy.2 - xy.1).1‖ ^ 2 / (4 * α_q) -
        (slabDot φ₀ w₀ (xy.2 - xy.1)) ^ 2 / (4 * α_u) -
        (inner ℝ e1 (xy.2 - xy.1).2) ^ 2 / (4 * α_v)))) hker_meas.aemeasurable]

/-- Single parameter-box & dyadic frequency shell bound via polar coordinates + 6D sheared Gaussian. -/
private lemma kb_box_shell_gauss_bound {b C_diam : ℝ} (hb : 0 < b) (hCdiam : 1 ≤ C_diam) :
    ∃ C_gauss c_dec : ℝ, 0 < C_gauss ∧ 0 < c_dec ∧
      ∀ (ρ μ : Measure (Z 4 2)) [IsFiniteMeasure ρ] [IsFiniteMeasure μ],
        μ ≤ ρ →
        ∀ (b_band U : ℝ), 0 < b_band → b_band ≤ 2 → 0 < U →
        ∀ (ΩQ : Set (Matrix.orthogonalGroup (Fin 2) ℝ)) (ΩW : Set (Mat 4 1))
          (φ₀ : ℝ) (w₀ : E 4),
          MeasurableSet ΩQ → MeasurableSet ΩW →
          ‖w₀‖ ≤ 4 * b →
          (∀ Q ∈ ΩQ, ‖kbRow1 Q - unitDir2 φ₀‖ ≤ C_diam * b_band) →
          (∀ w ∈ ΩW, ‖kbWRow w - w₀‖ ≤ C_diam * b_band) →
          ∫⁻ Q in ΩQ, ∫⁻ w in ΩW, ∫⁻ ξ in Set.Icc U (2 * U),
            ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume ∂volume ∂haarO 2 ≤
          ENNReal.ofReal (C_gauss * b_band ^ 5 * U) *
            ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-c_dec *
              ((b_band * U) ^ 2 * ‖y - x‖ ^ 2 + U ^ 2 * (slabDot φ₀ w₀ (y - x)) ^ 2))) ∂μ ∂ρ := by
  set C_q : ℝ := 2 * C_diam * (1 + 4 * b)
  have hCq_pos : 0 < C_q := by positivity
  set C_gauss : ℝ := (2 * Real.pi)⁻¹ * Real.exp 3 * (4 * Real.pi ^ 3 * C_q ^ 4 * C_diam)
  set c_dec : ℝ := min (1 / 9) (min (C_q ^ 2 / (8 * (1 + 32 * b ^ 2))) (C_diam ^ 2 / 4))
  have hcdec_pos : 0 < c_dec := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨C_gauss, c_dec, by positivity, hcdec_pos, ?_⟩
  intro ρ μ _ _ hμρ b_band U hbb hbb2 hU ΩQ ΩW φ₀ w₀ hΩQ hΩW hw₀ hdiamQ hdiamW
  let e0 : E 2 := unitDir2 φ₀
  let e1 : E 2 := unitDir2 (φ₀ + Real.pi / 2)
  set α_q : ℝ := (C_q ^ 2 * (b_band * U) ^ 2)⁻¹
  set α_u : ℝ := (4 * U ^ 2)⁻¹
  set α_v : ℝ := (4 * C_diam ^ 2 * (b_band * U) ^ 2)⁻¹
  have hαq : 0 < α_q := by positivity
  have hαu : 0 < α_u := by positivity
  have hαv : 0 < α_v := by positivity
  -- Rewrite charFun of `μ.map (kbSlabProj Q w)` in terms of `inner (kbRow1 Q)` and `inner (kbWRow w)`
  have hcf_eq : ∀ (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) (ξ : ℝ),
      charFun (μ.map (kbSlabProj Q w)) ξ =
      ∫ z, Complex.exp (((inner ℝ ((-ξ) • kbWRow w) z.1 + inner ℝ (ξ • kbRow1 Q) z.2 : ℝ) : ℂ) * Complex.I) ∂μ := fun Q w ξ => by
    have hmeas_sp : Measurable (kbSlabProj Q w) := (continuous_kbSlabProj_z Q w).measurable
    have hc : Continuous (fun x : ℝ => Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
    rw [charFun_apply, integral_map hmeas_sp.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [RCLike.inner_apply, kbSlabProj_eq_inner, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    congr 1; push_cast; ring
  let G_full (η₁ : E 4) (η₂ : E 2) : ℝ≥0∞ :=
    ENNReal.ofReal (‖∫ z, Complex.exp (((inner ℝ η₁ z.1 + inner ℝ η₂ z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
      Real.exp (-α_q * ‖η₁ + (inner ℝ η₂ e0) • w₀‖ ^ 2 -
        α_u * (inner ℝ η₂ e0) ^ 2 - α_v * (inner ℝ η₂ e1) ^ 2))
  -- Pointwise Gaussian domination on `[U, 2U] × ΩQ × ΩW`
  have hpt_dom : ∀ {φ : ℝ} {v : E 4} {ξ : ℝ},
      ‖unitDir2 φ - e0‖ ≤ C_diam * b_band → ‖v - w₀‖ ≤ C_diam * b_band → ξ ∈ Set.Icc U (2 * U) →
      ENNReal.ofReal (‖∫ z, Complex.exp (((inner ℝ ((-ξ) • v) z.1 + inner ℝ (ξ • unitDir2 φ) z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp 3) * G_full ((-ξ) • v) (ξ • unitDir2 φ) := fun {φ v ξ} hφ hv hξ => by
    dsimp only [G_full]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hu_bd : α_u * (inner ℝ (ξ • unitDir2 φ) e0) ^ 2 ≤ 1 := by
      have h1 : |inner ℝ (ξ • unitDir2 φ) e0| ≤ 2 * U := by
        rw [inner_smul_left, conj_trivial, abs_mul, abs_of_pos (lt_of_lt_of_le hU hξ.1)]
        calc ξ * |inner ℝ (unitDir2 φ) e0|
            ≤ (2 * U) * (‖unitDir2 φ‖ * ‖e0‖) :=
              mul_le_mul hξ.2 (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
          _ = 2 * U := by rw [norm_unitDir2_kb, norm_unitDir2_kb]; ring
      have h2 : (inner ℝ (ξ • unitDir2 φ) e0) ^ 2 ≤ 4 * U ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ (ξ • unitDir2 φ) e0)]
      dsimp only [α_u]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
    have hv_bd : α_v * (inner ℝ (ξ • unitDir2 φ) e1) ^ 2 ≤ 1 := by
      have he01 : inner ℝ e0 e1 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [e0, e1, unitDir2, dotProduct, Fin.sum_univ_two, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        ring
      have h1 : |inner ℝ (ξ • unitDir2 φ) e1| ≤ 2 * C_diam * b_band * U := by
        rw [inner_smul_left, conj_trivial, abs_mul, abs_of_pos (lt_of_lt_of_le hU hξ.1)]
        have hsub : inner ℝ (unitDir2 φ) e1 = inner ℝ (unitDir2 φ - e0) e1 := by
          rw [inner_sub_left, he01, sub_zero]
        rw [hsub]
        calc ξ * |inner ℝ (unitDir2 φ - e0) e1|
            ≤ (2 * U) * (‖unitDir2 φ - e0‖ * ‖e1‖) :=
              mul_le_mul hξ.2 (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
          _ ≤ (2 * U) * (C_diam * b_band * 1) := by rw [norm_unitDir2_kb]; gcongr
          _ = 2 * C_diam * b_band * U := by ring
      have h2 : (inner ℝ (ξ • unitDir2 φ) e1) ^ 2 ≤ 4 * C_diam ^ 2 * (b_band * U) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ (ξ • unitDir2 φ) e1)]
      dsimp only [α_v]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
    have hq_bd : α_q * ‖(-ξ) • v + (inner ℝ (ξ • unitDir2 φ) e0) • w₀‖ ^ 2 ≤ 1 := by
      have he00 : inner ℝ e0 e0 = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_unitDir2_kb, one_pow]
      have hq_decomp : (-ξ) • v + (inner ℝ (ξ • unitDir2 φ) e0) • w₀ =
          (-ξ) • (v - w₀) + (ξ * inner ℝ (unitDir2 φ - e0) e0) • w₀ := by
        rw [inner_smul_left, conj_trivial, inner_sub_left, he00, smul_sub, mul_sub, mul_one,
          sub_smul, neg_smul, neg_smul]
        abel
      have hq_norm : ‖(-ξ) • v + (inner ℝ (ξ • unitDir2 φ) e0) • w₀‖ ≤ C_q * (b_band * U) := by
        rw [hq_decomp]
        have hξ_pos : 0 < ξ := lt_of_lt_of_le hU hξ.1
        calc ‖(-ξ) • (v - w₀) + (ξ * inner ℝ (unitDir2 φ - e0) e0) • w₀‖
            ≤ ‖(-ξ) • (v - w₀)‖ + ‖(ξ * inner ℝ (unitDir2 φ - e0) e0) • w₀‖ := norm_add_le _ _
          _ = ξ * ‖v - w₀‖ + ξ * |inner ℝ (unitDir2 φ - e0) e0| * ‖w₀‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hξ_pos,
                Real.norm_eq_abs, abs_mul, abs_of_pos hξ_pos]
          _ ≤ (2 * U) * (C_diam * b_band) + (2 * U) * (‖unitDir2 φ - e0‖ * ‖e0‖) * (4 * b) := by
              gcongr
              · exact hξ.2
              · exact hξ.2
              · exact abs_real_inner_le_norm _ _
          _ ≤ (2 * U) * (C_diam * b_band) + (2 * U) * (C_diam * b_band * 1) * (4 * b) := by
              rw [norm_unitDir2_kb]; gcongr
          _ = C_q * (b_band * U) := by dsimp only [C_q]; ring
      have h2 : ‖(-ξ) • v + (inner ℝ (ξ • unitDir2 φ) e0) • w₀‖ ^ 2 ≤ C_q ^ 2 * (b_band * U) ^ 2 := by
        nlinarith [norm_nonneg ((-ξ) • v + (inner ℝ (ξ • unitDir2 φ) e0) • w₀)]
      dsimp only [α_q]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
    have hexp_ge : 1 ≤ Real.exp 3 * Real.exp (-α_q * ‖(-ξ) • v + (inner ℝ (ξ • unitDir2 φ) e0) • w₀‖ ^ 2 -
        α_u * (inner ℝ (ξ • unitDir2 φ) e0) ^ 2 - α_v * (inner ℝ (ξ • unitDir2 φ) e1) ^ 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
    calc ‖∫ z, Complex.exp (((inner ℝ ((-ξ) • v) z.1 + inner ℝ (ξ • unitDir2 φ) z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2
        = ‖∫ z, Complex.exp (((inner ℝ ((-ξ) • v) z.1 + inner ℝ (ξ • unitDir2 φ) z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 * 1 :=
          (mul_one _).symm
      _ ≤ ‖∫ z, Complex.exp (((inner ℝ ((-ξ) • v) z.1 + inner ℝ (ξ • unitDir2 φ) z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
          (Real.exp 3 * Real.exp (-α_q * ‖(-ξ) • v + (inner ℝ (ξ • unitDir2 φ) e0) • w₀‖ ^ 2 -
            α_u * (inner ℝ (ξ • unitDir2 φ) e0) ^ 2 - α_v * (inner ℝ (ξ • unitDir2 φ) e1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _)
      _ = _ := by ring
  -- Measurability of `G_full`
  have hG_cont : Continuous (fun p : E 4 × E 2 =>
      ‖∫ z, Complex.exp (((inner ℝ p.1 z.1 + inner ℝ p.2 z.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2 *
        Real.exp (-α_q * ‖p.1 + (inner ℝ p.2 e0) • w₀‖ ^ 2 -
          α_u * (inner ℝ p.2 e0) ^ 2 - α_v * (inner ℝ p.2 e1) ^ 2)) := by
    have hch : Continuous (fun p : E 4 × E 2 =>
        ∫ z, Complex.exp (((inner ℝ p.1 z.1 + inner ℝ p.2 z.2 : ℝ) : ℂ) * Complex.I) ∂μ) := by
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · intro p
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd))).mul
            continuous_const)).aestronglyMeasurable
      · intro p; filter_upwards with z; rw [Complex.norm_exp_ofReal_mul_I]
      · filter_upwards with z
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_fst.inner continuous_const).add (continuous_snd.inner continuous_const))).mul continuous_const)
    have hc_u : Continuous (fun p : E 4 × E 2 => inner ℝ p.2 e0) :=
      continuous_snd.inner continuous_const
    have hc_v : Continuous (fun p : E 4 × E 2 => inner ℝ p.2 e1) :=
      continuous_snd.inner continuous_const
    have hc_q : Continuous (fun p : E 4 × E 2 => p.1 + (inner ℝ p.2 e0) • w₀) :=
      continuous_fst.add (hc_u.smul continuous_const)
    have hc_exp : Continuous (fun p : E 4 × E 2 =>
        Real.exp (-α_q * ‖p.1 + (inner ℝ p.2 e0) • w₀‖ ^ 2 -
          α_u * (inner ℝ p.2 e0) ^ 2 - α_v * (inner ℝ p.2 e1) ^ 2)) :=
      Real.continuous_exp.comp
        (((continuous_const.mul (hc_q.norm.pow 2)).sub (continuous_const.mul (hc_u.pow 2))).sub
          (continuous_const.mul (hc_v.pow 2)))
    exact (hch.norm.pow 2).mul hc_exp
  have hG_meas : Measurable (fun p : E 4 × E 2 => G_full p.1 p.2) :=
    (ENNReal.continuous_ofReal.comp hG_cont).measurable
  -- Step 1: Rewrite `∫⁻ Q in ΩQ` via `kb_lintegral_haarO_two`, bound by `G_full`
  have hstep_haar :
      ∫⁻ Q in ΩQ, ∫⁻ w in ΩW, ∫⁻ ξ in Set.Icc U (2 * U),
        ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume ∂volume ∂haarO 2 ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp 3) *
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi), ∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U),
          G_full ((-ξ) • v) (ξ • unitDir2 φ) ∂volume ∂volume ∂volume := by
    let F_Q (Q : Matrix.orthogonalGroup (Fin 2) ℝ) : ℝ≥0∞ :=
      ΩQ.indicator (fun Q => ∫⁻ w in ΩW, ∫⁻ ξ in Set.Icc U (2 * U),
        ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume ∂volume) Q
    have hFQ_le : ∀ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
        F_Q Q ≤ ENNReal.ofReal (Real.exp 3) *
          ∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • v) (ξ • kbRow1 Q) ∂volume ∂volume := fun Q => by
      by_cases hQ : Q ∈ ΩQ
      · rw [show F_Q Q = _ from Set.indicator_of_mem hQ _]
        have hdom_w : ∀ w ∈ ΩW, ∫⁻ ξ in Set.Icc U (2 * U),
            ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume ≤
            ENNReal.ofReal (Real.exp 3) *
              ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • kbWRow w) (ξ • kbRow1 Q) ∂volume := fun w hw => by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun ξ hξ => ?_)
          rw [hcf_eq Q w ξ]
          obtain ⟨φ, _, hφ_eq⟩ := kbRow1_eq_unitDir2 Q
          rw [hφ_eq]
          exact hpt_dom (by rw [← hφ_eq]; exact hdiamQ Q hQ) (hdiamW w hw) hξ
        calc ∫⁻ w in ΩW, ∫⁻ ξ in Set.Icc U (2 * U),
                ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume ∂volume
            ≤ ∫⁻ w in ΩW, ENNReal.ofReal (Real.exp 3) *
                ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • kbWRow w) (ξ • kbRow1 Q) ∂volume ∂volume :=
              setLIntegral_mono_ae' hΩW (ae_of_all _ hdom_w)
          _ ≤ ∫⁻ w : Mat 4 1, ENNReal.ofReal (Real.exp 3) *
                ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • kbWRow w) (ξ • kbRow1 Q) ∂volume ∂volume :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (Real.exp 3) *
                ∫⁻ w : Mat 4 1, ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • kbWRow w) (ξ • kbRow1 Q) ∂volume ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (Real.exp 3) *
                ∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • v) (ξ • kbRow1 Q) ∂volume ∂volume := by
              congr 1
              exact measurePreserving_kbWRow.lintegral_comp_emb kbWRowEquiv.measurableEmbedding
                (fun v => ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • v) (ξ • kbRow1 Q) ∂volume)
      · rw [show F_Q Q = 0 from Set.indicator_of_notMem hQ _]; exact zero_le
    have hRHS_meas : Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
        ∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • v) (ξ • kbRow1 Q) ∂volume ∂volume) := by
      have hm1 : Measurable (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × E 4) × ℝ =>
          G_full ((-p.2) • p.1.2) (p.2 • kbRow1 p.1.1)) :=
        kb_meas_comp_prodMk hG_meas
          (continuous_snd.neg.smul (continuous_snd.comp continuous_fst)).measurable
          (continuous_snd.smul (continuous_kbRow1.comp (continuous_fst.comp continuous_fst))).measurable
      exact hm1.lintegral_prod_right'.lintegral_prod_right'
    calc ∫⁻ Q in ΩQ, ∫⁻ w in ΩW, ∫⁻ ξ in Set.Icc U (2 * U),
            ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume ∂volume ∂haarO 2
        = ∫⁻ Q, F_Q Q ∂haarO 2 := (lintegral_indicator hΩQ _).symm
      _ ≤ ∫⁻ Q, ENNReal.ofReal (Real.exp 3) *
            ∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • v) (ξ • kbRow1 Q) ∂volume ∂volume ∂haarO 2 :=
          lintegral_mono hFQ_le
      _ = ENNReal.ofReal (Real.exp 3) *
            ∫⁻ Q, ∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • v) (ξ • kbRow1 Q) ∂volume ∂volume ∂haarO 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp 3) *
            ∫⁻ φ in Set.Ico 0 (2 * Real.pi), ∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U),
              G_full ((-ξ) • v) (ξ • unitDir2 φ) ∂volume ∂volume ∂volume := by
          rw [kb_lintegral_haarO_two _ hRHS_meas]
          simp_rw [kbRow1_kbRot2]
          have hconst_pi : ENNReal.ofReal (Real.exp 3) * ENNReal.ofReal (4 * Real.pi)⁻¹ * 2 =
              ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp 3) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp; ring
          rw [← two_mul, ← mul_assoc, ← mul_assoc, hconst_pi]
  -- Step 2: Change variables `(v, ξ, φ) ↦ (η₁, η₂)` via scaling in `E 4` and polar coordinates in `E 2`
  have hstep_polar :
      ∫⁻ φ in Set.Ico 0 (2 * Real.pi), ∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U),
        G_full ((-ξ) • v) (ξ • unitDir2 φ) ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (U ^ (-(5 : ℝ))) *
        ∫⁻ η₁ : E 4, ∫⁻ η₂ : E 2, G_full η₁ η₂ ∂volume ∂volume := by
    have hper : ∀ φ : ℝ,
        (∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • v) (ξ • unitDir2 (φ + 2 * Real.pi)) ∂volume ∂volume) =
        (∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • v) (ξ • unitDir2 φ) ∂volume ∂volume) := fun φ => by
      have hu : unitDir2 (φ + 2 * Real.pi) = unitDir2 φ := by
        ext i; fin_cases i <;> simp [unitDir2, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [hu]
    rw [kb_lintegral_Ico_eq_Ioo_neg_pi _ hper]
    have hswap_v : ∀ φ : ℝ,
        ∫⁻ v : E 4, ∫⁻ ξ in Set.Icc U (2 * U), G_full ((-ξ) • v) (ξ • unitDir2 φ) ∂volume ∂volume =
        ∫⁻ ξ in Set.Icc U (2 * U), ENNReal.ofReal (ξ ^ (-(4 : ℝ))) *
          ∫⁻ η₁ : E 4, G_full η₁ (ξ • unitDir2 φ) ∂volume ∂volume := fun φ => by
      have hm_vξ : Measurable (fun p : E 4 × ℝ => G_full ((-p.2) • p.1) (p.2 • unitDir2 φ)) :=
        kb_meas_comp_prodMk hG_meas
          (continuous_snd.neg.smul continuous_fst).measurable
          (continuous_snd.smul continuous_const).measurable
      rw [lintegral_lintegral_swap hm_vξ.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Icc fun ξ hξ => ?_
      have hξ_pos : 0 < ξ := lt_of_lt_of_le hU hξ.1
      rw [kb_lintegral_comp_smul_E (c := -ξ) (neg_ne_zero.mpr hξ_pos.ne') (fun η₁ => G_full η₁ (ξ • unitDir2 φ)),
        abs_neg, abs_of_pos hξ_pos, Nat.cast_ofNat]
    simp_rw [hswap_v]
    have hξ_le : ∀ φ : ℝ,
        ∫⁻ ξ in Set.Icc U (2 * U), ENNReal.ofReal (ξ ^ (-(4 : ℝ))) *
          ∫⁻ η₁ : E 4, G_full η₁ (ξ • unitDir2 φ) ∂volume ∂volume ≤
        ENNReal.ofReal (U ^ (-(5 : ℝ))) *
          ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal ξ *
            ∫⁻ η₁ : E 4, G_full η₁ (ξ • unitDir2 φ) ∂volume ∂volume := fun φ => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ ξ in Set.Icc U (2 * U), ENNReal.ofReal (ξ ^ (-(4 : ℝ))) *
              ∫⁻ η₁ : E 4, G_full η₁ (ξ • unitDir2 φ) ∂volume ∂volume
          ≤ ∫⁻ ξ in Set.Icc U (2 * U), ENNReal.ofReal (U ^ (-(5 : ℝ))) * (ENNReal.ofReal ξ *
              ∫⁻ η₁ : E 4, G_full η₁ (ξ • unitDir2 φ) ∂volume) ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun ξ hξ => ?_)
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
            have hξ_pos : 0 < ξ := lt_of_lt_of_le hU hξ.1
            have h1 : ξ ^ (-(4 : ℝ)) ≤ U ^ (-(4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hU hξ.1 (by norm_num)
            have h2 : U ^ (-(4 : ℝ)) = U ^ (-(5 : ℝ)) * U := by
              rw [← Real.rpow_add_one hU.ne']; norm_num
            nlinarith [hξ.1, Real.rpow_pos_of_pos hU (-(5 : ℝ))]
        _ ≤ ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal (U ^ (-(5 : ℝ))) * (ENNReal.ofReal ξ *
              ∫⁻ η₁ : E 4, G_full η₁ (ξ • unitDir2 φ) ∂volume) ∂volume :=
            lintegral_mono_set fun ξ hξ => lt_of_lt_of_le hU hξ.1
    calc ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
            ∫⁻ ξ in Set.Icc U (2 * U), ENNReal.ofReal (ξ ^ (-(4 : ℝ))) *
              ∫⁻ η₁ : E 4, G_full η₁ (ξ • unitDir2 φ) ∂volume ∂volume ∂volume
        ≤ ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (U ^ (-(5 : ℝ))) *
            ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal ξ *
              ∫⁻ η₁ : E 4, G_full η₁ (ξ • unitDir2 φ) ∂volume ∂volume ∂volume :=
          lintegral_mono hξ_le
      _ = ENNReal.ofReal (U ^ (-(5 : ℝ))) *
            ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal ξ *
              ∫⁻ η₁ : E 4, G_full η₁ (ξ • unitDir2 φ) ∂volume ∂volume ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (U ^ (-(5 : ℝ))) *
            ∫⁻ η₁ : E 4, ∫⁻ η₂ : E 2, G_full η₁ η₂ ∂volume ∂volume := by
          congr 1
          let e2 : E 2 ≃ᵐ ℝ × ℝ :=
            (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
          have hmp2 : MeasurePreserving e2 volume volume :=
            (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
          let H2 (η₂ : E 2) : ℝ≥0∞ := ∫⁻ η₁ : E 4, G_full η₁ η₂ ∂volume
          have hH2_meas : Measurable H2 := hG_meas.lintegral_prod_left'
          have hpolar : ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
              ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal ξ * H2 (ξ • unitDir2 φ) ∂volume ∂volume =
              ∫⁻ η₂ : E 2, H2 η₂ ∂volume := by
            rw [← hmp2.symm.lintegral_comp_emb e2.symm.measurableEmbedding,
              ← lintegral_comp_polarCoord_symm (fun p => H2 (e2.symm p))]
            have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
            have hp_meas : Measurable (fun p : ℝ × ℝ => e2.symm (polarCoord.symm p)) := by
              have : (fun p : ℝ × ℝ => e2.symm (polarCoord.symm p)) =
                  fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by
                ext p i; fin_cases i <;> simp [e2, polarCoord]
              rw [this]
              exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
                fin_cases i
                · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
                · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).measurable
            have hm_pol : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • H2 (e2.symm (polarCoord.symm p))) :=
              (ENNReal.measurable_ofReal.comp measurable_fst).mul (hH2_meas.comp hp_meas)
            rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
              lintegral_prod_symm _ hm_pol.aemeasurable]
            refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
            refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
            have heq_vec : e2.symm (polarCoord.symm (r, φ)) = r • unitDir2 φ := by
              ext i; fin_cases i <;> simp [e2, polarCoord, unitDir2]
            rw [heq_vec, smul_eq_mul]
          rw [hpolar]
          exact lintegral_lintegral_swap (hG_meas.comp measurable_swap).aemeasurable
  -- Step 3: Apply 6D sheared Gaussian Parseval and bound the spatial exponent
  have hparseval := kb_sheared_gauss_parseval μ φ₀ w₀ hαq hαu hαv
  have hexp_dom : ∀ x y : Z 4 2,
      Real.exp (-‖(y - x).1‖ ^ 2 / (4 * α_q) -
        (slabDot φ₀ w₀ (y - x)) ^ 2 / (4 * α_u) -
        (inner ℝ e1 (y - x).2) ^ 2 / (4 * α_v)) ≤
      Real.exp (-c_dec * ((b_band * U) ^ 2 * ‖y - x‖ ^ 2 + U ^ 2 * (slabDot φ₀ w₀ (y - x)) ^ 2)) := fun x y => by
    apply Real.exp_le_exp.mpr
    set d : Z 4 2 := y - x
    have h1 : ‖d.1‖ ^ 2 / (4 * α_q) = (C_q ^ 2 / 4) * (b_band * U) ^ 2 * ‖d.1‖ ^ 2 := by
      dsimp only [α_q]; field_simp
    have h2 : (slabDot φ₀ w₀ d) ^ 2 / (4 * α_u) = U ^ 2 * (slabDot φ₀ w₀ d) ^ 2 := by
      dsimp only [α_u]; field_simp
    have h3 : (inner ℝ e1 d.2) ^ 2 / (4 * α_v) = C_diam ^ 2 * (b_band * U) ^ 2 * (inner ℝ e1 d.2) ^ 2 := by
      dsimp only [α_v]; field_simp
    rw [neg_div, h1, h2, h3]
    -- Show `‖d.2‖^2 = ⟨e0, d.2⟩^2 + ⟨e1, d.2⟩^2` and `⟨e0, d.2⟩ = slabDot φ₀ w₀ d + ⟨w₀, d.1⟩`
    have hd2_sq : ‖d.2‖ ^ 2 = (inner ℝ d.2 e0) ^ 2 + (inner ℝ d.2 e1) ^ 2 := by
      have hnorm := (kbRotFrameIsom φ₀).norm_map d.2
      have hcoords := kbRotFrameIsom_coords φ₀ d.2
      rw [← hnorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hcoords.1, hcoords.2]
      simp [Real.norm_eq_abs, sq_abs]
      rfl
    have he0_eq : inner ℝ d.2 e0 = slabDot φ₀ w₀ d + inner ℝ w₀ d.1 := by
      rw [real_inner_comm e0 d.2]; dsimp only [e0]; unfold slabDot; ring
    have he0_sq : (inner ℝ d.2 e0) ^ 2 ≤ 2 * (slabDot φ₀ w₀ d) ^ 2 + 2 * (4 * b) ^ 2 * ‖d.1‖ ^ 2 := by
      rw [he0_eq]
      have hin : (inner ℝ w₀ d.1) ^ 2 ≤ (4 * b) ^ 2 * ‖d.1‖ ^ 2 := by
        have h1' : |inner ℝ w₀ d.1| ≤ 4 * b * ‖d.1‖ :=
          (abs_real_inner_le_norm w₀ d.1).trans (mul_le_mul_of_nonneg_right hw₀ (norm_nonneg _))
        rw [← sq_abs (inner ℝ w₀ d.1)]; nlinarith [abs_nonneg (inner ℝ w₀ d.1)]
      nlinarith [sq_nonneg (slabDot φ₀ w₀ d - inner ℝ w₀ d.1)]
    have hbb_sq : b_band ^ 2 ≤ 4 := by nlinarith
    have hd2_bd : (b_band * U) ^ 2 * ‖d.2‖ ^ 2 ≤
        8 * U ^ 2 * (slabDot φ₀ w₀ d) ^ 2 + 32 * b ^ 2 * (b_band * U) ^ 2 * ‖d.1‖ ^ 2 +
        (b_band * U) ^ 2 * (inner ℝ e1 d.2) ^ 2 := by
      rw [hd2_sq, real_inner_comm d.2 e1]
      have hmul : (b_band * U) ^ 2 * (inner ℝ d.2 e0) ^ 2 ≤
          8 * U ^ 2 * (slabDot φ₀ w₀ d) ^ 2 + 32 * b ^ 2 * (b_band * U) ^ 2 * ‖d.1‖ ^ 2 := by
        have h1' := mul_le_mul_of_nonneg_left he0_sq (sq_nonneg (b_band * U))
        have h2' : (b_band * U) ^ 2 * (2 * (slabDot φ₀ w₀ d) ^ 2) ≤ 8 * U ^ 2 * (slabDot φ₀ w₀ d) ^ 2 := by
          have : b_band ^ 2 * (2 * U ^ 2 * (slabDot φ₀ w₀ d) ^ 2) ≤ 4 * (2 * U ^ 2 * (slabDot φ₀ w₀ d) ^ 2) :=
            mul_le_mul_of_nonneg_right hbb_sq (by positivity)
          linarith
        linarith
      linarith
    have hd_sq : ‖d‖ ^ 2 ≤ ‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases le_total ‖d.1‖ ‖d.2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖d.1‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖d.2‖]
    have hc1 : c_dec ≤ 1 / 9 := min_le_left _ _
    have hc2 : c_dec ≤ C_q ^ 2 / (8 * (1 + 32 * b ^ 2)) := (min_le_right _ _).trans (min_le_left _ _)
    have hc3 : c_dec ≤ C_diam ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hcoeff1 : c_dec * (1 + 32 * b ^ 2) ≤ C_q ^ 2 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ 1 + 32 * b ^ 2 by positivity)
      have hne : (1 + 32 * b ^ 2 : ℝ) ≠ 0 := by positivity
      have hsimp : C_q ^ 2 / (8 * (1 + 32 * b ^ 2)) * (1 + 32 * b ^ 2) = C_q ^ 2 / 8 := by field_simp [hne]
      have hsq_nn : 0 ≤ C_q ^ 2 := sq_nonneg C_q
      linarith only [hmul, hsimp, hsq_nn]
    have hcoeff2 : c_dec * 9 ≤ 1 := by linarith only [hc1]
    have hcoeff3 : c_dec ≤ C_diam ^ 2 := by
      have hsq_nn : 0 ≤ C_diam ^ 2 := sq_nonneg C_diam
      linarith only [hc3, hsq_nn]
    have hpos_sum : c_dec * ((b_band * U) ^ 2 * ‖d‖ ^ 2 + U ^ 2 * (slabDot φ₀ w₀ d) ^ 2) ≤
        (C_q ^ 2 / 4) * (b_band * U) ^ 2 * ‖d.1‖ ^ 2 + U ^ 2 * (slabDot φ₀ w₀ d) ^ 2 +
        C_diam ^ 2 * (b_band * U) ^ 2 * (inner ℝ e1 d.2) ^ 2 := by
      have hstep1 : (b_band * U) ^ 2 * ‖d‖ ^ 2 ≤
          (1 + 32 * b ^ 2) * (b_band * U) ^ 2 * ‖d.1‖ ^ 2 +
          8 * U ^ 2 * (slabDot φ₀ w₀ d) ^ 2 +
          (b_band * U) ^ 2 * (inner ℝ e1 d.2) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hd_sq (sq_nonneg (b_band * U))
        linarith only [hmul, hd2_bd]
      have hstep2 := mul_le_mul_of_nonneg_left
        (add_le_add hstep1 (le_refl (U ^ 2 * (slabDot φ₀ w₀ d) ^ 2))) hcdec_pos.le
      have hterm1 : c_dec * (1 + 32 * b ^ 2) * ((b_band * U) ^ 2 * ‖d.1‖ ^ 2) ≤
          (C_q ^ 2 / 4) * ((b_band * U) ^ 2 * ‖d.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff1 (by positivity)
      have hterm2 : (c_dec * 9) * (U ^ 2 * (slabDot φ₀ w₀ d) ^ 2) ≤
          1 * (U ^ 2 * (slabDot φ₀ w₀ d) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff2 (by positivity)
      have hterm3 : c_dec * ((b_band * U) ^ 2 * (inner ℝ e1 d.2) ^ 2) ≤
          C_diam ^ 2 * ((b_band * U) ^ 2 * (inner ℝ e1 d.2) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff3 (by positivity)
      linarith only [hstep2, hterm1, hterm2, hterm3]
    linarith only [hpos_sum]
  have hconst_eq :
      (2 * Real.pi)⁻¹ * Real.exp 3 * U ^ (-(5 : ℝ)) *
        ((Real.pi / α_q) ^ 2 * (Real.pi / α_u) ^ ((1 : ℝ) / 2) * (Real.pi / α_v) ^ ((1 : ℝ) / 2)) =
      C_gauss * b_band ^ 5 * U := by
    have hq_inv : Real.pi / α_q = Real.pi * C_q ^ 2 * (b_band * U) ^ 2 := by
      dsimp only [α_q]; field_simp
    have hu_inv : (Real.pi / α_u) ^ ((1 : ℝ) / 2) = 2 * Real.pi ^ ((1 : ℝ) / 2) * U := by
      dsimp only [α_u]
      rw [div_inv_eq_mul, show Real.pi * (4 * U ^ 2) = Real.pi * (2 * U) ^ 2 by ring,
        Real.mul_rpow Real.pi_pos.le (sq_nonneg _), ← Real.sqrt_eq_rpow ((2 * U) ^ 2),
        Real.sqrt_sq (by positivity)]
      ring
    have hv_inv : (Real.pi / α_v) ^ ((1 : ℝ) / 2) = 2 * Real.pi ^ ((1 : ℝ) / 2) * C_diam * (b_band * U) := by
      dsimp only [α_v]
      rw [div_inv_eq_mul, show Real.pi * (4 * C_diam ^ 2 * (b_band * U) ^ 2) =
          Real.pi * (2 * C_diam * (b_band * U)) ^ 2 by ring,
        Real.mul_rpow Real.pi_pos.le (sq_nonneg _), ← Real.sqrt_eq_rpow ((2 * C_diam * (b_band * U)) ^ 2),
        Real.sqrt_sq (by positivity)]
      ring
    have hpi_half : Real.pi ^ ((1 : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2) = Real.pi := by
      rw [← Real.rpow_add Real.pi_pos]; norm_num
    have hU_pow : U ^ (-(5 : ℝ)) * U ^ 6 = U := by
      rw [← Real.rpow_natCast U 6, ← Real.rpow_add hU]; norm_num
    rw [hq_inv, hu_inv, hv_inv]
    dsimp only [C_gauss]
    calc (2 * Real.pi)⁻¹ * Real.exp 3 * U ^ (-(5 : ℝ)) *
          ((Real.pi * C_q ^ 2 * (b_band * U) ^ 2) ^ 2 *
            (2 * Real.pi ^ ((1 : ℝ) / 2) * U) *
            (2 * Real.pi ^ ((1 : ℝ) / 2) * C_diam * (b_band * U)))
        = (2 * Real.pi)⁻¹ * Real.exp 3 * (4 * Real.pi ^ 2 * (Real.pi ^ ((1 : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2)) *
            C_q ^ 4 * C_diam) * b_band ^ 5 * (U ^ (-(5 : ℝ)) * U ^ 6) := by ring
      _ = (2 * Real.pi)⁻¹ * Real.exp 3 * (4 * Real.pi ^ 3 * C_q ^ 4 * C_diam) * b_band ^ 5 * U := by
            rw [hpi_half, hU_pow]; ring
  calc ∫⁻ Q in ΩQ, ∫⁻ w in ΩW, ∫⁻ ξ in Set.Icc U (2 * U),
          ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume ∂volume ∂haarO 2
      ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp 3) *
          (ENNReal.ofReal (U ^ (-(5 : ℝ))) *
            ∫⁻ η₁ : E 4, ∫⁻ η₂ : E 2, G_full η₁ η₂ ∂volume ∂volume) :=
        hstep_haar.trans (mul_le_mul_of_nonneg_left hstep_polar zero_le)
    _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp 3) *
          (ENNReal.ofReal (U ^ (-(5 : ℝ))) *
            (ENNReal.ofReal ((Real.pi / α_q) ^ 2 * (Real.pi / α_u) ^ ((1 : ℝ) / 2) * (Real.pi / α_v) ^ ((1 : ℝ) / 2)) *
              ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖(y - x).1‖ ^ 2 / (4 * α_q) -
                (slabDot φ₀ w₀ (y - x)) ^ 2 / (4 * α_u) -
                (inner ℝ e1 (y - x).2) ^ 2 / (4 * α_v))) ∂μ ∂μ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hparseval zero_le) zero_le
    _ = ENNReal.ofReal (C_gauss * b_band ^ 5 * U) *
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖(y - x).1‖ ^ 2 / (4 * α_q) -
            (slabDot φ₀ w₀ (y - x)) ^ 2 / (4 * α_u) -
            (inner ℝ e1 (y - x).2) ^ 2 / (4 * α_v))) ∂μ ∂μ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), hconst_eq]
    _ ≤ ENNReal.ofReal (C_gauss * b_band ^ 5 * U) *
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-c_dec *
            ((b_band * U) ^ 2 * ‖y - x‖ ^ 2 + U ^ 2 * (slabDot φ₀ w₀ (y - x)) ^ 2))) ∂μ ∂ρ := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine (lintegral_mono' hμρ le_rfl).trans' ?_
        -- Wait: `∫⁻ x, ∫⁻ y, f x y ∂μ ∂ρ` has outer `∂ρ` and inner `∂μ`! Let's check the order!
        -- In the goal: `∫⁻ x, ∫⁻ y, ... ∂μ ∂ρ` means outer is `x` with `∂ρ` and inner is `y` with `∂μ`!
        -- Wait: `lintegral_mono'` is on the outer measure `x`! Since `exp` is SYMMETRIC in `x` and `y` (`‖y-x‖ = ‖x-y‖`, `(slabDot φ₀ w₀ (y-x))^2 = (slabDot φ₀ w₀ (x-y))^2`), `x` with `∂μ` and `y` with `∂ρ` equals `x` with `∂ρ` and `y` with `∂μ`!
        -- Even cleaner: write `∂ρ ∂μ` (so outer is `x` with `∂μ` and inner is `y` with `∂ρ`)!
        refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hexp_dom x y)

/-! ### Section 5: Layer-cake double-tail integration and high-frequency squared sum bound -/

/-- Layer-cake identity for a finite-valued measurable `ℝ≥0∞` function. -/
private lemma kb_layer_cake {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ x, f x ≠ ⊤) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} ∂volume := by
  have hS : MeasurableSet {p : X × ℝ | ENNReal.ofReal p.2 < f p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
  have hinner_x : ∀ x : X,
      ∫⁻ t in Set.Ioi (0 : ℝ), ({p : X × ℝ | ENNReal.ofReal p.2 < f p.1}).indicator (1 : X × ℝ → ℝ≥0∞) (x, t) ∂volume =
      f x := fun x => by
    have hset : {t : ℝ | ENNReal.ofReal t < f x} ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (f x).toReal := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨hlt, ht⟩
        refine ⟨ht, ?_⟩
        rwa [← ENNReal.ofReal_toReal (hfin x), ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le] at hlt
      · rintro ⟨ht, hlt⟩
        refine ⟨?_, ht⟩
        rwa [← ENNReal.ofReal_toReal (hfin x), ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    have heq : (fun t : ℝ => ({p : X × ℝ | ENNReal.ofReal p.2 < f p.1}).indicator (1 : X × ℝ → ℝ≥0∞) (x, t)) =
        ({t : ℝ | ENNReal.ofReal t < f x}).indicator 1 := by
      funext t; by_cases h : ENNReal.ofReal t < f x
      · rw [Set.indicator_of_mem (show (x, t) ∈ _ from h), Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (show (x, t) ∉ _ from h), Set.indicator_of_notMem h]
    rw [heq, lintegral_indicator_one (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      Measure.restrict_apply (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal (hfin x)]
  have hinner_t : ∀ t : ℝ,
      ∫⁻ x, ({p : X × ℝ | ENNReal.ofReal p.2 < f p.1}).indicator (1 : X × ℝ → ℝ≥0∞) (x, t) ∂μ =
      μ {x | ENNReal.ofReal t < f x} := fun t => by
    have heq : (fun x : X => ({p : X × ℝ | ENNReal.ofReal p.2 < f p.1}).indicator (1 : X × ℝ → ℝ≥0∞) (x, t)) =
        ({x : X | ENNReal.ofReal t < f x}).indicator 1 := by
      funext x; by_cases h : ENNReal.ofReal t < f x
      · rw [Set.indicator_of_mem (show (x, t) ∈ _ from h), Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (show (x, t) ∉ _ from h), Set.indicator_of_notMem h]
    rw [heq, lintegral_indicator_one (measurableSet_lt measurable_const hf)]
  calc ∫⁻ x, f x ∂μ
      = ∫⁻ x, ∫⁻ t in Set.Ioi (0 : ℝ),
          ({p : X × ℝ | ENNReal.ofReal p.2 < f p.1}).indicator (1 : X × ℝ → ℝ≥0∞) (x, t) ∂volume ∂μ :=
        lintegral_congr fun x => (hinner_x x).symm
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x,
          ({p : X × ℝ | ENNReal.ofReal p.2 < f p.1}).indicator (1 : X × ℝ → ℝ≥0∞) (x, t) ∂μ ∂volume :=
        lintegral_lintegral_swap (measurable_one.indicator hS).aemeasurable
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioi fun t _ => hinner_t t

private lemma kb_measurable_slabCount (ρ : Measure (Z 4 2)) [SFinite ρ] (D h : ℝ) :
    Measurable (fun r : (ℝ × E 4) × Z 4 2 =>
      ρ {y : Z 4 2 | ‖y - r.2‖ ≤ D ∧ |slabDot r.1.1 r.1.2 (y - r.2)| ≤ h}) := by
  have hsd_cont : Continuous (fun q : ((ℝ × E 4) × Z 4 2) × Z 4 2 =>
      |slabDot q.1.1.1 q.1.1.2 (q.2 - q.1.2)|) := by
    unfold slabDot
    have h1 : Continuous (fun q : ((ℝ × E 4) × Z 4 2) × Z 4 2 => unitDir2 q.1.1.1) := by
      unfold unitDir2
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact Real.continuous_cos.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
      · exact Real.continuous_sin.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have hsub : Continuous (fun q : ((ℝ × E 4) × Z 4 2) × Z 4 2 => q.2 - q.1.2) :=
      continuous_snd.sub (continuous_snd.comp continuous_fst)
    exact ((h1.inner (continuous_snd.comp hsub)).sub
      ((continuous_snd.comp (continuous_fst.comp continuous_fst)).inner
        (continuous_fst.comp hsub))).abs
  have hS : MeasurableSet {q : ((ℝ × E 4) × Z 4 2) × Z 4 2 |
      ‖q.2 - q.1.2‖ ≤ D ∧ |slabDot q.1.1.1 q.1.1.2 (q.2 - q.1.2)| ≤ h} :=
    (measurableSet_le (continuous_snd.sub (continuous_snd.comp continuous_fst)).norm.measurable measurable_const).inter
      (measurableSet_le hsd_cont.measurable measurable_const)
  exact kb_measurable_slice_measure ρ hS

/-- Double-tail layer-cake bound: integrates the `D_k`-slab mass over the `l`-selected set `E_all(φ, w)`
against `dρ(x) dw dφ` by integrating `min(x^3.98, L_0^(-3.98))` over `L_0 ∈ (0, ∞)`. -/
private lemma kb_double_tail_layer_cake {R b K s c_lo C_rad C_sl C_en : ℝ}
    (hb : 0 < b) (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hcl : 0 < c_lo) (hCrad : 1 ≤ C_rad) (hCsl : 1 ≤ C_sl) (hCen : 1 ≤ C_en)
    (hSlab : KBHasRescaledSlab398 (8 * b + 1) K s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K →
        ∀ (t b_band τ D_k : ℝ), 0 < t → 0 < b_band → 0 < τ → b_band / τ ≤ 1 → 0 < D_k →
          let l := t / b_band
          let x := b_band / τ
          let h_k := C_en * b_band * D_k
          ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
            ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1),
              ∫⁻ x' in {x' : Z 4 2 | ENNReal.ofReal (c_lo * τ * l ^ s) <
                  ρ {y : Z 4 2 | ‖y - x'‖ ≤ C_rad * l ∧ |slabDot φ w (y - x')| ≤ C_sl * t}},
                ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k ∧ |slabDot φ w (y - x')| ≤ h_k} ∂ρ ∂volume ∂volume ≤
          ENNReal.ofReal (C * (ρ univ).toReal * D_k ^ s * x ^ (3.98 : ℝ) * τ) := by
  obtain ⟨C_loc, hCloc_pos, hloc⟩ := kb_localized_slab_tail (R := R) (B := 8 * b + 1) (by positivity) hs_lo hs_hi hSlab
  set c_1 : ℝ := c_lo / (C_rad ^ (s - 1) * C_sl)
  have hc1_pos : 0 < c_1 := by positivity
  set C_lc : ℝ := C_en * C_loc * (c_1 ^ (-(3.98 : ℝ)) + (2.98 : ℝ)⁻¹)
  refine ⟨C_lc, by positivity, ?_⟩
  intro ρ _ hsupp hfrost t b_band τ D_k ht hbb hτ hx1 hDk l x h_k
  have hl : 0 < l := div_pos ht hbb
  have hx_pos : 0 < x := div_pos hbb hτ
  have hhk : 0 < h_k := by positivity
  set N_k : ℝ := D_k ^ (s - 1) * h_k
  have hNk_pos : 0 < N_k := by positivity
  have hNk_eq : N_k = C_en * b_band * D_k ^ s := by
    dsimp only [N_k, h_k]
    have hD_pow : D_k ^ (s - 1) * D_k = D_k ^ s := by
      rw [← Real.rpow_add_one hDk.ne']; congr 1; ring
    calc D_k ^ (s - 1) * (C_en * b_band * D_k) = C_en * b_band * (D_k ^ (s - 1) * D_k) := by ring
      _ = C_en * b_band * D_k ^ s := by rw [hD_pow]
  -- Define normalized mass function `M` and selected set `E_all`
  let slabCount (D h : ℝ) (φ : ℝ) (w : E 4) (x' : Z 4 2) : ℝ≥0∞ :=
    ρ {y : Z 4 2 | ‖y - x'‖ ≤ D ∧ |slabDot φ w (y - x')| ≤ h}
  have hm_slabCount : ∀ (D h : ℝ), Measurable (fun r : (ℝ × E 4) × Z 4 2 => slabCount D h r.1.1 r.1.2 r.2) :=
    fun D h => kb_measurable_slabCount ρ D h
  let E_all (φ : ℝ) (w : E 4) : Set (Z 4 2) :=
    {x' : Z 4 2 | ENNReal.ofReal (c_lo * τ * l ^ s) < slabCount (C_rad * l) (C_sl * t) φ w x'}
  have hE_meas_joint : MeasurableSet {r : (ℝ × E 4) × Z 4 2 | r.2 ∈ E_all r.1.1 r.1.2} :=
    measurableSet_lt measurable_const (hm_slabCount (C_rad * l) (C_sl * t))
  -- Apply layer-cake to `f(φ, w, x') = (E_all φ w).indicator (fun x' => N_k⁻¹ * slabCount D_k h_k φ w x') x'`
  let f (φ : ℝ) (w : E 4) (x' : Z 4 2) : ℝ≥0∞ :=
    (E_all φ w).indicator (fun x' => ENNReal.ofReal N_k⁻¹ * slabCount D_k h_k φ w x') x'
  have hf_meas : Measurable (fun r : (ℝ × E 4) × Z 4 2 => f r.1.1 r.1.2 r.2) := by
    have heq : (fun r : (ℝ × E 4) × Z 4 2 => f r.1.1 r.1.2 r.2) =
        ({r : (ℝ × E 4) × Z 4 2 | r.2 ∈ E_all r.1.1 r.1.2}).indicator
          (fun r => ENNReal.ofReal N_k⁻¹ * slabCount D_k h_k r.1.1 r.1.2 r.2) := by
      funext r; by_cases h : r.2 ∈ E_all r.1.1 r.1.2
      · rw [show f r.1.1 r.1.2 r.2 = _ from Set.indicator_of_mem h _, Set.indicator_of_mem (show r ∈ _ from h)]
      · rw [show f r.1.1 r.1.2 r.2 = 0 from Set.indicator_of_notMem h _, Set.indicator_of_notMem (show r ∉ _ from h)]
    rw [heq]; exact (measurable_const.mul (hm_slabCount D_k h_k)).indicator hE_meas_joint
  have hfactor : ∀ (φ : ℝ) (w : E 4),
      ∫⁻ x' in E_all φ w, slabCount D_k h_k φ w x' ∂ρ =
      ENNReal.ofReal N_k * ∫⁻ x', f φ w x' ∂ρ := fun φ w => by
    have hE_m : MeasurableSet (E_all φ w) := kb_measurableSet_slice hE_meas_joint (φ, w)
    rw [← lintegral_indicator hE_m, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x' => ?_
    by_cases hx' : x' ∈ E_all φ w
    · rw [Set.indicator_of_mem hx', show f φ w x' = _ from Set.indicator_of_mem hx' _,
        ← mul_assoc, ← ENNReal.ofReal_mul hNk_pos.le, mul_inv_cancel₀ hNk_pos.ne', ENNReal.ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem hx', show f φ w x' = 0 from Set.indicator_of_notMem hx' _, mul_zero]
  change ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
      ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1),
        ∫⁻ x' in E_all φ w, slabCount D_k h_k φ w x' ∂ρ ∂volume ∂volume ≤ _
  simp_rw [hfactor, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Rewrite inner `∫⁻ x', f φ w x' ∂ρ` using layer-cake and swap `∫⁻ L_0 in Ioi 0` outside `∫⁻ φ ∫⁻ w`
  have hlc_inner : ∀ (φ : ℝ) (w : E 4),
      ∫⁻ x', f φ w x' ∂ρ =
      ∫⁻ L₀ in Set.Ioi (0 : ℝ), ρ {x' | ENNReal.ofReal L₀ < f φ w x'} ∂volume := fun φ w => by
    have hE_m : MeasurableSet (E_all φ w) := kb_measurableSet_slice hE_meas_joint (φ, w)
    have hfw : Measurable (f φ w) := by
      have hm_sc : Measurable (fun x' : Z 4 2 => slabCount D_k h_k φ w x') := by
        have hsub : Continuous (fun p : Z 4 2 × Z 4 2 => p.2 - p.1) := continuous_snd.sub continuous_fst
        have hsd : Continuous (fun p : Z 4 2 × Z 4 2 => |slabDot φ w (p.2 - p.1)|) := by
          unfold slabDot
          exact ((continuous_const.inner (continuous_snd.comp hsub)).sub
            (continuous_const.inner (continuous_fst.comp hsub))).abs
        have hS : MeasurableSet {p : Z 4 2 × Z 4 2 | ‖p.2 - p.1‖ ≤ D_k ∧ |slabDot φ w (p.2 - p.1)| ≤ h_k} :=
          (measurableSet_le hsub.norm.measurable measurable_const).inter
            (measurableSet_le hsd.measurable measurable_const)
        exact kb_measurable_slice_measure ρ hS
      have hm_mul : Measurable (fun x' : Z 4 2 => ENNReal.ofReal N_k⁻¹ * slabCount D_k h_k φ w x') :=
        hm_sc.const_mul (ENNReal.ofReal N_k⁻¹)
      exact hm_mul.indicator hE_m
    exact kb_layer_cake ρ hfw fun x' => by
      dsimp only [f]
      by_cases hx' : x' ∈ E_all φ w
      · rw [Set.indicator_of_mem hx']
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ _)
      · rw [Set.indicator_of_notMem hx']; exact ENNReal.zero_ne_top
  simp_rw [hlc_inner]
  have hm_tail : Measurable (fun q : (ℝ × E 4) × ℝ => ρ {x' | ENNReal.ofReal q.2 < f q.1.1 q.1.2 x'}) := by
    have hS : MeasurableSet {u : ((ℝ × E 4) × ℝ) × Z 4 2 |
        ENNReal.ofReal u.1.2 < f u.1.1.1 u.1.1.2 u.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_fst))
        (kb_meas_comp_prodMk hf_meas (measurable_fst.comp measurable_fst) measurable_snd)
    exact kb_measurable_slice_measure ρ hS
  -- Swap `∫⁻ L₀` outside `∫⁻ w` and `∫⁻ φ`
  have hswap1 : ∀ φ : ℝ,
      ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1),
        ∫⁻ L₀ in Set.Ioi (0 : ℝ), ρ {x' | ENNReal.ofReal L₀ < f φ w x'} ∂volume ∂volume =
      ∫⁻ L₀ in Set.Ioi (0 : ℝ),
        ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1),
          ρ {x' | ENNReal.ofReal L₀ < f φ w x'} ∂volume ∂volume := fun φ =>
    lintegral_lintegral_swap
      (kb_meas_comp_prodMk hm_tail ((measurable_const (a := φ)).prodMk measurable_fst) measurable_snd).aemeasurable
  simp_rw [hswap1]
  have hm_wint : Measurable (fun p : ℝ × ℝ =>
      ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1), ρ {x' | ENNReal.ofReal p.2 < f p.1 w x'} ∂volume) :=
    (kb_meas_comp_prodMk hm_tail
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      (measurable_snd.comp measurable_fst)).lintegral_prod_right'
  rw [lintegral_lintegral_swap hm_wint.aemeasurable]
  -- Bound the `(φ, w)` integral for each `L₀ > 0` by BOTH `C_loc * m * (c_1 * x⁻¹)^(-3.98)` AND `C_loc * m * L₀^(-3.98)`
  have hbd_E : ∀ L₀ : ℝ, 0 < L₀ →
      ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1),
          ρ {x' | ENNReal.ofReal L₀ < f φ w x'} ∂volume ∂volume ≤
      ENNReal.ofReal (C_loc * (ρ univ).toReal * (c_1 * x⁻¹) ^ (-(3.98 : ℝ))) := fun L₀ hL₀ => by
    have hsub : ∀ φ w, {x' | ENNReal.ofReal L₀ < f φ w x'} ⊆ E_all φ w := fun φ w x' hx' => by
      simp only [Set.mem_setOf_eq] at hx'
      by_contra hnot
      rw [show f φ w x' = 0 from Set.indicator_of_notMem hnot _] at hx'
      exact not_lt_bot hx'
    have hthresh : (c_1 * x⁻¹) * (C_rad * l) ^ (s - 1) * (C_sl * t) = c_lo * τ * l ^ s := by
      dsimp only [c_1, x, l]
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ C_rad) (div_nonneg ht.le hbb.le)]
      have h1 : (t / b_band) ^ (s - 1) * t = b_band * (t / b_band) ^ s := by
        have htl : (t / b_band) ^ (s - 1) * (t / b_band) = (t / b_band) ^ s := by
          rw [← Real.rpow_add_one (div_pos ht hbb).ne']; congr 1; ring
        calc (t / b_band) ^ (s - 1) * t = b_band * ((t / b_band) ^ (s - 1) * (t / b_band)) := by
              field_simp [hbb.ne']
          _ = b_band * (t / b_band) ^ s := by rw [htl]
      have hCr : C_rad ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hCsl_ne : C_sl ≠ 0 := (by linarith : (0 : ℝ) < C_sl).ne'
      calc c_lo / (C_rad ^ (s - 1) * C_sl) * (b_band / τ)⁻¹ * (C_rad ^ (s - 1) * (t / b_band) ^ (s - 1)) * (C_sl * t)
          = (c_lo * τ / b_band) * ((t / b_band) ^ (s - 1) * t) := by field_simp [hCr, hCsl_ne, hbb.ne', hτ.ne']
        _ = (c_lo * τ / b_band) * (b_band * (t / b_band) ^ s) := by rw [h1]
        _ = c_lo * τ * (t / b_band) ^ s := by field_simp [hbb.ne']
    calc ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
            ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1),
              ρ {x' | ENNReal.ofReal L₀ < f φ w x'} ∂volume ∂volume
        ≤ ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
            ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1), ρ (E_all φ w) ∂volume ∂volume :=
          lintegral_mono fun φ => lintegral_mono fun w => measure_mono (hsub φ w)
      _ ≤ ENNReal.ofReal (C_loc * (ρ univ).toReal * (c_1 * x⁻¹) ^ (-(3.98 : ℝ))) := by
          have h := hloc ρ hsupp hfrost (C_rad * l) (c_1 * x⁻¹) (C_sl * t) (by positivity) (by positivity) (by positivity)
          simpa only [hthresh, E_all, slabCount] using h
  have hbd_M : ∀ L₀ : ℝ, 0 < L₀ →
      ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1),
          ρ {x' | ENNReal.ofReal L₀ < f φ w x'} ∂volume ∂volume ≤
      ENNReal.ofReal (C_loc * (ρ univ).toReal * L₀ ^ (-(3.98 : ℝ))) := fun L₀ hL₀ => by
    have hsub : ∀ φ w, {x' | ENNReal.ofReal L₀ < f φ w x'} ⊆
        {x' | ENNReal.ofReal (L₀ * D_k ^ (s - 1) * h_k) < slabCount D_k h_k φ w x'} := fun φ w x' hx' => by
      simp only [Set.mem_setOf_eq] at hx' ⊢
      by_cases hE : x' ∈ E_all φ w
      · rw [show f φ w x' = ENNReal.ofReal N_k⁻¹ * slabCount D_k h_k φ w x' from Set.indicator_of_mem hE _] at hx'
        have hmul := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hNk_pos).ne' ENNReal.ofReal_ne_top hx'
        rw [← mul_assoc, ← ENNReal.ofReal_mul hNk_pos.le, ← ENNReal.ofReal_mul hNk_pos.le,
          mul_inv_cancel₀ hNk_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
        simpa only [N_k, show N_k * L₀ = L₀ * D_k ^ (s - 1) * h_k by dsimp only [N_k]; ring] using hmul
      · rw [show f φ w x' = 0 from Set.indicator_of_notMem hE _] at hx'; exact absurd hx' (not_lt_bot)
    calc _ ≤ ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
            ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1),
              ρ {x' | ENNReal.ofReal (L₀ * D_k ^ (s - 1) * h_k) < slabCount D_k h_k φ w x'} ∂volume ∂volume :=
          lintegral_mono fun φ => lintegral_mono fun w => measure_mono (hsub φ w)
      _ ≤ ENNReal.ofReal (C_loc * (ρ univ).toReal * L₀ ^ (-(3.98 : ℝ))) :=
          hloc ρ hsupp hfrost D_k L₀ h_k hDk hL₀ hhk
  -- Split `∫⁻ L₀ in Ioi 0` at `L₀ = x⁻¹`
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) x⁻¹ ∪ Set.Ioi x⁻¹ := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu; rcases le_or_gt u x⁻¹ with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr h
    · rintro (⟨hu, _⟩ | hu); exact hu; exact lt_trans (inv_pos.mpr hx_pos) hu
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) x⁻¹) (Set.Ioi x⁻¹) :=
    Set.disjoint_left.mpr fun u h1 h2 => not_lt_of_ge h1.2 h2
  have hIoc : ∫⁻ L₀ in Set.Ioc (0 : ℝ) x⁻¹,
      ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1),
          ρ {x' | ENNReal.ofReal L₀ < f φ w x'} ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (C_loc * (ρ univ).toReal * c_1 ^ (-(3.98 : ℝ)) * x ^ (3.98 : ℝ) * x⁻¹) := by
    calc _ ≤ ∫⁻ _L₀ in Set.Ioc (0 : ℝ) x⁻¹,
            ENNReal.ofReal (C_loc * (ρ univ).toReal * (c_1 * x⁻¹) ^ (-(3.98 : ℝ))) ∂volume :=
          setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun L₀ hL₀ => hbd_E L₀ hL₀.1)
      _ = ENNReal.ofReal (C_loc * (ρ univ).toReal * (c_1 * x⁻¹) ^ (-(3.98 : ℝ))) * ENNReal.ofReal x⁻¹ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (C_loc * (ρ univ).toReal * c_1 ^ (-(3.98 : ℝ)) * x ^ (3.98 : ℝ) * x⁻¹) := by
          have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow hc1_pos.le (inv_nonneg.mpr hx_pos.le),
            Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le, inv_inv]
          ring
  have hIoi : ∫⁻ L₀ in Set.Ioi x⁻¹,
      ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫⁻ w in Metric.closedBall (0 : E 4) (8 * b + 1),
          ρ {x' | ENNReal.ofReal L₀ < f φ w x'} ∂volume ∂volume ∂volume ≤
      ENNReal.ofReal (C_loc * (ρ univ).toReal * (2.98 : ℝ)⁻¹ * x ^ (3.98 : ℝ) * x⁻¹) := by
    calc _ ≤ ∫⁻ L₀ in Set.Ioi x⁻¹,
            ENNReal.ofReal (C_loc * (ρ univ).toReal * L₀ ^ (-(3.98 : ℝ))) ∂volume :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun L₀ hL₀ =>
            hbd_M L₀ (lt_trans (inv_pos.mpr hx_pos) hL₀))
      _ = ENNReal.ofReal (C_loc * (ρ univ).toReal) * ∫⁻ L₀ in Set.Ioi x⁻¹, ENNReal.ofReal (L₀ ^ (-(3.98 : ℝ))) ∂volume := by
          have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
          have hmul : ∀ L₀ : ℝ, ENNReal.ofReal (C_loc * (ρ univ).toReal * L₀ ^ (-(3.98 : ℝ))) =
              ENNReal.ofReal (C_loc * (ρ univ).toReal) * ENNReal.ofReal (L₀ ^ (-(3.98 : ℝ))) := fun L₀ =>
            ENNReal.ofReal_mul (by positivity)
          simp_rw [hmul]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C_loc * (ρ univ).toReal * (2.98 : ℝ)⁻¹ * x ^ (3.98 : ℝ) * x⁻¹) := by
          have hint_pow : IntegrableOn (fun L₀ : ℝ => L₀ ^ (-(3.98 : ℝ))) (Set.Ioi x⁻¹) volume :=
            integrableOn_Ioi_rpow_of_lt (by norm_num) (inv_pos.mpr hx_pos)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_pow
              (ae_restrict_of_forall_mem measurableSet_Ioi fun L₀ hL₀ =>
                Real.rpow_nonneg (lt_trans (inv_pos.mpr hx_pos) hL₀).le _),
            integral_Ioi_rpow_of_lt (by norm_num) (inv_pos.mpr hx_pos)]
          have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow_x : (-x⁻¹ ^ (-(3.98 : ℝ) + 1) / (-(3.98 : ℝ) + 1)) = (2.98 : ℝ)⁻¹ * (x ^ (3.98 : ℝ) * x⁻¹) := by
            have h1 : -(3.98 : ℝ) + 1 = -(2.98 : ℝ) := by norm_num
            have h2 : x ^ (3.98 : ℝ) * x⁻¹ = x ^ (2.98 : ℝ) := by
              rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]; congr 1; norm_num
            rw [h1, Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le, inv_inv, h2]
            ring
          rw [hpow_x]; ring
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  calc ENNReal.ofReal N_k * ((∫⁻ L₀ in Set.Ioc (0 : ℝ) x⁻¹, _) + (∫⁻ L₀ in Set.Ioi x⁻¹, _))
      ≤ ENNReal.ofReal N_k *
          (ENNReal.ofReal (C_loc * (ρ univ).toReal * c_1 ^ (-(3.98 : ℝ)) * x ^ (3.98 : ℝ) * x⁻¹) +
           ENNReal.ofReal (C_loc * (ρ univ).toReal * (2.98 : ℝ)⁻¹ * x ^ (3.98 : ℝ) * x⁻¹)) :=
        mul_le_mul_of_nonneg_left (add_le_add hIoc hIoi) zero_le
    _ = ENNReal.ofReal (C_lc * (ρ univ).toReal * D_k ^ s * x ^ (3.98 : ℝ) * τ) := by
        have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hNk_pos.le, hNk_eq]
        congr 1
        have hbx : b_band * x⁻¹ = τ := by dsimp only [x]; field_simp [hbb.ne', hτ.ne']
        dsimp only [C_lc]
        calc C_en * b_band * D_k ^ s *
              (C_loc * (ρ univ).toReal * c_1 ^ (-(3.98 : ℝ)) * x ^ (3.98 : ℝ) * x⁻¹ +
               C_loc * (ρ univ).toReal * (2.98 : ℝ)⁻¹ * x ^ (3.98 : ℝ) * x⁻¹)
            = C_en * C_loc * (c_1 ^ (-(3.98 : ℝ)) + (2.98 : ℝ)⁻¹) *
              (ρ univ).toReal * D_k ^ s * x ^ (3.98 : ℝ) * (b_band * x⁻¹) := by ring
          _ = _ := by rw [hbx]

/-- Summability of `exp(-β * 4^k) * (2^k)^d` for `β > 0, d ≥ 0`. -/
private lemma kb_summable_exp_neg_four_pow {β d : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) :
    Summable (fun k : ℕ => Real.exp (-β * (4 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ d) := by
  have h1 : ∀ k : ℕ, (4 : ℝ) ^ k ≥ (k : ℝ) := fun k => by
    induction k with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have hge1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
  have htend : Tendsto (fun k : ℕ => Real.exp (-β * (4 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ d * (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have hle : ∀ k : ℕ, Real.exp (-β * (4 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ d * (2 : ℝ) ^ k ≤
        Real.exp (-β * (4 : ℝ) ^ k + (d + 1) * Real.log 2 * (k : ℝ)) := fun k => by
      have h2k : ((2 : ℝ) ^ k) ^ d * (2 : ℝ) ^ k = Real.exp ((d + 1) * Real.log 2 * (k : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [mul_assoc, h2k, ← Real.exp_add]
    refine squeeze_zero (fun _ => by positivity) hle ?_
    refine Real.tendsto_exp_atBot.comp ?_
    refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    -- For `k` large, `β * 4^k ≥ β * 2^k ≥ ((d + 1) log 2 + 1) * k` (in fact `4^k ≥ k^2` for `k ≥ 1`!)
    have h4_sq : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := fun k => by
      induction k with
      | zero => norm_num
      | succ n ih =>
        have h4s : (4 : ℝ) ^ (n + 1) = (4 : ℝ) ^ n * 4 := pow_succ _ _
        rw [h4s, Nat.cast_succ]
        have h1' : (n : ℝ) ≤ (4 : ℝ) ^ n := h1 n
        have h2' : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hsq : ((n : ℝ) + 1) ^ 2 = (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by ring
        linarith
    filter_upwards [eventually_ge_atTop (⌈((d + 1) * Real.log 2 + 1) / β⌉₊)] with k hk
    have hge : ((d + 1) * Real.log 2 + 1) / β ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hmul : (d + 1) * Real.log 2 + 1 ≤ β * (k : ℝ) := by
      have := (div_le_iff₀ hβ).mp hge; linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h4k := h4_sq k
    change -β * (4 : ℝ) ^ k + (d + 1) * Real.log 2 * (k : ℝ) ≤ -(k : ℝ)
    nlinarith
  refine Summable.of_norm_bounded_eventually (g := fun k : ℕ => ((2 : ℝ)⁻¹) ^ k)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  rw [Real.norm_of_nonneg (by positivity)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [inv_pow, ← one_div, le_div_iff₀ hpos]
  exact hk.le

/-- High-frequency squared integral sum bound over the disjoint parameter boxes `ΩQ ω × ΩW ω`. -/
private lemma kb_high_freq_sq_sum_bound {R b K s c_lo C_rad C_sl C_diam c_box : ℝ}
    (hb : 0 < b) (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hcl : 0 < c_lo) (hCrad : 1 ≤ C_rad) (hCsl : 1 ≤ C_sl)
    (hCdiam : 1 ≤ C_diam) (hcbox : 0 < c_box)
    (hSlab : KBHasRescaledSlab398 (8 * b + 1) K s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K →
        ∀ (t b_band τ L_cut : ℝ),
          0 < t → 0 < b_band → b_band ≤ 2 → 0 < τ → b_band / τ ≤ 1 → 0 < L_cut →
          ∀ {ι : Type*} [Fintype ι]
            (ΩQ : ι → Set (Matrix.orthogonalGroup (Fin 2) ℝ))
            (ΩW : ι → Set (Mat 4 1))
            (E_set : ι → Set (Z 4 2))
            (φ_c : ι → ℝ) (w_c : ι → E 4),
            (∀ ω, MeasurableSet (ΩQ ω)) →
            (∀ ω, MeasurableSet (ΩW ω)) →
            (∀ ω, MeasurableSet (E_set ω)) →
            (∀ ω, ΩW ω ⊆ box 4 1 (2 * b)) →
            (∀ ω₁ ω₂, ω₁ ≠ ω₂ → Disjoint (ΩQ ω₁ ×ˢ ΩW ω₁) (ΩQ ω₂ ×ˢ ΩW ω₂)) →
            (∀ ω, ‖w_c ω‖ ≤ 4 * b) →
            (∀ ω Q, Q ∈ ΩQ ω → ‖kbRow1 Q - unitDir2 (φ_c ω)‖ ≤ C_diam * b_band) →
            (∀ ω w, w ∈ ΩW ω → ‖kbWRow w - w_c ω‖ ≤ C_diam * b_band) →
            (∀ ω, ENNReal.ofReal (c_box * b_band ^ 5) ≤ haarO 2 (ΩQ ω) * volume (ΩW ω)) →
            (∀ ω Q w, Q ∈ ΩQ ω → w ∈ ΩW ω → ∀ x ∈ E_set ω,
              ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
                ρ {y : Z 4 2 | ‖y - x‖ ≤ C_rad * (t / b_band) ∧
                  |kbSlabProj Q w (y - x)| ≤ C_sl * t}) →
            let x := b_band / τ
            ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
              (∫⁻ ξ in {ξ : ℝ | L_cut < |ξ|},
                ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
              ∂volume ∂haarO 2 ≤
            ENNReal.ofReal (C * (ρ univ).toReal * b_band ^ (-s) * L_cut ^ (2 - s) * x ^ (3.98 : ℝ) * τ) := by
  obtain ⟨C_gauss, c_dec, hCg_pos, hcdec_pos, hgauss⟩ := kb_box_shell_gauss_bound hb hCdiam
  set C_en : ℝ := 1 + 2 * C_diam
  obtain ⟨C_lc, hClc_pos, hlc⟩ := kb_double_tail_layer_cake (R := R) (b := b) (K := K) (s := s)
    (C_en := C_en) hb hs_lo hs_hi hcl hCrad hCsl (by dsimp only [C_en]; linarith) hSlab
  have hsum_k : Summable (fun k : ℕ => Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ s) :=
    kb_summable_exp_neg_four_pow (by positivity) (by linarith)
  set S_k : ℝ := ∑' k : ℕ, Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ s
  have hSk_pos : 0 < S_k := by
    have h0 : 0 < Real.exp (-(c_dec / 4) * (4 : ℝ) ^ (0 : ℕ)) * ((2 : ℝ) ^ (0 : ℕ)) ^ s := by positivity
    exact lt_of_lt_of_le h0 (hsum_k.le_tsum 0 fun k _ => by positivity)
  set r_q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hrq_lt1 : r_q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrq_pos : 0 < r_q := Real.rpow_pos_of_pos (by norm_num) _
  set S_q : ℝ := (1 - r_q)⁻¹
  have hSq_pos : 0 < S_q := inv_pos.mpr (by linarith)
  set r_j : ℝ := (2 : ℝ) ^ (5 / 2 - s)
  have hrj_lt1 : r_j < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hrj_pos : 0 < r_j := Real.rpow_pos_of_pos (by norm_num) _
  set S_j : ℝ := (1 - r_j)⁻¹
  have hSj_pos : 0 < S_j := inv_pos.mpr (by linarith)
  set C_shell : ℝ := 4 * C_gauss * Real.exp c_dec * c_box⁻¹ * (2 * Real.pi)⁻¹ * C_lc * S_k
  set C_tot : ℝ := S_q * S_j * C_shell
  refine ⟨C_tot, by positivity, ?_⟩
  intro ρ _ hsupp hfrost t b_band τ L_cut ht hbb hbb2 hτ hx1 hLcut
    ι _ ΩQ ΩW E_set φ_c w_c hΩQ hΩW hE hWsub hdisj hwc hdiamQ hdiamW hvol_lo hE_lo x
  have hl : 0 < t / b_band := div_pos ht hbb
  -- Step 1: Single dyadic shell bound at frequency `U > 0`
  have hshell_bound : ∀ U : ℝ, 0 < U →
      ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
        (∫⁻ ξ in {ξ : ℝ | U < |ξ| ∧ |ξ| ≤ 2 * U},
          ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
        ∂volume ∂haarO 2 ≤
      ENNReal.ofReal (C_shell * (ρ univ).toReal * b_band ^ (-s) * U ^ (2 - s) * x ^ (3.98 : ℝ) * τ) := fun U hU => by
    -- Sub-step 1a: Cauchy-Schwarz in `ξ` on `A_U = {U < |ξ| ≤ 2 U}` (measure `2 U`) + symmetry `ξ ↦ -ξ`
    have hCS_xi : ∀ (ω : ι) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1),
        (∫⁻ ξ in {ξ : ℝ | U < |ξ| ∧ |ξ| ≤ 2 * U},
          ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ) ≤
        ENNReal.ofReal (4 * U) *
          ∫⁻ ξ in Set.Icc U (2 * U),
            ENNReal.ofReal (‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume := fun ω Q w => by
      set μ := ρ.restrict (E_set ω)
      set f_ξ : ℝ → ℝ≥0∞ := fun ξ => ENNReal.ofReal ‖charFun (μ.map (kbSlabProj Q w)) ξ‖
      have hf_cont : Continuous (fun ξ : ℝ => ‖charFun (μ.map (kbSlabProj Q w)) ξ‖) := by
        have : IsFiniteMeasure (μ.map (kbSlabProj Q w)) := Measure.isFiniteMeasure_map μ _
        exact continuous_charFun.norm
      have hf_meas : Measurable f_ξ := (ENNReal.continuous_ofReal.comp hf_cont).measurable
      set A_U : Set ℝ := {ξ : ℝ | U < |ξ| ∧ |ξ| ≤ 2 * U}
      have hAU_eq : A_U = Set.Ico (-2 * U) (-U) ∪ Set.Ioc U (2 * U) := by
        ext ξ; simp only [A_U, Set.mem_setOf_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
        rcases le_or_gt 0 ξ with h | h
        · rw [abs_of_nonneg h]; constructor
          · intro ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩
          · rintro (⟨_, h2⟩ | ⟨h1, h2⟩); linarith; exact ⟨h1, h2⟩
        · rw [abs_of_neg h]; constructor
          · intro ⟨h1, h2⟩; exact Or.inl ⟨by linarith, by linarith⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, _⟩); exact ⟨by linarith, by linarith⟩; linarith
      have hAU_meas : MeasurableSet A_U := by rw [hAU_eq]; exact measurableSet_Ico.union measurableSet_Ioc
      have hAU_disj : Disjoint (Set.Ico (-2 * U) (-U)) (Set.Ioc U (2 * U)) :=
        Set.disjoint_left.mpr fun ξ h1 h2 => by linarith [h1.2, h2.1]
      have hvol_AU : volume A_U = ENNReal.ofReal (2 * U) := by
        rw [hAU_eq, measure_union hAU_disj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
      -- Cauchy-Schwarz via `ENNReal.lintegral_mul_le_Lp_mul_Lq` with `p = q = 2`
      have hCS : (∫⁻ ξ in A_U, f_ξ ξ ∂volume) ^ (2 : ℕ) ≤
          volume A_U * ∫⁻ ξ in A_U, (f_ξ ξ) ^ (2 : ℕ) ∂volume := by
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A_U)
          Real.HolderConjugate.two_two (f := fun _ => (1 : ℝ≥0∞)) (g := f_ξ)
          aemeasurable_const hf_meas.aemeasurable
        simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at hholder
        have hsq : (∫⁻ ξ in A_U, f_ξ ξ ∂volume) ^ (2 : ℝ) ≤
            ((volume A_U) ^ (1 / (2 : ℝ)) * (∫⁻ ξ in A_U, f_ξ ξ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hholder (by norm_num)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
        norm_num at hsq
        simpa only [ENNReal.rpow_two] using hsq
      -- Symmetry `‖charFun (-ξ)‖ = ‖charFun ξ‖`
      have hsym : ∀ ξ : ℝ, (f_ξ (-ξ)) ^ (2 : ℕ) = (f_ξ ξ) ^ (2 : ℕ) := fun ξ => by
        dsimp only [f_ξ]
        have hcn : charFun (μ.map (kbSlabProj Q w)) (-ξ) = starRingEnd ℂ (charFun (μ.map (kbSlabProj Q w)) ξ) := by
          rw [charFun_apply, charFun_apply, ← integral_conj]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [← Complex.exp_conj]
          simp [RCLike.inner_apply]
        rw [hcn, RCLike.norm_conj]
      have hA_sq : ∫⁻ ξ in A_U, (f_ξ ξ) ^ (2 : ℕ) ∂volume ≤
          2 * ∫⁻ ξ in Set.Icc U (2 * U), ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume := by
        have hsq_ofReal : ∀ ξ : ℝ, (f_ξ ξ) ^ (2 : ℕ) = ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) := fun ξ => by
          dsimp only [f_ξ]; rw [sq, sq, ENNReal.ofReal_mul (norm_nonneg _)]
        rw [hAU_eq, lintegral_union measurableSet_Ioc hAU_disj]
        have hneg_eq : ∫⁻ ξ in Set.Ico (-2 * U) (-U), (f_ξ ξ) ^ (2 : ℕ) ∂volume =
            ∫⁻ ξ in Set.Ioc U (2 * U), (f_ξ ξ) ^ (2 : ℕ) ∂volume := by
          have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
          have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioc U (2 * U) = Set.Ico (-2 * U) (-U) := by
            ext ξ; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
              (fun ξ => (f_ξ ξ) ^ (2 : ℕ)) (Set.Ioc U (2 * U)), hpre]
          refine setLIntegral_congr_fun measurableSet_Ico fun ξ _ => ?_
          exact (hsym ξ).symm
        rw [hneg_eq, ← two_mul]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        simp_rw [hsq_ofReal]
        exact lintegral_mono_set Set.Ioc_subset_Icc_self
      calc (∫⁻ ξ in A_U, f_ξ ξ ∂volume) ^ (2 : ℕ)
          ≤ ENNReal.ofReal (2 * U) * (2 * ∫⁻ ξ in Set.Icc U (2 * U),
              ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume) := by
            rw [← hvol_AU]; exact hCS.trans (mul_le_mul_of_nonneg_left hA_sq zero_le)
        _ = ENNReal.ofReal (4 * U) * ∫⁻ ξ in Set.Icc U (2 * U),
              ENNReal.ofReal (‖charFun (μ.map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume := by
            have hmul2 : ENNReal.ofReal (2 * U) * 2 = ENNReal.ofReal (4 * U) := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
            rw [← mul_assoc, hmul2]
    -- Sub-step 1b: Apply `kb_box_shell_gauss_bound` to each box `ω`
    have hbox_sum :
        ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
          (∫⁻ ξ in {ξ : ℝ | U < |ξ| ∧ |ξ| ≤ 2 * U},
            ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
          ∂volume ∂haarO 2 ≤
        ENNReal.ofReal (4 * C_gauss * U ^ 2) *
          ∑ ω : ι, ENNReal.ofReal (b_band ^ 5) *
            ∫⁻ x' in E_set ω, ∫⁻ y, ENNReal.ofReal (Real.exp (-c_dec *
              ((b_band * U) ^ 2 * ‖y - x'‖ ^ 2 + U ^ 2 * (slabDot (φ_c ω) (w_c ω) (y - x')) ^ 2))) ∂ρ ∂ρ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hg := hgauss ρ (ρ.restrict (E_set ω)) Measure.restrict_le_self b_band U hbb hbb2 hU
        (ΩQ ω) (ΩW ω) (φ_c ω) (w_c ω) (hΩQ ω) (hΩW ω) (hwc ω) (hdiamQ ω) (hdiamW ω)
      have hswap_xy :
          ∫⁻ x', ∫⁻ y, ENNReal.ofReal (Real.exp (-c_dec *
            ((b_band * U) ^ 2 * ‖y - x'‖ ^ 2 + U ^ 2 * (slabDot (φ_c ω) (w_c ω) (y - x')) ^ 2))) ∂(ρ.restrict (E_set ω)) ∂ρ =
          ∫⁻ x' in E_set ω, ∫⁻ y, ENNReal.ofReal (Real.exp (-c_dec *
            ((b_band * U) ^ 2 * ‖y - x'‖ ^ 2 + U ^ 2 * (slabDot (φ_c ω) (w_c ω) (y - x')) ^ 2))) ∂ρ ∂ρ := by
        have hm_xy : Measurable (fun p : Z 4 2 × Z 4 2 => ENNReal.ofReal (Real.exp (-c_dec *
            ((b_band * U) ^ 2 * ‖p.2 - p.1‖ ^ 2 + U ^ 2 * (slabDot (φ_c ω) (w_c ω) (p.2 - p.1)) ^ 2)))) := by
          have hsub : Continuous (fun p : Z 4 2 × Z 4 2 => p.2 - p.1) := continuous_snd.sub continuous_fst
          unfold slabDot
          exact (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
            ((continuous_const.mul (hsub.norm.pow 2)).add (continuous_const.mul
              (((continuous_const.inner (continuous_snd.comp hsub)).sub
                (continuous_const.inner (continuous_fst.comp hsub))).pow 2)))))).measurable
        rw [lintegral_lintegral_swap hm_xy.aemeasurable]
        refine lintegral_congr fun x' => lintegral_congr fun y => ?_
        have h1 : ‖x' - y‖ = ‖y - x'‖ := norm_sub_rev x' y
        have h2 : (slabDot (φ_c ω) (w_c ω) (x' - y)) ^ 2 = (slabDot (φ_c ω) (w_c ω) (y - x')) ^ 2 := by
          have : slabDot (φ_c ω) (w_c ω) (x' - y) = -slabDot (φ_c ω) (w_c ω) (y - x') := by
            unfold slabDot; rw [Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
              inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right]; ring
          rw [this, neg_sq]
        rw [h1, h2]
      calc ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
              (∫⁻ ξ in {ξ : ℝ | U < |ξ| ∧ |ξ| ≤ 2 * U},
                ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
              ∂volume ∂haarO 2
          ≤ ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, ENNReal.ofReal (4 * U) *
              ∫⁻ ξ in Set.Icc U (2 * U),
                ENNReal.ofReal (‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume ∂volume ∂haarO 2 :=
            lintegral_mono fun Q => lintegral_mono fun w => hCS_xi ω Q w
        _ = ENNReal.ofReal (4 * U) *
              ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, ∫⁻ ξ in Set.Icc U (2 * U),
                ENNReal.ofReal (‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ^ 2) ∂volume ∂volume ∂haarO 2 := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (4 * U) * (ENNReal.ofReal (C_gauss * b_band ^ 5 * U) *
              ∫⁻ x' in E_set ω, ∫⁻ y, ENNReal.ofReal (Real.exp (-c_dec *
                ((b_band * U) ^ 2 * ‖y - x'‖ ^ 2 + U ^ 2 * (slabDot (φ_c ω) (w_c ω) (y - x')) ^ 2))) ∂ρ ∂ρ) := by
            rw [← hswap_xy]; exact mul_le_mul_of_nonneg_left hg zero_le
        _ = ENNReal.ofReal (4 * C_gauss * U ^ 2) * (ENNReal.ofReal (b_band ^ 5) * _) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    refine hbox_sum.trans ?_
    -- Sub-step 1c: Dyadic spatial decomposition in `k : ℕ` (`D_k = 2^k / (b_band * U)`)
    let D_k (k : ℕ) : ℝ := (2 : ℝ) ^ k / (b_band * U)
    have hDk_pos : ∀ k : ℕ, 0 < D_k k := fun k => by dsimp only [D_k]; positivity
    have hgauss_dyadic : ∀ (φ₀ : ℝ) (w₀ : E 4) (x' y : Z 4 2),
        ENNReal.ofReal (Real.exp (-c_dec *
          ((b_band * U) ^ 2 * ‖y - x'‖ ^ 2 + U ^ 2 * (slabDot φ₀ w₀ (y - x')) ^ 2))) ≤
        ∑' k : ℕ, ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
          ({y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot φ₀ w₀ (y - x')| ≤ b_band * D_k k}).indicator 1 y := fun φ₀ w₀ x' y => by
      set r : ℝ := max (b_band * U * ‖y - x'‖) (U * |slabDot φ₀ w₀ (y - x')|)
      have hr_nn : 0 ≤ r := le_trans (by positivity) (le_max_left _ _)
      have hexp_r : -c_dec * ((b_band * U) ^ 2 * ‖y - x'‖ ^ 2 + U ^ 2 * (slabDot φ₀ w₀ (y - x')) ^ 2) ≤ -c_dec * r ^ 2 := by
        have hr2 : r ^ 2 ≤ (b_band * U) ^ 2 * ‖y - x'‖ ^ 2 + U ^ 2 * (slabDot φ₀ w₀ (y - x')) ^ 2 := by
          rcases le_total (b_band * U * ‖y - x'‖) (U * |slabDot φ₀ w₀ (y - x')|) with h | h
          · rw [show r = U * |slabDot φ₀ w₀ (y - x')| from max_eq_right h, mul_pow, sq_abs]
            linarith [sq_nonneg ((b_band * U) * ‖y - x'‖)]
          · rw [show r = b_band * U * ‖y - x'‖ from max_eq_left h, mul_pow]
            linarith [sq_nonneg (U * slabDot φ₀ w₀ (y - x'))]
        nlinarith
      -- Find `k : ℕ` with `r ≤ 2^k` and `(k = 0 ∨ 2^(k-1) < r)`
      have hex_k : ∃ k : ℕ, r ≤ (2 : ℝ) ^ k ∧ (k = 0 ∨ (2 : ℝ) ^ (k - 1) < r) := by
        by_cases h0 : r ≤ 1
        · exact ⟨0, by simpa using h0, Or.inl rfl⟩
        · push Not at h0
          have hex : ∃ m : ℕ, r ≤ (2 : ℝ) ^ m := by
            obtain ⟨m, hm⟩ := exists_nat_gt r
            exact ⟨m, hm.le.trans (kb_nat_le_two_pow m)⟩
          let k := Nat.find hex
          have hk_le : r ≤ (2 : ℝ) ^ k := Nat.find_spec hex
          have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, pow_zero] at hk_le; linarith
          have hk_gt : (2 : ℝ) ^ (k - 1) < r := by
            have := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) Nat.one_pos)
            linarith
          exact ⟨k, hk_le, Or.inr hk_gt⟩
      obtain ⟨k, hk_le, hk_lo⟩ := hex_k
      have hy_mem : ‖y - x'‖ ≤ D_k k ∧ |slabDot φ₀ w₀ (y - x')| ≤ b_band * D_k k := by
        constructor
        · dsimp only [D_k]
          rw [le_div_iff₀ (by positivity)]
          have := le_trans (le_max_left _ _) hk_le; linarith
        · dsimp only [D_k]
          rw [show b_band * ((2 : ℝ) ^ k / (b_band * U)) = (2 : ℝ) ^ k / U by field_simp [hbb.ne', hU.ne'],
            le_div_iff₀ hU]
          have := le_trans (le_max_right _ _) hk_le; linarith
      refine le_trans ?_ (ENNReal.le_tsum k)
      rw [Set.indicator_of_mem hy_mem]
      simp only [Pi.one_apply, mul_one]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      refine hexp_r.trans ?_
      rcases hk_lo with rfl | hgt
      · simp only [pow_zero]; nlinarith [sq_nonneg r]
      · have hsq : ((2 : ℝ) ^ (k - 1)) ^ 2 ≤ r ^ 2 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k - 1)]
        have h4 : (4 : ℝ) ^ k / 4 = ((2 : ℝ) ^ (k - 1)) ^ 2 := by
          cases k with
          | zero => exfalso; norm_num at hgt; linarith [hr_nn]
          | succ m =>
            have h4m : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
              rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
            rw [Nat.add_sub_cancel, pow_succ, h4m]; ring
        have hmul := mul_le_mul_of_nonneg_left hsq hcdec_pos.le
        rw [← h4] at hmul
        linarith only [hmul, hcdec_pos]
    -- For each `k : ℕ`, replace `b_band^5` by `c_box⁻¹ * haarO 2 (ΩQ ω) * volume (ΩW ω)`, enlarge slab by `C_en`,
    -- sum disjointly over `ω`, switch to `(φ, w)` via `kb_lintegral_haarO_two` + `measurePreserving_kbWRow`,
    -- and apply `kb_double_tail_layer_cake`!
    have hk_bound : ∀ k : ℕ,
        ∑ ω : ι, ENNReal.ofReal (b_band ^ 5) *
          ∫⁻ x' in E_set ω, ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} ∂ρ ≤
        ENNReal.ofReal (c_box⁻¹ * (2 * Real.pi)⁻¹ * C_lc * (ρ univ).toReal * (D_k k) ^ s * x ^ (3.98 : ℝ) * τ) := fun k => by
      let F_all (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) : ℝ≥0∞ :=
        ∫⁻ x' in {x' : Z 4 2 | ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
            ρ {y : Z 4 2 | ‖y - x'‖ ≤ C_rad * (t / b_band) ∧ |kbSlabProj Q w (y - x')| ≤ C_sl * t}},
          ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |kbSlabProj Q w (y - x')| ≤ C_en * b_band * D_k k} ∂ρ
      have hbox_le : ∀ ω : ι,
          ENNReal.ofReal (b_band ^ 5) *
            ∫⁻ x' in E_set ω, ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} ∂ρ ≤
          ENNReal.ofReal c_box⁻¹ * ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, F_all Q w ∂volume ∂haarO 2 := fun ω => by
        have hpt_Qw : ∀ Q ∈ ΩQ ω, ∀ w ∈ ΩW ω,
            ∫⁻ x' in E_set ω, ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} ∂ρ ≤
            F_all Q w := fun Q hQ w hw => by
          refine (lintegral_mono_set (fun x' hx' => hE_lo ω Q w hQ hw x' hx')).trans' ?_
          refine setLIntegral_mono_ae' (hE ω) (ae_of_all _ fun x' _ => measure_mono fun y ⟨hy1, hy2⟩ => ⟨hy1, ?_⟩)
          have hdiff : |kbSlabProj Q w (y - x') - slabDot (φ_c ω) (w_c ω) (y - x')| ≤ 2 * C_diam * b_band * D_k k := by
            rw [kbSlabProj_eq_inner]; unfold slabDot
            have heq : (inner ℝ (kbRow1 Q) (y - x').2 - inner ℝ (kbWRow w) (y - x').1) -
                (inner ℝ (unitDir2 (φ_c ω)) (y - x').2 - inner ℝ (w_c ω) (y - x').1) =
                inner ℝ (kbRow1 Q - unitDir2 (φ_c ω)) (y - x').2 -
                inner ℝ (kbWRow w - w_c ω) (y - x').1 := by
              rw [inner_sub_left, inner_sub_left]; ring
            rw [heq]
            calc |inner ℝ (kbRow1 Q - unitDir2 (φ_c ω)) (y - x').2 - inner ℝ (kbWRow w - w_c ω) (y - x').1|
                ≤ |inner ℝ (kbRow1 Q - unitDir2 (φ_c ω)) (y - x').2| + |inner ℝ (kbWRow w - w_c ω) (y - x').1| :=
                  abs_sub _ _
              _ ≤ ‖kbRow1 Q - unitDir2 (φ_c ω)‖ * ‖(y - x').2‖ + ‖kbWRow w - w_c ω‖ * ‖(y - x').1‖ :=
                  add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              _ ≤ (C_diam * b_band) * D_k k + (C_diam * b_band) * D_k k :=
                  add_le_add (mul_le_mul (hdiamQ ω Q hQ) ((le_max_right _ _).trans hy1) (norm_nonneg _) (by positivity))
                    (mul_le_mul (hdiamW ω w hw) ((le_max_left _ _).trans hy1) (norm_nonneg _) (by positivity))
              _ = 2 * C_diam * b_band * D_k k := by ring
          calc |kbSlabProj Q w (y - x')|
              = |(kbSlabProj Q w (y - x') - slabDot (φ_c ω) (w_c ω) (y - x')) + slabDot (φ_c ω) (w_c ω) (y - x')| := by ring_nf
            _ ≤ |kbSlabProj Q w (y - x') - slabDot (φ_c ω) (w_c ω) (y - x')| + |slabDot (φ_c ω) (w_c ω) (y - x')| :=
                abs_add_le _ _
            _ ≤ 2 * C_diam * b_band * D_k k + b_band * D_k k := add_le_add hdiff hy2
            _ = C_en * b_band * D_k k := by dsimp only [C_en]; ring
        have hvol_step : ENNReal.ofReal (b_band ^ 5) ≤ ENNReal.ofReal c_box⁻¹ * (haarO 2 (ΩQ ω) * volume (ΩW ω)) := by
          have := mul_le_mul_of_nonneg_left (hvol_lo ω) (zero_le (a := ENNReal.ofReal c_box⁻¹))
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hcbox.le), ← mul_assoc, inv_mul_cancel₀ hcbox.ne', one_mul] at this
          exact this
        set I_ω := ∫⁻ x' in E_set ω, ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} ∂ρ
        calc ENNReal.ofReal (b_band ^ 5) * I_ω
            ≤ ENNReal.ofReal c_box⁻¹ * (haarO 2 (ΩQ ω) * volume (ΩW ω)) * I_ω :=
              mul_le_mul_of_nonneg_right hvol_step zero_le
          _ = ENNReal.ofReal c_box⁻¹ * ∫⁻ _Q in ΩQ ω, ∫⁻ _w in ΩW ω, I_ω ∂volume ∂haarO 2 := by
              simp only [setLIntegral_const]; ring
          _ ≤ ENNReal.ofReal c_box⁻¹ * ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, F_all Q w ∂volume ∂haarO 2 := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              exact setLIntegral_mono_ae' (hΩQ ω) (ae_of_all _ fun Q hQ =>
                setLIntegral_mono_ae' (hΩW ω) (ae_of_all _ fun w hw => hpt_Qw Q hQ w hw))
      -- Measurability of `F_all` on `O(2) × Mat 4 1`
      have hFall_meas : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 => F_all u.1 u.2) := by
        have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
          inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
        have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) :=
          (⟨rfl⟩ : Topology.IsInducing
            (Subtype.val : Matrix.orthogonalGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).secondCountableTopology
        have : SecondCountableTopology (Mat 4 1) :=
          inferInstanceAs (SecondCountableTopology (Fin 1 → Fin 4 → ℝ))
        have hm_sc : ∀ (D h : ℝ), Measurable (fun r : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2 =>
            ρ {y : Z 4 2 | ‖y - r.2‖ ≤ D ∧ |kbSlabProj r.1.1 r.1.2 (y - r.2)| ≤ h}) := fun D h => by
          have hsp_c : Continuous (fun q : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2) × Z 4 2 =>
              |kbSlabProj q.1.1.1 q.1.1.2 (q.2 - q.1.2)|) :=
            (kb_cont_comp_prodMk continuous_kbSlabProj (continuous_fst.comp continuous_fst)
              (continuous_snd.sub (continuous_snd.comp continuous_fst))).abs
          have hS : MeasurableSet {q : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2) × Z 4 2 |
              ‖q.2 - q.1.2‖ ≤ D ∧ |kbSlabProj q.1.1.1 q.1.1.2 (q.2 - q.1.2)| ≤ h} :=
            (measurableSet_le (continuous_snd.sub (continuous_snd.comp continuous_fst)).norm.measurable measurable_const).inter
              (measurableSet_le hsp_c.measurable measurable_const)
          exact kb_measurable_slice_measure ρ hS
        have hE_u : MeasurableSet {r : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2 |
            ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
              ρ {y : Z 4 2 | ‖y - r.2‖ ≤ C_rad * (t / b_band) ∧ |kbSlabProj r.1.1 r.1.2 (y - r.2)| ≤ C_sl * t}} :=
          measurableSet_lt measurable_const (hm_sc (C_rad * (t / b_band)) (C_sl * t))
        have heq_F : (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 => F_all u.1 u.2) =
            fun u => ∫⁻ x', ({r : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × Z 4 2 |
              ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
                ρ {y : Z 4 2 | ‖y - r.2‖ ≤ C_rad * (t / b_band) ∧ |kbSlabProj r.1.1 r.1.2 (y - r.2)| ≤ C_sl * t}}).indicator
              (fun r => ρ {y : Z 4 2 | ‖y - r.2‖ ≤ D_k k ∧ |kbSlabProj r.1.1 r.1.2 (y - r.2)| ≤ C_en * b_band * D_k k}) (u, x') ∂ρ := by
          funext u
          dsimp only [F_all]
          have hEu_m : MeasurableSet {x' : Z 4 2 | ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
              ρ {y : Z 4 2 | ‖y - x'‖ ≤ C_rad * (t / b_band) ∧ |kbSlabProj u.1 u.2 (y - x')| ≤ C_sl * t}} :=
            kb_measurableSet_slice hE_u u
          rw [← lintegral_indicator hEu_m]
          refine lintegral_congr fun x' => ?_
          by_cases hx' : ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
              ρ {y : Z 4 2 | ‖y - x'‖ ≤ C_rad * (t / b_band) ∧ |kbSlabProj u.1 u.2 (y - x')| ≤ C_sl * t}
          · rw [Set.indicator_of_mem hx', Set.indicator_of_mem (show (u, x') ∈ _ from hx')]
          · rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem (show (u, x') ∉ _ from hx')]
        rw [heq_F]; exact ((hm_sc (D_k k) (C_en * b_band * D_k k)).indicator hE_u).lintegral_prod_right'
      -- Disjoint summation over `ω : ι` into `O(2) × box 4 1 (2 * b)`
      have hdisj_sum :
          ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, F_all Q w ∂volume ∂haarO 2 ≤
          ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), F_all Q w ∂volume ∂haarO 2 := by
        have hbox_w_m : MeasurableSet (box 4 1 (2 * b)) := by
          unfold box
          have heq : {w : Mat 4 1 | ∀ i j, |w i j| ≤ 2 * b} =
              ⋂ i : Fin 1, ⋂ j : Fin 4, {w : Mat 4 1 | |w i j| ≤ 2 * b} := by ext w; simp
          rw [heq]
          refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
          have hwij : Continuous (fun w : Mat 4 1 => w i j) := (continuous_apply j).comp (continuous_apply i)
          exact measurableSet_le hwij.abs.measurable measurable_const
        have hind_sum : ∀ ω : ι,
            ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, F_all Q w ∂volume ∂haarO 2 =
            ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b),
              (ΩQ ω ×ˢ ΩW ω).indicator (fun u => F_all u.1 u.2) (Q, w) ∂volume ∂haarO 2 := fun ω => by
          rw [← lintegral_indicator (hΩQ ω)]
          refine lintegral_congr fun Q => ?_
          by_cases hQ : Q ∈ ΩQ ω
          · rw [Set.indicator_of_mem hQ]
            have hres : ∫⁻ w in ΩW ω, F_all Q w ∂volume =
                ∫⁻ w in box 4 1 (2 * b), (ΩW ω).indicator (F_all Q) w ∂volume := by
              rw [lintegral_indicator (hΩW ω), Measure.restrict_restrict (hΩW ω),
                Set.inter_eq_left.mpr (hWsub ω)]
            rw [hres]
            refine setLIntegral_congr_fun hbox_w_m fun w _ => ?_
            by_cases hw : w ∈ ΩW ω
            · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show (Q, w) ∈ ΩQ ω ×ˢ ΩW ω from ⟨hQ, hw⟩)]
            · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (fun (h : (Q, w) ∈ ΩQ ω ×ˢ ΩW ω) => hw h.2)]
          · rw [Set.indicator_of_notMem hQ]
            symm
            have h0 : ∀ w : Mat 4 1, (ΩQ ω ×ˢ ΩW ω).indicator (fun u => F_all u.1 u.2) (Q, w) = 0 := fun w =>
              Set.indicator_of_notMem (fun (h : (Q, w) ∈ ΩQ ω ×ˢ ΩW ω) => hQ h.1) _
            simp_rw [h0, lintegral_zero]
        simp_rw [hind_sum]
        rw [← kb_lintegral_finset_sum _ fun ω _ =>
            (hFall_meas.indicator ((hΩQ ω).prod (hΩW ω))).lintegral_prod_right']
        refine lintegral_mono fun Q => ?_
        have hm_w : ∀ ω : ι, Measurable (fun w : Mat 4 1 =>
            (ΩQ ω ×ˢ ΩW ω).indicator (fun u => F_all u.1 u.2) (Q, w)) := fun ω =>
          kb_meas_comp_prodMk (hFall_meas.indicator ((hΩQ ω).prod (hΩW ω))) measurable_const measurable_id
        rw [← kb_lintegral_finset_sum _ fun ω _ => hm_w ω]
        refine lintegral_mono fun w => ?_
        by_cases hex : ∃ ω : ι, (Q, w) ∈ ΩQ ω ×ˢ ΩW ω
        · obtain ⟨ω₀, hω₀⟩ := hex
          rw [Finset.sum_eq_single ω₀]
          · rw [Set.indicator_of_mem hω₀]
          · intro ω _ hne
            have hnot : (Q, w) ∉ ΩQ ω ×ˢ ΩW ω :=
              fun h => Set.disjoint_left.mp (hdisj ω ω₀ hne) h hω₀
            exact Set.indicator_of_notMem hnot _
          · intro hnot; exact absurd (Finset.mem_univ ω₀) hnot
        · push Not at hex
          have h0 : ∀ ω : ι, (ΩQ ω ×ˢ ΩW ω).indicator (fun u => F_all u.1 u.2) (Q, w) = 0 :=
            fun ω => Set.indicator_of_notMem (hex ω) _
          simp_rw [h0, Finset.sum_const_zero]; exact zero_le
      -- Switch `(Q, w) ∈ O(2) × box 4 1 (2 * b)` to `(φ, v) ∈ [0, 2π] × closedBall 0 (8 * b + 1)`
      have hhaar_to_slab :
          ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), F_all Q w ∂volume ∂haarO 2 ≤
          ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ∫⁻ v in Metric.closedBall (0 : E 4) (8 * b + 1),
                ∫⁻ x' in {x' : Z 4 2 | ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
                    ρ {y : Z 4 2 | ‖y - x'‖ ≤ C_rad * (t / b_band) ∧ |slabDot φ v (y - x')| ≤ C_sl * t}},
                  ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot φ v (y - x')| ≤ C_en * b_band * D_k k} ∂ρ ∂volume ∂volume := by
        rw [kb_lintegral_haarO_two _ hFall_meas.lintegral_prod_right']
        have hbranch : ∀ (ε : Bool) (φ : ℝ),
            ∫⁻ w in box 4 1 (2 * b), F_all (kbRot2 ε φ) w ∂volume ≤
            ∫⁻ v in Metric.closedBall (0 : E 4) (8 * b + 1),
              ∫⁻ x' in {x' : Z 4 2 | ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
                  ρ {y : Z 4 2 | ‖y - x'‖ ≤ C_rad * (t / b_band) ∧ |slabDot φ v (y - x')| ≤ C_sl * t}},
                ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot φ v (y - x')| ≤ C_en * b_band * D_k k} ∂ρ ∂volume := fun ε φ => by
          have hsub_pre : box 4 1 (2 * b) ⊆ kbWRow ⁻¹' Metric.closedBall (0 : E 4) (8 * b + 1) := fun w hw => by
            rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
            exact (norm_kbWRow_le_of_mem_box hb.le hw).trans (by linarith)
          refine (lintegral_mono_set hsub_pre).trans ?_
          rw [← measurePreserving_kbWRow.setLIntegral_comp_preimage_emb kbWRowEquiv.measurableEmbedding
              (fun v => ∫⁻ x' in {x' : Z 4 2 | ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
                  ρ {y : Z 4 2 | ‖y - x'‖ ≤ C_rad * (t / b_band) ∧ |slabDot φ v (y - x')| ≤ C_sl * t}},
                ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot φ v (y - x')| ≤ C_en * b_band * D_k k} ∂ρ)
              (Metric.closedBall (0 : E 4) (8 * b + 1))]
          exact le_of_eq (setLIntegral_congr_fun (measurableSet_closedBall.preimage continuous_kbWRow.measurable)
            fun w _ => by dsimp only [F_all]; simp_rw [kbSlabProj_kbRot2])
        have hIco_le : ∀ ε : Bool,
            ∫⁻ φ in Set.Ico 0 (2 * Real.pi), ∫⁻ w in box 4 1 (2 * b), F_all (kbRot2 ε φ) w ∂volume ∂volume ≤
            ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ∫⁻ v in Metric.closedBall (0 : E 4) (8 * b + 1),
                ∫⁻ x' in {x' : Z 4 2 | ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
                    ρ {y : Z 4 2 | ‖y - x'‖ ≤ C_rad * (t / b_band) ∧ |slabDot φ v (y - x')| ≤ C_sl * t}},
                  ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot φ v (y - x')| ≤ C_en * b_band * D_k k} ∂ρ ∂volume ∂volume := fun ε =>
          (lintegral_mono (hbranch ε)).trans (lintegral_mono_set Set.Ico_subset_Icc_self)
        set R_int := ∫⁻ φ in Set.Icc (0 : ℝ) (2 * Real.pi),
              ∫⁻ v in Metric.closedBall (0 : E 4) (8 * b + 1),
                ∫⁻ x' in {x' : Z 4 2 | ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
                    ρ {y : Z 4 2 | ‖y - x'‖ ≤ C_rad * (t / b_band) ∧ |slabDot φ v (y - x')| ≤ C_sl * t}},
                  ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot φ v (y - x')| ≤ C_en * b_band * D_k k} ∂ρ ∂volume ∂volume
        have hconst_2 : ENNReal.ofReal (4 * Real.pi)⁻¹ * 2 = ENNReal.ofReal (2 * Real.pi)⁻¹ := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
        calc ENNReal.ofReal (4 * Real.pi)⁻¹ *
              ((∫⁻ φ in Set.Ico 0 (2 * Real.pi), ∫⁻ w in box 4 1 (2 * b), F_all (kbRot2 false φ) w ∂volume ∂volume) +
               (∫⁻ φ in Set.Ico 0 (2 * Real.pi), ∫⁻ w in box 4 1 (2 * b), F_all (kbRot2 true φ) w ∂volume ∂volume))
            ≤ ENNReal.ofReal (4 * Real.pi)⁻¹ * (R_int + R_int) :=
              mul_le_mul_of_nonneg_left (add_le_add (hIco_le false) (hIco_le true)) zero_le
          _ = ENNReal.ofReal (2 * Real.pi)⁻¹ * R_int := by
              rw [← two_mul, ← mul_assoc, hconst_2]
      calc ∑ ω : ι, ENNReal.ofReal (b_band ^ 5) * _
          ≤ ∑ ω : ι, ENNReal.ofReal c_box⁻¹ * ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, F_all Q w ∂volume ∂haarO 2 :=
            Finset.sum_le_sum fun ω _ => hbox_le ω
        _ = ENNReal.ofReal c_box⁻¹ * ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, F_all Q w ∂volume ∂haarO 2 := by
            rw [Finset.mul_sum]
        _ ≤ ENNReal.ofReal c_box⁻¹ * (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ENNReal.ofReal (C_lc * (ρ univ).toReal * (D_k k) ^ s * x ^ (3.98 : ℝ) * τ)) :=
            mul_le_mul_of_nonneg_left (hdisj_sum.trans (hhaar_to_slab.trans
              (mul_le_mul_of_nonneg_left (hlc ρ hsupp hfrost t b_band τ (D_k k) ht hbb hτ hx1 (hDk_pos k)) zero_le))) zero_le
        _ = ENNReal.ofReal (c_box⁻¹ * (2 * Real.pi)⁻¹ * C_lc * (ρ univ).toReal * (D_k k) ^ s * x ^ (3.98 : ℝ) * τ) := by
            have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hspatial_sum :
        ∑ ω : ι, ENNReal.ofReal (b_band ^ 5) *
          ∫⁻ x' in E_set ω, ∫⁻ y, ENNReal.ofReal (Real.exp (-c_dec *
            ((b_band * U) ^ 2 * ‖y - x'‖ ^ 2 + U ^ 2 * (slabDot (φ_c ω) (w_c ω) (y - x')) ^ 2))) ∂ρ ∂ρ ≤
        ∑' k : ℕ, ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
          ∑ ω : ι, ENNReal.ofReal (b_band ^ 5) *
            ∫⁻ x' in E_set ω, ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} ∂ρ := by
      have hterm_ω : ∀ ω : ι,
          ENNReal.ofReal (b_band ^ 5) *
            ∫⁻ x' in E_set ω, ∫⁻ y, ENNReal.ofReal (Real.exp (-c_dec *
              ((b_band * U) ^ 2 * ‖y - x'‖ ^ 2 + U ^ 2 * (slabDot (φ_c ω) (w_c ω) (y - x')) ^ 2))) ∂ρ ∂ρ ≤
          ∑' k : ℕ, ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
            (ENNReal.ofReal (b_band ^ 5) *
              ∫⁻ x' in E_set ω, ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} ∂ρ) := fun ω => by
        have hm_ind : ∀ k : ℕ, Measurable (fun p : Z 4 2 × Z 4 2 =>
            ({y : Z 4 2 | ‖y - p.1‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - p.1)| ≤ b_band * D_k k}).indicator (1 : Z 4 2 → ℝ≥0∞) p.2) := fun k => by
          have hsub : Continuous (fun p : Z 4 2 × Z 4 2 => p.2 - p.1) := continuous_snd.sub continuous_fst
          have hsd_c : Continuous (fun p : Z 4 2 × Z 4 2 => |slabDot (φ_c ω) (w_c ω) (p.2 - p.1)|) := by
            unfold slabDot
            exact ((continuous_const.inner (continuous_snd.comp hsub)).sub
              (continuous_const.inner (continuous_fst.comp hsub))).abs
          have hS : MeasurableSet {p : Z 4 2 × Z 4 2 |
              ‖p.2 - p.1‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (p.2 - p.1)| ≤ b_band * D_k k} :=
            (measurableSet_le hsub.norm.measurable measurable_const).inter
              (measurableSet_le hsd_c.measurable measurable_const)
          have heq : (fun p : Z 4 2 × Z 4 2 =>
              ({y : Z 4 2 | ‖y - p.1‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - p.1)| ≤ b_band * D_k k}).indicator (1 : Z 4 2 → ℝ≥0∞) p.2) =
              ({p : Z 4 2 × Z 4 2 | ‖p.2 - p.1‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (p.2 - p.1)| ≤ b_band * D_k k}).indicator 1 := by
            funext p; by_cases hp : ‖p.2 - p.1‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (p.2 - p.1)| ≤ b_band * D_k k
            · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ _ from hp)]; rfl
            · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ _ from hp)]
          rw [heq]; exact measurable_one.indicator hS
        have hstep_y : ∀ x' : Z 4 2,
            ∫⁻ y, ENNReal.ofReal (Real.exp (-c_dec *
              ((b_band * U) ^ 2 * ‖y - x'‖ ^ 2 + U ^ 2 * (slabDot (φ_c ω) (w_c ω) (y - x')) ^ 2))) ∂ρ ≤
            ∑' k : ℕ, ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
              ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} := fun x' => by
          calc _ ≤ ∫⁻ y, ∑' k : ℕ, ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
                  ({y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k}).indicator 1 y ∂ρ :=
                lintegral_mono (hgauss_dyadic (φ_c ω) (w_c ω) x')
            _ = ∑' k : ℕ, ∫⁻ y, ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
                  ({y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k}).indicator 1 y ∂ρ :=
                lintegral_tsum fun k => (measurable_const.mul (kb_meas_comp_prodMk (hm_ind k) measurable_const measurable_id)).aemeasurable
            _ = _ := by
                refine tsum_congr fun k => ?_
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                have hsub : Continuous (fun y : Z 4 2 => y - x') := continuous_id.sub continuous_const
                have hsd_c : Continuous (fun y : Z 4 2 => |slabDot (φ_c ω) (w_c ω) (y - x')|) := by
                  unfold slabDot
                  exact ((continuous_const.inner (continuous_snd.comp hsub)).sub
                    (continuous_const.inner (continuous_fst.comp hsub))).abs
                have hS_x : MeasurableSet {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} :=
                  (measurableSet_le hsub.norm.measurable measurable_const).inter
                    (measurableSet_le hsd_c.measurable measurable_const)
                exact lintegral_indicator_one hS_x
        calc ENNReal.ofReal (b_band ^ 5) * ∫⁻ x' in E_set ω, _ ∂ρ
            ≤ ENNReal.ofReal (b_band ^ 5) * ∫⁻ x' in E_set ω, ∑' k : ℕ,
                ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
                  ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} ∂ρ :=
              mul_le_mul_of_nonneg_left (lintegral_mono hstep_y) zero_le
          _ = ENNReal.ofReal (b_band ^ 5) * ∑' k : ℕ,
                ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
                  ∫⁻ x' in E_set ω, ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} ∂ρ := by
              congr 1
              have hm_ρ : ∀ k : ℕ, Measurable (fun x' : Z 4 2 =>
                  ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k}) := fun k => by
                have hsub : Continuous (fun p : Z 4 2 × Z 4 2 => p.2 - p.1) := continuous_snd.sub continuous_fst
                have hsd_c : Continuous (fun p : Z 4 2 × Z 4 2 => |slabDot (φ_c ω) (w_c ω) (p.2 - p.1)|) := by
                  unfold slabDot
                  exact ((continuous_const.inner (continuous_snd.comp hsub)).sub
                    (continuous_const.inner (continuous_fst.comp hsub))).abs
                have hS : MeasurableSet {p : Z 4 2 × Z 4 2 |
                    ‖p.2 - p.1‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (p.2 - p.1)| ≤ b_band * D_k k} :=
                  (measurableSet_le hsub.norm.measurable measurable_const).inter
                    (measurableSet_le hsd_c.measurable measurable_const)
                exact kb_measurable_slice_measure ρ hS
              have hm_k : ∀ k : ℕ, Measurable (fun x' : Z 4 2 =>
                  ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
                    ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k}) := fun k =>
                measurable_const.mul (hm_ρ k)
              rw [lintegral_tsum fun k => (hm_k k).aemeasurable]
              exact tsum_congr fun k => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = _ := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun k => by ring
      calc ∑ ω : ι, ENNReal.ofReal (b_band ^ 5) * _
          ≤ ∑ ω : ι, ∑' k : ℕ, ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
              (ENNReal.ofReal (b_band ^ 5) *
                ∫⁻ x' in E_set ω, ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} ∂ρ) :=
            Finset.sum_le_sum fun ω _ => hterm_ω ω
        _ = ∑' k : ℕ, ∑ ω : ι, ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
              (ENNReal.ofReal (b_band ^ 5) *
                ∫⁻ x' in E_set ω, ρ {y : Z 4 2 | ‖y - x'‖ ≤ D_k k ∧ |slabDot (φ_c ω) (w_c ω) (y - x')| ≤ b_band * D_k k} ∂ρ) :=
            kb_tsum_finset_sum _ _
        _ = _ := tsum_congr fun k => by rw [Finset.mul_sum]
    calc ENNReal.ofReal (4 * C_gauss * U ^ 2) * ∑ ω : ι, ENNReal.ofReal (b_band ^ 5) * _
        ≤ ENNReal.ofReal (4 * C_gauss * U ^ 2) *
            ∑' k : ℕ, ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
              ENNReal.ofReal (c_box⁻¹ * (2 * Real.pi)⁻¹ * C_lc * (ρ univ).toReal * (D_k k) ^ s * x ^ (3.98 : ℝ) * τ) :=
          mul_le_mul_of_nonneg_left (hspatial_sum.trans (ENNReal.tsum_le_tsum fun k =>
            mul_le_mul_of_nonneg_left (hk_bound k) zero_le)) zero_le
      _ = ENNReal.ofReal (C_shell * (ρ univ).toReal * b_band ^ (-s) * U ^ (2 - s) * x ^ (3.98 : ℝ) * τ) := by
          have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
          have hterm_k : ∀ k : ℕ,
              ENNReal.ofReal (Real.exp c_dec * Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k)) *
                ENNReal.ofReal (c_box⁻¹ * (2 * Real.pi)⁻¹ * C_lc * (ρ univ).toReal * (D_k k) ^ s * x ^ (3.98 : ℝ) * τ) =
              ENNReal.ofReal (Real.exp c_dec * c_box⁻¹ * (2 * Real.pi)⁻¹ * C_lc *
                (ρ univ).toReal * b_band ^ (-s) * U ^ (-s) * x ^ (3.98 : ℝ) * τ) *
                ENNReal.ofReal (Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ s) := fun k => by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hDks : (D_k k) ^ s = ((2 : ℝ) ^ k) ^ s * b_band ^ (-s) * U ^ (-s) := by
              dsimp only [D_k]
              rw [Real.div_rpow (by positivity) (by positivity),
                Real.mul_rpow hbb.le hU.le, div_eq_mul_inv, mul_inv,
                ← Real.rpow_neg hbb.le, ← Real.rpow_neg hU.le]
              ring
            rw [hDks]; ring
          simp_rw [hterm_k, ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_k]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hU2s : U ^ 2 * U ^ (-s) = U ^ (2 - s) := by
            rw [← Real.rpow_natCast U 2, ← Real.rpow_add hU, Nat.cast_ofNat, sub_eq_add_neg]
          dsimp only [C_shell, S_k]
          calc 4 * C_gauss * U ^ 2 *
                (Real.exp c_dec * c_box⁻¹ * (2 * Real.pi)⁻¹ * C_lc *
                  (ρ univ).toReal * b_band ^ (-s) * U ^ (-s) * x ^ (3.98 : ℝ) * τ) *
                (∑' k : ℕ, Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ s)
              = (4 * C_gauss * Real.exp c_dec * c_box⁻¹ * (2 * Real.pi)⁻¹ * C_lc *
                  (∑' k : ℕ, Real.exp (-(c_dec / 4) * (4 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ s)) *
                (ρ univ).toReal * b_band ^ (-s) * (U ^ 2 * U ^ (-s)) * x ^ (3.98 : ℝ) * τ := by ring
            _ = _ := by rw [hU2s]
  -- Step 2: Dyadic frequency decomposition `{L_cut < |ξ|} = ⋃ j, {2^j L_cut < |ξ| ≤ 2^(j+1) L_cut}`
  let U_j (j : ℕ) : ℝ := (2 : ℝ) ^ j * L_cut
  have hUj_pos : ∀ j : ℕ, 0 < U_j j := fun j => by dsimp only [U_j]; positivity
  have hdyadic_split : ∀ (ω : ι) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1),
      (∫⁻ ξ in {ξ : ℝ | L_cut < |ξ|},
        ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ) ≤
      ENNReal.ofReal S_q * ∑' j : ℕ, ENNReal.ofReal (r_q ^ j)⁻¹ *
        (∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
          ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ) := fun ω Q w => by
    let a (j : ℕ) : ℝ≥0∞ := ∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
      ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume
    have hcov : {ξ : ℝ | L_cut < |ξ|} ⊆ ⋃ j : ℕ, {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j} := fun ξ hξ => by
      have hex : ∃ m : ℕ, |ξ| ≤ (2 : ℝ) ^ m * L_cut := by
        obtain ⟨m, hm⟩ := exists_nat_gt (|ξ| / L_cut)
        have h1 := (div_lt_iff₀ hLcut).mp hm
        exact ⟨m, by nlinarith [kb_nat_le_two_pow m]⟩
      let m := Nat.find hex
      have hm_le : |ξ| ≤ (2 : ℝ) ^ m * L_cut := Nat.find_spec hex
      have hm_ne : m ≠ 0 := by intro hm0; rw [hm0, pow_zero, one_mul] at hm_le; linarith [Set.mem_setOf.mp hξ]
      have hm_gt : (2 : ℝ) ^ (m - 1) * L_cut < |ξ| := by
        have := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) Nat.one_pos)
        linarith
      refine Set.mem_iUnion.mpr ⟨m - 1, hm_gt, ?_⟩
      dsimp only [U_j]
      have hpow : 2 * ((2 : ℝ) ^ (m - 1) * L_cut) = (2 : ℝ) ^ m * L_cut := by
        cases hm_eq : m with
        | zero => exact absurd hm_eq hm_ne
        | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
      linarith
    have hle_tsum : ∫⁻ ξ in {ξ : ℝ | L_cut < |ξ|},
        ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume ≤ ∑' j : ℕ, a j :=
      (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
    -- Weighted Cauchy-Schwarz on `ℕ`: `(∑' j, a j)^2 ≤ (∑' j, r_q^j) * (∑' j, (r_q^j)⁻¹ * (a j)^2)`
    have hCS_nat : (∑' j : ℕ, a j) ^ (2 : ℕ) ≤
        ENNReal.ofReal S_q * ∑' j : ℕ, ENNReal.ofReal (r_q ^ j)⁻¹ * (a j) ^ (2 : ℕ) := by
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℕ)
        Real.HolderConjugate.two_two
        (f := fun j : ℕ => ENNReal.ofReal (r_q ^ j) ^ ((1 : ℝ) / 2))
        (g := fun j : ℕ => ENNReal.ofReal (r_q ^ j)⁻¹ ^ ((1 : ℝ) / 2) * a j)
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
      have hprod : ∀ j : ℕ, ENNReal.ofReal (r_q ^ j) ^ ((1 : ℝ) / 2) *
          (ENNReal.ofReal (r_q ^ j)⁻¹ ^ ((1 : ℝ) / 2) * a j) = a j := fun j => by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.ofReal_mul (pow_nonneg hrq_pos.le j),
          mul_inv_cancel₀ (pow_pos hrq_pos j).ne', ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
      simp_rw [Pi.mul_apply, hprod, lintegral_count] at hholder
      have hsq : (∑' j : ℕ, a j) ^ (2 : ℝ) ≤
          ((∑' j : ℕ, (ENNReal.ofReal (r_q ^ j) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
           (∑' j : ℕ, (ENNReal.ofReal (r_q ^ j)⁻¹ ^ ((1 : ℝ) / 2) * a j) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hholder (by norm_num)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
      have hgeom : ∑' j : ℕ, ENNReal.ofReal (r_q ^ j) = ENNReal.ofReal S_q := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hrq_pos.le j)
          (summable_geometric_of_lt_one hrq_pos.le hrq_lt1), tsum_geometric_of_lt_one hrq_pos.le hrq_lt1]
      have hsimp1 : ∀ j : ℕ, (ENNReal.ofReal (r_q ^ j) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = ENNReal.ofReal (r_q ^ j) := fun j => by
        rw [← ENNReal.rpow_mul]; norm_num
      have hsimp2 : ∀ j : ℕ, (ENNReal.ofReal (r_q ^ j)⁻¹ ^ ((1 : ℝ) / 2) * a j) ^ (2 : ℝ) =
          ENNReal.ofReal (r_q ^ j)⁻¹ * (a j) ^ (2 : ℕ) := fun j => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
      simp_rw [hsimp1, hsimp2, hgeom] at hsq
      norm_num at hsq
      exact hsq
    exact (pow_le_pow_left' hle_tsum 2).trans hCS_nat
  -- Step 3: Sum over `ω` and swap `∑' j` outside `∑ ω ∫⁻ Q ∫⁻ w`
  have hm_a : ∀ (ω : ι) (j : ℕ), Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 =>
      (∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
        ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj u.1 u.2)) ξ‖ ∂volume) ^ (2 : ℕ)) := fun ω j => by
    have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
    have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) :=
      (⟨rfl⟩ : Topology.IsInducing
        (Subtype.val : Matrix.orthogonalGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).secondCountableTopology
    have : SecondCountableTopology (Mat 4 1) :=
      inferInstanceAs (SecondCountableTopology (Fin 1 → Fin 4 → ℝ))
    set μ := ρ.restrict (E_set ω)
    have hcf_cont : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × ℝ =>
        ∫ z, Complex.exp (((kbSlabProj p.1.1 p.1.2 z * p.2 : ℝ) : ℂ) * Complex.I) ∂μ) := by
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · intro p
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_kbSlabProj_z p.1.1 p.1.2).mul continuous_const)).mul continuous_const)).aestronglyMeasurable
      · intro p; filter_upwards with z; rw [Complex.norm_exp_ofReal_mul_I]
      · filter_upwards with z
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((kb_cont_comp_prodMk continuous_kbSlabProj continuous_fst continuous_const).mul continuous_snd)).mul continuous_const)
    have heq_cf : ∀ (u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) (ξ : ℝ),
        charFun (μ.map (kbSlabProj u.1 u.2)) ξ =
        ∫ z, Complex.exp (((kbSlabProj u.1 u.2 z * ξ : ℝ) : ℂ) * Complex.I) ∂μ := fun u ξ => by
      have hc : Continuous (fun x : ℝ => Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
      rw [charFun_apply, integral_map (continuous_kbSlabProj_z u.1 u.2).measurable.aemeasurable hc.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z => by simp [RCLike.inner_apply, mul_comm])
    have hm1 : Measurable (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × ℝ =>
        ENNReal.ofReal ‖charFun (μ.map (kbSlabProj p.1.1 p.1.2)) p.2‖) := by
      have : (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × ℝ =>
          ENNReal.ofReal ‖charFun (μ.map (kbSlabProj p.1.1 p.1.2)) p.2‖) =
          fun p => ENNReal.ofReal ‖∫ z, Complex.exp (((kbSlabProj p.1.1 p.1.2 z * p.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ :=
        funext fun p => congrArg (fun z => ENNReal.ofReal ‖z‖) (heq_cf p.1 p.2)
      rw [this]; exact (ENNReal.continuous_ofReal.comp hcf_cont.norm).measurable
    exact (hm1.lintegral_prod_right').pow_const 2
  calc ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
          (∫⁻ ξ in {ξ : ℝ | L_cut < |ξ|},
            ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
          ∂volume ∂haarO 2
      ≤ ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
          ENNReal.ofReal S_q * ∑' j : ℕ, ENNReal.ofReal (r_q ^ j)⁻¹ *
            (∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
              ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
          ∂volume ∂haarO 2 :=
        Finset.sum_le_sum fun ω _ => lintegral_mono fun Q => lintegral_mono fun w => hdyadic_split ω Q w
    _ = ENNReal.ofReal S_q * ∑' j : ℕ, ENNReal.ofReal (r_q ^ j)⁻¹ *
          ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
            (∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
              ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
            ∂volume ∂haarO 2 := by
        have hstep_ω : ∀ ω : ι,
            ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, ENNReal.ofReal S_q * ∑' j : ℕ, ENNReal.ofReal (r_q ^ j)⁻¹ *
              (∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
                ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
              ∂volume ∂haarO 2 =
            ENNReal.ofReal S_q * ∑' j : ℕ, ENNReal.ofReal (r_q ^ j)⁻¹ *
              ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
                (∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
                  ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
                ∂volume ∂haarO 2 := fun ω => by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have hin : ∀ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
              ∫⁻ w in ΩW ω, ∑' j : ℕ, ENNReal.ofReal (r_q ^ j)⁻¹ *
                (∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
                  ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
                ∂volume =
              ∑' j : ℕ, ENNReal.ofReal (r_q ^ j)⁻¹ * ∫⁻ w in ΩW ω,
                (∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
                  ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
                ∂volume := fun Q => by
            have hmw : ∀ j : ℕ, Measurable (fun w : Mat 4 1 =>
                ENNReal.ofReal (r_q ^ j)⁻¹ *
                  (∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
                    ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)) := fun j =>
              measurable_const.mul (kb_meas_comp_prodMk (hm_a ω j) measurable_const measurable_id)
            rw [lintegral_tsum fun j => (hmw j).aemeasurable]
            exact tsum_congr fun j => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          simp_rw [hin]
          have hmQ : ∀ j : ℕ, Measurable (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ =>
              ENNReal.ofReal (r_q ^ j)⁻¹ * ∫⁻ w in ΩW ω,
                (∫⁻ ξ in {ξ : ℝ | U_j j < |ξ| ∧ |ξ| ≤ 2 * U_j j},
                  ENNReal.ofReal ‖charFun ((ρ.restrict (E_set ω)).map (kbSlabProj Q w)) ξ‖ ∂volume) ^ (2 : ℕ)
                ∂volume) := fun j =>
            measurable_const.mul (hm_a ω j).lintegral_prod_right'
          rw [lintegral_tsum fun j => (hmQ j).aemeasurable]
          exact tsum_congr fun j => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        simp_rw [hstep_ω, ← Finset.mul_sum]
        congr 1
        rw [kb_tsum_finset_sum _ _]
        exact tsum_congr fun j => by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal S_q * ∑' j : ℕ, ENNReal.ofReal (r_q ^ j)⁻¹ *
          ENNReal.ofReal (C_shell * (ρ univ).toReal * b_band ^ (-s) * (U_j j) ^ (2 - s) * x ^ (3.98 : ℝ) * τ) :=
        mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum fun j =>
          mul_le_mul_of_nonneg_left (hshell_bound (U_j j) (hUj_pos j)) zero_le) zero_le
    _ = ENNReal.ofReal (C_tot * (ρ univ).toReal * b_band ^ (-s) * L_cut ^ (2 - s) * x ^ (3.98 : ℝ) * τ) := by
        have hm_nn : 0 ≤ (ρ univ).toReal := ENNReal.toReal_nonneg
        have hterm_j : ∀ j : ℕ,
            ENNReal.ofReal (r_q ^ j)⁻¹ *
              ENNReal.ofReal (C_shell * (ρ univ).toReal * b_band ^ (-s) * (U_j j) ^ (2 - s) * x ^ (3.98 : ℝ) * τ) =
            ENNReal.ofReal (C_shell * (ρ univ).toReal * b_band ^ (-s) * L_cut ^ (2 - s) * x ^ (3.98 : ℝ) * τ) *
              ENNReal.ofReal (r_j ^ j) := fun j => by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (r_q ^ j)⁻¹ * (U_j j) ^ (2 - s) = L_cut ^ (2 - s) * r_j ^ j := by
            dsimp only [U_j, r_q, r_j]
            rw [Real.mul_rpow (by positivity) hLcut.le]
            have h1 : (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j)⁻¹ * ((2 : ℝ) ^ j) ^ (2 - s) =
                ((2 : ℝ) ^ (5 / 2 - s)) ^ j := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) j,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_natCast (2 : ℝ) j,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 - s)) j,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
            calc (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j)⁻¹ * (((2 : ℝ) ^ j) ^ (2 - s) * L_cut ^ (2 - s))
                = L_cut ^ (2 - s) * ((((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j)⁻¹ * ((2 : ℝ) ^ j) ^ (2 - s)) := by ring
              _ = L_cut ^ (2 - s) * ((2 : ℝ) ^ (5 / 2 - s)) ^ j := by rw [h1]
          calc (r_q ^ j)⁻¹ * (C_shell * (ρ univ).toReal * b_band ^ (-s) * (U_j j) ^ (2 - s) * x ^ (3.98 : ℝ) * τ)
              = C_shell * (ρ univ).toReal * b_band ^ (-s) * ((r_q ^ j)⁻¹ * (U_j j) ^ (2 - s)) * x ^ (3.98 : ℝ) * τ := by ring
            _ = C_shell * (ρ univ).toReal * b_band ^ (-s) * (L_cut ^ (2 - s) * r_j ^ j) * x ^ (3.98 : ℝ) * τ := by rw [hpow]
            _ = _ := by ring
        simp_rw [hterm_j, ENNReal.tsum_mul_left,
          ← ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg hrj_pos.le j)
            (summable_geometric_of_lt_one hrj_pos.le hrj_lt1),
          tsum_geometric_of_lt_one hrj_pos.le hrj_lt1]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C_tot, S_j]; ring

/-! ### Section 6: Theorem 1 — Keeping-the-bin bound `(kakang:alt)` -/

/-- Theorem 1 (`(kakang:alt)`): Keeping-the-bin low/high frequency bound at cutoff `L_cut > 0`. -/
theorem keeping_bin_alt_bound {R b K s C_list C_dom c_lo C_rad C_sl C_diam c_box : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hClist : 0 < C_list) (hCdom : 0 < C_dom)
    (hcl : 0 < c_lo) (hCrad : 1 ≤ C_rad) (hCsl : 1 ≤ C_sl)
    (hCdiam : 1 ≤ C_diam) (hcbox : 0 < c_box)
    (hSlab : KBHasRescaledSlab398 (8 * b + 1) K s)
    (hUnion : KBHasRescaledUnion277 b K s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ],
        ρ (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0 →
        Frost ρ s K → (ρ univ).toReal ≤ K →
        ∀ (t σ_exp L_list H b_band τ L_cut : ℝ),
          0 < t → t < 1 / 2 → 0 ≤ σ_exp →
          0 < L_list → L_list ≤ 1 →
          0 < H → H ≤ 1 →
          0 < b_band → b_band ≤ 2 →
          0 < τ → b_band / τ ≤ 1 → 0 < L_cut →
          ∀ (S : Set (Mat 4 2)) (p : ℝ)
            (Qual : Mat 4 2 → Set (Matrix.orthogonalGroup (Fin 2) ℝ))
            (Listed : Matrix.orthogonalGroup (Fin 2) ℝ → Mat 4 1 → Set ℤ),
            MeasurableSet S → S ⊆ box 4 2 b →
            0 < p → p ≤ 1 →
            ENNReal.ofReal p * volume S ≤ ENNReal.ofReal ((ρ univ).toReal * t ^ σ_exp) →
            MeasurableSet {u : Mat 4 2 × Matrix.orthogonalGroup (Fin 2) ℝ | u.2 ∈ Qual u.1} →
            (∀ A ∈ S, haarO 2 (Qual A) ≤ ENNReal.ofReal H) →
            (∀ Q w, ((Listed Q w).ncard : ℝ) ≤ C_list * L_list⁻¹) →
            (∀ (G : Matrix.orthogonalGroup (Fin 2) ℝ → Mat 4 1 → ℝ≥0∞),
              Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 => G u.1 u.2) →
              ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), ((Listed Q w).ncard : ℝ≥0∞) * G Q w ∂volume ∂haarO 2 ≤
                ENNReal.ofReal (C_dom * L_list⁻¹) *
                  ∫⁻ A in S, ENNReal.ofReal p * ∫⁻ Q in Qual A, G Q (kbTailRow Q A) ∂haarO 2 ∂volume) →
            ∀ {ι : Type*} [Fintype ι]
              (ΩQ : ι → Set (Matrix.orthogonalGroup (Fin 2) ℝ))
              (ΩW : ι → Set (Mat 4 1))
              (E : ι → Set (Z 4 2))
              (φ_c : ι → ℝ) (w_c : ι → KPlane.E 4),
              (∀ ω, MeasurableSet (ΩQ ω)) →
              (∀ ω, MeasurableSet (ΩW ω)) →
              (∀ ω, MeasurableSet (E ω)) →
              (∀ ω, ΩW ω ⊆ box 4 1 (2 * b)) →
              (∀ ω₁ ω₂, ω₁ ≠ ω₂ → Disjoint (ΩQ ω₁ ×ˢ ΩW ω₁) (ΩQ ω₂ ×ˢ ΩW ω₂)) →
              (∀ ω, ‖w_c ω‖ ≤ 4 * b) →
              (∀ ω Q, Q ∈ ΩQ ω → ‖kbRow1 Q - unitDir2 (φ_c ω)‖ ≤ C_diam * b_band) →
              (∀ ω w, w ∈ ΩW ω → ‖kbWRow w - w_c ω‖ ≤ C_diam * b_band) →
              (∀ ω, ENNReal.ofReal (c_box * b_band ^ 5) ≤ haarO 2 (ΩQ ω) * volume (ΩW ω)) →
              (∀ ω Q w, Q ∈ ΩQ ω → w ∈ ΩW ω → ∀ x ∈ E ω,
                ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
                  ρ {y : Z 4 2 | ‖y - x‖ ≤ C_rad * (t / b_band) ∧
                    |kbSlabProj Q w (y - x)| ≤ C_sl * t}) →
              let x := b_band / τ
              let m := (ρ univ).toReal
              let n := m * t ^ σ_exp
              ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
                ((Listed Q w).ncard : ℝ≥0∞) * kbProjSup t (ρ.restrict (E ω)) Q w ∂volume ∂haarO 2 ≤
              ENNReal.ofReal (C * L_list⁻¹ *
                (H * L_cut * m * x ^ (2.77 : ℝ) +
                  Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
                    Real.sqrt (x ^ (3.98 : ℝ) * τ * m * n))) := by
  obtain ⟨C_u, hCu_pos, hunion⟩ := kb_localized_union_tail (R := R) (b := b) (K := K) (s := s) hb hs_lo hs_hi hUnion
  obtain ⟨C_hi, hChi_pos, hhi⟩ := kb_high_freq_sq_sum_bound (R := R) (b := b) (K := K) (s := s)
    (c_lo := c_lo) (C_rad := C_rad) (C_sl := C_sl) (C_diam := C_diam) (c_box := c_box)
    hb hs_lo hs_hi hcl hCrad hCsl hCdiam hcbox hSlab
  set c_1 : ℝ := c_lo / (C_rad ^ (s - 1) * C_sl)
  have hc1_pos : 0 < c_1 := by positivity
  set C_lo_const : ℝ := C_dom * C_u * c_1 ^ (-(2.77 : ℝ))
  set C_hi_const : ℝ := (1 / 2) * Real.sqrt (C_list * C_dom * C_hi)
  set C_tot : ℝ := max C_lo_const C_hi_const
  refine ⟨C_tot, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro ρ _ hsupp hfrost _hmK t σ_exp L_list H b_band τ L_cut
    ht _ht2 _hσ hLlist _hLlist1 hH _hH1 hbb hbb2 hτ hx1 hLcut
    S p Qual Listed hS hSsub hp hp1 hvolS _hQual_meas hQual_bd hList_bd hDom
    ι _ ΩQ ΩW E φ_c w_c hΩQ hΩW hE hWsub hdisj hwc hdiamQ hdiamW hvol_lo hE_lo
    x m n
  have hl : 0 < t / b_band := div_pos ht hbb
  have hx_pos : 0 < x := div_pos hbb hτ
  have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
  have hn_nn : 0 ≤ n := mul_nonneg hm_nn (Real.rpow_nonneg ht.le _)
  -- Handle `ρ univ = 0` separately (then `ρ = 0`, so every `kbProjSup = 0`)
  by_cases hρ0 : ρ univ = 0
  · have hzero : ∀ ω Q w, kbProjSup t (ρ.restrict (E ω)) Q w = 0 := fun ω Q w => by
      unfold kbProjSup
      have hμ0 : ρ.restrict (E ω) = 0 :=
        Measure.measure_univ_eq_zero.mp (le_antisymm ((Measure.restrict_le_self _).trans hρ0.le) zero_le)
      simp [hμ0]
    simp_rw [hzero, mul_zero, lintegral_zero, Finset.sum_const_zero]
    exact zero_le
  have hm_pos : 0 < m := ENNReal.toReal_pos hρ0 (measure_ne_top ρ univ)
  have hn_pos : 0 < n := mul_pos hm_pos (Real.rpow_pos_of_pos ht _)
  -- Set AM-GM balancing parameter `α > 0`
  set A_bd : ℝ := C_dom * L_list⁻¹ * H * n
  set B_bd : ℝ := C_hi * m * b_band ^ (-s) * L_cut ^ (2 - s) * x ^ (3.98 : ℝ) * τ
  set M_bd : ℝ := C_list * L_list⁻¹
  have hA_pos : 0 < A_bd := by positivity
  have hB_pos : 0 < B_bd := by positivity
  have hM_pos : 0 < M_bd := by positivity
  set α : ℝ := Real.sqrt (M_bd * B_bd / A_bd)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  -- Measurability of high-frequency integrand `g_ω(Q, w)`
  let g_hi (ω : ι) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) : ℝ≥0∞ :=
    ∫⁻ ξ in {ξ : ℝ | L_cut < |ξ|},
      ENNReal.ofReal ‖charFun ((ρ.restrict (E ω)).map (kbSlabProj Q w)) ξ‖ ∂volume
  have hghi_meas : ∀ ω : ι, Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 => g_hi ω u.1 u.2) := fun ω => by
    have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
    have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) :=
      (⟨rfl⟩ : Topology.IsInducing
        (Subtype.val : Matrix.orthogonalGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).secondCountableTopology
    have : SecondCountableTopology (Mat 4 1) :=
      inferInstanceAs (SecondCountableTopology (Fin 1 → Fin 4 → ℝ))
    set μ := ρ.restrict (E ω)
    have hcf_cont : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × ℝ =>
        ∫ z, Complex.exp (((kbSlabProj p.1.1 p.1.2 z * p.2 : ℝ) : ℂ) * Complex.I) ∂μ) := by
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · intro p
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_kbSlabProj_z p.1.1 p.1.2).mul continuous_const)).mul continuous_const)).aestronglyMeasurable
      · intro p; filter_upwards with z; rw [Complex.norm_exp_ofReal_mul_I]
      · filter_upwards with z
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((kb_cont_comp_prodMk continuous_kbSlabProj continuous_fst continuous_const).mul continuous_snd)).mul continuous_const)
    have heq_cf : ∀ (u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) (ξ : ℝ),
        charFun (μ.map (kbSlabProj u.1 u.2)) ξ =
        ∫ z, Complex.exp (((kbSlabProj u.1 u.2 z * ξ : ℝ) : ℂ) * Complex.I) ∂μ := fun u ξ => by
      have hc : Continuous (fun x : ℝ => Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
      rw [charFun_apply, integral_map (continuous_kbSlabProj_z u.1 u.2).measurable.aemeasurable hc.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z => by simp [RCLike.inner_apply, mul_comm])
    have hm1 : Measurable (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × ℝ =>
        ENNReal.ofReal ‖charFun (μ.map (kbSlabProj p.1.1 p.1.2)) p.2‖) := by
      have : (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × ℝ =>
          ENNReal.ofReal ‖charFun (μ.map (kbSlabProj p.1.1 p.1.2)) p.2‖) =
          fun p => ENNReal.ofReal ‖∫ z, Complex.exp (((kbSlabProj p.1.1 p.1.2 z * p.2 : ℝ) : ℂ) * Complex.I) ∂μ‖ :=
        funext fun p => congrArg (fun z => ENNReal.ofReal ‖z‖) (heq_cf p.1 p.2)
      rw [this]; exact (ENNReal.continuous_ofReal.comp hcf_cont.norm).measurable
    exact hm1.lintegral_prod_right'
  -- Pointwise AM-GM bound (zero measurability of `Listed` needed!):
  -- `a * (L_cut * ρ(E ω) + (1/2) * g) ≤ a * (L_cut * ρ(E ω) + (α / 4)) + (M_bd / (4 * α)) * g^2`
  have hpt_amgm : ∀ (ω : ι) (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1),
      ((Listed Q w).ncard : ℝ≥0∞) * kbProjSup t (ρ.restrict (E ω)) Q w ≤
      ((Listed Q w).ncard : ℝ≥0∞) * (ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) +
      ENNReal.ofReal (M_bd / (4 * α)) * (g_hi ω Q w) ^ (2 : ℕ) := fun ω Q w => by
    have hproj := kbProjSup_le_low_add_high ht hLcut (ρ.restrict (E ω)) Q w
    rw [Measure.restrict_apply_univ] at hproj
    refine (mul_le_mul_of_nonneg_left hproj zero_le).trans ?_
    rw [mul_add]
    have ha_le : ((Listed Q w).ncard : ℝ≥0∞) ≤ ENNReal.ofReal M_bd := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (hList_bd Q w)
    have hamgm : ((Listed Q w).ncard : ℝ≥0∞) * (ENNReal.ofReal (1 / 2) * g_hi ω Q w) ≤
        ((Listed Q w).ncard : ℝ≥0∞) * ENNReal.ofReal (α / 4) +
        ENNReal.ofReal (M_bd / (4 * α)) * (g_hi ω Q w) ^ (2 : ℕ) := by
      by_cases hg_top : g_hi ω Q w = ⊤
      · have hMtop : ENNReal.ofReal (M_bd / (4 * α)) * ⊤ = ⊤ :=
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        rw [hg_top, ENNReal.top_pow (by norm_num), hMtop, add_top]
        exact le_top
      · set g_r : ℝ := (g_hi ω Q w).toReal
        set a_r : ℝ := ((Listed Q w).ncard : ℝ)
        have hg_nn : 0 ≤ g_r := ENNReal.toReal_nonneg
        have ha_nn : 0 ≤ a_r := Nat.cast_nonneg _
        have ha_r_le : a_r ≤ M_bd := hList_bd Q w
        rw [← ENNReal.ofReal_toReal hg_top, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul ha_nn,
          ← ENNReal.ofReal_mul ha_nn, sq, ← ENNReal.ofReal_mul hg_nn,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : (1 / 2) * g_r ≤ α / 4 + (1 / (4 * α)) * (g_r * g_r) := by
          have h2 : 0 ≤ (α - g_r) ^ 2 / (4 * α) := div_nonneg (sq_nonneg _) (by positivity)
          have h3 : (α - g_r) ^ 2 / (4 * α) = α / 4 + 1 / (4 * α) * (g_r * g_r) - (1 / 2) * g_r := by
            field_simp [hα_pos.ne']; ring
          linarith
        have h2 : a_r * ((1 / 2) * g_r) ≤ a_r * (α / 4) + a_r * (1 / (4 * α) * (g_r * g_r)) := by
          have := mul_le_mul_of_nonneg_left h1 ha_nn; linarith
        have h3 : a_r * (1 / (4 * α) * (g_r * g_r)) ≤ M_bd / (4 * α) * (g_r * g_r) := by
          have : a_r * (1 / (4 * α)) ≤ M_bd * (1 / (4 * α)) := mul_le_mul_of_nonneg_right ha_r_le (by positivity)
          have h4 := mul_le_mul_of_nonneg_right this (mul_nonneg hg_nn hg_nn)
          have h5 : M_bd * (1 / (4 * α)) = M_bd / (4 * α) := mul_one_div _ _
          have h6 : a_r * (1 / (4 * α) * (g_r * g_r)) = a_r * (1 / (4 * α)) * (g_r * g_r) := by ring
          rw [h5, ← h6] at h4
          exact h4
        linarith
    calc ((Listed Q w).ncard : ℝ≥0∞) * (ENNReal.ofReal L_cut * ρ (E ω)) +
          ((Listed Q w).ncard : ℝ≥0∞) * (ENNReal.ofReal (1 / 2) * g_hi ω Q w)
        ≤ ((Listed Q w).ncard : ℝ≥0∞) * (ENNReal.ofReal L_cut * ρ (E ω)) +
          (((Listed Q w).ncard : ℝ≥0∞) * ENNReal.ofReal (α / 4) +
            ENNReal.ofReal (M_bd / (4 * α)) * (g_hi ω Q w) ^ (2 : ℕ)) := add_le_add le_rfl hamgm
      _ = ((Listed Q w).ncard : ℝ≥0∞) * (ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) +
            ENNReal.ofReal (M_bd / (4 * α)) * (g_hi ω Q w) ^ (2 : ℕ) := by rw [mul_add, add_assoc]
  -- Split the double integral using `lintegral_add_right` (ONLY the second term needs measurability!)
  have hsplit_sum :
      ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
        ((Listed Q w).ncard : ℝ≥0∞) * kbProjSup t (ρ.restrict (E ω)) Q w ∂volume ∂haarO 2 ≤
      (∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
        ((Listed Q w).ncard : ℝ≥0∞) * (ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) ∂volume ∂haarO 2) +
      ENNReal.ofReal (M_bd / (4 * α)) *
        ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, (g_hi ω Q w) ^ (2 : ℕ) ∂volume ∂haarO 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hm_g2 : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 =>
        ENNReal.ofReal (M_bd / (4 * α)) * (g_hi ω u.1 u.2) ^ (2 : ℕ)) :=
      measurable_const.mul ((hghi_meas ω).pow_const 2)
    calc ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
            ((Listed Q w).ncard : ℝ≥0∞) * kbProjSup t (ρ.restrict (E ω)) Q w ∂volume ∂haarO 2
        ≤ ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
            (((Listed Q w).ncard : ℝ≥0∞) * (ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) +
             ENNReal.ofReal (M_bd / (4 * α)) * (g_hi ω Q w) ^ (2 : ℕ)) ∂volume ∂haarO 2 :=
          lintegral_mono fun Q => lintegral_mono fun w => hpt_amgm ω Q w
      _ = ∫⁻ Q in ΩQ ω,
            ((∫⁻ w in ΩW ω, ((Listed Q w).ncard : ℝ≥0∞) *
                (ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) ∂volume) +
             (∫⁻ w in ΩW ω, ENNReal.ofReal (M_bd / (4 * α)) * (g_hi ω Q w) ^ (2 : ℕ) ∂volume)) ∂haarO 2 :=
          lintegral_congr fun Q => lintegral_add_right _ (kb_meas_comp_prodMk hm_g2 measurable_const measurable_id)
      _ = (∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, ((Listed Q w).ncard : ℝ≥0∞) *
              (ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) ∂volume ∂haarO 2) +
          (∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω, ENNReal.ofReal (M_bd / (4 * α)) * (g_hi ω Q w) ^ (2 : ℕ) ∂volume ∂haarO 2) :=
          lintegral_add_right _ hm_g2.lintegral_prod_right'
      _ = _ := by
          congr 1; simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Bound the first sum using `hDom` with `G_lo(Q, w) = ∑ ω, 1_{ΩQ ω × ΩW ω}(Q, w) * (L_cut * ρ(E ω) + α / 4)`
  let G_lo (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (w : Mat 4 1) : ℝ≥0∞ :=
    ∑ ω : ι, (ΩQ ω ×ˢ ΩW ω).indicator (fun _ => ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) (Q, w)
  have hGlo_meas : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 => G_lo u.1 u.2) :=
    Finset.measurable_sum _ fun ω _ => measurable_const.indicator ((hΩQ ω).prod (hΩW ω))
  have hbox_w_meas : MeasurableSet (box 4 1 (2 * b)) := by
    unfold box
    have heq : {w : Mat 4 1 | ∀ i j, |w i j| ≤ 2 * b} =
        ⋂ i : Fin 1, ⋂ j : Fin 4, {w : Mat 4 1 | |w i j| ≤ 2 * b} := by ext w; simp
    rw [heq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    have hwij : Continuous (fun w : Mat 4 1 => w i j) := (continuous_apply j).comp (continuous_apply i)
    exact measurableSet_le hwij.abs.measurable measurable_const
  -- Relate the sum over `ω` to `∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), ncard * G_lo`
  have hfirst_le_dom :
      ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
        ((Listed Q w).ncard : ℝ≥0∞) * (ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) ∂volume ∂haarO 2 ≤
      ENNReal.ofReal (C_dom * L_list⁻¹) *
        ∫⁻ A in S, ENNReal.ofReal p * ∫⁻ Q in Qual A, G_lo Q (kbTailRow Q A) ∂haarO 2 ∂volume := by
    have hind_eq : ∀ ω : ι,
        ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
          ((Listed Q w).ncard : ℝ≥0∞) * (ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) ∂volume ∂haarO 2 =
        ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b),
          ((Listed Q w).ncard : ℝ≥0∞) *
            (ΩQ ω ×ˢ ΩW ω).indicator (fun _ => ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) (Q, w)
          ∂volume ∂haarO 2 := fun ω => by
      rw [← lintegral_indicator (hΩQ ω)]
      refine lintegral_congr fun Q => ?_
      by_cases hQ : Q ∈ ΩQ ω
      · rw [Set.indicator_of_mem hQ, ← lintegral_indicator (hΩW ω)]
        have hbox_res : ∫⁻ w, (ΩW ω).indicator (fun w => ((Listed Q w).ncard : ℝ≥0∞) *
            (ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4))) w ∂volume =
            ∫⁻ w in box 4 1 (2 * b), (ΩW ω).indicator (fun w => ((Listed Q w).ncard : ℝ≥0∞) *
              (ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4))) w ∂volume := by
          rw [lintegral_indicator (hΩW ω), lintegral_indicator (hΩW ω),
            Measure.restrict_restrict (hΩW ω), Set.inter_eq_left.mpr (hWsub ω)]
        rw [hbox_res]
        refine setLIntegral_congr_fun hbox_w_meas fun w _ => ?_
        by_cases hw : w ∈ ΩW ω
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show (Q, w) ∈ ΩQ ω ×ˢ ΩW ω from ⟨hQ, hw⟩)]
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (fun (h : (Q, w) ∈ ΩQ ω ×ˢ ΩW ω) => hw h.2), mul_zero]
      · rw [Set.indicator_of_notMem hQ]
        symm
        have h0 : ∀ w : Mat 4 1, ((Listed Q w).ncard : ℝ≥0∞) *
            (ΩQ ω ×ˢ ΩW ω).indicator (fun _ => ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) (Q, w) = 0 := fun w => by
          rw [Set.indicator_of_notMem (fun (h : (Q, w) ∈ ΩQ ω ×ˢ ΩW ω) => hQ h.1), mul_zero]
        simp_rw [h0, lintegral_zero]
    simp_rw [hind_eq]
    calc ∑ ω : ι, ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b),
            ((Listed Q w).ncard : ℝ≥0∞) *
              (ΩQ ω ×ˢ ΩW ω).indicator (fun _ => ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) (Q, w)
            ∂volume ∂haarO 2
        ≤ ∫⁻ Q, ∑ ω : ι, ∫⁻ w in box 4 1 (2 * b),
            ((Listed Q w).ncard : ℝ≥0∞) *
              (ΩQ ω ×ˢ ΩW ω).indicator (fun _ => ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) (Q, w)
            ∂volume ∂haarO 2 := kb_lintegral_finset_sum_le _ _
      _ ≤ ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), ∑ ω : ι,
            ((Listed Q w).ncard : ℝ≥0∞) *
              (ΩQ ω ×ˢ ΩW ω).indicator (fun _ => ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4)) (Q, w)
            ∂volume ∂haarO 2 := lintegral_mono fun Q => kb_lintegral_finset_sum_le _ _
      _ = ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), ((Listed Q w).ncard : ℝ≥0∞) * G_lo Q w ∂volume ∂haarO 2 := by
          refine lintegral_congr fun Q => lintegral_congr fun w => ?_
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (C_dom * L_list⁻¹) *
            ∫⁻ A in S, ENNReal.ofReal p * ∫⁻ Q in Qual A, G_lo Q (kbTailRow Q A) ∂haarO 2 ∂volume :=
          hDom G_lo hGlo_meas
  -- Bound `G_lo Q (kbTailRow Q A)` uniformly in `Q` by `L_cut * ρ (U(A)) + α / 4`
  let U_set (A : Mat 4 2) : Set (Z 4 2) :=
    {x' : Z 4 2 | ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ENNReal.ofReal (c_lo * τ * (t / b_band) ^ s) <
        ρ {y : Z 4 2 | ‖y - x'‖ ≤ C_rad * (t / b_band) ∧ |inner ℝ (unitDir2 φ) (PA A (y - x'))| ≤ C_sl * t}}
  have hGlo_le : ∀ (A : Mat 4 2) (Q : Matrix.orthogonalGroup (Fin 2) ℝ),
      G_lo Q (kbTailRow Q A) ≤ ENNReal.ofReal L_cut * ρ (U_set A) + ENNReal.ofReal (α / 4) := fun A Q => by
    dsimp only [G_lo]
    by_cases hex : ∃ ω : ι, (Q, kbTailRow Q A) ∈ ΩQ ω ×ˢ ΩW ω
    · obtain ⟨ω₀, hω₀⟩ := hex
      rw [Finset.sum_eq_single ω₀]
      · rw [Set.indicator_of_mem hω₀]
        refine add_le_add (mul_le_mul_of_nonneg_left (measure_mono fun x' hx' => ?_) zero_le) le_rfl
        have h1 := hE_lo ω₀ Q (kbTailRow Q A) hω₀.1 hω₀.2 x' hx'
        obtain ⟨φ, hφ_mem, hφ_eq⟩ := kbRow1_eq_unitDir2 Q
        refine ⟨φ, hφ_mem, ?_⟩
        refine lt_of_lt_of_le h1 (measure_mono fun y ⟨hy1, hy2⟩ => ⟨hy1, ?_⟩)
        rwa [kbSlabProj_kbTailRow, hφ_eq] at hy2
      · intro ω _ hne
        exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hdisj ω ω₀ hne) h hω₀) _
      · intro hnot; exact absurd (Finset.mem_univ ω₀) hnot
    · push Not at hex
      have h0 : ∀ ω : ι, (ΩQ ω ×ˢ ΩW ω).indicator (fun _ => ENNReal.ofReal L_cut * ρ (E ω) + ENNReal.ofReal (α / 4))
          (Q, kbTailRow Q A) = 0 := fun ω => Set.indicator_of_notMem (hex ω) _
      simp_rw [h0, Finset.sum_const_zero]; exact zero_le
  have hfirst_bound :
      ENNReal.ofReal (C_dom * L_list⁻¹) *
        ∫⁻ A in S, ENNReal.ofReal p * ∫⁻ Q in Qual A, G_lo Q (kbTailRow Q A) ∂haarO 2 ∂volume ≤
      ENNReal.ofReal (C_lo_const * L_list⁻¹ * H * L_cut * m * x ^ (2.77 : ℝ)) +
      ENNReal.ofReal ((α / 4) * A_bd) := by
    have hinner_A : ∀ A ∈ S,
        ENNReal.ofReal p * ∫⁻ Q in Qual A, G_lo Q (kbTailRow Q A) ∂haarO 2 ≤
        ENNReal.ofReal (H * L_cut) * ρ (U_set A) + ENNReal.ofReal p * ENNReal.ofReal (H * (α / 4)) := fun A hA => by
      have hq : ∫⁻ Q in Qual A, G_lo Q (kbTailRow Q A) ∂haarO 2 ≤
          ENNReal.ofReal H * (ENNReal.ofReal L_cut * ρ (U_set A) + ENNReal.ofReal (α / 4)) := by
        calc _ ≤ ∫⁻ _Q in Qual A, (ENNReal.ofReal L_cut * ρ (U_set A) + ENNReal.ofReal (α / 4)) ∂haarO 2 :=
              lintegral_mono fun Q => hGlo_le A Q
          _ = (ENNReal.ofReal L_cut * ρ (U_set A) + ENNReal.ofReal (α / 4)) * haarO 2 (Qual A) :=
              setLIntegral_const _ _
          _ ≤ (ENNReal.ofReal L_cut * ρ (U_set A) + ENNReal.ofReal (α / 4)) * ENNReal.ofReal H :=
              mul_le_mul_of_nonneg_left (hQual_bd A hA) zero_le
          _ = _ := mul_comm _ _
      calc ENNReal.ofReal p * ∫⁻ Q in Qual A, G_lo Q (kbTailRow Q A) ∂haarO 2
          ≤ ENNReal.ofReal p * (ENNReal.ofReal H * (ENNReal.ofReal L_cut * ρ (U_set A) + ENNReal.ofReal (α / 4))) :=
            mul_le_mul_of_nonneg_left hq zero_le
        _ = ENNReal.ofReal p * (ENNReal.ofReal (H * L_cut) * ρ (U_set A)) +
            ENNReal.ofReal p * ENNReal.ofReal (H * (α / 4)) := by
            rw [mul_add, mul_add, ← mul_assoc (ENNReal.ofReal H),
              ← ENNReal.ofReal_mul hH.le, ← ENNReal.ofReal_mul hH.le]
        _ ≤ 1 * (ENNReal.ofReal (H * L_cut) * ρ (U_set A)) +
            ENNReal.ofReal p * ENNReal.ofReal (H * (α / 4)) :=
            add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr hp1) zero_le) le_rfl
        _ = ENNReal.ofReal (H * L_cut) * ρ (U_set A) + ENNReal.ofReal p * ENNReal.ofReal (H * (α / 4)) := by
            rw [one_mul]
    have hthresh : (c_1 * x⁻¹) * (C_rad * (t / b_band)) ^ (s - 1) * (C_sl * t) = c_lo * τ * (t / b_band) ^ s := by
      dsimp only [c_1, x]
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ C_rad) hl.le]
      have h1 : (t / b_band) ^ (s - 1) * t = b_band * (t / b_band) ^ s := by
        have htl : (t / b_band) ^ (s - 1) * (t / b_band) = (t / b_band) ^ s := by
          rw [← Real.rpow_add_one hl.ne']; congr 1; ring
        calc (t / b_band) ^ (s - 1) * t = b_band * ((t / b_band) ^ (s - 1) * (t / b_band)) := by
              field_simp [hbb.ne']
          _ = b_band * (t / b_band) ^ s := by rw [htl]
      have hCr : C_rad ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hCsl_ne : C_sl ≠ 0 := (by linarith : (0 : ℝ) < C_sl).ne'
      calc c_lo / (C_rad ^ (s - 1) * C_sl) * (b_band / τ)⁻¹ * (C_rad ^ (s - 1) * (t / b_band) ^ (s - 1)) * (C_sl * t)
          = (c_lo * τ / b_band) * ((t / b_band) ^ (s - 1) * t) := by field_simp [hCr, hCsl_ne, hbb.ne', hτ.ne']
        _ = (c_lo * τ / b_band) * (b_band * (t / b_band) ^ s) := by rw [h1]
        _ = c_lo * τ * (t / b_band) ^ s := by field_simp [hbb.ne']
    have hunion_app : ∫⁻ A in box 4 2 b, ρ (U_set A) ∂volume ≤
        ENNReal.ofReal (C_u * m * c_1 ^ (-(2.77 : ℝ)) * x ^ (2.77 : ℝ)) := by
      have h := hunion ρ hsupp hfrost (C_rad * (t / b_band)) (c_1 * x⁻¹) (C_sl * t) (by positivity) (by positivity) (by positivity)
      simp only [hthresh] at h
      refine h.trans (le_of_eq ?_)
      congr 1
      rw [Real.mul_rpow hc1_pos.le (inv_nonneg.mpr hx_pos.le),
        Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le, inv_inv]
      ring
    calc ENNReal.ofReal (C_dom * L_list⁻¹) *
            ∫⁻ A in S, ENNReal.ofReal p * ∫⁻ Q in Qual A, G_lo Q (kbTailRow Q A) ∂haarO 2 ∂volume
        ≤ ENNReal.ofReal (C_dom * L_list⁻¹) *
            ∫⁻ A in S, (ENNReal.ofReal (H * L_cut) * ρ (U_set A) +
              ENNReal.ofReal p * ENNReal.ofReal (H * (α / 4))) ∂volume :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' hS (ae_of_all _ hinner_A)) zero_le
      _ = ENNReal.ofReal (C_dom * L_list⁻¹) *
            ((∫⁻ A in S, ENNReal.ofReal (H * L_cut) * ρ (U_set A) ∂volume) +
             (∫⁻ _A in S, ENNReal.ofReal p * ENNReal.ofReal (H * (α / 4)) ∂volume)) := by
          rw [lintegral_add_right _ measurable_const]
      _ ≤ ENNReal.ofReal (C_dom * L_list⁻¹) *
            ((ENNReal.ofReal (H * L_cut) * ∫⁻ A in box 4 2 b, ρ (U_set A) ∂volume) +
             (ENNReal.ofReal (H * (α / 4)) * (ENNReal.ofReal p * volume S))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le
          · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_of_nonneg_left (lintegral_mono_set hSsub) zero_le
          · rw [setLIntegral_const]; exact le_of_eq (by ring)
      _ ≤ ENNReal.ofReal (C_dom * L_list⁻¹) *
            ((ENNReal.ofReal (H * L_cut) * ENNReal.ofReal (C_u * m * c_1 ^ (-(2.77 : ℝ)) * x ^ (2.77 : ℝ))) +
             (ENNReal.ofReal (H * (α / 4)) * ENNReal.ofReal n)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hunion_app zero_le)
            (mul_le_mul_of_nonneg_left hvolS zero_le)) zero_le
      _ = ENNReal.ofReal (C_lo_const * L_list⁻¹ * H * L_cut * m * x ^ (2.77 : ℝ)) +
          ENNReal.ofReal ((α / 4) * A_bd) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          · dsimp only [C_lo_const]; ring
          · dsimp only [A_bd]; ring
  -- Combine low-frequency and high-frequency bounds and evaluate at `α = √(M_bd * B_bd / A_bd)`
  have hhi_app := hhi ρ hsupp hfrost t b_band τ L_cut ht hbb hbb2 hτ hx1 hLcut
    ΩQ ΩW E φ_c w_c hΩQ hΩW hE hWsub hdisj hwc hdiamQ hdiamW hvol_lo hE_lo
  calc ∑ ω : ι, ∫⁻ Q in ΩQ ω, ∫⁻ w in ΩW ω,
          ((Listed Q w).ncard : ℝ≥0∞) * kbProjSup t (ρ.restrict (E ω)) Q w ∂volume ∂haarO 2
      ≤ ENNReal.ofReal (C_lo_const * L_list⁻¹ * H * L_cut * m * x ^ (2.77 : ℝ)) +
        ENNReal.ofReal ((α / 4) * A_bd) +
        ENNReal.ofReal (M_bd / (4 * α)) * ENNReal.ofReal B_bd :=
        hsplit_sum.trans (add_le_add (hfirst_le_dom.trans hfirst_bound)
          (mul_le_mul_of_nonneg_left hhi_app zero_le))
    _ = ENNReal.ofReal (C_lo_const * L_list⁻¹ * H * L_cut * m * x ^ (2.77 : ℝ) +
          ((α / 4) * A_bd + (M_bd / (4 * α)) * B_bd)) := by
        rw [← ENNReal.ofReal_mul (by positivity), add_assoc,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (C_tot * L_list⁻¹ *
          (H * L_cut * m * x ^ (2.77 : ℝ) +
            Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
              Real.sqrt (x ^ (3.98 : ℝ) * τ * m * n))) := by
        apply ENNReal.ofReal_le_ofReal
        have hamgm_opt : (α / 4) * A_bd + (M_bd / (4 * α)) * B_bd =
            (1 / 2) * Real.sqrt (M_bd * A_bd * B_bd) := by
          have hα2 : α ^ 2 = M_bd * B_bd / A_bd := Real.sq_sqrt (by positivity)
          have hterm1 : (α / 4) * A_bd = (1 / 4) * Real.sqrt (M_bd * A_bd * B_bd) := by
            have hA_sq : A_bd = Real.sqrt (A_bd ^ 2) := (Real.sqrt_sq hA_pos.le).symm
            calc (α / 4) * A_bd = (1 / 4) * (α * Real.sqrt (A_bd ^ 2)) := by rw [← hA_sq]; ring
              _ = (1 / 4) * Real.sqrt (M_bd * B_bd / A_bd * A_bd ^ 2) := by
                  rw [show α * Real.sqrt (A_bd ^ 2) = Real.sqrt (M_bd * B_bd / A_bd * A_bd ^ 2) from
                    (Real.sqrt_mul (by positivity : 0 ≤ M_bd * B_bd / A_bd) _).symm]
              _ = (1 / 4) * Real.sqrt (M_bd * A_bd * B_bd) := by
                  congr 2; field_simp [hA_pos.ne']
          have hterm2 : (M_bd / (4 * α)) * B_bd = (1 / 4) * Real.sqrt (M_bd * A_bd * B_bd) := by
            have hmul : α * ((M_bd / (4 * α)) * B_bd) = α * ((1 / 4) * Real.sqrt (M_bd * A_bd * B_bd)) := by
              have h1 : α * ((M_bd / (4 * α)) * B_bd) = (1 / 4) * (M_bd * B_bd) := by
                field_simp [hα_pos.ne']
              have h2 : α * Real.sqrt (M_bd * A_bd * B_bd) = M_bd * B_bd := by
                rw [← Real.sqrt_mul (by positivity : 0 ≤ M_bd * B_bd / A_bd)]
                have heq : M_bd * B_bd / A_bd * (M_bd * A_bd * B_bd) = (M_bd * B_bd) ^ 2 := by
                  field_simp [hA_pos.ne']
                rw [heq, Real.sqrt_sq (by positivity)]
              linarith
            exact mul_left_cancel₀ hα_pos.ne' hmul
          linarith
        have hsqrt_factor : (1 / 2) * Real.sqrt (M_bd * A_bd * B_bd) =
            C_hi_const * L_list⁻¹ * (Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
              Real.sqrt (x ^ (3.98 : ℝ) * τ * m * n)) := by
          have hsq_b : Real.sqrt (b_band ^ (-s)) = b_band ^ (-s / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbb.le]; congr 1; ring
          have hsq_L : Real.sqrt (L_cut ^ (2 - s)) = L_cut ^ (1 - s / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLcut.le]; congr 1; ring
          have hprod_eq : M_bd * A_bd * B_bd =
              (C_list * C_dom * C_hi) * (L_list⁻¹) ^ 2 * H * b_band ^ (-s) * L_cut ^ (2 - s) *
                (x ^ (3.98 : ℝ) * τ * m * n) := by
            dsimp only [M_bd, A_bd, B_bd]; ring
          rw [hprod_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (inv_nonneg.mpr hLlist.le), hsq_b, hsq_L]
          dsimp only [C_hi_const]; ring
        rw [hamgm_opt, hsqrt_factor]
        have hlo_le : C_lo_const ≤ C_tot := le_max_left _ _
        have hhi_le : C_hi_const ≤ C_tot := le_max_right _ _
        calc C_lo_const * L_list⁻¹ * H * L_cut * m * x ^ (2.77 : ℝ) +
              C_hi_const * L_list⁻¹ * (Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
                Real.sqrt (x ^ (3.98 : ℝ) * τ * m * n))
            ≤ C_tot * L_list⁻¹ * H * L_cut * m * x ^ (2.77 : ℝ) +
              C_tot * L_list⁻¹ * (Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
                Real.sqrt (x ^ (3.98 : ℝ) * τ * m * n)) := by gcongr
          _ = _ := by ring

/-! ### Section 7: Theorem 2 — Optimization in `τ` and dyadic bin combination -/

/-- Theorem 2: Optimizes `L_cut` and splits dyadic bins `τ_j = K * 2^(-j)` at `min 1 x_*`,
summing square roots to obtain the exact RHS of `HasTransverseSource`. -/
theorem optimize_tau_combine {C_bin C₁ C₂ : ℝ}
    (hCbin : 0 < C_bin) (hC1 : 0 < C₁) (hC2 : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K s : ℝ}, 0 < K → 3.498 ≤ s → s < 3.5 →
        ∀ (t σ_exp L_list H b_band m : ℝ),
          0 < t → t < 1 / 2 → 0 ≤ σ_exp →
          0 < L_list → L_list ≤ 1 →
          0 < H → H ≤ 1 →
          0 < b_band → b_band ≤ 2 →
          0 ≤ m →
          ∀ (I S : ℕ → ℝ≥0∞),
            (∀ j : ℕ, I j ≤ ENNReal.ofReal (C_bin * b_band ^ (2 - s) * t ^ (s - 3) *
              (K * (2 : ℝ) ^ (-(j : ℤ)))) * S j) →
            (∀ j : ℕ, S j ≤ ENNReal.ofReal (C₁ * L_list⁻¹ * H * m * (t ^ σ_exp) ^ (0.599 : ℝ))) →
            (∀ j : ℕ,
              let τ := K * (2 : ℝ) ^ (-(j : ℤ))
              let x := b_band / τ
              x ≤ 1 → ∀ L_cut : ℝ, 0 < L_cut →
                S j ≤ ENNReal.ofReal (C₂ * L_list⁻¹ *
                  (H * L_cut * m * x ^ (2.77 : ℝ) +
                    Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
                      Real.sqrt (x ^ (3.98 : ℝ) * τ * m * (m * t ^ σ_exp))))) →
            let Q_star := 2.98 + 2.77 * (s - 2)
            (∑' j : ℕ, (I j) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) ≤
            ENNReal.ofReal (C * b_band ^ (2 - s) * t ^ (s - 3) * L_list⁻¹ * H * m *
              (t ^ σ_exp) ^ (0.444 : ℝ) * b_band ^ (1 - (s - 1) / Q_star) * H ^ (-(1 / Q_star))) := by
  set r₁ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  set r₂ : ℝ := (2 : ℝ) ^ (-(0.05 : ℝ))
  have hr1_pos : 0 < r₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hr1_lt1 : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr2_pos : 0 < r₂ := Real.rpow_pos_of_pos (by norm_num) _
  have hr2_lt1 : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set G₁ : ℝ := Real.sqrt 2 * (1 - r₁)⁻¹
  set G₂ : ℝ := (1 - r₂)⁻¹
  set C_tot : ℝ := C_bin * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂) ^ 2
  refine ⟨C_tot, by positivity, ?_⟩
  intro K s hK hs_lo hs_hi t σ_exp L_list H b_band m ht ht2 hσ hLlist _hLlist1 hH hH1 hbb hbb2 hm
    I S hbin hsrc hkeep Q_star
  -- Handle `m = 0` directly
  by_cases hm0 : m = 0
  · have hI0 : ∀ j : ℕ, I j = 0 := fun j => by
      have hSj : S j = 0 := le_antisymm (by simpa [hm0] using hsrc j) zero_le
      have := hbin j; rw [hSj, mul_zero] at this; exact le_antisymm this zero_le
    simp_rw [hI0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), tsum_zero]
    simp
  have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
  set ζ : ℝ := t ^ σ_exp
  have hζ_pos : 0 < ζ := Real.rpow_pos_of_pos ht _
  have hζ_le1 : ζ ≤ 1 := Real.rpow_le_one ht.le (by linarith) hσ
  have hQ_lo : 7.129 < Q_star := by dsimp only [Q_star]; linarith
  have hQ_pos : 0 < Q_star := by linarith
  set x_star : ℝ := (b_band ^ (s - 1) * H * ζ ^ (s * 0.599 - 1)) ^ (1 / Q_star)
  have hxstar_pos : 0 < x_star := by positivity
  -- Show `x_star ≤ 2`, hence `min 1 x_star ≥ x_star / 2`
  have hxstar_le2 : x_star ≤ 2 := by
    have hbase_le : b_band ^ (s - 1) * H * ζ ^ (s * 0.599 - 1) ≤ (2 : ℝ) ^ Q_star := by
      have hb_le : b_band ^ (s - 1) ≤ (2 : ℝ) ^ (s - 1) :=
        Real.rpow_le_rpow hbb.le hbb2 (by linarith)
      have hζ_p : ζ ^ (s * 0.599 - 1) ≤ 1 :=
        Real.rpow_le_one hζ_pos.le hζ_le1 (by linarith)
      have h2_le : (2 : ℝ) ^ (s - 1) ≤ (2 : ℝ) ^ Q_star :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc b_band ^ (s - 1) * H * ζ ^ (s * 0.599 - 1)
          ≤ (2 : ℝ) ^ (s - 1) * 1 * 1 := by gcongr
        _ = (2 : ℝ) ^ (s - 1) := by ring
        _ ≤ (2 : ℝ) ^ Q_star := h2_le
    calc x_star ≤ ((2 : ℝ) ^ Q_star) ^ (1 / Q_star) :=
          Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
      _ = 2 := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hQ_pos.ne', Real.rpow_one]
  set x_cut : ℝ := min 1 x_star
  have hxcut_pos : 0 < x_cut := lt_min zero_lt_one hxstar_pos
  have hxcut_ge : x_star / 2 ≤ x_cut := le_min (by linarith) (by linarith)
  set P_base : ℝ := C_bin * b_band ^ (2 - s) * t ^ (s - 3) * L_list⁻¹ * H * m * ζ ^ (0.599 : ℝ) * (b_band / x_star)
  have hP_pos : 0 < P_base := by positivity
  let τ_fn (j : ℕ) : ℝ := K * (2 : ℝ) ^ (-(j : ℤ))
  let x_fn (j : ℕ) : ℝ := b_band / τ_fn j
  have hτ_pos : ∀ j : ℕ, 0 < τ_fn j := fun j => by dsimp only [τ_fn]; positivity
  have hx_pos : ∀ j : ℕ, 0 < x_fn j := fun j => div_pos hbb (hτ_pos j)
  -- Split `∑' j, (I j)^(1/2)` into `{j | x_cut ≤ x_fn j}` (source bound) and `{j | x_fn j < x_cut}` (keeping-the-bin)
  let T₁ (j : ℕ) : ℝ≥0∞ := if x_cut ≤ x_fn j then (I j) ^ ((1 : ℝ) / 2) else 0
  let T₂ (j : ℕ) : ℝ≥0∞ := if x_fn j < x_cut then (I j) ^ ((1 : ℝ) / 2) else 0
  have hsplit_j : ∀ j : ℕ, (I j) ^ ((1 : ℝ) / 2) = T₁ j + T₂ j := fun j => by
    dsimp only [T₁, T₂]
    by_cases h : x_cut ≤ x_fn j
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · rw [if_neg h, if_pos (not_le.mp h), zero_add]
  -- Region 1: `x_cut ≤ x_fn j` (use `hsrc`)
  have hsum1 : ∑' j : ℕ, T₁ j ≤ ENNReal.ofReal (Real.sqrt P_base * Real.sqrt C₁ * G₁) := by
    by_cases hex : ∃ j : ℕ, x_cut ≤ x_fn j
    · classical
      let j₀ : ℕ := Nat.find hex
      have hj₀ : x_cut ≤ x_fn j₀ := Nat.find_spec hex
      have hτj₀ : τ_fn j₀ ≤ 2 * (b_band / x_star) := by
        have h1 : τ_fn j₀ ≤ b_band / x_cut := (le_div_iff₀ (hτ_pos j₀)).mp hj₀ |> fun h => (le_div_iff₀ hxcut_pos).mpr (by linarith)
        calc τ_fn j₀ ≤ b_band / x_cut := h1
          _ ≤ b_band / (x_star / 2) := div_le_div_of_nonneg_left hbb.le (by positivity) hxcut_ge
          _ = 2 * (b_band / x_star) := by ring
      have hT1_le : ∀ j : ℕ, T₁ j ≤
          if j₀ ≤ j then ENNReal.ofReal (Real.sqrt P_base * Real.sqrt C₁ * Real.sqrt 2 * r₁ ^ (j - j₀)) else 0 := fun j => by
        dsimp only [T₁]
        by_cases hge : x_cut ≤ x_fn j
        · have hj_ge : j₀ ≤ j := Nat.find_min' hex hge
          rw [if_pos hge, if_pos hj_ge]
          have hI := (hbin j).trans (mul_le_mul_of_nonneg_left (hsrc j) zero_le)
          rw [← ENNReal.ofReal_mul (by positivity)] at hI
          refine (ENNReal.rpow_le_rpow hI (by norm_num)).trans ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.sqrt_eq_rpow]
          have hτ_step : τ_fn j ≤ 2 * (b_band / x_star) * ((2 : ℝ) ^ (-(1 : ℝ))) ^ (j - j₀) := by
            have hpow : τ_fn j = τ_fn j₀ * ((2 : ℝ) ^ (-(1 : ℝ))) ^ (j - j₀) := by
              dsimp only [τ_fn]
              rw [mul_assoc]; congr 1
              rw [Real.rpow_neg_one, inv_pow, ← zpow_natCast (2 : ℝ) (j - j₀), ← zpow_neg,
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; omega
            rw [hpow]
            exact mul_le_mul_of_nonneg_right hτj₀ (by positivity)
          have hr1_sq : (r₁ ^ (j - j₀)) ^ 2 = ((2 : ℝ) ^ (-(1 : ℝ))) ^ (j - j₀) := by
            dsimp only [r₁]
            rw [← pow_mul, mul_comm (j - j₀) 2, pow_mul, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; norm_num
          have hle_sq : C_bin * b_band ^ (2 - s) * t ^ (s - 3) * τ_fn j *
                (C₁ * L_list⁻¹ * H * m * ζ ^ (0.599 : ℝ)) ≤
              (Real.sqrt P_base * Real.sqrt C₁ * Real.sqrt 2 * r₁ ^ (j - j₀)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hP_pos.le, Real.sq_sqrt hC1.le,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hr1_sq]
            dsimp only [P_base]
            have h1 := mul_le_mul_of_nonneg_left hτ_step
              (show 0 ≤ C_bin * b_band ^ (2 - s) * t ^ (s - 3) * (C₁ * L_list⁻¹ * H * m * ζ ^ (0.599 : ℝ)) by positivity)
            linarith
          calc Real.sqrt (C_bin * b_band ^ (2 - s) * t ^ (s - 3) * τ_fn j *
                (C₁ * L_list⁻¹ * H * m * ζ ^ (0.599 : ℝ)))
              ≤ Real.sqrt ((Real.sqrt P_base * Real.sqrt C₁ * Real.sqrt 2 * r₁ ^ (j - j₀)) ^ 2) :=
                Real.sqrt_le_sqrt hle_sq
            _ = Real.sqrt P_base * Real.sqrt C₁ * Real.sqrt 2 * r₁ ^ (j - j₀) :=
                Real.sqrt_sq (by positivity)
        · rw [if_neg hge]; exact zero_le
      calc ∑' j : ℕ, T₁ j
          ≤ ∑' j : ℕ, (if j₀ ≤ j then ENNReal.ofReal (Real.sqrt P_base * Real.sqrt C₁ * Real.sqrt 2 * r₁ ^ (j - j₀)) else 0) :=
            ENNReal.tsum_le_tsum hT1_le
        _ = ∑' k : ℕ, ENNReal.ofReal (Real.sqrt P_base * Real.sqrt C₁ * Real.sqrt 2 * r₁ ^ k) :=
            kb_tsum_shift_ite j₀ (fun k => ENNReal.ofReal (Real.sqrt P_base * Real.sqrt C₁ * Real.sqrt 2 * r₁ ^ k))
        _ = ENNReal.ofReal (Real.sqrt P_base * Real.sqrt C₁ * G₁) := by
            have hmul : ∀ k : ℕ, ENNReal.ofReal (Real.sqrt P_base * Real.sqrt C₁ * Real.sqrt 2 * r₁ ^ k) =
                ENNReal.ofReal (Real.sqrt P_base * Real.sqrt C₁ * Real.sqrt 2) * ENNReal.ofReal (r₁ ^ k) := fun k =>
              ENNReal.ofReal_mul (by positivity)
            simp_rw [hmul]
            rw [ENNReal.tsum_mul_left,
              ← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hr1_pos.le k)
                (summable_geometric_of_lt_one hr1_pos.le hr1_lt1),
              tsum_geometric_of_lt_one hr1_pos.le hr1_lt1,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [G₁]; ring
    · push Not at hex
      have h0 : ∀ j : ℕ, T₁ j = 0 := fun j => if_neg (not_le.mpr (hex j))
      simp_rw [h0, tsum_zero]; exact zero_le
  -- Region 2: `x_fn j < x_cut` (use `hkeep` with `L_cut = ζ^0.599 * x_j^(-2.77) * (x_j / x_star)^1.1`)
  have hsum2 : ∑' j : ℕ, T₂ j ≤ ENNReal.ofReal (Real.sqrt P_base * Real.sqrt (2 * C₂) * G₂) := by
    by_cases hex : ∃ j : ℕ, x_fn j < x_cut
    · -- Since `x_fn j = (b_band / K) * 2^j → ∞`, the set `{j | x_fn j < x_cut}` is bounded above!
      have hbdd : ∃ N : ℕ, ∀ j : ℕ, x_fn j < x_cut → j < N := by
        obtain ⟨N, hN⟩ := exists_nat_gt (x_cut * K / b_band)
        refine ⟨N, fun j hj => ?_⟩
        by_contra hge; push Not at hge
        have h2j : (N : ℝ) ≤ (2 : ℝ) ^ j := (Nat.cast_le.mpr hge).trans (kb_nat_le_two_pow j)
        have hxj_eq : x_fn j = (b_band / K) * (2 : ℝ) ^ j := by
          dsimp only [x_fn, τ_fn]
          rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv, inv_inv]; ring
        rw [hxj_eq] at hj
        have h1 := (div_lt_iff₀ hbb).mp hN
        have h2 := mul_lt_mul_of_pos_right hj hK
        rw [show b_band / K * (2 : ℝ) ^ j * K = b_band * (2 : ℝ) ^ j by field_simp [hK.ne']] at h2
        nlinarith
      obtain ⟨N, hN⟩ := hbdd
      let S_fin : Finset ℕ := (Finset.range N).filter (fun j => x_fn j < x_cut)
      have hS_ne : S_fin.Nonempty := by
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hN j hj), hj⟩⟩
      let J : ℕ := S_fin.max' hS_ne
      have hJ_mem : J ∈ S_fin := Finset.max'_mem S_fin hS_ne
      have hJ_lt : x_fn J < x_cut := (Finset.mem_filter.mp hJ_mem).2
      have hle_J : ∀ j : ℕ, x_fn j < x_cut → j ≤ J := fun j hj =>
        Finset.le_max' S_fin j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hN j hj), hj⟩)
      -- Pointwise bound on `T₂ j` for `x_fn j < x_cut`
      have hT2_pt : ∀ j : ℕ, x_fn j < x_cut →
          T₂ j ≤ ENNReal.ofReal (Real.sqrt P_base * Real.sqrt (2 * C₂) * r₂ ^ (J - j)) := fun j hj => by
        dsimp only [T₂]; rw [if_pos hj]
        have hx_le1 : x_fn j ≤ 1 := hj.le.trans (min_le_left 1 x_star)
        have hx_lt_star : x_fn j < x_star := lt_of_lt_of_le hj (min_le_right 1 x_star)
        set ratio : ℝ := x_fn j / x_star
        have hrat_pos : 0 < ratio := div_pos (hx_pos j) hxstar_pos
        have hrat_lt1 : ratio < 1 := (div_lt_one hxstar_pos).mpr hx_lt_star
        set L_cut : ℝ := ζ ^ (0.599 : ℝ) * (x_fn j) ^ (-(2.77 : ℝ)) * ratio ^ (1.1 : ℝ)
        have hLcut_pos : 0 < L_cut := by positivity
        have hSj := hkeep j hx_le1 L_cut hLcut_pos
        have hI := (hbin j).trans (mul_le_mul_of_nonneg_left hSj zero_le)
        rw [← ENNReal.ofReal_mul (by positivity)] at hI
        refine (ENNReal.rpow_le_rpow hI (by norm_num)).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.sqrt_eq_rpow]
        -- Bound low and high terms inside `S j` by `H * m * ζ^0.599 * ratio^1.1` EACH!
        have hlow_eq : H * L_cut * m * (x_fn j) ^ (2.77 : ℝ) = H * m * ζ ^ (0.599 : ℝ) * ratio ^ (1.1 : ℝ) := by
          dsimp only [L_cut]
          have hxcancel : (x_fn j) ^ (-(2.77 : ℝ)) * (x_fn j) ^ (2.77 : ℝ) = 1 := by
            rw [← Real.rpow_add (hx_pos j), neg_add_cancel, Real.rpow_zero]
          calc H * (ζ ^ (0.599 : ℝ) * (x_fn j) ^ (-(2.77 : ℝ)) * ratio ^ (1.1 : ℝ)) * m * (x_fn j) ^ (2.77 : ℝ)
              = H * m * ζ ^ (0.599 : ℝ) * ((x_fn j) ^ (-(2.77 : ℝ)) * (x_fn j) ^ (2.77 : ℝ)) * ratio ^ (1.1 : ℝ) := by ring
            _ = _ := by rw [hxcancel, mul_one]
        have hhigh_le : Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
              Real.sqrt ((x_fn j) ^ (3.98 : ℝ) * τ_fn j * m * (m * ζ)) ≤
            H * m * ζ ^ (0.599 : ℝ) * ratio ^ (1.1 : ℝ) := by
          rw [← sq_le_sq₀ (by positivity) (by positivity)]
          have hsq_L : (L_cut ^ (1 - s / 2)) ^ 2 = L_cut ^ (2 - s) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLcut_pos.le]; congr 1; ring
          have hsq_b : (b_band ^ (-s / 2)) ^ 2 = b_band ^ (-s) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbb.le]; congr 1; ring
          have hL_pow : L_cut ^ (2 - s) =
              ζ ^ (0.599 * (2 - s)) * (x_fn j) ^ (2.77 * (s - 2)) * ratio ^ (1.1 * (2 - s)) := by
            dsimp only [L_cut]
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hζ_pos.le, ← Real.rpow_mul (hx_pos j).le, ← Real.rpow_mul hrat_pos.le]
            congr 1; congr 1; congr 1; ring
          have hτ_eq : τ_fn j = b_band * (x_fn j) ^ (-(1 : ℝ)) := by
            rw [Real.rpow_neg_one]; dsimp only [x_fn]; field_simp [(hτ_pos j).ne', hbb.ne']
          have hxstar_Q : x_star ^ Q_star = b_band ^ (s - 1) * H * ζ ^ (s * 0.599 - 1) := by
            dsimp only [x_star]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hQ_pos.ne', Real.rpow_one]
          have hLHS_eq : (Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
                Real.sqrt ((x_fn j) ^ (3.98 : ℝ) * τ_fn j * m * (m * ζ))) ^ 2 =
              (H * m * ζ ^ (0.599 : ℝ)) ^ 2 * ratio ^ (Q_star - 1.1 * (s - 2)) := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hH.le, hsq_b, hsq_L,
              Real.sq_sqrt (by positivity), hL_pow, hτ_eq]
            have hbb_p : b_band ^ (-s) * b_band = b_band ^ (1 - s) := by
              rw [← Real.rpow_add_one hbb.ne']; congr 1; ring
            have hbb_inv : b_band ^ (1 - s) = (b_band ^ (s - 1))⁻¹ := by
              rw [← Real.rpow_neg hbb.le]; congr 1; ring
            have hx_p : (x_fn j) ^ (2.77 * (s - 2)) * ((x_fn j) ^ (3.98 : ℝ) * (x_fn j) ^ (-(1 : ℝ))) =
                (x_fn j) ^ Q_star := by
              rw [← Real.rpow_add (hx_pos j), ← Real.rpow_add (hx_pos j)]
              congr 1; dsimp only [Q_star]; ring
            have hζ_p : ζ ^ (0.599 * (2 - s)) * ζ = (ζ ^ (0.599 : ℝ)) ^ 2 * (ζ ^ (s * 0.599 - 1))⁻¹ := by
              rw [← Real.rpow_add_one hζ_pos.ne', ← Real.rpow_natCast (ζ ^ (0.599 : ℝ)) 2,
                ← Real.rpow_mul hζ_pos.le, ← Real.rpow_neg hζ_pos.le, ← Real.rpow_add hζ_pos]
              congr 1; ring
            have hrat_Q : (b_band ^ (s - 1) * H * ζ ^ (s * 0.599 - 1))⁻¹ * (x_fn j) ^ Q_star * ratio ^ (1.1 * (2 - s)) =
                ratio ^ (Q_star - 1.1 * (s - 2)) := by
              rw [← hxstar_Q, show (x_star ^ Q_star)⁻¹ * (x_fn j) ^ Q_star = ratio ^ Q_star by
                dsimp only [ratio]; rw [Real.div_rpow (hx_pos j).le hxstar_pos.le, div_eq_inv_mul]]
              rw [← Real.rpow_add hrat_pos]; congr 1; ring
            calc H * b_band ^ (-s) * (ζ ^ (0.599 * (2 - s)) * (x_fn j) ^ (2.77 * (s - 2)) * ratio ^ (1.1 * (2 - s))) *
                  ((x_fn j) ^ (3.98 : ℝ) * (b_band * (x_fn j) ^ (-(1 : ℝ))) * m * (m * ζ))
                = H * m ^ 2 * (b_band ^ (-s) * b_band) * (ζ ^ (0.599 * (2 - s)) * ζ) *
                  ((x_fn j) ^ (2.77 * (s - 2)) * ((x_fn j) ^ (3.98 : ℝ) * (x_fn j) ^ (-(1 : ℝ)))) *
                  ratio ^ (1.1 * (2 - s)) := by ring
              _ = H * m ^ 2 * (b_band ^ (s - 1))⁻¹ * ((ζ ^ (0.599 : ℝ)) ^ 2 * (ζ ^ (s * 0.599 - 1))⁻¹) *
                  (x_fn j) ^ Q_star * ratio ^ (1.1 * (2 - s)) := by rw [hbb_p, hbb_inv, hζ_p, hx_p]
              _ = (H * m * ζ ^ (0.599 : ℝ)) ^ 2 *
                  ((b_band ^ (s - 1) * H * ζ ^ (s * 0.599 - 1))⁻¹ * (x_fn j) ^ Q_star * ratio ^ (1.1 * (2 - s))) := by
                  have hHne : H ≠ 0 := hH.ne'
                  have hbne : b_band ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hbb _).ne'
                  have hζne : ζ ^ (s * 0.599 - 1) ≠ 0 := (Real.rpow_pos_of_pos hζ_pos _).ne'
                  field_simp [hHne, hbne, hζne]
              _ = _ := by rw [hrat_Q]
          rw [hLHS_eq, mul_pow (H * m * ζ ^ (0.599 : ℝ)) (ratio ^ (1.1 : ℝ))]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← Real.rpow_natCast (ratio ^ (1.1 : ℝ)) 2, ← Real.rpow_mul hrat_pos.le]
          refine Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_lt1.le ?_
          dsimp only [Q_star]; norm_num; linarith
        have hS_bound_real : C₂ * L_list⁻¹ * (H * L_cut * m * (x_fn j) ^ (2.77 : ℝ) +
              Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
                Real.sqrt ((x_fn j) ^ (3.98 : ℝ) * τ_fn j * m * (m * ζ))) ≤
            (2 * C₂) * L_list⁻¹ * H * m * ζ ^ (0.599 : ℝ) * ratio ^ (1.1 : ℝ) := by
          rw [hlow_eq]
          have h1 : H * m * ζ ^ (0.599 : ℝ) * ratio ^ (1.1 : ℝ) +
              Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
                Real.sqrt ((x_fn j) ^ (3.98 : ℝ) * τ_fn j * m * (m * ζ)) ≤
              2 * (H * m * ζ ^ (0.599 : ℝ) * ratio ^ (1.1 : ℝ)) := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₂ * L_list⁻¹ by positivity)
          linarith
        -- Multiply by `τ_fn j = (b_band / x_star) * ratio⁻¹`: `ratio⁻¹ * ratio^1.1 = ratio^0.1 ≤ (2^(-(J - j)))^0.1 = (r₂^(J - j))^2`!
        have hrat_geom : ratio ≤ ((2 : ℝ) ^ (-(1 : ℝ))) ^ (J - j) := by
          have hjJ : j ≤ J := hle_J j hj
          have hx_rel : x_fn j = x_fn J * ((2 : ℝ) ^ (-(1 : ℝ))) ^ (J - j) := by
            dsimp only [x_fn, τ_fn]
            rw [Real.rpow_neg_one, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv,
              zpow_neg, zpow_neg, inv_inv, inv_inv, zpow_natCast, zpow_natCast]
            have h2J : (2 : ℝ) ^ J = (2 : ℝ) ^ j * (2 : ℝ) ^ (J - j) := by
              rw [← pow_add, Nat.add_sub_of_le hjJ]
            rw [h2J]; field_simp [hK.ne']
          have hxJ_le : x_fn J ≤ x_star := hJ_lt.le.trans (min_le_right 1 x_star)
          dsimp only [ratio]
          rw [hx_rel, mul_div_right_comm]
          calc x_fn J / x_star * ((2 : ℝ) ^ (-(1 : ℝ))) ^ (J - j)
              ≤ 1 * ((2 : ℝ) ^ (-(1 : ℝ))) ^ (J - j) :=
                mul_le_mul_of_nonneg_right ((div_le_one hxstar_pos).mpr hxJ_le) (by positivity)
            _ = _ := one_mul _
        have hrat_01 : ratio ^ (0.1 : ℝ) ≤ (r₂ ^ (J - j)) ^ 2 := by
          have hr2_sq : (r₂ ^ (J - j)) ^ 2 = (((2 : ℝ) ^ (-(1 : ℝ))) ^ (J - j)) ^ (0.1 : ℝ) := by
            dsimp only [r₂]
            rw [← pow_mul, mul_comm (J - j) 2, pow_mul, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast _ (J - j), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast _ (J - j), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          rw [hr2_sq]
          exact Real.rpow_le_rpow hrat_pos.le hrat_geom (by norm_num)
        have hτ_rat : τ_fn j * ratio ^ (1.1 : ℝ) = (b_band / x_star) * ratio ^ (0.1 : ℝ) := by
          have h1 : τ_fn j = (b_band / x_star) * ratio⁻¹ := by
            dsimp only [ratio, x_fn]; field_simp [hbb.ne', hxstar_pos.ne', (hτ_pos j).ne']
          have h2 : ratio⁻¹ * ratio ^ (1.1 : ℝ) = ratio ^ (0.1 : ℝ) := by
            rw [← Real.rpow_neg_one ratio, ← Real.rpow_add hrat_pos]; congr 1; norm_num
          rw [h1, mul_assoc, h2]
        have hle_sq : C_bin * b_band ^ (2 - s) * t ^ (s - 3) * τ_fn j *
              (C₂ * L_list⁻¹ * (H * L_cut * m * (x_fn j) ^ (2.77 : ℝ) +
                Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
                  Real.sqrt ((x_fn j) ^ (3.98 : ℝ) * τ_fn j * m * (m * ζ)))) ≤
            (Real.sqrt P_base * Real.sqrt (2 * C₂) * r₂ ^ (J - j)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hP_pos.le, Real.sq_sqrt (by positivity : 0 ≤ 2 * C₂)]
          calc _ ≤ C_bin * b_band ^ (2 - s) * t ^ (s - 3) * τ_fn j *
                  ((2 * C₂) * L_list⁻¹ * H * m * ζ ^ (0.599 : ℝ) * ratio ^ (1.1 : ℝ)) :=
                mul_le_mul_of_nonneg_left hS_bound_real (by positivity)
            _ = C_bin * b_band ^ (2 - s) * t ^ (s - 3) * ((2 * C₂) * L_list⁻¹ * H * m * ζ ^ (0.599 : ℝ)) *
                  (τ_fn j * ratio ^ (1.1 : ℝ)) := by ring
            _ = P_base * (2 * C₂) * ratio ^ (0.1 : ℝ) := by rw [hτ_rat]; dsimp only [P_base]; ring
            _ ≤ P_base * (2 * C₂) * (r₂ ^ (J - j)) ^ 2 := by gcongr
        calc Real.sqrt _
            ≤ Real.sqrt ((Real.sqrt P_base * Real.sqrt (2 * C₂) * r₂ ^ (J - j)) ^ 2) :=
              Real.sqrt_le_sqrt hle_sq
          _ = Real.sqrt P_base * Real.sqrt (2 * C₂) * r₂ ^ (J - j) := Real.sqrt_sq (by positivity)
      -- Sum `T₂ j` over `j ∈ range (J + 1)`
      have hsupp_T2 : ∀ j : ℕ, j ∉ Finset.range (J + 1) → T₂ j = 0 := fun j hj => by
        dsimp only [T₂]
        refine if_neg fun hlt => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_J j hlt)))
      rw [tsum_eq_sum hsupp_T2]
      calc ∑ j ∈ Finset.range (J + 1), T₂ j
          ≤ ∑ j ∈ Finset.range (J + 1), ENNReal.ofReal (Real.sqrt P_base * Real.sqrt (2 * C₂) * r₂ ^ (J - j)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj : x_fn j < x_cut
            · exact hT2_pt j hj
            · dsimp only [T₂]; rw [if_neg hj]; exact zero_le
        _ = ENNReal.ofReal (Real.sqrt P_base * Real.sqrt (2 * C₂)) *
              ∑ j ∈ Finset.range (J + 1), ENNReal.ofReal (r₂ ^ (J - j)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (Real.sqrt P_base * Real.sqrt (2 * C₂)) *
              ∑ k ∈ Finset.range (J + 1), ENNReal.ofReal (r₂ ^ k) := by
            congr 1
            rw [← Finset.sum_range_reflect (fun k => ENNReal.ofReal (r₂ ^ k)) (J + 1)]
            refine Finset.sum_congr rfl fun j _ => by simp [Nat.add_sub_add_right]
        _ ≤ ENNReal.ofReal (Real.sqrt P_base * Real.sqrt (2 * C₂)) *
              ∑' k : ℕ, ENNReal.ofReal (r₂ ^ k) :=
            mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum _) zero_le
        _ = ENNReal.ofReal (Real.sqrt P_base * Real.sqrt (2 * C₂) * G₂) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hr2_pos.le k)
                (summable_geometric_of_lt_one hr2_pos.le hr2_lt1),
              tsum_geometric_of_lt_one hr2_pos.le hr2_lt1,
              ← ENNReal.ofReal_mul (by positivity)]
    · push Not at hex
      have h0 : ∀ j : ℕ, T₂ j = 0 := fun j => if_neg (not_lt.mpr (hex j))
      simp_rw [h0, tsum_zero]; exact zero_le
  -- Combine Region 1 + Region 2, square, and verify `0.599 - (s * 0.599 - 1) / Q_star > 0.444`!
  have hsum_tot : ∑' j : ℕ, (I j) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (Real.sqrt P_base * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂)) := by
    simp_rw [hsplit_j]
    rw [ENNReal.tsum_add]
    calc (∑' j : ℕ, T₁ j) + (∑' j : ℕ, T₂ j)
        ≤ ENNReal.ofReal (Real.sqrt P_base * Real.sqrt C₁ * G₁) +
          ENNReal.ofReal (Real.sqrt P_base * Real.sqrt (2 * C₂) * G₂) := add_le_add hsum1 hsum2
      _ = ENNReal.ofReal (Real.sqrt P_base * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  calc (∑' j : ℕ, (I j) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ)
      ≤ (ENNReal.ofReal (Real.sqrt P_base * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂))) ^ (2 : ℕ) :=
        pow_le_pow_left' hsum_tot 2
    _ = ENNReal.ofReal (P_base * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂) ^ 2) := by
        rw [sq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : (Real.sqrt P_base * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂)) *
            (Real.sqrt P_base * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂)) =
            (Real.sqrt P_base) ^ 2 * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂) ^ 2 := by ring
        rw [this, Real.sq_sqrt hP_pos.le]
    _ ≤ ENNReal.ofReal (C_tot * b_band ^ (2 - s) * t ^ (s - 3) * L_list⁻¹ * H * m *
          ζ ^ (0.444 : ℝ) * b_band ^ (1 - (s - 1) / Q_star) * H ^ (-(1 / Q_star))) := by
        apply ENNReal.ofReal_le_ofReal
        have hbx_expand : ζ ^ (0.599 : ℝ) * (b_band / x_star) =
            ζ ^ (0.599 - (s * 0.599 - 1) / Q_star) * b_band ^ (1 - (s - 1) / Q_star) * H ^ (-(1 / Q_star)) := by
          have hxstar_inv : x_star⁻¹ =
              b_band ^ (-((s - 1) / Q_star)) * H ^ (-(1 / Q_star)) * ζ ^ (-((s * 0.599 - 1) / Q_star)) := by
            dsimp only [x_star]
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hH.le,
              ← Real.rpow_mul hbb.le, ← Real.rpow_mul hζ_pos.le,
              mul_inv, mul_inv,
              ← Real.rpow_neg hbb.le, ← Real.rpow_neg hH.le, ← Real.rpow_neg hζ_pos.le]
            congr 1; congr 1
            · congr 1; ring
            · congr 1; ring
          rw [div_eq_mul_inv, hxstar_inv]
          have hb_p : b_band * b_band ^ (-((s - 1) / Q_star)) = b_band ^ (1 - (s - 1) / Q_star) := by
            nth_rw 1 [← Real.rpow_one b_band]
            rw [← Real.rpow_add hbb, ← sub_eq_add_neg]
          have hζ_p : ζ ^ (0.599 : ℝ) * ζ ^ (-((s * 0.599 - 1) / Q_star)) =
              ζ ^ (0.599 - (s * 0.599 - 1) / Q_star) := by
            rw [← Real.rpow_add hζ_pos, ← sub_eq_add_neg]
          calc ζ ^ (0.599 : ℝ) * (b_band * (b_band ^ (-((s - 1) / Q_star)) * H ^ (-(1 / Q_star)) * ζ ^ (-((s * 0.599 - 1) / Q_star))))
              = (ζ ^ (0.599 : ℝ) * ζ ^ (-((s * 0.599 - 1) / Q_star))) *
                (b_band * b_band ^ (-((s - 1) / Q_star))) * H ^ (-(1 / Q_star)) := by ring
            _ = _ := by rw [hζ_p, hb_p]
        have hexp_gt : (0.444 : ℝ) ≤ 0.599 - (s * 0.599 - 1) / Q_star := by
          have h1 : (s * 0.599 - 1) / Q_star ≤ 0.155 := by
            rw [div_le_iff₀ hQ_pos]
            dsimp only [Q_star]; linarith
          linarith
        have hζ_bound : ζ ^ (0.599 - (s * 0.599 - 1) / Q_star) ≤ ζ ^ (0.444 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hζ_pos hζ_le1 hexp_gt
        dsimp only [P_base, C_tot]
        calc C_bin * b_band ^ (2 - s) * t ^ (s - 3) * L_list⁻¹ * H * m * ζ ^ (0.599 : ℝ) * (b_band / x_star) *
              (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂) ^ 2
            = (C_bin * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂) ^ 2) *
              b_band ^ (2 - s) * t ^ (s - 3) * L_list⁻¹ * H * m *
              (ζ ^ (0.599 : ℝ) * (b_band / x_star)) := by ring
          _ = (C_bin * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂) ^ 2) *
              b_band ^ (2 - s) * t ^ (s - 3) * L_list⁻¹ * H * m *
              (ζ ^ (0.599 - (s * 0.599 - 1) / Q_star) * b_band ^ (1 - (s - 1) / Q_star) * H ^ (-(1 / Q_star))) := by
              rw [hbx_expand]
          _ ≤ (C_bin * (Real.sqrt C₁ * G₁ + Real.sqrt (2 * C₂) * G₂) ^ 2) *
              b_band ^ (2 - s) * t ^ (s - 3) * L_list⁻¹ * H * m *
              (ζ ^ (0.444 : ℝ) * b_band ^ (1 - (s - 1) / Q_star) * H ^ (-(1 / Q_star))) := by gcongr
          _ = _ := by ring

end CodimTwo.Kakeya
