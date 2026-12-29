-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep8_GWZTail
public import SingletonRect.MatchStep6_StartExp

/-!
# Proposition 2.1 Step 9a: Shear Averages, Exact Projected Gaussian Fourier Identity, and Singleton Vanishing

Establishes the four bridge results connecting the 3D truncated density `h_M` and GWZ tail
estimate `(2.6)` (`MatchStep8_GWZTail`) to the 2D original-scale Gaussian pairing:
1. **Shear & Pack3 change of variables (`lintegral_box_le_shearM`, `lintegral_shearM_le_box`):**
   Relates `A ∈ box (k'+1) 2 b` integrals to `(M, c) ∈ box k' 3 (b + b²) × [-b, b]²` integrals
   via `A = shearM M c` and `projC c ∘ PA M ∘ splitZ k' = PA (shearM M c)`.
2. **Exact 2D Fourier identity for the projected Gaussian mollification (`integral_projDens_gMoll_eq_fourier`):**
   `∫ y, projDens c (gMoll ν t) y ∂ν' = (2π)⁻² * Re ∫ ξ, charFun ν (liftC c ξ) * conj(charFun ν' ξ) * exp(-t² ‖liftC c ξ‖² / 2) dξ`.
3. **Continuity & singleton vanishing (`vanishing_projected_pairing`, `integral_projDens_gMoll_le_tail`):**
   When `∑' i, supFiberL1 c (hBand ν_h (2⁻ⁱ)) < ⊤` and `ν'` is supported on singleton projections
   of `K_M`, `projDens c (gMoll ν_h (2⁻ᴺ))` converges uniformly to a continuous limit vanishing on
   `supp ν'`, hence `∫ projDens c (gMoll ν_h (2^{-N₀})) dν' ≤ ν'(univ) * ∑'_{d ≥ 0} supFiberL1 c (hBand ν_h (2^{-(N₀+d)}))`.
4. **Pointwise 2D Gaussian comparison (`gE_le_fourier_diff_add_tail`):**
   Splits `(2π σ_r²)⁻¹ * gE σ_r (ν_M.map (projC c)) ν'` into `g_M - h_M` swap error,
   2D Fourier difference pairing, and GWZ fine tail.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical

namespace SingletonRect.MatchHelpers

open KPlane

/-! ### Part 1: Matrix Shear (`pack3`, `shearM`) and Fiber Shear (`fiberShear`) -/

/-- Extract row `0` of a `3 × k'` matrix as a vector in `E k'`. -/
def row0 {k' : ℕ} (M : Mat k' 3) : E k' :=
  WithLp.toLp 2 (M 0)

/-- Extract rows `1, 2` of a `3 × k'` matrix as a `2 × k'` matrix. -/
def tail2 {k' : ℕ} (M : Mat k' 3) : Mat k' 2 :=
  Matrix.of fun (i : Fin 2) (j : Fin k') ↦ M i.succ j

/-- The sheared `2 × (k'+1)` matrix associated to `M ∈ Mat k' 3` and `c ∈ E 2`. -/
def shearM {k' : ℕ} (M : Mat k' 3) (c : E 2) : Mat (k' + 1) 2 :=
  shearA (row0 M) c (tail2 M)

lemma pack3_row0_tail2 {k' : ℕ} (M : Mat k' 3) : pack3 (row0 M) (tail2 M) = M := by
  ext i j
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> rfl

lemma row0_pack3 {k' : ℕ} (r : E k') (B2 : Mat k' 2) : row0 (pack3 r B2) = r := by
  ext j; rfl

lemma tail2_pack3 {k' : ℕ} (r : E k') (B2 : Mat k' 2) : tail2 (pack3 r B2) = B2 := by
  ext i j; rfl

lemma shearM_pack3 {k' : ℕ} (r : E k') (c : E 2) (B2 : Mat k' 2) :
    shearM (pack3 r B2) c = shearA r c B2 := by
  simp [shearM, row0_pack3, tail2_pack3]

lemma projC_comp_PA_M {k' : ℕ} (M : Mat k' 3) (c : E 2) (x : Z (k' + 1) 2) :
    projC c (PA M (splitZ k' x)) = PA (shearM M c) x := by
  conv_lhs => rw [← pack3_row0_tail2 M]
  exact projC_comp_PA_pack3 (row0 M) c (tail2 M) x

lemma continuous_shearM {k' : ℕ} :
    Continuous (fun p : Mat k' 3 × E 2 ↦ shearM p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  refine Fin.cases ?_ (fun a ↦ ?_) j
  · exact (PiLp.continuous_apply 2 _ i).comp continuous_snd
  · exact (continuous_fst.matrix_elem i.succ a).sub
      (((PiLp.continuous_apply 2 _ i).comp continuous_snd).mul (continuous_fst.matrix_elem 0 a))

lemma continuous_liftC (c : E 2) : Continuous (liftC c) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.cases ?_ (fun a ↦ ?_) i
  · exact (Continuous.inner continuous_const continuous_id).neg
  · exact PiLp.continuous_apply 2 _ a

/-- `pack3 : E k' × Mat k' 2 → Mat k' 3` preserves Lebesgue measure. -/
lemma measurePreserving_pack3 {k' : ℕ} :
    MeasurePreserving (fun p : E k' × Mat k' 2 ↦ pack3 p.1 p.2)
      ((volume : Measure (E k')).prod (volume : Measure (Mat k' 2)))
      (volume : Measure (Mat k' 3)) := by
  let eRow : (Fin 3 → Fin k' → ℝ) ≃ᵐ (Fin k' → ℝ) × (Fin 2 → Fin k' → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Fin k' → ℝ) 0
  have heRow_mp : MeasurePreserving eRow.symm
      ((volume : Measure (Fin k' → ℝ)).prod (volume : Measure (Mat k' 2)))
      (volume : Measure (Mat k' 3)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ Fin k' → ℝ) 0).symm
  have h1 : MeasurePreserving (Prod.map (WithLp.ofLp : E k' → Fin k' → ℝ) (id : Mat k' 2 → Mat k' 2))
      ((volume : Measure (E k')).prod (volume : Measure (Mat k' 2)))
      ((volume : Measure (Fin k' → ℝ)).prod (volume : Measure (Mat k' 2))) :=
    (PiLp.volume_preserving_ofLp (Fin k')).prod (MeasurePreserving.id _)
  have hcomp := heRow_mp.comp h1
  have hEq : (fun p : E k' × Mat k' 2 ↦ pack3 p.1 p.2) =
      eRow.symm ∘ Prod.map (WithLp.ofLp : E k' → Fin k' → ℝ) (id : Mat k' 2 → Mat k' 2) := by
    ext ⟨r, B2⟩ i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> rfl
  rw [hEq]
  exact hcomp

private lemma volume_box_Ek (k' : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (volume : Measure (E k')) {r : E k' | ∀ j : Fin k', |r j| ≤ b} = ENNReal.ofReal ((2 * b) ^ k') := by
  have hmp := PiLp.volume_preserving_ofLp (Fin k')
  have hset : {r : E k' | ∀ j : Fin k', |r j| ≤ b} =
      (WithLp.ofLp : E k' → Fin k' → ℝ) ⁻¹' (Set.univ.pi fun _ : Fin k' ↦ Icc (-b) b) := by
    ext r; simp only [mem_setOf_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
  rw [hset, hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin k' ↦ (volume : Measure ℝ)) (Set.univ.pi fun _ : Fin k' ↦ Icc (-b) b) = _
  rw [Measure.pi_pi, Real.volume_Icc]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ b - -b)]
  congr 2; ring

/-- Upper-bounding a `box (k'+1) 2 b` integral by an `(M, c) ∈ box k' 3 (b + b²) × [-b, b]²`
integral via `A = shearM M c`. -/
lemma lintegral_box_le_shearM {k' : ℕ} {b : ℝ} (hb : 0 < b)
    {Φ : Mat (k' + 1) 2 → ℝ≥0∞} (hΦ : Measurable Φ) :
    ENNReal.ofReal ((2 * b) ^ k') * ∫⁻ A in box (k' + 1) 2 b, Φ A ∂volume ≤
      ∫⁻ M in box k' 3 (b + b ^ 2), ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
        Φ (shearM M c) ∂volume ∂volume := by
  set b' : ℝ := b + b ^ 2
  have hb_le : b ≤ b' := by dsimp [b']; nlinarith
  let boxR : Set (E k') := {r : E k' | ∀ j : Fin k', |r j| ≤ b}
  let box2 : Set (E 2) := {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}
  have hboxR_meas : MeasurableSet boxR := by
    have hEq : boxR = ⋂ j : Fin k', {r : E k' | |r j| ≤ b} := by ext r; simp [boxR]
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ j)) continuous_const).measurableSet
  have hbox2_meas : MeasurableSet box2 := by
    have hEq : box2 = ⋂ i : Fin 2, {c : E 2 | |c i| ≤ b} := by ext c; simp [box2]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const).measurableSet
  have hboxA_meas : MeasurableSet (box (k' + 1) 2 b) := by
    have hEq : box (k' + 1) 2 b = ⋂ (i : Fin 2) (j : Fin (k' + 1)), {A : Mat (k' + 1) 2 | |A i j| ≤ b} := by
      ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const).measurableSet
  have hboxM_meas : MeasurableSet (box k' 3 b') := by
    have hEq : box k' 3 b' = ⋂ (i : Fin 3) (j : Fin k'), {M : Mat k' 3 | |M i j| ≤ b'} := by
      ext M; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const).measurableSet
  have hboxR_vol : (volume : Measure (E k')) boxR = ENNReal.ofReal ((2 * b) ^ k') :=
    volume_box_Ek k' hb.le
  have hstep_r : ∀ r ∈ boxR,
      ∫⁻ A in box (k' + 1) 2 b, Φ A ∂volume ≤
        ∫⁻ B2 in box k' 2 b', ∫⁻ c in box2, Φ (shearA r c B2) ∂volume ∂volume := by
    intro r hr
    have hmp := measurePreserving_shearA r
    have hEq : ∫⁻ A in box (k' + 1) 2 b, Φ A ∂volume =
        ∫⁻ p : E 2 × Mat k' 2, (box (k' + 1) 2 b).indicator Φ (shearA r p.1 p.2) ∂(volume.prod volume) := by
      rw [← lintegral_indicator hboxA_meas]
      exact (hmp.lintegral_comp (hΦ.indicator hboxA_meas)).symm
    rw [hEq]
    have hsymm := lintegral_prod_symm (μ := (volume : Measure (E 2))) (ν := (volume : Measure (Mat k' 2)))
      (f := fun p : E 2 × Mat k' 2 ↦ (box (k' + 1) 2 b).indicator Φ (shearA r p.1 p.2))
      ((hΦ.indicator hboxA_meas).comp (continuous_shearA_fixed r).measurable).aemeasurable
    rw [hsymm]
    have hboxB_meas : MeasurableSet (box k' 2 b') := by
      have hEqB : box k' 2 b' = ⋂ (i : Fin 2) (j : Fin k'), {B : Mat k' 2 | |B i j| ≤ b'} := by ext B; simp [box]
      rw [hEqB]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const).measurableSet
    rw [← lintegral_indicator hboxB_meas]
    refine lintegral_mono fun B2 ↦ ?_
    by_cases hB2 : B2 ∈ box k' 2 b'
    · rw [indicator_of_mem hB2, ← lintegral_indicator hbox2_meas]
      refine lintegral_mono fun c ↦ ?_
      by_cases hc : c ∈ box2
      · rw [indicator_of_mem hc]
        exact indicator_le_self _ _ _
      · rw [indicator_of_notMem hc]
        have hnotA : shearA r c B2 ∉ box (k' + 1) 2 b := by
          intro hA; apply hc; intro i
          simpa [shearA] using hA i 0
        rw [indicator_of_notMem hnotA]
    · rw [indicator_of_notMem hB2]
      have hzero : ∀ c : E 2, (box (k' + 1) 2 b).indicator Φ (shearA r c B2) = 0 := by
        intro c
        have hnotA : shearA r c B2 ∉ box (k' + 1) 2 b := by
          intro hA; apply hB2; intro i j
          have hc_i : |c i| ≤ b := by simpa [shearA] using hA i 0
          have hA_ij : |B2 i j - c i * r j| ≤ b := by simpa [shearA] using hA i j.succ
          have hr_j : |r j| ≤ b := hr j
          have htri : |B2 i j| ≤ |B2 i j - c i * r j| + |c i * r j| := by
            have := abs_add_le (B2 i j - c i * r j) (c i * r j)
            rwa [sub_add_cancel] at this
          rw [abs_mul] at htri
          have hmul : |c i| * |r j| ≤ b ^ 2 := by nlinarith [abs_nonneg (c i), abs_nonneg (r j)]
          dsimp [b']; linarith
        rw [indicator_of_notMem hnotA]
      simp [hzero]
  have hinner_meas : Measurable fun M : Mat k' 3 ↦ ∫⁻ c in box2, Φ (shearM M c) ∂volume :=
    (hΦ.comp continuous_shearM.measurable).lintegral_prod_right'
  have hpack_sub : boxR ×ˢ box k' 2 b' ⊆ (fun p : E k' × Mat k' 2 ↦ pack3 p.1 p.2) ⁻¹' box k' 3 b' := by
    rintro ⟨r, B2⟩ ⟨hr, hB2⟩ i j
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · exact (hr j).trans hb_le
    · exact hB2 a j
  calc ENNReal.ofReal ((2 * b) ^ k') * ∫⁻ A in box (k' + 1) 2 b, Φ A ∂volume
      = ∫⁻ _r in boxR, ∫⁻ A in box (k' + 1) 2 b, Φ A ∂volume ∂volume := by
          rw [setLIntegral_const, hboxR_vol, mul_comm]
    _ ≤ ∫⁻ r in boxR, ∫⁻ B2 in box k' 2 b', ∫⁻ c in box2, Φ (shearA r c B2) ∂volume ∂volume ∂volume :=
          setLIntegral_mono' hboxR_meas hstep_r
    _ = ∫⁻ p in boxR ×ˢ box k' 2 b', ∫⁻ c in box2, Φ (shearM (pack3 p.1 p.2) c) ∂volume ∂(volume.prod volume) := by
          rw [← Measure.prod_restrict]
          have hprod := lintegral_prod (μ := volume.restrict boxR) (ν := volume.restrict (box k' 2 b'))
            (f := fun p : E k' × Mat k' 2 ↦ ∫⁻ c in box2, Φ (shearM (pack3 p.1 p.2) c) ∂volume)
            (hinner_meas.comp continuous_pack3.measurable).aemeasurable
          rw [hprod]; simp only [shearM_pack3]
    _ ≤ ∫⁻ p in (fun p : E k' × Mat k' 2 ↦ pack3 p.1 p.2) ⁻¹' box k' 3 b',
          ∫⁻ c in box2, Φ (shearM (pack3 p.1 p.2) c) ∂volume ∂(volume.prod volume) :=
          lintegral_mono_set hpack_sub
    _ = ∫⁻ M in box k' 3 b', ∫⁻ c in box2, Φ (shearM M c) ∂volume ∂volume := by
          rw [← lintegral_indicator hboxM_meas,
            ← measurePreserving_pack3.lintegral_comp (hinner_meas.indicator hboxM_meas),
            ← lintegral_indicator (continuous_pack3.measurable hboxM_meas)]
          refine lintegral_congr fun p ↦ ?_
          by_cases hp : pack3 p.1 p.2 ∈ box k' 3 b'
          · rw [indicator_of_mem (show p ∈ (fun q : E k' × Mat k' 2 ↦ pack3 q.1 q.2) ⁻¹' box k' 3 b' from hp),
              indicator_of_mem hp]
          · rw [indicator_of_notMem (show p ∉ (fun q : E k' × Mat k' 2 ↦ pack3 q.1 q.2) ⁻¹' box k' 3 b' from hp),
              indicator_of_notMem hp]

/-- Upper-bounding an `(M, c) ∈ box k' 3 b' × [-b, b]²` integral by `(2 b')^k' * ∫⁻ A, Ψ A`. -/
lemma lintegral_shearM_le_box {k' : ℕ} {b b' : ℝ} (hb' : 0 < b')
    {Ψ : Mat (k' + 1) 2 → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, Ψ (shearM M c) ∂volume ∂volume ≤
      ENNReal.ofReal ((2 * b') ^ k') * ∫⁻ A : Mat (k' + 1) 2, Ψ A ∂volume := by
  let boxR' : Set (E k') := {r : E k' | ∀ j : Fin k', |r j| ≤ b'}
  have hboxM_meas : MeasurableSet (box k' 3 b') := by
    have hEq : box k' 3 b' = ⋂ (i : Fin 3) (j : Fin k'), {M : Mat k' 3 | |M i j| ≤ b'} := by ext M; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const).measurableSet
  have hboxR'_meas : MeasurableSet boxR' := by
    have hEq : boxR' = ⋂ j : Fin k', {r : E k' | |r j| ≤ b'} := by ext r; simp [boxR']
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ j)) continuous_const).measurableSet
  have hboxR'_vol : (volume : Measure (E k')) boxR' = ENNReal.ofReal ((2 * b') ^ k') :=
    volume_box_Ek k' hb'.le
  have hinner_meas : Measurable fun M : Mat k' 3 ↦
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, Ψ (shearM M c) ∂volume :=
    (hΨ.comp continuous_shearM.measurable).lintegral_prod_right'
  have hpre_sub : (fun p : E k' × Mat k' 2 ↦ pack3 p.1 p.2) ⁻¹' box k' 3 b' ⊆ boxR' ×ˢ univ := by
    rintro ⟨r, B2⟩ hp
    refine ⟨fun j ↦ ?_, trivial⟩
    simpa [pack3] using hp 0 j
  calc ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, Ψ (shearM M c) ∂volume ∂volume
      = ∫⁻ p in (fun p : E k' × Mat k' 2 ↦ pack3 p.1 p.2) ⁻¹' box k' 3 b',
          ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, Ψ (shearM (pack3 p.1 p.2) c) ∂volume ∂(volume.prod volume) := by
          rw [← lintegral_indicator hboxM_meas,
            ← measurePreserving_pack3.lintegral_comp (hinner_meas.indicator hboxM_meas),
            ← lintegral_indicator (continuous_pack3.measurable hboxM_meas)]
          refine lintegral_congr fun p ↦ ?_
          by_cases hp : pack3 p.1 p.2 ∈ box k' 3 b'
          · rw [indicator_of_mem hp,
              indicator_of_mem (show p ∈ (fun q : E k' × Mat k' 2 ↦ pack3 q.1 q.2) ⁻¹' box k' 3 b' from hp)]
          · rw [indicator_of_notMem hp,
              indicator_of_notMem (show p ∉ (fun q : E k' × Mat k' 2 ↦ pack3 q.1 q.2) ⁻¹' box k' 3 b' from hp)]
    _ ≤ ∫⁻ p in boxR' ×ˢ (univ : Set (Mat k' 2)),
          ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, Ψ (shearM (pack3 p.1 p.2) c) ∂volume ∂(volume.prod volume) :=
          lintegral_mono_set hpre_sub
    _ = ∫⁻ r in boxR', ∫⁻ B2 : Mat k' 2,
          ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, Ψ (shearA r c B2) ∂volume ∂volume ∂volume := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
          have hprod := lintegral_prod (μ := volume.restrict boxR') (ν := (volume : Measure (Mat k' 2)))
            (f := fun p : E k' × Mat k' 2 ↦
              ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, Ψ (shearM (pack3 p.1 p.2) c) ∂volume)
            (hinner_meas.comp continuous_pack3.measurable).aemeasurable
          rw [hprod]; simp only [shearM_pack3]
    _ ≤ ∫⁻ r in boxR', ∫⁻ B2 : Mat k' 2, ∫⁻ c : E 2, Ψ (shearA r c B2) ∂volume ∂volume ∂volume :=
          setLIntegral_mono' hboxR'_meas fun r _ ↦ lintegral_mono fun B2 ↦ setLIntegral_le_lintegral _ _
    _ = ∫⁻ _r in boxR', ∫⁻ A : Mat (k' + 1) 2, Ψ A ∂volume ∂volume := by
          refine setLIntegral_congr_fun hboxR'_meas fun r _ ↦ ?_
          have hsymm := lintegral_prod_symm (μ := (volume : Measure (E 2))) (ν := (volume : Measure (Mat k' 2)))
            (f := fun p : E 2 × Mat k' 2 ↦ Ψ (shearA r p.1 p.2))
            (hΨ.comp (continuous_shearA_fixed r).measurable).aemeasurable
          rw [← hsymm]
          exact (measurePreserving_shearA r).lintegral_comp hΨ
    _ = ENNReal.ofReal ((2 * b') ^ k') * ∫⁻ A : Mat (k' + 1) 2, Ψ A ∂volume := by
          rw [setLIntegral_const, hboxR'_vol, mul_comm]

/-- Volume-preserving fiber shear equivalence `ℝ × E 2 ≃ᵐ E 3` sending `(u, y)` to `(u, y + c u)`. -/
def fiberShear (c : E 2) : ℝ × E 2 ≃ᵐ E 3 where
  toFun p := WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) p.1 (fun i : Fin 2 ↦ p.2 i + c i * p.1))
  invFun x := (x 0, projC c x)
  left_inv p := by
    ext
    · rfl
    · simp [projC]
  right_inv x := by
    ext i
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · rfl
    · simp [projC]
  measurable_toFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).measurable
    refine Fin.cases continuous_fst (fun a ↦ ?_) i
    exact ((PiLp.continuous_apply 2 _ a).comp continuous_snd).add (continuous_const.mul continuous_fst)
  measurable_invFun :=
    (PiLp.continuous_apply 2 _ 0).measurable.prodMk (continuous_projC c).measurable

lemma measurePreserving_fiberShear (c : E 2) :
    MeasurePreserving (fiberShear c) ((volume : Measure ℝ).prod (volume : Measure (E 2)))
      (volume : Measure (E 3)) := by
  let e3 : E 3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
  have he3_mp : MeasurePreserving e3 (volume : Measure (E 3))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).comp (PiLp.volume_preserving_ofLp (Fin 3))
  have h2_mp : MeasurePreserving (Prod.map (id : ℝ → ℝ) (WithLp.ofLp : E 2 → Fin 2 → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (E 2)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (MeasurePreserving.id _).prod (PiLp.volume_preserving_ofLp (Fin 2))
  let sh : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) := fun p ↦ (p.1, fun i ↦ p.2 i + c i * p.1)
  have hsh_m : Measurable sh :=
    measurable_fst.prodMk (Measurable.of_eval fun i : Fin 2 ↦
      ((measurable_pi_apply i).comp measurable_snd).add (measurable_const.mul measurable_fst))
  have hsh_mp : MeasurePreserving sh
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) := by
    refine ⟨hsh_m, Measure.ext fun S hS ↦ ?_⟩
    rw [Measure.map_apply hsh_m hS, Measure.prod_apply (hsh_m hS), Measure.prod_apply hS]
    refine lintegral_congr fun u ↦ ?_
    let shift : Fin 2 → ℝ := fun i ↦ c i * u
    have hpre : Prod.mk u ⁻¹' (sh ⁻¹' S) = (fun v : Fin 2 → ℝ ↦ v + shift) ⁻¹' (Prod.mk u ⁻¹' S) := by
      ext v; rfl
    rw [hpre]
    exact (measurePreserving_add_right (volume : Measure (Fin 2 → ℝ)) shift).measure_preimage
      (hS.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
  have hcomp := he3_mp.symm.comp (hsh_mp.comp h2_mp)
  have hEq : (fiberShear c : ℝ × E 2 → E 3) =
      e3.symm ∘ sh ∘ Prod.map id (WithLp.ofLp : E 2 → Fin 2 → ℝ) := by
    ext ⟨u, y⟩ i
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> rfl
  rw [hEq]
  exact hcomp

/-! ### Part 2: Exact 2D Fourier Identity for `projDens c (gMoll ν t)` -/

/-- Elementary 1D complex Gaussian Fourier integral:
`∫ x : ℝ, exp(-a * x² - i * β * x) = √(π / a) * exp(-β² / (4 * a))` for `a > 0`. -/
lemma integral_cexp_neg_mul_sq_sub_I {a : ℝ} (ha : 0 < a) (β : ℝ) :
    ∫ x : ℝ, Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2) - ((β * x : ℝ) : ℂ) * Complex.I) ∂volume =
      ((Real.sqrt (Real.pi / a) * Real.exp (-(β ^ 2 / (4 * a))) : ℝ) : ℂ) := by
  have hsq : ∀ x : ℝ,
      -((a : ℂ) * (x : ℂ) ^ 2) - ((β * x : ℝ) : ℂ) * Complex.I =
        ((-(β ^ 2 / (4 * a)) : ℝ) : ℂ) + -((a : ℂ) * ((x : ℂ) + ((β / (2 * a) : ℝ) : ℂ) * Complex.I) ^ 2) := by
    intro x
    push_cast
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hstep : -((a : ℂ) * ((x : ℂ) + (β : ℂ) / (2 * (a : ℂ)) * Complex.I) ^ 2) =
        -((a : ℂ) * (x : ℂ) ^ 2) - (β : ℂ) * (x : ℂ) * Complex.I -
          (β : ℂ) ^ 2 / (4 * (a : ℂ)) * Complex.I ^ 2 := by
      field_simp [ha0]; ring
    rw [hstep, hI2]; ring
  have hrew : ∀ x : ℝ,
      Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2) - ((β * x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(β ^ 2 / (4 * a)) : ℝ) : ℂ)) *
          Complex.exp (-((a : ℂ) * ((x : ℂ) + ((β / (2 * a) : ℝ) : ℂ) * Complex.I) ^ 2)) := fun x ↦ by
    rw [hsq x, Complex.exp_add]
  simp_rw [hrew, integral_const_mul]
  have hG := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I
    (b := (a : ℂ)) (by simpa using ha) (β / (2 * a))
  have hEqG : (∫ x : ℝ, Complex.exp (-((a : ℂ) * ((x : ℂ) + ((β / (2 * a) : ℝ) : ℂ) * Complex.I) ^ 2))) =
      ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) := by
    simpa [neg_mul] using hG
  rw [hEqG, ← Complex.ofReal_exp, ← Complex.ofReal_div]
  have hsqrt : (((Real.pi / a : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity)]
  rw [hsqrt, Complex.ofReal_mul, mul_comm]

/-- Pointwise 2D Gaussian Fourier identity for the fiber integral of a 3D Gaussian:
both sides equal `(2π t²)⁻¹ (1 + ‖c‖²)^{-1/2} exp(-(‖d‖² - ⟨d, c⟩²/(1 + ‖c‖²)) / (2 t²))`. -/
lemma projDens_gaussian3_eq_fourier (c d : E 2) {t : ℝ} (ht : 0 < t) :
    (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
      ∫ s : ℝ, Real.exp (-‖WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) s (fun i : Fin 2 ↦ d i + c i * s))‖ ^ 2 / (2 * t ^ 2)) ∂volume =
    ((2 * Real.pi) ^ (-(2 : ℝ)) : ℝ) *
      (∫ ξ : E 2, Complex.exp (-((inner ℝ d ξ : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-(t ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) : ℝ) ∂volume).re := by
  set D : ℝ := 1 + ‖c‖ ^ 2
  have hD : 0 < D := by positivity
  set Q : ℝ := ‖d‖ ^ 2 - (inner ℝ d c) ^ 2 / D
  -- 1. Evaluate LHS directly by completing the square in `s`.
  have hLHS : (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
      ∫ s : ℝ, Real.exp (-‖WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) s (fun i : Fin 2 ↦ d i + c i * s))‖ ^ 2 / (2 * t ^ 2)) ∂volume =
      (2 * Real.pi * t ^ 2)⁻¹ * D ^ (-(1 : ℝ) / 2) * Real.exp (-Q / (2 * t ^ 2)) := by
    have hnorm_sq : ∀ s : ℝ,
        ‖WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) s (fun i : Fin 2 ↦ d i + c i * s))‖ ^ 2 =
          D * (s + inner ℝ d c / D) ^ 2 + Q := by
      intro s
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      dsimp [D, Q]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
      have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
      rw [h1, h2]
      simp only [Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
      have hD' : (1 : ℝ) + ((c 0) ^ 2 + (c 1) ^ 2) ≠ 0 := by positivity
      field_simp [hD']; ring
    have hrew : ∀ s : ℝ,
        Real.exp (-‖WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) s (fun i : Fin 2 ↦ d i + c i * s))‖ ^ 2 / (2 * t ^ 2)) =
          Real.exp (-Q / (2 * t ^ 2)) * Real.exp (-(D / (2 * t ^ 2)) * (s + inner ℝ d c / D) ^ 2) := fun s ↦ by
      rw [hnorm_sq s, ← Real.exp_add]; congr 1; ring
    simp_rw [hrew, integral_const_mul,
      integral_add_right_eq_self (fun s : ℝ ↦ Real.exp (-(D / (2 * t ^ 2)) * s ^ 2)) (inner ℝ d c / D),
      integral_gaussian (D / (2 * t ^ 2))]
    have h1 : Real.sqrt (Real.pi / (D / (2 * t ^ 2))) = (2 * Real.pi * t ^ 2) ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 2) := by
      rw [div_div_eq_mul_div, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hD.le,
        neg_div, Real.rpow_neg hD.le, div_eq_mul_inv]
      congr 2; ring
    rw [h1]
    have h2 : (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t ^ 2) ^ ((1 : ℝ) / 2) =
        (2 * Real.pi * t ^ 2)⁻¹ := by
      rw [← Real.rpow_add (by positivity), show -(3 : ℝ) / 2 + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
    calc (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
          (Real.exp (-Q / (2 * t ^ 2)) * ((2 * Real.pi * t ^ 2) ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 2)))
        = ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t ^ 2) ^ ((1 : ℝ) / 2)) *
            D ^ (-(1 : ℝ) / 2) * Real.exp (-Q / (2 * t ^ 2)) := by ring
      _ = _ := by rw [h2]
  -- 2. Evaluate RHS by diagonalizing `‖liftC c ξ‖² = ‖ξ‖² + ⟨c, ξ⟩²` via a 2D rotation!
  have hRHS : ((2 * Real.pi) ^ (-(2 : ℝ)) : ℝ) *
      (∫ ξ : E 2, Complex.exp (-((inner ℝ d ξ : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-(t ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) : ℝ) ∂volume).re =
      (2 * Real.pi * t ^ 2)⁻¹ * D ^ (-(1 : ℝ) / 2) * Real.exp (-Q / (2 * t ^ 2)) := by
    let e₁ : E 2 := if hc : c = 0 then WithLp.toLp 2 ![1, 0] else ‖c‖⁻¹ • c
    let e₂ : E 2 := if hc : c = 0 then WithLp.toLp 2 ![0, 1] else ‖c‖⁻¹ • WithLp.toLp 2 ![-(c 1), c 0]
    have he₁_norm : ‖e₁‖ = 1 := by
      dsimp [e₁]; split_ifs with hc
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
    have he₂_norm : ‖e₂‖ = 1 := by
      dsimp [e₂]; split_ifs with hc
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
      · have hnorm_perp : ‖WithLp.toLp 2 ![-(c 1), c 0]‖ = ‖c‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [Real.norm_eq_abs]; ring_nf
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hnorm_perp,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
    have he_ortho : inner ℝ e₁ e₂ = 0 := by
      dsimp [e₁, e₂]; split_ifs with hc
      · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
      · rw [inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, conj_trivial]
        ring
    have hc_e₁ : inner ℝ c e₁ = ‖c‖ := by
      dsimp [e₁]; split_ifs with hc
      · subst hc; simp
      · rw [inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hc]
    have hc_e₂ : inner ℝ c e₂ = 0 := by
      dsimp [e₂]; split_ifs with hc
      · subst hc; simp
      · rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, conj_trivial]
        ring
    let Rlin : E 2 →ₗ[ℝ] E 2 :=
      { toFun := fun u ↦ u 0 • e₁ + u 1 • e₂
        map_add' := fun u v ↦ by simp [add_smul]; abel
        map_smul' := fun r u ↦ by simp [smul_add, mul_smul] }
    have hR_iso : ∀ u : E 2, ‖Rlin u‖ = ‖u‖ := by
      intro u
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖u 0 • e₁ + u 1 • e₂‖ ^ 2 = ‖u‖ ^ 2
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, he_ortho, mul_zero, mul_zero, mul_zero, add_zero,
        norm_smul, norm_smul, he₁_norm, he₂_norm, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    let R : E 2 ≃ₗᵢ[ℝ] E 2 :=
      LinearIsometryEquiv.ofSurjective ⟨Rlin, hR_iso⟩
        (LinearMap.surjective_of_injective (LinearIsometry.injective ⟨Rlin, hR_iso⟩))
    have hR_mp : MeasurePreserving R (volume : Measure (E 2)) volume := R.measurePreserving
    have hlift_R : ∀ u : E 2, ‖liftC c (R u)‖ ^ 2 = D * (u 0) ^ 2 + (u 1) ^ 2 := by
      intro u
      have h1 : ‖liftC c (R u)‖ ^ 2 = (inner ℝ c (R u)) ^ 2 + ‖R u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp [liftC, Real.norm_eq_abs, sq_abs]
      have h2 : inner ℝ c (R u) = ‖c‖ * u 0 := by
        change inner ℝ c (u 0 • e₁ + u 1 • e₂) = ‖c‖ * u 0
        rw [inner_add_right, inner_smul_right, inner_smul_right, hc_e₁, hc_e₂, mul_zero, add_zero, mul_comm]
      have h3 : ‖R u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
        rw [R.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      rw [h1, h2, h3]; dsimp [D]; ring
    set β₁ : ℝ := inner ℝ d e₁
    set β₂ : ℝ := inner ℝ d e₂
    have hinner_R : ∀ u : E 2, inner ℝ d (R u) = β₁ * u 0 + β₂ * u 1 := by
      intro u
      change inner ℝ d (u 0 • e₁ + u 1 • e₂) = β₁ * u 0 + β₂ * u 1
      rw [inner_add_right, inner_smul_right, inner_smul_right]; dsimp [β₁, β₂]; ring
    have hd_parseval : β₁ ^ 2 + β₂ ^ 2 = ‖d‖ ^ 2 := by
      have hsym : ∀ v : E 2, inner ℝ (R.symm d) v = inner ℝ d (R v) := fun v ↦ by
        rw [← R.inner_map_map (R.symm d) v, R.apply_symm_apply]
      have h0 : (R.symm d) 0 = β₁ := by
        have := hsym (WithLp.toLp 2 ![1, 0])
        rw [PiLp.inner_apply, Fin.sum_univ_two] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply,
          conj_trivial, mul_one, mul_zero, add_zero] at this
        rw [hinner_R] at this; simpa using this
      have h0' : (R.symm d) 1 = β₂ := by
        have := hsym (WithLp.toLp 2 ![0, 1])
        rw [PiLp.inner_apply, Fin.sum_univ_two] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply,
          conj_trivial, mul_one, mul_zero, zero_add] at this
        rw [hinner_R] at this; simpa using this
      rw [← R.symm.norm_map d, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h0']
      simp [Real.norm_eq_abs]
    have hQ_parseval : β₁ ^ 2 / D + β₂ ^ 2 = Q := by
      have hβ₁_dc : ‖c‖ ^ 2 * β₁ ^ 2 = (inner ℝ d c) ^ 2 := by
        dsimp [β₁, e₁]; split_ifs with hc
        · subst hc; simp
        · rw [inner_smul_right, mul_pow, inv_pow, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)), one_mul]
      dsimp [Q, D]
      have hD' : 1 + ‖c‖ ^ 2 ≠ 0 := by positivity
      field_simp [hD']
      nlinarith [hd_parseval, hβ₁_dc]
    let e2 : E 2 ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
    have he2_mp : MeasurePreserving e2 (volume : Measure (E 2)) ((volume : Measure ℝ).prod volume) :=
      (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
    have hInt_eq : (∫ ξ : E 2, Complex.exp (-((inner ℝ d ξ : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-(t ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) : ℝ) ∂volume) =
        ((Real.sqrt (Real.pi / (t ^ 2 * D / 2)) * Real.exp (-(β₁ ^ 2 / (4 * (t ^ 2 * D / 2)))) : ℝ) : ℂ) *
        ((Real.sqrt (Real.pi / (t ^ 2 / 2)) * Real.exp (-(β₂ ^ 2 / (4 * (t ^ 2 / 2)))) : ℝ) : ℂ) := by
      rw [← hR_mp.integral_comp R.toHomeomorph.measurableEmbedding]
      have hfactor : ∀ u : E 2,
          Complex.exp (-((inner ℝ d (R u) : ℝ) : ℂ) * Complex.I) *
            (Real.exp (-(t ^ 2 * ‖liftC c (R u)‖ ^ 2) / 2) : ℝ) =
          Complex.exp (-(((t ^ 2 * D / 2 : ℝ) : ℂ) * (u 0 : ℂ) ^ 2) - ((β₁ * u 0 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((t ^ 2 / 2 : ℝ) : ℂ) * (u 1 : ℂ) ^ 2) - ((β₂ * u 1 : ℝ) : ℂ) * Complex.I) := by
        intro u
        rw [hlift_R u, hinner_R u, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hfactor]
      have hcomp := he2_mp.integral_comp e2.measurableEmbedding
        (fun p : ℝ × ℝ ↦
          Complex.exp (-(((t ^ 2 * D / 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 2) - ((β₁ * p.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((t ^ 2 / 2 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2) - ((β₂ * p.2 : ℝ) : ℂ) * Complex.I))
      change ∫ u : E 2,
          (fun p : ℝ × ℝ ↦
            Complex.exp (-(((t ^ 2 * D / 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 2) - ((β₁ * p.1 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((t ^ 2 / 2 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2) - ((β₂ * p.2 : ℝ) : ℂ) * Complex.I)) (e2 u) ∂volume = _
      rw [hcomp, MeasureTheory.integral_prod_mul
        (f := fun x : ℝ ↦ Complex.exp (-(((t ^ 2 * D / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) - ((β₁ * x : ℝ) : ℂ) * Complex.I))
        (g := fun y : ℝ ↦ Complex.exp (-(((t ^ 2 / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) - ((β₂ * y : ℝ) : ℂ) * Complex.I))]
      rw [integral_cexp_neg_mul_sq_sub_I (by positivity) β₁,
        integral_cexp_neg_mul_sq_sub_I (by positivity) β₂]
    rw [hInt_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsqrt_prod : Real.sqrt (Real.pi / (t ^ 2 * D / 2)) * Real.sqrt (Real.pi / (t ^ 2 / 2)) =
        (2 * Real.pi / t ^ 2) * D ^ (-(1 : ℝ) / 2) := by
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow]
      have h1 : Real.pi / (t ^ 2 * D / 2) * (Real.pi / (t ^ 2 / 2)) = (2 * Real.pi / t ^ 2) ^ 2 * D⁻¹ := by
        field_simp [ht.ne', hD.ne']
      rw [h1, Real.mul_rpow (sq_nonneg _) (inv_nonneg.mpr hD.le),
        ← Real.rpow_natCast (2 * Real.pi / t ^ 2) 2, ← Real.rpow_mul (by positivity),
        Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
        Real.inv_rpow hD.le, neg_div, Real.rpow_neg hD.le]
    have hexp_prod : Real.exp (-(β₁ ^ 2 / (4 * (t ^ 2 * D / 2)))) * Real.exp (-(β₂ ^ 2 / (4 * (t ^ 2 / 2)))) =
        Real.exp (-Q / (2 * t ^ 2)) := by
      rw [← Real.exp_add]; congr 1
      rw [← hQ_parseval]
      field_simp [ht.ne', hD.ne']; ring
    have hpi2 : (2 * Real.pi) ^ (-(2 : ℝ)) * (2 * Real.pi / t ^ 2) = (2 * Real.pi * t ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
      field_simp [Real.pi_pos.ne', ht.ne']
    calc (2 * Real.pi) ^ (-(2 : ℝ)) *
          (Real.sqrt (Real.pi / (t ^ 2 * D / 2)) * Real.exp (-(β₁ ^ 2 / (4 * (t ^ 2 * D / 2)))) *
            (Real.sqrt (Real.pi / (t ^ 2 / 2)) * Real.exp (-(β₂ ^ 2 / (4 * (t ^ 2 / 2))))))
        = (2 * Real.pi) ^ (-(2 : ℝ)) *
            ((Real.sqrt (Real.pi / (t ^ 2 * D / 2)) * Real.sqrt (Real.pi / (t ^ 2 / 2))) *
              (Real.exp (-(β₁ ^ 2 / (4 * (t ^ 2 * D / 2)))) * Real.exp (-(β₂ ^ 2 / (4 * (t ^ 2 / 2)))))) := by ring
      _ = ((2 * Real.pi) ^ (-(2 : ℝ)) * (2 * Real.pi / t ^ 2)) * D ^ (-(1 : ℝ) / 2) * Real.exp (-Q / (2 * t ^ 2)) := by
            rw [hsqrt_prod, hexp_prod]; ring
      _ = _ := by rw [hpi2]
  rw [hLHS, hRHS]

/-- **Exact 2D Fourier pairing identity for `projDens c (gMoll ν t)`:**
for any finite measures `ν` on `E 3` and `ν'` on `E 2`, `c : E 2`, and `t > 0`:
`∫ y, projDens c (gMoll ν t) y ∂ν' = (2π)⁻² * Re ∫ ξ, charFun ν (liftC c ξ) * conj(charFun ν' ξ) * exp(-t² ‖liftC c ξ‖² / 2) dξ`. -/
theorem integral_projDens_gMoll_eq_fourier (ν : Measure (E 3)) [IsFiniteMeasure ν]
    (ν' : Measure (E 2)) [IsFiniteMeasure ν'] (c : E 2) {t : ℝ} (ht : 0 < t) :
    ∫ y : E 2, projDens c (gMoll ν t) y ∂ν' =
      ((2 * Real.pi) ^ (-(2 : ℝ)) : ℝ) *
        (∫ ξ : E 2, charFun ν (liftC c ξ) * starRingEnd ℂ (charFun ν' ξ) *
          (Real.exp (-(t ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) : ℝ) ∂volume).re := by
  have hnorm_shift : ∀ (y : E 2) (w : E 3) (u : ℝ),
      fiberShear c (u, y) - w =
        WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) (u - w 0) (fun i : Fin 2 ↦ (y - projC c w) i + c i * (u - w 0))) := by
    intro y w u; ext i
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · rfl
    · simp [fiberShear, projC, PiLp.sub_apply]; ring
  have hproj_y : ∀ y : E 2, projDens c (gMoll ν t) y =
      ∫ w : E 3, ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
        ∫ s : ℝ, Real.exp (-‖WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) s (fun i : Fin 2 ↦ (y - projC c w) i + c i * s))‖ ^ 2 /
          (2 * t ^ 2)) ∂volume) ∂ν := by
    intro y
    unfold projDens gMoll
    have hker_int : Integrable (fun p : ℝ × E 3 ↦
        (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖fiberShear c (p.1, y) - p.2‖ ^ 2 / (2 * t ^ 2)))
        (volume.prod ν) := by
      have hmeas : Measurable fun p : ℝ × E 3 ↦
          (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖fiberShear c (p.1, y) - p.2‖ ^ 2 / (2 * t ^ 2)) :=
        measurable_const.mul (Real.continuous_exp.measurable.comp
          ((((fiberShear c).measurable.comp (measurable_fst.prodMk measurable_const)).sub measurable_snd).norm.pow_const 2 |>.neg.div_const _))
      have hfin : ∫⁻ p : ℝ × E 3,
          ‖(2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
            Real.exp (-‖fiberShear c (p.1, y) - p.2‖ ^ 2 / (2 * t ^ 2))‖ₑ ∂(volume.prod ν) < ⊤ := by
        rw [lintegral_prod_symm _ hmeas.enorm.aemeasurable]
        have hbd : ∀ w : E 3,
            ∫⁻ u : ℝ, ‖(2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
              Real.exp (-‖fiberShear c (u, y) - w‖ ^ 2 / (2 * t ^ 2))‖ₑ ∂volume ≤
            ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.sqrt (Real.pi / (1 / (2 * t ^ 2)))) := by
          intro w
          have h1 : ∀ u : ℝ,
              ‖(2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖fiberShear c (u, y) - w‖ ^ 2 / (2 * t ^ 2))‖ₑ ≤
              ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
                Real.exp (-(1 / (2 * t ^ 2)) * (u - w 0) ^ 2)) := by
            intro u
            rw [Real.enorm_eq_ofReal (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hcoord : (u - w 0) ^ 2 ≤ ‖fiberShear c (u, y) - w‖ ^ 2 := by
              have h0 : |u - w 0| ≤ ‖fiberShear c (u, y) - w‖ := by
                have := PiLp.norm_apply_le (fiberShear c (u, y) - w) 0
                simpa [fiberShear, PiLp.sub_apply, Real.norm_eq_abs] using this
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
            have : -(‖fiberShear c (u, y) - w‖ ^ 2 / (2 * t ^ 2)) ≤ -((u - w 0) ^ 2 / (2 * t ^ 2)) :=
              neg_le_neg (div_le_div_of_nonneg_right hcoord (by positivity))
            linarith [show -(1 / (2 * t ^ 2)) * (u - w 0) ^ 2 = -((u - w 0) ^ 2 / (2 * t ^ 2)) by ring,
              show -‖fiberShear c (u, y) - w‖ ^ 2 / (2 * t ^ 2) = -(‖fiberShear c (u, y) - w‖ ^ 2 / (2 * t ^ 2)) by ring]
          calc ∫⁻ u : ℝ, ‖(2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-‖fiberShear c (u, y) - w‖ ^ 2 / (2 * t ^ 2))‖ₑ ∂volume
              ≤ ∫⁻ u : ℝ, ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-(1 / (2 * t ^ 2)) * (u - w 0) ^ 2)) ∂volume := lintegral_mono h1
            _ = ENNReal.ofReal (∫ u : ℝ, (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
                  Real.exp (-(1 / (2 * t ^ 2)) * (u - w 0) ^ 2) ∂volume) := by
                refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ ↦ by positivity)).symm
                exact ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * t ^ 2))).comp_sub_right (w 0)).const_mul _
            _ = ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.sqrt (Real.pi / (1 / (2 * t ^ 2)))) := by
                rw [integral_const_mul,
                  integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / (2 * t ^ 2)) * u ^ 2)) (w 0),
                  integral_gaussian]
        calc ∫⁻ w : E 3, ∫⁻ u : ℝ, ‖(2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖fiberShear c (u, y) - w‖ ^ 2 / (2 * t ^ 2))‖ₑ ∂volume ∂ν
            ≤ ∫⁻ _w : E 3, ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
                Real.sqrt (Real.pi / (1 / (2 * t ^ 2)))) ∂ν := lintegral_mono hbd
          _ = ENNReal.ofReal _ * ν univ := by rw [lintegral_const]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)
      exact ⟨hmeas.aestronglyMeasurable, hfin⟩
    have hrew_g : ∀ u : ℝ,
        (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
          ∫ w : E 3, Real.exp (-‖WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u)) - w‖ ^ 2 /
            (2 * t ^ 2)) ∂ν =
        ∫ w : E 3, (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
          Real.exp (-‖fiberShear c (u, y) - w‖ ^ 2 / (2 * t ^ 2)) ∂ν := fun u ↦ by
      rw [← integral_const_mul]; rfl
    simp_rw [hrew_g]
    rw [MeasureTheory.integral_integral_swap hker_int]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [integral_const_mul]
    congr 1
    have hshift : ∀ u : ℝ,
        Real.exp (-‖fiberShear c (u, y) - w‖ ^ 2 / (2 * t ^ 2)) =
        Real.exp (-‖WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) (u - w 0) (fun i : Fin 2 ↦ (y - projC c w) i + c i * (u - w 0)))‖ ^ 2 /
          (2 * t ^ 2)) := fun u ↦ by rw [hnorm_shift y w u]
    simp_rw [hshift]
    exact integral_sub_right_eq_self (fun s : ℝ ↦
      Real.exp (-‖WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) s (fun i : Fin 2 ↦ (y - projC c w) i + c i * s))‖ ^ 2 / (2 * t ^ 2))) (w 0)
  simp_rw [hproj_y, projDens_gaussian3_eq_fourier c _ ht]
  have hG2_int : Integrable (fun ξ : E 2 ↦ Real.exp (-(t ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)) volume := by
    have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 2)
      (b := ((t ^ 2 / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
    refine hg.mono' (Continuous.aestronglyMeasurable (by
      exact Real.continuous_exp.comp (((continuous_const.mul ((continuous_liftC c).norm.pow 2)).neg).div_const 2)))
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have e : -((t ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ) =
        ((-(t ^ 2 / 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
    change Real.exp _ ≤ ‖Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * _)‖
    rw [e, Complex.norm_exp, Complex.ofReal_re]
    apply Real.exp_le_exp.mpr
    have hge : ‖ξ‖ ≤ ‖liftC c ξ‖ := (norm_liftC_bounds (b := max |c 0| |c 1|) (le_max_of_le_left (abs_nonneg _))
      (fun i ↦ by fin_cases i; exact le_max_left _ _; exact le_max_right _ _) ξ).1
    have hsq : ‖ξ‖ ^ 2 ≤ ‖liftC c ξ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hge 2
    nlinarith [sq_nonneg t]
  let F : (E 2 × E 3) × E 2 → ℂ := fun q ↦
    Complex.exp (-((inner ℝ (q.1.1 - projC c q.1.2) q.2 : ℝ) : ℂ) * Complex.I) *
      (Real.exp (-(t ^ 2 * ‖liftC c q.2‖ ^ 2) / 2) : ℝ)
  have hFc : Continuous F :=
    (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      (Continuous.inner ((continuous_fst.comp continuous_fst).sub
        ((continuous_projC c).comp (continuous_snd.comp continuous_fst))) continuous_snd)).neg).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (((continuous_const.mul (((continuous_liftC c).comp continuous_snd).norm.pow 2)).neg).div_const 2)))
  have hF_int : Integrable F ((ν'.prod ν).prod volume) := by
    refine ⟨hFc.aestronglyMeasurable, ?_⟩
    have hbd : ∀ q : (E 2 × E 3) × E 2, ‖F q‖ₑ = ENNReal.ofReal (Real.exp (-(t ^ 2 * ‖liftC c q.2‖ ^ 2) / 2)) := by
      intro q; dsimp [F]
      rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, norm_mul,
        show -((inner ℝ (q.1.1 - projC c q.1.2) q.2 : ℝ) : ℂ) * Complex.I =
          ((-(inner ℝ (q.1.1 - projC c q.1.2) q.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    change ∫⁻ q : (E 2 × E 3) × E 2, ‖F q‖ₑ ∂((ν'.prod ν).prod volume) < ⊤
    simp_rw [hbd]
    have hm_snd : Measurable fun q : (E 2 × E 3) × E 2 ↦
        ENNReal.ofReal (Real.exp (-(t ^ 2 * ‖liftC c q.2‖ ^ 2) / 2)) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (((measurable_const.mul (((continuous_liftC c).comp continuous_snd).measurable.norm.pow_const 2)).neg).div_const 2))
    rw [lintegral_prod (f := fun q : (E 2 × E 3) × E 2 ↦
        ENNReal.ofReal (Real.exp (-(t ^ 2 * ‖liftC c q.2‖ ^ 2) / 2))) hm_snd.aemeasurable]
    simp_rw [lintegral_const]
    rw [← ofReal_integral_eq_lintegral_ofReal hG2_int (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (ν'.prod ν) univ)
  have hF_re_int : Integrable (fun q ↦ (F q).re) ((ν'.prod ν).prod volume) := hF_int.re
  simp_rw [integral_const_mul]
  congr 1
  have hF_re_eq : ∀ p : E 2 × E 3, (∫ ξ : E 2, F (p, ξ) ∂volume).re = ∫ ξ : E 2, (F (p, ξ)).re ∂volume := by
    intro p
    have hp : Integrable (fun ξ : E 2 ↦ F (p, ξ)) volume := by
      refine hG2_int.mono' (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      dsimp [F]
      rw [norm_mul, show -((inner ℝ (p.1 - projC c p.2) ξ : ℝ) : ℂ) * Complex.I =
          ((-(inner ℝ (p.1 - projC c p.2) ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (Complex.reCLM.integral_comp_comm hp).symm
  have h1 : (∫ y : E 2, ∫ w : E 3, (∫ ξ : E 2, F ((y, w), ξ) ∂volume).re ∂ν ∂ν') =
      (∫ p : E 2 × E 3, (∫ ξ : E 2, (F (p, ξ)).re ∂volume) ∂(ν'.prod ν)) := by
    simp_rw [hF_re_eq]
    exact (MeasureTheory.integral_prod _ hF_re_int.integral_prod_left).symm
  rw [h1, MeasureTheory.integral_integral_swap hF_re_int]
  have hRHS_re : (∫ ξ : E 2, charFun ν (liftC c ξ) * starRingEnd ℂ (charFun ν' ξ) *
      (Real.exp (-(t ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) : ℝ) ∂volume).re =
      ∫ ξ : E 2, (charFun ν (liftC c ξ) * starRingEnd ℂ (charFun ν' ξ) *
        (Real.exp (-(t ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) : ℝ)).re ∂volume := by
    have hci : Integrable (fun ξ : E 2 ↦ charFun ν (liftC c ξ) * starRingEnd ℂ (charFun ν' ξ) *
        (Real.exp (-(t ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) : ℝ)) volume := by
      refine (hG2_int.const_mul (ν.real univ * ν'.real univ)).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact (((measurable_charFun.comp (continuous_liftC c).measurable).mul
          (Complex.continuous_conj.measurable.comp measurable_charFun)).mul
          (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
            (((measurable_const.mul ((continuous_liftC c).measurable.norm.pow_const 2)).neg).div_const 2)))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) (by positivity))
          (Real.exp_nonneg _)
    exact (Complex.reCLM.integral_comp_comm hci).symm
  rw [hRHS_re]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hξ_int : Integrable (fun p : E 2 × E 3 ↦ F (p, ξ)) (ν'.prod ν) := by
    refine (integrable_const (Real.exp (-(t ^ 2 * ‖liftC c ξ‖ ^ 2) / 2))).mono'
      (hFc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp [F]
    rw [norm_mul, show -((inner ℝ (p.1 - projC c p.2) ξ : ℝ) : ℂ) * Complex.I =
        ((-(inner ℝ (p.1 - projC c p.2) ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hre_pull : (∫ p : E 2 × E 3, (F (p, ξ)).re ∂(ν'.prod ν)) =
      (∫ p : E 2 × E 3, F (p, ξ) ∂(ν'.prod ν)).re := Complex.reCLM.integral_comp_comm hξ_int
  rw [hre_pull]
  congr 1
  have hsplit : ∀ p : E 2 × E 3, F (p, ξ) =
      (Complex.exp (-((inner ℝ p.1 ξ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((inner ℝ p.2 (liftC c ξ) : ℝ) : ℂ) * Complex.I)) *
      (Real.exp (-(t ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) : ℝ) := by
    intro ⟨y, w⟩; dsimp [F]
    rw [inner_sub_left, inner_projC_eq, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hsplit, integral_mul_const]
  rw [MeasureTheory.integral_prod_mul
    (f := fun y : E 2 ↦ Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I))
    (g := fun w : E 3 ↦ Complex.exp (((inner ℝ w (liftC c ξ) : ℝ) : ℂ) * Complex.I))]
  have hconj : ∫ y : E 2, Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) ∂ν' =
      starRingEnd ℂ (charFun ν' ξ) := by
    rw [charFun_apply, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj]
    simp [Complex.conj_I]
  rw [hconj, ← charFun_apply, mul_comm (starRingEnd ℂ (charFun ν' ξ))]

/-! ### Part 3: Continuity and Singleton Vanishing of `projDens c (gMoll ν_h (2⁻ᴺ))` -/

/-- Orthogonal-component norm bound: `‖w - ⟨unitDir c, w⟩ • unitDir c‖ ≤ ‖projC c w‖` for all `c : E 2`, `w : E 3`. -/
lemma norm_ortho_le_projC (c : E 2) (w : E 3) :
    ‖w - (inner ℝ (unitDir c) w) • unitDir c‖ ≤ ‖projC c w‖ := by
  set u : E 3 := w - (inner ℝ (unitDir c) w) • unitDir c
  have hproj_v : projC c (unitDir c) = 0 := by
    ext i
    simp only [projC, unitDir, PiLp.smul_apply, smul_eq_mul, Fin.cases_zero, Fin.cases_succ, PiLp.zero_apply]
    ring
  have hproj_u : projC c u = projC c w := by
    ext i
    simp only [u, projC, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 := congrArg (fun z : E 2 ↦ z i) hproj_v
    simp only [projC, PiLp.zero_apply] at h0
    linear_combination -inner ℝ (unitDir c) w * h0
  have hu_orth : u 0 + c 0 * u (Fin.succ 0) + c 1 * u (Fin.succ 1) = 0 := by
    have h0 : inner ℝ (unitDir c) u = 0 := by
      dsimp [u]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir, one_pow, mul_one, sub_self]
    unfold unitDir at h0
    rw [inner_smul_left, conj_trivial] at h0
    have hpos : (Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ ≠ 0 := by positivity
    have h1 := (mul_eq_zero.mp h0).resolve_left hpos
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
    have hf1 : (1 : Fin 3) = Fin.succ 0 := rfl
    have hf2 : (2 : Fin 3) = Fin.succ 1 := rfl
    rw [hf1, hf2] at h1
    simp only [Fin.cases_zero, Fin.cases_succ, RCLike.inner_apply, conj_trivial] at h1
    linarith
  rw [← hproj_u]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  have hf1 : (1 : Fin 3) = Fin.succ 0 := rfl
  have hf2 : (2 : Fin 3) = Fin.succ 1 := rfl
  rw [hf1, hf2]
  simp only [projC, Real.norm_eq_abs, sq_abs]
  have hdiff_id :
      (u (Fin.succ 0) - c 0 * u 0) ^ 2 + (u (Fin.succ 1) - c 1 * u 0) ^ 2 -
        (u 0 ^ 2 + u (Fin.succ 0) ^ 2 + u (Fin.succ 1) ^ 2) =
      (1 + c 0 ^ 2 + c 1 ^ 2) * u 0 ^ 2 := by
    linear_combination -2 * u 0 * hu_orth
  nlinarith [hdiff_id, sq_nonneg (u 0), sq_nonneg (c 0 * u 0), sq_nonneg (c 1 * u 0)]

/-- Gaussian tail bound for `gMoll ν_h t` when `0 ≤ h ≤ M_tr` and `supp h ⊆ closedBall 0 R₀`. -/
private lemma gMoll_withDensity_gauss_tail {h : E 3 → ℝ} (hh_m : Measurable h)
    {R₀ M_tr t : ℝ} (hM_tr : 0 < M_tr) (ht : 0 < t)
    (hh0 : ∀ x, 0 ≤ h x) (hhM : ∀ x, h x ≤ M_tr)
    (hh_supp : ∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → h x = 0) :
    let ν_h : Measure (E 3) := volume.withDensity (fun w ↦ ENNReal.ofReal (h w))
    ∃ C_t > (0 : ℝ), ∀ x : E 3, gMoll ν_h t x ≤ C_t * Real.exp (-‖x‖ ^ 2 / (8 * t ^ 2)) := by
  intro ν_h
  haveI : IsFiniteMeasure ν_h := ⟨by
    dsimp [ν_h]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x : E 3, ENNReal.ofReal (h x) ∂volume
        ≤ ∫⁻ x : E 3, (Metric.closedBall (0 : E 3) R₀).indicator (fun _ ↦ ENNReal.ofReal M_tr) x ∂volume :=
          lintegral_mono fun x ↦ by
            by_cases hx : x ∈ Metric.closedBall (0 : E 3) R₀
            · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (hhM x)
            · rw [indicator_of_notMem hx, hh_supp x hx, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal M_tr * volume (Metric.closedBall (0 : E 3) R₀) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top⟩
  have hh_int : Integrable h volume := by
    have hdom : Integrable ((Metric.closedBall (0 : E 3) R₀).indicator fun _ : E 3 ↦ M_tr) volume :=
      (integrableOn_const (s := Metric.closedBall (0 : E 3) R₀) (C := M_tr) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    refine hdom.mono' hh_m.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hh0 x)]
    by_cases hx : x ∈ Metric.closedBall (0 : E 3) R₀
    · rw [indicator_of_mem hx]; exact hhM x
    · rw [indicator_of_notMem hx, hh_supp x hx]
  set C_t : ℝ := max (M_tr * Real.exp ((2 * R₀) ^ 2 / (8 * t ^ 2)))
    ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (ν_h univ).toReal) + 1
  refine ⟨C_t, by positivity, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 2 * R₀
  · have hle := gMoll_withDensity_le hh_m hM_tr.le ht hh0 hhM hh_int x
    have hexp : 1 ≤ Real.exp ((2 * R₀) ^ 2 / (8 * t ^ 2)) * Real.exp (-‖x‖ ^ 2 / (8 * t ^ 2)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hsq : ‖x‖ ^ 2 ≤ (2 * R₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
      have : 0 ≤ ((2 * R₀) ^ 2 - ‖x‖ ^ 2) / (8 * t ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith [show (2 * R₀) ^ 2 / (8 * t ^ 2) + -‖x‖ ^ 2 / (8 * t ^ 2) =
        ((2 * R₀) ^ 2 - ‖x‖ ^ 2) / (8 * t ^ 2) by ring]
    have hC1 : M_tr * Real.exp ((2 * R₀) ^ 2 / (8 * t ^ 2)) ≤ C_t := by
      dsimp [C_t]; linarith [le_max_left (M_tr * Real.exp ((2 * R₀) ^ 2 / (8 * t ^ 2)))
        ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (ν_h univ).toReal)]
    calc gMoll ν_h t x ≤ M_tr := hle
      _ ≤ M_tr * (Real.exp ((2 * R₀) ^ 2 / (8 * t ^ 2)) * Real.exp (-‖x‖ ^ 2 / (8 * t ^ 2))) :=
          le_mul_of_one_le_right hM_tr.le hexp
      _ = (M_tr * Real.exp ((2 * R₀) ^ 2 / (8 * t ^ 2))) * Real.exp (-‖x‖ ^ 2 / (8 * t ^ 2)) := by ring
      _ ≤ C_t * Real.exp (-‖x‖ ^ 2 / (8 * t ^ 2)) :=
          mul_le_mul_of_nonneg_right hC1 (Real.exp_nonneg _)
  · push Not at hx
    unfold gMoll
    have hν_ball : ν_h (Metric.closedBall (0 : E 3) R₀)ᶜ = 0 := by
      dsimp [ν_h]; rw [withDensity_apply _ measurableSet_closedBall.compl]
      refine (setLIntegral_eq_zero_iff' measurableSet_closedBall.compl
        (show Measurable fun w ↦ ENNReal.ofReal (h w) from ENNReal.measurable_ofReal.comp hh_m).aemeasurable).mpr
        (ae_of_all _ fun w hw ↦ by rw [hh_supp w hw, ENNReal.ofReal_zero])
    have hae_w : ∀ᵐ w ∂ν_h, w ∈ Metric.closedBall (0 : E 3) R₀ := by rwa [ae_iff]
    have hpw : ∀ᵐ w ∂ν_h,
        Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ≤ Real.exp (-‖x‖ ^ 2 / (8 * t ^ 2)) := by
      filter_upwards [hae_w] with w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hdist : ‖x‖ / 2 ≤ ‖x - w‖ := by have := norm_sub_norm_le x w; linarith
      have hsq : ‖x‖ ^ 2 / 4 ≤ ‖x - w‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hdist 2; linarith [show (‖x‖ / 2) ^ 2 = ‖x‖ ^ 2 / 4 by ring]
      apply Real.exp_le_exp.mpr
      have : ‖x‖ ^ 2 / (8 * t ^ 2) ≤ ‖x - w‖ ^ 2 / (2 * t ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos ht]
      linarith [show -‖x - w‖ ^ 2 / (2 * t ^ 2) = -(‖x - w‖ ^ 2 / (2 * t ^ 2)) by ring,
        show -‖x‖ ^ 2 / (8 * t ^ 2) = -(‖x‖ ^ 2 / (8 * t ^ 2)) by ring]
    have hint_l : Integrable (fun w : E 3 ↦ Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) ν_h :=
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hint_le := integral_mono_ae hint_l (integrable_const _) hpw
    rw [integral_const, smul_eq_mul, Measure.real] at hint_le
    have hC2 : (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (ν_h univ).toReal ≤ C_t := by
      dsimp [C_t]; linarith [le_max_right (M_tr * Real.exp ((2 * R₀) ^ 2 / (8 * t ^ 2)))
        ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (ν_h univ).toReal)]
    calc (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂ν_h
        ≤ (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * ((ν_h univ).toReal * Real.exp (-‖x‖ ^ 2 / (8 * t ^ 2))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (ν_h univ).toReal) * Real.exp (-‖x‖ ^ 2 / (8 * t ^ 2)) := by ring
      _ ≤ C_t * Real.exp (-‖x‖ ^ 2 / (8 * t ^ 2)) := mul_le_mul_of_nonneg_right hC2 (Real.exp_nonneg _)

/-- Fiber line-integrability and uniform bound for `projDens c (gMoll ν_h t)`. -/
private lemma projDens_gMoll_props {h : E 3 → ℝ} (hh_m : Measurable h)
    {R₀ M_tr t : ℝ} (hM_tr : 0 < M_tr) (ht : 0 < t)
    (hh0 : ∀ x, 0 ≤ h x) (hhM : ∀ x, h x ≤ M_tr)
    (hh_supp : ∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → h x = 0) (c : E 2) :
    let ν_h : Measure (E 3) := volume.withDensity (fun w ↦ ENNReal.ofReal (h w))
    Continuous (projDens c (gMoll ν_h t)) ∧
    (∃ M_t : ℝ, ∀ y : E 2, projDens c (gMoll ν_h t) y ≤ M_t) ∧
    (∀ y : E 2, Integrable (fun u : ℝ ↦
      gMoll ν_h t (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u)))) volume) := by
  intro ν_h
  haveI : IsFiniteMeasure ν_h := ⟨by
    dsimp [ν_h]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x : E 3, ENNReal.ofReal (h x) ∂volume
        ≤ ∫⁻ x : E 3, (Metric.closedBall (0 : E 3) R₀).indicator (fun _ ↦ ENNReal.ofReal M_tr) x ∂volume :=
          lintegral_mono fun x ↦ by
            by_cases hx : x ∈ Metric.closedBall (0 : E 3) R₀
            · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (hhM x)
            · rw [indicator_of_notMem hx, hh_supp x hx, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal M_tr * volume (Metric.closedBall (0 : E 3) R₀) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top⟩
  obtain ⟨C_t, hCt, htail⟩ := gMoll_withDensity_gauss_tail hh_m hM_tr ht hh0 hhM hh_supp
  have hline_cont : ∀ y : E 2, Continuous fun u : ℝ ↦
      WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u)) := by
    intro y
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.cases continuous_id (fun a ↦ ?_) i
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hdom_pw : ∀ (y : E 2) (u : ℝ),
      gMoll ν_h t (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u))) ≤
        C_t * Real.exp (-(1 / (8 * t ^ 2)) * u ^ 2) := by
    intro y u
    set x3 : E 3 := WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u))
    change gMoll ν_h t x3 ≤ _
    refine (htail x3).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCt.le)
    have hu : u ^ 2 ≤ ‖x3‖ ^ 2 := by
      have h0 : |u| ≤ ‖x3‖ := by
        simpa [x3, Real.norm_eq_abs] using PiLp.norm_apply_le x3 0
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) h0 2
    have : u ^ 2 / (8 * t ^ 2) ≤ ‖x3‖ ^ 2 / (8 * t ^ 2) :=
      div_le_div_of_nonneg_right hu (by positivity)
    linarith [show -(1 / (8 * t ^ 2)) * u ^ 2 = -(u ^ 2 / (8 * t ^ 2)) by ring,
      show -‖x3‖ ^ 2 / (8 * t ^ 2) = -(‖x3‖ ^ 2 / (8 * t ^ 2)) by ring]
  have hi_dom : Integrable (fun u : ℝ ↦ C_t * Real.exp (-(1 / (8 * t ^ 2)) * u ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (8 * t ^ 2))).const_mul C_t
  have hline_int : ∀ y : E 2, Integrable (fun u : ℝ ↦
      gMoll ν_h t (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u)))) volume := fun y ↦
    hi_dom.mono' ((continuous_gMoll ν_h ht).comp (hline_cont y)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (gMoll_nonneg ν_h ht _)]; exact hdom_pw y u)
  refine ⟨?_, ⟨C_t * Real.sqrt (Real.pi / (1 / (8 * t ^ 2))), fun y ↦ ?_⟩, hline_int⟩
  · refine continuous_of_dominated (bound := fun u : ℝ ↦ C_t * Real.exp (-(1 / (8 * t ^ 2)) * u ^ 2))
      (fun y ↦ ((continuous_gMoll ν_h ht).comp (hline_cont y)).aestronglyMeasurable)
      (fun y ↦ ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (gMoll_nonneg ν_h ht _)]; exact hdom_pw y u)
      hi_dom (ae_of_all _ fun u ↦ ?_)
    have hc_y : Continuous fun y : E 2 ↦
        WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun i : Fin 2 ↦ y i + c i * u)) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      refine Fin.cases continuous_const (fun a ↦ ?_) i
      exact (PiLp.continuous_apply 2 _ a).add continuous_const
    exact (continuous_gMoll ν_h ht).comp hc_y
  · unfold projDens
    have hle := integral_mono (hline_int y) hi_dom (hdom_pw y)
    rwa [integral_const_mul, integral_gaussian] at hle

/-- **Continuity & Singleton Vanishing (`vanishing_projected_pairing`):**
If `0 ≤ h ≤ M_tr` is supported on `closedBall 0 R₀` and vanishes a.e. outside a compact set `K_M ⊆ E 3`,
`ν_h := volume.withDensity (ofReal ∘ h)`, `∑' i, supFiberL1 c (hBand ν_h (2⁻ⁱ)) < ⊤`, and `ν'` is a
finite measure on `E 2` supported on singleton projections of `K_M` along `projC c`, then:
`Tendsto (fun N ↦ ∫ y, projDens c (gMoll ν_h (2⁻ᴺ)) y ∂ν') atTop (𝓝 0)`. -/
theorem vanishing_projected_pairing {h : E 3 → ℝ} (hh_m : Measurable h)
    {R₀ M_tr : ℝ} (hR₀ : 1 ≤ R₀) (hM_tr : 0 < M_tr)
    (hh0 : ∀ x, 0 ≤ h x) (hhM : ∀ x, h x ≤ M_tr)
    (hh_supp : ∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → h x = 0)
    {K_M : Set (E 3)} (hKM : IsCompact K_M)
    (hh_KM : ∀ᵐ x ∂volume, x ∉ K_M → h x = 0)
    (c : E 2)
    (hsum_tail : (∑' i : ℕ, supFiberL1 c (hBand (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) ((2 : ℝ)⁻¹ ^ i))) < ⊤)
    (ν' : Measure (E 2)) [IsFiniteMeasure ν']
    (hν'_sing : ν' {y : E 2 | ∃ z₀ ∈ K_M, projC c z₀ = y ∧ ∀ z ∈ K_M, projC c z = y → z = z₀}ᶜ = 0) :
    Tendsto (fun N : ℕ ↦
      ∫ y : E 2, projDens c (gMoll (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) ((2 : ℝ)⁻¹ ^ N)) y ∂ν')
      atTop (𝓝 0) := by
  let ν_h : Measure (E 3) := volume.withDensity (fun x ↦ ENNReal.ofReal (h x))
  haveI : IsFiniteMeasure ν_h := ⟨by
    dsimp [ν_h]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x : E 3, ENNReal.ofReal (h x) ∂volume
        ≤ ∫⁻ x : E 3, (Metric.closedBall (0 : E 3) R₀).indicator (fun _ ↦ ENNReal.ofReal M_tr) x ∂volume :=
          lintegral_mono fun x ↦ by
            by_cases hx : x ∈ Metric.closedBall (0 : E 3) R₀
            · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (hhM x)
            · rw [indicator_of_notMem hx, hh_supp x hx, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal M_tr * volume (Metric.closedBall (0 : E 3) R₀) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top⟩
  let P : ℕ → E 2 → ℝ := fun N y ↦ projDens c (gMoll ν_h ((2 : ℝ)⁻¹ ^ N)) y
  have hP_cont : ∀ N : ℕ, Continuous (P N) := fun N ↦
    (projDens_gMoll_props hh_m hM_tr (by positivity) hh0 hhM hh_supp c).1
  have hP_nn : ∀ N y, 0 ≤ P N y := fun N y ↦
    integral_nonneg fun _ ↦ gMoll_nonneg ν_h (by positivity) _
  -- 1. Uniform Cauchy convergence `P N → f_∞` using `hsum_tail`!
  let a : ℕ → ℝ := fun i ↦ (supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i))).toReal
  have ha_nn : ∀ i, 0 ≤ a i := fun _ ↦ ENNReal.toReal_nonneg
  have ha_fin : ∀ i, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i)) < ⊤ := fun i ↦
    (ENNReal.le_tsum i).trans_lt hsum_tail
  have ha_summ : Summable a := by
    refine summable_of_sum_le ha_nn (c := (∑' i, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i))).toReal) fun s ↦ ?_
    have h1 : ENNReal.ofReal (∑ i ∈ s, a i) ≤ ∑' i, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ha_nn i]
      calc ∑ i ∈ s, ENNReal.ofReal (a i) = ∑ i ∈ s, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i)) :=
            Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (ha_fin i).ne
        _ ≤ _ := ENNReal.sum_le_tsum s
    have h2 := ENNReal.toReal_mono hsum_tail.ne h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ ha_nn i)] at h2
  have hP_step : ∀ (i : ℕ) (y : E 2), |P (i + 1) y - P i y| ≤ a i := by
    intro i y
    set t : ℝ := (2 : ℝ)⁻¹ ^ i
    have ht : 0 < t := by positivity
    have ht2 : (2 : ℝ)⁻¹ ^ (i + 1) = t / 2 := by dsimp [t]; rw [pow_succ, div_eq_mul_inv]
    have hint1 := (projDens_gMoll_props hh_m hM_tr (t := t / 2) (by positivity) hh0 hhM hh_supp c).2.2 y
    have hint2 := (projDens_gMoll_props hh_m hM_tr (t := t) ht hh0 hhM hh_supp c).2.2 y
    have hdiff : P (i + 1) y - P i y = projDens c (hBand ν_h t) y := by
      dsimp [P, projDens, hBand]
      rw [ht2, ← integral_sub hint1 hint2]
    rw [hdiff]
    have habs : |projDens c (hBand ν_h t) y| ≤
        ∫ u : ℝ, |hBand ν_h t (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun j : Fin 2 ↦ y j + c j * u)))| ∂volume :=
      abs_integral_le_integral_abs
    have hle_sup : ENNReal.ofReal (∫ u : ℝ, |hBand ν_h t (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun j : Fin 2 ↦ y j + c j * u)))| ∂volume) ≤
        supFiberL1 c (hBand ν_h t) :=
      le_iSup (fun y' : E 2 ↦ ENNReal.ofReal (∫ u : ℝ,
        |hBand ν_h t (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun j : Fin 2 ↦ y' j + c j * u)))| ∂volume)) y
    have hto := ENNReal.toReal_mono (ha_fin i).ne hle_sup
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] at hto
    exact habs.trans hto
  have hP_diff : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → ∀ y : E 2,
      |P N₂ y - P N₁ y| ≤ ∑ i ∈ Finset.Ico N₁ N₂, a i := by
    intro N₁ N₂ hle y
    have htel : P N₂ y - P N₁ y = ∑ i ∈ Finset.Ico N₁ N₂, (P (i + 1) y - P i y) := by
      induction N₂, hle using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih]; ring
    rw [htel]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hP_step i y)
  have hP_unif_cauchy : UniformCauchySeqOn P atTop (univ : Set (E 2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha_summ.hasSum.tendsto_sum_nat.cauchySeq ε hε
    refine ⟨N, fun m hm n hn y _ ↦ ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      refine (hP_diff hmn y).trans_lt ?_
      have h2 : ∑ i ∈ Finset.Ico m n, a i = ∑ i ∈ Finset.range n, a i - ∑ i ∈ Finset.range m, a i := by
        rw [← Finset.sum_range_add_sum_Ico a hmn]; ring
      rw [h2]; have h3 := hN n hn m hm; rw [Real.dist_eq] at h3
      exact (le_abs_self _).trans_lt h3
    · refine (hP_diff hnm y).trans_lt ?_
      have h2 : ∑ i ∈ Finset.Ico n m, a i = ∑ i ∈ Finset.range m, a i - ∑ i ∈ Finset.range n, a i := by
        rw [← Finset.sum_range_add_sum_Ico a hnm]; ring
      rw [h2]; have h3 := hN m hm n hn; rw [Real.dist_eq] at h3
      exact (le_abs_self _).trans_lt h3
  have hP_conv : ∀ y : E 2, ∃ L : ℝ, Tendsto (fun N ↦ P N y) atTop (𝓝 L) := fun y ↦
    cauchySeq_tendsto_of_complete (hP_unif_cauchy.cauchySeq (mem_univ y))
  choose f_inf hf_inf using hP_conv
  have hP_unif : TendstoUniformly P f_inf atTop :=
    tendstoUniformlyOn_univ.mp (hP_unif_cauchy.tendstoUniformlyOn_of_tendsto fun y _ ↦ hf_inf y)
  have hf_cont : Continuous f_inf := hP_unif.continuous (Filter.Eventually.of_forall hP_cont).frequently
  have hf_nn : ∀ y, 0 ≤ f_inf y := fun y ↦ ge_of_tendsto' (hf_inf y) (fun N ↦ hP_nn N y)
  obtain ⟨M0, hM0⟩ := (projDens_gMoll_props hh_m hM_tr zero_lt_one hh0 hhM hh_supp c).2.1
  have hP_unif_bd : ∀ N y, ‖P N y‖ ≤ M0 + ∑' i, a i := fun N y ↦ by
    rw [Real.norm_of_nonneg (hP_nn N y)]
    have h1 := hP_diff (Nat.zero_le N) y
    have h2 : ∑ i ∈ Finset.Ico 0 N, a i ≤ ∑' i, a i := ha_summ.sum_le_tsum _ fun _ _ ↦ ha_nn _
    have h0 : P 0 y ≤ M0 := by simpa [P] using hM0 y
    linarith [(le_abs_self _).trans h1]
  -- 2. Show `f_inf y₀ = 0` for every singleton projection `y₀` of `K_M`!
  have hf_zero_sing : ∀ y₀ : E 2,
      (∃ z₀ ∈ K_M, projC c z₀ = y₀ ∧ ∀ z ∈ K_M, projC c z = y₀ → z = z₀) → f_inf y₀ = 0 := by
    rintro y₀ ⟨z₀, hz₀K, hz₀y, hz₀_sing⟩
    by_contra hne
    have hpos : 0 < f_inf y₀ := lt_of_le_of_ne (hf_nn y₀) (Ne.symm hne)
    set ε : ℝ := f_inf y₀ / (64 * M_tr)
    have hε : 0 < ε := by positivity
    have hline_sing : ∀ z ∈ K_M, (∃ t : ℝ, z = z₀ + t • unitDir c) → z = z₀ := by
      rintro z hzK ⟨s, rfl⟩
      apply hz₀_sing _ hzK
      ext i
      have hz := congrArg (fun v : E 2 ↦ v i) hz₀y
      simp only [projC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir,
        Fin.cases_zero, Fin.cases_succ] at hz ⊢
      linarith [show z₀ i.succ + s * ((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ * c i) -
          c i * (z₀ 0 + s * ((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ * 1)) = z₀ i.succ - c i * z₀ 0 by ring]
    obtain ⟨δ, hδ, hshrink⟩ := compact_singleton_fiber_shrink hKM hline_sing ε hε
    set δ' : ℝ := min δ (ε / (‖c‖ + 1))
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    have hfiber_u : ∀ z ∈ K_M, ‖projC c z - y₀‖ < δ' → |z 0 - z₀ 0| < 2 * ε := by
      intro z hzK hdist
      have hdist_δ : ‖projC c (z - z₀)‖ < δ := by
        have hlin : projC c (z - z₀) = projC c z - y₀ := by
          rw [← hz₀y]; ext i; simp [projC, PiLp.sub_apply]; ring
        rw [hlin]; exact hdist.trans_le (min_le_left _ _)
      have hortho := (norm_ortho_le_projC c (z - z₀)).trans_lt hdist_δ
      have hinner_lt : |inner ℝ (unitDir c) (z - z₀)| < ε := hshrink z hzK hortho
      set u : ℝ := z 0 - z₀ 0
      set w : E 2 := projC c z - y₀
      have hinner_eq : inner ℝ (unitDir c) (z - z₀) =
          Real.sqrt (1 + ‖c‖ ^ 2) * u + (Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ * inner ℝ c w := by
        have hlin : w = projC c (z - z₀) := by
          dsimp [w]; rw [← hz₀y]; ext i; simp [projC, PiLp.sub_apply]; ring
        have hcoord : ∀ i : Fin 2, (z - z₀) i.succ = w i + c i * u := fun i ↦ by
          have := congrArg (fun v : E 2 ↦ v i) hlin
          simp only [projC, PiLp.sub_apply] at this; dsimp [u]; linarith
        unfold unitDir
        rw [inner_smul_left, conj_trivial, PiLp.inner_apply, Fin.sum_univ_three,
          PiLp.inner_apply, Fin.sum_univ_two]
        have hf1 : (1 : Fin 3) = Fin.succ 0 := rfl
        have hf2 : (2 : Fin 3) = Fin.succ 1 := rfl
        rw [hf1, hf2]
        simp only [Fin.cases_zero, Fin.cases_succ, RCLike.inner_apply, conj_trivial]
        rw [hcoord 0, hcoord 1]
        have hD_pos : 0 < 1 + ‖c‖ ^ 2 := by positivity
        have hsq : Real.sqrt (1 + ‖c‖ ^ 2) ^ 2 = 1 + ‖c‖ ^ 2 := Real.sq_sqrt hD_pos.le
        have hcnorm : ‖c‖ ^ 2 = (c 0) ^ 2 + (c 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
        have hsqrt_ne : Real.sqrt (1 + ‖c‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
        have hz0_u : (z - z₀) 0 = u := rfl
        rw [hz0_u]
        field_simp [hsqrt_ne]
        rw [hsq, hcnorm]; ring
      have hge1 : (1 : ℝ) ≤ Real.sqrt (1 + ‖c‖ ^ 2) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + ‖c‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖c‖])
      have hinv1 : (Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      have hcw : |(Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ * inner ℝ c w| < ε := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have h1 : |inner ℝ c w| ≤ ‖c‖ * ‖w‖ := abs_real_inner_le_norm c w
        have h2 : ‖w‖ < ε / (‖c‖ + 1) := hdist.trans_le (min_le_right _ _)
        calc (Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ * |inner ℝ c w|
            ≤ 1 * (‖c‖ * ‖w‖) := mul_le_mul hinv1 h1 (abs_nonneg _) zero_le_one
          _ = ‖c‖ * ‖w‖ := one_mul _
          _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := by
              nlinarith [norm_nonneg c, norm_nonneg w, show 0 < ε / (‖c‖ + 1) by positivity]
          _ = ε := by field_simp [show ‖c‖ + 1 ≠ 0 by positivity]
      have htri : |Real.sqrt (1 + ‖c‖ ^ 2) * u| < 2 * ε := by
        have hsub : Real.sqrt (1 + ‖c‖ ^ 2) * u =
            inner ℝ (unitDir c) (z - z₀) - (Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ * inner ℝ c w := by linarith
        rw [hsub]
        exact (abs_sub _ _).trans_lt (by linarith)
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le zero_lt_one hge1)] at htri
      nlinarith [abs_nonneg u]
    have hcont_at := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := y₀)) (f_inf y₀ / 2) (half_pos hpos)
    obtain ⟨ρ₁, hρ₁, hball_f⟩ := hcont_at
    set ρ : ℝ := min (δ' / 2) ρ₁
    have hρ : 0 < ρ := lt_min (half_pos hδ') hρ₁
    let B : Set (E 2) := Metric.ball y₀ ρ
    let B2 : Set (E 2) := Metric.ball y₀ (2 * ρ)
    have hB_vol_pos : 0 < (volume B).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hρ).ne' measure_ball_lt_top.ne
    have hB2_vol : (volume B2).toReal = 4 * (volume B).toReal := by
      have hscale := Measure.addHaar_ball_of_pos volume (x := y₀) (r := 2 * ρ) (by positivity)
      have hscale1 := Measure.addHaar_ball_of_pos volume (x := y₀) (r := ρ) hρ
      dsimp [B, B2]; rw [hscale, hscale1]
      have hdim : Module.finrank ℝ (E 2) = 2 := finrank_euclideanSpace_fin
      rw [hdim, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      ring
    have hνh_B2 : (ν_h (projC c ⁻¹' B2)).toReal ≤ 4 * ε * M_tr * (volume B2).toReal := by
      have hpre_meas : MeasurableSet (projC c ⁻¹' B2) := (continuous_projC c).measurable Metric.isOpen_ball.measurableSet
      have hsub_K : ∀ᵐ x ∂volume, x ∈ projC c ⁻¹' B2 →
          ENNReal.ofReal (h x) ≤ ENNReal.ofReal M_tr *
            (fiberShear c '' (Ioo (z₀ 0 - 2 * ε) (z₀ 0 + 2 * ε) ×ˢ B2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        filter_upwards [hh_KM] with x hxKM hxB2
        by_cases hxK : x ∈ K_M
        · have hx_dist : ‖projC c x - y₀‖ < δ' := by
            have : dist (projC c x) y₀ < 2 * ρ := hxB2
            rw [dist_eq_norm] at this
            have h2ρ : 2 * ρ ≤ δ' := by dsimp [ρ]; linarith [min_le_left (δ' / 2) ρ₁]
            exact this.trans_le h2ρ
          have hu_lt := hfiber_u x hxK hx_dist
          have hx_mem : x ∈ fiberShear c '' (Ioo (z₀ 0 - 2 * ε) (z₀ 0 + 2 * ε) ×ˢ B2) := by
            refine ⟨(x 0, projC c x), ⟨?_, hxB2⟩, (fiberShear c).right_inv x⟩
            rw [mem_Ioo]; rw [abs_lt] at hu_lt; constructor <;> linarith
          rw [indicator_of_mem hx_mem, mul_one]
          exact ENNReal.ofReal_le_ofReal (hhM x)
        · rw [hxKM hxK, ENNReal.ofReal_zero]; exact zero_le
      have himg_meas : MeasurableSet (fiberShear c '' (Ioo (z₀ 0 - 2 * ε) (z₀ 0 + 2 * ε) ×ˢ B2)) :=
        (fiberShear c).measurableEmbedding.measurableSet_image.mpr (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)
      have hle_enn : ν_h (projC c ⁻¹' B2) ≤ ENNReal.ofReal (4 * ε * M_tr) * volume B2 := by
        dsimp [ν_h]; rw [withDensity_apply _ hpre_meas]
        calc ∫⁻ x in projC c ⁻¹' B2, ENNReal.ofReal (h x) ∂volume
            ≤ ∫⁻ x in projC c ⁻¹' B2, ENNReal.ofReal M_tr *
                (fiberShear c '' (Ioo (z₀ 0 - 2 * ε) (z₀ 0 + 2 * ε) ×ˢ B2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume :=
              setLIntegral_mono_ae' hpre_meas hsub_K
          _ ≤ ∫⁻ x : E 3, ENNReal.ofReal M_tr *
                (fiberShear c '' (Ioo (z₀ 0 - 2 * ε) (z₀ 0 + 2 * ε) ×ˢ B2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal M_tr * volume (fiberShear c '' (Ioo (z₀ 0 - 2 * ε) (z₀ 0 + 2 * ε) ×ˢ B2)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator himg_meas, setLIntegral_one]
          _ = ENNReal.ofReal M_tr * (volume (Ioo (z₀ 0 - 2 * ε) (z₀ 0 + 2 * ε)) * volume B2) := by
              congr 1
              rw [← (measurePreserving_fiberShear c).measure_preimage himg_meas.nullMeasurableSet,
                (fiberShear c).injective.preimage_image, Measure.prod_prod]
          _ = ENNReal.ofReal (4 * ε * M_tr) * volume B2 := by
              rw [Real.volume_Ioo, ← mul_assoc, ← ENNReal.ofReal_mul hM_tr.le]
              congr 2; ring
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hle_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
    have hPB_bound : ∀ N : ℕ,
        ∫ y in B, P N y ∂volume ≤
          (ν_h (projC c ⁻¹' B2)).toReal +
          (ν_h univ).toReal *
            ∫ z in {z : E 3 | ρ / (1 + ‖c‖) ≤ ‖z‖},
              (2 * Real.pi * ((2 : ℝ)⁻¹ ^ N) ^ 2) ^ (-(3 : ℝ) / 2) *
                Real.exp (-‖z‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ N) ^ 2)) ∂volume := by
      intro N
      set t : ℝ := (2 : ℝ)⁻¹ ^ N
      have ht : 0 < t := by positivity
      have hPB_eq : ∫ y in B, P N y ∂volume = ∫ x in projC c ⁻¹' B, gMoll ν_h t x ∂volume := by
        have hI_int : Integrable (gMoll ν_h t) volume := integrable_gMoll ν_h ht
        have hI_ind : Integrable ((projC c ⁻¹' B).indicator (gMoll ν_h t)) volume :=
          hI_int.indicator ((continuous_projC c).measurable Metric.isOpen_ball.measurableSet)
        rw [← integral_indicator ((continuous_projC c).measurable Metric.isOpen_ball.measurableSet),
          ← (measurePreserving_fiberShear c).integral_comp (fiberShear c).measurableEmbedding]
        have hcomp_int : Integrable (fun p : ℝ × E 2 ↦
            (projC c ⁻¹' B).indicator (gMoll ν_h t) (fiberShear c p)) (volume.prod volume) :=
          (measurePreserving_fiberShear c).integrable_comp_emb (fiberShear c).measurableEmbedding |>.mpr hI_ind
        rw [MeasureTheory.integral_prod_symm _ hcomp_int, ← integral_indicator Metric.isOpen_ball.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ B
        · rw [indicator_of_mem hy]; dsimp [P, projDens]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only
          have hmem : fiberShear c (u, y) ∈ projC c ⁻¹' B := by
            have : projC c (fiberShear c (u, y)) = y := by
              have := (fiberShear c).left_inv (u, y); exact congrArg Prod.snd this
            rwa [mem_preimage, this]
          rw [indicator_of_mem hmem]; rfl
        · rw [indicator_of_notMem hy]
          have hzero : ∀ u : ℝ, (projC c ⁻¹' B).indicator (gMoll ν_h t) (fiberShear c (u, y)) = 0 := fun u ↦ by
            have hnot : fiberShear c (u, y) ∉ projC c ⁻¹' B := by
              have : projC c (fiberShear c (u, y)) = y := by
                have := (fiberShear c).left_inv (u, y); exact congrArg Prod.snd this
              rwa [mem_preimage, this]
            rw [indicator_of_notMem hnot]
          simp [hzero]
      rw [hPB_eq]
      have hker_int : Integrable (fun p : E 3 × E 3 ↦
          (projC c ⁻¹' B).indicator (fun x ↦
            (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - p.2‖ ^ 2 / (2 * t ^ 2))) p.1)
          (volume.prod ν_h) := by
        have h1 : Integrable (fun p : E 3 × E 3 ↦
            (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))) (volume.prod ν_h) := by
          have hm : Measurable fun p : E 3 × E 3 ↦
              (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2)) := by fun_prop
          refine ⟨hm.aestronglyMeasurable, ?_⟩
          change ∫⁻ p : E 3 × E 3, ‖(2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))‖ₑ ∂(volume.prod ν_h) < ⊤
          rw [lintegral_prod_symm (μ := volume) (ν := ν_h) _ hm.enorm.aemeasurable]
          have hrow : ∀ w : E 3, ∫⁻ x : E 3,
              ‖(2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))‖ₑ ∂volume = 1 := by
            intro w
            have hrew : ∀ x : E 3,
                ‖(2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))‖ₑ =
                ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) :=
              fun _ ↦ Real.enorm_eq_ofReal (by positivity)
            simp_rw [hrew]
            have hG0 : Integrable (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) volume :=
              (integrable_gaussian_E3 (a := 1 / (2 * t ^ 2)) (by positivity)).congr
                (ae_of_all _ fun z ↦ by dsimp only; congr 1; ring)
            have hi : Integrable (fun x : E 3 ↦
                (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) volume :=
              (hG0.comp_sub_right w).const_mul _
            rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity),
              integral_const_mul, integral_sub_right_eq_self (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) w]
            have hg3 : ∫ z : E 3, Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) ∂volume = (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) := by
              have h := gaussian_integral_E3 (a := 1 / (2 * t ^ 2)) (by positivity)
              have hEq : (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) =
                  fun z ↦ Real.exp (-(1 / (2 * t ^ 2)) * ‖z‖ ^ 2) := by ext z; congr 1; ring
              rw [hEq, h]; congr 1; field_simp [ht.ne']
            rw [hg3, ← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
          simp_rw [hrow, lintegral_const, one_mul]
          exact measure_lt_top ν_h univ
        have hS : MeasurableSet ((projC c ⁻¹' B) ×ˢ (univ : Set (E 3))) :=
          ((continuous_projC c).measurable Metric.isOpen_ball.measurableSet).prod MeasurableSet.univ
        refine (h1.indicator hS).congr (ae_of_all _ fun ⟨x, w⟩ ↦ ?_)
        dsimp only
        by_cases hx : x ∈ projC c ⁻¹' B
        · rw [indicator_of_mem (show (x, w) ∈ (projC c ⁻¹' B) ×ˢ univ from ⟨hx, mem_univ w⟩), indicator_of_mem hx]
        · rw [indicator_of_notMem (show (x, w) ∉ (projC c ⁻¹' B) ×ˢ univ from fun h ↦ hx h.1), indicator_of_notMem hx]
      have hswap : ∫ x in projC c ⁻¹' B, gMoll ν_h t x ∂volume =
          ∫ w : E 3, ∫ x in projC c ⁻¹' B,
            (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂volume ∂ν_h := by
        rw [← integral_indicator ((continuous_projC c).measurable Metric.isOpen_ball.measurableSet)]
        have h1 : ∀ x : E 3, (projC c ⁻¹' B).indicator (gMoll ν_h t) x =
            ∫ w : E 3, (projC c ⁻¹' B).indicator (fun x' ↦
              (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2))) x ∂ν_h := by
          intro x; by_cases hx : x ∈ projC c ⁻¹' B
          · rw [indicator_of_mem hx, gMoll, ← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
            dsimp only; rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx]
            symm
            refine integral_eq_zero_of_ae (ae_of_all _ fun w ↦ ?_)
            change (projC c ⁻¹' B).indicator _ x = 0
            rw [indicator_of_notMem hx]
        rw [integral_congr_ae (ae_of_all _ h1)]
        rw [MeasureTheory.integral_integral_swap hker_int]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        exact integral_indicator ((continuous_projC c).measurable Metric.isOpen_ball.measurableSet)
      rw [hswap]
      have hg3_unit : ∫ z : E 3, (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) ∂volume = 1 := by
        rw [integral_const_mul]
        have h := gaussian_integral_E3 (a := 1 / (2 * t ^ 2)) (by positivity)
        have hEq : (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) =
            fun z ↦ Real.exp (-(1 / (2 * t ^ 2)) * ‖z‖ ^ 2) := by ext z; congr 1; ring
        rw [hEq, h, show Real.pi / (1 / (2 * t ^ 2)) = 2 * Real.pi * t ^ 2 by field_simp [ht.ne'],
          ← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
      have hG_int : Integrable (fun z : E 3 ↦
          (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) volume :=
        ((integrable_gaussian_E3 (a := 1 / (2 * t ^ 2)) (by positivity)).congr
          (ae_of_all _ fun z ↦ by dsimp only; congr 1; ring)).const_mul _
      set tail_val : ℝ := ∫ z in {z : E 3 | ρ / (1 + ‖c‖) ≤ ‖z‖},
          (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) ∂volume
      have htail_nn : 0 ≤ tail_val := setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet
        fun _ _ ↦ by positivity
      have hpw_w : ∀ w : E 3,
          (∫ x in projC c ⁻¹' B,
            (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂volume) ≤
          (projC c ⁻¹' B2).indicator (fun _ ↦ (1 : ℝ)) w + tail_val := by
        intro w
        by_cases hw : w ∈ projC c ⁻¹' B2
        · rw [indicator_of_mem hw]
          refine (setIntegral_le_integral (hG_int.comp_sub_right w) (ae_of_all _ fun _ ↦ by positivity)).trans ?_
          rw [integral_sub_right_eq_self (fun z : E 3 ↦
            (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) w, hg3_unit]
          linarith
        · rw [indicator_of_notMem hw, zero_add]
          have hsub_z : (fun x : E 3 ↦ x - w) '' (projC c ⁻¹' B) ⊆ {z : E 3 | ρ / (1 + ‖c‖) ≤ ‖z‖} := by
            rintro _ ⟨x, hxB, rfl⟩
            have h1 : ‖projC c x - y₀‖ < ρ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hxB
            have h2 : 2 * ρ ≤ ‖projC c w - y₀‖ := by
              have : ¬ (dist (projC c w) y₀ < 2 * ρ) := hw
              simpa [dist_eq_norm] using not_lt.mp this
            have h3 : ρ ≤ ‖projC c (x - w)‖ := by
              have hlin : projC c (x - w) = (projC c x - y₀) - (projC c w - y₀) := by
                ext i; simp [projC, PiLp.sub_apply]; ring
              rw [hlin]
              have htri : ‖projC c w - y₀‖ - ‖projC c x - y₀‖ ≤ ‖(projC c x - y₀) - (projC c w - y₀)‖ := by
                rw [norm_sub_rev (projC c x - y₀)]; exact norm_sub_norm_le _ _
              linarith
            have hproj_le : ‖projC c (x - w)‖ ≤ (1 + ‖c‖) * ‖x - w‖ := by
              set v := x - w
              have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
              have hv_tail : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ v i.succ)‖ ≤ ‖v‖ := by
                refine le_of_sq_le_sq ?_ (norm_nonneg _)
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
                have hf1 : (1 : Fin 3) = Fin.succ 0 := rfl
                have hf2 : (2 : Fin 3) = Fin.succ 1 := rfl
                rw [hf1, hf2]; linarith [sq_nonneg ‖v 0‖]
              have hEq : projC c v = WithLp.toLp 2 (fun i : Fin 2 ↦ v i.succ) - (v 0) • c := by
                ext i; simp [projC, PiLp.sub_apply, PiLp.smul_apply, mul_comm]
              rw [hEq]
              calc ‖WithLp.toLp 2 (fun i : Fin 2 ↦ v i.succ) - v 0 • c‖
                  ≤ ‖WithLp.toLp 2 (fun i : Fin 2 ↦ v i.succ)‖ + ‖v 0 • c‖ := norm_sub_le _ _
                _ = ‖WithLp.toLp 2 (fun i : Fin 2 ↦ v i.succ)‖ + |v 0| * ‖c‖ := by
                    rw [norm_smul, Real.norm_eq_abs]
                _ ≤ ‖v‖ + ‖v‖ * ‖c‖ := by gcongr
                _ = (1 + ‖c‖) * ‖v‖ := by ring
            rw [mem_setOf_eq, div_le_iff₀ (by positivity)]
            nlinarith
          have htr : ∫ x in projC c ⁻¹' B,
              (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂volume =
              ∫ z in (fun x : E 3 ↦ x - w) '' (projC c ⁻¹' B),
                (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) ∂volume := by
            have hmp := measurePreserving_sub_right (volume : Measure (E 3)) w
            have hemb : MeasurableEmbedding (fun x : E 3 ↦ x - w) :=
              (Homeomorph.subRight w).measurableEmbedding
            exact (hmp.setIntegral_image_emb hemb
              (fun z : E 3 ↦ (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)))
              (projC c ⁻¹' B)).symm
          rw [htr]
          exact setIntegral_mono_set hG_int.integrableOn (ae_of_all _ fun _ ↦ by positivity)
            (Eventually.of_forall hsub_z)
      have hint_lhs : Integrable (fun w : E 3 ↦ ∫ x in projC c ⁻¹' B,
          (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂volume) ν_h :=
        (hker_int.integral_prod_right).congr (ae_of_all _ fun w ↦
          integral_indicator ((continuous_projC c).measurable Metric.isOpen_ball.measurableSet))
      have hint_rhs : Integrable (fun w : E 3 ↦ (projC c ⁻¹' B2).indicator (fun _ ↦ (1 : ℝ)) w + tail_val) ν_h :=
        ((integrable_const (1 : ℝ)).indicator ((continuous_projC c).measurable Metric.isOpen_ball.measurableSet)).add
          (integrable_const tail_val)
      refine (integral_mono hint_lhs hint_rhs hpw_w).trans (le_of_eq ?_)
      rw [integral_add ((integrable_const (1 : ℝ)).indicator ((continuous_projC c).measurable Metric.isOpen_ball.measurableSet))
        (integrable_const tail_val),
        integral_indicator ((continuous_projC c).measurable Metric.isOpen_ball.measurableSet),
        setIntegral_const, smul_eq_mul, mul_one, integral_const, smul_eq_mul, Measure.real, Measure.real]
    have htail_tend0 : Tendsto (fun N : ℕ ↦
        ∫ z in {z : E 3 | ρ / (1 + ‖c‖) ≤ ‖z‖},
          (2 * Real.pi * ((2 : ℝ)⁻¹ ^ N) ^ 2) ^ (-(3 : ℝ) / 2) *
            Real.exp (-‖z‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ N) ^ 2)) ∂volume) atTop (𝓝 0) := by
      set r_min : ℝ := ρ / (1 + ‖c‖)
      have hr_min : 0 < r_min := by positivity
      have hdom : ∀ N : ℕ,
          ∫ z in {z : E 3 | r_min ≤ ‖z‖},
            (2 * Real.pi * ((2 : ℝ)⁻¹ ^ N) ^ 2) ^ (-(3 : ℝ) / 2) *
              Real.exp (-‖z‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ N) ^ 2)) ∂volume ≤
          2 ^ (3 : ℕ) * Real.exp (-r_min ^ 2 / (4 * ((2 : ℝ)⁻¹ ^ N) ^ 2)) := by
        intro N
        set t : ℝ := (2 : ℝ)⁻¹ ^ N
        have ht : 0 < t := by positivity
        have hpw : ∀ z ∈ {z : E 3 | r_min ≤ ‖z‖},
            (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2)) ≤
            Real.exp (-r_min ^ 2 / (4 * t ^ 2)) *
              ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t ^ 2))) := by
          intro z hz
          have hsq : r_min ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hr_min.le hz 2
          rw [mul_left_comm, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
          have : (r_min ^ 2 + ‖z‖ ^ 2) / (4 * t ^ 2) ≤ ‖z‖ ^ 2 / (2 * t ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos ht]
          linarith [show -‖z‖ ^ 2 / (2 * t ^ 2) = -(‖z‖ ^ 2 / (2 * t ^ 2)) by ring,
            show -r_min ^ 2 / (4 * t ^ 2) + -‖z‖ ^ 2 / (4 * t ^ 2) = -((r_min ^ 2 + ‖z‖ ^ 2) / (4 * t ^ 2)) by ring]
        have hi1 : Integrable (fun z : E 3 ↦
            (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) volume :=
          ((integrable_gaussian_E3 (a := 1 / (2 * t ^ 2)) (by positivity)).congr
            (ae_of_all _ fun z ↦ by dsimp only; congr 1; ring)).const_mul _
        have hi2 : Integrable (fun z : E 3 ↦
            Real.exp (-r_min ^ 2 / (4 * t ^ 2)) *
              ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t ^ 2)))) volume :=
          (((integrable_gaussian_E3 (a := 1 / (4 * t ^ 2)) (by positivity)).congr
            (ae_of_all _ fun z ↦ by dsimp only; congr 1; ring)).const_mul _).const_mul _
        refine (setIntegral_mono_on hi1.integrableOn hi2.integrableOn
          (isClosed_le continuous_const continuous_norm).measurableSet hpw).trans ?_
        refine (setIntegral_le_integral hi2 (ae_of_all _ fun _ ↦ by positivity)).trans ?_
        rw [integral_const_mul, integral_const_mul]
        have hg4 : ∫ z : E 3, Real.exp (-‖z‖ ^ 2 / (4 * t ^ 2)) ∂volume = (4 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) := by
          have h := gaussian_integral_E3 (a := 1 / (4 * t ^ 2)) (by positivity)
          have hEq : (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (4 * t ^ 2))) =
              fun z ↦ Real.exp (-(1 / (4 * t ^ 2)) * ‖z‖ ^ 2) := by ext z; congr 1; ring
          rw [hEq, h]; congr 1; field_simp [ht.ne']
        rw [hg4]
        have hcoef : (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (4 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (3 : ℕ) := by
          have h4 : (4 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) := by
            rw [show 4 * Real.pi * t ^ 2 = 2 * (2 * Real.pi * t ^ 2) by ring,
              Real.mul_rpow (by norm_num) (by positivity)]
          rw [h4, mul_left_comm, ← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero, mul_one]
          have : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa using this
        calc Real.exp (-r_min ^ 2 / (4 * t ^ 2)) *
              ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (4 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2))
            ≤ Real.exp (-r_min ^ 2 / (4 * t ^ 2)) * (2 : ℝ) ^ (3 : ℕ) :=
              mul_le_mul_of_nonneg_left hcoef (Real.exp_nonneg _)
          _ = _ := mul_comm _ _
      refine squeeze_zero (fun N ↦ setIntegral_nonneg (isClosed_le continuous_const continuous_norm).measurableSet
        fun _ _ ↦ by positivity) hdom ?_
      have h0 : Tendsto (fun N : ℕ ↦ -r_min ^ 2 / (4 * ((2 : ℝ)⁻¹ ^ N) ^ 2)) atTop atBot := by
        have hrew : (fun N : ℕ ↦ -r_min ^ 2 / (4 * ((2 : ℝ)⁻¹ ^ N) ^ 2)) =
            fun N : ℕ ↦ -(r_min ^ 2 / 4) * ((4 : ℝ) ^ N) := by
          ext N
          have hpow : ((2 : ℝ)⁻¹ ^ N) ^ 2 = ((4 : ℝ) ^ N)⁻¹ := by
            rw [inv_pow, inv_pow, ← pow_mul, mul_comm N 2, pow_mul]; norm_num
          rw [hpow]; field_simp [show (4 : ℝ) ^ N ≠ 0 by positivity]
        rw [hrew]
        exact Tendsto.const_mul_atTop_of_neg (by linarith [show 0 < r_min ^ 2 / 4 by positivity])
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
      simpa using (Real.tendsto_exp_atBot.comp h0).const_mul ((2 : ℝ) ^ (3 : ℕ))
    have hPB_tend : Tendsto (fun N : ℕ ↦ ∫ y in B, P N y ∂volume) atTop (𝓝 (∫ y in B, f_inf y ∂volume)) := by
      haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ M0 + ∑' i, a i)
        (fun N ↦ (hP_cont N).aestronglyMeasurable) (integrable_const _)
        (fun N ↦ ae_of_all _ fun y ↦ hP_unif_bd N y) (ae_of_all _ fun y ↦ hf_inf y)
    have hRHS_tend : Tendsto (fun N : ℕ ↦
        (ν_h (projC c ⁻¹' B2)).toReal +
        (ν_h univ).toReal *
          ∫ z in {z : E 3 | ρ / (1 + ‖c‖) ≤ ‖z‖},
            (2 * Real.pi * ((2 : ℝ)⁻¹ ^ N) ^ 2) ^ (-(3 : ℝ) / 2) *
              Real.exp (-‖z‖ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ N) ^ 2)) ∂volume)
        atTop (𝓝 ((ν_h (projC c ⁻¹' B2)).toReal)) := by
      simpa using (htail_tend0.const_mul (ν_h univ).toReal).const_add (ν_h (projC c ⁻¹' B2)).toReal
    have hfB_le : ∫ y in B, f_inf y ∂volume ≤ (ν_h (projC c ⁻¹' B2)).toReal :=
      le_of_tendsto_of_tendsto' hPB_tend hRHS_tend hPB_bound
    have hfB_ge : (f_inf y₀ / 2) * (volume B).toReal ≤ ∫ y in B, f_inf y ∂volume := by
      haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have h1 : ∫ _y in B, (f_inf y₀ / 2) ∂volume ≤ ∫ y in B, f_inf y ∂volume := by
        refine setIntegral_mono_on (integrable_const _)
          (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall y₀ ρ) |>.mono_set Metric.ball_subset_closedBall)
          Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
        have hlt : dist y y₀ < ρ₁ := lt_of_lt_of_le hy (min_le_right _ _)
        have hd := hball_f hlt
        rw [Real.dist_eq] at hd
        linarith [(neg_abs_le (f_inf y - f_inf y₀)), abs_lt.mp hd]
      rwa [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at h1
    have hcontra : (f_inf y₀ / 2) * (volume B).toReal ≤ 16 * ε * M_tr * (volume B).toReal := by
      calc (f_inf y₀ / 2) * (volume B).toReal
          ≤ ∫ y in B, f_inf y ∂volume := hfB_ge
        _ ≤ (ν_h (projC c ⁻¹' B2)).toReal := hfB_le
        _ ≤ 4 * ε * M_tr * (volume B2).toReal := hνh_B2
        _ = 16 * ε * M_tr * (volume B).toReal := by rw [hB2_vol]; ring
    have hle_div : f_inf y₀ / 2 ≤ 16 * ε * M_tr := le_of_mul_le_mul_right hcontra hB_vol_pos
    have : 16 * ε * M_tr = f_inf y₀ / 4 := by dsimp [ε]; field_simp [hM_tr.ne']; ring
    linarith
  -- 3. Dominated convergence on `(E 2, ν')`: `P N → f_inf = 0` a.e. for `ν'`!
  have hae_zero : ∀ᵐ y ∂ν', Tendsto (fun N ↦ P N y) atTop (𝓝 0) := by
    have hae_s : ∀ᵐ y ∂ν', y ∈ {y : E 2 | ∃ z₀ ∈ K_M, projC c z₀ = y ∧ ∀ z ∈ K_M, projC c z = y → z = z₀} := by
      rwa [ae_iff]
    filter_upwards [hae_s] with y hy
    rw [← hf_zero_sing y hy]
    exact hf_inf y
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ M0 + ∑' i, a i)
    (fun N ↦ (hP_cont N).aestronglyMeasurable) (integrable_const _)
    (fun N ↦ ae_of_all _ fun y ↦ hP_unif_bd N y) hae_zero
  simpa [P] using htend

/-- **Tail bound on `∫ projDens c (gMoll ν_h (2^{-N₀})) dν'` from singleton vanishing:**
Under the hypotheses of `vanishing_projected_pairing`, for any `N₀ : ℕ`:
`ENNReal.ofReal (∫ y, projDens c (gMoll ν_h (2^{-N₀})) y ∂ν') ≤ ν' univ * ∑' d, supFiberL1 c (hBand ν_h (2^{-(N₀ + d)}))`. -/
theorem integral_projDens_gMoll_le_tail {h : E 3 → ℝ} (hh_m : Measurable h)
    {R₀ M_tr : ℝ} (hR₀ : 1 ≤ R₀) (hM_tr : 0 < M_tr)
    (hh0 : ∀ x, 0 ≤ h x) (hhM : ∀ x, h x ≤ M_tr)
    (hh_supp : ∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → h x = 0)
    {K_M : Set (E 3)} (hKM : IsCompact K_M)
    (hh_KM : ∀ᵐ x ∂volume, x ∉ K_M → h x = 0)
    (c : E 2)
    (hsum_tail : (∑' i : ℕ, supFiberL1 c (hBand (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) ((2 : ℝ)⁻¹ ^ i))) < ⊤)
    (ν' : Measure (E 2)) [IsFiniteMeasure ν']
    (hν'_sing : ν' {y : E 2 | ∃ z₀ ∈ K_M, projC c z₀ = y ∧ ∀ z ∈ K_M, projC c z = y → z = z₀}ᶜ = 0)
    (N₀ : ℕ) :
    ENNReal.ofReal (∫ y : E 2, projDens c (gMoll (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) ((2 : ℝ)⁻¹ ^ N₀)) y ∂ν') ≤
      ν' univ * ∑' d : ℕ, supFiberL1 c (hBand (volume.withDensity fun x ↦ ENNReal.ofReal (h x)) ((2 : ℝ)⁻¹ ^ (N₀ + d))) := by
  let ν_h : Measure (E 3) := volume.withDensity (fun x ↦ ENNReal.ofReal (h x))
  let P : ℕ → E 2 → ℝ := fun N y ↦ projDens c (gMoll ν_h ((2 : ℝ)⁻¹ ^ N)) y
  have htend0 := vanishing_projected_pairing hh_m hR₀ hM_tr hh0 hhM hh_supp hKM hh_KM c hsum_tail ν' hν'_sing
  let a : ℕ → ℝ := fun i ↦ (supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i))).toReal
  have ha_nn : ∀ i, 0 ≤ a i := fun _ ↦ ENNReal.toReal_nonneg
  have ha_fin : ∀ i, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i)) < ⊤ := fun i ↦
    (ENNReal.le_tsum i).trans_lt hsum_tail
  have ha_summ : Summable a := by
    refine summable_of_sum_le ha_nn (c := (∑' i, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i))).toReal) fun s ↦ ?_
    have h1 : ENNReal.ofReal (∑ i ∈ s, a i) ≤ ∑' i, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ha_nn i]
      calc ∑ i ∈ s, ENNReal.ofReal (a i) = ∑ i ∈ s, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i)) :=
            Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (ha_fin i).ne
        _ ≤ _ := ENNReal.sum_le_tsum s
    have h2 := ENNReal.toReal_mono hsum_tail.ne h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ ha_nn i)] at h2
  have hstep_le : ∀ (i : ℕ) (y : E 2), |P (i + 1) y - P i y| ≤ a i := fun i y ↦ by
    set t : ℝ := (2 : ℝ)⁻¹ ^ i
    have ht : 0 < t := by positivity
    have ht2 : (2 : ℝ)⁻¹ ^ (i + 1) = t / 2 := by dsimp [t]; rw [pow_succ, div_eq_mul_inv]
    have hint1 := (projDens_gMoll_props hh_m hM_tr (t := t / 2) (by positivity) hh0 hhM hh_supp c).2.2 y
    have hint2 := (projDens_gMoll_props hh_m hM_tr (t := t) ht hh0 hhM hh_supp c).2.2 y
    have hdiff : P (i + 1) y - P i y = projDens c (hBand ν_h t) y := by
      dsimp [P, projDens, hBand]
      rw [ht2, ← integral_sub hint1 hint2]
    rw [hdiff]
    have h1 : |projDens c (hBand ν_h t) y| ≤
        ∫ u : ℝ, |hBand ν_h t (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun j : Fin 2 ↦ y j + c j * u)))| ∂volume :=
      abs_integral_le_integral_abs
    have h2 : ENNReal.ofReal (∫ u : ℝ, |hBand ν_h t (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun j : Fin 2 ↦ y j + c j * u)))| ∂volume) ≤
        supFiberL1 c (hBand ν_h t) :=
      le_iSup (fun y' : E 2 ↦ ENNReal.ofReal (∫ u : ℝ,
        |hBand ν_h t (WithLp.toLp 2 (Fin.cases (motive := fun _ ↦ ℝ) u (fun j : Fin 2 ↦ y' j + c j * u)))| ∂volume)) y
    have h3 := ENNReal.toReal_mono (ha_fin i).ne h2
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] at h3
    exact h1.trans h3
  have hP_int_ν' : ∀ N : ℕ, Integrable (P N) ν' := by
    intro N
    obtain ⟨hcont, ⟨M_N, hM_N⟩, _⟩ := projDens_gMoll_props hh_m hM_tr (t := (2 : ℝ)⁻¹ ^ N) (by positivity) hh0 hhM hh_supp c
    exact (integrable_const M_N).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (show 0 ≤ P N y from integral_nonneg fun _ ↦ gMoll_nonneg ν_h (by positivity) _)]
        exact hM_N y)
  have ha_shift_summ : Summable fun d : ℕ ↦ a (N₀ + d) :=
    ha_summ.comp_injective (add_right_injective N₀)
  have hreal_bound : ∀ m : ℕ,
      ∫ y : E 2, P N₀ y ∂ν' - ∫ y : E 2, P (N₀ + m) y ∂ν' ≤
        (ν' univ).toReal * ∑' d : ℕ, a (N₀ + d) := by
    intro m
    rw [← integral_sub (hP_int_ν' N₀) (hP_int_ν' (N₀ + m))]
    have hpw : ∀ y : E 2, P N₀ y - P (N₀ + m) y ≤ ∑' d : ℕ, a (N₀ + d) := fun y ↦ by
      have htel : P (N₀ + m) y - P N₀ y = ∑ d ∈ Finset.range m, (P (N₀ + d + 1) y - P (N₀ + d) y) := by
        induction m with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
      have habs : |P N₀ y - P (N₀ + m) y| ≤ ∑ d ∈ Finset.range m, a (N₀ + d) := by
        rw [abs_sub_comm, htel]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ hstep_le (N₀ + d) y)
      exact ((le_abs_self _).trans habs).trans
        (ha_shift_summ.sum_le_tsum (Finset.range m) fun _ _ ↦ ha_nn _)
    refine (integral_mono ((hP_int_ν' N₀).sub (hP_int_ν' (N₀ + m))) (integrable_const _) hpw).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul, Measure.real]
  have hshift_tend : Tendsto (fun m : ℕ ↦ ∫ y : E 2, P N₀ y ∂ν' - ∫ y : E 2, P (N₀ + m) y ∂ν')
      atTop (𝓝 (∫ y : E 2, P N₀ y ∂ν')) := by
    have h0 : Tendsto (fun m : ℕ ↦ ∫ y : E 2, P (N₀ + m) y ∂ν') atTop (𝓝 0) := by
      have h1 := htend0.comp (tendsto_add_atTop_nat N₀)
      exact h1.congr fun m ↦ by dsimp [P]; rw [add_comm]
    simpa using h0.const_sub (∫ y : E 2, P N₀ y ∂ν')
  have hle_real : ∫ y : E 2, P N₀ y ∂ν' ≤ (ν' univ).toReal * ∑' d : ℕ, a (N₀ + d) :=
    le_of_tendsto' hshift_tend hreal_bound
  have htsum_eq : ENNReal.ofReal (∑' d : ℕ, a (N₀ + d)) =
      ∑' d : ℕ, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ (N₀ + d))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun d ↦ ha_nn (N₀ + d)) ha_shift_summ]
    exact tsum_congr fun d ↦ ENNReal.ofReal_toReal (ha_fin (N₀ + d)).ne
  calc ENNReal.ofReal (∫ y : E 2, P N₀ y ∂ν')
      ≤ ENNReal.ofReal ((ν' univ).toReal * ∑' d : ℕ, a (N₀ + d)) := ENNReal.ofReal_le_ofReal hle_real
    _ = ENNReal.ofReal (ν' univ).toReal * ENNReal.ofReal (∑' d : ℕ, a (N₀ + d)) :=
        ENNReal.ofReal_mul ENNReal.toReal_nonneg
    _ = ν' univ * ∑' d : ℕ, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ (N₀ + d))) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top ν' univ), htsum_eq]

/-! ### Part 4: Pointwise 2D Gaussian Comparison Inequality (`gE_le_fourier_diff_add_tail`) -/

/-- **Pointwise 2D Gaussian Comparison Inequality:**
Given `ν_M = volume.withDensity (ofReal ∘ g_M)` (by `Measure.ext_of_charFun` from `fHat3 g_M = charFun ν_M`),
`h_M = min(g_M, M_tr)`, `ν_h = volume.withDensity (ofReal ∘ h_M)`, and `ν'` supported on singleton
projections of `K_M`, we bound `(2π σ_r²)⁻¹ * gE σ_r (ν_M.map (projC c)) ν'` by:
1. truncation swap error `(2π σ_r²)⁻¹ * ν'(univ) * ∫ (g_M - h_M)`,
2. 2D Fourier pairing with difference multiplier `|exp(-σ_r² ‖ξ‖² / 2) - exp(-t_H² ‖liftC c ξ‖² / 2)|`,
3. GWZ fine tail `ν'(univ) * ∑_{d ≥ 0} supFiberL1 c (hBand ν_h (2^{-(N₀ + d)}))`. -/
theorem gE_le_fourier_diff_add_tail
    {ν_M : Measure (E 3)} [IsFiniteMeasure ν_M]
    {g_M : E 3 → ℝ} (hg_m : Measurable g_M) (hg0 : ∀ x, 0 ≤ g_M x)
    (hg1 : Integrable g_M volume)
    (hfHat : ∀ ξ : E 3, fHat3 g_M ξ = charFun ν_M ξ)
    {R₀ M_tr : ℝ} (hR₀ : 1 ≤ R₀) (hM_tr : 0 < M_tr)
    (hg_supp : ∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → g_M x = 0)
    {K_M : Set (E 3)} (hKM : IsCompact K_M)
    (hνM_KM : ν_M K_Mᶜ = 0)
    (c : E 2) (ν' : Measure (E 2)) [IsFiniteMeasure ν']
    (hν'_sing : ν' {y : E 2 | ∃ z₀ ∈ K_M, projC c z₀ = y ∧ ∀ z ∈ K_M, projC c z = y → z = z₀}ᶜ = 0)
    {σ_r : ℝ} (hσ_r : 0 < σ_r) (N₀ : ℕ) :
    let h_M : E 3 → ℝ := fun x ↦ min (g_M x) M_tr
    let ν_h : Measure (E 3) := volume.withDensity (fun x ↦ ENNReal.ofReal (h_M x))
    let t_H : ℝ := (2 : ℝ)⁻¹ ^ N₀
    ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (ν_M.map (projC c)) ν') ≤
      ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹) * ν' univ *
        ∫⁻ x : E 3, ENNReal.ofReal (g_M x - h_M x) ∂volume +
      ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ))) *
        ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun ν_h (liftC c ξ)‖ * ‖charFun ν' ξ‖ *
          |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)|) ∂volume +
      ν' univ * ∑' d : ℕ, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ (N₀ + d))) := by
  intro h_M ν_h t_H
  let ν_g : Measure (E 3) := volume.withDensity (fun x ↦ ENNReal.ofReal (g_M x))
  haveI : IsFiniteMeasure ν_g := ⟨by
    dsimp [ν_g]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg1 (ae_of_all _ hg0)]
    exact ENNReal.ofReal_lt_top⟩
  have hν_eq : ν_g = ν_M := by
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    rw [charFun_withDensity_eq_fHat3 hg_m hg0 ξ, hfHat ξ]
  have hh_m : Measurable h_M := hg_m.min measurable_const
  have hh0 : ∀ x, 0 ≤ h_M x := fun x ↦ le_min (hg0 x) hM_tr.le
  have hhM : ∀ x, h_M x ≤ M_tr := fun x ↦ min_le_right _ _
  have hh_supp : ∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → h_M x = 0 := fun x hx ↦ by
    dsimp [h_M]; rw [hg_supp x hx, min_eq_left hM_tr.le]
  have hh_int : Integrable h_M volume :=
    hg1.mono' hh_m.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hh0 x)]; exact min_le_left _ _)
  haveI : IsFiniteMeasure ν_h := ⟨by
    dsimp [ν_h]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh0)]
    exact ENNReal.ofReal_lt_top⟩
  by_cases hν'0 : ν' univ = 0
  · have hν'_zero : ν' = 0 := Measure.measure_univ_eq_zero.mp hν'0
    rw [hν'_zero]; unfold gE; simp
  by_cases htail_top : (∑' d : ℕ, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ (N₀ + d)))) = ⊤
  · rw [htail_top, ENNReal.mul_top hν'0, add_top]; exact le_top
  have htail_fin : (∑' d : ℕ, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ (N₀ + d)))) < ⊤ := lt_top_iff_ne_top.mpr htail_top
  have hsum_all_fin : (∑' i : ℕ, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i))) < ⊤ := by
    have hsplit : (∑' i : ℕ, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i))) =
        (∑ i ∈ Finset.range N₀, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i))) +
        ∑' d : ℕ, supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ (N₀ + d))) := by
      have h0 : ∀ (M : ℕ) (f : ℕ → ℝ≥0∞), (∑' i : ℕ, f i) = (∑ i ∈ Finset.range M, f i) + ∑' d : ℕ, f (M + d) := by
        intro M f
        induction M with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, add_assoc, ih]
          congr 1
          have hstep := tsum_eq_zero_add' (f := fun d ↦ f (k + d)) ENNReal.summable
          rw [add_zero] at hstep; rw [hstep]; congr 1
          exact tsum_congr fun d ↦ congrArg f (by omega)
      exact h0 N₀ _
    rw [hsplit]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun i _ ↦ ?_, htail_fin⟩
    set C_tail_line : ℝ := 256 * volume.real (Metric.closedBall (0 : E 3) R₀) * Real.sqrt (16 * Real.pi)
    have hsup_le : supFiberL1 c (hBand ν_h ((2 : ℝ)⁻¹ ^ i)) ≤ ENNReal.ofReal ((4 * R₀ + C_tail_line) * M_tr) := by
      refine iSup_le fun y ↦ ENNReal.ofReal_le_ofReal ?_
      have hlb := line_integral_hBand_bounds hh_m (R₀ := R₀) (M := M_tr) (t := (2 : ℝ)⁻¹ ^ i) hR₀ hM_tr.le
        (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) hh0 hhM hh_int hh_supp y c
      exact hlb.2.2.2.trans hlb.2.2.1
    exact hsup_le.trans_lt ENNReal.ofReal_lt_top
  have hh_KM : ∀ᵐ x ∂volume, x ∉ K_M → h_M x = 0 := by
    have h0 : ∫⁻ x in K_Mᶜ, ENNReal.ofReal (g_M x) ∂volume = 0 := by
      rw [← withDensity_apply _ hKM.isClosed.measurableSet.compl]
      change ν_g K_Mᶜ = 0; rw [hν_eq, hνM_KM]
    have hae := (setLIntegral_eq_zero_iff' hKM.isClosed.measurableSet.compl
      (show Measurable fun x ↦ ENNReal.ofReal (g_M x) from ENNReal.measurable_ofReal.comp hg_m).aemeasurable).mp h0
    filter_upwards [hae] with x hx hxK
    have hg_le0 : g_M x ≤ 0 := ENNReal.ofReal_eq_zero.mp (hx hxK)
    have hg_eq0 : g_M x = 0 := le_antisymm hg_le0 (hg0 x)
    dsimp [h_M]; rw [hg_eq0, min_eq_left hM_tr.le]
  haveI : IsFiniteMeasure (ν_M.map (projC c)) := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure (ν_h.map (projC c)) := Measure.isFiniteMeasure_map _ _
  have hdiff_int : Integrable (fun x : E 3 ↦ g_M x - h_M x) volume := hg1.sub hh_int
  have hgE_swap : gE σ_r (ν_M.map (projC c)) ν' ≤
      gE σ_r (ν_h.map (projC c)) ν' + (ν' univ).toReal * ∫ x : E 3, (g_M x - h_M x) ∂volume := by
    unfold gE
    have hK_c : Continuous fun z : E 2 ↦ ∫ y : E 2, Real.exp (-‖z - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂ν' := by
      refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
        (fun z ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
        (fun z ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        (integrable_const _) (ae_of_all _ fun y ↦ by fun_prop)
    have hK_le : ∀ z : E 2, ∫ y : E 2, Real.exp (-‖z - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂ν' ≤ (ν' univ).toReal := fun z ↦ by
      calc ∫ y : E 2, Real.exp (-‖z - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂ν'
          ≤ ∫ _y : E 2, (1 : ℝ) ∂ν' :=
            integral_mono ((integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
                exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
              (integrable_const _) (fun y ↦ Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        _ = (ν' univ).toReal := by rw [integral_const, smul_eq_mul, mul_one, Measure.real]
    have hK_nn : ∀ z : E 2, 0 ≤ ∫ y : E 2, Real.exp (-‖z - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂ν' := fun _ ↦
      integral_nonneg fun _ ↦ Real.exp_nonneg _
    rw [← hν_eq, integral_map (continuous_projC c).measurable.aemeasurable hK_c.aestronglyMeasurable,
      integral_map (continuous_projC c).measurable.aemeasurable hK_c.aestronglyMeasurable]
    dsimp [ν_g, ν_h]
    rw [integral_withDensity_eq_integral_toReal_smul
        (show Measurable fun x ↦ ENNReal.ofReal (g_M x) from ENNReal.measurable_ofReal.comp hg_m)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable fun x ↦ ENNReal.ofReal (h_M x) from ENNReal.measurable_ofReal.comp hh_m)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hrew1 : ∀ x : E 3, (ENNReal.ofReal (g_M x)).toReal •
        (∫ y : E 2, Real.exp (-‖projC c x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂ν') =
        g_M x * (∫ y : E 2, Real.exp (-‖projC c x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂ν') := fun x ↦ by
      rw [ENNReal.toReal_ofReal (hg0 x), smul_eq_mul]
    have hrew2 : ∀ x : E 3, (ENNReal.ofReal (h_M x)).toReal •
        (∫ y : E 2, Real.exp (-‖projC c x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂ν') =
        h_M x * (∫ y : E 2, Real.exp (-‖projC c x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂ν') := fun x ↦ by
      rw [ENNReal.toReal_ofReal (hh0 x), smul_eq_mul]
    simp_rw [hrew1, hrew2]
    have hi_g : Integrable (fun x : E 3 ↦ g_M x * ∫ y : E 2, Real.exp (-‖projC c x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂ν') volume :=
      (hg1.const_mul (ν' univ).toReal).mono'
        (hg_m.mul (hK_c.measurable.comp (continuous_projC c).measurable)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (hK_nn _)), mul_comm (ν' univ).toReal]
          exact mul_le_mul_of_nonneg_left (hK_le _) (hg0 x))
    have hi_h : Integrable (fun x : E 3 ↦ h_M x * ∫ y : E 2, Real.exp (-‖projC c x - y‖ ^ 2 / (2 * σ_r ^ 2)) ∂ν') volume :=
      hi_g.mono' (hh_m.mul (hK_c.measurable.comp (continuous_projC c).measurable)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hh0 x) (hK_nn _))]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hK_nn _))
    rw [← integral_const_mul, ← integral_add hi_h (hdiff_int.const_mul _)]
    refine integral_mono hi_g (hi_h.add (hdiff_int.const_mul _)) fun x ↦ ?_
    have hle_diff : 0 ≤ g_M x - h_M x := sub_nonneg.mpr (min_le_left _ _)
    nlinarith [hK_le (projC c x)]
  have hint_g : ∀ {a : ℝ}, 0 < a → Integrable (fun ξ : E 2 ↦ Real.exp (-(a * ‖ξ‖ ^ 2) / 2)) volume := by
    intro a ha
    have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 2)
      (b := ((a / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
    refine hg.congr (ae_of_all _ fun ξ ↦ ?_)
    have e : -((a / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ) =
        ((-(a * ‖ξ‖ ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
    change ‖Complex.exp (-((a / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * _)‖ = _
    rw [e, Complex.norm_exp, Complex.ofReal_re]
  have hfourier_diff :
      (2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (ν_h.map (projC c)) ν' -
        ∫ y : E 2, projDens c (gMoll ν_h t_H) y ∂ν' ≤
      (2 * Real.pi) ^ (-(2 : ℝ)) *
        ∫ ξ : E 2, ‖charFun ν_h (liftC c ξ)‖ * ‖charFun ν' ξ‖ *
          |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)| ∂volume := by
    have h1 : (2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (ν_h.map (projC c)) ν' =
        ((2 * Real.pi) ^ (-(2 : ℝ)) : ℝ) *
          (∫ ξ : E 2, charFun ν_h (liftC c ξ) * starRingEnd ℂ (charFun ν' ξ) *
            (Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) ∂volume).re := by
      have hJf := J_eq_fourier (ν_h.map (projC c)) ν' hσ_r
      have hJ_re : J σ_r (ν_h.map (projC c)) ν' =
          ((2 * Real.pi) ^ (-(1 : ℝ)) : ℝ) *
            (∫ ξ : E 2, charFun ν_h (liftC c ξ) * starRingEnd ℂ (charFun ν' ξ) *
              (Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) ∂volume).re := by
        have hre := congrArg Complex.re hJf
        simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
        rw [hre]
        have hpow : (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi) ^ (-(1 : ℝ)) := by norm_num
        rw [hpow]
        congr 2
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only
        rw [charFun_map_projC ν_h c ξ]
      have hgE_J : gE σ_r (ν_h.map (projC c)) ν' = σ_r ^ 2 * J σ_r (ν_h.map (projC c)) ν' := by
        unfold J
        rw [Nat.cast_ofNat, Real.rpow_neg hσ_r.le, Real.rpow_two]; field_simp [hσ_r.ne']
      rw [hgE_J, hJ_re]
      have hpi : (2 * Real.pi * σ_r ^ 2)⁻¹ * σ_r ^ 2 * (2 * Real.pi) ^ (-(1 : ℝ)) = (2 * Real.pi) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg_one, Real.rpow_neg (by positivity), Real.rpow_two]; field_simp [Real.pi_pos.ne', hσ_r.ne']
      set I_re : ℝ := (∫ ξ : E 2, charFun ν_h (liftC c ξ) * starRingEnd ℂ (charFun ν' ξ) *
        (Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) ∂volume).re
      calc (2 * Real.pi * σ_r ^ 2)⁻¹ * (σ_r ^ 2 * ((2 * Real.pi) ^ (-(1 : ℝ)) * I_re))
          = ((2 * Real.pi * σ_r ^ 2)⁻¹ * σ_r ^ 2 * (2 * Real.pi) ^ (-(1 : ℝ))) * I_re := by ring
        _ = (2 * Real.pi) ^ (-(2 : ℝ)) * I_re := by rw [hpi]
    have h2 := integral_projDens_gMoll_eq_fourier ν_h ν' c (by positivity : 0 < t_H)
    have hi_σ : Integrable (fun ξ : E 2 ↦ charFun ν_h (liftC c ξ) * starRingEnd ℂ (charFun ν' ξ) *
        (Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)) volume := by
      refine ((hint_g (sq_pos_of_pos hσ_r)).const_mul (ν_h.real univ * ν'.real univ)).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact (((measurable_charFun.comp (continuous_liftC c).measurable).mul
          (Complex.continuous_conj.measurable.comp measurable_charFun)).mul
          (Complex.continuous_ofReal.measurable.comp (by fun_prop))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) (by positivity))
          (Real.exp_nonneg _)
    have hi_tH : Integrable (fun ξ : E 2 ↦ charFun ν_h (liftC c ξ) * starRingEnd ℂ (charFun ν' ξ) *
        (Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) : ℝ)) volume := by
      refine ((hint_g (by positivity : (0 : ℝ) < t_H ^ 2)).const_mul (ν_h.real univ * ν'.real univ)).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact (((measurable_charFun.comp (continuous_liftC c).measurable).mul
          (Complex.continuous_conj.measurable.comp measurable_charFun)).mul
          (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
            (((measurable_const.mul ((continuous_liftC c).measurable.norm.pow_const 2)).neg).div_const 2)))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        have hge : ‖ξ‖ ≤ ‖liftC c ξ‖ := (norm_liftC_bounds (b := max |c 0| |c 1|) (le_max_of_le_left (abs_nonneg _))
          (fun i ↦ by fin_cases i; exact le_max_left _ _; exact le_max_right _ _) ξ).1
        have hexp_le : Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) ≤ Real.exp (-(t_H ^ 2 * ‖ξ‖ ^ 2) / 2) := by
          apply Real.exp_le_exp.mpr
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hge 2
          nlinarith [sq_nonneg t_H]
        exact mul_le_mul (mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) (by positivity))
          hexp_le (Real.exp_nonneg _) (by positivity)
    rw [h1, h2, ← mul_sub, ← Complex.sub_re, ← integral_sub hi_σ hi_tH]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans (le_of_eq ?_)))
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_conj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have htail_le := integral_projDens_gMoll_le_tail hh_m hR₀ hM_tr hh0 hhM hh_supp hKM hh_KM c hsum_all_fin ν' hν'_sing N₀
  have hdiff_int_E2 : Integrable (fun ξ : E 2 ↦ ‖charFun ν_h (liftC c ξ)‖ * ‖charFun ν' ξ‖ *
      |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)|) volume := by
    refine (((hint_g (sq_pos_of_pos hσ_r)).add (hint_g (by positivity : (0 : ℝ) < t_H ^ 2))).const_mul
      (ν_h.real univ * ν'.real univ)).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact (((measurable_charFun.comp (continuous_liftC c).measurable).norm.mul measurable_charFun.norm).mul
        (((by fun_prop : Continuous fun ξ : E 2 ↦ Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2)).measurable.sub
          (Real.continuous_exp.measurable.comp
            (((measurable_const.mul ((continuous_liftC c).measurable.norm.pow_const 2)).neg).div_const 2))).abs)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hge : ‖ξ‖ ≤ ‖liftC c ξ‖ := (norm_liftC_bounds (b := max |c 0| |c 1|) (le_max_of_le_left (abs_nonneg _))
        (fun i ↦ by fin_cases i; exact le_max_left _ _; exact le_max_right _ _) ξ).1
      have hexp_le : Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2) ≤ Real.exp (-(t_H ^ 2 * ‖ξ‖ ^ 2) / 2) := by
        apply Real.exp_le_exp.mpr
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hge 2
        nlinarith [sq_nonneg t_H]
      have habs : |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)| ≤
          Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) + Real.exp (-(t_H ^ 2 * ‖ξ‖ ^ 2) / 2) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
        linarith
      exact mul_le_mul (mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) (by positivity))
        habs (abs_nonneg _) (by positivity)
  have hcomb : (2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (ν_M.map (projC c)) ν' ≤
      (2 * Real.pi * σ_r ^ 2)⁻¹ * ((ν' univ).toReal * ∫ x : E 3, (g_M x - h_M x) ∂volume) +
      (2 * Real.pi) ^ (-(2 : ℝ)) *
        ∫ ξ : E 2, ‖charFun ν_h (liftC c ξ)‖ * ‖charFun ν' ξ‖ *
          |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)| ∂volume +
      ∫ y : E 2, projDens c (gMoll ν_h t_H) y ∂ν' := by
    have hmul := mul_le_mul_of_nonneg_left hgE_swap (by positivity : (0 : ℝ) ≤ (2 * Real.pi * σ_r ^ 2)⁻¹)
    linarith
  calc ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * gE σ_r (ν_M.map (projC c)) ν')
      ≤ ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * ((ν' univ).toReal * ∫ x : E 3, (g_M x - h_M x) ∂volume) +
          (2 * Real.pi) ^ (-(2 : ℝ)) *
            ∫ ξ : E 2, ‖charFun ν_h (liftC c ξ)‖ * ‖charFun ν' ξ‖ *
              |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)| ∂volume +
          ∫ y : E 2, projDens c (gMoll ν_h t_H) y ∂ν') := ENNReal.ofReal_le_ofReal hcomb
    _ ≤ ENNReal.ofReal ((2 * Real.pi * σ_r ^ 2)⁻¹ * ((ν' univ).toReal * ∫ x : E 3, (g_M x - h_M x) ∂volume)) +
        ENNReal.ofReal ((2 * Real.pi) ^ (-(2 : ℝ)) *
            ∫ ξ : E 2, ‖charFun ν_h (liftC c ξ)‖ * ‖charFun ν' ξ‖ *
              |Real.exp (-(σ_r ^ 2 * ‖ξ‖ ^ 2) / 2) - Real.exp (-(t_H ^ 2 * ‖liftC c ξ‖ ^ 2) / 2)| ∂volume) +
        ENNReal.ofReal (∫ y : E 2, projDens c (gMoll ν_h t_H) y ∂ν') :=
        ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
    _ ≤ _ := by
        refine add_le_add (add_le_add ?_ ?_) htail_le
        · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top ν' univ), ← mul_assoc,
            ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun x ↦ sub_nonneg.mpr (min_le_left _ _))]
        · rw [ENNReal.ofReal_mul (by positivity),
            ofReal_integral_eq_lintegral_ofReal hdiff_int_E2 (ae_of_all _ fun _ ↦ by positivity)]

end SingletonRect.MatchHelpers
