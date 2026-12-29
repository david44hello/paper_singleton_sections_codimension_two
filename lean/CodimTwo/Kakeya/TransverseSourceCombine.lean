-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Kakeya.TwoAngleSwitch
import CodimTwo.Kakeya.FourVolume
import CodimTwo.Kakeya.CenteredSlab
import CodimTwo.Kakeya.TransverseSource
import CodimTwo.Kakeya.TotalSourceTrace
import CodimTwo.Kakeya.KeepingBin

/-!
# Transverse-band source estimate (`kakang_transverse_source`)

Combines the standalone 6D 4-volume inverse moment (`FourVolume`), centered scalar slab and
angular union bounds (`CenteredSlab`), dyadic bin transverse estimate (`TransverseSource`),
total-source Fourier trace (`TotalSourceTrace`), and keeping-the-bin / `τ`-optimization
(`KeepingBin`) to establish `HasTransverseSource` for `TwoAngleSwitch`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical

namespace CodimTwo.Kakeya

open KPlane CodimTwo

/-! ### Section 0: Small measurability and continuity helpers -/

private lemma tsc_measurable_ennreal_tsum {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι]
    {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑' i : ι, f i x) := by
  have heq : (fun x => ∑' i : ι, f i x) =
      fun x => ⨆ s : Finset ι, ∑ i ∈ s, f i x := by
    funext x; exact ENNReal.tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ => hf i

private lemma tsc_continuous_PA (A : Mat 4 2) : Continuous (PA A) := by
  unfold PA
  exact continuous_snd.sub ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin A)).comp continuous_fst)

/-! ### Section 1: Parameter-box geometry and measure lower bounds -/

private lemma tsc_omega_disjoint {b b_band : ℝ} (hb : 0 < b) (hbb : 0 < b_band)
    {ω₁ ω₂ : OmegaIdx b b_band} (hne : ω₁ ≠ ω₂) :
    Disjoint (omegaQSet ω₁ ×ˢ omegaWSet ω₁) (omegaQSet ω₂ ×ˢ omegaWSet ω₂) := by
  rw [Set.disjoint_left]
  rintro ⟨Q, w⟩ ⟨hQ1, hw1⟩ ⟨hQ2, hw2⟩
  apply hne
  have h1 : ω₁.1 = ω₂.1 := hQ1.1.symm.trans hQ2.1
  have h2 : ω₁.2.1 = ω₂.2.1 := by
    have hps := phiStep_pos b_band
    have hm1 := hQ1.2
    have hm2 := hQ2.2
    unfold omegaPhiSet at hm1 hm2
    apply Fin.ext
    by_contra hne_v
    rcases lt_or_gt_of_ne hne_v with hlt | hgt
    · have hle : (ω₁.2.1.val : ℝ) + 1 ≤ (ω₂.2.1.val : ℝ) := by exact_mod_cast hlt
      have : ((ω₁.2.1.val : ℝ) + 1) * phiStep b_band ≤ (ω₂.2.1.val : ℝ) * phiStep b_band :=
        mul_le_mul_of_nonneg_right hle hps.le
      linarith [hm1.2, hm2.1]
    · have hle : (ω₂.2.1.val : ℝ) + 1 ≤ (ω₁.2.1.val : ℝ) := by exact_mod_cast hgt
      have : ((ω₂.2.1.val : ℝ) + 1) * phiStep b_band ≤ (ω₁.2.1.val : ℝ) * phiStep b_band :=
        mul_le_mul_of_nonneg_right hle hps.le
      linarith [hm2.2, hm1.1]
  have h3 : ω₁.2.2 = ω₂.2.2 := by
    funext i
    have hws := wStep_pos hb b_band
    have hm1 := hw1 i
    have hm2 := hw2 i
    unfold omegaWCoordSet at hm1 hm2
    apply Fin.ext
    by_contra hne_v
    rcases lt_or_gt_of_ne hne_v with hlt | hgt
    · have hnotlast : ¬ ((ω₁.2.2 i).val + 1 = nW b b_band) := by
        have := (ω₂.2.2 i).isLt; omega
      rw [if_neg hnotlast] at hm1
      have hlo2 : -2 * b + ((ω₂.2.2 i).val : ℝ) * wStep b b_band ≤ w 0 i := by
        split_ifs at hm2 with hlast <;> exact hm2.1
      have hle : ((ω₁.2.2 i).val : ℝ) + 1 ≤ ((ω₂.2.2 i).val : ℝ) := by exact_mod_cast hlt
      have : (((ω₁.2.2 i).val : ℝ) + 1) * wStep b b_band ≤
          ((ω₂.2.2 i).val : ℝ) * wStep b b_band :=
        mul_le_mul_of_nonneg_right hle hws.le
      linarith [hm1.2, hlo2]
    · have hnotlast : ¬ ((ω₂.2.2 i).val + 1 = nW b b_band) := by
        have := (ω₁.2.2 i).isLt; omega
      rw [if_neg hnotlast] at hm2
      have hlo1 : -2 * b + ((ω₁.2.2 i).val : ℝ) * wStep b b_band ≤ w 0 i := by
        split_ifs at hm1 with hlast <;> exact hm1.1
      have hle : ((ω₂.2.2 i).val : ℝ) + 1 ≤ ((ω₁.2.2 i).val : ℝ) := by exact_mod_cast hgt
      have : (((ω₂.2.2 i).val : ℝ) + 1) * wStep b b_band ≤
          ((ω₁.2.2 i).val : ℝ) * wStep b b_band :=
        mul_le_mul_of_nonneg_right hle hws.le
      linarith [hm2.2, hlo1]
  exact Prod.ext h1 (Prod.ext h2 h3)

private lemma tsc_haarO_omegaQSet {b b_band : ℝ} (ω : OmegaIdx b b_band) :
    haarO 2 (omegaQSet ω) = ENNReal.ofReal (phiStep b_band / (4 * Real.pi)) := by
  rw [← map_rot2_unifAngle_eq_haarO, Measure.map_apply continuous_rot2.measurable
    (measurableSet_omegaQSet ω)]
  have hsub : omegaPhiSet b_band ω.2.1 ⊆ Set.Ico 0 (2 * Real.pi) := by
    intro φ hφ
    have hps := phiStep_pos b_band
    have hnp : (0 : ℝ) < (nPhi b_band : ℝ) := by exact_mod_cast nPhi_pos b_band
    have hle : (ω.2.1.val : ℝ) + 1 ≤ (nPhi b_band : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt ω.2.1.isLt
    constructor
    · exact le_trans (mul_nonneg (Nat.cast_nonneg _) hps.le) hφ.1
    · calc φ < ((ω.2.1.val : ℝ) + 1) * phiStep b_band := hφ.2
        _ ≤ (nPhi b_band : ℝ) * phiStep b_band := mul_le_mul_of_nonneg_right hle hps.le
        _ = 2 * Real.pi := by unfold phiStep; field_simp [hnp.ne']
  set S₀ : Set (Bool × ℝ) := (Set.univ : Set Bool) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)
  have hpre_eq : (fun p : Bool × ℝ => rot2 p.1 p.2) ⁻¹' omegaQSet ω ∩ S₀ =
      {ω.1} ×ˢ omegaPhiSet b_band ω.2.1 := by
    ext ⟨ε, φ⟩
    simp only [S₀, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_singleton_iff, omegaQSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hφ⟩
      rw [rot2Inv_rot2 ε hφ] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨rfl, hφ⟩
      have hφ' := hsub hφ
      rw [rot2Inv_rot2 ω.1 hφ']
      exact ⟨⟨rfl, hφ⟩, hφ'⟩
  have hcompl : unifAngle S₀ᶜ = 0 := by
    unfold unifAngle
    have hsub_c : S₀ᶜ ⊆ (Set.univ : Set Bool) ×ˢ (Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ := by
      rintro ⟨ε, φ⟩ h
      exact ⟨trivial, fun hφ => h ⟨trivial, hφ⟩⟩
    refine measure_mono_null hsub_c ?_
    rw [Measure.prod_prod, smul_apply, Measure.restrict_apply measurableSet_Ico.compl,
      Set.compl_inter_self, measure_empty, smul_zero, mul_zero]
  have hmeas_eq : unifAngle ((fun p : Bool × ℝ => rot2 p.1 p.2) ⁻¹' omegaQSet ω) =
      unifAngle ({ω.1} ×ˢ omegaPhiSet b_band ω.2.1) := by
    rw [← hpre_eq]
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc unifAngle ((fun p : Bool × ℝ => rot2 p.1 p.2) ⁻¹' omegaQSet ω)
        ≤ unifAngle (((fun p : Bool × ℝ => rot2 p.1 p.2) ⁻¹' omegaQSet ω ∩ S₀) ∪ S₀ᶜ) :=
          measure_mono fun p hp => by
            by_cases hS : p ∈ S₀
            · exact Or.inl ⟨hp, hS⟩
            · exact Or.inr hS
      _ ≤ unifAngle ((fun p : Bool × ℝ => rot2 p.1 p.2) ⁻¹' omegaQSet ω ∩ S₀) + unifAngle S₀ᶜ :=
          measure_union_le _ _
      _ = unifAngle ((fun p : Bool × ℝ => rot2 p.1 p.2) ⁻¹' omegaQSet ω ∩ S₀) := by
          rw [hcompl, add_zero]
  rw [hmeas_eq]
  unfold unifAngle
  have hphi_meas : MeasurableSet (omegaPhiSet b_band ω.2.1) := measurableSet_Ico
  rw [Measure.prod_prod, Measure.count_singleton', one_mul, smul_apply, smul_eq_mul,
    Measure.restrict_apply hphi_meas, Set.inter_eq_left.mpr hsub,
    omegaPhiSet, Real.volume_Ico]
  have hdiff : ((ω.2.1 : ℝ) + 1) * phiStep b_band - (ω.2.1 : ℝ) * phiStep b_band =
      phiStep b_band := by ring
  rw [hdiff, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [div_eq_inv_mul]
  exact measurableSet_singleton _

private lemma tsc_volume_omegaWSet {b b_band : ℝ} (hb : 0 < b) (ω : OmegaIdx b b_band) :
    volume (omegaWSet ω) = ENNReal.ofReal (wStep b b_band ^ 4) := by
  have hmp : MeasurePreserving (fun w : Mat 4 1 => fun j : Fin 4 => w 0 j)
      (volume : Measure (Mat 4 1)) (volume : Measure (Fin 4 → ℝ)) :=
    volume_preserving_funUnique (Fin 1) (Fin 4 → ℝ)
  have hpre : omegaWSet ω = (fun w : Mat 4 1 => fun j : Fin 4 => w 0 j) ⁻¹'
      Set.univ.pi (fun j : Fin 4 => omegaWCoordSet b b_band (ω.2.2 j)) := by
    ext w; simp [omegaWSet]
  have hms : MeasurableSet (Set.univ.pi (fun j : Fin 4 => omegaWCoordSet b b_band (ω.2.2 j))) :=
    MeasurableSet.univ_pi fun j => by
      unfold omegaWCoordSet; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  rw [hpre, hmp.measure_preimage hms.nullMeasurableSet, MeasureTheory.volume_pi_pi]
  have hcoord : ∀ j : Fin 4, volume (omegaWCoordSet b b_band (ω.2.2 j)) =
      ENNReal.ofReal (wStep b b_band) := fun j => by
    unfold omegaWCoordSet
    split_ifs with hlast
    · rw [Real.volume_Icc]
      congr 1
      have hnw : (0 : ℝ) < (nW b b_band : ℝ) := by exact_mod_cast nW_pos b b_band
      have hval : ((ω.2.2 j).val : ℝ) + 1 = (nW b b_band : ℝ) := by exact_mod_cast hlast
      have hmul : (nW b b_band : ℝ) * wStep b b_band = 4 * b := by
        unfold wStep; field_simp [hnw.ne']
      nlinarith
    · rw [Real.volume_Ico]
      congr 1; ring
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (wStep_pos hb b_band).le 4).symm

private lemma tsc_omega_vol_lo {b b_band : ℝ} (hb : 0 < b) (hbb : 0 < b_band) (hbb2 : b_band ≤ 2)
    (ω : OmegaIdx b b_band) :
    ENNReal.ofReal (((1 / (8 * Real.pi)) * (min (1 / 2) (2 * b)) ^ 4) * b_band ^ 5) ≤
      haarO 2 (omegaQSet ω) * volume (omegaWSet ω) := by
  rw [tsc_haarO_omegaQSet ω, tsc_volume_omegaWSet hb ω,
    ← ENNReal.ofReal_mul (div_nonneg (phiStep_pos b_band).le (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  have h1 := phiStep_ge hbb hbb2
  have h2 := wStep_ge hb hbb hbb2
  have hmin_nn : 0 ≤ min (1 / 2) (2 * b) := le_min (by norm_num) (by positivity)
  have h2pow : (min (1 / 2) (2 * b) * b_band) ^ 4 ≤ wStep b b_band ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg hmin_nn hbb.le) h2 4
  have h1div : b_band / (8 * Real.pi) ≤ phiStep b_band / (4 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  calc ((1 / (8 * Real.pi)) * (min (1 / 2) (2 * b)) ^ 4) * b_band ^ 5
      = (b_band / (8 * Real.pi)) * (min (1 / 2) (2 * b) * b_band) ^ 4 := by ring
    _ ≤ (phiStep b_band / (4 * Real.pi)) * wStep b b_band ^ 4 :=
        mul_le_mul h1div h2pow (by positivity) (div_nonneg (phiStep_pos b_band).le (by positivity))

private lemma tsc_kbRow1_eq_unitDir2 (Q : Matrix.orthogonalGroup (Fin 2) ℝ) :
    kbRow1 Q = unitDir2 (rot2Inv Q).2 := by
  have hQ := (rot2_rot2Inv Q).1
  have hrow := rot2_row1 (rot2Inv Q).1 (rot2Inv Q).2
  rw [hQ] at hrow
  ext i
  fin_cases i
  · exact hrow.1
  · exact hrow.2

private lemma tsc_kbRow1_dist {b b_band : ℝ} (_hb : 0 < b) (hbb : 0 < b_band)
    (ω : OmegaIdx b b_band) {Q : Matrix.orthogonalGroup (Fin 2) ℝ}
    (hQ : Q ∈ omegaQSet ω) :
    ‖kbRow1 Q - unitDir2 (omegaPhiCenter ω)‖ ≤ 2 * b_band := by
  rw [tsc_kbRow1_eq_unitDir2 Q]
  have hφ : |(rot2Inv Q).2 - omegaPhiCenter ω| ≤ b_band := by
    have hmem : (rot2Inv Q).2 ∈ omegaPhiSet b_band ω.2.1 := hQ.2
    unfold omegaPhiSet at hmem
    unfold omegaPhiCenter
    rw [abs_of_nonneg (sub_nonneg.mpr hmem.1)]
    have hle := phiStep_le hbb
    linarith [hmem.2]
  have hdir : ‖unitDir2 (rot2Inv Q).2 - unitDir2 (omegaPhiCenter ω)‖ ≤
      |(rot2Inv Q).2 - omegaPhiCenter ω| := by
    set φ := (rot2Inv Q).2
    set φ₀ := omegaPhiCenter ω
    have hsq : ‖unitDir2 φ - unitDir2 φ₀‖ ^ 2 ≤ (φ - φ₀) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, unitDir2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      have htrig : (Real.cos φ - Real.cos φ₀) ^ 2 + (Real.sin φ - Real.sin φ₀) ^ 2 =
          4 * (Real.sin ((φ - φ₀) / 2)) ^ 2 := by
        have h1 : Real.cos φ - Real.cos φ₀ = -2 * Real.sin ((φ + φ₀) / 2) * Real.sin ((φ - φ₀) / 2) :=
          Real.cos_sub_cos φ φ₀
        have h2 : Real.sin φ - Real.sin φ₀ = 2 * Real.sin ((φ - φ₀) / 2) * Real.cos ((φ + φ₀) / 2) :=
          Real.sin_sub_sin φ φ₀
        rw [h1, h2]
        nlinarith [Real.sin_sq_add_cos_sq ((φ + φ₀) / 2)]
      rw [htrig]
      have hsin : |Real.sin ((φ - φ₀) / 2)| ≤ |(φ - φ₀) / 2| := Real.abs_sin_le_abs
      have hsin2 : (Real.sin ((φ - φ₀) / 2)) ^ 2 ≤ ((φ - φ₀) / 2) ^ 2 := by
        rw [← sq_abs (Real.sin _), ← sq_abs ((φ - φ₀) / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      linarith
    have habs : ‖unitDir2 φ - unitDir2 φ₀‖ ^ 2 ≤ |φ - φ₀| ^ 2 := by rwa [sq_abs]
    exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp habs
  linarith

private lemma tsc_kbSlabProj_eq_slabDot (Q : Matrix.orthogonalGroup (Fin 2) ℝ)
    (w : Mat 4 1) (z : Z 4 2) :
    kbSlabProj Q w z = slabDot (rot2Inv Q).2 (wRow w) z := by
  unfold kbSlabProj slabDot kbWRow wRow
  have hQ := (rot2_rot2Inv Q).1
  conv_lhs => rw [← hQ, rot_rot2_one]

private lemma tsc_binSet_persist_kb (ρ : Measure (Z 4 2)) [IsFiniteMeasure ρ]
    {R b s K t b_band : ℝ} (hb : 0 < b) (hK : 0 < K) (hbb : 0 < b_band) (ht : 0 < t)
    (j : ℕ) (ω : OmegaIdx b b_band) {Q : Matrix.orthogonalGroup (Fin 2) ℝ} {w : Mat 4 1}
    (hQ : Q ∈ omegaQSet ω) (hw : w ∈ omegaWSet ω)
    {x : Z 4 2}
    (hx : x ∈ ⋃ c ∈ activeCubes R (t / b_band),
      binSet ρ s K (t / b_band) t c (omegaPhiCenter ω) (wRow (omegaWCenter ω)) j) :
    ENNReal.ofReal ((1 / 2) * binTau K j * (t / b_band) ^ s) <
      ρ {y : Z 4 2 | ‖y - x‖ ≤ 2 * (t / b_band) ∧ |kbSlabProj Q w (y - x)| ≤ 7 * t} := by
  rcases Set.mem_iUnion₂.mp hx with ⟨c, _, hxc⟩
  have hl : 0 < t / b_band := div_pos ht hbb
  have hper := binSet_lower_persist ρ hb hK hbb ht ω hQ hw c j hxc rfl
  have hrew : (1 / 2) * binTau K j * (t / b_band) ^ s = (binTau K j / 2) * (t / b_band) ^ s := by ring
  rw [hrew]
  refine hper.trans_le ?_
  rw [Measure.restrict_apply' (measurableSet_cubeSet (t / b_band) c)]
  refine measure_mono fun y ⟨hy_sl, hy_c⟩ => ?_
  refine ⟨?_, ?_⟩
  · have hbx := cubeSet_subset_closedBall hl c hxc.1
    have hby := cubeSet_subset_closedBall hl c hy_c
    have hdist : dist y x ≤ 2 * (t / b_band) := (dist_triangle y (cubeCenter (t / b_band) c) x).trans
      (by linarith [Metric.mem_closedBall.mp hby, Metric.mem_closedBall.mp hbx,
        dist_comm (cubeCenter (t / b_band) c) x])
    rwa [dist_eq_norm] at hdist
  · rwa [tsc_kbSlabProj_eq_slabDot Q w (y - x)]

/-! ### Section 2: Continuity, measurability, and countable additivity of `transverseField` -/

private lemma tsc_bandSymbol_abs_le_one (b_band t : ℝ)
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (ξ : E 2) :
    |bandSymbol b_band t Q ξ| ≤ 1 := by
  unfold bandSymbol psiDyadic cutoff chiBand bump1D
  have h1 : |Real.smoothTransition (2 - ‖t • ξ‖ ^ 2) -
      Real.smoothTransition (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (2 - ‖t • ξ‖ ^ 2),
      Real.smoothTransition.le_one (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)],
      by linarith [Real.smoothTransition.le_one (2 - ‖t • ξ‖ ^ 2),
        Real.smoothTransition.nonneg (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)]⟩
  have h2 : |Real.smoothTransition (2 - (t * rot (j := 1) Q ξ 0 / b_band) ^ 2) -
      Real.smoothTransition (2 - (2 * (t * rot (j := 1) Q ξ 0 / b_band)) ^ 2)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (2 - (t * rot (j := 1) Q ξ 0 / b_band) ^ 2),
      Real.smoothTransition.le_one (2 - (2 * (t * rot (j := 1) Q ξ 0 / b_band)) ^ 2)],
      by linarith [Real.smoothTransition.le_one (2 - (t * rot (j := 1) Q ξ 0 / b_band) ^ 2),
        Real.smoothTransition.nonneg (2 - (2 * (t * rot (j := 1) Q ξ 0 / b_band)) ^ 2)]⟩
  rw [abs_mul]
  nlinarith [abs_nonneg (Real.smoothTransition (2 - ‖t • ξ‖ ^ 2) -
    Real.smoothTransition (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)),
    abs_nonneg (Real.smoothTransition (2 - (t * rot (j := 1) Q ξ 0 / b_band) ^ 2) -
    Real.smoothTransition (2 - (2 * (t * rot (j := 1) Q ξ 0 / b_band)) ^ 2))]

private lemma tsc_bandSymbol_zero_outside {b_band t : ℝ} (ht : 0 < t)
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) {ξ : E 2}
    (hξ : ξ ∉ Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)) :
    bandSymbol b_band t Q ξ = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hξ
  push Not at hξ
  have hzero : psiDyadic (t • ξ) = 0 := by
    apply psiDyadic_eq_zero_of_sqrt_two_le_norm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (div_le_iff₀' ht).mp hξ.le
  simp [bandSymbol, hzero]

private lemma tsc_continuous_psiDyadic (t : ℝ) :
    Continuous (fun ξ : E 2 => psiDyadic (t • ξ)) := by
  unfold psiDyadic cutoff
  have h1_eq : (fun ξ : E 2 => 2 - ‖t • ξ‖ ^ 2) = fun ξ => 2 - (|t| * ‖ξ‖) ^ 2 := by
    funext ξ; rw [norm_smul, Real.norm_eq_abs]
  have h2_eq : (fun ξ : E 2 => 2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2) = fun ξ => 2 - (2 * |t| * ‖ξ‖) ^ 2 := by
    funext ξ; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  have h1 : Continuous (fun ξ : E 2 => Real.smoothTransition (2 - ‖t • ξ‖ ^ 2)) := by
    rw [show (fun ξ : E 2 => Real.smoothTransition (2 - ‖t • ξ‖ ^ 2)) =
      fun ξ => Real.smoothTransition (2 - (|t| * ‖ξ‖) ^ 2) from congrArg (Real.smoothTransition ∘ ·) h1_eq]
    exact Real.smoothTransition.continuous.comp
      (continuous_const.sub ((continuous_const.mul continuous_norm).pow 2))
  have h2 : Continuous (fun ξ : E 2 => Real.smoothTransition (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)) := by
    rw [show (fun ξ : E 2 => Real.smoothTransition (2 - ‖(2 : ℝ) • (t • ξ)‖ ^ 2)) =
      fun ξ => Real.smoothTransition (2 - (2 * |t| * ‖ξ‖) ^ 2) from congrArg (Real.smoothTransition ∘ ·) h2_eq]
    exact Real.smoothTransition.continuous.comp
      (continuous_const.sub ((continuous_const.mul continuous_norm).pow 2))
  exact h1.sub h2

private lemma tsc_continuous_chiBand : Continuous chiBand := by
  unfold chiBand bump1D
  have h1 : Continuous (fun u : ℝ => Real.smoothTransition (2 - u ^ 2)) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_id.pow 2))
  have h2 : Continuous (fun u : ℝ => Real.smoothTransition (2 - (2 * u) ^ 2)) :=
    Real.smoothTransition.continuous.comp
      (continuous_const.sub ((continuous_const.mul continuous_id).pow 2))
  exact h1.sub h2

private lemma tsc_continuous_bandSymbol_joint (b_band t : ℝ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 => bandSymbol b_band t p.1 p.2) := by
  unfold bandSymbol
  have hrot0 : Continuous (fun p : Matrix.orthogonalGroup (Fin 2) ℝ × E 2 =>
      (rot (j := 1) p.1 p.2) 0) :=
    ((continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
      continuous_rot_pair
  exact ((tsc_continuous_psiDyadic t).comp continuous_snd).mul
    (tsc_continuous_chiBand.comp ((continuous_const.mul hrot0).div_const b_band))

private lemma tsc_continuous_PA_joint :
    Continuous (fun q : Mat 4 2 × Z 4 2 => PA q.1 q.2) := by
  unfold PA
  have hmul : Continuous (fun q : Mat 4 2 × Z 4 2 => Matrix.toEuclideanLin q.1 q.2.1) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have hcoord : (fun q : Mat 4 2 × Z 4 2 => (Matrix.toEuclideanLin q.1 q.2.1) i) =
        fun q => ∑ l : Fin 4, q.1 i l * q.2.1 l := funext fun _ => rfl
    change Continuous (fun q : Mat 4 2 × Z 4 2 => (Matrix.toEuclideanLin q.1 q.2.1) i)
    rw [hcoord]
    simp_rw [Fin.sum_univ_four]
    have ht : ∀ l : Fin 4, Continuous (fun q : Mat 4 2 × Z 4 2 => q.1 i l * q.2.1 l) := fun l => by
      have ha : Continuous (fun q : Mat 4 2 × Z 4 2 => q.1 i l) :=
        (continuous_apply l).comp ((continuous_apply i).comp continuous_fst)
      have hb : Continuous (fun q : Mat 4 2 × Z 4 2 => q.2.1 l) :=
        ((continuous_apply l).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).comp
          (continuous_fst.comp continuous_snd)
      exact ha.mul hb
    exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)
  exact (continuous_snd.comp continuous_snd).sub hmul

private lemma tsc_continuous_charFun_PA (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] :
    Continuous (fun p : Mat 4 2 × E 2 => charFun (μ.map (PA p.1)) p.2) := by
  haveI : FirstCountableTopology (Mat 4 2) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 4 → ℝ))
  have heq : ∀ p : Mat 4 2 × E 2, charFun (μ.map (PA p.1)) p.2 =
      ∫ z : Z 4 2, Complex.exp ((inner ℝ p.2 (PA p.1 z) : ℝ) * Complex.I) ∂μ := fun p => by
    unfold charFun
    rw [integral_map (tsc_continuous_PA p.1).measurable.aemeasurable]
    · simp only [real_inner_comm]
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_id (X := E 2)).inner (continuous_const (X := E 2) (y := p.2)))).mul
          continuous_const)).aestronglyMeasurable
  simp_rw [heq]
  refine continuous_of_dominated (bound := fun _ : Z 4 2 => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro p
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_const (X := Z 4 2) (y := p.2)).inner (tsc_continuous_PA p.1))).mul
        continuous_const)).aestronglyMeasurable
  · intro p
    exact ae_of_all _ fun z => by rw [Complex.norm_exp_ofReal_mul_I]
  · refine ae_of_all _ fun z => ?_
    have hPA_z : Continuous (fun p : Mat 4 2 × E 2 => PA p.1 z) :=
      ts_cont_comp_prodMk tsc_continuous_PA_joint continuous_fst continuous_const
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_snd.inner hPA_z)).mul continuous_const)

private lemma tsc_continuous_backMat41 :
    Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
      backMat41 p.1.1 p.1.2 p.2) := by
  unfold backMat41 rotMat stack
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hinv_c : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
      ((p.1.1⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) :=
    continuous_subtypeVal.comp (continuous_inv.comp (continuous_fst.comp continuous_fst))
  have h0 : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 => p.2 j) :=
    ((continuous_apply j).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous).comp continuous_snd
  have h1 : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 => p.1.2 0 j) :=
    (continuous_apply j).comp ((continuous_apply (0 : Fin 1)).comp (continuous_snd.comp continuous_fst))
  have hcoord : (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
      (((p.1.1⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.of (fun (r : Fin 2) (c : Fin 4) =>
          Fin.cases (motive := fun _ => ℝ) (p.2 c) (fun l => p.1.2 l c) r)) i j) =
      fun p =>
        ((p.1.1⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i 0 * p.2 j +
        ((p.1.1⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i 1 * p.1.2 0 j := by
    funext p
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  change Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
      (((p.1.1⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.of (fun (r : Fin 2) (c : Fin 4) =>
          Fin.cases (motive := fun _ => ℝ) (p.2 c) (fun l => p.1.2 l c) r)) i j)
  rw [hcoord]
  exact (((continuous_apply (0 : Fin 2)).comp ((continuous_apply i).comp hinv_c)).mul h0).add
    (((continuous_apply (1 : Fin 2)).comp ((continuous_apply i).comp hinv_c)).mul h1)

private lemma tsc_norm_exp_neg_inner_I (y ξ : E 2) :
    ‖Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)‖ = 1 := by
  have heq : (-(inner ℝ y ξ : ℝ) : ℂ) = (((-(inner ℝ y ξ) : ℝ) : ℂ)) := by push_cast; rfl
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma tsc_continuous_transverseField_joint {b_band t : ℝ} (ht : 0 < t)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] :
    Continuous (fun p : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × E 2 =>
      transverseField b_band t μ p.1.1.1 (backMat41 p.1.1.1 p.1.1.2 p.1.2) p.2) := by
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  haveI : SecondCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    (⟨rfl⟩ : Topology.IsInducing
      (Subtype.val : Matrix.orthogonalGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).secondCountableTopology
  haveI : FirstCountableTopology (Mat 4 1) :=
    inferInstanceAs (FirstCountableTopology (Fin 1 → Fin 4 → ℝ))
  unfold transverseField
  refine continuous_const.mul ?_
  have hbm_cont : Continuous (fun p : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × E 2 =>
      backMat41 p.1.1.1 p.1.1.2 p.1.2) :=
    tsc_continuous_backMat41.comp continuous_fst
  set B_ξ : Set (E 2) := Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)
  have hbound_int : Integrable (fun ξ : E 2 => B_ξ.indicator (fun _ => (μ univ).toReal) ξ) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  refine continuous_of_dominated
    (bound := fun ξ : E 2 => B_ξ.indicator (fun _ => (μ univ).toReal) ξ) ?_ ?_ hbound_int ?_
  · intro p
    have h1 : Continuous (fun ξ : E 2 => bandSymbol b_band t p.1.1.1 ξ) :=
      ts_cont_comp_prodMk (tsc_continuous_bandSymbol_joint b_band t) continuous_const continuous_id
    have h2 : Continuous (fun ξ : E 2 => charFun (μ.map (PA (backMat41 p.1.1.1 p.1.1.2 p.1.2))) ξ) :=
      ts_cont_comp_prodMk (tsc_continuous_charFun_PA μ) continuous_const continuous_id
    have h3 : Continuous (fun ξ : E 2 => Complex.exp (-(inner ℝ p.2 ξ : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp
          ((continuous_const (X := E 2) (y := p.2)).inner (continuous_id (X := E 2)))).neg).mul
          continuous_const)
    exact (h1.mul (Complex.continuous_re.comp (h2.mul h3))).aestronglyMeasurable
  · intro p
    refine ae_of_all _ fun ξ => ?_
    by_cases hξ : ξ ∈ B_ξ
    · rw [Set.indicator_of_mem hξ, Real.norm_eq_abs, abs_mul]
      have hb1 := tsc_bandSymbol_abs_le_one b_band t p.1.1.1 ξ
      have hre : |(charFun (μ.map (PA (backMat41 p.1.1.1 p.1.1.2 p.1.2))) ξ *
          Complex.exp (-(inner ℝ p.2 ξ : ℝ) * Complex.I)).re| ≤ (μ univ).toReal := by
        calc |(charFun _ ξ * Complex.exp _).re|
            ≤ ‖charFun (μ.map (PA (backMat41 p.1.1.1 p.1.1.2 p.1.2))) ξ *
                Complex.exp (-(inner ℝ p.2 ξ : ℝ) * Complex.I)‖ := Complex.abs_re_le_norm _
          _ = ‖charFun (μ.map (PA (backMat41 p.1.1.1 p.1.1.2 p.1.2))) ξ‖ := by
              rw [norm_mul, tsc_norm_exp_neg_inner_I, mul_one]
          _ ≤ (μ.map (PA (backMat41 p.1.1.1 p.1.1.2 p.1.2))).real univ := by
              unfold charFun
              refine (norm_integral_le_integral_norm _).trans ?_
              simp [Complex.norm_exp_ofReal_mul_I]
          _ = (μ univ).toReal := by
              simp [Measure.real, Measure.map_apply (tsc_continuous_PA _).measurable MeasurableSet.univ]
      calc |bandSymbol b_band t p.1.1.1 ξ| * |(charFun _ ξ * Complex.exp _).re|
          ≤ 1 * (μ univ).toReal := mul_le_mul hb1 hre (abs_nonneg _) zero_le_one
        _ = (μ univ).toReal := one_mul _
    · rw [Set.indicator_of_notMem hξ, tsc_bandSymbol_zero_outside ht p.1.1.1 hξ, zero_mul, norm_zero]
  · refine ae_of_all _ fun ξ => ?_
    have h1 : Continuous (fun p : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × E 2 =>
        bandSymbol b_band t p.1.1.1 ξ) :=
      ts_cont_comp_prodMk (tsc_continuous_bandSymbol_joint b_band t)
        (continuous_fst.comp (continuous_fst.comp continuous_fst)) continuous_const
    have h2 : Continuous (fun p : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × E 2 =>
        charFun (μ.map (PA (backMat41 p.1.1.1 p.1.1.2 p.1.2))) ξ) :=
      ts_cont_comp_prodMk (tsc_continuous_charFun_PA μ) hbm_cont continuous_const
    have h3 : Continuous (fun p : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × E 2 =>
        Complex.exp (-(inner ℝ p.2 ξ : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp
          (continuous_snd.inner (continuous_const (y := ξ)))).neg).mul continuous_const)
    exact h1.mul (Complex.continuous_re.comp (h2.mul h3))

private lemma tsc_charFun_sum_measure
    {ρ : Measure (Z 4 2)} [IsFiniteMeasure ρ]
    {μ : ℕ → Measure (Z 4 2)} [∀ j, IsFiniteMeasure (μ j)]
    (hsum : ρ = Measure.sum μ) (A : Mat 4 2) (ξ : E 2) :
    charFun (ρ.map (PA A)) ξ = ∑' j : ℕ, charFun ((μ j).map (PA A)) ξ := by
  have hrewrite : ∀ (ν : Measure (Z 4 2)),
      charFun (ν.map (PA A)) ξ = ∫ z : Z 4 2, Complex.exp ((inner ℝ ξ (PA A z) : ℝ) * Complex.I) ∂ν := fun ν => by
    unfold charFun
    rw [integral_map (tsc_continuous_PA A).measurable.aemeasurable]
    · simp only [real_inner_comm]
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_id (X := E 2)).inner (continuous_const (X := E 2) (y := ξ)))).mul
          continuous_const)).aestronglyMeasurable
  rw [hrewrite ρ]
  simp_rw [hrewrite]
  have hf_cont : Continuous (fun z : Z 4 2 => Complex.exp ((inner ℝ ξ (PA A z) : ℝ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_const (X := Z 4 2) (y := ξ)).inner (tsc_continuous_PA A))).mul continuous_const)
  have hf_int : Integrable (fun z : Z 4 2 => Complex.exp ((inner ℝ ξ (PA A z) : ℝ) * Complex.I))
      (Measure.sum μ) := by
    rw [← hsum]
    exact (integrable_const (1 : ℝ)).mono' hf_cont.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [hsum, integral_sum_measure hf_int]

private lemma tsc_transverseField_sum_measure {b_band t : ℝ} (ht : 0 < t)
    {ρ : Measure (Z 4 2)} [IsFiniteMeasure ρ]
    {μ : ℕ → Measure (Z 4 2)} [∀ j, IsFiniteMeasure (μ j)]
    (hsum : ρ = Measure.sum μ)
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (A : Mat 4 2) (y : E 2) :
    ENNReal.ofReal |transverseField b_band t ρ Q A y| ≤
      ∑' j : ℕ, ENNReal.ofReal |transverseField b_band t (μ j) Q A y| := by
  have hρ_sum_univ : ∑' j : ℕ, (μ j) univ = ρ univ := by
    rw [hsum, Measure.sum_apply _ MeasurableSet.univ]
  have hsumm_univ : Summable (fun j : ℕ => ((μ j) univ).toReal) := by
    refine ENNReal.summable_toReal ?_
    rw [hρ_sum_univ]
    exact measure_ne_top ρ univ
  set B_ξ : Set (E 2) := Metric.closedBall (0 : E 2) (Real.sqrt 2 / t)
  set F : ℕ → E 2 → ℝ := fun j ξ =>
    bandSymbol b_band t Q ξ *
      (charFun ((μ j).map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re
  have hF_bound : ∀ j ξ, ‖F j ξ‖ ≤ B_ξ.indicator (fun _ => ((μ j) univ).toReal) ξ := fun j ξ => by
    dsimp only [F]
    by_cases hξ : ξ ∈ B_ξ
    · rw [Set.indicator_of_mem hξ, Real.norm_eq_abs, abs_mul]
      have hb1 := tsc_bandSymbol_abs_le_one b_band t Q ξ
      have hre : |(charFun ((μ j).map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re| ≤
          ((μ j) univ).toReal := by
        calc |(charFun _ ξ * Complex.exp _).re|
            ≤ ‖charFun ((μ j).map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)‖ :=
              Complex.abs_re_le_norm _
          _ = ‖charFun ((μ j).map (PA A)) ξ‖ := by rw [norm_mul, tsc_norm_exp_neg_inner_I, mul_one]
          _ ≤ ((μ j).map (PA A)).real univ := by
              unfold charFun; refine (norm_integral_le_integral_norm _).trans ?_
              simp [Complex.norm_exp_ofReal_mul_I]
          _ = ((μ j) univ).toReal := by
              simp [Measure.real, Measure.map_apply (tsc_continuous_PA A).measurable MeasurableSet.univ]
      calc |bandSymbol b_band t Q ξ| * |(charFun _ ξ * Complex.exp _).re|
          ≤ 1 * ((μ j) univ).toReal := mul_le_mul hb1 hre (abs_nonneg _) zero_le_one
        _ = ((μ j) univ).toReal := one_mul _
    · rw [Set.indicator_of_notMem hξ, tsc_bandSymbol_zero_outside ht Q hξ, zero_mul, norm_zero]
  have hF_meas : ∀ j, AEStronglyMeasurable (F j) volume := fun j => by
    dsimp only [F]
    have h1 : Continuous (fun ξ : E 2 => bandSymbol b_band t Q ξ) :=
      ts_cont_comp_prodMk (tsc_continuous_bandSymbol_joint b_band t) continuous_const continuous_id
    have h2 : Continuous (fun ξ : E 2 => charFun ((μ j).map (PA A)) ξ) :=
      ts_cont_comp_prodMk (tsc_continuous_charFun_PA (μ j)) continuous_const continuous_id
    have h3 : Continuous (fun ξ : E 2 => Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp
          ((continuous_const (X := E 2) (y := y)).inner (continuous_id (X := E 2)))).neg).mul
          continuous_const)
    exact (h1.mul (Complex.continuous_re.comp (h2.mul h3))).aestronglyMeasurable
  have hF_sum_fin : ∑' j : ℕ, ∫⁻ ξ : E 2, ‖F j ξ‖ₑ ∂volume ≠ ⊤ := by
    refine ne_of_lt ?_
    have hle : ∀ j : ℕ, ∫⁻ ξ : E 2, ‖F j ξ‖ₑ ∂volume ≤ volume B_ξ * (μ j) univ := fun j => by
      calc ∫⁻ ξ : E 2, ‖F j ξ‖ₑ ∂volume
          ≤ ∫⁻ ξ : E 2, ENNReal.ofReal (B_ξ.indicator (fun _ => ((μ j) univ).toReal) ξ) ∂volume := by
            refine lintegral_mono fun ξ => ?_
            rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hF_bound j ξ)
        _ = ∫⁻ ξ in B_ξ, (μ j) univ ∂volume := by
            rw [← lintegral_indicator measurableSet_closedBall]
            refine lintegral_congr fun ξ => ?_
            by_cases hξ : ξ ∈ B_ξ
            · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, ENNReal.ofReal_zero]
        _ = (μ j) univ * volume B_ξ := setLIntegral_const B_ξ _
        _ = volume B_ξ * (μ j) univ := mul_comm _ _
    calc ∑' j : ℕ, ∫⁻ ξ : E 2, ‖F j ξ‖ₑ ∂volume
        ≤ ∑' j : ℕ, volume B_ξ * (μ j) univ := tsum_le_tsum hle
      _ = volume B_ξ * ∑' j : ℕ, (μ j) univ := ENNReal.tsum_mul_left
      _ = volume B_ξ * ρ univ := by rw [hρ_sum_univ]
      _ < ⊤ := ENNReal.mul_lt_top measure_closedBall_lt_top (measure_lt_top ρ univ)
  have hF_pt : ∀ ξ : E 2,
      bandSymbol b_band t Q ξ *
        (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)).re =
      ∑' j : ℕ, F j ξ := fun ξ => by
    rw [tsc_charFun_sum_measure hsum A ξ]
    have hsumm_c : Summable (fun j : ℕ => charFun ((μ j).map (PA A)) ξ) := by
      refine Summable.of_norm_bounded hsumm_univ fun j => ?_
      unfold charFun
      refine (norm_integral_le_integral_norm _).trans ?_
      simp [Measure.real, Measure.map_apply (tsc_continuous_PA A).measurable MeasurableSet.univ,
        Complex.norm_exp_ofReal_mul_I]
    have hmul := hsumm_c.tsum_mul_right (Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I))
    rw [← hmul]
    have hsumm_m : Summable (fun j : ℕ =>
        charFun ((μ j).map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) :=
      hsumm_c.mul_right _
    rw [Complex.re_tsum hsumm_m, ← tsum_mul_left]
  have htf_eq : transverseField b_band t ρ Q A y = ∑' j : ℕ, transverseField b_band t (μ j) Q A y := by
    unfold transverseField
    simp_rw [hF_pt]
    rw [integral_tsum hF_meas hF_sum_fin, ← tsum_mul_left]
  have hsumm_tf : Summable (fun j : ℕ => |transverseField b_band t (μ j) Q A y|) := by
    refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_)
      (hsumm_univ.mul_left ((2 * Real.pi) ^ (-(2 : ℝ)) * (volume B_ξ).toReal))
    unfold transverseField
    have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(2 : ℝ)) := by positivity
    rw [abs_mul, abs_of_pos h2pi_pos, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h2pi_pos.le
    calc |∫ ξ, F j ξ ∂volume| ≤ ∫ ξ, ‖F j ξ‖ ∂volume := norm_integral_le_integral_norm (f := F j)
      _ ≤ ∫ ξ, B_ξ.indicator (fun _ => ((μ j) univ).toReal) ξ ∂volume :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
              measurableSet_closedBall)
            (ae_of_all _ fun ξ => hF_bound j ξ)
      _ = (volume B_ξ).toReal * ((μ j) univ).toReal := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real]
  rw [htf_eq]
  have hsumm_norm : Summable (fun j : ℕ => ‖transverseField b_band t (μ j) Q A y‖) := by
    simpa only [Real.norm_eq_abs] using hsumm_tf
  calc ENNReal.ofReal |∑' j : ℕ, transverseField b_band t (μ j) Q A y|
      ≤ ENNReal.ofReal (∑' j : ℕ, |transverseField b_band t (μ j) Q A y|) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_norm
    _ = ∑' j : ℕ, ENNReal.ofReal |transverseField b_band t (μ j) Q A y| :=
        ENNReal.ofReal_tsum_of_nonneg (fun j => abs_nonneg _) hsumm_tf

/-! ### Section 3: Rational reduction of slice supremum and `L²` Minkowski over `j : ℕ` -/

private abbrev SliceRat := ℚ × {q : ℚ // |(q : ℝ)| ≤ 1}

private def slicePoint (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (t : ℝ) (k : ℤ)
    (q : SliceRat) : E 2 :=
  rot (j := 1) Q⁻¹ (WithLp.toLp 2 ![(q.1 : ℝ), (k : ℝ) * t + (q.2.1 : ℝ) * t])

private lemma tsc_continuous_slice_param (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (t : ℝ) (k : ℤ) :
    Continuous (fun u : ℝ × ℝ =>
      rot (j := 1) Q⁻¹ (WithLp.toLp 2 ![u.1, (k : ℝ) * t + u.2 * t])) := by
  have hvec : Continuous (fun u : ℝ × ℝ =>
      (WithLp.toLp 2 ![u.1, (k : ℝ) * t + u.2 * t] : E 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_const.add (continuous_snd.mul continuous_const)
  exact ts_cont_comp_prodMk continuous_rot_pair continuous_const hvec

private lemma tsc_iSup_slice_eq_rat {t : ℝ} (ht : 0 < t)
    (Q : Matrix.orthogonalGroup (Fin 2) ℝ) (k : ℤ)
    {f : E 2 → ℝ} (hf : Continuous f) :
    (⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t}, ENNReal.ofReal |f y|) =
      ⨆ q : SliceRat, ENNReal.ofReal |f (slicePoint Q t k q)| := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun y hy => ?_
    set u₀ : ℝ := (rot (j := 1) Q y) 0
    set u₁ : ℝ := ((rot (j := 1) Q y) 1 - (k : ℝ) * t) / t
    have hu₁ : |u₁| ≤ 1 := by
      dsimp only [u₁]
      rw [abs_div, abs_of_pos ht, div_le_one ht]
      exact hy
    have hcont : Continuous (fun u : ℝ × ℝ =>
        ENNReal.ofReal |f (rot (j := 1) Q⁻¹ (WithLp.toLp 2 ![u.1, (k : ℝ) * t + u.2 * t]))|) :=
      ENNReal.continuous_ofReal.comp
        (continuous_abs.comp (hf.comp (tsc_continuous_slice_param Q t k)))
    have hval : rot (j := 1) Q⁻¹ (WithLp.toLp 2 ![u₀, (k : ℝ) * t + u₁ * t]) = y := by
      have hvec : WithLp.toLp 2 ![u₀, (k : ℝ) * t + u₁ * t] = rot (j := 1) Q y := by
        ext i; fin_cases i
        · rfl
        · dsimp only [u₁]; simp [div_mul_cancel₀ _ ht.ne']
      rw [hvec, rot_inv_mul_cancel]
    have hseq : ∀ n : ℕ, ∃ q : SliceRat,
        |(q.1 : ℝ) - u₀| < 1 / ((n : ℝ) + 1) ∧ |(q.2.1 : ℝ) - u₁| < 1 / ((n : ℝ) + 1) := fun n => by
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn (show u₀ - 1 / ((n : ℝ) + 1) < u₀ + 1 / ((n : ℝ) + 1) by linarith)
      have hlo_lt_hi : max (-1) (u₁ - 1 / ((n : ℝ) + 1)) < min 1 (u₁ + 1 / ((n : ℝ) + 1)) := by
        have h1 : -1 ≤ u₁ ∧ u₁ ≤ 1 := abs_le.mp hu₁
        exact lt_min (max_lt (by norm_num) (by linarith)) (max_lt (by linarith) (by linarith))
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn hlo_lt_hi
      have hq₁_abs : |(q₁ : ℝ)| ≤ 1 := abs_le.mpr
        ⟨(le_max_left _ _).trans hq₁_lo.le, hq₁_hi.le.trans (min_le_left _ _)⟩
      refine ⟨(q₀, ⟨q₁, hq₁_abs⟩), abs_lt.mpr ⟨by linarith, by linarith⟩,
        abs_lt.mpr ⟨by linarith [le_max_right (-1) (u₁ - 1 / ((n : ℝ) + 1))],
          by linarith [min_le_right (1 : ℝ) (u₁ + 1 / ((n : ℝ) + 1))]⟩⟩
    choose qseq hq0 hq1 using hseq
    have htend : Tendsto (fun n : ℕ => (((qseq n).1 : ℝ), ((qseq n).2.1 : ℝ))) atTop (nhds (u₀, u₁)) := by
      rw [nhds_prod_eq]
      refine Filter.Tendsto.prodMk ?_ ?_
      · rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 : 1 / ((n : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have hN' : 1 / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
          have := (div_lt_iff₀ hδ).mp hN'; linarith
        exact (hq0 n).trans h1
      · rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 : 1 / ((n : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have hN' : 1 / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
          have := (div_lt_iff₀ hδ).mp hN'; linarith
        exact (hq1 n).trans h1
    have htend_f := (hcont.tendsto (u₀, u₁)).comp htend
    rw [hval] at htend_f
    exact le_of_tendsto htend_f (Eventually.of_forall fun n => le_iSup (fun q : SliceRat =>
      ENNReal.ofReal |f (slicePoint Q t k q)|) (qseq n))
  · refine iSup_le fun q => ?_
    refine le_iSup₂_of_le (slicePoint Q t k q) ?_ le_rfl
    change |(rot (j := 1) Q (slicePoint Q t k q)) 1 - (k : ℝ) * t| ≤ t
    unfold slicePoint
    rw [rot_mul_cancel]
    have hval : (WithLp.toLp 2 ![(q.1 : ℝ), (k : ℝ) * t + (q.2.1 : ℝ) * t] : E 2) 1 =
        (k : ℝ) * t + (q.2.1 : ℝ) * t := rfl
    rw [hval, add_sub_cancel_left, abs_mul, abs_of_pos ht]
    calc |(q.2.1 : ℝ)| * t ≤ 1 * t := mul_le_mul_of_nonneg_right q.2.2 ht.le
      _ = t := one_mul t

private lemma tsc_iSup_sq_eq {α : Sort*} (f : α → ℝ) :
    (⨆ a : α, ENNReal.ofReal (f a ^ 2)) = (⨆ a : α, ENNReal.ofReal |f a|) ^ (2 : ℕ) := by
  have hsq : ∀ a : α, ENNReal.ofReal (f a ^ 2) = (ENNReal.ofReal |f a|) ^ (2 : ℕ) := fun a => by
    rw [← sq_abs (f a), sq, ENNReal.ofReal_mul (abs_nonneg _), ← sq]
  simp_rw [hsq]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a => pow_le_pow_left' (le_iSup (fun x => ENNReal.ofReal |f x|) a) 2
  · rw [sq, ENNReal.iSup_mul]
    refine iSup_le fun a => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun b => ?_
    rcases le_total (ENNReal.ofReal |f a|) (ENNReal.ofReal |f b|) with hle | hle
    · calc ENNReal.ofReal |f a| * ENNReal.ofReal |f b|
          ≤ ENNReal.ofReal |f b| * ENNReal.ofReal |f b| := by gcongr
        _ = (ENNReal.ofReal |f b|) ^ 2 := (sq _).symm
        _ ≤ ⨆ x, (ENNReal.ofReal |f x|) ^ 2 := le_iSup (fun x => (ENNReal.ofReal |f x|) ^ 2) b
    · calc ENNReal.ofReal |f a| * ENNReal.ofReal |f b|
          ≤ ENNReal.ofReal |f a| * ENNReal.ofReal |f a| := by gcongr
        _ = (ENNReal.ofReal |f a|) ^ 2 := (sq _).symm
        _ ≤ ⨆ x, (ENNReal.ofReal |f x|) ^ 2 := le_iSup (fun x => (ENNReal.ofReal |f x|) ^ 2) a

private lemma tsc_measurable_slice_sup {b_band t : ℝ} (ht : 0 < t)
    (μ : Measure (Z 4 2)) [IsFiniteMeasure μ] (k : ℤ) :
    Measurable (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
      ⨆ y ∈ {y : E 2 | |(rot (j := 1) p.1.1 y) 1 - (k : ℝ) * t| ≤ t},
        ENNReal.ofReal |transverseField b_band t μ p.1.1 (backMat41 p.1.1 p.1.2 p.2) y|) := by
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  haveI : SecondCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) :=
    (⟨rfl⟩ : Topology.IsInducing
      (Subtype.val : Matrix.orthogonalGroup (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).secondCountableTopology
  haveI : SecondCountableTopology (Mat 4 1) :=
    inferInstanceAs (SecondCountableTopology (Fin 1 → Fin 4 → ℝ))
  have htf_joint := tsc_continuous_transverseField_joint (b_band := b_band) ht μ
  have heq : (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
      ⨆ y ∈ {y : E 2 | |(rot (j := 1) p.1.1 y) 1 - (k : ℝ) * t| ≤ t},
        ENNReal.ofReal |transverseField b_band t μ p.1.1 (backMat41 p.1.1 p.1.2 p.2) y|) =
      fun p => ⨆ q : SliceRat, ENNReal.ofReal
        |transverseField b_band t μ p.1.1 (backMat41 p.1.1 p.1.2 p.2) (slicePoint p.1.1 t k q)| := by
    funext p
    have hf : Continuous (fun y : E 2 =>
        transverseField b_band t μ p.1.1 (backMat41 p.1.1 p.1.2 p.2) y) :=
      ts_cont_comp_prodMk htf_joint continuous_const continuous_id
    exact tsc_iSup_slice_eq_rat ht p.1.1 k hf
  rw [heq]
  refine Measurable.iSup fun q => ?_
  have hsp : Continuous (fun p : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
      slicePoint p.1.1 t k q) := by
    unfold slicePoint
    exact ts_cont_comp_prodMk continuous_rot_pair
      (continuous_inv.comp (continuous_fst.comp continuous_fst)) continuous_const
  exact (ENNReal.continuous_ofReal.comp
    (continuous_abs.comp (ts_cont_comp_prodMk htf_joint continuous_id hsp))).measurable

private lemma tsc_ennreal_cs {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f x * g x ∂ν ≤ (∫⁻ x, f x ^ 2 ∂ν) ^ ((1 : ℝ) / 2) * (∫⁻ x, g x ^ 2 ∂ν) ^ ((1 : ℝ) / 2) := by
  set A := ∫⁻ x, f x ^ 2 ∂ν
  set B := ∫⁻ x, g x ^ 2 ∂ν
  by_cases hA0 : A = 0
  · have hfae : ∀ᵐ x ∂ν, f x ^ 2 = 0 := (lintegral_eq_zero_iff (hf.pow_const 2)).mp hA0
    have h0 : ∫⁻ x, f x * g x ∂ν = 0 := by
      refine (lintegral_eq_zero_iff (hf.mul hg)).mpr ?_
      filter_upwards [hfae] with x hx
      have hfx : f x = 0 := by by_contra h; exact (pow_ne_zero 2 h) hx
      simp [hfx]
    simp [h0]
  by_cases hB0 : B = 0
  · have hgae : ∀ᵐ x ∂ν, g x ^ 2 = 0 := (lintegral_eq_zero_iff (hg.pow_const 2)).mp hB0
    have h0 : ∫⁻ x, f x * g x ∂ν = 0 := by
      refine (lintegral_eq_zero_iff (hf.mul hg)).mpr ?_
      filter_upwards [hgae] with x hx
      have hgx : g x = 0 := by by_contra h; exact (pow_ne_zero 2 h) hx
      simp [hgx]
    simp [h0]
  by_cases hAt : A = ⊤
  · have hB_ne : B ^ ((1 : ℝ) / 2) ≠ 0 := by
      intro h; rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hB0 h1
      · norm_num at h2
    rw [hAt, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul hB_ne]
    exact le_top
  by_cases hBt : B = ⊤
  · have hA_ne : A ^ ((1 : ℝ) / 2) ≠ 0 := by
      intro h; rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hA0 h1
      · norm_num at h2
    rw [hBt, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hA_ne]
    exact le_top
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hA0 hAt
  have hBr : 0 < B.toReal := ENNReal.toReal_pos hB0 hBt
  let s : ℝ := Real.sqrt (B.toReal / A.toReal)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hBr hAr)
  have hpt : ∀ x, (2 : ℝ≥0∞) * (f x * g x) ≤
      ENNReal.ofReal s * f x ^ 2 + ENNReal.ofReal s⁻¹ * g x ^ 2 := fun x => by
    by_cases hfx : f x = ⊤
    · rw [hfx]; simp [(ENNReal.ofReal_pos.mpr hs).ne']
    by_cases hgx : g x = ⊤
    · rw [hgx]; simp [(ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne']
    rw [← ENNReal.ofReal_toReal hfx, ← ENNReal.ofReal_toReal hgx,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : 0 ≤ (Real.sqrt s * (f x).toReal - (Real.sqrt s)⁻¹ * (g x).toReal) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt s * (f x).toReal - (Real.sqrt s)⁻¹ * (g x).toReal) ^ 2 =
        Real.sqrt s ^ 2 * (f x).toReal ^ 2 -
          2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * ((f x).toReal * (g x).toReal) +
          (Real.sqrt s)⁻¹ ^ 2 * (g x).toReal ^ 2 := by ring
    rw [hexp, Real.sq_sqrt hs.le, inv_pow, Real.sq_sqrt hs.le,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne', mul_one] at hsq
    linarith
  have h2 : (2 : ℝ≥0∞) * ∫⁻ x, f x * g x ∂ν ≤
      ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B := by
    calc (2 : ℝ≥0∞) * ∫⁻ x, f x * g x ∂ν
        = ∫⁻ x, (2 : ℝ≥0∞) * (f x * g x) ∂ν := (lintegral_const_mul _ (hf.mul hg)).symm
      _ ≤ ∫⁻ x, (ENNReal.ofReal s * f x ^ 2 + ENNReal.ofReal s⁻¹ * g x ^ 2) ∂ν := lintegral_mono hpt
      _ = ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B := by
          rw [lintegral_add_left (f := fun x => ENNReal.ofReal s * f x ^ 2)
              (measurable_const.mul (hf.pow_const 2)),
            lintegral_const_mul _ (hf.pow_const 2), lintegral_const_mul _ (hg.pow_const 2)]
  have hsum_eq : ENNReal.ofReal s * A + ENNReal.ofReal s⁻¹ * B =
      (2 : ℝ≥0∞) * (A ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2)) := by
    have hApow : A ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt A.toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hAt]
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hAr.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hBpow : B ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt B.toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hBt]
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hBr.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hA_eq : A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hAt).symm
    have hB_eq : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hBt).symm
    rw [hApow, hBpow]
    conv_lhs => rw [hA_eq, hB_eq]
    rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    have h1 : s * A.toReal = Real.sqrt A.toReal * Real.sqrt B.toReal := by
      dsimp only [s]
      rw [Real.sqrt_div hBr.le]
      have hsqA : A.toReal = Real.sqrt A.toReal * Real.sqrt A.toReal := (Real.mul_self_sqrt hAr.le).symm
      calc Real.sqrt B.toReal / Real.sqrt A.toReal * A.toReal
          = Real.sqrt B.toReal / Real.sqrt A.toReal * (Real.sqrt A.toReal * Real.sqrt A.toReal) := by rw [← hsqA]
        _ = Real.sqrt A.toReal * Real.sqrt B.toReal := by field_simp [(Real.sqrt_pos.mpr hAr).ne']
    have h2' : s⁻¹ * B.toReal = Real.sqrt A.toReal * Real.sqrt B.toReal := by
      dsimp only [s]
      rw [Real.sqrt_div hBr.le, inv_div]
      have hsqB : B.toReal = Real.sqrt B.toReal * Real.sqrt B.toReal := (Real.mul_self_sqrt hBr.le).symm
      calc Real.sqrt A.toReal / Real.sqrt B.toReal * B.toReal
          = Real.sqrt A.toReal / Real.sqrt B.toReal * (Real.sqrt B.toReal * Real.sqrt B.toReal) := by rw [← hsqB]
        _ = Real.sqrt A.toReal * Real.sqrt B.toReal := by field_simp [(Real.sqrt_pos.mpr hBr).ne']
    linarith
  rw [hsum_eq] at h2
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2

private lemma tsc_minkowski_tsum {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (g : ℕ → X → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    ∫⁻ x, (∑' j : ℕ, g j x) ^ (2 : ℕ) ∂ν ≤
      (∑' j : ℕ, (∫⁻ x, g j x ^ (2 : ℕ) ∂ν) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
  have hsq_exp : ∀ x, (∑' j : ℕ, g j x) ^ (2 : ℕ) =
      ∑' j : ℕ, ∑' j' : ℕ, g j x * g j' x := fun x => by
    rw [sq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun j => ?_
    rw [ENNReal.tsum_mul_left]
  simp_rw [hsq_exp]
  rw [lintegral_tsum (f := fun j x => ∑' j' : ℕ, g j x * g j' x)
    (fun j => (tsc_measurable_ennreal_tsum (f := fun j' x => g j x * g j' x)
      fun j' => (hg j).mul (hg j')).aemeasurable)]
  have hinner : ∀ j : ℕ, ∫⁻ x, ∑' j' : ℕ, g j x * g j' x ∂ν =
      ∑' j' : ℕ, ∫⁻ x, g j x * g j' x ∂ν := fun j =>
    lintegral_tsum fun j' => ((hg j).mul (hg j')).aemeasurable
  simp_rw [hinner]
  calc ∑' j : ℕ, ∑' j' : ℕ, ∫⁻ x, g j x * g j' x ∂ν
      ≤ ∑' j : ℕ, ∑' j' : ℕ,
          (∫⁻ x, g j x ^ 2 ∂ν) ^ ((1 : ℝ) / 2) * (∫⁻ x, g j' x ^ 2 ∂ν) ^ ((1 : ℝ) / 2) :=
        tsum_le_tsum fun j => tsum_le_tsum fun j' => tsc_ennreal_cs ν (hg j) (hg j')
    _ = (∑' j : ℕ, (∫⁻ x, g j x ^ 2 ∂ν) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
        rw [sq, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun j => ?_
        rw [ENNReal.tsum_mul_left]

/-! ### Section 4: Main Theorem — `kakang_transverse_source` -/

/-- Main Theorem: establishes `HasTransverseSource` for `TwoAngleSwitch`. -/
theorem kakang_transverse_source {R b K s C_list C_dom : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hK : 0 < K)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    (hClist : 0 < C_list) (hCdom : 0 < C_dom) :
    HasTransverseSource R b K s C_list C_dom := by
  have hinv : HasInverseMoment0994 1 K s :=
    kakang_inverse_moment le_rfl hK hs_lo hs_hi
  have hSlab : KBHasRescaledSlab398 (8 * b + 1) K s :=
    kakang_slab_bound_rescaled_of_inv (by positivity) hK hs_lo hs_hi hinv
  have hUnion : KBHasRescaledUnion277 b K s :=
    kakang_angle_union_rescaled_of_inv hb hK hs_lo hs_hi hinv
  obtain ⟨C_bin, hCbin_pos, hBin⟩ := transverseField_bin_bound (R := R) (b := b) (K := K) (s := s) hb hK
  obtain ⟨C_ts, hCts_pos, hTS⟩ := total_source_list_bound (R := R) (b := b) (K := K) (s := s)
    hR hb hK hs_lo hs_hi
  set c_box : ℝ := (1 / (8 * Real.pi)) * (min (1 / 2) (2 * b)) ^ 4
  have hcbox_pos : 0 < c_box := by
    have hmin : 0 < min (1 / 2) (2 * b) := lt_min (by norm_num) (by positivity)
    positivity
  obtain ⟨C_kb, hCkb_pos, hKB⟩ := keeping_bin_alt_bound
    (R := R) (b := b) (K := K) (s := s) (C_list := C_list) (C_dom := C_dom)
    (c_lo := 1 / 2) (C_rad := 2) (C_sl := 7) (C_diam := 2) (c_box := c_box)
    hR hb hK hs_lo hs_hi hClist hCdom (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hcbox_pos hSlab hUnion
  obtain ⟨C_tot, hCtot_pos, hOpt⟩ := optimize_tau_combine
    (C_bin := C_bin) (C₁ := C_dom * C_ts) (C₂ := C_kb)
    hCbin_pos (mul_pos hCdom hCts_pos) hCkb_pos
  refine ⟨C_tot, hCtot_pos, ?_⟩
  intro ρ _ hsupp hfr hmK t σ_exp L_list H b_band
    ht ht2 hσ hLlist hLlist1 hH hH1 hbb hbb2
    S p Qual Listed hS hSsub hp hp1 hvolS hQual_meas hQual_bd
    hListed_meas hListed_fin hListed_bd hDom Q_star
  have hl : 0 < t / b_band := div_pos ht hbb
  set boxB : Set (E 4) := {B : E 4 | ∀ i, |B i| ≤ 2 * b}
  let E_set : ℕ → OmegaIdx b b_band → Set (Z 4 2) := fun j ω =>
    ⋃ c ∈ activeCubes R (t / b_band),
      binSet ρ s K (t / b_band) t c (omegaPhiCenter ω) (wRow (omegaWCenter ω)) j
  let μ_bin : ℕ → OmegaIdx b b_band → Measure (Z 4 2) := fun j ω =>
    binMeasure ρ R s K (t / b_band) t (omegaPhiCenter ω) (wRow (omegaWCenter ω)) j
  have hμ_fin : ∀ j ω, IsFiniteMeasure (μ_bin j ω) := fun j ω =>
    isFiniteMeasure_binMeasure ρ R s K (t / b_band) t _ _ j
  let f_tot : Matrix.orthogonalGroup (Fin 2) ℝ → Mat 4 1 → E 4 → ℤ → ℝ≥0∞ := fun Q w B k =>
    if k ∈ Listed Q w then
      ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
        ENNReal.ofReal |transverseField b_band t ρ Q (backMat41 Q w B) y|
    else 0
  let f_bin : ℕ → OmegaIdx b b_band →
      Matrix.orthogonalGroup (Fin 2) ℝ → Mat 4 1 → E 4 → ℤ → ℝ≥0∞ := fun j ω Q w B k =>
    if k ∈ Listed Q w then
      ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
        ENNReal.ofReal |transverseField b_band t (μ_bin j ω) Q (backMat41 Q w B) y|
    else 0
  have hf_bin_meas : ∀ j ω k,
      Measurable (fun u : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
        f_bin j ω u.1.1 u.1.2 u.2 k) := fun j ω k => by
    have := hμ_fin j ω
    have hLset : MeasurableSet {u : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 |
        k ∈ Listed u.1.1 u.1.2} :=
      measurable_fst (hListed_meas k)
    exact Measurable.ite hLset (tsc_measurable_slice_sup (b_band := b_band) ht (μ_bin j ω) k) measurable_const
  let I_fn : ℕ → ℝ≥0∞ := fun j =>
    ∑ ω : OmegaIdx b b_band,
      ∫⁻ Q in omegaQSet ω, ∫⁻ w in omegaWSet ω, ∫⁻ B in boxB,
        ∑' k : ℤ, (f_bin j ω Q w B k) ^ (2 : ℕ) ∂volume ∂volume ∂haarO 2
  let S_fn : ℕ → ℝ≥0∞ := fun j =>
    ∑ ω : OmegaIdx b b_band,
      ∫⁻ Q in omegaQSet ω, ∫⁻ w in omegaWSet ω,
        ((Listed Q w).ncard : ℝ≥0∞) * projSup t (μ_bin j ω) Q w ∂volume ∂haarO 2
  -- Step 1: Partition LHS over `ω : OmegaIdx b b_band` and apply `L²` Minkowski over `j : ℕ`
  have hLHS_le :
      ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), ∫⁻ B in boxB,
        ∑' k : ℤ, (if k ∈ Listed Q w then
          ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
            ENNReal.ofReal (transverseField b_band t ρ Q (tasBackMat41 Q w B) y ^ 2)
        else 0) ∂volume ∂volume ∂haarO 2 ≤
      (∑' j : ℕ, (I_fn j) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
    have hsq_term : ∀ Q w B k,
        (if k ∈ Listed Q w then
          ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
            ENNReal.ofReal (transverseField b_band t ρ Q (tasBackMat41 Q w B) y ^ 2)
        else 0) = (f_tot Q w B k) ^ (2 : ℕ) := fun Q w B k => by
      dsimp only [f_tot]
      split_ifs
      · change (⨆ y ∈ _, ENNReal.ofReal (transverseField b_band t ρ Q (backMat41 Q w B) y ^ 2)) = _
        have h1 : (⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
            ENNReal.ofReal (transverseField b_band t ρ Q (backMat41 Q w B) y ^ 2)) =
            ⨆ y : {y : E 2 // |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
              ENNReal.ofReal (transverseField b_band t ρ Q (backMat41 Q w B) y.1 ^ 2) :=
          iSup_subtype' (p := fun y : E 2 => |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t)
            (f := fun y _ => ENNReal.ofReal (transverseField b_band t ρ Q (backMat41 Q w B) y ^ 2))
        have h2 : (⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
            ENNReal.ofReal |transverseField b_band t ρ Q (backMat41 Q w B) y|) =
            ⨆ y : {y : E 2 // |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
              ENNReal.ofReal |transverseField b_band t ρ Q (backMat41 Q w B) y.1| :=
          iSup_subtype' (p := fun y : E 2 => |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t)
            (f := fun y _ => ENNReal.ofReal |transverseField b_band t ρ Q (backMat41 Q w B) y|)
        rw [h1, h2, tsc_iSup_sq_eq]
      · simp
    simp_rw [hsq_term]
    have hf_tot_meas : ∀ k, Measurable (fun u : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
        f_tot u.1.1 u.1.2 u.2 k) := fun k =>
      Measurable.ite (measurable_fst (hListed_meas k))
        (tsc_measurable_slice_sup (b_band := b_band) ht ρ k) measurable_const
    have hinner_meas : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 =>
        ∫⁻ B in boxB, ∑' k : ℤ, (f_tot u.1 u.2 B k) ^ (2 : ℕ) ∂volume) :=
      (tsc_measurable_ennreal_tsum fun k => (hf_tot_meas k).pow_const 2).lintegral_prod_right'
    rw [lintegral_sum_omega hb _ hinner_meas]
    let ν_ω : OmegaIdx b b_band →
        Measure (((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × ℤ) := fun ω =>
      ((((haarO 2).restrict (omegaQSet ω)).prod (volume.restrict (omegaWSet ω))).prod
        (volume.restrict boxB)).prod (Measure.count : Measure ℤ)
    have htonelli : ∀ (F : OmegaIdx b b_band →
        Matrix.orthogonalGroup (Fin 2) ℝ → Mat 4 1 → E 4 → ℤ → ℝ≥0∞),
        (∀ ω k, Measurable (fun u : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
          F ω u.1.1 u.1.2 u.2 k)) →
        ∑ ω : OmegaIdx b b_band,
          ∫⁻ Q in omegaQSet ω, ∫⁻ w in omegaWSet ω, ∫⁻ B in boxB,
            ∑' k : ℤ, F ω Q w B k ∂volume ∂volume ∂haarO 2 =
        ∫⁻ z : OmegaIdx b b_band × (((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × ℤ),
          F z.1 z.2.1.1.1 z.2.1.1.2 z.2.1.2 z.2.2
          ∂(Measure.sum fun ω => (ν_ω ω).map (fun x => (ω, x))) := fun F hFm => by
      have hFm_prod : ∀ ω, Measurable (fun x : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × ℤ =>
          F ω x.1.1.1 x.1.1.2 x.1.2 x.2) := fun ω =>
        measurable_from_prod_countable_left fun k => hFm ω k
      have hFm_all : Measurable (fun z : OmegaIdx b b_band ×
          (((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × ℤ) =>
          F z.1 z.2.1.1.1 z.2.1.1.2 z.2.1.2 z.2.2) :=
        measurable_from_prod_countable_right fun ω => hFm_prod ω
      rw [lintegral_sum_measure, tsum_fintype]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hmap_m : Measurable (fun x : ((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × ℤ => (ω, x)) :=
        measurable_const.prodMk measurable_id
      rw [lintegral_map hFm_all hmap_m]
      dsimp only [ν_ω]
      rw [lintegral_prod _ (hFm_prod ω).aemeasurable]
      simp_rw [lintegral_count]
      have hsum_m : Measurable (fun u : (Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4 =>
          ∑' k : ℤ, F ω u.1.1 u.1.2 u.2 k) :=
        tsc_measurable_ennreal_tsum fun k => hFm ω k
      rw [lintegral_prod _ hsum_m.aemeasurable]
      have hB_m : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 =>
          ∫⁻ B in boxB, ∑' k : ℤ, F ω u.1 u.2 B k ∂volume) :=
        hsum_m.lintegral_prod_right'
      rw [lintegral_prod _ hB_m.aemeasurable]
    let ν_all := Measure.sum fun ω : OmegaIdx b b_band => (ν_ω ω).map (fun x => (ω, x))
    let G_tot : OmegaIdx b b_band × (((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × ℤ) → ℝ≥0∞ :=
      fun z => f_tot z.2.1.1.1 z.2.1.1.2 z.2.1.2 z.2.2
    let G_bin : ℕ → OmegaIdx b b_band × (((Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1) × E 4) × ℤ) → ℝ≥0∞ :=
      fun j z => f_bin j z.1 z.2.1.1.1 z.2.1.1.2 z.2.1.2 z.2.2
    have hG_bin_meas : ∀ j, Measurable (G_bin j) := fun j =>
      measurable_from_prod_countable_right fun ω =>
        measurable_from_prod_countable_left fun k => hf_bin_meas j ω k
    have hpt_le : ∀ z, G_tot z ≤ ∑' j : ℕ, G_bin j z := fun ⟨ω, ⟨⟨⟨Q, w⟩, B⟩, k⟩⟩ => by
      dsimp only [G_tot, G_bin, f_tot, f_bin]
      split_ifs
      · refine iSup₂_le fun y hy => ?_
        have hdecomp : ρ = Measure.sum (fun j => μ_bin j ω) :=
          measure_eq_sum_binMeasure ρ (by linarith) hK hl ht hsupp hfr
            (omegaPhiCenter ω) (wRow (omegaWCenter ω))
        have := hμ_fin
        have hsum_y := tsc_transverseField_sum_measure (b_band := b_band) ht hdecomp Q (backMat41 Q w B) y
        exact hsum_y.trans (tsum_le_tsum fun j => le_iSup₂_of_le y hy le_rfl)
      · simp
    have hLHS_eq := htonelli (fun _ Q w B k => (f_tot Q w B k) ^ (2 : ℕ))
      (fun _ k => (hf_tot_meas k).pow_const 2)
    have hI_eq : ∀ j, I_fn j = ∫⁻ z, (G_bin j z) ^ (2 : ℕ) ∂ν_all := fun j =>
      htonelli (fun ω Q w B k => (f_bin j ω Q w B k) ^ (2 : ℕ))
        (fun ω k => (hf_bin_meas j ω k).pow_const 2)
    rw [hLHS_eq]
    calc ∫⁻ z, (G_tot z) ^ (2 : ℕ) ∂ν_all
        ≤ ∫⁻ z, (∑' j : ℕ, G_bin j z) ^ (2 : ℕ) ∂ν_all :=
          lintegral_mono fun z => pow_le_pow_left' (hpt_le z) 2
      _ ≤ (∑' j : ℕ, (∫⁻ z, (G_bin j z) ^ (2 : ℕ) ∂ν_all) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) :=
          tsc_minkowski_tsum ν_all G_bin hG_bin_meas
      _ = (∑' j : ℕ, (I_fn j) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by simp_rw [← hI_eq]
  -- Step 2: Bin bound `I_fn j ≤ ofReal (C_bin * b_band^(2-s) * t^(s-3) * τ_j) * S_fn j`
  have hI_bound : ∀ j : ℕ,
      I_fn j ≤ ENNReal.ofReal (C_bin * b_band ^ (2 - s) * t ^ (s - 3) * (K * (2 : ℝ) ^ (-(j : ℤ)))) * S_fn j := by
    intro j
    dsimp only [I_fn, S_fn]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_omegaQSet ω) fun Q hQ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_omegaWSet ω) fun w hw => ?_
    have := hμ_fin j ω
    have hB_meas : ∀ k : ℤ, Measurable (fun B : E 4 => (f_bin j ω Q w B k) ^ (2 : ℕ)) := fun k =>
      ((hf_bin_meas j ω k).comp ((measurable_const (a := (Q, w))).prodMk measurable_id)).pow_const 2
    rw [lintegral_tsum (fun k => (hB_meas k).aemeasurable)]
    have hterm : ∀ k : ℤ, ∫⁻ B in boxB, (f_bin j ω Q w B k) ^ (2 : ℕ) ∂volume ≤
        if k ∈ Listed Q w then
          ENNReal.ofReal (C_bin * b_band ^ (2 - s) * t ^ (s - 3) * binTau K j) *
            projSup t (μ_bin j ω) Q w
        else 0 := fun k => by
      dsimp only [f_bin]
      split_ifs with hk
      · have hsq_eq : ∀ B, (⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
            ENNReal.ofReal |transverseField b_band t (μ_bin j ω) Q (backMat41 Q w B) y|) ^ (2 : ℕ) =
            ⨆ y ∈ {y : E 2 | |(rot (j := 1) Q y) 1 - (k : ℝ) * t| ≤ t},
              ENNReal.ofReal (transverseField b_band t (μ_bin j ω) Q (backMat41 Q w B) y ^ 2) := fun B => by
          rw [iSup_subtype', iSup_subtype', tsc_iSup_sq_eq]
        simp_rw [hsq_eq]
        exact hBin ρ t b_band ht hbb hbb2 ω Q w hQ hw j k
      · simp
    calc ∑' k : ℤ, ∫⁻ B in boxB, (f_bin j ω Q w B k) ^ (2 : ℕ) ∂volume
        ≤ ∑' k : ℤ, (if k ∈ Listed Q w then
            ENNReal.ofReal (C_bin * b_band ^ (2 - s) * t ^ (s - 3) * binTau K j) *
              projSup t (μ_bin j ω) Q w else 0) :=
          tsum_le_tsum hterm
      _ = ((Listed Q w).ncard : ℝ≥0∞) *
            (ENNReal.ofReal (C_bin * b_band ^ (2 - s) * t ^ (s - 3) * binTau K j) *
              projSup t (μ_bin j ω) Q w) := by
          have hfin := hListed_fin Q w
          rw [tsum_eq_sum (s := hfin.toFinset) (fun k hk => by
            rw [if_neg]; intro hmem; exact hk ((Set.Finite.mem_toFinset hfin).mpr hmem))]
          have hcongr : ∑ k ∈ hfin.toFinset, (if k ∈ Listed Q w then
              ENNReal.ofReal (C_bin * b_band ^ (2 - s) * t ^ (s - 3) * binTau K j) *
                projSup t (μ_bin j ω) Q w else 0) =
              ∑ _k ∈ hfin.toFinset,
                (ENNReal.ofReal (C_bin * b_band ^ (2 - s) * t ^ (s - 3) * binTau K j) *
                  projSup t (μ_bin j ω) Q w) :=
            Finset.sum_congr rfl fun k hk => if_pos ((Set.Finite.mem_toFinset hfin).mp hk)
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]
      _ = ENNReal.ofReal (C_bin * b_band ^ (2 - s) * t ^ (s - 3) * (K * (2 : ℝ) ^ (-(j : ℤ)))) *
            (((Listed Q w).ncard : ℝ≥0∞) * projSup t (μ_bin j ω) Q w) := by
          unfold binTau; ring
  -- Step 3: Total-source bound on `S_fn j` for every `j : ℕ`
  have hS_src : ∀ j : ℕ,
      S_fn j ≤ ENNReal.ofReal ((C_dom * C_ts) * L_list⁻¹ * H * (ρ univ).toReal * (t ^ σ_exp) ^ (0.599 : ℝ)) := by
    intro j
    have hle_ρ : S_fn j ≤
        ∑ ω : OmegaIdx b b_band,
          ∫⁻ Q in omegaQSet ω, ∫⁻ w in omegaWSet ω,
            ((Listed Q w).ncard : ℝ≥0∞) * projSup t ρ Q w ∂volume ∂haarO 2 := by
      refine Finset.sum_le_sum fun ω _ => ?_
      have := hμ_fin j ω
      refine setLIntegral_mono' (measurableSet_omegaQSet ω) fun Q _ => ?_
      refine setLIntegral_mono' (measurableSet_omegaWSet ω) fun w _ => ?_
      exact mul_le_mul_right (projSup_mono ht (binMeasure_le ρ R s K (t / b_band) t _ _ j) Q w) _
    have hncard_meas : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 =>
        ((Listed u.1 u.2).ncard : ℝ≥0∞)) := by
      have heq : (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 =>
          ((Listed u.1 u.2).ncard : ℝ≥0∞)) =
          fun u => ∑' k : ℤ, if k ∈ Listed u.1 u.2 then (1 : ℝ≥0∞) else 0 := by
        funext u
        have hfin := hListed_fin u.1 u.2
        rw [tsum_eq_sum (s := hfin.toFinset) (fun k hk => by
          rw [if_neg]; intro hmem; exact hk ((Set.Finite.mem_toFinset hfin).mpr hmem))]
        have hcongr : ∑ k ∈ hfin.toFinset, (if k ∈ Listed u.1 u.2 then (1 : ℝ≥0∞) else 0) =
            ∑ _k ∈ hfin.toFinset, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun k hk => if_pos ((Set.Finite.mem_toFinset hfin).mp hk)
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hfin]
      rw [heq]
      exact tsc_measurable_ennreal_tsum fun k =>
        Measurable.ite (hListed_meas k) measurable_const measurable_const
    have hps_meas : Measurable (fun u : Matrix.orthogonalGroup (Fin 2) ℝ × Mat 4 1 =>
        projSup t ρ u.1 u.2) := measurable_projSup ht ρ
    have hsum_back := lintegral_sum_omega (b_band := b_band) hb
      (fun Q w => ((Listed Q w).ncard : ℝ≥0∞) * projSup t ρ Q w) (hncard_meas.mul hps_meas)
    have hdom_app := hDom (fun Q w => projSup t ρ Q w) hps_meas
    have hpa_eq : ∀ A Q, projSup t ρ Q (tasTailRow Q A) = projSupPA t ρ Q A := fun A Q => by
      unfold projSup projSupPA
      refine iSup_congr fun u => ?_
      congr 3; ext z
      have : tasTailRow Q A = tailRow Q A := rfl
      rw [this, slabProj_tailRow]
    simp_rw [hpa_eq] at hdom_app
    have hts_app := hTS ρ hsupp hfr hmK t σ_exp H ht ht2 hσ hH hH1 S p Qual hS hSsub hp hp1 hvolS hQual_meas hQual_bd
    calc S_fn j
        ≤ ∫⁻ Q, ∫⁻ w in box 4 1 (2 * b), ((Listed Q w).ncard : ℝ≥0∞) * projSup t ρ Q w ∂volume ∂haarO 2 := by
          rw [hsum_back]; exact hle_ρ
      _ ≤ ENNReal.ofReal (C_dom * L_list⁻¹) *
            ∫⁻ A in S, ENNReal.ofReal p * ∫⁻ Q in Qual A, projSupPA t ρ Q A ∂haarO 2 ∂volume := hdom_app
      _ ≤ ENNReal.ofReal (C_dom * L_list⁻¹) *
            ENNReal.ofReal (C_ts * H * (ρ univ).toReal * (t ^ σ_exp) ^ (0.599 : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal ((C_dom * C_ts) * L_list⁻¹ * H * (ρ univ).toReal * (t ^ σ_exp) ^ (0.599 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- Step 4: Keeping-the-bin bound on `S_fn j` whenever `b_band / τ_j ≤ 1`
  have hS_keep : ∀ j : ℕ,
      let τ := K * (2 : ℝ) ^ (-(j : ℤ))
      let x := b_band / τ
      x ≤ 1 → ∀ L_cut : ℝ, 0 < L_cut →
        S_fn j ≤ ENNReal.ofReal (C_kb * L_list⁻¹ *
          (H * L_cut * (ρ univ).toReal * x ^ (2.77 : ℝ) +
            Real.sqrt H * b_band ^ (-s / 2) * L_cut ^ (1 - s / 2) *
              Real.sqrt (x ^ (3.98 : ℝ) * τ * (ρ univ).toReal * ((ρ univ).toReal * t ^ σ_exp)))) := by
    intro j τ x hx1 L_cut hLcut
    have hτ_pos : 0 < τ := binTau_pos hK j
    have hkb_app := hKB ρ hsupp hfr hmK t σ_exp L_list H b_band τ L_cut
      ht ht2 hσ hLlist hLlist1 hH hH1 hbb hbb2 hτ_pos hx1 hLcut
      S p Qual Listed hS hSsub hp hp1 hvolS hQual_meas hQual_bd hListed_bd hDom
      (ι := OmegaIdx b b_band)
      (fun ω => omegaQSet ω) (fun ω => omegaWSet ω) (fun ω => E_set j ω)
      (fun ω => omegaPhiCenter ω) (fun ω => wRow (omegaWCenter ω))
      (fun ω => measurableSet_omegaQSet ω)
      (fun ω => measurableSet_omegaWSet ω)
      (fun ω => Finset.measurableSet_biUnion _ fun c _ =>
        measurableSet_binSet ρ s K (t / b_band) t c _ _ j)
      (fun ω => omegaWSet_subset_box hb ω)
      (fun ω₁ ω₂ hne => tsc_omega_disjoint hb hbb hne)
      (fun ω => norm_wRow_le_of_mem_box hb.le (omegaWCenter_mem_box hb ω))
      (fun ω Q hQ => tsc_kbRow1_dist hb hbb ω hQ)
      (fun ω w hw => by
        have hQ0 : rot2 ω.1 (omegaPhiCenter ω) ∈ omegaQSet ω := by
          have hsub : omegaPhiCenter ω ∈ Set.Ico 0 (2 * Real.pi) := by
            have hps := phiStep_pos b_band
            have hnp : (0 : ℝ) < (nPhi b_band : ℝ) := by exact_mod_cast nPhi_pos b_band
            have hlt : (ω.2.1.val : ℝ) < (nPhi b_band : ℝ) := by exact_mod_cast ω.2.1.isLt
            refine ⟨mul_nonneg (Nat.cast_nonneg _) hps.le, ?_⟩
            calc (ω.2.1.val : ℝ) * phiStep b_band < (nPhi b_band : ℝ) * phiStep b_band :=
                  mul_lt_mul_of_pos_right hlt hps
              _ = 2 * Real.pi := by unfold phiStep; field_simp [hnp.ne']
          refine ⟨?_, ?_⟩ <;> rw [rot2Inv_rot2 ω.1 hsub]
          exact ⟨le_rfl, by unfold omegaPhiCenter; linarith [phiStep_pos b_band]⟩
        exact (omega_dist_bounds hb hbb ω hQ0 hw).2)
      (fun ω => tsc_omega_vol_lo hb hbb hbb2 ω)
      (fun ω Q w hQ hw x hx => tsc_binSet_persist_kb ρ hb hK hbb ht j ω hQ hw hx)
    exact hkb_app
  -- Step 5: Apply `optimize_tau_combine`
  exact hLHS_le.trans (hOpt hK hs_lo hs_hi t σ_exp L_list H b_band (ρ univ).toReal
    ht ht2 hσ hLlist hLlist1 hH hH1 hbb hbb2 ENNReal.toReal_nonneg I_fn S_fn hI_bound hS_src hS_keep)

end CodimTwo.Kakeya
