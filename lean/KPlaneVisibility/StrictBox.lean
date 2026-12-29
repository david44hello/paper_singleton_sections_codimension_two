-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Tests
public import KPlaneVisibility.Selection
public import KPlaneVisibility.Stratum

/-!
# The reduction of Theorem 1.3 to excluded exponents

Section 4: compactness of the interval of possible local dimensions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

private lemma volume_box_lt_top (k m : ℕ) (b : ℝ) : volume (box k m b) < ⊤ := by
  have h : (box k m b : Set (Fin m → Fin k → ℝ)) =
      Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-b) b)) := by
    ext A
    constructor
    · intro hA i _ j _
      exact abs_le.mp (hA i j)
    · intro hA i j
      exact abs_le.mpr (hA i (mem_univ i) j (mem_univ j))
  change (Measure.pi fun _ : Fin m ↦ (volume : Measure (Fin k → ℝ))) (box k m b) < ⊤
  rw [h, Measure.pi_pi]
  have hinner :
      (volume : Measure (Fin k → ℝ)) (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-b) b) =
        ENNReal.ofReal (b - -b) ^ k := by
    change (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ))
      (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-b) b) = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [lt_top_iff_ne_top]
  have hpow : ∀ (c : ℝ≥0∞), c ≠ ⊤ → ∀ n : ℕ, c ^ n ≠ ⊤ := by
    intro c hc n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact ENNReal.mul_ne_top ih hc
  exact hpow (ENNReal.ofReal (b - -b) ^ k) (hpow (ENNReal.ofReal (b - -b)) ENNReal.ofReal_ne_top k) m

private lemma boxcount_of_isCompact {K : Set (Z k m)} (hK : IsCompact K) :
    BoxCount K ((m : ℝ) + (k : ℝ)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Z k m)
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨(2 * (N : ℝ) + 1) ^ (k + m), fun j ↦ ?_⟩
  let M : ℤ := ((2 ^ j * N : ℕ) : ℤ)
  let I : Finset ℤ := Finset.Icc (-M) M
  let B : Finset ((Fin k → ℤ) × (Fin m → ℤ)) :=
    (Fintype.piFinset fun _ : Fin k ↦ I) ×ˢ (Fintype.piFinset fun _ : Fin m ↦ I)
  have hsub : cell j '' K ⊆ (B : Set ((Fin k → ℤ) × (Fin m → ℤ))) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzN : ‖z‖ ≤ (N : ℝ) := by
      have h1 : dist z 0 ≤ R := Metric.mem_closedBall.mp (hR hz)
      rw [dist_zero_right] at h1
      exact h1.trans hN
    have hcoord : ∀ x : ℝ, |x| ≤ (N : ℝ) → ⌊(2 : ℝ) ^ j * x⌋ ∈ I := by
      intro x hx
      rw [abs_le] at hx
      have h2j : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
      have hM : (M : ℝ) = (2 : ℝ) ^ j * (N : ℝ) := by
        simp only [M]
        push_cast
        rfl
      have hlo : -(M : ℝ) ≤ (2 : ℝ) ^ j * x := by
        rw [hM]
        nlinarith
      have hhi : (2 : ℝ) ^ j * x < (M : ℝ) + 1 := by
        rw [hM]
        nlinarith
      rw [Finset.mem_Icc]
      exact ⟨Int.le_floor.mpr (by simpa using hlo), Int.floor_le_iff.mpr (by simpa using hhi)⟩
    simp only [B, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, cell]
    refine ⟨fun i ↦ hcoord (z.1 i) ?_, fun i ↦ hcoord (z.2 i) ?_⟩
    · rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le z.1 i).trans ((norm_fst_le z).trans hzN)
    · rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le z.2 i).trans ((norm_snd_le z).trans hzN)
  refine ⟨B.finite_toSet.subset hsub, ?_⟩
  have hIcard : I.card ≤ (2 * N + 1) * 2 ^ j := by
    have hcard : I.card = 2 * (2 ^ j * N) + 1 := by
      rw [Int.card_Icc]
      have h1 : M + 1 - -M = ((2 * (2 ^ j * N) + 1 : ℕ) : ℤ) := by
        simp only [M]
        push_cast
        ring
      rw [h1, Int.toNat_natCast]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    calc I.card = 2 * (2 ^ j * N) + 1 := hcard
      _ ≤ 2 * (2 ^ j * N) + 2 ^ j := Nat.add_le_add_left h1 _
      _ = (2 * N + 1) * 2 ^ j := by ring
  have hBcard : B.card ≤ (2 * N + 1) ^ (k + m) * 2 ^ (j * (k + m)) := by
    have hB : B.card = I.card ^ (k + m) := by
      simp [B, Fintype.card_piFinset, pow_add]
    rw [hB]
    calc I.card ^ (k + m)
        ≤ ((2 * N + 1) * 2 ^ j) ^ (k + m) := Nat.pow_le_pow_left hIcard _
      _ = (2 * N + 1) ^ (k + m) * (2 ^ j) ^ (k + m) := mul_pow _ _ _
      _ = (2 * N + 1) ^ (k + m) * 2 ^ (j * (k + m)) := by rw [← pow_mul]
  have hncard : (cell j '' K).ncard ≤ B.card := by
    calc (cell j '' K).ncard
        ≤ (B : Set ((Fin k → ℤ) × (Fin m → ℤ))).ncard := Set.ncard_le_ncard hsub B.finite_toSet
      _ = B.card := by simp
  have hnat : (cell j '' K).ncard ≤ (2 * N + 1) ^ (k + m) * 2 ^ (j * (k + m)) :=
    hncard.trans hBcard
  have hreal : ((cell j '' K).ncard : ℝ) ≤
      (2 * (N : ℝ) + 1) ^ (k + m) * (2 : ℝ) ^ (j * (k + m)) := by
    have hcast : ((cell j '' K).ncard : ℝ) ≤
        (((2 * N + 1) ^ (k + m) * 2 ^ (j * (k + m)) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  have hexp : (2 : ℝ) ^ ((j : ℝ) * ((m : ℝ) + (k : ℝ))) = (2 : ℝ) ^ (j * (k + m)) := by
    have hjeq : (j : ℝ) * ((m : ℝ) + (k : ℝ)) = ((j * (k + m) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hjeq, Real.rpow_natCast]
  rw [hexp]
  exact hreal

private lemma frost_mono_exponent {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {d₁ d₂ C : ℝ}
    (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) (hF : Frost μ d₂ C) :
    Frost μ d₁ (max C (μ univ).toReal) := by
  intro x r hr
  by_cases hr1 : r ≤ 1
  · refine (hF x r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    have hrpow : r ^ d₂ ≤ r ^ d₁ := Real.rpow_le_rpow_of_exponent_ge hr hr1 hd
    have hr1_nonneg : 0 ≤ r ^ d₁ := Real.rpow_nonneg hr.le _
    by_cases hC : 0 ≤ C
    · calc C * r ^ d₂ ≤ C * r ^ d₁ := mul_le_mul_of_nonneg_left hrpow hC
        _ ≤ max C (μ univ).toReal * r ^ d₁ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hr1_nonneg
    · calc C * r ^ d₂ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (Real.rpow_nonneg hr.le _)
        _ ≤ max C (μ univ).toReal * r ^ d₁ :=
          mul_nonneg (ENNReal.toReal_nonneg.trans (le_max_right _ _)) hr1_nonneg
  · push_neg at hr1
    have hrpow : 1 ≤ r ^ d₁ := Real.one_le_rpow hr1.le hd₁
    calc μ (Metric.closedBall x r)
        ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (μ univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
      _ ≤ ENNReal.ofReal (max C (μ univ).toReal * r ^ d₁) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (μ univ).toReal = (μ univ).toReal * 1 := (mul_one _).symm
            _ ≤ (μ univ).toReal * r ^ d₁ :=
              mul_le_mul_of_nonneg_left hrpow ENNReal.toReal_nonneg
            _ ≤ max C (μ univ).toReal * r ^ d₁ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

private lemma avg_restrict (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    {S : Set (Z k m)} (hS : MeasurableSet S) :
    avg (σ.restrict hS) = (avg σ).restrict S := by
  ext t ht
  rw [avg, avg, Measure.restrict_apply ht,
    Measure.bind_apply ht (σ.restrict hS).measurable.aemeasurable,
    Measure.bind_apply (ht.inter hS) σ.measurable.aemeasurable]
  refine lintegral_congr fun A ↦ ?_
  rw [ProbabilityTheory.Kernel.restrict_apply, Measure.restrict_apply ht]

private lemma testFamily_restrict {K : Set (Z k m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ)
    {S : Set (Z k m)} (hS : MeasurableSet S) :
    TestFamily K s (σ.restrict hS) where
  mass_le A := by
    rw [ProbabilityTheory.Kernel.restrict_apply]
    exact (Measure.restrict_apply_le S _).trans (hσ.mass_le A)
  frost A x r hr := by
    rw [ProbabilityTheory.Kernel.restrict_apply]
    exact (Measure.restrict_apply_le S _).trans (hσ.frost A x r hr)
  carrier A := by
    obtain ⟨F, hFc, hFs, hF0⟩ := hσ.carrier A
    refine ⟨F, hFc, hFs, ?_⟩
    rw [ProbabilityTheory.Kernel.restrict_apply]
    exact le_antisymm ((Measure.restrict_apply_le S _).trans hF0.le) zero_le
  chart A hA := by
    rw [ProbabilityTheory.Kernel.restrict_apply, hσ.chart A hA, Measure.restrict_zero]

private lemma isFiniteMeasure_avg {K : Set (Z k m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ) :
    IsFiniteMeasure (avg σ) := by
  constructor
  rw [avg, Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
  calc ∫⁻ A, σ A univ ∂volume.restrict (box k m 1)
      ≤ ∫⁻ _A, (1 : ℝ≥0∞) ∂volume.restrict (box k m 1) :=
        lintegral_mono fun A ↦ hσ.mass_le A
    _ = volume (box k m 1) := by rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ < ⊤ := volume_box_lt_top k m 1

private lemma avg_ne_zero {K : Set (Z k m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ)
    (hpos : 0 < volume {A | σ A ≠ 0}) :
    avg σ ≠ 0 := by
  intro h0
  have hint : ∫⁻ A, σ A univ ∂volume.restrict (box k m 1) = 0 := by
    rw [← Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable, ← avg, h0]
    simp
  have hae : ∀ᵐ A ∂volume.restrict (box k m 1), σ A = 0 := by
    have h1 : (fun A ↦ σ A univ) =ᵐ[volume.restrict (box k m 1)] 0 :=
      (lintegral_eq_zero_iff (σ.measurable_coe MeasurableSet.univ)).mp hint
    filter_upwards [h1] with A hA
    exact Measure.measure_univ_eq_zero.mp hA
  have hm : MeasurableSet {A | σ A ≠ 0} := by
    have heq : {A | σ A ≠ 0} = (fun A ↦ σ A univ) ⁻¹' {0}ᶜ := by
      ext A
      simp [Measure.measure_univ_eq_zero]
    rw [heq]
    exact (σ.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0).compl
  have hsub : {A | σ A ≠ 0} ⊆ box k m 1 := fun A hA ↦
    by_contra fun hnot ↦ hA (hσ.chart A hnot)
  have hvol0 : volume {A | σ A ≠ 0} = 0 := by
    rw [← inter_eq_left.mpr hsub, ← Measure.restrict_apply hm]
    exact ae_iff.mp hae
  exact lt_irrefl 0 (hvol0 ▸ hpos)

private lemma avg_compl_eq_zero {K : Set (Z k m)} (hK : IsCompact K) {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ) :
    avg σ Kᶜ = 0 := by
  rw [avg, Measure.bind_apply hK.isClosed.measurableSet.compl σ.measurable.aemeasurable]
  have hzero : ∀ A, σ A Kᶜ = 0 := by
    intro A
    obtain ⟨F, _, hFs, hF0⟩ := hσ.carrier A
    have hFK : F ⊆ K := fun z hz ↦ (hFs hz).1
    exact le_antisymm ((measure_mono (compl_subset_compl.mpr hFK)).trans hF0.le) zero_le
  simp [hzero]

private lemma frost_avg {K : Set (Z k m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ) :
    Frost (avg σ) s (volume (box k m 1)).toReal := by
  intro x r hr
  rw [avg, Measure.bind_apply Metric.isClosed_closedBall.measurableSet σ.measurable.aemeasurable]
  calc ∫⁻ A, σ A (Metric.closedBall x r) ∂volume.restrict (box k m 1)
      ≤ ∫⁻ _A, ENNReal.ofReal (1 * r ^ s) ∂volume.restrict (box k m 1) :=
        lintegral_mono fun A ↦ hσ.frost A x r hr
    _ = ENNReal.ofReal (1 * r ^ s) * volume (box k m 1) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal (volume (box k m 1)).toReal * ENNReal.ofReal (r ^ s) := by
        rw [one_mul, ENNReal.ofReal_toReal (volume_box_lt_top k m 1).ne, mul_comm]
    _ = ENNReal.ofReal ((volume (box k m 1)).toReal * r ^ s) :=
        (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm

/-- If every exponent in `[m + k/2, m + k]` is excluded, there is a uniform gain. -/
theorem strict_box (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h : ∀ d : ℝ, (m : ℝ) + k / 2 ≤ d → d ≤ m + k → Excl k m d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set (Z k m), IsCompact K →
      ∀ᵐ A ∂(volume.restrict (box k m 1)),
        dimH (sing A K) ≤ ENNReal.ofReal ((m : ℝ) + k / 2 - ε) := by
  let a : ℝ := (m : ℝ) + (k : ℝ) / 2
  let b : ℝ := (m : ℝ) + (k : ℝ)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hex : ∀ d : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (d ∈ Icc a b → ∀ (K : Set (Z k m)), IsCompact K →
        ∀ (s C : ℝ) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)),
          (m : ℝ) + k / 2 - δ ≤ s → TestFamily K s σ → avg σ ≠ 0 → Frost (avg σ) (d - δ) C →
            ¬ ∀ᵐ z ∂avg σ, ∃ᶠ j : ℕ in atTop, z ∈ heavy (avg σ) j (d + δ)) := by
    intro d
    by_cases hd : d ∈ Icc a b
    · obtain ⟨δ, hδ0, hδ1, hδ⟩ := h d hd.1 hd.2
      exact ⟨δ, hδ0, hδ1, fun _ ↦ hδ⟩
    · exact ⟨1 / 2, by norm_num, by norm_num, fun hmem ↦ (hd hmem).elim⟩
  choose δ hδ0 hδ1 hδ using hex
  let U : Icc a b → Set ℝ := fun d ↦ Ioo (d.1 - δ d.1 / 2) (d.1 + δ d.1 / 2)
  have hUo : ∀ d : Icc a b, IsOpen (U d) := fun _ ↦ isOpen_Ioo
  have hUcov : Icc a b ⊆ ⋃ d : Icc a b, U d := by
    intro d hd
    refine mem_iUnion.mpr ⟨⟨d, hd⟩, ?_⟩
    exact ⟨by linarith [hδ0 d], by linarith [hδ0 d]⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U hUo hUcov
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, by dsimp only [a, b]; linarith⟩
  obtain ⟨d₀, hd₀t, ha_d₀⟩ := mem_iUnion₂.mp (ht ha_mem)
  let η : ℝ := a - (d₀.1 - δ d₀.1 / 2)
  have hη_def : η = a - (d₀.1 - δ d₀.1 / 2) := rfl
  have hη : 0 < η := by linarith [ha_d₀.1, hη_def]
  let δ₀ : ℝ := t.inf' ⟨d₀, hd₀t⟩ (fun d ↦ δ d.1)
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff ⟨d₀, hd₀t⟩).mpr fun d _ ↦ hδ0 d.1
  let ε : ℝ := min (min δ₀ η) (1 / 4) / 8
  have hε_def : ε = min (min δ₀ η) (1 / 4) / 8 := rfl
  have hε : 0 < ε := by
    have : 0 < min (min δ₀ η) (1 / 4) := lt_min (lt_min hδ₀ hη) (by norm_num)
    linarith [hε_def]
  have hε_δ₀ : ε ≤ δ₀ / 8 := by
    have : min (min δ₀ η) (1 / 4) ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    linarith [hε_def]
  have hε_η : ε ≤ η / 8 := by
    have : min (min δ₀ η) (1 / 4) ≤ η := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hε_def]
  have hε_q : ε ≤ 1 / 32 := by
    have : min (min δ₀ η) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    linarith [hε_def]
  refine ⟨ε, hε, fun K hK ↦ ?_⟩
  by_contra hbad
  let s : ℝ := a - ε
  have hs_def : s = (m : ℝ) + (k : ℝ) / 2 - ε := rfl
  have hs : 0 < s := by linarith
  have hεs : ε < s := by linarith
  obtain ⟨σ, hmass, hfrost, hcarrier, hchart, hpos⟩ := selection hK hs hbad
  have hσ : TestFamily K s σ := ⟨hmass, hfrost, hcarrier, hchart⟩
  haveI : IsFiniteMeasure (avg σ) := isFiniteMeasure_avg hσ
  have havg_ne : avg σ ≠ 0 := avg_ne_zero hσ hpos
  have havg_K : avg σ Kᶜ = 0 := avg_compl_eq_zero hK hσ
  have havg_frost : Frost (avg σ) s (volume (box k m 1)).toReal := frost_avg hσ
  have hboxK : BoxCount K b := boxcount_of_isCompact hK
  obtain ⟨d', C, S, hd'_lo, hd'_hi, hS, hμS_ne, hFS, _, hoften⟩ :=
    stratum havg_ne havg_K hs havg_frost hboxK hε hεs
  have hd'_lo_a : a - 2 * ε ≤ d' := by
    have : s = a - ε := rfl
    linarith
  have hd'_cov : ∃ d ∈ t, d' ∈ U d := by
    by_cases hda : a ≤ d'
    · obtain ⟨d, hdt, hd'U⟩ := mem_iUnion₂.mp (ht ⟨hda, hd'_hi⟩)
      exact ⟨d, hdt, hd'U⟩
    · refine ⟨d₀, hd₀t, ?_⟩
      exact ⟨by linarith [hd'_lo_a, hη_def, hε_η, hη], by linarith [ha_d₀.2]⟩
  obtain ⟨d, hdt, hd'U⟩ := hd'_cov
  have hd'_gt : d.1 - δ d.1 / 2 < d' := hd'U.1
  have hd'_lt : d' < d.1 + δ d.1 / 2 := hd'U.2
  have hδ₀_le : δ₀ ≤ δ d.1 := Finset.inf'_le (fun x : Icc a b ↦ δ x.1) hdt
  have hε_δ : ε ≤ δ d.1 / 8 := by linarith
  let σ' := σ.restrict hS
  have havg_eq : avg σ' = (avg σ).restrict S := avg_restrict σ hS
  have hσ' : TestFamily K s σ' := testFamily_restrict hσ hS
  have havg'_ne : avg σ' ≠ 0 := by
    rw [havg_eq]
    intro h0
    have h1 : (avg σ).restrict S univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ] at h1
    exact hμS_ne h1
  have hd_sub_nonneg : 0 ≤ d.1 - δ d.1 := by
    have hd_ge : (m : ℝ) + (k : ℝ) / 2 ≤ d.1 := d.2.1
    have hδ_lt : δ d.1 < 1 := hδ1 d.1
    linarith
  have hd_sub_le : d.1 - δ d.1 ≤ d' := by linarith [hδ0 d.1]
  haveI : IsFiniteMeasure ((avg σ).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top (avg σ) S⟩
  have hF' : Frost (avg σ') (d.1 - δ d.1) (max C (((avg σ).restrict S) univ).toReal) := by
    rw [havg_eq]
    exact frost_mono_exponent hd_sub_nonneg hd_sub_le hFS
  have hs_ge : (m : ℝ) + k / 2 - δ d.1 ≤ s := by linarith [hs_def, hε_δ, hδ0 d.1]
  have hoften' : ∀ᵐ z ∂avg σ', ∃ᶠ j : ℕ in atTop, z ∈ heavy (avg σ') j (d.1 + δ d.1) := by
    rw [havg_eq]
    filter_upwards [hoften] with z hz
    refine hz.mono fun j hj ↦ ?_
    change (2 : ℝ) ^ (-(j : ℝ) * (d.1 + δ d.1)) ≤ ((avg σ).restrict S).real (cube j (cell j z))
    refine le_trans ?_ hj
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hexp : d' + 3 * ε ≤ d.1 + δ d.1 := by linarith [hδ0 d.1]
    nlinarith
  exact hδ d.1 d.2 K hK s _ σ' hs_ge hσ' havg'_ne hF' hoften'

end KPlane
