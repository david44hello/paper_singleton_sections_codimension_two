-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs
public import KPlaneVisibility.FiveRegular

/-!
# A compact part of the singleton relation

After one more restriction the tests sit on the sections of a compact set.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

private lemma continuous_PA_joint :
    Continuous fun p : Mat 3 2 × Z 3 2 ↦ PA p.1 p.2 := by
  have hPA : (fun p : Mat 3 2 × Z 3 2 ↦ PA p.1 p.2) =
      fun p ↦ WithLp.toLp 2 fun i : Fin 2 ↦ p.2.2 i - ∑ j : Fin 3, p.1 i j * p.2.1 j := by
    funext ⟨A, z⟩
    ext i
    simp [PA, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [hPA]
  have hsum : ∀ (s : Finset (Fin 3)) (f : Fin 3 → Mat 3 2 × Z 3 2 → ℝ),
      (∀ j ∈ s, Continuous (f j)) → Continuous fun p ↦ ∑ j ∈ s, f j p := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _ _
      simpa using continuous_const
    · intro a s ha ih f hf
      have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Continuous fun p ↦ ∑ j ∈ s, f j p :=
        ih f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.sum_insert ha]
      exact h1.add h2
  have hmat : ∀ (i : Fin 2) (j : Fin 3), Continuous fun A : Mat 3 2 ↦ A i j := fun i j ↦
    show Continuous fun A : Fin 2 → Fin 3 → ℝ ↦ A i j from
      (continuous_apply j).comp (continuous_apply i)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hcoord2 : Continuous fun z : Z 3 2 ↦ z.2 i := by fun_prop
  refine (hcoord2.comp continuous_snd).sub
    (hsum Finset.univ (fun j p ↦ p.1 i j * p.2.1 j) fun j _ ↦ ?_)
  have hcoord1 : Continuous fun z : Z 3 2 ↦ z.1 j := by fun_prop
  exact ((hmat i j).comp continuous_fst).mul (hcoord1.comp continuous_snd)

private lemma volume_box_lt_top : (volume : Measure (Mat 3 2)) (box 3 2 1) < ⊤ := by
  have hbox : box 3 2 1 =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1)) := by
    ext A
    constructor
    · intro h i _ j _
      exact abs_le.mp (h i j)
    · intro h i j
      exact abs_le.mpr (h i (Set.mem_univ i) j (Set.mem_univ j))
  change (volume : Measure (Fin 2 → Fin 3 → ℝ)) (box 3 2 1) < ⊤
  rw [hbox]
  have hcomp : IsCompact
      (Set.univ.pi (fun _ : Fin 2 ↦ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1))) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hcomp.measure_lt_top

private lemma measurableSet_rel {K : Set (Z 3 2)} (hK : IsCompact K) :
    MeasurableSet {p : Mat 3 2 × Z 3 2 | p.2 ∈ sing p.1 K} := by
  haveI : SecondCountableTopology (Mat 3 2) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 3 → ℝ))
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let H : ℕ → Set (Mat 3 2 × Z 3 2) := fun n ↦
    {p | ∃ w ∈ K, (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖w - p.2‖ ∧ PA p.1 w = PA p.1 p.2}
  have hH_closed : ∀ n : ℕ, IsClosed (H n) := by
    intro n
    let D₁ : Set (K × (Mat 3 2 × Z 3 2)) :=
      {q | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖(q.1 : Z 3 2) - q.2.2‖}
    let D₂ : Set (K × (Mat 3 2 × Z 3 2)) :=
      {q | PA q.2.1 q.1 = PA q.2.1 q.2.2}
    have hq1 : Continuous fun q : K × (Mat 3 2 × Z 3 2) ↦ (q.1 : Z 3 2) :=
      continuous_subtype_val.comp continuous_fst
    have hq21 : Continuous fun q : K × (Mat 3 2 × Z 3 2) ↦ q.2.1 :=
      continuous_fst.comp continuous_snd
    have hq22 : Continuous fun q : K × (Mat 3 2 × Z 3 2) ↦ q.2.2 :=
      continuous_snd.comp continuous_snd
    have hD₁ : IsClosed D₁ := isClosed_le continuous_const (hq1.sub hq22).norm
    have hD₂ : IsClosed D₂ :=
      isClosed_eq (continuous_PA_joint.comp (hq21.prodMk hq1))
        (continuous_PA_joint.comp continuous_snd)
    have hD : IsClosed (D₁ ∩ D₂) := hD₁.inter hD₂
    have hHeq : H n = Prod.snd '' (D₁ ∩ D₂) := by
      ext p
      constructor
      · rintro ⟨w, hwK, h1, h2⟩
        exact ⟨(⟨w, hwK⟩, p), ⟨h1, h2⟩, rfl⟩
      · rintro ⟨⟨⟨w, hwK⟩, q⟩, ⟨h1, h2⟩, rfl⟩
        exact ⟨w, hwK, h1, h2⟩
    rw [hHeq]
    exact isClosedMap_snd_of_compactSpace (D₁ ∩ D₂) hD
  have hRel_eq : {p : Mat 3 2 × Z 3 2 | p.2 ∈ sing p.1 K} = (univ ×ˢ K) \ ⋃ n : ℕ, H n := by
    ext ⟨A, z⟩
    simp only [mem_setOf_eq, sing, mem_diff, mem_prod, mem_univ, true_and, mem_iUnion, H]
    constructor
    · rintro ⟨hzK, hsing⟩
      refine ⟨hzK, ?_⟩
      rintro ⟨n, w, hwK, hdist, hPA⟩
      have hwz : w = z := hsing w hwK hPA
      rw [hwz, sub_self, norm_zero] at hdist
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · rintro ⟨hzK, hno⟩
      refine ⟨hzK, fun w hwK hPA ↦ ?_⟩
      by_contra hwz
      have hpos : (0 : ℝ) < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact hno ⟨n, w, hwK, hn.le, hPA⟩
  rw [hRel_eq]
  exact (MeasurableSet.univ.prod hK.isClosed.measurableSet).diff
    (MeasurableSet.iUnion fun n ↦ (hH_closed n).measurableSet)

private lemma measurable_kernel_section
    {σ₁ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ₁ : ∀ A, σ₁ A univ ≤ 1)
    {S : Set (Mat 3 2 × Z 3 2)} (hS : MeasurableSet S) :
    Measurable fun A : Mat 3 2 ↦ σ₁ A (Prod.mk A ⁻¹' S) := by
  let τ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2) :=
    ⟨fun A ↦ σ₁ A + (1 - σ₁ A univ) • Measure.dirac 0, by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have h1 : Measurable fun A : Mat 3 2 ↦ σ₁ A s :=
        (Measure.measurable_coe hs).comp σ₁.measurable
      have h2 : Measurable fun A : Mat 3 2 ↦ σ₁ A univ :=
        (Measure.measurable_coe MeasurableSet.univ).comp σ₁.measurable
      have heq : (fun A : Mat 3 2 ↦ (σ₁ A + (1 - σ₁ A univ) • Measure.dirac (0 : Z 3 2)) s) =
          (fun A : Mat 3 2 ↦ σ₁ A s) +
            ((fun _ : Mat 3 2 ↦ (1 : ℝ≥0∞)) - fun A : Mat 3 2 ↦ σ₁ A univ) *
              (fun _ : Mat 3 2 ↦ Measure.dirac (0 : Z 3 2) s) := by
        funext A
        simp [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [heq]
      exact h1.add ((measurable_const.sub h2).mul measurable_const)⟩
  haveI : ProbabilityTheory.IsMarkovKernel τ := ⟨fun A ↦ ⟨by
    change (σ₁ A + (1 - σ₁ A univ) • Measure.dirac (0 : Z 3 2)) univ = 1
    simp [Measure.add_apply, Measure.smul_apply, add_tsub_cancel_of_le (hσ₁ A)]⟩⟩
  have hτ : Measurable fun A : Mat 3 2 ↦ τ A (Prod.mk A ⁻¹' S) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS
  have hdirac : Measurable fun A : Mat 3 2 ↦
      (1 - σ₁ A univ) * Measure.dirac (0 : Z 3 2) (Prod.mk A ⁻¹' S) := by
    have h2 : Measurable fun A : Mat 3 2 ↦ σ₁ A univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp σ₁.measurable
    have h3 : Measurable fun A : Mat 3 2 ↦ Measure.dirac (0 : Z 3 2) (Prod.mk A ⁻¹' S) := by
      have heq : (fun A : Mat 3 2 ↦ Measure.dirac (0 : Z 3 2) (Prod.mk A ⁻¹' S)) =
          fun A ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, 0) := by
        funext A
        have hSA : MeasurableSet (Prod.mk A ⁻¹' S) :=
          hS.preimage (measurable_const.prodMk measurable_id)
        rw [Measure.dirac_apply' (0 : Z 3 2) hSA]
        by_cases h : (A, (0 : Z 3 2)) ∈ S
        · have h' : (0 : Z 3 2) ∈ Prod.mk A ⁻¹' S := Set.mem_preimage.mpr h
          simp [h, h']
        · have h' : (0 : Z 3 2) ∉ Prod.mk A ⁻¹' S := fun hx ↦ h (Set.mem_preimage.mp hx)
          simp [h, h']
      rw [heq]
      exact (measurable_const.indicator hS).comp (measurable_id.prodMk measurable_const)
    exact (measurable_const.sub h2).mul h3
  have heq : (fun A : Mat 3 2 ↦ σ₁ A (Prod.mk A ⁻¹' S)) =
      fun A ↦ τ A (Prod.mk A ⁻¹' S) -
        (1 - σ₁ A univ) * Measure.dirac (0 : Z 3 2) (Prod.mk A ⁻¹' S) := by
    funext A
    have hb : (1 - σ₁ A univ) * Measure.dirac (0 : Z 3 2) (Prod.mk A ⁻¹' S) ≠ ∞ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
        (measure_ne_top (Measure.dirac (0 : Z 3 2)) _)
    change σ₁ A (Prod.mk A ⁻¹' S) =
      (σ₁ A + (1 - σ₁ A univ) • Measure.dirac (0 : Z 3 2)) (Prod.mk A ⁻¹' S) -
        (1 - σ₁ A univ) * Measure.dirac (0 : Z 3 2) (Prod.mk A ⁻¹' S)
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, ENNReal.add_sub_cancel_right hb]
  rw [heq]
  exact hτ.sub hdirac

/-- The uniform bounds of Section 9.2 on a compact part of the singleton relation. -/
theorem exists_fiveData {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ) (h0 : avg σ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ (σ' : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (C : ℝ),
      FiveData K σ' (4.984 - ε) (1.984 - ε) C := by
  haveI : SecondCountableTopology (Mat 3 2) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 3 → ℝ))
  haveI : PolishSpace (Mat 3 2) :=
    inferInstanceAs (PolishSpace (Fin 2 → Fin 3 → ℝ))
  haveI : T2Space (Mat 3 2) :=
    inferInstanceAs (T2Space (Fin 2 → Fin 3 → ℝ))
  haveI : LocallyCompactSpace (Mat 3 2) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 3 → ℝ))
  obtain ⟨σ₁, C, _, hσ₁, h0₁, hsrc₁, hbase₁⟩ := five_regular hK hσ h0 hε hε1
  let μ₀ : Measure (Mat 3 2) := (volume : Measure (Mat 3 2)).restrict (box 3 2 1)
  let f : Mat 3 2 → Measure (Mat 3 2 × Z 3 2) := fun A ↦ (σ₁ A).map (Prod.mk A)
  have hf : Measurable f := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq : (fun A : Mat 3 2 ↦ f A S) = fun A ↦ σ₁ A (Prod.mk A ⁻¹' S) := by
      funext A
      exact Measure.map_apply (measurable_const.prodMk measurable_id) hS
    rw [heq]
    exact measurable_kernel_section hσ₁.mass_le hS
  let m : Measure (Mat 3 2 × Z 3 2) := μ₀.bind f
  have hm_apply : ∀ {S : Set (Mat 3 2 × Z 3 2)}, MeasurableSet S →
      m S = ∫⁻ A, σ₁ A (Prod.mk A ⁻¹' S) ∂μ₀ := by
    intro S hS
    rw [Measure.bind_apply hS hf.aemeasurable]
    refine lintegral_congr fun A ↦ ?_
    exact Measure.map_apply (measurable_const.prodMk measurable_id) hS
  haveI : IsFiniteMeasure m := ⟨by
    rw [hm_apply MeasurableSet.univ]
    calc ∫⁻ A, σ₁ A (Prod.mk A ⁻¹' univ) ∂μ₀
        ≤ ∫⁻ _A, (1 : ℝ≥0∞) ∂μ₀ := lintegral_mono fun A ↦ by simpa using hσ₁.mass_le A
      _ = μ₀ univ := by simp
      _ = (volume : Measure (Mat 3 2)) (box 3 2 1) := Measure.restrict_apply_univ _
      _ < ⊤ := volume_box_lt_top⟩
  let Rel : Set (Mat 3 2 × Z 3 2) := {p | p.2 ∈ sing p.1 K}
  have hRel : MeasurableSet Rel := measurableSet_rel hK
  have hmRel_compl : m Relᶜ = 0 := by
    rw [hm_apply hRel.compl]
    have hzero : ∀ A : Mat 3 2, σ₁ A (Prod.mk A ⁻¹' Relᶜ) = 0 := by
      intro A
      obtain ⟨F, _, hFsub, hF0⟩ := hσ₁.carrier A
      refine le_antisymm ?_ zero_le
      calc σ₁ A (Prod.mk A ⁻¹' Relᶜ)
          ≤ σ₁ A Fᶜ := measure_mono fun z hz hF ↦ hz (hFsub hF)
        _ = 0 := hF0
    simp_rw [hzero]
    simp
  have hmRel_eq : m Rel = avg σ₁ univ := by
    have h1 : m Rel = m univ := by
      have hadd := measure_add_measure_compl (μ := m) hRel
      rw [hmRel_compl, add_zero] at hadd
      exact hadd
    rw [h1, hm_apply MeasurableSet.univ, avg,
        Measure.bind_apply MeasurableSet.univ σ₁.measurable.aemeasurable]
    rfl
  have hmRel_ne : m Rel ≠ 0 := by
    rw [hmRel_eq]
    intro hzero
    exact h0₁ (Measure.measure_univ_eq_zero.mp hzero)
  obtain ⟨Γ, hΓRel, hΓcomp, hΓlt⟩ :=
    hRel.exists_isCompact_lt_add (measure_ne_top m Rel) hmRel_ne
  have hmΓ_ne : m Γ ≠ 0 := by
    intro hzero
    rw [hzero, zero_add] at hΓlt
    exact lt_irrefl _ hΓlt
  have hΓmeas : MeasurableSet Γ := hΓcomp.isClosed.measurableSet
  let σ' : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2) :=
    ⟨fun A ↦ (σ₁ A).restrict (Prod.mk A ⁻¹' Γ), by
      refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
      have heq : (fun A : Mat 3 2 ↦ ((σ₁ A).restrict (Prod.mk A ⁻¹' Γ)) S) =
          fun A ↦ σ₁ A (Prod.mk A ⁻¹' ((univ ×ˢ S) ∩ Γ)) := by
        funext A
        rw [Measure.restrict_apply hS]
        congr 1
        ext z
        simp
      rw [heq]
      exact measurable_kernel_section hσ₁.mass_le ((MeasurableSet.univ.prod hS).inter hΓmeas)⟩
  have hle : ∀ A, σ' A ≤ σ₁ A := fun A ↦ Measure.restrict_le_self
  have havg_le : avg σ' ≤ avg σ₁ := Measure.le_iff.mpr fun S hS ↦ by
    simp only [avg]
    rw [Measure.bind_apply hS σ'.measurable.aemeasurable,
        Measure.bind_apply hS σ₁.measurable.aemeasurable]
    exact lintegral_mono fun A ↦ hle A S
  have havg'_univ : avg σ' univ = m Γ := by
    rw [avg, Measure.bind_apply MeasurableSet.univ σ'.measurable.aemeasurable, hm_apply hΓmeas]
    refine lintegral_congr fun A ↦ ?_
    change ((σ₁ A).restrict (Prod.mk A ⁻¹' Γ)) univ = σ₁ A (Prod.mk A ⁻¹' Γ)
    exact Measure.restrict_apply_univ _
  refine ⟨σ', C, ?_⟩
  refine
    { compact := hK
      test :=
        { mass_le := fun A ↦ (hle A univ).trans (hσ₁.mass_le A)
          frost := fun A x r hr ↦ (hle A _).trans (hσ₁.frost A x r hr)
          carrier := fun A ↦ by
            obtain ⟨F, hFc, hFsub, hF0⟩ := hσ₁.carrier A
            exact ⟨F, hFc, hFsub, le_antisymm ((hle A Fᶜ).trans hF0.le) zero_le⟩
          chart := fun A hA ↦ by
            change (σ₁ A).restrict _ = 0
            rw [hσ₁.chart A hA, Measure.restrict_zero] }
      ne := by
        intro h0'
        apply hmΓ_ne
        rw [← havg'_univ, h0']
        simp
      source := fun x r hr ↦ (havg_le _).trans (hsrc₁ x r hr)
      base := fun A x r hr ↦ by
        have hPA_meas : Measurable (PA A) :=
          (continuous_PA_joint.comp (continuous_const.prodMk continuous_id)).measurable
        have hmap_le : (σ' A).map (PA A) (Metric.closedBall x r) ≤
            (σ₁ A).map (PA A) (Metric.closedBall x r) := by
          rw [Measure.map_apply hPA_meas Metric.isClosed_closedBall.measurableSet,
              Measure.map_apply hPA_meas Metric.isClosed_closedBall.measurableSet]
          exact hle A _
        exact hmap_le.trans (hbase₁ A x r hr)
      rel := ⟨Γ, hΓcomp, hΓRel, fun A ↦ by
        have hΓA : MeasurableSet (Prod.mk A ⁻¹' Γ) :=
          hΓmeas.preimage (measurable_const.prodMk measurable_id)
        change ((σ₁ A).restrict (Prod.mk A ⁻¹' Γ)) (Prod.mk A ⁻¹' Γ)ᶜ = 0
        rw [Measure.restrict_apply hΓA.compl, compl_inter_self, measure_empty]⟩ }

end KPlane
