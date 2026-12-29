-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs

/-!
# Measurability of the masses at one scale

All events of Section 9.3 are measurable, and the joint measure is additive.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {j l : ℕ} {Θ : Type} [MeasurableSpace Θ] {F : Fib j l Θ}
  {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}

private lemma fm_measurableSet_cube {k m : ℕ} (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube (k := k) (m := m) i q) := by
  rcases q with ⟨q₁, q₂⟩
  have h : cube (k := k) (m := m) i (q₁, q₂) =
      (⋂ a : Fin k, (fun z : Z k m ↦ (2 : ℝ) ^ i * z.1 a) ⁻¹'
        Set.Ico (q₁ a : ℝ) ((q₁ a : ℝ) + 1)) ∩
      (⋂ a : Fin m, (fun z : Z k m ↦ (2 : ℝ) ^ i * z.2 a) ⁻¹'
        Set.Ico (q₂ a : ℝ) ((q₂ a : ℝ) + 1)) := by
    ext z
    simp only [cube, cell, mem_setOf_eq, Prod.mk.injEq, funext_iff, mem_inter_iff,
      mem_iInter, mem_preimage, mem_Ico, Int.floor_eq_iff]
  rw [h]
  refine (MeasurableSet.iInter fun a ↦ ?_).inter (MeasurableSet.iInter fun a ↦ ?_)
  · exact (by fun_prop : Continuous fun z : Z k m ↦ (2 : ℝ) ^ i * z.1 a).measurable
      measurableSet_Ico
  · exact (by fun_prop : Continuous fun z : Z k m ↦ (2 : ℝ) ^ i * z.2 a).measurable
      measurableSet_Ico

private lemma fm_measurableSet_box (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) := by
  have h : box k m b =
      ⋂ i : Fin m, ⋂ j : Fin k, (fun A : Mat k m ↦ A i j) ⁻¹' Set.Icc (-b) b := by
    ext A
    simp only [box, mem_setOf_eq, mem_iInter, mem_preimage, mem_Icc, abs_le]
  rw [h]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have hcoord : Measurable fun A : Mat k m ↦ A i j :=
    ((continuous_apply j).comp (continuous_apply i) :
      Continuous fun A : Fin m → Fin k → ℝ ↦ A i j).measurable
  exact hcoord measurableSet_Icc

private lemma fm_measurable_cm_of {α : Type*} [MeasurableSpace α] {k m : ℕ}
    (μ : α → Measure (Z k m)) (i : ℕ)
    (hμ : ∀ q : (Fin k → ℤ) × (Fin m → ℤ), Measurable fun a ↦ μ a (cube i q)) :
    Measurable fun p : α × Z k m ↦ cm i (μ p.1) p.2 := by
  intro s hs
  have heq : (fun p : α × Z k m ↦ cm i (μ p.1) p.2) ⁻¹' s =
      ⋃ q : (Fin k → ℤ) × (Fin m → ℤ),
        ((fun a ↦ (μ a (cube i q)).toReal) ⁻¹' s) ×ˢ cube i q := by
    ext ⟨a, z⟩
    simp only [mem_preimage, mem_iUnion, mem_prod, cm, measureReal_def]
    exact ⟨fun h ↦ ⟨cell i z, h, rfl⟩, fun ⟨q, hq, hqz⟩ ↦ by rwa [show cell i z = q from hqz]⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦
    ((ENNReal.measurable_toReal.comp (hμ q)) hs).prod (fm_measurableSet_cube i q)

private lemma fm_measurable_section (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    {s : Set ((Θ × Mat l 2) × Z 3 2)} (hs : MeasurableSet s) :
    Measurable fun p : Θ × Mat l 2 ↦ σ (F.join p.1 p.2) (Prod.mk p ⁻¹' s) := by
  let κ : ProbabilityTheory.Kernel (Θ × Mat l 2) (Z 3 2) :=
    σ.comap (fun p : Θ × Mat l 2 ↦ F.join p.1 p.2) hF.join_meas
  haveI : ProbabilityTheory.IsFiniteKernel κ :=
    ⟨⟨1, ENNReal.one_lt_top, fun p ↦ by simpa [κ] using hσ (F.join p.1 p.2)⟩⟩
  simpa [κ] using κ.measurable_kernel_prodMk_left hs

theorem measurable_fib (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) : Measurable (F.fib σ) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have heq : (fun θ : Θ ↦ F.fib σ θ S) = fun θ ↦ ∫⁻ B : Mat l 2, σ (F.join θ B) S := by
    funext θ
    exact Measure.bind_apply hS (σ.measurable.comp (hF.join_cont θ).measurable).aemeasurable
  rw [heq]
  exact ((σ.measurable_coe hS).comp hF.join_meas).lintegral_prod_right'

theorem measurable_cm_fib (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (i : ℕ) :
    Measurable fun p : Θ × Z 3 2 ↦ cm i (F.fib σ p.1) p.2 := by
  refine fm_measurable_cm_of (F.fib σ) i fun q ↦ ?_
  exact (Measure.measurable_coe (fm_measurableSet_cube i q)).comp (measurable_fib hF hσ)

theorem measurable_cm_out (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (i : ℕ) :
    Measurable fun p : Θ × Z l 2 ↦ cm i (F.out σ p.1) p.2 := by
  refine fm_measurable_cm_of (F.out σ) i fun q ↦ ?_
  let s : Set ((Θ × Mat l 2) × Z 3 2) :=
    (fun r : (Θ × Mat l 2) × Z 3 2 ↦ F.quo r.1.1 r.2) ⁻¹' cube i q
  have hs : MeasurableSet s :=
    (hF.quo_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (fm_measurableSet_cube i q)
  have heq : (fun θ : Θ ↦ F.out σ θ (cube i q)) =
      fun θ ↦ ∫⁻ B : Mat l 2, σ (F.join θ B) (Prod.mk (θ, B) ⁻¹' s) := by
    funext θ
    have hqθ : Measurable (F.quo θ) :=
      hF.quo_meas.comp (show Measurable fun z : Z 3 2 ↦ (θ, z) from measurable_const.prodMk measurable_id)
    rw [Fib.out, Measure.map_apply hqθ (fm_measurableSet_cube i q)]
    exact Measure.bind_apply (hqθ (fm_measurableSet_cube i q))
      (σ.measurable.comp (hF.join_cont θ).measurable).aemeasurable
  rw [heq]
  exact (fm_measurable_section hF hσ hs).lintegral_prod_right'

theorem measurable_cm_join (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (i : ℕ) :
    Measurable fun p : (Θ × Mat l 2) × Z 3 2 ↦ cm i (σ (F.join p.1.1 p.1.2)) p.2 := by
  refine fm_measurable_cm_of (fun p : Θ × Mat l 2 ↦ σ (F.join p.1 p.2)) i fun q ↦ ?_
  exact (σ.measurable_coe (fm_measurableSet_cube i q)).comp hF.join_meas

theorem measurable_cm_psi (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (i : ℕ) :
    Measurable fun p : (Θ × Mat l 2) × Z l 2 ↦ cm i (F.psi σ p.1.1 p.1.2) p.2 := by
  refine fm_measurable_cm_of (fun p : Θ × Mat l 2 ↦ F.psi σ p.1 p.2) i fun q ↦ ?_
  let s : Set ((Θ × Mat l 2) × Z 3 2) :=
    (fun r : (Θ × Mat l 2) × Z 3 2 ↦ F.quo r.1.1 r.2) ⁻¹' cube i q
  have hs : MeasurableSet s :=
    (hF.quo_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (fm_measurableSet_cube i q)
  have heq : (fun p : Θ × Mat l 2 ↦ F.psi σ p.1 p.2 (cube i q)) =
      fun p : Θ × Mat l 2 ↦ σ (F.join p.1 p.2) (Prod.mk p ⁻¹' s) := by
    funext p
    have hqp : Measurable (F.quo p.1) :=
      hF.quo_meas.comp (show Measurable fun z : Z 3 2 ↦ (p.1, z) from measurable_const.prodMk measurable_id)
    exact Measure.map_apply hqp (fm_measurableSet_cube i q)
  rw [heq]
  exact fm_measurable_section hF hσ hs

theorem prob_mono {Ev Ev' : Θ → Mat l 2 → Z 3 2 → Prop} (h : ∀ θ B z, Ev θ B z → Ev' θ B z) :
    F.prob σ Ev ≤ F.prob σ Ev' :=
  lintegral_mono fun θ ↦ lintegral_mono fun B ↦ measure_mono fun z hz ↦ h θ B z hz

theorem prob_or (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) {Ev Ev' : Θ → Mat l 2 → Z 3 2 → Prop}
    (h : MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | Ev p.1.1 p.1.2 p.2}) :
    F.prob σ (fun θ B z ↦ Ev θ B z ∨ Ev' θ B z) ≤ F.prob σ Ev + F.prob σ Ev' := by
  let f : Θ × Mat l 2 → ℝ≥0∞ := fun p ↦ σ (F.join p.1 p.2) {z | Ev p.1 p.2 z}
  have hf : Measurable f := fm_measurable_section hF hσ h
  calc F.prob σ (fun θ B z ↦ Ev θ B z ∨ Ev' θ B z)
      ≤ ∫⁻ θ, (∫⁻ B : Mat l 2,
          (f (θ, B) + σ (F.join θ B) {z | Ev' θ B z})) ∂F.dir :=
        lintegral_mono fun θ ↦ lintegral_mono fun B ↦
          measure_union_le {z | Ev θ B z} {z | Ev' θ B z}
    _ = ∫⁻ θ, ((∫⁻ B : Mat l 2, f (θ, B)) +
          ∫⁻ B : Mat l 2, σ (F.join θ B) {z | Ev' θ B z}) ∂F.dir := by
        refine lintegral_congr fun θ ↦ ?_
        have hfθ : Measurable fun B : Mat l 2 ↦ f (θ, B) :=
          hf.comp (show Measurable fun B : Mat l 2 ↦ (θ, B) from measurable_const.prodMk measurable_id)
        exact lintegral_add_left hfθ _
    _ = F.prob σ Ev + F.prob σ Ev' :=
        lintegral_add_left hf.lintegral_prod_right' _

/-- Events that do not involve the free columns only see the integrated tests. -/
theorem prob_eq_fib (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) {Ev : Θ → Z 3 2 → Prop}
    (h : MeasurableSet {p : Θ × Z 3 2 | Ev p.1 p.2}) :
    F.prob σ (fun θ _ z ↦ Ev θ z) = ∫⁻ θ, F.fib σ θ {z | Ev θ z} ∂F.dir := by
  refine lintegral_congr fun θ ↦ ?_
  have hEvθ : MeasurableSet {z : Z 3 2 | Ev θ z} :=
    (show Measurable fun z : Z 3 2 ↦ (θ, z) from measurable_const.prodMk measurable_id) h
  exact (Measure.bind_apply hEvθ
    (σ.measurable.comp (hF.join_cont θ).measurable).aemeasurable).symm

/-- The total mass, and the mass of an event for the point alone. -/
theorem prob_point (hF : IsFib F) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) : ∃ c : ℝ≥0∞, c ≠ 0 ∧
    c ≤ 8 ∧ ∀ S : Set (Z 3 2), MeasurableSet S → F.prob σ (fun _ _ z ↦ z ∈ S) = c * avg σ S := by
  rcases hF.disint with ⟨c, hc0, hc8, hdis⟩
  refine ⟨c, hc0, hc8, fun S hS ↦ ?_⟩
  have hbox : MeasurableSet (box 3 2 1) := fm_measurableSet_box 3 2 1
  have h1 : ∫⁻ A : Mat 3 2, σ A S = ∫⁻ A in box 3 2 1, σ A S := by
    rw [← lintegral_indicator hbox]
    refine lintegral_congr fun A ↦ ?_
    by_cases hA : A ∈ box 3 2 1
    · simp [Set.indicator, hA]
    · simp [Set.indicator, hA, h0 A hA]
  calc F.prob σ (fun _ _ z ↦ z ∈ S)
      = c * ∫⁻ A : Mat 3 2, σ A S := hdis (fun A ↦ σ A S) (σ.measurable_coe hS)
    _ = c * ∫⁻ A in box 3 2 1, σ A S := by rw [h1]
    _ = c * avg σ S := by rw [avg, Measure.bind_apply hS σ.measurable.aemeasurable]

/-- The integrated tests are finite, uniformly over the good directions, and vanish for large slopes. -/
theorem fib_univ_le (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    {θ : Θ} (hθ : θ ∈ F.good) : F.fib σ θ univ ≤ 16 ∧ (F.mat θ ∉ box j (l + 2) 4 → F.fib σ θ = 0) := by
  constructor
  · have hvol : (volume : Measure (Mat l 2)) (box l 2 1) = (((2 ^ l) ^ 2 : ℕ) : ℝ≥0∞) := by
      have hbox : box l 2 1 =
          Set.univ.pi (fun _ : Fin 2 ↦ Set.univ.pi (fun _ : Fin l ↦ Set.Icc (-1 : ℝ) 1)) := by
        ext B
        change (∀ (i : Fin 2) (j : Fin l), |B i j| ≤ 1) ↔
          ∀ i ∈ (Set.univ : Set (Fin 2)), ∀ j ∈ (Set.univ : Set (Fin l)), -1 ≤ B i j ∧ B i j ≤ 1
        exact ⟨fun h i _ j _ ↦ abs_le.mp (h i j),
          fun h i j ↦ abs_le.mpr (h i (mem_univ i) j (mem_univ j))⟩
      rw [hbox]
      change (volume : Measure (Fin 2 → Fin l → ℝ))
        (Set.univ.pi (fun _ : Fin 2 ↦ Set.univ.pi (fun _ : Fin l ↦ Set.Icc (-1 : ℝ) 1))) = _
      have h2 : ENNReal.ofReal ((1 : ℝ) - -1) = (2 : ℝ≥0∞) := by
        rw [show (1 : ℝ) - -1 = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast, Nat.cast_ofNat]
      simp only [volume_pi_pi, Real.volume_Icc, h2, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      push_cast
      rfl
    calc F.fib σ θ univ
        = ∫⁻ B : Mat l 2, σ (F.join θ B) univ :=
          Measure.bind_apply MeasurableSet.univ
            (σ.measurable.comp (hF.join_cont θ).measurable).aemeasurable
      _ ≤ ∫⁻ B : Mat l 2, (box l 2 1).indicator (1 : Mat l 2 → ℝ≥0∞) B := by
          refine lintegral_mono fun B ↦ ?_
          by_cases hB : B ∈ box l 2 1
          · rw [Set.indicator_of_mem hB]
            exact hσ _
          · have hnot : F.join θ B ∉ box 3 2 1 :=
              fun hmem ↦ hB (hF.bounded θ hθ B hmem).2
            simp [Set.indicator, hB, h0 _ hnot]
      _ = (volume : Measure (Mat l 2)) (box l 2 1) :=
          lintegral_indicator_one (fm_measurableSet_box l 2 1)
      _ = (((2 ^ l) ^ 2 : ℕ) : ℝ≥0∞) := hvol
      _ ≤ ((16 : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_le]
          have := hF.dims
          rcases (by omega : l = 1 ∨ l = 2) with hl | hl <;> rw [hl] <;> decide
      _ = 16 := Nat.cast_ofNat
  · intro hmat
    ext S hS
    rw [show F.fib σ θ S = ∫⁻ B : Mat l 2, σ (F.join θ B) S from
      Measure.bind_apply hS (σ.measurable.comp (hF.join_cont θ).measurable).aemeasurable]
    have hzero : ∀ B : Mat l 2, σ (F.join θ B) S = 0 := fun B ↦ by
      have hnot : F.join θ B ∉ box 3 2 1 := fun hmem ↦ hmat (hF.bounded θ hθ B hmem).1
      simp [h0 _ hnot]
    simp [hzero]

end KPlane
