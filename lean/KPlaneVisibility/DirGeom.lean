-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs

/-!
# Several independent directions

Independent directions from a set of positive measure, and the change of variables to the slopes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-- Twice the signed area of a triangle. -/
def tri (w₁ w₂ w₃ : E 2) : ℝ := (w₂ 0 - w₁ 0) * (w₃ 1 - w₁ 1) - (w₂ 1 - w₁ 1) * (w₃ 0 - w₁ 0)

/-! ### Auxiliary measure-preserving equivalences and estimates -/

private lemma continuous_eval_E2 (i : Fin 2) : Continuous (fun x : E 2 ↦ x i) := by
  fun_prop

private lemma mp_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (h : MeasurePreserving e μ ν) :
    MeasurePreserving e.symm ν μ :=
  ⟨e.symm.measurable, by
    rw [← h.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp [Function.comp_def]⟩

private lemma mp_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (h : MeasurePreserving f μ ν)
    {s : Set β} (hs : MeasurableSet s) : μ (f ⁻¹' s) = ν s := by
  rw [← h.map_eq, Measure.map_apply h.measurable hs]

private lemma lintegral_comp_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (h : MeasurePreserving e μ ν)
    (g : β → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ a, g (e a) ∂μ = ∫⁻ b, g b ∂ν := by
  rw [← h.map_eq, lintegral_map hg e.measurable]

private lemma ofReal_sub_le_of_le_add {a b : ℝ} {x : ℝ≥0∞} (hb : 0 ≤ b) (hba : b ≤ a)
    (h : ENNReal.ofReal a ≤ x + ENNReal.ofReal b) : ENNReal.ofReal (a - b) ≤ x := by
  have h1 : ENNReal.ofReal (a - b) + ENNReal.ofReal b = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hba) hb, sub_add_cancel]
  rw [← h1] at h
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h

private lemma sq_sum_le_card_mul_sum_sq_fin {M : ℕ} (a : Fin M → ℝ) :
    (∑ e : Fin M, a e) ^ 2 ≤ (M : ℝ) * ∑ e : Fin M, (a e) ^ 2 := by
  have h : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h' : ∑ i : Fin M, ∑ j : Fin M, (a i - a j) ^ 2 =
      2 * ((M : ℝ) * ∑ i : Fin M, (a i) ^ 2 - (∑ i : Fin M, a i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  linarith

private def e2EquivPi : E 2 ≃ᵐ (Fin 2 → ℝ) where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp 2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (continuous_pi fun i ↦ continuous_eval_E2 i).measurable
  measurable_invFun := (PiLp.continuous_toLp 2 _).measurable

private lemma mp_e2EquivPi :
    MeasurePreserving (e2EquivPi : E 2 → (Fin 2 → ℝ)) volume volume := by
  change MeasurePreserving (WithLp.ofLp : E 2 → (Fin 2 → ℝ)) volume volume
  apply PiLp.volume_preserving_ofLp

private def eFin2 {α : Type*} [MeasurableSpace α] : (Fin 2 → α) ≃ᵐ α × α where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by ext i; fin_cases i <;> simp
  right_inv p := Prod.ext rfl rfl
  measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · simpa using measurable_fst
    · simpa using measurable_snd

private lemma mp_eFin2_symm {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (eFin2 (α := α)).symm (μ.prod μ) (Measure.pi fun _ : Fin 2 ↦ μ) := by
  refine ⟨eFin2.symm.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply eFin2.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (eFin2 (α := α)).symm ⁻¹' (Set.univ.pi s) = s 0 ×ˢ s 1 := by
    ext ⟨a, b⟩
    change (∀ i : Fin 2, i ∈ Set.univ → (![a, b] : Fin 2 → α) i ∈ s i) ↔ a ∈ s 0 ∧ b ∈ s 1
    constructor
    · intro h
      exact ⟨by simpa using h 0 (Set.mem_univ 0), by simpa using h 1 (Set.mem_univ 1)⟩
    · rintro ⟨h0, h1⟩ i _
      fin_cases i
      · simpa using h0
      · simpa using h1
  rw [hpre, Measure.prod_prod, Fin.prod_univ_two]

private lemma mp_eFin2 {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (eFin2 (α := α)) (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) :=
  mp_symm eFin2.symm (mp_eFin2_symm μ)

private def eFin3 : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := by ext i; fin_cases i <;> simp
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl
  measurable_toFun :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · simpa using measurable_fst
    · simpa [Function.comp_def] using
        (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).comp
          (measurable_snd : Measurable (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ))
    · simpa [Function.comp_def] using
        (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).comp
          (measurable_snd : Measurable (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ))

private lemma mp_eFin3_symm :
    MeasurePreserving eFin3.symm
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
      (volume : Measure (Fin 3 → ℝ)) := by
  refine ⟨eFin3.symm.measurable, ?_⟩
  change Measure.map eFin3.symm ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) =
    Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply eFin3.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : eFin3.symm ⁻¹' (Set.univ.pi s) = s 0 ×ˢ (s 1 ×ˢ s 2) := by
    ext ⟨a, b, c⟩
    change (∀ i : Fin 3, i ∈ Set.univ → (![a, b, c] : Fin 3 → ℝ) i ∈ s i) ↔
      a ∈ s 0 ∧ b ∈ s 1 ∧ c ∈ s 2
    constructor
    · intro h
      exact ⟨by simpa using h 0 (Set.mem_univ 0),
             by simpa using h 1 (Set.mem_univ 1),
             by simpa using h 2 (Set.mem_univ 2)⟩
    · rintro ⟨h0, h1, h2⟩ i _
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]

private lemma mp_eFin3 :
    MeasurePreserving eFin3
      (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
  mp_symm eFin3.symm mp_eFin3_symm

private def e2EquivProd : E 2 ≃ᵐ ℝ × ℝ := e2EquivPi.trans eFin2

private lemma e2EquivProd_apply (w : E 2) : e2EquivProd w = (w 0, w 1) := rfl

private lemma e2EquivProd_symm_apply (p : ℝ × ℝ) :
    e2EquivProd.symm p = WithLp.toLp 2 ![p.1, p.2] := rfl

private lemma mp_e2EquivProd :
    MeasurePreserving (e2EquivProd : E 2 → ℝ × ℝ) volume (volume.prod volume) :=
  (mp_eFin2 (volume : Measure ℝ)).comp mp_e2EquivPi

private lemma volume_wbox2 : (volume : Measure (E 2)) (wbox 2) = 4 := by
  have hpre : wbox 2 = e2EquivProd ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    ext w
    simp only [wbox, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      e2EquivProd_apply]
    constructor
    · intro h
      exact ⟨abs_le.mp (h 0), abs_le.mp (h 1)⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact abs_le.mpr h0
      · exact abs_le.mpr h1
  rw [hpre, mp_preimage mp_e2EquivProd (measurableSet_Icc.prod measurableSet_Icc),
    Measure.prod_prod, Real.volume_Icc]
  have h2 : ENNReal.ofReal ((1 : ℝ) - -1) = 2 := by
    rw [show (1 : ℝ) - -1 = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    norm_num
  rw [h2]
  norm_num

private lemma volume_sheared_strip (g : ℝ → ℝ) (hg : Measurable g) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((volume : Measure ℝ).prod volume)
        {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1 ∧ |p.2 - g p.1| < τ} ≤
      ENNReal.ofReal (4 * τ) := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1 ∧ |p.2 - g p.1| < τ} :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_Iio.preimage
        (continuous_abs.measurable.comp (measurable_snd.sub (hg.comp measurable_fst))))
  rw [Measure.prod_apply hmeas]
  have hle : ∀ x : ℝ,
      volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1 ∧ |p.2 - g p.1| < τ}) ≤
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (2 * τ)) x := by
    intro x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_apply, if_pos hx]
      have hsub : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1 ∧ |p.2 - g p.1| < τ} ⊆
          Ioo (g x - τ) (g x + τ) := by
        intro y hy
        simp only [Set.mem_preimage, Set.mem_setOf_eq] at hy
        have habs := abs_lt.mp hy.2
        exact ⟨by linarith, by linarith⟩
      calc volume _ ≤ volume (Ioo (g x - τ) (g x + τ)) := measure_mono hsub
        _ = ENNReal.ofReal ((g x + τ) - (g x - τ)) := Real.volume_Ioo
        _ = ENNReal.ofReal (2 * τ) := by congr 1; ring
    · rw [Set.indicator_apply, if_neg hx]
      have hemp : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1 ∧ |p.2 - g p.1| < τ} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hx h.1
      rw [hemp, measure_empty]
  calc ∫⁻ x, volume (Prod.mk x ⁻¹' _)
      ≤ ∫⁻ x, (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (2 * τ)) x := lintegral_mono hle
    _ = ENNReal.ofReal (2 * τ) * volume (Icc (-1 : ℝ) 1) :=
        lintegral_indicator_const measurableSet_Icc _
    _ = ENNReal.ofReal (2 * τ) * ENNReal.ofReal ((1 : ℝ) - -1) := by rw [Real.volume_Icc]
    _ = ENNReal.ofReal (4 * τ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma volume_sheared_strip_swap (g : ℝ → ℝ) (hg : Measurable g) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((volume : Measure ℝ).prod volume)
        {p : ℝ × ℝ | p.2 ∈ Icc (-1 : ℝ) 1 ∧ |p.1 - g p.2| < τ} ≤
      ENNReal.ofReal (4 * τ) := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1 ∧ |p.2 - g p.1| < τ} :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_Iio.preimage
        (continuous_abs.measurable.comp (measurable_snd.sub (hg.comp measurable_fst))))
  have hpre : {p : ℝ × ℝ | p.2 ∈ Icc (-1 : ℝ) 1 ∧ |p.1 - g p.2| < τ} =
      Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1 ∧ |p.2 - g p.1| < τ} := rfl
  rw [hpre, mp_preimage Measure.measurePreserving_swap hmeas]
  exact volume_sheared_strip g hg hτ

private lemma lintegral_E2_eq_iter (g : E 2 → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ v : E 2, g v = ∫⁻ a : ℝ, ∫⁻ b : ℝ, g (WithLp.toLp 2 ![a, b]) := by
  have hgm : Measurable fun p : ℝ × ℝ ↦ g (e2EquivProd.symm p) :=
    hg.comp e2EquivProd.symm.measurable
  have h1 : ∫⁻ v : E 2, g v = ∫⁻ p : ℝ × ℝ, g (e2EquivProd.symm p) ∂(volume.prod volume) := by
    have := lintegral_comp_equiv mp_e2EquivProd (fun p ↦ g (e2EquivProd.symm p)) hgm
    simpa using this
  rw [h1, lintegral_prod _ hgm.aemeasurable]
  rfl

private lemma lintegral_fin3_eq_iter (g : (Fin 3 → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ r : Fin 3 → ℝ, g r = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, g ![a, b, c] := by
  have hgm : Measurable fun p : ℝ × ℝ × ℝ ↦ g (eFin3.symm p) :=
    hg.comp eFin3.symm.measurable
  have h1 : ∫⁻ r : Fin 3 → ℝ, g r =
      ∫⁻ p : ℝ × ℝ × ℝ, g (eFin3.symm p) ∂(volume.prod (volume.prod volume)) := by
    have := lintegral_comp_equiv mp_eFin3 (fun p ↦ g (eFin3.symm p)) hgm
    simpa using this
  rw [h1, lintegral_prod _ hgm.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  have ha : Measurable (fun q : ℝ × ℝ ↦ g (eFin3.symm (a, q))) :=
    hgm.comp ((measurable_const : Measurable fun _ : ℝ × ℝ ↦ a).prodMk measurable_id)
  rw [lintegral_prod _ ha.aemeasurable]
  rfl

private lemma map_toLin'_volume {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    (volume : Measure (Fin n → ℝ)).map (Matrix.toLin' M) =
      ENNReal.ofReal |M.det|⁻¹ • volume := by
  ext s hs
  rw [Measure.map_apply (Matrix.toLin' M).continuous_of_finiteDimensional.measurable hs,
    Measure.smul_apply, smul_eq_mul]
  have hdet : LinearMap.det (Matrix.toLin' M) = M.det := by simp
  have h := Measure.addHaar_preimage_linearMap (volume : Measure (Fin n → ℝ))
    (hdet.symm ▸ hM) s
  simpa [hdet, abs_inv] using h

private lemma lintegral_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (h : (Fin n → ℝ) → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ x : Fin n → ℝ, h (M.mulVec x) = ENNReal.ofReal |M.det|⁻¹ * ∫⁻ y : Fin n → ℝ, h y := by
  have hmap := map_toLin'_volume M hM
  have h1 : ∫⁻ y, h y ∂((volume : Measure (Fin n → ℝ)).map (Matrix.toLin' M)) =
      ∫⁻ x, h (M.mulVec x) := by
    rw [lintegral_map hh (Matrix.toLin' M).continuous_of_finiteDimensional.measurable]
    refine lintegral_congr fun x ↦ by rw [Matrix.toLin'_apply]
  rw [← h1, hmap, lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_transpose_3x2 (f : E 2 → E 2 → E 2 → ℝ≥0∞)
    (hf : Measurable fun p : E 2 × E 2 × E 2 ↦ f p.1 p.2.1 p.2.2) :
    ∫⁻ r₀ : Fin 3 → ℝ, ∫⁻ r₁ : Fin 3 → ℝ,
        f (WithLp.toLp 2 ![r₀ 0, r₁ 0]) (WithLp.toLp 2 ![r₀ 1, r₁ 1])
          (WithLp.toLp 2 ![r₀ 2, r₁ 2]) =
      ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2, ∫⁻ v₃ : E 2, f v₁ v₂ v₃ := by
  let F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ≥0∞ := fun x₀ y₀ z₀ x₁ y₁ z₁ ↦
    f (WithLp.toLp 2 ![x₀, x₁]) (WithLp.toLp 2 ![y₀, y₁]) (WithLp.toLp 2 ![z₀, z₁])
  have hF : ∀ {α : Type} [MeasurableSpace α]
      {x₀ y₀ z₀ x₁ y₁ z₁ : α → ℝ},
      Measurable x₀ → Measurable y₀ → Measurable z₀ →
      Measurable x₁ → Measurable y₁ → Measurable z₁ →
      Measurable fun a ↦ F (x₀ a) (y₀ a) (z₀ a) (x₁ a) (y₁ a) (z₁ a) := by
    intro α _ x₀ y₀ z₀ x₁ y₁ z₁ hx₀ hy₀ hz₀ hx₁ hy₁ hz₁
    exact hf.comp ((e2EquivProd.symm.measurable.comp (hx₀.prodMk hx₁)).prodMk
      ((e2EquivProd.symm.measurable.comp (hy₀.prodMk hy₁)).prodMk
        (e2EquivProd.symm.measurable.comp (hz₀.prodMk hz₁))))
  have hL1 : ∀ r₀ : Fin 3 → ℝ,
      ∫⁻ r₁ : Fin 3 → ℝ, F (r₀ 0) (r₀ 1) (r₀ 2) (r₁ 0) (r₁ 1) (r₁ 2) =
        ∫⁻ x₁ : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ z₁ : ℝ, F (r₀ 0) (r₀ 1) (r₀ 2) x₁ y₁ z₁ := by
    intro r₀
    have hm : Measurable fun r₁ : Fin 3 → ℝ ↦ F (r₀ 0) (r₀ 1) (r₀ 2) (r₁ 0) (r₁ 1) (r₁ 2) :=
      hF measurable_const measurable_const measurable_const
        (measurable_pi_apply 0) (measurable_pi_apply 1) (measurable_pi_apply 2)
    simpa using lintegral_fin3_eq_iter _ hm
  have hL2 : ∫⁻ r₀ : Fin 3 → ℝ, ∫⁻ r₁ : Fin 3 → ℝ,
        F (r₀ 0) (r₀ 1) (r₀ 2) (r₁ 0) (r₁ 1) (r₁ 2) =
      ∫⁻ x₀ : ℝ, ∫⁻ y₀ : ℝ, ∫⁻ z₀ : ℝ, ∫⁻ x₁ : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ z₁ : ℝ,
        F x₀ y₀ z₀ x₁ y₁ z₁ := by
    simp_rw [hL1]
    have hm0 : Measurable fun p : (((Fin 3 → ℝ) × ℝ) × ℝ) × ℝ ↦
        F (p.1.1.1 0) (p.1.1.1 1) (p.1.1.1 2) p.1.1.2 p.1.2 p.2 :=
      hF ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        ((measurable_pi_apply 1).comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        ((measurable_pi_apply 2).comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        (measurable_snd.comp (measurable_fst.comp measurable_fst))
        (measurable_snd.comp measurable_fst) measurable_snd
    have hm1 : Measurable fun p : ((Fin 3 → ℝ) × ℝ) × ℝ ↦
        ∫⁻ z₁ : ℝ, F (p.1.1 0) (p.1.1 1) (p.1.1 2) p.1.2 p.2 z₁ :=
      hm0.lintegral_prod_right'
    have hm2 : Measurable fun p : (Fin 3 → ℝ) × ℝ ↦
        ∫⁻ y₁ : ℝ, ∫⁻ z₁ : ℝ, F (p.1 0) (p.1 1) (p.1 2) p.2 y₁ z₁ :=
      hm1.lintegral_prod_right'
    have hm : Measurable fun r₀ : Fin 3 → ℝ ↦
        ∫⁻ x₁ : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ z₁ : ℝ, F (r₀ 0) (r₀ 1) (r₀ 2) x₁ y₁ z₁ :=
      hm2.lintegral_prod_right'
    simpa using lintegral_fin3_eq_iter _ hm
  have h12_3 : Measurable fun p : (E 2 × E 2) × E 2 ↦ f p.1.1 p.1.2 p.2 :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h12 : Measurable fun p : E 2 × E 2 ↦ ∫⁻ v₃ : E 2, f p.1 p.2 v₃ :=
    h12_3.lintegral_prod_right'
  have h1 : Measurable fun v₁ : E 2 ↦ ∫⁻ v₂ : E 2, ∫⁻ v₃ : E 2, f v₁ v₂ v₃ :=
    h12.lintegral_prod_right'
  have hR : ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2, ∫⁻ v₃ : E 2, f v₁ v₂ v₃ =
      ∫⁻ x₀ : ℝ, ∫⁻ x₁ : ℝ, ∫⁻ y₀ : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ z₀ : ℝ, ∫⁻ z₁ : ℝ,
        F x₀ y₀ z₀ x₁ y₁ z₁ := by
    rw [lintegral_E2_eq_iter _ h1]
    refine lintegral_congr fun x₀ ↦ lintegral_congr fun x₁ ↦ ?_
    have h12' : Measurable fun v₂ : E 2 ↦ ∫⁻ v₃ : E 2, f (WithLp.toLp 2 ![x₀, x₁]) v₂ v₃ :=
      h12.comp ((measurable_const : Measurable fun _ : E 2 ↦ WithLp.toLp 2 ![x₀, x₁]).prodMk
        measurable_id)
    rw [lintegral_E2_eq_iter _ h12']
    refine lintegral_congr fun y₀ ↦ lintegral_congr fun y₁ ↦ ?_
    have h123' : Measurable fun v₃ : E 2 ↦
        f (WithLp.toLp 2 ![x₀, x₁]) (WithLp.toLp 2 ![y₀, y₁]) v₃ :=
      h12_3.comp
        ((measurable_const : Measurable fun _ : E 2 ↦
          (WithLp.toLp 2 ![x₀, x₁], WithLp.toLp 2 ![y₀, y₁])).prodMk measurable_id)
    rw [lintegral_E2_eq_iter _ h123']
  change (∫⁻ r₀ : Fin 3 → ℝ, ∫⁻ r₁ : Fin 3 → ℝ,
      F (r₀ 0) (r₀ 1) (r₀ 2) (r₁ 0) (r₁ 1) (r₁ 2)) = _
  rw [hL2, hR]
  refine lintegral_congr fun x₀ ↦ ?_
  have hswap1 : ∀ y₀ : ℝ,
      ∫⁻ z₀ : ℝ, ∫⁻ x₁ : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ z₁ : ℝ, F x₀ y₀ z₀ x₁ y₁ z₁ =
        ∫⁻ x₁ : ℝ, ∫⁻ z₀ : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ z₁ : ℝ, F x₀ y₀ z₀ x₁ y₁ z₁ := by
    intro y₀
    have hm0 : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
        F x₀ y₀ p.1.1.1 p.1.1.2 p.1.2 p.2 :=
      hF measurable_const measurable_const
        (measurable_fst.comp (measurable_fst.comp measurable_fst))
        (measurable_snd.comp (measurable_fst.comp measurable_fst))
        (measurable_snd.comp measurable_fst) measurable_snd
    exact lintegral_lintegral_swap hm0.lintegral_prod_right'.lintegral_prod_right'.aemeasurable
  simp_rw [hswap1]
  have hswap2 :
      ∫⁻ y₀ : ℝ, ∫⁻ x₁ : ℝ, ∫⁻ z₀ : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ z₁ : ℝ, F x₀ y₀ z₀ x₁ y₁ z₁ =
        ∫⁻ x₁ : ℝ, ∫⁻ y₀ : ℝ, ∫⁻ z₀ : ℝ, ∫⁻ y₁ : ℝ, ∫⁻ z₁ : ℝ, F x₀ y₀ z₀ x₁ y₁ z₁ := by
    have hm0 : Measurable fun p : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ ↦
        F x₀ p.1.1.1.1 p.1.1.2 p.1.1.1.2 p.1.2 p.2 :=
      hF measurable_const
        (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        (measurable_snd.comp (measurable_fst.comp measurable_fst))
        (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        (measurable_snd.comp measurable_fst) measurable_snd
    exact lintegral_lintegral_swap
      hm0.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'.aemeasurable
  rw [hswap2]
  refine lintegral_congr fun x₁ ↦ lintegral_congr fun y₀ ↦ ?_
  have hm0 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ F x₀ y₀ p.1.1 x₁ p.1.2 p.2 :=
    hF measurable_const measurable_const
      (measurable_fst.comp measurable_fst) measurable_const
      (measurable_snd.comp measurable_fst) measurable_snd
  exact lintegral_lintegral_swap hm0.lintegral_prod_right'.aemeasurable

private lemma lintegral_mat32_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0)
    (f : E 2 → E 2 → E 2 → ℝ≥0∞) (hf : Measurable fun p : E 2 × E 2 × E 2 ↦ f p.1 p.2.1 p.2.2) :
    ∫⁻ A : Mat 3 2,
        f (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 0)
          (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 1)
          (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 2) =
      ENNReal.ofReal (|M.det|⁻¹ ^ 2) * ∫⁻ v₁, ∫⁻ v₂, ∫⁻ v₃, f v₁ v₂ v₃ := by
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ≥0∞ := fun r₀ r₁ ↦
    f (WithLp.toLp 2 ![r₀ 0, r₁ 0]) (WithLp.toLp 2 ![r₀ 1, r₁ 1]) (WithLp.toLp 2 ![r₀ 2, r₁ 2])
  have hg : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ g p.1 p.2 := by
    have mk : ∀ k : Fin 3, Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        WithLp.toLp 2 ![p.1 k, p.2 k] := fun k ↦ by
      have h1 : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 k := by
        simpa [Function.comp_def] using
          (measurable_pi_apply k).comp
            (measurable_fst : Measurable (Prod.fst : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ))
      have h2 : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 k := by
        simpa [Function.comp_def] using
          (measurable_pi_apply k).comp
            (measurable_snd : Measurable (Prod.snd : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ))
      simpa [Function.comp_def, e2EquivProd_symm_apply] using
        e2EquivProd.symm.measurable.comp (h1.prodMk h2)
    exact hf.comp ((mk 0).prodMk ((mk 1).prodMk (mk 2)))
  have hM_meas : Measurable (fun x : Fin 3 → ℝ ↦ M.mulVec x) :=
    (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  have hA : ∀ A : Mat 3 2,
      f (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 0)
        (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 1)
        (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 2) =
      g (M.mulVec (A 0)) (M.mulVec (A 1)) := by
    intro A
    have h0 : (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 0) =
        WithLp.toLp 2 ![M.mulVec (A 0) 0, M.mulVec (A 1) 0] := by
      ext i; fin_cases i <;> rfl
    have h1 : (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 1) =
        WithLp.toLp 2 ![M.mulVec (A 0) 1, M.mulVec (A 1) 1] := by
      ext i; fin_cases i <;> rfl
    have h2 : (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 2) =
        WithLp.toLp 2 ![M.mulVec (A 0) 2, M.mulVec (A 1) 2] := by
      ext i; fin_cases i <;> rfl
    rw [h0, h1, h2]
  simp_rw [hA]
  have hgm : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ g (M.mulVec p.1) (M.mulVec p.2) :=
    hg.comp ((hM_meas.comp measurable_fst).prodMk (hM_meas.comp measurable_snd))
  have hstep1 : ∫⁻ A : Mat 3 2, g (M.mulVec (A 0)) (M.mulVec (A 1)) =
      ∫⁻ r₀ : Fin 3 → ℝ, ∫⁻ r₁ : Fin 3 → ℝ, g (M.mulVec r₀) (M.mulVec r₁) := by
    have hmp : (∫⁻ A : Mat 3 2, g (M.mulVec (A 0)) (M.mulVec (A 1))) =
        ∫⁻ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), g (M.mulVec p.1) (M.mulVec p.2)
          ∂(volume.prod volume) :=
      lintegral_comp_equiv (mp_eFin2 (volume : Measure (Fin 3 → ℝ)))
        (fun p ↦ g (M.mulVec p.1) (M.mulVec p.2)) hgm
    rw [hmp, lintegral_prod _ hgm.aemeasurable]
  rw [hstep1]
  have hinner : ∀ r₀ : Fin 3 → ℝ,
      ∫⁻ r₁ : Fin 3 → ℝ, g (M.mulVec r₀) (M.mulVec r₁) =
        ENNReal.ofReal |M.det|⁻¹ * ∫⁻ r₁ : Fin 3 → ℝ, g (M.mulVec r₀) r₁ := fun r₀ ↦ by
    have hr₁ : Measurable fun r₁ : Fin 3 → ℝ ↦ g (M.mulVec r₀) r₁ :=
      hg.comp ((measurable_const : Measurable fun _ : Fin 3 → ℝ ↦ M.mulVec r₀).prodMk
        measurable_id)
    exact lintegral_mulVec M hM _ hr₁
  simp_rw [hinner]
  have houter : Measurable fun r₀ : Fin 3 → ℝ ↦ ∫⁻ r₁ : Fin 3 → ℝ, g r₀ r₁ :=
    hg.lintegral_prod_right'
  have houterM : Measurable fun r₀ : Fin 3 → ℝ ↦ ∫⁻ r₁ : Fin 3 → ℝ, g (M.mulVec r₀) r₁ :=
    houter.comp hM_meas
  rw [lintegral_const_mul _ houterM,
    lintegral_mulVec M hM (fun r₀ ↦ ∫⁻ r₁ : Fin 3 → ℝ, g r₀ r₁) houter,
    ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)), ← sq]
  exact congrArg (ENNReal.ofReal (|M.det|⁻¹ ^ 2) * ·) (lintegral_transpose_3x2 f hf)

/-! ### Main theorems -/

/-- Three points of a planar set of measure `p` span area `c p^{3/2}` with probability `c p³`. -/
theorem three_points : ∃ c : ℝ, 0 < c ∧ ∀ S : Set (E 2), MeasurableSet S → S ⊆ wbox 2 →
    ENNReal.ofReal (c * (volume.real S) ^ 3) ≤
      (volume : Measure (E 2)).prod ((volume : Measure (E 2)).prod volume)
        {t | t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
          c * (volume.real S) ^ (3 / 2 : ℝ) ≤ |tri t.1 t.2.1 t.2.2|} := by
  refine ⟨1 / 96, by norm_num, fun S hS hSw ↦ ?_⟩
  set p : ℝ := volume.real S
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hS_le : volume S ≤ 4 := (measure_mono hSw).trans volume_wbox2.le
  have hS_ne_top : volume S ≠ ⊤ := ne_top_of_le_ne_top (by simp) hS_le
  have hS_eq : volume S = ENNReal.ofReal p := (ENNReal.ofReal_toReal hS_ne_top).symm
  by_cases hp : p = 0
  · simp [hp]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  set ρ : ℝ := √p / 4
  set τ : ℝ := p / 24
  have hρ_pos : 0 < ρ := by positivity
  have hτ_pos : 0 < τ := by positivity
  have hρτ : ρ * τ = (1 / 96 : ℝ) * p ^ (3 / 2 : ℝ) := by
    have hp32 : p ^ (3 / 2 : ℝ) = p * √p := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hp32]
    dsimp only [ρ, τ]
    ring
  let B₁ (w₁ : E 2) : Set (E 2) := {w₂ | |w₂ 0 - w₁ 0| < ρ ∧ |w₂ 1 - w₁ 1| < ρ}
  have hB₁_eq : ∀ w₁ : E 2,
      B₁ w₁ = e2EquivProd ⁻¹' (Ioo (w₁ 0 - ρ) (w₁ 0 + ρ) ×ˢ Ioo (w₁ 1 - ρ) (w₁ 1 + ρ)) := by
    intro w₁; ext w₂
    simp only [B₁, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo,
      e2EquivProd_apply, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hB₁_meas : ∀ w₁ : E 2, MeasurableSet (B₁ w₁) := fun w₁ ↦ by
    rw [hB₁_eq w₁]
    exact (measurableSet_Ioo.prod measurableSet_Ioo).preimage e2EquivProd.measurable
  have hB₁_vol : ∀ w₁ : E 2, volume (B₁ w₁) = ENNReal.ofReal (p / 4) := by
    intro w₁
    rw [hB₁_eq w₁, mp_preimage mp_e2EquivProd (measurableSet_Ioo.prod measurableSet_Ioo),
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      show (w₁ 0 + ρ) - (w₁ 0 - ρ) = 2 * ρ by ring,
      show (w₁ 1 + ρ) - (w₁ 1 - ρ) = 2 * ρ by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq : (√p) ^ 2 = p := Real.sq_sqrt hp0
    dsimp only [ρ]
    nlinarith
  let Bad (w₁ w₂ : E 2) : Set (E 2) := {w₃ | w₃ ∈ wbox 2 ∧ |tri w₁ w₂ w₃| < ρ * τ}
  have hBad_le : ∀ w₁ w₂ : E 2, w₂ ∉ B₁ w₁ → volume (Bad w₁ w₂) ≤ ENNReal.ofReal (p / 4) := by
    intro w₁ w₂ hw₂
    have hor : ρ ≤ |w₂ 0 - w₁ 0| ∨ ρ ≤ |w₂ 1 - w₁ 1| := by
      by_contra h
      push_neg at h
      exact hw₂ h
    have h4τ : ENNReal.ofReal (4 * τ) ≤ ENNReal.ofReal (p / 4) :=
      ENNReal.ofReal_le_ofReal (by dsimp only [τ]; linarith)
    rcases hor with hu₀ | hu₁
    · set u₀ : ℝ := w₂ 0 - w₁ 0
      set u₁ : ℝ := w₂ 1 - w₁ 1
      have hu₀_pos : 0 < |u₀| := lt_of_lt_of_le hρ_pos hu₀
      have hu₀_ne : u₀ ≠ 0 := abs_pos.mp hu₀_pos
      let g : ℝ → ℝ := fun x ↦ w₁ 1 + (u₁ / u₀) * (x - w₁ 0)
      have hg_meas : Measurable g := (by fun_prop : Continuous g).measurable
      have hsub : Bad w₁ w₂ ⊆
          e2EquivProd ⁻¹' {q : ℝ × ℝ | q.1 ∈ Icc (-1 : ℝ) 1 ∧ |q.2 - g q.1| < τ} := by
        intro w₃ hw₃
        simp only [Set.mem_preimage, Set.mem_setOf_eq, e2EquivProd_apply]
        refine ⟨abs_le.mp (hw₃.1 0), ?_⟩
        have htri_eq : tri w₁ w₂ w₃ = u₀ * (w₃ 1 - g (w₃ 0)) := by
          have h1 : u₀ * (u₁ / u₀) = u₁ := by
            rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hu₀_ne, mul_one]
          change u₀ * (w₃ 1 - w₁ 1) - u₁ * (w₃ 0 - w₁ 0) =
            u₀ * (w₃ 1 - (w₁ 1 + u₁ / u₀ * (w₃ 0 - w₁ 0)))
          calc u₀ * (w₃ 1 - w₁ 1) - u₁ * (w₃ 0 - w₁ 0)
              = u₀ * (w₃ 1 - w₁ 1) - u₀ * (u₁ / u₀) * (w₃ 0 - w₁ 0) := by rw [h1]
            _ = u₀ * (w₃ 1 - (w₁ 1 + u₁ / u₀ * (w₃ 0 - w₁ 0))) := by ring
        have hlt : |u₀| * |w₃ 1 - g (w₃ 0)| < |u₀| * τ := by
          rw [← abs_mul, ← htri_eq]
          exact lt_of_lt_of_le hw₃.2 (mul_le_mul_of_nonneg_right hu₀ hτ_pos.le)
        exact lt_of_mul_lt_mul_left hlt (abs_nonneg u₀)
      have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Icc (-1 : ℝ) 1 ∧ |q.2 - g q.1| < τ} :=
        (measurableSet_Icc.preimage measurable_fst).inter
          (measurableSet_Iio.preimage
            (continuous_abs.measurable.comp (measurable_snd.sub (hg_meas.comp measurable_fst))))
      calc volume (Bad w₁ w₂)
          ≤ volume (e2EquivProd ⁻¹' {q : ℝ × ℝ | q.1 ∈ Icc (-1 : ℝ) 1 ∧ |q.2 - g q.1| < τ}) :=
            measure_mono hsub
        _ = (volume.prod volume) {q : ℝ × ℝ | q.1 ∈ Icc (-1 : ℝ) 1 ∧ |q.2 - g q.1| < τ} :=
            mp_preimage mp_e2EquivProd hmeas
        _ ≤ ENNReal.ofReal (4 * τ) := volume_sheared_strip g hg_meas hτ_pos.le
        _ ≤ ENNReal.ofReal (p / 4) := h4τ
    · set u₀ : ℝ := w₂ 0 - w₁ 0
      set u₁ : ℝ := w₂ 1 - w₁ 1
      have hu₁_pos : 0 < |u₁| := lt_of_lt_of_le hρ_pos hu₁
      have hu₁_ne : u₁ ≠ 0 := abs_pos.mp hu₁_pos
      let g : ℝ → ℝ := fun y ↦ w₁ 0 + (u₀ / u₁) * (y - w₁ 1)
      have hg_meas : Measurable g := (by fun_prop : Continuous g).measurable
      have hsub : Bad w₁ w₂ ⊆
          e2EquivProd ⁻¹' {q : ℝ × ℝ | q.2 ∈ Icc (-1 : ℝ) 1 ∧ |q.1 - g q.2| < τ} := by
        intro w₃ hw₃
        simp only [Set.mem_preimage, Set.mem_setOf_eq, e2EquivProd_apply]
        refine ⟨abs_le.mp (hw₃.1 1), ?_⟩
        have htri_eq : tri w₁ w₂ w₃ = -(u₁ * (w₃ 0 - g (w₃ 1))) := by
          have h1 : u₁ * (u₀ / u₁) = u₀ := by
            rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hu₁_ne, mul_one]
          change u₀ * (w₃ 1 - w₁ 1) - u₁ * (w₃ 0 - w₁ 0) =
            -(u₁ * (w₃ 0 - (w₁ 0 + u₀ / u₁ * (w₃ 1 - w₁ 1))))
          calc u₀ * (w₃ 1 - w₁ 1) - u₁ * (w₃ 0 - w₁ 0)
              = u₁ * (u₀ / u₁) * (w₃ 1 - w₁ 1) - u₁ * (w₃ 0 - w₁ 0) := by rw [h1]
            _ = -(u₁ * (w₃ 0 - (w₁ 0 + u₀ / u₁ * (w₃ 1 - w₁ 1)))) := by ring
        have hlt : |u₁| * |w₃ 0 - g (w₃ 1)| < |u₁| * τ := by
          rw [← abs_mul, ← abs_neg, ← htri_eq]
          exact lt_of_lt_of_le hw₃.2 (mul_le_mul_of_nonneg_right hu₁ hτ_pos.le)
        exact lt_of_mul_lt_mul_left hlt (abs_nonneg u₁)
      have hmeas : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Icc (-1 : ℝ) 1 ∧ |q.1 - g q.2| < τ} :=
        (measurableSet_Icc.preimage measurable_snd).inter
          (measurableSet_Iio.preimage
            (continuous_abs.measurable.comp (measurable_fst.sub (hg_meas.comp measurable_snd))))
      calc volume (Bad w₁ w₂)
          ≤ volume (e2EquivProd ⁻¹' {q : ℝ × ℝ | q.2 ∈ Icc (-1 : ℝ) 1 ∧ |q.1 - g q.2| < τ}) :=
            measure_mono hsub
        _ = (volume.prod volume) {q : ℝ × ℝ | q.2 ∈ Icc (-1 : ℝ) 1 ∧ |q.1 - g q.2| < τ} :=
            mp_preimage mp_e2EquivProd hmeas
        _ ≤ ENNReal.ofReal (4 * τ) := volume_sheared_strip_swap g hg_meas hτ_pos.le
        _ ≤ ENNReal.ofReal (p / 4) := h4τ
  let G : Set (E 2 × E 2 × E 2) :=
    {t | t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧
      (1 / 96 : ℝ) * p ^ (3 / 2 : ℝ) ≤ |tri t.1 t.2.1 t.2.2|}
  have htri_cont : Continuous fun t : E 2 × E 2 × E 2 ↦ |tri t.1 t.2.1 t.2.2| := by
    unfold tri
    fun_prop
  have hG_meas : MeasurableSet G :=
    (hS.preimage measurable_fst).inter
      ((hS.preimage (measurable_fst.comp measurable_snd)).inter
        ((hS.preimage (measurable_snd.comp measurable_snd)).inter
          (measurableSet_Ici.preimage htri_cont.measurable)))
  have hinner : ∀ w₁ ∈ S,
      ENNReal.ofReal (3 * p / 4) * ENNReal.ofReal (3 * p / 4) ≤
        (volume : Measure (E 2)).prod volume (Prod.mk w₁ ⁻¹' G) := by
    intro w₁ hw₁
    have hG₁ : MeasurableSet (Prod.mk w₁ ⁻¹' G) :=
      hG_meas.preimage ((measurable_const : Measurable fun _ : E 2 × E 2 ↦ w₁).prodMk measurable_id)
    rw [Measure.prod_apply hG₁]
    have hsec : ∀ w₂ : E 2,
        (S \ B₁ w₁).indicator (fun _ ↦ ENNReal.ofReal (3 * p / 4)) w₂ ≤
          volume (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹' G)) := by
      intro w₂
      by_cases hw₂ : w₂ ∈ S \ B₁ w₁
      · rw [Set.indicator_of_mem hw₂]
        have hsub : S ⊆ (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹' G)) ∪ Bad w₁ w₂ := by
          intro w₃ hw₃
          by_cases htri : ρ * τ ≤ |tri w₁ w₂ w₃|
          · exact Or.inl ⟨hw₁, hw₂.1, hw₃, hρτ ▸ htri⟩
          · exact Or.inr ⟨hSw hw₃, lt_of_not_ge htri⟩
        have hle1 : ENNReal.ofReal p ≤
            volume (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹' G)) + ENNReal.ofReal (p / 4) :=
          calc ENNReal.ofReal p = volume S := hS_eq.symm
            _ ≤ volume ((Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹' G)) ∪ Bad w₁ w₂) := measure_mono hsub
            _ ≤ volume (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹' G)) + volume (Bad w₁ w₂) :=
                measure_union_le _ _
            _ ≤ volume (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹' G)) + ENNReal.ofReal (p / 4) :=
                add_le_add le_rfl (hBad_le w₁ w₂ hw₂.2)
        rw [show (3 * p / 4 : ℝ) = p - p / 4 by ring]
        exact ofReal_sub_le_of_le_add (by linarith) (by linarith) hle1
      · simp [hw₂]
    have hSB : ENNReal.ofReal (3 * p / 4) ≤ volume (S \ B₁ w₁) := by
      have hsub : S ⊆ (S \ B₁ w₁) ∪ B₁ w₁ := fun w hw ↦ by
        by_cases h : w ∈ B₁ w₁
        · exact Or.inr h
        · exact Or.inl ⟨hw, h⟩
      have hle1 : ENNReal.ofReal p ≤ volume (S \ B₁ w₁) + ENNReal.ofReal (p / 4) :=
        calc ENNReal.ofReal p = volume S := hS_eq.symm
          _ ≤ volume ((S \ B₁ w₁) ∪ B₁ w₁) := measure_mono hsub
          _ ≤ volume (S \ B₁ w₁) + volume (B₁ w₁) := measure_union_le _ _
          _ = volume (S \ B₁ w₁) + ENNReal.ofReal (p / 4) := by rw [hB₁_vol w₁]
      rw [show (3 * p / 4 : ℝ) = p - p / 4 by ring]
      exact ofReal_sub_le_of_le_add (by linarith) (by linarith) hle1
    calc ENNReal.ofReal (3 * p / 4) * ENNReal.ofReal (3 * p / 4)
        ≤ ENNReal.ofReal (3 * p / 4) * volume (S \ B₁ w₁) := mul_le_mul' le_rfl hSB
      _ = ∫⁻ w₂, (S \ B₁ w₁).indicator (fun _ ↦ ENNReal.ofReal (3 * p / 4)) w₂ :=
          (lintegral_indicator_const (hS.diff (hB₁_meas w₁)) _).symm
      _ ≤ ∫⁻ w₂, volume (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹' G)) := lintegral_mono hsec
  have houter : ∀ w₁ : E 2,
      S.indicator (fun _ ↦ ENNReal.ofReal (3 * p / 4) * ENNReal.ofReal (3 * p / 4)) w₁ ≤
        (volume : Measure (E 2)).prod volume (Prod.mk w₁ ⁻¹' G) := by
    intro w₁
    by_cases hw₁ : w₁ ∈ S
    · rw [Set.indicator_of_mem hw₁]
      exact hinner w₁ hw₁
    · simp [hw₁]
  change ENNReal.ofReal ((1 / 96 : ℝ) * p ^ 3) ≤
    (volume : Measure (E 2)).prod ((volume : Measure (E 2)).prod volume) G
  rw [Measure.prod_apply hG_meas]
  calc ENNReal.ofReal ((1 / 96 : ℝ) * p ^ 3)
      ≤ ENNReal.ofReal ((3 * p / 4) * (3 * p / 4) * p) := by
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ p ^ 3 := by positivity
        nlinarith
    _ = ENNReal.ofReal (3 * p / 4) * ENNReal.ofReal (3 * p / 4) * ENNReal.ofReal p := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ = (ENNReal.ofReal (3 * p / 4) * ENNReal.ofReal (3 * p / 4)) * volume S := by
        rw [hS_eq]
    _ = ∫⁻ w₁, S.indicator
          (fun _ ↦ ENNReal.ofReal (3 * p / 4) * ENNReal.ofReal (3 * p / 4)) w₁ :=
        (lintegral_indicator_const hS _).symm
    _ ≤ ∫⁻ w₁, (volume : Measure (E 2)).prod volume (Prod.mk w₁ ⁻¹' G) :=
        lintegral_mono houter

/-- Two points of a planar set whose difference is large and closer to the first axis. -/
theorem cone_pairs : ∃ c : ℝ, 0 < c ∧ ∀ S : Set (E 2), MeasurableSet S → S ⊆ wbox 2 →
    ENNReal.ofReal (c * (volume.real S) ^ 3) ≤
      (volume : Measure (E 2)).prod (volume : Measure (E 2))
        {t | t.1 ∈ S ∧ t.2 ∈ S ∧ c * volume.real S ≤ |t.1 0 - t.2 0| ∧
          |t.1 1 - t.2 1| ≤ |t.1 0 - t.2 0|} := by
  refine ⟨1 / 128, by norm_num, fun S hS hSw ↦ ?_⟩
  set p : ℝ := volume.real S
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hS_le : volume S ≤ 4 := (measure_mono hSw).trans volume_wbox2.le
  have hS_ne_top : volume S ≠ ⊤ := ne_top_of_le_ne_top (by simp) hS_le
  have hS_eq : volume S = ENNReal.ofReal p := (ENNReal.ofReal_toReal hS_ne_top).symm
  have hp_le : p ≤ 4 := by
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
      norm_num
    have h1 : ENNReal.ofReal p ≤ ENNReal.ofReal 4 := by
      rw [← hS_eq, ← h4]
      exact hS_le
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1
  by_cases hp : p = 0
  · simp [hp]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  set ρ : ℝ := p / 32
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_le : ρ ≤ 1 / 8 := by dsimp only [ρ]; linarith
  let M : ℕ := ⌊2 / ρ⌋₊ + 1
  have hM_gt : 2 / ρ < (M : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (2 / ρ)
  have hM_le : (M : ℝ) ≤ 3 / ρ := by
    have hfl : (⌊2 / ρ⌋₊ : ℝ) ≤ 2 / ρ := Nat.floor_le (by positivity)
    have h1ρ : (1 : ℝ) ≤ 1 / ρ := by
      rw [le_div_iff₀ hρ_pos]
      linarith
    have h3ρ : 2 / ρ + 1 / ρ = 3 / ρ := by ring
    have hcast : (M : ℝ) = (⌊2 / ρ⌋₊ : ℝ) + 1 := by simp [M]
    linarith
  let I (e : Fin M) : Set ℝ := Ico (-1 + ((e : ℕ) : ℝ) * ρ) (-1 + (((e : ℕ) : ℝ) + 1) * ρ)
  let Se (e : Fin M) : Set (E 2) := {w | w ∈ S ∧ w 1 ∈ I e}
  have hSe_meas : ∀ e : Fin M, MeasurableSet (Se e) := fun e ↦
    hS.inter (measurableSet_Ico.preimage (continuous_eval_E2 1).measurable)
  have hSe_disj : Pairwise fun e₁ e₂ : Fin M ↦ Disjoint (Se e₁) (Se e₂) := by
    intro e₁ e₂ hne
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : ((e₁ : ℕ) : ℝ) + 1 ≤ ((e₂ : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have := hw₁.2.2
      have := hw₂.2.1
      nlinarith
    · have h1 : ((e₂ : ℕ) : ℝ) + 1 ≤ ((e₁ : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have := hw₂.2.2
      have := hw₁.2.1
      nlinarith
  have hSe_union : (⋃ e : Fin M, Se e) = S := by
    ext w
    simp only [Set.mem_iUnion, Se, Set.mem_setOf_eq, I, Set.mem_Ico]
    constructor
    · rintro ⟨_, hw, _⟩; exact hw
    · intro hw
      have hbox : |w 1| ≤ 1 := hSw hw 1
      have hlo : -1 ≤ w 1 := (abs_le.mp hbox).1
      have hhi : w 1 ≤ 1 := (abs_le.mp hbox).2
      have hnn : 0 ≤ (w 1 + 1) / ρ := div_nonneg (by linarith) hρ_pos.le
      let k : ℕ := ⌊(w 1 + 1) / ρ⌋₊
      have hk_lt : k < M := by
        dsimp only [k]
        rw [Nat.floor_lt hnn]
        have : (w 1 + 1) / ρ ≤ 2 / ρ := div_le_div_of_nonneg_right (by linarith) hρ_pos.le
        linarith
      refine ⟨⟨k, hk_lt⟩, hw, ?_, ?_⟩
      · have h1 : (k : ℝ) ≤ (w 1 + 1) / ρ := Nat.floor_le hnn
        have h2 : (k : ℝ) * ρ ≤ w 1 + 1 := (le_div_iff₀ hρ_pos).mp h1
        linarith
      · have h1 : (w 1 + 1) / ρ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : w 1 + 1 < ((k : ℝ) + 1) * ρ := (div_lt_iff₀ hρ_pos).mp h1
        linarith
  have hSe_ne_top : ∀ e : Fin M, volume (Se e) ≠ ⊤ := fun e ↦
    ne_top_of_le_ne_top hS_ne_top (measure_mono fun _ hw ↦ hw.1)
  have hsum_real : ∑ e : Fin M, volume.real (Se e) = p := by
    have hsum_meas : ∑ e : Fin M, volume (Se e) = volume S := by
      rw [← hSe_union, measure_iUnion hSe_disj hSe_meas, tsum_fintype]
    change (∑ e : Fin M, (volume (Se e)).toReal) = (volume S).toReal
    rw [← ENNReal.toReal_sum (fun e _ ↦ hSe_ne_top e), hsum_meas]
  let Ge (e : Fin M) : Set (E 2 × E 2) := {t | t.1 ∈ Se e ∧ t.2 ∈ Se e ∧ ρ ≤ |t.1 0 - t.2 0|}
  let Be (e : Fin M) : Set (E 2 × E 2) := {t | t.1 ∈ Se e ∧ t.2 ∈ Se e ∧ |t.1 0 - t.2 0| < ρ}
  have hdiff_cont : Continuous fun t : E 2 × E 2 ↦ |t.1 0 - t.2 0| := by fun_prop
  have hGe_meas : ∀ e : Fin M, MeasurableSet (Ge e) := fun e ↦
    ((hSe_meas e).preimage measurable_fst).inter
      (((hSe_meas e).preimage measurable_snd).inter
        (measurableSet_Ici.preimage hdiff_cont.measurable))
  have hBe_meas : ∀ e : Fin M, MeasurableSet (Be e) := fun e ↦
    ((hSe_meas e).preimage measurable_fst).inter
      (((hSe_meas e).preimage measurable_snd).inter
        (measurableSet_Iio.preimage hdiff_cont.measurable))
  have hGe_disj : Pairwise fun e₁ e₂ : Fin M ↦ Disjoint (Ge e₁) (Ge e₂) := by
    intro e₁ e₂ hne
    refine Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    exact Set.disjoint_left.mp (hSe_disj hne) ht₁.1 ht₂.1
  have hGe_ne_top : ∀ e : Fin M, (volume : Measure (E 2)).prod volume (Ge e) ≠ ⊤ := by
    intro e
    have hsub : Ge e ⊆ Se e ×ˢ Se e := fun t ht ↦ ⟨ht.1, ht.2.1⟩
    have hprod : (volume : Measure (E 2)).prod volume (Se e ×ˢ Se e) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (hSe_ne_top e) (hSe_ne_top e)
    exact ne_top_of_le_ne_top hprod (measure_mono hsub)
  have hBe_le : ∀ e : Fin M,
      (volume : Measure (E 2)).prod volume (Be e) ≤ ENNReal.ofReal (2 * ρ ^ 2) * volume (Se e) := by
    intro e
    rw [Measure.prod_apply (hBe_meas e)]
    have hsec : ∀ w₁ : E 2,
        volume (Prod.mk w₁ ⁻¹' Be e) ≤ (Se e).indicator (fun _ ↦ ENNReal.ofReal (2 * ρ ^ 2)) w₁ := by
      intro w₁
      by_cases hw₁ : w₁ ∈ Se e
      · rw [Set.indicator_of_mem hw₁]
        have hsub : Prod.mk w₁ ⁻¹' Be e ⊆
            e2EquivProd ⁻¹' (Ioo (w₁ 0 - ρ) (w₁ 0 + ρ) ×ˢ I e) := by
          intro w₂ hw₂
          simp only [Set.mem_preimage, Be, Set.mem_setOf_eq] at hw₂
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, e2EquivProd_apply]
          have habs := abs_lt.mp hw₂.2.2
          exact ⟨⟨by linarith, by linarith⟩, hw₂.2.1.2⟩
        calc volume (Prod.mk w₁ ⁻¹' Be e)
            ≤ volume (e2EquivProd ⁻¹' (Ioo (w₁ 0 - ρ) (w₁ 0 + ρ) ×ˢ I e)) := measure_mono hsub
          _ = (volume.prod volume) (Ioo (w₁ 0 - ρ) (w₁ 0 + ρ) ×ˢ I e) :=
              mp_preimage mp_e2EquivProd (measurableSet_Ioo.prod measurableSet_Ico)
          _ = volume (Ioo (w₁ 0 - ρ) (w₁ 0 + ρ)) * volume (I e) := Measure.prod_prod _ _
          _ = ENNReal.ofReal ((w₁ 0 + ρ) - (w₁ 0 - ρ)) *
                ENNReal.ofReal ((-1 + (((e : ℕ) : ℝ) + 1) * ρ) - (-1 + ((e : ℕ) : ℝ) * ρ)) := by
              dsimp only [I]
              rw [Real.volume_Ioo, Real.volume_Ico]
          _ = ENNReal.ofReal (2 * ρ) * ENNReal.ofReal ρ := by
              rw [show (w₁ 0 + ρ) - (w₁ 0 - ρ) = 2 * ρ by ring,
                show (-1 + (((e : ℕ) : ℝ) + 1) * ρ) - (-1 + ((e : ℕ) : ℝ) * ρ) = ρ by ring]
          _ = ENNReal.ofReal (2 * ρ ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      · have hemp : Prod.mk w₁ ⁻¹' Be e = ∅ := by
          ext w₂
          simp only [Set.mem_preimage, Be, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          exact hw₁ h.1
        rw [hemp, measure_empty]
        exact zero_le
    calc ∫⁻ w₁, volume (Prod.mk w₁ ⁻¹' Be e)
        ≤ ∫⁻ w₁, (Se e).indicator (fun _ ↦ ENNReal.ofReal (2 * ρ ^ 2)) w₁ := lintegral_mono hsec
      _ = ENNReal.ofReal (2 * ρ ^ 2) * volume (Se e) := lintegral_indicator_const (hSe_meas e) _
  have hstep : ∀ e : Fin M,
      (volume.real (Se e)) ^ 2 ≤
        ((volume : Measure (E 2)).prod volume).real (Ge e) + 2 * ρ ^ 2 * volume.real (Se e) := by
    intro e
    have hsub : Se e ×ˢ Se e ⊆ Ge e ∪ Be e := by
      intro t ht
      by_cases h : ρ ≤ |t.1 0 - t.2 0|
      · exact Or.inl ⟨ht.1, ht.2, h⟩
      · exact Or.inr ⟨ht.1, ht.2, lt_of_not_ge h⟩
    have hle : volume (Se e) * volume (Se e) ≤
        (volume : Measure (E 2)).prod volume (Ge e) +
          ENNReal.ofReal (2 * ρ ^ 2) * volume (Se e) :=
      calc volume (Se e) * volume (Se e)
          = (volume : Measure (E 2)).prod volume (Se e ×ˢ Se e) := (Measure.prod_prod _ _).symm
        _ ≤ (volume : Measure (E 2)).prod volume (Ge e ∪ Be e) := measure_mono hsub
        _ ≤ (volume : Measure (E 2)).prod volume (Ge e) +
              (volume : Measure (E 2)).prod volume (Be e) := measure_union_le _ _
        _ ≤ (volume : Measure (E 2)).prod volume (Ge e) +
              ENNReal.ofReal (2 * ρ ^ 2) * volume (Se e) := add_le_add le_rfl (hBe_le e)
    have hrhs_ne : (volume : Measure (E 2)).prod volume (Ge e) +
        ENNReal.ofReal (2 * ρ ^ 2) * volume (Se e) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hGe_ne_top e, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hSe_ne_top e)⟩
    have htr := ENNReal.toReal_mono hrhs_ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (hGe_ne_top e)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hSe_ne_top e)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
    simpa [sq, Measure.real] using htr
  have hsum_step : ∑ e : Fin M, (volume.real (Se e)) ^ 2 ≤
      (∑ e : Fin M, ((volume : Measure (E 2)).prod volume).real (Ge e)) + 2 * ρ ^ 2 * p := by
    have := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hstep e
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_real] at this
    exact this
  have hdiv : p ^ 2 * ρ / 3 ≤ ∑ e : Fin M, (volume.real (Se e)) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq_fin (fun e : Fin M ↦ volume.real (Se e))
    rw [hsum_real] at hcs
    have hMρ : (M : ℝ) * ρ ≤ 3 := (le_div_iff₀ hρ_pos).mp hM_le
    have hsum_nn : 0 ≤ ∑ e : Fin M, (volume.real (Se e)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : p ^ 2 * ρ ≤ (M : ℝ) * ρ * ∑ e : Fin M, (volume.real (Se e)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hcs hρ_pos.le
      linarith [show (M : ℝ) * (∑ e : Fin M, (volume.real (Se e)) ^ 2) * ρ =
          (M : ℝ) * ρ * ∑ e : Fin M, (volume.real (Se e)) ^ 2 by ring]
    have h2 : (M : ℝ) * ρ * ∑ e : Fin M, (volume.real (Se e)) ^ 2 ≤
        3 * ∑ e : Fin M, (volume.real (Se e)) ^ 2 :=
      mul_le_mul_of_nonneg_right hMρ hsum_nn
    linarith
  have hlow_real : (1 / 128 : ℝ) * p ^ 3 ≤
      ∑ e : Fin M, ((volume : Measure (E 2)).prod volume).real (Ge e) := by
    have hcalc : (1 / 128 : ℝ) * p ^ 3 ≤ p ^ 2 * ρ / 3 - 2 * ρ ^ 2 * p := by
      have hrew : p ^ 2 * ρ / 3 - 2 * ρ ^ 2 * p = (13 / 1536 : ℝ) * p ^ 3 := by
        dsimp only [ρ]; ring
      rw [hrew]
      have hp3 : 0 ≤ p ^ 3 := by positivity
      linarith
    linarith
  have hU_eq : ∑ e : Fin M, ((volume : Measure (E 2)).prod volume).real (Ge e) =
      (((volume : Measure (E 2)).prod volume) (⋃ e : Fin M, Ge e)).toReal := by
    change (∑ e : Fin M, ((volume : Measure (E 2)).prod volume (Ge e)).toReal) = _
    rw [← ENNReal.toReal_sum (fun e _ ↦ hGe_ne_top e),
      measure_iUnion hGe_disj hGe_meas, tsum_fintype]
  have hU_ne_top : ((volume : Measure (E 2)).prod volume) (⋃ e : Fin M, Ge e) ≠ ⊤ := by
    have hsub : (⋃ e : Fin M, Ge e) ⊆ S ×ˢ S := by
      intro t ht
      rcases Set.mem_iUnion.mp ht with ⟨e, he⟩
      exact ⟨he.1.1, he.2.1.1⟩
    have hprod : (volume : Measure (E 2)).prod volume (S ×ˢ S) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hS_ne_top hS_ne_top
    exact ne_top_of_le_ne_top hprod (measure_mono hsub)
  have hU_sub : (⋃ e : Fin M, Ge e) ⊆
      {t | t.1 ∈ S ∧ t.2 ∈ S ∧ (1 / 128 : ℝ) * p ≤ |t.1 0 - t.2 0| ∧
        |t.1 1 - t.2 1| ≤ |t.1 0 - t.2 0|} := by
    intro t ht
    rcases Set.mem_iUnion.mp ht with ⟨e, he⟩
    have h1 : (1 / 128 : ℝ) * p ≤ ρ := by dsimp only [ρ]; linarith
    have h2 : |t.1 1 - t.2 1| ≤ ρ := by
      have ht1 := he.1.2
      have ht2 := he.2.1.2
      simp only [I, Set.mem_Ico] at ht1 ht2
      have hlen : (((e : ℕ) : ℝ) + 1) * ρ = ((e : ℕ) : ℝ) * ρ + ρ := by ring
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨he.1.1, he.2.1.1, h1.trans he.2.2, h2.trans he.2.2⟩
  calc ENNReal.ofReal ((1 / 128 : ℝ) * p ^ 3)
      ≤ ENNReal.ofReal ((((volume : Measure (E 2)).prod volume) (⋃ e : Fin M, Ge e)).toReal) := by
        rw [← hU_eq]
        exact ENNReal.ofReal_le_ofReal hlow_real
    _ = ((volume : Measure (E 2)).prod volume) (⋃ e : Fin M, Ge e) :=
        ENNReal.ofReal_toReal hU_ne_top
    _ ≤ ((volume : Measure (E 2)).prod volume) _ := measure_mono hU_sub

/-- The slopes over three directions are coordinates on the matrices. -/
theorem lintegral_three (w₁ w₂ w₃ : E 2) (h : tri w₁ w₂ w₃ ≠ 0)
    (f : E 2 → E 2 → E 2 → ℝ≥0∞) (hf : Measurable fun p : E 2 × E 2 × E 2 ↦ f p.1 p.2.1 p.2.2) :
    ∫⁻ A : Mat 3 2, f (slope A w₁) (slope A w₂) (slope A w₃) =
      ENNReal.ofReal (|tri w₁ w₂ w₃|⁻¹ ^ 2) * ∫⁻ v₁, ∫⁻ v₂, ∫⁻ v₃, f v₁ v₂ v₃ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, w₁ 0, w₁ 1; 1, w₂ 0, w₂ 1; 1, w₃ 0, w₃ 1]
  have hdet : M.det = tri w₁ w₂ w₃ := by
    simp [M, Matrix.det_fin_three, tri]
    ring
  have hM : M.det ≠ 0 := hdet.symm ▸ h
  have hrow : ∀ (A : Mat 3 2) (k : Fin 3) (w : E 2),
      M k 0 = 1 → M k 1 = w 0 → M k 2 = w 1 →
      (WithLp.toLp 2 fun i ↦ M.mulVec (A i) k) = slope A w := by
    intro A k w h0 h1 h2
    ext i
    simp only [slope, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, h0, h1, h2]
    change 1 * A i 0 + w 0 * A i 1 + w 1 * A i 2 = A i 0 + (A i 1 * w 0 + A i 2 * w 1)
    ring
  have heq : ∀ A : Mat 3 2,
      f (slope A w₁) (slope A w₂) (slope A w₃) =
        f (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 0)
          (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 1)
          (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 2) := by
    intro A
    rw [hrow A 0 w₁ rfl rfl rfl, hrow A 1 w₂ rfl rfl rfl, hrow A 2 w₃ rfl rfl rfl]
  simp_rw [heq]
  rw [lintegral_mat32_mulVec M hM f hf, hdet]

/-- The slopes over a common line and two planes through it are coordinates on the matrices. -/
theorem lintegral_flag (w : E 2) (q q' : E 1) (h : q 0 ≠ q' 0)
    (f : E 2 → E 2 → E 2 → ℝ≥0∞) (hf : Measurable fun p : E 2 × E 2 × E 2 ↦ f p.1 p.2.1 p.2.2) :
    ∫⁻ A : Mat 3 2, f (slope A w) (slope (tailC A) q) (slope (tailC A) q') =
      ENNReal.ofReal (|q 0 - q' 0|⁻¹ ^ 2) * ∫⁻ v, ∫⁻ v₁, ∫⁻ v₂, f v v₁ v₂ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, w 0, w 1; 0, 1, q 0; 0, 1, q' 0]
  have hdet : M.det = q' 0 - q 0 := by
    first
    | (simp [M, Matrix.det_fin_three]; done)
    | (simp [M, Matrix.det_fin_three]; ring)
  have hM : M.det ≠ 0 := by
    rw [hdet]
    exact sub_ne_zero.mpr h.symm
  have h0 : ∀ A : Mat 3 2,
      (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 0) = slope A w := by
    intro A; ext i
    simp only [slope, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    have hm0 : M 0 0 = 1 := rfl
    have hm1 : M 0 1 = w 0 := rfl
    have hm2 : M 0 2 = w 1 := rfl
    rw [hm0, hm1, hm2]
    change 1 * A i 0 + w 0 * A i 1 + w 1 * A i 2 = A i 0 + (A i 1 * w 0 + A i 2 * w 1)
    ring
  have htail : ∀ (A : Mat 3 2) (k : Fin 3) (r : E 1),
      M k 0 = 0 → M k 1 = 1 → M k 2 = r 0 →
      (WithLp.toLp 2 fun i ↦ M.mulVec (A i) k) = slope (tailC A) r := by
    intro A k r hm0 hm1 hm2
    ext i
    simp only [slope, tailC, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_one, hm0, hm1, hm2]
    change 0 * A i 0 + 1 * A i 1 + r 0 * A i 2 = A i 1 + A i 2 * r 0
    ring
  have heq : ∀ A : Mat 3 2,
      f (slope A w) (slope (tailC A) q) (slope (tailC A) q') =
        f (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 0)
          (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 1)
          (WithLp.toLp 2 fun i ↦ M.mulVec (A i) 2) := by
    intro A
    rw [h0 A, htail A 1 q rfl rfl rfl, htail A 2 q' rfl rfl rfl]
  simp_rw [heq]
  rw [lintegral_mat32_mulVec M hM f hf, hdet, abs_sub_comm]

theorem joinA_slope {l m : ℕ} (A : Mat (l + 1) m) (w : E l) : joinA w (slope A w) (tailC A) = A := by
  ext i e
  refine Fin.cases ?_ (fun j ↦ ?_) e <;> simp [joinA, slope, tailC]

end KPlane
