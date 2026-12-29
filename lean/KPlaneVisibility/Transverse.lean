-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.HyperDefs

/-!
# The transverse estimate

Objects of Section 5. A rotation `Q` of `ℝ^{j+1}` stands for the unit vector `e = Qᵀ e₀` and the hyperplane `e^⊥` with coordinates.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-! ### Basic coordinate maps, projections, and definitions -/

/-- The hyperplane projection `z ↦ tailE z.2 - w z.1`. -/
private noncomputable def hypProj (w : Mat k j) (z : Z k (j + 1)) : E j :=
  tailE z.2 - Matrix.toEuclideanLin w z.1

/-- Prepending a scalar first coordinate to a vector in `E n`. -/
private noncomputable def splitCons {n : ℕ} (τ : ℝ) (η : E n) : E (n + 1) :=
  WithLp.toLp 2 (Fin.cons τ (fun i ↦ η i))

/-- The projection `(u, v) ↦ (v 0, u) ∈ E (k + 1)`. -/
private noncomputable def projZ (z : Z k (j + 1)) : E (k + 1) :=
  splitCons (z.2 0) z.1

/-- The frequency cutoff multiplier `exp(-a r² τ²) (1 - smoothTransition(2 - (r^{1-λ} τ)²))`. -/
private noncomputable def cutM (a lam r τ : ℝ) : ℝ :=
  Real.exp (-a * r ^ 2 * τ ^ 2) * (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * τ) ^ 2))

/-- Single-Gaussian piece of `Ftr`. -/
private noncomputable def FtrPart (a lam r : ℝ) (ρ : Measure (Z k (j + 1))) (A : Mat k (j + 1))
    (y : E (j + 1)) : ℂ :=
  ∫ ξ : E (j + 1), charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
    ((Real.exp (-a * r ^ 2 * ‖ξ‖ ^ 2) *
      (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2)) : ℝ) : ℂ)

/-- The `η`-integrated Gaussian slice `G_b(τ)`. -/
private noncomputable def gaussSlice (a : ℝ) (B : E k) (w : Mat k j) (r : ℝ)
    (ρ : Measure (Z k (j + 1))) (b : E j) (τ : ℝ) : ℂ :=
  ((r ^ (-(j : ℝ)) : ℝ) : ℂ) *
    ∫ z, Complex.exp (((z.2 0 - inner ℝ B z.1) * τ : ℝ) * Complex.I) *
      ((Real.exp (-‖b - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) : ℝ) : ℂ) ∂ρ

/-- The weighted pushforward measure `κ` on `E (k + 1)` for fixed `b'`. -/
private noncomputable def kappa (a r : ℝ) (w : Mat k j) (ρ : Measure (Z k (j + 1))) (b' : E j) :
    Measure (E (k + 1)) :=
  (ρ.withDensity fun z ↦
    ENNReal.ofReal (r ^ (-(j : ℝ)) * Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2)))).map projZ

private lemma rot_one (y : E (j + 1)) : rot 1 y = y := by
  change Matrix.toEuclideanLin (1 : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) y = y
  rw [Matrix.toLpLin_one]
  rfl

private lemma hypDensity_one_eq (c r : ℝ) (w : Mat k j) (ρ : Measure (Z k (j + 1))) (b : E j) :
    hypDensity c r 1 w ρ b =
      r ^ (-(j : ℝ)) * ∫ z, Real.exp (-c * ‖b - hypProj w z‖ ^ 2 / r ^ 2) ∂ρ := by
  simp only [hypDensity, hypProj, rot_one]

private lemma hypDensity_nonneg (c r : ℝ) (hr : 0 < r) (w : Mat k j) (ρ : Measure (Z k (j + 1)))
    (b : E j) : 0 ≤ hypDensity c r 1 w ρ b := by
  rw [hypDensity_one_eq]
  exact mul_nonneg (Real.rpow_nonneg hr.le _) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

private noncomputable def coordLin {n : ℕ} (i : Fin n) : E n →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_coord {n : ℕ} (i : Fin n) : Continuous (fun x : E n ↦ (x i : ℝ)) :=
  (coordLin i).continuous_of_finiteDimensional

private lemma continuous_head_sub_inner (B : E k) :
    Continuous (fun z : Z k (j + 1) ↦ z.2 0 - inner ℝ B z.1) := by
  have h0 : Continuous (fun z : Z k (j + 1) ↦ (z.2 0 : ℝ)) :=
    (continuous_coord (0 : Fin (j + 1))).comp continuous_snd
  exact h0.sub (continuous_const.inner continuous_fst)

private lemma ennreal_mul_le_left {a b c : ℝ≥0∞} (h : b ≤ c) : a * b ≤ a * c := by gcongr

private lemma ennreal_mul_le_right {a b c : ℝ≥0∞} (h : a ≤ b) : a * c ≤ b * c := by gcongr

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  by_cases hf : Integrable f μ
  · exact Complex.ofRealCLM.integral_comp_comm hf
  · have hfc : ¬ Integrable (fun x ↦ (f x : ℂ)) μ := by
      intro h
      exact hf (by simpa using Complex.reCLM.integrable_comp h)
    rw [integral_undef hf, integral_undef hfc, Complex.ofReal_zero]

private noncomputable def tailELin {n : ℕ} : E (n + 1) →ₗ[ℝ] E n where
  toFun := tailE
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private lemma continuous_tailE {n : ℕ} : Continuous (tailE (j := n)) :=
  tailELin.continuous_of_finiteDimensional

private lemma continuous_hypProj (w : Mat k j) : Continuous (hypProj w) :=
  (continuous_tailE.comp continuous_snd).sub
    ((Matrix.toEuclideanLin w).continuous_of_finiteDimensional.comp continuous_fst)

private noncomputable def splitConsLin {n : ℕ} : ℝ × E n →ₗ[ℝ] E (n + 1) where
  toFun p := splitCons p.1 p.2
  map_add' _ _ := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  map_smul' _ _ := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma continuous_splitCons {n : ℕ} : Continuous (fun p : ℝ × E n ↦ splitCons p.1 p.2) :=
  splitConsLin.continuous_of_finiteDimensional

private lemma continuous_projZ : Continuous (projZ (k := k) (j := j)) :=
  continuous_splitCons.comp (((continuous_coord 0).comp continuous_snd).prodMk continuous_fst)

private noncomputable def splitEquiv (n : ℕ) : E (n + 1) ≃ᵐ ℝ × E n where
  toFun ξ := (ξ 0, tailE ξ)
  invFun p := splitCons p.1 p.2
  left_inv ξ := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by
    refine Prod.ext rfl ?_
    ext i
    rfl
  measurable_toFun := ((continuous_coord 0).prodMk continuous_tailE).measurable
  measurable_invFun := continuous_splitCons.measurable

private lemma norm_sq_eq_head_add_tail {n : ℕ} (v : E (n + 1)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + ‖tailE v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private lemma norm_splitCons_sq {n : ℕ} (τ : ℝ) (η : E n) :
    ‖splitCons τ η‖ ^ 2 = τ ^ 2 + ‖η‖ ^ 2 := by
  rw [norm_sq_eq_head_add_tail]
  have h1 : splitCons τ η 0 = τ := rfl
  have h2 : tailE (splitCons τ η) = η := by ext i; rfl
  rw [h1, h2]

private lemma integrable_exp_hypProj (c r : ℝ) (hc : 0 ≤ c) (w : Mat k j)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (b : E j) :
    Integrable (fun z ↦ Real.exp (-c * ‖b - hypProj w z‖ ^ 2 / r ^ 2)) ρ := by
  have hcont : Continuous (fun z ↦ Real.exp (-c * ‖b - hypProj w z‖ ^ 2 / r ^ 2)) :=
    Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_const.sub (continuous_hypProj w)).norm.pow 2)).div_const _)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_one_iff.mpr ?_
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)) (sq_nonneg _)

private lemma hypDensity_anti_c {c₁ c₂ r : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) (hr : 0 < r)
    (w : Mat k j) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (b : E j) :
    hypDensity c₂ r 1 w ρ b ≤ hypDensity c₁ r 1 w ρ b := by
  rw [hypDensity_one_eq, hypDensity_one_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
  refine integral_mono (integrable_exp_hypProj c₂ r (hc₁.trans hc) w ρ b)
    (integrable_exp_hypProj c₁ r hc₁ w ρ b) fun z ↦ ?_
  refine Real.exp_le_exp.mpr ?_
  have hnum : -c₂ * ‖b - hypProj w z‖ ^ 2 ≤ -c₁ * ‖b - hypProj w z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖b - hypProj w z‖]
  exact div_le_div_of_nonneg_right hnum (sq_nonneg r)

/-! ### Properties of the smooth cutoff `cutM` -/

private lemma continuous_smoothTransition : Continuous Real.smoothTransition :=
  (show ContDiff ℝ (0 : ℕ∞) Real.smoothTransition from Real.smoothTransition.contDiff).continuous

private lemma continuous_cutM (a lam r : ℝ) : Continuous (cutM a lam r) := by
  unfold cutM
  exact (Real.continuous_exp.comp (by fun_prop)).mul
    (continuous_const.sub (continuous_smoothTransition.comp (by fun_prop)))

private lemma cutM_nonneg (a lam r τ : ℝ) : 0 ≤ cutM a lam r τ :=
  mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.smoothTransition.le_one _))

private lemma cutM_le_exp (a lam r τ : ℝ) : cutM a lam r τ ≤ Real.exp (-a * r ^ 2 * τ ^ 2) := by
  unfold cutM
  have h1 : 1 - Real.smoothTransition (2 - (r ^ (1 - lam) * τ) ^ 2) ≤ 1 :=
    sub_le_self 1 (Real.smoothTransition.nonneg _)
  simpa using mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

private lemma cutM_eq_zero_of_abs_le {a lam r τ : ℝ} (hr : 0 < r)
    (hτ : |τ| ≤ r ^ (lam - 1)) : cutM a lam r τ = 0 := by
  unfold cutM
  have habs : |r ^ (1 - lam) * τ| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
    calc r ^ (1 - lam) * |τ| ≤ r ^ (1 - lam) * r ^ (lam - 1) :=
          mul_le_mul_of_nonneg_left hτ (Real.rpow_nonneg hr.le _)
      _ = r ^ ((1 - lam) + (lam - 1)) := (Real.rpow_add hr _ _).symm
      _ = 1 := by simp
  have hsq : (r ^ (1 - lam) * τ) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (r ^ (1 - lam) * τ)]
  have hst : Real.smoothTransition (2 - (r ^ (1 - lam) * τ) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [hst]
  ring

/-! ### Core Measure / Fourier / Gaussian building blocks -/

private noncomputable def splitAddEquiv (n : ℕ) : E (n + 1) ≃+ ℝ × E n where
  toFun ξ := (ξ 0, tailE ξ)
  invFun p := splitCons p.1 p.2
  left_inv ξ := (splitEquiv n).left_inv ξ
  right_inv p := (splitEquiv n).right_inv p
  map_add' _ _ := by
    refine Prod.ext rfl ?_
    ext i
    rfl

private lemma mem_parallelepiped_basisFun {m : ℕ} (x : E m) :
    x ∈ parallelepiped ℝ (EuclideanSpace.basisFun (Fin m) ℝ) ↔ ∀ i : Fin m, x i ∈ Icc (0 : ℝ) 1 := by
  rw [parallelepiped]
  have hsum : ∀ t : Fin m → ℝ,
      ∑ i : Fin m, t i • (EuclideanSpace.basisFun (Fin m) ℝ) i = WithLp.toLp 2 t := by
    intro t
    simpa [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (WithLp.toLp 2 t)
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    beta_reduce
    rw [hsum t]
    exact ⟨ht.1 i, ht.2 i⟩
  · intro hx
    refine ⟨fun i ↦ x i, ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩, ?_⟩
    beta_reduce
    rw [hsum]

private lemma volume_preserving_splitEquiv (n : ℕ) :
    MeasurePreserving (splitEquiv n) (volume : Measure (E (n + 1)))
      ((volume : Measure ℝ).prod (volume : Measure (E n))) := by
  refine ⟨(splitEquiv n).measurable, ?_⟩
  set μ : Measure (ℝ × E n) := Measure.map (splitEquiv n) (volume : Measure (E (n + 1)))
  set ν : Measure (ℝ × E n) := (volume : Measure ℝ).prod (volume : Measure (E n))
  have hcont_to : Continuous (splitEquiv n) := (continuous_coord 0).prodMk continuous_tailE
  haveI : μ.IsAddLeftInvariant := by
    constructor
    intro a
    rw [Measure.map_map (measurable_const_add a) (splitEquiv n).measurable]
    have hcomp : (fun x : E (n + 1) ↦ a + splitEquiv n x) =
        (splitEquiv n) ∘ (fun x : E (n + 1) ↦ (splitEquiv n).symm a + x) := by
      ext x : 1
      have h1 : (splitAddEquiv n) ((splitAddEquiv n).symm a + x) = a + splitAddEquiv n x := by
        rw [map_add, AddEquiv.apply_symm_apply]
      exact h1.symm
    change Measure.map (fun x : E (n + 1) ↦ a + splitEquiv n x) volume = _
    rw [hcomp, ← Measure.map_map (splitEquiv n).measurable (measurable_const_add _),
      map_add_left_eq_self]
  haveI : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro K hK
    rw [Measure.map_apply (splitEquiv n).measurable hK.isClosed.measurableSet]
    have hpre : (splitEquiv n) ⁻¹' K = (splitEquiv n).symm '' K := by
      ext x
      constructor
      · intro hx; exact ⟨splitEquiv n x, hx, (splitEquiv n).left_inv x⟩
      · rintro ⟨p, hp, rfl⟩; simpa [(splitEquiv n).right_inv p] using hp
    rw [hpre]
    exact (hK.image continuous_splitCons).measure_lt_top
  haveI : μ.IsOpenPosMeasure := by
    constructor
    intro U hU hUne
    rw [Measure.map_apply (splitEquiv n).measurable hU.measurableSet]
    have hopen : IsOpen ((splitEquiv n) ⁻¹' U) := hU.preimage hcont_to
    obtain ⟨p, hp⟩ := hUne
    have hne : ((splitEquiv n) ⁻¹' U).Nonempty := ⟨(splitEquiv n).symm p, by
      simp only [mem_preimage, (splitEquiv n).right_inv]; exact hp⟩
    exact hopen.measure_ne_zero volume hne
  haveI : μ.IsAddHaarMeasure := {}
  have hsmul := Measure.isAddLeftInvariant_eq_smul μ ν
  let P_n : Set (E n) := parallelepiped ℝ (EuclideanSpace.basisFun (Fin n) ℝ)
  let S : Set (ℝ × E n) := Icc (0 : ℝ) 1 ×ˢ P_n
  have hP_meas : MeasurableSet P_n := by
    have hP_eq : P_n = ⋂ i : Fin n, (fun x : E n ↦ (x i : ℝ)) ⁻¹' Icc 0 1 := by
      ext x; simp [P_n, mem_parallelepiped_basisFun]
    rw [hP_eq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (continuous_coord i).measurable
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod hP_meas
  have hpreS : (splitEquiv n) ⁻¹' S = parallelepiped ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) := by
    ext ξ
    simp only [mem_preimage, S, mem_prod, P_n, mem_parallelepiped_basisFun]
    constructor
    · rintro ⟨h0, ht⟩ i
      exact Fin.cases h0 ht i
    · intro h
      exact ⟨h 0, fun i ↦ h i.succ⟩
  have hμS : μ S = 1 := by
    rw [Measure.map_apply (splitEquiv n).measurable hS_meas, hpreS]
    exact (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).volume_parallelepiped
  have hνS : ν S = 1 := by
    rw [Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).volume_parallelepiped
  have hS_eq := congrArg (fun m ↦ m S) hsmul
  rw [hμS, Measure.smul_apply, hνS, ENNReal.smul_def, smul_eq_mul, mul_one] at hS_eq
  have hc : Measure.addHaarScalarFactor μ ν = 1 := by
    simpa using hS_eq.symm
  rw [hsmul, hc, one_smul]

private lemma integrable_exp_neg_mul_norm_sq {n : ℕ} {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : E n ↦ Real.exp (-α * ‖x‖ ^ 2)) volume := by
  induction n with
  | zero =>
    haveI : Subsingleton (E 0) := ⟨fun x y ↦ by ext i; exact Fin.elim0 i⟩
    haveI : Finite (E 0) := Finite.of_subsingleton
    haveI : CompactSpace (E 0) := Finite.compactSpace
    have hcont : Continuous (fun x : E 0 ↦ Real.exp (-α * ‖x‖ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  | succ n ih =>
    have hprod : Integrable (fun p : ℝ × E n ↦
        Real.exp (-α * p.1 ^ 2) * Real.exp (-α * ‖p.2‖ ^ 2)) (volume.prod volume) :=
      (integrable_exp_neg_mul_sq hα).mul_prod ih
    have hcomp := ((volume_preserving_splitEquiv n).integrable_comp_emb
      (splitEquiv n).measurableEmbedding).mpr hprod
    refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_def, splitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [← Real.exp_add, norm_sq_eq_head_add_tail]
    congr 1; ring

private lemma charFun_eq_integral {n : ℕ} (μ : Measure (E n)) (ξ : E n) :
    charFun μ ξ = ∫ x, Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) ∂μ := by
  exact charFun_apply ξ

private lemma integral_cexp_inner_mul_exp_neg_sq {n : ℕ} {α : ℝ} (hα : 0 < α) (v : E n) :
    ∫ η : E n, Complex.exp ((inner ℝ v η : ℝ) * Complex.I) *
      ((Real.exp (-α * ‖η‖ ^ 2) : ℝ) : ℂ) =
    (((Real.pi / α) ^ ((n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * α)) : ℝ) : ℂ) := by
  set t : ℝ := √(2 * α)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
  have hJ := J_eq_fourier (Measure.dirac v) (Measure.dirac (0 : E n)) ht
  have hcf_v : ∀ ξ : E n,
      charFun (Measure.dirac v) ξ = Complex.exp ((inner ℝ v ξ : ℝ) * Complex.I) := by
    intro ξ
    rw [charFun_eq_integral, integral_dirac]
  have hcf_0 : ∀ ξ : E n, charFun (Measure.dirac (0 : E n)) ξ = 1 := by
    intro ξ
    rw [charFun_eq_integral, integral_dirac]
    simp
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
      ∫ η : E n, Complex.exp ((inner ℝ v η : ℝ) * Complex.I) *
        ((Real.exp (-α * ‖η‖ ^ 2) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    beta_reduce
    rw [hcf_v ξ, hcf_0 ξ, map_one, mul_one, ht2]
    have hexp : -(2 * α * ‖ξ‖ ^ 2) / 2 = -α * ‖ξ‖ ^ 2 := by ring
    rw [hexp]
  rw [hLHS, hRHS] at hJ
  have hinv : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_div,
      add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  have hmul := congrArg (fun z : ℂ ↦ (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * z) hJ
  rw [← mul_assoc, hinv, one_mul] at hmul
  rw [← hmul, ← Complex.ofReal_mul]
  congr 1
  have hfac : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * α) ^ (-(n : ℝ) / 2) =
      (Real.pi / α) ^ ((n : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [← mul_assoc, hfac]

private lemma lintegral_comp_smul_E {n : ℕ} {c : ℝ} (hc : c ≠ 0) (f : E n → ℝ≥0∞) :
    ∫⁻ B : E n, f (c • B) = ENNReal.ofReal (|c| ^ (-(n : ℝ))) * ∫⁻ ζ : E n, f ζ := by
  let e : E n ≃ᵐ E n :=
    { toFun := fun B ↦ c • B
      invFun := fun ζ ↦ c⁻¹ • ζ
      left_inv := fun B ↦ inv_smul_smul₀ hc B
      right_inv := fun ζ ↦ smul_inv_smul₀ hc ζ
      measurable_toFun := (continuous_const.smul continuous_id).measurable
      measurable_invFun := (continuous_const.smul continuous_id).measurable }
  have hdim : Module.finrank ℝ (E n) = n := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
      Fintype.card_fin]
  have hmap : Measure.map e (volume : Measure (E n)) =
      ENNReal.ofReal (|c| ^ (-(n : ℝ))) • (volume : Measure (E n)) := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = (fun x : E n ↦ c • x) ⁻¹' s := rfl
    rw [hpre, Measure.addHaar_preimage_smul _ hc, hdim]
    congr 2
    rw [abs_inv, abs_pow, Real.rpow_neg (abs_nonneg c), Real.rpow_natCast]
  calc ∫⁻ B : E n, f (c • B)
      = ∫⁻ ζ : E n, f ζ ∂(Measure.map e volume) := (lintegral_map_equiv f e).symm
    _ = ∫⁻ ζ : E n, f ζ ∂(ENNReal.ofReal (|c| ^ (-(n : ℝ))) • volume) := by rw [hmap]
    _ = ENNReal.ofReal (|c| ^ (-(n : ℝ))) * ∫⁻ ζ : E n, f ζ := by rw [lintegral_smul_measure, smul_eq_mul]

private lemma charFun_continuous_and_norm_le {n : ℕ} (μ : Measure (E n)) [IsFiniteMeasure μ] :
    Continuous (charFun μ) ∧ ∀ ξ, ‖charFun μ ξ‖ ≤ (μ univ).toReal := by
  constructor
  · rw [show charFun μ = fun ξ ↦ ∫ x, Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) ∂μ from
      funext (charFun_eq_integral μ)]
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro ξ
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    · intro ξ
      refine ae_of_all _ fun x ↦ ?_
      rw [Complex.norm_exp_ofReal_mul_I]
    · refine ae_of_all _ fun x ↦ ?_
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const)
  · intro ξ
    rw [charFun_eq_integral]
    calc ‖∫ x, Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) ∂μ‖
        ≤ ∫ x, ‖Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ _x, (1 : ℝ) ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ Complex.norm_exp_ofReal_mul_I _)
      _ = (μ univ).toReal := by simp [Measure.real]

private lemma inner_splitCons {n : ℕ} (a₁ a₂ : ℝ) (v₁ v₂ : E n) :
    inner ℝ (splitCons a₁ v₁) (splitCons a₂ v₂) = a₁ * a₂ + inner ℝ v₁ v₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  congr 1
  · change inner ℝ a₁ a₂ = a₁ * a₂
    exact Real.inner_apply a₁ a₂

private lemma inner_eq_head_add_tail {n : ℕ} (x y : E (n + 1)) :
    inner ℝ x y = x 0 * y 0 + inner ℝ (tailE x) (tailE y) := by
  have hx : x = splitCons (x 0) (tailE x) := ((splitEquiv n).left_inv x).symm
  have hy : y = splitCons (y 0) (tailE y) := ((splitEquiv n).left_inv y).symm
  conv_lhs => rw [hx, hy]
  exact inner_splitCons (x 0) (y 0) (tailE x) (tailE y)

private lemma PA_stack_zero (B : E k) (w : Mat k j) (z : Z k (j + 1)) :
    PA (stack B w) z 0 = z.2 0 - inner ℝ B z.1 := by
  change z.2 0 - ∑ i : Fin k, stack B w 0 i * z.1 i = z.2 0 - inner ℝ B z.1
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change B i * z.1 i = inner ℝ (B i) (z.1 i)
  exact (Real.inner_apply _ _).symm

private lemma tailE_PA_stack (B : E k) (w : Mat k j) (z : Z k (j + 1)) :
    tailE (PA (stack B w) z) = hypProj w z := by
  ext l
  change z.2 l.succ - ∑ i : Fin k, stack B w l.succ i * z.1 i =
    z.2 l.succ - ∑ i : Fin k, w l i * z.1 i
  rfl

private lemma integrable_FtrPart_integrand {a lam r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (A : Mat k (j + 1)) (y : E (j + 1)) :
    Integrable (fun ξ : E (j + 1) ↦
      charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
        ((Real.exp (-a * r ^ 2 * ‖ξ‖ ^ 2) *
          (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2)) : ℝ) : ℂ)) volume := by
  have hPA : Continuous (PA A) :=
    continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
  haveI : IsFiniteMeasure (ρ.map (PA A)) := by
    constructor
    rw [Measure.map_apply hPA.measurable MeasurableSet.univ, preimage_univ]
    exact measure_lt_top ρ univ
  have hcf := charFun_continuous_and_norm_le (ρ.map (PA A))
  have hcont : Continuous (fun ξ : E (j + 1) ↦
      charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
        ((Real.exp (-a * r ^ 2 * ‖ξ‖ ^ 2) *
          (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2)) : ℝ) : ℂ)) := by
    have h1 : Continuous (fun ξ : E (j + 1) ↦
        Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).neg.mul
          continuous_const)
    have h2 : Continuous (fun ξ : E (j + 1) ↦
        Real.exp (-a * r ^ 2 * ‖ξ‖ ^ 2) *
          (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2))) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        (continuous_const.sub
          (continuous_smoothTransition.comp
            (continuous_const.sub ((continuous_const.mul (continuous_coord 0)).pow 2))))
    exact (hcf.1.mul h1).mul (Complex.continuous_ofReal.comp h2)
  have hdom : Integrable (fun ξ : E (j + 1) ↦
      ((ρ.map (PA A)) univ).toReal * Real.exp (-(a * r ^ 2) * ‖ξ‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_norm_sq (n := j + 1) (α := a * r ^ 2) (by positivity)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  have hexp : ‖Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)‖ = 1 := by
    simpa [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-(inner ℝ y ξ))
  have hst_nn : 0 ≤ 1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2) :=
    sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hst_le : 1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2) ≤ 1 :=
    sub_le_self 1 (Real.smoothTransition.nonneg _)
  rw [norm_mul, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hst_nn)]
  calc ‖charFun (ρ.map (PA A)) ξ‖ *
        (Real.exp (-a * r ^ 2 * ‖ξ‖ ^ 2) *
          (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2)))
      ≤ ((ρ.map (PA A)) univ).toReal * Real.exp (-a * r ^ 2 * ‖ξ‖ ^ 2) := by
        refine mul_le_mul (hcf.2 ξ) ?_ (mul_nonneg (Real.exp_pos _).le hst_nn)
          ENNReal.toReal_nonneg
        simpa using mul_le_mul_of_nonneg_left hst_le (Real.exp_pos _).le
    _ = ((ρ.map (PA A)) univ).toReal * Real.exp (-(a * r ^ 2) * ‖ξ‖ ^ 2) := by
        congr 2; ring

private lemma FtrPart_eq_integral_gaussSlice {a lam r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (B : E k) (w : Mat k j) (y : E (j + 1)) :
    FtrPart a lam r ρ (stack B w) y =
      (((Real.pi / a) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
        ∫ τ : ℝ, ((cutM a lam r τ : ℝ) : ℂ) *
          Complex.exp (-(y 0 * τ : ℝ) * Complex.I) *
          gaussSlice a B w r ρ (tailE y) τ := by
  have hPA_cont : Continuous (PA (stack B w)) :=
    continuous_snd.sub
      ((Matrix.toEuclideanLin (stack B w)).continuous_of_finiteDimensional.comp continuous_fst)
  haveI : IsFiniteMeasure (ρ.map (PA (stack B w))) := by
    constructor
    rw [Measure.map_apply hPA_cont.measurable MeasurableSet.univ, preimage_univ]
    exact measure_lt_top ρ univ
  have hcf_eq : ∀ (τ : ℝ) (η : E j),
      charFun (ρ.map (PA (stack B w))) (splitCons τ η) =
      ∫ z, Complex.exp (((z.2 0 - inner ℝ B z.1) * τ : ℝ) * Complex.I) *
        Complex.exp ((inner ℝ (hypProj w z) η : ℝ) * Complex.I) ∂ρ := by
    intro τ η
    rw [charFun_eq_integral]
    have hcont_exp : Continuous (fun x : E (j + 1) ↦
        Complex.exp ((inner ℝ x (splitCons τ η) : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
    rw [integral_map hPA_cont.measurable.aemeasurable hcont_exp.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    beta_reduce
    rw [inner_eq_head_add_tail, PA_stack_zero, tailE_PA_stack]
    have h1 : splitCons τ η 0 = τ := rfl
    have h2 : tailE (splitCons τ η) = η := by ext i; rfl
    rw [h1, h2, Complex.ofReal_add, add_mul, Complex.exp_add]
  let Φ : E (j + 1) → ℂ := fun ξ ↦
    charFun (ρ.map (PA (stack B w))) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
      ((Real.exp (-a * r ^ 2 * ‖ξ‖ ^ 2) *
        (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2)) : ℝ) : ℂ)
  have hΦ_int : Integrable Φ volume := integrable_FtrPart_integrand ha hr ρ (stack B w) y
  have hΦ_cont : Continuous Φ := by
    have hcf := (charFun_continuous_and_norm_le (ρ.map (PA (stack B w)))).1
    have h1 : Continuous (fun ξ : E (j + 1) ↦ Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).neg.mul
          continuous_const)
    have h2 : Continuous (fun ξ : E (j + 1) ↦
        Real.exp (-a * r ^ 2 * ‖ξ‖ ^ 2) *
          (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2))) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        (continuous_const.sub
          (continuous_smoothTransition.comp
            (continuous_const.sub ((continuous_const.mul (continuous_coord 0)).pow 2))))
    exact (hcf.mul h1).mul (Complex.continuous_ofReal.comp h2)
  have hΦ_prod_cont : Continuous (fun p : ℝ × E j ↦ Φ (splitCons p.1 p.2)) :=
    hΦ_cont.comp continuous_splitCons
  have hmap_eq := (volume_preserving_splitEquiv j).map_eq
  have hΦ_prod_int : Integrable (fun p : ℝ × E j ↦ Φ (splitCons p.1 p.2)) (volume.prod volume) := by
    rw [← hmap_eq, integrable_map_measure hΦ_prod_cont.aestronglyMeasurable
      (splitEquiv j).measurable.aemeasurable]
    refine hΦ_int.congr (ae_of_all _ fun ξ ↦ ?_)
    have hinv : splitCons (splitEquiv j ξ).1 (splitEquiv j ξ).2 = ξ :=
      (splitEquiv j).left_inv ξ
    exact (congrArg Φ hinv).symm
  have hsplit : FtrPart a lam r ρ (stack B w) y =
      ∫ τ : ℝ, ∫ η : E j, Φ (splitCons τ η) := by
    change ∫ ξ : E (j + 1), Φ ξ = _
    rw [← integral_prod _ hΦ_prod_int, ← hmap_eq,
      integral_map (splitEquiv j).measurable.aemeasurable hΦ_prod_cont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hinv : splitCons (splitEquiv j ξ).1 (splitEquiv j ξ).2 = ξ :=
      (splitEquiv j).left_inv ξ
    exact (congrArg Φ hinv).symm
  have hinner : ∀ τ : ℝ, ∫ η : E j, Φ (splitCons τ η) =
      (((Real.pi / a) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
        (((cutM a lam r τ : ℝ) : ℂ) *
          Complex.exp (-(y 0 * τ : ℝ) * Complex.I) *
          gaussSlice a B w r ρ (tailE y) τ) := by
    intro τ
    let G : E j → Z k (j + 1) → ℂ := fun η z ↦
      Complex.exp (((z.2 0 - inner ℝ B z.1) * τ : ℝ) * Complex.I) *
        Complex.exp ((inner ℝ (hypProj w z - tailE y) η : ℝ) * Complex.I) *
        ((Real.exp (-a * r ^ 2 * ‖η‖ ^ 2) : ℝ) : ℂ)
    have hG_int : Integrable (Function.uncurry G) (volume.prod ρ) := by
      have hcontG : Continuous (Function.uncurry G) := by
        have h1 : Continuous (fun p : E j × Z k (j + 1) ↦ ((p.2.2 0 : ℝ) - inner ℝ B p.2.1) * τ) :=
          ((continuous_head_sub_inner B).comp continuous_snd).mul continuous_const
        have h2 : Continuous (fun p : E j × Z k (j + 1) ↦ inner ℝ (hypProj w p.2 - tailE y) p.1) :=
          (((continuous_hypProj w).comp continuous_snd).sub continuous_const).inner continuous_fst
        have h3 : Continuous (fun p : E j × Z k (j + 1) ↦ Real.exp (-a * r ^ 2 * ‖p.1‖ ^ 2)) :=
          Real.continuous_exp.comp
            (continuous_const.mul ((continuous_fst.norm).pow 2))
        exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp h1).mul continuous_const)).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp h2).mul continuous_const))).mul
          (Complex.continuous_ofReal.comp h3)
      have hdom : Integrable (fun p : E j × Z k (j + 1) ↦
          Real.exp (-(a * r ^ 2) * ‖p.1‖ ^ 2) * (1 : ℝ)) (volume.prod ρ) :=
        (integrable_exp_neg_mul_norm_sq (n := j) (α := a * r ^ 2) (by positivity)).mul_prod
          (integrable_const (1 : ℝ))
      refine hdom.mono' hcontG.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      simp only [Function.uncurry, G, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_one]
      exact le_of_eq (by congr 1; ring)
    have hpt : ∀ η : E j, Φ (splitCons τ η) =
        ((cutM a lam r τ : ℝ) : ℂ) * Complex.exp (-(y 0 * τ : ℝ) * Complex.I) *
          ∫ z, G η z ∂ρ := by
      intro η
      simp only [Φ]
      rw [hcf_eq τ η, inner_eq_head_add_tail, norm_splitCons_sq]
      have h1 : splitCons τ η 0 = τ := rfl
      have h2 : tailE (splitCons τ η) = η := by ext i; rfl
      rw [h1, h2]
      have hexp_norm : Real.exp (-a * r ^ 2 * (τ ^ 2 + ‖η‖ ^ 2)) =
          Real.exp (-a * r ^ 2 * τ ^ 2) * Real.exp (-a * r ^ 2 * ‖η‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_norm]
      have hcut : Real.exp (-a * r ^ 2 * τ ^ 2) * Real.exp (-a * r ^ 2 * ‖η‖ ^ 2) *
          (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * τ) ^ 2)) =
          cutM a lam r τ * Real.exp (-a * r ^ 2 * ‖η‖ ^ 2) := by
        unfold cutM; ring
      rw [hcut, Complex.ofReal_mul]
      have hyexp : Complex.exp (-(y 0 * τ + inner ℝ (tailE y) η : ℝ) * Complex.I) =
          Complex.exp (-(y 0 * τ : ℝ) * Complex.I) *
            Complex.exp (-(inner ℝ (tailE y) η : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hyexp, ← integral_mul_const, ← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hsub : Complex.exp ((inner ℝ (hypProj w z) η : ℝ) * Complex.I) *
          Complex.exp (-(inner ℝ (tailE y) η : ℝ) * Complex.I) =
          Complex.exp ((inner ℝ (hypProj w z - tailE y) η : ℝ) * Complex.I) := by
        rw [← Complex.exp_add, inner_sub_left]
        congr 1; push_cast; ring
      simp only [G]
      rw [← hsub]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_integral_swap hG_int]
    have hz_eq : ∀ z : Z k (j + 1), ∫ η : E j, G η z =
        (((Real.pi / a) ^ ((j : ℝ) / 2) : ℝ) : ℂ) * ((r ^ (-(j : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (((z.2 0 - inner ℝ B z.1) * τ : ℝ) * Complex.I) *
            ((Real.exp (-‖tailE y - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) : ℝ) : ℂ)) := by
      intro z
      have hG_z : (fun η : E j ↦ G η z) = fun η ↦
          Complex.exp (((z.2 0 - inner ℝ B z.1) * τ : ℝ) * Complex.I) *
            (Complex.exp ((inner ℝ (hypProj w z - tailE y) η : ℝ) * Complex.I) *
              ((Real.exp (-(a * r ^ 2) * ‖η‖ ^ 2) : ℝ) : ℂ)) := by
        ext η
        have hexp : -a * r ^ 2 * ‖η‖ ^ 2 = -(a * r ^ 2) * ‖η‖ ^ 2 := by ring
        simp only [G]
        rw [hexp, mul_assoc]
      rw [hG_z, integral_const_mul,
        integral_cexp_inner_mul_exp_neg_sq (n := j) (α := a * r ^ 2) (by positivity)
          (hypProj w z - tailE y)]
      have hpref : (Real.pi / (a * r ^ 2)) ^ ((j : ℝ) / 2) =
          (Real.pi / a) ^ ((j : ℝ) / 2) * r ^ (-(j : ℝ)) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv (Real.pi / a),
          Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (sq_nonneg r), ← Real.rpow_natCast r 2,
          ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
        congr 2; push_cast; ring
      rw [hpref, norm_sub_rev (hypProj w z) (tailE y),
        show 4 * (a * r ^ 2) = 4 * a * r ^ 2 by ring]
      push_cast
      ring
    simp_rw [hz_eq]
    rw [integral_const_mul]
    unfold gaussSlice
    ring
  rw [hsplit]
  simp_rw [hinner]
  rw [integral_const_mul]

private lemma gaussSlice_half_eq_charFun_kappa {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (B : E k) (w : Mat k j) (b' : E j) (τ : ℝ) :
    gaussSlice (a / 2) B w r ρ b' τ = charFun (kappa a r w ρ b') (splitCons τ ((-τ) • B)) := by
  rw [charFun_eq_integral, kappa]
  have hcont_exp : Continuous (fun x : E (k + 1) ↦
      Complex.exp ((inner ℝ x (splitCons τ ((-τ) • B)) : ℝ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  rw [integral_map continuous_projZ.measurable.aemeasurable hcont_exp.aestronglyMeasurable]
  have hmeas_g : Measurable (fun z : Z k (j + 1) ↦
      ENNReal.ofReal (r ^ (-(j : ℝ)) *
        Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2)))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_const.sub (continuous_hypProj w)).norm.pow 2).neg).div_const _))).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_g
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  unfold gaussSlice
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le),
    Complex.real_smul]
  have hinner : inner ℝ (projZ z) (splitCons τ ((-τ) • B)) = (z.2 0 - inner ℝ B z.1) * τ := by
    simp only [projZ, inner_splitCons, real_inner_smul_right, real_inner_comm z.1 B]
    ring
  rw [hinner, show 4 * (a / 2) * r ^ 2 = 2 * a * r ^ 2 by ring]
  push_cast
  ring

/-! ### Gaussian integral and semigroup identity -/

private lemma integral_exp_neg_sq {n : ℕ} {α : ℝ} (hα : 0 < α) :
    ∫ x : E n, Real.exp (-α * ‖x‖ ^ 2) = (Real.pi / α) ^ ((n : ℝ) / 2) := by
  have h := integral_cexp_inner_mul_exp_neg_sq (n := n) hα 0
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

private lemma parallelogram_shifted {n : ℕ} (b b' x : E n) :
    ‖b - b'‖ ^ 2 + ‖b' - x‖ ^ 2 =
      2 * ‖b' - (2 : ℝ)⁻¹ • (b + x)‖ ^ 2 + ‖b - x‖ ^ 2 / 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have h1 : inner ℝ b' b = inner ℝ b b' := real_inner_comm _ _
  have h2 : inner ℝ x b' = inner ℝ b' x := real_inner_comm _ _
  have h3 : inner ℝ x b = inner ℝ b x := real_inner_comm _ _
  rw [h1, h2, h3]
  ring

private lemma integral_exp_mul_exp_eq {n : ℕ} {β : ℝ} (hβ : 0 < β) (b x : E n) :
    ∫ b' : E n, Real.exp (-‖b - b'‖ ^ 2 / (2 * β)) * Real.exp (-‖b' - x‖ ^ 2 / (2 * β)) =
      (Real.pi * β) ^ ((n : ℝ) / 2) * Real.exp (-‖b - x‖ ^ 2 / (4 * β)) := by
  have hpt : ∀ b' : E n,
      Real.exp (-‖b - b'‖ ^ 2 / (2 * β)) * Real.exp (-‖b' - x‖ ^ 2 / (2 * β)) =
        Real.exp (-‖b - x‖ ^ 2 / (4 * β)) *
          Real.exp (-(1 / β) * ‖b' - (2 : ℝ)⁻¹ • (b + x)‖ ^ 2) := by
    intro b'
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hp := parallelogram_shifted b b' x
    field_simp
    linarith
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun y : E n ↦ Real.exp (-(1 / β) * ‖y‖ ^ 2))
      ((2 : ℝ)⁻¹ • (b + x)),
    integral_exp_neg_sq (one_div_pos.mpr hβ)]
  rw [div_div_eq_mul_div, div_one, mul_comm]

/-! ### Elementary Cauchy--Schwarz for Bochner integrals -/

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w f : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w μ) (hwf_int : Integrable (fun x ↦ w x * f x) μ)
    (hwf2_int : Integrable (fun x ↦ w x * (f x) ^ 2) μ) :
    (∫ x, w x * f x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * (∫ x, w x * (f x) ^ 2 ∂μ) := by
  set A := ∫ x, w x ∂μ
  set B := ∫ x, w x * f x ∂μ
  set C := ∫ x, w x * (f x) ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have h1 : 0 ≤ ∫ x, (t ^ 2 * w x + 2 * t * (w x * f x) + w x * (f x) ^ 2) ∂μ :=
      integral_nonneg fun x ↦ by
        have : t ^ 2 * w x + 2 * t * (w x * f x) + w x * (f x) ^ 2 = w x * (t + f x) ^ 2 := by ring
        rw [this]
        exact mul_nonneg (hw x) (sq_nonneg _)
    have h2 : ∫ x, (t ^ 2 * w x + 2 * t * (w x * f x) + w x * (f x) ^ 2) ∂μ =
        A * t ^ 2 + 2 * B * t + C := by
      have h12 : Integrable (fun x ↦ t ^ 2 * w x + 2 * t * (w x * f x)) μ :=
        (hw_int.const_mul (t ^ 2)).add (hwf_int.const_mul (2 * t))
      rw [integral_add h12 hwf2_int,
        integral_add (hw_int.const_mul (t ^ 2)) (hwf_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
      ring
    linarith
  have hA : 0 ≤ A := integral_nonneg hw
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hB
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have := hquad (-(C + 1) / (2 * B))
      rw [hA0] at this
      have hmul : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp
      linarith
    rw [hA0, hB0]
    simp
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have := hquad (-B / A)
    have h1 : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = C - B ^ 2 / A := by
      field_simp
      ring
    rw [h1] at this
    have h2 : B ^ 2 / A ≤ C := by linarith
    rwa [div_le_iff₀ hApos, mul_comm] at h2

/-! ### Step 2: Regularity, semigroup decomposition, and sup removal -/

private lemma continuous_gaussSlice_joint {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (w : Mat k j) :
    Continuous (fun p : E k × E j × ℝ ↦ gaussSlice a p.1 w r ρ p.2.1 p.2.2) := by
  unfold gaussSlice
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro p
    have hc : Continuous (fun z : Z k (j + 1) ↦
        Complex.exp (((z.2 0 - inner ℝ p.1 z.1) * p.2.2 : ℝ) * Complex.I) *
          ((Real.exp (-‖p.2.1 - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) : ℝ) : ℂ)) := by
      have h1 : Continuous (fun z : Z k (j + 1) ↦ (z.2 0 - inner ℝ p.1 z.1) * p.2.2) :=
        (continuous_head_sub_inner p.1).mul continuous_const
      have h2 : Continuous (fun z : Z k (j + 1) ↦
          Real.exp (-‖p.2.1 - hypProj w z‖ ^ 2 / (4 * a * r ^ 2))) :=
        Real.continuous_exp.comp
          ((((continuous_const.sub (continuous_hypProj w)).norm.pow 2).neg).div_const _)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp h1).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp h2)
    exact hc.aestronglyMeasurable
  · intro p
    refine ae_of_all _ fun z ↦ ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.mpr ?_
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  · refine ae_of_all _ fun z ↦ ?_
    have h1 : Continuous (fun p : E k × E j × ℝ ↦ (z.2 0 - inner ℝ p.1 z.1) * p.2.2) :=
      (continuous_const.sub (continuous_fst.inner continuous_const)).mul
        (continuous_snd.comp continuous_snd)
    have h2 : Continuous (fun p : E k × E j × ℝ ↦
        Real.exp (-‖p.2.1 - hypProj w z‖ ^ 2 / (4 * a * r ^ 2))) :=
      Real.continuous_exp.comp
        (((((continuous_fst.comp continuous_snd).sub continuous_const).norm.pow 2).neg).div_const _)
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp h2)

private lemma norm_gaussSlice_le_const {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (B : E k) (w : Mat k j) (b' : E j) (τ : ℝ) :
    ‖gaussSlice a B w r ρ b' τ‖ ≤ r ^ (-(j : ℝ)) * (ρ univ).toReal := by
  unfold gaussSlice
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
  calc ‖∫ z, Complex.exp (((z.2 0 - inner ℝ B z.1) * τ : ℝ) * Complex.I) *
          ((Real.exp (-‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) : ℝ) : ℂ) ∂ρ‖
      ≤ ∫ z, ‖Complex.exp (((z.2 0 - inner ℝ B z.1) * τ : ℝ) * Complex.I) *
          ((Real.exp (-‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) : ℝ) : ℂ)‖ ∂ρ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _z, (1 : ℝ) ∂ρ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const 1)
          (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_one_iff.mpr ?_
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    _ = (ρ univ).toReal := by simp [Measure.real]

private lemma exp_neg_dist_le_of_ball {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {b b₁ b' : E j} (hb : ‖b - b₁‖ ≤ (j : ℝ) * r) :
    Real.exp (-‖b - b'‖ ^ 2 / (2 * a * r ^ 2)) ≤
      Real.exp ((j : ℝ) ^ 2 / (2 * a)) * Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2)) := by
  have htri : ‖b₁ - b'‖ ≤ (j : ℝ) * r + ‖b - b'‖ := by
    calc ‖b₁ - b'‖ = ‖(b₁ - b) + (b - b')‖ := by abel_nf
      _ ≤ ‖b₁ - b‖ + ‖b - b'‖ := norm_add_le _ _
      _ = ‖b - b₁‖ + ‖b - b'‖ := by rw [norm_sub_rev]
      _ ≤ (j : ℝ) * r + ‖b - b'‖ := by linarith
  have hsq : ‖b₁ - b'‖ ^ 2 ≤ 2 * ((j : ℝ) * r) ^ 2 + 2 * ‖b - b'‖ ^ 2 := by
    nlinarith [norm_nonneg (b₁ - b'), norm_nonneg (b - b'),
      sq_nonneg ((j : ℝ) * r - ‖b - b'‖)]
  have hden : 0 < 4 * a * r ^ 2 := by positivity
  have hdiv : ‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2) ≤
      (2 * ((j : ℝ) * r) ^ 2 + 2 * ‖b - b'‖ ^ 2) / (4 * a * r ^ 2) :=
    div_le_div_of_nonneg_right hsq hden.le
  have hsimp : (2 * ((j : ℝ) * r) ^ 2 + 2 * ‖b - b'‖ ^ 2) / (4 * a * r ^ 2) =
      (j : ℝ) ^ 2 / (2 * a) + ‖b - b'‖ ^ 2 / (2 * a * r ^ 2) := by
    field_simp
    ring
  rw [hsimp] at hdiv
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_div]
  linarith

private lemma gaussSlice_eq_integral_half {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (B : E k) (w : Mat k j) (b : E j) (τ : ℝ) :
    gaussSlice a B w r ρ b τ =
      ((((Real.pi * a) ^ (-(j : ℝ) / 2) * r ^ (-(j : ℝ))) : ℝ) : ℂ) *
        ∫ b' : E j, ((Real.exp (-‖b - b'‖ ^ 2 / (2 * a * r ^ 2)) : ℝ) : ℂ) *
          gaussSlice (a / 2) B w r ρ b' τ := by
  have hβ : 0 < a * r ^ 2 := by positivity
  have hconv : ∀ z : Z k (j + 1),
      Real.exp (-‖b - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) =
        (Real.pi * a) ^ (-(j : ℝ) / 2) * r ^ (-(j : ℝ)) *
          ∫ b' : E j, Real.exp (-‖b - b'‖ ^ 2 / (2 * a * r ^ 2)) *
            Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2)) := by
    intro z
    have h := integral_exp_mul_exp_eq hβ b (hypProj w z)
    have hfac : (Real.pi * (a * r ^ 2)) ^ ((j : ℝ) / 2) =
        (Real.pi * a) ^ ((j : ℝ) / 2) * r ^ (j : ℝ) := by
      rw [← mul_assoc, Real.mul_rpow (by positivity) (sq_nonneg r),
        ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      congr 2
      push_cast
      field_simp
    have h1 : 2 * (a * r ^ 2) = 2 * a * r ^ 2 := by ring
    have h2 : 4 * (a * r ^ 2) = 4 * a * r ^ 2 := by ring
    rw [h1, h2, hfac] at h
    have hinv1 : (Real.pi * a) ^ (-(j : ℝ) / 2) * (Real.pi * a) ^ ((j : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
    have hinv2 : r ^ (-(j : ℝ)) * r ^ (j : ℝ) = 1 := by
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    rw [h]
    calc Real.exp (-‖b - hypProj w z‖ ^ 2 / (4 * a * r ^ 2))
        = 1 * 1 * Real.exp (-‖b - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) := by ring
      _ = ((Real.pi * a) ^ (-(j : ℝ) / 2) * (Real.pi * a) ^ ((j : ℝ) / 2)) *
            (r ^ (-(j : ℝ)) * r ^ (j : ℝ)) *
            Real.exp (-‖b - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) := by rw [hinv1, hinv2]
      _ = (Real.pi * a) ^ (-(j : ℝ) / 2) * r ^ (-(j : ℝ)) *
            ((Real.pi * a) ^ ((j : ℝ) / 2) * r ^ (j : ℝ) *
              Real.exp (-‖b - hypProj w z‖ ^ 2 / (4 * a * r ^ 2))) := by ring
  let F : Z k (j + 1) → E j → ℂ := fun z b' ↦
    Complex.exp (((z.2 0 - inner ℝ B z.1) * τ : ℝ) * Complex.I) *
      ((Real.exp (-‖b - b'‖ ^ 2 / (2 * a * r ^ 2)) : ℝ) : ℂ) *
      ((Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2)) : ℝ) : ℂ)
  have hF_int : Integrable (Function.uncurry F) (ρ.prod volume) := by
    have hcont : Continuous (Function.uncurry F) := by
      have h1 : Continuous (fun p : Z k (j + 1) × E j ↦ (p.1.2 0 - inner ℝ B p.1.1) * τ) :=
        ((continuous_head_sub_inner B).comp continuous_fst).mul continuous_const
      have h2 : Continuous (fun p : Z k (j + 1) × E j ↦
          Real.exp (-‖b - p.2‖ ^ 2 / (2 * a * r ^ 2))) :=
        Real.continuous_exp.comp
          ((((continuous_const.sub continuous_snd).norm.pow 2).neg).div_const _)
      have h3 : Continuous (fun p : Z k (j + 1) × E j ↦
          Real.exp (-‖p.2 - hypProj w p.1‖ ^ 2 / (2 * a * r ^ 2))) :=
        Real.continuous_exp.comp
          ((((continuous_snd.sub ((continuous_hypProj w).comp continuous_fst)).norm.pow 2).neg).div_const _)
      exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp h1).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp h2)).mul
        (Complex.continuous_ofReal.comp h3)
    have hdom_g : Integrable (fun b' : E j ↦ Real.exp (-‖b - b'‖ ^ 2 / (2 * a * r ^ 2))) volume := by
      have hα : 0 < 1 / (2 * a * r ^ 2) := by positivity
      have h0 := (integrable_exp_neg_mul_norm_sq (n := j) hα).comp_sub_left b
      refine h0.congr (ae_of_all _ fun b' ↦ ?_)
      congr 1
      ring
    refine ((integrable_const (1 : ℝ)).mul_prod hdom_g).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    show ‖F p.1 p.2‖ ≤ 1 * Real.exp (-‖b - p.2‖ ^ 2 / (2 * a * r ^ 2))
    rw [one_mul]
    simp only [F, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle : Real.exp (-‖p.2 - hypProj w p.1‖ ^ 2 / (2 * a * r ^ 2)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    simpa using mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  have hswap := integral_integral_swap hF_int
  unfold gaussSlice
  have hstep1 :
      ∫ z, Complex.exp (((z.2 0 - inner ℝ B z.1) * τ : ℝ) * Complex.I) *
        ((Real.exp (-‖b - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) : ℝ) : ℂ) ∂ρ =
      (((Real.pi * a) ^ (-(j : ℝ) / 2) * r ^ (-(j : ℝ)) : ℝ) : ℂ) *
        ∫ z, (∫ b' : E j, F z b') ∂ρ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    beta_reduce
    rw [hconv z, Complex.ofReal_mul ((Real.pi * a) ^ (-(j : ℝ) / 2) * r ^ (-(j : ℝ))),
      ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun b' ↦ ?_)
    simp only [F, Complex.ofReal_mul]
    ring
  rw [hstep1, hswap]
  have hstep2 :
      ((r ^ (-(j : ℝ)) : ℝ) : ℂ) *
        ((((Real.pi * a) ^ (-(j : ℝ) / 2) * r ^ (-(j : ℝ)) : ℝ) : ℂ) *
          ∫ b' : E j, ∫ z, F z b' ∂ρ) =
      ((((Real.pi * a) ^ (-(j : ℝ) / 2) * r ^ (-(j : ℝ)) : ℝ) : ℂ)) *
        ∫ b' : E j, ((Real.exp (-‖b - b'‖ ^ 2 / (2 * a * r ^ 2)) : ℝ) : ℂ) *
          (((r ^ (-(j : ℝ)) : ℝ) : ℂ) *
            ∫ z, Complex.exp (((z.2 0 - inner ℝ B z.1) * τ : ℝ) * Complex.I) *
              ((Real.exp (-‖b' - hypProj w z‖ ^ 2 / (4 * (a / 2) * r ^ 2)) : ℝ) : ℂ) ∂ρ) := by
    rw [← mul_assoc, mul_comm ((r ^ (-(j : ℝ)) : ℝ) : ℂ), mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun b' ↦ ?_)
    beta_reduce
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have h42 : 4 * (a / 2) * r ^ 2 = 2 * a * r ^ 2 := by ring
    rw [h42]
    simp only [F]
    ring
  exact hstep2

/-- Abstract Cauchy--Schwarz step: the square of a doubly weighted integral. -/
private lemma ofReal_sq_le_of_slices {n : ℕ} {w₁ S : ℝ → ℝ} {w₂ : E n → ℝ} {F : ℝ × E n → ℝ}
    {M₀ c₁ c₂ I₀ X : ℝ}
    (hw₁c : Continuous w₁) (hw₁n : ∀ τ, 0 ≤ w₁ τ) (hw₁i : Integrable w₁ volume)
    (hw₂c : Continuous w₂) (hw₂n : ∀ b, 0 ≤ w₂ b) (hw₂i : Integrable w₂ volume)
    (hFc : Continuous F) (hFn : ∀ p, 0 ≤ F p) (hFb : ∀ p, F p ≤ M₀)
    (hSn : ∀ τ, 0 ≤ S τ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hS : ∀ τ, S τ ≤ c₂ * ∫ b' : E n, w₂ b' * F (τ, b'))
    (hX0 : 0 ≤ X) (hX : X ≤ c₁ * ∫ τ : ℝ, w₁ τ * S τ)
    (hI : (∫ τ : ℝ, w₁ τ) * ∫ b' : E n, w₂ b' ≤ I₀) :
    ENNReal.ofReal (X ^ 2) ≤ ENNReal.ofReal ((c₁ * c₂) ^ 2 * I₀) *
      ∫⁻ b' : E n, ENNReal.ofReal (w₂ b') *
        ∫⁻ τ : ℝ, ENNReal.ofReal (w₁ τ * F (τ, b') ^ 2) := by
  have hWc : Continuous (fun p : ℝ × E n ↦ w₁ p.1 * w₂ p.2) :=
    (hw₁c.comp continuous_fst).mul (hw₂c.comp continuous_snd)
  have hWn : ∀ p : ℝ × E n, 0 ≤ w₁ p.1 * w₂ p.2 := fun p ↦ mul_nonneg (hw₁n _) (hw₂n _)
  have hWi : Integrable (fun p : ℝ × E n ↦ w₁ p.1 * w₂ p.2) (volume.prod volume) :=
    hw₁i.mul_prod hw₂i
  have hWF : Integrable (fun p : ℝ × E n ↦ w₁ p.1 * w₂ p.2 * F p) (volume.prod volume) := by
    refine (hWi.const_mul M₀).mono' (hWc.mul hFc).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hWn p) (hFn p)), mul_comm M₀]
    exact mul_le_mul_of_nonneg_left (hFb p) (hWn p)
  have hWF2 : Integrable (fun p : ℝ × E n ↦ w₁ p.1 * w₂ p.2 * F p ^ 2) (volume.prod volume) := by
    refine (hWi.const_mul (M₀ ^ 2)).mono' (hWc.mul (hFc.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hWn p) (sq_nonneg _)), mul_comm (M₀ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hFn p) (hFb p) 2) (hWn p)
  have hnn2 : ∀ p : ℝ × E n, 0 ≤ w₁ p.1 * w₂ p.2 * F p ^ 2 := fun p ↦
    mul_nonneg (hWn p) (sq_nonneg _)
  have hstep2 : ∫ τ : ℝ, w₁ τ * S τ ≤
      c₂ * ∫ p : ℝ × E n, w₁ p.1 * w₂ p.2 * F p ∂(volume.prod volume) := by
    rw [integral_prod _ hWF, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun τ ↦ mul_nonneg (hw₁n _) (hSn _))
      (hWF.integral_prod_left.const_mul _) (ae_of_all _ fun τ ↦ ?_)
    have h1 := mul_le_mul_of_nonneg_left (hS τ) (hw₁n τ)
    have h2 : ∫ b' : E n, w₁ τ * w₂ b' * F (τ, b') = w₁ τ * ∫ b' : E n, w₂ b' * F (τ, b') := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun b' ↦ mul_assoc _ _ _)
    calc w₁ τ * S τ ≤ w₁ τ * (c₂ * ∫ b' : E n, w₂ b' * F (τ, b')) := h1
      _ = c₂ * ∫ b' : E n, w₁ τ * w₂ b' * F (τ, b') := by rw [h2]; ring
  have hX' : X ≤ c₁ * c₂ * ∫ p : ℝ × E n, w₁ p.1 * w₂ p.2 * F p ∂(volume.prod volume) := by
    have h := mul_le_mul_of_nonneg_left hstep2 hc₁
    rw [← mul_assoc] at h
    exact hX.trans h
  have hcs := sq_integral_mul_le hWn hWi hWF hWF2
  have hW_bound : ∫ p : ℝ × E n, w₁ p.1 * w₂ p.2 ∂(volume.prod volume) ≤ I₀ := by
    rw [integral_prod_mul]
    exact hI
  have hWF2_nn : 0 ≤ ∫ p : ℝ × E n, w₁ p.1 * w₂ p.2 * F p ^ 2 ∂(volume.prod volume) :=
    integral_nonneg hnn2
  have hI₀ : 0 ≤ I₀ := (integral_nonneg hWn).trans hW_bound
  have hsq : X ^ 2 ≤ (c₁ * c₂) ^ 2 * I₀ *
      ∫ p : ℝ × E n, w₁ p.1 * w₂ p.2 * F p ^ 2 ∂(volume.prod volume) := by
    calc X ^ 2 ≤ (c₁ * c₂ * ∫ p : ℝ × E n, w₁ p.1 * w₂ p.2 * F p ∂(volume.prod volume)) ^ 2 :=
          pow_le_pow_left₀ hX0 hX' 2
      _ = (c₁ * c₂) ^ 2 * (∫ p : ℝ × E n, w₁ p.1 * w₂ p.2 * F p ∂(volume.prod volume)) ^ 2 :=
          mul_pow _ _ _
      _ ≤ (c₁ * c₂) ^ 2 * (I₀ *
            ∫ p : ℝ × E n, w₁ p.1 * w₂ p.2 * F p ^ 2 ∂(volume.prod volume)) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_right hW_bound hWF2_nn)) (sq_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  refine (ENNReal.ofReal_le_ofReal hsq).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hI₀)]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hWF2 (ae_of_all _ hnn2)]
  have hmeas : Measurable (fun p : ℝ × E n ↦ ENNReal.ofReal (w₁ p.1 * w₂ p.2 * F p ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp (hWc.mul (hFc.pow 2)).measurable
  rw [lintegral_prod_symm _ hmeas.aemeasurable]
  refine lintegral_congr fun b' ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun τ ↦ ?_
  rw [← ENNReal.ofReal_mul (hw₂n b')]
  congr 1
  ring

private lemma integrable_cutM {a lam r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (cutM a lam r) volume := by
  have h0 : Integrable (fun τ : ℝ ↦ Real.exp (-(a * r ^ 2) * τ ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  refine h0.mono' (continuous_cutM a lam r).aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cutM_nonneg _ _ _ _)]
  simpa [neg_mul] using cutM_le_exp a lam r τ

private lemma continuous_exp_dist_sq (s : ℝ) (b₁ : E j) :
    Continuous (fun b' : E j ↦ Real.exp (-‖b₁ - b'‖ ^ 2 / s)) :=
  Real.continuous_exp.comp ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)

private lemma integrable_exp_dist_sq {s : ℝ} (hs : 0 < s) (b₁ : E j) :
    Integrable (fun b' : E j ↦ Real.exp (-‖b₁ - b'‖ ^ 2 / s)) volume := by
  have h0 := (integrable_exp_neg_mul_norm_sq (n := j) (α := 1 / s) (by positivity)).comp_sub_left b₁
  refine h0.congr (ae_of_all _ fun b' ↦ ?_)
  beta_reduce
  congr 1; ring

/-- The product of the integrals of the two weights. -/
private lemma integral_cutM_mul_integral_exp_le {a lam r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (b₁ : E j) :
    (∫ τ : ℝ, cutM a lam r τ) * ∫ b' : E j, Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2)) ≤
      √(Real.pi / a) * r⁻¹ * ((4 * Real.pi * a) ^ ((j : ℝ) / 2) * r ^ (j : ℝ)) := by
  have hI1 : ∫ τ : ℝ, cutM a lam r τ ≤ √(Real.pi / a) * r⁻¹ := by
    have hle : ∫ τ : ℝ, cutM a lam r τ ≤ ∫ τ : ℝ, Real.exp (-(a * r ^ 2) * τ ^ 2) := by
      refine integral_mono (integrable_cutM ha hr) (integrable_exp_neg_mul_sq (by positivity))
        fun τ ↦ ?_
      simpa [neg_mul] using cutM_le_exp a lam r τ
    rw [integral_gaussian] at hle
    have hsq : √(Real.pi / (a * r ^ 2)) = √(Real.pi / a) * r⁻¹ := by
      rw [div_mul_eq_div_div, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le, div_eq_mul_inv]
    rwa [hsq] at hle
  have hI2 : ∫ b' : E j, Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2)) =
      (4 * Real.pi * a) ^ ((j : ℝ) / 2) * r ^ (j : ℝ) := by
    have heq : (fun b' : E j ↦ Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) =
        fun b' ↦ Real.exp (-(1 / (4 * a * r ^ 2)) * ‖b' - b₁‖ ^ 2) := by
      ext b'
      rw [norm_sub_rev b₁ b']
      congr 1; ring
    rw [heq, integral_sub_right_eq_self
        (fun y : E j ↦ Real.exp (-(1 / (4 * a * r ^ 2)) * ‖y‖ ^ 2)) b₁,
      integral_exp_neg_sq (by positivity)]
    rw [div_div_eq_mul_div, div_one,
      show Real.pi * (4 * a * r ^ 2) = (4 * Real.pi * a) * r ^ 2 by ring,
      Real.mul_rpow (by positivity) (sq_nonneg r), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le]
    congr 2; push_cast; ring
  rw [hI2]
  exact mul_le_mul_of_nonneg_right hI1 (by positivity)

private lemma continuous_fix_fst {X Y T V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] [TopologicalSpace V] {G : X → Y → T → V}
    (hG : Continuous (fun p : X × Y × T ↦ G p.1 p.2.1 p.2.2)) (x : X) :
    Continuous (fun p : T × Y ↦ G x p.2 p.1) :=
  hG.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))

private lemma continuous_gaussSlice_pair {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (B : E k) (w : Mat k j) :
    Continuous (fun p : ℝ × E j ↦ gaussSlice a B w r ρ p.2 p.1) := by
  exact continuous_fix_fst (G := fun (B : E k) (b : E j) (τ : ℝ) ↦ gaussSlice a B w r ρ b τ)
    (continuous_gaussSlice_joint ha hr ρ w) B

/-- The supremum over `b` is removed from the slice. -/
private lemma norm_gaussSlice_le_integral_half {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (B : E k) (w : Mat k j) {b b₁ : E j} (hb : ‖b - b₁‖ ≤ (j : ℝ) * r) (τ : ℝ) :
    ‖gaussSlice a B w r ρ b τ‖ ≤
      (Real.pi * a) ^ (-(j : ℝ) / 2) * r ^ (-(j : ℝ)) * Real.exp ((j : ℝ) ^ 2 / (2 * a)) *
        ∫ b' : E j, Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2)) *
          ‖gaussSlice (a / 2) B w r ρ b' τ‖ := by
  have hc : 0 < (Real.pi * a) ^ (-(j : ℝ) / 2) * r ^ (-(j : ℝ)) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hr _)
  rw [gaussSlice_eq_integral_half ha hr ρ B w b τ, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc, mul_assoc _ (Real.exp ((j : ℝ) ^ 2 / (2 * a)))]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have hsl : Continuous (fun b' : E j ↦ ‖gaussSlice (a / 2) B w r ρ b' τ‖) := by
    have h1 : Continuous (fun b' : E j ↦ ((τ, b') : ℝ × E j)) :=
      continuous_const.prodMk continuous_id
    exact ((continuous_gaussSlice_pair (half_pos ha) hr ρ B w).comp h1).norm
  have hint_rhs : Integrable (fun b' : E j ↦ Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2)) *
      ‖gaussSlice (a / 2) B w r ρ b' τ‖) volume := by
    refine ((integrable_exp_dist_sq (by positivity : 0 < 4 * a * r ^ 2) b₁).const_mul
      (r ^ (-(j : ℝ)) * (ρ univ).toReal)).mono'
      ((continuous_exp_dist_sq _ b₁).mul hsl).aestronglyMeasurable (ae_of_all _ fun b' ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
      mul_comm (r ^ (-(j : ℝ)) * (ρ univ).toReal)]
    exact mul_le_mul_of_nonneg_left (norm_gaussSlice_le_const (half_pos ha) hr ρ B w b' τ)
      (Real.exp_pos _).le
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hint_rhs.const_mul _)
    (ae_of_all _ fun b' ↦ ?_)
  beta_reduce
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_neg_dist_le_of_ball ha hr hb) (norm_nonneg _)

private lemma norm_FtrPart_le_integral {a lam r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (B : E k) (w : Mat k j) (y : E (j + 1)) :
    ‖FtrPart a lam r ρ (stack B w) y‖ ≤ (Real.pi / a) ^ ((j : ℝ) / 2) *
      ∫ τ : ℝ, cutM a lam r τ * ‖gaussSlice a B w r ρ (tailE y) τ‖ := by
  rw [FtrPart_eq_integral_gaussSlice ha hr ρ B w y, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  have hexp : ‖Complex.exp (-(y 0 * τ : ℝ) * Complex.I)‖ = 1 := by
    simpa [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-(y 0 * τ))
  beta_reduce
  rw [norm_mul, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (cutM_nonneg _ _ _ _)]

private lemma norm_FtrPart_sq_le {a lam r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (B : E k) (w : Mat k j) (b₁ : E j) (y : E (j + 1))
    (hy : ‖tailE y - b₁‖ ≤ (j : ℝ) * r) :
    ENNReal.ofReal (‖FtrPart a lam r ρ (stack B w) y‖ ^ 2) ≤
      ENNReal.ofReal (((Real.pi / a) ^ ((j : ℝ) / 2) * (Real.pi * a) ^ (-(j : ℝ) / 2) *
        Real.exp ((j : ℝ) ^ 2 / (2 * a))) ^ 2 *
        √(Real.pi / a) * (4 * Real.pi * a) ^ ((j : ℝ) / 2) * r⁻¹ * r ^ (-(j : ℝ))) *
      ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
        ∫⁻ τ : ℝ, ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) B w r ρ b' τ‖ ^ 2) := by
  have hmain := ofReal_sq_le_of_slices
    (F := fun p : ℝ × E j ↦ ‖gaussSlice (a / 2) B w r ρ p.2 p.1‖)
    (S := fun τ ↦ ‖gaussSlice a B w r ρ (tailE y) τ‖)
    (continuous_cutM a lam r) (cutM_nonneg a lam r) (integrable_cutM ha hr)
    (continuous_exp_dist_sq (4 * a * r ^ 2) b₁) (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_dist_sq (by positivity) b₁)
    (continuous_gaussSlice_pair (half_pos ha) hr ρ B w).norm (fun _ ↦ norm_nonneg _)
    (fun p ↦ norm_gaussSlice_le_const (half_pos ha) hr ρ B w p.2 p.1)
    (fun _ ↦ norm_nonneg _)
    (by positivity : 0 ≤ (Real.pi / a) ^ ((j : ℝ) / 2))
    (by positivity : 0 ≤ (Real.pi * a) ^ (-(j : ℝ) / 2) * r ^ (-(j : ℝ)) *
      Real.exp ((j : ℝ) ^ 2 / (2 * a)))
    (norm_gaussSlice_le_integral_half ha hr ρ B w hy)
    (norm_nonneg _) (norm_FtrPart_le_integral ha hr ρ B w y)
    (integral_cutM_mul_integral_exp_le ha hr b₁)
  refine hmain.trans (le_of_eq ?_)
  congr 2
  have h3 : (r ^ (-(j : ℝ))) ^ 2 * r ^ (j : ℝ) = r ^ (-(j : ℝ)) := by
    rw [sq, mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
  generalize (Real.pi / a) ^ ((j : ℝ) / 2) = x₁
  generalize (Real.pi * a) ^ (-(j : ℝ) / 2) = x₂
  generalize Real.exp ((j : ℝ) ^ 2 / (2 * a)) = x₃
  generalize (4 * Real.pi * a) ^ ((j : ℝ) / 2) = x₄
  calc (x₁ * (x₂ * r ^ (-(j : ℝ)) * x₃)) ^ 2 * (√(Real.pi / a) * r⁻¹ * (x₄ * r ^ (j : ℝ)))
      = (x₁ * x₂ * x₃) ^ 2 * √(Real.pi / a) * x₄ * r⁻¹ *
          ((r ^ (-(j : ℝ))) ^ 2 * r ^ (j : ℝ)) := by ring
    _ = _ := by rw [h3]

/-! ### Step 3: Integrating over `B` in the box via `kappa` and `J_eq_fourier` -/

private lemma isFiniteMeasure_kappa {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (w : Mat k j) (b' : E j) :
    IsFiniteMeasure (kappa a r w ρ b') := by
  constructor
  rw [kappa, Measure.map_apply continuous_projZ.measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  calc ∫⁻ z, ENNReal.ofReal (r ^ (-(j : ℝ)) * Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2))) ∂ρ
      ≤ ∫⁻ _z, ENNReal.ofReal (r ^ (-(j : ℝ))) ∂ρ := by
        refine lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_
        have hle : Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2)) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr.le (-(j : ℝ)))
    _ = ENNReal.ofReal (r ^ (-(j : ℝ))) * ρ univ := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ univ)

private lemma kappa_univ_toReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (w : Mat k j) (b' : E j) :
    ((kappa a r w ρ b') univ).toReal = hypDensity (1 / (2 * a)) r 1 w ρ b' := by
  rw [kappa, Measure.map_apply continuous_projZ.measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun z ↦ r ^ (-(j : ℝ)) *
      Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2))) ρ := by
    have h0 := integrable_exp_hypProj (1 / (2 * a)) r (by positivity) w ρ b'
    refine (h0.const_mul (r ^ (-(j : ℝ)))).congr (ae_of_all _ fun z ↦ ?_)
    congr 2; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z ↦
    mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le)]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun z ↦
    mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le)]
  rw [integral_const_mul, hypDensity_one_eq]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  congr 1; ring

private lemma integral_norm_charFun_sq_mul_exp {n : ℕ} (κ : Measure (E n)) [IsFiniteMeasure κ]
    {t : ℝ} (ht : 0 < t) :
    ∫ ξ : E n, ‖charFun κ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ)) *
        ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂κ ∂κ := by
  have hJ := J_eq_fourier κ κ ht
  have hint : (∫ ξ : E n, charFun κ ξ * (starRingEnd ℂ) (charFun κ ξ) *
      (Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ)) =
      ((∫ ξ : E n, ‖charFun κ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    beta_reduce
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  rw [hint, ← Complex.ofReal_mul] at hJ
  have hR := Complex.ofReal_injective hJ
  have hinv : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero]
  have hmul := congrArg (fun x ↦ (2 * Real.pi) ^ ((n : ℝ) / 2) * x) hR
  rw [← mul_assoc, hinv, one_mul] at hmul
  rw [← hmul, J, gE, mul_assoc]

private lemma measurableSet_box_E (b₀ : ℝ) : MeasurableSet {B : E k | ∀ i, |B i| ≤ b₀} := by
  have heq : {B : E k | ∀ i, |B i| ≤ b₀} = ⋂ i : Fin k, {B : E k | |B i| ≤ b₀} := by
    ext B; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le (continuous_abs.comp (continuous_coord i)) continuous_const).measurableSet

private lemma norm_sq_le_of_mem_box_E {b₀ : ℝ} (hb : 0 ≤ b₀) {B : E k}
    (hB : ∀ i, |B i| ≤ b₀) : ‖B‖ ^ 2 ≤ (k : ℝ) * b₀ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin k, ‖B i‖ ^ 2
      ≤ ∑ _i : Fin k, b₀ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB i) 2
    _ = (k : ℝ) * b₀ ^ 2 := by simp

private lemma lintegral_box_gaussSlice_sq_le {a lam r b₀ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hb : 0 < b₀)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (w : Mat k j) (b' : E j) :
    let a' := a / (1 + (k : ℝ) * b₀ ^ 2)
    ∫⁻ B in {B : E k | ∀ i, |B i| ≤ b₀},
      ∫⁻ τ : ℝ, ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) B w r ρ b' τ‖ ^ 2) ≤
    ENNReal.ofReal ((2 * Real.pi) ^ (((k + 1 : ℕ) : ℝ) / 2) *
      (2 * a') ^ (-((k + 1 : ℕ) : ℝ) / 2) *
      r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) *
      ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2))
        ∂(kappa a r w ρ b') ∂(kappa a r w ρ b')) := by
  intro a'
  have ha' : 0 < a' := by positivity
  set t : ℝ := √(2 * a') * r
  have ht : 0 < t := by positivity
  have ht2 : t ^ 2 = 2 * a' * r ^ 2 := by
    simp only [t, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * a')]
  set κ := kappa a r w ρ b'
  haveI : IsFiniteMeasure κ := isFiniteMeasure_kappa ha hr ρ w b'
  set boxK : Set (E k) := {B : E k | ∀ i, |B i| ≤ b₀}
  have hmeas_int : Measurable (fun p : E k × ℝ ↦
      ENNReal.ofReal (cutM a lam r p.2 * ‖gaussSlice (a / 2) p.1 w r ρ b' p.2‖ ^ 2)) := by
    have hcont := continuous_gaussSlice_joint (half_pos ha) hr ρ w
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    exact (((continuous_cutM a lam r).comp continuous_snd).mul
      ((hcont.norm.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).pow 2)).measurable
  rw [lintegral_lintegral_swap hmeas_int.aemeasurable]
  -- Pointwise bound for each τ
  have hτ_le : ∀ τ : ℝ,
      ∫⁻ B in boxK, ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) B w r ρ b' τ‖ ^ 2) ≤
      ENNReal.ofReal (r ^ ((k : ℝ) * (1 - lam))) *
        ∫⁻ ζ : E k, ENNReal.ofReal (‖charFun κ (splitCons τ ζ)‖ ^ 2 *
          Real.exp (-(t ^ 2 * ‖splitCons τ ζ‖ ^ 2) / 2)) := by
    intro τ
    by_cases hτ : |τ| ≤ r ^ (lam - 1)
    · have h0 : cutM a lam r τ = 0 := cutM_eq_zero_of_abs_le hr hτ
      simp [h0]
    · push_neg at hτ
      have hτ_pos : 0 < |τ| := lt_trans (Real.rpow_pos_of_pos hr _) hτ
      have hτ_ne : -τ ≠ 0 := neg_ne_zero.mpr (abs_pos.mp hτ_pos)
      calc ∫⁻ B in boxK, ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) B w r ρ b' τ‖ ^ 2)
          ≤ ∫⁻ B in boxK, ENNReal.ofReal (‖charFun κ (splitCons τ ((-τ) • B))‖ ^ 2 *
              Real.exp (-(t ^ 2 * ‖splitCons τ ((-τ) • B)‖ ^ 2) / 2)) := by
            refine setLIntegral_mono' (measurableSet_box_E b₀) fun B hB ↦ ?_
            rw [gaussSlice_half_eq_charFun_kappa ha hr ρ B w b' τ, mul_comm]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
            refine (cutM_le_exp a lam r τ).trans (Real.exp_le_exp.mpr ?_)
            have hB2 := norm_sq_le_of_mem_box_E hb.le hB
            have hsc : ‖splitCons τ ((-τ) • B)‖ ^ 2 = τ ^ 2 + τ ^ 2 * ‖B‖ ^ 2 := by
              rw [norm_splitCons_sq, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
            rw [ht2, hsc]
            have hle1 : τ ^ 2 + τ ^ 2 * ‖B‖ ^ 2 ≤ (1 + (k : ℝ) * b₀ ^ 2) * τ ^ 2 := by
              nlinarith [sq_nonneg τ]
            have hle2 : a' * (τ ^ 2 + τ ^ 2 * ‖B‖ ^ 2) ≤ a * τ ^ 2 := by
              have hden : (0 : ℝ) < 1 + (k : ℝ) * b₀ ^ 2 := by positivity
              have : a' * ((1 + (k : ℝ) * b₀ ^ 2) * τ ^ 2) = a * τ ^ 2 := by
                simp only [a']; field_simp
              linarith [mul_le_mul_of_nonneg_left hle1 ha'.le]
            nlinarith [sq_nonneg r]
        _ ≤ ∫⁻ B : E k, ENNReal.ofReal (‖charFun κ (splitCons τ ((-τ) • B))‖ ^ 2 *
              Real.exp (-(t ^ 2 * ‖splitCons τ ((-τ) • B)‖ ^ 2) / 2)) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (|-τ| ^ (-(k : ℝ))) *
              ∫⁻ ζ : E k, ENNReal.ofReal (‖charFun κ (splitCons τ ζ)‖ ^ 2 *
                Real.exp (-(t ^ 2 * ‖splitCons τ ζ‖ ^ 2) / 2)) :=
            lintegral_comp_smul_E hτ_ne (fun ζ ↦
              ENNReal.ofReal (‖charFun κ (splitCons τ ζ)‖ ^ 2 *
                Real.exp (-(t ^ 2 * ‖splitCons τ ζ‖ ^ 2) / 2)))
        _ ≤ ENNReal.ofReal (r ^ ((k : ℝ) * (1 - lam))) *
              ∫⁻ ζ : E k, ENNReal.ofReal (‖charFun κ (splitCons τ ζ)‖ ^ 2 *
                Real.exp (-(t ^ 2 * ‖splitCons τ ζ‖ ^ 2) / 2)) := by
            refine ennreal_mul_le_right (ENNReal.ofReal_le_ofReal ?_)
            rw [abs_neg]
            calc |τ| ^ (-(k : ℝ)) ≤ (r ^ (lam - 1)) ^ (-(k : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr _) hτ.le
                    (neg_nonpos.mpr (Nat.cast_nonneg k))
              _ = r ^ ((lam - 1) * -(k : ℝ)) := (Real.rpow_mul hr.le _ _).symm
              _ = r ^ ((k : ℝ) * (1 - lam)) := by congr 1; ring
  have hcf := charFun_continuous_and_norm_le κ
  have hF_int : Integrable (fun ξ : E (k + 1) ↦
      ‖charFun κ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) volume := by
    have hcont : Continuous (fun ξ : E (k + 1) ↦
        ‖charFun κ ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) :=
      (hcf.1.norm.pow 2).mul
        (Real.continuous_exp.comp (((continuous_const.mul (continuous_norm.pow 2)).neg).div_const 2))
    have hdom : Integrable (fun ξ : E (k + 1) ↦
        ((κ univ).toReal ^ 2) * Real.exp (-(t ^ 2 / 2) * ‖ξ‖ ^ 2)) volume :=
      (integrable_exp_neg_mul_norm_sq (n := k + 1) (α := t ^ 2 / 2) (by positivity)).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have h1 : ‖charFun κ ξ‖ ^ 2 ≤ (κ univ).toReal ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcf.2 ξ) 2
    have h2 : -(t ^ 2 * ‖ξ‖ ^ 2) / 2 = -(t ^ 2 / 2) * ‖ξ‖ ^ 2 := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hprod_meas : Measurable (fun p : ℝ × E k ↦
      ENNReal.ofReal (‖charFun κ (splitCons p.1 p.2)‖ ^ 2 *
        Real.exp (-(t ^ 2 * ‖splitCons p.1 p.2‖ ^ 2) / 2))) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    exact (((hcf.1.comp continuous_splitCons).norm.pow 2).mul
      (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_splitCons.norm.pow 2)).neg).div_const 2))).measurable
  calc ∫⁻ τ : ℝ, ∫⁻ B in boxK,
          ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) B w r ρ b' τ‖ ^ 2)
      ≤ ∫⁻ τ : ℝ, ENNReal.ofReal (r ^ ((k : ℝ) * (1 - lam))) *
          ∫⁻ ζ : E k, ENNReal.ofReal (‖charFun κ (splitCons τ ζ)‖ ^ 2 *
            Real.exp (-(t ^ 2 * ‖splitCons τ ζ‖ ^ 2) / 2)) :=
        lintegral_mono hτ_le
    _ = ENNReal.ofReal (r ^ ((k : ℝ) * (1 - lam))) *
          ∫⁻ p : ℝ × E k, ENNReal.ofReal (‖charFun κ (splitCons p.1 p.2)‖ ^ 2 *
            Real.exp (-(t ^ 2 * ‖splitCons p.1 p.2‖ ^ 2) / 2)) ∂(volume.prod volume) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ hprod_meas.aemeasurable]
    _ = ENNReal.ofReal (r ^ ((k : ℝ) * (1 - lam))) *
          ∫⁻ ξ : E (k + 1), ENNReal.ofReal (‖charFun κ ξ‖ ^ 2 *
            Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
        congr 1
        have hmp := (volume_preserving_splitEquiv k).lintegral_comp_emb
          (splitEquiv k).measurableEmbedding
          (fun p : ℝ × E k ↦ ENNReal.ofReal (‖charFun κ (splitCons p.1 p.2)‖ ^ 2 *
            Real.exp (-(t ^ 2 * ‖splitCons p.1 p.2‖ ^ 2) / 2)))
        rw [← hmp]
        refine lintegral_congr fun ξ ↦ ?_
        have hinv : splitCons (splitEquiv k ξ).1 (splitEquiv k ξ).2 = ξ :=
          (splitEquiv k).left_inv ξ
        rw [hinv]
    _ = ENNReal.ofReal (r ^ ((k : ℝ) * (1 - lam))) *
          ENNReal.ofReal (∫ ξ : E (k + 1), ‖charFun κ ξ‖ ^ 2 *
            Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hF_int
          (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (((k + 1 : ℕ) : ℝ) / 2) *
          (2 * a') ^ (-((k + 1 : ℕ) : ℝ) / 2) *
          r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) *
          ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2)) ∂κ ∂κ) := by
        rw [integral_norm_charFun_sq_mul_exp κ ht,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        congr 1
        have ht_rpow : t ^ (-((k + 1 : ℕ) : ℝ)) =
            (2 * a') ^ (-((k + 1 : ℕ) : ℝ) / 2) * r ^ (-((k + 1 : ℕ) : ℝ)) := by
          simp only [t]
          rw [Real.mul_rpow (Real.sqrt_nonneg _) hr.le, Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * a')]
          congr 2; ring
        have h2t2 : 2 * t ^ 2 = 4 * a' * r ^ 2 := by rw [ht2]; ring
        have hr_add : r ^ ((k : ℝ) * (1 - lam)) * r ^ (-((k + 1 : ℕ) : ℝ)) =
            r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hr, ← sub_eq_add_neg]
        rw [ht_rpow, h2t2]
        calc r ^ ((k : ℝ) * (1 - lam)) *
              ((2 * Real.pi) ^ (((k + 1 : ℕ) : ℝ) / 2) *
                ((2 * a') ^ (-((k + 1 : ℕ) : ℝ) / 2) * r ^ (-((k + 1 : ℕ) : ℝ))) *
                ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2)) ∂κ ∂κ)
            = (2 * Real.pi) ^ (((k + 1 : ℕ) : ℝ) / 2) *
                (2 * a') ^ (-((k + 1 : ℕ) : ℝ) / 2) *
                (r ^ ((k : ℝ) * (1 - lam)) * r ^ (-((k + 1 : ℕ) : ℝ))) *
                ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2)) ∂κ ∂κ := by ring
          _ = _ := by rw [hr_add]

/-! ### Step 4: Frostman Gaussian double-integral bound for `kappa` -/

private lemma toEuclideanLin_apply {k m : ℕ} (A : Mat k m) (u : E k) (l : Fin m) :
    Matrix.toEuclideanLin A u l = ∑ i : Fin k, A l i * u i := rfl

private lemma norm_toEuclideanLin_sq_le {b₀ : ℝ} (hb : 0 ≤ b₀)
    (w : Mat k j) (hw : w ∈ box k j b₀) (u : E k) :
    ‖Matrix.toEuclideanLin w u‖ ^ 2 ≤ (j : ℝ) * (k : ℝ) * b₀ ^ 2 * ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ l : Fin j, ‖Matrix.toEuclideanLin w u l‖ ^ 2 ≤
      (k : ℝ) * b₀ ^ 2 * ∑ i : Fin k, ‖u i‖ ^ 2 := by
    intro l
    rw [Real.norm_eq_abs, sq_abs, toEuclideanLin_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin k ↦ w l i) (fun i ↦ u i)
    have hwl : ∑ i : Fin k, (w l i) ^ 2 ≤ (k : ℝ) * b₀ ^ 2 := by
      calc ∑ i : Fin k, (w l i) ^ 2
          = ∑ i : Fin k, |w l i| ^ 2 := by simp_rw [sq_abs]
        _ ≤ ∑ _i : Fin k, b₀ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hw l i) 2
        _ = (k : ℝ) * b₀ ^ 2 := by simp
    have hu : ∑ i : Fin k, (u i) ^ 2 = ∑ i : Fin k, ‖u i‖ ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hu] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hwl (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  calc ∑ l : Fin j, ‖Matrix.toEuclideanLin w u l‖ ^ 2
      ≤ ∑ _l : Fin j, ((k : ℝ) * b₀ ^ 2 * ∑ i : Fin k, ‖u i‖ ^ 2) :=
        Finset.sum_le_sum fun l _ ↦ hrow l
    _ = (j : ℝ) * (k : ℝ) * b₀ ^ 2 * ∑ i : Fin k, ‖u i‖ ^ 2 := by simp [mul_assoc]

private lemma norm_sub_sq_le_proj_hyp {b₀ : ℝ} (hb : 0 ≤ b₀)
    (w : Mat k j) (hw : w ∈ box k j b₀) (x : E (k + 1)) (b' : E j) (z : Z k (j + 1)) :
    let z₀ : Z k (j + 1) := (tailE x, splitCons (x 0) (b' + Matrix.toEuclideanLin w (tailE x)))
    ‖z - z₀‖ ^ 2 ≤ (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2) * ‖projZ z - x‖ ^ 2 +
      2 * ‖b' - hypProj w z‖ ^ 2 := by
  intro z₀
  have hp1 : ‖projZ z - x‖ ^ 2 = (z.2 0 - x 0) ^ 2 + ‖z.1 - tailE x‖ ^ 2 := by
    rw [norm_sq_eq_head_add_tail]
    have h0 : (projZ z - x) 0 = z.2 0 - x 0 := rfl
    have ht : tailE (projZ z - x) = z.1 - tailE x := by ext i; rfl
    rw [h0, ht]
  have hu : ‖z.1 - z₀.1‖ ^ 2 ≤ ‖projZ z - x‖ ^ 2 := by
    change ‖z.1 - tailE x‖ ^ 2 ≤ ‖projZ z - x‖ ^ 2
    linarith [sq_nonneg (z.2 0 - x 0)]
  have htail : tailE (z.2 - z₀.2) =
      (hypProj w z - b') + Matrix.toEuclideanLin w (z.1 - tailE x) := by
    have h1 : tailE (z.2 - z₀.2) = tailE z.2 - (b' + Matrix.toEuclideanLin w (tailE x)) := by
      ext i; rfl
    rw [h1, hypProj, map_sub]
    abel
  have htail_sq : ‖tailE (z.2 - z₀.2)‖ ^ 2 ≤
      2 * ‖b' - hypProj w z‖ ^ 2 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2 * ‖z.1 - tailE x‖ ^ 2 := by
    rw [htail]
    have htri : ‖(hypProj w z - b') + Matrix.toEuclideanLin w (z.1 - tailE x)‖ ≤
        ‖b' - hypProj w z‖ + ‖Matrix.toEuclideanLin w (z.1 - tailE x)‖ := by
      rw [← norm_sub_rev (hypProj w z) b']
      exact norm_add_le _ _
    have hsq1 : ‖(hypProj w z - b') + Matrix.toEuclideanLin w (z.1 - tailE x)‖ ^ 2 ≤
        2 * ‖b' - hypProj w z‖ ^ 2 + 2 * ‖Matrix.toEuclideanLin w (z.1 - tailE x)‖ ^ 2 := by
      nlinarith [norm_nonneg ((hypProj w z - b') + Matrix.toEuclideanLin w (z.1 - tailE x)),
        norm_nonneg (b' - hypProj w z), norm_nonneg (Matrix.toEuclideanLin w (z.1 - tailE x)),
        sq_nonneg (‖b' - hypProj w z‖ - ‖Matrix.toEuclideanLin w (z.1 - tailE x)‖)]
    have hw_bound := norm_toEuclideanLin_sq_le hb w hw (z.1 - tailE x)
    linarith
  have hv_sq : ‖z.2 - z₀.2‖ ^ 2 ≤
      (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2) * ‖projZ z - x‖ ^ 2 +
        2 * ‖b' - hypProj w z‖ ^ 2 := by
    rw [norm_sq_eq_head_add_tail]
    have h0 : (z.2 - z₀.2) 0 = z.2 0 - x 0 := rfl
    rw [h0]
    have hjk : 0 ≤ (j : ℝ) * (k : ℝ) * b₀ ^ 2 := by positivity
    nlinarith [sq_nonneg (z.2 0 - x 0)]
  have hmax : ‖z - z₀‖ = max ‖z.1 - z₀.1‖ ‖z.2 - z₀.2‖ := Prod.norm_def (z - z₀)
  rw [hmax]
  rcases le_total ‖z.1 - z₀.1‖ ‖z.2 - z₀.2‖ with hle | hle
  · rw [max_eq_right hle]; exact hv_sq
  · rw [max_eq_left hle]
    have hjk : 0 ≤ (j : ℝ) * (k : ℝ) * b₀ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖projZ z - x‖, sq_nonneg ‖b' - hypProj w z‖]

private lemma summable_exp_neg_sq_mul_rpow {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    Summable (fun n : ℕ ↦ Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d) := by
  set N : ℕ := ⌈d⌉₊
  have hdN : d ≤ (N : ℝ) := Nat.le_ceil d
  rw [← summable_nat_add_iff 1]
  have hbase : Summable (fun n : ℕ ↦
      ((2 : ℝ) ^ N * ((N + 2).factorial : ℝ) / β ^ (N + 2)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact ((summable_nat_add_iff 1).mpr h1).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hbase
  set m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 < m := by linarith
  have hrpow : (m + 1) ^ d ≤ (2 * m) ^ N := by
    calc (m + 1) ^ d ≤ (m + 1) ^ (N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hdN
      _ = (m + 1) ^ N := Real.rpow_natCast _ _
      _ ≤ (2 * m) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
  have hexp_le : Real.exp (-β * m ^ 2) ≤ ((N + 2).factorial : ℝ) / (β * m) ^ (N + 2) := by
    have h1 : Real.exp (-β * m ^ 2) ≤ Real.exp (-(β * m)) := by
      refine Real.exp_le_exp.mpr ?_
      have hm2 : m ≤ m ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hm2 hβ.le
      linarith
    have h2 : (β * m) ^ (N + 2) / ((N + 2).factorial : ℝ) ≤ Real.exp (β * m) :=
      Real.pow_div_factorial_le_exp (β * m) (by positivity) (N + 2)
    have h3 : Real.exp (-(β * m)) = (Real.exp (β * m))⁻¹ := Real.exp_neg _
    rw [h3] at h1
    have h4 : (Real.exp (β * m))⁻¹ ≤ ((N + 2).factorial : ℝ) / (β * m) ^ (N + 2) := by
      have hpos : 0 < (β * m) ^ (N + 2) / ((N + 2).factorial : ℝ) := by positivity
      have := inv_anti₀ hpos h2
      rwa [inv_div] at this
    exact h1.trans h4
  calc Real.exp (-β * m ^ 2) * (m + 1) ^ d
      ≤ (((N + 2).factorial : ℝ) / (β * m) ^ (N + 2)) * (2 * m) ^ N :=
        mul_le_mul hexp_le hrpow (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ N * ((N + 2).factorial : ℝ) / β ^ (N + 2)) * (1 / m ^ 2) := by
        rw [mul_pow, mul_pow, pow_add m N 2]
        field_simp

private lemma lintegral_exp_neg_sq_le_frost {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (ρ : Measure X) {d C β r : ℝ} (hd : 0 < d) (hβ : 0 < β) (hr : 0 < r)
    (hball : ∀ x, ∀ n : ℕ, ρ (Metric.closedBall x (((n : ℝ) + 1) * r)) ≤
      ENNReal.ofReal (C * (((n : ℝ) + 1) * r) ^ d)) (z₀ : X) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-β * dist z z₀ ^ 2 / r ^ 2)) ∂ρ ≤
      ENNReal.ofReal (max C 0 *
        (∑' n : ℕ, Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d) * r ^ d) := by
  let A : ℕ → Set X := fun n ↦ {z | (n : ℝ) * r ≤ dist z z₀ ∧ dist z z₀ < ((n : ℝ) + 1) * r}
  have hcov : (univ : Set X) ⊆ ⋃ n : ℕ, A n := by
    intro z _
    refine mem_iUnion.mpr ⟨⌊dist z z₀ / r⌋₊, ?_, ?_⟩
    · have h1 : (⌊dist z z₀ / r⌋₊ : ℝ) ≤ dist z z₀ / r :=
        Nat.floor_le (div_nonneg dist_nonneg hr.le)
      exact (le_div_iff₀ hr).mp h1
    · have h2 : dist z z₀ / r < (⌊dist z z₀ / r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hr).mp h2
  have hsum := summable_exp_neg_sq_mul_rpow hβ hd
  calc ∫⁻ z, ENNReal.ofReal (Real.exp (-β * dist z z₀ ^ 2 / r ^ 2)) ∂ρ
      = ∫⁻ z in univ, ENNReal.ofReal (Real.exp (-β * dist z z₀ ^ 2 / r ^ 2)) ∂ρ :=
        (setLIntegral_univ _).symm
    _ ≤ ∫⁻ z in ⋃ n : ℕ, A n, ENNReal.ofReal (Real.exp (-β * dist z z₀ ^ 2 / r ^ 2)) ∂ρ :=
        lintegral_mono_set hcov
    _ ≤ ∑' n : ℕ, ∫⁻ z in A n, ENNReal.ofReal (Real.exp (-β * dist z z₀ ^ 2 / r ^ 2)) ∂ρ :=
        lintegral_iUnion_le A _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-β * (n : ℝ) ^ 2)) * ρ (A n) := by
        refine ENNReal.tsum_le_tsum fun n ↦ ?_
        calc ∫⁻ z in A n, ENNReal.ofReal (Real.exp (-β * dist z z₀ ^ 2 / r ^ 2)) ∂ρ
            ≤ ∫⁻ _z in A n, ENNReal.ofReal (Real.exp (-β * (n : ℝ) ^ 2)) ∂ρ := by
              refine setLIntegral_mono measurable_const fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
              refine Real.exp_le_exp.mpr ?_
              have hsq : ((n : ℝ) * r) ^ 2 ≤ dist z z₀ ^ 2 :=
                pow_le_pow_left₀ (by positivity) hz.1 2
              have hdiv : (n : ℝ) ^ 2 ≤ dist z z₀ ^ 2 / r ^ 2 := by
                rw [le_div_iff₀ (sq_pos_of_pos hr)]
                linarith [show ((n : ℝ) * r) ^ 2 = (n : ℝ) ^ 2 * r ^ 2 by ring]
              have : β * (n : ℝ) ^ 2 ≤ β * (dist z z₀ ^ 2 / r ^ 2) :=
                mul_le_mul_of_nonneg_left hdiv hβ.le
              linarith [show -β * dist z z₀ ^ 2 / r ^ 2 = -(β * (dist z z₀ ^ 2 / r ^ 2)) by ring]
          _ = ENNReal.ofReal (Real.exp (-β * (n : ℝ) ^ 2)) * ρ (A n) := setLIntegral_const _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (max C 0 * r ^ d) *
          ENNReal.ofReal (Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d) := by
        refine ENNReal.tsum_le_tsum fun n ↦ ?_
        have hsub : A n ⊆ Metric.closedBall z₀ (((n : ℝ) + 1) * r) := fun z hz ↦ by
          rw [Metric.mem_closedBall]
          exact hz.2.le
        have hfr := hball z₀ n
        have hρ : ρ (A n) ≤ ENNReal.ofReal (max C 0 * (((n : ℝ) + 1) * r) ^ d) := by
          refine (measure_mono hsub).trans (hfr.trans (ENNReal.ofReal_le_ofReal ?_))
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
        calc ENNReal.ofReal (Real.exp (-β * (n : ℝ) ^ 2)) * ρ (A n)
            ≤ ENNReal.ofReal (Real.exp (-β * (n : ℝ) ^ 2)) *
                ENNReal.ofReal (max C 0 * (((n : ℝ) + 1) * r) ^ d) :=
              ennreal_mul_le_left hρ
          _ = ENNReal.ofReal (max C 0 * r ^ d) *
                ENNReal.ofReal (Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
                ← ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hr.le _)),
                Real.mul_rpow (by positivity) hr.le]
              congr 1; ring
    _ = ENNReal.ofReal (max C 0 * r ^ d) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (max C 0 *
          (∑' n : ℕ, Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d) * r ^ d) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum,
          ← ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hr.le _))]
        congr 1; ring

private lemma double_integral_kappa_le {a d C r b₀ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hr : 0 < r) (hb : 0 < b₀)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (hball : ∀ x, ∀ n : ℕ, ρ (Metric.closedBall x (((n : ℝ) + 1) * r)) ≤
      ENNReal.ofReal (C * (((n : ℝ) + 1) * r) ^ d))
    (w : Mat k j) (hw : w ∈ box k j b₀) (b' : E j) :
    let a' := a / (1 + (k : ℝ) * b₀ ^ 2)
    let β := min (1 / (4 * a' * (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2))) (1 / (4 * a))
    ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2))
        ∂(kappa a r w ρ b') ∂(kappa a r w ρ b') ≤
      max C 0 * (∑' n : ℕ, Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d) *
        r ^ (d - (j : ℝ)) * hypDensity (1 / (2 * a)) r 1 w ρ b' := by
  intro a' β
  have ha' : 0 < a' := by positivity
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  set κ := kappa a r w ρ b'
  haveI : IsFiniteMeasure κ := isFiniteMeasure_kappa ha hr ρ w b'
  set S_β : ℝ := ∑' n : ℕ, Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d
  have hS_β : 0 ≤ S_β := tsum_nonneg fun _ ↦ by positivity
  set M_x : ℝ := max C 0 * S_β * r ^ (d - (j : ℝ))
  have hM_x : 0 ≤ M_x := mul_nonneg (mul_nonneg (le_max_right _ _) hS_β) (Real.rpow_nonneg hr.le _)
  -- Uniform bound on the inner integral for each x
  have hinner : ∀ x : E (k + 1),
      ∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2)) ∂κ ≤ M_x := by
    intro x
    have hint_y : Integrable (fun y : E (k + 1) ↦
        Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2))) κ := by
      have hcont : Continuous (fun y : E (k + 1) ↦ Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2))) :=
        Real.continuous_exp.comp
          ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)
      refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hmeas_y : Measurable (fun y : E (k + 1) ↦
        ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2)))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp
          ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)).measurable
    have hmeas_g : Measurable (fun z : Z k (j + 1) ↦
        ENNReal.ofReal (r ^ (-(j : ℝ)) *
          Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2)))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (continuous_const.mul (Real.continuous_exp.comp
          ((((continuous_const.sub (continuous_hypProj w)).norm.pow 2).neg).div_const _))).measurable
    let z₀ : Z k (j + 1) := (tailE x, splitCons (x 0) (b' + Matrix.toEuclideanLin w (tailE x)))
    have hle_enn : ENNReal.ofReal (∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2)) ∂κ) ≤
        ENNReal.ofReal M_x := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      rw [show κ = (ρ.withDensity fun z ↦
          ENNReal.ofReal (r ^ (-(j : ℝ)) *
            Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2)))).map projZ from rfl]
      have hmeas_comp : Measurable (fun z : Z k (j + 1) ↦
          ENNReal.ofReal (Real.exp (-‖x - projZ z‖ ^ 2 / (4 * a' * r ^ 2)))) :=
        hmeas_y.comp continuous_projZ.measurable
      rw [lintegral_map hmeas_y continuous_projZ.measurable,
        lintegral_withDensity_eq_lintegral_mul ρ hmeas_g hmeas_comp]
      calc ∫⁻ z, ENNReal.ofReal (r ^ (-(j : ℝ)) *
              Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2))) *
              ENNReal.ofReal (Real.exp (-‖x - projZ z‖ ^ 2 / (4 * a' * r ^ 2))) ∂ρ
          ≤ ∫⁻ z, ENNReal.ofReal (r ^ (-(j : ℝ))) *
              ENNReal.ofReal (Real.exp (-β * dist z z₀ ^ 2 / r ^ 2)) ∂ρ := by
            refine lintegral_mono fun z ↦ ?_
            rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_assoc]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _))
            rw [← Real.exp_add, norm_sub_rev x (projZ z)]
            refine Real.exp_le_exp.mpr ?_
            have hnorm := norm_sub_sq_le_proj_hyp hb.le w hw x b' z
            rw [dist_eq_norm]
            have hβ1 : β * (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2) ≤ 1 / (4 * a') := by
              have h1 : β ≤ 1 / (4 * a' * (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2)) := min_le_left _ _
              have hpos : (0 : ℝ) < 1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2 := by positivity
              calc β * (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2)
                  ≤ (1 / (4 * a' * (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2))) *
                      (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2) :=
                    mul_le_mul_of_nonneg_right h1 hpos.le
                _ = 1 / (4 * a') := by field_simp
            have hβ2 : β * 2 ≤ 1 / (2 * a) := by
              have h2 : β ≤ 1 / (4 * a) := min_le_right _ _
              linarith [show (1 : ℝ) / (4 * a) * 2 = 1 / (2 * a) by field_simp; ring]
            have hcomb : β * ‖z - z₀‖ ^ 2 ≤
                ‖projZ z - x‖ ^ 2 / (4 * a') + ‖b' - hypProj w z‖ ^ 2 / (2 * a) := by
              calc β * ‖z - z₀‖ ^ 2
                  ≤ β * ((1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2) * ‖projZ z - x‖ ^ 2 +
                      2 * ‖b' - hypProj w z‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left hnorm hβ.le
                _ = (β * (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2)) * ‖projZ z - x‖ ^ 2 +
                      (β * 2) * ‖b' - hypProj w z‖ ^ 2 := by ring
                _ ≤ (1 / (4 * a')) * ‖projZ z - x‖ ^ 2 +
                      (1 / (2 * a)) * ‖b' - hypProj w z‖ ^ 2 :=
                    add_le_add (mul_le_mul_of_nonneg_right hβ1 (sq_nonneg _))
                      (mul_le_mul_of_nonneg_right hβ2 (sq_nonneg _))
                _ = ‖projZ z - x‖ ^ 2 / (4 * a') + ‖b' - hypProj w z‖ ^ 2 / (2 * a) := by ring
            have hdiv := div_le_div_of_nonneg_right hcomb (sq_nonneg r)
            have hrewrite :
                (‖projZ z - x‖ ^ 2 / (4 * a') + ‖b' - hypProj w z‖ ^ 2 / (2 * a)) / r ^ 2 =
                ‖projZ z - x‖ ^ 2 / (4 * a' * r ^ 2) + ‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2) := by
              field_simp
            rw [hrewrite] at hdiv
            rw [neg_div, neg_div, neg_mul, neg_div]
            linarith
        _ = ENNReal.ofReal (r ^ (-(j : ℝ))) *
              ∫⁻ z, ENNReal.ofReal (Real.exp (-β * dist z z₀ ^ 2 / r ^ 2)) ∂ρ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (r ^ (-(j : ℝ))) * ENNReal.ofReal (max C 0 * S_β * r ^ d) :=
            ennreal_mul_le_left (lintegral_exp_neg_sq_le_frost ρ hd hβ hr hball z₀)
        _ = ENNReal.ofReal M_x := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
            congr 1
            have hrsub : r ^ (-(j : ℝ)) * r ^ d = r ^ (d - (j : ℝ)) := by
              rw [← Real.rpow_add hr]; congr 1; ring
            calc r ^ (-(j : ℝ)) * (max C 0 * S_β * r ^ d)
                = max C 0 * S_β * (r ^ (-(j : ℝ)) * r ^ d) := by ring
              _ = M_x := by rw [hrsub]
    exact (ENNReal.ofReal_le_ofReal_iff hM_x).mp hle_enn
  -- Integrate over x w.r.t. κ
  have hcont_outer : Continuous (fun x : E (k + 1) ↦
      ∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2)) ∂κ) := by
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro x
      exact (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)).aestronglyMeasurable
    · intro x
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_one_iff.mpr ?_
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    · refine ae_of_all _ fun y ↦ ?_
      exact Real.continuous_exp.comp
        ((((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _)
  have hint_outer : Integrable (fun x : E (k + 1) ↦
      ∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2)) ∂κ) κ := by
    refine (integrable_const M_x).mono' hcont_outer.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    exact hinner x
  calc ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2)) ∂κ ∂κ
      ≤ ∫ _x, M_x ∂κ := integral_mono hint_outer (integrable_const M_x) hinner
    _ = (κ univ).toReal * M_x := by simp [Measure.real]
    _ = M_x * hypDensity (1 / (2 * a)) r 1 w ρ b' := by
        rw [kappa_univ_toReal ha hr ρ w b', mul_comm]

/-! ### Step 5: Convolution of two Gaussians in `b'` -/

private lemma lintegral_hypDensity_conv_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (w : Mat k j) (b₁ : E j) :
    ENNReal.ofReal (r ^ (-(j : ℝ))) *
      ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
        ENNReal.ofReal (hypDensity (1 / (2 * a)) r 1 w ρ b') ≤
    ENNReal.ofReal ((2 * Real.pi * a) ^ ((j : ℝ) / 2) * hypDensity (1 / (8 * a)) r 1 w ρ b₁) := by
  have hhd_eq : ∀ b' : E j, ENNReal.ofReal (hypDensity (1 / (2 * a)) r 1 w ρ b') =
      ENNReal.ofReal (r ^ (-(j : ℝ))) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2))) ∂ρ := by
    intro b'
    rw [hypDensity_one_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_hypProj (1 / (2 * a)) r (by positivity) w ρ b')
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    refine lintegral_congr fun z ↦ ?_
    congr 2; ring
  have hmeas_swap : Measurable (fun p : E j × Z k (j + 1) ↦
      ENNReal.ofReal (Real.exp (-‖b₁ - p.1‖ ^ 2 / (4 * a * r ^ 2))) *
        ENNReal.ofReal (Real.exp (-‖p.1 - hypProj w p.2‖ ^ 2 / (2 * a * r ^ 2)))) := by
    refine (ENNReal.continuous_ofReal.measurable.comp ?_).mul
      (ENNReal.continuous_ofReal.measurable.comp ?_)
    · exact (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_fst).norm.pow 2).neg).div_const _)).measurable
    · exact (Real.continuous_exp.comp
        ((((continuous_fst.sub ((continuous_hypProj w).comp continuous_snd)).norm.pow 2).neg).div_const _)).measurable
  have hinner_b : ∀ z : Z k (j + 1),
      ENNReal.ofReal (r ^ (-(j : ℝ))) *
        ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
          ENNReal.ofReal (Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2))) ≤
      ENNReal.ofReal ((2 * Real.pi * a) ^ ((j : ℝ) / 2) *
        Real.exp (-(1 / (8 * a)) * ‖b₁ - hypProj w z‖ ^ 2 / r ^ 2)) := by
    intro z
    have hdom : Integrable (fun b' : E j ↦
        Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2)) *
          Real.exp (-‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2))) volume := by
      have h0 : Integrable (fun b' : E j ↦ Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) volume := by
        have h1 := (integrable_exp_neg_mul_norm_sq (n := j) (α := 1 / (4 * a * r ^ 2))
          (by positivity)).comp_sub_left b₁
        refine h1.congr (ae_of_all _ fun b' ↦ ?_)
        congr 1; ring
      have hcont : Continuous (fun b' : E j ↦
          Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2)) *
            Real.exp (-‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2))) :=
        (Real.continuous_exp.comp
          ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)).mul
        (Real.continuous_exp.comp
          ((((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _))
      refine h0.mono' hcont.aestronglyMeasurable (ae_of_all _ fun b' ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      have hle : Real.exp (-‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      simpa using mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    calc ENNReal.ofReal (r ^ (-(j : ℝ))) *
          ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
            ENNReal.ofReal (Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2)))
        ≤ ENNReal.ofReal (r ^ (-(j : ℝ))) *
          ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2)) *
            Real.exp (-‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2))) := by
          refine ennreal_mul_le_left (lintegral_mono fun b' ↦ ?_)
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le)
          have h1 : 0 ≤ ‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2) := by positivity
          have h2 : -‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2) =
              -2 * (‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) := by ring
          have h3 : -‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2) =
              -(‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2)) := by ring
          linarith
      _ = ENNReal.ofReal (r ^ (-(j : ℝ))) *
          ENNReal.ofReal (∫ b' : E j, Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2)) *
            Real.exp (-‖b' - hypProj w z‖ ^ 2 / (4 * a * r ^ 2))) := by
          rw [ofReal_integral_eq_lintegral_ofReal hdom
            (ae_of_all _ fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)]
      _ = ENNReal.ofReal ((2 * Real.pi * a) ^ ((j : ℝ) / 2) *
            Real.exp (-(1 / (8 * a)) * ‖b₁ - hypProj w z‖ ^ 2 / r ^ 2)) := by
          have hconv := integral_exp_mul_exp_eq (β := 2 * a * r ^ 2) (by positivity) b₁ (hypProj w z)
          have h2β : 2 * (2 * a * r ^ 2) = 4 * a * r ^ 2 := by ring
          have h4β : 4 * (2 * a * r ^ 2) = 8 * a * r ^ 2 := by ring
          rw [h2β, h4β] at hconv
          rw [hconv, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
          congr 1
          have hfac : (Real.pi * (2 * a * r ^ 2)) ^ ((j : ℝ) / 2) =
              (2 * Real.pi * a) ^ ((j : ℝ) / 2) * r ^ (j : ℝ) := by
            rw [show Real.pi * (2 * a * r ^ 2) = (2 * Real.pi * a) * r ^ 2 by ring,
              Real.mul_rpow (by positivity) (sq_nonneg r), ← Real.rpow_natCast r 2,
              ← Real.rpow_mul hr.le]
            congr 2; push_cast; ring
          have hinv : r ^ (-(j : ℝ)) * r ^ (j : ℝ) = 1 := by
            rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
          have hexp : -‖b₁ - hypProj w z‖ ^ 2 / (8 * a * r ^ 2) =
              -(1 / (8 * a)) * ‖b₁ - hypProj w z‖ ^ 2 / r ^ 2 := by ring
          rw [hfac, hexp]
          calc r ^ (-(j : ℝ)) * ((2 * Real.pi * a) ^ ((j : ℝ) / 2) * r ^ (j : ℝ) *
                Real.exp (-(1 / (8 * a)) * ‖b₁ - hypProj w z‖ ^ 2 / r ^ 2))
              = (2 * Real.pi * a) ^ ((j : ℝ) / 2) * (r ^ (-(j : ℝ)) * r ^ (j : ℝ)) *
                Real.exp (-(1 / (8 * a)) * ‖b₁ - hypProj w z‖ ^ 2 / r ^ 2) := by ring
            _ = _ := by rw [hinv, mul_one]
  calc ENNReal.ofReal (r ^ (-(j : ℝ))) *
        ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
          ENNReal.ofReal (hypDensity (1 / (2 * a)) r 1 w ρ b')
      = ENNReal.ofReal (r ^ (-(j : ℝ))) * ENNReal.ofReal (r ^ (-(j : ℝ))) *
        ∫⁻ b' : E j, ∫⁻ z, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
          ENNReal.ofReal (Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2))) ∂ρ := by
        simp_rw [hhd_eq]
        have h1 : ∀ b' : E j,
            ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
              (ENNReal.ofReal (r ^ (-(j : ℝ))) *
                ∫⁻ z, ENNReal.ofReal (Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2))) ∂ρ) =
            ENNReal.ofReal (r ^ (-(j : ℝ))) *
              ∫⁻ z, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
                ENNReal.ofReal (Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2))) ∂ρ := by
          intro b'
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp _)), mul_assoc,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [h1]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
    _ = ENNReal.ofReal (r ^ (-(j : ℝ))) *
        ∫⁻ z, (ENNReal.ofReal (r ^ (-(j : ℝ))) *
          ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
            ENNReal.ofReal (Real.exp (-‖b' - hypProj w z‖ ^ 2 / (2 * a * r ^ 2)))) ∂ρ := by
        rw [lintegral_lintegral_swap hmeas_swap.aemeasurable, mul_assoc,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (r ^ (-(j : ℝ))) *
        ∫⁻ z, ENNReal.ofReal ((2 * Real.pi * a) ^ ((j : ℝ) / 2) *
          Real.exp (-(1 / (8 * a)) * ‖b₁ - hypProj w z‖ ^ 2 / r ^ 2)) ∂ρ :=
        ennreal_mul_le_left (lintegral_mono hinner_b)
    _ = ENNReal.ofReal ((2 * Real.pi * a) ^ ((j : ℝ) / 2) *
          hypDensity (1 / (8 * a)) r 1 w ρ b₁) := by
        have hint := (integrable_exp_hypProj (1 / (8 * a)) r (by positivity) w ρ b₁).const_mul
          ((2 * Real.pi * a) ^ ((j : ℝ) / 2))
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), integral_const_mul, hypDensity_one_eq]
        congr 1; ring

/-! ### Single-Gaussian assembly and main theorem -/

/-- Explicit constant for one Gaussian component `a > 0`. -/
private noncomputable def singleConst (k j : ℕ) (a d C b₀ : ℝ) : ℝ :=
  let a' := a / (1 + (k : ℝ) * b₀ ^ 2)
  let β := min (1 / (4 * a' * (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2))) (1 / (4 * a))
  ((Real.pi / a) ^ ((j : ℝ) / 2) * (Real.pi * a) ^ (-(j : ℝ) / 2) *
      Real.exp ((j : ℝ) ^ 2 / (2 * a))) ^ 2 *
    √(Real.pi / a) * (4 * Real.pi * a) ^ ((j : ℝ) / 2) *
    ((2 * Real.pi) ^ (((k + 1 : ℕ) : ℝ) / 2) * (2 * a') ^ (-((k + 1 : ℕ) : ℝ) / 2)) *
    (max C 0 * (∑' n : ℕ, Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d)) *
    (2 * Real.pi * a) ^ ((j : ℝ) / 2)

private lemma singleConst_nonneg (k j : ℕ) {a d C b₀ : ℝ} (ha : 0 < a) (hb : 0 < b₀) :
    0 ≤ singleConst k j a d C b₀ := by
  unfold singleConst
  dsimp only
  have h1 : 0 ≤ max C 0 := le_max_right _ _
  have h2 : 0 ≤ ∑' n : ℕ, Real.exp (-(min (1 / (4 * (a / (1 + (k : ℝ) * b₀ ^ 2)) *
      (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2))) (1 / (4 * a))) * (n : ℝ) ^ 2) *
      ((n : ℝ) + 1) ^ d := tsum_nonneg fun _ ↦ by positivity
  positivity

/-- The constant is linear in the constant of the ball bound. -/
private lemma singleConst_eq (k j : ℕ) (a d C b₀ : ℝ) :
    singleConst k j a d C b₀ = max C 0 * singleConst k j a d 1 b₀ := by
  unfold singleConst
  dsimp only
  rw [max_eq_left (zero_le_one : (0 : ℝ) ≤ 1)]
  ring

/-- The `y`-independent measurable upper bound for a single Gaussian piece `a`. -/
private noncomputable def singleMajorant (a lam r : ℝ) (ρ : Measure (Z k (j + 1)))
    (w : Mat k j) (b₁ : E j) (B : E k) : ℝ≥0∞ :=
  ENNReal.ofReal (((Real.pi / a) ^ ((j : ℝ) / 2) * (Real.pi * a) ^ (-(j : ℝ) / 2) *
    Real.exp ((j : ℝ) ^ 2 / (2 * a))) ^ 2 *
    √(Real.pi / a) * (4 * Real.pi * a) ^ ((j : ℝ) / 2) * r⁻¹ * r ^ (-(j : ℝ))) *
  ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
    ∫⁻ τ : ℝ, ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) B w r ρ b' τ‖ ^ 2)

private lemma measurable_singleMajorant {a lam r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (w : Mat k j) (b₁ : E j) :
    Measurable (singleMajorant a lam r ρ w b₁) := by
  unfold singleMajorant
  refine measurable_const.mul ?_
  have hcont := continuous_gaussSlice_joint (half_pos ha) hr ρ w
  have hinner : Measurable (fun p : E k × E j ↦
      ∫⁻ τ : ℝ, ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) p.1 w r ρ p.2 τ‖ ^ 2)) := by
    have hmap : Continuous (fun q : (E k × E j) × ℝ ↦ (q.1.1, q.1.2, q.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hm : Measurable (fun q : (E k × E j) × ℝ ↦
        ENNReal.ofReal (cutM a lam r q.2 * ‖gaussSlice (a / 2) q.1.1 w r ρ q.1.2 q.2‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (((continuous_cutM a lam r).comp continuous_snd).mul ((hcont.norm.comp hmap).pow 2)).measurable
    exact hm.lintegral_prod_right'
  have houter : Measurable (fun p : E k × E j ↦
      ENNReal.ofReal (Real.exp (-‖b₁ - p.2‖ ^ 2 / (4 * a * r ^ 2))) *
        ∫⁻ τ : ℝ, ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) p.1 w r ρ p.2 τ‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_snd).norm.pow 2).neg).div_const _)).measurable).mul hinner
  exact houter.lintegral_prod_right'

private lemma lintegral_singleMajorant_le {a d C lam r b₀ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hr : 0 < r) (hb : 0 < b₀)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (hball : ∀ x, ∀ n : ℕ, ρ (Metric.closedBall x (((n : ℝ) + 1) * r)) ≤
      ENNReal.ofReal (C * (((n : ℝ) + 1) * r) ^ d))
    (w : Mat k j) (hw : w ∈ box k j b₀) (b₁ : E j) :
    ∫⁻ B in {B : E k | ∀ i, |B i| ≤ b₀}, singleMajorant a lam r ρ w b₁ B ≤
      ENNReal.ofReal (singleConst k j a d C b₀ *
        r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam) *
        hypDensity (1 / (8 * a)) r 1 w ρ b₁) := by
  set a' := a / (1 + (k : ℝ) * b₀ ^ 2)
  set β := min (1 / (4 * a' * (1 + 2 * (j : ℝ) * (k : ℝ) * b₀ ^ 2))) (1 / (4 * a))
  set boxK : Set (E k) := {B : E k | ∀ i, |B i| ≤ b₀}
  set K₂ : ℝ := ((Real.pi / a) ^ ((j : ℝ) / 2) * (Real.pi * a) ^ (-(j : ℝ) / 2) *
    Real.exp ((j : ℝ) ^ 2 / (2 * a))) ^ 2 *
    √(Real.pi / a) * (4 * Real.pi * a) ^ ((j : ℝ) / 2)
  set K₃ : ℝ := (2 * Real.pi) ^ (((k + 1 : ℕ) : ℝ) / 2) * (2 * a') ^ (-((k + 1 : ℕ) : ℝ) / 2)
  set K₄ : ℝ := max C 0 * (∑' n : ℕ, Real.exp (-β * (n : ℝ) ^ 2) * ((n : ℝ) + 1) ^ d)
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  have hK₄ : 0 ≤ K₄ := mul_nonneg (le_max_right _ _) (tsum_nonneg fun _ ↦ by positivity)
  have hcont := continuous_gaussSlice_joint (half_pos ha) hr ρ w
  have hmeas_swap : Measurable (fun p : E k × E j ↦
      ENNReal.ofReal (Real.exp (-‖b₁ - p.2‖ ^ 2 / (4 * a * r ^ 2))) *
        ∫⁻ τ : ℝ, ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) p.1 w r ρ p.2 τ‖ ^ 2)) := by
    have hmap : Continuous (fun q : (E k × E j) × ℝ ↦ (q.1.1, q.1.2, q.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hm : Measurable (fun q : (E k × E j) × ℝ ↦
        ENNReal.ofReal (cutM a lam r q.2 * ‖gaussSlice (a / 2) q.1.1 w r ρ q.1.2 q.2‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (((continuous_cutM a lam r).comp continuous_snd).mul ((hcont.norm.comp hmap).pow 2)).measurable
    exact (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_snd).norm.pow 2).neg).div_const _)).measurable).mul
      hm.lintegral_prod_right'
  have hrexp : r⁻¹ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) * r ^ (d - (j : ℝ)) =
      r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  unfold singleMajorant
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hmeas_swap.aemeasurable]
  have hinner_b : ∀ b' : E j,
      ∫⁻ B in boxK, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
        ∫⁻ τ : ℝ, ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) B w r ρ b' τ‖ ^ 2) ≤
      ENNReal.ofReal (K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) * K₄ * r ^ (d - (j : ℝ))) *
        (ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
          ENNReal.ofReal (hypDensity (1 / (2 * a)) r 1 w ρ b')) := by
    intro b'
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h3 := lintegral_box_gaussSlice_sq_le ha hr hb ρ w b' (lam := lam)
    have h4 := double_integral_kappa_le ha hd hr hb ρ hball w hw b'
    calc ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
          ∫⁻ B in boxK, ∫⁻ τ : ℝ, ENNReal.ofReal (cutM a lam r τ *
            ‖gaussSlice (a / 2) B w r ρ b' τ‖ ^ 2)
        ≤ ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
          ENNReal.ofReal (K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) *
            ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (4 * a' * r ^ 2))
              ∂(kappa a r w ρ b') ∂(kappa a r w ρ b')) :=
          ennreal_mul_le_left h3
      _ ≤ ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
          ENNReal.ofReal (K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) *
            (K₄ * r ^ (d - (j : ℝ)) * hypDensity (1 / (2 * a)) r 1 w ρ b')) :=
          ennreal_mul_le_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left h4 (by positivity)))
      _ = ENNReal.ofReal (K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) * K₄ *
            r ^ (d - (j : ℝ))) *
          (ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
            ENNReal.ofReal (hypDensity (1 / (2 * a)) r 1 w ρ b')) := by
          have hnn : 0 ≤ K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) * K₄ *
              r ^ (d - (j : ℝ)) := by positivity
          rw [show K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) *
              (K₄ * r ^ (d - (j : ℝ)) * hypDensity (1 / (2 * a)) r 1 w ρ b') =
              (K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) * K₄ * r ^ (d - (j : ℝ))) *
              hypDensity (1 / (2 * a)) r 1 w ρ b' by ring,
            ENNReal.ofReal_mul hnn]
          exact mul_left_comm _ _ _
  calc ENNReal.ofReal (K₂ * r⁻¹ * r ^ (-(j : ℝ))) *
        ∫⁻ b' : E j, ∫⁻ B in boxK, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
          ∫⁻ τ : ℝ, ENNReal.ofReal (cutM a lam r τ * ‖gaussSlice (a / 2) B w r ρ b' τ‖ ^ 2)
      ≤ ENNReal.ofReal (K₂ * r⁻¹ * r ^ (-(j : ℝ))) *
        ∫⁻ b' : E j, ENNReal.ofReal (K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) * K₄ *
            r ^ (d - (j : ℝ))) *
          (ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
            ENNReal.ofReal (hypDensity (1 / (2 * a)) r 1 w ρ b')) :=
        ennreal_mul_le_left (lintegral_mono hinner_b)
    _ = ENNReal.ofReal (K₂ * K₃ * K₄ * r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam)) *
        (ENNReal.ofReal (r ^ (-(j : ℝ))) *
          ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
            ENNReal.ofReal (hypDensity (1 / (2 * a)) r 1 w ρ b')) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K₂ * r⁻¹)]
        have hmul1 :
            ENNReal.ofReal (K₂ * r⁻¹) * ENNReal.ofReal (r ^ (-(j : ℝ))) *
              (ENNReal.ofReal (K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) * K₄ *
                r ^ (d - (j : ℝ))) *
                ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
                  ENNReal.ofReal (hypDensity (1 / (2 * a)) r 1 w ρ b')) =
            (ENNReal.ofReal (K₂ * r⁻¹) *
              ENNReal.ofReal (K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) * K₄ *
                r ^ (d - (j : ℝ)))) *
              (ENNReal.ofReal (r ^ (-(j : ℝ))) *
                ∫⁻ b' : E j, ENNReal.ofReal (Real.exp (-‖b₁ - b'‖ ^ 2 / (4 * a * r ^ 2))) *
                  ENNReal.ofReal (hypDensity (1 / (2 * a)) r 1 w ρ b')) :=
          mul_mul_mul_comm _ _ _ _
        rw [hmul1, ← ENNReal.ofReal_mul (by positivity : 0 ≤ K₂ * r⁻¹)]
        congr 2
        calc K₂ * r⁻¹ * (K₃ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) * K₄ * r ^ (d - (j : ℝ)))
            = K₂ * K₃ * K₄ * (r⁻¹ * r ^ ((k : ℝ) * (1 - lam) - ((k + 1 : ℕ) : ℝ)) * r ^ (d - (j : ℝ))) := by ring
          _ = K₂ * K₃ * K₄ * r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam) := by rw [hrexp]
    _ ≤ ENNReal.ofReal (K₂ * K₃ * K₄ * r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam)) *
        ENNReal.ofReal ((2 * Real.pi * a) ^ ((j : ℝ) / 2) *
          hypDensity (1 / (8 * a)) r 1 w ρ b₁) :=
        ennreal_mul_le_left (lintegral_hypDensity_conv_le ha hr ρ w b₁)
    _ = ENNReal.ofReal (singleConst k j a d C b₀ *
          r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam) *
          hypDensity (1 / (8 * a)) r 1 w ρ b₁) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [singleConst, K₂, K₃, K₄, a', β]
        ring

private lemma Ftr_eq_sum_FtrPart (M : ℕ) (c : ℕ → ℝ)
    (hc : ∀ x, gM M x = ∑ p ∈ Finset.range (M + 1), c p * Real.exp (-(4 : ℝ)⁻¹ ^ p * x))
    {lam r : ℝ} (hr : 0 < r) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (A : Mat k (j + 1)) (y : E (j + 1)) :
    Ftr M lam r ρ A y =
      ∑ p ∈ Finset.range (M + 1), (c p : ℂ) * FtrPart ((4 : ℝ)⁻¹ ^ p / 2) lam r ρ A y := by
  unfold Ftr FtrPart
  have hpt : ∀ ξ : E (j + 1),
      charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
        ((gM M (r ^ 2 * ‖ξ‖ ^ 2 / 2) *
          (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2)) : ℝ) : ℂ) =
      ∑ p ∈ Finset.range (M + 1),
        (c p : ℂ) * (charFun (ρ.map (PA A)) ξ * Complex.exp (-(inner ℝ y ξ : ℝ) * Complex.I) *
          ((Real.exp (-((4 : ℝ)⁻¹ ^ p / 2) * r ^ 2 * ‖ξ‖ ^ 2) *
            (1 - Real.smoothTransition (2 - (r ^ (1 - lam) * ξ 0) ^ 2)) : ℝ) : ℂ)) := by
    intro ξ
    rw [hc (r ^ 2 * ‖ξ‖ ^ 2 / 2), Finset.sum_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hexp : -(4 : ℝ)⁻¹ ^ p * (r ^ 2 * ‖ξ‖ ^ 2 / 2) =
        -((4 : ℝ)⁻¹ ^ p / 2) * r ^ 2 * ‖ξ‖ ^ 2 := by ring
    rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun p _ ↦
    (integrable_FtrPart_integrand (by positivity) hr ρ A y).const_mul _]
  refine Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _

/-- The transverse estimate at one scale `r`, for a source with a ball bound at the radii
`(n + 1) r` only. The constant does not depend on the source, on `C` or on `r`. -/
theorem transverse_radii (M : ℕ) {d lam b₀ : ℝ} (hd_pos : 0 < d) (hb : 0 < b₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] (r : ℝ), 0 < r →
      (∀ x, ∀ n : ℕ, ρ (Metric.closedBall x (((n : ℝ) + 1) * r)) ≤
        ENNReal.ofReal (C * (((n : ℝ) + 1) * r) ^ d)) → ∀ w ∈ box k j b₀, ∀ b₁ : E j,
          ∫⁻ B in {B : E k | ∀ i, |B i| ≤ b₀},
            (⨆ y ∈ {y : E (j + 1) | ‖tailE y - b₁‖ ≤ (j : ℝ) * r},
              ENNReal.ofReal (‖Ftr M lam r ρ (stack B w) y‖ ^ 2)) ≤
            ENNReal.ofReal (K * max C 0 * r ^ (d - (j + 1) - 1 - k * lam) *
              hypDensity (1 / 4) r 1 w ρ b₁) := by
  obtain ⟨c_gM, hc_gM⟩ := gM_eq_sum M
  set a : ℕ → ℝ := fun p ↦ (4 : ℝ)⁻¹ ^ p / 2
  set S_c : ℝ := ∑ p ∈ Finset.range (M + 1), (c_gM p) ^ 2
  set S_1 : ℝ := ∑ p ∈ Finset.range (M + 1), singleConst k j (a p) d 1 b₀
  have hS1_nn : 0 ≤ S_1 :=
    Finset.sum_nonneg fun p _ ↦ singleConst_nonneg k j (by positivity : 0 < a p) hb
  refine ⟨S_c * S_1, mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS1_nn, ?_⟩
  intro C ρ _ r hr hball w hw b₁
  set S_C : ℝ := ∑ p ∈ Finset.range (M + 1), singleConst k j (a p) d C b₀
  have hS_C : S_C = max C 0 * S_1 := by
    simp only [S_C, S_1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ singleConst_eq k j (a p) d C b₀
  have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSC_nn : 0 ≤ S_C :=
    Finset.sum_nonneg fun p _ ↦ singleConst_nonneg k j (by positivity : 0 < a p) hb
  -- Pointwise sup bound in B
  have hsup_le : ∀ B : E k,
      (⨆ y ∈ {y : E (j + 1) | ‖tailE y - b₁‖ ≤ (j : ℝ) * r},
        ENNReal.ofReal (‖Ftr M lam r ρ (stack B w) y‖ ^ 2)) ≤
      ENNReal.ofReal S_c *
        ∑ p ∈ Finset.range (M + 1), singleMajorant (a p) lam r ρ w b₁ B := by
    intro B
    refine iSup_le fun y ↦ iSup_le fun hy ↦ ?_
    have hsq : ‖Ftr M lam r ρ (stack B w) y‖ ^ 2 ≤
        S_c * ∑ p ∈ Finset.range (M + 1), ‖FtrPart (a p) lam r ρ (stack B w) y‖ ^ 2 := by
      rw [Ftr_eq_sum_FtrPart M c_gM hc_gM hr ρ (stack B w) y]
      have htri : ‖∑ p ∈ Finset.range (M + 1),
          (c_gM p : ℂ) * FtrPart (a p) lam r ρ (stack B w) y‖ ≤
          ∑ p ∈ Finset.range (M + 1),
            |c_gM p| * ‖FtrPart (a p) lam r ρ (stack B w) y‖ := by
        calc _ ≤ ∑ p ∈ Finset.range (M + 1),
              ‖(c_gM p : ℂ) * FtrPart (a p) lam r ρ (stack B w) y‖ := norm_sum_le _ _
          _ = _ := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (M + 1))
        (fun p ↦ |c_gM p|) (fun p ↦ ‖FtrPart (a p) lam r ρ (stack B w) y‖)
      have habs_sq : ∑ p ∈ Finset.range (M + 1), |c_gM p| ^ 2 = S_c := by
        simp only [S_c, sq_abs]
      rw [habs_sq] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    calc ENNReal.ofReal (‖Ftr M lam r ρ (stack B w) y‖ ^ 2)
        ≤ ENNReal.ofReal (S_c *
            ∑ p ∈ Finset.range (M + 1), ‖FtrPart (a p) lam r ρ (stack B w) y‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal S_c *
            ∑ p ∈ Finset.range (M + 1), ENNReal.ofReal (‖FtrPart (a p) lam r ρ (stack B w) y‖ ^ 2) := by
          rw [ENNReal.ofReal_mul hSc_nn,
            ENNReal.ofReal_sum_of_nonneg (s := Finset.range (M + 1))
              (f := fun p ↦ ‖FtrPart (a p) lam r ρ (stack B w) y‖ ^ 2) (fun _ _ ↦ sq_nonneg _)]
      _ ≤ ENNReal.ofReal S_c *
            ∑ p ∈ Finset.range (M + 1), singleMajorant (a p) lam r ρ w b₁ B := by
          refine ennreal_mul_le_left (Finset.sum_le_sum fun p _ ↦ ?_)
          exact norm_FtrPart_sq_le (by positivity : 0 < a p) hr ρ B w b₁ y hy
  -- Integrate over B in the box and sum over p
  have hc_le : ∀ p : ℕ, (1 : ℝ) / 4 ≤ 1 / (8 * a p) := by
    intro p
    have hap_le : a p ≤ 1 / 2 := by
      have h4 : (4 : ℝ)⁻¹ ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [a]
      linarith
    have h8a : 8 * a p ≤ 4 := by linarith
    have h8a_pos : 0 < 8 * a p := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) h8a_pos]
    linarith
  calc ∫⁻ B in {B : E k | ∀ i, |B i| ≤ b₀},
        (⨆ y ∈ {y : E (j + 1) | ‖tailE y - b₁‖ ≤ (j : ℝ) * r},
          ENNReal.ofReal (‖Ftr M lam r ρ (stack B w) y‖ ^ 2))
      ≤ ∫⁻ B in {B : E k | ∀ i, |B i| ≤ b₀},
          ENNReal.ofReal S_c *
            ∑ p ∈ Finset.range (M + 1), singleMajorant (a p) lam r ρ w b₁ B :=
        lintegral_mono hsup_le
    _ = ENNReal.ofReal S_c *
          ∑ p ∈ Finset.range (M + 1),
            ∫⁻ B in {B : E k | ∀ i, |B i| ≤ b₀}, singleMajorant (a p) lam r ρ w b₁ B := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ fun p _ ↦
            measurable_singleMajorant (by positivity : 0 < a p) hr ρ w b₁]
    _ ≤ ENNReal.ofReal S_c *
          ∑ p ∈ Finset.range (M + 1),
            ENNReal.ofReal (singleConst k j (a p) d C b₀ *
              r ^ (d - ((j : ℝ) + 1) - 1 - (k : ℝ) * lam) *
              hypDensity (1 / 4) r 1 w ρ b₁) := by
        refine ennreal_mul_le_left (Finset.sum_le_sum fun p _ ↦ ?_)
        refine (lintegral_singleMajorant_le (by positivity : 0 < a p) hd_pos hr hb ρ hball w hw b₁).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_left
          (hypDensity_anti_c (by norm_num) (hc_le p) hr w ρ b₁)
          (mul_nonneg (singleConst_nonneg k j (by positivity : 0 < a p) hb)
            (Real.rpow_nonneg hr.le _))
    _ = ENNReal.ofReal (S_c * S_1 * max C 0 * r ^ (d - (j + 1) - 1 - k * lam) *
          hypDensity (1 / 4) r 1 w ρ b₁) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦
            mul_nonneg (mul_nonneg (singleConst_nonneg k j (by positivity : 0 < a p) hb)
              (Real.rpow_nonneg hr.le _)) (hypDensity_nonneg _ _ hr w ρ b₁)),
          ← ENNReal.ofReal_mul hSc_nn]
        congr 1
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        change S_c * (S_C * _ * _) = _
        rw [hS_C]
        ring

/-- The transverse estimate (5.6), for the hyperplane of the last coordinates. -/
theorem transverse (hk : 1 ≤ k) (hj : 1 ≤ j) (M : ℕ) {d C R lam b₀ : ℝ} (hd : (j : ℝ) + 1 < d)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hb : 0 < b₀) : ∃ C' c : ℝ, 0 < c ∧
      ∀ (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ], Frost ρ d C →
        ρ (Metric.closedBall 0 R)ᶜ = 0 → ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ w ∈ box k j b₀, ∀ b₁ : E j,
          ∫⁻ B in {B : E k | ∀ i, |B i| ≤ b₀},
            (⨆ y ∈ {y : E (j + 1) | ‖tailE y - b₁‖ ≤ (j : ℝ) * r},
              ENNReal.ofReal (‖Ftr M lam r ρ (stack B w) y‖ ^ 2)) ≤
            ENNReal.ofReal (C' * r ^ (d - (j + 1) - 1 - k * lam) * hypDensity c r 1 w ρ b₁) := by
  have hd_pos : 0 < d := by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  obtain ⟨K, -, hK⟩ := transverse_radii (k := k) (j := j) M (lam := lam) hd_pos hb
  exact ⟨K * max C 0, 1 / 4, by norm_num, fun ρ _ hfrost _ r hr _ w hw b₁ ↦
    hK C ρ r hr (fun x n ↦ hfrost x _ (by positivity)) w hw b₁⟩

/-- The transverse estimate for a source that is only controlled at the scale `r`. -/
theorem transverse_scale (hk : 1 ≤ k) (hj : 1 ≤ j) (M : ℕ) {d D C R lam b₀ : ℝ}
    (hl0 : 0 < lam) (hl1 : lam < 1) (hb : 0 < b₀) : ∃ C' c : ℝ, 0 < c ∧
      ∀ (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ], ρ (Metric.closedBall 0 R)ᶜ = 0 →
        ∀ r : ℝ, 0 < r → r ≤ 1 → (∀ x, ∀ L : ℝ, 1 ≤ L →
          ρ (Metric.closedBall x (L * r)) ≤ ENNReal.ofReal (C * L ^ D * r ^ d)) →
        ∀ w ∈ box k j b₀, ∀ b₁ : E j,
          ∫⁻ B in {B : E k | ∀ i, |B i| ≤ b₀},
            (⨆ y ∈ {y : E (j + 1) | ‖tailE y - b₁‖ ≤ (j : ℝ) * r},
              ENNReal.ofReal (‖Ftr M lam r ρ (stack B w) y‖ ^ 2)) ≤
            ENNReal.ofReal (C' * r ^ (d - (j + 1) - 1 - k * lam) * hypDensity c r 1 w ρ b₁) := by
  have hD : 0 < max D 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨K, -, hK⟩ := transverse_radii (k := k) (j := j) M (lam := lam) hD hb
  refine ⟨K * max C 0, 1 / 4, by norm_num, fun ρ _ _ r hr _ hs w hw b₁ ↦ ?_⟩
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hball : ∀ x, ∀ n : ℕ, ρ (Metric.closedBall x (((n : ℝ) + 1) * r)) ≤
      ENNReal.ofReal (max C 0 * r ^ (d - max D 1) * (((n : ℝ) + 1) * r) ^ max D 1) := by
    intro x n
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    refine (hs x _ hn).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : max C 0 * r ^ (d - max D 1) * (((n : ℝ) + 1) * r) ^ max D 1 =
        max C 0 * ((n : ℝ) + 1) ^ max D 1 * r ^ d := by
      rw [Real.mul_rpow hn0 hr.le]
      have h2 : r ^ (d - max D 1) * r ^ max D 1 = r ^ d := by
        rw [← Real.rpow_add hr]
        congr 1
        ring
      rw [← h2]
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hn (le_max_left _ _))
      (Real.rpow_nonneg hn0 _) hC
  refine (hK _ ρ r hr hball w hw b₁).trans_eq ?_
  have h3 : r ^ (d - max D 1) * r ^ (max D 1 - ((j : ℝ) + 1) - 1 - k * lam) =
      r ^ (d - ((j : ℝ) + 1) - 1 - k * lam) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [max_eq_left (mul_nonneg hC (Real.rpow_nonneg hr.le _)), ← h3]
  congr 1
  ring

end KPlane
