-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.RectStep3_EnergyDecay

/-!
# Proposition 3.1 Step 4: Gaussian Smoothing Contradiction

Proves that no `RectBadFamily s K` can exist when `3 < s < 4`:
1. Identifies `ℝ × E 2` with `E 3` via `toE3` (`MeasurePreserving`), defines the two finite Borel
   measures `nu0 bad Q B₀` and `nuA bad a Q B₀` on `E 3`, and proves
   `charFun (nuA bad a Q B₀) (toE3 τ ζ) - charFun (nu0 bad Q B₀) (toE3 τ ζ) = deltaHat bad a Q B₀ τ ζ`.
2. Proves the elementary Gaussian smoothing `L²` inequality via `KPlane.J_eq_fourier` (no abstract
   Plancherel or Radon-Nikodym needed):
   `∫ (G_δ * α - G_δ * β)² ≤ (2π)⁻³ ∫ ‖charFun α - charFun β‖²` uniformly in `δ > 0`.
3. Takes `δ → 0+` then `ρ → 0+` using `shear_translate_forces_zero` to obtain
   `mass_tot ≤ C_V * (∫⁻ Q, ∫⁻ B₀, ∫⁻ τ, ∫⁻ ζ, ofReal (‖deltaHat bad a Q B₀ τ ζ‖²))^(1/2)`,
   which combined with `deltaHat_L2_tendsto_zero` contradicts `bad.hmass_pos`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Matrix

namespace SingletonRect.RectHelpers

open KPlane

local instance instSecondCountableMatrix4 (m n : ℕ) :
    SecondCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin n → ℝ))

local instance instSecondCountableOrthogonalGroup4 (n : ℕ) :
    SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

local instance instBorelSpaceOrthogonalGroup4 (n : ℕ) :
    BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Subtype.borelSpace _

private lemma isProbabilityMeasure_haarO4 (n : ℕ) : IsProbabilityMeasure (haarO n) :=
  ⟨by
    rw [haarO, ← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin n) ℝ)]
    exact Measure.haarMeasure_self⟩

/-! ### Part 1: Isometric identification `ℝ × E 2 ≃ E 3` and the measures `ν₀, ν_a` -/

/-- Identify `(t, z) ∈ ℝ × E 2` with `E 3` by placing `t` in coordinate `0` and `z` in `1, 2`. -/
def toE3 (t : ℝ) (z : E 2) : E 3 :=
  WithLp.toLp 2 (Fin.cons t fun i : Fin 2 ↦ z i)

lemma continuous_toE3 : Continuous fun p : ℝ × E 2 ↦ toE3 p.1 p.2 := by
  have hpi : Continuous fun p : ℝ × E 2 ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 (fun i : Fin 2 ↦ p.2 i) := by
    rw [continuous_pi_iff]; intro i
    refine Fin.cases continuous_fst (fun i' ↦ ?_) i
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i').comp continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi

lemma inner_toE3 (t τ : ℝ) (z ζ : E 2) :
    inner ℝ (toE3 t z) (toE3 τ ζ) = t * τ + inner ℝ z ζ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toE3, Fin.sum_univ_three,
    Fin.sum_univ_two]
  change τ * t + ζ 0 * z 0 + ζ 1 * z 1 = t * τ + (ζ 0 * z 0 + ζ 1 * z 1)
  ring

lemma measurePreserving_toE3 :
    MeasurePreserving (fun p : ℝ × E 2 ↦ toE3 p.1 p.2)
      ((volume : Measure ℝ).prod (volume : Measure (E 2)))
      (volume : Measure (E 3)) := by
  have h1 : MeasurePreserving (fun p : ℝ × E 2 ↦ (p.1, (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm p.2))
      ((volume : Measure ℝ).prod (volume : Measure (E 2)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (MeasurePreserving.id _).prod (PiLp.volume_preserving_ofLp (Fin 2))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      (volume : Measure (Fin 3 → ℝ)) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (E 3)) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hcomp := h3.comp (h2.comp h1)
  convert hcomp using 1
  ext ⟨t, z⟩ i
  fin_cases i <;> simp [toE3, MeasurableEquiv.piFinSuccAbove, Fin.insertNth]

/-- The shear map `Z 3 2 → E 3` at `(Q, B₀)`: `x ↦ toE3 (⟨wVec Q, x.1⟩) (PA (BMat Q B₀) x)`. -/
def shearE3 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) (x : Z 3 2) : E 3 :=
  toE3 (inner ℝ (wVec Q) x.1) (PA (BMat Q B₀) x)

lemma continuous_shearE3 :
    Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × Z 3 2 ↦
      shearE3 p.1.1 p.1.2 p.2 := by
  unfold shearE3
  have h1 : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × Z 3 2 ↦
      inner ℝ (wVec p.1.1) p.2.1 :=
    Continuous.inner (continuous_wVec.comp (continuous_fst.comp continuous_fst))
      (continuous_fst.comp continuous_snd)
  have hB : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × Z 3 2 ↦
      BMat p.1.1 p.1.2 :=
    continuous_packMat.comp (((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk
      (continuous_snd.comp continuous_fst))
  have h2 : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × Z 3 2 ↦
      PA (BMat p.1.1 p.1.2) p.2 := by
    unfold PA
    have hlin : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × Z 3 2 ↦
        Matrix.toEuclideanLin (BMat p.1.1 p.1.2) p.2.1 := by
      have hpi : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × Z 3 2 ↦
          fun i : Fin 2 ↦ ∑ j : Fin 3, (BMat p.1.1 p.1.2) i j * p.2.1 j := by
        rw [continuous_pi_iff]; intro i
        simp_rw [Fin.sum_univ_three]
        have hterm : ∀ j : Fin 3, Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × Z 3 2 ↦
            (BMat p.1.1 p.1.2) i j * p.2.1 j := fun j ↦
          ((continuous_apply j).comp ((continuous_apply i).comp hB)).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp (continuous_fst.comp continuous_snd))
        exact ((hterm 0).add (hterm 1)).add (hterm 2)
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi
    exact (continuous_snd.comp continuous_snd).sub hlin
  exact continuous_toE3.comp (h1.prodMk h2)

lemma continuous_shearE3_fixed (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) :
    Continuous (shearE3 Q B₀) :=
  continuous_shearE3.comp ((continuous_const (y := (Q, B₀))).prodMk continuous_id)

/-- The untranslated measure `ν_{Q, B₀, 0} = ∫_c (shearE3 Q B₀)_# σ_{packMat Q c B₀} dc` on `E 3`. -/
def nu0 {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) : Measure (E 3) :=
  ((volume : Measure (E 2)).bind fun c ↦ bad.σ (packMat Q c B₀)).map (shearE3 Q B₀)

/-- The translated measure `ν_{Q, B₀, a}` on `E 3` obtained by translating `shearE3 Q B₀ x` by
`u • toE3 1 c` averaged uniformly over `u ∈ [-a, a]`. -/
def nuA {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) (a : ℝ)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) : Measure (E 3) :=
  (ENNReal.ofReal (1 / (2 * a))) •
    ((volume.restrict (Icc (-a) a)).bind fun u ↦
      (volume : Measure (E 2)).bind fun c ↦
        (bad.σ (packMat Q c B₀)).map (fun x ↦ shearE3 Q B₀ x + u • toE3 1 c))

/-- AEMeasurability of `c ↦ bad.σ (packMat Q c B₀)`. -/
private lemma measurable_sigma_packMat {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) :
    Measurable fun c : E 2 ↦ bad.σ (packMat Q c B₀) :=
  bad.σ.measurable.comp
    (continuous_packMat.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).measurable

/-- AEMeasurability of `c ↦ (bad.σ (packMat Q c B₀)).map (fun x ↦ shearE3 Q B₀ x + u • toE3 1 c)`. -/
private lemma measurable_shifted_sigma {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) (u : ℝ) :
    Measurable fun c : E 2 ↦
      (bad.σ (packMat Q c B₀)).map (fun x ↦ shearE3 Q B₀ x + u • toE3 1 c) := by
  letI : IsSFiniteKernel bad.σ := bad.hSFin
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have hEq : (fun c : E 2 ↦
      ((bad.σ (packMat Q c B₀)).map (fun x ↦ shearE3 Q B₀ x + u • toE3 1 c)) S) =
      fun c : E 2 ↦ ∫⁻ x : Z 3 2,
        {p : E 2 × Z 3 2 | shearE3 Q B₀ p.2 + u • toE3 1 p.1 ∈ S}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (c, x)
        ∂(bad.σ (packMat Q c B₀)) := by
    ext c
    have hc_shift : Continuous fun x : Z 3 2 ↦ shearE3 Q B₀ x + u • toE3 1 c :=
      (continuous_shearE3_fixed Q B₀).add continuous_const
    rw [Measure.map_apply hc_shift.measurable hS]
    have hpre : MeasurableSet ((fun x : Z 3 2 ↦ shearE3 Q B₀ x + u • toE3 1 c) ⁻¹' S) :=
      hS.preimage hc_shift.measurable
    rw [← setLIntegral_one, ← lintegral_indicator hpre]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : shearE3 Q B₀ x + u • toE3 1 c ∈ S <;> simp [hx]
  rw [hEq]
  have hS_prod : MeasurableSet {p : E 2 × Z 3 2 | shearE3 Q B₀ p.2 + u • toE3 1 p.1 ∈ S} := by
    have hc : Continuous fun p : E 2 × Z 3 2 ↦ shearE3 Q B₀ p.2 + u • toE3 1 p.1 :=
      ((continuous_shearE3_fixed Q B₀).comp continuous_snd).add
        ((continuous_const (y := u)).smul (continuous_toE3.comp ((continuous_const (y := (1 : ℝ))).prodMk continuous_fst)))
    exact hS.preimage hc.measurable
  let hker : Kernel (E 2) (Z 3 2) :=
    Kernel.comap bad.σ (fun c : E 2 ↦ packMat Q c B₀)
      (continuous_packMat.comp (((continuous_const (y := Q)).prodMk continuous_id).prodMk (continuous_const (y := B₀)))).measurable
  have hprod : Measurable (Function.uncurry fun (c : E 2) (x : Z 3 2) ↦
      {p : E 2 × Z 3 2 | shearE3 Q B₀ p.2 + u • toE3 1 p.1 ∈ S}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (c, x)) :=
    measurable_const.indicator hS_prod
  simpa [hker, Kernel.comap_apply] using Measurable.lintegral_kernel_prod_right (κ := hker) hprod

/-- Uniform total mass bound for `nu0` and `nuA` (`≤ (4b)^2 * Cmass`). -/
lemma nu0_univ_le {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) :
    nu0 bad Q B₀ univ ≤ ENNReal.ofReal ((4 * bad.b) ^ 2 * bad.Cmass) := by
  unfold nu0
  have hc : Continuous (shearE3 Q B₀) := continuous_shearE3_fixed Q B₀
  rw [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ,
    Measure.bind_apply MeasurableSet.univ (measurable_sigma_packMat bad Q B₀).aemeasurable]
  let boxC : Set (E 2) := {c : E 2 | ∀ i : Fin 2, |c i| ≤ 2 * bad.b}
  have hbox_meas : MeasurableSet boxC := by
    have hEq : boxC = ⋂ i : Fin 2, {c : E 2 | |c i| ≤ 2 * bad.b} := by ext c; simp [boxC]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i))
        continuous_const |>.measurableSet
  have hle : ∀ c : E 2, bad.σ (packMat Q c B₀) univ ≤
      boxC.indicator (fun _ ↦ ENNReal.ofReal bad.Cmass) c := by
    intro c
    by_cases hc_mem : c ∈ boxC
    · rw [indicator_of_mem hc_mem]; exact bad.hmass _
    · rw [indicator_of_notMem hc_mem]
      have hnot : packMat Q c B₀ ∉ box 3 2 bad.b := fun hin ↦
        hc_mem (packMat_mem_box_bounds bad.hb hin).1
      rw [bad.hzero _ hnot]; simp
  calc ∫⁻ c : E 2, bad.σ (packMat Q c B₀) univ ∂volume
      ≤ ∫⁻ c : E 2, boxC.indicator (fun _ ↦ ENNReal.ofReal bad.Cmass) c ∂volume := lintegral_mono hle
    _ = ENNReal.ofReal bad.Cmass * (volume : Measure (E 2)) boxC := by
        rw [lintegral_indicator hbox_meas, setLIntegral_const]
    _ = ENNReal.ofReal ((4 * bad.b) ^ 2 * bad.Cmass) := by
        have hvol : (volume : Measure (E 2)) boxC = ENNReal.ofReal ((4 * bad.b) ^ 2) := by
          let e : E 2 ≃ᵐ ℝ × ℝ :=
            (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
          have hmp : MeasurePreserving e (volume : Measure (E 2))
              ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
            (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
          have hset : boxC = e ⁻¹' (Icc (-(2 * bad.b)) (2 * bad.b) ×ˢ Icc (-(2 * bad.b)) (2 * bad.b)) := by
            ext c; simp only [boxC, mem_preimage, mem_prod, mem_Icc, e, MeasurableEquiv.trans_apply,
              MeasurableEquiv.finTwoArrow_apply, Fin.forall_fin_two, abs_le]; rfl
          rw [hset, hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
            Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith [bad.hb])]
          congr 1; ring
        rw [hvol, ← ENNReal.ofReal_mul bad.hCmass.le]; congr 1; ring

lemma nuA_apply_eq {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) {a : ℝ} (ha : 0 < a)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) {S : Set (E 3)} (hS : MeasurableSet S) :
    nuA bad a Q B₀ S = ENNReal.ofReal (1 / (2 * a)) *
      ∫⁻ u in Icc (-a) a, ∫⁻ c : E 2,
        bad.σ (packMat Q c B₀) ((fun x ↦ shearE3 Q B₀ x + u • toE3 1 c) ⁻¹' S) ∂volume ∂volume := by
  letI : IsSFiniteKernel bad.σ := bad.hSFin
  unfold nuA
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  have hmeas_u : Measurable fun u : ℝ ↦
      (volume : Measure (E 2)).bind fun c ↦
        (bad.σ (packMat Q c B₀)).map (fun x ↦ shearE3 Q B₀ x + u • toE3 1 c) := by
    refine Measure.measurable_of_measurable_coe _ fun T hT ↦ ?_
    have hEq : (fun u : ℝ ↦ ((volume : Measure (E 2)).bind fun c ↦
        (bad.σ (packMat Q c B₀)).map (fun x ↦ shearE3 Q B₀ x + u • toE3 1 c)) T) =
        fun u : ℝ ↦ ∫⁻ c : E 2, ∫⁻ x : Z 3 2,
          {q : (ℝ × E 2) × Z 3 2 | shearE3 Q B₀ q.2 + q.1.1 • toE3 1 q.1.2 ∈ T}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ((u, c), x) ∂(bad.σ (packMat Q c B₀)) ∂volume := by
      ext u
      rw [Measure.bind_apply hT (measurable_shifted_sigma bad Q B₀ u).aemeasurable]
      congr 1; ext c
      have hc : Continuous fun x : Z 3 2 ↦ shearE3 Q B₀ x + u • toE3 1 c :=
        (continuous_shearE3_fixed Q B₀).add continuous_const
      rw [Measure.map_apply hc.measurable hT]
      have hpre := hT.preimage hc.measurable
      rw [← setLIntegral_one, ← lintegral_indicator hpre]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : shearE3 Q B₀ x + u • toE3 1 c ∈ T <;> simp [hx]
    rw [hEq]
    have hT_prod : MeasurableSet {q : (ℝ × E 2) × Z 3 2 | shearE3 Q B₀ q.2 + q.1.1 • toE3 1 q.1.2 ∈ T} := by
      have hc : Continuous fun q : (ℝ × E 2) × Z 3 2 ↦
          shearE3 Q B₀ q.2 + q.1.1 • toE3 1 q.1.2 :=
        ((continuous_shearE3_fixed Q B₀).comp continuous_snd).add
          ((continuous_fst.comp continuous_fst).smul
            (continuous_toE3.comp (continuous_const.prodMk (continuous_snd.comp continuous_fst))))
      exact hT.preimage hc.measurable
    let κ : Kernel (ℝ × E 2) (Z 3 2) :=
      Kernel.comap bad.σ (fun p : ℝ × E 2 ↦ packMat Q p.2 B₀)
        (continuous_packMat.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_const)).measurable
    have hm1 : Measurable fun p : ℝ × E 2 ↦ ∫⁻ x : Z 3 2,
        {q : (ℝ × E 2) × Z 3 2 | shearE3 Q B₀ q.2 + q.1.1 • toE3 1 q.1.2 ∈ T}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (p, x) ∂(bad.σ (packMat Q p.2 B₀)) := by
      have hprod : Measurable (Function.uncurry fun (p : ℝ × E 2) (x : Z 3 2) ↦
          {q : (ℝ × E 2) × Z 3 2 | shearE3 Q B₀ q.2 + q.1.1 • toE3 1 q.1.2 ∈ T}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (p, x)) := measurable_const.indicator hT_prod
      simpa [κ, Kernel.comap_apply] using Measurable.lintegral_kernel_prod_right (κ := κ) hprod
    exact hm1.lintegral_prod_right'
  rw [Measure.bind_apply hS hmeas_u.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
  rw [Measure.bind_apply hS (measurable_shifted_sigma bad Q B₀ u).aemeasurable]
  congr 1; ext c
  have hc : Continuous fun x : Z 3 2 ↦ shearE3 Q B₀ x + u • toE3 1 c :=
    (continuous_shearE3_fixed Q B₀).add continuous_const
  exact Measure.map_apply hc.measurable hS

lemma nuA_univ_eq_nu0_univ {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) {a : ℝ} (ha : 0 < a)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) :
    nuA bad a Q B₀ univ = nu0 bad Q B₀ univ := by
  rw [nuA_apply_eq bad ha Q B₀ MeasurableSet.univ]
  simp only [preimage_univ, setLIntegral_const, Real.volume_Icc]
  have h1 : ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal (a - -a) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have : 1 / (2 * a) * (a - -a) = 1 := by field_simp [ha.ne']; ring
    rw [this, ENNReal.ofReal_one]
  rw [mul_comm (∫⁻ c : E 2, bad.σ (packMat Q c B₀) univ ∂volume), ← mul_assoc, h1, one_mul]
  unfold nu0
  have hc : Continuous (shearE3 Q B₀) := continuous_shearE3_fixed Q B₀
  rw [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ,
    Measure.bind_apply MeasurableSet.univ (measurable_sigma_packMat bad Q B₀).aemeasurable]

instance isFiniteMeasure_nu0 {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) : IsFiniteMeasure (nu0 bad Q B₀) :=
  ⟨lt_of_le_of_lt (nu0_univ_le bad Q B₀) ENNReal.ofReal_lt_top⟩

lemma isFiniteMeasure_nuA {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) {a : ℝ} (ha : 0 < a)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) : IsFiniteMeasure (nuA bad a Q B₀) :=
  ⟨by rw [nuA_univ_eq_nu0_univ bad ha Q B₀]; exact measure_lt_top _ _⟩

/-! ### Part 2: Identification `charFun (nuA) - charFun (nu0) = deltaHat` -/

/-- For any bounded measurable `f : E 3 → ℂ`, integral against `nu0` equals `∫ c, ∫ x, f (shearE3 x)`. -/
private lemma integral_nu0_eq {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) {f : E 3 → ℂ} (hf_cont : Continuous f)
    {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M) :
    ∫ y : E 3, f y ∂(nu0 bad Q B₀) =
      ∫ c : E 2, ∫ x : Z 3 2, f (shearE3 Q B₀ x) ∂(bad.σ (packMat Q c B₀)) ∂volume := by
  letI : IsSFiniteKernel bad.σ := bad.hSFin
  let κ : Kernel (E 2) (Z 3 2) :=
    Kernel.comap bad.σ (fun c : E 2 ↦ packMat Q c B₀)
      (continuous_packMat.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).measurable
  have hSFin_κ : IsSFiniteKernel κ := inferInstance
  have hbind_eq : (volume : Measure (E 2)).bind (fun c ↦ bad.σ (packMat Q c B₀)) =
      ((volume : Measure (E 2)).compProd κ).map Prod.snd := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.bind_apply hS (measurable_sigma_packMat bad Q B₀).aemeasurable,
      Measure.map_apply measurable_snd hS, Measure.compProd_apply (hS.preimage measurable_snd)]
    rfl
  have hc_sh : Continuous (shearE3 Q B₀) := continuous_shearE3_fixed Q B₀
  have hcomp_fin : IsFiniteMeasure ((volume : Measure (E 2)).compProd κ) := by
    constructor
    rw [Measure.compProd_apply MeasurableSet.univ]
    have hEq : ∫⁻ c : E 2, κ c (Prod.mk c ⁻¹' univ) ∂volume = nu0 bad Q B₀ univ := by
      unfold nu0
      rw [Measure.map_apply hc_sh.measurable MeasurableSet.univ, preimage_univ,
        Measure.bind_apply MeasurableSet.univ (measurable_sigma_packMat bad Q B₀).aemeasurable]
      rfl
    rw [hEq]; exact measure_lt_top _ _
  have hint_f : Integrable (fun p : E 2 × Z 3 2 ↦ f (shearE3 Q B₀ p.2))
      ((volume : Measure (E 2)).compProd κ) :=
    (integrable_const (max 0 M)).mono'
      (hf_cont.comp (hc_sh.comp continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ (hM _).trans (le_max_right _ _))
  unfold nu0
  rw [hbind_eq, integral_map hc_sh.measurable.aemeasurable hf_cont.aestronglyMeasurable]
  have hmap2 := integral_map (μ := (volume : Measure (E 2)).compProd κ) (φ := Prod.snd)
    measurable_snd.aemeasurable (hf_cont.comp hc_sh).aestronglyMeasurable
  exact hmap2.trans (by simpa [κ, Kernel.comap_apply] using MeasureTheory.Measure.integral_compProd hint_f)

/-- Exact Fourier difference identity:
`charFun (nuA bad a Q B₀) (toE3 τ ζ) - charFun (nu0 bad Q B₀) (toE3 τ ζ) = deltaHat bad a Q B₀ τ ζ`. -/
theorem charFun_nuA_sub_nu0 {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) {a : ℝ} (ha : 0 < a)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) (τ : ℝ) (ζ : E 2) :
    charFun (nuA bad a Q B₀) (toE3 τ ζ) - charFun (nu0 bad Q B₀) (toE3 τ ζ) =
      deltaHat bad a Q B₀ τ ζ := by
  letI : IsSFiniteKernel bad.σ := bad.hSFin
  haveI := isFiniteMeasure_nuA bad ha Q B₀
  -- Phase identity for `PA (BMat Q B₀) x` vs `PA (packMat Q c B₀) x`.
  have hphase : ∀ (c : E 2) (x : Z 3 2),
      inner ℝ (shearE3 Q B₀ x) (toE3 τ ζ) =
      inner ℝ x.1 ((τ + inner ℝ c ζ) • wVec Q) + inner ℝ (PA (packMat Q c B₀) x) ζ := by
    intro c x
    unfold shearE3
    rw [inner_toE3, packMat_eq_add_outerMat, PA_add_outerMat, inner_sub_left, inner_smul_left,
      inner_smul_right, real_inner_comm (wVec Q) x.1]
    simp only [conj_trivial]
    ring
  -- Step 1: `charFun (nu0 bad Q B₀) (toE3 τ ζ) = ∫ c, gFourier bad.σ (packMat Q c B₀) ((τ + ⟨c, ζ⟩) • wVec Q) ζ`.
  have h0 : charFun (nu0 bad Q B₀) (toE3 τ ζ) =
      ∫ c : E 2, gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ ∂volume := by
    rw [charFun_apply]
    have hcont : Continuous fun y : E 3 ↦ Complex.exp (((inner ℝ y (toE3 τ ζ) : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    rw [integral_nu0_eq bad Q B₀ hcont (M := 1) (fun y ↦ by rw [Complex.norm_exp_ofReal_mul_I])]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    unfold gFourier
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hphase c x]
  -- Step 2: `charFun (nuA bad a Q B₀) (toE3 τ ζ)` via `compProd` over `Icc (-a) a × E 2` and `Z 3 2`.
  let μ_uc : Measure (ℝ × E 2) := (volume.restrict (Icc (-a) a)).prod (volume : Measure (E 2))
  let κ : Kernel (ℝ × E 2) (Z 3 2) :=
    Kernel.comap bad.σ (fun p : ℝ × E 2 ↦ packMat Q p.2 B₀)
      (continuous_packMat.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_const)).measurable
  have hSFin_κ : IsSFiniteKernel κ := inferInstance
  let Φ : (ℝ × E 2) × Z 3 2 → E 3 := fun q ↦ shearE3 Q B₀ q.2 + q.1.1 • toE3 1 q.1.2
  have hΦ_cont : Continuous Φ :=
    ((continuous_shearE3_fixed Q B₀).comp continuous_snd).add
      ((continuous_fst.comp continuous_fst).smul
        (continuous_toE3.comp (continuous_const.prodMk (continuous_snd.comp continuous_fst))))
  have hnuA_eq : nuA bad a Q B₀ =
      (ENNReal.ofReal (1 / (2 * a))) • ((μ_uc.compProd κ).map Φ) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [nuA_apply_eq bad ha Q B₀ hS, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hΦ_cont.measurable hS, Measure.compProd_apply (hS.preimage hΦ_cont.measurable)]
    congr 1
    have hmeas_int : Measurable fun p : ℝ × E 2 ↦
        κ p (Prod.mk p ⁻¹' (Φ ⁻¹' S)) := by
      have hprod : Measurable (Function.uncurry fun (p : ℝ × E 2) (x : Z 3 2) ↦
          (Φ ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, x)) :=
        measurable_const.indicator (hS.preimage hΦ_cont.measurable)
      have hm := Measurable.lintegral_kernel_prod_right (κ := κ) hprod
      have hEq : (fun p : ℝ × E 2 ↦ κ p (Prod.mk p ⁻¹' (Φ ⁻¹' S))) =
          fun p ↦ ∫⁻ x : Z 3 2, (Φ ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, x) ∂(κ p) := by
        ext p
        have hpre : MeasurableSet (Prod.mk p ⁻¹' (Φ ⁻¹' S)) :=
          (hS.preimage hΦ_cont.measurable).preimage (measurable_const.prodMk measurable_id)
        rw [← setLIntegral_one, ← lintegral_indicator hpre]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : (p, x) ∈ Φ ⁻¹' S <;> simp [hx]
      rw [hEq]; exact hm
    rw [MeasureTheory.lintegral_prod _ hmeas_int.aemeasurable]
    rfl
  have hcomp_fin : IsFiniteMeasure (μ_uc.compProd κ) := by
    constructor
    have hEq : (μ_uc.compProd κ) univ = ENNReal.ofReal (2 * a) * nu0 bad Q B₀ univ := by
      have h1 := nuA_univ_eq_nu0_univ bad ha Q B₀
      rw [hnuA_eq, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hΦ_cont.measurable MeasurableSet.univ, preimage_univ] at h1
      have hne0 : ENNReal.ofReal (1 / (2 * a)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      calc (μ_uc.compProd κ) univ
          = ENNReal.ofReal (2 * a) * (ENNReal.ofReal (1 / (2 * a)) * (μ_uc.compProd κ) univ) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have : (2 * a) * (1 / (2 * a)) = 1 := by field_simp [ha.ne']
            rw [this, ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal (2 * a) * nu0 bad Q B₀ univ := by rw [h1]
    rw [hEq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hA : charFun (nuA bad a Q B₀) (toE3 τ ζ) =
      ∫ c : E 2, (((1 / (2 * a) : ℝ) : ℂ) *
        (∫ u in (-a)..a, Complex.exp (((u * (τ + inner ℝ c ζ) : ℝ) : ℂ) * Complex.I))) *
        gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ ∂volume := by
    rw [charFun_apply, hnuA_eq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    have hcont : Continuous fun y : E 3 ↦ Complex.exp (((inner ℝ y (toE3 τ ζ) : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    rw [integral_map hΦ_cont.measurable.aemeasurable hcont.aestronglyMeasurable]
    have hint_Φ : Integrable (fun q : (ℝ × E 2) × Z 3 2 ↦
        Complex.exp (((inner ℝ (Φ q) (toE3 τ ζ) : ℝ) : ℂ) * Complex.I)) (μ_uc.compProd κ) :=
      (integrable_const (1 : ℝ)).mono' (hcont.comp hΦ_cont).aestronglyMeasurable
        (ae_of_all _ fun q ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    rw [MeasureTheory.Measure.integral_compProd hint_Φ]
    -- Simplify inner integral over `x` to `exp(i u (τ + ⟨c, ζ⟩)) * gFourier`.
    have hinner : ∀ p : ℝ × E 2,
        (∫ x : Z 3 2, Complex.exp (((inner ℝ (Φ (p, x)) (toE3 τ ζ) : ℝ) : ℂ) * Complex.I) ∂(κ p)) =
        Complex.exp (((p.1 * (τ + inner ℝ p.2 ζ) : ℝ) : ℂ) * Complex.I) *
          gFourier bad.σ (packMat Q p.2 B₀) ((τ + inner ℝ p.2 ζ) • wVec Q) ζ := by
      intro p
      change (∫ x : Z 3 2, Complex.exp (((inner ℝ (shearE3 Q B₀ x + p.1 • toE3 1 p.2) (toE3 τ ζ) : ℝ) : ℂ) * Complex.I)
        ∂(bad.σ (packMat Q p.2 B₀))) = _
      unfold gFourier
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← Complex.exp_add, inner_add_left, inner_smul_left, inner_toE3, one_mul, hphase p.2 x]
      simp only [conj_trivial]
      congr 1; push_cast; ring
    simp_rw [hinner]
    -- Swap `u ∈ [-a, a]` and `c : E 2` via Fubini (supported on `[-2b, 2b]^2`).
    have hint_uc : Integrable (fun p : ℝ × E 2 ↦
        Complex.exp (((p.1 * (τ + inner ℝ p.2 ζ) : ℝ) : ℂ) * Complex.I) *
          gFourier bad.σ (packMat Q p.2 B₀) ((τ + inner ℝ p.2 ζ) • wVec Q) ζ) μ_uc := by
      let boxC : Set (E 2) := {c : E 2 | ∀ i : Fin 2, |c i| ≤ 2 * bad.b}
      have hbox_meas : MeasurableSet boxC := by
        have hEq : boxC = ⋂ i : Fin 2, {c : E 2 | |c i| ≤ 2 * bad.b} := by ext c; simp [boxC]
        rw [hEq]
        exact MeasurableSet.iInter fun i ↦
          isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i))
            continuous_const |>.measurableSet
      have hbox_fin : (volume : Measure (E 2)) boxC ≠ ⊤ := by
        have hvol : (volume : Measure (E 2)) boxC = ENNReal.ofReal ((4 * bad.b) ^ 2) := by
          let e : E 2 ≃ᵐ ℝ × ℝ :=
            (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
          have hmp : MeasurePreserving e (volume : Measure (E 2))
              ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
            (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
          have hset : boxC = e ⁻¹' (Icc (-(2 * bad.b)) (2 * bad.b) ×ˢ Icc (-(2 * bad.b)) (2 * bad.b)) := by
            ext c; simp only [boxC, mem_preimage, mem_prod, mem_Icc, e, MeasurableEquiv.trans_apply,
              MeasurableEquiv.finTwoArrow_apply, Fin.forall_fin_two, abs_le]; rfl
          rw [hset, hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
            Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith [bad.hb])]
          congr 1; ring
        rw [hvol]; exact ENNReal.ofReal_ne_top
      have hdom : Integrable (fun p : ℝ × E 2 ↦ boxC.indicator (fun _ ↦ bad.Cmass) p.2) μ_uc := by
        have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc (-a) a)) :=
          integrableOn_const (hs := measure_Icc_lt_top.ne)
        have h2 : Integrable (boxC.indicator (fun _ ↦ bad.Cmass)) (volume : Measure (E 2)) :=
          (integrableOn_const (C := bad.Cmass) (hs := hbox_fin)).integrable_indicator hbox_meas
        simpa using h1.mul_prod h2
      refine hdom.mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · have hm1 : Measurable fun p : ℝ × E 2 ↦
            Complex.exp (((p.1 * (τ + inner ℝ p.2 ζ) : ℝ) : ℂ) * Complex.I) := by fun_prop
        have hm2 : Measurable fun p : ℝ × E 2 ↦
            gFourier bad.σ (packMat Q p.2 B₀) ((τ + inner ℝ p.2 ζ) • wVec Q) ζ := by
          have harg : Measurable fun p : ℝ × E 2 ↦
              ((packMat Q p.2 B₀, (τ + inner ℝ p.2 ζ) • wVec Q), ζ) :=
            ((continuous_packMat.comp (((continuous_const (y := Q)).prodMk continuous_snd).prodMk (continuous_const (y := B₀)))).prodMk
              (((continuous_const (y := τ)).add (Continuous.inner continuous_snd (continuous_const (y := ζ)))).smul
                (continuous_const (y := wVec Q)))).prodMk (continuous_const (y := ζ)) |>.measurable
          exact (measurable_gFourier bad).comp harg
        exact (hm1.mul hm2).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        by_cases hc : p.2 ∈ boxC
        · rw [indicator_of_mem hc]; exact norm_gFourier_le bad _ _ _
        · rw [indicator_of_notMem hc]
          have hnot : packMat Q p.2 B₀ ∉ box 3 2 bad.b := fun hin ↦
            hc (packMat_mem_box_bounds bad.hb hin).1
          rw [gFourier_eq_zero_of_not_mem_box bad hnot, norm_zero]
    rw [MeasureTheory.integral_prod_symm _ hint_uc, Complex.real_smul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    dsimp only
    rw [integral_mul_const, ← mul_assoc]
    congr 1; congr 1
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  -- Subtract `h0` from `hA`.
  have hint_0 : Integrable (fun c : E 2 ↦
      gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ) volume := by
    let boxC : Set (E 2) := {c : E 2 | ∀ i : Fin 2, |c i| ≤ 2 * bad.b}
    have hbox_meas : MeasurableSet boxC := by
      have hEq : boxC = ⋂ i : Fin 2, {c : E 2 | |c i| ≤ 2 * bad.b} := by ext c; simp [boxC]
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦
        isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i))
          continuous_const |>.measurableSet
    have hbox_fin : (volume : Measure (E 2)) boxC ≠ ⊤ := by
      have hvol : (volume : Measure (E 2)) boxC = ENNReal.ofReal ((4 * bad.b) ^ 2) := by
        let e : E 2 ≃ᵐ ℝ × ℝ :=
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
        have hmp : MeasurePreserving e (volume : Measure (E 2))
            ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
          (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
        have hset : boxC = e ⁻¹' (Icc (-(2 * bad.b)) (2 * bad.b) ×ˢ Icc (-(2 * bad.b)) (2 * bad.b)) := by
          ext c; simp only [boxC, mem_preimage, mem_prod, mem_Icc, e, MeasurableEquiv.trans_apply,
            MeasurableEquiv.finTwoArrow_apply, Fin.forall_fin_two, abs_le]; rfl
        rw [hset, hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
          Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith [bad.hb])]
        congr 1; ring
      rw [hvol]; exact ENNReal.ofReal_ne_top
    refine ((integrableOn_const (C := bad.Cmass) (hs := hbox_fin)).integrable_indicator hbox_meas).mono' ?_ (ae_of_all _ fun c ↦ ?_)
    · have harg : Measurable fun c : E 2 ↦ ((packMat Q c B₀, (τ + inner ℝ c ζ) • wVec Q), ζ) :=
        ((continuous_packMat.comp (((continuous_const (y := Q)).prodMk continuous_id).prodMk (continuous_const (y := B₀)))).prodMk
          (((continuous_const (y := τ)).add (Continuous.inner continuous_id (continuous_const (y := ζ)))).smul
            (continuous_const (y := wVec Q)))).prodMk (continuous_const (y := ζ)) |>.measurable
      exact ((measurable_gFourier bad).comp harg).aestronglyMeasurable
    · by_cases hc : c ∈ boxC
      · rw [indicator_of_mem hc]; exact norm_gFourier_le bad _ _ _
      · rw [indicator_of_notMem hc]
        have hnot : packMat Q c B₀ ∉ box 3 2 bad.b := fun hin ↦
          hc (packMat_mem_box_bounds bad.hb hin).1
        rw [gFourier_eq_zero_of_not_mem_box bad hnot, norm_zero]
  have hint_A : Integrable (fun c : E 2 ↦
      (((1 / (2 * a) : ℝ) : ℂ) *
        (∫ u in (-a)..a, Complex.exp (((u * (τ + inner ℝ c ζ) : ℝ) : ℂ) * Complex.I))) *
        gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ) volume := by
    refine (hint_0.norm.const_mul 3).mono' ?_ (ae_of_all _ fun c ↦ ?_)
    · have hm1 : Measurable fun c : E 2 ↦ multD a (τ + inner ℝ c ζ) + 1 :=
        (((continuous_multD a).comp (continuous_const.add (Continuous.inner continuous_id continuous_const))).add
          continuous_const).measurable
      have hEq1 : (fun c : E 2 ↦ ((1 / (2 * a) : ℝ) : ℂ) *
          (∫ u in (-a)..a, Complex.exp (((u * (τ + inner ℝ c ζ) : ℝ) : ℂ) * Complex.I))) =
          fun c ↦ multD a (τ + inner ℝ c ζ) + 1 := by ext c; unfold multD; ring
      have hEq2 : (fun c : E 2 ↦
          (((1 / (2 * a) : ℝ) : ℂ) *
            (∫ u in (-a)..a, Complex.exp (((u * (τ + inner ℝ c ζ) : ℝ) : ℂ) * Complex.I))) *
            gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ) =
          fun c ↦ (multD a (τ + inner ℝ c ζ) + 1) *
            gFourier bad.σ (packMat Q c B₀) ((τ + inner ℝ c ζ) • wVec Q) ζ := by
        ext c; rw [congrFun hEq1 c]
      rw [hEq2]
      exact (hm1.aestronglyMeasurable).mul hint_0.aestronglyMeasurable
    · rw [norm_mul]
      have hD : ‖((1 / (2 * a) : ℝ) : ℂ) *
          (∫ u in (-a)..a, Complex.exp (((u * (τ + inner ℝ c ζ) : ℝ) : ℂ) * Complex.I))‖ ≤ 3 := by
        have htri : ‖((1 / (2 * a) : ℝ) : ℂ) *
            (∫ u in (-a)..a, Complex.exp (((u * (τ + inner ℝ c ζ) : ℝ) : ℂ) * Complex.I))‖ =
            ‖multD a (τ + inner ℝ c ζ) + 1‖ := by congr 1; unfold multD; ring
        rw [htri]
        calc ‖multD a (τ + inner ℝ c ζ) + 1‖
            ≤ ‖multD a (τ + inner ℝ c ζ)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 + 1 := add_le_add ((translation_multiplier_bound ha _).trans (min_le_left _ _)) (by simp)
          _ = 3 := by norm_num
      exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  rw [hA, h0, ← integral_sub hint_A hint_0]
  unfold deltaHat multD
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  ring

/-! ### Part 3: Elementary Gaussian smoothing `L²` inequality via `J_eq_fourier` -/

/-- The normalized 3D Gaussian convolution `(G_δ * α)(y)` on `E 3`. -/
def gaussConv (δ : ℝ) (α : Measure (E 3)) (y : E 3) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
    ∫ x : E 3, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂α

/-- Convolution of two 3D Gaussians:
`∫ y, exp(-‖y - x₁‖²/(2δ²)) * exp(-‖y - x₂‖²/(2δ²)) dy = (π δ²)^(3/2) * exp(-‖x₁ - x₂‖²/(4δ²))`. -/
private lemma gauss_conv_3d {δ : ℝ} (hδ : 0 < δ) (x₁ x₂ : E 3) :
    ∫ y : E 3, Real.exp (-‖y - x₁‖ ^ 2 / (2 * δ ^ 2)) * Real.exp (-‖y - x₂‖ ^ 2 / (2 * δ ^ 2)) =
      (Real.pi) ^ ((3 : ℝ) / 2) * δ ^ (3 : ℝ) * Real.exp (-‖x₁ - x₂‖ ^ 2 / (4 * δ ^ 2)) := by
  set m : E 3 := ((1 / 2 : ℝ) • (x₁ + x₂))
  have hpara : ∀ y : E 3,
      -‖y - x₁‖ ^ 2 / (2 * δ ^ 2) + -‖y - x₂‖ ^ 2 / (2 * δ ^ 2) =
      -‖x₁ - x₂‖ ^ 2 / (4 * δ ^ 2) + -‖y - m‖ ^ 2 / δ ^ 2 := by
    intro y
    have hsq : ‖y - x₁‖ ^ 2 + ‖y - x₂‖ ^ 2 = 2 * ‖y - m‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 / 2 := by
      have h1 : y - x₁ = (y - m) - (1 / 2 : ℝ) • (x₁ - x₂) := by
        ext i; dsimp [m]; simp; ring
      have h2 : y - x₂ = (y - m) + (1 / 2 : ℝ) • (x₁ - x₂) := by
        ext i; dsimp [m]; simp; ring
      rw [h1, h2]
      have hp := parallelogram_law_with_norm ℝ (y - m) ((1 / 2 : ℝ) • (x₁ - x₂))
      have hn : ‖(1 / 2 : ℝ) • (x₁ - x₂)‖ = (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      rw [hn] at hp
      linarith [show ‖(y - m) + (1 / 2 : ℝ) • (x₁ - x₂)‖ ^ 2 =
          ‖(y - m) + (1 / 2 : ℝ) • (x₁ - x₂)‖ * ‖(y - m) + (1 / 2 : ℝ) • (x₁ - x₂)‖ by ring,
        show ‖(y - m) - (1 / 2 : ℝ) • (x₁ - x₂)‖ ^ 2 =
          ‖(y - m) - (1 / 2 : ℝ) • (x₁ - x₂)‖ * ‖(y - m) - (1 / 2 : ℝ) • (x₁ - x₂)‖ by ring,
        show ‖y - m‖ ^ 2 = ‖y - m‖ * ‖y - m‖ by ring]
    field_simp [hδ.ne']
    linarith
  have hrew : (fun y : E 3 ↦ Real.exp (-‖y - x₁‖ ^ 2 / (2 * δ ^ 2)) *
      Real.exp (-‖y - x₂‖ ^ 2 / (2 * δ ^ 2))) =
      fun y ↦ Real.exp (-‖x₁ - x₂‖ ^ 2 / (4 * δ ^ 2)) * Real.exp (-‖y - m‖ ^ 2 / δ ^ 2) := by
    ext y; rw [← Real.exp_add, ← Real.exp_add, hpara y]
  rw [hrew, integral_const_mul, integral_sub_right_eq_self (fun y : E 3 ↦ Real.exp (-‖y‖ ^ 2 / δ ^ 2)) m]
  -- Evaluate `∫ y : E 3, exp(-‖y‖^2 / δ^2) = π^(3/2) * δ^3`.
  have hg : ∫ y : E 3, Real.exp (-‖y‖ ^ 2 / δ ^ 2) = Real.pi ^ ((3 : ℝ) / 2) * δ ^ (3 : ℝ) := by
    have hb' : 0 < ((δ ^ 2)⁻¹ : ℂ).re := by
      have : ((δ ^ 2)⁻¹ : ℂ) = (((δ ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]; positivity
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E 3) hb' 0 0
    have hLHS : ((∫ y : E 3, Real.exp (-‖y‖ ^ 2 / δ ^ 2) : ℝ) : ℂ) =
        ∫ y : E 3, Complex.exp (-((δ ^ 2)⁻¹ : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2 +
          0 * ((inner ℝ (0 : E 3) y : ℝ) : ℂ)) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h, finrank_euclideanSpace_fin] at hLHS
    push_cast at hLHS
    have hRHS : ((Real.pi : ℂ) / ((δ ^ 2)⁻¹ : ℂ)) ^ ((3 : ℂ) / 2) *
        Complex.exp ((0 : ℂ) ^ 2 * ((‖(0 : E 3)‖ : ℝ) : ℂ) ^ 2 / (4 * ((δ ^ 2)⁻¹ : ℂ))) =
        ((Real.pi ^ ((3 : ℝ) / 2) * δ ^ (3 : ℝ) : ℝ) : ℂ) := by
      simp only [zero_pow two_ne_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
      have hdiv : (Real.pi : ℂ) / ((δ ^ 2)⁻¹ : ℂ) = ((Real.pi * δ ^ 2 : ℝ) : ℂ) := by
        push_cast; rw [div_inv_eq_mul]
      have h32 : (3 : ℂ) / 2 = (((3 : ℝ) / 2 : ℝ) : ℂ) := by simp
      rw [hdiv, h32, ← Complex.ofReal_cpow (by positivity)]
      congr 1
      rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg δ), ← Real.rpow_natCast δ 2,
        ← Real.rpow_mul hδ.le]
      congr 1; norm_num
    rw [hRHS] at hLHS
    exact Complex.ofReal_injective hLHS
  rw [hg]; ring

/-- Inner product of two Gaussian convolutions equals `(2π)^(-3/2) * J (√2 * δ) α β`. -/
private lemma integral_gaussConv_mul (α β : Measure (E 3)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : E 3, gaussConv δ α y * gaussConv δ β y =
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * J (Real.sqrt 2 * δ) α β := by
  have hpi := Real.pi_pos
  set cδ : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ))
  let F : E 3 × (E 3 × E 3) → ℝ := fun q ↦
    Real.exp (-‖q.1 - q.2.1‖ ^ 2 / (2 * δ ^ 2)) * Real.exp (-‖q.1 - q.2.2‖ ^ 2 / (2 * δ ^ 2))
  have hF_int : Integrable F ((volume : Measure (E 3)).prod (α.prod β)) := by
    have hF_meas : AEStronglyMeasurable F ((volume : Measure (E 3)).prod (α.prod β)) :=
      (Continuous.aestronglyMeasurable (by fun_prop))
    refine ⟨hF_meas, ?_⟩
    have hlin : ∫⁻ q, ENNReal.ofReal (F q) ∂((volume : Measure (E 3)).prod (α.prod β)) < ⊤ := by
      rw [MeasureTheory.lintegral_prod_symm (f := fun q ↦ ENNReal.ofReal (F q))
        (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous F).measurable).aemeasurable]
      have hinner : ∀ p : E 3 × E 3,
          ∫⁻ y : E 3, ENNReal.ofReal (F (y, p)) ∂volume ≤
            ENNReal.ofReal (Real.pi ^ ((3 : ℝ) / 2) * δ ^ (3 : ℝ)) := by
        intro p
        have hint_y : Integrable (fun y : E 3 ↦ F (y, p)) volume := by
          have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 3)
            (b := ((1 / (2 * δ ^ 2) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0
          have hg_r : Integrable (fun y : E 3 ↦ Real.exp (-‖y - p.1‖ ^ 2 / (2 * δ ^ 2))) volume := by
            have h0 : Integrable (fun y : E 3 ↦ Real.exp (-‖y‖ ^ 2 / (2 * δ ^ 2))) volume := by
              refine hg.norm.congr (ae_of_all _ fun y ↦ ?_)
              have e : -((1 / (2 * δ ^ 2) : ℝ) : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2 +
                  0 * ((inner ℝ (0 : E 3) y : ℝ) : ℂ) =
                  ((-‖y‖ ^ 2 / (2 * δ ^ 2) : ℝ) : ℂ) := by push_cast; ring
              show ‖Complex.exp _‖ = _
              rw [e, Complex.norm_exp, Complex.ofReal_re]
            exact h0.comp_sub_right p.1
          refine hg_r.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y ↦ ?_)
          dsimp [F]; rw [abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (Real.exp_nonneg _)
            (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ by dsimp [F]; positivity),
          gauss_conv_3d hδ p.1 p.2]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      calc ∫⁻ p : E 3 × E 3, ∫⁻ y : E 3, ENNReal.ofReal (F (y, p)) ∂volume ∂(α.prod β)
          ≤ ∫⁻ _p : E 3 × E 3, ENNReal.ofReal (Real.pi ^ ((3 : ℝ) / 2) * δ ^ (3 : ℝ)) ∂(α.prod β) :=
            lintegral_mono hinner
        _ = ENNReal.ofReal (Real.pi ^ ((3 : ℝ) / 2) * δ ^ (3 : ℝ)) * (α.prod β) univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    unfold HasFiniteIntegral
    have hnn : ∀ q, ‖F q‖ₑ = ENNReal.ofReal (F q) := fun q ↦
      Real.enorm_eq_ofReal (by dsimp [F]; positivity)
    simp_rw [hnn]
    exact hlin
  have hLHS : ∫ y : E 3, gaussConv δ α y * gaussConv δ β y =
      cδ ^ 2 * ∫ y : E 3, ∫ p : E 3 × E 3, F (y, p) ∂(α.prod β) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    unfold gaussConv
    have hpm : (∫ x : E 3, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂α) *
        (∫ x : E 3, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂β) =
        ∫ p : E 3 × E 3, F (y, p) ∂(α.prod β) :=
      (integral_prod_mul (fun x : E 3 ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)))
        (fun x : E 3 ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)))).symm
    dsimp [cδ]
    calc ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) * ∫ x, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂α) *
          ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) * ∫ x, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂β)
        = ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ))) ^ 2 *
          ((∫ x, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂α) *
            (∫ x, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂β)) := by ring
      _ = _ := by rw [hpm]
  rw [hLHS, integral_integral_swap hF_int]
  dsimp only [F]
  simp_rw [gauss_conv_3d hδ]
  rw [integral_const_mul]
  have hprod_eq : ∫ p : E 3 × E 3, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * δ ^ 2)) ∂(α.prod β) =
      gE (Real.sqrt 2 * δ) α β := by
    unfold gE
    have h4 : 2 * (Real.sqrt 2 * δ) ^ 2 = 4 * δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hint_p : Integrable (fun p : E 3 × E 3 ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * δ ^ 2))) (α.prod β) :=
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    rw [integral_prod _ hint_p]
    refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    rw [h4]
  rw [hprod_eq]
  unfold J
  have hconst : cδ ^ 2 * (Real.pi ^ ((3 : ℝ) / 2) * δ ^ (3 : ℝ)) =
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (Real.sqrt 2 * δ) ^ (-(3 : ℝ)) := by
    dsimp [cδ]
    have h2pi : ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
    have hδ2 : (δ ^ (-(3 : ℝ))) ^ 2 * δ ^ (3 : ℝ) = δ ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]; congr 1; norm_num
    have hsqrt2 : (Real.sqrt 2 * δ) ^ (-(3 : ℝ)) = (2 : ℝ) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg 2) hδ.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      congr 2; norm_num
    have h2pi_split : (2 * Real.pi) ^ (-(3 : ℝ)) * Real.pi ^ ((3 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) hpi.le, Real.mul_rpow (by norm_num) hpi.le]
      have h2_eq : (2 : ℝ) ^ (-(3 : ℝ)) = (2 : ℝ) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num
      have hpi_eq : Real.pi ^ (-(3 : ℝ)) * Real.pi ^ ((3 : ℝ) / 2) = Real.pi ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_add hpi]; congr 1; norm_num
      calc (2 : ℝ) ^ (-(3 : ℝ)) * Real.pi ^ (-(3 : ℝ)) * Real.pi ^ ((3 : ℝ) / 2)
          = (2 : ℝ) ^ (-(3 : ℝ)) * (Real.pi ^ (-(3 : ℝ)) * Real.pi ^ ((3 : ℝ) / 2)) := by ring
        _ = ((2 : ℝ) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2)) * Real.pi ^ (-(3 : ℝ) / 2) := by
            rw [h2_eq, hpi_eq]
        _ = (2 : ℝ) ^ (-(3 : ℝ) / 2) * Real.pi ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) := by ring
    rw [hsqrt2, mul_pow, h2pi]
    calc (2 * Real.pi) ^ (-(3 : ℝ)) * (δ ^ (-(3 : ℝ))) ^ 2 * (Real.pi ^ ((3 : ℝ) / 2) * δ ^ (3 : ℝ))
        = ((2 * Real.pi) ^ (-(3 : ℝ)) * Real.pi ^ ((3 : ℝ) / 2)) *
            ((δ ^ (-(3 : ℝ))) ^ 2 * δ ^ (3 : ℝ)) := by ring
      _ = ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2)) * δ ^ (-(3 : ℝ)) := by
          rw [h2pi_split, hδ2]
      _ = _ := by ring
  calc cδ ^ 2 * (Real.pi ^ ((3 : ℝ) / 2) * δ ^ (3 : ℝ) * gE (Real.sqrt 2 * δ) α β)
      = (cδ ^ 2 * (Real.pi ^ ((3 : ℝ) / 2) * δ ^ (3 : ℝ))) * gE (Real.sqrt 2 * δ) α β := by ring
    _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ((Real.sqrt 2 * δ) ^ (-(3 : ℝ)) * gE (Real.sqrt 2 * δ) α β) := by
        rw [hconst]; ring

/-- **Gaussian smoothing `L²` inequality (no Plancherel needed!):**
For any two finite measures `α, β` on `E 3` and any `δ > 0`,
`∫⁻ y, ofReal ((gaussConv δ α y - gaussConv δ β y)^2) ≤ ofReal ((2π)^(-3)) * ∫⁻ ξ, ofReal (‖charFun α ξ - charFun β ξ‖^2)`. -/
theorem lintegral_gaussConv_sub_sq_le (α β : Measure (E 3)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ y : E 3, ENNReal.ofReal ((gaussConv δ α y - gaussConv δ β y) ^ 2) ∂volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
        ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun α ξ - charFun β ξ‖ ^ 2) ∂volume := by
  have hpi := Real.pi_pos
  -- Integrability of `gaussConv δ μ₁ * gaussConv δ μ₂`.
  have hint_prod : ∀ (μ₁ μ₂ : Measure (E 3)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
      Integrable (fun y : E 3 ↦ gaussConv δ μ₁ y * gaussConv δ μ₂ y) volume := by
    intro μ₁ μ₂ _ _
    have hcont : ∀ (μ : Measure (E 3)) [IsFiniteMeasure μ], Continuous (gaussConv δ μ) := by
      intro μ _
      unfold gaussConv
      refine continuous_const.mul ?_
      rw [continuous_iff_continuousAt]
      intro y₀
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ : E 3 ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall fun y ↦ (Continuous.aestronglyMeasurable (by fun_prop))
      · exact Filter.Eventually.of_forall fun y ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      · exact integrable_const (1 : ℝ)
      · exact ae_of_all _ fun x ↦ (Continuous.continuousAt (by fun_prop))
    have hnn : ∀ y : E 3, 0 ≤ gaussConv δ μ₁ y * gaussConv δ μ₂ y := fun y ↦ by
      unfold gaussConv; exact mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.exp_nonneg _))
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.exp_nonneg _))
    -- Use Tonelli to bound `∫⁻ y, ofReal (gaussConv μ₁ * gaussConv μ₂) < ⊤`.
    have hfin : ∫⁻ y : E 3, ENNReal.ofReal (gaussConv δ μ₁ y * gaussConv δ μ₂ y) ∂volume < ⊤ := by
      have hle_const : ∀ y, gaussConv δ μ₁ y ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) * μ₁.real univ := by
        intro y; unfold gaussConv
        gcongr
        calc ∫ x : E 3, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂μ₁
            ≤ ∫ _x : E 3, (1 : ℝ) ∂μ₁ :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (integrable_const 1)
                (ae_of_all _ fun x ↦ Real.exp_le_one_iff.mpr
                  (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
          _ = μ₁.real univ := by simp
      have hL1 : ∫⁻ y : E 3, ENNReal.ofReal (gaussConv δ μ₂ y) ∂volume < ⊤ := by
        unfold gaussConv
        have hEq : ∀ y : E 3, ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
            ∫ x : E 3, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂μ₂) =
            ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ))) *
            ∫⁻ x : E 3, ENNReal.ofReal (Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2))) ∂μ₂ := by
          intro y
          rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal]
          · exact (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
              (ae_of_all _ fun x ↦ by
                rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
                exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
          · exact ae_of_all _ fun _ ↦ Real.exp_nonneg _
        simp_rw [hEq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        rw [lintegral_lintegral_swap
          (show AEMeasurable (Function.uncurry fun y x : E 3 ↦
            ENNReal.ofReal (Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)))) (volume.prod μ₂) from
            (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun p : E 3 × E 3 ↦
              Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * δ ^ 2))).measurable).aemeasurable)]
        have h1 : ∀ x : E 3, ∫⁻ y : E 3, ENNReal.ofReal (Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2))) ∂volume =
            ∫⁻ y : E 3, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / (2 * δ ^ 2))) ∂volume := fun x ↦
          lintegral_sub_right_eq_self (fun y : E 3 ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / (2 * δ ^ 2)))) x
        simp_rw [h1, lintegral_const]
        refine ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
        have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 3)
          (b := ((1 / (2 * δ ^ 2) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
        have hg_r : Integrable (fun y : E 3 ↦ Real.exp (-‖y‖ ^ 2 / (2 * δ ^ 2))) volume := by
          refine hg.congr (ae_of_all _ fun y ↦ ?_)
          have e : -((1 / (2 * δ ^ 2) : ℝ) : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2 +
              0 * ((inner ℝ (0 : E 3) y : ℝ) : ℂ) = ((-‖y‖ ^ 2 / (2 * δ ^ 2) : ℝ) : ℂ) := by push_cast; ring
          show ‖Complex.exp _‖ = _
          rw [e, Complex.norm_exp, Complex.ofReal_re]
        rw [← ofReal_integral_eq_lintegral_ofReal hg_r (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
        exact ENNReal.ofReal_lt_top
      calc ∫⁻ y : E 3, ENNReal.ofReal (gaussConv δ μ₁ y * gaussConv δ μ₂ y) ∂volume
          ≤ ∫⁻ y : E 3, ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) * μ₁.real univ) *
              ENNReal.ofReal (gaussConv δ μ₂ y) ∂volume := by
            refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hle_const y)
              (by unfold gaussConv; exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.exp_nonneg _)))
        _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) * μ₁.real univ) *
              ∫⁻ y : E 3, ENNReal.ofReal (gaussConv δ μ₂ y) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL1
    exact ⟨((hcont μ₁).mul (hcont μ₂)).aestronglyMeasurable, by
      simpa [HasFiniteIntegral, Real.enorm_eq_ofReal (hnn _)] using hfin⟩
  -- Expand `(gaussConv δ α - gaussConv δ β)^2` and apply `integral_gaussConv_mul` + `J_eq_fourier`.
  have hsq_int : Integrable (fun y : E 3 ↦ (gaussConv δ α y - gaussConv δ β y) ^ 2) volume := by
    have hEq : (fun y : E 3 ↦ (gaussConv δ α y - gaussConv δ β y) ^ 2) =
        fun y ↦ gaussConv δ α y * gaussConv δ α y - 2 * (gaussConv δ α y * gaussConv δ β y) +
          gaussConv δ β y * gaussConv δ β y := by ext y; ring
    rw [hEq]
    exact ((hint_prod α α).sub ((hint_prod α β).const_mul 2)).add (hint_prod β β)
  have hident : ∫ y : E 3, (gaussConv δ α y - gaussConv δ β y) ^ 2 =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ ξ : E 3, ‖charFun α ξ - charFun β ξ‖ ^ 2 * Real.exp (-(δ ^ 2 * ‖ξ‖ ^ 2)) := by
    have hEq : (fun y : E 3 ↦ (gaussConv δ α y - gaussConv δ β y) ^ 2) =
        fun y ↦ gaussConv δ α y * gaussConv δ α y -
          (gaussConv δ α y * gaussConv δ β y + gaussConv δ β y * gaussConv δ α y) +
          gaussConv δ β y * gaussConv δ β y := by ext y; ring
    have h1 := integral_add ((hint_prod α α).sub ((hint_prod α β).add (hint_prod β α))) (hint_prod β β)
    have h2 := integral_sub (hint_prod α α) ((hint_prod α β).add (hint_prod β α))
    have h3 := integral_add (hint_prod α β) (hint_prod β α)
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
    rw [hEq, h1, h2, h3,
      integral_gaussConv_mul α α hδ, integral_gaussConv_mul α β hδ,
      integral_gaussConv_mul β α hδ, integral_gaussConv_mul β β hδ]
    -- Rewrite via `J_eq_fourier` in `ℂ`.
    have ht : 0 < Real.sqrt 2 * δ := by positivity
    have hW_int : ∀ (μ₁ μ₂ : Measure (E 3)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
        Integrable (fun ξ : E 3 ↦ charFun μ₁ ξ * (starRingEnd ℂ) (charFun μ₂ ξ) *
          ((Real.exp (-((Real.sqrt 2 * δ) ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) volume := by
      intro μ₁ μ₂ _ _
      have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 3)
        (b := ((δ ^ 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
      have hg_r : Integrable (fun ξ : E 3 ↦ (μ₁.real univ * μ₂.real univ) * Real.exp (-(δ ^ 2 * ‖ξ‖ ^ 2))) volume := by
        refine (hg.const_mul (μ₁.real univ * μ₂.real univ)).congr (ae_of_all _ fun ξ ↦ ?_)
        have e : -((δ ^ 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 3) ξ : ℝ) : ℂ) =
            ((-(δ ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
        show _ * ‖Complex.exp _‖ = _
        rw [e, Complex.norm_exp, Complex.ofReal_re]
      refine hg_r.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact ((measurable_charFun.mul (Complex.continuous_conj.measurable.comp measurable_charFun)).mul
          (Continuous.measurable (by fun_prop))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        have hexp : -((Real.sqrt 2 * δ) ^ 2 * ‖ξ‖ ^ 2) / 2 = -(δ ^ 2 * ‖ξ‖ ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
        rw [hexp]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (norm_charFun_le ξ) (norm_charFun_le ξ) (norm_nonneg _) measureReal_nonneg)
          (Real.exp_nonneg _)
    apply Complex.ofReal_injective
    push_cast
    rw [J_eq_fourier α α ht, J_eq_fourier α β ht, J_eq_fourier β α ht, J_eq_fourier β β ht]
    have h2piC : (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]; congr 1; congr 1; norm_num
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    simp only [h3]
    have hcomb : (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ ξ : E 3, charFun α ξ * (starRingEnd ℂ) (charFun α ξ) *
              ((Real.exp (-((Real.sqrt 2 * δ) ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) -
        ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ ξ : E 3, charFun α ξ * (starRingEnd ℂ) (charFun β ξ) *
              ((Real.exp (-((Real.sqrt 2 * δ) ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) +
         (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ ξ : E 3, charFun β ξ * (starRingEnd ℂ) (charFun α ξ) *
              ((Real.exp (-((Real.sqrt 2 * δ) ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ))) +
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ ξ : E 3, charFun β ξ * (starRingEnd ℂ) (charFun β ξ) *
              ((Real.exp (-((Real.sqrt 2 * δ) ^ 2 * ‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) =
        (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
          ∫ ξ : E 3, ((‖charFun α ξ - charFun β ξ‖ ^ 2 * Real.exp (-(δ ^ 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
      simp_rw [← mul_assoc, h2piC]
      have ha1 := (integral_add (hW_int α β) (hW_int β α)).symm
      have ha2 := (integral_sub (hW_int α α) ((hW_int α β).add (hW_int β α))).symm
      have ha3 := (integral_add ((hW_int α α).sub ((hW_int α β).add (hW_int β α))) (hW_int β β)).symm
      simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 ha3
      rw [← mul_add, ← mul_sub, ← mul_add, ha1, ha2, ha3]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      have hexp : -((Real.sqrt 2 * δ) ^ 2 * ‖ξ‖ ^ 2) / 2 = -(δ ^ 2 * ‖ξ‖ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hnorm : ((‖charFun α ξ - charFun β ξ‖ ^ 2 : ℝ) : ℂ) =
          (charFun α ξ - charFun β ξ) * (starRingEnd ℂ) (charFun α ξ - charFun β ξ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hexp, Complex.ofReal_mul, hnorm, map_sub]
      ring
    rw [integral_complex_ofReal] at hcomb
    exact hcomb
  have hRHS_int : Integrable (fun ξ : E 3 ↦ ‖charFun α ξ - charFun β ξ‖ ^ 2 * Real.exp (-(δ ^ 2 * ‖ξ‖ ^ 2))) volume := by
    have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 3)
      (b := ((δ ^ 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
    have hg_r : Integrable (fun ξ : E 3 ↦ (α.real univ + β.real univ) ^ 2 * Real.exp (-(δ ^ 2 * ‖ξ‖ ^ 2))) volume := by
      refine (hg.const_mul ((α.real univ + β.real univ) ^ 2)).congr (ae_of_all _ fun ξ ↦ ?_)
      have e : -((δ ^ 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 3) ξ : ℝ) : ℂ) =
          ((-(δ ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
      show _ * ‖Complex.exp _‖ = _
      rw [e, Complex.norm_exp, Complex.ofReal_re]
    refine hg_r.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact (((measurable_charFun.sub measurable_charFun).norm.pow_const 2).mul
        (Continuous.measurable (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have htri : ‖charFun α ξ - charFun β ξ‖ ≤ α.real univ + β.real univ :=
        (norm_sub_le _ _).trans (add_le_add (norm_charFun_le ξ) (norm_charFun_le ξ))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htri 2) (Real.exp_nonneg _)
  calc ∫⁻ y : E 3, ENNReal.ofReal ((gaussConv δ α y - gaussConv δ β y) ^ 2) ∂volume
      = ENNReal.ofReal (∫ y : E 3, (gaussConv δ α y - gaussConv δ β y) ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
          ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun α ξ - charFun β ξ‖ ^ 2 * Real.exp (-(δ ^ 2 * ‖ξ‖ ^ 2))) ∂volume := by
        rw [hident, ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal hRHS_int (ae_of_all _ fun _ ↦ by positivity)]
    _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
          ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun α ξ - charFun β ξ‖ ^ 2) ∂volume := by
        refine mul_le_mul_right (lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal ?_) _
        exact mul_le_of_le_one_right (sq_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

/-! ### Part 4: Neighborhood limits `δ → 0+`, `ρ → 0+`, and the final contradiction -/

/-- The closed `ρ`-neighborhood of the compact image `shearE3 Q B₀ '' K` in `E 3`. -/
private def neighK (K : Set (Z 3 2)) (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) (ρ : ℝ) :
    Set (E 3) :=
  {y : E 3 | ∃ x ∈ K, ‖y - shearE3 Q B₀ x‖ ≤ ρ}

private lemma isClosed_neighK {K : Set (Z 3 2)} (hK : IsCompact K)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) (ρ : ℝ) :
    IsClosed (neighK K Q B₀ ρ) := by
  -- `neighK K Q B₀ ρ = Prod.fst '' ((univ ×ˢ K) ∩ {(y, x) | ‖y - shearE3 Q B₀ x‖ ≤ ρ})`?
  -- Equivalently, `Metric.cthickening ρ (shearE3 Q B₀ '' K)` is closed, or use sequential closedness!
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  choose x hxK hdist using hu
  obtain ⟨x₀, hx₀K, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hxK
  refine ⟨x₀, hx₀K, ?_⟩
  have hc : Continuous (shearE3 Q B₀) := continuous_shearE3_fixed Q B₀
  have hsub_lim : Tendsto (fun n ↦ ‖u (φ n) - shearE3 Q B₀ (x (φ n))‖) atTop
      (𝓝 ‖y - shearE3 Q B₀ x₀‖) :=
    ((hlim.comp hφ_mono.tendsto_atTop).sub (hc.continuousAt.tendsto.comp hφ_lim)).norm
  exact le_of_tendsto hsub_lim (Filter.Eventually.of_forall fun n ↦ hdist (φ n))

/-- Standard 3D Gaussian probability mass inside closed ball of radius `R`: tends to `1` as `R → ∞`. -/
private def gaussBallProb (R : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∫ w in Metric.closedBall (0 : E 3) R, Real.exp (-‖w‖ ^ 2 / 2)

private lemma gauss_integral_E3_eq_one :
    (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∫ w : E 3, Real.exp (-‖w‖ ^ 2 / 2) = 1 := by
  have h := gauss_conv_3d (δ := Real.sqrt 2) (by positivity) 0 0
  have h1 : ∀ y : E 3, Real.exp (-‖y - 0‖ ^ 2 / (2 * Real.sqrt 2 ^ 2)) *
      Real.exp (-‖y - 0‖ ^ 2 / (2 * Real.sqrt 2 ^ 2)) = Real.exp (-‖y‖ ^ 2 / 2) := by
    intro y; rw [sub_zero, ← Real.exp_add, Real.sq_sqrt (by norm_num)]; congr 1; ring
  simp_rw [h1, sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
  rw [h, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
    show (1 / 2 : ℝ) * 3 = (3 : ℝ) / 2 by norm_num,
    ← Real.mul_rpow Real.pi_pos.le (by norm_num),
    show Real.pi * (2 : ℝ) = 2 * Real.pi by ring, ← Real.rpow_add (by positivity)]
  norm_num

private lemma tendsto_gaussBallProb_atTop : Tendsto gaussBallProb atTop (𝓝 1) := by
  unfold gaussBallProb
  rw [← gauss_integral_E3_eq_one]
  refine Tendsto.const_mul _ ?_
  have hg : Integrable (fun w : E 3 ↦ Real.exp (-‖w‖ ^ 2 / 2)) volume := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 3)
      (b := ((1 / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; norm_num) 0 0).norm
    refine h.congr (ae_of_all _ fun w ↦ ?_)
    have e : -((1 / 2 : ℝ) : ℂ) * ((‖w‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : E 3) w : ℝ) : ℂ) =
        ((-‖w‖ ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    show ‖Complex.exp _‖ = _
    rw [e, Complex.norm_exp, Complex.ofReal_re]
  have hEq : ∀ R : ℝ, ∫ w in Metric.closedBall (0 : E 3) R, Real.exp (-‖w‖ ^ 2 / 2) =
      ∫ w : E 3, (Metric.closedBall (0 : E 3) R).indicator (fun w ↦ Real.exp (-‖w‖ ^ 2 / 2)) w :=
    fun R ↦ (integral_indicator measurableSet_closedBall).symm
  simp_rw [hEq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun w : E 3 ↦ Real.exp (-‖w‖ ^ 2 / 2)) ?_ ?_ hg ?_
  · exact Filter.Eventually.of_forall fun R ↦
      hg.aestronglyMeasurable.indicator measurableSet_closedBall
  · exact Filter.Eventually.of_forall fun R ↦ ae_of_all _ fun w ↦ by
      by_cases hw : w ∈ Metric.closedBall (0 : E 3) R
      · rw [indicator_of_mem hw, Real.norm_of_nonneg (Real.exp_nonneg _)]
      · rw [indicator_of_notMem hw, norm_zero]; exact Real.exp_nonneg _
  · refine ae_of_all _ fun w ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ‖w‖] with R hR
    rw [indicator_of_mem (by rw [Metric.mem_closedBall, dist_zero_right]; exact hR)]

/-- Lower bound for `∫_{y ∈ U_ρ} (G_δ * ν₀)(y) dy` in terms of `gaussBallProb (ρ / δ)`. -/
private lemma setIntegral_gaussConv_nu0_ge {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (nu0 bad Q B₀ univ).toReal * gaussBallProb (ρ / δ) ≤
      ∫ y in neighK K Q B₀ ρ, gaussConv δ (nu0 bad Q B₀) y := by
  have hU_meas : MeasurableSet (neighK K Q B₀ ρ) := (isClosed_neighK bad.hK Q B₀ ρ).measurableSet
  -- `nu0` is supported on `shearE3 Q B₀ '' K`!
  have hsupp_nu0 : nu0 bad Q B₀ (shearE3 Q B₀ '' K)ᶜ = 0 := by
    unfold nu0
    have hc : Continuous (shearE3 Q B₀) := continuous_shearE3_fixed Q B₀
    have hK_im : IsCompact (shearE3 Q B₀ '' K) := bad.hK.image hc
    rw [Measure.map_apply hc.measurable hK_im.isClosed.measurableSet.compl,
      Measure.bind_apply (hK_im.isClosed.measurableSet.compl.preimage hc.measurable)
        (measurable_sigma_packMat bad Q B₀).aemeasurable]
    have h0 : ∀ c : E 2, bad.σ (packMat Q c B₀) (shearE3 Q B₀ ⁻¹' (shearE3 Q B₀ '' K)ᶜ) = 0 := by
      intro c
      have hsub : shearE3 Q B₀ ⁻¹' (shearE3 Q B₀ '' K)ᶜ ⊆ Kᶜ := fun x hx hxK ↦
        hx (mem_image_of_mem _ hxK)
      exact measure_mono_null hsub (bad.hsupp_K _)
    simp_rw [h0]; simp
  -- Change of variables in `y`: for any `z ∈ shearE3 Q B₀ '' K`, `closedBall z ρ ⊆ neighK K Q B₀ ρ`.
  have hball_int : ∀ z : E 3, z ∈ shearE3 Q B₀ '' K →
      gaussBallProb (ρ / δ) ≤
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
          ∫ y in neighK K Q B₀ ρ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2)) := by
    intro z hz
    obtain ⟨x, hxK, rfl⟩ := hz
    have hsub : Metric.closedBall (shearE3 Q B₀ x) ρ ⊆ neighK K Q B₀ ρ :=
      fun y hy ↦ ⟨x, hxK, by simpa [Metric.mem_closedBall, dist_eq_norm] using hy⟩
    have hg_int : Integrable (fun y : E 3 ↦ Real.exp (-‖y - shearE3 Q B₀ x‖ ^ 2 / (2 * δ ^ 2))) volume := by
      have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 3)
        (b := ((1 / (2 * δ ^ 2) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
      have h0 : Integrable (fun y : E 3 ↦ Real.exp (-‖y‖ ^ 2 / (2 * δ ^ 2))) volume := by
        refine hg.congr (ae_of_all _ fun y ↦ ?_)
        have e : -((1 / (2 * δ ^ 2) : ℝ) : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2 +
            0 * ((inner ℝ (0 : E 3) y : ℝ) : ℂ) = ((-‖y‖ ^ 2 / (2 * δ ^ 2) : ℝ) : ℂ) := by push_cast; ring
        show ‖Complex.exp _‖ = _
        rw [e, Complex.norm_exp, Complex.ofReal_re]
      exact h0.comp_sub_right (shearE3 Q B₀ x)
    have hscale : δ ^ (-(3 : ℝ)) * ∫ y in Metric.closedBall (shearE3 Q B₀ x) ρ,
        Real.exp (-‖y - shearE3 Q B₀ x‖ ^ 2 / (2 * δ ^ 2)) =
        ∫ w in Metric.closedBall (0 : E 3) (ρ / δ), Real.exp (-‖w‖ ^ 2 / 2) := by
      -- Translate `y = z + u`, then scale `u = δ • w` (Jacobian `δ^3`)!
      have htr : ∫ y in Metric.closedBall (shearE3 Q B₀ x) ρ,
          Real.exp (-‖y - shearE3 Q B₀ x‖ ^ 2 / (2 * δ ^ 2)) =
          ∫ u in Metric.closedBall (0 : E 3) ρ, Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2)) := by
        rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
          ← integral_add_right_eq_self _ (shearE3 Q B₀ x)]
        congr 1; ext u
        by_cases hu : u ∈ Metric.closedBall (0 : E 3) ρ
        · have hu' : u + shearE3 Q B₀ x ∈ Metric.closedBall (shearE3 Q B₀ x) ρ := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hu
          rw [indicator_of_mem hu, indicator_of_mem hu', add_sub_cancel_right]
        · have hu' : u + shearE3 Q B₀ x ∉ Metric.closedBall (shearE3 Q B₀ x) ρ := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hu
          rw [indicator_of_notMem hu, indicator_of_notMem hu']
      rw [htr, ← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
      have hsmul := Measure.integral_comp_smul (volume : Measure (E 3)) (fun u : E 3 ↦
        (Metric.closedBall (0 : E 3) ρ).indicator (fun u ↦ Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2))) u) δ
      rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity : 0 < (δ ^ 3)⁻¹)] at hsmul
      have hpre : (fun w : E 3 ↦ (Metric.closedBall (0 : E 3) ρ).indicator
          (fun u ↦ Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2))) (δ • w)) =
          (Metric.closedBall (0 : E 3) (ρ / δ)).indicator (fun w ↦ Real.exp (-‖w‖ ^ 2 / 2)) := by
        ext w
        by_cases hw : w ∈ Metric.closedBall (0 : E 3) (ρ / δ)
        · have hdw : δ • w ∈ Metric.closedBall (0 : E 3) ρ := by
            rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
            rw [norm_smul, Real.norm_of_nonneg hδ.le]
            exact (le_div_iff₀' hδ).mp hw
          rw [indicator_of_mem hw, indicator_of_mem hdw, norm_smul, Real.norm_of_nonneg hδ.le]
          congr 1; field_simp [hδ.ne']
        · have hdw : δ • w ∉ Metric.closedBall (0 : E 3) ρ := by
            intro hin; apply hw
            rw [Metric.mem_closedBall, dist_zero_right] at hin ⊢
            rw [norm_smul, Real.norm_of_nonneg hδ.le] at hin
            exact (le_div_iff₀' hδ).mpr hin
          rw [indicator_of_notMem hw, indicator_of_notMem hdw]
      rw [hpre] at hsmul
      rw [smul_eq_mul, ← Real.rpow_natCast δ 3] at hsmul
      have hinv : δ ^ (-(3 : ℝ)) * δ ^ (3 : ℝ) = 1 := by
        rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
      have hmul : ∫ u : E 3, (Metric.closedBall (0 : E 3) ρ).indicator
          (fun u ↦ Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2))) u =
          δ ^ (3 : ℝ) * ∫ w : E 3, (Metric.closedBall (0 : E 3) (ρ / δ)).indicator
            (fun w ↦ Real.exp (-‖w‖ ^ 2 / 2)) w := by
        have := congrArg (fun t ↦ δ ^ (3 : ℝ) * t) hsmul
        rw [Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
        exact this.symm
      rw [hmul, ← mul_assoc, hinv, one_mul]
    unfold gaussBallProb
    rw [← hscale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hg_int.integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        (Eventually.of_forall hsub))
      (by positivity)
  -- Swap `y ∈ neighK` and `z ∂nu0` using Fubini!
  have hF_int : Integrable (fun q : E 3 × E 3 ↦ Real.exp (-‖q.1 - q.2‖ ^ 2 / (2 * δ ^ 2)))
      ((volume.restrict (neighK K Q B₀ ρ)).prod (nu0 bad Q B₀)) := by
    have hU_fin : (volume : Measure (E 3)) (neighK K Q B₀ ρ) ≠ ⊤ := by
      have hc : Continuous (shearE3 Q B₀) := continuous_shearE3_fixed Q B₀
      obtain ⟨M, hM⟩ := (bad.hK.image hc).isBounded.subset_closedBall (0 : E 3)
      have hsub : neighK K Q B₀ ρ ⊆ Metric.closedBall (0 : E 3) (M + ρ) := by
        rintro y ⟨x, hxK, hdist⟩
        have hMx : ‖shearE3 Q B₀ x‖ ≤ M := by
          have := hM (mem_image_of_mem _ hxK)
          simpa [Metric.mem_closedBall, dist_zero_right] using this
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖y‖ = ‖(y - shearE3 Q B₀ x) + shearE3 Q B₀ x‖ := by abel_nf
          _ ≤ ‖y - shearE3 Q B₀ x‖ + ‖shearE3 Q B₀ x‖ := norm_add_le _ _
          _ ≤ ρ + M := add_le_add hdist hMx
          _ = M + ρ := add_comm _ _
      exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hsub)
    haveI : IsFiniteMeasure (volume.restrict (neighK K Q B₀ ρ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin.lt_top⟩
    exact (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  unfold gaussConv
  rw [integral_const_mul, integral_integral_swap hF_int, ← integral_const_mul]
  have hae_K : ∀ᵐ z ∂(nu0 bad Q B₀), z ∈ shearE3 Q B₀ '' K := by
    rw [ae_iff]; exact hsupp_nu0
  have hF_right : Integrable (fun z : E 3 ↦
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
        ∫ y in neighK K Q B₀ ρ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2))) (nu0 bad Q B₀) := by
    simpa using hF_int.integral_prod_right.const_mul ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)))
  have h0_eq : (nu0 bad Q B₀ univ).toReal * gaussBallProb (ρ / δ) =
      ∫ _z : E 3, gaussBallProb (ρ / δ) ∂(nu0 bad Q B₀) := by
    rw [integral_const, smul_eq_mul, Measure.real]
  rw [h0_eq]
  exact integral_mono_ae (integrable_const _) hF_right (hae_K.mono fun z hz ↦ hball_int z hz)

/-- Upper bound for `∫_{y ∈ U_ρ} (G_δ * ν_a)(y) dy` in terms of `ν_a(U_{2ρ})` and `1 - gaussBallProb (ρ / δ)`. -/
private lemma setIntegral_gaussConv_nuA_le {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    {a : ℝ} (ha : 0 < a) (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B₀ : Mat 2 2)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∫ y in neighK K Q B₀ ρ, gaussConv δ (nuA bad a Q B₀) y ≤
      (nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ))).toReal +
        (nuA bad a Q B₀ univ).toReal * (1 - gaussBallProb (ρ / δ)) := by
  haveI := isFiniteMeasure_nuA bad ha Q B₀
  have hU2_meas : MeasurableSet (neighK K Q B₀ (2 * ρ)) :=
    (isClosed_neighK bad.hK Q B₀ (2 * ρ)).measurableSet
  -- For any `z`, `(2π)^{-3/2} δ^{-3} ∫_{E 3} exp(-‖y-z‖²/(2δ²)) dy = 1`,
  -- and if `z ∉ U_{2ρ}` then `U_ρ ⊆ (closedBall z ρ)ᶜ`.
  have hgauss_one : ∀ z : E 3,
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
        ∫ y : E 3, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2)) = 1 := by
    intro z
    rw [integral_sub_right_eq_self (fun y : E 3 ↦ Real.exp (-‖y‖ ^ 2 / (2 * δ ^ 2))) z]
    have hsmul := Measure.integral_comp_smul (volume : Measure (E 3)) (fun u : E 3 ↦ Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2))) δ
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity : 0 < (δ ^ 3)⁻¹)] at hsmul
    have hrew : (fun w : E 3 ↦ Real.exp (-‖δ • w‖ ^ 2 / (2 * δ ^ 2))) =
        fun w ↦ Real.exp (-‖w‖ ^ 2 / 2) := by
      ext w; rw [norm_smul, Real.norm_of_nonneg hδ.le]; congr 1; field_simp [hδ.ne']
    rw [hrew] at hsmul
    have hmul : ∫ u : E 3, Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2)) =
        δ ^ (3 : ℝ) * ∫ w : E 3, Real.exp (-‖w‖ ^ 2 / 2) := by
      rw [smul_eq_mul, ← Real.rpow_natCast δ 3] at hsmul
      have := congrArg (fun t ↦ δ ^ (3 : ℝ) * t) hsmul
      rw [Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
      exact this.symm
    rw [hmul, ← mul_assoc, mul_assoc ((2 * Real.pi) ^ (-(3 : ℝ) / 2)),
      ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, mul_one]
    exact gauss_integral_E3_eq_one
  have hg_int : ∀ z : E 3, Integrable (fun y : E 3 ↦ Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2))) volume := by
    intro z
    have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 3)
      (b := ((1 / (2 * δ ^ 2) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
    have h0 : Integrable (fun y : E 3 ↦ Real.exp (-‖y‖ ^ 2 / (2 * δ ^ 2))) volume := by
      refine hg.congr (ae_of_all _ fun y ↦ ?_)
      have e : -((1 / (2 * δ ^ 2) : ℝ) : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2 +
          0 * ((inner ℝ (0 : E 3) y : ℝ) : ℂ) = ((-‖y‖ ^ 2 / (2 * δ ^ 2) : ℝ) : ℂ) := by push_cast; ring
      show ‖Complex.exp _‖ = _
      rw [e, Complex.norm_exp, Complex.ofReal_re]
    exact h0.comp_sub_right z
  have hball_eq : ∀ z : E 3,
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
        ∫ y in Metric.closedBall z ρ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2)) =
      gaussBallProb (ρ / δ) := by
    intro z
    have htr : ∫ y in Metric.closedBall z ρ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2)) =
        ∫ u in Metric.closedBall (0 : E 3) ρ, Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2)) := by
      rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
        ← integral_add_right_eq_self _ z]
      congr 1; ext u
      by_cases hu : u ∈ Metric.closedBall (0 : E 3) ρ
      · have hu' : u + z ∈ Metric.closedBall z ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        rw [indicator_of_mem hu, indicator_of_mem hu', add_sub_cancel_right]
      · have hu' : u + z ∉ Metric.closedBall z ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        rw [indicator_of_notMem hu, indicator_of_notMem hu']
    rw [htr, ← integral_indicator measurableSet_closedBall]
    have hsmul := Measure.integral_comp_smul (volume : Measure (E 3)) (fun u : E 3 ↦
      (Metric.closedBall (0 : E 3) ρ).indicator (fun u ↦ Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2))) u) δ
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity : 0 < (δ ^ 3)⁻¹)] at hsmul
    have hpre : (fun w : E 3 ↦ (Metric.closedBall (0 : E 3) ρ).indicator
        (fun u ↦ Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2))) (δ • w)) =
        (Metric.closedBall (0 : E 3) (ρ / δ)).indicator (fun w ↦ Real.exp (-‖w‖ ^ 2 / 2)) := by
      ext w
      by_cases hw : w ∈ Metric.closedBall (0 : E 3) (ρ / δ)
      · have hdw : δ • w ∈ Metric.closedBall (0 : E 3) ρ := by
          rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
          rw [norm_smul, Real.norm_of_nonneg hδ.le]
          exact (le_div_iff₀' hδ).mp hw
        rw [indicator_of_mem hw, indicator_of_mem hdw, norm_smul, Real.norm_of_nonneg hδ.le]
        congr 1; field_simp [hδ.ne']
      · have hdw : δ • w ∉ Metric.closedBall (0 : E 3) ρ := by
          intro hin; apply hw
          rw [Metric.mem_closedBall, dist_zero_right] at hin ⊢
          rw [norm_smul, Real.norm_of_nonneg hδ.le] at hin
          exact (le_div_iff₀' hδ).mpr hin
        rw [indicator_of_notMem hw, indicator_of_notMem hdw]
    rw [hpre, integral_indicator measurableSet_closedBall] at hsmul
    have hmul : ∫ u : E 3, (Metric.closedBall (0 : E 3) ρ).indicator
        (fun u ↦ Real.exp (-‖u‖ ^ 2 / (2 * δ ^ 2))) u =
        δ ^ (3 : ℝ) * ∫ w in Metric.closedBall (0 : E 3) (ρ / δ), Real.exp (-‖w‖ ^ 2 / 2) := by
      rw [smul_eq_mul, ← Real.rpow_natCast δ 3] at hsmul
      have := congrArg (fun t ↦ δ ^ (3 : ℝ) * t) hsmul
      rw [Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
      exact this.symm
    rw [hmul, ← mul_assoc, mul_assoc ((2 * Real.pi) ^ (-(3 : ℝ) / 2)),
      ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, mul_one]
    rfl
  have hpw_z : ∀ z : E 3,
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
        ∫ y in neighK K Q B₀ ρ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2)) ≤
      (neighK K Q B₀ (2 * ρ)).indicator (fun _ ↦ (1 : ℝ)) z + (1 - gaussBallProb (ρ / δ)) := by
    intro z
    have hball_le1 : gaussBallProb (ρ / δ) ≤ 1 := by
      rw [← hball_eq z, ← hgauss_one z]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (hg_int z) (ae_of_all _ fun _ ↦ Real.exp_nonneg _)) (by positivity)
    by_cases hz : z ∈ neighK K Q B₀ (2 * ρ)
    · rw [indicator_of_mem hz]
      have hle1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
          ∫ y in neighK K Q B₀ ρ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2)) ≤ 1 := by
        rw [← hgauss_one z]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (hg_int z) (ae_of_all _ fun _ ↦ Real.exp_nonneg _)) (by positivity)
      linarith
    · rw [indicator_of_notMem hz, zero_add]
      have hsub : neighK K Q B₀ ρ ⊆ (Metric.closedBall z ρ)ᶜ := by
        rintro y ⟨x, hxK, hyx⟩ hyz
        apply hz
        refine ⟨x, hxK, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hyz
        have htri : z - shearE3 Q B₀ x = -(y - z) + (y - shearE3 Q B₀ x) := by abel
        rw [htri]
        calc ‖-(y - z) + (y - shearE3 Q B₀ x)‖
            ≤ ‖-(y - z)‖ + ‖y - shearE3 Q B₀ x‖ := norm_add_le _ _
          _ = ‖y - z‖ + ‖y - shearE3 Q B₀ x‖ := by rw [norm_neg]
          _ ≤ ρ + ρ := add_le_add hyz hyx
          _ = 2 * ρ := by ring
      have hcompl : ∫ y in (Metric.closedBall z ρ)ᶜ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2)) =
          (∫ y : E 3, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2))) -
          (∫ y in Metric.closedBall z ρ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2))) := by
        have hadd := integral_add_compl (measurableSet_closedBall (x := z) (ε := ρ)) (hg_int z)
        linarith
      calc (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
            ∫ y in neighK K Q B₀ ρ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2))
          ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
              ∫ y in (Metric.closedBall z ρ)ᶜ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set (hg_int z).integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
                (Eventually.of_forall hsub))
              (by positivity)
        _ = 1 - gaussBallProb (ρ / δ) := by
            rw [hcompl, mul_sub, hgauss_one z, hball_eq z]
  -- Swap `y ∈ neighK` and `z ∂nuA` using Fubini!
  have hF_int : Integrable (fun q : E 3 × E 3 ↦ Real.exp (-‖q.1 - q.2‖ ^ 2 / (2 * δ ^ 2)))
      ((volume.restrict (neighK K Q B₀ ρ)).prod (nuA bad a Q B₀)) := by
    have hU_fin : (volume : Measure (E 3)) (neighK K Q B₀ ρ) ≠ ⊤ := by
      have hc : Continuous (shearE3 Q B₀) := continuous_shearE3_fixed Q B₀
      obtain ⟨M, hM⟩ := (bad.hK.image hc).isBounded.subset_closedBall (0 : E 3)
      have hsub : neighK K Q B₀ ρ ⊆ Metric.closedBall (0 : E 3) (M + ρ) := by
        rintro y ⟨x, hxK, hdist⟩
        have hMx : ‖shearE3 Q B₀ x‖ ≤ M := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM (mem_image_of_mem _ hxK)
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖y‖ = ‖(y - shearE3 Q B₀ x) + shearE3 Q B₀ x‖ := by abel_nf
          _ ≤ ‖y - shearE3 Q B₀ x‖ + ‖shearE3 Q B₀ x‖ := norm_add_le _ _
          _ ≤ ρ + M := add_le_add hdist hMx
          _ = M + ρ := add_comm _ _
      exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hsub)
    haveI : IsFiniteMeasure (volume.restrict (neighK K Q B₀ ρ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin.lt_top⟩
    exact (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  unfold gaussConv
  rw [integral_const_mul, integral_integral_swap hF_int, ← integral_const_mul]
  have hint_rhs : Integrable (fun z : E 3 ↦
      (neighK K Q B₀ (2 * ρ)).indicator (fun _ ↦ (1 : ℝ)) z + (1 - gaussBallProb (ρ / δ)))
      (nuA bad a Q B₀) :=
    ((integrable_const (1 : ℝ)).indicator hU2_meas).add (integrable_const _)
  have hF_right : Integrable (fun z : E 3 ↦
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) *
        ∫ y in neighK K Q B₀ ρ, Real.exp (-‖y - z‖ ^ 2 / (2 * δ ^ 2))) (nuA bad a Q B₀) := by
    simpa using hF_int.integral_prod_right.const_mul ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)))
  refine (integral_mono hF_right hint_rhs hpw_z).trans (le_of_eq ?_)
  rw [integral_add ((integrable_const (1 : ℝ)).indicator hU2_meas) (integrable_const _),
    integral_indicator hU2_meas, setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul,
    mul_one, Measure.real, Measure.real]

/-- Helper: joint measurability of `(Q, B₀) ↦ ∫⁻ τ, ∫⁻ ζ, ofReal (‖deltaHat bad a Q B₀ τ ζ‖^2)`. -/
private lemma measurable_L2_deltaHat {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K) (a : ℝ) :
    Measurable fun p : Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2 ↦
      ∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ENNReal.ofReal (‖deltaHat bad a p.1 p.2 τ ζ‖ ^ 2) ∂volume ∂volume := by
  have hmeas_d : Measurable fun q : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2 ↦
      deltaHat bad a q.1.1.1 q.1.1.2 q.1.2 q.2 := by
    have hm_int : StronglyMeasurable (Function.uncurry fun
        (q : ((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2) (c : E 2) ↦
        multD a (q.1.2 + inner ℝ c q.2) *
          gFourier bad.σ (packMat q.1.1.1 c q.1.1.2)
            ((q.1.2 + inner ℝ c q.2) • wVec q.1.1.1) q.2) := by
      have h1 : Measurable fun q : ((((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2) × E 2) ↦
          multD a (q.1.1.2 + inner ℝ q.2 q.1.2) :=
        ((continuous_multD a).comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).add
          (Continuous.inner continuous_snd (continuous_snd.comp continuous_fst)))).measurable
      have h2 : Measurable fun q : ((((Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × ℝ) × E 2) × E 2) ↦
          ((packMat q.1.1.1.1 q.2 q.1.1.1.2,
            (q.1.1.2 + inner ℝ q.2 q.1.2) • wVec q.1.1.1.1), q.1.2) :=
        ((continuous_packMat.comp (((continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
          continuous_snd).prodMk
          (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))))).prodMk
          (((continuous_snd.comp (continuous_fst.comp continuous_fst)).add
            (Continuous.inner continuous_snd (continuous_snd.comp continuous_fst))).smul
            (continuous_wVec.comp (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))))).prodMk
          (continuous_snd.comp continuous_fst) |>.measurable
      exact (h1.mul ((measurable_gFourier bad).comp h2)).stronglyMeasurable
    exact hm_int.integral_prod_right.measurable
  exact (ENNReal.measurable_ofReal.comp (hmeas_d.norm.pow_const 2)).lintegral_prod_right'.lintegral_prod_right'

/-- Abstract additive splitting for `∫⁻ Q, ∫⁻ B₀ in boxB, (f Q B₀ + g Q B₀)` (keeps `isDefEq` opaque). -/
private lemma lintegral_boxB_add_right (boxB : Set (Mat 2 2))
    (f g : Matrix.orthogonalGroup (Fin 3) ℝ → Mat 2 2 → ℝ≥0∞)
    (hg : Measurable fun p : Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2 ↦ g p.1 p.2) :
    ∫⁻ Q, ∫⁻ B₀ in boxB, (f Q B₀ + g Q B₀) ∂volume ∂haarO 3 =
    (∫⁻ Q, ∫⁻ B₀ in boxB, f Q B₀ ∂volume ∂haarO 3) +
    (∫⁻ Q, ∫⁻ B₀ in boxB, g Q B₀ ∂volume ∂haarO 3) := by
  have h1 : ∀ Q, ∫⁻ B₀ in boxB, (f Q B₀ + g Q B₀) ∂volume =
      (∫⁻ B₀ in boxB, f Q B₀ ∂volume) + (∫⁻ B₀ in boxB, g Q B₀ ∂volume) :=
    fun Q ↦ lintegral_add_right _ (hg.comp (measurable_const.prodMk measurable_id))
  simp_rw [h1]
  exact lintegral_add_right _ hg.lintegral_prod_right'

/-- Abstract Tonelli swap on `Icc (-a) a × E 2` (keeps `isDefEq` opaque). -/
private lemma lintegral_Icc_E2_swap (a : ℝ) (f : ℝ → E 2 → ℝ≥0∞)
    (hf : Measurable fun p : ℝ × E 2 ↦ f p.1 p.2) :
    ∫⁻ u in Icc (-a) a, ∫⁻ c : E 2, f u c ∂volume ∂volume =
    ∫⁻ c : E 2, ∫⁻ u in Icc (-a) a, f u c ∂volume ∂volume :=
  lintegral_lintegral_swap hf.aemeasurable

set_option maxHeartbeats 800000 in
/-- Standalone `ρ → 0+` vanishing lemma for `nuA` near `shearE3 Q B₀ '' K` (using singleton property). -/
private lemma tendsto_nuA_neighK_zero {s : ℝ} {K : Set (Z 3 2)} (bad : RectBadFamily s K)
    {a : ℝ} (ha : 0 < a) (hMtot_fin : (∫⁻ A : Mat 3 2, bad.σ A univ ∂volume) < ⊤) :
    Tendsto (fun n : ℕ ↦
      (∫⁻ Q, ∫⁻ B₀ in box 2 2 (2 * bad.b),
        nuA bad a Q B₀ (neighK K Q B₀ (2 * (1 / ((n : ℝ) + 1)))) ∂volume ∂haarO 3).toReal) atTop (𝓝 0) := by
  letI : IsSFiniteKernel bad.σ := bad.hSFin
  haveI : IsProbabilityMeasure (haarO 3) := isProbabilityMeasure_haarO4 3
  haveI : IsFiniteMeasure (@jointLaw 3 2 bad.σ bad.hSFin) := ⟨by
    unfold jointLaw; rw [Measure.compProd_apply MeasurableSet.univ]; exact hMtot_fin⟩
  let boxB : Set (Mat 2 2) := box 2 2 (2 * bad.b)
  have hboxB_compact : IsCompact boxB := by
    have hEq : (boxB : Set (Fin 2 → Fin 2 → ℝ)) = Set.pi Set.univ fun _ : Fin 2 ↦
        Set.pi Set.univ fun _ : Fin 2 ↦ Icc (-(2 * bad.b)) (2 * bad.b) := by
      ext B₀
      change (∀ i j : Fin 2, |B₀ i j| ≤ 2 * bad.b) ↔
        ∀ i ∈ (Set.univ : Set (Fin 2)), ∀ j ∈ (Set.univ : Set (Fin 2)), B₀ i j ∈ Icc (-(2 * bad.b)) (2 * bad.b)
      simp [abs_le]
    exact hEq ▸ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hboxB_meas : MeasurableSet boxB := hboxB_compact.isClosed.measurableSet
  have hUnfold : ∀ n : ℕ,
      ∫⁻ Q, ∫⁻ B₀ in boxB,
        nuA bad a Q B₀ (neighK K Q B₀ (2 * (1 / ((n : ℝ) + 1)))) ∂volume ∂haarO 3 =
      ENNReal.ofReal (1 / (2 * a)) *
        ∫⁻ Q, ∫⁻ p : Mat 3 2 × Z 3 2,
          (volume.restrict (Icc (-a) a)) {u : ℝ |
            let c := WithLp.toLp 2 (fun i : Fin 2 ↦ (p.1 * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0)
            let B₀ := Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦ (p.1 * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j.succ)
            shearE3 Q B₀ p.2 + u • toE3 1 c ∈ neighK K Q B₀ (2 * (1 / ((n : ℝ) + 1)))}
          ∂(@jointLaw 3 2 bad.σ bad.hSFin) ∂haarO 3 := by
    intro n
    set ρn : ℝ := 2 * (1 / ((n : ℝ) + 1))
    have hUn : ∀ Q B₀, MeasurableSet (neighK K Q B₀ ρn) :=
      fun Q B₀ ↦ (isClosed_neighK bad.hK Q B₀ ρn).measurableSet
    have h1 : ∀ Q B₀,
        nuA bad a Q B₀ (neighK K Q B₀ ρn) = ENNReal.ofReal (1 / (2 * a)) *
          ∫⁻ c : E 2, ∫⁻ x : Z 3 2,
            (volume.restrict (Icc (-a) a)) {u : ℝ | shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ ρn}
            ∂(bad.σ (packMat Q c B₀)) ∂volume := by
      intro Q B₀
      rw [nuA_apply_eq bad ha Q B₀ (hUn Q B₀)]
      congr 1
      let S3 : Set ((ℝ × E 2) × Z 3 2) :=
        {q | shearE3 Q B₀ q.2 + q.1.1 • toE3 1 q.1.2 ∈ neighK K Q B₀ ρn}
      have hS3_meas : MeasurableSet S3 := by
        have hc : Continuous fun q : (ℝ × E 2) × Z 3 2 ↦
            shearE3 Q B₀ q.2 + q.1.1 • toE3 1 q.1.2 :=
          ((continuous_shearE3_fixed Q B₀).comp continuous_snd).add
            ((continuous_fst.comp continuous_fst).smul
              (continuous_toE3.comp ((continuous_const (y := (1 : ℝ))).prodMk (continuous_snd.comp continuous_fst))))
        exact (hUn Q B₀).preimage hc.measurable
      let κ : Kernel (ℝ × E 2) (Z 3 2) :=
        Kernel.comap bad.σ (fun p : ℝ × E 2 ↦ packMat Q p.2 B₀)
          (continuous_packMat.comp (((continuous_const (y := Q)).prodMk continuous_snd).prodMk (continuous_const (y := B₀)))).measurable
      have hm_uc : Measurable fun p : ℝ × E 2 ↦
          ∫⁻ x : Z 3 2, S3.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, x) ∂(κ p) := by
        have hprod : Measurable (Function.uncurry fun (p : ℝ × E 2) (x : Z 3 2) ↦
            S3.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, x)) := measurable_const.indicator hS3_meas
        exact Measurable.lintegral_kernel_prod_right (κ := κ) hprod
      have hrew_p : ∀ u c,
          bad.σ (packMat Q c B₀) ((fun x ↦ shearE3 Q B₀ x + u • toE3 1 c) ⁻¹' neighK K Q B₀ ρn) =
          ∫⁻ x : Z 3 2, S3.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u, c), x) ∂(κ (u, c)) := by
        intro u c
        rw [show κ (u, c) = bad.σ (packMat Q c B₀) from Kernel.comap_apply bad.σ _ (u, c)]
        have hpre : MeasurableSet ((fun x ↦ shearE3 Q B₀ x + u • toE3 1 c) ⁻¹' neighK K Q B₀ ρn) :=
          (hUn Q B₀).preimage ((continuous_shearE3_fixed Q B₀).add continuous_const).measurable
        rw [← setLIntegral_one, ← lintegral_indicator hpre]
        refine lintegral_congr fun x ↦ ?_; by_cases hx : shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ ρn
        · rw [indicator_of_mem (show x ∈ (fun x ↦ shearE3 Q B₀ x + u • toE3 1 c) ⁻¹' neighK K Q B₀ ρn from hx),
            indicator_of_mem (show ((u, c), x) ∈ S3 from hx)]
        · rw [indicator_of_notMem (show x ∉ (fun x ↦ shearE3 Q B₀ x + u • toE3 1 c) ⁻¹' neighK K Q B₀ ρn from hx),
            indicator_of_notMem (show ((u, c), x) ∉ S3 from hx)]
      simp_rw [hrew_p]
      rw [lintegral_Icc_E2_swap a (fun u c ↦ ∫⁻ x : Z 3 2, S3.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u, c), x) ∂(κ (u, c))) hm_uc]
      refine lintegral_congr fun c ↦ ?_
      let S2 : Set (ℝ × Z 3 2) := {q | shearE3 Q B₀ q.2 + q.1 • toE3 1 c ∈ neighK K Q B₀ ρn}
      have hS2_meas : MeasurableSet S2 :=
        (hUn Q B₀).preimage (((continuous_shearE3_fixed Q B₀).comp continuous_snd).add
          (continuous_fst.smul continuous_const)).measurable
      have hstep_u : ∀ u : ℝ,
          ∫⁻ x : Z 3 2, S3.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u, c), x) ∂(κ (u, c)) =
          ∫⁻ x : Z 3 2, S2.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, x) ∂(bad.σ (packMat Q c B₀)) := fun u ↦ by
        rw [show κ (u, c) = bad.σ (packMat Q c B₀) from Kernel.comap_apply bad.σ _ (u, c)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ ρn
        · rw [indicator_of_mem (show ((u, c), x) ∈ S3 from hx), indicator_of_mem (show (u, x) ∈ S2 from hx)]
        · rw [indicator_of_notMem (show ((u, c), x) ∉ S3 from hx), indicator_of_notMem (show (u, x) ∉ S2 from hx)]
      simp_rw [hstep_u]
      haveI : IsFiniteMeasure (bad.σ (packMat Q c B₀)) :=
        ⟨lt_of_le_of_lt (bad.hmass _) ENNReal.ofReal_lt_top⟩
      rw [lintegral_lintegral_swap (μ := volume.restrict (Icc (-a) a)) (ν := bad.σ (packMat Q c B₀))
        (f := fun u x ↦ S2.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, x))
        (measurable_const.indicator hS2_meas).aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      have hpre : MeasurableSet {u : ℝ | shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ ρn} :=
        (hUn Q B₀).preimage (continuous_const.add (continuous_id.smul continuous_const)).measurable
      rw [← setLIntegral_one, ← lintegral_indicator hpre]
      refine lintegral_congr fun u ↦ ?_; by_cases hu : shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ ρn
      · rw [indicator_of_mem (show u ∈ {u : ℝ | shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ ρn} from hu),
          indicator_of_mem (show (u, x) ∈ S2 from hu)]
      · rw [indicator_of_notMem (show u ∉ {u : ℝ | shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ ρn} from hu),
          indicator_of_notMem (show (u, x) ∉ S2 from hu)]
    simp_rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun Q ↦ ?_
    let unpackC : Mat 3 2 → E 2 := fun A ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ (A * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0)
    let unpackB : Mat 3 2 → Mat 2 2 := fun A ↦
      Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦ (A * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j.succ)
    have hunpack : ∀ c B₀, unpackC (packMat Q c B₀) = c ∧ unpackB (packMat Q c B₀) = B₀ := by
      intro c B₀
      have hmul : packMat Q c B₀ * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = joinCol c B₀ := by
        rw [packMat, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2, Matrix.mul_one]
      constructor
      · ext i; simp [unpackC, hmul, joinCol]
      · ext i j; simp [unpackB, hmul, joinCol]
    let fA : Mat 3 2 → ℝ≥0∞ := fun A ↦
      ∫⁻ x : Z 3 2, (volume.restrict (Icc (-a) a)) {u : ℝ |
        shearE3 Q (unpackB A) x + u • toE3 1 (unpackC A) ∈ neighK K Q (unpackB A) ρn} ∂(bad.σ A)
    have hS_joint : MeasurableSet {q : (Mat 3 2 × Z 3 2) × ℝ |
        shearE3 Q (unpackB q.1.1) q.1.2 + q.2 • toE3 1 (unpackC q.1.1) ∈ neighK K Q (unpackB q.1.1) ρn} := by
      have hclosed : IsClosed {q : (Mat 3 2 × Z 3 2) × ℝ |
          shearE3 Q (unpackB q.1.1) q.1.2 + q.2 • toE3 1 (unpackC q.1.1) ∈ neighK K Q (unpackB q.1.1) ρn} := by
        rw [← isSeqClosed_iff_isClosed]
        intro seq lim hseq hlim
        choose x hxK hdist using hseq
        obtain ⟨x₀, hx₀K, φ, hφ_mono, hφ_lim⟩ := bad.hK.tendsto_subseq hxK
        refine ⟨x₀, hx₀K, ?_⟩
        have hc_uC : Continuous unpackC := by
          have hpi : Continuous fun A : Mat 3 2 ↦ fun i : Fin 2 ↦ (A * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0 := by
            rw [continuous_pi_iff]; intro i
            change Continuous fun A : Mat 3 2 ↦ ∑ k : Fin 3, A i k * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ k 0
            fun_prop
          exact (PiLp.continuous_toLp 2 _).comp hpi
        have hc_uB : Continuous unpackB := by
          change Continuous fun A : Mat 3 2 ↦ fun (i : Fin 2) (j : Fin 2) ↦
            ∑ k : Fin 3, A i k * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ k j.succ
          rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
          fun_prop
        let lhs : (Mat 3 2 × Z 3 2) × ℝ → E 3 := fun q ↦
          shearE3 Q (unpackB q.1.1) q.1.2 + q.2 • toE3 1 (unpackC q.1.1)
        let rhs : ((Mat 3 2 × Z 3 2) × ℝ) × Z 3 2 → E 3 := fun p ↦
          shearE3 Q (unpackB p.1.1.1) p.2
        have hc_lhs : Continuous lhs :=
          (continuous_shearE3.comp (((continuous_const (y := Q)).prodMk (hc_uB.comp (continuous_fst.comp continuous_fst))).prodMk
            (continuous_snd.comp continuous_fst))).add
            (continuous_snd.smul (continuous_toE3.comp ((continuous_const (y := (1 : ℝ))).prodMk (hc_uC.comp (continuous_fst.comp continuous_fst)))))
        have hc_rhs : Continuous rhs :=
          continuous_shearE3.comp (((continuous_const (y := Q)).prodMk
            (hc_uB.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))).prodMk continuous_snd)
        have ht : Tendsto (fun k ↦ ‖lhs (seq (φ k)) - rhs (seq (φ k), x (φ k))‖) atTop
            (𝓝 ‖lhs lim - rhs (lim, x₀)‖) :=
          ((hc_lhs.tendsto lim).comp (hlim.comp hφ_mono.tendsto_atTop)).sub
            ((hc_rhs.tendsto (lim, x₀)).comp ((hlim.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim)) |>.norm
        exact le_of_tendsto ht (Filter.Eventually.of_forall fun k ↦ hdist (φ k))
      exact hclosed.measurableSet
    have hm_inner : Measurable fun p : Mat 3 2 × Z 3 2 ↦
        (volume.restrict (Icc (-a) a)) {u : ℝ |
          shearE3 Q (unpackB p.1) p.2 + u • toE3 1 (unpackC p.1) ∈ neighK K Q (unpackB p.1) ρn} :=
      measurable_measure_prodMk_left (ν := volume.restrict (Icc (-a) a)) hS_joint
    have hm_fA : Measurable fA := Measurable.lintegral_kernel_prod_right (κ := bad.σ) hm_inner
    have hzero_out : ∀ B₀ ∉ boxB, ∫⁻ c : E 2, fA (packMat Q c B₀) ∂volume = 0 := by
      intro B₀ hB₀
      have h0 : ∀ c : E 2, fA (packMat Q c B₀) = 0 := fun c ↦ by
        have hnot : packMat Q c B₀ ∉ box 3 2 bad.b := fun hin ↦ hB₀ (packMat_mem_box_bounds bad.hb hin).2
        dsimp [fA]; rw [bad.hzero _ hnot]; simp
      simp_rw [h0]; simp
    have hB_eq : ∫⁻ B₀ in boxB, ∫⁻ c : E 2,
        ∫⁻ x : Z 3 2, (volume.restrict (Icc (-a) a)) {u : ℝ | shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ ρn}
          ∂(bad.σ (packMat Q c B₀)) ∂volume ∂volume =
        ∫⁻ B₀ : Mat 2 2, ∫⁻ c : E 2, fA (packMat Q c B₀) ∂volume ∂volume := by
      have hrew : ∀ B₀ c,
          (∫⁻ x : Z 3 2, (volume.restrict (Icc (-a) a)) {u : ℝ | shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ ρn}
            ∂(bad.σ (packMat Q c B₀))) = fA (packMat Q c B₀) := by
        intro B₀ c; dsimp [fA]; rw [(hunpack c B₀).1, (hunpack c B₀).2]
      simp_rw [hrew]
      rw [← lintegral_indicator hboxB_meas]
      congr 1; ext B₀
      by_cases hB : B₀ ∈ boxB
      · rw [indicator_of_mem hB]
      · rw [indicator_of_notMem hB, hzero_out B₀ hB]
    have hm_fA_cB : Measurable fun p : E 2 × Mat 2 2 ↦ fA (packMat Q p.1 p.2) :=
      hm_fA.comp (continuous_packMat.comp (((continuous_const (y := Q)).prodMk continuous_fst).prodMk continuous_snd)).measurable
    rw [hB_eq, lintegral_lintegral_swap (f := fun B₀ c ↦ fA (packMat Q c B₀))
      (hm_fA_cB.comp measurable_swap).aemeasurable,
      ← lintegral_prod _ hm_fA_cB.aemeasurable,
      (measurePreserving_packMat Q).lintegral_comp hm_fA]
    unfold jointLaw
    exact (Measure.lintegral_compProd hm_inner).symm
  let g_n : ℕ → Matrix.orthogonalGroup (Fin 3) ℝ × (Mat 3 2 × Z 3 2) → ℝ≥0∞ := fun n q ↦
    let Q := q.1
    let A := q.2.1
    let x := q.2.2
    let c := WithLp.toLp 2 (fun i : Fin 2 ↦ (A * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0)
    let B₀ := Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦ (A * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j.succ)
    (volume.restrict (Icc (-a) a)) {u : ℝ | shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ (2 * (1 / ((n : ℝ) + 1)))}
  have hdom_bd : ∀ n q, g_n n q ≤ ENNReal.ofReal (2 * a) := fun n q ↦ by
    dsimp [g_n]
    calc (volume.restrict (Icc (-a) a)) _ ≤ (volume.restrict (Icc (-a) a)) univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (2 * a) := by
          rw [Measure.restrict_apply_univ, Real.volume_Icc]; congr 1; ring
  have hdom_fin : ∫⁻ _q : Matrix.orthogonalGroup (Fin 3) ℝ × (Mat 3 2 × Z 3 2),
      ENNReal.ofReal (2 * a) ∂((haarO 3).prod (@jointLaw 3 2 bad.σ bad.hSFin)) ≠ ⊤ := by
    rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
    have hj_univ : @jointLaw 3 2 bad.σ bad.hSFin univ = ∫⁻ A : Mat 3 2, bad.σ A univ ∂volume := by
      unfold jointLaw
      rw [Measure.compProd_apply MeasurableSet.univ]
      rfl
    rw [hj_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMtot_fin.ne
  have hae_sing : ∀ᵐ q ∂((haarO 3).prod (@jointLaw 3 2 bad.σ bad.hSFin)), q.2.2 ∈ sing q.2.1 K :=
    Measure.quasiMeasurePreserving_snd.ae bad.hsing
  have hae_lim : ∀ᵐ q ∂((haarO 3).prod (@jointLaw 3 2 bad.σ bad.hSFin)),
      Tendsto (fun n : ℕ ↦ g_n n q) atTop (𝓝 0) := by
    filter_upwards [hae_sing] with ⟨Q, A, x⟩ hx_sing
    let c := WithLp.toLp 2 (fun i : Fin 2 ↦ (A * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0)
    let B₀ := Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦ (A * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j.succ)
    have hA_eq : A = BMat Q B₀ + outerMat c (wVec Q) := by
      rw [← packMat_eq_add_outerMat]
      have hjoin : joinCol c B₀ = A * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
        ext i j; refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp [joinCol, c, B₀]
      rw [packMat, hjoin, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.2, Matrix.mul_one]
    let S_n : ℕ → Set ℝ := fun n ↦
      {u : ℝ | shearE3 Q B₀ x + u • toE3 1 c ∈ neighK K Q B₀ (2 * (1 / ((n : ℝ) + 1)))}
    have hS_anti : Antitone S_n := by
      intro m n hmn u hu
      obtain ⟨x', hx'K, hdist⟩ := hu
      refine ⟨x', hx'K, hdist.trans ?_⟩
      gcongr
    have hS_inter : (⋂ n : ℕ, S_n n) ⊆ {(0 : ℝ)} := by
      intro u hu
      rw [mem_iInter] at hu
      have hmem_im : shearE3 Q B₀ x + u • toE3 1 c ∈ shearE3 Q B₀ '' K := by
        choose x' hx'K hdist using hu
        obtain ⟨x₀, hx₀K, φ, hφ_mono, hφ_lim⟩ := bad.hK.tendsto_subseq hx'K
        refine ⟨x₀, hx₀K, ?_⟩
        have hc : Continuous (shearE3 Q B₀) := continuous_shearE3_fixed Q B₀
        have ht1 : Tendsto (fun k ↦ ‖(shearE3 Q B₀ x + u • toE3 1 c) - shearE3 Q B₀ (x' (φ k))‖) atTop
            (𝓝 ‖(shearE3 Q B₀ x + u • toE3 1 c) - shearE3 Q B₀ x₀‖) :=
          (tendsto_const_nhds.sub (hc.continuousAt.tendsto.comp hφ_lim)).norm
        have ht2 : Tendsto (fun k ↦ (2 : ℝ) * (1 / ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
          have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (hinv.comp hφ_mono.tendsto_atTop).const_mul 2
        have hle0 : ‖(shearE3 Q B₀ x + u • toE3 1 c) - shearE3 Q B₀ x₀‖ ≤ 0 :=
          le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall fun k ↦ hdist (φ k))
        exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))).symm
      obtain ⟨x', hx'K, hx'eq⟩ := hmem_im
      have h1 : inner ℝ (wVec Q) x.1 + u = inner ℝ (wVec Q) x'.1 := by
        have h0 := congr_arg (fun v : E 3 ↦ v 0) hx'eq
        simpa [shearE3, toE3] using h0.symm
      have h2 : PA (BMat Q B₀) x + u • c = PA (BMat Q B₀) x' := by
        ext i
        have hi := congr_arg (fun v : E 3 ↦ v i.succ) hx'eq
        simpa [shearE3, toE3] using hi.symm
      rw [hA_eq] at hx_sing
      exact mem_singleton_iff.mpr (shear_translate_forces_zero (wVec Q) (BMat Q B₀) c hx_sing hx'K h1 h2).2
    have hS_null : (volume.restrict (Icc (-a) a)) (⋂ n : ℕ, S_n n) = 0 :=
      measure_mono_null hS_inter (Measure.restrict_le_self _ |>.trans_eq (measure_singleton 0) |> fun h ↦ le_antisymm h bot_le)
    have hmeas_Sn : ∀ n, MeasurableSet (S_n n) := fun n ↦
      (isClosed_neighK bad.hK Q B₀ _).measurableSet.preimage
        (continuous_const.add (continuous_id.smul continuous_const)).measurable
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (μ := volume.restrict (Icc (-a) a))
      (fun n ↦ (hmeas_Sn n).nullMeasurableSet) hS_anti
      ⟨0, ne_top_of_le_ne_top (by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top.ne)
        (measure_mono (subset_univ _))⟩
    rwa [hS_null] at ht
  have hmeas_gn : ∀ n, Measurable (g_n n) := by
    intro n
    set ρn : ℝ := 2 * (1 / ((n : ℝ) + 1))
    have hS_closed : IsClosed {p : (Matrix.orthogonalGroup (Fin 3) ℝ × (Mat 3 2 × Z 3 2)) × ℝ |
        let Q := p.1.1; let A := p.1.2.1; let x := p.1.2.2
        let c := WithLp.toLp 2 (fun i : Fin 2 ↦ (A * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0)
        let B₀ := Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦ (A * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j.succ)
        shearE3 Q B₀ x + p.2 • toE3 1 c ∈ neighK K Q B₀ ρn} := by
      rw [← isSeqClosed_iff_isClosed]
      intro seq lim hseq hlim
      choose x hxK hdist using hseq
      obtain ⟨x₀, hx₀K, φ, hφ_mono, hφ_lim⟩ := bad.hK.tendsto_subseq hxK
      refine ⟨x₀, hx₀K, ?_⟩
      have hc_AQ : Continuous fun p : Matrix.orthogonalGroup (Fin 3) ℝ × Mat 3 2 ↦
          p.2 * (p.1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
        change Continuous fun p : Matrix.orthogonalGroup (Fin 3) ℝ × Mat 3 2 ↦
          fun (i : Fin 2) (j : Fin 3) ↦ ∑ k : Fin 3, p.2 i k * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) j k
        rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
        simp_rw [Fin.sum_univ_three]
        have hterm : ∀ k : Fin 3, Continuous fun p : Matrix.orthogonalGroup (Fin 3) ℝ × Mat 3 2 ↦
            p.2 i k * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) j k := fun k ↦
          (continuous_snd.matrix_elem i k).mul ((continuous_subtypeVal.comp continuous_fst).matrix_elem j k)
        exact ((hterm 0).add (hterm 1)).add (hterm 2)
      have hc_c : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × (Mat 3 2 × Z 3 2)) × ℝ ↦
          WithLp.toLp 2 (fun i : Fin 2 ↦ (p.1.2.1 * (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0) := by
        have hpi : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × (Mat 3 2 × Z 3 2)) × ℝ ↦
            fun i : Fin 2 ↦ (p.1.2.1 * (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0 := by
          rw [continuous_pi_iff]; intro i
          exact (continuous_apply 0).comp ((continuous_apply i).comp
            (hc_AQ.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst)))))
        exact (PiLp.continuous_toLp 2 _).comp hpi
      have hc_B : Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × (Mat 3 2 × Z 3 2)) × ℝ ↦
          Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦ (p.1.2.1 * (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j.succ) := by
        change Continuous fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × (Mat 3 2 × Z 3 2)) × ℝ ↦
          fun (i : Fin 2) (j : Fin 2) ↦ (p.1.2.1 * (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j.succ
        rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
        exact (continuous_apply j.succ).comp ((continuous_apply i).comp
          (hc_AQ.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst)))))
      let lhs2 : (Matrix.orthogonalGroup (Fin 3) ℝ × (Mat 3 2 × Z 3 2)) × ℝ → E 3 := fun p ↦
        shearE3 p.1.1 (Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦ (p.1.2.1 * (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j.succ)) p.1.2.2 +
          p.2 • toE3 1 (WithLp.toLp 2 (fun i : Fin 2 ↦ (p.1.2.1 * (p.1.1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i 0))
      let rhs2 : ((Matrix.orthogonalGroup (Fin 3) ℝ × (Mat 3 2 × Z 3 2)) × ℝ) × Z 3 2 → E 3 := fun r ↦
        shearE3 r.1.1.1 (Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦ (r.1.1.2.1 * (r.1.1.1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) i j.succ)) r.2
      have hc_lhs : Continuous lhs2 :=
        (continuous_shearE3.comp (((continuous_fst.comp continuous_fst).prodMk hc_B).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))).add
          (continuous_snd.smul (continuous_toE3.comp ((continuous_const (y := (1 : ℝ))).prodMk hc_c)))
      have hc_rhs : Continuous rhs2 :=
        continuous_shearE3.comp (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
          (hc_B.comp continuous_fst)).prodMk continuous_snd)
      have ht : Tendsto (fun k ↦ ‖lhs2 (seq (φ k)) - rhs2 (seq (φ k), x (φ k))‖) atTop
          (𝓝 ‖lhs2 lim - rhs2 (lim, x₀)‖) :=
        ((hc_lhs.tendsto lim).comp (hlim.comp hφ_mono.tendsto_atTop)).sub
          ((hc_rhs.tendsto (lim, x₀)).comp ((hlim.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim)) |>.norm
      exact le_of_tendsto ht (Filter.Eventually.of_forall fun k ↦ hdist (φ k))
    exact measurable_measure_prodMk_left (ν := volume.restrict (Icc (-a) a)) hS_closed.measurableSet
  have ht_enn : Tendsto (fun n : ℕ ↦
      ∫⁻ q, g_n n q ∂((haarO 3).prod (@jointLaw 3 2 bad.σ bad.hSFin))) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (fun _ ↦ ENNReal.ofReal (2 * a)) hmeas_gn (fun n ↦ ae_of_all _ (hdom_bd n)) hdom_fin hae_lim
    simpa using h
  have ht_mul : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (1 / (2 * a)) *
        ∫⁻ Q, ∫⁻ p : Mat 3 2 × Z 3 2, g_n n (Q, p) ∂(@jointLaw 3 2 bad.σ bad.hSFin) ∂haarO 3)
      atTop (𝓝 0) := by
    have hprod_eq : ∀ n, ∫⁻ q, g_n n q ∂((haarO 3).prod (@jointLaw 3 2 bad.σ bad.hSFin)) =
        ∫⁻ Q, ∫⁻ p : Mat 3 2 × Z 3 2, g_n n (Q, p) ∂(@jointLaw 3 2 bad.σ bad.hSFin) ∂haarO 3 :=
      fun n ↦ MeasureTheory.lintegral_prod _ (hmeas_gn n).aemeasurable
    simp_rw [← hprod_eq]
    simpa using (ENNReal.Tendsto.const_mul ht_enn (Or.inr ENNReal.ofReal_ne_top))
  have ht_orig : Tendsto (fun n : ℕ ↦
      ∫⁻ Q, ∫⁻ B₀ in boxB,
        nuA bad a Q B₀ (neighK K Q B₀ (2 * (1 / ((n : ℝ) + 1)))) ∂volume ∂haarO 3) atTop (𝓝 0) := by
    simpa only [hUnfold] using ht_mul
  simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht_orig

set_option maxHeartbeats 1200000 in
/-- **Main contradiction theorem:** No `RectBadFamily s K` can exist when `3 < s < 4`. -/
theorem rectBadFamily_false {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4) {K : Set (Z 3 2)}
    (bad : RectBadFamily s K) : False := by
  letI : IsSFiniteKernel bad.σ := bad.hSFin
  haveI : IsProbabilityMeasure (haarO 3) := isProbabilityMeasure_haarO4 3
  -- Step 1: Uniform bound `R_max` on `‖shearE3 Q B₀ x‖` for `Q ∈ O(3)`, `B₀ ∈ box 2 2 (2b)`, `x ∈ K`.
  let boxB : Set (Mat 2 2) := box 2 2 (2 * bad.b)
  have hboxB_compact : IsCompact boxB := by
    have hEq : (boxB : Set (Fin 2 → Fin 2 → ℝ)) = Set.pi Set.univ fun _ : Fin 2 ↦
        Set.pi Set.univ fun _ : Fin 2 ↦ Icc (-(2 * bad.b)) (2 * bad.b) := by
      ext B₀
      change (∀ i j : Fin 2, |B₀ i j| ≤ 2 * bad.b) ↔
        ∀ i ∈ (Set.univ : Set (Fin 2)), ∀ j ∈ (Set.univ : Set (Fin 2)), B₀ i j ∈ Icc (-(2 * bad.b)) (2 * bad.b)
      simp [abs_le]
    exact hEq ▸ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hboxB_meas : MeasurableSet boxB := hboxB_compact.isClosed.measurableSet
  have hboxB_vol : (volume : Measure (Mat 2 2)) boxB = ENNReal.ofReal ((4 * bad.b) ^ 4) := by
    dsimp [boxB]
    rw [volume_box_mat 2 2 (by linarith [bad.hb])]
    congr 1; ring
  have hK_im_compact : IsCompact ((fun p : (Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2) × Z 3 2 ↦
      shearE3 p.1.1 p.1.2 p.2) '' ((univ ×ˢ boxB) ×ˢ K)) :=
    ((isCompact_univ.prod hboxB_compact).prod bad.hK).image continuous_shearE3
  obtain ⟨Rmax, hRmax⟩ := hK_im_compact.isBounded.subset_closedBall (0 : E 3)
  set Vmax : ℝ := ((volume : Measure (E 3)) (Metric.closedBall (0 : E 3) (Rmax + 1))).toReal
  have hU_vol_le : ∀ Q (B₀ : Mat 2 2) (ρ : ℝ), B₀ ∈ boxB → ρ ≤ 1 →
      (volume : Measure (E 3)) (neighK K Q B₀ ρ) ≤ ENNReal.ofReal Vmax := by
    intro Q B₀ ρ hB₀ hρ1
    have hsub : neighK K Q B₀ ρ ⊆ Metric.closedBall (0 : E 3) (Rmax + 1) := by
      rintro y ⟨x, hxK, hdist⟩
      have hMx : ‖shearE3 Q B₀ x‖ ≤ Rmax := by
        have hmem : shearE3 Q B₀ x ∈ Metric.closedBall (0 : E 3) Rmax :=
          hRmax ⟨((Q, B₀), x), ⟨⟨mem_univ Q, hB₀⟩, hxK⟩, rfl⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖y‖ = ‖(y - shearE3 Q B₀ x) + shearE3 Q B₀ x‖ := by abel_nf
        _ ≤ ‖y - shearE3 Q B₀ x‖ + ‖shearE3 Q B₀ x‖ := norm_add_le _ _
        _ ≤ ρ + Rmax := add_le_add hdist hMx
        _ ≤ Rmax + 1 := by linarith
    rw [ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
    exact measure_mono hsub
  -- Total mass `Mtot = ∫⁻ A, bad.σ A univ > 0` and finite!
  set Mtot_enn : ℝ≥0∞ := ∫⁻ A : Mat 3 2, bad.σ A univ ∂volume
  have hMtot_pos : 0 < Mtot_enn := bad.hmass_pos
  have hMtot_fin : Mtot_enn < ⊤ := by
    have hbox32_vol : (volume : Measure (Mat 3 2)) (box 3 2 bad.b) < ⊤ := by
      rw [volume_box_mat 3 2 bad.hb.le]
      exact ENNReal.ofReal_lt_top
    have hbox32_meas : MeasurableSet (box 3 2 bad.b) := by
      have hEq : box 3 2 bad.b = ⋂ (i : Fin 2) (j : Fin 3), {A : Mat 3 2 | |A i j| ≤ bad.b} := by ext A; simp [box]
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        isClosed_le (continuous_abs.comp ((continuous_apply j).comp (continuous_apply i)))
          continuous_const |>.measurableSet
    have hle : Mtot_enn ≤ ENNReal.ofReal bad.Cmass * (volume : Measure (Mat 3 2)) (box 3 2 bad.b) := by
      rw [← setLIntegral_const, ← lintegral_indicator hbox32_meas]
      refine lintegral_mono fun A ↦ ?_
      by_cases hA : A ∈ box 3 2 bad.b
      · rw [indicator_of_mem hA]; exact bad.hmass A
      · rw [indicator_of_notMem hA, bad.hzero A hA]; simp
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbox32_vol)
  set Mtot : ℝ := Mtot_enn.toReal
  have hMtot_real_pos : 0 < Mtot := ENNReal.toReal_pos hMtot_pos.ne' hMtot_fin.ne
  -- Identity: for every `Q`, `∫⁻ B₀ in boxB, nu0 bad Q B₀ univ = Mtot_enn`!
  have hnu0_mass_Q : ∀ Q : Matrix.orthogonalGroup (Fin 3) ℝ,
      ∫⁻ B₀ in boxB, nu0 bad Q B₀ univ ∂volume = Mtot_enn := by
    intro Q
    have hzero_out : ∀ B₀ ∉ boxB, nu0 bad Q B₀ univ = 0 := by
      intro B₀ hB₀
      unfold nu0
      have hc : Continuous (shearE3 Q B₀) := continuous_shearE3_fixed Q B₀
      rw [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ,
        Measure.bind_apply MeasurableSet.univ (measurable_sigma_packMat bad Q B₀).aemeasurable]
      have h0 : ∀ c : E 2, bad.σ (packMat Q c B₀) univ = 0 := fun c ↦ by
        have hnot : packMat Q c B₀ ∉ box 3 2 bad.b := fun hin ↦ hB₀ (packMat_mem_box_bounds bad.hb hin).2
        rw [bad.hzero _ hnot]; simp
      simp_rw [h0]; simp
    have hEq_all : ∫⁻ B₀ in boxB, nu0 bad Q B₀ univ ∂volume = ∫⁻ B₀ : Mat 2 2, nu0 bad Q B₀ univ ∂volume := by
      rw [← lintegral_indicator hboxB_meas]
      congr 1; ext B₀
      by_cases hB : B₀ ∈ boxB
      · rw [indicator_of_mem hB]
      · rw [indicator_of_notMem hB, hzero_out B₀ hB]
    rw [hEq_all]
    have hstep : ∀ B₀ : Mat 2 2, nu0 bad Q B₀ univ = ∫⁻ c : E 2, bad.σ (packMat Q c B₀) univ ∂volume := by
      intro B₀; unfold nu0
      have hc : Continuous (shearE3 Q B₀) := continuous_shearE3_fixed Q B₀
      rw [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ,
        Measure.bind_apply MeasurableSet.univ (measurable_sigma_packMat bad Q B₀).aemeasurable]
    simp_rw [hstep]
    have hm_cB : Measurable fun p : E 2 × Mat 2 2 ↦ bad.σ (packMat Q p.1 p.2) univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp
        (bad.σ.measurable.comp (continuous_packMat.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable)
    rw [lintegral_lintegral_swap (f := fun B₀ c ↦ bad.σ (packMat Q c B₀) univ)
      (hm_cB.comp measurable_swap).aemeasurable, ← lintegral_prod _ hm_cB.aemeasurable]
    exact (measurePreserving_packMat Q).lintegral_comp
      ((Measure.measurable_coe MeasurableSet.univ).comp bad.σ.measurable)
  -- Step 2: For any `a > 0`, `Mtot ≤ C_V * (E_a)^(1/2)`!
  set C_V : ℝ := Real.sqrt (Vmax * (4 * bad.b) ^ 4 * (2 * Real.pi) ^ (-(3 : ℝ)))
  have hkey : ∀ a : ℝ, 0 < a →
      ENNReal.ofReal (Mtot ^ 2) ≤ ENNReal.ofReal (C_V ^ 2) *
        ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
          ENNReal.ofReal (‖deltaHat bad a Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3 := by
    intro a ha
    set Ea : ℝ≥0∞ := ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
      ENNReal.ofReal (‖deltaHat bad a Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume ∂volume ∂haarO 3
    by_cases hEa_top : Ea = ⊤
    · rw [hEa_top]
      have hCV_pos : 0 < C_V ^ 2 := by
        have hVmax_pos : 0 < Vmax := by
          refine ENNReal.toReal_pos ?_ measure_closedBall_lt_top.ne
          have hRmax_nn : 0 ≤ Rmax := by
            by_contra hlt; push Not at hlt
            -- Wait: `Rmax + 1` might be negative if `K` empty? If `K` empty then `Mtot = 0`, contradicting `hMtot_pos`!
            have hK_ne : K.Nonempty := by
              by_contra hemp
              rw [Set.not_nonempty_iff_eq_empty] at hemp
              have h0 : Mtot_enn = 0 := by
                have hA0 : ∀ A, bad.σ A univ = 0 := fun A ↦ by
                  have h1 := bad.hsupp_K A
                  have hc : Kᶜ = univ := by rw [hemp, compl_empty]
                  rwa [hc] at h1
                simp [Mtot_enn, hA0]
              exact hMtot_pos.ne' h0
            obtain ⟨x0, hx0⟩ := hK_ne
            have hmem := hRmax ⟨((1, 0), x0), ⟨⟨mem_univ 1, fun _ _ ↦ by simp; linarith [bad.hb]⟩, hx0⟩, rfl⟩
            rw [Metric.mem_closedBall, dist_zero_right] at hmem
            linarith [norm_nonneg (shearE3 1 0 x0)]
          exact (Metric.measure_ball_pos volume (0 : E 3) (by linarith)).trans_le
            (measure_mono Metric.ball_subset_closedBall) |>.ne'
        have hCV_sq : C_V ^ 2 = Vmax * (4 * bad.b) ^ 4 * (2 * Real.pi) ^ (-(3 : ℝ)) :=
          Real.sq_sqrt (by have := bad.hb; positivity)
        rw [hCV_sq]; have := bad.hb; positivity
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCV_pos).ne']
      exact le_top
    -- Finite `Ea`: prove `Mtot ≤ C_V * √(Ea.toReal)` via `δ → 0+` then `ρ → 0+`!
    have hCV_sq : C_V ^ 2 = Vmax * (4 * bad.b) ^ 4 * (2 * Real.pi) ^ (-(3 : ℝ)) :=
      Real.sq_sqrt (by have := bad.hb; positivity)
    suffices hreal : Mtot ≤ C_V * Real.sqrt Ea.toReal by
      have hsq := pow_le_pow_left₀ hMtot_real_pos.le hreal 2
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
      calc ENNReal.ofReal (Mtot ^ 2)
          ≤ ENNReal.ofReal (C_V ^ 2 * Ea.toReal) := ENNReal.ofReal_le_ofReal hsq
        _ = ENNReal.ofReal (C_V ^ 2) * ENNReal.ofReal Ea.toReal := ENNReal.ofReal_mul (sq_nonneg _)
        _ = ENNReal.ofReal (C_V ^ 2) * Ea := by rw [ENNReal.ofReal_toReal hEa_top]
    -- Show for every `ρ ∈ (0, 1]`, `Mtot - I_ρ ≤ C_V * √(Ea.toReal)`, where
    -- `I_ρ := ∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ))`!
    have hstep_ρ : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        Mtot - (∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3).toReal ≤
          C_V * Real.sqrt Ea.toReal := by
      intro ρ hρ hρ1
      -- First prove for every `δ > 0`:
      -- `Mtot * (2 * gaussBallProb (ρ / δ) - 1) - (∫⁻ Q, ∫⁻ B₀ in boxB, nuA (U_{2ρ})).toReal ≤ C_V * √(Ea.toReal)`.
      have hstep_δ : ∀ δ : ℝ, 0 < δ →
          Mtot * (2 * gaussBallProb (ρ / δ) - 1) -
            (∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3).toReal ≤
            C_V * Real.sqrt Ea.toReal := by
        intro δ hδ
        -- For every `(Q, B₀)` with `B₀ ∈ boxB`, apply Cauchy-Schwarz on `y ∈ neighK K Q B₀ ρ`!
        let D_QB : Matrix.orthogonalGroup (Fin 3) ℝ → Mat 2 2 → ℝ := fun Q B₀ ↦
          ∫ y in neighK K Q B₀ ρ, (gaussConv δ (nu0 bad Q B₀) y - gaussConv δ (nuA bad a Q B₀) y)
        let L2_QB : Matrix.orthogonalGroup (Fin 3) ℝ → Mat 2 2 → ℝ≥0∞ := fun Q B₀ ↦
          ∫⁻ τ : ℝ, ∫⁻ ζ : E 2, ENNReal.ofReal (‖deltaHat bad a Q B₀ τ ζ‖ ^ 2) ∂volume ∂volume
        have hCS_QB : ∀ Q (B₀ : Mat 2 2), B₀ ∈ boxB →
            ENNReal.ofReal (max 0 (D_QB Q B₀) ^ 2) ≤
              ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB Q B₀ := by
          intro Q B₀ hB₀
          haveI := isFiniteMeasure_nuA bad ha Q B₀
          have hU_meas : MeasurableSet (neighK K Q B₀ ρ) := (isClosed_neighK bad.hK Q B₀ ρ).measurableSet
          have hU_fin : (volume : Measure (E 3)) (neighK K Q B₀ ρ) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU_vol_le Q B₀ ρ hB₀ hρ1)
          haveI : IsFiniteMeasure (volume.restrict (neighK K Q B₀ ρ)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin.lt_top⟩
          -- Real Cauchy-Schwarz on `neighK K Q B₀ ρ`:
          -- `(∫_{U} g)^2 ≤ (vol U).toReal * ∫_{U} g^2`.
          let g : E 3 → ℝ := fun y ↦ gaussConv δ (nu0 bad Q B₀) y - gaussConv δ (nuA bad a Q B₀) y
          have hg_bd : ∃ Mg : ℝ, ∀ y : E 3, |g y| ≤ Mg := by
            refine ⟨2 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) * ((4 * bad.b) ^ 2 * bad.Cmass), fun y ↦ ?_⟩
            have hbound_μ : ∀ (μ : Measure (E 3)) [IsFiniteMeasure μ],
                μ univ ≤ ENNReal.ofReal ((4 * bad.b) ^ 2 * bad.Cmass) →
                0 ≤ gaussConv δ μ y ∧ gaussConv δ μ y ≤
                  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) * ((4 * bad.b) ^ 2 * bad.Cmass) := by
              intro μ _ hμ
              unfold gaussConv
              refine ⟨mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.exp_nonneg _), ?_⟩
              gcongr
              calc ∫ x : E 3, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂μ
                  ≤ ∫ _x : E 3, (1 : ℝ) ∂μ :=
                    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (integrable_const 1)
                      (ae_of_all _ fun x ↦ Real.exp_le_one_iff.mpr
                        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
                _ = μ.real univ := by simp
                _ ≤ (4 * bad.b) ^ 2 * bad.Cmass := by
                    have hpos : 0 ≤ (4 * bad.b) ^ 2 * bad.Cmass := by have := bad.hCmass; have := bad.hb; positivity
                    rw [Measure.real, ← ENNReal.toReal_ofReal hpos]
                    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
            have h0 := hbound_μ (nu0 bad Q B₀) (nu0_univ_le bad Q B₀)
            have hA := hbound_μ (nuA bad a Q B₀) (by rw [nuA_univ_eq_nu0_univ bad ha Q B₀]; exact nu0_univ_le bad Q B₀)
            rw [abs_le]; constructor <;> linarith
          obtain ⟨Mg, hMg⟩ := hg_bd
          have hg_cont : Continuous g := by
            have hc : ∀ (μ : Measure (E 3)) [IsFiniteMeasure μ], Continuous (gaussConv δ μ) := by
              intro μ _; unfold gaussConv
              refine continuous_const.mul (continuous_iff_continuousAt.mpr fun y₀ ↦
                MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ))
                  (Filter.Eventually.of_forall fun y ↦
                    (by fun_prop : Continuous fun x : E 3 ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2))).aestronglyMeasurable)
                  (Filter.Eventually.of_forall fun _ ↦ ae_of_all _ fun x ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
                    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
                  (integrable_const 1)
                  (ae_of_all _ fun x ↦ (by fun_prop : Continuous fun y : E 3 ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2))).continuousAt))
            exact (hc (nu0 bad Q B₀)).sub (hc (nuA bad a Q B₀))
          have hg_int : IntegrableOn g (neighK K Q B₀ ρ) volume :=
            (integrableOn_const (C := max 0 Mg) (hs := hU_fin)).mono' hg_cont.aestronglyMeasurable
              (ae_of_all _ fun y ↦ (show ‖g y‖ ≤ Mg by simpa [Real.norm_eq_abs] using hMg y).trans (le_max_right _ _))
          have hg2_int : IntegrableOn (fun y ↦ g y ^ 2) (neighK K Q B₀ ρ) volume :=
            (integrableOn_const (C := (max 0 Mg) ^ 2) (hs := hU_fin)).mono'
              (hg_cont.pow 2).aestronglyMeasurable
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) ((hMg y).trans (le_max_right _ _)) 2)
          have hcs_y : (D_QB Q B₀) ^ 2 ≤ ((volume : Measure (E 3)) (neighK K Q B₀ ρ)).toReal *
              ∫ y in neighK K Q B₀ ρ, g y ^ 2 := by
            have hquad : ∀ r : ℝ, 0 ≤ ((volume : Measure (E 3)) (neighK K Q B₀ ρ)).toReal * r ^ 2 +
                (2 * D_QB Q B₀) * r + ∫ y in neighK K Q B₀ ρ, g y ^ 2 := by
              intro r
              have h0 : 0 ≤ ∫ y in neighK K Q B₀ ρ, (r + g y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
              have hexp : (fun y ↦ (r + g y) ^ 2) = fun y ↦ r ^ 2 + (2 * r) * g y + g y ^ 2 := by ext y; ring
              have i1 : IntegrableOn (fun _ : E 3 ↦ r ^ 2) (neighK K Q B₀ ρ) volume :=
                integrableOn_const (hs := hU_fin)
              have i2 : IntegrableOn (fun y ↦ (2 * r) * g y) (neighK K Q B₀ ρ) volume :=
                hg_int.const_mul _
              have hadd1 := integral_add (i1.add i2) hg2_int
              have hadd2 := integral_add i1 i2
              simp only [Pi.add_apply] at hadd1 hadd2
              rw [hexp, hadd1, hadd2,
                setIntegral_const, smul_eq_mul, Measure.real, integral_const_mul] at h0
              dsimp [D_QB, g] at h0 ⊢; linarith
            have hd := discrim_le_zero (by intro r; simpa [sq] using hquad r)
            unfold discrim at hd; simp_rw [← sq] at hd; nlinarith
          have hmax_sq : max 0 (D_QB Q B₀) ^ 2 ≤ (D_QB Q B₀) ^ 2 := by
            rcases le_total 0 (D_QB Q B₀) with h | h
            · rw [max_eq_right h]
            · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
          -- Now apply `lintegral_gaussConv_sub_sq_le` and change `ξ : E 3` to `(τ, ζ)` via `measurePreserving_toE3`!
          have hξ_eq : ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (nuA bad a Q B₀) ξ - charFun (nu0 bad Q B₀) ξ‖ ^ 2) ∂volume =
              L2_QB Q B₀ := by
            have hm_ξ : Measurable fun ξ : E 3 ↦
                ENNReal.ofReal (‖charFun (nuA bad a Q B₀) ξ - charFun (nu0 bad Q B₀) ξ‖ ^ 2) :=
              ENNReal.measurable_ofReal.comp ((measurable_charFun.sub measurable_charFun).norm.pow_const 2)
            rw [← measurePreserving_toE3.lintegral_comp hm_ξ,
              MeasureTheory.lintegral_prod (f := fun p : ℝ × E 2 ↦
                ENNReal.ofReal (‖charFun (nuA bad a Q B₀) (toE3 p.1 p.2) - charFun (nu0 bad Q B₀) (toE3 p.1 p.2)‖ ^ 2))
                (hm_ξ.comp continuous_toE3.measurable).aemeasurable]
            refine lintegral_congr fun τ ↦ lintegral_congr fun ζ ↦ ?_
            rw [charFun_nuA_sub_nu0 bad ha Q B₀ τ ζ]
          have hg2_enn : ENNReal.ofReal (∫ y in neighK K Q B₀ ρ, g y ^ 2) ≤
              ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB Q B₀ := by
            rw [ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
            have hsymm : ∀ y, g y ^ 2 = (gaussConv δ (nuA bad a Q B₀) y - gaussConv δ (nu0 bad Q B₀) y) ^ 2 :=
              fun y ↦ by dsimp [g]; ring
            simp_rw [hsymm]
            calc ∫⁻ y in neighK K Q B₀ ρ,
                  ENNReal.ofReal ((gaussConv δ (nuA bad a Q B₀) y - gaussConv δ (nu0 bad Q B₀) y) ^ 2) ∂volume
                ≤ ∫⁻ y : E 3,
                    ENNReal.ofReal ((gaussConv δ (nuA bad a Q B₀) y - gaussConv δ (nu0 bad Q B₀) y) ^ 2) ∂volume :=
                  setLIntegral_le_lintegral _ _
              _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) *
                    ∫⁻ ξ : E 3, ENNReal.ofReal (‖charFun (nuA bad a Q B₀) ξ - charFun (nu0 bad Q B₀) ξ‖ ^ 2) ∂volume :=
                  lintegral_gaussConv_sub_sq_le (nuA bad a Q B₀) (nu0 bad Q B₀) hδ
              _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB Q B₀ := by rw [hξ_eq]
          calc ENNReal.ofReal (max 0 (D_QB Q B₀) ^ 2)
              ≤ ENNReal.ofReal (((volume : Measure (E 3)) (neighK K Q B₀ ρ)).toReal *
                  ∫ y in neighK K Q B₀ ρ, g y ^ 2) := ENNReal.ofReal_le_ofReal (hmax_sq.trans hcs_y)
            _ = (volume : Measure (E 3)) (neighK K Q B₀ ρ) *
                  ENNReal.ofReal (∫ y in neighK K Q B₀ ρ, g y ^ 2) := by
                rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hU_fin]
            _ ≤ ENNReal.ofReal Vmax * (ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB Q B₀) :=
                mul_le_mul (hU_vol_le Q B₀ ρ hB₀ hρ1) hg2_enn bot_le bot_le
            _ = ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB Q B₀ := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        -- Lower bound `D_QB Q B₀` pointwise using `setIntegral_gaussConv_nu0_ge` and `setIntegral_gaussConv_nuA_le`!
        have hD_low : ∀ Q (B₀ : Mat 2 2), B₀ ∈ boxB →
            (nu0 bad Q B₀ univ).toReal * (2 * gaussBallProb (ρ / δ) - 1) -
              (nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ))).toReal ≤ D_QB Q B₀ := by
          intro Q B₀ hB₀
          haveI := isFiniteMeasure_nuA bad ha Q B₀
          have hU_fin : (volume : Measure (E 3)) (neighK K Q B₀ ρ) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU_vol_le Q B₀ ρ hB₀ hρ1)
          have hcont_g : ∀ (μ : Measure (E 3)) [IsFiniteMeasure μ], Continuous (gaussConv δ μ) := by
            intro μ _; unfold gaussConv
            refine continuous_const.mul (continuous_iff_continuousAt.mpr fun y₀ ↦
              MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ))
                (Filter.Eventually.of_forall fun y ↦
                  (by fun_prop : Continuous fun x : E 3 ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2))).aestronglyMeasurable)
                (Filter.Eventually.of_forall fun _ ↦ ae_of_all _ fun x ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
                  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
                (integrable_const 1)
                (ae_of_all _ fun x ↦ (by fun_prop : Continuous fun y : E 3 ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2))).continuousAt))
          have hint_g : ∀ (μ : Measure (E 3)) [IsFiniteMeasure μ],
              IntegrableOn (gaussConv δ μ) (neighK K Q B₀ ρ) volume := by
            intro μ _
            refine (integrableOn_const (C := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * δ ^ (-(3 : ℝ)) * μ.real univ)
              (hs := hU_fin)).mono' (hcont_g μ).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
            unfold gaussConv
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.exp_nonneg _))]
            gcongr
            calc ∫ x : E 3, Real.exp (-‖y - x‖ ^ 2 / (2 * δ ^ 2)) ∂μ
                ≤ ∫ _x : E 3, (1 : ℝ) ∂μ :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (integrable_const 1)
                    (ae_of_all _ fun x ↦ Real.exp_le_one_iff.mpr
                      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
              _ = μ.real univ := by simp
          dsimp [D_QB]
          rw [integral_sub (hint_g (nu0 bad Q B₀)) (hint_g (nuA bad a Q B₀))]
          have hge := setIntegral_gaussConv_nu0_ge bad Q B₀ hρ hδ
          have hle := setIntegral_gaussConv_nuA_le bad ha Q B₀ hρ hδ
          rw [nuA_univ_eq_nu0_univ bad ha Q B₀] at hle
          linarith
        -- Integrate `max 0 (D_QB)` over `(Q, B₀) ∈ O(3) × boxB` using Cauchy-Schwarz!
        -- Actually even simpler: apply `Real.sqrt` to `hCS_QB` pointwise and use AM-GM / Cauchy-Schwarz on `ENNReal`!
        -- For any `r > 0`: `2 * a * b ≤ r * a^2 + r⁻¹ * b^2` avoids all `L^2` measurability!
        -- Wait: `2 * x * y ≤ r * x^2 + r⁻¹ * y^2` gives `∫ max 0 (D_QB) ≤ (r/2) * (vol boxB) + (1/(2r)) * ∫ (max 0 D_QB)^2`!!
        -- OH!! GENIUS!! ZERO SQUARE-ROOT MEASURABILITY NEEDED!!
        have hAMGM : ∀ r : ℝ, 0 < r →
            Mtot * (2 * gaussBallProb (ρ / δ) - 1) -
              (∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3).toReal ≤
              (r / 2) * (4 * bad.b) ^ 4 + (1 / (2 * r)) * (Vmax * (2 * Real.pi) ^ (-(3 : ℝ)) * Ea.toReal) := by
          intro r hr
          -- Pointwise: `max 0 (D_QB Q B₀) ≤ (r / 2) + (1 / (2 * r)) * max 0 (D_QB Q B₀)^2`!
          have hpw_amgm : ∀ Q (B₀ : Mat 2 2), B₀ ∈ boxB →
              ENNReal.ofReal ((nu0 bad Q B₀ univ).toReal * max 0 (2 * gaussBallProb (ρ / δ) - 1)) ≤
                nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) +
                  ENNReal.ofReal (r / 2) +
                  ENNReal.ofReal (1 / (2 * r)) * (ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB Q B₀) := by
            intro Q B₀ hB₀
            haveI := isFiniteMeasure_nuA bad ha Q B₀
            by_cases hgp : 2 * gaussBallProb (ρ / δ) - 1 ≤ 0
            · rw [max_eq_left hgp, mul_zero, ENNReal.ofReal_zero]; exact bot_le
            · push Not at hgp
              rw [max_eq_right hgp.le]
              have h1 : (nu0 bad Q B₀ univ).toReal * (2 * gaussBallProb (ρ / δ) - 1) ≤
                  (nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ))).toReal + max 0 (D_QB Q B₀) := by
                have := hD_low Q B₀ hB₀
                linarith [le_max_right 0 (D_QB Q B₀)]
              have h2 : max 0 (D_QB Q B₀) ≤ r / 2 + (1 / (2 * r)) * max 0 (D_QB Q B₀) ^ 2 := by
                have hsq : 0 ≤ (r - max 0 (D_QB Q B₀)) ^ 2 := sq_nonneg _
                have hdiv : 0 ≤ (r - max 0 (D_QB Q B₀)) ^ 2 / (2 * r) := div_nonneg hsq (by positivity)
                have hEq : (r - max 0 (D_QB Q B₀)) ^ 2 / (2 * r) =
                    r / 2 + (1 / (2 * r)) * max 0 (D_QB Q B₀) ^ 2 - max 0 (D_QB Q B₀) := by
                  field_simp [hr.ne']; ring
                linarith
              calc ENNReal.ofReal ((nu0 bad Q B₀ univ).toReal * (2 * gaussBallProb (ρ / δ) - 1))
                  ≤ ENNReal.ofReal ((nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ))).toReal +
                      r / 2 + (1 / (2 * r)) * max 0 (D_QB Q B₀) ^ 2) :=
                    ENNReal.ofReal_le_ofReal (by linarith)
                _ = nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) + ENNReal.ofReal (r / 2) +
                      ENNReal.ofReal (1 / (2 * r)) * ENNReal.ofReal (max 0 (D_QB Q B₀) ^ 2) := by
                    rw [ENNReal.ofReal_add (by positivity) (by positivity),
                      ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
                      ENNReal.ofReal_toReal (measure_ne_top _ _),
                      ENNReal.ofReal_mul (by positivity)]
                _ ≤ nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) + ENNReal.ofReal (r / 2) +
                      ENNReal.ofReal (1 / (2 * r)) * (ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB Q B₀) := by
                    gcongr
                    exact hCS_QB Q B₀ hB₀
          have hmeas_L2 : Measurable fun p : Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2 ↦ L2_QB p.1 p.2 :=
            measurable_L2_deltaHat bad a
          have hRHS_m : Measurable fun p : Matrix.orthogonalGroup (Fin 3) ℝ × Mat 2 2 ↦
              ENNReal.ofReal (r / 2) +
                ENNReal.ofReal (1 / (2 * r)) * (ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB p.1 p.2) :=
            measurable_const.add (measurable_const.mul (measurable_const.mul hmeas_L2))
          have hInt_enn :
              Mtot_enn * ENNReal.ofReal (max 0 (2 * gaussBallProb (ρ / δ) - 1)) ≤
                (∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3) +
                ENNReal.ofReal ((r / 2) * (4 * bad.b) ^ 4 +
                  (1 / (2 * r)) * (Vmax * (2 * Real.pi) ^ (-(3 : ℝ)) * Ea.toReal)) := by
            have hLHS_eq : Mtot_enn * ENNReal.ofReal (max 0 (2 * gaussBallProb (ρ / δ) - 1)) =
                ∫⁻ Q, ∫⁻ B₀ in boxB,
                  ENNReal.ofReal ((nu0 bad Q B₀ univ).toReal * max 0 (2 * gaussBallProb (ρ / δ) - 1)) ∂volume ∂haarO 3 := by
              have h1 : ∀ Q B₀, ENNReal.ofReal ((nu0 bad Q B₀ univ).toReal * max 0 (2 * gaussBallProb (ρ / δ) - 1)) =
                  nu0 bad Q B₀ univ * ENNReal.ofReal (max 0 (2 * gaussBallProb (ρ / δ) - 1)) := fun Q B₀ ↦ by
                rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
              simp_rw [h1, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hnu0_mass_Q,
                lintegral_const, measure_univ, mul_one]
            rw [hLHS_eq]
            have hstep1 : ∫⁻ Q, ∫⁻ B₀ in boxB,
                ENNReal.ofReal ((nu0 bad Q B₀ univ).toReal * max 0 (2 * gaussBallProb (ρ / δ) - 1)) ∂volume ∂haarO 3 ≤
                ∫⁻ Q, ∫⁻ B₀ in boxB,
                  (nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) +
                    (ENNReal.ofReal (r / 2) +
                      ENNReal.ofReal (1 / (2 * r)) * (ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB Q B₀)))
                  ∂volume ∂haarO 3 := by
              refine lintegral_mono fun Q ↦ setLIntegral_mono' hboxB_meas fun B₀ hB₀ ↦ ?_
              rw [← add_assoc]; exact hpw_amgm Q B₀ hB₀
            refine hstep1.trans ?_
            rw [lintegral_boxB_add_right boxB
              (fun Q B₀ ↦ nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)))
              (fun Q B₀ ↦ ENNReal.ofReal (r / 2) +
                ENNReal.ofReal (1 / (2 * r)) * (ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB Q B₀))
              hRHS_m]
            refine add_le_add_right ?_ _
            have hsplit2 : ∀ Q,
                ∫⁻ B₀ in boxB, (ENNReal.ofReal (r / 2) +
                  ENNReal.ofReal (1 / (2 * r)) * (ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) * L2_QB Q B₀)) ∂volume =
                ENNReal.ofReal (r / 2) * (volume : Measure (Mat 2 2)) boxB +
                ENNReal.ofReal (1 / (2 * r)) * (ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) *
                  ∫⁻ B₀ in boxB, L2_QB Q B₀ ∂volume) := by
              intro Q
              rw [lintegral_add_left measurable_const, setLIntegral_const,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            simp_rw [hsplit2]
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hboxB_vol]
            have hL2_le : ∫⁻ Q, ∫⁻ B₀ in boxB, L2_QB Q B₀ ∂volume ∂haarO 3 ≤ Ea :=
              lintegral_mono fun Q ↦ setLIntegral_le_lintegral boxB (L2_QB Q)
            calc ENNReal.ofReal (r / 2) * ENNReal.ofReal ((4 * bad.b) ^ 4) +
                  ENNReal.ofReal (1 / (2 * r)) * (ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) *
                    ∫⁻ Q, ∫⁻ B₀ in boxB, L2_QB Q B₀ ∂volume ∂haarO 3)
                ≤ ENNReal.ofReal (r / 2) * ENNReal.ofReal ((4 * bad.b) ^ 4) +
                  ENNReal.ofReal (1 / (2 * r)) * (ENNReal.ofReal (Vmax * (2 * Real.pi) ^ (-(3 : ℝ))) * Ea) := by
                  gcongr
              _ = ENNReal.ofReal ((r / 2) * (4 * bad.b) ^ 4 +
                    (1 / (2 * r)) * (Vmax * (2 * Real.pi) ^ (-(3 : ℝ)) * Ea.toReal)) := by
                  conv_lhs => rw [← ENNReal.ofReal_toReal hEa_top]
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          -- Convert `hInt_enn` to `ℝ`!
          have hIρ_fin : (∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3) ≠ ⊤ := by
            have hle : ∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3 ≤ Mtot_enn := by
              calc ∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3
                  ≤ ∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ univ ∂volume ∂haarO 3 :=
                    lintegral_mono fun Q ↦ setLIntegral_mono' hboxB_meas fun B₀ _ ↦ measure_mono (subset_univ _)
                _ = ∫⁻ Q, ∫⁻ B₀ in boxB, nu0 bad Q B₀ univ ∂volume ∂haarO 3 := by
                    simp_rw [nuA_univ_eq_nu0_univ bad ha]
                _ = Mtot_enn := by simp_rw [hnu0_mass_Q, lintegral_const, measure_univ, mul_one]
            exact ne_top_of_le_ne_top hMtot_fin.ne hle
          have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hIρ_fin, ENNReal.ofReal_ne_top⟩) hInt_enn
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_left _ _),
            ENNReal.toReal_add hIρ_fin ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by have := bad.hb; positivity)] at htoReal
          have hle_max : Mtot * (2 * gaussBallProb (ρ / δ) - 1) ≤ Mtot * max 0 (2 * gaussBallProb (ρ / δ) - 1) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hMtot_real_pos.le
          linarith
        -- Optimize `r > 0` in `hAMGM`!
        by_cases hE0 : Vmax * (2 * Real.pi) ^ (-(3 : ℝ)) * Ea.toReal = 0
        · -- Take `r → 0+` in `hAMGM`!
          have hlim : ∀ r : ℝ, 0 < r →
              Mtot * (2 * gaussBallProb (ρ / δ) - 1) -
                (∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3).toReal ≤
                (r / 2) * (4 * bad.b) ^ 4 := by
            intro r hr; have := hAMGM r hr; rw [hE0, mul_zero, add_zero] at this; exact this
          have hle0 : Mtot * (2 * gaussBallProb (ρ / δ) - 1) -
              (∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3).toReal ≤ 0 := by
            by_contra hgt; push Not at hgt
            set LHS := Mtot * (2 * gaussBallProb (ρ / δ) - 1) -
              (∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3).toReal
            have hr_pos : 0 < LHS / ((4 * bad.b) ^ 4) := div_pos hgt (by have := bad.hb; positivity)
            have h1 := hlim (LHS / ((4 * bad.b) ^ 4)) hr_pos
            have h2 : (LHS / (4 * bad.b) ^ 4 / 2) * (4 * bad.b) ^ 4 = LHS / 2 := by
              field_simp [bad.hb.ne']
            linarith
          exact hle0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        · have hEpos : 0 < Vmax * (2 * Real.pi) ^ (-(3 : ℝ)) * Ea.toReal :=
            lt_of_le_of_ne (by positivity) (Ne.symm hE0)
          set r0 : ℝ := Real.sqrt (Vmax * (2 * Real.pi) ^ (-(3 : ℝ)) * Ea.toReal / (4 * bad.b) ^ 4)
          have hr0 : 0 < r0 := Real.sqrt_pos.mpr (div_pos hEpos (by have := bad.hb; positivity))
          have hopt := hAMGM r0 hr0
          have hEq_opt : (r0 / 2) * (4 * bad.b) ^ 4 + (1 / (2 * r0)) * (Vmax * (2 * Real.pi) ^ (-(3 : ℝ)) * Ea.toReal) =
              C_V * Real.sqrt Ea.toReal := by
            have hb4 : 0 < (4 * bad.b) ^ 4 := by have := bad.hb; positivity
            have hr0_sq : r0 ^ 2 * (4 * bad.b) ^ 4 = Vmax * (2 * Real.pi) ^ (-(3 : ℝ)) * Ea.toReal := by
              dsimp [r0]; rw [Real.sq_sqrt (div_nonneg hEpos.le hb4.le), div_mul_cancel₀ _ hb4.ne']
            have hLHS_eq : (r0 / 2) * (4 * bad.b) ^ 4 + (1 / (2 * r0)) * (Vmax * (2 * Real.pi) ^ (-(3 : ℝ)) * Ea.toReal) =
                r0 * (4 * bad.b) ^ 4 := by
              rw [← hr0_sq]; field_simp [hr0.ne']; ring
            rw [hLHS_eq]
            have hpos1 : 0 ≤ r0 * (4 * bad.b) ^ 4 := by positivity
            have hpos2 : 0 ≤ C_V * Real.sqrt Ea.toReal := by positivity
            have hsq_eq : (r0 * (4 * bad.b) ^ 4) ^ 2 = (C_V * Real.sqrt Ea.toReal) ^ 2 := by
              calc (r0 * (4 * bad.b) ^ 4) ^ 2
                  = (r0 ^ 2 * (4 * bad.b) ^ 4) * (4 * bad.b) ^ 4 := by ring
                _ = (Vmax * (2 * Real.pi) ^ (-(3 : ℝ)) * Ea.toReal) * (4 * bad.b) ^ 4 := by rw [hr0_sq]
                _ = (Vmax * (4 * bad.b) ^ 4 * (2 * Real.pi) ^ (-(3 : ℝ))) * Ea.toReal := by ring
                _ = C_V ^ 2 * (Real.sqrt Ea.toReal) ^ 2 := by rw [← hCV_sq, Real.sq_sqrt ENNReal.toReal_nonneg]
                _ = (C_V * Real.sqrt Ea.toReal) ^ 2 := by ring
            nlinarith
          rwa [hEq_opt] at hopt
      -- Let `δ = ρ / (k + 1) → 0+` in `hstep_δ`!
      have htend : Tendsto (fun k : ℕ ↦
          Mtot * (2 * gaussBallProb (ρ / (ρ / ((k : ℝ) + 1))) - 1) -
            (∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3).toReal)
          atTop (𝓝 (Mtot - (∫⁻ Q, ∫⁻ B₀ in boxB, nuA bad a Q B₀ (neighK K Q B₀ (2 * ρ)) ∂volume ∂haarO 3).toReal)) := by
        have hsimp : ∀ k : ℕ, ρ / (ρ / ((k : ℝ) + 1)) = (k : ℝ) + 1 := fun k ↦ by
          field_simp [hρ.ne']
        simp_rw [hsimp]
        have hgp : Tendsto (fun k : ℕ ↦ gaussBallProb ((k : ℝ) + 1)) atTop (𝓝 1) :=
          tendsto_gaussBallProb_atTop.comp
            (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        have h1 : Tendsto (fun k : ℕ ↦ Mtot * (2 * gaussBallProb ((k : ℝ) + 1) - 1)) atTop (𝓝 Mtot) := by
          have h1' : Tendsto (fun k : ℕ ↦ Mtot * (2 * gaussBallProb ((k : ℝ) + 1) - 1)) atTop (𝓝 (Mtot * (2 * 1 - 1))) :=
            ((hgp.const_mul 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul Mtot
          have h21 : Mtot * (2 * 1 - 1) = Mtot := by ring
          rwa [h21] at h1'
        exact h1.sub tendsto_const_nhds
      exact le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ hstep_δ (ρ / ((k : ℝ) + 1)) (by positivity))
    -- Now take `ρ_n = 1 / (n + 1) → 0+` in `hstep_ρ` via `tendsto_nuA_neighK_zero`!
    have hnuA_zero := tendsto_nuA_neighK_zero bad ha hMtot_fin
    have ht_sub : Tendsto (fun n : ℕ ↦
        Mtot - (∫⁻ Q, ∫⁻ B₀ in boxB,
          nuA bad a Q B₀ (neighK K Q B₀ (2 * (1 / ((n : ℝ) + 1)))) ∂volume ∂haarO 3).toReal)
        atTop (𝓝 Mtot) := by
      simpa using tendsto_const_nhds.sub hnuA_zero
    exact le_of_tendsto ht_sub (Filter.Eventually.of_forall fun n ↦
      hstep_ρ (1 / ((n : ℝ) + 1)) (by positivity) (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)))
  -- Step 3: Take `a = 2⁻¹ ^ n` in `hkey` and use `deltaHat_L2_tendsto_zero`!
  have hdec := deltaHat_L2_tendsto_zero hs3 hs4 bad
  have hmul_zero : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (C_V ^ 2) *
        ∫⁻ Q, ∫⁻ B₀ : Mat 2 2, ∫⁻ τ : ℝ, ∫⁻ ζ : E 2,
          ENNReal.ofReal (‖deltaHat bad ((2 : ℝ)⁻¹ ^ n) Q B₀ τ ζ‖ ^ 2)
          ∂volume ∂volume ∂volume ∂haarO 3) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hdec (Or.inr ENNReal.ofReal_ne_top)
  have hMtot_le0 : ENNReal.ofReal (Mtot ^ 2) ≤ 0 :=
    ge_of_tendsto' hmul_zero fun n ↦ hkey ((2 : ℝ)⁻¹ ^ n) (by positivity)
  have hMtot_sq_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Mtot ^ 2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hMtot_real_pos)
  exact not_lt_of_ge hMtot_le0 hMtot_sq_pos

end SingletonRect.RectHelpers
