-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep1_Positive

/-!
# Proposition 2.1 Building Blocks: Positive Pairing `(2.1)` and Gradient Thickening to Dense Shadings

Self-contained proofs of two core analytic mechanisms of Section 2 of the companion singleton-rectangle paper (`refine:cap`):
1. **Positive comparison `(2.1)` at fixed matrix `A`:**
   For any nonnegative kernel `K : E m → ℝ≥0∞` satisfying `c ≤ K w` whenever `‖w‖ ≤ C_diam * 2⁻ʲ`,
   integrating `q'_r * p'_r / f_r` over the restricted measure `σ'_A` at fixed `A ∈ box k m b` is
   bounded by `c⁻¹ * ∫⁻ x', ∫⁻ y, K (PA A x' - y) ∂ν'_A ∂μ'`.
2. **Line integral to dense level set (`Section 2`, "Large line integrals give dense shadings"):**
   If `f : ℝ → ℝ` is continuous on `[0, 1]` with `|f s| ≤ M` everywhere and `∫ s in 0..1, |f s| ≥ M * α`
   (`0 < α ≤ 1`, `M > 0`), then the level set `{s ∈ [0, 1] : |f s| ≥ M * α / 2}` has 1D Lebesgue
   measure at least `α / 2`.
3. **Gradient thickening (`Section 2`, "Large line integrals give dense shadings"):**
   If `h : E 3 → ℝ` is `L`-Lipschitz (`L = C₁ * M / t`), `|h(p + s • v)| ≥ c₀ * M * t^κ`, and
   `‖w - (p + s • v)‖ ≤ δ` with `δ ≤ (c₀ / (2 * C₁)) * t^{1+κ}`, then `|h w| ≥ (c₀ / 2) * M * t^κ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal BigOperators

namespace SingletonRect.MatchHelpers

open KPlane

/-- **Lemma 2.3a (Positive comparison `(2.1)` at a fixed matrix `A`).**
Let `μ' : Measure (Z k m)` be a spatial measure, `σ'_A : Measure (Z k m)` an individual measure
at `A ∈ box k m b` with `σ'_A ≤ σ_A`, and `ν'_A := σ'_A.map (PA A)`.
Suppose a measurable kernel `K : E m → ℝ≥0∞` satisfies `c ≤ K w` whenever
`‖w‖ ≤ ((2 + b * k) * m + 1) * 2⁻ʲ`.
Then:
`c * ∫⁻ x, (μ' (cube j (cell j x)) * ν'_A (outputCube j (outputCell j (PA A x)))) / σ_A (cube j (cell j x)) ∂σ'_A ≤ ∫⁻ x', ∫⁻ y, K (PA A x' - y) ∂ν'_A ∂μ'`. -/
theorem positive_comparison_fixed_A {k m : ℕ} {b : ℝ} (hb : 0 ≤ b) {A : Mat k m}
    (hA : A ∈ box k m b) (j : ℕ)
    (μ' σ_A σ'_A : Measure (Z k m)) [SigmaFinite μ'] [SigmaFinite σ'_A]
    (hle : σ'_A ≤ σ_A)
    (K : E m → ℝ≥0∞) (hK_meas : Measurable K) {c : ℝ≥0∞}
    (hK_lb : ∀ w : E m, ‖w‖ ≤ ((2 + b * (k : ℝ)) * (m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j → c ≤ K w) :
    let ν'_A : Measure (E m) := σ'_A.map (PA A)
    c * ∫⁻ x, μ' (cube j (cell j x)) * ν'_A (outputCube j (outputCell j (PA A x))) /
        σ_A (cube j (cell j x)) ∂σ'_A ≤
      ∫⁻ x', ∫⁻ y, K (PA A x' - y) ∂ν'_A ∂μ' := by
  intro ν'_A
  have hcell_meas : ∀ q : (Fin k → ℤ) × (Fin m → ℤ), MeasurableSet (cube j q) := by
    intro q
    have hcell_m : Measurable (cell (k := k) (m := m) j) := by
      unfold cell
      refine Measurable.prodMk ?_ ?_
      · refine Measurable.of_eval fun i ↦ ?_
        exact Int.measurable_floor.comp
          (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).measurable.comp measurable_fst))
      · refine Measurable.of_eval fun i ↦ ?_
        exact Int.measurable_floor.comp
          (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp measurable_snd))
    exact hcell_m (measurableSet_singleton q)
  have hout_meas : ∀ r : Fin m → ℤ, MeasurableSet (outputCube j r) := by
    intro r
    have hout_m : Measurable (outputCell (m := m) j) := by
      unfold outputCell
      refine Measurable.of_eval fun i ↦ ?_
      exact Int.measurable_floor.comp (measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable)
    exact hout_m (measurableSet_singleton r)
  have hPA_cont : Continuous (PA A) := by
    unfold PA
    exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
  -- Partition `Z k m` into countable disjoint dyadic cubes `cube j q`.
  have hdisj_cube : Pairwise (Disjoint on fun q : (Fin k → ℤ) × (Fin m → ℤ) ↦ cube j q) := by
    intro q₁ q₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    exact hne (hx1.symm.trans hx2)
  have hunion_cube : (⋃ q : (Fin k → ℤ) × (Fin m → ℤ), cube j q) = univ := by
    ext x; simp [cube]
  have hdisj_out : Pairwise (Disjoint on fun r : Fin m → ℤ ↦ outputCube j r) := by
    intro r₁ r₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    exact hne (hy1.symm.trans hy2)
  have hunion_out : (⋃ r : Fin m → ℤ, outputCube j r) = univ := by
    ext y; simp [outputCube]
  -- Rewrite LHS as sum over spatial cubes `q` and output cubes `r`.
  have hlhs : ∫⁻ x, μ' (cube j (cell j x)) * ν'_A (outputCube j (outputCell j (PA A x))) /
      σ_A (cube j (cell j x)) ∂σ'_A =
      ∑' q : (Fin k → ℤ) × (Fin m → ℤ),
        ∫⁻ x in cube j q, μ' (cube j q) * ν'_A (outputCube j (outputCell j (PA A x))) /
          σ_A (cube j q) ∂σ'_A := by
    rw [← setLIntegral_univ, ← hunion_cube, lintegral_iUnion hcell_meas hdisj_cube]
    congr 1; ext q
    refine setLIntegral_congr_fun (hcell_meas q) fun x hx ↦ ?_
    have hxq : cell j x = q := hx
    rw [hxq]
  -- On each `cube j q`, bound the integral by `μ' (cube j q) * ∑'_{r meets PA A '' cube j q} ν'_A (outputCube j r)`.
  have hterm : ∀ q : (Fin k → ℤ) × (Fin m → ℤ),
      c * ∫⁻ x in cube j q, μ' (cube j q) * ν'_A (outputCube j (outputCell j (PA A x))) /
          σ_A (cube j q) ∂σ'_A ≤
        ∫⁻ x' in cube j q, ∫⁻ y, K (PA A x' - y) ∂ν'_A ∂μ' := by
    intro q
    by_cases hσ0 : σ'_A (cube j q) = 0
    · rw [setLIntegral_measure_zero (cube j q) _ hσ0, mul_zero]; exact zero_le
    -- Partition `cube j q` further by `r = outputCell j (PA A x)`.
    let slice : (Fin m → ℤ) → Set (Z k m) := fun r ↦ cube j q ∩ PA A ⁻¹' outputCube j r
    have hslice_meas : ∀ r, MeasurableSet (slice r) := fun r ↦
      (hcell_meas q).inter (hPA_cont.measurable (hout_meas r))
    have hslice_disj : Pairwise (Disjoint on slice) := by
      intro r₁ r₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
    have hslice_union : (⋃ r, slice r) = cube j q := by
      ext x; simp [slice, outputCube]
    -- On each `slice r`, if nonempty, every `x' ∈ cube j q` and `y ∈ outputCube j r` satisfy `c ≤ K (PA A x' - y)`.
    have hslice_lb : ∀ r : Fin m → ℤ, (slice r).Nonempty →
        ∀ x' ∈ cube j q, ∀ y ∈ outputCube j r, c ≤ K (PA A x' - y) := by
      rintro r ⟨x₀, hx₀q, hx₀r⟩ x' hx'q y hyr
      apply hK_lb
      exact dyadic_cube_PA_dist_le hb hA j (hx'q.trans hx₀q.symm) (hyr.trans hx₀r.symm)
    -- Bound the `x` integral on `cube j q`.
    have h1 : ∫⁻ x in cube j q, μ' (cube j q) * ν'_A (outputCube j (outputCell j (PA A x))) /
        σ_A (cube j q) ∂σ'_A =
        ∑' r : Fin m → ℤ, (μ' (cube j q) * ν'_A (outputCube j r) / σ_A (cube j q)) * σ'_A (slice r) := by
      nth_rw 1 [← hslice_union]
      rw [lintegral_iUnion hslice_meas hslice_disj]
      congr 1; ext r
      have hcongr : ∫⁻ x in slice r, μ' (cube j q) * ν'_A (outputCube j (outputCell j (PA A x))) /
          σ_A (cube j q) ∂σ'_A =
          ∫⁻ _x in slice r, μ' (cube j q) * ν'_A (outputCube j r) / σ_A (cube j q) ∂σ'_A := by
        refine setLIntegral_congr_fun (hslice_meas r) fun x hx ↦ ?_
        have hxr : outputCell j (PA A x) = r := hx.2
        rw [hxr]
      rw [hcongr, setLIntegral_const]
    -- For each `r`, `(σ'_A (slice r) / σ_A (cube j q)) ≤ 1` when `slice r` is nonempty, and `0` when empty!
    have h2 : ∑' r : Fin m → ℤ,
        c * ((μ' (cube j q) * ν'_A (outputCube j r) / σ_A (cube j q)) * σ'_A (slice r)) ≤
        ∑' r : Fin m → ℤ,
          ∫⁻ x' in cube j q, ∫⁻ y in outputCube j r, K (PA A x' - y) ∂ν'_A ∂μ' := by
      refine ENNReal.tsum_le_tsum fun r ↦ ?_
      by_cases hne : (slice r).Nonempty
      · have hratio : (μ' (cube j q) * ν'_A (outputCube j r) / σ_A (cube j q)) * σ'_A (slice r) ≤
            μ' (cube j q) * ν'_A (outputCube j r) := by
          have hsub : σ'_A (slice r) ≤ σ_A (cube j q) :=
            (measure_mono Set.inter_subset_left).trans (hle (cube j q))
          have hdiv_le : σ'_A (slice r) / σ_A (cube j q) ≤ 1 := by
            by_cases htop : σ_A (cube j q) = ⊤
            · rw [htop, ENNReal.div_top]; exact zero_le
            · by_cases hzero : σ_A (cube j q) = 0
              · have : σ'_A (slice r) = 0 := le_antisymm (hsub.trans hzero.le) zero_le
                rw [this, ENNReal.zero_div]; exact zero_le
              · exact (ENNReal.div_le_iff_le_mul (Or.inl hzero) (Or.inl htop)).mpr (by simpa using hsub)
          calc (μ' (cube j q) * ν'_A (outputCube j r) / σ_A (cube j q)) * σ'_A (slice r)
              = (μ' (cube j q) * ν'_A (outputCube j r)) * (σ'_A (slice r) / σ_A (cube j q)) := by
                rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
            _ ≤ (μ' (cube j q) * ν'_A (outputCube j r)) * 1 := by gcongr
            _ = μ' (cube j q) * ν'_A (outputCube j r) := mul_one _
        calc c * ((μ' (cube j q) * ν'_A (outputCube j r) / σ_A (cube j q)) * σ'_A (slice r))
            ≤ c * (μ' (cube j q) * ν'_A (outputCube j r)) := by gcongr
          _ = ∫⁻ _x' in cube j q, ∫⁻ _y in outputCube j r, c ∂ν'_A ∂μ' := by
              rw [setLIntegral_const, setLIntegral_const]; ring
          _ ≤ ∫⁻ x' in cube j q, ∫⁻ y in outputCube j r, K (PA A x' - y) ∂ν'_A ∂μ' := by
              refine setLIntegral_mono' (hcell_meas q) fun x' hx' ↦ ?_
              refine setLIntegral_mono' (hout_meas r) fun y hy ↦ ?_
              exact hslice_lb r hne x' hx' y hy
      · have hemp : slice r = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        rw [hemp, measure_empty, mul_zero, mul_zero]; exact zero_le
    rw [h1, ← ENNReal.tsum_mul_left]
    refine h2.trans ?_
    have hm_pair : Measurable (fun p : Z k m × E m ↦ K (PA A p.1 - p.2)) :=
      hK_meas.comp ((hPA_cont.measurable.comp measurable_fst).sub measurable_snd)
    rw [← lintegral_tsum (fun r ↦ (hm_pair.lintegral_prod_right' (ν := ν'_A.restrict (outputCube j r))).aemeasurable)]
    refine setLIntegral_mono_ae' (hcell_meas q) (Filter.Eventually.of_forall fun x' _ ↦ ?_)
    rw [← setLIntegral_univ, ← hunion_out, lintegral_iUnion hout_meas hdisj_out]
  rw [hlhs, ← ENNReal.tsum_mul_left]
  calc ∑' q, c * ∫⁻ x in cube j q, μ' (cube j q) * ν'_A (outputCube j (outputCell j (PA A x))) /
        σ_A (cube j q) ∂σ'_A
      ≤ ∑' q, ∫⁻ x' in cube j q, ∫⁻ y, K (PA A x' - y) ∂ν'_A ∂μ' := ENNReal.tsum_le_tsum hterm
    _ = ∫⁻ x' in ⋃ q, cube j q, ∫⁻ y, K (PA A x' - y) ∂ν'_A ∂μ' :=
        (lintegral_iUnion hcell_meas hdisj_cube _).symm
    _ = ∫⁻ x', ∫⁻ y, K (PA A x' - y) ∂ν'_A ∂μ' := by rw [hunion_cube, setLIntegral_univ]

/-- **Lemma 2.3b (Line integral lower bound to dense level set).**
If `f : ℝ → ℝ` is measurable on `[0, 1]` with `|f s| ≤ M` everywhere and
`M * α ≤ ∫ s in Icc 0 1, |f s| ∂volume` (`M > 0`, `0 < α ≤ 1`), then
`ENNReal.ofReal (α / 2) ≤ volume ({s ∈ Icc (0 : ℝ) 1 | M * α / 2 ≤ |f s|})`. -/
theorem line_integral_dense_level_set {f : ℝ → ℝ} (hf : Measurable f) {M α : ℝ}
    (hM : 0 < M) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsup : ∀ s ∈ Icc (0 : ℝ) 1, |f s| ≤ M)
    (hint : M * α ≤ ∫ s in Icc (0 : ℝ) 1, |f s| ∂volume) :
    ENNReal.ofReal (α / 2) ≤ volume {s ∈ Icc (0 : ℝ) 1 | M * α / 2 ≤ |f s|} := by
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | M * α / 2 ≤ |f s|}
  let T : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | |f s| < M * α / 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.inter (measurableSet_le measurable_const hf.abs)
  have hT_meas : MeasurableSet T :=
    measurableSet_Icc.inter (measurableSet_lt hf.abs measurable_const)
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]; intro s hs ht; linarith [hs.2, ht.2]
  have hunion : S ∪ T = Icc (0 : ℝ) 1 := by
    ext s; simp only [S, T, mem_union, mem_setOf_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases le_or_gt (M * α / 2) |f s| with hge | hlt
      · exact Or.inl ⟨h, hge⟩
      · exact Or.inr ⟨h, hlt⟩
  have hint_Icc : IntegrableOn (fun s ↦ |f s|) (Icc (0 : ℝ) 1) volume := by
    refine IntegrableOn.mono_set (t := Icc 0 1) ?_ Subset.rfl
    have hbdd : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖|f s|‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_abs]
      exact hsup s hs
    exact Integrable.of_bound hf.abs.aestronglyMeasurable M hbdd
  have hsplit : ∫ s in Icc (0 : ℝ) 1, |f s| ∂volume =
      (∫ s in S, |f s| ∂volume) + (∫ s in T, |f s| ∂volume) := by
    rw [← hunion, setIntegral_union hdisj hT_meas
      (hint_Icc.mono_set (by rw [← hunion]; exact subset_union_left))
      (hint_Icc.mono_set (by rw [← hunion]; exact subset_union_right))]
  have hS_fin : volume S < ⊤ :=
    (measure_mono (fun _ h ↦ h.1 : S ⊆ Icc 0 1)).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hT_le : ∫ s in T, |f s| ∂volume ≤ M * α / 2 := by
    have h1 : ∫ s in T, |f s| ∂volume ≤ ∫ _s in T, (M * α / 2) ∂volume := by
      refine setIntegral_mono_on (hint_Icc.mono_set fun _ h ↦ h.1)
        (integrableOn_const (by
          refine ((measure_mono (fun _ h ↦ h.1 : T ⊆ Icc 0 1)).trans_lt ?_).ne
          rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
        hT_meas (fun s hs ↦ hs.2.le)
    rw [setIntegral_const, smul_eq_mul] at h1
    have hvolT : volume.real T ≤ 1 := by
      have hle : volume T ≤ volume (Icc (0 : ℝ) 1) := measure_mono fun _ h ↦ h.1
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hle
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    nlinarith [show 0 ≤ M * α / 2 by positivity]
  have hS_le : ∫ s in S, |f s| ∂volume ≤ volume.real S * M := by
    have h1 : ∫ s in S, |f s| ∂volume ≤ ∫ _s in S, M ∂volume :=
      setIntegral_mono_on (hint_Icc.mono_set fun _ h ↦ h.1)
        (integrableOn_const hS_fin.ne) hS_meas (fun s hs ↦ hsup s hs.1)
    rwa [setIntegral_const, smul_eq_mul] at h1
  have hreal : α / 2 ≤ volume.real S := by
    nlinarith
  rw [← ENNReal.ofReal_toReal hS_fin.ne]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Lemma 2.3c (Gradient thickening to dense level set).**
If `h : E 3 → ℝ` is `L`-Lipschitz (`|h w - h u| ≤ L * ‖w - u‖`), `|h u| ≥ c₀ * M * t^κ`,
and `‖w - u‖ ≤ δ` with `L * δ ≤ (c₀ / 2) * M * t^κ`, then `|h w| ≥ (c₀ / 2) * M * t^κ`. -/
theorem gradient_thickening_lower {h : E 3 → ℝ} {L c₀ M t κ δ : ℝ}
    (hlip : ∀ w u : E 3, |h w - h u| ≤ L * ‖w - u‖)
    {u w : E 3} (hu : c₀ * M * t ^ κ ≤ |h u|) (hwu : ‖w - u‖ ≤ δ)
    (hL : 0 ≤ L) (hδ : L * δ ≤ (c₀ / 2) * M * t ^ κ) :
    (c₀ / 2) * M * t ^ κ ≤ |h w| := by
  have hdiff : |h u| - |h w| ≤ |h w - h u| := by
    have h1 := abs_sub_abs_le_abs_sub (h u) (h w)
    rw [abs_sub_comm] at h1
    exact h1
  have h2 : |h w - h u| ≤ L * δ := (hlip w u).trans (mul_le_mul_of_nonneg_left hwu hL)
  linarith

end SingletonRect.MatchHelpers
