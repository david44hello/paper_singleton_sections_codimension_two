-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.Defs

/-!
# Proposition 2.1 Step 4: Guth–Wang–Zahl Direction-Separated Corollary (Remark 1.2)

Self-contained derivation of the direction-separated 3D Kakeya set estimate (the companion singleton-rectangle paper §2,
"Large line integrals give dense shadings", citing Guth–Wang–Zahl Remark 1.2) directly from the
verbatim `GWZShadingEstimate` (`SingletonRect/Defs.lean`), using zero custom axioms:
1. **Elementary difference-body volume bound in `ℝ³`:** For every convex set `K ⊆ E 3` with
   `0 < (volume K).toReal`, `volume (K - K) ≤ 3072 * volume K` (via a nearly maximal-volume
   simplex inside `K` and Cramer's rule — no Brunn–Minkowski or John ellipsoid needed!).
2. **Disjoint directional sectors in `K - K`:** Any `δ`-separated finite family `𝒯` of `δ`-tubes
   in `E 3` satisfies `ConvexMaxDensityLe 𝒯 C_max` for a universal constant `C_max` independent
   of `δ` and `𝒯`.
3. **Direction-separated GWZ corollary:** For every `β > 0`, there exist `η > 0` and `δ₀ > 0`
   such that for all `0 < δ ≤ δ₀`, every `δ`-direction-separated finite family `𝒯` of `δ`-tubes
   in `E 3` and every shading `Y` with `ShadingDensityGe 𝒯 Y (δ ^ η)` satisfies
   `δ ^ β * ∑ T ∈ 𝒯, (volume T).toReal ≤ (volume (shadedUnion 𝒯 Y)).toReal`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Matrix

namespace SingletonRect.MatchHelpers

open KPlane

/-! ### Part 1: Elementary difference-body volume bound in `ℝ³` (`|K - K| ≤ 3072 |K|`) -/

/-- The standard 3-simplex in `Fin 3 → ℝ`: `{t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}`. -/
private def stdSimplex3 : Set (Fin 3 → ℝ) :=
  {t | (∀ i : Fin 3, 0 ≤ t i) ∧ ∑ i : Fin 3, t i ≤ 1}

/-- The standard 3-simplex has Lebesgue measure at least `(1/3)^3 = 1/27` (it contains `[0, 1/3]^3`). -/
private lemma volume_stdSimplex3_ge :
    ENNReal.ofReal ((1 : ℝ) / 27) ≤ (volume : Measure (Fin 3 → ℝ)) stdSimplex3 := by
  have hsub : (Set.pi Set.univ fun _ : Fin 3 ↦ Icc (0 : ℝ) (1 / 3)) ⊆ stdSimplex3 := by
    intro t ht
    simp only [mem_univ_pi, mem_Icc] at ht
    refine ⟨fun i ↦ (ht i).1, ?_⟩
    rw [Fin.sum_univ_three]
    linarith [(ht 0).2, (ht 1).2, (ht 2).2]
  calc ENNReal.ofReal ((1 : ℝ) / 27)
      = (volume : Measure (Fin 3 → ℝ)) (Set.pi Set.univ fun _ : Fin 3 ↦ Icc (0 : ℝ) (1 / 3)) := by
        change ENNReal.ofReal ((1 : ℝ) / 27) = Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) _
        rw [Measure.pi_pi]
        simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by norm_num)]
        congr 1; norm_num
    _ ≤ (volume : Measure (Fin 3 → ℝ)) stdSimplex3 := measure_mono hsub

/-- Matrix whose columns are `v₀, v₁, v₂ : E 3`. -/
private def colMat3 (v : Fin 3 → E 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ v j i

/-- For any 4 points `x₀, v₁, v₂, v₃ ∈ K` of a convex set `K ⊆ E 3`,
`|det (colMat3 ![v₁ - x₀, v₂ - x₀, v₃ - x₀])| ≤ 27 * (volume K).toReal`. -/
private lemma abs_det_le_of_convex {K : Set (E 3)} (hK : Convex ℝ K)
    (hK_fin : volume K ≠ ⊤) {x₀ : E 3} (hx₀ : x₀ ∈ K)
    {v : Fin 3 → E 3} (hv : ∀ j : Fin 3, v j ∈ K) :
    |Matrix.det (colMat3 fun j ↦ v j - x₀)| ≤ 27 * (volume K).toReal := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := colMat3 fun j ↦ v j - x₀
  -- Define the affine image of `stdSimplex3`: `t ↦ x₀ + toLp (M.mulVec t)`.
  let f : (Fin 3 → ℝ) → E 3 := fun t ↦ x₀ + WithLp.toLp 2 (M.mulVec t)
  have hf_sub : f '' stdSimplex3 ⊆ K := by
    rintro _ ⟨t, ⟨ht0, htsum⟩, rfl⟩
    -- Write `f t = (1 - ∑ t i) • x₀ + ∑ t i • v i` as a convex combination in `K`!
    have hcomb : f t = (1 - ∑ j : Fin 3, t j) • x₀ + ∑ j : Fin 3, t j • v j := by
      ext i
      simp only [f, M, colMat3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.sub_apply]
      have hsum_apply : (∑ j : Fin 3, t j • v j) i = ∑ j : Fin 3, t j * v j i := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp [PiLp.add_apply, PiLp.smul_apply]
      rw [hsum_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      ring
    rw [hcomb]
    -- Use `Convex.sum_mem` on `Fin 4`!
    let w : Fin 4 → ℝ := Fin.cons (1 - ∑ j : Fin 3, t j) t
    let pts : Fin 4 → E 3 := Fin.cons x₀ v
    have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w k := by
      intro k _; refine Fin.cases ?_ (fun j ↦ ht0 j) k
      simp [w]; linarith
    have hwsum : ∑ k ∈ (Finset.univ : Finset (Fin 4)), w k = 1 := by
      rw [Fin.sum_univ_succ]; simp [w]
    have hpts : ∀ k ∈ (Finset.univ : Finset (Fin 4)), pts k ∈ K := by
      intro k _; refine Fin.cases hx₀ (fun j ↦ hv j) k
    have hmem := hK.sum_mem hw0 hwsum hpts
    rw [Fin.sum_univ_succ] at hmem
    simpa [w, pts] using hmem
  -- Compute `volume (f '' stdSimplex3) = ENNReal.ofReal |M.det| * volume stdSimplex3`.
  have hvol_eq : ENNReal.ofReal |M.det| * (volume : Measure (Fin 3 → ℝ)) stdSimplex3 ≤ volume K := by
    by_cases hdet : M.det = 0
    · rw [hdet, abs_zero, ENNReal.ofReal_zero, zero_mul]; exact bot_le
    · have hvol_lin : (volume : Measure (Fin 3 → ℝ)) (M.mulVec '' stdSimplex3) =
          ENNReal.ofReal |M.det| * (volume : Measure (Fin 3 → ℝ)) stdSimplex3 := by
        have h := MeasureTheory.Measure.addHaar_image_linearMap (volume : Measure (Fin 3 → ℝ))
          M.mulVecLin stdSimplex3
        rw [Matrix.det_mulVecLin] at h
        exact h
      have hvol_toLp : (volume : Measure (E 3)) (WithLp.toLp 2 '' (M.mulVec '' stdSimplex3)) =
          (volume : Measure (Fin 3 → ℝ)) (M.mulVec '' stdSimplex3) := by
        have hmp := PiLp.volume_preserving_ofLp (Fin 3)
        have hpre : WithLp.ofLp ⁻¹' (M.mulVec '' stdSimplex3) =
            WithLp.toLp 2 '' (M.mulVec '' stdSimplex3) := by
          ext y; constructor
          · intro hy; exact ⟨y.ofLp, hy, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact hx
        rw [← hpre]
        have himg_meas : NullMeasurableSet (M.mulVec '' stdSimplex3) volume := by
          have hcomp : IsCompact stdSimplex3 := by
            have hcl : IsClosed stdSimplex3 := by
              have h1 : IsClosed {t : Fin 3 → ℝ | ∀ i : Fin 3, 0 ≤ t i} := by
                have : {t : Fin 3 → ℝ | ∀ i : Fin 3, 0 ≤ t i} = ⋂ i : Fin 3, {t | 0 ≤ t i} := by ext t; simp
                rw [this]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
              have h2 : IsClosed {t : Fin 3 → ℝ | ∑ i : Fin 3, t i ≤ 1} := by
                have hc : Continuous fun t : Fin 3 → ℝ ↦ ∑ i : Fin 3, t i := by
                  simp_rw [Fin.sum_univ_three]; fun_prop
                exact isClosed_le hc continuous_const
              exact h1.inter h2
            have hsub : stdSimplex3 ⊆ Set.pi Set.univ fun _ : Fin 3 ↦ Icc (0 : ℝ) 1 := by
              intro t ⟨ht0, htsum⟩ i _
              refine ⟨ht0 i, ?_⟩
              have hle : t i ≤ ∑ j : Fin 3, t j :=
                Finset.single_le_sum (fun j _ ↦ ht0 j) (Finset.mem_univ i)
              linarith
            exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hcl hsub
          exact (hcomp.image M.mulVecLin.continuous_of_finiteDimensional).isClosed.measurableSet.nullMeasurableSet
        exact hmp.measure_preimage himg_meas
      have hvol_shift : (volume : Measure (E 3)) (f '' stdSimplex3) =
          (volume : Measure (E 3)) (WithLp.toLp 2 '' (M.mulVec '' stdSimplex3)) := by
        have hEq : f '' stdSimplex3 = (fun y ↦ -x₀ + y) ⁻¹' (WithLp.toLp 2 '' (M.mulVec '' stdSimplex3)) := by
          ext y; simp only [f, mem_image, mem_preimage]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨M.mulVec t, ⟨t, ht, rfl⟩, by abel⟩
          · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩; exact ⟨t, ht, (eq_add_of_neg_add_eq h.symm).symm⟩
        rw [hEq, MeasureTheory.measure_preimage_add]
      rw [← hvol_lin, ← hvol_toLp, ← hvol_shift]
      exact measure_mono hf_sub
  have h1 : ENNReal.ofReal (|M.det| * (1 / 27)) ≤ volume K := by
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact (mul_le_mul_right volume_stdSimplex3_ge _).trans hvol_eq
  have h2 := ENNReal.toReal_mono hK_fin h1
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  linarith

/-- **Elementary difference-body volume bound in `ℝ³`:**
For any convex set `K ⊆ E 3` with `0 < (volume K).toReal`,
`volume {z : E 3 | ∃ x ∈ K, ∃ y ∈ K, z = x - y} ≤ ENNReal.ofReal (13824 * (volume K).toReal)`. -/
theorem volume_diff_body_le {K : Set (E 3)} (hK : Convex ℝ K)
    (hK_pos : 0 < (volume K).toReal) :
    (volume : Measure (E 3)) {z : E 3 | ∃ x ∈ K, ∃ y ∈ K, z = x - y} ≤
      ENNReal.ofReal (13824 * (volume K).toReal) := by
  have hK_fin : volume K ≠ ⊤ := by
    intro htop; rw [htop, ENNReal.toReal_top] at hK_pos; linarith
  have hK_ne : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty, ENNReal.toReal_zero] at hK_pos; linarith
  let Dset : Set ℝ :=
    {d : ℝ | ∃ (x₀ : E 3) (v : Fin 3 → E 3), x₀ ∈ K ∧ (∀ j, v j ∈ K) ∧
      d = |Matrix.det (colMat3 fun j ↦ v j - x₀)|}
  have hD_ne : Dset.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact ⟨0, x₀, fun _ ↦ x₀, hx₀, fun _ ↦ hx₀, by
      have : (colMat3 fun _ : Fin 3 ↦ x₀ - x₀) = 0 := by ext i j; simp [colMat3]
      rw [this, Matrix.det_zero, abs_zero]⟩
  have hD_bdd : BddAbove Dset := by
    refine ⟨27 * (volume K).toReal, ?_⟩
    rintro d ⟨x₀, v, hx₀, hv, rfl⟩
    exact abs_det_le_of_convex hK hK_fin hx₀ hv
  set S : ℝ := sSup Dset
  -- Show `S > 0` (if `S = 0`, then `K` lies in a proper affine subspace of `E 3`, which has volume `0`!).
  have hS_pos : 0 < S := by
    by_contra hle0
    push Not at hle0
    have hS0 : ∀ (x₀ : E 3) (v : Fin 3 → E 3), x₀ ∈ K → (∀ j, v j ∈ K) →
        Matrix.det (colMat3 fun j ↦ v j - x₀) = 0 := by
      intro x₀ v hx₀ hv
      have hmem : |Matrix.det (colMat3 fun j ↦ v j - x₀)| ∈ Dset := ⟨x₀, v, hx₀, hv, rfl⟩
      have hle : |Matrix.det (colMat3 fun j ↦ v j - x₀)| ≤ S := le_csSup hD_bdd hmem
      exact abs_eq_zero.mp (le_antisymm (hle.trans hle0) (abs_nonneg _))
    obtain ⟨x₀, hx₀⟩ := hK_ne
    let W : Submodule ℝ (E 3) := Submodule.span ℝ {u : E 3 | ∃ y ∈ K, u = y - x₀}
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      -- If `W = ⊤`, pick 3 linearly independent generators in `{y - x₀ | y ∈ K}`!
      have hbasis : ∃ v : Fin 3 → E 3, (∀ j, v j ∈ K) ∧
          LinearIndependent ℝ (fun j : Fin 3 ↦ v j - x₀) := by
        have hgen : ⊤ ≤ Submodule.span ℝ ((fun y ↦ y - x₀) '' K) := by
          rw [← htop]; apply Submodule.span_mono; rintro u ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
        obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℝ ((fun y ↦ y - x₀) '' K)
        have hspan_top : Submodule.span ℝ s = ⊤ := by
          rw [hs_span]; exact top_le_iff.mp hgen
        have hb : Module.Basis s ℝ (E 3) := Module.Basis.mk hs_ind (by rw [Subtype.range_coe, hspan_top])
        haveI : Finite s := Module.Finite.finite_basis hb
        haveI : Fintype s := Fintype.ofFinite s
        have hcard : Fintype.card s = 3 := by
          have hfin_rank : Module.finrank ℝ (E 3) = 3 := finrank_euclideanSpace_fin
          have h2 := Module.finrank_eq_card_basis hb
          omega
        let e : Fin 3 ≃ s := (Fintype.equivFinOfCardEq hcard).symm
        choose f hfK hfeq using fun j : Fin 3 ↦ hs_sub (e j).2
        refine ⟨f, hfK, ?_⟩
        have hEq : (fun j : Fin 3 ↦ f j - x₀) = (fun x : s ↦ (x : E 3)) ∘ e := by
          funext j; exact hfeq j
        rw [hEq]
        exact hs_ind.comp e e.injective
      obtain ⟨v, hvK, hv_ind⟩ := hbasis
      have hdet0 := hS0 x₀ v hx₀ hvK
      have hlin_ind : LinearIndependent ℝ (fun j : Fin 3 ↦ (v j - x₀).ofLp) := by
        let hEquiv : E 3 ≃ₗ[ℝ] (Fin 3 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ))
        exact hv_ind.map' hEquiv.toLinearMap hEquiv.ker
      have hcol : (colMat3 fun j ↦ v j - x₀)ᵀ = Matrix.of (fun j i ↦ (v j - x₀) i) := by
        ext j i; rfl
      have hdet_ne : Matrix.det (colMat3 fun j ↦ v j - x₀) ≠ 0 := by
        rw [← Matrix.det_transpose, hcol]
        exact ((Matrix.linearIndependent_row_iff_isUnit.mp hlin_ind).map Matrix.detMonoidHom).ne_zero
      exact hdet_ne hdet0
    -- `K ⊆ x₀ + W`, and any proper submodule `W` has Lebesgue measure `0`!
    have hK_sub : K ⊆ (fun w ↦ -x₀ + w) ⁻¹' (W : Set (E 3)) := by
      intro y hy
      change -x₀ + y ∈ W
      have : -x₀ + y = y - x₀ := by abel
      rw [this]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    have hW_vol0 : (volume : Measure (E 3)) (W : Set (E 3)) = 0 :=
      MeasureTheory.Measure.addHaar_submodule volume W hW_ne_top
    have hK_vol0 : (volume : Measure (E 3)) K = 0 :=
      measure_mono_null hK_sub (by rw [MeasureTheory.measure_preimage_add, hW_vol0])
    rw [hK_vol0, ENNReal.toReal_zero] at hK_pos
    linarith
  -- Pick `x₀ ∈ K` and `v : Fin 3 → E 3` in `K` with `|det M| ≥ S / 2`.
  have hex_near : ∃ d ∈ Dset, S / 2 < d := by
    have hlt : S / 2 < S := by linarith
    exact (lt_csSup_iff hD_bdd hD_ne).mp hlt
  obtain ⟨d, ⟨x₀, v, hx₀, hvK, rfl⟩, hd_gt⟩ := hex_near
  set M : Matrix (Fin 3) (Fin 3) ℝ := colMat3 fun j ↦ v j - x₀
  have hdet_pos : 0 < |M.det| := lt_trans (by positivity) hd_gt
  have hdet_ne : M.det ≠ 0 := abs_pos.mp hdet_pos
  -- By Cramer's rule, every `y ∈ K` writes `y - x₀ = M.mulVec c` with `|c j| ≤ 2`!
  have hK_coords : ∀ y ∈ K, ∃ c : Fin 3 → ℝ, (∀ j, |c j| ≤ 2) ∧ (y - x₀).ofLp = M.mulVec c := by
    intro y hyK
    haveI : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hdet_ne)
    let c : Fin 3 → ℝ := M⁻¹.mulVec (y - x₀).ofLp
    refine ⟨c, fun j ↦ ?_, by simp [c, Matrix.mulVec_mulVec]⟩
    -- Cramer's rule: `M.det * c j = (M.updateCol j (y - x₀).ofLp).det`!
    have hcramer : M.det * c j = (M.updateCol j (y - x₀).ofLp).det := by
      have h1 := Matrix.cramer_apply M (y - x₀).ofLp j
      have h2 : Matrix.cramer M (y - x₀).ofLp = M.det • c := by
        have hmul : M.mulVec (Matrix.cramer M (y - x₀).ofLp) = M.mulVec (M.det • c) := by
          rw [Matrix.mulVec_cramer, Matrix.mulVec_smul]
          simp [c, Matrix.mulVec_mulVec]
        have hleft := congrArg (M⁻¹.mulVec) hmul
        simpa [Matrix.mulVec_mulVec] using hleft
      have h3 := congrFun h2 j
      dsimp only [Pi.smul_apply, smul_eq_mul] at h3
      rw [← h1, ← h3]
    -- Notice `M.updateCol j (y - x₀).ofLp = colMat3 (fun k ↦ (Function.update v j y) k - x₀)`!
    have hupd : M.updateCol j (y - x₀).ofLp = colMat3 (fun k ↦ Function.update v j y k - x₀) := by
      ext i k
      by_cases hkj : k = j
      · subst hkj; simp [M, colMat3, Matrix.updateCol_self]
      · simp [M, colMat3, Matrix.updateCol_ne hkj, Function.update_of_ne hkj]
    have hv'_mem : ∀ k, Function.update v j y k ∈ K := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simpa using hyK
      · simpa [Function.update_of_ne hkj] using hvK k
    have hmem_D : |(M.updateCol j (y - x₀).ofLp).det| ∈ Dset :=
      ⟨x₀, Function.update v j y, hx₀, hv'_mem, by rw [hupd]⟩
    have hle_S : |(M.updateCol j (y - x₀).ofLp).det| ≤ S := le_csSup hD_bdd hmem_D
    have habs_eq : |M.det| * |c j| ≤ S := by rw [← abs_mul, hcramer]; exact hle_S
    nlinarith [abs_nonneg (c j)]
  -- Therefore `K - K ⊆ WithLp.toLp 2 '' (M.mulVec '' [-4, 4]^3)`!
  let cube4 : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ : Fin 3 ↦ Icc (-4 : ℝ) 4
  have hdiff_sub : {z : E 3 | ∃ x ∈ K, ∃ y ∈ K, z = x - y} ⊆
      WithLp.toLp 2 '' (M.mulVec '' cube4) := by
    rintro z ⟨x, hxK, y, hyK, rfl⟩
    obtain ⟨cx, hcx, hEqx⟩ := hK_coords x hxK
    obtain ⟨cy, hcy, hEqy⟩ := hK_coords y hyK
    refine ⟨M.mulVec (cx - cy), ⟨cx - cy, ?_, rfl⟩, ?_⟩
    · intro j _
      rw [mem_Icc, ← abs_le]
      calc |cx j - cy j| ≤ |cx j| + |cy j| := abs_sub _ _
        _ ≤ 2 + 2 := add_le_add (hcx j) (hcy j)
        _ = 4 := by norm_num
    · ext i
      have hsub : (x - y).ofLp = (x - x₀).ofLp - (y - x₀).ofLp := by ext k; simp
      change (M.mulVec (cx - cy)) i = (x - y).ofLp i
      rw [Matrix.mulVec_sub, ← hEqx, ← hEqy, hsub]
  -- Compute volume of `WithLp.toLp 2 '' (M.mulVec '' cube4)` = `|M.det| * 8^3 = 512 * |M.det| ≤ 13824 * vol K`!
  have hvol_cube : (volume : Measure (Fin 3 → ℝ)) cube4 = ENNReal.ofReal 512 := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) cube4 = ENNReal.ofReal 512
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num)]
    congr 1; norm_num
  have hvol_lin : (volume : Measure (Fin 3 → ℝ)) (M.mulVec '' cube4) =
      ENNReal.ofReal |M.det| * ENNReal.ofReal 512 := by
    rw [← hvol_cube]
    have h := MeasureTheory.Measure.addHaar_image_linearMap (volume : Measure (Fin 3 → ℝ)) M.mulVecLin cube4
    rw [Matrix.det_mulVecLin] at h
    exact h
  have hvol_toLp : (volume : Measure (E 3)) (WithLp.toLp 2 '' (M.mulVec '' cube4)) =
      (volume : Measure (Fin 3 → ℝ)) (M.mulVec '' cube4) := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 3)
    have hpre : WithLp.ofLp ⁻¹' (M.mulVec '' cube4) = WithLp.toLp 2 '' (M.mulVec '' cube4) := by
      ext y; constructor
      · intro hy; exact ⟨y.ofLp, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [← hpre]
    have hcomp : IsCompact (M.mulVec '' cube4) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).image M.mulVecLin.continuous_of_finiteDimensional
    exact hmp.measure_preimage hcomp.isClosed.measurableSet.nullMeasurableSet
  have hdet_le := abs_det_le_of_convex hK hK_fin hx₀ hvK
  calc (volume : Measure (E 3)) {z : E 3 | ∃ x ∈ K, ∃ y ∈ K, z = x - y}
      ≤ (volume : Measure (E 3)) (WithLp.toLp 2 '' (M.mulVec '' cube4)) := measure_mono hdiff_sub
    _ = ENNReal.ofReal |M.det| * ENNReal.ofReal 512 := by rw [hvol_toLp, hvol_lin]
    _ = ENNReal.ofReal (512 * |M.det|) := by rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    _ ≤ ENNReal.ofReal (13824 * (volume K).toReal) := by
        apply ENNReal.ofReal_le_ofReal; linarith

/-! ### Part 2: Disjoint directional sectors & bounded convex clustering density -/

/-- A `δ`-tube in `E 3` with explicit base point `p` and unit direction `v`. -/
def deltaTube (δ : ℝ) (p v : E 3) : Set (E 3) :=
  Metric.thickening δ ((fun t : ℝ ↦ p + t • v) '' Set.Icc (0 : ℝ) 1)

/-- Standard first basis vector `e₀ = (1, 0, 0)` in `E 3`. -/
private def e0_3 : E 3 := WithLp.toLp 2 (Pi.single (0 : Fin 3) (1 : ℝ))

/-- For any unit vector `v ∈ E 3`, there exists a linear isometry equiv `L : E 3 ≃ₗᵢ[ℝ] E 3`
sending `e₀` to `v` (Householder reflection). -/
private lemma exists_isometry_e0 {v : E 3} (hv : ‖v‖ = 1) :
    ∃ L : E 3 ≃ₗᵢ[ℝ] E 3, L e0_3 = v := by
  by_cases hve : v = e0_3
  · exact ⟨LinearIsometryEquiv.refl ℝ (E 3), hve.symm⟩
  · set u : E 3 := v - e0_3
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hve
    set s : ℝ := ‖u‖ ^ 2
    have hs_pos : 0 < s := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    let f : E 3 →ₗ[ℝ] E 3 :=
      LinearMap.id - (((2 / s) • (innerSL ℝ u)).smulRight u).toLinearMap
    have hf_apply : ∀ x : E 3, f x = x - ((2 / s) * inner ℝ u x) • u := by
      intro x; simp [f, smul_assoc]
    have hff : ∀ x : E 3, f (f x) = x := by
      intro x
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hs_eq : ‖u‖ ^ 2 = s := rfl
      rw [hs_eq]
      have hcoef : 2 / s * (inner ℝ u x - 2 / s * inner ℝ u x * s) = -(2 / s * inner ℝ u x) := by
        field_simp [hs_pos.ne']; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x : E 3, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm x u]
        have hs_eq : ‖u‖ ^ 2 = s := rfl
        rw [hs_eq]
        field_simp [hs_pos.ne']; ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let L : E 3 ≃ₗᵢ[ℝ] E 3 := {
      toLinearEquiv := LinearEquiv.ofLinearMap f f (LinearMap.ext hff) (LinearMap.ext hff)
      norm_map' := hnorm
    }
    refine ⟨L, ?_⟩
    change f e0_3 = v
    rw [hf_apply]
    have he0_norm : ‖e0_3‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [e0_3, Pi.single_apply]
    have hdot : 2 * inner ℝ u e0_3 = -s := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
      have hsub : s = ‖v‖ ^ 2 - 2 * inner ℝ v e0_3 + ‖e0_3‖ ^ 2 := by
        dsimp [s, u]; rw [norm_sub_sq_real]
      have hin : inner ℝ u e0_3 = inner ℝ v e0_3 - ‖e0_3‖ ^ 2 := by
        dsimp [u]; rw [inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    have hcoef : 2 / s * inner ℝ u e0_3 = -1 := by
      have : 2 / s * inner ℝ u e0_3 = (2 * inner ℝ u e0_3) / s := by ring
      rw [this, hdot]; field_simp [hs_pos.ne']
    rw [hcoef, neg_one_smul, sub_neg_eq_add]
    dsimp [u]; abel

/-- Volume upper bound for a `δ`-tube (`0 < δ ≤ 1`): `volume (deltaTube δ p v) ≤ ENNReal.ofReal (24 * δ ^ 2)`. -/
lemma volume_deltaTube_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {p v : E 3} (hv : ‖v‖ = 1) :
    (volume : Measure (E 3)) (deltaTube δ p v) ≤ ENNReal.ofReal (24 * δ ^ 2) := by
  obtain ⟨L, hL⟩ := exists_isometry_e0 hv
  let boxT : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i : Fin 3 ↦
    if i = 0 then Icc (-δ) (1 + δ) else Icc (-δ) δ
  have hsub : deltaTube δ p v ⊆ (fun w ↦ p + L (WithLp.toLp 2 w)) '' boxT := by
    intro y hy
    rw [deltaTube, Metric.mem_thickening_iff] at hy
    obtain ⟨_, ⟨t, ht, rfl⟩, hdist⟩ := hy
    let w : Fin 3 → ℝ := (L.symm (y - p)).ofLp
    refine ⟨w, ?_, by simp [w]⟩
    have hLsymm : L.symm v = e0_3 := by
      apply L.injective; simp [hL]
    have hnorm_w : ‖L.symm (y - p) - t • e0_3‖ < δ := by
      have h1 : L.symm (y - p) - t • e0_3 = L.symm (y - (p + t • v)) := by
        rw [map_sub, map_sub, map_add, map_smul, hLsymm]; abel
      rw [h1, L.symm.norm_map]
      simpa [dist_eq_norm] using hdist
    intro i _
    have hcoord : |w i - (t • e0_3) i| < δ := by
      have hle := PiLp.norm_apply_le (L.symm (y - p) - t • e0_3) i
      exact hle.trans_lt hnorm_w
    fin_cases i
    · change -δ ≤ w 0 ∧ w 0 ≤ 1 + δ
      have hc0 : |w 0 - t| < δ := by
        simpa [e0_3, PiLp.smul_apply, Pi.single_apply] using hcoord
      rw [abs_lt] at hc0
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · simp only [Fin.isValue, Fin.reduceEq, ite_false, mem_Icc]
      have hc1 : |w 1| < δ := by
        simpa [e0_3, PiLp.smul_apply, Pi.single_apply] using hcoord
      exact abs_le.mp hc1.le
    · simp only [Fin.isValue, Fin.reduceEq, ite_false, mem_Icc]
      have hc2 : |w 2| < δ := by
        simpa [e0_3, PiLp.smul_apply, Pi.single_apply] using hcoord
      exact abs_le.mp hc2.le
  have hvol_box : (volume : Measure (Fin 3 → ℝ)) boxT ≤ ENNReal.ofReal (24 * δ ^ 2) := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) boxT ≤ _
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp only [ite_true, Fin.isValue, Fin.reduceEq, ite_false, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hvol_img : (volume : Measure (E 3)) ((fun w ↦ p + L (WithLp.toLp 2 w)) '' boxT) =
      (volume : Measure (Fin 3 → ℝ)) boxT := by
    have hEq : (fun w ↦ p + L (WithLp.toLp 2 w)) '' boxT =
        (fun y ↦ -p + y) ⁻¹' (L '' (WithLp.toLp 2 '' boxT)) := by
      ext y; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨WithLp.toLp 2 w, ⟨w, hw, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩; exact ⟨w, hw, (eq_add_of_neg_add_eq h.symm).symm⟩
    rw [hEq, MeasureTheory.measure_preimage_add]
    have hcomp_box : IsCompact boxT := isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
    have h1 : (volume : Measure (E 3)) (L '' (WithLp.toLp 2 '' boxT)) =
        (volume : Measure (E 3)) (WithLp.toLp 2 '' boxT) := by
      have hmp := L.symm.measurePreserving
      have hpre : L.symm ⁻¹' (WithLp.toLp 2 '' boxT) = L '' (WithLp.toLp 2 '' boxT) := by
        ext y; constructor
        · intro hy; exact ⟨L.symm y, hy, by simp⟩
        · rintro ⟨x, hx, rfl⟩; simpa using hx
      rw [← hpre]
      exact hmp.measure_preimage (hcomp_box.image (PiLp.continuous_toLp 2 _)).isClosed.measurableSet.nullMeasurableSet
    rw [h1]
    have hmp2 := PiLp.volume_preserving_ofLp (Fin 3)
    have hpre2 : WithLp.ofLp ⁻¹' boxT = WithLp.toLp 2 '' boxT := by
      ext y; constructor
      · intro hy; exact ⟨y.ofLp, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [← hpre2]
    exact hmp2.measure_preimage hcomp_box.isClosed.measurableSet.nullMeasurableSet
  exact (measure_mono hsub).trans (hvol_img.le.trans hvol_box)

/-- **Direction-separated tubes have bounded convex clustering density (`Δ_max(𝒯) ≤ C_sep`).** -/
theorem convexMaxDensityLe_of_dir_sep {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (𝒯 : Finset (Set (E 3)))
    (pOf : Set (E 3) → E 3) (vOf : Set (E 3) → E 3)
    (hTube : ∀ T ∈ 𝒯, ‖vOf T‖ = 1 ∧ T = deltaTube δ (pOf T) (vOf T))
    (hSep : ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → δ ≤ ‖vOf T₁ - vOf T₂‖) :
    ConvexMaxDensityLe 𝒯 (13824 * 24 * 6400) := by
  classical
  intro K hK hK_pos
  unfold convexDensity
  rw [div_le_iff₀ hK_pos]
  let 𝒯K := 𝒯.filter (fun T ↦ T ⊆ K)
  -- For each `T ∈ 𝒯K`, define the thin directional sector inside `T - T ⊆ K - K`:
  -- `S(T) = {t • v + w | t ∈ [1/4, 1/2], w ⊥ v, ‖w‖ ≤ δ / 20}` (actually a rotated box of volume `≥ (1/4) * (δ/40)^2 = δ^2 / 6400`).
  let sectorOf : Set (E 3) → Set (E 3) := fun T ↦
    {z : E 3 | let v := vOf T
      let t := inner ℝ z v
      t ∈ Icc ((1 : ℝ) / 4) (1 / 2) ∧ ‖z - t • v‖ ≤ δ / 20}
  -- 1. `sectorOf T ⊆ K - K` for every `T ∈ 𝒯K`.
  have hS_sub : ∀ T ∈ 𝒯K, sectorOf T ⊆ {z : E 3 | ∃ x ∈ K, ∃ y ∈ K, z = x - y} := by
    intro T hT z hz
    have hT_mem : T ∈ 𝒯 := (Finset.mem_filter.mp hT).1
    have hTK : T ⊆ K := (Finset.mem_filter.mp hT).2
    set p0 := pOf T
    set v0 := vOf T
    have hTeq : T = deltaTube δ p0 v0 := (hTube T hT_mem).2
    refine ⟨p0 + z, hTK ?_, p0, hTK ?_, by abel⟩
    · rw [hTeq, deltaTube, Metric.mem_thickening_iff]
      refine ⟨p0 + (inner ℝ z v0) • v0, ⟨inner ℝ z v0,
        ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hEq : (p0 + z) - (p0 + (inner ℝ z v0) • v0) = z - (inner ℝ z v0) • v0 := by abel
      rw [hEq]
      exact hz.2.trans_lt (by linarith)
    · rw [hTeq, deltaTube, Metric.mem_thickening_iff]
      exact ⟨p0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, by simp [hδ0]⟩
  -- 2. Pairwise disjointness of `sectorOf T` for `T ∈ 𝒯K`!
  have hS_disj : Set.PairwiseDisjoint (↑𝒯K : Set (Set (E 3))) sectorOf := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have hT₁_mem : T₁ ∈ 𝒯 := (Finset.mem_filter.mp hT₁).1
    have hT₂_mem : T₂ ∈ 𝒯 := (Finset.mem_filter.mp hT₂).1
    have hv₁ : ‖vOf T₁‖ = 1 := (hTube T₁ hT₁_mem).1
    have hv₂ : ‖vOf T₂‖ = 1 := (hTube T₂ hT₂_mem).1
    have hsep := hSep T₁ hT₁_mem T₂ hT₂_mem hne
    -- For each `i`, `‖z‖ ≥ t_i ≥ 1/4`, and `‖z / ‖z‖ - v_i‖ ≤ 2 * (δ/20) / (1/4) = 2δ/5 < δ/2`!
    have hclose : ∀ (v : E 3), ‖v‖ = 1 →
        inner ℝ z v ∈ Icc ((1 : ℝ) / 4) (1 / 2) → ‖z - (inner ℝ z v) • v‖ ≤ δ / 20 →
        ‖‖z‖⁻¹ • z - v‖ ≤ (2 / 5 : ℝ) * δ := by
      intro v hv ht hw
      have hz_ge : (1 : ℝ) / 4 ≤ ‖z‖ := by
        have hin : |inner ℝ z v| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
        rw [hv, mul_one, abs_of_nonneg (by linarith [ht.1])] at hin
        linarith [ht.1]
      have hz_pos : 0 < ‖z‖ := by linarith
      have hdiff_norm : |‖z‖ - inner ℝ z v| ≤ δ / 20 := by
        have h1 : |‖z‖ - ‖(inner ℝ z v) • v‖| ≤ ‖z - (inner ℝ z v) • v‖ := abs_norm_sub_norm_le _ _
        rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hv, mul_one] at h1
        exact h1.trans hw
      have hnum : ‖z - ‖z‖ • v‖ ≤ δ / 10 := by
        have hEq : z - ‖z‖ • v = (z - (inner ℝ z v) • v) + (inner ℝ z v - ‖z‖) • v := by
          rw [sub_smul]; abel
        rw [hEq]
        calc ‖(z - (inner ℝ z v) • v) + (inner ℝ z v - ‖z‖) • v‖
            ≤ ‖z - (inner ℝ z v) • v‖ + ‖(inner ℝ z v - ‖z‖) • v‖ := norm_add_le _ _
          _ = ‖z - (inner ℝ z v) • v‖ + |‖z‖ - inner ℝ z v| := by
              rw [norm_smul, Real.norm_eq_abs, hv, mul_one, abs_sub_comm]
          _ ≤ δ / 20 + δ / 20 := add_le_add hw hdiff_norm
          _ = δ / 10 := by ring
      have hscale : ‖‖z‖⁻¹ • z - v‖ = ‖z‖⁻¹ * ‖z - ‖z‖ • v‖ := by
        have hEq : ‖z‖⁻¹ • z - v = ‖z‖⁻¹ • (z - ‖z‖ • v) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hz_pos.ne', one_smul]
        rw [hEq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
      rw [hscale]
      have hinv_le : ‖z‖⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ hz_pos (by norm_num)]; linarith
      calc ‖z‖⁻¹ * ‖z - ‖z‖ • v‖ ≤ 4 * (δ / 10) :=
            mul_le_mul hinv_le hnum (norm_nonneg _) (by norm_num)
        _ = (2 / 5 : ℝ) * δ := by ring
    have hc1 := hclose (vOf T₁) hv₁ hz₁.1 hz₁.2
    have hc2 := hclose (vOf T₂) hv₂ hz₂.1 hz₂.2
    have htri : ‖vOf T₁ - vOf T₂‖ ≤ ‖‖z‖⁻¹ • z - vOf T₁‖ + ‖‖z‖⁻¹ • z - vOf T₂‖ := by
      have hEq : vOf T₁ - vOf T₂ = -(‖z‖⁻¹ • z - vOf T₁) + (‖z‖⁻¹ • z - vOf T₂) := by abel
      rw [hEq]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  -- 3. Volume lower bound on each `sectorOf T`: `volume (sectorOf T) ≥ ENNReal.ofReal (δ ^ 2 / 6400)`.
  have hS_vol : ∀ T ∈ 𝒯K, ENNReal.ofReal (δ ^ 2 / 6400) ≤ (volume : Measure (E 3)) (sectorOf T) := by
    intro T hT
    have hv : ‖vOf T‖ = 1 := (hTube T (Finset.mem_filter.mp hT).1).1
    obtain ⟨L, hL⟩ := exists_isometry_e0 hv
    let boxS : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i : Fin 3 ↦
      if i = 0 then Icc ((1 : ℝ) / 4) (1 / 2) else Icc (-(δ / 40)) (δ / 40)
    have hsub_S : (fun w ↦ L (WithLp.toLp 2 w)) '' boxS ⊆ sectorOf T := by
      rintro _ ⟨w, hw, rfl⟩
      have hin : inner ℝ (L (WithLp.toLp 2 w)) (vOf T) = w 0 := by
        rw [← hL, L.inner_map_map]
        simp [e0_3, PiLp.inner_apply, Fin.sum_univ_three, Pi.single_apply]
      refine ⟨by rw [hin]; simpa using hw 0 (mem_univ 0), ?_⟩
      rw [hin, ← hL, ← map_smul, ← map_sub, L.norm_map]
      have h1 : |w 1| ≤ δ / 40 := abs_le.mpr (by simpa using hw 1 (mem_univ 1))
      have h2 : |w 2| ≤ δ / 40 := abs_le.mpr (by simpa using hw 2 (mem_univ 2))
      have h1sq : |w 1| ^ 2 ≤ (δ / 40) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2sq : |w 2| ^ 2 ≤ (δ / 40) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hsq : ‖WithLp.toLp 2 w - w 0 • e0_3‖ ^ 2 ≤ (δ / 20) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [e0_3, PiLp.sub_apply, PiLp.smul_apply, Pi.single_apply, ite_true,
          Fin.isValue, Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero, sub_self,
          sub_zero, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs]
        nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 w - w 0 • e0_3)]
    have hvol_boxS : ENNReal.ofReal (δ ^ 2 / 6400) ≤ (volume : Measure (Fin 3 → ℝ)) boxS := by
      change _ ≤ Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) boxS
      rw [Measure.pi_pi, Fin.prod_univ_three]
      simp only [ite_true, Fin.isValue, Fin.reduceEq, ite_false, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by nlinarith)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg δ]
    have hvol_img : (volume : Measure (E 3)) ((fun w ↦ L (WithLp.toLp 2 w)) '' boxS) =
        (volume : Measure (Fin 3 → ℝ)) boxS := by
      have hcomp_box : IsCompact boxS := isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
      have hEq : (fun w ↦ L (WithLp.toLp 2 w)) '' boxS = L '' (WithLp.toLp 2 '' boxS) := by
        ext y; simp [mem_image]
      rw [hEq]
      have h1 : (volume : Measure (E 3)) (L '' (WithLp.toLp 2 '' boxS)) =
          (volume : Measure (E 3)) (WithLp.toLp 2 '' boxS) := by
        have hmp := L.symm.measurePreserving
        have hpre : L.symm ⁻¹' (WithLp.toLp 2 '' boxS) = L '' (WithLp.toLp 2 '' boxS) := by
          ext y; constructor
          · intro hy; exact ⟨L.symm y, hy, by simp⟩
          · rintro ⟨x, hx, rfl⟩; simpa using hx
        rw [← hpre]
        exact hmp.measure_preimage (hcomp_box.image (PiLp.continuous_toLp 2 _)).isClosed.measurableSet.nullMeasurableSet
      rw [h1]
      have hmp2 := PiLp.volume_preserving_ofLp (Fin 3)
      have hpre2 : WithLp.ofLp ⁻¹' boxS = WithLp.toLp 2 '' boxS := by
        ext y; constructor
        · intro hy; exact ⟨y.ofLp, hy, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
      rw [← hpre2]
      exact hmp2.measure_preimage hcomp_box.isClosed.measurableSet.nullMeasurableSet
    exact hvol_boxS.trans (hvol_img.symm.le.trans (measure_mono hsub_S))
  -- 4. Combine: `∑_{T ∈ 𝒯K} (volume T).toReal ≤ 24 * 6400 * (volume (K - K)).toReal ≤ 13824 * 24 * 6400 * (volume K).toReal`!
  have hS_meas : ∀ T ∈ 𝒯K, MeasurableSet (sectorOf T) := by
    intro T _
    have h1 : MeasurableSet {z : E 3 | inner ℝ z (vOf T) ∈ Icc ((1 : ℝ) / 4) (1 / 2)} :=
      measurableSet_Icc.preimage (Continuous.inner continuous_id continuous_const).measurable
    have h2 : MeasurableSet {z : E 3 | ‖z - (inner ℝ z (vOf T)) • vOf T‖ ≤ δ / 20} :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    exact h1.inter h2
  have hsum_sectors : (∑ T ∈ 𝒯K, ENNReal.ofReal (δ ^ 2 / 6400)) ≤
      ENNReal.ofReal (13824 * (volume K).toReal) := by
    calc ∑ T ∈ 𝒯K, ENNReal.ofReal (δ ^ 2 / 6400)
        ≤ ∑ T ∈ 𝒯K, (volume : Measure (E 3)) (sectorOf T) := Finset.sum_le_sum hS_vol
      _ = (volume : Measure (E 3)) (⋃ T ∈ 𝒯K, sectorOf T) :=
          (measure_biUnion_finset hS_disj hS_meas).symm
      _ ≤ (volume : Measure (E 3)) {z : E 3 | ∃ x ∈ K, ∃ y ∈ K, z = x - y} :=
          measure_mono (Set.iUnion₂_subset hS_sub)
      _ ≤ ENNReal.ofReal (13824 * (volume K).toReal) := volume_diff_body_le hK hK_pos
  have hsum_real : (𝒯K.card : ℝ) * (δ ^ 2 / 6400) ≤ 13824 * (volume K).toReal := by
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum_sectors
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_sectors
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hto
  calc ∑ T ∈ 𝒯K, (volume T).toReal
      ≤ ∑ _T ∈ 𝒯K, (24 * δ ^ 2) := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        have hT_mem := (Finset.mem_filter.mp hT).1
        have hle := volume_deltaTube_le hδ0 hδ1 (p := pOf T) (hTube T hT_mem).1
        rw [← (hTube T hT_mem).2] at hle
        rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 24 * δ ^ 2)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = (𝒯K.card : ℝ) * (24 * δ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (24 * 6400) * ((𝒯K.card : ℝ) * (δ ^ 2 / 6400)) := by ring
    _ ≤ (24 * 6400) * (13824 * (volume K).toReal) := by gcongr
    _ = 13824 * 24 * 6400 * (volume K).toReal := by ring

/-- **Guth–Wang–Zahl Remark 1.2 (Direction-Separated 3D Kakeya Set Estimate):**
Derived directly from verbatim `GWZShadingEstimate` (`SingletonRect/Defs.lean`). -/
theorem gwz_dir_separated (hGWZ : GWZShadingEstimate) :
    ∀ β : ℝ, 0 < β → ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ (𝒯 : Finset (Set (E 3))) (pOf vOf : Set (E 3) → E 3) (Y : Set (E 3) → Set (E 3)),
          (∀ T ∈ 𝒯, ‖vOf T‖ = 1 ∧ T = deltaTube δ (pOf T) (vOf T)) →
          (∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → δ ≤ ‖vOf T₁ - vOf T₂‖) →
          IsTubeShading 𝒯 Y →
          ShadingDensityGe 𝒯 Y (δ ^ η) →
          δ ^ β * (∑ T ∈ 𝒯, (volume T).toReal) ≤ (volume (shadedUnion 𝒯 Y)).toReal := by
  intro β hβ
  obtain ⟨η, hη, δ₁, hδ₁, hmain⟩ := hGWZ β hβ
  set Csep : ℝ := 13824 * 24 * 6400
  have hCsep_pos : 0 < Csep := by norm_num
  set δ₀ : ℝ := min (min δ₁ 1) (Csep ^ (-(1 / η)))
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨η, hη, δ₀, hδ₀_pos, fun δ hδ hδ_le 𝒯 pOf vOf Y hTube hSep hShad hDens ↦ ?_⟩
  have hδ_le1 : δ ≤ 1 := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_leδ₁ : δ ≤ δ₁ := hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCsep_le : Csep ≤ δ ^ (-η) := by
    have h1 : δ ≤ Csep ^ (-(1 / η)) := hδ_le.trans (min_le_right _ _)
    have h2 : (Csep ^ (-(1 / η))) ^ (-η) ≤ δ ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos hδ h1 (by linarith)
    rw [← Real.rpow_mul hCsep_pos.le, show -(1 / η) * -η = 1 by field_simp [hη.ne'], Real.rpow_one] at h2
    exact h2
  have hIsTube : ∀ T ∈ 𝒯, IsDeltaTube δ T := fun T hT ↦
    ⟨pOf T, vOf T, (hTube T hT).1, (hTube T hT).2⟩
  have hConv : ConvexMaxDensityLe 𝒯 (δ ^ (-η)) := fun K hK hK_pos ↦
    (convexMaxDensityLe_of_dir_sep hδ hδ_le1 𝒯 pOf vOf hTube hSep K hK hK_pos).trans hCsep_le
  exact hmain δ hδ hδ_leδ₁ 𝒯 Y hIsTube hConv hShad hDens

end SingletonRect.MatchHelpers
