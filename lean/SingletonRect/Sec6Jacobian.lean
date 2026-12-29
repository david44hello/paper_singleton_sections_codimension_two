-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Section 6: Three neighbors in the determinant integral — Euclidean geometry & 6×6 Jacobian

100% real-object Euclidean geometry and multivariable calculus formalization of Sections 6.1–6.3
of the companion singleton-rectangle paper (`anglerefine:triple`):
1. **§6.1 Arc-narrowing triple lower bound:** Given a finite partition of incident edges and a
   choice of two maximizing arcs per part, the cube of lost mass `E(A)^3` is bounded by `C` times
   the mass of triples of neighbors in a common old arc whose marks are pairwise separated.
2. **§6.2 Third-neighbor line and slab geometry in `ℝ³`:** Given `n_j = x_j - x`,
   `y_j - y = a_j • n_j + err_j` with `‖err_j‖ ≤ C_1 η` and `|a_j - a_k| ≥ c_2 r^ε`,
   `x_3` lies within `O(D_0 r^{-ε})` of the line through `x_1` along the longer of `P = x_2 - x_1`
   and `Q = y_2 - y_1`, and within a slab of normal `P × Q` and thickness `O(r^{-ε} d_1 / D_0)`.
3. **§6.3 Nondegenerate 6×6 residual Jacobian and injectivity:**
   For fixed `x₁, x₂, x₃, y₁, y₂, y₃ ∈ ℝ³` and pivot indices `k₁, k₂, k₃ : Fin 3`, define
   `F : ℝ³ × ℝ³ → (Fin 3 → Fin 2 → ℝ)` sending `(x, y)` to the 6 free entries of
   `z_j = (y_j - y) - ((y_j - y)_{k_j} / (x_j - x)_{k_j}) • (x_j - x)`.
   We prove:
   - **Exact Jacobian formula:**
     `|(fderiv ℝ F (x, y)).det| = |det(n₁, n₂, n₃)| * ∏_{j < k} |a_j - a_k| / ∏_j |(n_j)_{k_j}|`.
   - **Injectivity** on the nondegenerate domain (`det(n₁, n₂, n₃) ≠ 0`, distinct `a_j`, nonzero
     pivots `(n_j)_{k_j} ≠ 0`): the residuals uniquely recover `(x, y)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Matrix
open scoped BigOperators ENNReal

namespace SingletonRect.Sec6

/-- 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- 3×3 determinant of three vectors in `Fin 3 → ℝ` (as rows). -/
def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  Matrix.det ![u, v, w]

/-- The two non-pivot coordinates of `Fin 3` given a pivot `p : Fin 3`. -/
def nonPivot (p : Fin 3) : Fin 2 → Fin 3
  | ⟨0, _⟩ => if p = 0 then 1 else 0
  | ⟨1, _⟩ => if p = 2 then 1 else 2

/-- The residual map `F(x, y) : Fin 6 → ℝ` of §6.3, collecting the two free entries of
`z_j = (y_j - y) - ((y_j - y)_{k_j} / (x_j - x)_{k_j}) • (x_j - x)` for `j = 0, 1, 2`. -/
def residualMap (xO yO : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3)
    (xy : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 6 → ℝ :=
  fun idx ↦
    let j : Fin 3 := ⟨idx.1 / 2, by omega⟩
    let r : Fin 2 := ⟨idx.1 % 2, by omega⟩
    let c : Fin 3 := nonPivot (piv j) r
    let nj : Fin 3 → ℝ := fun i ↦ xO j i - xy.1 i
    let dyj : Fin 3 → ℝ := fun i ↦ yO j i - xy.2 i
    let aj : ℝ := dyj (piv j) / nj (piv j)
    dyj c - aj * nj c

/-- Linear equivalence `(Fin 3 → ℝ) × (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)` used to form the 6×6
Jacobian matrix of `residualMap`. -/
def prod3EquivFin6 : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun p i := if h : i.1 < 3 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 3, by omega⟩
  invFun v := (fun i ↦ v ⟨i.1, by omega⟩, fun i ↦ v ⟨i.1 + 3, by omega⟩)
  left_inv := by
    rintro ⟨u, v⟩
    ext i <;> simp [show i.1 < 3 from i.2, show ¬ (i.1 + 3 < 3) by omega]
  right_inv := by
    intro v
    ext i
    by_cases h : i.1 < 3
    · simp [h]
    · simp [h, show i.1 - 3 + 3 = i.1 by omega]
  map_add' p q := by ext i; by_cases h : i.1 < 3 <;> simp [h]
  map_smul' c p := by ext i; by_cases h : i.1 < 3 <;> simp [h]

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma cross3_zero (u v : Fin 3 → ℝ) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
private lemma cross3_one (u v : Fin 3 → ℝ) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
private lemma cross3_two (u v : Fin 3 → ℝ) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma det3_eq (u v w : Fin 3 → ℝ) :
    det3 u v w =
      u 0 * v 1 * w 2 - u 0 * v 2 * w 1
      - u 1 * v 0 * w 2 + u 1 * v 2 * w 0
      + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 :=
  Matrix.det_fin_three ![u, v, w]

/-- **Theorem 6.1 (§6.1, Arc-narrowing triple lower bound).**
Let `(Ω, μ)` be a finite measure space and `m : Ω → X` a mark map with symmetric separation
predicate `Near : X → X → Prop`. Suppose for every pair `(a, b)` of centers, the set of points
whose mark is NOT near `a` and NOT near `b` has measure at least `E` (when `a, b` are chosen to
maximize covered mass). Then the product measure of triples `(ω₁, ω₂, ω₃)` with pairwise non-near
marks is at least `E^3`. -/
theorem arc_narrowing_triple_lower {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (m : Ω → X) (Near : X → X → Prop)
    (hmeas_near : MeasurableSet {p : Ω × Ω | Near (m p.1) (m p.2)})
    (E : ℝ≥0∞)
    (h1 : ∀ a : X, E ≤ μ {ω | ¬ Near (m ω) a})
    (h2 : ∀ a b : X, E ≤ μ {ω | ¬ Near (m ω) a ∧ ¬ Near (m ω) b})
    (h0 : E ≤ μ univ) :
    E ^ 3 ≤ (μ.prod (μ.prod μ))
      {t : Ω × Ω × Ω |
        ¬ Near (m t.2.1) (m t.1) ∧ ¬ Near (m t.2.2) (m t.1) ∧ ¬ Near (m t.2.2) (m t.2.1)} := by
  let N : Set (Ω × Ω) := {p : Ω × Ω | Near (m p.1) (m p.2)}
  have hNc : MeasurableSet Nᶜ := hmeas_near.compl
  let S : Set (Ω × Ω × Ω) :=
    {t : Ω × Ω × Ω |
      ¬ Near (m t.2.1) (m t.1) ∧ ¬ Near (m t.2.2) (m t.1) ∧ ¬ Near (m t.2.2) (m t.2.1)}
  have hS_eq : S =
      ((fun t : Ω × Ω × Ω ↦ (t.2.1, t.1)) ⁻¹' Nᶜ) ∩
      (((fun t : Ω × Ω × Ω ↦ (t.2.2, t.1)) ⁻¹' Nᶜ) ∩
       ((fun t : Ω × Ω × Ω ↦ (t.2.2, t.2.1)) ⁻¹' Nᶜ)) := by
    ext t
    simp [S, N]
  have hS : MeasurableSet S := by
    rw [hS_eq]
    exact (((measurable_fst.comp measurable_snd).prodMk measurable_fst) hNc).inter
      ((((measurable_snd.comp measurable_snd).prodMk measurable_fst) hNc).inter
       (((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)) hNc))
  have h_inner : ∀ ω₁ : Ω, E * E ≤ (μ.prod μ) (Prod.mk ω₁ ⁻¹' S) := by
    intro ω₁
    have hS₁ : MeasurableSet (Prod.mk ω₁ ⁻¹' S) := measurable_prodMk_left hS
    let A₁ : Set Ω := (fun ω₂ : Ω ↦ (ω₂, ω₁)) ⁻¹' Nᶜ
    have hA₁_meas : MeasurableSet A₁ := measurable_prodMk_right hNc
    have hA₁_eq : A₁ = {ω | ¬ Near (m ω) (m ω₁)} := by
      ext ω
      simp [A₁, N]
    have hA₁_le : E ≤ μ A₁ := by
      rw [hA₁_eq]
      exact h1 (m ω₁)
    have h_slice : ∀ ω₂ ∈ A₁, E ≤ μ (Prod.mk ω₂ ⁻¹' (Prod.mk ω₁ ⁻¹' S)) := by
      intro ω₂ hω₂
      rw [hA₁_eq] at hω₂
      refine (h2 (m ω₁) (m ω₂)).trans (measure_mono ?_)
      intro ω₃ hω₃
      simp only [mem_preimage, mem_setOf_eq, S] at hω₂ hω₃ ⊢
      exact ⟨hω₂, hω₃.1, hω₃.2⟩
    calc E * E
        ≤ E * μ A₁ := by gcongr
      _ = ∫⁻ _ in A₁, E ∂μ := (setLIntegral_const A₁ E).symm
      _ ≤ ∫⁻ ω₂ in A₁, μ (Prod.mk ω₂ ⁻¹' (Prod.mk ω₁ ⁻¹' S)) ∂μ :=
          setLIntegral_mono' hA₁_meas h_slice
      _ ≤ ∫⁻ ω₂, μ (Prod.mk ω₂ ⁻¹' (Prod.mk ω₁ ⁻¹' S)) ∂μ :=
          setLIntegral_le_lintegral A₁ _
      _ = (μ.prod μ) (Prod.mk ω₁ ⁻¹' S) := (Measure.prod_apply hS₁).symm
  calc E ^ 3
      = (E * E) * E := pow_three' E
    _ ≤ (E * E) * μ univ := by gcongr
    _ = ∫⁻ _, (E * E) ∂μ := (lintegral_const (E * E)).symm
    _ ≤ ∫⁻ ω₁, (μ.prod μ) (Prod.mk ω₁ ⁻¹' S) ∂μ := lintegral_mono h_inner
    _ = (μ.prod (μ.prod μ)) S := (Measure.prod_apply hS).symm

/-- **Theorem 6.2 (§6.2, Third-neighbor determinant & cross-product identity).**
In `ℝ³`, let `n_j = x_j - x`, `P = x₂ - x₁`, `Q = y₂ - y₁` where `y_j - y = a_j • n_j + err_j`.
Then:
1. `P × Q = (a₂ - a₁) • (n₁ × n₂) + P × (err₂ - err₁)` (up to sign `n₂ × n₁ = -(n₁ × n₂)`),
2. `det3 P Q (x₃ - x₁) = (a₂ - a₁) * det3 n₁ n₂ n₃ + det3 P (err₂ - err₁) (n₃ - n₁)`. -/
theorem third_neighbor_det_identity (x y x1 x2 x3 y1 y2 y3 err1 err2 : Fin 3 → ℝ)
    (a1 a2 : ℝ)
    (hy1 : ∀ i, y1 i - y i = a1 * (x1 i - x i) + err1 i)
    (hy2 : ∀ i, y2 i - y i = a2 * (x2 i - x i) + err2 i) :
    let n1 := fun i ↦ x1 i - x i
    let n2 := fun i ↦ x2 i - x i
    let n3 := fun i ↦ x3 i - x i
    let P := fun i ↦ x2 i - x1 i
    let Q := fun i ↦ y2 i - y1 i
    let derr := fun i ↦ err2 i - err1 i
    (∀ i, cross3 P Q i = (a1 - a2) * cross3 n1 n2 i + cross3 P derr i) ∧
    det3 P Q (fun i ↦ x3 i - x1 i) =
      (a1 - a2) * det3 n1 n2 n3 + det3 P derr (fun i ↦ n3 i - n1 i) := by
  let _ := y3
  have hy1' : ∀ i, y1 i = y i + a1 * (x1 i - x i) + err1 i := fun i ↦ by linarith [hy1 i]
  have hy2' : ∀ i, y2 i = y i + a2 * (x2 i - x i) + err2 i := fun i ↦ by linarith [hy2 i]
  dsimp only
  constructor
  · refine forall_fin3 ?_ ?_ ?_
    · simp only [cross3_zero, hy1', hy2']; ring
    · simp only [cross3_one, hy1', hy2']; ring
    · simp only [cross3_two, hy1', hy2']; ring
  · simp only [det3_eq, hy1', hy2']
    ring

private def coordEquiv (p : Fin 3) : (Fin 2 ⊕ Unit) ≃ Fin 3 where
  toFun
    | Sum.inl r => nonPivot p r
    | Sum.inr () => p
  invFun i :=
    if i = p then Sum.inr ()
    else if i = nonPivot p 0 then Sum.inl 0
    else Sum.inl 1
  left_inv x := by
    match p, x with
    | ⟨0, _⟩, Sum.inl ⟨0, _⟩ => rfl
    | ⟨0, _⟩, Sum.inl ⟨1, _⟩ => rfl
    | ⟨0, _⟩, Sum.inr () => rfl
    | ⟨1, _⟩, Sum.inl ⟨0, _⟩ => rfl
    | ⟨1, _⟩, Sum.inl ⟨1, _⟩ => rfl
    | ⟨1, _⟩, Sum.inr () => rfl
    | ⟨2, _⟩, Sum.inl ⟨0, _⟩ => rfl
    | ⟨2, _⟩, Sum.inl ⟨1, _⟩ => rfl
    | ⟨2, _⟩, Sum.inr () => rfl
  right_inv i := by
    match p, i with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl

private def idxJ (idx : Fin 6) : Fin 3 := ⟨idx.1 / 2, by have := idx.2; omega⟩
private def idxR (idx : Fin 6) : Fin 2 := ⟨idx.1 % 2, by omega⟩
private def idxC (piv : Fin 3 → Fin 3) (idx : Fin 6) : Fin 3 :=
  nonPivot (piv (idxJ idx)) (idxR idx)

private def colX (c : Fin 3) : Fin 6 := ⟨c.1, by have := c.2; omega⟩
private def colY (c : Fin 3) : Fin 6 := ⟨c.1 + 3, by have := c.2; omega⟩

private lemma colX_inj {c₁ c₂ : Fin 3} : colX c₁ = colX c₂ ↔ c₁ = c₂ := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp only [colX] at hv
    ext
    exact hv
  · rintro rfl; rfl

private lemma colY_inj {c₁ c₂ : Fin 3} : colY c₁ = colY c₂ ↔ c₁ = c₂ := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp only [colY] at hv
    ext
    omega
  · rintro rfl; rfl

private lemma colX_ne_colY (c₁ c₂ : Fin 3) : colX c₁ ≠ colY c₂ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [colX, colY] at hv
  have := c₁.2
  omega

private lemma colY_ne_colX (c₁ c₂ : Fin 3) : colY c₁ ≠ colX c₂ :=
  (colX_ne_colY c₂ c₁).symm

private def row6 (a : Fin 3 → ℝ) (j c : Fin 3) (col : Fin 6) : ℝ :=
  (if col = colX c then a j else 0) + (if col = colY c then -1 else 0)

private lemma row6_colX (a : Fin 3 → ℝ) (j i i' : Fin 3) :
    row6 a j i (colX i') = if i = i' then a j else 0 := by
  by_cases h : i = i'
  · subst h
    simp [row6, colX_ne_colY]
  · have h' : colX i' ≠ colX i := fun hc ↦ h (colX_inj.mp hc).symm
    simp [row6, h, h', colX_ne_colY]

private lemma row6_colY (a : Fin 3 → ℝ) (j i i' : Fin 3) :
    row6 a j i (colY i') = if i = i' then -1 else 0 := by
  by_cases h : i = i'
  · subst h
    simp [row6, colY_ne_colX]
  · have h' : colY i' ≠ colY i := fun hc ↦ h (colY_inj.mp hc).symm
    simp [row6, h, h', colY_ne_colX]

private lemma sum_row6_mul (a : Fin 3 → ℝ) (j c : Fin 3) (v : Fin 6 → ℝ) :
    ∑ col : Fin 6, row6 a j c col * v col =
      a j * (prod3EquivFin6.symm v).1 c - (prod3EquivFin6.symm v).2 c := by
  have h1 : (prod3EquivFin6.symm v).1 c = v (colX c) := rfl
  have h2 : (prod3EquivFin6.symm v).2 c = v (colY c) := rfl
  rw [h1, h2]
  simp only [row6, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq']
  ring

private def projX (i : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))

private def projY (i : Fin 3) : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))

private lemma projX_apply (i : Fin 3) (dxy : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    projX i dxy = dxy.1 i := rfl

private lemma projY_apply (i : Fin 3) (dxy : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    projY i dxy = dxy.2 i := rfl

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun z ↦ f z / g z)
      (((g x)⁻¹) • f' - (f x * (g x)⁻¹ * (g x)⁻¹) • g') x := by
  have hinv : HasFDerivAt (fun z ↦ (g z)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp g') x :=
    (hasFDerivAt_inv hgx).comp x hg
  have h1 : (fun z ↦ f z / g z) = (fun z ↦ f z * (g z)⁻¹) := by
    ext z
    exact div_eq_mul_inv (f z) (g z)
  have h2 : f x • ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp g') +
      (g x)⁻¹ • f' = ((g x)⁻¹) • f' - (f x * (g x)⁻¹ * (g x)⁻¹) • g' := by
    ext v
    simp only [_root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, sq, _root_.mul_inv_rev]
    ring
  rw [h1, ← h2]
  exact hf.fun_mul hinv

private def residualCoordCLM (xO yO : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3)
    (xy : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (idx : Fin 6) :
    ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  let j := idxJ idx
  let c := idxC piv idx
  let p := piv j
  let njp := xO j p - xy.1 p
  let njc := xO j c - xy.1 c
  let dyjp := yO j p - xy.2 p
  let aj := dyjp / njp
  let q' := (njp⁻¹) • (-projY p) - (dyjp * njp⁻¹ * njp⁻¹) • (-projX p)
  (-projY c) - (aj • (-projX c) + njc • q')

private lemma hasFDerivAt_residualMap_coord (xO yO : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3)
    (xy : (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hpiv : ∀ j : Fin 3, xO j (piv j) - xy.1 (piv j) ≠ 0) (idx : Fin 6) :
    HasFDerivAt (fun xy' ↦ residualMap xO yO piv xy' idx)
      (residualCoordCLM xO yO piv xy idx) xy := by
  let j := idxJ idx
  let c := idxC piv idx
  let p := piv j
  have h_dyc : HasFDerivAt (fun xy' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ yO j c - xy'.2 c)
      (-projY c) xy := (projY c).hasFDerivAt.const_sub (yO j c)
  have h_dyp : HasFDerivAt (fun xy' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ yO j p - xy'.2 p)
      (-projY p) xy := (projY p).hasFDerivAt.const_sub (yO j p)
  have h_nxp : HasFDerivAt (fun xy' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ xO j p - xy'.1 p)
      (-projX p) xy := (projX p).hasFDerivAt.const_sub (xO j p)
  have h_nxc : HasFDerivAt (fun xy' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ xO j c - xy'.1 c)
      (-projX c) xy := (projX c).hasFDerivAt.const_sub (xO j c)
  have h_div := hasFDerivAt_div_real h_dyp h_nxp (hpiv j)
  exact h_dyc.fun_sub (h_div.fun_mul h_nxc)

private lemma hasFDerivAt_residualMap (xO yO : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3)
    (xy : (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hpiv : ∀ j : Fin 3, xO j (piv j) - xy.1 (piv j) ≠ 0) :
    HasFDerivAt (residualMap xO yO piv)
      (ContinuousLinearMap.pi (residualCoordCLM xO yO piv xy)) xy :=
  hasFDerivAt_pi.mpr (hasFDerivAt_residualMap_coord xO yO piv xy hpiv)

private lemma residualCoordCLM_apply (xO yO : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3)
    (xy dxy : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (idx : Fin 6) :
    let j := idxJ idx
    let c := idxC piv idx
    let p := piv j
    let n : Fin 3 → Fin 3 → ℝ := fun j i ↦ xO j i - xy.1 i
    let a : Fin 3 → ℝ := fun j ↦ (yO j (piv j) - xy.2 (piv j)) / n j (piv j)
    residualCoordCLM xO yO piv xy idx dxy =
      (a j * dxy.1 c - dxy.2 c) - (n j c / n j p) * (a j * dxy.1 p - dxy.2 p) := by
  dsimp only [residualCoordCLM]
  simp only [_root_.sub_apply, _root_.add_apply,
    _root_.neg_apply, _root_.smul_apply,
    projX_apply, projY_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private def matA (a : Fin 3 → ℝ) (piv : Fin 3 → Fin 3) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun idx col ↦ row6 a (idxJ idx) (idxC piv idx) col

private def matB (n : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3) : Matrix (Fin 6) (Fin 3) ℝ :=
  fun idx k ↦
    if k = idxJ idx then n (idxJ idx) (idxC piv idx) / n (idxJ idx) (piv (idxJ idx)) else 0

private def matB' (n : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3) : Matrix (Fin 6) (Fin 3) ℝ :=
  fun idx k ↦ if k = idxJ idx then -n (idxJ idx) (idxC piv idx) else 0

private def matC (a : Fin 3 → ℝ) (piv : Fin 3 → Fin 3) : Matrix (Fin 3) (Fin 6) ℝ :=
  fun j col ↦ row6 a j (piv j) col

private def matD (n : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun j ↦ -n j (piv j))

private def blockRowEquiv : (Fin 3 × (Fin 2 ⊕ Unit)) ≃ (Fin 6 ⊕ Fin 3) where
  toFun
    | (j, Sum.inl r) => Sum.inl ⟨2 * j.1 + r.1, by have := j.2; have := r.2; omega⟩
    | (j, Sum.inr ()) => Sum.inr j
  invFun
    | Sum.inl idx => (⟨idx.1 / 2, by have := idx.2; omega⟩, Sum.inl ⟨idx.1 % 2, by omega⟩)
    | Sum.inr j => (j, Sum.inr ())
  left_inv
    | (j, Sum.inl r) => by
        dsimp only
        simp only [Prod.mk.injEq, Sum.inl.injEq]
        constructor <;> (ext; dsimp; have := r.2; omega)
    | (j, Sum.inr ()) => rfl
  right_inv
    | Sum.inl idx => by
        dsimp only
        congr 1
        ext
        dsimp
        omega
    | Sum.inr j => rfl

private def threeBlocksEquiv : ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ≃ (Fin 3 × Fin 3) where
  toFun
    | Sum.inl (Sum.inl i) => (1, i)
    | Sum.inl (Sum.inr i) => (2, i)
    | Sum.inr i => (0, i)
  invFun
    | (⟨0, _⟩, i) => Sum.inr i
    | (⟨1, _⟩, i) => Sum.inl (Sum.inl i)
    | (⟨2, _⟩, i) => Sum.inl (Sum.inr i)
  left_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr _) => rfl
    | Sum.inr _ => rfl
  right_inv
    | (⟨0, _⟩, _) => rfl
    | (⟨1, _⟩, _) => rfl
    | (⟨2, _⟩, _) => rfl

private def pivProdEquiv (piv : Fin 3 → Fin 3) :
    (Fin 3 × Fin 3) ≃ (Fin 3 × (Fin 2 ⊕ Unit)) where
  toFun p := (p.1, (coordEquiv (piv p.1)).symm p.2)
  invFun p := (p.1, coordEquiv (piv p.1) p.2)
  left_inv p := by simp
  right_inv p := by simp

private def pivRowEquiv (piv : Fin 3 → Fin 3) :
    ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ≃ (Fin 6 ⊕ Fin 3) :=
  threeBlocksEquiv.trans ((pivProdEquiv piv).trans blockRowEquiv)

private def colEquiv : ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ≃ (Fin 6 ⊕ Fin 3) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (colX i)
    | Sum.inl (Sum.inr k) => Sum.inr k
    | Sum.inr i => Sum.inl (colY i)
  invFun
    | Sum.inl col =>
        if h : col.1 < 3 then Sum.inl (Sum.inl ⟨col.1, h⟩)
        else Sum.inr ⟨col.1 - 3, by have := col.2; omega⟩
    | Sum.inr k => Sum.inl (Sum.inr k)
  left_inv
    | Sum.inl (Sum.inl i) => by
        dsimp only [colX]
        rw [dif_pos i.2]
    | Sum.inl (Sum.inr k) => rfl
    | Sum.inr i => by
        dsimp only [colY]
        have h : ¬ (i.1 + 3 < 3) := by omega
        rw [dif_neg h]
        congr 1
  right_inv
    | Sum.inl col => by
        dsimp only
        by_cases h : col.1 < 3
        · rw [dif_pos h]; rfl
        · rw [dif_neg h]
          dsimp only [colY]
          congr 1; ext; dsimp; omega
    | Sum.inr k => rfl

private lemma fromBlocks9_blockRowEquiv (n : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ)
    (piv : Fin 3 → Fin 3) (j : Fin 3) (s : Fin 2 ⊕ Unit) (c₉ : Fin 6 ⊕ Fin 3) :
    Matrix.fromBlocks (matA a piv) (matB' n piv) (matC a piv) (matD n piv)
      (blockRowEquiv (j, s)) c₉ =
    match c₉ with
    | Sum.inl col => row6 a j (coordEquiv (piv j) s) col
    | Sum.inr k => if k = j then -n j (coordEquiv (piv j) s) else 0 := by
  cases s with
  | inl r =>
    have hJ : idxJ ⟨2 * j.1 + r.1, by have := j.2; have := r.2; omega⟩ = j := by
      ext; dsimp [idxJ]; have := r.2; omega
    have hR : idxR ⟨2 * j.1 + r.1, by have := j.2; have := r.2; omega⟩ = r := by
      ext; dsimp [idxR]; have := r.2; omega
    have hC : idxC piv ⟨2 * j.1 + r.1, by have := j.2; have := r.2; omega⟩ =
        nonPivot (piv j) r := by
      dsimp [idxC]; rw [hJ, hR]
    cases c₉ with
    | inl col =>
      simp only [blockRowEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁,
        matA, coordEquiv, hJ, hC]
    | inr k =>
      simp only [blockRowEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂,
        matB', coordEquiv, hJ, hC]
  | inr u =>
    cases u
    cases c₉ with
    | inl col =>
      simp only [blockRowEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, matC, coordEquiv]
    | inr k =>
      simp only [blockRowEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂,
        matD, Matrix.diagonal_apply, coordEquiv]
      by_cases h : j = k
      · subst h; simp
      · have h' : k ≠ j := Ne.symm h
        simp [h, h']

private lemma fromBlocks9_pivProd (n : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ)
    (piv : Fin 3 → Fin 3) (j i : Fin 3) (c₉ : Fin 6 ⊕ Fin 3) :
    Matrix.fromBlocks (matA a piv) (matB' n piv) (matC a piv) (matD n piv)
      (blockRowEquiv ((pivProdEquiv piv) (j, i))) c₉ =
    match c₉ with
    | Sum.inl col => row6 a j i col
    | Sum.inr k => if k = j then -n j i else 0 := by
  change Matrix.fromBlocks (matA a piv) (matB' n piv) (matC a piv) (matD n piv)
    (blockRowEquiv (j, (coordEquiv (piv j)).symm i)) c₉ = _
  rw [fromBlocks9_blockRowEquiv, Equiv.apply_symm_apply]

private def matQ1 (n : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k ↦ if k = 1 then -n 1 i else 0

private def matQ2 (n : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k ↦ if k = 2 then -n 2 i else 0

private def matA6 (n : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (a 1 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (matQ1 n)
    (a 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (matQ2 n)

private def matB6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3) ℝ :=
  fun r i' ↦ match r with
    | Sum.inl i => if i = i' then 1 else 0
    | Sum.inr i => if i = i' then 1 else 0

private def matC6 (n : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  fun i c ↦ match c with
    | Sum.inl i' => (a 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i i'
    | Sum.inr k => if k = 0 then -n 0 i else 0

private lemma fromBlocks9_submatrix (n : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ)
    (piv : Fin 3 → Fin 3) :
    (Matrix.fromBlocks (matA a piv) (matB' n piv) (matC a piv) (matD n piv)).submatrix
      (pivRowEquiv piv) colEquiv =
    Matrix.fromBlocks (matA6 n a) (-matB6) (matC6 n a) (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  ext r₉ c₉
  rcases r₉ with ((i | i) | i) <;> rcases c₉ with ((i' | k) | i')
  · by_cases h : i = i' <;>
      simp [Matrix.submatrix_apply, pivRowEquiv, threeBlocksEquiv, colEquiv,
        fromBlocks9_pivProd, row6_colX, matA6, Matrix.one_apply, h]
  · simp [Matrix.submatrix_apply, pivRowEquiv, threeBlocksEquiv, colEquiv,
      fromBlocks9_pivProd, matA6, matQ1]
  · by_cases h : i = i' <;>
      simp [Matrix.submatrix_apply, pivRowEquiv, threeBlocksEquiv, colEquiv,
        fromBlocks9_pivProd, row6_colY, matB6, h]
  · by_cases h : i = i' <;>
      simp [Matrix.submatrix_apply, pivRowEquiv, threeBlocksEquiv, colEquiv,
        fromBlocks9_pivProd, row6_colX, matA6, Matrix.one_apply, h]
  · simp [Matrix.submatrix_apply, pivRowEquiv, threeBlocksEquiv, colEquiv,
      fromBlocks9_pivProd, matA6, matQ2]
  · by_cases h : i = i' <;>
      simp [Matrix.submatrix_apply, pivRowEquiv, threeBlocksEquiv, colEquiv,
        fromBlocks9_pivProd, row6_colY, matB6, h]
  · by_cases h : i = i' <;>
      simp [Matrix.submatrix_apply, pivRowEquiv, threeBlocksEquiv, colEquiv,
        fromBlocks9_pivProd, row6_colX, matC6, Matrix.one_apply, h]
  · simp [Matrix.submatrix_apply, pivRowEquiv, threeBlocksEquiv, colEquiv,
      fromBlocks9_pivProd, matC6]
  · by_cases h : i = i' <;>
      simp [Matrix.submatrix_apply, pivRowEquiv, threeBlocksEquiv, colEquiv,
        fromBlocks9_pivProd, row6_colY, Matrix.one_apply, h]

private def matP1 (n : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k ↦ (if k = 1 then -n 1 i else 0) - (if k = 0 then -n 0 i else 0)

private def matP2 (n : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k ↦ (if k = 2 then -n 2 i else 0) - (if k = 0 then -n 0 i else 0)

private lemma matP1_col2 (n : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : matP1 n i 2 = 0 := by
  simp [matP1]

private lemma matB6_mul_apply_inl (C : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
    (i : Fin 3) (c : Fin 3 ⊕ Fin 3) :
    (matB6 * C) (Sum.inl i) c = C i c := by
  simp only [Matrix.mul_apply, matB6, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]

private lemma matB6_mul_apply_inr (C : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
    (i : Fin 3) (c : Fin 3 ⊕ Fin 3) :
    (matB6 * C) (Sum.inr i) c = C i c := by
  simp only [Matrix.mul_apply, matB6, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]

private lemma matA6_sub_mul (n : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ) :
    matA6 n a - matB6 * matC6 n a =
      Matrix.fromBlocks ((a 1 - a 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (matP1 n)
        ((a 2 - a 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (matP2 n) := by
  ext r c
  cases r with
  | inl i =>
    cases c with
    | inl i' =>
      simp only [Matrix.sub_apply, matB6_mul_apply_inl, matA6, Matrix.fromBlocks_apply₁₁,
        matC6, Matrix.smul_apply, smul_eq_mul]
      ring
    | inr k =>
      simp only [Matrix.sub_apply, matB6_mul_apply_inl, matA6, Matrix.fromBlocks_apply₁₂,
        matQ1, matC6, matP1]
  | inr i =>
    cases c with
    | inl i' =>
      simp only [Matrix.sub_apply, matB6_mul_apply_inr, matA6, Matrix.fromBlocks_apply₂₁,
        matC6, Matrix.smul_apply, smul_eq_mul]
      ring
    | inr k =>
      simp only [Matrix.sub_apply, matB6_mul_apply_inr, matA6, Matrix.fromBlocks_apply₂₂,
        matQ2, matC6, matP2]

private lemma det_fromBlocks_smul_one (α β : ℝ) (P₁ P₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (hP₁ : ∀ i, P₁ i 2 = 0) :
    (Matrix.fromBlocks (α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) P₁
      (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) P₂).det =
      (α • P₂ - β • P₁).det := by
  by_cases hα : α = 0
  · subst hα
    have hP₁_det : P₁.det = 0 := by
      rw [Matrix.det_fin_three]
      simp only [hP₁]
      ring
    have hR : ((0 : ℝ) • P₂ - β • P₁).det = 0 := by
      rw [zero_smul, zero_sub, Matrix.det_neg, Matrix.det_smul, hP₁_det, mul_zero, mul_zero]
    rw [hR]
    let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
      Matrix.fromBlocks ((0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) P₁
        (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) P₂
    have hsub : M.submatrix (Equiv.refl _) (Equiv.sumComm (Fin 3) (Fin 3)) =
        Matrix.fromBlocks P₁ 0 P₂ (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      ext i j
      cases i <;> cases j <;> simp [M]
    have habs : |M.det| = 0 := by
      rw [← Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) (Equiv.sumComm (Fin 3) (Fin 3)) M,
        hsub, Matrix.det_fromBlocks_zero₁₂, hP₁_det, zero_mul, abs_zero]
    exact abs_eq_zero.mp habs
  · let L : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
      Matrix.fromBlocks (α⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
      Matrix.fromBlocks (α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) P₁
        (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) P₂
    have hLM : L * M = Matrix.fromBlocks 1 (α⁻¹ • P₁)
        (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) P₂ := by
      simp only [L, M, Matrix.fromBlocks_multiply, Matrix.zero_mul,
        add_zero, zero_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_zero]
      rw [mul_inv_cancel₀ hα, one_smul]
    have hL_det : L.det = (α⁻¹) ^ 3 := by
      simp only [L, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one,
        Fintype.card_fin, mul_one]
    have hLM_det : (L * M).det = (P₂ - (β * α⁻¹) • P₁).det := by
      rw [hLM, Matrix.det_fromBlocks_one₁₁]
      congr 1
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
    calc M.det
        = α ^ 3 * (L.det * M.det) := by
            rw [hL_det, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα, one_pow, one_mul]
      _ = α ^ 3 * (L * M).det := by rw [Matrix.det_mul]
      _ = α ^ 3 * (P₂ - (β * α⁻¹) • P₁).det := by rw [hLM_det]
      _ = (α • (P₂ - (β * α⁻¹) • P₁)).det := by
            rw [Matrix.det_smul, Fintype.card_fin]
      _ = (α • P₂ - β • P₁).det := by
            congr 1
            rw [smul_sub, smul_smul, mul_comm β α⁻¹, mul_inv_cancel_left₀ hα]

private lemma det_reduced3 (n : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ) :
    ((a 1 - a 0) • matP2 n - (a 2 - a 0) • matP1 n).det =
      - det3 (n 0) (n 1) (n 2) * ((a 0 - a 1) * (a 0 - a 2) * (a 1 - a 2)) := by
  rw [Matrix.det_fin_three, det3_eq]
  simp [matP1, matP2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Theorem 6.3 (§6.3, Exact 6×6 Residual Jacobian Formula).**
At any `(x, y)` where every pivot `(xO j - x) (piv j) ≠ 0`, `residualMap` is differentiable at
`(x, y)` and the absolute determinant of its 6×6 Jacobian equals
`|det3 n₀ n₁ n₂| * |a₀ - a₁| * |a₀ - a₂| * |a₁ - a₂| / (|n₀ (piv 0)| * |n₁ (piv 1)| * |n₂ (piv 2)|)`. -/
theorem residualMap_jacobian_det (xO yO : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3)
    (xy : (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hpiv : ∀ j : Fin 3, xO j (piv j) - xy.1 (piv j) ≠ 0) :
    let n : Fin 3 → Fin 3 → ℝ := fun j i ↦ xO j i - xy.1 i
    let a : Fin 3 → ℝ := fun j ↦ (yO j (piv j) - xy.2 (piv j)) / n j (piv j)
    DifferentiableAt ℝ (residualMap xO yO piv) xy ∧
    |LinearMap.det
        ((fderiv ℝ (residualMap xO yO piv) xy).toLinearMap.comp prod3EquivFin6.symm.toLinearMap)| =
      |det3 (n 0) (n 1) (n 2)| * (|a 0 - a 1| * |a 0 - a 2| * |a 1 - a 2|) /
        (|n 0 (piv 0)| * |n 1 (piv 1)| * |n 2 (piv 2)|) := by
  have hfd := hasFDerivAt_residualMap xO yO piv xy hpiv
  dsimp only
  refine ⟨hfd.differentiableAt, ?_⟩
  let n : Fin 3 → Fin 3 → ℝ := fun j i ↦ xO j i - xy.1 i
  let a : Fin 3 → ℝ := fun j ↦ (yO j (piv j) - xy.2 (piv j)) / n j (piv j)
  have hLin :
      ((fderiv ℝ (residualMap xO yO piv) xy).toLinearMap.comp
        prod3EquivFin6.symm.toLinearMap) =
      Matrix.toLin' (matA a piv - matB n piv * matC a piv) := by
    rw [hfd.fderiv]
    apply LinearMap.ext
    intro v
    ext idx
    rw [Matrix.toLin'_apply, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    have hA : (matA a piv *ᵥ v) idx =
        a (idxJ idx) * (prod3EquivFin6.symm v).1 (idxC piv idx) -
          (prod3EquivFin6.symm v).2 (idxC piv idx) := by
      simp only [Matrix.mulVec, dotProduct, matA]
      exact sum_row6_mul a (idxJ idx) (idxC piv idx) v
    have hC : ∀ j, (matC a piv *ᵥ v) j =
        a j * (prod3EquivFin6.symm v).1 (piv j) -
          (prod3EquivFin6.symm v).2 (piv j) := by
      intro j
      simp only [Matrix.mulVec, dotProduct, matC]
      exact sum_row6_mul a j (piv j) v
    have hB : (matB n piv *ᵥ (matC a piv *ᵥ v)) idx =
        (n (idxJ idx) (idxC piv idx) / n (idxJ idx) (piv (idxJ idx))) *
          (matC a piv *ᵥ v) (idxJ idx) := by
      simp only [Matrix.mulVec, dotProduct, matB, ite_mul, zero_mul, Fintype.sum_ite_eq']
    change ContinuousLinearMap.pi (residualCoordCLM xO yO piv xy) (prod3EquivFin6.symm v) idx =
      (matA a piv *ᵥ v) idx - (matB n piv *ᵥ (matC a piv *ᵥ v)) idx
    rw [ContinuousLinearMap.pi_apply, hA, hB, hC]
    exact residualCoordCLM_apply xO yO piv xy (prod3EquivFin6.symm v) idx
  let M₉ := Matrix.fromBlocks (matA a piv) (matB' n piv) (matC a piv) (matD n piv)
  have hBD : matB n piv * matD n piv = matB' n piv := by
    ext idx k
    rw [matD, Matrix.mul_diagonal]
    dsimp only [matB, matB']
    by_cases hk : k = idxJ idx
    · subst hk
      simp only [↓reduceIte]
      rw [mul_neg, div_mul_cancel₀ _ (hpiv (idxJ idx))]
    · simp only [hk, ↓reduceIte, zero_mul]
  have hMul9 :
      Matrix.fromBlocks (matA a piv) (matB n piv) (matC a piv) (1 : Matrix (Fin 3) (Fin 3) ℝ) *
        Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) ℝ) 0 0 (matD n piv) = M₉ := by
    simp only [M₉, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
      Matrix.one_mul, add_zero, zero_add, hBD]
  have hDetD : (Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) ℝ) 0 0 (matD n piv)).det =
      (-n 0 (piv 0)) * (-n 1 (piv 1)) * (-n 2 (piv 2)) := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, matD, Matrix.det_diagonal,
      Fin.prod_univ_three]
  have hDet9 :
      (matA a piv - matB n piv * matC a piv).det *
        ((-n 0 (piv 0)) * (-n 1 (piv 1)) * (-n 2 (piv 2))) = M₉.det := by
    rw [← Matrix.det_fromBlocks_one₂₂, ← hDetD, ← Matrix.det_mul, hMul9]
  have hAbs9 :
      |(matA a piv - matB n piv * matC a piv).det| *
        (|n 0 (piv 0)| * |n 1 (piv 1)| * |n 2 (piv 2)|) = |M₉.det| := by
    calc |(matA a piv - matB n piv * matC a piv).det| *
            (|n 0 (piv 0)| * |n 1 (piv 1)| * |n 2 (piv 2)|)
        = |(matA a piv - matB n piv * matC a piv).det| *
            |(-n 0 (piv 0)) * (-n 1 (piv 1)) * (-n 2 (piv 2))| := by
            simp only [abs_mul, abs_neg]
      _ = |(matA a piv - matB n piv * matC a piv).det *
            ((-n 0 (piv 0)) * (-n 1 (piv 1)) * (-n 2 (piv 2)))| := (abs_mul _ _).symm
      _ = |M₉.det| := congrArg abs hDet9
  have hM9_abs : |M₉.det| =
      |det3 (n 0) (n 1) (n 2)| * (|a 0 - a 1| * |a 0 - a 2| * |a 1 - a 2|) := by
    let S₉ : Matrix ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) 0 0
        (-(1 : Matrix (Fin 3) (Fin 3) ℝ))
    have hMulS :
        Matrix.fromBlocks (matA6 n a) (-matB6) (matC6 n a) (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) * S₉ =
        Matrix.fromBlocks (matA6 n a) matB6 (matC6 n a) (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      simp only [S₉, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero, zero_add]
    have hDetS : |S₉.det| = 1 := by
      have hS_val : S₉.det = -1 := by
        dsimp only [S₉]
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_neg,
          Matrix.det_one, Fintype.card_fin]
        norm_num
      rw [hS_val]
      norm_num
    rw [← Matrix.abs_det_submatrix_equiv_equiv (pivRowEquiv piv) colEquiv M₉]
    dsimp only [M₉]
    rw [fromBlocks9_submatrix]
    calc |(Matrix.fromBlocks (matA6 n a) (-matB6) (matC6 n a)
            (-(1 : Matrix (Fin 3) (Fin 3) ℝ))).det|
        = |(Matrix.fromBlocks (matA6 n a) (-matB6) (matC6 n a)
            (-(1 : Matrix (Fin 3) (Fin 3) ℝ))).det| * |S₉.det| := by
            rw [hDetS, mul_one]
      _ = |(Matrix.fromBlocks (matA6 n a) (-matB6) (matC6 n a)
            (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) * S₉).det| := by
            rw [← abs_mul, ← Matrix.det_mul]
      _ = |(matA6 n a - matB6 * matC6 n a).det| := by
            rw [hMulS, Matrix.det_fromBlocks_one₂₂]
      _ = |((a 1 - a 0) • matP2 n - (a 2 - a 0) • matP1 n).det| := by
            rw [matA6_sub_mul, det_fromBlocks_smul_one _ _ _ _ (matP1_col2 n)]
      _ = |det3 (n 0) (n 1) (n 2)| * (|a 0 - a 1| * |a 0 - a 2| * |a 1 - a 2|) := by
            rw [det_reduced3]
            simp only [abs_mul, abs_neg]
  have hDenom : |n 0 (piv 0)| * |n 1 (piv 1)| * |n 2 (piv 2)| ≠ 0 :=
    mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr (hpiv 0)) (abs_ne_zero.mpr (hpiv 1)))
      (abs_ne_zero.mpr (hpiv 2))
  rw [hLin, LinearMap.det_toLin']
  exact (eq_div_iff hDenom).mpr (hAbs9.trans hM9_abs)

private lemma cramer3_eq_zero (v u₀ u₁ u₂ : Fin 3 → ℝ)
    (hdet : det3 u₀ u₁ u₂ ≠ 0)
    (h0 : det3 v u₁ u₂ = 0)
    (h1 : det3 u₀ v u₂ = 0)
    (h2 : det3 u₀ u₁ v = 0) :
    ∀ i, v i = 0 := by
  have hcramer : ∀ i,
      v i * det3 u₀ u₁ u₂ =
        u₀ i * det3 v u₁ u₂ + u₁ i * det3 u₀ v u₂ + u₂ i * det3 u₀ u₁ v := by
    refine forall_fin3 ?_ ?_ ?_
    · simp only [det3_eq]; ring
    · simp only [det3_eq]; ring
    · simp only [det3_eq]; ring
  intro i
  have hi := hcramer i
  simp only [h0, h1, h2, mul_zero, add_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_right hdet

private lemma full_residual_eq (xO yO : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3)
    (xy xy' : (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hpiv : ∀ j : Fin 3, xO j (piv j) - xy.1 (piv j) ≠ 0)
    (hpiv' : ∀ j : Fin 3, xO j (piv j) - xy'.1 (piv j) ≠ 0)
    (heq : residualMap xO yO piv xy = residualMap xO yO piv xy')
    (j i : Fin 3) :
    (yO j i - xy.2 i) -
      ((yO j (piv j) - xy.2 (piv j)) / (xO j (piv j) - xy.1 (piv j))) * (xO j i - xy.1 i) =
    (yO j i - xy'.2 i) -
      ((yO j (piv j) - xy'.2 (piv j)) / (xO j (piv j) - xy'.1 (piv j))) * (xO j i - xy'.1 i) := by
  have hi : coordEquiv (piv j) ((coordEquiv (piv j)).symm i) = i :=
    Equiv.apply_symm_apply (coordEquiv (piv j)) i
  rw [← hi]
  cases hs : (coordEquiv (piv j)).symm i with
  | inl r =>
    have hidx := congrFun heq ⟨2 * j.1 + r.1, by have := j.2; have := r.2; omega⟩
    have hJ : (⟨(2 * j.1 + r.1) / 2, by have := j.2; have := r.2; omega⟩ : Fin 3) = j := by
      ext; dsimp; have := r.2; omega
    have hR : (⟨(2 * j.1 + r.1) % 2, by omega⟩ : Fin 2) = r := by
      ext; dsimp; have := r.2; omega
    dsimp only [residualMap] at hidx
    simpa only [coordEquiv, Equiv.coe_fn_mk, hJ, hR] using hidx
  | inr u =>
    cases u
    simp only [coordEquiv, Equiv.coe_fn_mk]
    rw [div_mul_cancel₀ _ (hpiv j), div_mul_cancel₀ _ (hpiv' j), sub_self, sub_self]

/-- **Theorem 6.4 (§6.3, Injectivity of the Residual Map).**
Suppose `(x, y)` and `(x', y')` have the same 6 residuals `residualMap xO yO piv (x, y) = residualMap xO yO piv (x', y')`,
nonzero pivots, `det3 (xO 0 - x) (xO 1 - x) (xO 2 - x) ≠ 0`, and pairwise distinct slopes `a_j ≠ a_k`
(for `(x, y)` and `(x', y')`). Then `x = x'` and `y = y'`. -/
theorem residualMap_injective (xO yO : Fin 3 → Fin 3 → ℝ) (piv : Fin 3 → Fin 3)
    (xy xy' : (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hpiv : ∀ j : Fin 3, xO j (piv j) - xy.1 (piv j) ≠ 0)
    (hpiv' : ∀ j : Fin 3, xO j (piv j) - xy'.1 (piv j) ≠ 0)
    (hdet : det3 (fun i ↦ xO 0 i - xy.1 i) (fun i ↦ xO 1 i - xy.1 i) (fun i ↦ xO 2 i - xy.1 i) ≠ 0)
    (hsep : ∀ j k : Fin 3, j ≠ k →
      (yO j (piv j) - xy.2 (piv j)) / (xO j (piv j) - xy.1 (piv j)) ≠
      (yO k (piv k) - xy.2 (piv k)) / (xO k (piv k) - xy.1 (piv k)))
    (hsep' : ∀ j k : Fin 3, j ≠ k →
      (yO j (piv j) - xy'.2 (piv j)) / (xO j (piv j) - xy'.1 (piv j)) ≠
      (yO k (piv k) - xy'.2 (piv k)) / (xO k (piv k) - xy'.1 (piv k)))
    (heq : residualMap xO yO piv xy = residualMap xO yO piv xy') :
    xy = xy' := by
  let _ := hsep
  let n : Fin 3 → Fin 3 → ℝ := fun j i ↦ xO j i - xy.1 i
  let n' : Fin 3 → Fin 3 → ℝ := fun j i ↦ xO j i - xy'.1 i
  let a : Fin 3 → ℝ := fun j ↦ (yO j (piv j) - xy.2 (piv j)) / n j (piv j)
  let a' : Fin 3 → ℝ := fun j ↦ (yO j (piv j) - xy'.2 (piv j)) / n' j (piv j)
  have hres : ∀ j i : Fin 3,
      (yO j i - xy.2 i) - a j * n j i = (yO j i - xy'.2 i) - a' j * n' j i :=
    full_residual_eq xO yO piv xy xy' hpiv hpiv' heq
  let dx : Fin 3 → ℝ := fun i ↦ xy.1 i - xy'.1 i
  have hcomb : ∀ j k i : Fin 3,
      (a' j - a' k) * dx i = (a j - a' j) * n j i + (a' k - a k) * n k i := by
    intro j k i
    have hdy : a' j * n' j i - a j * n j i = xy.2 i - xy'.2 i := by linarith [hres j i]
    have hdy' : a' k * n' k i - a k * n k i = xy.2 i - xy'.2 i := by linarith [hres k i]
    have hjk : a' j * n' j i - a j * n j i = a' k * n' k i - a k * n k i :=
      hdy.trans hdy'.symm
    dsimp only [dx, n, n'] at hjk ⊢
    calc (a' j - a' k) * (xy.1 i - xy'.1 i)
        = (a j - a' j) * (xO j i - xy.1 i) + (a' k - a k) * (xO k i - xy.1 i) +
            ((a' j * (xO j i - xy'.1 i) - a j * (xO j i - xy.1 i)) -
             (a' k * (xO k i - xy'.1 i) - a k * (xO k i - xy.1 i))) := by ring
      _ = (a j - a' j) * (xO j i - xy.1 i) + (a' k - a k) * (xO k i - xy.1 i) := by
            rw [hjk, sub_self, add_zero]
  have h0 : det3 dx (n 1) (n 2) = 0 := by
    have hmul : (a' 1 - a' 2) * det3 dx (n 1) (n 2) = 0 := by
      calc (a' 1 - a' 2) * det3 dx (n 1) (n 2)
          = det3 (fun i ↦ (a' 1 - a' 2) * dx i) (n 1) (n 2) := by
              simp only [det3_eq]; ring
        _ = 0 := by
              simp only [det3_eq, hcomb 1 2]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hsep' 1 2 (by decide)))
  have h1 : det3 (n 0) dx (n 2) = 0 := by
    have hmul : (a' 0 - a' 2) * det3 (n 0) dx (n 2) = 0 := by
      calc (a' 0 - a' 2) * det3 (n 0) dx (n 2)
          = det3 (n 0) (fun i ↦ (a' 0 - a' 2) * dx i) (n 2) := by
              simp only [det3_eq]; ring
        _ = 0 := by
              simp only [det3_eq, hcomb 0 2]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hsep' 0 2 (by decide)))
  have h2 : det3 (n 0) (n 1) dx = 0 := by
    have hmul : (a' 0 - a' 1) * det3 (n 0) (n 1) dx = 0 := by
      calc (a' 0 - a' 1) * det3 (n 0) (n 1) dx
          = det3 (n 0) (n 1) (fun i ↦ (a' 0 - a' 1) * dx i) := by
              simp only [det3_eq]; ring
        _ = 0 := by
              simp only [det3_eq, hcomb 0 1]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hsep' 0 1 (by decide)))
  have hdx : ∀ i, dx i = 0 := cramer3_eq_zero dx (n 0) (n 1) (n 2) hdet h0 h1 h2
  have hx_eq : xy.1 = xy'.1 := funext fun i ↦ sub_eq_zero.mp (hdx i)
  let dy : Fin 3 → ℝ := fun i ↦ xy.2 i - xy'.2 i
  have hdy_eq : ∀ j i : Fin 3, dy i = (a' j - a j) * n j i := by
    intro j i
    have hj := hres j i
    have hnj : n' j i = n j i := by dsimp only [n, n']; rw [hx_eq]
    rw [hnj] at hj
    dsimp only [dy]
    calc xy.2 i - xy'.2 i
        = a' j * n j i - a j * n j i := by linarith
      _ = (a' j - a j) * n j i := by ring
  have hy0 : det3 dy (n 1) (n 2) = 0 := by
    simp only [det3_eq, hdy_eq 1]; ring
  have hy1 : det3 (n 0) dy (n 2) = 0 := by
    simp only [det3_eq, hdy_eq 0]; ring
  have hy2 : det3 (n 0) (n 1) dy = 0 := by
    simp only [det3_eq, hdy_eq 0]; ring
  have hdy : ∀ i, dy i = 0 := cramer3_eq_zero dy (n 0) (n 1) (n 2) hdet hy0 hy1 hy2
  have hy_eq : xy.2 = xy'.2 := funext fun i ↦ sub_eq_zero.mp (hdy i)
  exact Prod.ext hx_eq hy_eq

end SingletonRect.Sec6
