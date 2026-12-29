-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.Sec6Jacobian

/-!
# Section 6.2–6.3 Geometric Bounds: Line & Slab Localization and Degenerate Covering Estimate

Real Euclidean `ℝ³` inequalities completing the geometric core of Section 6:
1. Lagrange's identity, BAC-CAB double cross product, triple product, and slab thickness bound.
2. **§6.3 Degenerate middle-matrix perturbation bound:** comparing two solutions `(x, y, a)` and
   `(x̃, ỹ, ã)` in the same `a₀`-interval of length `η / D₀` yields `norm3 X ≤ (14 * M² / (s_gap * D₀)) * η`.
-/

@[expose] public noncomputable section

namespace SingletonRect.Sec6

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
def sqNorm3 (u : Fin 3 → ℝ) : ℝ := (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2

/-- Euclidean norm on `Fin 3 → ℝ`. -/
def norm3 (u : Fin 3 → ℝ) : ℝ := Real.sqrt (sqNorm3 u)

/-- Dot product on `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma sqNorm3_nonneg (u : Fin 3 → ℝ) : 0 ≤ sqNorm3 u := by
  unfold sqNorm3; positivity

lemma norm3_nonneg (u : Fin 3 → ℝ) : 0 ≤ norm3 u := Real.sqrt_nonneg _

lemma norm3_sq (u : Fin 3 → ℝ) : (norm3 u) ^ 2 = sqNorm3 u :=
  Real.sq_sqrt (sqNorm3_nonneg u)

/-- **Lemma 6.2a (Lagrange's cross-product identity in `ℝ³`).** -/
theorem sqNorm3_cross3 (u v : Fin 3 → ℝ) :
    sqNorm3 (cross3 u v) + (dot3 u v) ^ 2 = sqNorm3 u * sqNorm3 v := by
  unfold sqNorm3 cross3 dot3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Lemma 6.2b (Double cross product / BAC-CAB identity in `ℝ³`).** -/
theorem cross3_cross3 (u v w : Fin 3 → ℝ) :
    ∀ i : Fin 3, cross3 u (cross3 v w) i = dot3 u w * v i - dot3 u v * w i := by
  intro i
  fin_cases i <;> simp [cross3, dot3] <;> ring

/-- **Lemma 6.2c (Triple product identity `det3 u v w = dot3 (cross3 u v) w`).** -/
theorem det3_eq_dot3_cross3 (u v w : Fin 3 → ℝ) :
    det3 u v w = dot3 (cross3 u v) w := by
  unfold det3 dot3 cross3
  change Matrix.det (Matrix.of ![u, v, w]) = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Lemma 6.2d (Slab thickness bound in `ℝ³`).** -/
theorem slab_thickness_bound (P Q u : Fin 3 → ℝ) {c : ℝ} (hc : 0 < c)
    (hPQ : c ≤ norm3 (cross3 P Q)) :
    |dot3 (cross3 P Q) u| / norm3 (cross3 P Q) ≤ |det3 P Q u| / c := by
  rw [det3_eq_dot3_cross3]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hPQ

private lemma norm3_cross3_le (u v : Fin 3 → ℝ) :
    norm3 (cross3 u v) ≤ norm3 u * norm3 v := by
  have h1 : (norm3 (cross3 u v)) ^ 2 ≤ (norm3 u * norm3 v) ^ 2 := by
    rw [mul_pow, norm3_sq, norm3_sq, norm3_sq]
    nlinarith [sqNorm3_cross3 u v, sq_nonneg (dot3 u v)]
  exact le_of_sq_le_sq h1 (mul_nonneg (norm3_nonneg u) (norm3_nonneg v))

private lemma abs_dot3_le (u v : Fin 3 → ℝ) : |dot3 u v| ≤ norm3 u * norm3 v := by
  have h1 : (dot3 u v) ^ 2 ≤ (norm3 u * norm3 v) ^ 2 := by
    rw [mul_pow, norm3_sq, norm3_sq]
    nlinarith [sqNorm3_cross3 u v, sqNorm3_nonneg (cross3 u v)]
  exact abs_le_of_sq_le_sq h1 (mul_nonneg (norm3_nonneg u) (norm3_nonneg v))

private lemma norm3_add_le (u v : Fin 3 → ℝ) :
    norm3 (fun i ↦ u i + v i) ≤ norm3 u + norm3 v := by
  have hsq : sqNorm3 (fun i ↦ u i + v i) = sqNorm3 u + 2 * dot3 u v + sqNorm3 v := by
    unfold sqNorm3 dot3; ring
  have hdot : dot3 u v ≤ norm3 u * norm3 v := (le_abs_self _).trans (abs_dot3_le u v)
  have h1 : (norm3 (fun i ↦ u i + v i)) ^ 2 ≤ (norm3 u + norm3 v) ^ 2 := by
    rw [norm3_sq, hsq]
    nlinarith [norm3_sq u, norm3_sq v]
  nlinarith [norm3_nonneg (fun i ↦ u i + v i), norm3_nonneg u, norm3_nonneg v]

private lemma norm3_smul (c : ℝ) (u : Fin 3 → ℝ) :
    norm3 (fun i ↦ c * u i) = |c| * norm3 u := by
  have hsq : sqNorm3 (fun i ↦ c * u i) = c ^ 2 * sqNorm3 u := by
    unfold sqNorm3; ring
  unfold norm3
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma cross3_scale_eq (c : ℝ) (u v : Fin 3 → ℝ) :
    cross3 (fun i ↦ c * u i) v = fun i ↦ c * cross3 u v i := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

private lemma jacobi_cross3 (X n1 n2 : Fin 3 → ℝ) :
    ∀ i : Fin 3,
      cross3 X (cross3 n1 n2) i =
        cross3 n1 (cross3 X n2) i - cross3 n2 (cross3 X n1) i := by
  intro i
  fin_cases i <;> simp [cross3] <;> ring

private lemma dot3_cross3_comm (X n1 n2 : Fin 3 → ℝ) :
    dot3 X (cross3 n1 n2) = dot3 (cross3 X n1) n2 := by
  unfold dot3 cross3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Lemma 6.3a (Degenerate middle-matrix perturbation bound in `ℝ³`).**
From two solutions `(x, y, a)` and `(x̃, ỹ, ã)` with `Y - a'_j X = (a_j - a'_j) n_j + e_j`,
slope gap `|a'_j - a'_0| ≥ s_gap > 0`, `‖n₀ × n_j‖ ≤ D₀`, `|a₀ - a'_0| ≤ η / D₀`,
`‖e_j‖ ≤ η`, `‖n_j‖ ≤ M` (`M ≥ 1`), and `‖n₁ × n₂‖ ≥ D₀ / 2`, we obtain
`norm3 X ≤ (14 * M ^ 2 / (s_gap * D₀)) * η`. -/
theorem degenerate_middle_X_bound
    (n0 n1 n2 X Y e0 e1 e2 : Fin 3 → ℝ)
    (a0 a1 a2 a0' a1' a2' s_gap D0 η M : ℝ)
    (hs : 0 < s_gap) (hD0 : 0 < D0) (hη : 0 ≤ η) (hM : 0 < M)
    (heq0 : ∀ i, Y i - a0' * X i = (a0 - a0') * n0 i + e0 i)
    (heq1 : ∀ i, Y i - a1' * X i = (a1 - a1') * n1 i + e1 i)
    (heq2 : ∀ i, Y i - a2' * X i = (a2 - a2') * n2 i + e2 i)
    (hgap1 : s_gap ≤ |a1' - a0'|) (hgap2 : s_gap ≤ |a2' - a0'|)
    (hcross01 : norm3 (cross3 n0 n1) ≤ D0) (hcross02 : norm3 (cross3 n0 n2) ≤ D0)
    (ha0 : |a0 - a0'| ≤ η / D0)
    (he0 : norm3 e0 ≤ η) (he1 : norm3 e1 ≤ η) (he2 : norm3 e2 ≤ η)
    (hn1 : norm3 n1 ≤ M) (hn2 : norm3 n2 ≤ M)
    (hM1 : 1 ≤ M)
    (hcross12 : D0 / 2 ≤ norm3 (cross3 n1 n2)) :
    norm3 X ≤ (14 * M ^ 2 / (s_gap * D0)) * η := by
  -- Helper: bound `norm3 (cross3 X nj)` for `j = 1, 2`.
  have hbound_j : ∀ (nj ej : Fin 3 → ℝ) (aj aj' : ℝ),
      (∀ i, Y i - aj' * X i = (aj - aj') * nj i + ej i) →
      s_gap ≤ |aj' - a0'| →
      norm3 (cross3 n0 nj) ≤ D0 →
      norm3 ej ≤ η →
      norm3 nj ≤ M →
      norm3 (cross3 X nj) ≤ 3 * M * η / s_gap := by
    intro nj ej aj aj' heqj hgapj hcross0j hej hnj
    have hdiff : ∀ i : Fin 3,
        (aj' - a0') * cross3 X nj i =
          (a0 - a0') * cross3 n0 nj i + cross3 (fun k ↦ e0 k + (-1) * ej k) nj i := by
      intro i
      have h00 := heq0 0; have h01 := heq0 1; have h02 := heq0 2
      have hj0 := heqj 0; have hj1 := heqj 1; have hj2 := heqj 2
      fin_cases i
      · simp [cross3]; linear_combination nj 2 * (h01 - hj1) - nj 1 * (h02 - hj2)
      · simp [cross3]; linear_combination nj 0 * (h02 - hj2) - nj 2 * (h00 - hj0)
      · simp [cross3]; linear_combination nj 1 * (h00 - hj0) - nj 0 * (h01 - hj1)
    have hLHS : |aj' - a0'| * norm3 (cross3 X nj) =
        norm3 (fun i ↦ (aj' - a0') * cross3 X nj i) := (norm3_smul _ _).symm
    have hnorm_e : norm3 (fun k ↦ e0 k + (-1) * ej k) ≤ 2 * η := by
      calc norm3 (fun k ↦ e0 k + (-1) * ej k)
          ≤ norm3 e0 + norm3 (fun k ↦ (-1) * ej k) := norm3_add_le _ _
        _ = norm3 e0 + norm3 ej := by rw [norm3_smul]; simp
        _ ≤ η + η := add_le_add he0 hej
        _ = 2 * η := by ring
    have hRHS : norm3 (fun i ↦ (aj' - a0') * cross3 X nj i) ≤ 3 * M * η := by
      have hfun : (fun i ↦ (aj' - a0') * cross3 X nj i) =
          fun i ↦ (a0 - a0') * cross3 n0 nj i + cross3 (fun k ↦ e0 k + (-1) * ej k) nj i :=
        funext hdiff
      rw [hfun]
      calc norm3 (fun i ↦ (a0 - a0') * cross3 n0 nj i + cross3 (fun k ↦ e0 k + (-1) * ej k) nj i)
          ≤ norm3 (fun i ↦ (a0 - a0') * cross3 n0 nj i) +
              norm3 (cross3 (fun k ↦ e0 k + (-1) * ej k) nj) := norm3_add_le _ _
        _ ≤ |a0 - a0'| * norm3 (cross3 n0 nj) +
              norm3 (fun k ↦ e0 k + (-1) * ej k) * norm3 nj := by
            rw [norm3_smul]
            exact add_le_add le_rfl (norm3_cross3_le _ _)
        _ ≤ (η / D0) * D0 + (2 * η) * M := by
            apply add_le_add
            · exact mul_le_mul ha0 hcross0j (norm3_nonneg _) (by positivity)
            · exact mul_le_mul hnorm_e hnj (norm3_nonneg _) (by positivity)
        _ = η + 2 * M * η := by field_simp [hD0.ne']
        _ ≤ 3 * M * η := by nlinarith
    have hs_mul : s_gap * norm3 (cross3 X nj) ≤ 3 * M * η := by
      calc s_gap * norm3 (cross3 X nj)
          ≤ |aj' - a0'| * norm3 (cross3 X nj) := mul_le_mul_of_nonneg_right hgapj (norm3_nonneg _)
        _ ≤ 3 * M * η := by linarith
    exact (le_div_iff₀ hs).mpr (by linarith)
  have hX1 : norm3 (cross3 X n1) ≤ 3 * M * η / s_gap := hbound_j n1 e1 a1 a1' heq1 hgap1 hcross01 he1 hn1
  have hX2 : norm3 (cross3 X n2) ≤ 3 * M * η / s_gap := hbound_j n2 e2 a2 a2' heq2 hgap2 hcross02 he2 hn2
  -- Now bound `norm3 (cross3 X (cross3 n1 n2))` via Jacobi identity.
  have hjac : norm3 (cross3 X (cross3 n1 n2)) ≤ 6 * M ^ 2 * η / s_gap := by
    have hfun : cross3 X (cross3 n1 n2) =
        fun i ↦ cross3 n1 (cross3 X n2) i + (-1) * cross3 n2 (cross3 X n1) i := by
      ext i; rw [jacobi_cross3]; ring
    rw [hfun]
    calc norm3 (fun i ↦ cross3 n1 (cross3 X n2) i + (-1) * cross3 n2 (cross3 X n1) i)
        ≤ norm3 (cross3 n1 (cross3 X n2)) + norm3 (fun i ↦ (-1) * cross3 n2 (cross3 X n1) i) :=
          norm3_add_le _ _
      _ = norm3 (cross3 n1 (cross3 X n2)) + norm3 (cross3 n2 (cross3 X n1)) := by
          rw [norm3_smul]; simp
      _ ≤ norm3 n1 * norm3 (cross3 X n2) + norm3 n2 * norm3 (cross3 X n1) :=
          add_le_add (norm3_cross3_le _ _) (norm3_cross3_le _ _)
      _ ≤ M * (3 * M * η / s_gap) + M * (3 * M * η / s_gap) :=
          add_le_add (mul_le_mul hn1 hX2 (norm3_nonneg _) hM.le)
            (mul_le_mul hn2 hX1 (norm3_nonneg _) hM.le)
      _ = 6 * M ^ 2 * η / s_gap := by ring
  -- Bound `|dot3 X (cross3 n1 n2)| = |dot3 (cross3 X n1) n2| ≤ 3 M^2 η / s_gap`.
  have hdot : |dot3 X (cross3 n1 n2)| ≤ 3 * M ^ 2 * η / s_gap := by
    rw [dot3_cross3_comm]
    calc |dot3 (cross3 X n1) n2|
        ≤ norm3 (cross3 X n1) * norm3 n2 := abs_dot3_le _ _
      _ ≤ (3 * M * η / s_gap) * M := mul_le_mul hX1 hn2 (norm3_nonneg _) (by positivity)
      _ = 3 * M ^ 2 * η / s_gap := by ring
  -- Combine via Lagrange's identity!
  have hlag : (norm3 X * norm3 (cross3 n1 n2)) ^ 2 ≤ (7 * M ^ 2 * η / s_gap) ^ 2 := by
    rw [mul_pow, norm3_sq, norm3_sq, ← sqNorm3_cross3, ← norm3_sq]
    have hsq1 : (norm3 (cross3 X (cross3 n1 n2))) ^ 2 ≤ (6 * M ^ 2 * η / s_gap) ^ 2 :=
      pow_le_pow_left₀ (norm3_nonneg _) hjac 2
    have hsq2 : (dot3 X (cross3 n1 n2)) ^ 2 ≤ (3 * M ^ 2 * η / s_gap) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdot 2
    have h45 : (6 * M ^ 2 * η / s_gap) ^ 2 + (3 * M ^ 2 * η / s_gap) ^ 2 ≤
        (7 * M ^ 2 * η / s_gap) ^ 2 := by
      have hsub : (7 * M ^ 2 * η / s_gap) ^ 2 -
          ((6 * M ^ 2 * η / s_gap) ^ 2 + (3 * M ^ 2 * η / s_gap) ^ 2) =
          4 * (M ^ 2 * η / s_gap) ^ 2 := by ring
      have hnn : 0 ≤ 4 * (M ^ 2 * η / s_gap) ^ 2 := by positivity
      linarith
    linarith
  have hprod : norm3 X * (D0 / 2) ≤ 7 * M ^ 2 * η / s_gap := by
    have h1 : norm3 X * norm3 (cross3 n1 n2) ≤ 7 * M ^ 2 * η / s_gap := by
      nlinarith [norm3_nonneg X, norm3_nonneg (cross3 n1 n2),
        show 0 ≤ 7 * M ^ 2 * η / s_gap by positivity]
    calc norm3 X * (D0 / 2)
        ≤ norm3 X * norm3 (cross3 n1 n2) := mul_le_mul_of_nonneg_left hcross12 (norm3_nonneg X)
      _ ≤ 7 * M ^ 2 * η / s_gap := h1
  have hdiv : norm3 X ≤ (7 * M ^ 2 * η / s_gap) / (D0 / 2) :=
    (le_div_iff₀ (by positivity : 0 < D0 / 2)).mpr hprod
  calc norm3 X
      ≤ (7 * M ^ 2 * η / s_gap) / (D0 / 2) := hdiv
    _ = (14 * M ^ 2 / (s_gap * D0)) * η := by field_simp [hs.ne', hD0.ne']; ring

end SingletonRect.Sec6
