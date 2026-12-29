-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Tests

/-!
# Lines inside the planes and the quotient by a line

Section 7 in graph coordinates. We write `k = l + 1`. The line spanned by `((1, w), v)` lies in `V_A` exactly when `A (1, w) = v`. Dividing by it is a shear, and the image of `V_A` is the graph of the other columns.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-- The matrix with last columns `B` that maps `(1, w)` to `v`. -/
noncomputable def joinA (w : E l) (v : E m) (B : Mat l m) : Mat (l + 1) m :=
  Matrix.of fun i ↦ Fin.cons (v i - ∑ j, B i j * w j) (B i)

/-- The quotient of `ℝ^{l+1} × ℝᵐ` by the line spanned by `((1, w), v)`. -/
noncomputable def quot (w : E l) (v : E m) (z : Z (l + 1) m) : Z l m :=
  (WithLp.toLp 2 fun i ↦ z.1 i.succ - z.1 0 * w i, z.2 - z.1 0 • v)

/-- The slope `A (1, w)` of the line in `V_A` over the direction `(1, w)`. -/
noncomputable def slope (A : Mat (l + 1) m) (w : E l) : E m :=
  WithLp.toLp 2 fun i ↦ A i 0 + ∑ j : Fin l, A i j.succ * w j

/-- Directions `(1, w)` with all entries at most one. -/
def wbox (l : ℕ) : Set (E l) := {w | ∀ i, |w i| ≤ 1}

/-- The part of a family of tests on the planes that contain a given line, integrated over the free
columns. -/
noncomputable def fiberM (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)) (w : E l)
    (v : E m) : Measure (Z (l + 1) m) :=
  (volume : Measure (Mat l m)).bind fun B ↦ σ (joinA w v B)

/-- Its image in the quotient by the line. -/
noncomputable def quotM (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)) (w : E l)
    (v : E m) : Measure (Z l m) :=
  (fiberM σ w v).map (quot w v)

/-! ### Coordinates -/

private theorem ld_PA_apply {k n : ℕ} (A : Mat k n) (z : Z k n) (i : Fin n) :
    (PA A z) i = z.2 i - ∑ j, A i j * z.1 j := by
  first
    | rfl
    | simp [PA, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem ld_join_zero (w : E l) (v : E m) (B : Mat l m) (i : Fin m) :
    joinA w v B i 0 = v i - ∑ j, B i j * w j := by
  first
    | rfl
    | simp [joinA]

private theorem ld_join_succ (w : E l) (v : E m) (B : Mat l m) (i : Fin m) (j : Fin l) :
    joinA w v B i j.succ = B i j := by
  first
    | rfl
    | simp [joinA]

private theorem ld_quot_fst (w : E l) (v : E m) (z : Z (l + 1) m) (j : Fin l) :
    (quot w v z).1 j = z.1 j.succ - z.1 0 * w j := by
  first
    | rfl
    | simp [quot]

private theorem ld_quot_snd (w : E l) (v : E m) (z : Z (l + 1) m) (i : Fin m) :
    (quot w v z).2 i = z.2 i - z.1 0 * v i := by
  first
    | rfl
    | simp [quot]

/-- The projection along `V_A` factors through the quotient by a line in `V_A`. -/
theorem PA_quot (w : E l) (v : E m) (B : Mat l m) (z : Z (l + 1) m) :
    PA B (quot w v z) = PA (joinA w v B) z := by
  ext i
  have h1 := ld_PA_apply B (quot w v z) i
  have h2 := ld_PA_apply (joinA w v B) z i
  rw [ld_quot_snd] at h1
  rw [Fin.sum_univ_succ, ld_join_zero] at h2
  have h3 : ∑ j, B i j * (quot w v z).1 j =
      ∑ j, B i j * z.1 j.succ - z.1 0 * ∑ j, B i j * w j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ld_quot_fst]
    ring
  have h4 : ∑ j : Fin l, joinA w v B i j.succ * z.1 j.succ = ∑ j, B i j * z.1 j.succ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ld_join_succ]
  rw [h3] at h1
  rw [h4] at h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  ring

theorem slope_joinA (w : E l) (v : E m) (B : Mat l m) : slope (joinA w v B) w = v := by
  ext i
  have h1 : (slope (joinA w v B) w) i =
      joinA w v B i 0 + ∑ j : Fin l, joinA w v B i j.succ * w j := by
    first
      | rfl
      | simp [slope]
  have h2 : ∑ j : Fin l, joinA w v B i j.succ * w j = ∑ j, B i j * w j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ld_join_succ]
  rw [ld_join_zero, h2] at h1
  exact h1.trans (sub_add_cancel _ _)

/-! ### The measure on matrices, column by column -/

private theorem ld_meas_fun (i : Fin m) (j : Fin l) :
    Measurable fun B : Fin m → Fin l → ℝ ↦ B i j := by
  have h1 : Measurable fun B : Fin m → Fin l → ℝ ↦ B i := measurable_pi_apply i
  have h2 : Measurable fun b : Fin l → ℝ ↦ b j := measurable_pi_apply j
  exact h2.comp h1

private theorem ld_meas_mat (i : Fin m) (j : Fin l) :
    Measurable fun B : Mat l m ↦ B i j := by
  have h := ld_meas_fun (l := l) (m := m) i j
  exact h

private theorem ld_meas_E {n : ℕ} (i : Fin n) : Measurable fun x : E n ↦ x i := by
  have h1 : Measurable fun y : Fin n → ℝ ↦ y i := measurable_pi_apply i
  exact h1.comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))

/-- One row: a real number and a vector form a longer vector. -/
private theorem ld_mp_row (l : ℕ) :
    MeasurePreserving (fun q : ℝ × (Fin l → ℝ) ↦ (Fin.cons q.1 q.2 : Fin (l + 1) → ℝ))
      volume volume := by
  have h := MeasurePreserving.symm _
    (volume_preserving_piFinSuccAbove (fun _ : Fin (l + 1) ↦ ℝ) 0)
  have e : (fun q : ℝ × (Fin l → ℝ) ↦ (Fin.cons q.1 q.2 : Fin (l + 1) → ℝ)) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) ↦ ℝ) 0).symm := by
    funext q
    exact (Fin.insertNth_zero' q.1 q.2).symm
  rw [e]
  exact h

/-- All rows. -/
private theorem ld_mp (l m : ℕ) :
    MeasurePreserving
      (fun p : (Fin m → ℝ) × (Fin m → Fin l → ℝ) ↦
        (fun i ↦ Fin.cons (p.1 i) (p.2 i) : Fin m → Fin (l + 1) → ℝ))
      volume volume := by
  have h1 := MeasurePreserving.symm _
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin l → ℝ) (Fin m))
  have h2 : MeasurePreserving
      (fun (a : Fin m → ℝ × (Fin l → ℝ)) (i : Fin m) ↦
        (Fin.cons (a i).1 (a i).2 : Fin (l + 1) → ℝ)) volume volume :=
    volume_preserving_pi (α' := fun _ : Fin m ↦ ℝ × (Fin l → ℝ))
      (β' := fun _ : Fin m ↦ (Fin (l + 1) → ℝ))
      (f := fun _ q ↦ (Fin.cons q.1 q.2 : Fin (l + 1) → ℝ)) (fun _ ↦ ld_mp_row l)
  exact h2.comp h1

/-- Tonelli and a translation in the first variable. -/
private theorem ld_shift (c : (Fin m → Fin l → ℝ) → (Fin m → ℝ)) (hc : Measurable c)
    (G : (Fin m → ℝ) × (Fin m → Fin l → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ v : Fin m → ℝ, ∫⁻ B : Fin m → Fin l → ℝ, G (v - c B, B) = ∫⁻ p, G p := by
  have hsub : Measurable fun p : (Fin m → ℝ) × (Fin m → Fin l → ℝ) ↦ p.1 - c p.2 := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    have h0 : Measurable fun y : Fin m → ℝ ↦ y i := measurable_pi_apply i
    exact (h0.comp measurable_fst).sub (h0.comp (hc.comp measurable_snd))
  have hF : Measurable (Function.uncurry
      fun (v : Fin m → ℝ) (B : Fin m → Fin l → ℝ) ↦ G (v - c B, B)) :=
    hG.comp (hsub.prodMk measurable_snd)
  have h1 : ∫⁻ v : Fin m → ℝ, ∫⁻ B : Fin m → Fin l → ℝ, G (v - c B, B) =
      ∫⁻ B : Fin m → Fin l → ℝ, ∫⁻ v : Fin m → ℝ, G (v - c B, B) :=
    lintegral_lintegral_swap hF.aemeasurable
  have h2 : ∫⁻ B : Fin m → Fin l → ℝ, ∫⁻ v : Fin m → ℝ, G (v - c B, B) =
      ∫⁻ B : Fin m → Fin l → ℝ, ∫⁻ v : Fin m → ℝ, G (v, B) :=
    lintegral_congr fun B ↦
      lintegral_sub_right_eq_self (fun v : Fin m → ℝ ↦ G (v, B)) (c B)
  have h3 : ∫⁻ p, G p = ∫⁻ B : Fin m → Fin l → ℝ, ∫⁻ v : Fin m → ℝ, G (v, B) :=
    lintegral_prod_symm' G hG
  exact h1.trans (h2.trans h3.symm)

private theorem ld_core (c : (Fin m → Fin l → ℝ) → (Fin m → ℝ)) (hc : Measurable c)
    (g : (Fin m → Fin (l + 1) → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ v : Fin m → ℝ, ∫⁻ B : Fin m → Fin l → ℝ,
      g (fun i ↦ Fin.cons (v i - c B i) (B i)) = ∫⁻ A, g A := by
  have hmp := ld_mp l m
  have hG : Measurable fun p : (Fin m → ℝ) × (Fin m → Fin l → ℝ) ↦
      g (fun i ↦ Fin.cons (p.1 i) (p.2 i)) := hg.comp hmp.measurable
  have h1 := ld_shift c hc
    (fun p : (Fin m → ℝ) × (Fin m → Fin l → ℝ) ↦ g (fun i ↦ Fin.cons (p.1 i) (p.2 i))) hG
  have h2 := hmp.lintegral_comp hg
  exact h1.trans h2

/-- Lebesgue measure on matrices is the product of the slope and the free columns. -/
theorem lintegral_joinA (w : E l) (f : Mat (l + 1) m → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v : E m, ∫⁻ B : Mat l m, f (joinA w v B) = ∫⁻ A, f A := by
  have he : MeasurableEmbedding (@WithLp.toLp 2 (Fin m → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding
  have h1 : ∫⁻ v : Fin m → ℝ, ∫⁻ B : Mat l m, f (joinA w (WithLp.toLp 2 v) B) =
      ∫⁻ v : E m, ∫⁻ B : Mat l m, f (joinA w v B) :=
    (PiLp.volume_preserving_toLp (Fin m)).lintegral_comp_emb he
      (fun v : E m ↦ ∫⁻ B : Mat l m, f (joinA w v B))
  have hc : Measurable fun (B : Fin m → Fin l → ℝ) (i : Fin m) ↦ ∑ j, B i j * w j := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact Finset.measurable_fun_sum _ fun j _ ↦ (ld_meas_fun i j).mul_const (w j)
  have h2 := ld_core (l := l) (m := m) (fun B i ↦ ∑ j, B i j * w j) hc f hf
  exact h1.symm.trans h2

/-- `joinA` is jointly measurable. -/
theorem measurable_joinA :
    Measurable fun p : (E l × E m) × Mat l m ↦ joinA p.1.1 p.1.2 p.2 := by
  have hB : ∀ (i : Fin m) (j : Fin l),
      Measurable fun p : (E l × E m) × Mat l m ↦ p.2 i j :=
    fun i j ↦ (ld_meas_mat i j).comp measurable_snd
  have hw : ∀ j : Fin l, Measurable fun p : (E l × E m) × Mat l m ↦ p.1.1 j :=
    fun j ↦ (ld_meas_E j).comp (measurable_fst.comp measurable_fst)
  have hv : ∀ i : Fin m, Measurable fun p : (E l × E m) × Mat l m ↦ p.1.2 i :=
    fun i ↦ (ld_meas_E i).comp (measurable_snd.comp measurable_fst)
  have h0 : ∀ (i : Fin m) (j : Fin (l + 1)),
      Measurable fun p : (E l × E m) × Mat l m ↦ joinA p.1.1 p.1.2 p.2 i j := by
    intro i j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp only [ld_join_zero]
      exact (hv i).sub (Finset.measurable_fun_sum _ fun j _ ↦ (hB i j).mul (hw j))
    · simp only [ld_join_succ]
      exact hB i j
  have h : Measurable fun (p : (E l × E m) × Mat l m) (i : Fin m) (j : Fin (l + 1)) ↦
      joinA p.1.1 p.1.2 p.2 i j :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ h0 i j
  exact h

/-- `quot` is jointly measurable. -/
theorem measurable_quot :
    Measurable fun p : (E l × E m) × Z (l + 1) m ↦ quot p.1.1 p.1.2 p.2 := by
  have hw : ∀ j : Fin l, Measurable fun p : (E l × E m) × Z (l + 1) m ↦ p.1.1 j :=
    fun j ↦ (ld_meas_E j).comp (measurable_fst.comp measurable_fst)
  have hv : ∀ i : Fin m, Measurable fun p : (E l × E m) × Z (l + 1) m ↦ p.1.2 i :=
    fun i ↦ (ld_meas_E i).comp (measurable_snd.comp measurable_fst)
  have hx : ∀ j : Fin (l + 1), Measurable fun p : (E l × E m) × Z (l + 1) m ↦ p.2.1 j :=
    fun j ↦ (ld_meas_E j).comp (measurable_fst.comp measurable_snd)
  have hy : ∀ i : Fin m, Measurable fun p : (E l × E m) × Z (l + 1) m ↦ p.2.2 i :=
    fun i ↦ (ld_meas_E i).comp (measurable_snd.comp measurable_snd)
  have g1 : Measurable fun (p : (E l × E m) × Z (l + 1) m) (j : Fin l) ↦
      p.2.1 j.succ - p.2.1 0 * p.1.1 j :=
    measurable_pi_iff.2 fun j ↦ (hx j.succ).sub ((hx 0).mul (hw j))
  have g2 : Measurable fun (p : (E l × E m) × Z (l + 1) m) (i : Fin m) ↦
      p.2.2 i - p.2.1 0 * p.1.2 i :=
    measurable_pi_iff.2 fun i ↦ (hy i).sub ((hx 0).mul (hv i))
  have h1 : Measurable fun p : (E l × E m) × Z (l + 1) m ↦ (quot p.1.1 p.1.2 p.2).1 :=
    (WithLp.measurable_toLp 2 (Fin l → ℝ)).comp g1
  have h2 : Measurable fun p : (E l × E m) × Z (l + 1) m ↦ (quot p.1.1 p.1.2 p.2).2 :=
    (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp g2
  exact h1.prodMk h2

end KPlane
