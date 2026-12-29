-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs

/-!
# The two fibrations

Lines and planes in the horizontal three-space satisfy the properties of a fibration.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-! ### Coordinates -/

private theorem fi_PA {k n : ℕ} (A : Mat k n) (z : Z k n) (i : Fin n) :
    (PA A z) i = z.2 i - ∑ j, A i j * z.1 j := by
  first
    | rfl
    | simp [PA, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem fi_join_zero {l m : ℕ} (w : E l) (v : E m) (B : Mat l m) (i : Fin m) :
    joinA w v B i 0 = v i - ∑ j, B i j * w j := rfl

private theorem fi_join_succ {l m : ℕ} (w : E l) (v : E m) (B : Mat l m) (i : Fin m) (j : Fin l) :
    joinA w v B i j.succ = B i j := rfl

private theorem fi_quot_fst {l m : ℕ} (w : E l) (v : E m) (z : Z (l + 1) m) (j : Fin l) :
    (quot w v z).1 j = z.1 j.succ - z.1 0 * w j := rfl

private theorem fi_quot_snd {l m : ℕ} (w : E l) (v : E m) (z : Z (l + 1) m) (i : Fin m) :
    (quot w v z).2 i = z.2 i - z.1 0 * v i := by
  first
    | rfl
    | simp [quot]

private theorem fi_glue_l {a b : ℕ} (z : Z a b) (i : Fin a) :
    glue a b z (Fin.castAdd b i) = z.1 i := by
  show Fin.append (fun i ↦ z.1 i) (fun i ↦ z.2 i) (Fin.castAdd b i) = z.1 i
  rw [Fin.append_left]

private theorem fi_glue_r {a b : ℕ} (z : Z a b) (i : Fin b) :
    glue a b z (Fin.natAdd a i) = z.2 i := by
  show Fin.append (fun i ↦ z.1 i) (fun i ↦ z.2 i) (Fin.natAdd a i) = z.2 i
  rw [Fin.append_right]

private theorem fi_one (a : Fin 1) : a = 0 := Subsingleton.elim _ _

private theorem fi_two_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  revert c; decide

/-- The matrix with one column `u`. -/
private noncomputable def fcol {n : ℕ} (u : E n) : Mat 1 n := Matrix.of fun i _ ↦ u i

private theorem fi_fcol {n : ℕ} (u : E n) (i : Fin n) (c : Fin 1) : fcol u i c = u i := rfl

private theorem fi_join1 {n : ℕ} (W : E 1) (U U' : E n) (i : Fin n) :
    joinA W U (fcol U') i 0 = U i - U' i * W 0 := by
  have h := fi_join_zero W U (fcol U') i
  rw [Fin.sum_univ_one, fi_fcol] at h
  exact h

private theorem fi_join1' {n : ℕ} (W : E 1) (U U' : E n) (i : Fin n) :
    joinA W U (fcol U') i 1 = U' i := fi_join_succ W U (fcol U') i 0

/-! ### Regrouping of coordinates -/

/-- All coordinates of a point. -/
private noncomputable def fco {a b : ℕ} (z : Z a b) (s : Fin a ⊕ Fin b) : ℝ :=
  Sum.elim (fun i ↦ z.1 i) (fun i ↦ z.2 i) s

private theorem fi_co_ext {a b : ℕ} {z z' : Z a b} (h : ∀ s, fco z s = fco z' s) : z = z' := by
  refine Prod.ext ?_ ?_
  · ext i; exact h (Sum.inl i)
  · ext i; exact h (Sum.inr i)

private theorem fi_co_add {a b : ℕ} (z z' : Z a b) (s : Fin a ⊕ Fin b) :
    fco (z + z') s = fco z s + fco z' s := by
  rcases s with i | i <;> rfl

private theorem fi_co_smul {a b : ℕ} (r : ℝ) (z : Z a b) (s : Fin a ⊕ Fin b) :
    fco (r • z) s = r * fco z s := by
  rcases s with i | i <;> rfl

private theorem fi_cell_iff {a b : ℕ} (i : ℕ) (z z' : Z a b) :
    cell i z = cell i z' ↔ ∀ s, ⌊(2 : ℝ) ^ i * fco z s⌋ = ⌊(2 : ℝ) ^ i * fco z' s⌋ := by
  constructor
  · intro h s
    rcases s with j | j
    · exact congrFun (congrArg Prod.fst h) j
    · exact congrFun (congrArg Prod.snd h) j
  · intro h
    refine Prod.ext ?_ ?_
    · funext j; exact h (Sum.inl j)
    · funext j; exact h (Sum.inr j)

private theorem fi_reg_cell {a b c d : ℕ} (f : Z a b → Z c d)
    (σ : Fin c ⊕ Fin d → Fin a ⊕ Fin b) (hσ : Function.Bijective σ)
    (H : ∀ z s, fco (f z) s = fco z (σ s)) (i : ℕ) (z z' : Z a b) :
    cell i (f z) = cell i (f z') ↔ cell i z = cell i z' := by
  rw [fi_cell_iff, fi_cell_iff]
  constructor
  · intro h s
    obtain ⟨t, rfl⟩ := hσ.2 s
    have h1 := h t
    rw [H, H] at h1
    exact h1
  · intro h s
    rw [H, H]
    exact h (σ s)

/-! ### The coordinates of the two fibrations -/

private theorem fi_line_reg_l (z : Z 3 2) (c : Fin 2) :
    (lineFib.reg z).2 (Fin.castAdd 2 c) = z.1 c.succ := by
  show Fin.append (fun c : Fin 2 ↦ z.1 c.succ) (fun c : Fin 2 ↦ z.2 c) (Fin.castAdd 2 c) = _
  rw [Fin.append_left]

private theorem fi_line_reg_r (z : Z 3 2) (c : Fin 2) :
    (lineFib.reg z).2 (Fin.natAdd 2 c) = z.2 c := by
  show Fin.append (fun c : Fin 2 ↦ z.1 c.succ) (fun c : Fin 2 ↦ z.2 c) (Fin.natAdd 2 c) = _
  rw [Fin.append_right]

private theorem fi_line_mat_l (θ : E 2 × E 2) (c : Fin 2) (j : Fin 1) :
    lineFib.mat θ (Fin.castAdd 2 c) j = θ.1 c := by
  show Fin.append (fun c : Fin 2 ↦ θ.1 c) (fun c : Fin 2 ↦ θ.2 c) (Fin.castAdd 2 c) = _
  rw [Fin.append_left]

private theorem fi_line_mat_r (θ : E 2 × E 2) (c : Fin 2) (j : Fin 1) :
    lineFib.mat θ (Fin.natAdd 2 c) j = θ.2 c := by
  show Fin.append (fun c : Fin 2 ↦ θ.1 c) (fun c : Fin 2 ↦ θ.2 c) (Fin.natAdd 2 c) = _
  rw [Fin.append_right]

private def fsL : Fin 1 ⊕ Fin (2 + 2) → Fin 3 ⊕ Fin 2 :=
  Sum.elim (fun _ ↦ Sum.inl 0) ![Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1]

private theorem fi_fsL : Function.Bijective fsL := by decide

private theorem fi_line_co (z : Z 3 2) (s : Fin 1 ⊕ Fin (2 + 2)) :
    fco (lineFib.reg z) s = fco z (fsL s) := by
  rcases s with i | i
  · rfl
  · refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) i
    · refine (fi_line_reg_l z c).trans ?_
      rcases fi_two_cases c with rfl | rfl <;> rfl
    · refine (fi_line_reg_r z c).trans ?_
      rcases fi_two_cases c with rfl | rfl <;> rfl

private theorem fi_line_PA_mat (θ : E 2 × E 2) (z : Z 3 2) :
    PA (lineFib.mat θ) (lineFib.reg z) = glue 2 2 (lineFib.quo θ z) := by
  ext i
  refine (fi_PA (lineFib.mat θ) (lineFib.reg z) i).trans ?_
  have h0 : (lineFib.reg z).1 0 = z.1 0 := rfl
  rw [Fin.sum_univ_one, h0]
  refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) i
  · have h1 : (lineFib.quo θ z).1 c = z.1 c.succ - z.1 0 * θ.1 c := fi_quot_fst θ.1 θ.2 z c
    rw [fi_line_reg_l, fi_line_mat_l, fi_glue_l, h1]
    ring
  · have h1 : (lineFib.quo θ z).2 c = z.2 c - z.1 0 * θ.2 c := fi_quot_snd θ.1 θ.2 z c
    rw [fi_line_reg_r, fi_line_mat_r, fi_glue_r, h1]
    ring

private theorem fi_flag_reg_l (z : Z 3 2) (c : Fin 1) :
    (flagFib.reg z).2 (Fin.castAdd 2 c) = z.1 2 := by
  show Fin.append (fun _ : Fin 1 ↦ z.1 2) (fun c : Fin 2 ↦ z.2 c) (Fin.castAdd 2 c) = _
  rw [Fin.append_left]

private theorem fi_flag_reg_r (z : Z 3 2) (c : Fin 2) :
    (flagFib.reg z).2 (Fin.natAdd 1 c) = z.2 c := by
  show Fin.append (fun _ : Fin 1 ↦ z.1 2) (fun c : Fin 2 ↦ z.2 c) (Fin.natAdd 1 c) = _
  rw [Fin.append_right]

private theorem fi_flag_mat_l (θ : (E 2 × E 2) × (E 1 × E 2)) (a : Fin 1) (c : Fin 2) :
    flagFib.mat θ (Fin.castAdd 2 a) c =
      if c = 0 then θ.1.1 1 - θ.2.1 0 * θ.1.1 0 else θ.2.1 0 := by
  show Fin.append
    (fun _ : Fin 1 ↦ if c = 0 then θ.1.1 1 - θ.2.1 0 * θ.1.1 0 else θ.2.1 0)
    (fun e : Fin 2 ↦ if c = 0 then θ.1.2 e - θ.1.1 0 * θ.2.2 e else θ.2.2 e)
    (Fin.castAdd 2 a) = _
  rw [Fin.append_left]

private theorem fi_flag_mat_r (θ : (E 2 × E 2) × (E 1 × E 2)) (e : Fin 2) (c : Fin 2) :
    flagFib.mat θ (Fin.natAdd 1 e) c =
      if c = 0 then θ.1.2 e - θ.1.1 0 * θ.2.2 e else θ.2.2 e := by
  show Fin.append
    (fun _ : Fin 1 ↦ if c = 0 then θ.1.1 1 - θ.2.1 0 * θ.1.1 0 else θ.2.1 0)
    (fun e : Fin 2 ↦ if c = 0 then θ.1.2 e - θ.1.1 0 * θ.2.2 e else θ.2.2 e)
    (Fin.natAdd 1 e) = _
  rw [Fin.append_right]

private theorem fi_flag_l0 (θ : (E 2 × E 2) × (E 1 × E 2)) (a : Fin 1) :
    flagFib.mat θ (Fin.castAdd 2 a) 0 = θ.1.1 1 - θ.2.1 0 * θ.1.1 0 :=
  (fi_flag_mat_l θ a 0).trans (if_pos rfl)

private theorem fi_flag_l1 (θ : (E 2 × E 2) × (E 1 × E 2)) (a : Fin 1) :
    flagFib.mat θ (Fin.castAdd 2 a) 1 = θ.2.1 0 :=
  (fi_flag_mat_l θ a 1).trans (if_neg (by decide))

private theorem fi_flag_r0 (θ : (E 2 × E 2) × (E 1 × E 2)) (e : Fin 2) :
    flagFib.mat θ (Fin.natAdd 1 e) 0 = θ.1.2 e - θ.1.1 0 * θ.2.2 e :=
  (fi_flag_mat_r θ e 0).trans (if_pos rfl)

private theorem fi_flag_r1 (θ : (E 2 × E 2) × (E 1 × E 2)) (e : Fin 2) :
    flagFib.mat θ (Fin.natAdd 1 e) 1 = θ.2.2 e :=
  (fi_flag_mat_r θ e 1).trans (if_neg (by decide))

private def fsF : Fin 2 ⊕ Fin (1 + 2) → Fin 3 ⊕ Fin 2 :=
  Sum.elim ![Sum.inl 0, Sum.inl 1] ![Sum.inl 2, Sum.inr 0, Sum.inr 1]

private theorem fi_fsF : Function.Bijective fsF := by decide

private theorem fi_flag_co (z : Z 3 2) (s : Fin 2 ⊕ Fin (1 + 2)) :
    fco (flagFib.reg z) s = fco z (fsF s) := by
  rcases s with i | i
  · rcases fi_two_cases i with rfl | rfl <;> rfl
  · refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) i
    · refine (fi_flag_reg_l z c).trans ?_
      rcases fi_one c with rfl
      rfl
    · refine (fi_flag_reg_r z c).trans ?_
      rcases fi_two_cases c with rfl | rfl <;> rfl

private theorem fi_flag_PA_mat (θ : (E 2 × E 2) × (E 1 × E 2)) (z : Z 3 2) :
    PA (flagFib.mat θ) (flagFib.reg z) = glue 1 2 (flagFib.quo θ z) := by
  ext i
  refine (fi_PA (flagFib.mat θ) (flagFib.reg z) i).trans ?_
  have h0 : (flagFib.reg z).1 0 = z.1 0 := rfl
  have h1 : (flagFib.reg z).1 1 = z.1 1 := rfl
  have hq : (quot θ.1.1 θ.1.2 z).1 0 = z.1 1 - z.1 0 * θ.1.1 0 := fi_quot_fst θ.1.1 θ.1.2 z 0
  have hq' : (quot θ.1.1 θ.1.2 z).1 (Fin.succ 0) = z.1 2 - z.1 0 * θ.1.1 1 :=
    fi_quot_fst θ.1.1 θ.1.2 z 1
  rw [Fin.sum_univ_two, h0, h1]
  refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) i
  · rcases fi_one c with rfl
    have h2 : (flagFib.quo θ z).1 0 = (quot θ.1.1 θ.1.2 z).1 (Fin.succ 0) -
        (quot θ.1.1 θ.1.2 z).1 0 * θ.2.1 0 := fi_quot_fst θ.2.1 θ.2.2 (quot θ.1.1 θ.1.2 z) 0
    rw [fi_flag_reg_l, fi_flag_l0, fi_flag_l1, fi_glue_l, h2, hq, hq']
    ring
  · have h2 : (flagFib.quo θ z).2 c = (quot θ.1.1 θ.1.2 z).2 c -
        (quot θ.1.1 θ.1.2 z).1 0 * θ.2.2 c := fi_quot_snd θ.2.1 θ.2.2 (quot θ.1.1 θ.1.2 z) c
    rw [fi_flag_reg_r, fi_flag_r0, fi_flag_r1, fi_glue_r, h2, hq, fi_quot_snd]
    ring

/-! ### Bounds -/

private theorem fi_abs_mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

private theorem fi_b1 {A v b c w u : ℝ} (h : A = v - (b * w + c * u)) (hA : |A| ≤ 1)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hw : |w| ≤ 1) (hu : |u| ≤ 1) : |v| ≤ 4 := by
  have h1 := abs_le.1 (fi_abs_mul hb hw)
  have h2 := abs_le.1 (fi_abs_mul hc hu)
  have h3 := abs_le.1 hA
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

private theorem fi_b2 {b v c q : ℝ} (h : b = v - c * q) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hq : |q| ≤ 1) : |v| ≤ 4 := by
  have h1 := abs_le.1 (fi_abs_mul hc hq)
  have h3 := abs_le.1 hb
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

private theorem fi_b3 {A v v' b c q w u : ℝ} (h : A = v - (b * w + c * u)) (h' : b = v' - c * q)
    (hA : |A| ≤ 1) (hc : |c| ≤ 1) (hq : |q| ≤ 1) (hw : |w| ≤ 1) (hu : |u| ≤ 1) :
    |v - w * v'| ≤ 4 := by
  have h1 := abs_le.1 (fi_abs_mul hc hu)
  have h2 := abs_le.1 (fi_abs_mul (fi_abs_mul hc hq) hw)
  have h3 := abs_le.1 hA
  have e : v - w * v' = A + c * u - c * q * w := by rw [h, h']; ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

private theorem fi_b4 {w u q : ℝ} (hq : |q| ≤ 1) (hw : |w| ≤ 1) (hu : |u| ≤ 1) :
    |u - q * w| ≤ 4 := by
  have h1 := abs_le.1 (fi_abs_mul hq hw)
  have h3 := abs_le.1 hu
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

private theorem fi_line_bounded (θ : E 2 × E 2) (hθ : θ ∈ lineFib.good) (B : Mat 2 2)
    (hB : lineFib.join θ B ∈ box 3 2 1) : lineFib.mat θ ∈ box 1 (2 + 2) 4 ∧ B ∈ box 2 2 1 := by
  have hw : ∀ i, |θ.1 i| ≤ 1 := hθ
  have hA : ∀ (i : Fin 2) (j : Fin 3), |joinA θ.1 θ.2 B i j| ≤ 1 := hB
  have hb : ∀ (i j : Fin 2), |B i j| ≤ 1 := fun i j ↦ hA i j.succ
  refine ⟨?_, hb⟩
  show ∀ (i : Fin (2 + 2)) (j : Fin 1), |lineFib.mat θ i j| ≤ 4
  intro i j
  refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) i
  · rw [fi_line_mat_l]
    linarith [hw c]
  · rw [fi_line_mat_r]
    have h := fi_join_zero θ.1 θ.2 B c
    rw [Fin.sum_univ_two] at h
    exact fi_b1 h (hA c 0) (hb c 0) (hb c 1) (hw 0) (hw 1)

private theorem fi_flag_bounded (θ : (E 2 × E 2) × (E 1 × E 2)) (hθ : θ ∈ flagFib.good)
    (B : Mat 1 2) (hB : flagFib.join θ B ∈ box 3 2 1) :
    flagFib.mat θ ∈ box 2 (1 + 2) 4 ∧ B ∈ box 1 2 1 := by
  have hg : (∀ i, |θ.1.1 i| ≤ 1) ∧ (∀ i, |θ.2.1 i| ≤ 1) := hθ
  obtain ⟨hw, hq⟩ := hg
  have hA : ∀ (i : Fin 2) (j : Fin 3),
      |joinA θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 B) i j| ≤ 1 := hB
  have hb : ∀ (i j : Fin 2), |joinA θ.2.1 θ.2.2 B i j| ≤ 1 := fun i j ↦ hA i j.succ
  have hc : ∀ (i : Fin 2) (j : Fin 1), |B i j| ≤ 1 := fun i j ↦ hb i j.succ
  refine ⟨?_, hc⟩
  show ∀ (i : Fin (1 + 2)) (j : Fin 2), |flagFib.mat θ i j| ≤ 4
  intro i j
  refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) i
  · rcases fi_two_cases j with rfl | rfl
    · rw [fi_flag_l0]
      exact fi_b4 (hq 0) (hw 0) (hw 1)
    · rw [fi_flag_l1]
      linarith [hq 0]
  · have h := fi_join_zero θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 B) c
    rw [Fin.sum_univ_two] at h
    have h' := fi_join_zero θ.2.1 θ.2.2 B c
    rw [Fin.sum_univ_one] at h'
    have h1 : joinA θ.2.1 θ.2.2 B c 1 = B c 0 := fi_join_succ θ.2.1 θ.2.2 B c 0
    rw [h1] at h
    rcases fi_two_cases j with rfl | rfl
    · rw [fi_flag_r0]
      exact fi_b3 h h' (hA c 0) (hc c 0) (hq 0) (hw 0) (hw 1)
    · rw [fi_flag_r1]
      exact fi_b2 h' (hb c 0) (hc c 0) (hq 0)

/-- A matrix over a flag is a matrix with two columns that differ by a shear. -/
private theorem fi_flag_mat_eq (θ₁ : E 2 × E 2) (θ₂ : E 1 × E 2) :
    flagFib.mat (θ₁, θ₂) = joinA (WithLp.toLp 2 fun _ : Fin 1 ↦ θ₁.1 0)
      (glue 1 2 (WithLp.toLp 2 fun _ : Fin 1 ↦ θ₁.1 1, θ₁.2)) (fcol (glue 1 2 θ₂)) := by
  ext i c
  refine Fin.addCases (fun a ↦ ?_) (fun e ↦ ?_) i
  · rcases fi_one a with rfl
    rcases fi_two_cases c with rfl | rfl
    · rw [fi_flag_l0, fi_join1, fi_glue_l, fi_glue_l]
    · rw [fi_flag_l1, fi_join1', fi_glue_l]
  · rcases fi_two_cases c with rfl | rfl
    · rw [fi_flag_r0, fi_join1, fi_glue_r, fi_glue_r]
      show θ₁.2 e - θ₁.1 0 * θ₂.2 e = θ₁.2 e - θ₂.2 e * θ₁.1 0
      ring
    · rw [fi_flag_r1, fi_join1', fi_glue_r]

private theorem fi_sq {x y S : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (h1 : y ^ 2 ≤ S)
    (h2 : S ≤ 2 * x ^ 2) : y ≤ 3 * x := by
  by_contra hc
  have hc' : 3 * x < y := not_le.1 hc
  nlinarith [mul_nonneg hx (sub_nonneg.2 hc'.le), mul_pos (sub_pos.2 hc') (sub_pos.2 hc'),
    mul_nonneg hx hx]
/-! ### Norms and the linear equivalence -/

private theorem fi_S {a b : ℕ} (z : Z a b) : ∑ s, fco z s ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  have h : ∑ s, fco z s ^ 2 = (∑ i, z.1 i ^ 2) + ∑ i, z.2 i ^ 2 :=
    Fintype.sum_sum_type (fun s ↦ fco z s ^ 2)
  rw [h, EuclideanSpace.real_norm_sq_eq z.1, EuclideanSpace.real_norm_sq_eq z.2]

private theorem fi_S_lo {a b : ℕ} (z : Z a b) : ‖z‖ ^ 2 ≤ ∑ s, fco z s ^ 2 := by
  rw [fi_S, Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]
    linarith [sq_nonneg ‖z.1‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg ‖z.2‖]

private theorem fi_S_hi {a b : ℕ} (z : Z a b) : ∑ s, fco z s ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
  rw [fi_S, Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  · rw [max_eq_left h]
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

private theorem fi_reg_norm {a b c d : ℕ} (f : Z a b → Z c d)
    (σ : Fin c ⊕ Fin d → Fin a ⊕ Fin b) (hσ : Function.Bijective σ)
    (H : ∀ z s, fco (f z) s = fco z (σ s)) (z : Z a b) :
    ‖f z‖ ≤ 3 * ‖z‖ ∧ ‖z‖ ≤ 3 * ‖f z‖ := by
  have e : ∑ t, fco (f z) t ^ 2 = ∑ s, fco z s ^ 2 :=
    (Finset.sum_congr rfl fun t _ ↦ by rw [H]).trans (hσ.sum_comp fun s ↦ fco z s ^ 2)
  refine ⟨fi_sq (norm_nonneg z) (norm_nonneg _) (fi_S_lo (f z)) ?_,
    fi_sq (norm_nonneg (f z)) (norm_nonneg _) (fi_S_lo z) ?_⟩
  · rw [e]; exact fi_S_hi z
  · rw [← e]; exact fi_S_hi (f z)

/-- An additive map with a linear bound is continuous. -/
private theorem fi_cont {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) (C : ℝ) (h : ∀ x y, f (x + y) = f x + f y) (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖) :
    Continuous f := by
  have hb' : ∀ x, ‖(AddMonoidHom.mk' f h) x‖ ≤ C * ‖x‖ := hb
  have hc := AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' f h) C hb'
  exact hc

/-- The point whose coordinates are those of `y` in the order `τ`. -/
private noncomputable def fback {a b c d : ℕ} (τ : Fin a ⊕ Fin b → Fin c ⊕ Fin d) (y : Z c d) :
    Z a b :=
  (WithLp.toLp 2 fun i ↦ fco y (τ (Sum.inl i)), WithLp.toLp 2 fun i ↦ fco y (τ (Sum.inr i)))

private theorem fi_back {a b c d : ℕ} (τ : Fin a ⊕ Fin b → Fin c ⊕ Fin d) (y : Z c d)
    (s : Fin a ⊕ Fin b) : fco (fback τ y) s = fco y (τ s) := by
  rcases s with i | i <;> rfl

private theorem fi_reg_equiv {a b c d : ℕ} (_hd : a + b = c + d) (f : Z a b → Z c d)
    (σ : Fin c ⊕ Fin d → Fin a ⊕ Fin b) (hσ : Function.Bijective σ)
    (H : ∀ z s, fco (f z) s = fco z (σ s)) : ∃ e : Z a b ≃L[ℝ] Z c d, ⇑e = f := by
  have hadd : ∀ x y, f (x + y) = f x + f y := fun x y ↦ fi_co_ext fun s ↦ by
    rw [H, fi_co_add, fi_co_add, H, H]
  have hsm : ∀ (r : ℝ) x, f (r • x) = r • f x := fun r x ↦ fi_co_ext fun s ↦ by
    rw [H, fi_co_smul, fi_co_smul, H]
  obtain ⟨τ, h1, h2⟩ := Function.bijective_iff_has_inverse.1 hσ
  have h1' : ∀ s, τ (σ s) = s := h1
  have h2' : ∀ s, σ (τ s) = s := h2
  have hτ : Function.Bijective τ := by
    refine ⟨fun x y h ↦ ?_, fun s ↦ ⟨σ s, h1' s⟩⟩
    have h3 : σ (τ x) = σ (τ y) := congrArg σ h
    exact (h2' x).symm.trans (h3.trans (h2' y))
  have gadd : ∀ x y : Z c d, (fback τ (x + y) : Z a b) = fback τ x + fback τ y :=
    fun x y ↦ fi_co_ext fun s ↦ by
      rw [fi_back, fi_co_add, fi_co_add, fi_back, fi_back]
  have hl : ∀ z, fback τ (f z) = z := fun z ↦ fi_co_ext fun s ↦ by
    rw [fi_back, H, h2']
  have hr : ∀ y, f (fback τ y) = y := fun y ↦ fi_co_ext fun s ↦ by
    rw [H, fi_back, h1']
  have cf : Continuous f := fi_cont f 3 hadd fun z ↦ (fi_reg_norm f σ hσ H z).1
  have cg : Continuous (fback τ : Z c d → Z a b) :=
    fi_cont _ 3 gadd fun y ↦ (fi_reg_norm (fback τ) τ hτ (fi_back τ) y).1
  let e : Z a b ≃L[ℝ] Z c d :=
    { toFun := f
      map_add' := hadd
      map_smul' := hsm
      invFun := fback τ
      left_inv := hl
      right_inv := hr
      continuous_toFun := cf
      continuous_invFun := cg }
  exact ⟨e, rfl⟩

/-! ### Measurability -/

private theorem fi_coord {n : ℕ} (i : Fin n) : Measurable fun x : E n ↦ x i := by
  have h : Continuous fun x : E n ↦ x i := by fun_prop
  exact h.measurable

private theorem fi_wbox_meas (n : ℕ) : MeasurableSet (wbox n) := by
  have h : wbox n = ⋂ i : Fin n, {w : E n | |w i| ≤ 1} := by
    ext w
    simp [wbox]
  rw [h]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hc : Continuous fun w : E n ↦ |w i| := by fun_prop
  exact (isClosed_le hc continuous_const).measurableSet

private theorem fi_meas_mat {α : Type*} [MeasurableSpace α] {k m : ℕ} {f : α → Mat k m}
    (h : ∀ i c, Measurable fun a ↦ f a i c) : Measurable f := by
  have h2 : Measurable (fun a ↦ (fun i c ↦ f a i c : Fin m → Fin k → ℝ)) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun c ↦ h i c
  exact h2

private theorem fi_fcol_meas (n : ℕ) : Measurable (fcol : E n → Mat 1 n) :=
  fi_meas_mat fun i _ ↦ fi_coord i

private theorem fi_line_mat_meas : Measurable lineFib.mat := by
  refine fi_meas_mat fun i j ↦ ?_
  refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) i
  · simp only [fi_line_mat_l]
    exact (fi_coord c).comp measurable_fst
  · simp only [fi_line_mat_r]
    exact (fi_coord c).comp measurable_snd

private theorem fi_flag_mat_meas : Measurable flagFib.mat := by
  have c1 : ∀ i, Measurable fun θ : (E 2 × E 2) × (E 1 × E 2) ↦ θ.1.1 i :=
    fun i ↦ (fi_coord i).comp (measurable_fst.comp measurable_fst)
  have c2 : ∀ i, Measurable fun θ : (E 2 × E 2) × (E 1 × E 2) ↦ θ.1.2 i :=
    fun i ↦ (fi_coord i).comp (measurable_snd.comp measurable_fst)
  have c3 : ∀ i, Measurable fun θ : (E 2 × E 2) × (E 1 × E 2) ↦ θ.2.1 i :=
    fun i ↦ (fi_coord i).comp (measurable_fst.comp measurable_snd)
  have c4 : ∀ i, Measurable fun θ : (E 2 × E 2) × (E 1 × E 2) ↦ θ.2.2 i :=
    fun i ↦ (fi_coord i).comp (measurable_snd.comp measurable_snd)
  refine fi_meas_mat fun i j ↦ ?_
  refine Fin.addCases (fun a ↦ ?_) (fun e ↦ ?_) i
  · rcases fi_two_cases j with rfl | rfl
    · simp only [fi_flag_l0]
      exact (c1 1).sub ((c3 0).mul (c1 0))
    · simp only [fi_flag_l1]
      exact c3 0
  · rcases fi_two_cases j with rfl | rfl
    · simp only [fi_flag_r0]
      exact (c2 e).sub ((c1 0).mul (c4 e))
    · simp only [fi_flag_r1]
      exact c4 e

private theorem fi_cont_joinA {l m : ℕ} (w : E l) (v : E m) :
    Continuous fun B : Mat l m ↦ joinA w v B := by
  have h : ∀ i j, Continuous fun B : Mat l m ↦ B i j := fun i j ↦ continuous_id.matrix_elem i j
  refine continuous_matrix fun i j ↦ ?_
  refine Fin.cases ?_ (fun c ↦ ?_) j
  · show Continuous fun B : Mat l m ↦ v i - ∑ j, B i j * w j
    exact continuous_const.sub
      (continuous_finsetSum _ fun j _ ↦ (h i j).mul continuous_const)
  · show Continuous fun B : Mat l m ↦ B i c
    exact h i c

private theorem fi_flag_join_meas :
    Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦ flagFib.join p.1 p.2 := by
  have g1 : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦ (p.1.2, p.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h1 : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      joinA p.1.2.1 p.1.2.2 p.2 := (measurable_joinA (l := 1) (m := 2)).comp g1
  have g2 : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      (p.1.1, joinA p.1.2.1 p.1.2.2 p.2) := (measurable_fst.comp measurable_fst).prodMk h1
  exact (measurable_joinA (l := 2) (m := 2)).comp g2

private theorem fi_flag_quo_meas :
    Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Z 3 2 ↦ flagFib.quo p.1 p.2 := by
  have g1 : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Z 3 2 ↦ (p.1.1, p.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h1 : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Z 3 2 ↦
      quot p.1.1.1 p.1.1.2 p.2 := (measurable_quot (l := 2) (m := 2)).comp g1
  have g2 : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Z 3 2 ↦
      (p.1.2, quot p.1.1.1 p.1.1.2 p.2) := (measurable_snd.comp measurable_fst).prodMk h1
  exact (measurable_quot (l := 1) (m := 2)).comp g2

/-! ### Measures -/

private noncomputable abbrev fm (a b : ℕ) : Measure (E a × E b) :=
  ((volume : Measure (E a)).restrict (wbox a)).prod (volume : Measure (E b))

private theorem fi_restr (a b : ℕ) :
    fm a b = ((volume : Measure (E a)).prod (volume : Measure (E b))).restrict
      (wbox a ×ˢ univ) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

private theorem fi_null (a b : ℕ) : fm a b ((wbox a)ᶜ ×ˢ univ) = 0 := by
  show (((volume : Measure (E a)).restrict (wbox a)).prod (volume : Measure (E b)))
    ((wbox a)ᶜ ×ˢ univ) = 0
  rw [Measure.prod_prod, Measure.restrict_apply (fi_wbox_meas a).compl, compl_inter_self,
    measure_empty, zero_mul]

private theorem fi_vol (n : ℕ) : volume (wbox n) = (2 : ℝ≥0∞) ^ n := by
  have h : wbox n = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹'
      (Set.univ.pi fun _ : Fin n ↦ Icc (-1 : ℝ) 1) := by
    ext w
    have a1 : w ∈ wbox n ↔ ∀ i, |w i| ≤ 1 := Iff.rfl
    rw [a1, Set.mem_preimage, Set.mem_univ_pi]
    exact forall_congr' fun i ↦ abs_le
  have h2 : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Icc (-1 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have h3 : ENNReal.ofReal (1 - -1) = 2 := by
    rw [show (1 : ℝ) - -1 = 2 by norm_num]
    exact ENNReal.ofReal_ofNat 2
  rw [h, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage h2.nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc, h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Two vectors after each other. -/
private def fap (a b : ℕ) (p : (Fin a → ℝ) × (Fin b → ℝ)) : Fin (a + b) → ℝ :=
  Fin.append p.1 p.2

private theorem fi_ap_l {a b : ℕ} (p : (Fin a → ℝ) × (Fin b → ℝ)) (i : Fin a) :
    fap a b p (Fin.castAdd b i) = p.1 i := Fin.append_left p.1 p.2 i

private theorem fi_ap_r {a b : ℕ} (p : (Fin a → ℝ) × (Fin b → ℝ)) (i : Fin b) :
    fap a b p (Fin.natAdd a i) = p.2 i := Fin.append_right p.1 p.2 i

private theorem fi_ap_mp (a b : ℕ) :
    MeasurePreserving (fap a b) (volume : Measure ((Fin a → ℝ) × (Fin b → ℝ)))
      (volume : Measure (Fin (a + b) → ℝ)) := by
  have hm : Measurable (fap a b) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [fi_ap_l]
      exact (measurable_pi_apply j).comp measurable_fst
    · simp only [fi_ap_r]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : Fin (a + b) ↦ (volume : Measure ℝ)) fun s hs ↦ ?_).symm
  have hp : fap a b ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun i ↦ s (Fin.castAdd b i)) ×ˢ (Set.univ.pi fun i ↦ s (Fin.natAdd a i)) := by
    ext p
    rw [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Set.mem_univ_pi, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 := h (Fin.castAdd b i)
        rwa [fi_ap_l] at h1
      · have h1 := h (Fin.natAdd a i)
        rwa [fi_ap_r] at h1
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · rw [fi_ap_l]; exact h1 j
      · rw [fi_ap_r]; exact h2 j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hp]
  have e : (volume : Measure ((Fin a → ℝ) × (Fin b → ℝ)))
      ((Set.univ.pi fun i ↦ s (Fin.castAdd b i)) ×ˢ (Set.univ.pi fun i ↦ s (Fin.natAdd a i))) =
      (∏ i, volume (s (Fin.castAdd b i))) * ∏ i, volume (s (Fin.natAdd a i)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi]
  exact e.trans (Fin.prod_univ_add fun i ↦ volume (s i)).symm

private theorem fi_glue_mp (a b : ℕ) :
    MeasurePreserving (glue a b) (volume : Measure (E a × E b)) (volume : Measure (E (a + b))) := by
  have h0 : MeasurePreserving
      (Prod.map (@WithLp.ofLp 2 (Fin a → ℝ)) (@WithLp.ofLp 2 (Fin b → ℝ)))
      (volume : Measure (E a × E b)) (volume : Measure ((Fin a → ℝ) × (Fin b → ℝ))) :=
    (PiLp.volume_preserving_ofLp (Fin a)).prod (PiLp.volume_preserving_ofLp (Fin b))
  have h1 := (PiLp.volume_preserving_toLp (Fin (a + b))).comp ((fi_ap_mp a b).comp h0)
  exact h1

private theorem fi_app (a b : ℕ) (g : E (a + b) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : E a, ∫⁻ y : E b, g (glue a b (x, y)) = ∫⁻ u, g u := by
  have h := (fi_glue_mp a b).lintegral_comp hg
  refine Eq.trans ?_ h
  have hm : Measurable fun p : E a × E b ↦ g (glue a b p) := hg.comp (fi_glue_mp a b).measurable
  exact (lintegral_prod (μ := (volume : Measure (E a))) (ν := (volume : Measure (E b)))
    (fun p : E a × E b ↦ g (glue a b p)) hm.aemeasurable).symm

private theorem fi_low (a b : ℕ) (g : E (a + b) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ θ, g (glue a b θ) ∂(fm a b) ≤ ∫⁻ u, g u := by
  have h := (fi_glue_mp a b).lintegral_comp hg
  refine le_trans ?_ (le_of_eq h)
  rw [fi_restr]
  exact setLIntegral_le_lintegral _ _

private theorem fi_const_mp :
    MeasurePreserving (fun (x : ℝ) (_ : Fin 1) ↦ x) (volume : Measure ℝ)
      (volume : Measure (Fin 1 → ℝ)) := by
  have hm : Measurable (fun (x : ℝ) (_ : Fin 1) ↦ x) := measurable_pi_iff.2 fun _ ↦ measurable_id
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : Fin 1 ↦ (volume : Measure ℝ)) fun s hs ↦ ?_).symm
  have hp : (fun (x : ℝ) (_ : Fin 1) ↦ x) ⁻¹' (Set.univ.pi s) = s 0 := by
    ext x
    rw [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h; exact h 0
    · intro h i
      rcases fi_one i with rfl
      exact h
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hp]
  exact (Fin.prod_univ_one fun i ↦ volume (s i)).symm

private theorem fi_col {n : ℕ} (f : Mat 1 n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ u : E n, f (fcol u) = ∫⁻ M, f M := by
  have h2 := volume_preserving_pi (fun _ : Fin n ↦ fi_const_mp)
  have h3 := h2.comp (PiLp.volume_preserving_ofLp (Fin n))
  have h4 : MeasurePreserving (fcol : E n → Mat 1 n) volume volume := h3
  exact h4.lintegral_comp hf

/-! ### The integrals over the matrices -/

private theorem fi_int_meas {l m : ℕ} (f : Mat (l + 1) m → ℝ≥0∞) (hf : Measurable f) :
    Measurable fun p : E l × E m ↦ ∫⁻ B : Mat l m, f (joinA p.1 p.2 B) := by
  have h : Measurable fun q : (E l × E m) × Mat l m ↦ f (joinA q.1.1 q.1.2 q.2) :=
    hf.comp measurable_joinA
  exact h.lintegral_prod_right'

private theorem fi_dis {l m : ℕ} (f : Mat (l + 1) m → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ θ, (∫⁻ B : Mat l m, f (joinA θ.1 θ.2 B)) ∂(fm l m) = 2 ^ l * ∫⁻ A, f A := by
  calc ∫⁻ θ, (∫⁻ B : Mat l m, f (joinA θ.1 θ.2 B)) ∂(fm l m)
      = ∫⁻ w in wbox l, ∫⁻ v : E m, ∫⁻ B : Mat l m, f (joinA w v B) :=
        lintegral_prod _ (fi_int_meas f hf).aemeasurable
    _ = ∫⁻ _ in wbox l, ∫⁻ A, f A := lintegral_congr fun w ↦ lintegral_joinA w f hf
    _ = (∫⁻ A, f A) * volume (wbox l) := setLIntegral_const _ _
    _ = 2 ^ l * ∫⁻ A, f A := by rw [fi_vol, mul_comm]

private theorem fi_flag_dis (f : Mat 3 2 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ θ, (∫⁻ c : Mat 1 2, f (flagFib.join θ c)) ∂((fm 2 2).prod (fm 1 2)) =
      2 ^ 1 * 2 ^ 2 * ∫⁻ A, f A := by
  have hj : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      f (flagFib.join p.1 p.2) := hf.comp fi_flag_join_meas
  have hG : Measurable fun θ : (E 2 × E 2) × (E 1 × E 2) ↦
      ∫⁻ c : Mat 1 2, f (flagFib.join θ c) := hj.lintegral_prod_right'
  calc ∫⁻ θ, (∫⁻ c : Mat 1 2, f (flagFib.join θ c)) ∂((fm 2 2).prod (fm 1 2))
      = ∫⁻ θ₁, (∫⁻ θ₂, (∫⁻ c : Mat 1 2, f (flagFib.join (θ₁, θ₂) c)) ∂(fm 1 2)) ∂(fm 2 2) :=
        lintegral_prod _ hG.aemeasurable
    _ = ∫⁻ θ₁, (2 ^ 1 * ∫⁻ B : Mat 2 2, f (joinA θ₁.1 θ₁.2 B)) ∂(fm 2 2) :=
        lintegral_congr fun θ₁ ↦ fi_dis (l := 1) (m := 2) (fun B ↦ f (joinA θ₁.1 θ₁.2 B))
          (hf.comp (fi_cont_joinA θ₁.1 θ₁.2).measurable)
    _ = 2 ^ 1 * ∫⁻ θ₁, (∫⁻ B : Mat 2 2, f (joinA θ₁.1 θ₁.2 B)) ∂(fm 2 2) :=
        lintegral_const_mul _ (fi_int_meas (l := 2) (m := 2) f hf)
    _ = 2 ^ 1 * (2 ^ 2 * ∫⁻ A, f A) :=
        congrArg (fun t : ℝ≥0∞ ↦ 2 ^ 1 * t) (fi_dis (l := 2) (m := 2) f hf)
    _ = 2 ^ 1 * 2 ^ 2 * ∫⁻ A, f A := (mul_assoc _ _ _).symm

private theorem fi_line_mat_le (f : Mat 1 (2 + 2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ θ, f (lineFib.mat θ) ∂(fm 2 2) ≤ 8 * ∫⁻ M, f M := by
  calc ∫⁻ θ, f (lineFib.mat θ) ∂(fm 2 2)
      = ∫⁻ θ, (fun u : E (2 + 2) ↦ f (fcol u)) (glue 2 2 θ) ∂(fm 2 2) := rfl
    _ ≤ ∫⁻ u : E (2 + 2), f (fcol u) := fi_low 2 2 _ (hf.comp (fi_fcol_meas _))
    _ = ∫⁻ M, f M := fi_col f hf
    _ = 1 * ∫⁻ M, f M := (one_mul _).symm
    _ ≤ 8 * ∫⁻ M, f M := mul_le_mul' (by norm_num) le_rfl

private theorem fi_two (Ψ : E (1 + 1) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ w in wbox (1 + 1), Ψ w ≤ ∫⁻ x in wbox 1, ∫⁻ y : E 1, Ψ (glue 1 1 (x, y)) := by
  have hsub : (glue 1 1) ⁻¹' (wbox (1 + 1)) ⊆ (wbox 1) ×ˢ (univ : Set (E 1)) := by
    intro p hp
    have h' : ∀ i, |glue 1 1 p i| ≤ 1 := hp
    refine Set.mem_prod.2 ⟨?_, mem_univ _⟩
    show ∀ i, |p.1 i| ≤ 1
    intro i
    have h1 := h' (Fin.castAdd 1 i)
    rwa [fi_glue_l] at h1
  have hm : Measurable fun p : E 1 × E 1 ↦ Ψ (glue 1 1 p) := hΨ.comp (fi_glue_mp 1 1).measurable
  calc ∫⁻ w in wbox (1 + 1), Ψ w
      = ∫⁻ p in (glue 1 1) ⁻¹' (wbox (1 + 1)), Ψ (glue 1 1 p) :=
        ((fi_glue_mp 1 1).setLIntegral_comp_preimage (fi_wbox_meas _) hΨ).symm
    _ ≤ ∫⁻ p in (wbox 1) ×ˢ (univ : Set (E 1)), Ψ (glue 1 1 p) := lintegral_mono_set hsub
    _ = ∫⁻ p, Ψ (glue 1 1 p) ∂(fm 1 1) :=
        congrArg (fun μ : Measure (E 1 × E 1) ↦ ∫⁻ p, Ψ (glue 1 1 p) ∂μ) (fi_restr 1 1).symm
    _ = ∫⁻ x in wbox 1, ∫⁻ y : E 1, Ψ (glue 1 1 (x, y)) := lintegral_prod _ hm.aemeasurable

/-- The shear parameter and the sheared column. -/
private noncomputable def ft (θ : E 2 × E 2) : E 1 × E (1 + 2) :=
  (WithLp.toLp 2 fun _ : Fin 1 ↦ θ.1 0,
    glue 1 2 (WithLp.toLp 2 fun _ : Fin 1 ↦ θ.1 1, θ.2))

private theorem fi_const (i : Fin 2) :
    Measurable fun w : E 2 ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ w i : E 1) := by
  have h : Continuous fun w : E 2 ↦ w i := by fun_prop
  have h1 : Continuous fun w : E 2 ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ w i : E 1) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ h)
  exact h1.measurable

private theorem fi_ft_meas : Measurable ft := by
  have h0 : Measurable fun θ : E 2 × E 2 ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ θ.1 0 : E 1) :=
    (fi_const 0).comp measurable_fst
  have h1 : Measurable fun θ : E 2 × E 2 ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ θ.1 1 : E 1) :=
    (fi_const 1).comp measurable_fst
  have h2 : Measurable fun θ : E 2 × E 2 ↦
      ((WithLp.toLp 2 fun _ : Fin 1 ↦ θ.1 1 : E 1), θ.2) := h1.prodMk measurable_snd
  exact h0.prodMk ((fi_glue_mp 1 2).measurable.comp h2)

private theorem fi_ft_glue (x y : E 1) (v : E 2) :
    ft (glue 1 1 (x, y), v) = (x, glue 1 2 (y, v)) := by
  have hx : (ft (glue 1 1 (x, y), v)).1 = x := by
    ext i
    rcases fi_one i with rfl
    exact fi_glue_l (x, y) 0
  have hy : (WithLp.toLp 2 fun _ : Fin 1 ↦ (glue 1 1 (x, y) : E 2) 1 : E 1) = y := by
    ext i
    rcases fi_one i with rfl
    exact fi_glue_r (x, y) 0
  exact Prod.ext hx (congrArg (fun t : E 1 ↦ glue 1 2 (t, v)) hy)

private noncomputable def fP (f : Mat 2 (1 + 2) → ℝ≥0∞) (p : E 1 × E (1 + 2)) : ℝ≥0∞ :=
  ∫⁻ B : Mat 1 (1 + 2), f (joinA p.1 p.2 B)

private theorem fi_P_meas (f : Mat 2 (1 + 2) → ℝ≥0∞) (hf : Measurable f) : Measurable (fP f) :=
  fi_int_meas (l := 1) (m := 1 + 2) f hf

private theorem fi_flag_inner (f : Mat 2 (1 + 2) → ℝ≥0∞) (hf : Measurable f) (θ₁ : E 2 × E 2) :
    ∫⁻ θ₂, f (flagFib.mat (θ₁, θ₂)) ∂(fm 1 2) ≤ fP f (ft θ₁) := by
  have hm : Measurable fun B : Mat 1 (1 + 2) ↦ f (joinA (ft θ₁).1 (ft θ₁).2 B) :=
    hf.comp (fi_cont_joinA (ft θ₁).1 (ft θ₁).2).measurable
  calc ∫⁻ θ₂, f (flagFib.mat (θ₁, θ₂)) ∂(fm 1 2)
      = ∫⁻ θ₂, (fun u : E (1 + 2) ↦ f (joinA (ft θ₁).1 (ft θ₁).2 (fcol u)))
          (glue 1 2 θ₂) ∂(fm 1 2) :=
        lintegral_congr fun θ₂ ↦ congrArg f (fi_flag_mat_eq θ₁ θ₂)
    _ ≤ ∫⁻ u : E (1 + 2), f (joinA (ft θ₁).1 (ft θ₁).2 (fcol u)) :=
        fi_low 1 2 _ (hm.comp (fi_fcol_meas _))
    _ = fP f (ft θ₁) := fi_col (fun B ↦ f (joinA (ft θ₁).1 (ft θ₁).2 B)) hm

private theorem fi_flag_outer (f : Mat 2 (1 + 2) → ℝ≥0∞) (hf : Measurable f) (x : E 1) :
    ∫⁻ y : E 1, ∫⁻ v : E 2, fP f (ft (glue 1 1 (x, y), v)) = ∫⁻ M, f M := by
  have hm : Measurable fun U : E (1 + 2) ↦ fP f (x, U) :=
    (fi_P_meas f hf).comp measurable_prodMk_left
  calc ∫⁻ y : E 1, ∫⁻ v : E 2, fP f (ft (glue 1 1 (x, y), v))
      = ∫⁻ y : E 1, ∫⁻ v : E 2, (fun U : E (1 + 2) ↦ fP f (x, U)) (glue 1 2 (y, v)) :=
        lintegral_congr fun y ↦ lintegral_congr fun v ↦ congrArg (fP f) (fi_ft_glue x y v)
    _ = ∫⁻ U : E (1 + 2), fP f (x, U) := fi_app 1 2 _ hm
    _ = ∫⁻ M, f M := lintegral_joinA (l := 1) (m := 1 + 2) x f hf

private theorem fi_flag_mat_le (f : Mat 2 (1 + 2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ θ, f (flagFib.mat θ) ∂((fm 2 2).prod (fm 1 2)) ≤ 8 * ∫⁻ M, f M := by
  have hF : Measurable fun θ : (E 2 × E 2) × (E 1 × E 2) ↦ f (flagFib.mat θ) :=
    hf.comp fi_flag_mat_meas
  have hP : Measurable fun θ : E 2 × E 2 ↦ fP f (ft θ) := (fi_P_meas f hf).comp fi_ft_meas
  have hΨ : Measurable fun w : E 2 ↦ ∫⁻ v : E 2, fP f (ft (w, v)) := hP.lintegral_prod_right'
  calc ∫⁻ θ, f (flagFib.mat θ) ∂((fm 2 2).prod (fm 1 2))
      = ∫⁻ θ₁, (∫⁻ θ₂, f (flagFib.mat (θ₁, θ₂)) ∂(fm 1 2)) ∂(fm 2 2) :=
        lintegral_prod _ hF.aemeasurable
    _ ≤ ∫⁻ θ₁, fP f (ft θ₁) ∂(fm 2 2) := lintegral_mono fun θ₁ ↦ fi_flag_inner f hf θ₁
    _ = ∫⁻ w in wbox 2, ∫⁻ v : E 2, fP f (ft (w, v)) := lintegral_prod _ hP.aemeasurable
    _ ≤ ∫⁻ x in wbox 1, ∫⁻ y : E 1, ∫⁻ v : E 2, fP f (ft (glue 1 1 (x, y), v)) :=
        fi_two (fun w : E 2 ↦ ∫⁻ v : E 2, fP f (ft (w, v))) hΨ
    _ = ∫⁻ _ in wbox 1, ∫⁻ M, f M := lintegral_congr fun x ↦ fi_flag_outer f hf x
    _ = (∫⁻ M, f M) * volume (wbox 1) := setLIntegral_const _ _
    _ = 2 ^ 1 * ∫⁻ M, f M := by rw [fi_vol, mul_comm]
    _ ≤ 8 * ∫⁻ M, f M := mul_le_mul' (by norm_num) le_rfl

/-! ### The directions outside the chart -/

private theorem fi_line_good : (fm 2 2) lineFib.goodᶜ = 0 := by
  refine measure_mono_null ?_ (fi_null 2 2)
  intro θ h
  exact Set.mem_prod.2 ⟨fun h1 ↦ h h1, mem_univ _⟩

private theorem fi_flag_good : ((fm 2 2).prod (fm 1 2)) flagFib.goodᶜ = 0 := by
  have n1 : ((fm 2 2).prod (fm 1 2)) (((wbox 2)ᶜ ×ˢ univ) ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, fi_null, zero_mul]
  have n2 : ((fm 2 2).prod (fm 1 2)) (univ ×ˢ ((wbox 1)ᶜ ×ˢ univ)) = 0 := by
    rw [Measure.prod_prod, fi_null, mul_zero]
  refine measure_mono_null ?_ (measure_union_null n1 n2)
  intro θ h
  by_cases h1 : θ.1.1 ∈ wbox 2
  · refine Or.inr (Set.mem_prod.2 ⟨mem_univ _, Set.mem_prod.2 ⟨fun h2 ↦ h ?_, mem_univ _⟩⟩)
    have h3 : θ.1.1 ∈ wbox 2 ∧ θ.2.1 ∈ wbox 1 := ⟨h1, h2⟩
    exact h3
  · exact Or.inl (Set.mem_prod.2 ⟨Set.mem_prod.2 ⟨h1, mem_univ _⟩, mem_univ _⟩)

/-! ### The two theorems -/

theorem lineFib_isFib : IsFib lineFib where
  dims := ⟨by norm_num, by norm_num, by norm_num⟩
  sfin := inferInstanceAs (SFinite (((volume : Measure (E 2)).restrict (wbox 2)).prod
    (volume : Measure (E 2))))
  good_meas := measurable_fst (fi_wbox_meas 2)
  dir_good := fi_line_good
  join_meas := measurable_joinA (l := 2) (m := 2)
  join_cont := fun θ ↦ fi_cont_joinA θ.1 θ.2
  quo_meas := measurable_quot (l := 2) (m := 2)
  mat_meas := fi_line_mat_meas
  PA_quo := fun θ B z ↦ PA_quot θ.1 θ.2 B z
  PA_mat := fi_line_PA_mat
  reg_equiv := fi_reg_equiv (by norm_num) _ fsL fi_fsL fi_line_co
  reg_norm := fi_reg_norm _ fsL fi_fsL fi_line_co
  reg_cell := fi_reg_cell _ fsL fi_fsL fi_line_co
  disint := ⟨2 ^ 2, by norm_num, by norm_num, fun f hf ↦ fi_dis (l := 2) (m := 2) f hf⟩
  mat_le := fi_line_mat_le
  bounded := fi_line_bounded

theorem flagFib_isFib : IsFib flagFib where
  dims := ⟨by norm_num, by norm_num, by norm_num⟩
  sfin := inferInstanceAs (SFinite ((((volume : Measure (E 2)).restrict (wbox 2)).prod
    (volume : Measure (E 2))).prod (((volume : Measure (E 1)).restrict (wbox 1)).prod
    (volume : Measure (E 2)))))
  good_meas := ((measurable_fst.comp measurable_fst) (fi_wbox_meas 2)).inter
    ((measurable_fst.comp measurable_snd) (fi_wbox_meas 1))
  dir_good := fi_flag_good
  join_meas := fi_flag_join_meas
  join_cont := fun θ ↦ (fi_cont_joinA θ.1.1 θ.1.2).comp (fi_cont_joinA θ.2.1 θ.2.2)
  quo_meas := fi_flag_quo_meas
  mat_meas := fi_flag_mat_meas
  PA_quo := fun θ B z ↦ (PA_quot θ.2.1 θ.2.2 B (quot θ.1.1 θ.1.2 z)).trans
    (PA_quot θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 B) z)
  PA_mat := fi_flag_PA_mat
  reg_equiv := fi_reg_equiv (by norm_num) _ fsF fi_fsF fi_flag_co
  reg_norm := fi_reg_norm _ fsF fi_fsF fi_flag_co
  reg_cell := fi_reg_cell _ fsF fi_fsF fi_flag_co
  disint := ⟨2 ^ 1 * 2 ^ 2, by norm_num, by norm_num, fi_flag_dis⟩
  mat_le := fi_flag_mat_le
  bounded := fi_flag_bounded

end KPlane
