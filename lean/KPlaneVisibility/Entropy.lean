-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs
public import KPlaneVisibility.FibMeas

/-!
# Comparing conditional masses

The third comparison of Section 9.3, by Markov's inequality in the cells of the quotient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {j l : ℕ} {Θ : Type} [MeasurableSpace Θ] {F : Fib j l Θ}
  {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {K : Set (Z 3 2)} {d b C : ℝ}

private abbrev Ix (k m : ℕ) : Type := (Fin k → ℤ) × (Fin m → ℤ)

private def jointSet (F : Fib j l Θ) (i : ℕ) (θ : Θ) (X : Ix 3 2) (Y : Ix l 2) : Set (Z 3 2) :=
  cube i X ∩ F.quo θ ⁻¹' cube i Y

private lemma measurable_quo (hF : IsFib F) (θ : Θ) : Measurable (F.quo θ) :=
  hF.quo_meas.comp (measurable_const.prodMk measurable_id)

private lemma measurableSet_cube' {k m : ℕ} (i : ℕ) (q : Ix k m) :
    MeasurableSet (cube (k := k) (m := m) i q) := by
  rcases q with ⟨q1, q2⟩
  have heq : cube (k := k) (m := m) i (q1, q2) =
      (⋂ a : Fin k, (fun z : Z k m ↦ (2 : ℝ) ^ i * z.1 a) ⁻¹'
        Set.Ico (q1 a : ℝ) ((q1 a : ℝ) + 1)) ∩
      (⋂ a : Fin m, (fun z : Z k m ↦ (2 : ℝ) ^ i * z.2 a) ⁻¹'
        Set.Ico (q2 a : ℝ) ((q2 a : ℝ) + 1)) := by
    ext z
    simp only [cube, cell, mem_setOf_eq, Prod.mk.injEq, funext_iff, Int.floor_eq_iff,
      mem_inter_iff, mem_iInter, mem_preimage, mem_Ico]
  rw [heq]
  refine (MeasurableSet.iInter fun a ↦ measurableSet_Ico.preimage ?_).inter
    (MeasurableSet.iInter fun a ↦ measurableSet_Ico.preimage ?_)
  · exact (continuous_const.mul (by fun_prop : Continuous fun z : Z k m ↦ z.1 a)).measurable
  · exact (continuous_const.mul (by fun_prop : Continuous fun z : Z k m ↦ z.2 a)).measurable

private lemma measurableSet_jointSet (hF : IsFib F) (i : ℕ) (θ : Θ) (X : Ix 3 2) (Y : Ix l 2) :
    MeasurableSet (jointSet F i θ X Y) :=
  (measurableSet_cube' i X).inter ((measurableSet_cube' i Y).preimage (measurable_quo hF θ))

private lemma fib_apply (hF : IsFib F) (θ : Θ) {S : Set (Z 3 2)} (hS : MeasurableSet S) :
    F.fib σ θ S = ∫⁻ B : Mat l 2, σ (F.join θ B) S :=
  Measure.bind_apply hS (σ.measurable.comp (hF.join_cont θ).measurable).aemeasurable

private lemma measurable_join_apply (hF : IsFib F) (θ : Θ) {S : Set (Z 3 2)}
    (hS : MeasurableSet S) :
    Measurable fun B : Mat l 2 ↦ σ (F.join θ B) S :=
  (Measure.measurable_coe hS).comp (σ.measurable.comp (hF.join_cont θ).measurable)

private lemma out_apply (hF : IsFib F) (θ : Θ) {S : Set (Z l 2)} (hS : MeasurableSet S) :
    F.out σ θ S = F.fib σ θ (F.quo θ ⁻¹' S) :=
  Measure.map_apply (measurable_quo hF θ) hS

private lemma psi_apply (hF : IsFib F) (θ : Θ) (B : Mat l 2) {S : Set (Z l 2)}
    (hS : MeasurableSet S) :
    F.psi σ θ B S = σ (F.join θ B) (F.quo θ ⁻¹' S) :=
  Measure.map_apply (measurable_quo hF θ) hS

private lemma tsum_cube_eq_univ (i : ℕ) (μ : Measure (Z 3 2)) :
    ∑' X : Ix 3 2, μ (cube i X) = μ univ := by
  have hU : (⋃ X : Ix 3 2, cube i X) = univ := by
    ext z; simp [cube]
  have hD : Pairwise (Function.onFun Disjoint fun X : Ix 3 2 ↦ cube i X) := by
    intro X₁ X₂ hne
    refine Set.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
    change cell i z = X₁ at h1
    change cell i z = X₂ at h2
    exact h1.symm.trans h2
  rw [← measure_iUnion hD (fun X ↦ measurableSet_cube' i X), hU]

private lemma tsum_jointSet_fst (hF : IsFib F) (i : ℕ) (θ : Θ) (μ : Measure (Z 3 2))
    (Y : Ix l 2) :
    ∑' X : Ix 3 2, μ (jointSet F i θ X Y) = μ (F.quo θ ⁻¹' cube i Y) := by
  have hU : (⋃ X : Ix 3 2, jointSet F i θ X Y) = F.quo θ ⁻¹' cube i Y := by
    ext z; simp [jointSet, cube]
  have hD : Pairwise (Function.onFun Disjoint fun X : Ix 3 2 ↦ jointSet F i θ X Y) := by
    intro X₁ X₂ hne
    refine Set.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
    rcases h1 with ⟨h1, _⟩
    rcases h2 with ⟨h2, _⟩
    change cell i z = X₁ at h1
    change cell i z = X₂ at h2
    exact h1.symm.trans h2
  rw [← measure_iUnion hD (fun X ↦ measurableSet_jointSet hF i θ X Y), hU]

private lemma tsum_preimage_cube (hF : IsFib F) (i : ℕ) (θ : Θ) (μ : Measure (Z 3 2)) :
    ∑' Y : Ix l 2, μ (F.quo θ ⁻¹' cube i Y) = μ univ := by
  have hU : (⋃ Y : Ix l 2, F.quo θ ⁻¹' cube i Y) = univ := by
    ext z; simp [cube]
  have hD : Pairwise (Function.onFun Disjoint fun Y : Ix l 2 ↦ F.quo θ ⁻¹' cube i Y) := by
    intro Y₁ Y₂ hne
    refine Set.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
    change cell i (F.quo θ z) = Y₁ at h1
    change cell i (F.quo θ z) = Y₂ at h2
    exact h1.symm.trans h2
  rw [← measure_iUnion hD (fun Y ↦ (measurableSet_cube' i Y).preimage (measurable_quo hF θ)), hU]

private lemma cell_event_eq (F : Fib j l Θ) (i : ℕ) (θ : Θ) (R : Ix 3 2 → Ix l 2 → Prop)
    [∀ X Y, Decidable (R X Y)] :
    {z : Z 3 2 | R (cell i z) (cell i (F.quo θ z))} =
      ⋃ q : Ix 3 2 × Ix l 2, if R q.1 q.2 then jointSet F i θ q.1 q.2 else ∅ := by
  ext z
  simp only [mem_setOf_eq, mem_iUnion]
  constructor
  · intro hz
    refine ⟨(cell i z, cell i (F.quo θ z)), ?_⟩
    simp [hz, jointSet, cube]
  · rintro ⟨⟨X, Y⟩, hq⟩
    split_ifs at hq with hR
    · rcases hq with ⟨hX, hY⟩
      change cell i z = X at hX
      change cell i (F.quo θ z) = Y at hY
      rwa [hX, hY]
    · exact False.elim hq

private lemma measurableSet_cell_event (hF : IsFib F) (i : ℕ) (θ : Θ)
    (R : Ix 3 2 → Ix l 2 → Prop) :
    MeasurableSet {z : Z 3 2 | R (cell i z) (cell i (F.quo θ z))} := by
  classical
  rw [cell_event_eq F i θ R]
  refine MeasurableSet.iUnion fun q ↦ ?_
  split_ifs
  · exact measurableSet_jointSet hF i θ q.1 q.2
  · exact MeasurableSet.empty

private lemma measure_cell_event (hF : IsFib F) (i : ℕ) (θ : Θ) (μ : Measure (Z 3 2))
    (R : Ix 3 2 → Ix l 2 → Prop) [∀ X Y, Decidable (R X Y)] :
    μ {z : Z 3 2 | R (cell i z) (cell i (F.quo θ z))} =
      ∑' q : Ix 3 2 × Ix l 2, if R q.1 q.2 then μ (jointSet F i θ q.1 q.2) else 0 := by
  rw [cell_event_eq F i θ R]
  have hD : Pairwise (Function.onFun Disjoint fun q : Ix 3 2 × Ix l 2 ↦
      if R q.1 q.2 then jointSet F i θ q.1 q.2 else ∅) := by
    intro q₁ q₂ hne
    refine Set.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
    by_cases h1' : R q₁.1 q₁.2
    · by_cases h2' : R q₂.1 q₂.2
      · simp only [if_pos h1'] at h1
        simp only [if_pos h2'] at h2
        rcases h1 with ⟨h11, h12⟩
        rcases h2 with ⟨h21, h22⟩
        change cell i z = q₁.1 at h11
        change cell i (F.quo θ z) = q₁.2 at h12
        change cell i z = q₂.1 at h21
        change cell i (F.quo θ z) = q₂.2 at h22
        exact Prod.ext (h11.symm.trans h21) (h12.symm.trans h22)
      · exact absurd h2 (by simp [h2'])
    · exact absurd h1 (by simp [h1'])
  have hM : ∀ q : Ix 3 2 × Ix l 2,
      MeasurableSet (if R q.1 q.2 then jointSet F i θ q.1 q.2 else ∅) := by
    intro q
    split_ifs
    · exact measurableSet_jointSet hF i θ q.1 q.2
    · exact MeasurableSet.empty
  rw [measure_iUnion hD hM]
  refine tsum_congr fun q ↦ ?_
  split_ifs <;> simp

private lemma toEuclideanLin_apply' {k m : ℕ} (A : Mat k m) (x : E k) (a : Fin m) :
    Matrix.toEuclideanLin A x a = ∑ b : Fin k, A a b * x b := by
  let b₁ := EuclideanSpace.basisFun (Fin k) ℝ
  let b₂ := EuclideanSpace.basisFun (Fin m) ℝ
  have hsum_ofLp : ∀ (s : Finset (Fin k)) (f : Fin k → E m),
      (∑ b ∈ s, f b) a = ∑ b ∈ s, f b a := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons b s hb ih => simp [ih]
  conv_lhs => rw [← b₁.sum_repr x]
  rw [map_sum, hsum_ofLp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul]
  have hsmul : (b₁.repr x b • Matrix.toEuclideanLin A (b₁ b)) a =
      x b * Matrix.toEuclideanLin A (b₁ b) a := by
    simp [b₁]
  rw [hsmul, mul_comm]
  congr 1
  have htoM : LinearMap.toMatrix b₁.toBasis b₂.toBasis (Matrix.toEuclideanLin A) = A :=
    LinearMap.toMatrix_toLin b₁.toBasis b₂.toBasis A
  have happly : A a b = b₂.toBasis.repr (Matrix.toEuclideanLin A (b₁.toBasis b)) a := by
    simpa only [htoM] using
      LinearMap.toMatrix_apply b₁.toBasis b₂.toBasis (Matrix.toEuclideanLin A) a b
  rw [happly]
  simp [b₁, b₂]

private lemma PA_apply {k m : ℕ} (A : Mat k m) (z : Z k m) (a : Fin m) :
    PA A z a = z.2 a - ∑ b : Fin k, A a b * z.1 b := by
  rw [PA, PiLp.sub_apply, toEuclideanLin_apply']

private lemma glue_castAdd (u : Z l 2) (c : Fin l) :
    glue l 2 u (Fin.castAdd 2 c) = u.1 c := by
  simp [glue]

private lemma glue_natAdd (u : Z l 2) (c : Fin 2) :
    glue l 2 u (Fin.natAdd l c) = u.2 c := by
  simp [glue]

private lemma abs_sub_le_of_floor_eq {i : ℕ} {a b : ℝ}
    (h : ⌊(2 : ℝ) ^ i * a⌋ = ⌊(2 : ℝ) ^ i * b⌋) :
    |a - b| ≤ (2 : ℝ)⁻¹ ^ i := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have ha1 : (⌊(2 : ℝ) ^ i * a⌋ : ℝ) ≤ (2 : ℝ) ^ i * a := Int.floor_le _
  have ha2 : (2 : ℝ) ^ i * a < (⌊(2 : ℝ) ^ i * a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hb1 : (⌊(2 : ℝ) ^ i * b⌋ : ℝ) ≤ (2 : ℝ) ^ i * b := Int.floor_le _
  have hb2 : (2 : ℝ) ^ i * b < (⌊(2 : ℝ) ^ i * b⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [h] at ha1 ha2
  have hdiff : |(2 : ℝ) ^ i * (a - b)| ≤ 1 := by
    rw [mul_sub, abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hpos] at hdiff
  calc |a - b|
      = (2 : ℝ)⁻¹ ^ i * ((2 : ℝ) ^ i * |a - b|) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
    _ ≤ (2 : ℝ)⁻¹ ^ i * 1 := by gcongr
    _ = (2 : ℝ)⁻¹ ^ i := mul_one _

private lemma floor_mem_Icc_of_abs_sub_le {i : ℕ} {M : ℤ} {a b : ℝ}
    (h : |a - b| ≤ (M : ℝ) * (2 : ℝ)⁻¹ ^ i) :
    ⌊(2 : ℝ) ^ i * a⌋ ∈ Finset.Icc (⌊(2 : ℝ) ^ i * b⌋ - M) (⌊(2 : ℝ) ^ i * b⌋ + M) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hmul : |(2 : ℝ) ^ i * a - (2 : ℝ) ^ i * b| ≤ (M : ℝ) := by
    calc |(2 : ℝ) ^ i * a - (2 : ℝ) ^ i * b|
        = (2 : ℝ) ^ i * |a - b| := by rw [← mul_sub, abs_mul, abs_of_pos hpos]
      _ ≤ (2 : ℝ) ^ i * ((M : ℝ) * (2 : ℝ)⁻¹ ^ i) := by gcongr
      _ = (M : ℝ) * ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) := by ring
      _ = (M : ℝ) := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
  rw [abs_le] at hmul
  have ha1 : (⌊(2 : ℝ) ^ i * a⌋ : ℝ) ≤ (2 : ℝ) ^ i * a := Int.floor_le _
  have ha2 : (2 : ℝ) ^ i * a < (⌊(2 : ℝ) ^ i * a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hb1 : (⌊(2 : ℝ) ^ i * b⌋ : ℝ) ≤ (2 : ℝ) ^ i * b := Int.floor_le _
  have hb2 : (2 : ℝ) ^ i * b < (⌊(2 : ℝ) ^ i * b⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [Finset.mem_Icc]
  have hlo : (⌊(2 : ℝ) ^ i * b⌋ - M - 1 : ℤ) < ⌊(2 : ℝ) ^ i * a⌋ := by
    exact_mod_cast (by push_cast; linarith :
      ((⌊(2 : ℝ) ^ i * b⌋ - M - 1 : ℤ) : ℝ) < (⌊(2 : ℝ) ^ i * a⌋ : ℝ))
  have hhi : ⌊(2 : ℝ) ^ i * a⌋ < (⌊(2 : ℝ) ^ i * b⌋ + M + 1 : ℤ) := by
    exact_mod_cast (by push_cast; linarith :
      (⌊(2 : ℝ) ^ i * a⌋ : ℝ) < ((⌊(2 : ℝ) ^ i * b⌋ + M + 1 : ℤ) : ℝ))
  omega

private lemma quo_coord_sub_le (hF : IsFib F) {θ : Θ}
    (hmat : F.mat θ ∈ box j (l + 2) 4) (i : ℕ) {z z' : Z 3 2}
    (hcell : cell i z = cell i z') (a : Fin (l + 2)) :
    |glue l 2 (F.quo θ z) a - glue l 2 (F.quo θ z') a| ≤ 13 * (2 : ℝ)⁻¹ ^ i := by
  have hrc : cell i (F.reg z) = cell i (F.reg z') := (hF.reg_cell i z z').mpr hcell
  have hw1 : ∀ b : Fin j, |(F.reg z).1 b - (F.reg z').1 b| ≤ (2 : ℝ)⁻¹ ^ i := fun b ↦
    abs_sub_le_of_floor_eq (congr_fun (congr_arg Prod.fst hrc) b)
  have hw2 : |(F.reg z).2 a - (F.reg z').2 a| ≤ (2 : ℝ)⁻¹ ^ i :=
    abs_sub_le_of_floor_eq (congr_fun (congr_arg Prod.snd hrc) a)
  have hrew : glue l 2 (F.quo θ z) a - glue l 2 (F.quo θ z') a =
      ((F.reg z).2 a - (F.reg z').2 a) -
        ∑ b : Fin j, F.mat θ a b * ((F.reg z).1 b - (F.reg z').1 b) := by
    rw [← hF.PA_mat θ z, ← hF.PA_mat θ z', PA_apply, PA_apply]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have htri : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y ↦ by
    rw [abs_le]
    constructor <;> linarith [le_abs_self x, neg_le_abs x, le_abs_self y, neg_le_abs y]
  have hsum : |∑ b : Fin j, F.mat θ a b * ((F.reg z).1 b - (F.reg z').1 b)| ≤
      4 * (j : ℝ) * (2 : ℝ)⁻¹ ^ i := by
    calc |∑ b : Fin j, F.mat θ a b * ((F.reg z).1 b - (F.reg z').1 b)|
        ≤ ∑ b : Fin j, |F.mat θ a b * ((F.reg z).1 b - (F.reg z').1 b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin j, (4 : ℝ) * (2 : ℝ)⁻¹ ^ i := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hmat a b) (hw1 b) (abs_nonneg _) (by norm_num)
      _ = 4 * (j : ℝ) * (2 : ℝ)⁻¹ ^ i := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hj : (j : ℝ) ≤ 3 := by
    have : j ≤ 3 := by have := hF.dims.1; omega
    exact_mod_cast this
  have hr : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ i := by positivity
  calc |glue l 2 (F.quo θ z) a - glue l 2 (F.quo θ z') a|
      = |((F.reg z).2 a - (F.reg z').2 a) -
          ∑ b : Fin j, F.mat θ a b * ((F.reg z).1 b - (F.reg z').1 b)| := by rw [hrew]
    _ ≤ |(F.reg z).2 a - (F.reg z').2 a| +
          |∑ b : Fin j, F.mat θ a b * ((F.reg z).1 b - (F.reg z').1 b)| := htri _ _
    _ ≤ (2 : ℝ)⁻¹ ^ i + 4 * (j : ℝ) * (2 : ℝ)⁻¹ ^ i := add_le_add hw2 hsum
    _ ≤ 13 * (2 : ℝ)⁻¹ ^ i := by nlinarith

private lemma exists_finset_quo_cells (hF : IsFib F) {θ : Θ}
    (hmat : F.mat θ ∈ box j (l + 2) 4) (i : ℕ) (X : Ix 3 2) (z₀ : Z 3 2)
    (hz₀ : z₀ ∈ cube i X) :
    ∃ S : Finset (Ix l 2), S.card = 27 ^ (l + 2) ∧
      ∀ z ∈ cube i X, cell i (F.quo θ z) ∈ S := by
  let Y₀ : Ix l 2 := cell i (F.quo θ z₀)
  refine ⟨Fintype.piFinset (fun c : Fin l ↦ Finset.Icc (Y₀.1 c - 13) (Y₀.1 c + 13)) ×ˢ
      Fintype.piFinset (fun c : Fin 2 ↦ Finset.Icc (Y₀.2 c - 13) (Y₀.2 c + 13)), ?_, ?_⟩
  · rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    have hcard : ∀ a : ℤ, (Finset.Icc (a - 13) (a + 13)).card = 27 := by
      intro a
      rw [Int.card_Icc]
      omega
    simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_add 27 l 2).symm
  · intro z hz
    have hcell : cell i z = cell i z₀ := hz.trans hz₀.symm
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · intro c
      have hdist := quo_coord_sub_le hF hmat i hcell (Fin.castAdd 2 c)
      rw [glue_castAdd, glue_castAdd] at hdist
      exact floor_mem_Icc_of_abs_sub_le (M := 13) (by simpa using hdist)
    · intro c
      have hdist := quo_coord_sub_le hF hmat i hcell (Fin.natAdd l c)
      rw [glue_natAdd, glue_natAdd] at hdist
      exact floor_mem_Icc_of_abs_sub_le (M := 13) (by simpa using hdist)

private lemma bad1_le (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (i : ℕ) {θ : Θ} (hθ : θ ∈ F.good)
    (B : Mat l 2) {t : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ⊤) :
    σ (F.join θ B) {z : Z 3 2 |
      t * (σ (F.join θ B) (jointSet F i θ (cell i z) (cell i (F.quo θ z))) *
        F.out σ θ (cube i (cell i (F.quo θ z)))) <
      F.fib σ θ (jointSet F i θ (cell i z) (cell i (F.quo θ z))) *
        F.psi σ θ B (cube i (cell i (F.quo θ z)))} ≤
      t⁻¹ * σ (F.join θ B) univ := by
  classical
  have h16 : F.fib σ θ univ ≤ 16 := (fib_univ_le hF hσ h0 hθ).1
  let R : Ix 3 2 → Ix l 2 → Prop := fun X Y ↦
    t * (σ (F.join θ B) (jointSet F i θ X Y) * F.out σ θ (cube i Y)) <
      F.fib σ θ (jointSet F i θ X Y) * F.psi σ θ B (cube i Y)
  change σ (F.join θ B) {z | R (cell i z) (cell i (F.quo θ z))} ≤ _
  rw [measure_cell_event hF i θ (σ (F.join θ B)) R]
  have hpt : ∀ q : Ix 3 2 × Ix l 2,
      (if R q.1 q.2 then σ (F.join θ B) (jointSet F i θ q.1 q.2) else 0) ≤
        t⁻¹ * (F.fib σ θ (jointSet F i θ q.1 q.2) * F.psi σ θ B (cube i q.2) *
          (F.out σ θ (cube i q.2))⁻¹) := by
    rintro ⟨X, Y⟩
    split_ifs with hR
    · have hP_le : F.fib σ θ (jointSet F i θ X Y) ≤ F.out σ θ (cube i Y) := by
        rw [out_apply hF θ (measurableSet_cube' i Y)]
        exact measure_mono inter_subset_right
      have hPY0 : F.out σ θ (cube i Y) ≠ 0 := by
        intro h0'
        have hP0 : F.fib σ θ (jointSet F i θ X Y) = 0 :=
          le_antisymm (hP_le.trans h0'.le) zero_le
        simp only [R, hP0, zero_mul] at hR
        exact (not_lt.mpr zero_le) hR
      have hPYtop : F.out σ θ (cube i Y) ≠ ⊤ := by
        rw [out_apply hF θ (measurableSet_cube' i Y)]
        exact ne_top_of_le_ne_top (by norm_num : (16 : ℝ≥0∞) ≠ ⊤)
          ((measure_mono (subset_univ _)).trans h16)
      have hle : σ (F.join θ B) (jointSet F i θ X Y) * (t * F.out σ θ (cube i Y)) ≤
          F.fib σ θ (jointSet F i θ X Y) * F.psi σ θ B (cube i Y) := by
        simpa only [mul_left_comm, mul_assoc] using hR.le
      calc σ (F.join θ B) (jointSet F i θ X Y)
          = σ (F.join θ B) (jointSet F i θ X Y) *
              ((t * t⁻¹) * (F.out σ θ (cube i Y) * (F.out σ θ (cube i Y))⁻¹)) := by
            rw [ENNReal.mul_inv_cancel ht0 httop, ENNReal.mul_inv_cancel hPY0 hPYtop,
              mul_one, mul_one]
        _ = (σ (F.join θ B) (jointSet F i θ X Y) * (t * F.out σ θ (cube i Y))) *
              (t⁻¹ * (F.out σ θ (cube i Y))⁻¹) := by ring
        _ ≤ (F.fib σ θ (jointSet F i θ X Y) * F.psi σ θ B (cube i Y)) *
              (t⁻¹ * (F.out σ θ (cube i Y))⁻¹) := by gcongr
        _ = t⁻¹ * (F.fib σ θ (jointSet F i θ X Y) * F.psi σ θ B (cube i Y) *
              (F.out σ θ (cube i Y))⁻¹) := by ring
    · exact zero_le
  calc ∑' q : Ix 3 2 × Ix l 2,
          (if R q.1 q.2 then σ (F.join θ B) (jointSet F i θ q.1 q.2) else 0)
      ≤ ∑' q : Ix 3 2 × Ix l 2,
          t⁻¹ * (F.fib σ θ (jointSet F i θ q.1 q.2) * F.psi σ θ B (cube i q.2) *
            (F.out σ θ (cube i q.2))⁻¹) := ENNReal.tsum_le_tsum hpt
    _ = ∑' X : Ix 3 2, ∑' Y : Ix l 2,
          t⁻¹ * (F.fib σ θ (jointSet F i θ X Y) * F.psi σ θ B (cube i Y) *
            (F.out σ θ (cube i Y))⁻¹) := ENNReal.tsum_prod'
    _ = ∑' Y : Ix l 2, ∑' X : Ix 3 2,
          t⁻¹ * (F.fib σ θ (jointSet F i θ X Y) * F.psi σ θ B (cube i Y) *
            (F.out σ θ (cube i Y))⁻¹) := ENNReal.tsum_comm
    _ ≤ ∑' Y : Ix l 2, t⁻¹ * F.psi σ θ B (cube i Y) := by
        refine ENNReal.tsum_le_tsum fun Y ↦ ?_
        have hsumX : ∑' X : Ix 3 2, F.fib σ θ (jointSet F i θ X Y) = F.out σ θ (cube i Y) := by
          rw [tsum_jointSet_fst hF i θ (F.fib σ θ) Y, out_apply hF θ (measurableSet_cube' i Y)]
        have hPYtop : F.out σ θ (cube i Y) ≠ ⊤ := by
          rw [out_apply hF θ (measurableSet_cube' i Y)]
          exact ne_top_of_le_ne_top (by norm_num : (16 : ℝ≥0∞) ≠ ⊤)
            ((measure_mono (subset_univ _)).trans h16)
        calc ∑' X : Ix 3 2,
              t⁻¹ * (F.fib σ θ (jointSet F i θ X Y) * F.psi σ θ B (cube i Y) *
                (F.out σ θ (cube i Y))⁻¹)
            = t⁻¹ * ∑' X : Ix 3 2,
                (F.fib σ θ (jointSet F i θ X Y) *
                  (F.psi σ θ B (cube i Y) * (F.out σ θ (cube i Y))⁻¹)) := by
              rw [ENNReal.tsum_mul_left]
              congr 1
              exact tsum_congr fun X ↦ mul_assoc _ _ _
          _ = t⁻¹ * ((∑' X : Ix 3 2, F.fib σ θ (jointSet F i θ X Y)) *
                (F.psi σ θ B (cube i Y) * (F.out σ θ (cube i Y))⁻¹)) := by
              rw [ENNReal.tsum_mul_right]
          _ = t⁻¹ * (F.out σ θ (cube i Y) *
                (F.psi σ θ B (cube i Y) * (F.out σ θ (cube i Y))⁻¹)) := by
              rw [hsumX]
          _ ≤ t⁻¹ * F.psi σ θ B (cube i Y) := by
              gcongr
              by_cases hPY0 : F.out σ θ (cube i Y) = 0
              · simp [hPY0]
              · rw [← mul_assoc, mul_comm (F.out σ θ (cube i Y)), mul_assoc,
                  ENNReal.mul_inv_cancel hPY0 hPYtop, mul_one]
    _ = t⁻¹ * ∑' Y : Ix l 2, F.psi σ θ B (cube i Y) := ENNReal.tsum_mul_left
    _ = t⁻¹ * σ (F.join θ B) univ := by
        congr 1
        calc ∑' Y : Ix l 2, F.psi σ θ B (cube i Y)
            = ∑' Y : Ix l 2, σ (F.join θ B) (F.quo θ ⁻¹' cube i Y) :=
              tsum_congr fun Y ↦ psi_apply hF θ B (measurableSet_cube' i Y)
          _ = σ (F.join θ B) univ := tsum_preimage_cube hF i θ (σ (F.join θ B))

private lemma bad2_le (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (i : ℕ) {θ : Θ} (hθ : θ ∈ F.good)
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ⊤) :
    F.fib σ θ {z : Z 3 2 |
      t * F.fib σ θ (jointSet F i θ (cell i z) (cell i (F.quo θ z))) <
        F.fib σ θ (cube i (cell i z))} ≤
      ((27 ^ (l + 2) : ℕ) : ℝ≥0∞) * t⁻¹ * F.fib σ θ univ := by
  classical
  by_cases hmat : F.mat θ ∈ box j (l + 2) 4
  · let R : Ix 3 2 → Ix l 2 → Prop := fun X Y ↦
      t * F.fib σ θ (jointSet F i θ X Y) < F.fib σ θ (cube i X)
    change F.fib σ θ {z | R (cell i z) (cell i (F.quo θ z))} ≤ _
    rw [measure_cell_event hF i θ (F.fib σ θ) R, ENNReal.tsum_prod']
    have hX_le : ∀ X : Ix 3 2,
        (∑' Y : Ix l 2, if R X Y then F.fib σ θ (jointSet F i θ X Y) else 0) ≤
          (((27 ^ (l + 2) : ℕ) : ℝ≥0∞) * t⁻¹) * F.fib σ θ (cube i X) := by
      intro X
      by_cases hne : (cube (k := 3) (m := 2) i X).Nonempty
      · rcases hne with ⟨z₀, hz₀⟩
        obtain ⟨S, hScard, hSmem⟩ := exists_finset_quo_cells hF hmat i X z₀ hz₀
        have hY_le : ∀ Y : Ix l 2,
            (if R X Y then F.fib σ θ (jointSet F i θ X Y) else 0) ≤
              if Y ∈ S then t⁻¹ * F.fib σ θ (cube i X) else 0 := by
          intro Y
          by_cases hYS : Y ∈ S
          · rw [if_pos hYS]
            split_ifs with hR
            · have hRle : t * F.fib σ θ (jointSet F i θ X Y) ≤ F.fib σ θ (cube i X) := hR.le
              calc F.fib σ θ (jointSet F i θ X Y)
                  = t⁻¹ * (t * F.fib σ θ (jointSet F i θ X Y)) := by
                    rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 httop, one_mul]
                _ ≤ t⁻¹ * F.fib σ θ (cube i X) := by gcongr
            · exact zero_le
          · rw [if_neg hYS]
            have hempty : jointSet F i θ X Y = ∅ := by
              ext z
              simp only [mem_empty_iff_false, iff_false]
              rintro ⟨hzX, hzY⟩
              have hmem := hSmem z hzX
              change cell i (F.quo θ z) = Y at hzY
              rw [hzY] at hmem
              exact hYS hmem
            simp [hempty]
        calc (∑' Y : Ix l 2, if R X Y then F.fib σ θ (jointSet F i θ X Y) else 0)
            ≤ ∑' Y : Ix l 2, (if Y ∈ S then t⁻¹ * F.fib σ θ (cube i X) else 0) :=
              ENNReal.tsum_le_tsum hY_le
          _ = ∑ Y ∈ S, (if Y ∈ S then t⁻¹ * F.fib σ θ (cube i X) else 0) :=
              tsum_eq_sum fun Y hY ↦ if_neg hY
          _ = ∑ _Y ∈ S, (t⁻¹ * F.fib σ θ (cube i X)) :=
              Finset.sum_congr rfl fun Y hY ↦ if_pos hY
          _ = (S.card : ℝ≥0∞) * (t⁻¹ * F.fib σ θ (cube i X)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (((27 ^ (l + 2) : ℕ) : ℝ≥0∞) * t⁻¹) * F.fib σ θ (cube i X) := by
              rw [hScard, mul_assoc]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hzero : ∀ Y : Ix l 2,
            (if R X Y then F.fib σ θ (jointSet F i θ X Y) else 0) = 0 := by
          intro Y
          have hempty : jointSet F i θ X Y = ∅ := by simp [jointSet, hne]
          simp [hempty]
        simp [hzero]
    calc ∑' X : Ix 3 2, ∑' Y : Ix l 2,
            (if R X Y then F.fib σ θ (jointSet F i θ X Y) else 0)
        ≤ ∑' X : Ix 3 2, (((27 ^ (l + 2) : ℕ) : ℝ≥0∞) * t⁻¹) * F.fib σ θ (cube i X) :=
          ENNReal.tsum_le_tsum hX_le
      _ = (((27 ^ (l + 2) : ℕ) : ℝ≥0∞) * t⁻¹) * ∑' X : Ix 3 2, F.fib σ θ (cube i X) :=
          ENNReal.tsum_mul_left
      _ = (((27 ^ (l + 2) : ℕ) : ℝ≥0∞) * t⁻¹) * F.fib σ θ univ := by
          rw [tsum_cube_eq_univ i (F.fib σ θ)]
  · have hfib0 : F.fib σ θ = 0 := (fib_univ_le hF hσ h0 hθ).2 hmat
    simp [hfib0]

private lemma avg_univ_le (hσ : ∀ A, σ A univ ≤ 1) : avg σ univ ≤ 64 := by
  have hbind : avg σ univ = ∫⁻ A, σ A univ ∂(volume.restrict (box 3 2 1)) :=
    Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable
  have hle : avg σ univ ≤ volume (box 3 2 1) := by
    rw [hbind]
    calc ∫⁻ A, σ A univ ∂(volume.restrict (box 3 2 1))
        ≤ ∫⁻ _A, (1 : ℝ≥0∞) ∂(volume.restrict (box 3 2 1)) := lintegral_mono hσ
      _ = (volume.restrict (box 3 2 1)) univ := lintegral_one
      _ = volume (box 3 2 1) := Measure.restrict_apply_univ _
  have hbox : (box 3 2 1 : Set (Fin 2 → Fin 3 → ℝ)) =
      Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1 := by
    ext A
    constructor
    · intro h i _ j _
      exact abs_le.mp (h i j)
    · intro h i j
      exact abs_le.mpr (h i (mem_univ i) j (mem_univ j))
  have hvol : (volume : Measure (Mat 3 2)) (box 3 2 1) = 64 := by
    change (volume : Measure (Fin 2 → Fin 3 → ℝ)) (box 3 2 1) = 64
    rw [hbox, volume_pi_pi]
    simp only [volume_pi_pi, Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two,
      ENNReal.ofReal_ofNat, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  exact hle.trans hvol.le

/-- `S - (s - l) ≤ C - E`, up to a loss `ε > 0` and polynomial exceptions. -/
theorem entropy (hF : IsFib F) (hD : FiveData K σ d b C) {ε : ℝ} (hε : 0 < ε) :
    PolyExc fun i ↦ F.prob σ fun θ B z ↦
      (2 : ℝ) ^ ((i : ℝ) * ε) * (cm i (σ (F.join θ B)) z * cm i (F.out σ θ) (F.quo θ z)) <
        cm i (F.fib σ θ) z * cm i (F.psi σ θ B) (F.quo θ z) := by
  have hσ : ∀ A, σ A univ ≤ 1 := hD.test.mass_le
  have h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0 := hD.test.chart
  refine ⟨ε / 2, 512 * (1 + ((27 ^ (l + 2) : ℕ) : ℝ)), half_pos hε, fun i ↦ ?_⟩
  let Ev : Θ → Mat l 2 → Z 3 2 → Prop := fun θ B z ↦
    (2 : ℝ) ^ ((i : ℝ) * ε) * (cm i (σ (F.join θ B)) z * cm i (F.out σ θ) (F.quo θ z)) <
      cm i (F.fib σ θ) z * cm i (F.psi σ θ B) (F.quo θ z)
  let t : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * (ε / 2)))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((i : ℝ) * (ε / 2)) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have ht0 : t ≠ 0 := (ENNReal.ofReal_pos.mpr hpow_pos).ne'
  have httop : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht_sq : t * t = ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * ε)) := by
    rw [← ENNReal.ofReal_mul hpow_pos.le, ← Real.rpow_add zero_lt_two]
    congr 2; ring
  have ht_inv : t⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (ε / 2))) := by
    rw [← ENNReal.ofReal_inv_of_pos hpow_pos, ← Real.rpow_neg zero_le_two]
    congr 2; ring
  have hθ_bound : ∀ θ ∈ F.good,
      (∫⁻ B : Mat l 2, σ (F.join θ B) {z | Ev θ B z}) ≤
        ((1 + ((27 ^ (l + 2) : ℕ) : ℝ≥0∞)) * t⁻¹) * F.fib σ θ univ := by
    intro θ hθ
    have h16 : F.fib σ θ univ ≤ 16 := (fib_univ_le hF hσ h0 hθ).1
    let Bad1 : Mat l 2 → Set (Z 3 2) := fun B ↦ {z |
      t * (σ (F.join θ B) (jointSet F i θ (cell i z) (cell i (F.quo θ z))) *
        F.out σ θ (cube i (cell i (F.quo θ z)))) <
      F.fib σ θ (jointSet F i θ (cell i z) (cell i (F.quo θ z))) *
        F.psi σ θ B (cube i (cell i (F.quo θ z)))}
    let Bad2 : Set (Z 3 2) := {z |
      t * F.fib σ θ (jointSet F i θ (cell i z) (cell i (F.quo θ z))) <
        F.fib σ θ (cube i (cell i z))}
    have hB_le : ∀ B : Mat l 2,
        σ (F.join θ B) {z | Ev θ B z} ≤ t⁻¹ * σ (F.join θ B) univ + σ (F.join θ B) Bad2 := by
      intro B
      have hsub : {z | Ev θ B z} ⊆ Bad1 B ∪ Bad2 := by
        intro z hz
        by_contra hnot
        rw [mem_union, not_or] at hnot
        rcases hnot with ⟨hnot1, hnot2⟩
        have h1 : F.fib σ θ (jointSet F i θ (cell i z) (cell i (F.quo θ z))) *
            F.psi σ θ B (cube i (cell i (F.quo θ z))) ≤
            t * (σ (F.join θ B) (jointSet F i θ (cell i z) (cell i (F.quo θ z))) *
              F.out σ θ (cube i (cell i (F.quo θ z)))) := not_lt.mp hnot1
        have h2 : F.fib σ θ (cube i (cell i z)) ≤
            t * F.fib σ θ (jointSet F i θ (cell i z) (cell i (F.quo θ z))) :=
          not_lt.mp hnot2
        have hp : σ (F.join θ B) (jointSet F i θ (cell i z) (cell i (F.quo θ z))) ≤
            σ (F.join θ B) (cube i (cell i z)) := measure_mono inter_subset_left
        have hle : F.fib σ θ (cube i (cell i z)) *
              F.psi σ θ B (cube i (cell i (F.quo θ z))) ≤
            t * t * (σ (F.join θ B) (cube i (cell i z)) *
              F.out σ θ (cube i (cell i (F.quo θ z)))) := by
          calc F.fib σ θ (cube i (cell i z)) *
                F.psi σ θ B (cube i (cell i (F.quo θ z)))
              ≤ (t * F.fib σ θ (jointSet F i θ (cell i z) (cell i (F.quo θ z)))) *
                  F.psi σ θ B (cube i (cell i (F.quo θ z))) := by gcongr
            _ = t * (F.fib σ θ (jointSet F i θ (cell i z) (cell i (F.quo θ z))) *
                  F.psi σ θ B (cube i (cell i (F.quo θ z)))) := mul_assoc _ _ _
            _ ≤ t * (t * (σ (F.join θ B) (jointSet F i θ (cell i z) (cell i (F.quo θ z))) *
                  F.out σ θ (cube i (cell i (F.quo θ z))))) := by gcongr
            _ = t * t * (σ (F.join θ B) (jointSet F i θ (cell i z) (cell i (F.quo θ z))) *
                  F.out σ θ (cube i (cell i (F.quo θ z)))) := (mul_assoc _ _ _).symm
            _ ≤ t * t * (σ (F.join θ B) (cube i (cell i z)) *
                  F.out σ θ (cube i (cell i (F.quo θ z)))) := by gcongr
        have hLHS_nn : 0 ≤ (2 : ℝ) ^ ((i : ℝ) * ε) *
            (cm i (σ (F.join θ B)) z * cm i (F.out σ θ) (F.quo θ z)) :=
          mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have hlt : ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * ε) *
              (cm i (σ (F.join θ B)) z * cm i (F.out σ θ) (F.quo θ z))) <
            ENNReal.ofReal (cm i (F.fib σ θ) z * cm i (F.psi σ θ B) (F.quo θ z)) :=
          (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hLHS_nn hz)).mpr hz
        have hne_join : σ (F.join θ B) (cube i (cell i z)) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top
            ((measure_mono (subset_univ _)).trans (hσ _))
        have hne_psi : F.psi σ θ B (cube i (cell i (F.quo θ z))) ≠ ⊤ := by
          rw [psi_apply hF θ B (measurableSet_cube' i _)]
          exact ne_top_of_le_ne_top ENNReal.one_ne_top
            ((measure_mono (subset_univ _)).trans (hσ _))
        have hne_fib : F.fib σ θ (cube i (cell i z)) ≠ ⊤ :=
          ne_top_of_le_ne_top (by norm_num : (16 : ℝ≥0∞) ≠ ⊤)
            ((measure_mono (subset_univ _)).trans h16)
        have hne_out : F.out σ θ (cube i (cell i (F.quo θ z))) ≠ ⊤ := by
          rw [out_apply hF θ (measurableSet_cube' i _)]
          exact ne_top_of_le_ne_top (by norm_num : (16 : ℝ≥0∞) ≠ ⊤)
            ((measure_mono (subset_univ _)).trans h16)
        have hcm_nn : ∀ {k' m' : ℕ} (μ : Measure (Z k' m')) (w : Z k' m'), 0 ≤ cm i μ w :=
          fun _ _ ↦ ENNReal.toReal_nonneg
        rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos zero_lt_two _).le,
          ENNReal.ofReal_mul (hcm_nn (σ (F.join θ B)) z),
          ENNReal.ofReal_mul (hcm_nn (F.fib σ θ) z), ← ht_sq] at hlt
        have hc1 : ENNReal.ofReal (cm i (σ (F.join θ B)) z) =
            σ (F.join θ B) (cube i (cell i z)) := ENNReal.ofReal_toReal hne_join
        have hc2 : ENNReal.ofReal (cm i (F.out σ θ) (F.quo θ z)) =
            F.out σ θ (cube i (cell i (F.quo θ z))) := ENNReal.ofReal_toReal hne_out
        have hc3 : ENNReal.ofReal (cm i (F.fib σ θ) z) =
            F.fib σ θ (cube i (cell i z)) := ENNReal.ofReal_toReal hne_fib
        have hc4 : ENNReal.ofReal (cm i (F.psi σ θ B) (F.quo θ z)) =
            F.psi σ θ B (cube i (cell i (F.quo θ z))) := ENNReal.ofReal_toReal hne_psi
        rw [hc1, hc2, hc3, hc4] at hlt
        exact not_lt_of_ge hle hlt
      calc σ (F.join θ B) {z | Ev θ B z}
          ≤ σ (F.join θ B) (Bad1 B ∪ Bad2) := measure_mono hsub
        _ ≤ σ (F.join θ B) (Bad1 B) + σ (F.join θ B) Bad2 := measure_union_le _ _
        _ ≤ t⁻¹ * σ (F.join θ B) univ + σ (F.join θ B) Bad2 := by
            gcongr
            exact bad1_le hF hσ h0 i hθ B ht0 httop
    have hBad2_meas : MeasurableSet Bad2 :=
      measurableSet_cell_event hF i θ (fun X Y ↦ t * F.fib σ θ (jointSet F i θ X Y) <
        F.fib σ θ (cube i X))
    calc (∫⁻ B : Mat l 2, σ (F.join θ B) {z | Ev θ B z})
        ≤ ∫⁻ B : Mat l 2, (t⁻¹ * σ (F.join θ B) univ + σ (F.join θ B) Bad2) :=
          lintegral_mono hB_le
      _ = (∫⁻ B : Mat l 2, t⁻¹ * σ (F.join θ B) univ) +
            ∫⁻ B : Mat l 2, σ (F.join θ B) Bad2 :=
          lintegral_add_left ((measurable_join_apply hF θ MeasurableSet.univ).const_mul t⁻¹) _
      _ = t⁻¹ * (∫⁻ B : Mat l 2, σ (F.join θ B) univ) + F.fib σ θ Bad2 := by
          rw [lintegral_const_mul t⁻¹ (measurable_join_apply hF θ MeasurableSet.univ),
            ← fib_apply hF θ hBad2_meas]
      _ = t⁻¹ * F.fib σ θ univ + F.fib σ θ Bad2 := by
          rw [← fib_apply hF θ MeasurableSet.univ]
      _ ≤ t⁻¹ * F.fib σ θ univ + ((27 ^ (l + 2) : ℕ) : ℝ≥0∞) * t⁻¹ * F.fib σ θ univ := by
          gcongr
          exact bad2_le hF hσ h0 i hθ ht0 httop
      _ = ((1 + ((27 ^ (l + 2) : ℕ) : ℝ≥0∞)) * t⁻¹) * F.fib σ θ univ := by ring
  have hgood_ae : ∀ᵐ θ ∂F.dir, θ ∈ F.good := ae_iff.mpr hF.dir_good
  have hfib_int : ∫⁻ θ, F.fib σ θ univ ∂F.dir ≤ 512 := by
    have h1 : F.prob σ (fun _ _ z ↦ z ∈ (univ : Set (Z 3 2))) =
        ∫⁻ θ, F.fib σ θ univ ∂F.dir := by
      simpa using prob_eq_fib hF hσ (Ev := fun _ z ↦ z ∈ (univ : Set (Z 3 2)))
        (by simpa using MeasurableSet.univ)
    obtain ⟨c, _, hc8, hcS⟩ := prob_point hF h0
    rw [← h1, hcS univ MeasurableSet.univ]
    have havg : avg σ univ ≤ 64 := avg_univ_le hσ
    calc c * avg σ univ
        ≤ 8 * 64 := by gcongr
      _ = 512 := by norm_num
  have hC : (1 + ((27 ^ (l + 2) : ℕ) : ℝ≥0∞)) * 512 =
      ENNReal.ofReal (512 * (1 + ((27 ^ (l + 2) : ℕ) : ℝ))) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 512),
      ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _), mul_comm]
    simp
  calc F.prob σ Ev
      ≤ ∫⁻ θ, ((1 + ((27 ^ (l + 2) : ℕ) : ℝ≥0∞)) * t⁻¹) * F.fib σ θ univ ∂F.dir :=
        lintegral_mono_ae (hgood_ae.mono hθ_bound)
    _ = ((1 + ((27 ^ (l + 2) : ℕ) : ℝ≥0∞)) * t⁻¹) * ∫⁻ θ, F.fib σ θ univ ∂F.dir :=
        lintegral_const_mul _ ((Measure.measurable_coe MeasurableSet.univ).comp
          (measurable_fib hF hσ))
    _ ≤ ((1 + ((27 ^ (l + 2) : ℕ) : ℝ≥0∞)) * t⁻¹) * 512 := by gcongr
    _ = ((1 + ((27 ^ (l + 2) : ℕ) : ℝ≥0∞)) * 512) * t⁻¹ := by ring
    _ = ENNReal.ofReal (512 * (1 + ((27 ^ (l + 2) : ℕ) : ℝ))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (ε / 2))) := by rw [hC, ht_inv]
    _ = ENNReal.ofReal (512 * (1 + ((27 ^ (l + 2) : ℕ) : ℝ)) *
          (2 : ℝ) ^ (-(i : ℝ) * (ε / 2))) :=
        (ENNReal.ofReal_mul (by positivity)).symm

end KPlane
