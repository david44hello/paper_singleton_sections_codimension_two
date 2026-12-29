-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LADefs

/-!
# The annular estimate: pairs that are dense for few rotations

The Fourier integral over the output space is an average over hyperplanes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-! ### Coordinate embeddings, rotations, and boxes -/

private lemma continuous_PA' (A : Mat k m) : Continuous (PA A) :=
  la_cont_PA continuous_const continuous_id

private noncomputable def emb (η : E j) : E (j + 1) :=
  WithLp.toLp 2 (Fin.cons (0 : ℝ) fun i ↦ η i)

private noncomputable def embLin : E j →ₗ[ℝ] E (j + 1) where
  toFun := emb
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun l ↦ ?_) i <;> simp [emb]
  map_smul' c x := by
    ext i
    refine Fin.cases ?_ (fun l ↦ ?_) i <;> simp [emb]

private lemma continuous_emb : Continuous (emb (j := j)) :=
  (embLin (j := j)).continuous_of_finiteDimensional

private lemma norm_emb (η : E j) : ‖emb η‖ = ‖η‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [emb, Fin.sum_univ_succ]

private lemma inner_emb (y : E (j + 1)) (η : E j) :
    inner ℝ y (emb η) = inner ℝ (tailE y) η := by
  simp [PiLp.inner_apply, emb, tailE, Fin.sum_univ_succ]

private lemma rot_inv_cancel (Q : OO j) (y : E (j + 1)) : rot Q (rot Q⁻¹ y) = y :=
  (orthIso Q).apply_symm_apply y

private lemma rot_cancel_inv (Q : OO j) (y : E (j + 1)) : rot Q⁻¹ (rot Q y) = y :=
  (orthIso Q).symm_apply_apply y

private lemma norm_rot (Q : OO j) (y : E (j + 1)) : ‖rot Q y‖ = ‖y‖ :=
  (orthIso Q).norm_map y

private lemma inner_rot_inv_emb (Q : OO j) (y : E (j + 1)) (η : E j) :
    inner ℝ y (rot Q⁻¹ (emb η)) = inner ℝ (tailE (rot Q y)) η := by
  have h1 := (orthIso Q).inner_map_map y (rot Q⁻¹ (emb η))
  change inner ℝ (rot Q y) (rot Q (rot Q⁻¹ (emb η))) = inner ℝ y (rot Q⁻¹ (emb η)) at h1
  rw [← h1, rot_inv_cancel, inner_emb]

private lemma norm_rot_inv_emb (Q : OO j) (η : E j) : ‖rot Q⁻¹ (emb η)‖ = ‖η‖ := by
  rw [norm_rot, norm_emb]

private lemma gfull_rot_inv_emb (M : ℕ) (r : ℝ) (Q : OO j) (η : E j) :
    gfull M r (rot Q⁻¹ (emb η)) = gfull M r η := by
  simp [gfull, norm_rot_inv_emb]

private lemma rotMat_inv_cancel (Q : OO j) (A : Mat k (j + 1)) :
    rotMat Q (rotMat Q⁻¹ A) = A := by
  change (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
    (star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) * A) = A
  rw [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp Q.2, Matrix.one_mul]

private lemma rotMat_cancel_inv (Q : OO j) (A : Mat k (j + 1)) :
    rotMat Q⁻¹ (rotMat Q A) = A := by
  change star (Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) *
    ((Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) * A) = A
  rw [← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul]

private lemma stack_zero (B : E k) (w : Mat k j) (l : Fin k) : stack B w 0 l = B l := rfl

private lemma stack_succ (B : E k) (w : Mat k j) (i : Fin j) (l : Fin k) :
    stack B w i.succ l = w i l := rfl

private lemma lowRows_stack (B : E k) (w : Mat k j) : lowRows (stack B w) = w := by
  ext i l
  rfl

private lemma toEuclideanLin_apply_coord {n l : ℕ} (M : Matrix (Fin n) (Fin l) ℝ) (x : E l)
    (a : Fin n) : Matrix.toEuclideanLin M x a = ∑ b, M a b * x b := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma rot_toEuclideanLin (Q : OO j) (A : Mat k (j + 1)) (u : E k) :
    rot Q (Matrix.toEuclideanLin A u) = Matrix.toEuclideanLin (rotMat Q A) u := by
  ext a
  simp only [rot, rotMat, toEuclideanLin_apply_coord, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext b; congr 1; ext c; ring

private noncomputable def piHyp (Q : OO j) (w : Mat k j) (z : Z k (j + 1)) : E j :=
  tailE (rot Q z.2) - Matrix.toEuclideanLin w z.1

private lemma tailE_rot_PA_backMat (Q : OO j) (w : Mat k j) (B : E k) (z : Z k (j + 1)) :
    tailE (rot Q (PA (backMat Q w B) z)) = piHyp Q w z := by
  have h1 : rot Q (PA (backMat Q w B) z) =
      rot Q z.2 - Matrix.toEuclideanLin (stack B w) z.1 := by
    simp only [PA, rot, map_sub]
    congr 1
    change rot Q (Matrix.toEuclideanLin (backMat Q w B) z.1) = _
    rw [rot_toEuclideanLin, backMat, rotMat_inv_cancel]
  rw [h1]
  ext i
  simp only [piHyp, tailE, PiLp.sub_apply, toEuclideanLin_apply_coord, stack_succ]

private def boxB (k j : ℕ) : Set (E k) :=
  {B : E k | ∀ i, |B i| ≤ √((j : ℝ) + 1)}

private lemma rotMat_mem_box (Q : OO j) {b : ℝ} (hb : 0 ≤ b) {A : Mat k (j + 1)}
    (hA : A ∈ box k (j + 1) b) : rotMat Q A ∈ box k (j + 1) (√((j : ℝ) + 1) * b) := by
  intro a l
  have hrow : ∑ c : Fin (j + 1), |(Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a c| ^ 2 = 1 := by
    have hQ := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp Q.2) a) a
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, sq_abs, sq] using hQ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (j + 1)))
    (fun c ↦ |(Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a c|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hrow, one_mul, Nat.cast_add, Nat.cast_one] at hcs
  have hsum : ∑ c : Fin (j + 1), |(Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a c| ≤
      √((j : ℝ) + 1) := Real.le_sqrt_of_sq_le hcs
  calc |(rotMat Q A) a l|
      = |∑ c, (Q : Matrix _ _ _) a c * A c l| := by simp [rotMat, Matrix.mul_apply]
    _ ≤ ∑ c, |(Q : Matrix _ _ _) a c * A c l| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c, |(Q : Matrix _ _ _) a c| * |A c l| := by simp [abs_mul]
    _ ≤ ∑ c, |(Q : Matrix _ _ _) a c| * b :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hA c l) (abs_nonneg _)
    _ = (∑ c, |(Q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ) a c|) * b :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ √((j : ℝ) + 1) * b := mul_le_mul_of_nonneg_right hsum hb

private lemma backMat_mem_box (Q : OO j) {B : E k} {w : Mat k j}
    (hB : B ∈ boxB k j) (hw : w ∈ box k j (√((j : ℝ) + 1))) :
    backMat Q w B ∈ box k (j + 1) ((j : ℝ) + 1) := by
  have hst : stack B w ∈ box k (j + 1) (√((j : ℝ) + 1)) := by
    intro a l
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · exact hB l
    · exact hw i l
  have h := rotMat_mem_box Q⁻¹ (Real.sqrt_nonneg _) hst
  have hsq : √((j : ℝ) + 1) * √((j : ℝ) + 1) = (j : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  simpa [backMat, hsq] using h

private lemma box_eq_pi (k m : ℕ) (b : ℝ) :
    box k m b = Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin k ↦ Set.Icc (-b) b := by
  ext A
  constructor
  · intro h i _ l _
    exact abs_le.mp (h i l)
  · intro h i l
    exact abs_le.mpr (h i trivial l trivial)

private lemma measurableSet_box' (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) := by
  rw [box_eq_pi]
  exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma volume_box (k m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (volume : Measure (Mat k m)) (box k m b) = ENNReal.ofReal ((2 * b) ^ (m * k)) := by
  change (volume : Measure (Fin m → Fin k → ℝ)) (box k m b) = _
  rw [box_eq_pi, MeasureTheory.volume_pi_pi]
  simp_rw [MeasureTheory.volume_pi_pi, Real.volume_Icc]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm k m, ENNReal.ofReal_pow (by positivity)]

private lemma measurableSet_boxB (k j : ℕ) : MeasurableSet (boxB k j) := by
  have heq : boxB k j = ⋂ i : Fin k, {B : E k | |B i| ≤ √((j : ℝ) + 1)} := by
    ext B; simp [boxB]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hc : Continuous fun B : E k ↦ |B i| := continuous_abs.comp (EuclideanSpace.proj i).continuous
  exact isClosed_le hc continuous_const |>.measurableSet

private lemma volume_boxB_pos_lt_top (k j : ℕ) :
    0 < (volume : Measure (E k)) (boxB k j) ∧ (volume : Measure (E k)) (boxB k j) < ⊤ := by
  constructor
  · have hsub : Metric.ball (0 : E k) 1 ⊆ boxB k j := by
      intro B hB i
      rw [Metric.mem_ball, dist_zero_right] at hB
      have hi : |B i| ≤ ‖B‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le B i
      have h1 : (1 : ℝ) ≤ √((j : ℝ) + 1) :=
        Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      linarith
    exact (Metric.measure_ball_pos volume (0 : E k) zero_lt_one).trans_le (measure_mono hsub)
  · have hsub : boxB k j ⊆ Metric.closedBall (0 : E k) (√(k : ℝ) * √((j : ℝ) + 1)) := by
      intro B hB
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖B‖ ^ 2 ≤ (√(k : ℝ) * √((j : ℝ) + 1)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k),
          Real.sq_sqrt (by positivity)]
        calc ∑ i : Fin k, ‖B i‖ ^ 2
            ≤ ∑ _i : Fin k, ((j : ℝ) + 1) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.norm_eq_abs]
              calc |B i| ^ 2 ≤ (√((j : ℝ) + 1)) ^ 2 := by gcongr; exact hB i
                _ = (j : ℝ) + 1 := Real.sq_sqrt (by positivity)
          _ = (k : ℝ) * ((j : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (sq_le_sq₀ (norm_nonneg B) (by positivity)).mp hsq
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

/-! ### Scalar, series, and AM-GM Cauchy-Schwarz bounds -/

private lemma tsum_ofReal_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ D * Real.exp (-c * (n : ℝ) ^ 2)) ≤
        ENNReal.ofReal K := by
  set m : ℕ := Nat.ceil (max D 0)
  have hDm : D ≤ (m : ℝ) := (le_max_left D 0).trans (Nat.le_ceil _)
  obtain ⟨B, hB0, hB⟩ := la_poly (half_pos hc) m
  set C₀ : ℝ := (2 : ℝ) ^ m * B + 1
  have hC₀ : 0 ≤ C₀ := by positivity
  set q : ℝ := Real.exp (-(c / 2))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨C₀ * (1 - q)⁻¹, by positivity, ?_⟩
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal (((n : ℝ) + 1) ^ D * Real.exp (-c * (n : ℝ) ^ 2)) ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal q) ^ n := by
    intro n
    rw [← ENNReal.ofReal_pow hq0, ← ENNReal.ofReal_mul hC₀]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ((n : ℝ) + 1) ^ D ≤ ((n : ℝ) + 1) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hDm
    have h2 : Real.exp (-c * (n : ℝ) ^ 2) =
        Real.exp (-(c / 2 * (n : ℝ) ^ 2)) * Real.exp (-(c / 2 * (n : ℝ) ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : ((n : ℝ) + 1) ^ m * Real.exp (-(c / 2 * (n : ℝ) ^ 2)) ≤ C₀ := by
      rcases n with _ | n
      · simp [C₀]; positivity
      · have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        have hn2 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith
        have hpow : (((n + 1 : ℕ) : ℝ) + 1) ^ m ≤ (2 : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ m := by
          calc (((n + 1 : ℕ) : ℝ) + 1) ^ m ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ m := by gcongr
            _ = (2 : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ m := by rw [mul_pow]
        have hpoly := hB ((n + 1 : ℕ) : ℝ) (by positivity)
        calc (((n + 1 : ℕ) : ℝ) + 1) ^ m * Real.exp (-(c / 2 * ((n + 1 : ℕ) : ℝ) ^ 2))
            ≤ (2 : ℝ) ^ m * (((n + 1 : ℕ) : ℝ) ^ m *
                Real.exp (-(c / 2 * ((n + 1 : ℕ) : ℝ) ^ 2))) := by
              rw [← mul_assoc]; gcongr
          _ ≤ (2 : ℝ) ^ m * B := by gcongr
          _ ≤ C₀ := by linarith
    have h4 : Real.exp (-(c / 2 * (n : ℝ) ^ 2)) ≤ q ^ n := by
      rw [show q ^ n = Real.exp (-(c / 2) * (n : ℝ)) by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      apply Real.exp_le_exp.mpr
      have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases n with _ | n
        · simp
        · have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
      nlinarith
    calc ((n : ℝ) + 1) ^ D * Real.exp (-c * (n : ℝ) ^ 2)
        ≤ ((n : ℝ) + 1) ^ m * Real.exp (-c * (n : ℝ) ^ 2) := by gcongr
      _ = (((n : ℝ) + 1) ^ m * Real.exp (-(c / 2 * (n : ℝ) ^ 2))) *
            Real.exp (-(c / 2 * (n : ℝ) ^ 2)) := by rw [h2]; ring
      _ ≤ C₀ * q ^ n := by gcongr
  calc ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ D * Real.exp (-c * (n : ℝ) ^ 2))
      ≤ ∑' n : ℕ, ENNReal.ofReal C₀ * (ENNReal.ofReal q) ^ n := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal C₀ * ∑' n : ℕ, (ENNReal.ofReal q) ^ n := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal C₀ * (1 - ENNReal.ofReal q)⁻¹ := by rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (C₀ * (1 - q)⁻¹) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq0,
          ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul hC₀]

private lemma abs_gfull_le_se_weight (M : ℕ) :
    ∃ C s : ℝ, 0 ≤ C ∧ 0 < s ∧ ∀ r : ℝ, 0 < r → ∀ ξ : E (j + 1),
      |gfull M r ξ| ≤ C * ((s * r) ^ 2 * ‖ξ‖ ^ 2) ^ (2 * (M / 2)) *
        Real.exp (-(4 : ℝ)⁻¹ ^ (M / 2) * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2) := by
  set M' := M / 2
  have hM'1 : 2 * M' ≤ M := by omega
  have hM'le : M' ≤ M := by omega
  obtain ⟨C_M, hCM, hgM⟩ := abs_gM_le M
  set s : ℝ := √((4 : ℝ)⁻¹ ^ (M - M') / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (4 : ℝ)⁻¹ ^ (M - M') / 2 := Real.sq_sqrt (by positivity)
  obtain ⟨B, hB0, hB⟩ := la_poly (q := (4 : ℝ)⁻¹ ^ M / 2) (by positivity) (2 * (M - 2 * M'))
  refine ⟨C_M * B * (2 * s ^ 2)⁻¹ ^ (2 * M'), s, by positivity, hs, ?_⟩
  intro r hr ξ
  set x : ℝ := r ^ 2 * ‖ξ‖ ^ 2 / 2
  have hx : 0 ≤ x := by positivity
  have hpowM : x ^ M = x ^ (2 * M') * x ^ (M - 2 * M') := by
    rw [← pow_add]; congr 1; omega
  have h4pow : (4 : ℝ)⁻¹ ^ M' * (4 : ℝ)⁻¹ ^ (M - M') = (4 : ℝ)⁻¹ ^ M := by
    rw [← pow_add]; congr 1; omega
  have hexp : Real.exp (-(4 : ℝ)⁻¹ ^ M * x) =
      Real.exp (-((4 : ℝ)⁻¹ ^ M / 2 * (√x) ^ 2)) *
        Real.exp (-(4 : ℝ)⁻¹ ^ M' * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2) := by
    rw [← Real.exp_add, Real.sq_sqrt hx]
    congr 1
    rw [mul_pow, hs2]
    calc -(4 : ℝ)⁻¹ ^ M * x
        = -((4 : ℝ)⁻¹ ^ M / 2 * x) + -((4 : ℝ)⁻¹ ^ M' * (4 : ℝ)⁻¹ ^ (M - M')) * (r ^ 2 * ‖ξ‖ ^ 2 / 4) := by
          rw [h4pow]; dsimp only [x]; ring
      _ = -((4 : ℝ)⁻¹ ^ M / 2 * x) +
            -(4 : ℝ)⁻¹ ^ M' * ((4 : ℝ)⁻¹ ^ (M - M') / 2 * r ^ 2 * ‖ξ‖ ^ 2) / 2 := by ring
  have hpoly : x ^ (M - 2 * M') * Real.exp (-((4 : ℝ)⁻¹ ^ M / 2 * (√x) ^ 2)) ≤ B := by
    have := hB (√x) (Real.sqrt_nonneg x)
    rw [pow_mul, Real.sq_sqrt hx] at this
    rwa [Real.sq_sqrt hx]
  have hx2 : x ^ (2 * M') = (2 * s ^ 2)⁻¹ ^ (2 * M') * ((s * r) ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') := by
    rw [← mul_pow]
    congr 1
    have hs2ne : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'
    dsimp only [x]
    field_simp
  calc |gfull M r ξ|
      = |gM M x| := rfl
    _ ≤ C_M * x ^ M * Real.exp (-(4 : ℝ)⁻¹ ^ M * x) := hgM x hx
    _ = C_M * x ^ (2 * M') * (x ^ (M - 2 * M') * Real.exp (-((4 : ℝ)⁻¹ ^ M / 2 * (√x) ^ 2))) *
          Real.exp (-(4 : ℝ)⁻¹ ^ M' * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2) := by
        rw [hpowM, hexp]; ring
    _ ≤ C_M * x ^ (2 * M') * B *
          Real.exp (-(4 : ℝ)⁻¹ ^ M' * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2) := by
        gcongr
    _ = C_M * B * (2 * s ^ 2)⁻¹ ^ (2 * M') * ((s * r) ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
          Real.exp (-(4 : ℝ)⁻¹ ^ M' * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2) := by
        rw [hx2]; ring

private lemma norm_mul_abs_gfull_le (M : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ r : ℝ, 0 < r → ∀ η : E j,
      ‖η‖ * |gfull M r η| ≤ C * r⁻¹ * Real.exp (-c * r ^ 2 * ‖η‖ ^ 2) := by
  obtain ⟨C_M, hCM, hgM⟩ := abs_gM_le M
  set c : ℝ := (4 : ℝ)⁻¹ ^ M / 4
  have hc : 0 < c := by positivity
  obtain ⟨B, hB0, hB⟩ := la_poly hc (2 * M + 1)
  refine ⟨C_M * (2 : ℝ)⁻¹ ^ M * B, c, by positivity, hc, ?_⟩
  intro r hr η
  set u : ℝ := r * ‖η‖
  have hu : 0 ≤ u := by positivity
  have hx : r ^ 2 * ‖η‖ ^ 2 / 2 = (2 : ℝ)⁻¹ * u ^ 2 := by dsimp only [u]; ring
  have h1 := hgM (r ^ 2 * ‖η‖ ^ 2 / 2) (by positivity)
  have hpoly := hB u hu
  have hexp : Real.exp (-(4 : ℝ)⁻¹ ^ M * (r ^ 2 * ‖η‖ ^ 2 / 2)) =
      Real.exp (-(c * u ^ 2)) * Real.exp (-c * r ^ 2 * ‖η‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c, u]; ring
  have hnorm : ‖η‖ = r⁻¹ * u := by
    have hrne : r ≠ 0 := hr.ne'
    dsimp only [u]; field_simp
  calc ‖η‖ * |gfull M r η|
      ≤ ‖η‖ * (C_M * (r ^ 2 * ‖η‖ ^ 2 / 2) ^ M *
          Real.exp (-(4 : ℝ)⁻¹ ^ M * (r ^ 2 * ‖η‖ ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (r⁻¹ * u) * (C_M * ((2 : ℝ)⁻¹ * u ^ 2) ^ M *
          (Real.exp (-(c * u ^ 2)) * Real.exp (-c * r ^ 2 * ‖η‖ ^ 2))) := by
        rw [hexp, hx, ← hnorm]
    _ = C_M * (2 : ℝ)⁻¹ ^ M * r⁻¹ * (u ^ (2 * M + 1) * Real.exp (-(c * u ^ 2))) *
          Real.exp (-c * r ^ 2 * ‖η‖ ^ 2) := by
        rw [mul_pow, show u ^ (2 * M + 1) = (u ^ 2) ^ M * u by rw [pow_succ, pow_mul]]; ring
    _ ≤ C_M * (2 : ℝ)⁻¹ ^ M * r⁻¹ * B * Real.exp (-c * r ^ 2 * ‖η‖ ^ 2) := by gcongr
    _ = C_M * (2 : ℝ)⁻¹ ^ M * B * r⁻¹ * Real.exp (-c * r ^ 2 * ‖η‖ ^ 2) := by ring

private lemma ennreal_two_mul_le {a b : ℝ≥0∞} {t : ℝ} (ht : 0 < t) :
    2 * (a * b) ≤ ENNReal.ofReal t * a ^ 2 + ENNReal.ofReal t⁻¹ * b ^ 2 := by
  by_cases ha : a = ⊤
  · subst ha
    by_cases hb : b = 0
    · simp [hb]
    · have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
      simp [sq, ENNReal.mul_top ht0]
  by_cases hb : b = ⊤
  · subst hb
    by_cases ha0 : a = 0
    · simp [ha0]
    · have hti : ENNReal.ofReal t⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr ht)).ne'
      simp [sq, ENNReal.mul_top hti]
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
  set x := a.toReal
  set y := b.toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hy : 0 ≤ y := ENNReal.toReal_nonneg
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2eq, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow hy,
    ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (inv_pos.mpr ht).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsq : 0 ≤ (t * x - y) ^ 2 := sq_nonneg _
  have h1 : 2 * t * (x * y) ≤ t ^ 2 * x ^ 2 + y ^ 2 := by nlinarith
  have h2 := div_le_div_of_nonneg_right h1 ht.le
  have htne : t ≠ 0 := ht.ne'
  calc (2 : ℝ) * (x * y) = (2 * t * (x * y)) / t := by field_simp
    _ ≤ (t ^ 2 * x ^ 2 + y ^ 2) / t := h2
    _ = t * x ^ 2 + t⁻¹ * y ^ 2 := by field_simp

private lemma lintegral_sum_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N : ℕ} {f g : Fin N → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∑ i, ∫⁻ x, f i x ^ 2 ∂μ ≤ ENNReal.ofReal A)
    (h2 : ∑ i, ∫⁻ x, g i x ^ 2 ∂μ ≤ ENNReal.ofReal B) :
    ∑ i, ∫⁻ x, f i x * g i x ∂μ ≤ ENNReal.ofReal (√A * √B) := by
  by_cases hA0 : A = 0
  · subst hA0
    simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff,
      Finset.mem_univ, true_implies] at h1
    have hzero : ∀ i, ∫⁻ x, f i x * g i x ∂μ = 0 := by
      intro i
      have hae := (lintegral_eq_zero_iff ((hf i).pow_const 2)).mp (h1 i)
      refine (lintegral_eq_zero_iff ((hf i).mul (hg i))).mpr ?_
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero] at hx
      simp [hx]
    simp [hzero]
  by_cases hB0 : B = 0
  · subst hB0
    simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff,
      Finset.mem_univ, true_implies] at h2
    have hzero : ∀ i, ∫⁻ x, f i x * g i x ∂μ = 0 := by
      intro i
      have hae := (lintegral_eq_zero_iff ((hg i).pow_const 2)).mp (h2 i)
      refine (lintegral_eq_zero_iff ((hf i).mul (hg i))).mpr ?_
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero] at hx
      simp [hx]
    simp [hzero]
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  set t : ℝ := √B / √A
  have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hBp) (Real.sqrt_pos.mpr hAp)
  have h2le : 2 * ∑ i, ∫⁻ x, f i x * g i x ∂μ ≤ 2 * ENNReal.ofReal (√A * √B) := by
    calc 2 * ∑ i, ∫⁻ x, f i x * g i x ∂μ
        = ∑ i, ∫⁻ x, 2 * (f i x * g i x) ∂μ := by
          rw [Finset.mul_sum]
          congr 1; ext i
          exact (lintegral_const_mul _ ((hf i).mul (hg i))).symm
      _ ≤ ∑ i, ∫⁻ x, (ENNReal.ofReal t * f i x ^ 2 + ENNReal.ofReal t⁻¹ * g i x ^ 2) ∂μ := by
          gcongr with i
          exact ennreal_two_mul_le ht
      _ = ENNReal.ofReal t * (∑ i, ∫⁻ x, f i x ^ 2 ∂μ) +
            ENNReal.ofReal t⁻¹ * (∑ i, ∫⁻ x, g i x ^ 2 ∂μ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lintegral_add_left (((hf i).pow_const 2).const_mul _),
            lintegral_const_mul _ ((hf i).pow_const 2),
            lintegral_const_mul _ ((hg i).pow_const 2)]
      _ ≤ ENNReal.ofReal t * ENNReal.ofReal A + ENNReal.ofReal t⁻¹ * ENNReal.ofReal B := by
          gcongr
      _ = ENNReal.ofReal (t * A + t⁻¹ * B) := by
          rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (inv_pos.mpr ht).le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = 2 * ENNReal.ofReal (√A * √B) := by
          have hAB : t * A + t⁻¹ * B = 2 * (√A * √B) := by
            have hsA : √A ^ 2 = A := Real.sq_sqrt hA
            have hsB : √B ^ 2 = B := Real.sq_sqrt hB
            have hsAne : √A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
            have hsBne : √B ≠ 0 := (Real.sqrt_pos.mpr hBp).ne'
            dsimp only [t]
            field_simp
            nlinarith
          rw [hAB, ENNReal.ofReal_mul (by norm_num)]
          norm_num
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2le

private lemma weighted_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {N : ℕ}
    {u : α → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) {F G : Fin N → α → ℂ}
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∑ i, ∫⁻ x, ENNReal.ofReal (u x * ‖F i x‖ ^ 2) ∂μ ≤ ENNReal.ofReal A)
    (h2 : ∑ i, ∫⁻ x, ENNReal.ofReal (u x * ‖G i x‖ ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    ∑ i, ∫⁻ x, ENNReal.ofReal (u x) * ‖F i x‖ₑ * ‖G i x‖ₑ ∂μ ≤ ENNReal.ofReal (√A * √B) := by
  have hs : Measurable fun x ↦ ENNReal.ofReal (√(u x)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hu)
  have hsq : ∀ x, ENNReal.ofReal (√(u x)) * ENNReal.ofReal (√(u x)) = ENNReal.ofReal (u x) :=
    fun x ↦ by rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (hu0 x)]
  have hpt : ∀ (z : ℂ) (x : α),
      (ENNReal.ofReal (√(u x)) * ‖z‖ₑ) ^ 2 = ENNReal.ofReal (u x * ‖z‖ ^ 2) := by
    intro z x
    rw [mul_pow, sq (ENNReal.ofReal _), hsq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (hu0 x)]
  have h := lintegral_sum_mul_le_sqrt (μ := μ)
    (f := fun i x ↦ ENNReal.ofReal (√(u x)) * ‖F i x‖ₑ)
    (g := fun i x ↦ ENNReal.ofReal (√(u x)) * ‖G i x‖ₑ)
    (fun i ↦ hs.mul (hF i).enorm) (fun i ↦ hs.mul (hG i).enorm) hA hB
    (by simpa only [hpt] using h1) (by simpa only [hpt] using h2)
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ ↦ lintegral_congr fun x ↦ ?_
  rw [← hsq x]; ring

/-! ### Source bound (S1) -/

private lemma norm_charFun_le {n : ℕ} (α : Measure (E n)) [IsFiniteMeasure α] (ξ : E n) :
    ‖charFun α ξ‖ ≤ α.real univ := by
  exact MeasureTheory.norm_charFun_le ξ

private lemma continuous_charFun_PA (ρ : Measure (Z k m)) [IsFiniteMeasure ρ] :
    Continuous fun p : Mat k m × E m ↦ charFun (ρ.map (PA p.1)) p.2 := by
  have heq : (fun p : Mat k m × E m ↦ charFun (ρ.map (PA p.1)) p.2) =
      fun p ↦ ∫ z, Complex.exp (((inner ℝ (PA p.1 z) p.2 : ℝ) : ℂ) * Complex.I) ∂ρ := by
    ext p
    rw [charFun_apply,
      integral_map (continuous_PA' _).measurable.aemeasurable]
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  rw [heq]
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro p
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_PA' _).inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun z ↦ by
      simpa using (la_norm_e (-(inner ℝ (PA p.1 z) p.2))).le
  · exact Filter.Eventually.of_forall fun z ↦
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((la_cont_PA continuous_fst continuous_const).inner continuous_snd)).mul
          continuous_const)

private lemma integrable_SE_integrand (M' : ℕ) {t : ℝ} (ht : 0 < t)
    (α : Measure (E m)) [IsFiniteMeasure α] :
    Integrable (fun ξ : E m ↦ ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
      Real.exp (-(4 : ℝ)⁻¹ ^ M' * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
  set q : ℝ := (4 : ℝ)⁻¹ ^ M' / 4
  have hq : 0 < q := by positivity
  obtain ⟨B, hB0, hB⟩ := la_poly hq (4 * M')
  have hmeas : Continuous (charFun α) := by
    rw [show charFun α = fun ξ ↦ ∫ x, Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I) ∂α by
      ext ξ; exact charFun_apply ξ]
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro ξ
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)).aestronglyMeasurable
    · intro ξ
      exact Filter.Eventually.of_forall fun x ↦ by
        simpa using (la_norm_e (-(inner ℝ x ξ))).le
    · exact Filter.Eventually.of_forall fun x ↦
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
            continuous_const)
  have hdom : Integrable (fun ξ : E m ↦ (α.real univ) ^ 2 * B *
      Real.exp (-(q * t ^ 2) * ‖ξ‖ ^ 2)) := by
    have hg := la_gauss (m := m) (b := q * t ^ 2) (by positivity)
    exact hg.const_mul ((α.real univ) ^ 2 * B)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
  · exact (((hmeas.norm.pow 2).mul
      ((continuous_const.mul (continuous_norm.pow 2)).pow _)).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.mul (continuous_norm.pow 2))).div_const 2))).aestronglyMeasurable
  · have hnn : 0 ≤ ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
        Real.exp (-(4 : ℝ)⁻¹ ^ M' * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by positivity
    rw [Real.norm_of_nonneg hnn]
    set u : ℝ := t * ‖ξ‖
    have hu : 0 ≤ u := by positivity
    have h1 : ‖charFun α ξ‖ ^ 2 ≤ (α.real univ) ^ 2 := by
      gcongr; exact norm_charFun_le α ξ
    have h2 : (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
        Real.exp (-(4 : ℝ)⁻¹ ^ M' * (t ^ 2 * ‖ξ‖ ^ 2) / 2) ≤
        B * Real.exp (-(q * t ^ 2) * ‖ξ‖ ^ 2) := by
      have hexp : Real.exp (-(4 : ℝ)⁻¹ ^ M' * (t ^ 2 * ‖ξ‖ ^ 2) / 2) =
          Real.exp (-(q * u ^ 2)) * Real.exp (-(q * t ^ 2) * ‖ξ‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [q, u]; ring
      have hpow : (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') = u ^ (4 * M') := by
        dsimp only [u]; rw [← mul_pow, ← pow_mul]; congr 1; ring
      rw [hpow, hexp, ← mul_assoc]
      gcongr
      exact hB u hu
    calc ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
          Real.exp (-(4 : ℝ)⁻¹ ^ M' * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
        = ‖charFun α ξ‖ ^ 2 * ((t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
            Real.exp (-(4 : ℝ)⁻¹ ^ M' * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by ring
      _ ≤ (α.real univ) ^ 2 * (B * Real.exp (-(q * t ^ 2) * ‖ξ‖ ^ 2)) := by gcongr
      _ = (α.real univ) ^ 2 * B * Real.exp (-(q * t ^ 2) * ‖ξ‖ ^ 2) := by ring

private lemma la_source_bound (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M)
    {d D C b : ℝ} (hC : 0 < C) (hb : 0 < b) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (W : ℝ), 0 ≤ W → ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (r : ℝ), 0 < r → (∀ i, IsFiniteMeasure (ρ i)) →
      (∀ x, ∀ L : ℝ, 1 ≤ L →
        (∑ i, ρ i) (Metric.closedBall x (L * r)) ≤ ENNReal.ofReal (C * L ^ D * r ^ d)) →
      (∑ i, ρ i) univ ≤ ENNReal.ofReal (C * W) →
        ∑ i, ∫⁻ A in box k (j + 1) b, ∫⁻ ξ : E (j + 1),
          ENNReal.ofReal (‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|) ∂volume ∂volume ≤
            ENNReal.ofReal (C₁ * W * r ^ (d - ((j : ℝ) + 1))) := by
  set M' := M / 2
  have hM'k : k ≤ 4 * M' := by omega
  obtain ⟨C_g, s, hCg0, hs, hg_le⟩ := abs_gfull_le_se_weight (j := j) M
  obtain ⟨C_se, c, hCse0, hc, hSE⟩ :=
    lintegral_SE_le (k := k) (m := j + 1) (by omega) (by omega) M' hM'k b hb
  set c₁ : ℝ := c / s ^ 2
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨K, hK0, hK⟩ := tsum_ofReal_pow_mul_exp_neg hc₁ D
  set C₁ : ℝ := C_g * C_se * s ^ (-((j : ℝ) + 1)) * C ^ 2 * K
  refine ⟨C₁, by positivity, ?_⟩
  intro W hW N ρ r hr hfin hball htot
  have hsr : 0 < s * r := by positivity
  have hstep1 : ∀ i : Fin N,
      ∫⁻ A in box k (j + 1) b, ∫⁻ ξ : E (j + 1),
        ENNReal.ofReal (‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|) ∂volume ∂volume ≤
      ENNReal.ofReal (C_g * C_se * (s * r) ^ (-((j : ℝ) + 1))) *
        ENNReal.ofReal (gZ c (s * r) (ρ i)) := by
    intro i
    have hinner : ∀ A : Mat k (j + 1),
        ∫⁻ ξ : E (j + 1), ENNReal.ofReal (‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|) ≤
        ENNReal.ofReal C_g * ENNReal.ofReal (SE M' (s * r) ((ρ i).map (PA A))) := by
      intro A
      have hint : Integrable (fun ξ : E (j + 1) ↦
          ‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 * ((s * r) ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
            Real.exp (-(4 : ℝ)⁻¹ ^ M' * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2)) :=
        integrable_SE_integrand M' hsr ((ρ i).map (PA A))
      have hnn : ∀ᵐ ξ : E (j + 1), 0 ≤ ‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 *
          ((s * r) ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
            Real.exp (-(4 : ℝ)⁻¹ ^ M' * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2) :=
        Filter.Eventually.of_forall fun _ ↦ by positivity
      calc ∫⁻ ξ : E (j + 1),
            ENNReal.ofReal (‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|)
          ≤ ∫⁻ ξ : E (j + 1), ENNReal.ofReal C_g *
              ENNReal.ofReal (‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 *
                ((s * r) ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
                  Real.exp (-(4 : ℝ)⁻¹ ^ M' * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
            refine lintegral_mono fun ξ ↦ ?_
            rw [← ENNReal.ofReal_mul hCg0]
            apply ENNReal.ofReal_le_ofReal
            have hle := hg_le r hr ξ
            calc ‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|
                ≤ ‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 *
                    (C_g * ((s * r) ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
                      Real.exp (-(4 : ℝ)⁻¹ ^ M' * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2)) := by gcongr
              _ = C_g * (‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 *
                    ((s * r) ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
                      Real.exp (-(4 : ℝ)⁻¹ ^ M' * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2)) := by ring
        _ = ENNReal.ofReal C_g * ∫⁻ ξ : E (j + 1),
              ENNReal.ofReal (‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 *
                ((s * r) ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M') *
                  Real.exp (-(4 : ℝ)⁻¹ ^ M' * ((s * r) ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal C_g * ENNReal.ofReal (SE M' (s * r) ((ρ i).map (PA A))) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]; rfl
    have hSEi := hSE (ρ i) (s * r) hsr
    calc ∫⁻ A in box k (j + 1) b, ∫⁻ ξ : E (j + 1),
          ENNReal.ofReal (‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|) ∂volume ∂volume
        ≤ ∫⁻ A in box k (j + 1) b,
            ENNReal.ofReal C_g * ENNReal.ofReal (SE M' (s * r) ((ρ i).map (PA A))) ∂volume :=
          lintegral_mono hinner
      _ = ENNReal.ofReal C_g *
            ∫⁻ A in box k (j + 1) b, ENNReal.ofReal (SE M' (s * r) ((ρ i).map (PA A))) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal C_g *
            ENNReal.ofReal (C_se * (s * r) ^ (-((j + 1 : ℕ) : ℝ)) * gZ c (s * r) (ρ i)) := by
          gcongr
      _ = ENNReal.ofReal (C_g * C_se * (s * r) ^ (-((j : ℝ) + 1))) *
            ENNReal.ofReal (gZ c (s * r) (ρ i)) := by
          have hgZnn : 0 ≤ gZ c (s * r) (ρ i) := by
            unfold gZ
            exact integral_nonneg fun z ↦ integral_nonneg fun w ↦ (Real.exp_pos _).le
          rw [← ENNReal.ofReal_mul hCg0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
  have hgZ_sum : ∑ i, ENNReal.ofReal (gZ c (s * r) (ρ i)) ≤
      ENNReal.ofReal (C ^ 2 * K * W * r ^ d) := by
    have hinner_w : ∀ z : Z k (j + 1),
        ∫⁻ w, ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / (s * r) ^ 2)) ∂(∑ l, ρ l) ≤
        ENNReal.ofReal (C * K * r ^ d) := by
      intro z
      have hpw : ∀ w : Z k (j + 1),
          ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / (s * r) ^ 2)) ≤
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c₁ * (n : ℝ) ^ 2)) *
            (Metric.closedBall z (((n : ℝ) + 1) * r)).indicator 1 w := by
        intro w
        set n : ℕ := Nat.floor (dist z w / r)
        have hn_le : (n : ℝ) ≤ dist z w / r := Nat.floor_le (div_nonneg dist_nonneg hr.le)
        have hlt_n : dist z w / r < (n : ℝ) + 1 := Nat.lt_floor_add_one (dist z w / r)
        have hmem : w ∈ Metric.closedBall z (((n : ℝ) + 1) * r) := by
          rw [Metric.mem_closedBall, dist_comm]
          exact ((div_lt_iff₀ hr).mp hlt_n).le
        calc ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / (s * r) ^ 2))
            ≤ ENNReal.ofReal (Real.exp (-c₁ * (n : ℝ) ^ 2)) := by
              apply ENNReal.ofReal_le_ofReal
              apply Real.exp_le_exp.mpr
              have hsq : (n : ℝ) ^ 2 ≤ (dist z w / r) ^ 2 := by gcongr
              have heq : -c * dist z w ^ 2 / (s * r) ^ 2 = -c₁ * (dist z w / r) ^ 2 := by
                dsimp only [c₁]; field_simp
              rw [heq]; nlinarith
          _ = ENNReal.ofReal (Real.exp (-c₁ * (n : ℝ) ^ 2)) *
                (Metric.closedBall z (((n : ℝ) + 1) * r)).indicator 1 w := by
              simp [Set.indicator_of_mem hmem]
          _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp (-c₁ * (m : ℝ) ^ 2)) *
                (Metric.closedBall z (((m : ℝ) + 1) * r)).indicator 1 w := by
              refine le_trans ?_ (ENNReal.le_tsum n)
              exact le_rfl
      calc ∫⁻ w, ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / (s * r) ^ 2)) ∂(∑ l, ρ l)
          ≤ ∫⁻ w, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c₁ * (n : ℝ) ^ 2)) *
              (Metric.closedBall z (((n : ℝ) + 1) * r)).indicator 1 w ∂(∑ l, ρ l) :=
            lintegral_mono hpw
        _ = ∑' n : ℕ, ∫⁻ w, ENNReal.ofReal (Real.exp (-c₁ * (n : ℝ) ^ 2)) *
              (Metric.closedBall z (((n : ℝ) + 1) * r)).indicator 1 w ∂(∑ l, ρ l) := by
            refine lintegral_tsum fun n ↦ ?_
            exact (measurable_const.mul
              (measurable_const.indicator measurableSet_closedBall)).aemeasurable
        _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c₁ * (n : ℝ) ^ 2)) *
              (∑ l, ρ l) (Metric.closedBall z (((n : ℝ) + 1) * r)) := by
            congr 1; ext n
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_indicator_one measurableSet_closedBall]
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c₁ * (n : ℝ) ^ 2)) *
              ENNReal.ofReal (C * ((n : ℝ) + 1) ^ D * r ^ d) := by
            refine ENNReal.tsum_le_tsum fun n ↦ by
              gcongr
              exact hball z ((n : ℝ) + 1) (by linarith)
        _ = ENNReal.ofReal (C * r ^ d) *
              ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ D * Real.exp (-c₁ * (n : ℝ) ^ 2)) := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext n
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (C * r ^ d) * ENNReal.ofReal K := by gcongr
        _ = ENNReal.ofReal (C * K * r ^ d) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    calc ∑ i, ENNReal.ofReal (gZ c (s * r) (ρ i))
        ≤ ∑ i, ∫⁻ z, ∫⁻ w,
            ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / (s * r) ^ 2)) ∂(ρ i) ∂(ρ i) :=
          Finset.sum_le_sum fun i _ ↦ la_gZ_le (ρ i)
      _ ≤ ∑ i, ∫⁻ z, ∫⁻ w,
            ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / (s * r) ^ 2)) ∂(∑ l, ρ l) ∂(ρ i) :=
          Finset.sum_le_sum fun i _ ↦ lintegral_mono fun z ↦ lintegral_mono' (la_le_sum ρ i) le_rfl
      _ = ∫⁻ z, ∫⁻ w,
            ENNReal.ofReal (Real.exp (-c * dist z w ^ 2 / (s * r) ^ 2)) ∂(∑ l, ρ l) ∂(∑ i, ρ i) := by
          rw [lintegral_finsetSum_measure]
      _ ≤ ∫⁻ _z, ENNReal.ofReal (C * K * r ^ d) ∂(∑ i, ρ i) := lintegral_mono hinner_w
      _ = ENNReal.ofReal (C * K * r ^ d) * (∑ i, ρ i) univ := by rw [lintegral_const]
      _ ≤ ENNReal.ofReal (C * K * r ^ d) * ENNReal.ofReal (C * W) := by gcongr
      _ = ENNReal.ofReal (C ^ 2 * K * W * r ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ∑ i, ∫⁻ A in box k (j + 1) b, ∫⁻ ξ : E (j + 1),
        ENNReal.ofReal (‖charFun ((ρ i).map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|) ∂volume ∂volume
      ≤ ∑ i, ENNReal.ofReal (C_g * C_se * (s * r) ^ (-((j : ℝ) + 1))) *
          ENNReal.ofReal (gZ c (s * r) (ρ i)) := Finset.sum_le_sum fun i _ ↦ hstep1 i
    _ = ENNReal.ofReal (C_g * C_se * (s * r) ^ (-((j : ℝ) + 1))) *
          ∑ i, ENNReal.ofReal (gZ c (s * r) (ρ i)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (C_g * C_se * (s * r) ^ (-((j : ℝ) + 1))) *
          ENNReal.ofReal (C ^ 2 * K * W * r ^ d) := by gcongr
    _ = ENNReal.ofReal (C₁ * W * r ^ (d - ((j : ℝ) + 1))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow hs.le hr.le]
        have hrp : r ^ (-((j : ℝ) + 1)) * r ^ d = r ^ (d - ((j : ℝ) + 1)) := by
          rw [← Real.rpow_add hr]; congr 1; ring
        dsimp only [C₁]
        calc C_g * C_se * (s ^ (-((j : ℝ) + 1)) * r ^ (-((j : ℝ) + 1))) * (C ^ 2 * K * W * r ^ d)
            = C_g * C_se * s ^ (-((j : ℝ) + 1)) * C ^ 2 * K * W *
                (r ^ (-((j : ℝ) + 1)) * r ^ d) := by ring
          _ = C_g * C_se * s ^ (-((j : ℝ) + 1)) * C ^ 2 * K * W * r ^ (d - ((j : ℝ) + 1)) := by
              rw [hrp]

/-! ### Gaussian Fourier transform and quadratic bound on `E j` -/

private lemma gauss_fourier_E {n : ℕ} {a : ℝ} (ha : 0 < a) (u : E n) :
    ∫ v : E n, Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ) =
      (((Real.pi / a) ^ ((n : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  set t : ℝ := √(2 * a)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hJ := J_eq_fourier (Measure.dirac u) (Measure.dirac (0 : E n)) ht
  have hcf_u : ∀ ξ : E n, charFun (Measure.dirac u) ξ =
      Complex.exp (((inner ℝ u ξ : ℝ) : ℂ) * Complex.I) := by
    intro ξ
    simp [charFun_apply]
  have hcf_0 : ∀ ξ : E n, charFun (Measure.dirac (0 : E n)) ξ = 1 := by
    intro ξ
    simp [charFun_apply]
  have hJval : J t (Measure.dirac u) (Measure.dirac (0 : E n)) =
      t ^ (-(n : ℝ)) * Real.exp (-‖u‖ ^ 2 / (4 * a)) := by
    simp only [J, gE, integral_dirac, sub_zero, ht2]
    congr 2; ring
  have hexp : ∀ ξ : E n, -(t ^ 2 * ‖ξ‖ ^ 2) / 2 = -a * ‖ξ‖ ^ 2 := by
    intro ξ; rw [ht2]; ring
  simp_rw [hcf_u, hcf_0, map_one, mul_one, hexp] at hJ
  rw [hJval] at hJ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmul : (2 * Real.pi) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ)) = (Real.pi / a) ^ ((n : ℝ) / 2) := by
    have ht_rpow : t ^ (-(n : ℝ)) = (2 * a) ^ (-(n : ℝ) / 2) := by
      rw [show t = (2 * a) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow (2 * a),
        ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [ht_rpow, show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have hcancel : (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add h2pi_pos]
    have : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [this, Real.rpow_zero, Complex.ofReal_one]
  calc ∫ v : E n, Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ)
      = (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            ∫ v : E n, Complex.exp (((inner ℝ u v : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-a * ‖v‖ ^ 2) : ℝ) : ℂ)) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ = (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          ((t ^ (-(n : ℝ)) * Real.exp (-‖u‖ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
        rw [← hJ]
    _ = (((Real.pi / a) ^ ((n : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_assoc, hmul]

private lemma gaussian_fourier_sq {c : ℝ} (hc : 0 < c) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (φ : X → ℂ) (hφm : Measurable φ)
    (hφb : ∀ x, ‖φ x‖ ≤ 1) (π : X → E j) (hπm : Measurable π) :
    ∫⁻ η : E j, ENNReal.ofReal (Real.exp (-c * ‖η‖ ^ 2) *
        ‖∫ x, φ x * Complex.exp (-((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I) ∂μ‖ ^ 2) ∂volume ≤
      ENNReal.ofReal ((Real.pi / c) ^ ((j : ℝ) / 2)) *
        ∫⁻ x, ∫⁻ x', ENNReal.ofReal (‖φ x‖ * ‖φ x'‖ *
          Real.exp (-‖π x - π x'‖ ^ 2 / (4 * c))) ∂μ ∂μ := by
  let I : E j → ℂ := fun η ↦
    ∫ x, φ x * Complex.exp (-((inner ℝ (π x) η : ℝ) : ℂ) * Complex.I) ∂μ
  let K : (X × X) → E j → ℂ := fun q η ↦
    φ q.1 * starRingEnd ℂ (φ q.2) *
      Complex.exp (((inner ℝ (π q.2 - π q.1) η : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-c * ‖η‖ ^ 2) : ℝ) : ℂ)
  have hK_norm : ∀ q η, ‖K q η‖ = ‖φ q.1‖ * ‖φ q.2‖ * Real.exp (-c * ‖η‖ ^ 2) := by
    intro q η
    simp only [K, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      RCLike.norm_conj]
    have h1 : ‖Complex.exp (((inner ℝ (π q.2 - π q.1) η : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      simpa using la_norm_e (-(inner ℝ (π q.2 - π q.1) η))
    rw [h1, mul_one]
  have hK_meas : Measurable (Function.uncurry K) := by
    have hφ1 : Measurable fun p : (X × X) × E j ↦ φ p.1.1 :=
      hφm.comp (measurable_fst.comp measurable_fst)
    have hφ2 : Measurable fun p : (X × X) × E j ↦ starRingEnd ℂ (φ p.1.2) :=
      Complex.continuous_conj.measurable.comp (hφm.comp (measurable_snd.comp measurable_fst))
    have hπ1 : Measurable fun p : (X × X) × E j ↦ π p.1.1 :=
      hπm.comp (measurable_fst.comp measurable_fst)
    have hπ2 : Measurable fun p : (X × X) × E j ↦ π p.1.2 :=
      hπm.comp (measurable_snd.comp measurable_fst)
    have hinner : Measurable fun p : (X × X) × E j ↦ inner ℝ (π p.1.2 - π p.1.1) p.2 :=
      (hπ2.sub hπ1).inner measurable_snd
    have hexp1 : Measurable fun p : (X × X) × E j ↦
        Complex.exp (((inner ℝ (π p.1.2 - π p.1.1) p.2 : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp hinner).mul measurable_const)
    have hexp2 : Measurable fun p : (X × X) × E j ↦
        ((Real.exp (-c * ‖p.2‖ ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_snd.norm.pow_const 2)))
    exact ((hφ1.mul hφ2).mul hexp1).mul hexp2
  have hK_int : Integrable (Function.uncurry K) ((μ.prod μ).prod volume) := by
    have hdom : Integrable (fun p : (X × X) × E j ↦ Real.exp (-c * ‖p.2‖ ^ 2))
        ((μ.prod μ).prod volume) :=
      (integrable_const (1 : ℝ) (μ := μ.prod μ)).mul_prod (la_gauss hc) |> fun h ↦ by
        simpa using h
    refine hdom.mono' hK_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, hK_norm]
    have := mul_le_mul (hφb p.1.1) (hφb p.1.2) (norm_nonneg _) zero_le_one
    nlinarith [Real.exp_pos (-c * ‖p.2‖ ^ 2)]
  have hI_sq : ∀ η : E j,
      ((Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 : ℝ) : ℂ) = ∫ q, K q η ∂(μ.prod μ) := by
    intro η
    have hconj : starRingEnd ℂ (I η) =
        ∫ x', starRingEnd ℂ (φ x') *
          Complex.exp (((inner ℝ (π x') η : ℝ) : ℂ) * Complex.I) ∂μ := by
      dsimp only [I]
      rw [← integral_conj]
      congr 1; ext x'
      rw [map_mul, ← Complex.exp_conj]
      simp [Complex.conj_I]
    have hprod : I η * starRingEnd ℂ (I η) =
        ∫ q : X × X, φ q.1 * starRingEnd ℂ (φ q.2) *
          Complex.exp (((inner ℝ (π q.2 - π q.1) η : ℝ) : ℂ) * Complex.I) ∂(μ.prod μ) := by
      rw [hconj, ← integral_prod_mul]
      congr 1; ext q
      rw [inner_sub_left]
      have hexp : Complex.exp (-((inner ℝ (π q.1) η : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((inner ℝ (π q.2) η : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((inner ℝ (π q.2) η - inner ℝ (π q.1) η : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc φ q.1 * Complex.exp (-((inner ℝ (π q.1) η : ℝ) : ℂ) * Complex.I) *
            (starRingEnd ℂ (φ q.2) * Complex.exp (((inner ℝ (π q.2) η : ℝ) : ℂ) * Complex.I))
          = φ q.1 * starRingEnd ℂ (φ q.2) *
              (Complex.exp (-((inner ℝ (π q.1) η : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((inner ℝ (π q.2) η : ℝ) : ℂ) * Complex.I)) := by ring
        _ = φ q.1 * starRingEnd ℂ (φ q.2) *
              Complex.exp (((inner ℝ (π q.2) η - inner ℝ (π q.1) η : ℝ) : ℂ) * Complex.I) := by
            rw [hexp]
    have hnormsq : ((‖I η‖ ^ 2 : ℝ) : ℂ) = I η * starRingEnd ℂ (I η) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, mul_comm, hnormsq, hprod, ← integral_mul_const]
  have hI_int : Integrable (fun η : E j ↦ Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2) volume := by
    have hI_intC : Integrable (fun η : E j ↦ ((Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 : ℝ) : ℂ)) := by
      simp_rw [hI_sq]
      exact hK_int.integral_prod_right
    exact hI_intC.re.congr (Filter.Eventually.of_forall fun η ↦ Complex.ofReal_re _)
  have hswap : ((∫ η : E j, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 : ℝ) : ℂ) =
      ∫ q, (φ q.1 * starRingEnd ℂ (φ q.2) *
        (((Real.pi / c) ^ ((j : ℝ) / 2) *
          Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) : ℝ) : ℂ)) ∂(μ.prod μ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hI_sq]
    rw [integral_integral_swap (f := fun η q ↦ K q η) hK_int.swap]
    congr 1; ext q
    have hlin : (∫ η : E j, K q η) =
        φ q.1 * starRingEnd ℂ (φ q.2) *
          ∫ η : E j, Complex.exp (((inner ℝ (π q.2 - π q.1) η : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-c * ‖η‖ ^ 2) : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      congr 1; ext η; dsimp only [K]; ring
    rw [hlin, gauss_fourier_E hc, norm_sub_rev]
  have hreal_le : ∫ η : E j, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 ≤
      (Real.pi / c) ^ ((j : ℝ) / 2) *
        ∫ q, ‖φ q.1‖ * ‖φ q.2‖ * Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) ∂(μ.prod μ) := by
    have hnn : 0 ≤ ∫ η : E j, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 :=
      integral_nonneg fun _ ↦ by positivity
    calc ∫ η : E j, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2
        = ‖((∫ η : E j, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∫ q, (φ q.1 * starRingEnd ℂ (φ q.2) *
            (((Real.pi / c) ^ ((j : ℝ) / 2) *
              Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) : ℝ) : ℂ)) ∂(μ.prod μ)‖ := by
          rw [hswap]
      _ ≤ ∫ q, ‖φ q.1 * starRingEnd ℂ (φ q.2) *
            (((Real.pi / c) ^ ((j : ℝ) / 2) *
              Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) : ℝ) : ℂ)‖ ∂(μ.prod μ) :=
          norm_integral_le_integral_norm _
      _ = (Real.pi / c) ^ ((j : ℝ) / 2) *
            ∫ q, ‖φ q.1‖ * ‖φ q.2‖ * Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) ∂(μ.prod μ) := by
          rw [← integral_const_mul]
          congr 1; ext q
          simp only [norm_mul, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (show 0 ≤ (Real.pi / c) ^ ((j : ℝ) / 2) *
              Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) by positivity)]
          ring
  have hq_meas : Measurable fun q : X × X ↦
      ENNReal.ofReal (‖φ q.1‖ * ‖φ q.2‖ * Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable fun q : X × X ↦ ‖φ q.1‖ := (hφm.comp measurable_fst).norm
    have h2 : Measurable fun q : X × X ↦ ‖φ q.2‖ := (hφm.comp measurable_snd).norm
    have h3 : Measurable fun q : X × X ↦ Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) :=
      Real.continuous_exp.measurable.comp
        ((((hπm.comp measurable_fst).sub (hπm.comp measurable_snd)).norm.pow_const 2).neg.div_const _)
    exact (h1.mul h2).mul h3
  have hq_int : Integrable (fun q : X × X ↦
      ‖φ q.1‖ * ‖φ q.2‖ * Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c))) (μ.prod μ) := by
    refine (integrable_const (1 : ℝ) (μ := μ.prod μ)).mono' ?_
      (Filter.Eventually.of_forall fun q ↦ ?_)
    · exact (((hφm.comp measurable_fst).norm.mul (hφm.comp measurable_snd).norm).mul
        (Real.continuous_exp.measurable.comp
          ((((hπm.comp measurable_fst).sub (hπm.comp measurable_snd)).norm.pow_const 2).neg.div_const _))).aestronglyMeasurable
    · have hnn : 0 ≤ ‖φ q.1‖ * ‖φ q.2‖ * Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      have h12 : ‖φ q.1‖ * ‖φ q.2‖ ≤ 1 := by
        simpa using mul_le_mul (hφb q.1) (hφb q.2) (norm_nonneg _) zero_le_one
      have hexp1 : Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      nlinarith [Real.exp_pos (-‖π q.1 - π q.2‖ ^ 2 / (4 * c))]
  calc ∫⁻ η : E j, ENNReal.ofReal (Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2) ∂volume
      = ENNReal.ofReal (∫ η : E j, Real.exp (-c * ‖η‖ ^ 2) * ‖I η‖ ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hI_int
          (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm
    _ ≤ ENNReal.ofReal ((Real.pi / c) ^ ((j : ℝ) / 2) *
          ∫ q, ‖φ q.1‖ * ‖φ q.2‖ * Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c)) ∂(μ.prod μ)) :=
        ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal ((Real.pi / c) ^ ((j : ℝ) / 2)) *
          ∫⁻ q, ENNReal.ofReal (‖φ q.1‖ * ‖φ q.2‖ *
            Real.exp (-‖π q.1 - π q.2‖ ^ 2 / (4 * c))) ∂(μ.prod μ) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal hq_int
            (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    _ = ENNReal.ofReal ((Real.pi / c) ^ ((j : ℝ) / 2)) *
          ∫⁻ x, ∫⁻ x', ENNReal.ofReal (‖φ x‖ * ‖φ x'‖ *
            Real.exp (-‖π x - π x'‖ ^ 2 / (4 * c))) ∂μ ∂μ := by
        rw [lintegral_prod _ hq_meas.aemeasurable]

/-! ### Grid estimate for the not-dense test factor -/

private lemma gauss_pair_of_ball_le (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Measure (E j)) [IsFiniteMeasure μ] (S : Set (E j)) (r M : ℝ),
      MeasurableSet S → 0 < r → 0 ≤ M →
      (∀ x ∈ S, μ (Metric.closedBall x r) ≤ ENNReal.ofReal M) →
      ∫⁻ x in S, ∫⁻ x' in S, ENNReal.ofReal (Real.exp (-c * ‖x - x'‖ ^ 2 / r ^ 2)) ∂μ ∂μ ≤
        ENNReal.ofReal (K * M) * μ univ := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsj : 0 < √(j : ℝ) := Real.sqrt_pos.mpr hjpos
  obtain ⟨K₀, hK₀, htsum⟩ := tsum_ofReal_pow_mul_exp_neg hc (j : ℝ)
  set K : ℝ := (2 * √(j : ℝ) + 3) ^ j * K₀
  refine ⟨K, by positivity, ?_⟩
  intro μ _ S r M hS hr hM hball
  let s : ℝ := √(j : ℝ) / r
  have hs : 0 < s := by positivity
  let cellJ : E j → (Fin j → ℤ) := fun y l ↦ ⌊s * y l⌋
  let cubeJ : (Fin j → ℤ) → Set (E j) := fun n ↦ {y | cellJ y = n}
  have hcube : ∀ n : Fin j → ℤ, μ (cubeJ n ∩ S) ≤ ENNReal.ofReal M := by
    intro n
    rcases Set.eq_empty_or_nonempty (cubeJ n ∩ S) with hemp | ⟨y₀, hy₀c, hy₀S⟩
    · simp [hemp]
    · have hsub : cubeJ n ∩ S ⊆ Metric.closedBall y₀ r := by
        intro y ⟨hyc, _⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hcoord : ∀ l : Fin j, |y l - y₀ l| ≤ r / √(j : ℝ) := by
          intro l
          have hfl : ⌊s * y l⌋ = ⌊s * y₀ l⌋ := congr_fun (hyc.trans hy₀c.symm) l
          have h1 : (⌊s * y l⌋ : ℝ) ≤ s * y l := Int.floor_le _
          have h2 : s * y l < (⌊s * y l⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          have h3 : (⌊s * y₀ l⌋ : ℝ) ≤ s * y₀ l := Int.floor_le _
          have h4 : s * y₀ l < (⌊s * y₀ l⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          rw [hfl] at h1 h2
          have habs : |s * (y l - y₀ l)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          rw [abs_mul, abs_of_pos hs] at habs
          have := (le_div_iff₀' hs).mpr habs
          rwa [one_div, inv_div] at this
        have hsq : ‖y - y₀‖ ^ 2 ≤ r ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ l : Fin j, ‖(y - y₀) l‖ ^ 2
              ≤ ∑ _l : Fin j, (r / √(j : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun l _ ↦ ?_
                have : ‖(y - y₀) l‖ = |y l - y₀ l| := by simp [Real.norm_eq_abs]
                rw [this]; gcongr; exact hcoord l
            _ = (j : ℝ) * (r / √(j : ℝ)) ^ 2 := by simp
            _ = r ^ 2 := by
                rw [div_pow, Real.sq_sqrt hjpos.le]
                field_simp
        nlinarith [norm_nonneg (y - y₀)]
      exact (measure_mono hsub).trans (hball y₀ hy₀S)
  have hball_L : ∀ (x : E j) (L : ℝ), 1 ≤ L →
      μ (Metric.closedBall x (L * r) ∩ S) ≤
        ENNReal.ofReal ((2 * √(j : ℝ) + 3) ^ j * L ^ j * M) := by
    intro x L hL
    let a : Fin j → ℤ := fun l ↦ ⌊s * x l - √(j : ℝ) * L⌋
    let b : Fin j → ℤ := fun l ↦ ⌈s * x l + √(j : ℝ) * L⌉
    let F : Finset (Fin j → ℤ) := Fintype.piFinset fun l ↦ Finset.Icc (a l) (b l)
    have hcov : Metric.closedBall x (L * r) ∩ S ⊆ ⋃ n ∈ F, (cubeJ n ∩ S) := by
      intro y ⟨hyb, hyS⟩
      rw [Set.mem_iUnion₂]
      refine ⟨cellJ y, ?_, rfl, hyS⟩
      rw [Fintype.mem_piFinset]
      intro l
      rw [Finset.mem_Icc]
      rw [Metric.mem_closedBall, dist_eq_norm] at hyb
      have hcoord : |y l - x l| ≤ L * r := by
        have := PiLp.norm_apply_le (y - x) l
        simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
        exact this.trans hyb
      rw [abs_le] at hcoord
      have hsLr : s * (L * r) = √(j : ℝ) * L := by dsimp only [s]; field_simp
      have hlo : s * x l - √(j : ℝ) * L ≤ s * y l := by
        have := mul_le_mul_of_nonneg_left hcoord.1 hs.le
        linarith
      have hhi : s * y l ≤ s * x l + √(j : ℝ) * L := by
        have := mul_le_mul_of_nonneg_left hcoord.2 hs.le
        linarith
      constructor
      · exact Int.floor_mono hlo
      · have : ((⌊s * y l⌋ : ℤ) : ℝ) ≤ ((b l : ℤ) : ℝ) :=
          (Int.floor_le _).trans (hhi.trans (Int.le_ceil _))
        exact_mod_cast this
    have hcard : (F.card : ℝ) ≤ (2 * √(j : ℝ) + 3) ^ j * L ^ j := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      calc ∏ l : Fin j, ((Finset.Icc (a l) (b l)).card : ℝ)
          ≤ ∏ _l : Fin j, ((2 * √(j : ℝ) + 3) * L) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun l _ ↦ ?_
            rw [Int.card_Icc]
            have hle : ((b l + 1 - a l).toNat : ℝ) ≤ max ((b l + 1 - a l : ℤ) : ℝ) 0 := by
              have e1 : (((b l + 1 - a l).toNat : ℤ) : ℝ) = ((b l + 1 - a l).toNat : ℝ) :=
                Int.cast_natCast _
              rw [← e1, Int.ofNat_toNat, Int.cast_max, Int.cast_zero]
            have hbl : (b l : ℝ) < s * x l + √(j : ℝ) * L + 1 := Int.ceil_lt_add_one _
            have hal : s * x l - √(j : ℝ) * L - 1 < (a l : ℝ) := Int.sub_one_lt_floor _
            have hdiff : ((b l + 1 - a l : ℤ) : ℝ) ≤ (2 * √(j : ℝ) + 3) * L := by
              push_cast; nlinarith
            exact hle.trans (max_le hdiff (by positivity))
        _ = ((2 * √(j : ℝ) + 3) * L) ^ j := by simp
        _ = (2 * √(j : ℝ) + 3) ^ j * L ^ j := mul_pow _ _ _
    calc μ (Metric.closedBall x (L * r) ∩ S)
        ≤ μ (⋃ n ∈ F, (cubeJ n ∩ S)) := measure_mono hcov
      _ ≤ ∑ n ∈ F, μ (cubeJ n ∩ S) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _n ∈ F, ENNReal.ofReal M := Finset.sum_le_sum fun n _ ↦ hcube n
      _ = (F.card : ℝ≥0∞) * ENNReal.ofReal M := by simp
      _ = ENNReal.ofReal (F.card : ℝ) * ENNReal.ofReal M := by simp
      _ ≤ ENNReal.ofReal ((2 * √(j : ℝ) + 3) ^ j * L ^ j) * ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal ((2 * √(j : ℝ) + 3) ^ j * L ^ j * M) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hinner : ∀ x : E j,
      ∫⁻ x' in S, ENNReal.ofReal (Real.exp (-c * ‖x - x'‖ ^ 2 / r ^ 2)) ∂μ ≤
        ENNReal.ofReal (K * M) := by
    intro x
    have hpw : ∀ x' : E j,
        ENNReal.ofReal (Real.exp (-c * ‖x - x'‖ ^ 2 / r ^ 2)) ≤
        ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
          (Metric.closedBall x (((n : ℝ) + 1) * r)).indicator 1 x' := by
      intro x'
      set n : ℕ := Nat.floor (‖x - x'‖ / r)
      have hn_le : (n : ℝ) ≤ ‖x - x'‖ / r := Nat.floor_le (div_nonneg (norm_nonneg _) hr.le)
      have hlt_n : ‖x - x'‖ / r < (n : ℝ) + 1 := Nat.lt_floor_add_one (‖x - x'‖ / r)
      have hmem : x' ∈ Metric.closedBall x (((n : ℝ) + 1) * r) := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact ((div_lt_iff₀ hr).mp hlt_n).le
      calc ENNReal.ofReal (Real.exp (-c * ‖x - x'‖ ^ 2 / r ^ 2))
          ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) := by
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.mpr
            have hsq : (n : ℝ) ^ 2 ≤ (‖x - x'‖ / r) ^ 2 := by gcongr
            have heq : -c * ‖x - x'‖ ^ 2 / r ^ 2 = -c * (‖x - x'‖ / r) ^ 2 := by field_simp
            rw [heq]; nlinarith
        _ = ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
              (Metric.closedBall x (((n : ℝ) + 1) * r)).indicator 1 x' := by
            simp [Set.indicator_of_mem hmem]
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp (-c * (m : ℝ) ^ 2)) *
              (Metric.closedBall x (((m : ℝ) + 1) * r)).indicator 1 x' := by
            refine le_trans ?_ (ENNReal.le_tsum n)
            exact le_rfl
    calc ∫⁻ x' in S, ENNReal.ofReal (Real.exp (-c * ‖x - x'‖ ^ 2 / r ^ 2)) ∂μ
        ≤ ∫⁻ x' in S, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
            (Metric.closedBall x (((n : ℝ) + 1) * r)).indicator 1 x' ∂μ :=
          lintegral_mono hpw
      _ = ∑' n : ℕ, ∫⁻ x' in S, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
            (Metric.closedBall x (((n : ℝ) + 1) * r)).indicator 1 x' ∂μ := by
          refine lintegral_tsum fun n ↦ ?_
          exact (measurable_const.mul
            (measurable_const.indicator measurableSet_closedBall)).aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
            μ (Metric.closedBall x (((n : ℝ) + 1) * r) ∩ S) := by
          congr 1; ext n
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_indicator_one measurableSet_closedBall,
            Measure.restrict_apply measurableSet_closedBall]
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
            ENNReal.ofReal ((2 * √(j : ℝ) + 3) ^ j * ((n : ℝ) + 1) ^ j * M) := by
          refine ENNReal.tsum_le_tsum fun n ↦ by
            gcongr
            exact hball_L x ((n : ℝ) + 1) (by linarith)
      _ = ENNReal.ofReal ((2 * √(j : ℝ) + 3) ^ j * M) *
            ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ (j : ℝ) * Real.exp (-c * (n : ℝ) ^ 2)) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext n
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
            Real.rpow_natCast]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((2 * √(j : ℝ) + 3) ^ j * M) * ENNReal.ofReal K₀ := by gcongr
      _ = ENNReal.ofReal (K * M) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; dsimp only [K]; congr 1; ring
  calc ∫⁻ x in S, ∫⁻ x' in S, ENNReal.ofReal (Real.exp (-c * ‖x - x'‖ ^ 2 / r ^ 2)) ∂μ ∂μ
      ≤ ∫⁻ _x in S, ENNReal.ofReal (K * M) ∂μ := lintegral_mono hinner
    _ = ENNReal.ofReal (K * M) * μ S := by rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (K * M) * μ univ := by gcongr; exact Set.subset_univ S

/-! ### Angular Gaussian estimate for the dense test factor -/

private lemma angular_gauss (hj : 1 ≤ j) {h C c : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ (j : ℝ) - 1 / 2)
    (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν : Measure (E (j + 1))) [IsFiniteMeasure ν],
      Frost ν h C → ν univ ≤ 1 →
      ∀ (y : E (j + 1)) (r p : ℝ), 0 < r → r ≤ 1 → 0 < p → p ≤ 1 →
      ∀ S : Set (OO j), MeasurableSet S → haarO (j + 1) S ≤ ENNReal.ofReal p →
        ∫⁻ Q in S, ∫⁻ y',
          ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q (y - y'))‖ ^ 2 / r ^ 2)) ∂ν
          ∂haarO (j + 1) ≤
          ENNReal.ofReal (K * r ^ h * p ^ (1 - h / j)) := by
  obtain ⟨C_ang, hAng⟩ := angular (j := j) hj (h := h) (C := max C 1) (C₀ := 1) h0 h1
  set C₁ : ℝ := max C_ang 1
  have hC₁ : 0 ≤ C₁ := by positivity
  obtain ⟨K₀, hK₀, htsum⟩ := tsum_ofReal_pow_mul_exp_neg hc h
  refine ⟨C₁ * K₀, by positivity, ?_⟩
  intro ν _ hFr hν1 y r p hr hr1 hp hp1 S hSm hSp
  have hFr' : Frost ν h (max C 1) := by
    intro x t ht
    refine (hFr x t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ t ^ h := Real.rpow_nonneg ht.le h
    gcongr
    exact le_max_left C 1
  have hν1' : ν univ ≤ ENNReal.ofReal (max C 1) :=
    hν1.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right C 1))
  have hshell : ∀ n : ℕ,
      ∫⁻ Q in S, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r} ∂haarO (j + 1) ≤
        ENNReal.ofReal (C₁ * ((n : ℝ) + 1) ^ h * r ^ h * p ^ (1 - h / j)) := by
    intro n
    set L : ℝ := (n : ℝ) + 1
    have hL : 1 ≤ L := by dsimp only [L]; linarith
    have hLr_pos : 0 < L * r := by positivity
    by_cases hLr1 : L * r ≤ 1
    · have hA := hAng ν hFr' hν1' y (L * r) p hLr_pos hLr1 hp hp1 S hSm hSp
      simp only [one_mul] at hA
      refine hA.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.mul_rpow (by positivity) hr.le]
      have : 0 ≤ L ^ h * r ^ h * p ^ (1 - h / j) := by positivity
      have hC_le : C_ang ≤ C₁ := le_max_left _ _
      calc C_ang * (L ^ h * r ^ h) * p ^ (1 - h / j)
          = C_ang * (L ^ h * r ^ h * p ^ (1 - h / j)) := by ring
        _ ≤ C₁ * (L ^ h * r ^ h * p ^ (1 - h / j)) := by gcongr
        _ = C₁ * L ^ h * r ^ h * p ^ (1 - h / j) := by ring
    · push Not at hLr1
      have htriv : ∫⁻ Q in S, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ L * r} ∂haarO (j + 1) ≤
          ENNReal.ofReal p := by
        calc ∫⁻ Q in S, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ L * r} ∂haarO (j + 1)
            ≤ ∫⁻ _Q in S, (1 : ℝ≥0∞) ∂haarO (j + 1) :=
              lintegral_mono fun _ ↦ (measure_mono (Set.subset_univ _)).trans hν1
          _ = haarO (j + 1) S := by simp
          _ ≤ ENNReal.ofReal p := hSp
      refine htriv.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1Lr : (1 : ℝ) ≤ (L * r) ^ h := Real.one_le_rpow hLr1.le h0
      have hp_hj : p ^ (h / (j : ℝ)) ≤ 1 :=
        Real.rpow_le_one hp.le hp1 (div_nonneg h0 (Nat.cast_nonneg j))
      have hp_split : p = p ^ (h / (j : ℝ)) * p ^ (1 - h / (j : ℝ)) := by
        rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
      have hC1_ge : (1 : ℝ) ≤ C₁ := le_max_right _ _
      calc p = p ^ (h / (j : ℝ)) * p ^ (1 - h / (j : ℝ)) := hp_split
        _ ≤ 1 * p ^ (1 - h / (j : ℝ)) := by gcongr
        _ ≤ (L * r) ^ h * p ^ (1 - h / (j : ℝ)) := by gcongr
        _ = 1 * (L ^ h * r ^ h * p ^ (1 - h / (j : ℝ))) := by
            rw [Real.mul_rpow (by positivity) hr.le, one_mul, mul_assoc]
        _ ≤ C₁ * (L ^ h * r ^ h * p ^ (1 - h / (j : ℝ))) := by gcongr
        _ = C₁ * L ^ h * r ^ h * p ^ (1 - h / (j : ℝ)) := by ring
  have hmeas_set : ∀ n : ℕ, MeasurableSet
      {q : OO j × E (j + 1) | ‖tailE (rot q.1 (y - q.2))‖ ≤ ((n : ℝ) + 1) * r} := by
    intro n
    have hc_fn : Continuous fun q : OO j × E (j + 1) ↦ ‖tailE (rot q.1 (y - q.2))‖ :=
      continuous_norm.comp
        (la_cont_tail (la_cont_rot continuous_fst (continuous_const.sub continuous_snd)))
    exact (isClosed_le hc_fn continuous_const).measurableSet
  have hmeas_ind : ∀ n : ℕ, ∀ Q : OO j,
      Measurable fun y' : E (j + 1) ↦
        ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
          {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r}.indicator 1 y' := by
    intro n Q
    refine measurable_const.mul (measurable_const.indicator ?_)
    have hc_fn : Continuous fun y' : E (j + 1) ↦ ‖tailE (rot Q (y - y'))‖ :=
      continuous_norm.comp
        (la_cont_tail (la_cont_rot continuous_const (continuous_const.sub continuous_id)))
    exact (isClosed_le hc_fn continuous_const).measurableSet
  have hmeas_outer : ∀ n : ℕ,
      Measurable fun Q : OO j ↦
        ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
          ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r} := by
    intro n
    refine measurable_const.mul ?_
    have heq : (fun Q : OO j ↦ ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r}) =
        fun Q ↦ ∫⁻ y', ({q : OO j × E (j + 1) |
          ‖tailE (rot q.1 (y - q.2))‖ ≤ ((n : ℝ) + 1) * r}).indicator 1 (Q, y') ∂ν := by
      ext Q
      rw [← lintegral_indicator_one]
      · rfl
      · have hc_fn : Continuous fun y' : E (j + 1) ↦ ‖tailE (rot Q (y - y'))‖ :=
          continuous_norm.comp
            (la_cont_tail (la_cont_rot continuous_const (continuous_const.sub continuous_id)))
        exact (isClosed_le hc_fn continuous_const).measurableSet
    rw [heq]
    exact (measurable_const.indicator (hmeas_set n)).lintegral_prod_right'
  have hpw : ∀ (Q : OO j) (y' : E (j + 1)),
      ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q (y - y'))‖ ^ 2 / r ^ 2)) ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
        {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r}.indicator 1 y' := by
    intro Q y'
    set u : ℝ := ‖tailE (rot Q (y - y'))‖
    set n : ℕ := Nat.floor (u / r)
    have hn_le : (n : ℝ) ≤ u / r := Nat.floor_le (div_nonneg (norm_nonneg _) hr.le)
    have hlt_n : u / r < (n : ℝ) + 1 := Nat.lt_floor_add_one (u / r)
    have hmem : y' ∈ {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r} :=
      ((div_lt_iff₀ hr).mp hlt_n).le
    calc ENNReal.ofReal (Real.exp (-c * u ^ 2 / r ^ 2))
        ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hsq : (n : ℝ) ^ 2 ≤ (u / r) ^ 2 := by gcongr
          have heq : -c * u ^ 2 / r ^ 2 = -c * (u / r) ^ 2 := by field_simp
          rw [heq]; nlinarith
      _ = ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
            {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r}.indicator 1 y' := by
          simp [Set.indicator_of_mem hmem]
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp (-c * (m : ℝ) ^ 2)) *
            {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((m : ℝ) + 1) * r}.indicator 1 y' := by
          refine le_trans ?_ (ENNReal.le_tsum n)
          exact le_rfl
  calc ∫⁻ Q in S, ∫⁻ y',
        ENNReal.ofReal (Real.exp (-c * ‖tailE (rot Q (y - y'))‖ ^ 2 / r ^ 2)) ∂ν ∂haarO (j + 1)
      ≤ ∫⁻ Q in S, ∫⁻ y',
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
            {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r}.indicator 1 y' ∂ν
          ∂haarO (j + 1) :=
        lintegral_mono fun Q ↦ lintegral_mono fun y' ↦ hpw Q y'
    _ = ∫⁻ Q in S, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
          ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r} ∂haarO (j + 1) := by
        congr 1; ext Q
        rw [lintegral_tsum fun n ↦ (hmeas_ind n Q).aemeasurable]
        congr 1; ext n
        have hms : MeasurableSet {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r} := by
          have hc_fn : Continuous fun y' : E (j + 1) ↦ ‖tailE (rot Q (y - y'))‖ :=
            continuous_norm.comp
              (la_cont_tail (la_cont_rot continuous_const (continuous_const.sub continuous_id)))
          exact (isClosed_le hc_fn continuous_const).measurableSet
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one hms]
    _ = ∑' n : ℕ, ∫⁻ Q in S, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
          ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r} ∂haarO (j + 1) :=
        lintegral_tsum fun n ↦ (hmeas_outer n).aemeasurable
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
          ∫⁻ Q in S, ν {y' | ‖tailE (rot Q (y - y'))‖ ≤ ((n : ℝ) + 1) * r} ∂haarO (j + 1) := by
        congr 1; ext n
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) *
          ENNReal.ofReal (C₁ * ((n : ℝ) + 1) ^ h * r ^ h * p ^ (1 - h / j)) := by
        refine ENNReal.tsum_le_tsum fun n ↦ by gcongr; exact hshell n
    _ = ENNReal.ofReal (C₁ * r ^ h * p ^ (1 - h / j)) *
          ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ h * Real.exp (-c * (n : ℝ) ^ 2)) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1; ext n
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C₁ * r ^ h * p ^ (1 - h / j)) * ENNReal.ofReal K₀ := by gcongr
    _ = ENNReal.ofReal (C₁ * K₀ * r ^ h * p ^ (1 - h / j)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-! ### Phase functions, hyperplane transforms, and measure-preserving change of variables -/

private noncomputable def charFunHyp (ρ : Measure (Z k (j + 1))) (Q : OO j) (w : Mat k j)
    (η : E j) : ℂ :=
  ∫ z, Complex.exp (((inner ℝ (piHyp Q w z) η : ℝ) : ℂ) * Complex.I) ∂ρ

private lemma charFun_PA_backMat (ρ : Measure (Z k (j + 1))) (Q : OO j) (w : Mat k j)
    (B : E k) (η : E j) :
    charFun (ρ.map (PA (backMat Q w B))) (rot Q⁻¹ (emb η)) = charFunHyp ρ Q w η := by
  rw [charFun_apply,
    integral_map (continuous_PA' _).measurable.aemeasurable]
  · congr 1; ext z
    rw [inner_rot_inv_emb, tailE_rot_PA_backMat]
  · exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable

private lemma continuous_charFunHyp (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] :
    Continuous fun p : (OO j × Mat k j) × E j ↦ charFunHyp ρ p.1.1 p.1.2 p.2 := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro p
    have hpi : Continuous fun z : Z k (j + 1) ↦ piHyp p.1.1 p.1.2 z :=
      (la_cont_tail (la_cont_rot continuous_const continuous_snd)).sub
        (la_cont_lin continuous_const continuous_fst)
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (hpi.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun z ↦ by
      simpa using (la_norm_e (-(inner ℝ (piHyp p.1.1 p.1.2 z) p.2))).le
  · exact Filter.Eventually.of_forall fun z ↦ by
      have hpi : Continuous fun p : (OO j × Mat k j) × E j ↦ piHyp p.1.1 p.1.2 z :=
        (la_cont_tail (la_cont_rot (continuous_fst.comp continuous_fst) continuous_const)).sub
          (la_cont_lin (continuous_snd.comp continuous_fst) continuous_const)
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hpi.inner continuous_snd)).mul continuous_const)

open Classical in
private noncomputable def phiFun (M : ℕ) (a r del : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (p : Mat k (j + 1) × Z k (j + 1)) : ℂ :=
  if p ∈ (manyD σ a r del)ᶜ then
    starRingEnd ℂ (Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2)) /
      ((‖Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ : ℝ) : ℂ)
  else 0

open Classical in
private noncomputable def phiND (M : ℕ) (a r del : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (Q : OO j) (p : Mat k (j + 1) × Z k (j + 1)) : ℂ :=
  if Q ∉ denseQ σ a r p then phiFun M a r del ρ σ p else 0

open Classical in
private noncomputable def phiD (M : ℕ) (a r del : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (Q : OO j) (p : Mat k (j + 1) × Z k (j + 1)) : ℂ :=
  if Q ∈ denseQ σ a r p then phiFun M a r del ρ σ p else 0

private noncomputable def psiND (M : ℕ) (a r del : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (A : Mat k (j + 1)) (Q : OO j) (η : E j) : ℂ :=
  ∫ z, phiND M a r del ρ σ Q (A, z) *
    Complex.exp (-((inner ℝ (PA A z) (rot Q⁻¹ (emb η)) : ℝ) : ℂ) * Complex.I) ∂(σ A)

private noncomputable def psiD (M : ℕ) (a r del : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (A : Mat k (j + 1)) (Q : OO j) (η : E j) : ℂ :=
  ∫ z, phiD M a r del ρ σ Q (A, z) *
    Complex.exp (-((inner ℝ (PA A z) (rot Q⁻¹ (emb η)) : ℝ) : ℂ) * Complex.I) ∂(σ A)

private noncomputable def bigPhi (M : ℕ) (a r del : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (Q : OO j) (w : Mat k j) (η : E j) : ℂ :=
  ∫ B in boxB k j, psiND M a r del ρ σ (backMat Q w B) Q η

private lemma norm_phiFun_le_one (M : ℕ) (a r del : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (p : Mat k (j + 1) × Z k (j + 1)) :
    ‖phiFun M a r del ρ σ p‖ ≤ 1 := by
  dsimp only [phiFun]
  split_ifs
  · by_cases h0 : Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2) = 0
    · simp [h0]
    · simp only [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      rw [div_self (norm_ne_zero_iff.mpr h0)]
  · simp

private lemma norm_phiND_le_one (M : ℕ) (a r del : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (Q : OO j) (p : Mat k (j + 1) × Z k (j + 1)) :
    ‖phiND M a r del ρ σ Q p‖ ≤ 1 := by
  rw [phiND]
  split_ifs
  · simp
  · exact norm_phiFun_le_one M a r del ρ σ p

private lemma norm_phiD_le_one (M : ℕ) (a r del : ℝ) (ρ : Measure (Z k (j + 1)))
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (Q : OO j) (p : Mat k (j + 1) × Z k (j + 1)) :
    ‖phiD M a r del ρ σ Q p‖ ≤ 1 := by
  dsimp only [phiD]
  split_ifs
  · exact norm_phiFun_le_one M a r del ρ σ p
  · simp

private lemma continuous_Fwt_pair (M : ℕ) {r : ℝ} (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] :
    Continuous fun p : Mat k (j + 1) × Z k (j + 1) ↦
      Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2) := by
  refine continuous_of_dominated (bound := fun ξ : E (j + 1) ↦ ρ.real univ * |gfull M r ξ|) ?_ ?_ ?_ ?_
  · intro p
    exact (la_int_F (ρ.map (PA p.1)) (la_int_gfull M hr) (la_cont_gfull M r)
      (PA p.1 p.2)).aestronglyMeasurable
  · intro p
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    simp only [norm_mul, la_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hcf : ‖charFun (ρ.map (PA p.1)) ξ‖ ≤ ρ.real univ := by
      calc ‖charFun (ρ.map (PA p.1)) ξ‖
          ≤ (ρ.map (PA p.1)).real univ := norm_charFun_le _ ξ
        _ = ρ.real univ := by
            rw [Measure.real, Measure.map_apply (continuous_PA' _).measurable MeasurableSet.univ,
              Set.preimage_univ]
            rfl
    gcongr
  · exact (la_int_gfull M hr).abs.const_mul (ρ.real univ)
  · exact Filter.Eventually.of_forall fun ξ ↦
      (((continuous_charFun_PA ρ).comp (continuous_fst.prodMk continuous_const)).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((la_cont_PA continuous_fst continuous_snd).inner continuous_const)).neg.mul
            continuous_const))).mul continuous_const

private lemma isFiniteKernel_of_le_one
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (hmass : ∀ A, σ A univ ≤ 1) :
    ProbabilityTheory.IsFiniteKernel σ :=
  ⟨⟨1, ENNReal.one_lt_top, hmass⟩⟩

private lemma sum_sq_rotMat (Q : OO j) (A : Mat k (j + 1)) :
    ∑ l, ∑ i, (rotMat Q A) i l ^ 2 = ∑ l, ∑ i, A i l ^ 2 := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 := congrArg (fun x : ℝ ↦ x ^ 2) (norm_rot Q (WithLp.toLp 2 fun i ↦ A i l))
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rot, toEuclideanLin_apply_coord]
  rfl

/-- The rotation of the output space as a linear equivalence of tuples. -/
private noncomputable def rotEquiv (k : ℕ) (Q : OO j) :
    (Fin (j + 1) → Fin k → ℝ) ≃ₗ[ℝ] (Fin (j + 1) → Fin k → ℝ) where
  toFun A := rotMat Q (Matrix.of A)
  invFun A := rotMat Q⁻¹ (Matrix.of A)
  map_add' A B := Matrix.mul_add _ (Matrix.of A) (Matrix.of B)
  map_smul' c A := Matrix.mul_smul _ c (Matrix.of A)
  left_inv A := rotMat_cancel_inv Q (Matrix.of A)
  right_inv A := rotMat_inv_cancel Q (Matrix.of A)

private lemma measurePreserving_rotMat (Q : OO j) :
    MeasurePreserving (fun A : Mat k (j + 1) ↦ rotMat Q A) volume volume := by
  let L : (Fin (j + 1) → Fin k → ℝ) →ₗ[ℝ] (Fin (j + 1) → Fin k → ℝ) := (rotEquiv k Q).toLinearMap
  have hdet : LinearMap.det L ≠ 0 := (LinearEquiv.isUnit_det' (rotEquiv k Q)).ne_zero
  let U : Set (Fin (j + 1) → Fin k → ℝ) := {A | ∑ l, ∑ i, A i l ^ 2 < 1}
  have hUo : IsOpen U := by
    refine isOpen_lt ?_ continuous_const
    fun_prop
  have hU0 : (volume : Measure (Fin (j + 1) → Fin k → ℝ)) U ≠ 0 :=
    (hUo.measure_pos volume ⟨0, by simp [U]⟩).ne'
  have hUt : (volume : Measure (Fin (j + 1) → Fin k → ℝ)) U ≠ ⊤ := by
    have hsub : U ⊆ Metric.closedBall 0 1 := by
      intro A hA
      have hA' : ∑ l, ∑ i, A i l ^ 2 < 1 := hA
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro l
      have h1 : A i l ^ 2 ≤ ∑ i, A i l ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ A i l ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have h2 : ∑ i, A i l ^ 2 ≤ ∑ l, ∑ i, A i l ^ 2 :=
        Finset.single_le_sum (f := fun l ↦ ∑ i, A i l ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      linarith
    exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  have hpre : L ⁻¹' U = U := by
    ext A
    have h1 : ∑ l, ∑ i, (L A) i l ^ 2 = ∑ l, ∑ i, A i l ^ 2 := sum_sq_rotMat Q (Matrix.of A)
    change ∑ l, ∑ i, (L A) i l ^ 2 < 1 ↔ ∑ l, ∑ i, A i l ^ 2 < 1
    rw [h1]
  have hone : ENNReal.ofReal |(LinearMap.det L)⁻¹| = 1 := by
    have h1 := Measure.addHaar_preimage_linearMap
      (volume : Measure (Fin (j + 1) → Fin k → ℝ)) hdet U
    rw [hpre] at h1
    exact (ENNReal.mul_left_inj hU0 hUt).mp (h1.symm.trans (one_mul _).symm)
  have hmeas : Measurable fun A : Mat k (j + 1) ↦ rotMat Q A :=
    (la_cont_rotMat continuous_const continuous_id).measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  have h1 := Measure.addHaar_preimage_linearMap
    (volume : Measure (Fin (j + 1) → Fin k → ℝ)) hdet s
  rw [hone, one_mul] at h1
  exact h1

private lemma measurePreserving_stack :
    MeasurePreserving (fun p : E k × Mat k j ↦ stack p.1 p.2)
      ((volume : Measure (E k)).prod (volume : Measure (Mat k j)))
      (volume : Measure (Mat k (j + 1))) := by
  have h1 : MeasurePreserving (Prod.map (WithLp.ofLp : E k → Fin k → ℝ) (id : Mat k j → Mat k j))
      ((volume : Measure (E k)).prod (volume : Measure (Mat k j)))
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Mat k j))) :=
    (PiLp.volume_preserving_ofLp (Fin k)).prod (MeasurePreserving.id _)
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) ↦ Fin k → ℝ) 0).symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) ↦ Fin k → ℝ) 0).symm
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Mat k j)))
      (volume : Measure (Mat k (j + 1))) := h2
  have h4 := h3.comp h1
  have h5 : (fun p : E k × Mat k j ↦ stack p.1 p.2) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) ↦ Fin k → ℝ) 0).symm ∘
        Prod.map (WithLp.ofLp : E k → Fin k → ℝ) (id : Mat k j → Mat k j) := by
    funext p
    funext i l
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, stack_zero, Prod.map]
      rfl
    · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, stack_succ, Prod.map]
      rfl
  rw [h5]
  exact h4

private lemma measurePreserving_backMat (Q : OO j) :
    MeasurePreserving (fun p : E k × Mat k j ↦ backMat Q p.2 p.1)
      ((volume : Measure (E k)).prod (volume : Measure (Mat k j)))
      (volume : Measure (Mat k (j + 1))) :=
  (measurePreserving_rotMat Q⁻¹).comp measurePreserving_stack

private lemma measurable_phiFun (M : ℕ) (a del : ℝ) {r : ℝ} (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] :
    Measurable (phiFun M a r del ρ σ) := by
  have hF := (continuous_Fwt_pair M hr ρ).measurable
  unfold phiFun
  exact Measurable.ite (la_meas_many σ a r del).compl
    ((Complex.continuous_conj.measurable.comp hF).div
      (Complex.continuous_ofReal.measurable.comp hF.norm)) measurable_const

private lemma measurableSet_denseQ
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (a r : ℝ) :
    MeasurableSet {q : OO j × (Mat k (j + 1) × Z k (j + 1)) | q.1 ∈ denseQ σ a r q.2} := by
  have h1 : Measurable (Prod.swap :
      OO j × (Mat k (j + 1) × Z k (j + 1)) → (Mat k (j + 1) × Z k (j + 1)) × OO j) :=
    measurable_swap
  have h2 := h1 (la_meas_dense σ a r)
  exact h2

private lemma measurable_phiND (M : ℕ) (a del : ℝ) {r : ℝ} (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] :
    Measurable fun q : OO j × (Mat k (j + 1) × Z k (j + 1)) ↦ phiND M a r del ρ σ q.1 q.2 := by
  have h1 : Measurable fun q : OO j × (Mat k (j + 1) × Z k (j + 1)) ↦ phiFun M a r del ρ σ q.2 :=
    (measurable_phiFun M a del hr ρ σ).comp measurable_snd
  unfold phiND
  exact Measurable.ite (measurableSet_denseQ σ a r).compl h1 measurable_const

private lemma measurable_phiD (M : ℕ) (a del : ℝ) {r : ℝ} (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] :
    Measurable fun q : OO j × (Mat k (j + 1) × Z k (j + 1)) ↦ phiD M a r del ρ σ q.1 q.2 := by
  have h1 : Measurable fun q : OO j × (Mat k (j + 1) × Z k (j + 1)) ↦ phiFun M a r del ρ σ q.2 :=
    (measurable_phiFun M a del hr ρ σ).comp measurable_snd
  unfold phiD
  exact Measurable.ite (measurableSet_denseQ σ a r) h1 measurable_const

private lemma measurable_psi_gen
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ]
    {φ : OO j → Mat k (j + 1) × Z k (j + 1) → ℂ}
    (hφ : Measurable fun q : OO j × (Mat k (j + 1) × Z k (j + 1)) ↦ φ q.1 q.2) :
    Measurable fun p : (Mat k (j + 1) × OO j) × E j ↦
      ∫ z, φ p.1.2 (p.1.1, z) * Complex.exp
        (-((inner ℝ (PA p.1.1 z) (rot p.1.2⁻¹ (emb p.2)) : ℝ) : ℂ) * Complex.I) ∂(σ p.1.1) := by
  have hf1 : Measurable fun p : (Mat k (j + 1) × OO j) × E j ↦ p.1.1 :=
    measurable_fst.comp measurable_fst
  have h1 : Measurable fun q : ((Mat k (j + 1) × OO j) × E j) × Z k (j + 1) ↦
      φ q.1.1.2 (q.1.1.1, q.2) :=
    hφ.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      ((hf1.comp measurable_fst).prodMk measurable_snd))
  have h2 : Continuous fun q : ((Mat k (j + 1) × OO j) × E j) × Z k (j + 1) ↦
      Complex.exp (-((inner ℝ (PA q.1.1.1 q.2) (rot q.1.1.2⁻¹ (emb q.1.2)) : ℝ) : ℂ) *
        Complex.I) := by
    have hP : Continuous fun q : ((Mat k (j + 1) × OO j) × E j) × Z k (j + 1) ↦
        PA q.1.1.1 q.2 :=
      la_cont_PA (continuous_fst.comp (continuous_fst.comp continuous_fst)) continuous_snd
    have hR : Continuous fun q : ((Mat k (j + 1) × OO j) × E j) × Z k (j + 1) ↦
        rot q.1.1.2⁻¹ (emb q.1.2) :=
      la_cont_rot (continuous_inv.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))
        (continuous_emb.comp (continuous_snd.comp continuous_fst))
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (hP.inner hR)).neg.mul continuous_const)
  exact ((h1.mul h2.measurable).stronglyMeasurable.integral_kernel_prod_right'
    (κ := σ.comap (fun p : (Mat k (j + 1) × OO j) × E j ↦ p.1.1) hf1)).measurable

private lemma measurable_psiD (M : ℕ) (a r del : ℝ) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] :
    Measurable fun p : (Mat k (j + 1) × OO j) × E j ↦
      psiD M a r del ρ σ p.1.1 p.1.2 p.2 :=
  measurable_psi_gen σ (measurable_phiD M a del hr ρ σ)

private lemma measurable_psiND (M : ℕ) (a r del : ℝ) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] :
    Measurable fun p : (Mat k (j + 1) × OO j) × E j ↦
      psiND M a r del ρ σ p.1.1 p.1.2 p.2 :=
  measurable_psi_gen σ (measurable_phiND M a del hr ρ σ)

private lemma continuous_backMat :
    Continuous fun q : (OO j × Mat k j) × E k ↦ backMat q.1.1 q.1.2 q.2 :=
  la_cont_rotMat (continuous_inv.comp (continuous_fst.comp continuous_fst))
    (la_cont_stack continuous_snd (continuous_snd.comp continuous_fst))

private lemma measurable_bigPhi (M : ℕ) (a r del : ℝ) (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] :
    Measurable fun p : (OO j × Mat k j) × E j ↦
      bigPhi M a r del ρ σ p.1.1 p.1.2 p.2 := by
  have hq : Measurable fun q : ((OO j × Mat k j) × E j) × E k ↦ (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hb : Measurable fun q : (OO j × Mat k j) × E k ↦ backMat q.1.1 q.1.2 q.2 :=
    continuous_backMat.measurable
  have h2' := hb.comp hq
  have h2 : Measurable fun q : ((OO j × Mat k j) × E j) × E k ↦
      backMat q.1.1.1 q.1.1.2 q.2 := h2'
  have hQ : Measurable fun q : ((OO j × Mat k j) × E j) × E k ↦ q.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hη : Measurable fun q : ((OO j × Mat k j) × E j) × E k ↦ q.1.2 :=
    measurable_snd.comp measurable_fst
  have h4 : Measurable fun q : ((OO j × Mat k j) × E j) × E k ↦
      ((backMat q.1.1.1 q.1.1.2 q.2, q.1.1.1), q.1.2) := (h2.prodMk hQ).prodMk hη
  have h3' := (measurable_psiND M a r del hr ρ σ).comp h4
  have h3 : Measurable fun q : ((OO j × Mat k j) × E j) × E k ↦
      psiND M a r del ρ σ (backMat q.1.1.1 q.1.1.2 q.2) q.1.1.1 q.1.2 := h3'
  have h5 := h3.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (E k)).restrict (boxB k j))
  exact h5.measurable

private lemma gauss_coef {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (j : ℕ) :
    (Real.pi / (c * r ^ 2)) ^ ((j : ℝ) / 2) =
      (Real.pi / c) ^ ((j : ℝ) / 2) * r ^ (-(j : ℝ)) := by
  have h1 : Real.pi / (c * r ^ 2) = Real.pi / c * r ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hr.le, Real.rpow_two]; field_simp
  rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le]
  congr 2; ring

/-! ### The pairs with fixed lower rows -/

private lemma measurable_backMat_row (Q : OO j) (w : Mat k j) :
    Measurable fun B : E k ↦ backMat Q w B := by
  have h1 : Continuous fun B : E k ↦ stack B w := la_cont_stack continuous_id continuous_const
  have h2 : Continuous fun B : E k ↦ rotMat Q⁻¹ (stack B w) := la_cont_rotMat continuous_const h1
  exact h2.measurable

/-- The measure on pairs `(B, z)` for fixed lower rows `w`. -/
private noncomputable def rowMeas (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (Q : OO j) (w : Mat k j) : Measure (E k × Z k (j + 1)) :=
  Measure.compProd ((volume : Measure (E k)).restrict (boxB k j))
    (σ.comap (fun B ↦ backMat Q w B) (measurable_backMat_row Q w))

/-- The projection to the hyperplane for fixed lower rows. -/
private noncomputable def rowPi (Q : OO j) (w : Mat k j) (x : E k × Z k (j + 1)) : E j :=
  tailE (rot Q (PA (backMat Q w x.1) x.2))

private lemma measurable_rowPi (Q : OO j) (w : Mat k j) :
    Measurable (rowPi Q w : E k × Z k (j + 1) → E j) := by
  have h1 : Continuous fun x : E k × Z k (j + 1) ↦ stack x.1 w :=
    la_cont_stack continuous_fst continuous_const
  have h2 : Continuous fun x : E k × Z k (j + 1) ↦ rotMat Q⁻¹ (stack x.1 w) :=
    la_cont_rotMat continuous_const h1
  have h3 := (la_cont_tail (la_cont_rot (continuous_const (y := Q))
    (la_cont_PA h2 continuous_snd))).measurable
  exact h3

private lemma isFinite_boxB : IsFiniteMeasure ((volume : Measure (E k)).restrict (boxB k j)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (volume_boxB_pos_lt_top k j).2⟩

private lemma isFinite_rowMeas (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (Q : OO j) (w : Mat k j) :
    IsFiniteMeasure (rowMeas σ Q w) := by
  have := isFinite_boxB (k := k) (j := j)
  unfold rowMeas
  infer_instance

private lemma rowMeas_univ (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (Q : OO j) (w : Mat k j) :
    rowMeas σ Q w univ = ∫⁻ B in boxB k j, σ (backMat Q w B) univ := by
  have := isFinite_boxB (k := k) (j := j)
  rw [rowMeas, Measure.compProd_apply MeasurableSet.univ]
  rfl

private lemma slab_eq (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (Q : OO j) (w : Mat k j) (r : ℝ) (y : E j) :
    slab σ r Q w y = (rowMeas σ Q w).map (rowPi Q w) (Metric.closedBall y r) := by
  have := isFinite_boxB (k := k) (j := j)
  have hs : MeasurableSet (Metric.closedBall y r) := measurableSet_closedBall
  rw [Measure.map_apply (measurable_rowPi Q w) hs, rowMeas,
    Measure.compProd_apply (measurable_rowPi Q w hs)]
  unfold slab
  refine lintegral_congr fun B ↦ ?_
  rw [ProbabilityTheory.Kernel.comap_apply]
  refine congrArg (σ (backMat Q w B)) (Set.ext fun z ↦ ?_)
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, rowPi, Set.mem_setOf_eq]

private lemma pair_restrict_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {π : X → E j} (hπ : Measurable π) {S : Set (E j)} (hS : MeasurableSet S) {φ : X → ℂ}
    (hφ1 : ∀ x, ‖φ x‖ ≤ 1) (hφ0 : ∀ x, φ x ≠ 0 → π x ∈ S) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∫⁻ x, ∫⁻ x', ENNReal.ofReal (‖φ x‖ * ‖φ x'‖ *
        Real.exp (-‖π x - π x'‖ ^ 2 / (4 * (c * r ^ 2)))) ∂μ ∂μ ≤
      ∫⁻ y in S, ∫⁻ y' in S, ENNReal.ofReal (Real.exp (-(1 / (4 * c)) * ‖y - y'‖ ^ 2 / r ^ 2))
        ∂(μ.map π) ∂(μ.map π) := by
  obtain ⟨Ke, hKe⟩ : ∃ Ke : E j × E j → ℝ≥0∞, Ke = fun q ↦
      ENNReal.ofReal (Real.exp (-(1 / (4 * c)) * ‖q.1 - q.2‖ ^ 2 / r ^ 2)) := ⟨_, rfl⟩
  have hKm : Measurable Ke := by
    have h1 : Continuous fun q : E j × E j ↦
        Real.exp (-(1 / (4 * c)) * ‖q.1 - q.2‖ ^ 2 / r ^ 2) := by fun_prop
    have h2 := ENNReal.measurable_ofReal.comp h1.measurable
    rw [hKe]; exact h2
  have hKe' : ∀ y y' : E j,
      ENNReal.ofReal (Real.exp (-(1 / (4 * c)) * ‖y - y'‖ ^ 2 / r ^ 2)) = Ke (y, y') := by
    intro y y'; rw [hKe]
  simp_rw [hKe']
  have h1 : ∀ y, ∫⁻ y' in S, Ke (y, y') ∂(μ.map π) = ∫⁻ x' in π ⁻¹' S, Ke (y, π x') ∂μ := by
    intro y
    have h2 : Measurable fun y' ↦ Ke (y, y') := by
      have h3 := hKm.comp (measurable_prodMk_left (x := y))
      exact h3
    exact setLIntegral_map hS h2 hπ
  have h4 : Measurable fun y ↦ ∫⁻ y' in S, Ke (y, y') ∂(μ.map π) := hKm.lintegral_prod_right'
  rw [setLIntegral_map hS h4 hπ]
  simp_rw [h1]
  rw [← lintegral_indicator (hπ hS)]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : φ x = 0
  · simp [hx]
  rw [Set.indicator_of_mem (show x ∈ π ⁻¹' S from hφ0 x hx), ← lintegral_indicator (hπ hS)]
  refine lintegral_mono fun x' ↦ ?_
  by_cases hx' : φ x' = 0
  · simp [hx']
  rw [Set.indicator_of_mem (show x' ∈ π ⁻¹' S from hφ0 x' hx'), ← hKe']
  apply ENNReal.ofReal_le_ofReal
  have h12 : ‖φ x‖ * ‖φ x'‖ ≤ 1 := by
    simpa using mul_le_mul (hφ1 x) (hφ1 x') (norm_nonneg _) zero_le_one
  have e2 : -‖π x - π x'‖ ^ 2 / (4 * (c * r ^ 2)) =
      -(1 / (4 * c)) * ‖π x - π x'‖ ^ 2 / r ^ 2 := by field_simp
  rw [e2]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h12

private lemma measurable_ball_mass (μ : Measure (E j)) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable fun y ↦ μ (Metric.closedBall y r) := by
  have h1 : MeasurableSet {q : E j × E j | dist q.2 q.1 ≤ r} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  exact measurable_measure_prodMk_left (ν := μ) h1

private lemma lowRows_backMat (Q : OO j) (w : Mat k j) (B : E k) :
    lowRows (rotMat Q (backMat Q w B)) = w := by
  rw [backMat, rotMat_inv_cancel, lowRows_stack]

private lemma measurable_phi_row {φ : OO j → Mat k (j + 1) × Z k (j + 1) → ℂ}
    (hφ : Measurable fun q : OO j × (Mat k (j + 1) × Z k (j + 1)) ↦ φ q.1 q.2)
    (Q : OO j) (w : Mat k j) :
    Measurable fun x : E k × Z k (j + 1) ↦ φ Q (backMat Q w x.1, x.2) := by
  have h1 : Measurable fun x : E k × Z k (j + 1) ↦ backMat Q w x.1 :=
    (measurable_backMat_row Q w).comp measurable_fst
  have h2 : Measurable fun x : E k × Z k (j + 1) ↦ (Q, (backMat Q w x.1, x.2)) :=
    measurable_const.prodMk (h1.prodMk measurable_snd)
  have h3 := hφ.comp h2
  exact h3

private lemma bigPhi_eq (M : ℕ) (a del : ℝ) {r : ℝ} (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (Q : OO j) (w : Mat k j) (η : E j) :
    bigPhi M a r del ρ σ Q w η = ∫ x, phiND M a r del ρ σ Q (backMat Q w x.1, x.2) *
      Complex.exp (-((inner ℝ (rowPi Q w x) η : ℝ) : ℂ) * Complex.I) ∂(rowMeas σ Q w) := by
  have hB := isFinite_boxB (k := k) (j := j)
  have hfin := isFinite_rowMeas σ Q w
  have h1 := measurable_phi_row (measurable_phiND M a del hr ρ σ) Q w
  have h2 : Measurable fun x : E k × Z k (j + 1) ↦
      Complex.exp (-((inner ℝ (rowPi Q w x) η : ℝ) : ℂ) * Complex.I) := by
    have h3 : Continuous fun y : E j ↦
        Complex.exp (-((inner ℝ y η : ℝ) : ℂ) * Complex.I) := by fun_prop
    have h4 := h3.measurable.comp (measurable_rowPi (k := k) Q w)
    exact h4
  have hint : Integrable (fun x ↦ phiND M a r del ρ σ Q (backMat Q w x.1, x.2) *
      Complex.exp (-((inner ℝ (rowPi Q w x) η : ℝ) : ℂ) * Complex.I)) (rowMeas σ Q w) := by
    refine (integrable_const (1 : ℝ)).mono' (h1.mul h2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, la_norm_e, mul_one]
    exact norm_phiND_le_one M a r del ρ σ Q _
  rw [rowMeas] at hint ⊢
  rw [Measure.integral_compProd hint]
  unfold bigPhi psiND
  refine integral_congr_ae (Filter.Eventually.of_forall fun B ↦ ?_)
  simp only [inner_rot_inv_emb]
  rfl

private lemma bigPhi_gauss_le_unif (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ) (a r del : ℝ), 0 < r →
      ∀ (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
        (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
        [ProbabilityTheory.IsFiniteKernel σ] (Q : OO j) (w : Mat k j),
        ∫⁻ η : E j, ENNReal.ofReal (Real.exp (-c * r ^ 2 * ‖η‖ ^ 2) *
            ‖bigPhi M a r del ρ σ Q w η‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (K * r ^ (a - (j : ℝ))) *
            ∫⁻ B in boxB k j, σ (backMat Q w B) univ := by
  obtain ⟨K₀, hK₀, hgrid⟩ := gauss_pair_of_ball_le (j := j) hj (c := 1 / (4 * c)) (by positivity)
  refine ⟨(Real.pi / c) ^ ((j : ℝ) / 2) * K₀, by positivity, ?_⟩
  intro M a r del hr ρ _ σ _ Q w
  have hfin := isFinite_rowMeas σ Q w
  have hπ := measurable_rowPi (k := k) Q w
  have hφm := measurable_phi_row (measurable_phiND M a del hr ρ σ) Q w
  have hφ1 : ∀ x : E k × Z k (j + 1), ‖phiND M a r del ρ σ Q (backMat Q w x.1, x.2)‖ ≤ 1 :=
    fun x ↦ norm_phiND_le_one M a r del ρ σ Q _
  obtain ⟨S, hSdef⟩ : ∃ S : Set (E j), S = {y | (rowMeas σ Q w).map (rowPi Q w)
      (Metric.closedBall y r) < ENNReal.ofReal (r ^ a)} := ⟨_, rfl⟩
  have hS : MeasurableSet S := by
    rw [hSdef]
    exact measurableSet_lt (measurable_ball_mass _ r) measurable_const
  have hφ0 : ∀ x : E k × Z k (j + 1),
      phiND M a r del ρ σ Q (backMat Q w x.1, x.2) ≠ 0 → rowPi Q w x ∈ S := by
    intro x hx
    rw [hSdef, Set.mem_setOf_eq, ← slab_eq]
    by_contra hlt
    apply hx
    have hd : Q ∈ denseQ σ a r (backMat Q w x.1, x.2) := by
      change ENNReal.ofReal (r ^ a) ≤ slab σ r Q (lowRows (rotMat Q (backMat Q w x.1)))
        (tailE (rot Q (PA (backMat Q w x.1) x.2)))
      rw [lowRows_backMat]
      exact not_lt.mp hlt
    rw [phiND]
    simp [hd]
  have h1 := gaussian_fourier_sq (c := c * r ^ 2) (by positivity) (rowMeas σ Q w) _ hφm hφ1 _ hπ
  have h2 := pair_restrict_le (rowMeas σ Q w) hπ hS hφ1 hφ0 hc hr
  have h3 := hgrid ((rowMeas σ Q w).map (rowPi Q w)) S r (r ^ a) hS hr (Real.rpow_nonneg hr.le _)
    (fun y hy ↦ by rw [hSdef] at hy; exact (show _ < _ from hy).le)
  rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, rowMeas_univ] at h3
  have e1 : ∀ η : E j, -c * r ^ 2 * ‖η‖ ^ 2 = -(c * r ^ 2) * ‖η‖ ^ 2 := fun η ↦ by ring
  simp_rw [e1, bigPhi_eq M a del hr ρ σ Q w]
  refine (h1.trans (mul_le_mul_right (h2.trans h3) _)).trans (le_of_eq ?_)
  rw [gauss_coef hc hr, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [show a - (j : ℝ) = -(j : ℝ) + a by ring, Real.rpow_add hr]
  ring

/-! ### Duality with the average over hyperplanes -/

private lemma norm_charFun_PA_le (ρ : Measure (Z k m)) [IsFiniteMeasure ρ] (A : Mat k m)
    (ξ : E m) : ‖charFun (ρ.map (PA A)) ξ‖ ≤ ρ.real univ := by
  refine (norm_charFun_le _ ξ).trans (le_of_eq ?_)
  rw [Measure.real, Measure.map_apply (continuous_PA' A).measurable MeasurableSet.univ,
    Set.preimage_univ]
  rfl

/-- The integrand of the average over hyperplanes, without the phase function. -/
private noncomputable def rk (M : ℕ) (r : ℝ) (ρ : Measure (Z k (j + 1)))
    (p : Mat k (j + 1) × Z k (j + 1)) (q : OO j × E j) : ℂ :=
  ((‖q.2‖ * gfull M r q.2 : ℝ) : ℂ) * (charFun (ρ.map (PA p.1)) (rot q.1⁻¹ (emb q.2)) *
    Complex.exp (-((inner ℝ (PA p.1 p.2) (rot q.1⁻¹ (emb q.2)) : ℝ) : ℂ) * Complex.I))

private lemma norm_rk_le (M : ℕ) (r : ℝ) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (p : Mat k (j + 1) × Z k (j + 1)) (q : OO j × E j) :
    ‖rk M r ρ p q‖ ≤ ρ.real univ * (‖q.2‖ * |gfull M r q.2|) := by
  have h1 := norm_charFun_PA_le ρ p.1 (rot q.1⁻¹ (emb q.2))
  rw [rk, norm_mul, norm_mul, la_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma continuous_hypPt : Continuous fun q : OO j × E j ↦ rot q.1⁻¹ (emb q.2) :=
  la_cont_rot (continuous_inv.comp continuous_fst) (continuous_emb.comp continuous_snd)

private lemma continuous_rk (M : ℕ) (r : ℝ) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] :
    Continuous fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦ rk M r ρ x.1 x.2 := by
  have hT : Continuous fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦
      rot x.2.1⁻¹ (emb x.2.2) := by
    have h := (continuous_hypPt (j := j)).comp
      (continuous_snd (X := Mat k (j + 1) × Z k (j + 1)) (Y := OO j × E j))
    exact h
  have hA : Continuous fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦ x.1.1 :=
    continuous_fst.comp continuous_fst
  have hz : Continuous fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦ x.1.2 :=
    continuous_snd.comp continuous_fst
  have hη : Continuous fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦ x.2.2 :=
    continuous_snd.comp continuous_snd
  have hg : Continuous fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦
      gfull M r x.2.2 := by
    have h := (la_cont_gfull (m := j) M r).comp hη
    exact h
  have h1 : Continuous fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦
      ((‖x.2.2‖ * gfull M r x.2.2 : ℝ) : ℂ) := by
    have h := Complex.continuous_ofReal.comp (hη.norm.mul hg)
    exact h
  have h2 : Continuous fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦
      charFun (ρ.map (PA x.1.1)) (rot x.2.1⁻¹ (emb x.2.2)) := by
    have h := (continuous_charFun_PA ρ).comp (hA.prodMk hT)
    exact h
  have h3 : Continuous fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦
      Complex.exp (-((inner ℝ (PA x.1.1 x.1.2) (rot x.2.1⁻¹ (emb x.2.2)) : ℝ) : ℂ) *
        Complex.I) := by
    have h4 := (la_cont_PA hA hz).inner (𝕜 := ℝ) hT
    have h5 := Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp h4).neg.mul (continuous_const (y := Complex.I)))
    exact h5
  have h6 := h1.mul (h2.mul h3)
  exact h6

private lemma integrable_norm_gfull (M : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable fun η : E j ↦ ‖η‖ * |gfull M r η| := by
  obtain ⟨C, c, hC, hc, h⟩ := norm_mul_abs_gfull_le (j := j) M
  have h1 := (la_gauss (m := j) (b := c * r ^ 2) (by positivity)).const_mul (C * r⁻¹)
  have h2 : Continuous fun η : E j ↦ ‖η‖ * |gfull M r η| :=
    continuous_norm.mul (la_cont_gfull M r).abs
  refine h1.mono' h2.aestronglyMeasurable (Filter.Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (h r hr η).trans (le_of_eq ?_)
  congr 2; ring

private lemma integrable_phi_rk (M : ℕ) {r : ℝ} (hr : 0 < r) (ρ : Measure (Z k (j + 1)))
    [IsFiniteMeasure ρ] (ν : Measure (Mat k (j + 1) × Z k (j + 1))) [IsFiniteMeasure ν]
    {φ : OO j → Mat k (j + 1) × Z k (j + 1) → ℂ}
    (hφ : Measurable fun q : OO j × (Mat k (j + 1) × Z k (j + 1)) ↦ φ q.1 q.2)
    (hφ1 : ∀ Q p, ‖φ Q p‖ ≤ 1) :
    Integrable (fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦
      φ x.2.1 x.1 * rk M r ρ x.1 x.2) (ν.prod ((haarO (j + 1)).prod volume)) := by
  have h1 := (((integrable_norm_gfull (j := j) M hr).comp_snd (haarO (j + 1))).const_mul
    (ρ.real univ)).comp_snd ν
  have h2 : Measurable fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦ (x.2.1, x.1) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have h3 := hφ.comp h2
  have h4 := (h3.mul (continuous_rk M r ρ).measurable).aestronglyMeasurable
    (μ := ν.prod ((haarO (j + 1)).prod (volume : Measure (E j))))
  refine h1.mono' h4 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hφ1 _ _)).trans (norm_rk_le M r ρ x.1 x.2)

private lemma polar_bochner {C_pol : ℝ} (hCpol : 0 < C_pol)
    (hpol : ∀ f : E (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (emb η)) ∂volume ∂haarO (j + 1) =
        ENNReal.ofReal C_pol * ∫⁻ ξ, f ξ)
    {f : E (j + 1) → ℂ} (hf : Continuous f) :
    ∫ q : OO j × E j, ((‖q.2‖ : ℝ) : ℂ) * f (rot q.1⁻¹ (emb q.2))
      ∂((haarO (j + 1)).prod volume) = (C_pol : ℂ) * ∫ ξ, f ξ := by
  have hT : Measurable fun q : OO j × E j ↦ rot q.1⁻¹ (emb q.2) := continuous_hypPt.measurable
  have hw : Measurable fun q : OO j × E j ↦ ‖q.2‖₊ := measurable_snd.nnnorm
  have hmap : (((haarO (j + 1)).prod (volume : Measure (E j))).withDensity
      (fun q ↦ (‖q.2‖₊ : ℝ≥0∞))).map (fun q : OO j × E j ↦ rot q.1⁻¹ (emb q.2)) =
        ENNReal.ofReal C_pol • (volume : Measure (E (j + 1))) := by
    refine Measure.ext fun s hs ↦ ?_
    have h1 := hpol (s.indicator 1) (measurable_one.indicator hs)
    rw [lintegral_indicator_one hs] at h1
    rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), Measure.smul_apply, smul_eq_mul,
      ← h1, ← lintegral_indicator (hT hs),
      lintegral_prod _ (hw.coe_nnreal_ennreal.indicator (hT hs)).aemeasurable]
    refine lintegral_congr fun Q ↦ lintegral_congr fun η ↦ ?_
    have e1 : ENNReal.ofReal ‖η‖ = (‖η‖₊ : ℝ≥0∞) := by
      rw [ofReal_norm]; rfl
    by_cases hQ : rot Q⁻¹ (emb η) ∈ s
    · rw [Set.indicator_of_mem hQ,
        Set.indicator_of_mem (show (Q, η) ∈ (fun q : OO j × E j ↦ rot q.1⁻¹ (emb q.2)) ⁻¹' s
          from hQ), e1, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hQ,
        Set.indicator_of_notMem (show (Q, η) ∉ (fun q : OO j × E j ↦ rot q.1⁻¹ (emb q.2)) ⁻¹' s
          from hQ), mul_zero]
  have h2 := integral_withDensity_eq_integral_smul
    (μ := (haarO (j + 1)).prod (volume : Measure (E j))) hw
    (fun q : OO j × E j ↦ f (rot q.1⁻¹ (emb q.2)))
  have h3 := integral_map (μ := ((haarO (j + 1)).prod (volume : Measure (E j))).withDensity
    (fun q ↦ (‖q.2‖₊ : ℝ≥0∞))) hT.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hCpol.le, h2] at h3
  rw [Complex.real_smul] at h3
  rw [h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  change _ = ‖q.2‖₊ • f (rot q.1⁻¹ (emb q.2))
  rw [NNReal.smul_def, Complex.real_smul]
  rfl

private lemma integral_rk {C_pol : ℝ} (hCpol : 0 < C_pol)
    (hpol : ∀ f : E (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (emb η)) ∂volume ∂haarO (j + 1) =
        ENNReal.ofReal C_pol * ∫⁻ ξ, f ξ)
    (M : ℕ) (r : ℝ) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (p : Mat k (j + 1) × Z k (j + 1)) :
    ∫ q, rk M r ρ p q ∂((haarO (j + 1)).prod volume) =
      (C_pol : ℂ) * Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2) := by
  have h1 : Continuous fun ξ : E (j + 1) ↦ charFun (ρ.map (PA p.1)) ξ := by
    have h := (continuous_charFun_PA ρ).comp (continuous_const (y := p.1) |>.prodMk continuous_id)
    exact h
  have h2 : Continuous fun ξ : E (j + 1) ↦
      Complex.exp (-((inner ℝ (PA p.1 p.2) ξ : ℝ) : ℂ) * Complex.I) := by fun_prop
  have h3 : Continuous fun ξ : E (j + 1) ↦ ((gfull M r ξ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (la_cont_gfull M r)
  have h5 : Continuous fun ξ : E (j + 1) ↦ charFun (ρ.map (PA p.1)) ξ *
      Complex.exp (-((inner ℝ (PA p.1 p.2) ξ : ℝ) : ℂ) * Complex.I) * ((gfull M r ξ : ℝ) : ℂ) :=
    (h1.mul h2).mul h3
  have h4 := polar_bochner hCpol hpol h5
  rw [Fwt, ← h4]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [rk, gfull_rot_inv_emb, Complex.ofReal_mul]
  ring

private lemma dual_split_bound {C_pol : ℝ} (hCpol : 0 < C_pol)
    (hpol : ∀ f : E (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (emb η)) ∂volume ∂haarO (j + 1) =
        ENNReal.ofReal C_pol * ∫⁻ ξ, f ξ)
    (M : ℕ) {r : ℝ} (hr : 0 < r) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (ν : Measure (Mat k (j + 1) × Z k (j + 1))) [IsFiniteMeasure ν]
    {φ₀ : Mat k (j + 1) × Z k (j + 1) → ℂ} {φ₁ φ₂ : OO j → Mat k (j + 1) × Z k (j + 1) → ℂ}
    (hφ₁ : Measurable fun q : OO j × (Mat k (j + 1) × Z k (j + 1)) ↦ φ₁ q.1 q.2)
    (hφ₂ : Measurable fun q : OO j × (Mat k (j + 1) × Z k (j + 1)) ↦ φ₂ q.1 q.2)
    (hb₁ : ∀ Q p, ‖φ₁ Q p‖ ≤ 1) (hb₂ : ∀ Q p, ‖φ₂ Q p‖ ≤ 1)
    (hsum : ∀ Q p, φ₀ p = φ₁ Q p + φ₂ Q p) :
    ENNReal.ofReal C_pol *
      ‖∫ p, φ₀ p * Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2) ∂ν‖ₑ ≤
      ∫⁻ q, ‖∫ p, φ₁ q.1 p * rk M r ρ p q ∂ν‖ₑ ∂((haarO (j + 1)).prod volume) +
      ∫⁻ q, ‖∫ p, φ₂ q.1 p * rk M r ρ p q ∂ν‖ₑ ∂((haarO (j + 1)).prod volume) := by
  have hi₁ := integrable_phi_rk M hr ρ ν hφ₁ hb₁
  have hi₂ := integrable_phi_rk M hr ρ ν hφ₂ hb₂
  have e1 : ENNReal.ofReal C_pol = ‖((C_pol : ℝ) : ℂ)‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hCpol.le]
  have hi : Integrable (fun x : (Mat k (j + 1) × Z k (j + 1)) × (OO j × E j) ↦
      φ₁ x.2.1 x.1 * rk M r ρ x.1 x.2 + φ₂ x.2.1 x.1 * rk M r ρ x.1 x.2)
      (ν.prod ((haarO (j + 1)).prod (volume : Measure (E j)))) := hi₁.add hi₂
  have e2 : ((C_pol : ℝ) : ℂ) *
      ∫ p, φ₀ p * Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2) ∂ν =
      ∫ x, (φ₁ x.2.1 x.1 * rk M r ρ x.1 x.2 + φ₂ x.2.1 x.1 * rk M r ρ x.1 x.2)
        ∂(ν.prod ((haarO (j + 1)).prod (volume : Measure (E j)))) := by
    rw [integral_prod _ hi, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change _ = ∫ q : OO j × E j, (φ₁ q.1 p * rk M r ρ p q + φ₂ q.1 p * rk M r ρ p q)
      ∂((haarO (j + 1)).prod volume)
    have e3 : ∀ q : OO j × E j, φ₁ q.1 p * rk M r ρ p q + φ₂ q.1 p * rk M r ρ p q =
        φ₀ p * rk M r ρ p q := fun q ↦ by rw [hsum q.1 p, add_mul]
    simp_rw [e3]
    rw [integral_const_mul, integral_rk hCpol hpol]
    ring
  rw [e1, ← enorm_mul, e2, integral_add hi₁ hi₂]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [integral_prod_symm _ hi₁]
    exact enorm_integral_le_lintegral_enorm _
  · rw [integral_prod_symm _ hi₂]
    exact enorm_integral_le_lintegral_enorm _

private lemma isFinite_box : IsFiniteMeasure ((volume : Measure (Mat k m)).restrict (box k m 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_box k m zero_le_one]; exact ENNReal.ofReal_lt_top⟩

private lemma inner_compProd (M : ℕ) (r : ℝ) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] {φ : OO j → Mat k (j + 1) × Z k (j + 1) → ℂ}
    (hφ : Measurable fun q : OO j × (Mat k (j + 1) × Z k (j + 1)) ↦ φ q.1 q.2)
    (hφ1 : ∀ Q p, ‖φ Q p‖ ≤ 1) (q : OO j × E j) :
    ∫ p, φ q.1 p * rk M r ρ p q
      ∂(Measure.compProd ((volume : Measure (Mat k (j + 1))).restrict (box k (j + 1) 1)) σ) =
    ((‖q.2‖ * gfull M r q.2 : ℝ) : ℂ) * ∫ A in box k (j + 1) 1,
      charFun (ρ.map (PA A)) (rot q.1⁻¹ (emb q.2)) *
        ∫ z, φ q.1 (A, z) * Complex.exp
          (-((inner ℝ (PA A z) (rot q.1⁻¹ (emb q.2)) : ℝ) : ℂ) * Complex.I) ∂(σ A) := by
  have hfin := isFinite_box (k := k) (m := j + 1)
  have h1 : Measurable fun p : Mat k (j + 1) × Z k (j + 1) ↦ φ q.1 p := by
    have h := hφ.comp (measurable_prodMk_left (x := q.1))
    exact h
  have h2 : Measurable fun p : Mat k (j + 1) × Z k (j + 1) ↦ rk M r ρ p q := by
    have h := (continuous_rk M r ρ).measurable.comp (measurable_prodMk_right (y := q))
    exact h
  have hint : Integrable (fun p ↦ φ q.1 p * rk M r ρ p q)
      (Measure.compProd ((volume : Measure (Mat k (j + 1))).restrict (box k (j + 1) 1)) σ) := by
    refine (integrable_const (ρ.real univ * (‖q.2‖ * |gfull M r q.2|))).mono'
      (h1.mul h2).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφ1 _ _)).trans (norm_rk_le M r ρ p q)
  rw [Measure.integral_compProd hint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
  change ∫ z, φ q.1 (A, z) * rk M r ρ (A, z) q ∂(σ A) =
    ((‖q.2‖ * gfull M r q.2 : ℝ) : ℂ) * (charFun (ρ.map (PA A)) (rot q.1⁻¹ (emb q.2)) *
        ∫ z, φ q.1 (A, z) * Complex.exp
          (-((inner ℝ (PA A z) (rot q.1⁻¹ (emb q.2)) : ℝ) : ℂ) * Complex.I) ∂(σ A))
  rw [← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [rk]
  ring

private lemma integral_box_rows {F : Mat k (j + 1) → ℂ} (hF : Measurable F)
    (hF0 : ∀ A, A ∉ box k (j + 1) 1 → F A = 0) {Bd : ℝ} (hFb : ∀ A, ‖F A‖ ≤ Bd) (Q : OO j) :
    ∫ A in box k (j + 1) 1, F A =
      ∫ w in box k j (√((j : ℝ) + 1)), ∫ B in boxB k j, F (backMat Q w B) := by
  have hmp := measurePreserving_backMat (k := k) Q
  have hfB := isFinite_boxB (k := k) (j := j)
  have hfb : IsFiniteMeasure ((volume : Measure (Mat k j)).restrict
      (box k j (√((j : ℝ) + 1)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ, volume_box k j (Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_lt_top⟩
  have hFm : Measurable fun p : E k × Mat k j ↦ F (backMat Q p.2 p.1) := by
    have h := hF.comp hmp.measurable
    exact h
  have h0 : ∀ p : E k × Mat k j, p ∉ boxB k j ×ˢ box k j (√((j : ℝ) + 1)) →
      F (backMat Q p.2 p.1) = 0 := by
    intro p hp
    apply hF0
    intro hA
    apply hp
    have h1 := rotMat_mem_box Q zero_le_one hA
    rw [backMat, rotMat_inv_cancel, mul_one] at h1
    exact ⟨fun l ↦ h1 0 l, fun i l ↦ h1 i.succ l⟩
  have hint : Integrable (fun p : E k × Mat k j ↦ F (backMat Q p.2 p.1))
      (((volume : Measure (E k)).restrict (boxB k j)).prod
        ((volume : Measure (Mat k j)).restrict (box k j (√((j : ℝ) + 1))))) :=
    (integrable_const Bd).mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ hFb _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF0, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← Measure.prod_restrict,
    integral_prod_symm _ hint]

private lemma norm_psi_le (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (hmass : ∀ A, σ A univ ≤ 1) (A : Mat k (j + 1)) {φ : Z k (j + 1) → ℂ}
    (hφ1 : ∀ z, ‖φ z‖ ≤ 1) (ξ : E (j + 1)) :
    ‖∫ z, φ z * Complex.exp (-((inner ℝ (PA A z) ξ : ℝ) : ℂ) * Complex.I) ∂(σ A)‖ ≤ 1 := by
  have hfin : IsFiniteMeasure (σ A) := ⟨(hmass A).trans_lt ENNReal.one_lt_top⟩
  have h1 := norm_integral_le_of_norm_le_const (μ := σ A) (C := 1)
    (f := fun z ↦ φ z * Complex.exp (-((inner ℝ (PA A z) ξ : ℝ) : ℂ) * Complex.I))
    (Filter.Eventually.of_forall fun z ↦ by rw [norm_mul, la_norm_e, mul_one]; exact hφ1 z)
  refine h1.trans ?_
  rw [one_mul]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hmass A)

private lemma enorm_weight (M : ℕ) (r : ℝ) (η : E j) :
    ‖((‖η‖ * gfull M r η : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (‖η‖ * |gfull M r η|) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_norm]

private lemma dense_inner_le (M : ℕ) (a del : ℝ) {r : ℝ} (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (q : OO j × E j) :
    ‖∫ p, phiD M a r del ρ σ q.1 p * rk M r ρ p q
      ∂(Measure.compProd ((volume : Measure (Mat k (j + 1))).restrict (box k (j + 1) 1)) σ)‖ₑ ≤
      ∫⁻ A in box k (j + 1) 1, ENNReal.ofReal (‖q.2‖ * |gfull M r q.2|) *
        ‖charFun (ρ.map (PA A)) (rot q.1⁻¹ (emb q.2))‖ₑ * ‖psiD M a r del ρ σ A q.1 q.2‖ₑ := by
  rw [inner_compProd M r ρ σ (measurable_phiD M a del hr ρ σ)
    (fun Q p ↦ norm_phiD_le_one M a r del ρ σ Q p) q, enorm_mul, enorm_weight]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun A ↦ ?_
  rw [enorm_mul]
  rfl

private lemma notDense_inner_le (M : ℕ) (a del : ℝ) {r : ℝ} (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ]
    (hmass : ∀ A, σ A univ ≤ 1) (hinBox : ∀ A, A ∉ box k (j + 1) 1 → σ A = 0)
    (q : OO j × E j) :
    ‖∫ p, phiND M a r del ρ σ q.1 p * rk M r ρ p q
      ∂(Measure.compProd ((volume : Measure (Mat k (j + 1))).restrict (box k (j + 1) 1)) σ)‖ₑ ≤
      ∫⁻ w in box k j (√((j : ℝ) + 1)), ENNReal.ofReal (‖q.2‖ * |gfull M r q.2|) *
        ‖charFunHyp ρ q.1 w q.2‖ₑ * ‖bigPhi M a r del ρ σ q.1 w q.2‖ₑ := by
  rw [inner_compProd M r ρ σ (measurable_phiND M a del hr ρ σ)
    (fun Q p ↦ norm_phiND_le_one M a r del ρ σ Q p) q, enorm_mul, enorm_weight]
  obtain ⟨F, hFdef⟩ : ∃ F : Mat k (j + 1) → ℂ, F = fun A ↦
      charFun (ρ.map (PA A)) (rot q.1⁻¹ (emb q.2)) * psiND M a r del ρ σ A q.1 q.2 := ⟨_, rfl⟩
  have hF : Measurable F := by
    have h1 : Measurable fun A : Mat k (j + 1) ↦ (A, rot q.1⁻¹ (emb q.2)) :=
      measurable_prodMk_right
    have h2 : Measurable fun A : Mat k (j + 1) ↦ ((A, q.1), q.2) :=
      measurable_prodMk_right.comp measurable_prodMk_right
    have h3 := (continuous_charFun_PA ρ).measurable.comp h1
    have h4 := (measurable_psiND M a r del hr ρ σ).comp h2
    rw [hFdef]
    exact h3.mul h4
  have hF0 : ∀ A, A ∉ box k (j + 1) 1 → F A = 0 := by
    intro A hA
    simp only [hFdef, psiND, hinBox A hA, integral_zero_measure, mul_zero]
  have hFb : ∀ A, ‖F A‖ ≤ ρ.real univ * 1 := by
    intro A
    rw [hFdef]
    change ‖_ * _‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (norm_charFun_PA_le ρ A _)
      (norm_psi_le σ hmass A (fun z ↦ norm_phiND_le_one M a r del ρ σ q.1 (A, z)) _)
      (norm_nonneg _) measureReal_nonneg
  have h5 := integral_box_rows hF hF0 hFb q.1
  have h6 : ∀ w : Mat k j, ∫ B in boxB k j, F (backMat q.1 w B) =
      charFunHyp ρ q.1 w q.2 * bigPhi M a r del ρ σ q.1 w q.2 := by
    intro w
    rw [bigPhi, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun B ↦ ?_)
    simp only [hFdef]
    rw [charFun_PA_backMat]
  simp_rw [h6] at h5
  rw [hFdef] at h5
  unfold psiND at h5
  rw [h5]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun w ↦ ?_
  rw [enorm_mul]

private lemma tonelli_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ] [SFinite ν]
    [SFinite τ] {X : (α × β) × γ → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ q, ∫⁻ a, X ((a, q.1), q.2) ∂μ ∂(ν.prod τ) = ∫⁻ p, X p ∂((μ.prod ν).prod τ) := by
  have h1 : Measurable fun x : (β × γ) × α ↦ ((x.2, x.1.1), x.1.2) :=
    (measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)
  have h2 : Measurable fun x : (β × γ) × α ↦ X ((x.2, x.1.1), x.1.2) := hX.comp h1
  rw [lintegral_lintegral_swap (f := fun (q : β × γ) (a : α) ↦ X ((a, q.1), q.2)) h2.aemeasurable,
    lintegral_prod _ hX.aemeasurable, lintegral_prod _ hX.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  have h3 : Measurable fun q : β × γ ↦ ((a, q.1), q.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h4 : Measurable fun q : β × γ ↦ X ((a, q.1), q.2) := hX.comp h3
  rw [lintegral_prod _ h4.aemeasurable]

private lemma tonelli_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ] [SFinite ν]
    [SFinite τ] {X : (β × α) × γ → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ q, ∫⁻ a, X ((q.1, a), q.2) ∂μ ∂(ν.prod τ) = ∫⁻ p, X p ∂((ν.prod μ).prod τ) := by
  have h1 : Measurable fun x : (β × γ) × α ↦ ((x.1.1, x.2), x.1.2) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have h2 : Measurable fun x : (β × γ) × α ↦ X ((x.1.1, x.2), x.1.2) := hX.comp h1
  have h5 : Measurable fun q : β × γ ↦ ∫⁻ a, X ((q.1, a), q.2) ∂μ := h2.lintegral_prod_right'
  rw [lintegral_prod _ h5.aemeasurable, lintegral_prod _ hX.aemeasurable,
    lintegral_prod _ hX.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun b ↦ ?_
  have h3 : Measurable fun x : γ × α ↦ ((b, x.2), x.1) :=
    (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  have h4 : Measurable fun x : γ × α ↦ X ((b, x.2), x.1) := hX.comp h3
  exact lintegral_lintegral_swap (f := fun (c : γ) (a : α) ↦ X ((b, a), c)) h4.aemeasurable

private lemma lintegral_compProd_box
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (hinBox : ∀ A, A ∉ box k (j + 1) 1 → σ A = 0)
    {f : Mat k (j + 1) × Z k (j + 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(Measure.compProd volume σ) =
      ∫⁻ p, f p ∂(Measure.compProd
        ((volume : Measure (Mat k (j + 1))).restrict (box k (j + 1) 1)) σ) := by
  have hfin := isFinite_box (k := k) (m := j + 1)
  rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hf,
    ← lintegral_indicator (measurableSet_box' k (j + 1) 1)]
  refine lintegral_congr fun A ↦ ?_
  by_cases hA : A ∈ box k (j + 1) 1
  · rw [Set.indicator_of_mem hA]
  · rw [Set.indicator_of_notMem hA, hinBox A hA, lintegral_zero_measure]

private lemma phase_eq (M : ℕ) (a del : ℝ) {r : ℝ} (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (hinBox : ∀ A, A ∉ box k (j + 1) 1 → σ A = 0) :
    ∫⁻ p in (manyD σ a r del)ᶜ,
      ‖Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ ∂(Measure.compProd volume σ) =
    ‖∫ p, phiFun M a r del ρ σ p * Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2)
      ∂(Measure.compProd ((volume : Measure (Mat k (j + 1))).restrict (box k (j + 1) 1)) σ)‖ₑ := by
  have hfin := isFinite_box (k := k) (m := j + 1)
  obtain ⟨F, hFdef⟩ : ∃ F : Mat k (j + 1) × Z k (j + 1) → ℂ,
      F = fun p ↦ Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2) := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hFdef]; exact (continuous_Fwt_pair M hr ρ).measurable
  have hFe : ∀ p : Mat k (j + 1) × Z k (j + 1),
      Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2) = F p := by intro p; rw [hFdef]
  have hFb : ∀ p, ‖F p‖ ≤ ∫ ξ : E (j + 1), ρ.real univ * |gfull M r ξ| := by
    intro p
    rw [hFdef]
    refine norm_integral_le_of_norm_le ((la_int_gfull M hr).abs.const_mul (ρ.real univ))
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, la_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_charFun_PA_le ρ p.1 ξ) (abs_nonneg _)
  have hS : MeasurableSet (manyD σ a r del)ᶜ := (la_meas_many σ a r del).compl
  simp_rw [hFe]
  have h1 : ∀ p, phiFun M a r del ρ σ p * F p =
      (((manyD σ a r del)ᶜ.indicator (fun p ↦ ‖F p‖) p : ℝ) : ℂ) := by
    intro p
    rw [phiFun]
    split_ifs with hp
    · rw [Set.indicator_of_mem hp, hFe]
      by_cases h0 : F p = 0
      · simp [h0]
      · have h2 : ((‖F p‖ : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast norm_ne_zero_iff.mpr h0
        rw [div_mul_eq_mul_div, div_eq_iff h2, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
    · rw [Set.indicator_of_notMem hp]; simp
  have h2 : Measurable fun p ↦ (manyD σ a r del)ᶜ.indicator (fun p ↦ ‖F p‖) p :=
    hFm.norm.indicator hS
  have hnn : ∀ p, 0 ≤ (manyD σ a r del)ᶜ.indicator (fun p ↦ ‖F p‖) p :=
    fun p ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) p
  have hint : Integrable (fun p ↦ (manyD σ a r del)ᶜ.indicator (fun p ↦ ‖F p‖) p)
      (Measure.compProd ((volume : Measure (Mat k (j + 1))).restrict (box k (j + 1) 1)) σ) := by
    refine (integrable_const (∫ ξ : E (j + 1), ρ.real univ * |gfull M r ξ|)).mono'
      h2.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hnn p)]
    exact (Set.indicator_le_self' (fun _ _ ↦ norm_nonneg _) p).trans (hFb p)
  simp_rw [h1]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg hnn),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
    ← lintegral_indicator hS, lintegral_compProd_box σ hinBox (hFm.enorm.indicator hS)]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ (manyD σ a r del)ᶜ
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, ofReal_norm]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, ENNReal.ofReal_zero]

private lemma la_few_duality_split (M : ℕ) (a r del : ℝ) (hr : 0 < r)
    {C_pol : ℝ} (hCpol : 0 < C_pol)
    (hpol : ∀ f : E (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (emb η)) ∂volume ∂haarO (j + 1) =
        ENNReal.ofReal C_pol * ∫⁻ ξ, f ξ)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    (hmass : ∀ A, σ A univ ≤ 1) (hinBox : ∀ A, A ∉ box k (j + 1) 1 → σ A = 0) :
    ∫⁻ p in (manyD σ a r del)ᶜ,
      ‖Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
      ∂(Measure.compProd volume σ) ≤
    ENNReal.ofReal C_pol⁻¹ *
      (∫⁻ p : (OO j × Mat k j) × E j,
          ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
            ‖charFunHyp ρ p.1.1 p.1.2 p.2‖ₑ *
            ‖bigPhi M a r del ρ σ p.1.1 p.1.2 p.2‖ₑ
          ∂(((haarO (j + 1)).prod (volume.restrict (box k j (√((j : ℝ) + 1))))).prod volume) +
       ∫⁻ p : (Mat k (j + 1) × OO j) × E j,
          ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
            ‖charFun (ρ.map (PA p.1.1)) (rot p.1.2⁻¹ (emb p.2))‖ₑ *
            ‖psiD M a r del ρ σ p.1.1 p.1.2 p.2‖ₑ
          ∂(((volume.restrict (box k (j + 1) 1)).prod (haarO (j + 1))).prod volume)) := by
  have hσ : ProbabilityTheory.IsFiniteKernel σ := isFiniteKernel_of_le_one σ hmass
  have hfin := isFinite_box (k := k) (m := j + 1)
  have hC0 : ENNReal.ofReal C_pol ≠ 0 := (ENNReal.ofReal_pos.mpr hCpol).ne'
  rw [phase_eq M a del hr ρ σ hinBox, ENNReal.ofReal_inv_of_pos hCpol]
  have hsum : ∀ (Q : OO j) (p : Mat k (j + 1) × Z k (j + 1)),
      phiFun M a r del ρ σ p = phiND M a r del ρ σ Q p + phiD M a r del ρ σ Q p := by
    intro Q p
    rw [phiND, phiD]
    by_cases hQ : Q ∈ denseQ σ a r p <;> simp [hQ]
  have h1 := dual_split_bound hCpol hpol M hr ρ
    (Measure.compProd ((volume : Measure (Mat k (j + 1))).restrict (box k (j + 1) 1)) σ)
    (measurable_phiND M a del hr ρ σ) (measurable_phiD M a del hr ρ σ)
    (fun Q p ↦ norm_phiND_le_one M a r del ρ σ Q p)
    (fun Q p ↦ norm_phiD_le_one M a r del ρ σ Q p) hsum
  have hu : ∀ {α : Type} [MeasurableSpace α], Measurable fun p : α × E j ↦
      ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) := by
    intro α mα
    have h2 : Continuous fun η : E j ↦ ‖η‖ * |gfull M r η| :=
      continuous_norm.mul (la_cont_gfull M r).abs
    have h4 : Measurable (Prod.snd : α × E j → E j) := measurable_snd
    have h3 := ENNReal.measurable_ofReal.comp (h2.measurable.comp h4)
    exact h3
  have hrot : Continuous fun p : (Mat k (j + 1) × OO j) × E j ↦ rot p.1.2⁻¹ (emb p.2) :=
    la_cont_rot (continuous_inv.comp (continuous_snd.comp continuous_fst))
      (continuous_emb.comp continuous_snd)
  have hA : Continuous fun p : (Mat k (j + 1) × OO j) × E j ↦ p.1.1 :=
    continuous_fst.comp continuous_fst
  have hX₁ : Measurable fun p : (OO j × Mat k j) × E j ↦
      ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) * ‖charFunHyp ρ p.1.1 p.1.2 p.2‖ₑ *
        ‖bigPhi M a r del ρ σ p.1.1 p.1.2 p.2‖ₑ :=
    (hu.mul (continuous_charFunHyp ρ).measurable.enorm).mul
      (measurable_bigPhi M a r del hr ρ σ).enorm
  have hX₂ : Measurable fun p : (Mat k (j + 1) × OO j) × E j ↦
      ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
        ‖charFun (ρ.map (PA p.1.1)) (rot p.1.2⁻¹ (emb p.2))‖ₑ *
        ‖psiD M a r del ρ σ p.1.1 p.1.2 p.2‖ₑ := by
    have h2 := ((continuous_charFun_PA ρ).comp (hA.prodMk hrot)).measurable.enorm
    exact (hu.mul h2).mul (measurable_psiD M a r del hr ρ σ).enorm
  have h4 := lintegral_mono (μ := (haarO (j + 1)).prod (volume : Measure (E j)))
    (notDense_inner_le M a del hr ρ σ hmass hinBox)
  have h5 := lintegral_mono (μ := (haarO (j + 1)).prod (volume : Measure (E j)))
    (dense_inner_le M a del hr ρ σ)
  rw [tonelli_right ((volume : Measure (Mat k j)).restrict (box k j (√((j : ℝ) + 1))))
    (haarO (j + 1)) (volume : Measure (E j)) hX₁] at h4
  rw [tonelli_left ((volume : Measure (Mat k (j + 1))).restrict (box k (j + 1) 1))
    (haarO (j + 1)) (volume : Measure (E j)) hX₂] at h5
  have h6 := mul_le_mul_right (h1.trans (add_le_add h4 h5)) (ENNReal.ofReal C_pol)⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 ENNReal.ofReal_ne_top, one_mul] at h6
  exact h6

/-! ### Integration in the rotated rows -/

private lemma lintegral_backMat_box_le (Q : OO j) {ψ : Mat k (j + 1) → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ w in box k j (√((j : ℝ) + 1)), ∫⁻ B in boxB k j, ψ (backMat Q w B) ≤
      ∫⁻ A in box k (j + 1) ((j : ℝ) + 1), ψ A := by
  have hmp := measurePreserving_backMat (k := k) Q
  have hm : Measurable fun p : E k × Mat k j ↦ ψ (backMat Q p.2 p.1) := hψ.comp hmp.measurable
  calc ∫⁻ w in box k j (√((j : ℝ) + 1)), ∫⁻ B in boxB k j, ψ (backMat Q w B)
      = ∫⁻ p, ψ (backMat Q p.2 p.1) ∂(((volume : Measure (E k)).restrict (boxB k j)).prod
          ((volume : Measure (Mat k j)).restrict (box k j (√((j : ℝ) + 1))))) :=
        (lintegral_prod_symm (fun p : E k × Mat k j ↦ ψ (backMat Q p.2 p.1)) hm.aemeasurable).symm
    _ = ∫⁻ p in boxB k j ×ˢ box k j (√((j : ℝ) + 1)), ψ (backMat Q p.2 p.1)
          ∂((volume : Measure (E k)).prod (volume : Measure (Mat k j))) := by
        rw [Measure.prod_restrict]
    _ ≤ ∫⁻ p in (fun p : E k × Mat k j ↦ backMat Q p.2 p.1) ⁻¹' box k (j + 1) ((j : ℝ) + 1),
          ψ (backMat Q p.2 p.1) ∂((volume : Measure (E k)).prod (volume : Measure (Mat k j))) :=
        lintegral_mono_set fun p hp ↦ backMat_mem_box Q hp.1 hp.2
    _ = ∫⁻ A in box k (j + 1) ((j : ℝ) + 1), ψ A :=
        hmp.setLIntegral_comp_preimage (measurableSet_box' _ _ _) hψ

private lemma hyp_source_le {C_pol : ℝ}
    (hpol : ∀ f : E (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (emb η)) ∂volume ∂haarO (j + 1) =
        ENNReal.ofReal C_pol * ∫⁻ ξ, f ξ)
    {G : Mat k (j + 1) → E (j + 1) → ℝ≥0∞}
    (hG : Measurable fun q : Mat k (j + 1) × E (j + 1) ↦ G q.1 q.2)
    {H : (OO j × Mat k j) × E j → ℝ≥0∞} (hH : Measurable H)
    (hGH : ∀ Q w B η, H ((Q, w), η) =
      ENNReal.ofReal ‖η‖ * G (backMat Q w B) (rot Q⁻¹ (emb η))) :
    (volume : Measure (E k)) (boxB k j) *
      ∫⁻ p, H p ∂(((haarO (j + 1)).prod
        ((volume : Measure (Mat k j)).restrict (box k j (√((j : ℝ) + 1))))).prod volume) ≤
      ENNReal.ofReal C_pol * ∫⁻ A in box k (j + 1) ((j : ℝ) + 1), ∫⁻ ξ, G A ξ := by
  have hv : (volume : Measure (E k)) (boxB k j) ≠ ⊤ := (volume_boxB_pos_lt_top k j).2.ne
  have hrot : Continuous fun q : (OO j × Mat k (j + 1)) × E j ↦ rot q.1.1⁻¹ (emb q.2) :=
    la_cont_rot (continuous_inv.comp (continuous_fst.comp continuous_fst))
      (continuous_emb.comp continuous_snd)
  have hK : Measurable fun q : (OO j × Mat k (j + 1)) × E j ↦
      ENNReal.ofReal ‖q.2‖ * G q.1.2 (rot q.1.1⁻¹ (emb q.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd.norm).mul
      (hG.comp ((measurable_snd.comp measurable_fst).prodMk hrot.measurable))
  have hKi : Measurable fun q : OO j × Mat k (j + 1) ↦
      ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * G q.2 (rot q.1⁻¹ (emb η)) := hK.lintegral_prod_right'
  have h1 : (volume : Measure (E k)) (boxB k j) *
      ∫⁻ p, H p ∂(((haarO (j + 1)).prod
        ((volume : Measure (Mat k j)).restrict (box k j (√((j : ℝ) + 1))))).prod volume) =
      ∫⁻ Q, ∫⁻ w in box k j (√((j : ℝ) + 1)), ∫⁻ B in boxB k j,
        ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * G (backMat Q w B) (rot Q⁻¹ (emb η))
          ∂volume ∂volume ∂volume ∂haarO (j + 1) := by
    rw [lintegral_prod _ hH.aemeasurable,
      lintegral_prod _ hH.lintegral_prod_right'.aemeasurable, ← lintegral_const_mul' _ _ hv]
    refine lintegral_congr fun Q ↦ ?_
    rw [← lintegral_const_mul' _ _ hv]
    refine lintegral_congr fun w ↦ ?_
    have h2 : ∀ B : E k, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * G (backMat Q w B) (rot Q⁻¹ (emb η)) =
        ∫⁻ η : E j, H ((Q, w), η) := fun B ↦ lintegral_congr fun η ↦ (hGH Q w B η).symm
    simp_rw [h2]
    rw [setLIntegral_const, mul_comm]
  rw [h1]
  calc ∫⁻ Q, ∫⁻ w in box k j (√((j : ℝ) + 1)), ∫⁻ B in boxB k j,
        ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * G (backMat Q w B) (rot Q⁻¹ (emb η))
          ∂volume ∂volume ∂volume ∂haarO (j + 1)
      ≤ ∫⁻ Q, ∫⁻ A in box k (j + 1) ((j : ℝ) + 1),
          ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * G A (rot Q⁻¹ (emb η)) ∂volume ∂volume
            ∂haarO (j + 1) :=
        lintegral_mono fun Q ↦ lintegral_backMat_box_le Q
          (ψ := fun A ↦ ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * G A (rot Q⁻¹ (emb η)))
          (hKi.comp measurable_prodMk_left)
    _ = ∫⁻ A in box k (j + 1) ((j : ℝ) + 1), ∫⁻ Q,
          ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * G A (rot Q⁻¹ (emb η)) ∂volume ∂haarO (j + 1)
            ∂volume :=
        lintegral_lintegral_swap (f := fun (Q : OO j) (A : Mat k (j + 1)) ↦
          ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * G A (rot Q⁻¹ (emb η))) hKi.aemeasurable
    _ = ∫⁻ A in box k (j + 1) ((j : ℝ) + 1), ENNReal.ofReal C_pol * ∫⁻ ξ, G A ξ :=
        lintegral_congr fun A ↦ hpol (G A) (hG.comp measurable_prodMk_left)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma mass_box_le {N : ℕ}
    {σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))}
    (hmass : ∀ A, ∑ i, σ i A univ ≤ 1) :
    ∑ i, ∫⁻ A in box k (j + 1) 1, σ i A univ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * k)) := by
  rw [← lintegral_finsetSum _ fun i _ ↦
    ProbabilityTheory.Kernel.measurable_coe (σ i) MeasurableSet.univ]
  calc ∫⁻ A in box k (j + 1) 1, ∑ i, σ i A univ
      ≤ ∫⁻ _A in box k (j + 1) 1, (1 : ℝ≥0∞) := lintegral_mono fun A ↦ hmass A
    _ = volume (box k (j + 1) 1) := by rw [setLIntegral_const, one_mul]
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * k)) := by
        rw [volume_box k (j + 1) zero_le_one, mul_one]

private lemma mass_hyp_le {N : ℕ}
    {σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))}
    (hmass : ∀ A, ∑ i, σ i A univ ≤ 1) (hin : ∀ i A, A ∉ box k (j + 1) 1 → σ i A = 0) :
    ∑ i, ∫⁻ Q, ∫⁻ w in box k j (√((j : ℝ) + 1)), ∫⁻ B in boxB k j,
      σ i (backMat Q w B) univ ∂volume ∂volume ∂haarO (j + 1) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * k)) := by
  have h1 : ∀ i, ∫⁻ Q, ∫⁻ w in box k j (√((j : ℝ) + 1)), ∫⁻ B in boxB k j,
      σ i (backMat Q w B) univ ∂volume ∂volume ∂haarO (j + 1) ≤
        ∫⁻ A in box k (j + 1) 1, σ i A univ := by
    intro i
    have h2 : ∫⁻ A in box k (j + 1) ((j : ℝ) + 1), σ i A univ ≤
        ∫⁻ A in box k (j + 1) 1, σ i A univ := by
      refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
      rw [← lintegral_indicator (measurableSet_box' k (j + 1) 1)]
      refine lintegral_congr fun A ↦ ?_
      by_cases hA : A ∈ box k (j + 1) 1
      · rw [Set.indicator_of_mem hA]
      · rw [Set.indicator_of_notMem hA, hin i A hA]; rfl
    calc ∫⁻ Q, ∫⁻ w in box k j (√((j : ℝ) + 1)), ∫⁻ B in boxB k j,
          σ i (backMat Q w B) univ ∂volume ∂volume ∂haarO (j + 1)
        ≤ ∫⁻ _Q, ∫⁻ A in box k (j + 1) 1, σ i A univ ∂volume ∂haarO (j + 1) :=
          lintegral_mono fun Q ↦ (lintegral_backMat_box_le Q (ψ := fun A ↦ σ i A univ)
            (ProbabilityTheory.Kernel.measurable_coe (σ i) MeasurableSet.univ)).trans h2
      _ = ∫⁻ A in box k (j + 1) 1, σ i A univ := by
          rw [lintegral_const, measure_univ, mul_one]
  exact (Finset.sum_le_sum fun i _ ↦ h1 i).trans (mass_box_le hmass)

/-! ### Not-dense and dense bounds -/

private lemma not_dense_source {C_pol : ℝ}
    (hpol : ∀ f : E (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (emb η)) ∂volume ∂haarO (j + 1) =
        ENNReal.ofReal C_pol * ∫⁻ ξ, f ξ)
    (M : ℕ) (r : ℝ) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] :
    (volume : Measure (E k)) (boxB k j) * ∫⁻ p : (OO j × Mat k j) × E j,
        ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) * ‖charFunHyp ρ p.1.1 p.1.2 p.2‖ ^ 2)
        ∂(((haarO (j + 1)).prod (volume.restrict (box k j (√((j : ℝ) + 1))))).prod volume) ≤
      ENNReal.ofReal C_pol * ∫⁻ A in box k (j + 1) ((j : ℝ) + 1), ∫⁻ ξ : E (j + 1),
        ENNReal.ofReal (‖charFun (ρ.map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|) := by
  have hw : Continuous fun p : (OO j × Mat k j) × E j ↦ ‖p.2‖ * |gfull M r p.2| :=
    (continuous_norm.comp continuous_snd).mul
      (continuous_abs.comp ((la_cont_gfull M r).comp continuous_snd))
  refine hyp_source_le hpol
    (G := fun A ξ ↦ ENNReal.ofReal (‖charFun (ρ.map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|))
    (H := fun p ↦ ENNReal.ofReal
      ((‖p.2‖ * |gfull M r p.2|) * ‖charFunHyp ρ p.1.1 p.1.2 p.2‖ ^ 2)) ?_ ?_ ?_
  · exact ENNReal.measurable_ofReal.comp (((continuous_charFun_PA ρ).norm.pow 2).mul
      (continuous_abs.comp ((la_cont_gfull M r).comp continuous_snd))).measurable
  · exact ENNReal.measurable_ofReal.comp
      (hw.mul ((continuous_charFunHyp ρ).norm.pow 2)).measurable
  · intro Q w B η
    rw [charFun_PA_backMat, gfull_rot_inv_emb, ← ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1; ring

private lemma not_dense_test {M : ℕ} {a r del c C_eta K : ℝ} (hr : 0 < r) (hCe : 0 ≤ C_eta)
    (hK : 0 ≤ K)
    (heta : ∀ η : E j, ‖η‖ * |gfull M r η| ≤ C_eta * r⁻¹ * Real.exp (-c * r ^ 2 * ‖η‖ ^ 2))
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ]
    (hKnd : ∀ (Q : OO j) (w : Mat k j),
      ∫⁻ η : E j, ENNReal.ofReal (Real.exp (-c * r ^ 2 * ‖η‖ ^ 2) *
          ‖bigPhi M a r del ρ σ Q w η‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (K * r ^ (a - (j : ℝ))) * ∫⁻ B in boxB k j, σ (backMat Q w B) univ) :
    ∫⁻ p : (OO j × Mat k j) × E j,
        ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) * ‖bigPhi M a r del ρ σ p.1.1 p.1.2 p.2‖ ^ 2)
        ∂(((haarO (j + 1)).prod (volume.restrict (box k j (√((j : ℝ) + 1))))).prod volume) ≤
      ENNReal.ofReal (C_eta * K * r ^ (a - ((j : ℝ) + 1))) *
        ∫⁻ Q, ∫⁻ w in box k j (√((j : ℝ) + 1)), ∫⁻ B in boxB k j,
          σ (backMat Q w B) univ ∂volume ∂volume ∂haarO (j + 1) := by
  have hm : Measurable fun p : (OO j × Mat k j) × E j ↦
      ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) * ‖bigPhi M a r del ρ σ p.1.1 p.1.2 p.2‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_snd.norm.mul
      (continuous_abs.measurable.comp ((la_cont_gfull M r).measurable.comp measurable_snd))).mul
      ((measurable_bigPhi M a r del hr ρ σ).norm.pow_const 2))
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun Q ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w ↦ ?_
  generalize hΦ : bigPhi M a r del ρ σ Q w = Φ at *
  have hKQ := hKnd Q w
  rw [hΦ] at hKQ
  calc ∫⁻ η : E j, ENNReal.ofReal ((‖η‖ * |gfull M r η|) * ‖bigPhi M a r del ρ σ Q w η‖ ^ 2)
      ≤ ∫⁻ η : E j, ENNReal.ofReal (C_eta * r⁻¹) *
          ENNReal.ofReal (Real.exp (-c * r ^ 2 * ‖η‖ ^ 2) * ‖Φ η‖ ^ 2) := by
        refine lintegral_mono fun η ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), hΦ]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (heta η) (by positivity)
    _ = ENNReal.ofReal (C_eta * r⁻¹) * ∫⁻ η : E j,
          ENNReal.ofReal (Real.exp (-c * r ^ 2 * ‖η‖ ^ 2) * ‖Φ η‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (C_eta * r⁻¹) * (ENNReal.ofReal (K * r ^ (a - (j : ℝ))) *
          ∫⁻ B in boxB k j, σ (backMat Q w B) univ) := by gcongr
    _ = ENNReal.ofReal (C_eta * K * r ^ (a - ((j : ℝ) + 1))) *
          ∫⁻ B in boxB k j, σ (backMat Q w B) univ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hrp : r⁻¹ * r ^ (a - (j : ℝ)) = r ^ (a - ((j : ℝ) + 1)) := by
          rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
        rw [← hrp]; ring

private lemma sqrt_combine {A B W r x y z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hr : 0 < r) (hz : (x + y) / 2 = z) :
    √(A * W * r ^ x) * √(B * r ^ y) = √(A * B) * √W * r ^ z := by
  have hx : 0 ≤ r ^ x := Real.rpow_nonneg hr.le _
  have e1 : A * W * r ^ x * (B * r ^ y) = A * B * W * r ^ (x + y) := by
    rw [Real.rpow_add hr]; ring
  rw [← Real.sqrt_mul (by positivity), e1, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (r ^ (x + y)), ← Real.rpow_mul hr.le, ← hz]
  congr 2; ring

private lemma la_few_not_dense (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M)
    {d h D C R del : ℝ} (a : ℝ) (hC : 0 < C)
    {C_pol : ℝ} (hCpol : 0 < C_pol)
    (hpol : ∀ f : E (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (emb η)) ∂volume ∂haarO (j + 1) =
        ENNReal.ofReal C_pol * ∫⁻ ξ, f ξ) :
    ∃ C_nd : ℝ, 0 ≤ C_nd ∧ ∀ (W : ℝ), 1 ≤ W → ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))) (r : ℝ), 0 < r → r ≤ 1 →
      LAScale d h D W C R r ρ σ →
        ∑ i, ∫⁻ p : (OO j × Mat k j) × E j,
            ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
              ‖charFunHyp (ρ i) p.1.1 p.1.2 p.2‖ₑ *
              ‖bigPhi M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ₑ
            ∂(((haarO (j + 1)).prod (volume.restrict (box k j (√((j : ℝ) + 1))))).prod volume) ≤
          ENNReal.ofReal (C_nd * √W * r ^ ((d + a - 2 * ((j : ℝ) + 1)) / 2)) := by
  obtain ⟨C_src, hCsrc0, hSrc⟩ :=
    la_source_bound (k := k) (j := j) hk hj hM (d := d) (D := D) (C := C)
      (b := (j : ℝ) + 1) hC (by positivity)
  obtain ⟨C_eta, c_eta, hCeta0, hceta, heta⟩ := norm_mul_abs_gfull_le (j := j) M
  obtain ⟨K_nd, hKnd0, hKnd⟩ := bigPhi_gauss_le_unif (k := k) (j := j) hj hceta
  obtain ⟨hvB_pos, hvB_lt⟩ := volume_boxB_pos_lt_top k j
  obtain ⟨vB, hvB_def⟩ : ∃ vB : ℝ, vB = ((volume : Measure (E k)) (boxB k j)).toReal := ⟨_, rfl⟩
  have hvB_pos' : 0 < vB := by rw [hvB_def]; exact ENNReal.toReal_pos hvB_pos.ne' hvB_lt.ne
  have hvB_eq : (volume : Measure (E k)) (boxB k j) = ENNReal.ofReal vB := by
    rw [hvB_def, ENNReal.ofReal_toReal hvB_lt.ne]
  have hA_c : 0 ≤ vB⁻¹ * C_pol * C_src := by positivity
  have hB_c : 0 ≤ C_eta * K_nd * (2 : ℝ) ^ ((j + 1) * k) := by positivity
  refine ⟨√((vB⁻¹ * C_pol * C_src) * (C_eta * K_nd * (2 : ℝ) ^ ((j + 1) * k))),
    Real.sqrt_nonneg _, ?_⟩
  intro W hW N ρ σ r hr hr1 hS
  have hW0 : 0 ≤ W := by linarith
  have hfin : ∀ i, IsFiniteMeasure (ρ i) := hS.fin
  have hfk : ∀ i, ProbabilityTheory.IsFiniteKernel (σ i) := fun i ↦
    isFiniteKernel_of_le_one (σ i) fun A ↦
      (Finset.single_le_sum (fun l _ ↦ zero_le) (Finset.mem_univ i)).trans (hS.mass A)
  have hu : Continuous fun p : (OO j × Mat k j) × E j ↦ ‖p.2‖ * |gfull M r p.2| :=
    (continuous_norm.comp continuous_snd).mul
      (continuous_abs.comp ((la_cont_gfull M r).comp continuous_snd))
  -- the source factor
  have hSf : ∑ i, ∫⁻ p : (OO j × Mat k j) × E j,
        ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) * ‖charFunHyp (ρ i) p.1.1 p.1.2 p.2‖ ^ 2)
        ∂(((haarO (j + 1)).prod (volume.restrict (box k j (√((j : ℝ) + 1))))).prod volume) ≤
      ENNReal.ofReal (vB⁻¹ * C_pol * C_src * W * r ^ (d - ((j : ℝ) + 1))) := by
    have h1 := hSrc W hW0 N ρ r hr hfin hS.ball hS.total
    have h2 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      not_dense_source hpol M r (ρ i))
    rw [← Finset.mul_sum, ← Finset.mul_sum, hvB_eq] at h2
    have h3 := h2.trans (mul_le_mul_right h1 _)
    have hne0 : ENNReal.ofReal vB ≠ 0 := (ENNReal.ofReal_pos.mpr hvB_pos').ne'
    have h4 := mul_le_mul_right h3 (ENNReal.ofReal vB)⁻¹
    rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul] at h4
    refine h4.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_inv_of_pos hvB_pos', ← ENNReal.ofReal_mul hCpol.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  -- the test factor
  have hTf : ∑ i, ∫⁻ p : (OO j × Mat k j) × E j,
        ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) *
          ‖bigPhi M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ ^ 2)
        ∂(((haarO (j + 1)).prod (volume.restrict (box k j (√((j : ℝ) + 1))))).prod volume) ≤
      ENNReal.ofReal (C_eta * K_nd * (2 : ℝ) ^ ((j + 1) * k) * r ^ (a - ((j : ℝ) + 1))) := by
    have h2 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      not_dense_test hr hCeta0 hKnd0 (heta r hr) (ρ i) (σ i)
        (fun Q w ↦ hKnd M a r del hr (ρ i) (σ i) Q w))
    rw [← Finset.mul_sum] at h2
    refine (h2.trans (mul_le_mul_right (mass_hyp_le hS.mass hS.inBox) _)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (weighted_cs hu.measurable (fun p ↦ by positivity)
    (fun i ↦ (continuous_charFunHyp (ρ i)).measurable)
    (fun i ↦ measurable_bigPhi M a r del hr (ρ i) (σ i))
    (by positivity) (by positivity) hSf hTf).trans (le_of_eq ?_)
  rw [sqrt_combine hA_c hB_c hW0 hr (z := (d + a - 2 * ((j : ℝ) + 1)) / 2) (by ring)]

private lemma tailE_rot_sub (Q : OO j) (x y : E (j + 1)) :
    tailE (rot Q x) - tailE (rot Q y) = tailE (rot Q (x - y)) := by
  ext l; simp [tailE, rot, map_sub]

private lemma measurable_gKer (c r : ℝ) :
    Measurable fun q : (OO j × E (j + 1)) × E (j + 1) ↦
      ENNReal.ofReal (Real.exp (-c * ‖tailE (rot q.1.1 (q.1.2 - q.2))‖ ^ 2 / r ^ 2)) := by
  have hc : Continuous fun q : (OO j × E (j + 1)) × E (j + 1) ↦
      ‖tailE (rot q.1.1 (q.1.2 - q.2))‖ :=
    continuous_norm.comp (la_cont_tail (la_cont_rot (continuous_fst.comp continuous_fst)
      ((continuous_snd.comp continuous_fst).sub continuous_snd)))
  exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    ((measurable_const.mul (hc.measurable.pow_const 2)).div_const _))

private lemma dense_pair {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (Q : OO j) (A : Mat k (j + 1))
    (ν τ : Measure (Z k (j + 1))) [IsFiniteMeasure ν] (hντ : ν ≤ τ)
    {φ : Z k (j + 1) → ℂ} (hφm : Measurable φ) (hφ1 : ∀ z, ‖φ z‖ ≤ 1)
    {T : Set (Z k (j + 1))} (hT : MeasurableSet T) (hφT : ∀ z, z ∉ T → φ z = 0) :
    ∫⁻ η : E j, ENNReal.ofReal (Real.exp (-c * r ^ 2 * ‖η‖ ^ 2) *
      ‖∫ z, φ z * Complex.exp (-((inner ℝ (PA A z) (rot Q⁻¹ (emb η)) : ℝ) : ℂ) * Complex.I)
        ∂ν‖ ^ 2) ≤
    ENNReal.ofReal ((Real.pi / c) ^ ((j : ℝ) / 2) * r ^ (-(j : ℝ))) *
      ∫⁻ z in T, ∫⁻ y', ENNReal.ofReal
        (Real.exp (-(1 / (4 * c)) * ‖tailE (rot Q (PA A z - y'))‖ ^ 2 / r ^ 2))
          ∂(τ.map (PA A)) ∂ν := by
  have hπm : Measurable fun z : Z k (j + 1) ↦ tailE (rot Q (PA A z)) :=
    (la_cont_tail (la_cont_rot continuous_const (continuous_PA' A))).measurable
  have hg := gaussian_fourier_sq (c := c * r ^ 2) (by positivity) ν φ hφm hφ1 _ hπm
  simp_rw [inner_rot_inv_emb]
  have e1 : ∀ η : E j, -c * r ^ 2 * ‖η‖ ^ 2 = -(c * r ^ 2) * ‖η‖ ^ 2 := fun η ↦ by ring
  simp_rw [e1]
  refine hg.trans ?_
  rw [gauss_coef hc hr]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_indicator hT]
  refine lintegral_mono fun z ↦ ?_
  by_cases hz : z ∈ T
  · rw [Set.indicator_of_mem hz]
    have hker : Measurable fun y' : E (j + 1) ↦ ENNReal.ofReal
        (Real.exp (-(1 / (4 * c)) * ‖tailE (rot Q (PA A z - y'))‖ ^ 2 / r ^ 2)) := by
      have h1 := (measurable_gKer (1 / (4 * c)) r).comp
        (measurable_prodMk_left (x := (Q, PA A z)))
      exact h1
    calc ∫⁻ z', ENNReal.ofReal (‖φ z‖ * ‖φ z'‖ *
          Real.exp (-‖tailE (rot Q (PA A z)) - tailE (rot Q (PA A z'))‖ ^ 2 /
            (4 * (c * r ^ 2)))) ∂ν
        ≤ ∫⁻ z', ENNReal.ofReal
            (Real.exp (-(1 / (4 * c)) * ‖tailE (rot Q (PA A z - PA A z'))‖ ^ 2 / r ^ 2)) ∂ν := by
          refine lintegral_mono fun z' ↦ ENNReal.ofReal_le_ofReal ?_
          have e2 : -‖tailE (rot Q (PA A z)) - tailE (rot Q (PA A z'))‖ ^ 2 /
              (4 * (c * r ^ 2)) =
              -(1 / (4 * c)) * ‖tailE (rot Q (PA A z - PA A z'))‖ ^ 2 / r ^ 2 := by
            rw [tailE_rot_sub]; field_simp
          rw [e2]
          have h12 : ‖φ z‖ * ‖φ z'‖ ≤ 1 := by
            simpa using mul_le_mul (hφ1 z) (hφ1 z') (norm_nonneg _) zero_le_one
          exact mul_le_of_le_one_left (Real.exp_pos _).le h12
      _ ≤ ∫⁻ z', ENNReal.ofReal
            (Real.exp (-(1 / (4 * c)) * ‖tailE (rot Q (PA A z - PA A z'))‖ ^ 2 / r ^ 2)) ∂τ :=
          lintegral_mono' hντ le_rfl
      _ = _ := (lintegral_map hker (continuous_PA' A).measurable).symm
  · rw [Set.indicator_of_notMem hz]
    simp [hφT z hz]

private lemma dense_avg {c r p : ℝ} {B : ℝ≥0∞} (κ : Measure (E (j + 1))) [IsFiniteMeasure κ]
    (hAng : ∀ (y : E (j + 1)) (S : Set (OO j)), MeasurableSet S →
      haarO (j + 1) S ≤ ENNReal.ofReal p →
        ∫⁻ Q in S, ∫⁻ y', ENNReal.ofReal
          (Real.exp (-c * ‖tailE (rot Q (y - y'))‖ ^ 2 / r ^ 2)) ∂κ ∂haarO (j + 1) ≤ B)
    (A : Mat k (j + 1)) (ν : Measure (Z k (j + 1))) [IsFiniteMeasure ν]
    {D : Set (OO j × Z k (j + 1))} (hD : MeasurableSet D)
    (hDp : ∀ z, haarO (j + 1) {Q | (Q, z) ∈ D} ≤ ENNReal.ofReal p) :
    ∫⁻ Q, ∫⁻ z in {z | (Q, z) ∈ D}, ∫⁻ y', ENNReal.ofReal
      (Real.exp (-c * ‖tailE (rot Q (PA A z - y'))‖ ^ 2 / r ^ 2)) ∂κ ∂ν ∂haarO (j + 1) ≤
        B * ν univ := by
  obtain ⟨Kf, hKf⟩ : ∃ Kf : OO j × Z k (j + 1) → ℝ≥0∞, Kf = fun q ↦ ∫⁻ y', ENNReal.ofReal
      (Real.exp (-c * ‖tailE (rot q.1 (PA A q.2 - y'))‖ ^ 2 / r ^ 2)) ∂κ := ⟨_, rfl⟩
  have hKm : Measurable Kf := by
    rw [hKf]
    have h1 : Measurable fun q : OO j × E (j + 1) ↦ ∫⁻ y', ENNReal.ofReal
        (Real.exp (-c * ‖tailE (rot q.1 (q.2 - y'))‖ ^ 2 / r ^ 2)) ∂κ :=
      (measurable_gKer c r).lintegral_prod_right'
    have h2 : Measurable fun q : OO j × Z k (j + 1) ↦ PA A q.2 :=
      (continuous_PA' A).measurable.comp measurable_snd
    have h3 : Measurable fun q : OO j × Z k (j + 1) ↦ (q.1, PA A q.2) := measurable_fst.prodMk h2
    have h4 := h1.comp h3
    exact h4
  have h1 : ∀ Q, ∫⁻ z in {z | (Q, z) ∈ D}, ∫⁻ y', ENNReal.ofReal
      (Real.exp (-c * ‖tailE (rot Q (PA A z - y'))‖ ^ 2 / r ^ 2)) ∂κ ∂ν =
        ∫⁻ z, D.indicator Kf (Q, z) ∂ν := by
    intro Q
    have hs : MeasurableSet {z | (Q, z) ∈ D} := measurable_prodMk_left hD
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : (Q, z) ∈ D
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ {z | (Q, z) ∈ D} from hz), hKf]
    · rw [Set.indicator_of_notMem hz,
        Set.indicator_of_notMem (show z ∉ {z | (Q, z) ∈ D} from hz)]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun Q z ↦ D.indicator Kf (Q, z))
    (hKm.indicator hD).aemeasurable, ← lintegral_const]
  refine lintegral_mono fun z ↦ ?_
  have hs : MeasurableSet {Q | (Q, z) ∈ D} := measurable_prodMk_right hD
  refine le_trans (le_of_eq ?_) (hAng (PA A z) {Q | (Q, z) ∈ D} hs (hDp z))
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun Q ↦ ?_
  by_cases hz : (Q, z) ∈ D
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show Q ∈ {Q | (Q, z) ∈ D} from hz), hKf]
  · rw [Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (show Q ∉ {Q | (Q, z) ∈ D} from hz)]

private lemma dense_source {C_pol : ℝ}
    (hpol : ∀ f : E (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (emb η)) ∂volume ∂haarO (j + 1) =
        ENNReal.ofReal C_pol * ∫⁻ ξ, f ξ)
    (M : ℕ) (r : ℝ) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] :
    ∫⁻ p : (Mat k (j + 1) × OO j) × E j,
        ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) *
          ‖charFun (ρ.map (PA p.1.1)) (rot p.1.2⁻¹ (emb p.2))‖ ^ 2)
        ∂(((volume.restrict (box k (j + 1) 1)).prod (haarO (j + 1))).prod volume) =
      ENNReal.ofReal C_pol * ∫⁻ A in box k (j + 1) 1, ∫⁻ ξ : E (j + 1),
        ENNReal.ofReal (‖charFun (ρ.map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|) := by
  have hw : Continuous fun p : (Mat k (j + 1) × OO j) × E j ↦ ‖p.2‖ * |gfull M r p.2| :=
    (continuous_norm.comp continuous_snd).mul
      (continuous_abs.comp ((la_cont_gfull M r).comp continuous_snd))
  have hrot : Continuous fun p : (Mat k (j + 1) × OO j) × E j ↦ rot p.1.2⁻¹ (emb p.2) :=
    la_cont_rot (continuous_inv.comp (continuous_snd.comp continuous_fst))
      (continuous_emb.comp continuous_snd)
  have hcf : Continuous fun p : (Mat k (j + 1) × OO j) × E j ↦
      charFun (ρ.map (PA p.1.1)) (rot p.1.2⁻¹ (emb p.2)) := by
    have h1 : Continuous fun p : (Mat k (j + 1) × OO j) × E j ↦ p.1.1 :=
      continuous_fst.comp continuous_fst
    have h2 := (continuous_charFun_PA ρ).comp (h1.prodMk hrot)
    exact h2
  have hm : Measurable fun p : (Mat k (j + 1) × OO j) × E j ↦
      ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) *
        ‖charFun (ρ.map (PA p.1.1)) (rot p.1.2⁻¹ (emb p.2))‖ ^ 2) := by
    have h1 := (hw.mul (hcf.norm.pow 2)).measurable
    have h2 := ENNReal.measurable_ofReal.comp h1
    exact h2
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun A ↦ ?_
  have hcA : Continuous fun ξ : E (j + 1) ↦ charFun (ρ.map (PA A)) ξ := by
    have h1 := (continuous_charFun_PA ρ).comp ((continuous_const (y := A)).prodMk continuous_id)
    exact h1
  have hcB := ((hcA.norm.pow 2).mul (continuous_abs.comp (la_cont_gfull M r))).measurable
  have hcC : Measurable fun ξ : E (j + 1) ↦
      ENNReal.ofReal (‖charFun (ρ.map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|) := by
    have h1 := ENNReal.measurable_ofReal.comp hcB
    exact h1
  have hcD := hpol (fun ξ ↦ ENNReal.ofReal (‖charFun (ρ.map (PA A)) ξ‖ ^ 2 * |gfull M r ξ|)) hcC
  refine Eq.trans ?_ hcD
  refine lintegral_congr fun Q ↦ lintegral_congr fun η ↦ ?_
  rw [gfull_rot_inv_emb, ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 1; ring

private lemma dense_test_one {M : ℕ} {a r del c C_eta K h C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hdel : 0 < del) (hc : 0 < c) (hCe : 0 ≤ C_eta) (hK : 0 ≤ K)
    (heta : ∀ η : E j, ‖η‖ * |gfull M r η| ≤ C_eta * r⁻¹ * Real.exp (-c * r ^ 2 * ‖η‖ ^ 2))
    (hAng : ∀ (ν : Measure (E (j + 1))) [IsFiniteMeasure ν],
      Frost ν h C → ν univ ≤ 1 →
      ∀ (y : E (j + 1)) (r p : ℝ), 0 < r → r ≤ 1 → 0 < p → p ≤ 1 →
      ∀ S : Set (OO j), MeasurableSet S → haarO (j + 1) S ≤ ENNReal.ofReal p →
        ∫⁻ Q in S, ∫⁻ y',
          ENNReal.ofReal (Real.exp (-(1 / (4 * c)) * ‖tailE (rot Q (y - y'))‖ ^ 2 / r ^ 2)) ∂ν
          ∂haarO (j + 1) ≤
          ENNReal.ofReal (K * r ^ h * p ^ (1 - h / j)))
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] (A : Mat k (j + 1)) (τ : Measure (Z k (j + 1)))
    (hτ : σ A ≤ τ) (hτ1 : τ univ ≤ 1) (hτF : Frost (τ.map (PA A)) h C) :
    ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ((‖η‖ * |gfull M r η|) *
        ‖psiD M a r del ρ σ A Q η‖ ^ 2) ∂volume ∂haarO (j + 1) ≤
      ENNReal.ofReal (C_eta * (Real.pi / c) ^ ((j : ℝ) / 2) * K *
        r ^ (h - ((j : ℝ) + 1) + del * (1 - h / j))) * σ A univ := by
  have hτfin : IsFiniteMeasure τ := ⟨hτ1.trans_lt ENNReal.one_lt_top⟩
  have hκ1 : (τ.map (PA A)) univ ≤ 1 := by
    rw [Measure.map_apply (continuous_PA' A).measurable MeasurableSet.univ]
    exact hτ1
  obtain ⟨D, hDdef⟩ : ∃ D : Set (OO j × Z k (j + 1)),
      D = {q | (A, q.2) ∉ manyD σ a r del ∧ q.1 ∈ denseQ σ a r (A, q.2)} := ⟨_, rfl⟩
  have hD : MeasurableSet D := by
    rw [hDdef]
    have h1 : Measurable fun q : OO j × Z k (j + 1) ↦ (A, q.2) :=
      measurable_const.prodMk measurable_snd
    have h2 : Measurable fun q : OO j × Z k (j + 1) ↦ (q.1, (A, q.2)) := measurable_fst.prodMk h1
    have h3 := h1 (la_meas_many σ a r del).compl
    have h4 := h2 (measurableSet_denseQ σ a r)
    exact h3.inter h4
  have hDp : ∀ z, haarO (j + 1) {Q | (Q, z) ∈ D} ≤ ENNReal.ofReal (r ^ del) := by
    intro z
    by_cases hz : (A, z) ∈ manyD σ a r del
    · have h0 : {Q : OO j | (Q, z) ∈ D} = ∅ := by
        ext Q
        simp [hDdef, hz]
      rw [h0]; simp
    · have h1 : {Q : OO j | (Q, z) ∈ D} ⊆ denseQ σ a r (A, z) := by
        intro Q hQ
        have hQ' : (Q, z) ∈ D := hQ
        rw [hDdef] at hQ'
        exact hQ'.2
      exact (measure_mono h1).trans (not_le.mp hz).le
  have hpair : ∀ Q, ∫⁻ η : E j, ENNReal.ofReal ((‖η‖ * |gfull M r η|) *
        ‖psiD M a r del ρ σ A Q η‖ ^ 2) ≤
      ENNReal.ofReal (C_eta * r⁻¹) *
        (ENNReal.ofReal ((Real.pi / c) ^ ((j : ℝ) / 2) * r ^ (-(j : ℝ))) *
          ∫⁻ z in {z | (Q, z) ∈ D}, ∫⁻ y', ENNReal.ofReal
            (Real.exp (-(1 / (4 * c)) * ‖tailE (rot Q (PA A z - y'))‖ ^ 2 / r ^ 2))
              ∂(τ.map (PA A)) ∂(σ A)) := by
    intro Q
    have hφ : Measurable fun z ↦ phiD M a r del ρ σ Q (A, z) := by
      have h2 : Measurable fun z : Z k (j + 1) ↦ (Q, (A, z)) :=
        measurable_prodMk_left.comp measurable_prodMk_left
      have h3 := (measurable_phiD M a del hr ρ σ).comp h2
      exact h3
    have h1 := dense_pair hc hr Q A (σ A) τ hτ
      (φ := fun z ↦ phiD M a r del ρ σ Q (A, z)) hφ
      (fun z ↦ norm_phiD_le_one M a r del ρ σ Q (A, z))
      (T := {z | (Q, z) ∈ D}) (measurable_prodMk_left hD) (by
        intro z hz
        have hz' : ¬ ((A, z) ∉ manyD σ a r del ∧ Q ∈ denseQ σ a r (A, z)) := by
          rw [hDdef] at hz; exact hz
        rw [phiD]
        split_ifs with h1
        · rw [phiFun]
          split_ifs with h2
          · exact absurd ⟨h2, h1⟩ hz'
          · rfl
        · rfl)
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun η ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (heta η) (by positivity)
  refine (lintegral_mono hpair).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 := dense_avg (τ.map (PA A))
    (fun y S hS hSp ↦ hAng (τ.map (PA A)) hτF hκ1 y r (r ^ del) hr hr1
      (Real.rpow_pos_of_pos hr del) (Real.rpow_le_one hr.le hr1 hdel.le) S hS hSp)
    A (σ A) hD hDp
  refine (mul_le_mul_right (mul_le_mul_right h2 _) _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← Real.rpow_mul hr.le]
  have hrp : r ^ (h - ((j : ℝ) + 1) + del * (1 - h / j)) =
      r⁻¹ * r ^ (-(j : ℝ)) * r ^ h * r ^ (del * (1 - h / j)) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1; ring
  rw [hrp]; ring

private lemma la_few_dense (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M)
    {d h D C R del : ℝ} (a : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ (j : ℝ) - 1 / 2) (hdel : 0 < del)
    (hC : 0 < C)
    {C_pol : ℝ} (hCpol : 0 < C_pol)
    (hpol : ∀ f : E (j + 1) → ℝ≥0∞, Measurable f →
      ∫⁻ Q, ∫⁻ η : E j, ENNReal.ofReal ‖η‖ * f (rot Q⁻¹ (emb η)) ∂volume ∂haarO (j + 1) =
        ENNReal.ofReal C_pol * ∫⁻ ξ, f ξ) :
    ∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ (W : ℝ), 1 ≤ W → ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))) (r : ℝ), 0 < r → r ≤ 1 →
      LAScale d h D W C R r ρ σ →
        ∑ i, ∫⁻ p : (Mat k (j + 1) × OO j) × E j,
            ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
              ‖charFun ((ρ i).map (PA p.1.1)) (rot p.1.2⁻¹ (emb p.2))‖ₑ *
              ‖psiD M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ₑ
            ∂(((volume.restrict (box k (j + 1) 1)).prod (haarO (j + 1))).prod volume) ≤
          ENNReal.ofReal (C_d * √W *
            r ^ ((d + h - 2 * ((j : ℝ) + 1) + del * (1 - h / j)) / 2)) := by
  obtain ⟨C_src, hCsrc0, hSrc⟩ :=
    la_source_bound (k := k) (j := j) hk hj hM (d := d) (D := D) (C := C)
      (b := 1) hC zero_lt_one
  obtain ⟨C_eta, c, hCeta0, hc, heta⟩ := norm_mul_abs_gfull_le (j := j) M
  obtain ⟨K, hK0, hAng⟩ := angular_gauss (j := j) hj (h := h) (C := C) h0 h1
    (c := 1 / (4 * c)) (by positivity)
  have hA_c : 0 ≤ C_pol * C_src := by positivity
  have hB_c : 0 ≤ C_eta * (Real.pi / c) ^ ((j : ℝ) / 2) * K * (2 : ℝ) ^ ((j + 1) * k) := by
    positivity
  refine ⟨√((C_pol * C_src) *
    (C_eta * (Real.pi / c) ^ ((j : ℝ) / 2) * K * (2 : ℝ) ^ ((j + 1) * k))),
    Real.sqrt_nonneg _, ?_⟩
  intro W hW N ρ σ r hr hr1 hS
  have hW0 : 0 ≤ W := by linarith
  have hfin : ∀ i, IsFiniteMeasure (ρ i) := hS.fin
  have hfk : ∀ i, ProbabilityTheory.IsFiniteKernel (σ i) := fun i ↦
    isFiniteKernel_of_le_one (σ i) fun A ↦
      (Finset.single_le_sum (fun l _ ↦ zero_le) (Finset.mem_univ i)).trans (hS.mass A)
  have hu : Continuous fun p : (Mat k (j + 1) × OO j) × E j ↦ ‖p.2‖ * |gfull M r p.2| :=
    (continuous_norm.comp continuous_snd).mul
      (continuous_abs.comp ((la_cont_gfull M r).comp continuous_snd))
  have hrot : Continuous fun p : (Mat k (j + 1) × OO j) × E j ↦ rot p.1.2⁻¹ (emb p.2) :=
    la_cont_rot (continuous_inv.comp (continuous_snd.comp continuous_fst))
      (continuous_emb.comp continuous_snd)
  -- the source factor
  have hSf : ∑ i, ∫⁻ p : (Mat k (j + 1) × OO j) × E j,
        ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) *
          ‖charFun ((ρ i).map (PA p.1.1)) (rot p.1.2⁻¹ (emb p.2))‖ ^ 2)
        ∂(((volume.restrict (box k (j + 1) 1)).prod (haarO (j + 1))).prod volume) ≤
      ENNReal.ofReal (C_pol * C_src * W * r ^ (d - ((j : ℝ) + 1))) := by
    have h2 := hSrc W hW0 N ρ r hr hfin hS.ball hS.total
    rw [Finset.sum_congr rfl fun i _ ↦ dense_source hpol M r (ρ i), ← Finset.mul_sum]
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hCpol.le]
    congr 1; ring
  -- the test factor
  have hTf : ∑ i, ∫⁻ p : (Mat k (j + 1) × OO j) × E j,
        ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) *
          ‖psiD M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ ^ 2)
        ∂(((volume.restrict (box k (j + 1) 1)).prod (haarO (j + 1))).prod volume) ≤
      ENNReal.ofReal (C_eta * (Real.pi / c) ^ ((j : ℝ) / 2) * K * (2 : ℝ) ^ ((j + 1) * k) *
        r ^ (h - ((j : ℝ) + 1) + del * (1 - h / j))) := by
    have h2 : ∀ i, ∫⁻ p : (Mat k (j + 1) × OO j) × E j,
        ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) *
          ‖psiD M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ ^ 2)
        ∂(((volume.restrict (box k (j + 1) 1)).prod (haarO (j + 1))).prod volume) ≤
        ENNReal.ofReal (C_eta * (Real.pi / c) ^ ((j : ℝ) / 2) * K *
          r ^ (h - ((j : ℝ) + 1) + del * (1 - h / j))) *
            ∫⁻ A in box k (j + 1) 1, σ i A univ := by
      intro i
      have hm : Measurable fun p : (Mat k (j + 1) × OO j) × E j ↦
          ENNReal.ofReal ((‖p.2‖ * |gfull M r p.2|) *
            ‖psiD M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp (hu.measurable.mul
          ((measurable_psiD M a r del hr (ρ i) (σ i)).norm.pow_const 2))
      rw [lintegral_prod _ hm.aemeasurable,
        lintegral_prod _ hm.lintegral_prod_right'.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun A ↦ ?_
      exact dense_test_one hr hr1 hdel hc hCeta0 hK0 (heta r hr) hAng (ρ i) (σ i) A
        (∑ l, σ l A) (la_le_sum (fun l ↦ σ l A) i)
        (by rw [Measure.finsetSum_apply]; exact hS.mass A) (hS.frost' A)
    refine (Finset.sum_le_sum fun i _ ↦ h2 i).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_right (mass_box_le hS.mass) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (weighted_cs hu.measurable (fun p ↦ by positivity)
    (fun i ↦ ((continuous_charFun_PA (ρ i)).comp
      ((continuous_fst.comp continuous_fst).prodMk hrot)).measurable)
    (fun i ↦ measurable_psiD M a r del hr (ρ i) (σ i))
    (by positivity) (by positivity) hSf hTf).trans (le_of_eq ?_)
  rw [sqrt_combine hA_c hB_c hW0 hr
    (z := (d + h - 2 * ((j : ℝ) + 1) + del * (1 - h / j)) / 2) (by ring)]

/-- (S4), pairs that are dense for few rotations, at one scale and for a source of mass `W`. -/
theorem la_few_scale (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M) {d h D C R del : ℝ}
    (a : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ (j : ℝ) - 1 / 2) (hdel : 0 < del) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (W : ℝ), 1 ≤ W → ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))) (r : ℝ), 0 < r → r ≤ 1 →
      LAScale d h D W C R r ρ σ →
        ∑ i, ∫⁻ p in (manyD (σ i) a r del)ᶜ,
          ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) ≤
            ENNReal.ofReal (C' * √W * r ^ ((d + a - 2 * ((j : ℝ) + 1)) / 2)) +
            ENNReal.ofReal (C' * √W * r ^ ((d + h - 2 * ((j : ℝ) + 1) + del * (1 - h / j)) / 2)) := by
  by_cases hC : C ≤ 0
  · refine ⟨0, le_rfl, ?_⟩
    intro W hW N ρ σ r hr hr1 hS
    have htot : (∑ i, ρ i) univ = 0 := by
      have h1 := hS.total
      have hCW : C * W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (by linarith)
      rw [ENNReal.ofReal_eq_zero.mpr hCW] at h1
      exact le_antisymm h1 zero_le
    have hρ0 : ∀ i, ρ i = 0 := by
      intro i
      rw [← Measure.measure_univ_eq_zero]
      have hle : ρ i univ ≤ (∑ l, ρ l) univ := by
        simpa using (la_le_sum ρ i) univ
      exact le_antisymm (hle.trans htot.le) zero_le
    have hzero : ∀ i, ∫⁻ p in (manyD (σ i) a r del)ᶜ,
        ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
        ∂(Measure.compProd volume (σ i)) = 0 := by
      intro i
      simp [hρ0 i, Fwt, charFun_apply]
    simp [hzero]
  · push Not at hC
    obtain ⟨C_pol, hCpol, hpol⟩ := hyperplane_polar hj
    obtain ⟨C_nd, hCnd0, hND⟩ :=
      la_few_not_dense (k := k) (j := j) hk hj hM (d := d) (h := h) (D := D) (C := C)
        (R := R) (del := del) a hC hCpol hpol
    obtain ⟨C_d, hCd0, hD⟩ :=
      la_few_dense (k := k) (j := j) hk hj hM (d := d) (h := h) (D := D) (C := C)
        (R := R) (del := del) a h0 h1 hdel hC hCpol hpol
    set C' : ℝ := C_pol⁻¹ * max C_nd C_d
    refine ⟨C', by positivity, ?_⟩
    intro W hW N ρ σ r hr hr1 hS
    have hfin : ∀ i, IsFiniteMeasure (ρ i) := hS.fin
    have hsplit : ∀ i : Fin N,
        ∫⁻ p in (manyD (σ i) a r del)ᶜ,
          ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) ≤
        ENNReal.ofReal C_pol⁻¹ *
          (∫⁻ p : (OO j × Mat k j) × E j,
              ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
                ‖charFunHyp (ρ i) p.1.1 p.1.2 p.2‖ₑ *
                ‖bigPhi M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ₑ
              ∂(((haarO (j + 1)).prod (volume.restrict (box k j (√((j : ℝ) + 1))))).prod volume) +
           ∫⁻ p : (Mat k (j + 1) × OO j) × E j,
              ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
                ‖charFun ((ρ i).map (PA p.1.1)) (rot p.1.2⁻¹ (emb p.2))‖ₑ *
                ‖psiD M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ₑ
              ∂(((volume.restrict (box k (j + 1) 1)).prod (haarO (j + 1))).prod volume)) := by
      intro i
      exact la_few_duality_split M a r del hr hCpol hpol (ρ i) (σ i)
        (fun A ↦ (Finset.single_le_sum (fun l _ ↦ zero_le)
          (Finset.mem_univ i)).trans (hS.mass A))
        (hS.inBox i)
    have hnd_bound := hND W hW N ρ σ r hr hr1 hS
    have hd_bound := hD W hW N ρ σ r hr hr1 hS
    calc ∑ i, ∫⁻ p in (manyD (σ i) a r del)ᶜ,
          ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i))
        ≤ ∑ i, ENNReal.ofReal C_pol⁻¹ *
            (∫⁻ p : (OO j × Mat k j) × E j,
                ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
                  ‖charFunHyp (ρ i) p.1.1 p.1.2 p.2‖ₑ *
                  ‖bigPhi M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ₑ
                ∂(((haarO (j + 1)).prod (volume.restrict (box k j (√((j : ℝ) + 1))))).prod volume) +
             ∫⁻ p : (Mat k (j + 1) × OO j) × E j,
                ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
                  ‖charFun ((ρ i).map (PA p.1.1)) (rot p.1.2⁻¹ (emb p.2))‖ₑ *
                  ‖psiD M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ₑ
                ∂(((volume.restrict (box k (j + 1) 1)).prod (haarO (j + 1))).prod volume)) :=
          Finset.sum_le_sum fun i _ ↦ hsplit i
      _ = ENNReal.ofReal C_pol⁻¹ *
            (∑ i, ∫⁻ p : (OO j × Mat k j) × E j,
                ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
                  ‖charFunHyp (ρ i) p.1.1 p.1.2 p.2‖ₑ *
                  ‖bigPhi M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ₑ
                ∂(((haarO (j + 1)).prod (volume.restrict (box k j (√((j : ℝ) + 1))))).prod volume) +
             ∑ i, ∫⁻ p : (Mat k (j + 1) × OO j) × E j,
                ENNReal.ofReal (‖p.2‖ * |gfull M r p.2|) *
                  ‖charFun ((ρ i).map (PA p.1.1)) (rot p.1.2⁻¹ (emb p.2))‖ₑ *
                  ‖psiD M a r del (ρ i) (σ i) p.1.1 p.1.2 p.2‖ₑ
                ∂(((volume.restrict (box k (j + 1) 1)).prod (haarO (j + 1))).prod volume)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ENNReal.ofReal C_pol⁻¹ *
            (ENNReal.ofReal (C_nd * √W * r ^ ((d + a - 2 * ((j : ℝ) + 1)) / 2)) +
             ENNReal.ofReal (C_d * √W *
               r ^ ((d + h - 2 * ((j : ℝ) + 1) + del * (1 - h / j)) / 2))) := by
          gcongr
      _ = ENNReal.ofReal (C_pol⁻¹ * C_nd * √W * r ^ ((d + a - 2 * ((j : ℝ) + 1)) / 2)) +
            ENNReal.ofReal (C_pol⁻¹ * C_d * √W *
              r ^ ((d + h - 2 * ((j : ℝ) + 1) + del * (1 - h / j)) / 2)) := by
          rw [mul_add, ← ENNReal.ofReal_mul (inv_pos.mpr hCpol).le,
            ← ENNReal.ofReal_mul (inv_pos.mpr hCpol).le]
          congr 2 <;> ring
      _ ≤ ENNReal.ofReal (C' * √W * r ^ ((d + a - 2 * ((j : ℝ) + 1)) / 2)) +
            ENNReal.ofReal (C' * √W *
              r ^ ((d + h - 2 * ((j : ℝ) + 1) + del * (1 - h / j)) / 2)) := by
          have h1 : C_pol⁻¹ * C_nd ≤ C' :=
            mul_le_mul_of_nonneg_left (le_max_left C_nd C_d) (inv_pos.mpr hCpol).le
          have h2 : C_pol⁻¹ * C_d ≤ C' :=
            mul_le_mul_of_nonneg_left (le_max_right C_nd C_d) (inv_pos.mpr hCpol).le
          have hw : 0 ≤ √W := Real.sqrt_nonneg W
          have hr1p : 0 ≤ r ^ ((d + a - 2 * ((j : ℝ) + 1)) / 2) := Real.rpow_nonneg hr.le _
          have hr2p : 0 ≤ r ^ ((d + h - 2 * ((j : ℝ) + 1) + del * (1 - h / j)) / 2) :=
            Real.rpow_nonneg hr.le _
          gcongr

end KPlane
