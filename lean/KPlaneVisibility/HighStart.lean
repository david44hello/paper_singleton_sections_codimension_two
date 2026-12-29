-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs
public import KPlaneVisibility.Tests

/-!
# Cubes of the conditional averages

The determinant argument with `l + 1` independent directions, at almost every line.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-! ### A slab lemma -/

/-- A set that meets each line in direction `e` in a piece of length at most `h` is small. -/
private theorem hs_slab {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [SecondCountableTopology Ω] (μ : Measure Ω) [SFinite μ]
    [μ.IsAddLeftInvariant] {S B : Set Ω} (hS : MeasurableSet S) (hB : MeasurableSet B) (e : Ω)
    {h : ℝ} (hSB : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • e ∈ B)
    (hd : ∀ x ∈ S, ∀ t : ℝ, x + t • e ∈ S → |t| ≤ h) :
    μ S ≤ ENNReal.ofReal (2 * h) * μ B := by
  have hc : Continuous fun p : ℝ × Ω ↦ (-p.1) • e + p.2 := by fun_prop
  have hi : Measurable (S.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hS
  have hm : Measurable (Function.uncurry fun (t : ℝ) (y : Ω) ↦
      S.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ((-t) • e + y)) := hi.comp hc.measurable
  have h1 : ∀ t : ℝ, ∫⁻ y, S.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ((-t) • e + y) ∂μ = μ S := by
    intro t
    rw [lintegral_add_left_eq_self (μ := μ) (S.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞))) ((-t) • e),
      lintegral_indicator_const hS, one_mul]
  have h2 : ∀ y : Ω, ∫⁻ t in Icc (0 : ℝ) 1,
      S.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ((-t) • e + y) ≤
        B.indicator (fun _ : Ω ↦ ENNReal.ofReal (2 * h)) y := by
    intro y
    by_cases hy : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ ≤ 1 ∧ (-t₀) • e + y ∈ S
    · obtain ⟨t₀, h0, h1', hx⟩ := hy
      have hyB : y ∈ B := by
        have h3 := hSB _ hx t₀ h0 h1'
        have h4 : (-t₀) • e + y + t₀ • e = y := by
          rw [neg_smul]; abel
        rwa [h4] at h3
      rw [indicator_of_mem hyB]
      calc ∫⁻ t in Icc (0 : ℝ) 1, S.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ((-t) • e + y)
          ≤ ∫⁻ t : ℝ, S.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ((-t) • e + y) :=
            setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ t : ℝ, (Metric.closedBall t₀ h).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
            refine lintegral_mono fun t ↦ ?_
            by_cases ht : (-t) • e + y ∈ S
            · have h3 : (-t₀) • e + y + (t₀ - t) • e ∈ S := by
                have h4 : (-t₀) • e + y + (t₀ - t) • e = (-t) • e + y := by
                  rw [neg_smul, neg_smul, sub_smul]; abel
                rwa [h4]
              have h5 := hd _ hx (t₀ - t) h3
              have h6 : t ∈ Metric.closedBall t₀ h := by
                rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
                exact h5
              simp only [indicator_of_mem ht, indicator_of_mem h6, le_refl]
            · simp only [indicator_of_notMem ht]
              simp
        _ = ENNReal.ofReal (2 * h) := by
            rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, one_mul,
              Real.volume_closedBall]
    · have h3 : ∫⁻ t in Icc (0 : ℝ) 1, S.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ((-t) • e + y) ≤
          ∫⁻ _t in Icc (0 : ℝ) 1, (0 : ℝ≥0∞) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
        have ht' : (-t) • e + y ∉ S := fun hS' ↦ hy ⟨t, ht.1, ht.2, hS'⟩
        exact (indicator_of_notMem ht' _).le
      refine h3.trans ?_
      rw [lintegral_zero]
      simp
  calc μ S = ∫⁻ _t in Icc (0 : ℝ) 1, μ S := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    _ = ∫⁻ t in Icc (0 : ℝ) 1,
          ∫⁻ y, S.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ((-t) • e + y) ∂μ :=
        lintegral_congr fun t ↦ (h1 t).symm
    _ = ∫⁻ y, (∫⁻ t in Icc (0 : ℝ) 1,
          S.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ((-t) • e + y)) ∂μ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ y, B.indicator (fun _ : Ω ↦ ENNReal.ofReal (2 * h)) y ∂μ := lintegral_mono h2
    _ = ENNReal.ofReal (2 * h) * μ B := lintegral_indicator_const hB _

/-! ### Boxes of directions -/

private def hsw (l : ℕ) (r : ℝ) : Set (E l) := {w | ∀ i, |w i| ≤ r}

private theorem hs_mem_w {r : ℝ} {w : E l} : w ∈ hsw l r ↔ ∀ i, |w i| ≤ r := Iff.rfl

private theorem hs_coord_cont (i : Fin l) : Continuous fun w : E l ↦ w i := by fun_prop

private theorem hs_w_meas (r : ℝ) : MeasurableSet (hsw l r) := by
  have h : hsw l r = ⋂ i : Fin l, {w : E l | |w i| ≤ r} := by
    ext w
    rw [mem_iInter]
    exact Iff.rfl
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (hs_coord_cont i).abs.measurable measurable_const

private theorem hs_w_fin (r : ℝ) : (volume : Measure (E l)) (hsw l r) ≠ ∞ := by
  have h : hsw l r = (WithLp.ofLp : E l → Fin l → ℝ) ⁻¹' (univ.pi fun _ ↦ Icc (-r) r) := by
    ext w
    rw [hs_mem_w, mem_preimage, mem_univ_pi]
    exact forall_congr' fun i ↦ by rw [mem_Icc, abs_le]
  rw [h, (PiLp.volume_preserving_ofLp (Fin l)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  refine ENNReal.prod_ne_top fun i _ ↦ ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private def hsB (l : ℕ) (r : ℝ) : Set (Fin (l + 1) → E l) := univ.pi fun _ ↦ hsw l r

private theorem hs_mem_B' {r : ℝ} {x : Fin (l + 1) → E l} :
    x ∈ hsB l r ↔ ∀ a, x a ∈ hsw l r := by
  unfold hsB
  exact mem_univ_pi

private theorem hs_mem_B {r : ℝ} {x : Fin (l + 1) → E l} :
    x ∈ hsB l r ↔ ∀ a j, |x a j| ≤ r :=
  hs_mem_B'.trans (forall_congr' fun _ ↦ hs_mem_w)

private theorem hs_B_meas (r : ℝ) : MeasurableSet (hsB l r) :=
  MeasurableSet.univ_pi fun _ ↦ hs_w_meas r

private theorem hs_B_fin (r : ℝ) : (volume : Measure (Fin (l + 1) → E l)) (hsB l r) ≠ ∞ := by
  unfold hsB
  rw [volume_pi_pi]
  exact ENNReal.prod_ne_top fun _ _ ↦ hs_w_fin r

/-! ### Determinants of the leading blocks -/

private noncomputable def hsW (x : Fin (l + 1) → E l) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun a ↦ (Fin.cons (1 : ℝ) (fun j ↦ x a j) : Fin (l + 1) → ℝ)

private theorem hsW_zero (x : Fin (l + 1) → E l) (a : Fin (l + 1)) : hsW x a 0 = 1 := rfl

private theorem hsW_succ (x : Fin (l + 1) → E l) (a : Fin (l + 1)) (j : Fin l) :
    hsW x a j.succ = x a j := rfl

private noncomputable def hsF (n : ℕ) (h : n + 1 ≤ l + 1) (x : Fin (l + 1) → E l) : ℝ :=
  ((hsW x).submatrix (Fin.castLE h) (Fin.castLE h)).det

private noncomputable def hsV (l n : ℕ) : Fin (l + 1) → E l :=
  fun a ↦ WithLp.toLp 2 fun j ↦ if (a : ℕ) = n + 1 ∧ (j : ℕ) = n then 1 else 0

private theorem hs_V_apply (n : ℕ) (x : Fin (l + 1) → E l) (t : ℝ) (a : Fin (l + 1))
    (j : Fin l) : (x + t • hsV l n) a j =
      x a j + t * (if (a : ℕ) = n + 1 ∧ (j : ℕ) = n then 1 else 0) := rfl

private theorem hs_entry (n : ℕ) (x : Fin (l + 1) → E l) (t : ℝ) (a b : Fin (l + 1)) :
    hsW (x + t • hsV l n) a b =
      hsW x a b + t * (if (a : ℕ) = n + 1 ∧ (b : ℕ) = n + 1 then 1 else 0) := by
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · rw [hsW_zero, hsW_zero]
    simp
  · rw [hsW_succ, hsW_succ, hs_V_apply]
    by_cases h1 : (a : ℕ) = n + 1 <;> by_cases h2 : (j : ℕ) = n <;> simp [h1, h2]

private theorem hs_det (n : ℕ) (M N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (t : ℝ)
    (h : ∀ a b, N a b =
      M a b + t * (if a = Fin.last (n + 1) ∧ b = Fin.last (n + 1) then 1 else 0)) :
    N.det = M.det + t * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  have hN : ∀ c : Fin (n + 2),
      N.submatrix (Fin.last (n + 1)).succAbove c.succAbove =
        M.submatrix (Fin.last (n + 1)).succAbove c.succAbove := by
    intro c
    ext a b
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, h, if_neg, mul_zero, add_zero]
    rintro ⟨h1, -⟩
    exact Fin.succAbove_ne _ _ h1
  have e : ∀ j : Fin (n + 2),
      (-1 : ℝ) ^ (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + (j : ℕ)) * N (Fin.last (n + 1)) j *
        (N.submatrix (Fin.last (n + 1)).succAbove j.succAbove).det =
      (-1 : ℝ) ^ (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + (j : ℕ)) * M (Fin.last (n + 1)) j *
        (M.submatrix (Fin.last (n + 1)).succAbove j.succAbove).det +
      (if j = Fin.last (n + 1) then t * (M.submatrix Fin.castSucc Fin.castSucc).det else 0) := by
    intro j
    rw [hN j, h]
    by_cases hj : j = Fin.last (n + 1)
    · rw [hj]
      have hp : (-1 : ℝ) ^ (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) +
          ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) = 1 := Even.neg_one_pow ⟨_, rfl⟩
      rw [hp, if_pos ⟨rfl, rfl⟩, if_pos rfl, Fin.succAbove_last]
      ring
    · rw [if_neg (fun h' ↦ hj h'.2), if_neg hj]
      ring
  refine (Matrix.det_succ_row N (Fin.last (n + 1))).trans ?_
  refine (Finset.sum_congr rfl fun j _ ↦ e j).trans ?_
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Matrix.det_succ_row M (Fin.last (n + 1))).symm ?_
  exact (Finset.sum_ite_eq' Finset.univ (Fin.last (n + 1))
    fun _ ↦ t * (M.submatrix Fin.castSucc Fin.castSucc).det).trans (if_pos (Finset.mem_univ _))

private theorem hs_F_succ (n : ℕ) (h : n + 1 + 1 ≤ l + 1) (h' : n + 1 ≤ l + 1)
    (x : Fin (l + 1) → E l) (t : ℝ) :
    hsF (n + 1) h (x + t • hsV l n) = hsF (n + 1) h x + t * hsF n h' x := by
  have key := hs_det n ((hsW x).submatrix (Fin.castLE h) (Fin.castLE h))
    ((hsW (x + t • hsV l n)).submatrix (Fin.castLE h) (Fin.castLE h)) t (fun a b ↦ by
      have hiff : ((Fin.castLE h a : Fin (l + 1)) : ℕ) = n + 1 ∧
          ((Fin.castLE h b : Fin (l + 1)) : ℕ) = n + 1 ↔
            a = Fin.last (n + 1) ∧ b = Fin.last (n + 1) :=
        ⟨fun h1 ↦ ⟨Fin.ext h1.1, Fin.ext h1.2⟩,
          fun h1 ↦ ⟨congrArg Fin.val h1.1, congrArg Fin.val h1.2⟩⟩
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hs_entry]
      by_cases hq : a = Fin.last (n + 1) ∧ b = Fin.last (n + 1)
      · rw [if_pos (hiff.2 hq), if_pos hq]
      · rw [if_neg (mt hiff.1 hq), if_neg hq])
  exact key

private theorem hs_F_zero (h : 0 + 1 ≤ l + 1) (x : Fin (l + 1) → E l) : hsF 0 h x = 1 :=
  (Matrix.det_fin_one _).trans rfl

private theorem hs_W_cont (a b : Fin (l + 1)) :
    Continuous fun x : Fin (l + 1) → E l ↦ hsW x a b := by
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · exact (continuous_const : Continuous fun _ : Fin (l + 1) → E l ↦ (1 : ℝ))
  · exact (hs_coord_cont j).comp (continuous_apply a)

private theorem hs_F_cont (n : ℕ) (h : n + 1 ≤ l + 1) :
    Continuous fun x : Fin (l + 1) → E l ↦ hsF n h x := by
  change Continuous fun x : Fin (l + 1) → E l ↦
    ((hsW x).submatrix (Fin.castLE h) (Fin.castLE h)).det
  refine Continuous.matrix_det ?_
  exact continuous_matrix fun a b ↦ hs_W_cont (Fin.castLE h a) (Fin.castLE h b)

/-- The tuples with a small determinant have small measure. -/
private theorem hs_sub {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∀ (n : ℕ) (h : n + 1 ≤ l + 1),
    (volume : Measure (Fin (l + 1) → E l)) {x | x ∈ hsB l 1 ∧ |hsF n h x| < δ ^ (2 ^ n)} ≤
      (n : ℝ≥0∞) * (ENNReal.ofReal (4 * δ) * volume (hsB l 2)) := by
  intro n
  induction n with
  | zero =>
    intro h
    have he : {x : Fin (l + 1) → E l | x ∈ hsB l 1 ∧ |hsF 0 h x| < δ ^ (2 ^ 0)} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      have h1 : |hsF 0 h x| < δ ^ (2 ^ 0) := hx.2
      rw [hs_F_zero, abs_one, pow_zero, pow_one] at h1
      linarith
    rw [he, measure_empty]
    simp
  | succ n ih =>
    intro h
    have h' : n + 1 ≤ l + 1 := by omega
    have hρ : 0 < δ ^ (2 ^ n) := pow_pos hδ _
    have hρδ : δ ^ (2 ^ n) ≤ δ := pow_le_of_le_one hδ.le hδ1 (pow_ne_zero _ two_ne_zero)
    have hsq : δ ^ (2 ^ (n + 1)) = δ ^ (2 ^ n) * δ ^ (2 ^ n) := by
      rw [← pow_add]
      congr 1
      ring
    rw [hsq]
    have ih' := ih h'
    generalize δ ^ (2 ^ n) = ρ at hρ hρδ ih' ⊢
    let S : Set (Fin (l + 1) → E l) :=
      hsB l 1 ∩ ({x | ρ ≤ |hsF n h' x|} ∩ {x | |hsF (n + 1) h x| < ρ * ρ})
    have hS : MeasurableSet S := (hs_B_meas 1).inter
      ((measurableSet_le measurable_const (hs_F_cont n h').abs.measurable).inter
        (measurableSet_lt (hs_F_cont (n + 1) h).abs.measurable measurable_const))
    have hslab : (volume : Measure (Fin (l + 1) → E l)) S ≤
        ENNReal.ofReal (2 * (2 * ρ)) * volume (hsB l 2) := by
      refine hs_slab volume hS (hs_B_meas 2) (hsV l n) ?_ ?_
      · intro x hx t h0 h1
        refine hs_mem_B.2 fun a j ↦ ?_
        have hxa : |x a j| ≤ 1 := hs_mem_B.1 hx.1 a j
        rw [hs_V_apply]
        have h2 := abs_le.1 hxa
        by_cases hq : (a : ℕ) = n + 1 ∧ (j : ℕ) = n
        · rw [if_pos hq, abs_le]
          constructor <;> linarith [h2.1, h2.2]
        · rw [if_neg hq, abs_le]
          constructor <;> linarith [h2.1, h2.2]
      · intro x hx t hy
        have h1 : ρ ≤ |hsF n h' x| := hx.2.1
        have h2 : |hsF (n + 1) h x| < ρ * ρ := hx.2.2
        have h3 : |hsF (n + 1) h (x + t • hsV l n)| < ρ * ρ := hy.2.2
        rw [hs_F_succ n h h' x t] at h3
        have h4 := abs_lt.1 h2
        have h5 := abs_lt.1 h3
        have h6 : |t * hsF n h' x| ≤ 2 * ρ * ρ := by
          rw [abs_le]
          constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
        rw [abs_mul] at h6
        have h7 : |t| * ρ ≤ 2 * ρ * ρ :=
          (mul_le_mul_of_nonneg_left h1 (abs_nonneg t)).trans h6
        exact le_of_mul_le_mul_right h7 hρ
    have hsubset : {x : Fin (l + 1) → E l | x ∈ hsB l 1 ∧ |hsF (n + 1) h x| < ρ * ρ} ⊆
        {x | x ∈ hsB l 1 ∧ |hsF n h' x| < ρ} ∪ S := by
      intro x hx
      rcases lt_or_ge |hsF n h' x| ρ with h1 | h1
      · exact Or.inl ⟨hx.1, h1⟩
      · exact Or.inr ⟨hx.1, h1, hx.2⟩
    have hle : ENNReal.ofReal (2 * (2 * ρ)) ≤ ENNReal.ofReal (4 * δ) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    calc (volume : Measure (Fin (l + 1) → E l))
          {x | x ∈ hsB l 1 ∧ |hsF (n + 1) h x| < ρ * ρ}
        ≤ volume {x : Fin (l + 1) → E l | x ∈ hsB l 1 ∧ |hsF n h' x| < ρ} + volume S :=
          (measure_mono hsubset).trans (measure_union_le _ _)
      _ ≤ (n : ℝ≥0∞) * (ENNReal.ofReal (4 * δ) * volume (hsB l 2)) +
            ENNReal.ofReal (4 * δ) * volume (hsB l 2) :=
          add_le_add ih' (hslab.trans (mul_le_mul' hle le_rfl))
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * δ) * volume (hsB l 2)) := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-! ### Slopes at `l + 1` directions -/

private noncomputable def hsSwap (k n : ℕ) : (Fin k → Fin n → ℝ) ≃L[ℝ] (Fin n → Fin k → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun B i j ↦ B j i
      invFun := fun B j i ↦ B i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem hs_swap_apply (k n : ℕ) (B : Fin k → Fin n → ℝ) (i : Fin n) (j : Fin k) :
    hsSwap k n B i j = B j i := rfl

private theorem hs_haar (k n : ℕ) :
    (volume : Measure (Fin k → Fin n → ℝ)).IsAddHaarMeasure := by
  first
    | infer_instance
    | exact Measure.pi.isAddHaarMeasure (fun _ : Fin k ↦ (volume : Measure (Fin n → ℝ)))

private theorem hs_swap_mp (k n : ℕ) :
    (volume : Measure (Fin k → Fin n → ℝ)).map (hsSwap k n) = volume := by
  haveI := hs_haar k n
  haveI := hs_haar n k
  haveI : ((volume : Measure (Fin k → Fin n → ℝ)).map (hsSwap k n)).IsAddHaarMeasure :=
    (hsSwap k n).isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul
    ((volume : Measure (Fin k → Fin n → ℝ)).map (hsSwap k n)) volume
  have hu : ∀ a b : ℕ, (volume : Measure (Fin a → Fin b → ℝ))
      (univ.pi fun _ ↦ univ.pi fun _ ↦ Icc (0 : ℝ) 1) = 1 := by
    intro a b
    rw [volume_pi_pi]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [volume_pi_pi]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hms : MeasurableSet
      (univ.pi fun _ : Fin n ↦ univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpre : hsSwap k n ⁻¹' (univ.pi fun _ : Fin n ↦ univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 1) =
      univ.pi fun _ : Fin k ↦ univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1 := by
    ext B
    simp only [mem_preimage, mem_univ_pi, hs_swap_apply]
    exact forall_comm
  have h1 : (volume : Measure (Fin k → Fin n → ℝ)).map (hsSwap k n)
      (univ.pi fun _ : Fin n ↦ univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.map_apply (hsSwap k n).continuous.measurable hms, hpre, hu k n]
  generalize Measure.addHaarScalarFactor
    ((volume : Measure (Fin k → Fin n → ℝ)).map (hsSwap k n)) volume = a at h
  rw [h, Measure.smul_apply, hu n k] at h1
  have h2 : a = 1 := by
    have h3 : (a : ℝ≥0∞) = 1 := by
      simpa [ENNReal.smul_def] using h1
    exact_mod_cast h3
  rw [h, h2, one_smul]

private theorem hs_swap_vol (k n : ℕ) (V : Fin k → Set (Fin n → ℝ))
    (hV : ∀ j, MeasurableSet (V j)) :
    (volume : Measure (Fin n → Fin k → ℝ)) {B | ∀ j, (fun i ↦ B i j) ∈ V j} =
      ∏ j, volume (V j) := by
  have hS : MeasurableSet {B : Fin n → Fin k → ℝ | ∀ j, (fun i ↦ B i j) ∈ V j} := by
    have h : {B : Fin n → Fin k → ℝ | ∀ j, (fun i ↦ B i j) ∈ V j} =
        ⋂ j, (fun B : Fin n → Fin k → ℝ ↦ fun i ↦ B i j) ⁻¹' V j := by
      ext B
      rw [mem_iInter]
      exact Iff.rfl
    rw [h]
    refine MeasurableSet.iInter fun j ↦ ?_
    have hc : Continuous fun B : Fin n → Fin k → ℝ ↦ fun i ↦ B i j := by fun_prop
    exact hc.measurable (hV j)
  have hpre : hsSwap k n ⁻¹' {B : Fin n → Fin k → ℝ | ∀ j, (fun i ↦ B i j) ∈ V j} =
      univ.pi V := by
    ext B
    rw [mem_univ_pi]
    exact Iff.rfl
  rw [← hs_swap_mp k n, Measure.map_apply (hsSwap k n).continuous.measurable hS, hpre,
    volume_pi_pi]

private noncomputable def hsT (m : ℕ) (x : Fin (l + 1) → E l) :
    (Fin m → Fin (l + 1) → ℝ) →ₗ[ℝ] (Fin m → Fin (l + 1) → ℝ) :=
  LinearMap.pi fun i ↦ (Matrix.toLin' (hsW x)).comp (LinearMap.proj i)

private theorem hs_T_det (x : Fin (l + 1) → E l) :
    LinearMap.det (hsT m x) = (hsW x).det ^ m := by
  unfold hsT
  refine (LinearMap.det_pi fun _ : Fin m ↦ Matrix.toLin' (hsW x)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, LinearMap.det_toLin']

private theorem hs_T_slope (x : Fin (l + 1) → E l) (A : Fin m → Fin (l + 1) → ℝ)
    (j : Fin (l + 1)) :
    slope (l := l) (m := m) A (x j) = WithLp.toLp 2 fun i ↦ hsT m x A i j := by
  unfold slope
  refine congrArg (WithLp.toLp 2) (funext fun i ↦ ?_)
  have h : hsT m x A i j = ∑ c, hsW x j c * A i c := rfl
  rw [h, Fin.sum_univ_succ, hsW_zero, one_mul]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [hsW_succ]
  exact mul_comm _ _

/-- The slopes at independent directions are independent coordinates. -/
private theorem hs_cov (x : Fin (l + 1) → E l) (hx : (hsW x).det ≠ 0)
    (V : Fin (l + 1) → Set (E m)) (hV : ∀ j, MeasurableSet (V j)) :
    (volume : Measure (Mat (l + 1) m)) {A | ∀ j, slope A (x j) ∈ V j} =
      ENNReal.ofReal |((hsW x).det ^ m)⁻¹| * ∏ j, volume (V j) := by
  change (volume : Measure (Fin m → Fin (l + 1) → ℝ))
    {A | ∀ j, slope (l := l) (m := m) A (x j) ∈ V j} = _
  have hset : {A : Fin m → Fin (l + 1) → ℝ | ∀ j, slope (l := l) (m := m) A (x j) ∈ V j} =
      hsT m x ⁻¹' {B | ∀ j, (fun i ↦ B i j) ∈
        (WithLp.toLp 2 : (Fin m → ℝ) → E m) ⁻¹' V j} := by
    ext A
    change (∀ j, slope (l := l) (m := m) A (x j) ∈ V j) ↔
      ∀ j, (WithLp.toLp 2 fun i ↦ hsT m x A i j : E m) ∈ V j
    exact forall_congr' fun j ↦ by rw [hs_T_slope]
  haveI := hs_haar m (l + 1)
  have hdet : LinearMap.det (hsT m x) ≠ 0 := by
    rw [hs_T_det]
    exact pow_ne_zero _ hx
  rw [hset, Measure.addHaar_preimage_linearMap volume hdet, hs_T_det,
    hs_swap_vol (l + 1) m _ fun j ↦ (PiLp.volume_preserving_toLp (Fin m)).measurable (hV j)]
  refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
  exact (PiLp.volume_preserving_toLp (Fin m)).measure_preimage (hV j).nullMeasurableSet

private theorem hs_slope_meas :
    Measurable fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2 := by
  refine (PiLp.volume_preserving_toLp (Fin m)).measurable.comp (measurable_pi_iff.2 fun i ↦ ?_)
  refine Measurable.add ?_ (Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ?_)
  · exact (Measurable.eval_matrix (i := i) (j := 0)
      (measurable_id : Measurable fun A : Mat (l + 1) m ↦ A)).comp measurable_fst
  · exact (Measurable.eval_matrix (i := i) (j := j.succ)
      (measurable_id : Measurable fun A : Mat (l + 1) m ↦ A)).comp measurable_fst
  · exact (hs_coord_cont j).measurable.comp measurable_snd

/-! ### The moment of order `l + 1` -/

private theorem hs_key {f : Mat (l + 1) m → ℝ≥0∞} (hf : Measurable f) {G : Set (E l × E m)}
    (hG : MeasurableSet G) {R q Ex : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ) (hR : ∀ A, f A ≤ R)
    (hq : ∀ w, volume {v | (w, v) ∈ G} ≤ q)
    (hEx : (volume : Measure (Fin (l + 1) → E l))
      {x | x ∈ hsB l 1 ∧ |hsF l le_rfl x| < δ} ≤ Ex) :
    ∫⁻ A, f A * volume {w | w ∈ hsw l 1 ∧ (w, slope A w) ∈ G} ^ (l + 1) ≤
      Ex * (∫⁻ A, f A) +
        R * (ENNReal.ofReal ((δ ^ m)⁻¹) * q ^ (l + 1) * volume (hsB l 1)) := by
  let P : Set (Fin (l + 1) → E l) := hsB l 1 ∩ {x | δ ≤ |hsF l le_rfl x|}
  have hP : MeasurableSet P := (hs_B_meas 1).inter
    (measurableSet_le measurable_const (hs_F_cont l le_rfl).abs.measurable)
  let H : Set (Mat (l + 1) m × (Fin (l + 1) → E l)) :=
    (Prod.snd ⁻¹' P) ∩ ⋂ a : Fin (l + 1),
      (fun p : Mat (l + 1) m × (Fin (l + 1) → E l) ↦ (p.2 a, slope p.1 (p.2 a))) ⁻¹' G
  have hH : MeasurableSet H := by
    refine (measurable_snd hP).inter (MeasurableSet.iInter fun a ↦ ?_)
    have h1 : Measurable fun p : Mat (l + 1) m × (Fin (l + 1) → E l) ↦ p.2 a :=
      (measurable_pi_apply a).comp measurable_snd
    exact (h1.prodMk (hs_slope_meas.comp (measurable_fst.prodMk h1))) hG
  have hmem : ∀ A x, (A, x) ∈ H ↔ x ∈ P ∧ ∀ a, (x a, slope A (x a)) ∈ G := by
    intro A x
    refine and_congr Iff.rfl ?_
    rw [mem_iInter]
    exact Iff.rfl
  have h1 : ∀ A : Mat (l + 1) m,
      volume {w | w ∈ hsw l 1 ∧ (w, slope A w) ∈ G} ^ (l + 1) ≤
        Ex + volume (Prod.mk A ⁻¹' H) := by
    intro A
    have e : volume {w : E l | w ∈ hsw l 1 ∧ (w, slope A w) ∈ G} ^ (l + 1) =
        (volume : Measure (Fin (l + 1) → E l))
          (univ.pi fun _ ↦ {w : E l | w ∈ hsw l 1 ∧ (w, slope A w) ∈ G}) := by
      rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [e]
    refine (measure_mono (t := {x | x ∈ hsB l 1 ∧ |hsF l le_rfl x| < δ} ∪ Prod.mk A ⁻¹' H)
      ?_).trans ((measure_union_le _ _).trans (add_le_add hEx le_rfl))
    intro x hx
    have hx' : ∀ a, x a ∈ {w : E l | w ∈ hsw l 1 ∧ (w, slope A w) ∈ G} := mem_univ_pi.1 hx
    have hx1 : x ∈ hsB l 1 := hs_mem_B'.2 fun a ↦ (hx' a).1
    rcases lt_or_ge |hsF l le_rfl x| δ with h2 | h2
    · exact Or.inl ⟨hx1, h2⟩
    · exact Or.inr ((hmem A x).2 ⟨⟨hx1, h2⟩, fun a ↦ (hx' a).2⟩)
  have h2 : ∀ x : Fin (l + 1) → E l,
      (volume : Measure (Mat (l + 1) m)) ((fun A ↦ (A, x)) ⁻¹' H) ≤
        (hsB l 1).indicator (fun _ ↦ ENNReal.ofReal ((δ ^ m)⁻¹) * q ^ (l + 1)) x := by
    intro x
    by_cases hx : x ∈ P
    · rw [indicator_of_mem hx.1]
      have h3 : δ ≤ |(hsW x).det| := hx.2
      have h4 : (hsW x).det ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at h3
        linarith
      have h5 : (fun A : Mat (l + 1) m ↦ (A, x)) ⁻¹' H ⊆
          {A | ∀ j, slope A (x j) ∈ {v : E m | (x j, v) ∈ G}} :=
        fun A hA ↦ ((hmem A x).1 hA).2
      refine (measure_mono h5).trans ?_
      have h6 := hs_cov x h4 (fun j ↦ {v : E m | (x j, v) ∈ G})
        fun j ↦ (measurable_prodMk_left (x := x j)) hG
      refine h6.le.trans ?_
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
      · rw [abs_inv, abs_pow]
        exact inv_anti₀ (pow_pos hδ m) (pow_le_pow_left₀ hδ.le h3 m)
      · refine (Finset.prod_le_prod' fun j _ ↦ hq (x j)).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have h3 : (fun A : Mat (l + 1) m ↦ (A, x)) ⁻¹' H = ∅ :=
        eq_empty_iff_forall_notMem.2 fun A hA ↦ hx ((hmem A x).1 hA).1
      rw [h3, measure_empty]
      simp
  have h3 : ∫⁻ A : Mat (l + 1) m, volume (Prod.mk A ⁻¹' H) ≤
      ENNReal.ofReal ((δ ^ m)⁻¹) * q ^ (l + 1) * volume (hsB l 1) := by
    rw [← Measure.prod_apply hH, Measure.prod_apply_symm hH]
    exact (lintegral_mono h2).trans (lintegral_indicator_const (hs_B_meas 1) _).le
  calc ∫⁻ A, f A * volume {w | w ∈ hsw l 1 ∧ (w, slope A w) ∈ G} ^ (l + 1)
      ≤ ∫⁻ A, (Ex * f A + R * volume (Prod.mk A ⁻¹' H)) := by
        refine lintegral_mono fun A ↦ ?_
        calc f A * volume {w | w ∈ hsw l 1 ∧ (w, slope A w) ∈ G} ^ (l + 1)
            ≤ f A * (Ex + volume (Prod.mk A ⁻¹' H)) := mul_le_mul' le_rfl (h1 A)
          _ = Ex * f A + f A * volume (Prod.mk A ⁻¹' H) := by rw [mul_add, mul_comm (f A) Ex]
          _ ≤ Ex * f A + R * volume (Prod.mk A ⁻¹' H) :=
              add_le_add le_rfl (mul_le_mul' (hR A) le_rfl)
    _ = Ex * (∫⁻ A, f A) + R * ∫⁻ A : Mat (l + 1) m, volume (Prod.mk A ⁻¹' H) := by
        rw [lintegral_add_left (hf.const_mul Ex), lintegral_const_mul Ex hf,
          lintegral_const_mul R (measurable_measure_prodMk_left hH)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl h3)

/-! ### The conditional averages -/

private theorem hs_fib_apply (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m))
    {S : Set (Z (l + 1) m)} (hS : MeasurableSet S) (w : E l) (v : E m) :
    fiberM σ w v S = ∫⁻ B : Mat l m, σ (joinA w v B) S := by
  unfold fiberM
  have h : Measurable fun B : Mat l m ↦ joinA w v B :=
    measurable_joinA.comp (measurable_prodMk_left (x := (w, v)))
  exact Measure.bind_apply hS (σ.measurable.comp h).aemeasurable

private theorem hs_fib_meas (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m))
    {S : Set (Z (l + 1) m)} (hS : MeasurableSet S) :
    Measurable fun p : E l × E m ↦ fiberM σ p.1 p.2 S := by
  have h : (fun p : E l × E m ↦ fiberM σ p.1 p.2 S) =
      fun p ↦ ∫⁻ B : Mat l m, σ (joinA p.1 p.2 B) S :=
    funext fun p ↦ hs_fib_apply σ hS p.1 p.2
  rw [h]
  exact Measurable.lintegral_prod_right'
    (f := fun p : (E l × E m) × Mat l m ↦ σ (joinA p.1.1 p.1.2 p.2) S)
    ((σ.measurable_coe hS).comp measurable_joinA)

private theorem hs_fib_int (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m))
    {S : Set (Z (l + 1) m)} (hS : MeasurableSet S) (w : E l) :
    ∫⁻ v, fiberM σ w v S = ∫⁻ A, σ A S := by
  rw [← lintegral_joinA w (fun A ↦ σ A S) (σ.measurable_coe hS)]
  exact lintegral_congr fun v ↦ hs_fib_apply σ hS w v

private theorem hs_pass (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m))
    {S : Set (Z (l + 1) m)} (hS : MeasurableSet S) {G : Set (E l × E m)} (hG : MeasurableSet G) :
    ∫⁻ p, G.indicator (fun p : E l × E m ↦ fiberM σ p.1 p.2 S) p
        ∂(((volume : Measure (E l)).restrict (hsw l 1)).prod (volume : Measure (E m))) =
      ∫⁻ A, σ A S * volume {w | w ∈ hsw l 1 ∧ (w, slope A w) ∈ G} := by
  rw [lintegral_prod _ ((hs_fib_meas σ hS).indicator hG).aemeasurable]
  let g : E l → Mat (l + 1) m → ℝ≥0∞ :=
    fun w A ↦ σ A S * G.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, slope A w)
  have hi : Measurable (G.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hG
  have hg : Measurable (Function.uncurry g) :=
    ((σ.measurable_coe hS).comp measurable_snd).mul (hi.comp
      (measurable_fst.prodMk (hs_slope_meas.comp (measurable_snd.prodMk measurable_fst))))
  have h1 : ∀ w, ∫⁻ v, G.indicator (fun p : E l × E m ↦ fiberM σ p.1 p.2 S) (w, v) =
      ∫⁻ A, g w A := by
    intro w
    have hgw : Measurable (g w) := hg.comp (measurable_prodMk_left (x := w))
    rw [← lintegral_joinA w (g w) hgw]
    refine lintegral_congr fun v ↦ ?_
    have h2 : ∀ B : Mat l m, g w (joinA w v B) =
        σ (joinA w v B) S * G.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, v) := by
      intro B
      change σ (joinA w v B) S * G.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (w, slope (joinA w v B) w) = _
      rw [slope_joinA]
    have h3 : Measurable fun B : Mat l m ↦ σ (joinA w v B) S :=
      (σ.measurable_coe hS).comp (measurable_joinA.comp (measurable_prodMk_left (x := (w, v))))
    rw [lintegral_congr h2, lintegral_mul_const _ h3, ← hs_fib_apply σ hS w v]
    by_cases h : (w, v) ∈ G
    · rw [indicator_of_mem h, indicator_of_mem h, mul_one]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [lintegral_congr h1, lintegral_lintegral_swap hg.aemeasurable]
  refine lintegral_congr fun A ↦ ?_
  have hsl : Measurable fun w : E l ↦ (w, slope A w) :=
    measurable_id.prodMk (hs_slope_meas.comp (measurable_prodMk_left (x := A)))
  have hSg : MeasurableSet ((fun w : E l ↦ (w, slope A w)) ⁻¹' G) := hsl hG
  have h4 : ∀ w : E l, G.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, slope A w) =
      ((fun w : E l ↦ (w, slope A w)) ⁻¹' G).indicator (fun _ ↦ (1 : ℝ≥0∞)) w := by
    intro w
    by_cases h : (w, slope A w) ∈ G
    · have h' : w ∈ (fun w : E l ↦ (w, slope A w)) ⁻¹' G := h
      rw [indicator_of_mem h, indicator_of_mem h']
    · have h' : w ∉ (fun w : E l ↦ (w, slope A w)) ⁻¹' G := h
      rw [indicator_of_notMem h, indicator_of_notMem h']
  have h5 : (fun w : E l ↦ (w, slope A w)) ⁻¹' G ∩ hsw l 1 =
      {w | w ∈ hsw l 1 ∧ (w, slope A w) ∈ G} := by
    ext w
    exact and_comm
  have h6 : Measurable fun w : E l ↦ G.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, slope A w) :=
    hi.comp hsl
  change ∫⁻ w in hsw l 1, σ A S * G.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, slope A w) = _
  rw [lintegral_const_mul _ h6, lintegral_congr h4, lintegral_indicator_const hSg,
    one_mul, Measure.restrict_apply hSg, h5]

private theorem hs_split {lam : ℝ≥0∞} (h0 : lam ≠ 0) (h1 : lam ≠ ∞) (p : ℝ≥0∞) (n : ℕ) :
    p ≤ lam + (lam ^ n)⁻¹ * p ^ (n + 1) := by
  rcases le_total p lam with h | h
  · exact h.trans le_self_add
  · have h2 : p = (lam ^ n)⁻¹ * (lam ^ n * p) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero n h0) (ENNReal.pow_ne_top h1), one_mul]
    have h3 : lam ^ n * p ≤ p ^ (n + 1) := by
      rw [pow_succ]
      exact mul_le_mul' (pow_le_pow_left' h n) le_rfl
    calc p = (lam ^ n)⁻¹ * (lam ^ n * p) := h2
      _ ≤ (lam ^ n)⁻¹ * p ^ (n + 1) := mul_le_mul' le_rfl h3
      _ ≤ _ := le_add_self

/-- The bound for one cube. -/
private theorem hs_one (σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m))
    {S : Set (Z (l + 1) m)} (hS : MeasurableSet S) {R Mx Ex z lam : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ A, σ A S ≤ R) (hMx : ∫⁻ A, σ A S ≤ Mx) (hz0 : z ≠ 0) (hz1 : z ≠ ∞)
    (hl0 : lam ≠ 0) (hl1 : lam ≠ ∞)
    (hEx : (volume : Measure (Fin (l + 1) → E l))
      {x | x ∈ hsB l 1 ∧ |hsF l le_rfl x| < δ} ≤ Ex) :
    ∫⁻ p, {p : E l × E m | z ≤ fiberM σ p.1 p.2 S}.indicator
        (fun p : E l × E m ↦ fiberM σ p.1 p.2 S) p
        ∂(((volume : Measure (E l)).restrict (hsw l 1)).prod (volume : Measure (E m))) ≤
      (lam + (lam ^ l)⁻¹ * (Ex + R * (ENNReal.ofReal ((δ ^ m)⁻¹) *
        (Mx ^ l * (z ^ (l + 1))⁻¹) * volume (hsB l 1)))) * ∫⁻ A, σ A S := by
  have hG : MeasurableSet {p : E l × E m | z ≤ fiberM σ p.1 p.2 S} :=
    measurableSet_le measurable_const (hs_fib_meas σ hS)
  have hσ : Measurable fun A ↦ σ A S := σ.measurable_coe hS
  rw [hs_pass σ hS hG]
  have hq : ∀ w : E l, volume {v : E m | (w, v) ∈ {p : E l × E m | z ≤ fiberM σ p.1 p.2 S}} ≤
      z⁻¹ * ∫⁻ A, σ A S := by
    intro w
    have h1 : z * volume {v : E m | z ≤ fiberM σ w v S} ≤ ∫⁻ A, σ A S := by
      rw [← hs_fib_int σ hS w]
      exact mul_meas_ge_le_lintegral
        ((hs_fib_meas σ hS).comp (measurable_prodMk_left (x := w))) z
    change volume {v : E m | z ≤ fiberM σ w v S} ≤ _
    calc volume {v : E m | z ≤ fiberM σ w v S}
        = z⁻¹ * (z * volume {v : E m | z ≤ fiberM σ w v S}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hz0 hz1, one_mul]
      _ ≤ z⁻¹ * ∫⁻ A, σ A S := mul_le_mul' le_rfl h1
  have hkey := hs_key hσ hG hδ hR hq hEx
  have hinv : (lam ^ l)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (pow_ne_zero l hl0)
  have hfirst : ∫⁻ A, σ A S * volume {w : E l | w ∈ hsw l 1 ∧
        (w, slope A w) ∈ {p : E l × E m | z ≤ fiberM σ p.1 p.2 S}} ≤
      lam * (∫⁻ A, σ A S) + (lam ^ l)⁻¹ * ∫⁻ A, σ A S * volume {w : E l | w ∈ hsw l 1 ∧
        (w, slope A w) ∈ {p : E l × E m | z ≤ fiberM σ p.1 p.2 S}} ^ (l + 1) := by
    rw [← lintegral_const_mul lam hσ, ← lintegral_const_mul' _ _ hinv,
      ← lintegral_add_left (hσ.const_mul lam)]
    refine lintegral_mono fun A ↦ ?_
    refine (mul_le_mul' le_rfl (hs_split hl0 hl1 _ l)).trans (le_of_eq ?_)
    ring
  refine hfirst.trans ((add_le_add le_rfl (mul_le_mul' le_rfl hkey)).trans ?_)
  generalize ∫⁻ A, σ A S = I at hMx ⊢
  have hpow : (z⁻¹ * I) ^ (l + 1) ≤ Mx ^ l * (z ^ (l + 1))⁻¹ * I := by
    calc (z⁻¹ * I) ^ (l + 1) = (z ^ (l + 1))⁻¹ * (I ^ l * I) := by
          rw [mul_pow, ENNReal.inv_pow, pow_succ I l]
      _ ≤ (z ^ (l + 1))⁻¹ * (Mx ^ l * I) :=
          mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' hMx l) le_rfl)
      _ = Mx ^ l * (z ^ (l + 1))⁻¹ * I := by ring
  calc lam * I + (lam ^ l)⁻¹ * (Ex * I + R * (ENNReal.ofReal ((δ ^ m)⁻¹) *
          (z⁻¹ * I) ^ (l + 1) * volume (hsB l 1)))
      ≤ lam * I + (lam ^ l)⁻¹ * (Ex * I + R * (ENNReal.ofReal ((δ ^ m)⁻¹) *
          (Mx ^ l * (z ^ (l + 1))⁻¹ * I) * volume (hsB l 1))) :=
        add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl hpow) le_rfl))))
    _ = _ := by ring

/-! ### Cubes -/

private theorem hs_cube_meas {k : ℕ} (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube i q : Set (Z k m)) := by
  have h : (cube i q : Set (Z k m)) =
      (⋂ a : Fin k, (fun z : Z k m ↦ ⌊(2 : ℝ) ^ i * z.1 a⌋) ⁻¹' {q.1 a}) ∩
        ⋂ a : Fin m, (fun z : Z k m ↦ ⌊(2 : ℝ) ^ i * z.2 a⌋) ⁻¹' {q.2 a} := by
    ext z
    simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_singleton_iff]
    constructor
    · intro hz
      have hz' : cell i z = q := hz
      exact ⟨fun a ↦ congrFun (congrArg Prod.fst hz') a,
        fun a ↦ congrFun (congrArg Prod.snd hz') a⟩
    · rintro ⟨h1, h2⟩
      have hz' : cell i z = q := Prod.ext (funext h1) (funext h2)
      exact hz'
  rw [h]
  refine (MeasurableSet.iInter fun a ↦ ?_).inter (MeasurableSet.iInter fun a ↦ ?_)
  · have hc : Continuous fun z : Z k m ↦ (2 : ℝ) ^ i * z.1 a :=
      continuous_const.mul ((hs_coord_cont a).comp continuous_fst)
    exact (Int.measurable_floor.comp hc.measurable) (measurableSet_singleton _)
  · have hc : Continuous fun z : Z k m ↦ (2 : ℝ) ^ i * z.2 a :=
      continuous_const.mul ((hs_coord_cont a).comp continuous_snd)
    exact (Int.measurable_floor.comp hc.measurable) (measurableSet_singleton _)

private theorem hs_cube_sum {k : ℕ} (i : ℕ) (μ : Measure (Z k m)) :
    ∑' q, μ (cube i q) ≤ μ univ := by
  have hd : Pairwise (Function.onFun Disjoint
      fun q : (Fin k → ℤ) × (Fin m → ℤ) ↦ (cube i q : Set (Z k m))) := by
    intro q q' hne
    refine Set.disjoint_left.2 fun z hz hz' ↦ hne ?_
    have h1 : cell i z = q := hz
    have h2 : cell i z = q' := hz'
    exact h1.symm.trans h2
  rw [← measure_iUnion hd fun q ↦ hs_cube_meas i q]
  exact measure_mono (subset_univ _)

private theorem hs_u (i : ℕ) : (2 : ℝ) ^ (-(i : ℝ)) = ((2 : ℝ) ^ i)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

private theorem hs_coord_close {i : ℕ} {a b : ℝ}
    (h : ⌊(2 : ℝ) ^ i * a⌋ = ⌊(2 : ℝ) ^ i * b⌋) : |a - b| ≤ (2 : ℝ) ^ (-(i : ℝ)) := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have h2 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos h2] at h1
  rw [hs_u, ← one_div, le_div_iff₀ h2, mul_comm]
  exact h1.le

private theorem hs_dist {n : ℕ} (x y : E n) {h : ℝ} (hh : 0 ≤ h) (H : ∀ a, |x a - y a| ≤ h) :
    dist x y ≤ ((n : ℝ) + 1) * h := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc ∑ a, dist (x a) (y a) ^ 2 ≤ ∑ _a : Fin n, h ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (H a) 2
    _ = (n : ℝ) * h ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) * h) ^ 2 := by
        have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
        nlinarith

private theorem hs_cube_frost {k : ℕ} {μ : Measure (Z k m)} {a C : ℝ} (hμ : Frost μ a C) (i : ℕ)
    (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    μ (cube i q) ≤ ENNReal.ofReal
      ((|C| * ((k : ℝ) + m + 1) ^ a) * ((2 : ℝ) ^ (-(i : ℝ))) ^ a) := by
  have hu : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases (cube i q : Set (Z k m)).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h, measure_empty]
    simp
  · have hsub : (cube i q : Set (Z k m)) ⊆
        Metric.closedBall z (((k : ℝ) + m + 1) * (2 : ℝ) ^ (-(i : ℝ))) := by
      intro y hy
      have h1 : cell i y = cell i z := by
        have h2 : cell i y = q := hy
        have h3 : cell i z = q := hz
        rw [h2, h3]
      rw [Metric.mem_closedBall, Prod.dist_eq]
      refine max_le ?_ ?_
      · refine (hs_dist y.1 z.1 hu.le fun b ↦
          hs_coord_close (congrFun (congrArg Prod.fst h1) b)).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) hu.le
      · refine (hs_dist y.2 z.2 hu.le fun b ↦
          hs_coord_close (congrFun (congrArg Prod.snd h1) b)).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) hu.le
    refine (measure_mono hsub).trans ((hμ z _ (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    rw [Real.mul_rpow (by positivity) hu.le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.le _)
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (by positivity) _)

private theorem hs_box_meas (k n : ℕ) : MeasurableSet (box k n 1) := by
  have h : box k n 1 = ⋂ i : Fin n, ⋂ j : Fin k, {A : Mat k n | |A i j| ≤ 1} := by
    ext A
    simp only [mem_iInter]
    exact Iff.rfl
  rw [h]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have h1 : Measurable fun A : Mat k n ↦ A i j :=
    Measurable.eval_matrix (measurable_id : Measurable fun A : Mat k n ↦ A)
  exact measurableSet_le (continuous_abs.measurable.comp h1) measurable_const

private theorem hs_box_fin (k n : ℕ) : (volume : Measure (Mat k n)) (box k n 1) ≠ ∞ := by
  change (volume : Measure (Fin n → Fin k → ℝ)) (box k n 1) ≠ ∞
  have h : (box k n 1 : Set (Fin n → Fin k → ℝ)) ⊆
      univ.pi fun _ ↦ univ.pi fun _ ↦ Icc (-1 : ℝ) 1 := by
    intro A hA
    have hA' : ∀ i j, |A i j| ≤ 1 := hA
    exact mem_univ_pi.2 fun i ↦ mem_univ_pi.2 fun j ↦ mem_Icc.2 (abs_le.1 (hA' i j))
  refine ne_top_of_le_ne_top ?_ (measure_mono h)
  rw [volume_pi_pi]
  refine ENNReal.prod_ne_top fun _ _ ↦ ?_
  rw [volume_pi_pi]
  refine ENNReal.prod_ne_top fun _ _ ↦ ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- Integrals over all matrices are integrals over the box. -/
private theorem hs_int_box {k : ℕ} {K : Set (Z k m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ)
    (S : Set (Z k m)) : ∫⁻ A, σ A S = ∫⁻ A in box k m 1, σ A S := by
  rw [← lintegral_indicator (hs_box_meas k m)]
  refine lintegral_congr fun A ↦ ?_
  by_cases hA : A ∈ box k m 1
  · rw [indicator_of_mem hA]
  · rw [indicator_of_notMem hA, hσ.chart A hA]
    simp

private theorem hs_avg {k : ℕ} {K : Set (Z k m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ)
    {S : Set (Z k m)} (hS : MeasurableSet S) : ∫⁻ A, σ A S = avg σ S := by
  rw [hs_int_box hσ S]
  unfold avg
  exact (Measure.bind_apply hS σ.measurable.aemeasurable).symm

private theorem hs_total {k : ℕ} {K : Set (Z k m)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)} (hσ : TestFamily K s σ) (i : ℕ) :
    ∑' q, ∫⁻ A, σ A (cube i q) ≤ volume (box k m 1) := by
  rw [← lintegral_tsum fun q ↦ (σ.measurable_coe (hs_cube_meas i q)).aemeasurable]
  refine (lintegral_mono fun A ↦ hs_cube_sum i (σ A)).trans ?_
  rw [hs_int_box hσ univ]
  refine (lintegral_mono fun A ↦ hσ.mass_le A).trans ?_
  exact (setLIntegral_const _ _).le.trans (one_mul _).le

/-! ### The exponents -/

private theorem hs_num (hm : 1 ≤ m) {s d c : ℝ} (hc : c < (l * d + s) / (l + 1))
    {C₁ C₂ V V₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hV : 0 ≤ V) (hV₂ : 0 ≤ V₂) :
    ∃ κ η C' : ℝ, 0 < κ ∧ 0 < η ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      u ^ κ + ((u ^ κ) ^ l)⁻¹ * ((l : ℝ) * (4 * u ^ η * V₂) + C₁ * u ^ s *
        ((((u ^ η) ^ (2 ^ l)) ^ m)⁻¹ * ((C₂ * u ^ d) ^ l * ((u ^ c) ^ (l + 1))⁻¹) * V)) ≤
        C' * u ^ κ := by
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl1 : (0 : ℝ) < (l : ℝ) + 1 := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = l * d + s - c * (l + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    have h := (lt_div_iff₀ hl1).1 hc
    linarith
  have hden : (0 : ℝ) < 2 * ((2 : ℝ) ^ l * m) := by positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (2 * ((2 : ℝ) ^ l * m)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact div_pos hε0 hden
  have hηm : η * ((2 : ℝ) ^ l * m) = ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_eq_div_iff hden.ne' two_ne_zero]
    ring
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min η (ε / 2) / (l + 1) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact div_pos (lt_min hη0 (by linarith)) hl1
  have hκm : κ * (l + 1) = min η (ε / 2) := by
    rw [hκ]
    exact div_mul_cancel₀ _ hl1.ne'
  have hκ1 : κ * (l + 1) ≤ η := hκm.le.trans (min_le_left _ _)
  have hκ2 : κ * (l + 1) ≤ ε / 2 := hκm.le.trans (min_le_right _ _)
  refine ⟨κ, η, 1 + l * 4 * V₂ + C₁ * C₂ ^ l * V, hκ0, hη0, fun u hu hu1 ↦ ?_⟩
  have pw : ∀ (a : ℝ) (n : ℕ), (u ^ a) ^ n = u ^ (a * n) := fun a n ↦ by
    rw [Real.rpow_mul hu.le, Real.rpow_natCast]
  have iv : ∀ a : ℝ, (u ^ a)⁻¹ = u ^ (-a) := fun a ↦ (Real.rpow_neg hu.le a).symm
  have e1 : ((u ^ κ) ^ l)⁻¹ * u ^ η ≤ u ^ κ := by
    rw [pw, iv, ← Real.rpow_add hu]
    refine Real.rpow_le_rpow_of_exponent_ge hu hu1 ?_
    linarith
  have e2 : ((u ^ κ) ^ l)⁻¹ * (u ^ s * ((((u ^ η) ^ (2 ^ l)) ^ m)⁻¹ *
      ((u ^ d) ^ l * ((u ^ c) ^ (l + 1))⁻¹))) ≤ u ^ κ := by
    rw [pw κ l, pw η (2 ^ l), pw _ m, pw d l, pw c (l + 1), iv, iv, iv,
      ← Real.rpow_add hu, ← Real.rpow_add hu, ← Real.rpow_add hu, ← Real.rpow_add hu]
    refine Real.rpow_le_rpow_of_exponent_ge hu hu1 ?_
    push_cast
    have h1 : η * (2 : ℝ) ^ l * m = ε / 2 := by rw [mul_assoc]; exact hηm
    linarith
  calc u ^ κ + ((u ^ κ) ^ l)⁻¹ * ((l : ℝ) * (4 * u ^ η * V₂) + C₁ * u ^ s *
        ((((u ^ η) ^ (2 ^ l)) ^ m)⁻¹ * ((C₂ * u ^ d) ^ l * ((u ^ c) ^ (l + 1))⁻¹) * V))
      = u ^ κ + (l * 4 * V₂) * (((u ^ κ) ^ l)⁻¹ * u ^ η) +
          (C₁ * C₂ ^ l * V) * (((u ^ κ) ^ l)⁻¹ * (u ^ s * ((((u ^ η) ^ (2 ^ l)) ^ m)⁻¹ *
            ((u ^ d) ^ l * ((u ^ c) ^ (l + 1))⁻¹)))) := by
        rw [mul_pow C₂ (u ^ d) l]
        ring
    _ ≤ u ^ κ + (l * 4 * V₂) * u ^ κ + (C₁ * C₂ ^ l * V) * u ^ κ :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left e1 (by positivity)))
          (mul_le_mul_of_nonneg_left e2 (by positivity))
    _ = (1 + l * 4 * V₂ + C₁ * C₂ ^ l * V) * u ^ κ := by ring

private theorem hs_ofReal (n : ℕ) {a b e v₂ r D x z v : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (he : 0 ≤ e) (hv₂ : 0 ≤ v₂) (hr : 0 ≤ r) (hD : 0 ≤ D) (hx : 0 ≤ x) (hz : 0 < z)
    (hv : 0 ≤ v) :
    ENNReal.ofReal a + (ENNReal.ofReal b)⁻¹ * ((n : ℝ≥0∞) *
        (ENNReal.ofReal e * ENNReal.ofReal v₂) + ENNReal.ofReal r *
          (ENNReal.ofReal D * (ENNReal.ofReal x * (ENNReal.ofReal z)⁻¹) * ENNReal.ofReal v)) =
      ENNReal.ofReal (a + b⁻¹ * ((n : ℝ) * (e * v₂) + r * (D * (x * z⁻¹) * v))) := by
  have hb' : 0 ≤ b⁻¹ := (inv_pos.2 hb).le
  have hz' : 0 ≤ z⁻¹ := (inv_pos.2 hz).le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 0 ≤ D * (x * z⁻¹) := mul_nonneg hD (mul_nonneg hx hz')
  have h2 : 0 ≤ (n : ℝ) * (e * v₂) := mul_nonneg hn (mul_nonneg he hv₂)
  have h3 : 0 ≤ r * (D * (x * z⁻¹) * v) := mul_nonneg hr (mul_nonneg h1 hv)
  rw [ENNReal.ofReal_add ha (mul_nonneg hb' (add_nonneg h2 h3)), ENNReal.ofReal_mul hb',
    ENNReal.ofReal_add h2 h3, ENNReal.ofReal_mul hn, ENNReal.ofReal_mul he,
    ENNReal.ofReal_mul hr, ENNReal.ofReal_mul h1, ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hx,
    ENNReal.ofReal_inv_of_pos hb, ENNReal.ofReal_inv_of_pos hz, ENNReal.ofReal_natCast]

/-- The exceptional mass at level `i` is summable. -/
private theorem hs_sum (hm : 1 ≤ m) {K : Set (Z (l + 1) m)} {s d C : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)}
    (hσ : TestFamily K s σ) (hμ : Frost (avg σ) d C) {c : ℝ} (hc : c < (l * d + s) / (l + 1)) :
    ∑' i : ℕ, ∑' q, ∫⁻ p, {p : E l × E m | ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * c)) ≤
        fiberM σ p.1 p.2 (cube i q)}.indicator
        (fun p : E l × E m ↦ fiberM σ p.1 p.2 (cube i q)) p
        ∂(((volume : Measure (E l)).restrict (hsw l 1)).prod (volume : Measure (E m))) ≠ ∞ := by
  obtain ⟨C₁, hC₁'⟩ : ∃ C₁ : ℝ, C₁ = |(1 : ℝ)| * (((l + 1 : ℕ) : ℝ) + m + 1) ^ s := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂'⟩ : ∃ C₂ : ℝ, C₂ = |C| * (((l + 1 : ℕ) : ℝ) + m + 1) ^ d := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := by
    rw [hC₁']
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hC₂ : 0 ≤ C₂ := by
    rw [hC₂']
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨V, hV0, hV⟩ : ∃ V : ℝ, 0 ≤ V ∧
      (volume : Measure (Fin (l + 1) → E l)) (hsB l 1) = ENNReal.ofReal V :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hs_B_fin 1)).symm⟩
  obtain ⟨V₂, hV₂0, hV₂⟩ : ∃ V₂ : ℝ, 0 ≤ V₂ ∧
      (volume : Measure (Fin (l + 1) → E l)) (hsB l 2) = ENNReal.ofReal V₂ :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hs_B_fin 2)).symm⟩
  obtain ⟨κ, η, C', hκ, hη, hnum⟩ := hs_num (l := l) (m := m) hm hc hC₁ hC₂ hV0 hV₂0
  have hlevel : ∀ i : ℕ, ∑' q, ∫⁻ p,
      {p : E l × E m | ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * c)) ≤
        fiberM σ p.1 p.2 (cube i q)}.indicator
        (fun p : E l × E m ↦ fiberM σ p.1 p.2 (cube i q)) p
        ∂(((volume : Measure (E l)).restrict (hsw l 1)).prod (volume : Measure (E m))) ≤
      ENNReal.ofReal (C' * ((2 : ℝ) ^ (-κ)) ^ i) * volume (box (l + 1) m 1) := by
    intro i
    obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = (2 : ℝ) ^ (-(i : ℝ)) := ⟨_, rfl⟩
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hu : 0 < u := by rw [hudef]; exact Real.rpow_pos_of_pos (by norm_num) _
    have hu1 : u ≤ 1 := by
      rw [hudef, hs_u]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hzc : (2 : ℝ) ^ (-(i : ℝ) * c) = u ^ c := by
      rw [hudef, ← Real.rpow_mul h2]
    have huκ : u ^ κ = ((2 : ℝ) ^ (-κ)) ^ i := by
      rw [hudef, ← Real.rpow_mul h2, ← Real.rpow_natCast, ← Real.rpow_mul h2]
      congr 1
      ring
    have p1 : 0 < u ^ κ := Real.rpow_pos_of_pos hu _
    have p2 : 0 < u ^ η := Real.rpow_pos_of_pos hu _
    have p3 : 0 < u ^ c := Real.rpow_pos_of_pos hu _
    have p4 : 0 < u ^ s := Real.rpow_pos_of_pos hu _
    have p5 : 0 < u ^ d := Real.rpow_pos_of_pos hu _
    have p6 : 0 ≤ 4 * u ^ η := by linarith
    have hη1 : u ^ η ≤ 1 := Real.rpow_le_one hu.le hu1 hη.le
    have hδ : 0 < (u ^ η) ^ (2 ^ l) := pow_pos p2 _
    have hEx := hs_sub (l := l) p2 hη1 l le_rfl
    have hbd : ∀ q : (Fin (l + 1) → ℤ) × (Fin m → ℤ), ∫⁻ p,
        {p : E l × E m | ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * c)) ≤
          fiberM σ p.1 p.2 (cube i q)}.indicator
          (fun p : E l × E m ↦ fiberM σ p.1 p.2 (cube i q)) p
          ∂(((volume : Measure (E l)).restrict (hsw l 1)).prod (volume : Measure (E m))) ≤
        ENNReal.ofReal (C' * u ^ κ) * ∫⁻ A, σ A (cube i q) := by
      intro q
      have hR : ∀ A, σ A (cube i q) ≤ ENNReal.ofReal (C₁ * u ^ s) := by
        intro A
        rw [hudef, hC₁']
        exact hs_cube_frost (hσ.frost A) i q
      have hMx : ∫⁻ A, σ A (cube i q) ≤ ENNReal.ofReal (C₂ * u ^ d) := by
        rw [hs_avg hσ (hs_cube_meas i q), hudef, hC₂']
        exact hs_cube_frost hμ i q
      rw [hzc]
      refine (hs_one σ (hs_cube_meas i q) hδ hR hMx (ENNReal.ofReal_pos.2 p3).ne'
        ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 p1).ne' ENNReal.ofReal_ne_top hEx).trans ?_
      refine mul_le_mul' ?_ le_rfl
      rw [hV, hV₂, ← ENNReal.ofReal_pow p1.le, ← ENNReal.ofReal_pow (mul_nonneg hC₂ p5.le),
        ← ENNReal.ofReal_pow p3.le,
        hs_ofReal l p1.le (pow_pos p1 l) p6 hV₂0
          (mul_nonneg hC₁ p4.le) (inv_pos.2 (pow_pos hδ m)).le
          (pow_nonneg (mul_nonneg hC₂ p5.le) l) (pow_pos p3 (l + 1)) hV0]
      exact ENNReal.ofReal_le_ofReal (hnum u hu hu1)
    refine (ENNReal.tsum_le_tsum hbd).trans ?_
    rw [ENNReal.tsum_mul_left, huκ]
    exact mul_le_mul' le_rfl (hs_total hσ i)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hlevel)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_ne_top ?_ (hs_box_fin (l + 1) m)
  refine Summable.tsum_ofReal_ne_top ?_
  exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left C'

/-- The points in cubes of large mass are covered by these cubes. -/
private theorem hs_cover {k : ℕ} (ν : Measure (Z k m)) (i : ℕ) (Zr : ℝ) {F : _ → ℝ≥0∞}
    (hF : ∀ q : (Fin k → ℤ) × (Fin m → ℤ),
      ENNReal.ofReal Zr ≤ ν (cube i q) → ν (cube i q) ≤ F q) :
    ν {z | Zr < cm i ν z} ≤ ∑' q, F q := by
  classical
  have h : {z : Z k m | Zr < cm i ν z} ⊆ ⋃ q : (Fin k → ℤ) × (Fin m → ℤ),
      (if ENNReal.ofReal Zr ≤ ν (cube i q) then cube i q else ∅) := by
    intro z hz
    have hz' : Zr < (ν (cube i (cell i z))).toReal := hz
    refine mem_iUnion.2 ⟨cell i z, ?_⟩
    rw [if_pos (ENNReal.ofReal_le_of_le_toReal hz'.le)]
    exact (rfl : cell i z = cell i z)
  refine (measure_mono h).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun q ↦ ?_))
  by_cases hq : ENNReal.ofReal Zr ≤ ν (cube i q)
  · rw [if_pos hq]
    exact hF q hq
  · rw [if_neg hq, measure_empty]
    simp

/-- For almost every line the cubes of the conditional average have exponent at least
`(l d + s) / (l + 1)` at all small scales. -/
theorem high_start (hl : 1 ≤ l) (hm : 1 ≤ m) {K : Set (Z (l + 1) m)} (hK : IsCompact K) {s d C : ℝ}
    (hs : 0 < s) (hsd : s ≤ d) {σ : ProbabilityTheory.Kernel (Mat (l + 1) m) (Z (l + 1) m)}
    (hσ : TestFamily K s σ) (hμ : Frost (avg σ) d C) {c : ℝ} (hc : c < (l * d + s) / (l + 1)) :
    ∀ᵐ w ∂(volume.restrict (wbox l)), ∀ᵐ v : E m, ∀ᵐ z ∂fiberM σ w v, ∀ᶠ i : ℕ in atTop,
      cm i (fiberM σ w v) z ≤ (2 : ℝ) ^ (-(i : ℝ) * c) := by
  let g : ℕ → (Fin (l + 1) → ℤ) × (Fin m → ℤ) → E l × E m → ℝ≥0∞ := fun i q ↦
    {p : E l × E m | ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * c)) ≤
      fiberM σ p.1 p.2 (cube i q)}.indicator
      (fun p : E l × E m ↦ fiberM σ p.1 p.2 (cube i q))
  have hg : ∀ i q, Measurable (g i q) := fun i q ↦
    (hs_fib_meas σ (hs_cube_meas i q)).indicator
      (measurableSet_le measurable_const (hs_fib_meas σ (hs_cube_meas i q)))
  have hg1 : ∀ i, Measurable fun p ↦ ∑' q, g i q p := fun i ↦ Measurable.tsum fun q ↦ hg i q
  have hg2 : Measurable fun p ↦ ∑' i, ∑' q, g i q p := Measurable.tsum fun i ↦ hg1 i
  have hfin : ∫⁻ p, ∑' i, ∑' q, g i q p
      ∂(((volume : Measure (E l)).restrict (hsw l 1)).prod (volume : Measure (E m))) ≠ ∞ := by
    rw [lintegral_tsum fun i ↦ (hg1 i).aemeasurable]
    have h1 : ∀ i, ∫⁻ p, ∑' q, g i q p
        ∂(((volume : Measure (E l)).restrict (hsw l 1)).prod (volume : Measure (E m))) =
        ∑' q, ∫⁻ p, g i q p
          ∂(((volume : Measure (E l)).restrict (hsw l 1)).prod (volume : Measure (E m))) :=
      fun i ↦ lintegral_tsum fun q ↦ (hg i q).aemeasurable
    rw [tsum_congr h1]
    exact hs_sum hm hσ hμ hc
  have hae := Measure.ae_ae_of_ae_prod (ae_lt_top' hg2.aemeasurable hfin)
  change ∀ᵐ w ∂((volume : Measure (E l)).restrict (hsw l 1)), _
  filter_upwards [hae] with w hw
  filter_upwards [hw] with v hv
  have hsum : ∑' i : ℕ, fiberM σ w v
      {z | (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (fiberM σ w v) z} ≠ ∞ := by
    refine ne_top_of_le_ne_top (ne_of_lt hv) (ENNReal.tsum_le_tsum fun i ↦ ?_)
    refine hs_cover (fiberM σ w v) i _ (F := fun q ↦ g i q (w, v)) fun q hq ↦ ?_
    have h2 : (w, v) ∈ {p : E l × E m | ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * c)) ≤
        fiberM σ p.1 p.2 (cube i q)} := hq
    exact (indicator_of_mem h2 (fun p : E l × E m ↦ fiberM σ p.1 p.2 (cube i q))).ge
  filter_upwards [ae_eventually_notMem hsum] with z hz
  filter_upwards [hz] with i hi
  exact not_lt.1 hi

end KPlane
