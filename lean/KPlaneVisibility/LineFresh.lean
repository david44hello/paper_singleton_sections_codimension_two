-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.ScaleDefs
public import KPlaneVisibility.DirGeom

/-!
# Two lines: aligned pairs and a new matrix

The lower bound in the count of Section 9.5.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-! ### Elementary arithmetic, ENNReal, and Finset helpers -/

private lemma ofReal_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    ENNReal.ofReal (∑ i ∈ s, g i) = ∑ i ∈ s, ENNReal.ofReal (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ENNReal.ofReal_add (hg a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

private lemma lintegral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma ennreal_mul_le_mul_left {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) :
    c * a ≤ c * b := by
  gcongr

private lemma ennreal_mul_le_mul_right {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) :
    a * c ≤ b * c := by
  rw [mul_comm, mul_comm b]
  exact ennreal_mul_le_mul_left h c

private lemma ennreal_sq_le_sq {a b : ℝ≥0∞} (h : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  rw [sq, sq]
  exact (ennreal_mul_le_mul_left h a).trans (ennreal_mul_le_mul_right h b)

private lemma ofReal_half_le_of_le_add {a : ℝ} (ha : 0 ≤ a) {b c : ℝ≥0∞}
    (h1 : ENNReal.ofReal a ≤ b + c) (h2 : b ≤ ENNReal.ofReal (a / 2)) :
    ENNReal.ofReal (a / 2) ≤ c := by
  have h3 : ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) ≤ ENNReal.ofReal (a / 2) + c := by
    calc ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2)
        = ENNReal.ofReal (a / 2 + a / 2) := (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ = ENNReal.ofReal a := by ring_nf
      _ ≤ b + c := h1
      _ ≤ ENNReal.ofReal (a / 2) + c := add_le_add h2 le_rfl
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h3

private lemma two_mul_le_sq_add_sq_ennreal (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · simp [ENNReal.top_pow (by norm_num : 2 ≠ 0)]
  · rcases eq_or_ne b ⊤ with rfl | hb
    · simp [ENNReal.top_pow (by norm_num : 2 ≠ 0)]
    · have h : (2 : ℝ) * (a.toReal * b.toReal) ≤ a.toReal ^ 2 + b.toReal ^ 2 := by
        nlinarith [sq_nonneg (a.toReal - b.toReal)]
      have h1 := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb] at h1
      simpa using h1

private lemma lintegral_sq_le_mul_lintegral_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {F : α → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂μ) ^ 2 ≤ μ univ * ∫⁻ p, F p ^ 2 ∂μ := by
  have hF2 : Measurable fun p ↦ F p ^ 2 := by
    convert hF.mul hF using 1
    funext p
    simp [sq]
  have h2 : 2 * (∫⁻ p, F p ∂μ) ^ 2 ≤ 2 * (μ univ * ∫⁻ p, F p ^ 2 ∂μ) := by
    calc 2 * (∫⁻ p, F p ∂μ) ^ 2
        = 2 * ((∫⁻ p, F p ∂μ) * (∫⁻ q, F q ∂μ)) := by rw [sq]
      _ = 2 * ∫⁻ p, F p * (∫⁻ q, F q ∂μ) ∂μ := by
            rw [← lintegral_mul_const _ hF]
      _ = 2 * ∫⁻ p, ∫⁻ q, F p * F q ∂μ ∂μ := by
            congr 1
            refine lintegral_congr fun p ↦ (lintegral_const_mul _ hF).symm
      _ = ∫⁻ p, 2 * ∫⁻ q, F p * F q ∂μ ∂μ :=
            (lintegral_const_mul' 2 _ (by norm_num)).symm
      _ = ∫⁻ p, ∫⁻ q, 2 * (F p * F q) ∂μ ∂μ := by
            refine lintegral_congr fun p ↦ (lintegral_const_mul' 2 _ (by norm_num)).symm
      _ ≤ ∫⁻ p, ∫⁻ q, (F p ^ 2 + F q ^ 2) ∂μ ∂μ :=
            lintegral_mono fun p ↦ lintegral_mono fun q ↦ two_mul_le_sq_add_sq_ennreal (F p) (F q)
      _ = ∫⁻ p, (F p ^ 2 * μ univ + ∫⁻ q, F q ^ 2 ∂μ) ∂μ := by
            refine lintegral_congr fun p ↦ ?_
            rw [lintegral_add_left measurable_const, lintegral_const]
      _ = (∫⁻ p, F p ^ 2 * μ univ ∂μ) + ∫⁻ _p, (∫⁻ q, F q ^ 2 ∂μ) ∂μ :=
            lintegral_add_left (hF2.mul_const _) _
      _ = (∫⁻ p, F p ^ 2 ∂μ) * μ univ + (∫⁻ q, F q ^ 2 ∂μ) * μ univ := by
            rw [lintegral_mul_const _ hF2, lintegral_const]
      _ = 2 * (μ univ * ∫⁻ p, F p ^ 2 ∂μ) := by ring
  rcases eq_or_ne (μ univ * ∫⁻ p, F p ^ 2 ∂μ) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · by_contra hlt
    have hba : μ univ * ∫⁻ p, F p ^ 2 ∂μ ≤ (∫⁻ p, F p ∂μ) ^ 2 := le_of_not_ge hlt
    have hsum : (μ univ * ∫⁻ p, F p ^ 2 ∂μ) + (∫⁻ p, F p ∂μ) ^ 2 ≤
        (μ univ * ∫⁻ p, F p ^ 2 ∂μ) + (μ univ * ∫⁻ p, F p ^ 2 ∂μ) := by
      calc (μ univ * ∫⁻ p, F p ^ 2 ∂μ) + (∫⁻ p, F p ∂μ) ^ 2
          ≤ (∫⁻ p, F p ∂μ) ^ 2 + (∫⁻ p, F p ∂μ) ^ 2 := add_le_add hba le_rfl
        _ = 2 * (∫⁻ p, F p ∂μ) ^ 2 := (two_mul _).symm
        _ ≤ 2 * (μ univ * ∫⁻ p, F p ^ 2 ∂μ) := h2
        _ = (μ univ * ∫⁻ p, F p ^ 2 ∂μ) + (μ univ * ∫⁻ p, F p ^ 2 ∂μ) := two_mul _
    exact hlt ((ENNReal.add_le_add_iff_left hne).mp hsum)

private lemma sum_sq_cs {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h1 : ∑ i ∈ s, ∑ _j ∈ s, f i ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ i ∈ s, ∑ j ∈ s, 2 * (f i * f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
    have ha : ∀ i, ∑ j ∈ s, 2 * (f i * f j) = (2 * f i) * ∑ j ∈ s, f j := fun i ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [ha, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h4 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hexp : ∀ i j, (f i - f j) ^ 2 = (f i ^ 2 + f j ^ 2) - 2 * (f i * f j) :=
      fun i j ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2, h3]
    ring
  linarith

private lemma card_Icc_int_eq (a b : ℤ) (h : a ≤ b) :
    ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
  rw [Int.card_Icc]
  have hnn : 0 ≤ b + 1 - a := by omega
  have hcast : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg hnn
  have hreal : ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by exact_mod_cast hcast
  rw [hreal]
  push_cast
  ring

private lemma finset_sum_le_card_mul_exists {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ≥0∞) : ∃ i ∈ s, ∑ j ∈ s, g j ≤ (s.card : ℝ≥0∞) * g i := by
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image g hs
  refine ⟨i, hi, ?_⟩
  calc ∑ j ∈ s, g j ≤ ∑ _j ∈ s, g i := Finset.sum_le_sum fun j hj ↦ hmax j hj
    _ = (s.card : ℝ≥0∞) * g i := by simp

private lemma exists_h_rpow_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → h ^ δ ≤ c := by
  refine ⟨min (c ^ δ⁻¹) 1, lt_min (Real.rpow_pos_of_pos hc _) one_pos, fun h hh hlt ↦ ?_⟩
  have hle : h ≤ c ^ δ⁻¹ := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  calc h ^ δ ≤ (c ^ δ⁻¹) ^ δ := Real.rpow_le_rpow hh.le hle hδ.le
    _ = c ^ (δ⁻¹ * δ) := (Real.rpow_mul hc.le _ _).symm
    _ = c ^ (1 : ℝ) := by rw [inv_mul_cancel₀ hδ.ne']
    _ = c := Real.rpow_one c

private lemma exists_h_log_le {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      2 * (Real.log (A / h) / Real.log 2 + 1) ≤ h ^ (-ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := 2 * (|Real.log A| / Real.log 2 + 1) + 4 / (ε * Real.log 2)
  have hK : 0 < K := by positivity
  obtain ⟨h₁, hh₁, hpow⟩ := exists_h_rpow_le (inv_pos.mpr hK) (half_pos hε)
  refine ⟨min h₁ 1, lt_min hh₁ one_pos, fun h hh hlt ↦ ?_⟩
  have hh1 : h < 1 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hh_h1 : h < h₁ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlog_inv : Real.log (1 / h) ≤ (2 / ε) * h ^ (-(ε / 2)) := by
    have hpos : 0 < (1 / h) ^ (ε / 2) := Real.rpow_pos_of_pos (one_div_pos.mpr hh) _
    have h1 : Real.log ((1 / h) ^ (ε / 2)) ≤ (1 / h) ^ (ε / 2) := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    rw [Real.log_rpow (one_div_pos.mpr hh)] at h1
    have h2 : (1 / h) ^ (ε / 2) = h ^ (-(ε / 2)) := by
      rw [one_div, Real.inv_rpow hh.le, ← Real.rpow_neg hh.le]
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / ε)
    have hsimp : (2 / ε) * (ε / 2 * Real.log (1 / h)) = Real.log (1 / h) := by
      field_simp [hε.ne']
    linarith
  have hlog_div : Real.log (A / h) ≤ |Real.log A| + (2 / ε) * h ^ (-(ε / 2)) := by
    have heq : Real.log (A / h) = Real.log A + Real.log (1 / h) := by
      rw [Real.log_div hA.ne' hh.ne', one_div, Real.log_inv]
      ring
    rw [heq]
    linarith [le_abs_self (Real.log A)]
  have hone_le : 1 ≤ h ^ (-(ε / 2)) := by
    simpa [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hh hh1.le (show -(ε / 2) ≤ 0 by linarith)
  have hbound : 2 * (Real.log (A / h) / Real.log 2 + 1) ≤ K * h ^ (-(ε / 2)) := by
    have hdiv : Real.log (A / h) / Real.log 2 ≤
        |Real.log A| / Real.log 2 + (2 / (ε * Real.log 2)) * h ^ (-(ε / 2)) := by
      have h' := div_le_div_of_nonneg_right hlog_div hlog2.le
      calc Real.log (A / h) / Real.log 2
          ≤ (|Real.log A| + 2 / ε * h ^ (-(ε / 2))) / Real.log 2 := h'
        _ = |Real.log A| / Real.log 2 + (2 / (ε * Real.log 2)) * h ^ (-(ε / 2)) := by
            field_simp [hε.ne', hlog2.ne']
    have hnonneg : 0 ≤ 2 * (|Real.log A| / Real.log 2 + 1) := by positivity
    have h4eq : 2 * ((2 / (ε * Real.log 2)) * h ^ (-(ε / 2))) =
        (4 / (ε * Real.log 2)) * h ^ (-(ε / 2)) := by ring
    calc 2 * (Real.log (A / h) / Real.log 2 + 1)
        ≤ 2 * (|Real.log A| / Real.log 2 + 1) + (4 / (ε * Real.log 2)) * h ^ (-(ε / 2)) := by
          linarith
      _ ≤ 2 * (|Real.log A| / Real.log 2 + 1) * h ^ (-(ε / 2)) +
          (4 / (ε * Real.log 2)) * h ^ (-(ε / 2)) := by
          nlinarith
      _ = K * h ^ (-(ε / 2)) := by simp only [K]; ring
  have hK_le : K ≤ h ^ (-(ε / 2)) := by
    have h3 : h ^ (ε / 2) ≤ K⁻¹ := hpow h hh hh_h1
    have h4 : K * h ^ (ε / 2) ≤ 1 := by
      calc K * h ^ (ε / 2) ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left h3 hK.le
        _ = 1 := mul_inv_cancel₀ hK.ne'
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hh.le (-(ε / 2)))
    have h6 : h ^ (ε / 2) * h ^ (-(ε / 2)) = 1 := by
      rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
    linarith [show K * h ^ (ε / 2) * h ^ (-(ε / 2)) = K by rw [mul_assoc, h6, mul_one]]
  calc 2 * (Real.log (A / h) / Real.log 2 + 1)
      ≤ K * h ^ (-(ε / 2)) := hbound
    _ ≤ h ^ (-(ε / 2)) * h ^ (-(ε / 2)) :=
        mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hh.le _)
    _ = h ^ (-(ε / 2) + -(ε / 2)) := (Real.rpow_add hh _ _).symm
    _ = h ^ (-ε) := by ring_nf

private lemma dyadic_cover {a B : ℝ} (ha : 0 < a) (haB : a ≤ B) :
    let N : ℕ := ⌊Real.log (B / a) / Real.log 2⌋₊ + 1
    (∀ k < N, a ≤ (2 : ℝ) ^ k * a ∧ (2 : ℝ) ^ k * a ≤ B) ∧
    (∀ t : ℝ, a ≤ t → t ≤ B → ∃ k < N, (2 : ℝ) ^ k * a ≤ t ∧ t ≤ 2 * ((2 : ℝ) ^ k * a)) ∧
    (N : ℝ) ≤ Real.log (B / a) / Real.log 2 + 1 := by
  intro N
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1le : 1 ≤ B / a := (one_le_div ha).mpr haB
  have hlog_nn : 0 ≤ Real.log (B / a) / Real.log 2 :=
    div_nonneg (Real.log_nonneg h1le) hlog2.le
  have hpow_exp : ∀ k : ℕ, (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := fun k ↦ by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hk_le : (k : ℝ) ≤ Real.log (B / a) / Real.log 2 := by
      have hk1 : k ≤ ⌊Real.log (B / a) / Real.log 2⌋₊ := Nat.lt_succ_iff.mp hk
      exact (Nat.cast_le.mpr hk1).trans (Nat.floor_le hlog_nn)
    refine ⟨?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    · have h2 : (2 : ℝ) ^ k ≤ B / a := by
        rw [hpow_exp, ← Real.exp_log (div_pos (lt_of_lt_of_le ha haB) ha)]
        apply Real.exp_le_exp.mpr
        exact (le_div_iff₀ hlog2).mp hk_le
      exact (le_div_iff₀ ha).mp h2
  · intro t hat htB
    have h1t : 1 ≤ t / a := (one_le_div ha).mpr hat
    have ht_nn : 0 ≤ Real.log (t / a) / Real.log 2 :=
      div_nonneg (Real.log_nonneg h1t) hlog2.le
    set k : ℕ := ⌊Real.log (t / a) / Real.log 2⌋₊
    have hk_lt : k < N := by
      have hlog_le : Real.log (t / a) / Real.log 2 ≤ Real.log (B / a) / Real.log 2 :=
        div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (lt_of_lt_of_le ha hat) ha) (div_le_div_of_nonneg_right htB ha.le))
          hlog2.le
      exact Nat.lt_succ_of_le (Nat.floor_mono hlog_le)
    refine ⟨k, hk_lt, ?_, ?_⟩
    · have h2k : (2 : ℝ) ^ k ≤ t / a := by
        rw [hpow_exp, ← Real.exp_log (div_pos (lt_of_lt_of_le ha hat) ha)]
        apply Real.exp_le_exp.mpr
        exact (le_div_iff₀ hlog2).mp (Nat.floor_le ht_nn)
      exact (le_div_iff₀ ha).mp h2k
    · have h2k1 : t / a ≤ (2 : ℝ) ^ (k + 1) := by
        rw [hpow_exp, ← Real.exp_log (div_pos (lt_of_lt_of_le ha hat) ha)]
        apply Real.exp_le_exp.mpr
        have hlt : Real.log (t / a) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hle : Real.log (t / a) / Real.log 2 ≤ ((k + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact (div_le_iff₀ hlog2).mp hle
      have h2' : t ≤ (2 : ℝ) ^ (k + 1) * a := (div_le_iff₀ ha).mp h2k1
      have h2'' : (2 : ℝ) ^ (k + 1) * a = 2 * ((2 : ℝ) ^ k * a) := by
        rw [pow_succ]; ring
      linarith
  · push_cast [N]
    linarith [Nat.floor_le hlog_nn]

/-! ### Coordinates, norms, `quot`, `PA`, `slope`, `tailC`, and `qdir` -/

private noncomputable def qdir (w w' : E 2) : E 1 :=
  WithLp.toLp 2 fun _ ↦ (w 1 - w' 1) / (w 0 - w' 0)

private lemma abs_coord_le_norm_E {n : ℕ} (x : E n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : |x i| ^ 2 ≤ ∑ j : Fin n, ‖x j‖ ^ 2 := by
    have h2 : ‖x i‖ ^ 2 ≤ ∑ j : Fin n, ‖x j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs] using h2
  calc |x i| = √(|x i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ √(∑ j : Fin n, ‖x j‖ ^ 2) := Real.sqrt_le_sqrt h1

private lemma norm_E_le_of_coord {n : ℕ} (x : E n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : Fin n, |x i| ≤ M) : ‖x‖ ≤ √(n : ℝ) * M := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i : Fin n, ‖x i‖ ^ 2)
      ≤ √(∑ _i : Fin n, M ^ 2) := by
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        nlinarith [h i, abs_nonneg (x i)]
    _ = √((n : ℝ) * M ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = √(n : ℝ) * M := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM]

private lemma PA_apply {k n : ℕ} (A : Mat k n) (z : Z k n) (i : Fin n) :
    (PA A z) i = z.2 i - ∑ j, A i j * z.1 j := by
  induction k with
  | zero =>
    have hz : z.1 = 0 := Subsingleton.elim _ _
    simp [PA, hz]
  | succ k ih =>
    have hq := PA_quot (0 : E k) (slope A 0) (tailC A) z
    rw [joinA_slope] at hq
    rw [← hq, ih (tailC A) (quot (0 : E k) (slope A 0) z), Fin.sum_univ_succ]
    simp [quot, slope, tailC, smul_eq_mul]
    ring

private lemma PA_sub {k n : ℕ} (A : Mat k n) (z₁ z₂ : Z k n) :
    PA A (z₁ - z₂) = PA A z₁ - PA A z₂ := by
  ext i
  simp only [PA_apply, PiLp.sub_apply, Prod.fst_sub, Prod.snd_sub, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma quot_sub {l m : ℕ} (w : E l) (v : E m) (x y : Z (l + 1) m) :
    quot w v (y - x) = quot w v y - quot w v x := by
  ext i
  · simp [quot]; ring
  · simp [quot]; ring

private lemma tailC_joinA {l m : ℕ} (w : E l) (v : E m) (B : Mat l m) :
    tailC (joinA w v B) = B := by
  ext i j
  simp [tailC, joinA]

private lemma tailC_mem_box {l m : ℕ} {A : Mat (l + 1) m} (hA : A ∈ box (l + 1) m 1) :
    tailC A ∈ box l m 1 := fun i j ↦ by
  simpa [tailC] using hA i j.succ

private lemma joinA_mem_box_right {l m : ℕ} {w : E l} {v : E m} {B : Mat l m}
    (h : joinA w v B ∈ box (l + 1) m 1) : B ∈ box l m 1 := fun i j ↦ by
  simpa [joinA] using h i j.succ

private lemma slope_eq_add_smul_tailC (A : Mat 3 2) (w w' : E 2) (hne : w 0 - w' 0 ≠ 0) :
    slope A w' = slope A w + (w' 0 - w 0) • slope (tailC A) (qdir w w') := by
  ext i
  simp only [slope, tailC, qdir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  change A i 0 + (A i 1 * w' 0 + A i 2 * w' 1) =
    A i 0 + (A i 1 * w 0 + A i 2 * w 1) +
    (w' 0 - w 0) * (A i 1 + A i 2 * ((w 1 - w' 1) / (w 0 - w' 0)))
  field_simp [hne]
  ring

private lemma norm_PA_le_of_quot {A : Mat 3 2} {w : E 2} {d : Z 3 2} {h : ℝ}
    (hA : A ∈ box 3 2 1) (hh : 0 ≤ h) (hq : ‖quot w (slope A w) d‖ ≤ 4 * h) :
    ‖PA A d‖ ≤ 20 * h := by
  have hPA : PA A d = PA (tailC A) (quot w (slope A w) d) := by
    rw [PA_quot, joinA_slope]
  rw [hPA]
  set u := quot w (slope A w) d
  have hB : tailC A ∈ box 2 2 1 := tailC_mem_box hA
  have hcoord : ∀ i : Fin 2, |PA (tailC A) u i| ≤ 12 * h := fun i ↦ by
    rw [PA_apply, Fin.sum_univ_two]
    have h1 : |u.2 i| ≤ 4 * h :=
      (abs_coord_le_norm_E u.2 i).trans ((le_max_right _ _).trans (by simpa [Prod.norm_def] using hq))
    have h2 : |u.1 0| ≤ 4 * h :=
      (abs_coord_le_norm_E u.1 0).trans ((le_max_left _ _).trans (by simpa [Prod.norm_def] using hq))
    have h3 : |u.1 1| ≤ 4 * h :=
      (abs_coord_le_norm_E u.1 1).trans ((le_max_left _ _).trans (by simpa [Prod.norm_def] using hq))
    have hb0 : |tailC A i 0| ≤ 1 := hB i 0
    have hb1 : |tailC A i 1| ≤ 1 := hB i 1
    have ht1 : |tailC A i 0 * u.1 0| ≤ 4 * h := by
      rw [abs_mul]; nlinarith [abs_nonneg (tailC A i 0), abs_nonneg (u.1 0)]
    have ht2 : |tailC A i 1 * u.1 1| ≤ 4 * h := by
      rw [abs_mul]; nlinarith [abs_nonneg (tailC A i 1), abs_nonneg (u.1 1)]
    have habs : |u.2 i - (tailC A i 0 * u.1 0 + tailC A i 1 * u.1 1)| ≤
        |u.2 i| + |tailC A i 0 * u.1 0| + |tailC A i 1 * u.1 1| := by
      linarith [abs_sub (u.2 i) (tailC A i 0 * u.1 0 + tailC A i 1 * u.1 1),
        abs_add_le (tailC A i 0 * u.1 0) (tailC A i 1 * u.1 1)]
    linarith
  have hsqrt2 : √(2 : ℝ) ≤ 5 / 3 := by
    have hsq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  calc ‖PA (tailC A) u‖ ≤ √(2 : ℝ) * (12 * h) := norm_E_le_of_coord _ (by linarith) hcoord
    _ ≤ (5 / 3) * (12 * h) := mul_le_mul_of_nonneg_right hsqrt2 (by linarith)
    _ = 20 * h := by ring

private lemma w_in_square_of_quot {A : Mat 3 2} {w : E 2} {d : Z 3 2} {h ρ : ℝ}
    (hh : 0 < h) (hρ : 0 < ρ) (h32 : 32 * h ≤ ρ) (hA : A ∈ box 3 2 1) (hw : w ∈ wbox 2)
    (hd : ρ ≤ ‖d‖) (hq : ‖quot w (slope A w) d‖ ≤ 4 * h) :
    ρ / 8 ≤ |d.1 0| ∧ |w 0 - d.1 1 / d.1 0| ≤ 32 * h / ρ ∧ |w 1 - d.1 2 / d.1 0| ≤ 32 * h / ρ := by
  have hq1 : ‖(quot w (slope A w) d).1‖ ≤ 4 * h :=
    (le_max_left _ _).trans (by simpa [Prod.norm_def] using hq)
  have hq2 : ‖(quot w (slope A w) d).2‖ ≤ 4 * h :=
    (le_max_right _ _).trans (by simpa [Prod.norm_def] using hq)
  have h1_c0 : |d.1 1 - d.1 0 * w 0| ≤ 4 * h := by
    simpa [quot] using (abs_coord_le_norm_E (quot w (slope A w) d).1 0).trans hq1
  have h1_c1 : |d.1 2 - d.1 0 * w 1| ≤ 4 * h := by
    simpa [quot] using (abs_coord_le_norm_E (quot w (slope A w) d).1 1).trans hq1
  have hw0 : |w 0| ≤ 1 := hw 0
  have hw1 : |w 1| ≤ 1 := hw 1
  have hd1_coord : ∀ j : Fin 3, |d.1 j| ≤ |d.1 0| + 4 * h := fun j ↦ by
    fin_cases j
    · change |d.1 0| ≤ |d.1 0| + 4 * h
      linarith
    · change |d.1 1| ≤ |d.1 0| + 4 * h
      have : |d.1 0 * w 0| ≤ |d.1 0| := by
        rw [abs_mul]; nlinarith [abs_nonneg (d.1 0), abs_nonneg (w 0)]
      have htri := abs_sub_abs_le_abs_sub (d.1 1) (d.1 0 * w 0)
      linarith
    · change |d.1 2| ≤ |d.1 0| + 4 * h
      have : |d.1 0 * w 1| ≤ |d.1 0| := by
        rw [abs_mul]; nlinarith [abs_nonneg (d.1 0), abs_nonneg (w 1)]
      have htri := abs_sub_abs_le_abs_sub (d.1 2) (d.1 0 * w 1)
      linarith
  have hv_coord : ∀ i : Fin 2, |slope A w i| ≤ 3 := fun i ↦ by
    simp only [slope, Fin.sum_univ_two]
    change |A i 0 + (A i 1 * w 0 + A i 2 * w 1)| ≤ 3
    have ha0 : |A i 0| ≤ 1 := hA i 0
    have ha1 : |A i 1 * w 0| ≤ 1 := by
      rw [abs_mul]; nlinarith [hA i 1, abs_nonneg (A i 1), abs_nonneg (w 0)]
    have ha2 : |A i 2 * w 1| ≤ 1 := by
      rw [abs_mul]; nlinarith [hA i 2, abs_nonneg (A i 2), abs_nonneg (w 1)]
    linarith [abs_add_le (A i 0) (A i 1 * w 0 + A i 2 * w 1), abs_add_le (A i 1 * w 0) (A i 2 * w 1)]
  have hd2_coord : ∀ i : Fin 2, |d.2 i| ≤ 3 * |d.1 0| + 4 * h := fun i ↦ by
    have hc : |d.2 i - d.1 0 * slope A w i| ≤ 4 * h := by
      simpa [quot] using (abs_coord_le_norm_E (quot w (slope A w) d).2 i).trans hq2
    have hm : |d.1 0 * slope A w i| ≤ 3 * |d.1 0| := by
      rw [abs_mul]; nlinarith [hv_coord i, abs_nonneg (d.1 0)]
    linarith [abs_sub_abs_le_abs_sub (d.2 i) (d.1 0 * slope A w i)]
  have hsqrt3 : √(3 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hsqrt2 : √(2 : ℝ) ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hd1_norm : ‖d.1‖ ≤ 2 * |d.1 0| + 8 * h := by
    have hnn : 0 ≤ |d.1 0| + 4 * h := by positivity
    calc ‖d.1‖ ≤ √(3 : ℝ) * (|d.1 0| + 4 * h) := norm_E_le_of_coord d.1 hnn hd1_coord
      _ ≤ 2 * (|d.1 0| + 4 * h) := mul_le_mul_of_nonneg_right hsqrt3 hnn
      _ = 2 * |d.1 0| + 8 * h := by ring
  have hd2_norm : ‖d.2‖ ≤ 5 * |d.1 0| + 6 * h := by
    have hnn : 0 ≤ 3 * |d.1 0| + 4 * h := by positivity
    calc ‖d.2‖ ≤ √(2 : ℝ) * (3 * |d.1 0| + 4 * h) := norm_E_le_of_coord d.2 hnn hd2_coord
      _ ≤ (3 / 2) * (3 * |d.1 0| + 4 * h) := mul_le_mul_of_nonneg_right hsqrt2 hnn
      _ ≤ 5 * |d.1 0| + 6 * h := by linarith [abs_nonneg (d.1 0)]
  have hd_le : ‖d‖ ≤ 5 * |d.1 0| + 8 * h := by
    rw [Prod.norm_def]
    exact max_le (by linarith [abs_nonneg (d.1 0)]) (by linarith)
  have hd0 : ρ / 8 ≤ |d.1 0| := by linarith
  have hd0_pos : 0 < |d.1 0| := lt_of_lt_of_le (by positivity) hd0
  have hd0_ne : d.1 0 ≠ 0 := abs_pos.mp hd0_pos
  refine ⟨hd0, ?_, ?_⟩
  · have heq : |w 0 - d.1 1 / d.1 0| = |d.1 1 - d.1 0 * w 0| / |d.1 0| := by
      have h1 : w 0 - d.1 1 / d.1 0 = -(d.1 1 - d.1 0 * w 0) / d.1 0 := by
        field_simp [hd0_ne]; ring
      rw [h1, abs_div, abs_neg]
    rw [heq]
    calc |d.1 1 - d.1 0 * w 0| / |d.1 0|
        ≤ (4 * h) / (ρ / 8) := div_le_div₀ (by positivity) h1_c0 (by positivity) hd0
      _ = 32 * h / ρ := by ring
  · have heq : |w 1 - d.1 2 / d.1 0| = |d.1 2 - d.1 0 * w 1| / |d.1 0| := by
      have h1 : w 1 - d.1 2 / d.1 0 = -(d.1 2 - d.1 0 * w 1) / d.1 0 := by
        field_simp [hd0_ne]; ring
      rw [h1, abs_div, abs_neg]
    rw [heq]
    calc |d.1 2 - d.1 0 * w 1| / |d.1 0|
        ≤ (4 * h) / (ρ / 8) := div_le_div₀ (by positivity) h1_c1 (by positivity) hd0
      _ = 32 * h / ρ := by ring

/-! ### Measurability and basic measure properties -/

private lemma measurable_E_apply {n : ℕ} (i : Fin n) : Measurable (β := ℝ) fun x : E n ↦ x i :=
  (by fun_prop : Continuous fun x : E n ↦ x i).measurable

private lemma measurable_mat_apply {l m : ℕ} (i : Fin m) (j : Fin l) :
    Measurable fun A : Mat l m ↦ A i j := by
  change Measurable fun A : Fin m → Fin l → ℝ ↦ A i j
  exact (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_tailC {l m : ℕ} : Measurable (tailC : Mat (l + 1) m → Mat l m) := by
  change Measurable fun A : Mat (l + 1) m ↦ (fun i : Fin m ↦ fun j : Fin l ↦ A i j.succ)
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_mat_apply i j.succ

private lemma measurable_slope {l m : ℕ} :
    Measurable fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  refine ((measurable_mat_apply i 0).comp measurable_fst).add ?_
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact ((measurable_mat_apply i j.succ).comp measurable_fst).mul
    ((measurable_E_apply j).comp measurable_snd)

private lemma measurable_qdir : Measurable fun p : E 2 × E 2 ↦ qdir p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ ?_)
  exact (((measurable_E_apply 1).comp measurable_fst).sub
    ((measurable_E_apply 1).comp measurable_snd)).div
    (((measurable_E_apply 0).comp measurable_fst).sub
      ((measurable_E_apply 0).comp measurable_snd))

private lemma measurableSet_wbox (l : ℕ) : MeasurableSet (wbox l) := by
  have heq : wbox l = ⋂ i : Fin l, (fun w : E l ↦ |w i|) ⁻¹' Set.Iic 1 := by
    ext w; simp [wbox]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_E_apply i))

private lemma measurableSet_box (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) := by
  have heq : box k m b = ⋂ i : Fin m, ⋂ j : Fin k, (fun A : Mat k m ↦ |A i j|) ⁻¹' Set.Iic b := by
    ext A; simp [box]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_mat_apply i j))

private lemma measurable_fib1 (g : Mat 3 2 → ℝ) (hg : Measurable g) :
    Measurable fun p : E 2 × E 2 ↦ fib1 g p.1 p.2 := by
  have h : StronglyMeasurable
      (Function.uncurry fun (p : E 2 × E 2) (B : Mat 2 2) ↦ g (joinA p.1 p.2 B)) :=
    (hg.comp measurable_joinA).stronglyMeasurable
  exact h.integral_prod_right.measurable

private lemma measurable_fib2 (g : Mat 3 2 → ℝ) (hg : Measurable g) :
    Measurable fun p : (E 2 × E 2) × (E 1 × E 2) ↦ fib2 g p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hinner : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      joinA p.1.1.1 p.1.1.2 (joinA p.1.2.1 p.1.2.2 p.2) :=
    measurable_joinA.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_joinA.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have h : StronglyMeasurable
      (Function.uncurry fun (p : (E 2 × E 2) × (E 1 × E 2)) (c : Mat 1 2) ↦
        g (joinA p.1.1 p.1.2 (joinA p.2.1 p.2.2 c))) :=
    (hg.comp hinner).stronglyMeasurable
  exact h.integral_prod_right.measurable

private lemma volume_box_one (k m : ℕ) :
    (volume : Measure (Mat k m)) (box k m 1) = (2 : ℝ≥0∞) ^ (k * m) := by
  have hbox : (box k m 1 : Set (Fin m → Fin k → ℝ)) =
      Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1 := by
    ext A
    change (∀ i j, |A i j| ≤ 1) ↔ _
    simp only [abs_le]
    exact ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i trivial j trivial⟩
  have hI : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc]; norm_num
  change (volume : Measure (Fin m → Fin k → ℝ)) (box k m 1) = _
  rw [hbox, volume_pi_pi]
  simp only [volume_pi_pi, hI, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private lemma ofReal_fib1 {g : Mat 3 2 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ A, 0 ≤ g A)
    (hg_le : ∀ A, g A ≤ 1) (hg_chart : ∀ A, A ∉ box 3 2 1 → g A = 0) (w v : E 2) :
    ENNReal.ofReal (fib1 g w v) = ∫⁻ B : Mat 2 2, ENNReal.ofReal (g (joinA w v B)) := by
  have hmeas : Measurable fun B : Mat 2 2 ↦ g (joinA w v B) :=
    hg_meas.comp (measurable_joinA.comp
      ((measurable_const : Measurable fun _ : Mat 2 2 ↦ (w, v)).prodMk measurable_id))
  have hsupp : ∀ B : Mat 2 2, B ∉ box 2 2 1 → g (joinA w v B) = 0 := fun B hB ↦
    hg_chart _ fun hmem ↦ hB (joinA_mem_box_right hmem)
  have hfin : (volume : Measure (Mat 2 2)) (box 2 2 1) < ⊤ := by
    rw [volume_box_one]; norm_num
  haveI : IsFiniteMeasure ((volume : Measure (Mat 2 2)).restrict (box 2 2 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hint_on : IntegrableOn (fun B : Mat 2 2 ↦ g (joinA w v B)) (box 2 2 1) volume :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun B ↦ by
        rw [Real.norm_of_nonneg (hg_nn _)]
        exact hg_le _)
  have hint_ind : Integrable ((box 2 2 1).indicator fun B : Mat 2 2 ↦ g (joinA w v B)) volume :=
    hint_on.integrable_indicator (measurableSet_box 2 2 1)
  have heq : (box 2 2 1).indicator (fun B : Mat 2 2 ↦ g (joinA w v B)) =
      fun B : Mat 2 2 ↦ g (joinA w v B) := by
    funext B; by_cases hB : B ∈ box 2 2 1 <;> simp [hB, hsupp]
  rw [heq] at hint_ind
  exact ofReal_integral_eq_lintegral_ofReal hint_ind (Filter.Eventually.of_forall fun B ↦ hg_nn _)

private lemma ofReal_fib2 {g : Mat 3 2 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ A, 0 ≤ g A)
    (hg_le : ∀ A, g A ≤ 1) (hg_chart : ∀ A, A ∉ box 3 2 1 → g A = 0)
    (w v : E 2) (q : E 1) (v' : E 2) :
    ENNReal.ofReal (fib2 g w v q v') =
      ∫⁻ c : Mat 1 2, ENNReal.ofReal (g (joinA w v (joinA q v' c))) := by
  have hmeas : Measurable fun c : Mat 1 2 ↦ g (joinA w v (joinA q v' c)) :=
    hg_meas.comp (measurable_joinA.comp
      ((measurable_const : Measurable fun _ : Mat 1 2 ↦ (w, v)).prodMk
        (measurable_joinA.comp
          ((measurable_const : Measurable fun _ : Mat 1 2 ↦ (q, v')).prodMk measurable_id))))
  have hsupp : ∀ c : Mat 1 2, c ∉ box 1 2 1 → g (joinA w v (joinA q v' c)) = 0 := fun c hc ↦
    hg_chart _ fun hmem ↦ hc (joinA_mem_box_right (joinA_mem_box_right hmem))
  have hfin : (volume : Measure (Mat 1 2)) (box 1 2 1) < ⊤ := by
    rw [volume_box_one]; norm_num
  haveI : IsFiniteMeasure ((volume : Measure (Mat 1 2)).restrict (box 1 2 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hint_on : IntegrableOn (fun c : Mat 1 2 ↦ g (joinA w v (joinA q v' c))) (box 1 2 1) volume :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun c ↦ by
        rw [Real.norm_of_nonneg (hg_nn _)]
        exact hg_le _)
  have hint_ind :
      Integrable ((box 1 2 1).indicator fun c : Mat 1 2 ↦ g (joinA w v (joinA q v' c))) volume :=
    hint_on.integrable_indicator (measurableSet_box 1 2 1)
  have heq : (box 1 2 1).indicator (fun c : Mat 1 2 ↦ g (joinA w v (joinA q v' c))) =
      fun c : Mat 1 2 ↦ g (joinA w v (joinA q v' c)) := by
    funext c; by_cases hc : c ∈ box 1 2 1 <;> simp [hc, hsupp]
  rw [heq] at hint_ind
  exact ofReal_integral_eq_lintegral_ofReal hint_ind (Filter.Eventually.of_forall fun c ↦ hg_nn _)

/-! ### Measure-preserving coordinate primitives on `E 1`, `E 2`, and `ℝ` -/

private lemma mp_E1 :
    MeasurePreserving (fun q : E 1 ↦ q 0) (volume : Measure (E 1)) (volume : Measure ℝ) := by
  convert (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1)) using 1
  funext q
  simp [Subsingleton.elim (default : Fin 1) 0]

private lemma mp_E2 :
    MeasurePreserving (fun w : E 2 ↦ (w 0, w 1)) (volume : Measure (E 2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  convert (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2)) using 1
  funext w
  simp

private lemma lintegral_real_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ x : ℝ, f (b + a * x) = ENNReal.ofReal |a|⁻¹ * ∫⁻ t : ℝ, f t := by
  have hmul_meas : Measurable fun x : ℝ ↦ a * x :=
    (by fun_prop : Continuous fun x : ℝ ↦ a * x).measurable
  have hmap : (volume : Measure ℝ) =
      ENNReal.ofReal |a| • (volume : Measure ℝ).map (fun x : ℝ ↦ a * x) := by
    apply Measure.ext_of_Ioc
    intro c d hcd
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply hmul_meas measurableSet_Ioc, Real.volume_Ioc]
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hpre : (fun x : ℝ ↦ a * x) ⁻¹' Ioc c d = Ico (d / a) (c / a) := by
        ext x
        simp only [mem_preimage, mem_Ioc, mem_Ico]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by nlinarith [mul_div_cancel₀ d ha], by nlinarith [mul_div_cancel₀ c ha]⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by nlinarith [mul_div_cancel₀ c ha], by nlinarith [mul_div_cancel₀ d ha]⟩
      rw [hpre, Real.volume_Ico, ← ENNReal.ofReal_mul (abs_nonneg a), abs_of_neg hneg]
      congr 1
      field_simp [ha]
      ring
    · have hpre : (fun x : ℝ ↦ a * x) ⁻¹' Ioc c d = Ioc (c / a) (d / a) := by
        ext x
        simp only [mem_preimage, mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by nlinarith [mul_div_cancel₀ c ha], by nlinarith [mul_div_cancel₀ d ha]⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by nlinarith [mul_div_cancel₀ c ha], by nlinarith [mul_div_cancel₀ d ha]⟩
      rw [hpre, Real.volume_Ioc, ← ENNReal.ofReal_mul (abs_nonneg a), abs_of_pos hpos]
      congr 1
      field_simp [ha]
  set g : ℝ → ℝ≥0∞ := fun t ↦ f (b + t)
  have hg : Measurable g := hf.comp (by fun_prop : Continuous fun t : ℝ ↦ b + t).measurable
  have hscale : ∫⁻ t : ℝ, g t = ENNReal.ofReal |a| * ∫⁻ x : ℝ, g (a * x) := by
    calc ∫⁻ t : ℝ, g t ∂(volume : Measure ℝ)
        = ∫⁻ t : ℝ, g t ∂(ENNReal.ofReal |a| • (volume : Measure ℝ).map (fun x : ℝ ↦ a * x)) := by
            rw [← hmap]
      _ = ENNReal.ofReal |a| * ∫⁻ t : ℝ, g t ∂((volume : Measure ℝ).map (fun x : ℝ ↦ a * x)) := by
            simp only [lintegral_smul_measure, smul_eq_mul]
      _ = ENNReal.ofReal |a| * ∫⁻ x : ℝ, g (a * x) := by
            rw [lintegral_map hg hmul_meas]
  have hgt : ∫⁻ t : ℝ, g t = ∫⁻ t : ℝ, f t := lintegral_add_left_eq_self f b
  rw [hgt] at hscale
  calc ∫⁻ x : ℝ, f (b + a * x)
      = 1 * ∫⁻ x : ℝ, g (a * x) := (one_mul _).symm
    _ = (ENNReal.ofReal |a|⁻¹ * ENNReal.ofReal |a|) * ∫⁻ x : ℝ, g (a * x) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg a)),
            inv_mul_cancel₀ (abs_ne_zero.mpr ha), ENNReal.ofReal_one]
    _ = ENNReal.ofReal |a|⁻¹ * (ENNReal.ofReal |a| * ∫⁻ x : ℝ, g (a * x)) := mul_assoc _ _ _
    _ = ENNReal.ofReal |a|⁻¹ * ∫⁻ t : ℝ, f t := by rw [← hscale]

private noncomputable def toE1 (t : ℝ) : E 1 := WithLp.toLp 2 fun _ ↦ t

private noncomputable def toE2 (p : ℝ × ℝ) : E 2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then p.1 else p.2

private lemma toE1_coord (q : E 1) : toE1 (q 0) = q := by
  ext i; fin_cases i; simp [toE1]

private lemma toE2_coord (w : E 2) : toE2 (w 0, w 1) = w := by
  ext i; fin_cases i <;> simp [toE2]

private lemma measurable_toE1 : Measurable toE1 :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)

private lemma measurable_toE2 : Measurable toE2 :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd)

private lemma volume_wbox_one : (volume : Measure (E 1)) (wbox 1) = 2 := by
  have heq : wbox 1 = (fun q : E 1 ↦ q 0) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext q; simp [wbox, Fin.forall_fin_one, abs_le]
  rw [heq, mp_E1.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  norm_num

private lemma volume_wbox_two : (volume : Measure (E 2)) (wbox 2) = 4 := by
  have heq : wbox 2 = (fun w : E 2 ↦ (w 0, w 1)) ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
    ext w; simp only [wbox, mem_setOf_eq, mem_preimage, mem_prod, mem_Icc, Fin.forall_fin_two, abs_le]
  rw [heq, mp_E2.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc]
  norm_num

private lemma volume_square_E2 (a₀ a₁ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (E 2)) {w : E 2 | |w 0 - a₀| ≤ r ∧ |w 1 - a₁| ≤ r} =
      ENNReal.ofReal ((2 * r) ^ 2) := by
  have heq : {w : E 2 | |w 0 - a₀| ≤ r ∧ |w 1 - a₁| ≤ r} =
      (fun w : E 2 ↦ (w 0, w 1)) ⁻¹' (Set.Icc (a₀ - r) (a₀ + r) ×ˢ Set.Icc (a₁ - r) (a₁ + r)) := by
    ext w
    simp only [mem_setOf_eq, mem_preimage, mem_prod, mem_Icc, abs_sub_le_iff]
    constructor <;> intro h <;> constructor <;> constructor <;> linarith
  rw [heq, mp_E2.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have h1 : a₀ + r - (a₀ - r) = 2 * r := by ring
  have h2 : a₁ + r - (a₁ - r) = 2 * r := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul (by linarith), ← sq]

private lemma lintegral_E2_eq {g : E 2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w : E 2, g w = ∫⁻ x : ℝ, ∫⁻ y : ℝ, g (toE2 (x, y)) := by
  have hmeas_c : Measurable fun w : E 2 ↦ (w 0, w 1) :=
    (measurable_E_apply 0).prodMk (measurable_E_apply 1)
  have hg' : Measurable fun p : ℝ × ℝ ↦ g (toE2 p) := hg.comp measurable_toE2
  have h1 : ∫⁻ w : E 2, g w = ∫⁻ w : E 2, g (toE2 (w 0, w 1)) :=
    lintegral_congr fun w ↦ by rw [toE2_coord]
  rw [h1, ← lintegral_map hg' hmeas_c, mp_E2.map_eq, lintegral_prod _ hg'.aemeasurable]

private lemma lintegral_E1_eq {g : E 1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q : E 1, g q = ∫⁻ t : ℝ, g (toE1 t) := by
  have hg' : Measurable fun t : ℝ ↦ g (toE1 t) := hg.comp measurable_toE1
  have h1 : ∫⁻ q : E 1, g q = ∫⁻ q : E 1, g (toE1 (q 0)) :=
    lintegral_congr fun q ↦ by rw [toE1_coord]
  rw [h1, ← lintegral_map hg' (measurable_E_apply 0), mp_E1.map_eq]

private lemma lintegral_E2_affine (v : E 2) {a : ℝ} (ha : a ≠ 0) {g : E 2 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ v' : E 2, g (v + a • v') = ENNReal.ofReal (|a|⁻¹ ^ 2) * ∫⁻ v'' : E 2, g v'' := by
  have hg_aff : Measurable fun v' : E 2 ↦ g (v + a • v') :=
    hg.comp (by fun_prop : Continuous fun v' : E 2 ↦ v + a • v').measurable
  rw [lintegral_E2_eq hg_aff, lintegral_E2_eq hg]
  have hpt : ∀ x y : ℝ, v + a • toE2 (x, y) = toE2 (v 0 + a * x, v 1 + a * y) := fun x y ↦ by
    ext i; fin_cases i <;> simp [toE2]
  simp_rw [hpt]
  have hstep1 : ∀ x : ℝ,
      ∫⁻ y : ℝ, g (toE2 (v 0 + a * x, v 1 + a * y)) =
        ENNReal.ofReal |a|⁻¹ * ∫⁻ y' : ℝ, g (toE2 (v 0 + a * x, y')) := fun x ↦ by
    have hf : Measurable fun y' : ℝ ↦ g (toE2 (v 0 + a * x, y')) :=
      hg.comp (measurable_toE2.comp
        ((measurable_const : Measurable fun _ : ℝ ↦ v 0 + a * x).prodMk measurable_id))
    exact lintegral_real_affine ha (v 1) _ hf
  simp_rw [hstep1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have houter : Measurable fun x' : ℝ ↦ ∫⁻ y' : ℝ, g (toE2 (x', y')) :=
    (hg.comp measurable_toE2).lintegral_prod_right'
  rw [lintegral_real_affine ha (v 0) _ houter, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← sq]

private lemma lintegral_E2_qdir_bound {w : E 2} (hw : w ∈ wbox 2) {g : E 1 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ w' in wbox 2,
      {w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator (fun w' ↦ g (qdir w w')) w' ≤
      4 * ∫⁻ q in wbox 1, g q := by
  have hne_meas : MeasurableSet {w' : E 2 | w 0 ≠ w' 0} := by
    have heq : {w' : E 2 | w 0 ≠ w' 0} = (fun w' : E 2 ↦ w' 0) ⁻¹' ({w 0}ᶜ) := by
      ext w'; simp [eq_comm]
    rw [heq]
    exact (measurableSet_singleton (w 0)).compl.preimage (measurable_E_apply 0)
  have hS : MeasurableSet {w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|} :=
    hne_meas.inter
      (measurableSet_le
        (continuous_abs.measurable.comp (measurable_const.sub (measurable_E_apply 1)))
        (continuous_abs.measurable.comp (measurable_const.sub (measurable_E_apply 0))))
  have hfg : Measurable fun w' : E 2 ↦
      (wbox 2).indicator
        ({w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator (fun w' ↦ g (qdir w w')))
        w' :=
    ((hg.comp (measurable_qdir.comp
      ((measurable_const : Measurable fun _ : E 2 ↦ w).prodMk measurable_id))).indicator hS).indicator
      (measurableSet_wbox 2)
  rw [← lintegral_indicator (measurableSet_wbox 2), lintegral_E2_eq hfg]
  have hrhs : ∫⁻ q in wbox 1, g q = ∫⁻ t in Set.Icc (-1 : ℝ) 1, g (toE1 t) := by
    rw [← lintegral_indicator (measurableSet_wbox 1),
      lintegral_E1_eq (hg.indicator (measurableSet_wbox 1)),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun t ↦ ?_
    have hmem : toE1 t ∈ wbox 1 ↔ t ∈ Set.Icc (-1 : ℝ) 1 := by
      simp [wbox, toE1, Fin.forall_fin_one, abs_le]
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht, hmem]
  rw [hrhs]
  have hinner : ∀ u₀ : ℝ,
      ∫⁻ u₁ : ℝ, (wbox 2).indicator
        ({w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator (fun w' ↦ g (qdir w w')))
        (toE2 (u₀, u₁)) ≤
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ 2 * ∫⁻ t in Set.Icc (-1 : ℝ) 1, g (toE1 t)) u₀ := by
    intro u₀
    by_cases hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1
    · simp only [Set.indicator_of_mem hu₀]
      by_cases hne : w 0 = u₀
      · have hzero : ∀ u₁ : ℝ, (wbox 2).indicator
            ({w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator
              (fun w' ↦ g (qdir w w'))) (toE2 (u₀, u₁)) = 0 := fun u₁ ↦ by
          have : ¬ (w 0 ≠ toE2 (u₀, u₁) 0 ∧ |w 1 - toE2 (u₀, u₁) 1| ≤ |w 0 - toE2 (u₀, u₁) 0|) := by
            simp [toE2, hne]
          by_cases hm : toE2 (u₀, u₁) ∈ wbox 2 <;> simp [hm, this]
        simp [hzero]
      · set d : ℝ := w 0 - u₀
        have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
        have hd_le : |d| ≤ 2 := by
          have hw0 : |w 0| ≤ 1 := hw 0
          have hu0_abs : |u₀| ≤ 1 := abs_le.mpr hu₀
          linarith [abs_sub (w 0) u₀]
        have hf_meas : Measurable ((Set.Icc (-1 : ℝ) 1).indicator fun t ↦ g (toE1 t)) :=
          (hg.comp measurable_toE1).indicator measurableSet_Icc
        have hpt : ∀ u₁ : ℝ,
            (wbox 2).indicator
              ({w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator
                (fun w' ↦ g (qdir w w'))) (toE2 (u₀, u₁)) ≤
              (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ g (toE1 t)) (w 1 / d + (-d⁻¹) * u₁) := by
          intro u₁
          by_cases hmem : toE2 (u₀, u₁) ∈ wbox 2 ∧
              (w 0 ≠ toE2 (u₀, u₁) 0 ∧ |w 1 - toE2 (u₀, u₁) 1| ≤ |w 0 - toE2 (u₀, u₁) 0|)
          · have hq_eq : qdir w (toE2 (u₀, u₁)) = toE1 (w 1 / d + (-d⁻¹) * u₁) := by
              ext i; fin_cases i
              simp only [qdir, toE1, toE2, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
              change (w 1 - u₁) / d = w 1 / d + (-d⁻¹) * u₁
              field_simp [hd_ne]; ring
            have hmem_Icc : w 1 / d + (-d⁻¹) * u₁ ∈ Set.Icc (-1 : ℝ) 1 := by
              have hval : w 1 / d + (-d⁻¹) * u₁ = (w 1 - u₁) / d := by
                field_simp [hd_ne]; ring
              rw [hval, mem_Icc, ← abs_le, abs_div]
              have hle : |w 1 - u₁| ≤ |d| := by simpa [toE2, d] using hmem.2.2
              exact (div_le_one (abs_pos.mpr hd_ne)).mpr hle
            have hmem2 : toE2 (u₀, u₁) ∈
                {w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|} := hmem.2
            simp only [Set.indicator_of_mem hmem.1, Set.indicator_of_mem hmem2,
              Set.indicator_of_mem hmem_Icc, hq_eq, le_refl]
          · by_cases h1 : toE2 (u₀, u₁) ∈ wbox 2
            · have h2 : ¬ (w 0 ≠ toE2 (u₀, u₁) 0 ∧
                  |w 1 - toE2 (u₀, u₁) 1| ≤ |w 0 - toE2 (u₀, u₁) 0|) :=
                fun h2 ↦ hmem ⟨h1, h2⟩
              simp [h1, h2]
            · simp [h1]
        have ha_ne : -d⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hd_ne)
        calc ∫⁻ u₁ : ℝ, (wbox 2).indicator
              ({w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator
                (fun w' ↦ g (qdir w w'))) (toE2 (u₀, u₁))
            ≤ ∫⁻ u₁ : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ g (toE1 t))
                (w 1 / d + (-d⁻¹) * u₁) := lintegral_mono hpt
          _ = ENNReal.ofReal |(-d⁻¹)|⁻¹ *
                ∫⁻ t : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ g (toE1 t)) t :=
              lintegral_real_affine ha_ne (w 1 / d) _ hf_meas
          _ = ENNReal.ofReal |d| * ∫⁻ t in Set.Icc (-1 : ℝ) 1, g (toE1 t) := by
              rw [abs_neg, abs_inv, inv_inv, lintegral_indicator measurableSet_Icc]
          _ ≤ ENNReal.ofReal 2 * ∫⁻ t in Set.Icc (-1 : ℝ) 1, g (toE1 t) :=
              ennreal_mul_le_mul_right (ENNReal.ofReal_le_ofReal hd_le) _
          _ = 2 * ∫⁻ t in Set.Icc (-1 : ℝ) 1, g (toE1 t) := by norm_num
    · have hzero : ∀ u₁ : ℝ, (wbox 2).indicator
          ({w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator
            (fun w' ↦ g (qdir w w'))) (toE2 (u₀, u₁)) = 0 := fun u₁ ↦ by
        have hnot : toE2 (u₀, u₁) ∉ wbox 2 := by
          intro hm
          exact hu₀ (abs_le.mp (by simpa [toE2] using hm 0))
        simp [hnot]
      simp [hu₀, hzero]
  calc ∫⁻ u₀ : ℝ, ∫⁻ u₁ : ℝ, (wbox 2).indicator
        ({w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator
          (fun w' ↦ g (qdir w w'))) (toE2 (u₀, u₁))
      ≤ ∫⁻ u₀ : ℝ, (Set.Icc (-1 : ℝ) 1).indicator
          (fun _ ↦ 2 * ∫⁻ t in Set.Icc (-1 : ℝ) 1, g (toE1 t)) u₀ := lintegral_mono hinner
    _ = (2 * ∫⁻ t in Set.Icc (-1 : ℝ) 1, g (toE1 t)) * volume (Set.Icc (-1 : ℝ) 1) :=
        lintegral_indicator_const measurableSet_Icc _
    _ = 4 * ∫⁻ t in Set.Icc (-1 : ℝ) 1, g (toE1 t) := by
        rw [Real.volume_Icc]
        have h2 : ENNReal.ofReal (1 - -1 : ℝ) = 2 := by norm_num
        rw [h2]; ring

/-! ### Good-pair sets and their measurability -/

private def PairSet (c_cone lam : ℝ) (G : Z 3 2 → Set (Mat 3 2 × E 2)) (x : Z 3 2) :
    Set (Mat 3 2 × E 2 × E 2) :=
  {p | (p.1, p.2.1) ∈ G x ∧ (p.1, p.2.2) ∈ G x ∧
    c_cone * lam ≤ |p.2.1 0 - p.2.2 0| ∧ |p.2.1 1 - p.2.2 1| ≤ |p.2.1 0 - p.2.2 0|}

private def GoodPair (c₂ ε c_cone lam h : ℝ) (f : Z 3 2 → Mat 3 2 → ℝ)
    (G : Z 3 2 → Set (Mat 3 2 × E 2)) (x : Z 3 2) : Set (Mat 3 2 × E 2 × E 2) :=
  {p | p ∈ PairSet c_cone lam G x ∧
    fib2 (f x) p.2.1 (slope p.1 p.2.1) (qdir p.2.1 p.2.2)
      (slope (tailC p.1) (qdir p.2.1 p.2.2)) ≤ h ^ (c₂ - ε)}

private def ExcPair (c₂ ε c_cone lam h : ℝ) (f : Z 3 2 → Mat 3 2 → ℝ)
    (G : Z 3 2 → Set (Mat 3 2 × E 2)) (x : Z 3 2) : Set (Mat 3 2 × E 2 × E 2) :=
  {p | p ∈ PairSet c_cone lam G x ∧
    h ^ (c₂ - ε) < fib2 (f x) p.2.1 (slope p.1 p.2.1) (qdir p.2.1 p.2.2)
      (slope (tailC p.1) (qdir p.2.1 p.2.2))}

private lemma measurableSet_PairSet (c_cone lam : ℝ) {G : Z 3 2 → Set (Mat 3 2 × E 2)}
    {x : Z 3 2} (hG : MeasurableSet (G x)) : MeasurableSet (PairSet c_cone lam G x) := by
  have h1 : MeasurableSet {p : Mat 3 2 × E 2 × E 2 | (p.1, p.2.1) ∈ G x} :=
    hG.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : MeasurableSet {p : Mat 3 2 × E 2 × E 2 | (p.1, p.2.2) ∈ G x} :=
    hG.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hm0 : Measurable fun p : Mat 3 2 × E 2 × E 2 ↦ |p.2.1 0 - p.2.2 0| :=
    continuous_abs.measurable.comp
      (((measurable_E_apply 0).comp (measurable_fst.comp measurable_snd)).sub
        ((measurable_E_apply 0).comp (measurable_snd.comp measurable_snd)))
  have hm1 : Measurable fun p : Mat 3 2 × E 2 × E 2 ↦ |p.2.1 1 - p.2.2 1| :=
    continuous_abs.measurable.comp
      (((measurable_E_apply 1).comp (measurable_fst.comp measurable_snd)).sub
        ((measurable_E_apply 1).comp (measurable_snd.comp measurable_snd)))
  exact h1.inter (h2.inter ((measurableSet_le measurable_const hm0).inter (measurableSet_le hm1 hm0)))

private lemma measurable_fib2_triple {g : Mat 3 2 → ℝ} (hg : Measurable g) :
    Measurable fun p : Mat 3 2 × E 2 × E 2 ↦
      fib2 g p.2.1 (slope p.1 p.2.1) (qdir p.2.1 p.2.2)
        (slope (tailC p.1) (qdir p.2.1 p.2.2)) := by
  have hw : Measurable fun p : Mat 3 2 × E 2 × E 2 ↦ p.2.1 := measurable_fst.comp measurable_snd
  have hv : Measurable fun p : Mat 3 2 × E 2 × E 2 ↦ slope p.1 p.2.1 :=
    measurable_slope.comp (measurable_fst.prodMk hw)
  have hq : Measurable fun p : Mat 3 2 × E 2 × E 2 ↦ qdir p.2.1 p.2.2 :=
    measurable_qdir.comp measurable_snd
  have hv' : Measurable fun p : Mat 3 2 × E 2 × E 2 ↦ slope (tailC p.1) (qdir p.2.1 p.2.2) :=
    measurable_slope.comp ((measurable_tailC.comp measurable_fst).prodMk hq)
  exact (measurable_fib2 g hg).comp ((hw.prodMk hv).prodMk (hq.prodMk hv'))

private lemma measurableSet_GoodPair (c₂ ε c_cone lam h : ℝ) {f : Z 3 2 → Mat 3 2 → ℝ}
    {G : Z 3 2 → Set (Mat 3 2 × E 2)} {x : Z 3 2}
    (hf : Measurable (f x)) (hG : MeasurableSet (G x)) :
    MeasurableSet (GoodPair c₂ ε c_cone lam h f G x) :=
  (measurableSet_PairSet c_cone lam hG).inter
    (measurableSet_le (measurable_fib2_triple hf) measurable_const)

private lemma measurableSet_ExcPair (c₂ ε c_cone lam h : ℝ) {f : Z 3 2 → Mat 3 2 → ℝ}
    {G : Z 3 2 → Set (Mat 3 2 × E 2)} {x : Z 3 2}
    (hf : Measurable (f x)) (hG : MeasurableSet (G x)) :
    MeasurableSet (ExcPair c₂ ε c_cone lam h f G x) :=
  (measurableSet_PairSet c_cone lam hG).inter
    (measurableSet_lt measurable_const (measurable_fib2_triple hf))

private lemma measurableSet_AdmL (a D C ε R h ρ : ℝ) (X : Finset (Z 3 2))
    (f : Z 3 2 → Mat 3 2 → ℝ) (hf : ∀ z, Measurable (f z)) (x y : Z 3 2) :
    MeasurableSet {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2} := by
  have hw : MeasurableSet {p : E 2 × E 2 | p.1 ∈ wbox 2} :=
    (measurableSet_wbox 2).preimage measurable_fst
  have hc1 : MeasurableSet {p : E 2 × E 2 | ρ ≤ ‖y - x‖} := by
    by_cases h' : ρ ≤ ‖y - x‖ <;> simp [h']
  have hc2 : MeasurableSet {p : E 2 × E 2 | ‖y - x‖ ≤ 2 * ρ} := by
    by_cases h' : ‖y - x‖ ≤ 2 * ρ <;> simp [h']
  have hq : ∀ z : Z 3 2, Measurable fun p : E 2 × E 2 ↦ ‖quot p.1 p.2 z‖ := fun z ↦
    continuous_norm.measurable.comp (measurable_quot.comp (measurable_id.prodMk measurable_const))
  have hc3 : MeasurableSet {p : E 2 × E 2 | ‖quot p.1 p.2 (y - x)‖ ≤ 4 * h} :=
    measurableSet_le (hq (y - x)) measurable_const
  have hc4 : MeasurableSet {p : E 2 × E 2 | h ^ (C + ε) ≤ fib1 (f x) p.1 p.2} :=
    measurableSet_le measurable_const (measurable_fib1 (f x) (hf x))
  have hc5 : MeasurableSet {p : E 2 × E 2 | h ^ (C + ε) ≤ fib1 (f y) p.1 p.2} :=
    measurableSet_le measurable_const (measurable_fib1 (f y) (hf y))
  have hsum_meas : Measurable fun p : E 2 × E 2 ↦
      ∑ y' ∈ X with ‖quot p.1 p.2 (y' - x)‖ ≤ R * h, fib1 (f y') p.1 p.2 := by
    have heq : (fun p : E 2 × E 2 ↦
        ∑ y' ∈ X with ‖quot p.1 p.2 (y' - x)‖ ≤ R * h, fib1 (f y') p.1 p.2) =
        fun p : E 2 × E 2 ↦
          ∑ y' ∈ X, if ‖quot p.1 p.2 (y' - x)‖ ≤ R * h then fib1 (f y') p.1 p.2 else 0 := by
      funext p; rw [Finset.sum_filter]
    rw [heq]
    refine Finset.measurable_sum X fun y' _ ↦ Measurable.ite ?_ (measurable_fib1 (f y') (hf y'))
      measurable_const
    exact measurableSet_le (hq (y' - x)) measurable_const
  have hc6 : MeasurableSet {p : E 2 × E 2 |
      (∑ y' ∈ X with ‖quot p.1 p.2 (y' - x)‖ ≤ R * h, fib1 (f y') p.1 p.2) ≤ h ^ (a - ε)} :=
    measurableSet_le hsum_meas measurable_const
  have hc7 : MeasurableSet {p : E 2 × E 2 | h ^ (D + ε) ≤ ∫ A, f x A ∧ ∫ A, f x A ≤ h ^ (D - ε)} := by
    by_cases h' : h ^ (D + ε) ≤ ∫ A, f x A ∧ ∫ A, f x A ≤ h ^ (D - ε) <;> simp [h']
  have hc8 : MeasurableSet {p : E 2 × E 2 | h ^ (D + ε) ≤ ∫ A, f y A ∧ ∫ A, f y A ≤ h ^ (D - ε)} := by
    by_cases h' : h ^ (D + ε) ≤ ∫ A, f y A ∧ ∫ A, f y A ≤ h ^ (D - ε) <;> simp [h']
  exact hw.inter (hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter (hc6.inter
    (hc7.inter hc8)))))))

private lemma f_le_one {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hc : CubeScale ε R h X f) {x : Z 3 2} (hx : x ∈ X) (A : Mat 3 2) : f x A ≤ 1 :=
  (Finset.single_le_sum (fun x' _ ↦ hc.nonneg x' A) hx).trans (hc.mass A)

private lemma f_le_ball_h {ε R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hc : CubeScale ε R h X f) {y : Z 3 2} (hy : y ∈ X) (A : Mat 3 2) :
    f y A ≤ h ^ (3.492 - ε) := by
  have hmem : y ∈ X.filter (fun z ↦ ‖y - z‖ ≤ h) := by
    simp [hy, hc.h_pos.le]
  have h1 : f y A ≤ ∑ z ∈ X with ‖y - z‖ ≤ h, f z A :=
    Finset.single_le_sum (fun z _ ↦ hc.nonneg z A) hmem
  have h2 := hc.ball_le y hy A h le_rfl hc.h_lt.le
  calc f y A ≤ h ^ (-ε) * h ^ (3.492 : ℝ) := h1.trans h2
    _ = h ^ (-ε + 3.492) := (Real.rpow_add hc.h_pos _ _).symm
    _ = h ^ (3.492 - ε) := by ring_nf

/-! ### Step 1: Two directions via `cone_pairs` -/

private lemma step1_two_directions {a D C l c₂ ε η R h : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2)}
    (hs : LineScale a D C l c₂ ε η R h X f G) {c_cone : ℝ} (hc_pos : 0 < c_cone)
    (hcone : ∀ S : Set (E 2), MeasurableSet S → S ⊆ wbox 2 →
      ENNReal.ofReal (c_cone * (volume.real S) ^ 3) ≤
        (volume : Measure (E 2)).prod (volume : Measure (E 2))
          {t | t.1 ∈ S ∧ t.2 ∈ S ∧ c_cone * volume.real S ≤ |t.1 0 - t.2 0| ∧
            |t.1 1 - t.2 1| ≤ |t.1 0 - t.2 0|}) :
    let lam := h ^ η / 200
    ENNReal.ofReal (c_cone / 80000 * h ^ (3 * η)) ≤
      ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (PairSet c_cone lam G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') := by
  intro lam
  have hh_pos : 0 < h := hs.h_pos
  have hlam_pos : 0 < lam := div_pos (Real.rpow_pos_of_pos hh_pos η) (by norm_num)
  have hS_meas : ∀ x ∈ X, ∀ A : Mat 3 2, MeasurableSet {w : E 2 | (A, w) ∈ G x} :=
    fun x hx A ↦ (hs.good_meas x hx).preimage (measurable_const.prodMk measurable_id)
  have hS_sub : ∀ x ∈ X, ∀ A : Mat 3 2, {w : E 2 | (A, w) ∈ G x} ⊆ wbox 2 :=
    fun x hx A w hw ↦ hs.good_dir x hx (A, w) hw
  have hg_meas : ∀ x ∈ X, Measurable fun A : Mat 3 2 ↦ volume {w : E 2 | (A, w) ∈ G x} := by
    intro x hx
    have heq : (fun A : Mat 3 2 ↦ volume {w : E 2 | (A, w) ∈ G x}) =
        fun A : Mat 3 2 ↦ ∫⁻ w : E 2, (G x).indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, w) := by
      funext A
      have h1 : ∀ w, (G x).indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, w) =
          {w : E 2 | (A, w) ∈ G x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) w := fun w ↦ by
        by_cases hw : (A, w) ∈ G x <;> simp [hw]
      simp_rw [h1]
      rw [lintegral_indicator_const (hS_meas x hx A), one_mul]
    rw [heq]
    exact (measurable_const.indicator (hs.good_meas x hx)).lintegral_prod_right'
  have hg_real_meas : ∀ x ∈ X, Measurable fun A : Mat 3 2 ↦
      volume.real {w : E 2 | (A, w) ∈ G x} :=
    fun x hx ↦ ENNReal.measurable_toReal.comp (hg_meas x hx)
  have htotal_mass : ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) ≤ 64 := by
    rw [← lintegral_finset_sum X (f := fun x A ↦ ENNReal.ofReal (f x A))
      fun x _ ↦ ENNReal.continuous_ofReal.measurable.comp (hs.meas x)]
    calc ∫⁻ A : Mat 3 2, ∑ x ∈ X, ENNReal.ofReal (f x A)
        ≤ ∫⁻ A : Mat 3 2, (box 3 2 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) A := by
          refine lintegral_mono fun A ↦ ?_
          by_cases hA : A ∈ box 3 2 1
          · simp only [Set.indicator_of_mem hA]
            rw [← ofReal_finset_sum X (fun x ↦ f x A) (fun x _ ↦ hs.nonneg x A)]
            exact (ENNReal.ofReal_le_ofReal (hs.mass A)).trans (by norm_num)
          · simp [hA, hs.chart _ _ hA]
      _ = 1 * volume (box 3 2 1) := lintegral_indicator_const (measurableSet_box 3 2 1) 1
      _ = 64 := by rw [one_mul, volume_box_one]; norm_num
  have hgood_rewrite : ∀ x ∈ X, ∀ A : Mat 3 2,
      ∫⁻ w, {p : Mat 3 2 × E 2 | p ∈ G x}.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w) =
        ENNReal.ofReal (f x A * volume.real {w : E 2 | (A, w) ∈ G x}) := by
    intro x hx A
    have h1 : ∀ w, {p : Mat 3 2 × E 2 | p ∈ G x}.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w) =
        {w : E 2 | (A, w) ∈ G x}.indicator (fun _ ↦ ENNReal.ofReal (f x A)) w := fun w ↦ by
      by_cases hw : (A, w) ∈ G x <;> simp [hw]
    simp_rw [h1]
    rw [lintegral_indicator_const (hS_meas x hx A)]
    have hlt_top : volume {w : E 2 | (A, w) ∈ G x} ≠ ⊤ := by
      have hle : volume {w : E 2 | (A, w) ∈ G x} ≤ 4 := by
        calc volume {w : E 2 | (A, w) ∈ G x} ≤ volume (wbox 2) := measure_mono (hS_sub x hx A)
          _ = 4 := volume_wbox_two
      exact ne_top_of_le_ne_top (by norm_num) hle
    rw [ENNReal.ofReal_mul (hs.nonneg x A), Measure.real_def, ENNReal.ofReal_toReal hlt_top]
  set big : ℝ≥0∞ := ∑ x ∈ X, ∫⁻ A,
    {A : Mat 3 2 | lam ≤ volume.real {w : E 2 | (A, w) ∈ G x}}.indicator
      (fun A ↦ ENNReal.ofReal (f x A * volume.real {w : E 2 | (A, w) ∈ G x})) A
  set small : ℝ≥0∞ := ∑ x ∈ X, ∫⁻ A,
    {A : Mat 3 2 | volume.real {w : E 2 | (A, w) ∈ G x} < lam}.indicator
      (fun A ↦ ENNReal.ofReal (f x A * volume.real {w : E 2 | (A, w) ∈ G x})) A
  have hsplit : ENNReal.ofReal (h ^ η) ≤ small + big := by
    calc ENNReal.ofReal (h ^ η)
        ≤ ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A * volume.real {w : E 2 | (A, w) ∈ G x}) := by
          refine hs.good_mass.trans ?_
          refine Finset.sum_le_sum fun x hx ↦ lintegral_mono fun A ↦ ?_
          rw [hgood_rewrite x hx A]
      _ ≤ ∑ x ∈ X, ((∫⁻ A, {A | volume.real {w | (A, w) ∈ G x} < lam}.indicator
            (fun A ↦ ENNReal.ofReal (f x A * volume.real {w | (A, w) ∈ G x})) A) +
            ∫⁻ A, {A | lam ≤ volume.real {w | (A, w) ∈ G x}}.indicator
            (fun A ↦ ENNReal.ofReal (f x A * volume.real {w | (A, w) ∈ G x})) A) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hms : MeasurableSet {A : Mat 3 2 | volume.real {w : E 2 | (A, w) ∈ G x} < lam} :=
            measurableSet_lt (hg_real_meas x hx) measurable_const
          have hmf : Measurable fun A : Mat 3 2 ↦
              ENNReal.ofReal (f x A * volume.real {w : E 2 | (A, w) ∈ G x}) :=
            ENNReal.continuous_ofReal.measurable.comp ((hs.meas x).mul (hg_real_meas x hx))
          rw [← lintegral_add_left (hmf.indicator hms)]
          refine lintegral_mono fun A ↦ ?_
          by_cases hlt : volume.real {w : E 2 | (A, w) ∈ G x} < lam
          · have hge : ¬ lam ≤ volume.real {w : E 2 | (A, w) ∈ G x} := not_le.mpr hlt
            simp [hlt, hge]
          · have hge : lam ≤ volume.real {w : E 2 | (A, w) ∈ G x} := not_lt.mp hlt
            simp [hlt, hge]
      _ = small + big := Finset.sum_add_distrib
  have hsmall_le : small ≤ ENNReal.ofReal (h ^ η / 2) := by
    have h1 : small ≤ ENNReal.ofReal lam * ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun A ↦ ?_
      by_cases hlt : volume.real {w : E 2 | (A, w) ∈ G x} < lam
      · have hlt_mem : A ∈ {A : Mat 3 2 | volume.real {w : E 2 | (A, w) ∈ G x} < lam} := hlt
        simp only [Set.indicator_of_mem hlt_mem]
        rw [← ENNReal.ofReal_mul hlam_pos.le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hs.nonneg x A])
      · simp [hlt]
    calc small ≤ ENNReal.ofReal lam * 64 := h1.trans (ennreal_mul_le_mul_left htotal_mass _)
      _ = ENNReal.ofReal (lam * 64) := by
          rw [show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num, ← ENNReal.ofReal_mul hlam_pos.le]
      _ ≤ ENNReal.ofReal (h ^ η / 2) :=
          ENNReal.ofReal_le_ofReal (by simp only [lam]; nlinarith [Real.rpow_pos_of_pos hh_pos η])
  have hbig_ge : ENNReal.ofReal (h ^ η / 2) ≤ big :=
    ofReal_half_le_of_le_add (Real.rpow_nonneg hh_pos.le η) hsplit hsmall_le
  have hpair_ge : ∀ x ∈ X, ∀ A : Mat 3 2,
      ENNReal.ofReal (c_cone * lam ^ 2) *
        {A : Mat 3 2 | lam ≤ volume.real {w : E 2 | (A, w) ∈ G x}}.indicator
          (fun A ↦ ENNReal.ofReal (f x A * volume.real {w : E 2 | (A, w) ∈ G x})) A ≤
      ∫⁻ w, ∫⁻ w',
        (PairSet c_cone lam G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') := by
    intro x hx A
    by_cases hge : lam ≤ volume.real {w : E 2 | (A, w) ∈ G x}
    · have hge_mem : A ∈ {A : Mat 3 2 | lam ≤ volume.real {w : E 2 | (A, w) ∈ G x}} := hge
      simp only [Set.indicator_of_mem hge_mem]
      set S := {w : E 2 | (A, w) ∈ G x}
      set T : Set (E 2 × E 2) :=
        {t | t.1 ∈ S ∧ t.2 ∈ S ∧ c_cone * lam ≤ |t.1 0 - t.2 0| ∧ |t.1 1 - t.2 1| ≤ |t.1 0 - t.2 0|}
      have hT_meas : MeasurableSet T := by
        have hP := measurableSet_PairSet c_cone lam (hs.good_meas x hx)
        have hpre : T = (fun t : E 2 × E 2 ↦ (A, t)) ⁻¹' PairSet c_cone lam G x := rfl
        rw [hpre]
        exact hP.preimage (measurable_const.prodMk measurable_id)
      have hsub : {t : E 2 × E 2 | t.1 ∈ S ∧ t.2 ∈ S ∧ c_cone * volume.real S ≤ |t.1 0 - t.2 0| ∧
          |t.1 1 - t.2 1| ≤ |t.1 0 - t.2 0|} ⊆ T := by
        intro t ht
        exact ⟨ht.1, ht.2.1, (mul_le_mul_of_nonneg_left hge hc_pos.le).trans ht.2.2.1, ht.2.2.2⟩
      have hvol_T : ENNReal.ofReal (c_cone * lam ^ 2 * volume.real S) ≤
          (volume.prod volume) T := by
        have h3 : c_cone * lam ^ 2 * volume.real S ≤ c_cone * (volume.real S) ^ 3 := by
          have hsq : lam ^ 2 ≤ (volume.real S) ^ 2 := by nlinarith
          have hnn : 0 ≤ c_cone * volume.real S := mul_nonneg hc_pos.le ENNReal.toReal_nonneg
          have hmul := mul_le_mul_of_nonneg_left hsq hnn
          calc c_cone * lam ^ 2 * volume.real S
              = (c_cone * volume.real S) * lam ^ 2 := by ring
            _ ≤ (c_cone * volume.real S) * (volume.real S) ^ 2 := hmul
            _ = c_cone * (volume.real S) ^ 3 := by ring
        exact (ENNReal.ofReal_le_ofReal h3).trans
          ((hcone S (hS_meas x hx A) (hS_sub x hx A)).trans (measure_mono hsub))
      have hprod_eq : ENNReal.ofReal (f x A) * (volume.prod volume) T =
          ∫⁻ w, ∫⁻ w',
            (PairSet c_cone lam G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') := by
        rw [← one_mul ((volume.prod volume) T), ← lintegral_indicator_const hT_meas 1,
          lintegral_prod _ (measurable_const.indicator hT_meas).aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun w' ↦ ?_
        have hiff : (w, w') ∈ T ↔ (A, w, w') ∈ PairSet c_cone lam G x := Iff.rfl
        by_cases ht : (w, w') ∈ T
        · simp [ht, hiff.mp ht]
        · have ht' : (A, w, w') ∉ PairSet c_cone lam G x := fun h ↦ ht (hiff.mpr h)
          simp [ht, ht']
      rw [← hprod_eq]
      have hlhs : ENNReal.ofReal (c_cone * lam ^ 2) * ENNReal.ofReal (f x A * volume.real S) =
          ENNReal.ofReal (f x A) * ENNReal.ofReal (c_cone * lam ^ 2 * volume.real S) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hs.nonneg x A)]
        congr 1; ring
      rw [hlhs]
      exact ennreal_mul_le_mul_left hvol_T _
    · simp [hge]
  have hmul : ENNReal.ofReal (c_cone * lam ^ 2) * ENNReal.ofReal (h ^ η / 2) ≤
      ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (PairSet c_cone lam G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') := by
    calc ENNReal.ofReal (c_cone * lam ^ 2) * ENNReal.ofReal (h ^ η / 2)
        ≤ ENNReal.ofReal (c_cone * lam ^ 2) * big := ennreal_mul_le_mul_left hbig_ge _
      _ = ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (c_cone * lam ^ 2) *
            {A : Mat 3 2 | lam ≤ volume.real {w : E 2 | (A, w) ∈ G x}}.indicator
              (fun A ↦ ENNReal.ofReal (f x A * volume.real {w : E 2 | (A, w) ∈ G x})) A := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
            (PairSet c_cone lam G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') :=
          Finset.sum_le_sum fun x hx ↦ lintegral_mono fun A ↦ hpair_ge x hx A
  have heq_const : ENNReal.ofReal (c_cone / 80000 * h ^ (3 * η)) =
      ENNReal.ofReal (c_cone * lam ^ 2) * ENNReal.ofReal (h ^ η / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [lam]
    have h3 : h ^ (3 * η) = (h ^ η) ^ 2 * h ^ η := by
      rw [sq, ← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos]; ring_nf
    rw [h3]; ring
  rw [heq_const]
  exact hmul

/-! ### Step 2: Remove exceptional pairs using `exc` -/

private lemma step2_exc_le {a D C l c₂ ε η R h : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2)}
    (hs : LineScale a D C l c₂ ε η R h X f G) {c_cone lam : ℝ} (hcl : 0 < c_cone * lam) :
    ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
      (ExcPair c₂ ε c_cone lam h f G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') ≤
      ENNReal.ofReal (4 * h ^ (10 * η)) := by
  have h1 : ∀ x ∈ X, ∀ A : Mat 3 2,
      ∫⁻ w, ∫⁻ w', (ExcPair c₂ ε c_cone lam h f G x).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') ≤
        4 * ∫⁻ w in wbox 2, ∫⁻ q in wbox 1,
          {p : Mat 3 2 × E 2 × E 1 | h ^ (c₂ - ε) <
            fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
            (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q) := by
    intro x hx A
    rw [← lintegral_indicator (measurableSet_wbox 2),
      ← lintegral_const_mul' 4 _ (by norm_num)]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ wbox 2
    · simp only [Set.indicator_of_mem hw]
      set g : E 1 → ℝ≥0∞ := fun q ↦
        {p : Mat 3 2 × E 2 × E 1 | h ^ (c₂ - ε) <
          fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
          (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q)
      have hg_meas : Measurable g := by
        have hcond : MeasurableSet {q : E 1 | h ^ (c₂ - ε) <
            fib2 (f x) w (slope A w) q (slope (tailC A) q)} := by
          have hfm : Measurable fun q : E 1 ↦
              fib2 (f x) w (slope A w) q (slope (tailC A) q) :=
            (measurable_fib2 (f x) (hs.meas x)).comp
              ((measurable_const : Measurable fun _ : E 1 ↦ (w, slope A w)).prodMk
                (measurable_id.prodMk
                  (measurable_slope.comp
                    ((measurable_const : Measurable fun _ : E 1 ↦ tailC A).prodMk measurable_id))))
          exact measurableSet_lt measurable_const hfm
        have hge : g = {q : E 1 | h ^ (c₂ - ε) <
            fib2 (f x) w (slope A w) q (slope (tailC A) q)}.indicator
            (fun _ ↦ ENNReal.ofReal (f x A)) := by
          funext q
          by_cases hq : h ^ (c₂ - ε) < fib2 (f x) w (slope A w) q (slope (tailC A) q) <;>
            simp [g, hq]
        rw [hge]
        exact measurable_const.indicator hcond
      have hpt : ∀ w' : E 2,
          (ExcPair c₂ ε c_cone lam h f G x).indicator
            (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') ≤
          (wbox 2).indicator
            ({w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator
              (fun w' ↦ g (qdir w w'))) w' := by
        intro w'
        by_cases hm : (A, w, w') ∈ ExcPair c₂ ε c_cone lam h f G x
        · have hw' : w' ∈ wbox 2 := hs.good_dir x hx (A, w') hm.1.2.1
          have hne : w 0 ≠ w' 0 := by
            intro heq
            have h0 : |w 0 - w' 0| = 0 := by simp [heq]
            linarith [hm.1.2.2.1]
          have hcone_w : w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0| := ⟨hne, hm.1.2.2.2⟩
          have hcone_mem : w' ∈ {w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|} := hcone_w
          simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hw',
            Set.indicator_of_mem hcone_mem, g]
          have hlt : h ^ (c₂ - ε) <
              fib2 (f x) w (slope A w) (qdir w w') (slope (tailC A) (qdir w w')) := hm.2
          simp [hlt]
        · simp [hm]
      calc ∫⁻ w', (ExcPair c₂ ε c_cone lam h f G x).indicator
              (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w')
          ≤ ∫⁻ w', (wbox 2).indicator
              ({w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator
                (fun w' ↦ g (qdir w w'))) w' := lintegral_mono hpt
        _ = ∫⁻ w' in wbox 2, {w' : E 2 | w 0 ≠ w' 0 ∧ |w 1 - w' 1| ≤ |w 0 - w' 0|}.indicator
              (fun w' ↦ g (qdir w w')) w' := lintegral_indicator (measurableSet_wbox 2) _
        _ ≤ 4 * ∫⁻ q in wbox 1, g q := lintegral_E2_qdir_bound hw hg_meas
    · have hzero : ∀ w' : E 2, (ExcPair c₂ ε c_cone lam h f G x).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') = 0 := fun w' ↦ by
        have hnot : (A, w, w') ∉ ExcPair c₂ ε c_cone lam h f G x :=
          fun hm ↦ hw (hs.good_dir x hx (A, w) hm.1.1)
        simp [hnot]
      simp [hw, hzero]
  calc ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (ExcPair c₂ ε c_cone lam h f G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w')
      ≤ ∑ x ∈ X, ∫⁻ A, 4 * ∫⁻ w in wbox 2, ∫⁻ q in wbox 1,
          {p : Mat 3 2 × E 2 × E 1 | h ^ (c₂ - ε) <
            fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
            (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q) :=
        Finset.sum_le_sum fun x hx ↦ lintegral_mono fun A ↦ h1 x hx A
    _ = 4 * ∑ x ∈ X, ∫⁻ A, ∫⁻ w in wbox 2, ∫⁻ q in wbox 1,
          {p : Mat 3 2 × E 2 × E 1 | h ^ (c₂ - ε) <
            fib2 (f x) p.2.1 (slope p.1 p.2.1) p.2.2 (slope (tailC p.1) p.2.2)}.indicator
            (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [lintegral_const_mul' 4 _ (by norm_num)]
    _ ≤ 4 * ENNReal.ofReal (h ^ (10 * η)) := ennreal_mul_le_mul_left hs.exc 4
    _ = ENNReal.ofReal (4 * h ^ (10 * η)) := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]

private lemma step2_good_pair_mass {a D C l c₂ ε η R h : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2)}
    (hs : LineScale a D C l c₂ ε η R h X f G) {c_cone : ℝ} (hc_pos : 0 < c_cone)
    (hcone : ∀ S : Set (E 2), MeasurableSet S → S ⊆ wbox 2 →
      ENNReal.ofReal (c_cone * (volume.real S) ^ 3) ≤
        (volume : Measure (E 2)).prod (volume : Measure (E 2))
          {t | t.1 ∈ S ∧ t.2 ∈ S ∧ c_cone * volume.real S ≤ |t.1 0 - t.2 0| ∧
            |t.1 1 - t.2 1| ≤ |t.1 0 - t.2 0|})
    (hsmall : 4 * h ^ (7 * η) ≤ c_cone / 160000) :
    let lam := h ^ η / 200
    ENNReal.ofReal (c_cone / 160000 * h ^ (3 * η)) ≤
      ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (GoodPair c₂ ε c_cone lam h f G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') := by
  intro lam
  have hh_pos : 0 < h := hs.h_pos
  have hlam_pos : 0 < lam := div_pos (Real.rpow_pos_of_pos hs.h_pos η) (by norm_num)
  have hstep1 := step1_two_directions hs hc_pos hcone
  have hstep2 := step2_exc_le hs (mul_pos hc_pos hlam_pos)
  set M_exc := ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
    (ExcPair c₂ ε c_cone lam h f G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w')
  set M_good := ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
    (GoodPair c₂ ε c_cone lam h f G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w')
  have hadd : ENNReal.ofReal (c_cone / 80000 * h ^ (3 * η)) ≤ M_exc + M_good := by
    refine hstep1.trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hme : Measurable fun p : Mat 3 2 × E 2 × E 2 ↦
        (ExcPair c₂ ε c_cone lam h f G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) p :=
      (ENNReal.continuous_ofReal.measurable.comp ((hs.meas x).comp measurable_fst)).indicator
        (measurableSet_ExcPair c₂ ε c_cone lam h (hs.meas x) (hs.good_meas x hx))
    have hme_w : Measurable fun p : Mat 3 2 × E 2 ↦
        ∫⁻ w', (ExcPair c₂ ε c_cone lam h f G x).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1)) (p.1, p.2, w') := by
      have hm' : Measurable fun q : (Mat 3 2 × E 2) × E 2 ↦
          (ExcPair c₂ ε c_cone lam h f G x).indicator
            (fun p ↦ ENNReal.ofReal (f x p.1)) (q.1.1, q.1.2, q.2) :=
        hme.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact hm'.lintegral_prod_right'
    have hme_A : Measurable fun A : Mat 3 2 ↦
        ∫⁻ w, ∫⁻ w', (ExcPair c₂ ε c_cone lam h f G x).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') :=
      hme_w.lintegral_prod_right'
    rw [← lintegral_add_left hme_A]
    refine lintegral_mono fun A ↦ ?_
    have hme_Aw : Measurable fun w : E 2 ↦
        ∫⁻ w', (ExcPair c₂ ε c_cone lam h f G x).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') :=
      hme_w.comp ((measurable_const : Measurable fun _ : E 2 ↦ A).prodMk measurable_id)
    rw [← lintegral_add_left hme_Aw]
    refine lintegral_mono fun w ↦ ?_
    have hme_w' : Measurable fun w' : E 2 ↦
        (ExcPair c₂ ε c_cone lam h f G x).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') :=
      hme.comp ((measurable_const : Measurable fun _ : E 2 ↦ A).prodMk
        ((measurable_const : Measurable fun _ : E 2 ↦ w).prodMk measurable_id))
    rw [← lintegral_add_left hme_w']
    refine lintegral_mono fun w' ↦ ?_
    by_cases hp : (A, w, w') ∈ PairSet c_cone lam G x
    · have hp' : (A, w, w') ∈ PairSet c_cone (h ^ η / 200) G x := hp
      by_cases hlt : h ^ (c₂ - ε) <
          fib2 (f x) w (slope A w) (qdir w w') (slope (tailC A) (qdir w w'))
      · have he : (A, w, w') ∈ ExcPair c₂ ε c_cone lam h f G x := ⟨hp, hlt⟩
        have hg : (A, w, w') ∉ GoodPair c₂ ε c_cone lam h f G x := fun hg ↦ not_le.mpr hlt hg.2
        simp [hp', he, hg]
      · have hg : (A, w, w') ∈ GoodPair c₂ ε c_cone lam h f G x := ⟨hp, not_lt.mp hlt⟩
        have he : (A, w, w') ∉ ExcPair c₂ ε c_cone lam h f G x := fun he ↦ hlt he.2
        simp [hp', he, hg]
    · have he : (A, w, w') ∉ ExcPair c₂ ε c_cone lam h f G x := fun he ↦ hp he.1
      have hg : (A, w, w') ∉ GoodPair c₂ ε c_cone lam h f G x := fun hg ↦ hp hg.1
      have hp' : (A, w, w') ∉ PairSet c_cone (h ^ η / 200) G x := hp
      simp [hp', he, hg]
  have hexc_half : M_exc ≤ ENNReal.ofReal ((c_cone / 80000 * h ^ (3 * η)) / 2) := by
    refine hstep2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h10 : h ^ (10 * η) = h ^ (7 * η) * h ^ (3 * η) := by
      rw [← Real.rpow_add hs.h_pos]; ring_nf
    rw [h10]
    have hpos3 : 0 ≤ h ^ (3 * η) := Real.rpow_nonneg hs.h_pos.le _
    nlinarith
  have hres := ofReal_half_le_of_le_add (by positivity) hadd hexc_half
  have heq : (c_cone / 80000 * h ^ (3 * η)) / 2 = c_cone / 160000 * h ^ (3 * η) := by ring
  rwa [heq] at hres

/-! ### Step 3: Pairs of points in the same `quot`-cell -/

private noncomputable def qcell (h : ℝ) (z : Z 2 2) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((⌊z.1 0 / h⌋, ⌊z.1 1 / h⌋), (⌊z.2 0 / h⌋, ⌊z.2 1 / h⌋))

private lemma abs_sub_le_of_floor_div_eq {a b h : ℝ} (hh : 0 < h) (heq : ⌊a / h⌋ = ⌊b / h⌋) :
    |b - a| ≤ h := by
  have h1 : (⌊a / h⌋ : ℝ) ≤ a / h := Int.floor_le _
  have h2 : a / h < (⌊a / h⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : (⌊a / h⌋ : ℝ) ≤ b / h := by rw [heq]; exact Int.floor_le _
  have h4 : b / h < (⌊a / h⌋ : ℝ) + 1 := by rw [heq]; exact Int.lt_floor_add_one _
  have hd : |b / h - a / h| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv : |b - a| / h ≤ 1 := by
    rw [← abs_of_pos hh, ← abs_div, sub_div]; exact hd
  exact (div_le_one hh).mp hdiv

private lemma norm_quot_le_of_qcell_eq {h : ℝ} (hh : 0 < h) (w v : E 2) {x y : Z 3 2}
    (heq : qcell h (quot w v x) = qcell h (quot w v y)) :
    ‖quot w v (y - x)‖ ≤ 4 * h := by
  rw [quot_sub, Prod.norm_def]
  have h10 : ⌊(quot w v x).1 0 / h⌋ = ⌊(quot w v y).1 0 / h⌋ :=
    congrArg (fun t ↦ t.1.1) heq
  have h11 : ⌊(quot w v x).1 1 / h⌋ = ⌊(quot w v y).1 1 / h⌋ :=
    congrArg (fun t ↦ t.1.2) heq
  have h20 : ⌊(quot w v x).2 0 / h⌋ = ⌊(quot w v y).2 0 / h⌋ :=
    congrArg (fun t ↦ t.2.1) heq
  have h21 : ⌊(quot w v x).2 1 / h⌋ = ⌊(quot w v y).2 1 / h⌋ :=
    congrArg (fun t ↦ t.2.2) heq
  have hc1 : ∀ i : Fin 2, |(quot w v y - quot w v x).1 i| ≤ h := fun i ↦ by
    fin_cases i
    · simpa using abs_sub_le_of_floor_div_eq hh h10
    · simpa using abs_sub_le_of_floor_div_eq hh h11
  have hc2 : ∀ i : Fin 2, |(quot w v y - quot w v x).2 i| ≤ h := fun i ↦ by
    fin_cases i
    · simpa using abs_sub_le_of_floor_div_eq hh h20
    · simpa using abs_sub_le_of_floor_div_eq hh h21
  have hsqrt2 : √(2 : ℝ) ≤ 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact max_le
    ((norm_E_le_of_coord _ hh.le hc1).trans (mul_le_mul_of_nonneg_right hsqrt2 hh.le))
    ((norm_E_le_of_coord _ hh.le hc2).trans (mul_le_mul_of_nonneg_right hsqrt2 hh.le))

private lemma floor_mem_Icc_of_abs_sub {a b R : ℝ} (hR : 0 ≤ R) (hab : |a - b| ≤ R) :
    ⌊a⌋ ∈ Finset.Icc (⌊b⌋ - ⌈R⌉) (⌊b⌋ + ⌈R⌉) := by
  rw [Finset.mem_Icc]
  have h1 : |a - b| ≤ (⌈R⌉ : ℝ) := hab.trans (Int.le_ceil R)
  have h2 := abs_sub_le_iff.mp h1
  refine ⟨?_, ?_⟩
  · rw [Int.le_floor]; push_cast; linarith [Int.floor_le b]
  · have hlt : ⌊a⌋ < ⌊b⌋ + ⌈R⌉ + 1 := by
      rw [Int.floor_lt]; push_cast; linarith [Int.lt_floor_add_one b]
    omega

private lemma card_cells_near_le {h R : ℝ} (hh : 0 < h) (hR : 10 ≤ R) (z : Z 2 2)
    (Cells : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (rep : ((ℤ × ℤ) × (ℤ × ℤ)) → Z 2 2)
    (hrep : ∀ q ∈ Cells, qcell h (rep q) = q) :
    ((Cells.filter fun q ↦ ‖z - rep q‖ ≤ R * h).card : ℝ) ≤ (3 * R) ^ 4 := by
  set K : ℤ := ⌈R⌉
  have hK_nn : 0 ≤ K := Int.ceil_nonneg (by linarith)
  set I10 := Finset.Icc (⌊z.1 0 / h⌋ - K) (⌊z.1 0 / h⌋ + K)
  set I11 := Finset.Icc (⌊z.1 1 / h⌋ - K) (⌊z.1 1 / h⌋ + K)
  set I20 := Finset.Icc (⌊z.2 0 / h⌋ - K) (⌊z.2 0 / h⌋ + K)
  set I21 := Finset.Icc (⌊z.2 1 / h⌋ - K) (⌊z.2 1 / h⌋ + K)
  set BoxZ := (I10 ×ˢ I11) ×ˢ (I20 ×ˢ I21)
  have hsub : (Cells.filter fun q ↦ ‖z - rep q‖ ≤ R * h) ⊆ BoxZ := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hq_eq := hrep q hq.1
    have hnorm1 : ‖z.1 - (rep q).1‖ ≤ R * h :=
      (le_max_left _ _).trans (by simpa [Prod.norm_def] using hq.2)
    have hnorm2 : ‖z.2 - (rep q).2‖ ≤ R * h :=
      (le_max_right _ _).trans (by simpa [Prod.norm_def] using hq.2)
    have hdiv : ∀ u v : ℝ, |v - u| ≤ R * h → |u / h - v / h| ≤ R := fun u v huv ↦ by
      rw [← sub_div, abs_div, abs_of_pos hh, abs_sub_comm]
      exact (div_le_iff₀ hh).mpr huv
    have hm10 : q.1.1 ∈ I10 := by
      have : q.1.1 = ⌊(rep q).1 0 / h⌋ := (congrArg (fun t ↦ t.1.1) hq_eq).symm
      rw [this]
      exact floor_mem_Icc_of_abs_sub (by linarith)
        (hdiv _ _ (by simpa using (abs_coord_le_norm_E (z.1 - (rep q).1) 0).trans hnorm1))
    have hm11 : q.1.2 ∈ I11 := by
      have : q.1.2 = ⌊(rep q).1 1 / h⌋ := (congrArg (fun t ↦ t.1.2) hq_eq).symm
      rw [this]
      exact floor_mem_Icc_of_abs_sub (by linarith)
        (hdiv _ _ (by simpa using (abs_coord_le_norm_E (z.1 - (rep q).1) 1).trans hnorm1))
    have hm20 : q.2.1 ∈ I20 := by
      have : q.2.1 = ⌊(rep q).2 0 / h⌋ := (congrArg (fun t ↦ t.2.1) hq_eq).symm
      rw [this]
      exact floor_mem_Icc_of_abs_sub (by linarith)
        (hdiv _ _ (by simpa using (abs_coord_le_norm_E (z.2 - (rep q).2) 0).trans hnorm2))
    have hm21 : q.2.2 ∈ I21 := by
      have : q.2.2 = ⌊(rep q).2 1 / h⌋ := (congrArg (fun t ↦ t.2.2) hq_eq).symm
      rw [this]
      exact floor_mem_Icc_of_abs_sub (by linarith)
        (hdiv _ _ (by simpa using (abs_coord_le_norm_E (z.2 - (rep q).2) 1).trans hnorm2))
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hm10, hm11⟩,
      Finset.mem_product.mpr ⟨hm20, hm21⟩⟩
  have hI_le : ∀ a : ℤ, ((Finset.Icc (a - K) (a + K)).card : ℝ) ≤ 3 * R := fun a ↦ by
    rw [card_Icc_int_eq (a - K) (a + K) (by omega)]
    push_cast
    have hK_lt : (K : ℝ) < R + 1 := Int.ceil_lt_add_one R
    linarith
  have hcard_le : ((Cells.filter fun q ↦ ‖z - rep q‖ ≤ R * h).card : ℝ) ≤ (BoxZ.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  refine hcard_le.trans ?_
  simp only [BoxZ, Finset.card_product, Nat.cast_mul]
  have h1 := hI_le ⌊z.1 0 / h⌋
  have h2 := hI_le ⌊z.1 1 / h⌋
  have h3 := hI_le ⌊z.2 0 / h⌋
  have h4 := hI_le ⌊z.2 1 / h⌋
  have h01 : (0 : ℝ) ≤ (I10.card : ℝ) := Nat.cast_nonneg _
  have h02 : (0 : ℝ) ≤ (I11.card : ℝ) := Nat.cast_nonneg _
  have h03 : (0 : ℝ) ≤ (I20.card : ℝ) := Nat.cast_nonneg _
  have h04 : (0 : ℝ) ≤ (I21.card : ℝ) := Nat.cast_nonneg _
  have hp1 : (I10.card : ℝ) * (I11.card : ℝ) ≤ (3 * R) * (3 * R) :=
    mul_le_mul h1 h2 h02 (by linarith)
  have hp2 : (I20.card : ℝ) * (I21.card : ℝ) ≤ (3 * R) * (3 * R) :=
    mul_le_mul h3 h4 h04 (by linarith)
  have hp3 := mul_le_mul hp1 hp2 (mul_nonneg h03 h04) (by positivity)
  linarith [show (3 * R) * (3 * R) * ((3 * R) * (3 * R)) = (3 * R) ^ 4 by ring]

private lemma step3_pointwise_cells {ε l R h : ℝ} (hh : 0 < h) (hR : 10 ≤ R)
    {X S : Finset (Z 3 2)} (hSX : S ⊆ X) {f : Z 3 2 → Mat 3 2 → ℝ} (A : Mat 3 2) (w : E 2)
    (hnn : ∀ z, 0 ≤ f z A) (hmass : ∑ y ∈ X, f y A ≤ 1)
    (htube : ∀ x ∈ S, h ^ (3.492 - l + ε) ≤
      ∑ y ∈ X with ‖quot w (slope A w) (y - x)‖ ≤ R * h, f y A) :
    (∑ x ∈ S, f x A) ^ 2 * h ^ (3.492 - l + ε) ≤
      (3 * R) ^ 4 * ∑ x ∈ S, ∑ y ∈ S with ‖quot w (slope A w) (y - x)‖ ≤ 4 * h, f x A * f y A := by
  classical
  set v := slope A w
  set g : Z 3 2 → (ℤ × ℤ) × (ℤ × ℤ) := fun x ↦ qcell h (quot w v x)
  set Cells := S.image g
  have hex : ∀ q, q ∈ Cells → ∃ x ∈ S, g x = q := fun q hq ↦ Finset.mem_image.mp hq
  let rep : ((ℤ × ℤ) × (ℤ × ℤ)) → Z 3 2 := fun q ↦
    if hq : q ∈ Cells then Classical.choose (hex q hq) else 0
  have hrep_mem : ∀ q ∈ Cells, rep q ∈ S := fun q hq ↦ by
    simp only [rep, dif_pos hq]; exact (Classical.choose_spec (hex q hq)).1
  have hrep_g : ∀ q ∈ Cells, g (rep q) = q := fun q hq ↦ by
    simp only [rep, dif_pos hq]; exact (Classical.choose_spec (hex q hq)).2
  have hcells_card : (Cells.card : ℝ) * h ^ (3.492 - l + ε) ≤ (3 * R) ^ 4 := by
    calc (Cells.card : ℝ) * h ^ (3.492 - l + ε)
        = ∑ _q ∈ Cells, h ^ (3.492 - l + ε) := by simp
      _ ≤ ∑ q ∈ Cells, ∑ y ∈ X with ‖quot w v (y - rep q)‖ ≤ R * h, f y A :=
          Finset.sum_le_sum fun q hq ↦ htube (rep q) (hrep_mem q hq)
      _ = ∑ q ∈ Cells, ∑ y ∈ X, if ‖quot w v (y - rep q)‖ ≤ R * h then f y A else 0 := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_filter]
      _ = ∑ y ∈ X, ∑ q ∈ Cells, if ‖quot w v (y - rep q)‖ ≤ R * h then f y A else 0 :=
          Finset.sum_comm
      _ = ∑ y ∈ X, ((Cells.filter fun q ↦ ‖quot w v (y - rep q)‖ ≤ R * h).card : ℝ) * f y A := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ X, (3 * R) ^ 4 * f y A := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right ?_ (hnn y)
          have heq : (Cells.filter fun q ↦ ‖quot w v (y - rep q)‖ ≤ R * h) =
              (Cells.filter fun q ↦ ‖quot w v y - quot w v (rep q)‖ ≤ R * h) := by
            refine Finset.filter_congr fun q _ ↦ ?_
            rw [quot_sub]
          rw [heq]
          exact card_cells_near_le hh hR (quot w v y) Cells (fun q ↦ quot w v (rep q)) hrep_g
      _ = (3 * R) ^ 4 * ∑ y ∈ X, f y A := (Finset.mul_sum _ _ _).symm
      _ ≤ (3 * R) ^ 4 * 1 := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = (3 * R) ^ 4 := mul_one _
  have hfib : ∑ x ∈ S, f x A = ∑ q ∈ Cells, ∑ x ∈ S with g x = q, f x A :=
    (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem g hx) (fun x ↦ f x A)).symm
  have hcs : (∑ x ∈ S, f x A) ^ 2 ≤
      (Cells.card : ℝ) * ∑ q ∈ Cells, (∑ x ∈ S with g x = q, f x A) ^ 2 := by
    rw [hfib]
    exact sum_sq_cs Cells _
  have hsum_sq : ∑ q ∈ Cells, (∑ x ∈ S with g x = q, f x A) ^ 2 ≤
      ∑ x ∈ S, ∑ y ∈ S with ‖quot w v (y - x)‖ ≤ 4 * h, f x A * f y A := by
    calc ∑ q ∈ Cells, (∑ x ∈ S with g x = q, f x A) ^ 2
        = ∑ q ∈ Cells, ∑ x ∈ S with g x = q, ∑ y ∈ S with g y = q, f x A * f y A := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ q ∈ Cells, ∑ x ∈ S with g x = q,
            ∑ y ∈ S with ‖quot w v (y - x)‖ ≤ 4 * h, f x A * f y A := by
          refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun x hx ↦ ?_
          have hgx : g x = q := (Finset.mem_filter.mp hx).2
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ ↦ mul_nonneg (hnn x) (hnn y))
          intro y hy
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, norm_quot_le_of_qcell_eq hh w v (hgx.trans hy.2.symm)⟩
      _ = ∑ x ∈ S, ∑ y ∈ S with ‖quot w v (y - x)‖ ≤ 4 * h, f x A * f y A :=
          Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem g hx) _
  have hpow_nn : 0 ≤ h ^ (3.492 - l + ε) := Real.rpow_nonneg hh.le _
  have hsum_nn : 0 ≤ ∑ q ∈ Cells, (∑ x ∈ S with g x = q, f x A) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (∑ x ∈ S, f x A) ^ 2 * h ^ (3.492 - l + ε)
      ≤ ((Cells.card : ℝ) * ∑ q ∈ Cells, (∑ x ∈ S with g x = q, f x A) ^ 2) *
          h ^ (3.492 - l + ε) := mul_le_mul_of_nonneg_right hcs hpow_nn
    _ = ((Cells.card : ℝ) * h ^ (3.492 - l + ε)) *
          ∑ q ∈ Cells, (∑ x ∈ S with g x = q, f x A) ^ 2 := by ring
    _ ≤ (3 * R) ^ 4 * ∑ q ∈ Cells, (∑ x ∈ S with g x = q, f x A) ^ 2 :=
        mul_le_mul_of_nonneg_right hcells_card hsum_nn
    _ ≤ (3 * R) ^ 4 * ∑ x ∈ S, ∑ y ∈ S with ‖quot w v (y - x)‖ ≤ 4 * h, f x A * f y A :=
        mul_le_mul_of_nonneg_left hsum_sq (by positivity)

private def AlignedPair (c₂ ε c_cone lam h : ℝ) (f : Z 3 2 → Mat 3 2 → ℝ)
    (G : Z 3 2 → Set (Mat 3 2 × E 2)) (x y : Z 3 2) : Set (Mat 3 2 × E 2 × E 2) :=
  {p | p ∈ GoodPair c₂ ε c_cone lam h f G x ∧ p ∈ GoodPair c₂ ε c_cone lam h f G y ∧
    ‖quot p.2.1 (slope p.1 p.2.1) (y - x)‖ ≤ 4 * h}

private lemma measurableSet_AlignedPair (c₂ ε c_cone lam h : ℝ) {f : Z 3 2 → Mat 3 2 → ℝ}
    {G : Z 3 2 → Set (Mat 3 2 × E 2)} {x y : Z 3 2}
    (hfx : Measurable (f x)) (hfy : Measurable (f y))
    (hGx : MeasurableSet (G x)) (hGy : MeasurableSet (G y)) :
    MeasurableSet (AlignedPair c₂ ε c_cone lam h f G x y) := by
  have h1 := measurableSet_GoodPair c₂ ε c_cone lam h hfx hGx
  have h2 := measurableSet_GoodPair c₂ ε c_cone lam h hfy hGy
  have hw : Measurable fun p : Mat 3 2 × E 2 × E 2 ↦ p.2.1 := measurable_fst.comp measurable_snd
  have hv : Measurable fun p : Mat 3 2 × E 2 × E 2 ↦ slope p.1 p.2.1 :=
    measurable_slope.comp (measurable_fst.prodMk hw)
  have h3 : MeasurableSet {p : Mat 3 2 × E 2 × E 2 |
      ‖quot p.2.1 (slope p.1 p.2.1) (y - x)‖ ≤ 4 * h} :=
    measurableSet_le
      (continuous_norm.measurable.comp
        (measurable_quot.comp
          ((hw.prodMk hv).prodMk (measurable_const : Measurable fun _ : Mat 3 2 × E 2 × E 2 ↦ y - x))))
      measurable_const
  exact h1.inter (h2.inter h3)

private lemma step3_pairs_mass {a D C l c₂ ε η R h : ℝ} (hR : 10 ≤ R) {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2)}
    (hs : LineScale a D C l c₂ ε η R h X f G) {c_cone lam : ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hgood : ENNReal.ofReal M ≤ ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
      (GoodPair c₂ ε c_cone lam h f G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w')) :
    ENNReal.ofReal (M ^ 2 / (1024 * (3 * R) ^ 4) * h ^ (3.492 - l + ε)) ≤
      ∑ x ∈ X, ∑ y ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (AlignedPair c₂ ε c_cone lam h f G x y).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') := by
  classical
  set μ : Measure (Mat 3 2 × E 2 × E 2) :=
    ((volume : Measure (Mat 3 2)).restrict (box 3 2 1)).prod
      (((volume : Measure (E 2)).restrict (wbox 2)).prod
        ((volume : Measure (E 2)).restrict (wbox 2)))
  have hμ_univ : μ univ = 1024 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      volume_box_one, volume_wbox_two]
    norm_num
  set F : Mat 3 2 × E 2 × E 2 → ℝ≥0∞ := fun p ↦
    ∑ x ∈ X, (GoodPair c₂ ε c_cone lam h f G x).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) p
  have hF_meas : Measurable F :=
    Finset.measurable_sum X fun x hx ↦
      (ENNReal.continuous_ofReal.measurable.comp ((hs.meas x).comp measurable_fst)).indicator
        (measurableSet_GoodPair c₂ ε c_cone lam h (hs.meas x) (hs.good_meas x hx))
  have hF_int : ∫⁻ p, F p ∂μ =
      ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (GoodPair c₂ ε c_cone lam h f G x).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w') := by
    rw [lintegral_prod _ hF_meas.aemeasurable]
    have hstep1 : ∀ A : Mat 3 2,
        ∫⁻ t : E 2 × E 2, F (A, t) ∂(((volume : Measure (E 2)).restrict (wbox 2)).prod
            ((volume : Measure (E 2)).restrict (wbox 2))) =
          ∫⁻ w, ∫⁻ w', F (A, w, w') := by
      intro A
      have hFA : Measurable fun t : E 2 × E 2 ↦ F (A, t) :=
        hF_meas.comp ((measurable_const : Measurable fun _ : E 2 × E 2 ↦ A).prodMk measurable_id)
      rw [lintegral_prod _ hFA.aemeasurable]
      have hw'_eq : ∀ w : E 2, ∫⁻ w' in wbox 2, F (A, w, w') = ∫⁻ w', F (A, w, w') := by
        intro w
        rw [← lintegral_indicator (measurableSet_wbox 2)]
        refine lintegral_congr fun w' ↦ ?_
        by_cases hw' : w' ∈ wbox 2
        · simp [hw']
        · simp only [Set.indicator_of_notMem hw', F]
          symm
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hnot : (A, w, w') ∉ GoodPair c₂ ε c_cone lam h f G x :=
            fun hm ↦ hw' (hs.good_dir x hx (A, w') hm.1.2.1)
          simp [hnot]
      simp_rw [hw'_eq]
      rw [← lintegral_indicator (measurableSet_wbox 2)]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : w ∈ wbox 2
      · simp [hw]
      · simp only [Set.indicator_of_notMem hw]
        symm
        have hzero : ∀ w' : E 2, F (A, w, w') = 0 := fun w' ↦ by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hnot : (A, w, w') ∉ GoodPair c₂ ε c_cone lam h f G x :=
            fun hm ↦ hw (hs.good_dir x hx (A, w) hm.1.1)
          simp [hnot]
        simp [hzero]
    simp_rw [hstep1]
    have hA_eq : ∫⁻ A in box 3 2 1, ∫⁻ w, ∫⁻ w', F (A, w, w') =
        ∫⁻ A, ∫⁻ w, ∫⁻ w', F (A, w, w') := by
      rw [← lintegral_indicator (measurableSet_box 3 2 1)]
      refine lintegral_congr fun A ↦ ?_
      by_cases hA : A ∈ box 3 2 1
      · simp [hA]
      · simp only [Set.indicator_of_notMem hA]
        symm
        have hzero : ∀ w w' : E 2, F (A, w, w') = 0 := fun w w' ↦ by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hm : (A, w, w') ∈ GoodPair c₂ ε c_cone lam h f G x <;>
            simp [hm, hs.chart x A hA]
        simp [hzero]
    rw [hA_eq]
    have hterm : ∀ x ∈ X, Measurable fun p : Mat 3 2 × E 2 × E 2 ↦
        (GoodPair c₂ ε c_cone lam h f G x).indicator (fun q ↦ ENNReal.ofReal (f x q.1)) p :=
      fun x hx ↦ (ENNReal.continuous_ofReal.measurable.comp ((hs.meas x).comp measurable_fst)).indicator
        (measurableSet_GoodPair c₂ ε c_cone lam h (hs.meas x) (hs.good_meas x hx))
    have hswap1 : ∀ A w, ∫⁻ w', F (A, w, w') =
        ∑ x ∈ X, ∫⁻ w', (GoodPair c₂ ε c_cone lam h f G x).indicator
          (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w') := fun A w ↦ by
      dsimp only [F]
      exact lintegral_finset_sum X fun x hx ↦
        (hterm x hx).comp ((measurable_const : Measurable fun _ : E 2 ↦ A).prodMk
          ((measurable_const : Measurable fun _ : E 2 ↦ w).prodMk measurable_id))
    simp_rw [hswap1]
    have hswap2 : ∀ A, ∫⁻ w, (∑ x ∈ X, ∫⁻ w', (GoodPair c₂ ε c_cone lam h f G x).indicator
          (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w')) =
        ∑ x ∈ X, ∫⁻ w, ∫⁻ w', (GoodPair c₂ ε c_cone lam h f G x).indicator
          (fun q ↦ ENNReal.ofReal (f x q.1)) (A, w, w') := fun A ↦
      lintegral_finset_sum X fun x hx ↦
        ((hterm x hx).comp
          ((measurable_const : Measurable fun _ : E 2 × E 2 ↦ A).prodMk measurable_id)).lintegral_prod_right'
    simp_rw [hswap2]
    refine lintegral_finset_sum X fun x hx ↦ ?_
    have hm1 : Measurable fun p : Mat 3 2 × E 2 ↦ ∫⁻ w',
        (GoodPair c₂ ε c_cone lam h f G x).indicator
          (fun q ↦ ENNReal.ofReal (f x q.1)) (p.1, p.2, w') := by
      have hm0 : Measurable fun q : (Mat 3 2 × E 2) × E 2 ↦
          (GoodPair c₂ ε c_cone lam h f G x).indicator
            (fun p ↦ ENNReal.ofReal (f x p.1)) (q.1.1, q.1.2, q.2) :=
        (hterm x hx).comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact hm0.lintegral_prod_right'
    exact hm1.lintegral_prod_right'
  have hcs := lintegral_sq_le_mul_lintegral_sq μ hF_meas
  rw [hF_int, hμ_univ] at hcs
  set Gp : Mat 3 2 × E 2 × E 2 → ℝ≥0∞ := fun p ↦
    ∑ x ∈ X, ∑ y ∈ X, (AlignedPair c₂ ε c_cone lam h f G x y).indicator
      (fun q ↦ ENNReal.ofReal (f x q.1 * f y q.1)) p
  have hGp_meas : Measurable Gp :=
    Finset.measurable_sum X fun x hx ↦ Finset.measurable_sum X fun y hy ↦
      (ENNReal.continuous_ofReal.measurable.comp
        (((hs.meas x).comp measurable_fst).mul ((hs.meas y).comp measurable_fst))).indicator
        (measurableSet_AlignedPair c₂ ε c_cone lam h (hs.meas x) (hs.meas y)
          (hs.good_meas x hx) (hs.good_meas y hy))
  have hpt : ∀ p : Mat 3 2 × E 2 × E 2,
      F p ^ 2 * ENNReal.ofReal (h ^ (3.492 - l + ε)) ≤ ENNReal.ofReal ((3 * R) ^ 4) * Gp p := by
    intro p
    set A := p.1
    set w := p.2.1
    set S := X.filter fun x ↦ p ∈ GoodPair c₂ ε c_cone lam h f G x
    have hF_eq : F p = ENNReal.ofReal (∑ x ∈ S, f x A) := by
      rw [ofReal_finset_sum S (fun x ↦ f x A) (fun x _ ↦ hs.nonneg x A)]
      simp only [F, S, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hm : p ∈ GoodPair c₂ ε c_cone lam h f G x <;> simp [hm, A]
    have hGp_eq : Gp p = ENNReal.ofReal
        (∑ x ∈ S, ∑ y ∈ S with ‖quot w (slope A w) (y - x)‖ ≤ 4 * h, f x A * f y A) := by
      rw [ofReal_finset_sum S _ (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (hs.nonneg x A) (hs.nonneg y A))]
      simp only [Gp, S, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hmx : p ∈ GoodPair c₂ ε c_cone lam h f G x
      · simp only [if_pos hmx]
        rw [ofReal_finset_sum X
            (fun y ↦ if p ∈ GoodPair c₂ ε c_cone lam h f G y then
              if ‖quot w (slope A w) (y - x)‖ ≤ 4 * h then f x A * f y A else 0 else 0)
            (fun y _ ↦ by
              split_ifs
              · exact mul_nonneg (hs.nonneg x A) (hs.nonneg y A)
              · exact le_rfl
              · exact le_rfl)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hmy : p ∈ GoodPair c₂ ε c_cone lam h f G y
        · by_cases hq : ‖quot w (slope A w) (y - x)‖ ≤ 4 * h
          · have ha : p ∈ AlignedPair c₂ ε c_cone lam h f G x y := ⟨hmx, hmy, hq⟩
            simp [hmy, hq, ha, A]
          · have ha : p ∉ AlignedPair c₂ ε c_cone lam h f G x y := fun ha ↦ hq ha.2.2
            simp [hmy, hq, ha, A]
        · have ha : p ∉ AlignedPair c₂ ε c_cone lam h f G x y := fun ha ↦ hmy ha.2.1
          simp [hmy, ha]
      · simp only [if_neg hmx, ENNReal.ofReal_zero]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have ha : p ∉ AlignedPair c₂ ε c_cone lam h f G x y := fun ha ↦ hmx ha.1
        simp [ha]
    have htube : ∀ x ∈ S, h ^ (3.492 - l + ε) ≤
        ∑ y ∈ X with ‖quot w (slope A w) (y - x)‖ ≤ R * h, f y A := fun x hx ↦ by
      have hmx := Finset.mem_filter.mp hx
      exact hs.good_tube x hmx.1 (A, w) hmx.2.1.1
    have hineq := step3_pointwise_cells hs.h_pos hR (Finset.filter_subset _ X) A w
      (fun z ↦ hs.nonneg z A) (hs.mass A) htube
    rw [hF_eq, hGp_eq, ← ENNReal.ofReal_pow (Finset.sum_nonneg fun x _ ↦ hs.nonneg x A),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hineq
  have hI_le : ∫⁻ p, Gp p ∂μ ≤
      ∑ x ∈ X, ∑ y ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (AlignedPair c₂ ε c_cone lam h f G x y).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') := by
    calc ∫⁻ p, Gp p ∂μ
        = ∫⁻ A in box 3 2 1, ∫⁻ w in wbox 2, ∫⁻ w' in wbox 2, Gp (A, w, w') := by
          rw [lintegral_prod _ hGp_meas.aemeasurable]
          refine lintegral_congr fun A ↦ ?_
          have hGpA : Measurable fun t : E 2 × E 2 ↦ Gp (A, t) :=
            hGp_meas.comp ((measurable_const : Measurable fun _ : E 2 × E 2 ↦ A).prodMk measurable_id)
          rw [lintegral_prod _ hGpA.aemeasurable]
      _ ≤ ∫⁻ A, ∫⁻ w, ∫⁻ w', Gp (A, w, w') := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun A ↦ ?_)
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun w ↦ ?_)
          exact setLIntegral_le_lintegral _ _
      _ = ∑ x ∈ X, ∑ y ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
            (AlignedPair c₂ ε c_cone lam h f G x y).indicator
              (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') := by
          have hterm : ∀ x ∈ X, ∀ y ∈ X, Measurable fun p : Mat 3 2 × E 2 × E 2 ↦
              (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                (fun q ↦ ENNReal.ofReal (f x q.1 * f y q.1)) p := fun x hx y hy ↦
            (ENNReal.continuous_ofReal.measurable.comp
              (((hs.meas x).comp measurable_fst).mul ((hs.meas y).comp measurable_fst))).indicator
              (measurableSet_AlignedPair c₂ ε c_cone lam h (hs.meas x) (hs.meas y)
                (hs.good_meas x hx) (hs.good_meas y hy))
          have h1 : ∀ A w, ∫⁻ w', Gp (A, w, w') =
              ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                (fun q ↦ ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w') := fun A w ↦ by
            dsimp only [Gp]
            have htw : ∀ x ∈ X, ∀ y ∈ X, Measurable fun w' : E 2 ↦
                (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                  (fun q ↦ ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w') := fun x hx y hy ↦
              (hterm x hx y hy).comp ((measurable_const : Measurable fun _ : E 2 ↦ A).prodMk
                ((measurable_const : Measurable fun _ : E 2 ↦ w).prodMk measurable_id))
            rw [lintegral_finset_sum X fun x hx ↦ Finset.measurable_sum X fun y hy ↦ htw x hx y hy]
            refine Finset.sum_congr rfl fun x hx ↦ lintegral_finset_sum X fun y hy ↦ htw x hx y hy
          simp_rw [h1]
          have h2 : ∀ A, ∫⁻ w, (∑ x ∈ X, ∑ y ∈ X, ∫⁻ w',
                (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                  (fun q ↦ ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w')) =
              ∑ x ∈ X, ∑ y ∈ X, ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                (fun q ↦ ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w') := fun A ↦ by
            have htA : ∀ x ∈ X, ∀ y ∈ X, Measurable fun w : E 2 ↦ ∫⁻ w',
                (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                  (fun q ↦ ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w') := fun x hx y hy ↦
              ((hterm x hx y hy).comp
                ((measurable_const : Measurable fun _ : E 2 × E 2 ↦ A).prodMk measurable_id)).lintegral_prod_right'
            rw [lintegral_finset_sum X fun x hx ↦ Finset.measurable_sum X fun y hy ↦ htA x hx y hy]
            refine Finset.sum_congr rfl fun x hx ↦ lintegral_finset_sum X fun y hy ↦ htA x hx y hy
          simp_rw [h2]
          have hm_xy : ∀ x ∈ X, ∀ y ∈ X, Measurable fun A : Mat 3 2 ↦
              ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                (fun q ↦ ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w') := fun x hx y hy ↦ by
            have hm1 : Measurable fun p : Mat 3 2 × E 2 ↦ ∫⁻ w',
                (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                  (fun q ↦ ENNReal.ofReal (f x q.1 * f y q.1)) (p.1, p.2, w') := by
              have hm0 : Measurable fun q : (Mat 3 2 × E 2) × E 2 ↦
                  (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                    (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (q.1.1, q.1.2, q.2) :=
                (hterm x hx y hy).comp ((measurable_fst.comp measurable_fst).prodMk
                  ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
              exact hm0.lintegral_prod_right'
            exact hm1.lintegral_prod_right'
          rw [lintegral_finset_sum X fun x hx ↦ Finset.measurable_sum X fun y hy ↦ hm_xy x hx y hy]
          exact Finset.sum_congr rfl fun x hx ↦ lintegral_finset_sum X fun y hy ↦ hm_xy x hx y hy
  have hmain : ENNReal.ofReal (M ^ 2 * h ^ (3.492 - l + ε)) ≤
      ENNReal.ofReal (1024 * (3 * R) ^ 4) *
        ∑ x ∈ X, ∑ y ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
          (AlignedPair c₂ ε c_cone lam h f G x y).indicator
            (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') := by
    calc ENNReal.ofReal (M ^ 2 * h ^ (3.492 - l + ε))
        = (ENNReal.ofReal M) ^ 2 * ENNReal.ofReal (h ^ (3.492 - l + ε)) := by
          rw [ENNReal.ofReal_mul (sq_nonneg M), ENNReal.ofReal_pow hM]
      _ ≤ (∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
            (GoodPair c₂ ε c_cone lam h f G x).indicator
              (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w')) ^ 2 *
            ENNReal.ofReal (h ^ (3.492 - l + ε)) :=
          ennreal_mul_le_mul_right (ennreal_sq_le_sq hgood) _
      _ ≤ (1024 * ∫⁻ p, F p ^ 2 ∂μ) * ENNReal.ofReal (h ^ (3.492 - l + ε)) :=
          ennreal_mul_le_mul_right hcs _
      _ = 1024 * ∫⁻ p, F p ^ 2 * ENNReal.ofReal (h ^ (3.492 - l + ε)) ∂μ := by
          rw [mul_assoc]
          congr 1
          rw [mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun p ↦ mul_comm _ _
      _ ≤ 1024 * ∫⁻ p, ENNReal.ofReal ((3 * R) ^ 4) * Gp p ∂μ :=
          ennreal_mul_le_mul_left (lintegral_mono hpt) 1024
      _ = ENNReal.ofReal (1024 * (3 * R) ^ 4) * ∫⁻ p, Gp p ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            show (1024 : ℝ≥0∞) = ENNReal.ofReal 1024 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal (1024 * (3 * R) ^ 4) *
            ∑ x ∈ X, ∑ y ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
              (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') :=
          ennreal_mul_le_mul_left hI_le _
  have hC_pos : 0 < 1024 * (3 * R) ^ 4 := by positivity
  have hinv := ennreal_mul_le_mul_left hmain (ENNReal.ofReal ((1024 * (3 * R) ^ 4)⁻¹))
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le),
    ← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le), inv_mul_cancel₀ hC_pos.ne',
    ENNReal.ofReal_one, one_mul] at hinv
  have heq : (1024 * (3 * R) ^ 4)⁻¹ * (M ^ 2 * h ^ (3.492 - l + ε)) =
      M ^ 2 / (1024 * (3 * R) ^ 4) * h ^ (3.492 - l + ε) := by ring
  rwa [heq] at hinv

/-! ### Step 4: Short-distance removal and dyadic pigeonhole -/

private lemma step4_short_pairs_le {a D C l c₂ ε η R h : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2)}
    (hs : LineScale a D C l c₂ ε η R h X f G) {c_cone lam : ℝ} :
    ∑ x ∈ X, ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ), ∫⁻ A, ∫⁻ w, ∫⁻ w',
      (AlignedPair c₂ ε c_cone lam h f G x y).indicator
        (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') ≤
      ENNReal.ofReal (1024 * h ^ (3.45708 - ε)) := by
  have hh_le_99 : h ≤ h ^ (99 / 100 : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hs.h_pos hs.h_lt.le (by norm_num : (99 / 100 : ℝ) ≤ 1)
  have h99_le_1 : h ^ (99 / 100 : ℝ) ≤ 1 :=
    Real.rpow_le_one hs.h_pos.le hs.h_lt.le (by norm_num)
  have hpair_le : ∀ x ∈ X, ∀ y ∈ X,
      ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (AlignedPair c₂ ε c_cone lam h f G x y).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') ≤
        16 * ∫⁻ A in box 3 2 1, ENNReal.ofReal (f x A * f y A) := by
    intro x hx y _
    calc ∫⁻ A, ∫⁻ w, ∫⁻ w',
          (AlignedPair c₂ ε c_cone lam h f G x y).indicator
            (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
        ≤ ∫⁻ A, (box 3 2 1).indicator (fun A ↦ 16 * ENNReal.ofReal (f x A * f y A)) A := by
          refine lintegral_mono fun A ↦ ?_
          by_cases hA : A ∈ box 3 2 1
          · simp only [Set.indicator_of_mem hA]
            have hw : ∀ w : E 2, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') ≤
                (wbox 2).indicator (fun _ ↦ 4 * ENNReal.ofReal (f x A * f y A)) w := fun w ↦ by
              by_cases hwm : w ∈ wbox 2
              · simp only [Set.indicator_of_mem hwm]
                calc ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                        (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
                    ≤ ∫⁻ w', (wbox 2).indicator (fun _ ↦ ENNReal.ofReal (f x A * f y A)) w' := by
                      refine lintegral_mono fun w' ↦ ?_
                      by_cases hm : (A, w, w') ∈ AlignedPair c₂ ε c_cone lam h f G x y
                      · have hw'm : w' ∈ wbox 2 := hs.good_dir x hx (A, w') hm.1.1.2.1
                        simp [hm, hw'm]
                      · simp [hm]
                  _ = ENNReal.ofReal (f x A * f y A) * volume (wbox 2) :=
                      lintegral_indicator_const (measurableSet_wbox 2) _
                  _ = 4 * ENNReal.ofReal (f x A * f y A) := by rw [volume_wbox_two, mul_comm]
              · have hzero : ∀ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                    (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') = 0 := fun w' ↦ by
                  have hnot : (A, w, w') ∉ AlignedPair c₂ ε c_cone lam h f G x y :=
                    fun hm ↦ hwm (hs.good_dir x hx (A, w) hm.1.1.1)
                  simp [hnot]
                simp [hwm, hzero]
            calc ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                    (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
                ≤ ∫⁻ w, (wbox 2).indicator (fun _ ↦ 4 * ENNReal.ofReal (f x A * f y A)) w :=
                  lintegral_mono hw
              _ = (4 * ENNReal.ofReal (f x A * f y A)) * volume (wbox 2) :=
                  lintegral_indicator_const (measurableSet_wbox 2) _
              _ = 16 * ENNReal.ofReal (f x A * f y A) := by rw [volume_wbox_two]; ring
          · have hzero : ∀ w w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') = 0 := fun w w' ↦ by
              by_cases hm : (A, w, w') ∈ AlignedPair c₂ ε c_cone lam h f G x y <;>
                simp [hm, hs.chart x A hA]
            simp [hA, hzero]
      _ = ∫⁻ A in box 3 2 1, 16 * ENNReal.ofReal (f x A * f y A) :=
          lintegral_indicator (measurableSet_box 3 2 1) _
      _ = 16 * ∫⁻ A in box 3 2 1, ENNReal.ofReal (f x A * f y A) :=
          lintegral_const_mul' 16 _ (by norm_num)
  calc ∑ x ∈ X, ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ), ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (AlignedPair c₂ ε c_cone lam h f G x y).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
      ≤ ∑ x ∈ X, ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ),
          16 * ∫⁻ A in box 3 2 1, ENNReal.ofReal (f x A * f y A) :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦
          hpair_le x hx y (Finset.mem_filter.mp hy).1
    _ = 16 * ∑ x ∈ X, ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ),
          ∫⁻ A in box 3 2 1, ENNReal.ofReal (f x A * f y A) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 16 * ∫⁻ A in box 3 2 1, ∑ x ∈ X, ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ),
          ENNReal.ofReal (f x A * f y A) := by
        congr 1
        have hxy : ∀ x y : Z 3 2, Measurable fun A : Mat 3 2 ↦ ENNReal.ofReal (f x A * f y A) :=
          fun x y ↦ ENNReal.continuous_ofReal.measurable.comp ((hs.meas x).mul (hs.meas y))
        rw [lintegral_finset_sum X fun x _ ↦ Finset.measurable_sum _ fun y _ ↦ hxy x y]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [lintegral_finset_sum _ fun y _ ↦ hxy x y]
    _ ≤ 16 * ∫⁻ _A in box 3 2 1, ENNReal.ofReal (h ^ (3.45708 - ε)) := by
        refine ennreal_mul_le_mul_left (lintegral_mono fun A ↦ ?_) 16
        have hsum_A : ∑ x ∈ X, ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ),
              f x A * f y A ≤ h ^ (3.45708 - ε) := by
          calc ∑ x ∈ X, ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ), f x A * f y A
              = ∑ x ∈ X, f x A * ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ), f y A :=
                Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ x ∈ X, f x A * h ^ (3.45708 - ε) := by
                refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (hs.nonneg x A)
                have hsym : (X.filter fun y ↦ ‖y - x‖ ≤ h ^ (99 / 100 : ℝ)) =
                    (X.filter fun y ↦ ‖x - y‖ ≤ h ^ (99 / 100 : ℝ)) :=
                  Finset.filter_congr fun y _ ↦ by rw [norm_sub_rev]
                rw [hsym]
                have hb := hs.ball_le x hx A (h ^ (99 / 100 : ℝ)) hh_le_99 h99_le_1
                refine hb.trans (le_of_eq ?_)
                rw [← Real.rpow_mul hs.h_pos.le, ← Real.rpow_add hs.h_pos]
                congr 1; norm_num; ring
            _ = (∑ x ∈ X, f x A) * h ^ (3.45708 - ε) := (Finset.sum_mul _ _ _).symm
            _ ≤ 1 * h ^ (3.45708 - ε) :=
                mul_le_mul_of_nonneg_right (hs.mass A) (Real.rpow_nonneg hs.h_pos.le _)
            _ = h ^ (3.45708 - ε) := one_mul _
        have heq_of : ∑ x ∈ X, ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ),
              ENNReal.ofReal (f x A * f y A) =
            ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ), f x A * f y A) := by
          rw [ofReal_finset_sum X _ (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
            mul_nonneg (hs.nonneg x A) (hs.nonneg y A))]
          exact Finset.sum_congr rfl fun x _ ↦
            (ofReal_finset_sum _ _ (fun y _ ↦ mul_nonneg (hs.nonneg x A) (hs.nonneg y A))).symm
        rw [heq_of]
        exact ENNReal.ofReal_le_ofReal hsum_A
    _ = ENNReal.ofReal (1024 * h ^ (3.45708 - ε)) := by
        rw [setLIntegral_const, volume_box_one]
        have h16 : (16 : ℝ≥0∞) * (ENNReal.ofReal (h ^ (3.45708 - ε)) * (2 : ℝ≥0∞) ^ (3 * 2)) =
            ENNReal.ofReal 1024 * ENNReal.ofReal (h ^ (3.45708 - ε)) := by
          have h26 : (2 : ℝ≥0∞) ^ (3 * 2) = 64 := by norm_num
          have h1024 : (1024 : ℝ≥0∞) = ENNReal.ofReal 1024 := by norm_num
          rw [h26, ← h1024]; ring
        rw [h16, ← ENNReal.ofReal_mul (by norm_num)]

/-! ### Step 5: Grid covering bound and `h / ρ` estimate -/

private lemma step5_grid_cover {ε R h ρ : ℝ} (h45 : 45 * h ≤ 1) (hρ : h ≤ ρ)
    {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ} (hc : CubeScale ε R h X f)
    {x : Z 3 2} {A : Mat 3 2} (hA : A ∈ box 3 2 1) :
    ∑ y ∈ X with ‖PA A (y - x)‖ ≤ 20 * h ∧ ‖y - x‖ ≤ 2 * ρ, f y A ≤
      343 * 45 ^ (3.492 : ℝ) * (ρ / h) ^ 3 * h ^ (3.492 - ε) := by
  classical
  have hh : 0 < h := hc.h_pos
  set S := X.filter fun y ↦ ‖PA A (y - x)‖ ≤ 20 * h ∧ ‖y - x‖ ≤ 2 * ρ
  set g : Z 3 2 → ℤ × ℤ × ℤ := fun y ↦
    (⌊(y - x).1 0 / h⌋, ⌊(y - x).1 1 / h⌋, ⌊(y - x).1 2 / h⌋)
  set M : ℤ := ⌈2 * ρ / h⌉
  have hratio : 1 ≤ ρ / h := (one_le_div hh).mpr hρ
  have hρ_pos : 0 < ρ := hh.trans_le hρ
  have hM_nn : 0 ≤ M := Int.ceil_nonneg (by positivity)
  set I := Finset.Icc (-M) M
  set Grid := I ×ˢ (I ×ˢ I)
  have hmaps : ∀ y ∈ S, g y ∈ Grid := by
    intro y hy
    have hny : ‖y - x‖ ≤ 2 * ρ := (Finset.mem_filter.mp hy).2.2
    have hcoord : ∀ j : Fin 3, ⌊(y - x).1 j / h⌋ ∈ I := fun j ↦ by
      have hc1 : |(y - x).1 j| ≤ 2 * ρ :=
        (abs_coord_le_norm_E (y - x).1 j).trans
          ((le_max_left _ _).trans (by simpa [Prod.norm_def] using hny))
      have hc2 : |(y - x).1 j / h| ≤ (M : ℝ) := by
        rw [abs_div, abs_of_pos hh]
        exact ((div_le_div_of_nonneg_right hc1 hh.le).trans (Int.le_ceil _))
      have hbounds := abs_le.mp hc2
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · rw [Int.le_floor]; push_cast; linarith
      · have hle : (⌊(y - x).1 j / h⌋ : ℝ) ≤ (M : ℝ) := (Int.floor_le _).trans hbounds.2
        exact Int.cast_le.mp hle
    exact Finset.mem_product.mpr ⟨hcoord 0, Finset.mem_product.mpr ⟨hcoord 1, hcoord 2⟩⟩
  have hI_le : (I.card : ℝ) ≤ 7 * (ρ / h) := by
    rw [card_Icc_int_eq (-M) M (by omega)]
    push_cast
    have hM_lt : (M : ℝ) < 2 * ρ / h + 1 := Int.ceil_lt_add_one _
    have : 2 * ρ / h = 2 * (ρ / h) := by ring
    linarith
  have hGrid_card : (Grid.card : ℝ) ≤ 343 * (ρ / h) ^ 3 := by
    simp only [Grid, Finset.card_product, Nat.cast_mul]
    have h0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    have h2 : (I.card : ℝ) * (I.card : ℝ) ≤ (7 * (ρ / h)) * (7 * (ρ / h)) :=
      mul_le_mul hI_le hI_le h0 (by positivity)
    have h3 : (I.card : ℝ) * ((I.card : ℝ) * (I.card : ℝ)) ≤
        (7 * (ρ / h)) * ((7 * (ρ / h)) * (7 * (ρ / h))) :=
      mul_le_mul hI_le h2 (mul_nonneg h0 h0) (by positivity)
    linarith [show (7 * (ρ / h)) * ((7 * (ρ / h)) * (7 * (ρ / h))) = 343 * (ρ / h) ^ 3 by ring]
  have hdiam : ∀ y₁ ∈ S, ∀ y₂ ∈ S, g y₁ = g y₂ → ‖y₁ - y₂‖ ≤ 45 * h := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hPA1 : ‖PA A (y₁ - x)‖ ≤ 20 * h := (Finset.mem_filter.mp hy₁).2.1
    have hPA2 : ‖PA A (y₂ - x)‖ ≤ 20 * h := (Finset.mem_filter.mp hy₂).2.1
    have h0 : ⌊(y₁ - x).1 0 / h⌋ = ⌊(y₂ - x).1 0 / h⌋ := congrArg (fun t ↦ t.1) heq
    have h1 : ⌊(y₁ - x).1 1 / h⌋ = ⌊(y₂ - x).1 1 / h⌋ := congrArg (fun t ↦ t.2.1) heq
    have h2 : ⌊(y₁ - x).1 2 / h⌋ = ⌊(y₂ - x).1 2 / h⌋ := congrArg (fun t ↦ t.2.2) heq
    have hfst : ∀ j : Fin 3, |(y₁ - y₂).1 j| ≤ h := fun j ↦ by
      have hsub : (y₁ - y₂).1 j = (y₁ - x).1 j - (y₂ - x).1 j := by simp
      rw [hsub, abs_sub_comm]
      fin_cases j
      · exact abs_sub_le_of_floor_div_eq hh h0
      · exact abs_sub_le_of_floor_div_eq hh h1
      · exact abs_sub_le_of_floor_div_eq hh h2
    have hsqrt3 : √(3 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hnorm1 : ‖(y₁ - y₂).1‖ ≤ 45 * h := by
      calc ‖(y₁ - y₂).1‖ ≤ √(3 : ℝ) * h := norm_E_le_of_coord _ hh.le hfst
        _ ≤ 2 * h := mul_le_mul_of_nonneg_right hsqrt3 hh.le
        _ ≤ 45 * h := by linarith
    have hPA12 : ‖PA A (y₁ - y₂)‖ ≤ 40 * h := by
      have hdiff : y₁ - y₂ = (y₁ - x) - (y₂ - x) := by abel
      rw [hdiff, PA_sub]
      calc ‖PA A (y₁ - x) - PA A (y₂ - x)‖
          ≤ ‖PA A (y₁ - x)‖ + ‖PA A (y₂ - x)‖ := norm_sub_le _ _
        _ ≤ 20 * h + 20 * h := add_le_add hPA1 hPA2
        _ = 40 * h := by ring
    have hAu : ‖Matrix.toEuclideanLin A (y₁ - y₂).1‖ ≤ 5 * h := by
      have hcoord : ∀ i : Fin 2, |(Matrix.toEuclideanLin A (y₁ - y₂).1) i| ≤ 3 * h := fun i ↦ by
        have hpa := PA_apply A (y₁ - y₂) i
        have hlin : (Matrix.toEuclideanLin A (y₁ - y₂).1) i =
            ∑ j : Fin 3, A i j * (y₁ - y₂).1 j := by
          have : (PA A (y₁ - y₂)) i = (y₁ - y₂).2 i - (Matrix.toEuclideanLin A (y₁ - y₂).1) i := by
            simp [PA]
          linarith
        rw [hlin, Fin.sum_univ_three]
        have ht : ∀ j : Fin 3, |A i j * (y₁ - y₂).1 j| ≤ h := fun j ↦ by
          rw [abs_mul]
          nlinarith [hA i j, hfst j, abs_nonneg (A i j), abs_nonneg ((y₁ - y₂).1 j)]
        linarith [abs_add_le (A i 0 * (y₁ - y₂).1 0 + A i 1 * (y₁ - y₂).1 1)
          (A i 2 * (y₁ - y₂).1 2), abs_add_le (A i 0 * (y₁ - y₂).1 0) (A i 1 * (y₁ - y₂).1 1),
          ht 0, ht 1, ht 2]
      have hsqrt2 : √(2 : ℝ) ≤ 5 / 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      calc ‖Matrix.toEuclideanLin A (y₁ - y₂).1‖ ≤ √(2 : ℝ) * (3 * h) :=
            norm_E_le_of_coord _ (by linarith) hcoord
        _ ≤ (5 / 3) * (3 * h) := mul_le_mul_of_nonneg_right hsqrt2 (by linarith)
        _ = 5 * h := by ring
    have hnorm2 : ‖(y₁ - y₂).2‖ ≤ 45 * h := by
      have heq2 : (y₁ - y₂).2 = PA A (y₁ - y₂) + Matrix.toEuclideanLin A (y₁ - y₂).1 := by
        simp [PA]
      rw [heq2]
      calc ‖PA A (y₁ - y₂) + Matrix.toEuclideanLin A (y₁ - y₂).1‖
          ≤ ‖PA A (y₁ - y₂)‖ + ‖Matrix.toEuclideanLin A (y₁ - y₂).1‖ := norm_add_le _ _
        _ ≤ 40 * h + 5 * h := add_le_add hPA12 hAu
        _ = 45 * h := by ring
    rw [Prod.norm_def]
    exact max_le hnorm1 hnorm2
  have hfib_le : ∀ k ∈ Grid, ∑ y ∈ S with g y = k, f y A ≤ 45 ^ (3.492 : ℝ) * h ^ (3.492 - ε) := by
    intro k _
    by_cases hne : (S.filter fun y ↦ g y = k).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      have hy₀_S : y₀ ∈ S := (Finset.mem_filter.mp hy₀).1
      have hy₀_X : y₀ ∈ X := (Finset.mem_filter.mp hy₀_S).1
      have hgy₀ : g y₀ = k := (Finset.mem_filter.mp hy₀).2
      have hsub : (S.filter fun y ↦ g y = k) ⊆ (X.filter fun y ↦ ‖y₀ - y‖ ≤ 45 * h) := by
        intro y hy
        have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
        have hgy : g y = k := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_filter]
        exact ⟨(Finset.mem_filter.mp hyS).1, hdiam y₀ hy₀_S y hyS (hgy₀.trans hgy.symm)⟩
      calc ∑ y ∈ S with g y = k, f y A
          ≤ ∑ y ∈ X with ‖y₀ - y‖ ≤ 45 * h, f y A :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ ↦ hc.nonneg y A)
        _ ≤ h ^ (-ε) * (45 * h) ^ (3.492 : ℝ) :=
            hc.ball_le y₀ hy₀_X A (45 * h) (by linarith) h45
        _ = 45 ^ (3.492 : ℝ) * h ^ (3.492 - ε) := by
            rw [Real.mul_rpow (by norm_num) hh.le]
            have hadd : h ^ (-ε) * h ^ (3.492 : ℝ) = h ^ (3.492 - ε) := by
              rw [← Real.rpow_add hh]; ring_nf
            rw [show h ^ (-ε) * (45 ^ (3.492 : ℝ) * h ^ (3.492 : ℝ)) =
              45 ^ (3.492 : ℝ) * (h ^ (-ε) * h ^ (3.492 : ℝ)) by ring, hadd]
    · rw [Finset.sum_eq_zero fun y hy ↦ (hne ⟨y, hy⟩).elim]
      positivity
  calc ∑ y ∈ S, f y A
      = ∑ k ∈ Grid, ∑ y ∈ S with g y = k, f y A :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _k ∈ Grid, (45 ^ (3.492 : ℝ) * h ^ (3.492 - ε)) :=
        Finset.sum_le_sum hfib_le
    _ = (Grid.card : ℝ) * (45 ^ (3.492 : ℝ) * h ^ (3.492 - ε)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (343 * (ρ / h) ^ 3) * (45 ^ (3.492 : ℝ) * h ^ (3.492 - ε)) :=
        mul_le_mul_of_nonneg_right hGrid_card (by positivity)
    _ = 343 * 45 ^ (3.492 : ℝ) * (ρ / h) ^ 3 * h ^ (3.492 - ε) := by ring

private lemma step5_dyad_upper {a D C l c₂ ε η R h ρ : ℝ}
    (h45 : 45 * h ≤ 1) (h32 : 32 * h ≤ ρ)
    {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2)}
    (hs : LineScale a D C l c₂ ε η R h X f G) {c_cone lam : ℝ} :
    ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ, ∫⁻ A, ∫⁻ w, ∫⁻ w',
      (AlignedPair c₂ ε c_cone lam h f G x y).indicator
        (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') ≤
      ENNReal.ofReal ((64 * 16384 * 343 * 45 ^ (3.492 : ℝ)) * (ρ / h) * h ^ (3.492 - ε)) := by
  have hh : 0 < h := hs.h_pos
  have hρ_pos : 0 < ρ := by linarith
  have hh_le_ρ : h ≤ ρ := by linarith
  set C_cov : ℝ := 343 * 45 ^ (3.492 : ℝ)
  have hterm : ∀ x ∈ X, ∀ y ∈ X, ρ ≤ ‖y - x‖ → ‖y - x‖ ≤ 2 * ρ →
      ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (AlignedPair c₂ ε c_cone lam h f G x y).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') ≤
        ∫⁻ A in box 3 2 1,
          {A : Mat 3 2 | ‖PA A (y - x)‖ ≤ 20 * h}.indicator
            (fun A ↦ ENNReal.ofReal (f x A * f y A) * ENNReal.ofReal (16384 * (h / ρ) ^ 2)) A := by
    intro x hx y _ hρ_le _
    rw [← lintegral_indicator (measurableSet_box 3 2 1)]
    refine lintegral_mono fun A ↦ ?_
    by_cases hA : A ∈ box 3 2 1
    · simp only [Set.indicator_of_mem hA]
      by_cases hPA : ‖PA A (y - x)‖ ≤ 20 * h
      · have hPA_mem : A ∈ {A : Mat 3 2 | ‖PA A (y - x)‖ ≤ 20 * h} := hPA
        simp only [Set.indicator_of_mem hPA_mem]
        set d := y - x
        set Sq : Set (E 2) :=
          {w : E 2 | |w 0 - d.1 1 / d.1 0| ≤ 32 * h / ρ ∧ |w 1 - d.1 2 / d.1 0| ≤ 32 * h / ρ}
        have hSq_meas : MeasurableSet Sq :=
          (measurableSet_le
            (continuous_abs.measurable.comp ((measurable_E_apply 0).sub measurable_const))
            measurable_const).inter
          (measurableSet_le
            (continuous_abs.measurable.comp ((measurable_E_apply 1).sub measurable_const))
            measurable_const)
        have hw_le : ∀ w : E 2, ∫⁻ w',
            (AlignedPair c₂ ε c_cone lam h f G x y).indicator
              (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') ≤
            Sq.indicator (fun _ ↦ 4 * ENNReal.ofReal (f x A * f y A)) w := fun w ↦ by
          by_cases hwSq : w ∈ Sq
          · simp only [Set.indicator_of_mem hwSq]
            calc ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                    (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
                ≤ ∫⁻ w', (wbox 2).indicator (fun _ ↦ ENNReal.ofReal (f x A * f y A)) w' := by
                  refine lintegral_mono fun w' ↦ ?_
                  by_cases hm : (A, w, w') ∈ AlignedPair c₂ ε c_cone lam h f G x y
                  · have hw'm : w' ∈ wbox 2 := hs.good_dir x hx (A, w') hm.1.1.2.1
                    simp [hm, hw'm]
                  · simp [hm]
              _ = ENNReal.ofReal (f x A * f y A) * volume (wbox 2) :=
                  lintegral_indicator_const (measurableSet_wbox 2) _
              _ = 4 * ENNReal.ofReal (f x A * f y A) := by rw [volume_wbox_two, mul_comm]
          · have hzero : ∀ w' : E 2, (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') = 0 := fun w' ↦ by
              have hnot : (A, w, w') ∉ AlignedPair c₂ ε c_cone lam h f G x y := by
                intro hm
                have hw_box : w ∈ wbox 2 := hs.good_dir x hx (A, w) hm.1.1.1
                have hsq := w_in_square_of_quot hh hρ_pos h32 hA hw_box hρ_le hm.2.2
                exact hwSq ⟨hsq.2.1, hsq.2.2⟩
              simp [hnot]
            simp [hwSq, hzero]
        calc ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
            ≤ ∫⁻ w, Sq.indicator (fun _ ↦ 4 * ENNReal.ofReal (f x A * f y A)) w :=
              lintegral_mono hw_le
          _ = (4 * ENNReal.ofReal (f x A * f y A)) * volume Sq :=
              lintegral_indicator_const hSq_meas _
          _ = (4 * ENNReal.ofReal (f x A * f y A)) * ENNReal.ofReal ((2 * (32 * h / ρ)) ^ 2) := by
              rw [volume_square_E2 _ _ (by positivity)]
          _ = ENNReal.ofReal (f x A * f y A) * ENNReal.ofReal (16384 * (h / ρ) ^ 2) := by
              have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
              have hmul : (4 : ℝ≥0∞) * ENNReal.ofReal ((2 * (32 * h / ρ)) ^ 2) =
                  ENNReal.ofReal (16384 * (h / ρ) ^ 2) := by
                rw [h4, ← ENNReal.ofReal_mul (by norm_num)]
                congr 1; ring
              rw [← hmul]; ring
      · have hzero : ∀ w w' : E 2, (AlignedPair c₂ ε c_cone lam h f G x y).indicator
            (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') = 0 := fun w w' ↦ by
          have hnot : (A, w, w') ∉ AlignedPair c₂ ε c_cone lam h f G x y := fun hm ↦
            hPA (norm_PA_le_of_quot hA hh.le hm.2.2)
          simp [hnot]
        simp [hPA, hzero]
    · have hzero : ∀ w w' : E 2, (AlignedPair c₂ ε c_cone lam h f G x y).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') = 0 := fun w w' ↦ by
        by_cases hm : (A, w, w') ∈ AlignedPair c₂ ε c_cone lam h f G x y <;>
          simp [hm, hs.chart x A hA]
      simp [hA, hzero]
  have hPA_meas : ∀ x y : Z 3 2, MeasurableSet {A : Mat 3 2 | ‖PA A (y - x)‖ ≤ 20 * h} := by
    intro x y
    have hmeas_pa : Measurable fun A : Mat 3 2 ↦ PA A (y - x) := by
      have hpa : (fun A : Mat 3 2 ↦ PA A (y - x)) =
          fun A : Mat 3 2 ↦ WithLp.toLp 2 fun i : Fin 2 ↦
            (y - x).2 i - ∑ j : Fin 3, A i j * (y - x).1 j := by
        funext A; ext i; simp [PA_apply]
      rw [hpa]
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
        measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
          (measurable_mat_apply i j).mul measurable_const))
    exact measurableSet_le (continuous_norm.measurable.comp hmeas_pa) measurable_const
  calc ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ, ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (AlignedPair c₂ ε c_cone lam h f G x y).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
      ≤ ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ,
          ∫⁻ A in box 3 2 1, {A : Mat 3 2 | ‖PA A (y - x)‖ ≤ 20 * h}.indicator
            (fun A ↦ ENNReal.ofReal (f x A * f y A) * ENNReal.ofReal (16384 * (h / ρ) ^ 2)) A := by
        refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
        have hmy := Finset.mem_filter.mp hy
        exact hterm x hx y hmy.1 hmy.2.1 hmy.2.2
    _ = ∫⁻ A in box 3 2 1, ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ,
          {A : Mat 3 2 | ‖PA A (y - x)‖ ≤ 20 * h}.indicator
            (fun A ↦ ENNReal.ofReal (f x A * f y A) * ENNReal.ofReal (16384 * (h / ρ) ^ 2)) A := by
        have hm : ∀ x y : Z 3 2, Measurable fun A : Mat 3 2 ↦
            {A : Mat 3 2 | ‖PA A (y - x)‖ ≤ 20 * h}.indicator
              (fun A ↦ ENNReal.ofReal (f x A * f y A) * ENNReal.ofReal (16384 * (h / ρ) ^ 2)) A :=
          fun x y ↦ ((ENNReal.continuous_ofReal.measurable.comp ((hs.meas x).mul (hs.meas y))).mul
            measurable_const).indicator (hPA_meas x y)
        rw [lintegral_finset_sum X fun x _ ↦ Finset.measurable_sum _ fun y _ ↦ hm x y]
        exact Finset.sum_congr rfl fun x _ ↦ (lintegral_finset_sum _ fun y _ ↦ hm x y).symm
    _ ≤ ∫⁻ A in box 3 2 1,
          ENNReal.ofReal ((16384 * C_cov) * (ρ / h) * h ^ (3.492 - ε)) := by
        rw [← lintegral_indicator (measurableSet_box 3 2 1),
          ← lintegral_indicator (measurableSet_box 3 2 1)]
        refine lintegral_mono fun A ↦ ?_
        by_cases hA : A ∈ box 3 2 1
        swap
        · simp [hA]
        simp only [Set.indicator_of_mem hA]
        have hsum_A : ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ,
              (if ‖PA A (y - x)‖ ≤ 20 * h then f x A * f y A * (16384 * (h / ρ) ^ 2) else 0) ≤
            (16384 * C_cov) * (ρ / h) * h ^ (3.492 - ε) := by
          calc ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ,
                (if ‖PA A (y - x)‖ ≤ 20 * h then f x A * f y A * (16384 * (h / ρ) ^ 2) else 0)
              ≤ ∑ x ∈ X, f x A * (16384 * (h / ρ) ^ 2) *
                  ∑ y ∈ X with ‖PA A (y - x)‖ ≤ 20 * h ∧ ‖y - x‖ ≤ 2 * ρ, f y A := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                rw [Finset.mul_sum, ← Finset.sum_filter]
                have hsub : ((X.filter fun y ↦ ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ).filter
                      fun y ↦ ‖PA A (y - x)‖ ≤ 20 * h) ⊆
                    (X.filter fun y ↦ ‖PA A (y - x)‖ ≤ 20 * h ∧ ‖y - x‖ ≤ 2 * ρ) := by
                  intro y hy
                  simp only [Finset.mem_filter] at hy ⊢
                  exact ⟨hy.1.1, hy.2, hy.1.2.2⟩
                calc ∑ y ∈ (X.filter fun y ↦ ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ).filter
                        fun y ↦ ‖PA A (y - x)‖ ≤ 20 * h, f x A * f y A * (16384 * (h / ρ) ^ 2)
                    = ∑ y ∈ (X.filter fun y ↦ ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ).filter
                        fun y ↦ ‖PA A (y - x)‖ ≤ 20 * h, f x A * (16384 * (h / ρ) ^ 2) * f y A :=
                      Finset.sum_congr rfl fun y _ ↦ by ring
                  _ ≤ ∑ y ∈ X.filter fun y ↦ ‖PA A (y - x)‖ ≤ 20 * h ∧ ‖y - x‖ ≤ 2 * ρ,
                        f x A * (16384 * (h / ρ) ^ 2) * f y A :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦
                        mul_nonneg (mul_nonneg (hs.nonneg x A) (by positivity)) (hs.nonneg y A)
            _ ≤ ∑ x ∈ X, f x A * (16384 * (h / ρ) ^ 2) *
                  (C_cov * (ρ / h) ^ 3 * h ^ (3.492 - ε)) := by
                refine Finset.sum_le_sum fun x _ ↦
                  mul_le_mul_of_nonneg_left (step5_grid_cover h45 hh_le_ρ hs.toCubeScale hA)
                    (mul_nonneg (hs.nonneg x A) (by positivity))
            _ = (∑ x ∈ X, f x A) * ((16384 * (h / ρ) ^ 2) * (C_cov * (ρ / h) ^ 3 * h ^ (3.492 - ε))) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ ↦ by ring
            _ ≤ 1 * ((16384 * (h / ρ) ^ 2) * (C_cov * (ρ / h) ^ 3 * h ^ (3.492 - ε))) :=
                mul_le_mul_of_nonneg_right (hs.mass A) (by positivity)
            _ = (16384 * C_cov) * (ρ / h) * h ^ (3.492 - ε) := by
                field_simp [hh.ne', hρ_pos.ne']
        have heq_of : ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ,
              {A : Mat 3 2 | ‖PA A (y - x)‖ ≤ 20 * h}.indicator
                (fun A ↦ ENNReal.ofReal (f x A * f y A) * ENNReal.ofReal (16384 * (h / ρ) ^ 2)) A =
            ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ,
              if ‖PA A (y - x)‖ ≤ 20 * h then f x A * f y A * (16384 * (h / ρ) ^ 2) else 0) := by
          rw [ofReal_finset_sum X _ (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
            split_ifs
            · exact mul_nonneg (mul_nonneg (hs.nonneg x A) (hs.nonneg y A)) (by positivity)
            · exact le_rfl)]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [ofReal_finset_sum _ _ (fun y _ ↦ by
            split_ifs
            · exact mul_nonneg (mul_nonneg (hs.nonneg x A) (hs.nonneg y A)) (by positivity)
            · exact le_rfl)]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hp : ‖PA A (y - x)‖ ≤ 20 * h
          · have hp_mem : A ∈ {A : Mat 3 2 | ‖PA A (y - x)‖ ≤ 20 * h} := hp
            simp only [Set.indicator_of_mem hp_mem, if_pos hp,
              ← ENNReal.ofReal_mul (mul_nonneg (hs.nonneg x A) (hs.nonneg y A))]
          · simp [hp]
        rw [heq_of]
        exact ENNReal.ofReal_le_ofReal hsum_A
    _ = ENNReal.ofReal ((64 * 16384 * 343 * 45 ^ (3.492 : ℝ)) * (ρ / h) * h ^ (3.492 - ε)) := by
        rw [setLIntegral_const, volume_box_one]
        have h64 : (2 : ℝ≥0∞) ^ (3 * 2) = ENNReal.ofReal 64 := by norm_num
        rw [h64, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [C_cov]; ring

/-! ### Step 6: Introducing the new matrix via `lintegral_joinA` -/

private lemma step6_freshL_bound {a D C l c₂ ε η R h ρ : ℝ}
    {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2)}
    (hs : LineScale a D C l c₂ ε η R h X f G) {c_cone lam : ℝ} (hcl : 0 < c_cone * lam) :
    ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ, ∫⁻ A, ∫⁻ w, ∫⁻ w',
      (AlignedPair c₂ ε c_cone lam h f G x y).indicator
        (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') ≤
      ENNReal.ofReal (h ^ (3.492 - ε)) *
        (ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2) *
          freshL a D C ε R h ρ X f) := by
  have hh : 0 < h := hs.h_pos
  have hsingle : ∀ x ∈ X, ∀ y ∈ X, ρ ≤ ‖y - x‖ → ‖y - x‖ ≤ 2 * ρ →
      ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (AlignedPair c₂ ε c_cone lam h f G x y).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') ≤
      ENNReal.ofReal (h ^ (3.492 - ε)) *
        (ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2) *
          ∫⁻ w, ∫⁻ v, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
            (fun _ ↦ ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) *
              volume {w' : E 2 | w' ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}) (w, v)) := by
    intro x hx y hy hρ1 hρ2
    set Φ : Mat 3 2 → E 2 → E 2 → ℝ≥0∞ := fun A w w' ↦
      (AlignedPair c₂ ε c_cone lam h f G x y).indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, w')
    have hΦ_meas : Measurable fun p : Mat 3 2 × E 2 × E 2 ↦ Φ p.1 p.2.1 p.2.2 :=
      (ENNReal.continuous_ofReal.measurable.comp ((hs.meas x).comp measurable_fst)).indicator
        (measurableSet_AlignedPair c₂ ε c_cone lam h (hs.meas x) (hs.meas y)
          (hs.good_meas x hx) (hs.good_meas y hy))
    have hpull_fy : ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (AlignedPair c₂ ε c_cone lam h f G x y).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') ≤
        ENNReal.ofReal (h ^ (3.492 - ε)) * ∫⁻ A, ∫⁻ w, ∫⁻ w', Φ A w w' := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun A ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun w ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun w' ↦ ?_
      by_cases hm : (A, w, w') ∈ AlignedPair c₂ ε c_cone lam h f G x y
      · simp only [Φ, Set.indicator_of_mem hm]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _)]
        exact ENNReal.ofReal_le_ofReal (by
          have hfy := f_le_ball_h hs.toCubeScale hy A
          nlinarith [hs.nonneg x A, hs.nonneg y A])
      · simp [Φ, hm]
    refine hpull_fy.trans (ennreal_mul_le_mul_left ?_ _)
    have hswap1 : ∫⁻ A, ∫⁻ w, ∫⁻ w', Φ A w w' = ∫⁻ w, ∫⁻ w', ∫⁻ A, Φ A w w' := by
      have hm_Aw : Measurable (Function.uncurry fun (A : Mat 3 2) (w : E 2) ↦ ∫⁻ w', Φ A w w') := by
        have hm0 : Measurable fun q : (Mat 3 2 × E 2) × E 2 ↦ Φ q.1.1 q.1.2 q.2 :=
          hΦ_meas.comp ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        exact hm0.lintegral_prod_right'
      rw [lintegral_lintegral_swap hm_Aw.aemeasurable]
      refine lintegral_congr fun w ↦ ?_
      have hm_Aw' : Measurable (Function.uncurry fun (A : Mat 3 2) (w' : E 2) ↦ Φ A w w') :=
        hΦ_meas.comp (measurable_fst.prodMk
          ((measurable_const : Measurable fun _ : Mat 3 2 × E 2 ↦ w).prodMk measurable_snd))
      exact lintegral_lintegral_swap hm_Aw'.aemeasurable
    rw [hswap1]
    have hinner_ww' : ∀ w w' : E 2,
        ∫⁻ A, Φ A w w' ≤
          (wbox 2).indicator (fun w' ↦
            ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2) *
              ∫⁻ v, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
                (fun _ ↦ ∫⁻ B : Mat 3 2,
                  {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                    (fun B ↦ ENNReal.ofReal (f x B)) B) (w, v)) w' := by
      intro w w'
      by_cases hcond : w ∈ wbox 2 ∧ w' ∈ wbox 2 ∧ c_cone * lam ≤ |w 0 - w' 0| ∧
          |w 1 - w' 1| ≤ |w 0 - w' 0|
      · simp only [Set.indicator_of_mem hcond.2.1]
        have hne : w 0 - w' 0 ≠ 0 := by
          intro heq
          have h0 : |w 0 - w' 0| = 0 := by simp [heq]
          linarith [hcond.2.2.1]
        have hne' : w' 0 - w 0 ≠ 0 := by intro h0; apply hne; linarith
        set q := qdir w w'
        have hmA : Measurable fun A : Mat 3 2 ↦ Φ A w w' :=
          hΦ_meas.comp (measurable_id.prodMk
            (measurable_const : Measurable fun _ : Mat 3 2 ↦ (w, w')))
        rw [← lintegral_joinA w _ hmA]
        have hjoin2 : ∀ v : E 2,
            ∫⁻ B : Mat 2 2, Φ (joinA w v B) w w' =
              ∫⁻ v' : E 2, ∫⁻ c : Mat 1 2, Φ (joinA w v (joinA q v' c)) w w' := fun v ↦
          (lintegral_joinA q _ (hmA.comp (measurable_joinA.comp
            ((measurable_const : Measurable fun _ : Mat 2 2 ↦ (w, v)).prodMk measurable_id)))).symm
        simp_rw [hjoin2]
        have hc_bound : ∀ v v' : E 2,
            ∫⁻ c : Mat 1 2, Φ (joinA w v (joinA q v' c)) w w' ≤
              ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) *
                {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
                  (fun _ ↦ {u : E 2 | h ^ (C + ε) ≤ fib1 (f y) w' u}.indicator
                    (fun u ↦ ENNReal.ofReal (fib1 (f x) w' u)) (v + (w' 0 - w 0) • v')) (w, v) := by
          intro v v'
          set v'' := v + (w' 0 - w 0) • v'
          by_cases hQ : AdmL a D C ε R h ρ X f x y w v ∧
              h ^ (C + ε) ≤ fib1 (f x) w' v'' ∧
              h ^ (C + ε) ≤ fib1 (f y) w' v'' ∧
              fib2 (f x) w v q v' ≤ h ^ (c₂ - ε)
          · have hQ1 : (w, v) ∈ {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2} := hQ.1
            have hQ2 : v'' ∈ {u : E 2 | h ^ (C + ε) ≤ fib1 (f y) w' u} := hQ.2.2.1
            simp only [Set.indicator_of_mem hQ1, Set.indicator_of_mem hQ2]
            calc ∫⁻ c : Mat 1 2, Φ (joinA w v (joinA q v' c)) w w'
                ≤ ∫⁻ c : Mat 1 2, ENNReal.ofReal (f x (joinA w v (joinA q v' c))) := by
                  refine lintegral_mono fun c ↦ ?_
                  by_cases hm : (joinA w v (joinA q v' c), w, w') ∈
                      AlignedPair c₂ ε c_cone lam h f G x y <;> simp [Φ, hm]
              _ = ENNReal.ofReal (fib2 (f x) w v q v') :=
                  (ofReal_fib2 (hs.meas x) (hs.nonneg x) (f_le_one hs.toCubeScale hx)
                    (hs.chart x) w v q v').symm
              _ ≤ ENNReal.ofReal (h ^ (c₂ - C - 2 * ε) * fib1 (f x) w' v'') := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hsplit_exp : h ^ (c₂ - ε) = h ^ (c₂ - C - 2 * ε) * h ^ (C + ε) := by
                    rw [← Real.rpow_add hh]; ring_nf
                  calc fib2 (f x) w v q v' ≤ h ^ (c₂ - ε) := hQ.2.2.2
                    _ = h ^ (c₂ - C - 2 * ε) * h ^ (C + ε) := hsplit_exp
                    _ ≤ h ^ (c₂ - C - 2 * ε) * fib1 (f x) w' v'' :=
                        mul_le_mul_of_nonneg_left hQ.2.1 (Real.rpow_nonneg hh.le _)
              _ = ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal (fib1 (f x) w' v'') :=
                  ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _)
          · have hzero : ∀ c : Mat 1 2, Φ (joinA w v (joinA q v' c)) w w' = 0 := fun c ↦ by
              have hnot : (joinA w v (joinA q v' c), w, w') ∉
                  AlignedPair c₂ ε c_cone lam h f G x y := by
                intro hm
                set A := joinA w v (joinA q v' c)
                have hsl1 : slope A w = v := slope_joinA w v (joinA q v' c)
                have htl : tailC A = joinA q v' c := tailC_joinA w v (joinA q v' c)
                have hslq : slope (tailC A) q = v' := by rw [htl]; exact slope_joinA q v' c
                have hsl2 : slope A w' = v'' := by
                  rw [slope_eq_add_smul_tailC A w w' hne, hsl1, hslq]
                have hAdm : AdmL a D C ε R h ρ X f x y w v := by
                  refine ⟨hcond.1, hρ1, hρ2, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · simpa [hsl1] using hm.2.2
                  · simpa [hsl1] using hs.good_fib x hx (A, w) hm.1.1.1
                  · simpa [hsl1] using hs.good_fib y hy (A, w) hm.2.1.1.1
                  · simpa [hsl1] using hs.good_base x hx (A, w) hm.1.1.1
                  · exact hs.good_cube x hx (A, w) hm.1.1.1
                  · exact hs.good_cube y hy (A, w) hm.2.1.1.1
                have hfx' : h ^ (C + ε) ≤ fib1 (f x) w' v'' := by
                  simpa [hsl2] using hs.good_fib x hx (A, w') hm.1.1.2.1
                have hfy' : h ^ (C + ε) ≤ fib1 (f y) w' v'' := by
                  simpa [hsl2] using hs.good_fib y hy (A, w') hm.2.1.1.2.1
                have hfb2 : fib2 (f x) w v q v' ≤ h ^ (c₂ - ε) := by
                  simpa [hsl1, hslq, q] using hm.1.2
                exact hQ ⟨hAdm, hfx', hfy', hfb2⟩
              simp [Φ, hnot]
            simp [hzero]
        have hv_bound : ∀ v : E 2,
            ∫⁻ v' : E 2, ∫⁻ c : Mat 1 2, Φ (joinA w v (joinA q v' c)) w w' ≤
              ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2) *
                {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
                  (fun _ ↦ ∫⁻ B : Mat 3 2,
                    {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                      (fun B ↦ ENNReal.ofReal (f x B)) B) (w, v) := by
          intro v
          calc ∫⁻ v' : E 2, ∫⁻ c : Mat 1 2, Φ (joinA w v (joinA q v' c)) w w'
              ≤ ∫⁻ v' : E 2, ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) *
                  {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
                    (fun _ ↦ {u : E 2 | h ^ (C + ε) ≤ fib1 (f y) w' u}.indicator
                      (fun u ↦ ENNReal.ofReal (fib1 (f x) w' u)) (v + (w' 0 - w 0) • v')) (w, v) :=
                lintegral_mono (hc_bound v)
            _ = ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) *
                  {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
                    (fun _ ↦ ∫⁻ v' : E 2, {u : E 2 | h ^ (C + ε) ≤ fib1 (f y) w' u}.indicator
                      (fun u ↦ ENNReal.ofReal (fib1 (f x) w' u)) (v + (w' 0 - w 0) • v')) (w, v) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                by_cases hA : AdmL a D C ε R h ρ X f x y w v <;> simp [hA]
            _ ≤ ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2) *
                  {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
                    (fun _ ↦ ∫⁻ B : Mat 3 2,
                      {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                        (fun B ↦ ENNReal.ofReal (f x B)) B) (w, v) := by
                rw [mul_assoc]
                refine ennreal_mul_le_mul_left ?_ _
                by_cases hA : AdmL a D C ε R h ρ X f x y w v
                · have hA_mem : (w, v) ∈ {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2} := hA
                  simp only [Set.indicator_of_mem hA_mem]
                  set gu : E 2 → ℝ≥0∞ :=
                    {u : E 2 | h ^ (C + ε) ≤ fib1 (f y) w' u}.indicator
                      (fun u ↦ ENNReal.ofReal (fib1 (f x) w' u))
                  have hgu_meas : Measurable gu :=
                    (ENNReal.continuous_ofReal.measurable.comp
                      ((measurable_fib1 (f x) (hs.meas x)).comp
                        ((measurable_const : Measurable fun _ : E 2 ↦ w').prodMk measurable_id))).indicator
                      (measurableSet_le measurable_const
                        ((measurable_fib1 (f y) (hs.meas y)).comp
                          ((measurable_const : Measurable fun _ : E 2 ↦ w').prodMk measurable_id)))
                  rw [lintegral_E2_affine v hne' hgu_meas]
                  have habs_le : |w' 0 - w 0|⁻¹ ^ 2 ≤ (c_cone * lam)⁻¹ ^ 2 := by
                    have h1 : c_cone * lam ≤ |w' 0 - w 0| := by
                      rw [abs_sub_comm]; exact hcond.2.2.1
                    have habs_pos : 0 < |w' 0 - w 0| := lt_of_lt_of_le hcl h1
                    have h2 : |w' 0 - w 0|⁻¹ ≤ (c_cone * lam)⁻¹ := by
                      have hm1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr habs_pos.le)
                      have hm2 := mul_le_mul_of_nonneg_right hm1 (inv_nonneg.mpr hcl.le)
                      have hcancel1 : |w' 0 - w 0|⁻¹ * |w' 0 - w 0| = 1 :=
                        inv_mul_cancel₀ habs_pos.ne'
                      have hcancel2 : (c_cone * lam) * (c_cone * lam)⁻¹ = 1 :=
                        mul_inv_cancel₀ hcl.ne'
                      calc |w' 0 - w 0|⁻¹
                          = |w' 0 - w 0|⁻¹ * ((c_cone * lam) * (c_cone * lam)⁻¹) := by
                              rw [hcancel2, mul_one]
                        _ = (|w' 0 - w 0|⁻¹ * (c_cone * lam)) * (c_cone * lam)⁻¹ := by ring
                        _ ≤ (|w' 0 - w 0|⁻¹ * |w' 0 - w 0|) * (c_cone * lam)⁻¹ := hm2
                        _ = (c_cone * lam)⁻¹ := by rw [hcancel1, one_mul]
                    nlinarith [inv_nonneg.mpr (abs_nonneg (w' 0 - w 0)),
                      inv_nonneg.mpr hcl.le]
                  have hjoin_back : ∫⁻ v'' : E 2, gu v'' =
                      ∫⁻ B : Mat 3 2,
                        {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                          (fun B ↦ ENNReal.ofReal (f x B)) B := by
                    have hB_meas : Measurable fun B : Mat 3 2 ↦
                        {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                          (fun B ↦ ENNReal.ofReal (f x B)) B :=
                      (ENNReal.continuous_ofReal.measurable.comp (hs.meas x)).indicator
                        (measurableSet_le measurable_const
                          ((measurable_fib1 (f y) (hs.meas y)).comp
                            ((measurable_const : Measurable fun _ : Mat 3 2 ↦ w').prodMk
                              (measurable_slope.comp
                                (measurable_id.prodMk
                                  (measurable_const : Measurable fun _ : Mat 3 2 ↦ w'))))))
                    rw [← lintegral_joinA w' _ hB_meas]
                    refine lintegral_congr fun v'' ↦ ?_
                    by_cases hfy : h ^ (C + ε) ≤ fib1 (f y) w' v''
                    · have hfy_mem : v'' ∈ {u : E 2 | h ^ (C + ε) ≤ fib1 (f y) w' u} := hfy
                      simp only [gu, Set.indicator_of_mem hfy_mem,
                        ofReal_fib1 (hs.meas x) (hs.nonneg x) (f_le_one hs.toCubeScale hx)
                          (hs.chart x) w' v'']
                      refine lintegral_congr fun B ↦ ?_
                      have hcondB : h ^ (C + ε) ≤ fib1 (f y) w' (slope (joinA w' v'' B) w') := by
                        rw [slope_joinA]; exact hfy
                      simp [hcondB]
                    · have hfy_notMem : v'' ∉ {u : E 2 | h ^ (C + ε) ≤ fib1 (f y) w' u} := hfy
                      simp only [gu, Set.indicator_of_notMem hfy_notMem]
                      symm
                      have hzero : ∀ B : Mat 2 2,
                          {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                            (fun B ↦ ENNReal.ofReal (f x B)) (joinA w' v'' B) = 0 := fun B ↦ by
                        have hnot : ¬ h ^ (C + ε) ≤ fib1 (f y) w' (slope (joinA w' v'' B) w') := by
                          rw [slope_joinA]; exact hfy
                        simp [hnot]
                      simp [hzero]
                  rw [hjoin_back]
                  exact ennreal_mul_le_mul_right (ENNReal.ofReal_le_ofReal habs_le) _
                · simp [hA]
        calc ∫⁻ v : E 2, ∫⁻ v' : E 2, ∫⁻ c : Mat 1 2, Φ (joinA w v (joinA q v' c)) w w'
            ≤ ∫⁻ v : E 2,
                ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2) *
                  {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
                    (fun _ ↦ ∫⁻ B : Mat 3 2,
                      {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                        (fun B ↦ ENNReal.ofReal (f x B)) B) (w, v) := lintegral_mono hv_bound
          _ = ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2) *
                ∫⁻ v : E 2, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
                  (fun _ ↦ ∫⁻ B : Mat 3 2,
                    {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                      (fun B ↦ ENNReal.ofReal (f x B)) B) (w, v) :=
              lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      · have hzero : ∀ A : Mat 3 2, Φ A w w' = 0 := fun A ↦ by
          have hnot : (A, w, w') ∉ AlignedPair c₂ ε c_cone lam h f G x y := fun hm ↦
            hcond ⟨hs.good_dir x hx (A, w) hm.1.1.1, hs.good_dir x hx (A, w') hm.1.1.2.1,
              hm.1.1.2.2.1, hm.1.1.2.2.2⟩
          simp [Φ, hnot]
        simp [hzero]
    set K6 : ℝ≥0∞ := ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2)
    have hK6_ne : K6 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hPsi_meas : Measurable fun p : E 2 × Mat 3 2 ↦
        {p : E 2 × Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) p.1 (slope p.2 p.1)}.indicator
          (fun p ↦ ENNReal.ofReal (f x p.2)) p :=
      (ENNReal.continuous_ofReal.measurable.comp ((hs.meas x).comp measurable_snd)).indicator
        (measurableSet_le measurable_const
          ((measurable_fib1 (f y) (hs.meas y)).comp
            (measurable_fst.prodMk (measurable_slope.comp (measurable_snd.prodMk measurable_fst)))))
    have hB_int_meas : Measurable fun w' : E 2 ↦
        ∫⁻ B : Mat 3 2, {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
          (fun B ↦ ENNReal.ofReal (f x B)) B := by
      have heq : (fun w' : E 2 ↦ ∫⁻ B : Mat 3 2,
            {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
              (fun B ↦ ENNReal.ofReal (f x B)) B) =
          fun w' : E 2 ↦ ∫⁻ B : Mat 3 2,
            {p : E 2 × Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) p.1 (slope p.2 p.1)}.indicator
              (fun p ↦ ENNReal.ofReal (f x p.2)) (w', B) := by
        funext w'; refine lintegral_congr fun B ↦ ?_
        by_cases hc : h ^ (C + ε) ≤ fib1 (f y) w' (slope B w') <;> simp [hc]
      rw [heq]
      exact hPsi_meas.lintegral_prod_right'
    have hswap_w'B :
        ∫⁻ w' in wbox 2, ∫⁻ B : Mat 3 2,
          {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
            (fun B ↦ ENNReal.ofReal (f x B)) B =
        ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) *
          volume {w' : E 2 | w' ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')} := by
      have heq1 : ∫⁻ w' in wbox 2, ∫⁻ B : Mat 3 2,
            {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
              (fun B ↦ ENNReal.ofReal (f x B)) B =
          ∫⁻ w' in wbox 2, ∫⁻ B : Mat 3 2,
            {p : E 2 × Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) p.1 (slope p.2 p.1)}.indicator
              (fun p ↦ ENNReal.ofReal (f x p.2)) (w', B) := by
        refine lintegral_congr fun w' ↦ lintegral_congr fun B ↦ ?_
        by_cases hc : h ^ (C + ε) ≤ fib1 (f y) w' (slope B w') <;> simp [hc]
      have hPsi_unc : Measurable (Function.uncurry fun (w' : E 2) (B : Mat 3 2) ↦
          {p : E 2 × Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) p.1 (slope p.2 p.1)}.indicator
            (fun p ↦ ENNReal.ofReal (f x p.2)) (w', B)) := hPsi_meas
      rw [heq1, lintegral_lintegral_swap hPsi_unc.aemeasurable]
      refine lintegral_congr fun B ↦ ?_
      rw [← lintegral_indicator (measurableSet_wbox 2)]
      set SB : Set (E 2) := {w' : E 2 | w' ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}
      have hSB_meas : MeasurableSet SB :=
        (measurableSet_wbox 2).inter
          (measurableSet_le measurable_const
            ((measurable_fib1 (f y) (hs.meas y)).comp
              (measurable_id.prodMk (measurable_slope.comp
                ((measurable_const : Measurable fun _ : E 2 ↦ B).prodMk measurable_id)))))
      have hpt : ∀ w' : E 2,
          (wbox 2).indicator (fun w' ↦
            {p : E 2 × Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) p.1 (slope p.2 p.1)}.indicator
              (fun p ↦ ENNReal.ofReal (f x p.2)) (w', B)) w' =
          SB.indicator (fun _ ↦ ENNReal.ofReal (f x B)) w' := fun w' ↦ by
        by_cases hw' : w' ∈ wbox 2
        · by_cases hc : h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')
          · have hmem : w' ∈ SB := ⟨hw', hc⟩
            simp [hw', hc, hmem]
          · have hmem : w' ∉ SB := fun hm ↦ hc hm.2
            simp [hw', hc, hmem]
        · have hmem : w' ∉ SB := fun hm ↦ hw' hm.1
          simp [hw', hmem]
      simp_rw [hpt]
      exact lintegral_indicator_const hSB_meas _
    calc ∫⁻ w, ∫⁻ w', ∫⁻ A, Φ A w w'
        ≤ ∫⁻ w, ∫⁻ w', (wbox 2).indicator (fun w' ↦
            K6 * ∫⁻ v, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
              (fun _ ↦ ∫⁻ B : Mat 3 2,
                {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                  (fun B ↦ ENNReal.ofReal (f x B)) B) (w, v)) w' :=
          lintegral_mono fun w ↦ lintegral_mono (hinner_ww' w)
      _ = ∫⁻ w, K6 * ∫⁻ w' in wbox 2, ∫⁻ v,
            {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
              (fun _ ↦ ∫⁻ B : Mat 3 2,
                {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                  (fun B ↦ ENNReal.ofReal (f x B)) B) (w, v) := by
          refine lintegral_congr fun w ↦ ?_
          rw [lintegral_indicator (measurableSet_wbox 2), lintegral_const_mul' K6 _ hK6_ne]
      _ = K6 * ∫⁻ w, ∫⁻ v,
            {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
              (fun _ ↦ ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) *
                volume {w' : E 2 | w' ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}) (w, v) := by
          rw [lintegral_const_mul' K6 _ hK6_ne]
          congr 1
          refine lintegral_congr fun w ↦ ?_
          have hsw_meas : Measurable fun p : E 2 × E 2 ↦
              {q : E 2 × E 2 | AdmL a D C ε R h ρ X f x y q.1 q.2}.indicator
                (fun _ ↦ ∫⁻ B : Mat 3 2,
                  {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) p.1 (slope B p.1)}.indicator
                    (fun B ↦ ENNReal.ofReal (f x B)) B) (w, p.2) := by
            have hA_w : MeasurableSet {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y w p.2} :=
              (measurableSet_AdmL a D C ε R h ρ X f hs.meas x y).preimage
                ((measurable_const : Measurable fun _ : E 2 × E 2 ↦ w).prodMk measurable_snd)
            have heq : (fun p : E 2 × E 2 ↦
                  {q : E 2 × E 2 | AdmL a D C ε R h ρ X f x y q.1 q.2}.indicator
                    (fun _ ↦ ∫⁻ B : Mat 3 2,
                      {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) p.1 (slope B p.1)}.indicator
                        (fun B ↦ ENNReal.ofReal (f x B)) B) (w, p.2)) =
                {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y w p.2}.indicator
                  (fun p ↦ ∫⁻ B : Mat 3 2,
                    {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) p.1 (slope B p.1)}.indicator
                      (fun B ↦ ENNReal.ofReal (f x B)) B) := by
              funext p
              by_cases hA : AdmL a D C ε R h ρ X f x y w p.2 <;> simp [hA]
            rw [heq]
            exact (hB_int_meas.comp measurable_fst).indicator hA_w
          have hsw_unc : Measurable (Function.uncurry fun (w' : E 2) (v : E 2) ↦
              {q : E 2 × E 2 | AdmL a D C ε R h ρ X f x y q.1 q.2}.indicator
                (fun _ ↦ ∫⁻ B : Mat 3 2,
                  {B : Mat 3 2 | h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')}.indicator
                    (fun B ↦ ENNReal.ofReal (f x B)) B) (w, v)) := hsw_meas
          rw [lintegral_lintegral_swap hsw_unc.aemeasurable]
          refine lintegral_congr fun v ↦ ?_
          by_cases hA : AdmL a D C ε R h ρ X f x y w v
          · have hA_mem : (w, v) ∈ {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2} := hA
            simp only [Set.indicator_of_mem hA_mem, hswap_w'B]
          · simp [hA]
  calc ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ, ∫⁻ A, ∫⁻ w, ∫⁻ w',
        (AlignedPair c₂ ε c_cone lam h f G x y).indicator
          (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
      ≤ ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ,
          ENNReal.ofReal (h ^ (3.492 - ε)) *
            (ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2) *
              ∫⁻ w, ∫⁻ v, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
                (fun _ ↦ ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) *
                  volume {w' : E 2 | w' ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')})
                (w, v)) := by
        refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
        have hmy := Finset.mem_filter.mp hy
        exact hsingle x hx y hmy.1 hmy.2.1 hmy.2.2
    _ ≤ ∑ x ∈ X, ∑ y ∈ X,
          ENNReal.ofReal (h ^ (3.492 - ε)) *
            (ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2) *
              ∫⁻ w, ∫⁻ v, {p : E 2 × E 2 | AdmL a D C ε R h ρ X f x y p.1 p.2}.indicator
                (fun _ ↦ ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) *
                  volume {w' : E 2 | w' ∈ wbox 2 ∧ h ^ (C + ε) ≤ fib1 (f y) w' (slope B w')})
                (w, v)) :=
        Finset.sum_le_sum fun x _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ X) (fun _ _ _ ↦ zero_le)
    _ = ENNReal.ofReal (h ^ (3.492 - ε)) *
          (ENNReal.ofReal (h ^ (c₂ - C - 2 * ε)) * ENNReal.ofReal ((c_cone * lam)⁻¹ ^ 2) *
            freshL a D C ε R h ρ X f) := by
        simp only [freshL, Finset.mul_sum]

/-! ### Main theorem -/

theorem line_fresh : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ ε : ℝ, 0 < ε → K₀ * ε ≤ 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ ε →
    ∀ R : ℝ, 10 ≤ R → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (a D C l c₂ h : ℝ) (X : Finset (Z 3 2))
      (f : Z 3 2 → Mat 3 2 → ℝ) (G : Z 3 2 → Set (Mat 3 2 × E 2)), h < h₀ → 0 ≤ a → a ≤ 4 →
      0 ≤ D → D ≤ 6 → 0 ≤ C → C ≤ 10 → 1 / 10 ≤ l → l ≤ 5 → 0 ≤ c₂ → c₂ ≤ 10 →
      LineScale a D C l c₂ ε η R h X f G →
      ∃ ρ : ℝ, h ^ (99 / 100 : ℝ) ≤ ρ ∧ ρ ≤ 4 * R ∧ h / ρ ≤ h ^ (l - K₀ * ε) ∧
        ENNReal.ofReal (h ^ (C - c₂ - l + K₀ * ε)) ≤ freshL a D C ε R h ρ X f := by
  obtain ⟨c_cone, hc_pos, hcone⟩ := cone_pairs
  refine ⟨20, by norm_num, fun ε hε hε_small η hη hηε R hR ↦ ?_⟩
  set C_step5 : ℝ := 64 * 16384 * 343 * 45 ^ (3.492 : ℝ)
  have hC5_pos : 0 < C_step5 := by positivity
  obtain ⟨h₁, hh₁, hp1⟩ := exists_h_rpow_le (c := c_cone / 640000) (δ := 7 * η) (by positivity) (by positivity)
  obtain ⟨h₂, hh₂, hp2⟩ := exists_h_rpow_le
    (c := (c_cone / 160000) ^ 2 / (1024 * (3 * R) ^ 4)) (δ := ε) (by positivity) hε
  obtain ⟨h₃, hh₃, hp3⟩ := exists_h_rpow_le (c := 1 / 2048) (δ := 1 / 20) (by norm_num) (by norm_num)
  obtain ⟨h₄, hh₄, hp4⟩ := exists_h_log_le (A := 2 * R) (ε := ε) (by linarith) hε
  obtain ⟨h₅, hh₅, hp5⟩ := exists_h_rpow_le (c := 1 / 32) (δ := 1 / 100) (by norm_num) (by norm_num)
  obtain ⟨h₆, hh₆, hp6⟩ := exists_h_rpow_le (c := C_step5⁻¹) (δ := ε) (inv_pos.mpr hC5_pos) hε
  obtain ⟨h₇, hh₇, hp7⟩ := exists_h_rpow_le (c := (c_cone / 200) ^ 2) (δ := ε) (by positivity) hε
  set h₀ : ℝ := min (min (min h₁ h₂) (min h₃ h₄)) (min (min h₅ h₆) (min h₇ (1 / 45)))
  have hh₀ : 0 < h₀ := by
    refine lt_min (lt_min (lt_min hh₁ hh₂) (lt_min hh₃ hh₄))
      (lt_min (lt_min hh₅ hh₆) (lt_min hh₇ (by norm_num)))
  refine ⟨h₀, hh₀, fun a D C l c₂ h X f G hh_lt ha0 ha4 hD0 hD6 hC0 hC10 hl0 hl5 hc₂0 hc₂10 hs ↦ ?_⟩
  have hh : 0 < h := hs.h_pos
  have hh1 : h < 1 := hs.h_lt
  have hlt1 : h < h₁ := lt_of_lt_of_le hh_lt
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hlt2 : h < h₂ := lt_of_lt_of_le hh_lt
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hlt3 : h < h₃ := lt_of_lt_of_le hh_lt
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlt4 : h < h₄ := lt_of_lt_of_le hh_lt
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hlt5 : h < h₅ := lt_of_lt_of_le hh_lt
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hlt6 : h < h₆ := lt_of_lt_of_le hh_lt
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hlt7 : h < h₇ := lt_of_lt_of_le hh_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h45 : 45 * h ≤ 1 := by
    have hlt45 : h < 1 / 45 := lt_of_lt_of_le hh_lt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  set lam : ℝ := h ^ η / 200
  have hlam_pos : 0 < lam := div_pos (Real.rpow_pos_of_pos hh η) (by norm_num)
  -- Step 1 & Step 2
  have hsmall_exc : 4 * h ^ (7 * η) ≤ c_cone / 160000 := by
    have := hp1 h hh hlt1
    linarith
  have hM_good := step2_good_pair_mass hs hc_pos hcone hsmall_exc
  -- Step 3
  have hI_all_raw := step3_pairs_mass hR hs (by positivity) hM_good
  set I_all : ℝ≥0∞ := ∑ x ∈ X, ∑ y ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ w',
    (AlignedPair c₂ ε c_cone lam h f G x y).indicator
      (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
  have hI_all : ENNReal.ofReal (h ^ (3.492 - l + 8 * ε)) ≤ I_all := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hI_all_raw
    have hstep2_const : h ^ ε ≤ (c_cone / 160000) ^ 2 / (1024 * (3 * R) ^ 4) := hp2 h hh hlt2
    have hexp_le : h ^ (3.492 - l + 7 * ε) ≤ h ^ (3.492 - l + ε + 6 * η) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)
    have hpow_sq : (c_cone / 160000 * h ^ (3 * η)) ^ 2 / (1024 * (3 * R) ^ 4) *
        h ^ (3.492 - l + ε) =
        ((c_cone / 160000) ^ 2 / (1024 * (3 * R) ^ 4)) * h ^ (3.492 - l + ε + 6 * η) := by
      have h6 : (h ^ (3 * η)) ^ 2 * h ^ (3.492 - l + ε) = h ^ (3.492 - l + ε + 6 * η) := by
        rw [sq, ← Real.rpow_add hh, ← Real.rpow_add hh]; ring_nf
      calc (c_cone / 160000 * h ^ (3 * η)) ^ 2 / (1024 * (3 * R) ^ 4) * h ^ (3.492 - l + ε)
          = ((c_cone / 160000) ^ 2 / (1024 * (3 * R) ^ 4)) *
              ((h ^ (3 * η)) ^ 2 * h ^ (3.492 - l + ε)) := by ring
        _ = ((c_cone / 160000) ^ 2 / (1024 * (3 * R) ^ 4)) * h ^ (3.492 - l + ε + 6 * η) := by
            rw [h6]
    rw [hpow_sq]
    have hsplit : h ^ (3.492 - l + 8 * ε) = h ^ ε * h ^ (3.492 - l + 7 * ε) := by
      rw [← Real.rpow_add hh]; ring_nf
    rw [hsplit]
    exact mul_le_mul hstep2_const hexp_le (Real.rpow_nonneg hh.le _) (by positivity)
  -- Step 4: remove short pairs and dyadic pigeonhole
  set I_short : ℝ≥0∞ := ∑ x ∈ X, ∑ y ∈ X with ‖y - x‖ ≤ h ^ (99 / 100 : ℝ), ∫⁻ A, ∫⁻ w, ∫⁻ w',
    (AlignedPair c₂ ε c_cone lam h f G x y).indicator
      (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
  set I_long : ℝ≥0∞ := ∑ x ∈ X, ∑ y ∈ X with h ^ (99 / 100 : ℝ) < ‖y - x‖, ∫⁻ A, ∫⁻ w, ∫⁻ w',
    (AlignedPair c₂ ε c_cone lam h f G x y).indicator
      (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
  have hI_split : I_all = I_short + I_long := by
    simp only [I_all, I_short, I_long, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpart := (Finset.sum_filter_add_sum_filter_not X (fun y ↦ ‖y - x‖ ≤ h ^ (99 / 100 : ℝ))
      (fun y ↦ ∫⁻ A, ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
        (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w'))).symm
    refine hpart.trans ?_
    congr 1
    exact Finset.sum_congr (Finset.filter_congr fun y _ ↦ not_le) fun _ _ ↦ rfl
  have hI_short_half : I_short ≤ ENNReal.ofReal (h ^ (3.492 - l + 8 * ε) / 2) := by
    refine (step4_short_pairs_le hs).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow3 : h ^ (1 / 20 : ℝ) ≤ 1 / 2048 := hp3 h hh hlt3
    have hexp : (3.492 - l + 8 * ε) + 1 / 20 ≤ 3.45708 - ε := by linarith
    have hle : h ^ (3.45708 - ε) ≤ h ^ (1 / 20 : ℝ) * h ^ (3.492 - l + 8 * ε) := by
      have := Real.rpow_le_rpow_of_exponent_ge hh hh1.le hexp
      rw [Real.rpow_add hh, mul_comm] at this
      exact this
    have hnn : 0 ≤ h ^ (3.492 - l + 8 * ε) := Real.rpow_nonneg hh.le _
    nlinarith
  have hI_long : ENNReal.ofReal (h ^ (3.492 - l + 8 * ε) / 2) ≤ I_long :=
    ofReal_half_le_of_le_add (Real.rpow_nonneg hh.le _) (hI_split ▸ hI_all) hI_short_half
  have h99_pos : 0 < h ^ (99 / 100 : ℝ) := Real.rpow_pos_of_pos hh _
  have h99_le_2R : h ^ (99 / 100 : ℝ) ≤ 2 * R := by
    have h1 : h ^ (99 / 100 : ℝ) ≤ 1 := Real.rpow_le_one hh.le hh1.le (by norm_num)
    linarith
  set N : ℕ := ⌊Real.log (2 * R / h ^ (99 / 100 : ℝ)) / Real.log 2⌋₊ + 1
  have hcov := dyadic_cover h99_pos h99_le_2R
  set I_dyad : ℝ → ℝ≥0∞ := fun ρ ↦
    ∑ x ∈ X, ∑ y ∈ X with ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ, ∫⁻ A, ∫⁻ w, ∫⁻ w',
      (AlignedPair c₂ ε c_cone lam h f G x y).indicator
        (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
  have hlong_le_sum : I_long ≤ ∑ k ∈ Finset.range N, I_dyad ((2 : ℝ) ^ k * h ^ (99 / 100 : ℝ)) := by
    simp only [I_long, I_dyad]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [Finset.sum_filter]
    have hrhs_eq : ∑ k ∈ Finset.range N,
        ∑ y ∈ X with (2 : ℝ) ^ k * h ^ (99 / 100 : ℝ) ≤ ‖y - x‖ ∧
          ‖y - x‖ ≤ 2 * ((2 : ℝ) ^ k * h ^ (99 / 100 : ℝ)),
          ∫⁻ A, ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
            (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') =
        ∑ y ∈ X, ∑ k ∈ Finset.range N,
          if (2 : ℝ) ^ k * h ^ (99 / 100 : ℝ) ≤ ‖y - x‖ ∧
              ‖y - x‖ ≤ 2 * ((2 : ℝ) ^ k * h ^ (99 / 100 : ℝ)) then
            ∫⁻ A, ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
              (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
          else 0 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hrhs_eq]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    by_cases hlt : h ^ (99 / 100 : ℝ) < ‖y - x‖
    · simp only [if_pos hlt]
      have h2R : ‖y - x‖ ≤ 2 * R := by
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
          _ ≤ R + R := add_le_add (hs.bounded y hy) (hs.bounded x hx)
          _ = 2 * R := by ring
      obtain ⟨k, hkN, hk1, hk2⟩ := hcov.2.1 ‖y - x‖ hlt.le h2R
      have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hkN
      calc ∫⁻ A, ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
              (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w')
          = (if (2 : ℝ) ^ k * h ^ (99 / 100 : ℝ) ≤ ‖y - x‖ ∧
                ‖y - x‖ ≤ 2 * ((2 : ℝ) ^ k * h ^ (99 / 100 : ℝ)) then
              ∫⁻ A, ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') else 0) := by
            simp [hk1, hk2]
        _ ≤ ∑ j ∈ Finset.range N,
              if (2 : ℝ) ^ j * h ^ (99 / 100 : ℝ) ≤ ‖y - x‖ ∧
                  ‖y - x‖ ≤ 2 * ((2 : ℝ) ^ j * h ^ (99 / 100 : ℝ)) then
                ∫⁻ A, ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                  (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') else 0 :=
            Finset.single_le_sum (f := fun j : ℕ ↦
              if (2 : ℝ) ^ j * h ^ (99 / 100 : ℝ) ≤ ‖y - x‖ ∧
                  ‖y - x‖ ≤ 2 * ((2 : ℝ) ^ j * h ^ (99 / 100 : ℝ)) then
                ∫⁻ A, ∫⁻ w, ∫⁻ w', (AlignedPair c₂ ε c_cone lam h f G x y).indicator
                  (fun p ↦ ENNReal.ofReal (f x p.1 * f y p.1)) (A, w, w') else 0)
              (fun _ _ ↦ zero_le) hmem
    · simp [hlt]
  have hN_ne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨k, hk_mem, hk_max⟩ :=
    finset_sum_le_card_mul_exists (Finset.range N) hN_ne
      (fun k ↦ I_dyad ((2 : ℝ) ^ k * h ^ (99 / 100 : ℝ)))
  have hk_lt : k < N := Finset.mem_range.mp hk_mem
  set ρ : ℝ := (2 : ℝ) ^ k * h ^ (99 / 100 : ℝ)
  have hρ_lo : h ^ (99 / 100 : ℝ) ≤ ρ := (hcov.1 k hk_lt).1
  have hρ_hi : ρ ≤ 2 * R := (hcov.1 k hk_lt).2
  have hN_le : 2 * (N : ℝ) ≤ h ^ (-ε) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hh_le_99 : h ≤ h ^ (99 / 100 : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by norm_num : (99 / 100 : ℝ) ≤ 1)
    have hdiv_le : 2 * R / h ^ (99 / 100 : ℝ) ≤ 2 * R / h :=
      div_le_div_of_nonneg_left (by linarith) hh hh_le_99
    have hlog_le : Real.log (2 * R / h ^ (99 / 100 : ℝ)) ≤ Real.log (2 * R / h) :=
      Real.log_le_log (div_pos (by linarith) h99_pos) hdiv_le
    have hN_log : (N : ℝ) ≤ Real.log (2 * R / h) / Real.log 2 + 1 := by
      have h1 := hcov.2.2
      have h2 := div_le_div_of_nonneg_right hlog_le hlog2.le
      linarith
    have h4 := hp4 h hh hlt4
    linarith
  have hI_dyad : ENNReal.ofReal (h ^ (3.492 - l + 9 * ε)) ≤ I_dyad ρ := by
    have h1 : ENNReal.ofReal (h ^ (3.492 - l + 8 * ε) / 2) ≤ (N : ℝ≥0∞) * I_dyad ρ := by
      have hcard : ((Finset.range N).card : ℝ≥0∞) = (N : ℝ≥0∞) := by simp
      exact hI_long.trans (hlong_le_sum.trans (hcard ▸ hk_max))
    have hN_enn : (N : ℝ≥0∞) ≤ ENNReal.ofReal (h ^ (-ε) / 2) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ENNReal.ofReal (h ^ (3.492 - l + 8 * ε) / 2) ≤
        ENNReal.ofReal (h ^ (-ε) / 2) * I_dyad ρ :=
      h1.trans (ennreal_mul_le_mul_right hN_enn _)
    have h3 := ennreal_mul_le_mul_left h2 (ENNReal.ofReal (2 * h ^ ε))
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)] at h3
    have hprod1 : 2 * h ^ ε * (h ^ (-ε) / 2) = 1 := by
      have hinv : h ^ ε * h ^ (-ε) = 1 := by
        rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
      linarith [show 2 * h ^ ε * (h ^ (-ε) / 2) = h ^ ε * h ^ (-ε) by ring]
    have hprod2 : 2 * h ^ ε * (h ^ (3.492 - l + 8 * ε) / 2) = h ^ (3.492 - l + 9 * ε) := by
      have hadd : h ^ ε * h ^ (3.492 - l + 8 * ε) = h ^ (3.492 - l + 9 * ε) := by
        rw [← Real.rpow_add hh]; ring_nf
      linarith [show 2 * h ^ ε * (h ^ (3.492 - l + 8 * ε) / 2) =
        h ^ ε * h ^ (3.492 - l + 8 * ε) by ring]
    rw [hprod1, hprod2, ENNReal.ofReal_one, one_mul] at h3
    exact h3
  -- Step 5: upper bound on h / ρ
  have h32 : 32 * h ≤ ρ := by
    have h5 : h ^ (1 / 100 : ℝ) ≤ 1 / 32 := hp5 h hh hlt5
    have hsplit : h = h ^ (1 / 100 : ℝ) * h ^ (99 / 100 : ℝ) := by
      rw [← Real.rpow_add hh, show (1 / 100 : ℝ) + 99 / 100 = 1 by norm_num, Real.rpow_one]
    nlinarith [h99_pos]
  have hρ_pos : 0 < ρ := by linarith
  have hstep5 := step5_dyad_upper h45 h32 hs (c_cone := c_cone) (lam := lam)
  have hhrho : h / ρ ≤ h ^ (l - 20 * ε) := by
    have hreal : h ^ (3.492 - l + 9 * ε) ≤ C_step5 * (ρ / h) * h ^ (3.492 - ε) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hI_dyad.trans hstep5)
    have hmul : h ^ (3.492 - l + 9 * ε) * (h / ρ) ≤ C_step5 * h ^ (3.492 - ε) := by
      have h1 := mul_le_mul_of_nonneg_right hreal (by positivity : 0 ≤ h / ρ)
      have h2 : C_step5 * (ρ / h) * h ^ (3.492 - ε) * (h / ρ) = C_step5 * h ^ (3.492 - ε) := by
        field_simp [hh.ne', hρ_pos.ne']
      linarith
    have hsplit : h ^ (3.492 - ε) = h ^ (3.492 - l + 9 * ε) * h ^ (l - 10 * ε) := by
      rw [← Real.rpow_add hh]; ring_nf
    rw [hsplit] at hmul
    have hcancel : h / ρ ≤ C_step5 * h ^ (l - 10 * ε) := by
      have hpos : 0 < h ^ (3.492 - l + 9 * ε) := Real.rpow_pos_of_pos hh _
      have hmul' : h ^ (3.492 - l + 9 * ε) * (h / ρ) ≤
          h ^ (3.492 - l + 9 * ε) * (C_step5 * h ^ (l - 10 * ε)) :=
        hmul.trans_eq (by ring)
      exact le_of_mul_le_mul_left hmul' hpos
    have hC5_le : C_step5 ≤ h ^ (-ε) := by
      have h6 : h ^ ε ≤ C_step5⁻¹ := hp6 h hh hlt6
      have h7 : C_step5 * h ^ ε ≤ 1 := by
        calc C_step5 * h ^ ε ≤ C_step5 * C_step5⁻¹ := mul_le_mul_of_nonneg_left h6 hC5_pos.le
          _ = 1 := mul_inv_cancel₀ hC5_pos.ne'
      have h8 := mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hh.le (-ε))
      have h9 : h ^ ε * h ^ (-ε) = 1 := by
        rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
      linarith [show C_step5 * h ^ ε * h ^ (-ε) = C_step5 by rw [mul_assoc, h9, mul_one]]
    calc h / ρ ≤ C_step5 * h ^ (l - 10 * ε) := hcancel
      _ ≤ h ^ (-ε) * h ^ (l - 10 * ε) :=
          mul_le_mul_of_nonneg_right hC5_le (Real.rpow_nonneg hh.le _)
      _ = h ^ (l - 11 * ε) := by rw [← Real.rpow_add hh]; ring_nf
      _ ≤ h ^ (l - 20 * ε) := Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)
  -- Step 6: lower bound on freshL
  have hstep6 := step6_freshL_bound hs (mul_pos hc_pos hlam_pos) (ρ := ρ)
  have hfresh : ENNReal.ofReal (h ^ (C - c₂ - l + 20 * ε)) ≤ freshL a D C ε R h ρ X f := by
    have hcomb : ENNReal.ofReal (h ^ (3.492 - l + 9 * ε)) ≤
        ENNReal.ofReal (h ^ (3.492 - ε) * h ^ (c₂ - C - 2 * ε) * (c_cone * lam)⁻¹ ^ 2) *
          freshL a D C ε R h ρ X f := by
      refine (hI_dyad.trans hstep6).trans (le_of_eq ?_)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _),
        ← ENNReal.ofReal_mul (by positivity)]
    set B : ℝ := h ^ (-(3.492 - ε)) * h ^ (C - c₂ + 2 * ε) * (c_cone * lam) ^ 2
    have hB_pos : 0 < B := by positivity
    have hmul := ennreal_mul_le_mul_left hcomb (ENNReal.ofReal B)
    rw [← ENNReal.ofReal_mul hB_pos.le, ← mul_assoc, ← ENNReal.ofReal_mul hB_pos.le] at hmul
    have hBA : B * (h ^ (3.492 - ε) * h ^ (c₂ - C - 2 * ε) * (c_cone * lam)⁻¹ ^ 2) = 1 := by
      have h1 : h ^ (-(3.492 - ε)) * h ^ (3.492 - ε) = 1 := by
        rw [← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero]
      have h2 : h ^ (C - c₂ + 2 * ε) * h ^ (c₂ - C - 2 * ε) = 1 := by
        rw [← Real.rpow_add hh, show (C - c₂ + 2 * ε) + (c₂ - C - 2 * ε) = 0 by ring,
          Real.rpow_zero]
      have h3 : (c_cone * lam) ^ 2 * (c_cone * lam)⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (mul_pos hc_pos hlam_pos).ne', one_pow]
      calc B * (h ^ (3.492 - ε) * h ^ (c₂ - C - 2 * ε) * (c_cone * lam)⁻¹ ^ 2)
          = (h ^ (-(3.492 - ε)) * h ^ (3.492 - ε)) *
            (h ^ (C - c₂ + 2 * ε) * h ^ (c₂ - C - 2 * ε)) *
            ((c_cone * lam) ^ 2 * (c_cone * lam)⁻¹ ^ 2) := by simp only [B]; ring
        _ = 1 := by rw [h1, h2, h3]; ring
    rw [hBA, ENNReal.ofReal_one, one_mul] at hmul
    refine (ENNReal.ofReal_le_ofReal ?_).trans hmul
    have h7 : h ^ ε ≤ (c_cone / 200) ^ 2 := hp7 h hh hlt7
    have hB_lhs : B * h ^ (3.492 - l + 9 * ε) =
        (c_cone / 200) ^ 2 * h ^ (C - c₂ - l + 12 * ε + 2 * η) := by
      have hexp1 : h ^ (-(3.492 - ε)) * h ^ (C - c₂ + 2 * ε) * (h ^ η) ^ 2 *
          h ^ (3.492 - l + 9 * ε) = h ^ (C - c₂ - l + 12 * ε + 2 * η) := by
        rw [sq, ← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hh]
        congr 1; ring
      calc B * h ^ (3.492 - l + 9 * ε)
          = (c_cone / 200) ^ 2 *
            (h ^ (-(3.492 - ε)) * h ^ (C - c₂ + 2 * ε) * (h ^ η) ^ 2 *
              h ^ (3.492 - l + 9 * ε)) := by simp only [B, lam]; ring
        _ = (c_cone / 200) ^ 2 * h ^ (C - c₂ - l + 12 * ε + 2 * η) := by rw [hexp1]
    rw [hB_lhs]
    have hle1 : h ^ (C - c₂ - l + 20 * ε) ≤ h ^ (C - c₂ - l + 15 * ε) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)
    have hle2 : h ^ (C - c₂ - l + 14 * ε) ≤ h ^ (C - c₂ - l + 12 * ε + 2 * η) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)
    have hsplit : h ^ (C - c₂ - l + 15 * ε) = h ^ ε * h ^ (C - c₂ - l + 14 * ε) := by
      rw [← Real.rpow_add hh]; ring_nf
    calc h ^ (C - c₂ - l + 20 * ε)
        ≤ h ^ ε * h ^ (C - c₂ - l + 14 * ε) := hsplit ▸ hle1
      _ ≤ (c_cone / 200) ^ 2 * h ^ (C - c₂ - l + 12 * ε + 2 * η) :=
          mul_le_mul h7 hle2 (Real.rpow_nonneg hh.le _) (by positivity)
  exact ⟨ρ, hρ_lo, by linarith, hhrho, hfresh⟩

end KPlane
