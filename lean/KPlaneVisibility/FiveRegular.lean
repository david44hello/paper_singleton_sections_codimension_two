-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.BaseExponent
public import KPlaneVisibility.UpperBase
public import KPlaneVisibility.Stratum

/-!
# The spatial exponent and uniform bounds (Section 9.2)

After a restriction the average has ball exponent close to `4.984` and all projected tests have ball exponent close to `1.984`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-! ### Basic real and geometric helpers -/

private lemma inv_two_pow_pos (i : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity

private lemma inv_two_pow_le_one (i : ℕ) : (2 : ℝ)⁻¹ ^ i ≤ 1 := by
  calc (2 : ℝ)⁻¹ ^ i ≤ (1 : ℝ) ^ i := by gcongr; norm_num
    _ = 1 := one_pow _

private lemma inv_two_pow_rpow_eq (i : ℕ) (x : ℝ) :
    ((2 : ℝ)⁻¹ ^ i) ^ x = (2 : ℝ) ^ (-(i : ℝ) * x) := by
  have h1 : (2 : ℝ)⁻¹ ^ i = (2 : ℝ) ^ (-(i : ℝ)) := by
    rw [inv_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

private lemma inv_four_pow_eq (i : ℕ) :
    (4 : ℝ)⁻¹ ^ i = ((2 : ℝ)⁻¹ ^ i) ^ (2 : ℝ) := by
  rw [inv_two_pow_rpow_eq, inv_pow, ← Real.rpow_natCast (4 : ℝ) i,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

private lemma geom_sum_quarter_le (n : ℕ) :
    ∑ k ∈ Finset.range n, ((4 : ℝ)⁻¹) ^ k ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num : (4 : ℝ)⁻¹ ≠ 1)]
  have h0 : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ n := by positivity
  have h1 : (((4 : ℝ)⁻¹) ^ n - 1) / ((4 : ℝ)⁻¹ - 1) = (4 / 3) * (1 - ((4 : ℝ)⁻¹) ^ n) := by ring
  linarith

private lemma tsum_ennreal_two_neg_ne_top {δ : ℝ} (hδ : 0 < δ) :
    (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ))) ≠ ⊤ := by
  let r : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-δ))
  have hr_lt : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hterm : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) = r ^ j := by
    intro j
    have hpow : (2 : ℝ) ^ (-(j : ℝ) * δ) = ((2 : ℝ) ^ (-δ)) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hpow, ENNReal.ofReal_pow (by positivity)]
  simp_rw [hterm, ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr_lt).ne'

private lemma exp_le_of_frequently {c M a b : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (h : ∃ᶠ i : ℕ in atTop, c * ((2 : ℝ)⁻¹ ^ i) ^ a ≤ M * ((2 : ℝ)⁻¹ ^ i) ^ b) :
    b ≤ a := by
  by_contra hlt
  push_neg at hlt
  have hba : 0 < b - a := by linarith
  have hq : 1 < (2 : ℝ) ^ (b - a) := Real.one_lt_rpow (by norm_num) hba
  have htend : Tendsto (fun i : ℕ ↦ ((2 : ℝ) ^ (b - a)) ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  have hev : ∀ᶠ i : ℕ in atTop, M / c < ((2 : ℝ) ^ (b - a)) ^ i :=
    htend.eventually (Filter.eventually_gt_atTop (M / c))
  obtain ⟨i, hi, hbig⟩ := (h.and_eventually hev).exists
  have hpow : ((2 : ℝ) ^ (b - a)) ^ i = ((2 : ℝ)⁻¹ ^ i) ^ a / ((2 : ℝ)⁻¹ ^ i) ^ b := by
    rw [inv_two_pow_rpow_eq, inv_two_pow_rpow_eq, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hpos : 0 < ((2 : ℝ)⁻¹ ^ i) ^ b := Real.rpow_pos_of_pos (inv_two_pow_pos i) _
  have hle : ((2 : ℝ) ^ (b - a)) ^ i ≤ M / c := by
    rw [hpow, div_le_div_iff₀ hpos hc]
    linarith
  linarith

private lemma exists_dyadic_bracket_ge {n₀ : ℕ} {t : ℝ} (ht : 0 < t)
    (htn : t ≤ (2 : ℝ)⁻¹ ^ n₀) :
    ∃ j : ℕ, n₀ ≤ j ∧ (2 : ℝ)⁻¹ ^ (j + 1) < t ∧ t ≤ (2 : ℝ)⁻¹ ^ j := by
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < t := by
    have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (htend.eventually (Iio_mem_nhds ht)).exists
  classical
  let m := Nat.find hex
  have hm_lt : (2 : ℝ)⁻¹ ^ m < t := Nat.find_spec hex
  have hm_gt : n₀ < m := by
    by_contra hle
    push_neg at hle
    have hpow : (2 : ℝ)⁻¹ ^ n₀ ≤ (2 : ℝ)⁻¹ ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    linarith
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · have hsucc : m - 1 + 1 = m := by omega
    rw [hsucc]
    exact hm_lt
  · have hnot : ¬ (2 : ℝ)⁻¹ ^ (m - 1) < t := Nat.find_min hex (by omega)
    exact not_lt.mp hnot

private lemma sum_sqrt_le {ι : Type*} (Q : Finset ι) (x : ι → ℝ) (hx : ∀ q ∈ Q, 0 ≤ x q) :
    ∑ q ∈ Q, √(x q) ≤ √((Q.card : ℝ) * ∑ q ∈ Q, x q) := by
  have h0 : 0 ≤ ∑ q ∈ Q, √(x q) := Finset.sum_nonneg fun q _ ↦ Real.sqrt_nonneg _
  rw [← Real.sqrt_sq h0]
  apply Real.sqrt_le_sqrt
  have hnonneg : (0 : ℝ) ≤ ∑ p ∈ Q, ∑ q ∈ Q, (√(x p) - √(x q)) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  have h1 : ∀ p ∈ Q, ∑ q ∈ Q, (√(x p) - √(x q)) ^ 2 =
      (Q.card : ℝ) * √(x p) ^ 2 - 2 * √(x p) * (∑ q ∈ Q, √(x q)) + ∑ q ∈ Q, √(x q) ^ 2 := by
    intro p _
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hexp : ∑ p ∈ Q, ∑ q ∈ Q, (√(x p) - √(x q)) ^ 2 =
      2 * ((Q.card : ℝ) * ∑ p ∈ Q, √(x p) ^ 2 - (∑ p ∈ Q, √(x p)) ^ 2) := by
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsq : ∑ p ∈ Q, √(x p) ^ 2 = ∑ p ∈ Q, x p :=
    Finset.sum_congr rfl fun p hp ↦ Real.sq_sqrt (hx p hp)
  rw [hsq] at hexp
  linarith

/-! ### Finite differences `dop` solver -/

private lemma dop_add (M : ℕ) (a b : ℕ → ℝ) (i : ℕ) :
    dop M (fun l ↦ a l + b l) i = dop M a i + dop M b i := by
  induction M generalizing i with
  | zero => rfl
  | succ j ih =>
    change dop j (fun l ↦ a l + b l) (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j (fun l ↦ a l + b l) i = _
    rw [ih (i + 1), ih i]
    change _ = (dop j a (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j a i) +
      (dop j b (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j b i)
    ring

private lemma dop_zero_fun (M i : ℕ) : dop M (fun _ ↦ (0 : ℝ)) i = 0 := by
  induction M generalizing i with
  | zero => rfl
  | succ j ih =>
    change dop j (fun _ ↦ (0 : ℝ)) (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j (fun _ ↦ (0 : ℝ)) i = 0
    rw [ih (i + 1), ih i]
    ring

private lemma dop_finset_sum {ι : Type*} (M : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) (i : ℕ) :
    dop M (fun l ↦ ∑ q ∈ s, f q l) i = ∑ q ∈ s, dop M (f q) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dop_zero_fun]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [dop_add, ih]

private lemma abs_dop_le_of_bdd (a : ℕ → ℝ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (ha : ∀ l, |a l| ≤ A₀) :
    ∀ j i, |dop j a i| ≤ (2 : ℝ) ^ j * A₀ := by
  intro j
  induction j with
  | zero => intro i; simpa [dop] using ha i
  | succ j ih =>
    intro i
    change |dop j a (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j a i| ≤ _
    have hu : (4 : ℝ)⁻¹ ^ j ≤ 1 := by
      calc (4 : ℝ)⁻¹ ^ j ≤ (1 : ℝ) ^ j := by gcongr; norm_num
        _ = 1 := one_pow _
    have hu0 : 0 ≤ (4 : ℝ)⁻¹ ^ j := by positivity
    calc |dop j a (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j a i|
        ≤ |dop j a (i + 1)| + |(4 : ℝ)⁻¹ ^ j * dop j a i| := abs_sub _ _
      _ = |dop j a (i + 1)| + (4 : ℝ)⁻¹ ^ j * |dop j a i| := by rw [abs_mul, abs_of_nonneg hu0]
      _ ≤ (2 : ℝ) ^ j * A₀ + 1 * ((2 : ℝ) ^ j * A₀) := by
          gcongr
          · exact ih (i + 1)
          · exact ih i
      _ = (2 : ℝ) ^ (j + 1) * A₀ := by ring

private lemma dop_fwd_eq (j : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    dop j a n = ((4 : ℝ)⁻¹ ^ j) ^ n * dop j a 0 +
      ∑ k ∈ Finset.range n, ((4 : ℝ)⁻¹ ^ j) ^ (n - 1 - k) * dop (j + 1) a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : dop j a (n + 1) = (4 : ℝ)⁻¹ ^ j * dop j a n + dop (j + 1) a n := by
      change dop j a (n + 1) = (4 : ℝ)⁻¹ ^ j * dop j a n +
        (dop j a (n + 1) - (4 : ℝ)⁻¹ ^ j * dop j a n)
      ring
    rw [hstep, ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_add, Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range n,
        (4 : ℝ)⁻¹ ^ j * (((4 : ℝ)⁻¹ ^ j) ^ (n - 1 - k) * dop (j + 1) a k) =
        ∑ k ∈ Finset.range n, ((4 : ℝ)⁻¹ ^ j) ^ (n - k) * dop (j + 1) a k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have heq : n - k = (n - 1 - k) + 1 := by omega
      rw [heq, pow_succ']
      ring
    rw [hsum, pow_succ']
    ring

private lemma dop_bound_step {j : ℕ} {a g : ℕ → ℝ} {D₀ K : ℝ}
    (hD₀ : 0 ≤ D₀) (hK : 0 ≤ K) (hg : ∀ k, 0 ≤ g k)
    (ha0 : |dop j a 0| ≤ D₀)
    (hnext : ∀ m, |dop (j + 1) a m| ≤ K * (D₀ * ((4 : ℝ)⁻¹ ^ (j + 1)) ^ m +
      ∑ k ∈ Finset.range m, ((4 : ℝ)⁻¹ ^ (j + 1)) ^ (m - 1 - k) * g k)) :
    ∀ n, |dop j a n| ≤ (1 + K * (4 / 3) * (4 : ℝ) ^ j) *
      (D₀ * ((4 : ℝ)⁻¹ ^ j) ^ n +
        ∑ k ∈ Finset.range n, ((4 : ℝ)⁻¹ ^ j) ^ (n - 1 - k) * g k) := by
  intro n
  set u : ℝ := (4 : ℝ)⁻¹ ^ j
  set v : ℝ := (4 : ℝ)⁻¹ ^ (j + 1)
  have hu0 : 0 ≤ u := by positivity
  have hv_eq : v = u * (4 : ℝ)⁻¹ := by simp [u, v, pow_succ]
  have hu4 : (4 : ℝ) ^ j * u = 1 := by
    simp [u, ← mul_pow]
  rcases n with _ | n
  · simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
    have hK0 : 0 ≤ K * (4 / 3) * (4 : ℝ) ^ j := by positivity
    nlinarith
  · have htri : |dop j a (n + 1)| ≤ u ^ (n + 1) * |dop j a 0| +
        ∑ m ∈ Finset.range (n + 1), u ^ (n - m) * |dop (j + 1) a m| := by
      rw [dop_fwd_eq j a (n + 1)]
      simp only [Nat.add_sub_cancel]
      calc |u ^ (n + 1) * dop j a 0 + ∑ m ∈ Finset.range (n + 1), u ^ (n - m) * dop (j + 1) a m|
          ≤ |u ^ (n + 1) * dop j a 0| + |∑ m ∈ Finset.range (n + 1), u ^ (n - m) * dop (j + 1) a m| :=
            abs_add_le _ _
        _ ≤ u ^ (n + 1) * |dop j a 0| +
            ∑ m ∈ Finset.range (n + 1), |u ^ (n - m) * dop (j + 1) a m| := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
        _ = u ^ (n + 1) * |dop j a 0| +
            ∑ m ∈ Finset.range (n + 1), u ^ (n - m) * |dop (j + 1) a m| := by
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
    have hsum1 : ∑ m ∈ Finset.range (n + 1), u ^ (n - m) * v ^ m ≤
        (4 / 3) * (4 : ℝ) ^ j * u ^ (n + 1) := by
      have hterm : ∀ m ∈ Finset.range (n + 1),
          u ^ (n - m) * v ^ m = (4 : ℝ) ^ j * u ^ (n + 1) * ((4 : ℝ)⁻¹) ^ m := by
        intro m hm
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [hv_eq, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]
        rw [pow_succ', ← mul_assoc, hu4, one_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hpos : 0 ≤ (4 : ℝ) ^ j * u ^ (n + 1) := by positivity
      have hq := geom_sum_quarter_le (n + 1)
      nlinarith
    have hsum2 : ∑ m ∈ Finset.range (n + 1), u ^ (n - m) *
        (∑ k ∈ Finset.range m, v ^ (m - 1 - k) * g k) ≤
        (4 / 3) * (4 : ℝ) ^ j * ∑ k ∈ Finset.range (n + 1), u ^ (n - k) * g k := by
      have hswap : ∑ m ∈ Finset.range (n + 1), u ^ (n - m) *
          (∑ k ∈ Finset.range m, v ^ (m - 1 - k) * g k) =
          ∑ k ∈ Finset.range (n + 1),
            (∑ m ∈ Finset.range (n + 1),
              if k < m then u ^ (n - m) * v ^ (m - 1 - k) else 0) * g k := by
        have h1 : ∀ m ∈ Finset.range (n + 1),
            u ^ (n - m) * (∑ k ∈ Finset.range m, v ^ (m - 1 - k) * g k) =
            ∑ k ∈ Finset.range (n + 1),
              if k < m then u ^ (n - m) * v ^ (m - 1 - k) * g k else 0 := by
          intro m hm
          have hmn : m ≤ n + 1 := le_of_lt (Finset.mem_range.mp hm)
          rw [Finset.mul_sum]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (n + 1)).filter (· < m) = Finset.range m := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hcoeff : (∑ m ∈ Finset.range (n + 1),
          if k < m then u ^ (n - m) * v ^ (m - 1 - k) else 0) ≤
          (4 / 3) * (4 : ℝ) ^ j * u ^ (n - k) := by
        rw [← Finset.sum_filter]
        set s := (Finset.range (n + 1)).filter (k < ·)
        have hterm : ∀ m ∈ s,
            u ^ (n - m) * v ^ (m - 1 - k) = (4 : ℝ) ^ j * u ^ (n - k) * ((4 : ℝ)⁻¹) ^ (m - (k + 1)) := by
          intro m hm
          simp only [s, Finset.mem_filter, Finset.mem_range] at hm
          have heq1 : m - 1 - k = m - (k + 1) := by omega
          have heq2 : n - m + (m - (k + 1)) = n - k - 1 := by omega
          have heq3 : n - k = (n - k - 1) + 1 := by omega
          rw [heq1, hv_eq, mul_pow, ← mul_assoc, ← pow_add, heq2]
          conv_rhs => rw [heq3, pow_succ', ← mul_assoc, hu4, one_mul]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hinj : Set.InjOn (fun m ↦ m - (k + 1)) (s : Set ℕ) := by
          intro m₁ hm₁ m₂ hm₂ h
          dsimp only at h
          simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
          omega
        have himg : s.image (fun m ↦ m - (k + 1)) ⊆ Finset.range (n + 1) := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
          simp only [s, Finset.mem_filter, Finset.mem_range] at hm
          exact Finset.mem_range.mpr (by omega)
        have hq : ∑ m ∈ s, ((4 : ℝ)⁻¹) ^ (m - (k + 1)) ≤ 4 / 3 := by
          calc ∑ m ∈ s, ((4 : ℝ)⁻¹) ^ (m - (k + 1))
              = ∑ t ∈ s.image (fun m ↦ m - (k + 1)), ((4 : ℝ)⁻¹) ^ t :=
                (Finset.sum_image hinj).symm
            _ ≤ ∑ t ∈ Finset.range (n + 1), ((4 : ℝ)⁻¹) ^ t :=
                Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
            _ ≤ 4 / 3 := geom_sum_quarter_le (n + 1)
        have hpos : 0 ≤ (4 : ℝ) ^ j * u ^ (n - k) := by positivity
        nlinarith
      have hgk : 0 ≤ g k := hg k
      have hmul : (∑ m ∈ Finset.range (n + 1),
          if k < m then u ^ (n - m) * v ^ (m - 1 - k) else 0) * g k ≤
          ((4 / 3) * (4 : ℝ) ^ j * u ^ (n - k)) * g k :=
        mul_le_mul_of_nonneg_right hcoeff hgk
      linarith
    have hstep2 : ∑ m ∈ Finset.range (n + 1), u ^ (n - m) * |dop (j + 1) a m| ≤
        K * D₀ * ((4 / 3) * (4 : ℝ) ^ j * u ^ (n + 1)) +
        K * ((4 / 3) * (4 : ℝ) ^ j * ∑ k ∈ Finset.range (n + 1), u ^ (n - k) * g k) := by
      calc ∑ m ∈ Finset.range (n + 1), u ^ (n - m) * |dop (j + 1) a m|
          ≤ ∑ m ∈ Finset.range (n + 1), u ^ (n - m) *
              (K * (D₀ * v ^ m + ∑ k ∈ Finset.range m, v ^ (m - 1 - k) * g k)) :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hnext m) (pow_nonneg hu0 _)
        _ = K * D₀ * (∑ m ∈ Finset.range (n + 1), u ^ (n - m) * v ^ m) +
            K * (∑ m ∈ Finset.range (n + 1), u ^ (n - m) *
              ∑ k ∈ Finset.range m, v ^ (m - 1 - k) * g k) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ ≤ K * D₀ * ((4 / 3) * (4 : ℝ) ^ j * u ^ (n + 1)) +
            K * ((4 / 3) * (4 : ℝ) ^ j * ∑ k ∈ Finset.range (n + 1), u ^ (n - k) * g k) := by
            gcongr
    have h0 : u ^ (n + 1) * |dop j a 0| ≤ D₀ * u ^ (n + 1) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ha0 (pow_nonneg hu0 _)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), u ^ (n - k) * g k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hu0 _) (hg k)
    simp only [Nat.add_sub_cancel]
    nlinarith

private lemma dop_solve_5 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P g : ℕ → ℝ) (D₀ : ℝ), 0 ≤ D₀ →
      (∀ j < 5, |dop j P 0| ≤ D₀) →
      (∀ l, 0 ≤ g l) →
      (∀ l, |dop 5 P l| ≤ g l) →
      Summable g →
      Tendsto P atTop (𝓝 0) →
      ∀ i : ℕ, |P i| ≤ K * (D₀ * ((4 : ℝ)⁻¹) ^ i +
        ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) * g k + ∑' m : ℕ, g (i + m)) := by
  let K₄ : ℝ := 1
  let K₃ : ℝ := 1 + K₄ * (4 / 3) * (4 : ℝ) ^ (3 : ℕ)
  let K₂ : ℝ := 1 + K₃ * (4 / 3) * (4 : ℝ) ^ (2 : ℕ)
  let K₁ : ℝ := 1 + K₂ * (4 / 3) * (4 : ℝ) ^ (1 : ℕ)
  refine ⟨(16 / 3) * K₁, by positivity, ?_⟩
  intro P g D₀ hD₀ hP0 hg h5 hg_sum hP_tend i
  have h4 : ∀ n, |dop 4 P n| ≤ K₄ * (D₀ * ((4 : ℝ)⁻¹ ^ 4) ^ n +
      ∑ k ∈ Finset.range n, ((4 : ℝ)⁻¹ ^ 4) ^ (n - 1 - k) * g k) := by
    intro n
    rw [dop_fwd_eq 4 P n]
    simp only [K₄, one_mul]
    have hu0 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ 4 := by positivity
    calc |((4 : ℝ)⁻¹ ^ 4) ^ n * dop 4 P 0 +
            ∑ k ∈ Finset.range n, ((4 : ℝ)⁻¹ ^ 4) ^ (n - 1 - k) * dop 5 P k|
        ≤ |((4 : ℝ)⁻¹ ^ 4) ^ n * dop 4 P 0| +
            |∑ k ∈ Finset.range n, ((4 : ℝ)⁻¹ ^ 4) ^ (n - 1 - k) * dop 5 P k| := abs_add_le _ _
      _ ≤ D₀ * ((4 : ℝ)⁻¹ ^ 4) ^ n +
            ∑ k ∈ Finset.range n, ((4 : ℝ)⁻¹ ^ 4) ^ (n - 1 - k) * g k := by
          gcongr
          · rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hP0 4 (by omega)) (pow_nonneg hu0 _)
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
            exact mul_le_mul_of_nonneg_left (h5 k) (pow_nonneg hu0 _)
  have h3 := dop_bound_step hD₀ (by positivity : 0 ≤ K₄) hg (hP0 3 (by omega)) h4
  have h2 := dop_bound_step hD₀ (by positivity : 0 ≤ K₃) hg (hP0 2 (by omega)) h3
  have h1 := dop_bound_step hD₀ (by positivity : 0 ≤ K₂) hg (hP0 1 (by omega)) h2
  have h1' : ∀ l, |dop 1 P l| ≤ K₁ * (D₀ * ((4 : ℝ)⁻¹) ^ l +
      ∑ k ∈ Finset.range l, ((4 : ℝ)⁻¹) ^ (l - 1 - k) * g k) := by
    intro l
    simpa [K₁, pow_one] using h1 l
  have htel : ∀ N : ℕ, P i = P (i + N) - ∑ t ∈ Finset.range N, dop 1 P (i + t) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hd1 : dop 1 P (i + N) = P (i + N + 1) - P (i + N) := by
        change P (i + N + 1) - (4 : ℝ)⁻¹ ^ 0 * P (i + N) = _
        ring
      have hadd : i + (N + 1) = i + N + 1 := by omega
      rw [hadd, hd1]
      linarith
  have htail_sum : Summable (fun m : ℕ ↦ g (i + m)) :=
    hg_sum.comp_injective fun _ _ h ↦ Nat.add_left_cancel h
  set RHS : ℝ := (16 / 3) * K₁ * (D₀ * ((4 : ℝ)⁻¹) ^ i +
    ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) * g k + ∑' m : ℕ, g (i + m))
  have hboundN : ∀ N : ℕ, |P i| ≤ |P (i + N)| + RHS := by
    intro N
    have htri : |P i| ≤ |P (i + N)| + ∑ t ∈ Finset.range N, |dop 1 P (i + t)| := by
      rw [htel N]
      calc |P (i + N) - ∑ t ∈ Finset.range N, dop 1 P (i + t)|
          ≤ |P (i + N)| + |∑ t ∈ Finset.range N, dop 1 P (i + t)| := abs_sub _ _
        _ ≤ |P (i + N)| + ∑ t ∈ Finset.range N, |dop 1 P (i + t)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
    have hD_part : ∑ t ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ (i + t) ≤ (4 / 3) * ((4 : ℝ)⁻¹) ^ i := by
      have hfac : ∑ t ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ (i + t) =
          ((4 : ℝ)⁻¹) ^ i * ∑ t ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ pow_add _ _ _
      rw [hfac]
      have hq := geom_sum_quarter_le N
      have hp : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ i := by positivity
      nlinarith
    have hg_part : ∑ t ∈ Finset.range N, ∑ k ∈ Finset.range (i + t),
        ((4 : ℝ)⁻¹) ^ (i + t - 1 - k) * g k ≤
        (16 / 3) * ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) * g k +
        (4 / 3) * ∑' m : ℕ, g (i + m) := by
      have hswap : ∑ t ∈ Finset.range N, ∑ k ∈ Finset.range (i + t),
          ((4 : ℝ)⁻¹) ^ (i + t - 1 - k) * g k =
          ∑ k ∈ Finset.range (i + N),
            (∑ t ∈ Finset.range N,
              if k < i + t then ((4 : ℝ)⁻¹) ^ (i + t - 1 - k) else 0) * g k := by
        have h1 : ∀ t ∈ Finset.range N,
            ∑ k ∈ Finset.range (i + t), ((4 : ℝ)⁻¹) ^ (i + t - 1 - k) * g k =
            ∑ k ∈ Finset.range (i + N),
              if k < i + t then ((4 : ℝ)⁻¹) ^ (i + t - 1 - k) * g k else 0 := by
          intro t ht
          have htN : t < N := Finset.mem_range.mp ht
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (i + N)).filter (· < i + t) = Finset.range (i + t) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          rw [hfilt]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
      rw [hswap, Finset.sum_range_add]
      have hleft : ∑ k ∈ Finset.range i,
          (∑ t ∈ Finset.range N, if k < i + t then ((4 : ℝ)⁻¹) ^ (i + t - 1 - k) else 0) * g k ≤
          (16 / 3) * ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) * g k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hki : k < i := Finset.mem_range.mp hk
        have hcoeff : ∑ t ∈ Finset.range N,
            (if k < i + t then ((4 : ℝ)⁻¹) ^ (i + t - 1 - k) else 0) ≤
            (16 / 3) * ((4 : ℝ)⁻¹) ^ (i - k) := by
          have hterm : ∀ t ∈ Finset.range N,
              (if k < i + t then ((4 : ℝ)⁻¹) ^ (i + t - 1 - k) else 0) =
              4 * ((4 : ℝ)⁻¹) ^ (i - k) * ((4 : ℝ)⁻¹) ^ t := by
            intro t _
            rw [if_pos (by omega)]
            have heq1 : i + t - 1 - k = (i - 1 - k) + t := by omega
            have heq2 : i - k = (i - 1 - k) + 1 := by omega
            rw [heq1, pow_add]
            conv_rhs => rw [heq2, pow_succ']
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          have hq := geom_sum_quarter_le N
          have hp : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ (i - k) := by positivity
          nlinarith
        have hgk := hg k
        have hmul := mul_le_mul_of_nonneg_right hcoeff hgk
        linarith
      have hright : ∑ m ∈ Finset.range N,
          (∑ t ∈ Finset.range N,
            if i + m < i + t then ((4 : ℝ)⁻¹) ^ (i + t - 1 - (i + m)) else 0) * g (i + m) ≤
          (4 / 3) * ∑' m : ℕ, g (i + m) := by
        have hstep : ∑ m ∈ Finset.range N,
            (∑ t ∈ Finset.range N,
              if i + m < i + t then ((4 : ℝ)⁻¹) ^ (i + t - 1 - (i + m)) else 0) * g (i + m) ≤
            ∑ m ∈ Finset.range N, (4 / 3) * g (i + m) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (hg (i + m))
          rw [← Finset.sum_filter]
          set s := (Finset.range N).filter (fun t ↦ i + m < i + t)
          have hinj : Set.InjOn (fun t ↦ t - (m + 1)) (s : Set ℕ) := by
            intro t₁ ht₁ t₂ ht₂ h
            dsimp only at h
            simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
            omega
          have himg : s.image (fun t ↦ t - (m + 1)) ⊆ Finset.range N := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
            simp only [s, Finset.mem_filter, Finset.mem_range] at ht
            exact Finset.mem_range.mpr (by omega)
          have hterm : ∀ t ∈ s, ((4 : ℝ)⁻¹) ^ (i + t - 1 - (i + m)) = ((4 : ℝ)⁻¹) ^ (t - (m + 1)) := by
            intro t ht
            simp only [s, Finset.mem_filter] at ht
            congr 1; omega
          rw [Finset.sum_congr rfl hterm]
          calc ∑ t ∈ s, ((4 : ℝ)⁻¹) ^ (t - (m + 1))
              = ∑ x ∈ s.image (fun t ↦ t - (m + 1)), ((4 : ℝ)⁻¹) ^ x :=
                (Finset.sum_image hinj).symm
            _ ≤ ∑ x ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ x :=
                Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
            _ ≤ 4 / 3 := geom_sum_quarter_le N
        rw [← Finset.mul_sum] at hstep
        refine hstep.trans ?_
        exact mul_le_mul_of_nonneg_left
          (htail_sum.sum_le_tsum (Finset.range N) fun m _ ↦ hg (i + m)) (by norm_num)
      linarith
    have hsum_dop : ∑ t ∈ Finset.range N, |dop 1 P (i + t)| ≤ RHS := by
      have hK1 : 0 ≤ K₁ := by positivity
      calc ∑ t ∈ Finset.range N, |dop 1 P (i + t)|
          ≤ ∑ t ∈ Finset.range N, K₁ * (D₀ * ((4 : ℝ)⁻¹) ^ (i + t) +
              ∑ k ∈ Finset.range (i + t), ((4 : ℝ)⁻¹) ^ (i + t - 1 - k) * g k) :=
            Finset.sum_le_sum fun t _ ↦ h1' (i + t)
        _ = K₁ * (D₀ * (∑ t ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ (i + t)) +
              ∑ t ∈ Finset.range N, ∑ k ∈ Finset.range (i + t),
                ((4 : ℝ)⁻¹) ^ (i + t - 1 - k) * g k) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ K₁ * (D₀ * ((4 / 3) * ((4 : ℝ)⁻¹) ^ i) +
              ((16 / 3) * ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) * g k +
                (4 / 3) * ∑' m : ℕ, g (i + m))) := by
            gcongr
        _ ≤ RHS := by
            have hnn1 : 0 ≤ D₀ * ((4 : ℝ)⁻¹) ^ i := by positivity
            have hnn2 : 0 ≤ ∑' m : ℕ, g (i + m) := tsum_nonneg fun m ↦ hg (i + m)
            dsimp only [RHS]
            nlinarith
    linarith
  have htend_abs : Tendsto (fun N : ℕ ↦ |P (i + N)| + RHS) atTop (𝓝 (0 + RHS)) := by
    have hshift : Tendsto (fun N : ℕ ↦ P (i + N)) atTop (𝓝 0) := by
      simpa [Function.comp_def, add_comm] using hP_tend.comp (tendsto_add_atTop_nat i)
    have habs : Tendsto (fun N : ℕ ↦ |P (i + N)|) atTop (𝓝 |0|) := hshift.abs
    rw [abs_zero] at habs
    exact habs.add tendsto_const_nhds
  have hle : |P i| ≤ 0 + RHS :=
    ge_of_tendsto htend_abs (Eventually.of_forall hboundN)
  linarith

/-! ### Geometry, cubes, measures, and `PA` -/

private lemma continuous_eval_E {n : ℕ} (i : Fin n) : Continuous (fun x : E n ↦ x i) :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous

private lemma abs_coord_le_norm {n : ℕ} (u : E n) (i : Fin n) : |u i| ≤ ‖u‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (abs_nonneg (u i))]
  apply Real.sqrt_le_sqrt
  have h : |u i| ^ 2 = ‖u i‖ ^ 2 := by rw [Real.norm_eq_abs]
  rw [h]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i)

private lemma norm_le_six_of_coord_le {n : ℕ} (hn : n ≤ 3) (u : E n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |u i| ≤ r) : ‖u‖ ≤ 6 * r := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (by positivity : 0 ≤ 6 * r)]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin n, ‖u i‖ ^ 2
      ≤ ∑ _i : Fin n, r ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        nlinarith [h i, abs_nonneg (u i)]
    _ = (n : ℝ) * r ^ 2 := by simp
    _ ≤ (6 * r) ^ 2 := by
        have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
        nlinarith [sq_nonneg r]

private lemma cube_subset_closedBall_six (j : ℕ) {q : (Fin 3 → ℤ) × (Fin 2 → ℤ)}
    {z : Z 3 2} (hz : z ∈ cube j q) :
    cube j q ⊆ Metric.closedBall z (6 * (2 : ℝ)⁻¹ ^ j) := by
  intro w hw
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  have hcell : cell j w = cell j z := hw.trans hz.symm
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hcoord : ∀ a b : ℝ, ⌊(2 : ℝ) ^ j * a⌋ = ⌊(2 : ℝ) ^ j * b⌋ → |a - b| ≤ (2 : ℝ)⁻¹ ^ j := by
    intro a b hab
    have h1 : ((⌊(2 : ℝ) ^ j * a⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ j * a := Int.floor_le _
    have h2 : (2 : ℝ) ^ j * a < ((⌊(2 : ℝ) ^ j * a⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : ((⌊(2 : ℝ) ^ j * b⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ j * b := Int.floor_le _
    have h4 : (2 : ℝ) ^ j * b < ((⌊(2 : ℝ) ^ j * b⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    rw [hab] at h1 h2
    have hdiff : |(2 : ℝ) ^ j * (a - b)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos h2j] at hdiff
    have hmul : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j = 1 := by rw [← mul_pow]; norm_num
    nlinarith
  constructor
  · rw [dist_eq_norm]
    refine norm_le_six_of_coord_le (by omega) (w.1 - z.1) (by positivity) fun i ↦ ?_
    have hi : ⌊(2 : ℝ) ^ j * w.1 i⌋ = ⌊(2 : ℝ) ^ j * z.1 i⌋ :=
      congr_fun (congr_arg Prod.fst hcell) i
    exact hcoord (w.1 i) (z.1 i) hi
  · rw [dist_eq_norm]
    refine norm_le_six_of_coord_le (by omega) (w.2 - z.2) (by positivity) fun i ↦ ?_
    have hi : ⌊(2 : ℝ) ^ j * w.2 i⌋ = ⌊(2 : ℝ) ^ j * z.2 i⌋ :=
      congr_fun (congr_arg Prod.snd hcell) i
    exact hcoord (w.2 i) (z.2 i) hi

private lemma measure_le_apply {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ ≤ ν) {s : Set α} (hs : MeasurableSet s) : μ s ≤ ν s :=
  (Measure.le_iff.mp h) s hs

private lemma map_mono_of_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} (h : μ ≤ ν) {f : α → β} (hf : Measurable f) :
    μ.map f ≤ ν.map f :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    exact measure_le_apply h (hf hs)

private lemma ae_neBot_of_ne_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ ≠ 0) : (ae μ).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hmem : (∅ : Set α) ∈ ae μ := by rw [hbot]; exact Filter.mem_bot
  rw [mem_ae_iff, Set.compl_empty] at hmem
  exact hμ (Measure.measure_univ_eq_zero.mp hmem)

private lemma measurable_cell_five (j : ℕ) : Measurable (cell (k := 3) (m := 2) j) := by
  unfold cell
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_) (measurable_pi_iff.mpr fun i ↦ ?_)
  · exact Int.measurable_floor.comp
      ((continuous_const.mul ((continuous_eval_E i).comp continuous_fst)).measurable)
  · exact Int.measurable_floor.comp
      ((continuous_const.mul ((continuous_eval_E i).comp continuous_snd)).measurable)

private lemma measurableSet_cube_five (j : ℕ) (q : (Fin 3 → ℤ) × (Fin 2 → ℤ)) :
    MeasurableSet (cube j q) :=
  measurable_cell_five j (measurableSet_singleton q)

private lemma measurableSet_heavy_five (μ : Measure (Z 3 2)) (j : ℕ) (p : ℝ) :
    MeasurableSet (heavy μ j p) := by
  have hm : Measurable fun z : Z 3 2 ↦ μ.real (cube j (cell j z)) :=
    (measurable_of_countable fun q ↦ μ.real (cube j q)).comp (measurable_cell_five j)
  exact measurableSet_le measurable_const hm

private lemma continuous_PA_joint : Continuous fun p : Mat 3 2 × Z 3 2 ↦ PA p.1 p.2 := by
  let e : Fin 2 → Fin 3 → Mat 3 2 := fun i j ↦
    Matrix.of fun a b ↦ if a = i ∧ b = j then (1 : ℝ) else 0
  have hdecomp : ∀ A : Mat 3 2, A = ∑ i : Fin 2, ∑ j : Fin 3, A i j • e i j := by
    intro A
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [e, Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hPA : (fun p : Mat 3 2 × Z 3 2 ↦ PA p.1 p.2) =
      fun p ↦ p.2.2 - ∑ i : Fin 2, ∑ j : Fin 3,
        (p.1 i j) • Matrix.toEuclideanLin (e i j) p.2.1 := by
    funext p
    unfold PA
    congr 1
    conv_lhs => rw [hdecomp p.1]
    simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply]
  rw [hPA]
  have hterm : ∀ (i : Fin 2) (j : Fin 3),
      Continuous fun p : Mat 3 2 × Z 3 2 ↦ (p.1 i j) • Matrix.toEuclideanLin (e i j) p.2.1 := by
    intro i j
    have hmat : Continuous fun A : Mat 3 2 ↦ A i j := by
      have h : Continuous fun A : Fin 2 → Fin 3 → ℝ ↦ A i j :=
        (continuous_apply j).comp (continuous_apply i)
      exact h
    exact (hmat.comp continuous_fst).smul
      ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin (e i j))).comp
        (continuous_fst.comp continuous_snd))
  refine (continuous_snd.comp continuous_snd).sub ?_
  simp_rw [Fin.sum_univ_two, Fin.sum_univ_three]
  exact ((hterm 0 0).add (hterm 0 1) |>.add (hterm 0 2)).add
    ((hterm 1 0).add (hterm 1 1) |>.add (hterm 1 2))

private lemma measurable_PA_five (A : Mat 3 2) : Measurable (PA A) :=
  (continuous_PA_joint.comp (continuous_const.prodMk continuous_id)).measurable

private lemma volume_box_one_lt_top_five : (volume : Measure (Mat 3 2)) (box 3 2 1) < ⊤ := by
  change (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ))
    (box 3 2 1) < ⊤
  have hbox : box 3 2 1 =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1)) := by
    ext A
    constructor
    · intro h i _ j _
      exact abs_le.mp (h i j)
    · intro h i j
      exact abs_le.mpr (h i (Set.mem_univ i) j (Set.mem_univ j))
  rw [hbox, Measure.pi_pi]
  simp only [Measure.pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 - -1),
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (1 - -1) ^ 3)]
  exact ENNReal.ofReal_lt_top

private lemma isFiniteMeasure_avg_five {K : Set (Z 3 2)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K s σ) :
    IsFiniteMeasure (avg σ) := by
  constructor
  rw [avg, Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable]
  calc ∫⁻ A, σ A univ ∂(volume.restrict (box 3 2 1))
      ≤ ∫⁻ _A, (1 : ℝ≥0∞) ∂(volume.restrict (box 3 2 1)) :=
        lintegral_mono fun A ↦ hσ.mass_le A
    _ = volume (box 3 2 1) := by simp
    _ < ⊤ := volume_box_one_lt_top_five

private lemma avg_compl_eq_zero_five {K : Set (Z 3 2)} (hK : IsCompact K) {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K s σ) :
    avg σ Kᶜ = 0 := by
  rw [avg, Measure.bind_apply hK.isClosed.measurableSet.compl σ.measurable.aemeasurable]
  have h0 : ∀ A, σ A Kᶜ = 0 := by
    intro A
    obtain ⟨F, _, hFs, hσF⟩ := hσ.carrier A
    have hFK : F ⊆ K := hFs.trans fun z hz ↦ hz.1
    exact measure_mono_null (Set.compl_subset_compl.mpr hFK) hσF
  simp [h0]

private lemma frost_avg_five {K : Set (Z 3 2)} {s : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K s σ) :
    Frost (avg σ) s (volume.real (box 3 2 1)) := by
  intro x r hr
  rw [avg, Measure.bind_apply Metric.isClosed_closedBall.measurableSet σ.measurable.aemeasurable]
  calc ∫⁻ A, σ A (Metric.closedBall x r) ∂(volume.restrict (box 3 2 1))
      ≤ ∫⁻ _A, ENNReal.ofReal (1 * r ^ s) ∂(volume.restrict (box 3 2 1)) :=
        lintegral_mono fun A ↦ hσ.frost A x r hr
    _ = ENNReal.ofReal (r ^ s) * volume (box 3 2 1) := by simp [one_mul]
    _ = ENNReal.ofReal (volume.real (box 3 2 1) * r ^ s) := by
        rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal volume_box_one_lt_top_five.ne, mul_comm]

private lemma boxCount_five {K : Set (Z 3 2)} (hK : IsCompact K) : BoxCount K 5 := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Z 3 2)
  let N : ℕ := ⌈max R 0⌉₊ + 1
  have hRN : R ≤ (N : ℝ) := by
    have h1 : max R 0 ≤ (⌈max R 0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : R ≤ max R 0 := le_max_left _ _
    have h3 : (⌈max R 0⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  refine ⟨((3 * N : ℕ) : ℝ) ^ 5, fun j ↦ ?_⟩
  let M : ℕ := 2 ^ j * N
  let F : Finset ((Fin 3 → ℤ) × (Fin 2 → ℤ)) :=
    (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ
      (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ))
  have hsub : cell j '' K ⊆ (F : Set _) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzR : dist z (0 : Z 3 2) ≤ R := Metric.mem_closedBall.mp (hKR hz)
    rw [Prod.dist_eq, max_le_iff] at hzR
    have hbd : ∀ a : ℝ, |a| ≤ R → ⌊(2 : ℝ) ^ j * a⌋ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      intro a ha
      rw [Finset.mem_Icc]
      have hab : |(2 : ℝ) ^ j * a| ≤ (M : ℝ) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
        have hM : (M : ℝ) = (2 : ℝ) ^ j * (N : ℝ) := by simp [M]
        rw [hM]
        exact mul_le_mul_of_nonneg_left (ha.trans hRN) (by positivity)
      rw [abs_le] at hab
      constructor
      · exact Int.le_floor.mpr (by simpa using hab.1)
      · exact Int.cast_le.mp ((Int.floor_le _).trans (by simpa using hab.2))
    simp only [Finset.mem_coe, F, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun i ↦ hbd (z.1 i) ?_, fun i ↦ hbd (z.2 i) ?_⟩
    · exact (abs_coord_le_norm z.1 i).trans (by simpa [dist_zero_right] using hzR.1)
    · exact (abs_coord_le_norm z.2 i).trans (by simpa [dist_zero_right] using hzR.2)
  refine ⟨F.finite_toSet.subset hsub, ?_⟩
  have hcard : (cell j '' K).ncard ≤ F.card := by
    calc (cell j '' K).ncard ≤ (F : Set _).ncard := Set.ncard_le_ncard hsub F.finite_toSet
      _ = F.card := Set.ncard_coe_finset F
  have hIcc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  have hFcard : F.card = (2 * M + 1) ^ 5 := by
    simp only [F, Finset.card_product, Fintype.card_piFinset, hIcc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.two_pow_pos j) (Nat.succ_pos _)
  have hleM : 2 * M + 1 ≤ 3 * M := by omega
  have hpow : ((cell j '' K).ncard : ℝ) ≤ ((3 * M : ℕ) : ℝ) ^ 5 := by
    have hnat : (cell j '' K).ncard ≤ (3 * M) ^ 5 :=
      hcard.trans (by rw [hFcard]; exact Nat.pow_le_pow_left hleM 5)
    exact_mod_cast hnat
  refine hpow.trans_eq ?_
  have h3M : ((3 * M : ℕ) : ℝ) = ((3 * N : ℕ) : ℝ) * (2 : ℝ) ^ j := by
    simp only [M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [h3M, mul_pow, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) (j * 5)]
  congr 2
  push_cast
  ring

private lemma exists_finset_cubes_zero {K : Set (Z 3 2)} (hK : IsCompact K) :
    ∃ Q : Finset ((Fin 3 → ℤ) × (Fin 2 → ℤ)), ∀ z ∈ K, cell 0 z ∈ Q := by
  obtain ⟨_, hbox⟩ := boxCount_five hK
  have hfin : (cell 0 '' K).Finite := (hbox 0).1
  refine ⟨hfin.toFinset, fun z hz ↦ hfin.mem_toFinset.mpr ⟨z, hz, rfl⟩⟩

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (Q : Finset ι) (μ : ι → Measure α) (s : Set α) :
    (∑ q ∈ Q, μ q) s = ∑ q ∈ Q, μ q s := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ q ∈ Q, μ q).map f = ∑ q ∈ Q, (μ q).map f := by
  ext s hs
  rw [Measure.map_apply hf hs, finset_sum_measure_apply, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun q _ ↦ (Measure.map_apply hf hs).symm

private lemma measure_eq_finset_sum_restrict_cubes {μ : Measure (Z 3 2)} {K : Set (Z 3 2)}
    (hμK : μ Kᶜ = 0) (Q : Finset ((Fin 3 → ℤ) × (Fin 2 → ℤ)))
    (hQ : ∀ z ∈ K, cell 0 z ∈ Q) :
    μ = ∑ q ∈ Q, μ.restrict (cube 0 q) := by
  ext s hs
  have hU : K ⊆ ⋃ q ∈ Q, cube 0 q := fun z hz ↦ Set.mem_biUnion (hQ z hz) rfl
  have hUc : μ (⋃ q ∈ Q, cube 0 q)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hU) hμK
  have hdisj : Set.Pairwise (Q : Set ((Fin 3 → ℤ) × (Fin 2 → ℤ)))
      (fun q₁ q₂ ↦ Disjoint (s ∩ cube 0 q₁) (s ∩ cube 0 q₂)) := by
    intro q₁ _ q₂ _ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    exact hz₁.2.symm.trans hz₂.2
  have hEq : s ∩ (⋃ q ∈ Q, cube 0 q) = ⋃ q ∈ Q, (s ∩ cube 0 q) := by
    ext z; simp
  calc μ s = μ (s ∩ (⋃ q ∈ Q, cube 0 q)) := by
          have hdiff : μ (s \ (⋃ q ∈ Q, cube 0 q)) = 0 :=
            measure_mono_null (fun _ hx ↦ hx.2) hUc
          have hunion : s = (s ∩ (⋃ q ∈ Q, cube 0 q)) ∪ (s \ (⋃ q ∈ Q, cube 0 q)) :=
            (Set.inter_union_diff s _).symm
          conv_lhs => rw [hunion]
          exact le_antisymm
            ((measure_union_le _ _).trans (by rw [hdiff, add_zero]))
            (measure_mono Set.subset_union_left)
    _ = μ (⋃ q ∈ Q, (s ∩ cube 0 q)) := by rw [hEq]
    _ = ∑ q ∈ Q, μ (s ∩ cube 0 q) :=
          measure_biUnion_finset hdisj fun q _ ↦ hs.inter (measurableSet_cube_five 0 q)
    _ = (∑ q ∈ Q, μ.restrict (cube 0 q)) s := by
          rw [finset_sum_measure_apply]
          refine Finset.sum_congr rfl fun q _ ↦ (Measure.restrict_apply hs).symm

private lemma isFiniteMeasure_map_PA_five (A : Mat 3 2) (τ : Measure (Z 3 2))
    [IsFiniteMeasure τ] : IsFiniteMeasure (τ.map (PA A)) := by
  constructor
  rw [Measure.map_apply (measurable_PA_five A) MeasurableSet.univ]
  exact measure_lt_top τ _

/-! ### Gaussian energy helpers -/

private lemma integrable_gauss_inner_five (t : ℝ) (α : Measure (E 2)) [IsFiniteMeasure α]
    (x : E 2) : Integrable (fun y ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) α := by
  have hcont : Continuous (fun y : E 2 ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) := by fun_prop
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

private lemma integrable_gauss_outer_five (t : ℝ) (α β : Measure (E 2)) [IsFiniteMeasure α]
    [IsFiniteMeasure β] :
    Integrable (fun x ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β) α := by
  have hcont : Continuous (fun p : E 2 × E 2 ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))) := by
    fun_prop
  have hsm : StronglyMeasurable (fun x : E 2 ↦ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β) :=
    hcont.stronglyMeasurable.integral_prod_right'
  refine (integrable_const (β.real univ)).mono' hsm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β :=
    integral_nonneg fun _ ↦ Real.exp_nonneg _
  rw [Real.norm_of_nonneg hnn]
  calc ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β
      ≤ ∫ _y, (1 : ℝ) ∂β :=
        integral_mono (integrable_gauss_inner_five t β x) (integrable_const 1) fun y ↦
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
    _ = β.real univ := by simp

private lemma integral_mono_measure_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (hμν : μ ≤ ν) {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  have h1 : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (∫ x, f x ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hf.mono_measure hμν) (ae_of_all _ hf0),
      ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0)]
    exact lintegral_mono' hμν le_rfl
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf0)).mp h1

private lemma gE_nonneg_five (t : ℝ) (α β : Measure (E 2)) : 0 ≤ gE t α β :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _

private lemma gE_mono_measure (t : ℝ) {α α' β β' : Measure (E 2)}
    [IsFiniteMeasure α'] [IsFiniteMeasure β'] (hα : α ≤ α') (hβ : β ≤ β') :
    gE t α β ≤ gE t α' β' := by
  haveI : IsFiniteMeasure α := isFiniteMeasure_of_le α' hα
  haveI : IsFiniteMeasure β := isFiniteMeasure_of_le β' hβ
  have hinner : ∀ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β ≤
      ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β' :=
    fun x ↦ integral_mono_measure_of_nonneg hβ (fun _ ↦ Real.exp_nonneg _)
      (integrable_gauss_inner_five t β' x)
  calc gE t α β
      ≤ gE t α β' :=
        integral_mono (integrable_gauss_outer_five t α β) (integrable_gauss_outer_five t α β')
          hinner
    _ ≤ gE t α' β' :=
        integral_mono_measure_of_nonneg hα
          (fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
          (integrable_gauss_outer_five t α' β')

private lemma gE_mono_scale (α : Measure (E 2)) [IsFiniteMeasure α] {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) : gE t₁ α α ≤ gE t₂ α α := by
  refine integral_mono (integrable_gauss_outer_five t₁ α α)
    (integrable_gauss_outer_five t₂ α α) fun x ↦ ?_
  refine integral_mono (integrable_gauss_inner_five t₁ α x)
    (integrable_gauss_inner_five t₂ α x) fun y ↦ ?_
  apply Real.exp_le_exp.mpr
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h
  have hsq : 2 * t₁ ^ 2 ≤ 2 * t₂ ^ 2 := by nlinarith
  have hpos1 : 0 < 2 * t₁ ^ 2 := by positivity
  have hpos2 : 0 < 2 * t₂ ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2]
  nlinarith [sq_nonneg ‖x - y‖]

private lemma integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (Q : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ q ∈ Q, Integrable f (μ q)) :
    ∫ x, f x ∂(∑ q ∈ Q, μ q) = ∑ q ∈ Q, ∫ x, f x ∂(μ q) := by
  classical
  have hint_sum : ∀ s : Finset ι, (∀ q ∈ s, Integrable f (μ q)) →
      Integrable f (∑ q ∈ s, μ q) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [integrable_zero_measure]
    | insert b t hb iht =>
      intro hst
      rw [Finset.sum_insert hb]
      exact (hst b (Finset.mem_insert_self b t)).add_measure
        (iht fun q hq ↦ hst q (Finset.mem_insert_of_mem hq))
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : Integrable f (μ a) := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable f (∑ q ∈ s, μ q) :=
      hint_sum s fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    rw [integral_add_measure hfa hfs, ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)]

private lemma J_finset_sum_left {ι : Type*} (Q : Finset ι) (α : ι → Measure (E 2))
    (hfin : ∀ q ∈ Q, IsFiniteMeasure (α q)) (β : Measure (E 2)) [IsFiniteMeasure β] (t : ℝ) :
    J t (∑ q ∈ Q, α q) β = ∑ q ∈ Q, J t (α q) β := by
  unfold J gE
  rw [← Finset.mul_sum]
  congr 1
  refine integral_finset_sum_measure' Q α _ fun q hq ↦ ?_
  haveI := hfin q hq
  exact integrable_gauss_outer_five t (α q) β

private lemma SE_nonneg_five (M : ℕ) (t : ℝ) (α : Measure (E 2)) : 0 ≤ SE M t α :=
  integral_nonneg fun _ ↦ by positivity

/-! ### Relative heaviness and `d ≤ p` -/

private lemma rel_heavy_five (μ μ₀ : Measure (Z 3 2)) [IsFiniteMeasure μ] [IsFiniteMeasure μ₀]
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ z ∂μ, ∀ᶠ j : ℕ in atTop,
      (2 : ℝ) ^ (-(j : ℝ) * δ) * μ₀.real (cube j (cell j z)) ≤ μ.real (cube j (cell j z)) := by
  let Bad : ℕ → Set (Z 3 2) := fun j ↦
    {z | μ.real (cube j (cell j z)) < (2 : ℝ) ^ (-(j : ℝ) * δ) * μ₀.real (cube j (cell j z))}
  have hsum : ∑' j : ℕ, μ (Bad j) ≠ ⊤ := by
    have hle : ∀ j : ℕ, μ (Bad j) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) * μ₀ univ := by
      intro j
      let P : (Fin 3 → ℤ) × (Fin 2 → ℤ) → Prop := fun q ↦
        μ.real (cube j q) < (2 : ℝ) ^ (-(j : ℝ) * δ) * μ₀.real (cube j q)
      classical
      have hsub : Bad j ⊆ ⋃ q : (Fin 3 → ℤ) × (Fin 2 → ℤ), if P q then cube j q else ∅ := by
        intro z hz
        have hP : P (cell j z) := hz
        exact Set.mem_iUnion.mpr ⟨cell j z, by rw [if_pos hP]; rfl⟩
      have hdisj : Pairwise (Function.onFun Disjoint fun q : (Fin 3 → ℤ) × (Fin 2 → ℤ) ↦ cube j q) := by
        intro q₁ q₂ hne
        exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne (hz₁.symm.trans hz₂)
      have hunion : (⋃ q : (Fin 3 → ℤ) × (Fin 2 → ℤ), cube j q) = univ := by
        ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨cell j z, rfl⟩⟩
      calc μ (Bad j)
          ≤ μ (⋃ q, if P q then cube j q else ∅) := measure_mono hsub
        _ ≤ ∑' q, μ (if P q then cube j q else ∅) := measure_iUnion_le _
        _ ≤ ∑' q, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) * μ₀ (cube j q) := by
            refine ENNReal.tsum_le_tsum fun q ↦ ?_
            split_ifs with hq
            · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (cube j q)),
                ← ENNReal.ofReal_toReal (measure_ne_top μ₀ (cube j q)),
                ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (le_of_lt hq)
            · simp
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) * ∑' q, μ₀ (cube j q) :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * δ)) * μ₀ univ := by
            rw [← measure_iUnion hdisj (fun q ↦ measurableSet_cube_five j q), hunion]
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (tsum_ennreal_two_neg_ne_top hδ) (measure_ne_top μ₀ univ)) ?_
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum hle
  filter_upwards [ae_eventually_notMem hsum] with z hz
  exact hz.mono fun j hj ↦ not_lt.mp hj

private lemma stratum_dim_le_p {μ₀ : Measure (Z 3 2)} [IsFiniteMeasure μ₀]
    {T : Set (Z 3 2)} (hT : MeasurableSet T) {p d C : ℝ}
    (hμne : μ₀.restrict T ≠ 0) (hF : Frost (μ₀.restrict T) d C)
    (hB : ∀ z ∈ T, ∃ᶠ j : ℕ in atTop, z ∈ heavy μ₀ j p) : d ≤ p := by
  by_contra hlt
  push_neg at hlt
  set μ := μ₀.restrict T
  let δ : ℝ := (d - p) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h1 := rel_heavy_five μ μ₀ hδ
  have h2 : ∀ᵐ z ∂μ, ∃ᶠ j : ℕ in atTop, z ∈ heavy μ₀ j p :=
    (ae_restrict_mem hT).mono hB
  haveI : (ae μ).NeBot := ae_neBot_of_ne_zero hμne
  obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
  have hfreq : ∃ᶠ j : ℕ in atTop,
      (1 : ℝ) * ((2 : ℝ)⁻¹ ^ j) ^ (p + δ) ≤ (max C 0 * (6 : ℝ) ^ d) * ((2 : ℝ)⁻¹ ^ j) ^ d := by
    refine (hz2.and_eventually hz1).mono fun j ⟨hj2, hj1⟩ ↦ ?_
    have hlow : ((2 : ℝ)⁻¹ ^ j) ^ (p + δ) ≤ μ.real (cube j (cell j z)) := by
      rw [inv_two_pow_rpow_eq]
      have hexp : (2 : ℝ) ^ (-(j : ℝ) * (p + δ)) =
          (2 : ℝ) ^ (-(j : ℝ) * δ) * (2 : ℝ) ^ (-(j : ℝ) * p) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [hexp]
      exact (mul_le_mul_of_nonneg_left hj2 (by positivity)).trans hj1
    have hup : μ.real (cube j (cell j z)) ≤ (max C 0 * (6 : ℝ) ^ d) * ((2 : ℝ)⁻¹ ^ j) ^ d := by
      have hball : μ (cube j (cell j z)) ≤ ENNReal.ofReal (C * (6 * (2 : ℝ)⁻¹ ^ j) ^ d) :=
        (measure_mono (cube_subset_closedBall_six j rfl)).trans (hF z _ (by positivity))
      have hreal : μ.real (cube j (cell j z)) ≤ max C 0 * (6 * (2 : ℝ)⁻¹ ^ j) ^ d := by
        have hnn : 0 ≤ max C 0 * (6 * (2 : ℝ)⁻¹ ^ j) ^ d := by positivity
        rw [measureReal_def]
        refine ENNReal.toReal_le_of_le_ofReal hnn (hball.trans (ENNReal.ofReal_le_ofReal ?_))
        exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      refine hreal.trans_eq ?_
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (by positivity)]
      ring
    linarith
  have hdle : d ≤ p + δ := exp_le_of_frequently zero_lt_one (by positivity) hfreq
  dsimp only [δ] at hdle
  linarith

/-! ### Analytic contradiction for `spatial_exponent` -/

private lemma spatial_analytic_contradiction
    {d p ε c₁ c_low C_β C₁ D₀ K_dop : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hεp : 20 * ε ≤ 4.984 - p)
    (hd_lo : 3.492 - ε ≤ d) (hd_p : d ≤ p) (hd_hi : d ≤ 5)
    (hc₁ : 0 < c₁) (hc_low : 0 < c_low) (hC_β : 0 < C_β) (hC₁ : 0 ≤ C₁)
    (hD₀ : 0 ≤ D₀) (hK : 0 ≤ K_dop)
    (hmain : ∃ᶠ i : ℕ in atTop, ∃ U : ℝ,
      c_low * ((2 : ℝ)⁻¹ ^ i) ^ (2 + 2 * ε) ≤ U ∧
      U ≤ C_β * ((2 : ℝ)⁻¹ ^ i) ^ (1.984 - ε) ∧
      c₁ * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * U ≤
        K_dop * (D₀ * ((4 : ℝ)⁻¹) ^ i +
          ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) *
            (C₁ * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) * ((2 : ℝ)⁻¹ ^ i)⁻¹ * √U) +
          ∑' m : ℕ, C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ ((d - 4 - ε) / 2) *
            √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ (1.984 - ε))))) :
    False := by
  set β : ℝ := 1.984 - ε
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  -- Bound the `k < i` sum uniformly for all `i` and `U ≥ 0`.
  have hlow_sum : ∀ (i : ℕ) (U : ℝ), 0 ≤ U →
      ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) *
        (C₁ * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) * ((2 : ℝ)⁻¹ ^ i)⁻¹ * √U) ≤
      3 * C₁ * ((2 : ℝ)⁻¹ ^ i) ^ ((d - 4 - ε) / 2) * √U := by
    intro i U hU
    set α : ℝ := (6 + ε - d) / 2
    have hα : (1 / 2 : ℝ) < α := by dsimp [α]; linarith
    set q : ℝ := (2 : ℝ) ^ α
    have hq_gt : (4 / 3 : ℝ) < q := by
      have hsqrt : (4 / 3 : ℝ) < √2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h2 : √2 < q := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα
      linarith
    have hterm : ∀ k ∈ Finset.range i,
        ((4 : ℝ)⁻¹) ^ (i - k) *
          (C₁ * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) * ((2 : ℝ)⁻¹ ^ i)⁻¹ * √U) =
        (C₁ * ((2 : ℝ)⁻¹ ^ i) * √U) * q ^ k := by
      intro k hk
      have hki : k ≤ i := le_of_lt (Finset.mem_range.mp hk)
      have h4ik : ((4 : ℝ)⁻¹) ^ (i - k) = ((2 : ℝ)⁻¹ ^ i) ^ 2 * ((2 : ℝ)⁻¹ ^ k) ^ (-2 : ℝ) := by
        rw [inv_four_pow_eq, inv_two_pow_rpow_eq, inv_two_pow_rpow_eq,
          ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ i) 2, inv_two_pow_rpow_eq,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        rw [Nat.cast_sub hki]
        ring
      have hqk : q ^ k = ((2 : ℝ)⁻¹ ^ k) ^ ((d - 6 - ε) / 2) := by
        rw [inv_two_pow_rpow_eq, ← Real.rpow_natCast q k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        dsimp [α]
        ring
      have hpowk : ((2 : ℝ)⁻¹ ^ k) ^ (-2 : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) = q ^ k := by
        rw [hqk, ← Real.rpow_add (inv_two_pow_pos k)]
        congr 1
        ring
      have hri : ((2 : ℝ)⁻¹ ^ i) ^ 2 * ((2 : ℝ)⁻¹ ^ i)⁻¹ = (2 : ℝ)⁻¹ ^ i := by
        have hpos : (2 : ℝ)⁻¹ ^ i ≠ 0 := (inv_two_pow_pos i).ne'
        field_simp
      rw [h4ik]
      calc ((2 : ℝ)⁻¹ ^ i) ^ 2 * ((2 : ℝ)⁻¹ ^ k) ^ (-2 : ℝ) *
            (C₁ * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) * ((2 : ℝ)⁻¹ ^ i)⁻¹ * √U)
          = C₁ * (((2 : ℝ)⁻¹ ^ i) ^ 2 * ((2 : ℝ)⁻¹ ^ i)⁻¹) * √U *
            (((2 : ℝ)⁻¹ ^ k) ^ (-2 : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2)) := by ring
        _ = (C₁ * ((2 : ℝ)⁻¹ ^ i) * √U) * q ^ k := by rw [hri, hpowk]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hgeom : ∑ k ∈ Finset.range i, q ^ k ≤ 3 * q ^ i := by
      rw [geom_sum_eq (by linarith : q ≠ 1)]
      have hqm1 : (1 / 3 : ℝ) < q - 1 := by linarith
      have hqpos : 0 < q ^ i := by positivity
      rw [div_le_iff₀ (by linarith : 0 < q - 1)]
      nlinarith
    have hqi : ((2 : ℝ)⁻¹ ^ i) * q ^ i = ((2 : ℝ)⁻¹ ^ i) ^ ((d - 4 - ε) / 2) := by
      rw [inv_two_pow_rpow_eq, ← Real.rpow_one ((2 : ℝ)⁻¹ ^ i), inv_two_pow_rpow_eq,
        ← Real.rpow_natCast q i, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [α]
      ring
    have hnn : 0 ≤ C₁ * ((2 : ℝ)⁻¹ ^ i) * √U := by positivity
    calc (C₁ * ((2 : ℝ)⁻¹ ^ i) * √U) * ∑ k ∈ Finset.range i, q ^ k
        ≤ (C₁ * ((2 : ℝ)⁻¹ ^ i) * √U) * (3 * q ^ i) := mul_le_mul_of_nonneg_left hgeom hnn
      _ = 3 * C₁ * (((2 : ℝ)⁻¹ ^ i) * q ^ i) * √U := by ring
      _ = 3 * C₁ * ((2 : ℝ)⁻¹ ^ i) ^ ((d - 4 - ε) / 2) * √U := by rw [hqi]
  by_cases hcase : 4 + 2 * ε ≤ d
  · -- Case 1: `4 + 2 * ε ≤ d`
    set a : ℝ := (d - 4 - ε) / 2
    have ha : ε / 2 ≤ a := by dsimp [a]; linarith
    have ha_pos : 0 < a := by linarith
    set q : ℝ := (2 : ℝ) ^ (-a)
    have hq_pos : 0 < q := by positivity
    have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    set M₁ : ℝ := K_dop * max D₀ (C₁ * (3 + (1 - q)⁻¹))
    have hM₁_nn : 0 ≤ M₁ := by
      have h1 : 0 ≤ 1 - q := by linarith
      have h2 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr h1
      have h3 : 0 ≤ C₁ * (3 + (1 - q)⁻¹) := by positivity
      exact mul_nonneg hK (le_trans hD₀ (le_max_left _ _))
    have hstep1 : ∃ᶠ i : ℕ in atTop,
        (c₁ * c_low / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 5 * ε - 3.492) ≤
          M₁ * ((2 : ℝ)⁻¹ ^ i) ^ (2 : ℝ) ∨
        ((c₁ / 2) ^ 2 * c_low) * ((2 : ℝ)⁻¹ ^ i) ^ (2 + 2 * ε) ≤
          M₁ ^ 2 * ((2 : ℝ)⁻¹ ^ i) ^ (6.984 - d - 7 * ε) := by
      refine hmain.mono fun i ⟨U, hU_low, _, hPi⟩ ↦ ?_
      have hU_pos : 0 < U := lt_of_lt_of_le (by positivity) hU_low
      have hU_nn : 0 ≤ U := hU_pos.le
      have htail : ∑' m : ℕ, C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ a *
          √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) ≤
          C₁ * (1 - q)⁻¹ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U := by
        have hdom : ∀ m : ℕ,
            C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ a * √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) ≤
            (C₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U) * q ^ m := by
          intro m
          have hpow : ((2 : ℝ)⁻¹ ^ (i + m)) ^ a = ((2 : ℝ)⁻¹ ^ i) ^ a * q ^ m := by
            rw [inv_two_pow_rpow_eq, inv_two_pow_rpow_eq, ← Real.rpow_natCast q m,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          rw [hpow]
          have hmin : √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) ≤ √U :=
            Real.sqrt_le_sqrt (min_le_left _ _)
          have hfac : 0 ≤ C₁ * (((2 : ℝ)⁻¹ ^ i) ^ a * q ^ m) := by positivity
          calc C₁ * (((2 : ℝ)⁻¹ ^ i) ^ a * q ^ m) * √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β))
              ≤ C₁ * (((2 : ℝ)⁻¹ ^ i) ^ a * q ^ m) * √U :=
                mul_le_mul_of_nonneg_left hmin hfac
            _ = (C₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U) * q ^ m := by ring
        have hsum_dom : Summable fun m : ℕ ↦ (C₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U) * q ^ m :=
          (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left _
        have hsum_f : Summable fun m : ℕ ↦
            C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ a * √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) :=
          Summable.of_nonneg_of_le (fun m ↦ by positivity) hdom hsum_dom
        calc ∑' m : ℕ, C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ a *
              √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β))
            ≤ ∑' m : ℕ, (C₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U) * q ^ m :=
              hsum_f.tsum_le_tsum hdom hsum_dom
          _ = (C₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U) * (1 - q)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
          _ = C₁ * (1 - q)⁻¹ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U := by ring
      have hcomb : c₁ * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * U ≤
          M₁ * ((2 : ℝ)⁻¹ ^ i) ^ (2 : ℝ) + M₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U := by
        have hls : ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) *
            (C₁ * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) * ((2 : ℝ)⁻¹ ^ i)⁻¹ * √U) ≤
            3 * C₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U := hlow_sum i U hU_nn
        have h4 := inv_four_pow_eq i
        have hDle : D₀ ≤ max D₀ (C₁ * (3 + (1 - q)⁻¹)) := le_max_left _ _
        have hCle : C₁ * (3 + (1 - q)⁻¹) ≤ max D₀ (C₁ * (3 + (1 - q)⁻¹)) := le_max_right _ _
        have hnn_r2 : 0 ≤ ((2 : ℝ)⁻¹ ^ i) ^ (2 : ℝ) := by positivity
        have hnn_ra : 0 ≤ ((2 : ℝ)⁻¹ ^ i) ^ a * √U := by positivity
        have hstep : D₀ * ((4 : ℝ)⁻¹) ^ i +
            ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) *
              (C₁ * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) * ((2 : ℝ)⁻¹ ^ i)⁻¹ * √U) +
            ∑' m : ℕ, C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ a *
              √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) ≤
            max D₀ (C₁ * (3 + (1 - q)⁻¹)) * ((2 : ℝ)⁻¹ ^ i) ^ (2 : ℝ) +
            max D₀ (C₁ * (3 + (1 - q)⁻¹)) * (((2 : ℝ)⁻¹ ^ i) ^ a * √U) := by
          rw [h4]
          have h1 : D₀ * ((2 : ℝ)⁻¹ ^ i) ^ (2 : ℝ) ≤
              max D₀ (C₁ * (3 + (1 - q)⁻¹)) * ((2 : ℝ)⁻¹ ^ i) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right hDle hnn_r2
          have hsum_eq : 3 * C₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U +
              C₁ * (1 - q)⁻¹ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U =
              (C₁ * (3 + (1 - q)⁻¹)) * (((2 : ℝ)⁻¹ ^ i) ^ a * √U) := by ring
          have h2 : (C₁ * (3 + (1 - q)⁻¹)) * (((2 : ℝ)⁻¹ ^ i) ^ a * √U) ≤
              max D₀ (C₁ * (3 + (1 - q)⁻¹)) * (((2 : ℝ)⁻¹ ^ i) ^ a * √U) :=
            mul_le_mul_of_nonneg_right hCle hnn_ra
          linarith
        exact hPi.trans ((mul_le_mul_of_nonneg_left hstep hK).trans_eq (by dsimp only [M₁]; ring))
      by_cases hsplit : M₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U ≤ M₁ * ((2 : ℝ)⁻¹ ^ i) ^ (2 : ℝ)
      · left
        have hhalf : (c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * U ≤
            M₁ * ((2 : ℝ)⁻¹ ^ i) ^ (2 : ℝ) := by linarith
        have hsub : (c₁ * c_low / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 5 * ε - 3.492) ≤
            (c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * U := by
          have hexp : ((2 : ℝ)⁻¹ ^ i) ^ (d + 5 * ε - 3.492) =
              ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * ((2 : ℝ)⁻¹ ^ i) ^ (2 + 2 * ε) := by
            rw [← Real.rpow_add (inv_two_pow_pos i)]; congr 1; ring
          rw [hexp]
          have hpos : 0 ≤ (c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) := by positivity
          calc (c₁ * c_low / 2) * (((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) *
                  ((2 : ℝ)⁻¹ ^ i) ^ (2 + 2 * ε))
              = ((c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492)) *
                  (c_low * ((2 : ℝ)⁻¹ ^ i) ^ (2 + 2 * ε)) := by ring
            _ ≤ ((c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492)) * U :=
                mul_le_mul_of_nonneg_left hU_low hpos
        linarith
      · right
        have hhalf : (c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * U ≤
            M₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U := by linarith
        have hsqrtU : 0 < √U := Real.sqrt_pos.mpr hU_pos
        have hU_eq : U = √U * √U := (Real.mul_self_sqrt hU_nn).symm
        have hdiv : (c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * √U ≤
            M₁ * ((2 : ℝ)⁻¹ ^ i) ^ a := by
          have h1 : ((c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * √U) * √U ≤
              (M₁ * ((2 : ℝ)⁻¹ ^ i) ^ a) * √U := by
            calc ((c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * √U) * √U
                = (c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * (√U * √U) := by ring
              _ = (c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * U := by rw [← hU_eq]
              _ ≤ M₁ * ((2 : ℝ)⁻¹ ^ i) ^ a * √U := hhalf
          exact le_of_mul_le_mul_right h1 hsqrtU
        have hsqrt_le : (c₁ / 2) * √U ≤
            M₁ * ((2 : ℝ)⁻¹ ^ i) ^ (3.492 - d / 2 - 3.5 * ε) := by
          have hrpos : 0 < ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) :=
            Real.rpow_pos_of_pos (inv_two_pow_pos i) _
          have hexp : ((2 : ℝ)⁻¹ ^ i) ^ a / ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) =
              ((2 : ℝ)⁻¹ ^ i) ^ (3.492 - d / 2 - 3.5 * ε) := by
            rw [← Real.rpow_sub (inv_two_pow_pos i)]; congr 1; dsimp [a]; ring
          rw [← hexp, mul_div_assoc', le_div_iff₀ hrpos]
          linarith
        have hsq : ((c₁ / 2) * √U) ^ 2 ≤
            (M₁ * ((2 : ℝ)⁻¹ ^ i) ^ (3.492 - d / 2 - 3.5 * ε)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsqrt_le 2
        have hsq_rhs : (M₁ * ((2 : ℝ)⁻¹ ^ i) ^ (3.492 - d / 2 - 3.5 * ε)) ^ 2 =
            M₁ ^ 2 * ((2 : ℝ)⁻¹ ^ i) ^ (6.984 - d - 7 * ε) := by
          rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ)⁻¹ ^ i) ^ _) 2,
            ← Real.rpow_mul (inv_two_pow_pos i).le]
          congr 2; push_cast; ring
        have hsq_lhs : ((c₁ / 2) * √U) ^ 2 = (c₁ / 2) ^ 2 * U := by
          rw [mul_pow, Real.sq_sqrt hU_nn]
        rw [hsq_lhs, hsq_rhs] at hsq
        calc ((c₁ / 2) ^ 2 * c_low) * ((2 : ℝ)⁻¹ ^ i) ^ (2 + 2 * ε)
            = (c₁ / 2) ^ 2 * (c_low * ((2 : ℝ)⁻¹ ^ i) ^ (2 + 2 * ε)) := by ring
          _ ≤ (c₁ / 2) ^ 2 * U := mul_le_mul_of_nonneg_left hU_low (by positivity)
          _ ≤ M₁ ^ 2 * ((2 : ℝ)⁻¹ ^ i) ^ (6.984 - d - 7 * ε) := hsq
    rcases Filter.frequently_or_distrib.mp hstep1 with h1a | h1b
    · have hexp := exp_le_of_frequently (by positivity) hM₁_nn h1a
      linarith
    · have hexp := exp_le_of_frequently (by positivity) (sq_nonneg M₁) h1b
      linarith
  · -- Case 2: `d < 4 + 2 * ε`
    push_neg at hcase
    set a : ℝ := (d - 4 - ε) / 2
    set b : ℝ := (d - 4 - 5 * ε) / 2
    have hba : b ≤ a := by dsimp [a, b]; linarith
    have hb_neg : b < -(3 / 2) * ε := by dsimp [b]; linarith
    have hb_neg0 : b < 0 := by linarith
    have hbb_pos : (1 / 2 : ℝ) < b + β / 2 := by dsimp [b, β]; linarith
    set q₁ : ℝ := (2 : ℝ) ^ (-b)
    have hq₁_gt : 1 < q₁ := Real.one_lt_rpow (by norm_num) (by linarith)
    set q₂ : ℝ := (2 : ℝ) ^ (-(b + β / 2))
    have hq₂_pos : 0 < q₂ := by positivity
    have hq₂_lt : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    set K_split : ℝ := 3 + q₁ / (q₁ - 1) + (1 - q₂)⁻¹
    have hK_split_nn : 0 ≤ K_split := by
      have h1 : 0 < q₁ - 1 := by linarith
      have h2 : 0 < 1 - q₂ := by linarith
      have h3 : 0 ≤ q₁ / (q₁ - 1) := by positivity
      have h4 : 0 ≤ (1 - q₂)⁻¹ := by positivity
      linarith
    set M₂ : ℝ := K_dop * max D₀ (C₁ * K_split * C_β ^ (-b / β))
    have hM₂_nn : 0 ≤ M₂ := mul_nonneg hK (le_trans hD₀ (le_max_left _ _))
    set γ : ℝ := (d + β - 4 - 5 * ε) / (2 * β)
    set θ : ℝ := (d - β - 4 - 5 * ε) / (2 * β)
    have hθ_neg : θ < 0 := by
      dsimp only [θ]
      exact div_neg_of_neg_of_pos (by dsimp [β]; linarith) (by linarith)
    have hstep2 : ∃ᶠ i : ℕ in atTop,
        (c₁ * c_low / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 5 * ε - 3.492) ≤
          M₂ * ((2 : ℝ)⁻¹ ^ i) ^ (2 : ℝ) ∨
        (c₁ / 2) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) ≤
          (M₂ * c_low ^ θ) * ((2 : ℝ)⁻¹ ^ i) ^ ((2 + 2 * ε) * θ) := by
      refine hmain.mono fun i ⟨U, hU_low, hU_up, hPi⟩ ↦ ?_
      have hU_pos : 0 < U := lt_of_lt_of_le (by positivity) hU_low
      have hU_nn : 0 ≤ U := hU_pos.le
      set r : ℝ := (2 : ℝ)⁻¹ ^ i
      have hr_pos : 0 < r := inv_two_pow_pos i
      have hr_le1 : r ≤ 1 := inv_two_pow_le_one i
      set tstar : ℝ := (U / C_β) ^ (1 / β)
      have htstar_pos : 0 < tstar := Real.rpow_pos_of_pos (div_pos hU_pos hC_β) _
      have htstar_pow : tstar ^ β = U / C_β := by
        dsimp only [tstar]
        rw [← Real.rpow_mul (div_pos hU_pos hC_β).le, one_div_mul_cancel hβ_pos.ne',
          Real.rpow_one]
      have htstar_eq : C_β * tstar ^ β = U := by
        rw [htstar_pow, mul_div_cancel₀ _ hC_β.ne']
      have htstar_le_r : tstar ≤ r := by
        have hdiv : U / C_β ≤ r ^ β := (div_le_iff₀ hC_β).mpr (by linarith)
        have hrpow : (r ^ β) ^ (1 / β) = r := by
          rw [← Real.rpow_mul hr_pos.le, mul_one_div_cancel hβ_pos.ne', Real.rpow_one]
        rw [← hrpow]
        exact Real.rpow_le_rpow (div_pos hU_pos hC_β).le hdiv (by positivity)
      have htstar_le1 : tstar ≤ 1 := htstar_le_r.trans hr_le1
      -- Bound `r ^ a ≤ tstar ^ b`
      have hra_le : r ^ a ≤ tstar ^ b := by
        calc r ^ a ≤ r ^ b := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hba
          _ ≤ tstar ^ b := Real.rpow_le_rpow_of_nonpos htstar_pos htstar_le_r hb_neg0.le
      -- Bound the tail sum via dyadic bracket around `tstar`
      obtain ⟨lstar, _, hl_lt, hl_ge⟩ :=
        exists_dyadic_bracket_ge (n₀ := 0) htstar_pos (by simpa using htstar_le1)
      let f : ℕ → ℝ := fun l ↦ ((2 : ℝ)⁻¹ ^ l) ^ b * √(min U (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β))
      have hf_nn : ∀ l, 0 ≤ f l := fun l ↦ by positivity
      have hf_dom : ∀ l, f l ≤ √C_β * q₂ ^ l := by
        intro l
        dsimp only [f]
        have hmin : √(min U (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β)) ≤
            √C_β * ((2 : ℝ)⁻¹ ^ l) ^ (β / 2) := by
          calc √(min U (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β))
              ≤ √(C_β * ((2 : ℝ)⁻¹ ^ l) ^ β) := Real.sqrt_le_sqrt (min_le_right _ _)
            _ = √C_β * √(((2 : ℝ)⁻¹ ^ l) ^ β) := Real.sqrt_mul hC_β.le _
            _ = √C_β * ((2 : ℝ)⁻¹ ^ l) ^ (β / 2) := by
                rw [Real.sqrt_eq_rpow (((2 : ℝ)⁻¹ ^ l) ^ β), ← Real.rpow_mul (inv_two_pow_pos l).le]
                congr 2; ring
        calc ((2 : ℝ)⁻¹ ^ l) ^ b * √(min U (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β))
            ≤ ((2 : ℝ)⁻¹ ^ l) ^ b * (√C_β * ((2 : ℝ)⁻¹ ^ l) ^ (β / 2)) :=
              mul_le_mul_of_nonneg_left hmin (by positivity)
          _ = √C_β * (((2 : ℝ)⁻¹ ^ l) ^ b * ((2 : ℝ)⁻¹ ^ l) ^ (β / 2)) := by ring
          _ = √C_β * q₂ ^ l := by
              rw [← Real.rpow_add (inv_two_pow_pos l), inv_two_pow_rpow_eq,
                ← Real.rpow_natCast q₂ l, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 2; ring
      have hf_sum : Summable f :=
        Summable.of_nonneg_of_le hf_nn hf_dom
          ((summable_geometric_of_lt_one hq₂_pos.le hq₂_lt).mul_left _)
      have htsum_f : ∑' l : ℕ, f l ≤ (q₁ / (q₁ - 1) + (1 - q₂)⁻¹) * tstar ^ b * √U := by
        rw [← hf_sum.sum_add_tsum_nat_add (lstar + 1)]
        have hpart1 : ∑ l ∈ Finset.range (lstar + 1), f l ≤
            (q₁ / (q₁ - 1)) * tstar ^ b * √U := by
          have hle1 : ∀ l ∈ Finset.range (lstar + 1), f l ≤ √U * q₁ ^ l := by
            intro l _
            dsimp only [f]
            have hql : ((2 : ℝ)⁻¹ ^ l) ^ b = q₁ ^ l := by
              rw [inv_two_pow_rpow_eq, ← Real.rpow_natCast q₁ l,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
            rw [hql, mul_comm]
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (min_le_left _ _)) (by positivity)
          have hgeom1 : ∑ l ∈ Finset.range (lstar + 1), q₁ ^ l ≤ q₁ ^ (lstar + 1) / (q₁ - 1) := by
            rw [geom_sum_eq hq₁_gt.ne']
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
          have hq1_pow : q₁ ^ (lstar + 1) ≤ q₁ * tstar ^ b := by
            have hhalf : tstar / 2 ≤ (2 : ℝ)⁻¹ ^ (lstar + 1) := by
              have h2 : (2 : ℝ)⁻¹ ^ lstar = 2 * (2 : ℝ)⁻¹ ^ (lstar + 1) := by
                rw [pow_succ]; ring
              linarith
            have heq1 : q₁ ^ (lstar + 1) = ((2 : ℝ)⁻¹ ^ (lstar + 1)) ^ b := by
              rw [inv_two_pow_rpow_eq, ← Real.rpow_natCast q₁ (lstar + 1),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
            rw [heq1]
            calc ((2 : ℝ)⁻¹ ^ (lstar + 1)) ^ b
                ≤ (tstar / 2) ^ b :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hhalf hb_neg0.le
              _ = q₁ * tstar ^ b := by
                  rw [Real.div_rpow htstar_pos.le (by norm_num : (0 : ℝ) ≤ 2),
                    div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
          calc ∑ l ∈ Finset.range (lstar + 1), f l
              ≤ ∑ l ∈ Finset.range (lstar + 1), √U * q₁ ^ l := Finset.sum_le_sum hle1
            _ = √U * ∑ l ∈ Finset.range (lstar + 1), q₁ ^ l := (Finset.mul_sum ..).symm
            _ ≤ √U * (q₁ ^ (lstar + 1) / (q₁ - 1)) :=
                mul_le_mul_of_nonneg_left hgeom1 (Real.sqrt_nonneg _)
            _ ≤ √U * (q₁ * tstar ^ b / (q₁ - 1)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hq1_pow (by linarith)) (Real.sqrt_nonneg _)
            _ = (q₁ / (q₁ - 1)) * tstar ^ b * √U := by ring
        have hpart2 : ∑' n : ℕ, f (lstar + 1 + n) ≤ (1 - q₂)⁻¹ * tstar ^ b * √U := by
          have hle2 : ∀ n : ℕ, f (lstar + 1 + n) ≤ (tstar ^ b * √U) * q₂ ^ n := by
            intro n
            have h1 := hf_dom (lstar + 1 + n)
            have hpow : q₂ ^ (lstar + 1 + n) = ((2 : ℝ)⁻¹ ^ (lstar + 1)) ^ (b + β / 2) * q₂ ^ n := by
              rw [pow_add, inv_two_pow_rpow_eq, ← Real.rpow_natCast q₂ (lstar + 1),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 2; ring
            have hbase : ((2 : ℝ)⁻¹ ^ (lstar + 1)) ^ (b + β / 2) ≤ tstar ^ (b + β / 2) :=
              Real.rpow_le_rpow (inv_two_pow_pos _).le hl_lt.le (by linarith)
            have hident : √C_β * tstar ^ (b + β / 2) = tstar ^ b * √U := by
              rw [Real.rpow_add htstar_pos, ← mul_assoc, mul_comm (√C_β), mul_assoc]
              congr 1
              rw [← htstar_eq, Real.sqrt_mul hC_β.le, Real.sqrt_eq_rpow (tstar ^ β),
                ← Real.rpow_mul htstar_pos.le]
              congr 2; ring
            calc f (lstar + 1 + n)
                ≤ √C_β * q₂ ^ (lstar + 1 + n) := h1
              _ = √C_β * (((2 : ℝ)⁻¹ ^ (lstar + 1)) ^ (b + β / 2) * q₂ ^ n) := by rw [hpow]
              _ ≤ √C_β * (tstar ^ (b + β / 2) * q₂ ^ n) := by
                  gcongr
              _ = (√C_β * tstar ^ (b + β / 2)) * q₂ ^ n := by ring
              _ = (tstar ^ b * √U) * q₂ ^ n := by rw [hident]
          have hsum_dom2 : Summable fun n : ℕ ↦ (tstar ^ b * √U) * q₂ ^ n :=
            (summable_geometric_of_lt_one hq₂_pos.le hq₂_lt).mul_left _
          have hsum_shift : Summable fun n : ℕ ↦ f (lstar + 1 + n) :=
            hf_sum.comp_injective fun _ _ h ↦ Nat.add_left_cancel h
          calc ∑' n : ℕ, f (lstar + 1 + n)
              ≤ ∑' n : ℕ, (tstar ^ b * √U) * q₂ ^ n := hsum_shift.tsum_le_tsum hle2 hsum_dom2
            _ = (tstar ^ b * √U) * (1 - q₂)⁻¹ := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one hq₂_pos.le hq₂_lt]
            _ = (1 - q₂)⁻¹ * tstar ^ b * √U := by ring
        have hcomm : (∑' n : ℕ, f (n + (lstar + 1))) = ∑' n : ℕ, f (lstar + 1 + n) := by
          congr 1; funext n; rw [add_comm]
        linarith
      have htail2 : ∑' m : ℕ, C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ a *
          √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) ≤
          C₁ * (q₁ / (q₁ - 1) + (1 - q₂)⁻¹) * tstar ^ b * √U := by
        have hle_f : ∀ m : ℕ,
            C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ a * √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) ≤
            C₁ * f (i + m) := by
          intro m
          dsimp only [f]
          have ha_le_b : ((2 : ℝ)⁻¹ ^ (i + m)) ^ a ≤ ((2 : ℝ)⁻¹ ^ (i + m)) ^ b :=
            Real.rpow_le_rpow_of_exponent_ge (inv_two_pow_pos _) (inv_two_pow_le_one _) hba
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ha_le_b (Real.sqrt_nonneg _)) hC₁
        have hsum_shift : Summable fun m : ℕ ↦ C₁ * f (i + m) :=
          (hf_sum.comp_injective fun _ _ h ↦ Nat.add_left_cancel h).mul_left C₁
        have hsum_lhs : Summable fun m : ℕ ↦
            C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ a * √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) :=
          Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_f hsum_shift
        have hshift_le : ∑' m : ℕ, f (i + m) ≤ ∑' l : ℕ, f l := by
          have h := hf_sum.sum_add_tsum_nat_add i
          have hcomm : (∑' m : ℕ, f (i + m)) = ∑' m : ℕ, f (m + i) := by
            congr 1; funext m; rw [add_comm]
          have hnn : 0 ≤ ∑ l ∈ Finset.range i, f l := Finset.sum_nonneg fun l _ ↦ hf_nn l
          linarith
        calc ∑' m : ℕ, C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ a *
              √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β))
            ≤ ∑' m : ℕ, C₁ * f (i + m) := hsum_lhs.tsum_le_tsum hle_f hsum_shift
          _ = C₁ * ∑' m : ℕ, f (i + m) := tsum_mul_left
          _ ≤ C₁ * ∑' l : ℕ, f l := mul_le_mul_of_nonneg_left hshift_le hC₁
          _ ≤ C₁ * ((q₁ / (q₁ - 1) + (1 - q₂)⁻¹) * tstar ^ b * √U) :=
              mul_le_mul_of_nonneg_left htsum_f hC₁
          _ = C₁ * (q₁ / (q₁ - 1) + (1 - q₂)⁻¹) * tstar ^ b * √U := by ring
      have htstar_U : tstar ^ b * √U = C_β ^ (-b / β) * U ^ γ := by
        dsimp only [tstar]
        rw [← Real.rpow_mul (div_pos hU_pos hC_β).le, Real.div_rpow hU_pos.le hC_β.le,
          Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hC_β.le]
        have h1 : 1 / β * b = b / β := by ring
        have h2 : -(b / β) = -b / β := by ring
        rw [h1, h2, mul_comm (U ^ (b / β)), mul_assoc, ← Real.rpow_add hU_pos]
        congr 2
        dsimp only [γ, b]
        field_simp [hβ_pos.ne']
        ring
      have hcomb : c₁ * r ^ (d + 3 * ε - 5.492) * U ≤
          M₂ * r ^ (2 : ℝ) + M₂ * U ^ γ := by
        have hls : ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) *
            (C₁ * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) * r⁻¹ * √U) ≤
            3 * C₁ * tstar ^ b * √U :=
          (hlow_sum i U hU_nn).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hra_le (by positivity : 0 ≤ 3 * C₁))
              (Real.sqrt_nonneg _))
        have h4 : ((4 : ℝ)⁻¹) ^ i = r ^ (2 : ℝ) := inv_four_pow_eq i
        have hDle : D₀ ≤ max D₀ (C₁ * K_split * C_β ^ (-b / β)) := le_max_left _ _
        have hCle : C₁ * K_split * C_β ^ (-b / β) ≤
            max D₀ (C₁ * K_split * C_β ^ (-b / β)) := le_max_right _ _
        have hnn_r2 : 0 ≤ r ^ (2 : ℝ) := by positivity
        have hnn_Ug : 0 ≤ U ^ γ := by positivity
        have hstep : D₀ * ((4 : ℝ)⁻¹) ^ i +
            ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) *
              (C₁ * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) * r⁻¹ * √U) +
            ∑' m : ℕ, C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ a *
              √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) ≤
            max D₀ (C₁ * K_split * C_β ^ (-b / β)) * r ^ (2 : ℝ) +
            max D₀ (C₁ * K_split * C_β ^ (-b / β)) * U ^ γ := by
          rw [h4]
          have hsum_tstar : 3 * C₁ * tstar ^ b * √U +
              C₁ * (q₁ / (q₁ - 1) + (1 - q₂)⁻¹) * tstar ^ b * √U =
              C₁ * K_split * C_β ^ (-b / β) * U ^ γ := by
            have heq : 3 * C₁ * tstar ^ b * √U +
                C₁ * (q₁ / (q₁ - 1) + (1 - q₂)⁻¹) * tstar ^ b * √U =
                C₁ * K_split * (tstar ^ b * √U) := by dsimp [K_split]; ring
            rw [heq, htstar_U]; ring
          have h1 : D₀ * r ^ (2 : ℝ) ≤
              max D₀ (C₁ * K_split * C_β ^ (-b / β)) * r ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right hDle hnn_r2
          have h2 : C₁ * K_split * C_β ^ (-b / β) * U ^ γ ≤
              max D₀ (C₁ * K_split * C_β ^ (-b / β)) * U ^ γ :=
            mul_le_mul_of_nonneg_right hCle hnn_Ug
          linarith
        exact hPi.trans ((mul_le_mul_of_nonneg_left hstep hK).trans_eq (by dsimp only [M₂]; ring))
      by_cases hsplit : M₂ * U ^ γ ≤ M₂ * r ^ (2 : ℝ)
      · left
        have hhalf : (c₁ / 2) * r ^ (d + 3 * ε - 5.492) * U ≤ M₂ * r ^ (2 : ℝ) := by linarith
        have hsub : (c₁ * c_low / 2) * r ^ (d + 5 * ε - 3.492) ≤
            (c₁ / 2) * r ^ (d + 3 * ε - 5.492) * U := by
          have hexp : r ^ (d + 5 * ε - 3.492) = r ^ (d + 3 * ε - 5.492) * r ^ (2 + 2 * ε) := by
            rw [← Real.rpow_add hr_pos]; congr 1; ring
          rw [hexp]
          have hpos : 0 ≤ (c₁ / 2) * r ^ (d + 3 * ε - 5.492) := by positivity
          calc (c₁ * c_low / 2) * (r ^ (d + 3 * ε - 5.492) * r ^ (2 + 2 * ε))
              = ((c₁ / 2) * r ^ (d + 3 * ε - 5.492)) * (c_low * r ^ (2 + 2 * ε)) := by ring
            _ ≤ ((c₁ / 2) * r ^ (d + 3 * ε - 5.492)) * U :=
                mul_le_mul_of_nonneg_left hU_low hpos
        linarith
      · right
        have hhalf : (c₁ / 2) * r ^ (d + 3 * ε - 5.492) * U ≤ M₂ * U ^ γ := by linarith
        have hdiv : (c₁ / 2) * r ^ (d + 3 * ε - 5.492) ≤ M₂ * U ^ θ := by
          have hθ_eq : γ - 1 = θ := by
            dsimp only [γ, θ]
            field_simp [hβ_pos.ne']
            ring
          have hUg : U ^ γ / U = U ^ θ := by
            rw [← hθ_eq, Real.rpow_sub hU_pos, Real.rpow_one]
          rw [← hUg, mul_div_assoc', le_div_iff₀ hU_pos]
          exact hhalf
        have hUθ : U ^ θ ≤ (c_low * r ^ (2 + 2 * ε)) ^ θ :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hU_low hθ_neg.le
        have hpow_rhs : (c_low * r ^ (2 + 2 * ε)) ^ θ =
            c_low ^ θ * r ^ ((2 + 2 * ε) * θ) := by
          rw [Real.mul_rpow hc_low.le (by positivity), ← Real.rpow_mul hr_pos.le]
        rw [hpow_rhs] at hUθ
        calc (c₁ / 2) * r ^ (d + 3 * ε - 5.492)
            ≤ M₂ * U ^ θ := hdiv
          _ ≤ M₂ * (c_low ^ θ * r ^ ((2 + 2 * ε) * θ)) := mul_le_mul_of_nonneg_left hUθ hM₂_nn
          _ = (M₂ * c_low ^ θ) * r ^ ((2 + 2 * ε) * θ) := by ring
    rcases Filter.frequently_or_distrib.mp hstep2 with h2a | h2b
    · have hexp := exp_le_of_frequently (by positivity) hM₂_nn h2a
      linarith
    · have hexp := exp_le_of_frequently (by positivity) (by positivity) h2b
      have hmul : (2 + 2 * ε) * θ * (2 * β) ≤ (d + 3 * ε - 5.492) * (2 * β) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
      have hsimp : (2 + 2 * ε) * θ * (2 * β) = (2 + 2 * ε) * (d - β - 4 - 5 * ε) := by
        dsimp only [θ]
        rw [mul_assoc, div_mul_cancel₀ _ (by linarith : (2 * β) ≠ 0)]
      rw [hsimp] at hmul
      dsimp only [β] at hmul
      have hεd : 0 ≤ ε * d := mul_nonneg hε.le (by linarith)
      have hε2 : ε ^ 2 ≤ ε / 1000 := by nlinarith
      nlinarith

/-! ### Measurability of kernel sections and product restriction -/

private lemma measurable_measure_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : α → Measure β) (hκ : Measurable κ) (hfin : ∀ a, κ a univ ≠ ⊤)
    {E : Set (α × β)} (hE : MeasurableSet E) :
    Measurable fun a ↦ κ a (Prod.mk a ⁻¹' E) := by
  let C : Set (Set (α × β)) :=
    Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}
  have hgen : (inferInstance : MeasurableSpace (α × β)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        have heq : Prod.fst ⁻¹' s = s ×ˢ (univ : Set β) := by ext p; simp
        rw [heq]
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨s, hs, univ, MeasurableSet.univ, rfl⟩
      · rintro _ ⟨t, ht, rfl⟩
        have heq : Prod.snd ⁻¹' t = (univ : Set α) ×ˢ t := by ext p; simp
        rw [heq]
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨univ, MeasurableSet.univ, t, ht, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, hs, t, ht, rfl⟩
      exact hs.prod ht
  have hpi : IsPiSystem C := by
    rintro _ ⟨s₁, hs₁, t₁, ht₁, rfl⟩ _ ⟨s₂, hs₂, t₂, ht₂, rfl⟩ _
    rw [Set.prod_inter_prod]
    exact ⟨s₁ ∩ s₂, hs₁.inter hs₂, t₁ ∩ t₂, ht₁.inter ht₂, rfl⟩
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ E hE
  · simp [measurable_const]
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    have heq : (fun a ↦ κ a (Prod.mk a ⁻¹' (s ×ˢ t))) = s.indicator (fun a ↦ κ a t) := by
      funext a
      by_cases ha : a ∈ s
      · have hpre : Prod.mk a ⁻¹' (s ×ˢ t) = t := by ext b; simp [ha]
        rw [hpre, Set.indicator_of_mem ha]
      · have hpre : Prod.mk a ⁻¹' (s ×ˢ t) = ∅ := by ext b; simp [ha]
        rw [hpre, measure_empty]
        simp [Set.indicator, ha]
    rw [heq]
    exact ((Measure.measurable_coe ht).comp hκ).indicator hs
  · intro t ht ih
    have heq : (fun a ↦ κ a (Prod.mk a ⁻¹' tᶜ)) = fun a ↦ κ a univ - κ a (Prod.mk a ⁻¹' t) := by
      funext a
      have hmt : MeasurableSet (Prod.mk a ⁻¹' t) := (measurable_const.prodMk measurable_id) ht
      rw [Set.preimage_compl,
        measure_compl hmt
          (ne_top_of_le_ne_top (hfin a) (measure_mono (Set.subset_univ _)))]
    rw [heq]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hκ).sub ih
  · intro f hdisj hf ih
    have hpart : ∀ N : ℕ, Measurable fun a ↦ ∑ i ∈ Finset.range N, κ a (Prod.mk a ⁻¹' f i) := by
      intro N
      induction N with
      | zero => simp [measurable_const]
      | succ N ihN =>
        simp_rw [Finset.sum_range_succ]
        exact ihN.add (ih N)
    have heq : (fun a ↦ κ a (Prod.mk a ⁻¹' ⋃ i, f i)) =
        fun a ↦ ⨆ N : ℕ, ∑ i ∈ Finset.range N, κ a (Prod.mk a ⁻¹' f i) := by
      funext a
      have hU : Prod.mk a ⁻¹' ⋃ i, f i =
          ⋃ N : ℕ, ⋃ i ∈ Finset.range N, Prod.mk a ⁻¹' f i := by
        ext b
        simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hi⟩, fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩⟩
      have hmono : Monotone fun N : ℕ ↦ ⋃ i ∈ Finset.range N, Prod.mk a ⁻¹' f i := by
        intro N₁ N₂ hle b hb
        simp only [Set.mem_iUnion, Finset.mem_range] at hb ⊢
        obtain ⟨i, hi, hbi⟩ := hb
        exact ⟨i, lt_of_lt_of_le hi hle, hbi⟩
      rw [hU, hmono.measure_iUnion]
      congr 1
      funext N
      have hmf : ∀ i, MeasurableSet (Prod.mk a ⁻¹' f i) :=
        fun i ↦ (measurable_const.prodMk measurable_id) (hf i)
      exact measure_biUnion_finset
        (fun i _ j _ hij ↦ (hdisj hij).preimage (Prod.mk a))
        (fun i _ ↦ hmf i)
    rw [heq]
    exact Measurable.iSup hpart

private noncomputable def restrictKernelProd
    (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (hfin : ∀ A, σ A univ ≠ ⊤)
    (E : Set (Mat 3 2 × Z 3 2)) (hE : MeasurableSet E) :
    ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2) :=
  ⟨fun A ↦ (σ A).restrict (Prod.mk A ⁻¹' E), by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun A ↦ (σ A).restrict (Prod.mk A ⁻¹' E) s) =
        fun A ↦ σ A (Prod.mk A ⁻¹' (E ∩ (Set.univ ×ˢ s))) := by
      funext A
      rw [Measure.restrict_apply hs]
      congr 1
      ext z
      simp [and_comm]
    rw [heq]
    exact measurable_measure_section σ σ.measurable hfin (hE.inter (MeasurableSet.univ.prod hs))⟩

private lemma restrictKernelProd_apply
    (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (hfin : ∀ A, σ A univ ≠ ⊤)
    (E : Set (Mat 3 2 × Z 3 2)) (hE : MeasurableSet E) (A : Mat 3 2) :
    restrictKernelProd σ hfin E hE A = (σ A).restrict (Prod.mk A ⁻¹' E) := rfl

/-! ### Ball bounds from cube bounds and Gaussian energy bounds -/

private lemma cells_ball_five (x : Z 3 2) {r : ℝ} {j : ℕ} (hr : r ≤ (2 : ℝ)⁻¹ ^ j) :
    ∃ P : Finset ((Fin 3 → ℤ) × (Fin 2 → ℤ)), P.card ≤ 243 ∧
      ∀ w ∈ Metric.closedBall x r, cell j w ∈ P := by
  let P : Finset ((Fin 3 → ℤ) × (Fin 2 → ℤ)) :=
    (Fintype.piFinset fun a : Fin 3 ↦
        Finset.Icc (⌊(2 : ℝ) ^ j * x.1 a⌋ - 1) (⌊(2 : ℝ) ^ j * x.1 a⌋ + 1)) ×ˢ
      (Fintype.piFinset fun a : Fin 2 ↦
        Finset.Icc (⌊(2 : ℝ) ^ j * x.2 a⌋ - 1) (⌊(2 : ℝ) ^ j * x.2 a⌋ + 1))
  refine ⟨P, ?_, ?_⟩
  · have h3 : ∀ c : ℤ, (Finset.Icc (c - 1) (c + 1)).card = 3 := fun c ↦ by
      rw [Int.card_Icc]; omega
    simp only [P, Finset.card_product, Fintype.card_piFinset, h3, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  · intro w hw
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hw
    have hnear : ∀ a b : ℝ, |a - b| ≤ (2 : ℝ)⁻¹ ^ j →
        ⌊(2 : ℝ) ^ j * a⌋ ∈ Finset.Icc (⌊(2 : ℝ) ^ j * b⌋ - 1) (⌊(2 : ℝ) ^ j * b⌋ + 1) := by
      intro a b hab
      have hmul : |(2 : ℝ) ^ j * a - (2 : ℝ) ^ j * b| ≤ 1 := by
        have h1 : (2 : ℝ) ^ j * a - (2 : ℝ) ^ j * b = (2 : ℝ) ^ j * (a - b) := by ring
        have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        rw [h1, abs_mul, abs_of_pos h2j]
        have hinv : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j = 1 := by rw [← mul_pow]; norm_num
        exact (mul_le_mul_of_nonneg_left hab h2j.le).trans_eq hinv
      rw [abs_le] at hmul
      rw [Finset.mem_Icc]
      constructor
      · exact Int.le_floor.mpr (by push_cast; linarith [Int.floor_le ((2 : ℝ) ^ j * b)])
      · have hlt : ((⌊(2 : ℝ) ^ j * a⌋ : ℤ) : ℝ) < ((⌊(2 : ℝ) ^ j * b⌋ + 2 : ℤ) : ℝ) := by
          push_cast
          linarith [Int.floor_le ((2 : ℝ) ^ j * a), Int.lt_floor_add_one ((2 : ℝ) ^ j * b)]
        have hltz : ⌊(2 : ℝ) ^ j * a⌋ < ⌊(2 : ℝ) ^ j * b⌋ + 2 := Int.cast_lt.mp hlt
        omega
    simp only [P, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun a ↦ hnear (w.1 a) (x.1 a) ?_, fun a ↦ hnear (w.2 a) (x.2 a) ?_⟩
    · rw [← PiLp.sub_apply]
      exact (abs_coord_le_norm (w.1 - x.1) a).trans ((dist_eq_norm w.1 x.1 ▸ hw.1).trans hr)
    · rw [← PiLp.sub_apply]
      exact (abs_coord_le_norm (w.2 - x.2) a).trans ((dist_eq_norm w.2 x.2 ▸ hw.2).trans hr)

private lemma frost_restrict_five (μ₀ : Measure (Z 3 2)) [IsFiniteMeasure μ₀]
    {S : Set (Z 3 2)} {d : ℝ} (hd : 0 < d) {i₀ : ℕ}
    (hS : ∀ z ∈ S, ∀ j : ℕ, i₀ ≤ j → μ₀.real (cube j (cell j z)) ≤ (2 : ℝ) ^ (-(j : ℝ) * d)) :
    ∃ C : ℝ, 0 ≤ C ∧ Frost (μ₀.restrict S) d C := by
  let C : ℝ := max (μ₀.real univ * (2 : ℝ) ^ ((i₀ : ℝ) * d)) (243 * (2 : ℝ) ^ d)
  refine ⟨C, le_trans (by positivity) (le_max_right _ _), fun x r hr ↦ ?_⟩
  by_cases hbig : (2 : ℝ)⁻¹ ^ i₀ < r
  · have hle : μ₀.real univ ≤ C * r ^ d := by
      have h1 : (2 : ℝ) ^ (-(i₀ : ℝ) * d) ≤ r ^ d := by
        rw [← inv_two_pow_rpow_eq]
        exact Real.rpow_le_rpow (inv_two_pow_pos _).le hbig.le hd.le
      have hprod : (2 : ℝ) ^ ((i₀ : ℝ) * d) * (2 : ℝ) ^ (-(i₀ : ℝ) * d) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have h0 : (i₀ : ℝ) * d + -(i₀ : ℝ) * d = 0 := by ring
        rw [h0, Real.rpow_zero]
      have hC1 : μ₀.real univ * (2 : ℝ) ^ ((i₀ : ℝ) * d) ≤ C := le_max_left _ _
      calc μ₀.real univ
          = μ₀.real univ * ((2 : ℝ) ^ ((i₀ : ℝ) * d) * (2 : ℝ) ^ (-(i₀ : ℝ) * d)) := by
            rw [hprod, mul_one]
        _ = (μ₀.real univ * (2 : ℝ) ^ ((i₀ : ℝ) * d)) * (2 : ℝ) ^ (-(i₀ : ℝ) * d) := by ring
        _ ≤ C * r ^ d := mul_le_mul hC1 h1 (by positivity) (le_trans (by positivity) (le_max_right _ _))
    calc (μ₀.restrict S) (Metric.closedBall x r)
        ≤ μ₀ (Metric.closedBall x r) :=
          measure_le_apply Measure.restrict_le_self Metric.isClosed_closedBall.measurableSet
      _ ≤ μ₀ univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal (μ₀.real univ) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ₀ univ)]
      _ ≤ ENNReal.ofReal (C * r ^ d) := ENNReal.ofReal_le_ofReal hle
  · push_neg at hbig
    obtain ⟨j, hj_ge, hj_lt, hj_le⟩ := exists_dyadic_bracket_ge hr hbig
    obtain ⟨P, hPcard, hPcov⟩ := cells_ball_five x hj_le
    have hsub : Metric.closedBall x r ⊆ ⋃ q ∈ P, cube j q :=
      fun w hw ↦ Set.mem_biUnion (hPcov w hw) rfl
    have hq_le : ∀ q ∈ P, (μ₀.restrict S) (cube j q) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * d)) := by
      intro q _
      by_cases hne : (cube j q ∩ S).Nonempty
      · obtain ⟨z, hzq, hzS⟩ := hne
        have hq_eq : cell j z = q := hzq
        have hcube : cube j q = cube j (cell j z) := by rw [hq_eq]
        calc (μ₀.restrict S) (cube j q)
            ≤ μ₀ (cube j q) :=
              measure_le_apply Measure.restrict_le_self (measurableSet_cube_five j q)
          _ = ENNReal.ofReal (μ₀.real (cube j (cell j z))) := by
              rw [hcube, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ₀ _)]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * d)) :=
              ENNReal.ofReal_le_ofReal (hS z hzS j hj_ge)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [Measure.restrict_apply (measurableSet_cube_five j q), hne, measure_empty]
        exact zero_le
    have h2r : (2 : ℝ) ^ (-(j : ℝ) * d) ≤ (2 : ℝ) ^ d * r ^ d := by
      rw [← inv_two_pow_rpow_eq, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
      refine Real.rpow_le_rpow (inv_two_pow_pos j).le ?_ hd.le
      have h2 : (2 : ℝ)⁻¹ ^ j = 2 * (2 : ℝ)⁻¹ ^ (j + 1) := by rw [pow_succ]; ring
      linarith
    calc (μ₀.restrict S) (Metric.closedBall x r)
        ≤ (μ₀.restrict S) (⋃ q ∈ P, cube j q) := measure_mono hsub
      _ ≤ ∑ q ∈ P, (μ₀.restrict S) (cube j q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ P, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * d)) := Finset.sum_le_sum hq_le
      _ = (P.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * d)) := by simp
      _ ≤ (243 : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * d)) := by
          gcongr; exact_mod_cast hPcard
      _ = ENNReal.ofReal (243 * (2 : ℝ) ^ (-(j : ℝ) * d)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 243)]
          norm_num
      _ ≤ ENNReal.ofReal (C * r ^ d) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hC2 : 243 * (2 : ℝ) ^ d ≤ C := le_max_right _ _
          calc 243 * (2 : ℝ) ^ (-(j : ℝ) * d)
              ≤ 243 * ((2 : ℝ) ^ d * r ^ d) := mul_le_mul_of_nonneg_left h2r (by norm_num)
            _ = (243 * (2 : ℝ) ^ d) * r ^ d := by ring
            _ ≤ C * r ^ d := mul_le_mul_of_nonneg_right hC2 (by positivity)

private lemma ae_ball_bound_of_gE (A : Mat 3 2) (τ : Measure (Z 3 2)) [IsFiniteMeasure τ]
    {β β₁ C_A : ℝ} (hβ : 0 < β) (hβ₁ : β < β₁)
    (hgE : ∀ t : ℝ, 0 < t → t ≤ 1 → gE t (τ.map (PA A)) (τ.map (PA A)) ≤ C_A * t ^ β₁) :
    ∀ᵐ z ∂τ, ∀ᶠ j : ℕ in atTop,
      (τ.map (PA A)) (Metric.closedBall (PA A z) ((2 : ℝ)⁻¹ ^ j)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * β)) := by
  set ν := τ.map (PA A)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_map_PA_five A τ
  let Bad : ℕ → Set (E 2) := fun j ↦
    {x | ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * β)) < ν (Metric.closedBall x ((2 : ℝ)⁻¹ ^ j))}
  have hmeas_ball : ∀ t : ℝ, Measurable fun x : E 2 ↦ ν (Metric.closedBall x t) := by
    intro t
    have hclosed : IsClosed {p : E 2 × E 2 | dist p.2 p.1 ≤ t} :=
      isClosed_le (continuous_snd.dist continuous_fst) continuous_const
    exact measurable_measure_section (fun _ : E 2 ↦ ν) measurable_const
      (fun _ ↦ measure_ne_top ν univ) hclosed.measurableSet
  have hsum : ∑' j : ℕ, τ (PA A ⁻¹' Bad j) ≠ ⊤ := by
    have hle : ∀ j : ℕ, τ (PA A ⁻¹' Bad j) ≤
        ENNReal.ofReal (Real.exp (1 / 2) * max C_A 0) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (β₁ - β))) := by
      intro j
      set t : ℝ := (2 : ℝ)⁻¹ ^ j
      have ht : 0 < t := inv_two_pow_pos j
      have ht1 : t ≤ 1 := inv_two_pow_le_one j
      have hBad_meas : MeasurableSet (Bad j) :=
        measurableSet_lt measurable_const (hmeas_ball t)
      have hmap : τ (PA A ⁻¹' Bad j) = ν (Bad j) :=
        (Measure.map_apply (measurable_PA_five A) hBad_meas).symm
      rw [hmap]
      have hlint : ∫⁻ x, ν (Metric.closedBall x t) ∂ν ≤
          ENNReal.ofReal (Real.exp (1 / 2) * max C_A 0 * t ^ β₁) := by
        have hpt : ∀ x : E 2,
            ENNReal.ofReal (Real.exp (-1 / 2)) * ν (Metric.closedBall x t) ≤
              ENNReal.ofReal (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) := by
          intro x
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Metric.closedBall x t)),
            ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc Real.exp (-1 / 2) * (ν (Metric.closedBall x t)).toReal
              = ∫ _y in Metric.closedBall x t, Real.exp (-1 / 2) ∂ν := by
                rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
            _ ≤ ∫ y in Metric.closedBall x t, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν := by
                refine setIntegral_mono_on (integrable_const _).integrableOn
                  (integrable_gauss_inner_five t ν x).integrableOn
                  Metric.isClosed_closedBall.measurableSet ?_
                intro y hy
                apply Real.exp_le_exp.mpr
                rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
                have hsq : ‖x - y‖ ^ 2 ≤ t ^ 2 := by nlinarith [norm_nonneg (x - y)]
                have ht2 : 0 < 2 * t ^ 2 := by positivity
                rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) ht2]
                linarith
            _ ≤ ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν :=
                setIntegral_le_integral (integrable_gauss_inner_five t ν x)
                  (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        have hmul_int : ENNReal.ofReal (Real.exp (-1 / 2)) * ∫⁻ x, ν (Metric.closedBall x t) ∂ν ≤
            ENNReal.ofReal (gE t ν ν) := by
          rw [← lintegral_const_mul _ (hmeas_ball t)]
          calc ∫⁻ x, ENNReal.ofReal (Real.exp (-1 / 2)) * ν (Metric.closedBall x t) ∂ν
              ≤ ∫⁻ x, ENNReal.ofReal (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) ∂ν :=
                lintegral_mono hpt
            _ = ENNReal.ofReal (gE t ν ν) :=
                (ofReal_integral_eq_lintegral_ofReal (integrable_gauss_outer_five t ν ν)
                  (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)).symm
        have hexp_inv : ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (-1 / 2)) = 1 := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          have h0 : (1 / 2 : ℝ) + -1 / 2 = 0 := by ring
          rw [h0, Real.exp_zero, ENNReal.ofReal_one]
        calc ∫⁻ x, ν (Metric.closedBall x t) ∂ν
            = ENNReal.ofReal (Real.exp (1 / 2)) *
                (ENNReal.ofReal (Real.exp (-1 / 2)) * ∫⁻ x, ν (Metric.closedBall x t) ∂ν) := by
              rw [← mul_assoc, hexp_inv, one_mul]
          _ ≤ ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (gE t ν ν) := by gcongr
          _ = ENNReal.ofReal (Real.exp (1 / 2) * gE t ν ν) :=
              (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
          _ ≤ ENNReal.ofReal (Real.exp (1 / 2) * max C_A 0 * t ^ β₁) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := hgE t ht ht1
              have h2 : C_A * t ^ β₁ ≤ max C_A 0 * t ^ β₁ :=
                mul_le_mul_of_nonneg_right (le_max_left C_A 0) (by positivity)
              have h3 : Real.exp (1 / 2) * gE t ν ν ≤ Real.exp (1 / 2) * (max C_A 0 * t ^ β₁) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_nonneg _)
              exact h3.trans_eq (by ring)
      have hmarkov : ENNReal.ofReal (t ^ β) * ν (Bad j) ≤
          ENNReal.ofReal (Real.exp (1 / 2) * max C_A 0 * t ^ β₁) := by
        have hsub : Bad j ⊆ {x | ENNReal.ofReal (t ^ β) ≤ ν (Metric.closedBall x t)} := by
          intro x hx
          dsimp only [Bad, Set.mem_setOf_eq] at hx
          change ENNReal.ofReal (t ^ β) ≤ ν (Metric.closedBall x t)
          rw [inv_two_pow_rpow_eq]
          exact le_of_lt hx
        have hmon : ν (Bad j) ≤ ν {x | ENNReal.ofReal (t ^ β) ≤ ν (Metric.closedBall x t)} :=
          measure_mono hsub
        calc ENNReal.ofReal (t ^ β) * ν (Bad j)
            ≤ ENNReal.ofReal (t ^ β) * ν {x | ENNReal.ofReal (t ^ β) ≤ ν (Metric.closedBall x t)} := by
              gcongr
          _ ≤ ∫⁻ x, ν (Metric.closedBall x t) ∂ν :=
              mul_meas_ge_le_lintegral₀ (hmeas_ball t).aemeasurable _
          _ ≤ ENNReal.ofReal (Real.exp (1 / 2) * max C_A 0 * t ^ β₁) := hlint
      have htb_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht β
      have hinv : ENNReal.ofReal ((t ^ β)⁻¹) * ENNReal.ofReal (t ^ β) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ htb_pos.ne', ENNReal.ofReal_one]
      calc ν (Bad j)
          = ENNReal.ofReal ((t ^ β)⁻¹) * (ENNReal.ofReal (t ^ β) * ν (Bad j)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ ENNReal.ofReal ((t ^ β)⁻¹) * ENNReal.ofReal (Real.exp (1 / 2) * max C_A 0 * t ^ β₁) := by
            gcongr
        _ = ENNReal.ofReal ((t ^ β)⁻¹ * (Real.exp (1 / 2) * max C_A 0 * t ^ β₁)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (Real.exp (1 / 2) * max C_A 0) *
              ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (β₁ - β))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have ht_sub : (2 : ℝ) ^ (-(j : ℝ) * (β₁ - β)) = t ^ (β₁ - β) :=
              (inv_two_pow_rpow_eq j (β₁ - β)).symm
            rw [ht_sub, Real.rpow_sub ht, div_eq_mul_inv]
            ring
    have hbound : ENNReal.ofReal (Real.exp (1 / 2) * max C_A 0) *
        (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * (β₁ - β)))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (tsum_ennreal_two_neg_ne_top (sub_pos.mpr hβ₁))
    refine ne_top_of_le_ne_top hbound ?_
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hle
  filter_upwards [ae_eventually_notMem hsum] with z hz
  exact hz.mono fun j hj ↦ not_lt.mp hj

/-! ### Helpers for `spatial_exponent` -/

private lemma freq_heavy_mass_five (μ σA : Measure (Z 3 2)) [IsFiniteMeasure σA]
    (hσA_ne : σA ≠ 0) {q ε : ℝ} (hε : 0 < ε)
    (hA_H : ∀ᵐ z ∂σA, ∃ᶠ j : ℕ in atTop, z ∈ heavy μ j q) :
    ∃ᶠ i : ℕ in atTop, ((2 : ℝ)⁻¹ ^ i) ^ ε ≤ σA.real (heavy μ i q) := by
  by_contra hnot_i
  rw [Filter.not_frequently] at hnot_i
  have hsum_top : ∑' i : ℕ, σA (heavy μ i q) ≠ ⊤ := by
    rw [Filter.eventually_atTop] at hnot_i
    obtain ⟨N, hN⟩ := hnot_i
    let C : ℝ≥0∞ := max 1 (σA univ * ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) * ε)))
    have hC_top : C ≠ ⊤ := by
      have h1 : (1 : ℝ≥0∞) < ⊤ := ENNReal.one_lt_top
      have h2 : σA univ * ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) * ε)) < ⊤ :=
        lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (measure_ne_top σA univ) ENNReal.ofReal_ne_top)
      exact (max_lt h1 h2).ne
    have hle : ∀ i : ℕ, σA (heavy μ i q) ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) := by
      intro i
      by_cases hNi : N ≤ i
      · have hC1 : (1 : ℝ≥0∞) ≤ C := le_max_left _ _
        have hk := not_le.mp (hN i hNi)
        calc σA (heavy μ i q)
            = ENNReal.ofReal (σA.real (heavy μ i q)) := by
                rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top σA _)]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) := by
                rw [← inv_two_pow_rpow_eq]
                exact ENNReal.ofReal_le_ofReal hk.le
          _ = 1 * ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) := (one_mul _).symm
          _ ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) := by gcongr
      · have hlt : i < N := not_le.mp hNi
        have hinv : ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) * ε)) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * ε)) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have h0 : (N : ℝ) * ε + -(N : ℝ) * ε = 0 := by ring
          rw [h0, Real.rpow_zero, ENNReal.ofReal_one]
        have hpow : ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * ε)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) := by
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hlt
          nlinarith
        have hC2 : σA univ * ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) * ε)) ≤ C := le_max_right _ _
        calc σA (heavy μ i q)
            ≤ σA univ := measure_mono (Set.subset_univ _)
          _ = σA univ * (ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) * ε)) *
                ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * ε))) := by rw [hinv, mul_one]
          _ = (σA univ * ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) * ε))) *
                ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ) * ε)) := by rw [mul_assoc]
          _ ≤ C * ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) := by gcongr
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC_top (tsum_ennreal_two_neg_ne_top hε)) ?_
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hle
  have hae_not := ae_eventually_notMem hsum_top
  haveI : (ae σA).NeBot := ae_neBot_of_ne_zero hσA_ne
  obtain ⟨z, hz1, hz2⟩ := (hae_not.and hA_H).exists
  exact (Filter.not_frequently.mpr hz1) hz2

private lemma spatial_comparison_lower_five (A : Mat 3 2) (μ σA : Measure (Z 3 2))
    [IsFiniteMeasure μ] [IsFiniteMeasure σA]
    {d ε c_cmp : ℝ} (hσA_frost : Frost σA 3.492 1)
    (h_cmp : ∀ (μ' σ' : Measure (Z 3 2)) [IsFiniteMeasure μ'] [IsFiniteMeasure σ'] (i : ℕ) (κ : ℝ),
      0 ≤ κ → (∀ q, κ * σ'.real (cube i q) ≤ μ'.real (cube i q)) →
      c_cmp * κ * (2 : ℝ) ^ (i * 2) * gE ((2 : ℝ)⁻¹ ^ i) (σ'.map (PA A)) (σ'.map (PA A)) ≤
        J ((2 : ℝ)⁻¹ ^ i) (μ'.map (PA A)) (σ'.map (PA A)))
    (i : ℕ) :
    (c_cmp * (6 : ℝ) ^ (-(3.492 : ℝ))) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) *
        gE ((2 : ℝ)⁻¹ ^ i) ((σA.restrict (heavy μ i (d + 3 * ε))).map (PA A))
          ((σA.restrict (heavy μ i (d + 3 * ε))).map (PA A)) ≤
      J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) ((σA.restrict (heavy μ i (d + 3 * ε))).map (PA A)) := by
  set r : ℝ := (2 : ℝ)⁻¹ ^ i
  have hr_pos : 0 < r := inv_two_pow_pos i
  set τ := σA.restrict (heavy μ i (d + 3 * ε))
  haveI : IsFiniteMeasure τ := inferInstance
  let κ : ℝ := (6 : ℝ) ^ (-(3.492 : ℝ)) * r ^ (d + 3 * ε - 3.492)
  have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
  have hκ_le : ∀ q, κ * τ.real (cube i q) ≤ μ.real (cube i q) := by
    intro q
    by_cases hne : (cube i q ∩ heavy μ i (d + 3 * ε)).Nonempty
    · obtain ⟨z, hzq, hzh⟩ := hne
      have hq_eq : cell i z = q := hzq
      have hcube : cube i q = cube i (cell i z) := by rw [hq_eq]
      have hμ_ge : r ^ (d + 3 * ε) ≤ μ.real (cube i q) := by
        dsimp only [r]
        rw [hcube, inv_two_pow_rpow_eq]
        exact hzh
      have hτ_le : τ.real (cube i q) ≤ (6 : ℝ) ^ (3.492 : ℝ) * r ^ (3.492 : ℝ) := by
        have hball : τ (cube i q) ≤ ENNReal.ofReal (1 * (6 * r) ^ (3.492 : ℝ)) :=
          ((measure_le_apply Measure.restrict_le_self (measurableSet_cube_five i q)).trans
            (measure_mono (cube_subset_closedBall_six i hzq))).trans
            (hσA_frost z (6 * r) (by positivity))
        have hreal : τ.real (cube i q) ≤ (6 * r) ^ (3.492 : ℝ) := by
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by simpa using hball)
        exact hreal.trans_eq (Real.mul_rpow (by norm_num) hr_pos.le)
      calc κ * τ.real (cube i q)
          ≤ κ * ((6 : ℝ) ^ (3.492 : ℝ) * r ^ (3.492 : ℝ)) :=
            mul_le_mul_of_nonneg_left hτ_le hκ_nn
        _ = r ^ (d + 3 * ε) := by
            dsimp only [κ]
            have h6 : (6 : ℝ) ^ (-(3.492 : ℝ)) * (6 : ℝ) ^ (3.492 : ℝ) = 1 := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 6)]
              have h0 : -(3.492 : ℝ) + 3.492 = 0 := by ring
              rw [h0, Real.rpow_zero]
            have hrp : r ^ (d + 3 * ε - 3.492) * r ^ (3.492 : ℝ) = r ^ (d + 3 * ε) := by
              rw [← Real.rpow_add hr_pos]; congr 1; ring
            calc (6 : ℝ) ^ (-(3.492 : ℝ)) * r ^ (d + 3 * ε - 3.492) *
                  ((6 : ℝ) ^ (3.492 : ℝ) * r ^ (3.492 : ℝ))
                = ((6 : ℝ) ^ (-(3.492 : ℝ)) * (6 : ℝ) ^ (3.492 : ℝ)) *
                  (r ^ (d + 3 * ε - 3.492) * r ^ (3.492 : ℝ)) := by ring
              _ = r ^ (d + 3 * ε) := by rw [h6, hrp, one_mul]
        _ ≤ μ.real (cube i q) := hμ_ge
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : τ (cube i q) = 0 := by
        rw [Measure.restrict_apply (measurableSet_cube_five i q), hne, measure_empty]
      rw [measureReal_def, h0, ENNReal.toReal_zero, mul_zero, measureReal_def]
      exact ENNReal.toReal_nonneg
  have hcmp := h_cmp μ τ i κ hκ_nn hκ_le
  refine le_trans ?_ hcmp
  have h2m : ((2 : ℝ) ^ (i * 2)) = r ^ (-2 : ℝ) := by
    dsimp only [r]
    rw [inv_two_pow_rpow_eq, ← Real.rpow_natCast (2 : ℝ) (i * 2)]
    congr 1; push_cast; ring
  have hexp : r ^ (d + 3 * ε - 5.492) = r ^ (d + 3 * ε - 3.492) * r ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  change (c_cmp * (6 : ℝ) ^ (-(3.492 : ℝ))) * r ^ (d + 3 * ε - 5.492) *
      gE r (τ.map (PA A)) (τ.map (PA A)) ≤
    c_cmp * κ * (2 : ℝ) ^ (i * 2) * gE r (τ.map (PA A)) (τ.map (PA A))
  rw [h2m, hexp]
  dsimp only [κ]
  exact le_of_eq (by ring)

private lemma spatial_dop5_bound_five (A : Mat 3 2) {K : Set (Z 3 2)}
    (μ σA τ : Measure (Z 3 2)) [IsFiniteMeasure μ] [IsFiniteMeasure σA]
    (hμ_K : μ Kᶜ = 0) (hτ_le : τ ≤ σA)
    (Q₀ : Finset ((Fin 3 → ℤ) × (Fin 2 → ℤ))) (hQ₀ : ∀ z ∈ K, cell 0 z ∈ Q₀)
    {d β ε C_β C_A C_dop0 : ℝ} (hC_dop0_nn : 0 ≤ C_dop0) (hC_A_nn : 0 ≤ C_A)
    (hSE_sum : ∀ l : ℕ, ∑ q ∈ Q₀, SE 5 ((2 : ℝ)⁻¹ ^ l) ((μ.restrict (cube 0 q)).map (PA A)) ≤
      C_A * (2 : ℝ) ^ (-(l : ℝ) * (d - 2 - ε)))
    (h_dop_J : ∀ (α β' : Measure (E 2)) [IsFiniteMeasure α] [IsFiniteMeasure β'] (l : ℕ),
      |dop 5 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) α β') l| ≤
        C_dop0 * √(SE 5 ((2 : ℝ)⁻¹ ^ l) α) *
          √(((2 : ℝ)⁻¹ ^ l) ^ (-((2 : ℕ) : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) β' β'))
    (hσA_gE : ∀ t : ℝ, 0 < t → t ≤ 1 → gE t (σA.map (PA A)) (σA.map (PA A)) ≤ C_β * t ^ β)
    (i l : ℕ) :
    |dop 5 (fun l' ↦ J ((2 : ℝ)⁻¹ ^ l') (μ.map (PA A)) (τ.map (PA A))) l| ≤
      if l < i then
        (C_dop0 * √((Q₀.card : ℝ) * C_A)) * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) *
          ((2 : ℝ)⁻¹ ^ i)⁻¹ * √(gE ((2 : ℝ)⁻¹ ^ i) (τ.map (PA A)) (τ.map (PA A)))
      else
        (C_dop0 * √((Q₀.card : ℝ) * C_A)) * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 4 - ε) / 2) *
          √(min (gE ((2 : ℝ)⁻¹ ^ i) (τ.map (PA A)) (τ.map (PA A)))
            (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β)) := by
  haveI : IsFiniteMeasure τ := isFiniteMeasure_of_le σA hτ_le
  set η := τ.map (PA A)
  haveI : IsFiniteMeasure η := isFiniteMeasure_map_PA_five A τ
  haveI : IsFiniteMeasure (σA.map (PA A)) := isFiniteMeasure_map_PA_five A σA
  set r : ℝ := (2 : ℝ)⁻¹ ^ i
  set U : ℝ := gE r η η
  set C₁ : ℝ := C_dop0 * √((Q₀.card : ℝ) * C_A)
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hη_le : η ≤ σA.map (PA A) := map_mono_of_le hτ_le (measurable_PA_five A)
  have hμ_sum : μ.map (PA A) = ∑ q ∈ Q₀, (μ.restrict (cube 0 q)).map (PA A) := by
    rw [← map_finset_sum_measure Q₀ (fun q ↦ μ.restrict (cube 0 q)) (measurable_PA_five A),
      ← measure_eq_finset_sum_restrict_cubes hμ_K Q₀ hQ₀]
  have hP_sum : (fun l' ↦ J ((2 : ℝ)⁻¹ ^ l') (μ.map (PA A)) η) =
      fun l' ↦ ∑ q ∈ Q₀, J ((2 : ℝ)⁻¹ ^ l') ((μ.restrict (cube 0 q)).map (PA A)) η := by
    funext l'
    rw [hμ_sum]
    exact J_finset_sum_left Q₀ (fun q ↦ (μ.restrict (cube 0 q)).map (PA A))
      (fun q _ ↦ isFiniteMeasure_map_PA_five A _) η _
  have hdop_split : dop 5 (fun l' ↦ J ((2 : ℝ)⁻¹ ^ l') (μ.map (PA A)) η) l =
      ∑ q ∈ Q₀, dop 5 (fun l' ↦ J ((2 : ℝ)⁻¹ ^ l') ((μ.restrict (cube 0 q)).map (PA A)) η) l := by
    rw [hP_sum, dop_finset_sum]
  have hstep_cs : |dop 5 (fun l' ↦ J ((2 : ℝ)⁻¹ ^ l') (μ.map (PA A)) η) l| ≤
      C₁ * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) *
        √(((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η) := by
    rw [hdop_split]
    have h1 : |∑ q ∈ Q₀,
        dop 5 (fun l' ↦ J ((2 : ℝ)⁻¹ ^ l') ((μ.restrict (cube 0 q)).map (PA A)) η) l| ≤
        ∑ q ∈ Q₀, C_dop0 * √(SE 5 ((2 : ℝ)⁻¹ ^ l) ((μ.restrict (cube 0 q)).map (PA A))) *
          √(((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      haveI : IsFiniteMeasure ((μ.restrict (cube 0 q)).map (PA A)) :=
        isFiniteMeasure_map_PA_five A _
      simpa using h_dop_J _ η l
    have h2 : ∑ q ∈ Q₀, C_dop0 * √(SE 5 ((2 : ℝ)⁻¹ ^ l) ((μ.restrict (cube 0 q)).map (PA A))) *
          √(((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η) =
        C_dop0 * (∑ q ∈ Q₀, √(SE 5 ((2 : ℝ)⁻¹ ^ l) ((μ.restrict (cube 0 q)).map (PA A)))) *
          √(((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have h3 : ∑ q ∈ Q₀, √(SE 5 ((2 : ℝ)⁻¹ ^ l) ((μ.restrict (cube 0 q)).map (PA A))) ≤
        √((Q₀.card : ℝ) * C_A) * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) := by
      calc ∑ q ∈ Q₀, √(SE 5 ((2 : ℝ)⁻¹ ^ l) ((μ.restrict (cube 0 q)).map (PA A)))
          ≤ √((Q₀.card : ℝ) * ∑ q ∈ Q₀,
              SE 5 ((2 : ℝ)⁻¹ ^ l) ((μ.restrict (cube 0 q)).map (PA A))) :=
            sum_sqrt_le Q₀ _ fun q _ ↦ SE_nonneg_five 5 _ _
        _ ≤ √((Q₀.card : ℝ) * (C_A * (2 : ℝ) ^ (-(l : ℝ) * (d - 2 - ε)))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hSE_sum l) (Nat.cast_nonneg _))
        _ = √((Q₀.card : ℝ) * C_A) * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) := by
            rw [← mul_assoc, Real.sqrt_mul (by positivity),
              Real.sqrt_eq_rpow ((2 : ℝ) ^ (-(l : ℝ) * (d - 2 - ε))),
              ← inv_two_pow_rpow_eq, ← Real.rpow_mul (inv_two_pow_pos l).le]
            congr 2; ring
    refine h1.trans ?_
    rw [h2]
    have hmul := mul_le_mul_of_nonneg_left h3 hC_dop0_nn
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (Real.sqrt_nonneg (((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η))
    exact hmul2.trans_eq (by dsimp only [C₁]; ring)
  refine hstep_cs.trans ?_
  split_ifs with hlt
  · have hle_t : r ≤ (2 : ℝ)⁻¹ ^ l :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hlt)
    have hdbl := gE_doubling η (inv_two_pow_pos i) hle_t
    have hsqrt_le : √(((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η) ≤ r⁻¹ * √U := by
      have h1 : ((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η ≤ (r⁻¹) ^ 2 * U := by
        calc ((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η
            ≤ ((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * (((2 : ℝ)⁻¹ ^ l / r) ^ (2 : ℝ) * U) :=
              mul_le_mul_of_nonneg_left
                (by rw [Nat.cast_ofNat] at hdbl; exact hdbl) (by positivity)
          _ = (r⁻¹) ^ 2 * U := by
              rw [Real.div_rpow (inv_two_pow_pos l).le (inv_two_pow_pos i).le]
              have hcancel : ((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * ((2 : ℝ)⁻¹ ^ l) ^ (2 : ℝ) = 1 := by
                rw [← Real.rpow_add (inv_two_pow_pos l)]; simp
              have hr2 : r ^ (2 : ℝ) = r ^ (2 : ℕ) := by simpa using Real.rpow_natCast r 2
              rw [hr2]
              calc ((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * (((2 : ℝ)⁻¹ ^ l) ^ (2 : ℝ) / r ^ 2 * U)
                  = (((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * ((2 : ℝ)⁻¹ ^ l) ^ (2 : ℝ)) / r ^ 2 * U := by
                    ring
                _ = 1 / r ^ 2 * U := by rw [hcancel]
                _ = (r⁻¹) ^ 2 * U := by rw [inv_pow, one_div]
      calc √(((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η)
          ≤ √((r⁻¹) ^ 2 * U) := Real.sqrt_le_sqrt h1
        _ = √((r⁻¹) ^ 2) * √U := Real.sqrt_mul (sq_nonneg _) _
        _ = r⁻¹ * √U := by rw [Real.sqrt_sq (inv_nonneg.mpr (inv_two_pow_pos i).le)]
    calc C₁ * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) *
          √(((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η)
        ≤ C₁ * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) * (r⁻¹ * √U) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = C₁ * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) * r⁻¹ * √U := by ring
  · have hle_t : (2 : ℝ)⁻¹ ^ l ≤ r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp hlt)
    have hgE_le_min : gE ((2 : ℝ)⁻¹ ^ l) η η ≤ min U (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β) := by
      refine le_min ?_ ?_
      · exact gE_mono_scale η (inv_two_pow_pos l) hle_t
      · exact (gE_mono_measure _ hη_le hη_le).trans
          (hσA_gE _ (inv_two_pow_pos l) (inv_two_pow_le_one l))
    have hsqrt_le : √(((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η) ≤
        ((2 : ℝ)⁻¹ ^ l) ^ (-1 : ℝ) * √(min U (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β)) := by
      have hpow : ((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) = (((2 : ℝ)⁻¹ ^ l) ^ (-1 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (inv_two_pow_pos l).le]
        congr 1; push_cast; ring
      rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgE_le_min) (by positivity)
    calc C₁ * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) *
          √(((2 : ℝ)⁻¹ ^ l) ^ (-(2 : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) η η)
        ≤ C₁ * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) *
            (((2 : ℝ)⁻¹ ^ l) ^ (-1 : ℝ) * √(min U (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = C₁ * (((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) * ((2 : ℝ)⁻¹ ^ l) ^ (-1 : ℝ)) *
            √(min U (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β)) := by ring
      _ = C₁ * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 4 - ε) / 2) *
            √(min U (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β)) := by
          have hexp : (d - 2 - ε) / 2 + -1 = (d - 4 - ε) / 2 := by ring
          rw [← Real.rpow_add (inv_two_pow_pos l), hexp]

private lemma spatial_scale_ineq_five (A : Mat 3 2) {K : Set (Z 3 2)}
    (μ σA : Measure (Z 3 2)) [IsFiniteMeasure μ] [IsFiniteMeasure σA]
    (hμ_K : μ Kᶜ = 0) (hσA_frost : Frost σA 3.492 1)
    {R : ℝ} (hσA_ball : σA (Metric.closedBall 0 R)ᶜ = 0)
    (Q₀ : Finset ((Fin 3 → ℤ) × (Fin 2 → ℤ))) (hQ₀ : ∀ z ∈ K, cell 0 z ∈ Q₀)
    {d ε C_β C_p C_A C_dop0 K_dop c_low c_cmp : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hd_lo : 3.492 - ε ≤ d)
    (hc_low : 0 < c_low) (hC_β_pos : 0 < C_β) (hC_p_nn : 0 ≤ C_p) (hC_A_nn : 0 ≤ C_A)
    (hC_dop0_nn : 0 ≤ C_dop0)
    (hσA_gE : ∀ t : ℝ, 0 < t → t ≤ 1 →
      gE t (σA.map (PA A)) (σA.map (PA A)) ≤ C_β * t ^ (1.984 - ε))
    (hP_pair : ∀ l : ℕ, J ((2 : ℝ)⁻¹ ^ l) (μ.map (PA A)) (σA.map (PA A)) ≤
      C_p * (2 : ℝ) ^ (-(l : ℝ) * ((d + (1.984 - ε) - 4) / 2 - ε)))
    (hSE_sum : ∀ l : ℕ, ∑ q ∈ Q₀, SE 5 ((2 : ℝ)⁻¹ ^ l) ((μ.restrict (cube 0 q)).map (PA A)) ≤
      C_A * (2 : ℝ) ^ (-(l : ℝ) * (d - 2 - ε)))
    (h_dop_J : ∀ (α β' : Measure (E 2)) [IsFiniteMeasure α] [IsFiniteMeasure β'] (l : ℕ),
      |dop 5 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) α β') l| ≤
        C_dop0 * √(SE 5 ((2 : ℝ)⁻¹ ^ l) α) *
          √(((2 : ℝ)⁻¹ ^ l) ^ (-((2 : ℕ) : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) β' β'))
    (h_dop_solve : ∀ (P g : ℕ → ℝ) (D₀ : ℝ), 0 ≤ D₀ →
      (∀ j < 5, |dop j P 0| ≤ D₀) → (∀ l, 0 ≤ g l) → (∀ l, |dop 5 P l| ≤ g l) →
      Summable g → Tendsto P atTop (𝓝 0) →
      ∀ i : ℕ, |P i| ≤ K_dop * (D₀ * ((4 : ℝ)⁻¹) ^ i +
        ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) * g k + ∑' m : ℕ, g (i + m)))
    (h_gE_low : ∀ (τ : Measure (Z 3 2)) [IsFiniteMeasure τ], τ (Metric.closedBall 0 R)ᶜ = 0 →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        c_low * t ^ ((2 : ℕ) : ℝ) * τ.real univ ^ 2 ≤ gE t (τ.map (PA A)) (τ.map (PA A)))
    (h_cmp : ∀ (μ' σ' : Measure (Z 3 2)) [IsFiniteMeasure μ'] [IsFiniteMeasure σ'] (i : ℕ) (κ : ℝ),
      0 ≤ κ → (∀ q, κ * σ'.real (cube i q) ≤ μ'.real (cube i q)) →
      c_cmp * κ * (2 : ℝ) ^ (i * 2) * gE ((2 : ℝ)⁻¹ ^ i) (σ'.map (PA A)) (σ'.map (PA A)) ≤
        J ((2 : ℝ)⁻¹ ^ i) (μ'.map (PA A)) (σ'.map (PA A)))
    {i : ℕ} (hi : ((2 : ℝ)⁻¹ ^ i) ^ ε ≤ σA.real (heavy μ i (d + 3 * ε))) :
    ∃ U : ℝ,
      c_low * ((2 : ℝ)⁻¹ ^ i) ^ (2 + 2 * ε) ≤ U ∧
      U ≤ C_β * ((2 : ℝ)⁻¹ ^ i) ^ (1.984 - ε) ∧
      (c_cmp * (6 : ℝ) ^ (-(3.492 : ℝ))) * ((2 : ℝ)⁻¹ ^ i) ^ (d + 3 * ε - 5.492) * U ≤
        K_dop * (((2 : ℝ) ^ 4 * C_p) * ((4 : ℝ)⁻¹) ^ i +
          ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) *
            ((C_dop0 * √((Q₀.card : ℝ) * C_A)) * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) *
              ((2 : ℝ)⁻¹ ^ i)⁻¹ * √U) +
          ∑' m : ℕ, (C_dop0 * √((Q₀.card : ℝ) * C_A)) *
            ((2 : ℝ)⁻¹ ^ (i + m)) ^ ((d - 4 - ε) / 2) *
            √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ (1.984 - ε)))) := by
  haveI : IsFiniteMeasure (μ.map (PA A)) := isFiniteMeasure_map_PA_five A μ
  haveI : IsFiniteMeasure (σA.map (PA A)) := isFiniteMeasure_map_PA_five A σA
  set r : ℝ := (2 : ℝ)⁻¹ ^ i
  have hr_pos : 0 < r := inv_two_pow_pos i
  set τ := σA.restrict (heavy μ i (d + 3 * ε))
  haveI : IsFiniteMeasure τ := inferInstance
  set η := τ.map (PA A)
  haveI : IsFiniteMeasure η := isFiniteMeasure_map_PA_five A τ
  set U : ℝ := gE r η η
  set β : ℝ := 1.984 - ε
  set C₁ : ℝ := C_dop0 * √((Q₀.card : ℝ) * C_A)
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  set D₀ : ℝ := (2 : ℝ) ^ 4 * C_p
  have hD₀_nn : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hη_le : η ≤ σA.map (PA A) :=
    map_mono_of_le Measure.restrict_le_self (measurable_PA_five A)
  refine ⟨U, ?_, ?_, ?_⟩
  · have hτ_ball : τ (Metric.closedBall 0 R)ᶜ = 0 :=
      le_antisymm
        ((measure_le_apply Measure.restrict_le_self Metric.isClosed_closedBall.measurableSet.compl).trans_eq
          hσA_ball)
        zero_le
    have hlow := h_gE_low τ hτ_ball r hr_pos (inv_two_pow_le_one i)
    have hmass : r ^ ε ≤ τ.real univ := by
      simpa [τ, r, measureReal_def, Measure.restrict_apply_univ] using hi
    have hsq : r ^ (2 * ε) ≤ τ.real univ ^ 2 := by
      have : (r ^ ε) ^ 2 = r ^ (2 * ε) := by
        rw [← Real.rpow_natCast (r ^ ε) 2, ← Real.rpow_mul hr_pos.le]
        congr 1; push_cast; ring
      rw [← this]
      exact pow_le_pow_left₀ (by positivity) hmass 2
    have hprod : r ^ (2 + 2 * ε) = r ^ (2 : ℝ) * r ^ (2 * ε) :=
      Real.rpow_add hr_pos 2 (2 * ε)
    calc c_low * r ^ (2 + 2 * ε)
        = c_low * r ^ (2 : ℝ) * r ^ (2 * ε) := by rw [hprod]; ring
      _ ≤ c_low * r ^ (2 : ℝ) * τ.real univ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ U := by simpa [U, η, r] using hlow
  · exact (gE_mono_measure r hη_le hη_le).trans (hσA_gE r hr_pos (inv_two_pow_le_one i))
  · let P : ℕ → ℝ := fun l ↦ J ((2 : ℝ)⁻¹ ^ l) (μ.map (PA A)) η
    have hP_low : (c_cmp * (6 : ℝ) ^ (-(3.492 : ℝ))) * r ^ (d + 3 * ε - 5.492) * U ≤ P i :=
      spatial_comparison_lower_five A μ σA hσA_frost h_cmp i
    have hP_nn : ∀ l, 0 ≤ P l := fun l ↦
      mul_nonneg (by positivity) (gE_nonneg_five _ _ _)
    have hP_decay : ∀ l, P l ≤ C_p * (2 : ℝ) ^ (-(l : ℝ) * ((d + β - 4) / 2 - ε)) := fun l ↦
      (J_mono_right (inv_two_pow_pos l) (μ.map (PA A)) hη_le).trans (hP_pair l)
    have hP_bdd : ∀ l, |P l| ≤ C_p := by
      intro l
      rw [abs_of_nonneg (hP_nn l)]
      have hexp_pos : 0 < (d + β - 4) / 2 - ε := by dsimp [β]; linarith
      have hpow1 : (2 : ℝ) ^ (-(l : ℝ) * ((d + β - 4) / 2 - ε)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg l)) hexp_pos.le)
      calc P l ≤ C_p * (2 : ℝ) ^ (-(l : ℝ) * ((d + β - 4) / 2 - ε)) := hP_decay l
        _ ≤ C_p * 1 := mul_le_mul_of_nonneg_left hpow1 hC_p_nn
        _ = C_p := mul_one _
    have hP_tend : Tendsto P atTop (𝓝 0) := by
      have hexp_pos : 0 < (d + β - 4) / 2 - ε := by dsimp [β]; linarith
      set q0 : ℝ := (2 : ℝ) ^ (-((d + β - 4) / 2 - ε))
      have hq0_lt : q0 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hq0_nn : 0 ≤ q0 := by dsimp only [q0]; positivity
      have htend_up : Tendsto (fun l : ℕ ↦ C_p * q0 ^ l) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0_nn hq0_lt).const_mul C_p
      refine squeeze_zero hP_nn (fun l ↦ ?_) htend_up
      have hql : q0 ^ l = (2 : ℝ) ^ (-(l : ℝ) * ((d + β - 4) / 2 - ε)) := by
        rw [← Real.rpow_natCast q0 l, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [hql]
      exact hP_decay l
    have hP_dop0 : ∀ j < 5, |dop j P 0| ≤ D₀ := by
      intro j hj
      calc |dop j P 0| ≤ (2 : ℝ) ^ j * C_p := abs_dop_le_of_bdd P hC_p_nn hP_bdd j 0
        _ ≤ (2 : ℝ) ^ 4 * C_p := by
            gcongr
            · norm_num
            · omega
    let g : ℕ → ℝ := fun l ↦
      if l < i then C₁ * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 2 - ε) / 2) * r⁻¹ * √U
      else C₁ * ((2 : ℝ)⁻¹ ^ l) ^ ((d - 4 - ε) / 2) *
        √(min U (C_β * ((2 : ℝ)⁻¹ ^ l) ^ β))
    have hg_nn : ∀ l, 0 ≤ g l := fun l ↦ by dsimp only [g]; split_ifs <;> positivity
    have hdop5_le : ∀ l, |dop 5 P l| ≤ g l := fun l ↦
      spatial_dop5_bound_five A μ σA τ hμ_K Measure.restrict_le_self Q₀ hQ₀
        hC_dop0_nn hC_A_nn hSE_sum h_dop_J hσA_gE i l
    have hg_sum : Summable g := by
      have hexp : 0 < (d + β - 4 - ε) / 2 := by dsimp [β]; linarith
      set qg : ℝ := (2 : ℝ) ^ (-((d + β - 4 - ε) / 2))
      have hqg_lt : qg < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hshift : Summable fun m : ℕ ↦ g (i + m) := by
        have hdom : ∀ m : ℕ, g (i + m) ≤ (C₁ * √C_β) * qg ^ (i + m) := by
          intro m
          have hnot : ¬ (i + m < i) := by omega
          dsimp only [g]
          rw [if_neg hnot]
          have hmin : √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) ≤
              √C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ (β / 2) := by
            calc √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β))
                ≤ √(C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β) := Real.sqrt_le_sqrt (min_le_right _ _)
              _ = √C_β * √(((2 : ℝ)⁻¹ ^ (i + m)) ^ β) := Real.sqrt_mul hC_β_pos.le _
              _ = √C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ (β / 2) := by
                  rw [Real.sqrt_eq_rpow (((2 : ℝ)⁻¹ ^ (i + m)) ^ β),
                    ← Real.rpow_mul (inv_two_pow_pos _).le]
                  congr 2; ring
          calc C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ ((d - 4 - ε) / 2) *
                √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β))
              ≤ C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ ((d - 4 - ε) / 2) *
                  (√C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ (β / 2)) :=
                mul_le_mul_of_nonneg_left hmin (by positivity)
            _ = (C₁ * √C_β) * (((2 : ℝ)⁻¹ ^ (i + m)) ^ ((d - 4 - ε) / 2) *
                  ((2 : ℝ)⁻¹ ^ (i + m)) ^ (β / 2)) := by ring
            _ = (C₁ * √C_β) * qg ^ (i + m) := by
                rw [← Real.rpow_add (inv_two_pow_pos _), inv_two_pow_rpow_eq,
                  ← Real.rpow_natCast qg (i + m), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                congr 2; ring
        have hqg_nn : 0 ≤ qg := by dsimp only [qg]; positivity
        have hdom_sum : Summable fun m : ℕ ↦ (C₁ * √C_β) * qg ^ (i + m) :=
          ((summable_geometric_of_lt_one hqg_nn hqg_lt).comp_injective
            fun _ _ h ↦ Nat.add_left_cancel h).mul_left _
        exact Summable.of_nonneg_of_le (fun m ↦ hg_nn (i + m)) hdom hdom_sum
      exact (summable_nat_add_iff i).mp (by simpa [add_comm] using hshift)
    have hP_up := h_dop_solve P g D₀ hD₀_nn hP_dop0 hg_nn hdop5_le hg_sum hP_tend i
    have hsum_k : ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) * g k =
        ∑ k ∈ Finset.range i, ((4 : ℝ)⁻¹) ^ (i - k) *
          (C₁ * ((2 : ℝ)⁻¹ ^ k) ^ ((d - 2 - ε) / 2) * r⁻¹ * √U) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [g]
      rw [if_pos (Finset.mem_range.mp hk)]
    have htsum_m : ∑' m : ℕ, g (i + m) =
        ∑' m : ℕ, C₁ * ((2 : ℝ)⁻¹ ^ (i + m)) ^ ((d - 4 - ε) / 2) *
          √(min U (C_β * ((2 : ℝ)⁻¹ ^ (i + m)) ^ β)) := by
      congr 1
      funext m
      dsimp only [g]
      rw [if_neg (by omega)]
    rw [hsum_k, htsum_m] at hP_up
    exact (hP_low.trans (le_abs_self _)).trans hP_up

/-! ### Main theorems -/

/-- The lower local dimension of the average is at least `2s - 2 = 4.984` almost everywhere. -/
theorem spatial_exponent {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ) {p : ℝ}
    (hp : p < 4.984) : ∀ᵐ z ∂avg σ, ∀ᶠ i : ℕ in atTop, z ∉ heavy (avg σ) i p := by
  set μ₀ := avg σ
  haveI : IsFiniteMeasure μ₀ := isFiniteMeasure_avg_five hσ
  by_contra hnot
  let B : Set (Z 3 2) := {z | ∃ᶠ i : ℕ in atTop, z ∈ heavy μ₀ i p}
  have hB_eq : B = ⋂ N : ℕ, ⋃ i : ℕ, ⋃ (_ : N ≤ i), heavy μ₀ i p := by
    ext z
    simp [B, Filter.frequently_atTop]
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_heavy_five μ₀ i p
  have hB_ne : μ₀ B ≠ 0 := by
    intro h0
    apply hnot
    rw [ae_iff]
    have heq : {z | ¬ ∀ᶠ i : ℕ in atTop, z ∉ heavy μ₀ i p} = B := by
      ext z
      simp [B, Filter.not_eventually, Filter.frequently_atTop]
    rw [heq]
    exact h0
  let ε : ℝ := min (1 / 1000) ((4.984 - p) / 20)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 1000 := min_le_left _ _
  have hεp : 20 * ε ≤ 4.984 - p := by
    have hε2 : ε ≤ (4.984 - p) / 20 := min_le_right _ _
    linarith
  set μ₁ := μ₀.restrict B
  have hμ₁_ne : μ₁ ≠ 0 := by
    intro h0
    have : μ₁ univ = 0 := by simp [h0]
    simp [μ₁, hB_ne] at this
  have hμ₁_K : μ₁ Kᶜ = 0 :=
    le_antisymm
      ((measure_le_apply Measure.restrict_le_self hK.isClosed.measurableSet.compl).trans_eq
        (avg_compl_eq_zero_five hK hσ))
      zero_le
  have hμ₁_frost : Frost μ₁ 3.492 (volume.real (box 3 2 1)) :=
    fun x r hr ↦
      (measure_le_apply Measure.restrict_le_self Metric.isClosed_closedBall.measurableSet).trans
        (frost_avg_five hσ x r hr)
  obtain ⟨d, C_μ, S, hd_lo, hd_hi, hS_meas, hμ₁S_ne, hFrost_μ, _, hμ_often⟩ :=
    stratum (k := 3) (m := 2) (μ₀ := μ₁) hμ₁_ne hμ₁_K (s := 3.492) (D := 5) (by norm_num)
      hμ₁_frost (boxCount_five hK) hε (by linarith)
  set T : Set (Z 3 2) := S ∩ B
  have hT_meas : MeasurableSet T := hS_meas.inter hB_meas
  set μ := μ₀.restrict T
  have hμ_eq : μ₁.restrict S = μ := Measure.restrict_restrict hS_meas
  rw [hμ_eq] at hFrost_μ hμ_often
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have : μ univ = 0 := by simp [h0]
    rw [← hμ_eq] at this
    simp [hμ₁S_ne] at this
  have hμ_K : μ Kᶜ = 0 :=
    le_antisymm
      ((measure_le_apply Measure.restrict_le_self hK.isClosed.measurableSet.compl).trans_eq
        (avg_compl_eq_zero_five hK hσ))
      zero_le
  have hd_p : d ≤ p := stratum_dim_le_p hT_meas hμ_ne hFrost_μ fun z hz ↦ hz.2
  have hd_gt2 : (2 : ℝ) < d := by linarith
  -- Choose one good matrix `A`
  let H : Set (Z 3 2) := {z | ∃ᶠ j : ℕ in atTop, z ∈ heavy μ j (d + 3 * ε)}
  have hH_meas : MeasurableSet H := by
    have heq : H = ⋂ N : ℕ, ⋃ j : ℕ, ⋃ (_ : N ≤ j), heavy μ j (d + 3 * ε) := by
      ext z; simp [H, Filter.frequently_atTop]
    rw [heq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_heavy_five μ j (d + 3 * ε)
  have hμHc : μ Hᶜ = 0 := ae_iff.mp hμ_often
  have hae_H : ∀ᵐ A ∂(volume.restrict (box 3 2 1)), ((σ A).restrict T) Hᶜ = 0 := by
    have hint : ∫⁻ A, σ A (Hᶜ ∩ T) ∂(volume.restrict (box 3 2 1)) = 0 := by
      rw [← Measure.bind_apply (hH_meas.compl.inter hT_meas) σ.measurable.aemeasurable]
      change μ₀ (Hᶜ ∩ T) = 0
      rw [← Measure.restrict_apply hH_meas.compl]
      exact hμHc
    have hm : Measurable fun A ↦ σ A (Hᶜ ∩ T) :=
      (Measure.measurable_coe (hH_meas.compl.inter hT_meas)).comp σ.measurable
    filter_upwards [(lintegral_eq_zero_iff hm).mp hint] with A hA
    rw [Measure.restrict_apply hH_meas.compl]
    exact hA
  have hae_gs : ∀ᵐ A ∂(volume.restrict (box 3 2 1)), GoodSource 5 μ d A :=
    ae_restrict_of_ae (ae_goodSource (k := 3) (m := 2) (by omega) (by omega)
      (by push_cast; exact hd_gt2) hFrost_μ 5 (by omega))
  have hae_be : ∀ᵐ A ∂(volume.restrict (box 3 2 1)),
      ∀ β : ℝ, β < 1.984 → ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        gE t ((σ A).map (PA A)) ((σ A).map (PA A)) ≤ C * t ^ β :=
    ae_restrict_of_ae (base_exponent hK hσ)
  have hexA : ∃ A : Mat 3 2,
      GoodSource 5 μ d A ∧
      (∀ β : ℝ, β < 1.984 → ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        gE t ((σ A).map (PA A)) ((σ A).map (PA A)) ≤ C * t ^ β) ∧
      ((σ A).restrict T) Hᶜ = 0 ∧
      (σ A).restrict T ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    have hae0 : ∀ᵐ A ∂(volume.restrict (box 3 2 1)), σ A T = 0 := by
      filter_upwards [hae_gs, hae_be, hae_H] with A hgs hbe hH
      have h0 := hnone A hgs hbe hH
      have : ((σ A).restrict T) univ = 0 := by simp [h0]
      simpa using this
    have hμ0 : μ univ = 0 := by
      change (μ₀.restrict T) univ = 0
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      change avg σ T = 0
      rw [avg, Measure.bind_apply hT_meas σ.measurable.aemeasurable]
      exact (lintegral_congr_ae hae0).trans (by simp)
    exact hμ_ne (Measure.measure_univ_eq_zero.mp hμ0)
  obtain ⟨A, hA_gs, hA_be, hA_H, hσA_ne⟩ := hexA
  set σA := (σ A).restrict T
  haveI : IsFiniteMeasure (σ A) := ⟨lt_of_le_of_lt (hσ.mass_le A) ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure σA := inferInstance
  haveI : IsFiniteMeasure (μ.map (PA A)) := isFiniteMeasure_map_PA_five A μ
  haveI : IsFiniteMeasure (σA.map (PA A)) := isFiniteMeasure_map_PA_five A σA
  haveI : IsFiniteMeasure ((σ A).map (PA A)) := isFiniteMeasure_map_PA_five A (σ A)
  -- Base exponent for `σA` with `β = 1.984 - ε`
  set β : ℝ := 1.984 - ε
  obtain ⟨C_β0, hC_β0⟩ := hA_be β (by dsimp only [β]; linarith)
  set C_β : ℝ := max C_β0 1
  have hC_β_pos : 0 < C_β := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hσA_gE : ∀ t : ℝ, 0 < t → t ≤ 1 →
      gE t (σA.map (PA A)) (σA.map (PA A)) ≤ C_β * t ^ β := by
    intro t ht ht1
    have hle : σA.map (PA A) ≤ (σ A).map (PA A) :=
      map_mono_of_le Measure.restrict_le_self (measurable_PA_five A)
    calc gE t (σA.map (PA A)) (σA.map (PA A))
        ≤ gE t ((σ A).map (PA A)) ((σ A).map (PA A)) := gE_mono_measure t hle hle
      _ ≤ C_β0 * t ^ β := hC_β0 t ht ht1
      _ ≤ C_β * t ^ β := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- Carrier and Frostman property for `σA`
  obtain ⟨F, hF_comp, hFs, hσF⟩ := hσ.carrier A
  have hσA_F : σA Fᶜ = 0 :=
    le_antisymm
      ((measure_le_apply Measure.restrict_le_self hF_comp.isClosed.measurableSet.compl).trans_eq hσF)
      zero_le
  have hσA_frost : Frost σA 3.492 1 :=
    fun x r hr ↦
      (measure_le_apply Measure.restrict_le_self Metric.isClosed_closedBall.measurableSet).trans
        (hσ.frost A x r hr)
  -- Pairing bound for `μ` and `σA`
  obtain ⟨C_p0, hC_p0⟩ := pairing_bound (k := 3) (m := 2) (by omega) (by omega) hK hμ_K
    (by push_cast; exact hd_gt2) (by push_cast; linarith) hFrost_μ (M := 5) (by omega) hA_gs
    hF_comp hFs hσA_F (β := β) (Cβ := C_β) (by dsimp [β]; linarith)
    (by dsimp [β]; push_cast; linarith) hσA_gE hε
  set C_p : ℝ := max C_p0 0
  have hC_p_nn : 0 ≤ C_p := le_max_right _ _
  -- Bounding ball for `K` (and hence `σA`)
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Z 3 2)
  have hσA_ball : σA (Metric.closedBall 0 R)ᶜ = 0 := by
    have hFR : F ⊆ Metric.closedBall 0 R := hFs.trans (fun z hz ↦ hKR hz.1)
    exact measure_mono_null (Set.compl_subset_compl.mpr hFR) hσA_F
  -- Level-0 cubes covering `K`, and `GoodSource` sum bound
  obtain ⟨Q₀, hQ₀⟩ := exists_finset_cubes_zero hK
  obtain ⟨C_A0, hC_A0⟩ := hA_gs ε hε
  set C_A : ℝ := max C_A0 0
  have hC_A_nn : 0 ≤ C_A := le_max_right _ _
  have hSE_sum : ∀ l : ℕ, ∑ q ∈ Q₀, SE 5 ((2 : ℝ)⁻¹ ^ l) ((μ.restrict (cube 0 q)).map (PA A)) ≤
      C_A * (2 : ℝ) ^ (-(l : ℝ) * (d - 2 - ε)) := by
    intro l
    have h1 := hC_A0 l 0 (Nat.zero_le l)
    have h2 : ∑ q ∈ Q₀, ENNReal.ofReal (SE 5 ((2 : ℝ)⁻¹ ^ l) ((μ.restrict (cube 0 q)).map (PA A))) ≤
        ENNReal.ofReal (C_A * (2 : ℝ) ^ (-(l : ℝ) * (d - 2 - ε))) := by
      refine (ENNReal.sum_le_tsum Q₀).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ SE_nonneg_five 5 _ _] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  obtain ⟨C_dop0, hC_dop0_nn, h_dop_J⟩ := dop_J_le 2 5
  obtain ⟨K_dop, hK_dop_nn, h_dop_solve⟩ := dop_solve_5
  obtain ⟨c_low, hc_low, h_gE_low⟩ := gE_lower A R
  obtain ⟨c_cmp, hc_cmp, h_cmp⟩ := comparison A
  have hae_yes : ∀ᵐ z ∂σA, ∃ᶠ j : ℕ in atTop, z ∈ heavy μ j (d + 3 * ε) := by
    rw [ae_iff]
    exact hA_H
  have hfreq_i : ∃ᶠ i : ℕ in atTop,
      ((2 : ℝ)⁻¹ ^ i) ^ ε ≤ σA.real (heavy μ i (d + 3 * ε)) :=
    freq_heavy_mass_five μ σA hσA_ne hε hae_yes
  have hP_pair : ∀ l : ℕ, J ((2 : ℝ)⁻¹ ^ l) (μ.map (PA A)) (σA.map (PA A)) ≤
      C_p * (2 : ℝ) ^ (-(l : ℝ) * ((d + (1.984 - ε) - 4) / 2 - ε)) := by
    intro l
    calc J ((2 : ℝ)⁻¹ ^ l) (μ.map (PA A)) (σA.map (PA A))
        ≤ C_p0 * (2 : ℝ) ^ (-(l : ℝ) * ((d + (1.984 - ε) - 4) / 2 - ε)) :=
          (hC_p0 l).trans_eq (by dsimp only [β]; congr 2; push_cast; ring)
      _ ≤ C_p * (2 : ℝ) ^ (-(l : ℝ) * ((d + (1.984 - ε) - 4) / 2 - ε)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hc₁_pos : 0 < c_cmp * (6 : ℝ) ^ (-(3.492 : ℝ)) := by positivity
  have hC₁_nn : 0 ≤ C_dop0 * √((Q₀.card : ℝ) * C_A) := by positivity
  have hD₀_nn : 0 ≤ (2 : ℝ) ^ 4 * C_p := by positivity
  refine spatial_analytic_contradiction hε hε1 hεp hd_lo hd_p hd_hi
    hc₁_pos hc_low hC_β_pos hC₁_nn hD₀_nn hK_dop_nn ?_
  exact hfreq_i.mono fun i hi ↦
    spatial_scale_ineq_five A μ σA hμ_K hσA_frost hσA_ball Q₀ hQ₀
      hε hε1 hd_lo hc_low hC_β_pos hC_p_nn hC_A_nn hC_dop0_nn
      hσA_gE hP_pair hSE_sum h_dop_J h_dop_solve h_gE_low h_cmp hi

private def projGood (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (S : Set (Z 3 2)) (β : ℝ) (n : ℕ) : Set (Mat 3 2 × Z 3 2) :=
  {p | p.2 ∈ S ∧ ∀ j : ℕ, n ≤ j →
    ((σ p.1).map (PA p.1)) (Metric.closedBall (PA p.1 p.2) ((2 : ℝ)⁻¹ ^ j)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * β))}

private lemma measurableSet_projGood (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (hfin_σ : ∀ A, σ A univ ≠ ⊤) {S : Set (Z 3 2)} (hS : MeasurableSet S)
    (β : ℝ) (n : ℕ) : MeasurableSet (projGood σ S β n) := by
  have hmeas_proj_ball : ∀ j : ℕ,
      Measurable fun p : Mat 3 2 × Z 3 2 ↦
        ((σ p.1).map (PA p.1)) (Metric.closedBall (PA p.1 p.2) ((2 : ℝ)⁻¹ ^ j)) := by
    intro j
    let D : Set ((Mat 3 2 × Z 3 2) × Z 3 2) :=
      {q | dist (PA q.1.1 q.2) (PA q.1.1 q.1.2) ≤ (2 : ℝ)⁻¹ ^ j}
    have hD_closed : IsClosed D :=
      isClosed_le
        ((continuous_PA_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).dist
          (continuous_PA_joint.comp continuous_fst))
        continuous_const
    have hm := measurable_measure_section
      (fun p : Mat 3 2 × Z 3 2 ↦ σ p.1) (σ.measurable.comp measurable_fst)
      (fun p ↦ hfin_σ p.1) hD_closed.measurableSet
    have heq : (fun p : Mat 3 2 × Z 3 2 ↦
        ((σ p.1).map (PA p.1)) (Metric.closedBall (PA p.1 p.2) ((2 : ℝ)⁻¹ ^ j))) =
        fun p ↦ σ p.1 (Prod.mk p ⁻¹' D) := by
      funext p
      rw [Measure.map_apply (measurable_PA_five p.1) Metric.isClosed_closedBall.measurableSet]
      rfl
    rw [heq]
    exact hm
  have heq : projGood σ S β n = (Prod.snd ⁻¹' S) ∩
      ⋂ j : ℕ, ⋂ (_ : n ≤ j),
        {p : Mat 3 2 × Z 3 2 |
          ((σ p.1).map (PA p.1)) (Metric.closedBall (PA p.1 p.2) ((2 : ℝ)⁻¹ ^ j)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * β))} := by
    ext p; simp [projGood]
  rw [heq]
  exact (measurable_snd hS).inter (MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (hmeas_proj_ball j) measurable_const)

private lemma exists_projGood_scale {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ)
    (hfin_σ : ∀ A, σ A univ ≠ ⊤) {S : Set (Z 3 2)} (hS : MeasurableSet S)
    (hS_ne : avg σ S ≠ 0) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1.984) :
    ∃ n₀ : ℕ, ∫⁻ A, σ A (Prod.mk A ⁻¹' projGood σ S β n₀) ∂(volume.restrict (box 3 2 1)) ≠ 0 := by
  set β₁ : ℝ := (β + 1.984) / 2
  have hβ_lt1 : β < β₁ := by dsimp [β₁]; linarith
  have hβ₁_lt : β₁ < 1.984 := by dsimp [β₁]; linarith
  let f : ℕ → Mat 3 2 → ℝ≥0∞ := fun n A ↦ σ A (Prod.mk A ⁻¹' projGood σ S β n)
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    measurable_measure_section σ σ.measurable hfin_σ (measurableSet_projGood σ hfin_σ hS β n)
  have hf_mono : Monotone f := by
    intro n₁ n₂ hle A
    refine measure_mono fun z hz ↦ ⟨hz.1, fun j hj ↦ hz.2 j (hle.trans hj)⟩
  have hae_eq : ∀ᵐ A ∂(volume.restrict (box 3 2 1)), σ A S = ⨆ n : ℕ, f n A := by
    filter_upwards [ae_restrict_of_ae (base_exponent hK hσ)] with A hbe
    haveI : IsFiniteMeasure (σ A) := ⟨lt_of_le_of_lt (hσ.mass_le A) ENNReal.one_lt_top⟩
    obtain ⟨C_A, hC_A⟩ := hbe β₁ hβ₁_lt
    have hae_z := ae_ball_bound_of_gE A (σ A) hβ_pos hβ_lt1 hC_A
    have hmono_set : Monotone (fun n : ℕ ↦ Prod.mk A ⁻¹' projGood σ S β n) :=
      fun n₁ n₂ hle z hz ↦ ⟨hz.1, fun j hj ↦ hz.2 j (hle.trans hj)⟩
    dsimp only [f]
    rw [← hmono_set.measure_iUnion]
    refine measure_congr ?_
    filter_upwards [hae_z] with z hz
    rw [Filter.eventually_atTop] at hz
    constructor
    · intro hzS
      obtain ⟨n, hn⟩ := hz
      change z ∈ ⋃ n : ℕ, Prod.mk A ⁻¹' projGood σ S β n
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      dsimp only [projGood, Set.mem_preimage, Set.mem_setOf_eq]
      exact ⟨hzS, hn⟩
    · intro hU
      change z ∈ ⋃ n : ℕ, Prod.mk A ⁻¹' projGood σ S β n at hU
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hU
      dsimp only [projGood, Set.mem_preimage, Set.mem_setOf_eq] at hn
      exact hn.1
  have hsup_ne : (⨆ n : ℕ, ∫⁻ A, f n A ∂(volume.restrict (box 3 2 1))) ≠ 0 := by
    rw [← lintegral_iSup hf_meas hf_mono, ← lintegral_congr_ae hae_eq,
      ← Measure.bind_apply hS σ.measurable.aemeasurable]
    exact hS_ne
  by_contra hnone
  push_neg at hnone
  apply hsup_ne
  simp [f, hnone]

private lemma frost_projGood_map {K : Set (Z 3 2)}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ)
    {S : Set (Z 3 2)} {β : ℝ} (hβ_pos : 0 < β) (n₀ : ℕ) (A : Mat 3 2) :
    Frost (((σ A).restrict (Prod.mk A ⁻¹' projGood σ S β n₀)).map (PA A)) β
      (max ((2 : ℝ) ^ (((n₀ + 1 : ℕ) : ℝ) * β)) ((4 : ℝ) ^ β)) := by
  let C₂ : ℝ := max ((2 : ℝ) ^ (((n₀ + 1 : ℕ) : ℝ) * β)) ((4 : ℝ) ^ β)
  have hC₂_nn : 0 ≤ C₂ := le_trans (by positivity) (le_max_right _ _)
  intro p r hr
  have hmeas_ball : MeasurableSet (Metric.closedBall p r) := Metric.isClosed_closedBall.measurableSet
  rw [Measure.map_apply (measurable_PA_five A) hmeas_ball,
    Measure.restrict_apply (measurable_PA_five A hmeas_ball)]
  by_cases hne : (PA A ⁻¹' Metric.closedBall p r ∩ Prod.mk A ⁻¹' projGood σ S β n₀).Nonempty
  · obtain ⟨z, hzp, hzE⟩ := hne
    dsimp only [projGood, Set.mem_preimage, Set.mem_setOf_eq] at hzE
    have hball_sub : Metric.closedBall p r ⊆ Metric.closedBall (PA A z) (2 * r) := by
      intro q hq
      rw [Set.mem_preimage, Metric.mem_closedBall] at hzp
      rw [Metric.mem_closedBall] at hq ⊢
      calc dist q (PA A z) ≤ dist q p + dist p (PA A z) := dist_triangle _ _ _
        _ = dist q p + dist (PA A z) p := by rw [dist_comm p (PA A z)]
        _ ≤ r + r := add_le_add hq hzp
        _ = 2 * r := by ring
    by_cases hbig : (2 : ℝ)⁻¹ ^ n₀ < 2 * r
    · have hle1 : (1 : ℝ) ≤ C₂ * r ^ β := by
        have hr_gt : (2 : ℝ)⁻¹ ^ (n₀ + 1) < r := by
          have h2 : (2 : ℝ)⁻¹ ^ n₀ = 2 * (2 : ℝ)⁻¹ ^ (n₀ + 1) := by rw [pow_succ]; ring
          linarith
        have hpow : (2 : ℝ) ^ (-(((n₀ + 1 : ℕ) : ℝ)) * β) ≤ r ^ β := by
          rw [← inv_two_pow_rpow_eq]
          exact Real.rpow_le_rpow (inv_two_pow_pos _).le hr_gt.le hβ_pos.le
        have hprod : (2 : ℝ) ^ (((n₀ + 1 : ℕ) : ℝ) * β) *
            (2 : ℝ) ^ (-(((n₀ + 1 : ℕ) : ℝ)) * β) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have h0 : ((n₀ + 1 : ℕ) : ℝ) * β + -(((n₀ + 1 : ℕ) : ℝ)) * β = 0 := by ring
          rw [h0, Real.rpow_zero]
        calc (1 : ℝ) = (2 : ℝ) ^ (((n₀ + 1 : ℕ) : ℝ) * β) *
                (2 : ℝ) ^ (-(((n₀ + 1 : ℕ) : ℝ)) * β) := hprod.symm
          _ ≤ C₂ * r ^ β := mul_le_mul (le_max_left _ _) hpow (by positivity) hC₂_nn
      calc σ A (PA A ⁻¹' Metric.closedBall p r ∩ Prod.mk A ⁻¹' projGood σ S β n₀)
          ≤ σ A univ := measure_mono (Set.subset_univ _)
        _ ≤ 1 := hσ.mass_le A
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (C₂ * r ^ β) := ENNReal.ofReal_le_ofReal hle1
    · push_neg at hbig
      obtain ⟨j, hj_ge, hj_lt, hj_le⟩ :=
        exists_dyadic_bracket_ge (by positivity : 0 < 2 * r) hbig
      have hsub_j : Metric.closedBall p r ⊆ Metric.closedBall (PA A z) ((2 : ℝ)⁻¹ ^ j) :=
        hball_sub.trans (Metric.closedBall_subset_closedBall hj_le)
      have h4r : (2 : ℝ) ^ (-(j : ℝ) * β) ≤ (4 : ℝ) ^ β * r ^ β := by
        rw [← inv_two_pow_rpow_eq, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le]
        refine Real.rpow_le_rpow (inv_two_pow_pos j).le ?_ hβ_pos.le
        have h2 : (2 : ℝ)⁻¹ ^ j = 2 * (2 : ℝ)⁻¹ ^ (j + 1) := by rw [pow_succ]; ring
        linarith
      calc σ A (PA A ⁻¹' Metric.closedBall p r ∩ Prod.mk A ⁻¹' projGood σ S β n₀)
          ≤ σ A (PA A ⁻¹' Metric.closedBall (PA A z) ((2 : ℝ)⁻¹ ^ j)) :=
            measure_mono fun w hw ↦ hsub_j hw.1
        _ = ((σ A).map (PA A)) (Metric.closedBall (PA A z) ((2 : ℝ)⁻¹ ^ j)) :=
            (Measure.map_apply (measurable_PA_five A) Metric.isClosed_closedBall.measurableSet).symm
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * β)) := hzE.2 j hj_ge
        _ ≤ ENNReal.ofReal (C₂ * r ^ β) :=
            ENNReal.ofReal_le_ofReal
              (h4r.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty]
    exact zero_le

/-- Uniform ball exponents for a smaller, nonzero family of tests. -/
theorem five_regular {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ) (h0 : avg σ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ (σ' : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (C : ℝ), SubFamily σ' σ ∧
      TestFamily K 3.492 σ' ∧ avg σ' ≠ 0 ∧ Frost (avg σ') (4.984 - ε) C ∧
      ∀ A, Frost ((σ' A).map (PA A)) (1.984 - ε) C := by
  set μ₀ := avg σ
  haveI : IsFiniteMeasure μ₀ := isFiniteMeasure_avg_five hσ
  have hfin_σ : ∀ A, σ A univ ≠ ⊤ := fun A ↦
    (lt_of_le_of_lt (hσ.mass_le A) ENNReal.one_lt_top).ne
  set d_sp : ℝ := 4.984 - ε
  have hd_sp_pos : 0 < d_sp := by dsimp [d_sp]; linarith
  have hae_sp := spatial_exponent hK hσ (p := d_sp) (by dsimp [d_sp]; linarith)
  let Sn : ℕ → Set (Z 3 2) := fun n ↦ {z | ∀ j : ℕ, n ≤ j → z ∉ heavy μ₀ j d_sp}
  have hSn_meas : ∀ n, MeasurableSet (Sn n) := fun n ↦ by
    have heq : Sn n = ⋂ j : ℕ, ⋂ (_ : n ≤ j), (heavy μ₀ j d_sp)ᶜ := by ext z; simp [Sn]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_heavy_five μ₀ j d_sp).compl
  have hUnion_eq : (⋃ n : ℕ, Sn n) = {z | ∀ᶠ j : ℕ in atTop, z ∉ heavy μ₀ j d_sp} := by
    ext z; simp [Sn, Filter.eventually_atTop]
  have hex_i₀ : ∃ i₀ : ℕ, μ₀ (Sn i₀) ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    have hu0 : μ₀ (⋃ n : ℕ, Sn n) = 0 :=
      le_antisymm ((measure_iUnion_le Sn).trans (by simp [hnone])) zero_le
    have huc0 : μ₀ (⋃ n : ℕ, Sn n)ᶜ = 0 := by
      rw [hUnion_eq]
      exact ae_iff.mp hae_sp
    have huniv : μ₀ univ = 0 := by
      have : (univ : Set (Z 3 2)) = (⋃ n : ℕ, Sn n) ∪ (⋃ n : ℕ, Sn n)ᶜ :=
        (Set.union_compl_self _).symm
      rw [this]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hu0, huc0, add_zero])) zero_le
    exact h0 (Measure.measure_univ_eq_zero.mp huniv)
  obtain ⟨i₀, hi₀_ne⟩ := hex_i₀
  set S : Set (Z 3 2) := Sn i₀
  have hS_meas : MeasurableSet S := hSn_meas i₀
  obtain ⟨C₁, _, hFrost_S⟩ := frost_restrict_five μ₀ hd_sp_pos (i₀ := i₀) (S := S)
    fun z hz j hj ↦ le_of_lt (not_le.mp (hz j hj))
  set β : ℝ := 1.984 - ε
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < 1.984 := by dsimp [β]; linarith
  obtain ⟨n₀, hn₀_ne⟩ :=
    exists_projGood_scale hK hσ hfin_σ hS_meas hi₀_ne hβ_pos hβ_lt
  have hEn₀_meas : MeasurableSet (projGood σ S β n₀) :=
    measurableSet_projGood σ hfin_σ hS_meas β n₀
  let σ' : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2) :=
    restrictKernelProd σ hfin_σ (projGood σ S β n₀) hEn₀_meas
  let C₂ : ℝ := max ((2 : ℝ) ^ (((n₀ + 1 : ℕ) : ℝ) * β)) ((4 : ℝ) ^ β)
  let C : ℝ := max C₁ C₂
  have hsub : SubFamily σ' σ := fun A ↦ by
    dsimp only [σ']
    rw [restrictKernelProd_apply]
    exact Measure.restrict_le_self
  refine ⟨σ', C, hsub, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro A; exact (measure_le_apply (hsub A) MeasurableSet.univ).trans (hσ.mass_le A)
    · intro A x r hr
      exact (measure_le_apply (hsub A) Metric.isClosed_closedBall.measurableSet).trans
        (hσ.frost A x r hr)
    · intro A
      obtain ⟨F, hFc, hFs, hσF⟩ := hσ.carrier A
      exact ⟨F, hFc, hFs,
        le_antisymm
          ((measure_le_apply (hsub A) hFc.isClosed.measurableSet.compl).trans_eq hσF) zero_le⟩
    · intro A hA
      dsimp only [σ']
      rw [restrictKernelProd_apply, hσ.chart A hA, Measure.restrict_zero]
  · intro hzero
    apply hn₀_ne
    have huniv : avg σ' univ = 0 := by simp [hzero]
    rw [avg, Measure.bind_apply MeasurableSet.univ σ'.measurable.aemeasurable] at huniv
    have heq : (fun A ↦ σ' A univ) = fun A ↦ σ A (Prod.mk A ⁻¹' projGood σ S β n₀) := by
      funext A
      dsimp only [σ']
      rw [restrictKernelProd_apply, Measure.restrict_apply_univ]
    rw [heq] at huniv
    exact huniv
  · intro x r hr
    have hle_S : avg σ' (Metric.closedBall x r) ≤ (μ₀.restrict S) (Metric.closedBall x r) := by
      rw [avg, Measure.bind_apply Metric.isClosed_closedBall.measurableSet
          σ'.measurable.aemeasurable,
        Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
        show μ₀ (Metric.closedBall x r ∩ S) =
          ∫⁻ A, σ A (Metric.closedBall x r ∩ S) ∂(volume.restrict (box 3 2 1)) from
          Measure.bind_apply (Metric.isClosed_closedBall.measurableSet.inter hS_meas)
            σ.measurable.aemeasurable]
      refine lintegral_mono fun A ↦ ?_
      dsimp only [σ']
      rw [restrictKernelProd_apply, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
      refine measure_mono fun z hz ↦ ?_
      have hzE : z ∈ Prod.mk A ⁻¹' projGood σ S β n₀ := hz.2
      dsimp only [projGood, Set.mem_preimage, Set.mem_setOf_eq] at hzE
      exact ⟨hz.1, hzE.1⟩
    refine hle_S.trans ((hFrost_S x r hr).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)
  · intro A p r hr
    dsimp only [σ']
    rw [restrictKernelProd_apply]
    refine (frost_projGood_map hσ hβ_pos n₀ A p r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_nonneg hr.le β)

end KPlane
