-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Chart

/-!
# Solving finite differences over scales

A sequence that tends to zero is a weighted sum of its finite differences.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-- The weighted sum `∑_{n<i} r^(i-n) f n` satisfies a one step recursion. -/
private lemma sq_rec (r : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    ∑ n ∈ Finset.range (i + 1), r ^ (i + 1 - n) * f n =
      r * (∑ n ∈ Finset.range i, r ^ (i - n) * f n + f i) := by
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h : i + 1 - n = (i - n) + 1 := by
      have := Finset.mem_range.1 hn
      omega
    rw [h, pow_succ]
    ring
  · have h : i + 1 - i = 1 := by omega
    rw [h, pow_one]

private lemma sq_nonneg_sum (r : ℝ) (hr : 0 ≤ r) (d : ℕ → ℝ) (i : ℕ) :
    0 ≤ ∑ n ∈ Finset.range i, r ^ (i - n) * |d n| :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (pow_nonneg hr _) (abs_nonneg _)

/-- One step of the downward induction, with a potential in place of a double sum. -/
private lemma sq_step (r s C B : ℝ) (hs : 0 < s) (hsr : s < r) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (b c d : ℕ → ℝ) (I : ℝ), 0 ≤ I → |b 0| ≤ B * I →
      (∀ i, b (i + 1) = r * b i + c i) →
      (∀ i, |c i| ≤ C * (|d i| + ∑ n ∈ Finset.range i, s ^ (i - n) * |d n| + s ^ i * I)) →
      ∀ i, |b i| ≤ C' * (|d i| + ∑ n ∈ Finset.range i, r ^ (i - n) * |d n| + r ^ i * I) := by
  have hr : 0 < r := hs.trans hsr
  have hrs : 0 < r - s := sub_pos.2 hsr
  obtain ⟨g, hg0, hg⟩ : ∃ g : ℝ, 0 ≤ g ∧ g * (r - s) = C :=
    ⟨C / (r - s), div_nonneg hC hrs.le, div_mul_cancel₀ _ hrs.ne'⟩
  obtain ⟨α, hα0, hα⟩ : ∃ α : ℝ, 0 ≤ α ∧ α * r = C + g * s :=
    ⟨(C + g * s) / r, div_nonneg (add_nonneg hC (mul_nonneg hg0 hs.le)) hr.le,
      div_mul_cancel₀ _ hr.ne'⟩
  have hBg : 0 ≤ B + g := add_nonneg hB hg0
  refine ⟨α + (B + g), add_nonneg hα0 hBg, fun b c d I hI hb0 hb hc i ↦ ?_⟩
  have key : ∀ i, |b i| ≤ α * ∑ n ∈ Finset.range i, r ^ (i - n) * |d n| + (B + g) * (r ^ i * I) -
      g * ∑ n ∈ Finset.range i, s ^ (i - n) * |d n| - g * (s ^ i * I) := by
    intro i
    induction i with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
      linarith
    | succ i ih =>
      rw [hb i, sq_rec r (fun n ↦ |d n|) i, sq_rec s (fun n ↦ |d n|) i]
      have h1 : |r * b i + c i| ≤ r * |b i| + |c i| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hr]
      have h2 := mul_le_mul_of_nonneg_left ih hr.le
      have h3 := hc i
      refine (h1.trans (add_le_add h2 h3)).trans (le_of_eq ?_)
      rw [pow_succ, pow_succ]
      generalize (∑ n ∈ Finset.range i, r ^ (i - n) * |d n|) = X
      generalize (∑ n ∈ Finset.range i, s ^ (i - n) * |d n|) = Y
      generalize r ^ i = p
      generalize s ^ i = q
      linear_combination (-|d i|) * hα - (Y + q * I) * hg
  have hX := sq_nonneg_sum r hr.le d i
  have hY := sq_nonneg_sum s hs.le d i
  have hp : 0 ≤ r ^ i * I := mul_nonneg (pow_nonneg hr.le _) hI
  have hq : 0 ≤ s ^ i * I := mul_nonneg (pow_nonneg hs.le _) hI
  have hk := key i
  have hd := abs_nonneg (d i)
  have e1 := mul_nonneg hg0 hY
  have e2 := mul_nonneg hg0 hq
  have e3 := mul_nonneg hα0 hp
  have e4 := mul_nonneg hBg hX
  have e5 := mul_nonneg (add_nonneg hα0 hBg) hd
  first
    | linarith
    | nlinarith [e1, e2, e3, e4, e5, hk]

/-- A crude bound of the finite differences. -/
private lemma sq_crude (a : ℕ → ℝ) (j : ℕ) :
    ∀ i, |dop j a i| ≤ 2 ^ j * ∑ n ∈ Finset.range (i + j + 1), |a n| := by
  induction j with
  | zero =>
    intro i
    have h : |a i| ≤ ∑ n ∈ Finset.range (i + 0 + 1), |a n| :=
      Finset.single_le_sum (f := fun n ↦ |a n|) (fun n _ ↦ abs_nonneg (a n))
        (Finset.mem_range.2 (by omega))
    rw [pow_zero, one_mul]
    exact h
  | succ j ih =>
    intro i
    have h1 := ih (i + 1)
    have h2 := ih i
    have e : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
    rw [e] at h1
    have h3 : ∑ n ∈ Finset.range (i + j + 1), |a n| ≤
        ∑ n ∈ Finset.range (i + (j + 1) + 1), |a n| :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (by omega)) fun n _ _ ↦ abs_nonneg _
    have h4 : (4 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h5 : 0 ≤ (4 : ℝ)⁻¹ ^ j := by positivity
    have h6 : |dop (j + 1) a i| ≤ |dop j a (i + 1)| + |dop j a i| := by
      change |dop j a (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j a i| ≤ _
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg h5]
      exact mul_le_of_le_one_left (abs_nonneg _) h4
    have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ j)
    rw [pow_succ]
    linarith

/-- The downward induction from `dop M a` to `dop j a`, `1 ≤ j ≤ M`. -/
private lemma sq_down (M k : ℕ) : ∀ j : ℕ, 1 ≤ j → j + k = M → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a : ℕ → ℝ) (i : ℕ), |dop j a i| ≤ C * (|dop M a i| +
      ∑ n ∈ Finset.range i, ((4 : ℝ)⁻¹ ^ j) ^ (i - n) * |dop M a n| +
      ((4 : ℝ)⁻¹ ^ j) ^ i * ∑ n ∈ Finset.range M, |a n|) := by
  induction k with
  | zero =>
    intro j _ hj
    have hj' : j = M := by omega
    rw [hj']
    refine ⟨1, zero_le_one, fun a i ↦ ?_⟩
    have h1 := sq_nonneg_sum ((4 : ℝ)⁻¹ ^ M) (by positivity) (dop M a) i
    have h2 : 0 ≤ ((4 : ℝ)⁻¹ ^ M) ^ i * ∑ n ∈ Finset.range M, |a n| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ abs_nonneg _)
    rw [one_mul, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg h1 h2)
  | succ k ih =>
    intro j hj hjM
    obtain ⟨C, hC, h⟩ := ih (j + 1) (by omega) (by omega)
    have hlt : (4 : ℝ)⁻¹ ^ (j + 1) < (4 : ℝ)⁻¹ ^ j := by
      have h0 : 0 < (4 : ℝ)⁻¹ ^ j := by positivity
      rw [pow_succ]
      exact mul_lt_of_lt_one_right h0 (by norm_num)
    obtain ⟨C', hC', h'⟩ := sq_step ((4 : ℝ)⁻¹ ^ j) ((4 : ℝ)⁻¹ ^ (j + 1)) C (2 ^ j)
      (by positivity) hlt hC (by positivity)
    refine ⟨C', hC', fun a i ↦ ?_⟩
    refine h' (dop j a) (dop (j + 1) a) (dop M a) (∑ n ∈ Finset.range M, |a n|)
      (Finset.sum_nonneg fun n _ ↦ abs_nonneg _) ?_ ?_ (h a) i
    · refine (sq_crude a j 0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (by omega)) fun n _ _ ↦ abs_nonneg _
    · intro i
      change _ = _ + (dop j a (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j a i)
      ring

/-- Telescoping of `a` over `N` steps, with a potential in place of the double sum. -/
private lemma sq_tele (a D b : ℕ → ℝ) (C I : ℝ) (hab : ∀ i, b i = a (i + 1) - a i)
    (hb : ∀ i, |b i| ≤ C * (|D i| +
      ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |D n| + (4 : ℝ)⁻¹ ^ i * I)) (i N : ℕ) :
    |a i| ≤ |a (i + N)| +
      4 / 3 * C * (∑ n ∈ Finset.range N, |D (i + n)| +
        ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |D n| + (4 : ℝ)⁻¹ ^ i * I) -
      4 / 3 * C * (∑ n ∈ Finset.range (i + N), (4 : ℝ)⁻¹ ^ (i + N - n) * |D n| +
        (4 : ℝ)⁻¹ ^ (i + N) * I) := by
  induction N with
  | zero =>
    simp only [add_zero, Finset.range_zero, Finset.sum_empty, zero_add]
    linarith
  | succ N ih =>
    have h1 := hb (i + N)
    have h2 : |a (i + N)| ≤ |a (i + N + 1)| + |b (i + N)| := by
      have e : a (i + N) = a (i + N + 1) - b (i + N) := by
        rw [hab]
        ring
      calc |a (i + N)| = |a (i + N + 1) - b (i + N)| := by rw [← e]
        _ ≤ |a (i + N + 1)| + |b (i + N)| := abs_sub _ _
    have h3 := h2.trans (add_le_add le_rfl h1)
    have h4 := sq_rec (4 : ℝ)⁻¹ (fun n ↦ |D n|) (i + N)
    have h5 := Finset.sum_range_succ (fun n ↦ |D (i + n)|) N
    have h6 := pow_succ (4 : ℝ)⁻¹ (i + N)
    rw [← add_assoc i N 1, h4, h5, h6]
    refine (ih.trans (sub_le_sub_right (add_le_add h3 le_rfl) _)).trans (le_of_eq ?_)
    generalize (∑ n ∈ Finset.range (i + N), (4 : ℝ)⁻¹ ^ (i + N - n) * |D n|) = X
    generalize (∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |D n|) = Y
    generalize (∑ n ∈ Finset.range N, |D (i + n)|) = T
    generalize (4 : ℝ)⁻¹ ^ (i + N) = p
    generalize (4 : ℝ)⁻¹ ^ i = q
    ring

/-- The limit `N → ∞` of `sq_tele`. -/
private lemma sq_lim (a D b : ℕ → ℝ) (C I : ℝ) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (ha : Tendsto a atTop (𝓝 0)) (hs : Summable (fun n ↦ |D n|))
    (hab : ∀ i, b i = a (i + 1) - a i)
    (hb : ∀ i, |b i| ≤ C * (|D i| +
      ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |D n| + (4 : ℝ)⁻¹ ^ i * I)) (i : ℕ) :
    |a i| ≤ 4 / 3 * C * (∑' n, |D (i + n)| +
      ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |D n| + (4 : ℝ)⁻¹ ^ i * I) := by
  have h43 : 0 ≤ 4 / 3 * C := mul_nonneg (by norm_num) hC
  have hs' : Summable (fun n ↦ |D (i + n)|) := by
    have e : (fun n ↦ |D (i + n)|) = fun n ↦ |D (n + i)| :=
      funext fun n ↦ by rw [add_comm i n]
    rw [e]
    exact (summable_nat_add_iff (f := fun n ↦ |D n|) i).2 hs
  have hN : ∀ N : ℕ, |a i| ≤ |a (i + N)| + 4 / 3 * C * (∑' n, |D (i + n)| +
      ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |D n| + (4 : ℝ)⁻¹ ^ i * I) := by
    intro N
    have hk := sq_tele a D b C I hab hb i N
    have hT : ∑ n ∈ Finset.range N, |D (i + n)| ≤ ∑' n, |D (i + n)| :=
      hs'.sum_le_tsum _ fun n _ ↦ abs_nonneg _
    have hp : 0 ≤ (4 : ℝ)⁻¹ ^ (i + N) * I := mul_nonneg (by positivity) hI
    have hS := sq_nonneg_sum (4 : ℝ)⁻¹ (by norm_num) D (i + N)
    have e1 := mul_nonneg h43 (add_nonneg hS hp)
    have e2 := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hT
        (le_refl (∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |D n|)))
        (le_refl ((4 : ℝ)⁻¹ ^ i * I))) h43
    exact (hk.trans (sub_le_self _ e1)).trans (add_le_add le_rfl e2)
  have h1 : Tendsto (fun N ↦ a (i + N)) atTop (𝓝 0) := by
    have e : (fun N ↦ a (i + N)) = fun N ↦ a (N + i) :=
      funext fun N ↦ by rw [add_comm i N]
    rw [e]
    exact (tendsto_add_atTop_iff_nat (f := a) i).2 ha
  have h2 : Tendsto (fun N ↦ |a (i + N)|) atTop (𝓝 0) := by
    have h := h1.abs
    rwa [abs_zero] at h
  have h3 := h2.add_const (4 / 3 * C * (∑' n, |D (i + n)| +
      ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |D n| + (4 : ℝ)⁻¹ ^ i * I))
  have h4 := ge_of_tendsto' h3 hN
  rwa [zero_add] at h4

theorem seq_solve (M : ℕ) (hM : 1 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) →
    Summable (fun n ↦ |dop M a n|) → ∀ i : ℕ, |a i| ≤ C * (∑' n, |dop M a (i + n)| +
      ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |dop M a n| +
      (4 : ℝ)⁻¹ ^ i * ∑ n ∈ Finset.range M, |a n|) := by
  obtain ⟨C, hC, h⟩ := sq_down M (M - 1) 1 le_rfl (by omega)
  refine ⟨4 / 3 * C, mul_nonneg (by norm_num) hC, fun a ha hs i ↦ ?_⟩
  have hb := h a
  simp only [pow_one] at hb
  refine sq_lim a (dop M a) (dop 1 a) C (∑ n ∈ Finset.range M, |a n|) hC
    (Finset.sum_nonneg fun n _ ↦ abs_nonneg _) ha hs (fun k ↦ ?_) hb i
  change a (k + 1) - (4 : ℝ)⁻¹ ^ 0 * a k = a (k + 1) - a k
  rw [pow_zero, one_mul]

end KPlane
