-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.Defs

/-!
# Proposition 2.1 Building Blocks: Truncation Contraction, Singleton Vanishing, and Bootstrap Arithmetic

Self-contained lemmas for Section 2 of the companion singleton-rectangle paper (`refine:cap`):
1. Truncation `x ↦ min x M` is 1-Lipschitz (`|min a M - min b M| ≤ |a - b|`).
2. Truncation lost mass bound: for nonnegative `g ∈ L²` and `M > 0`,
   `∫ (g - min g M) ≤ (1 / M) * ∫ g²`.
3. Compact singleton fiber shrinking (Section 2, "Continuity and vanishing"):
   If `K ⊆ ℝ³` is compact, `x ∈ K`, and the line `{x + t • e : t ∈ ℝ}` meets `K` only at `x`,
   then the line-coordinate spread of points of `K` above a shrinking disk around `Π x` tends to `0`.
4. Bootstrap arithmetic for Proposition 2.1 (`j₀ = s → s + 2 > 5` and `J ≥ s + min(J/2, 4) → J ≥ 2s`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace SingletonRect.MatchHelpers

open KPlane

/-- **Lemma 2.A (Truncation is 1-Lipschitz).** -/
theorem abs_min_sub_min_le (a b M : ℝ) : |min a M - min b M| ≤ |a - b| := by
  rcases le_total a M with ha | ha <;> rcases le_total b M with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_le]
    constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  · rw [min_eq_right ha, min_eq_left hb, abs_le]
    constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- **Lemma 2.B (Pointwise lost-mass bound for height-`M` truncation).**
For `0 ≤ g` and `0 < M`, `g - min g M ≤ g ^ 2 / M`. -/
theorem sub_min_le_sq_div {g M : ℝ} (hg : 0 ≤ g) (hM : 0 < M) :
    g - min g M ≤ g ^ 2 / M := by
  rcases le_total g M with h | h
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right h, le_div_iff₀ hM]
    nlinarith

/-- **Lemma 2.C (Integrated lost-mass bound for height-`M` truncation).**
If `g : α → ℝ` is nonnegative and `g^2` is integrable on `(α, μ)`, then for `M > 0`,
`∫ x, (g x - min (g x) M) ∂μ ≤ (1 / M) * ∫ x, (g x) ^ 2 ∂μ`. -/
theorem integral_sub_min_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {M : ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg_int : Integrable (fun x ↦ g x - min (g x) M) μ)
    (hsq_int : Integrable (fun x ↦ (g x) ^ 2) μ) (hM : 0 < M) :
    ∫ x, (g x - min (g x) M) ∂μ ≤ (1 / M) * ∫ x, (g x) ^ 2 ∂μ := by
  calc ∫ x, (g x - min (g x) M) ∂μ
      ≤ ∫ x, (1 / M) * (g x) ^ 2 ∂μ := by
        refine integral_mono hg_int (hsq_int.const_mul (1 / M)) fun x ↦ ?_
        have h := sub_min_le_sq_div (hg0 x) hM
        linarith [show (1 / M) * (g x) ^ 2 = (g x) ^ 2 / M by ring]
    _ = (1 / M) * ∫ x, (g x) ^ 2 ∂μ := integral_const_mul _ _

/-- **Lemma 2.D (Compact singleton fiber shrinking).**
Let `K ⊆ E 3` be compact, `x ∈ K`, and `e : E 3` such that the line through `x` along `e` meets
`K` only at `x`. Then for every `ε > 0`, there exists `δ > 0` such that every `y ∈ K` with
`‖(y - x) - (inner ℝ e (y - x)) • e‖ < δ` satisfies `|inner ℝ e (y - x)| < ε`. -/
theorem compact_singleton_fiber_shrink {K : Set (E 3)} (hK : IsCompact K)
    {x e : E 3}
    (hsing : ∀ y ∈ K, (∃ t : ℝ, y = x + t • e) → y = x) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ K, ‖(y - x) - (inner ℝ e (y - x)) • e‖ < δ → |inner ℝ e (y - x)| < ε := by
  intro ε hε
  by_contra hcontra
  push Not at hcontra
  have hseq : ∀ n : ℕ, ∃ y ∈ K,
      ‖(y - x) - (inner ℝ e (y - x)) • e‖ < 1 / ((n : ℝ) + 1) ∧ ε ≤ |inner ℝ e (y - x)| := by
    intro n
    exact hcontra (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hyK hyproj hyabs using hseq
  obtain ⟨y₀, hy₀K, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact hyK
  have hc_proj : Continuous (fun z : E 3 ↦ ‖(z - x) - (inner ℝ e (z - x)) • e‖) := by
    fun_prop
  have hc_abs : Continuous (fun z : E 3 ↦ |inner ℝ e (z - x)|) := by
    fun_prop
  have hlim_proj : Tendsto (fun n ↦ ‖(y (φ n) - x) - (inner ℝ e (y (φ n) - x)) • e‖)
      atTop (𝓝 ‖(y₀ - x) - (inner ℝ e (y₀ - x)) • e‖) :=
    (hc_proj.tendsto y₀).comp hφ_lim
  have hlim_zero : Tendsto (fun n ↦ ‖(y (φ n) - x) - (inner ℝ e (y (φ n) - x)) • e‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hyproj (φ n)).le) ?_
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hφ_mono.tendsto_atTop
  have hnorm0 : ‖(y₀ - x) - (inner ℝ e (y₀ - x)) • e‖ = 0 :=
    tendsto_nhds_unique hlim_proj hlim_zero
  have hy₀_line : y₀ = x + (inner ℝ e (y₀ - x)) • e := by
    have hsub : (y₀ - x) - (inner ℝ e (y₀ - x)) • e = 0 := norm_eq_zero.mp hnorm0
    have hsub2 : y₀ - x = (inner ℝ e (y₀ - x)) • e := sub_eq_zero.mp hsub
    exact eq_add_of_sub_eq' hsub2
  have hy₀_eq : y₀ = x := hsing y₀ hy₀K ⟨inner ℝ e (y₀ - x), hy₀_line⟩
  have hlim_abs : Tendsto (fun n ↦ |inner ℝ e (y (φ n) - x)|) atTop (𝓝 |inner ℝ e (y₀ - x)|) :=
    (hc_abs.tendsto y₀).comp hφ_lim
  have hge : ε ≤ |inner ℝ e (y₀ - x)| :=
    ge_of_tendsto' hlim_abs (fun n ↦ hyabs (φ n))
  rw [hy₀_eq, sub_self, inner_zero_right, abs_zero] at hge
  linarith

/-- **Lemma 2.E (Bootstrap recursion for Proposition 2.1).**
If `s ∈ (3, 4)` and `j₀ = s`, two applications of `f(j) = s + min (j / 2) 2` equal `s + 2 > 5`.
And any `J ≥ s + min (J / 2) 4` with `s < 4` satisfies `J ≥ 2 * s`. -/
theorem prop21_bootstrap_arithmetic {s J : ℝ} (hs3 : 3 < s) (hs4 : s < 4) :
    let step : ℝ → ℝ := fun j ↦ s + min (j / 2) 2
    step (step s) = s + 2 ∧
    5 < step (step s) ∧
    (s + min (J / 2) 4 ≤ J → 2 * s ≤ J) := by
  intro step
  have h1 : step s = s + s / 2 := by
    simp only [step]
    rw [min_eq_left (by linarith)]
  have h2 : step (step s) = s + 2 := by
    rw [h1]
    simp only [step]
    rw [min_eq_right (by linarith)]
  refine ⟨h2, by linarith, fun hJ ↦ ?_⟩
  rcases le_total (J / 2) 4 with h | h
  · rw [min_eq_left h] at hJ; linarith
  · rw [min_eq_right h] at hJ; linarith

end SingletonRect.MatchHelpers
