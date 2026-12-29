-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Sections 5, 6.4, and 7: Numerical elimination for k ≥ 4 (s = 3.49)

Exact real-number formalization of every numerical, algebraic, and case-elimination theorem in
Sections 5.1, 5.2, 6.4, and 7.1–7.3 of the companion singleton-rectangle paper (`anglerefine:start` through `anglerefine:close`):
- §5.1: Numerical range checks for `s = 3.49` (including the 11 successive weights
  `0.186, 0.228, ..., 1.4` and the `B (11.4)`, `B (13.1)`, `B (14.3)` margins).
- §5.2: Complete exclusion of the negative sign `a < 0` (`e < 0.047` contradiction).
- §6.4: Derivation of `anglerefine:angle` (6.5) from the singular-bin precision bound.
- §7.1: Two tile bounds (including the `/a` editorial clarification: `.71 * 1.07 - .074 > .585 > 2 K₁ (1 - α)`).
- §7.2–7.3: Complete contradiction across ALL regimes (`e ≤ a` with `e ≤ H` or `z ≤ -e`;
  `e ≥ a` with `e ≤ H` or `e > H`; and all THREE precision branches for `H < e < a, z > -e`)
  against `C₀ = 2 - 8 λ / 3 > 0.0821`.
-/

@[expose] public noncomputable section

namespace SingletonRect.Sec57

def s5 : ℝ := 3.49
def mu5 : ℝ := s5 - 3
def alpha5 : ℝ := mu5 / s5
def lam5 : ℝ := 1 - 2 * alpha5
def K15 : ℝ := 2 * mu5 / 3
def g5 : ℝ := 3 + 2 * alpha5
def c5 : ℝ := 6 / s5
def P5 : ℝ := 2 * lam5 - 1
def t5 : ℝ := 0.04 / 1.47
def R5 : ℝ := 1 + t5
def r05 : ℝ := 0.02 / 3
def c15 : ℝ := K15 * (0.5 + alpha5)
def c25 : ℝ := 4 * alpha5 + 0.76 * K15 * lam5
def g25 : ℝ := 1.76 * lam5
def k0p5 : ℝ := 38 * K15 / 88
def k1p5 : ℝ := 113 * K15 / 88
def C05 : ℝ := 2 - 8 * lam5 / 3
def J05 : ℝ := P5 + lam5 / 3

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem sec51_decimal_check :
    (3.54 : Float) < (4.56 + 2 * 3.1375) / 3 := by
  first
  | decide
  | decide +kernel

/-- **§5.1 Numerical input checks** for `s = 3.49`. -/
theorem sec51_numerical_checks :
    (0.1404 < alpha5 ∧ alpha5 < 0.14041) ∧
    (0.71919 < lam5 ∧ lam5 < 0.71920) ∧
    (4.23 < (3 * s5 - 2) / 2) ∧
    (0.1375 < 0.9799 * alpha5) ∧
    (4.56 < 4 + 4 * alpha5) ∧
    (3.54 < (4.56 + 2 * 3.1375) / 3) ∧
    ((12 - 3.5 * g5) / (g5 / 2 - 1) < 0.808) ∧
    (1.4 * (g5 / 2 - 1) < 1.5 - 4 * alpha5) ∧
    (1.5 * c5 - 2.75 + 0.65 / 4 < 0) ∧
    (1 - 0.75 * c5 < 0) ∧
    (0.85 < 20 * (3.1375 + 0.9799 - 4) - (s5 - 2)) ∧
    (0.0821 < C05 ∧ J05 < 0.679) ∧
    (0.2091 < c15 ∧ c15 < 0.2093) ∧
    (0.740 < c25 ∧ c25 < 0.742) ∧
    (1.265 < g25 ∧ g25 < 1.267) ∧
    (c25 - c15 = g25 * k1p5) := by
  norm_num [C05, J05, P5, c15, c25, g25, k1p5, g5, c5, K15, lam5,
    alpha5, mu5, s5]
  exact sec51_decimal_check

/-- **§5.2 Clean algebraic exclusion of `a < 0`** directly from the two inequalities in §5.2:
1. `0.062 < 0.97 * e - 3.39 * H`,
2. `0.59 * e ≤ 0.04 * h` (from F (10.1) + B (14.23) + F (7.5)),
3. `3 * mu5 * h ≤ 1 + K15 * e` (from (5.1) with `a < 0` and nonnegative variables). -/
theorem sec52_neg_sign_elim (e H h : ℝ)
    (hH : 0 ≤ H)
    (h1 : 0.062 < 0.97 * e - 3.39 * H)
    (h2 : 0.59 * e ≤ 0.04 * h)
    (h3 : 3 * mu5 * h ≤ 1 + K15 * e) : False := by
  norm_num [K15, mu5, s5] at h1 h2 h3
  linarith only [hH, h1, h2, h3]

/-- **§6.4 Derivation of `anglerefine:angle` (6.5)** from the singular-bin precision bound with
`ξ ≥ 0, ℓ ≥ 0`. -/
theorem sec64_angle_from_precision (e z a G H u q ξ ell : ℝ)
    (hξ : 0 ≤ ξ) (hell : 0 ≤ ell)
    (hprec : 3 * e + z + 2 * max (a - G + ξ + ell) 0 +
      min (max (e - z - 2 * ξ - 2 * ell) 0) (min ((q - u - e) / 3) ((1 - q) / 3)) ≤
      2 * a - 2 * H + 2 * u) :
    3 * e + z + min (e - z) (min ((q - u - e) / 3) ((1 - q) / 3)) + 2 * (a - G) ≤
      2 * a - 2 * H + 2 * u := by
  have hA := le_max_left (a - G + ξ + ell) (0 : ℝ)
  have hE := le_max_left (e - z - 2 * ξ - 2 * ell) (0 : ℝ)
  rcases le_total (max (e - z - 2 * ξ - 2 * ell) 0)
      (min ((q - u - e) / 3) ((1 - q) / 3)) with h | h
  · rw [min_eq_left h] at hprec
    have hm := min_le_left (e - z) (min ((q - u - e) / 3) ((1 - q) / 3))
    linarith only [hprec, hA, hE, hm]
  · rw [min_eq_right h] at hprec
    have hm := min_le_right (e - z) (min ((q - u - e) / 3) ((1 - q) / 3))
    linarith only [hprec, hA, hm, hξ, hell]

/-- **§7.1 Two tile bounds (including the `/a` editorial clarification).**
If `H < e < a`, `z > -e`, and `z ≤ K15 * e - 0.80 * a`, then the second tile cost `(7.2)`
exceeds the first tile cost `K15 * ((0.5 + alpha5) * e + (1 - alpha5) * a)` (so `(7.2)` is always
an upper bound on `k_0` in this regime). -/
theorem sec71_tile_cost_comparison (e a z : ℝ)
    (he0 : 0 ≤ e) (hea : e < a) (hze : -e < z) (hz : z ≤ K15 * e - 0.80 * a) :
    K15 * ((0.5 + alpha5) * e + (1 - alpha5) * a) ≤
      (4 * alpha5 + 0.76 * K15 * lam5) * e - alpha5 * (1 - mu5) * a - 1.76 * lam5 * z := by
  norm_num [K15, lam5, alpha5, mu5, s5] at hz ⊢
  linarith only [he0, hea, hz]

/-- **§7.3 Complete contradiction for `e ≤ a` with `e ≤ H` or `z ≤ -e`.** -/
theorem sec73_case_e_le_a_easy (a e z u H b j Δ : ℝ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hea : e ≤ a) (hu : 0 ≤ u) (hH : 0 ≤ H)
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hΔ : 0 ≤ Δ)
    (hz_upper : z ≤ K15 * e)
    (hbasic : t5 ≥ r05 * a + c15 * (a - e) - R5 * z + R5 * u + (3 + 2 * t5) * H +
      R5 * b + (6 + 4 * t5) * j + 2 * R5 * Δ)
    (hend : C05 ≤ lam5 * (1 - mu5 / 3) * a - 2 * alpha5 * (a - e) - P5 * c15 * (a - e) -
      J05 * z + lam5 * u / 3 + 2 * alpha5 * e)
    (hcase : e ≤ H ∨ z ≤ -e) : False := by
  norm_num [C05, J05, P5, c15, r05, R5, t5, K15, lam5, alpha5, mu5, s5]
    at hz_upper hbasic hend
  rcases hcase with h | h
  · linarith only [ha, he, hea, hu, hH, hb, hj, hΔ, hz_upper, hbasic, hend, h]
  · linarith only [ha, he, hea, hu, hH, hb, hj, hΔ, hbasic, hend, h]

/-- **§7.3 Complete contradiction for `e ≥ a`.** -/
theorem sec73_case_e_ge_a (a e z u H b j Δ : ℝ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hae : a ≤ e) (hu : 0 ≤ u) (hH : 0 ≤ H)
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hΔ : 0 ≤ Δ)
    (hz_upper : z ≤ K15 * e)
    (hbasic : t5 ≥ r05 * a + K15 * (a - e) - R5 * z + R5 * u + (3 + 2 * t5) * H +
      R5 * b + (6 + 4 * t5) * j + 2 * R5 * Δ)
    (hend : C05 ≤ lam5 * (1 - mu5 / 3) * a - 2 * alpha5 * (a - e) - P5 * K15 * (a - e) -
      J05 * z + lam5 * u / 3 + 2 * alpha5 * e)
    (hF78 : H < e → 3 * e + z - 2 * a - 2 * H - 2 * u ≤ 0) : False := by
  norm_num [C05, J05, P5, r05, R5, t5, K15, lam5, alpha5, mu5, s5]
    at hz_upper hbasic hend
  rcases le_or_gt e H with h | h
  · linarith only [ha, he, hae, hu, hH, hb, hj, hΔ, hz_upper, hbasic, hend, h]
  · have hf := hF78 h
    linarith only [ha, he, hae, hu, hH, hb, hj, hΔ, hz_upper, hbasic, hend, hf]

/-- **§7.3 Complete contradiction for ALL THREE precision branches (`H < e < a, z > -e`).** -/
theorem sec73_three_precision_branches
    (a e z u H b j Δ G q p : ℝ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hH : 0 ≤ H) (hHe : H < e) (hea : e < a) (hze : -e < z)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hj : 0 ≤ j) (hΔ : 0 ≤ Δ)
    (hq_eq : q = p + a)
    (hq_upper : q ≤ 0.682)
    (hp_lower : p ≥ 1 - 1 / 1.47 - a / 3 - (z - u) / 1.47)
    (hangle : 3 * e + z + min (e - z) (min ((q - u - e) / 3) ((1 - q) / 3)) + 2 * (a - G) ≤
      2 * a - 2 * H + 2 * u)
    (haG : a - G ≥ c15 * (a - e) + z)
    (hbasic1 : t5 ≥ r05 * a + c15 * (a - e) - R5 * z + R5 * u + (3 + 2 * t5) * H +
      R5 * b + (6 + 4 * t5) * j + 2 * R5 * Δ)
    (hbasic2 : t5 ≥ r05 * a + (c25 * (a - e) + g25 * (z - k0p5 * a)) - R5 * z + R5 * u +
      (3 + 2 * t5) * H + R5 * b + (6 + 4 * t5) * j + 2 * R5 * Δ)
    (hend_strict :
      let R3 : ℝ := (3 - mu5) / (3 * mu5)
      (2 - R3 - ((1 + R3 * mu5) * a - (a - e) + R3 * z) > 0) →
        C05 ≤ lam5 * (1 - mu5 / 3) * a - 2 * alpha5 * (a - e) - P5 * c15 * (a - e) -
          J05 * z + lam5 * u / 3) :
    False := by
  have hmin :
      min (e - z) (min ((q - u - e) / 3) ((1 - q) / 3)) ≤
        2 * a - 3 * e - 3 * z - 2 * c15 * (a - e) + 2 * u := by
    linarith only [hangle, haG, hH]
  rw [min_le_iff, min_le_iff] at hmin
  norm_num [C05, J05, P5, c15, c25, g25, k0p5, r05, R5, t5, K15,
    lam5, alpha5, mu5, s5] at hmin hbasic1 hbasic2 hend_strict hq_upper hp_lower
  ring_nf at hp_lower
  rcases hmin with hm | hm | hm
  all_goals
    have hend := hend_strict (by
      linarith only [ha, he, hH, hHe, hea, hze, hu, hb, hj, hΔ,
        hq_eq, hq_upper, hp_lower, hm, hbasic1, hbasic2])
    linarith only [ha, he, hH, hHe, hea, hze, hu, hb, hj, hΔ,
      hq_eq, hq_upper, hp_lower, hm, hbasic1, hbasic2, hend]

end SingletonRect.Sec57
