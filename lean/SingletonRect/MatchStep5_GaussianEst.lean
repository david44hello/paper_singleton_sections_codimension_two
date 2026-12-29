-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep3_PositivePairing
public import KPlaneVisibility.SourceAverage
public import KPlaneVisibility.Annulus

/-!
# Proposition 2.1 Step 5: Spatial and Output Gaussian Fourier Estimates (Section 2)

Proves the two Gaussian Fourier estimates stated in Section 2 of the companion singleton-rectangle paper ("A positive comparison"):
1. **Dyadic cube-count ball bound** in `Z k m` and `E m`: if every dyadic `2⁻ⁱ`-cube has measure
   at most `Q`, then every ball of radius `2^p * 2⁻ⁱ` has measure at most `(2 * 2^p + 3)^(k+m) * Q`.
2. **Projected spatial source annular Fourier bound** via `KPlane.lintegral_SE_le`:
   if `∀ q, μ' (cube i q) ≤ ofReal Q`, then
   `∫⁻ A in box k 2 b, ∫⁻ ξ in {2^i ≤ ‖ξ‖ < 2^(i+1)}, ofReal (‖charFun (μ'.map (PA A)) ξ‖^2) ≤ ofReal (C * (μ' univ).toReal * (2^i)^2 * Q)`.
3. **Output pushforward ball Fourier bound** via `KPlane.J_eq_fourier`:
   if `∀ r, ν' (outputCube i r) ≤ ofReal P`, then
   `∫⁻ ξ in closedBall 0 (2^(i+1)), ofReal (‖charFun ν' ξ‖^2) ≤ ofReal (C * (ν' univ).toReal * (2^i)^2 * P)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SingletonRect.MatchHelpers

open KPlane

/-- Elementary super-polynomial decay: for `c > 0` and `d : ℕ`,
`∃ K > 0, ∀ p : ℕ, (if p = 0 then 1 else exp(-c * (2^(p-1))^2)) * (2 * 2^p + 3)^d ≤ K * 2⁻¹^p`. -/
private lemma exp_poly_dyadic_decay {c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℕ,
      (if p = 0 then (1 : ℝ) else Real.exp (-c * ((2 : ℝ) ^ (p - 1)) ^ 2)) *
        (2 * (2 : ℝ) ^ p + 3) ^ d ≤ K * (2 : ℝ)⁻¹ ^ p := by
  set k : ℕ := d + 1
  set K0 : ℝ := max 1 ((k.factorial : ℝ) * (4 / c) ^ k)
  refine ⟨5 ^ d * K0, by positivity, fun p ↦ ?_⟩
  have h5 : (2 * (2 : ℝ) ^ p + 3) ^ d ≤ 5 ^ d * ((2 : ℝ) ^ p) ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    linarith
  split_ifs with hp0
  · subst hp0
    simp only [pow_zero, mul_one, one_mul]
    calc (2 + (3 : ℝ)) ^ d = 5 ^ d := by norm_num
      _ = 5 ^ d * 1 := (mul_one _).symm
      _ ≤ 5 ^ d * K0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have h2p : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by
      cases p with
      | zero => contradiction
      | succ m => simp [pow_succ]
    set u : ℝ := (2 : ℝ) ^ p with hu_def
    have hu1 : (1 : ℝ) ≤ u := one_le_pow₀ (by norm_num)
    have hexp_eq : -c * ((2 : ℝ) ^ (p - 1)) ^ 2 = -(c * u ^ 2 / 4) := by rw [h2p, hu_def]; ring
    rw [hexp_eq]
    have hpow_le : (c * u / 4) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * u / 4) :=
      Real.pow_div_factorial_le_exp (c * u / 4) (by positivity) k
    have hu_sq : c * u / 4 ≤ c * u ^ 2 / 4 := by
      have : u ≤ u ^ 2 := by nlinarith
      have : c * u ≤ c * u ^ 2 := mul_le_mul_of_nonneg_left this hc.le
      linarith
    have hle_exp : (c * u / 4) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * u ^ 2 / 4) :=
      hpow_le.trans (Real.exp_le_exp.mpr hu_sq)
    have hinv : Real.exp (-(c * u ^ 2 / 4)) = (Real.exp (c * u ^ 2 / 4))⁻¹ := Real.exp_neg _
    rw [hinv]
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hbound : (Real.exp (c * u ^ 2 / 4))⁻¹ ≤ (k.factorial : ℝ) * (4 / c) ^ k * (u ^ k)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have h1 : (c * u / 4) ^ k ≤ Real.exp (c * u ^ 2 / 4) * (k.factorial : ℝ) :=
        (div_le_iff₀ hfac_pos).mp hle_exp
      have h2 : (c * u / 4) ^ k = u ^ k / (4 / c) ^ k := by
        rw [← div_pow]; congr 1; field_simp [hc.ne']
      rw [h2, div_le_iff₀ (by positivity)] at h1
      have h3 : (k.factorial : ℝ) * (4 / c) ^ k * (u ^ k)⁻¹ * Real.exp (c * u ^ 2 / 4) =
          (Real.exp (c * u ^ 2 / 4) * (k.factorial : ℝ) * (4 / c) ^ k) * (u ^ k)⁻¹ := by ring
      rw [h3, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact h1
    have hle_K0 : (Real.exp (c * u ^ 2 / 4))⁻¹ ≤ K0 * (u ^ k)⁻¹ :=
      hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hcancel : (u ^ k)⁻¹ * u ^ d = (2 : ℝ)⁻¹ ^ p := by
      dsimp [k]; rw [pow_succ, mul_inv, mul_assoc, mul_comm u⁻¹, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul, hu_def, inv_pow]
    calc (Real.exp (c * u ^ 2 / 4))⁻¹ * (2 * u + 3) ^ d
        ≤ (K0 * (u ^ k)⁻¹) * (5 ^ d * u ^ d) :=
          mul_le_mul hle_K0 h5 (by positivity) (by positivity)
      _ = 5 ^ d * K0 * ((u ^ k)⁻¹ * u ^ d) := by ring
      _ = 5 ^ d * K0 * (2 : ℝ)⁻¹ ^ p := by rw [hcancel]

/-- Covering a ball of radius `2^p * 2⁻ⁱ` in `Z k m` by at most `(2 * 2^p + 3)^(k + m)` dyadic `2⁻ⁱ`-cubes. -/
theorem measure_closedBall_le_of_cube_bound {k m : ℕ} (μ : Measure (Z k m)) (i p : ℕ) {Q : ℝ}
    (hQ : 0 ≤ Q) (hcube : ∀ q, μ (cube i q) ≤ ENNReal.ofReal Q) (x : Z k m) :
    μ (Metric.closedBall x ((2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i)) ≤
      ENNReal.ofReal ((2 * (2 : ℝ) ^ p + 3) ^ (k + m) * Q) := by
  let R : ℤ := (2 : ℤ) ^ p + 1
  let box1 : Finset (Fin k → ℤ) :=
    Fintype.piFinset fun a : Fin k ↦ Finset.Icc ((cell i x).1 a - R) ((cell i x).1 a + R)
  let box2 : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun b : Fin m ↦ Finset.Icc ((cell i x).2 b - R) ((cell i x).2 b + R)
  let cubes : Finset ((Fin k → ℤ) × (Fin m → ℤ)) := box1 ×ˢ box2
  have hsub : Metric.closedBall x ((2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i) ⊆ ⋃ q ∈ cubes, cube i q := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff] at hw
    refine mem_biUnion (x := cell i w) ?_ (show w ∈ cube i (cell i w) from rfl)
    rw [Finset.mem_coe, Finset.mem_product]
    have hfloor_dist : ∀ u v : ℝ, |u - v| ≤ (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i →
        ⌊(2 : ℝ) ^ i * v⌋ - R ≤ ⌊(2 : ℝ) ^ i * u⌋ ∧ ⌊(2 : ℝ) ^ i * u⌋ ≤ ⌊(2 : ℝ) ^ i * v⌋ + R := by
      intro u v huv
      have hscaled : |(2 : ℝ) ^ i * u - (2 : ℝ) ^ i * v| ≤ (2 : ℝ) ^ p := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)]
        have h1 : (2 : ℝ) ^ i * ((2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i) = (2 : ℝ) ^ p := by
          rw [inv_pow]; field_simp [show (2 : ℝ) ^ i ≠ 0 by positivity]
        calc (2 : ℝ) ^ i * |u - v| ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i) :=
              mul_le_mul_of_nonneg_left huv (by positivity)
          _ = (2 : ℝ) ^ p := h1
      rw [abs_le] at hscaled
      have hfu1 := Int.floor_le ((2 : ℝ) ^ i * u)
      have hfu2 := Int.lt_floor_add_one ((2 : ℝ) ^ i * u)
      have hfv1 := Int.floor_le ((2 : ℝ) ^ i * v)
      have hfv2 := Int.lt_floor_add_one ((2 : ℝ) ^ i * v)
      have hR_cast : (R : ℝ) = (2 : ℝ) ^ p + 1 := by dsimp [R]; push_cast; rfl
      constructor
      · have hlt : ((⌊(2 : ℝ) ^ i * v⌋ - R - 1 : ℤ) : ℝ) < (⌊(2 : ℝ) ^ i * u⌋ : ℝ) := by
          push_cast; rw [hR_cast]; linarith
        have : ⌊(2 : ℝ) ^ i * v⌋ - R - 1 < ⌊(2 : ℝ) ^ i * u⌋ := by exact_mod_cast hlt
        omega
      · have hlt : (⌊(2 : ℝ) ^ i * u⌋ : ℝ) < ((⌊(2 : ℝ) ^ i * v⌋ + R + 1 : ℤ) : ℝ) := by
          push_cast; rw [hR_cast]; linarith
        have : ⌊(2 : ℝ) ^ i * u⌋ < ⌊(2 : ℝ) ^ i * v⌋ + R + 1 := by exact_mod_cast hlt
        omega
    constructor
    · rw [Fintype.mem_piFinset]; intro a
      rw [Finset.mem_Icc]
      have ha : |w.1 a - x.1 a| ≤ (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i :=
        (PiLp.norm_apply_le (w.1 - x.1) a).trans hw.1
      exact hfloor_dist (w.1 a) (x.1 a) ha
    · rw [Fintype.mem_piFinset]; intro b
      rw [Finset.mem_Icc]
      have hb : |w.2 b - x.2 b| ≤ (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i :=
        (PiLp.norm_apply_le (w.2 - x.2) b).trans hw.2
      exact hfloor_dist (w.2 b) (x.2 b) hb
  have hcard : (cubes.card : ℝ) = (2 * (2 : ℝ) ^ p + 3) ^ (k + m) := by
    have hIcc_card : ∀ c : ℤ, (Finset.Icc (c - R) (c + R)).card = 2 * 2 ^ p + 3 := by
      intro c
      rw [Int.card_Icc]
      have hEq : c + R + 1 - (c - R) = (2 * 2 ^ p + 3 : ℕ) := by dsimp [R]; push_cast; ring
      rw [hEq, Int.toNat_natCast]
    have h1 : box1.card = (2 * 2 ^ p + 3) ^ k := by
      dsimp [box1]; rw [Fintype.card_piFinset]
      simp [hIcc_card]
    have h2 : box2.card = (2 * 2 ^ p + 3) ^ m := by
      dsimp [box2]; rw [Fintype.card_piFinset]
      simp [hIcc_card]
    dsimp [cubes]
    rw [Finset.card_product, h1, h2, ← pow_add]
    push_cast; rfl
  calc μ (Metric.closedBall x ((2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i))
      ≤ μ (⋃ q ∈ cubes, cube i q) := measure_mono hsub
    _ ≤ ∑ q ∈ cubes, μ (cube i q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ cubes, ENNReal.ofReal Q := Finset.sum_le_sum fun q _ ↦ hcube q
    _ = ENNReal.ofReal ((2 * (2 : ℝ) ^ p + 3) ^ (k + m) * Q) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hcard,
          ← ENNReal.ofReal_mul (by positivity)]

/-- Covering a ball of radius `2^p * 2⁻ⁱ` in `E m` by at most `(2 * 2^p + 3)^m` dyadic output cubes. -/
theorem measure_closedBall_le_of_outputCube_bound {m : ℕ} (ν : Measure (E m)) (i p : ℕ) {P : ℝ}
    (hP : 0 ≤ P) (hcube : ∀ r, ν (outputCube i r) ≤ ENNReal.ofReal P) (y : E m) :
    ν (Metric.closedBall y ((2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i)) ≤
      ENNReal.ofReal ((2 * (2 : ℝ) ^ p + 3) ^ m * P) := by
  let R : ℤ := (2 : ℤ) ^ p + 1
  let cubes : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun b : Fin m ↦ Finset.Icc (outputCell i y b - R) (outputCell i y b + R)
  have hsub : Metric.closedBall y ((2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i) ⊆ ⋃ r ∈ cubes, outputCube i r := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    refine mem_biUnion (x := outputCell i w) ?_ (show w ∈ outputCube i (outputCell i w) from rfl)
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro b
    rw [Finset.mem_Icc]
    have hb : |w b - y b| ≤ (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i := (PiLp.norm_apply_le (w - y) b).trans hw
    have hscaled : |(2 : ℝ) ^ i * w b - (2 : ℝ) ^ i * y b| ≤ (2 : ℝ) ^ p := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)]
      have h1 : (2 : ℝ) ^ i * ((2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i) = (2 : ℝ) ^ p := by
        rw [inv_pow]; field_simp [show (2 : ℝ) ^ i ≠ 0 by positivity]
      calc (2 : ℝ) ^ i * |w b - y b| ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (2 : ℝ) ^ p := h1
    rw [abs_le] at hscaled
    have hfu1 := Int.floor_le ((2 : ℝ) ^ i * w b)
    have hfu2 := Int.lt_floor_add_one ((2 : ℝ) ^ i * w b)
    have hfv1 := Int.floor_le ((2 : ℝ) ^ i * y b)
    have hfv2 := Int.lt_floor_add_one ((2 : ℝ) ^ i * y b)
    have hR_cast : (R : ℝ) = (2 : ℝ) ^ p + 1 := by dsimp [R]; push_cast; rfl
    constructor
    · have hlt : ((⌊(2 : ℝ) ^ i * y b⌋ - R - 1 : ℤ) : ℝ) < (⌊(2 : ℝ) ^ i * w b⌋ : ℝ) := by
        push_cast; rw [hR_cast]; linarith
      have : ⌊(2 : ℝ) ^ i * y b⌋ - R - 1 < ⌊(2 : ℝ) ^ i * w b⌋ := by exact_mod_cast hlt
      change ⌊(2 : ℝ) ^ i * y b⌋ - R ≤ ⌊(2 : ℝ) ^ i * w b⌋; omega
    · have hlt : (⌊(2 : ℝ) ^ i * w b⌋ : ℝ) < ((⌊(2 : ℝ) ^ i * y b⌋ + R + 1 : ℤ) : ℝ) := by
        push_cast; rw [hR_cast]; linarith
      have : ⌊(2 : ℝ) ^ i * w b⌋ < ⌊(2 : ℝ) ^ i * y b⌋ + R + 1 := by exact_mod_cast hlt
      change ⌊(2 : ℝ) ^ i * w b⌋ ≤ ⌊(2 : ℝ) ^ i * y b⌋ + R; omega
  have hcard : (cubes.card : ℝ) = (2 * (2 : ℝ) ^ p + 3) ^ m := by
    have hIcc_card : ∀ c : ℤ, (Finset.Icc (c - R) (c + R)).card = 2 * 2 ^ p + 3 := by
      intro c; rw [Int.card_Icc]
      have hEq : c + R + 1 - (c - R) = (2 * 2 ^ p + 3 : ℕ) := by dsimp [R]; push_cast; ring
      rw [hEq, Int.toNat_natCast]
    dsimp [cubes]; rw [Fintype.card_piFinset]; simp [hIcc_card]
  calc ν (Metric.closedBall y ((2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ i))
      ≤ ν (⋃ r ∈ cubes, outputCube i r) := measure_mono hsub
    _ ≤ ∑ r ∈ cubes, ν (outputCube i r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ cubes, ENNReal.ofReal P := Finset.sum_le_sum fun r _ ↦ hcube r
    _ = ENNReal.ofReal ((2 * (2 : ℝ) ^ p + 3) ^ m * P) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hcard,
          ← ENNReal.ofReal_mul (by positivity)]

/-- **Gaussian pair energy bound from dyadic cube mass bound:**
`gZ c (2⁻ⁱ) μ ≤ C * (μ univ).toReal * Q`. -/
theorem gZ_le_of_cube_bound {k m : ℕ} {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (i : ℕ) {Q : ℝ},
      0 ≤ Q → (∀ q, μ (cube i q) ≤ ENNReal.ofReal Q) →
      gZ c ((2 : ℝ)⁻¹ ^ i) μ ≤ C * (μ univ).toReal * Q := by
  obtain ⟨K, hK, hdec⟩ := exp_poly_dyadic_decay hc (k + m)
  refine ⟨2 * K, by positivity, fun μ _ i Q hQ hcube ↦ ?_⟩
  set t : ℝ := (2 : ℝ)⁻¹ ^ i
  have ht : 0 < t := by positivity
  -- Inner bound for every `x : Z k m`!
  have hinner : ∀ x : Z k m,
      ∫⁻ w : Z k m, ENNReal.ofReal (Real.exp (-c * ‖x - w‖ ^ 2 / t ^ 2)) ∂μ ≤
        ENNReal.ofReal (2 * K * Q) := by
    intro x
    let Bp : ℕ → Set (Z k m) := fun p ↦
      if p = 0 then Metric.closedBall x t
      else {w | (2 : ℝ) ^ (p - 1) * t < ‖w - x‖ ∧ ‖w - x‖ ≤ (2 : ℝ) ^ p * t}
    have hcov : ∀ w : Z k m, ∃ p : ℕ, w ∈ Bp p := by
      intro w
      by_cases h0 : ‖w - x‖ ≤ t
      · exact ⟨0, by simp [Bp, Metric.mem_closedBall, dist_eq_norm, h0]⟩
      · push Not at h0
        have hgt : 1 < ‖w - x‖ / t := (one_lt_div ht).mpr h0
        have hexp : ∃ m : ℕ, ‖w - x‖ / t ≤ (2 : ℝ) ^ m := by
          obtain ⟨m, hm⟩ := exists_nat_gt (‖w - x‖ / t)
          exact ⟨m, hm.le.trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)⟩
        set p := Nat.find hexp with hp_def
        have hp_spec : ‖w - x‖ / t ≤ (2 : ℝ) ^ p := Nat.find_spec hexp
        have hp_ne : p ≠ 0 := by intro hz; rw [hz, pow_zero] at hp_spec; linarith
        have hp_prev : ¬ ‖w - x‖ / t ≤ (2 : ℝ) ^ (p - 1) :=
          Nat.find_min hexp (Nat.sub_lt (Nat.pos_of_ne_zero hp_ne) zero_lt_one)
        push Not at hp_prev
        refine ⟨p, ?_⟩
        simp only [Bp, if_neg hp_ne]
        exact ⟨(lt_div_iff₀ ht).mp hp_prev, (div_le_iff₀ ht).mp hp_spec⟩
    have hmeas_Bp : ∀ p, MeasurableSet (Bp p) := by
      intro p; unfold Bp
      have hcont : Continuous fun w : Z k m ↦ ‖w - x‖ := by fun_prop
      split_ifs
      · exact measurableSet_closedBall
      · exact (isOpen_lt continuous_const hcont).measurableSet.inter
          (isClosed_le hcont continuous_const).measurableSet
    have hdom : ∀ w : Z k m,
        ENNReal.ofReal (Real.exp (-c * ‖x - w‖ ^ 2 / t ^ 2)) ≤
        ∑' p : ℕ, (Bp p).indicator (fun _ ↦ ENNReal.ofReal
          (if p = 0 then (1 : ℝ) else Real.exp (-c * ((2 : ℝ) ^ (p - 1)) ^ 2))) w := by
      intro w
      obtain ⟨p, hp⟩ := hcov w
      refine le_trans ?_ (ENNReal.le_tsum p)
      rw [indicator_of_mem hp]
      apply ENNReal.ofReal_le_ofReal
      split_ifs with hp0
      · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x - w‖]) (by positivity))
      · simp only [Bp, if_neg hp0] at hp
        apply Real.exp_le_exp.mpr
        rw [norm_sub_rev]
        have hsq : ((2 : ℝ) ^ (p - 1) * t) ^ 2 ≤ ‖w - x‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hp.1.le 2
        have hdiv : c * ((2 : ℝ) ^ (p - 1)) ^ 2 ≤ c * ‖w - x‖ ^ 2 / t ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left hsq hc.le
          nlinarith
        rw [neg_mul, neg_mul, neg_div]
        linarith
    have hgeom : (∑' p : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ p)) = ENNReal.ofReal 2 := by
      have hsumm : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹ : ℝ) ^ n :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
      simp_rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      rw [tsum_geometric_two]
    calc ∫⁻ w : Z k m, ENNReal.ofReal (Real.exp (-c * ‖x - w‖ ^ 2 / t ^ 2)) ∂μ
        ≤ ∫⁻ w : Z k m, ∑' p : ℕ, (Bp p).indicator (fun _ ↦ ENNReal.ofReal
            (if p = 0 then (1 : ℝ) else Real.exp (-c * ((2 : ℝ) ^ (p - 1)) ^ 2))) w ∂μ :=
          lintegral_mono hdom
      _ = ∑' p : ℕ, ENNReal.ofReal (if p = 0 then (1 : ℝ) else Real.exp (-c * ((2 : ℝ) ^ (p - 1)) ^ 2)) *
            μ (Bp p) := by
          rw [lintegral_tsum (fun p ↦ (measurable_const.indicator (hmeas_Bp p)).aemeasurable)]
          congr 1; ext p; rw [lintegral_indicator (hmeas_Bp p), setLIntegral_const]
      _ ≤ ∑' p : ℕ, ENNReal.ofReal (K * Q * (2 : ℝ)⁻¹ ^ p) := by
          refine ENNReal.tsum_le_tsum fun p ↦ ?_
          have hsub : Bp p ⊆ Metric.closedBall x ((2 : ℝ) ^ p * t) := by
            intro w hw; dsimp [Bp] at hw; split_ifs at hw with hp0
            · subst hp0; simpa using hw
            · simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
          have hm_le := (measure_mono hsub).trans (measure_closedBall_le_of_cube_bound μ i p hQ hcube x)
          refine (mul_le_mul_right hm_le _).trans ?_
          rw [← ENNReal.ofReal_mul (by split_ifs <;> positivity)]
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_right (hdec p) hQ
          linarith
      _ = ENNReal.ofReal (K * Q) * ∑' p : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ p) := by
          simp_rw [ENNReal.ofReal_mul (mul_nonneg hK.le hQ), ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (2 * K * Q) := by
          rw [hgeom, ← ENNReal.ofReal_mul (mul_nonneg hK.le hQ)]; congr 1; ring
  -- Convert `gZ` to `lintegral` and apply `hinner`.
  have hker_int : Integrable (fun p : Z k m × Z k m ↦ Real.exp (-c * ‖p.1 - p.2‖ ^ 2 / t ^ 2)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖p.1 - p.2‖]) (by positivity)))
  have hto_enn : ENNReal.ofReal (gZ c t μ) =
      ∫⁻ x : Z k m, ∫⁻ w : Z k m, ENNReal.ofReal (Real.exp (-c * ‖x - w‖ ^ 2 / t ^ 2)) ∂μ ∂μ := by
    unfold gZ
    rw [ofReal_integral_eq_lintegral_ofReal hker_int.integral_prod_left
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    congr 1; ext x
    have hi : Integrable (fun w : Z k m ↦ Real.exp (-c * ‖x - w‖ ^ 2 / t ^ 2)) μ :=
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x - w‖]) (by positivity)))
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have hle_enn : ENNReal.ofReal (gZ c t μ) ≤ ENNReal.ofReal (2 * K * (μ univ).toReal * Q) := by
    rw [hto_enn]
    calc ∫⁻ x : Z k m, ∫⁻ w : Z k m, ENNReal.ofReal (Real.exp (-c * ‖x - w‖ ^ 2 / t ^ 2)) ∂μ ∂μ
        ≤ ∫⁻ _x : Z k m, ENNReal.ofReal (2 * K * Q) ∂μ := lintegral_mono hinner
      _ = ENNReal.ofReal (2 * K * Q) * μ univ := lintegral_const _
      _ = ENNReal.ofReal (2 * K * (μ univ).toReal * Q) := by
          have hμ : μ univ = ENNReal.ofReal (μ univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
          conv_lhs => rw [hμ]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_ofReal (by unfold gZ; exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at hto
  exact hto

/-- **Projected spatial source annular Fourier bound (Section 2):**
For `1 ≤ k`, `b > 0`, there exists `C > 0` such that for any finite measure `μ` on `Z k 2` and any
dyadic level `i : ℕ` with `∀ q, μ (cube i q) ≤ ofReal Q`:
`∫⁻ A in box k 2 b, ∫⁻ ξ in {2^i ≤ ‖ξ‖ ∧ ‖ξ‖ < 2^(i+1)}, ofReal (‖charFun (μ.map (PA A)) ξ‖^2) ≤ ofReal (C * (μ univ).toReal * (2^i)^2 * Q)`. -/
theorem source_annulus_fourier_bound {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k 2)) [IsFiniteMeasure μ] (i : ℕ) {Q : ℝ},
      0 ≤ Q → (∀ q, μ (cube i q) ≤ ENNReal.ofReal Q) →
      ∫⁻ A in box k 2 b,
        ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (‖charFun (μ.map (PA A)) ξ‖ ^ 2) ∂volume ∂volume ≤
        ENNReal.ofReal (C * (μ univ).toReal * ((2 : ℝ) ^ i) ^ 2 * Q) := by
  obtain ⟨C1, c, hC1, hc, hSE⟩ := lintegral_SE_le hk (by omega : 1 ≤ 2) k (by omega) b hb
  obtain ⟨C2, hC2, hgZ⟩ := gZ_le_of_cube_bound (k := k) (m := 2) hc
  set C : ℝ := Real.exp 2 * (C1 + 1) * C2
  refine ⟨C, by positivity, fun μ _ i Q hQ hcube ↦ ?_⟩
  set t : ℝ := (2 : ℝ)⁻¹ ^ i
  have ht : 0 < t := by positivity
  have hAnn_meas : MeasurableSet {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)} :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  -- For every `A`, bound the annular integral by `exp 2 * SE k t (μ.map (PA A))`.
  have hpw_A : ∀ A : Mat k 2,
      ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
        ENNReal.ofReal (‖charFun (μ.map (PA A)) ξ‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (SE k t (μ.map (PA A))) := by
    intro A
    have hPA_c : Continuous (PA A) := by
      unfold PA; exact continuous_snd.sub ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_fst)
    haveI : IsFiniteMeasure (μ.map (PA A)) := ⟨by rw [Measure.map_apply hPA_c.measurable MeasurableSet.univ]; exact measure_lt_top _ _⟩
    have hSE_int : Integrable (fun ξ : E 2 ↦
        ‖charFun (μ.map (PA A)) ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * k) *
          Real.exp (-(4 : ℝ)⁻¹ ^ k * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) volume := by
      set r_exp : ℝ := (4 : ℝ)⁻¹ ^ k / 2
      have hr_exp : 0 < r_exp := by positivity
      -- Bound `(t^2 ‖ξ‖^2)^(2k) * exp(-r_exp * (t^2 ‖ξ‖^2))` by `K_exp * exp(-(r_exp/2) * t^2 ‖ξ‖^2)`.
      set n := 2 * k
      have hpoly_exp : ∀ s : ℝ, 0 ≤ s →
          s ^ n * Real.exp (-(r_exp * s)) ≤ (n.factorial : ℝ) * (2 / r_exp) ^ n * Real.exp (-(r_exp / 2 * s)) := by
        intro s hs
        have h := Real.pow_div_factorial_le_exp (r_exp / 2 * s) (by positivity) n
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at h
        have e1 : (2 / r_exp) ^ n * (r_exp / 2 * s) ^ n = s ^ n := by
          rw [← mul_pow]; congr 1; field_simp [hr_exp.ne']
        have e2 : Real.exp (-(r_exp * s)) = Real.exp (-(r_exp / 2 * s)) * Real.exp (-(r_exp / 2 * s)) := by
          rw [← Real.exp_add]; congr 1; ring
        have e3 : Real.exp (r_exp / 2 * s) * Real.exp (-(r_exp / 2 * s)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc s ^ n * Real.exp (-(r_exp * s))
            = ((2 / r_exp) ^ n * (r_exp / 2 * s) ^ n) *
                (Real.exp (-(r_exp / 2 * s)) * Real.exp (-(r_exp / 2 * s))) := by rw [e1, e2]
          _ ≤ ((2 / r_exp) ^ n * (Real.exp (r_exp / 2 * s) * (n.factorial : ℝ))) *
                (Real.exp (-(r_exp / 2 * s)) * Real.exp (-(r_exp / 2 * s))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
          _ = (n.factorial : ℝ) * (2 / r_exp) ^ n * (Real.exp (r_exp / 2 * s) * Real.exp (-(r_exp / 2 * s))) *
                Real.exp (-(r_exp / 2 * s)) := by ring
          _ = _ := by rw [e3, mul_one]
      have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 2)
        (b := ((r_exp / 2 * t ^ 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
      have hg_r : Integrable (fun ξ : E 2 ↦
          ((μ.map (PA A)).real univ) ^ 2 * ((n.factorial : ℝ) * (2 / r_exp) ^ n) *
            Real.exp (-(r_exp / 2 * t ^ 2 * ‖ξ‖ ^ 2))) volume := by
        refine (hg.const_mul (((μ.map (PA A)).real univ) ^ 2 * ((n.factorial : ℝ) * (2 / r_exp) ^ n))).congr
          (ae_of_all _ fun ξ ↦ ?_)
        have e : -((r_exp / 2 * t ^ 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 +
            0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ) = ((-(r_exp / 2 * t ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
          push_cast; ring
        show _ * ‖Complex.exp _‖ = _
        rw [e, Complex.norm_exp, Complex.ofReal_re]
      refine hg_r.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
      · exact (((measurable_charFun.norm.pow_const 2).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hcf : ‖charFun (μ.map (PA A)) ξ‖ ^ 2 ≤ ((μ.map (PA A)).real univ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2
        have hpe := hpoly_exp (t ^ 2 * ‖ξ‖ ^ 2) (by positivity)
        have he1 : -(4 : ℝ)⁻¹ ^ k * (t ^ 2 * ‖ξ‖ ^ 2) / 2 = -(r_exp * (t ^ 2 * ‖ξ‖ ^ 2)) := by
          dsimp [r_exp]; ring
        have he2 : -(r_exp / 2 * (t ^ 2 * ‖ξ‖ ^ 2)) = -(r_exp / 2 * t ^ 2 * ‖ξ‖ ^ 2) := by ring
        rw [he1, mul_assoc]
        calc ‖charFun (μ.map (PA A)) ξ‖ ^ 2 * ((t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * k) * Real.exp (-(r_exp * (t ^ 2 * ‖ξ‖ ^ 2))))
            ≤ ((μ.map (PA A)).real univ) ^ 2 *
                ((n.factorial : ℝ) * (2 / r_exp) ^ n * Real.exp (-(r_exp / 2 * (t ^ 2 * ‖ξ‖ ^ 2)))) :=
              mul_le_mul hcf hpe (by positivity) (by positivity)
          _ = _ := by rw [he2]; ring
    unfold SE
    rw [ofReal_integral_eq_lintegral_ofReal hSE_int (ae_of_all _ fun _ ↦ by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' hAnn_meas fun ξ hξ ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have htξ1 : 1 ≤ t ^ 2 * ‖ξ‖ ^ 2 := by
      have h1 : 1 ≤ t * ‖ξ‖ := by
        dsimp [t]; rw [inv_pow, inv_mul_eq_div, one_le_div (by positivity)]; exact hξ.1
      have := pow_le_pow_left₀ zero_le_one h1 2
      rwa [mul_pow, one_pow] at this
    have htξ2 : t ^ 2 * ‖ξ‖ ^ 2 ≤ 4 := by
      have h2 : t * ‖ξ‖ ≤ 2 := by
        dsimp [t]; rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        have : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ, mul_comm]
        linarith [hξ.2]
      have := pow_le_pow_left₀ (by positivity) h2 2
      nlinarith
    have hpow_ge : (1 : ℝ) ≤ (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * k) := one_le_pow₀ htξ1
    have h4k_le : (4 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hexp_ge : (1 : ℝ) ≤ Real.exp 2 * Real.exp (-(4 : ℝ)⁻¹ ^ k * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hle : (4 : ℝ)⁻¹ ^ k * (t ^ 2 * ‖ξ‖ ^ 2) ≤ 1 * 4 :=
        mul_le_mul h4k_le htξ2 (by positivity) zero_le_one
      linarith
    have hcomb : (1 : ℝ) ≤ Real.exp 2 * ((t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * k) *
        Real.exp (-(4 : ℝ)⁻¹ ^ k * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by
      calc (1 : ℝ) ≤ Real.exp 2 * Real.exp (-(4 : ℝ)⁻¹ ^ k * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := hexp_ge
        _ = Real.exp 2 * (1 * Real.exp (-(4 : ℝ)⁻¹ ^ k * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by ring
        _ ≤ Real.exp 2 * ((t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * k) *
              Real.exp (-(4 : ℝ)⁻¹ ^ k * (t ^ 2 * ‖ξ‖ ^ 2) / 2)) := by gcongr
    calc ‖charFun (μ.map (PA A)) ξ‖ ^ 2
        = ‖charFun (μ.map (PA A)) ξ‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖charFun (μ.map (PA A)) ξ‖ ^ 2 * (Real.exp 2 * ((t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * k) *
            Real.exp (-(4 : ℝ)⁻¹ ^ k * (t ^ 2 * ‖ξ‖ ^ 2) / 2))) :=
          mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
      _ = _ := by ring
  have hbox_meas : MeasurableSet (box k 2 b) := by
    have hEq : box k 2 b = ⋂ (i : Fin 2) (j : Fin k), {A : Mat k 2 | |A i j| ≤ b} := by ext A; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      isClosed_le (continuous_abs.comp ((continuous_apply j).comp (continuous_apply i)))
        continuous_const |>.measurableSet
  calc ∫⁻ A in box k 2 b,
        ∫⁻ ξ in {ξ : E 2 | (2 : ℝ) ^ i ≤ ‖ξ‖ ∧ ‖ξ‖ < (2 : ℝ) ^ (i + 1)},
          ENNReal.ofReal (‖charFun (μ.map (PA A)) ξ‖ ^ 2) ∂volume ∂volume
      ≤ ∫⁻ A in box k 2 b,
          ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (SE k t (μ.map (PA A))) ∂volume :=
        setLIntegral_mono' hbox_meas fun A _ ↦ hpw_A A
    _ = ENNReal.ofReal (Real.exp 2) * ∫⁻ A in box k 2 b, ENNReal.ofReal (SE k t (μ.map (PA A))) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (C1 * t ^ (-(2 : ℝ)) * gZ c t μ) :=
        mul_le_mul_right (hSE μ t ht) _
    _ = ENNReal.ofReal (Real.exp 2 * (C1 * ((2 : ℝ) ^ i) ^ 2 * gZ c t μ)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1; congr 1
        have ht2 : t ^ (-(2 : ℝ)) = ((2 : ℝ) ^ i) ^ 2 := by
          dsimp [t]; rw [Real.rpow_neg (by positivity), Real.rpow_two, inv_pow, inv_pow, inv_inv]
        rw [ht2]
    _ ≤ ENNReal.ofReal (C * (μ univ).toReal * ((2 : ℝ) ^ i) ^ 2 * Q) := by
        apply ENNReal.ofReal_le_ofReal
        have hg := hgZ μ i hQ hcube
        have hg_nn : 0 ≤ gZ c t μ := by
          unfold gZ; exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _
        dsimp [C]
        have h1 : C1 * ((2 : ℝ) ^ i) ^ 2 * gZ c t μ ≤ (C1 + 1) * ((2 : ℝ) ^ i) ^ 2 * (C2 * (μ univ).toReal * Q) := by
          calc C1 * ((2 : ℝ) ^ i) ^ 2 * gZ c t μ
              ≤ (C1 + 1) * ((2 : ℝ) ^ i) ^ 2 * gZ c t μ := by
                apply mul_le_mul_of_nonneg_right _ hg_nn
                apply mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
            _ ≤ (C1 + 1) * ((2 : ℝ) ^ i) ^ 2 * (C2 * (μ univ).toReal * Q) :=
                mul_le_mul_of_nonneg_left hg (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg 2)
        linarith

/-- **Output pushforward ball Fourier bound (Section 2):**
There exists `C > 0` such that for any finite measure `ν` on `E 2` and any dyadic level `i : ℕ`
with `∀ r, ν (outputCube i r) ≤ ofReal P`:
`∫⁻ ξ in closedBall 0 (2^(i+1)), ofReal (‖charFun ν ξ‖^2) ≤ ofReal (C * (ν univ).toReal * (2^i)^2 * P)`. -/
theorem output_ball_fourier_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (E 2)) [IsFiniteMeasure ν] (i : ℕ) {P : ℝ},
      0 ≤ P → (∀ r, ν (outputCube i r) ≤ ENNReal.ofReal P) →
      ∫⁻ ξ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (i + 1)),
        ENNReal.ofReal (‖charFun ν ξ‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (C * (ν univ).toReal * ((2 : ℝ) ^ i) ^ 2 * P) := by
  obtain ⟨K, hK, hdec⟩ := exp_poly_dyadic_decay (c := 1 / 2) (by norm_num) 2
  set C : ℝ := Real.exp 2 * (2 * Real.pi) * (2 * K)
  refine ⟨C, by positivity, fun ν _ i P hP hcube ↦ ?_⟩
  set t : ℝ := (2 : ℝ)⁻¹ ^ i
  have ht : 0 < t := by positivity
  -- Bound `gE t ν ν ≤ 2 * K * (ν univ).toReal * P`.
  have hgE_le : gE t ν ν ≤ 2 * K * (ν univ).toReal * P := by
    have hinner : ∀ y : E 2,
        ∫⁻ w : E 2, ENNReal.ofReal (Real.exp (-‖y - w‖ ^ 2 / (2 * t ^ 2))) ∂ν ≤
          ENNReal.ofReal (2 * K * P) := by
      intro y
      let Bp : ℕ → Set (E 2) := fun p ↦
        if p = 0 then Metric.closedBall y t
        else {w | (2 : ℝ) ^ (p - 1) * t < ‖w - y‖ ∧ ‖w - y‖ ≤ (2 : ℝ) ^ p * t}
      have hcov : ∀ w : E 2, ∃ p : ℕ, w ∈ Bp p := by
        intro w
        by_cases h0 : ‖w - y‖ ≤ t
        · exact ⟨0, by simp [Bp, Metric.mem_closedBall, dist_eq_norm, h0]⟩
        · push Not at h0
          have hgt : 1 < ‖w - y‖ / t := (one_lt_div ht).mpr h0
          have hexp : ∃ m : ℕ, ‖w - y‖ / t ≤ (2 : ℝ) ^ m := by
            obtain ⟨m, hm⟩ := exists_nat_gt (‖w - y‖ / t)
            exact ⟨m, hm.le.trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)⟩
          set p := Nat.find hexp with hp_def
          have hp_spec : ‖w - y‖ / t ≤ (2 : ℝ) ^ p := Nat.find_spec hexp
          have hp_ne : p ≠ 0 := by intro hz; rw [hz, pow_zero] at hp_spec; linarith
          have hp_prev : ¬ ‖w - y‖ / t ≤ (2 : ℝ) ^ (p - 1) :=
            Nat.find_min hexp (Nat.sub_lt (Nat.pos_of_ne_zero hp_ne) zero_lt_one)
          push Not at hp_prev
          refine ⟨p, ?_⟩; simp only [Bp, if_neg hp_ne]
          exact ⟨(lt_div_iff₀ ht).mp hp_prev, (div_le_iff₀ ht).mp hp_spec⟩
      have hmeas_Bp : ∀ p, MeasurableSet (Bp p) := by
        intro p; unfold Bp
        have hcont : Continuous fun w : E 2 ↦ ‖w - y‖ := by fun_prop
        split_ifs
        · exact measurableSet_closedBall
        · exact (isOpen_lt continuous_const hcont).measurableSet.inter
            (isClosed_le hcont continuous_const).measurableSet
      have hdom : ∀ w : E 2,
          ENNReal.ofReal (Real.exp (-‖y - w‖ ^ 2 / (2 * t ^ 2))) ≤
          ∑' p : ℕ, (Bp p).indicator (fun _ ↦ ENNReal.ofReal
            (if p = 0 then (1 : ℝ) else Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ (p - 1)) ^ 2))) w := by
        intro w; obtain ⟨p, hp⟩ := hcov w
        refine le_trans ?_ (ENNReal.le_tsum p)
        rw [indicator_of_mem hp]; apply ENNReal.ofReal_le_ofReal
        split_ifs with hp0
        · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        · simp only [Bp, if_neg hp0] at hp
          apply Real.exp_le_exp.mpr; rw [norm_sub_rev]
          have hsq : ((2 : ℝ) ^ (p - 1) * t) ^ 2 ≤ ‖w - y‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hp.1.le 2
          have hdiv : (1 / 2 : ℝ) * ((2 : ℝ) ^ (p - 1)) ^ 2 ≤ ‖w - y‖ ^ 2 / (2 * t ^ 2) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith
          rw [neg_div]; linarith
      have hgeom : (∑' p : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ p)) = ENNReal.ofReal 2 := by
        have hsumm : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹ : ℝ) ^ n :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
        simp_rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]; rw [tsum_geometric_two]
      calc ∫⁻ w : E 2, ENNReal.ofReal (Real.exp (-‖y - w‖ ^ 2 / (2 * t ^ 2))) ∂ν
          ≤ ∫⁻ w : E 2, ∑' p : ℕ, (Bp p).indicator (fun _ ↦ ENNReal.ofReal
              (if p = 0 then (1 : ℝ) else Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ (p - 1)) ^ 2))) w ∂ν :=
            lintegral_mono hdom
        _ = ∑' p : ℕ, ENNReal.ofReal (if p = 0 then (1 : ℝ) else Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ (p - 1)) ^ 2)) *
              ν (Bp p) := by
            rw [lintegral_tsum (fun p ↦ (measurable_const.indicator (hmeas_Bp p)).aemeasurable)]
            congr 1; ext p; rw [lintegral_indicator (hmeas_Bp p), setLIntegral_const]
        _ ≤ ∑' p : ℕ, ENNReal.ofReal (K * P * (2 : ℝ)⁻¹ ^ p) := by
            refine ENNReal.tsum_le_tsum fun p ↦ ?_
            have hsub : Bp p ⊆ Metric.closedBall y ((2 : ℝ) ^ p * t) := by
              intro w hw; dsimp [Bp] at hw; split_ifs at hw with hp0
              · subst hp0; simpa using hw
              · simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
            have hm_le := (measure_mono hsub).trans (measure_closedBall_le_of_outputCube_bound ν i p hP hcube y)
            refine (mul_le_mul_right hm_le _).trans ?_
            rw [← ENNReal.ofReal_mul (by split_ifs <;> positivity)]
            apply ENNReal.ofReal_le_ofReal
            have := mul_le_mul_of_nonneg_right (hdec p) hP; linarith
        _ = ENNReal.ofReal (K * P) * ∑' p : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ p) := by
            simp_rw [ENNReal.ofReal_mul (mul_nonneg hK.le hP), ENNReal.tsum_mul_left]
        _ = ENNReal.ofReal (2 * K * P) := by
            rw [hgeom, ← ENNReal.ofReal_mul (mul_nonneg hK.le hP)]; congr 1; ring
    have hker_int : Integrable (fun p : E 2 × E 2 ↦ Real.exp (-‖p.1 - p.2‖ ^ 2 / (2 * t ^ 2))) (ν.prod ν) :=
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    have hto_enn : ENNReal.ofReal (gE t ν ν) =
        ∫⁻ y : E 2, ∫⁻ w : E 2, ENNReal.ofReal (Real.exp (-‖y - w‖ ^ 2 / (2 * t ^ 2))) ∂ν ∂ν := by
      unfold gE
      rw [ofReal_integral_eq_lintegral_ofReal hker_int.integral_prod_left
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)]
      congr 1; ext y
      have hi : Integrable (fun w : E 2 ↦ Real.exp (-‖y - w‖ ^ 2 / (2 * t ^ 2))) ν :=
        (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun w ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    have hle_enn : ENNReal.ofReal (gE t ν ν) ≤ ENNReal.ofReal (2 * K * (ν univ).toReal * P) := by
      rw [hto_enn]
      calc ∫⁻ y : E 2, ∫⁻ w : E 2, ENNReal.ofReal (Real.exp (-‖y - w‖ ^ 2 / (2 * t ^ 2))) ∂ν ∂ν
          ≤ ∫⁻ _y : E 2, ENNReal.ofReal (2 * K * P) ∂ν := lintegral_mono hinner
        _ = ENNReal.ofReal (2 * K * P) * ν univ := lintegral_const _
        _ = ENNReal.ofReal (2 * K * (ν univ).toReal * P) := by
            have hν : ν univ = ENNReal.ofReal (ν univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top ν univ)).symm
            conv_lhs => rw [hν]
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rw [ENNReal.toReal_ofReal (by unfold gE; exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _),
      ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  -- Apply `KPlane.J_eq_fourier ν ν ht`!
  have hJf := J_eq_fourier ν ν ht
  have hreal_J : (2 * Real.pi) * J t ν ν =
      ∫ ξ : E 2, ‖charFun ν ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, hJf, ← mul_assoc, ← Complex.ofReal_mul]
    have h22 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have hpi1 : (2 * Real.pi) * (2 * Real.pi) ^ (-(2 : ℝ) / 2) = 1 := by
      have : -(2 : ℝ) / 2 = -1 := by norm_num
      rw [this, Real.rpow_neg_one, mul_inv_cancel₀ (by positivity)]
    rw [h22, hpi1, Complex.ofReal_one, one_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hζ_int : Integrable (fun ξ : E 2 ↦ ‖charFun ν ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) volume := by
    have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E 2)
      (b := ((t ^ 2 / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) 0 0).norm
    have hg_r : Integrable (fun ξ : E 2 ↦ (ν.real univ) ^ 2 * Real.exp (-(t ^ 2 / 2 * ‖ξ‖ ^ 2))) volume := by
      refine (hg.const_mul ((ν.real univ) ^ 2)).congr (ae_of_all _ fun ξ ↦ ?_)
      have e : -((t ^ 2 / 2 : ℝ) : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 +
          0 * ((inner ℝ (0 : E 2) ξ : ℝ) : ℂ) = ((-(t ^ 2 / 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
      show _ * ‖Complex.exp _‖ = _
      rw [e, Complex.norm_exp, Complex.ofReal_re]
    refine hg_r.mono' (((measurable_charFun.norm.pow_const 2).mul (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hEq : -(t ^ 2 * ‖ξ‖ ^ 2) / 2 = -(t ^ 2 / 2 * ‖ξ‖ ^ 2) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2) (Real.exp_nonneg _)
  calc ∫⁻ ξ in Metric.closedBall (0 : E 2) ((2 : ℝ) ^ (i + 1)),
        ENNReal.ofReal (‖charFun ν ξ‖ ^ 2) ∂volume
      ≤ ENNReal.ofReal (Real.exp 2) *
          ∫⁻ ξ : E 2, ENNReal.ofReal (‖charFun ν ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' measurableSet_closedBall fun ξ hξ ↦ ?_).trans (setLIntegral_le_lintegral _ _)
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [Metric.mem_closedBall, dist_zero_right] at hξ
        have htξ : t * ‖ξ‖ ≤ 2 := by
          dsimp [t]; rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)]
          have : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ, mul_comm]
          linarith
        have hsq : t ^ 2 * ‖ξ‖ ^ 2 / 2 ≤ 2 := by
          have := pow_le_pow_left₀ (by positivity) htξ 2; nlinarith
        have hexp_ge : (1 : ℝ) ≤ Real.exp 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
        calc ‖charFun ν ξ‖ ^ 2 = ‖charFun ν ξ‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ‖charFun ν ξ‖ ^ 2 * (Real.exp 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2)) :=
              mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _)
          _ = _ := by ring
    _ = ENNReal.ofReal (Real.exp 2 * ((2 * Real.pi) * J t ν ν)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hζ_int (ae_of_all _ fun _ ↦ by positivity),
          ← hreal_J, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    _ ≤ ENNReal.ofReal (C * (ν univ).toReal * ((2 : ℝ) ^ i) ^ 2 * P) := by
        apply ENNReal.ofReal_le_ofReal
        unfold J
        have ht2 : t ^ (-(2 : ℝ)) = ((2 : ℝ) ^ i) ^ 2 := by
          dsimp [t]; rw [Real.rpow_neg (by positivity), Real.rpow_two, inv_pow, inv_pow, inv_inv]
        rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, ht2]
        have hmul := mul_le_mul_of_nonneg_left hgE_le
          (show 0 ≤ Real.exp 2 * (2 * Real.pi) * ((2 : ℝ) ^ i) ^ 2 by positivity)
        dsimp [C]; linarith

end SingletonRect.MatchHelpers
